#!/usr/bin/env python3
"""Build each Lean module once and check every public declaration in manifest order."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ["JOBS"])
AX = ["propext", "Classical.choice", "Quot.sound"]
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def names(src):
    return re.findall(r"^theorem\s+(\w+)", src, re.M)


def audit():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), "Unexpected compiler: " + version)
    print(version, flush=True)
    deps = json.loads(read("lake-manifest.json"))["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] ==
            [("v4.36.0", MATHLIB)], "Unexpected Mathlib revision")
    config = json.loads(read("comparator.json"))
    challenge = read("Challenge.lean")
    solution = read("Solution.lean")
    targets = names(challenge)
    require(len(targets) == len(set(targets)) == 12, "Expected twelve distinct theorems")
    require(config == dict(challenge_module="Challenge", solution_module="Solution",
                           theorem_names=["XY." + t for t in targets],
                           permitted_axioms=AX), "Unexpected comparator config")
    model = read("XY/Model.lean")
    imports, body = model.split("/-!", 1)
    require(re.fullmatch(r"module\n\n(?:public import Mathlib\.\S+\n)+\n", imports),
            "Unexpected proof-side definitions header")
    require(challenge.split("/-! ## Public statements")[0].rstrip() + "\n\nend XY\n"
            == "module\n\npublic import Mathlib\n\n/-!" + body,
            "The two copies of the definitions differ")
    require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400,
            "Challenge is too large")
    require(re.findall(r"^(?:public )?import (\S+)", challenge, re.M) == ["Mathlib"],
            "Unexpected Challenge import")
    require(len(re.findall(r"\bsorry\b", challenge)) == len(targets), "Expected one proof slot per target")
    require(re.findall(r"^#print axioms XY\.(\w+)$", read("Axioms.lean"), re.M) == targets,
            "Incomplete axiom manifest")
    metadata = json.loads(read("formalization.yaml"))
    require(metadata["version"] == "v0.4" and
            metadata["alignment"]["targets"] == config["theorem_names"], "Metadata mismatch")
    require(names(solution) == targets, "Solution does not cover the exact public theorem list")
    require(solution.startswith("module\n\npublic import Mathlib\n"),
            "Both sides of the local comparison must import Mathlib")
    status = metadata["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and
            status["axioms"] == AX, "Incorrect proof status")
    require(status["main_results"] == [
        dict(declaration=t, file="Solution.lean", sorry_count=0, axioms=AX,
             comparator_config="comparator.json", literature_dependencies=[])
        for t in config["theorem_names"]], "Proof inventory out of date")
    sources = [Path("Solution.lean"), *sorted(Path("XY").rglob("*.lean"))]
    banned = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|sorryAx|"
                        r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|"
                        r"partial|set_heartbeats|Challenge)\b")
    for path in [*sources, Path("Axioms.lean"), Path("Challenge.lean"), Path("scripts/Interface.lean")]:
        code = read(path)
        require(not path.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
                f"Unexpected module header, symlink or size: {path}")
        if path in sources:
            bad = banned.search(code)
            if bad:
                raise SystemExit(f"{path}: forbidden source token {bad.group()}")
    print(f"Source audit passed for {len(targets)} targets and {len(sources)} solution modules",
          flush=True)
    return config, sources


def independent(selected):
    spec = read("Challenge.lean").replace("public import Mathlib", "public import Mathlib\npublic import Solution")
    spec = spec.replace("namespace XY", "namespace Restated").replace("end XY", "end Restated")
    def substitute(m):
        name, head = m.groups()
        rest, args = head.strip(), []
        while rest.startswith("("):
            depth = 0
            for k, ch in enumerate(rest):
                depth += (ch == "(") - (ch == ")")
                if not depth:
                    break
            binder, sep, _ = rest[1:k].partition(":")
            require(depth == 0 and sep, "Invalid binder")
            args.extend(binder.split())
            rest = rest[k + 1:].lstrip()
        require(rest.startswith(":"), "Invalid theorem")
        return f"theorem {name}{head}:= @XY.{name} " + " ".join(args)
    spec = re.sub(r"^theorem\s+(\w+)(.*?):=\s*by\s+sorry\b", substitute, spec, flags=re.M | re.S)
    require("sorry" not in spec and names(spec) == [n[3:] for n in selected], "Bad restatement")
    return spec + "\nend\n\nset_option pp.fullNames true\n" + "".join(
        f"#print axioms Restated.{n[3:]}\n" for n in selected)


def check_axioms(out, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", out).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def run(job):
    label, args = job
    p = subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
                       text=True, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return label, p.returncode, p.stdout


def batches(pool, jobs):
    result = {}
    for label, code, output in pool.map(run, jobs):
        print(output, end="", flush=True)
        require(code == 0, f"{label} failed (status {code})")
        result[label] = output
    return result


def check(work, cfg, src):
    lib = work / "lib"
    lib.mkdir()
    # The proof must not see stale objects from a previous project build.
    deps = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
            if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *deps])
    todo = {}
    for path in [Path("Challenge.lean"), *src]:
        imports = re.findall(r"^(?:public )?import (\S+)", read(path), re.M)
        require(all(i == "Mathlib" or i.startswith(("Mathlib.", "XY.")) for i in imports),
                f"Unexpected import in {path}")
        todo[path] = {Path(i.replace(".", "/") + ".lean") for i in imports if i.startswith("XY.")}
    closure = set()
    frontier = [Path("Solution.lean")]
    while frontier:
        path = frontier.pop()
        require(path in todo, f"Missing local dependency {path}")
        if path not in closure:
            closure.add(path)
            frontier.extend(todo[path])
    require(closure == set(src), "A proof module is unreachable from Solution")
    print(f"Building once with up to {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        done = set()
        while todo:
            ready = sorted(p for p, deps in todo.items() if deps <= done)
            require(ready, "Missing imports or a cycle")
            jobs = []
            for path in ready:
                out = (lib / path).with_suffix(".olean")
                out.parent.mkdir(exist_ok=True, parents=True)
                jobs.append((str(path), ["-o", str(out), str(path)]))
            batches(pool, jobs)
            for path in ready:
                done.add(path)
                todo.pop(path)
                print(f"Built {path}", flush=True)
        targets = cfg["theorem_names"]
        ax = Path("Axioms.lean")
        comp = Path("comparator.json")
        rest = work / "Restated.lean"
        rest.write_text(independent(targets))
        reports = batches(pool, [("axioms", [str(ax)]), ("independent", [str(rest)])])
        check_axioms(reports["axioms"], targets)
        check_axioms(reports["independent"], ["Restated." + t[3:] for t in targets])
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        batches(pool, [("interface", [f"--load-dynlib={lake}", "--run",
                                      "scripts/Interface.lean", str(comp)])])


if __name__ == "__main__":
    config, sources = audit()
    Path(".scratch").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=".scratch") as directory:
        check(Path(directory), config, sources)
    print("All local Lean checks passed.", flush=True)
