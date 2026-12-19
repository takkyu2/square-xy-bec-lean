FROM debian:bookworm-slim@sha256:7c7b2c966bc9ee8cedfeef67e0e279108992c77681fa595db4a9d65c06ccc587
ENV DEBIAN_FRONTEND=noninteractive
RUN printf 'Acquire::Retries "3";\n' > /etc/apt/apt.conf.d/80xy && \
    nice -n 10 apt-get update && \
    nice -n 10 apt-get install -y --no-install-recommends git python3 python3-jsonschema \
      ca-certificates curl zstd libgmp10 bubblewrap time && \
    useradd -m --uid 1000 --shell /bin/bash proof && \
    install -o proof -g proof -d /work /opt/lean /work/project /run/user
ENV PATH=/opt/lean/bin:$PATH LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 \
    OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 VERIFY_JOBS=2 JOBS=2
WORKDIR /work/project
USER proof
CMD ["/bin/cat"]
