FROM rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba AS rocq
FROM makarius/isabelle@sha256:9bd33b183c399327c5d554fc8cde27c29b5d2b20cdc6fe7a604caa3f951018fc
USER root
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates camlp5 curl git libcamlp-streams-ocaml-dev libgmp10 libnum-ocaml-dev \
    libzarith-ocaml-dev make ocaml ocaml-findlib python3 zstd && rm -rf /var/lib/apt/lists/*
RUN git init /opt/hol-light && git -C /opt/hol-light fetch --depth 1 https://github.com/jrh13/hol-light.git ff7ffc7342651e8d367e83fb3e6d8bf9ffdb4c10 && \
    git -C /opt/hol-light checkout --detach FETCH_HEAD && make -C /opt/hol-light
RUN curl -fL --retry 3 -o /tmp/lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst && \
    echo '7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  /tmp/lean.tar.zst' | sha256sum -c - && \
    mkdir /opt/lean && tar -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean && rm /tmp/lean.tar.zst
COPY --from=rocq /home/rocq/.opam/4.14.2+flambda /home/rocq/.opam/4.14.2+flambda
ENV PATH="/opt/lean/bin:${PATH}" \
    COQC_BIN=/source/reproducibility/rocq-compile \
    ISABELLE_BIN=/home/isabelle/Isabelle/bin/isabelle \
    HOL_LIGHT_BIN=/opt/hol-light/hol.sh LINE_EDITOR=env
WORKDIR /source
ENTRYPOINT ["sh", "/source/reproducibility/check.sh"]
