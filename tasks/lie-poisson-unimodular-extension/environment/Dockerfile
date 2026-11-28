FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git procps \
 && rm -rf /var/lib/apt/lists/*

# elan in a system location. lean and lake are also linked into /usr/local/bin,
# so they work for processes that start without the ENV lines below.
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none

WORKDIR /app
COPY project/ /app/
RUN elan toolchain install "$(cat lean-toolchain)" \
 && elan default "$(cat lean-toolchain)" \
 && TC=$(ls -d /opt/elan/toolchains/*) \
 && ln -sf "$TC/bin/lean" /usr/local/bin/lean \
 && ln -sf "$TC/bin/lake" /usr/local/bin/lake \
 && lake exe cache get \
 && lake build \
 && chmod -R a+rX /opt/elan
