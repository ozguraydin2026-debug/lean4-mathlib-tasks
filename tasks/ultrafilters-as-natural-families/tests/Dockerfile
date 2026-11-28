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

# Unprivileged user that compiles the submission.
RUN useradd --create-home --shell /usr/sbin/nologin builder

# Grader project: the task's definitions, the original statement file and the checker.
WORKDIR /grader
COPY grader/ /grader/
RUN elan toolchain install "$(cat lean-toolchain)" \
 && elan default "$(cat lean-toolchain)" \
 && TC=$(ls -d /opt/elan/toolchains/*) \
 && ln -sf "$TC/bin/lean" /usr/local/bin/lean \
 && ln -sf "$TC/bin/lake" /usr/local/bin/lake \
 && lake exe cache get \
 && lake build \
 && lake env printenv LEAN_PATH > /grader/lean_path \
 && LEAN_PATH="$(cat /grader/lean_path)" lean -R /grader -o /grader/Statement.olean /grader/Statement.lean \
 && chown -R root:root /grader /opt/elan \
 && chmod -R go-w /grader /opt/elan \
 && chmod -R a+rX /grader /opt/elan
