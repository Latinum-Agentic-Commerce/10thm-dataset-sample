FROM ubuntu:22.04

# Install dependencies
RUN apt-get update && apt-get install -y \
    curl \
    git \
    cmake \
    python3 \
    python3-pip \
    && rm -rf /var/lib/apt/lists/*

# Install elan (Lean version manager)
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain leanprover/lean4:v4.27.0

# Add elan to PATH
ENV PATH="/root/.elan/bin:${PATH}"

# Create app directory
WORKDIR /app

# Copy project files
COPY lakefile.lean /app/lakefile.lean
COPY lean-toolchain /app/lean-toolchain
COPY lakefile.toml /app/lakefile.toml

# Build Mathlib cache
RUN lake update && lake exe cache get

# Create solution directory for oracle agent
# Harbor's docker compose cp copies solution/ INTO /solution/, creating /solution/solution/
# Create a wrapper bash script that fixes the paths before running commands
RUN mkdir -p /solution && \
    mv /bin/bash /bin/bash.real && \
    echo '#!/bin/bash.real' > /bin/bash && \
    echo 'if [ -d "/solution/solution" ] && [ ! -f "/solution/solve.sh" ]; then' >> /bin/bash && \
    echo '    ln -sf /solution/solution/* /solution/ 2>/dev/null || true' >> /bin/bash && \
    echo 'fi' >> /bin/bash && \
    echo 'exec /bin/bash.real "$@"' >> /bin/bash && \
    chmod +x /bin/bash

# Set working directory
WORKDIR /app
