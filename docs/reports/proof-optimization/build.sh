#!/bin/bash
set -euo pipefail
export CARGO_PROFILE_RELEASE_DEBUG=0
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-8}
cargo build --locked --release -p vlean-plan --bin vlean-plan --example census_prove -p vlean-verify --bin vlean-verify -p vlean-trace --bin vlean-certify "$@"
