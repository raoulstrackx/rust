#!/bin/bash -ex

#rm -rf rust
#git clone https://github.com/raoulstrackx/rust.git
#cd rust
#git checkout origin/raoul/vme-toolchain
#git log -n2
#git submodule update --init --recursive

./src/ci/docker/run.sh dist-x86_64-vme

#rustup toolchain link vme build/x86_64-unknown-linux-musl/stage1
#cargo +vme run --target x86_64-unknown-linux-fortanixvme

