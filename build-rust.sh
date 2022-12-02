#!/bin/bash -ex

cd /tmp
pushd $(mktemp -d)
#rm -rf rust
git clone https://github.com/raoulstrackx/rust.git
cd rust
git checkout origin/raoul/vme-toolchain
git log -n2
git submodule update --init --recursive

./src/ci/docker/run.sh dist-x86_64-vme --dev
#/scripts/install-fortanixvme-toolchain.sh
#(execute ${SCRIPT} within container)

# (within container)
#cd /checkout/obj
#curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
#source /cargo/env
#rustup toolchain link vme build/x86_64-unknown-linux-musl/stage1
#cd /tmp
#cargo new app
#cd app
#cargo +vme run --target x86_64-unknown-linux-fortanixvme

#python3 ../x.py build library/std --target x86_64-unknown-linux-fortanixvme
