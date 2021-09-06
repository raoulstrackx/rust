#!/bin/bash -ex

# Compile compiler
cd /checkout/obj
#echo ${SCRIPT}
echo ${RUST_CONFIGURE_ARGS}
python3 ../x.py build --build x86_64-unknown-linux-musl
#python3 ../x.py build --target x86_64-unknown-linux-musl
#python3 ../x.py build --target x86_64-unknown-linux-fortanixvme 

# Install rustup
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
source /cargo/env

# Test compiler
cd /checkout/obj
rustup toolchain link vme build/x86_64-unknown-linux-musl/stage1
cd /tmp
cargo new app
cd app
cargo +vme run --target x86_64-unknown-linux-fortanixvme

# To rebuild stdlib
#python3 ../x.py build library/std --target x86_64-unknown-linux-fortanixvme
