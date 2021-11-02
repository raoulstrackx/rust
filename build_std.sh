#!/bin/bash -ex
repo_root=$(readlink -f $(dirname "${BASH_SOURCE[0]}"))

source ~/Documents/roche/toolchain/shell/env

pushd ${repo_root}/library/std
cargo clean
CC=musl-gcc RUSTFLAGS="-Clink-self-contained=yes" cargo +nightly-2021-09-08-x86_64-unknown-linux-gnu build --locked --target /home/raoul/Documents/roche/toolchain/rust/rustup/toolchains/nightly-2021-09-08-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-fortanixvme/x86_64-unknown-linux-fortanixvme.json
popd
