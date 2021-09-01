#!/bin/bash -ex

root="$(realpath "$(dirname "${BASH_SOURCE[0]}")")"
pushd ${root}

git submodule update --init --recursive

#./src/ci/docker/run.sh dist-x86_64-vme

# Starts a bash environment instead of building the compiler.
# TIP: execute `${SCRIPT}` to build the compiler
./src/ci/docker/run.sh dist-x86_64-vme --dev

popd
