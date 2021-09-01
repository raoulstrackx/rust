#!/bin/bash -ex

root="$(realpath "$(dirname "${BASH_SOURCE[0]}")")"
pushd ${root}

git submodule update --init --recursive

#./src/ci/docker/run.sh dist-x86_64-vme
# Starts a bash environment instead of building the compiler.
# TIP: execute `${SCRIPT}` to build the compiler
#./src/ci/docker/run.sh dist-x86_64-vme --dev

./configure \
	--set=llvm.ninja=false\
	--set=rust.rpath=false\
	--enable-lld\
	--target=x86_64-unknown-linux-fortanixvme\
	--set=build.build-stage=1\
	--set=build.test-stage=1\
	--set=rust.debug-logging\
	--set=rust.incremental\
	--set=rust.backtrace-on-ice\
	--set=rust.channel=dev

./x.py build

#rustup toolchain link vme build/x86_64-unknown-linux-gnu/stage1

popd
