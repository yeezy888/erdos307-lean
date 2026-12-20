#!/bin/bash
set -eu
: "${CUDA_ROOT:=/usr/local/cuda}"
g++ -std=gnu++20 -O3 -march=native -fopenmp src/accel.cpp -I"$CUDA_ROOT/include" -L"${CUDA_LIB:-$CUDA_ROOT/lib64}" -Wl,-rpath,"${CUDA_LIB:-$CUDA_ROOT/lib64}" -l:libnvrtc.so.13 -l:libcuda.so.1 -o accel
