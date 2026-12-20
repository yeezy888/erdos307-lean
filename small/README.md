# When one side is small

Zi Ye and Weiqi Tao · Supplement to Section 7

The two Chinese notes give the continued-fraction inequalities, prefix trees, endpoint tests and branch counts underlying the external bounds for sides of size four and five. They preserve the notation of the early joint work. The three-prime bound was strengthened subsequently as described in the [preprint](../paper/Ye_Tao_Erdos307_EN.pdf).

1. [Changing the reference primes in the continued-fraction comparison](bounds.md)
2. [Complete branches for a five-prime side](five.md)

Run `python3 -B recheck.py all` here to repeat the integer checks in a temporary directory and compare with the logs. Modes `quick`, `small`, `five` and `level61` select parts of that run. The last is an early height calculation. See [the later height certificates](../base/det61/README.md). The C++ parts require C++17, 128-bit integer support and GMP with C++ bindings. Set `GMP_PREFIX` or `CXX` for a nonstandard installation. Run Python with assertions enabled.

The programs provide external arithmetic checks. The [formal three- and four-prime statements](../base/Erdos307.lean) have their own hypotheses and bounds.
