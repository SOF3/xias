# xias
[![GitHub actions](https://github.com/SOF3/xias/workflows/CI/badge.svg)](https://github.com/SOF3/xias/actions?query=workflow%3ACI)
[![crates.io](https://img.shields.io/crates/v/xias.svg)](https://crates.io/crates/xias)
[![crates.io](https://img.shields.io/crates/d/xias.svg)](https://crates.io/crates/xias)
[![docs.rs](https://docs.rs/xias/badge.svg)](https://docs.rs/xias)
[![GitHub](https://img.shields.io/github/last-commit/SOF3/xias)](https://github.com/SOF3/xias)
[![GitHub](https://img.shields.io/github/stars/SOF3/xias?style=social)](https://github.com/SOF3/xias)

> xias: E**x**plic-t **i**ntention **as** numeric conversions

How to convert an integer to another integer type in Rust? Do not `as T`.
Depending on the input and output types, this would mean different things:
- truncating 131 to 3
- wrapping from -128 to 128
- truncating -3.3 to -3
- losing precision from 3.1415926535897931 to 3.14159274

Or maybe you actually meant:
- the conversion is actually lossless for all values I care (implicit value assumptions)
- who runs a shooter game in 16-bit systems anyway? how could `u32 as usize` even wrap? (implicit target assumptions)
- I wanted to clamp 131 to 128 instead

xias provides explicitly named alternatives for these scenarios:
- `number.checked_*` to *check* your value assumptions and get an `Option`
- `number.strict_*` to *panic* if the assumptions fail
- or simply `number.*` to `debug_assert` assumptions only and YOLO in release
- Addition functions like `.non_negative_or_wrap`, `.clamped_floor_int`, etc for infallible behavior

See [conversion-matrix](conversion-matrix.md) for the table of conversions.
