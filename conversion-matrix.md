<!-- This table is generated via [conversion-matrix.jq]. Do not edit directly. -->
<!-- Regenerate via `just conversion-matrix` instead. -->
| | from isize | from usize | from i8 | from u8 | from i16 | from u16 | from i32 | from u32 | from i64 | from u64 | from i128 | from u128 | from f32 | from f64 |
| :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: | :--: |
| to isize | `Identity` | `Narrow` | `Widen` | `Widen` | `Narrow`, `WidenStaticAssert`, `Widen` | `Widen`, `Narrow` | `Narrow`, `WidenStaticAssert` | `Narrow` | `WidenStaticAssert`, `Narrow` | `Narrow` | `Narrow` | `Narrow` | `ExactInt` | `ExactInt` |
| to usize | `NonNegative` | `Identity` | `NonNegative` | `Widen` | `NonNegative` | `WidenStaticAssert`, `Widen`, `Narrow` | *N/A* | `WidenStaticAssert`, `Narrow` | *N/A* | `Narrow`, `WidenStaticAssert` | *N/A* | `Narrow` | `ExactInt` | `ExactInt` |
| to i8 | `Narrow` | `Narrow` | `Identity` | *N/A* | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `ExactInt` | `ExactInt` |
| to u8 | *N/A* | `Narrow` | `NonNegative` | `Identity` | *N/A* | `Narrow` | *N/A* | `Narrow` | *N/A* | `Narrow` | *N/A* | `Narrow` | `ExactInt` | `ExactInt` |
| to i16 | `WidenStaticAssert`, `Narrow` | *N/A* | `Widen` | `Widen` | `Identity` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `ExactInt` | `ExactInt` |
| to u16 | *N/A* | `WidenStaticAssert`, `Narrow` | `NonNegative` | `Widen` | `NonNegative` | `Identity` | *N/A* | `Narrow` | *N/A* | `Narrow` | *N/A* | `Narrow` | `ExactInt` | `ExactInt` |
| to i32 | `WidenStaticAssert`, `Narrow` | *N/A* | `Widen` | `Widen` | `Widen` | `Widen` | `Identity` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `Narrow` | `ExactInt` | `ExactInt` |
| to u32 | *N/A* | `WidenStaticAssert`, `Narrow` | `NonNegative` | `Widen` | `NonNegative` | `Widen` | `NonNegative` | `Identity` | *N/A* | `Narrow` | *N/A* | `Narrow` | `ExactInt` | `ExactInt` |
| to i64 | `WidenStaticAssert`, `Narrow` | *N/A* | `Widen` | `Widen` | `Widen` | `Widen` | `Widen` | `Widen` | `Identity` | `Narrow` | `Narrow` | `Narrow` | `ExactInt` | `ExactInt` |
| to u64 | *N/A* | `WidenStaticAssert`, `Narrow` | `NonNegative` | `Widen` | `NonNegative` | `Widen` | `NonNegative` | `Widen` | `NonNegative` | `Identity` | *N/A* | `Narrow` | `ExactInt` | `ExactInt` |
| to i128 | `WidenStaticAssert` | `WidenStaticAssert` | `Widen` | `Widen` | `Widen` | `Widen` | `Widen` | `Widen` | `Widen` | `Widen` | `Identity` | `Narrow` | `ExactInt` | `ExactInt` |
| to u128 | *N/A* | *N/A* | `NonNegative` | `Widen` | `NonNegative` | `Widen` | `NonNegative` | `Widen` | `NonNegative` | `Widen` | `NonNegative` | `Identity` | `ExactInt` | `ExactInt` |
| to f32 | `ExactFloat` | `ExactFloat` | `WidenFloat` | `WidenFloat` | `WidenFloat` | `WidenFloat` | `ExactFloat` | `ExactFloat` | `ExactFloat` | `ExactFloat` | `ExactFloat` | `ExactFloat` | `Identity` | *N/A* |
| to f64 | `ExactFloat` | `ExactFloat` | `WidenFloat` | `WidenFloat` | `WidenFloat` | `WidenFloat` | `WidenFloat` | `WidenFloat` | `ExactFloat` | `ExactFloat` | `ExactFloat` | `ExactFloat` | `Widen` | `Identity` |
