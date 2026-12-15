//! E**x**plicit-**i**ntention **as** numeric conversions.
//!
//! xias provides explicitly named alternatives for these scenarios:
//! - `number.checked_*` to *check* your value assumptions and get an `Option`
//! - `number.strict_*` to *panic* if the assumptions fail
//! - or simply `number.*` to `debug_assert` assumptions only and YOLO in release
//! - Addition functions like `.non_negative_or_wrap`, `.clamped_floor_int`, etc for infallible behavior
//!
//! # Conversion table
#![doc = include_str!("../conversion-matrix.md")]

#![cfg_attr(not(feature = "std"), no_std)]

use core::any::type_name;
use core::fmt;
use core::mem::size_of;
use core::num::FpCategory;

macro_rules! define {
    (
        $($name:ident $Pascal:ident $body:tt)*
    ) => {
        /// Extension trait for xias methods.
        pub trait Xias: Sized + Copy + fmt::Debug {
            $(method_sigs!($name $Pascal $body);)*
        }

        $(pair_trait!($name $Pascal $body);)*

        impl_xias! {
            u8 u16 u32 u64 u128 usize
            i8 i16 i32 i64 i128 isize
            f32 f64
        }
    }
}

macro_rules! method_sigs {
    ($snake:ident $Pascal:ident {
        $doc:literal, $prereq:literal;
        $conversions:tt
        |$validate_pat:ident| $validate_block:tt
        |$convert_pat:ident| $convert_block:tt
        remediations {
            $($(#[$remediate_meta:meta])* $remediate_name:ident: |$remediate_pat:ident| $remediate_block:tt)*
        }
        $(special_trait_items $special_trait_items:ident;)?
        $(special_impl_items $special_impl_items:ident;)?
        $(before_monomorphize $before_monomorphize:tt)?
    }) => {
        pastey::paste! {
            #[doc = $doc]
            ///
            /// Returns `None` if the prerequisite is not satisfied.
            ///
            /// # Prerequisites
            #[doc = $prereq]
            #[inline]
            fn [< checked_ $snake >]<T>(self) -> Option<T>
            where
                Self: $Pascal<T>,
            {
                const { $(invoke_block!(Self, T, $before_monomorphize);)? }
                self.validate().then(|| self.convert())
            }

            #[doc = $doc]
            /// Panics when the prerequisite is not satisfied.
            ///
            /// # Prerequisites
            #[doc = $prereq]
            ///
            /// # Panics
            /// **Always** panics when the prerequisite is not satisfied.
            #[inline]
            fn [< strict_ $snake >]<T>(self) -> T
            where
                Self: $Pascal<T>,
            {
                const { $(invoke_block!(Self, T, $before_monomorphize);)? }
                if !self.validate() {
                    panic!(
                        "{} prerequisites not satisfied on {:?} during conversion from {} to {}: {}",
                        stringify!($snake), self, type_name::<Self>(), type_name::<T>(), $prereq,
                    )
                }
                self.convert()
            }

            #[doc = $doc]
            /// The behavior when the prerequisite is unsatisfied is **unspecified**.
            ///
            /// # Prerequisites
            #[doc = $prereq]
            ///
            /// # Panics
            /// Panics when `debug_assertions` is enabled and the prerequisite is not satisfied.
            #[inline]
            fn $snake<T>(self) -> T
            where
                Self: $Pascal<T>,
            {
                const { $(invoke_block!(Self, T, $before_monomorphize);)? }
                #[cfg(debug_assertions)] {
                    if !self.validate() {
                        panic!(
                            "{} prerequisites not satisfied on {:?} during conversion from {} to {}: {}",
                            stringify!($snake), self, type_name::<Self>(), type_name::<T>(), $prereq,
                        )
                    }
                }
                self.convert()
            }

            $(remediate_sig!(
                $Pascal, $remediate_name,
                $doc, ($(($remediate_meta))*),
                $remediate_pat, $remediate_block
            );)*
        }
    }
}

macro_rules! remediate_sig {
    ($Pascal:ident, $name:ident, $base_doc:literal, ($(($meta:meta))*), $pat:ident, $block:tt) => {
        #[doc = $base_doc]
        $(#[$meta])*
        fn $name<T>(self) -> T
        where
            Self: $Pascal<T>,
        {
            if self.validate() {
                self.convert()
            } else {
                pastey::paste! {
                    self.[< remediation_ $name >]().convert()
                }
            }
        }
    };
}

macro_rules! pair_trait {
    ($snake:ident $Pascal:ident {
        $doc:literal, $prereq:literal;
        $conversions:tt
        |$validate_pat:ident| $validate_block:tt
        |$convert_pat:ident| $convert_block:tt
        remediations {
            $($(#[$remediate_meta:meta])* $remediate_name:ident: |$remediate_pat:ident| $remediate_block:tt)*
        }
        $(special_trait_items $special_trait_items:ident;)?
        $(special_impl_items $special_impl_items:ident;)?
        $(before_monomorphize $before_monomorphize:tt)?
    }) => {
        #[doc = concat!("See [`Xias::checked_", stringify!($snake), "`]")]
        pub trait $Pascal<T>: Sized {
            $($special_trait_items!();)?

            #[doc(hidden)]
            fn validate(self) -> bool;

            #[doc(hidden)]
            fn convert(self) -> T;

            $(
                pastey::paste! {
                    #[doc(hidden)]
                    $(#[$remediate_meta])*
                    fn [< remediation_ $remediate_name >](self) -> Self;
                }
            )*
        }

        impl_conversions!(
            $Pascal,
            $validate_pat,
            $validate_block,
            $convert_pat,
            $convert_block,
            $conversions;
            { $(($remediate_name, $remediate_pat, $remediate_block, ($(($remediate_meta))*)))* }
            special_impl_items { $($special_impl_items)? }
        );
    };
}

macro_rules! impl_conversions {
    (
        $Pascal:ident,
        $validate_pat:ident, $validate_block:tt,
        $convert_pat:ident, $convert_block:tt,
        {
            $($source:ident -> ($($target:ident),* $(,)?);)*
        };
        $remediate:tt
        special_impl_items $special_impl_items:tt
    ) => {
        $(
            $(
                impl_conversion!(
                    $Pascal, $source, $target,
                    $validate_pat, $validate_block,
                    $convert_pat, $convert_block;
                    $remediate
                    special_impl_items $special_impl_items
                );
            )*
        )*
    }
}

macro_rules! impl_conversion {
    (
        $Pascal:ident, $source:ident, $target:ident,
        $validate_pat:ident, $validate_block:tt,
        $convert_pat:ident, $convert_block:tt;
        {
            $((
                $remediate_name:ident,
                $remediate_pat:ident,
                $remediate_block:tt,
                ($(($remediate_meta:meta))*)
            ))*
        }
        special_impl_items { $($special_impl_items:ident)? }
    ) => {
        impl $Pascal<$target> for $source {
            $($special_impl_items!($source, $target);)?

            fn validate(self) -> bool {
                invoke_block!($source, $target, self, $validate_pat, $validate_block)
            }

            fn convert(self) -> $target {
                invoke_block!($source, $target, self, $convert_pat, $convert_block)
            }

            $(
                pastey::paste! {
                    $(#[$remediate_meta])*
                    fn [< remediation_ $remediate_name >](self) -> Self {
                        invoke_block!($source, $target, self, $remediate_pat, $remediate_block)
                    }
                }
            )*
        }
    };
}

macro_rules! invoke_block {
    ($source:ident, $target:ident, { $($body:tt)* }) => {
        invoke_block_pushdown! {
            [$source, $target, nil]
            { $($body)* } -> {}
        }
    };
    ($source:ident, $target:ident, $recv:ident, $pat:ident, { $($body:tt)* }) => {
        invoke_block_pushdown! {
            [$source, $target, $recv]
            { $($body)* } -> { let $pat = $recv; }
        }
    };
}

macro_rules! invoke_block_pushdown {
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @as_source($from:expr);
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: $source = ($from as $source) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @as_target($from:expr);
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: $target = ($from as $target) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @source_assoc_const($const_ident:ident $(: $ty:ty)?);
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: first_type!($($ty,)? $source,) = ($source::$const_ident) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @target_assoc_const($const_ident:ident $(: $ty:ty)?);
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: first_type!($($ty,)? $target,) = ($target::$const_ident) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @source_stringify;
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: &str = (stringify!($source)) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @target_stringify;
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: &str = (stringify!($target)) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @source_size_bytes;
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: usize = (size_of::<$source>()) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        {
            @$let_const:tt $to:ident = @target_size_bytes;
            $($body:tt)*
        } -> { $($accum:tt)* }
    ) => {
        invoke_block_pushdown_assign! {
            [$source, $target, $recv]
            { $($body)* } -> { $($accum)* }
                + { $let_const $to: usize = (size_of::<$target>()) }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        { $($body:tt)* } -> { $($accum:tt)* }
    ) => {
        {
            $($accum)* $($body)*
        }
    }
}

macro_rules! first_type {
    ($first:ty, $($rest:ty,)*) => {
        $first
    };
}

macro_rules! invoke_block_pushdown_assign {
    (
        [$source:ident, $target:ident, $recv:ident]
        { $($body:tt)* } -> { $($accum:tt)* } + { let $to:ident: $ty:ty = $from:tt }
    ) => {
        invoke_block_pushdown! {
            [$source, $target, $recv]
            { $($body)* } -> {
                $($accum)*
                let $to: $ty = $from;
            }
        }
    };
    (
        [$source:ident, $target:ident, $recv:ident]
        { $($body:tt)* } -> { $($accum:tt)* } + { const $to:ident: $ty:ty = $from:tt }
    ) => {
        invoke_block_pushdown! {
            [$source, $target, $recv]
            { $($body)* } -> {
                $($accum)*
                const $to: $ty = $from;
            }
        }
    };
}

macro_rules! impl_xias {
    ($($ty:ident)*) => {
        $(
            impl Xias for $ty {}
        )*
    };
}

macro_rules! widen_static_assert_special_trait_items {
    () => {
        const SOURCE_BITS: u32;
        const TARGET_BITS: u32;
    };
}

macro_rules! widen_static_assert_special_impl_items {
    ($source:ident, $target:ident) => {
        const SOURCE_BITS: u32 = $source::BITS;
        const TARGET_BITS: u32 = $target::BITS;
    };
}

define! {
    identity Identity {
        "Identity function, for completeness only.",
        "Infallible.";
        {
            u8 -> (u8);
            u16 -> (u16);
            u32 -> (u32);
            u64 -> (u64);
            u128 -> (u128);
            usize -> (usize);
            i8 -> (i8);
            i16 -> (i16);
            i32 -> (i32);
            i64 -> (i64);
            i128 -> (i128);
            isize -> (isize);
            f32 -> (f32);
            f64 -> (f64);
        }
        |_i| { true }
        |i| { @let v = @as_target(i); v }
        remediations {}
    }
    widen Widen {
        "Widen an integer losslessly.",
        "Infallible.";
        {
            u8 -> (
                u16, u32, u64, u128, usize,
                i16, i32, i64, i128, isize,
            );
            u16 -> (
                u32, u64, u128, usize,
                i32, i64, i128, isize,
            );
            u32 -> (u64, u128, i64, i128);
            u64 -> (u128, i128);
            i8 -> (
                i16, i32, i64, i128, isize,
            );
            i16 -> (
                i32, i64, i128, isize,
            );
            i32 -> (i64, i128);
            i64 -> (i128);
            f32 -> (f64);
        }
        |_i| { true }
        |i| { @let v = @as_target(i); v }
        remediations {}
    }
    non_negative NonNegative {
        "Convert a signed integer into an unsigned integer of the same or wider type, assuming it is unsigned.",
        "The number must be non-negative.";
        {
            i8 -> (u8, u16, u32, u64, u128, usize);
            i16 -> (u16, u32, u64, u128, usize);
            i32 -> (u32, u64, u128);
            i64 -> (u64, u128);
            i128 -> (u128);
            isize -> (usize);
        }
        |i| { i >= 0 }
        |i| { @let v = @as_target(i); v }
        remediations {
            /// Clamps the number to zero if it is negative.
            non_negative_or_clamped: |i| {
                if i < 0 { 0 } else { i }
            }
        }
    }
    narrow Narrow {
        "Convert an integer to a smaller type with the same sign, assuming the actual value is small enough to fit.",
        "The number must fit in the smaller type.";
        {
            u128 -> (u64, u32, u16, u8, usize, i128, i64, i32, i16, i8, isize);
            u64 -> (u32, u16, u8, usize, i64, i32, i16, i8, isize);
            u32 -> (u16, u8, usize, i32, i16, i8, isize);
            u16 -> (u8, usize, i16, i8, isize);
            usize -> (u64, u32, u16, u8, i8, isize);
            i128 -> (i64, i32, i16, i8, isize);
            i64 -> (i32, i16, i8, isize);
            i32 -> (i16, i8, isize);
            i16 -> (i8, isize);
            isize -> (i64, i32, i16, i8);
        }
        |i| {
            @const TARGET_MAX = @target_assoc_const(MAX);
            @const TARGET_MAX_AS_SOURCE = @as_source(TARGET_MAX);
            #[allow(clippy::absurd_extreme_comparisons, reason = "usize is conditionally impossible")]
            {
                i <= TARGET_MAX_AS_SOURCE
            }
        }
        |i| {
            @let v = @as_target(i);
            v
        }
        remediations {
            /// Clamps the number to the range if it overflows.
            narrow_or_clamped: |i| {
                @const TARGET_MAX = @target_assoc_const(MAX);
                @const SOURCE_MAX = @as_source(TARGET_MAX);
                #[allow(clippy::absurd_extreme_comparisons, reason = "usize is conditionally impossible")]
                {
                    if i > SOURCE_MAX { SOURCE_MAX } else { i }
                }
            }
            /// Wraps the number to the range, preserving the least significant bits.
            narrow_or_wrap: |i| {
                // rely on the `@as_target` conversion directly
                i
            }
        }
    }
    widen_static_assert WidenStaticAssert {
        "Convert an integer to an equal-sized or wider type, asserting at compile time that the conversion must be lossless.",
        "Infallible at runtime. Fails at compile time if the target architecture has a wider source type.";
        {
            usize -> (u16, u32, u64, i128);
            u16 -> (usize);
            u32 -> (usize);
            u64 -> (usize);

            isize -> (i16, i32, i64, i128);
            i16 -> (isize);
            i32 -> (isize);
            i64 -> (isize);
        }
        |_i| { true }
        |i| {
            @let v = @as_target(i);
            v
        }
        remediations {}
        special_trait_items widen_static_assert_special_trait_items;
        special_impl_items widen_static_assert_special_impl_items;
        before_monomorphize {
            @let source_bits = @source_assoc_const(SOURCE_BITS: u32);
            @let target_bits = @source_assoc_const(TARGET_BITS: u32);
            assert!(source_bits <= target_bits, "Cannot widen integer type infallibly on this target architecture");
        }
    }
    widen_float WidenFloat {
        "Convert an integer losslessly to a float with a mantissa wider than the integer itself.",
        "Infallible.";
        {
            u8 -> (f32, f64);
            u16 -> (f32, f64);
            u32 -> (f64);
            i8 -> (f32, f64);
            i16 -> (f32, f64);
            i32 -> (f64);
        }
        |_i| { true }
        |i| {
            @let v = @as_target(i);
            v
        }
        remediations {}
    }
    exact_float ExactFloat {
        "Converts an integer to a float, assuming it can be exactly represented in the mantissa.",
        "The integer must be strictly less than `1 << MANTISSA_DIGITS` of the target float. \
        Large integers that can be represented precisely are currently not allowed for \
        implementation simplicity, but may be changed to be allowed in the future.";
        {
            u32 -> (f32);
            u64 -> (f32, f64);
            u128 -> (f32, f64);
            usize -> (f32, f64);
            i32 -> (f32);
            i64 -> (f32, f64);
            i128 -> (f32, f64);
            isize -> (f32, f64);
        }
        |i| {
            @const SOURCE_BITS = @source_assoc_const(BITS: u32);
            @const MANTISSA_DIGITS = @target_assoc_const(MANTISSA_DIGITS: u32);

            if SOURCE_BITS < MANTISSA_DIGITS {
                // the entire integer is within mantissa range.
                true
            } else {
                let shifted = i >> MANTISSA_DIGITS;
                // If i is positive, any bits that make `i` greater than what can be represented in
                // the mantissa would result in a remnant bit that cannot be shifted.
                // It is impossible for the result to be all ones if i was positive
                // since at least the first MANTISSA_DIGITS bits must be zero.
                //
                // If source is signed and i is negative,
                // any number less than what can be reprsented in the mantissa
                // would require a zero bit in those more significant than MANTISSA_DIGITS,
                // so `shifted` would have a zero bit.
                // Otherwise all bits will remain as 1.
                shifted == 0 || shifted == !0
            }
        }
        |i| {
            @let v = @as_target(i);
            v
        }
        remediations {
            /// Converts an integer to a float, potentially losing precision to a greater value.
            lossy_float: |i| {
                // rely on the `@as_target` conversion directly
                i
            }
        }
    }
    exact_int ExactInt {
        "Converts a float to an integer, assuming it has an exact integer value.",
        "The float must represent an integer value within the range of the target type.";
        {
            f32 -> (
                u8, u16, u32, u64, u128, usize,
                i8, i16, i32, i64, i128, isize,
            );
            f64 -> (
                u8, u16, u32, u64, u128, usize,
                i8, i16, i32, i64, i128, isize,
            );
        }
        |f| {
            @const MANTISSA_DIGITS = @source_assoc_const(MANTISSA_DIGITS: u32);
            @const TARGET_BITS = @target_assoc_const(BITS: u32);
            @const SOURCE_BYTES = @source_size_bytes;
            @const TARGET_MIN = @target_assoc_const(MIN);
            const MANTISSA_BITS: u32 = MANTISSA_DIGITS - 1;
            const EXPONENT_BIAS: u16 = (1 << ((SOURCE_BYTES as u32) * 8 - MANTISSA_BITS - 2)) - 1;
            // downcast bits cosntants to u16 for convenient comparison
            const MANTISSA_BITS_U16: u16 = {
                assert!(MANTISSA_BITS <= u16::MAX as u32);
                MANTISSA_BITS as u16
            };
            const TARGET_BITS_U16: u16 = {
                assert!(SOURCE_BYTES * 8 <= u16::MAX as usize);
                assert!(TARGET_BITS <= u16::MAX as u32);
                TARGET_BITS as u16
            };

            // Float layout (msb to lsb): sign, exponent, mantissa (MANTISSA_DIGITS - 1)
            let bits = f.to_bits();
            let mantissa = bits & ((1 << MANTISSA_BITS) - 1);
            // `<< 1 >> 1` to zero the sign bit, then right-shift to remove the mantissa.
            // The result is the real exponent + bias.
            // To stick to unsigned numbers, we aren't going to subtract it for now.
            let exponent_plus_bias = bits << 1 >> 1 >> MANTISSA_BITS;

            let within_float = match f.classify() {
                FpCategory::Nan | FpCategory::Infinite => false,
                FpCategory::Zero | FpCategory::Subnormal => true,
                FpCategory::Normal => {
                    if TARGET_MIN == 0 {
                        // unsigned target

                        // For source f32 f with exponent n and mantissa 0<=m<2^23,
                        // f can be represented as 2^n + 2^{n-23} * m < 2^n + 2^n = 2^{n+1}.
                        // Thus n < k is the necessary and sufficient condition to test
                        // whether f can fit in an unsigned integer of k bits
                        // for unsigned target and positive source.

                        f >= 0.0 && exponent_plus_bias < (EXPONENT_BIAS + TARGET_BITS_U16).into()
                    } else {
                        // signed target

                        // For signed target, we consider `n < k - 1` for positive source,
                        // but additionally allow n == k-1 && m == 0 for negative source.
                        let negatable_range = exponent_plus_bias < (EXPONENT_BIAS + TARGET_BITS_U16 - 1).into();
                        let exactly_min = f < 0.0 && exponent_plus_bias == (EXPONENT_BIAS + TARGET_BITS_U16 - 1).into() && mantissa == 0;
                        negatable_range || exactly_min
                    }
                },
            };

            let is_integer = match f.classify() {
                FpCategory::Zero => true,
                FpCategory::Nan | FpCategory::Infinite  | FpCategory::Subnormal => false,
                FpCategory::Normal => {
                    // For source f32 f with exponent n and mantissa 0<=m<2^23,
                    // f = 0b1.[m] * 2^n = 1 [ first n bits of m ] . [remaining bits of m ].
                    // To test if f is an integer:
                    let typed_bias = EXPONENT_BIAS.into();
                    if exponent_plus_bias < typed_bias {
                        // Necessary condition: n >= 0 implies
                        // the implicit bit would be in the fraction part.
                        false
                    } else {
                        // exponent_plus_bias >= EXPONENT_BIAS as checked above
                        let exponent = exponent_plus_bias - typed_bias;
                        let typed_mantissa_bits = MANTISSA_BITS_U16.into();
                        if exponent >= typed_mantissa_bits {
                            // Sufficient condition: n >= 23 implies
                            // the entire mantissa is in the integer part.
                            true
                        } else {
                            // The first n bits of m are in the integer part, remaining are fractional.
                            // The fractional part must all be zero bits.

                            // exponent_plus_bias >= EXPONENT_BIAS as checked above
                            let fractional_bits = typed_mantissa_bits - exponent;
                            let fractional = mantissa & ((1 << fractional_bits) - 1);
                            fractional == 0
                        }
                    }
                }
            };

            within_float && is_integer
        }
        |f| {
            @let v = @as_target(f);
            v
        }
        remediations {
            /// Converts a float to an integer, truncating the fractional part
            /// and clamping to the integer range. Converts NaN to zero.
            clamping_trunc_int: |v| {
                // rely on the `@as_target` conversion directly
                v
            }

            /// Converts a float to an integer, rounding towards negative infinity
            /// and clamping to the integer range. Converts NaN to zero.
            #[cfg(feature = "std")]
            clamping_floor_int: |v| {
                // rely on the `@as_target` conversion directly
                v.floor()
            }

            /// Converts a float to an integer, rounding towards the nearest integer
            /// and clamping to the integer range. Converts NaN to zero.
            #[cfg(feature = "std")]
            clamping_round_int: |v| {
                // rely on the `@as_target` conversion directly
                v.round()
            }
        }
    }
}

#[cfg(test)]
mod tests;
