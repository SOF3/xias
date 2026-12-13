//! Explicit numeric type conversions.

#![no_std]

use core::any::type_name;
use core::fmt;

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
            $($(#[doc = $remediate_doc:literal])* $remediate_name:ident: |$remediate_pat:ident| $remediate_block:tt)*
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
                $doc, ($($remediate_doc)*),
                $remediate_pat, $remediate_block
            );)*
        }
    }
}

macro_rules! remediate_sig {
    ($Pascal:ident, $name:ident, $base_doc:literal, ($($docs:literal)*), $pat:ident, $block:tt) => {
        #[doc = $base_doc]
        $(#[doc = $docs])*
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
            $($(#[doc = $remediate_doc:literal])* $remediate_name:ident: |$remediate_pat:ident| $remediate_block:tt)*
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
            { $(($remediate_name, $remediate_pat, $remediate_block))* }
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
            $(($remediate_name:ident, $remediate_pat:ident, $remediate_block:tt))*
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
    widen Widen {
        "Widen an integer losslessly.",
        "Infallible.";
        {
            u8 -> (
                u8, u16, u32, u64, u128, usize,
                i16, i32, i64, i128, isize,
            );
            u16 -> (
                u16, u32, u64, u128, usize,
                i32, i64, i128, isize,
            );
            u32 -> (u32, u64, u128, i64, i128);
            u64 -> (u64, u128, i128);
            u128 -> (u128);
            i8 -> (
                i16, i32, i64, i128, isize,
            );
            i16 -> (
                i32, i64, i128, isize,
            );
            i32 -> (i32, i64, i128);
            i64 -> (i64, i128);
            i128 -> (i128);
        }
        |_i| { true }
        |i| { @let v = @as_target(i); v }
        remediations {}
    }
    non_negative NonNegative {
        "Convert a signed integer into an unsigned integer, assuming it is unsigned.",
        "The number must be non-negative.";
        {
            i8 -> (u8, u16, u32, u64, u128, usize);
            i16 -> (u16, u32, u64, u128, usize);
            i32 -> (u32, u64, u128);
            i64 -> (u64, u128);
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
            u128 -> (u64, u32, u16, u8, usize);
            u64 -> (u32, u16, u8, usize);
            u32 -> (u16, u8, usize);
        }
        |i| {
            @const TARGET_MAX = @target_assoc_const(MAX);
            @const SOURCE_MAX = @as_source(TARGET_MAX);
            #[allow(clippy::absurd_extreme_comparisons, reason = "usize is conditionally impossible")]
            {
                i <= SOURCE_MAX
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
}
