//! Pack and unpack IEEE 754 bit patterns to/from UnpackedFloat.

use crate::traits::*;
use crate::unpacked_float::*;
use crate::operations::*;
use std::ops::Not;

/// Unpack a packed IEEE 754 bit-vector into an UnpackedFloat.
pub fn unpack<B: Backend>(fmt: &FPFormat, packed: &B::UBV) -> UnpackedFloat<B> {
    let p_width = fmt.packed_width();
    let ex_width = fmt.packed_exponent_width();
    let sig_width = fmt.packed_significand_width();

    // Extract fields
    let packed_sig = packed.extract(sig_width - 1, 0);
    let packed_exp = packed.extract(sig_width + ex_width - 1, sig_width);
    let sign = packed.extract(p_width - 1, sig_width + ex_width).is_all_ones();

    // Prepare normal and subnormal cases
    let unpacked_ex_width = UnpackedFloat::<B>::exponent_width(fmt);
    let unpacked_sig_width = UnpackedFloat::<B>::significand_width(fmt);

    let biased_exp = packed_exp.extend(unpacked_ex_width - ex_width).to_signed()
        - UnpackedFloat::<B>::bias(fmt);

    let sig_with_leading_zero = packed_sig.extend(unpacked_sig_width - sig_width);
    let sig_with_leading_one = UnpackedFloat::<B>::leading_one(unpacked_sig_width)
        | sig_with_leading_zero.clone();

    let uf_normal = UnpackedFloat::new(sign.clone(), biased_exp, sig_with_leading_one);
    let uf_subnormal_base = UnpackedFloat::new(
        sign.clone(),
        UnpackedFloat::<B>::min_normal_exponent(fmt),
        sig_with_leading_zero.clone(),
    );

    // Classify
    let zero_exp = packed_exp.is_all_zeros();
    let ones_exp = packed_exp.is_all_ones();
    let zero_sig = sig_with_leading_zero.is_all_zeros();

    let is_zero = zero_exp.and(&zero_sig);
    let is_subnormal = zero_exp.and(&zero_sig.clone().not());
    let is_normal = zero_exp.clone().not().and(&ones_exp.clone().not());
    let is_inf = ones_exp.and(&zero_sig.clone());
    let is_nan = ones_exp.and(&zero_sig.not());

    // Splice together
    let uf = ite_unpacked::<B>(
        &is_nan,
        &UnpackedFloat::make_nan(fmt),
        &ite_unpacked::<B>(
            &is_inf,
            &UnpackedFloat::make_inf(fmt, sign.clone()),
            &ite_unpacked::<B>(
                &is_zero,
                &UnpackedFloat::make_zero(fmt, sign.clone()),
                &ite_unpacked::<B>(
                    &is_subnormal.not(),
                    &uf_normal,
                    &uf_subnormal_base.normalise_up(),
                ),
            ),
        ),
    );

    uf
}

/// Pack an UnpackedFloat into a packed IEEE 754 bit-vector.
pub fn pack<B: Backend>(fmt: &FPFormat, uf: &UnpackedFloat<B>) -> B::UBV {
    let packed_ex_width = fmt.packed_exponent_width();
    let packed_sig_width = fmt.packed_significand_width();

    // Sign
    let packed_sign = B::UBV::from_prop(uf.get_sign());

    // Exponent
    let in_normal = uf.in_normal_range(fmt, &B::Prop::new(true));
    let in_subnormal = in_normal.clone().not();

    let biased_exp = uf.get_exponent().clone() + UnpackedFloat::<B>::bias(fmt);
    let packed_biased_exp = biased_exp.to_unsigned().extract(packed_ex_width - 1, 0);

    let max_exp = B::UBV::all_ones(packed_ex_width);
    let min_exp = B::UBV::zero(packed_ex_width);

    let has_max_exp = uf.get_nan().or(uf.get_inf());
    let has_min_exp = uf.get_zero().or(&in_subnormal);
    let has_fixed_exp = has_max_exp.or(&has_min_exp);

    let packed_exp = B::ite_ubv(
        &has_fixed_exp,
        &B::ite_ubv(&has_max_exp, &max_exp, &min_exp),
        &packed_biased_exp,
    );

    // Significand
    let unpacked_sig = uf.get_significand();
    let drop_leading_one = unpacked_sig.extract(packed_sig_width - 1, 0);

    let subnormal_amount = uf.get_subnormal_amount(fmt);
    let sa_unsigned = subnormal_amount.to_unsigned();
    let shift = if sa_unsigned.width() <= unpacked_sig.width() {
        sa_unsigned.match_width(unpacked_sig)
    } else {
        sa_unsigned.resize(unpacked_sig.width())
    };
    let corrected_subnormal = (unpacked_sig.clone() >> shift).extract(packed_sig_width - 1, 0);

    let nan_pattern = UnpackedFloat::<B>::leading_one(packed_sig_width);
    let has_fixed_sig = uf.get_nan().or(&uf.get_inf().or(uf.get_zero()));

    let packed_sig = B::ite_ubv(
        &has_fixed_sig,
        &B::ite_ubv(uf.get_nan(), &nan_pattern, &B::UBV::zero(packed_sig_width)),
        &B::ite_ubv(&in_normal, &drop_leading_one, &corrected_subnormal),
    );

    // Assemble
    packed_sign.append(&packed_exp).append(&packed_sig)
}
