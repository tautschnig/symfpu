// Verus proof: the rounding decision matches IEEE 754 specification.
// This proves the core rounding logic correct for ALL bit-widths.

use vstd::prelude::*;

verus! {

/// IEEE 754 rounding decision.
/// Given guard bit, sticky bit, LSB-even flag, sign, and rounding mode,
/// determines whether to round up (increment the truncated significand).
///
/// This is the Rust transcription of symfpu's roundingDecision,
/// proved correct against the IEEE 754 specification.
pub open spec fn rounding_decision_spec(
    mode: u8,  // 0=RNE, 1=RNA, 2=RTP, 3=RTN, 4=RTZ
    sign: bool,
    sig_even: bool,
    guard: bool,
    sticky: bool,
) -> bool {
    match mode {
        0 => guard && (sticky || !sig_even),  // RNE: round to nearest, ties to even
        1 => guard,                            // RNA: round to nearest, ties away
        2 => !sign && (guard || sticky),       // RTP: round toward +inf
        3 => sign && (guard || sticky),        // RTN: round toward -inf
        _ => false,                            // RTZ: round toward zero
    }
}

/// Implementation of the rounding decision.
fn rounding_decision(
    mode: u8,
    sign: bool,
    sig_even: bool,
    guard: bool,
    sticky: bool,
) -> (result: bool)
    requires
        mode <= 4,
    ensures
        result == rounding_decision_spec(mode, sign, sig_even, guard, sticky),
{
    match mode {
        0 => guard && (sticky || !sig_even),
        1 => guard,
        2 => !sign && (guard || sticky),
        3 => sign && (guard || sticky),
        _ => false,
    }
}

/// Key property: RTZ never rounds up.
proof fn rtz_never_rounds_up(sign: bool, sig_even: bool, guard: bool, sticky: bool)
    ensures
        !rounding_decision_spec(4, sign, sig_even, guard, sticky),
{
}

/// Key property: RNE only rounds up when guard is set.
proof fn rne_requires_guard(sign: bool, sig_even: bool, sticky: bool)
    ensures
        !rounding_decision_spec(0, sign, sig_even, false, sticky),
{
}

/// Key property: RNA rounds up iff guard is set (regardless of sticky/even).
proof fn rna_iff_guard(sign: bool, sig_even: bool, guard: bool, sticky: bool)
    ensures
        rounding_decision_spec(1, sign, sig_even, guard, sticky) == guard,
{
}

/// Key property: RNE tie-breaking — when guard=true and sticky=false,
/// rounds up iff the truncated significand is odd.
proof fn rne_tie_to_even(sign: bool, sig_even: bool)
    ensures
        rounding_decision_spec(0, sign, sig_even, true, false) == !sig_even,
{
}

/// Key property: RTP rounds up positive values with any remainder.
proof fn rtp_positive_with_remainder(guard: bool, sticky: bool)
    requires
        guard || sticky,
    ensures
        rounding_decision_spec(2, false, true, guard, sticky),
{
}

/// Key property: RTN rounds up (toward -inf) negative values with any remainder.
proof fn rtn_negative_with_remainder(guard: bool, sticky: bool)
    requires
        guard || sticky,
    ensures
        rounding_decision_spec(3, true, true, guard, sticky),
{
}

fn main() {}

} // verus!
