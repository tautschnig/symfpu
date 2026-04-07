//! Cross-language test: compare Rust executable backend against C++ simpleExecutable.
//! Outputs binary tables in the same format as symfpu_table.cpp.

use symfpu_rs::backends::executable::{Exec, UBV};
use symfpu_rs::traits::*;
use symfpu_rs::unpacked_float::UnpackedFloat;
use symfpu_rs::packing;
use std::io::Write;

fn rm_of_int(i: u32) -> RoundingMode {
    match i {
        0 => RoundingMode::RNE,
        1 => RoundingMode::RNA,
        2 => RoundingMode::RTP,
        3 => RoundingMode::RTN,
        4 => RoundingMode::RTZ,
        _ => RoundingMode::RNE,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: {} <mw> <ew> <op> [rm]", args[0]);
        std::process::exit(1);
    }
    let mw: u64 = args[1].parse().unwrap();
    let ew: u64 = args[2].parse().unwrap();
    let op = &args[3];
    let rmi: u32 = if args.len() > 4 { args[4].parse().unwrap() } else { 0 };

    let fmt = FPFormat::new(ew, mw + 1);
    let pw = fmt.packed_width();
    let n = 1u64 << pw;
    let rm = rm_of_int(rmi);
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());

    let up = |a: u64| -> UnpackedFloat<Exec> {
        packing::unpack::<Exec>(&fmt, &UBV::new(pw, a))
    };
    let pk = |u: &UnpackedFloat<Exec>| -> u16 {
        packing::pack::<Exec>(&fmt, u).contents() as u16
    };

    match op.as_str() {
        "roundtrip" => {
            for a in 0..n { out.write_all(&pk(&up(a)).to_le_bytes()).unwrap(); }
        }
        "neg" => {
            for a in 0..n {
                let r = symfpu_rs::sign::negate::<Exec>(&fmt, &up(a));
                out.write_all(&pk(&r).to_le_bytes()).unwrap();
            }
        }
        "abs" => {
            for a in 0..n {
                let r = symfpu_rs::sign::absolute::<Exec>(&fmt, &up(a));
                out.write_all(&pk(&r).to_le_bytes()).unwrap();
            }
        }
        "add" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let r = symfpu_rs::add::add::<Exec>(&fmt, &rm, &ua, &up(b), &true);
                    out.write_all(&pk(&r).to_le_bytes()).unwrap();
                }
            }
        }
        "mul" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let r = symfpu_rs::multiply::multiply::<Exec>(&fmt, &rm, &ua, &up(b));
                    out.write_all(&pk(&r).to_le_bytes()).unwrap();
                }
            }
        }
        "div" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let r = symfpu_rs::divide::divide::<Exec>(&fmt, &rm, &ua, &up(b));
                    out.write_all(&pk(&r).to_le_bytes()).unwrap();
                }
            }
        }
        "sqrt" => {
            for a in 0..n {
                let r = symfpu_rs::sqrt::sqrt::<Exec>(&fmt, &rm, &up(a));
                out.write_all(&pk(&r).to_le_bytes()).unwrap();
            }
        }
        "fma" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let ub = up(b);
                    for c in 0..n {
                        let r = symfpu_rs::fma::fma::<Exec>(&fmt, &rm, &ua, &ub, &up(c));
                        out.write_all(&pk(&r).to_le_bytes()).unwrap();
                    }
                }
            }
        }
        "rem" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let r = symfpu_rs::remainder::remainder::<Exec>(&fmt, &ua, &up(b));
                    out.write_all(&pk(&r).to_le_bytes()).unwrap();
                }
            }
        }
        "compare" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let ub = up(b);
                    let is_nan_a = symfpu_rs::classify::is_nan::<Exec>(&fmt, &ua);
                    let is_nan_b = symfpu_rs::classify::is_nan::<Exec>(&fmt, &ub);
                    let v: i16 = if is_nan_a || is_nan_b { 2 }
                        else if symfpu_rs::compare::less_than::<Exec>(&fmt, &ua, &ub) { -1 }
                        else if symfpu_rs::compare::ieee754_equal::<Exec>(&fmt, &ua, &ub) { 0 }
                        else { 1 };
                    out.write_all(&v.to_le_bytes()).unwrap();
                }
            }
        }
        "max" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let r = symfpu_rs::compare::max::<Exec>(&fmt, &ua, &up(b), &false);
                    out.write_all(&pk(&r).to_le_bytes()).unwrap();
                }
            }
        }
        "min" => {
            for a in 0..n {
                let ua = up(a);
                for b in 0..n {
                    let r = symfpu_rs::compare::min::<Exec>(&fmt, &ua, &up(b), &false);
                    out.write_all(&pk(&r).to_le_bytes()).unwrap();
                }
            }
        }
        "rti" => {
            for a in 0..n {
                let r = symfpu_rs::convert::round_to_integral::<Exec>(&fmt, &rm, &up(a));
                out.write_all(&pk(&r).to_le_bytes()).unwrap();
            }
        }
        _ => { eprintln!("Unknown op: {}", op); std::process::exit(1); }
    }
}
