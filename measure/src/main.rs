//! Independent judge of Vow's scripts: Amaru's Plutus evaluator with mainnet costs.
//!
//! Reads one evaluation per line, `<script hex> [<argument CBOR hex> ...]`, and answers each with
//! `ok <cpu> <mem>` or `fail <cpu> <mem> <reason>`.

use amaru_kernel::{PlutusVersion, protocol_version::PROTOCOL_VERSION_11};
use amaru_uplc::{
    arena::Arena,
    binder::DeBruijn,
    data::PlutusData,
    flat,
    machine::{CostModel, ExBudget},
    program::Program,
    term::Term,
};
use std::io::{BufRead, Write};

const COSTS: &str = include_str!("../mainnet-costs.txt");

fn main() {
    let costs: Vec<i64> = COSTS
        .lines()
        .map(|line| line.split(' ').next().unwrap().parse().unwrap())
        .collect();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for line in std::io::stdin().lock().lines() {
        let answer = judge(&costs, &line.unwrap()).unwrap_or_else(|e| {
            let reason: String = e.chars().take(160).collect();
            format!("fail 0 0 {}", reason.replace('\n', " "))
        });
        writeln!(out, "{answer}").unwrap();
    }
}

fn judge(costs: &[i64], line: &str) -> Result<String, String> {
    let mut parts = line.split_whitespace();
    let script = hex::decode(parts.next().ok_or("empty line")?).map_err(|e| e.to_string())?;
    let arena = Arena::new();
    let flat_bytes = unwrap_cbor_bytes(&script)?;
    let (program, rest): (&Program<DeBruijn>, usize) =
        flat::decode(&arena, flat_bytes, PlutusVersion::V3, PROTOCOL_VERSION_11).map_err(|e| format!("{e:?}"))?;
    if rest > 0 {
        return Err("trailing bytes".into());
    }
    let mut applied = program;
    for argument in parts {
        let cbor = hex::decode(argument).map_err(|e| e.to_string())?;
        let data = PlutusData::from_cbor(&arena, &cbor).map_err(|e| e.to_string())?;
        applied = applied.apply(&arena, Term::data(&arena, data));
    }
    let model = CostModel::new(PlutusVersion::V3, PROTOCOL_VERSION_11, costs);
    let result = applied.eval(&arena, model, ExBudget::default());
    let spent = &result.info.consumed_budget;
    let (verdict, reason) = match result.error() {
        None if result.is_unit() => ("ok", String::new()),
        None => ("value", String::new()),
        Some(e) => ("fail", format!(" {e:?}").chars().take(120).collect()),
    };
    Ok(format!("{verdict} {} {}{}", spent.cpu, spent.mem, reason.replace('\n', " ")))
}

/// Scripts are stored on chain as flat bytes wrapped in one CBOR byte string.
fn unwrap_cbor_bytes(script: &[u8]) -> Result<&[u8], String> {
    let header = match script.first() {
        Some(0x40..=0x57) => 1,
        Some(0x58) => 2,
        Some(0x59) => 3,
        _ => return Err("not a CBOR byte string".into()),
    };
    script.get(header..).ok_or("truncated script".into())
}
