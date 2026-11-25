//! Compare a verified empty-rooted claim to a locally interpreted challenge.
use eyre::{ensure, Result, WrapErr};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, HashMap},
    path::Path,
};
use vlean_verify::{wire, Export, ExportName};

#[derive(Deserialize)]
pub struct Config {
    pub challenge_module: String,
    solution_module: String,
    pub theorem_names: Vec<String>,
    pub permitted_axioms: Vec<String>,
    definition_names: Option<Vec<String>>,
    external_kernels: Option<BTreeMap<String, Vec<String>>>,
    enable_nanoda: Option<bool>,
    #[serde(flatten)]
    unknown: BTreeMap<String, serde::de::IgnoredAny>,
}

impl Config {
    pub fn read(path: &Path) -> Result<Self> {
        let config: Self = serde_json::from_reader(wire::open_input(path)?)
            .wrap_err_with(|| format!("read configuration {path:?}"))?;
        for key in config.unknown.keys() {
            eprintln!("warning: unknown comparator configuration key {key:?}");
        }
        ensure!(
            !config.theorem_names.is_empty(),
            "theorem_names must contain a theorem"
        );
        ensure!(
            config.definition_names.as_ref().is_none_or(Vec::is_empty),
            "definition_names is unsupported"
        );
        ensure!(
            config
                .external_kernels
                .as_ref()
                .is_none_or(BTreeMap::is_empty),
            "external_kernels is unsupported"
        );
        ensure!(
            config.enable_nanoda != Some(true),
            "enable_nanoda is unsupported"
        );
        for name in [&config.challenge_module, &config.solution_module]
            .into_iter()
            .chain(&config.theorem_names)
            .chain(&config.permitted_axioms)
        {
            name.parse::<ExportName>()
                .wrap_err_with(|| format!("invalid name {name:?}"))?;
        }
        Ok(config)
    }
}

pub fn compare(export: &Export, config: &Config, claim: &Path) -> Result<Vec<String>> {
    let mut targets = Vec::new();
    let mut allowed = HashMap::new();
    for name in &config.theorem_names {
        let (address, info) = export
            .challenge_theorem(&name.parse()?)
            .wrap_err_with(|| format!("challenge theorem {name:?}"))?;
        targets.push((name, address, info));
    }
    for name in &config.permitted_axioms {
        let addr = export
            .permitted_axiom(&name.parse()?)
            .wrap_err_with(|| format!("permitted axiom {name:?}"))?;
        allowed.insert(addr, name);
    }
    let verified = wire::verify(claim, &Default::default()).map_err(|e| {
        if e.is::<wire::InitialRequired>() {
            eyre::eyre!("comparator requires a claim from the empty accumulator; use vlean aggregate to compose the base and extension before opening the claim")
        } else {
            e
        }
    })?;
    let mut lines = Vec::new();
    for &(name, addr, info) in &targets {
        let opening = verified
            .proven
            .iter()
            .find(|p| (p.address, p.info) == (addr, info))
            .ok_or_else(|| {
                eyre::eyre!(
                    "missing opening for the statement of {name:?} (address {addr}, info {info})"
                )
            })?;
        let names = opening
            .axioms
            .iter()
            .map(|a| {
                allowed
                    .get(a)
                    .map_or_else(|| a.to_string(), |n| n.escape_debug().to_string())
            })
            .collect::<Vec<_>>();
        lines.push(format!(
            "Theorem {} {addr} axioms=[{}]",
            name.escape_debug(),
            names.join(",")
        ));
    }
    for p in &verified.proven {
        for ax in &p.axioms {
            if !allowed.contains_key(ax) {
                let name = export
                    .axiom_label(*ax)
                    .map(|name| format!("{name:?} "))
                    .unwrap_or_default();
                let target = targets
                    .iter()
                    .find(|(_, a, i)| (*a, *i) == (p.address, p.info))
                    .map(|(name, _, _)| format!("{name:?} "))
                    .unwrap_or_default();
                eyre::bail!(
                    "opening {target}{} uses axiom {name}{ax} outside permitted_axioms",
                    p.address
                );
            }
        }
    }
    Ok(lines)
}
