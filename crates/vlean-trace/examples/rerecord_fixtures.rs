//! Read the declaration names from saved certificates and re-record them from a Lean export.
use std::{error::Error, fs, io::BufReader, path::PathBuf};
use vlean_cert::{Certificate, Format, NameComponent};
use vlean_trace::{certificate, env};

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args_os().skip(1);
    let export = args
        .next()
        .ok_or("expected --names or a Lean export path")?;
    let fixtures = args.map(PathBuf::from).collect::<Vec<_>>();
    if fixtures.is_empty() {
        return Err("expected at least one binary certificate fixture".into());
    }
    let mut selections = Vec::new();
    for path in fixtures {
        let saved = Certificate::read(
            BufReader::new(fs::File::open(&path)?),
            Format::Bincode,
            1 << 26,
        )?;
        let mut names = Vec::new();
        for id in saved.exports {
            let slot = saved
                .slots
                .rows
                .iter()
                .find(|slot| slot.id(saved.slots.providers) == Some(id))
                .ok_or("missing exported fixture slot")?;
            let name = slot
                .node
                .name_components
                .iter()
                .map(|component| match component {
                    NameComponent::Str(text) | NameComponent::Num(text) => text.clone(),
                })
                .collect::<Vec<_>>()
                .join(".");
            names.push(name);
        }
        selections.push((path, names));
    }
    if export == "--names" {
        for (_, names) in selections {
            for name in names {
                println!("{name}");
            }
        }
        return Ok(());
    }

    let export = fs::read(export)?;
    let mut source = vlean_import::Import::new();
    source.read(export.as_slice())?;
    let mut output = Vec::new();
    for (path, names) in selections {
        let (environment, decls) = env::load(export.as_slice())?;
        let boundary = certificate::Boundary::from_export(&environment, &decls, &mut source)?;
        let cert = certificate::emit_selected(environment, decls, boundary, &names)?;
        vlean_refcheck::check(&cert)?;
        let mut bytes = Vec::new();
        cert.write(&mut bytes, Format::Bincode)?;
        output.push((path, bytes));
    }
    for (path, bytes) in output {
        if fs::read(&path)? != bytes {
            fs::write(&path, bytes)?;
            eprintln!("re-recorded {}", path.display());
        }
    }
    Ok(())
}
