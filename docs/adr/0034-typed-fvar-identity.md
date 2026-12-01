# Recorded free variables keep kernel identity and are never guessed

Status: Accepted

## Context
DESIGN.md section 11.4 says how the recorder maps kernel free variables to `fvar(d, A)`. Under decision 94, identical carried types at the same level denote the same variable on the wire. In the arena, however, two kernel locals can share a descriptor and still be distinct. The recorder must not confuse the two kinds of identity.

## Decision
- The mapping is typed, and it keeps arena identity separately from the fv-level. Two kernel variables may have the same `(d, A)` descriptor and still be distinct locals.
- `fvb` resolves free-variable bounds through explicit mappings and carried types. An unknown variable is an error. It is never read as a local-context index.
- Ambient kernel variables are registered explicitly (`register_fvar`, `TypeChecker::register_recording_fvar`), after every variable in their type. A live mapping cannot be reassigned, and the level is never guessed.
- `proof_binder` reuses a witness: each subject, including the carried types of its locals, lies below `d`, so a previously allocated witness at `d` is fresh for this opening. Explicit ambient variables and independently allocated family locals keep their kernel identities. When the kernel local carries exactly the raw type (read in the referring row's scope), the handle is reused along with the wire identity, so that optional premises comparing expressions in one scope agree.

## Consequences
Identity bugs appear as recorder errors, not as a certificate that conflates two variables. Callers that create locals outside the recording path must register them first.

## Code
- `crates/vlean-trace/src/emission/fvars.rs` module, `Recording::fvb`, `register_fvar`, `open_binder`, `proof_binder`
- `crates/vlean-trace/src/tc.rs` `register_recording_fvar`
