# Cargo.lock recovery

Run this action after installing the job's Rust toolchain and before any Cargo commands.
It validates dependency resolution with `cargo metadata --locked`, removes an invalid
lockfile, regenerates it, and validates the result before continuing. Resolution errors
that regeneration cannot fix still fail the job.

Repairs use a single-line commit message, with author and committer `iglbot`
(`<iglbot@byjonas.dev>`). Branch and PR builds update the source branch. Tag builds
create an `iglbot/cargo-lock-<sha>` branch and a repair PR without moving the tag.
Protected branches also receive a repair PR if direct updates are rejected.
Concurrent identical repairs are accepted; changed lockfiles or manifests are not overwritten.

`IGLBOT_TOKEN` should belong to iglbot and have contents and pull-request write access.
The workflow falls back to `github.token` for same-repository updates. GitHub does not
pass secrets to fork PR workflows, so fork repairs require a token available to that run
with write access to the fork. The action fails explicitly if it cannot persist a repair.
