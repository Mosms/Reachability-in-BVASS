# OpenTimestamps evidence

## Automatic receipts for pushed commits

Code branch pushes run **Timestamp pushed commits**.
Each newly introduced commit gets its own receipt. The workflow timestamps
the exact bytes of the Git commit object, which identifies its file tree and
parents. OpenTimestamps calendars receive only cryptographic commitments. Repository files stay on GitHub.

Receipts are stored as `<commit>.commit.ots` on the `ots-evidence` branch of
the receiving repository. This branch keeps the receipts after the Actions
artifacts expire. The workflow skips branch deletions and tag pushes. It uses
the push's before and after revisions and skips commits with existing receipts.
This repository uses SHA-256 Git object IDs.

To verify a receipt, fetch the evidence branch from the repository that
received the push. Use Git Bash or another shell that preserves bytes during
redirection.

```sh
sha=$(git rev-parse HEAD)
git fetch origin ots-evidence
git cat-file commit "$sha" > "$sha.commit"
git show "FETCH_HEAD:$sha.commit.ots" > "$sha.commit.ots"
ots upgrade "$sha.commit.ots"
ots verify "$sha.commit.ots"
```

An initial receipt may still be waiting for Bitcoin confirmation. Upgrading
adds the block attestation when available, and independent verification uses
a synced Bitcoin Core node.

## SSH commit signatures

Run the following from the repository root to verify a commit by the recorded signer.

```sh
git -c gpg.ssh.allowedSignersFile=.github/ots/allowed_signers verify-commit <commit>
```
