# Official CI kernel certificate: run 45471060800 on commit 453d22f9

`kernel-certificate-run45471060800.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 14959746230) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/frohmanian-tether-sdiff/actions/runs/45471060800 (conclusion: success)
- Commit: 453d22f9d380042517e5e4f8e0d74a7e06c73ec5 (main, "Merge pull request #22 from BenFrohman/feat/r3-bkm-continuation")
- Run date: 2026-11-24 13:31 CT (19:31 UTC)
- Artifact expires on GitHub: 2027-02-22
- Zip SHA-256: 0a313bf48427d8d6f2d0f19c2d47ba5859a2b1ecf479bf07bc246c8fb4e82944

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 453d22f9 are identical to those on `main` when this file was added.

Contents (23 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.files, KernelCertificateAudit_BKMPillar.lean, KernelCertificateAudit_FrohmanianTether.lean, README.md, SHA256SUMS, axioms.raw.txt, axioms.txt, build-scratch.log, build.log, commit.txt, coverage.txt, environment.txt, lake-build.log, lake-manifest.json, lake-manifest.json.sha256, lake-manifest.json.sha256sum, lean-toolchain, leanchecker.txt, mathlib-rev.txt, modules.txt, scratch-axioms-all.txt, sorry-scan.txt, versions.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8390 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 1904 theorems in 91 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 153 of 153 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 42909211506, run 42909284785, run 42910656109, run 42910656114, run 43107567565, run 43158531834, run 43928069777, run 43928116535, run 43932523196, run 43937873684) are unchanged and kept as history.
