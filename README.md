# Quantum behaviors requiring the full number of Bob settings

Private review package for a proposed affirmative answer to the exact finite-parameter question in [Zambrini Cruzeiro and Gisin, §11](https://arxiv.org/html/2611.37893v1#S11). The manuscript gives a written proof. Its finite rational tests and Lean support lemmas have distinct verification scopes.

- `manuscript.pdf` and `manuscript.tex` contain the theorem, measurements, finite-dimensional model, all deletion decompositions, and quantitative bounds.
- `certify.py` uses Python 3 and the standard library. Run `python3 certify.py --emit fresh.json`. Compare `fresh.json` with `deletion-certificates.json`. A strategy lists deterministic Alice and Bob responses. Row j of the deletion weights gives a local model after omitting Bob setting j, using the surviving coordinates of the reported behavior. Settings and outcomes are zero-indexed.
- `LocalPerturbation.lean` verifies the probability-vector update, coordinate interpolation, and lifting to a facet hyperplane in Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake env lean /absolute/path/to/LocalPerturbation.lean` inside the pinned 4.33.1 Mathlib environment. The full Bell theorem depends on the published facet theorem and has no end-to-end Lean certificate.
- `replay.log` and `lean-replay.log` record the corresponding checks. Run `shasum -a 256 -c SHA256SUMS` to verify the package.

MathLab is a project label. Substantive AI assistance covered discovery, proof development, reconstruction, code, formalization, and drafting. This package is staged for private review. Public release, licensing, contributor declarations, and messages to experts await approval. No human peer review or definitive priority has been established.
