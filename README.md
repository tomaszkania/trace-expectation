# The matrix trace is the expectation of the numerical values — Lean 4 formalisation

[![Lean Action CI](https://github.com/tomaszkania/trace-expectation/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tomaszkania/trace-expectation/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 / Mathlib formalisation of

> **Tomasz Kania**, *A short proof of the fact that the matrix trace is the expectation of the
> numerical values*, [arXiv:1402.4272](https://arxiv.org/abs/1402.4272).

For a complex `n × n` matrix `A` with normalised trace `tr A = (a₁₁ + ⋯ + aₙₙ)/n`,

```
(1)   tr A = ∫_{‖x‖=1} ⟨Ax, x⟩ μ(dx),
```

where `μ` is the normalised surface measure on the unit sphere of `ℂⁿ`. The paper proves (1) from
two facts of linear algebra: the normalised trace is the only linear functional `f` with
`f(I) = 1` and `f(AB) = f(BA)` (Lemma 1), and every matrix is a linear combination of unitaries
(Lemma 2). The right-hand side of (1) is linear, takes the value `1` at `I`, and is invariant
under `A ↦ U*AU` for unitary `U` because `μ` is.

The formal statement of (1) is `TraceExpectation.Matrix.trace_eq_integral` in
`TraceExpectation/Main.lean`:

```lean
theorem Matrix.trace_eq_integral {n : ℕ} [NeZero n] (μ : Measure (EuclideanSpace ℂ (Fin n)))
    [μ.IsAddHaarMeasure] (A : Matrix (Fin n) (Fin n) ℂ) :
    (n : ℂ)⁻¹ * A.trace = ∫ x, ⟪(x : EuclideanSpace ℂ (Fin n)), Matrix.toEuclideanLin A x⟫_ℂ
      ∂(sphereMeasure μ)
```

It follows from the coordinate-free version `TraceExpectation.trace_eq_integral`, which holds for
every linear map `T` on a non-zero finite-dimensional complex inner product space `E`:

```lean
theorem trace_eq_integral (T : E →ₗ[ℂ] E) :
    (Module.finrank ℂ E : ℂ)⁻¹ * LinearMap.trace ℂ E T =
      ∫ x, ⟪(x : E), T x⟫_ℂ ∂(sphereMeasure μ)
```

Mathlib's inner product is conjugate-linear in the first variable, so the paper's `⟨Ax, x⟩` is
`⟪x, A x⟫` here.

Everything is proved with no `sorry`, no extra hypotheses and no axioms beyond Lean's standard
ones (`propext`, `Classical.choice`, `Quot.sound`). Run `lake env lean scripts/CheckAxioms.lean`
to check.

## The surface measure

`sphereMeasure μ` is the normalised version of Mathlib's `μ.toSphere`, the surface measure on the
unit sphere given by the cone construction `μ.toSphere s = dim E · μ((0, 1) · s)`. For Lebesgue
measure this is the usual surface measure. Here `μ` can be any additive Haar measure on `E`, and
`sphereMeasure_eq` proves that the result does not depend on the choice.

## Contents

| Paper | Lean | File |
|---|---|---|
| Lemma 1 (the uniqueness of the trace, left as an exercise in the paper) | `Matrix.eq_normalisedTrace`, `LinearMap.eq_normalisedTrace`, and the unnormalised forms `…eq_trace_of_mul_comm` | `TraceUnique.lean` |
| Lemma 2 | `Matrix.lemma2`, `lemma2` (Mathlib's `CStarAlgebra.span_unitary`, whose proof uses the same unitary `A + i(I − A²)^{1/2}` as the paper) | `Main.lean` |
| Invariance of `μ` under unitaries | `addHaar_image_of_norm_map`, `measurePreserving_sphereMap` | `SphereMeasure.lean` |
| `f(I) = 1`, `f(AB) = f(BA)` | `expectation_one`, `expectation_mul_unitary`, `expectation_mul_comm` | `Main.lean` |
| Equation (1) | `trace_eq_integral`, `Matrix.trace_eq_integral` | `Main.lean` |

The invariance step is proved for every real-linear isometry of `E`, not only for unitaries of
determinant one. A Haar measure is preserved by any linear isometry, because such a map sends the
unit ball onto itself and so has `|det| = 1`. The paper's reduction to `det U = 1` is therefore
not needed.

## Building

```bash
lake exe cache get   # optional: download prebuilt Mathlib
lake build
lake env lean scripts/CheckAxioms.lean
```

The project uses Lean `v4.36.0` and Mathlib `v4.36.0`.

## Licence

Apache 2.0. See `LICENSE`.
