/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Kania
-/
module

public import TraceExpectation.TraceUnique
public import TraceExpectation.SphereMeasure
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The normalised trace is the expectation of the numerical values

Let `E` be a non-zero finite-dimensional complex inner product space and let `σ` be the
normalised surface measure on its unit sphere (`sphereMeasure μ`, for any additive Haar measure
`μ` on `E`; it does not depend on `μ`). For every linear map `T : E → E`,

`(1 / dim E) · Trace T = ∫_{‖x‖ = 1} ⟪x, T x⟫ dσ(x)`.

For `E = ℂⁿ` this is Equation (1) of the paper: `tr A = ∫_{‖x‖=1} ⟨Ax, x⟩ μ(dx)`. (Mathlib's
inner product is conjugate-linear in the *first* variable, so the paper's `⟨Ax, x⟩` is
`⟪x, A x⟫` here.)

The proof is the one in the paper: the right-hand side `f(T)` is linear, `f(1) = 1`, and
`f(TU) = f(UT)` for unitary `U` by the unitary invariance of `σ`; since every operator is a
linear combination of unitaries (Lemma 2), `f(TS) = f(ST)` for all `S, T`, and Lemma 1 gives
`f = tr`.

* `lemma2`, `Matrix.lemma2`: Lemma 2 (from Mathlib's `CStarAlgebra.span_unitary`).
* `expectation`: the linear functional `T ↦ ∫ ⟪x, T x⟫ dσ(x)`.
* `expectation_mul_comm`: `f(ST) = f(TS)`.
* `trace_eq_integral`: the main formula for operators.
* `Matrix.trace_eq_integral`: Equation (1) for complex `n × n` matrices.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

namespace TraceExpectation

/-! ### Lemma 2 -/

/-- **Lemma 2** (operator form). The unitaries span `B(E)` for a complex Hilbert space `E`. -/
theorem lemma2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Submodule.span ℂ (unitary (E →L[ℂ] E) : Set (E →L[ℂ] E)) = ⊤ :=
  CStarAlgebra.span_unitary _

/-- **Lemma 2.** Every complex `n × n` matrix is a linear combination of unitary matrices. -/
theorem Matrix.lemma2 (n : Type*) [Fintype n] [DecidableEq n] :
    Submodule.span ℂ (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) = ⊤ := by
  open scoped Matrix.Norms.L2Operator in
  exact CStarAlgebra.span_unitary _

/-- A finite-dimensional complex inner product space is complete. -/
theorem completeSpace_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

attribute [local instance] completeSpace_of_finiteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]

/-! ### The expectation functional -/

/-- The numerical value `x ↦ ⟪x, T x⟫` on the unit sphere. -/
def numericalValue (T : E →L[ℂ] E) (x : sphere (0 : E) 1) : ℂ := ⟪(x : E), T x⟫_ℂ

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_numericalValue (T : E →L[ℂ] E) : Continuous (numericalValue T) :=
  continuous_subtype_val.inner (T.continuous.comp continuous_subtype_val)

theorem integrable_numericalValue (T : E →L[ℂ] E) :
    Integrable (numericalValue T) (sphereMeasure μ) := by
  have h := (continuous_numericalValue T).continuousOn.integrableOn_compact
    (μ := sphereMeasure μ) isCompact_univ
  rwa [integrableOn_univ] at h

/-- The expectation of the numerical values, `f(T) = ∫_{‖x‖=1} ⟪x, T x⟫ dσ(x)`, as a linear
functional. -/
def expectation : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun T := ∫ x, numericalValue T x ∂(sphereMeasure μ)
  map_add' S T := by
    rw [← integral_add (integrable_numericalValue μ S) (integrable_numericalValue μ T)]
    congr 1; funext x
    simp [numericalValue, inner_add_right]
  map_smul' c T := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext x
    simp [numericalValue, inner_smul_right]

theorem expectation_apply (T : E →L[ℂ] E) :
    expectation μ T = ∫ x, ⟪(x : E), T x⟫_ℂ ∂(sphereMeasure μ) := rfl

theorem expectation_one : expectation μ 1 = 1 := by
  have h : ∀ x : sphere (0 : E) 1, numericalValue 1 x = 1 := fun x => by
    have hx : ‖(x : E)‖ = 1 := by simp
    simp [numericalValue, inner_self_eq_norm_sq_to_K, hx]
  rw [expectation, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [h]
  simp

/-- The real-linear isometric equivalence underlying a unitary. -/
def unitaryEquiv (u : unitary (E →L[ℂ] E)) : E ≃ₗ[ℝ] E :=
  (Unitary.linearIsometryEquiv u).toLinearEquiv.restrictScalars ℝ

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem unitaryEquiv_apply (u : unitary (E →L[ℂ] E)) (x : E) :
    unitaryEquiv u x = (u : E →L[ℂ] E) x := rfl

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem norm_unitaryEquiv (u : unitary (E →L[ℂ] E)) (x : E) : ‖unitaryEquiv u x‖ = ‖x‖ :=
  Unitary.norm_map u x

/-- `f(TU) = f(UT)` for unitary `U`: substitute `x = U* z`, using the unitary invariance of the
normalised surface measure. -/
theorem expectation_mul_unitary (T : E →L[ℂ] E) (u : unitary (E →L[ℂ] E)) :
    expectation μ (T * (u : E →L[ℂ] E)) = expectation μ ((u : E →L[ℂ] E) * T) := by
  have hmp := measurePreserving_sphereMap μ (unitaryEquiv u) (norm_unitaryEquiv u)
  have hpt : ∀ x : sphere (0 : E) 1, numericalValue (T * (u : E →L[ℂ] E)) x =
      numericalValue ((u : E →L[ℂ] E) * T) (sphereMap (unitaryEquiv u) (norm_unitaryEquiv u) x) := by
    intro x
    simp only [numericalValue, sphereMap, unitaryEquiv_apply]
    exact (Unitary.inner_map_map u _ _).symm
  change ∫ x, numericalValue (T * (u : E →L[ℂ] E)) x ∂(sphereMeasure μ) =
    ∫ x, numericalValue ((u : E →L[ℂ] E) * T) x ∂(sphereMeasure μ)
  simp_rw [hpt]
  rw [← integral_map hmp.measurable.aemeasurable
    (continuous_numericalValue _).aestronglyMeasurable, hmp.map_eq]

/-- `f(TS) = f(ST)` for all operators `S, T`, by Lemma 2. -/
theorem expectation_mul_comm (S T : E →L[ℂ] E) :
    expectation μ (T * S) = expectation μ (S * T) := by
  have hS : S ∈ Submodule.span ℂ (unitary (E →L[ℂ] E) : Set (E →L[ℂ] E)) := by
    rw [lemma2]; trivial
  induction hS using Submodule.span_induction with
  | mem x hx => exact expectation_mul_unitary μ T ⟨x, hx⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]

/-! ### The main formula -/

/-- **The normalised trace is the expectation of the numerical values.** For a linear map `T` on a
non-zero finite-dimensional complex inner product space `E`,
`(1 / dim E) · Trace T = ∫_{‖x‖=1} ⟪x, T x⟫ dσ(x)`, where `σ` is the normalised surface
measure. -/
theorem trace_eq_integral (T : E →ₗ[ℂ] E) :
    (Module.finrank ℂ E : ℂ)⁻¹ * LinearMap.trace ℂ E T =
      ∫ x, ⟪(x : E), T x⟫_ℂ ∂(sphereMeasure μ) := by
  let g : Module.End ℂ E →ₗ[ℂ] ℂ :=
    (expectation μ).comp (LinearMap.toContinuousLinearMap : (E →ₗ[ℂ] E) ≃ₗ[ℂ] E →L[ℂ] E).toLinearMap
  have hmul : ∀ S T : Module.End ℂ E, LinearMap.toContinuousLinearMap (S * T) =
      LinearMap.toContinuousLinearMap S * LinearMap.toContinuousLinearMap T := fun _ _ => rfl
  have hg1 : g 1 = 1 := by
    have : LinearMap.toContinuousLinearMap (1 : Module.End ℂ E) = 1 := rfl
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, this, expectation_one]
  have hg : ∀ S T, g (S * T) = g (T * S) := fun S T => by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, hmul]
    exact expectation_mul_comm μ _ _
  rw [← LinearMap.eq_normalisedTrace g hg1 hg T]
  rfl

/-- **Equation (1)** for complex `n × n` matrices (`n ≥ 1`): the normalised trace
`tr A = (a₁₁ + ⋯ + aₙₙ) / n` is the expectation of `x ↦ ⟨Ax, x⟩` over the unit sphere of `ℂⁿ`
with respect to the normalised surface measure (for any additive Haar measure `μ` on `ℂⁿ`, e.g.
Lebesgue measure). -/
theorem Matrix.trace_eq_integral {n : ℕ} [NeZero n] (μ : Measure (EuclideanSpace ℂ (Fin n)))
    [μ.IsAddHaarMeasure] (A : Matrix (Fin n) (Fin n) ℂ) :
    (n : ℂ)⁻¹ * A.trace = ∫ x, ⟪(x : EuclideanSpace ℂ (Fin n)), Matrix.toEuclideanLin A x⟫_ℂ
      ∂(sphereMeasure μ) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℂ), finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have h := TraceExpectation.trace_eq_integral μ (Matrix.toEuclideanLin A)
  rw [finrank_euclideanSpace_fin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
    LinearMap.toMatrix_toLin] at h
  rw [h, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Equation (1) for `3 × 3` matrices and the normalised surface measure induced by Mathlib's
canonical Haar measure on `ℂ³` (any other Haar measure gives the same `sphereMeasure`, by
`sphereMeasure_eq`). -/
example (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (A 0 0 + A 1 1 + A 2 2) / 3 = ∫ x, ⟪(x : EuclideanSpace ℂ (Fin 3)), Matrix.toEuclideanLin A x⟫_ℂ
      ∂(sphereMeasure (Measure.addHaar : Measure (EuclideanSpace ℂ (Fin 3)))) := by
  rw [← Matrix.trace_eq_integral, Matrix.trace_fin_three]
  push_cast
  ring

end TraceExpectation
