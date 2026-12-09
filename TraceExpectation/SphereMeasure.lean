/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Kania
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The normalised surface measure on the unit sphere

For an additive Haar measure `μ` on a non-zero finite-dimensional real normed space `E`,
Mathlib's `μ.toSphere` is the surface measure on the unit sphere obtained from the cone
construction: `μ.toSphere s = dim E · μ((0, 1) • s)`. For Lebesgue measure on Euclidean space
this is the usual surface measure.

* `sphereMeasure μ`: the normalised surface measure, a probability measure.
* `addHaar_image_of_norm_map`: an additive Haar measure is invariant under linear isometries.
* `measurePreserving_sphereMap`: the normalised surface measure is invariant under linear
  isometries (in particular, under unitaries of `ℂⁿ`, regarded as maps of the real
  `(2n - 1)`-sphere).
* `sphereMeasure_eq`: the normalised surface measure does not depend on the choice of `μ`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

noncomputable section

namespace TraceExpectation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalised surface measure on the unit sphere of `E` induced by `μ`. -/
def sphereMeasure (μ : Measure E) : Measure (sphere (0 : E) 1) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

variable (μ : Measure E) [μ.IsAddHaarMeasure]

instance [Nontrivial E] : IsProbabilityMeasure (sphereMeasure μ) where
  measure_univ := by
    rw [sphereMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 μ.toSphere_ne_zero)
      (measure_ne_top _ _)

/-- An additive Haar measure on a finite-dimensional real normed space is invariant under linear
isometries: such a map has `|det| = 1`, because it maps the unit ball onto itself. -/
theorem addHaar_image_of_norm_map (L : E ≃ₗ[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) (s : Set E) :
    μ (L '' s) = μ s := by
  let Li : E ≃ₗᵢ[ℝ] E := ⟨L, hL⟩
  have hball : (L : E →ₗ[ℝ] E) '' ball 0 1 = ball 0 1 := by
    have := Li.image_ball 0 1
    simpa [Li] using this
  have hdet := μ.addHaar_image_linearMap (L : E →ₗ[ℝ] E) (ball 0 1)
  rw [hball] at hdet
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (isOpen_ball.measure_pos μ ⟨0, by simp⟩).ne'
  have htop : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hone : ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| = 1 := by
    have h := hdet.symm
    rwa [ENNReal.mul_eq_right h0 htop] at h
  have := μ.addHaar_image_linearMap (L : E →ₗ[ℝ] E) s
  rwa [hone, one_mul] at this

omit [MeasurableSpace E] [BorelSpace E] in
/-- A linear isometry, restricted to the unit sphere. -/
def sphereMap (L : E ≃ₗ[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) :
    sphere (0 : E) 1 → sphere (0 : E) 1 :=
  fun x => ⟨L x, by simp [hL]⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_sphereMap (L : E ≃ₗ[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) :
    Continuous (sphereMap L hL) :=
  (L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cone over the preimage of `s` is the preimage of the cone over `s`. -/
theorem cone_preimage_sphereMap (L : E ≃ₗ[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (s : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap L hL ⁻¹' s) : Set E) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext z
  simp only [Set.mem_smul, mem_image, mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r, hr, L x, ⟨_, hx, rfl⟩, by simp⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hz⟩
    refine ⟨r, hr, L.symm y, ⟨⟨L.symm y, by simp [← hL (L.symm y)]⟩, ?_, rfl⟩, ?_⟩
    · convert hy using 1
      ext; simp [sphereMap]
    · apply L.injective
      rw [map_smul, L.apply_symm_apply, hz]

/-- The surface measure is invariant under linear isometries. -/
theorem map_sphereMap_toSphere (L : E ≃ₗ[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) :
    μ.toSphere.map (sphereMap L hL) = μ.toSphere := by
  have hm := (continuous_sphereMap L hL).measurable
  ext s hs
  rw [Measure.map_apply hm hs, μ.toSphere_apply' (hm hs), μ.toSphere_apply' hs,
    cone_preimage_sphereMap, ← L.image_symm_eq_preimage,
    addHaar_image_of_norm_map μ L.symm (fun x => by rw [← hL, L.apply_symm_apply])]

/-- **The normalised surface measure is invariant under linear isometries.** -/
theorem measurePreserving_sphereMap (L : E ≃ₗ[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) :
    MeasurePreserving (sphereMap L hL) (sphereMeasure μ) (sphereMeasure μ) where
  measurable := (continuous_sphereMap L hL).measurable
  map_eq := by
    rw [sphereMeasure, Measure.map_smul, map_sphereMap_toSphere]
    exact (continuous_sphereMap L hL).measurable.aemeasurable

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- `toSphere` is homogeneous in the measure. -/
theorem toSphere_smul (c : ℝ≥0∞) : (c • μ).toSphere = c • μ.toSphere := by
  ext s hs
  rw [Measure.toSphere_apply' _ hs, smul_apply, smul_apply, Measure.toSphere_apply' _ hs,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The normalised surface measure does not depend on the choice of the Haar measure. -/
theorem sphereMeasure_eq [Nontrivial E] (ν : Measure E) [ν.IsAddHaarMeasure] :
    sphereMeasure μ = sphereMeasure ν := by
  set c := Measure.addHaarScalarFactor μ ν
  have hc0 : (c : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  have hctop : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have h : μ = (c : ℝ≥0∞) • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  ext s hs
  rw [sphereMeasure, sphereMeasure, h, toSphere_smul, smul_apply, smul_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
  calc (c : ℝ≥0∞)⁻¹ * (ν.toSphere univ)⁻¹ * (c * ν.toSphere s)
      = ((c : ℝ≥0∞)⁻¹ * c) * ((ν.toSphere univ)⁻¹ * ν.toSphere s) := by ring
    _ = (ν.toSphere univ)⁻¹ * ν.toSphere s := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]

end TraceExpectation
