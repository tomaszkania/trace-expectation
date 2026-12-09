/-
Copyright (c) 2026 Tomasz Kania. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomasz Kania
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.Matrix.Basis

/-!
# Lemma 1: uniqueness of the normalised trace

A linear functional `f` on `Mₙ(K)` (over a field of characteristic zero) with `f(AB) = f(BA)` is
a multiple of the trace, namely `f = f(I) · tr`, where `tr = (1/n) Trace` is the normalised trace.
In particular, the normalised trace is the unique linear functional with `f(I) = 1` and
`f(AB) = f(BA)`.

* `Matrix.eq_trace_of_mul_comm`: the matrix version.
* `LinearMap.eq_trace_of_mul_comm`: the same for endomorphisms of a finite-dimensional space.
-/

@[expose] public section

open Matrix

namespace TraceExpectation

variable {K : Type*} [Field K]

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A trace-like functional vanishes on the off-diagonal matrix units. -/
theorem apply_single_of_ne (f : Matrix n n K →ₗ[K] K) (hf : ∀ A B, f (A * B) = f (B * A))
    {i j : n} (hij : i ≠ j) : f (single i j 1) = 0 := by
  have h1 : single i j (1 : K) = single i j 1 * single j j 1 := by simp
  have h2 : single j j (1 : K) * single i j 1 = 0 := single_mul_single_of_ne (1 : K) j j i hij.symm 1
  rw [h1, hf, h2, map_zero]

/-- A trace-like functional takes the same value on all diagonal matrix units. -/
theorem apply_single_diag (f : Matrix n n K →ₗ[K] K) (hf : ∀ A B, f (A * B) = f (B * A))
    (i k : n) : f (single i i 1) = f (single k k 1) := by
  have h1 : single i i (1 : K) = single i k 1 * single k i 1 := by simp
  have h2 : single k i (1 : K) * single i k 1 = single k k 1 := by simp
  rw [h1, hf, h2]

/-- **Lemma 1.** A linear functional `f` on `Mₙ(K)` with `f(AB) = f(BA)` for all `A, B` satisfies
`f(A) = f(I) · (1/n) Trace(A)`. -/
theorem Matrix.eq_trace_of_mul_comm [CharZero K] [Nonempty n] (f : Matrix n n K →ₗ[K] K)
    (hf : ∀ A B, f (A * B) = f (B * A)) (A : Matrix n n K) :
    f A = f 1 * ((Fintype.card n : K)⁻¹ * A.trace) := by
  obtain ⟨k⟩ := ‹Nonempty n›
  set c := f (single k k 1) with hc
  have hsingle : ∀ i j (a : K), f (single i j a) = if i = j then a * c else 0 := by
    intro i j a
    rw [show single i j a = a • single i j (1 : K) by simp [smul_single], map_smul, smul_eq_mul]
    split_ifs with h
    · subst h; rw [apply_single_diag f hf i k]
    · rw [apply_single_of_ne f hf h, mul_zero]
  have hA : f A = A.trace * c := by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, hsingle, Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace,
      diag_apply, Finset.sum_mul]
  have h1 : f 1 = Fintype.card n * c := by
    have h := congrArg f (sum_single_one (m := n) (α := K))
    simp only [map_sum, hsingle, ite_true, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    exact h.symm
  have hn : (Fintype.card n : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [hA, h1]
  field_simp

/-- **Lemma 1** (normalised form). The normalised trace is the unique linear functional on
`Mₙ(K)` with `f(I) = 1` and `f(AB) = f(BA)`. -/
theorem Matrix.eq_normalisedTrace [CharZero K] [Nonempty n] (f : Matrix n n K →ₗ[K] K) (h1 : f 1 = 1)
    (hf : ∀ A B, f (A * B) = f (B * A)) (A : Matrix n n K) :
    f A = (Fintype.card n : K)⁻¹ * A.trace := by
  rw [Matrix.eq_trace_of_mul_comm f hf, h1, one_mul]

end Matrix

section End

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Lemma 1** for endomorphisms of a non-zero finite-dimensional space: a linear functional `f`
with `f(ST) = f(TS)` satisfies `f(T) = f(1) · (1/dim V) Trace(T)`. -/
theorem LinearMap.eq_trace_of_mul_comm [CharZero K] [Nontrivial V] (f : Module.End K V →ₗ[K] K)
    (hf : ∀ S T, f (S * T) = f (T * S)) (T : Module.End K V) :
    f T = f 1 * ((Module.finrank K V : K)⁻¹ * LinearMap.trace K V T) := by
  let b := Module.finBasis K V
  have : NeZero (Module.finrank K V) := ⟨Module.finrank_pos.ne'⟩
  let φ := LinearMap.toMatrixAlgEquiv b
  let g : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K →ₗ[K] K :=
    f.comp φ.symm.toLinearMap
  have hg : ∀ A B, g (A * B) = g (B * A) := fun A B => by
    simp only [g, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hf]
  have h := Matrix.eq_trace_of_mul_comm g hg (φ T)
  simp only [g, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply,
    map_one, Fintype.card_fin] at h
  rw [h, LinearMap.trace_eq_matrix_trace K b T]
  rfl

/-- **Lemma 1** for endomorphisms (normalised form). -/
theorem LinearMap.eq_normalisedTrace [CharZero K] [Nontrivial V] (f : Module.End K V →ₗ[K] K) (h1 : f 1 = 1)
    (hf : ∀ S T, f (S * T) = f (T * S)) (T : Module.End K V) :
    f T = (Module.finrank K V : K)⁻¹ * LinearMap.trace K V T := by
  rw [LinearMap.eq_trace_of_mul_comm f hf, h1, one_mul]

end End

end TraceExpectation
