module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Usman Ali, Torsten Meier, Sina
   Ober-Blöbaum, "Cayley Commutator-free Methods for Krotov-Type Algorithms in Quantum Optimal
   Control", arXiv:2603.11697, https://arxiv.org/abs/2603.11697. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_11697.CommutatorFreeCayley

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Cayley–Magnus Expansion and Gauss–Legendre Moment Approximation

This module formalizes Appendix A.1 (`\label{sec:Cayley-Magnus}`, `eq. (18)`,
`eq:Cayley-truncate-expension`) and Lemma 2 (`\label{lemma:2}`, eqs. (19)–(20)) of Boris Wembe,
Usman Ali, Torsten Meier, and Sina Ober-Blöbaum, *Cayley Commutator-free Methods for Krotov-Type
Algorithms in Quantum Optimal Control* (`arXiv:2603.11697`):

- Recursive terms `cayleyMagnusTerm A m t` (`\Omega_m(t)`, `eq. (18)`) and finite-order
  truncations `cayleyMagnusTrunc A p t` (`\Omega^{[p]}(t)`, `eq:Cayley-truncate-expension`).
- Continuity of `cayleyMagnusTerm A m` for continuous `A` (`continuous_cayleyMagnusTerm`).
- Skew-Hermitian and quadratic Lie algebra invariance of every `cayleyMagnusTerm A m t` and
  `cayleyMagnusTrunc A p t` (`cayleyMagnusTerm_isSkewHermitian`,
  `cayleyMagnusTrunc_isSkewHermitian`, `cayleyMagnusTerm_mem_quadraticLieAlgebra`,
  `cayleyMagnusTrunc_mem_quadraticLieAlgebra`).
- Explicit polynomial evaluation of `cayleyMagnusTerm A 1 t`, `cayleyMagnusTerm A 2 t`, and
  `cayleyMagnusTerm A 3 t` for a quadratic matrix generator `A(s) = A₀ + s B₁ + s² B₂`, proving
  the quadratic-polynomial algebraic identity `cayleyMagnusTrunc_three_sub_glMoments_quad` with
  exact `O(δt⁵)` remainder `cayleyMagnusLemma2Rem` (used by the general `C⁴` ODE Lemma 2
  `cayleyMagnus_lemma2` and Appendix A.1 truncation lemma in `CayleyMagnusAsymptotics.lean`).

## Formalization Notes

- In `eq. (18)`, the recursion for `Ω_m` (`m ≥ 3`) is printed with `+ (1 / 2) ∫ [Ω_{m-1}, A]`
  instead of `- (1 / 2) ∫ [Ω_{m-1}, A]` from Lemma 1 (`eq. (17)`). Here `cayleyMagnusTerm` uses
  the consistent `- (1 / 2)` sign for all `m ≥ 2` so that Lemma 2 (`eq. (19)`) holds through
  `O(δt⁴)`.
-/

@[expose] public section

open Complex Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2603_11697

section CayleyMagnusSeries

variable {n : Type*} [Fintype n]

@[instance_reducible]
private noncomputable def instENormedAddMonoidMatrixComplex : ENormedAddMonoid (Matrix n n ℂ) :=
  @NormedAddGroup.toENormedAddMonoid _ Matrix.normedAddCommGroup.toNormedAddGroup

attribute [local instance] Matrix.seminormedAddCommGroup Matrix.normedAddCommGroup
  Matrix.normedSpace instENormedAddMonoidMatrixComplex

/-- Recursive terms `Ω_m(t)` of the Cayley–Magnus expansion (`\label{sec:Cayley-Magnus}`,
`eq. (18)`). -/
noncomputable def cayleyMagnusTerm (A : ℝ → Matrix n n ℂ) : ℕ → ℝ → Matrix n n ℂ
  | 0, _ => 0
  | 1, t => ∫ ξ in (0 : ℝ)..t, A ξ
  | 2, t => -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
      (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ))
  | m + 3, t =>
      -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        (cayleyMagnusTerm A (m + 2) ξ * A ξ - A ξ * cayleyMagnusTerm A (m + 2) ξ)) -
      (1 / 4 : ℂ) • ∑ k ∈ (Finset.Icc 1 (m + 1)).attach, ∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm A (m + 2 - k.1) ξ * A ξ * cayleyMagnusTerm A k.1 ξ
termination_by m => m
decreasing_by
  all_goals (try have h := Finset.mem_Icc.mp k.2); omega

/-- Truncation `Ω^{[p]}(t) = ∑_{m=1}^p Ω_m(t)` of the Cayley–Magnus series at order `p`
(`eq:Cayley-truncate-expension`). -/
noncomputable def cayleyMagnusTrunc (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) : Matrix n n ℂ :=
  ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTerm A m t

lemma cayleyMagnusTerm_zero (A : ℝ → Matrix n n ℂ) (t : ℝ) : cayleyMagnusTerm A 0 t = 0 := by
  simp [cayleyMagnusTerm]
lemma cayleyMagnusTerm_one (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 1 t = ∫ ξ in (0 : ℝ)..t, A ξ := by simp [cayleyMagnusTerm]
lemma cayleyMagnusTerm_two (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 2 t =
      -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)) := by rw [cayleyMagnusTerm]

lemma cayleyMagnusTerm_succ_succ_succ (A : ℝ → Matrix n n ℂ) (m : ℕ) (t : ℝ) :
    cayleyMagnusTerm A (m + 3) t =
      -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        (cayleyMagnusTerm A (m + 2) ξ * A ξ - A ξ * cayleyMagnusTerm A (m + 2) ξ)) -
      (1 / 4 : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1), ∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ := by
  rw [cayleyMagnusTerm, Finset.sum_attach (Finset.Icc 1 (m + 1)) fun k ↦ ∫ ξ in (0 : ℝ)..t,
    cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ]

lemma cayleyMagnusTrunc_def (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) :
    cayleyMagnusTrunc A p t = ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTerm A m t := rfl
lemma cayleyMagnusTrunc_zero (A : ℝ → Matrix n n ℂ) (t : ℝ) : cayleyMagnusTrunc A 0 t = 0 := by
  simp [cayleyMagnusTrunc_def]
lemma cayleyMagnusTrunc_one (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTrunc A 1 t = cayleyMagnusTerm A 1 t := by simp [cayleyMagnusTrunc_def]

lemma cayleyMagnusTrunc_two (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTrunc A 2 t = cayleyMagnusTerm A 1 t + cayleyMagnusTerm A 2 t := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  simp [cayleyMagnusTrunc_def, h]

lemma cayleyMagnusTrunc_three (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTrunc A 3 t =
      cayleyMagnusTerm A 1 t + cayleyMagnusTerm A 2 t + cayleyMagnusTerm A 3 t := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  simp [cayleyMagnusTrunc_def, h, add_assoc]

omit [Fintype n] in
private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Matrix n n ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Matrix n n ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun ξ ↦ ∑ i ∈ s, f i ξ) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : Matrix n n ℂ)).intervalIntegrable a b
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Matrix n n ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ ξ in a..b, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ in a..b, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Every Cayley–Magnus expansion term `cayleyMagnusTerm A m` is continuous when `A` is
continuous. -/
theorem continuous_cayleyMagnusTerm {A : ℝ → Matrix n n ℂ} (hA : Continuous A) (m : ℕ) :
    Continuous (cayleyMagnusTerm A m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rw [show cayleyMagnusTerm A 0 = fun _ ↦ 0 from funext (cayleyMagnusTerm_zero A)]
      exact continuous_const
    · rw [show cayleyMagnusTerm A 1 = fun t ↦ ∫ ξ in (0 : ℝ)..t, A ξ from
        funext (cayleyMagnusTerm_one A)]
      exact intervalIntegral.continuous_primitive
        (fun a b ↦ hA.intervalIntegrable (μ := MeasureTheory.volume) a b) (0 : ℝ)
    · have h1 := ih 1 (by omega)
      rw [show cayleyMagnusTerm A 2 = fun t ↦ -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
          (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)) from
        funext (cayleyMagnusTerm_two A)]
      have hcomm := (h1.mul hA).sub (hA.mul h1)
      exact (intervalIntegral.continuous_primitive
        (fun a b ↦ hcomm.intervalIntegrable (μ := MeasureTheory.volume) a b)
        (0 : ℝ)).const_smul (-(1 / 2 : ℂ))
    · have hm2 := ih (m + 2) (by omega)
      have hsub_cont : ∀ k ∈ Finset.Icc 1 (m + 1),
          Continuous (cayleyMagnusTerm A (m + 2 - k)) := fun k hk ↦
        ih (m + 2 - k) (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hk_cont : ∀ k ∈ Finset.Icc 1 (m + 1), Continuous (cayleyMagnusTerm A k) := fun k hk ↦
        ih k (by have := (Finset.mem_Icc.mp hk).2; omega)
      rw [show cayleyMagnusTerm A (m + 3) = fun t ↦
          -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
            (cayleyMagnusTerm A (m + 2) ξ * A ξ - A ξ * cayleyMagnusTerm A (m + 2) ξ)) -
          (1 / 4 : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1), ∫ ξ in (0 : ℝ)..t,
            cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ from
        funext (cayleyMagnusTerm_succ_succ_succ A m)]
      have hcomm := (hm2.mul hA).sub (hA.mul hm2)
      have hterm1 := (intervalIntegral.continuous_primitive
        (fun a b ↦ hcomm.intervalIntegrable (μ := MeasureTheory.volume) a b)
        (0 : ℝ)).const_smul (-(1 / 2 : ℂ))
      have hsum : Continuous fun t ↦ ∑ k ∈ Finset.Icc 1 (m + 1), ∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ :=
        continuous_finset_sum' _ fun k hk ↦ intervalIntegral.continuous_primitive
          (fun a b ↦ (((hsub_cont k hk).mul hA).mul (hk_cont k hk)).intervalIntegrable
            (μ := MeasureTheory.volume) a b) (0 : ℝ)
      have hterm2 : Continuous fun t ↦ (1 / 4 : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1),
          ∫ ξ in (0 : ℝ)..t, cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ :=
        hsum.const_smul (1 / 4 : ℂ)
      exact hterm1.sub hterm2

private noncomputable def conjTransposeCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun M := Mᴴ
  map_add' _ _ := conjTranspose_add _ _
  map_smul' _ _ := by simp [conjTranspose_smul]
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private noncomputable def quadLieCLM (J : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun M := Mᴴ * J + J * M
  map_add' A B := by simp only [conjTranspose_add, add_mul, mul_add]; abel
  map_smul' r M := by
    simp only [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_add,
      RingHom.id_apply]
  cont := (conjTransposeCLM.continuous.mul continuous_const).add
    (continuous_const.mul continuous_id)

private lemma intervalIntegral_isSkewHermitian {F : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF_int : IntervalIntegrable F MeasureTheory.volume 0 t)
    (hF : ∀ ξ ∈ Set.Icc (0 : ℝ) t, IsSkewHermitian (F ξ)) :
    IsSkewHermitian (∫ ξ in (0 : ℝ)..t, F ξ) := by
  rw [isSkewHermitian_iff]
  have hcongr : ∫ ξ in (0 : ℝ)..t, (F ξ)ᴴ = ∫ ξ in (0 : ℝ)..t, (-F ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le ht] at hξ; exact hF ξ hξ
  exact (conjTransposeCLM.intervalIntegral_comp_comm hF_int).symm.trans
    (hcongr.trans intervalIntegral.integral_neg)

private lemma intervalIntegral_mem_quadraticLieAlgebra {J : Matrix n n ℂ}
    {F : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF_int : IntervalIntegrable F MeasureTheory.volume 0 t)
    (hF : ∀ ξ ∈ Set.Icc (0 : ℝ) t, IsInQuadraticLieAlgebra J (F ξ)) :
    IsInQuadraticLieAlgebra J (∫ ξ in (0 : ℝ)..t, F ξ) := by
  rw [isInQuadraticLieAlgebra_iff]
  have hcongr : ∫ ξ in (0 : ℝ)..t, ((F ξ)ᴴ * J + J * F ξ) =
      ∫ ξ in (0 : ℝ)..t, (0 : Matrix n n ℂ) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le ht] at hξ; exact hF ξ hξ
  exact ((quadLieCLM J).intervalIntegral_comp_comm hF_int).symm.trans
    (hcongr.trans intervalIntegral.integral_zero)

/-- Symmetrized triple product `X * A * Y + Y * A * X` in the quadratic Lie algebra `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.triple_symm {J X Y A : Matrix n n ℂ}
    (hX : IsInQuadraticLieAlgebra J X) (hY : IsInQuadraticLieAlgebra J Y)
    (hA : IsInQuadraticLieAlgebra J A) :
    IsInQuadraticLieAlgebra J (X * A * Y + Y * A * X) := by
  have hX' : Xᴴ * J = -(J * X) := eq_neg_of_add_eq_zero_left hX
  have hY' : Yᴴ * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
  have hA' : Aᴴ * J = -(J * A) := eq_neg_of_add_eq_zero_left hA
  rw [isInQuadraticLieAlgebra_iff, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, add_mul, mul_add]
  have h1 : Yᴴ * (Aᴴ * Xᴴ) * J = -(J * (Y * (A * X))) := by
    calc Yᴴ * (Aᴴ * Xᴴ) * J = Yᴴ * (Aᴴ * (Xᴴ * J)) := by simp only [Matrix.mul_assoc]
      _ = -(Yᴴ * ((Aᴴ * J) * X)) := by rw [hX']; simp only [mul_neg, Matrix.mul_assoc]
      _ = (Yᴴ * J) * (A * X) := by rw [hA']; simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(J * (Y * (A * X))) := by rw [hY']; simp only [neg_mul, Matrix.mul_assoc]
  have h2 : Xᴴ * (Aᴴ * Yᴴ) * J = -(J * (X * (A * Y))) := by
    calc Xᴴ * (Aᴴ * Yᴴ) * J = Xᴴ * (Aᴴ * (Yᴴ * J)) := by simp only [Matrix.mul_assoc]
      _ = -(Xᴴ * ((Aᴴ * J) * Y)) := by rw [hY']; simp only [mul_neg, Matrix.mul_assoc]
      _ = (Xᴴ * J) * (A * Y) := by rw [hA']; simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(J * (X * (A * Y))) := by rw [hX']; simp only [neg_mul, Matrix.mul_assoc]
  rw [h1, h2]; simp only [Matrix.mul_assoc]; abel

/-- Quadratic triple product `X * A * X` in the quadratic Lie algebra `𝔤(J)`. -/
lemma IsInQuadraticLieAlgebra.triple_self {J X A : Matrix n n ℂ}
    (hX : IsInQuadraticLieAlgebra J X) (hA : IsInQuadraticLieAlgebra J A) :
    IsInQuadraticLieAlgebra J (X * A * X) := by
  have h2 := hX.triple_symm hX hA
  rw [← two_smul ℂ (X * A * X)] at h2
  have hhalf := h2.smul_real (1 / 2)
  rw [smul_smul] at hhalf; norm_num at hhalf
  rw [isInQuadraticLieAlgebra_iff, conjTranspose_mul, conjTranspose_mul]
  exact hhalf

omit [Fintype n] in
private lemma sum_Icc_reflect_eq (N : ℕ) (f : ℕ → Matrix n n ℂ) :
    ∑ k ∈ Finset.Icc 1 N, f (N + 1 - k) = ∑ k ∈ Finset.Icc 1 N, f k := by
  refine Finset.sum_bij (fun k _ ↦ N + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab
    have ha2 := (Finset.mem_Icc.mp ha).2; have hb2 := (Finset.mem_Icc.mp hb).2; omega
  · intro b hb
    have hb1 := (Finset.mem_Icc.mp hb).1; have hb2 := (Finset.mem_Icc.mp hb).2
    exact ⟨N + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private lemma sum_Icc_triple_closed (P : Matrix n n ℂ → Prop)
    (hzero : P 0) (hadd : ∀ {X Y}, P X → P Y → P (X + Y))
    (hsmul : ∀ (r : ℝ) {X}, P X → P ((r : ℂ) • X))
    (htriple : ∀ {X Y A}, P X → P Y → P A → P (X * A * Y + Y * A * X))
    {N : ℕ} {Ω : ℕ → Matrix n n ℂ} {A : Matrix n n ℂ}
    (hΩ : ∀ k ∈ Finset.Icc 1 N, P (Ω k)) (hA : P A) :
    P (∑ k ∈ Finset.Icc 1 N, Ω (N + 1 - k) * A * Ω k) := by
  set S := ∑ k ∈ Finset.Icc 1 N, Ω (N + 1 - k) * A * Ω k
  have hrefl : S = ∑ k ∈ Finset.Icc 1 N, Ω k * A * Ω (N + 1 - k) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 N, Ω (N + 1 - k) * A * Ω (N + 1 - (N + 1 - k)) = S := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 := (Finset.mem_Icc.mp hk).2; rw [Nat.sub_sub_self (by omega)]
    exact hcongr.symm.trans (sum_Icc_reflect_eq N (fun k ↦ Ω k * A * Ω (N + 1 - k)))
  have htwo_P : P ((2 : ℂ) • S) := by
    rw [two_smul]
    have hsum_eq : S + S = ∑ k ∈ Finset.Icc 1 N,
        (Ω (N + 1 - k) * A * Ω k + Ω k * A * Ω (N + 1 - k)) := by
      conv_lhs => rhs; rw [hrefl]
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
    rw [hsum_eq]
    refine Finset.sum_induction _ P (fun _ _ ha hb ↦ hadd ha hb) hzero fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1; have hk2 := (Finset.mem_Icc.mp hk).2
    exact htriple (hΩ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (hΩ k hk) hA
  have hhalf := hsmul (1 / 2) htwo_P
  rw [smul_smul] at hhalf; norm_num at hhalf; exact hhalf

private lemma cayleyMagnusTerm_closed (P : Matrix n n ℂ → Prop)
    (hzero : P 0) (hadd : ∀ {X Y}, P X → P Y → P (X + Y))
    (hsub : ∀ {X Y}, P X → P Y → P (X - Y))
    (hsmul : ∀ (r : ℝ) {X}, P X → P ((r : ℂ) • X))
    (hcomm : ∀ {X Y}, P X → P Y → P (X * Y - Y * X))
    (htriple : ∀ {X Y A}, P X → P Y → P A → P (X * A * Y + Y * A * X))
    (hint : ∀ {F : ℝ → Matrix n n ℂ} {t : ℝ}, 0 ≤ t →
      IntervalIntegrable F MeasureTheory.volume 0 t →
      (∀ ξ ∈ Set.Icc (0 : ℝ) t, P (F ξ)) → P (∫ ξ in (0 : ℝ)..t, F ξ))
    {A : ℝ → Matrix n n ℂ} (hA_cont : Continuous A) (m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ ξ ∈ Set.Icc (0 : ℝ) t, P (A ξ)) :
    P (cayleyMagnusTerm A m t) := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rw [cayleyMagnusTerm_zero]; exact hzero
    · rw [cayleyMagnusTerm_one]; exact hint ht (hA_cont.intervalIntegrable 0 t) hA
    · have hih1 : ∀ ξ ∈ Set.Icc (0 : ℝ) t, P (cayleyMagnusTerm A 1 ξ) := fun ξ hξ ↦
        ih 1 (by omega) hξ.1 fun η hη ↦ hA η ⟨hη.1, hη.2.trans hξ.2⟩
      have h1 := continuous_cayleyMagnusTerm hA_cont 1
      have hint_P : P (∫ ξ in (0 : ℝ)..t,
          (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)) :=
        hint ht (((h1.mul hA_cont).sub (hA_cont.mul h1)).intervalIntegrable 0 t)
          fun ξ hξ ↦ hcomm (hih1 ξ hξ) (hA ξ hξ)
      have hreal : -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
      rw [cayleyMagnusTerm_two, hreal]; exact hsmul (-1 / 2) hint_P
    · have hih_m2 : ∀ ξ ∈ Set.Icc (0 : ℝ) t, P (cayleyMagnusTerm A (m + 2) ξ) := fun ξ hξ ↦
        ih (m + 2) (by omega) hξ.1 fun η hη ↦ hA η ⟨hη.1, hη.2.trans hξ.2⟩
      have hih_k : ∀ k ∈ Finset.Icc 1 (m + 1), ∀ ξ ∈ Set.Icc (0 : ℝ) t,
          P (cayleyMagnusTerm A k ξ) := fun k hk ξ hξ ↦
        ih k (by have := (Finset.mem_Icc.mp hk).2; omega) hξ.1 fun η hη ↦
          hA η ⟨hη.1, hη.2.trans hξ.2⟩
      have hm2 := continuous_cayleyMagnusTerm hA_cont (m + 2)
      have hint1_P : P (∫ ξ in (0 : ℝ)..t,
          (cayleyMagnusTerm A (m + 2) ξ * A ξ - A ξ * cayleyMagnusTerm A (m + 2) ξ)) :=
        hint ht (((hm2.mul hA_cont).sub (hA_cont.mul hm2)).intervalIntegrable 0 t)
          fun ξ hξ ↦ hcomm (hih_m2 ξ hξ) (hA ξ hξ)
      have hsum_cont : Continuous fun ξ ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ :=
        continuous_finset_sum' _ fun k _ ↦
          ((continuous_cayleyMagnusTerm hA_cont (m + 2 - k)).mul hA_cont).mul
            (continuous_cayleyMagnusTerm hA_cont k)
      have hint2_eq :
          (∑ k ∈ Finset.Icc 1 (m + 1), ∫ ξ in (0 : ℝ)..t,
            cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ) =
          ∫ ξ in (0 : ℝ)..t, ∑ k ∈ Finset.Icc 1 (m + 1),
            cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ :=
        (intervalIntegral_finset_sum' _ fun k _ ↦
          (((continuous_cayleyMagnusTerm hA_cont (m + 2 - k)).mul hA_cont).mul
            (continuous_cayleyMagnusTerm hA_cont k)).intervalIntegrable 0 t).symm
      have hint2_P : P (∫ ξ in (0 : ℝ)..t, ∑ k ∈ Finset.Icc 1 (m + 1),
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ) :=
        hint ht (hsum_cont.intervalIntegrable 0 t) fun ξ hξ ↦
          sum_Icc_triple_closed P hzero hadd hsmul htriple
            (Ω := fun k ↦ cayleyMagnusTerm A k ξ) (fun k hk ↦ hih_k k hk ξ hξ) (hA ξ hξ)
      have hreal1 : -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
      have hreal2 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [cayleyMagnusTerm_succ_succ_succ, hint2_eq, hreal1, hreal2]
      exact hsub (hsmul (-1 / 2) hint1_P) (hsmul (1 / 4) hint2_P)

/-- **Skew-Hermitian invariance of `cayleyMagnusTerm`**: if `A` is continuous and skew-Hermitian on
`[0, t]` (`0 ≤ t`), then every Cayley–Magnus term `cayleyMagnusTerm A m t` is skew-Hermitian. -/
theorem cayleyMagnusTerm_isSkewHermitian {A : ℝ → Matrix n n ℂ} (hA_cont : Continuous A)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (hA : ∀ ξ ∈ Set.Icc (0 : ℝ) t, IsSkewHermitian (A ξ)) :
    IsSkewHermitian (cayleyMagnusTerm A m t) :=
  cayleyMagnusTerm_closed IsSkewHermitian isSkewHermitian_zero
    (fun ha hb ↦ ha.add hb) (fun ha hb ↦ ha.sub hb) (fun r _ ha ↦ ha.smul_real r)
    (fun ha hb ↦ ha.commutator hb) (fun ha hb hc ↦ ha.triple_symm hb hc)
    (fun ht' hF_int hF ↦ intervalIntegral_isSkewHermitian ht' hF_int hF) hA_cont m ht hA

/-- **Skew-Hermitian invariance of `cayleyMagnusTrunc`**. -/
theorem cayleyMagnusTrunc_isSkewHermitian {A : ℝ → Matrix n n ℂ} (hA_cont : Continuous A)
    (p : ℕ) {t : ℝ} (ht : 0 ≤ t) (hA : ∀ ξ ∈ Set.Icc (0 : ℝ) t, IsSkewHermitian (A ξ)) :
    IsSkewHermitian (cayleyMagnusTrunc A p t) := by
  rw [cayleyMagnusTrunc_def]
  refine Finset.sum_induction _ (fun M ↦ IsSkewHermitian M) (fun _ _ ha hb ↦ ha.add hb)
    isSkewHermitian_zero fun m _ ↦ cayleyMagnusTerm_isSkewHermitian hA_cont m ht hA

/-- **Quadratic Lie algebra invariance of `cayleyMagnusTerm`**. -/
theorem cayleyMagnusTerm_mem_quadraticLieAlgebra {J : Matrix n n ℂ} {A : ℝ → Matrix n n ℂ}
    (hA_cont : Continuous A) (m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ ξ ∈ Set.Icc (0 : ℝ) t, IsInQuadraticLieAlgebra J (A ξ)) :
    IsInQuadraticLieAlgebra J (cayleyMagnusTerm A m t) :=
  cayleyMagnusTerm_closed (IsInQuadraticLieAlgebra J) (isInQuadraticLieAlgebra_zero J)
    (fun ha hb ↦ ha.add hb) (fun ha hb ↦ ha.sub hb) (fun r _ ha ↦ ha.smul_real r)
    (fun ha hb ↦ ha.commutator hb) (fun ha hb hc ↦ ha.triple_symm hb hc)
    (fun ht' hF_int hF ↦ intervalIntegral_mem_quadraticLieAlgebra ht' hF_int hF) hA_cont m ht hA

/-- **Quadratic Lie algebra invariance of `cayleyMagnusTrunc`**. -/
theorem cayleyMagnusTrunc_mem_quadraticLieAlgebra {J : Matrix n n ℂ} {A : ℝ → Matrix n n ℂ}
    (hA_cont : Continuous A) (p : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ ξ ∈ Set.Icc (0 : ℝ) t, IsInQuadraticLieAlgebra J (A ξ)) :
    IsInQuadraticLieAlgebra J (cayleyMagnusTrunc A p t) := by
  rw [cayleyMagnusTrunc_def]
  refine Finset.sum_induction _ (fun M ↦ IsInQuadraticLieAlgebra J M)
    (fun _ _ ha hb ↦ ha.add hb) (isInQuadraticLieAlgebra_zero J) fun m _ ↦
      cayleyMagnusTerm_mem_quadraticLieAlgebra hA_cont m ht hA

section Lemma2PolynomialVerification

private lemma integral_pow_smul_const (M : Matrix n n ℂ) (k : ℕ) (t : ℝ) :
    ∫ ξ in (0 : ℝ)..t, ((ξ ^ k : ℝ) : ℂ) • M = ((t ^ (k + 1) / ((k : ℝ) + 1) : ℝ) : ℂ) • M := by
  have h1 : (fun ξ : ℝ ↦ ((ξ ^ k : ℝ) : ℂ) • M) = fun ξ : ℝ ↦ (ξ ^ k : ℝ) • M := rfl
  rw [h1, intervalIntegral.integral_smul_const, integral_pow]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero]; rfl

private lemma intervalIntegrable_pow_smul_const (M : Matrix n n ℂ) (k : ℕ) (t : ℝ) :
    IntervalIntegrable (fun ξ : ℝ ↦ ((ξ ^ k : ℝ) : ℂ) • M) MeasureTheory.volume 0 t :=
  ((Complex.continuous_ofReal.comp (continuous_pow k)).smul continuous_const).intervalIntegrable 0 t

private lemma integral_pow_sum5 (M₃ M₄ M₅ M₆ M₇ : Matrix n n ℂ) (t : ℝ) :
    ∫ ξ in (0 : ℝ)..t, (((ξ ^ 3 : ℝ) : ℂ) • M₃ + ((ξ ^ 4 : ℝ) : ℂ) • M₄ +
      ((ξ ^ 5 : ℝ) : ℂ) • M₅ + ((ξ ^ 6 : ℝ) : ℂ) • M₆ + ((ξ ^ 7 : ℝ) : ℂ) • M₇) =
      ((t ^ 4 / 4 : ℝ) : ℂ) • M₃ + ((t ^ 5 / 5 : ℝ) : ℂ) • M₄ + ((t ^ 6 / 6 : ℝ) : ℂ) • M₅ +
      ((t ^ 7 / 7 : ℝ) : ℂ) • M₆ + ((t ^ 8 / 8 : ℝ) : ℂ) • M₇ := by
  have hi3 := intervalIntegrable_pow_smul_const M₃ 3 t
  have hi4 := intervalIntegrable_pow_smul_const M₄ 4 t
  have hi5 := intervalIntegrable_pow_smul_const M₅ 5 t
  have hi6 := intervalIntegrable_pow_smul_const M₆ 6 t
  have hi7 := intervalIntegrable_pow_smul_const M₇ 7 t
  rw [intervalIntegral.integral_add (((hi3.add hi4).add hi5).add hi6) hi7,
    intervalIntegral.integral_add ((hi3.add hi4).add hi5) hi6,
    intervalIntegral.integral_add (hi3.add hi4) hi5, intervalIntegral.integral_add hi3 hi4,
    integral_pow_smul_const, integral_pow_smul_const, integral_pow_smul_const,
    integral_pow_smul_const, integral_pow_smul_const]; norm_num

private lemma integral_pow_sum7 (N₂ N₃ N₄ N₅ N₆ N₇ N₈ : Matrix n n ℂ) (t : ℝ) :
    ∫ ξ in (0 : ℝ)..t, (((ξ ^ 2 : ℝ) : ℂ) • N₂ + ((ξ ^ 3 : ℝ) : ℂ) • N₃ +
      ((ξ ^ 4 : ℝ) : ℂ) • N₄ + ((ξ ^ 5 : ℝ) : ℂ) • N₅ + ((ξ ^ 6 : ℝ) : ℂ) • N₆ +
      ((ξ ^ 7 : ℝ) : ℂ) • N₇ + ((ξ ^ 8 : ℝ) : ℂ) • N₈) =
      ((t ^ 3 / 3 : ℝ) : ℂ) • N₂ + ((t ^ 4 / 4 : ℝ) : ℂ) • N₃ + ((t ^ 5 / 5 : ℝ) : ℂ) • N₄ +
      ((t ^ 6 / 6 : ℝ) : ℂ) • N₅ + ((t ^ 7 / 7 : ℝ) : ℂ) • N₆ + ((t ^ 8 / 8 : ℝ) : ℂ) • N₇ +
      ((t ^ 9 / 9 : ℝ) : ℂ) • N₈ := by
  have hi2 := intervalIntegrable_pow_smul_const N₂ 2 t
  have hi3 := intervalIntegrable_pow_smul_const N₃ 3 t
  have hi4 := intervalIntegrable_pow_smul_const N₄ 4 t
  have hi5 := intervalIntegrable_pow_smul_const N₅ 5 t
  have hi6 := intervalIntegrable_pow_smul_const N₆ 6 t
  have hi7 := intervalIntegrable_pow_smul_const N₇ 7 t
  have hi8 := intervalIntegrable_pow_smul_const N₈ 8 t
  rw [intervalIntegral.integral_add (((((hi2.add hi3).add hi4).add hi5).add hi6).add hi7) hi8,
    intervalIntegral.integral_add ((((hi2.add hi3).add hi4).add hi5).add hi6) hi7,
    intervalIntegral.integral_add (((hi2.add hi3).add hi4).add hi5) hi6,
    intervalIntegral.integral_add ((hi2.add hi3).add hi4) hi5,
    intervalIntegral.integral_add (hi2.add hi3) hi4, intervalIntegral.integral_add hi2 hi3,
    integral_pow_smul_const, integral_pow_smul_const, integral_pow_smul_const,
    integral_pow_smul_const, integral_pow_smul_const, integral_pow_smul_const,
    integral_pow_smul_const]; norm_num

/-- **Explicit first Cayley–Magnus term `Ω₁(t)` for a quadratic matrix polynomial**
(`\label{lemma:2}`, eqs. (19)–(20)). -/
theorem cayleyMagnusTerm_quad_one (A₀ B₁ B₂ : Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 1 t =
      (t : ℂ) • A₀ + ((t ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((t ^ 3 / 3 : ℝ) : ℂ) • B₂ := by
  rw [cayleyMagnusTerm_one]
  have hi0 := intervalIntegrable_pow_smul_const A₀ 0 t
  have hi1 := intervalIntegrable_pow_smul_const B₁ 1 t
  have hi2 := intervalIntegrable_pow_smul_const B₂ 2 t
  calc ∫ ξ in (0 : ℝ)..t, (A₀ + (ξ : ℂ) • B₁ + (ξ ^ 2 : ℂ) • B₂)
      = ∫ ξ in (0 : ℝ)..t,
          (((ξ ^ 0 : ℝ) : ℂ) • A₀ + ((ξ ^ 1 : ℝ) : ℂ) • B₁ + ((ξ ^ 2 : ℝ) : ℂ) • B₂) := by
        simp only [pow_zero, ofReal_one, one_smul, pow_one, ofReal_pow]
    _ = (∫ ξ in (0 : ℝ)..t, ((ξ ^ 0 : ℝ) : ℂ) • A₀) +
          (∫ ξ in (0 : ℝ)..t, ((ξ ^ 1 : ℝ) : ℂ) • B₁) +
          (∫ ξ in (0 : ℝ)..t, ((ξ ^ 2 : ℝ) : ℂ) • B₂) := by
        rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1]
    _ = (t : ℂ) • A₀ + ((t ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((t ^ 3 / 3 : ℝ) : ℂ) • B₂ := by
        rw [integral_pow_smul_const, integral_pow_smul_const, integral_pow_smul_const]; norm_num

/-- **Explicit second Cayley–Magnus term `Ω₂(t)` for a quadratic matrix polynomial**
(`\label{lemma:2}`, eqs. (19)–(20)). -/
theorem cayleyMagnusTerm_quad_two (A₀ B₁ B₂ : Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 2 t =
      -((t ^ 3 / 12 : ℝ) : ℂ) • (A₀ * B₁ - B₁ * A₀) -
      ((t ^ 4 / 12 : ℝ) : ℂ) • (A₀ * B₂ - B₂ * A₀) -
      ((t ^ 5 / 60 : ℝ) : ℂ) • (B₁ * B₂ - B₂ * B₁) := by
  let A : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
  let C₀₁ := A₀ * B₁ - B₁ * A₀; let C₀₂ := A₀ * B₂ - B₂ * A₀; let C₁₂ := B₁ * B₂ - B₂ * B₁
  have hcomm_integrand : ∀ ξ : ℝ,
      cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ =
        ((ξ ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • C₀₁) + ((ξ ^ 3 : ℝ) : ℂ) • ((2 / 3 : ℂ) • C₀₂) +
        ((ξ ^ 4 : ℝ) : ℂ) • ((1 / 6 : ℂ) • C₁₂) := by
    intro ξ; rw [cayleyMagnusTerm_quad_one]
    simp only [A, C₀₁, C₀₂, C₁₂, sub_eq_add_neg, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul, ofReal_pow, ofReal_div,
      ofReal_ofNat]
    module
  have hi2 := intervalIntegrable_pow_smul_const ((1 / 2 : ℂ) • C₀₁) 2 t
  have hi3 := intervalIntegrable_pow_smul_const ((2 / 3 : ℂ) • C₀₂) 3 t
  have hi4 := intervalIntegrable_pow_smul_const ((1 / 6 : ℂ) • C₁₂) 4 t
  have hint :
      (∫ ξ in (0 : ℝ)..t, (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)) =
      ((t ^ 3 / 3 : ℝ) : ℂ) • ((1 / 2 : ℂ) • C₀₁) + ((t ^ 4 / 4 : ℝ) : ℂ) • ((2 / 3 : ℂ) • C₀₂) +
      ((t ^ 5 / 5 : ℝ) : ℂ) • ((1 / 6 : ℂ) • C₁₂) := by
    rw [intervalIntegral.integral_congr fun ξ _ ↦ hcomm_integrand ξ,
      intervalIntegral.integral_add (hi2.add hi3) hi4, intervalIntegral.integral_add hi2 hi3,
      integral_pow_smul_const, integral_pow_smul_const, integral_pow_smul_const]; norm_num
  change cayleyMagnusTerm A 2 t = _
  rw [cayleyMagnusTerm_two, hint]
  simp only [C₀₁, C₀₂, C₁₂, sub_eq_add_neg, smul_add, smul_neg, smul_smul, ofReal_div,
    ofReal_ofNat]
  module

/-- Explicit `O(t⁴)` higher-order polynomial remainder of `cayleyMagnusTerm A 3 t` for
`A(s) = A₀ + s B₁ + s² B₂`. -/
noncomputable def cayleyMagnusQuadThreeRem
    (A₀ B₁ B₂ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  let C₀₁ := A₀ * B₁ - B₁ * A₀; let C₀₂ := A₀ * B₂ - B₂ * A₀; let C₁₂ := B₁ * B₂ - B₂ * B₁
  (((t ^ 4 / 96 : ℝ) : ℂ) • (C₀₁ * A₀ - A₀ * C₀₁) - ((t ^ 4 / 16 : ℝ) : ℂ) •
      ((1 / 2 : ℂ) • (A₀ * A₀ * B₁) + A₀ * B₁ * A₀ + (1 / 2 : ℂ) • (B₁ * A₀ * A₀))) +
  (((t ^ 5 / 120 : ℝ) : ℂ) • ((C₀₁ * B₁ - B₁ * C₀₁) + (C₀₂ * A₀ - A₀ * C₀₂)) -
    ((t ^ 5 / 20 : ℝ) : ℂ) •
      ((1 / 3 : ℂ) • (A₀ * A₀ * B₂) + A₀ * B₂ * A₀ + (1 / 3 : ℂ) • (B₂ * A₀ * A₀) +
       (1 / 2 : ℂ) • (A₀ * B₁ * B₁) + (1 / 4 : ℂ) • (B₁ * A₀ * B₁) +
       (1 / 2 : ℂ) • (B₁ * B₁ * A₀))) +
  (((t ^ 6 / 144 : ℝ) : ℂ) • ((C₀₁ * B₂ - B₂ * C₀₁) + (C₀₂ * B₁ - B₁ * C₀₂)) +
    ((t ^ 6 / 720 : ℝ) : ℂ) • (C₁₂ * A₀ - A₀ * C₁₂) - ((t ^ 6 / 24 : ℝ) : ℂ) •
      ((1 / 3 : ℂ) • (A₀ * B₁ * B₂) + (1 / 2 : ℂ) • (A₀ * B₂ * B₁) + (1 / 6 : ℂ) • (B₁ * A₀ * B₂) +
       (1 / 6 : ℂ) • (B₂ * A₀ * B₁) + (1 / 2 : ℂ) • (B₁ * B₂ * A₀) + (1 / 3 : ℂ) • (B₂ * B₁ * A₀) +
       (1 / 4 : ℂ) • (B₁ * B₁ * B₁))) +
  (((t ^ 7 / 168 : ℝ) : ℂ) • (C₀₂ * B₂ - B₂ * C₀₂) +
    ((t ^ 7 / 840 : ℝ) : ℂ) • (C₁₂ * B₁ - B₁ * C₁₂) - ((t ^ 7 / 28 : ℝ) : ℂ) •
      ((1 / 3 : ℂ) • (A₀ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * A₀ * B₂) + (1 / 3 : ℂ) • (B₂ * B₂ * A₀) +
       (1 / 6 : ℂ) • (B₁ * B₁ * B₂) + (1 / 4 : ℂ) • (B₁ * B₂ * B₁) +
       (1 / 6 : ℂ) • (B₂ * B₁ * B₁))) +
  (((t ^ 8 / 960 : ℝ) : ℂ) • (C₁₂ * B₂ - B₂ * C₁₂) - ((t ^ 8 / 32 : ℝ) : ℂ) •
      ((1 / 6 : ℂ) • (B₁ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * B₁ * B₂) +
       (1 / 6 : ℂ) • (B₂ * B₂ * B₁))) -
  ((t ^ 9 / 36 : ℝ) : ℂ) • ((1 / 9 : ℂ) • (B₂ * B₂ * B₂))

private lemma cayleyMagnusTerm_quad_three_comm (A₀ B₁ B₂ : Matrix n n ℂ) (t : ℝ) :
    -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        (cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 2 ξ *
            (A₀ + (ξ : ℂ) • B₁ + (ξ ^ 2 : ℂ) • B₂) -
          (A₀ + (ξ : ℂ) • B₁ + (ξ ^ 2 : ℂ) • B₂) *
            cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 2 ξ)) =
      let C₀₁ := A₀ * B₁ - B₁ * A₀; let C₀₂ := A₀ * B₂ - B₂ * A₀; let C₁₂ := B₁ * B₂ - B₂ * B₁
      ((t ^ 4 / 96 : ℝ) : ℂ) • (C₀₁ * A₀ - A₀ * C₀₁) +
      ((t ^ 5 / 120 : ℝ) : ℂ) • ((C₀₁ * B₁ - B₁ * C₀₁) + (C₀₂ * A₀ - A₀ * C₀₂)) +
      ((t ^ 6 / 144 : ℝ) : ℂ) • ((C₀₁ * B₂ - B₂ * C₀₁) + (C₀₂ * B₁ - B₁ * C₀₂)) +
      ((t ^ 6 / 720 : ℝ) : ℂ) • (C₁₂ * A₀ - A₀ * C₁₂) +
      ((t ^ 7 / 168 : ℝ) : ℂ) • (C₀₂ * B₂ - B₂ * C₀₂) +
      ((t ^ 7 / 840 : ℝ) : ℂ) • (C₁₂ * B₁ - B₁ * C₁₂) +
      ((t ^ 8 / 960 : ℝ) : ℂ) • (C₁₂ * B₂ - B₂ * C₁₂) := by
  let A : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
  let C₀₁ := A₀ * B₁ - B₁ * A₀; let C₀₂ := A₀ * B₂ - B₂ * A₀; let C₁₂ := B₁ * B₂ - B₂ * B₁
  let M₃ := -(1 / 12 : ℂ) • (C₀₁ * A₀ - A₀ * C₀₁)
  let M₄ := -(1 / 12 : ℂ) • ((C₀₁ * B₁ - B₁ * C₀₁) + (C₀₂ * A₀ - A₀ * C₀₂))
  let M₅ := -(1 / 12 : ℂ) • ((C₀₁ * B₂ - B₂ * C₀₁) + (C₀₂ * B₁ - B₁ * C₀₂)) -
    (1 / 60 : ℂ) • (C₁₂ * A₀ - A₀ * C₁₂)
  let M₆ := -(1 / 12 : ℂ) • (C₀₂ * B₂ - B₂ * C₀₂) - (1 / 60 : ℂ) • (C₁₂ * B₁ - B₁ * C₁₂)
  let M₇ := -(1 / 60 : ℂ) • (C₁₂ * B₂ - B₂ * C₁₂)
  have hintegrand : ∀ ξ : ℝ,
      cayleyMagnusTerm A 2 ξ * A ξ - A ξ * cayleyMagnusTerm A 2 ξ =
        ((ξ ^ 3 : ℝ) : ℂ) • M₃ + ((ξ ^ 4 : ℝ) : ℂ) • M₄ + ((ξ ^ 5 : ℝ) : ℂ) • M₅ +
        ((ξ ^ 6 : ℝ) : ℂ) • M₆ + ((ξ ^ 7 : ℝ) : ℂ) • M₇ := by
    intro ξ; rw [cayleyMagnusTerm_quad_two]
    simp only [A, M₃, M₄, M₅, M₆, M₇, C₀₁, C₀₂, C₁₂, sub_eq_add_neg, add_mul, mul_add, neg_mul,
      mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul, Matrix.mul_assoc,
      ofReal_pow, ofReal_div, ofReal_ofNat]
    module
  change -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
    (cayleyMagnusTerm A 2 ξ * A ξ - A ξ * cayleyMagnusTerm A 2 ξ)) = _
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hintegrand ξ, integral_pow_sum5]
  simp only [M₃, M₄, M₅, M₆, M₇, C₀₁, C₀₂, C₁₂, sub_eq_add_neg, smul_add, smul_neg, smul_smul,
    ofReal_div, ofReal_ofNat]
  module

private lemma cayleyMagnusTerm_quad_three_triple (A₀ B₁ B₂ : Matrix n n ℂ) (t : ℝ) :
    -(1 / 4 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 1 ξ *
          (A₀ + (ξ : ℂ) • B₁ + (ξ ^ 2 : ℂ) • B₂) *
          cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 1 ξ) =
      -((t ^ 3 / 12 : ℝ) : ℂ) • (A₀ * A₀ * A₀) - ((t ^ 4 / 16 : ℝ) : ℂ) •
        ((1 / 2 : ℂ) • (A₀ * A₀ * B₁) + A₀ * B₁ * A₀ + (1 / 2 : ℂ) • (B₁ * A₀ * A₀)) -
      ((t ^ 5 / 20 : ℝ) : ℂ) •
        ((1 / 3 : ℂ) • (A₀ * A₀ * B₂) + A₀ * B₂ * A₀ + (1 / 3 : ℂ) • (B₂ * A₀ * A₀) +
         (1 / 2 : ℂ) • (A₀ * B₁ * B₁) + (1 / 4 : ℂ) • (B₁ * A₀ * B₁) +
         (1 / 2 : ℂ) • (B₁ * B₁ * A₀)) -
      ((t ^ 6 / 24 : ℝ) : ℂ) •
        ((1 / 3 : ℂ) • (A₀ * B₁ * B₂) + (1 / 2 : ℂ) • (A₀ * B₂ * B₁) +
         (1 / 6 : ℂ) • (B₁ * A₀ * B₂) + (1 / 6 : ℂ) • (B₂ * A₀ * B₁) +
         (1 / 2 : ℂ) • (B₁ * B₂ * A₀) + (1 / 3 : ℂ) • (B₂ * B₁ * A₀) +
         (1 / 4 : ℂ) • (B₁ * B₁ * B₁)) -
      ((t ^ 7 / 28 : ℝ) : ℂ) •
        ((1 / 3 : ℂ) • (A₀ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * A₀ * B₂) +
         (1 / 3 : ℂ) • (B₂ * B₂ * A₀) + (1 / 6 : ℂ) • (B₁ * B₁ * B₂) +
         (1 / 4 : ℂ) • (B₁ * B₂ * B₁) + (1 / 6 : ℂ) • (B₂ * B₁ * B₁)) -
      ((t ^ 8 / 32 : ℝ) : ℂ) •
        ((1 / 6 : ℂ) • (B₁ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * B₁ * B₂) +
         (1 / 6 : ℂ) • (B₂ * B₂ * B₁)) -
      ((t ^ 9 / 36 : ℝ) : ℂ) • ((1 / 9 : ℂ) • (B₂ * B₂ * B₂)) := by
  let A : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
  let N₂ := A₀ * A₀ * A₀
  let N₃ := (1 / 2 : ℂ) • (A₀ * A₀ * B₁) + A₀ * B₁ * A₀ + (1 / 2 : ℂ) • (B₁ * A₀ * A₀)
  let N₄ := (1 / 3 : ℂ) • (A₀ * A₀ * B₂) + A₀ * B₂ * A₀ + (1 / 3 : ℂ) • (B₂ * A₀ * A₀) +
    (1 / 2 : ℂ) • (A₀ * B₁ * B₁) + (1 / 4 : ℂ) • (B₁ * A₀ * B₁) + (1 / 2 : ℂ) • (B₁ * B₁ * A₀)
  let N₅ := (1 / 3 : ℂ) • (A₀ * B₁ * B₂) + (1 / 2 : ℂ) • (A₀ * B₂ * B₁) +
    (1 / 6 : ℂ) • (B₁ * A₀ * B₂) + (1 / 6 : ℂ) • (B₂ * A₀ * B₁) +
    (1 / 2 : ℂ) • (B₁ * B₂ * A₀) + (1 / 3 : ℂ) • (B₂ * B₁ * A₀) + (1 / 4 : ℂ) • (B₁ * B₁ * B₁)
  let N₆ := (1 / 3 : ℂ) • (A₀ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * A₀ * B₂) +
    (1 / 3 : ℂ) • (B₂ * B₂ * A₀) + (1 / 6 : ℂ) • (B₁ * B₁ * B₂) +
    (1 / 4 : ℂ) • (B₁ * B₂ * B₁) + (1 / 6 : ℂ) • (B₂ * B₁ * B₁)
  let N₇ := (1 / 6 : ℂ) • (B₁ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * B₁ * B₂) +
    (1 / 6 : ℂ) • (B₂ * B₂ * B₁)
  let N₈ := (1 / 9 : ℂ) • (B₂ * B₂ * B₂)
  have hintegrand : ∀ ξ : ℝ,
      cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ =
        ((ξ ^ 2 : ℝ) : ℂ) • N₂ + ((ξ ^ 3 : ℝ) : ℂ) • N₃ + ((ξ ^ 4 : ℝ) : ℂ) • N₄ +
        ((ξ ^ 5 : ℝ) : ℂ) • N₅ + ((ξ ^ 6 : ℝ) : ℂ) • N₆ + ((ξ ^ 7 : ℝ) : ℂ) • N₇ +
        ((ξ ^ 8 : ℝ) : ℂ) • N₈ := by
    intro ξ; rw [cayleyMagnusTerm_quad_one]
    simp only [A, N₂, N₃, N₄, N₅, N₆, N₇, N₈, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, Matrix.mul_assoc, ofReal_pow, ofReal_div, ofReal_ofNat]
    module
  change -(1 / 4 : ℂ) •
    (∫ ξ in (0 : ℝ)..t, cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ) = _
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hintegrand ξ, integral_pow_sum7]
  simp only [N₂, N₃, N₄, N₅, N₆, N₇, N₈, sub_eq_add_neg, smul_add, smul_smul,
    ofReal_div, ofReal_ofNat]
  module

/-- **Explicit third Cayley–Magnus term `Ω₃(t)` for a quadratic matrix polynomial**
(`\label{lemma:2}`, eqs. (19)–(20)): `Ω₃(t) = -(t³ / 12) A₀³ + O(t⁴)`. -/
theorem cayleyMagnusTerm_quad_three (A₀ B₁ B₂ : Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm (fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 3 t =
      -((t ^ 3 / 12 : ℝ) : ℂ) • (A₀ * A₀ * A₀) + cayleyMagnusQuadThreeRem A₀ B₁ B₂ t := by
  let A : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
  change cayleyMagnusTerm A 3 t = _
  rw [cayleyMagnusTerm_succ_succ_succ, Nat.zero_add,
    show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton,
    show 2 - 1 = 1 from rfl]
  have h1 := cayleyMagnusTerm_quad_three_comm A₀ B₁ B₂ t
  have h2 := cayleyMagnusTerm_quad_three_triple A₀ B₁ B₂ t
  dsimp only [A]
  rw [sub_eq_add_neg, ← neg_smul, h1, h2]
  dsimp only [cayleyMagnusQuadThreeRem]
  abel

/-- Explicit `O(δt⁵)` remainder in Lemma 2 (`\label{lemma:2}`, eqs. (19)–(20)) between
`cayleyMagnusTrunc A 3 δt` and `A₁ - (1 / 6) [A₁, A₂] - (1 / 12) A₁³`. -/
noncomputable def cayleyMagnusLemma2Rem
    (A₀ B₁ B₂ : Matrix n n ℂ) (δt : ℝ) : Matrix n n ℂ :=
  let C₀₁ := A₀ * B₁ - B₁ * A₀; let C₀₂ := A₀ * B₂ - B₂ * A₀; let C₁₂ := B₁ * B₂ - B₂ * B₁
  ((δt ^ 5 : ℝ) : ℂ) • (-(1 / 360 : ℂ) • C₁₂ +
    (1 / 120 : ℂ) • ((C₀₁ * B₁ - B₁ * C₀₁) + (C₀₂ * A₀ - A₀ * C₀₂)) - (1 / 20 : ℂ) •
      ((1 / 3 : ℂ) • (A₀ * A₀ * B₂) + A₀ * B₂ * A₀ + (1 / 3 : ℂ) • (B₂ * A₀ * A₀) +
       (1 / 2 : ℂ) • (A₀ * B₁ * B₁) + (1 / 4 : ℂ) • (B₁ * A₀ * B₁) + (1 / 2 : ℂ) • (B₁ * B₁ * A₀)) +
    (1 / 12 : ℂ) • ((1 / 3 : ℂ) • (A₀ * A₀ * B₂ + A₀ * B₂ * A₀ + B₂ * A₀ * A₀) +
      (1 / 4 : ℂ) • (A₀ * B₁ * B₁ + B₁ * A₀ * B₁ + B₁ * B₁ * A₀))) +
  ((δt ^ 6 : ℝ) : ℂ) • ((1 / 144 : ℂ) • ((C₀₁ * B₂ - B₂ * C₀₁) + (C₀₂ * B₁ - B₁ * C₀₂)) +
    (1 / 720 : ℂ) • (C₁₂ * A₀ - A₀ * C₁₂) - (1 / 24 : ℂ) •
      ((1 / 3 : ℂ) • (A₀ * B₁ * B₂) + (1 / 2 : ℂ) • (A₀ * B₂ * B₁) + (1 / 6 : ℂ) • (B₁ * A₀ * B₂) +
       (1 / 6 : ℂ) • (B₂ * A₀ * B₁) + (1 / 2 : ℂ) • (B₁ * B₂ * A₀) + (1 / 3 : ℂ) • (B₂ * B₁ * A₀) +
       (1 / 4 : ℂ) • (B₁ * B₁ * B₁)) +
    (1 / 12 : ℂ) • ((1 / 6 : ℂ) • (A₀ * B₁ * B₂ + A₀ * B₂ * B₁ + B₁ * A₀ * B₂ +
      B₂ * A₀ * B₁ + B₁ * B₂ * A₀ + B₂ * B₁ * A₀) + (1 / 8 : ℂ) • (B₁ * B₁ * B₁))) +
  ((δt ^ 7 : ℝ) : ℂ) • ((1 / 168 : ℂ) • (C₀₂ * B₂ - B₂ * C₀₂) +
    (1 / 840 : ℂ) • (C₁₂ * B₁ - B₁ * C₁₂) - (1 / 28 : ℂ) •
      ((1 / 3 : ℂ) • (A₀ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * A₀ * B₂) + (1 / 3 : ℂ) • (B₂ * B₂ * A₀) +
       (1 / 6 : ℂ) • (B₁ * B₁ * B₂) + (1 / 4 : ℂ) • (B₁ * B₂ * B₁) + (1 / 6 : ℂ) • (B₂ * B₁ * B₁)) +
    (1 / 12 : ℂ) • ((1 / 9 : ℂ) • (A₀ * B₂ * B₂ + B₂ * A₀ * B₂ + B₂ * B₂ * A₀) +
      (1 / 12 : ℂ) • (B₁ * B₁ * B₂ + B₁ * B₂ * B₁ + B₂ * B₁ * B₁))) +
  ((δt ^ 8 : ℝ) : ℂ) • ((1 / 960 : ℂ) • (C₁₂ * B₂ - B₂ * C₁₂) - (1 / 32 : ℂ) •
      ((1 / 6 : ℂ) • (B₁ * B₂ * B₂) + (1 / 9 : ℂ) • (B₂ * B₁ * B₂) + (1 / 6 : ℂ) • (B₂ * B₂ * B₁)) +
    (1 / 12 : ℂ) • ((1 / 18 : ℂ) • (B₁ * B₂ * B₂ + B₂ * B₁ * B₂ + B₂ * B₂ * B₁)))

/-- **Quadratic-polynomial algebraic identity for Lemma 2 (`\label{lemma:2}`, eqs. (19)–(20))**:
for a quadratic matrix generator `A(s) = A₀ + s B₁ + s² B₂`, the 3-term Cayley–Magnus truncation
`cayleyMagnusTrunc A 3 δt` and the Gauss–Legendre moment generator
`A₁ - (1 / 6) [A₁, A₂] - (1 / 12) A₁³` (with `A₁ = glMoment1 A 0 δt`, `A₂ = glMoment2 A 0 δt`)
agree identically in `δt¹`, `δt²`, `δt³`, and `δt⁴`, differing solely by the explicit `O(δt⁵)`
matrix polynomial `cayleyMagnusLemma2Rem A₀ B₁ B₂ δt` in `δt⁵, …, δt⁸` (with `δt⁴` and `δt⁹`
cancelling). The full analytic Lemma 2 for general `C⁴` generators and ODE propagators
`Y(δt) = cayleyPos (Ω(δt))` with `O(δt⁵)` asymptotics is proved in `CayleyMagnusAsymptotics.lean`
(`cayleyMagnus_lemma2`). -/
theorem cayleyMagnusTrunc_three_sub_glMoments_quad [DecidableEq n]
    (A₀ B₁ B₂ : Matrix n n ℂ) (δt : ℝ) :
    let A : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
    cayleyMagnusTrunc A 3 δt -
        cayleyMagnus4GenPos (glMoment1 A 0 δt) (glMoment2 A 0 δt) =
      cayleyMagnusLemma2Rem A₀ B₁ B₂ δt := by
  intro A
  have hA_eq : A = fun s ↦ A₀ + ((s - 0 : ℝ) : ℂ) • B₁ + ((s - 0 : ℝ) ^ 2 : ℂ) • B₂ := by
    ext s; simp [A]
  have hm1 : glMoment1 A 0 δt =
      (δt : ℂ) • A₀ + ((δt ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((δt ^ 3 / 3 : ℝ) : ℂ) • B₂ := by
    rw [hA_eq]; exact glMoment1_quad_poly A₀ B₁ B₂ 0 δt
  have hm2 : glMoment2 A 0 δt = ((δt ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((δt ^ 3 / 2 : ℝ) : ℂ) • B₂ := by
    rw [hA_eq]; exact glMoment2_quad_poly A₀ B₁ B₂ 0 δt
  rw [cayleyMagnusTrunc_three, cayleyMagnusTerm_quad_one, cayleyMagnusTerm_quad_two,
    cayleyMagnusTerm_quad_three, cayleyMagnus4GenPos_def, hm1, hm2]
  dsimp only [cayleyMagnusQuadThreeRem, cayleyMagnusLemma2Rem]
  simp only [pow_three, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul, Matrix.mul_assoc,
    ofReal_pow, ofReal_div, ofReal_ofNat]
  module

end Lemma2PolynomialVerification

end CayleyMagnusSeries

end Papers.arxiv_2603_11697
