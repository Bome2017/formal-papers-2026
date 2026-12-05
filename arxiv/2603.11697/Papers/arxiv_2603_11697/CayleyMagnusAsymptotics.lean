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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2603_11697.CayleyMagnusExpansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing

/-!
# Asymptotic Order Analysis of the Cayley–Magnus Truncation and Lemma 2

This module formalizes the analytic order estimates in Appendix A.1 of Boris Wembe, Usman Ali,
Torsten Meier, and Sina Ober-Blöbaum, *Cayley Commutator-free Methods for Krotov-Type Algorithms
in Quantum Optimal Control* (`arXiv:2603.11697`), proved unconditionally under standard Lean
axioms:

- **Inverse Cayley transform and ODE-to-`Ω` bridge**: `cayleyPosInv`, `cayleyPos_cayleyPosInv`,
  `hasDerivAt_matrix_inv`, the local ODE-to-`Ω` bridge (`cayleyPosInv_ode_bridge`), and the
  local Lipschitz estimate `cayleyPos_sub_isBigO`.
- **Appendix A.1 Truncation Lemma (`eq:Cayley-truncate-expension`)**: for every `p ≥ 1`,
  `cayleyMagnusTrunc_isBigO` and `cayleyPos_cayleyMagnusTrunc_isBigO` establish the local
  truncation error `O(t^{p+1})`, plus the `p = 3` fourth-order superconvergence
  `cayleyMagnusTrunc_three_isBigO` and `cayleyPos_cayleyMagnusTrunc_three_isBigO` (`O(t^5)`) when
  `A` is `C¹` near `0`.
- **Full Lemma 2 (`\label{lemma:2}`, eqs. (19)–(20))**: for any `C⁴` generator `A` near `0` and
  any propagator `Y` solving `Y' = A Y` with `Y 0 = 1`, `cayleyMagnus_lemma2` establishes
  `Y(δt) = cayleyPos (A₁ - (1/6)[A₁, A₂] - (1/12) A₁³) + O(δt^5)`, together with the
  non-degenerate witness `cayleyMagnus_lemma2_nondegenerate`.
-/

public section

open Complex Matrix Filter Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2603_11697

@[instance_reducible]
private noncomputable def instENormedAddMonoidMatrixComplexAsymp {n : Type*} [Fintype n] :
    ENormedAddMonoid (Matrix n n ℂ) :=
  @NormedAddGroup.toENormedAddMonoid _ Matrix.normedAddCommGroup.toNormedAddGroup

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
  instENormedAddMonoidMatrixComplexAsymp

section MatrixNormAndAsymptoticHelpers

private lemma continuousOn_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n]

private lemma norm_matrix_mul_le (X Y : Matrix n n ℂ) :
    ‖X * Y‖ ≤ (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [Matrix.mul_apply]
  calc ‖∑ k, X i k * Y k j‖
      ≤ ∑ k : n, ‖X i k * Y k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (X i) k).trans (norm_le_pi_norm X i))
          ((norm_le_pi_norm (Y k) j).trans (norm_le_pi_norm Y k)) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖ := by simp [mul_assoc]

private lemma isBigO_fun_const_smul {l : Filter ℝ} {f : ℝ → Matrix n n ℂ} {u : ℝ → ℝ} (c : ℂ)
    (hf : f =O[l] u) : (fun t ↦ c • f t) =O[l] u := hf.const_smul_left c

private lemma isBigO_fun_sum {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {f : ι → ℝ → Matrix n n ℂ} {u : ℝ → ℝ} (hf : ∀ i ∈ s, f i =O[l] u) :
    (fun t ↦ ∑ i ∈ s, f i t) =O[l] u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero u l
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBigO_pow_of_le {k m : ℕ} (hkm : k ≤ m) :
    (fun t : ℝ ↦ t ^ m) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k) :=
  IsBigO.of_bound 1 <| by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg t) ht.le hkm

private lemma isBigO_matrix_mul {l : Filter ℝ} {f g : ℝ → Matrix n n ℂ} {u v : ℝ → ℝ}
    (hf : f =O[l] u) (hg : g =O[l] v) : (fun t ↦ f t * g t) =O[l] (fun t ↦ u t * v t) := by
  rcases hf.bound with ⟨C₁, hC₁⟩; rcases hg.bound with ⟨C₂, hC₂⟩
  refine IsBigO.of_bound ((Fintype.card n : ℝ) * max C₁ 0 * max C₂ 0) ?_
  filter_upwards [hC₁, hC₂] with t ht₁ ht₂
  have h1 := ht₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg _))
  have h2 := ht₂.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (norm_nonneg _))
  calc ‖f t * g t‖ ≤ (Fintype.card n : ℝ) * ‖f t‖ * ‖g t‖ := norm_matrix_mul_le _ _
    _ ≤ (Fintype.card n : ℝ) * (max C₁ 0 * ‖u t‖) * (max C₂ 0 * ‖v t‖) := by gcongr
    _ = (Fintype.card n : ℝ) * max C₁ 0 * max C₂ 0 * ‖u t * v t‖ := by
        simp only [Real.norm_eq_abs, abs_mul]; ring

private lemma isBigO_matrix_mul_pow {f g : ℝ → Matrix n n ℂ} {a b c : ℕ}
    (hf : f =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ a)) (hg : g =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ b))
    (hc : c ≤ a + b := by omega) :
    (fun t ↦ f t * g t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ c) :=
  ((isBigO_matrix_mul hf hg).congr (fun _ ↦ rfl) (fun t ↦ (pow_add t a b).symm)).trans
    (isBigO_pow_of_le hc)

private lemma isBigO_matrix_comm_pow {f g : ℝ → Matrix n n ℂ} {a b c : ℕ}
    (hf : f =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ a)) (hg : g =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ b))
    (hc : c ≤ a + b := by omega) :
    (fun t ↦ f t * g t - g t * f t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ c) :=
  (isBigO_matrix_mul_pow hf hg hc).sub (isBigO_matrix_mul_pow hg hf (by omega))

private lemma isBigO_matrix_mul3_pow {f g h : ℝ → Matrix n n ℂ} {a b c d : ℕ}
    (hf : f =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ a)) (hg : g =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ b))
    (hh : h =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ c)) (hd : d ≤ a + b + c := by omega) :
    (fun t ↦ f t * g t * h t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ d) :=
  isBigO_matrix_mul_pow (isBigO_matrix_mul_pow hf hg (le_refl (a + b))) hh hd

private lemma isBigO_smul_pow (M : Matrix n n ℂ) {k j : ℕ} (hjk : j ≤ k) :
    (fun t : ℝ ↦ ((t ^ k : ℝ) : ℂ) • M) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ j) :=
  (IsBigO.of_bound ‖M‖ (Filter.Eventually.of_forall fun t ↦ by
    rw [norm_smul, Complex.norm_real, mul_comm])).trans (isBigO_pow_of_le hjk)

private lemma isBigO_integral_pow {F : ℝ → Matrix n n ℂ} {k m : ℕ}
    (hF : F =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k)) (hm : m ≤ k + 1 := by omega) :
    (fun t ↦ ∫ ξ in (0 : ℝ)..t, F ξ) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ m) := by
  rcases hF.bound with ⟨C₀, hbd⟩
  rw [Metric.eventually_nhds_iff] at hbd
  rcases hbd with ⟨ε, hε, hball⟩
  set C := max C₀ 0
  have h1 : (fun t ↦ ∫ ξ in (0 : ℝ)..t, F ξ) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (k + 1)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hbound : ∀ ξ ∈ Set.uIoc (0 : ℝ) t, ‖F ξ‖ ≤ C * |t| ^ k := fun ξ hξ ↦ by
      have hmem := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hξ)
      have habs : |ξ| ≤ |t| := by
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hFξ := (hball (by rw [Real.dist_eq, sub_zero]; exact habs.trans_lt ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
      simp only [Real.norm_eq_abs, abs_pow] at hFξ
      exact hFξ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs k)
        (le_max_right _ _))
    simpa [Real.norm_eq_abs, abs_pow, pow_succ, mul_assoc] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  exact h1.trans (isBigO_pow_of_le hm)

private lemma hasDerivAt_matrix_mul' {f g : ℝ → Matrix n n ℂ} {f' g' : Matrix n n ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simpa [Matrix.mul_apply, add_apply, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k).mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg k) j)

private lemma continuousOn_matrix_mul {s : Set ℝ} {f g : ℝ → Matrix n n ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t * g t) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuousOn_finset_sum' _ fun k _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hf i) k).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hg k) j)

private lemma intervalIntegrable_of_continuousOn_Icc {F : ℝ → Matrix n n ℂ} {r t : ℝ}
    (hF : ContinuousOn F (Set.Icc (-r) r)) (ht : t ∈ Set.Icc (-r) r) :
    IntervalIntegrable F MeasureTheory.volume 0 t := by
  refine (hF.mono fun x hx ↦ ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩

private lemma continuousOn_primitive_Icc {F : ℝ → Matrix n n ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F (Set.Icc (-r) r)) :
    ContinuousOn (fun t ↦ ∫ ξ in (0 : ℝ)..t, F ξ) (Set.Icc (-r) r) := by
  have hint : IntervalIntegrable F MeasureTheory.volume (-r) r :=
    (hF.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Set.uIcc (-r) r := by
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
  have h := intervalIntegral.continuousOn_primitive_interval' hint h0
  rw [Set.uIcc_of_le (by linarith)] at h; exact h

private lemma hasDerivAt_primitive_Ioo {F : ℝ → Matrix n n ℂ} {r t : ℝ}
    (hF : ContinuousOn F (Set.Icc (-r) r)) (ht : t ∈ Set.Ioo (-r) r) :
    HasDerivAt (fun s ↦ ∫ ξ in (0 : ℝ)..s, F ξ) (F t) t := by
  have hint := intervalIntegrable_of_continuousOn_Icc hF (Set.Ioo_subset_Icc_self ht)
  have hcontAt : ContinuousAt F t :=
    hF.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self)
  have hmeas : StronglyMeasurableAtFilter F (𝓝 t) MeasureTheory.volume :=
    @ContinuousOn.stronglyMeasurableAtFilter _ (Matrix n n ℂ) _ _ _
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace _ _ _ _ _
      isOpen_Ioo (hF.mono Set.Ioo_subset_Icc_self) t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

private lemma exists_Icc_continuousOn {A : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t) :
    ∃ r > 0, ContinuousOn A (Set.Icc (-r) r) ∧ ∃ M ≥ 0, ∀ t ∈ Set.Icc (-r) r, ‖A t‖ ≤ M := by
  rcases Metric.eventually_nhds_iff.mp hA with ⟨ε, hε, hcont⟩
  have hcontOn : ContinuousOn A (Set.Icc (-(ε / 2)) (ε / 2)) := fun t ht ↦
    (hcont (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [ht.1],
      by linarith [ht.2]⟩)).continuousWithinAt
  rcases isCompact_Icc.exists_bound_of_continuousOn hcontOn with ⟨M, hM⟩
  exact ⟨ε / 2, by linarith, hcontOn, max M 0, le_max_right _ _,
    fun t ht ↦ (hM t ht).trans (le_max_left _ _)⟩

end MatrixNormAndAsymptoticHelpers

section Part1InverseCayleyAndODEBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Inverse of the positive-sign Cayley transform:
`cayleyPosInv Y = 2 • ((1 + Y)⁻¹ * (Y - 1))`. -/
noncomputable def cayleyPosInv (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ) • ((1 + Y)⁻¹ * (Y - 1))

/-- Definitional unfolding of `cayleyPosInv`. -/
lemma cayleyPosInv_def (Y : Matrix n n ℂ) :
    cayleyPosInv Y = (2 : ℂ) • ((1 + Y)⁻¹ * (Y - 1)) := by
  unfold cayleyPosInv; rfl

/-- `cayleyPosInv 1 = 0`. -/
@[simp]
lemma cayleyPosInv_one : cayleyPosInv (1 : Matrix n n ℂ) = 0 := by
  simp [cayleyPosInv_def]

private lemma one_sub_half_cayleyPosInv {Y : Matrix n n ℂ} (hY : IsUnit (1 + Y).det) :
    1 - (1 / 2 : ℂ) • cayleyPosInv Y = (2 : ℂ) • (1 + Y)⁻¹ := by
  rw [cayleyPosInv_def, smul_smul]; norm_num
  calc (1 : Matrix n n ℂ) - (1 + Y)⁻¹ * (Y - 1)
      = (1 + Y)⁻¹ * ((1 + Y) - (Y - 1)) := by conv_rhs => rw [mul_sub, nonsing_inv_mul _ hY]
    _ = (1 + Y)⁻¹ * ((2 : ℂ) • (1 : Matrix n n ℂ)) := by
        congr 1; simp only [two_smul, sub_eq_add_neg]; abel
    _ = (2 : ℂ) • (1 + Y)⁻¹ := by rw [mul_smul_comm, Matrix.mul_one]

private lemma one_add_half_cayleyPosInv {Y : Matrix n n ℂ} (hY : IsUnit (1 + Y).det) :
    1 + (1 / 2 : ℂ) • cayleyPosInv Y = (2 : ℂ) • ((1 + Y)⁻¹ * Y) := by
  rw [cayleyPosInv_def, smul_smul]; norm_num
  calc (1 : Matrix n n ℂ) + (1 + Y)⁻¹ * (Y - 1)
      = (1 + Y)⁻¹ * ((1 + Y) + (Y - 1)) := by conv_rhs => rw [mul_add, nonsing_inv_mul _ hY]
    _ = (1 + Y)⁻¹ * ((2 : ℂ) • Y) := by congr 1; simp only [two_smul, sub_eq_add_neg]; abel
    _ = (2 : ℂ) • ((1 + Y)⁻¹ * Y) := by rw [mul_smul_comm]

/-- When `1 + Y` is invertible, `1 - (1 / 2) • cayleyPosInv Y` is invertible. -/
theorem isUnit_one_sub_half_cayleyPosInv {Y : Matrix n n ℂ} (hY : IsUnit (1 + Y).det) :
    IsUnit (1 - (1 / 2 : ℂ) • cayleyPosInv Y).det := by
  rw [one_sub_half_cayleyPosInv hY, Matrix.det_smul, Matrix.det_nonsing_inv]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))).mul hY.ringInverse

/-- Right-inverse identity: when `1 + Y` is invertible, `cayleyPos (cayleyPosInv Y) = Y`. -/
theorem cayleyPos_cayleyPosInv {Y : Matrix n n ℂ} (hY : IsUnit (1 + Y).det) :
    cayleyPos (cayleyPosInv Y) = Y := by
  have hinv : (1 - (1 / 2 : ℂ) • cayleyPosInv Y)⁻¹ = (1 / 2 : ℂ) • (1 + Y) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [one_sub_half_cayleyPosInv hY, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_nonsing_inv _ hY]; norm_num
  rw [cayleyPos_def, hinv, one_add_half_cayleyPosInv hY, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hY, Matrix.one_mul]; norm_num

private lemma continuousAt_matrix_inv {M : ℝ → Matrix n n ℂ} {t : ℝ}
    (hM : ContinuousAt M t) (hUnit : IsUnit (M t).det) :
    ContinuousAt (fun s ↦ (M s)⁻¹) t := by
  have heq : (fun s ↦ (M s)⁻¹) = fun s ↦ (M s).det⁻¹ • (M s).adjugate := by
    ext s i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (((Continuous.matrix_det continuous_id).continuousAt.comp hM).inv₀
    (isUnit_iff_ne_zero.mp hUnit)).smul
    ((Continuous.matrix_adjugate continuous_id).continuousAt.comp hM)

/-- Derivative of the matrix inverse: if `HasDerivAt M M' t` and `(M t).det` is a unit, then
`HasDerivAt (fun s ↦ (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t`. -/
theorem hasDerivAt_matrix_inv {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hUnit : IsUnit (M t).det) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t := by
  have hinv_cont := continuousAt_matrix_inv hM.continuousAt hUnit
  have hdet_cont : ContinuousAt (fun s ↦ (M s).det) t :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hM.continuousAt
  have hUnit_ev : ∀ᶠ s in 𝓝 t, IsUnit (M s).det :=
    (hdet_cont.eventually_ne (isUnit_iff_ne_zero.mp hUnit)).mono fun _ hs ↦
      isUnit_iff_ne_zero.mpr hs
  have hM_slope : Tendsto (slope M t) (𝓝[≠] t) (𝓝 M') := hasDerivAt_iff_tendsto_slope.mp hM
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have hmul_tendsto :
      Tendsto (fun s ↦ -(M s)⁻¹ * slope M t s * (M t)⁻¹) (𝓝[≠] t)
        (𝓝 (-(M t)⁻¹ * M' * (M t)⁻¹)) :=
    (((hinv_cont.neg).tendsto.mono_left nhdsWithin_le_nhds).mul hM_slope).mul tendsto_const_nhds
  refine hmul_tendsto.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hUnit_ev] with s hUs
  have hsub : (M s)⁻¹ - (M t)⁻¹ = -(M s)⁻¹ * (M s - M t) * (M t)⁻¹ := by
    calc (M s)⁻¹ - (M t)⁻¹
        = (M s)⁻¹ * (M t * (M t)⁻¹) - ((M s)⁻¹ * M s) * (M t)⁻¹ := by
          rw [mul_nonsing_inv _ hUnit, Matrix.mul_one, nonsing_inv_mul _ hUs, Matrix.one_mul]
      _ = -(M s)⁻¹ * (M s - M t) * (M t)⁻¹ := by
          simp only [Matrix.mul_assoc, neg_mul, mul_sub, sub_mul]; abel
  simp only [slope_def_module, hsub, smul_mul_assoc, mul_smul_comm]

/-- **ODE-to-`Ω` bridge**: if `Y 0 = 1` and `Y' = A Y` on a neighborhood of `0`, then
`Ω t = cayleyPosInv (Y t)` satisfies `Ω 0 = 0`, `Y = cayleyPos ∘ Ω` near `0`,
`1 - (1 / 2) • Ω` is invertible near `0`, and `Ω` solves the Cayley–Magnus ODE near `0`. -/
theorem cayleyPosInv_ode_bridge {A Y : ℝ → Matrix n n ℂ}
    (hY0 : Y 0 = 1) (hY_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t) :
    let Ω := fun t ↦ cayleyPosInv (Y t)
    Ω 0 = 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), Y t = cayleyPos (Ω t)) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 - (1 / 2 : ℂ) • Ω t).det) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt Ω
        (A t - (1 / 2 : ℂ) • (Ω t * A t - A t * Ω t) - (1 / 4 : ℂ) • (Ω t * A t * Ω t)) t) := by
  intro Ω
  have h1Y0_unit : IsUnit (1 + Y 0).det := by
    rw [hY0, show (1 : Matrix n n ℂ) + 1 = (2 : ℂ) • (1 : Matrix n n ℂ) by rw [two_smul],
      Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have h1Y_cont : ContinuousAt (fun s ↦ (1 + Y s).det) 0 :=
    (Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_const.add hY_ode.self_of_nhds.continuousAt)
  have h1Y_unit_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 + Y t).det :=
    (h1Y_cont.eventually_ne (isUnit_iff_ne_zero.mp h1Y0_unit)).mono fun _ hs ↦
      isUnit_iff_ne_zero.mpr hs
  have hrel_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Y t = cayleyPos (Ω t) :=
    h1Y_unit_ev.mono fun _ ht ↦ (cayleyPos_cayleyPosInv ht).symm
  have hUnit_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 - (1 / 2 : ℂ) • Ω t).det :=
    h1Y_unit_ev.mono fun _ ht ↦ isUnit_one_sub_half_cayleyPosInv ht
  refine ⟨by simp [Ω, hY0], hrel_ev, hUnit_ev, ?_⟩
  filter_upwards [hY_ode, h1Y_unit_ev, hrel_ev.eventually_nhds, hUnit_ev] with
    t hYt h1Yt hrel_t hUt
  have h1pY : HasDerivAt (fun s ↦ (1 : Matrix n n ℂ) + Y s) (A t * Y t) t := by
    rw [← zero_add (A t * Y t)]; exact (hasDerivAt_const t (1 : Matrix n n ℂ)).fun_add hYt
  have hYm1 : HasDerivAt (fun s ↦ Y s - (1 : Matrix n n ℂ)) (A t * Y t) t := by
    rw [← sub_zero (A t * Y t)]; exact hYt.fun_sub (hasDerivAt_const t (1 : Matrix n n ℂ))
  have hΩ_deriv : HasDerivAt Ω
      ((2 : ℂ) • ((-(1 + Y t)⁻¹ * (A t * Y t) * (1 + Y t)⁻¹) * (Y t - 1) +
        (1 + Y t)⁻¹ * (A t * Y t))) t :=
    (hasDerivAt_matrix_mul' (hasDerivAt_matrix_inv h1pY h1Yt) hYm1).fun_const_smul (2 : ℂ)
  have heq := eq_cayleyPos_deriv_of_hasDerivAt hΩ_deriv hYt hrel_t hUt
  rwa [← heq]

/-- Algebraic difference identity for `cayleyPos`: when `1 - (1/2) • B₁` and `1 - (1/2) • B₂`
are invertible,
`cayleyPos B₁ - cayleyPos B₂ = (1 - (1/2) • B₁)⁻¹ * (B₁ - B₂) * (1 - (1/2) • B₂)⁻¹`. -/
theorem cayleyPos_sub_cayleyPos {B₁ B₂ : Matrix n n ℂ}
    (h1 : IsUnit (1 - (1 / 2 : ℂ) • B₁).det) (h2 : IsUnit (1 - (1 / 2 : ℂ) • B₂).det) :
    cayleyPos B₁ - cayleyPos B₂ =
      (1 - (1 / 2 : ℂ) • B₁)⁻¹ * (B₁ - B₂) * (1 - (1 / 2 : ℂ) • B₂)⁻¹ := by
  set M₁ := 1 - (1 / 2 : ℂ) • B₁; set P₁ := 1 + (1 / 2 : ℂ) • B₁
  set M₂ := 1 - (1 / 2 : ℂ) • B₂; set P₂ := 1 + (1 / 2 : ℂ) • B₂
  have hmid : P₁ * M₂ - M₁ * P₂ = B₁ - B₂ := by
    simp only [M₁, P₁, M₂, P₂, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]; norm_num; module
  rw [cayleyPos_def, cayleyPos_eq_mul_inv h2]
  calc M₁⁻¹ * P₁ - P₂ * M₂⁻¹
      = M₁⁻¹ * P₁ * (M₂ * M₂⁻¹) - (M₁⁻¹ * M₁) * P₂ * M₂⁻¹ := by
        rw [mul_nonsing_inv _ h2, Matrix.mul_one, nonsing_inv_mul _ h1, Matrix.one_mul]
    _ = M₁⁻¹ * (P₁ * M₂ - M₁ * P₂) * M₂⁻¹ := by simp only [Matrix.mul_assoc, mul_sub, sub_mul]
    _ = M₁⁻¹ * (B₁ - B₂) * M₂⁻¹ := by rw [hmid]

/-- **Local Lipschitz stability of `cayleyPos` near `0`**: if `f, g → 0` at `𝓝 0` and
`f - g = O(h)`, then `cayleyPos ∘ f - cayleyPos ∘ g = O(h)`. -/
theorem cayleyPos_sub_isBigO {f g : ℝ → Matrix n n ℂ} {h : ℝ → ℝ}
    (hf : Tendsto f (𝓝 (0 : ℝ)) (𝓝 0)) (hg : Tendsto g (𝓝 (0 : ℝ)) (𝓝 0))
    (hdiff : (fun t ↦ f t - g t) =O[𝓝 (0 : ℝ)] h) :
    (fun t ↦ cayleyPos (f t) - cayleyPos (g t)) =O[𝓝 (0 : ℝ)] h := by
  have hMf : Tendsto (fun t ↦ (1 : Matrix n n ℂ) - (1 / 2 : ℂ) • f t) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hf.const_smul (1 / 2 : ℂ))
  have hMg : Tendsto (fun t ↦ (1 : Matrix n n ℂ) - (1 / 2 : ℂ) • g t) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hg.const_smul (1 / 2 : ℂ))
  have hdet_cont : ContinuousAt (fun M : Matrix n n ℂ ↦ M.det) 1 :=
    (Continuous.matrix_det continuous_id).continuousAt
  have hUf : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 - (1 / 2 : ℂ) • f t).det :=
    ((hdet_cont.tendsto.comp hMf).eventually_ne (by simp)).mono fun _ hs ↦ isUnit_iff_ne_zero.mpr hs
  have hUg : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 - (1 / 2 : ℂ) • g t).det :=
    ((hdet_cont.tendsto.comp hMg).eventually_ne (by simp)).mono fun _ hs ↦ isUnit_iff_ne_zero.mpr hs
  have hinv_cont : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) 1 := by
    have heq : (fun M : Matrix n n ℂ ↦ M⁻¹) = fun M ↦ M.det⁻¹ • M.adjugate := by
      ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_cont.inv₀ (by simp)).smul (Continuous.matrix_adjugate continuous_id).continuousAt
  have hinv_f_O : (fun t ↦ (1 - (1 / 2 : ℂ) • f t)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hinv_cont.tendsto.comp hMf).isBigO_one ℝ
  have hinv_g_O : (fun t ↦ (1 - (1 / 2 : ℂ) • g t)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hinv_cont.tendsto.comp hMg).isBigO_one ℝ
  have hprod :
      (fun t ↦ (1 - (1 / 2 : ℂ) • f t)⁻¹ * (f t - g t) * (1 - (1 / 2 : ℂ) • g t)⁻¹) =O[𝓝 (0 : ℝ)]
        h := by
    simpa only [one_mul, mul_one] using
      isBigO_matrix_mul (isBigO_matrix_mul hinv_f_O hdiff) hinv_g_O
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hUf, hUg] with t h1 h2; exact (cayleyPos_sub_cayleyPos h1 h2).symm

end Part1InverseCayleyAndODEBridge

section Part2TruncationLemma

variable {n : Type*} [Fintype n]

private lemma cayleyMagnusTerm_zero_at_zero (A : ℝ → Matrix n n ℂ) (m : ℕ) :
    cayleyMagnusTerm A m 0 = 0 := by
  rcases m with _ | _ | _ | m <;>
    simp [cayleyMagnusTerm_zero, cayleyMagnusTerm_one, cayleyMagnusTerm_two,
      cayleyMagnusTerm_succ_succ_succ]

private lemma cayleyMagnusTrunc_zero_at_zero (A : ℝ → Matrix n n ℂ) (p : ℕ) :
    cayleyMagnusTrunc A p 0 = 0 := by
  simp [cayleyMagnusTrunc_def, cayleyMagnusTerm_zero_at_zero]

private lemma cayleyMagnusTerm_three_eq (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 3 t =
      -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        (cayleyMagnusTerm A 2 ξ * A ξ - A ξ * cayleyMagnusTerm A 2 ξ)) -
      (1 / 4 : ℂ) • (∫ ξ in (0 : ℝ)..t,
        cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ) := by
  rw [cayleyMagnusTerm_succ_succ_succ, Nat.zero_add,
    show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton, show 2 - 1 = 1 from rfl]

private lemma continuousOn_cayleyMagnusTerm_Icc {A : ℝ → Matrix n n ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ContinuousOn A (Set.Icc (-r) r)) (m : ℕ) :
    ContinuousOn (cayleyMagnusTerm A m) (Set.Icc (-r) r) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rw [show cayleyMagnusTerm A 0 = fun _ ↦ 0 from funext (cayleyMagnusTerm_zero A)]
      exact continuousOn_const
    · rw [show cayleyMagnusTerm A 1 = fun t ↦ ∫ ξ in (0 : ℝ)..t, A ξ from
        funext (cayleyMagnusTerm_one A)]
      exact continuousOn_primitive_Icc hr hA
    · have h1 := ih 1 (by omega)
      have hc := (continuousOn_matrix_mul h1 hA).sub (continuousOn_matrix_mul hA h1)
      rw [show cayleyMagnusTerm A 2 = fun t ↦ -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
          (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)) from
        funext (cayleyMagnusTerm_two A)]
      exact (continuousOn_primitive_Icc hr hc).const_smul (-(1 / 2 : ℂ))
    · have hm2 := ih (m + 2) (by omega)
      have hc := (continuousOn_matrix_mul hm2 hA).sub (continuousOn_matrix_mul hA hm2)
      rw [show cayleyMagnusTerm A (m + 3) = fun t ↦
          -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..t,
            (cayleyMagnusTerm A (m + 2) ξ * A ξ - A ξ * cayleyMagnusTerm A (m + 2) ξ)) -
          (1 / 4 : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1), ∫ ξ in (0 : ℝ)..t,
            cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ from
        funext (cayleyMagnusTerm_succ_succ_succ A m)]
      refine ((continuousOn_primitive_Icc hr hc).const_smul (-(1 / 2 : ℂ))).sub
        ((continuousOn_finset_sum' _ fun k hk ↦ continuousOn_primitive_Icc hr
          (continuousOn_matrix_mul (continuousOn_matrix_mul
            (ih (m + 2 - k) (by have := (Finset.mem_Icc.mp hk).1; omega)) hA)
            (ih k (by have := (Finset.mem_Icc.mp hk).2; omega)))).const_smul (1 / 4 : ℂ))

private lemma cayleyMagnusTerm_isBigO {A : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t) (m : ℕ) :
    cayleyMagnusTerm A m =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ m) := by
  have hA_O : A =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 0) := by
    simpa [pow_zero] using hA.self_of_nhds.tendsto.isBigO_one ℝ
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · exact (isBigO_zero _ _).congr (fun t ↦ (cayleyMagnusTerm_zero A t).symm) (fun _ ↦ rfl)
    · exact (isBigO_integral_pow hA_O (m := 1)).congr (fun t ↦ (cayleyMagnusTerm_one A t).symm)
        (fun _ ↦ rfl)
    · exact (isBigO_fun_const_smul (-(1 / 2 : ℂ))
        (isBigO_integral_pow (isBigO_matrix_comm_pow (ih 1 (by omega)) hA_O (c := 1))
          (m := 2))).congr
        (fun t ↦ (cayleyMagnusTerm_two A t).symm) (fun _ ↦ rfl)
    · have h1 := isBigO_fun_const_smul (-(1 / 2 : ℂ))
        (isBigO_integral_pow (isBigO_matrix_comm_pow (ih (m + 2) (by omega)) hA_O (c := m + 2))
          (m := m + 3))
      have h2 := isBigO_fun_const_smul (1 / 4 : ℂ)
        (isBigO_fun_sum (Finset.Icc 1 (m + 1)) fun k hk ↦ by
          have hk1 := (Finset.mem_Icc.mp hk).1; have hk2 := (Finset.mem_Icc.mp hk).2
          exact isBigO_integral_pow
            (isBigO_matrix_mul3_pow (ih (m + 2 - k) (by omega)) hA_O (ih k (by omega))
              (d := m + 2) (by omega)) (m := m + 3))
      exact (h1.sub h2).congr (fun t ↦ (cayleyMagnusTerm_succ_succ_succ A m t).symm) (fun _ ↦ rfl)

/-- On any compact interval `[-r, r]` (`r > 0`) where `A` is continuous, every Cayley–Magnus term
`cayleyMagnusTerm A m` is continuous on `[-r, r]` and satisfies an `O(|t|^m)` norm bound. -/
theorem cayleyMagnusTerm_continuousOn_and_bound {A : ℝ → Matrix n n ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ContinuousOn A (Set.Icc (-r) r)) (m : ℕ) :
    ContinuousOn (cayleyMagnusTerm A m) (Set.Icc (-r) r) ∧
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (-r) r, ‖cayleyMagnusTerm A m t‖ ≤ C * |t| ^ m := by
  have hcont := continuousOn_cayleyMagnusTerm_Icc hr hA m
  refine ⟨hcont, ?_⟩
  have hA_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-r) r by constructor <;> linarith)]
      with t ht
    exact hA.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self)
  rcases (cayleyMagnusTerm_isBigO hA_ev m).bound with ⟨C₀, hbd⟩
  rcases Metric.eventually_nhds_iff.mp hbd with ⟨ε, hε, hball⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M₀, hM₀⟩
  set C := max (max C₀ 0) (max M₀ 0 / (min ε r) ^ m)
  refine ⟨C, le_trans (le_max_right C₀ 0) (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases hlt : |t| < min ε r
  · have h1 := (hball (by rw [Real.dist_eq, sub_zero]; exact hlt.trans_le (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
    simp only [Real.norm_eq_abs, abs_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hlt
    have hpos : 0 < (min ε r) ^ m := pow_pos (lt_min hε hr) m
    have hM : ‖cayleyMagnusTerm A m t‖ ≤ max M₀ 0 := (hM₀ t ht).trans (le_max_left _ _)
    have hpow : (min ε r) ^ m ≤ |t| ^ m := pow_le_pow_left₀ (lt_min hε hr).le hlt m
    calc ‖cayleyMagnusTerm A m t‖ ≤ max M₀ 0 := hM
      _ = (max M₀ 0 / (min ε r) ^ m) * (min ε r) ^ m := by field_simp [hpos.ne']
      _ ≤ (max M₀ 0 / (min ε r) ^ m) * |t| ^ m := by gcongr
      _ ≤ C * |t| ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Exact ODE residual `R_p(t)` of the `p`-term Cayley–Magnus truncation `cayleyMagnusTrunc A p`. -/
noncomputable def cayleyMagnusTruncRes (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (cayleyMagnusTerm A p t * A t - A t * cayleyMagnusTerm A p t) +
  (1 / 4 : ℂ) • ∑ x ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun x ↦ p ≤ x.1 + x.2),
    cayleyMagnusTerm A x.1 t * A t * cayleyMagnusTerm A x.2 t

/-- Definitional unfolding of `cayleyMagnusTruncRes`. -/
lemma cayleyMagnusTruncRes_def (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) :
    cayleyMagnusTruncRes A p t =
      (1 / 2 : ℂ) • (cayleyMagnusTerm A p t * A t - A t * cayleyMagnusTerm A p t) +
      (1 / 4 : ℂ) • ∑ x ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun x ↦ p ≤ x.1 + x.2),
        cayleyMagnusTerm A x.1 t * A t * cayleyMagnusTerm A x.2 t := by
  unfold cayleyMagnusTruncRes; rfl

private noncomputable def cayleyMagnusTermDeriv (Ω : ℕ → Matrix n n ℂ) (M : Matrix n n ℂ) :
    ℕ → Matrix n n ℂ
  | 0 => 0
  | 1 => M
  | 2 => -(1 / 2 : ℂ) • (Ω 1 * M - M * Ω 1)
  | j + 3 => -(1 / 2 : ℂ) • (Ω (j + 2) * M - M * Ω (j + 2)) -
      (1 / 4 : ℂ) • ∑ k ∈ Finset.Icc 1 (j + 1), Ω (j + 2 - k) * M * Ω k

private lemma hasDerivAt_cayleyMagnusTerm {A : ℝ → Matrix n n ℂ} {r t : ℝ} (hr : 0 < r)
    (hA : ContinuousOn A (Set.Icc (-r) r)) (ht : t ∈ Set.Ioo (-r) r) (m : ℕ) :
    HasDerivAt (cayleyMagnusTerm A m)
      (cayleyMagnusTermDeriv (fun k ↦ cayleyMagnusTerm A k t) (A t) m) t := by
  rcases m with _ | _ | _ | j
  · rw [show cayleyMagnusTerm A 0 = fun _ ↦ 0 from funext (cayleyMagnusTerm_zero A)]
    exact hasDerivAt_const t 0
  · rw [show cayleyMagnusTerm A 1 = fun s ↦ ∫ ξ in (0 : ℝ)..s, A ξ from
      funext (cayleyMagnusTerm_one A)]
    exact hasDerivAt_primitive_Ioo hA ht
  · have h1 := continuousOn_cayleyMagnusTerm_Icc hr hA 1
    have hc := (continuousOn_matrix_mul h1 hA).sub (continuousOn_matrix_mul hA h1)
    rw [show cayleyMagnusTerm A 2 = fun s ↦ -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..s,
        (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)) from
      funext (cayleyMagnusTerm_two A)]
    exact (hasDerivAt_primitive_Ioo hc ht).fun_const_smul (-(1 / 2 : ℂ))
  · have hj2 := continuousOn_cayleyMagnusTerm_Icc hr hA (j + 2)
    have hc := (continuousOn_matrix_mul hj2 hA).sub (continuousOn_matrix_mul hA hj2)
    have h1 := (hasDerivAt_primitive_Ioo hc ht).fun_const_smul (-(1 / 2 : ℂ))
    have hsum : HasDerivAt (fun s ↦ ∑ k ∈ Finset.Icc 1 (j + 1), ∫ ξ in (0 : ℝ)..s,
        cayleyMagnusTerm A (j + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ)
        (∑ k ∈ Finset.Icc 1 (j + 1),
          cayleyMagnusTerm A (j + 2 - k) t * A t * cayleyMagnusTerm A k t) t :=
      HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_primitive_Ioo
        (continuousOn_matrix_mul (continuousOn_matrix_mul
          (continuousOn_cayleyMagnusTerm_Icc hr hA (j + 2 - k)) hA)
          (continuousOn_cayleyMagnusTerm_Icc hr hA k)) ht
    rw [show cayleyMagnusTerm A (j + 3) = fun s ↦
        -(1 / 2 : ℂ) • (∫ ξ in (0 : ℝ)..s,
          (cayleyMagnusTerm A (j + 2) ξ * A ξ - A ξ * cayleyMagnusTerm A (j + 2) ξ)) -
        (1 / 4 : ℂ) • ∑ k ∈ Finset.Icc 1 (j + 1), ∫ ξ in (0 : ℝ)..s,
          cayleyMagnusTerm A (j + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ from
      funext (cayleyMagnusTerm_succ_succ_succ A j)]
    exact h1.fun_sub (hsum.fun_const_smul (1 / 4 : ℂ))

private lemma triple_sum_reindex (Ω : ℕ → Matrix n n ℂ) (M : Matrix n n ℂ) (p : ℕ) :
    (∑ m ∈ Finset.Icc 3 p, ∑ k ∈ Finset.Icc 1 (m - 2), Ω (m - 1 - k) * M * Ω k) =
      ∑ x ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun x ↦ x.1 + x.2 < p),
        Ω x.1 * M * Ω x.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ (a.1 - 1 - a.2, a.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨m, k⟩ hmk; simp only [Finset.mem_sigma, Finset.mem_Icc] at hmk
    obtain ⟨⟨hm1, hm2⟩, ⟨hk1, hk2⟩⟩ := hmk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  · rintro ⟨m₁, k₁⟩ h1 ⟨m₂, k₂⟩ h2 heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h1 h2
    obtain ⟨⟨hm1l, hm1r⟩, ⟨hk1l, hk1r⟩⟩ := h1; obtain ⟨⟨hm2l, hm2r⟩, ⟨hk2l, hk2r⟩⟩ := h2
    simp only [Prod.mk.injEq] at heq
    have hk : k₁ = k₂ := heq.2
    have hm : m₁ = m₂ := by omega
    subst hm; subst hk; rfl
  · rintro ⟨i, k⟩ hik; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hik
    obtain ⟨⟨⟨hi1, hi2⟩, ⟨hk1, hk2⟩⟩, hlt⟩ := hik
    exact ⟨⟨i + k + 1, k⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; exact
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp only [Prod.mk.injEq, and_true]; omega⟩

private lemma cayleyMagnusTrunc_deriv_sum_split (Ω : ℕ → Matrix n n ℂ) (M : Matrix n n ℂ)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTermDeriv Ω M m =
      M - (1 / 2 : ℂ) • (∑ m ∈ Finset.Icc 1 (p - 1), (Ω m * M - M * Ω m)) -
      (1 / 4 : ℂ) • (∑ m ∈ Finset.Icc 3 p, ∑ k ∈ Finset.Icc 1 (m - 2),
        Ω (m - 1 - k) * M * Ω k) := by
  induction p, hp using Nat.le_induction with
  | base => simp [cayleyMagnusTermDeriv]
  | succ q hq ih =>
    have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    rcases q with _ | _ | q'
    · omega
    · have h31 : Finset.Icc 3 1 = ∅ := by decide
      have h32 : Finset.Icc 3 2 = ∅ := by decide
      have h10 : Finset.Icc 1 0 = ∅ := by decide
      have h11 : Finset.Icc 1 1 = {1} := by decide
      simp only [cayleyMagnusTermDeriv, Nat.add_sub_cancel, h31, h32, h10, h11, Finset.sum_empty,
        Finset.sum_singleton, smul_zero, sub_zero]; module
    · have h3s : Finset.Icc 3 (q' + 3) = insert (q' + 3) (Finset.Icc 3 (q' + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 (q' + 2) = insert (q' + 2) (Finset.Icc 1 (q' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub1 : q' + 3 - 2 = q' + 1 := by omega
      have hsub2 : ∀ k, q' + 3 - 1 - k = q' + 2 - k := fun k ↦ by omega
      simp only [cayleyMagnusTermDeriv, Nat.add_sub_cancel, hIcc2,
        Finset.sum_insert (show q' + 2 ∉ Finset.Icc 1 (q' + 1) by simp),
        h3s, Finset.sum_insert (show q' + 3 ∉ Finset.Icc 3 (q' + 2) by simp), hsub1, hsub2]
      module

/-- Exact derivative identity for `cayleyMagnusTrunc A p` (`1 ≤ p`) on `(-r, r)`. -/
theorem hasDerivAt_cayleyMagnusTrunc {A : ℝ → Matrix n n ℂ} {r t : ℝ} (hr : 0 < r)
    (hA : ContinuousOn A (Set.Icc (-r) r)) (ht : t ∈ Set.Ioo (-r) r) {p : ℕ} (hp : 1 ≤ p) :
    HasDerivAt (cayleyMagnusTrunc A p)
      (A t - (1 / 2 : ℂ) • (cayleyMagnusTrunc A p t * A t - A t * cayleyMagnusTrunc A p t) -
        (1 / 4 : ℂ) • (cayleyMagnusTrunc A p t * A t * cayleyMagnusTrunc A p t) +
        cayleyMagnusTruncRes A p t) t := by
  let Ω : ℕ → Matrix n n ℂ := fun m ↦ cayleyMagnusTerm A m t
  have hsum_deriv : HasDerivAt (cayleyMagnusTrunc A p)
      (∑ m ∈ Finset.Icc 1 p, cayleyMagnusTermDeriv Ω (A t) m) t := by
    rw [show cayleyMagnusTrunc A p = fun s ↦ ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTerm A m s from
      funext (cayleyMagnusTrunc_def A p)]
    exact HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_cayleyMagnusTerm hr hA ht m
  have hcomm_id : ∑ m ∈ Finset.Icc 1 (p - 1), (Ω m * A t - A t * Ω m) =
      (cayleyMagnusTrunc A p t * A t - A t * cayleyMagnusTrunc A p t) -
      (Ω p * A t - A t * Ω p) := by
    have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum : cayleyMagnusTrunc A p t * A t - A t * cayleyMagnusTrunc A p t =
        ∑ m ∈ Finset.Icc 1 p, (Ω m * A t - A t * Ω m) := by
      simp only [cayleyMagnusTrunc_def, Ω, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum, hIcc, Finset.sum_insert (show p ∉ Finset.Icc 1 (p - 1) by simp; omega),
      add_sub_cancel_left]
  have htrip_id : (∑ m ∈ Finset.Icc 3 p, ∑ k ∈ Finset.Icc 1 (m - 2), Ω (m - 1 - k) * A t * Ω k) =
      cayleyMagnusTrunc A p t * A t * cayleyMagnusTrunc A p t -
      ∑ x ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun x ↦ p ≤ x.1 + x.2),
        Ω x.1 * A t * Ω x.2 := by
    rw [triple_sum_reindex Ω (A t) p]
    have hfull : cayleyMagnusTrunc A p t * A t * cayleyMagnusTrunc A p t =
        ∑ x ∈ Finset.Icc 1 p ×ˢ Finset.Icc 1 p, Ω x.1 * A t * Ω x.2 := by
      rw [Finset.sum_product, Finset.sum_comm]
      simp only [cayleyMagnusTrunc_def, Ω, Finset.sum_mul, Finset.mul_sum]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 p ×ˢ Finset.Icc 1 p)
      (fun x : ℕ × ℕ ↦ x.1 + x.2 < p) (fun x ↦ Ω x.1 * A t * Ω x.2)
    simp only [not_lt] at hpart; rw [hfull, ← hpart, add_sub_cancel_right]
  have hval : ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTermDeriv Ω (A t) m =
      A t - (1 / 2 : ℂ) • (cayleyMagnusTrunc A p t * A t - A t * cayleyMagnusTrunc A p t) -
        (1 / 4 : ℂ) • (cayleyMagnusTrunc A p t * A t * cayleyMagnusTrunc A p t) +
        cayleyMagnusTruncRes A p t := by
    rw [cayleyMagnusTrunc_deriv_sum_split Ω (A t) hp, hcomm_id, htrip_id, cayleyMagnusTruncRes_def]
    simp only [Ω]; module
  rwa [hval] at hsum_deriv

private lemma gronwallBound_zero_le {L B δ t : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (ht0 : 0 ≤ t) (htδ : t ≤ δ) :
    gronwallBound 0 L (B * t ^ k) t ≤ (B * Real.exp (L * δ)) * t ^ (k + 1) := by
  by_cases hL0 : L = 0
  · subst hL0; simp [gronwallBound, pow_succ, mul_assoc]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rw [gronwallBound, ite_eq_right_iff.mpr fun h ↦ absurd h hL0, zero_mul, zero_add]
    have hexp : Real.exp (L * t) - 1 ≤ (L * t) * Real.exp (L * t) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L * t)))
        (Real.exp_pos (L * t)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    have hexp_mono : Real.exp (L * t) ≤ Real.exp (L * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htδ hL)
    calc (B * t ^ k) / L * (Real.exp (L * t) - 1)
        ≤ (B * t ^ k) / L * ((L * t) * Real.exp (L * t)) := by gcongr
      _ = B * Real.exp (L * t) * t ^ (k + 1) := by field_simp [hLpos.ne']; ring
      _ ≤ B * Real.exp (L * δ) * t ^ (k + 1) := by gcongr

private lemma gronwall_nonneg_bound {F : ℝ → Matrix n n ℂ} {L B δ t : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (ht0 : 0 ≤ t) (htδ : t ≤ δ) (hF0 : F 0 = 0)
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) t, ∃ F', HasDerivAt F F' s ∧ ‖F'‖ ≤ L * ‖F s‖ + B * t ^ k) :
    ‖F t‖ ≤ (B * Real.exp (L * δ)) * t ^ (k + 1) := by
  classical
  let F' : ℝ → Matrix n n ℂ := fun s ↦ if h : s ∈ Set.Icc (0 : ℝ) t then (hF s h).choose else 0
  have hcont : ContinuousOn F (Set.Icc 0 t) := fun s hs ↦
    (hF s hs).choose_spec.1.continuousAt.continuousWithinAt
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := F') (δ := 0) (K := L) (ε := B * t ^ k) (a := 0) (b := t) hcont
    (fun s hs ↦ by
      have hs' : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1, hs.2.le⟩
      dsimp only [F']; split_ifs
      exact (hF s hs').choose_spec.1.hasDerivWithinAt)
    (by simp [hF0])
    (fun s hs ↦ by
      have hs' : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1, hs.2.le⟩
      dsimp only [F']; split_ifs
      exact (hF s hs').choose_spec.2)
    t ⟨ht0, le_rfl⟩
  rw [sub_zero] at hgron
  exact hgron.trans (gronwallBound_zero_le hL hB ht0 htδ)

private lemma cayleyMagnus_diff_rhs_bound {A Ω Φ R : Matrix n n ℂ} {MA MΩ MΦ : ℝ}
    (hMA : ‖A‖ ≤ MA) (hMΩ : ‖Ω‖ ≤ MΩ) (hMΦ : ‖Φ‖ ≤ MΦ) :
    ‖(A - (1 / 2 : ℂ) • (Ω * A - A * Ω) - (1 / 4 : ℂ) • (Ω * A * Ω)) -
     (A - (1 / 2 : ℂ) • (Φ * A - A * Φ) - (1 / 4 : ℂ) • (Φ * A * Φ) + R)‖ ≤
      ((Fintype.card n : ℝ) * MA +
        (1 / 4 : ℝ) * (Fintype.card n : ℝ) ^ 2 * MA * (MΩ + MΦ)) * ‖Ω - Φ‖ + ‖R‖ := by
  set E := Ω - Φ
  have hMA0 : 0 ≤ MA := (norm_nonneg A).trans hMA
  have hMΩ0 : 0 ≤ MΩ := (norm_nonneg Ω).trans hMΩ
  have hMΦ0 : 0 ≤ MΦ := (norm_nonneg Φ).trans hMΦ
  have hdiff_eq :
      (A - (1 / 2 : ℂ) • (Ω * A - A * Ω) - (1 / 4 : ℂ) • (Ω * A * Ω)) -
      (A - (1 / 2 : ℂ) • (Φ * A - A * Φ) - (1 / 4 : ℂ) • (Φ * A * Φ) + R) =
      -(1 / 2 : ℂ) • (E * A - A * E) - (1 / 4 : ℂ) • (E * A * Ω + Φ * A * E) - R := by
    simp only [E, sub_mul, mul_sub, Matrix.mul_assoc]; module
  rw [hdiff_eq]
  have q1 : ‖E * A‖ ≤ (Fintype.card n : ℝ) * ‖E‖ * MA := (norm_matrix_mul_le _ _).trans (by gcongr)
  have q2 : ‖A * E‖ ≤ (Fintype.card n : ℝ) * MA * ‖E‖ := (norm_matrix_mul_le _ _).trans (by gcongr)
  have q3 : ‖Φ * A‖ ≤ (Fintype.card n : ℝ) * MΦ * MA := (norm_matrix_mul_le _ _).trans (by gcongr)
  have h1 : ‖-(1 / 2 : ℂ) • (E * A - A * E)‖ ≤ (Fintype.card n : ℝ) * MA * ‖E‖ := by
    rw [norm_smul, show ‖(-(1 / 2 : ℂ))‖ = 1 / 2 by norm_num]
    linarith [norm_sub_le (E * A) (A * E)]
  have h2 : ‖(1 / 4 : ℂ) • (E * A * Ω + Φ * A * E)‖ ≤
      (1 / 4 : ℝ) * (Fintype.card n : ℝ) ^ 2 * MA * (MΩ + MΦ) * ‖E‖ := by
    rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have p1 : ‖E * A * Ω‖ ≤ (Fintype.card n : ℝ) ^ 2 * MA * MΩ * ‖E‖ :=
      (norm_matrix_mul_le _ _).trans <|
        (show (Fintype.card n : ℝ) * ‖E * A‖ * ‖Ω‖ ≤
            (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * ‖E‖ * MA) * MΩ by gcongr).trans_eq
          (by ring)
    have p2 : ‖Φ * A * E‖ ≤ (Fintype.card n : ℝ) ^ 2 * MA * MΦ * ‖E‖ :=
      (norm_matrix_mul_le _ _).trans <|
        (show (Fintype.card n : ℝ) * ‖Φ * A‖ * ‖E‖ ≤
            (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * MΦ * MA) * ‖E‖ by gcongr).trans_eq
          (by ring)
    linarith [norm_add_le (E * A * Ω) (Φ * A * E)]
  have htri1 := norm_sub_le (-(1 / 2 : ℂ) • (E * A - A * E) -
    (1 / 4 : ℂ) • (E * A * Ω + Φ * A * E)) R
  have htri2 := norm_sub_le (-(1 / 2 : ℂ) • (E * A - A * E))
    ((1 / 4 : ℂ) • (E * A * Ω + Φ * A * E))
  linarith [show ((Fintype.card n : ℝ) * MA +
      (1 / 4 : ℝ) * (Fintype.card n : ℝ) ^ 2 * MA * (MΩ + MΦ)) * ‖E‖ =
    (Fintype.card n : ℝ) * MA * ‖E‖ +
      (1 / 4 : ℝ) * (Fintype.card n : ℝ) ^ 2 * MA * (MΩ + MΦ) * ‖E‖ by ring]

private lemma gronwall_two_sided_isBigO {E : ℝ → Matrix n n ℂ} {L B δ : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hδ : 0 < δ) (hE0 : E 0 = 0)
    (hE : ∀ s ∈ Set.Icc (-δ) δ, ∃ E', HasDerivAt E E' s ∧ ‖E'‖ ≤ L * ‖E s‖ + B * |s| ^ k) :
    E =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (k + 1)) := by
  refine IsBigO.of_bound (B * Real.exp (L * δ)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simp only [Real.norm_eq_abs, abs_pow]
  by_cases ht0 : 0 ≤ t
  · have htδ : t ≤ δ := by linarith [abs_of_nonneg ht0]
    rw [abs_of_nonneg ht0]
    exact gronwall_nonneg_bound hL hB ht0 htδ hE0 fun s hs ↦ by
      obtain ⟨E', hE'd, hE'bd⟩ := hE s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_le : |s| ^ k ≤ t ^ k := by
        rw [abs_of_nonneg hs.1]; exact pow_le_pow_left₀ hs.1 hs.2 k
      exact ⟨E', hE'd, hE'bd.trans (by gcongr)⟩
  · push Not at ht0
    have hnt0 : 0 ≤ -t := by linarith
    have hntδ : -t ≤ δ := by linarith [abs_of_neg ht0]
    rw [abs_of_neg ht0]
    have h := gronwall_nonneg_bound (F := fun s ↦ E (-s)) hL hB hnt0 hntδ (by simp [hE0])
      fun s hs ↦ by
        obtain ⟨E', hE'd, hE'bd⟩ := hE (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hFd : HasDerivAt (fun u ↦ E (-u)) (-E') s := by
          have hc := HasDerivAt.scomp s hE'd (hasDerivAt_neg s)
          rw [neg_one_smul] at hc; exact hc
        have hs_le : |-s| ^ k ≤ (-t) ^ k := by
          rw [abs_neg, abs_of_nonneg hs.1]; exact pow_le_pow_left₀ hs.1 hs.2 k
        exact ⟨-E', hFd, by rw [norm_neg]; exact hE'bd.trans (by gcongr)⟩
    simpa only [neg_neg] using h

/-- **Cayley–Magnus Gronwall stability lemma**: if `Ω 0 = Φ 0 = 0`, `Ω` solves the Cayley–Magnus
ODE near `0`, and `Φ` satisfies the Cayley–Magnus ODE near `0` up to a residual `R = O(t^k)`,
then `Ω - Φ = O(t^{k+1})`. -/
theorem cayleyMagnus_gronwall_isBigO {A Ω Φ R : ℝ → Matrix n n ℂ} {k : ℕ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t)
    (hΩ0 : Ω 0 = 0) (hΦ0 : Φ 0 = 0)
    (hΩ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Ω
      (A t - (1 / 2 : ℂ) • (Ω t * A t - A t * Ω t) - (1 / 4 : ℂ) • (Ω t * A t * Ω t)) t)
    (hΦ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Φ
      (A t - (1 / 2 : ℂ) • (Φ t * A t - A t * Φ t) - (1 / 4 : ℂ) • (Φ t * A t * Φ t) + R t) t)
    (hR : R =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ k)) :
    (fun t ↦ Ω t - Φ t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ (k + 1)) := by
  obtain ⟨rA, hrA, _, MA, hMA_nonneg, hMA⟩ := exists_Icc_continuousOn hA
  rcases hR.bound with ⟨B₀, hR_bd⟩
  rcases Metric.eventually_nhds_iff.mp (hΩ.and (hΦ.and hR_bd)) with ⟨ε, hε, hcomb⟩
  set δ := min rA (ε / 2)
  have hδ : 0 < δ := lt_min hrA (by linarith)
  have hIcc_ball : ∀ s ∈ Set.Icc (-δ) δ, dist s 0 < ε := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_right rA (ε / 2)], by linarith [hs.2, min_le_right rA (ε / 2)]⟩
  have hIcc_rA : Set.Icc (-δ) δ ⊆ Set.Icc (-rA) rA := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left rA (ε / 2)], by linarith [hs.2, min_le_left rA (ε / 2)]⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-δ) δ)
    (fun s hs ↦ (hcomb (hIcc_ball s hs)).1.continuousAt.continuousWithinAt) with ⟨MΩ₀, hMΩ₀⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-δ) δ)
    (fun s hs ↦ (hcomb (hIcc_ball s hs)).2.1.continuousAt.continuousWithinAt) with ⟨MΦ₀, hMΦ₀⟩
  have hMΩ_nonneg : 0 ≤ max MΩ₀ 0 := le_max_right _ _
  have hMΦ_nonneg : 0 ≤ max MΦ₀ 0 := le_max_right _ _
  refine gronwall_two_sided_isBigO
    (L := (Fintype.card n : ℝ) * MA +
      (1 / 4 : ℝ) * (Fintype.card n : ℝ) ^ 2 * MA * (max MΩ₀ 0 + max MΦ₀ 0))
    (B := max B₀ 0) (δ := δ) (by positivity) (le_max_right _ _) hδ (by simp [hΩ0, hΦ0]) ?_
  intro s hs
  obtain ⟨hΩs, hΦs, hRs⟩ := hcomb (hIcc_ball s hs)
  refine ⟨_, hΩs.fun_sub hΦs, ?_⟩
  have hRs_bd : ‖R s‖ ≤ max B₀ 0 * |s| ^ k := by
    simpa [Real.norm_eq_abs, abs_pow] using
      hRs.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ 0) (norm_nonneg _))
  exact (cayleyMagnus_diff_rhs_bound (hMA s (hIcc_rA hs))
    ((hMΩ₀ s hs).trans (le_max_left MΩ₀ 0)) ((hMΦ₀ s hs).trans (le_max_left MΦ₀ 0))).trans
    (add_le_add_right hRs_bd _)

private lemma cayleyMagnusTruncRes_isBigO {A : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t) (p : ℕ) :
    cayleyMagnusTruncRes A p =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ p) := by
  have hA_O : A =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 0) := by
    simpa [pow_zero] using hA.self_of_nhds.tendsto.isBigO_one ℝ
  have hterm_O := cayleyMagnusTerm_isBigO hA
  have hcomm_O := isBigO_fun_const_smul (1 / 2 : ℂ)
    (isBigO_matrix_comm_pow (hterm_O p) hA_O (c := p))
  have htrip_O := isBigO_fun_const_smul (1 / 4 : ℂ)
    (isBigO_fun_sum ((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun x ↦ p ≤ x.1 + x.2))
      fun x hx ↦ by
        have hpx : p ≤ x.1 + x.2 := (Finset.mem_filter.mp hx).2
        exact isBigO_matrix_mul3_pow (hterm_O x.1) hA_O (hterm_O x.2) (d := p) (by omega))
  exact (hcomm_O.add htrip_O).congr (fun t ↦ (cayleyMagnusTruncRes_def A p t).symm) (fun _ ↦ rfl)

private lemma eventually_hasDerivAt_cayleyMagnusTrunc {A : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (cayleyMagnusTrunc A p)
      (A t - (1 / 2 : ℂ) • (cayleyMagnusTrunc A p t * A t - A t * cayleyMagnusTrunc A p t) -
        (1 / 4 : ℂ) • (cayleyMagnusTrunc A p t * A t * cayleyMagnusTrunc A p t) +
        cayleyMagnusTruncRes A p t) t := by
  obtain ⟨r, hr, hA_cont, _, _, _⟩ := exists_Icc_continuousOn hA
  filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-r) r by constructor <;> linarith)]
    with t ht
  exact hasDerivAt_cayleyMagnusTrunc hr hA_cont ht hp

/-- **Appendix A.1 Truncation Lemma (`eq:Cayley-truncate-expension`, `Ω` form)**:
for every `p ≥ 1`, if `A` is continuous near `0` and `Ω` solves the Cayley–Magnus ODE near `0`
with `Ω 0 = 0`, then `Ω(t) - Ω^{[p]}(t) = O(t^{p+1})`. -/
theorem cayleyMagnusTrunc_isBigO {A Ω : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t)
    (hΩ0 : Ω 0 = 0)
    (hΩ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Ω
      (A t - (1 / 2 : ℂ) • (Ω t * A t - A t * Ω t) - (1 / 4 : ℂ) • (Ω t * A t * Ω t)) t)
    {p : ℕ} (hp : 1 ≤ p) :
    (fun t ↦ Ω t - cayleyMagnusTrunc A p t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ (p + 1)) :=
  cayleyMagnus_gronwall_isBigO hA hΩ0 (cayleyMagnusTrunc_zero_at_zero A p) hΩ
    (eventually_hasDerivAt_cayleyMagnusTrunc hA hp) (cayleyMagnusTruncRes_isBigO hA p)

private lemma cayleyMagnusTrunc_tendsto_zero {A : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t) (p : ℕ) :
    Tendsto (cayleyMagnusTrunc A p) (𝓝 (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, hA_cont, _, _, _⟩ := exists_Icc_continuousOn hA
  have htrunc_cont : ContinuousOn (cayleyMagnusTrunc A p) (Set.Icc (-r) r) := by
    rw [show cayleyMagnusTrunc A p = fun t ↦ ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTerm A m t from
      funext (cayleyMagnusTrunc_def A p)]
    exact continuousOn_finset_sum' _ fun m _ ↦ continuousOn_cayleyMagnusTerm_Icc hr hA_cont m
  have := (htrunc_cont.continuousAt (Icc_mem_nhds (a := -r) (b := r) (by linarith) hr)).tendsto
  rwa [cayleyMagnusTrunc_zero_at_zero] at this

private lemma cayleyPos_ode_sub_isBigO [DecidableEq n] {A Y Φ : ℝ → Matrix n n ℂ} {h : ℝ → ℝ}
    (hY0 : Y 0 = 1) (hY_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t)
    (hΦ0 : Tendsto Φ (𝓝 (0 : ℝ)) (𝓝 0))
    (hdiff : ∀ Ω, Ω 0 = 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Ω
        (A t - (1 / 2 : ℂ) • (Ω t * A t - A t * Ω t) - (1 / 4 : ℂ) • (Ω t * A t * Ω t)) t) →
      (fun t ↦ Ω t - Φ t) =O[𝓝 (0 : ℝ)] h) :
    (fun t ↦ Y t - cayleyPos (Φ t)) =O[𝓝 (0 : ℝ)] h := by
  obtain ⟨hΩ0, hrel, _, hΩ_ode⟩ := cayleyPosInv_ode_bridge hY0 hY_ode
  dsimp only at hΩ0 hrel hΩ_ode
  have hΩ0' : Tendsto (fun t ↦ cayleyPosInv (Y t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have := hΩ_ode.self_of_nhds.continuousAt.tendsto; rwa [hΩ0] at this
  refine (cayleyPos_sub_isBigO hΩ0' hΦ0 (hdiff _ hΩ0 hΩ_ode)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hrel] with t ht; rw [← ht]

/-- **Appendix A.1 Truncation Lemma (`eq:Cayley-truncate-expension`, `Y` form)**:
for every `p ≥ 1`, if `A` is continuous near `0` and `Y` solves `Y' = A Y` near `0` with
`Y 0 = 1`, then `Y(t) - cayleyPos (Ω^{[p]}(t)) = O(t^{p+1})`. -/
theorem cayleyPos_cayleyMagnusTrunc_isBigO [DecidableEq n] {A Y : ℝ → Matrix n n ℂ}
    (hA : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t)
    (hY0 : Y 0 = 1) (hY_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t)
    {p : ℕ} (hp : 1 ≤ p) :
    (fun t ↦ Y t - cayleyPos (cayleyMagnusTrunc A p t)) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ (p + 1)) :=
  cayleyPos_ode_sub_isBigO hY0 hY_ode (cayleyMagnusTrunc_tendsto_zero hA p)
    fun _ hΩ0 hΩ_ode ↦ cayleyMagnusTrunc_isBigO hA hΩ0 hΩ_ode hp

private lemma contDiffAt_one_eventually_continuousAt {A : ℝ → Matrix n n ℂ}
    (hA : ContDiffAt ℝ 1 A 0) : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t := by
  obtain ⟨u, hu_mem, hu_cd⟩ := (hA.contDiffOn (m := 1) (by simp)) (by simp)
  rcases mem_nhds_iff.mp hu_mem with ⟨v, hvu, hv_open, h0v⟩
  filter_upwards [hv_open.mem_nhds h0v] with t ht
  exact hu_cd.continuousOn.continuousAt (Filter.mem_of_superset (hv_open.mem_nhds ht) hvu)

private lemma cayleyMagnusTruncRes_three_isBigO {A : ℝ → Matrix n n ℂ} (hA : ContDiffAt ℝ 1 A 0) :
    cayleyMagnusTruncRes A 3 =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 4) := by
  have hA_ev := contDiffAt_one_eventually_continuousAt hA
  obtain ⟨r, hr, hA_cont, _, _, _⟩ := exists_Icc_continuousOn hA_ev
  have hA_O : A =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 0) := by
    simpa [pow_zero] using hA.continuousAt.tendsto.isBigO_one ℝ
  have hA0_O : (fun _ : ℝ ↦ A 0) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 0) := by
    simpa [pow_zero] using tendsto_const_nhds.isBigO_one ℝ
  have hD_O : (fun t ↦ A t - A 0) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 1) := by
    simpa [sub_zero, pow_one] using (hA.differentiableAt (by norm_num)).hasFDerivAt.isBigO_sub
  have hΩ1_O := cayleyMagnusTerm_isBigO hA_ev 1; have hΩ3_O := cayleyMagnusTerm_isBigO hA_ev 3
  have htA0_O : (fun t : ℝ ↦ (t : ℂ) • A 0) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 1) := by
    simpa [pow_one] using isBigO_smul_pow (A 0) (show 1 ≤ 1 by omega)
  have hE1_O : (fun t ↦ cayleyMagnusTerm A 1 t - (t : ℂ) • A 0) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 2) := by
    refine (isBigO_integral_pow hD_O (m := 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [Icc_mem_nhds (a := -r) (b := r) (by linarith) hr] with t ht
    rw [cayleyMagnusTerm_one, intervalIntegral.integral_sub
      (intervalIntegrable_of_continuousOn_Icc hA_cont ht)
      (continuous_const.intervalIntegrable 0 t), intervalIntegral.integral_const, sub_zero]; rfl
  have hΩ2_O : cayleyMagnusTerm A 2 =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 3) := by
    have hcomm_O : (fun ξ ↦ cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ)
        =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
      ((isBigO_matrix_comm_pow htA0_O hD_O (c := 2)).add
        (isBigO_matrix_comm_pow hE1_O hA_O (c := 2))).congr (fun ξ ↦ by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module) (fun _ ↦ rfl)
    exact (isBigO_fun_const_smul (-(1 / 2 : ℂ)) (isBigO_integral_pow hcomm_O (m := 3))).congr
      (fun t ↦ (cayleyMagnusTerm_two A t).symm) (fun _ ↦ rfl)
  have hE3_O : (fun t ↦ cayleyMagnusTerm A 3 t + ((t ^ 3 / 12 : ℝ) : ℂ) • (A 0 * A 0 * A 0))
      =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 4) := by
    have htrip_O : (fun ξ ↦ cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ -
          ((ξ ^ 2 : ℝ) : ℂ) • (A 0 * A 0 * A 0)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 3) :=
      (((isBigO_matrix_mul3_pow hE1_O hA_O hΩ1_O (d := 3)).add
        (isBigO_matrix_mul3_pow htA0_O hD_O hΩ1_O (d := 3))).add
        (isBigO_matrix_mul3_pow htA0_O hA0_O hE1_O (d := 3))).congr (fun ξ ↦ by
          have hsq : ((ξ ^ 2 : ℝ) : ℂ) • (A 0 * A 0 * A 0) =
              ((ξ : ℂ) • A 0) * A 0 * ((ξ : ℂ) • A 0) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sq]; push_cast; rfl
          rw [hsq]; simp only [sub_mul, mul_sub]; module) (fun _ ↦ rfl)
    have hcomb := (isBigO_fun_const_smul (-(1 / 2 : ℂ))
        (isBigO_integral_pow (isBigO_matrix_comm_pow hΩ2_O hA_O (c := 3)) (m := 4))).sub
      (isBigO_fun_const_smul (1 / 4 : ℂ) (isBigO_integral_pow htrip_O (m := 4)))
    refine hcomb.congr' ?_ EventuallyEq.rfl
    have h1_cont := continuousOn_cayleyMagnusTerm_Icc hr hA_cont 1
    filter_upwards [Icc_mem_nhds (a := -r) (b := r) (by linarith) hr] with t ht
    have hpow2 : ((t ^ 3 / 12 : ℝ) : ℂ) • (A 0 * A 0 * A 0) =
        (1 / 4 : ℂ) • (∫ ξ in (0 : ℝ)..t, ((ξ ^ 2 : ℝ) : ℂ) • (A 0 * A 0 * A 0)) := by
      have h1 : (fun ξ : ℝ ↦ ((ξ ^ 2 : ℝ) : ℂ) • (A 0 * A 0 * A 0)) =
          fun ξ : ℝ ↦ (ξ ^ 2 : ℝ) • (A 0 * A 0 * A 0) := rfl
      rw [h1, intervalIntegral.integral_smul_const, integral_pow]
      simp only [zero_pow (show (2 : ℕ) + 1 ≠ 0 by omega), sub_zero, ← Complex.coe_smul,
        smul_smul]; congr 1; push_cast; ring
    have htrip_int := intervalIntegrable_of_continuousOn_Icc
      (continuousOn_matrix_mul (continuousOn_matrix_mul h1_cont hA_cont) h1_cont) ht
    have hpow_int : IntervalIntegrable (fun ξ : ℝ ↦ ((ξ ^ 2 : ℝ) : ℂ) • (A 0 * A 0 * A 0))
        MeasureTheory.volume 0 t :=
      ((Complex.continuous_ofReal.comp (continuous_pow 2)).smul continuous_const).intervalIntegrable
        0 t
    rw [cayleyMagnusTerm_three_eq, hpow2, intervalIntegral.integral_sub htrip_int hpow_int,
      smul_sub]; abel
  have hcomm3_O : (fun t ↦ (1 / 2 : ℂ) •
      (cayleyMagnusTerm A 3 t * A t - A t * cayleyMagnusTerm A 3 t)) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 4) := by
    have hcube : (fun t : ℝ ↦ ((t ^ 3 / 12 : ℝ) : ℂ) • (A 0 * A 0 * A 0)) =O[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 3) :=
      (isBigO_fun_const_smul (1 / 12 : ℂ)
        (isBigO_smul_pow (A 0 * A 0 * A 0) (j := 3) le_rfl)).congr
        (fun t ↦ by rw [smul_smul]; congr 1; push_cast; ring) (fun _ ↦ rfl)
    refine (isBigO_fun_const_smul (1 / 2 : ℂ)
      ((isBigO_matrix_comm_pow hE3_O hA_O (c := 4)).sub
        (isBigO_matrix_comm_pow hcube hD_O (c := 4)))).congr (fun t ↦ ?_) (fun _ ↦ rfl)
    congr 1; simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_assoc]; module
  have htrip3_O := isBigO_fun_const_smul (1 / 4 : ℂ)
    (isBigO_fun_sum ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter (fun x ↦ 3 ≤ x.1 + x.2))
      (f := fun x t ↦ cayleyMagnusTerm A x.1 t * A t * cayleyMagnusTerm A x.2 t) fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
        have hpow_O : ∀ m, 1 ≤ m → m ≤ 3 →
            cayleyMagnusTerm A m =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (if m = 1 then 1 else 3)) := by
          intro m hm1 hm3; interval_cases m <;> [exact hΩ1_O; exact hΩ2_O; exact hΩ3_O]
        exact isBigO_matrix_mul3_pow (hpow_O x.1 hx.1.1.1 hx.1.1.2) hA_O
          (hpow_O x.2 hx.1.2.1 hx.1.2.2) (d := 4) (by split_ifs <;> omega))
  exact (hcomm3_O.add htrip3_O).congr (fun t ↦ (cayleyMagnusTruncRes_def A 3 t).symm) (fun _ ↦ rfl)

/-- **Fourth-order superconvergence of the `p = 3` Cayley–Magnus truncation (`Ω` form)**:
when `A` is `C¹` at `0`, `Ω(t) - Ω^{[3]}(t) = O(t^5)`. -/
theorem cayleyMagnusTrunc_three_isBigO {A Ω : ℝ → Matrix n n ℂ}
    (hA : ContDiffAt ℝ 1 A 0)
    (hΩ0 : Ω 0 = 0)
    (hΩ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Ω
      (A t - (1 / 2 : ℂ) • (Ω t * A t - A t * Ω t) - (1 / 4 : ℂ) • (Ω t * A t * Ω t)) t) :
    (fun t ↦ Ω t - cayleyMagnusTrunc A 3 t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 5) :=
  cayleyMagnus_gronwall_isBigO (contDiffAt_one_eventually_continuousAt hA) hΩ0
    (cayleyMagnusTrunc_zero_at_zero A 3) hΩ
    (eventually_hasDerivAt_cayleyMagnusTrunc (contDiffAt_one_eventually_continuousAt hA) (by omega))
    (cayleyMagnusTruncRes_three_isBigO hA)

/-- **Fourth-order superconvergence of the `p = 3` Cayley–Magnus truncation (`Y` form)**:
when `A` is `C¹` at `0` and `Y` solves `Y' = A Y` with `Y 0 = 1`,
`Y(t) - cayleyPos (Ω^{[3]}(t)) = O(t^5)`. -/
theorem cayleyPos_cayleyMagnusTrunc_three_isBigO [DecidableEq n] {A Y : ℝ → Matrix n n ℂ}
    (hA : ContDiffAt ℝ 1 A 0)
    (hY0 : Y 0 = 1) (hY_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t) :
    (fun t ↦ Y t - cayleyPos (cayleyMagnusTrunc A 3 t)) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 5) :=
  cayleyPos_ode_sub_isBigO hY0 hY_ode
    (cayleyMagnusTrunc_tendsto_zero (contDiffAt_one_eventually_continuousAt hA) 3)
    fun _ hΩ0 hΩ_ode ↦ cayleyMagnusTrunc_three_isBigO hA hΩ0 hΩ_ode

end Part2TruncationLemma

section Part3FullLemma2

private lemma glMoment1_add {n : Type*} (F G : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment1 (fun s ↦ F s + G s) t δt = glMoment1 F t δt + glMoment1 G t δt := by
  simp only [glMoment1_def, smul_add]; abel

private lemma glMoment2_add {n : Type*} (F G : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment2 (fun s ↦ F s + G s) t δt = glMoment2 F t δt + glMoment2 G t δt := by
  simp only [glMoment2_def, sub_eq_add_neg, neg_add, smul_add]; abel

private lemma glMoment1_cube_term {n : Type*} (B₃ : Matrix n n ℂ) (δt : ℝ) :
    glMoment1 (fun s ↦ (s ^ 3 : ℂ) • B₃) 0 δt = ((δt ^ 4 / 4 : ℝ) : ℂ) • B₃ := by
  simp only [glMoment1_def, zero_add, ← ofReal_pow, ← add_smul, smul_smul]; congr 1
  have hcube : (glNode1 * δt) ^ 3 + (glNode2 * δt) ^ 3 = (1 / 2 : ℝ) * δt ^ 3 := by
    linear_combination (δt ^ 3) * glNode1_cube_add_glNode2_cube
  rw [← ofReal_add, hcube]; push_cast; ring

variable {n : Type*} [Fintype n]

private lemma iteratedDerivWithin_Ioo_eq {f : ℝ → Matrix n n ℂ} {r : ℝ} :
    ∀ k : ℕ, ∀ x ∈ Set.Ioo (-2 * r) (2 * r),
      iteratedDerivWithin k f (Set.Ioo (-2 * r) (2 * r)) x = iteratedDeriv k f x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hev : iteratedDerivWithin k f (Set.Ioo (-2 * r) (2 * r)) =ᶠ[𝓝 x] iteratedDeriv k f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact ih y hy
    rw [derivWithin_of_isOpen isOpen_Ioo hx, hev.deriv_eq]

private lemma differentiableAt_iteratedDeriv_Ioo {f : ℝ → Matrix n n ℂ} {r x : ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Ioo (-2 * r) (2 * r))) {k : ℕ} (hk : k ≤ 3)
    (hx : x ∈ Set.Ioo (-2 * r) (2 * r)) : DifferentiableAt ℝ (iteratedDeriv k f) x := by
  have hdiff_on := hf.differentiableOn_iteratedDerivWithin
    (show (k : WithTop ℕ∞) < 4 by norm_cast; omega) isOpen_Ioo.uniqueDiffOn
  refine ((hdiff_on x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (iteratedDerivWithin_Ioo_eq k y hy).symm

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → Matrix n n ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ 4 f (Set.Ioo (-2 * r) (2 * r))) :
    ∀ k ≤ 3, ∀ x ∈ Set.Icc 0 r, iteratedDerivWithin k f (Set.Icc 0 r) x = iteratedDeriv k f x := by
  intro k hk
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hcongr := derivWithin_congr (fun y hy ↦ ih (by omega) y hy) (ih (by omega) x hx)
    have hdiff := differentiableAt_iteratedDeriv_Ioo (k := k) (x := x) hf (by omega)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hcongr.trans (hdiff.derivWithin ((uniqueDiffOn_Icc hr) x hx))

private lemma iteratedDeriv_comp_neg {f : ℝ → Matrix n n ℂ} {r : ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Ioo (-2 * r) (2 * r))) :
    ∀ k ≤ 3, ∀ x ∈ Set.Ioo (-2 * r) (2 * r),
      iteratedDeriv k (fun s ↦ f (-s)) x = ((-1 : ℝ) ^ k) • iteratedDeriv k f (-x) := by
  intro k hk
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hdiff := differentiableAt_iteratedDeriv_Ioo (k := k) (x := -x) hf (by omega)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : HasDerivAt (fun s ↦ iteratedDeriv k f (-s)) (-deriv (iteratedDeriv k f) (-x)) x := by
      have hc := HasDerivAt.scomp x hdiff.hasDerivAt (hasDerivAt_neg x)
      rw [neg_one_smul] at hc; exact hc
    have h2 := h1.fun_const_smul ((-1 : ℝ) ^ k)
    have hval : ((-1 : ℝ) ^ k) • (-deriv (iteratedDeriv k f) (-x)) =
        ((-1 : ℝ) ^ (k + 1)) • deriv (iteratedDeriv k f) (-x) := by
      rw [smul_neg, ← neg_smul, pow_succ]; ring_nf
    rw [hval] at h2
    have hev : (fun s ↦ iteratedDeriv k (fun u ↦ f (-u)) s) =ᶠ[𝓝 x]
        fun s ↦ ((-1 : ℝ) ^ k) • iteratedDeriv k f (-s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs; exact ih (by omega) s hs
    exact (h2.congr_of_eventuallyEq hev).deriv

private lemma exists_cubic_taylor_expansion {A : ℝ → Matrix n n ℂ} (hA : ContDiffAt ℝ 4 A 0) :
    ∃ r > 0, ∃ (A₀ B₁ B₂ B₃ : Matrix n n ℂ) (ρ : ℝ → Matrix n n ℂ),
      ContinuousOn A (Set.Icc (-r) r) ∧
      ContinuousOn ρ (Set.Icc (-r) r) ∧
      (∀ s, A s = A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂ + (s ^ 3 : ℂ) • B₃ + ρ s) ∧
      ρ =O[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
  obtain ⟨u, hu_mem, hu_cd⟩ := (hA.contDiffOn (m := 4) (by simp)) (by simp)
  rcases Metric.mem_nhds_iff.mp hu_mem with ⟨ε, hε, hball⟩
  set r := ε / 4; have hr : 0 < r := by positivity
  have hcd_oo : ContDiffOn ℝ 4 A (Set.Ioo (-2 * r) (2 * r)) := hu_cd.mono fun x hx ↦ by
    have hx1 : -2 * (ε / 4) < x := hx.1; have hx2 : x < 2 * (ε / 4) := hx.2
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
  have hIcc_sub : Set.Icc 0 r ⊆ Set.Ioo (-2 * r) (2 * r) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let g : ℝ → Matrix n n ℂ := fun s ↦ A (-s)
  have hcd_neg_oo : ContDiffOn ℝ 4 g (Set.Ioo (-2 * r) (2 * r)) :=
    hcd_oo.comp contDiff_neg.contDiffOn fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound
    (show ContDiffOn ℝ (3 + 1 : ℕ) A (Set.Icc 0 r) by simpa using hcd_oo.mono hIcc_sub)
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound
    (show ContDiffOn ℝ (3 + 1 : ℕ) g (Set.Icc 0 r) by simpa using hcd_neg_oo.mono hIcc_sub)
  set A₀ := A 0; set B₁ := iteratedDeriv 1 A 0
  set B₂ := ((1 / 2 : ℝ) : ℂ) • iteratedDeriv 2 A 0
  set B₃ := ((1 / 6 : ℝ) : ℂ) • iteratedDeriv 3 A 0
  let ρ : ℝ → Matrix n n ℂ := fun s ↦
    A s - (A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂ + (s ^ 3 : ℂ) • B₃)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr.le⟩
  have h0_oo : (0 : ℝ) ∈ Set.Ioo (-2 * r) (2 * r) := ⟨by linarith, by linarith⟩
  have ht0 : ∀ (f : ℝ → Matrix n n ℂ) (x : ℝ), taylorWithinEval f 0 (Set.Icc 0 r) 0 x = f 0 :=
    fun f x ↦ by simp [taylorWithinEval, taylorWithin, taylorCoeffWithin]
  have htaylor_pos : ∀ s ∈ Set.Icc 0 r, taylorWithinEval A 3 (Set.Icc 0 r) 0 s =
      A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂ + (s ^ 3 : ℂ) • B₃ := fun s _ ↦ by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ, ht0]
    simp only [Nat.factorial, sub_zero,
      iteratedDerivWithin_Icc_eq_iteratedDeriv hr hcd_oo 1 (by omega) 0 h0,
      iteratedDerivWithin_Icc_eq_iteratedDeriv hr hcd_oo 2 (by omega) 0 h0,
      iteratedDerivWithin_Icc_eq_iteratedDeriv hr hcd_oo 3 (by omega) 0 h0,
      A₀, B₁, B₂, B₃, ← Complex.coe_smul, smul_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_ <;>
      (congr 1; push_cast; ring)
  have htaylor_neg : ∀ y ∈ Set.Icc 0 r, taylorWithinEval g 3 (Set.Icc 0 r) 0 y =
      A₀ + ((-y : ℝ) : ℂ) • B₁ + (((-y : ℝ) : ℂ) ^ 2) • B₂ + (((-y : ℝ) : ℂ) ^ 3) • B₃ :=
    fun y _ ↦ by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ, ht0]
      simp only [Nat.factorial, sub_zero,
        iteratedDerivWithin_Icc_eq_iteratedDeriv hr hcd_neg_oo 1 (by omega) 0 h0,
        iteratedDerivWithin_Icc_eq_iteratedDeriv hr hcd_neg_oo 2 (by omega) 0 h0,
        iteratedDerivWithin_Icc_eq_iteratedDeriv hr hcd_neg_oo 3 (by omega) 0 h0,
        iteratedDeriv_comp_neg hcd_oo 1 (by omega) 0 h0_oo,
        iteratedDeriv_comp_neg hcd_oo 2 (by omega) 0 h0_oo,
        iteratedDeriv_comp_neg hcd_oo 3 (by omega) 0 h0_oo,
        g, neg_zero, A₀, B₁, B₂, B₃, ← Complex.coe_smul, smul_smul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_ <;>
        (congr 1; push_cast; ring)
  have hA_Icc : ContinuousOn A (Set.Icc (-r) r) :=
    hcd_oo.continuousOn.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hρ_Icc : ContinuousOn ρ (Set.Icc (-r) r) := hA_Icc.sub
    ((((continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).add
      ((Complex.continuous_ofReal.pow 2).smul continuous_const)).add
      ((Complex.continuous_ofReal.pow 3).smul continuous_const)).continuousOn)
  refine ⟨r, hr, A₀, B₁, B₂, B₃, ρ, hA_Icc, hρ_Icc, fun s ↦ by simp [ρ],
    IsBigO.of_bound (max (max C₁ C₂) 0) ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_ball
  have hs : s ∈ Set.Icc (-r) r := abs_le.mp hs_ball.le
  simp only [Real.norm_eq_abs, abs_pow]
  by_cases hs0 : 0 ≤ s
  · have hbd := hC₁ s ⟨hs0, hs.2⟩
    rw [htaylor_pos s ⟨hs0, hs.2⟩, sub_zero] at hbd; rw [abs_of_nonneg hs0]
    exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ _))
      (by positivity))
  · push Not at hs0; have hns : 0 ≤ -s := by linarith
    have hbd := hC₂ (-s) ⟨hns, by linarith [hs.1]⟩
    rw [htaylor_neg (-s) ⟨hns, by linarith [hs.1]⟩, sub_zero] at hbd
    simp only [g, neg_neg] at hbd; rw [abs_of_neg hs0]
    exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ _))
      (by positivity))

private lemma isBigO_comp_mul_node {F : ℝ → Matrix n n ℂ} {k : ℕ}
    (hF : F =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k)) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (fun δt ↦ F (c * δt)) =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ k) := by
  rcases hF.bound with ⟨C₀, hbd⟩
  rcases Metric.eventually_nhds_iff.mp hbd with ⟨ε, hε, hball⟩
  refine IsBigO.of_bound (max C₀ 0) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with δt hδt
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδt
  have hle : |c * δt| ≤ |δt| := by
    rw [abs_mul, abs_of_nonneg hc.1]; exact mul_le_of_le_one_left (abs_nonneg δt) hc.2
  have h1 := (hball (by rw [Real.dist_eq, sub_zero]; exact hle.trans_lt hδt)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
  simp only [Real.norm_eq_abs, abs_pow] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hle k) (le_max_right _ _))

private lemma isBigO_glMoment_scale {G : ℝ → Matrix n n ℂ} {c : ℝ} {k m : ℕ}
    (hG : G =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ k)) (hm : m ≤ k + 1 := by omega) :
    (fun δt ↦ ((δt * c : ℝ) : ℂ) • G δt) =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ m) := by
  have hsc : (fun δt : ℝ ↦ ((δt * c : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt) :=
    IsBigO.of_bound |c| (Filter.Eventually.of_forall fun δt ↦ by
      simp [Complex.norm_real, mul_comm])
  exact ((hsc.smul hG).congr (fun _ ↦ rfl)
    (fun δt ↦ by rw [smul_eq_mul, pow_succ, mul_comm])).trans (isBigO_pow_of_le hm)

private lemma isBigO_glMoment1_pow {F : ℝ → Matrix n n ℂ} {k m : ℕ}
    (hF : F =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k)) (hm : m ≤ k + 1 := by omega) :
    (fun δt ↦ glMoment1 F 0 δt) =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ m) :=
  (isBigO_glMoment_scale (c := 1 / 2) ((isBigO_comp_mul_node hF glNode1_mem_Icc).add
    (isBigO_comp_mul_node hF glNode2_mem_Icc)) hm).congr
    (fun δt ↦ by simp [glMoment1_def, div_eq_mul_inv]) (fun _ ↦ rfl)

private lemma isBigO_glMoment2_pow {F : ℝ → Matrix n n ℂ} {k m : ℕ}
    (hF : F =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k)) (hm : m ≤ k + 1 := by omega) :
    (fun δt ↦ glMoment2 F 0 δt) =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ m) :=
  (isBigO_glMoment_scale (c := Real.sqrt 3 / 2) ((isBigO_comp_mul_node hF glNode2_mem_Icc).sub
    (isBigO_comp_mul_node hF glNode1_mem_Icc)) hm).congr
    (fun δt ↦ by simp [glMoment2_def, mul_div_assoc]) (fun _ ↦ rfl)

omit [Fintype n] in
private lemma continuous_quad_poly (A₀ B₁ B₂ : Matrix n n ℂ) :
    Continuous (fun s : ℝ ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) :=
  (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).add
    ((Complex.continuous_ofReal.pow 2).smul continuous_const)

private lemma quad_glMoment1_eq (A₀ B₁ B₂ : Matrix n n ℂ) (δt : ℝ) :
    cayleyMagnusTerm (fun s : ℝ ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 1 δt =
      glMoment1 (fun s : ℝ ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) 0 δt := by
  have hQ' : (fun s : ℝ ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂) =
      fun s ↦ A₀ + ((s - 0 : ℝ) : ℂ) • B₁ + ((s - 0 : ℝ) ^ 2 : ℂ) • B₂ := by ext s; simp
  rw [cayleyMagnusTerm_quad_one, hQ', glMoment1_quad_poly]

/-- **Fourth-order Gauss–Legendre quadrature accuracy for `glMoment1`** (`\label{lemma:2}`,
eq. (20)): for any `C⁴` matrix generator `A` at `0`,
`cayleyMagnusTerm A 1 δt - glMoment1 A 0 δt = O(δt^5)`. -/
theorem glMoment1_sub_cayleyMagnusTerm_one_isBigO {A : ℝ → Matrix n n ℂ}
    (hA : ContDiffAt ℝ 4 A 0) :
    (fun δt ↦ cayleyMagnusTerm A 1 δt - glMoment1 A 0 δt) =O[𝓝 (0 : ℝ)] (fun δt ↦ δt ^ 5) := by
  obtain ⟨r, hr, A₀, B₁, B₂, B₃, ρ, _, hρ_cont, hA_eq, hρ_O⟩ := exists_cubic_taylor_expansion hA
  let Q : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
  let P₃ : ℝ → Matrix n n ℂ := fun s ↦ (s ^ 3 : ℂ) • B₃
  have hQ_cont : Continuous Q := continuous_quad_poly A₀ B₁ B₂
  have hP₃_cont : Continuous P₃ := (Complex.continuous_ofReal.pow 3).smul continuous_const
  have hP₃_int : ∀ δt, ∫ ξ in (0 : ℝ)..δt, P₃ ξ = ((δt ^ 4 / 4 : ℝ) : ℂ) • B₃ := fun δt ↦ by
    have h1 : P₃ = fun ξ : ℝ ↦ (ξ ^ 3 : ℝ) • B₃ := by ext ξ; simp [P₃, Complex.real_smul]
    rw [h1, intervalIntegral.integral_smul_const, integral_pow]
    simp only [zero_pow (show (3 : ℕ) + 1 ≠ 0 by omega), sub_zero, ← Complex.coe_smul]
    congr 1; push_cast; ring
  refine ((isBigO_integral_pow hρ_O (m := 5)).sub (isBigO_glMoment1_pow hρ_O (m := 5))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [Icc_mem_nhds (a := -r) (b := r) (by linarith) hr] with δt hδt
  have hA_fun : A = fun s ↦ (Q s + P₃ s) + ρ s := funext hA_eq
  have h1 : cayleyMagnusTerm A 1 δt =
      cayleyMagnusTerm Q 1 δt + ((δt ^ 4 / 4 : ℝ) : ℂ) • B₃ + ∫ ξ in (0 : ℝ)..δt, ρ ξ := by
    rw [cayleyMagnusTerm_one, hA_fun]
    have hadd1 := intervalIntegral.integral_add
      ((hQ_cont.add hP₃_cont).intervalIntegrable (μ := MeasureTheory.volume) 0 δt)
      (intervalIntegrable_of_continuousOn_Icc hρ_cont hδt)
    have hadd2 := intervalIntegral.integral_add
      (hQ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 δt)
      (hP₃_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 δt)
    change ∫ ξ in (0 : ℝ)..δt, ((Q + P₃) ξ + ρ ξ) = _
    rw [hadd1, show (∫ ξ in (0 : ℝ)..δt, (Q + P₃) ξ) = ∫ ξ in (0 : ℝ)..δt, (Q ξ + P₃ ξ) from rfl,
      hadd2, hP₃_int, ← cayleyMagnusTerm_one]
  have h2 : glMoment1 A 0 δt =
      glMoment1 Q 0 δt + ((δt ^ 4 / 4 : ℝ) : ℂ) • B₃ + glMoment1 ρ 0 δt := by
    rw [hA_fun, glMoment1_add, glMoment1_add, glMoment1_cube_term]
  rw [h1, h2, quad_glMoment1_eq]; abel

private lemma cayleyMagnusLemma2Rem_isBigO (A₀ B₁ B₂ : Matrix n n ℂ) :
    cayleyMagnusLemma2Rem A₀ B₁ B₂ =O[𝓝 (0 : ℝ)] (fun δt ↦ δt ^ 5) :=
  (((isBigO_smul_pow _ (by omega)).add (isBigO_smul_pow _ (by omega))).add
    (isBigO_smul_pow _ (by omega))).add (isBigO_smul_pow _ (by omega))

/-- **Generator matching for Lemma 2 (`\label{lemma:2}`, eqs. (19)–(20))**: for any `C⁴` matrix
generator `A` at `0`, the 3-term Cayley–Magnus truncation and the Gauss–Legendre 4th-order
generator agree up to `O(δt^5)`. -/
theorem cayleyMagnusTrunc_three_sub_glMoments_isBigO [DecidableEq n] {A : ℝ → Matrix n n ℂ}
    (hA : ContDiffAt ℝ 4 A 0) :
    (fun δt ↦ cayleyMagnusTrunc A 3 δt -
        cayleyMagnus4GenPos (glMoment1 A 0 δt) (glMoment2 A 0 δt)) =O[𝓝 (0 : ℝ)]
      (fun δt ↦ δt ^ 5) := by
  obtain ⟨r, hr, A₀, B₁, B₂, B₃, ρ, hA_cont, _, hA_eq, hρ_O⟩ := exists_cubic_taylor_expansion hA
  let Q : ℝ → Matrix n n ℂ := fun s ↦ A₀ + (s : ℂ) • B₁ + (s ^ 2 : ℂ) • B₂
  let Δ : ℝ → Matrix n n ℂ := fun s ↦ (s ^ 3 : ℂ) • B₃ + ρ s
  have hQ_cont : Continuous Q := continuous_quad_poly A₀ B₁ B₂
  have hA_split : ∀ s, A s = Q s + Δ s := fun s ↦ by rw [hA_eq s]; simp only [Q, Δ, add_assoc]
  have hA_ev := contDiffAt_one_eventually_continuousAt (hA.of_le (by norm_num))
  have hQ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt Q t :=
    Filter.Eventually.of_forall fun _ ↦ hQ_cont.continuousAt
  have hA_O : A =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 0) := by
    simpa [pow_zero] using hA.continuousAt.tendsto.isBigO_one ℝ
  have hQ_O : Q =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 0) := by
    simpa [pow_zero] using hQ_cont.continuousAt.tendsto.isBigO_one ℝ
  have hΔ_O : Δ =O[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s ^ 3) :=
    ((isBigO_smul_pow B₃ (show 3 ≤ 3 by omega)).add
      (hρ_O.trans (isBigO_pow_of_le (by omega)))).congr (fun _ ↦ by simp [Δ]) (fun _ ↦ rfl)
  have hΩ1A_O := cayleyMagnusTerm_isBigO hA_ev 1; have hΩ1Q_O := cayleyMagnusTerm_isBigO hQ_ev 1
  have hΩ2Q_O := cayleyMagnusTerm_isBigO hQ_ev 2
  have hΩ1A_c := continuousOn_cayleyMagnusTerm_Icc hr hA_cont 1
  have hΩ1Q_c := continuousOn_cayleyMagnusTerm_Icc hr hQ_cont.continuousOn 1
  have hΩ2A_c := continuousOn_cayleyMagnusTerm_Icc hr hA_cont 2
  have hΩ2Q_c := continuousOn_cayleyMagnusTerm_Icc hr hQ_cont.continuousOn 2
  have hint_comm : ∀ {f g : ℝ → Matrix n n ℂ} {s : ℝ}, ContinuousOn f (Set.Icc (-r) r) →
      ContinuousOn g (Set.Icc (-r) r) → s ∈ Set.Icc (-r) r →
      IntervalIntegrable (fun ξ ↦ f ξ * g ξ - g ξ * f ξ) MeasureTheory.volume 0 s :=
    fun hf hg hs ↦ intervalIntegrable_of_continuousOn_Icc
      ((continuousOn_matrix_mul hf hg).sub (continuousOn_matrix_mul hg hf)) hs
  have hΩ1_diff_O : (fun s ↦ cayleyMagnusTerm A 1 s - cayleyMagnusTerm Q 1 s) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 4) := by
    refine (isBigO_integral_pow hΔ_O (m := 4)).congr' ?_ EventuallyEq.rfl
    filter_upwards [Icc_mem_nhds (a := -r) (b := r) (by linarith) hr] with s hs
    rw [cayleyMagnusTerm_one, cayleyMagnusTerm_one,
      ← intervalIntegral.integral_sub (intervalIntegrable_of_continuousOn_Icc hA_cont hs)
        (hQ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 s)]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [hA_split ξ]; abel
  have hΩ2_diff_O : (fun s ↦ cayleyMagnusTerm A 2 s - cayleyMagnusTerm Q 2 s) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 5) := by
    have hint_O : (fun ξ ↦ (cayleyMagnusTerm A 1 ξ * A ξ - A ξ * cayleyMagnusTerm A 1 ξ) -
          (cayleyMagnusTerm Q 1 ξ * Q ξ - Q ξ * cayleyMagnusTerm Q 1 ξ)) =O[𝓝 (0 : ℝ)]
        (fun s : ℝ ↦ s ^ 4) :=
      ((isBigO_matrix_comm_pow hΩ1_diff_O hA_O (c := 4)).add
        (isBigO_matrix_comm_pow hΩ1Q_O hΔ_O (c := 4))).congr
        (fun ξ ↦ by simp only [hA_split ξ]; noncomm_ring) (fun _ ↦ rfl)
    refine (isBigO_fun_const_smul (-(1 / 2 : ℂ)) (isBigO_integral_pow hint_O (m := 5))).congr' ?_
      EventuallyEq.rfl
    filter_upwards [Icc_mem_nhds (a := -r) (b := r) (by linarith) hr] with s hs
    rw [cayleyMagnusTerm_two, cayleyMagnusTerm_two, ← smul_sub,
      intervalIntegral.integral_sub (hint_comm hΩ1A_c hA_cont hs)
        (hint_comm hΩ1Q_c hQ_cont.continuousOn hs)]
  have hΩ3_diff_O : (fun s ↦ cayleyMagnusTerm A 3 s - cayleyMagnusTerm Q 3 s) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 5) := by
    have hcomm_O : (fun ξ ↦ (cayleyMagnusTerm A 2 ξ * A ξ - A ξ * cayleyMagnusTerm A 2 ξ) -
          (cayleyMagnusTerm Q 2 ξ * Q ξ - Q ξ * cayleyMagnusTerm Q 2 ξ)) =O[𝓝 (0 : ℝ)]
        (fun s : ℝ ↦ s ^ 5) :=
      ((isBigO_matrix_comm_pow hΩ2_diff_O hA_O (c := 5)).add
        (isBigO_matrix_comm_pow hΩ2Q_O hΔ_O (c := 5))).congr
        (fun ξ ↦ by simp only [hA_split ξ]; noncomm_ring) (fun _ ↦ rfl)
    have htrip_O : (fun ξ ↦ cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ -
          cayleyMagnusTerm Q 1 ξ * Q ξ * cayleyMagnusTerm Q 1 ξ) =O[𝓝 (0 : ℝ)]
        (fun s : ℝ ↦ s ^ 5) :=
      (((isBigO_matrix_mul3_pow hΩ1_diff_O hA_O hΩ1A_O (d := 5)).add
        (isBigO_matrix_mul3_pow hΩ1Q_O hΔ_O hΩ1A_O (d := 5))).add
        (isBigO_matrix_mul3_pow hΩ1Q_O hQ_O hΩ1_diff_O (d := 5))).congr
        (fun ξ ↦ by simp only [hA_split ξ]; noncomm_ring) (fun _ ↦ rfl)
    have hcomb := (isBigO_fun_const_smul (-(1 / 2 : ℂ)) (isBigO_integral_pow hcomm_O (m := 5))).sub
      (isBigO_fun_const_smul (1 / 4 : ℂ) (isBigO_integral_pow htrip_O (m := 5)))
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [Icc_mem_nhds (a := -r) (b := r) (by linarith) hr] with s hs
    have hi2A : IntervalIntegrable (fun ξ ↦ cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ)
        MeasureTheory.volume 0 s := intervalIntegrable_of_continuousOn_Icc
      (continuousOn_matrix_mul (continuousOn_matrix_mul hΩ1A_c hA_cont) hΩ1A_c) hs
    have hi2Q : IntervalIntegrable (fun ξ ↦ cayleyMagnusTerm Q 1 ξ * Q ξ * cayleyMagnusTerm Q 1 ξ)
        MeasureTheory.volume 0 s := intervalIntegrable_of_continuousOn_Icc
      (continuousOn_matrix_mul (continuousOn_matrix_mul hΩ1Q_c hQ_cont.continuousOn) hΩ1Q_c) hs
    rw [cayleyMagnusTerm_three_eq, cayleyMagnusTerm_three_eq,
      intervalIntegral.integral_sub (hint_comm hΩ2A_c hA_cont hs)
        (hint_comm hΩ2Q_c hQ_cont.continuousOn hs),
      intervalIntegral.integral_sub hi2A hi2Q, smul_sub, smul_sub]; abel
  have hgl1_O := isBigO_glMoment1_pow hA_O (m := 1)
  have hgl1Q_O := isBigO_glMoment1_pow hQ_O (m := 1)
  have hgl2_O := isBigO_glMoment2_pow hA_O (m := 1)
  have hgl1_diff_O : (fun δt ↦ glMoment1 A 0 δt - glMoment1 Q 0 δt) =O[𝓝 (0 : ℝ)]
      (fun δt : ℝ ↦ δt ^ 4) := (isBigO_glMoment1_pow hΔ_O (m := 4)).congr (fun δt ↦ by
    have h := glMoment1_add Q Δ 0 δt
    rw [← show A = fun s ↦ Q s + Δ s from funext hA_split] at h; rw [h, add_sub_cancel_left])
    (fun _ ↦ rfl)
  have hgl2_diff_O : (fun δt ↦ glMoment2 A 0 δt - glMoment2 Q 0 δt) =O[𝓝 (0 : ℝ)]
      (fun δt : ℝ ↦ δt ^ 4) := (isBigO_glMoment2_pow hΔ_O (m := 4)).congr (fun δt ↦ by
    have h := glMoment2_add Q Δ 0 δt
    rw [← show A = fun s ↦ Q s + Δ s from funext hA_split] at h; rw [h, add_sub_cancel_left])
    (fun _ ↦ rfl)
  have hcomm_gl_O : (fun δt ↦ (1 / 6 : ℂ) •
      ((glMoment1 A 0 δt * glMoment2 A 0 δt - glMoment2 A 0 δt * glMoment1 A 0 δt) -
        (glMoment1 Q 0 δt * glMoment2 Q 0 δt - glMoment2 Q 0 δt * glMoment1 Q 0 δt)))
      =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ 5) :=
    isBigO_fun_const_smul (1 / 6 : ℂ)
      (((isBigO_matrix_comm_pow hgl1_diff_O hgl2_O (c := 5)).add
        (isBigO_matrix_comm_pow hgl1Q_O hgl2_diff_O (c := 5))).congr
        (fun δt ↦ by noncomm_ring) (fun _ ↦ rfl))
  have hcube_gl_O : (fun δt ↦ (1 / 12 : ℂ) • (glMoment1 A 0 δt ^ 3 - glMoment1 Q 0 δt ^ 3))
      =O[𝓝 (0 : ℝ)] (fun δt : ℝ ↦ δt ^ 5) :=
    isBigO_fun_const_smul (1 / 12 : ℂ)
      ((((isBigO_matrix_mul3_pow hgl1_diff_O hgl1_O hgl1_O (d := 5)).add
        (isBigO_matrix_mul3_pow hgl1Q_O hgl1_diff_O hgl1_O (d := 5))).add
        (isBigO_matrix_mul3_pow hgl1Q_O hgl1Q_O hgl1_diff_O (d := 5))).congr
        (fun δt ↦ by simp only [pow_three]; noncomm_ring) (fun _ ↦ rfl))
  have htotal :
      (fun δt ↦ cayleyMagnusTrunc A 3 δt -
        cayleyMagnus4GenPos (glMoment1 A 0 δt) (glMoment2 A 0 δt)) =
      fun δt ↦ cayleyMagnusLemma2Rem A₀ B₁ B₂ δt +
        (cayleyMagnusTerm A 1 δt - glMoment1 A 0 δt) +
        (cayleyMagnusTerm A 2 δt - cayleyMagnusTerm Q 2 δt) +
        (cayleyMagnusTerm A 3 δt - cayleyMagnusTerm Q 3 δt) +
        (1 / 6 : ℂ) • ((glMoment1 A 0 δt * glMoment2 A 0 δt -
            glMoment2 A 0 δt * glMoment1 A 0 δt) -
          (glMoment1 Q 0 δt * glMoment2 Q 0 δt -
            glMoment2 Q 0 δt * glMoment1 Q 0 δt)) +
        (1 / 12 : ℂ) • (glMoment1 A 0 δt ^ 3 - glMoment1 Q 0 δt ^ 3) := by
    funext δt
    rw [← cayleyMagnusTrunc_three_sub_glMoments_quad A₀ B₁ B₂ δt,
      cayleyMagnusTrunc_three, cayleyMagnusTrunc_three,
      cayleyMagnus4GenPos_def, cayleyMagnus4GenPos_def, quad_glMoment1_eq A₀ B₁ B₂ δt]
    module
  rw [htotal]
  exact (((((cayleyMagnusLemma2Rem_isBigO A₀ B₁ B₂).add
    (glMoment1_sub_cayleyMagnusTerm_one_isBigO hA)).add hΩ2_diff_O).add
    hΩ3_diff_O).add hcomm_gl_O).add hcube_gl_O

/-- **Full Lemma 2 (`\label{lemma:2}`, eqs. (19)–(20))**: for any `C⁴` matrix generator `A` near
`0` and any propagator `Y` solving `Y' = A Y` near `0` with `Y 0 = 1`,
`Y(δt) - cayleyPos (A₁ - (1 / 6) [A₁, A₂] - (1 / 12) A₁³) = O(δt^5)`
where `A₁ = glMoment1 A 0 δt` and `A₂ = glMoment2 A 0 δt`. -/
theorem cayleyMagnus_lemma2 [DecidableEq n] {A Y : ℝ → Matrix n n ℂ}
    (hA : ContDiffAt ℝ 4 A 0)
    (hY0 : Y 0 = 1) (hY_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t) :
    (fun δt ↦ Y δt - cayleyPos (cayleyMagnus4GenPos (glMoment1 A 0 δt) (glMoment2 A 0 δt)))
      =O[𝓝 (0 : ℝ)] (fun δt ↦ δt ^ 5) := by
  have hA1 : ContDiffAt ℝ 1 A 0 := hA.of_le (by norm_num)
  have htrunc := cayleyMagnusTrunc_tendsto_zero (contDiffAt_one_eventually_continuousAt hA1) 3
  have hgl_diff := cayleyMagnusTrunc_three_sub_glMoments_isBigO hA
  have hgl_tendsto : Tendsto
      (fun δt ↦ cayleyMagnus4GenPos (glMoment1 A 0 δt) (glMoment2 A 0 δt)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hpow0 : Tendsto (fun δt : ℝ ↦ δt ^ 5) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 5).continuousAt (x := (0 : ℝ))).tendsto
    simpa using htrunc.sub (hgl_diff.trans_tendsto hpow0)
  simpa only [sub_add_sub_cancel] using
    (cayleyPos_cayleyMagnusTrunc_three_isBigO hA1 hY0 hY_ode).add
      (cayleyPos_sub_isBigO htrunc hgl_tendsto hgl_diff)

/-- **Non-degenerate witness for `cayleyMagnus_lemma2` and `cayleyPos_cayleyMagnusTrunc_isBigO`**:
on `Fin 2`, the non-polynomial smooth generator `A(t) = cos(t) • !![I, 0; 0, 0]` and exact ODE
solution `Y(t) = !![exp(I * sin(t)), 0; 0, 1]` satisfy all hypotheses and conclusions of Lemma 2
and the Appendix A.1 truncation lemma, with `A 0 ≠ A (π / 2)`. -/
theorem cayleyMagnus_lemma2_nondegenerate :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ (Real.cos t : ℂ) • !![Complex.I, 0; 0, 0]
    let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ !![Complex.exp (Complex.I * (Real.sin t : ℂ)), 0; 0, 1]
    ContDiffAt ℝ 4 A 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t) ∧ Y 0 = 1 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t) ∧ A 0 ≠ A (Real.pi / 2) ∧
    ((fun δt ↦ Y δt - cayleyPos (cayleyMagnus4GenPos (glMoment1 A 0 δt) (glMoment2 A 0 δt)))
      =O[𝓝 (0 : ℝ)] (fun δt ↦ δt ^ 5)) ∧
    (∀ p ≥ 1, (fun t ↦ Y t - cayleyPos (cayleyMagnusTrunc A p t))
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ (p + 1))) := by
  intro A Y
  have hA_cd : ContDiff ℝ 4 A :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.of_le le_top)).smul contDiff_const
  have hA_cont : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t :=
    Filter.Eventually.of_forall fun _ ↦ hA_cd.continuous.continuousAt
  have hY0 : Y 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hY_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt Y (A t * Y t) t :=
    Filter.Eventually.of_forall fun t ↦ by
      have h00 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (Real.sin s : ℂ)))
          ((Real.cos t : ℂ) * Complex.I * Complex.exp (Complex.I * (Real.sin t : ℂ))) t := by
        have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (Real.sin s : ℂ))
            (Complex.I * (Real.cos t : ℂ)) t := by
          simpa using (Real.hasDerivAt_sin t).ofReal_comp.const_mul Complex.I
        convert harg.cexp using 1; ring
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa [A, Y, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using h00
      · simpa [A, Y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℂ)
      · simpa [A, Y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℂ)
      · simpa [A, Y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (1 : ℂ)
  have hA_ne : A 0 ≠ A (Real.pi / 2) := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [A] at h00
  exact ⟨hA_cd.contDiffAt, hA_cont, hY0, hY_ode, hA_ne,
    cayleyMagnus_lemma2 hA_cd.contDiffAt hY0 hY_ode,
    fun p hp ↦ cayleyPos_cayleyMagnusTrunc_isBigO hA_cont hY0 hY_ode hp⟩

end Part3FullLemma2

end Papers.arxiv_2603_11697
