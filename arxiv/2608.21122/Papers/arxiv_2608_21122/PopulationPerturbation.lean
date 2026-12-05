module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.ContinuumKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Population Perturbation Bounds and Single-Kink Curvature for LABS

This module formalizes the $C^2$ perturbation theory for the noiseless population profile
$\bar D_{\alpha\beta}[V](v)$ under endpoint perturbations, joint interior continuity in window
endpoints and candidate location, and strict negative second derivative of the absolute
population profile at an isolated live kink.

## Main declarations
- `popProfileSubset_conseq`: single-window perturbation stability, Lipschitz maximizer drift,
  uniform amplitude lower bound, quadratic profile deficit, and relative endpoint margin.
- `popProfileSubset_continuousAt_triple`: joint continuity of $(\alpha, \beta, v) \mapsto
  \bar D_{\alpha\beta}[V](v)$ at interior configurations.
- `deriv_deriv_abs_popProfileSubset_singleton_neg`, `deriv_deriv_abs_popProfile_singleton_neg`:
  strict negative second derivative of the absolute population profile at a single live kink.

## Source correspondence
Formalizes Supplement Section S3.2 (`\ref{lem:conseq}`) and single-kink curvature for
Section 4.2 (`\ref{ass:nondeg}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary
segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_21122
open scoped Topology
section KernelRegularity

private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x := hf.comp x hg

private lemma hasDerivAt_max_zero_pow {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ k) ((k : ℝ) * max x 0 ^ (k - 1)) x := by
  have hk1 : k - 1 ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, zero_pow hk1, mul_zero]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with t ht; rw [max_eq_right ht.le, zero_pow hk0])
  · rw [max_self, zero_pow hk1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (k - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (k - 1)) 0 := by fun_prop
      rw [ContinuousAt, abs_zero, zero_pow hk1] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, max_self, zero_pow hk0, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv]
    rcases le_total t 0 with hle | hge
    · rw [max_eq_right hle, zero_pow hk0, abs_zero, mul_zero]; positivity
    · have hpos : 0 < t := lt_of_le_of_ne hge (Ne.symm ht)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [max_eq_left hge, pow_succ', abs_mul, abs_of_pos hpos, abs_of_nonneg (pow_nonneg hge m),
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Nat.add_sub_cancel]
  · rw [max_eq_left hx.le]
    exact (hasDerivAt_pow k x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with t ht; rw [max_eq_left ht.le])

private lemma hasDerivAt_max_zero_sq_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ 2 / 2) (max x 0) x :=
  ((hasDerivAt_max_zero_pow (by norm_num : 2 ≤ 2) x).div_const 2).congr_deriv (by norm_num)
private lemma hasDerivAt_max_zero_cube_div_six (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ 3 / 6) (max x 0 ^ 2 / 2) x :=
  ((hasDerivAt_max_zero_pow (by norm_num : 2 ≤ 3) x).div_const 6).congr_deriv (by norm_num; ring)

private def unitGramD1 (p w : ℝ) : ℝ :=
  (1 - p) ^ 2 * (2 * p * w - (2 * p + 1) * w ^ 2) / 2 + max (w - p) 0 ^ 2 / 2
private def unitGramD2 (p w : ℝ) : ℝ :=
  (1 - p) ^ 2 * (p - (2 * p + 1) * w) + max (w - p) 0

private lemma hasDerivAt_unitGram (p w : ℝ) :
    HasDerivAt (unitGram p) (unitGramD1 p w) w := by
  have heq : unitGram p = fun t ↦
      (1 - p) ^ 2 * (3 * p * t ^ 2 - (2 * p + 1) * t ^ 3) / 6 + max (t - p) 0 ^ 3 / 6 := by
    ext t; rw [unitGram_def]; ring
  rw [heq]
  exact ((((((hasDerivAt_pow 2 w).const_mul (3 * p)).fun_sub
      ((hasDerivAt_pow 3 w).const_mul (2 * p + 1))).const_mul ((1 - p) ^ 2)).div_const 6).fun_add
    (hasDerivAt_comp' ((hasDerivAt_id' w).sub_const p)
      (hasDerivAt_max_zero_cube_div_six (w - p)))).congr_deriv (by unfold unitGramD1; ring)
private lemma hasDerivAt_unitGramD1 (p w : ℝ) :
    HasDerivAt (unitGramD1 p) (unitGramD2 p w) w :=
  ((((((hasDerivAt_id' w).const_mul (2 * p)).fun_sub
      ((hasDerivAt_pow 2 w).const_mul (2 * p + 1))).const_mul ((1 - p) ^ 2)).div_const 2).fun_add
    (hasDerivAt_comp' ((hasDerivAt_id' w).sub_const p)
      (hasDerivAt_max_zero_sq_half (w - p)))).congr_deriv (by unfold unitGramD2; ring)

private def normInv (w : ℝ) : ℝ := Real.sqrt 3 * (w * (1 - w)) ^ (-(3 / 2 : ℝ))
private def normInvD1 (w : ℝ) : ℝ :=
  Real.sqrt 3 * (-(3 / 2 : ℝ) * (w * (1 - w)) ^ (-(5 / 2 : ℝ)) * (1 - 2 * w))
private def normInvD2 (w : ℝ) : ℝ :=
  Real.sqrt 3 * ((15 / 4 : ℝ) * (w * (1 - w)) ^ (-(7 / 2 : ℝ)) * (1 - 2 * w) ^ 2 +
    3 * (w * (1 - w)) ^ (-(5 / 2 : ℝ)))

private lemma inv_sqrt_norm_eq_normInv {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    (Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))⁻¹ = normInv w := by
  have hs : 0 < w * (1 - w) := mul_pos hw0 (sub_pos.mpr hw1)
  rw [normInv, show w ^ 3 * (1 - w) ^ 3 = (w * (1 - w)) ^ 3 by ring,
    Real.sqrt_div (by positivity), inv_div, Real.sqrt_eq_rpow (x := (w * (1 - w)) ^ 3),
    ← Real.rpow_natCast (w * (1 - w)) 3, ← Real.rpow_mul hs.le,
    Real.rpow_neg hs.le, div_eq_mul_inv]; norm_num
private lemma hasDerivAt_normInv {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt normInv (normInvD1 w) w := by
  have hs : w * (1 - w) ≠ 0 := (mul_pos hw0 (sub_pos.mpr hw1)).ne'
  have hquad : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * w) w :=
    ((hasDerivAt_id' w).fun_mul
      ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w))).congr_deriv (by ring)
  have hrpow := (hasDerivAt_comp' hquad
    (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs))).congr_deriv
    (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num])
  exact hrpow.const_mul (Real.sqrt 3)
private lemma hasDerivAt_normInvD1 {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt normInvD1 (normInvD2 w) w := by
  have hs : w * (1 - w) ≠ 0 := (mul_pos hw0 (sub_pos.mpr hw1)).ne'
  have hquad : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * w) w :=
    ((hasDerivAt_id' w).fun_mul
      ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w))).congr_deriv (by ring)
  have hrpow := (hasDerivAt_comp' hquad
    (Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs))).congr_deriv
    (by rw [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by norm_num])
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - 2 * t) (-2) w :=
    ((hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id' w).const_mul 2)).congr_deriv (by ring)
  exact (((hrpow.const_mul (-(3 / 2 : ℝ))).fun_mul hlin).const_mul (Real.sqrt 3)).congr_deriv
    (by rw [normInvD2]; ring)

private def profSum0 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  ∑ j ∈ V, d j * unitGram ((q j - α) / (β - α)) ((v - α) / (β - α))
private def profSum1 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  ∑ j ∈ V, d j * unitGramD1 ((q j - α) / (β - α)) ((v - α) / (β - α))
private def profSum2 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  ∑ j ∈ V, d j * unitGramD2 ((q j - α) / (β - α)) ((v - α) / (β - α))
private def profVal {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  (β - α) ^ (3 / 2 : ℝ) * (profSum0 q d V α β v * normInv ((v - α) / (β - α)))
private def profD1 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  (β - α) ^ (1 / 2 : ℝ) *
    (profSum1 q d V α β v * normInv ((v - α) / (β - α)) +
      profSum0 q d V α β v * normInvD1 ((v - α) / (β - α)))
private def profD2 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) : ℝ :=
  (β - α) ^ (-(1 / 2 : ℝ)) *
    (profSum2 q d V α β v * normInv ((v - α) / (β - α)) +
      2 * profSum1 q d V α β v * normInvD1 ((v - α) / (β - α)) +
      profSum0 q d V α β v * normInvD2 ((v - α) / (β - α)))

private lemma popProfileSubset_eq_profVal {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β v : ℝ} (hαβ : α < β) (hV : ∀ j ∈ V, α < q j ∧ q j < β) (hv : v ∈ Set.Ioo α β) :
    popProfileSubset q d V α β v = profVal q d V α β v := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hw0 : 0 < (v - α) / (β - α) := div_pos (sub_pos.mpr hv.1) hden
  have hw1 : (v - α) / (β - α) < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hv.2 α)
  rw [popProfileSubset_eq_sum_unit q d V hαβ hv, profVal, profSum0,
    ← inv_sqrt_norm_eq_normInv hw0 hw1, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [min_eq_left ((div_le_one hden).mpr (sub_le_sub_right (hV j hj).2.le α)),
    max_eq_right (div_nonneg (sub_nonneg.mpr (hV j hj).1.le) hden.le), div_eq_mul_inv, mul_assoc]

private lemma hasDerivAt_profSum {N : ℕ} (K K' : ℝ → ℝ → ℝ)
    (hK : ∀ p w, HasDerivAt (K p) (K' p w) w) (q d : Fin N → ℝ) (V : Finset (Fin N)) (α β v : ℝ) :
    HasDerivAt (fun t ↦ ∑ j ∈ V, d j * K ((q j - α) / (β - α)) ((t - α) / (β - α)))
      ((β - α)⁻¹ * ∑ j ∈ V, d j * K' ((q j - α) / (β - α)) ((v - α) / (β - α))) v := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - α) / (β - α)) (β - α)⁻¹ v := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' v).sub_const α).div_const (β - α)
  refine (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_comp' hlin (hK _ _)).const_mul (d j)).congr_deriv ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hasDerivAt_profVal {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β v : ℝ} (hαβ : α < β) (hv : v ∈ Set.Ioo α β) :
    HasDerivAt (profVal q d V α β) (profD1 q d V α β v) v := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hw0 : 0 < (v - α) / (β - α) := div_pos (sub_pos.mpr hv.1) hden
  have hw1 : (v - α) / (β - α) < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hv.2 α)
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - α) / (β - α)) (β - α)⁻¹ v := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' v).sub_const α).div_const (β - α)
  have hs0 : HasDerivAt (profSum0 q d V α β) ((β - α)⁻¹ * profSum1 q d V α β v) v :=
    hasDerivAt_profSum unitGram unitGramD1 hasDerivAt_unitGram q d V α β v
  have hprod := hs0.fun_mul (hasDerivAt_comp' hlin (hasDerivAt_normInv hw0 hw1))
  refine (hprod.const_mul ((β - α) ^ (3 / 2 : ℝ))).congr_deriv ?_
  have hpow : (β - α) ^ (3 / 2 : ℝ) * (β - α)⁻¹ = (β - α) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hden]; norm_num
  rw [profD1, ← hpow]; ring
private lemma hasDerivAt_profD1 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β v : ℝ} (hαβ : α < β) (hv : v ∈ Set.Ioo α β) :
    HasDerivAt (profD1 q d V α β) (profD2 q d V α β v) v := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hw0 : 0 < (v - α) / (β - α) := div_pos (sub_pos.mpr hv.1) hden
  have hw1 : (v - α) / (β - α) < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hv.2 α)
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - α) / (β - α)) (β - α)⁻¹ v := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' v).sub_const α).div_const (β - α)
  have hs0 : HasDerivAt (profSum0 q d V α β) ((β - α)⁻¹ * profSum1 q d V α β v) v :=
    hasDerivAt_profSum unitGram unitGramD1 hasDerivAt_unitGram q d V α β v
  have hs1 : HasDerivAt (profSum1 q d V α β) ((β - α)⁻¹ * profSum2 q d V α β v) v :=
    hasDerivAt_profSum unitGramD1 unitGramD2 hasDerivAt_unitGramD1 q d V α β v
  have hterm1 := hs1.fun_mul (hasDerivAt_comp' hlin (hasDerivAt_normInv hw0 hw1))
  have hterm2 := hs0.fun_mul (hasDerivAt_comp' hlin (hasDerivAt_normInvD1 hw0 hw1))
  refine ((hterm1.fun_add hterm2).const_mul ((β - α) ^ (1 / 2 : ℝ))).congr_deriv ?_
  have hpow : (β - α) ^ (1 / 2 : ℝ) * (β - α)⁻¹ = (β - α) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hden]; norm_num
  rw [profD2, ← hpow]; ring

private lemma continuousAt_finset_sum' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma continuousAt_profSum {N : ℕ} (K : ℝ → ℝ → ℝ)
    (hK : Continuous fun z : ℝ × ℝ ↦ K z.1 z.2) (q d : Fin N → ℝ) (V : Finset (Fin N))
    {p : (ℝ × ℝ) × ℝ} (hαβ : p.1.1 < p.1.2) :
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦
      ∑ j ∈ V, d j * K ((q j - x.1.1) / (x.1.2 - x.1.1)) ((x.2 - x.1.1) / (x.1.2 - x.1.1))) p := by
  have hne : p.1.2 - p.1.1 ≠ 0 := sub_ne_zero.mpr hαβ.ne'
  refine continuousAt_finset_sum' V fun j _ ↦ ?_
  have harg : ContinuousAt
      (fun x : (ℝ × ℝ) × ℝ ↦ ((q j - x.1.1) / (x.1.2 - x.1.1), (x.2 - x.1.1) / (x.1.2 - x.1.1)))
      p :=
    (ContinuousAt.div (by fun_prop : ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ q j - x.1.1) p)
        (by fun_prop) hne).prodMk
      (ContinuousAt.div (by fun_prop : ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ x.2 - x.1.1) p)
        (by fun_prop) hne)
  exact (hK.continuousAt.comp harg).const_mul (d j)
private lemma continuousAt_normInv_arg {p : (ℝ × ℝ) × ℝ} (hαβ : p.1.1 < p.1.2)
    (hv : p.2 ∈ Set.Ioo p.1.1 p.1.2) :
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ normInv ((x.2 - x.1.1) / (x.1.2 - x.1.1))) p ∧
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ normInvD1 ((x.2 - x.1.1) / (x.1.2 - x.1.1))) p ∧
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ normInvD2 ((x.2 - x.1.1) / (x.1.2 - x.1.1))) p := by
  have hden : 0 < p.1.2 - p.1.1 := sub_pos.mpr hαβ
  have hw0 : 0 < (p.2 - p.1.1) / (p.1.2 - p.1.1) := div_pos (sub_pos.mpr hv.1) hden
  have hw1 : (p.2 - p.1.1) / (p.1.2 - p.1.1) < 1 :=
    (div_lt_one hden).mpr (sub_lt_sub_right hv.2 p.1.1)
  have hs : ((p.2 - p.1.1) / (p.1.2 - p.1.1)) * (1 - (p.2 - p.1.1) / (p.1.2 - p.1.1)) ≠ 0 :=
    (mul_pos hw0 (sub_pos.mpr hw1)).ne'
  have hw : ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ (x.2 - x.1.1) / (x.1.2 - x.1.1)) p :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hden.ne'
  have hr : ∀ e : ℝ, ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦
      (((x.2 - x.1.1) / (x.1.2 - x.1.1)) * (1 - (x.2 - x.1.1) / (x.1.2 - x.1.1))) ^ e) p :=
    fun e ↦ (hw.mul (continuousAt_const.sub hw)).rpow_const (Or.inl hs)
  unfold normInv normInvD1 normInvD2
  exact ⟨continuousAt_const.mul (hr _),
    continuousAt_const.mul ((continuousAt_const.mul (hr _)).mul
      (continuousAt_const.sub (continuousAt_const.mul hw))),
    continuousAt_const.mul (((continuousAt_const.mul (hr _)).mul
      ((continuousAt_const.sub (continuousAt_const.mul hw)).pow 2)).add
      (continuousAt_const.mul (hr _)))⟩
private lemma continuousAt_profVal_D1_D2 {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {p : (ℝ × ℝ) × ℝ} (hαβ : p.1.1 < p.1.2) (hv : p.2 ∈ Set.Ioo p.1.1 p.1.2) :
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ profVal q d V x.1.1 x.1.2 x.2) p ∧
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ profD1 q d V x.1.1 x.1.2 x.2) p ∧
    ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ profD2 q d V x.1.1 x.1.2 x.2) p := by
  have hden : p.1.2 - p.1.1 ≠ 0 := (sub_pos.mpr hαβ).ne'
  have hu0 : Continuous fun z : ℝ × ℝ ↦ unitGram z.1 z.2 := by
    have heq : (fun z : ℝ × ℝ ↦ unitGram z.1 z.2) = fun z ↦
        -z.2 ^ 2 * (1 - z.1) ^ 2 * (2 * z.2 * z.1 + z.2 - 3 * z.1) / 6 +
          max (z.2 - z.1) 0 ^ 3 / 6 := funext fun z ↦ unitGram_def z.1 z.2
    rw [heq]; fun_prop
  have hs0 := continuousAt_profSum unitGram hu0 q d V hαβ
  have hs1 := continuousAt_profSum unitGramD1 (by unfold unitGramD1; fun_prop) q d V hαβ
  have hs2 := continuousAt_profSum unitGramD2 (by unfold unitGramD2; fun_prop) q d V hαβ
  obtain ⟨hn0, hn1, hn2⟩ := continuousAt_normInv_arg hαβ hv
  have hL : ∀ e : ℝ, ContinuousAt (fun x : (ℝ × ℝ) × ℝ ↦ (x.1.2 - x.1.1) ^ e) p :=
    fun e ↦ ContinuousAt.rpow_const (by fun_prop) (Or.inl hden)
  unfold profVal profD1 profD2
  exact ⟨(hL _).mul (hs0.mul hn0), (hL _).mul ((hs1.mul hn0).add (hs0.mul hn1)),
    (hL _).mul (((hs2.mul hn0).add ((continuousAt_const.mul hs1).mul hn1)).add (hs0.mul hn2))⟩

private lemma abs_rpow_sub_le {a b r : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x ^ r - y ^ r| ≤ K * |x - y| := by
  let M : ℝ := max (a ^ (r - 1)) (b ^ (r - 1))
  refine ⟨|r| * M,
    mul_nonneg (abs_nonneg r) ((Real.rpow_pos_of_pos ha _).le.trans (le_max_left _ _)), ?_⟩
  have hlt : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      |v ^ r - u ^ r| ≤ |r| * M * |v - u| := by
    intro u v hu hv huv
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
      (fun t ↦ r * t ^ (r - 1)) huv
      (fun t ht ↦ (Real.continuousAt_rpow_const t r
        (Or.inl (ha.trans_le (hu.1.trans ht.1)).ne')).continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le (hu.1.trans ht.1.le)).ne'))
    have hξpos : 0 < ξ := ha.trans_le (hu.1.trans hξ.1.le)
    have hξle : ξ ^ (r - 1) ≤ M := by
      rcases le_total 0 (r - 1) with hr | hr
      · exact (Real.rpow_le_rpow hξpos.le (hξ.2.le.trans hv.2) hr).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha (hu.1.trans hξ.1.le) hr).trans (le_max_left _ _)
    rw [show v ^ r - u ^ r = r * ξ ^ (r - 1) * (v - u) by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr huv).ne'],
      abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξpos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξle (abs_nonneg r)) (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm (x ^ r), abs_sub_comm x]; exact hlt hx hy hxy
  · simp
  · exact hlt hy hx hyx

private def IsBoxLip (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  (∃ M ≥ 0, ∀ x ∈ S, |f x| ≤ M) ∧
    ∃ K ≥ 0, ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * (|x.1 - y.1| + |x.2 - y.2|)
private lemma isBoxLip_const (S : Set (ℝ × ℝ)) (c : ℝ) : IsBoxLip S (fun _ ↦ c) :=
  ⟨⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩
private lemma isBoxLip_fst {a₁ b₁ a₂ b₂ : ℝ} :
    IsBoxLip (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) Prod.fst :=
  ⟨⟨max |a₁| |b₁|, (abs_nonneg a₁).trans (le_max_left _ _), fun x hx ↦ abs_le.mpr
      ⟨by linarith [neg_abs_le a₁, le_max_left |a₁| |b₁|, hx.1.1],
        by linarith [le_abs_self b₁, le_max_right |a₁| |b₁|, hx.1.2]⟩⟩,
    ⟨1, zero_le_one, fun x _ y _ ↦ by linarith [abs_nonneg (x.2 - y.2)]⟩⟩
private lemma isBoxLip_snd {a₁ b₁ a₂ b₂ : ℝ} :
    IsBoxLip (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) Prod.snd :=
  ⟨⟨max |a₂| |b₂|, (abs_nonneg a₂).trans (le_max_left _ _), fun x hx ↦ abs_le.mpr
      ⟨by linarith [neg_abs_le a₂, le_max_left |a₂| |b₂|, hx.2.1],
        by linarith [le_abs_self b₂, le_max_right |a₂| |b₂|, hx.2.2]⟩⟩,
    ⟨1, zero_le_one, fun x _ y _ ↦ by linarith [abs_nonneg (x.1 - y.1)]⟩⟩
private lemma IsBoxLip.add {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : IsBoxLip S f) (hg : IsBoxLip S g) : IsBoxLip S (fun x ↦ f x + g x) := by
  rcases hf with ⟨⟨M₁, hM₁, hb₁⟩, ⟨K₁, hK₁, hl₁⟩⟩
  rcases hg with ⟨⟨M₂, hM₂, hb₂⟩, ⟨K₂, hK₂, hl₂⟩⟩
  refine ⟨⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun x hx ↦
      (abs_add_le _ _).trans (add_le_add (hb₁ x hx) (hb₂ x hx))⟩,
    ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun x hx y hy ↦ ?_⟩⟩
  calc |f x + g x - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
        rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring]; exact abs_add_le _ _
    _ ≤ (K₁ + K₂) * (|x.1 - y.1| + |x.2 - y.2|) := by
        linarith [hl₁ x hx y hy, hl₂ x hx y hy]
private lemma IsBoxLip.const_mul {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : IsBoxLip S f) : IsBoxLip S (fun x ↦ c * f x) := by
  rcases hf with ⟨⟨M, hM, hb⟩, ⟨K, hK, hl⟩⟩
  exact ⟨⟨|c| * M, mul_nonneg (abs_nonneg c) hM, fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg c)⟩,
    ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl x hx y hy) (abs_nonneg c)⟩⟩
private lemma IsBoxLip.sub {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : IsBoxLip S f) (hg : IsBoxLip S g) : IsBoxLip S (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))
private lemma IsBoxLip.mul {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : IsBoxLip S f) (hg : IsBoxLip S g) : IsBoxLip S (fun x ↦ f x * g x) := by
  rcases hf with ⟨⟨M₁, hM₁, hb₁⟩, ⟨K₁, hK₁, hl₁⟩⟩
  rcases hg with ⟨⟨M₂, hM₂, hb₂⟩, ⟨K₂, hK₂, hl₂⟩⟩
  refine ⟨⟨M₁ * M₂, mul_nonneg hM₁ hM₂, fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul (hb₁ x hx) (hb₂ x hx) (abs_nonneg _) hM₁⟩,
    ⟨M₁ * K₂ + M₂ * K₁, add_nonneg (mul_nonneg hM₁ hK₂) (mul_nonneg hM₂ hK₁),
      fun x hx y hy ↦ ?_⟩⟩
  calc |f x * g x - f y * g y| ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        rw [show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ (M₁ * K₂ + M₂ * K₁) * (|x.1 - y.1| + |x.2 - y.2|) := by
        linarith [mul_le_mul (hb₁ x hx) (hl₂ x hx y hy) (abs_nonneg _) hM₁,
          mul_le_mul (hb₂ y hy) (hl₁ x hx y hy) (abs_nonneg _) hM₂]
private lemma IsBoxLip.div_const {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : IsBoxLip S f) : IsBoxLip S (fun x ↦ f x / c) := by
  simpa [div_eq_mul_inv, mul_comm] using hf.const_mul c⁻¹
private lemma IsBoxLip.sq {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : IsBoxLip S f) :
    IsBoxLip S (fun x ↦ f x ^ 2) := by simpa [pow_two] using hf.mul hf
private lemma IsBoxLip.cube {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : IsBoxLip S f) :
    IsBoxLip S (fun x ↦ f x ^ 3) := by simpa [pow_succ, pow_two, mul_assoc] using hf.mul (hf.mul hf)
private lemma IsBoxLip.max_zero {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : IsBoxLip S f) :
    IsBoxLip S (fun x ↦ max (f x) 0) := by
  rcases hf with ⟨⟨M, hM, hb⟩, ⟨K, hK, hl⟩⟩
  refine ⟨⟨M, hM, fun x hx ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hb x hx)) hM⟩,
    ⟨K, hK, fun x hx y hy ↦ (?_ : |max (f x) 0 - max (f y) 0| ≤ |f x - f y|).trans (hl x hx y hy)⟩⟩
  rcases le_total (f x) 0 with hx0 | hx0 <;> rcases le_total (f y) 0 with hy0 | hy0
  · rw [max_eq_right hx0, max_eq_right hy0, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right hx0, max_eq_left hy0, zero_sub, abs_neg, abs_of_nonneg hy0,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left hx0, max_eq_right hy0, sub_zero, abs_of_nonneg hx0,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left hx0, max_eq_left hy0]
private lemma IsBoxLip.inv {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hge : ∀ x ∈ S, c₀ ≤ |f x|) (hf : IsBoxLip S f) :
    IsBoxLip S (fun x ↦ (f x)⁻¹) := by
  rcases hf with ⟨_, ⟨K, hK, hl⟩⟩
  refine ⟨⟨c₀⁻¹, by positivity, fun x hx ↦ (abs_inv (f x)).trans_le (inv_anti₀ hc₀ (hge x hx))⟩,
    ⟨c₀⁻¹ ^ 2 * K, by positivity, fun x hx y hy ↦ ?_⟩⟩
  have hfx : f x ≠ 0 := abs_pos.mp (hc₀.trans_le (hge x hx))
  have hfy : f y ≠ 0 := abs_pos.mp (hc₀.trans_le (hge y hy))
  rw [inv_sub_inv hfx hfy, abs_div, abs_sub_comm, abs_mul, div_eq_mul_inv,
    show c₀⁻¹ ^ 2 * K * (|x.1 - y.1| + |x.2 - y.2|) =
      (K * (|x.1 - y.1| + |x.2 - y.2|)) * (c₀ * c₀)⁻¹ by ring]
  exact mul_le_mul (hl x hx y hy)
    (inv_anti₀ (mul_pos hc₀ hc₀) (mul_le_mul (hge x hx) (hge y hy) hc₀.le (abs_nonneg _)))
    (by positivity) (mul_nonneg hK (add_nonneg (abs_nonneg _) (abs_nonneg _)))
private lemma IsBoxLip.rpow_const {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b : ℝ} (r : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hmem : ∀ x ∈ S, f x ∈ Set.Icc a b) (hf : IsBoxLip S f) :
    IsBoxLip S (fun x ↦ f x ^ r) := by
  obtain ⟨L, hL, hlip⟩ := abs_rpow_sub_le (r := r) ha hab
  rcases hf with ⟨_, ⟨K, hK, hl⟩⟩
  refine ⟨⟨a ^ r + L * (b - a), add_nonneg (Real.rpow_pos_of_pos ha _).le
      (mul_nonneg hL (sub_nonneg.mpr hab)), fun x hx ↦ ?_⟩,
    ⟨L * K, mul_nonneg hL hK, fun x hx y hy ↦ ?_⟩⟩
  · have h1 := hlip (f x) (hmem x hx) a ⟨le_rfl, hab⟩
    have h2 : |f x - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hmem x hx).1)]; linarith [(hmem x hx).2]
    have h3 : |f x ^ r| - a ^ r ≤ |f x ^ r - a ^ r| := by
      simpa [abs_of_pos (Real.rpow_pos_of_pos ha _)] using abs_sub_abs_le_abs_sub (f x ^ r) (a ^ r)
    nlinarith
  · exact (hlip (f x) (hmem x hx) (f y) (hmem y hy)).trans
      ((mul_le_mul_of_nonneg_left (hl x hx y hy) hL).trans_eq (by ring))
private lemma isBoxLip_sum {ι : Type*} (t : Finset ι) {S : Set (ℝ × ℝ)}
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ t, IsBoxLip S (f i)) :
    IsBoxLip S (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using isBoxLip_const S 0
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma profD1_lipschitz_on_box {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β c δ : ℝ} (hδ : 0 < δ) (hL : 0 < β - α - 2 * δ)
    (hcL : α + δ < c) (hcR : c < β - δ) :
    IsBoxLip (Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ))
      (fun x ↦ profD1 q d V x.1 x.2 c) := by
  set S : Set (ℝ × ℝ) := Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ)
  have hdiff : IsBoxLip S (fun x ↦ x.2 - x.1) := isBoxLip_snd.sub isBoxLip_fst
  have hdiff_mem : ∀ x ∈ S, x.2 - x.1 ∈ Set.Icc (β - α - 2 * δ) (β - α + 2 * δ) :=
    fun x hx ↦ ⟨by linarith [hx.1.2, hx.2.1], by linarith [hx.1.1, hx.2.2]⟩
  have hdiff_inv : IsBoxLip S (fun x ↦ (x.2 - x.1)⁻¹) :=
    hdiff.inv hL fun x hx ↦ by
      rw [abs_of_pos (hL.trans_le (hdiff_mem x hx).1)]; exact (hdiff_mem x hx).1
  have hrat : ∀ u : ℝ, IsBoxLip S (fun x ↦ (u - x.1) / (x.2 - x.1)) := fun u ↦ by
    simpa [div_eq_mul_inv] using ((isBoxLip_const S u).sub isBoxLip_fst).mul hdiff_inv
  have hw := hrat c
  set w₀ : ℝ := min (c - (α + δ)) ((β - δ) - c) / (β - α + 2 * δ)
  have hw₀ : 0 < w₀ := div_pos (lt_min (sub_pos.mpr hcL) (sub_pos.mpr hcR)) (by linarith)
  have hw_bounds : ∀ x ∈ S,
      ((c - x.1) / (x.2 - x.1)) * (1 - (c - x.1) / (x.2 - x.1)) ∈ Set.Icc (w₀ ^ 2) 1 := by
    intro x hx
    have hden : 0 < x.2 - x.1 := hL.trans_le (hdiff_mem x hx).1
    have hwl : w₀ ≤ (c - x.1) / (x.2 - x.1) :=
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (by linarith [hx.1.2]))
        (by linarith : 0 ≤ β - α + 2 * δ)).trans
        (div_le_div_of_nonneg_left (by linarith [hx.1.2]) hden (hdiff_mem x hx).2)
    have hwr : w₀ ≤ 1 - (c - x.1) / (x.2 - x.1) := by
      rw [show 1 - (c - x.1) / (x.2 - x.1) = (x.2 - c) / (x.2 - x.1) by field_simp; ring]
      exact (div_le_div_of_nonneg_right ((min_le_right _ _).trans (by linarith [hx.2.1]))
        (by linarith : 0 ≤ β - α + 2 * δ)).trans
        (div_le_div_of_nonneg_left (by linarith [hx.2.1]) hden (hdiff_mem x hx).2)
    have hw_le1 : (c - x.1) / (x.2 - x.1) ≤ 1 := (div_le_one hden).mpr (by linarith [hx.2.1])
    exact ⟨by nlinarith, by nlinarith [hw₀.le.trans hwl, hw₀.le.trans hwr]⟩
  have hw₀_sq : 0 < w₀ ^ 2 := sq_pos_of_pos hw₀
  have hw₀_le1 : w₀ ^ 2 ≤ 1 :=
    let hx : (α, β) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    (hw_bounds (α, β) hx).1.trans (hw_bounds (α, β) hx).2
  have hquad := hw.mul ((isBoxLip_const S 1).sub hw)
  have hnormInv : IsBoxLip S (fun x ↦ normInv ((c - x.1) / (x.2 - x.1))) :=
    (hquad.rpow_const (-(3 / 2 : ℝ)) hw₀_sq hw₀_le1 hw_bounds).const_mul (Real.sqrt 3)
  have hnormInvD1 : IsBoxLip S (fun x ↦ normInvD1 ((c - x.1) / (x.2 - x.1))) := by
    unfold normInvD1
    exact (((hquad.rpow_const (-(5 / 2 : ℝ)) hw₀_sq hw₀_le1 hw_bounds).const_mul
        (-(3 / 2 : ℝ))).mul ((isBoxLip_const S 1).sub (hw.const_mul 2))).const_mul (Real.sqrt 3)
  have hS0 : IsBoxLip S (fun x ↦ profSum0 q d V x.1 x.2 c) := by
    unfold profSum0
    refine isBoxLip_sum V fun j _ ↦ ?_
    have hp := hrat (q j)
    have hu : IsBoxLip S
        (fun x ↦ unitGram ((q j - x.1) / (x.2 - x.1)) ((c - x.1) / (x.2 - x.1))) := by
      have heq : (fun x : ℝ × ℝ ↦ unitGram ((q j - x.1) / (x.2 - x.1)) ((c - x.1) / (x.2 - x.1))) =
          fun x ↦ -((c - x.1) / (x.2 - x.1)) ^ 2 * (1 - (q j - x.1) / (x.2 - x.1)) ^ 2 *
              (2 * ((c - x.1) / (x.2 - x.1)) * ((q j - x.1) / (x.2 - x.1)) +
                (c - x.1) / (x.2 - x.1) - 3 * ((q j - x.1) / (x.2 - x.1))) / 6 +
            max ((c - x.1) / (x.2 - x.1) - (q j - x.1) / (x.2 - x.1)) 0 ^ 3 / 6 :=
        funext fun _ ↦ unitGram_def _ _
      rw [heq]
      have ht1 := (((hw.sq.const_mul (-1)).mul (((isBoxLip_const S 1).sub hp).sq)).mul
        ((((hw.const_mul 2).mul hp).add hw).sub (hp.const_mul 3))).div_const 6
      simpa [neg_mul, one_mul] using ht1.add (((hw.sub hp).max_zero.cube).div_const 6)
    exact hu.const_mul (d j)
  have hS1 : IsBoxLip S (fun x ↦ profSum1 q d V x.1 x.2 c) := by
    unfold profSum1 unitGramD1
    refine isBoxLip_sum V fun j _ ↦ ?_
    have hp := hrat (q j)
    exact (((((isBoxLip_const S 1).sub hp).sq.mul (((hp.const_mul 2).mul hw).sub
      (((hp.const_mul 2).add (isBoxLip_const S 1)).mul hw.sq))).div_const 2).add
      (((hw.sub hp).max_zero.sq).div_const 2)).const_mul (d j)
  unfold profD1
  exact (hdiff.rpow_const (1 / 2 : ℝ) hL (by linarith) hdiff_mem).mul
    ((hS1.mul hnormInv).add (hS0.mul hnormInvD1))

private lemma popProfileSubset_eq_zero_left {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β : ℝ} (hαβ : α < β) : popProfileSubset q d V α β α = 0 := by
  have hnorm : (∫ u in α..β, continuumProjHinge α β α u ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr fun u _ ↦ sq _,
      continuum_inner_scaling hαβ ⟨le_rfl, hαβ.le⟩ ⟨le_rfl, hαβ.le⟩, sub_self, zero_div,
      intervalIntegral.integral_congr fun w _ ↦ (sq _).symm,
      continuum_normSq_unit le_rfl zero_le_one]; ring
  rw [popProfileSubset_def, hnorm, Real.sqrt_zero, div_zero]
private lemma popProfileSubset_eq_zero_right {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β : ℝ} (hαβ : α < β) : popProfileSubset q d V α β β = 0 := by
  have hnorm : (∫ u in α..β, continuumProjHinge α β β u ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr fun u _ ↦ sq _,
      continuum_inner_scaling hαβ ⟨hαβ.le, le_rfl⟩ ⟨hαβ.le, le_rfl⟩, div_self (sub_pos.mpr hαβ).ne',
      intervalIntegral.integral_congr fun w _ ↦ (sq _).symm,
      continuum_normSq_unit zero_le_one le_rfl]; ring
  rw [popProfileSubset_def, hnorm, Real.sqrt_zero, div_zero]
private lemma unitGram_flip (p w : ℝ) : unitGram (1 - p) (1 - w) = unitGram p w := by
  rw [unitGram_symm (1 - p) (1 - w)]
  rcases le_total w p with h | h <;>
    [rw [unitGram_def, unitGram_def, max_eq_right (by linarith), max_eq_right (by linarith)];
     rw [unitGram_def, unitGram_def, max_eq_left (by linarith), max_eq_left (by linarith)]] <;> ring
private def unitRatioLeft (p w : ℝ) : ℝ :=
  -(1 - p) ^ 2 * Real.sqrt 3 / 6 * (Real.sqrt w * (2 * w * p + w - 3 * p) / (1 - w) ^ (3 / 2 : ℝ))
private lemma unitRatioLeft_continuousAt {X : Type*} [TopologicalSpace X] {P W : X → ℝ} {z : X}
    (hP : ContinuousAt P z) (hW : ContinuousAt W z) (hW1 : W z < 1) :
    ContinuousAt (fun u ↦ unitRatioLeft (P u) (W u)) z := by
  have h1w : 0 < 1 - W z := sub_pos.mpr hW1
  have hden : ContinuousAt (fun u ↦ (1 - W u) ^ (3 / 2 : ℝ)) z :=
    (continuousAt_const.sub hW).rpow_const (Or.inl h1w.ne')
  have hsw : ContinuousAt (fun u ↦ Real.sqrt (W u)) z := Real.continuous_sqrt.continuousAt.comp hW
  have hfac : ContinuousAt (fun u ↦ -(1 - P u) ^ 2 * Real.sqrt 3 / 6) z := by fun_prop
  have hnum : ContinuousAt (fun u ↦ Real.sqrt (W u) * (2 * W u * P u + W u - 3 * P u)) z := by
    fun_prop
  exact hfac.mul (hnum.div hden (Real.rpow_pos_of_pos h1w _).ne')
private lemma unitRatio_eq_left {p w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hwp : w ≤ p) :
    unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) = unitRatioLeft p w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  rw [unitGram_def, max_eq_right (sub_nonpos.mpr hwp)]
  have hsq : Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) =
      w * Real.sqrt w * (1 - w) ^ (3 / 2 : ℝ) / Real.sqrt 3 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      show w ^ 3 = w ^ 2 * w by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hw0.le, Real.sqrt_eq_rpow (x := (1 - w) ^ 3),
      ← Real.rpow_natCast (1 - w) 3, ← Real.rpow_mul h1w.le]; norm_num
  have hsw : Real.sqrt w ≠ 0 := Real.sqrt_ne_zero'.mpr hw0
  have h1w_ne : (1 - w) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  calc (-w ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6 + 0 ^ 3 / 6) /
        Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3)
      = (-(Real.sqrt w ^ 2) ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6) /
          (Real.sqrt w ^ 2 * Real.sqrt w * (1 - w) ^ (3 / 2 : ℝ) / Real.sqrt 3) := by
        rw [hsq, Real.sq_sqrt hw0.le]; ring
    _ = unitRatioLeft p w := by unfold unitRatioLeft; field_simp
private lemma unitRatio_eq_right {p w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hpw : p ≤ w) :
    unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) = unitRatioLeft (1 - p) (1 - w) := by
  rw [← unitGram_flip p w,
    show w ^ 3 * (1 - w) ^ 3 / 3 = (1 - w) ^ 3 * (1 - (1 - w)) ^ 3 / 3 by ring]
  exact unitRatio_eq_left (sub_pos.mpr hw1) (by linarith) (by linarith)

private lemma continuousOn_rescaled_profile {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {S : Set (ℝ × ℝ)} {pMin : ℝ} (hpMin : 0 < pMin) (hpMin1 : pMin < 1 / 2)
    (hS : ∀ x ∈ S, x.1 < x.2 ∧
      ∀ j ∈ V, (q j - x.1) / (x.2 - x.1) ∈ Set.Icc pMin (1 - pMin)) :
    ContinuousOn
      (fun z : (ℝ × ℝ) × ℝ ↦ popProfileSubset q d V z.1.1 z.1.2 (z.1.1 + z.2 * (z.1.2 - z.1.1)))
      (S ×ˢ Set.Icc 0 1) := by
  intro z hz
  have hlt : z.1.1 < z.1.2 := (hS z.1 hz.1).1
  have hden : 0 < z.1.2 - z.1.1 := sub_pos.mpr hlt
  have hV : ∀ x ∈ S, ∀ j ∈ V, x.1 < q j ∧ q j < x.2 := fun x hx j hj ↦ by
    have hd : 0 < x.2 - x.1 := sub_pos.mpr (hS x hx).1
    have hp := (hS x hx).2 j hj
    exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hd).mp (hpMin.trans_le hp.1)),
      by linarith [(div_lt_one hd).mp (hp.2.trans_lt (by linarith))]⟩
  have hL : ContinuousAt (fun u : (ℝ × ℝ) × ℝ ↦ (u.1.2 - u.1.1) ^ (3 / 2 : ℝ)) z :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl hden.ne')
  have hp_cont : ∀ j, ContinuousAt (fun u : (ℝ × ℝ) × ℝ ↦ (q j - u.1.1) / (u.1.2 - u.1.1)) z :=
    fun _ ↦ ContinuousAt.div (by fun_prop) (by fun_prop) hden.ne'
  rcases eq_or_lt_of_le hz.2.1 with h0 | hw0
  · let gL : (ℝ × ℝ) × ℝ → ℝ := fun u ↦ (u.1.2 - u.1.1) ^ (3 / 2 : ℝ) *
      ∑ j ∈ V, d j * unitRatioLeft ((q j - u.1.1) / (u.1.2 - u.1.1)) u.2
    have hgL : ContinuousAt gL z := hL.mul (continuousAt_finset_sum' V fun j _ ↦
      (unitRatioLeft_continuousAt (hp_cont j) continuousAt_snd (by linarith)).const_mul (d j))
    refine hgL.continuousWithinAt.congr_of_eventuallyEq ?_ (by
      dsimp only [gL]; rw [← h0, zero_mul, add_zero, popProfileSubset_eq_zero_left q d V hlt]
      simp [unitRatioLeft])
    filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds
      (Iio_mem_nhds (by linarith : z.2 < pMin))), self_mem_nhdsWithin] with u hu_lt hu_mem
    have hu_lt' : u.2 < pMin := hu_lt
    have hult : u.1.1 < u.1.2 := (hS u.1 hu_mem.1).1
    rcases eq_or_lt_of_le hu_mem.2.1 with hu0 | hu0
    · dsimp only [gL]; rw [← hu0, zero_mul, add_zero, popProfileSubset_eq_zero_left q d V hult]
      simp [unitRatioLeft]
    · have hu1 : u.2 < 1 := hu_lt'.trans (by linarith)
      rw [popProfileSubset_eq_sum_unit q d V hult ⟨by nlinarith, by nlinarith⟩,
        show (u.1.1 + u.2 * (u.1.2 - u.1.1) - u.1.1) / (u.1.2 - u.1.1) = u.2 by
          field_simp [(sub_pos.mpr hult).ne']; ring]
      dsimp only [gL]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hp := (hS u.1 hu_mem.1).2 j hj
      rw [min_eq_left (hp.2.trans (by linarith)), max_eq_right (hpMin.le.trans hp.1),
        unitRatio_eq_left hu0 hu1 (hu_lt'.le.trans hp.1)]
  · rcases eq_or_lt_of_le hz.2.2 with h1 | hw1
    · let gR : (ℝ × ℝ) × ℝ → ℝ := fun u ↦ (u.1.2 - u.1.1) ^ (3 / 2 : ℝ) *
        ∑ j ∈ V, d j * unitRatioLeft (1 - (q j - u.1.1) / (u.1.2 - u.1.1)) (1 - u.2)
      have hgR : ContinuousAt gR z := hL.mul (continuousAt_finset_sum' V fun j _ ↦
        (unitRatioLeft_continuousAt (continuousAt_const.sub (hp_cont j))
          (continuousAt_const.sub continuousAt_snd)
          (by linarith : (1 : ℝ) - z.2 < 1)).const_mul (d j))
      refine hgR.continuousWithinAt.congr_of_eventuallyEq ?_ (by
        dsimp only [gR]; rw [h1, one_mul, add_sub_cancel, popProfileSubset_eq_zero_right q d V hlt]
        simp [unitRatioLeft])
      filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds
        (Ioi_mem_nhds (by linarith : 1 - pMin < z.2))), self_mem_nhdsWithin] with u hu_gt hu_mem
      have hu_gt' : 1 - pMin < u.2 := hu_gt
      have hult : u.1.1 < u.1.2 := (hS u.1 hu_mem.1).1
      rcases eq_or_lt_of_le hu_mem.2.2 with hu1 | hu1
      · dsimp only [gR]
        rw [hu1, one_mul, add_sub_cancel, popProfileSubset_eq_zero_right q d V hult]
        simp [unitRatioLeft]
      · have hu0 : 0 < u.2 := (by linarith : (0 : ℝ) < 1 - pMin).trans hu_gt'
        rw [popProfileSubset_eq_sum_unit q d V hult ⟨by nlinarith, by nlinarith⟩,
          show (u.1.1 + u.2 * (u.1.2 - u.1.1) - u.1.1) / (u.1.2 - u.1.1) = u.2 by
            field_simp [(sub_pos.mpr hult).ne']; ring]
        dsimp only [gR]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hp := (hS u.1 hu_mem.1).2 j hj
        rw [min_eq_left (hp.2.trans (by linarith)), max_eq_right (hpMin.le.trans hp.1),
          unitRatio_eq_right hu0 hu1 (hp.2.trans hu_gt'.le)]
    · let φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun u ↦ (u.1, u.1.1 + u.2 * (u.1.2 - u.1.1))
      have hcomp : ContinuousAt φ z := by dsimp [φ]; fun_prop
      have hv : (φ z).2 ∈ Set.Ioo (φ z).1.1 (φ z).1.2 :=
        ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith⟩
      refine (((continuousAt_profVal_D1_D2 q d V (p := φ z) hlt hv).1).comp
        hcomp).continuousWithinAt.congr_of_eventuallyEq ?_
        (popProfileSubset_eq_profVal q d V hlt (hV z.1 hz.1) ⟨by nlinarith, by nlinarith⟩)
      have hnhds := continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hw0 hw1)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with u hu_Ioo hu_mem
      have hu01 : u.2 ∈ Set.Ioo (0 : ℝ) 1 := hu_Ioo
      have hult : u.1.1 < u.1.2 := (hS u.1 hu_mem.1).1
      exact popProfileSubset_eq_profVal q d V hult (hV u.1 hu_mem.1)
        ⟨by nlinarith [hu01.1], by nlinarith [hu01.2]⟩

private lemma eventually_finset_forall {ι X : Type*} {l : Filter X} (s : Finset ι)
    {P : ι → X → Prop} (h : ∀ i ∈ s, ∀ᶠ x in l, P i x) : ∀ᶠ x in l, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi ↦ by simp at hi
  | insert i s hi ih =>
      filter_upwards [h i (Finset.mem_insert_self i s),
        ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)] with x hxi hxs j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs <;> [exact hxi; exact hxs j hjs]

/-- Joint continuity of $(\alpha, \beta, v) \mapsto \bar D_{\alpha\beta}[V](v)$ at any interior
configuration with $\alpha < v < \beta$ and all kinks of $V$ strictly inside $(\alpha, \beta)$. -/
theorem popProfileSubset_continuousAt_triple {N : ℕ} (q d : Fin N → ℝ) (V : Finset (Fin N))
    {α β v : ℝ} (hαβ : α < β) (hV : ∀ j ∈ V, α < q j ∧ q j < β) (hv : v ∈ Set.Ioo α β) :
    ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦ popProfileSubset q d V p.1.1 p.1.2 p.2) ((α, β), v) := by
  have hc1 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ((α, β), v) := by fun_prop
  have hc2 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) ((α, β), v) := by fun_prop
  have hc3 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦ p.2) ((α, β), v) := by fun_prop
  have hev1 : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((α, β), v), p.1.1 < p.2 := by
    filter_upwards [(hc3.sub hc1).eventually (Ioi_mem_nhds (sub_pos.mpr hv.1))] with p hp
    dsimp at hp; linarith
  have hev2 : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((α, β), v), p.2 < p.1.2 := by
    filter_upwards [(hc2.sub hc3).eventually (Ioi_mem_nhds (sub_pos.mpr hv.2))] with p hp
    dsimp at hp; linarith
  have hevV : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((α, β), v), ∀ j ∈ V, p.1.1 < q j ∧ q j < p.1.2 :=
    eventually_finset_forall V fun j hj ↦ by
      filter_upwards [hc1.eventually (Iio_mem_nhds (hV j hj).1),
        hc2.eventually (Ioi_mem_nhds (hV j hj).2)] with p hp1 hp2; exact ⟨hp1, hp2⟩
  refine (continuousAt_profVal_D1_D2 q d V (p := ((α, β), v)) hαβ hv).1.congr ?_
  filter_upwards [hev1, hev2, hevV] with p hp1 hp2 hpV
  exact (popProfileSubset_eq_profVal q d V (hp1.trans hp2) hpV ⟨hp1, hp2⟩).symm

private lemma deriv_deriv_abs_popProfileSubset_eq {N : ℕ} (q d : Fin N → ℝ)
    (V : Finset (Fin N)) {α β c : ℝ} (hαβ : α < β) (hV : ∀ j ∈ V, α < q j ∧ q j < β)
    (hc : c ∈ Set.Ioo α β) (hpos : 0 < |popProfileSubset q d V α β c|) :
    let sgn : ℝ := if 0 < popProfileSubset q d V α β c then 1 else -1
    sgn * profVal q d V α β c = |popProfileSubset q d V α β c| ∧
      HasDerivAt (fun v ↦ |popProfileSubset q d V α β v|) (sgn * profD1 q d V α β c) c ∧
      deriv (deriv (fun v ↦ |popProfileSubset q d V α β v|)) c = sgn * profD2 q d V α β c := by
  intro sgn
  have hsgn_val : sgn * profVal q d V α β c = |popProfileSubset q d V α β c| := by
    rw [← popProfileSubset_eq_profVal q d V hαβ hV hc]; dsimp [sgn]
    split_ifs with hp <;>
      [rw [one_mul, abs_of_pos hp]; rw [neg_one_mul, abs_of_nonpos (not_lt.mp hp)]]
  have hcont_v : ContinuousAt (fun v ↦ sgn * profVal q d V α β v) c :=
    ((continuousAt_profVal_D1_D2 q d V (p := ((α, β), c)) hαβ hc).1.comp
      (continuousAt_const.prodMk continuousAt_id)).const_mul sgn
  have hev_prop : ∀ᶠ v in 𝓝 c,
      v ∈ Set.Ioo α β ∧ |popProfileSubset q d V α β v| = sgn * profVal q d V α β v := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2,
      hcont_v.eventually (Ioi_mem_nhds (hsgn_val.symm ▸ hpos))] with v hv hvp
    have habs_sgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    refine ⟨hv, ?_⟩
    rw [popProfileSubset_eq_profVal q d V hαβ hV hv, ← one_mul |profVal q d V α β v|,
      ← habs_sgn, ← abs_mul, abs_of_pos hvp]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev_prop
  have hd1_c : HasDerivAt (fun v ↦ |popProfileSubset q d V α β v|)
      (sgn * profD1 q d V α β c) c :=
    ((hasDerivAt_profVal q d V hαβ hc).const_mul sgn).congr_of_eventuallyEq
      (by filter_upwards [Metric.ball_mem_nhds c hε] with y hy; exact (hball hy).2)
  have hderiv_ev : deriv (fun v ↦ |popProfileSubset q d V α β v|) =ᶠ[𝓝 c]
      fun x ↦ sgn * profD1 q d V α β x := by
    filter_upwards [Metric.ball_mem_nhds c hε] with x hx
    exact (((hasDerivAt_profVal q d V hαβ (hball hx).1).const_mul sgn).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact (hball hy).2)).deriv
  exact ⟨hsgn_val, hd1_c,
    (((hasDerivAt_profD1 q d V hαβ hc).const_mul sgn).congr_of_eventuallyEq hderiv_ev).deriv⟩

/-- Strict negative second derivative $\partial_v^2 |\bar D_{\alpha\beta}[\{j\}]|(q_j) < 0$
of a singleton absolute population profile at its kink location $q_j \in (\alpha, \beta)$. -/
theorem deriv_deriv_abs_popProfileSubset_singleton_neg {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) {j : Fin N} (hqj : q j ∈ Set.Ioo α β) (hdj : d j ≠ 0) :
    deriv (deriv (fun v ↦ |popProfileSubset q d {j} α β v|)) (q j) < 0 := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hV : ∀ i ∈ ({j} : Finset (Fin N)), α < q i ∧ q i < β :=
    fun i hi ↦ Finset.mem_singleton.mp hi ▸ hqj
  set p : ℝ := (q j - α) / (β - α)
  have hp0 : 0 < p := div_pos (sub_pos.mpr hqj.1) hden
  have hp1 : p < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hqj.2 α)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set s : ℝ := p * (1 - p)
  have hs : 0 < s := mul_pos hp0 h1p
  have hg0 : unitGram p p = p ^ 3 * (1 - p) ^ 3 / 3 := by
    rw [unitGram_def, sub_self, max_self]; ring
  have hg1 : unitGramD1 p p = -p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) / 2 := by
    rw [unitGramD1, sub_self, max_self]; ring
  have hg2 : unitGramD2 p p = -2 * p ^ 2 * (1 - p) ^ 2 := by
    rw [unitGramD2, sub_self, max_self]; ring
  have hn0_pos : 0 < normInv p := by
    rw [normInv]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hs _)
  have hfac_pos : 0 < (β - α) ^ (3 / 2 : ℝ) * ((p ^ 3 * (1 - p) ^ 3 / 3) * normInv p) :=
    mul_pos (Real.rpow_pos_of_pos hden _) (mul_pos (by positivity) hn0_pos)
  have hval_eq : popProfileSubset q d {j} α β (q j) =
      d j * ((β - α) ^ (3 / 2 : ℝ) * ((p ^ 3 * (1 - p) ^ 3 / 3) * normInv p)) := by
    rw [popProfileSubset_eq_profVal q d {j} hαβ hV hqj, profVal, profSum0,
      Finset.sum_singleton, show (q j - α) / (β - α) = p from rfl, hg0]; ring
  have hpos : 0 < |popProfileSubset q d {j} α β (q j)| :=
    abs_pos.mpr (hval_eq ▸ mul_ne_zero hdj hfac_pos.ne')
  rw [(deriv_deriv_abs_popProfileSubset_eq q d {j} hαβ hV hqj hpos).2.2]
  set sgn : ℝ := if 0 < popProfileSubset q d {j} α β (q j) then 1 else -1
  have hsgn_dj : sgn * d j = |d j| := by
    dsimp [sgn]; rw [hval_eq]; split_ifs with hp
    · rw [one_mul, abs_of_pos (pos_of_mul_pos_left hp hfac_pos.le)]
    · rw [neg_one_mul, abs_of_nonpos
        (by by_contra hgt; exact hp (mul_pos (not_le.mp hgt) hfac_pos))]
  have hs3 : s ^ (-(3 / 2 : ℝ)) = s ^ 2 * s ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]; norm_num
  have hs5 : s ^ (-(5 / 2 : ℝ)) = s * s ^ (-(7 / 2 : ℝ)) := by
    conv_lhs => rw [show -(5 / 2 : ℝ) = 1 + -(7 / 2 : ℝ) by norm_num]
    rw [Real.rpow_add hs, Real.rpow_one]
  have hD2_eq : sgn * profD2 q d {j} α β (q j) =
      |d j| * (β - α) ^ (-(1 / 2 : ℝ)) *
        (-(Real.sqrt 3 / 4) * p ^ 3 * (1 - p) ^ 3 * s ^ (-(7 / 2 : ℝ))) := by
    rw [profD2, profSum0, profSum1, profSum2, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, show (q j - α) / (β - α) = p from rfl]
    calc sgn * ((β - α) ^ (-(1 / 2 : ℝ)) *
          (d j * unitGramD2 p p * normInv p + 2 * (d j * unitGramD1 p p) * normInvD1 p +
            d j * unitGram p p * normInvD2 p))
        = (sgn * d j) * (β - α) ^ (-(1 / 2 : ℝ)) *
            (unitGramD2 p p * normInv p + 2 * unitGramD1 p p * normInvD1 p +
              unitGram p p * normInvD2 p) := by ring
      _ = |d j| * (β - α) ^ (-(1 / 2 : ℝ)) *
            (-(Real.sqrt 3 / 4) * p ^ 3 * (1 - p) ^ 3 * s ^ (-(7 / 2 : ℝ))) := by
          rw [hsgn_dj, hg0, hg1, hg2, normInv, normInvD1, normInvD2,
            show p * (1 - p) = s from rfl, hs3, hs5]; dsimp [s]; ring
  rw [hD2_eq]
  have hpos_r : 0 < (Real.sqrt 3 / 4) * p ^ 3 * (1 - p) ^ 3 * s ^ (-(7 / 2 : ℝ)) :=
    mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hp0 3)) (pow_pos h1p 3))
      (Real.rpow_pos_of_pos hs _)
  exact mul_neg_of_pos_of_neg (mul_pos (abs_pos.mpr hdj) (Real.rpow_pos_of_pos hden _))
    (by linarith)

/-- Strict negative second derivative $\partial_v^2 |\bar D_{\alpha\beta}|(q_j) < 0$ when
$V(\alpha, \beta) = \{j\}$ and $d_j \ne 0$. -/
theorem deriv_deriv_abs_popProfile_singleton_neg {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) {j : Fin N} (hV : popLiveKinks q α β = {j}) (hdj : d j ≠ 0) :
    deriv (deriv (fun v ↦ |popProfile q d α β v|)) (q j) < 0 := by
  rw [show (fun v ↦ |popProfile q d α β v|) = fun v ↦ |popProfileSubset q d {j} α β v| from
    funext fun v ↦ by rw [popProfile_def, hV]]
  exact deriv_deriv_abs_popProfileSubset_singleton_neg hαβ
    (mem_popLiveKinks.mp (hV ▸ Finset.mem_singleton_self j)) hdj

private lemma mvt_on_sub_Icc {f f' : ℝ → ℝ} {u₁ u₂ x y : ℝ}
    (hf : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt f (f' t) t)
    (hx : x ∈ Set.Icc u₁ u₂) (hy : y ∈ Set.Icc u₁ u₂) (hxy : x < y) :
    ∃ ξ ∈ Set.Ioo x y, f y - f x = f' ξ * (y - x) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun t ht ↦ (hf t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']⟩
private lemma deriv_strictAnti_step_on_Icc {F' F'' : ℝ → ℝ} {u₁ u₂ μ : ℝ}
    (hd2 : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt F' (F'' t) t)
    (hcurv : ∀ t ∈ Set.Icc u₁ u₂, F'' t ≤ -μ)
    {x y : ℝ} (hx : x ∈ Set.Icc u₁ u₂) (hy : y ∈ Set.Icc u₁ u₂) (hxy : x < y) :
    F' y - F' x ≤ -μ * (y - x) := by
  obtain ⟨ξ, hξ, hdiff⟩ := mvt_on_sub_Icc hd2 hx hy hxy
  nlinarith [hcurv ξ ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩, sub_pos.mpr hxy]
private lemma deriv_inv_lip_on_Icc {F' F'' : ℝ → ℝ} {u₁ u₂ μ : ℝ}
    (hd2 : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt F' (F'' t) t)
    (hcurv : ∀ t ∈ Set.Icc u₁ u₂, F'' t ≤ -μ)
    (x y : ℝ) (hx : x ∈ Set.Icc u₁ u₂) (hy : y ∈ Set.Icc u₁ u₂) : μ * |x - y| ≤ |F' x - F' y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_of_neg (sub_neg.mpr hxy)]
    exact (by linarith [deriv_strictAnti_step_on_Icc hd2 hcurv hx hy hxy] :
      μ * -(x - y) ≤ F' x - F' y).trans (le_abs_self _)
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact (by linarith [deriv_strictAnti_step_on_Icc hd2 hcurv hy hx hyx] :
      μ * (x - y) ≤ F' y - F' x).trans ((le_abs_self _).trans (by rw [abs_sub_comm]))
private lemma quadratic_deficit_of_deriv2_le {F F' F'' : ℝ → ℝ} {u₁ u₂ x₀ μ : ℝ}
    (hd1 : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt F (F' t) t)
    (hd2 : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt F' (F'' t) t)
    (hx₀ : x₀ ∈ Set.Icc u₁ u₂) (h0 : F' x₀ = 0) (hcurv : ∀ t ∈ Set.Icc u₁ u₂, F'' t ≤ -μ) :
    ∀ v ∈ Set.Icc u₁ u₂, (μ / 2) * (v - x₀) ^ 2 ≤ F x₀ - F v := by
  let G : ℝ → ℝ := fun t ↦ F x₀ - F t - (μ / 2) * (t - x₀) ^ 2
  let G' : ℝ → ℝ := fun t ↦ -F' t - μ * (t - x₀)
  let G'' : ℝ → ℝ := fun t ↦ -F'' t - μ
  have hG1 : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt G (G' t) t := fun t ht ↦
    (((hasDerivAt_const t (F x₀)).fun_sub (hd1 t ht)).fun_sub
      ((hasDerivAt_comp' ((hasDerivAt_id' t).sub_const x₀)
        (hasDerivAt_pow 2 (t - x₀))).const_mul (μ / 2))).congr_deriv (by dsimp [G']; ring)
  have hG2 : ∀ t ∈ Set.Icc u₁ u₂, HasDerivAt G' (G'' t) t := fun t ht ↦
    ((hd2 t ht).neg.fun_sub (((hasDerivAt_id' t).sub_const x₀).const_mul μ)).congr_deriv
      (by dsimp [G'']; ring)
  have hGx₀ : G x₀ = 0 := by simp [G]
  have hG'x₀ : G' x₀ = 0 := by simp [G', h0]
  intro v hv
  suffices hG_nn : 0 ≤ G v by dsimp [G] at hG_nn; linarith
  rcases lt_trichotomy v x₀ with hvx | rfl | hxv
  · obtain ⟨η, hη, heqG⟩ := mvt_on_sub_Icc hG1 hv hx₀ hvx
    obtain ⟨ξ, hξ, heqG'⟩ := mvt_on_sub_Icc hG2 ⟨hv.1.trans hη.1.le, hη.2.le.trans hx₀.2⟩ hx₀ hη.2
    have hG''ξ : 0 ≤ G'' ξ := by
      dsimp [G'']; linarith [hcurv ξ ⟨hv.1.trans (hη.1.le.trans hξ.1.le), hξ.2.le.trans hx₀.2⟩]
    have hG'η : G' η ≤ 0 := by nlinarith [sub_pos.mpr hη.2, hG'x₀]
    nlinarith [sub_pos.mpr hvx, hGx₀]
  · exact hGx₀.ge
  · obtain ⟨η, hη, heqG⟩ := mvt_on_sub_Icc hG1 hx₀ hv hxv
    obtain ⟨ξ, hξ, heqG'⟩ := mvt_on_sub_Icc hG2 hx₀ ⟨hx₀.1.trans hη.1.le, hη.2.le.trans hv.2⟩ hη.1
    have hG''ξ : 0 ≤ G'' ξ := by
      dsimp [G'']; linarith [hcurv ξ ⟨hx₀.1.trans hξ.1.le, hξ.2.le.trans (hη.2.le.trans hv.2)⟩]
    have hG'η : 0 ≤ G' η := by nlinarith [sub_pos.mpr hη.1, hG'x₀]
    nlinarith [sub_pos.mpr hxv, hGx₀]

private lemma dist_triple_lt {α' β' v α β c r : ℝ}
    (h1 : |α' - α| < r) (h2 : |β' - β| < r) (h3 : |v - c| < r) :
    dist ((α', β'), v) ((α, β), c) < r := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (max_lt h1 h2) h3
private lemma dist_triple_same_snd_lt {α' β' α β w r : ℝ}
    (h : |α' - α| + |β' - β| < r) : dist ((α', β'), w) ((α, β), w) < r := by
  have hr : 0 < r := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans_lt h
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
  exact max_lt (max_lt (by linarith [abs_nonneg (β' - β)]) (by linarith [abs_nonneg (α' - α)])) hr
private lemma exists_pos_le₅ {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄) (h₅ : 0 < a₅) :
    ∃ x > 0, x ≤ a₁ ∧ x ≤ a₂ ∧ x ≤ a₃ ∧ x ≤ a₄ ∧ x ≤ a₅ :=
  let m₁ := min a₁ (min a₂ a₃); let m₂ := min a₄ a₅
  ⟨min m₁ m₂, lt_min (lt_min h₁ (lt_min h₂ h₃)) (lt_min h₄ h₅),
    (min_le_left _ _).trans (min_le_left _ _),
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

private lemma popProfileSubset_local_box {N : ℕ} {q d : Fin N → ℝ} {α β c Λ sgn μ : ℝ}
    (hαβ : α < β) (V : Finset (Fin N)) (hV : ∀ j ∈ V, α < q j ∧ q j < β)
    (hc : c ∈ Set.Ioo α β) (hΛ : 0 < Λ) (habs_sgn : |sgn| = 1)
    (hsgn_val : sgn * profVal q d V α β c = Λ) (hμ : 0 < μ)
    (hD2_eq : sgn * profD2 q d V α β c = -2 * μ) :
    ∃ δ > 0, ∃ r > 0,
      4 * r ≤ min (c - α) (β - c) ∧ 8 * δ ≤ min (c - α) (β - c) ∧ 8 * δ ≤ β - α ∧
      (∀ x ∈ Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ),
        x.1 < x.2 ∧ (∀ j ∈ V, x.1 < q j ∧ q j < x.2) ∧
        ∀ v ∈ Set.Icc (c - r) (c + r),
          v ∈ Set.Ioo x.1 x.2 ∧ (3 / 4) * Λ < sgn * profVal q d V x.1 x.2 v ∧
          |popProfileSubset q d V x.1 x.2 v| = sgn * profVal q d V x.1 x.2 v ∧
          sgn * profD2 q d V x.1 x.2 v ≤ -μ) ∧
      ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦
        |popProfileSubset q d V z.1.1 z.1.2 (z.1.1 + z.2 * (z.1.2 - z.1.1))|)
        ((Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ)) ×ˢ Set.Icc 0 1) := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hcont_all := continuousAt_profVal_D1_D2 q d V (p := ((α, β), c)) hαβ hc
  obtain ⟨r₁, hr₁, hball_val⟩ := Metric.continuousAt_iff.mp
    (hcont_all.1.const_mul sgn) ((1 / 4) * Λ) (by positivity)
  obtain ⟨r₂, hr₂, hball_D2⟩ := Metric.continuousAt_iff.mp (hcont_all.2.2.const_mul sgn) μ hμ
  obtain ⟨r₀, hr₀, hr₀_1, hr₀_2⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧ r₀ ≤ r₂ :=
    ⟨min r₁ r₂, lt_min hr₁ hr₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨gapV, hgapV_pos, hgapV_le⟩ : ∃ gapV > 0, ∀ j ∈ V, gapV ≤ q j - α ∧ gapV ≤ β - q j := by
    by_cases hVne : V.Nonempty
    · refine ⟨V.inf' hVne (fun j ↦ min (q j - α) (β - q j)), (Finset.lt_inf'_iff _).mpr fun j hj ↦
          lt_min (sub_pos.mpr (hV j hj).1) (sub_pos.mpr (hV j hj).2), fun j hj ↦ ?_⟩
      have hle := Finset.inf'_le (fun i ↦ min (q i - α) (β - q i)) hj
      exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
    · exact ⟨β - α, hden, fun j hj ↦ absurd ⟨j, hj⟩ hVne⟩
  have hm_c : 0 < min (c - α) (β - c) := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
  obtain ⟨r, hr, hr_lt_r₀, hr_mc⟩ : ∃ r > 0, r < r₀ ∧ 4 * r ≤ min (c - α) (β - c) :=
    ⟨min (r₀ / 2) (min (c - α) (β - c) / 4), lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hr₀),
      by linarith [min_le_right (r₀ / 2) (min (c - α) (β - c) / 4)]⟩
  obtain ⟨δ, hδ, hδ_r₀, hδ_g3, hδ_mc8, hδ_l8, _⟩ := exists_pos_le₅ (half_pos hr₀)
    (div_pos hgapV_pos (by norm_num : (0 : ℝ) < 3)) (div_pos hm_c (by norm_num : (0 : ℝ) < 8))
    (div_pos hden (by norm_num : (0 : ℝ) < 8)) zero_lt_one
  have hδ_lt_r₀ : δ < r₀ := hδ_r₀.trans_lt (half_lt_self hr₀)
  have hδ_gap : 3 * δ ≤ gapV := by linarith
  have hδ_mc : 8 * δ ≤ min (c - α) (β - c) := by linarith
  have hδ_len : 8 * δ ≤ β - α := by linarith
  have hmc_L : min (c - α) (β - c) ≤ c - α := min_le_left _ _
  have hmc_R : min (c - α) (β - c) ≤ β - c := min_le_right _ _
  refine ⟨δ, hδ, r, hr, hr_mc, hδ_mc, hδ_len, fun x hx ↦ ?_, ?_⟩
  · have hlt_x : x.1 < x.2 := by linarith [hx.1.2, hx.2.1]
    have hxV : ∀ j ∈ V, x.1 < q j ∧ q j < x.2 := fun j hj ↦
      ⟨by linarith [hx.1.2, (hgapV_le j hj).1], by linarith [hx.2.1, (hgapV_le j hj).2]⟩
    refine ⟨hlt_x, hxV, fun v hv ↦ ?_⟩
    have hv_Ioo : v ∈ Set.Ioo x.1 x.2 := ⟨by linarith [hx.1.2, hv.1], by linarith [hx.2.1, hv.2]⟩
    have hd_lt : dist ((x.1, x.2), v) ((α, β), c) < r₀ :=
      dist_triple_lt (abs_lt.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
        (abs_lt.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
        (abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    have hval_near := hball_val (hd_lt.trans_le hr₀_1); rw [Real.dist_eq, hsgn_val] at hval_near
    have hval_gt : (3 / 4) * Λ < sgn * profVal q d V x.1 x.2 v := by
      linarith [(abs_lt.mp hval_near).1]
    have hD2_near := hball_D2 (hd_lt.trans_le hr₀_2); rw [Real.dist_eq, hD2_eq] at hD2_near
    have habs_eq : |popProfileSubset q d V x.1 x.2 v| = sgn * profVal q d V x.1 x.2 v := by
      rw [popProfileSubset_eq_profVal q d V hlt_x hxV hv_Ioo,
        ← one_mul |profVal q d V x.1 x.2 v|, ← habs_sgn, ← abs_mul, abs_of_pos (by linarith)]
    exact ⟨hv_Ioo, hval_gt, habs_eq, by linarith [(abs_lt.mp hD2_near).2]⟩
  · obtain ⟨pMin, hpMin, hpMin1, hpMin_le⟩ :
        ∃ pMin > 0, pMin < 1 / 2 ∧ pMin ≤ ((2 / 3) * gapV) / ((5 / 4) * (β - α)) :=
      ⟨min (1 / 4) (((2 / 3) * gapV) / ((5 / 4) * (β - α))),
        lt_min (by norm_num) (div_pos (by linarith only [hgapV_pos]) (by linarith only [hden])),
        (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩
    refine (continuousOn_rescaled_profile q d V hpMin hpMin1 fun x hx ↦ ?_).abs
    have hx_den : 0 < x.2 - x.1 := by linarith [hx.1.2, hx.2.1]
    have hx_hi : x.2 - x.1 ≤ (5 / 4) * (β - α) := by linarith [hx.1.1, hx.2.2]
    refine ⟨sub_pos.mp hx_den, fun j hj ↦ ?_⟩
    obtain ⟨hj1, hj2⟩ := hgapV_le j hj
    have hq1 : (2 / 3) * gapV ≤ q j - x.1 := by linarith [hx.1.2]
    have hq2 : (2 / 3) * gapV ≤ x.2 - q j := by linarith [hx.2.1]
    have hlo : pMin ≤ (q j - x.1) / (x.2 - x.1) :=
      hpMin_le.trans ((div_le_div_of_nonneg_right hq1 (by linarith only [hden])).trans
        (div_le_div_of_nonneg_left (by linarith only [hq1, hgapV_pos]) hx_den hx_hi))
    have hhi : pMin ≤ 1 - (q j - x.1) / (x.2 - x.1) := by
      rw [show 1 - (q j - x.1) / (x.2 - x.1) = (x.2 - q j) / (x.2 - x.1) by
        field_simp [hx_den.ne']; ring]
      exact hpMin_le.trans ((div_le_div_of_nonneg_right hq2 (by linarith only [hden])).trans
        (div_le_div_of_nonneg_left (by linarith only [hq2, hgapV_pos]) hx_den hx_hi))
    exact ⟨hlo, by linarith⟩

private lemma interp_sub_lt {α β α' β' w v s : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hv : α' + w * (β' - α') = v) (hpert : |α' - α| + |β' - β| < s) :
    |(α + w * (β - α)) - v| < s := by
  calc |(α + w * (β - α)) - v|
      ≤ |(1 - w) * (α - α')| + |w * (β - β')| :=
        (show (α + w * (β - α)) - v = (1 - w) * (α - α') + w * (β - β') by linarith) ▸
          abs_add_le _ _
    _ = (1 - w) * |α' - α| + w * |β' - β| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1.le),
          abs_of_nonneg hw0.le, abs_sub_comm α α', abs_sub_comm β β']
    _ < s := (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
        (mul_le_of_le_one_left (abs_nonneg _) hw1.le)).trans_lt hpert
private lemma margin_pert_bound {α β c α' β' c' C_L ς₀ : ℝ} (hden : 0 < β - α)
    (hc : c ∈ Set.Ioo α β) (hCL : 0 < C_L) (hpert : |α' - α| + |β' - β| < ς₀)
    (hdrift : |c' - c| ≤ C_L * (|α' - α| + |β' - β|))
    (hς_mc : 4 * (C_L + 1) * ς₀ ≤ min (c - α) (β - c)) (hς_len : ς₀ ≤ (β - α) / 2) :
    (1 / 2) * (min (c - α) (β - c) / (β - α)) * (β' - α') ≤ min (c' - α') (β' - c') := by
  have hm_pos : 0 < min (c - α) (β - c) := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
  have h1 : (C_L + 1) * (|α' - α| + |β' - β|) ≤ (C_L + 1) * ς₀ :=
    mul_le_mul_of_nonneg_left hpert.le (by positivity)
  have hL : (3 / 4) * min (c - α) (β - c) ≤ c' - α' := by
    have : |c' - c| + |α' - α| ≤ (C_L + 1) * (|α' - α| + |β' - β|) := by
      linarith [abs_nonneg (β' - β)]
    linarith [min_le_left (c - α) (β - c), neg_abs_le (c' - c), le_abs_self (α' - α)]
  have hR : (3 / 4) * min (c - α) (β - c) ≤ β' - c' := by
    have : |c' - c| + |β' - β| ≤ (C_L + 1) * (|α' - α| + |β' - β|) := by
      linarith [abs_nonneg (α' - α)]
    linarith [min_le_right (c - α) (β - c), le_abs_self (c' - c), neg_abs_le (β' - β)]
  have hlen : β' - α' ≤ (3 / 2) * (β - α) := by
    linarith [le_abs_self (β' - β), neg_abs_le (α' - α), hpert.trans_le hς_len]
  have hlhs : (1 / 2) * (min (c - α) (β - c) / (β - α)) * (β' - α') ≤
      (3 / 4) * min (c - α) (β - c) :=
    (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by field_simp [hden.ne']; ring)
  exact le_min (hlhs.trans hL) (hlhs.trans hR)

/-- Single-window consequences of non-degeneracy: at a window $(\alpha, \beta)$ with fixed
live-kink subset $V$ whose absolute population profile has a unique maximizer $c \in (\alpha,
\beta)$ with strictly negative second derivative, the profile has a global quadratic deficit on
$(\alpha, \beta)$, and every sufficiently close perturbed window $(\alpha', \beta')$ admits a
unique maximizer $c' \in (\alpha', \beta')$ with Lipschitz drift, half-amplitude lower bound,
quadratic deficit, and half relative margin. -/
theorem popProfileSubset_conseq {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ} (hαβ : α < β)
    (V : Finset (Fin N)) (hV : ∀ j ∈ V, α < q j ∧ q j < β) {c : ℝ} (hc : c ∈ Set.Ioo α β)
    (hmax : ∀ v ∈ Set.Ioo α β, |popProfileSubset q d V α β v| ≤ |popProfileSubset q d V α β c|)
    (huniq : ∀ v ∈ Set.Ioo α β, |popProfileSubset q d V α β v| = |popProfileSubset q d V α β c| →
      v = c)
    (hpos : 0 < |popProfileSubset q d V α β c|)
    (hneg2 : deriv (deriv (fun v ↦ |popProfileSubset q d V α β v|)) c < 0) :
    ∃ ϰ > 0, ∃ ς₀ > 0, ∃ C_L > 0,
      (∀ v ∈ Set.Ioo α β,
        ϰ * (v - c) ^ 2 ≤ |popProfileSubset q d V α β c| - |popProfileSubset q d V α β v|) ∧
      (∀ α' β' : ℝ, |α' - α| + |β' - β| < ς₀ →
        α' < β' ∧ (∀ j ∈ V, α' < q j ∧ q j < β') ∧
        ∃ c' ∈ Set.Ioo α' β',
          (∀ v ∈ Set.Ioo α' β', |popProfileSubset q d V α' β' v| ≤
            |popProfileSubset q d V α' β' c'|) ∧
          (∀ v ∈ Set.Ioo α' β',
            |popProfileSubset q d V α' β' v| = |popProfileSubset q d V α' β' c'| → v = c') ∧
          |c' - c| ≤ C_L * (|α' - α| + |β' - β|) ∧
          (1 / 2) * |popProfileSubset q d V α β c| ≤ |popProfileSubset q d V α' β' c'| ∧
          (∀ v ∈ Set.Ioo α' β', (1 / 2) * ϰ * (v - c') ^ 2 ≤
            |popProfileSubset q d V α' β' c'| - |popProfileSubset q d V α' β' v|) ∧
          (1 / 2) * (min (c - α) (β - c) / (β - α)) * (β' - α') ≤ min (c' - α') (β' - c')) := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ, Λ = |popProfileSubset q d V α β c| := ⟨_, rfl⟩
  have hΛ : 0 < Λ := hΛ_def ▸ hpos
  obtain ⟨sgn, hsgn_def⟩ : ∃ sgn : ℝ, sgn = if 0 < popProfileSubset q d V α β c then 1 else -1 :=
    ⟨_, rfl⟩
  have habs_sgn : |sgn| = 1 := by rw [hsgn_def]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rw [hsgn_def]; split_ifs <;> norm_num
  obtain ⟨hsgn_val0, hd1_c0, hderiv2_c0⟩ :=
    deriv_deriv_abs_popProfileSubset_eq q d V hαβ hV hc hpos
  have hsgn_val : sgn * profVal q d V α β c = Λ := by rw [hsgn_def, hΛ_def]; exact hsgn_val0
  have hD1_zero : sgn * profD1 q d V α β c = 0 := by
    have hloc : IsLocalMax (fun v ↦ |popProfileSubset q d V α β v|) c := by
      filter_upwards [Ioo_mem_nhds hc.1 hc.2] with v hv; exact hmax v hv
    rw [hsgn_def]; exact hloc.hasDerivAt_eq_zero hd1_c0
  have hD2_neg : sgn * profD2 q d V α β c < 0 := by rw [hsgn_def, ← hderiv2_c0]; exact hneg2
  obtain ⟨μ, hμ, hD2_eq⟩ : ∃ μ > 0, sgn * profD2 q d V α β c = -2 * μ :=
    ⟨-(sgn * profD2 q d V α β c) / 2, by linarith only [hD2_neg], by ring⟩
  obtain ⟨δ, hδ, r, hr, hr_mc, hδ_mc, hδ_len, hbox, hΨ_cont⟩ :=
    popProfileSubset_local_box hαβ V hV hc hΛ habs_sgn hsgn_val hμ hD2_eq
  have hαβ_S : (α, β) ∈ Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ) :=
    ⟨⟨by linarith only [hδ], by linarith only [hδ]⟩, ⟨by linarith only [hδ], by linarith only [hδ]⟩⟩
  have hd2_a : ∀ t ∈ Set.Icc (c - r) (c + r),
      HasDerivAt (fun s ↦ sgn * profD1 q d V α β s) (sgn * profD2 q d V α β t) t :=
    fun t ht ↦ (hasDerivAt_profD1 q d V hαβ ((hbox (α, β) hαβ_S).2.2 t ht).1).const_mul sgn
  have hcurv_a : ∀ t ∈ Set.Icc (c - r) (c + r), sgn * profD2 q d V α β t ≤ -μ :=
    fun t ht ↦ ((hbox (α, β) hαβ_S).2.2 t ht).2.2.2
  obtain ⟨ϰ₁, hϰ₁, hϰ₁_μ, hpart_a⟩ : ∃ ϰ₁ > 0, ϰ₁ ≤ μ / 2 ∧
      ∀ v ∈ Set.Ioo α β, ϰ₁ * (v - c) ^ 2 ≤ Λ - |popProfileSubset q d V α β v| := by
    have hd1_a : ∀ t ∈ Set.Icc (c - r) (c + r),
        HasDerivAt (fun s ↦ sgn * profVal q d V α β s) (sgn * profD1 q d V α β t) t :=
      fun t ht ↦ (hasDerivAt_profVal q d V hαβ ((hbox (α, β) hαβ_S).2.2 t ht).1).const_mul sgn
    have hquad_loc : ∀ v ∈ Set.Icc (c - r) (c + r),
        (μ / 2) * (v - c) ^ 2 ≤ Λ - |popProfileSubset q d V α β v| := fun v hv ↦ by
      have hq := quadratic_deficit_of_deriv2_le hd1_a hd2_a
        ⟨by linarith only [hr], by linarith only [hr]⟩ hD1_zero hcurv_a v hv
      rw [hsgn_val, ← ((hbox (α, β) hαβ_S).2.2 v hv).2.2.1] at hq; exact hq
    have hK_compact : IsCompact {v ∈ Set.Icc α β | r ≤ |v - c|} :=
      isCompact_Icc.inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    have hα_K : α ∈ {v ∈ Set.Icc α β | r ≤ |v - c|} := ⟨⟨le_rfl, hαβ.le⟩, by
      rw [abs_of_neg (sub_neg.mpr hc.1)]; linarith only [hr_mc, hr, min_le_left (c - α) (β - c)]⟩
    have hcont_Icc : ContinuousOn (fun v ↦ Λ - |popProfileSubset q d V α β v|) (Set.Icc α β) := by
      let φ : ℝ → (ℝ × ℝ) × ℝ := fun v ↦ ((α, β), (v - α) / (β - α))
      have hφ : ContinuousOn φ (Set.Icc α β) := by dsimp [φ]; fun_prop
      have hmaps : Set.MapsTo φ (Set.Icc α β)
          ((Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ)) ×ˢ Set.Icc 0 1) :=
        fun v hv ↦ ⟨hαβ_S, div_nonneg (sub_nonneg.mpr hv.1) hden.le,
          (div_le_one hden).mpr (sub_le_sub_right hv.2 α)⟩
      refine continuousOn_const.sub ((hΨ_cont.comp hφ hmaps).congr fun v _ ↦ ?_)
      dsimp only [Function.comp_apply, φ]
      rw [show α + (v - α) / (β - α) * (β - α) = v by field_simp [hden.ne']; ring]
    obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
      hK_compact.exists_isMinOn ⟨α, hα_K⟩ (hcont_Icc.mono fun _ h ↦ h.1)
    have hm_pos : 0 < Λ - |popProfileSubset q d V α β v_min| := by
      rcases eq_or_lt_of_le hv_min_mem.1.1 with hvL | hvL
      · rw [← hvL, popProfileSubset_eq_zero_left q d V hαβ, abs_zero, sub_zero]; exact hΛ
      · rcases eq_or_lt_of_le hv_min_mem.1.2 with hvR | hvR
        · rw [hvR, popProfileSubset_eq_zero_right q d V hαβ, abs_zero, sub_zero]; exact hΛ
        · have hv_ne : v_min ≠ c := fun heq ↦ by
            have : r ≤ |c - c| := heq ▸ hv_min_mem.2; simp [hr.not_ge] at this
          exact sub_pos.mpr (lt_of_le_of_ne (hΛ_def ▸ hmax v_min ⟨hvL, hvR⟩)
            fun heq ↦ hv_ne (huniq v_min ⟨hvL, hvR⟩ (hΛ_def ▸ heq)))
    refine ⟨min (μ / 2) ((Λ - |popProfileSubset q d V α β v_min|) / (β - α) ^ 2),
      lt_min (by positivity) (by positivity), min_le_left _ _, fun v hv ↦ ?_⟩
    by_cases hvr : |v - c| ≤ r
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hquad_loc v ⟨by linarith only [(abs_le.mp hvr).1], by linarith only [(abs_le.mp hvr).2]⟩)
    · have hsq_le : (v - c) ^ 2 ≤ (β - α) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith only [hv.1, hc.2], by linarith only [hv.2, hc.1]⟩) 2
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq
          (div_mul_cancel₀ _ (pow_ne_zero 2 hden.ne')))).trans
        (hv_min ⟨⟨hv.1.le, hv.2.le⟩, le_of_not_ge hvr⟩)
  have hD1_L : μ * r ≤ sgn * profD1 q d V α β (c - r) := by
    linarith only [hD1_zero, deriv_strictAnti_step_on_Icc hd2_a hcurv_a
      ⟨le_rfl, by linarith only [hr]⟩ ⟨by linarith only [hr], by linarith only [hr]⟩
      (by linarith only [hr] : c - r < c)]
  have hD1_R : sgn * profD1 q d V α β (c + r) ≤ -μ * r := by
    linarith only [hD1_zero, deriv_strictAnti_step_on_Icc hd2_a hcurv_a ⟨by linarith only [hr],
      by linarith only [hr]⟩ ⟨by linarith only [hr], le_rfl⟩ (by linarith only [hr] : c < c + r)]
  obtain ⟨δ_L, hδ_L, hball_L⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_profVal_D1_D2 q d V (p := ((α, β), c - r)) hαβ
      ((hbox (α, β) hαβ_S).2.2 (c - r) ⟨le_rfl, by linarith only [hr]⟩).1).2.1.const_mul sgn)
    (μ * r / 2) (by positivity)
  obtain ⟨δ_R, hδ_R, hball_R⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_profVal_D1_D2 q d V (p := ((α, β), c + r)) hαβ
      ((hbox (α, β) hαβ_S).2.2 (c + r) ⟨by linarith only [hr], le_rfl⟩).1).2.1.const_mul sgn)
    (μ * r / 2) (by positivity)
  obtain ⟨_, ⟨K_lip, hK_lip, hlip_box⟩⟩ := profD1_lipschitz_on_box q d V hδ
    (by linarith only [hδ_len, hδ] : 0 < β - α - 2 * δ)
    (by linarith only [hδ_mc, hδ, min_le_left (c - α) (β - c)] : α + δ < c)
    (by linarith only [hδ_mc, hδ, min_le_right (c - α) (β - c)] : c < β - δ)
  obtain ⟨C_L, hCL, hCL_eq⟩ : ∃ C_L > 0, C_L * μ = K_lip + 1 :=
    ⟨(K_lip + 1) / μ, div_pos (by linarith only [hK_lip]) hμ, div_mul_cancel₀ _ hμ.ne'⟩
  obtain ⟨γ, hγ, hγ_eq⟩ : ∃ γ > 0, γ = ϰ₁ * (r / 2) ^ 2 := ⟨ϰ₁ * (r / 2) ^ 2, by positivity, rfl⟩
  obtain ⟨δ_val, hδ_val, hball_val_γ⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_profVal_D1_D2 q d V (p := ((α, β), c)) hαβ hc).1.const_mul sgn)
    (γ / 4) (by positivity)
  obtain ⟨η_u, hη_u, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hΨ_cont) (γ / 4) (by positivity)
  obtain ⟨ϰ, hϰ, hϰ_le1, hϰ_le2⟩ : ∃ ϰ > 0, ϰ ≤ ϰ₁ ∧ ϰ ≤ γ / (4 * (β - α) ^ 2) :=
    ⟨min ϰ₁ (γ / (4 * (β - α) ^ 2)), lt_min hϰ₁ (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hm_c_pos : 0 < min (c - α) (β - c) := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
  obtain ⟨ς₁, hς₁, hς₁_δ, hς₁_L, hς₁_R, hς₁_u, hς₁_r⟩ :=
    exists_pos_le₅ hδ hδ_L hδ_R hη_u (half_pos hr)
  obtain ⟨ς₂, hς₂, hς₂_v, hς₂_CL, hς₂_mc, hς₂_len, _⟩ := exists_pos_le₅ hδ_val
    (div_pos hδ_val hCL) (div_pos hm_c_pos (by positivity : 0 < 4 * (C_L + 1)))
    (half_pos hden) zero_lt_one
  obtain ⟨ς₀, hς₀, hς_1, hς_2⟩ : ∃ ς₀ > 0, ς₀ ≤ ς₁ ∧ ς₀ ≤ ς₂ :=
    ⟨min ς₁ ς₂, lt_min hς₁ hς₂, min_le_left _ _, min_le_right _ _⟩
  have hς_CL : C_L * ς₀ ≤ δ_val := (le_div_iff₀' hCL).mp (hς_2.trans hς₂_CL)
  have hς_mc : 4 * (C_L + 1) * ς₀ ≤ min (c - α) (β - c) :=
    (le_div_iff₀' (by positivity : 0 < 4 * (C_L + 1))).mp (hς_2.trans hς₂_mc)
  have hς_len : ς₀ ≤ (β - α) / 2 := hς_2.trans hς₂_len
  refine ⟨ϰ, hϰ, ς₀, hς₀, C_L, hCL, fun v hv ↦ hΛ_def ▸
    (mul_le_mul_of_nonneg_right hϰ_le1 (sq_nonneg _)).trans (hpart_a v hv), fun α' β' hpert ↦ ?_⟩
  have hx_S : (α', β') ∈ Set.Icc (α - δ) (α + δ) ×ˢ Set.Icc (β - δ) (β + δ) := by
    have h1 := abs_le.mp (by linarith only [hpert, hς_1, hς₁_δ, abs_nonneg (β' - β)] : |α' - α| ≤ δ)
    have h2 := abs_le.mp (by linarith only [hpert, hς_1, hς₁_δ, abs_nonneg (α' - α)] : |β' - β| ≤ δ)
    exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩,
      ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
  obtain ⟨hα'β'_lt, hV_pert, hreg_pert⟩ := hbox (α', β') hx_S
  refine ⟨hα'β'_lt, hV_pert, ?_⟩
  have hD1_pert_L : 0 < sgn * profD1 q d V α' β' (c - r) := by
    have hb := hball_L (dist_triple_same_snd_lt (hpert.trans_le (hς_1.trans hς₁_L)))
    rw [Real.dist_eq] at hb; linarith only [(abs_lt.mp hb).1, hD1_L, mul_pos hμ hr]
  have hD1_pert_R : sgn * profD1 q d V α' β' (c + r) < 0 := by
    have hb := hball_R (dist_triple_same_snd_lt (hpert.trans_le (hς_1.trans hς₁_R)))
    rw [Real.dist_eq] at hb; linarith only [(abs_lt.mp hb).2, hD1_R, mul_pos hμ hr]
  have hd2_pert : ∀ t ∈ Set.Icc (c - r) (c + r),
      HasDerivAt (fun s ↦ sgn * profD1 q d V α' β' s) (sgn * profD2 q d V α' β' t) t :=
    fun t ht ↦ (hasDerivAt_profD1 q d V hα'β'_lt (hreg_pert t ht).1).const_mul sgn
  have hcurv_pert : ∀ t ∈ Set.Icc (c - r) (c + r), sgn * profD2 q d V α' β' t ≤ -μ :=
    fun t ht ↦ (hreg_pert t ht).2.2.2
  obtain ⟨c', hc'_Icc, hc'_zero⟩ := intermediate_value_Icc' (by linarith only [hr] : c - r ≤ c + r)
    (fun t ht ↦ (hd2_pert t ht).continuousAt.continuousWithinAt) ⟨hD1_pert_R.le, hD1_pert_L.le⟩
  dsimp only at hc'_zero
  have hc'_Ioo : c' ∈ Set.Ioo α' β' := (hreg_pert c' hc'_Icc).1
  have hdrift : |c' - c| ≤ C_L * (|α' - α| + |β' - β|) := by
    have hinv := deriv_inv_lip_on_Icc hd2_pert hcurv_pert c' c hc'_Icc
      ⟨by linarith only [hr], by linarith only [hr]⟩
    rw [hc'_zero, zero_sub, abs_neg, abs_mul, habs_sgn, one_mul] at hinv
    have hD1_c0 : profD1 q d V α β c = 0 := (mul_eq_zero.mp hD1_zero).resolve_left hsgn_ne
    have hlip_step := hlip_box (α', β') hx_S (α, β) hαβ_S
    dsimp only at hlip_step; rw [hD1_c0, sub_zero] at hlip_step
    refine le_of_mul_le_mul_left ?_ hμ
    rw [show μ * (C_L * (|α' - α| + |β' - β|)) = (C_L * μ) * (|α' - α| + |β' - β|) by ring, hCL_eq]
    exact hinv.trans (hlip_step.trans (mul_le_mul_of_nonneg_right
      (by linarith only : K_lip ≤ K_lip + 1) (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have hamp_half : (1 / 2) * |popProfileSubset q d V α β c| ≤
      |popProfileSubset q d V α' β' c'| := by
    rw [← hΛ_def, (hreg_pert c' hc'_Icc).2.2.1]; linarith only [(hreg_pert c' hc'_Icc).2.1, hΛ]
  have hamp_near : Λ - γ / 4 < |popProfileSubset q d V α' β' c'| := by
    have hc'_lt : |c' - c| < δ_val :=
      hdrift.trans_lt ((mul_lt_mul_of_pos_left hpert hCL).trans_le hς_CL)
    have hb := hball_val_γ (dist_triple_lt
      (by linarith only [abs_nonneg (β' - β), hpert, hς_2, hς₂_v])
      (by linarith only [abs_nonneg (α' - α), hpert, hς_2, hς₂_v]) hc'_lt)
    rw [Real.dist_eq, hsgn_val, ← (hreg_pert c' hc'_Icc).2.2.1] at hb
    linarith only [(abs_lt.mp hb).1]
  have hquad_pert : ∀ v ∈ Set.Ioo α' β', (1 / 2) * ϰ * (v - c') ^ 2 ≤
      |popProfileSubset q d V α' β' c'| - |popProfileSubset q d V α' β' v| := by
    intro v hv
    by_cases hvr : v ∈ Set.Icc (c - r) (c + r)
    · have hd1_pert : ∀ t ∈ Set.Icc (c - r) (c + r),
          HasDerivAt (fun s ↦ sgn * profVal q d V α' β' s) (sgn * profD1 q d V α' β' t) t :=
        fun t ht ↦ (hasDerivAt_profVal q d V hα'β'_lt (hreg_pert t ht).1).const_mul sgn
      have hq := quadratic_deficit_of_deriv2_le hd1_pert hd2_pert hc'_Icc hc'_zero hcurv_pert v hvr
      rw [← (hreg_pert c' hc'_Icc).2.2.1, ← (hreg_pert v hvr).2.2.1] at hq
      exact (mul_le_mul_of_nonneg_right (by linarith only [hϰ_le1, hϰ₁_μ, hϰ])
        (sq_nonneg _)).trans hq
    · have hvr_gt : r < |v - c| := by
        by_contra hle; push Not at hle
        exact hvr ⟨by linarith only [(abs_le.mp hle).1], by linarith only [(abs_le.mp hle).2]⟩
      have hden' : 0 < β' - α' := sub_pos.mpr hα'β'_lt
      obtain ⟨w, hw_def⟩ : ∃ w, w = (v - α') / (β' - α') := ⟨_, rfl⟩
      have hw0 : 0 < w := hw_def ▸ div_pos (sub_pos.mpr hv.1) hden'
      have hw1 : w < 1 := hw_def ▸ (div_lt_one hden').mpr (sub_lt_sub_right hv.2 α')
      have hv_eq : α' + w * (β' - α') = v := by rw [hw_def]; field_simp [hden'.ne']; ring
      obtain ⟨v₀, hv₀_def⟩ : ∃ v₀, v₀ = α + w * (β - α) := ⟨_, rfl⟩
      have hdiff_v : |v₀ - v| < r / 2 :=
        hv₀_def ▸ interp_sub_lt hw0 hw1 hv_eq (hpert.trans_le (hς_1.trans hς₁_r))
      have hv₀_far : r / 2 ≤ |v₀ - c| := by
        have htri := abs_sub_le v v₀ c; rw [abs_sub_comm v v₀] at htri
        linarith only [htri, hvr_gt, hdiff_v]
      have hv₀_Ioo : v₀ ∈ Set.Ioo α β := by
        rw [hv₀_def]
        exact ⟨lt_add_of_pos_right α (mul_pos hw0 hden),
          by linarith only [mul_lt_of_lt_one_left hden hw1]⟩
      have hv₀_le : |popProfileSubset q d V α β v₀| ≤ Λ - γ := by
        have hsq : (r / 2) ^ 2 ≤ (v₀ - c) ^ 2 := by
          rw [← sq_abs (v₀ - c)]; exact pow_le_pow_left₀ (half_pos hr).le hv₀_far 2
        have hγ_le : γ ≤ ϰ₁ * (v₀ - c) ^ 2 := hγ_eq ▸ mul_le_mul_of_nonneg_left hsq hϰ₁.le
        linarith only [hpart_a v₀ hv₀_Ioo, hγ_le]
      have hu_step := hunif ((α', β'), w) ⟨hx_S, hw0.le, hw1.le⟩ ((α, β), w) ⟨hαβ_S, hw0.le, hw1.le⟩
        (dist_triple_same_snd_lt (hpert.trans_le (hς_1.trans hς₁_u)))
      rw [Real.dist_eq] at hu_step; dsimp only at hu_step; rw [hv_eq, ← hv₀_def] at hu_step
      have hlen'_le : β' - α' ≤ 2 * (β - α) := by
        linarith only [le_abs_self (β' - β), neg_abs_le (α' - α), hpert, hς_len, hden]
      have hsq_pert : (v - c') ^ 2 ≤ 4 * (β - α) ^ 2 := by
        have habs : |v - c'| ≤ 2 * (β - α) := abs_le.mpr
          ⟨by linarith only [hv.1, hc'_Ioo.2, hlen'_le],
            by linarith only [hv.2, hc'_Ioo.1, hlen'_le]⟩
        exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)).trans_eq (by ring)
      have hϰ_bd : (1 / 2) * ϰ * (v - c') ^ 2 ≤ γ / 2 :=
        (mul_le_mul (by linarith only [hϰ_le2] : (1 / 2) * ϰ ≤ (1 / 2) * (γ / (4 * (β - α) ^ 2)))
          hsq_pert (sq_nonneg _) (by positivity)).trans_eq (by field_simp [hden.ne'])
      linarith only [(abs_lt.mp hu_step).2, hv₀_le, hamp_near, hϰ_bd]
  refine ⟨c', hc'_Ioo, fun v hv ↦ ?_, fun v hv heq ↦ ?_, hdrift, hamp_half, hquad_pert,
    margin_pert_bound hden hc hCL hpert hdrift hς_mc hς_len⟩
  · linarith only [hquad_pert v hv, show 0 ≤ (1 / 2) * ϰ * (v - c') ^ 2 by positivity]
  · have hq := hquad_pert v hv; rw [heq, sub_self] at hq
    have hz := sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hq (by positivity : 0 < (1 / 2) * ϰ)) (sq_nonneg _))
    linarith only [hz]

end KernelRegularity

end Papers.arxiv_2608_21122

end

end
