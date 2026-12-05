module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10031.Defs
public import Papers.arxiv_2605_10031.RoundingExpectation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: 2-Approximation Algorithm for Min Latency Set Cover (MLSC)

This module formalizes Section 3 of Amey Bhangale and Yezhou Zhang,
*"A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover"* (`arXiv:2605.10031`),
proving **Theorem 1.2** via the MLSC kernel
`K(t, t') = (α t' / (t (t + 1))) · 1[1 ≤ t' ≤ t]` (`mlscKernel α`):

## Main results

- `lemma_mlsc_c_z`: Section 3 first lemma (`main.tex:662–693`), proving
  `c_z(e) ≤ (α / (α - 1)) * c_x(e)` for every `α > 1` on any MLSC instance.
- `lemma_mlsc_E_cov_sigma`: Section 3 second lemma (`main.tex:694–704`), proving
  `E[Cov_σ(e)] ≤ (α / 2) * c_z(e)` for every `α > 1` on any MLSC instance.
- `mlsc_approx_of_lp` and `thm_main2`: **Theorem 1.2**, proving that
  Algorithm 1 with `mlscKernel 2` achieves a `2`-approximation (relative to both the KC LP
  relaxation and the optimal integral cover time) for Min Latency Set Cover.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory
open scoped BigOperators

/-! ### MLSC Kernel Identities -/

private lemma sum_Icc_nat_cast (t : ℕ) :
    2 * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) = (t : ℝ) * ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), mul_add, ih]
    push_cast; ring

/-- Exact row sum `(K 1)_t = ∑_{s=1}^t mlscKernel α t s = α / 2` for `t ≥ 1` (`main.tex:701`). -/
theorem mlscKernel_row_sum (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, mlscKernel α t s = α / 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hterm : ∀ s ∈ Finset.Icc 1 t,
      mlscKernel α t s = (α / ((t : ℝ) * ((t : ℝ) + 1))) * (s : ℝ) := by
    intro s hs
    have hmem := Finset.mem_Icc.mp hs
    rw [mlscKernel_of_mem hmem.1 hmem.2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum := sum_Icc_nat_cast t
  have hsum' : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by linarith
  rw [hsum']
  field_simp [ne_of_gt ht_pos, ne_of_gt ht1_pos]

private lemma sum_Ico_inv_mul_succ {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    ∑ q ∈ Finset.Ico s t, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1)) = 1 / (s : ℝ) - 1 / (t : ℝ) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hsk ih =>
    rw [Finset.sum_Ico_succ_top hsk, ih]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    push_cast
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
    ring

/-- Telescoping formula for `prefixLt (kernelApply (mlscKernel α) f) t` (`main.tex:669–671`). -/
theorem prefixLt_mlscKernel (α : ℝ) (f : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    prefixLt (kernelApply (mlscKernel α) f) t =
      α * ∑ s ∈ Finset.Ico 1 t, (((t : ℝ) - (s : ℝ)) / (t : ℝ)) * f s := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  rw [prefixLt_eq_sum]
  have h1 : ∑ q ∈ Finset.Ico 1 t, kernelApply (mlscKernel α) f q =
      ∑ q ∈ Finset.Ico 1 t, ∑ s ∈ Finset.Ico 1 t,
        if s ≤ q then mlscKernel α q s * f s else 0 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hqt : q < t := (Finset.mem_Ico.mp hq).2
    rw [kernelApply_of_pos hq1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  have hst : s < t := (Finset.mem_Ico.mp hs).2
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Ico 1 t).filter (fun q ↦ s ≤ q) = Finset.Ico s t := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfilt]
  have hterm : ∀ q ∈ Finset.Ico s t,
      mlscKernel α q s * f s = (α * (s : ℝ) * f s) * (1 / ((q : ℝ) * ((q : ℝ) + 1))) := by
    intro q hq
    have hqs : s ≤ q := (Finset.mem_Ico.mp hq).1
    rw [mlscKernel_of_mem hs1 hqs]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Ico_inv_mul_succ hs1 (le_of_lt hst)]
  field_simp [ne_of_gt hs_pos, ne_of_gt ht_pos]

/-- Summation-by-parts formula expressing `prefixLt (kernelApply (mlscKernel α) f) t` as a positive
linear combination of `prefixLt f r`. -/
private lemma prefixLt_mlscKernel_eq_sum_prefixLt (α : ℝ) (f : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    prefixLt (kernelApply (mlscKernel α) f) t =
      (α / (t : ℝ)) * ∑ r ∈ Finset.Icc 2 t, prefixLt f r := by
  rw [prefixLt_mlscKernel α f ht]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hpull : α * ∑ s ∈ Finset.Ico 1 t, (((t : ℝ) - (s : ℝ)) / (t : ℝ)) * f s =
      (α / (t : ℝ)) * ∑ s ∈ Finset.Ico 1 t, ((t : ℝ) - (s : ℝ)) * f s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hpull]
  congr 1
  have hcount : ∀ s ∈ Finset.Ico 1 t,
      ((t : ℝ) - (s : ℝ)) * f s = ∑ r ∈ Finset.Icc 2 t, if s < r then f s else 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hst : s < t := (Finset.mem_Ico.mp hs).2
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 t).filter (fun r ↦ s < r) = Finset.Icc (s + 1) t := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : ((t + 1 - (s + 1) : ℕ) : ℝ) = (t : ℝ) - (s : ℝ) := by
      have : t + 1 - (s + 1) = t - s := by omega
      rw [this, Nat.cast_sub (le_of_lt hst)]
    rw [hsub]
  rw [Finset.sum_congr rfl hcount, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrt : r ≤ t := (Finset.mem_Icc.mp hr).2
  rw [← Finset.sum_filter, prefixLt_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega

private lemma prefixLe_mlscKernel_eq_sum_prefixLe (α : ℝ) (f : ℕ → ℝ) (t : ℕ) :
    prefixLe (kernelApply (mlscKernel α) f) t =
      (α / ((t : ℝ) + 1)) * ∑ r ∈ Finset.Icc 1 t, prefixLe f r := by
  rw [prefixLe_eq_prefixLt_succ, prefixLt_mlscKernel_eq_sum_prefixLt α f (by omega)]
  push_cast
  congr 1
  refine (Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_).symm
  · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  · intro _ _ _ _ h; omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    exact ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r _; rw [prefixLe_eq_prefixLt_succ]

private lemma mlsc_kc_prefixLe {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {α : ℝ} (hα : 0 ≤ α) (e : E) (t : ℕ)
    {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * prefixLe (zE (mlscKernel α) u e) t ≤
      ∑ v ∈ H.edge e \ S, prefixLe (zV (mlscKernel α) x v) t := by
  have hcoeff : 0 ≤ α / ((t : ℝ) + 1) := by positivity
  change ((H.req e - S.card : ℕ) : ℝ) *
        prefixLe (kernelApply (mlscKernel α) (edgeIncr u e)) t ≤
      ∑ v ∈ H.edge e \ S, prefixLe (kernelApply (mlscKernel α) (x v)) t
  simp_rw [prefixLe_mlscKernel_eq_sum_prefixLe]
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm _ (α / ((t : ℝ) + 1)), mul_assoc,
    Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hcoeff
  exact kc_prefixLe hLP e r hS hcard

private lemma mlsc_vertex_ge_edge {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} (hMLSC : H.IsMLSC) {x : V → ℕ → ℝ} {u : E → ℕ → ℝ}
    (hLP : IsNormalizedLP H x u) {α : ℝ} (hα : 0 ≤ α) (e : E) {v : V} (hv : v ∈ H.edge e)
    (t : ℕ) :
    prefixLe (zE (mlscKernel α) u e) t ≤ prefixLe (zV (mlscKernel α) x v) t := by
  let S : Finset V := (H.edge e).erase v
  have hS : S ⊆ H.edge e := Finset.erase_subset v (H.edge e)
  have hScard : S.card = (H.edge e).card - 1 := Finset.card_erase_of_mem hv
  have hreq : H.req e = (H.edge e).card := hMLSC e
  have hpos : 1 ≤ (H.edge e).card := by have := H.req_pos e; omega
  have hlt : S.card < H.req e := by omega
  have hkc := mlsc_kc_prefixLe hLP hα e t hS hlt
  have hsub1 : H.req e - S.card = 1 := by omega
  have hsdiff : H.edge e \ S = {v} := by
    ext w
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hwe, hnot⟩ ↦ by by_contra hne; exact hnot hne hwe,
      fun hw ↦ by subst hw; exact ⟨hv, fun hne _ ↦ hne rfl⟩⟩
  rw [hsub1, Nat.cast_one, one_mul, hsdiff, Finset.sum_singleton] at hkc
  exact hkc

private lemma mlsc_prefixLt_edge_eq_max {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    (α : ℝ) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    prefixLt (zE (mlscKernel α) u e) t =
      α * ∑ s ∈ Finset.Icc 1 (Fintype.card V),
        max 0 (((t : ℝ) - (s : ℝ)) / (t : ℝ)) * edgeIncr u e s := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  change prefixLt (kernelApply (mlscKernel α) (edgeIncr u e)) t = _
  rw [prefixLt_mlscKernel α _ ht]
  congr 1
  have h1 : ∑ s ∈ Finset.Ico 1 t, (((t : ℝ) - (s : ℝ)) / (t : ℝ)) * edgeIncr u e s =
      ∑ s ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun s ↦ s < t),
        (((t : ℝ) - (s : ℝ)) / (t : ℝ)) * edgeIncr u e s := by
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hs ⊢
      exact ⟨hs.1.1, hs.2⟩
    · intro s hs
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc, not_and] at hs
      have hgt : Fintype.card V < s := by
        by_contra hle; push Not at hle
        exact hs.2 ⟨hs.1.1, hle⟩ hs.1.2
      rw [edgeIncr_support hLP.toLPFeasible e hgt, mul_zero]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hlt
  · have hnn : 0 ≤ ((t : ℝ) - (s : ℝ)) / (t : ℝ) := by
      have : (s : ℝ) < (t : ℝ) := by exact_mod_cast hlt
      exact div_nonneg (by linarith) (le_of_lt ht_pos)
    rw [max_eq_right hnn]
  · have hnp : ((t : ℝ) - (s : ℝ)) / (t : ℝ) ≤ 0 := by
      have : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ht_pos)
    rw [max_eq_left hnp, zero_mul]

private lemma mlsc_reach {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {α : ℝ} (hα : 1 < α) (e : E) :
    ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe (zE (mlscKernel α) u e) t := by
  have hcost_nn : 0 ≤ lpEdgeCost (V := V) u e := by
    rw [lpEdgeCost_eq_sum_mul_edgeIncr hLP.toLPFeasible e]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (edgeIncr_nonneg hLP e s)
  let t : ℕ := max 1 (Nat.ceil (α * lpEdgeCost (V := V) u e / (α - 1)))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_ge : α * lpEdgeCost (V := V) u e / (α - 1) ≤ (t : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  refine ⟨t, ht1, ?_⟩
  rw [prefixLe_eq_prefixLt_succ, mlsc_prefixLt_edge_eq_max hLP α e (by omega)]
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hge : α * ∑ s ∈ Finset.Icc 1 (Fintype.card V),
      ((((t + 1 : ℕ) : ℝ) - (s : ℝ)) / ((t + 1 : ℕ) : ℝ)) * edgeIncr u e s ≤
      α * ∑ s ∈ Finset.Icc 1 (Fintype.card V),
        max 0 ((((t + 1 : ℕ) : ℝ) - (s : ℝ)) / ((t + 1 : ℕ) : ℝ)) * edgeIncr u e s :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _)
        (edgeIncr_nonneg hLP e s))
      (by linarith)
  have hsum_eq : ∑ s ∈ Finset.Icc 1 (Fintype.card V),
      ((((t + 1 : ℕ) : ℝ) - (s : ℝ)) / ((t + 1 : ℕ) : ℝ)) * edgeIncr u e s =
      1 - lpEdgeCost (V := V) u e / ((t + 1 : ℕ) : ℝ) := by
    have hsplit : ∀ s ∈ Finset.Icc 1 (Fintype.card V),
        ((((t + 1 : ℕ) : ℝ) - (s : ℝ)) / ((t + 1 : ℕ) : ℝ)) * edgeIncr u e s =
        edgeIncr u e s - ((s : ℝ) * edgeIncr u e s) / ((t + 1 : ℕ) : ℝ) := by
      intro s _
      field_simp [ne_of_gt ht1_pos]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_div,
      sum_edgeIncr_eq_one hLP e, ← lpEdgeCost_eq_sum_mul_edgeIncr hLP.toLPFeasible e]
  refine le_trans ?_ hge
  rw [hsum_eq]
  have hα1 : 0 < α - 1 := by linarith
  have hmul : α * lpEdgeCost (V := V) u e ≤ (α - 1) * ((t + 1 : ℕ) : ℝ) := by
    have h1 := (div_le_iff₀ hα1).mp ht_ge
    have h2 : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hdiv : α * lpEdgeCost (V := V) u e / ((t + 1 : ℕ) : ℝ) ≤ α - 1 :=
    (div_le_iff₀ ht1_pos).mpr hmul
  have hrew : α * (1 - lpEdgeCost (V := V) u e / ((t + 1 : ℕ) : ℝ)) =
      α - α * lpEdgeCost (V := V) u e / ((t + 1 : ℕ) : ℝ) := by ring
  linarith

/-! ### Section 3 Lemmas and Theorem 1.2 -/

/-- On any MLSC instance with `α > 1`, every vertex of `e` is scheduled by `t_e` in `τ`, so
`c_z(e) = t_e`. -/
theorem mlsc_roundedEdgeCost_eq_thresholdTime {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} (hMLSC : H.IsMLSC) {x : V → ℕ → ℝ} {u : E → ℕ → ℝ}
    (hLP : IsNormalizedLP H x u) {α : ℝ} (hα : 1 < α) (e : E) :
    H.roundedEdgeCost (mlscKernel α) x u e = (thresholdTime (mlscKernel α) u e : ℝ) := by
  have hreach := mlsc_reach hLP hα e
  have hte_z : 1 ≤ prefixLe (zE (mlscKernel α) u e) (thresholdTime (mlscKernel α) u e) :=
    one_le_prefixLe_thresholdTime hreach
  have hzV_nn : ∀ v t, 0 ≤ zV (mlscKernel α) x v t := fun v t ↦
    kernelApply_nonneg (mlscKernel_nonneg (by linarith)) (hLP.x_nonneg v) t
  rw [GMSSCInstance.roundedEdgeCost_eq_add_tsum]
  have hzero : ∀ t : ℕ,
      (if thresholdTime (mlscKernel α) u e < t then
        H.uncoveredProb (zV (mlscKernel α) x) e t else 0) = 0 := by
    intro t
    split_ifs with hlt
    · refine uncoveredProb_eq_zero_of_card_saturated H hzV_nn e (by omega) ?_
      have hfilt : (H.edge e).filter (fun v ↦ 1 ≤ prefixLt (zV (mlscKernel α) x v) t) =
          H.edge e := by
        rw [Finset.filter_eq_self]
        intro v hv
        have h1 : 1 ≤ prefixLe (zV (mlscKernel α) x v) (thresholdTime (mlscKernel α) u e) :=
          le_trans hte_z (mlsc_vertex_ge_edge hMLSC hLP (by linarith) e hv _)
        rw [prefixLe_eq_prefixLt_succ] at h1
        exact le_trans h1 (prefixLt_mono (hzV_nn v) (by omega))
      rw [hfilt]
      exact H.req_le_card e
    · rfl
  simp [hzero]

/-- **Section 3 Lemma 1 (`main.tex:662–693`)**: on any MLSC instance with `α > 1` and normalized
LP solution `(x, u)`, `c_z(e) ≤ (α / (α - 1)) * c_x(e)`. -/
theorem lemma_mlsc_c_z {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} (hMLSC : H.IsMLSC) {x : V → ℕ → ℝ} {u : E → ℕ → ℝ}
    (hLP : IsNormalizedLP H x u) {α : ℝ} (hα : 1 < α) (e : E) :
    H.roundedEdgeCost (mlscKernel α) x u e ≤ (α / (α - 1)) * lpEdgeCost (V := V) u e := by
  rw [mlsc_roundedEdgeCost_eq_thresholdTime hMLSC hLP hα e]
  have hreach := mlsc_reach hLP hα e
  set te : ℕ := thresholdTime (mlscKernel α) u e
  have hte1 : 1 ≤ te := one_le_thresholdTime hreach
  have hα1 : 0 < α - 1 := by linarith
  rcases eq_or_lt_of_le hte1 with h1 | hte2
  · rw [← h1, Nat.cast_one]
    have hcost_ge1 : 1 ≤ lpEdgeCost (V := V) u e := by
      rw [lpEdgeCost_eq_sum_mul_edgeIncr hLP.toLPFeasible e, ← sum_edgeIncr_eq_one hLP e]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      nlinarith [edgeIncr_nonneg hLP e s]
    have hrat_ge1 : 1 ≤ α / (α - 1) := (one_le_div hα1).mpr (by linarith)
    nlinarith
  · have hlt1 : prefixLe (zE (mlscKernel α) u e) (te - 1) < 1 := by
      by_contra hge
      push Not at hge
      have hmin := thresholdTime_le (K := mlscKernel α) (u := u) (e := e)
        (by omega : 1 ≤ te - 1) hge
      omega
    have hte_pos : (0 : ℝ) < (te : ℝ) := by exact_mod_cast (by omega : 0 < te)
    rw [prefixLe_eq_prefixLt_succ, show te - 1 + 1 = te by omega,
      mlsc_prefixLt_edge_eq_max hLP α e hte1] at hlt1
    have hlb : α * (1 - lpEdgeCost (V := V) u e / (te : ℝ)) ≤
        α * ∑ s ∈ Finset.Icc 1 (Fintype.card V),
          max 0 (((te : ℝ) - (s : ℝ)) / (te : ℝ)) * edgeIncr u e s := by
      have hsum_eq : ∑ s ∈ Finset.Icc 1 (Fintype.card V),
          (((te : ℝ) - (s : ℝ)) / (te : ℝ)) * edgeIncr u e s =
          1 - lpEdgeCost (V := V) u e / (te : ℝ) := by
        have hsplit : ∀ s ∈ Finset.Icc 1 (Fintype.card V),
            (((te : ℝ) - (s : ℝ)) / (te : ℝ)) * edgeIncr u e s =
            edgeIncr u e s - ((s : ℝ) * edgeIncr u e s) / (te : ℝ) := by
          intro s _; field_simp [ne_of_gt hte_pos]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_div,
          sum_edgeIncr_eq_one hLP e, ← lpEdgeCost_eq_sum_mul_edgeIncr hLP.toLPFeasible e]
      rw [← hsum_eq]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _)
          (edgeIncr_nonneg hLP e s))
        (by linarith)
    have hlt' : α * (1 - lpEdgeCost (V := V) u e / (te : ℝ)) < 1 := lt_of_le_of_lt hlb hlt1
    have hmul : (α - 1) * (te : ℝ) < α * lpEdgeCost (V := V) u e := by
      have h1 : α - 1 < α * lpEdgeCost (V := V) u e / (te : ℝ) := by
        have : α * (1 - lpEdgeCost (V := V) u e / (te : ℝ)) =
            α - α * lpEdgeCost (V := V) u e / (te : ℝ) := by ring
        linarith
      exact (lt_div_iff₀ hte_pos).mp h1
    have hle : (te : ℝ) ≤ (α * lpEdgeCost (V := V) u e) / (α - 1) :=
      (le_div_iff₀ hα1).mpr (by linarith)
    simpa [mul_div_right_comm] using hle

/-- **Section 3 Lemma 2 (`main.tex:694–704`)**: on any MLSC instance with `α > 1` and normalized
LP solution `(x, u)`, Algorithm 1 with `mlscKernel α` satisfies
`E[Cov_σ(e)] ≤ (α / 2) * c_z(e)`. -/
theorem lemma_mlsc_E_cov_sigma {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} (hMLSC : H.IsMLSC) {x : V → ℕ → ℝ} {u : E → ℕ → ℝ}
    (hLP : IsNormalizedLP H x u) {α : ℝ} (hα : 1 < α) (e : E) :
    ∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV (mlscKernel α) x) ω) e : ℝ)
          ∂(roundingMeasure V) ≤
      (α / 2) * H.roundedEdgeCost (mlscKernel α) x u e := by
  have hreach := mlsc_reach hLP hα e
  have hte1 : 1 ≤ thresholdTime (mlscKernel α) u e := one_le_thresholdTime hreach
  have hte_z : 1 ≤ prefixLe (zE (mlscKernel α) u e) (thresholdTime (mlscKernel α) u e) :=
    one_le_prefixLe_thresholdTime hreach
  have hzV_nn : ∀ v t, 0 ≤ zV (mlscKernel α) x v t := fun v t ↦
    kernelApply_nonneg (mlscKernel_nonneg (by linarith)) (hLP.x_nonneg v) t
  have h_kc : ∀ t, 1 ≤ t → (H.req e : ℝ) * prefixLe (zE (mlscKernel α) u e) t ≤
      ∑ v ∈ H.edge e, prefixLe (zV (mlscKernel α) x v) t := fun t _ ↦ by
    have h := mlsc_kc_prefixLe (α := α) hLP (by linarith) e t (Finset.empty_subset _)
      (by have := H.req_pos e; simp; omega)
    simpa using h
  have h_fin : ∃ T : ℕ, thresholdTime (mlscKernel α) u e ≤ T ∧
      ∀ α' : V → ℝ, (∀ v ∈ H.edge e, α' v ∈ Set.Ioc (0 : ℝ) 1) →
        H.tauCoverTime (zV (mlscKernel α) x) α' e ≤
          ((thresholdTime (mlscKernel α) u e : ℕ) : WithTop ℕ) := by
    refine ⟨thresholdTime (mlscKernel α) u e, le_rfl, fun α' hα' ↦ ?_⟩
    rw [H.tauCoverTime_le_coe_iff (zV (mlscKernel α) x) α' e hte1]
    have hall : ∀ v ∈ H.edge e,
        tauScheduledBy (zV (mlscKernel α) x v) (thresholdTime (mlscKernel α) u e) (α' v) = 1 := by
      intro v hv
      have hv_ge : 1 ≤ prefixLe (zV (mlscKernel α) x v) (thresholdTime (mlscKernel α) u e) :=
        le_trans hte_z (mlsc_vertex_ge_edge hMLSC hLP (by linarith) e hv _)
      have hle : tauSlot (zV (mlscKernel α) x v) (α' v) ≤
          ((thresholdTime (mlscKernel α) u e : ℕ) : WithTop ℕ) :=
        (tauSlot_le_coe_iff (hzV_nn v) (α' v) hte1).mpr (le_trans (hα' v hv).2 hv_ge)
      exact tauScheduledBy_of_le hle
    rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one]
    exact H.req_le_card e
  exact (expect_coverTime_le_mul_roundedEdgeCost H hLP (mlscKernel_nonneg (by linarith))
    (fun t ht ↦ le_of_eq (mlscKernel_row_sum α ht)) e hreach h_kc
    ⟨thresholdTime (mlscKernel α) u e, le_rfl, h_fin.choose_spec.2⟩).1

/-- For any normalized KC LP solution `(x, u)` on an MLSC instance, Algorithm 1 with
`mlscKernel α` (`α > 1`) achieves expected total cover time at most
`(α ^ 2 / (2 * (α - 1))) * lpTotalCost u`. -/
theorem mlsc_approx_of_lp_param {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : GMSSCInstance V E} (hMLSC : H.IsMLSC) {x : V → ℕ → ℝ} {u : E → ℕ → ℝ}
    (hLP : IsNormalizedLP H x u) {α : ℝ} (hα : 1 < α) :
    ∫ ω : RoundingSpace V,
        (H.totalCoverTime (kernelAlphaPointRounding (zV (mlscKernel α) x) ω) : ℝ)
          ∂(roundingMeasure V) ≤
      (α ^ 2 / (2 * (α - 1))) * lpTotalCost (V := V) u := by
  have hzV_nn : ∀ v t, 0 ≤ zV (mlscKernel α) x v t := fun v t ↦
    kernelApply_nonneg (mlscKernel_nonneg (by linarith)) (hLP.x_nonneg v) t
  rw [(integral_totalCoverTime_rounding H hzV_nn).2]
  have hedge : ∀ e : E,
      ∫ ω : RoundingSpace V,
          (H.coverTime (kernelAlphaPointRounding (zV (mlscKernel α) x) ω) e : ℝ)
            ∂(roundingMeasure V) ≤
        (α ^ 2 / (2 * (α - 1))) * lpEdgeCost (V := V) u e := fun e ↦ by
    have h1 := lemma_mlsc_E_cov_sigma hMLSC hLP hα e
    have h2 := lemma_mlsc_c_z hMLSC hLP hα e
    have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ α / 2)
    have hrat : (α / 2) * ((α / (α - 1)) * lpEdgeCost (V := V) u e) =
        (α ^ 2 / (2 * (α - 1))) * lpEdgeCost (V := V) u e := by
      field_simp [ne_of_gt (by linarith : 0 < α - 1)]
    linarith
  calc ∑ e : E, ∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV (mlscKernel α) x) ω) e : ℝ)
          ∂(roundingMeasure V)
      ≤ ∑ e : E, (α ^ 2 / (2 * (α - 1))) * lpEdgeCost (V := V) u e :=
        Finset.sum_le_sum fun e _ ↦ hedge e
    _ = (α ^ 2 / (2 * (α - 1))) * lpTotalCost (V := V) u := by
        rw [← Finset.mul_sum]; rfl

/-- **Theorem 1.2**: for any Min Latency Set Cover instance (`H.IsMLSC`),
there exists an optimal normalized KC LP solution `(x, u)` such that Algorithm 1 with
`mlscKernel 2` produces a random schedule whose expected total cover time is at most
`2 * lpTotalCost u ≤ 2 * OPT`, and hence there exists an integral schedule `σ` with
`totalCoverTime H σ ≤ 2 * OPT`. -/
theorem thm_main2 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : GMSSCInstance V E) (hMLSC : H.IsMLSC) :
    (∃ x u, IsNormalizedLP H x u ∧
      lpTotalCost (V := V) u ≤ (H.optCoverTime : ℝ) ∧
      ∫ ω : RoundingSpace V,
          (H.totalCoverTime (kernelAlphaPointRounding (zV (mlscKernel 2) x) ω) : ℝ)
            ∂(roundingMeasure V) ≤
        2 * lpTotalCost (V := V) u ∧
      ∫ ω : RoundingSpace V,
          (H.totalCoverTime (kernelAlphaPointRounding (zV (mlscKernel 2) x) ω) : ℝ)
            ∂(roundingMeasure V) ≤
        2 * (H.optCoverTime : ℝ)) ∧
    (∃ σ : Schedule V, (H.totalCoverTime σ : ℝ) ≤ 2 * (H.optCoverTime : ℝ)) := by
  obtain ⟨x, u, hLP, _, hopt⟩ := exists_lpOptimal H
  have happrox := mlsc_approx_of_lp_param hMLSC hLP (α := 2) (by norm_num)
  have h2 : ((2 : ℝ) ^ 2 / (2 * ((2 : ℝ) - 1))) = 2 := by norm_num
  rw [h2] at happrox
  have hopt_bound : ∫ ω : RoundingSpace V,
      (H.totalCoverTime (kernelAlphaPointRounding (zV (mlscKernel 2) x) ω) : ℝ)
        ∂(roundingMeasure V) ≤
      2 * (H.optCoverTime : ℝ) := by linarith
  have hzV_nn : ∀ v t, 0 ≤ zV (mlscKernel 2) x v t := fun v t ↦
    kernelApply_nonneg (mlscKernel_nonneg (by norm_num)) (hLP.x_nonneg v) t
  exact ⟨⟨x, u, hLP, hopt, happrox, hopt_bound⟩,
    exists_schedule_totalCoverTime_le_expect H hzV_nn hopt_bound⟩

end Papers.arxiv_2605_10031
