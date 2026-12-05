/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01105.Defs
public import Papers.arxiv_2606_01105.MuntzDistance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Subexponential Norm Bound for Müntz Biorthogonal Elements

This module passes from finite-dimensional Müntz distances (`MuntzDistance`) to the closed span
$\overline{\mathrm{span}}\{t^{\lambda_k} : k \ne n\}$ in $L^2(0, 1)$ and proves the
Clarkson–Erdős subexponential bound $\exp(o(\lambda_n))$ under the Müntz condition
$\sum_{n=0}^\infty 1/\lambda_n < \infty$:

* `muntzLogBound`, `muntzNormBound`: the logarithmic and exponential bounds on the reciprocal
  distance from $t^{\lambda_n}$ to $\overline{\mathrm{span}}\{t^{\lambda_k} : k \ne n\}$.
* `dist_muntzMonomialLp_closedSpan_ge`: uniform positive distance lower bound from
  $t^{\lambda_n}$ to $\overline{\mathrm{span}}\{t^{\lambda_k} : k \ne n\}$.
* `exists_muntzNormBound_le_mul_pow`: `muntzNormBound Λ n ≤ C * (1 + ε) ^ Λ n` for all
  $\varepsilon > 0$.

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 1 (`\label{biorthogonalsystem}`, lines 117–149): minimality and subexponential
  growth of the biorthogonal system under `\eqref{convergence}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_01105

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped Real

private noncomputable def muntzLogTerm (Λ : ℕ → ℕ) (n k : ℕ) : ℝ :=
  if k = n then 0
  else Real.log (((Λ n : ℝ) + (Λ k : ℝ) + 1) / |(Λ n : ℝ) - (Λ k : ℝ)|)

private lemma muntzLogTerm_apply_ne {Λ : ℕ → ℕ} {n k : ℕ} (hkn : k ≠ n) :
    muntzLogTerm Λ n k =
      Real.log (((Λ n : ℝ) + (Λ k : ℝ) + 1) / |(Λ n : ℝ) - (Λ k : ℝ)|) := by
  simp [muntzLogTerm, hkn]

private lemma muntzLogTerm_nonneg {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n k : ℕ) :
    0 ≤ muntzLogTerm Λ n k := by
  by_cases hkn : k = n
  · simp [muntzLogTerm, hkn]
  · rw [muntzLogTerm_apply_ne hkn]
    have hpos1 : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr (hΛ.pos n)
    have hpos2 : (0 : ℝ) < (Λ k : ℝ) := Nat.cast_pos.mpr (hΛ.pos k)
    have hne : (Λ n : ℝ) ≠ (Λ k : ℝ) := fun heq ↦ hkn (hΛ.1.injective (Nat.cast_injective heq)).symm
    have habs_pos : 0 < |(Λ n : ℝ) - (Λ k : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle : |(Λ n : ℝ) - (Λ k : ℝ)| ≤ (Λ n : ℝ) + (Λ k : ℝ) + 1 := by
      rcases le_total (Λ n : ℝ) (Λ k : ℝ) with h | h <;>
        [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;>
        linarith
    exact Real.log_nonneg ((one_le_div habs_pos).mpr hle)

private lemma summable_muntzLogTerm {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n : ℕ) :
    Summable (muntzLogTerm Λ n) := by
  obtain ⟨K, hK⟩ := (hΛ.1.tendsto_atTop.eventually_gt_atTop (2 * Λ n)).exists_forall_of_atTop
  have htail : Summable fun k : ℕ ↦ muntzLogTerm Λ n (k + K) := by
    have hbound : Summable fun k : ℕ ↦ (4 * (Λ n : ℝ) + 2) * (1 / (Λ (k + K) : ℝ)) :=
      (hΛ.2.2.comp_injective (add_left_injective K)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ muntzLogTerm_nonneg hΛ n (k + K)) (fun k ↦ ?_) hbound
    have hgt : 2 * Λ n < Λ (k + K) := hK (k + K) (Nat.le_add_left K k)
    have hkne : k + K ≠ n := fun heq ↦ by
      have : Λ (k + K) = Λ n := congrArg Λ heq
      omega
    rw [muntzLogTerm_apply_ne hkne]
    have hdiff_pos : 0 < (Λ (k + K) : ℝ) - (Λ n : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : Λ n < Λ (k + K)))
    have habs : |(Λ n : ℝ) - (Λ (k + K) : ℝ)| = (Λ (k + K) : ℝ) - (Λ n : ℝ) := by
      rw [abs_sub_comm, abs_of_pos hdiff_pos]
    rw [habs]
    have hratio : ((Λ n : ℝ) + (Λ (k + K) : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)) =
        1 + (2 * (Λ n : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)) := by
      field_simp [hdiff_pos.ne']
      ring
    have hpos_rat : 0 < ((Λ n : ℝ) + (Λ (k + K) : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)) := by
      positivity
    have hlog : Real.log (((Λ n : ℝ) + (Λ (k + K) : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ))) ≤
        (2 * (Λ n : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)) := by
      calc Real.log (((Λ n : ℝ) + (Λ (k + K) : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)))
          ≤ (((Λ n : ℝ) + (Λ (k + K) : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ))) - 1 :=
            Real.log_le_sub_one_of_pos hpos_rat
        _ = (2 * (Λ n : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)) := by rw [hratio]; ring
    have hhalf : (Λ (k + K) : ℝ) / 2 ≤ (Λ (k + K) : ℝ) - (Λ n : ℝ) := by
      have : (2 : ℝ) * (Λ n : ℝ) < (Λ (k + K) : ℝ) := by exact_mod_cast hgt
      linarith
    have hk_pos : (0 : ℝ) < (Λ (k + K) : ℝ) := Nat.cast_pos.mpr (hΛ.pos (k + K))
    calc Real.log (((Λ n : ℝ) + (Λ (k + K) : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)))
        ≤ (2 * (Λ n : ℝ) + 1) / ((Λ (k + K) : ℝ) - (Λ n : ℝ)) := hlog
      _ ≤ (2 * (Λ n : ℝ) + 1) / ((Λ (k + K) : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = (4 * (Λ n : ℝ) + 2) * (1 / (Λ (k + K) : ℝ)) := by ring
  exact (summable_nat_add_iff K).mp htail

/-- Logarithmic upper bound on the inverse Müntz distance at index `n`. -/
noncomputable def muntzLogBound (Λ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * (Λ n : ℝ) + 1) + ∑' k : ℕ, muntzLogTerm Λ n k

/-- Exponential upper bound on the inverse Müntz distance at index `n`. -/
noncomputable def muntzNormBound (Λ : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.exp (muntzLogBound Λ n)

/-- Positivity of `muntzNormBound Λ n`. -/
theorem muntzNormBound_pos (Λ : ℕ → ℕ) (n : ℕ) : 0 < muntzNormBound Λ n :=
  Real.exp_pos _

private lemma exists_finset_span_of_mem_span_without (Λ : ℕ → ℕ) (n : ℕ) {Q : UnitIntervalL2}
    (hQ : Q ∈ Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n}))) :
    ∃ F : Finset ℕ, n ∉ F ∧ Q ∈ Submodule.span ℂ (muntzMonomialLp '' (Λ '' (F : Set ℕ))) := by
  classical
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := hx
    refine ⟨{k}, Finset.notMem_singleton.mpr hk.symm, Submodule.subset_span ?_⟩
    exact ⟨Λ k, ⟨k, Finset.mem_coe.mpr (Finset.mem_singleton_self k), rfl⟩, rfl⟩
  | zero => exact ⟨∅, Finset.notMem_empty n, Submodule.zero_mem _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Fx, hnx, hFx⟩ := ihx
    obtain ⟨Fy, hny, hFy⟩ := ihy
    refine ⟨Fx ∪ Fy, fun hmem ↦ (Finset.mem_union.mp hmem).elim hnx hny, ?_⟩
    have hsub1 : Submodule.span ℂ (muntzMonomialLp '' (Λ '' (Fx : Set ℕ))) ≤
        Submodule.span ℂ (muntzMonomialLp '' (Λ '' ((Fx ∪ Fy : Finset ℕ) : Set ℕ))) :=
      Submodule.span_mono (Set.image_mono (Set.image_mono
        (Finset.coe_subset.mpr Finset.subset_union_left)))
    have hsub2 : Submodule.span ℂ (muntzMonomialLp '' (Λ '' (Fy : Set ℕ))) ≤
        Submodule.span ℂ (muntzMonomialLp '' (Λ '' ((Fx ∪ Fy : Finset ℕ) : Set ℕ))) :=
      Submodule.span_mono (Set.image_mono (Set.image_mono
        (Finset.coe_subset.mpr Finset.subset_union_right)))
    exact Submodule.add_mem _ (hsub1 hFx) (hsub2 hFy)
  | smul c x _ ihx =>
    obtain ⟨F, hn, hF⟩ := ihx
    exact ⟨F, hn, Submodule.smul_mem _ c hF⟩

/-- Uniform positive lower bound on the distance from $t^{\lambda_n}$ to the closed span of
$\{t^{\lambda_k} : k \ne n\}$ in $L^2(0, 1)$. -/
theorem dist_muntzMonomialLp_closedSpan_ge {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n : ℕ)
    {v : UnitIntervalL2}
    (hv : v ∈ (Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n}))).topologicalClosure) :
    (muntzNormBound Λ n)⁻¹ ≤ ‖muntzMonomialLp (Λ n) - v‖ := by
  classical
  have hfin : ∀ Q ∈ Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n})),
      (muntzNormBound Λ n)⁻¹ ≤ ‖muntzMonomialLp (Λ n) - Q‖ := by
    intro Q hQ
    obtain ⟨F_idx, hn_F, hQ_idx⟩ := exists_finset_span_of_mem_span_without Λ n hQ
    let F : Finset ℕ := F_idx.image Λ
    have hμ_F : Λ n ∉ F := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨k, hk, hlk⟩ := hmem
      exact hn_F (hΛ.1.injective hlk ▸ hk)
    have hQ_mem : Q ∈ Submodule.span ℂ (muntzMonomialLp '' (F : Set ℕ)) := by
      have heq : (F : Set ℕ) = Λ '' (F_idx : Set ℕ) := by simp [F]
      rwa [heq]
    have hsq := dist_muntzMonomialLp_span_sq_ge hμ_F hQ_mem
    have hlog_eq :
        Real.exp (-2 * ((1 / 2 : ℝ) * Real.log (2 * (Λ n : ℝ) + 1) +
          ∑ k ∈ F_idx, muntzLogTerm Λ n k)) =
        (1 / ((2 * Λ n + 1 : ℕ) : ℝ)) *
          (∏ ν ∈ F, ((Λ n : ℝ) - (ν : ℝ)) / ((Λ n : ℝ) + (ν : ℝ) + 1)) ^ 2 := by
      have hpos_2n : (0 : ℝ) < 2 * (Λ n : ℝ) + 1 := by positivity
      have hprod_F :
          (∏ ν ∈ F, ((Λ n : ℝ) - (ν : ℝ)) / ((Λ n : ℝ) + (ν : ℝ) + 1)) ^ 2 =
          ∏ k ∈ F_idx, (((Λ n : ℝ) - (Λ k : ℝ)) / ((Λ n : ℝ) + (Λ k : ℝ) + 1)) ^ 2 := by
        dsimp only [F]
        rw [Finset.prod_image (fun a _ b _ hab ↦ hΛ.1.injective hab), Finset.prod_pow]
      rw [hprod_F]
      have hexp_sum :
          Real.exp (-2 * ∑ k ∈ F_idx, muntzLogTerm Λ n k) =
          ∏ k ∈ F_idx, (((Λ n : ℝ) - (Λ k : ℝ)) / ((Λ n : ℝ) + (Λ k : ℝ) + 1)) ^ 2 := by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkn : k ≠ n := fun h ↦ hn_F (h ▸ hk)
        rw [muntzLogTerm_apply_ne hkn]
        have hne : (Λ n : ℝ) ≠ (Λ k : ℝ) := by exact_mod_cast fun h ↦ hkn (hΛ.1.injective h).symm
        have habs_pos : 0 < |(Λ n : ℝ) - (Λ k : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hrat_pos : 0 < ((Λ n : ℝ) + (Λ k : ℝ) + 1) / |(Λ n : ℝ) - (Λ k : ℝ)| := by positivity
        rw [show -2 * Real.log (((Λ n : ℝ) + (Λ k : ℝ) + 1) / |(Λ n : ℝ) - (Λ k : ℝ)|) =
            Real.log ((((Λ n : ℝ) + (Λ k : ℝ) + 1) / |(Λ n : ℝ) - (Λ k : ℝ)|) ^ (-2 : ℤ)) by
          rw [Real.log_zpow]; push_cast; ring]
        rw [Real.exp_log (zpow_pos hrat_pos _), zpow_neg, zpow_two, ← sq, ← inv_pow, inv_div,
          div_pow, sq_abs, ← div_pow]
      have hexp1 : Real.exp (-2 * ((1 / 2 : ℝ) * Real.log (2 * (Λ n : ℝ) + 1))) =
          1 / ((2 * Λ n + 1 : ℕ) : ℝ) := by
        rw [show -2 * ((1 / 2 : ℝ) * Real.log (2 * (Λ n : ℝ) + 1)) =
            -Real.log (2 * (Λ n : ℝ) + 1) by ring, Real.exp_neg, Real.exp_log hpos_2n]
        push_cast; ring
      rw [mul_add, Real.exp_add, hexp1, hexp_sum]
    have hsum_le : ∑ k ∈ F_idx, muntzLogTerm Λ n k ≤ ∑' k : ℕ, muntzLogTerm Λ n k :=
      (summable_muntzLogTerm hΛ n).sum_le_tsum F_idx fun k _ ↦ muntzLogTerm_nonneg hΛ n k
    have hexp_le : ((muntzNormBound Λ n)⁻¹) ^ 2 ≤
        (1 / ((2 * Λ n + 1 : ℕ) : ℝ)) *
          (∏ ν ∈ F, ((Λ n : ℝ) - (ν : ℝ)) / ((Λ n : ℝ) + (ν : ℝ) + 1)) ^ 2 := by
      rw [← hlog_eq]
      dsimp only [muntzNormBound, muntzLogBound]
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      push_cast
      rw [Real.exp_le_exp]
      linarith
    have hsq_le : ((muntzNormBound Λ n)⁻¹) ^ 2 ≤ ‖muntzMonomialLp (Λ n) - Q‖ ^ 2 :=
      hexp_le.trans hsq
    have hnn1 : 0 ≤ (muntzNormBound Λ n)⁻¹ := inv_nonneg.mpr (muntzNormBound_pos Λ n).le
    have hnn2 : 0 ≤ ‖muntzMonomialLp (Λ n) - Q‖ := norm_nonneg _
    nlinarith
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv
  have hlim : ∃ seq : ℕ → UnitIntervalL2,
      (∀ m, seq m ∈ Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n}))) ∧
      Tendsto seq atTop (𝓝 v) := by
    rw [Metric.mem_closure_iff] at hv
    have hch : ∀ m : ℕ, ∃ q ∈ Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n})),
        dist v q < 1 / ((m : ℝ) + 1) :=
      fun m ↦ hv (1 / ((m : ℝ) + 1)) (by positivity)
    choose seq hseq_mem hseq_dist using hch
    refine ⟨seq, hseq_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [dist_comm]
    refine (hseq_dist m).le.trans_lt ?_
    calc 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hm 1)
      _ < ε := hM
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := hlim
  have hnorm_lim : Tendsto (fun m ↦ ‖muntzMonomialLp (Λ n) - seq m‖) atTop
      (𝓝 ‖muntzMonomialLp (Λ n) - v‖) :=
    (tendsto_const_nhds.sub hseq_lim).norm
  exact ge_of_tendsto hnorm_lim (Eventually.of_forall fun m ↦ hfin (seq m) (hseq_mem m))

private lemma card_factorial_le_prod {t : Finset ℕ} (ht : ∀ x ∈ t, 1 ≤ x) :
    t.card.factorial ≤ ∏ x ∈ t, x := by
  induction t using Finset.strongInduction with
  | H t ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp
    · let m : ℕ := t.max' hne
      have hm : m ∈ t := t.max'_mem hne
      have hcard_le : t.card ≤ m := by
        have hsub : t ⊆ Finset.Icc 1 m := fun x hx ↦
          Finset.mem_Icc.mpr ⟨ht x hx, Finset.le_max' t x hx⟩
        calc t.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
          _ = m := by simp
      have her_lt : t.erase m ⊂ t := Finset.erase_ssubset hm
      have hih : (t.erase m).card.factorial ≤ ∏ x ∈ t.erase m, x :=
        ih (t.erase m) her_lt fun x hx ↦ ht x (Finset.erase_subset _ _ hx)
      have her_card : (t.erase m).card = t.card - 1 := Finset.card_erase_of_mem hm
      have hmul_eq : t.card.factorial = t.card * (t.erase m).card.factorial := by
        rw [her_card]
        cases hc : t.card with
        | zero => exact False.elim (Nat.not_lt_zero 0 (hc ▸ Finset.card_pos.mpr hne))
        | succ k => simp [Nat.factorial_succ]
      rw [hmul_eq, ← Finset.mul_prod_erase t (fun x ↦ x) hm]
      exact Nat.mul_le_mul hcard_le hih

private lemma pow_div_four_le_factorial (L : ℕ) : ((L : ℝ) / 4) ^ L ≤ (L.factorial : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases eq_or_ne L 0 with rfl | hL
    · norm_num
    · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
      have hexp : (1 + 1 / (L : ℝ)) ^ L ≤ Real.exp 1 := by
        calc (1 + 1 / (L : ℝ)) ^ L ≤ (Real.exp (1 / (L : ℝ))) ^ L := by
              refine pow_le_pow_left₀ (by positivity) ?_ L
              linarith [Real.add_one_le_exp (1 / (L : ℝ))]
          _ = Real.exp ((L : ℝ) * (1 / (L : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel hL_pos.ne']
      have hexp4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hstep : (((L + 1 : ℕ) : ℝ) / 4) ^ (L + 1) =
          (((L + 1 : ℕ) : ℝ) / 4) * (1 + 1 / (L : ℝ)) ^ L * ((L : ℝ) / 4) ^ L := by
        have h1 : (((L + 1 : ℕ) : ℝ) / 4) = (1 + 1 / (L : ℝ)) * ((L : ℝ) / 4) := by
          push_cast; field_simp [hL_pos.ne']
        rw [pow_succ', h1, mul_pow]
        ring
      rw [hstep, Nat.factorial_succ, Nat.cast_mul]
      calc (((L + 1 : ℕ) : ℝ) / 4) * (1 + 1 / (L : ℝ)) ^ L * ((L : ℝ) / 4) ^ L
          ≤ (((L + 1 : ℕ) : ℝ) / 4) * 4 * (L.factorial : ℝ) := by
            gcongr
            exact hexp.trans hexp4
        _ = ((L + 1 : ℕ) : ℝ) * (L.factorial : ℝ) := by ring

private lemma injective_sum_log_div_le {s : Finset ℕ} {f : ℕ → ℕ} (hf_inj : Set.InjOn f s)
    (hf_pos : ∀ k ∈ s, 1 ≤ f k) {M : ℝ} (hM : 0 < M) :
    ∑ k ∈ s, Real.log (M / (f k : ℝ)) ≤
      (s.card : ℝ) * Real.log (4 * M / max (s.card : ℝ) 1) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hmax_eq : max (s.card : ℝ) 1 = (s.card : ℝ) :=
      max_eq_left (by exact_mod_cast Finset.card_pos.mpr hne)
    rw [hmax_eq]
    let t : Finset ℕ := s.image f
    have ht_card : t.card = s.card := Finset.card_image_of_injOn hf_inj
    have ht_pos : ∀ x ∈ t, 1 ≤ x := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact hf_pos k hk
    have hfact : (s.card.factorial : ℝ) ≤ ∏ k ∈ s, (f k : ℝ) := by
      have h1 : s.card.factorial ≤ ∏ x ∈ t, x := by
        rw [← ht_card]
        exact card_factorial_le_prod ht_pos
      have h2 : (∏ x ∈ t, x : ℕ) = ∏ k ∈ s, f k := Finset.prod_image hf_inj
      exact_mod_cast h1.trans_eq h2
    have hpow : ((s.card : ℝ) / 4) ^ s.card ≤ ∏ k ∈ s, (f k : ℝ) :=
      (pow_div_four_le_factorial s.card).trans hfact
    have hratio : ∏ k ∈ s, (M / (f k : ℝ)) = M ^ s.card / ∏ k ∈ s, (f k : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    have hsum_eq : ∑ k ∈ s, Real.log (M / (f k : ℝ)) =
        Real.log (∏ k ∈ s, (M / (f k : ℝ))) := by
      rw [Real.log_prod]
      intro k hk
      exact div_ne_zero hM.ne' (Nat.cast_pos.mpr (hf_pos k hk)).ne'
    have hle_prod : ∏ k ∈ s, (M / (f k : ℝ)) ≤ (4 * M / (s.card : ℝ)) ^ s.card := by
      rw [hratio]
      have hpow_pos : (0 : ℝ) < ((s.card : ℝ) / 4) ^ s.card := by positivity
      calc M ^ s.card / ∏ k ∈ s, (f k : ℝ)
          ≤ M ^ s.card / ((s.card : ℝ) / 4) ^ s.card :=
            div_le_div_of_nonneg_left (pow_nonneg hM.le _) hpow_pos hpow
        _ = (4 * M / (s.card : ℝ)) ^ s.card := by
            rw [← div_pow]
            congr 1
            field_simp [hs_pos.ne']
    have hprod_pos2 : 0 < ∏ k ∈ s, (M / (f k : ℝ)) :=
      Finset.prod_pos fun k hk ↦ div_pos hM (Nat.cast_pos.mpr (hf_pos k hk))
    calc ∑ k ∈ s, Real.log (M / (f k : ℝ))
        = Real.log (∏ k ∈ s, (M / (f k : ℝ))) := hsum_eq
      _ ≤ Real.log ((4 * M / (s.card : ℝ)) ^ s.card) := Real.log_le_log hprod_pos2 hle_prod
      _ = (s.card : ℝ) * Real.log (4 * M / (s.card : ℝ)) := by rw [Real.log_pow]

private lemma tendsto_mul_log_div_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log (16 / x)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝 (0 : ℝ)) (𝓝 (0 * Real.log 0)) :=
      Real.continuous_mul_log.tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  have h16 : Tendsto (fun x : ℝ ↦ x * Real.log 16) (𝓝[>] (0 : ℝ)) (𝓝 (0 * Real.log 16)) :=
    ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log 16 - x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using h16.sub h0
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  rw [Real.log_div (by positivity) hx0.ne']
  ring

private lemma tendsto_log_two_add_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (2 * x + 1) / x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    have hmul : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomp := (hmul.comp tendsto_inv_atTop_nhdsGT_zero).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp [div_eq_mul_inv, mul_comm]
  have h2 : Tendsto (fun x : ℝ ↦ 2 * x + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0, fun x hx ↦ by
      linarith [le_max_left b 0, le_max_right b 0]⟩
  have hcomp := h0.comp h2
  have h2x : Tendsto (fun x : ℝ ↦ 2 + 1 / x) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hprod : Tendsto (fun x : ℝ ↦ (Real.log (2 * x + 1) / (2 * x + 1)) * (2 + 1 / x))
      atTop (𝓝 0) := by
    simpa using hcomp.mul h2x
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h2x1 : 2 * x + 1 ≠ 0 := by positivity
  field_simp [hx.ne', h2x1]

private lemma tendsto_muntzLogBound_div {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) :
    Tendsto (fun n : ℕ ↦ muntzLogBound Λ n / (Λ n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη5 : 0 < η / 5 := by positivity
  obtain ⟨δ₀, hδ₀, hδ_log⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp tendsto_mul_log_div_zero (η / 5) hη5
  let δ : ℝ := min (min (δ₀ / 4) (η / (10 * (Real.log 5 + 1)))) (min 1 (η / 120))
  have hδ_pos : 0 < δ := by
    have hlog5 : 0 < Real.log 5 + 1 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
    positivity
  have h_sum_tail : ∃ K₀ : ℕ, ∑' j : ℕ, (1 : ℝ) / (Λ (j + K₀) : ℝ) < δ / 2 := by
    have hlim : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, (1 : ℝ) / (Λ (j + K) : ℝ)) atTop (𝓝 0) := by
      have hsum_add : ∀ K : ℕ,
          (∑ j ∈ Finset.range K, (1 : ℝ) / (Λ j : ℝ)) + ∑' j : ℕ, (1 : ℝ) / (Λ (j + K) : ℝ) =
          ∑' j : ℕ, (1 : ℝ) / (Λ j : ℝ) :=
        fun K ↦ hΛ.2.2.sum_add_tsum_nat_add K
      have heq : (fun K : ℕ ↦ ∑' j : ℕ, (1 : ℝ) / (Λ (j + K) : ℝ)) =
          fun K : ℕ ↦ (∑' j : ℕ, (1 : ℝ) / (Λ j : ℝ)) -
            ∑ j ∈ Finset.range K, (1 : ℝ) / (Λ j : ℝ) := by
        funext K; linarith [hsum_add K]
      rw [heq]
      have h0 := (tendsto_const_nhds (x := ∑' j : ℕ, (1 : ℝ) / (Λ j : ℝ))).sub
        hΛ.2.2.hasSum.tendsto_sum_nat
      simpa [sub_self] using h0
    obtain ⟨K₀, hK₀⟩ :=
      (hlim.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))).exists_forall_of_atTop
    exact ⟨K₀, hK₀ K₀ le_rfl⟩
  obtain ⟨K₀, hK₀⟩ := h_sum_tail
  have hK₀_fin : ∀ s : Finset ℕ, (∀ k ∈ s, K₀ ≤ k) →
      ∑ k ∈ s, (1 : ℝ) / (Λ k : ℝ) < δ / 2 := by
    intro s hs
    let s' : Finset ℕ := s.image (fun k ↦ k - K₀)
    have hinj : Set.InjOn (fun k ↦ k - K₀) s := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := hs a ha
      have hb' := hs b hb
      omega
    have hsum_eq : ∑ k ∈ s, (1 : ℝ) / (Λ k : ℝ) =
        ∑ j ∈ s', (1 : ℝ) / (Λ (j + K₀) : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (hs k hk)]
    rw [hsum_eq]
    have hle : ∑ j ∈ s', (1 : ℝ) / (Λ (j + K₀) : ℝ) ≤ ∑' j : ℕ, (1 : ℝ) / (Λ (j + K₀) : ℝ) :=
      (hΛ.2.2.comp_injective (add_left_injective K₀)).sum_le_tsum s' fun _ _ ↦ by positivity
    exact hle.trans_lt hK₀
  have hsmall_k : ∀ k : ℕ, 2 * K₀ ≤ k → (k : ℝ) < δ * (Λ k : ℝ) := by
    intro k hk
    let s : Finset ℕ := Finset.Ico K₀ (k + 1)
    have hs_ge : ∀ j ∈ s, K₀ ≤ j := fun j hj ↦ (Finset.mem_Ico.mp hj).1
    have hlt := hK₀_fin s hs_ge
    have hlb : (k + 1 - K₀ : ℕ) * ((1 : ℝ) / (Λ k : ℝ)) ≤ ∑ j ∈ s, (1 : ℝ) / (Λ j : ℝ) := by
      have hmem : ∀ j ∈ s, (1 : ℝ) / (Λ k : ℝ) ≤ (1 : ℝ) / (Λ j : ℝ) := fun j hj ↦ by
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        have hLj_pos : (0 : ℝ) < (Λ j : ℝ) := Nat.cast_pos.mpr (hΛ.pos j)
        exact div_le_div_of_nonneg_left zero_le_one hLj_pos (by exact_mod_cast hΛ.1.monotone hj_le)
      calc (k + 1 - K₀ : ℕ) * ((1 : ℝ) / (Λ k : ℝ))
          = ∑ _j ∈ s, (1 : ℝ) / (Λ k : ℝ) := by simp [s, Nat.card_Ico]
        _ ≤ ∑ j ∈ s, (1 : ℝ) / (Λ j : ℝ) := Finset.sum_le_sum hmem
    have hk2 : (k : ℝ) / 2 ≤ ((k + 1 - K₀ : ℕ) : ℝ) := by
      have h1 : k ≤ 2 * (k + 1 - K₀) := by omega
      exact_mod_cast (by linarith [show (k : ℝ) ≤ 2 * ((k + 1 - K₀ : ℕ) : ℝ) by exact_mod_cast h1])
    have hk_pos : (0 : ℝ) < (Λ k : ℝ) := Nat.cast_pos.mpr (hΛ.pos k)
    have hdiv : (k : ℝ) / (2 * (Λ k : ℝ)) < δ / 2 := by
      calc (k : ℝ) / (2 * (Λ k : ℝ)) = ((k : ℝ) / 2) * ((1 : ℝ) / (Λ k : ℝ)) := by ring
        _ ≤ ((k + 1 - K₀ : ℕ) : ℝ) * ((1 : ℝ) / (Λ k : ℝ)) :=
            mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ ≤ ∑ j ∈ s, (1 : ℝ) / (Λ j : ℝ) := hlb
        _ < δ / 2 := hlt
    rw [div_lt_iff₀ (by positivity)] at hdiv
    linarith
  have hlog_pre : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) * Real.log (2 * (Λ n : ℝ) + 1)) / (Λ n : ℝ))
      atTop (𝓝 0) := by
    have hΛ_top : Tendsto (fun n : ℕ ↦ (Λ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hΛ.1.tendsto_atTop
    have hcomp := tendsto_log_two_add_div_atTop.comp hΛ_top
    simpa [mul_div_assoc] using hcomp.const_mul (1 / 2 : ℝ)
  have hN1 : ∀ᶠ n : ℕ in atTop,
      ((1 / 2 : ℝ) * Real.log (2 * (Λ n : ℝ) + 1)) / (Λ n : ℝ) < η / 5 :=
    hlog_pre.eventually (gt_mem_nhds hη5)
  have hN2 : ∀ᶠ n : ℕ in atTop,
      (((2 * K₀ + 1 : ℕ) : ℝ) * Real.log 5) / (Λ n : ℝ) < η / 10 := by
    have hΛ_top : Tendsto (fun n : ℕ ↦ (Λ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hΛ.1.tendsto_atTop
    have hlim : Tendsto (fun n : ℕ ↦ (((2 * K₀ + 1 : ℕ) : ℝ) * Real.log 5) / (Λ n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hΛ_top
    exact hlim.eventually (gt_mem_nhds (by positivity : 0 < η / 10))
  have hN3 : ∀ᶠ n : ℕ in atTop, 2 * Λ K₀ < Λ n :=
    hΛ.1.tendsto_atTop.eventually_gt_atTop (2 * Λ K₀)
  have hN4 : ∀ᶠ n : ℕ in atTop, 2 ≤ Λ n :=
    hΛ.1.tendsto_atTop.eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := (hN1.and (hN2.and (hN3.and hN4))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hpre, hK0_div, hΛK0, hΛ2⟩ := hN n hn
  have hΛn_pos : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr (hΛ.pos n)
  have htsum_bound : ∑' k : ℕ, muntzLogTerm Λ n k ≤ (4 * η / 5) * (Λ n : ℝ) := by
    refine (summable_muntzLogTerm hΛ n).tsum_le_of_sum_le fun s ↦ ?_
    let s1 := s.filter (fun k ↦ 2 * Λ k ≤ Λ n)
    let s2 := s.filter (fun k ↦ Λ n < 2 * Λ k ∧ Λ k < Λ n)
    let s3 := s.filter (fun k ↦ Λ n < Λ k ∧ Λ k < 2 * Λ n)
    let s4 := s.filter (fun k ↦ 2 * Λ n ≤ Λ k)
    have hsplit : ∑ k ∈ s, muntzLogTerm Λ n k ≤
        (∑ k ∈ s1, muntzLogTerm Λ n k) + (∑ k ∈ s2, muntzLogTerm Λ n k) +
        (∑ k ∈ s3, muntzLogTerm Λ n k) + (∑ k ∈ s4, muntzLogTerm Λ n k) := by
      have hterm_le : ∀ k ∈ s, muntzLogTerm Λ n k ≤
          (if 2 * Λ k ≤ Λ n then muntzLogTerm Λ n k else 0) +
          (if Λ n < 2 * Λ k ∧ Λ k < Λ n then muntzLogTerm Λ n k else 0) +
          (if Λ n < Λ k ∧ Λ k < 2 * Λ n then muntzLogTerm Λ n k else 0) +
          (if 2 * Λ n ≤ Λ k then muntzLogTerm Λ n k else 0) := by
        intro k _
        by_cases h1 : 2 * Λ k ≤ Λ n
        · have h2 : ¬ (Λ n < 2 * Λ k ∧ Λ k < Λ n) := by omega
          have h3 : ¬ (Λ n < Λ k ∧ Λ k < 2 * Λ n) := by omega
          have h4 : ¬ (2 * Λ n ≤ Λ k) := by omega
          simp [h1, h2, h3, h4]
        · by_cases h2 : Λ k < Λ n
          · have h2' : Λ n < 2 * Λ k ∧ Λ k < Λ n := ⟨by omega, h2⟩
            have h3 : ¬ (Λ n < Λ k ∧ Λ k < 2 * Λ n) := by omega
            have h4 : ¬ (2 * Λ n ≤ Λ k) := by omega
            simp [h1, h2', h3, h4]
          · by_cases hkn : k = n
            · subst hkn; simp [muntzLogTerm]
            · have hgt : Λ n < Λ k := lt_of_le_of_ne (by omega) fun h ↦ hkn (hΛ.1.injective h.symm)
              by_cases h3 : Λ k < 2 * Λ n
              · have h3' : Λ n < Λ k ∧ Λ k < 2 * Λ n := ⟨hgt, h3⟩
                have h4 : ¬ (2 * Λ n ≤ Λ k) := by omega
                simp [h1, h2, h3', h4]
              · have h4 : 2 * Λ n ≤ Λ k := by omega
                simp [h1, h2, h3, h4]
      calc ∑ k ∈ s, muntzLogTerm Λ n k
          ≤ ∑ k ∈ s,
              ((if 2 * Λ k ≤ Λ n then muntzLogTerm Λ n k else 0) +
               (if Λ n < 2 * Λ k ∧ Λ k < Λ n then muntzLogTerm Λ n k else 0) +
               (if Λ n < Λ k ∧ Λ k < 2 * Λ n then muntzLogTerm Λ n k else 0) +
               (if 2 * Λ n ≤ Λ k then muntzLogTerm Λ n k else 0)) := Finset.sum_le_sum hterm_le
        _ = (∑ k ∈ s1, muntzLogTerm Λ n k) + (∑ k ∈ s2, muntzLogTerm Λ n k) +
            (∑ k ∈ s3, muntzLogTerm Λ n k) + (∑ k ∈ s4, muntzLogTerm Λ n k) := by
          simp only [Finset.sum_add_distrib, Finset.sum_filter, s1, s2, s3, s4]
    have hs1_bound : ∑ k ∈ s1, muntzLogTerm Λ n k ≤ (η / 5) * (Λ n : ℝ) := by
      have hterm : ∀ k ∈ s1, muntzLogTerm Λ n k ≤ Real.log 5 := by
        intro k hk
        have hlk : 2 * Λ k ≤ Λ n := (Finset.mem_filter.mp hk).2
        have hkn : k ≠ n := by
          rintro rfl
          have := hΛ.pos k
          omega
        rw [muntzLogTerm_apply_ne hkn]
        have hpos_diff : 0 < (Λ n : ℝ) - (Λ k : ℝ) :=
          sub_pos.mpr (by exact_mod_cast (by have := hΛ.pos k; omega : Λ k < Λ n))
        have habs : |(Λ n : ℝ) - (Λ k : ℝ)| = (Λ n : ℝ) - (Λ k : ℝ) := abs_of_pos hpos_diff
        rw [habs]
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hpos_diff]
        have h1 : (2 : ℝ) * (Λ k : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast hlk
        have h2 : (2 : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast hΛ2
        linarith
      have hcard : (s1.card : ℝ) ≤ ((2 * K₀ + 1 : ℕ) : ℝ) + δ * (Λ n : ℝ) := by
        have hsub : ∀ k ∈ s1, (k : ℝ) < (2 * K₀ : ℝ) + δ * (Λ n : ℝ) := by
          intro k hk
          have hlk : 2 * Λ k ≤ Λ n := (Finset.mem_filter.mp hk).2
          by_cases hk2 : k < 2 * K₀
          · have h1 : (k : ℝ) < (2 * K₀ : ℝ) := by exact_mod_cast hk2
            linarith [mul_nonneg hδ_pos.le hΛn_pos.le]
          · push Not at hk2
            have hlt := hsmall_k k hk2
            have hlkR : (Λ k : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast (by omega : Λ k ≤ Λ n)
            have hk_lt : (k : ℝ) < δ * (Λ n : ℝ) :=
              hlt.trans_le (mul_le_mul_of_nonneg_left hlkR hδ_pos.le)
            linarith [show (0 : ℝ) ≤ (2 * K₀ : ℝ) by positivity]
        have hsub_ceil : s1 ⊆ Finset.range (Nat.ceil ((2 * K₀ : ℝ) + δ * (Λ n : ℝ))) :=
          fun k hk ↦ Finset.mem_range.mpr (Nat.lt_ceil.mpr (hsub k hk))
        have hle_ceil : s1.card ≤ Nat.ceil ((2 * K₀ : ℝ) + δ * (Λ n : ℝ)) :=
          (Finset.card_le_card hsub_ceil).trans (by simp)
        have hceil_lt : (Nat.ceil ((2 * K₀ : ℝ) + δ * (Λ n : ℝ)) : ℝ) <
            (2 * K₀ : ℝ) + δ * (Λ n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hcast : ((2 * K₀ + 1 : ℕ) : ℝ) = (2 * K₀ : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        exact ((by exact_mod_cast hle_ceil : (s1.card : ℝ) ≤ _).trans hceil_lt.le).trans_eq
          (by ring)
      have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have h1 : (((2 * K₀ + 1 : ℕ) : ℝ) * Real.log 5) ≤ (η / 10) * (Λ n : ℝ) :=
        ((div_lt_iff₀ hΛn_pos).mp hK0_div).le
      have hδ_log5 : δ * Real.log 5 ≤ η / 10 := by
        have hle : δ ≤ η / (10 * (Real.log 5 + 1)) :=
          (min_le_left _ _).trans (min_le_right _ _)
        have hpos_den : 0 < Real.log 5 + 1 := by linarith
        calc δ * Real.log 5 ≤ (η / (10 * (Real.log 5 + 1))) * Real.log 5 :=
              mul_le_mul_of_nonneg_right hle hlog5_nn
          _ ≤ (η / (10 * (Real.log 5 + 1))) * (Real.log 5 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = η / 10 := by field_simp [hpos_den.ne']
      calc ∑ k ∈ s1, muntzLogTerm Λ n k
          ≤ ∑ _k ∈ s1, Real.log 5 := Finset.sum_le_sum hterm
        _ = (s1.card : ℝ) * Real.log 5 := by simp
        _ ≤ (((2 * K₀ + 1 : ℕ) : ℝ) + δ * (Λ n : ℝ)) * Real.log 5 :=
            mul_le_mul_of_nonneg_right hcard hlog5_nn
        _ = (((2 * K₀ + 1 : ℕ) : ℝ) * Real.log 5) + (δ * Real.log 5) * (Λ n : ℝ) := by ring
        _ ≤ (η / 10) * (Λ n : ℝ) + (η / 10) * (Λ n : ℝ) :=
            add_le_add h1 (mul_le_mul_of_nonneg_right hδ_log5 hΛn_pos.le)
        _ = (η / 5) * (Λ n : ℝ) := by ring
    have hs2_bound : ∑ k ∈ s2, muntzLogTerm Λ n k ≤ (η / 5) * (Λ n : ℝ) := by
      rcases s2.eq_empty_or_nonempty with h_emp | h_ne
      · rw [h_emp, Finset.sum_empty]; positivity
      · have hs2_pos : (0 : ℝ) < (s2.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h_ne)
        let f : ℕ → ℕ := fun k ↦ Λ n - Λ k
        have hf_inj : Set.InjOn f s2 := by
          intro a ha b hb hab
          have ha_lt : Λ a < Λ n := (Finset.mem_filter.mp ha).2.2
          have hb_lt : Λ b < Λ n := (Finset.mem_filter.mp hb).2.2
          have heq : Λ a = Λ b := by dsimp only [f] at hab; omega
          exact hΛ.1.injective heq
        have hf_pos : ∀ k ∈ s2, 1 ≤ f k := fun k hk ↦ by
          have hk_lt : Λ k < Λ n := (Finset.mem_filter.mp hk).2.2
          dsimp only [f]; omega
        have hterm_le : ∀ k ∈ s2,
            muntzLogTerm Λ n k ≤ Real.log ((3 * (Λ n : ℝ)) / (f k : ℝ)) := by
          intro k hk
          have hk_lt : Λ k < Λ n := (Finset.mem_filter.mp hk).2.2
          have hkn : k ≠ n := fun h ↦ by subst h; omega
          rw [muntzLogTerm_apply_ne hkn]
          have hdiff_pos : 0 < (Λ n : ℝ) - (Λ k : ℝ) :=
            sub_pos.mpr (by exact_mod_cast hk_lt)
          have habs : |(Λ n : ℝ) - (Λ k : ℝ)| = (f k : ℝ) := by
            rw [abs_of_pos hdiff_pos]
            dsimp only [f]
            rw [Nat.cast_sub hk_lt.le]
          rw [habs]
          refine Real.log_le_log (div_pos (by positivity) (Nat.cast_pos.mpr (hf_pos k hk))) ?_
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1 : (Λ k : ℝ) < (Λ n : ℝ) := by exact_mod_cast hk_lt
          have h2 : (1 : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast hΛ.pos n
          linarith
        have hsum_log : ∑ k ∈ s2, Real.log ((3 * (Λ n : ℝ)) / (f k : ℝ)) ≤
            (s2.card : ℝ) * Real.log (4 * (3 * (Λ n : ℝ)) / max (s2.card : ℝ) 1) :=
          injective_sum_log_div_le hf_inj hf_pos (by positivity)
        have hmax_eq : max (s2.card : ℝ) 1 = (s2.card : ℝ) :=
          max_eq_left (by exact_mod_cast Finset.card_pos.mpr h_ne)
        rw [hmax_eq] at hsum_log
        have hs2_geK : ∀ k ∈ s2, K₀ ≤ k := by
          intro k hk
          have h2lk : Λ n < 2 * Λ k := (Finset.mem_filter.mp hk).2.1
          have hlt : Λ K₀ < Λ k := by omega
          by_contra hltK
          push Not at hltK
          have hle := hΛ.1.monotone hltK.le
          omega
        have hx_pos : 0 < (s2.card : ℝ) / (Λ n : ℝ) := div_pos hs2_pos hΛn_pos
        have hx_lt_δ : (s2.card : ℝ) / (Λ n : ℝ) < δ := by
          have hsum_inv : ∑ _k ∈ s2, (1 : ℝ) / (Λ n : ℝ) ≤ ∑ k ∈ s2, (1 : ℝ) / (Λ k : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : Λ k < Λ n := (Finset.mem_filter.mp hk).2.2
            have hk_pos : (0 : ℝ) < (Λ k : ℝ) := Nat.cast_pos.mpr (hΛ.pos k)
            exact div_le_div_of_nonneg_left zero_le_one hk_pos (by exact_mod_cast hk_lt.le)
          have hlt_half := hK₀_fin s2 hs2_geK
          have heq_card : (s2.card : ℝ) / (Λ n : ℝ) = ∑ _k ∈ s2, (1 : ℝ) / (Λ n : ℝ) := by
            simp [div_eq_mul_inv]
          linarith
        have hx_lt_δ₀ : (s2.card : ℝ) / (Λ n : ℝ) < δ₀ := by
          have hδ_le : δ ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hx_dist := hδ_log (mem_Ioi.mpr hx_pos) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_δ₀)
        rw [Real.dist_eq, sub_zero] at hx_dist
        have hmul_log_lt : ((s2.card : ℝ) / (Λ n : ℝ)) *
            Real.log (16 / ((s2.card : ℝ) / (Λ n : ℝ))) < η / 5 :=
          (le_abs_self _).trans_lt hx_dist
        have hlog12 : Real.log (4 * (3 * (Λ n : ℝ)) / (s2.card : ℝ)) ≤
            Real.log (16 / ((s2.card : ℝ) / (Λ n : ℝ))) := by
          refine Real.log_le_log (by positivity) ?_
          rw [div_div_eq_mul_div, mul_comm (16 : ℝ) (Λ n : ℝ)]
          refine div_le_div_of_nonneg_right ?_ hs2_pos.le
          linarith
        calc ∑ k ∈ s2, muntzLogTerm Λ n k
            ≤ ∑ k ∈ s2, Real.log ((3 * (Λ n : ℝ)) / (f k : ℝ)) := Finset.sum_le_sum hterm_le
          _ ≤ (s2.card : ℝ) * Real.log (4 * (3 * (Λ n : ℝ)) / (s2.card : ℝ)) := hsum_log
          _ ≤ (s2.card : ℝ) * Real.log (16 / ((s2.card : ℝ) / (Λ n : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog12 hs2_pos.le
          _ = (((s2.card : ℝ) / (Λ n : ℝ)) * Real.log (16 / ((s2.card : ℝ) / (Λ n : ℝ)))) *
              (Λ n : ℝ) := by field_simp [hΛn_pos.ne']
          _ ≤ (η / 5) * (Λ n : ℝ) :=
              mul_le_mul_of_nonneg_right hmul_log_lt.le hΛn_pos.le
    have hs3_bound : ∑ k ∈ s3, muntzLogTerm Λ n k ≤ (η / 5) * (Λ n : ℝ) := by
      rcases s3.eq_empty_or_nonempty with h_emp | h_ne
      · rw [h_emp, Finset.sum_empty]; positivity
      · have hs3_pos : (0 : ℝ) < (s3.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h_ne)
        let f : ℕ → ℕ := fun k ↦ Λ k - Λ n
        have hf_inj : Set.InjOn f s3 := by
          intro a ha b hb hab
          have ha_gt : Λ n < Λ a := (Finset.mem_filter.mp ha).2.1
          have hb_gt : Λ n < Λ b := (Finset.mem_filter.mp hb).2.1
          have heq : Λ a = Λ b := by dsimp only [f] at hab; omega
          exact hΛ.1.injective heq
        have hf_pos : ∀ k ∈ s3, 1 ≤ f k := fun k hk ↦ by
          have hk_gt : Λ n < Λ k := (Finset.mem_filter.mp hk).2.1
          dsimp only [f]; omega
        have hterm_le : ∀ k ∈ s3,
            muntzLogTerm Λ n k ≤ Real.log ((4 * (Λ n : ℝ)) / (f k : ℝ)) := by
          intro k hk
          have hk_gt : Λ n < Λ k := (Finset.mem_filter.mp hk).2.1
          have hk_lt : Λ k < 2 * Λ n := (Finset.mem_filter.mp hk).2.2
          have hkn : k ≠ n := fun h ↦ by subst h; omega
          rw [muntzLogTerm_apply_ne hkn]
          have hdiff_pos : 0 < (Λ k : ℝ) - (Λ n : ℝ) :=
            sub_pos.mpr (by exact_mod_cast hk_gt)
          have habs : |(Λ n : ℝ) - (Λ k : ℝ)| = (f k : ℝ) := by
            rw [abs_sub_comm, abs_of_pos hdiff_pos]
            dsimp only [f]
            rw [Nat.cast_sub hk_gt.le]
          rw [habs]
          refine Real.log_le_log (div_pos (by positivity) (Nat.cast_pos.mpr (hf_pos k hk))) ?_
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1 : (Λ k : ℝ) < 2 * (Λ n : ℝ) := by exact_mod_cast hk_lt
          have h2 : (1 : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast hΛ.pos n
          linarith
        have hsum_log : ∑ k ∈ s3, Real.log ((4 * (Λ n : ℝ)) / (f k : ℝ)) ≤
            (s3.card : ℝ) * Real.log (4 * (4 * (Λ n : ℝ)) / max (s3.card : ℝ) 1) :=
          injective_sum_log_div_le hf_inj hf_pos (by positivity)
        have hmax_eq : max (s3.card : ℝ) 1 = (s3.card : ℝ) :=
          max_eq_left (by exact_mod_cast Finset.card_pos.mpr h_ne)
        rw [hmax_eq] at hsum_log
        have hs3_geK : ∀ k ∈ s3, K₀ ≤ k := by
          intro k hk
          have hlt : Λ n < Λ k := (Finset.mem_filter.mp hk).2.1
          have hlt2 : Λ K₀ < Λ k := by omega
          by_contra hltK
          push Not at hltK
          have hle := hΛ.1.monotone hltK.le
          omega
        have hx_pos : 0 < (s3.card : ℝ) / (Λ n : ℝ) := div_pos hs3_pos hΛn_pos
        have hx_lt_δ : (s3.card : ℝ) / (Λ n : ℝ) < δ := by
          have hsum_inv : ∑ _k ∈ s3, (1 : ℝ) / (2 * (Λ n : ℝ)) ≤ ∑ k ∈ s3, (1 : ℝ) / (Λ k : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : Λ k < 2 * Λ n := (Finset.mem_filter.mp hk).2.2
            have hk_pos : (0 : ℝ) < (Λ k : ℝ) := Nat.cast_pos.mpr (hΛ.pos k)
            exact div_le_div_of_nonneg_left zero_le_one hk_pos (by exact_mod_cast hk_lt.le)
          have hlt_half := hK₀_fin s3 hs3_geK
          have heq_card : (s3.card : ℝ) / (2 * (Λ n : ℝ)) =
              ∑ _k ∈ s3, (1 : ℝ) / (2 * (Λ n : ℝ)) := by
            simp [div_eq_mul_inv]
          have hdiv2 : (s3.card : ℝ) / (Λ n : ℝ) = 2 * ((s3.card : ℝ) / (2 * (Λ n : ℝ))) := by ring
          linarith
        have hx_lt_δ₀ : (s3.card : ℝ) / (Λ n : ℝ) < δ₀ := by
          have hδ_le : δ ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hx_dist := hδ_log (mem_Ioi.mpr hx_pos) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_δ₀)
        rw [Real.dist_eq, sub_zero] at hx_dist
        have hmul_log_lt : ((s3.card : ℝ) / (Λ n : ℝ)) *
            Real.log (16 / ((s3.card : ℝ) / (Λ n : ℝ))) < η / 5 :=
          (le_abs_self _).trans_lt hx_dist
        have hlog16 : 4 * (4 * (Λ n : ℝ)) / (s3.card : ℝ) =
            16 / ((s3.card : ℝ) / (Λ n : ℝ)) := by
          field_simp [hs3_pos.ne', hΛn_pos.ne']; ring
        calc ∑ k ∈ s3, muntzLogTerm Λ n k
            ≤ ∑ k ∈ s3, Real.log ((4 * (Λ n : ℝ)) / (f k : ℝ)) := Finset.sum_le_sum hterm_le
          _ ≤ (s3.card : ℝ) * Real.log (4 * (4 * (Λ n : ℝ)) / (s3.card : ℝ)) := hsum_log
          _ = (s3.card : ℝ) * Real.log (16 / ((s3.card : ℝ) / (Λ n : ℝ))) := by rw [hlog16]
          _ = (((s3.card : ℝ) / (Λ n : ℝ)) * Real.log (16 / ((s3.card : ℝ) / (Λ n : ℝ)))) *
              (Λ n : ℝ) := by field_simp [hΛn_pos.ne']
          _ ≤ (η / 5) * (Λ n : ℝ) :=
              mul_le_mul_of_nonneg_right hmul_log_lt.le hΛn_pos.le
    have hs4_bound : ∑ k ∈ s4, muntzLogTerm Λ n k ≤ (η / 5) * (Λ n : ℝ) := by
      have hs4_geK : ∀ k ∈ s4, K₀ ≤ k := by
        intro k hk
        have hge : 2 * Λ n ≤ Λ k := (Finset.mem_filter.mp hk).2
        have hlt : Λ K₀ < Λ k := by omega
        by_contra hltK
        push Not at hltK
        have hle := hΛ.1.monotone hltK.le
        omega
      have hterm_le : ∀ k ∈ s4, muntzLogTerm Λ n k ≤ (6 * (Λ n : ℝ)) * ((1 : ℝ) / (Λ k : ℝ)) := by
        intro k hk
        have hge : 2 * Λ n ≤ Λ k := (Finset.mem_filter.mp hk).2
        have hkn : k ≠ n := by
          rintro rfl
          have := hΛ.pos k
          omega
        rw [muntzLogTerm_apply_ne hkn]
        have hdiff_pos : 0 < (Λ k : ℝ) - (Λ n : ℝ) :=
          sub_pos.mpr (by exact_mod_cast (by have := hΛ.pos n; omega : Λ n < Λ k))
        have habs : |(Λ n : ℝ) - (Λ k : ℝ)| = (Λ k : ℝ) - (Λ n : ℝ) := by
          rw [abs_sub_comm, abs_of_pos hdiff_pos]
        rw [habs]
        have hrat : ((Λ n : ℝ) + (Λ k : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)) =
            1 + (2 * (Λ n : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)) := by
          field_simp [hdiff_pos.ne']; ring
        have hrat_pos : 0 < ((Λ n : ℝ) + (Λ k : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)) :=
          div_pos (by linarith [hΛn_pos, (Nat.cast_nonneg (Λ k) : (0 : ℝ) ≤ Λ k)]) hdiff_pos
        have hlog : Real.log (((Λ n : ℝ) + (Λ k : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ))) ≤
            (2 * (Λ n : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)) := by
          calc Real.log (((Λ n : ℝ) + (Λ k : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)))
              ≤ (((Λ n : ℝ) + (Λ k : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ))) - 1 :=
                Real.log_le_sub_one_of_pos hrat_pos
            _ = (2 * (Λ n : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)) := by rw [hrat]; ring
        have hhalf : (Λ k : ℝ) / 2 ≤ (Λ k : ℝ) - (Λ n : ℝ) := by
          have : (2 : ℝ) * (Λ n : ℝ) ≤ (Λ k : ℝ) := by exact_mod_cast hge
          linarith
        have h21 : 2 * (Λ n : ℝ) + 1 ≤ 3 * (Λ n : ℝ) := by
          have : (1 : ℝ) ≤ (Λ n : ℝ) := by exact_mod_cast hΛ.pos n
          linarith
        have hk_pos : (0 : ℝ) < (Λ k : ℝ) := Nat.cast_pos.mpr (hΛ.pos k)
        calc Real.log (((Λ n : ℝ) + (Λ k : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)))
            ≤ (2 * (Λ n : ℝ) + 1) / ((Λ k : ℝ) - (Λ n : ℝ)) := hlog
          _ ≤ (2 * (Λ n : ℝ) + 1) / ((Λ k : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
          _ ≤ (3 * (Λ n : ℝ)) / ((Λ k : ℝ) / 2) :=
              div_le_div_of_nonneg_right h21 (by positivity)
          _ = (6 * (Λ n : ℝ)) * ((1 : ℝ) / (Λ k : ℝ)) := by ring
      have hlt_half := hK₀_fin s4 hs4_geK
      have hδ_eta : 3 * δ ≤ η / 5 := by
        have hle : δ ≤ η / 120 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      calc ∑ k ∈ s4, muntzLogTerm Λ n k
          ≤ ∑ k ∈ s4, (6 * (Λ n : ℝ)) * ((1 : ℝ) / (Λ k : ℝ)) := Finset.sum_le_sum hterm_le
        _ = (6 * (Λ n : ℝ)) * ∑ k ∈ s4, (1 : ℝ) / (Λ k : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (6 * (Λ n : ℝ)) * (δ / 2) :=
            mul_le_mul_of_nonneg_left hlt_half.le (mul_nonneg (by norm_num) hΛn_pos.le)
        _ = (3 * δ) * (Λ n : ℝ) := by ring
        _ ≤ (η / 5) * (Λ n : ℝ) := mul_le_mul_of_nonneg_right hδ_eta hΛn_pos.le
    linarith
  have htot : muntzLogBound Λ n / (Λ n : ℝ) < η := by
    dsimp only [muntzLogBound]
    rw [add_div]
    have h2 : (∑' k : ℕ, muntzLogTerm Λ n k) / (Λ n : ℝ) ≤ 4 * η / 5 := by
      rw [div_le_iff₀ hΛn_pos]
      exact htsum_bound
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact htot
  · dsimp only [muntzLogBound]
    have hlog_nn : 0 ≤ Real.log (2 * (Λ n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [hΛn_pos])
    have htsum_nn : 0 ≤ ∑' k : ℕ, muntzLogTerm Λ n k :=
      tsum_nonneg fun k ↦ muntzLogTerm_nonneg hΛ n k
    positivity

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that
`muntzNormBound Λ n ≤ C * (1 + ε) ^ Λ n` for all $n \in \mathbb{N}$. -/
theorem exists_muntzNormBound_le_mul_pow {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, muntzNormBound Λ n ≤ C * (1 + ε) ^ Λ n := by
  let η : ℝ := Real.log (1 + ε)
  have hη : 0 < η := Real.log_pos (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_muntzLogBound_div hΛ) η hη
  let C : ℝ := 1 + ∑ n ∈ Finset.range N, muntzNormBound Λ n
  have hC : 0 < C := by
    have : 0 ≤ ∑ n ∈ Finset.range N, muntzNormBound Λ n :=
      Finset.sum_nonneg fun n _ ↦ (muntzNormBound_pos Λ n).le
    linarith
  refine ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : muntzNormBound Λ n ≤ C := by
      have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
      have hterm : muntzNormBound Λ n ≤ ∑ k ∈ Finset.range N, muntzNormBound Λ k :=
        Finset.single_le_sum (fun k _ ↦ (muntzNormBound_pos Λ k).le) hmem
      linarith
    have hpow : 1 ≤ (1 + ε) ^ Λ n := one_le_pow₀ (by linarith)
    calc muntzNormBound Λ n ≤ C := hle
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + ε) ^ Λ n := mul_le_mul_of_nonneg_left hpow hC.le
  · push Not at hn
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    have hle_eta : muntzLogBound Λ n / (Λ n : ℝ) ≤ η :=
      (le_abs_self _).trans hdist.le
    have hΛn_pos : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr (hΛ.pos n)
    have hle_mul : muntzLogBound Λ n ≤ (Λ n : ℝ) * η := by
      rw [mul_comm]
      exact (div_le_iff₀ hΛn_pos).mp hle_eta
    have hexp : muntzNormBound Λ n ≤ (1 + ε) ^ Λ n := by
      dsimp only [muntzNormBound]
      calc Real.exp (muntzLogBound Λ n)
          ≤ Real.exp ((Λ n : ℝ) * Real.log (1 + ε)) := Real.exp_le_exp.mpr hle_mul
        _ = (Real.exp (Real.log (1 + ε))) ^ Λ n := by rw [Real.exp_nat_mul]
        _ = (1 + ε) ^ Λ n := by rw [Real.exp_log (by linarith)]
    have hC1 : 1 ≤ C := by
      have : 0 ≤ ∑ k ∈ Finset.range N, muntzNormBound Λ k :=
        Finset.sum_nonneg fun k _ ↦ (muntzNormBound_pos Λ k).le
      linarith
    calc muntzNormBound Λ n ≤ 1 * (1 + ε) ^ Λ n := by simpa using hexp
      _ ≤ C * (1 + ε) ^ Λ n := mul_le_mul_of_nonneg_right hC1 (pow_nonneg (by linarith) _)

end Papers.arxiv_2606_01105

end
