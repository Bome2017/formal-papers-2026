module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_37584.ExistenceRimp

import all Papers.arxiv_2609_37584.ElasticSetting
import all Papers.arxiv_2609_37584.SettingBasic
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convergence of `(RIMP)` Interpolants (Theorem 2.6) and Examples 2.1--2.3

Formalization of Step 2 of Theorem 2.6 (`\label{thm:existence_rimp}`), Examples 2.1--2.3
(`\label{ex:stz}`, `\label{ex:quantized}`, `\label{ex:dislocations}` verifying
`\eqref{eq:Idiscrete}`), and the concrete 2D witness `existence_rimp_erratum1System`, from
Section 2 of Heiner Olbermann and Hidde Schönberger, *Formation of shear bands through discrete
localized plastic increments* (`arXiv:2609.37584v1`), verified under standard Lean axioms.

## Main declarations and source correspondence (`OlbermannSchonberger26.tex`, `arXiv:2609.37584v1`)

* **Theorem 2.6** (`\label{thm:existence_rimp}`, lines 767--885): `RimpConvergesWeakStar`,
  `existence_rimp`, `exists_isRimpSolution_and_converges`. In weak* jump-measure convergence,
  continuous dual-valued test functions `ψ` satisfy `ψ S.T = 0` (covering all `C_0((0, T); P*)` and
  `C_c((0, T); P*)` test functions in `BV((0, T); P)`), since a discrete jump at `t_{N-1}^N → T`
  concentrates at the excluded right endpoint of `J(p) ⊂ [0, T)`.
* **Yield-set coercivity**: `zero_mem_interior_unitBallYieldSet`,
  `exists_mul_integral_norm_le_Dcal`.
* **Example 2.1** (`\label{ex:stz}`, lines 573--583, 627): `stzAtom`, `stzAtom_coeFn_ae`,
  `stzIncrements`, `satisfiesIdiscrete_stzIncrements`.
* **Example 2.2** (`\label{ex:quantized}`, lines 585--591, 627): `quantizedIncrements`,
  `hasPositiveMinDissipation_quantizedIncrements`, `satisfiesIdiscrete_quantizedIncrements_inter`.
* **Example 2.3** (`\label{ex:dislocations}`, lines 595--609, 627): `regularizedDislocationAtom`,
  `regularizedDislocationAtom_coeFn_ae`, `dislocationIncrements`,
  `satisfiesIdiscrete_dislocationIncrements`.
* **Non-degenerate 2D witness**: `existence_rimp_erratum1System` (see `SettingBasic.lean` for
  Erratum 1 on `\label{def:ces}`, `\eqref{eq:EI}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_37584.ElastoPlasticity

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval NNReal Pointwise

/-! ### 1. Step-Function Telescoping and Piecewise Constant Limit Helpers -/

section RimpHelpers

private lemma tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mem_stepMinimizers_of_forall_I {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {p p' : PlasticitySpace S.Ω} (hp' : p' - p ∈ S.I)
    (hle : ∀ q ∈ S.I, Jcal S t p' + Dcal S (p' - p) ≤ Jcal S t (p + q) + Dcal S q) :
    p' ∈ stepMinimizers S t p := by
  rw [mem_stepMinimizers_iff]; intro ptilde
  rw [DcalI_of_mem S hp', ← EReal.coe_add]
  by_cases hmem : ptilde - p ∈ S.I
  · rw [DcalI_of_mem S hmem, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [add_sub_cancel] using hle (ptilde - p) hmem
  · rw [DcalI_of_not_mem S hmem, EReal.coe_add_top]; exact le_top

private lemma stepMinimizers_real_ineq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {p p' : PlasticitySpace S.Ω} (hmin : p' ∈ stepMinimizers S t p)
    {q : PlasticitySpace S.Ω} (hq : q ∈ S.I) :
    Jcal S t p' + Dcal S (p' - p) ≤ Jcal S t (p + q) + Dcal S q := by
  have hp' := (stepMinimizers_energy_drop S t hmin).1
  have h := (mem_stepMinimizers_iff S t p p').mp hmin (p + q)
  rwa [add_sub_cancel_left, DcalI_of_mem S hp', DcalI_of_mem S hq,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h

private lemma exists_grid_Ioc_mem {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Ioc 0 T) :
    ∃ k : Fin N, t ∈ Ioc (rimpGridTime T N k.1) (rimpGridTime T N (k.1 + 1)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_le : t * (N : ℝ) / T ≤ (N : ℝ) := by
    rw [div_le_iff₀ hT]; linarith [mul_le_mul_of_nonneg_right ht.2 hNp.le]
  have hc_pos : 1 ≤ Nat.ceil (t * (N : ℝ) / T) :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (mul_pos ht.1 hNp) hT))
  have hc_le : Nat.ceil (t * (N : ℝ) / T) ≤ N := Nat.ceil_le.mpr hx_le
  let kNat := Nat.ceil (t * (N : ℝ) / T) - 1
  refine ⟨⟨kNat, by omega⟩, ?_, ?_⟩
  · rw [rimpGridTime_def, div_lt_iff₀ hNp]
    exact (lt_div_iff₀ hT).mp (Nat.lt_ceil.mp (show kNat < Nat.ceil (t * (N : ℝ) / T) by omega))
  · rw [rimpGridTime_def, le_div_iff₀ hNp, show kNat + 1 = Nat.ceil (t * (N : ℝ) / T) by omega]
    exact (div_le_iff₀ hT).mp (Nat.le_ceil _)

private lemma sum_fin_lt_succ_eq {E : Type*} [AddCommGroup E] {ℓ : ℕ}
    (q : Fin ℓ → E) (m : ℕ) (hm : m < ℓ) :
    (∑ i : Fin ℓ, if i.1 < m + 1 then q i else 0) =
      (∑ i : Fin ℓ, if i.1 < m then q i else 0) + q ⟨m, hm⟩ := by
  let j : Fin ℓ := ⟨m, hm⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ite_eq_left (Nat.lt_succ_self m), ite_eq_right (Nat.lt_irrefl m), zero_add, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ m := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
  simp only [show i.1 < m + 1 ↔ i.1 < m by omega]

private lemma rimpSeq_telescope {E : Type*} [AddCommGroup E] {N ℓ : ℕ}
    (qSeq : Fin (N + 1) → E) (hcard : (rimpJumpIndices qSeq).card = ℓ) (m : Fin (N + 1)) :
    let idx := (rimpJumpIndices qSeq).orderEmbOfFin hcard
    qSeq m = qSeq 0 +
      ∑ i : Fin ℓ, if (idx i).1 < m.1 then qSeq (idx i).succ - qSeq (idx i).castSucc else 0 := by
  intro idx
  have hfull : ∀ k : ℕ, (hk : k ≤ N) → qSeq ⟨k, Nat.lt_succ_of_le hk⟩ =
      qSeq 0 + ∑ j : Fin N, if j.1 < k then qSeq j.succ - qSeq j.castSucc else 0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [sum_fin_lt_succ_eq _ k hk, ← add_assoc, ← ih (Nat.le_of_succ_le hk)]
      change qSeq (⟨k, hk⟩ : Fin N).succ = qSeq (⟨k, hk⟩ : Fin N).castSucc +
        (qSeq (⟨k, hk⟩ : Fin N).succ - qSeq (⟨k, hk⟩ : Fin N).castSucc)
      abel
  rw [show m = ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ m.isLt)⟩ from rfl,
    hfull m.1 (Nat.le_of_lt_succ m.isLt)]
  congr 1
  have hsub : (∑ j : Fin N, if j.1 < m.1 then qSeq j.succ - qSeq j.castSucc else 0) =
      ∑ j ∈ rimpJumpIndices qSeq, if j.1 < m.1 then qSeq j.succ - qSeq j.castSucc else 0 :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hnj ↦ by
      have heq : qSeq j.succ = qSeq j.castSucc := by
        by_contra hne; exact hnj ((mem_rimpJumpIndices_iff qSeq j).mpr hne)
      simp [heq]).symm
  exact hsub.trans ((congrArg (fun s ↦ ∑ j ∈ s,
    if j.1 < m.1 then qSeq j.succ - qSeq j.castSucc else 0)
    (Finset.map_orderEmbOfFin_univ _ hcard).symm).trans
    (Finset.sum_map Finset.univ idx.toEmbedding _))

private lemma rimpSeq_castSucc_orderEmb {E : Type*} [AddCommGroup E] {N ℓ : ℕ}
    (qSeq : Fin (N + 1) → E) (hcard : (rimpJumpIndices qSeq).card = ℓ) (j : Fin ℓ) :
    qSeq (((rimpJumpIndices qSeq).orderEmbOfFin hcard) j).castSucc = qSeq 0 +
      ∑ i : Fin ℓ, if i < j then
        qSeq (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).succ -
          qSeq (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).castSucc else 0 := by
  rw [rimpSeq_telescope qSeq hcard (((rimpJumpIndices qSeq).orderEmbOfFin hcard) j).castSucc]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_castSucc, ← Fin.lt_def, ((rimpJumpIndices qSeq).orderEmbOfFin hcard).lt_iff_lt]

private lemma rimpInterpolant_telescope {E : Type*} [AddCommGroup E] {T : ℝ} (hT : 0 < T)
    {N ℓ : ℕ} (hN : 1 ≤ N) (qSeq : Fin (N + 1) → E) (hcard : (rimpJumpIndices qSeq).card = ℓ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    rimpInterpolant T N qSeq t = qSeq 0 +
      ∑ i : Fin ℓ,
        if rimpGridTime T N (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).1 < t then
          qSeq (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).succ -
            qSeq (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).castSucc else 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [rimpInterpolant_zero]
    simp [fun i : Fin ℓ ↦ not_lt.mpr (rimpGridTime_mem_Icc hT.le hN
      (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).isLt.le).1]
  · obtain ⟨k, hk⟩ := exists_grid_Ioc_mem hT hN ⟨ht_pos, ht.2⟩
    rw [rimpInterpolant_Ioc hT hN qSeq k hk, rimpSeq_telescope qSeq hcard k.succ]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, show (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).1 < k.1 + 1 ↔
      rimpGridTime T N (((rimpJumpIndices qSeq).orderEmbOfFin hcard) i).1 < t from
      ⟨fun hlt ↦ (rimpGridTime_mono hT.le N (by omega)).trans_lt hk.1, fun hlt ↦ by
        by_contra hge
        exact not_lt.mpr (hk.2.trans (rimpGridTime_mono hT.le N (by omega))) hlt⟩]

private def stepSumPath {E : Type*} [AddCommGroup E] {ℓ : ℕ} (p₀ : E)
    (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → E) (t : ℝ) : E :=
  p₀ + ∑ i : Fin ℓ, if sLim i < t then qLim i else 0

private lemma stepSumPath_zero {E : Type*} [AddCommGroup E] {ℓ : ℕ} (p₀ : E)
    {sLim : Fin ℓ → ℝ} (hs : ∀ i, 0 ≤ sLim i) (qLim : Fin ℓ → E) :
    stepSumPath p₀ sLim qLim 0 = p₀ := by
  simp [stepSumPath, fun i ↦ not_lt.mpr (hs i)]

private lemma tendsto_stepSumPath_nhdsGT {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {ℓ : ℕ} (p₀ : E) (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → E) (t : ℝ) :
    Tendsto (stepSumPath p₀ sLim qLim) (𝓝[>] t)
      (𝓝 (p₀ + ∑ i : Fin ℓ, if sLim i ≤ t then qLim i else 0)) := by
  let R : Finset ℝ := (Finset.univ.image sLim).filter (t < ·)
  let b : ℝ := if h : R.Nonempty then R.min' h else t + 1
  have htb : t < b := by
    dsimp only [b]; split_ifs with h
    · exact (Finset.mem_filter.mp (R.min'_mem h)).2
    · linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT htb] with u hu
  dsimp only [stepSumPath]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [show sLim i ≤ t ↔ sLim i < u from ⟨fun h ↦ h.trans_lt hu.1, fun hlt ↦ by
    by_contra hgt
    have hm : sLim i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (by simp),
      not_le.mp hgt⟩
    have hle : b ≤ sLim i := by dsimp only [b]; rw [dite_eq_left ⟨_, hm⟩]; exact R.min'_le _ hm
    linarith [hu.2]⟩]

private lemma rightLimit_stepSumPath {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [T2Space E] {ℓ : ℕ} (p₀ : E) (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → E) (t : ℝ) :
    rightLimit (stepSumPath p₀ sLim qLim) t =
      p₀ + ∑ i : Fin ℓ, if sLim i ≤ t then qLim i else 0 :=
  rightLimit_eq_of_tendsto (tendsto_stepSumPath_nhdsGT p₀ sLim qLim t)

private lemma rightLimit_sub_stepSumPath {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [T2Space E] {ℓ : ℕ} (p₀ : E) (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → E) (t : ℝ) :
    rightLimit (stepSumPath p₀ sLim qLim) t - stepSumPath p₀ sLim qLim t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ sLim i = t), qLim i := by
  rw [rightLimit_stepSumPath, stepSumPath, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : sLim i < t
  · simp [hlt, hlt.le, hlt.ne]
  · by_cases heq : sLim i = t
    · simp [heq]
    · simp [hlt, heq, show ¬ (sLim i ≤ t) from fun h ↦ heq (le_antisymm h (not_lt.mp hlt))]

private lemma jumpSet_stepSumPath_subset {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [T2Space E] {ℓ : ℕ} (T : ℝ) (p₀ : E) (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → E) :
    jumpSet T (stepSumPath p₀ sLim qLim) ⊆ ((Finset.univ.image sLim : Finset ℝ) : Set ℝ) := by
  intro t ht; rw [mem_jumpSet_iff] at ht; by_contra hnot
  have hfilt : Finset.univ.filter (fun i : Fin ℓ ↦ sLim i = t) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ heq ↦
      hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩))
  have hsub := rightLimit_sub_stepSumPath p₀ sLim qLim t
  rw [hfilt, Finset.sum_empty] at hsub; exact ht.2 (sub_eq_zero.mp hsub).symm

private lemma isLeftContPiecewiseConst_stepSumPath {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [T2Space E] {ℓ : ℕ} (T : ℝ) (p₀ : E)
    (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → E) :
    IsLeftContPiecewiseConst T (stepSumPath p₀ sLim qLim) := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ⟨_, tendsto_stepSumPath_nhdsGT p₀ sLim qLim t⟩,
    (Finset.finite_toSet _).subset (jumpSet_stepSumPath_subset T p₀ sLim qLim),
    fun a b ha hab hb hdisj t ht ↦ ?_⟩
  · let L : Finset ℝ := (Finset.univ.image sLim).filter (· < t)
    let a : ℝ := if h : L.Nonempty then L.max' h else t - 1
    have hat : a < t := by
      dsimp only [a]; split_ifs with h
      · exact (Finset.mem_filter.mp (L.max'_mem h)).2
      · linarith
    rw [ContinuousWithinAt]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [(mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat, fun _ h ↦ ⟨h.1, h.2.2⟩⟩ :
      Ioc a t ∈ 𝓝[Icc 0 t] t)] with u hu
    dsimp only [stepSumPath]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [show sLim i < t ↔ sLim i < u from ⟨fun hlt ↦ by
      have hm : sLim i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (by simp), hlt⟩
      have hle : sLim i ≤ a := by
        dsimp only [a]; rw [dite_eq_left ⟨_, hm⟩]; exact L.le_max' _ hm
      exact hle.trans_lt hu.1, fun hlt ↦ hlt.trans_le hu.2⟩]
  · refine sub_eq_zero.mp ?_
    rw [rightLimit_stepSumPath, stepSumPath, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hrew : (∑ i : Fin ℓ, ((if sLim i < t then qLim i else 0) -
        if sLim i ≤ a then qLim i else 0)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ a < sLim i ∧ sLim i < t), qLim i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases ha_lt : a < sLim i
      · by_cases hlt_t : sLim i < t <;> simp [ha_lt, not_le.mpr ha_lt, hlt_t]
      · simp [ha_lt, not_lt.mp ha_lt, (not_lt.mp ha_lt).trans_lt ht.1]
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := sLim)
      (t := (Finset.univ.image sLim).filter (fun s ↦ a < s ∧ s < t)) (fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (by simp), (Finset.mem_filter.mp hi).2⟩)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs' := (Finset.mem_filter.mp hs).2
    have hEq : stepSumPath p₀ sLim qLim s = rightLimit (stepSumPath p₀ sLim qLim) s :=
      not_ne_iff.mp fun hne ↦ Set.disjoint_left.mp hdisj ⟨hs'.1, hs'.2.trans_le ht.2⟩
        ⟨⟨ha.trans hs'.1.le, hs'.2.trans_le (ht.2.trans hb)⟩, hne⟩
    have hfib : (Finset.univ.filter (fun i : Fin ℓ ↦ a < sLim i ∧ sLim i < t)).filter
        (fun i ↦ sLim i = s) = Finset.univ.filter (fun i : Fin ℓ ↦ sLim i = s) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hs', h⟩⟩
    rw [hfib, ← rightLimit_sub_stepSumPath p₀ sLim qLim s, hEq, sub_self]

private lemma tendsto_rimpJump_weakStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {ℓ : ℕ} (p₀ : E) {φ : ℕ → ℕ} (hφ_pos : ∀ m, 1 ≤ φ m)
    (pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → E)
    (hcard : ∀ m, (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).card = ℓ)
    {sLim : Fin ℓ → ℝ} (hsLim : ∀ i, sLim i ∈ Icc 0 T) (qLim : Fin ℓ → E)
    (hs_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦ rimpGridTime T (φ m)
      (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1))
      atTop (𝓝 (sLim i)))
    (hq_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦
      let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
      pSeq (φ m) (hφ_pos m) (idx i).succ - pSeq (φ m) (hφ_pos m) (idx i).castSucc)
      atTop (𝓝 (qLim i)))
    (ψ : ℝ → (E →L[ℝ] ℝ)) (hψ : Continuous ψ) (hψT : ψ T = 0) :
    Tendsto (fun m ↦ ∑ k ∈ rimpJumpIndices (pSeq (φ m) (hφ_pos m)),
        ψ (rimpGridTime T (φ m) k.1)
          (pSeq (φ m) (hφ_pos m) k.succ - pSeq (φ m) (hφ_pos m) k.castSucc))
      atTop (𝓝 (∑ s ∈ jumpFinset T (stepSumPath p₀ sLim qLim),
        ψ s (rightLimit (stepSumPath p₀ sLim qLim) s - stepSumPath p₀ sLim qLim s))) := by
  have hsum_eq : ∑ i : Fin ℓ, ψ (sLim i) (qLim i) =
      ∑ s ∈ jumpFinset T (stepSumPath p₀ sLim qLim),
        ψ s (rightLimit (stepSumPath p₀ sLim qLim) s - stepSumPath p₀ sLim qLim s) := by
    let S_img : Finset ℝ := Finset.univ.image sLim
    rw [← Finset.sum_fiberwise_of_maps_to (g := sLim) (t := S_img)
      (fun i _ ↦ Finset.mem_image_of_mem _ (by simp)), Finset.sum_congr rfl fun s _ ↦
        (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans
          (by rw [← map_sum, ← rightLimit_sub_stepSumPath p₀ sLim qLim s])]
    have hfin := (isLeftContPiecewiseConst_stepSumPath T p₀ sLim qLim).2.2.1
    have hsub : jumpFinset T (stepSumPath p₀ sLim qLim) ⊆ S_img := fun s hs ↦ by
      rw [← Finset.mem_coe, coe_jumpFinset_of_finite hfin] at hs
      exact Finset.mem_coe.mp (jumpSet_stepSumPath_subset T p₀ sLim qLim hs)
    symm; refine Finset.sum_subset hsub fun s hsS hsNotJ ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsS
    rcases eq_or_lt_of_le (hsLim i).2 with heq | hlt
    · rw [heq, hψT, zero_apply]
    · have hnot : sLim i ∉ jumpSet T (stepSumPath p₀ sLim qLim) := by
        rwa [← coe_jumpFinset_of_finite hfin, Finset.mem_coe]
      rw [not_ne_iff.mp fun hne ↦ hnot ⟨⟨(hsLim i).1, hlt⟩, hne⟩, sub_self, map_zero]
  have hfun : (fun m ↦ ∑ k ∈ rimpJumpIndices (pSeq (φ m) (hφ_pos m)),
        ψ (rimpGridTime T (φ m) k.1)
          (pSeq (φ m) (hφ_pos m) k.succ - pSeq (φ m) (hφ_pos m) k.castSucc)) =
      fun m ↦ ∑ i : Fin ℓ,
        let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
        ψ (rimpGridTime T (φ m) (idx i).1)
          (pSeq (φ m) (hφ_pos m) (idx i).succ - pSeq (φ m) (hφ_pos m) (idx i).castSucc) :=
    funext fun m ↦ by
      let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
      exact (congrArg (fun s ↦ ∑ k ∈ s, ψ (rimpGridTime T (φ m) k.1)
        (pSeq (φ m) (hφ_pos m) k.succ - pSeq (φ m) (hφ_pos m) k.castSucc))
        (Finset.map_orderEmbOfFin_univ _ (hcard m)).symm).trans
        (Finset.sum_map Finset.univ idx.toEmbedding _)
  rw [hfun, ← hsum_eq]
  exact tendsto_sum_finset Finset.univ fun i _ ↦
    (((hψ.comp continuous_fst).clm_apply continuous_snd).tendsto (sLim i, qLim i)).comp
      ((hs_tend i).prodMk_nhds (hq_tend i))

private lemma exists_subseq_const_card {M : ℕ} (c : ℕ → ℕ) (hc : ∀ m, c m ≤ M) :
    ∃ (ℓ : ℕ) (α : ℕ → ℕ), StrictMono α ∧ ∀ m, c (α m) = ℓ := by
  let f : ℕ → Fin (M + 1) := fun m ↦ ⟨c m, Nat.lt_succ_of_le (hc m)⟩
  obtain ⟨ℓ₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hinf' : (Set.ofPred (fun m : ℕ ↦ f m = ℓ₀)).Infinite := Set.infinite_coe_iff.mp hinf
  exact ⟨ℓ₀.1, Nat.nth (fun m : ℕ ↦ f m = ℓ₀), Nat.nth_strictMono hinf', fun m ↦
    congrArg Fin.val (Nat.nth_mem_of_infinite hinf' m)⟩

private lemma stepSumPath_tendsto_L1 {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {ℓ : ℕ} (p₀ : E) (fN : ℕ → ℝ → E) (sN : ℕ → Fin ℓ → ℝ) (qN : ℕ → Fin ℓ → E)
    {sLim : Fin ℓ → ℝ} {qLim : Fin ℓ → E} {R : ℝ} (hR : 0 ≤ R)
    (hfN_eq : ∀ m, ∀ t ∈ Icc 0 T, fN m t = stepSumPath p₀ (sN m) (qN m) t)
    (hq_bd : ∀ m (i : Fin ℓ), ‖qN m i‖ ≤ R) (hqLim_bd : ∀ i : Fin ℓ, ‖qLim i‖ ≤ R)
    (hp_ptwise : ∀ t ∈ Icc 0 T, t ∉ ((Finset.univ.image sLim : Finset ℝ) : Set ℝ) →
      Tendsto (fun m ↦ fN m t) atTop (𝓝 (stepSumPath p₀ sLim qLim t))) :
    Tendsto (fun m ↦ ∫ t in Icc 0 T, ‖fN m t - stepSumPath p₀ sLim qLim t‖) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hstep_meas : ∀ (s : Fin ℓ → ℝ) (q : Fin ℓ → E),
      AEStronglyMeasurable (stepSumPath p₀ s q) μ := fun s q ↦
    aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
      have heq : (fun t : ℝ ↦ if s i < t then q i else 0) = (Ioi (s i)).indicator (fun _ ↦ q i) :=
        funext fun t ↦ by by_cases h : s i < t <;> simp [h]
      rw [heq]; exact aestronglyMeasurable_const.indicator measurableSet_Ioi)
  have hmeas : ∀ m, AEStronglyMeasurable (fun t ↦ ‖fN m t - stepSumPath p₀ sLim qLim t‖) μ :=
    fun m ↦ (((hstep_meas (sN m) (qN m)).sub (hstep_meas sLim qLim)).norm).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change ‖stepSumPath p₀ (sN m) (qN m) t - stepSumPath p₀ sLim qLim t‖ = _
      rw [hfN_eq m t ht])
  have hite : ∀ (P : Prop) [Decidable P] (v : E), ‖v‖ ≤ R → ‖if P then v else 0‖ ≤ R :=
    fun _ _ v hv ↦ by split_ifs <;> simp [hv, hR]
  have hdom : ∀ m, ∀ᵐ t ∂μ,
      ‖‖fN m t - stepSumPath p₀ sLim qLim t‖‖ ≤ (ℓ : ℝ) * (2 * R) := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), hfN_eq m t ht]
    dsimp only [stepSumPath]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * R) fun i _ ↦
      (norm_sub_le _ _).trans ?_).trans_eq (by simp))
    linarith [hite (sN m i < t) _ (hq_bd m i), hite (sLim i < t) _ (hqLim_bd i)]
  have hae_lim : ∀ᵐ t ∂μ, Tendsto (fun m ↦ ‖fN m t - stepSumPath p₀ sLim qLim t‖) atTop (𝓝 0) := by
    let S_jump : Finset ℝ := Finset.univ.image sLim
    have hnotS_ae : ∀ᵐ t ∂μ, t ∉ (S_jump : Set ℝ) := by
      simpa [ae_iff] using le_antisymm ((Measure.restrict_apply_le _ _).trans
        ((Finset.finite_toSet S_jump).countable.measure_zero volume).le) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnotS_ae] with t ht htS
    simpa only [sub_self, norm_zero] using
      ((hp_ptwise t ht htS).sub (tendsto_const_nhds (x := stepSumPath p₀ sLim qLim t))).norm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ ↦ (ℓ : ℝ) * (2 * R)) hmeas (integrable_const _) hdom hae_lim

end RimpHelpers

/-! ### 2. Step 2 Convergence and Theorem 2.6 (`\label{thm:existence_rimp}`) -/

section RimpConvergence

/-- Weak* `BV` and jump-measure convergence of a subsequence `φ` of discrete `(RIMP)` interpolants
to a left-continuous piecewise constant path `p` with limiting jump set `S_jump` and uniform
total-variation bound `C`. -/
structure RimpConvergesWeakStar {n : ℕ} (S : ElastoPlasticSystem n) (p₀ : PlasticitySpace S.Ω)
    (pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω)
    (φ : ℕ → ℕ) (hφ_pos : ∀ m, 1 ≤ φ m) (S_jump : Finset ℝ)
    (p : ℝ → PlasticitySpace S.Ω) (C : ℝ≥0) : Prop where
  /-- The subsequence index map `φ` is strictly increasing. -/
  strictMono : StrictMono φ
  /-- All limiting jump times lie in `[0, T]`. -/
  jumpTimes_mem_Icc : ∀ s ∈ S_jump, s ∈ Icc 0 S.T
  /-- Initial condition `p 0 = p₀`. -/
  initial : p 0 = p₀
  /-- The limit path is left-continuous and piecewise constant with finitely many jumps. -/
  piecewiseConst : IsLeftContPiecewiseConst S.T p
  /-- The jump set of `p` is contained in `S_jump`. -/
  jumpSet_subset : jumpSet S.T p ⊆ (S_jump : Set ℝ)
  /-- Uniform `BV([0, T]; P)` total-variation bound along the subsequence. -/
  eVariationOn_le : ∀ m,
    eVariationOn (rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m))) (Icc 0 S.T) ≤ C
  /-- Strong pointwise convergence away from `S_jump`. -/
  tendsto_ptwise : ∀ t ∈ Icc 0 S.T, t ∉ (S_jump : Set ℝ) →
    Tendsto (fun m ↦ rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t) atTop (𝓝 (p t))
  /-- Strong `L¹([0, T]; P)` convergence. -/
  tendsto_L1 : Tendsto (fun m ↦ ∫ t in Icc 0 S.T,
      ‖rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t - p t‖) atTop (𝓝 0)
  /-- Weak* convergence of the discrete jump measures against continuous `P*`-valued test functions
  vanishing at `T`. -/
  tendsto_weakStar : ∀ ψ : ℝ → (PlasticitySpace S.Ω →L[ℝ] ℝ), Continuous ψ → ψ S.T = 0 →
    Tendsto (fun m ↦ ∑ k ∈ rimpJumpIndices (pSeq (φ m) (hφ_pos m)),
        ψ (rimpGridTime S.T (φ m) k.1)
          (pSeq (φ m) (hφ_pos m) k.succ - pSeq (φ m) (hφ_pos m) k.castSucc))
      atTop (𝓝 (∑ s ∈ jumpFinset S.T p, ψ s (rightLimit p s - p s)))

private lemma tendsto_Jcal_of_tendsto {n : ℕ} (S : ElastoPlasticSystem n) {tSeq : ℕ → ℝ} {t : ℝ}
    {pSeq : ℕ → PlasticitySpace S.Ω} {p : PlasticitySpace S.Ω} (ht : t ∈ Icc 0 S.T)
    (htSeq : ∀ m, tSeq m ∈ Icc 0 S.T) (ht_tend : Tendsto tSeq atTop (𝓝 t))
    (hp_tend : Tendsto pSeq atTop (𝓝 p)) :
    Tendsto (fun m ↦ Jcal S (tSeq m) (pSeq m)) atTop (𝓝 (Jcal S t p)) :=
  ((continuousOn_Jcal_uncurry S).continuousWithinAt ⟨ht, trivial⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_tend.prodMk_nhds hp_tend)
      (Eventually.of_forall fun m ↦ ⟨htSeq m, trivial⟩))

private lemma stepSumPath_global_stable {n : ℕ} (S : ElastoPlasticSystem n) {ℓ : ℕ}
    {p₀ : PlasticitySpace S.Ω} (hp₀ : p₀ ∈ stepMinimizers S 0 p₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_pos : ∀ m, 1 ≤ φ m)
    {pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω}
    (hrimp : ∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN))
    (hcard : ∀ m, (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).card = ℓ)
    {sLim : Fin ℓ → ℝ} {qLim : Fin ℓ → PlasticitySpace S.Ω}
    (hsLim_mem : ∀ i, sLim i ∈ Icc 0 S.T)
    (hs_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦ rimpGridTime S.T (φ m)
      (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1))
      atTop (𝓝 (sLim i)))
    (hpN_tend : ∀ t ∈ Icc 0 S.T, t ∉ ((Finset.univ.image sLim : Finset ℝ) : Set ℝ) →
      Tendsto (fun m ↦ rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t)
        atTop (𝓝 (stepSumPath p₀ sLim qLim t))) :
    ∀ t ∈ Icc 0 S.T,
      stepSumPath p₀ sLim qLim t ∈ stepMinimizers S t (stepSumPath p₀ sLim qLim t) := by
  let S_jump : Finset ℝ := Finset.univ.image sLim
  have hstep_div : Tendsto (fun m : ℕ ↦ S.T / (φ m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
  have hstab_open : ∀ t ∈ Ioo 0 S.T, t ∉ (S_jump : Set ℝ) →
      stepSumPath p₀ sLim qLim t ∈ stepMinimizers S t (stepSumPath p₀ sLim qLim t) := by
    intro t ht htS
    refine mem_stepMinimizers_of_forall_I S t (by rw [sub_self]; exact S.hI_zero) fun q' hq' ↦ ?_
    rw [sub_self, Dcal_zero S, add_zero]
    let kSeq : ℕ → Σ m, Fin (φ m) := fun m ↦
      ⟨m, (exists_grid_Ioc_mem S.hT (hφ_pos m) ⟨ht.1, ht.2.le⟩).choose⟩
    have hk_spec : ∀ m, t ∈ Ioc (rimpGridTime S.T (φ m) (kSeq m).2.1)
        (rimpGridTime S.T (φ m) ((kSeq m).2.1 + 1)) := fun m ↦
      (exists_grid_Ioc_mem S.hT (hφ_pos m) ⟨ht.1, ht.2.le⟩).choose_spec
    let tSeq : ℕ → ℝ := fun m ↦ rimpGridTime S.T (φ m) ((kSeq m).2.1 + 1)
    let pSeqAt : ℕ → PlasticitySpace S.Ω :=
      fun m ↦ rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t
    have htSeq_Icc : ∀ m, tSeq m ∈ Icc 0 S.T := fun m ↦
      rimpGridTime_mem_Icc S.hT.le (hφ_pos m) (Nat.succ_le_of_lt (kSeq m).2.isLt)
    have htSeq_tend : Tendsto tSeq atTop (𝓝 t) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hk_spec m).2)]
        linarith [(hk_spec m).1, rimpGridTime_succ_sub S.T (φ m) (kSeq m).2.1]) hstep_div)
    have hnot_jump : ∀ᶠ m in atTop, (kSeq m).2 ∉ rimpJumpIndices (pSeq (φ m) (hφ_pos m)) := by
      by_cases hℓ : ℓ = 0
      · filter_upwards with m hmem
        exact Finset.notMem_empty _ (Finset.card_eq_zero.mp ((hcard m).trans hℓ) ▸ hmem)
      · have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hℓ⟩⟩
        let D : Finset ℝ := Finset.univ.image fun i : Fin ℓ ↦ |sLim i - t|
        let δ : ℝ := D.min' (hne.image _)
        have hδ_pos : 0 < δ := (Finset.lt_min'_iff D (hne.image _)).mpr fun r hr ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
          exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦
            htS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)))
        have hev_s : ∀ᶠ m in atTop, ∀ i : Fin ℓ,
            |rimpGridTime S.T (φ m)
              (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1) -
              sLim i| < δ / 2 := eventually_all.mpr fun i ↦
          ((hs_tend i).eventually (Metric.ball_mem_nhds _ (half_pos hδ_pos))).mono fun m hm ↦ by
            simpa only [Metric.mem_ball, Real.dist_eq] using hm
        filter_upwards [hev_s, hstep_div.eventually (Iio_mem_nhds (half_pos hδ_pos))] with
            m hs_m hstep_m hmem
        obtain ⟨i, hi⟩ : (kSeq m).2 ∈
            Set.range ((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        have hsi : |rimpGridTime S.T (φ m) (kSeq m).2.1 - sLim i| < δ / 2 := by
          simpa only [hi] using hs_m i
        have hkt : |rimpGridTime S.T (φ m) (kSeq m).2.1 - t| ≤ S.T / (φ m : ℝ) := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hk_spec m).1.le)]
          linarith [(hk_spec m).2, rimpGridTime_succ_sub S.T (φ m) (kSeq m).2.1]
        linarith [D.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          abs_sub_le (sLim i) (rimpGridTime S.T (φ m) (kSeq m).2.1) t,
          abs_sub_comm (sLim i) (rimpGridTime S.T (φ m) (kSeq m).2.1)]
    have hineq : ∀ᶠ m in atTop,
        Jcal S (tSeq m) (pSeqAt m) ≤ Jcal S (tSeq m) (pSeqAt m + q') + Dcal S q' := by
      filter_upwards [hnot_jump] with m hnj
      have hEq_k : pSeq (φ m) (hφ_pos m) (kSeq m).2.succ =
          pSeq (φ m) (hφ_pos m) (kSeq m).2.castSucc := by
        by_contra hne; exact hnj ((mem_rimpJumpIndices_iff _ _).mpr hne)
      have hp_eq : pSeqAt m = pSeq (φ m) (hφ_pos m) (kSeq m).2.succ :=
        rimpInterpolant_Ioc S.hT (hφ_pos m) (pSeq (φ m) (hφ_pos m)) (kSeq m).2 (hk_spec m)
      have hmin := ((isRimpSolution_def S p₀ (φ m) (pSeq (φ m) (hφ_pos m))).mp
        (hrimp (φ m) (hφ_pos m))).2 (kSeq m).2
      rw [← hEq_k, ← hp_eq] at hmin
      have hreal := stepMinimizers_real_ineq S (tSeq m) hmin hq'
      rwa [sub_self, Dcal_zero S, add_zero] at hreal
    have hp_t := hpN_tend t ⟨ht.1.le, ht.2.le⟩ htS
    exact le_of_tendsto_of_tendsto
      (tendsto_Jcal_of_tendsto S ⟨ht.1.le, ht.2.le⟩ htSeq_Icc htSeq_tend hp_t)
      ((tendsto_Jcal_of_tendsto S ⟨ht.1.le, ht.2.le⟩ htSeq_Icc htSeq_tend
        (hp_t.add tendsto_const_nhds)).add tendsto_const_nhds) hineq
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [stepSumPath_zero p₀ (fun i ↦ (hsLim_mem i).1) qLim]; exact hp₀
  · refine mem_stepMinimizers_of_forall_I S t (by rw [sub_self]; exact S.hI_zero) fun q' hq' ↦ ?_
    rw [sub_self, Dcal_zero S, add_zero]
    let L : Finset ℝ := (S_jump.filter (· < t)) ∪ {0}
    have hL_ne : L.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩
    let a : ℝ := L.max' hL_ne
    have ha_nn : 0 ≤ a := L.le_max' 0 (Finset.mem_union_right _ (Finset.mem_singleton_self 0))
    have hat : a < t := by
      rcases Finset.mem_union.mp (L.max'_mem hL_ne) with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · have ha0 : a = 0 := Finset.mem_singleton.mp h2
        rw [ha0]; exact ht_pos
    have h_ev : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo a t := Ioo_mem_nhdsLT hat
    have hnhds_le : 𝓝[<] t ≤ 𝓝[Icc 0 S.T] t :=
      nhdsWithin_le_iff.mpr (h_ev.mono fun u hu ↦ ⟨ha_nn.trans hu.1.le, hu.2.le.trans ht.2⟩)
    refine le_of_tendsto_of_tendsto
      (((continuousOn_Jcal S (stepSumPath p₀ sLim qLim t)).continuousWithinAt ht).mono_left
        hnhds_le)
      ((((continuousOn_Jcal S (stepSumPath p₀ sLim qLim t + q')).continuousWithinAt ht).mono_left
        hnhds_le).add tendsto_const_nhds) (h_ev.mono fun u hu ↦ ?_)
    have hconst : stepSumPath p₀ sLim qLim u = stepSumPath p₀ sLim qLim t := by
      dsimp only [stepSumPath]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [show sLim i < u ↔ sLim i < t from ⟨fun h ↦ h.trans hu.2, fun h ↦
        (L.le_max' (sLim i) (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (by simp), h⟩))).trans_lt hu.1⟩]
    have hmin_u := hconst ▸ hstab_open u ⟨ha_nn.trans_lt hu.1, hu.2.trans_le ht.2⟩ fun huS ↦
      not_lt.mpr (L.le_max' u (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huS, hu.2⟩))) hu.1
    simpa only [sub_self, Dcal_zero S, add_zero] using stepMinimizers_real_ineq S u hmin_u hq'

private lemma stepSumPath_jump_step_min {n : ℕ} (S : ElastoPlasticSystem n) {ℓ : ℕ}
    {p₀ : PlasticitySpace S.Ω} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_pos : ∀ m, 1 ≤ φ m)
    {pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω}
    (hrimp : ∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN))
    (hcard : ∀ m, (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).card = ℓ)
    {sLim : Fin ℓ → ℝ} {qLim : Fin ℓ → PlasticitySpace S.Ω} (hqLim_mem : ∀ i, qLim i ∈ S.I)
    (hs_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦ rimpGridTime S.T (φ m)
      (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1))
      atTop (𝓝 (sLim i)))
    (hq_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦
      let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
      pSeq (φ m) (hφ_pos m) (idx i).succ - pSeq (φ m) (hφ_pos m) (idx i).castSucc)
      atTop (𝓝 (qLim i)))
    {t : ℝ} (ht_Icc : t ∈ Icc 0 S.T) (j : Fin ℓ) (hj_sLim : sLim j = t) :
    let rk : PlasticitySpace S.Ω := p₀ + ∑ i : Fin ℓ, if i < j then qLim i else 0
    rk + qLim j ∈ stepMinimizers S t rk := by
  intro rk
  refine mem_stepMinimizers_of_forall_I S t (by rw [add_sub_cancel_left]; exact hqLim_mem j)
    fun q' hq' ↦ ?_
  rw [add_sub_cancel_left]
  let idxN : ∀ m, Fin ℓ ↪o Fin (φ m) :=
    fun m ↦ (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
  let tN : ℕ → ℝ := fun m ↦ rimpGridTime S.T (φ m) ((idxN m j).1 + 1)
  let rN : ℕ → PlasticitySpace S.Ω := fun m ↦ pSeq (φ m) (hφ_pos m) (idxN m j).castSucc
  let qN : ℕ → PlasticitySpace S.Ω :=
    fun m ↦ pSeq (φ m) (hφ_pos m) (idxN m j).succ - pSeq (φ m) (hφ_pos m) (idxN m j).castSucc
  have htN_Icc : ∀ m, tN m ∈ Icc 0 S.T := fun m ↦
    rimpGridTime_mem_Icc S.hT.le (hφ_pos m) (Nat.succ_le_of_lt (idxN m j).isLt)
  have htN_tend : Tendsto tN atTop (𝓝 t) := by
    have heq : tN = fun m ↦ rimpGridTime S.T (φ m) (idxN m j).1 + S.T / (φ m : ℝ) :=
      funext fun m ↦ by dsimp only [tN]; linarith [rimpGridTime_succ_sub S.T (φ m) (idxN m j).1]
    rw [heq, ← add_zero t, ← hj_sLim]
    exact (hs_tend j).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
  have hrN_tend : Tendsto rN atTop (𝓝 rk) := by
    have heq : rN = fun m ↦ p₀ + ∑ i : Fin ℓ, if i < j then
        pSeq (φ m) (hφ_pos m) (idxN m i).succ - pSeq (φ m) (hφ_pos m) (idxN m i).castSucc
      else 0 := funext fun m ↦ by
      dsimp only [rN, idxN]
      rw [rimpSeq_castSucc_orderEmb (pSeq (φ m) (hφ_pos m)) (hcard m) j,
        ((isRimpSolution_def S p₀ (φ m) (pSeq (φ m) (hφ_pos m))).mp (hrimp (φ m) (hφ_pos m))).1]
    rw [heq]; refine tendsto_const_nhds.add (tendsto_sum_finset Finset.univ fun i _ ↦ ?_)
    by_cases hij : i < j
    · simp only [ite_eq_left hij]; exact hq_tend i
    · simp only [ite_eq_right hij]; exact tendsto_const_nhds
  refine le_of_tendsto_of_tendsto
    ((tendsto_Jcal_of_tendsto S ht_Icc htN_Icc htN_tend (hrN_tend.add (hq_tend j))).add
      ((continuous_Dcal S).tendsto (qLim j) |>.comp (hq_tend j)))
    ((tendsto_Jcal_of_tendsto S ht_Icc htN_Icc htN_tend (hrN_tend.add tendsto_const_nhds)).add
      tendsto_const_nhds) (Eventually.of_forall fun m ↦ ?_)
  change Jcal S (tN m) (rN m + qN m) + Dcal S (qN m) ≤ Jcal S (tN m) (rN m + q') + Dcal S q'
  have hreal := stepMinimizers_real_ineq S (tN m)
    (((isRimpSolution_def S p₀ (φ m) (pSeq (φ m) (hφ_pos m))).mp
      (hrimp (φ m) (hφ_pos m))).2 (idxN m j)) hq'
  have hadd_m : rN m + qN m = pSeq (φ m) (hφ_pos m) (idxN m j).succ := by dsimp only [rN, qN]; abel
  rwa [hadd_m]

private lemma stepSumPath_jump_mem_BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) {ℓ : ℕ}
    {p₀ : PlasticitySpace S.Ω} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_pos : ∀ m, 1 ≤ φ m)
    {pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω}
    (hrimp : ∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN))
    (hcard : ∀ m, (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).card = ℓ)
    {sLim : Fin ℓ → ℝ} {qLim : Fin ℓ → PlasticitySpace S.Ω}
    (hsLim_mono : Monotone sLim) (hqLim_mem : ∀ i, qLim i ∈ S.I) (hqLim_ne : ∀ i, qLim i ≠ 0)
    (hs_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦ rimpGridTime S.T (φ m)
      (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1))
      atTop (𝓝 (sLim i)))
    (hq_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦
      let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
      pSeq (φ m) (hφ_pos m) (idx i).succ - pSeq (φ m) (hφ_pos m) (idx i).castSucc)
      atTop (𝓝 (qLim i)))
    {t : ℝ} (ht : t ∈ jumpSet S.T (stepSumPath p₀ sLim qLim)) :
    ∃ m : ℕ, rightLimit (stepSumPath p₀ sLim qLim) t ∈
      BcalSeq S t (stepSumPath p₀ sLim qLim t) m := by
  let F : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ sLim i = t)
  have hF_ne : F.Nonempty := by
    by_contra hemp
    have hsub : rightLimit (stepSumPath p₀ sLim qLim) t - stepSumPath p₀ sLim qLim t =
        ∑ i ∈ F, qLim i := rightLimit_sub_stepSumPath p₀ sLim qLim t
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsub
    exact ht.2 (sub_eq_zero.mp hsub).symm
  let i₀ : Fin ℓ := F.min' hF_ne
  let i₁ : Fin ℓ := F.max' hF_ne
  have hi₀_eq : sLim i₀ = t := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
  have hi₁_eq : sLim i₁ = t := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
  have hi₀_le_i₁ : i₀.1 ≤ i₁.1 := F.min'_le i₁ (F.max'_mem hF_ne)
  let m : ℕ := i₁.1 + 1 - i₀.1
  let r : ℕ → PlasticitySpace S.Ω :=
    fun k ↦ p₀ + ∑ i : Fin ℓ, if i.1 < i₀.1 + k then qLim i else 0
  have hr0 : r 0 = stepSumPath p₀ sLim qLim t := by
    dsimp only [r, stepSumPath]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : i.1 < i₀.1 + 0 ↔ sLim i < t := by
      rw [Nat.add_zero]; constructor <;> intro hlt
      · exact lt_of_le_of_ne ((hsLim_mono hlt.le).trans_eq hi₀_eq) fun heq ↦
          not_lt.mpr (F.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hlt
      · by_contra hge
        exact not_lt.mpr (hi₀_eq.symm.trans_le (hsLim_mono (not_lt.mp hge))) hlt
    simp only [hiff]
  have hrm : r m = rightLimit (stepSumPath p₀ sLim qLim) t := by
    rw [rightLimit_stepSumPath]; dsimp only [r]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : i.1 < i₀.1 + m ↔ sLim i ≤ t := by
      rw [show i₀.1 + m = i₁.1 + 1 by dsimp only [m]; omega, Nat.lt_succ_iff]
      constructor <;> intro hle
      · exact (hsLim_mono hle).trans_eq hi₁_eq
      · by_contra hgt
        have hge : t ≤ sLim i := hi₁_eq.symm.trans_le (hsLim_mono (not_le.mp hgt).le)
        exact hgt (F.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm hle hge⟩))
    simp only [hiff]
  have hind : ∀ k : ℕ, k ≤ m → r k ∈ BcalSeq S t (stepSumPath p₀ sLim qLim t) k := by
    intro k
    induction k with
    | zero => intro _; rw [BcalSeq_zero, hr0]; rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hj_le_i₁ : i₀.1 + k ≤ i₁.1 := by dsimp only [m] at hk_lt; omega
      let j : Fin ℓ := ⟨i₀.1 + k, hj_le_i₁.trans_lt i₁.isLt⟩
      have hj_sLim : sLim j = t := le_antisymm
        ((hsLim_mono (Fin.le_def.mpr hj_le_i₁)).trans_eq hi₁_eq)
        (hi₀_eq.symm.trans_le (hsLim_mono (Fin.le_def.mpr (Nat.le_add_right i₀.1 k))))
      have hr_succ : r (k + 1) = r k + qLim j := by
        dsimp only [r]
        rw [← Nat.add_assoc, sum_fin_lt_succ_eq qLim (i₀.1 + k) j.isLt, add_assoc]
      have hmin : r (k + 1) ∈ stepMinimizers S t (r k) := hr_succ ▸
        stepSumPath_jump_step_min S hφ_mono hφ_pos hrimp hcard hqLim_mem hs_tend hq_tend
          ⟨ht.1.1, ht.1.2.le⟩ j hj_sLim
      have hne_step : r (k + 1) ≠ r k := fun heq ↦ hqLim_ne j (by
        simpa only [hr_succ, add_sub_cancel_left, sub_self] using congrArg (· - r k) heq)
      rw [BcalSeq_succ, Set.mem_iUnion]
      exact ⟨r k, Set.mem_iUnion.mpr ⟨ih (Nat.le_of_succ_le hk), hmin, hne_step⟩⟩
  exact ⟨m, hrm ▸ hind m le_rfl⟩

private lemma exists_rimp_convergent_data {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hdisc : SatisfiesIdiscrete S γ₀) (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0)
    {p₀ : PlasticitySpace S.Ω}
    (pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω)
    (hrimp : ∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN)) :
    ∃ (ℓ : ℕ) (φ : ℕ → ℕ) (hφ_pos : ∀ m, 1 ≤ φ m)
      (hcard : ∀ m, (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).card = ℓ)
      (sLim : Fin ℓ → ℝ) (qLim : Fin ℓ → PlasticitySpace S.Ω),
      StrictMono φ ∧ (∀ i, sLim i ∈ Icc 0 S.T) ∧ Monotone sLim ∧
      (∀ i, qLim i ∈ S.I) ∧ (∀ i, qLim i ≠ 0) ∧
      (∀ i : Fin ℓ, Tendsto (fun m ↦ rimpGridTime S.T (φ m)
        (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1))
        atTop (𝓝 (sLim i))) ∧
      (∀ i : Fin ℓ, Tendsto (fun m ↦
        let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
        pSeq (φ m) (hφ_pos m) (idx i).succ - pSeq (φ m) (hφ_pos m) (idx i).castSucc)
        atTop (𝓝 (qLim i))) := by
  have hdisc' := (satisfiesIdiscrete_def S γ₀).mp hdisc
  have hγ₀' := (hasPositiveMinDissipation_def S γ₀).mp hdisc'.1
  obtain ⟨M, hM⟩ := rimp_jumpFinset_card_bound S hdisc'.1 hf p₀
  obtain ⟨ℓ, α, hα_mono, hcard₀⟩ := exists_subseq_const_card
    (fun m ↦ (rimpJumpIndices (pSeq (m + 1) (Nat.succ_pos m))).card) fun m ↦ by
      rw [← card_jumpFinset_rimpInterpolant S.hT (Nat.succ_pos m) (pSeq (m + 1) (Nat.succ_pos m))]
      exact hM (m + 1) (Nat.succ_pos m) _ (hrimp (m + 1) (Nat.succ_pos m))
  let φ₀ : ℕ → ℕ := fun m ↦ α m + 1
  let hφ₀_pos : ∀ m, 1 ≤ φ₀ m := fun m ↦ Nat.succ_pos (α m)
  let idx₀ : ∀ m, Fin ℓ ↪o Fin (φ₀ m) :=
    fun m ↦ (rimpJumpIndices (pSeq (φ₀ m) (hφ₀_pos m))).orderEmbOfFin (hcard₀ m)
  let s₀ : ℕ → Fin ℓ → ℝ := fun m i ↦ rimpGridTime S.T (φ₀ m) (idx₀ m i).1
  let q₀ : ℕ → Fin ℓ → PlasticitySpace S.Ω :=
    fun m i ↦ pSeq (φ₀ m) (hφ₀_pos m) (idx₀ m i).succ - pSeq (φ₀ m) (hφ₀_pos m) (idx₀ m i).castSucc
  have hsq_mem : ∀ m, (s₀ m, q₀ m) ∈ (Set.univ.pi fun _ : Fin ℓ ↦ Icc 0 S.T) ×ˢ
      (Set.univ.pi fun _ : Fin ℓ ↦ S.I) := fun m ↦
    ⟨fun i _ ↦ rimpGridTime_mem_Icc S.hT.le (hφ₀_pos m) (idx₀ m i).isLt.le,
     fun i _ ↦ (stepMinimizers_energy_drop S (rimpGridTime S.T (φ₀ m) ((idx₀ m i).1 + 1))
       (((isRimpSolution_def S p₀ (φ₀ m) (pSeq (φ₀ m) (hφ₀_pos m))).mp
         (hrimp (φ₀ m) (hφ₀_pos m))).2 (idx₀ m i))).1⟩
  obtain ⟨⟨sLim, qLim⟩, hLim_mem, σ, hσ_mono, hσ_tend⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ hdisc'.2)).tendsto_subseq hsq_mem
  have hs_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦ s₀ (σ m) i) atTop (𝓝 (sLim i)) := fun i ↦
    ((continuous_apply i).comp continuous_fst).tendsto (sLim, qLim) |>.comp hσ_tend
  have hq_tend : ∀ i : Fin ℓ, Tendsto (fun m ↦ q₀ (σ m) i) atTop (𝓝 (qLim i)) := fun i ↦
    ((continuous_apply i).comp continuous_snd).tendsto (sLim, qLim) |>.comp hσ_tend
  have hqLim_ne : ∀ i : Fin ℓ, qLim i ≠ 0 := fun i h0 ↦ by
    have hlim_ge := ge_of_tendsto ((continuous_Dcal S).tendsto (qLim i) |>.comp (hq_tend i))
      (Eventually.of_forall fun m ↦ hγ₀'.2 _ ((hsq_mem (σ m)).2 i trivial) (sub_ne_zero.mpr
        ((mem_rimpJumpIndices_iff _ _).mp (Finset.orderEmbOfFin_mem _ (hcard₀ (σ m)) i))))
    rw [h0, Dcal_zero S] at hlim_ge; linarith [hγ₀'.1]
  exact ⟨ℓ, φ₀ ∘ σ, fun m ↦ hφ₀_pos (σ m), fun m ↦ hcard₀ (σ m), sLim, qLim,
    (hα_mono.add_const 1).comp hσ_mono, fun i ↦ hLim_mem.1 i trivial,
    fun i j hij ↦ le_of_tendsto_of_tendsto (hs_tend i) (hs_tend j) (Eventually.of_forall fun m ↦
      rimpGridTime_mono S.hT.le (φ₀ (σ m)) ((idx₀ (σ m)).monotone hij)),
    fun i ↦ hLim_mem.2 i trivial, hqLim_ne, hs_tend, hq_tend⟩

/-- Convergence of discrete `(RIMP)` interpolants: under `SatisfiesIdiscrete S γ₀`, vanishing
body forces `f ≡ 0`, and initial stability `p₀ ∈ stepMinimizers S 0 p₀`, any family of discrete
`(RIMP)` solutions admits a subsequence whose left-continuous interpolants converge weakly* in
`BV([0, T]; P)` (in the sense of `RimpConvergesWeakStar`) to a `ConstrainedEnergeticSolution S p`
with `p 0 = p₀`. -/
theorem existence_rimp {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hdisc : SatisfiesIdiscrete S γ₀) (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0)
    {p₀ : PlasticitySpace S.Ω} (hp₀ : p₀ ∈ stepMinimizers S 0 p₀)
    (pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω)
    (hrimp : ∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN)) :
    ∃ (φ : ℕ → ℕ) (hφ_pos : ∀ m, 1 ≤ φ m) (S_jump : Finset ℝ)
      (p : ℝ → PlasticitySpace S.Ω) (C : ℝ≥0),
      RimpConvergesWeakStar S p₀ pSeq φ hφ_pos S_jump p C ∧
      ConstrainedEnergeticSolution S p := by
  have hdisc' := (satisfiesIdiscrete_def S γ₀).mp hdisc
  obtain ⟨C, hC⟩ := rimp_eVariationOn_bound S hdisc hf p₀
  obtain ⟨ℓ, φ, hφ_pos, hcard, sLim, qLim, hφ_mono, hsLim_mem, hsLim_mono, hqLim_mem, hqLim_ne,
    hs_tend, hq_tend⟩ := exists_rimp_convergent_data S hdisc hf pSeq hrimp
  let sN : ℕ → Fin ℓ → ℝ := fun m i ↦
    rimpGridTime S.T (φ m) (((rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m) i).1)
  let qN : ℕ → Fin ℓ → PlasticitySpace S.Ω := fun m i ↦
    let idx := (rimpJumpIndices (pSeq (φ m) (hφ_pos m))).orderEmbOfFin (hcard m)
    pSeq (φ m) (hφ_pos m) (idx i).succ - pSeq (φ m) (hφ_pos m) (idx i).castSucc
  have hfN_eq : ∀ m, ∀ t ∈ Icc 0 S.T,
      rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t = stepSumPath p₀ (sN m) (qN m) t :=
    fun m t ht ↦ by
      rw [rimpInterpolant_telescope S.hT (hφ_pos m) (pSeq (φ m) (hφ_pos m)) (hcard m) ht,
        ((isRimpSolution_def S p₀ (φ m) (pSeq (φ m) (hφ_pos m))).mp (hrimp (φ m) (hφ_pos m))).1]
      rfl
  let S_jump : Finset ℝ := Finset.univ.image sLim
  let p : ℝ → PlasticitySpace S.Ω := stepSumPath p₀ sLim qLim
  have hp_ptwise : ∀ t ∈ Icc 0 S.T, t ∉ (S_jump : Set ℝ) →
      Tendsto (fun m ↦ rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t) atTop (𝓝 (p t)) := by
    intro t ht htS
    rw [show (fun m ↦ rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m)) t) =
      fun m ↦ stepSumPath p₀ (sN m) (qN m) t from funext fun m ↦ hfN_eq m t ht]
    refine tendsto_const_nhds.add (tendsto_sum_finset Finset.univ fun i _ ↦ ?_)
    rcases lt_or_gt_of_ne (fun h ↦ htS (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, by simp, h⟩))) with hlt | hgt
    · rw [ite_eq_left hlt]
      exact (hq_tend i).congr' ((hs_tend i).eventually (Iio_mem_nhds hlt) |>.mono fun m hm ↦
        (ite_eq_left hm).symm)
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact tendsto_const_nhds.congr' ((hs_tend i).eventually (Ioi_mem_nhds hgt) |>.mono fun m hm ↦
        (ite_eq_right (not_lt.mpr hm.le)).symm)
  obtain ⟨R₀, hR₀⟩ := hdisc'.2.isBounded.subset_closedBall (0 : PlasticitySpace S.Ω)
  have hR_bd : ∀ q ∈ S.I, ‖q‖ ≤ max R₀ 0 := fun q hq ↦
    (mem_closedBall_zero_iff.mp (hR₀ hq)).trans (le_max_left R₀ 0)
  have hp_L1 := stepSumPath_tendsto_L1 p₀
    (fun m ↦ rimpInterpolant S.T (φ m) (pSeq (φ m) (hφ_pos m))) sN qN (le_max_right R₀ 0) hfN_eq
    (fun m i ↦ hR_bd _ (stepMinimizers_energy_drop S _
      (((isRimpSolution_def S p₀ (φ m) (pSeq (φ m) (hφ_pos m))).mp
        (hrimp (φ m) (hφ_pos m))).2 _)).1) (fun i ↦ hR_bd _ (hqLim_mem i)) hp_ptwise
  have hpw := isLeftContPiecewiseConst_stepSumPath S.T p₀ sLim qLim
  have hstab := stepSumPath_global_stable S hp₀ hφ_mono hφ_pos hrimp hcard hsLim_mem hs_tend
    hp_ptwise
  have hces : ConstrainedEnergeticSolution S p := by
    rw [constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal S hdisc'.1 hf hpw hstab]
    intro t ht
    obtain ⟨_, _, hempty⟩ := exists_BcalSeq_eq_empty S hdisc'.1 (hf t ⟨ht.1.1, ht.1.2.le⟩) (p t)
    rw [mem_Acal_iff_of_BcalSeq_eq_empty S t (p t) hempty]
    exact ⟨rightLimit_mem_stepMinimizers S hpw hstab ht,
      stepSumPath_jump_mem_BcalSeq S hφ_mono hφ_pos hrimp hcard hsLim_mono hqLim_mem hqLim_ne
        hs_tend hq_tend ht⟩
  refine ⟨φ, hφ_pos, S_jump, p, C, ⟨hφ_mono, fun s hs ↦ ?_,
    stepSumPath_zero p₀ (fun i ↦ (hsLim_mem i).1) qLim, hpw,
    jumpSet_stepSumPath_subset S.T p₀ sLim qLim,
    fun m ↦ (hC (φ m) (hφ_pos m) (pSeq (φ m) (hφ_pos m)) (hrimp (φ m) (hφ_pos m))).1,
    hp_ptwise, hp_L1, fun ψ hψ hψT ↦
      tendsto_rimpJump_weakStar p₀ hφ_pos pSeq hcard hsLim_mem qLim hs_tend hq_tend ψ hψ hψT⟩, hces⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact hsLim_mem i

/-- Combined existence and convergence of discrete `(RIMP)` solutions: there exists a family of
discrete `(RIMP)` solutions for all `N ≥ 1`, and a subsequence of its left-continuous interpolants
converges weakly* in `BV([0, T]; P)` to a `ConstrainedEnergeticSolution`. -/
theorem exists_isRimpSolution_and_converges {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hdisc : SatisfiesIdiscrete S γ₀) (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0)
    {p₀ : PlasticitySpace S.Ω} (hp₀ : p₀ ∈ stepMinimizers S 0 p₀) :
    ∃ (pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω),
      (∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN)) ∧
      ∃ (φ : ℕ → ℕ) (hφ_pos : ∀ m, 1 ≤ φ m) (S_jump : Finset ℝ)
        (p : ℝ → PlasticitySpace S.Ω) (C : ℝ≥0),
        RimpConvergesWeakStar S p₀ pSeq φ hφ_pos S_jump p C ∧
        ConstrainedEnergeticSolution S p :=
  have hI : IsCompact S.I := ((satisfiesIdiscrete_def S γ₀).mp hdisc).2
  let pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace S.Ω :=
    fun N _ ↦ (exists_isRimpSolution S hI p₀ N).choose
  have hrimp : ∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution S p₀ N (pSeq N hN) :=
    fun N _ ↦ (exists_isRimpSolution S hI p₀ N).choose_spec
  ⟨pSeq, hrimp, existence_rimp S hdisc hf hp₀ pSeq hrimp⟩

end RimpConvergence

/-! ### 3. Examples 2.1, 2.2, and 2.3 (`\label{ex:stz}`, `\label{ex:quantized}`,
`\label{ex:dislocations}`) -/

section Examples

/-- `0` lies in the interior of the unit-ball yield set `unitBallYieldSet n`. -/
theorem zero_mem_interior_unitBallYieldSet (n : ℕ) :
    (0 : SymDevMatrix n) ∈ interior (unitBallYieldSet n : Set (SymDevMatrix n)) :=
  mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds (0 : SymDevMatrix n) one_pos)

/-- Coercivity of `Dcal S` with respect to the `L¹(Ω)` norm whenever `0 ∈ interior S.K`. -/
theorem exists_mul_integral_norm_le_Dcal {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : (0 : SymDevMatrix n) ∈ interior (S.K : Set (SymDevMatrix n))) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : PlasticitySpace S.Ω,
      r * ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), ‖q x‖ ≤ Dcal S q := by
  have := S.isFiniteMeasure
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  let r : ℝ := ε / 2
  have hpt : ∀ M : SymDevMatrix n, r * ‖M‖ ≤ supportGauge S.K M := fun M ↦ by
    by_cases hM : M = 0
    · subst hM; rw [norm_zero, mul_zero, supportGauge_zero]
    · have hMpos : 0 < ‖M‖ := norm_pos_iff.mpr hM
      have hN_mem : (r / ‖M‖) • M ∈ S.K :=
        ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball) (by
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (div_nonneg (half_pos hε).le hMpos.le),
            div_mul_cancel₀ r hMpos.ne'])
      have hinner : ⟪M, (r / ‖M‖) • M⟫_ℝ = r * ‖M‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hMpos.ne']
      exact hinner ▸ inner_le_supportGauge S.K M hN_mem
  refine ⟨r, half_pos hε, fun q ↦ ?_⟩
  rw [Dcal_def, ← integral_const_mul]
  exact integral_mono ((((Lp.memLp q).integrable one_le_two).norm).const_mul r)
    (integrable_supportGauge S q) fun x ↦ hpt (q x)

/-- Elementary spherical shear transformation zone increment `γ₀ 1_{B_δ(y)} (μ ⊙ ν)` in
`PlasticitySpace Ω`. -/
def stzAtom {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (γ₀ δ : ℝ)
    (μ ν y : EuclideanSpace ℝ (Fin n)) : PlasticitySpace Ω :=
  indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ))
    (lt_of_le_of_lt (Measure.restrict_apply_le _ (Metric.ball y δ))
      isBounded_ball.measure_lt_top).ne
    (γ₀ • rankOneSymDev μ ν)

/-- Almost-everywhere evaluation of `stzAtom`. -/
theorem stzAtom_coeFn_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (γ₀ δ : ℝ)
    (μ ν y : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      stzAtom Ω γ₀ δ μ ν y x =
        (Metric.ball y δ).indicator (fun _ ↦ γ₀ • rankOneSymDev μ ν) x :=
  indicatorConstLp_coeFn

/-- Admissible increment set for spherical shear transformation zones with centers in `C`. -/
def stzIncrements {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin n))) (γ₀ δ : ℝ) : Set (PlasticitySpace Ω) :=
  {0} ∪ {q | ∃ μ ν y : EuclideanSpace ℝ (Fin n),
    ‖μ‖ = 1 ∧ ‖ν‖ = 1 ∧ ⟪μ, ν⟫_ℝ = 0 ∧ y ∈ C ∧ q = stzAtom Ω γ₀ δ μ ν y}

private lemma continuous_rankOneSymDev (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      rankOneSymDev p.1 p.2) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  refine (continuous_const.mul
    ((((PiLp.continuous_apply 2 _ idx.1).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ idx.2).comp continuous_snd)).add
      (((PiLp.continuous_apply 2 _ idx.1).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ idx.2).comp continuous_fst)))).sub ?_
  by_cases hij : idx.1 = idx.2
  · simp only [ite_eq_left hij]; exact (continuous_fst.inner continuous_snd).div_const (n : ℝ)
  · simp only [ite_eq_right hij]; exact continuous_const

private lemma continuous_stzAtom {n : ℕ} (S : ElastoPlasticSystem n) (γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ stzAtom S.Ω γ₀ δ p.1.1 p.1.2 p.2) := by
  let μΩ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hfin : IsFiniteMeasure μΩ := S.isFiniteMeasure
  refine continuous_iff_seqContinuous.mpr fun pSeq p₀ hp ↦ ?_
  let A : ℕ → SymDevMatrix n := fun k ↦ γ₀ • rankOneSymDev (pSeq k).1.1 (pSeq k).1.2
  let A₀ : SymDevMatrix n := γ₀ • rankOneSymDev p₀.1.1 p₀.1.2
  have hA_tend : Tendsto A atTop (𝓝 A₀) :=
    ((Continuous.const_smul ((continuous_rankOneSymDev n).comp continuous_fst) γ₀).tendsto p₀).comp
      hp
  have hy_tend : Tendsto (fun k ↦ (pSeq k).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hp
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_range_of_tendsto A hA_tend).subset_closedBall 0
  let M : ℝ := max (max M₀ ‖A₀‖) 0
  have hA_bd : ∀ k, ‖A k‖ ≤ M := fun k ↦
    (mem_closedBall_zero_iff.mp (hM₀ ⟨k, rfl⟩)).trans
      ((le_max_left M₀ ‖A₀‖).trans (le_max_left _ 0))
  have hA₀_bd : ‖A₀‖ ≤ M := (le_max_right M₀ ‖A₀‖).trans (le_max_left _ 0)
  have hind_bd : ∀ (U : Set (EuclideanSpace ℝ (Fin n))) {B : SymDevMatrix n} (x),
      ‖B‖ ≤ M → ‖U.indicator (fun _ ↦ B) x‖ ≤ M := fun U {B} x hB ↦ by
    by_cases hx : x ∈ U
    · rwa [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]; exact le_max_right _ 0
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    ‖(Metric.ball (pSeq k).2 δ).indicator (fun _ ↦ A k) x -
      (Metric.ball p₀.2 δ).indicator (fun _ ↦ A₀) x‖ ^ 2
  have hnorm_sq : ∀ k, ‖stzAtom S.Ω γ₀ δ (pSeq k).1.1 (pSeq k).1.2 (pSeq k).2 -
      stzAtom S.Ω γ₀ δ p₀.1.1 p₀.1.2 p₀.2‖ ^ 2 = ∫ x, F k x ∂μΩ := fun k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (stzAtom S.Ω γ₀ δ (pSeq k).1.1 (pSeq k).1.2 (pSeq k).2)
        (stzAtom S.Ω γ₀ δ p₀.1.1 p₀.1.2 p₀.2),
      stzAtom_coeFn_ae S.Ω γ₀ δ (pSeq k).1.1 (pSeq k).1.2 (pSeq k).2,
      stzAtom_coeFn_ae S.Ω γ₀ δ p₀.1.1 p₀.1.2 p₀.2] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μΩ := fun k ↦
    ((((measurable_const.indicator measurableSet_ball).sub
      (measurable_const.indicator measurableSet_ball)).norm).pow_const 2).aestronglyMeasurable
  have hF_dom : ∀ k, ∀ᵐ x ∂μΩ, ‖F k x‖ ≤ (2 * M) ^ 2 := fun k ↦ Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h3 : ‖(Metric.ball (pSeq k).2 δ).indicator (fun _ ↦ A k) x -
        (Metric.ball p₀.2 δ).indicator (fun _ ↦ A₀) x‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by
        linarith [hind_bd (Metric.ball (pSeq k).2 δ) x (hA_bd k),
          hind_bd (Metric.ball p₀.2 δ) x hA₀_bd])
    nlinarith [norm_nonneg ((Metric.ball (pSeq k).2 δ).indicator (fun _ ↦ A k) x -
      (Metric.ball p₀.2 δ).indicator (fun _ ↦ A₀) x)]
  have hF_ae : ∀ᵐ x ∂μΩ, Tendsto (fun k ↦ F k x) atTop (𝓝 0) := by
    have hnot_sphere : ∀ᵐ x ∂μΩ, x ∉ Metric.sphere p₀.2 δ := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans
        (Measure.addHaar_sphere_of_ne_zero volume p₀.2 hδ.ne').le) bot_le
    filter_upwards [hnot_sphere] with x hx
    have hdist_tend := tendsto_const_nhds (x := x).dist hy_tend
    rcases lt_or_gt_of_ne (fun heq ↦ hx (mem_sphere.mpr heq)) with hlt | hgt
    · refine (by simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
        ((hA_tend.sub (tendsto_const_nhds (x := A₀))).norm).pow 2 :
        Tendsto (fun k ↦ ‖A k - A₀‖ ^ 2) atTop (𝓝 0)).congr'
        ((hdist_tend.eventually (Iio_mem_nhds hlt)).mono fun k hk ↦ by
          dsimp only [F]; rw [indicator_of_mem hk, indicator_of_mem (mem_ball.mpr hlt)])
    · refine tendsto_const_nhds.congr'
        ((hdist_tend.eventually (Ioi_mem_nhds hgt)).mono fun k hk ↦ by
          dsimp only [F]
          rw [indicator_of_notMem (not_lt.mpr hk.le), indicator_of_notMem (not_lt.mpr hgt.le),
            sub_self, norm_zero, zero_pow two_ne_zero])
  have hsq_tend : Tendsto (fun k ↦ ‖stzAtom S.Ω γ₀ δ (pSeq k).1.1 (pSeq k).1.2 (pSeq k).2 -
      stzAtom S.Ω γ₀ δ p₀.1.1 p₀.1.2 p₀.2‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hnorm_sq, integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ (2 * M) ^ 2) hF_meas (integrable_const _) hF_dom hF_ae
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simpa only [Real.sqrt_zero, Function.comp_apply] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq_tend).congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- The spherical shear transformation zone increment set satisfies `SatisfiesIdiscrete`: if
`0 ∈ interior S.K`, `0 < γ₀`, `0 < δ`, `C ⊆ Ω` is compact, and
`S.I = stzIncrements S.Ω C γ₀ δ`, then `∃ c, SatisfiesIdiscrete S c`. -/
theorem satisfiesIdiscrete_stzIncrements {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : (0 : SymDevMatrix n) ∈ interior (S.K : Set (SymDevMatrix n)))
    {C : Set (EuclideanSpace ℝ (Fin n))} {γ₀ δ : ℝ} (hC : IsCompact C)
    (hC_sub : C ⊆ (S.Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hI : S.I = stzIncrements S.Ω C γ₀ δ) :
    ∃ c : ℝ, SatisfiesIdiscrete S c := by
  let μΩ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨r, hr, hD_ge⟩ := exists_mul_integral_norm_le_Dcal S hK
  obtain ⟨ε, hε, hthick⟩ := hC.exists_thickening_subset_open S.Ω.isOpen hC_sub
  let r₀ : ℝ := min δ ε
  have hr₀ : 0 < r₀ := lt_min hδ hε
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr₀⟩).ne'
      isBounded_ball.measure_lt_top.ne
  refine ⟨r * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) * (γ₀ * √(1 / 2))),
    ⟨by positivity, fun q hq hne ↦ ?_⟩, ?_⟩
  · rcases hI ▸ hq with hq0 | ⟨μ, ν, y, hμ, hν, hinner, hy, rfl⟩
    · exact absurd (Set.mem_singleton_iff.mp hq0) hne
    · have hnorm_mat : ‖γ₀ • rankOneSymDev μ ν‖ = γ₀ * √(1 / 2) := by
        rw [norm_smul, Real.norm_of_nonneg hγ₀.le, ← Real.sqrt_sq (norm_nonneg _),
          norm_sq_rankOneSymDev_of_inner_eq_zero hinner, hμ, hν]; ring_nf
      have hsub_inter : Metric.ball y r₀ ⊆
          Metric.ball y δ ∩ (S.Ω : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
        ⟨lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left δ ε),
          hthick (Metric.mem_thickening_iff.mpr
            ⟨y, hy, lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right δ ε)⟩)⟩
      have hvol_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ≤
          volume.real (Metric.ball y δ ∩ (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
        have htrans : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) =
            volume.real (Metric.ball y r₀) := by
          rw [measureReal_def, measureReal_def,
            show Metric.ball y r₀ = y +ᵥ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ by
              rw [Metric.vadd_ball, vadd_eq_add, add_zero], measure_vadd]
        rw [htrans]
        exact measureReal_mono hsub_inter
          ((measure_mono Set.inter_subset_left).trans_lt isBounded_ball.measure_lt_top).ne
      have hint_eq : ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖stzAtom S.Ω γ₀ δ μ ν y x‖ =
          volume.real (Metric.ball y δ ∩ (S.Ω : Set (EuclideanSpace ℝ (Fin n)))) *
            (γ₀ * √(1 / 2)) := by
        have hae : ∀ᵐ x ∂μΩ, ‖stzAtom S.Ω γ₀ δ μ ν y x‖ =
            (Metric.ball y δ).indicator (fun _ ↦ ‖γ₀ • rankOneSymDev μ ν‖) x := by
          filter_upwards [stzAtom_coeFn_ae S.Ω γ₀ δ μ ν y] with x hx
          rw [hx]; by_cases hmem : x ∈ Metric.ball y δ <;> simp [hmem]
        rw [integral_congr_ae hae, integral_indicator_const _ measurableSet_ball, smul_eq_mul,
          hnorm_mat, measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_ball]
      have hmul_le : r * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) *
          (γ₀ * √(1 / 2))) ≤ r * ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖stzAtom S.Ω γ₀ δ μ ν y x‖ := by
        rw [hint_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hvol_le (by positivity)) hr.le
      exact hmul_le.trans (hD_ge (stzAtom S.Ω γ₀ δ μ ν y))
  · rw [hI, stzIncrements]
    let K_dir : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∩ {p | ⟪p.1, p.2⟫_ℝ = 0}
    have hK_param : IsCompact (K_dir ×ˢ C) :=
      (((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)).prod hC
    have himg : {q | ∃ μ ν y : EuclideanSpace ℝ (Fin n),
        ‖μ‖ = 1 ∧ ‖ν‖ = 1 ∧ ⟪μ, ν⟫_ℝ = 0 ∧ y ∈ C ∧ q = stzAtom S.Ω γ₀ δ μ ν y} =
        (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦ stzAtom S.Ω γ₀ δ p.1.1 p.1.2 p.2) '' (K_dir ×ˢ C) := by
      ext q; refine ⟨fun ⟨μ, ν, y, hμ, hν, hi, hy, hq⟩ ↦
        ⟨((μ, ν), y), ⟨⟨⟨by simpa using hμ, by simpa using hν⟩, hi⟩, hy⟩, hq.symm⟩,
        fun ⟨⟨⟨μ, ν⟩, y⟩, ⟨⟨⟨hμ, hν⟩, hi⟩, hy⟩, hq⟩ ↦
        ⟨μ, ν, y, by simpa using hμ, by simpa using hν, hi, hy, hq.symm⟩⟩
    rw [himg]; exact isCompact_singleton.union (hK_param.image (continuous_stzAtom S γ₀ hδ))

/-- Admissible increment set for quantized plasticity with minimal `L¹`-size `Δp`. -/
def quantizedIncrements {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (Δp : ℝ) :
    Set (PlasticitySpace Ω) :=
  {0} ∪ {q : PlasticitySpace Ω | Δp ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖q x‖}

/-- Quantized plasticity increments satisfy `HasPositiveMinDissipation` whenever
`0 ∈ interior S.K`, `0 < Δp`, and `S.I ⊆ quantizedIncrements S.Ω Δp`. -/
theorem hasPositiveMinDissipation_quantizedIncrements {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : (0 : SymDevMatrix n) ∈ interior (S.K : Set (SymDevMatrix n)))
    {Δp : ℝ} (hΔ : 0 < Δp) (hI : S.I ⊆ quantizedIncrements S.Ω Δp) :
    ∃ c : ℝ, HasPositiveMinDissipation S c := by
  obtain ⟨r, hr, hD_ge⟩ := exists_mul_integral_norm_le_Dcal S hK
  refine ⟨r * Δp, mul_pos hr hΔ, fun q hq hne ↦ ?_⟩
  rcases hI hq with hq0 | hqge
  · exact absurd (Set.mem_singleton_iff.mp hq0) hne
  · exact (mul_le_mul_of_nonneg_left hqge hr.le).trans (hD_ge q)

/-- Quantized plasticity increments intersected with a compact set satisfy `SatisfiesIdiscrete`.
-/
theorem satisfiesIdiscrete_quantizedIncrements_inter {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : (0 : SymDevMatrix n) ∈ interior (S.K : Set (SymDevMatrix n)))
    {Δp : ℝ} (hΔ : 0 < Δp) {K : Set (PlasticitySpace S.Ω)} (hKc : IsCompact K)
    (hI : S.I = quantizedIncrements S.Ω Δp ∩ K) :
    ∃ c : ℝ, SatisfiesIdiscrete S c := by
  obtain ⟨c, hc⟩ := hasPositiveMinDissipation_quantizedIncrements S hK hΔ
    (hI.symm ▸ inter_subset_left)
  refine ⟨c, hc, ?_⟩
  let S_unit : ElastoPlasticSystem n := { S with K := unitBallYieldSet n }
  have hcont : Continuous (fun q : PlasticitySpace S.Ω ↦
      ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), ‖q x‖) := by
    rw [show (fun q : PlasticitySpace S.Ω ↦
      ∫ x in (S.Ω : Set (EuclideanSpace ℝ (Fin n))), ‖q x‖) = Dcal S_unit from
      funext fun q ↦ (Dcal_eq_integral_norm_of_unitBall S_unit rfl q).symm]
    exact continuous_Dcal S_unit
  rw [hI]; exact hKc.inter_left (isClosed_singleton.union (isClosed_le continuous_const hcont))

private lemma memLp_regularizedDislocation {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρ_cont : Continuous ρ)
    (hρ_bdd : ∃ M : ℝ, ∀ x, |ρ x| ≤ M)
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μS]
    (b ν : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x ↦ (∫ y, ρ (x - y) ∂μS) • rankOneSymDev b ν) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let M : ℝ := max hρ_bdd.choose 0
  have hM : ∀ x, ‖ρ x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs]; exact (hρ_bdd.choose_spec x).trans (le_max_left _ 0)
  have hconv_cont : Continuous (fun x ↦ ∫ y, ρ (x - y) ∂μS) :=
    continuous_of_dominated (bound := fun _ ↦ M)
      (fun x ↦ (hρ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ hM (x - y)) (integrable_const M)
      (Eventually.of_forall fun y ↦ hρ_cont.comp (continuous_id.sub continuous_const))
  refine MemLp.of_bound (hconv_cont.smul continuous_const).aestronglyMeasurable
    (M * μS.real Set.univ * ‖rankOneSymDev b ν‖) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hint : Integrable (fun y ↦ ‖ρ (x - y)‖) μS :=
    ((integrable_const M).mono'
      (hρ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hM (x - y))).norm
  calc |∫ y, ρ (x - y) ∂μS| = ‖∫ y, ρ (x - y) ∂μS‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖ρ (x - y)‖ ∂μS := norm_integral_le_integral_norm _
    _ ≤ ∫ _y, M ∂μS := integral_mono hint (integrable_const M) fun y ↦ hM (x - y)
    _ = M * μS.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Regularized dislocation plastic increment `x ↦ (∫ y, ρ (x - y) ∂μS) • (b ⊙ ν)` in
`PlasticitySpace Ω` for a continuous bounded mollifier `ρ` and finite surface measure `μS`. -/
def regularizedDislocationAtom {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρ_cont : Continuous ρ)
    (hρ_bdd : ∃ M : ℝ, ∀ x, |ρ x| ≤ M)
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μS]
    (b ν : EuclideanSpace ℝ (Fin n)) : PlasticitySpace Ω :=
  (memLp_regularizedDislocation Ω hΩ ρ hρ_cont hρ_bdd μS b ν).toLp _

/-- Almost-everywhere evaluation of `regularizedDislocationAtom`. -/
theorem regularizedDislocationAtom_coeFn_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρ_cont : Continuous ρ)
    (hρ_bdd : ∃ M : ℝ, ∀ x, |ρ x| ≤ M)
    (μS : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μS]
    (b ν : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      regularizedDislocationAtom Ω hΩ ρ hρ_cont hρ_bdd μS b ν x =
        (∫ y, ρ (x - y) ∂μS) • rankOneSymDev b ν :=
  MemLp.coeFn_toLp (memLp_regularizedDislocation Ω hΩ ρ hρ_cont hρ_bdd μS b ν)

/-- Admissible increment set `{0} ∪ atoms` for a finite collection of regularized dislocation
profiles. -/
def dislocationIncrements {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (atoms : Finset (PlasticitySpace Ω)) : Set (PlasticitySpace Ω) :=
  insert 0 (atoms : Set (PlasticitySpace Ω))

/-- Any finite collection of regularized dislocation profiles in `PlasticitySpace S.Ω` satisfies
`SatisfiesIdiscrete S c` whenever `0 ∈ interior S.K`. -/
theorem satisfiesIdiscrete_dislocationIncrements {n : ℕ} (S : ElastoPlasticSystem n)
    (hK : (0 : SymDevMatrix n) ∈ interior (S.K : Set (SymDevMatrix n)))
    (atoms : Finset (PlasticitySpace S.Ω))
    (hI : S.I = dislocationIncrements atoms) :
    ∃ c : ℝ, SatisfiesIdiscrete S c := by
  classical
  obtain ⟨r, hr, hD_ge⟩ := exists_mul_integral_norm_le_Dcal S hK
  let S_unit : ElastoPlasticSystem n := { S with K := unitBallYieldSet n }
  have hD_pos : ∀ q : PlasticitySpace S.Ω, q ≠ 0 → 0 < Dcal S q := fun q hq ↦
    (mul_pos hr (Dcal_eq_integral_norm_of_unitBall S_unit rfl q ▸
      Dcal_pos_of_ne_zero_unitBall S_unit rfl hq)).trans_le (hD_ge q)
  let nz : Finset (PlasticitySpace S.Ω) := atoms.filter (· ≠ 0)
  have hcpt : IsCompact S.I := hI ▸ (atoms.finite_toSet.insert 0).isCompact
  by_cases hne : nz.Nonempty
  · refine ⟨nz.inf' hne (Dcal S), ⟨(Finset.lt_inf'_iff hne).mpr fun q hq ↦
      hD_pos q (Finset.mem_filter.mp hq).2, fun q hq hq0 ↦ ?_⟩, hcpt⟩
    rw [hI, dislocationIncrements, Set.mem_insert_iff] at hq
    exact Finset.inf'_le (Dcal S)
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hq.resolve_left hq0), hq0⟩)
  · refine ⟨1, ⟨one_pos, fun q hq hq0 ↦ ?_⟩, hcpt⟩
    rw [hI, dislocationIncrements, Set.mem_insert_iff] at hq
    exact absurd ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hq.resolve_left hq0), hq0⟩⟩ hne

end Examples

/-! ### 4. Concrete Non-Degenerate Witness on `erratum1System` -/

section ConcreteWitness

/-- Concrete non-degenerate 2D witness: `erratum1System` (on the unit disk `B₁(0) ⊂ ℝ²` with
isotropic elasticity `ℂ = 2 Id`, unit-ball yield set, linear shear loading, and two-state discrete
increment set) satisfies every hypothesis of `exists_isRimpSolution_and_converges` with `p₀ = 0`,
yielding discrete `(RIMP)` solutions and a convergent subsequence to a
`ConstrainedEnergeticSolution`. -/
theorem existence_rimp_erratum1System :
    (0 : PlasticitySpace erratum1System.Ω) ∈ stepMinimizers erratum1System 0 0 ∧
      ∃ (pSeq : ∀ N : ℕ, 1 ≤ N → Fin (N + 1) → PlasticitySpace erratum1System.Ω),
        (∀ (N : ℕ) (hN : 1 ≤ N), IsRimpSolution erratum1System 0 N (pSeq N hN)) ∧
        ∃ (φ : ℕ → ℕ) (hφ_pos : ∀ m, 1 ≤ φ m) (S_jump : Finset ℝ)
          (p : ℝ → PlasticitySpace erratum1System.Ω) (C : ℝ≥0),
          RimpConvergesWeakStar erratum1System 0 pSeq φ hφ_pos S_jump p C ∧
          ConstrainedEnergeticSolution erratum1System p := by
  have hce := erratum1_counterexample
  have h0_stab : (0 : PlasticitySpace erratum1System.Ω) ∈ stepMinimizers erratum1System 0 0 :=
    (erratum1Path_of_le (by norm_num) : erratum1Path 0 = 0) ▸
      hce.2.2.2.2.1.stable 0 ⟨le_rfl, erratum1System.hT.le⟩
  exact ⟨h0_stab, exists_isRimpSolution_and_converges erratum1System hce.1 hce.2.1 h0_stab⟩

end ConcreteWitness

end Papers.arxiv_2609_37584.ElastoPlasticity
