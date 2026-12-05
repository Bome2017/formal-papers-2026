module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.DirGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Generalization to `d` Orientations and Unions of Segments (Section 4)

Formalizes the `k`-primary-orientation rounding algorithm, Lemma `lem:Ap_d_orient`, Master
bound Eq. (1), Theorem `thm:d-orient` (`ln d + ln ln d + O(1)`), and Corollary
`cor:union_of_segments` (`h * (ln d + ln ln d + O(1))`) from Section 4 of Rajiv Raman, Siddhartha
Sarkar, and Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted Points"
(`arXiv:2605.14499`).

## Main definitions

- `PrimaryIdx`, `primarySelect`, `dOrientSelect`: `k`-primary-orientation LP-rounding algorithm.
- `UnionSegInstance`: weighted Hitting Set instance where each object is a union of at most `h`
  segments of `d ≥ 2` distinct orientations.

## Main results

- `d_orient_heavy_block_prob_le`: Lemma `lem:Ap_d_orient` (`ℙ[A_p] ≤ (k + 1) e^{-k}`).
- `d_orient_master_approx`: Eq. (1) (`(k + (d - k)(k + 1)e^{-k}) * LP`).
- `d_orient_weighted_approx`: Theorem `thm:d-orient` (`(ln d + ln ln d + 7) * LP`).
- `union_of_segments_weighted_approx`: Corollary `cor:union_of_segments`
  (`h * (ln d + ln ln d + 7) * LP`).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

/-- Coordinate index type for the `k` primary orientations in `inst`. -/
abbrev PrimaryIdx (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d) : Type :=
  Σ t : Fin k, {c : ℝ // c ∈ dirOffsets (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) inst.points}

/-- Primary selection union across the first `k` orientations (`main.tex:757-764`). -/
noncomputable def primarySelect (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) (ω : PrimaryIdx inst k hk → ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.biUnion fun t : Fin k =>
    dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) inst.points x
      (fun c => ω ⟨t, c⟩)

/-- Membership characterization of `primarySelect`. -/
theorem mem_primarySelect_iff (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) (ω : PrimaryIdx inst k hk → ℝ) (p : ℝ × ℝ) :
    p ∈ primarySelect inst k hk x ω ↔
      ∃ t : Fin k, p ∈ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)
        inst.points x (fun c => ω ⟨t, c⟩) := by
  classical
  unfold primarySelect
  simp

theorem primarySelect_subset (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) (ω : PrimaryIdx inst k hk → ℝ) :
    primarySelect inst k hk x ω ⊆ inst.points := by
  classical
  intro p hp
  simp only [primarySelect, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
  obtain ⟨_, hp'⟩ := hp
  exact dirRoundSelect_subset _ _ _ _ hp'

theorem measurableSet_mem_primaryRound (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) (t : Fin k) {p : ℝ × ℝ} (hp : p ∈ inst.points) :
    MeasurableSet {ω : PrimaryIdx inst k hk → ℝ |
      p ∈ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) inst.points x
        (fun c => ω ⟨t, c⟩)} := by
  classical
  let d := inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp
    (mem_dirLinePts.mpr ⟨hp, rfl⟩ : p ∈ dirLinePts d inst.points (d.perp p))
  let idx : Fin (dirLinePts d inst.points (d.perp p)).length := ⟨i, hi_lt⟩
  let coord : PrimaryIdx inst k hk := ⟨t, ⟨d.perp p, mem_dirOffsets_of_mem hp⟩⟩
  have hset : {ω : PrimaryIdx inst k hk → ℝ |
      p ∈ dirRoundSelect d inst.points x (fun c => ω ⟨t, c⟩)} =
      Function.eval coord ⁻¹' {u : ℝ | inShiftedLattice
        (linePrefix (dirLineX d inst.points x (d.perp p)) idx.val)
        (linePrefix (dirLineX d inst.points x (d.perp p)) (idx.val + 1)) u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval,
      mem_dirRoundSelect_iff d inst.points x _ hp]
    constructor
    · rintro ⟨j, hj_eq, hj_sel⟩
      have hjeq : j = idx :=
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts d inst.points (d.perp p))).mp
          (hj_eq.trans hi_eq.symm))
      subst hjeq
      exact mem_lineSelect.mp hj_sel
    · intro hlat
      exact ⟨idx, hi_eq, mem_lineSelect.mpr hlat⟩
  rw [hset]
  exact measurable_pi_apply coord (measurableSet_inShiftedLattice_all _ _)

theorem measurableSet_mem_primarySelect (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) {p : ℝ × ℝ} (hp : p ∈ inst.points) :
    MeasurableSet {ω : PrimaryIdx inst k hk → ℝ | p ∈ primarySelect inst k hk x ω} := by
  classical
  have heq : {ω : PrimaryIdx inst k hk → ℝ | p ∈ primarySelect inst k hk x ω} =
      ⋃ t : Fin k, {ω | p ∈ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)
        inst.points x (fun c => ω ⟨t, c⟩)} := by
    ext ω; simp [primarySelect]
  rw [heq]
  exact MeasurableSet.iUnion fun t => measurableSet_mem_primaryRound inst k hk x t hp

/-- Any real-valued function of `primarySelect` is measurable. -/
theorem measurable_comp_primarySelect (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) (F : Finset (ℝ × ℝ) → ℝ) :
    Measurable (fun ω : PrimaryIdx inst k hk → ℝ => F (primarySelect inst k hk x ω)) := by
  classical
  have hpre (Q : Finset (ℝ × ℝ)) :
      MeasurableSet {ω : PrimaryIdx inst k hk → ℝ | primarySelect inst k hk x ω = Q} := by
    by_cases hQP : Q ⊆ inst.points
    · have heq : {ω : PrimaryIdx inst k hk → ℝ | primarySelect inst k hk x ω = Q} =
          (⋂ p ∈ Q, {ω | p ∈ primarySelect inst k hk x ω}) ∩
          (⋂ p ∈ inst.points \ Q, {ω | p ∈ primarySelect inst k hk x ω}ᶜ) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_sdiff]
        constructor
        · rintro rfl; exact ⟨fun _ h => h, fun _ ⟨_, h⟩ => h⟩
        · rintro ⟨h1, h2⟩; ext p
          exact ⟨fun hp => by_contra fun hpQ =>
              h2 p ⟨primarySelect_subset inst k hk x ω hp, hpQ⟩ hp,
            fun hpQ => h1 p hpQ⟩
      rw [heq]
      exact (MeasurableSet.biInter Q.countable_toSet fun p hp =>
        measurableSet_mem_primarySelect inst k hk x (hQP hp)).inter
        (MeasurableSet.biInter (inst.points \ Q).countable_toSet fun p hp =>
          (measurableSet_mem_primarySelect inst k hk x (Finset.mem_sdiff.mp hp).1).compl)
    · have hemp : {ω : PrimaryIdx inst k hk → ℝ | primarySelect inst k hk x ω = Q} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hQP (h ▸ primarySelect_subset inst k hk x ω)
      rw [hemp]; exact MeasurableSet.empty
  intro s _
  have hpre_s : (fun ω => F (primarySelect inst k hk x ω)) ⁻¹' s =
      ⋃ Q ∈ inst.points.powerset.filter (fun Q => F Q ∈ s),
        {ω | primarySelect inst k hk x ω = Q} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨primarySelect inst k hk x ω, ⟨primarySelect_subset inst k hk x ω, h⟩, rfl⟩,
      fun ⟨Q, ⟨_, hFQ⟩, heq⟩ => heq.symm ▸ hFQ⟩
  rw [hpre_s]
  exact MeasurableSet.biUnion (inst.points.powerset.filter _).countable_toSet fun Q _ => hpre Q

/-- Single-round selection probability for a point `p ∈ P` equals `x p`. -/
theorem primaryRound_prob_selected (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    {x : (ℝ × ℝ) → ℝ} (hx : ∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1)
    (t : Fin k) {p : ℝ × ℝ} (hp : p ∈ inst.points) :
    (piUnitUniform (PrimaryIdx inst k hk)).real
      {ω | p ∈ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)
        inst.points x (fun c => ω ⟨t, c⟩)} = x p := by
  classical
  let d := inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp
    (mem_dirLinePts.mpr ⟨hp, rfl⟩ : p ∈ dirLinePts d inst.points (d.perp p))
  let idx : Fin (dirLinePts d inst.points (d.perp p)).length := ⟨i, hi_lt⟩
  let a := linePrefix (dirLineX d inst.points x (d.perp p)) idx.val
  let b := linePrefix (dirLineX d inst.points x (d.perp p)) (idx.val + 1)
  have hdiff : b - a = x p := by
    simp only [a, b, linePrefix_succ, dirLineX_apply, add_sub_cancel_left]
    exact congrArg x hi_eq
  let coord : PrimaryIdx inst k hk := ⟨t, ⟨d.perp p, mem_dirOffsets_of_mem hp⟩⟩
  have hset : {ω : PrimaryIdx inst k hk → ℝ |
      p ∈ dirRoundSelect d inst.points x (fun c => ω ⟨t, c⟩)} =
      {ω | ω coord ∈ {u : ℝ | inShiftedLattice a b u}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_dirRoundSelect_iff d inst.points x _ hp]
    constructor
    · rintro ⟨j, hj_eq, hj_sel⟩
      have hjeq : j = idx :=
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts d inst.points (d.perp p))).mp
          (hj_eq.trans hi_eq.symm))
      subst hjeq
      exact mem_lineSelect.mp hj_sel
    · intro hlat
      exact ⟨idx, hi_eq, mem_lineSelect.mpr hlat⟩
  rw [Measure.real, hset, piUnitUniform_single_coord coord (measurableSet_inShiftedLattice_all a b),
    unitUniformMeasure_inShiftedLattice (by linarith [(hx p hp).2]),
    hdiff, ENNReal.toReal_ofReal (hx p hp).1]

/-- **Expected primary cost (`main.tex:759-763`)**: `𝔼[w(primarySelect)] ≤ k * LP`. -/
theorem primary_expected_cost_le (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    {x : (ℝ × ℝ) → ℝ} (hx : ∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) :
    ∫ ω, inst.setWeight (primarySelect inst k hk x ω)
        ∂(piUnitUniform (PrimaryIdx inst k hk)) ≤
      (k : ℝ) * inst.lpValue x := by
  classical
  let μ := piUnitUniform (PrimaryIdx inst k hk)
  have hfun : (fun ω => inst.setWeight (primarySelect inst k hk x ω)) =
      fun ω => ∑ p ∈ inst.points, if p ∈ primarySelect inst k hk x ω then inst.weight p else 0 := by
    funext ω
    rw [DOrientInstance.setWeight_eq]
    have hfilt : primarySelect inst k hk x ω =
        inst.points.filter (fun p => p ∈ primarySelect inst k hk x ω) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨primarySelect_subset inst k hk x ω h, h⟩, fun h => h.2⟩
    conv_lhs => rw [hfilt]
    rw [Finset.sum_filter]
  rw [hfun, integral_finsetSum _ fun p hp =>
    integrable_ite_const (measurableSet_mem_primarySelect inst k hk x hp) (inst.weight p),
    DOrientInstance.lpValue_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [integral_ite_const (measurableSet_mem_primarySelect inst k hk x hp) (inst.weight p)]
  have hunion_prob : μ.real {ω | p ∈ primarySelect inst k hk x ω} ≤ (k : ℝ) * x p := by
    have heq : {ω : PrimaryIdx inst k hk → ℝ | p ∈ primarySelect inst k hk x ω} =
        ⋃ t ∈ (Finset.univ : Finset (Fin k)),
          {ω | p ∈ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)
            inst.points x (fun c => ω ⟨t, c⟩)} := by
      ext ω; simp [primarySelect]
    have hsub_add : μ.real {ω | p ∈ primarySelect inst k hk x ω} ≤
        ∑ t : Fin k, μ.real {ω | p ∈ dirRoundSelect
          (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) inst.points x (fun c => ω ⟨t, c⟩)} := by
      rw [heq]
      exact measureReal_biUnion_finset_le _ _
    have hsum_k : ∑ t : Fin k, μ.real {ω | p ∈ dirRoundSelect
          (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) inst.points x (fun c => ω ⟨t, c⟩)} =
        (k : ℝ) * x p := by
      rw [Finset.sum_congr rfl fun t _ => primaryRound_prob_selected inst k hk hx t hp,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hsub_add.trans_eq hsum_k
  have h1 := mul_le_mul_of_nonneg_right hunion_prob (inst.weight_nonneg p hp)
  linarith

/-- **Mutual independence and `(1 - x_p)^k` survival probability along any remaining line
(`main.tex:776-783`)**. -/
theorem remainingLine_primary_indep (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    {x : (ℝ × ℝ) → ℝ} (hx : ∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1)
    (r : Fin inst.d) (hr : k ≤ r.val) (c : ℝ) :
    let d := inst.dirs r
    let L := dirLinePts d inst.points c
    let sel : Fin L.length → (PrimaryIdx inst k hk → ℝ) → Bool :=
      fun i ω => decide (L[i] ∈ primarySelect inst k hk x ω)
    (∀ i, Measurable (sel i)) ∧
    iIndepFun sel (piUnitUniform (PrimaryIdx inst k hk)) ∧
    (∀ i, (piUnitUniform (PrimaryIdx inst k hk)).real {ω | sel i ω = false} =
      (1 - x L[i]) ^ k) := by
  classical
  intro d L sel
  let μ := piUnitUniform (PrimaryIdx inst k hk)
  have hmeas : ∀ i : Fin L.length, Measurable (sel i) := fun i =>
    measurable_decide_of_measurableSet
      (measurableSet_mem_primarySelect inst k hk x (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1)
  let coordOf (i : Fin L.length) (t : Fin k) : PrimaryIdx inst k hk :=
    let dt := inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
    ⟨t, ⟨dt.perp L[i], mem_dirOffsets_of_mem (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1⟩⟩
  let S (i : Fin L.length) : Finset (PrimaryIdx inst k hk) :=
    Finset.univ.image (coordOf i)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzi hzj
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hzi hzj
    obtain ⟨t₁, rfl⟩ := hzi
    obtain ⟨t₂, htEq⟩ := hzj
    have ht : t₁ = t₂ := congrArg Sigma.fst htEq |>.symm
    subst ht
    have hperp_t : (inst.dirs ⟨t₁.val, lt_of_lt_of_le t₁.isLt hk⟩).perp L[i] =
        (inst.dirs ⟨t₁.val, lt_of_lt_of_le t₁.isLt hk⟩).perp L[j] := by
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp htEq).2
      exact (congrArg Subtype.val h2).symm
    have hperp_r : d.perp L[i] = d.perp L[j] :=
      (mem_dirLinePts.mp (List.getElem_mem i.isLt)).2.trans
        (mem_dirLinePts.mp (List.getElem_mem j.isLt)).2.symm
    have hne_idx : (⟨t₁.val, lt_of_lt_of_le t₁.isLt hk⟩ : Fin inst.d) ≠ r := by
      intro heq
      have hval : t₁.val = r.val := congrArg Fin.val heq
      have ht₁ := t₁.isLt
      omega
    have hpt_eq : L[i] = L[j] :=
      Dir2D.eq_of_perp_eq_of_nonparallel (inst.dirs_nonparallel _ _ hne_idx) hperp_t hperp_r
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts d inst.points c)).mp hpt_eq))
  have hfactor (i : Fin L.length) :
      ∃ φ : (S i → ℝ) → Bool, Measurable φ ∧
        sel i = φ ∘ fun ω (z : S i) => ω z.1 := by
    let p := L[i]
    have hpP : p ∈ inst.points := (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
    have hlat (t : Fin k) : ∃ a b : ℝ,
        ∀ ω : PrimaryIdx inst k hk → ℝ,
          p ∈ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) inst.points x
            (fun c => ω ⟨t, c⟩) ↔ inShiftedLattice a b (ω (coordOf i t)) := by
      let dt := inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp
        (mem_dirLinePts.mpr ⟨hpP, rfl⟩ : p ∈ dirLinePts dt inst.points (dt.perp p))
      let idx : Fin (dirLinePts dt inst.points (dt.perp p)).length := ⟨j, hj_lt⟩
      refine ⟨linePrefix (dirLineX dt inst.points x (dt.perp p)) idx.val,
        linePrefix (dirLineX dt inst.points x (dt.perp p)) (idx.val + 1), fun ω => ?_⟩
      rw [mem_dirRoundSelect_iff dt inst.points x _ hpP]
      constructor
      · rintro ⟨j', hj'_eq, hj'_sel⟩
        have hjeq : j' = idx :=
          Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts dt inst.points (dt.perp p))).mp
            (hj'_eq.trans hj_eq.symm))
        subst hjeq
        exact mem_lineSelect.mp hj'_sel
      · intro h
        exact ⟨idx, hj_eq, mem_lineSelect.mpr h⟩
    choose aOf bOf hlat_iff using hlat
    let φ : (S i → ℝ) → Bool := fun f =>
      decide (∃ t : Fin k, inShiftedLattice (aOf t) (bOf t)
        (f ⟨coordOf i t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩))
    have hφ_meas : Measurable φ := by
      refine measurable_decide_of_measurableSet ?_
      have heq : {f : S i → ℝ | ∃ t : Fin k, inShiftedLattice (aOf t) (bOf t)
          (f ⟨coordOf i t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)} =
          ⋃ t : Fin k,
            Function.eval ⟨coordOf i t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩ ⁻¹'
              {u : ℝ | inShiftedLattice (aOf t) (bOf t) u} := by
        ext f; simp
      rw [heq]
      exact MeasurableSet.iUnion fun t =>
        measurable_pi_apply _ (measurableSet_inShiftedLattice_all _ _)
    refine ⟨φ, hφ_meas, ?_⟩
    funext ω
    simp only [sel, φ, Function.comp]
    apply decide_eq_decide.mpr
    simp only [primarySelect, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact exists_congr fun t => hlat_iff t ω
  choose φOf hφ_meas hsel_eq using hfactor
  have hind : iIndepFun sel μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    induction T using Finset.induction_on with
    | empty => simp [μ]
    | insert a T ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih fun j hj =>
        hsets j (Finset.mem_insert_of_mem hj)]
      let U : Finset (PrimaryIdx inst k hk) := T.biUnion S
      have hdisj : Disjoint (S a) U := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hS_disj (fun heq => ha (heq ▸ hj))
      have hind_pair :=
        (iIndepFun_eval_piUnitUniform (PrimaryIdx inst k hk)).indepFun_finset (S a) U hdisj
          (fun _ => measurable_pi_apply _)
      let B : Set (U → ℝ) := ⋂ (j : Fin L.length) (_ : j ∈ T),
        (fun f : U → ℝ => φOf j fun z : S j =>
          f ⟨z.1, Finset.mem_biUnion.mpr ⟨j, ‹j ∈ T›, z.2⟩⟩) ⁻¹' sets j
      have hB_meas : MeasurableSet B := by
        dsimp only [B]
        refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
        have hproj : Measurable (fun f : U → ℝ => fun z : S j =>
            f ⟨z.1, Finset.mem_biUnion.mpr ⟨j, hj, z.2⟩⟩) :=
          Measurable.of_eval fun _ => measurable_pi_apply _
        exact ((hφ_meas j).comp hproj) (hsets j (Finset.mem_insert_of_mem hj))
      have hpreA : sel a ⁻¹' sets a =
          (fun ω (z : S a) => ω z.1) ⁻¹' (φOf a ⁻¹' sets a) := by
        rw [hsel_eq a]; rfl
      have hpreB : (⋂ j ∈ T, sel j ⁻¹' sets j) = (fun ω (z : U) => ω z.1) ⁻¹' B := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, B]
        refine forall₂_congr fun j _ => ?_
        rw [hsel_eq j]; rfl
      rw [hpreA, hpreB]
      exact hind_pair.measure_inter_preimage_eq_mul _ _
        ((hφ_meas a) (hsets a (Finset.mem_insert_self a T))) hB_meas
  have hsurv : ∀ i : Fin L.length, μ.real {ω | sel i ω = false} = (1 - x L[i]) ^ k := by
    intro i
    have hpP : L[i] ∈ inst.points := (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
    let evt (t : Fin k) : Set (PrimaryIdx inst k hk → ℝ) :=
      {ω | L[i] ∉ dirRoundSelect (inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)
        inst.points x (fun c => ω ⟨t, c⟩)}
    have hset : {ω | sel i ω = false} = ⋂ t ∈ (Finset.univ : Finset (Fin k)), evt t := by
      ext ω
      simp [sel, primarySelect, evt]
    have hcoord_ev (t : Fin k) : ∃ E : Set ℝ, MeasurableSet E ∧
        evt t = {ω | ω (coordOf i t) ∈ E} ∧ unitUniformMeasure E = ENNReal.ofReal (1 - x L[i]) := by
      let dt := inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hk⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp
        (mem_dirLinePts.mpr ⟨hpP, rfl⟩ : L[i] ∈ dirLinePts dt inst.points (dt.perp L[i]))
      let idx : Fin (dirLinePts dt inst.points (dt.perp L[i])).length := ⟨j, hj_lt⟩
      let a := linePrefix (dirLineX dt inst.points x (dt.perp L[i])) idx.val
      let b := linePrefix (dirLineX dt inst.points x (dt.perp L[i])) (idx.val + 1)
      have hdiff : b - a = x L[i] := by
        simp only [a, b, linePrefix_succ, dirLineX_apply, add_sub_cancel_left]
        exact congrArg x hj_eq
      let E : Set ℝ := {u : ℝ | inShiftedLattice a b u}ᶜ
      refine ⟨E, (measurableSet_inShiftedLattice_all a b).compl, ?_, ?_⟩
      · ext ω
        change L[i] ∉ dirRoundSelect dt inst.points x (fun c => ω ⟨t, c⟩) ↔
          ¬ inShiftedLattice a b (ω (coordOf i t))
        rw [mem_dirRoundSelect_iff dt inst.points x _ hpP]
        constructor
        · intro h hlat; exact h ⟨idx, hj_eq, mem_lineSelect.mpr hlat⟩
        · rintro h ⟨j', hj'_eq, hj'_sel⟩
          have hjeq : j' = idx :=
            Fin.ext ((List.Nodup.getElem_inj_iff
              (nodup_dirLinePts dt inst.points (dt.perp L[i]))).mp (hj'_eq.trans hj_eq.symm))
          subst hjeq
          exact h (mem_lineSelect.mp hj'_sel)
      · rw [prob_compl_eq_one_sub (measurableSet_inShiftedLattice_all a b),
          unitUniformMeasure_inShiftedLattice (by linarith [(hx L[i] hpP).2]), hdiff,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hx L[i] hpP).1]
    choose EOf hE_meas hE_eq hE_vol using hcoord_ev
    have hinj : Function.Injective (coordOf i) := fun t₁ t₂ h => congrArg Sigma.fst h
    let Efull : PrimaryIdx inst k hk → Set ℝ := fun z =>
      if h : ∃ t : Fin k, coordOf i t = z then EOf h.choose else Set.univ
    have hset2 : {ω | sel i ω = false} = {ω | ∀ z ∈ S i, ω z ∈ Efull z} := by
      ext ω
      rw [hset]
      simp only [Set.mem_iInter, Finset.mem_univ, true_imp_iff, Set.mem_ofPred_eq, S,
        Finset.mem_image]
      constructor
      · rintro h z ⟨t, -, rfl⟩
        have hex : ∃ t' : Fin k, coordOf i t' = coordOf i t := ⟨t, rfl⟩
        have hch : hex.choose = t := hinj hex.choose_spec
        simp only [Efull, dite_eq_left hex, hch]
        exact (Set.ext_iff.mp (hE_eq t) ω).mp (h t)
      · intro h t
        have hex : ∃ t' : Fin k, coordOf i t' = coordOf i t := ⟨t, rfl⟩
        have hch : hex.choose = t := hinj hex.choose_spec
        have h' := h (coordOf i t) ⟨t, trivial, rfl⟩
        simp only [Efull, dite_eq_left hex, hch] at h'
        exact (Set.ext_iff.mp (hE_eq t) ω).mpr h'
    rw [Measure.real, hset2, piUnitUniform_finset_inter (S i) Efull]
    have hprod_eq : ∏ z ∈ S i, unitUniformMeasure (Efull z) =
        ∏ t : Fin k, unitUniformMeasure (EOf t) := by
      dsimp only [S]
      rw [Finset.prod_image (fun a _ b _ h => hinj h)]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hex : ∃ t' : Fin k, coordOf i t' = coordOf i t := ⟨t, rfl⟩
      have hch : hex.choose = t := hinj hex.choose_spec
      simp only [Efull, dite_eq_left hex, hch]
    rw [hprod_eq, Finset.prod_congr rfl fun t _ => hE_vol t, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr (hx L[i] hpP).2)]
  exact ⟨hmeas, hind, hsurv⟩

/-- **Lemma `lem:Ap_d_orient` (`main.tex:768-807`)**: for any remaining orientation `r ≥ k` and
any point `i` on a line of orientation `θ_r`, the probability that `i` survives the `k` primary
rounds and lies in a surviving block of LP mass `≥ 1` along that line is at most
`(k + 1) e^{-k}`. -/
theorem d_orient_heavy_block_prob_le (inst : DOrientInstance) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ inst.d) {x : (ℝ × ℝ) → ℝ} (hx : ∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1)
    (r : Fin inst.d) (hr : k ≤ r.val) (c : ℝ)
    (i : Fin (dirLinePts (inst.dirs r) inst.points c).length) :
    let L := dirLinePts (inst.dirs r) inst.points c
    (piUnitUniform (PrimaryIdx inst k hkd)).real
      {ω | decide (L[i] ∈ primarySelect inst k hkd x ω) = false ∧
        1 ≤ blockMass (fun j => x L[j])
          (fun j => decide (L[j] ∈ primarySelect inst k hkd x ω)) i} ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) := by
  intro L
  obtain ⟨hm, hind, hsurv⟩ := remainingLine_primary_indep inst k hkd hx r hr c
  have hsurv_exp : ∀ j : Fin L.length,
      (piUnitUniform (PrimaryIdx inst k hkd)).real
        {ω | decide (L[j] ∈ primarySelect inst k hkd x ω) = false} ≤
        Real.exp (-((k : ℝ) * x L[j])) := fun j => by
    rw [hsurv j]
    have hP : L[j] ∈ inst.points := (mem_dirLinePts.mp (List.getElem_mem j.isLt)).1
    calc (1 - x L[j]) ^ k
        ≤ (Real.exp (-x L[j])) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.mpr (hx L[j] hP).2)
            (by linarith [Real.add_one_le_exp (-x L[j])]) k
      _ = Real.exp ((k : ℝ) * -x L[j]) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-((k : ℝ) * x L[j])) := by congr 1; ring
  exact (runMass_bounds_of_indep (r := (k : ℝ)) (Nat.cast_pos.mpr hk1) hm hind hsurv_exp i).2.2.2

/-! ### 3. Master Bound Eq. (1), Theorem `thm:d-orient`, and Corollary `cor:union_of_segments` -/

/-- Residual intervals on a single line of orientation `r` and offset `c` not hit by `Q₁`. -/
noncomputable def residualDirIntervals (inst : DOrientInstance) (Q₁ : Finset (ℝ × ℝ))
    (r : Fin inst.d) (c : ℝ) :
    Finset (Fin (dirLinePts (inst.dirs r) inst.points c).length ×
      Fin (dirLinePts (inst.dirs r) inst.points c).length) := by
  classical
  let L := dirLinePts (inst.dirs r) inst.points c
  let segs := (inst.segs r).filter fun s => s.offset = c ∧ ∀ p ∈ Q₁, ¬ s.contains p
  exact segs.biUnion fun s =>
    let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
    if h : S.Nonempty then {(S.min' h, S.max' h)} else ∅

theorem residualDirIntervals_valid (inst : DOrientInstance) (Q₁ : Finset (ℝ × ℝ))
    (r : Fin inst.d) (c : ℝ) : ∀ iv ∈ residualDirIntervals inst Q₁ r c, iv.1 ≤ iv.2 := by
  classical
  intro iv hiv
  simp only [residualDirIntervals, Finset.mem_biUnion] at hiv
  obtain ⟨_, -, hsiv⟩ := hiv
  split_ifs at hsiv with hne
  · simp only [Finset.mem_singleton] at hsiv; subst hsiv
    exact Finset.min'_le _ _ (Finset.max'_mem _ hne)
  · simp at hsiv

/-- Exact 1D repair selection on line `(r, c)`. -/
noncomputable def dirLineRepairSelect (inst : DOrientInstance) (Q₁ : Finset (ℝ × ℝ))
    (r : Fin inst.d) (c : ℝ) : Finset (ℝ × ℝ) := by
  classical
  let L := dirLinePts (inst.dirs r) inst.points c
  let segs := residualDirIntervals inst Q₁ r c
  let w : Fin L.length → ℝ := fun i => inst.weight L[i]
  have hw : ∀ i, 0 ≤ w i := fun i =>
    inst.weight_nonneg _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
  exact (exists_opt1D segs w hw (residualDirIntervals_valid inst Q₁ r c)).choose.image fun i => L[i]

/-- Complete `k`-primary-orientation LP-rounding output (`main.tex:757-766`). -/
noncomputable def dOrientSelect (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) (ω : PrimaryIdx inst k hk → ℝ) : Finset (ℝ × ℝ) := by
  classical
  let Q₁ := primarySelect inst k hk x ω
  let Q₂ : Finset (ℝ × ℝ) :=
    (Finset.univ.filter fun r : Fin inst.d => k ≤ r.val).biUnion fun r =>
      (dirOffsets (inst.dirs r) inst.points).biUnion fun c => dirLineRepairSelect inst Q₁ r c
  exact Q₁ ∪ Q₂

/-- `dOrientSelect` depends on `ω` solely through `primarySelect`. -/
theorem dOrientSelect_congr (inst : DOrientInstance) (k : ℕ) (hk : k ≤ inst.d)
    (x : (ℝ × ℝ) → ℝ) {ω₁ ω₂ : PrimaryIdx inst k hk → ℝ}
    (h : primarySelect inst k hk x ω₁ = primarySelect inst k hk x ω₂) :
    dOrientSelect inst k hk x ω₁ = dOrientSelect inst k hk x ω₂ := by
  unfold dOrientSelect
  dsimp only
  rw [h]

/-- **Master Bound Eq. (1) (`eq:d_orient_master`, `main.tex:816-819`)** for any LP-feasible `x`
and parameter `1 ≤ k ≤ d`. -/
theorem d_orient_master_approx_of_lp (inst : DOrientInstance) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ inst.d) {x : (ℝ × ℝ) → ℝ} (hx : inst.IsLPFeasible x) :
    let μ := piUnitUniform (PrimaryIdx inst k hkd)
    let alg := dOrientSelect inst k hkd x
    (∀ ω, inst.IsHittingSet (alg ω)) ∧
    Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
    (∫ ω, inst.setWeight (alg ω) ∂μ) ≤
      ((k : ℝ) + ((inst.d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) *
        inst.lpValue x := by
  classical
  have hx' := (DOrientInstance.isLPFeasible_iff inst x).mp hx
  intro μ alg
  let Ω := PrimaryIdx inst k hkd → ℝ
  have hrep_sub (Q₁ : Finset (ℝ × ℝ)) (r : Fin inst.d) (c : ℝ) :
      dirLineRepairSelect inst Q₁ r c ⊆ inst.points := by
    intro p hp
    simp only [dirLineRepairSelect, Finset.mem_image] at hp
    obtain ⟨i, -, rfl⟩ := hp
    exact (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
  have hrep_wt (Q₁ : Finset (ℝ × ℝ)) (r : Fin inst.d) (c : ℝ) :
      inst.setWeight (dirLineRepairSelect inst Q₁ r c) =
        opt1D (residualDirIntervals inst Q₁ r c)
          (fun i => inst.weight (dirLinePts (inst.dirs r) inst.points c)[i]) := by
    rw [DOrientInstance.setWeight_eq]
    unfold dirLineRepairSelect
    dsimp only
    set L := dirLinePts (inst.dirs r) inst.points c
    set segs := residualDirIntervals inst Q₁ r c
    set w : Fin L.length → ℝ := fun i => inst.weight L[i]
    have hw : ∀ i, 0 ≤ w i := fun i =>
      inst.weight_nonneg _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
    rw [Finset.sum_image (f := inst.weight) (g := fun i : Fin L.length => L[i])
      (fun i _ j _ hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts _ _ _)).mp hij))]
    exact (exists_opt1D segs w hw (residualDirIntervals_valid inst Q₁ r c)).choose_spec.2
  have hvalid : ∀ ω, inst.IsHittingSet (alg ω) := fun ω => by
    rw [DOrientInstance.isHittingSet_iff]
    set Q₁ := primarySelect inst k hkd x ω
    refine ⟨Finset.union_subset (primarySelect_subset inst k hkd x ω) ?_, fun r s hs => ?_⟩
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨r, -, c, -, hp'⟩ := hp
      exact hrep_sub Q₁ r c hp'
    · by_cases hr : r.val < k
      · let t : Fin k := ⟨r.val, hr⟩
        have hdir : s.dir = inst.dirs ⟨t.val, lt_of_lt_of_le t.isLt hkd⟩ := inst.segs_dir r s hs
        obtain ⟨p, hp_round, hps⟩ :=
          dirRoundSelect_hits_seg _ inst.points hdir (inst.segs_nonempty r s hs)
            (hx'.2 r s hs) (fun c => ω ⟨t, c⟩)
        refine ⟨p, Finset.mem_union_left _ ?_, hps⟩
        simp only [primarySelect, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨t, hp_round⟩
      · have hrk : k ≤ r.val := not_lt.mp hr
        by_cases hhit : ∃ p ∈ Q₁, s.contains p
        · obtain ⟨p, hpQ₁, hps⟩ := hhit
          exact ⟨p, Finset.mem_union_left _ hpQ₁, hps⟩
        · push Not at hhit
          obtain ⟨p₀, hp₀P, hp₀s⟩ := inst.segs_nonempty r s hs
          have hdir : s.dir = inst.dirs r := inst.segs_dir r s hs
          have hp₀s' := (DirSeg.contains_iff s p₀).mp hp₀s
          have hp₀_perp : (inst.dirs r).perp p₀ = s.offset := by rw [← hdir]; exact hp₀s'.1
          have hc_mem : s.offset ∈ dirOffsets (inst.dirs r) inst.points :=
            hp₀_perp ▸ mem_dirOffsets_of_mem hp₀P
          set L := dirLinePts (inst.dirs r) inst.points s.offset
          let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
          have hSne : S.Nonempty := by
            have hmem : p₀ ∈ L := mem_dirLinePts.mpr ⟨hp₀P, hp₀_perp⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀s⟩⟩
          let iv : Fin L.length × Fin L.length := (S.min' hSne, S.max' hSne)
          have hiv : iv ∈ residualDirIntervals inst Q₁ r s.offset := by
            simp only [residualDirIntervals, Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨s, ⟨hs, rfl, hhit⟩, ?_⟩
            dsimp only [iv, S, L]
            rw [dite_eq_left hSne]
            exact Finset.mem_singleton_self _
          let w : Fin L.length → ℝ := fun i => inst.weight L[i]
          have hw : ∀ i, 0 ≤ w i := fun i =>
            inst.weight_nonneg _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
          obtain ⟨j, hjQ₂, hlj, hjr⟩ := (is1DHittingSet_iff _ _).mp
            (exists_opt1D (residualDirIntervals inst Q₁ r s.offset) w hw
              (residualDirIntervals_valid inst Q₁ r s.offset)).choose_spec.1 iv hiv
          have hjs : s.contains L[j] := by
            rw [DirSeg.contains_iff]
            have hls := (DirSeg.contains_iff s L[S.min' hSne]).mp
              (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
            have hrs := (DirSeg.contains_iff s L[S.max' hSne]).mp
              (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
            have hjp : (inst.dirs r).perp L[j] = s.offset :=
              (mem_dirLinePts.mp (List.getElem_mem j.isLt)).2
            refine ⟨by rw [hdir]; exact hjp, ?_, ?_⟩
            · have h1 := hls.2.1; rw [hdir] at h1 ⊢
              exact le_trans h1 (dirLinePts_para_mono hlj)
            · have h2 := hrs.2.2; rw [hdir] at h2 ⊢
              exact le_trans (dirLinePts_para_mono hjr) h2
          refine ⟨L[j], Finset.mem_union_right _ ?_, hjs⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            dirLineRepairSelect, Finset.mem_image]
          exact ⟨r, hrk, s.offset, hc_mem, j, hjQ₂, rfl⟩
  have hline_le (Q₁ : Finset (ℝ × ℝ)) (r : Fin inst.d) (c : ℝ) :
      let L := dirLinePts (inst.dirs r) inst.points c
      let sel : Fin L.length → Bool := fun i => decide (L[i] ∈ Q₁)
      opt1D (residualDirIntervals inst Q₁ r c) (fun i => inst.weight L[i]) ≤
        ∑ i : Fin L.length,
          if sel i = false ∧ 1 ≤ blockMass (fun j => x L[j]) sel i then
            inst.weight L[i] * x L[i]
          else 0 := by
    intro L sel
    let xl : Fin L.length → ℝ := fun i => x L[i]
    let y : Fin L.length → ℝ := fun i =>
      if sel i = false ∧ 1 ≤ blockMass xl sel i then xl i else 0
    have hw : ∀ i : Fin L.length, 0 ≤ inst.weight L[i] := fun i =>
      inst.weight_nonneg _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
    have hy0 : ∀ i : Fin L.length, 0 ≤ y i := fun i => by
      dsimp only [y]; split_ifs
      · exact (hx'.1 _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1).1
      · exact le_rfl
    have hy1 : ∀ i : Fin L.length, y i ≤ 1 := fun i => by
      dsimp only [y]; split_ifs
      · exact (hx'.1 _ (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1).2
      · exact zero_le_one
    have hfeas : ∀ iv ∈ residualDirIntervals inst Q₁ r c,
        1 ≤ ∑ j ∈ Finset.Icc iv.1 iv.2, y j := by
      intro iv hiv
      simp only [residualDirIntervals, Finset.mem_biUnion, Finset.mem_filter] at hiv
      obtain ⟨s, ⟨hsr, hsc, hsunhit⟩, hsiv⟩ := hiv
      have hdir : s.dir = inst.dirs r := inst.segs_dir r s hsr
      let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
      split_ifs at hsiv with hSne
      · simp only [Finset.mem_singleton] at hsiv; subst hsiv
        have hIcc : Finset.Icc (S.min' hSne) (S.max' hSne) = S := by
          ext i
          simp only [Finset.mem_Icc, S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            rw [DirSeg.contains_iff]
            have hls := (DirSeg.contains_iff s L[S.min' hSne]).mp
              (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
            have hrs := (DirSeg.contains_iff s L[S.max' hSne]).mp
              (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
            have hip : (inst.dirs r).perp L[i] = c :=
              (mem_dirLinePts.mp (List.getElem_mem i.isLt)).2
            refine ⟨by rw [hdir, hsc]; exact hip, ?_, ?_⟩
            · have ha := hls.2.1; rw [hdir] at ha ⊢
              exact le_trans ha (dirLinePts_para_mono h1)
            · have hb := hrs.2.2; rw [hdir] at hb ⊢
              exact le_trans (dirLinePts_para_mono h2) hb
          · intro his
            exact ⟨Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩),
              Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)⟩
        have hsum_xl : ∑ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), xl j =
            segSum inst.points s.contains x := by
          rw [hIcc, segSum_eq_sum_filter]
          have himg : S.image (fun i : Fin L.length => L[i]) =
              inst.points.filter (fun p => s.contains p) := by
            ext p
            simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩
              exact ⟨(mem_dirLinePts.mp (List.getElem_mem i.isLt)).1, hi⟩
            · rintro ⟨hpP, hps⟩
              have hp_perp : (inst.dirs r).perp p = c := by
                rw [← hdir, ← hsc]; exact ((DirSeg.contains_iff s p).mp hps).1
              have hmem : p ∈ L := mem_dirLinePts.mpr ⟨hpP, hp_perp⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
              exact ⟨⟨i, hi⟩, hps, rfl⟩
          rw [← himg]
          exact (Finset.sum_image (f := x) (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
            Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts _ _ _)).mp hij)).symm
        have hmass_ge : 1 ≤ ∑ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), xl j := by
          rw [hsum_xl]; exact hx'.2 r s hsr
        have hall_un : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), sel j = false := by
          intro j hj
          have hjS : j ∈ S := hIcc ▸ hj
          have hjs : s.contains L[j] := (Finset.mem_filter.mp hjS).2
          simp only [sel, decide_eq_false_iff_not]
          intro hmem; exact hsunhit L[j] hmem hjs
        have hsub_block : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne),
            Finset.Icc (S.min' hSne) (S.max' hSne) ⊆ blockSet sel j := by
          intro j hj t ht
          rw [mem_blockSet]
          rcases le_or_gt t j with htj | hjt
          · exact Or.inl ⟨htj, fun u htu huj => hall_un u (Finset.mem_Icc.mpr
              ⟨le_trans (Finset.mem_Icc.mp ht).1 htu, le_trans huj (Finset.mem_Icc.mp hj).2⟩)⟩
          · exact Or.inr ⟨hjt, fun u hju hut => hall_un u (Finset.mem_Icc.mpr
              ⟨le_trans (Finset.mem_Icc.mp hj).1 hju, le_trans hut (Finset.mem_Icc.mp ht).2⟩)⟩
        have hy_eq : ∀ j ∈ Finset.Icc (S.min' hSne) (S.max' hSne), y j = xl j := by
          intro j hj
          have hbm : 1 ≤ blockMass xl sel j := by
            rw [blockMass_eq]
            exact hmass_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub_block j hj)
              (fun u _ _ => (hx'.1 _ (mem_dirLinePts.mp (List.getElem_mem u.isLt)).1).1))
          simp [y, hall_un j hj, hbm]
        rw [Finset.sum_congr rfl hy_eq]
        exact hmass_ge
      · simp at hsiv
    refine (opt1D_le_lp hw hy0 hy1 (residualDirIntervals_valid inst Q₁ r c) hfeas).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
    dsimp only [y]; split_ifs <;> ring
  let heavyEvt (r : Fin inst.d) (c : ℝ)
      (i : Fin (dirLinePts (inst.dirs r) inst.points c).length) (ω : Ω) : Prop :=
    decide ((dirLinePts (inst.dirs r) inst.points c)[i] ∈ primarySelect inst k hkd x ω) = false ∧
    1 ≤ blockMass (fun j => x (dirLinePts (inst.dirs r) inst.points c)[j])
      (fun j => decide
        ((dirLinePts (inst.dirs r) inst.points c)[j] ∈ primarySelect inst k hkd x ω)) i
  have hmeas_E (r : Fin inst.d) (hr : k ≤ r.val) (c : ℝ)
      (i : Fin (dirLinePts (inst.dirs r) inst.points c).length) :
      MeasurableSet {ω : Ω | heavyEvt r c i ω} := by
    obtain ⟨hm, -, -⟩ := remainingLine_primary_indep inst k hkd hx'.1 r hr c
    have hm2 : Measurable (fun ω : Ω =>
        blockMass (fun j => x (dirLinePts (inst.dirs r) inst.points c)[j])
          (fun j => decide ((dirLinePts (inst.dirs r) inst.points c)[j] ∈
            primarySelect inst k hkd x ω)) i) :=
      (measurable_of_finite (fun f : Fin (dirLinePts (inst.dirs r) inst.points c).length → Bool =>
        blockMass (fun j => x (dirLinePts (inst.dirs r) inst.points c)[j]) f i)).comp
        (Measurable.of_eval hm)
    exact ((hm i) (measurableSet_singleton false)).inter (measurableSet_le measurable_const hm2)
  let remOrient : Finset (Fin inst.d) := Finset.univ.filter fun r : Fin inst.d => k ≤ r.val
  let U : Ω → ℝ := fun ω =>
    inst.setWeight (primarySelect inst k hkd x ω) +
      ∑ r ∈ remOrient, ∑ c ∈ dirOffsets (inst.dirs r) inst.points,
        ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
          if heavyEvt r c i ω then
            inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
              x (dirLinePts (inst.dirs r) inst.points c)[i]
          else 0
  have hle_U : ∀ ω, inst.setWeight (alg ω) ≤ U ω := fun ω => by
    have h1 := inst.setWeight_union_le (Q₁ := primarySelect inst k hkd x ω)
      (Q₂ := remOrient.biUnion fun r => (dirOffsets (inst.dirs r) inst.points).biUnion fun c =>
        dirLineRepairSelect inst (primarySelect inst k hkd x ω) r c)
      (primarySelect_subset inst k hkd x ω)
    have h2 : inst.setWeight (remOrient.biUnion fun r =>
        (dirOffsets (inst.dirs r) inst.points).biUnion fun c =>
          dirLineRepairSelect inst (primarySelect inst k hkd x ω) r c) ≤
        ∑ r ∈ remOrient, ∑ c ∈ dirOffsets (inst.dirs r) inst.points,
          ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
            if heavyEvt r c i ω then
              inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
                x (dirLinePts (inst.dirs r) inst.points c)[i]
            else 0 := by
      rw [DOrientInstance.setWeight_eq]
      refine (sum_biUnion_le_of_nonneg fun r _ p hp => ?_).trans ?_
      · simp only [Finset.mem_biUnion] at hp
        obtain ⟨c, -, hp'⟩ := hp
        exact inst.weight_nonneg p (hrep_sub _ r c hp')
      · refine Finset.sum_le_sum fun r _ => ?_
        refine (sum_biUnion_le_of_nonneg fun c _ p hp =>
          inst.weight_nonneg p (hrep_sub _ r c hp)).trans ?_
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← DOrientInstance.setWeight_eq, hrep_wt]
        exact hline_le _ r c
    exact h1.trans (add_le_add le_rfl h2)
  have hmeas_alg : Measurable (fun ω => inst.setWeight (alg ω)) :=
    measurable_comp_primarySelect inst k hkd x fun Q₁ =>
      inst.setWeight (Q₁ ∪ remOrient.biUnion fun r =>
        (dirOffsets (inst.dirs r) inst.points).biUnion fun c => dirLineRepairSelect inst Q₁ r c)
  have hint_alg : Integrable (fun ω => inst.setWeight (alg ω)) μ :=
    Integrable.of_bound hmeas_alg.aestronglyMeasurable (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := ((DOrientInstance.isHittingSet_iff _ _).mp (hvalid ω)).1
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_ph1 : Integrable (fun ω => inst.setWeight (primarySelect inst k hkd x ω)) μ :=
    Integrable.of_bound
      (measurable_comp_primarySelect inst k hkd x inst.setWeight).aestronglyMeasurable
      (inst.setWeight inst.points)
      (Filter.Eventually.of_forall fun ω => by
        have hsub := primarySelect_subset inst k hkd x ω
        rw [Real.norm_of_nonneg (inst.setWeight_nonneg hsub)]
        exact inst.setWeight_mono hsub (Finset.Subset.refl _))
  have hint_ph2 : Integrable (fun ω =>
      ∑ r ∈ remOrient, ∑ c ∈ dirOffsets (inst.dirs r) inst.points,
        ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
          if heavyEvt r c i ω then
            inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
              x (dirLinePts (inst.dirs r) inst.points c)[i]
          else 0) μ :=
    integrable_finsetSum _ fun r hr =>
      integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun i _ =>
          integrable_ite_const (hmeas_E r (Finset.mem_filter.mp hr).2 c i) _
  have hEU : ∫ ω, U ω ∂μ ≤
      ((k : ℝ) + ((inst.d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) *
        inst.lpValue x := by
    change ∫ ω, (inst.setWeight (primarySelect inst k hkd x ω) + _) ∂μ ≤ _
    rw [integral_add hint_ph1 hint_ph2,
      integral_finsetSum _ fun r hr => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun i _ =>
          integrable_ite_const (hmeas_E r (Finset.mem_filter.mp hr).2 c i) _]
    have hph1 := primary_expected_cost_le inst k hkd hx'.1
    have hper_r : ∀ r ∈ remOrient,
        ∫ ω, (∑ c ∈ dirOffsets (inst.dirs r) inst.points,
          ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
            if heavyEvt r c i ω then
              inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
                x (dirLinePts (inst.dirs r) inst.points c)[i]
            else 0) ∂μ ≤
        ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) * inst.lpValue x := by
      intro r hr
      have hrk : k ≤ r.val := (Finset.mem_filter.mp hr).2
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun i _ =>
        integrable_ite_const (hmeas_E r hrk c i) _]
      have hper_c : ∀ c ∈ dirOffsets (inst.dirs r) inst.points,
          ∫ ω, (∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
            if heavyEvt r c i ω then
              inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
                x (dirLinePts (inst.dirs r) inst.points c)[i]
            else 0) ∂μ ≤
          ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) *
            ∑ p ∈ inst.points with (inst.dirs r).perp p = c, inst.weight p * x p := by
        intro c _
        rw [integral_finsetSum _ fun i _ => integrable_ite_const (hmeas_E r hrk c i) _]
        have hstep : ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
            ∫ ω, (if heavyEvt r c i ω then
              inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
                x (dirLinePts (inst.dirs r) inst.points c)[i]
            else 0) ∂μ ≤
            ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
              ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) *
                (inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
                  x (dirLinePts (inst.dirs r) inst.points c)[i]) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_ite_const (hmeas_E r hrk c i)]
          have hprob := d_orient_heavy_block_prob_le inst hk1 hkd hx'.1 r hrk c i
          have hP := (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1
          exact mul_le_mul_of_nonneg_right hprob
            (mul_nonneg (inst.weight_nonneg _ hP) (hx'.1 _ hP).1)
        refine hstep.trans_eq ?_
        rw [← Finset.mul_sum]
        congr 1
        have himg :
            (Finset.univ : Finset (Fin (dirLinePts (inst.dirs r) inst.points c).length)).image
              (fun i => (dirLinePts (inst.dirs r) inst.points c)[i]) =
            inst.points.filter (fun p => (inst.dirs r).perp p = c) := by
          ext p
          rw [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨i, -, rfl⟩; exact mem_dirLinePts.mp (List.getElem_mem i.isLt)
          · intro hp
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_dirLinePts.mpr hp)
            exact ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩
        rw [← himg]
        exact (Finset.sum_image (f := fun p => inst.weight p * x p)
          (g := fun i : Fin (dirLinePts (inst.dirs r) inst.points c).length =>
            (dirLinePts (inst.dirs r) inst.points c)[i]) fun i _ j _ hij =>
          Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts _ _ _)).mp hij)).symm
      refine (Finset.sum_le_sum hper_c).trans_eq ?_
      rw [← Finset.mul_sum, DOrientInstance.lpValue_eq, sum_dirOffsets_fiberwise]
    have hcard_rem : remOrient.card = inst.d - k := by
      have hbi : remOrient = (Finset.range (inst.d - k)).attach.image fun j =>
          ⟨k + j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
        ext r
        simp only [remOrient, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hr
          exact ⟨⟨r.val - k, Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨⟨j, hj⟩, rfl⟩; dsimp only; omega
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
        have := Fin.mk.inj h; omega)), Finset.card_attach, Finset.card_range]
    have hrem_sum : ∑ r ∈ remOrient,
        ∫ ω, (∑ c ∈ dirOffsets (inst.dirs r) inst.points,
          ∑ i : Fin (dirLinePts (inst.dirs r) inst.points c).length,
            if heavyEvt r c i ω then
              inst.weight (dirLinePts (inst.dirs r) inst.points c)[i] *
                x (dirLinePts (inst.dirs r) inst.points c)[i]
            else 0) ∂μ ≤
        ((inst.d - k : ℕ) : ℝ) * (((k : ℝ) + 1) * Real.exp (-(k : ℝ)) * inst.lpValue x) := by
      refine (Finset.sum_le_sum hper_r).trans_eq ?_
      rw [Finset.sum_const, hcard_rem, nsmul_eq_mul]
    linarith
  exact ⟨hvalid, hint_alg, (integral_mono hint_alg (hint_ph1.add hint_ph2) hle_U).trans hEU⟩

/-- **Master Bound Eq. (1)** relative to `lpOpt` and `optCost`. -/
theorem d_orient_master_approx (inst : DOrientInstance) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ inst.d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (alg : Ω → Finset (ℝ × ℝ)),
      (∀ ω, inst.IsHittingSet (alg ω)) ∧
      Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤
        ((k : ℝ) + ((inst.d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) * inst.lpOpt ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤
        ((k : ℝ) + ((inst.d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) *
          inst.optCost := by
  obtain ⟨x, hx, hxlp⟩ := inst.exists_lpOpt
  obtain ⟨hval, hint, hbd⟩ := d_orient_master_approx_of_lp inst hk1 hkd hx
  rw [hxlp] at hbd
  have hc_nn : (0 : ℝ) ≤ (k : ℝ) + ((inst.d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) :=
    by positivity
  exact ⟨_, inferInstance, piUnitUniform (PrimaryIdx inst k hkd), inferInstance,
    dOrientSelect inst k hkd x, hval, hint, hbd,
    hbd.trans (mul_le_mul_of_nonneg_left inst.lpOpt_le_optCost hc_nn)⟩

/-- Analytic parameter optimization for `d ≥ 2`: choosing `k = ⌈ln d + ln ln d⌉` yields
`1 ≤ k ≤ d` and `k + (d - k)(k + 1)e^{-k} ≤ ln d + ln ln d + 7` (`main.tex:823-825`). -/
theorem d_orient_param_bound {d : ℕ} (hd : 2 ≤ d) :
    let k : ℕ := min d ⌈Real.log (d : ℝ) + Real.log (Real.log (d : ℝ))⌉₊
    1 ≤ k ∧ k ≤ d ∧
    ((k : ℝ) + ((d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) ≤
      Real.log (d : ℝ) + Real.log (Real.log (d : ℝ)) + 7 := by
  intro k
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have he1_lt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact he1_lt4
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hlogd_ge : Real.log 2 ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by norm_num) hd2
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hlogd_half : (1 : ℝ) / 2 < Real.log (d : ℝ) := by linarith
  let L : ℝ := Real.log (d : ℝ) + Real.log (Real.log (d : ℝ))
  have hL_pos : 0 < L := by
    have hprod : 1 < (d : ℝ) * Real.log (d : ℝ) := by nlinarith
    have hsum_eq : L = Real.log ((d : ℝ) * Real.log (d : ℝ)) :=
      (Real.log_mul hd_pos.ne' hlogd_pos.ne').symm
    rw [hsum_eq]
    exact Real.log_pos hprod
  have hlogd_lt_half_d : Real.log (d : ℝ) < (d : ℝ) / 2 := by
    have h1 : Real.log ((d : ℝ) / 2) ≤ (d : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log (d : ℝ) = Real.log ((d : ℝ) / 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    linarith
  have hL_lt_d1 : L < (d : ℝ) - 1 := by
    have hll : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hlogd_pos
    linarith
  have hceil_le : ⌈L⌉₊ ≤ d - 1 := by
    refine Nat.ceil_le.mpr ?_
    have hd1 : 1 ≤ d := by omega
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hd1
    rw [this]; exact hL_lt_d1.le
  have hk_eq : k = ⌈L⌉₊ := min_eq_right (le_trans hceil_le (Nat.sub_le d 1))
  have hk1 : 1 ≤ k := by
    rw [hk_eq]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hL_pos).ne'
  have hkd : k ≤ d := min_le_left _ _
  have hL_le_k : L ≤ (k : ℝ) := hk_eq ▸ Nat.le_ceil L
  have hk_lt_L1 : (k : ℝ) < L + 1 := by
    rw [hk_eq]; exact Nat.ceil_lt_add_one hL_pos.le
  have hexp_le : Real.exp (-(k : ℝ)) ≤ 1 / ((d : ℝ) * Real.log (d : ℝ)) := by
    have h1 : Real.exp (-(k : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg hL_le_k)
    have h2 : Real.exp (-L) = 1 / ((d : ℝ) * Real.log (d : ℝ)) := by
      have hsum_eq : L = Real.log ((d : ℝ) * Real.log (d : ℝ)) :=
        (Real.log_mul hd_pos.ne' hlogd_pos.ne').symm
      rw [Real.exp_neg, hsum_eq, Real.exp_log (mul_pos hd_pos hlogd_pos), one_div]
    exact h1.trans_eq h2
  have hdk_le : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
  have hrem_le : ((d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) ≤ 6 := by
    have h1 : ((d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) ≤
        (d : ℝ) * (L + 2) * (1 / ((d : ℝ) * Real.log (d : ℝ))) := by
      have hm1 : ((d - k : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ (d : ℝ) * (L + 2) :=
        mul_le_mul hdk_le (by linarith) (by positivity) hd_pos.le
      exact mul_le_mul hm1 hexp_le (Real.exp_pos _).le (by positivity)
    have h2 : (d : ℝ) * (L + 2) * (1 / ((d : ℝ) * Real.log (d : ℝ))) =
        1 + Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) + 2 / Real.log (d : ℝ) := by
      dsimp only [L]; field_simp [hd_pos.ne', hlogd_pos.ne']
    have hll_le : Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) ≤ 1 := by
      rw [div_le_one hlogd_pos]
      linarith [Real.log_le_sub_one_of_pos hlogd_pos]
    have h2_le : 2 / Real.log (d : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hlogd_pos]; linarith
    linarith
  exact ⟨hk1, hkd, by linarith⟩

/-- **Theorem `thm:d-orient` (`main.tex:225-234`, proof `main.tex:821-825`)**:
for any weighted Hitting Set instance with segments of `d ≥ 2` distinct orientations, there is a
randomized algorithm returning a valid hitting set with expected weight at most
`(ln d + ln ln d + 7) * LP ≤ (ln d + ln ln d + 7) * OPT`. -/
theorem d_orient_weighted_approx (inst : DOrientInstance) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (alg : Ω → Finset (ℝ × ℝ)),
      (∀ ω, inst.IsHittingSet (alg ω)) ∧
      Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤
        (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) * inst.lpOpt ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤
        (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) * inst.optCost := by
  let k : ℕ := min inst.d ⌈Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ))⌉₊
  obtain ⟨hk1, hkd, hc_le⟩ := d_orient_param_bound inst.hd
  obtain ⟨Ω, hM, μ, hP, alg, hval, hint, hlp, hopt⟩ := d_orient_master_approx inst hk1 hkd
  have hlp_nn : 0 ≤ inst.lpOpt := by
    obtain ⟨x, hx, hxv⟩ := inst.exists_lpOpt
    have hx' := (DOrientInstance.isLPFeasible_iff inst x).mp hx
    rw [← hxv, DOrientInstance.lpValue_eq]
    exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx'.1 p hp).1
  have hopt_nn : 0 ≤ inst.optCost := le_trans hlp_nn inst.lpOpt_le_optCost
  exact ⟨Ω, hM, μ, hP, alg, hval, hint,
    hlp.trans (mul_le_mul_of_nonneg_right hc_le hlp_nn),
    hopt.trans (mul_le_mul_of_nonneg_right hc_le hopt_nn)⟩

/-- Weighted Hitting Set instance where each object is a union of at most `h` segments drawn from
`d ≥ 2` distinct orientations (`main.tex:827-836`). -/
structure UnionSegInstance where
  /-- Number of distinct orientations (`d ≥ 2`). -/
  d : ℕ
  /-- At least two orientations. -/
  hd : 2 ≤ d
  /-- Maximum number of segments per object (`h ≥ 1`). -/
  h : ℕ
  /-- At least one segment per object. -/
  hh : 1 ≤ h
  /-- The `d` orientation vectors. -/
  dirs : Fin d → Dir2D
  /-- Distinct orientations are pairwise non-parallel. -/
  dirs_nonparallel : ∀ i j : Fin d, i ≠ j →
    (dirs i).dx * (dirs j).dy ≠ (dirs i).dy * (dirs j).dx
  /-- Finite candidate point set `P ⊆ ℝ²`. -/
  points : Finset (ℝ × ℝ)
  /-- Point weights `w : ℝ² → ℝ`. -/
  weight : (ℝ × ℝ) → ℝ
  /-- Weights are nonnegative on `P`. -/
  weight_nonneg : ∀ p ∈ points, 0 ≤ weight p
  /-- Finite family of objects, each a finite union of at most `h` oriented segments. -/
  objects : Finset (Finset DirSeg)
  /-- Each object is a union of at most `h` segments. -/
  objects_card : ∀ O ∈ objects, O.card ≤ h
  /-- Every segment in every object uses one of the `d` orientations. -/
  objects_dir : ∀ O ∈ objects, ∀ s ∈ O, ∃ r : Fin d, s.dir = dirs r
  /-- Every object contains at least one candidate point of `P`. -/
  objects_nonempty : ∀ O ∈ objects, ∃ p ∈ points, ∃ s ∈ O, s.contains p

namespace UnionSegInstance

/-- Incidence predicate between a point `p` and an object `O` (union of segments). -/
def objContains (O : Finset DirSeg) (p : ℝ × ℝ) : Prop :=
  ∃ s ∈ O, s.contains p

/-- Validity of a hitting set `Q` for `UnionSegInstance`. -/
def IsHittingSet (inst : UnionSegInstance) (Q : Finset (ℝ × ℝ)) : Prop :=
  Q ⊆ inst.points ∧ ∀ O ∈ inst.objects, ∃ p ∈ Q, objContains O p

/-- Total weight of a point subset `Q`. -/
def setWeight (inst : UnionSegInstance) (Q : Finset (ℝ × ℝ)) : ℝ :=
  ∑ p ∈ Q, inst.weight p

/-- Natural LP feasibility for `UnionSegInstance`. -/
def IsLPFeasible (inst : UnionSegInstance) (x : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
    ∀ O ∈ inst.objects, 1 ≤ segSum inst.points (objContains O) x

/-- LP objective value `∑_{p ∈ P} w(p) x_p`. -/
def lpValue (inst : UnionSegInstance) (x : (ℝ × ℝ) → ℝ) : ℝ :=
  ∑ p ∈ inst.points, inst.weight p * x p

end UnionSegInstance

/-- **Corollary `cor:union_of_segments` (`main.tex:829-836`)**: for any weighted Hitting Set
instance where each object is a union of at most `h` segments of `d ≥ 2` distinct orientations and
any LP-feasible solution `x`, there is a randomized algorithm returning a valid hitting set with
expected weight at most `h * (ln d + ln ln d + 7) * LP(x)`. -/
theorem union_of_segments_weighted_approx (inst : UnionSegInstance) {x : (ℝ × ℝ) → ℝ}
    (hx : inst.IsLPFeasible x) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (alg : Ω → Finset (ℝ × ℝ)),
      (∀ ω, inst.IsHittingSet (alg ω)) ∧
      Integrable (fun ω => inst.setWeight (alg ω)) μ ∧
      (∫ ω, inst.setWeight (alg ω) ∂μ) ≤
        (inst.h : ℝ) * (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) *
          inst.lpValue x := by
  classical
  have hh_pos : (0 : ℝ) < (inst.h : ℝ) := Nat.cast_pos.mpr inst.hh
  have hpick : ∀ O : {O // O ∈ inst.objects},
      ∃ s ∈ O.1, (1 : ℝ) / inst.h ≤ segSum inst.points s.contains x := by
    intro ⟨O, hO⟩
    have hO_lp : 1 ≤ segSum inst.points (UnionSegInstance.objContains O) x := hx.2 O hO
    have hO_ne : O.Nonempty := by
      obtain ⟨_, _, s, hsO, _⟩ := inst.objects_nonempty O hO
      exact ⟨s, hsO⟩
    have hsum_le : segSum inst.points (UnionSegInstance.objContains O) x ≤
        ∑ s ∈ O, segSum inst.points s.contains x := by
      rw [segSum_eq_sum_filter]
      have hsub : inst.points.filter (fun p => UnionSegInstance.objContains O p) ⊆
          O.biUnion fun s => inst.points.filter fun p => s.contains p := by
        intro p hp
        obtain ⟨hpP, s, hsO, hps⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨s, hsO, Finset.mem_filter.mpr ⟨hpP, hps⟩⟩
      calc ∑ p ∈ inst.points with UnionSegInstance.objContains O p, x p
          ≤ ∑ p ∈ O.biUnion (fun s => inst.points.filter fun p => s.contains p), x p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
              obtain ⟨s, -, hp'⟩ := Finset.mem_biUnion.mp hp
              exact (hx.1 p (Finset.mem_filter.mp hp').1).1
        _ ≤ ∑ s ∈ O, ∑ p ∈ inst.points with s.contains p, x p :=
            sum_biUnion_le_of_nonneg fun s _ p hp => (hx.1 p (Finset.mem_filter.mp hp).1).1
        _ = ∑ s ∈ O, segSum inst.points s.contains x :=
            Finset.sum_congr rfl fun s _ => (segSum_eq_sum_filter inst.points s.contains x).symm
    obtain ⟨s₀, hs₀O, hs₀max⟩ := O.exists_max_image (fun s => segSum inst.points s.contains x) hO_ne
    refine ⟨s₀, hs₀O, ?_⟩
    rw [div_le_iff₀ hh_pos]
    have hcard_le : (O.card : ℝ) ≤ (inst.h : ℝ) := by exact_mod_cast inst.objects_card O hO
    have hmax_nn : 0 ≤ segSum inst.points s₀.contains x := by
      rw [segSum_eq_sum_filter]
      exact Finset.sum_nonneg fun p hp => (hx.1 p (Finset.mem_filter.mp hp).1).1
    have hbound : ∑ s ∈ O, segSum inst.points s.contains x ≤
        (O.card : ℝ) * segSum inst.points s₀.contains x := by
      calc ∑ s ∈ O, segSum inst.points s.contains x
          ≤ ∑ _s ∈ O, segSum inst.points s₀.contains x := Finset.sum_le_sum fun s hs => hs₀max s hs
        _ = (O.card : ℝ) * segSum inst.points s₀.contains x := by
          rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith
  choose segOf hseg_mem hseg_mass using hpick
  let chosenSegs : Finset DirSeg := inst.objects.attach.image segOf
  let dInst : DOrientInstance :=
    { d := inst.d
      hd := inst.hd
      dirs := inst.dirs
      dirs_nonparallel := inst.dirs_nonparallel
      points := inst.points
      weight := inst.weight
      weight_nonneg := inst.weight_nonneg
      segs := fun r => chosenSegs.filter fun s => s.dir = inst.dirs r
      segs_dir := fun _ _ hs => (Finset.mem_filter.mp hs).2
      segs_nonempty := fun r s hs => by
        obtain ⟨hcs, -⟩ := Finset.mem_filter.mp hs
        simp only [chosenSegs, Finset.mem_image, Finset.mem_attach, true_and] at hcs
        obtain ⟨O, rfl⟩ := hcs
        have hpos : 0 < segSum inst.points (segOf O).contains x :=
          lt_of_lt_of_le (by positivity) (hseg_mass O)
        rw [segSum_eq_sum_filter] at hpos
        by_contra hnone
        push Not at hnone
        have hemp : inst.points.filter (fun p => (segOf O).contains p) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hpP, hps⟩; exact hnone p hpP hps
        rw [hemp, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos }
  let y : (ℝ × ℝ) → ℝ := fun p => min 1 ((inst.h : ℝ) * x p)
  have hy_feas : dInst.IsLPFeasible y := by
    rw [DOrientInstance.isLPFeasible_iff]
    refine ⟨fun p hp => ⟨le_min zero_le_one (mul_nonneg hh_pos.le (hx.1 p hp).1), min_le_left _ _⟩,
      fun r s hs => ?_⟩
    obtain ⟨hcs, -⟩ := Finset.mem_filter.mp hs
    simp only [chosenSegs, Finset.mem_image, Finset.mem_attach, true_and] at hcs
    obtain ⟨O, rfl⟩ := hcs
    rw [segSum_eq_sum_filter]
    by_cases hbig : ∃ p ∈ inst.points.filter (fun p => (segOf O).contains p),
        1 ≤ (inst.h : ℝ) * x p
    · obtain ⟨p₀, hp₀, hbig₀⟩ := hbig
      calc (1 : ℝ) = y p₀ := (min_eq_left hbig₀).symm
        _ ≤ ∑ p ∈ inst.points with (segOf O).contains p, y p :=
            Finset.single_le_sum (fun p hp =>
              le_min zero_le_one (mul_nonneg hh_pos.le (hx.1 p (Finset.mem_filter.mp hp).1).1)) hp₀
    · push Not at hbig
      have heq : ∑ p ∈ inst.points with (segOf O).contains p, y p =
          (inst.h : ℝ) * segSum inst.points (segOf O).contains x := by
        rw [segSum_eq_sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => min_eq_right (le_of_lt (hbig p hp))
      rw [heq]
      have hm := hseg_mass O
      rw [div_le_iff₀ hh_pos] at hm
      linarith
  have hy_val : dInst.lpValue y ≤ (inst.h : ℝ) * inst.lpValue x := by
    rw [DOrientInstance.lpValue_eq, UnionSegInstance.lpValue, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have h1 : y p ≤ (inst.h : ℝ) * x p := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (inst.weight_nonneg p hp)
    linarith
  let k : ℕ := min inst.d ⌈Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ))⌉₊
  obtain ⟨hk1, hkd, hc_le⟩ := d_orient_param_bound inst.hd
  obtain ⟨hval, hint, hbd⟩ := d_orient_master_approx_of_lp dInst hk1 hkd hy_feas
  have hval_union : ∀ ω, inst.IsHittingSet (dOrientSelect dInst k hkd y ω) := fun ω => by
    have hv := (DOrientInstance.isHittingSet_iff _ _).mp (hval ω)
    refine ⟨hv.1, fun O hO => ?_⟩
    obtain ⟨r, hr⟩ := inst.objects_dir O hO (segOf ⟨O, hO⟩) (hseg_mem ⟨O, hO⟩)
    have hmem : segOf ⟨O, hO⟩ ∈ dInst.segs r :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨O, hO⟩, Finset.mem_attach _ _, rfl⟩, hr⟩
    obtain ⟨p, hpQ, hps⟩ := hv.2 r (segOf ⟨O, hO⟩) hmem
    exact ⟨p, hpQ, segOf ⟨O, hO⟩, hseg_mem ⟨O, hO⟩, hps⟩
  have hlp_y_nn : 0 ≤ dInst.lpValue y := by
    rw [DOrientInstance.lpValue_eq]
    exact Finset.sum_nonneg fun p hp =>
      mul_nonneg (inst.weight_nonneg p hp) (le_min zero_le_one (mul_nonneg hh_pos.le (hx.1 p hp).1))
  have hc_nn : 0 ≤ Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7 :=
    le_trans (by positivity) hc_le
  have hsw : ∀ Q, inst.setWeight Q = dInst.setWeight Q := fun Q => by
    rw [UnionSegInstance.setWeight, DOrientInstance.setWeight_eq]
  have hint_u : Integrable (fun ω => inst.setWeight (dOrientSelect dInst k hkd y ω))
      (piUnitUniform (PrimaryIdx dInst k hkd)) := by
    simpa only [hsw] using hint
  have hbd_final : ∫ ω, inst.setWeight (dOrientSelect dInst k hkd y ω)
      ∂(piUnitUniform (PrimaryIdx dInst k hkd)) ≤
      (inst.h : ℝ) * (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) *
        inst.lpValue x := by
    simp only [hsw]
    calc ∫ ω, dInst.setWeight (dOrientSelect dInst k hkd y ω)
            ∂(piUnitUniform (PrimaryIdx dInst k hkd))
        ≤ ((k : ℝ) + ((inst.d - k : ℕ) : ℝ) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) *
            dInst.lpValue y := hbd
      _ ≤ (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) * dInst.lpValue y :=
          mul_le_mul_of_nonneg_right hc_le hlp_y_nn
      _ ≤ (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) *
            ((inst.h : ℝ) * inst.lpValue x) :=
          mul_le_mul_of_nonneg_left hy_val hc_nn
      _ = (inst.h : ℝ) * (Real.log (inst.d : ℝ) + Real.log (Real.log (inst.d : ℝ)) + 7) *
            inst.lpValue x := by ring
  exact ⟨_, inferInstance, piUnitUniform (PrimaryIdx dInst k hkd), inferInstance,
    dOrientSelect dInst k hkd y, hval_union, hint_u, hbd_final⟩

end Papers.arxiv_2605_14499
