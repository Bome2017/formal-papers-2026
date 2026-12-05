module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Random partition
   for Tokushige's $r$-wise intersecting conjecture", arXiv:2606.31075 (v1),
   https://arxiv.org/abs/2606.31075v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31075.TailSlicing

import PaperLib.Combinatorics.Enumerative.PitmanPartition
import Mathlib.Tactic.Positivity

/-!
# Supercritical Coordinate Slicing and Top-Slice Rigidity

Formalization of Proposition 3.3 in Section 3 ("Slicing above the
critical threshold") of Wu and Feng's resolution of Tokushige's $r$-wise intersecting conjecture
(`arXiv:2606.31075v1`), proved under standard Lean axioms:

1. **Local and Pitman-averaged cover inequalities**: covering $B \subseteq H$ by $s = r - 1$
   blocks $D_1, \ldots, D_s$ yields $w_B \le \sum_{j=1}^s (1 - w_{H \setminus D_j})$ via the
   cross-intersecting tail bound (`sum_tailWeight_le_sub_one_of_not_exists_mem`), and averaging
   against `Finpartition.pitmanWeight` produces the powerset expectation bound and weighted slice
   inequality (`\eqref{eq:weighted-local}`).
2. **Supercritical slice bound and top-slice rigidity**: for $r \ge 2$, $|H| \le r$,
   $(r - 1) / r < p < 1$, and tail probabilities in $[0, (r - 1) / r]$, every $r$-wise
   intersecting family $\mathcal{A}$ satisfies
   $\mu(\mathcal{A}) \le p - p\bigl(1 - (r - 1)\frac{1 - p}{p}\bigr)(1 - w_H) \le p$, with
   equality $\mu(\mathcal{A}) = p$ forcing $w_H = 1$, equivalently $\mathcal{A}_H = \mathcal{P}(T)$
   when all tail probabilities are strictly positive (`vecBiasedMeasure_sliceProbVec_le_sub`,
   `vecBiasedMeasure_sliceProbVec_le`,
   `tailWeight_top_eq_one_of_vecBiasedMeasure_sliceProbVec_eq`,
   `tailWeight_top_eq_one_iff_tailSection_top_eq_univ`,
   `tailSection_top_eq_univ_of_vecBiasedMeasure_sliceProbVec_eq`).

## Main declarations

- `Papers.arxiv_2606_31075.vecBiasedMeasure_sliceProbVec_le_sub`
- `Papers.arxiv_2606_31075.vecBiasedMeasure_sliceProbVec_le`
- `Papers.arxiv_2606_31075.tailWeight_top_eq_one_of_vecBiasedMeasure_sliceProbVec_eq`
- `Papers.arxiv_2606_31075.tailWeight_top_eq_one_iff_tailSection_top_eq_univ`
- `Papers.arxiv_2606_31075.tailSection_top_eq_univ_of_vecBiasedMeasure_sliceProbVec_eq`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`, Section 3):
- Section 3, Proposition 3.3 (`\label{prop:slicebound}`, lines 337–449):
  `vecBiasedMeasure_sliceProbVec_le_sub`, `vecBiasedMeasure_sliceProbVec_le`,
  `tailWeight_top_eq_one_of_vecBiasedMeasure_sliceProbVec_eq`,
  `tailWeight_top_eq_one_iff_tailSection_top_eq_univ`,
  `tailSection_top_eq_univ_of_vecBiasedMeasure_sliceProbVec_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

/-! ### Supercritical slice bound and top-slice rigidity -/

section SupercriticalSliceBound

/-- Local cover inequality: if $B \subseteq H$ is covered by $s$ sets $D_1, \ldots, D_s$, then
$w_B \le \sum_{j=1}^s (1 - w_{H \setminus D_j})$. -/
private lemma tailWeight_le_sum_one_sub_sdiff {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    (hs : 1 ≤ s) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ ((s + 1 : ℕ) - 1 : ℝ) / (s + 1 : ℕ)) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting (s + 1) 𝒜) {B : Finset α} (hBH : B ⊆ H)
    {D : Fin s → Finset α} (hcov : B ⊆ Finset.univ.biUnion D) :
    tailWeight H pTail 𝒜 B ≤ ∑ j : Fin s, (1 - tailWeight H pTail 𝒜 (H \ D j)) := by
  let F : Fin (s + 1) → Finset α := Fin.cons B (fun j ↦ H \ D j)
  have hFH : ∀ k, F k ⊆ H := Fin.forall_fin_succ.mpr ⟨hBH, fun _ ↦ Finset.sdiff_subset⟩
  have hDisj : ¬ ∃ x : α, ∀ k, x ∈ F k := by
    rintro ⟨x, hx⟩
    obtain ⟨hxB, hxD⟩ := Fin.forall_fin_succ.mp hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hcov hxB)
    exact (Finset.mem_sdiff.mp (hxD j)).2 hxj
  have hSum := sum_tailWeight_le_sub_one_of_not_exists_mem (by omega : 2 ≤ s + 1) hp0 hpr h𝒜
    hFH hDisj
  rw [Fin.sum_univ_succ] at hSum
  simp only [F, Fin.cons_zero, Fin.cons_succ] at hSum
  have hSub : ∑ j : Fin s, (1 - tailWeight H pTail 𝒜 (H \ D j)) =
      (s : ℝ) - ∑ j : Fin s, tailWeight H pTail 𝒜 (H \ D j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hSub]
  push_cast at hSum
  linarith

/-- Partition-padded local cover inequality: for every set partition $\pi$ of $B \subseteq H$ with
$|B| \le s$, $w_B \le \sum_{D \in \pi} y_D + (s - |\pi|) y_\emptyset$. -/
private lemma tailWeight_le_finpartition_sum {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    (hs : 1 ≤ s) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ ((s + 1 : ℕ) - 1 : ℝ) / (s + 1 : ℕ)) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting (s + 1) 𝒜) {B : Finset α} (hBH : B ⊆ H) (hBs : #B ≤ s)
    (π : Finpartition B) :
    tailWeight H pTail 𝒜 B ≤
      (∑ D ∈ π.parts, (1 - tailWeight H pTail 𝒜 (H \ D))) +
        ((s : ℝ) - (#π.parts : ℝ)) * (1 - tailWeight H pTail 𝒜 (H \ ∅)) := by
  let y : Finset α → ℝ := fun D ↦ 1 - tailWeight H pTail 𝒜 (H \ D)
  let m : ℕ := Fintype.card π.parts
  have hm : m = #π.parts := Fintype.card_coe π.parts
  have hms : m ≤ s := hm.trans_le (π.card_parts_le_card.trans hBs)
  let e : Fin m ≃ π.parts := (Fintype.equivFin π.parts).symm
  let D : Fin s → Finset α := fun j ↦ if hj : j.1 < m then (e ⟨j.1, hj⟩).1 else ∅
  have hcov : B ⊆ Finset.univ.biUnion D := by
    intro b hb
    let p : π.parts := ⟨π.part b, π.part_mem.mpr hb⟩
    let i : Fin m := e.symm p
    refine Finset.mem_biUnion.mpr ⟨⟨i.1, i.2.trans_le hms⟩, Finset.mem_univ _, ?_⟩
    simp only [D, i.2, ↓reduceDIte, Fin.eta]
    rw [e.apply_symm_apply p]
    exact π.mem_part hb
  have hCover := tailWeight_le_sum_one_sub_sdiff hs hp0 hpr h𝒜 hBH hcov
  change tailWeight H pTail 𝒜 B ≤ ∑ j : Fin s, y (D j) at hCover
  refine hCover.trans_eq ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s ↦ j.1 < m)]
  have hCardLt : #(Finset.univ.filter fun j : Fin s ↦ j.1 < m) = m := by
    conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (i : Fin m) _ ↦ (⟨i.1, i.2.trans_le hms⟩ : Fin s))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
  have hLeft : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < m), y (D j)) =
      ∑ C ∈ π.parts, y C := by
    have hBij : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < m), y (D j)) =
        ∑ i : Fin m, y (e i).1 := by
      symm
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.1, i.2.trans_le hms⟩ : Fin s))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ by simp [D, i.2]
    rw [hBij, e.sum_comp (fun p : π.parts ↦ y p.1), Finset.sum_coe_sort]
  have hRight : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 < m), y (D j)) =
      ((s : ℝ) - (#π.parts : ℝ)) * y ∅ := by
    have hConst : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 < m), y (D j)) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 < m), y ∅ :=
      Finset.sum_congr rfl fun j hj ↦ by simp [D, (Finset.mem_filter.mp hj).2]
    have hCardAdd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s))
      (fun j : Fin s ↦ j.1 < m) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      at hCardAdd
    rw [hCardLt] at hCardAdd
    have hCardGe : #(Finset.univ.filter fun j : Fin s ↦ ¬ j.1 < m) = s - m := by omega
    rw [hConst, Finset.sum_const, hCardGe, nsmul_eq_mul, Nat.cast_sub hms, hm]
  rw [hLeft, hRight]

/-- Local Pitman expectation inequality: for every $B \subseteq H$ with $|B| \le s$ and
$0 < t \le 1 / s$, $w_B \le \sum_{D \subseteq B} t^{-1} t^{|D|} (1 - t)^{|B| - |D|} y_D
- \frac{1 - s t}{t} y_\emptyset$. -/
private lemma tailWeight_le_powerset_pitman {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    (hs : 1 ≤ s) {t : ℝ} (ht0 : 0 < t) (hts : t ≤ 1 / (s : ℝ)) {H : Finset α}
    {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ ((s + 1 : ℕ) - 1 : ℝ) / (s + 1 : ℕ)) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting (s + 1) 𝒜) {B : Finset α} (hBH : B ⊆ H) (hBs : #B ≤ s) :
    tailWeight H pTail 𝒜 B ≤
      (∑ D ∈ B.powerset,
          t⁻¹ * t ^ #D * (1 - t) ^ (#B - #D) * (1 - tailWeight H pTail 𝒜 (H \ D))) -
        (1 - (s : ℝ) * t) / t * (1 - tailWeight H pTail 𝒜 (H \ ∅)) := by
  let y : Finset α → ℝ := fun D ↦ 1 - tailWeight H pTail 𝒜 (H \ D)
  have ht_ne : t ≠ 0 := ht0.ne'
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · have h0 := tailWeight_le_sum_one_sub_sdiff hs hp0 hpr h𝒜 (Finset.empty_subset H)
      (D := fun _ : Fin s ↦ ∅) (Finset.empty_subset _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
    refine h0.trans_eq ?_
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
      pow_zero, mul_one]
    field_simp
    ring
  · let W : Finpartition B → ℝ := Finpartition.pitmanWeight t
    have hW_nn : ∀ π, 0 ≤ W π := Finpartition.pitmanWeight_nonneg hs hBs ht0.le hts
    have hW_sum : ∑ π : Finpartition B, W π = 1 := Finpartition.sum_pitmanWeight_eq_one hBne t
    have hPoint : ∀ π : Finpartition B, tailWeight H pTail 𝒜 B * W π ≤
        ((∑ D ∈ π.parts, y D) + ((s : ℝ) - (#π.parts : ℝ)) * y ∅) * W π :=
      fun π ↦ mul_le_mul_of_nonneg_right
        (tailWeight_le_finpartition_sum hs hp0 hpr h𝒜 hBH hBs π) (hW_nn π)
    have hSumLe := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) ↦ hPoint π
    rw [← Finset.mul_sum, hW_sum, mul_one] at hSumLe
    have hMarg : (∑ π : Finpartition B, (∑ D ∈ π.parts, y D) * W π) =
        ∑ D ∈ B.powerset.filter Finset.Nonempty, t⁻¹ * t ^ #D * (1 - t) ^ (#B - #D) * y D := by
      have hExpand : ∀ π : Finpartition B, (∑ D ∈ π.parts, y D) * W π =
          ∑ D ∈ B.powerset.filter Finset.Nonempty, if D ∈ π.parts then y D * W π else 0 := by
        intro π
        have hSub : π.parts ⊆ B.powerset.filter Finset.Nonempty := fun D hD ↦
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (π.le hD), π.nonempty_of_mem_parts hD⟩
        rw [Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hSub]
      simp_rw [hExpand]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      obtain ⟨hDB, hDne⟩ := Finset.mem_filter.mp hD
      have hCardPos : 1 ≤ #D := Finset.card_pos.mpr hDne
      have hPow : t ^ (#D - 1) = t⁻¹ * t ^ #D := by
        conv_rhs => rw [← Nat.sub_add_cancel hCardPos, pow_succ]
        field_simp
      have hIf : ∀ π : Finpartition B,
          (if D ∈ π.parts then y D * W π else 0) = y D * (if D ∈ π.parts then W π else 0) :=
        fun _ ↦ by split_ifs <;> ring
      simp_rw [hIf]
      rw [← Finset.mul_sum, ← Finset.sum_filter,
        Finpartition.sum_pitmanWeight_filter_mem_parts (Finset.mem_powerset.mp hDB) hDne t, hPow]
      ring
    have hCount : (∑ π : Finpartition B, ((s : ℝ) - (#π.parts : ℝ)) * y ∅ * W π) =
        ((s : ℝ) - (1 - (1 - t) ^ #B) / t) * y ∅ := by
      have hRew : (∑ π : Finpartition B, ((s : ℝ) - (#π.parts : ℝ)) * y ∅ * W π) =
          ((s : ℝ) * (∑ π : Finpartition B, W π) -
            ∑ π : Finpartition B, (#π.parts : ℝ) * W π) * y ∅ := by
        rw [sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hRew, hW_sum, mul_one, Finpartition.sum_card_parts_mul_pitmanWeight hBne ht_ne]
    simp_rw [add_mul] at hSumLe
    rw [Finset.sum_add_distrib, hMarg, hCount] at hSumLe
    have hPowersetSplit : (∑ D ∈ B.powerset, t⁻¹ * t ^ #D * (1 - t) ^ (#B - #D) * y D) =
        t⁻¹ * (1 - t) ^ #B * y ∅ +
          ∑ D ∈ B.powerset.filter Finset.Nonempty, t⁻¹ * t ^ #D * (1 - t) ^ (#B - #D) * y D := by
      rw [← Finset.sum_filter_add_sum_filter_not B.powerset Finset.Nonempty, add_comm]
      congr 1
      have hEmptyFilt : B.powerset.filter (fun D ↦ ¬ D.Nonempty) = {∅} := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset B, h⟩⟩
      rw [hEmptyFilt, Finset.sum_singleton, Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
    refine hSumLe.trans_eq ?_
    rw [hPowersetSplit]
    field_simp
    ring

/-- Weighted slice inequality over $U \subseteq H$ with $|U| \le s$. -/
private lemma weighted_slice_ineq {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} (hs : 1 ≤ s)
    {pHigh : ℝ} (hp0_high : 0 < pHigh) (hp_lt : pHigh < 1)
    (hts : (1 - pHigh) / pHigh ≤ 1 / (s : ℝ)) {H : Finset α} {pTail : α → ℝ}
    (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ ((s + 1 : ℕ) - 1 : ℝ) / (s + 1 : ℕ)) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting (s + 1) 𝒜) {U : Finset α} (hUH : U ⊆ H) (hUs : #U ≤ s) :
    let q := 1 - pHigh
    let t := q / pHigh
    t * (∑ B ∈ U.powerset, pHigh ^ #B * q ^ (#U - #B) * tailWeight H pTail 𝒜 B) ≤
      (∑ D ∈ U.powerset, q ^ #D * pHigh ^ (#U - #D) * (1 - tailWeight H pTail 𝒜 (H \ D))) -
        (1 - (s : ℝ) * t) * (1 - tailWeight H pTail 𝒜 (H \ ∅)) := by
  intro q t
  let y : Finset α → ℝ := fun D ↦ 1 - tailWeight H pTail 𝒜 (H \ D)
  have hq_pos : 0 < q := sub_pos.mpr hp_lt
  have ht_pos : 0 < t := div_pos hq_pos hp0_high
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hp_mul_t : pHigh * t = q := mul_div_cancel₀ q hp0_high.ne'
  have hp_comb : pHigh * (1 - t) + q = pHigh := by linear_combination -hp_mul_t
  have hStep : ∀ B ∈ U.powerset,
      t * (pHigh ^ #B * q ^ (#U - #B) * tailWeight H pTail 𝒜 B) ≤
        (∑ D ∈ B.powerset, pHigh ^ #B * q ^ (#U - #B) * t ^ #D * (1 - t) ^ (#B - #D) * y D) -
          pHigh ^ #B * q ^ (#U - #B) * ((1 - (s : ℝ) * t) * y ∅) := by
    intro B hBU
    have hBsubU : B ⊆ U := Finset.mem_powerset.mp hBU
    have hLoc := tailWeight_le_powerset_pitman hs ht_pos hts hp0 hpr h𝒜
      (hBsubU.trans hUH) ((Finset.card_le_card hBsubU).trans hUs)
    have hFactor_nn : 0 ≤ t * pHigh ^ #B * q ^ (#U - #B) := by positivity
    have hMul := mul_le_mul_of_nonneg_left hLoc hFactor_nn
    refine (le_of_eq_of_le (by ring) hMul).trans_eq ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      have hCancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
      linear_combination
        (pHigh ^ #B * q ^ (#U - #B) * t ^ #D * (1 - t) ^ (#B - #D) * y D) * hCancel
    · field_simp
      ring
  have hSumLe := Finset.sum_le_sum hStep
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_powerset_pow_mul_pow U pHigh q, show pHigh + q = 1 by dsimp [q]; ring, one_pow,
    one_mul] at hSumLe
  refine hSumLe.trans_eq ?_
  congr 1
  have hSwap : (∑ B ∈ U.powerset,
        ∑ D ∈ B.powerset, pHigh ^ #B * q ^ (#U - #B) * t ^ #D * (1 - t) ^ (#B - #D) * y D) =
      ∑ D ∈ U.powerset, ∑ E ∈ (U \ D).powerset,
        pHigh ^ #(D ∪ E) * q ^ (#U - #(D ∪ E)) * t ^ #D * (1 - t) ^ (#(D ∪ E) - #D) * y D := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p ↦ (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset α, Finset α))
      (fun p ↦ (⟨p.1 ∪ p.2, p.1⟩ : Σ _ : Finset α, Finset α))
      (fun ⟨B, D⟩ hp ↦ by
        obtain ⟨hBU, hDB⟩ := Finset.mem_sigma.mp hp
        rw [Finset.mem_powerset] at hBU hDB
        exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hDB.trans hBU),
          Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hBU Finset.Subset.rfl)⟩)
      (fun ⟨D, E⟩ hp ↦ by
        obtain ⟨hDU, hEU⟩ := Finset.mem_sigma.mp hp
        rw [Finset.mem_powerset] at hDU hEU
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hDU (hEU.trans Finset.sdiff_subset)),
            Finset.mem_powerset.mpr Finset.subset_union_left⟩)
      (fun ⟨B, D⟩ hp ↦ by
        have hDB : D ⊆ B := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
        exact Sigma.ext (Finset.union_sdiff_of_subset hDB) (heq_of_eq rfl))
      (fun ⟨D, E⟩ hp ↦ by
        have hEU : E ⊆ U \ D := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
        have hDisj : Disjoint D E :=
          Finset.disjoint_of_subset_right hEU disjoint_sdiff_self_right
        exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hDisj)))
      fun ⟨B, D⟩ hp ↦ by
        dsimp only
        rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)]
  rw [hSwap]
  refine Finset.sum_congr rfl fun D hDU ↦ ?_
  have hDsubU : D ⊆ U := Finset.mem_powerset.mp hDU
  have hInner : (∑ E ∈ (U \ D).powerset,
        pHigh ^ #(D ∪ E) * q ^ (#U - #(D ∪ E)) * t ^ #D * (1 - t) ^ (#(D ∪ E) - #D) * y D) =
      (pHigh * t) ^ #D * y D *
        ∑ E ∈ (U \ D).powerset, (pHigh * (1 - t)) ^ #E * q ^ (#(U \ D) - #E) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hEsub : E ⊆ U \ D := Finset.mem_powerset.mp hE
    have hDisj : Disjoint D E := Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
    have hCardDE : #(D ∪ E) = #D + #E := Finset.card_union_of_disjoint hDisj
    have hCardUD : #(U \ D) = #U - #D := Finset.card_sdiff_of_subset hDsubU
    have hCardE_le : #E ≤ #(U \ D) := Finset.card_le_card hEsub
    have hCardD_le : #D ≤ #U := Finset.card_le_card hDsubU
    rw [show #(D ∪ E) - #D = #E by omega, show #U - #(D ∪ E) = #(U \ D) - #E by omega,
      hCardDE, pow_add, mul_pow, mul_pow]
    ring
  rw [hInner, sum_powerset_pow_mul_pow, hp_comb, hp_mul_t, Finset.card_sdiff_of_subset hDsubU]
  ring

/-- **Supercritical slice bound** (quantitative form): if $r \ge 2$, $|H| \le r$,
$(r - 1) / r < p < 1$, every tail coordinate $i \notin H$ satisfies $0 \le p_i \le (r - 1) / r$,
and $\mathcal{A}$ is $r$-wise intersecting, then
$\mu(\mathcal{A}) \le p - p\bigl(1 - (r - 1)\frac{1 - p}{p}\bigr)(1 - w_H)$. -/
theorem vecBiasedMeasure_sliceProbVec_le_sub {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset α} (hH : #H ≤ r) {pHigh : ℝ} (hp_gt : (r - 1 : ℝ) / r < pHigh)
    (hp_lt : pHigh < 1) {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 ≤
      pHigh -
        pHigh * (1 - (r - 1 : ℝ) * ((1 - pHigh) / pHigh)) * (1 - tailWeight H pTail 𝒜 H) := by
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hp_pos : 0 < pHigh := lt_trans (div_pos (by linarith) hr_pos) hp_gt
  rcases H.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · rw [sliceProbVec_empty]
    have hEqEmpty : tailWeight (∅ : Finset α) pTail 𝒜 ∅ = vecBiasedMeasure pTail 𝒜 := by
      simpa using (vecBiasedMeasure_sliceProbVec (∅ : Finset α) pHigh pTail 𝒜).symm
    have hw₀ : vecBiasedMeasure pTail 𝒜 ≤ (r - 1 : ℝ) / r :=
      hEqEmpty ▸ tailWeight_empty_le_div hr hp0 hpr h𝒜
    rw [hEqEmpty]
    have hpt : pHigh * ((1 - pHigh) / pHigh) = 1 - pHigh := mul_div_cancel₀ _ hp_pos.ne'
    have hrw := (le_div_iff₀ hr_pos).mp hw₀
    nlinarith
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hs : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    let U : Finset α := H.erase h₀
    have hUH : U ⊆ H := Finset.erase_subset h₀ H
    have hCardH : #H = #U + 1 := (Finset.card_erase_add_one hh₀).symm
    have hUs : #U ≤ s := by omega
    let q : ℝ := 1 - pHigh
    let t : ℝ := q / pHigh
    have hts : t ≤ 1 / (s : ℝ) := by
      have hmul := (div_lt_iff₀ hr_pos).mp hp_gt
      have hst : (s : ℝ) * q < pHigh := by dsimp [q]; push_cast at hmul; linarith
      rw [le_div_iff₀' hs_pos]
      dsimp [t]
      rw [← mul_div_assoc]
      exact ((div_lt_one hp_pos).mpr hst).le
    have hWeighted := weighted_slice_ineq hs hp_pos hp_lt hts hp0 hpr h𝒜 hUH hUs
    rw [vecBiasedMeasure_sliceProbVec H pHigh pTail 𝒜,
      ← Finset.sum_filter_add_sum_filter_not H.powerset (h₀ ∈ ·)]
    have hPart0 : (∑ S ∈ H.powerset.filter (fun S ↦ h₀ ∉ S),
          pHigh ^ #S * q ^ (#H - #S) * tailWeight H pTail 𝒜 S) =
        q * ∑ B ∈ U.powerset, pHigh ^ #B * q ^ (#U - #B) * tailWeight H pTail 𝒜 B := by
      have hFiltEq : H.powerset.filter (fun S ↦ h₀ ∉ S) = U.powerset := by
        ext S
        simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      rw [hFiltEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hBU ↦ ?_
      have hCardB : #B ≤ #U := Finset.card_le_card (Finset.mem_powerset.mp hBU)
      rw [show #H - #B = (#U - #B) + 1 by omega, pow_succ]
      ring
    have hPart1 : (∑ S ∈ H.powerset.filter (h₀ ∈ ·),
          pHigh ^ #S * q ^ (#H - #S) * tailWeight H pTail 𝒜 S) =
        pHigh * ∑ D ∈ U.powerset, q ^ #D * pHigh ^ (#U - #D) * tailWeight H pTail 𝒜 (H \ D) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij' (fun D ↦ H \ D) (fun S ↦ H \ S)
        (fun D hDU ↦ by
          have hDU' : D ⊆ U := Finset.mem_powerset.mp hDU
          have hh₀D : h₀ ∉ D := fun hMem ↦ Finset.notMem_erase h₀ H (hDU' hMem)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨hh₀, hh₀D⟩⟩)
        (fun S hS ↦ by
          obtain ⟨_, hh₀S⟩ := Finset.mem_filter.mp hS
          refine Finset.mem_powerset.mpr (Finset.subset_erase.mpr ⟨Finset.sdiff_subset, ?_⟩)
          exact fun hMem ↦ (Finset.mem_sdiff.mp hMem).2 hh₀S)
        (fun D hDU ↦ Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hDU).trans hUH))
        (fun S hS ↦
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
        fun D hDU ↦ ?_
      have hDU' : D ⊆ U := Finset.mem_powerset.mp hDU
      have hDH : D ⊆ H := hDU'.trans hUH
      have hCardD : #D ≤ #U := Finset.card_le_card hDU'
      have hCardHD : #(H \ D) = (#U - #D) + 1 := by
        rw [Finset.card_sdiff_of_subset hDH]; omega
      rw [show #H - #(H \ D) = #D by omega, hCardHD, pow_succ]
      ring
    have hNormU : ∑ D ∈ U.powerset, q ^ #D * pHigh ^ (#U - #D) = 1 := by
      rw [sum_powerset_pow_mul_pow, show q + pHigh = 1 by dsimp [q]; ring, one_pow]
    have hSubStar : (pHigh * ∑ D ∈ U.powerset,
          q ^ #D * pHigh ^ (#U - #D) * tailWeight H pTail 𝒜 (H \ D)) - pHigh =
        -pHigh * ∑ D ∈ U.powerset,
          q ^ #D * pHigh ^ (#U - #D) * (1 - tailWeight H pTail 𝒜 (H \ D)) := by
      conv_lhs => rhs; rw [← mul_one pHigh, ← hNormU]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, neg_mul,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [q] at hPart0 hPart1 hSubStar hWeighted ⊢
    have hpt : pHigh * ((1 - pHigh) / pHigh) = 1 - pHigh :=
      mul_div_cancel₀ (1 - pHigh) hp_pos.ne'
    have hMulWeighted := mul_le_mul_of_nonneg_left hWeighted hp_pos.le
    rw [Finset.sdiff_empty] at hMulWeighted
    have hIdent : (1 - pHigh) * (∑ B ∈ U.powerset,
          pHigh ^ #B * (1 - pHigh) ^ (#U - #B) * tailWeight H pTail 𝒜 B) +
        (pHigh * (∑ D ∈ U.powerset,
          (1 - pHigh) ^ #D * pHigh ^ (#U - #D) * tailWeight H pTail 𝒜 (H \ D)) - pHigh) =
        pHigh * (((1 - pHigh) / pHigh) * (∑ B ∈ U.powerset,
            pHigh ^ #B * (1 - pHigh) ^ (#U - #B) * tailWeight H pTail 𝒜 B) -
          ∑ D ∈ U.powerset,
            (1 - pHigh) ^ #D * pHigh ^ (#U - #D) * (1 - tailWeight H pTail 𝒜 (H \ D))) := by
      rw [hSubStar]
      linear_combination -(∑ B ∈ U.powerset,
        pHigh ^ #B * (1 - pHigh) ^ (#U - #B) * tailWeight H pTail 𝒜 B) * hpt
    rw [hPart1, hPart0]
    push_cast at hMulWeighted ⊢
    linarith

private lemma supercritical_gap_pos {r : ℕ} (hr : 2 ≤ r) {pHigh : ℝ}
    (hp_gt : (r - 1 : ℝ) / r < pHigh) :
    0 < pHigh * (1 - (r - 1 : ℝ) * ((1 - pHigh) / pHigh)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have hp_pos : 0 < pHigh :=
    lt_trans (div_pos (by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith) hr_pos) hp_gt
  have hmul := (div_lt_iff₀ hr_pos).mp hp_gt
  have hpt : pHigh * (1 - (r - 1 : ℝ) * ((1 - pHigh) / pHigh)) =
      pHigh - (r - 1 : ℝ) * (1 - pHigh) := by
    calc pHigh * (1 - (r - 1 : ℝ) * ((1 - pHigh) / pHigh))
        = pHigh - (r - 1 : ℝ) * (pHigh * ((1 - pHigh) / pHigh)) := by ring
      _ = pHigh - (r - 1 : ℝ) * (1 - pHigh) := by rw [mul_div_cancel₀ _ hp_pos.ne']
  rw [hpt]
  linarith

private lemma subcritical_tailWeight_le_one {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) (𝒜 : Finset (Finset α)) (B : Finset α) :
    tailWeight H pTail 𝒜 B ≤ 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  exact tailWeight_le_one (fun i hi ↦ ⟨hp0 i hi,
    (hpr i hi).trans ((div_le_one hr_pos).mpr (sub_le_self _ zero_le_one))⟩) 𝒜 B

/-- **Supercritical slice bound** (qualitative form): if $r \ge 2$, $|H| \le r$,
$(r - 1) / r < p < 1$, every tail coordinate $i \notin H$ satisfies $0 \le p_i \le (r - 1) / r$,
and $\mathcal{A}$ is $r$-wise intersecting, then $\mu(\mathcal{A}) \le p$. -/
theorem vecBiasedMeasure_sliceProbVec_le {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset α} (hH : #H ≤ r) {pHigh : ℝ} (hp_gt : (r - 1 : ℝ) / r < pHigh)
    (hp_lt : pHigh < 1) {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 ≤ pHigh := by
  have hSub := vecBiasedMeasure_sliceProbVec_le_sub hr hH hp_gt hp_lt hp0 hpr h𝒜
  have hTerm_nn :
      0 ≤ pHigh * (1 - (r - 1 : ℝ) * ((1 - pHigh) / pHigh)) * (1 - tailWeight H pTail 𝒜 H) :=
    mul_nonneg (supercritical_gap_pos hr hp_gt).le
      (sub_nonneg.mpr (subcritical_tailWeight_le_one hr hp0 hpr 𝒜 H))
  linarith

/-- **Supercritical slice equality rigidity** (weight form): under the supercritical slice
hypotheses, equality $\mu(\mathcal{A}) = p$ forces $w_H = 1$. -/
theorem tailWeight_top_eq_one_of_vecBiasedMeasure_sliceProbVec_eq {α : Type*} [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 2 ≤ r) {H : Finset α} (hH : #H ≤ r) {pHigh : ℝ}
    (hp_gt : (r - 1 : ℝ) / r < pHigh) (hp_lt : pHigh < 1) {pTail : α → ℝ}
    (hp0 : ∀ i ∉ H, 0 ≤ pTail i) (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 = pHigh) :
    tailWeight H pTail 𝒜 H = 1 := by
  have hSub := vecBiasedMeasure_sliceProbVec_le_sub hr hH hp_gt hp_lt hp0 hpr h𝒜
  rw [heq] at hSub
  have hGap := supercritical_gap_pos hr hp_gt
  have hw_le := subcritical_tailWeight_le_one hr hp0 hpr 𝒜 H
  nlinarith

/-- When $r \ge 2$ and every tail coordinate $i \notin H$ satisfies $0 < p_i \le (r - 1) / r$,
the top slice satisfies $w_H = 1$ if and only if $\mathcal{A}_H$ equals the full tail cube. -/
theorem tailWeight_top_eq_one_iff_tailSection_top_eq_univ {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 < pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) (𝒜 : Finset (Finset α)) :
    tailWeight H pTail 𝒜 H = 1 ↔ tailSection H 𝒜 H = Finset.univ :=
  tailWeight_eq_one_iff_tailSection_eq_univ fun i hi ↦
    ⟨hp0 i hi, (hpr i hi).trans_lt
      ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr))).mpr (sub_one_lt _))⟩

/-- **Supercritical slice equality rigidity** (top-section form): if $r \ge 2$, $|H| \le r$,
$(r - 1) / r < p < 1$, every tail coordinate $i \notin H$ satisfies $0 < p_i \le (r - 1) / r$,
and $\mathcal{A}$ is $r$-wise intersecting with $\mu(\mathcal{A}) = p$, then the top tail section
$\mathcal{A}_H$ is the entire tail cube. -/
theorem tailSection_top_eq_univ_of_vecBiasedMeasure_sliceProbVec_eq {α : Type*} [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 2 ≤ r) {H : Finset α} (hH : #H ≤ r) {pHigh : ℝ}
    (hp_gt : (r - 1 : ℝ) / r < pHigh) (hp_lt : pHigh < 1) {pTail : α → ℝ}
    (hp0 : ∀ i ∉ H, 0 < pTail i) (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 = pHigh) :
    tailSection H 𝒜 H = Finset.univ :=
  (tailWeight_top_eq_one_iff_tailSection_top_eq_univ hr hp0 hpr 𝒜).mp
    (tailWeight_top_eq_one_of_vecBiasedMeasure_sliceProbVec_eq hr hH hp_gt hp_lt
      (fun i hi ↦ (hp0 i hi).le) hpr h𝒜 heq)

end SupercriticalSliceBound

end

end Papers.arxiv_2606_31075
