module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sumset size races for
   measurable sets", arXiv:2601.11490 (v1), https://arxiv.org/abs/2601.11490. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Open-Interval Carving and Upper-Triangular Integer Difference Systems

This module formalizes Section 3, Lemma 3 and Lemma 5 of Melvyn B. Nathanson, *Sumset size races
for measurable sets*
(`arXiv:2601.11490v1`), under standard Lean axioms:

1. **Disjoint open-interval carving
   (`Papers.arxiv_2601_11490.exists_union_open_intervals_measureReal_sumsetNsmul`)**:
   Removing `L_H = ∑ r ∈ Finset.Icc 1 H, ℓ r` pairwise disjoint open intervals of lengths
   `r * δ` from `[1 + ε, 2 - 2 * ε]` yields a nonempty measurable set `Y` satisfying
   `volume.real ([0, (h - 1) * δ] + Y) =`
   `(h - 1) * δ + 1 - 3 * ε - δ * ∑ r ∈ Finset.Icc h H, (r - h + 1) * ℓ r`
   for every `1 ≤ h ≤ H`.
2. **Upper-triangular integer difference systems
   (`Papers.arxiv_2601_11490.exists_pos_upperTriangular_diff_solution` and
   `Papers.arxiv_2601_11490.exists_nonneg_upperTriangular_diff_solution`)**:
   Existence of positive (and hence nonnegative) integer arrays `ℓ i r` realizing any prescribed
   upper-triangular linear combinations of `ℓ (i + 1) r - ℓ i r`.
-/

public section

namespace Papers.arxiv_2601_11490

open scoped Function Pointwise

/-! ### Lemma 3: Carving disjoint open intervals in `[1 + ε, 2 - 2 * ε]` -/

private lemma Icc_one_sub_eq_add_prefix (ℓ : ℕ → ℕ) (r : ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ Finset.Icc 1 r, ℓ i) = (∑ i ∈ Finset.Icc 1 (r - 1), ℓ i) + ℓ r := by
  have hrm1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  nth_rw 1 [← hrm1]
  rw [Finset.sum_Icc_succ_top (by omega), hrm1]

private lemma prefix_sum_mono (ℓ : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc 1 a, ℓ i) ≤ ∑ i ∈ Finset.Icc 1 b, ℓ i :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-- Given `2 ≤ H`, nonnegative counts `ℓ` with `0 < ∑ r ∈ Finset.Icc 1 H, ℓ r`, and real
parameters `ε < 1 / 3` and `0 < δ ≤ (1 - 3 * ε) / (2 * H * L_H)`, there exist `L_H` pairwise
disjoint open intervals `(a j, b j) ⊆ [1 + ε, 2 - 2 * ε]` whose complement `Y` in
`[1 + ε, 2 - 2 * ε]` is nonempty, measurable, and satisfies
`volume.real ([0, (h - 1) * δ] + Y) =`
`(h - 1) * δ + 1 - 3 * ε - δ * ∑ r ∈ Finset.Icc h H, (r - h + 1) * ℓ r`
for all `1 ≤ h ≤ H`. Note that Lemma 3 of `arXiv:2601.11490v1` assumes
`0 < ε < 1 / 3`, and `ε < 1 / 3` alone suffices. -/
theorem exists_union_open_intervals_measureReal_sumsetNsmul
    {H : ℕ} (hH : 2 ≤ H) (ℓ : ℕ → ℕ) (hℓ : 0 < ∑ r ∈ Finset.Icc 1 H, ℓ r)
    {ε δ : ℝ} (hε1 : ε < 1 / 3) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ (1 - 3 * ε) / (2 * (H : ℝ) * ((∑ r ∈ Finset.Icc 1 H, ℓ r : ℕ) : ℝ))) :
    let L_H : ℕ := ∑ r ∈ Finset.Icc 1 H, ℓ r
    ∃ a b : Fin L_H → ℝ,
      (∀ j, a j < b j ∧ Set.Ioo (a j) (b j) ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) ∧
      Pairwise (Disjoint on fun j ↦ Set.Ioo (a j) (b j)) ∧
      (let Z : Set ℝ := ⋃ j, Set.Ioo (a j) (b j)
      let Y : Set ℝ := Set.Icc (1 + ε) (2 - 2 * ε) \ Z
      Y.Nonempty ∧ MeasurableSet Y ∧
      ∀ h, 1 ≤ h → h ≤ H →
        MeasureTheory.volume.real (Set.Icc 0 (((h : ℝ) - 1) * δ) + Y) =
          ((h : ℝ) - 1) * δ + 1 - 3 * ε -
            δ * ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * (ℓ r : ℝ)) := by
  intro L_H
  let L : ℕ → ℕ := fun r ↦ ∑ i ∈ Finset.Icc 1 r, ℓ i
  have hL0 : L 0 = 0 := by simp [L]
  have hLH_eq : L H = L_H := rfl
  let S : Fin L_H → Finset ℕ := fun j ↦ (Finset.Icc 1 H).filter (fun r ↦ j.val < L r)
  have hS_ne : ∀ j : Fin L_H, (S j).Nonempty := fun j ↦
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hLH_eq.symm ▸ j.isLt⟩⟩
  let rOf : Fin L_H → ℕ := fun j ↦ (S j).min' (hS_ne j)
  have hrOf_mem : ∀ j, rOf j ∈ Finset.Icc 1 H := fun j ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S j) (hS_ne j))).1
  have hrOf_lt : ∀ j, j.val < L (rOf j) := fun j ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S j) (hS_ne j))).2
  have hrOf_le : ∀ j, L (rOf j - 1) ≤ j.val := fun j ↦ by
    have hr1 : 1 ≤ rOf j := (Finset.mem_Icc.mp (hrOf_mem j)).1
    have hrH : rOf j ≤ H := (Finset.mem_Icc.mp (hrOf_mem j)).2
    rcases eq_or_lt_of_le hr1 with h1 | hgt
    · rw [← h1, Nat.sub_self, hL0]; exact Nat.zero_le _
    · by_contra hlt; push Not at hlt
      have hmem : rOf j - 1 ∈ S j :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩
      have hmin : rOf j ≤ rOf j - 1 := Finset.min'_le (S j) (rOf j - 1) hmem
      omega
  have hrOf_eq_iff : ∀ j r, r ∈ Finset.Icc 1 H →
      (rOf j = r ↔ L (r - 1) ≤ j.val ∧ j.val < L r) := fun j r hr ↦ by
    constructor
    · rintro rfl; exact ⟨hrOf_le j, hrOf_lt j⟩
    · rintro ⟨hlo, hhi⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hle : rOf j ≤ r := Finset.min'_le (S j) r (Finset.mem_filter.mpr ⟨hr, hhi⟩)
      refine le_antisymm hle ?_
      by_contra hlt; push Not at hlt
      have hmono : L (rOf j) ≤ L (r - 1) := prefix_sum_mono ℓ (by omega)
      have hjlt : j.val < L (rOf j) := hrOf_lt j
      omega
  have hfiber_card : ∀ r ∈ Finset.Icc 1 H,
      (Finset.univ.filter (fun j : Fin L_H ↦ rOf j = r)).card = ℓ r := fun r hr ↦ by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hLr_le : L r ≤ L_H := hLH_eq ▸ prefix_sum_mono ℓ (Finset.mem_Icc.mp hr).2
    have hcard_Ico : (Finset.Ico (L (r - 1)) (L r)).card = ℓ r := by
      rw [Nat.card_Ico]
      have hsplit := Icc_one_sub_eq_add_prefix ℓ r hr1
      change L r = L (r - 1) + ℓ r at hsplit; omega
    rw [← hcard_Ico]
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj; rw [Finset.mem_Ico]
      exact (hrOf_eq_iff j r hr).mp (Finset.mem_filter.mp hj).2
    · intro k hk; rw [Finset.mem_Ico] at hk
      have hk_lt : k < L_H := lt_of_lt_of_le hk.2 hLr_le
      exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hrOf_eq_iff ⟨k, hk_lt⟩ r hr).mpr hk⟩, rfl⟩
  let u : ℕ → ℝ := fun j ↦ 1 + ε + 2 * (H : ℝ) * (j : ℝ) * δ
  let a : Fin L_H → ℝ := fun j ↦ u j.val
  let b : Fin L_H → ℝ := fun j ↦ u j.val + (rOf j : ℝ) * δ
  have hden_pos : 0 < 2 * (H : ℝ) * (L_H : ℝ) := by
    have : (0 : ℝ) < L_H := by exact_mod_cast hℓ
    have : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    positivity
  have hbound_mul : 2 * (H : ℝ) * (L_H : ℝ) * δ ≤ 1 - 3 * ε := by
    linarith [(le_div_iff₀ hden_pos).mp hδ1, mul_comm δ (2 * (H : ℝ) * (L_H : ℝ))]
  have hu_top : u L_H ≤ 2 - 2 * ε := by simp only [u]; linarith
  have hu_mono : ∀ k m : ℕ, k ≤ m → u k ≤ u m := fun k m hkm ↦ by
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have h2Hd : 0 ≤ 2 * (H : ℝ) * δ := by positivity
    simp only [u]; nlinarith
  have hb_lt_next : ∀ j : Fin L_H, b j < u (j.val + 1) := fun j ↦ by
    have h1 : (rOf j : ℝ) ≤ H := by exact_mod_cast (Finset.mem_Icc.mp (hrOf_mem j)).2
    have h2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
    have hmul := mul_lt_mul_of_pos_right (by linarith : (rOf j : ℝ) < 2 * (H : ℝ)) hδ0
    simp only [b, u]; push_cast; linarith
  have hab_sub : ∀ j : Fin L_H,
      a j < b j ∧ Set.Ioo (a j) (b j) ⊆ Set.Icc (1 + ε) (2 - 2 * ε) := fun j ↦ by
    have hr1 : (1 : ℝ) ≤ rOf j := by exact_mod_cast (Finset.mem_Icc.mp (hrOf_mem j)).1
    have h_pos : 0 < (rOf j : ℝ) * δ := mul_pos (by linarith) hδ0
    have hlo : 1 + ε ≤ a j := by
      have : 0 ≤ 2 * (H : ℝ) * (j.val : ℝ) * δ := by positivity
      simp only [a, u]; linarith
    have hhi : b j ≤ 2 - 2 * ε :=
      (hb_lt_next j).le.trans ((hu_mono (j.val + 1) L_H j.isLt).trans hu_top)
    exact ⟨by simp only [a, b]; linarith, fun x hx ↦ ⟨hlo.trans hx.1.le, hx.2.le.trans hhi⟩⟩
  have hdisj : Pairwise (Disjoint on fun j ↦ Set.Ioo (a j) (b j)) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        not_lt_of_ge ((hb_lt_next i).le.trans (hu_mono (i.val + 1) j.val hlt)) (hxj.1.trans hxi.2)
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        not_lt_of_ge ((hb_lt_next j).le.trans (hu_mono (j.val + 1) i.val hlt)) (hxi.1.trans hxj.2)
  refine ⟨a, b, hab_sub, hdisj, ?_⟩
  intro Z Y
  have hu_mem_Y : ∀ k ≤ L_H, u k ∈ Y := fun k hk ↦ by
    refine ⟨⟨(hu_mono 0 k (Nat.zero_le k)).trans_eq' (by simp [u]),
        (hu_mono k L_H hk).trans hu_top⟩, fun hkZ ↦ ?_⟩
    simp only [Z, Set.mem_iUnion, Set.mem_Ioo] at hkZ
    obtain ⟨j, haj, hbj⟩ := hkZ
    rcases lt_or_ge j.val k with hjk | hkj
    · linarith [(hb_lt_next j).le.trans (hu_mono (j.val + 1) k hjk)]
    · linarith [hu_mono k j.val hkj]
  have hend_mem_Y : 2 - 2 * ε ∈ Y := by
    refine ⟨⟨by linarith only [hε1], le_rfl⟩, fun hZ ↦ ?_⟩
    simp only [Z, Set.mem_iUnion, Set.mem_Ioo] at hZ
    obtain ⟨j, _, hbj⟩ := hZ
    linarith [(hb_lt_next j).le.trans ((hu_mono (j.val + 1) L_H j.isLt).trans hu_top)]
  refine ⟨⟨2 - 2 * ε, hend_mem_Y⟩,
    measurableSet_Icc.diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo),
    fun h hh1 hhH ↦ ?_⟩
  let s : ℝ := ((h : ℝ) - 1) * δ
  have hs_nn : 0 ≤ s := mul_nonneg (by linarith [(by exact_mod_cast hh1 : (1 : ℝ) ≤ h)]) hδ0.le
  let F : Finset (Fin L_H) := Finset.univ.filter (fun j ↦ h ≤ rOf j)
  let Tail : Set ℝ := ⋃ j ∈ F, Set.Ioo (a j + s) (b j)
  have hset_eq : Set.Icc 0 s + Y = Set.Icc (1 + ε) (2 - 2 * ε + s) \ Tail := by
    ext x; constructor
    · rintro ⟨t, ⟨ht0, hts⟩, y, hyY, rfl⟩
      obtain ⟨hyJ1, hyJ2⟩ := hyY.1; dsimp only
      refine ⟨⟨by linarith, by linarith⟩, fun hxT ↦ ?_⟩
      simp only [Tail, Set.mem_iUnion, Set.mem_Ioo] at hxT
      obtain ⟨j, _, hlo, hhi⟩ := hxT
      exact hyY.2 (Set.mem_iUnion.mpr ⟨j, by linarith, by linarith⟩)
    · rintro ⟨⟨hx_lo, hx_hi⟩, hx_nT⟩
      rcases le_or_gt (2 - 2 * ε) x with h_right | h_left
      · exact ⟨x - (2 - 2 * ε), ⟨by linarith, by linarith⟩, 2 - 2 * ε, hend_mem_Y, by ring⟩
      · by_cases hxZ : x ∈ Z
        · simp only [Z, Set.mem_iUnion, Set.mem_Ioo] at hxZ
          obtain ⟨j, hxj_lo, hxj_hi⟩ := hxZ
          have hle_s : x ≤ a j + s := by
            by_contra hgt_s; push Not at hgt_s
            have hlt_r : (h : ℝ) - 1 < (rOf j : ℝ) := by
              have hmul : ((h : ℝ) - 1) * δ < (rOf j : ℝ) * δ := by
                change a j + s < x at hgt_s
                change x < a j + (rOf j : ℝ) * δ at hxj_hi
                linarith
              exact lt_of_mul_lt_mul_right hmul hδ0.le
            have hr_ge_h : h ≤ rOf j := by
              have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
                rw [Nat.cast_sub hh1, Nat.cast_one]
              have hlt_nat : h - 1 < rOf j := by exact_mod_cast hcast ▸ hlt_r
              omega
            exact hx_nT (Set.mem_iUnion₂.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr_ge_h⟩, hgt_s, hxj_hi⟩)
          exact ⟨x - a j, ⟨by linarith, by linarith⟩, a j, hu_mem_Y j.val j.isLt.le, by ring⟩
        · exact ⟨0, ⟨le_rfl, hs_nn⟩, x, ⟨⟨hx_lo, h_left.le⟩, hxZ⟩, zero_add x⟩
  have hTail_sub : Tail ⊆ Set.Icc (1 + ε) (2 - 2 * ε + s) := by
    intro x hx; simp only [Tail, Set.mem_iUnion, Set.mem_Ioo] at hx
    obtain ⟨j, _, hlo, hhi⟩ := hx
    have hj := (hab_sub j).2 (Set.mem_Ioo.mpr ⟨by linarith, hhi⟩)
    exact ⟨hj.1, by linarith [hj.2]⟩
  have hTail_disj : (F : Set (Fin L_H)).PairwiseDisjoint (fun j ↦ Set.Ioo (a j + s) (b j)) :=
    fun i _ j _ hij ↦ (hdisj hij).mono (Set.Ioo_subset_Ioo_left (by linarith))
      (Set.Ioo_subset_Ioo_left (by linarith))
  have hTail_vol : MeasureTheory.volume.real Tail =
      δ * ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * (ℓ r : ℝ) := by
    rw [MeasureTheory.measureReal_biUnion_finset hTail_disj (fun _ _ ↦ measurableSet_Ioo)
      (fun _ _ ↦ by simp [Real.volume_Ioo])]
    have hterm : ∀ j ∈ F, MeasureTheory.volume.real (Set.Ioo (a j + s) (b j)) =
        ((rOf j - h + 1 : ℕ) : ℝ) * δ := fun j hj ↦ by
      have hjh : h ≤ rOf j := (Finset.mem_filter.mp hj).2
      have hcast : ((rOf j - h + 1 : ℕ) : ℝ) = (rOf j : ℝ) - ((h : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_sub hjh, Nat.cast_one]; ring
      have hle_ab : a j + s ≤ b j := by
        have := mul_le_mul_of_nonneg_right
          (by linarith [(by exact_mod_cast hjh : (h : ℝ) ≤ rOf j)] : (h : ℝ) - 1 ≤ rOf j) hδ0.le
        simp only [a, b]; linarith
      rw [Real.volume_real_Ioo_of_le hle_ab, hcast]; simp only [a, b, s]; ring
    rw [Finset.sum_congr rfl hterm]
    have hmaps : ∀ j ∈ F, rOf j ∈ Finset.Icc h H := fun j hj ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_Icc.mp (hrOf_mem j)).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ ((rOf j - h + 1 : ℕ) : ℝ) * δ)]
    have hfiber_sum : ∀ r ∈ Finset.Icc h H,
        (∑ j ∈ F.filter (fun j ↦ rOf j = r), ((rOf j - h + 1 : ℕ) : ℝ) * δ) =
          δ * (((r - h + 1 : ℕ) : ℝ) * (ℓ r : ℝ)) := fun r hr ↦ by
      have hr1H : r ∈ Finset.Icc 1 H :=
        Finset.mem_Icc.mpr ⟨hh1.trans (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2⟩
      have hcongr_r : ∑ j ∈ F.filter (fun j ↦ rOf j = r), ((rOf j - h + 1 : ℕ) : ℝ) * δ =
          ∑ _j ∈ F.filter (fun j ↦ rOf j = r), ((r - h + 1 : ℕ) : ℝ) * δ :=
        Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      have hfilter_eq : F.filter (fun j ↦ rOf j = r) =
          Finset.univ.filter (fun j : Fin L_H ↦ rOf j = r) := by
        ext j; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ (Finset.mem_Icc.mp hr).1, h2⟩⟩
      rw [hcongr_r, hfilter_eq, Finset.sum_const, hfiber_card r hr1H, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl hfiber_sum, ← Finset.mul_sum]
  rw [hset_eq, MeasureTheory.measureReal_sdiff hTail_sub
    (Finset.measurableSet_biUnion F fun _ _ ↦ measurableSet_Ioo)
    (by simp [Real.volume_Icc] : MeasureTheory.volume (Set.Icc (1 + ε) (2 - 2 * ε + s)) ≠ ⊤),
    Real.volume_real_Icc_of_le (by linarith), hTail_vol]
  change (2 - 2 * ε + s - (1 + ε)) -
      δ * ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * (ℓ r : ℝ) =
    s + 1 - 3 * ε - δ * ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * (ℓ r : ℝ)
  ring

/-! ### Lemma 5: Upper-triangular integer difference systems -/

private lemma sum_Icc_sub_succ (f : ℕ → ℤ) (h : ℕ) :
    ∀ H : ℕ, h ≤ H + 1 →
      ∑ r ∈ Finset.Icc h H, (f r - f (r + 1)) = f h - f (H + 1) := fun H ↦ by
  induction H with
  | zero =>
    intro hh; rcases eq_or_lt_of_le hh with h1 | h0
    · rw [h1, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, sub_self]
    · have : h = 0 := by omega
      subst this; simp
  | succ k ih =>
    intro hh; rcases eq_or_lt_of_le hh with h2 | hk
    · rw [h2, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; ring

private lemma sum_Icc_mul_sub_succ_aux (f : ℕ → ℤ) :
    ∀ k h : ℕ, f (h + k + 1) = 0 →
      ∑ r ∈ Finset.Icc h (h + k), ((r - h + 1 : ℕ) : ℤ) * (f r - f (r + 1)) =
        ∑ r ∈ Finset.Icc h (h + k), f r := fun k ↦ by
  induction k with
  | zero =>
    intro h hfH
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_add,
      Nat.cast_one, one_mul, hfH, sub_zero]
  | succ k ih =>
    intro h hfH
    have hsplit : Finset.Icc h (h + (k + 1)) = insert h (Finset.Icc (h + 1) (h + (k + 1))) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
    have hcongr : ∑ r ∈ Finset.Icc (h + 1) (h + (k + 1)),
          ((r - h + 1 : ℕ) : ℤ) * (f r - f (r + 1)) =
        ∑ r ∈ Finset.Icc (h + 1) (h + (k + 1)),
          (((r - (h + 1) + 1 : ℕ) : ℤ) * (f r - f (r + 1)) + (f r - f (r + 1))) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := (Finset.mem_Icc.mp hr).1
      rw [show ((r - h + 1 : ℕ) : ℤ) = ((r - (h + 1) + 1 : ℕ) : ℤ) + 1 by
        exact_mod_cast (by omega : r - h + 1 = (r - (h + 1) + 1) + 1)]; ring
    have hih : ∑ r ∈ Finset.Icc (h + 1) (h + (k + 1)),
          ((r - (h + 1) + 1 : ℕ) : ℤ) * (f r - f (r + 1)) =
        ∑ r ∈ Finset.Icc (h + 1) (h + (k + 1)), f r := by
      rw [show h + (k + 1) = (h + 1) + k by omega]
      exact ih (h + 1) (by rwa [show (h + 1) + k + 1 = h + (k + 1) + 1 by omega])
    have htele : ∑ r ∈ Finset.Icc (h + 1) (h + (k + 1)), (f r - f (r + 1)) = f (h + 1) := by
      rw [sum_Icc_sub_succ f (h + 1) (h + (k + 1)) (by omega), hfH, sub_zero]
    rw [hcongr, Finset.sum_add_distrib, hih, htele]; ring

private lemma upperTriangular_pos_from_diffs (n H : ℕ) (m x : ℕ → ℕ → ℤ)
    (hx_sum : ∀ i h, 1 ≤ h → h ≤ H →
      ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℤ) * x i r = m i h) :
    ∃ ℓ : ℕ → ℕ → ℕ, (∀ i r, 1 ≤ ℓ i r) ∧ ∀ i, i + 1 < n → ∀ h, 1 ≤ h → h ≤ H →
      ∑ r ∈ Finset.Icc h H,
        ((r - h + 1 : ℕ) : ℤ) * ((ℓ (i + 1) r : ℤ) - (ℓ i r : ℤ)) = m i h := by
  let s : ℕ → ℕ → ℤ := fun i r ↦ ∑ j ∈ Finset.range i, x j r
  let base : ℕ → ℕ := fun r ↦ 1 + (Finset.range (n + 1)).sup (fun i ↦ (-s i r).toNat)
  let ℓ : ℕ → ℕ → ℕ := fun i r ↦ if i ≤ n then ((base r : ℤ) + s i r).toNat else 1
  have hs_ge1 : ∀ k r, k ≤ n → (1 : ℤ) ≤ (base r : ℤ) + s k r := fun k r hk ↦ by
    have hle : ((-s k r).toNat : ℤ) ≤
        ((Finset.range (n + 1)).sup (fun j ↦ (-s j r).toNat) : ℕ) :=
      Int.ofNat_le.mpr (Finset.le_sup (f := fun j ↦ (-s j r).toNat)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    have hself := Int.self_le_toNat (-s k r)
    simp only [base, Nat.cast_add, Nat.cast_one]; linarith
  refine ⟨ℓ, fun i r ↦ ?_, fun i hi h hh1 hhH ↦ ?_⟩
  · by_cases hin : i ≤ n
    · have hpos := hs_ge1 i r hin; simp only [ℓ, hin, ↓reduceIte]; omega
    · simp [ℓ, hin]
  · have hdiff : ∀ r, ((ℓ (i + 1) r : ℤ) - (ℓ i r : ℤ)) = x i r := fun r ↦ by
      have hi_le : i ≤ n := by omega
      have hi1_le : i + 1 ≤ n := by omega
      have hle1 := le_trans zero_le_one (hs_ge1 (i + 1) r hi1_le)
      have hle2 := le_trans zero_le_one (hs_ge1 i r hi_le)
      simp only [ℓ, hi_le, hi1_le, ↓reduceIte]
      rw [Int.toNat_of_nonneg hle1, Int.toNat_of_nonneg hle2]
      simp only [s, Finset.sum_range_succ]; ring
    simp_rw [hdiff]; exact hx_sum i h hh1 hhH

/-- **Positive upper-triangular integer difference system**: for any `n, H : ℕ` and
`m : ℕ → ℕ → ℤ`, there exists `ℓ : ℕ → ℕ → ℕ` with `1 ≤ ℓ i r` everywhere such that
`∑ r ∈ Finset.Icc h H, (r - h + 1) * (ℓ (i + 1) r - ℓ i r) = m i h` for all `i + 1 < n` and
`1 ≤ h ≤ H`. Note that Lemma 5 of `arXiv:2601.11490v1` assumes
`2 ≤ n` and `2 ≤ H`; this strictly stronger statement gives `1 ≤ ℓ i r` for all `n, H : ℕ`. -/
theorem exists_pos_upperTriangular_diff_solution (n H : ℕ) (m : ℕ → ℕ → ℤ) :
    ∃ ℓ : ℕ → ℕ → ℕ,
      (∀ i r, 1 ≤ ℓ i r) ∧
      ∀ i, i + 1 < n → ∀ h, 1 ≤ h → h ≤ H →
        ∑ r ∈ Finset.Icc h H,
          ((r - h + 1 : ℕ) : ℤ) * ((ℓ (i + 1) r : ℤ) - (ℓ i r : ℤ)) = m i h := by
  let mPad : ℕ → ℕ → ℤ := fun i k ↦ if 1 ≤ k ∧ k ≤ H then m i k else 0
  let d : ℕ → ℕ → ℤ := fun i r ↦ mPad i r - mPad i (r + 1)
  refine upperTriangular_pos_from_diffs n H m (fun i r ↦ d i r - d i (r + 1)) fun i h hh1 hhH ↦ ?_
  have h_eq : H = h + (H - h) := (Nat.add_sub_cancel' hhH).symm
  have hx_eq := sum_Icc_mul_sub_succ_aux (d i) (H - h) h (by rw [← h_eq]; simp [d, mPad])
  rw [← h_eq] at hx_eq
  rw [hx_eq, sum_Icc_sub_succ (mPad i) h H (by omega)]
  simp [mPad, hh1, hhH]

/-- **Nonnegative upper-triangular integer difference system**: for any `n, H : ℕ` and
`m : ℕ → ℕ → ℤ`, there exists `ℓ : ℕ → ℕ → ℕ` such that
`∑ r ∈ Finset.Icc h H, (r - h + 1) * (ℓ (i + 1) r - ℓ i r) = m i h` for all `i + 1 < n` and
`1 ≤ h ≤ H`. -/
theorem exists_nonneg_upperTriangular_diff_solution (n H : ℕ) (m : ℕ → ℕ → ℤ) :
    ∃ ℓ : ℕ → ℕ → ℕ,
      ∀ i, i + 1 < n → ∀ h, 1 ≤ h → h ≤ H →
        ∑ r ∈ Finset.Icc h H,
          ((r - h + 1 : ℕ) : ℤ) * ((ℓ (i + 1) r : ℤ) - (ℓ i r : ℤ)) = m i h := by
  obtain ⟨ℓ, _, hsol⟩ := exists_pos_upperTriangular_diff_solution n H m
  exact ⟨ℓ, hsol⟩

end Papers.arxiv_2601_11490
