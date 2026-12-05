module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import PaperLib.Combinatorics.SubsetSequencing.Rectification
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Papers.arxiv_2602_19989.Errata
public import Papers.arxiv_2602_19989.GreedyWalk

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Coupled Two-Walk Leapfrog Ordering over $\mathbb{Z}$

Constructs coupled two-walk leapfrog orderings over positive integer sets with controlled
initial-segment intersections against prescribed target families (`arXiv:2602.19989v1`):

1. **Greedy walk avoidance beyond small remainders (`greedyWalk_avoidance_bound_of_ge4`)**:
   extends the greedy walk avoidance bound to trajectories that use `greedyWalkStep` whenever
   at least `4` elements remain and pick any remaining element on the final `≤ 3` steps.
2. **Coupled two-walk leapfrog ordering over $\mathbb{Z}$ (`coupled_leapfrog_ordered`)**: runs two
   coupled walks over positive integer sets `A` (starting at `a₀`) and `B` (starting at `b₀`)
   with adversary sets of cardinality at most `2`, avoiding all partial-sum collisions while
   preserving the greedy `initialSegmentSums` intersection bounds.

## Main declarations

* `Papers.arxiv_2602_19989.coupled_leapfrog_ordered`,
  `Papers.arxiv_2602_19989.coupled_leapfrog_ordered_of_pair_avoid`: coupled two-walk leapfrog
  orderings over $\mathbb{Z}$ avoiding partial-sum collisions and satisfying the greedy avoidance
  bounds.

## Source correspondence

* Section 2.2 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Sequence Casts, Target Shifting, and Greedy Walk Avoidance -/

private lemma partialSum_fin_zero' {G : Type*} [AddGroup G] {m : ℕ} (a : Fin m → G)
    (h0 : 0 < m) : partialSum a ⟨0, h0⟩ = a ⟨0, h0⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact partialSum_mk_zero a h0

private lemma partialSum_fin_succ' {G : Type*} [AddGroup G] {m : ℕ} (a : Fin m → G)
    (k : ℕ) (hk : k + 1 < m) :
    partialSum a ⟨k + 1, hk⟩ = partialSum a ⟨k, by omega⟩ + a ⟨k + 1, hk⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact partialSum_mk_succ a hk

private lemma partialSum_fin_cast {G : Type*} [AddGroup G] {m n : ℕ} (h : m = n)
    (b : Fin n → G) (i : Fin m) :
    partialSum (b ∘ Fin.cast h) i = partialSum b (Fin.cast h i) := by
  subst h
  rfl

private lemma initialSegmentSums_fin_cast {G : Type*} [AddGroup G] [DecidableEq G] {m n : ℕ}
    (h : m = n) (b : Fin n → G) :
    initialSegmentSums (b ∘ Fin.cast h) = initialSegmentSums b := by
  subst h
  rfl

private lemma partialSum_neg_seq {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G)
    (i : Fin k) : partialSum (fun t ↦ -(a t)) i = -(partialSum a i) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => rw [partialSum_fin_zero' _ hi, partialSum_fin_zero' a hi]
  | succ u ih =>
    rw [partialSum_fin_succ' _ u hi, ih (Nat.lt_of_succ_lt hi),
      partialSum_fin_succ' a u hi, neg_add]

private lemma card_initialSegmentSums_neg_inter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (y : Fin k → G) (Y : Finset G) :
    #(initialSegmentSums (fun s ↦ -(y s)) ∩ Y.image (-·)) = #(initialSegmentSums y ∩ Y) := by
  have himg : initialSegmentSums (fun s ↦ -(y s)) ∩ Y.image (-·) =
      (initialSegmentSums y ∩ Y).image (-·) := by
    ext z
    simp only [Finset.mem_inter, mem_initialSegmentSums_iff, Finset.mem_image, partialSum_neg_seq]
    constructor
    · rintro ⟨h0 | ⟨s, rfl⟩, w, hw, hzw⟩
      · rw [h0] at hzw ⊢
        have hw0 : w = 0 := neg_injective (by simpa using hzw)
        exact ⟨0, ⟨Or.inl rfl, hw0 ▸ hw⟩, neg_zero⟩
      · have hw' : w = partialSum y s := neg_injective (by simpa using hzw)
        exact ⟨partialSum y s, ⟨Or.inr ⟨s, rfl⟩, hw' ▸ hw⟩, rfl⟩
    · rintro ⟨w, ⟨rfl | ⟨s, rfl⟩, hw⟩, rfl⟩
      · exact ⟨Or.inl neg_zero, 0, hw, rfl⟩
      · exact ⟨Or.inr ⟨s, rfl⟩, partialSum y s, hw, rfl⟩
  rw [himg, Finset.card_image_of_injective _ neg_injective]

private def shiftY {m : ℕ} (Y : Fin m → Finset ℤ) (c : ℤ) : Fin m → Finset ℤ :=
  fun j ↦ (Y j).image (· - c)

private lemma prefixWeight_shiftY {m : ℕ} (Y : Fin m → Finset ℤ) (c : ℤ) (r : ℕ) :
    prefixWeight (shiftY Y c) r = prefixWeight Y r :=
  Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)

private lemma greedyJStar_shiftY {m : ℕ} (Y : Fin m → Finset ℤ) (c : ℤ) (q : ℕ) :
    greedyJStar (shiftY Y c) q = greedyJStar Y q := by
  simp only [greedyJStar_def, prefixWeight_shiftY]

private lemma greedyCand_shiftY {m : ℕ} (Y : Fin m → Finset ℤ) (c : ℤ) (rem : Finset ℤ)
    (x : ℤ) (forbid : Finset ℤ) :
    greedyCand (shiftY Y c) rem x forbid = greedyCand Y rem (c + x) forbid := by
  ext s
  simp only [greedyCand_def, greedyJStar_shiftY, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_biUnion, Finset.mem_univ, true_and, shiftY]
  refine and_congr_right fun _ ↦ not_congr (exists_congr fun i ↦ ?_)
  split_ifs
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ (by omega : c + x + s = z) ▸ hz,
      fun hmem ↦ ⟨c + x + s, hmem, by omega⟩⟩
  · simp

private lemma greedyWalkStep_shiftY {m : ℕ} (Y : Fin m → Finset ℤ) (c : ℤ) (rem : Finset ℤ)
    (x : ℤ) (forbid : Finset ℤ) :
    greedyWalkStep (shiftY Y c) rem x forbid = greedyWalkStep Y rem (c + x) forbid := by
  rw [greedyWalkStep_def, greedyWalkStep_def]
  by_cases hq : #rem < 4
  · simp only [hq, ↓reduceDIte]
  · simp only [hq, ↓reduceDIte]
    by_cases hj : greedyJStar Y #rem < m
    · have hj' : greedyJStar (shiftY Y c) #rem < m := by simpa [greedyJStar_shiftY] using hj
      simp only [hj, hj', ↓reduceDIte]
      have hfilt : (greedyCand (shiftY Y c) rem x forbid).filter
          (fun s ↦ x + s ∉ shiftY Y c ⟨greedyJStar (shiftY Y c) #rem, hj'⟩) =
          (greedyCand Y rem (c + x) forbid).filter
            (fun s ↦ (c + x) + s ∉ Y ⟨greedyJStar Y #rem, hj⟩) := by
        ext s
        simp only [Finset.mem_filter, greedyCand_shiftY, greedyJStar_shiftY, shiftY,
          Finset.mem_image, not_exists, not_and]
        exact and_congr_right fun _ ↦
          ⟨fun h hz ↦ h _ hz (by omega), fun h z hz hzx ↦ h ((by omega : (c + x) + s = z) ▸ hz)⟩
      simp_rw [hfilt, greedyCand_shiftY]
    · have hj' : ¬ greedyJStar (shiftY Y c) #rem < m := by simpa [greedyJStar_shiftY] using hj
      simp only [hj, hj', ↓reduceDIte, greedyCand_shiftY]

private lemma greedyJStar_spec_ge4 {m : ℕ} (Y : Fin m → Finset ℤ) {q : ℕ} (hq : 4 ≤ q) :
    4 * prefixWeight Y (greedyJStar Y q) + 4 ≤ q := by
  have hne : ((Finset.range (m + 1)).filter (fun r ↦ 4 * prefixWeight Y r + 4 ≤ q)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
      by simp [prefixWeight_def, hq]⟩⟩
  rw [greedyJStar_def]
  dsimp only
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ ‹_›)).2

private lemma lt_four_mul_prefixWeight_add_four_ge4 {m : ℕ} (Y : Fin m → Finset ℤ) {q r : ℕ}
    (hqr : greedyJStar Y q < r) (hrm : r ≤ m) : q < 4 * prefixWeight Y r + 4 := by
  by_contra! hle
  have hr_mem : r ∈ (Finset.range (m + 1)).filter (fun s ↦ 4 * prefixWeight Y s + 4 ≤ q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrm), hle⟩
  have hle_jStar : r ≤ greedyJStar Y q := by
    rw [greedyJStar_def]
    dsimp only
    split_ifs with hne
    · exact Finset.le_max' _ r hr_mem
    · exact absurd ⟨r, hr_mem⟩ hne
  omega

private lemma card_greedyCand_lower_ge4 {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) :
    #rem ≤ 2 * #(greedyCand Y rem x forbid) := by
  let B : Finset ℤ :=
    Finset.univ.biUnion (fun i : Fin m ↦ if i.1 < greedyJStar Y #rem then Y i else ∅)
  have hB_card : #B ≤ prefixWeight Y (greedyJStar Y #rem) := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    rw [prefixWeight_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  let bad : Finset ℤ := (rem \ forbid).filter (fun s ↦ x + s ∈ B)
  have hbad_card : #bad ≤ prefixWeight Y (greedyJStar Y #rem) := by
    rw [← Finset.card_image_of_injective bad (add_right_injective x)]
    refine (Finset.card_le_card fun y hy ↦ ?_).trans hB_card
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hpart : #bad + #(greedyCand Y rem x forbid) = #(rem \ forbid) :=
    Finset.card_filter_add_card_filter_not (s := rem \ forbid) (p := fun s ↦ x + s ∈ B)
  have hsdiff : #rem ≤ #(rem \ forbid) + #forbid := by
    have hunion := Finset.card_union_le (rem \ forbid) forbid
    rw [Finset.sdiff_union_self_eq_union] at hunion
    exact (Finset.card_le_card Finset.subset_union_left).trans hunion
  have hjStar := greedyJStar_spec_ge4 Y hq
  omega

private lemma greedyWalkStep_ge4_props {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) :
    (∀ i : Fin m, i.1 < greedyJStar Y #rem → x + greedyWalkStep Y rem x forbid ∉ Y i) ∧
      (∀ hj : greedyJStar Y #rem < m,
        x + greedyWalkStep Y rem x forbid ∈ Y ⟨greedyJStar Y #rem, hj⟩ →
        (∀ s ∈ greedyCand Y rem x forbid, x + s ∈ Y ⟨greedyJStar Y #rem, hj⟩) ∧
          (∀ s ∈ greedyCand Y rem x forbid, s ≤ greedyWalkStep Y rem x forbid)) := by
  have hcand_ne : (greedyCand Y rem x forbid).Nonempty :=
    Finset.card_pos.mp (by have := card_greedyCand_lower_ge4 Y rem x forbid hq hf; omega)
  have hnot : ¬ (#rem < 4) := by omega
  have hstep_cand : greedyWalkStep Y rem x forbid ∈ greedyCand Y rem x forbid := by
    rw [greedyWalkStep_def]
    simp only [hnot, ↓reduceDIte]
    split_ifs with hj hgood
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ hgood)).1
    · exact Finset.max'_mem _ hcand_ne
    · exact Finset.max'_mem _ hcand_ne
  refine ⟨fun i hi hmem ↦ ?_, fun hj hmem ↦ ?_⟩
  · apply (Finset.mem_filter.mp hstep_cand).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simpa [hi] using hmem⟩
  · let good := (greedyCand Y rem x forbid).filter (fun s ↦ x + s ∉ Y ⟨greedyJStar Y #rem, hj⟩)
    have hgood_empty : ¬ good.Nonempty := fun hgood ↦ by
      have hstep : greedyWalkStep Y rem x forbid = good.max' hgood := by
        rw [greedyWalkStep_def]
        simp only [hnot, ↓reduceDIte, hj, hgood, good]
      exact (Finset.mem_filter.mp (Finset.max'_mem good hgood)).2 (hstep ▸ hmem)
    have hstep : greedyWalkStep Y rem x forbid = (greedyCand Y rem x forbid).max' hcand_ne := by
      rw [greedyWalkStep_def]
      simp only [hnot, ↓reduceDIte, hj, hgood_empty, hcand_ne, good]
    exact ⟨fun s hs ↦ by by_contra hn; exact hgood_empty ⟨s, Finset.mem_filter.mpr ⟨hs, hn⟩⟩,
      fun s hs ↦ hstep ▸ Finset.le_max' _ s hs⟩

private lemma sum_nat_distinct_le_ge4 (A : Finset ℕ) : #A * (#A - 1) ≤ 2 * ∑ a ∈ A, a := by
  induction hcard : #A generalizing A with
  | zero => simp
  | succ k ih =>
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    let M := A.max' hA
    have hM : M ∈ A := Finset.max'_mem A hA
    have hkM : k ≤ M := by
      have hsub : A ⊆ Finset.range (M + 1) := fun a ha ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A a ha))
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
    have hsum : ∑ a ∈ A, a = (∑ a ∈ A.erase M, a) + M :=
      (Finset.sum_erase_add A (fun a ↦ a) hM).symm
    have hih := ih (A.erase M) (by rw [Finset.card_erase_of_mem hM, hcard]; rfl)
    rw [hsum]
    simp only [Nat.add_sub_cancel]
    rcases k with _ | u
    · simp
    · simp only [Nat.add_sub_cancel] at hih
      nlinarith

private theorem greedyWalk_avoidance_bound_of_ge4 {m : ℕ} (Y : Fin m → Finset ℤ) (S : Finset ℤ)
    (hS : ∀ s ∈ S, 0 < s) (F : ℕ → Finset ℤ) (hF : ∀ t < #S, #(F t) ≤ 2)
    (rem : ℕ → Finset ℤ) (x : ℕ → ℤ) (b : Fin #S → ℤ)
    (hrem0 : rem 0 = S)
    (hrem_succ : ∀ t : Fin #S, rem (t.1 + 1) = (rem t.1).erase (b t))
    (hx0 : x 0 = 0)
    (hx_succ : ∀ t : Fin #S, x (t.1 + 1) = x t.1 + b t)
    (hb_mem : ∀ t : Fin #S, b t ∈ rem t.1)
    (hb_ge4 : ∀ t : Fin #S, 4 ≤ #(rem t.1) →
      b t = greedyWalkStep Y (rem t.1) (x t.1) (F t.1)) :
    S.IsOrdering b ∧
      ∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums b ∩ Y j) : ℝ) ≤
          (#(Y j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y i) : ℝ) := by
  have hrem_inv : ∀ t ≤ #S, rem t ⊆ S ∧ #(rem t) = #S - t := by
    intro t ht
    induction t with
    | zero =>
      rw [hrem0]
      exact ⟨Finset.Subset.rfl, (Nat.sub_zero #S).symm⟩
    | succ k ih =>
      obtain ⟨hsub_k, hcard_k⟩ := ih (Nat.le_of_succ_le ht)
      let tk : Fin #S := ⟨k, ht⟩
      rw [hrem_succ tk]
      refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hsub_k, ?_⟩
      rw [Finset.card_erase_of_mem (hb_mem tk), hcard_k]
      omega
  have hb_mem_S : ∀ t : Fin #S, b t ∈ S := fun t ↦ (hrem_inv t.1 t.2.le).1 (hb_mem t)
  have hnot_mem_rem : ∀ (t : Fin #S) (k : ℕ), t.1 + 1 ≤ k → k ≤ #S → b t ∉ rem k := by
    intro t k htk hk
    induction k with
    | zero => omega
    | succ u ih =>
      rw [hrem_succ ⟨u, Nat.lt_of_succ_le hk⟩]
      rcases eq_or_lt_of_le htk with hEq | hLt
      · rw [show t = ⟨u, Nat.lt_of_succ_le hk⟩ from Fin.ext (Nat.succ_inj.mp hEq)]
        exact Finset.notMem_erase _ _
      · exact fun h ↦ ih (by omega) (Nat.le_of_succ_le hk) (Finset.mem_of_mem_erase h)
  have hb_inj : Function.Injective b := by
    intro t₁ t₂ hEq
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
    · have hm : b t₁ ∈ rem t₂.1 := hEq ▸ hb_mem t₂
      exact absurd hm (hnot_mem_rem t₁ t₂.1 hlt t₂.2.le)
    · exact Fin.ext heq
    · have hm : b t₂ ∈ rem t₁.1 := hEq.symm ▸ hb_mem t₁
      exact absurd hm (hnot_mem_rem t₂ t₁.1 hgt t₁.2.le)
  refine ⟨⟨hb_inj, hb_mem_S⟩, fun j L hL ↦ ?_⟩
  have hx_eq_partialSum : ∀ t : Fin #S, x (t.1 + 1) = partialSum b t := by
    rintro ⟨t, ht⟩
    induction t with
    | zero => rw [hx_succ ⟨0, ht⟩, hx0, zero_add, partialSum_fin_zero' b ht]
    | succ u ih =>
      rw [hx_succ ⟨u + 1, ht⟩, ih (Nat.lt_of_succ_lt ht), partialSum_fin_succ' b u ht]
  have hx_mono : ∀ u v : ℕ, u ≤ v → v ≤ #S → x u ≤ x v := by
    intro u v huv hv
    induction v with
    | zero =>
      obtain rfl : u = 0 := by omega
      exact le_rfl
    | succ w ih =>
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · have hxw : x (w + 1) = x w + b ⟨w, hv⟩ := hx_succ ⟨w, hv⟩
        have hpos : 0 < b ⟨w, hv⟩ := hS _ (hb_mem_S ⟨w, hv⟩)
        have hle : x u ≤ x w := ih (by omega) (Nat.le_of_succ_le hv)
        omega
  let T : Finset (Fin #S) := Finset.univ.filter (fun t : Fin #S ↦ x (t.1 + 1) ∈ Y j)
  have hIS_le : #(initialSegmentSums b ∩ Y j) ≤ 1 + #T := by
    have hsub : initialSegmentSums b ∩ Y j ⊆ insert 0 (T.image (fun t : Fin #S ↦ x (t.1 + 1))) := by
      intro z hz
      rw [Finset.mem_inter, mem_initialSegmentSums_iff] at hz
      rcases hz with ⟨rfl | ⟨t, rfl⟩, hzY⟩
      · exact Finset.mem_insert_self 0 _
      · have hzY' : x (t.1 + 1) ∈ Y j := (hx_eq_partialSum t).symm ▸ hzY
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, hzY'⟩, hx_eq_partialSum t⟩)
    have h1 := Finset.card_image_le (s := T) (f := fun t : Fin #S ↦ x (t.1 + 1))
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  let T₁ := T.filter (fun t : Fin #S ↦ #(rem t.1) < 4)
  let T₃ := T.filter (fun t : Fin #S ↦ 4 ≤ #(rem t.1) ∧ greedyJStar Y #(rem t.1) < j.1)
  let T₄ := T.filter (fun t : Fin #S ↦ 4 ≤ #(rem t.1) ∧ greedyJStar Y #(rem t.1) = j.1)
  have hT_cov : T ⊆ T₁ ∪ (T₃ ∪ T₄) := by
    intro t ht
    have hmemY : x t.1 + b t ∈ Y j := hx_succ t ▸ (Finset.mem_filter.mp ht).2
    by_cases hq : #(rem t.1) < 4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hq⟩)
    · have hq4 : 4 ≤ #(rem t.1) := Nat.le_of_not_lt hq
      have hnot_lt : ¬ (j.1 < greedyJStar Y #(rem t.1)) := fun hjLt ↦
        (greedyWalkStep_ge4_props Y (rem t.1) (x t.1) (F t.1) hq4 (hF t.1 t.2)).1 j hjLt
          (hb_ge4 t hq4 ▸ hmemY)
      refine Finset.mem_union_right _ ?_
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot_lt) with hjLt | hjEq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hq4, hjLt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hq4, hjEq⟩)
  have hT_le : #T ≤ #T₁ + #T₃ + #T₄ := by
    have h1 := Finset.card_le_card hT_cov
    have h2 := Finset.card_union_le T₁ (T₃ ∪ T₄)
    have h3 := Finset.card_union_le T₃ T₄
    omega
  have hT₁_le : #T₁ ≤ 3 := by
    have hle : #T₁ ≤ #(Finset.range 3) := by
      refine Finset.card_le_card_of_injOn (fun t : Fin #S ↦ #S - 1 - t.1)
        (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_)
      · dsimp only
        simp only [T₁, Finset.mem_coe, Finset.mem_filter] at ht
        have ht_lt : t.1 < #S := t.2
        have hcard := (hrem_inv t.1 ht_lt.le).2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · dsimp only at h
        have ht₁_lt : t₁.1 < #S := t₁.2
        have ht₂_lt : t₂.1 < #S := t₂.2
        exact Fin.ext (by omega)
    simpa using hle
  have hT₃_le : #T₃ ≤ 4 * prefixWeight Y j.1 := by
    have hle : #T₃ ≤ #(Finset.range (4 * prefixWeight Y j.1)) := by
      refine Finset.card_le_card_of_injOn (fun t : Fin #S ↦ #S - t.1 - 4) (fun t ht ↦ ?_)
        (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
      · dsimp only
        simp only [T₃, Finset.mem_coe, Finset.mem_filter] at ht
        rcases ht with ⟨_, hq4, hjStar⟩
        have ht_lt : t.1 < #S := t.2
        have hcard := (hrem_inv t.1 ht_lt.le).2
        have hlt := lt_four_mul_prefixWeight_add_four_ge4 Y hjStar j.2.le
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · dsimp only at h
        simp only [T₃, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        have ht₁_lt : t₁.1 < #S := t₁.2
        have ht₂_lt : t₂.1 < #S := t₂.2
        have hc₁ := (hrem_inv t₁.1 ht₁_lt.le).2
        have hc₂ := (hrem_inv t₂.1 ht₂_lt.le).2
        exact Fin.ext (by omega)
    simpa using hle
  have hT₄_sq : #T₄ * #T₄ ≤ 4 * #(Y j) := by
    let C : Fin #S → Finset ℤ := fun t ↦
      (greedyCand Y (rem t.1) (x t.1) (F t.1)).image (fun s ↦ x t.1 + s)
    have hC_prop : ∀ t ∈ T₄, (∀ s ∈ greedyCand Y (rem t.1) (x t.1) (F t.1), x t.1 + s ∈ Y j) ∧
        (∀ s ∈ greedyCand Y (rem t.1) (x t.1) (F t.1), s ≤ b t) := by
      intro t ht
      simp only [T₄, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hmemY, hq4, hjEq⟩
      have hjLt : greedyJStar Y #(rem t.1) < m := hjEq ▸ j.2
      have hj_fin : (⟨greedyJStar Y #(rem t.1), hjLt⟩ : Fin m) = j := Fin.ext hjEq
      have hstep_mem : x t.1 + greedyWalkStep Y (rem t.1) (x t.1) (F t.1) ∈
          Y ⟨greedyJStar Y #(rem t.1), hjLt⟩ := by
        rw [hj_fin, ← hb_ge4 t hq4, ← hx_succ t]
        exact hmemY
      have hmax := (greedyWalkStep_ge4_props Y (rem t.1) (x t.1) (F t.1) hq4
        (hF t.1 t.2)).2 hjLt hstep_mem
      rwa [hj_fin, ← hb_ge4 t hq4] at hmax
    have hC_disj_lt : ∀ t₁ ∈ T₄, ∀ t₂ ∈ T₄, t₁.1 < t₂.1 → Disjoint (C t₁) (C t₂) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨s₂, hs₂, hy₂_eq⟩
      have hs₁_le : s₁ ≤ b t₁ := (hC_prop t₁ ht₁).2 s₁ hs₁
      have hs₂_pos : 0 < s₂ := hS s₂ ((hrem_inv t₂.1 t₂.2.le).1
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset hs₂))
      have hx_le : x (t₁.1 + 1) ≤ x t₂.1 := hx_mono (t₁.1 + 1) t₂.1 hlt t₂.2.le
      rw [hx_succ t₁] at hx_le
      omega
    have hC_disj : (T₄ : Set (Fin #S)).PairwiseDisjoint C := fun t₁ ht₁ t₂ ht₂ hne ↦
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
        (hC_disj_lt t₁ ht₁ t₂ ht₂) (fun h ↦ (hC_disj_lt t₂ ht₂ t₁ ht₁ h).symm)
    have hsum_le : ∑ t ∈ T₄, #(C t) ≤ #(Y j) := by
      rw [← Finset.card_biUnion hC_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun t ht y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
        exact (hC_prop t ht).1 s hs)
    have hsum_rem : ∑ t ∈ T₄, (#S - t.1) ≤ 2 * #(Y j) := by
      refine (Finset.sum_le_sum fun t ht ↦ ?_).trans
        ((Finset.mul_sum T₄ (fun t ↦ #(C t)) 2).symm ▸ Nat.mul_le_mul_left 2 hsum_le)
      simp only [T₄, Finset.mem_filter] at ht
      have ht_lt : t.1 < #S := t.2
      have hcard := (hrem_inv t.1 ht_lt.le).2
      have hcand := card_greedyCand_lower_ge4 Y (rem t.1) (x t.1) (F t.1) ht.2.1 (hF t.1 t.2)
      have himg : #(C t) = #(greedyCand Y (rem t.1) (x t.1) (F t.1)) :=
        Finset.card_image_of_injective _ (add_right_injective (x t.1))
      omega
    let A := T₄.image (fun t : Fin #S ↦ #S - 1 - t.1)
    have hA_inj : Set.InjOn (fun t : Fin #S ↦ #S - 1 - t.1) T₄ := fun t₁ _ t₂ _ h ↦ by
      dsimp only at h
      have ht₁ : t₁.1 < #S := t₁.2
      have ht₂ : t₂.1 < #S := t₂.2
      exact Fin.ext (by omega)
    have hsum_split : ∑ t ∈ T₄, (#S - t.1) = (∑ a ∈ A, a) + #T₄ := by
      rw [Finset.sum_image hA_inj, Finset.card_eq_sum_ones T₄, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by have ht_lt : t.1 < #S := t.2; omega
    have hA_le := sum_nat_distinct_le_ge4 A
    rw [Finset.card_image_of_injOn hA_inj] at hA_le
    have hsq_le : #T₄ * #T₄ ≤ #T₄ * (#T₄ - 1) + 2 * #T₄ := by
      rcases Nat.eq_zero_or_pos #T₄ with h0 | hpos
      · simp [h0]
      · have : #T₄ - 1 + 2 = #T₄ + 1 := by omega
        nlinarith
    omega
  have hT₄_real : (#T₄ : ℝ) ≤ (#(Y j) : ℝ) / (L : ℝ) + (L : ℝ) := by
    have hsqR : (#T₄ : ℝ) * (#T₄ : ℝ) ≤ 4 * (#(Y j) : ℝ) := by exact_mod_cast hT₄_sq
    have hsq_nn : 0 ≤ ((#T₄ : ℝ) - 2 * (L : ℝ)) ^ 2 := sq_nonneg _
    have hmul : (#T₄ : ℝ) * (L : ℝ) ≤ (#(Y j) : ℝ) + (L : ℝ) * (L : ℝ) := by nlinarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    rw [div_add' _ _ _ hL_pos.ne', le_div_iff₀ hL_pos]
    exact hmul
  have htotal_nat : #(initialSegmentSums b ∩ Y j) ≤ 4 + 4 * prefixWeight Y j.1 + #T₄ := by omega
  have htotal_real : (#(initialSegmentSums b ∩ Y j) : ℝ) ≤
      4 + 4 * (prefixWeight Y j.1 : ℝ) + (#T₄ : ℝ) := by exact_mod_cast htotal_nat
  have hpw : prefixWeight Y j.1 = ∑ i ∈ Finset.univ.filter (· < j), #(Y i) := rfl
  rw [hpw, Nat.cast_sum] at htotal_real
  linarith

/-! ### 2. Trajectory Gluing, Collision Invariants, and Coupled Leapfrog Walk -/

private def prependSeq (p : ℤ) {k : ℕ} (b : Fin k → ℤ) : Fin (k + 1) → ℤ :=
  fun t ↦ if ht : t.1 = 0 then p else b ⟨t.1 - 1, by omega⟩

private lemma prependSeq_isOrdering {rem : Finset ℤ} {p : ℤ} (hp : p ∈ rem)
    {b : Fin #(rem.erase p) → ℤ} (hb : (rem.erase p).IsOrdering b)
    (hcard : #(rem.erase p) + 1 = #rem) :
    rem.IsOrdering (prependSeq p b ∘ Fin.cast hcard.symm) := by
  refine ⟨fun t₁ t₂ hEq ↦ ?_, fun t ↦ ?_⟩
  · simp only [Function.comp_apply, prependSeq, Fin.val_cast] at hEq
    by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
    · exact Fin.ext (by omega)
    · simp only [h1, ↓reduceDIte, h2] at hEq
      exact absurd (hEq ▸ hb.2 _) (Finset.notMem_erase p rem)
    · simp only [h1, ↓reduceDIte, h2] at hEq
      exact absurd (hEq.symm ▸ hb.2 _) (Finset.notMem_erase p rem)
    · rcases t₁ with ⟨_ | k₁, hk₁⟩
      · exact absurd rfl h1
      · rcases t₂ with ⟨_ | k₂, hk₂⟩
        · exact absurd rfl h2
        · simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel] at hEq
          have hinj : (⟨k₁, by omega⟩ : Fin #(rem.erase p)) = ⟨k₂, by omega⟩ := hb.1 hEq
          obtain rfl : k₁ = k₂ := Fin.ext_iff.mp hinj
          rfl
  · simp only [Function.comp_apply, prependSeq, Fin.val_cast]
    split_ifs
    · exact hp
    · exact Finset.mem_of_mem_erase (hb.2 _)

private lemma prependSeq_partialSum_zero (p : ℤ) {k : ℕ} (b : Fin k → ℤ) (h0 : 0 < k + 1) :
    partialSum (prependSeq p b) ⟨0, h0⟩ = p := by
  rw [partialSum_eq_sum_filter]
  have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦ j ≤ ⟨0, h0⟩) = {⟨0, h0⟩} := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_def]
    omega
  rw [hfilt, Finset.sum_singleton]
  rfl

private lemma prependSeq_partialSum_succ (p : ℤ) {k : ℕ} (b : Fin k → ℤ) (u : ℕ)
    (hu : u + 1 < k + 1) :
    partialSum (prependSeq p b) ⟨u + 1, hu⟩ = p + partialSum b ⟨u, by omega⟩ := by
  induction u with
  | zero =>
    rw [partialSum_fin_succ' _ 0 hu, prependSeq_partialSum_zero p b (by omega),
      partialSum_fin_zero' b (by omega)]
    rfl
  | succ v ih =>
    rw [partialSum_fin_succ' _ (v + 1) hu, ih (Nat.lt_of_succ_lt hu),
      partialSum_fin_succ' b v (by omega), add_assoc]
    rfl

private lemma partialSum_prependSeq_cast_zero (p : ℤ) {k m : ℕ} (h : k + 1 = m)
    (b : Fin k → ℤ) (h0 : 0 < m) :
    partialSum (prependSeq p b ∘ Fin.cast h.symm) ⟨0, h0⟩ = p := by
  subst h
  exact prependSeq_partialSum_zero p b h0

private lemma partialSum_prependSeq_cast_succ (p : ℤ) {k m : ℕ} (h : k + 1 = m)
    (b : Fin k → ℤ) (u : ℕ) (hu : u + 1 < m) :
    partialSum (prependSeq p b ∘ Fin.cast h.symm) ⟨u + 1, hu⟩ =
      p + partialSum b ⟨u, by omega⟩ := by
  subst h
  exact prependSeq_partialSum_succ p b u hu

private def HasGreedyTraj {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ)
    (b : Fin #rem → ℤ) : Prop :=
  ∃ (F : ℕ → Finset ℤ) (r : ℕ → Finset ℤ) (x : ℕ → ℤ),
    (∀ t < #rem, #(F t) ≤ 2) ∧
      r 0 = rem ∧
      (∀ t : Fin #rem, r (t.1 + 1) = (r t.1).erase (b t)) ∧
      x 0 = 0 ∧
      (∀ t : Fin #rem, x (t.1 + 1) = x t.1 + b t) ∧
      (∀ t : Fin #rem, b t ∈ r t.1) ∧
      (∀ t : Fin #rem, 4 ≤ #(r t.1) → b t = greedyWalkStep Y (r t.1) (x t.1) (F t.1))

private lemma hasGreedyTraj_empty {m : ℕ} (Y : Fin m → Finset ℤ)
    (b : Fin #(∅ : Finset ℤ) → ℤ) : HasGreedyTraj Y ∅ b :=
  ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ 0, fun t ht ↦ by simp at ht, rfl,
    fun t ↦ Fin.elim0 t, rfl, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩

private lemma hasGreedyTraj_prepend {m : ℕ} (Y : Fin m → Finset ℤ) {rem : Finset ℤ} {p : ℤ}
    (hp : p ∈ rem) (F₀ : Finset ℤ) (hF₀ : #F₀ ≤ 2)
    (hge4 : 4 ≤ #rem → p = greedyWalkStep Y rem 0 F₀)
    {b' : Fin #(rem.erase p) → ℤ} (hb' : HasGreedyTraj (shiftY Y p) (rem.erase p) b')
    (hcard : #(rem.erase p) + 1 = #rem) :
    HasGreedyTraj Y rem (prependSeq p b' ∘ Fin.cast hcard.symm) := by
  rcases hb' with ⟨F', r', x', hF', hr'0, hr's, hx'0, hx's, hb'm, hbg'⟩
  refine ⟨fun t ↦ if t = 0 then F₀ else F' (t - 1),
    fun t ↦ if t = 0 then rem else r' (t - 1),
    fun t ↦ if t = 0 then 0 else p + x' (t - 1),
    fun t ht ↦ ?_, rfl, fun t ↦ ?_, rfl, fun t ↦ ?_, fun t ↦ ?_, fun t hq4 ↦ ?_⟩
  · rcases t with _ | u
    · exact hF₀
    · exact hF' u (by omega)
  · rcases t with ⟨_ | k, hk⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hr'0]
      rfl
    · have hk' : k < #(rem.erase p) := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hr's ⟨k, hk'⟩
  · rcases t with ⟨_ | k, hk⟩
    · change p + x' 0 = 0 + p
      rw [hx'0, add_zero, zero_add]
    · have hk' : k < #(rem.erase p) := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [hx's ⟨k, hk'⟩, add_assoc]
      rfl
  · rcases t with ⟨_ | k, hk⟩
    · simp only [↓reduceIte, Function.comp_apply, prependSeq, Fin.val_cast]
      exact hp
    · have hk' : k < #(rem.erase p) := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hb'm ⟨k, hk'⟩
  · rcases t with ⟨_ | k, hk⟩
    · simp only [↓reduceIte] at hq4 ⊢
      exact hge4 hq4
    · have hk' : k < #(rem.erase p) := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hq4 ⊢
      change b' ⟨k, hk'⟩ = greedyWalkStep Y (r' k) (p + x' k) (F' k)
      rw [← greedyWalkStep_shiftY Y p (r' k) (x' k) (F' k)]
      exact hbg' ⟨k, hk'⟩ hq4

private lemma leapfrogColl_stepA_weak {remA remB : Finset ℤ} {p u v : ℤ} (hp : p ∈ remA)
    (huv' : ((remA.erase p).Nonempty ∨ remB.Nonempty) → u + p ≠ v)
    (hremB : ∀ y ∈ remB, 0 < y) (huv_lt : remB.Nonempty → u < v)
    {seqA' : Fin #(remA.erase p) → ℤ} {seqB : Fin #remB → ℤ} (hB_ord : remB.IsOrdering seqB)
    (hcard : #(remA.erase p) + 1 = #remA)
    (hcoll' : (∀ (t : Fin #(remA.erase p)) (s : Fin #remB),
      t.1 + 1 < #(remA.erase p) → (u + p) + partialSum seqA' t ≠ v + partialSum seqB s) ∧
      (∀ t : Fin #(remA.erase p), (remB.Nonempty ∨ t.1 + 1 < #(remA.erase p)) →
        (u + p) + partialSum seqA' t ≠ v) ∧
      (∀ s : Fin #remB,
        ((remA.erase p).Nonempty ∨ s.1 + 1 < #remB) → v + partialSum seqB s ≠ u + p) ∧
      (∀ s : Fin #remB, s.1 + 1 < #remB →
        v + partialSum seqB s ≠ (u + p) + ∑ x ∈ remA.erase p, x)) :
    (∀ (t : Fin #remA) (s : Fin #remB),
      t.1 + 1 < #remA →
        u + partialSum (prependSeq p seqA' ∘ Fin.cast hcard.symm) t ≠ v + partialSum seqB s) ∧
      (∀ t : Fin #remA, (remB.Nonempty ∨ t.1 + 1 < #remA) →
        u + partialSum (prependSeq p seqA' ∘ Fin.cast hcard.symm) t ≠ v) ∧
      (∀ s : Fin #remB, (remA.Nonempty ∨ s.1 + 1 < #remB) → v + partialSum seqB s ≠ u) ∧
      (∀ s : Fin #remB, s.1 + 1 < #remB → v + partialSum seqB s ≠ u + ∑ x ∈ remA, x) := by
  have hsumA : (u + p) + ∑ x ∈ remA.erase p, x = u + ∑ x ∈ remA, x := by
    rw [add_assoc, Finset.add_sum_erase remA (fun x ↦ x) hp]
  rcases hcoll' with ⟨h1, h2, h3, h4⟩
  have hV_gt : ∀ s : Fin #remB, v < v + partialSum seqB s := fun s ↦ by
    have hpos : 0 < partialSum seqB s := by
      rw [partialSum_eq_sum_filter]
      exact Finset.sum_pos (fun k _ ↦ hremB _ (hB_ord.2 k))
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩⟩
    omega
  refine ⟨fun t s ht ↦ ?_, fun t ht ↦ ?_, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
  · rcases t with ⟨_ | k, hk⟩
    · have ht0 : 0 + 1 < #remA := ht
      have hpos : (remA.erase p).Nonempty := Finset.card_pos.mp (by omega)
      rw [partialSum_prependSeq_cast_zero p hcard seqA' hk]
      exact (h3 s (Or.inl hpos)).symm
    · have ht0 : k + 1 + 1 < #remA := ht
      have hk0 : k + 1 < #remA := hk
      have hk' : k < #(remA.erase p) := by omega
      have hk_lt : k + 1 < #(remA.erase p) := by omega
      rw [partialSum_prependSeq_cast_succ p hcard seqA' k hk, ← add_assoc]
      exact h1 ⟨k, hk'⟩ s hk_lt
  · rcases t with ⟨_ | k, hk⟩
    · rw [partialSum_prependSeq_cast_zero p hcard seqA' hk]
      rcases ht with hB | hk0
      · exact huv' (Or.inr hB)
      · exact huv' (Or.inl (Finset.card_pos.mp (by omega)))
    · have hk0 : k + 1 < #remA := hk
      have hk' : k < #(remA.erase p) := by omega
      rw [partialSum_prependSeq_cast_succ p hcard seqA' k hk, ← add_assoc]
      rcases ht with hB | ht0
      · exact h2 ⟨k, hk'⟩ (Or.inl hB)
      · simp only at ht0
        exact h2 ⟨k, hk'⟩ (Or.inr (by simp; omega))
  · have hlt := huv_lt ⟨seqB s, hB_ord.2 s⟩
    have hVs := hV_gt s
    omega
  · rw [← hsumA]
    exact h4 s hs

private lemma leapfrogColl_stepB_weak {remA remB : Finset ℤ} {y u v : ℤ} (_hy : y ∈ remB)
    (huv' : (remA.Nonempty ∨ 1 < #remB) → v + y ≠ u)
    (hva' : (remB.erase y).Nonempty → v + y ≠ u + ∑ x ∈ remA, x)
    (hremA : ∀ x ∈ remA, 0 < x) (hvu_lt : remA.Nonempty → v < u)
    {seqA : Fin #remA → ℤ} {seqB' : Fin #(remB.erase y) → ℤ} (hA_ord : remA.IsOrdering seqA)
    (hcard : #(remB.erase y) + 1 = #remB)
    (hcoll' : (∀ (t : Fin #remA) (s : Fin #(remB.erase y)),
      t.1 + 1 < #remA → u + partialSum seqA t ≠ (v + y) + partialSum seqB' s) ∧
      (∀ t : Fin #remA, ((remB.erase y).Nonempty ∨ t.1 + 1 < #remA) →
        u + partialSum seqA t ≠ v + y) ∧
      (∀ s : Fin #(remB.erase y),
        (remA.Nonempty ∨ s.1 + 1 < #(remB.erase y)) → (v + y) + partialSum seqB' s ≠ u) ∧
      (∀ s : Fin #(remB.erase y), s.1 + 1 < #(remB.erase y) →
        (v + y) + partialSum seqB' s ≠ u + ∑ x ∈ remA, x)) :
    (∀ (t : Fin #remA) (s : Fin #remB),
      t.1 + 1 < #remA →
        u + partialSum seqA t ≠ v + partialSum (prependSeq y seqB' ∘ Fin.cast hcard.symm) s) ∧
      (∀ t : Fin #remA, (remB.Nonempty ∨ t.1 + 1 < #remA) →
        u + partialSum seqA t ≠ v) ∧
      (∀ s : Fin #remB,
        (remA.Nonempty ∨ s.1 + 1 < #remB) →
          v + partialSum (prependSeq y seqB' ∘ Fin.cast hcard.symm) s ≠ u) ∧
      (∀ s : Fin #remB, s.1 + 1 < #remB →
        v + partialSum (prependSeq y seqB' ∘ Fin.cast hcard.symm) s ≠ u + ∑ x ∈ remA, x) := by
  rcases hcoll' with ⟨h1, h2, h3, h4⟩
  have hU_gt : ∀ t : Fin #remA, u < u + partialSum seqA t := fun t ↦ by
    have hpos : 0 < partialSum seqA t := by
      rw [partialSum_eq_sum_filter]
      exact Finset.sum_pos (fun k _ ↦ hremA _ (hA_ord.2 k))
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩⟩
    omega
  refine ⟨fun t s ht ↦ ?_, fun t _ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases s with ⟨_ | k, hk⟩
    · rw [partialSum_prependSeq_cast_zero y hcard seqB' hk]
      exact h2 t (Or.inr ht)
    · have hk0 : k + 1 < #remB := hk
      have hk' : k < #(remB.erase y) := by omega
      rw [partialSum_prependSeq_cast_succ y hcard seqB' k hk, ← add_assoc]
      exact h1 t ⟨k, hk'⟩ ht
  · have hlt := hvu_lt ⟨seqA t, hA_ord.2 t⟩
    have hUt := hU_gt t
    omega
  · rcases s with ⟨_ | k, hk⟩
    · rw [partialSum_prependSeq_cast_zero y hcard seqB' hk]
      exact huv' hs
    · have hk0 : k + 1 < #remB := hk
      have hk' : k < #(remB.erase y) := by omega
      rw [partialSum_prependSeq_cast_succ y hcard seqB' k hk, ← add_assoc]
      rcases hs with hA | hs0
      · exact h3 ⟨k, hk'⟩ (Or.inl hA)
      · simp only at hs0
        exact h3 ⟨k, hk'⟩ (Or.inr (by simp; omega))
  · rcases s with ⟨_ | k, hk⟩
    · have hs0 : 0 + 1 < #remB := hs
      have hpos : (remB.erase y).Nonempty := Finset.card_pos.mp (by omega)
      rw [partialSum_prependSeq_cast_zero y hcard seqB' hk]
      exact hva' hpos
    · have hs0 : k + 1 + 1 < #remB := hs
      have hk0 : k + 1 < #remB := hk
      have hk' : k < #(remB.erase y) := by omega
      have hk_lt : k + 1 < #(remB.erase y) := by omega
      rw [partialSum_prependSeq_cast_succ y hcard seqB' k hk, ← add_assoc]
      exact h4 ⟨k, hk'⟩ hk_lt

private lemma finset_card_two_eq {S : Finset ℤ} (hcard : #S = 2) :
    ∃ a b : ℤ, a < b ∧ S = {a, b} := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne1
  have ha : a ∈ S := Finset.min'_mem S hne1
  have hne2 : (S.erase a).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hcard]; omega)
  let b := (S.erase a).min' hne2
  have hb_er : b ∈ S.erase a := Finset.min'_mem _ hne2
  have hb : b ∈ S := Finset.mem_of_mem_erase hb_er
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.ne_of_mem_erase hb_er).symm
  refine ⟨a, b, hab, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [Finset.card_pair hab.ne, hcard]

private lemma finset_card_three_eq {S : Finset ℤ} (hcard : #S = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ S = {a, b, c} := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne1
  have ha : a ∈ S := Finset.min'_mem S hne1
  obtain ⟨b, c, hbc, her⟩ := finset_card_two_eq (by rw [Finset.card_erase_of_mem ha, hcard])
  have hb_er : b ∈ S.erase a := her ▸ Finset.mem_insert_self b {c}
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_of_mem_erase hb_er))
    (Finset.ne_of_mem_erase hb_er).symm
  refine ⟨a, b, c, hab, hbc, ?_⟩
  rw [← Finset.insert_erase ha, her]

private lemma pair_eq_pair_of_lt {x₁ x₂ q₁ q₂ : ℤ} (h : ({x₁, x₂} : Finset ℤ) = {q₁, q₂})
    (hx : x₁ < x₂) (hq : q₁ < q₂) : x₁ = q₁ ∧ x₂ = q₂ := by
  have hx1 : x₁ ∈ ({q₁, q₂} : Finset ℤ) := h ▸ Finset.mem_insert_self x₁ {x₂}
  have hx2 : x₂ ∈ ({q₁, q₂} : Finset ℤ) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  omega

private lemma endgame_B_of_erase {remA remB : Finset ℤ} {y₀ x₁ x₂ u v a_end : ℤ}
    (hy₀ : y₀ ∈ remB) (hx : x₁ < x₂) (her : remB.erase y₀ = {x₁, x₂})
    (h1 : y₀ ≠ u - v) (h2 : y₀ ≠ a_end - v)
    (h3 : x₂ = a_end - (v + y₀) →
      (u < v + y₀ → remA ≠ {v + y₀ - u, v + y₀ + x₁ - u}) ∧
      (v + y₀ < u → u ≠ v + y₀ + x₁)) :
    ∃ y ∈ remB, y ≠ u - v ∧ y ≠ a_end - v ∧
      (∀ q₁ q₂, remB.erase y = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - (v + y) →
        u < v + y → remA ≠ {v + y - u, v + y + q₁ - u}) ∧
      (∀ q₁ q₂, remB.erase y = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - (v + y) →
        v + y < u → u ≠ v + y + q₁) := by
  refine ⟨y₀, hy₀, h1, h2, fun q₁ q₂ her' hq hq2 hlt ↦ ?_, fun q₁ q₂ her' hq hq2 hlt ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := pair_eq_pair_of_lt (her.symm.trans her') hx hq
    exact (h3 hq2).1 hlt
  · obtain ⟨rfl, rfl⟩ := pair_eq_pair_of_lt (her.symm.trans her') hx hq
    exact (h3 hq2).2 hlt

private lemma leapfrog_endgame_three_B {remA remB : Finset ℤ} {u v a_end : ℤ}
    (hcardB : #remB = 3) (hremB : ∀ y ∈ remB, 0 < y) :
    ∃ y₀ ∈ remB, y₀ ≠ u - v ∧ y₀ ≠ a_end - v ∧
      (∀ q₁ q₂, remB.erase y₀ = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - (v + y₀) →
        u < v + y₀ → remA ≠ {v + y₀ - u, v + y₀ + q₁ - u}) ∧
      (∀ q₁ q₂, remB.erase y₀ = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - (v + y₀) →
        v + y₀ < u → u ≠ v + y₀ + q₁) := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_eq hcardB
  have ha_pos : 0 < a := hremB a (Finset.mem_insert_self a {b, c})
  have hb_pos : 0 < b := hremB b (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
  have hc_pos : 0 < c := hremB c (by simp)
  have ha_mem : a ∈ ({a, b, c} : Finset ℤ) := Finset.mem_insert_self a {b, c}
  have hb_mem : b ∈ ({a, b, c} : Finset ℤ) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
  have hc_mem : c ∈ ({a, b, c} : Finset ℤ) := by simp
  have her_a : ({a, b, c} : Finset ℤ).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have her_b : ({a, b, c} : Finset ℤ).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have her_c : ({a, b, c} : Finset ℤ).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases hac : a_end - v = a + c
  · by_cases hbu : b = u - v
    · exact endgame_B_of_erase hc_mem hab her_c (by omega) (by omega)
        (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
    · exact endgame_B_of_erase hb_mem (hab.trans hbc) her_b hbu (by omega)
        (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
  · by_cases hau : a = u - v
    · by_cases hbc_eq : a_end - v = b + c
      · by_cases htrap : remA = {v + b - u, v + b + a - u}
        · exact endgame_B_of_erase hc_mem hab her_c (by omega) (by omega)
            (fun hq2 ↦ ⟨fun _ hEq ↦ by
              have hmem : v + b - u ∈ ({v + c - u, v + c + a - u} : Finset ℤ) :=
                (htrap ▸ hEq) ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h <;> omega, fun _ ↦ by omega⟩)
        · exact endgame_B_of_erase hb_mem (hab.trans hbc) her_b (by omega) (by omega)
            (fun hq2 ↦ ⟨fun _ ↦ htrap, fun _ ↦ by omega⟩)
      · by_cases hba_end : b = a_end - v
        · exact endgame_B_of_erase hc_mem hab her_c (by omega) (by omega)
            (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
        · exact endgame_B_of_erase hb_mem (hab.trans hbc) her_b (by omega) hba_end
            (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
    · by_cases ha_end : a = a_end - v
      · by_cases hbu : b = u - v
        · exact endgame_B_of_erase hc_mem hab her_c (by omega) (by omega)
            (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
        · exact endgame_B_of_erase hb_mem (hab.trans hbc) her_b hbu (by omega)
            (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
      · exact endgame_B_of_erase ha_mem hbc her_a hau ha_end
          (fun hq2 ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)

private lemma endgame_A_of_erase {remA : Finset ℤ} {p₀ x₁ x₂ u v q₁ : ℤ}
    (hp₀ : p₀ ∈ remA) (hx : x₁ < x₂) (her : remA.erase p₀ = {x₁, x₂}) (hq1_pos : 0 < q₁)
    (h1 : p₀ ≠ v - u) (h2 : p₀ ≠ v + q₁ - u)
    (h3 : u + p₀ < v → x₁ ≠ v - (u + p₀) ∨ x₂ ≠ v + q₁ - (u + p₀)) :
    ∃ p ∈ remA, p ≠ v - u ∧ p ≠ v + q₁ - u ∧
      (u + p < v → remA.erase p ≠ {v - (u + p), v + q₁ - (u + p)}) := by
  refine ⟨p₀, hp₀, h1, h2, fun hlt hEq ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := pair_eq_pair_of_lt (her.symm.trans hEq) hx (by omega)
  rcases h3 hlt with h | h <;> contradiction

private lemma leapfrog_endgame_three_A {remA : Finset ℤ} {u v q₁ q₂ a_end : ℤ}
    (hcardA : #remA = 3) (hremA : ∀ x ∈ remA, 0 < x) (hq1_pos : 0 < q₁)
    (hq2 : q₂ = a_end - v) (ha_end : a_end = u + ∑ x ∈ remA, x) :
    ∃ p₀ ∈ remA, p₀ ≠ v - u ∧ p₀ ≠ v + q₁ - u ∧
      (u + p₀ < v → remA.erase p₀ ≠ {v - (u + p₀), v + q₁ - (u + p₀)}) := by
  obtain ⟨p₁, p₂, p₃, hp12, hp23, rfl⟩ := finset_card_three_eq hcardA
  have hp1_pos : 0 < p₁ := hremA p₁ (Finset.mem_insert_self p₁ {p₂, p₃})
  have hp2_pos : 0 < p₂ := hremA p₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃}))
  have hp3_pos : 0 < p₃ := hremA p₃ (by simp)
  have hsum : ∑ x ∈ ({p₁, p₂, p₃} : Finset ℤ), x = p₁ + p₂ + p₃ := by
    rw [Finset.sum_insert (by simp [hp12.ne, (hp12.trans hp23).ne]),
      Finset.sum_insert (by simp [hp23.ne]), Finset.sum_singleton, add_assoc]
  rw [hsum] at ha_end
  rw [ha_end] at hq2
  have her1 : ({p₁, p₂, p₃} : Finset ℤ).erase p₁ = {p₂, p₃} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have her2 : ({p₁, p₂, p₃} : Finset ℤ).erase p₂ = {p₁, p₃} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have her3 : ({p₁, p₂, p₃} : Finset ℤ).erase p₃ = {p₁, p₂} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  by_cases hq2_p3 : q₂ = p₃
  · by_cases hp3_vu : p₃ = v - u
    · by_cases hq1_p1 : q₁ = p₁
      · exact endgame_A_of_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃}))
          (hp12.trans hp23) her2 hq1_pos (by omega) (by omega) (fun _ ↦ Or.inr (by omega))
      · exact endgame_A_of_erase (Finset.mem_insert_self p₁ {p₂, p₃})
          hp23 her1 hq1_pos (by omega) (by omega) (fun _ ↦ Or.inr (by omega))
    · by_cases hp3_vq : p₃ = v + q₁ - u
      · exact endgame_A_of_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃}))
          (hp12.trans hp23) her2 hq1_pos (by omega) (by omega) (fun _ ↦ Or.inr (by omega))
      · exact endgame_A_of_erase (by simp) hp12 her3 hq1_pos hp3_vu hp3_vq
          (fun _ ↦ Or.inl (by omega))
  · by_cases hp1_vu : p₁ = v - u
    · by_cases hp2_vq : p₂ = v + q₁ - u
      · exact endgame_A_of_erase (by simp) hp12 her3 hq1_pos (by omega) (by omega)
          (fun hlt ↦ by omega)
      · exact endgame_A_of_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃}))
          (hp12.trans hp23) her2 hq1_pos (by omega) hp2_vq (fun hlt ↦ by omega)
    · by_cases hp1_vq : p₁ = v + q₁ - u
      · exact endgame_A_of_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃}))
          (hp12.trans hp23) her2 hq1_pos (by omega) (by omega) (fun hlt ↦ by omega)
      · exact endgame_A_of_erase (Finset.mem_insert_self p₁ {p₂, p₃}) hp23 her1 hq1_pos hp1_vu
          hp1_vq (fun _ ↦ Or.inl (by omega))

private lemma sdiff_min'_mem_and_notMem {S F : Finset ℤ} (h : (S \ F).Nonempty) :
    (S \ F).min' h ∈ S ∧ (S \ F).min' h ∉ F :=
  Finset.mem_sdiff.mp (Finset.min'_mem (S \ F) h)

private lemma sdiff_nonempty_of_card_lt {S F : Finset ℤ} (h : #F < #S) : (S \ F).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  omega

private lemma stepA_of_q2 {m : ℕ} (Y_A : Fin m → Finset ℤ) {remA remB : Finset ℤ}
    {u v q₁ q₂ : ℤ} (hB_eq : remB = {q₁, q₂}) (hq : q₁ < q₂) (huv_lt : u < v)
    (F₀ : Finset ℤ) (hF₀ : #F₀ ≤ 2) (p : ℤ) (hp : p ∈ remA)
    (hge4 : 4 ≤ #remA → p = greedyWalkStep Y_A remA 0 F₀)
    (hp_vu : u + p ≠ v) (hp_vq : u + p ≠ v + q₁)
    (hp_trap : u + p < v → remA.erase p ≠ {v - (u + p), v + q₁ - (u + p)}) :
    ∃ (F₀' : Finset ℤ) (p' : ℤ), #F₀' ≤ 2 ∧ p' ∈ remA ∧
      (4 ≤ #remA → p' = greedyWalkStep Y_A remA 0 F₀') ∧
      ((remA.erase p').Nonempty ∨ remB.Nonempty → u + p' ≠ v) ∧
      (remB.Nonempty → u < v) ∧
      (∀ r₁ r₂, remB = {r₁, r₂} → r₁ < r₂ → r₂ = (u + ∑ x ∈ remA, x) - v →
        u + p' < v → remA.erase p' ≠ {v - (u + p'), v + r₁ - (u + p')}) ∧
      (∀ r₁ r₂, remB = {r₁, r₂} → r₁ < r₂ → r₂ = (u + ∑ x ∈ remA, x) - v →
        v < u + p' → (remA.erase p').Nonempty → u + p' ≠ v + r₁) := by
  refine ⟨F₀, p, hF₀, hp, hge4, fun _ ↦ hp_vu, fun _ ↦ huv_lt,
    fun r₁ r₂ hB_eq' hr _ hlt ↦ ?_, fun r₁ r₂ hB_eq' hr _ _ _ ↦ ?_⟩
  · obtain ⟨rfl, _⟩ := pair_eq_pair_of_lt (hB_eq.symm.trans hB_eq') hq hr
    exact hp_trap hlt
  · obtain ⟨rfl, _⟩ := pair_eq_pair_of_lt (hB_eq.symm.trans hB_eq') hq hr
    exact hp_vq

private lemma exists_stepA {m : ℕ} (Y_A : Fin m → Finset ℤ) {remA remB : Finset ℤ} {u v : ℤ}
    (hA_ne : remA.Nonempty) (hremA : ∀ x ∈ remA, 0 < x) (hremB : ∀ y ∈ remB, 0 < y)
    (hle : u + ∑ x ∈ remA, x ≤ v + ∑ y ∈ remB, y)
    (hva : remB.Nonempty → v ≠ u + ∑ x ∈ remA, x)
    (htrap : ∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - v →
      u < v → remA ≠ {v - u, v + q₁ - u})
    (hB_cond : ¬ remB.Nonempty ∨ u < v) :
    ∃ (F₀ : Finset ℤ) (p : ℤ), #F₀ ≤ 2 ∧ p ∈ remA ∧
      (4 ≤ #remA → p = greedyWalkStep Y_A remA 0 F₀) ∧
      ((remA.erase p).Nonempty ∨ remB.Nonempty → u + p ≠ v) ∧
      (remB.Nonempty → u < v) ∧
      (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - v →
        u + p < v → remA.erase p ≠ {v - (u + p), v + q₁ - (u + p)}) ∧
      (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - v →
        v < u + p → (remA.erase p).Nonempty → u + p ≠ v + q₁) := by
  let a_end := u + ∑ x ∈ remA, x
  by_cases hB_ne : remB.Nonempty
  · have huv_lt : u < v := hB_cond.resolve_left (fun h ↦ h hB_ne)
    have hstepA_basic :
        (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - v → False) →
        ∃ (F₀ : Finset ℤ) (p : ℤ), #F₀ ≤ 2 ∧ p ∈ remA ∧
          (4 ≤ #remA → p = greedyWalkStep Y_A remA 0 F₀) ∧
          ((remA.erase p).Nonempty ∨ remB.Nonempty → u + p ≠ v) ∧
          (remB.Nonempty → u < v) ∧
          (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - v →
            u + p < v → remA.erase p ≠ {v - (u + p), v + q₁ - (u + p)}) ∧
          (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = a_end - v →
            v < u + p → (remA.erase p).Nonempty → u + p ≠ v + q₁) := by
      intro hno_q2
      by_cases hA1 : #remA = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hA1
        have hp : p ∈ remA := hp_eq ▸ Finset.mem_singleton_self p
        have ha_eq : a_end = u + p := by simp [a_end, hp_eq]
        exact ⟨∅, p, by simp, hp, fun h ↦ by omega, fun _ ↦ ha_eq ▸ (hva hB_ne).symm,
          fun _ ↦ huv_lt, fun q₁ q₂ hB_eq hq hq2 _ ↦ absurd hq2 (hno_q2 q₁ q₂ hB_eq hq),
          fun q₁ q₂ hB_eq hq hq2 _ _ ↦ absurd hq2 (hno_q2 q₁ q₂ hB_eq hq)⟩
      · by_cases hA4 : 4 ≤ #remA
        · let p := greedyWalkStep Y_A remA 0 {v - u}
          have hp_not : p ∉ ({v - u} : Finset ℤ) :=
            greedyWalkStep_notMem_forbid Y_A remA 0 {v - u} hA4 (by simp)
          exact ⟨{v - u}, p, by simp, greedyWalkStep_mem Y_A hA_ne 0 {v - u}, fun _ ↦ rfl,
            fun _ ↦ by simp at hp_not; omega, fun _ ↦ huv_lt,
            fun q₁ q₂ hB_eq hq hq2 _ ↦ absurd hq2 (hno_q2 q₁ q₂ hB_eq hq),
            fun q₁ q₂ hB_eq hq hq2 _ _ ↦ absurd hq2 (hno_q2 q₁ q₂ hB_eq hq)⟩
        · have hcard1 : #({v - u} : Finset ℤ) = 1 := Finset.card_singleton _
          have hne_diff : (remA \ {v - u}).Nonempty :=
            sdiff_nonempty_of_card_lt (by have := Finset.card_pos.mpr hA_ne; omega)
          obtain ⟨hp, hp_not⟩ := sdiff_min'_mem_and_notMem hne_diff
          exact ⟨∅, _, by simp, hp, fun h ↦ by omega, fun _ ↦ by simp at hp_not; omega,
            fun _ ↦ huv_lt, fun q₁ q₂ hB_eq hq hq2 _ ↦ absurd hq2 (hno_q2 q₁ q₂ hB_eq hq),
            fun q₁ q₂ hB_eq hq hq2 _ _ ↦ absurd hq2 (hno_q2 q₁ q₂ hB_eq hq)⟩
    by_cases hB2 : #remB = 2
    · obtain ⟨q₁, q₂, hq12, hB_eq⟩ := finset_card_two_eq hB2
      have hq1_pos : 0 < q₁ := hremB q₁ (hB_eq ▸ Finset.mem_insert_self q₁ {q₂})
      by_cases hq2_eq : q₂ = a_end - v
      · by_cases hA1 : #remA = 1
        · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hA1
          have hp : p ∈ remA := hp_eq ▸ Finset.mem_singleton_self p
          have ha_eq : a_end = u + p := by simp [a_end, hp_eq]
          have her0 : remA.erase p = ∅ := by simp [hp_eq]
          exact ⟨∅, p, by simp, hp, fun h ↦ by omega, fun _ ↦ ha_eq ▸ (hva hB_ne).symm,
            fun _ ↦ huv_lt,
            fun q₁' _ _ _ _ _ hEq ↦ by
              have hc := congrArg Finset.card hEq
              rw [her0, Finset.card_empty] at hc
              have hpos : 0 < #({v - (u + p), v + q₁' - (u + p)} : Finset ℤ) :=
                Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
              omega,
            fun _ _ _ _ _ _ hne ↦ by simp [her0] at hne⟩
        · by_cases hA2 : #remA = 2
          · have hne_trap := htrap q₁ q₂ hB_eq hq12 (by dsimp only [a_end] at hq2_eq; exact hq2_eq)
              huv_lt
            have hne_diff : (remA \ {v - u, v + q₁ - u}).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
              have hcard_le : #({v - u, v + q₁ - u} : Finset ℤ) ≤ 2 := Finset.card_le_two
              exact hne_trap (Finset.eq_of_subset_of_card_le hsub (by omega))
            let p := (remA \ {v - u, v + q₁ - u}).min' hne_diff
            obtain ⟨hp, hp_not⟩ := sdiff_min'_mem_and_notMem hne_diff
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
            have hcard_er : #(remA.erase p) = 1 := by rw [Finset.card_erase_of_mem hp, hA2]
            exact stepA_of_q2 Y_A hB_eq hq12 huv_lt ∅ (by simp) p hp (fun h ↦ by omega)
              (by omega) (by omega) fun _ hEq ↦ by
                have hne_pair : v - (u + p) ≠ v + q₁ - (u + p) := by omega
                have h2 : #({v - (u + p), v + q₁ - (u + p)} : Finset ℤ) = 2 :=
                  Finset.card_pair hne_pair
                have hc := congrArg Finset.card hEq
                rw [hcard_er] at hc
                omega
          · by_cases hA3 : #remA = 3
            · obtain ⟨p, hp, hp_vu, hp_vq, hp_trap⟩ :=
                leapfrog_endgame_three_A hA3 hremA hq1_pos hq2_eq rfl
              exact stepA_of_q2 Y_A hB_eq hq12 huv_lt ∅ (by simp) p hp (fun h ↦ by omega)
                (by omega) (by omega) hp_trap
            · have hA4 : 4 ≤ #remA := by have := Finset.card_pos.mpr hA_ne; omega
              let F₀ : Finset ℤ := {v - u, v + q₁ - u}
              have hF₀ : #F₀ ≤ 2 := Finset.card_le_two
              let p := greedyWalkStep Y_A remA 0 F₀
              have hp : p ∈ remA := greedyWalkStep_mem Y_A hA_ne 0 F₀
              have hp_not : p ∉ F₀ := greedyWalkStep_notMem_forbid Y_A remA 0 F₀ hA4 hF₀
              simp only [F₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
              have hcard_er : #(remA.erase p) = #remA - 1 := Finset.card_erase_of_mem hp
              exact stepA_of_q2 Y_A hB_eq hq12 huv_lt F₀ hF₀ p hp (fun _ ↦ rfl)
                (by omega) (by omega) fun _ hEq ↦ by
                  have h2 : #({v - (u + p), v + q₁ - (u + p)} : Finset ℤ) ≤ 2 := Finset.card_le_two
                  have hc := congrArg Finset.card hEq
                  rw [hcard_er] at hc
                  omega
      · refine hstepA_basic (fun q₁' q₂' hB_eq' hq' hq2' ↦ ?_)
        obtain ⟨_, rfl⟩ := pair_eq_pair_of_lt (hB_eq.symm.trans hB_eq') hq12 hq'
        exact hq2_eq hq2'
    · refine hstepA_basic (fun q₁ q₂ hB_eq hq _ ↦ ?_)
      have h2 : #remB = 2 := by rw [hB_eq, Finset.card_pair hq.ne]
      exact hB2 h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
    subst hB_ne
    let p := greedyWalkStep Y_A remA 0 ∅
    have hp : p ∈ remA := greedyWalkStep_mem Y_A hA_ne 0 ∅
    have hp_pos : 0 < p := hremA p hp
    refine ⟨∅, p, by simp, hp, fun _ ↦ rfl, fun hne ↦ ?_,
      fun h ↦ absurd h Finset.not_nonempty_empty,
      fun q₁ q₂ h ↦ by
        have hc := congrArg Finset.card h
        rw [Finset.card_empty] at hc
        have hpos : 0 < #({q₁, q₂} : Finset ℤ) :=
          Finset.card_pos.mpr ⟨q₁, Finset.mem_insert_self _ _⟩
        omega,
      fun q₁ q₂ h ↦ by
        have hc := congrArg Finset.card h
        rw [Finset.card_empty] at hc
        have hpos : 0 < #({q₁, q₂} : Finset ℤ) :=
          Finset.card_pos.mpr ⟨q₁, Finset.mem_insert_self _ _⟩
        omega⟩
    obtain ⟨z, hz⟩ := hne.resolve_right Finset.not_nonempty_empty
    have hz_pos : 0 < z := hremA z (Finset.mem_of_mem_erase hz)
    have hsum_le : p + z ≤ ∑ x ∈ remA, x := by
      have h1 := Finset.add_sum_erase remA (fun x ↦ x) hp
      have h2 := Finset.single_le_sum (fun x hx ↦ (hremA x (Finset.mem_of_mem_erase hx)).le) hz
      omega
    rw [Finset.sum_empty, add_zero] at hle
    omega

private lemma stepB_of_avoid {m : ℕ} (Y_B : Fin m → Finset ℤ) {remA remB : Finset ℤ} {u v : ℤ}
    (F₀ : Finset ℤ) (hF₀ : #F₀ ≤ 2) (y : ℤ) (hy : y ∈ remB)
    (hge4 : 4 ≤ #remB → y = greedyWalkStep Y_B remB 0 F₀)
    (hy_uv : (remA.Nonempty ∨ 1 < #remB) → v + y ≠ u)
    (hy_end : (remB.erase y).Nonempty → v + y ≠ u + ∑ x ∈ remA, x)
    (hno2 : #(remB.erase y) ≠ 2 ∨ ¬ remA.Nonempty) :
    ∃ (F₀' : Finset ℤ) (y' : ℤ), #F₀' ≤ 2 ∧ y' ∈ remB ∧
      (4 ≤ #remB → y' = greedyWalkStep Y_B remB 0 F₀') ∧
      ((remA.Nonempty ∨ 1 < #remB) → v + y' ≠ u) ∧
      ((remB.erase y').Nonempty → v + y' ≠ u + ∑ x ∈ remA, x) ∧
      (∀ q₁ q₂, remB.erase y' = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - (v + y') →
        u < v + y' → remA ≠ {v + y' - u, v + y' + q₁ - u}) ∧
      (∀ q₁ q₂, remB.erase y' = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - (v + y') →
        v + y' < u → remA.Nonempty → u ≠ v + y' + q₁) := by
  refine ⟨F₀, y, hF₀, hy, hge4, hy_uv, hy_end, fun q₁ q₂ her hq _ _ hEq ↦ ?_,
    fun q₁ q₂ her hq _ _ hne ↦ ?_⟩
  · rcases hno2 with hne2 | hA0
    · exact hne2 (by rw [her, Finset.card_pair hq.ne])
    · rw [Finset.not_nonempty_iff_eq_empty] at hA0
      subst hA0
      have hc := congrArg Finset.card hEq
      rw [Finset.card_empty] at hc
      have hpos : 0 < #({v + y - u, v + y + q₁ - u} : Finset ℤ) :=
        Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
      omega
  · rcases hno2 with hne2 | hA0
    · exact False.elim (hne2 (by rw [her, Finset.card_pair hq.ne]))
    · exact False.elim (hA0 hne)

private lemma exists_stepB {m : ℕ} (Y_B : Fin m → Finset ℤ) {remA remB : Finset ℤ} {u v : ℤ}
    (hB_ne : remB.Nonempty) (hremA : ∀ x ∈ remA, 0 < x) (hremB : ∀ y ∈ remB, 0 < y)
    (hle : u + ∑ x ∈ remA, x ≤ v + ∑ y ∈ remB, y)
    (hvu_lt : remA.Nonempty → v < u)
    (hhit : ∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - v →
      v < u → remA.Nonempty → u ≠ v + q₁) :
    ∃ (F₀ : Finset ℤ) (y : ℤ), #F₀ ≤ 2 ∧ y ∈ remB ∧
      (4 ≤ #remB → y = greedyWalkStep Y_B remB 0 F₀) ∧
      ((remA.Nonempty ∨ 1 < #remB) → v + y ≠ u) ∧
      ((remB.erase y).Nonempty → v + y ≠ u + ∑ x ∈ remA, x) ∧
      (∀ q₁ q₂, remB.erase y = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - (v + y) →
        u < v + y → remA ≠ {v + y - u, v + y + q₁ - u}) ∧
      (∀ q₁ q₂, remB.erase y = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - (v + y) →
        v + y < u → remA.Nonempty → u ≠ v + y + q₁) := by
  let a_end := u + ∑ x ∈ remA, x
  by_cases hB4 : 4 ≤ #remB
  · let F₀ : Finset ℤ := if remA.Nonempty then {u - v, a_end - v} else {a_end - v}
    have hF₀ : #F₀ ≤ 2 := by dsimp only [F₀]; split_ifs <;> [exact Finset.card_le_two; simp]
    let y := greedyWalkStep Y_B remB 0 F₀
    have hy : y ∈ remB := greedyWalkStep_mem Y_B hB_ne 0 F₀
    have hy_not : y ∉ F₀ := greedyWalkStep_notMem_forbid Y_B remB 0 F₀ hB4 hF₀
    have hcard_er : #(remB.erase y) = #remB - 1 := Finset.card_erase_of_mem hy
    have hy_uv : v + y ≠ u := by
      by_cases hA_ne : remA.Nonempty
      · simp only [F₀, hA_ne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA_ne
        subst hA_ne
        simp only [F₀, a_end, Finset.not_nonempty_empty, ↓reduceIte, Finset.sum_empty, add_zero,
          Finset.mem_singleton] at hy_not
        omega
    have hy_end : v + y ≠ a_end := by
      by_cases hA_ne : remA.Nonempty <;> simp [F₀, hA_ne] at hy_not <;> omega
    exact stepB_of_avoid Y_B F₀ hF₀ y hy (fun _ ↦ rfl) (fun _ ↦ hy_uv) (fun _ ↦ hy_end)
      (Or.inl (by omega))
  · by_cases hB3 : #remB = 3
    · by_cases hA_ne : remA.Nonempty
      · obtain ⟨y, hy, hy_uv, hy_end, htrap', hhit'⟩ :=
          leapfrog_endgame_three_B (remA := remA) (u := u) (v := v)
            (a_end := u + ∑ x ∈ remA, x) hB3 hremB
        exact ⟨∅, y, by simp, hy, fun h ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
          htrap', fun q₁ q₂ h1 h2 h3 h4 _ ↦ hhit' q₁ q₂ h1 h2 h3 h4⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hA_ne
        subst hA_ne
        have hcard1 : #({a_end - v} : Finset ℤ) = 1 := Finset.card_singleton _
        have hne_diff : (remB \ {a_end - v}).Nonempty := sdiff_nonempty_of_card_lt (by omega)
        let y := (remB \ {a_end - v}).min' hne_diff
        obtain ⟨hy, hy_not⟩ := sdiff_min'_mem_and_notMem hne_diff
        simp only [Finset.mem_singleton] at hy_not
        have hy_end : v + y ≠ a_end := by omega
        have hy_uv : v + y ≠ u := by dsimp only [a_end] at hy_end; simp at hy_end; omega
        exact stepB_of_avoid Y_B ∅ (by simp) y hy (fun h ↦ by omega) (fun _ ↦ hy_uv)
          (fun _ ↦ hy_end) (Or.inr Finset.not_nonempty_empty)
    · by_cases hB2 : #remB = 2
      · obtain ⟨q₁, q₂, hq12, hB_eq⟩ := finset_card_two_eq hB2
        by_cases hA_ne : remA.Nonempty
        · have hvu : v < u := hvu_lt hA_ne
          have hua : u < a_end := by
            obtain ⟨x, hx⟩ := hA_ne
            have hx_pos := hremA x hx
            have hle_sum : x ≤ ∑ z ∈ remA, z :=
              Finset.single_le_sum (fun z hz ↦ (hremA z hz).le) hx
            omega
          have hne_diff : (remB \ {u - v, a_end - v}).Nonempty := by
            by_cases hq2_eq : q₂ = a_end - v
            · have hne_hit := hhit q₁ q₂ hB_eq hq12 hq2_eq hvu hA_ne
              refine ⟨q₁, Finset.mem_sdiff.mpr ⟨hB_eq ▸ Finset.mem_insert_self q₁ {q₂}, ?_⟩⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              omega
            · by_cases hq2_uv : q₂ = u - v
              · refine ⟨q₁, Finset.mem_sdiff.mpr ⟨hB_eq ▸ Finset.mem_insert_self q₁ {q₂}, ?_⟩⟩
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                omega
              · refine ⟨q₂, Finset.mem_sdiff.mpr
                  ⟨hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂), ?_⟩⟩
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hq2_uv, hq2_eq⟩
          let y := (remB \ {u - v, a_end - v}).min' hne_diff
          obtain ⟨hy, hy_not⟩ := sdiff_min'_mem_and_notMem hne_diff
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
          have hy_uv : v + y ≠ u := by omega
          have hy_end : v + y ≠ a_end := by omega
          have hcard_er : #(remB.erase y) = 1 := by rw [Finset.card_erase_of_mem hy, hB2]
          exact stepB_of_avoid Y_B ∅ (by simp) y hy (fun h ↦ by omega) (fun _ ↦ hy_uv)
            (fun _ ↦ hy_end) (Or.inl (by omega))
        · rw [Finset.not_nonempty_iff_eq_empty] at hA_ne
          subst hA_ne
          have hcard1 : #({a_end - v} : Finset ℤ) = 1 := Finset.card_singleton _
          have hne_diff : (remB \ {a_end - v}).Nonempty := sdiff_nonempty_of_card_lt (by omega)
          let y := (remB \ {a_end - v}).min' hne_diff
          obtain ⟨hy, hy_not⟩ := sdiff_min'_mem_and_notMem hne_diff
          simp only [Finset.mem_singleton] at hy_not
          have hy_end : v + y ≠ a_end := by omega
          have hy_uv : v + y ≠ u := by dsimp only [a_end] at hy_end; simp at hy_end; omega
          exact stepB_of_avoid Y_B ∅ (by simp) y hy (fun h ↦ by omega) (fun _ ↦ hy_uv)
            (fun _ ↦ hy_end) (Or.inr Finset.not_nonempty_empty)
      · have hB1 : #remB = 1 := by have := Finset.card_pos.mpr hB_ne; omega
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hB1
        have hy : y ∈ remB := hy_eq ▸ Finset.mem_singleton_self y
        have hcard_er : #(remB.erase y) = 0 := by simp [hy_eq]
        have hy_uv : (remA.Nonempty ∨ 1 < #remB) → v + y ≠ u := fun hne ↦ by
          obtain ⟨x, hx⟩ := hne.resolve_right (by omega)
          have hx_pos := hremA x hx
          have hle_sum : x ≤ ∑ z ∈ remA, z :=
            Finset.single_le_sum (fun z hz ↦ (hremA z hz).le) hx
          have hb_eq : v + ∑ z ∈ remB, z = v + y := by simp [hy_eq]
          omega
        exact stepB_of_avoid Y_B ∅ (by simp) y hy (fun h ↦ by omega) hy_uv
          (fun hne ↦ absurd (Finset.card_pos.mpr hne) (by omega)) (Or.inl (by omega))

private theorem leapfrog_aux {m : ℕ} (k : ℕ) :
    ∀ (remA remB : Finset ℤ) (u v : ℤ) (Y_A Y_B : Fin m → Finset ℤ),
      #remA + #remB = k →
      (∀ x ∈ remA, 0 < x) →
      (∀ y ∈ remB, 0 < y) →
      u + ∑ x ∈ remA, x ≤ v + ∑ y ∈ remB, y →
      ((remA.Nonempty ∨ remB.Nonempty) → u ≠ v) →
      (remB.Nonempty → v ≠ u + ∑ x ∈ remA, x) →
      (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - v →
        u < v → remA ≠ {v - u, v + q₁ - u}) →
      (∀ q₁ q₂, remB = {q₁, q₂} → q₁ < q₂ → q₂ = (u + ∑ x ∈ remA, x) - v →
        v < u → remA.Nonempty → u ≠ v + q₁) →
      ∃ (seqA : Fin #remA → ℤ) (seqB : Fin #remB → ℤ),
        remA.IsOrdering seqA ∧
        remB.IsOrdering seqB ∧
        HasGreedyTraj Y_A remA seqA ∧
        HasGreedyTraj Y_B remB seqB ∧
        (∀ (t : Fin #remA) (s : Fin #remB),
          t.1 + 1 < #remA → u + partialSum seqA t ≠ v + partialSum seqB s) ∧
        (∀ t : Fin #remA, (remB.Nonempty ∨ t.1 + 1 < #remA) → u + partialSum seqA t ≠ v) ∧
        (∀ s : Fin #remB, (remA.Nonempty ∨ s.1 + 1 < #remB) → v + partialSum seqB s ≠ u) ∧
        (∀ s : Fin #remB, s.1 + 1 < #remB → v + partialSum seqB s ≠ u + ∑ x ∈ remA, x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro remA remB u v Y_A Y_B hk hremA hremB hle huv hva htrap hhit
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hA0 : #remA = 0 := by omega
      have hB0 : #remB = 0 := by omega
      rw [Finset.card_eq_zero] at hA0 hB0
      subst hA0 hB0
      exact ⟨Fin.elim0, Fin.elim0, ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩,
        ⟨fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩,
        hasGreedyTraj_empty Y_A _, hasGreedyTraj_empty Y_B _,
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    · have hAB_ne : remA.Nonempty ∨ remB.Nonempty := by
        by_contra hboth
        rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hboth
        rcases hboth with ⟨hA0, hB0⟩
        rw [hA0, hB0, Finset.card_empty, add_zero] at hk
        exact absurd hk.symm hk_pos.ne'
      have huv_ne : u ≠ v := huv hAB_ne
      by_cases hA_turn : remA.Nonempty ∧ (¬ remB.Nonempty ∨ u < v)
      · obtain ⟨F₀, p, hF₀, hp, hge4, hp_ne, huv_lt, htrap', hhit'⟩ :=
          exists_stepA Y_A hA_turn.1 hremA hremB hle hva htrap hA_turn.2
        have hcard : #(remA.erase p) + 1 = #remA := by
          rw [Finset.card_erase_of_mem hp]
          exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨p, hp⟩)
        have hlt_k : #(remA.erase p) + #remB < k := by
          have := Finset.card_erase_lt_of_mem hp
          omega
        have hsumA : (u + p) + ∑ x ∈ remA.erase p, x = u + ∑ x ∈ remA, x := by
          rw [add_assoc, Finset.add_sum_erase remA (fun x ↦ x) hp]
        obtain ⟨seqA', seqB, hA', hB, htA', htB, h1, h2, h3, h4⟩ :=
          ih (#(remA.erase p) + #remB) hlt_k (remA.erase p) remB (u + p) v
            (shiftY Y_A p) Y_B rfl (fun x hx ↦ hremA x (Finset.mem_of_mem_erase hx)) hremB
            (hsumA.symm ▸ hle) hp_ne (hsumA.symm ▸ hva)
            (fun q₁ q₂ hB_eq hq hq2 hlt ↦ htrap' q₁ q₂ hB_eq hq (hsumA ▸ hq2) hlt)
            (fun q₁ q₂ hB_eq hq hq2 hlt hne ↦ hhit' q₁ q₂ hB_eq hq (hsumA ▸ hq2) hlt hne)
        exact ⟨prependSeq p seqA' ∘ Fin.cast hcard.symm, seqB,
          prependSeq_isOrdering hp hA' hcard, hB,
          hasGreedyTraj_prepend Y_A hp F₀ hF₀ hge4 htA' hcard, htB,
          leapfrogColl_stepA_weak hp hp_ne hremB huv_lt hB hcard ⟨h1, h2, h3, h4⟩⟩
      · have hB_ne : remB.Nonempty := by
          by_contra hB0
          exact hA_turn ⟨hAB_ne.resolve_right hB0, Or.inl hB0⟩
        have hvu_lt : remA.Nonempty → v < u := fun hA_ne ↦ by
          have hnot : ¬ (¬ remB.Nonempty ∨ u < v) := fun h ↦ hA_turn ⟨hA_ne, h⟩
          omega
        obtain ⟨F₀, y, hF₀, hy, hge4, hy_ne, hy_end, htrap', hhit'⟩ :=
          exists_stepB Y_B hB_ne hremA hremB hle hvu_lt hhit
        have hcard : #(remB.erase y) + 1 = #remB := by
          rw [Finset.card_erase_of_mem hy]
          exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨y, hy⟩)
        have hlt_k : #remA + #(remB.erase y) < k := by
          have := Finset.card_erase_lt_of_mem hy
          omega
        have hsumB : (v + y) + ∑ z ∈ remB.erase y, z = v + ∑ z ∈ remB, z := by
          rw [add_assoc, Finset.add_sum_erase remB (fun z ↦ z) hy]
        have huv_next : (remA.Nonempty ∨ (remB.erase y).Nonempty) → u ≠ v + y := fun hne ↦
          (hy_ne (hne.imp_right fun hpos ↦ by
            have := Finset.card_pos.mpr hpos
            omega)).symm
        obtain ⟨seqA, seqB', hA, hB', htA, htB', h1, h2, h3, h4⟩ :=
          ih (#remA + #(remB.erase y)) hlt_k remA (remB.erase y) u (v + y)
            Y_A (shiftY Y_B y) rfl hremA (fun z hz ↦ hremB z (Finset.mem_of_mem_erase hz))
            (hsumB.symm ▸ hle) huv_next hy_end htrap' hhit'
        exact ⟨seqA, prependSeq y seqB' ∘ Fin.cast hcard.symm,
          hA, prependSeq_isOrdering hy hB' hcard,
          htA, hasGreedyTraj_prepend Y_B hy F₀ hF₀ hge4 htB' hcard,
          leapfrogColl_stepB_weak hy hy_ne hy_end hremA hvu_lt hA hcard ⟨h1, h2, h3, h4⟩⟩

/-- Coupled two-walk leapfrog ordering over `ℤ` under sharp initial `2`-element trap avoidance
hypotheses, avoiding partial-sum collisions and satisfying greedy initial-segment avoidance bounds.
-/
theorem coupled_leapfrog_ordered_of_pair_avoid {m : ℕ} (A B : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y) (a₀ b₀ : ℤ)
    (hab₀ : a₀ ≠ b₀)
    (htrap : ∀ q₁ q₂, B = {q₁, q₂} → q₁ < q₂ → q₂ = (a₀ + ∑ x ∈ A, x) - b₀ →
      a₀ < b₀ → A ≠ {b₀ - a₀, b₀ + q₁ - a₀})
    (hhit : ∀ q₁ q₂, B = {q₁, q₂} → q₁ < q₂ → q₂ = (a₀ + ∑ x ∈ A, x) - b₀ →
      b₀ < a₀ → A.Nonempty → a₀ ≠ b₀ + q₁)
    (hb₀_end : B.Nonempty → b₀ ≠ a₀ + ∑ x ∈ A, x)
    (hle : a₀ + ∑ x ∈ A, x ≤ b₀ + ∑ y ∈ B, y)
    (Y_A Y_B : Fin m → Finset ℤ) :
    ∃ (seqA : Fin #A → ℤ) (seqB : Fin #B → ℤ),
      A.IsOrdering seqA ∧
      B.IsOrdering seqB ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums seqA ∩ Y_A j) : ℝ) ≤
          (#(Y_A j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_A i) : ℝ)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums seqB ∩ Y_B j) : ℝ) ≤
          (#(Y_B j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_B i) : ℝ)) ∧
      (∀ (t : Fin #A) (s : Fin #B),
        t.1 + 1 < #A → a₀ + partialSum seqA t ≠ b₀ + partialSum seqB s) ∧
      (∀ t : Fin #A, (B.Nonempty ∨ t.1 + 1 < #A) → a₀ + partialSum seqA t ≠ b₀) ∧
      (∀ s : Fin #B, (A.Nonempty ∨ s.1 + 1 < #B) → b₀ + partialSum seqB s ≠ a₀) ∧
      (∀ s : Fin #B, s.1 + 1 < #B → b₀ + partialSum seqB s ≠ a₀ + ∑ x ∈ A, x) := by
  obtain ⟨seqA, seqB, hA_ord, hB_ord, ⟨FA, rA, xA, hFA, hrA0, hrAs, hxA0, hxAs, hmA, hgA⟩,
      ⟨FB, rB, xB, hFB, hrB0, hrBs, hxB0, hxBs, hmB, hgB⟩, h1, h2, h3, h4⟩ :=
    leapfrog_aux (#A + #B) A B a₀ b₀ Y_A Y_B rfl hA hB hle (fun _ ↦ hab₀) hb₀_end htrap hhit
  obtain ⟨_, hboundA⟩ :=
    greedyWalk_avoidance_bound_of_ge4 Y_A A hA FA hFA rA xA seqA hrA0 hrAs hxA0 hxAs hmA hgA
  obtain ⟨_, hboundB⟩ :=
    greedyWalk_avoidance_bound_of_ge4 Y_B B hB FB hFB rB xB seqB hrB0 hrBs hxB0 hxBs hmB hgB
  exact ⟨seqA, seqB, hA_ord, hB_ord, hboundA, hboundB, h1, h2, h3, h4⟩

/-- Coupled two-walk leapfrog ordering over `ℤ` avoiding partial-sum collisions and satisfying
greedy initial-segment avoidance bounds. -/
theorem coupled_leapfrog_ordered {m : ℕ} (A B : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y) (a₀ b₀ : ℤ)
    (hab₀ : a₀ ≠ b₀) (ha₁ : ∀ x ∈ A, a₀ + x ≠ b₀) (hb₁ : ∀ y ∈ B, b₀ + y ≠ a₀)
    (hb₀_end : B.Nonempty → b₀ ≠ a₀ + ∑ x ∈ A, x)
    (hle : a₀ + ∑ x ∈ A, x ≤ b₀ + ∑ y ∈ B, y)
    (Y_A Y_B : Fin m → Finset ℤ) :
    ∃ (seqA : Fin #A → ℤ) (seqB : Fin #B → ℤ),
      A.IsOrdering seqA ∧
      B.IsOrdering seqB ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums seqA ∩ Y_A j) : ℝ) ≤
          (#(Y_A j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_A i) : ℝ)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums seqB ∩ Y_B j) : ℝ) ≤
          (#(Y_B j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_B i) : ℝ)) ∧
      (∀ (t : Fin #A) (s : Fin #B),
        t.1 + 1 < #A → a₀ + partialSum seqA t ≠ b₀ + partialSum seqB s) ∧
      (∀ t : Fin #A, (B.Nonempty ∨ t.1 + 1 < #A) → a₀ + partialSum seqA t ≠ b₀) ∧
      (∀ s : Fin #B, (A.Nonempty ∨ s.1 + 1 < #B) → b₀ + partialSum seqB s ≠ a₀) ∧
      (∀ s : Fin #B, s.1 + 1 < #B → b₀ + partialSum seqB s ≠ a₀ + ∑ x ∈ A, x) :=
  coupled_leapfrog_ordered_of_pair_avoid A B hA hB a₀ b₀ hab₀
    (fun q₁ _ _ _ _ _ hEq ↦ by
      have hmem : b₀ - a₀ ∈ A := hEq ▸ Finset.mem_insert_self (b₀ - a₀) {b₀ + q₁ - a₀}
      exact ha₁ (b₀ - a₀) hmem (by omega))
    (fun q₁ _ hB_eq _ _ _ _ hEq ↦ by
      have hmem : q₁ ∈ B := hB_eq ▸ Finset.mem_insert_self q₁ _
      exact hb₁ q₁ hmem (by omega))
    hb₀_end hle Y_A Y_B

end Papers.arxiv_2602_19989
