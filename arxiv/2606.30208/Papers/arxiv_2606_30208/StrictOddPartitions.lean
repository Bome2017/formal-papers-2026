module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a two-color partition series and its companions", arXiv:2606.30208v1,
   https://arxiv.org/abs/2606.30208v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30208.Partitions
public import Papers.arxiv_2606_30208.QuinticLocal
import PaperLib.Combinatorics.Enumerative.Partition

/-!
# Strict Odd-Length Partitions and OEIS A344650

Staircase bijection for $p_d(k, n)$ and generating series identities for $P_{\mathrm{odd}}(q)$ and
$A(q)$ (OEIS A344650) for George E. Andrews and Mohamed El Bachraoui, *"On a two-color partition
series and its companions"* (`arXiv:2606.30208`), proved under standard Lean axioms.

## Main declarations

* `card_parts_le_eq_card_restricted`, `pdCount_eq_card_parts_le`, `pdCount_eq_zero_of_lt_tri`,
  `pdCount_eq_card_restricted`, `pdSeries`, `pdSeries_eq_X_pow_mul_invOfUnit`,
  `qPochhammer_mul_pdSeries`, `pdSeries_eq_div`: staircase bijection and Lemma 4 for $p_d(k, n)$.
* `PoddSeries_eq_sum_staircase`, `hasSum_PoddSeries_staircase`, `two_mul_PoddSeries_eq`,
  `PoddSeries_eq_half`: Theorem 5 identities for $P_{\mathrm{odd}}(q)$.
* `octagonalTheta`, `altSquareSeries`, `four_mul_expand_two_ASeries_eq`,
  `qPochInf_four_mul_add_eq`, `qPochInf_neg_sq_sub_sq_eq`, `qPochInf_mul_ASeries_eq`,
  `ASeries_eq_mul_invOfUnit`, `ASeries_eq_div`: triple-product derivation and Theorem 5 closed form
  for $A(q)$ (OEIS A344650).

## Source correspondence

Corresponds to `arXiv:2606.30208`, Section 3 (`def:Podd`, `a-podd`, `thm:A344650`, `Podd-1`,
`Podd-2`, `A344650-A`) and Section 10 (`sec:proof-A344650`, `lem:dk`, `A-help1`, `A-help2`,
`A-help3`).
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Private Algebraic, Partition-Conjugation, and Staircase Helpers -/

section Helpers

private lemma cc_qPochhammer {R : Type*} [CommRing R] {a : R⟦X⟧} (q : R⟦X⟧)
    (ha : constantCoeff a = 0) (n : ℕ) : constantCoeff (qPochhammer a q n) = 1 := by
  rw [qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [map_sub, map_one, map_mul, ha, zero_mul, sub_zero]

private lemma invOfUnit_one_eq_of_mul_eq {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (h : a * b = 1) : invOfUnit a 1 = b := by
  refine (isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 ha, h]

private lemma hasSum_of_cutoff {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum f (PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), f n)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp
    (hf d n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) d (Nat.lt_succ_self d)

private lemma coeff_cutoff_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) (B : ℕ → ℕ)
    (hB : ∀ d n, B d ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : B d ≤ N) :
    coeff d (PowerSeries.mk fun k ↦ coeff k (∑ n ∈ Finset.range (B k), f n)) =
      coeff d (∑ n ∈ Finset.range N, f n) := by
  have hzero : coeff d (∑ n ∈ Finset.range N \ Finset.range (B d), f n) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact X_pow_dvd_iff.mp (hB d n (by omega)) d (Nat.lt_succ_self d)
  rw [coeff_mk, ← Finset.sum_sdiff (Finset.range_mono hd), map_add, hzero, zero_add]

private lemma sum_range_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ r ∈ Finset.range (2 * N), f r = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma two_mul_tri_pred_nat (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  rcases k with _ | m
  · simp
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
    exact two_mul_tri_nat m

private lemma tri_succ_nat (k : ℕ) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 := two_mul_tri_nat k
  have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := two_mul_tri_nat (k + 1)
  nlinarith

private lemma tri_pred_add_self (r : ℕ) : r * (r - 1) / 2 + r = r * (r + 1) / 2 := by
  have h1 := two_mul_tri_pred_nat r
  have h2 := two_mul_tri_nat r
  rcases r with _ | m
  · simp
  · rw [Nat.add_sub_cancel] at h1 ⊢; nlinarith

private lemma mem_restricted_le_iff_rowLen_zero_le {m d : ℕ} (p : m.Partition) :
    p ∈ Nat.Partition.restricted m (· ≤ d) ↔ (YoungDiagram.ofPartition p).rowLen 0 ≤ d := by
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_contra! hgt
    have hmem : (0, 0) ∈ YoungDiagram.ofPartition p :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hlen : 0 < (YoungDiagram.ofPartition p).rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
      exact hmem
    have hget : (YoungDiagram.ofPartition p).rowLen 0 ∈
        (YoungDiagram.ofPartition p).rowLens := by
      rw [← YoungDiagram.get_rowLens (h := hlen)]
      exact List.getElem_mem hlen
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hget
    exact hgt.not_ge (hp _ hget)
  · intro hle x hx
    have hx' : x ∈ (YoungDiagram.ofPartition p).rowLens := by
      rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
    rw [YoungDiagram.rowLens, List.mem_map] at hx'
    obtain ⟨i, _, rfl⟩ := hx'
    exact ((YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le i)).trans hle

private def subStair : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - (xs.length + 1)) :: subStair xs

private def addStair : List ℕ → List ℕ
  | [] => []
  | y :: ys => (y + ys.length + 1) :: addStair ys

private def padZeros (k : ℕ) (M : List ℕ) : List ℕ :=
  M ++ List.replicate (k - M.length) 0

@[simp] private lemma subStair_length (L : List ℕ) : (subStair L).length = L.length := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp [subStair, ih]

@[simp] private lemma addStair_length (M : List ℕ) : (addStair M).length = M.length := by
  induction M with
  | nil => rfl
  | cons _ ys ih => simp [addStair, ih]

private lemma subStair_addStair (M : List ℕ) : subStair (addStair M) = M := by
  induction M with
  | nil => rfl
  | cons y ys ih => simp [addStair, subStair, ih]

private lemma length_add_one_le_head_of_gt {x : ℕ} {xs : List ℕ}
    (hpw : List.Pairwise (· > ·) (x :: xs)) (hpos : ∀ z ∈ x :: xs, 0 < z) :
    xs.length + 1 ≤ x := by
  induction xs generalizing x with
  | nil => exact hpos x (List.mem_cons_self)
  | cons y ys ih =>
    obtain ⟨hx_rel, hpw_ys⟩ := List.pairwise_cons.mp hpw
    have hxy : y < x := hx_rel y List.mem_cons_self
    have hy_le := ih hpw_ys fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    simp only [List.length_cons] at hy_le ⊢
    omega

private lemma addStair_subStair {L : List ℕ}
    (hpw : List.Pairwise (· > ·) L) (hpos : ∀ z ∈ L, 0 < z) :
    addStair (subStair L) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hle := length_add_one_le_head_of_gt hpw hpos
    have hpw_xs := (List.pairwise_cons.mp hpw).2
    have hpos_xs : ∀ z ∈ xs, 0 < z := fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    simp only [subStair, addStair, subStair_length, ih hpw_xs hpos_xs]
    congr 1; omega

private lemma pairwise_gt_of_pairwise_ge_nodup {L : List ℕ}
    (hge : List.Pairwise (· ≥ ·) L) (hnodup : L.Nodup) : List.Pairwise (· > ·) L := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx_ge, hge_xs⟩ := List.pairwise_cons.mp hge
    obtain ⟨hx_not, hnodup_xs⟩ := List.nodup_cons.mp hnodup
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hge_xs hnodup_xs⟩
    exact lt_of_le_of_ne (hx_ge y hy) fun hxy ↦ hx_not (hxy ▸ hy)

private lemma pairwise_ge_subStair {L : List ℕ}
    (hpw : List.Pairwise (· > ·) L) (hpos : ∀ z ∈ L, 0 < z) :
    List.Pairwise (· ≥ ·) (subStair L) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hpw_xs := (List.pairwise_cons.mp hpw).2
    have hpos_xs : ∀ z ∈ xs, 0 < z := fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    have ih_xs := ih hpw_xs hpos_xs
    cases xs with
    | nil => simp [subStair]
    | cons y ys =>
      obtain ⟨hx_rel, _⟩ := List.pairwise_cons.mp hpw
      have hxy : y < x := hx_rel y List.mem_cons_self
      obtain ⟨hy_sub, _⟩ := List.pairwise_cons.mp ih_xs
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih_xs⟩
      rcases List.mem_cons.mp hz with rfl | hz_ys
      · simp only [List.length_cons]; omega
      · exact (hy_sub z hz_ys).trans (by simp only [List.length_cons]; omega)

private lemma pairwise_gt_addStair {M : List ℕ} (hge : List.Pairwise (· ≥ ·) M) :
    List.Pairwise (· > ·) (addStair M) := by
  induction M with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    have hge_ys := (List.pairwise_cons.mp hge).2
    have ih_ys := ih hge_ys
    cases ys with
    | nil => simp [addStair]
    | cons z zs =>
      obtain ⟨hy_rel, _⟩ := List.pairwise_cons.mp hge
      have hyz : z ≤ y := hy_rel z List.mem_cons_self
      obtain ⟨hz_add, _⟩ := List.pairwise_cons.mp ih_ys
      refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, ih_ys⟩
      rcases List.mem_cons.mp hw with rfl | hw_zs
      · simp only [List.length_cons]; omega
      · exact lt_trans (hz_add w hw_zs) (by simp only [List.length_cons]; omega)

private lemma addStair_pos {M : List ℕ} : ∀ w ∈ addStair M, 0 < w := by
  induction M with
  | nil => intro w hw; cases hw
  | cons y ys ih =>
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw_ys
    · omega
    · exact ih w hw_ys

private lemma addStair_sum (M : List ℕ) :
    (addStair M).sum = M.sum + M.length * (M.length + 1) / 2 := by
  induction M with
  | nil => simp [addStair]
  | cons y ys ih =>
    rw [addStair, List.sum_cons, ih, List.sum_cons, List.length_cons, tri_succ_nat]
    omega

private lemma subStair_sum_add {L : List ℕ}
    (hpw : List.Pairwise (· > ·) L) (hpos : ∀ z ∈ L, 0 < z) :
    (subStair L).sum + L.length * (L.length + 1) / 2 = L.sum := by
  have h := addStair_sum (subStair L)
  rw [addStair_subStair hpw hpos, subStair_length] at h
  exact h.symm

private lemma pairwise_ge_padZeros {k : ℕ} {M : List ℕ} (hge : List.Pairwise (· ≥ ·) M) :
    List.Pairwise (· ≥ ·) (padZeros k M) := by
  rw [padZeros, List.pairwise_append]
  refine ⟨hge, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a _ b hb ↦ ?_⟩
  rw [List.mem_replicate.mp hb |>.2]
  exact Nat.zero_le a

private lemma filter_pos_eq_self {M : List ℕ} (hpos : ∀ z ∈ M, 0 < z) :
    M.filter (fun z ↦ decide (0 < z)) = M := by
  rw [List.filter_eq_self]
  exact fun z hz ↦ decide_eq_true (hpos z hz)

private lemma filter_pos_padZeros {k : ℕ} {M : List ℕ} (hpos : ∀ z ∈ M, 0 < z) :
    (padZeros k M).filter (fun z ↦ decide (0 < z)) = M := by
  rw [padZeros, List.filter_append, filter_pos_eq_self hpos,
    List.filter_replicate_of_neg (by decide), List.append_nil]

private lemma padZeros_filter_pos {k : ℕ} {L' : List ℕ}
    (hge : List.Pairwise (· ≥ ·) L') (hlen : L'.length = k) :
    padZeros k (L'.filter (fun z ↦ decide (0 < z))) = L' := by
  subst hlen
  induction L' with
  | nil => simp [padZeros]
  | cons a as ih =>
    obtain ⟨ha_rel, hge_as⟩ := List.pairwise_cons.mp hge
    by_cases ha : 0 < a
    · have hfc : (a :: as).filter (fun z ↦ decide (0 < z)) =
          a :: as.filter (fun z ↦ decide (0 < z)) := by simp [ha]
      simp only [padZeros, hfc, List.length_cons] at ih ⊢
      rw [Nat.add_sub_add_right, List.cons_append, ih hge_as]
    · have ha0 : a = 0 := by omega
      subst ha0
      have has0 : ∀ b ∈ as, b = 0 := fun b hb ↦ by have := ha_rel b hb; omega
      have hflt : as.filter (fun z ↦ decide (0 < z)) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simp [has0 b hb]
      have hrep : as = List.replicate as.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, has0⟩
      have hfc : (0 :: as).filter (fun z ↦ decide (0 < z)) = [] := by simp [hflt]
      simp only [padZeros, hfc, List.nil_append, List.length_nil, Nat.sub_zero,
        List.length_cons, List.replicate_succ, ← hrep]

private lemma sum_filter_pos (L : List ℕ) :
    (L.filter (fun z ↦ decide (0 < z))).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : 0 < a
    · have hfc : (a :: as).filter (fun z ↦ decide (0 < z)) =
          a :: as.filter (fun z ↦ decide (0 < z)) := by simp [ha]
      rw [hfc, List.sum_cons, ih, List.sum_cons]
    · have ha0 : a = 0 := by omega
      subst ha0
      have hfc : (0 :: as).filter (fun z ↦ decide (0 < z)) =
          as.filter (fun z ↦ decide (0 < z)) := by simp
      rw [hfc, ih, List.sum_cons, zero_add]

end Helpers

/-! ### Staircase Bijection and Lemma 4 for $p_d(k, n)$ -/

section StaircaseAndPdSeries

/-- Conjugation bijection equating ordinary partitions of `m` with at most `k` parts and
ordinary partitions of `m` with parts at most `k`. -/
theorem card_parts_le_eq_card_restricted (k m : ℕ) :
    (Finset.univ.filter fun μ : Nat.Partition m ↦ μ.parts.card ≤ k).card =
      (Nat.Partition.restricted m (· ≤ k)).card := by
  refine Finset.card_bij (fun μ _ ↦ μ.conjugate) (fun μ hμ ↦ ?_)
    (fun μ₁ _ μ₂ _ h ↦ by
      simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h)
    (fun ν hν ↦ ⟨ν.conjugate, ?_, Nat.Partition.conjugate_conjugate ν⟩)
  · have hle : μ.parts.card ≤ k := (Finset.mem_filter.mp hμ).2
    rw [mem_restricted_le_iff_rowLen_zero_le, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition]
    exact hle
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_restricted_le_iff_rowLen_zero_le] at hν
    rw [← YoungDiagram.colLen_zero_ofPartition, ← YoungDiagram.rowLen_transpose,
      ← YoungDiagram.ofPartition_conjugate, Nat.Partition.conjugate_conjugate]
    exact hν

private lemma sort_coe_of_pairwise_ge {L : List ℕ} (h : List.Pairwise (· ≥ ·) L) :
    (L : Multiset ℕ).sort (· ≥ ·) = L := by
  have hperm : ((L : Multiset ℕ).sort (· ≥ ·)).Perm L :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (L : Multiset ℕ) (· ≥ ·))
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort (L : Multiset ℕ) (· ≥ ·)) h

/-- Staircase bijection: the number $p_d(k, n)$ of partitions of `n` into `k` distinct positive
parts equals the number of ordinary partitions of $n - k(k+1)/2$ with at most `k` parts (and `0`
when $n < k(k+1)/2$). -/
theorem pdCount_eq_card_parts_le (k n : ℕ) :
    pdCount k n =
      if k * (k + 1) / 2 ≤ n then
        (Finset.univ.filter fun μ : Nat.Partition (n - k * (k + 1) / 2) ↦
          μ.parts.card ≤ k).card
      else 0 := by
  rw [pdCount_def]
  by_cases htri : k * (k + 1) / 2 ≤ n
  · simp only [htri, ↓reduceIte]
    refine Finset.card_bij
      (fun p hp ↦
        have hmem := mem_pdPartitions.mp hp
        let L := p.parts.sort (· ≥ ·)
        have hL_coe : (L : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
        have hL_ge : List.Pairwise (· ≥ ·) L := Multiset.pairwise_sort p.parts (· ≥ ·)
        have hL_nodup : L.Nodup := by
          rw [← Multiset.coe_nodup, hL_coe]
          exact (Finset.mem_filter.mp hmem.1).2
        have hL_gt : List.Pairwise (· > ·) L := pairwise_gt_of_pairwise_ge_nodup hL_ge hL_nodup
        have hL_pos : ∀ z ∈ L, 0 < z := fun z hz ↦
          p.parts_pos (by rw [← hL_coe]; exact Multiset.mem_coe.mpr hz)
        have hL_len : L.length = k := by
          have := congrArg Multiset.card hL_coe
          simpa [hmem.2] using this
        let M := (subStair L).filter (fun z ↦ decide (0 < z))
        { parts := (M : Multiset ℕ)
          parts_pos := fun {z} hz ↦ by
            have := (List.mem_filter.mp (Multiset.mem_coe.mp hz)).2
            exact of_decide_eq_true this
          parts_sum := by
            rw [Multiset.sum_coe, sum_filter_pos]
            have hsum := subStair_sum_add hL_gt hL_pos
            have hL_sum : L.sum = n := by
              have := congrArg Multiset.sum hL_coe
              rw [Multiset.sum_coe, p.parts_sum] at this
              exact this
            rw [hL_len, hL_sum] at hsum
            omega })
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun μ hμ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.coe_card]
      have hcard : p.parts.card = k := (mem_pdPartitions.mp hp).2
      have hL_len : (p.parts.sort (· ≥ ·)).length = k := by simp [hcard]
      exact (List.length_filter_le _ _).trans (by rw [subStair_length, hL_len])
    · have h1 := mem_pdPartitions.mp hp₁
      have h2 := mem_pdPartitions.mp hp₂
      set L₁ := p₁.parts.sort (· ≥ ·)
      set L₂ := p₂.parts.sort (· ≥ ·)
      have hL1_coe : (L₁ : Multiset ℕ) = p₁.parts := Multiset.sort_eq p₁.parts (· ≥ ·)
      have hL2_coe : (L₂ : Multiset ℕ) = p₂.parts := Multiset.sort_eq p₂.parts (· ≥ ·)
      have hL1_ge : List.Pairwise (· ≥ ·) L₁ := Multiset.pairwise_sort p₁.parts (· ≥ ·)
      have hL2_ge : List.Pairwise (· ≥ ·) L₂ := Multiset.pairwise_sort p₂.parts (· ≥ ·)
      have hL1_gt : List.Pairwise (· > ·) L₁ :=
        pairwise_gt_of_pairwise_ge_nodup hL1_ge (by
          rw [← Multiset.coe_nodup, hL1_coe]
          exact (Finset.mem_filter.mp h1.1).2)
      have hL2_gt : List.Pairwise (· > ·) L₂ :=
        pairwise_gt_of_pairwise_ge_nodup hL2_ge (by
          rw [← Multiset.coe_nodup, hL2_coe]
          exact (Finset.mem_filter.mp h2.1).2)
      have hL1_pos : ∀ z ∈ L₁, 0 < z := fun z hz ↦
        p₁.parts_pos (by rw [← hL1_coe]; exact Multiset.mem_coe.mpr hz)
      have hL2_pos : ∀ z ∈ L₂, 0 < z := fun z hz ↦
        p₂.parts_pos (by rw [← hL2_coe]; exact Multiset.mem_coe.mpr hz)
      have hL1_len : L₁.length = k := by
        have := congrArg Multiset.card hL1_coe; simpa [h1.2] using this
      have hL2_len : L₂.length = k := by
        have := congrArg Multiset.card hL2_coe; simpa [h2.2] using this
      have hM_eq : (subStair L₁).filter (fun z ↦ decide (0 < z)) =
          (subStair L₂).filter (fun z ↦ decide (0 < z)) := by
        have hp_parts := congrArg Nat.Partition.parts h
        dsimp only at hp_parts
        have hM1_ge : List.Pairwise (· ≥ ·) ((subStair L₁).filter (fun z ↦ decide (0 < z))) :=
          (pairwise_ge_subStair hL1_gt hL1_pos).filter _
        have hM2_ge : List.Pairwise (· ≥ ·) ((subStair L₂).filter (fun z ↦ decide (0 < z))) :=
          (pairwise_ge_subStair hL2_gt hL2_pos).filter _
        have hsort := congrArg (fun s : Multiset ℕ ↦ s.sort (· ≥ ·)) hp_parts
        rwa [sort_coe_of_pairwise_ge hM1_ge, sort_coe_of_pairwise_ge hM2_ge] at hsort
      have hsub_eq : subStair L₁ = subStair L₂ := by
        rw [← padZeros_filter_pos (pairwise_ge_subStair hL1_gt hL1_pos)
            (by rw [subStair_length, hL1_len]),
          ← padZeros_filter_pos (pairwise_ge_subStair hL2_gt hL2_pos)
            (by rw [subStair_length, hL2_len]),
          hM_eq]
      exact Nat.Partition.sort_parts_injective (by
        change L₁ = L₂
        rw [← addStair_subStair hL1_gt hL1_pos, ← addStair_subStair hL2_gt hL2_pos, hsub_eq])
    · have hμ_card : μ.parts.card ≤ k := (Finset.mem_filter.mp hμ).2
      set M := μ.parts.sort (· ≥ ·)
      have hM_coe : (M : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≥ ·)
      have hM_ge : List.Pairwise (· ≥ ·) M := Multiset.pairwise_sort μ.parts (· ≥ ·)
      have hM_pos : ∀ z ∈ M, 0 < z := fun z hz ↦
        μ.parts_pos (by rw [← hM_coe]; exact Multiset.mem_coe.mpr hz)
      have hM_len : M.length ≤ k := by
        have hcard := congrArg Multiset.card hM_coe
        rw [Multiset.coe_card] at hcard
        omega
      have hM_sum : M.sum = n - k * (k + 1) / 2 := by
        have := congrArg Multiset.sum hM_coe; simpa [μ.parts_sum] using this
      set pad := padZeros k M
      have hpad_len : pad.length = k := by
        simp [pad, padZeros, hM_len]
      have hpad_ge : List.Pairwise (· ≥ ·) pad := pairwise_ge_padZeros hM_ge
      have hpad_sum : pad.sum = n - k * (k + 1) / 2 := by
        simp [pad, padZeros, hM_sum]
      set L := addStair pad
      have hL_gt : List.Pairwise (· > ·) L := pairwise_gt_addStair hpad_ge
      have hL_nodup : L.Nodup := hL_gt.imp fun h ↦ ne_of_gt h
      have hL_sum : L.sum = n := by
        rw [addStair_sum, hpad_sum, hpad_len]; omega
      let p : Nat.Partition n :=
        { parts := (L : Multiset ℕ)
          parts_pos := fun {w} hw ↦ addStair_pos w (Multiset.mem_coe.mp hw)
          parts_sum := by rw [Multiset.sum_coe, hL_sum] }
      have hp_mem : p ∈ pdPartitions k n := by
        rw [mem_pdPartitions, Nat.Partition.distincts, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change (L : Multiset ℕ).Nodup
          rwa [Multiset.coe_nodup]
        · simp [p, L, addStair_length, hpad_len]
      refine ⟨p, hp_mem, ?_⟩
      apply Nat.Partition.sort_parts_injective
      have hL_ge : List.Pairwise (· ≥ ·) L := hL_gt.imp fun h ↦ le_of_lt h
      have hp_sort : p.parts.sort (· ≥ ·) = L := by
        change (L : Multiset ℕ).sort (· ≥ ·) = L
        exact sort_coe_of_pairwise_ge hL_ge
      have hμ_ge : List.Pairwise (· ≥ ·) ((subStair L).filter (fun z ↦ decide (0 < z))) :=
        (pairwise_ge_subStair hL_gt (fun w hw ↦ addStair_pos w hw)).filter _
      change ((((subStair (p.parts.sort (· ≥ ·))).filter
          (fun z ↦ decide (0 < z)) : List ℕ) : Multiset ℕ)).sort (· ≥ ·) = M
      rw [hp_sort, sort_coe_of_pairwise_ge hμ_ge, subStair_addStair,
        filter_pos_padZeros hM_pos]
  · simp only [htri, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hmem := mem_pdPartitions.mp hp
    let L := p.parts.sort (· ≥ ·)
    have hL_coe : (L : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
    have hL_ge : List.Pairwise (· ≥ ·) L := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hL_nodup : L.Nodup := by
      rw [← Multiset.coe_nodup, hL_coe]
      exact (Finset.mem_filter.mp hmem.1).2
    have hL_gt : List.Pairwise (· > ·) L := pairwise_gt_of_pairwise_ge_nodup hL_ge hL_nodup
    have hL_pos : ∀ z ∈ L, 0 < z := fun z hz ↦
      p.parts_pos (by rw [← hL_coe]; exact Multiset.mem_coe.mpr hz)
    have hL_len : L.length = k := by
      have := congrArg Multiset.card hL_coe; simpa [hmem.2] using this
    have hsum := subStair_sum_add hL_gt hL_pos
    have hL_sum : L.sum = n := by
      have := congrArg Multiset.sum hL_coe
      rw [Multiset.sum_coe, p.parts_sum] at this
      exact this
    rw [hL_len, hL_sum] at hsum
    omega

/-- Vanishing of $p_d(k, n)$ whenever $n < k(k+1)/2$. -/
theorem pdCount_eq_zero_of_lt_tri {k n : ℕ} (h : n < k * (k + 1) / 2) : pdCount k n = 0 := by
  rw [pdCount_eq_card_parts_le]
  simp [not_le.mpr h]

/-- Combined staircase + conjugation count formula for $p_d(k, n)$. -/
theorem pdCount_eq_card_restricted (k n : ℕ) :
    pdCount k n =
      if k * (k + 1) / 2 ≤ n then
        (Nat.Partition.restricted (n - k * (k + 1) / 2) (· ≤ k)).card
      else 0 := by
  rw [pdCount_eq_card_parts_le]
  split_ifs
  · exact card_parts_le_eq_card_restricted k _
  · rfl

/-- Generating series $\sum_{n \ge 0} p_d(k, n) q^n$ for partitions into `k` distinct parts. -/
def pdSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pdCount k n : R)

theorem pdSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    pdSeries R k = PowerSeries.mk fun n ↦ (pdCount k n : R) := by rfl

@[simp, grind =] theorem coeff_pdSeries (R : Type*) [CommRing R] (k n : ℕ) :
    coeff n (pdSeries R k) = (pdCount k n : R) := coeff_mk n _

theorem map_pdSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (pdSeries R k) = pdSeries S k := by ext n; simp

theorem hasSum_pdSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasSum (fun n : ℕ ↦ (pdCount k n : R⟦X⟧) * (X : R⟦X⟧) ^ n) (pdSeries R k) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_pdSeries]
  have hsingle : HasSum (fun n : ℕ ↦ coeff d ((pdCount k n : R⟦X⟧) * (X : R⟦X⟧) ^ n))
      (coeff d ((pdCount k d : R⟦X⟧) * (X : R⟦X⟧) ^ d)) := by
    refine hasSum_single d fun n hn ↦ ?_
    rw [show (pdCount k n : R⟦X⟧) = C (pdCount k n : R) by simp only [map_natCast],
      coeff_C_mul, coeff_X_pow]
    simp [hn.symm]
  rw [show (pdCount k d : R⟦X⟧) = C (pdCount k d : R) by simp only [map_natCast],
    coeff_C_mul, coeff_X_pow_self, mul_one] at hsingle
  exact hsingle

/-- Lemma 4 (unit-inverse form): $\sum_{n \ge 0} p_d(k, n) q^n = q^{k(k+1)/2} (q; q)_k^{-1}$
over any commutative ring `R`. -/
theorem pdSeries_eq_X_pow_mul_invOfUnit (R : Type*) [CommRing R] (k : ℕ) :
    pdSeries R k = (X : R⟦X⟧) ^ (k * (k + 1) / 2) * invOfUnit (qPochhammer X X k) 1 := by
  suffices hZ : pdSeries ℤ k =
      (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * invOfUnit (qPochhammer X X k) 1 by
    have hcc : constantCoeff (qPochhammer (X : ℤ⟦X⟧) X k) = 1 :=
      cc_qPochhammer X constantCoeff_X k
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_pdSeries, map_mul, map_pow, map_X] at hm
    have hinv : PowerSeries.map (Int.castRingHom R) (invOfUnit (qPochhammer (X : ℤ⟦X⟧) X k) 1) =
        invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by
      refine (invOfUnit_one_eq_of_mul_eq (cc_qPochhammer (X : R⟦X⟧) constantCoeff_X k) ?_).symm
      rw [← map_X (Int.castRingHom R), ← map_qPochhammer, ← map_mul, mul_invOfUnit _ 1 hcc,
        map_one]
    rwa [hinv] at hm
  ext n
  rw [coeff_pdSeries, pdCount_eq_card_restricted, coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_invOfUnit_qPochhammer_eq_card_restricted]
  · simp

/-- Lemma 4 (denominator-free form): $(q; q)_k \sum_{n \ge 0} p_d(k, n) q^n = q^{k(k+1)/2}$
over any commutative ring `R`. -/
theorem qPochhammer_mul_pdSeries (R : Type*) [CommRing R] (k : ℕ) :
    qPochhammer (X : R⟦X⟧) X k * pdSeries R k = (X : R⟦X⟧) ^ (k * (k + 1) / 2) := by
  rw [pdSeries_eq_X_pow_mul_invOfUnit, mul_left_comm,
    mul_invOfUnit _ 1 (cc_qPochhammer X constantCoeff_X k), mul_one]

/-- Lemma 4 (field quotient form): $\sum_{n \ge 0} p_d(k, n) q^n = q^{k(k+1)/2} ((q; q)_k)^{-1}$
over any field `K`. -/
theorem pdSeries_eq_div (K : Type*) [Field K] (k : ℕ) :
    pdSeries K k = (X : K⟦X⟧) ^ (k * (k + 1) / 2) * (qPochhammer (X : K⟦X⟧) X k)⁻¹ := by
  have hcc : constantCoeff (qPochhammer (X : K⟦X⟧) X k) ≠ 0 := by
    rw [cc_qPochhammer (X : K⟦X⟧) constantCoeff_X k]; exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm, qPochhammer_mul_pdSeries]

end StaircaseAndPdSeries

/-! ### Theorem 5: Generating Series $P_{\mathrm{odd}}(q)$ and OEIS A344650 $A(q)$ -/

section PoddAndA344650

private lemma le_odd_tri (r : ℕ) : 2 * r + 1 ≤ (2 * r + 1) * (2 * r + 2) / 2 := by
  have h : 2 * ((2 * r + 1) * (2 * r + 2) / 2) = (2 * r + 1) * (2 * r + 2) :=
    two_mul_tri_nat (2 * r + 1)
  nlinarith

/-- Theorem 5, first identity (`Podd-1`):
$P_{\mathrm{odd}}(q) = \sum_{r \ge 0} \frac{q^{(2r+1)(2r+2)/2}}{(q; q)_{2r+1}}$ over `R⟦X⟧`. -/
theorem PoddSeries_eq_sum_staircase (R : Type*) [CommRing R] :
    PoddSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ r ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ ((2 * r + 1) * (2 * r + 2) / 2) *
          invOfUnit (qPochhammer X X (2 * r + 1)) 1) := by
  let f : ℕ → R⟦X⟧ := fun r ↦
    (X : R⟦X⟧) ^ ((2 * r + 1) * (2 * r + 2) / 2) * invOfUnit (qPochhammer X X (2 * r + 1)) 1
  suffices hZ : PoddSeries ℤ = PowerSeries.mk fun d ↦
      coeff d (∑ r ∈ Finset.range (d + 1),
        (X : ℤ⟦X⟧) ^ ((2 * r + 1) * (2 * r + 2) / 2) *
          invOfUnit (qPochhammer X X (2 * r + 1)) 1) by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_PoddSeries] at hm
    rw [hm]; ext d; rw [coeff_map, coeff_mk, coeff_mk, ← coeff_map, map_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcc : constantCoeff (qPochhammer (X : ℤ⟦X⟧) X (2 * r + 1)) = 1 :=
      cc_qPochhammer X constantCoeff_X (2 * r + 1)
    have hinv : PowerSeries.map (Int.castRingHom R)
        (invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (2 * r + 1)) 1) =
        invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1 := by
      refine (invOfUnit_one_eq_of_mul_eq
        (cc_qPochhammer (X : R⟦X⟧) constantCoeff_X (2 * r + 1)) ?_).symm
      rw [← map_X (Int.castRingHom R), ← map_qPochhammer, ← map_mul, mul_invOfUnit _ 1 hcc,
        map_one]
    rw [map_mul, map_pow, map_X, hinv]
  ext d
  rw [coeff_PoddSeries, pOddCount_eq_sum_range, Nat.cast_sum, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← pdSeries_eq_X_pow_mul_invOfUnit ℤ (2 * r + 1), coeff_pdSeries]

/-- Unconditional infinite-series convergence for `PoddSeries R` (`Podd-1`). -/
theorem hasSum_PoddSeries_staircase (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun r : ℕ ↦
      (X : R⟦X⟧) ^ ((2 * r + 1) * (2 * r + 2) / 2) * invOfUnit (qPochhammer X X (2 * r + 1)) 1)
      (PoddSeries R) := by
  rw [PoddSeries_eq_sum_staircase R]
  exact hasSum_of_cutoff _ fun d r hr ↦
    dvd_mul_of_dvd_left (pow_dvd_pow X (by have := le_odd_tri r; omega)) _

/-- Field infinite-series convergence for `PoddSeries K` (`Podd-1`). -/
theorem hasSum_PoddSeries_staircase_div (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun r : ℕ ↦
      (X : K⟦X⟧) ^ ((2 * r + 1) * (2 * r + 2) / 2) * (qPochhammer (X : K⟦X⟧) X (2 * r + 1))⁻¹)
      (PoddSeries K) := by
  convert hasSum_PoddSeries_staircase K using 1
  ext r; rw [← pdSeries_eq_div K (2 * r + 1), pdSeries_eq_X_pow_mul_invOfUnit]

/-- Theorem 5, second identity (`Podd-2`, denominator-free form):
$2 P_{\mathrm{odd}}(q) = (-q; q)_\infty - (q; q)_\infty$ over any commutative ring `R`. -/
theorem two_mul_PoddSeries_eq (R : Type*) [CommRing R] :
    2 * PoddSeries R = qPochInf (-X : R⟦X⟧) X - qPochInf X X := by
  have hneg := qPochInf_eq_eulerQExpSeries (-X : R⟦X⟧) constantCoeff_X
  have hpos := qPochInf_eq_eulerQExpSeries (X : R⟦X⟧) constantCoeff_X
  rw [hneg, hpos, PoddSeries_eq_sum_staircase]
  let gNeg : ℕ → R⟦X⟧ := fun n ↦
    (-1 : R⟦X⟧) ^ n * X ^ (n * (n - 1) / 2) * (-X) ^ n * invOfUnit (qPochhammer X X n) 1
  let gPos : ℕ → R⟦X⟧ := fun n ↦
    (-1 : R⟦X⟧) ^ n * X ^ (n * (n - 1) / 2) * X ^ n * invOfUnit (qPochhammer X X n) 1
  have hgNeg : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ gNeg n := fun d n hn ↦ by
    dsimp only [gNeg]
    have htri : d + 1 ≤ n * (n - 1) / 2 + n := by
      rw [tri_pred_add_self]
      have := two_mul_tri_nat n; nlinarith
    have hpow : (-X : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ n * X ^ n := by rw [← neg_one_mul, mul_pow]
    rw [hpow, show (-1 : R⟦X⟧) ^ n * X ^ (n * (n - 1) / 2) * ((-1) ^ n * X ^ n) *
        invOfUnit (qPochhammer X X n) 1 =
      ((-1) ^ n * (-1) ^ n) * X ^ (n * (n - 1) / 2 + n) * invOfUnit (qPochhammer X X n) 1 by
        rw [pow_add]; ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X htri) _) _
  have hgPos : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ gPos n := fun d n hn ↦ by
    dsimp only [gPos]
    have htri : d + 1 ≤ n * (n - 1) / 2 + n := by
      rw [tri_pred_add_self]
      have := two_mul_tri_nat n; nlinarith
    rw [mul_assoc _ ((X : R⟦X⟧) ^ (n * (n - 1) / 2)), ← pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X htri) _) _
  ext d
  rw [show (2 : R⟦X⟧) = C 2 by simp only [map_ofNat], coeff_C_mul, coeff_mk, map_sub,
    eulerQExpSeries_def, eulerQExpSeries_def]
  have hN : d + 2 ≤ 2 * (d + 1) := by omega
  rw [coeff_cutoff_eq_of_dvd gNeg (fun k ↦ k + 2) (fun e n hn ↦ hgNeg e n (by omega)) hN,
    coeff_cutoff_eq_of_dvd gPos (fun k ↦ k + 2) (fun e n hn ↦ hgPos e n (by omega)) hN,
    ← map_sub, ← Finset.sum_sub_distrib, sum_range_pair, ← coeff_C_mul,
    show C (2 : R) = (2 : R⟦X⟧) by simp only [map_ofNat], Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : gNeg (2 * r) - gPos (2 * r) = 0 := by
    dsimp only [gNeg, gPos]
    have hev : (-X : R⟦X⟧) ^ (2 * r) = X ^ (2 * r) := by
      rw [← neg_one_mul, mul_pow, Even.neg_one_pow ⟨r, by ring⟩, one_mul]
    rw [hev, sub_self]
  have h2 : gNeg (2 * r + 1) - gPos (2 * r + 1) =
      2 * ((X : R⟦X⟧) ^ ((2 * r + 1) * (2 * r + 2) / 2) *
        invOfUnit (qPochhammer X X (2 * r + 1)) 1) := by
    dsimp only [gNeg, gPos]
    have hodd : (-1 : R⟦X⟧) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
    have hneg_pow : (-X : R⟦X⟧) ^ (2 * r + 1) = -X ^ (2 * r + 1) := by
      rw [← neg_one_mul, mul_pow, hodd, neg_one_mul]
    have hexp : (2 * r + 1) * (2 * r + 1 - 1) / 2 + (2 * r + 1) =
        (2 * r + 1) * (2 * r + 2) / 2 := tri_pred_add_self (2 * r + 1)
    rw [hodd, hneg_pow, ← hexp, pow_add]; ring
  rw [h1, h2, zero_add]

/-- Theorem 5, second identity (`Podd-2`, field form):
$P_{\mathrm{odd}}(q) = \frac{1}{2} ((-q; q)_\infty - (q; q)_\infty)$ over any field `K` with
`2 ≠ 0`. -/
theorem PoddSeries_eq_half (K : Type*) [Field K] [NeZero (2 : K)] :
    PoddSeries K = C (2 : K)⁻¹ * (qPochInf (-X : K⟦X⟧) X - qPochInf X X) := by
  rw [← two_mul_PoddSeries_eq K, show (2 : K⟦X⟧) = C (2 : K) by simp only [map_ofNat],
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (NeZero.ne 2), map_one, one_mul]

/-- Bilateral theta factor $\sum_{m \in \mathbb{Z}} q^{4m^2 - m}$ appearing in `A344650-A`. -/
noncomputable def octagonalTheta (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (4 * m ^ 2 - m).toNat)

theorem octagonalTheta_def (R : Type*) [CommRing R] :
    octagonalTheta R = PowerSeries.mk fun d ↦
      coeff d (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (4 * m ^ 2 - m).toNat) := by rfl

@[simp, grind =] theorem coeff_octagonalTheta (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (octagonalTheta R) =
      coeff d (∑ m ∈ Finset.Icc (-(d : ℤ)) d, (X : R⟦X⟧) ^ (4 * m ^ 2 - m).toNat) := coeff_mk d _

@[simp, grind =] theorem constantCoeff_octagonalTheta (R : Type*) [CommRing R] :
    constantCoeff (octagonalTheta R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_octagonalTheta]
  simp

theorem map_octagonalTheta {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (octagonalTheta R) = octagonalTheta S := by
  ext d; rw [coeff_map, coeff_octagonalTheta, ← coeff_map, coeff_octagonalTheta]
  congr 1; simp only [map_sum, map_pow, map_X]

private lemma oct_nonneg (m : ℤ) : 0 ≤ 4 * m ^ 2 - m := by nlinarith

private lemma oct_bound {d : ℕ} {m : ℤ} (hm : (d : ℤ) < |m|) :
    d + 1 ≤ (4 * m ^ 2 - m).toNat := by
  have h1 : (d : ℤ) + 1 ≤ |m| := by omega
  have h2 : |m| ≤ 4 * m ^ 2 - m := by
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [abs_of_nonneg hm0]; nlinarith
    · rw [abs_of_neg hm0]; nlinarith
  omega

theorem hasSum_octagonalTheta (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ (X : R⟦X⟧) ^ (4 * m ^ 2 - m).toNat) (octagonalTheta R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_octagonalTheta, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    have hgt : (d : ℤ) < |m| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      rcases le_or_gt 0 m with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    exact X_pow_dvd_iff.mp (pow_dvd_pow (X : R⟦X⟧) (oct_bound hgt)) d (Nat.lt_succ_self d)

/-- Alternating square theta factor $\sum_{m \ge 1} (-1)^{m-1} q^{m^2}$ in `A344650-A`. -/
noncomputable def altSquareSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ m ∈ Finset.Icc 1 d, (-1 : R⟦X⟧) ^ (m - 1) * (X : R⟦X⟧) ^ (m ^ 2))

theorem altSquareSeries_def (R : Type*) [CommRing R] :
    altSquareSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ m ∈ Finset.Icc 1 d, (-1 : R⟦X⟧) ^ (m - 1) * (X : R⟦X⟧) ^ (m ^ 2)) := by rfl

@[simp, grind =] theorem coeff_altSquareSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (altSquareSeries R) =
      coeff d (∑ m ∈ Finset.Icc 1 d, (-1 : R⟦X⟧) ^ (m - 1) * (X : R⟦X⟧) ^ (m ^ 2)) :=
  coeff_mk d _

@[simp, grind =] theorem constantCoeff_altSquareSeries (R : Type*) [CommRing R] :
    constantCoeff (altSquareSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_altSquareSeries]
  simp

theorem map_altSquareSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (altSquareSeries R) = altSquareSeries S := by
  ext d; rw [coeff_map, coeff_altSquareSeries, ← coeff_map, coeff_altSquareSeries]
  congr 1; simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_X]

theorem hasSum_altSquareSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) ^ 2))
      (altSquareSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_altSquareSeries]
  have hIcc : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := by ext x; simp
  have hshift : (∑ m ∈ Finset.Icc 1 d, (-1 : R⟦X⟧) ^ (m - 1) * (X : R⟦X⟧) ^ (m ^ 2)) =
      ∑ m ∈ Finset.range d, (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) ^ 2) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm 1 m, Nat.add_sub_cancel]
  rw [hshift, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    have hsq : d + 1 ≤ (m + 1) ^ 2 := by nlinarith
    exact X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hsq) _) d (Nat.lt_succ_self d)

private lemma expand_qPochInf {R : Type*} [CommRing R] (a : R⟦X⟧) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) (p : ℕ) (hp : p ≠ 0) :
    expand p hp (qPochInf a q) = qPochInf (expand p hp a) (expand p hp q) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h1 : HasProd (fun n : ℕ ↦ 1 - expand p hp a * expand p hp q ^ n)
      (expand p hp (qPochInf a q)) := by
    convert PowerSeries.hasProd_expand_comp (hasProd_qPochInf a hq) p hp using 2 with n
    simp
  have h2 : HasProd (fun n : ℕ ↦ 1 - expand p hp a * expand p hp q ^ n)
      (qPochInf (expand p hp a) (expand p hp q)) :=
    hasProd_qPochInf (expand p hp a) (by rw [constantCoeff_expand]; exact hq)
  exact h1.unique h2

private lemma qPochInf_neg_X_split {R : Type*} [CommRing R] (a : R⟦X⟧) :
    qPochInf a (-X : R⟦X⟧) = qPochInf a (X ^ 2) * qPochInf (-a * X) (X ^ 2) := by
  have h := qPochInf_split_two a (by simp : constantCoeff (-X : R⟦X⟧) = 0)
  simpa [neg_sq, mul_neg, neg_mul] using h

/-- Theorem 5 helper (`A-help1`):
$4 A(q^2) = ((-q; q^2)_\infty + (q; q^2)_\infty)((-q^2; q^2)_\infty - (q^2; q^2)_\infty)$. -/
theorem four_mul_expand_two_ASeries_eq (R : Type*) [CommRing R] :
    4 * expand 2 (NeZero.ne 2) (ASeries R) =
      (qPochInf (-X : R⟦X⟧) (X ^ 2) + qPochInf X (X ^ 2)) *
        (qPochInf (-X ^ 2) (X ^ 2) - qPochInf (X ^ 2) (X ^ 2)) := by
  have h2 : 2 * expand 2 (NeZero.ne 2) (ASeries R) =
      PoddSeries R + rescale (-1) (PoddSeries R) := by
    ext d; rw [ASeries_eq_dissect_PoddSeries, map_add, coeff_rescale,
      show (2 : R⟦X⟧) = C 2 by simp only [map_ofNat], coeff_C_mul, PowerSeries.coeff_expand]
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hdiv : 2 ∣ k + k := ⟨k, by ring⟩
      have hev : (-1 : R) ^ (k + k) = 1 := Even.neg_one_pow ⟨k, rfl⟩
      simp only [hdiv, ↓reduceIte]
      rw [show (k + k) / 2 = k by omega, coeff_dissect, hev, one_mul, two_mul,
        add_zero, show 2 * k = k + k by omega]
    · have hndiv : ¬ 2 ∣ 2 * k + 1 := by omega
      have hodd : (-1 : R) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
      simp only [hndiv, ↓reduceIte]
      rw [mul_zero, hodd, neg_one_mul, add_neg_cancel]
  have h4 : 4 * expand 2 (NeZero.ne 2) (ASeries R) =
      2 * PoddSeries R + rescale (-1) (2 * PoddSeries R) := by
    rw [show (4 : R⟦X⟧) = 2 * 2 by ring, mul_assoc, h2, mul_add, map_mul, map_ofNat]
  rw [h4, two_mul_PoddSeries_eq R, map_sub]
  have hresc_neg : rescale (-1 : R) (qPochInf (-X : R⟦X⟧) X) = qPochInf X (-X) := by
    ext d; rw [coeff_rescale, coeff_qPochInf, coeff_qPochInf]
    have hmap : rescale (-1 : R) (∏ i ∈ Finset.range (d + 1), (1 - (-X : R⟦X⟧) * X ^ i)) =
        ∏ i ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) * (-X) ^ i) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [rescale_X]; ring
    rw [← hmap, coeff_rescale]
  have hresc_pos : rescale (-1 : R) (qPochInf (X : R⟦X⟧) X) = qPochInf (-X) (-X) := by
    ext d; rw [coeff_rescale, coeff_qPochInf, coeff_qPochInf]
    have hmap : rescale (-1 : R) (∏ i ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) * X ^ i)) =
        ∏ i ∈ Finset.range (d + 1), (1 - (-X : R⟦X⟧) * (-X) ^ i) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [rescale_X]
    rw [← hmap, coeff_rescale]
  rw [hresc_neg, hresc_pos, qPochInf_split_two (-X : R⟦X⟧) constantCoeff_X,
    qPochInf_split_two (X : R⟦X⟧) constantCoeff_X, qPochInf_neg_X_split (X : R⟦X⟧),
    qPochInf_neg_X_split (-X : R⟦X⟧)]
  rw [neg_mul, neg_neg, show (X : R⟦X⟧) * X = X ^ 2 by ring]; ring

/-- Theorem 5 helper (`A-help2`):
$(q^4; q^4)_\infty ((-q; q^2)_\infty + (q; q^2)_\infty) =
2 \sum_{m \in \mathbb{Z}} q^{8m^2 - 2m}$. -/
theorem qPochInf_four_mul_add_eq (R : Type*) [CommRing R] :
    qPochInf ((X : R⟦X⟧) ^ 4) (X ^ 4) * (qPochInf (-X) (X ^ 2) + qPochInf X (X ^ 2)) =
      2 * expand 2 (NeZero.ne 2) (octagonalTheta R) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hx1 : constantCoeff (X : R⟦X⟧) = 0 := constantCoeff_X
  have hx3 : constantCoeff ((X : R⟦X⟧) ^ 3) = 0 := by simp
  have hx4 : constantCoeff ((X : R⟦X⟧) ^ 4) = 0 := by simp
  have hnx1 : constantCoeff (-X : R⟦X⟧) = 0 := by simp
  have hnx3 : constantCoeff (-(X : R⟦X⟧) ^ 3) = 0 := by simp
  have hj1 := jacobi_triple_product hx1 hx3
  have hj2 := jacobi_triple_product hnx1 hnx3
  have hab1 : (X : R⟦X⟧) * X ^ 3 = X ^ 4 := by ring
  have hab2 : (-X : R⟦X⟧) * (-X ^ 3) = X ^ 4 := by ring
  have hprod_4 : ∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 4) ^ (n + 1)) = qPochInf (X ^ 4) (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf ((X : R⟦X⟧) ^ 4) hx4 using 2 with n
    rw [← pow_succ']
  have hprod_n1 : ∏' n : ℕ, (1 + (X : R⟦X⟧) * (X ^ 4) ^ n) = qPochInf (-X) (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf (-X : R⟦X⟧) hx4 using 2 with n; ring
  have hprod_n3 : ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * (X ^ 4) ^ n) =
      qPochInf (-X ^ 3) (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf (-X ^ 3 : R⟦X⟧) hx4 using 2 with n; ring
  have hprod_p1 : ∏' n : ℕ, (1 + (-X : R⟦X⟧) * (X ^ 4) ^ n) = qPochInf X (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf (X : R⟦X⟧) hx4 using 2 with n; ring
  have hprod_p3 : ∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 3) * (X ^ 4) ^ n) =
      qPochInf (X ^ 3) (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf ((X : R⟦X⟧) ^ 3) hx4 using 2 with n; ring
  have hs1 : qPochInf (-X : R⟦X⟧) (X ^ 4) * qPochInf (-X ^ 3) (X ^ 4) =
      qPochInf (-X) (X ^ 2) := by
    have h := qPochInf_split_two (-X : R⟦X⟧) (by simp : constantCoeff ((X : R⟦X⟧) ^ 2) = 0)
    simpa [pow_mul, neg_mul, show (X ^ 2 : R⟦X⟧) ^ 2 = X ^ 4 by ring,
      show X * (X ^ 2 : R⟦X⟧) = X ^ 3 by ring] using h.symm
  have hs2 : qPochInf (X : R⟦X⟧) (X ^ 4) * qPochInf (X ^ 3) (X ^ 4) = qPochInf X (X ^ 2) := by
    have h := qPochInf_split_two (X : R⟦X⟧) (by simp : constantCoeff ((X : R⟦X⟧) ^ 2) = 0)
    simpa [pow_mul, show (X ^ 2 : R⟦X⟧) ^ 2 = X ^ 4 by ring,
      show X * (X ^ 2 : R⟦X⟧) = X ^ 3 by ring] using h.symm
  rw [hab1, hprod_4, hprod_n1, hprod_n3, mul_assoc, hs1] at hj1
  rw [hab2, hprod_4, hprod_p1, hprod_p3, mul_assoc, hs2] at hj2
  have hsum1 : HasSum (fun k : ℤ ↦ jacobiTerm (X : R⟦X⟧) (X ^ 3) k)
      (qPochInf (X ^ 4) (X ^ 4) * qPochInf (-X) (X ^ 2)) := by
    rw [hj1]; exact (summable_jacobiTerm hx1 hx3).hasSum
  have hsum2 : HasSum (fun k : ℤ ↦ jacobiTerm (-X : R⟦X⟧) (-X ^ 3) k)
      (qPochInf (X ^ 4) (X ^ 4) * qPochInf X (X ^ 2)) := by
    rw [hj2]; exact (summable_jacobiTerm hnx1 hnx3).hasSum
  have hadd := hsum1.add hsum2
  have hjterm : ∀ k : ℤ,
      jacobiTerm (X : R⟦X⟧) (X ^ 3) k = (X : R⟦X⟧) ^ (2 * k ^ 2 - k).toNat := fun k ↦ by
    cases k with
    | ofNat n =>
      rw [jacobiTerm_ofNat, ← pow_mul, ← pow_add]
      have h1 := two_mul_tri_nat n
      have h2 := two_mul_tri_pred_nat n
      have he : n * (n + 1) / 2 + 3 * (n * (n - 1) / 2) =
          (2 * (Int.ofNat n) ^ 2 - Int.ofNat n).toNat := by
        rcases n with _ | m
        · simp
        · rw [Nat.add_sub_cancel] at h2 ⊢
          have hnn : 0 ≤ 2 * (Int.ofNat (m + 1)) ^ 2 - Int.ofNat (m + 1) := by
            change 0 ≤ 2 * ((m + 1 : ℤ) ^ 2) - (m + 1 : ℤ); nlinarith
          have hnat : (m + 1) * (m + 1 + 1) / 2 + 3 * ((m + 1) * m / 2) =
              2 * (m + 1) ^ 2 - (m + 1) :=
            Nat.eq_sub_of_add_eq (by nlinarith)
          rw [hnat]
          refine (Nat.cast_inj (R := ℤ)).mp ?_
          rw [Int.toNat_of_nonneg hnn]
          have hle : m + 1 ≤ 2 * (m + 1) ^ 2 := by nlinarith
          rw [Nat.cast_sub hle]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
      rw [he]
    | negSucc n =>
      rw [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      have h1 := two_mul_tri_nat n
      have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri_nat (n + 1)
      have he : n * (n + 1) / 2 + 3 * ((n + 1) * (n + 1 + 1) / 2) =
          (2 * (Int.negSucc n) ^ 2 - Int.negSucc n).toNat := by
        rw [Int.negSucc_eq]
        have hnn : 0 ≤ 2 * (-(n + 1 : ℤ)) ^ 2 - -(n + 1 : ℤ) := by nlinarith
        have hnat : n * (n + 1) / 2 + 3 * ((n + 1) * (n + 1 + 1) / 2) =
            2 * (n + 1) ^ 2 + (n + 1) := by
          have : (n + 1 + 1 : ℕ) = n + 2 := by omega
          rw [this]; nlinarith
        rw [hnat]
        refine (Nat.cast_inj (R := ℤ)).mp ?_
        rw [Int.toNat_of_nonneg hnn]
        push_cast; ring
      rw [he]
  have hre : HasSum (fun m : ℤ ↦ (2 : R⟦X⟧) * (X ^ 2) ^ (4 * m ^ 2 - m).toNat)
      (2 * expand 2 (NeZero.ne 2) (octagonalTheta R)) := by
    have hs := PowerSeries.hasSum_expand (hasSum_octagonalTheta R) 2 (NeZero.ne 2)
    simpa [expand_X, ← pow_mul] using hs.mul_left (2 : R⟦X⟧)
  have hsum_add : HasSum (fun k : ℤ ↦ (1 + (-1 : R⟦X⟧) ^ k.natAbs) *
      (X : R⟦X⟧) ^ (2 * k ^ 2 - k).toNat)
      (qPochInf (X ^ 4) (X ^ 4) * (qPochInf (-X) (X ^ 2) + qPochInf X (X ^ 2))) := by
    rw [mul_add]
    refine hadd.congr_fun fun k ↦ ?_
    rw [jacobiTerm_neg_neg, hjterm k]; ring
  have hequiv : HasSum (fun k : ℤ ↦
      if Even k then (2 : R⟦X⟧) * (X ^ 2) ^ (4 * (k / 2) ^ 2 - k / 2).toNat else 0)
      (qPochInf (X ^ 4) (X ^ 4) * (qPochInf (-X) (X ^ 2) + qPochInf X (X ^ 2))) := by
    refine hsum_add.congr_fun fun k ↦ ?_
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hk_ev : Even (m + m).natAbs := by
        rw [← two_mul, Int.natAbs_mul]; exact ⟨m.natAbs, by norm_num; ring⟩
      have hev_k : Even (m + m) := ⟨m, rfl⟩
      simp only [hev_k, ↓reduceIte]
      rw [Even.neg_one_pow hk_ev, one_add_one_eq_two, show (m + m) / 2 = m by omega, ← pow_mul]
      congr 2; have hnn : 0 ≤ 4 * m ^ 2 - m := oct_nonneg m
      have hnn2 : 0 ≤ 2 * (m + m) ^ 2 - (m + m) := by nlinarith
      refine (Nat.cast_inj (R := ℤ)).mp ?_; push_cast
      rw [Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hnn2]; ring
    · have hk_odd : Odd (2 * m + 1).natAbs := by
        rcases Int.natAbs_eq (2 * m + 1) with h | h <;> rw [Nat.odd_iff] <;> omega
      have hnev : ¬ Even (2 * m + 1) := fun ⟨t, ht⟩ ↦ by omega
      simp only [hnev, ↓reduceIte]
      rw [Odd.neg_one_pow hk_odd, add_neg_cancel, zero_mul]
  have hemb : HasSum (fun m : ℤ ↦ (2 : R⟦X⟧) * (X ^ 2) ^ (4 * m ^ 2 - m).toNat)
      (qPochInf (X ^ 4) (X ^ 4) * (qPochInf (-X) (X ^ 2) + qPochInf X (X ^ 2))) := by
    let g : ℤ → R⟦X⟧ := fun k ↦
      if Even k then (2 : R⟦X⟧) * (X ^ 2) ^ (4 * (k / 2) ^ 2 - k / 2).toNat else 0
    have hinj : Function.Injective (fun m : ℤ ↦ (2 : ℤ) * m) := fun a b h ↦ by dsimp at h; omega
    have hcomp : HasSum (g ∘ fun m : ℤ ↦ (2 : ℤ) * m)
        (qPochInf (X ^ 4) (X ^ 4) * (qPochInf (-X) (X ^ 2) + qPochInf X (X ^ 2))) :=
      (hinj.hasSum_iff (f := g) fun k hk ↦ by
        simp only [Set.mem_range, not_exists] at hk
        have hnev : ¬ Even k := fun ⟨m, hm⟩ ↦ hk m (by omega)
        simp only [g, hnev, ↓reduceIte]).mpr hequiv
    refine hcomp.congr_fun fun m ↦ ?_
    have hevm : Even ((2 : ℤ) * m) := ⟨m, by omega⟩
    simp only [Function.comp_apply, g, hevm, ↓reduceIte, show (2 : ℤ) * m / 2 = m by omega]
  exact hemb.unique hre

/-- Theorem 5 helper (`A-help3`):
$(-q^2; q^2)_\infty - (q^2; q^2)_\infty =
2 (-q^2; q^2)_\infty \sum_{m \ge 1} (-1)^{m-1} q^{2m^2}$. -/
theorem qPochInf_neg_sq_sub_sq_eq (R : Type*) [CommRing R] :
    qPochInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) - qPochInf (X ^ 2) (X ^ 2) =
      2 * qPochInf (-X ^ 2) (X ^ 2) * expand 2 (NeZero.ne 2) (altSquareSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hnx2 : constantCoeff (-(X : R⟦X⟧) ^ 2) = 0 := by simp
  have hx4 : constantCoeff ((X : R⟦X⟧) ^ 4) = 0 := by simp
  have hj := jacobi_triple_product hnx2 hnx2
  have hab : (-(X : R⟦X⟧) ^ 2) * (-(X : R⟦X⟧) ^ 2) = X ^ 4 := by ring
  have hprod_4 : ∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 4) ^ (n + 1)) = qPochInf (X ^ 4) (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf ((X : R⟦X⟧) ^ 4) hx4 using 2 with n
    rw [← pow_succ']
  have hprod_24 : ∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 2) * (X ^ 4) ^ n) =
      qPochInf (X ^ 2) (X ^ 4) := by
    refine HasProd.tprod_eq ?_
    convert hasProd_qPochInf ((X : R⟦X⟧) ^ 2) hx4 using 2 with n; ring
  rw [hab, hprod_4, hprod_24] at hj
  have heuler := qPochInf_neg_mul_odd (R := R) (by simp : constantCoeff ((X : R⟦X⟧) ^ 2) = 0)
  rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at heuler
  have hsplit : qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) =
      qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 4) (X ^ 4) := by
    have h := qPochInf_split_two ((X : R⟦X⟧) ^ 2) (by simp : constantCoeff ((X : R⟦X⟧) ^ 2) = 0)
    simpa [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
      show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring] using h
  have hj_lhs : qPochInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) *
      (qPochInf (X ^ 4) (X ^ 4) * qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 2) (X ^ 4)) =
      qPochInf (X ^ 2) (X ^ 2) := by
    calc qPochInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) *
          (qPochInf (X ^ 4) (X ^ 4) * qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 2) (X ^ 4))
        = (qPochInf (-X ^ 2) (X ^ 2) * qPochInf (X ^ 2) (X ^ 4)) *
            (qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 4) (X ^ 4)) := by ring
      _ = 1 * qPochInf (X ^ 2) (X ^ 2) := by rw [heuler, ← hsplit]
      _ = qPochInf (X ^ 2) (X ^ 2) := one_mul _
  have hsum_j : HasSum (fun k : ℤ ↦ (-1 : R⟦X⟧) ^ k.natAbs * (X ^ 2) ^ (k.natAbs ^ 2))
      (qPochInf (X ^ 4) (X ^ 4) * qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 2) (X ^ 4)) := by
    rw [hj]
    refine (summable_jacobiTerm hnx2 hnx2).hasSum.congr_fun fun k ↦ ?_
    rw [jacobiTerm_neg_neg]
    cases k with
    | ofNat n =>
      change (-1 : R⟦X⟧) ^ n * (X ^ 2) ^ (n ^ 2) =
        (-1) ^ n * jacobiTerm (X ^ 2) (X ^ 2) (Int.ofNat n)
      rw [jacobiTerm_ofNat, ← pow_add]
      have h1 := two_mul_tri_nat n
      have h2 := two_mul_tri_pred_nat n
      congr 2
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel] at h2 ⊢; nlinarith
    | negSucc n =>
      rw [Int.natAbs_negSucc, jacobiTerm_negSucc, ← pow_add]
      have h1 := two_mul_tri_nat n
      have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri_nat (n + 1)
      congr 2; nlinarith
  have hsum_alt : HasSum (fun m : ℕ ↦ (-1 : R⟦X⟧) ^ m * (X ^ 2) ^ ((m + 1) ^ 2))
      (expand 2 (NeZero.ne 2) (altSquareSeries R)) := by
    simpa [expand_X, ← pow_mul] using
      PowerSeries.hasSum_expand (hasSum_altSquareSeries R) 2 (NeZero.ne 2)
  have hsum_split : HasSum (fun k : ℤ ↦ (-1 : R⟦X⟧) ^ k.natAbs * (X ^ 2) ^ (k.natAbs ^ 2))
      (1 - 2 * expand 2 (NeZero.ne 2) (altSquareSeries R)) := by
    have h0 : HasSum (fun k : ℤ ↦ if k = 0 then (1 : R⟦X⟧) else 0) 1 := hasSum_ite_eq 0 1
    have hpos : HasSum (fun m : ℕ ↦ -((-1 : R⟦X⟧) ^ m * (X ^ 2) ^ ((m + 1) ^ 2)))
        (-expand 2 (NeZero.ne 2) (altSquareSeries R)) := hsum_alt.neg
    have hpos_int : HasSum (fun k : ℤ ↦ if 0 < k then (-1 : R⟦X⟧) ^ k.natAbs *
        (X ^ 2) ^ (k.natAbs ^ 2) else 0) (-expand 2 (NeZero.ne 2) (altSquareSeries R)) := by
      let gpos : ℤ → R⟦X⟧ :=
        fun k ↦ if 0 < k then (-1 : R⟦X⟧) ^ k.natAbs * (X ^ 2) ^ (k.natAbs ^ 2) else 0
      have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ) + 1) := fun a b h ↦ by dsimp at h; omega
      refine (hinj.hasSum_iff (f := gpos) fun k hk ↦ ?_).mp ?_
      · simp only [Set.mem_range, not_exists] at hk
        have hnp : ¬ (0 < k) := fun hgt ↦ hk (k - 1).toNat (by omega)
        simp only [gpos, hnp, ↓reduceIte]
      · refine hpos.congr_fun fun m ↦ ?_
        have hp : 0 < (m : ℤ) + 1 := by omega
        simp only [Function.comp_apply, gpos, hp, ↓reduceIte,
          show ((m : ℤ) + 1).natAbs = m + 1 by omega, pow_succ', neg_one_mul]
        ring
    have hneg_int : HasSum (fun k : ℤ ↦ if k < 0 then (-1 : R⟦X⟧) ^ k.natAbs *
        (X ^ 2) ^ (k.natAbs ^ 2) else 0) (-expand 2 (NeZero.ne 2) (altSquareSeries R)) := by
      let gneg : ℤ → R⟦X⟧ :=
        fun k ↦ if k < 0 then (-1 : R⟦X⟧) ^ k.natAbs * (X ^ 2) ^ (k.natAbs ^ 2) else 0
      have hinj : Function.Injective (fun m : ℕ ↦ -((m : ℤ) + 1)) :=
        fun a b h ↦ by dsimp at h; omega
      refine (hinj.hasSum_iff (f := gneg) fun k hk ↦ ?_).mp ?_
      · simp only [Set.mem_range, not_exists] at hk
        have hnn : ¬ (k < 0) := fun hlt ↦ hk (-k - 1).toNat (by omega)
        simp only [gneg, hnn, ↓reduceIte]
      · refine hpos.congr_fun fun m ↦ ?_
        have hn : -((m : ℤ) + 1) < 0 := by omega
        simp only [Function.comp_apply, gneg, hn, ↓reduceIte,
          show (-((m : ℤ) + 1)).natAbs = m + 1 by omega, pow_succ', neg_one_mul]
        ring
    have htot := (h0.add hpos_int).add hneg_int
    rw [show (1 : R⟦X⟧) + -expand 2 (NeZero.ne 2) (altSquareSeries R) +
        -expand 2 (NeZero.ne 2) (altSquareSeries R) =
      1 - 2 * expand 2 (NeZero.ne 2) (altSquareSeries R) by ring] at htot
    refine htot.congr_fun fun k ↦ ?_
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hne : k ≠ 0 := ne_of_lt hk
      have hnp : ¬ (0 < k) := not_lt.mpr (le_of_lt hk)
      simp only [hne, hnp, hk, ↓reduceIte, zero_add]
    · simp
    · have hne : k ≠ 0 := ne_of_gt hk
      have hnn : ¬ (k < 0) := not_lt.mpr (le_of_lt hk)
      simp only [hne, hk, hnn, ↓reduceIte, zero_add, add_zero]
  have hid := hsum_j.unique hsum_split
  have hmul := congrArg (qPochInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * ·) hid
  rw [hj_lhs] at hmul
  calc qPochInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) - qPochInf (X ^ 2) (X ^ 2)
      = qPochInf (-X ^ 2) (X ^ 2) -
          qPochInf (-X ^ 2) (X ^ 2) * (1 - 2 * expand 2 (NeZero.ne 2) (altSquareSeries R)) := by
          rw [← hmul]
    _ = _ := by ring

/-- Theorem 5, third identity (`A344650-A`, denominator-free form):
$(q; q)_\infty A(q) = \left(\sum_{m \in \mathbb{Z}} q^{4m^2 - m}\right)
\left(\sum_{m \ge 1} (-1)^{m-1} q^{m^2}\right)$ over any commutative ring `R`. -/
theorem qPochInf_mul_ASeries_eq (R : Type*) [CommRing R] :
    qPochInf (X : R⟦X⟧) X * ASeries R = octagonalTheta R * altSquareSeries R := by
  suffices hZ : qPochInf (X : ℤ⟦X⟧) X * ASeries ℤ = octagonalTheta ℤ * altSquareSeries ℤ by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_qPochInf, map_X, map_ASeries, map_octagonalTheta, map_altSquareSeries] using hm
  have h1 := four_mul_expand_two_ASeries_eq ℤ
  have h2 := qPochInf_four_mul_add_eq ℤ
  have h3 := qPochInf_neg_sq_sub_sq_eq ℤ
  have hsq : qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X ^ 2) (X ^ 2) =
      qPochInf (X ^ 4) (X ^ 4) := by
    have h := qPochInf_neg_sq_eq ((X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) (by simp)
    simpa [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] using h
  have hcomb : 4 * qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X ^ 2) (X ^ 2) *
        expand 2 (NeZero.ne 2) (ASeries ℤ) =
      4 * qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
        (expand 2 (NeZero.ne 2) (octagonalTheta ℤ) *
          expand 2 (NeZero.ne 2) (altSquareSeries ℤ)) := by
    calc 4 * qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X ^ 2) (X ^ 2) *
          expand 2 (NeZero.ne 2) (ASeries ℤ)
        = qPochInf (X ^ 4) (X ^ 4) * (4 * expand 2 (NeZero.ne 2) (ASeries ℤ)) := by
            rw [← hsq]; ring
      _ = (qPochInf (X ^ 4) (X ^ 4) * (qPochInf (-X) (X ^ 2) + qPochInf X (X ^ 2))) *
            (qPochInf (-X ^ 2) (X ^ 2) - qPochInf (X ^ 2) (X ^ 2)) := by
            rw [h1]; ring
      _ = (2 * expand 2 (NeZero.ne 2) (octagonalTheta ℤ)) *
            (2 * qPochInf (-X ^ 2) (X ^ 2) * expand 2 (NeZero.ne 2) (altSquareSeries ℤ)) := by
            rw [h2, h3]
      _ = _ := by ring
  have hunit : IsUnit (qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2)) := isUnit_qPochInf (by simp)
  have hcancel1 := hunit.mul_left_cancel (by
    calc qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
          (4 * qPochInf (X ^ 2) (X ^ 2) * expand 2 (NeZero.ne 2) (ASeries ℤ))
        = 4 * qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochInf (X ^ 2) (X ^ 2) *
            expand 2 (NeZero.ne 2) (ASeries ℤ) := by ring
      _ = 4 * qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
            (expand 2 (NeZero.ne 2) (octagonalTheta ℤ) *
              expand 2 (NeZero.ne 2) (altSquareSeries ℤ)) := hcomb
      _ = qPochInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
            (4 * (expand 2 (NeZero.ne 2) (octagonalTheta ℤ) *
              expand 2 (NeZero.ne 2) (altSquareSeries ℤ))) := by ring)
  have h4ne : (4 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; omega
  have hcancel4 := mul_left_cancel₀ h4ne (by
    simpa only [mul_assoc] using hcancel1)
  have hexp_poch : expand 2 (NeZero.ne 2) (qPochInf (X : ℤ⟦X⟧) X) = qPochInf (X ^ 2) (X ^ 2) := by
    rw [expand_qPochInf X constantCoeff_X]; simp
  rw [← hexp_poch, ← map_mul, ← map_mul] at hcancel4
  have hdis := congrArg (dissect 2 0) hcancel4
  rwa [dissect_expand_zero, dissect_expand_zero] at hdis

/-- Theorem 5, third identity (`A344650-A`, unit-inverse form) over any commutative ring `R`. -/
theorem ASeries_eq_mul_invOfUnit (R : Type*) [CommRing R] :
    ASeries R = octagonalTheta R * altSquareSeries R * invOfUnit (qPochInf (X : R⟦X⟧) X) 1 := by
  rw [← qPochInf_mul_ASeries_eq R, mul_comm (qPochInf (X : R⟦X⟧) X), mul_assoc,
    mul_invOfUnit _ 1 (by simp), mul_one]

/-- Theorem 5, third identity (`A344650-A`, field quotient form) over any field `K`. -/
theorem ASeries_eq_div (K : Type*) [Field K] :
    ASeries K = octagonalTheta K * altSquareSeries K * (qPochInf (X : K⟦X⟧) X)⁻¹ := by
  have hcc : constantCoeff (qPochInf (X : K⟦X⟧) X) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm, qPochInf_mul_ASeries_eq]

end PoddAndA344650

end Papers.arxiv_2606_30208
