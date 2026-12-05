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
public import Papers.arxiv_2602_19989.GreedyWalk
public import Papers.arxiv_2602_19989.Ordering

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Zero-Block (`s = 0`) Ordering of Positive and Negative Parts in $\mathbb{Z}_k$

Constructs a partial-sum sequencing of `P ∪ N` in `ZMod k` in the `s = 0` structural regime (no
dissociated blocks `D_j`) when `P ⊆ (0, k / (4|P ∪ N|))` and `N ⊆ (-k / (4|P ∪ N|), 0)`:

1. Lifts `P` and `-N` to positive integer sets `A, B : Finset ℤ` with bounded total sums
   `< k / 4`.
2. Builds a bounded-sum sequencing `c` of `A ∪ (-B)` in `ℤ` (`zero_delta_int_sequencing`) via
   `coupled_leapfrog_ordered_of_pair_avoid` after prepending an avoided positive element `p₀`.
3. Projects `c` modulo `k` without wraparound (`ordering_P_N_zero`).

## Main declarations

* `Papers.arxiv_2602_19989.ordering_P_N_zero`: sequenceability of `P ∪ N` in `ZMod k` in the
  `s = 0` regime without dissociated blocks.

## Source correspondence

* Section 2.1 (`\label{prop:structure}`, `s = 0` case) and Section 2.3/3 of
  `new.tex`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Integer Partial-Sum and Projection Helpers -/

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

private lemma partialSum_neg_seq {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G)
    (i : Fin k) : partialSum (fun t ↦ -(a t)) i = -(partialSum a i) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => rw [partialSum_fin_zero' _ hi, partialSum_fin_zero' a hi]
  | succ u ih =>
    rw [partialSum_fin_succ' _ u hi, ih (Nat.lt_of_succ_lt hi),
      partialSum_fin_succ' a u hi, neg_add]

private lemma partialSum_last_eq_sum {G : Type*} [AddCommGroup G] {m : ℕ} (a : Fin m → G)
    (hm : 0 < m) : partialSum a ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ∑ i : Fin m, a i := by
  rw [partialSum_eq_sum_filter]
  congr 1
  ext ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  omega

private lemma partialSum_pos_bounds {m : ℕ} (a : Fin m → ℤ) (ha : ∀ i : Fin m, 0 < a i)
    (t : Fin m) :
    0 < partialSum a t ∧ partialSum a t ≤ ∑ i : Fin m, a i ∧
      (t.1 + 1 < m → partialSum a t < ∑ i : Fin m, a i) := by
  rw [partialSum_eq_sum_filter]
  have hpos : 0 < ∑ k ∈ Finset.univ.filter (· ≤ t), a k :=
    Finset.sum_pos (fun k _ ↦ ha k) ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩⟩
  have hdisj : Disjoint (Finset.univ.filter (· ≤ t)) (Finset.univ.filter (fun k : Fin m ↦ t < k)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦
      absurd (lt_of_lt_of_le (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2) (lt_irrefl _)
  have hunion : Finset.univ.filter (· ≤ t) ∪ Finset.univ.filter (fun k : Fin m ↦ t < k) =
      Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt k t
  have hsplit : ∑ i : Fin m, a i =
      (∑ k ∈ Finset.univ.filter (· ≤ t), a k) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t < k), a k := by
    rw [← Finset.sum_union hdisj, hunion]
  have htail_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t < k), a k :=
    Finset.sum_nonneg fun k _ ↦ (ha k).le
  refine ⟨hpos, by omega, fun ht ↦ ?_⟩
  have htail_pos : 0 < ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t < k), a k :=
    Finset.sum_pos (fun k _ ↦ ha k)
      ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def]; omega⟩⟩
  omega

private lemma partialSum_strictMono_of_pos {m : ℕ} (a : Fin m → ℤ) (ha : ∀ i : Fin m, 0 < a i) :
    StrictMono (partialSum a) := by
  intro i j hij
  have hsub := partialSum_sub_partialSum_eq a hij.le
  have hpos : 0 < ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k ∧ k ≤ j), a k :=
    Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩⟩
  omega

private lemma valMinAbs_injective (k : ℕ) :
    Function.Injective (ZMod.valMinAbs : ZMod k → ℤ) := by
  intro x y h
  rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs y, h]

private lemma intCast_zmod_eq_zero_of_lt {k : ℕ} {z : ℤ}
    (hlo : -(k : ℝ) < (z : ℝ)) (hhi : (z : ℝ) < (k : ℝ)) :
    (z : ZMod k) = 0 ↔ z = 0 := by
  have hlo' : -(k : ℤ) < z := by exact_mod_cast hlo
  have hhi' : z < (k : ℤ) := by exact_mod_cast hhi
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun hd ↦ Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨hlo', hhi'⟩),
    fun h ↦ h ▸ dvd_zero _⟩

private lemma intCast_zmod_eq_iff_of_bounds {k : ℕ} {z₁ z₂ : ℤ}
    (h1_lo : -(k : ℝ) / 2 < (z₁ : ℝ)) (h1_hi : (z₁ : ℝ) < (k : ℝ) / 2)
    (h2_lo : -(k : ℝ) / 2 < (z₂ : ℝ)) (h2_hi : (z₂ : ℝ) < (k : ℝ) / 2) :
    (z₁ : ZMod k) = (z₂ : ZMod k) ↔ z₁ = z₂ := by
  have hlo : -(k : ℝ) < ((z₁ - z₂ : ℤ) : ℝ) := by push_cast; linarith
  have hhi : ((z₁ - z₂ : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
  have hsub : ((z₁ - z₂ : ℤ) : ZMod k) = 0 ↔ z₁ - z₂ = 0 :=
    intCast_zmod_eq_zero_of_lt hlo hhi
  push_cast at hsub
  rw [sub_eq_zero, sub_eq_zero] at hsub
  exact hsub

private lemma sum_pos_lt_quarter {k M : ℕ} (_hk : 2 ≤ k) {A : Finset ℤ} (hAM : #A ≤ M)
    (hA : ∀ x ∈ A, 0 < x ∧ (x : ℝ) < (k : ℝ) / (4 * (M : ℝ))) :
    0 ≤ ∑ x ∈ A, x ∧ ((∑ x ∈ A, x : ℤ) : ℝ) < (k : ℝ) / 4 := by
  refine ⟨Finset.sum_nonneg fun x hx ↦ (hA x hx).1.le, ?_⟩
  by_cases hAne : A.Nonempty
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hAne.card_pos hAM)
    have hAM_real : (#A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hAM
    calc
      ((∑ x ∈ A, x : ℤ) : ℝ) = ∑ x ∈ A, (x : ℝ) := by push_cast; rfl
      _ < ∑ _x ∈ A, (k : ℝ) / (4 * (M : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hAne fun x hx ↦ (hA x hx).2
      _ = (#A : ℝ) * ((k : ℝ) / (4 * (M : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((k : ℝ) / (4 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hAM_real (by positivity)
      _ = (k : ℝ) / 4 := by field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.sum_empty, Int.cast_zero]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity

private lemma isOrdering_intCast_of_bounds {k : ℕ} {S : Finset (ZMod k)} {A : Finset ℤ}
    (hA_bounds : ∀ x ∈ A, -(k : ℝ) / 2 < (x : ℝ) ∧ (x : ℝ) < (k : ℝ) / 2)
    (hA_mem : ∀ x ∈ A, (x : ZMod k) ∈ S)
    {seq : Fin #A → ℤ} (hseq : A.IsOrdering seq) (hcard : #A = #S) :
    S.IsOrdering (fun i : Fin #S ↦ ((seq (Fin.cast hcard.symm i) : ℤ) : ZMod k)) := by
  refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i ↦ hA_mem _ (hseq.2 _)⟩
  have hb₁ := hA_bounds _ (hseq.2 (Fin.cast hcard.symm i₁))
  have hb₂ := hA_bounds _ (hseq.2 (Fin.cast hcard.symm i₂))
  have hz := (intCast_zmod_eq_iff_of_bounds hb₁.1 hb₁.2 hb₂.1 hb₂.2).mp hEq
  exact Fin.cast_injective hcard.symm (hseq.1 hz)

private lemma partialSum_intCast_zmod {k r : ℕ} (b : Fin r → ℤ) (i : Fin r) :
    partialSum (fun t ↦ (b t : ZMod k)) i = ((partialSum b i : ℤ) : ZMod k) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => rw [partialSum_fin_zero' _ hi, partialSum_fin_zero' b hi]
  | succ u ih =>
    rw [partialSum_fin_succ' _ u hi, ih (Nat.lt_of_succ_lt hi), partialSum_fin_succ' b u hi,
      Int.cast_add]

private lemma partialSum_rev_last {G : Type*} [AddCommGroup G] {r : ℕ} (q : Fin r → G)
    (hr : 0 < r) :
    partialSum (q ∘ Fin.rev) ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = ∑ i : Fin r, q i := by
  rw [partialSum_last_eq_sum _ hr]
  exact Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun _ ↦ rfl

private lemma partialSum_rev_lt {G : Type*} [AddCommGroup G] {r : ℕ} (q : Fin r → G)
    {k : Fin r} (hk : k.1 + 1 < r) :
    partialSum (q ∘ Fin.rev) k =
      (∑ i : Fin r, q i) - partialSum q ⟨r - 2 - k.1, by omega⟩ := by
  let u : Fin r := ⟨r - 2 - k.1, by omega⟩
  rw [partialSum_eq_sum_filter, partialSum_eq_sum_filter]
  have hrev_sum : ∑ i ∈ Finset.univ.filter (· ≤ k), q i.rev =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ u < j), q j := by
    refine Finset.sum_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def,
        Fin.val_rev, u] at hi ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, u] at hj
      refine ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
      simp only [Fin.le_def, Fin.val_rev]
      omega
  have hdisj : Disjoint (Finset.univ.filter (· ≤ u))
      (Finset.univ.filter (fun j : Fin r ↦ u < j)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      absurd (lt_of_lt_of_le (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2) (lt_irrefl _)
  have hunion : Finset.univ.filter (· ≤ u) ∪ Finset.univ.filter (fun j : Fin r ↦ u < j) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt j u
  have hsplit : ∑ j : Fin r, q j =
      (∑ j ∈ Finset.univ.filter (· ≤ u), q j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ u < j), q j := by
    rw [← Finset.sum_union hdisj, hunion]
  simp only [Function.comp_apply]
  rw [hrev_sum, hsplit]
  abel

/-! ### 2. Zero-Block Sequencing in `ℤ` and `ZMod k` (`ordering_P_N_zero`) -/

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

private lemma zero_delta_int_sequencing_le (A B : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y)
    (hle : ∑ x ∈ A, x ≤ ∑ y ∈ B, y) :
    ∃ c : Fin #(A ∪ B.image (-·)) → ℤ,
      (A ∪ B.image (-·)).IsSequencing c ∧
      ∀ i : Fin #(A ∪ B.image (-·)),
        -(∑ y ∈ B, y) ≤ partialSum c i ∧ partialSum c i ≤ ∑ x ∈ A, x := by
  have hdisj : Disjoint A (B.image (-·)) := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_image.mp hzB with ⟨y, hy, rfl⟩
    have := hA (-y) hzA
    have := hB y hy
    omega
  have hcard_union : #(A ∪ B.image (-·)) = #A + #B := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective B neg_injective]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · obtain ⟨q, hq_ord⟩ := B.exists_isOrdering
    have hcard_eq : #(∅ ∪ B.image (-·)) = #B := by
      simp [Finset.card_image_of_injective B neg_injective]
    let c : Fin #(∅ ∪ B.image (-·)) → ℤ := fun j ↦ -(q (Fin.cast hcard_eq j))
    have hc_ord : (∅ ∪ B.image (-·)).IsOrdering c := by
      refine ⟨fun j₁ j₂ hEq ↦ Fin.cast_injective hcard_eq (hq_ord.1 (neg_inj.mp hEq)), fun j ↦ ?_⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hq_ord.2 _))
    have hq_pos : ∀ s : Fin #B, 0 < q s := fun s ↦ hB _ (hq_ord.2 s)
    have hps_eq : ∀ j : Fin #(∅ ∪ B.image (-·)),
        partialSum c j = -(partialSum q (Fin.cast hcard_eq j)) := by
      intro j
      have hc_eq : c = fun t ↦ -((q ∘ Fin.cast hcard_eq) t) := rfl
      rw [hc_eq, partialSum_neg_seq, partialSum_fin_cast]
    refine ⟨c, ⟨hc_ord, fun j₁ j₂ hEq ↦ ?_, fun j _ h0 ↦ ?_⟩, fun j ↦ ?_⟩
    · rw [hps_eq j₁, hps_eq j₂] at hEq
      exact Fin.cast_injective hcard_eq
        ((partialSum_strictMono_of_pos q hq_pos).injective (neg_inj.mp hEq))
    · rw [hps_eq j] at h0
      have hpos := (partialSum_pos_bounds q hq_pos (Fin.cast hcard_eq j)).1
      omega
    · rw [hps_eq j]
      have hpb := partialSum_pos_bounds q hq_pos (Fin.cast hcard_eq j)
      rw [hq_ord.sum_eq] at hpb
      simp only [Finset.sum_empty]
      omega
  · have hp₀_ex : ∃ p₀ ∈ A, ∀ q₁ q₂ : ℤ,
        B = {q₁, q₂} → q₁ < q₂ → q₂ = ∑ x ∈ A, x → (A.erase p₀).Nonempty → p₀ ≠ q₁ := by
      by_cases hsub : A ⊆ B
      · refine ⟨A.max' hAne, A.max'_mem hAne, fun q₁ q₂ hB_eq hq hq2 hA'_ne hEq ↦ ?_⟩
        obtain ⟨x, hx⟩ := hA'_ne
        have hxA : x ∈ A := Finset.mem_of_mem_erase hx
        have hx_ne : x ≠ A.max' hAne := Finset.ne_of_mem_erase hx
        have hxB : x ∈ ({q₁, q₂} : Finset ℤ) := hB_eq ▸ hsub hxA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with rfl | rfl
        · exact hx_ne hEq.symm
        · have hsum_split : ∑ z ∈ A, z = A.max' hAne + ∑ z ∈ A.erase (A.max' hAne), z :=
            (Finset.add_sum_erase A (fun z ↦ z) (A.max'_mem hAne)).symm
          have hx_le : x ≤ ∑ z ∈ A.erase (A.max' hAne), z :=
            Finset.single_le_sum (fun z hz ↦ (hA z (Finset.mem_of_mem_erase hz)).le) hx
          have hmax_pos : 0 < A.max' hAne := hA _ (A.max'_mem hAne)
          omega
      · obtain ⟨p₀, hp₀A, hp₀B⟩ := Finset.not_subset.mp hsub
        refine ⟨p₀, hp₀A, fun q₁ q₂ hB_eq _ _ _ hEq ↦ ?_⟩
        have hq1B : q₁ ∈ B := hB_eq ▸ Finset.mem_insert_self q₁ {q₂}
        exact hp₀B (hEq ▸ hq1B)
    obtain ⟨p₀, hp₀A, hp₀_avoid⟩ := hp₀_ex
    let A' := A.erase p₀
    have hcardA : #A' + 1 = #A := by
      rw [Finset.card_erase_of_mem hp₀A]
      exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr hAne)
    have hsum_A : p₀ + ∑ x ∈ A', x = ∑ x ∈ A, x := Finset.add_sum_erase A (fun x ↦ x) hp₀A
    obtain ⟨seqA', seqB, hA'_ord, hB_ord, _hbA, _hbB, h1, _h2, h3, h4⟩ :=
      coupled_leapfrog_ordered_of_pair_avoid A' B
        (fun x hx ↦ hA x (Finset.mem_of_mem_erase hx)) hB p₀ 0
        (hA p₀ hp₀A).ne'
        (fun q₁ q₂ _ _ _ hlt ↦ by have := hA p₀ hp₀A; omega)
        (fun q₁ q₂ hB_eq hq hq2 _ hA'_ne hne ↦ by
          rw [hsum_A, sub_zero] at hq2
          rw [zero_add] at hne
          exact hp₀_avoid q₁ q₂ hB_eq hq hq2 hA'_ne hne)
        (fun _ ↦ by
          have := hA p₀ hp₀A
          have := Finset.single_le_sum (fun x hx ↦ (hA x hx).le) hp₀A
          omega)
        (by rw [hsum_A, zero_add]; exact hle)
        (fun _ : Fin 0 ↦ ∅) (fun _ : Fin 0 ↦ ∅)
    let p : Fin #A → ℤ := prependSeq p₀ seqA' ∘ Fin.cast hcardA.symm
    have hp_ord : A.IsOrdering p := prependSeq_isOrdering hp₀A hA'_ord hcardA
    have hp_pos : ∀ r : Fin #A, 0 < p r := fun r ↦ hA _ (hp_ord.2 r)
    have hq_pos : ∀ s : Fin #B, 0 < seqB s := fun s ↦ hB _ (hB_ord.2 s)
    let W : Fin (#A + #B) → ℤ := appendSeq (p ∘ Fin.rev) (fun j ↦ -seqB j)
    have hW_ord : (A ∪ B.image (-·)).IsOrdering (W ∘ Fin.cast hcard_union) := by
      refine ⟨fun i₁ i₂ hEq ↦ Fin.cast_injective hcard_union ?_, fun i ↦ ?_⟩
      · set idx₁ := Fin.cast hcard_union i₁
        set idx₂ := Fin.cast hcard_union i₂
        change W idx₁ = W idx₂ at hEq
        by_cases h1_lt : idx₁.1 < #A <;> by_cases h2_lt : idx₂.1 < #A
        · have h1_eq : idx₁ = (⟨idx₁.1, h1_lt⟩ : Fin #A).castAdd #B := rfl
          have h2_eq : idx₂ = (⟨idx₂.1, h2_lt⟩ : Fin #A).castAdd #B := rfl
          dsimp only [W] at hEq
          rw [h1_eq, h2_eq, appendSeq_castAdd, appendSeq_castAdd] at hEq
          have hr : (⟨idx₁.1, h1_lt⟩ : Fin #A) = ⟨idx₂.1, h2_lt⟩ :=
            Fin.rev_injective (hp_ord.1 hEq)
          exact Fin.ext (congrArg (Fin.val : Fin #A → ℕ) hr)
        · have h1_eq : idx₁ = (⟨idx₁.1, h1_lt⟩ : Fin #A).castAdd #B := rfl
          have h2_eq : idx₂ = (⟨idx₂.1 - #A, by omega⟩ : Fin #B).natAdd #A :=
            Fin.ext (by simp; omega)
          dsimp only [W] at hEq
          rw [h1_eq, h2_eq, appendSeq_castAdd, appendSeq_natAdd] at hEq
          have hm1 : (p ∘ Fin.rev) ⟨idx₁.1, h1_lt⟩ ∈ A := hp_ord.2 _
          have hm2 : -seqB ⟨idx₂.1 - #A, by omega⟩ ∈ B.image (-·) :=
            Finset.mem_image_of_mem _ (hB_ord.2 _)
          exact absurd (hEq ▸ hm1) (Finset.disjoint_left.mp hdisj |>.mt (fun h ↦ h hm2))
        · have h1_eq : idx₁ = (⟨idx₁.1 - #A, by omega⟩ : Fin #B).natAdd #A :=
            Fin.ext (by simp; omega)
          have h2_eq : idx₂ = (⟨idx₂.1, h2_lt⟩ : Fin #A).castAdd #B := rfl
          dsimp only [W] at hEq
          rw [h1_eq, h2_eq, appendSeq_natAdd, appendSeq_castAdd] at hEq
          have hm1 : -seqB ⟨idx₁.1 - #A, by omega⟩ ∈ B.image (-·) :=
            Finset.mem_image_of_mem _ (hB_ord.2 _)
          have hm2 : (p ∘ Fin.rev) ⟨idx₂.1, h2_lt⟩ ∈ A := hp_ord.2 _
          exact absurd (hEq.symm ▸ hm2) (Finset.disjoint_left.mp hdisj |>.mt (fun h ↦ h hm1))
        · have h1_eq : idx₁ = (⟨idx₁.1 - #A, by omega⟩ : Fin #B).natAdd #A :=
            Fin.ext (by simp; omega)
          have h2_eq : idx₂ = (⟨idx₂.1 - #A, by omega⟩ : Fin #B).natAdd #A :=
            Fin.ext (by simp; omega)
          dsimp only [W] at hEq
          rw [h1_eq, h2_eq, appendSeq_natAdd, appendSeq_natAdd] at hEq
          have hs : (⟨idx₁.1 - #A, by omega⟩ : Fin #B) = ⟨idx₂.1 - #A, by omega⟩ :=
            hB_ord.1 (neg_inj.mp hEq)
          have hval : idx₁.1 - #A = idx₂.1 - #A := Fin.ext_iff.mp hs
          exact Fin.ext (by omega)
      · set idx := Fin.cast hcard_union i
        change W idx ∈ A ∪ B.image (-·)
        dsimp only [W]
        by_cases hlt : idx.1 < #A
        · have h_eq : idx = (⟨idx.1, hlt⟩ : Fin #A).castAdd #B := rfl
          rw [h_eq, appendSeq_castAdd]
          exact Finset.mem_union_left _ (hp_ord.2 _)
        · have h_eq : idx = (⟨idx.1 - #A, by omega⟩ : Fin #B).natAdd #A :=
            Fin.ext (by simp; omega)
          rw [h_eq, appendSeq_natAdd]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hB_ord.2 _))
    have hW_left_lt : ∀ (i : ℕ) (hi : i + 1 < #A),
        partialSum W ((⟨i, by omega⟩ : Fin #A).castAdd #B) =
          (∑ x ∈ A, x) - partialSum p ⟨#A - 2 - i, by omega⟩ := by
      intro i hi
      rw [partialSum_appendSeq_left, partialSum_rev_lt p hi, hp_ord.sum_eq]
    have hW_left_last :
        partialSum W ((⟨#A - 1, Nat.sub_lt hAne.card_pos zero_lt_one⟩ : Fin #A).castAdd #B) =
          ∑ x ∈ A, x := by
      rw [partialSum_appendSeq_left, partialSum_rev_last p hAne.card_pos, hp_ord.sum_eq]
    have hW_right : ∀ j : Fin #B,
        partialSum W (j.natAdd #A) = (∑ x ∈ A, x) - partialSum seqB j := by
      intro j
      rw [partialSum_appendSeq_right_of_pos _ _ hAne.card_pos,
        partialSum_rev_last p hAne.card_pos, hp_ord.sum_eq, partialSum_neg_seq, sub_eq_add_neg]
    have hW_ne_of_lt : ∀ i₁ i₂ : Fin (#A + #B),
        i₁.1 < i₂.1 → partialSum W i₁ ≠ partialSum W i₂ := by
      intro i₁ i₂ hlt
      by_cases h1_lt : i₁.1 < #A
      · by_cases h2_lt : i₂.1 < #A
        · have h1_eq : i₁ = (⟨i₁.1, h1_lt⟩ : Fin #A).castAdd #B := rfl
          have h2_eq : i₂ = (⟨i₂.1, h2_lt⟩ : Fin #A).castAdd #B := rfl
          have hi1_lt : i₁.1 + 1 < #A := by omega
          rw [h1_eq, h2_eq, hW_left_lt i₁.1 hi1_lt]
          by_cases h2_lt' : i₂.1 + 1 < #A
          · rw [hW_left_lt i₂.1 h2_lt']
            have hidx : (⟨#A - 2 - i₂.1, by omega⟩ : Fin #A) < ⟨#A - 2 - i₁.1, by omega⟩ := by
              simp [Fin.lt_def]; omega
            have hps := partialSum_strictMono_of_pos p hp_pos hidx
            omega
          · have h2_last : (⟨i₂.1, h2_lt⟩ : Fin #A) =
                ⟨#A - 1, Nat.sub_lt hAne.card_pos zero_lt_one⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [h2_last, hW_left_last]
            have hpos := (partialSum_pos_bounds p hp_pos ⟨#A - 2 - i₁.1, by omega⟩).1
            omega
        · let j : Fin #B := ⟨i₂.1 - #A, by omega⟩
          have h2_eq : i₂ = j.natAdd #A := Fin.ext (by simp [j]; omega)
          rw [h2_eq, hW_right j]
          by_cases h1_lt' : i₁.1 + 1 < #A
          · have h1_eq : i₁ = (⟨i₁.1, h1_lt⟩ : Fin #A).castAdd #B := rfl
            rw [h1_eq, hW_left_lt i₁.1 h1_lt']
            set t_val := #A - 2 - i₁.1
            rcases Nat.eq_zero_or_pos t_val with ht0 | ht_pos
            · have ht_eq : (⟨t_val, by omega⟩ : Fin #A) = ⟨0, hAne.card_pos⟩ := Fin.ext ht0
              rw [ht_eq]
              change (∑ x ∈ A, x) - partialSum (prependSeq p₀ seqA' ∘ Fin.cast hcardA.symm)
                ⟨0, hAne.card_pos⟩ ≠ (∑ x ∈ A, x) - partialSum seqB j
              rw [partialSum_prependSeq_cast_zero p₀ hcardA seqA' hAne.card_pos]
              have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
              have := h3 j (Or.inl hA'_ne)
              omega
            · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
              have ht_eq : (⟨t_val, by omega⟩ : Fin #A) = ⟨k + 1, by omega⟩ := Fin.ext hk_eq
              rw [ht_eq]
              change (∑ x ∈ A, x) - partialSum (prependSeq p₀ seqA' ∘ Fin.cast hcardA.symm)
                ⟨k + 1, by omega⟩ ≠ (∑ x ∈ A, x) - partialSum seqB j
              rw [partialSum_prependSeq_cast_succ p₀ hcardA seqA' k (by omega)]
              have hk_lt : (⟨k, by omega⟩ : Fin #A').1 + 1 < #A' := by dsimp only; omega
              have := h1 ⟨k, by omega⟩ j hk_lt
              omega
          · have h1_eq : i₁ =
                (⟨#A - 1, Nat.sub_lt hAne.card_pos zero_lt_one⟩ : Fin #A).castAdd #B :=
              Fin.ext (by simp; omega)
            rw [h1_eq, hW_left_last]
            have hpos := (partialSum_pos_bounds seqB hq_pos j).1
            omega
      · let j₁ : Fin #B := ⟨i₁.1 - #A, by omega⟩
        let j₂ : Fin #B := ⟨i₂.1 - #A, by omega⟩
        have h1_eq : i₁ = j₁.natAdd #A := Fin.ext (by simp [j₁]; omega)
        have h2_eq : i₂ = j₂.natAdd #A := Fin.ext (by simp [j₂]; omega)
        rw [h1_eq, h2_eq, hW_right j₁, hW_right j₂]
        have hj_lt : j₁ < j₂ := by simp [Fin.lt_def, j₁, j₂]; omega
        have hps := partialSum_strictMono_of_pos seqB hq_pos hj_lt
        omega
    have hW_seq : IsPartialSumSequencing W := by
      refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩
      · rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
        · exact absurd hEq (hW_ne_of_lt i₁ i₂ hlt)
        · exact Fin.ext heq
        · exact absurd hEq.symm (hW_ne_of_lt i₂ i₁ hgt)
      · by_cases hi_lt : i.1 < #A
        · by_cases hi_lt' : i.1 + 1 < #A
          · have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin #A).castAdd #B := rfl
            rw [hi_eq, hW_left_lt i.1 hi_lt', ← hp_ord.sum_eq]
            have hlt_sum := (partialSum_pos_bounds p hp_pos ⟨#A - 2 - i.1, by omega⟩).2.2
              (by dsimp only; omega)
            omega
          · have hi_eq : i =
                (⟨#A - 1, Nat.sub_lt hAne.card_pos zero_lt_one⟩ : Fin #A).castAdd #B :=
              Fin.ext (by simp; omega)
            rw [hi_eq, hW_left_last]
            have hpos : 0 < ∑ x ∈ A, x := Finset.sum_pos hA hAne
            omega
        · let j : Fin #B := ⟨i.1 - #A, by omega⟩
          have hi_eq : i = j.natAdd #A := Fin.ext (by simp [j]; omega)
          rw [hi_eq, hW_right j, ← hsum_A]
          have := h4 j (by simp [j]; omega)
          omega
    refine ⟨W ∘ Fin.cast hcard_union, ⟨hW_ord, fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [partialSum_fin_cast, partialSum_fin_cast] at hEq
      exact Fin.cast_injective hcard_union (hW_seq.1 hEq)
    · rw [partialSum_fin_cast]
      have hi' : (Fin.cast hcard_union i).1 + 1 < #A + #B := by simp only [Fin.val_cast]; omega
      exact hW_seq.2 (Fin.cast hcard_union i) hi'
    · rw [partialSum_fin_cast]
      set idx := Fin.cast hcard_union i
      have hA_pos : 0 < ∑ x ∈ A, x := Finset.sum_pos hA hAne
      have hB_nn : 0 ≤ ∑ y ∈ B, y := Finset.sum_nonneg fun y hy ↦ (hB y hy).le
      by_cases hlt : idx.1 < #A
      · by_cases hlt' : idx.1 + 1 < #A
        · have h_eq : idx = (⟨idx.1, hlt⟩ : Fin #A).castAdd #B := rfl
          rw [h_eq, hW_left_lt idx.1 hlt', ← hp_ord.sum_eq]
          have hpb := partialSum_pos_bounds p hp_pos ⟨#A - 2 - idx.1, by omega⟩
          omega
        · have h_eq : idx =
              (⟨#A - 1, Nat.sub_lt hAne.card_pos zero_lt_one⟩ : Fin #A).castAdd #B :=
            Fin.ext (by simp; omega)
          rw [h_eq, hW_left_last]
          omega
      · let j : Fin #B := ⟨idx.1 - #A, by omega⟩
        have h_eq : idx = j.natAdd #A := Fin.ext (by simp [j]; omega)
        rw [h_eq, hW_right j]
        have hpb := partialSum_pos_bounds seqB hq_pos j
        rw [hB_ord.sum_eq] at hpb
        omega

private lemma zero_delta_int_sequencing (A B : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y) :
    ∃ c : Fin #(A ∪ B.image (-·)) → ℤ,
      (A ∪ B.image (-·)).IsSequencing c ∧
      ∀ i : Fin #(A ∪ B.image (-·)),
        -(∑ y ∈ B, y) ≤ partialSum c i ∧ partialSum c i ≤ ∑ x ∈ A, x := by
  by_cases hle : ∑ x ∈ A, x ≤ ∑ y ∈ B, y
  · exact zero_delta_int_sequencing_le A B hA hB hle
  · obtain ⟨c', hc'_seq, hc'_bounds⟩ :=
      zero_delta_int_sequencing_le B A hB hA (by omega)
    have himg_eq : (B ∪ A.image (-·)).image (-·) = A ∪ B.image (-·) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨w, hw | ⟨x, hx, rfl⟩, rfl⟩
        · exact Or.inr ⟨w, hw, rfl⟩
        · exact Or.inl (by simpa using hx)
      · rintro (hz | ⟨y, hy, rfl⟩)
        · exact ⟨-z, Or.inr ⟨z, hz, rfl⟩, neg_neg z⟩
        · exact ⟨y, Or.inl hy, rfl⟩
    have hcard_eq : #(B ∪ A.image (-·)) = #(A ∪ B.image (-·)) := by
      rw [← himg_eq, Finset.card_image_of_injective _ neg_injective]
    let c : Fin #(A ∪ B.image (-·)) → ℤ := fun i ↦ -(c' (Fin.cast hcard_eq.symm i))
    have hc_ord : (A ∪ B.image (-·)).IsOrdering c := by
      refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i ↦ ?_⟩
      · exact Fin.cast_injective hcard_eq.symm (hc'_seq.1.1 (neg_inj.mp hEq))
      · rw [← himg_eq]
        exact Finset.mem_image_of_mem _ (hc'_seq.1.2 _)
    have hps_eq : ∀ i : Fin #(A ∪ B.image (-·)),
        partialSum c i = -(partialSum c' (Fin.cast hcard_eq.symm i)) := by
      intro i
      have hc_eq : c = fun t ↦ -((c' ∘ Fin.cast hcard_eq.symm) t) := rfl
      rw [hc_eq, partialSum_neg_seq, partialSum_fin_cast]
    refine ⟨c, ⟨hc_ord, fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [hps_eq i₁, hps_eq i₂] at hEq
      exact Fin.cast_injective hcard_eq.symm (hc'_seq.2.1 (neg_inj.mp hEq))
    · rw [hps_eq i]
      have hi' : (Fin.cast hcard_eq.symm i).1 + 1 < #(B ∪ A.image (-·)) := by
        simp only [Fin.val_cast]
        omega
      have hne := hc'_seq.2.2 (Fin.cast hcard_eq.symm i) hi'
      omega
    · rw [hps_eq i]
      have hb := hc'_bounds (Fin.cast hcard_eq.symm i)
      omega

/-- **Zero-Block (`s = 0`) Sequenceability Theorem**: given `k ≥ 2` and subsets
`P, N : Finset (ZMod k)` with `P ⊆ (0, k / (4|P ∪ N|))` and `N ⊆ (-k / (4|P ∪ N|), 0)`, `P ∪ N`
is partial-sum sequenceable. -/
theorem ordering_P_N_zero {k : ℕ} (hk : 2 ≤ k) (P N : Finset (ZMod k))
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0) :
    (P ∪ N).IsSequenceable := by
  by_cases hne : (P ∪ N).Nonempty
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let A : Finset ℤ := P.image ZMod.valMinAbs
    let B : Finset ℤ := N.image (fun y ↦ -y.valMinAbs)
    have hA_prop : ∀ x ∈ A, 0 < x ∧ (x : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      exact hP z hz
    have hB_prop : ∀ y ∈ B, 0 < y ∧ (y : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      have hw_prop := hN w hw
      exact ⟨by omega, by push_cast; linarith⟩
    have hcardA : #A = #P := Finset.card_image_of_injective P (valMinAbs_injective k)
    have hcardB : #B = #N := Finset.card_image_of_injective N
      (fun y₁ y₂ h ↦ valMinAbs_injective k (neg_inj.mp h))
    have hA_sum := sum_pos_lt_quarter hk
      (hcardA.symm ▸ Finset.card_le_card Finset.subset_union_left) hA_prop
    have hB_sum := sum_pos_lt_quarter hk
      (hcardB.symm ▸ Finset.card_le_card Finset.subset_union_right) hB_prop
    have himg_eq : (P ∪ N).image ZMod.valMinAbs = A ∪ B.image (-·) := by
      ext z
      simp only [A, B, Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨w, hw | hw, rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨-w.valMinAbs, ⟨w, hw, rfl⟩, neg_neg _⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨y, ⟨w, hw, rfl⟩, rfl⟩)
        · exact ⟨w, Or.inl hw, rfl⟩
        · exact ⟨w, Or.inr hw, (neg_neg w.valMinAbs).symm⟩
    have hcard_eq : #(A ∪ B.image (-·)) = #(P ∪ N) := by
      rw [← himg_eq, Finset.card_image_of_injective _ (valMinAbs_injective k)]
    obtain ⟨c, hc_seq, hc_bounds⟩ :=
      zero_delta_int_sequencing A B (fun x hx ↦ (hA_prop x hx).1) (fun y hy ↦ (hB_prop y hy).1)
    let seq : Fin #(P ∪ N) → ZMod k := fun i ↦ (c (Fin.cast hcard_eq.symm i) : ZMod k)
    have hc_half : ∀ z ∈ A ∪ B.image (-·), -(k : ℝ) / 2 < (z : ℝ) ∧ (z : ℝ) < (k : ℝ) / 2 := by
      intro z hz
      have h1le : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) := by exact_mod_cast hne.card_pos
      have hdiv_le : (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ (k : ℝ) / 4 :=
        div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
      rcases Finset.mem_union.mp hz with hzA | hzB
      · have hpos_r : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (hA_prop z hzA).1
        exact ⟨by linarith, by linarith [(hA_prop z hzA).2]⟩
      · rcases Finset.mem_image.mp hzB with ⟨y, hy, rfl⟩
        have hpos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (hB_prop y hy).1
        push_cast
        exact ⟨by linarith [(hB_prop y hy).2], by linarith⟩
    have hseq_ord : (P ∪ N).IsOrdering seq := by
      refine isOrdering_intCast_of_bounds hc_half (fun z hz ↦ ?_) hc_seq.1 hcard_eq
      rw [← himg_eq] at hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rw [ZMod.coe_valMinAbs]
      exact hw
    have hps_coe : ∀ i : Fin #(P ∪ N),
        partialSum seq i = ((partialSum c (Fin.cast hcard_eq.symm i) : ℤ) : ZMod k) := by
      intro i
      have hseq_eq : seq = fun t ↦ (c (Fin.cast hcard_eq.symm t) : ZMod k) := rfl
      have hcast_eq : (fun t ↦ c (Fin.cast hcard_eq.symm t)) = c ∘ Fin.cast hcard_eq.symm := rfl
      rw [hseq_eq, partialSum_intCast_zmod, hcast_eq, partialSum_fin_cast]
    have hps_bounds : ∀ i : Fin #(P ∪ N),
        -((k : ℝ) / 4) < ((partialSum c (Fin.cast hcard_eq.symm i) : ℤ) : ℝ) ∧
          ((partialSum c (Fin.cast hcard_eq.symm i) : ℤ) : ℝ) < (k : ℝ) / 4 := by
      intro i
      have hb := hc_bounds (Fin.cast hcard_eq.symm i)
      have hlo_r : -((∑ y ∈ B, y : ℤ) : ℝ) ≤
          ((partialSum c (Fin.cast hcard_eq.symm i) : ℤ) : ℝ) := by
        exact_mod_cast hb.1
      have hhi_r : ((partialSum c (Fin.cast hcard_eq.symm i) : ℤ) : ℝ) ≤
          ((∑ x ∈ A, x : ℤ) : ℝ) := by
        exact_mod_cast hb.2
      exact ⟨by linarith [hB_sum.2], by linarith [hA_sum.2]⟩
    refine ⟨seq, hseq_ord, fun i₁ i₂ hEq ↦ ?_, fun i _hi h0 ↦ ?_⟩
    · rw [hps_coe i₁, hps_coe i₂] at hEq
      have hb₁ := hps_bounds i₁
      have hb₂ := hps_bounds i₂
      exact Fin.cast_injective hcard_eq.symm (hc_seq.2.1
        ((intCast_zmod_eq_iff_of_bounds (by linarith) (by linarith)
          (by linarith) (by linarith)).mp hEq))
    · rw [hps_coe i] at h0
      have hb := hps_bounds i
      have hi' : (Fin.cast hcard_eq.symm i).1 + 1 < #(A ∪ B.image (-·)) := by
        simp only [Fin.val_cast]
        omega
      exact hc_seq.2.2 (Fin.cast hcard_eq.symm i) hi'
        ((intCast_zmod_eq_zero_of_lt (by linarith) (by linarith)).mp h0)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Finset.isSequenceable_of_card_le_one (by simp)

end Papers.arxiv_2602_19989
