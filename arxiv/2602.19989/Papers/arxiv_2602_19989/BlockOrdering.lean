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
# Block Ordering of Positive and Negative Parts in $\mathbb{Z}_k$

Constructs partial-sum sequencings for rectified positive and negative blocks `P` and `N` when
the central block sum `δ` is nonzero:

1. **Positive `δ` (`ordering_P_N` and `ordering_P_N_int`)**: lifts `P ⊆ (0, k / (4|P ∪ N|))` and
   `N ⊆ (-k / (4|P ∪ N|), 0)` to positive integer sets `A` and `B`, applies
   `coupled_leapfrog_ordered` in both total-sum orderings, and projects back to `ZMod k` with
   greedy avoidance bounds and wraparound-free integer partial-sum lifts.
2. **Negative `δ` (`ordering_P_N_neg`)**: reduces `-k / 4 < δ < 0` to `ordering_P_N` on `-N` and
   `-P` with `-δ` via sequence reversal and negation.

## Main declarations

* `Papers.arxiv_2602_19989.ordering_P_N`: modular ordering of `P` and `N` in `ZMod k` for
  `0 < δ.valMinAbs < k / 4` with `-δ ∉ N` and `P.Nonempty → δ ≠ -∑ x ∈ N, x`.
* `Papers.arxiv_2602_19989.ordering_P_N_int`: integer-valued ordering of `P` and `N` with both
  fixed-parameter `L` and `⨅ L : ℕ+` avoidance bounds.
* `Papers.arxiv_2602_19989.ordering_P_N_neg`: modular ordering of `P` and `N` in `ZMod k` for
  `-k / 4 < δ.valMinAbs < 0` with `-δ ∉ P` and `N.Nonempty → δ ≠ -∑ x ∈ P, x`.

## Source correspondence

* Section 2.2 of `new.tex`.

## Formalization Notes

* Includes `-δ ∉ N` in `ordering_P_N` and `ordering_P_N_int` (and `-δ ∉ P` in `ordering_P_N_neg`),
  matching item 2 of `Papers.arxiv_2602_19989.Errata`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Integer Lifting, Modular Projection, and Reversed-Negated Helpers -/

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

private lemma valMinAbs_neg_of_abs_lt {k : ℕ} [NeZero k] (x : ZMod k)
    (hx : (|x.valMinAbs| : ℝ) < (k : ℝ) / 2) :
    (-x).valMinAbs = -x.valMinAbs := by
  refine (ZMod.valMinAbs_spec (-x) (-x.valMinAbs)).mpr ⟨by simp, ?_⟩
  have hmul : |x.valMinAbs * 2| < (k : ℤ) := by
    have hreal : ((|x.valMinAbs * 2| : ℤ) : ℝ) < (k : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact_mod_cast hreal
  have hbounds := abs_lt.mp hmul
  exact ⟨by omega, by omega⟩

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

private lemma intCast_zmod_injOn_Ico {k : ℕ} :
    Set.InjOn (fun z : ℤ ↦ (z : ZMod k)) (Finset.Ico (0 : ℤ) (k : ℤ)) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hz₁ hz₂
  have h0 : ((z₁ - z₂ : ℤ) : ZMod k) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hEq
  have hsub : z₁ - z₂ = 0 := Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0) (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

private lemma neg_intCast_zmod_injOn_Ico {k : ℕ} :
    Set.InjOn (fun z : ℤ ↦ (-z : ZMod k)) (Finset.Ico (0 : ℤ) (k : ℤ)) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  exact intCast_zmod_injOn_Ico hz₁ hz₂ (neg_inj.mp (by simpa using hEq))

private lemma sum_pos_lt_quarter {k M : ℕ} (hk : 2 ≤ k) {A : Finset ℤ} (hAM : #A ≤ M)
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

private lemma partialSum_neg_intCast_zmod {k r : ℕ} (b : Fin r → ℤ) (i : Fin r) :
    partialSum (fun t ↦ ((-b t : ℤ) : ZMod k)) i = ((-partialSum b i : ℤ) : ZMod k) := by
  have h1 : (fun t : Fin r ↦ ((-b t : ℤ) : ZMod k)) = (fun t : Fin r ↦ -((b t : ZMod k))) := by
    ext t
    simp
  rw [h1, partialSum_neg_seq, partialSum_intCast_zmod, Int.cast_neg]

private lemma avoidance_transfer_zmod {k m : ℕ} (hk : 2 ≤ k) {A : Finset ℤ}
    (hA : ∀ x ∈ A, 0 < x) (hsum : ((∑ x ∈ A, x : ℤ) : ℝ) < (k : ℝ) / 4)
    (seq : Fin #A → ℤ) (hseq_ord : A.IsOrdering seq)
    (f : ℤ → ZMod k) (hf0 : f 0 = 0)
    (hfinj : Set.InjOn f (Finset.Ico (0 : ℤ) (k : ℤ)))
    (p : Fin #A → ZMod k) (hp_ps : ∀ t : Fin #A, partialSum p t = f (partialSum seq t))
    (Y_mod : Fin m → Finset (ZMod k))
    (hbound : ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums seq ∩ (Finset.Ico (0 : ℤ) (k : ℤ)).filter (fun z ↦ f z ∈ Y_mod j)) :
        ℝ) ≤
        (#((Finset.Ico (0 : ℤ) (k : ℤ)).filter (fun z ↦ f z ∈ Y_mod j)) : ℝ) / (L : ℝ) +
          (L : ℝ) + 4 +
          4 * ∑ i ∈ Finset.univ.filter (· < j),
            (#((Finset.Ico (0 : ℤ) (k : ℤ)).filter (fun z ↦ f z ∈ Y_mod i)) : ℝ)) :
    ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums p ∩ Y_mod j) : ℝ) ≤
        (#(Y_mod j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
          4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_mod i) : ℝ) := by
  let Y_int : Fin m → Finset ℤ := fun j ↦
    (Finset.Ico (0 : ℤ) (k : ℤ)).filter (fun z ↦ f z ∈ Y_mod j)
  have hY_card : ∀ i : Fin m, #(Y_int i) ≤ #(Y_mod i) := fun i ↦
    Finset.card_le_card_of_injOn f
      (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2)
      (hfinj.mono (Finset.filter_subset _ _))
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have his_sub : ∀ j : Fin m,
      initialSegmentSums p ∩ Y_mod j ⊆ (initialSegmentSums seq ∩ Y_int j).image f := by
    intro j w hw
    rw [Finset.mem_inter, mem_initialSegmentSums_iff] at hw
    rcases hw with ⟨rfl | ⟨t, rfl⟩, hwY⟩
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_inter.mpr ⟨?_, ?_⟩, hf0⟩
      · exact (mem_initialSegmentSums_iff seq 0).mpr (Or.inl rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hk_pos⟩, hf0 ▸ hwY⟩
    · have hpb := partialSum_pos_bounds seq (fun i ↦ hA (seq i) (hseq_ord.2 i)) t
      have hsum_le : ∑ i : Fin #A, seq i ≤ ∑ x ∈ A, x := by
        rw [hseq_ord.sum_eq]
      have hlt_k : partialSum seq t < (k : ℤ) := by
        have hreal : ((partialSum seq t : ℤ) : ℝ) < (k : ℝ) := by
          have hle_r : ((partialSum seq t : ℤ) : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by
            exact_mod_cast (hpb.2.1.trans hsum_le)
          linarith
        exact_mod_cast hreal
      refine Finset.mem_image.mpr ⟨partialSum seq t, Finset.mem_inter.mpr ⟨?_, ?_⟩, (hp_ps t).symm⟩
      · exact (mem_initialSegmentSums_iff seq (partialSum seq t)).mpr (Or.inr ⟨t, rfl⟩)
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hpb.1.le, hlt_k⟩, (hp_ps t) ▸ hwY⟩
  intro j L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have his_card : (#(initialSegmentSums p ∩ Y_mod j) : ℝ) ≤
      (#(initialSegmentSums seq ∩ Y_int j) : ℝ) := by
    exact_mod_cast (Finset.card_le_card (his_sub j)).trans Finset.card_image_le
  have hj_le : (#(Y_int j) : ℝ) / (L : ℝ) ≤ (#(Y_mod j) : ℝ) / (L : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hY_card j) hL_pos.le
  have hsum_le : ∑ i ∈ Finset.univ.filter (· < j), (#(Y_int i) : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (· < j), (#(Y_mod i) : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hY_card i
  have hb := hbound j L hL
  linarith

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

private lemma partialSum_neg_rev_last {G : Type*} [AddCommGroup G] {r : ℕ} (q : Fin r → G)
    (hr : 0 < r) :
    partialSum (fun i : Fin r ↦ -(q i.rev)) ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ =
      -(∑ i : Fin r, q i) := by
  have h1 : (fun i : Fin r ↦ -(q i.rev)) = (fun i : Fin r ↦ -((q ∘ Fin.rev) i)) := rfl
  rw [h1, partialSum_neg_seq, partialSum_rev_last q hr]

private lemma partialSum_neg_rev_lt {G : Type*} [AddCommGroup G] {r : ℕ} (q : Fin r → G)
    {k : Fin r} (hk : k.1 + 1 < r) :
    partialSum (fun i : Fin r ↦ -(q i.rev)) k =
      -(∑ i : Fin r, q i) + partialSum q ⟨r - 2 - k.1, by omega⟩ := by
  have h1 : (fun i : Fin r ↦ -(q i.rev)) = (fun i : Fin r ↦ -((q ∘ Fin.rev) i)) := rfl
  rw [h1, partialSum_neg_seq, partialSum_rev_lt q hk]
  abel

private lemma isPartialSumSequencing_neg_rev {G : Type*} [AddCommGroup G] {r : ℕ}
    {q : Fin r → G} (hq : IsPartialSumSequencing q) :
    IsPartialSumSequencing (fun i : Fin r ↦ -(q i.rev)) := by
  let q' : Fin r → G := fun i ↦ -(q i.rev)
  have hne_of_lt : ∀ k₁ k₂ : Fin r, k₁.1 < k₂.1 → partialSum q' k₁ ≠ partialSum q' k₂ := by
    intro k₁ k₂ hlt hEq
    have hk1 : k₁.1 + 1 < r := by omega
    rw [partialSum_neg_rev_lt q hk1] at hEq
    by_cases hk2 : k₂.1 + 1 < r
    · rw [partialSum_neg_rev_lt q hk2] at hEq
      have hu : (⟨r - 2 - k₁.1, by omega⟩ : Fin r) = ⟨r - 2 - k₂.1, by omega⟩ :=
        hq.1 (add_left_cancel hEq)
      have hval : (⟨r - 2 - k₁.1, by omega⟩ : Fin r).1 =
          (⟨r - 2 - k₂.1, by omega⟩ : Fin r).1 := congrArg Fin.val hu
      simp only at hval
      omega
    · have hk2_val : k₂.1 = r - 1 := by have := k₂.2; omega
      have hk2_eq : k₂ = ⟨r - 1, by omega⟩ := Fin.ext hk2_val
      rw [hk2_eq, partialSum_neg_rev_last q (by omega)] at hEq
      have h0 : partialSum q ⟨r - 2 - k₁.1, by omega⟩ = 0 := by
        simpa using hEq
      exact hq.2 ⟨r - 2 - k₁.1, by omega⟩ (by simp; omega) h0
  refine ⟨fun k₁ k₂ hEq ↦ ?_, fun k hk h0 ↦ ?_⟩
  · rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · exact absurd hEq (hne_of_lt k₁ k₂ hlt)
    · exact Fin.ext heq
    · exact absurd hEq.symm (hne_of_lt k₂ k₁ hgt)
  · rw [partialSum_neg_rev_lt q hk, ← partialSum_last_eq_sum q (by omega)] at h0
    have hps_eq : partialSum q ⟨r - 2 - k.1, by omega⟩ =
        partialSum q ⟨r - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
      (neg_add_eq_zero.mp h0).symm
    have hval : (⟨r - 2 - k.1, by omega⟩ : Fin r).1 =
        (⟨r - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin r).1 := congrArg Fin.val (hq.1 hps_eq)
    simp only at hval
    omega

/-! ### 2. Coupled Leapfrog Core, `ordering_P_N`, and `ordering_P_N_int` -/

private lemma partialSum_revConcatMid_neg_left {m r : ℕ} (seqA : Fin m → ℤ) (d : ℤ)
    (seqB : Fin r → ℤ) (i : Fin m) :
    partialSum (revConcatMid seqA d (fun j ↦ -seqB j)) ⟨i.1, by omega⟩ =
      if _ : i.1 + 1 < m then
        (∑ t : Fin m, seqA t) - partialSum seqA ⟨m - 2 - i.1, by omega⟩
      else
        ∑ t : Fin m, seqA t := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.2
  rw [partialSum_revConcatMid_left]
  simp_rw [partialSum_last_eq_sum seqA hm]

private lemma partialSum_revConcatMid_neg_mid {m r : ℕ} (seqA : Fin m → ℤ) (d : ℤ)
    (seqB : Fin r → ℤ) :
    partialSum (revConcatMid seqA d (fun j ↦ -seqB j)) ⟨m, by omega⟩ =
      (∑ t : Fin m, seqA t) + d := by
  rw [partialSum_revConcatMid_mid]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte, partialSum_last_eq_sum seqA hm]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

private lemma partialSum_revConcatMid_neg_right {m r : ℕ} (seqA : Fin m → ℤ) (d : ℤ)
    (seqB : Fin r → ℤ) (j : Fin r) :
    partialSum (revConcatMid seqA d (fun s ↦ -seqB s)) ⟨m + 1 + j.1, by omega⟩ =
      (∑ t : Fin m, seqA t) + d - partialSum seqB j := by
  rw [partialSum_revConcatMid_right, partialSum_neg_seq]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte, partialSum_last_eq_sum seqA hm, sub_eq_add_neg]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [sub_eq_add_neg]

private lemma isPartialSumSequencing_revConcatMid_of_avoid {m r : ℕ}
    (seqA : Fin m → ℤ) (hA : ∀ t : Fin m, 0 < seqA t) (d : ℤ) (hd : 0 < d)
    (seqB : Fin r → ℤ) (hB : ∀ s : Fin r, 0 < seqB s)
    (h1 : ∀ (t : Fin m) (s : Fin r), t.1 + 1 < m →
      (∑ x : Fin m, seqA x) - partialSum seqA t ≠ (∑ x : Fin m, seqA x) + d - partialSum seqB s)
    (h2 : ∀ t : Fin m, (0 < r ∨ t.1 + 1 < m) →
      (∑ x : Fin m, seqA x) - partialSum seqA t ≠ (∑ x : Fin m, seqA x) + d)
    (h3 : ∀ s : Fin r, (0 < m ∨ s.1 + 1 < r) →
      (∑ x : Fin m, seqA x) + d - partialSum seqB s ≠ ∑ x : Fin m, seqA x)
    (h4 : ∀ s : Fin r, s.1 + 1 < r →
      (∑ x : Fin m, seqA x) + d - partialSum seqB s ≠ 0) :
    IsPartialSumSequencing (revConcatMid seqA d (fun j ↦ -seqB j)) := by
  let S_A := ∑ x : Fin m, seqA x
  have hS_A_nn : 0 ≤ S_A := Finset.sum_nonneg fun t _ ↦ (hA t).le
  have hne_of_lt : ∀ i₁ i₂ : Fin (m + 1 + r), i₁.1 < i₂.1 →
      partialSum (revConcatMid seqA d (fun j ↦ -seqB j)) i₁ ≠
        partialSum (revConcatMid seqA d (fun j ↦ -seqB j)) i₂ := by
    intro i₁ i₂ hlt
    rcases lt_trichotomy i₁.1 m with h1_lt | h1_eq | h1_gt
    · let i₁' : Fin m := ⟨i₁.1, h1_lt⟩
      have hi1_eq : i₁ = ⟨i₁'.1, by omega⟩ := Fin.ext rfl
      rw [hi1_eq, partialSum_revConcatMid_neg_left]
      rcases lt_trichotomy i₂.1 m with h2_lt | h2_eq | h2_gt
      · let i₂' : Fin m := ⟨i₂.1, h2_lt⟩
        have hi2_eq : i₂ = ⟨i₂'.1, by omega⟩ := Fin.ext rfl
        rw [hi2_eq, partialSum_revConcatMid_neg_left]
        have h1_lt' : i₁'.1 + 1 < m := by simp [i₁']; omega
        simp only [h1_lt', ↓reduceDIte]
        by_cases h2_lt' : i₂'.1 + 1 < m
        · simp only [h2_lt', ↓reduceDIte]
          have hidx_lt : m - 2 - i₂'.1 < m - 2 - i₁'.1 := by
            have hi1_val : i₁'.1 = i₁.1 := rfl
            have hi2_val : i₂'.1 = i₂.1 := rfl
            omega
          have hidx : (⟨m - 2 - i₂'.1, by omega⟩ : Fin m) < ⟨m - 2 - i₁'.1, by omega⟩ :=
            Fin.lt_def.mpr hidx_lt
          have hps := partialSum_strictMono_of_pos seqA hA hidx
          omega
        · simp only [h2_lt', ↓reduceDIte]
          have hpos := (partialSum_pos_bounds seqA hA ⟨m - 2 - i₁'.1, by omega⟩).1
          omega
      · have hi2_eq : i₂ = ⟨m, by omega⟩ := Fin.ext h2_eq
        rw [hi2_eq, partialSum_revConcatMid_neg_mid]
        split_ifs
        · exact h2 ⟨m - 2 - i₁'.1, by omega⟩ (Or.inr (by simp; omega))
        · omega
      · let s : Fin r := ⟨i₂.1 - (m + 1), by omega⟩
        have hi2_eq : i₂ = ⟨m + 1 + s.1, by omega⟩ := Fin.ext (by simp [s]; omega)
        rw [hi2_eq, partialSum_revConcatMid_neg_right]
        split_ifs
        · exact h1 ⟨m - 2 - i₁'.1, by omega⟩ s (by simp; omega)
        · exact (h3 s (Or.inl (by omega))).symm
    · have hi1_eq : i₁ = ⟨m, by omega⟩ := Fin.ext h1_eq
      let s : Fin r := ⟨i₂.1 - (m + 1), by omega⟩
      have hi2_eq : i₂ = ⟨m + 1 + s.1, by omega⟩ := Fin.ext (by simp [s]; omega)
      rw [hi1_eq, partialSum_revConcatMid_neg_mid, hi2_eq, partialSum_revConcatMid_neg_right]
      have hpos := (partialSum_pos_bounds seqB hB s).1
      omega
    · let s₁ : Fin r := ⟨i₁.1 - (m + 1), by omega⟩
      let s₂ : Fin r := ⟨i₂.1 - (m + 1), by omega⟩
      have hi1_eq : i₁ = ⟨m + 1 + s₁.1, by omega⟩ := Fin.ext (by simp [s₁]; omega)
      have hi2_eq : i₂ = ⟨m + 1 + s₂.1, by omega⟩ := Fin.ext (by simp [s₂]; omega)
      rw [hi1_eq, partialSum_revConcatMid_neg_right, hi2_eq, partialSum_revConcatMid_neg_right]
      have hs_lt : s₁ < s₂ := by simp [Fin.lt_def, s₁, s₂]; omega
      have hps := partialSum_strictMono_of_pos seqB hB hs_lt
      omega
  refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩
  · rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · exact absurd hEq (hne_of_lt i₁ i₂ hlt)
    · exact Fin.ext heq
    · exact absurd hEq.symm (hne_of_lt i₂ i₁ hgt)
  · rcases lt_trichotomy i.1 m with hlt | heq | hgt
    · let i' : Fin m := ⟨i.1, hlt⟩
      have hi_eq : i = ⟨i'.1, by omega⟩ := Fin.ext rfl
      rw [hi_eq, partialSum_revConcatMid_neg_left]
      split_ifs
      · have hlt_sum := (partialSum_pos_bounds seqA hA ⟨m - 2 - i'.1, by omega⟩).2.2
          (by simp; omega)
        omega
      · have hpos : 0 < S_A := Finset.sum_pos (fun t _ ↦ hA t) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        omega
    · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext heq
      rw [hi_eq, partialSum_revConcatMid_neg_mid]
      omega
    · let s : Fin r := ⟨i.1 - (m + 1), by omega⟩
      have hi_eq : i = ⟨m + 1 + s.1, by omega⟩ := Fin.ext (by simp [s]; omega)
      rw [hi_eq, partialSum_revConcatMid_neg_right]
      exact h4 s (by simp [s]; omega)

private lemma ordering_int_leapfrog_core {m : ℕ} (A B : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ y ∈ B, 0 < y) (d : ℤ) (hd_pos : 0 < d)
    (hd_not_B : ∀ y ∈ B, y ≠ d) (hd_sum_B : A.Nonempty → d ≠ ∑ y ∈ B, y)
    (Y_A Y_B : Fin m → Finset ℤ) :
    ∃ (seqA : Fin #A → ℤ) (seqB : Fin #B → ℤ),
      A.IsOrdering seqA ∧
      B.IsOrdering seqB ∧
      IsPartialSumSequencing (revConcatMid seqA d (fun j ↦ -seqB j)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums seqA ∩ Y_A j) : ℝ) ≤
          (#(Y_A j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_A i) : ℝ)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums seqB ∩ Y_B j) : ℝ) ≤
          (#(Y_B j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_B i) : ℝ)) := by
  let S_A := ∑ x ∈ A, x
  let S_B := ∑ y ∈ B, y
  have hS_A_nn : 0 ≤ S_A := Finset.sum_nonneg fun x hx ↦ (hA x hx).le
  by_cases hle : S_A + d ≤ S_B
  · obtain ⟨seqA, seqB, hA_ord, hB_ord, hbA, hbB, h1, h2, h3, h4⟩ :=
      coupled_leapfrog_ordered A B hA hB (-S_A) (-S_A - d) (by omega)
        (fun x hx ↦ by have := hA x hx; omega)
        (fun y hy ↦ by have := hd_not_B y hy; omega)
        (fun _ ↦ by omega) (by dsimp only [S_A, S_B] at hle; omega) Y_A Y_B
    refine ⟨seqA, seqB, hA_ord, hB_ord, ?_, hbA, hbB⟩
    refine isPartialSumSequencing_revConcatMid_of_avoid seqA (fun t ↦ hA _ (hA_ord.2 t)) d
      hd_pos seqB (fun s ↦ hB _ (hB_ord.2 s)) ?_ ?_ ?_ ?_
    · intro t s ht
      have := h1 t s ht
      rw [hA_ord.sum_eq]
      omega
    · intro t ht
      have hB_eq : (0 < #B ∨ t.1 + 1 < #A) ↔ (B.Nonempty ∨ t.1 + 1 < #A) := by
        rw [Finset.card_pos]
      have := h2 t (hB_eq.mp ht)
      rw [hA_ord.sum_eq]
      omega
    · intro s hs
      have hA_eq : (0 < #A ∨ s.1 + 1 < #B) ↔ (A.Nonempty ∨ s.1 + 1 < #B) := by
        rw [Finset.card_pos]
      have := h3 s (hA_eq.mp hs)
      rw [hA_ord.sum_eq]
      omega
    · intro s hs
      have := h4 s hs
      rw [hA_ord.sum_eq]
      omega
  · have hlt_BA : -d + S_B ≤ 0 + S_A := by omega
    obtain ⟨seqB, seqA, hB_ord, hA_ord, hbB, hbA, g1, g2, _g3, g4⟩ :=
      coupled_leapfrog_ordered B A hB hA (-d) 0 (by omega)
        (fun y hy ↦ by have := hd_not_B y hy; omega)
        (fun x hx ↦ by have := hA x hx; omega)
        (fun hAne ↦ by have := hd_sum_B hAne; omega)
        hlt_BA Y_B Y_A
    refine ⟨seqA, seqB, hA_ord, hB_ord, ?_, hbA, hbB⟩
    refine isPartialSumSequencing_revConcatMid_of_avoid seqA (fun t ↦ hA _ (hA_ord.2 t)) d
      hd_pos seqB (fun s ↦ hB _ (hB_ord.2 s)) ?_ ?_ ?_ ?_
    · intro t s ht
      by_cases hs : s.1 + 1 < #B
      · have := g1 s t hs
        omega
      · have hs_val : s.1 = #B - 1 := by have := s.2; omega
        have hs_eq : s = ⟨#B - 1, by omega⟩ := Fin.ext hs_val
        rw [hs_eq, partialSum_last_eq_sum seqB (by omega), hB_ord.sum_eq]
        have := g4 t ht
        omega
    · intro t _
      have hpos := (partialSum_pos_bounds seqA (fun t ↦ hA _ (hA_ord.2 t)) t).1
      omega
    · intro s hs
      have hA_eq : (0 < #A ∨ s.1 + 1 < #B) ↔ (A.Nonempty ∨ s.1 + 1 < #B) := by
        rw [Finset.card_pos]
      have := g2 s (hA_eq.mp hs)
      omega
    · intro s _
      have hle_B := (partialSum_pos_bounds seqB (fun s ↦ hB _ (hB_ord.2 s)) s).2.1
      rw [hB_ord.sum_eq] at hle_B
      rw [hA_ord.sum_eq]
      change ¬ (S_A + d ≤ S_B) at hle
      omega

private lemma liftPosNeg_properties {k : ℕ} (hk : 2 ≤ k) (P N : Finset (ZMod k))
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0) :
    let A : Finset ℤ := P.image ZMod.valMinAbs
    let B : Finset ℤ := N.image (fun y ↦ -y.valMinAbs)
    (∀ x ∈ A, 0 < x ∧ (x : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
    (∀ y ∈ B, 0 < y ∧ (y : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
    #A = #P ∧ #B = #N ∧
    (0 ≤ ∑ x ∈ A, x ∧ ((∑ x ∈ A, x : ℤ) : ℝ) < (k : ℝ) / 4) ∧
    (0 ≤ ∑ y ∈ B, y ∧ ((∑ y ∈ B, y : ℤ) : ℝ) < (k : ℝ) / 4) := by
  intro A B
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
  exact ⟨hA_prop, hB_prop, hcardA, hcardB, hA_sum, hB_sum⟩

/-- **Modular Ordering Proposition (`0 < δ.valMinAbs`)**: given subsets `P` and `N` of `ZMod k`
contained in `(0, k / (4|P ∪ N|))` and `(-k / (4|P ∪ N|), 0)` respectively, and `δ : ZMod k`
with `0 < δ.valMinAbs < k / 4`, `-δ ∉ N`, and `P.Nonempty → δ ≠ -∑ x ∈ N, x`, constructs
orderings `p` of `P` and `n` of `N` such that `revConcatMid p δ n` is a partial-sum sequencing,
both `p` and `n` satisfy the greedy initial-segment avoidance bounds against `Y_pos` and `Y_neg`,
and all prefix sums admit wraparound-free integer lifts in `(0, k / 4)`, `(-k / 4, 0)`, and
`(-k / 4, k / 2)`. -/
theorem ordering_P_N {k m : ℕ} (hk : 2 ≤ k) (P N : Finset (ZMod k)) (δ : ZMod k)
    (Y_pos Y_neg : Fin m → Finset (ZMod k))
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0)
    (hδ_pos : 0 < δ.valMinAbs)
    (hδ_lt : (δ.valMinAbs : ℝ) < (k : ℝ) / 4)
    (hδ_not_N : -δ ∉ N)
    (hδ_sum_N : P.Nonempty → δ ≠ -∑ x ∈ N, x) :
    ∃ (p : Fin #P → ZMod k) (n : Fin #N → ZMod k),
      P.IsOrdering p ∧
      N.IsOrdering n ∧
      IsPartialSumSequencing (revConcatMid p δ n) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_pos j) : ℝ) ≤
          (#(Y_pos j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_neg j) : ℝ) ≤
          (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ)) ∧
      (∀ r : Fin #P, ∃ z : ℤ, 0 < z ∧ (z : ℝ) < (k : ℝ) / 4 ∧ (z : ZMod k) = partialSum p r) ∧
      (∀ r : Fin #N, ∃ z : ℤ, -((k : ℝ) / 4) < (z : ℝ) ∧ z < 0 ∧ (z : ZMod k) = partialSum n r) ∧
      (∀ i : Fin (#P + 1 + #N), ∃ z : ℤ, -((k : ℝ) / 4) < (z : ℝ) ∧ (z : ℝ) < (k : ℝ) / 2 ∧
        (z : ZMod k) = partialSum (revConcatMid p δ n) i) := by
  let A : Finset ℤ := P.image ZMod.valMinAbs
  let B : Finset ℤ := N.image (fun y ↦ -y.valMinAbs)
  obtain ⟨hA_prop, hB_prop, hcardA, hcardB, hA_sum, hB_sum⟩ := liftPosNeg_properties hk P N hP hN
  have hd_not_B : ∀ y ∈ B, y ≠ δ.valMinAbs := by
    intro y hy hEq
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hwδ : -w = δ := by
      rw [← ZMod.coe_valMinAbs w, ← ZMod.coe_valMinAbs δ, ← Int.cast_neg, hEq]
    have hw_neg : w = -δ := neg_eq_iff_eq_neg.mp hwδ
    exact hδ_not_N (hw_neg ▸ hw)
  have hd_sum_B : A.Nonempty → δ.valMinAbs ≠ ∑ y ∈ B, y := by
    intro hAne hEq
    have hPne : P.Nonempty := Finset.card_pos.mp (hcardA ▸ hAne.card_pos)
    apply hδ_sum_N hPne
    have hsumB_coe : ((∑ y ∈ B, y : ℤ) : ZMod k) = -∑ w ∈ N, w := by
      rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ valMinAbs_injective k (neg_inj.mp h))]
      simp only [Int.cast_sum, Int.cast_neg, ZMod.coe_valMinAbs, Finset.sum_neg_distrib]
    rw [← ZMod.coe_valMinAbs δ, hEq, hsumB_coe]
  let Y_A : Fin m → Finset ℤ := fun j ↦
    (Finset.Ico (0 : ℤ) (k : ℤ)).filter (fun z ↦ (z : ZMod k) ∈ Y_pos j)
  let Y_B : Fin m → Finset ℤ := fun j ↦
    (Finset.Ico (0 : ℤ) (k : ℤ)).filter (fun z ↦ (-z : ZMod k) ∈ Y_neg j)
  obtain ⟨seqA, seqB, hA_ord, hB_ord, hW_seq, hbA, hbB⟩ :=
    ordering_int_leapfrog_core A B (fun x hx ↦ (hA_prop x hx).1)
      (fun y hy ↦ (hB_prop y hy).1) δ.valMinAbs hδ_pos hd_not_B hd_sum_B Y_A Y_B
  let p_int : Fin #P → ℤ := seqA ∘ Fin.cast hcardA.symm
  let n_int : Fin #N → ℤ := fun j ↦ -seqB (Fin.cast hcardB.symm j)
  let p : Fin #P → ZMod k := fun r ↦ (p_int r : ZMod k)
  let n : Fin #N → ZMod k := fun s ↦ (n_int s : ZMod k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hA_half : ∀ x ∈ A, -(k : ℝ) / 2 < (x : ℝ) ∧ (x : ℝ) < (k : ℝ) / 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have h1le : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨z, Finset.mem_union_left N hz⟩)
    have hdiv_le : (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ (k : ℝ) / 4 :=
      div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
    have hpos_r : (0 : ℝ) < (z.valMinAbs : ℝ) := by exact_mod_cast (hP z hz).1
    exact ⟨by linarith, by linarith [(hP z hz).2]⟩
  have hB_half : ∀ y ∈ B, -(k : ℝ) / 2 < (y : ℝ) ∧ (y : ℝ) < (k : ℝ) / 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have h1le : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨w, Finset.mem_union_right P hw⟩)
    have hdiv_le : (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ (k : ℝ) / 4 :=
      div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
    have hw_neg_r : (w.valMinAbs : ℝ) < 0 := by exact_mod_cast (hN w hw).2
    have hpos_r : (0 : ℝ) < (-w.valMinAbs : ℝ) := by
      linarith
    have hlt_r : (-w.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) := by
      linarith [(hN w hw).1]
    have hw_lo : -(k : ℝ) / 2 < ((-w.valMinAbs : ℤ) : ℝ) := by push_cast; linarith
    have hw_hi : ((-w.valMinAbs : ℤ) : ℝ) < (k : ℝ) / 2 := by push_cast; linarith
    exact ⟨hw_lo, hw_hi⟩
  have hp_ord : P.IsOrdering p := by
    refine isOrdering_intCast_of_bounds hA_half (fun x hx ↦ ?_) hA_ord hcardA
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rw [ZMod.coe_valMinAbs]
    exact hz
  have hn_ord : N.IsOrdering n := by
    let B' : Finset ℤ := B.image (-·)
    have hB'_half : ∀ y ∈ B', -(k : ℝ) / 2 < (y : ℝ) ∧ (y : ℝ) < (k : ℝ) / 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      have hb := hB_half w hw
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hB'_mem : ∀ y ∈ B', (y : ZMod k) ∈ N := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      simp [hu]
    have hcardB' : #B' = #B := Finset.card_image_of_injective B neg_injective
    let n_seq : Fin #B' → ℤ := fun j ↦ -seqB (Fin.cast hcardB' j)
    have hB'_ord : B'.IsOrdering n_seq :=
      ⟨fun i j hEq ↦ Fin.cast_injective hcardB' (hB_ord.1 (neg_inj.mp hEq)),
        fun j ↦ Finset.mem_image_of_mem _ (hB_ord.2 _)⟩
    exact isOrdering_intCast_of_bounds hB'_half hB'_mem hB'_ord (hcardB'.trans hcardB)
  let W_int : Fin (#P + 1 + #N) → ℤ := revConcatMid p_int δ.valMinAbs n_int
  have hW_coe : ∀ i : Fin (#P + 1 + #N), revConcatMid p δ n i = (W_int i : ZMod k) := by
    intro i
    simp only [W_int, revConcatMid_apply]
    split_ifs
    · rfl
    · exact (ZMod.coe_valMinAbs δ).symm
    · rfl
  have hAP : #A = #P := hcardA
  have hBN : #B = #N := hcardB
  have hcard_tot : #P + 1 + #N = #A + 1 + #B := by rw [hAP, hBN]
  have hW_eq : W_int = revConcatMid seqA δ.valMinAbs (fun j ↦ -seqB j) ∘ Fin.cast hcard_tot := by
    ext ⟨idx, hidx⟩
    simp only [W_int, p_int, n_int, Function.comp_apply, revConcatMid_apply, Fin.val_cast]
    split_ifs <;> try omega
    · exact congrArg seqA (Fin.ext (by simp only [Fin.val_cast]; omega))
    · exact congrArg (fun t ↦ -seqB t) (Fin.ext (by simp only [Fin.val_cast]; omega))
  have hW_bounds : ∀ i : Fin (#P + 1 + #N),
      -((k : ℝ) / 4) < ((partialSum W_int i : ℤ) : ℝ) ∧
        ((partialSum W_int i : ℤ) : ℝ) < (k : ℝ) / 2 := by
    intro i
    rw [hW_eq, partialSum_fin_cast hcard_tot]
    set idx := Fin.cast hcard_tot i
    rcases lt_trichotomy idx.1 #A with hlt | heq | hgt
    · let idx' : Fin #A := ⟨idx.1, hlt⟩
      have hidx_eq : idx = ⟨idx'.1, by omega⟩ := Fin.ext rfl
      rw [hidx_eq, partialSum_revConcatMid_neg_left]
      have hposA : ∀ t : Fin #A, 0 < seqA t := fun t ↦ (hA_prop _ (hA_ord.2 t)).1
      split_ifs with hlt1
      · have hpb := partialSum_pos_bounds seqA hposA ⟨#A - 2 - idx'.1, by omega⟩
        have hlt_sum := hpb.2.2 (by dsimp only; have := idx'.2; omega)
        rw [hA_ord.sum_eq] at hlt_sum hpb ⊢
        have h0_lt : (0 : ℝ) <
            ((∑ x ∈ A, x - partialSum seqA ⟨#A - 2 - idx'.1, by omega⟩ : ℤ) : ℝ) := by
          exact_mod_cast (by omega : 0 < ∑ x ∈ A, x - partialSum seqA ⟨#A - 2 - idx'.1, by omega⟩)
        have hle_sum : ((∑ x ∈ A, x - partialSum seqA ⟨#A - 2 - idx'.1, by omega⟩ : ℤ) : ℝ) ≤
            ((∑ x ∈ A, x : ℤ) : ℝ) := by
          exact_mod_cast (by linarith [hpb.1] :
            ∑ x ∈ A, x - partialSum seqA ⟨#A - 2 - idx'.1, by omega⟩ ≤ ∑ x ∈ A, x)
        exact ⟨by linarith, by linarith [hA_sum.2]⟩
      · rw [hA_ord.sum_eq]
        have hnn : (0 : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by exact_mod_cast hA_sum.1
        exact ⟨by linarith, by linarith [hA_sum.2]⟩
    · have hidx_eq : idx = ⟨#A, by omega⟩ := Fin.ext heq
      rw [hidx_eq, partialSum_revConcatMid_neg_mid, hA_ord.sum_eq, Int.cast_add]
      have hnn : (0 : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by exact_mod_cast hA_sum.1
      have hd_pos_r : (0 : ℝ) < (δ.valMinAbs : ℝ) := by exact_mod_cast hδ_pos
      exact ⟨by linarith, by linarith [hA_sum.2]⟩
    · let j : Fin #B := ⟨idx.1 - (#A + 1), by have := idx.2; omega⟩
      have hidx_eq : idx = ⟨#A + 1 + j.1, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hidx_eq, partialSum_revConcatMid_neg_right, hA_ord.sum_eq, Int.cast_sub, Int.cast_add]
      have hpb := partialSum_pos_bounds seqB (fun s ↦ (hB_prop _ (hB_ord.2 s)).1) j
      rw [hB_ord.sum_eq] at hpb
      have hnn_A : (0 : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by exact_mod_cast hA_sum.1
      have hd_pos_r : (0 : ℝ) < (δ.valMinAbs : ℝ) := by exact_mod_cast hδ_pos
      have hj_pos : (0 : ℝ) < ((partialSum seqB j : ℤ) : ℝ) := Int.cast_pos.mpr hpb.1
      have hj_le : ((partialSum seqB j : ℤ) : ℝ) ≤ ((∑ y ∈ B, y : ℤ) : ℝ) := by
        exact_mod_cast hpb.2.1
      exact ⟨by linarith [hB_sum.2], by linarith [hA_sum.2]⟩
  have hW_int_seq : IsPartialSumSequencing W_int := by
    rw [hW_eq]
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩
    · rw [partialSum_fin_cast, partialSum_fin_cast] at hEq
      exact Fin.cast_injective hcard_tot (hW_seq.1 hEq)
    · rw [partialSum_fin_cast]
      exact hW_seq.2 (Fin.cast hcard_tot i) (by simp only [Fin.val_cast]; omega)
  have hW_mod_seq : IsPartialSumSequencing (revConcatMid p δ n) := by
    have hps_coe : ∀ i : Fin (#P + 1 + #N),
        partialSum (revConcatMid p δ n) i = ((partialSum W_int i : ℤ) : ZMod k) := by
      intro i
      have hfn : revConcatMid p δ n = fun t ↦ (W_int t : ZMod k) := funext hW_coe
      rw [hfn, partialSum_intCast_zmod]
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i hi h0 ↦ ?_⟩
    · rw [hps_coe i₁, hps_coe i₂] at hEq
      have hb₁ := hW_bounds i₁
      have hb₂ := hW_bounds i₂
      exact hW_int_seq.1 ((intCast_zmod_eq_iff_of_bounds (by linarith) hb₁.2
        (by linarith) hb₂.2).mp hEq)
    · rw [hps_coe i] at h0
      have hb := hW_bounds i
      exact hW_int_seq.2 i hi ((intCast_zmod_eq_zero_of_lt (by linarith) (by linarith)).mp h0)
  have hp_bound : ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums p ∩ Y_pos j) : ℝ) ≤
        (#(Y_pos j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
          4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ) := by
    have his_eq : initialSegmentSums p =
        initialSegmentSums (fun r : Fin #A ↦ (seqA r : ZMod k)) := by
      ext w
      simp only [mem_initialSegmentSums_iff]
      refine or_congr_right ⟨fun ⟨r, hr⟩ ↦ ⟨Fin.cast hcardA.symm r, ?_⟩,
        fun ⟨r, hr⟩ ↦ ⟨Fin.cast hcardA r, ?_⟩⟩
      · have hp_eq : p = (fun t : Fin #A ↦ (seqA t : ZMod k)) ∘ Fin.cast hcardA.symm := rfl
        rw [hp_eq, partialSum_fin_cast] at hr
        exact hr
      · have hp_eq : p = (fun t : Fin #A ↦ (seqA t : ZMod k)) ∘ Fin.cast hcardA.symm := rfl
        rw [hp_eq, partialSum_fin_cast]
        simpa using hr
    simp_rw [his_eq]
    exact avoidance_transfer_zmod hk (fun x hx ↦ (hA_prop x hx).1) hA_sum.2 seqA hA_ord
      (fun z : ℤ ↦ (z : ZMod k)) Int.cast_zero intCast_zmod_injOn_Ico
      (fun r ↦ (seqA r : ZMod k)) (fun r ↦ partialSum_intCast_zmod seqA r) Y_pos hbA
  have hn_bound : ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums n ∩ Y_neg j) : ℝ) ≤
        (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
          4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ) := by
    have his_eq : initialSegmentSums n =
        initialSegmentSums (fun s : Fin #B ↦ ((-seqB s : ℤ) : ZMod k)) := by
      ext w
      simp only [mem_initialSegmentSums_iff]
      refine or_congr_right ⟨fun ⟨s, hs⟩ ↦ ⟨Fin.cast hcardB.symm s, ?_⟩,
        fun ⟨s, hs⟩ ↦ ⟨Fin.cast hcardB s, ?_⟩⟩
      · have hn_eq : n =
            (fun t : Fin #B ↦ ((-seqB t : ℤ) : ZMod k)) ∘ Fin.cast hcardB.symm := rfl
        rw [hn_eq, partialSum_fin_cast] at hs
        exact hs
      · have hn_eq : n =
            (fun t : Fin #B ↦ ((-seqB t : ℤ) : ZMod k)) ∘ Fin.cast hcardB.symm := rfl
        rw [hn_eq, partialSum_fin_cast]
        simpa using hs
    simp_rw [his_eq]
    exact avoidance_transfer_zmod hk (fun y hy ↦ (hB_prop y hy).1) hB_sum.2 seqB hB_ord
      (fun z : ℤ ↦ (-z : ZMod k)) (by simp) neg_intCast_zmod_injOn_Ico
      (fun s ↦ ((-seqB s : ℤ) : ZMod k))
      (fun s ↦ by simpa [Int.cast_neg] using partialSum_neg_intCast_zmod seqB s) Y_neg hbB
  refine ⟨p, n, hp_ord, hn_ord, hW_mod_seq, hp_bound, hn_bound, ?_, ?_, ?_⟩
  · intro r
    refine ⟨partialSum p_int r, ?_, ?_, (partialSum_intCast_zmod p_int r).symm⟩
    · exact (partialSum_pos_bounds p_int (fun t ↦ (hA_prop _ (hA_ord.2 _)).1) r).1
    · have hle_sum : partialSum p_int r ≤ ∑ x ∈ A, x := by
        have h1 := (partialSum_pos_bounds p_int (fun t ↦ (hA_prop _ (hA_ord.2 _)).1) r).2.1
        have hsum_eq : ∑ t : Fin #P, p_int t = ∑ x ∈ A, x := by
          rw [← hA_ord.sum_eq]
          exact Fintype.sum_bijective (finCongr hcardA.symm)
            (finCongr hcardA.symm).bijective _ _ fun _ ↦ rfl
        exact hsum_eq ▸ h1
      have hreal_le : ((partialSum p_int r : ℤ) : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by
        exact_mod_cast hle_sum
      linarith [hA_sum.2]
  · intro s
    let q_int : Fin #N → ℤ := fun t ↦ seqB (Fin.cast hcardB.symm t)
    have hps_neg : partialSum n_int s = -(partialSum q_int s) := partialSum_neg_seq q_int s
    have hpb := partialSum_pos_bounds q_int (fun t ↦ (hB_prop _ (hB_ord.2 _)).1) s
    have hle_sum : partialSum q_int s ≤ ∑ y ∈ B, y := by
      have hsum_eq : ∑ t : Fin #N, q_int t = ∑ y ∈ B, y := by
        rw [← hB_ord.sum_eq]
        exact Fintype.sum_bijective (finCongr hcardB.symm)
          (finCongr hcardB.symm).bijective _ _ fun _ ↦ rfl
      exact hsum_eq ▸ hpb.2.1
    refine ⟨partialSum n_int s, ?_, ?_, (partialSum_intCast_zmod n_int s).symm⟩
    · have hreal_le : ((partialSum q_int s : ℤ) : ℝ) ≤ ((∑ y ∈ B, y : ℤ) : ℝ) := by
        exact_mod_cast hle_sum
      rw [hps_neg, Int.cast_neg]
      linarith [hB_sum.2]
    · omega
  · intro i
    have hfn : revConcatMid p δ n = fun t ↦ (W_int t : ZMod k) := funext hW_coe
    exact ⟨partialSum W_int i, (hW_bounds i).1, (hW_bounds i).2,
      by rw [hfn, partialSum_intCast_zmod]⟩

private lemma card_initialSegmentSums_neg_inter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (y : Fin r → G) (Y : Finset G) :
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

/-- **Integer-Valued Ordering Proposition**: given finite sets `P, N : Finset ℤ`, `δ : ℤ`, and
target families `Y_pos, Y_neg : Fin m → Finset ℤ` with `P ⊆ (0, k / (4|P ∪ N|))`,
`N ⊆ (-k / (4|P ∪ N|), 0)`, `0 < δ < k / (4|P ∪ N|)`, `-δ ∉ N`, and
`P.Nonempty → δ ≠ -∑ y ∈ N, y`, constructs orderings `bp` of `P` and `bn` of `N` such that
`revConcatMid bp δ bn` is a partial-sum sequencing and both the fixed-`L` and `⨅ L : ℕ+`
initial-segment avoidance bounds hold. -/
theorem ordering_P_N_int {k m : ℕ} (P N : Finset ℤ) (δ : ℤ) (Y_pos Y_neg : Fin m → Finset ℤ)
    (hP : ∀ x ∈ P, 0 < x ∧ (x : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y : ℝ) ∧ y < 0)
    (hδ : 0 < δ ∧ (δ : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hδ_not_N : -δ ∉ N)
    (hδ_sum_N : P.Nonempty → δ ≠ -∑ y ∈ N, y) :
    ∃ (bp : Fin #P → ℤ) (bn : Fin #N → ℤ),
      P.IsOrdering bp ∧
      N.IsOrdering bn ∧
      IsPartialSumSequencing (revConcatMid bp δ bn) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums bp ∩ Y_pos j) : ℝ) ≤
          (#(Y_pos j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums bn ∩ Y_neg j) : ℝ) ≤
          (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ)) ∧
      (∀ j : Fin m,
        (#(initialSegmentSums bp ∩ Y_pos j) : ℝ) ≤
          ⨅ L : ℕ+, (#(Y_pos j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ)) ∧
      (∀ j : Fin m,
        (#(initialSegmentSums bn ∩ Y_neg j) : ℝ) ≤
          ⨅ L : ℕ+, (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ)) := by
  let B : Finset ℤ := N.image (-·)
  have hB_pos : ∀ y ∈ B, 0 < y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have := (hN w hw).2
    omega
  have hd_not_B : ∀ y ∈ B, y ≠ δ := by
    intro y hy hEq
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hw_neg : w = -δ := by omega
    exact hδ_not_N (hw_neg ▸ hw)
  have hd_sum_B : P.Nonempty → δ ≠ ∑ y ∈ B, y := by
    intro hPne hEq
    apply hδ_sum_N hPne
    rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ neg_inj.mp h), Finset.sum_neg_distrib] at hEq
    exact hEq
  let Y_B : Fin m → Finset ℤ := fun j ↦ (Y_neg j).image (-·)
  obtain ⟨bp, seqB, hbp_ord, hB_ord, hW_seq, hb_bp, hb_seqB⟩ :=
    ordering_int_leapfrog_core P B (fun x hx ↦ (hP x hx).1) hB_pos δ hδ.1 hd_not_B hd_sum_B
      Y_pos Y_B
  have hcardB : #B = #N := Finset.card_image_of_injective N neg_injective
  let bn : Fin #N → ℤ := fun j ↦ -seqB (Fin.cast hcardB.symm j)
  have hbn_ord : N.IsOrdering bn := by
    refine ⟨fun j₁ j₂ hEq ↦ ?_, fun j ↦ ?_⟩
    · exact Fin.cast_injective hcardB.symm (hB_ord.1 (neg_inj.mp hEq))
    · rcases Finset.mem_image.mp (hB_ord.2 (Fin.cast hcardB.symm j)) with ⟨w, hw, hwy⟩
      change -seqB (Fin.cast hcardB.symm j) ∈ N
      rw [← hwy, neg_neg]
      exact hw
  have hW_bn_seq : IsPartialSumSequencing (revConcatMid bp δ bn) := by
    have hcard_tot : #P + 1 + #N = #P + 1 + #B := by rw [hcardB]
    have hW_eq : revConcatMid bp δ bn =
        revConcatMid bp δ (fun j ↦ -seqB j) ∘ Fin.cast hcard_tot := by
      ext ⟨idx, hidx⟩
      simp only [Function.comp_apply, revConcatMid_apply, Fin.val_cast]
      split_ifs
      · rfl
      · rfl
      · rfl
    rw [hW_eq]
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩
    · rw [partialSum_fin_cast, partialSum_fin_cast] at hEq
      exact Fin.cast_injective hcard_tot (hW_seq.1 hEq)
    · rw [partialSum_fin_cast]
      exact hW_seq.2 (Fin.cast hcard_tot i) (by simp only [Fin.val_cast]; omega)
  have hb_bn : ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums bn ∩ Y_neg j) : ℝ) ≤
        (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
          4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ) := by
    let bn₀ : Fin #B → ℤ := fun j ↦ -seqB j
    have his_eq : initialSegmentSums bn = initialSegmentSums bn₀ := by
      ext w
      simp only [mem_initialSegmentSums_iff]
      refine or_congr_right ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hcardB.symm j, ?_⟩,
        fun ⟨j, hj⟩ ↦ ⟨Fin.cast hcardB j, ?_⟩⟩
      · have hbn_eq : bn = bn₀ ∘ Fin.cast hcardB.symm := rfl
        rw [hbn_eq, partialSum_fin_cast] at hj
        exact hj
      · have hbn_eq : bn = bn₀ ∘ Fin.cast hcardB.symm := rfl
        rw [hbn_eq, partialSum_fin_cast]
        simpa using hj
    have hneg_bn₀ : (fun s : Fin #B ↦ -(bn₀ s)) = seqB := by
      ext s
      simp [bn₀]
    have hinter_card : ∀ j : Fin m,
        #(initialSegmentSums bn ∩ Y_neg j) = #(initialSegmentSums seqB ∩ Y_B j) := by
      intro j
      rw [his_eq, ← card_initialSegmentSums_neg_inter bn₀ (Y_neg j), hneg_bn₀]
    have hY_card : ∀ i : Fin m, #(Y_B i) = #(Y_neg i) := fun i ↦
      Finset.card_image_of_injective (Y_neg i) neg_injective
    intro j L hL
    have hb := hb_seqB j L hL
    rw [← hinter_card j, hY_card j] at hb
    refine hb.trans_eq ?_
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hY_card i]
  exact ⟨bp, bn, hbp_ord, hbn_ord, hW_bn_seq, hb_bp, hb_bn,
    fun j ↦ le_ciInf fun L ↦ hb_bp j L.1 L.2,
    fun j ↦ le_ciInf fun L ↦ hb_bn j L.1 L.2⟩

/-! ### 3. Negative-`δ` Ordering (`ordering_P_N_neg`) -/

/-- **Negative-`δ` Modular Ordering Proposition**: symmetric counterpart to `ordering_P_N` when
`δ.valMinAbs < 0`, `|(δ.valMinAbs : ℝ)| < (k : ℝ) / 4`, `-δ ∉ P`, and
`N.Nonempty → δ ≠ -∑ x ∈ P, x`, obtained by applying `ordering_P_N` to `N.image (-·)` and
`P.image (-·)` with `-δ`. -/
theorem ordering_P_N_neg {k m : ℕ} (hk : 2 ≤ k) (P N : Finset (ZMod k)) (δ : ZMod k)
    (Y_pos Y_neg : Fin m → Finset (ZMod k))
    (hP : ∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ)))
    (hN : ∀ y ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0)
    (hδ_neg : δ.valMinAbs < 0)
    (hδ_lt : |(δ.valMinAbs : ℝ)| < (k : ℝ) / 4)
    (hδ_not_P : -δ ∉ P)
    (hδ_sum_P : N.Nonempty → δ ≠ -∑ x ∈ P, x) :
    ∃ (p : Fin #P → ZMod k) (n : Fin #N → ZMod k),
      P.IsOrdering p ∧
      N.IsOrdering n ∧
      IsPartialSumSequencing (revConcatMid p δ n) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_pos j) : ℝ) ≤
          (#(Y_pos j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ)) ∧
      (∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_neg j) : ℝ) ≤
          (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ)) ∧
      (∀ r : Fin #P, ∃ z : ℤ, 0 < z ∧ (z : ℝ) < (k : ℝ) / 4 ∧ (z : ZMod k) = partialSum p r) ∧
      (∀ r : Fin #N, ∃ z : ℤ, -((k : ℝ) / 4) < (z : ℝ) ∧ z < 0 ∧ (z : ZMod k) = partialSum n r) ∧
      (∀ i : Fin (#P + 1 + #N), ∃ z : ℤ, -((k : ℝ) / 2) < (z : ℝ) ∧ (z : ℝ) < (k : ℝ) / 4 ∧
        (z : ZMod k) = partialSum (revConcatMid p δ n) i) := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let P' : Finset (ZMod k) := N.image (-·)
  let N' : Finset (ZMod k) := P.image (-·)
  let δ' : ZMod k := -δ
  have hunion_eq : P' ∪ N' = (P ∪ N).image (-·) := by
    ext z
    simp only [P', N', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨y, Or.inr hy, rfl⟩
      · exact ⟨x, Or.inl hx, rfl⟩
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
  have hcard_union : #(P' ∪ N') = #(P ∪ N) := by
    rw [hunion_eq, Finset.card_image_of_injective _ neg_injective]
  have hP' : ∀ x ∈ P', 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P' ∪ N') : ℝ)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have h1le : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨y, Finset.mem_union_right P hy⟩)
    have hdiv_le : (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ (k : ℝ) / 4 :=
      div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
    have habs : (|y.valMinAbs| : ℝ) < (k : ℝ) / 2 := by
      have hneg_r : (y.valMinAbs : ℝ) < 0 := by exact_mod_cast (hN y hy).2
      rw [abs_of_neg hneg_r]
      linarith [(hN y hy).1]
    rw [valMinAbs_neg_of_abs_lt y habs, hcard_union]
    have hy_prop := hN y hy
    exact ⟨by omega, by push_cast; linarith⟩
  have hN' : ∀ y ∈ N',
      -((k : ℝ) / (4 * (#(P' ∪ N') : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have h1le : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, Finset.mem_union_left N hx⟩)
    have hdiv_le : (k : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ (k : ℝ) / 4 :=
      div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
    have habs : (|x.valMinAbs| : ℝ) < (k : ℝ) / 2 := by
      have hpos_r : (0 : ℝ) < (x.valMinAbs : ℝ) := by exact_mod_cast (hP x hx).1
      rw [abs_of_pos hpos_r]
      linarith [(hP x hx).2]
    rw [valMinAbs_neg_of_abs_lt x habs, hcard_union]
    have hx_prop := hP x hx
    exact ⟨by push_cast; linarith, by omega⟩
  have hδ'_val : δ'.valMinAbs = -δ.valMinAbs :=
    valMinAbs_neg_of_abs_lt δ (by linarith)
  have hδ'_pos : 0 < δ'.valMinAbs := by rw [hδ'_val]; omega
  have hδ'_lt : (δ'.valMinAbs : ℝ) < (k : ℝ) / 4 := by
    rw [hδ'_val, Int.cast_neg]
    have hneg_r : (δ.valMinAbs : ℝ) < 0 := by exact_mod_cast hδ_neg
    rw [abs_of_neg hneg_r] at hδ_lt
    exact hδ_lt
  have hδ'_not_N' : -δ' ∉ N' := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
    have hx_eq : x = -δ := by
      dsimp only [δ'] at hEq
      rw [neg_neg] at hEq
      exact neg_eq_iff_eq_neg.mp hEq
    exact hδ_not_P (hx_eq ▸ hx)
  have hδ'_sum_N' : P'.Nonempty → δ' ≠ -∑ x ∈ N', x := by
    intro hP'ne hEq
    have hNne : N.Nonempty := by
      rcases hP'ne with ⟨z, hz⟩
      rcases Finset.mem_image.mp hz with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    apply hδ_sum_P hNne
    have hsumN' : -∑ x ∈ N', x = ∑ x ∈ P, x := by
      rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ neg_inj.mp h), Finset.sum_neg_distrib, neg_neg]
    rw [hsumN'] at hEq
    exact neg_eq_iff_eq_neg.mp hEq
  let Y'_pos : Fin m → Finset (ZMod k) := fun j ↦ (Y_neg j).image (-·)
  let Y'_neg : Fin m → Finset (ZMod k) := fun j ↦ (Y_pos j).image (-·)
  obtain ⟨p', n', hp'_ord, hn'_ord, hW'_seq, hbp', hbn', _, _, _⟩ :=
    ordering_P_N hk P' N' δ' Y'_pos Y'_neg hP' hN' hδ'_pos hδ'_lt hδ'_not_N' hδ'_sum_N'
  have hcardP' : #P' = #N := Finset.card_image_of_injective N neg_injective
  have hcardN' : #N' = #P := Finset.card_image_of_injective P neg_injective
  let p : Fin #P → ZMod k := fun i ↦ -(n' (Fin.cast hcardN'.symm i))
  let n : Fin #N → ZMod k := fun j ↦ -(p' (Fin.cast hcardP'.symm j))
  have hp_ord : P.IsOrdering p := by
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i ↦ ?_⟩
    · exact Fin.cast_injective hcardN'.symm (hn'_ord.1 (neg_inj.mp hEq))
    · rcases Finset.mem_image.mp (hn'_ord.2 (Fin.cast hcardN'.symm i)) with ⟨x, hx, hEq⟩
      change -n' (Fin.cast hcardN'.symm i) ∈ P
      rw [← hEq, neg_neg]
      exact hx
  have hn_ord : N.IsOrdering n := by
    refine ⟨fun j₁ j₂ hEq ↦ ?_, fun j ↦ ?_⟩
    · exact Fin.cast_injective hcardP'.symm (hp'_ord.1 (neg_inj.mp hEq))
    · rcases Finset.mem_image.mp (hp'_ord.2 (Fin.cast hcardP'.symm j)) with ⟨y, hy, hEq⟩
      change -p' (Fin.cast hcardP'.symm j) ∈ N
      rw [← hEq, neg_neg]
      exact hy
  have hW_seq : IsPartialSumSequencing (revConcatMid p δ n) := by
    have hcard_tot : #P + 1 + #N = #P' + 1 + #N' := by rw [hcardP', hcardN']; omega
    have hW_eq : revConcatMid p δ n =
        (fun idx : Fin (#P' + 1 + #N') ↦ -(revConcatMid p' δ' n' idx.rev)) ∘
          Fin.cast hcard_tot := by
      ext ⟨i, hi⟩
      simp only [Function.comp_apply, revConcatMid_apply, Fin.val_cast, Fin.val_rev]
      split_ifs with h1 h2 h3 h4
      · omega
      · omega
      · dsimp only [p]
        exact congrArg (fun t ↦ -(n' t)) (Fin.ext (by simp only [Fin.val_cast]; omega))
      · omega
      · simp [δ']
      · omega
      · dsimp only [n]
        exact congrArg (fun t ↦ -(p' t)) (Fin.ext (by simp only [Fin.val_cast]; omega))
      · omega
      · omega
    rw [hW_eq]
    have hrev := isPartialSumSequencing_neg_rev hW'_seq
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ ?_⟩
    · rw [partialSum_fin_cast, partialSum_fin_cast] at hEq
      exact Fin.cast_injective hcard_tot (hrev.1 hEq)
    · rw [partialSum_fin_cast]
      exact hrev.2 (Fin.cast hcard_tot i) (by simp only [Fin.val_cast]; omega)
  have hp_bound : ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums p ∩ Y_pos j) : ℝ) ≤
        (#(Y_pos j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
          4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ) := by
    let n'_cast : Fin #P → ZMod k := n' ∘ Fin.cast hcardN'.symm
    have his_eq : initialSegmentSums n'_cast = initialSegmentSums n' := by
      ext w
      simp only [mem_initialSegmentSums_iff]
      refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcardN'.symm i, ?_⟩,
        fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcardN' i, ?_⟩⟩
      · have h_eq : n'_cast = n' ∘ Fin.cast hcardN'.symm := rfl
        rw [h_eq, partialSum_fin_cast] at hi
        exact hi
      · have h_eq : n'_cast = n' ∘ Fin.cast hcardN'.symm := rfl
        rw [h_eq, partialSum_fin_cast]
        simpa using hi
    have hY_neg_img : ∀ i : Fin m, (Y'_neg i).image (-·) = Y_pos i := by
      intro i
      ext z
      simp only [Y'_neg, Finset.mem_image]
      exact ⟨fun ⟨w, ⟨u, hu, hwu⟩, hwz⟩ ↦ (by rw [← hwz, ← hwu, neg_neg]; exact hu),
        fun hz ↦ ⟨-z, ⟨z, hz, rfl⟩, neg_neg z⟩⟩
    have hY_card : ∀ i : Fin m, #(Y'_neg i) = #(Y_pos i) := fun i ↦
      Finset.card_image_of_injective (Y_pos i) neg_injective
    intro j L hL
    have hinter : #(initialSegmentSums p ∩ Y_pos j) = #(initialSegmentSums n' ∩ Y'_neg j) := by
      have hp_eq : p = fun i ↦ -(n'_cast i) := rfl
      rw [hp_eq, ← hY_neg_img j, card_initialSegmentSums_neg_inter n'_cast (Y'_neg j), his_eq]
    have hb := hbn' j L hL
    rw [← hinter, hY_card j] at hb
    have hsum_eq : ∑ i ∈ Finset.univ.filter (· < j), (#(Y'_neg i) : ℝ) =
        ∑ i ∈ Finset.univ.filter (· < j), (#(Y_pos i) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hY_card i]
    have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
    linarith
  have hn_bound : ∀ (j : Fin m) (L : ℕ), 0 < L →
      (#(initialSegmentSums n ∩ Y_neg j) : ℝ) ≤
        (#(Y_neg j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
          4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ) := by
    let p'_cast : Fin #N → ZMod k := p' ∘ Fin.cast hcardP'.symm
    have his_eq : initialSegmentSums p'_cast = initialSegmentSums p' := by
      ext w
      simp only [mem_initialSegmentSums_iff]
      refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcardP'.symm i, ?_⟩,
        fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcardP' i, ?_⟩⟩
      · have h_eq : p'_cast = p' ∘ Fin.cast hcardP'.symm := rfl
        rw [h_eq, partialSum_fin_cast] at hi
        exact hi
      · have h_eq : p'_cast = p' ∘ Fin.cast hcardP'.symm := rfl
        rw [h_eq, partialSum_fin_cast]
        simpa using hi
    have hY_pos_img : ∀ i : Fin m, (Y'_pos i).image (-·) = Y_neg i := by
      intro i
      ext z
      simp only [Y'_pos, Finset.mem_image]
      exact ⟨fun ⟨w, ⟨u, hu, hwu⟩, hwz⟩ ↦ (by rw [← hwz, ← hwu, neg_neg]; exact hu),
        fun hz ↦ ⟨-z, ⟨z, hz, rfl⟩, neg_neg z⟩⟩
    have hY_card : ∀ i : Fin m, #(Y'_pos i) = #(Y_neg i) := fun i ↦
      Finset.card_image_of_injective (Y_neg i) neg_injective
    intro j L hL
    have hinter : #(initialSegmentSums n ∩ Y_neg j) = #(initialSegmentSums p' ∩ Y'_pos j) := by
      have hn_eq : n = fun i ↦ -(p'_cast i) := rfl
      rw [hn_eq, ← hY_pos_img j, card_initialSegmentSums_neg_inter p'_cast (Y'_pos j), his_eq]
    have hb := hbp' j L hL
    rw [← hinter, hY_card j] at hb
    have hsum_eq : ∑ i ∈ Finset.univ.filter (· < j), (#(Y'_pos i) : ℝ) =
        ∑ i ∈ Finset.univ.filter (· < j), (#(Y_neg i) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hY_card i]
    have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
    linarith
  let A : Finset ℤ := P.image ZMod.valMinAbs
  let B : Finset ℤ := N.image (fun y ↦ -y.valMinAbs)
  obtain ⟨hA_prop, hB_prop, hcardA, hcardB, hA_sum, hB_sum⟩ := liftPosNeg_properties hk P N hP hN
  have hp_sum_eq : ∑ r : Fin #P, (p r).valMinAbs = ∑ x ∈ A, x := by
    have hinj : Function.Injective (fun r : Fin #P ↦ (p r).valMinAbs) :=
      (valMinAbs_injective k).comp hp_ord.1
    have himg : Finset.univ.image (fun r : Fin #P ↦ (p r).valMinAbs) = A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
        exact Finset.mem_image_of_mem _ (hp_ord.2 r)
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcardA]
    rw [← himg, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
  have hn_sum_eq : ∑ s : Fin #N, -(n s).valMinAbs = ∑ y ∈ B, y := by
    have hinj : Function.Injective (fun s : Fin #N ↦ -(n s).valMinAbs) :=
      fun s₁ s₂ h ↦ hn_ord.1 (valMinAbs_injective k (neg_inj.mp h))
    have himg : Finset.univ.image (fun s : Fin #N ↦ -(n s).valMinAbs) = B := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨s, _, rfl⟩
        exact Finset.mem_image_of_mem _ (hn_ord.2 s)
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcardB]
    rw [← himg, Finset.sum_image (fun s₁ _ s₂ _ h ↦ hinj h)]
  refine ⟨p, n, hp_ord, hn_ord, hW_seq, hp_bound, hn_bound, ?_, ?_, ?_⟩
  · intro r
    let p_int : Fin #P → ℤ := fun t ↦ (p t).valMinAbs
    have hp_pos : ∀ t : Fin #P, 0 < p_int t := fun t ↦ (hP (p t) (hp_ord.2 t)).1
    have hpb := partialSum_pos_bounds p_int hp_pos r
    have hcoe : ((partialSum p_int r : ℤ) : ZMod k) = partialSum p r := by
      rw [← partialSum_intCast_zmod]
      congr 1
      ext t
      exact ZMod.coe_valMinAbs (p t)
    refine ⟨partialSum p_int r, hpb.1, ?_, hcoe⟩
    have hreal_le : ((partialSum p_int r : ℤ) : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by
      exact_mod_cast (hp_sum_eq ▸ hpb.2.1)
    linarith [hA_sum.2]
  · intro s
    let q_int : Fin #N → ℤ := fun t ↦ -(n t).valMinAbs
    have hq_pos : ∀ t : Fin #N, 0 < q_int t := fun t ↦ by
      have := (hN (n t) (hn_ord.2 t)).2
      dsimp only [q_int]
      omega
    have hpb := partialSum_pos_bounds q_int hq_pos s
    have hcoe : ((-partialSum q_int s : ℤ) : ZMod k) = partialSum n s := by
      rw [← partialSum_neg_intCast_zmod]
      congr 1
      ext t
      simp [q_int]
    refine ⟨-partialSum q_int s, ?_, ?_, hcoe⟩
    · have hreal_le : ((partialSum q_int s : ℤ) : ℝ) ≤ ((∑ y ∈ B, y : ℤ) : ℝ) := by
        exact_mod_cast (hn_sum_eq ▸ hpb.2.1)
      rw [Int.cast_neg]
      linarith [hB_sum.2]
    · omega
  · intro i
    let W_int : Fin (#P + 1 + #N) → ℤ := fun idx ↦ (revConcatMid p δ n idx).valMinAbs
    have hcoe : ((partialSum W_int i : ℤ) : ZMod k) = partialSum (revConcatMid p δ n) i := by
      rw [← partialSum_intCast_zmod]
      congr 1
      ext idx
      exact ZMod.coe_valMinAbs _
    have hp_int_pos : ∀ r : Fin #P, 0 < (p r).valMinAbs := fun r ↦ (hP (p r) (hp_ord.2 r)).1
    have hn_int_neg : ∀ s : Fin #N, (n s).valMinAbs < 0 := fun s ↦ (hN (n s) (hn_ord.2 s)).2
    have hδ_neg_r : (δ.valMinAbs : ℝ) < 0 := by exact_mod_cast hδ_neg
    have hδ_lo_r : -((k : ℝ) / 4) < (δ.valMinAbs : ℝ) := by
      rw [abs_of_neg hδ_neg_r] at hδ_lt
      linarith
    have hW_lo : ∀ idx : Fin (#P + 1 + #N),
        δ.valMinAbs - ∑ y ∈ B, y ≤ partialSum W_int idx := by
      intro idx
      rw [partialSum_eq_sum_filter]
      let midVal : Fin (#P + 1 + #N) → ℤ := fun t ↦ if t.1 = #P then δ.valMinAbs else 0
      let negVal : Fin (#P + 1 + #N) → ℤ := fun t ↦
        if h : ¬ t.1 < #P ∧ t.1 ≠ #P then (n ⟨t.1 - (#P + 1), by have := t.2; omega⟩).valMinAbs
        else 0
      have hterm : ∀ t ∈ Finset.univ.filter (· ≤ idx), midVal t + negVal t ≤ W_int t := by
        intro t _
        simp only [W_int, revConcatMid_apply, midVal, negVal]
        by_cases h1 : t.1 < #P
        · have h2 : t.1 ≠ #P := by omega
          simp [h1, h2, (hp_int_pos _).le]
        · by_cases h2 : t.1 = #P
          · simp [h2]
          · have h12 : ¬ t.1 < #P ∧ t.1 ≠ #P := ⟨h1, h2⟩
            simp [h1, h2]
      have hsum1 := Finset.sum_le_sum hterm
      have hmid_le : δ.valMinAbs ≤ ∑ t ∈ Finset.univ.filter (· ≤ idx), midVal t := by
        by_cases hmem : (⟨#P, by omega⟩ : Fin (#P + 1 + #N)) ∈ Finset.univ.filter (· ≤ idx)
        · rw [Finset.sum_eq_single ⟨#P, by omega⟩]
          · simp [midVal]
          · intro t _ hne
            have hval : t.1 ≠ #P := fun h ↦ hne (Fin.ext h)
            simp [midVal, hval]
          · intro hnot
            exact absurd hmem hnot
        · have hsum0 : ∑ t ∈ Finset.univ.filter (· ≤ idx), midVal t = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by
              have hval : t.1 ≠ #P := fun h ↦ by
                have htp : t = ⟨#P, by omega⟩ := Fin.ext h
                exact hmem (htp ▸ ht)
              simp [midVal, hval]
          omega
      have hneg_le : -(∑ y ∈ B, y) ≤ ∑ t ∈ Finset.univ.filter (· ≤ idx), negVal t := by
        have hsub_le : ∑ t ∈ Finset.univ.filter (· ≤ idx), (-negVal t) ≤ ∑ y ∈ B, y := by
          rw [← hn_sum_eq]
          let S_sub := (Finset.univ.filter (· ≤ idx)).filter (fun t : Fin (#P + 1 + #N) ↦
            ¬ t.1 < #P ∧ t.1 ≠ #P)
          have hsub_eq : ∑ t ∈ Finset.univ.filter (· ≤ idx), (-negVal t) =
              ∑ t ∈ S_sub, (-negVal t) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
            have hcond : ¬ (¬ t.1 < #P ∧ t.1 ≠ #P) := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
            dsimp only [negVal]
            rw [dite_eq_right hcond, neg_zero]
          have hsub_congr : ∑ t ∈ S_sub, (-negVal t) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin #N ↦
                  ∃ t ∈ S_sub, t.1 - (#P + 1) = s.1),
                -(n s).valMinAbs := by
            refine Finset.sum_bij
              (fun t ht ↦ ⟨t.1 - (#P + 1), by
                have h := (Finset.mem_filter.mp ht).2
                have := t.2
                omega⟩)
              (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, rfl⟩⟩)
              (fun t₁ ht₁ t₂ ht₂ hEq ↦ by
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                have hval : t₁.1 - (#P + 1) = t₂.1 - (#P + 1) := Fin.ext_iff.mp hEq
                exact Fin.ext (by omega))
              (fun s hs ↦ by
                obtain ⟨t, ht, hts⟩ := (Finset.mem_filter.mp hs).2
                exact ⟨t, ht, Fin.ext hts⟩)
              (fun t ht ↦ by
                have hcond : ¬ t.1 < #P ∧ t.1 ≠ #P := (Finset.mem_filter.mp ht).2
                dsimp only [negVal]
                rw [dite_eq_left hcond])
          rw [hsub_eq, hsub_congr]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun s _ _ ↦ by have := hn_int_neg s; omega
        have hneg_eq : ∑ t ∈ Finset.univ.filter (· ≤ idx), negVal t =
            -(∑ t ∈ Finset.univ.filter (· ≤ idx), (-negVal t)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring
        omega
      rw [Finset.sum_add_distrib] at hsum1
      omega
    have hW_hi : ∀ idx : Fin (#P + 1 + #N), partialSum W_int idx ≤ ∑ x ∈ A, x := by
      intro idx
      rw [partialSum_eq_sum_filter]
      let posVal : Fin (#P + 1 + #N) → ℤ := fun t ↦
        if h : t.1 < #P then (p ⟨#P - 1 - t.1, by have := t.2; omega⟩).valMinAbs else 0
      have hterm : ∀ t ∈ Finset.univ.filter (· ≤ idx), W_int t ≤ posVal t := by
        intro t _
        simp only [W_int, revConcatMid_apply, posVal]
        split_ifs
        · exact le_rfl
        · exact hδ_neg.le
        · exact (hn_int_neg _).le
      have hsum1 := Finset.sum_le_sum hterm
      have hpos_le : ∑ t ∈ Finset.univ.filter (· ≤ idx), posVal t ≤ ∑ x ∈ A, x := by
        rw [← hp_sum_eq]
        let S_sub := (Finset.univ.filter (· ≤ idx)).filter (fun t : Fin (#P + 1 + #N) ↦ t.1 < #P)
        have hsub_eq : ∑ t ∈ Finset.univ.filter (· ≤ idx), posVal t = ∑ t ∈ S_sub, posVal t := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
          have hcond : ¬ t.1 < #P := fun h ↦ hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
          dsimp only [posVal]
          rw [dite_eq_right hcond]
        have himg_eq : ∑ t ∈ S_sub, posVal t =
            ∑ r ∈ Finset.univ.filter (fun r : Fin #P ↦
                ∃ t ∈ S_sub, #P - 1 - t.1 = r.1),
              (p r).valMinAbs := by
          refine Finset.sum_bij
            (fun t ht ↦ ⟨#P - 1 - t.1, by
              have h := (Finset.mem_filter.mp ht).2
              omega⟩)
            (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, rfl⟩⟩)
            (fun t₁ ht₁ t₂ ht₂ hEq ↦ by
              have ht1_lt : t₁.1 < #P := (Finset.mem_filter.mp ht₁).2
              have ht2_lt : t₂.1 < #P := (Finset.mem_filter.mp ht₂).2
              have hval : #P - 1 - t₁.1 = #P - 1 - t₂.1 := Fin.ext_iff.mp hEq
              exact Fin.ext (by omega))
            (fun r hr ↦ by
              obtain ⟨t, ht, htr⟩ := (Finset.mem_filter.mp hr).2
              exact ⟨t, ht, Fin.ext htr⟩)
            (fun t ht ↦ by
              have ht_lt : t.1 < #P := (Finset.mem_filter.mp ht).2
              simp only [posVal, ht_lt, ↓reduceDIte])
        rw [hsub_eq, himg_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun r _ _ ↦ (hp_int_pos r).le
      omega
    refine ⟨partialSum W_int i, ?_, ?_, hcoe⟩
    · have hlo_r : ((δ.valMinAbs - ∑ y ∈ B, y : ℤ) : ℝ) ≤ ((partialSum W_int i : ℤ) : ℝ) := by
        exact_mod_cast hW_lo i
      rw [Int.cast_sub] at hlo_r
      linarith [hB_sum.2]
    · have hhi_r : ((partialSum W_int i : ℤ) : ℝ) ≤ ((∑ x ∈ A, x : ℤ) : ℝ) := by
        exact_mod_cast hW_hi i
      linarith [hA_sum.2]

end Papers.arxiv_2602_19989
