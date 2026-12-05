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

public import Papers.arxiv_2606_30208.Analytic
import PaperLib.Combinatorics.Enumerative.Partition

/-!
# Even-Companion Overpartitions, Ordinary Partitions, and Unilateral Pentagonal Identity

Combinatorial overpartition interpretations, the free overline-toggling involution on the largest
part, the unilateral pentagonal identity, ordinary partition generating functions for $a_e(N)$,
and the $N = 6$ evaluation for George E. Andrews and Mohamed El Bachraoui,
*"On a two-color partition series and its companions"* (`arXiv:2606.30208`), formalized under
standard Lean axioms.

## Main declarations

* `coeff_invOfUnit_qPochhammer_eq_card_restricted`: generating function $(q; q)_k^{-1}$ for
  ordinary partitions into parts at most $k$.
* `card_teOverpartitions_eq_two_mul_beCount`, `teCount_eq_card_teOverpartitions`,
  `teCount_eq_two_mul_beCount`, `even_teCount_of_pos`: overpartition interpretation of $t_e(N)$
  and free overline-toggling involution on the largest part.
* `hasSum_qPochInf_pentagonal`, `qPochInf_X_eq_sum_pentagonal`, `PSeries_sub_qPochInf_eq`,
  `TeSeries_sub_one_eq`, `aeSeries`, `two_mul_aeSeries_eq`, `two_mul_aeCount_eq_teCount`,
  `aeCount_eq_beCount`, `aeCount_eq_teCount_div_two`, `beCount_eq_teCount_div_two`,
  `teCount_six`, `beCount_six`, `aeCount_six`: unilateral pentagonal identity, ordinary partition
  generating function for $a_e(N)$, equality $a_e(N) = b_e(N) = t_e(N)/2$, and the $N = 6$
  evaluation.

## Source correspondence

Corresponds to `arXiv:2606.30208`:
* Section 2 (`pentagonal`): `hasSum_qPochInf_pentagonal`, `qPochInf_X_eq_sum_pentagonal`.
* Section 3 (`sec:partition-identities`, `def:A-B`, `te-be`, `rem:Te-example`,
  `thm:Te-partitions`) and Section 9 (`sec:proof-Te-part`, `Te-minus-one`): all partition and
  overpartition results for $t_e(N)$, $b_e(N)$, and $a_e(N)$.
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Private Algebraic, Cutoff, and Partition-Generating Helpers -/

section Helpers

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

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

private lemma hasSum_mk_coeff {R : Type*} [CommRing R] [TopologicalSpace R] (a : ℕ → R) :
    HasSum (fun n : ℕ ↦ C (a n) * (X : R⟦X⟧) ^ n) (PowerSeries.mk a) := by
  have h := hasSum_of_cutoff (fun n : ℕ ↦ C (a n) * (X : R⟦X⟧) ^ n) fun d n hn ↦
    dvd_mul_of_dvd_right (pow_dvd_pow X hn) _
  have heq : PowerSeries.mk (fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), C (a n) * X ^ n)) =
      PowerSeries.mk a := by
    ext d; rw [coeff_mk, coeff_mk, map_sum, Finset.sum_eq_single d]
    · simp [coeff_X_pow]
    · intro b _ hbd; simp [coeff_X_pow, hbd.symm]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rwa [heq] at h

private lemma coeff_cutoff_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : d + 1 ≤ N) :
    coeff d (PowerSeries.mk fun k ↦ coeff k (∑ n ∈ Finset.range (k + 1), f n)) =
      coeff d (∑ n ∈ Finset.range N, f n) := by
  have hzero : coeff d (∑ n ∈ Finset.range N \ Finset.range (d + 1), f n) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact X_pow_dvd_iff.mp (hf d n (by omega)) d (Nat.lt_succ_self d)
  rw [coeff_mk, ← Finset.sum_sdiff (Finset.range_mono hd), map_add, hzero, zero_add]

private lemma sum_range_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ r ∈ Finset.range (2 * N), f r = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Generating function $(q; q)_k^{-1} = \sum_{n \ge 0} p(n; \text{parts} \le k) q^n$ for
ordinary partitions into parts at most $k$. -/
theorem coeff_invOfUnit_qPochhammer_eq_card_restricted (k : ℕ) :
    ∀ n : ℕ, coeff n (invOfUnit (qPochhammer (X : ℤ⟦X⟧) X k) 1) =
      ((Nat.Partition.restricted n (· ≤ k)).card : ℤ) := by
  induction k with
  | zero =>
    intro n
    rw [qPochhammer_zero, invOfUnit_one_eq_of_mul_eq (by simp) (one_mul 1), coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte]
      have hsub : Nat.Partition.restricted 0 (· ≤ 0) = {default} := by
        ext p; simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim p default, fun _ x hx ↦ by
          rw [Nat.Partition.partition_zero_parts p] at hx; cases hx⟩
      rw [hsub, Finset.card_singleton]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      have hemp : Nat.Partition.restricted n (· ≤ 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne : p.parts ≠ 0 := fun h0 ↦ hn (by rw [← p.parts_sum, h0, Multiset.sum_zero])
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        exact absurd (hp x hx) (not_le_of_gt (p.parts_pos hx))
      rw [hemp]; rfl
  | succ k ih =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      have hcc_k : constantCoeff (qPochhammer (X : ℤ⟦X⟧) X k) = 1 :=
        cc_qPochhammer X constantCoeff_X k
      have hcc_s : constantCoeff (qPochhammer (X : ℤ⟦X⟧) X (k + 1)) = 1 :=
        cc_qPochhammer X constantCoeff_X (k + 1)
      have hstep : invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (k + 1)) 1 =
          invOfUnit (qPochhammer X X k) 1 +
            X ^ (k + 1) * invOfUnit (qPochhammer X X (k + 1)) 1 := by
        have hmul : (qPochhammer (X : ℤ⟦X⟧) X k * (1 - X ^ (k + 1))) *
            invOfUnit (qPochhammer X X (k + 1)) 1 = 1 := by
          trans qPochhammer (X : ℤ⟦X⟧) X (k + 1) * invOfUnit (qPochhammer X X (k + 1)) 1
          · congr 1; rw [qPochhammer_succ_right, ← pow_succ']
          · exact mul_invOfUnit _ 1 hcc_s
        have hmul2 := congrArg (invOfUnit (qPochhammer (X : ℤ⟦X⟧) X k) 1 * ·) hmul
        rw [mul_one, ← mul_assoc, ← mul_assoc, invOfUnit_mul _ 1 hcc_k, one_mul, sub_mul,
          one_mul, sub_eq_iff_eq_add] at hmul2
        exact hmul2
      rw [hstep, map_add, ih n, coeff_X_pow_mul']
      classical
      conv_rhs =>
        rw [← Finset.card_filter_add_card_filter_not
          (s := Nat.Partition.restricted n (· ≤ k + 1))
          (p := fun p : Nat.Partition n ↦ k + 1 ∈ p.parts), add_comm]
      have hnot : (Nat.Partition.restricted n (· ≤ k + 1)).filter
          (fun p : Nat.Partition n ↦ k + 1 ∉ p.parts) = Nat.Partition.restricted n (· ≤ k) := by
        ext p; simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨h1, h2⟩ x hx ↦ Nat.lt_succ_iff.mp (lt_of_le_of_ne (h1 x hx) fun hxk ↦ ?_),
          fun h1 ↦ ⟨fun x hx ↦ (h1 x hx).trans (Nat.le_succ k),
            fun hc ↦ absurd (h1 _ hc) (by omega)⟩⟩
        have hxk' : k + 1 = x := by omega
        exact h2 (hxk' ▸ hx)
      rw [hnot, Nat.cast_add]
      congr 1
      by_cases hkn : k + 1 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, ihn (n - (k + 1)) (by omega)]
        congr 1
        refine (Finset.card_bij
          (fun p hp ↦ Nat.Partition.partitionWithPartEquiv (by omega) hkn
            ⟨p, (Finset.mem_filter.mp hp).2⟩)
          (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)).symm
        · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp ⊢
          intro x hx
          rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
          exact hp.1 x (Multiset.mem_of_mem_erase hx)
        · exact congrArg Subtype.val
            ((Nat.Partition.partitionWithPartEquiv (by omega) hkn).injective h)
        · refine ⟨((Nat.Partition.partitionWithPartEquiv (by omega) hkn).symm q).1, ?_,
            (Nat.Partition.partitionWithPartEquiv (by omega) hkn).apply_symm_apply q⟩
          simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq ⊢
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hx
            rcases hx with rfl | hx
            · exact le_rfl
            · exact hq x hx
          · rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
            exact Multiset.mem_cons_self _ _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
        have hemp : (Nat.Partition.restricted n (· ≤ k + 1)).filter
            (fun p : Nat.Partition n ↦ k + 1 ∈ p.parts) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have hle := Nat.Partition.le_of_mem_parts (Finset.mem_filter.mp hp).2
          omega
        rw [hemp]; rfl

end Helpers

/-! ### Overpartition Interpretation of $t_e(N)$ and Free Involution -/

section TeOverpartitions

private def maxPart {N : ℕ} (p : Nat.Partition N) : ℕ := p.parts.toFinset.sup id

private lemma maxPart_eq_of_isMax {N M : ℕ} {p : Nat.Partition N}
    (hmem : M ∈ p.parts) (hle : ∀ y ∈ p.parts, y ≤ M) : maxPart p = M :=
  le_antisymm (Finset.sup_le fun y hy ↦ hle y (Multiset.mem_toFinset.mp hy))
    (Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hmem))

private def toggleMaxOverline {N : ℕ} (x : Nat.Partition N × Finset ℕ) :
    Nat.Partition N × Finset ℕ :=
  (x.1, if maxPart x.1 ∈ x.2 then x.2.erase (maxPart x.1) else insert (maxPart x.1) x.2)

private lemma toggleMaxOverline_involutive {N : ℕ} (x : Nat.Partition N × Finset ℕ) :
    toggleMaxOverline (toggleMaxOverline x) = x := by
  rcases x with ⟨p, S⟩
  simp only [toggleMaxOverline]
  by_cases h : maxPart p ∈ S <;> simp [h]

private lemma mem_beOverpartitions_iff_te_and_notMem {N : ℕ}
    {x : Nat.Partition N × Finset ℕ} :
    x ∈ beOverpartitions N ↔ x ∈ teOverpartitions N ∧ maxPart x.1 ∉ x.2 := by
  rw [mem_beOverpartitions, mem_teOverpartitions]
  refine ⟨fun ⟨ho, ⟨M, hM, hev, hnS, hle⟩, hevS, hodd⟩ ↦ ?_,
    fun ⟨⟨ho, ⟨M, hM, hev, hle⟩, hevS, hodd⟩, hnmax⟩ ↦ ?_⟩
  · rw [maxPart_eq_of_isMax hM hle]
    exact ⟨⟨ho, ⟨M, hM, hev, hle⟩, hevS, hodd⟩, hnS⟩
  · rw [maxPart_eq_of_isMax hM hle] at hnmax
    exact ⟨ho, ⟨M, hM, hev, hnmax, hle⟩, hevS, hodd⟩

private lemma toggleMaxOverline_mem_teOverpartitions {N : ℕ}
    {x : Nat.Partition N × Finset ℕ} (hx : x ∈ teOverpartitions N) :
    toggleMaxOverline x ∈ teOverpartitions N := by
  rw [mem_teOverpartitions] at hx ⊢
  obtain ⟨ho, ⟨M, hM, hevM, hle⟩, hevS, hodd⟩ := hx
  have hmax : maxPart x.1 = M := maxPart_eq_of_isMax hM hle
  rw [Nat.Partition.isOverpartition_iff] at ho ⊢
  refine ⟨?_, ⟨M, hM, hevM, hle⟩, ?_, hodd⟩
  · dsimp only [toggleMaxOverline]; rw [hmax]
    split_ifs with hMS
    · exact (Finset.erase_subset M x.2).trans ho
    · exact Finset.insert_subset (Multiset.mem_toFinset.mpr hM) ho
  · dsimp only [toggleMaxOverline]; rw [hmax]
    intro y hy; split_ifs at hy with hMS
    · exact hevS y (Finset.mem_of_mem_erase hy)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hevM
      · exact hevS y hy

private lemma card_teOverpartitions_filter_maxPart_eq_two_mul (N M : ℕ) :
    ((teOverpartitions N).filter fun x ↦ maxPart x.1 = M).card =
      2 * ((beOverpartitions N).filter fun x ↦ maxPart x.1 = M).card := by
  set S_te := (teOverpartitions N).filter fun x ↦ maxPart x.1 = M
  set S_be := (beOverpartitions N).filter fun x ↦ maxPart x.1 = M
  have hpart := (Finset.card_filter_add_card_filter_not (s := S_te)
    (p := fun x : Nat.Partition N × Finset ℕ ↦ maxPart x.1 ∉ x.2)).symm
  have h1 : S_te.filter (fun x ↦ maxPart x.1 ∉ x.2) = S_be := by
    ext x; simp only [S_te, S_be, Finset.mem_filter, mem_beOverpartitions_iff_te_and_notMem]
    tauto
  have h2 : (S_te.filter fun x ↦ ¬ maxPart x.1 ∉ x.2).card = S_be.card := by
    refine Finset.card_bij (fun x _ ↦ toggleMaxOverline x) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ by
        rw [← toggleMaxOverline_involutive x₁, ← toggleMaxOverline_involutive x₂, h])
      (fun y hy ↦ ⟨toggleMaxOverline y, ?_, toggleMaxOverline_involutive y⟩)
    · simp only [S_te, S_be, Finset.mem_filter, not_not,
        mem_beOverpartitions_iff_te_and_notMem] at hx ⊢
      refine ⟨⟨toggleMaxOverline_mem_teOverpartitions hx.1.1, ?_⟩, hx.1.2⟩
      dsimp only [toggleMaxOverline]; simp [hx.2]
    · simp only [S_te, S_be, Finset.mem_filter, not_not,
        mem_beOverpartitions_iff_te_and_notMem] at hy ⊢
      refine ⟨⟨toggleMaxOverline_mem_teOverpartitions hy.1.1, hy.2⟩, ?_⟩
      dsimp only [toggleMaxOverline]; simp [hy.1.2]
  rw [hpart, h1, h2, two_mul]

/-- Toggling the overline status of the unique largest part defines a free involution on
`teOverpartitions N`, yielding `#(teOverpartitions N) = 2 * beCount N`. -/
theorem card_teOverpartitions_eq_two_mul_beCount (N : ℕ) :
    (teOverpartitions N).card = 2 * beCount N := by
  rw [beCount_def]
  have h1 : (teOverpartitions N).card =
      ∑ M ∈ Finset.range (N + 1),
        ((teOverpartitions N).filter fun x ↦ maxPart x.1 = M).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hx ↦ ⟨maxPart x.1, ?_, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      obtain ⟨_, ⟨M, hM, _, hle⟩, _⟩ := mem_teOverpartitions.mp hx
      rw [maxPart_eq_of_isMax hM hle]
      exact Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hM)
    · intro M₁ _ M₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂; rw [Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  have h2 : (beOverpartitions N).card =
      ∑ M ∈ Finset.range (N + 1),
        ((beOverpartitions N).filter fun x ↦ maxPart x.1 = M).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hx ↦ ⟨maxPart x.1, ?_, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      obtain ⟨_, ⟨M, hM, _, _, hle⟩, _⟩ := mem_beOverpartitions.mp hx
      rw [maxPart_eq_of_isMax hM hle]
      exact Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hM)
    · intro M₁ _ M₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂; rw [Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ card_teOverpartitions_filter_maxPart_eq_two_mul N M

private lemma prod_one_add_X_pow_Icc (K : ℕ) :
    ∏ i ∈ Finset.range K, (1 + (X : ℤ⟦X⟧) ^ (i + 1)) =
      ∑ T ∈ (Finset.Icc 1 K).powerset, (X : ℤ⟦X⟧) ^ (T.sum id) := by
  induction K with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := by simp
    rw [Finset.range_zero, Finset.prod_empty, hemp, Finset.powerset_empty,
      Finset.sum_singleton, Finset.sum_empty, pow_zero]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    have hdisj : Disjoint (Finset.Icc 1 K).powerset
        ((Finset.Icc 1 K).powerset.image (insert (K + 1))) := by
      rw [Finset.disjoint_left]; intro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact hnot (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self _ _))
    rw [Finset.prod_range_succ, ih, hIcc, Finset.powerset_insert, Finset.sum_union hdisj,
      mul_add, mul_one, Finset.sum_mul]
    congr 1
    rw [Finset.sum_image (fun T₁ h₁ T₂ h₂ h ↦ by
      have h1 : K + 1 ∉ T₁ := fun hc ↦ hnot (Finset.mem_powerset.mp h₁ hc)
      have h2 : K + 1 ∉ T₂ := fun hc ↦ hnot (Finset.mem_powerset.mp h₂ hc)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h])]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hnotT : K + 1 ∉ T := fun hc ↦ hnot (Finset.mem_powerset.mp hT hc)
    rw [Finset.sum_insert hnotT, id_eq, ← pow_add, add_comm]

private lemma coeff_invOfUnit_even_qPochhammer (m b : ℕ) :
    coeff b (invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1) =
      if Even b then ((Nat.Partition.restricted (b / 2) (· ≤ m)).card : ℤ) else 0 := by
  have hexp_poch : expand 2 (by decide) (qPochhammer (X : ℤ⟦X⟧) X m) =
      qPochhammer (X ^ 2) (X ^ 2) m := by
    rw [qPochhammer_def, qPochhammer_def, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [expand_X]
  have hcc : constantCoeff (qPochhammer (X : ℤ⟦X⟧) X m) = 1 :=
    cc_qPochhammer X constantCoeff_X m
  have hexp_inv : invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1 =
      expand 2 (by decide) (invOfUnit (qPochhammer X X m) 1) := by
    refine invOfUnit_one_eq_of_mul_eq (cc_qPochhammer (X ^ 2) (by simp) m) ?_
    rw [← hexp_poch, ← map_mul, mul_invOfUnit _ 1 hcc, map_one]
  rw [hexp_inv, PowerSeries.coeff_expand]
  by_cases hdiv : 2 ∣ b
  · have hev : Even b := even_iff_two_dvd.mpr hdiv
    simp only [hdiv, hev, ↓reduceIte, coeff_invOfUnit_qPochhammer_eq_card_restricted]
  · have hnev : ¬ Even b := fun hev ↦ hdiv (even_iff_two_dvd.mp hev)
    simp [hdiv, hnev]

private lemma coeff_teSummand_eq_two_mul_card_be (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    coeff N (qPochhammer (-1 : ℤ⟦X⟧) X (2 * m) * X ^ (2 * m) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) =
      2 * (((beOverpartitions N).filter fun x ↦ maxPart x.1 = 2 * m).card : ℤ) := by
  classical
  have hpoch : qPochhammer (-1 : ℤ⟦X⟧) X (2 * m) =
      2 * ∑ T ∈ (Finset.Icc 1 (2 * m - 1)).powerset, (X : ℤ⟦X⟧) ^ (T.sum id) := by
    rw [qPochhammer_def, show 2 * m = (2 * m - 1) + 1 by omega, Finset.prod_range_succ']
    have h0 : (1 - (-1 : ℤ⟦X⟧) * X ^ 0) = 2 := by norm_num
    have hrest : (∏ i ∈ Finset.range (2 * m - 1), (1 - (-1 : ℤ⟦X⟧) * X ^ (i + 1))) =
        ∏ i ∈ Finset.range (2 * m - 1), (1 + (X : ℤ⟦X⟧) ^ (i + 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [h0, hrest, prod_one_add_X_pow_Icc, show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega, mul_comm]
  have halg : qPochhammer (-1 : ℤ⟦X⟧) X (2 * m) * X ^ (2 * m) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1 =
      2 * ∑ T ∈ (Finset.Icc 1 (2 * m - 1)).powerset,
        X ^ (2 * m + T.sum id) * invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1 := by
    rw [hpoch, mul_assoc (2 : ℤ⟦X⟧), mul_assoc (2 : ℤ⟦X⟧)]; congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [pow_add]; ring
  rw [halg, show (2 : ℤ⟦X⟧) = C 2 by simp only [map_ofNat], coeff_C_mul, map_sum]
  congr 1
  set P_set := ((Finset.Icc 1 (2 * m - 1)).powerset.filter fun T ↦
    2 * m + T.sum id ≤ N ∧ Even (N - (2 * m + T.sum id))).sigma
    fun T ↦ Nat.Partition.restricted ((N - (2 * m + T.sum id)) / 2) (· ≤ m)
  have hsum_eq : (∑ T ∈ (Finset.Icc 1 (2 * m - 1)).powerset,
      coeff N ((X : ℤ⟦X⟧) ^ (2 * m + T.sum id) *
        invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1)) =
      (P_set.card : ℤ) := by
    rw [Finset.card_sigma, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.Icc 1 (2 * m - 1)).powerset)
      (p := fun T ↦ 2 * m + T.sum id ≤ N ∧ Even (N - (2 * m + T.sum id)))]
    have hzero : ∑ T ∈ (Finset.Icc 1 (2 * m - 1)).powerset.filter
        (fun T ↦ ¬ (2 * m + T.sum id ≤ N ∧ Even (N - (2 * m + T.sum id)))),
        coeff N ((X : ℤ⟦X⟧) ^ (2 * m + T.sum id) *
          invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [Finset.mem_filter] at hT
      rw [coeff_X_pow_mul']
      split_ifs with hle
      · rw [coeff_invOfUnit_even_qPochhammer,
          ite_eq_right_iff.mpr fun hev ↦ absurd ⟨hle, hev⟩ hT.2]
      · rfl
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_filter] at hT
    rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hT.2.1 h,
      coeff_invOfUnit_even_qPochhammer, ite_eq_left_iff.mpr fun h ↦ absurd hT.2.2 h]
  rw [hsum_eq]; congr 1
  let mkPart (T : Finset ℕ) (μ : Nat.Partition ((N - (2 * m + T.sum id)) / 2))
      (hT : 2 * m + T.sum id ≤ N ∧ Even (N - (2 * m + T.sum id)))
      (hTsub : T ⊆ Finset.Icc 1 (2 * m - 1)) : Nat.Partition N :=
    { parts := (2 * m) ::ₘ (T.val + μ.parts.map (2 * ·))
      parts_pos := fun {y} hy ↦ by
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        · rcases Multiset.mem_add.mp hy with hyT | hyμ
          · have := (Finset.mem_Icc.mp (hTsub hyT)).1; omega
          · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hyμ
            have := μ.parts_pos hz; omega
      parts_sum := by
        rw [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_map_mul_left]
        have hμs : (μ.parts.map fun i ↦ i).sum = μ.parts.sum := by simp
        have hTs : T.val.sum = T.sum id := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
        have h2d : 2 * ((N - (2 * m + T.sum id)) / 2) = N - (2 * m + T.sum id) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp hT.2)
        rw [hμs, μ.parts_sum, hTs, h2d]; omega }
  refine Finset.card_bij
    (fun z hz ↦ (mkPart z.1 z.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).2
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).1),
      z.1.filter Even))
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hT_mem, hμ⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hT_pow, hT_cond⟩ := Finset.mem_filter.mp hT_mem
    have hT_sub := Finset.mem_powerset.mp hT_pow
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    set p := mkPart z.1 z.2 hT_cond hT_sub
    have hp_max : ∀ y ∈ p.parts, y ≤ 2 * m := fun y hy ↦ by
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · rcases Multiset.mem_add.mp hy with hyT | hyμ
        · have := (Finset.mem_Icc.mp (hT_sub hyT)).2; omega
        · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hyμ
          have := hμ u hu; omega
    have hp_mem : 2 * m ∈ p.parts := Multiset.mem_cons_self _ _
    refine Finset.mem_filter.mpr ⟨mem_beOverpartitions.mpr ⟨?_, ?_, ?_, ?_⟩,
      maxPart_eq_of_isMax hp_mem hp_max⟩
    · rw [Nat.Partition.isOverpartition_iff]
      intro y hy; rw [Multiset.mem_toFinset]
      exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Finset.mem_filter.mp hy).1))
    · refine ⟨2 * m, hp_mem, ⟨m, by ring⟩, fun hc ↦ ?_, hp_max⟩
      have := (Finset.mem_Icc.mp (hT_sub (Finset.mem_filter.mp hc).1)).2; omega
    · exact fun y hy ↦ (Finset.mem_filter.mp hy).2
    · intro y hy_odd
      have hne2m : y ≠ 2 * m := fun h ↦ by
        rw [h] at hy_odd; exact Nat.not_even_iff_odd.mpr hy_odd ⟨m, by ring⟩
      have hnot_map : y ∉ z.2.parts.map (2 * ·) := fun hc ↦ by
        obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hc
        exact Nat.not_even_iff_odd.mpr hy_odd ⟨u, by ring⟩
      change Multiset.count y ((2 * m) ::ₘ (z.1.val + z.2.parts.map (2 * ·))) ≤ 1
      rw [Multiset.count_cons_of_ne hne2m, Multiset.count_add,
        Multiset.count_eq_zero_of_notMem hnot_map, add_zero]
      exact Multiset.nodup_iff_count_le_one.mp z.1.nodup y
  · rcases z₁ with ⟨T₁, μ₁⟩; rcases z₂ with ⟨T₂, μ₂⟩
    obtain ⟨hp_eq, hS_eq⟩ := Prod.mk.inj h
    have hparts : (2 * m) ::ₘ (T₁.val + μ₁.parts.map (2 * ·)) =
        (2 * m) ::ₘ (T₂.val + μ₂.parts.map (2 * ·)) := congrArg Nat.Partition.parts hp_eq
    have hT_eq : T₁ = T₂ := by
      ext y
      rcases Nat.even_or_odd y with hev | hodd
      · have h1 : y ∈ T₁ ↔ y ∈ T₁.filter Even := ⟨fun hy ↦ Finset.mem_filter.mpr ⟨hy, hev⟩,
          fun hy ↦ (Finset.mem_filter.mp hy).1⟩
        have h2 : y ∈ T₂ ↔ y ∈ T₂.filter Even := ⟨fun hy ↦ Finset.mem_filter.mpr ⟨hy, hev⟩,
          fun hy ↦ (Finset.mem_filter.mp hy).1⟩
        rw [h1, h2, hS_eq]
      · have hne2m : y ≠ 2 * m := fun hc ↦ by
          rw [hc] at hodd; exact Nat.not_even_iff_odd.mpr hodd ⟨m, by ring⟩
        have hcnt := congrArg (Multiset.count y) hparts
        have hm1 : y ∉ μ₁.parts.map (2 * ·) := fun hc ↦ by
          obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hc
          exact Nat.not_even_iff_odd.mpr hodd ⟨u, by ring⟩
        have hm2 : y ∉ μ₂.parts.map (2 * ·) := fun hc ↦ by
          obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hc
          exact Nat.not_even_iff_odd.mpr hodd ⟨u, by ring⟩
        rw [Multiset.count_cons_of_ne hne2m, Multiset.count_cons_of_ne hne2m,
          Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero_of_notMem hm1,
          Multiset.count_eq_zero_of_notMem hm2, add_zero, add_zero] at hcnt
        by_cases hy1 : y ∈ T₁
        · rw [Multiset.count_eq_one_of_mem T₁.nodup hy1] at hcnt
          by_cases hy2 : y ∈ T₂
          · exact iff_of_true hy1 hy2
          · rw [Multiset.count_eq_zero_of_notMem (show y ∉ T₂.val from hy2)] at hcnt
            omega
        · rw [Multiset.count_eq_zero_of_notMem (show y ∉ T₁.val from hy1)] at hcnt
          by_cases hy2 : y ∈ T₂
          · rw [Multiset.count_eq_one_of_mem T₂.nodup hy2] at hcnt
            omega
          · exact iff_of_false hy1 hy2
    subst hT_eq
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext1
    have hadd : T₁.val + μ₁.parts.map (2 * ·) = T₁.val + μ₂.parts.map (2 * ·) :=
      (Multiset.cons_inj_right (2 * m)).mp hparts
    exact Multiset.map_injective (fun a b hab ↦ by omega) (add_left_cancel hadd)
  · rcases x with ⟨p, S⟩
    obtain ⟨hx_be, hmax_eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨ho, ⟨M, hM, _, hnMS, hM_le⟩, hevS, hodd⟩ := mem_beOverpartitions.mp hx_be
    rw [maxPart_eq_of_isMax hM hM_le] at hmax_eq
    subst hmax_eq
    rw [Nat.Partition.isOverpartition_iff] at ho
    let T : Finset ℕ := S ∪ (p.parts.filter Odd).toFinset
    have hT_sub : T ⊆ Finset.Icc 1 (2 * m - 1) := fun y hy ↦ by
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hy with hyS | hyO
      · have hyp : y ∈ p.parts := Multiset.mem_toFinset.mp (ho hyS)
        have hne : y ≠ 2 * m := fun hc ↦ hnMS (hc ▸ hyS)
        exact ⟨p.parts_pos hyp, by have := hM_le y hyp; omega⟩
      · rw [Multiset.mem_toFinset, Multiset.mem_filter] at hyO
        have hne : y ≠ 2 * m := fun hc ↦ by
          rw [hc] at hyO; exact Nat.not_even_iff_odd.mpr hyO.2 ⟨m, by ring⟩
        exact ⟨p.parts_pos hyO.1, by have := hM_le y hyO.1; omega⟩
    have hTF_eq : T.filter Even = S := by
      ext y; simp only [T, Finset.mem_filter, Finset.mem_union, Multiset.mem_toFinset,
        Multiset.mem_filter]
      refine ⟨fun ⟨hy, hev⟩ ↦ ?_, fun hyS ↦ ⟨Or.inl hyS, hevS y hyS⟩⟩
      rcases hy with hyS | ⟨_, hodd_y⟩
      · exact hyS
      · exact absurd hev (Nat.not_even_iff_odd.mpr hodd_y)
    have hU_le : (2 * m) ::ₘ T.val ≤ p.parts := by
      rw [Multiset.le_iff_count]; intro y
      by_cases hy2m : y = 2 * m
      · subst hy2m
        have hnotT : 2 * m ∉ T := fun hc ↦ by have := (Finset.mem_Icc.mp (hT_sub hc)).2; omega
        rw [Multiset.count_cons_self,
          Multiset.count_eq_zero_of_notMem (show 2 * m ∉ T.val from hnotT), zero_add]
        exact Multiset.count_pos.mpr hM
      · rw [Multiset.count_cons_of_ne hy2m]
        by_cases hyT : y ∈ T
        · rw [Multiset.count_eq_one_of_mem T.nodup hyT]
          apply Multiset.count_pos.mpr
          rcases Finset.mem_union.mp hyT with hyS | hyO
          · exact Multiset.mem_toFinset.mp (ho hyS)
          · exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hyO)).1
        · rw [Multiset.count_eq_zero_of_notMem (show y ∉ T.val from hyT)]
          exact Nat.zero_le _
    set R := p.parts - ((2 * m) ::ₘ T.val)
    have hUR : ((2 * m) ::ₘ T.val) + R = p.parts := add_tsub_cancel_of_le hU_le
    have hR_mem : ∀ r ∈ R, r ∈ p.parts := fun r hr ↦
      Multiset.mem_of_le (Multiset.sub_le_self _ _) hr
    have hR_even : ∀ r ∈ R, Even r := fun r hr ↦ by
      rcases Nat.even_or_odd r with hev | hodd_r
      · exact hev
      · exfalso
        have hrT : r ∈ T := Finset.mem_union.mpr (Or.inr
          (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hR_mem r hr, hodd_r⟩)))
        have hrne : r ≠ 2 * m := fun hc ↦ by
          rw [hc] at hodd_r; exact Nat.not_even_iff_odd.mpr hodd_r ⟨m, by ring⟩
        have hcR : Multiset.count r R = 0 := by
          dsimp only [R]
          rw [Multiset.count_sub, Multiset.count_cons_of_ne hrne,
            Multiset.count_eq_one_of_mem T.nodup hrT]
          have hcnt := hodd r hodd_r
          dsimp only at hcnt
          omega
        exact absurd (Multiset.count_pos.mpr hr) (by omega)
    have hR_map : (R.map (· / 2)).map (2 * ·) = R := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun r hr ↦
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (hR_even r hr))).trans (Multiset.map_id R)
    have hsum_UR : 2 * m + T.sum id + R.sum = N := by
      have hs := congrArg Multiset.sum hUR
      rw [Multiset.sum_add, Multiset.sum_cons, p.parts_sum] at hs
      have hTs : T.val.sum = T.sum id := by
        rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
      omega
    have hR_sum_two : R.sum = 2 * (R.map (· / 2)).sum := by
      conv_lhs => rw [← hR_map, Multiset.sum_map_mul_left]
      simp
    have hT_cond : 2 * m + T.sum id ≤ N ∧ Even (N - (2 * m + T.sum id)) :=
      ⟨by omega, ⟨(R.map (· / 2)).sum, by omega⟩⟩
    let μ : Nat.Partition ((N - (2 * m + T.sum id)) / 2) :=
      { parts := R.map (· / 2)
        parts_pos := fun {u} hu ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hu
          obtain ⟨k, hk⟩ := hR_even r hr
          have := p.parts_pos (hR_mem r hr); omega
        parts_sum := by omega }
    have hμ_mem : μ ∈ Nat.Partition.restricted ((N - (2 * m + T.sum id)) / 2) (· ≤ m) := by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hu
      have := hM_le r (hR_mem r hr); omega
    refine ⟨⟨T, μ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hT_sub, hT_cond⟩, hμ_mem⟩, ?_⟩
    refine Prod.ext ?_ hTF_eq
    ext1
    change (2 * m) ::ₘ (T.val + (R.map (· / 2)).map (2 * ·)) = p.parts
    rw [hR_map, ← Multiset.cons_add, hUR]

/-- For $N \ge 1$, the coefficient $t_e(N)$ counts the overpartitions in `teOverpartitions N`. -/
theorem teCount_eq_card_teOverpartitions {N : ℕ} (hN : 1 ≤ N) :
    teCount N = (teOverpartitions N).card := by
  suffices h : ((teCount N : ℕ) : ℤ) = ((teOverpartitions N).card : ℤ) from Nat.cast_injective h
  rw [intCast_teCount, teCoeff_def, coeff_TeSeries, map_sum]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hm0 : coeff N (qPochhammer (-1 : ℤ⟦X⟧) X (2 * 0) * X ^ (2 * 0) *
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) 0) 1) = 0 := by
    simp [qPochhammer_zero, invOfUnit_one_eq_of_mul_eq (by simp) (one_mul (1 : ℤ⟦X⟧)),
      coeff_one, show N ≠ 0 by omega]
  rw [hm0, zero_add]
  have hsum : ∑ m ∈ Finset.Icc 1 N,
      coeff N (qPochhammer (-1 : ℤ⟦X⟧) X (2 * m) * X ^ (2 * m) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) =
      ∑ m ∈ Finset.Icc 1 N,
        (((teOverpartitions N).filter fun x ↦ maxPart x.1 = 2 * m).card : ℤ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [coeff_teSummand_eq_two_mul_card_be N (Finset.mem_Icc.mp hm).1,
      card_teOverpartitions_filter_maxPart_eq_two_mul N (2 * m), Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum, ← Nat.cast_sum]; congr 1
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨m, _, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨_, ⟨M, hM, ⟨m, rfl⟩, hle⟩, _⟩ := mem_teOverpartitions.mp hx
    have hpos := x.1.parts_pos hM
    have hMN := Nat.Partition.le_of_mem_parts hM
    exact ⟨m, ⟨by omega, by omega⟩, hx, by rw [maxPart_eq_of_isMax hM hle]; ring⟩
  · intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hx₁ hx₂; rw [Finset.mem_filter] at hx₁ hx₂; omega

/-- For $N \ge 1$, the even companion coefficient satisfies $t_e(N) = 2 b_e(N)$. -/
theorem teCount_eq_two_mul_beCount {N : ℕ} (hN : 1 ≤ N) :
    teCount N = 2 * beCount N := by
  rw [teCount_eq_card_teOverpartitions hN, card_teOverpartitions_eq_two_mul_beCount]

/-- Every positive-index coefficient $t_e(N)$ ($N \ge 1$) of $T_e(q)$ is even. -/
theorem even_teCount_of_pos {N : ℕ} (hN : 1 ≤ N) : Even (teCount N) :=
  ⟨beCount N, by rw [teCount_eq_two_mul_beCount hN, two_mul]⟩

end TeOverpartitions

/-! ### Unilateral Pentagonal Identity, Ordinary Partitions $a_e(N)$, and $N = 6$ Example -/

section TePartitions

private lemma two_mul_pentagonal_int (m : ℤ) : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := by
  have hdvd : (2 : ℤ) ∣ m * (3 * m - 1) := by
    obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
    · exact ⟨q * (6 * q - 1), by ring⟩
    · exact ⟨(2 * q + 1) * (3 * q + 1), by ring⟩
  have hnonneg : 0 ≤ m * (3 * m - 1) := by
    rcases le_or_gt m 0 with hm | hm
    · nlinarith
    · have : 1 ≤ m := by omega
      nlinarith
  rw [pentagonal_def, Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by decide))]
  exact Int.mul_ediv_cancel' hdvd

private lemma two_mul_pent_nat (n : ℕ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨q * (3 * (q + q) + 1), by ring⟩
  · exact ⟨(2 * q + 1) * (3 * q + 2), by ring⟩

private lemma pentagonal_neg_natCast (n : ℕ) :
    pentagonal (-(n : ℤ)) = n * (3 * n + 1) / 2 := by
  have h1 := two_mul_pentagonal_int (-(n : ℤ))
  have h2 := two_mul_pent_nat n
  have h3 : 2 * ((n * (3 * n + 1) / 2 : ℕ) : ℤ) = -(n : ℤ) * (3 * -(n : ℤ) - 1) := by
    push_cast; linarith
  omega

private lemma pentagonal_natCast_add_one (n : ℕ) :
    pentagonal ((n : ℤ) + 1) = n * (3 * n + 1) / 2 + (2 * n + 1) := by
  have h1 := two_mul_pentagonal_int ((n : ℤ) + 1)
  have h2 := two_mul_pent_nat n
  have h3 : 2 * ((n * (3 * n + 1) / 2 + (2 * n + 1) : ℕ) : ℤ) =
      ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - 1) := by
    push_cast; linarith
  omega

private lemma le_pentagonal_half (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  rcases n with _ | m
  · simp
  · have h2 := two_mul_pent_nat (m + 1)
    nlinarith

/-- Unilateral Euler pentagonal number series convergence to $(q; q)_\infty$. -/
theorem hasSum_qPochInf_pentagonal (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦
      (-1 : R⟦X⟧) ^ n * X ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)))
      (qPochInf (X : R⟦X⟧) X) := by
  rw [qPochInf_X_X R]
  convert PowerSeries.WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries (R := R) using 1
  ext n
  rw [pentagonal_neg_natCast, pentagonal_natCast_add_one, pow_add]
  ring

/-- Unilateral Euler pentagonal number identity
$(q; q)_\infty = \sum_{n \ge 0} (-1)^n q^{n(3n+1)/2}(1 - q^{2n+1})$
over any commutative ring `R`. -/
theorem qPochInf_X_eq_sum_pentagonal (R : Type*) [CommRing R] :
    qPochInf (X : R⟦X⟧) X = PowerSeries.mk fun d ↦
      coeff d (∑ n ∈ Finset.range (d + 1),
        (-1 : R⟦X⟧) ^ n * X ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact (hasSum_qPochInf_pentagonal R).unique (hasSum_of_cutoff _ fun d n hn ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow X (hn.trans (le_pentagonal_half n))) _) _)

/-- Difference identity
$P(q) - (q; q)_\infty = 2 \sum_{n \ge 0} q^{(2n+1)(3n+2)}(1 - q^{4n+3})$ over `R⟦X⟧`. -/
theorem PSeries_sub_qPochInf_eq (R : Type*) [CommRing R] :
    PSeries R - qPochInf (X : R⟦X⟧) X =
      2 * PowerSeries.mk fun d ↦
        coeff d (∑ n ∈ Finset.range (d + 1),
          (X : R⟦X⟧) ^ ((2 * n + 1) * (3 * n + 2)) * (1 - X ^ (4 * n + 3))) := by
  ext d
  let fP : ℕ → R⟦X⟧ := fun n ↦ (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))
  let fQ : ℕ → R⟦X⟧ :=
    fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))
  have hfP : ∀ e n, e + 1 ≤ n → (X : R⟦X⟧) ^ (e + 1) ∣ fP n := fun e n hn ↦
    dvd_mul_of_dvd_left (pow_dvd_pow X (hn.trans (le_pentagonal_half n))) _
  have hfQ : ∀ e n, e + 1 ≤ n → (X : R⟦X⟧) ^ (e + 1) ∣ fQ n := fun e n hn ↦ by
    dsimp only [fQ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow X (hn.trans (le_pentagonal_half n))) _) _
  have hP : coeff d (PSeries R) = coeff d (∑ n ∈ Finset.range (2 * (d + 1)), fP n) := by
    rw [PSeries_def, pentagonalFalseTheta_def]
    exact coeff_cutoff_eq_of_dvd fP hfP (by omega)
  have hQ : coeff d (qPochInf (X : R⟦X⟧) X) =
      coeff d (∑ n ∈ Finset.range (2 * (d + 1)), fQ n) := by
    rw [qPochInf_X_eq_sum_pentagonal]
    exact coeff_cutoff_eq_of_dvd fQ hfQ (by omega)
  rw [map_sub, hP, hQ, ← map_sub, ← Finset.sum_sub_distrib, sum_range_pair]
  rw [show (2 : R⟦X⟧) = C 2 by simp only [map_ofNat], coeff_C_mul, coeff_mk, ← coeff_C_mul]
  congr 1
  rw [show C (2 : R) = (2 : R⟦X⟧) by simp only [map_ofNat], Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [fP, fQ]
  have hev : (-1 : R⟦X⟧) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
  have hodd : (-1 : R⟦X⟧) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  have hexp : (2 * m + 1) * (3 * (2 * m + 1) + 1) / 2 = (2 * m + 1) * (3 * m + 2) := by
    have : (2 * m + 1) * (3 * (2 * m + 1) + 1) = 2 * ((2 * m + 1) * (3 * m + 2)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [hev, hodd, hexp, show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
  ring

/-- Companion difference expansion
$T_e(q) - 1 = 2 (q; q)_\infty^{-1} \sum_{n \ge 0} q^{(2n+1)(3n+2)}(1 - q^{4n+3})$ over `R⟦X⟧`. -/
theorem TeSeries_sub_one_eq (R : Type*) [CommRing R] :
    TeSeries R - 1 =
      2 * invOfUnit (qPochInf (X : R⟦X⟧) X) 1 *
        PowerSeries.mk fun d ↦
          coeff d (∑ n ∈ Finset.range (d + 1),
            (X : R⟦X⟧) ^ ((2 * n + 1) * (3 * n + 2)) * (1 - X ^ (4 * n + 3))) := by
  have h1 : qPochInf (X : R⟦X⟧) X * invOfUnit (qPochInf (X : R⟦X⟧) X) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp)
  calc TeSeries R - 1
      = (PSeries R - qPochInf (X : R⟦X⟧) X) * invOfUnit (qPochInf X X) 1 := by
          rw [sub_mul, h1, ← TeSeries_eq_PSeries_mul_invOfUnit R]
    _ = _ := by rw [PSeries_sub_qPochInf_eq R]; ring

/-- At $N = 0$, the empty partition misses $2$, so `aeCount 0 = 0`. -/
@[simp, grind =] theorem aeCount_zero : aeCount 0 = 0 := by
  rw [aeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨n, hprev, _⟩ := mem_aePartitions_iff.mp hp
  have h2 : 2 ∈ p.parts := hprev 2 (by omega) (by omega) (by omega)
  rw [Nat.Partition.partition_zero_parts p] at h2
  cases h2

/-- Generating series $\sum_{N \ge 1} a_e(N) q^N$ for ordinary partitions counted by `aeCount`. -/
noncomputable def aeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ (aeCount N : R)

theorem aeSeries_def (R : Type*) [CommRing R] :
    aeSeries R = PowerSeries.mk fun N ↦ (aeCount N : R) := by rfl

@[simp, grind =] theorem coeff_aeSeries (R : Type*) [CommRing R] (N : ℕ) :
    coeff N (aeSeries R) = (aeCount N : R) := coeff_mk N _

@[simp, grind =] theorem constantCoeff_aeSeries (R : Type*) [CommRing R] :
    constantCoeff (aeSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_aeSeries, aeCount_zero, Nat.cast_zero]

theorem map_aeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (aeSeries R) = aeSeries S := by ext N; simp

theorem hasSum_aeSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun N : ℕ ↦ (aeCount N : R⟦X⟧) * (X : R⟦X⟧) ^ N) (aeSeries R) := by
  rw [aeSeries_def]; simpa using hasSum_mk_coeff (fun N ↦ (aeCount N : R))

private def candFinset (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (4 * n + 2)).filter fun m ↦ m % 4 ≠ 1

private lemma sum_candFinset (n : ℕ) : (candFinset n).sum id = (2 * n + 1) * (3 * n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : candFinset (n + 1) =
        insert (4 * n + 3) (insert (4 * n + 4) (insert (4 * n + 6) (candFinset n))) := by
      ext m; simp only [candFinset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : 4 * n + 3 ∉ insert (4 * n + 4) (insert (4 * n + 6) (candFinset n)) := by
      simp [candFinset]
    have hn2 : 4 * n + 4 ∉ insert (4 * n + 6) (candFinset n) := by simp [candFinset]
    have hn3 : 4 * n + 6 ∉ candFinset n := by simp [candFinset]
    rw [hsplit, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, ih]
    simp only [id_eq]; ring

private lemma coeff_partitionSeries_mul_one_sub {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    coeff M (Nat.Partition.partitionSeries ℤ * (1 - (X : ℤ⟦X⟧) ^ k)) =
      ((Finset.univ.filter fun q : Nat.Partition M ↦ k ∉ q.parts).card : ℤ) := by
  classical
  rw [mul_sub, mul_one, map_sub, Nat.Partition.coeff_partitionSeries, mul_comm _ (X ^ k),
    coeff_X_pow_mul']
  have hpart := (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M.Partition))
    (p := fun q : Nat.Partition M ↦ k ∉ q.parts)).symm
  rw [Finset.card_univ] at hpart
  by_cases hkM : k ≤ M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkM h, Nat.Partition.coeff_partitionSeries]
    have hbij : (Finset.univ.filter fun q : Nat.Partition M ↦ ¬ k ∉ q.parts).card =
        Fintype.card (Nat.Partition (M - k)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun q hq ↦ Nat.Partition.partitionWithPartEquiv hk hkM
          ⟨q, not_not.mp (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun q₁ _ q₂ _ h ↦
          congrArg Subtype.val ((Nat.Partition.partitionWithPartEquiv hk hkM).injective h))
        (fun r _ ↦ ⟨((Nat.Partition.partitionWithPartEquiv hk hkM).symm r).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr (by
            rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
            exact Multiset.mem_cons_self _ _)⟩,
          (Nat.Partition.partitionWithPartEquiv hk hkM).apply_symm_apply r⟩)
    rw [hbij] at hpart; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkM, sub_zero]
    have hemp : (Finset.univ.filter fun q : Nat.Partition M ↦ ¬ k ∉ q.parts) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
      have := Nat.Partition.le_of_mem_parts (not_not.mp (Finset.mem_filter.mp hq).2); omega
    rw [hemp, Finset.card_empty, add_zero] at hpart; rw [hpart]

private lemma coeff_aeSummand_eq_card (N n : ℕ) :
    coeff N (invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1 *
        X ^ ((2 * n + 1) * (3 * n + 2)) * (1 - X ^ (4 * n + 3))) =
      ((Finset.univ.filter fun p : Nat.Partition N ↦
        (∀ m : ℕ, 1 ≤ m → m < 4 * n + 3 → m % 4 ≠ 1 → m ∈ p.parts) ∧
          4 * n + 3 ∉ p.parts).card : ℤ) := by
  classical
  have hinv : invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1 = Nat.Partition.partitionSeries ℤ :=
    invOfUnit_one_eq_of_mul_eq (by simp)
      (by rw [qPochInf_X_X]; exact Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ)
  rw [hinv, show Nat.Partition.partitionSeries ℤ * X ^ ((2 * n + 1) * (3 * n + 2)) *
      (1 - X ^ (4 * n + 3)) =
      X ^ ((2 * n + 1) * (3 * n + 2)) * (Nat.Partition.partitionSeries ℤ * (1 - X ^ (4 * n + 3)))
      by ring, coeff_X_pow_mul']
  set S_n := (2 * n + 1) * (3 * n + 2)
  have hSn : (candFinset n).val.sum = S_n := by
    have hsum := sum_candFinset n
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id] at hsum
    exact hsum
  have hmem_cand : ∀ m : ℕ, m ∈ candFinset n ↔ 1 ≤ m ∧ m < 4 * n + 3 ∧ m % 4 ≠ 1 := fun m ↦ by
    simp only [candFinset, Finset.mem_filter, Finset.mem_Icc]; omega
  by_cases hle : S_n ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      coeff_partitionSeries_mul_one_sub (by omega) (N - S_n)]
    congr 1
    refine Finset.card_bij
      (fun q _ ↦
        { parts := (candFinset n).val + q.parts
          parts_pos := fun {m} hm ↦ by
            rcases Multiset.mem_add.mp hm with hmC | hmq
            · exact ((hmem_cand m).mp hmC).1
            · exact q.parts_pos hmq
          parts_sum := by
            rw [Multiset.sum_add, hSn, q.parts_sum]
            exact Nat.add_sub_of_le hle })
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun p hp ↦ ?_)
    · have hq' : 4 * n + 3 ∉ q.parts := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun m hm1 hmlt hm4 ↦ Multiset.mem_add.mpr (Or.inl ((hmem_cand m).mpr ⟨hm1, hmlt, hm4⟩)),
        fun hc ↦ ?_⟩
      rcases Multiset.mem_add.mp hc with hcC | hcq
      · have hlt := ((hmem_cand (4 * n + 3)).mp hcC).2.1
        exact absurd hlt (Nat.lt_irrefl _)
      · exact hq' hcq
    · ext1; exact add_left_cancel (congrArg Nat.Partition.parts h)
    · obtain ⟨_, ⟨hprev, hmiss⟩⟩ := Finset.mem_filter.mp hp
      have hCle : (candFinset n).val ≤ p.parts := by
        rw [Multiset.le_iff_count]; intro m
        by_cases hm : m ∈ candFinset n
        · rw [Multiset.count_eq_one_of_mem (candFinset n).nodup hm]
          obtain ⟨hm1, hmlt, hm4⟩ := (hmem_cand m).mp hm
          exact Multiset.count_pos.mpr (hprev m hm1 hmlt hm4)
        · rw [Multiset.count_eq_zero_of_notMem (show m ∉ (candFinset n).val from hm)]
          exact Nat.zero_le _
      let q : Nat.Partition (N - S_n) :=
        { parts := p.parts - (candFinset n).val
          parts_pos := fun {m} hm ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hm)
          parts_sum := by
            have := congrArg Multiset.sum (add_tsub_cancel_of_le hCle)
            rw [Multiset.sum_add, hSn, p.parts_sum] at this; omega }
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hq_in ↦
        hmiss (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq_in)⟩, ?_⟩
      ext1; exact add_tsub_cancel_of_le hCle
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    have hemp : (Finset.univ.filter fun p : Nat.Partition N ↦
        (∀ m : ℕ, 1 ≤ m → m < 4 * n + 3 → m % 4 ≠ 1 → m ∈ p.parts) ∧
          4 * n + 3 ∉ p.parts) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      obtain ⟨_, ⟨hprev, _⟩⟩ := Finset.mem_filter.mp hp
      have hCle : (candFinset n).val ≤ p.parts := by
        rw [Multiset.le_iff_count]; intro m
        by_cases hm : m ∈ candFinset n
        · rw [Multiset.count_eq_one_of_mem (candFinset n).nodup hm]
          obtain ⟨hm1, hmlt, hm4⟩ := (hmem_cand m).mp hm
          exact Multiset.count_pos.mpr (hprev m hm1 hmlt hm4)
        · rw [Multiset.count_eq_zero_of_notMem (show m ∉ (candFinset n).val from hm)]
          exact Nat.zero_le _
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hCle
      have hsum_le := congrArg Multiset.sum hr
      rw [Multiset.sum_add, hSn, p.parts_sum] at hsum_le
      omega
    rw [hemp]; rfl

/-- Generating-series identity $2 \sum_{N \ge 1} a_e(N) q^N = T_e(q) - 1$ over `R⟦X⟧`. -/
theorem two_mul_aeSeries_eq (R : Type*) [CommRing R] :
    2 * aeSeries R = TeSeries R - 1 := by
  suffices hZ : 2 * aeSeries ℤ = TeSeries ℤ - 1 by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_aeSeries, map_TeSeries] using hm
  rw [TeSeries_sub_one_eq ℤ]
  ext N
  rw [show (2 : ℤ⟦X⟧) * aeSeries ℤ = C 2 * aeSeries ℤ by simp only [map_ofNat], coeff_C_mul,
    coeff_aeSeries]
  let g : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ ((2 * n + 1) * (3 * n + 2)) * (1 - X ^ (4 * n + 3))
  have hg : ∀ d n, d + 1 ≤ n → (X : ℤ⟦X⟧) ^ (d + 1) ∣ g n := fun d n hn ↦
    dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _
  have hcut : coeff N (2 * invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1 *
      PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), g n)) =
      2 * ∑ n ∈ Finset.range (N + 1),
        coeff N (invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1 * g n) := by
    have hdvd : (X : ℤ⟦X⟧) ^ (N + 1) ∣
        (PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), g n)) -
          ∑ n ∈ Finset.range (N + 1), g n := by
      rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero]
      exact coeff_cutoff_eq_of_dvd g hg (by omega)
    rw [coeff_eq_of_X_pow_dvd_sub (by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd _)]
    rw [mul_assoc, Finset.mul_sum, show (2 : ℤ⟦X⟧) = C 2 by simp only [map_ofNat], coeff_C_mul,
      map_sum]
  rw [hcut]; congr 1
  have hterm_eq : ∀ n, coeff N (invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1 * g n) =
      ((Finset.univ.filter fun p : Nat.Partition N ↦
        (∀ m : ℕ, 1 ≤ m → m < 4 * n + 3 → m % 4 ≠ 1 → m ∈ p.parts) ∧
          4 * n + 3 ∉ p.parts).card : ℤ) := fun n ↦ by
    dsimp only [g]
    rw [← mul_assoc]
    exact coeff_aeSummand_eq_card N n
  simp_rw [hterm_eq]
  rw [← Nat.cast_sum]; congr 1
  classical
  rw [aeCount_def, ← Finset.card_biUnion]
  · congr 1; ext p
    simp only [mem_aePartitions_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨n, hprev, hmiss⟩ ↦ ⟨n, ?_, hprev, hmiss⟩, fun ⟨n, _, hprev, hmiss⟩ ↦
      ⟨n, hprev, hmiss⟩⟩
    by_cases hn0 : n = 0
    · omega
    · have h4n : 4 * (n - 1) + 3 ∈ p.parts :=
        hprev (4 * (n - 1) + 3) (by omega) (by omega) (by omega)
      have := Nat.Partition.le_of_mem_parts h4n; omega
  · intro n₁ _ n₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, hprev₁, hmiss₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hprev₂, hmiss₂⟩ := Finset.mem_filter.mp hp₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact hmiss₁ (hprev₂ (4 * n₁ + 3) (by omega) (by omega) (by omega))
    · exact hne rfl
    · exact hmiss₂ (hprev₁ (4 * n₂ + 3) (by omega) (by omega) (by omega))

/-- For every $N \ge 1$, twice the ordinary partition count $a_e(N)$ equals $t_e(N)$. -/
theorem two_mul_aeCount_eq_teCount {N : ℕ} (hN : 1 ≤ N) :
    2 * aeCount N = teCount N := by
  have h := congrArg (coeff N) (two_mul_aeSeries_eq ℤ)
  rw [show (2 : ℤ⟦X⟧) = C 2 by simp only [map_ofNat], coeff_C_mul, coeff_aeSeries, map_sub,
    coeff_one, ite_eq_right_iff.mpr (by omega), sub_zero, ← teCoeff_def, ← intCast_teCount] at h
  exact_mod_cast h

/-- Partition-overpartition identity $a_e(N) = b_e(N)$ for every $N \ge 1$. -/
theorem aeCount_eq_beCount {N : ℕ} (hN : 1 ≤ N) : aeCount N = beCount N := by
  have h1 := two_mul_aeCount_eq_teCount hN
  have h2 := teCount_eq_two_mul_beCount hN
  omega

/-- Half-companion formula $a_e(N) = t_e(N) / 2$ for every $N \ge 1$. -/
theorem aeCount_eq_teCount_div_two {N : ℕ} (hN : 1 ≤ N) : aeCount N = teCount N / 2 := by
  have := two_mul_aeCount_eq_teCount hN; omega

/-- Half-companion formula $b_e(N) = t_e(N) / 2$ for every $N \ge 1$. -/
theorem beCount_eq_teCount_div_two {N : ℕ} (hN : 1 ≤ N) : beCount N = teCount N / 2 := by
  have := teCount_eq_two_mul_beCount hN; omega

private lemma X_pow_seven_dvd_TeSeries_sub :
    (X : ℤ⟦X⟧) ^ 7 ∣
      TeSeries ℤ - (1 + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 8 * X ^ 6) := by
  set T₆ : ℤ⟦X⟧ := 1 + 2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 8 * X ^ 6
  have hQ : (X : ℤ⟦X⟧) ^ 7 ∣ qPochInf X X - (1 - X - X ^ 2 + X ^ 5) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, qPochInf_X_eq_sum_pentagonal ℤ, sub_eq_zero]
    rw [coeff_cutoff_eq_of_dvd (N := 7)
      (fun n ↦ (-1 : ℤ⟦X⟧) ^ n * X ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)))
      (fun e n hn ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow X (hn.trans (le_pentagonal_half n))) _) _) (by omega)]
    rw [show Finset.range 7 = Finset.range 2 ∪ Finset.Ico 2 7 by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
    have htail : coeff d (∑ n ∈ Finset.Ico 2 7,
        (-1 : ℤ⟦X⟧) ^ n * X ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) = 0 := by
      refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
      rw [Finset.mem_Ico] at hn
      have hge : 7 ≤ n * (3 * n + 1) / 2 := by
        have h2 := two_mul_pent_nat n
        nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X hge) _) _
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    congr 1; norm_num; ring
  have hP : (X : ℤ⟦X⟧) ^ 7 ∣ PSeries ℤ - (1 - X + X ^ 2 - X ^ 5) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, PSeries_def, pentagonalFalseTheta_def, sub_eq_zero]
    rw [coeff_cutoff_eq_of_dvd (N := 7)
      (fun n ↦ (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)))
      (fun e n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (hn.trans (le_pentagonal_half n))) _)
      (by omega)]
    rw [show Finset.range 7 = Finset.range 2 ∪ Finset.Ico 2 7 by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
    have htail : coeff d (∑ n ∈ Finset.Ico 2 7,
        (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) = 0 := by
      refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
      rw [Finset.mem_Ico] at hn
      have hge : 7 ≤ n * (3 * n + 1) / 2 := by
        have h2 := two_mul_pent_nat n
        nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow X hge) _
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    congr 1; norm_num; ring
  have hpoly : (X : ℤ⟦X⟧) ^ 7 ∣
      (1 - X - X ^ 2 + X ^ 5) * T₆ - (1 - X + X ^ 2 - X ^ 5) :=
    ⟨8 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 - 6 * X - 10, by dsimp only [T₆]; ring⟩
  have hmul : (X : ℤ⟦X⟧) ^ 7 ∣ qPochInf X X * (TeSeries ℤ - T₆) := by
    rw [mul_sub, qPochInf_X_mul_TeSeries_eq_PSeries ℤ]
    rw [show PSeries ℤ - qPochInf X X * T₆ =
      (PSeries ℤ - (1 - X + X ^ 2 - X ^ 5)) -
        ((qPochInf X X - (1 - X - X ^ 2 + X ^ 5)) * T₆ +
          ((1 - X - X ^ 2 + X ^ 5) * T₆ - (1 - X + X ^ 2 - X ^ 5))) by ring]
    exact dvd_sub hP (dvd_add (dvd_mul_of_dvd_left hQ T₆) hpoly)
  have hinv := dvd_mul_of_dvd_right hmul (invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1)
  rwa [← mul_assoc, invOfUnit_mul _ 1 (by simp), one_mul] at hinv

/-- Concrete evaluation $t_e(6) = 8$. -/
theorem teCount_six : teCount 6 = 8 := by
  suffices h : ((teCount 6 : ℕ) : ℤ) = (8 : ℕ) from Nat.cast_injective h
  rw [intCast_teCount, teCoeff_def, coeff_eq_of_X_pow_dvd_sub X_pow_seven_dvd_TeSeries_sub]
  simp [coeff_X_pow]

/-- Concrete evaluation $b_e(6) = 4$. -/
theorem beCount_six : beCount 6 = 4 := by
  have := teCount_eq_two_mul_beCount (N := 6) (by omega)
  rw [teCount_six] at this; omega

/-- Concrete evaluation $a_e(6) = 4$. -/
theorem aeCount_six : aeCount 6 = 4 := by
  rw [aeCount_eq_beCount (by omega), beCount_six]

end TePartitions

end Papers.arxiv_2606_30208
