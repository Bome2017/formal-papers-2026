module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Papers.arxiv_2610_20135.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generating Functions, Theta Identities, and $4$-Dissections for Odd Unimodal Sequences

Combinatorial generating function representations for `ouSeries` and `ouStarSeries`, classical
theta-function and Euler pentagonal product identities, the $4$-dissection of the eta-quotient
$(q^2; q^2)_\infty (q^4; q^4)_\infty^6 / ((q)_\infty^2 (q^8; q^8)_\infty^4)$, and the parity
lemma for $(-q; q^2)_n^2 - (-q^2; q^4)_n \pmod 4$.

## Main declarations

* `ouSeries_eq_tsum`, `ouStarSeries_eq_tsum`: combinatorial generating functions for `ou(n)` and
  `ou*(n)`.
* `lem2_odd_squares`, `lem2_gauss_phi_neg`, `lem2_euler_pentagonal`: classical theta and
  pentagonal $q$-series identities.
* `dissectF0`, `dissectF1`, `dissectF2`, `dissectF3`, `lem_phi4a`: $4$-dissection of
  $(q^2; q^2)_\infty (q^4; q^4)_\infty^6 / ((q)_\infty^2 (q^8; q^8)_\infty^4)$.
* `lem3`: divisibility by $4$ of even-degree coefficients of
  $(-q; q^2)_n^2 - (-q^2; q^4)_n$.

## Source correspondence

Section 1 (`\eqref{eq:gf}`) and Section 2 (`\label{lem2}`, `\label{lem:phi4a}`, `\label{lem3}`)
of `UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

@[expose] public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Combinatorial Generating Functions for `ou(n)` and `ou*(n)` -/

section CombinatorialGF

private def oddListOfMult (n : ℕ) (f : Fin (n + 1) → ℕ) : List ℕ :=
  (List.finRange (n + 1)).flatMap fun k ↦ List.replicate (f k) (2 * k.1 + 1)

private def multOfOddList (n : ℕ) (l : List ℕ) (k : Fin (n + 1)) : ℕ :=
  l.count (2 * k.1 + 1)

private lemma oddListOfMult_odd (n : ℕ) (f : Fin (n + 1) → ℕ) :
    ∀ x ∈ oddListOfMult n f, Odd x := by
  simp only [oddListOfMult, List.mem_flatMap, List.mem_replicate]
  rintro x ⟨k, _, _, rfl⟩
  exact ⟨k.1, rfl⟩

private lemma oddListOfMult_le (n : ℕ) (f : Fin (n + 1) → ℕ) :
    ∀ x ∈ oddListOfMult n f, x ≤ 2 * n + 1 := by
  simp only [oddListOfMult, List.mem_flatMap, List.mem_replicate]
  rintro x ⟨k, _, _, rfl⟩
  omega

private lemma oddListOfMult_sorted (n : ℕ) (f : Fin (n + 1) → ℕ) :
    (oddListOfMult n f).Pairwise (· ≤ ·) := by
  rw [oddListOfMult, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  refine (List.pairwise_lt_finRange (n + 1)).imp fun {a b} hab x hx y hy ↦ ?_
  rw [List.mem_replicate] at hx hy
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  omega

private lemma oddListOfMult_sum (n : ℕ) (f : Fin (n + 1) → ℕ) :
    (oddListOfMult n f).sum = ∑ k : Fin (n + 1), (2 * k.1 + 1) * f k := by
  rw [oddListOfMult, Fin.sum_univ_def]
  induction List.finRange (n + 1) with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul,
      List.map_cons, List.sum_cons, ih]
    rw [Nat.mul_comm (f a)]

private lemma count_oddListOfMult (n : ℕ) (f : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    (oddListOfMult n f).count (2 * j.1 + 1) = f j := by
  rw [oddListOfMult, List.count_flatMap, ← Fin.sum_univ_def]
  have hterm : ∀ k : Fin (n + 1),
      (List.replicate (f k) (2 * k.1 + 1)).count (2 * j.1 + 1) =
        if k = j then f k else 0 := by
    intro k
    rw [List.count_replicate]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [beq_iff_eq] at h1
      exact absurd (Fin.ext (by omega)) h2
    · subst h2
      simp at h1
    · rfl
  simp [hterm]

private lemma oddListOfMult_multOfOddList {n : ℕ} {l : List ℕ}
    (hodd : ∀ x ∈ l, Odd x) (hle : ∀ x ∈ l, x ≤ 2 * n + 1) (hsort : l.Pairwise (· ≤ ·)) :
    oddListOfMult n (multOfOddList n l) = l := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
    (oddListOfMult_sorted n _) hsort (List.perm_iff_count.mpr fun x ↦ ?_)
  by_cases hx : Odd x ∧ x ≤ 2 * n + 1
  · have hxj : x / 2 < n + 1 := by omega
    have hxeq : 2 * (x / 2) + 1 = x := by obtain ⟨m, rfl⟩ := hx.1; omega
    have h := count_oddListOfMult n (multOfOddList n l) ⟨x / 2, hxj⟩
    simpa [multOfOddList, hxeq] using h
  · have h1 : x ∉ oddListOfMult n (multOfOddList n l) := fun hm ↦
      hx ⟨oddListOfMult_odd n _ x hm, oddListOfMult_le n _ x hm⟩
    have h2 : x ∉ l := fun hm ↦ hx ⟨hodd x hm, hle x hm⟩
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

private lemma length_le_sum_odd_list {l : List ℕ} (hl : ∀ x ∈ l, Odd x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := (hl a (List.mem_cons.mpr (Or.inl rfl))).pos
    have ht := ih fun x hx ↦ hl x (List.mem_cons.mpr (Or.inr hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private def OddUnimodalCode (N : ℕ) :=
  { t : Σ n : Fin N, (Fin (n.1 + 1) → Fin (N + 1)) × (Fin (n.1 + 1) → Fin (N + 1)) //
    (2 * t.1.1 + 1) +
      (∑ k : Fin (t.1.1 + 1), (2 * k.1 + 1) * (t.2.1 k).1) +
      (∑ k : Fin (t.1.1 + 1), (2 * k.1 + 1) * (t.2.2 k).1) = N }

private noncomputable instance instFintypeOddUnimodalCode (N : ℕ) :
    Fintype (OddUnimodalCode N) := by
  unfold OddUnimodalCode
  infer_instance

private lemma sigma_fin_prod_ext {N : ℕ} {α : ℕ → Type*} {n₁ n₂ : Fin N}
    {p₁ : α n₁.1 × α n₁.1} {p₂ : α n₂.1 × α n₂.1}
    (hn : n₁.1 = n₂.1) (h1 : HEq p₁.1 p₂.1) (h2 : HEq p₁.2 p₂.2) :
    (⟨n₁, p₁⟩ : Σ n : Fin N, α n.1 × α n.1) = ⟨n₂, p₂⟩ := by
  obtain ⟨m₁, hm₁⟩ := n₁
  obtain ⟨m₂, hm₂⟩ := n₂
  dsimp only at hn
  subst hn
  cases p₁; cases p₂
  simp only [heq_eq_eq] at h1 h2
  subst h1; subst h2; rfl

private lemma fin_fun_heq {m₁ m₂ N : ℕ} (hm : m₁ = m₂)
    {f₁ : Fin (m₁ + 1) → Fin (N + 1)} {f₂ : Fin (m₂ + 1) → Fin (N + 1)}
    (h : ∀ (k₁ : Fin (m₁ + 1)) (k₂ : Fin (m₂ + 1)), k₁.1 = k₂.1 → (f₁ k₁).1 = (f₂ k₂).1) :
    HEq f₁ f₂ := by
  subst hm
  refine heq_of_eq (funext fun k ↦ Fin.ext (h k k rfl))

private lemma finset_fin_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {s₁ : Finset (Fin m₁)} {s₂ : Finset (Fin m₂)}
    (h : ∀ (k₁ : Fin m₁) (k₂ : Fin m₂), k₁.1 = k₂.1 → (k₁ ∈ s₁ ↔ k₂ ∈ s₂)) :
    HEq s₁ s₂ := by
  subst hm
  refine heq_of_eq (Finset.ext fun k ↦ h k k rfl)

private def equivOddUnimodalCode (N : ℕ) : OddUnimodalCode N ≃ OddUnimodalSeq N where
  toFun t :=
    { left := oddListOfMult t.1.1.1 fun k ↦ (t.1.2.1 k).1
      peak := 2 * t.1.1.1 + 1
      right := (oddListOfMult t.1.1.1 fun k ↦ (t.1.2.2 k).1).reverse
      left_odd := oddListOfMult_odd _ _
      peak_odd := ⟨t.1.1.1, rfl⟩
      right_odd := fun x hx ↦ oddListOfMult_odd _ _ x (List.mem_reverse.mp hx)
      left_sorted := oddListOfMult_sorted _ _
      left_le_peak := oddListOfMult_le _ _
      right_sorted := List.pairwise_reverse.mpr (oddListOfMult_sorted _ _)
      right_le_peak := fun x hx ↦ oddListOfMult_le _ _ x (List.mem_reverse.mp hx)
      sum_eq := by
        rw [oddListOfMult_sum, List.sum_reverse, oddListOfMult_sum]
        have ht := t.2
        omega }
  invFun s :=
    have hsum := s.sum_eq
    have hpeak_eq : 2 * (s.peak / 2) + 1 = s.peak := by
      obtain ⟨m, hm⟩ := s.peak_odd; omega
    have hn : s.peak / 2 < N := by omega
    let n : Fin N := ⟨s.peak / 2, hn⟩
    have hL_bound : ∀ k : Fin (n.1 + 1), multOfOddList n.1 s.left k < N + 1 := fun k ↦ by
      have hcnt : multOfOddList n.1 s.left k ≤ s.left.length := List.count_le_length
      have hlen := length_le_sum_odd_list s.left_odd
      omega
    have hR_bound : ∀ k : Fin (n.1 + 1), multOfOddList n.1 s.right.reverse k < N + 1 := fun k ↦ by
      have hcnt : multOfOddList n.1 s.right.reverse k ≤ s.right.reverse.length :=
        List.count_le_length
      have hlen := length_le_sum_odd_list s.right_odd
      rw [List.length_reverse] at hcnt
      omega
    ⟨⟨n, fun k ↦ ⟨multOfOddList n.1 s.left k, hL_bound k⟩,
      fun k ↦ ⟨multOfOddList n.1 s.right.reverse k, hR_bound k⟩⟩, by
      have hL_eq : oddListOfMult n.1 (multOfOddList n.1 s.left) = s.left :=
        oddListOfMult_multOfOddList s.left_odd
          (fun x hx ↦ by rw [hpeak_eq]; exact s.left_le_peak x hx) s.left_sorted
      have hR_eq : oddListOfMult n.1 (multOfOddList n.1 s.right.reverse) = s.right.reverse :=
        oddListOfMult_multOfOddList (fun x hx ↦ s.right_odd x (List.mem_reverse.mp hx))
          (fun x hx ↦ by rw [hpeak_eq]; exact s.right_le_peak x (List.mem_reverse.mp hx))
          (List.pairwise_reverse.mpr s.right_sorted)
      have hL_sum := oddListOfMult_sum n.1 (multOfOddList n.1 s.left)
      have hR_sum := oddListOfMult_sum n.1 (multOfOddList n.1 s.right.reverse)
      rw [hL_eq] at hL_sum
      rw [hR_eq, List.sum_reverse] at hR_sum
      dsimp only
      rw [← hL_sum, ← hR_sum]
      dsimp only [n]
      omega⟩
  left_inv t := by
    obtain ⟨⟨⟨m, hm⟩, fL, fR⟩, hsum⟩ := t
    have hm_div : (2 * m + 1) / 2 = m := by omega
    dsimp only
    refine Subtype.ext (sigma_fin_prod_ext (α := fun k ↦ Fin (k + 1) → Fin (N + 1)) hm_div ?_ ?_)
    · refine fin_fun_heq hm_div fun k₁ k₂ hk ↦ ?_
      change multOfOddList ((2 * m + 1) / 2) (oddListOfMult m fun k ↦ (fL k).1) k₁ = (fL k₂).1
      have hk_eq : k₁ = ⟨k₂.1, by omega⟩ := Fin.ext hk
      rw [multOfOddList, hk_eq]
      dsimp only
      exact count_oddListOfMult m (fun k ↦ (fL k).1) k₂
    · refine fin_fun_heq hm_div fun k₁ k₂ hk ↦ ?_
      change multOfOddList ((2 * m + 1) / 2)
        (oddListOfMult m fun k ↦ (fR k).1).reverse.reverse k₁ = (fR k₂).1
      rw [List.reverse_reverse]
      have hk_eq : k₁ = ⟨k₂.1, by omega⟩ := Fin.ext hk
      rw [multOfOddList, hk_eq]
      dsimp only
      exact count_oddListOfMult m (fun k ↦ (fR k).1) k₂
  right_inv s := by
    have hpeak_eq : 2 * (s.peak / 2) + 1 = s.peak := by
      obtain ⟨m, hm⟩ := s.peak_odd; omega
    refine OddUnimodalSeq.ext ?_ hpeak_eq ?_
    · exact oddListOfMult_multOfOddList s.left_odd
        (fun x hx ↦ by rw [hpeak_eq]; exact s.left_le_peak x hx) s.left_sorted
    · rw [← List.reverse_inj, List.reverse_reverse]
      exact oddListOfMult_multOfOddList (fun x hx ↦ s.right_odd x (List.mem_reverse.mp hx))
        (fun x hx ↦ by rw [hpeak_eq]; exact s.right_le_peak x (List.mem_reverse.mp hx))
        (List.pairwise_reverse.mpr s.right_sorted)

private def strictOddListOfFinset (n : ℕ) (s : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (· ∈ s)).map fun k ↦ 2 * k.1 + 1

private def finsetOfStrictOddList (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ (2 * k.1 + 1) ∈ l

private lemma strictOddListOfFinset_odd (n : ℕ) (s : Finset (Fin n)) :
    ∀ x ∈ strictOddListOfFinset n s, Odd x := by
  simp only [strictOddListOfFinset, List.mem_map, List.mem_filter]
  rintro x ⟨k, _, rfl⟩
  exact ⟨k.1, rfl⟩

private lemma strictOddListOfFinset_lt (n : ℕ) (s : Finset (Fin n)) :
    ∀ x ∈ strictOddListOfFinset n s, x < 2 * n + 1 := by
  simp only [strictOddListOfFinset, List.mem_map, List.mem_filter]
  rintro x ⟨k, _, rfl⟩
  omega

private lemma strictOddListOfFinset_sorted (n : ℕ) (s : Finset (Fin n)) :
    (strictOddListOfFinset n s).Pairwise (· < ·) :=
  ((List.pairwise_lt_finRange n).filter _).map _ fun _ _ hab ↦ by omega

private lemma sum_map_filter_eq {α : Type*} (l : List α) (p : α → Bool) (g : α → ℕ) :
    ((l.filter p).map g).sum = (l.map fun x ↦ if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [h, ih]

private lemma strictOddListOfFinset_sum (n : ℕ) (s : Finset (Fin n)) :
    (strictOddListOfFinset n s).sum = ∑ k ∈ s, (2 * k.1 + 1) := by
  rw [strictOddListOfFinset, sum_map_filter_eq, ← Fin.sum_univ_def]
  simp [Finset.sum_ite_mem]

private lemma mem_strictOddListOfFinset_iff (n : ℕ) (s : Finset (Fin n)) (k : Fin n) :
    2 * k.1 + 1 ∈ strictOddListOfFinset n s ↔ k ∈ s := by
  simp only [strictOddListOfFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  refine ⟨fun ⟨j, hj, hjk⟩ ↦ ?_, fun hk ↦ ⟨k, hk, rfl⟩⟩
  have : j = k := Fin.ext (by omega)
  rwa [← this]

private lemma strictOddListOfFinset_finsetOfStrictOddList {n : ℕ} {l : List ℕ}
    (hodd : ∀ x ∈ l, Odd x) (hlt : ∀ x ∈ l, x < 2 * n + 1) (hsort : l.Pairwise (· < ·)) :
    strictOddListOfFinset n (finsetOfStrictOddList n l) = l := by
  have h1 : (strictOddListOfFinset n (finsetOfStrictOddList n l)).Pairwise (· < ·) :=
    strictOddListOfFinset_sorted n _
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
    (h1.imp Nat.le_of_lt) (hsort.imp Nat.le_of_lt)
    ((List.perm_ext_iff_of_nodup h1.nodup hsort.nodup).mpr fun x ↦ ?_)
  constructor
  · intro hx
    have hxo := strictOddListOfFinset_odd n _ x hx
    have hxlt := strictOddListOfFinset_lt n _ x hx
    have hxeq : 2 * (x / 2) + 1 = x := by obtain ⟨m, rfl⟩ := hxo; omega
    rw [← hxeq] at hx ⊢
    have hm := (mem_strictOddListOfFinset_iff n _ ⟨x / 2, by omega⟩).mp hx
    simpa [finsetOfStrictOddList] using hm
  · intro hx
    have hxo := hodd x hx
    have hxlt := hlt x hx
    have hxeq : 2 * (x / 2) + 1 = x := by obtain ⟨m, rfl⟩ := hxo; omega
    rw [← hxeq] at hx ⊢
    refine (mem_strictOddListOfFinset_iff n _ ⟨x / 2, by omega⟩).mpr ?_
    simpa [finsetOfStrictOddList] using hx

private def OddStronglyUnimodalCode (N : ℕ) :=
  { t : Σ n : Fin N, Finset (Fin n.1) × Finset (Fin n.1) //
    (2 * t.1.1 + 1) + (∑ k ∈ t.2.1, (2 * k.1 + 1)) + (∑ k ∈ t.2.2, (2 * k.1 + 1)) = N }

private noncomputable instance instFintypeOddStronglyUnimodalCode (N : ℕ) :
    Fintype (OddStronglyUnimodalCode N) := by
  unfold OddStronglyUnimodalCode
  infer_instance

private def equivOddStronglyUnimodalCode (N : ℕ) :
    OddStronglyUnimodalCode N ≃ OddStronglyUnimodalSeq N where
  toFun t :=
    { left := strictOddListOfFinset t.1.1.1 t.1.2.1
      peak := 2 * t.1.1.1 + 1
      right := (strictOddListOfFinset t.1.1.1 t.1.2.2).reverse
      left_odd := strictOddListOfFinset_odd _ _
      peak_odd := ⟨t.1.1.1, rfl⟩
      right_odd := fun x hx ↦ strictOddListOfFinset_odd _ _ x (List.mem_reverse.mp hx)
      left_sorted := strictOddListOfFinset_sorted _ _
      left_lt_peak := strictOddListOfFinset_lt _ _
      right_sorted := List.pairwise_reverse.mpr (strictOddListOfFinset_sorted _ _)
      right_lt_peak := fun x hx ↦ strictOddListOfFinset_lt _ _ x (List.mem_reverse.mp hx)
      sum_eq := by
        rw [strictOddListOfFinset_sum, List.sum_reverse, strictOddListOfFinset_sum]
        have ht := t.2
        omega }
  invFun s :=
    have hsum := s.sum_eq
    have hpeak_eq : 2 * (s.peak / 2) + 1 = s.peak := by
      obtain ⟨m, hm⟩ := s.peak_odd; omega
    have hn : s.peak / 2 < N := by omega
    let n : Fin N := ⟨s.peak / 2, hn⟩
    ⟨⟨n, finsetOfStrictOddList n.1 s.left, finsetOfStrictOddList n.1 s.right.reverse⟩, by
      have hL_eq := strictOddListOfFinset_finsetOfStrictOddList s.left_odd
        (fun x hx ↦ by rw [hpeak_eq]; exact s.left_lt_peak x hx) s.left_sorted
      have hR_eq := strictOddListOfFinset_finsetOfStrictOddList
        (fun x hx ↦ s.right_odd x (List.mem_reverse.mp hx))
        (fun x hx ↦ by rw [hpeak_eq]; exact s.right_lt_peak x (List.mem_reverse.mp hx))
        (List.pairwise_reverse.mpr s.right_sorted)
      have hL_sum := strictOddListOfFinset_sum n.1 (finsetOfStrictOddList n.1 s.left)
      have hR_sum := strictOddListOfFinset_sum n.1 (finsetOfStrictOddList n.1 s.right.reverse)
      rw [hL_eq] at hL_sum
      rw [hR_eq, List.sum_reverse] at hR_sum
      dsimp only
      rw [← hL_sum, ← hR_sum]
      dsimp only [n]
      omega⟩
  left_inv t := by
    obtain ⟨⟨⟨m, hm⟩, sL, sR⟩, hsum⟩ := t
    have hm_div : (2 * m + 1) / 2 = m := by omega
    dsimp only
    refine Subtype.ext (sigma_fin_prod_ext (α := fun k ↦ Finset (Fin k)) hm_div ?_ ?_)
    · refine finset_fin_heq hm_div fun k₁ k₂ hk ↦ ?_
      change k₁ ∈ finsetOfStrictOddList ((2 * m + 1) / 2) (strictOddListOfFinset m sL) ↔ k₂ ∈ sL
      simp only [finsetOfStrictOddList, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk_eq : k₁ = ⟨k₂.1, by omega⟩ := Fin.ext hk
      rw [hk_eq]
      exact mem_strictOddListOfFinset_iff m sL k₂
    · refine finset_fin_heq hm_div fun k₁ k₂ hk ↦ ?_
      change k₁ ∈ finsetOfStrictOddList ((2 * m + 1) / 2)
        (strictOddListOfFinset m sR).reverse.reverse ↔ k₂ ∈ sR
      rw [List.reverse_reverse]
      simp only [finsetOfStrictOddList, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk_eq : k₁ = ⟨k₂.1, by omega⟩ := Fin.ext hk
      rw [hk_eq]
      exact mem_strictOddListOfFinset_iff m sR k₂
  right_inv s := by
    have hpeak_eq : 2 * (s.peak / 2) + 1 = s.peak := by
      obtain ⟨m, hm⟩ := s.peak_odd; omega
    refine OddStronglyUnimodalSeq.ext ?_ hpeak_eq ?_
    · exact strictOddListOfFinset_finsetOfStrictOddList s.left_odd
        (fun x hx ↦ by rw [hpeak_eq]; exact s.left_lt_peak x hx) s.left_sorted
    · rw [← List.reverse_inj, List.reverse_reverse]
      exact strictOddListOfFinset_finsetOfStrictOddList
        (fun x hx ↦ s.right_odd x (List.mem_reverse.mp hx))
        (fun x hx ↦ by rw [hpeak_eq]; exact s.right_lt_peak x (List.mem_reverse.mp hx))
        (List.pairwise_reverse.mpr s.right_sorted)

private noncomputable def geomOddSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  expand (2 * k + 1) (Nat.succ_ne_zero _) (mk fun _ ↦ (1 : R))

private lemma one_sub_X_pow_mul_geomOddSeries (R : Type*) [CommRing R] (k : ℕ) :
    (1 - (X : R⟦X⟧) ^ (2 * k + 1)) * geomOddSeries R k = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, geomOddSeries, coeff_X_pow_mul', coeff_one]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    by_cases hd : 2 * k + 1 ∣ m
    · obtain ⟨q, rfl⟩ := hd
      have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ hm (by simp [h])
      have hle : 2 * k + 1 ≤ (2 * k + 1) * q := Nat.le_mul_of_pos_right _ hq
      have hsub : (2 * k + 1) * q - (2 * k + 1) = (2 * k + 1) * (q - 1) := by
        rw [Nat.mul_sub, mul_one]
      rw [coeff_expand_mul, coeff_mk, ite_eq_left_iff.mpr fun h ↦ absurd hle h, hsub,
        coeff_expand_mul, coeff_mk, sub_self]
    · rw [coeff_expand_of_not_dvd _ _ _ hd, zero_sub, neg_eq_zero]
      split_ifs with hle
      · refine coeff_expand_of_not_dvd _ _ _ fun ⟨q, hq⟩ ↦ hd ⟨q + 1, ?_⟩
        calc m = m - (2 * k + 1) + (2 * k + 1) := (Nat.sub_add_cancel hle).symm
          _ = (2 * k + 1) * q + (2 * k + 1) := by rw [hq]
          _ = (2 * k + 1) * (q + 1) := by ring
      · rfl

private lemma isUnit_qPochhammer_odd (R : Type*) [CommRing R] (m : ℕ) :
    IsUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) m) := by
  rw [isUnit_iff_constantCoeff, qPochhammer_def, map_prod]
  convert isUnit_one
  exact Finset.prod_eq_one fun k _ ↦ by simp

private lemma ringInverse_qPochhammer_odd (R : Type*) [CommRing R] (m : ℕ) :
    Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
      ∏ k ∈ Finset.range m, geomOddSeries R k := by
  refine (isUnit_qPochhammer_odd R m).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (isUnit_qPochhammer_odd R m), qPochhammer_def,
    ← Finset.prod_mul_distrib]
  refine (Finset.prod_eq_one fun k _ ↦ ?_).symm
  rw [← pow_mul, ← pow_succ']
  exact one_sub_X_pow_mul_geomOddSeries R k

private lemma coeff_prod_geomOddSeries (R : Type*) [CommRing R] (n a : ℕ) {N : ℕ} (haN : a ≤ N) :
    coeff a (∏ k ∈ Finset.range (n + 1), geomOddSeries R k) =
      (((Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
        fun f ↦ ∑ k : Fin (n + 1), (2 * k.1 + 1) * (f k).1 = a).card : R) := by
  classical
  have hprod : (∏ k ∈ Finset.range (n + 1), geomOddSeries R k) =
      ∏ k : Fin (n + 1), geomOddSeries R k.1 := (Fin.prod_univ_eq_prod_range _ _).symm
  rw [hprod]
  let m : Fin (n + 1) → ℕ+ := fun k ↦ ⟨2 * k.1 + 1, Nat.succ_pos _⟩
  have hexp : ∀ k : Fin (n + 1),
      geomOddSeries R k.1 = expand (m k) (m k).ne_zero (mk fun _ ↦ (1 : R)) := fun _ ↦ rfl
  simp_rw [hexp]
  rw [coeff_prod_expand (s := Finset.univ) (m := m) (f := fun _ ↦ mk fun _ ↦ (1 : R))]
  simp only [coeff_mk, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_nbij'
    (fun l k ↦ ⟨min (l k) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    (fun f ↦ Finsupp.equivFunOnFinite.symm fun k ↦ (f k).1) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_weightedFinsuppAntidiag] at hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hl.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : (m k : ℕ) * l k ≤ a := Finset.mul_le_of_mem_weightedFinsuppAntidiag
      (Finset.mem_weightedFinsuppAntidiag.mpr hl) k
    have hk1 : 1 ≤ (m k : ℕ) := (m k).pos
    have hlk : l k ≤ a := by nlinarith
    simp [m, Nat.min_eq_left (hlk.trans haN)]
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_coe, Finset.mem_weightedFinsuppAntidiag]
    exact ⟨Finset.subset_univ _, hf⟩
  · intro l hl
    rw [Finset.mem_coe] at hl
    ext k
    have hle : (m k : ℕ) * l k ≤ a := Finset.mul_le_of_mem_weightedFinsuppAntidiag hl k
    have hk1 : 1 ≤ (m k : ℕ) := (m k).pos
    have hlk : l k ≤ a := by nlinarith
    simp [Nat.min_eq_left (hlk.trans haN)]
  · intro f _
    ext k
    simp [Nat.min_eq_left (Nat.le_of_lt_succ (f k).2)]

private lemma ringInverse_qPochhammer_odd_sq (R : Type*) [CommRing R] (n : ℕ) :
    Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) =
      (∏ k ∈ Finset.range (n + 1), geomOddSeries R k) ^ 2 := by
  rw [← ringInverse_qPochhammer_odd, Ring.inverse_pow]

private lemma coeff_ringInverse_qPochhammer_odd_sq (R : Type*) [CommRing R] (n M : ℕ) {N : ℕ}
    (hMN : M ≤ N) :
    coeff M (Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2)) =
      (((Finset.univ : Finset ((Fin (n + 1) → Fin (N + 1)) ×
        (Fin (n + 1) → Fin (N + 1)))).filter
        fun p ↦ (∑ k : Fin (n + 1), (2 * k.1 + 1) * (p.1 k).1) +
          (∑ k : Fin (n + 1), (2 * k.1 + 1) * (p.2 k).1) = M).card : R) := by
  classical
  rw [ringInverse_qPochhammer_odd_sq, sq, coeff_mul]
  let S (a : ℕ) := (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
    fun f ↦ ∑ k : Fin (n + 1), (2 * k.1 + 1) * (f k).1 = a
  have hsum : ∑ p ∈ Finset.antidiagonal M,
      coeff p.1 (∏ k ∈ Finset.range (n + 1), geomOddSeries R k) *
      coeff p.2 (∏ k ∈ Finset.range (n + 1), geomOddSeries R k) =
      ∑ p ∈ Finset.antidiagonal M, ((S p.1 ×ˢ S p.2).card : R) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ N := by omega
    have hp2 : p.2 ≤ N := by omega
    rw [coeff_prod_geomOddSeries R n p.1 hp1, coeff_prod_geomOddSeries R n p.2 hp2,
      ← Nat.cast_mul, Finset.card_product]
  rw [hsum, ← Nat.cast_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.antidiagonal M)
    (f := fun p : (Fin (n + 1) → Fin (N + 1)) × (Fin (n + 1) → Fin (N + 1)) ↦
      (∑ k : Fin (n + 1), (2 * k.1 + 1) * (p.1 k).1,
       ∑ k : Fin (n + 1), (2 * k.1 + 1) * (p.2 k).1))
    (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_coe, Finset.mem_antidiagonal]
      exact hp)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := Finset.mem_antidiagonal.mp hb
  congr 1
  ext p
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.ext_iff]
  refine ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

/-- Generating function identity for `ou(n)` (`\eqref{eq:gf}`):
`OU(q) = ∑_{n ≥ 0} q^{2n+1} / (q; q^2)_{n+1}^2`. -/
theorem ouSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ouSeries R = ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n + 1) *
      Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) := by
  classical
  let term : ℕ → R⟦X⟧ := fun n ↦
    (X : R⟦X⟧) ^ (2 * n + 1) * Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2)
  have hhas : HasSum term (ouSeries R) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro N
    suffices ∑ n ∈ Finset.range N, coeff N (term n) = coeff N (ouSeries R) by
      rw [← this]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      dsimp only [term]
      rw [coeff_X_pow_mul']
      simp [show ¬ 2 * n + 1 ≤ N by omega]
    have hou : ou N = Fintype.card (OddUnimodalSeq N) := rfl
    rw [coeff_ouSeries, hou, ← Fintype.card_congr (equivOddUnimodalCode N)]
    have hfib : (Fintype.card (OddUnimodalCode N) : R) =
        ∑ n : Fin N, coeff N (term n.1) := by
      unfold OddUnimodalCode
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [term]
      rw [coeff_X_pow_mul']
      by_cases hn : 2 * n.1 + 1 ≤ N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h,
          coeff_ringInverse_qPochhammer_odd_sq R n.1 (N - (2 * n.1 + 1)) (Nat.sub_le N _)]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
          Finset.sum_eq_zero (fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hn),
          Nat.cast_zero]
    rw [hfib]
    exact (Fin.sum_univ_eq_sum_range (fun n ↦ coeff N (term n)) N).symm
  exact hhas.tsum_eq.symm

private lemma coeff_qPochhammer_neg_odd_sq (R : Type*) [CommRing R] (n M : ℕ) :
    coeff M (qPochhammer (-X : R⟦X⟧) (X ^ 2) n ^ 2) =
      (((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
        fun p ↦ (∑ k ∈ p.1, (2 * k.1 + 1)) + (∑ k ∈ p.2, (2 * k.1 + 1)) = M).card : R) := by
  classical
  have hprod : qPochhammer (-X : R⟦X⟧) (X ^ 2) n =
      ∏ k : Fin n, (1 + (X : R⟦X⟧) ^ (2 * k.1 + 1)) := by
    rw [qPochhammer_def, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
  have hsum : qPochhammer (-X : R⟦X⟧) (X ^ 2) n =
      ∑ s : Finset (Fin n), (X : R⟦X⟧) ^ (∑ k ∈ s, (2 * k.1 + 1)) := by
    rw [hprod, Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hsum, sq, Finset.sum_mul_sum,
    ← Finset.sum_product (f := fun p : Finset (Fin n) × Finset (Fin n) ↦
      (X : R⟦X⟧) ^ (∑ k ∈ p.1, (2 * k.1 + 1)) * (X : R⟦X⟧) ^ (∑ k ∈ p.2, (2 * k.1 + 1))),
    map_sum]
  simp_rw [← pow_add, coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product, true_and]
  exact eq_comm

/-- Generating function identity for `ou*(n)` (`\eqref{eq:gf}`):
`OU*(q) = ∑_{n ≥ 0} q^{2n+1} (-q; q^2)_n^2`. -/
theorem ouStarSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ouStarSeries R = ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n + 1) *
      qPochhammer (-X : R⟦X⟧) (X ^ 2) n ^ 2 := by
  classical
  let term : ℕ → R⟦X⟧ := fun n ↦
    (X : R⟦X⟧) ^ (2 * n + 1) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n ^ 2
  have hhas : HasSum term (ouStarSeries R) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro N
    suffices ∑ n ∈ Finset.range N, coeff N (term n) = coeff N (ouStarSeries R) by
      rw [← this]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      dsimp only [term]
      rw [coeff_X_pow_mul']
      simp [show ¬ 2 * n + 1 ≤ N by omega]
    have houStar : ouStar N = Fintype.card (OddStronglyUnimodalSeq N) := rfl
    rw [coeff_ouStarSeries, houStar, ← Fintype.card_congr (equivOddStronglyUnimodalCode N)]
    have hfib : (Fintype.card (OddStronglyUnimodalCode N) : R) =
        ∑ n : Fin N, coeff N (term n.1) := by
      unfold OddStronglyUnimodalCode
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [term]
      rw [coeff_X_pow_mul']
      by_cases hn : 2 * n.1 + 1 ≤ N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, coeff_qPochhammer_neg_odd_sq]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
          Finset.sum_eq_zero (fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hn),
          Nat.cast_zero]
    rw [hfib]
    exact (Fin.sum_univ_eq_sum_range (fun n ↦ coeff N (term n)) N).symm
  exact hhas.tsum_eq.symm

end CombinatorialGF

/-! ### Classical Theta and Pentagonal Identities (`\label{lem2}`) -/

section LemmaTwo

private lemma eight_mul_tri_add_one (n : ℕ) :
    8 * (n * (n + 1) / 2) + 1 = (2 * n + 1) ^ 2 := by
  have ht : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  linarith [show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring]

/-- First identity of Lemma 2 (`\label{lem2}`):
`∑_{n ≥ 0} q^{(2n+1)^2} = q (q^{16}; q^{16})_∞^2 / (q^8; q^8)_∞`. -/
theorem lem2_odd_squares (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' n : ℕ, (X : R⟦X⟧) ^ ((2 * n + 1) ^ 2) =
      X * (expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R))) := by
  have hpsi : ramanujanPsi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * Ring.inverse (pentagonalSeries R) := by
    refine (isUnit_pentagonalSeries R).mul_left_cancel ?_
    calc pentagonalSeries R * ramanujanPsi R
        = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := pentagonalSeries_mul_ramanujanPsi
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            (pentagonalSeries R * Ring.inverse (pentagonalSeries R)) := by
            rw [Ring.mul_inverse_cancel _ (isUnit_pentagonalSeries R), mul_one]
      _ = pentagonalSeries R * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            Ring.inverse (pentagonalSeries R)) := by ring
  have hexp : expand 8 (NeZero.ne 8) (ramanujanPsi R) =
      expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) := by
    rw [hpsi, map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 8)
      (isUnit_pentagonalSeries R), ← expand_mul 8 (NeZero.ne 8) 2 (NeZero.ne 2)]
  rw [← hexp]
  have hhas : HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ ((2 * n + 1) ^ 2))
      (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
    have h0 := hasSum_expand (hasSum_ramanujanPsi (R := R)) 8 (NeZero.ne 8)
    rw [WithPiTopology.hasSum_iff_hasSum_coeff] at h0 ⊢
    intro d
    rcases d with _ | d
    · have h0_rhs : coeff 0 ((X : R⟦X⟧) * expand 8 (NeZero.ne 8) (ramanujanPsi R)) = 0 := by
        rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
        simp
      rw [h0_rhs]
      convert hasSum_zero (α := R) using 1
      ext i
      rw [coeff_X_pow, ite_eq_right_iff]
      intro h; simp [sq] at h
    · have hterm : (fun n : ℕ ↦ coeff (d + 1) ((X : R⟦X⟧) ^ ((2 * n + 1) ^ 2))) =
          fun n : ℕ ↦ coeff d (expand 8 (NeZero.ne 8) ((X : R⟦X⟧) ^ (n * (n + 1) / 2))) := by
        funext n
        rw [← eight_mul_tri_add_one n, pow_add, pow_one, mul_comm _ (X : R⟦X⟧)]
        nth_rw 1 [← pow_one (X : R⟦X⟧)]
        rw [coeff_X_pow_mul, map_pow (expand 8 (NeZero.ne 8)), expand_X, ← pow_mul]
      have hd_rhs : coeff (d + 1) ((X : R⟦X⟧) * expand 8 (NeZero.ne 8) (ramanujanPsi R)) =
          coeff d (expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
        nth_rw 1 [← pow_one (X : R⟦X⟧)]
        exact coeff_X_pow_mul _ 1 d
      rw [hterm, hd_rhs]
      exact h0 d
  exact hhas.tsum_eq

/-- Second identity of Lemma 2 (`\label{lem2}`, Gauss's identity):
`∑_{n ∈ ℤ} (-1)^n q^{n^2} = (q)_∞^2 / (q^2; q^2)_∞`. -/
theorem lem2_gauss_phi_neg (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' n : ℤ, (Int.negOnePow n : R⟦X⟧) * (X : R⟦X⟧) ^ (n.natAbs ^ 2) =
      pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
  have htsum : ∑' n : ℤ, (Int.negOnePow n : R⟦X⟧) * (X : R⟦X⟧) ^ (n.natAbs ^ 2) =
      rescale (-1) (ramanujanPhi R) := by
    simpa [Units.smul_def, zsmul_eq_mul] using
      (hasSum_rescale_neg_one_ramanujanPhi (R := R)).tsum_eq
  rw [htsum]
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  calc rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = pentagonalSeries R ^ 2 := rescale_neg_one_ramanujanPhi_mul
    _ = pentagonalSeries R ^ 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R))) := by
          rw [Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 2)), mul_one]
    _ = pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by ring

/-- Third identity of Lemma 2 (`\label{lem2}`, Euler's pentagonal number theorem):
`(q)_∞ = ∑_{n ∈ ℤ} (-1)^n q^{n(3n-1)/2}`. -/
theorem lem2_euler_pentagonal (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    pentagonalSeries R = ∑' n : ℤ, (Int.negOnePow n : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal n :=
  WithPiTopology.pentagonalSeries_eq_tsum R

end LemmaTwo

/-! ### Four-Dissection of an Eta-Quotient (`\label{lem:phi4a}`) -/

section PhiFourDissection

/-- Component `F_0(q) := (q^2; q^2)_∞^{15} / ((q)_∞^8 (q^4; q^4)_∞^6)` of Lemma 4
(`\label{lem:phi4a}`). -/
noncomputable def dissectF0 (R : Type*) [CommRing R] : R⟦X⟧ :=
  expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 15 *
    Ring.inverse (pentagonalSeries R ^ 8 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6)

/-- Component `F_1(q) := 2 (q^2; q^2)_∞^9 / ((q)_∞^6 (q^4; q^4)_∞^2)` of Lemma 4
(`\label{lem:phi4a}`). -/
noncomputable def dissectF1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  (2 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 *
    Ring.inverse (pentagonalSeries R ^ 6 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2))

/-- Component `F_2(q) := 4 (q^2; q^2)_∞^3 (q^4; q^4)_∞^2 / (q)_∞^4` of Lemma 4
(`\label{lem:phi4a}`). -/
noncomputable def dissectF2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
    expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
    Ring.inverse (pentagonalSeries R ^ 4))

/-- Component `F_3(q) := 8 (q^4; q^4)_∞^6 / ((q)_∞^2 (q^2; q^2)_∞^3)` of Lemma 4
(`\label{lem:phi4a}`). -/
noncomputable def dissectF3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  (8 : ℕ) • (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
    Ring.inverse (pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3))

lemma dissectF0_def (R : Type*) [CommRing R] :
    dissectF0 R = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 15 *
      Ring.inverse (pentagonalSeries R ^ 8 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6) := rfl

lemma dissectF1_def (R : Type*) [CommRing R] :
    dissectF1 R = (2 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 *
      Ring.inverse (pentagonalSeries R ^ 6 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2)) := rfl

lemma dissectF2_def (R : Type*) [CommRing R] :
    dissectF2 R = (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      Ring.inverse (pentagonalSeries R ^ 4)) := rfl

lemma dissectF3_def (R : Type*) [CommRing R] :
    dissectF3 R = (8 : ℕ) • (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
      Ring.inverse (pentagonalSeries R ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3)) := rfl

private lemma expand_pent_comp {R : Type*} [CommRing R] {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (expand_mul m hm n hn f).symm

/-- Four-dissection identity (`\label{lem:phi4a}`):
`(q^2; q^2)_∞ (q^4; q^4)_∞^6 / ((q)_∞^2 (q^8; q^8)_∞^4) = ∑_{j=0}^3 q^j F_j(q^4)`. -/
theorem lem_phi4a (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) =
      expand 4 (NeZero.ne 4) (dissectF0 R) +
        X * expand 4 (NeZero.ne 4) (dissectF1 R) +
        X ^ 2 * expand 4 (NeZero.ne 4) (dissectF2 R) +
        X ^ 3 * expand 4 (NeZero.ne 4) (dissectF3 R) := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f8 := expand 8 (NeZero.ne 8) f1
  set f16 := expand 16 (NeZero.ne 16) f1
  set phi1 := ramanujanPhi R
  set phi2 := expand 2 (NeZero.ne 2) phi1
  set phi4 := expand 4 (NeZero.ne 4) phi1
  set psi8 := expand 8 (NeZero.ne 8) (ramanujanPsi R)
  have hu1 : IsUnit f1 := isUnit_pentagonalSeries R
  have hu2 : IsUnit f2 := isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have hu4 : IsUnit f4 := isUnit_expand_pentagonalSeries R (NeZero.ne 4)
  have hu8 : IsUnit f8 := isUnit_expand_pentagonalSeries R (NeZero.ne 8)
  have hu16 : IsUnit f16 := isUnit_expand_pentagonalSeries R (NeZero.ne 16)
  have hphi1 : phi1 * f1 ^ 2 * f4 ^ 2 = f2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
  have hphi2 : phi2 * f2 ^ 2 * f8 ^ 2 = f4 ^ 5 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_pent_comp (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
      expand_pent_comp (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h
    exact h
  have hphi4 : phi4 * f4 ^ 2 * f16 ^ 2 = f8 ^ 5 := by
    have h := congrArg (expand 4 (NeZero.ne 4)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl] at h
    exact h
  have hpsi8 : f8 * psi8 = f16 ^ 2 := by
    have h := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, expand_pent_comp (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 16) rfl] at h
    exact h
  have hdis1 : phi1 = phi4 + (2 : ℕ) • (X * psi8) := ramanujanPhi_eq_expand_four_add
  have hdis2 : phi2 ^ 2 = phi4 ^ 2 + (4 : ℕ) • (X ^ 2 * psi8 ^ 2) := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (ramanujanPhi_sq_eq_expand_two_add (R := R))
    rw [map_pow, map_add, map_pow, map_nsmul, map_mul, map_pow, expand_X,
      expand_pent_comp (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_pent_comp (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl] at h
    exact h
  have hF0 : expand 4 (NeZero.ne 4) (dissectF0 R) =
      f8 ^ 15 * Ring.inverse (f4 ^ 8 * f16 ^ 6) := by
    dsimp only [dissectF0]
    rw [map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 4)
        ((hu1.pow 8).mul (hu4.pow 6)),
      map_mul, map_pow, map_pow,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl]
  have hF1 : expand 4 (NeZero.ne 4) (dissectF1 R) =
      (2 : ℕ) • (f8 ^ 9 * Ring.inverse (f4 ^ 6 * f16 ^ 2)) := by
    dsimp only [dissectF1]
    rw [map_nsmul, map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 4)
        ((hu1.pow 6).mul (hu4.pow 2)),
      map_mul, map_pow, map_pow,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl]
  have hF2 : expand 4 (NeZero.ne 4) (dissectF2 R) =
      (4 : ℕ) • (f8 ^ 3 * f16 ^ 2 * Ring.inverse (f4 ^ 4)) := by
    dsimp only [dissectF2]
    rw [map_nsmul, map_mul, map_mul, map_pow, map_pow,
      expand_ringInverse_of_isUnit (NeZero.ne 4) (hu1.pow 4), map_pow,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl]
  have hF3 : expand 4 (NeZero.ne 4) (dissectF3 R) =
      (8 : ℕ) • (f16 ^ 6 * Ring.inverse (f4 ^ 2 * f8 ^ 3)) := by
    dsimp only [dissectF3]
    rw [map_nsmul, map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 4)
        ((hu1.pow 2).mul (hu2.pow 3)),
      map_mul, map_pow, map_pow,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl,
      expand_pent_comp (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl]
  rw [hF0, hF1, hF2, hF3]
  set D := f1 ^ 2 * f2 ^ 4 * f4 ^ 8 * f8 ^ 4 * f16 ^ 6
  have hD : IsUnit D :=
    ((((hu1.pow 2).mul (hu2.pow 4)).mul (hu4.pow 8)).mul (hu8.pow 4)).mul (hu16.pow 6)
  refine hD.mul_left_cancel ?_
  have hL : D * (f2 * f4 ^ 6 * Ring.inverse (f1 ^ 2 * f8 ^ 4)) =
      (phi1 * f1 ^ 2 * f4 ^ 2) * (phi2 * f2 ^ 2 * f8 ^ 2) ^ 2 * (f4 ^ 4 * f16 ^ 6) := by
    have hinv : D * (f2 * f4 ^ 6 * Ring.inverse (f1 ^ 2 * f8 ^ 4)) =
        (f2 ^ 5 * f4 ^ 14 * f16 ^ 6) *
          ((f1 ^ 2 * f8 ^ 4) * Ring.inverse (f1 ^ 2 * f8 ^ 4)) := by ring
    rw [hinv, Ring.mul_inverse_cancel _ ((hu1.pow 2).mul (hu8.pow 4)), mul_one, hphi1, hphi2]
    ring
  have hR0 : D * (f8 ^ 15 * Ring.inverse (f4 ^ 8 * f16 ^ 6)) =
      (phi4 * f4 ^ 2 * f16 ^ 2) ^ 3 * (f1 ^ 2 * f2 ^ 4 * f8 ^ 4) := by
    have hinv : D * (f8 ^ 15 * Ring.inverse (f4 ^ 8 * f16 ^ 6)) =
        (f1 ^ 2 * f2 ^ 4 * f8 ^ 19) *
          ((f4 ^ 8 * f16 ^ 6) * Ring.inverse (f4 ^ 8 * f16 ^ 6)) := by ring
    rw [hinv, Ring.mul_inverse_cancel _ ((hu4.pow 8).mul (hu16.pow 6)), mul_one, hphi4]
    ring
  have hR1 : D * (X * ((2 : ℕ) • (f8 ^ 9 * Ring.inverse (f4 ^ 6 * f16 ^ 2)))) =
      (2 : ℕ) • (X * (phi4 * f4 ^ 2 * f16 ^ 2) ^ 2 * (f8 * psi8) *
        (f1 ^ 2 * f2 ^ 4 * f4 ^ 2 * f8 ^ 3 * f16 ^ 2)) := by
    have hinv : D * (X * ((2 : ℕ) • (f8 ^ 9 * Ring.inverse (f4 ^ 6 * f16 ^ 2)))) =
        (2 : ℕ) • (X * f1 ^ 2 * f2 ^ 4 * f4 ^ 2 * f8 ^ 13 * f16 ^ 4 *
          ((f4 ^ 6 * f16 ^ 2) * Ring.inverse (f4 ^ 6 * f16 ^ 2))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hinv, Ring.mul_inverse_cancel _ ((hu4.pow 6).mul (hu16.pow 2)), mul_one, hphi4, hpsi8]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hR2 : D * (X ^ 2 * ((4 : ℕ) • (f8 ^ 3 * f16 ^ 2 * Ring.inverse (f4 ^ 4)))) =
      (4 : ℕ) • (X ^ 2 * (phi4 * f4 ^ 2 * f16 ^ 2) * (f8 * psi8) ^ 2 *
        (f1 ^ 2 * f2 ^ 4 * f4 ^ 4 * f8 ^ 2 * f16 ^ 4)) := by
    have hinv : D * (X ^ 2 * ((4 : ℕ) • (f8 ^ 3 * f16 ^ 2 * Ring.inverse (f4 ^ 4)))) =
        (4 : ℕ) • (X ^ 2 * f1 ^ 2 * f2 ^ 4 * f4 ^ 4 * f8 ^ 7 * f16 ^ 8 *
          (f4 ^ 4 * Ring.inverse (f4 ^ 4))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hinv, Ring.mul_inverse_cancel _ (hu4.pow 4), mul_one, hphi4, hpsi8]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hR3 : D * (X ^ 3 * ((8 : ℕ) • (f16 ^ 6 * Ring.inverse (f4 ^ 2 * f8 ^ 3)))) =
      (8 : ℕ) • (X ^ 3 * (f8 * psi8) ^ 3 * (f1 ^ 2 * f2 ^ 4 * f4 ^ 6 * f8 * f16 ^ 6)) := by
    have hinv : D * (X ^ 3 * ((8 : ℕ) • (f16 ^ 6 * Ring.inverse (f4 ^ 2 * f8 ^ 3)))) =
        (8 : ℕ) • (X ^ 3 * f1 ^ 2 * f2 ^ 4 * f4 ^ 6 * f8 * f16 ^ 12 *
          ((f4 ^ 2 * f8 ^ 3) * Ring.inverse (f4 ^ 2 * f8 ^ 3))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hinv, Ring.mul_inverse_cancel _ ((hu4.pow 2).mul (hu8.pow 3)), mul_one, hpsi8]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hL, mul_add, mul_add, mul_add, hR0, hR1, hR2, hR3]
  have htheta : phi1 * phi2 ^ 2 =
      phi4 ^ 3 + (2 : ℕ) • (X * phi4 ^ 2 * psi8) + (4 : ℕ) • (X ^ 2 * phi4 * psi8 ^ 2) +
        (8 : ℕ) • (X ^ 3 * psi8 ^ 3) := by
    rw [hdis1, hdis2]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hmul := congrArg (· * (f1 ^ 2 * f2 ^ 4 * f4 ^ 6 * f8 ^ 4 * f16 ^ 6)) htheta
  have hL_eq : (phi1 * phi2 ^ 2) * (f1 ^ 2 * f2 ^ 4 * f4 ^ 6 * f8 ^ 4 * f16 ^ 6) =
      (phi1 * f1 ^ 2 * f4 ^ 2) * (phi2 * f2 ^ 2 * f8 ^ 2) ^ 2 * (f4 ^ 4 * f16 ^ 6) := by ring
  have hR_eq : (phi4 ^ 3 + (2 : ℕ) • (X * phi4 ^ 2 * psi8) +
      (4 : ℕ) • (X ^ 2 * phi4 * psi8 ^ 2) + (8 : ℕ) • (X ^ 3 * psi8 ^ 3)) *
      (f1 ^ 2 * f2 ^ 4 * f4 ^ 6 * f8 ^ 4 * f16 ^ 6) =
      (phi4 * f4 ^ 2 * f16 ^ 2) ^ 3 * (f1 ^ 2 * f2 ^ 4 * f8 ^ 4) +
      (2 : ℕ) • (X * (phi4 * f4 ^ 2 * f16 ^ 2) ^ 2 * (f8 * psi8) *
        (f1 ^ 2 * f2 ^ 4 * f4 ^ 2 * f8 ^ 3 * f16 ^ 2)) +
      (4 : ℕ) • (X ^ 2 * (phi4 * f4 ^ 2 * f16 ^ 2) * (f8 * psi8) ^ 2 *
        (f1 ^ 2 * f2 ^ 4 * f4 ^ 4 * f8 ^ 2 * f16 ^ 4)) +
      (8 : ℕ) • (X ^ 3 * (f8 * psi8) ^ 3 * (f1 ^ 2 * f2 ^ 4 * f4 ^ 6 * f8 * f16 ^ 6)) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [← hL_eq, ← hR_eq]
  exact hmul

end PhiFourDissection

/-! ### Parity Lemma for `(-q; q^2)_n^2 - (-q^2; q^4)_n` (`\label{lem3}`) -/

section LemmaThree

private lemma two_dvd_coeff_odd_qPochhammer_sq (n m : ℕ) :
    (2 : ℤ) ∣ coeff (2 * m + 1) (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hrec : qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (n + 1) ^ 2 =
        qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2 +
          (2 : ℕ) • ((X : ℤ⟦X⟧) ^ (2 * n + 1) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2) +
          (X : ℤ⟦X⟧) ^ (4 * n + 2) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2 := by
      rw [qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
      have hsq : (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2 =
          1 + 2 * (X : ℤ⟦X⟧) ^ (2 * n + 1) + (X : ℤ⟦X⟧) ^ (4 * n + 2) := by
        rw [show 4 * n + 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add]
        ring
      rw [mul_pow, hsq]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hrec, map_add, map_add, map_nsmul, coeff_X_pow_mul', coeff_X_pow_mul']
    refine dvd_add (dvd_add (ih m) (dvd_mul_right 2 _)) ?_
    split_ifs with hle
    · have hidx : 2 * m + 1 - (4 * n + 2) = 2 * (m - (2 * n + 1)) + 1 := by omega
      rw [hidx]
      exact ih (m - (2 * n + 1))
    · exact dvd_zero 2

/-- Lemma 3 (`\label{lem3}`): for every `n : ℕ`, every even-degree coefficient of
`(-q; q^2)_n^2 - (-q^2; q^4)_n` is divisible by `4`. -/
theorem lem3 (n k : ℕ) :
    (4 : ℤ) ∣ coeff (2 * k)
      (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2 - qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    let P := qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n
    let Q := qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) n
    have hP : qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (n + 1) ^ 2 =
        P ^ 2 + (X : ℤ⟦X⟧) ^ (4 * n + 2) * P ^ 2 +
          (2 : ℕ) • ((X : ℤ⟦X⟧) ^ (2 * n + 1) * P ^ 2) := by
      dsimp only [P]
      rw [qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
      have hsq : (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2 =
          1 + 2 * (X : ℤ⟦X⟧) ^ (2 * n + 1) + (X : ℤ⟦X⟧) ^ (4 * n + 2) := by
        rw [show 4 * n + 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add]
        ring
      rw [mul_pow, hsq]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hQ : qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) (n + 1) =
        Q + (X : ℤ⟦X⟧) ^ (4 * n + 2) * Q := by
      dsimp only [Q]
      rw [qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add,
        show 2 + 4 * n = 4 * n + 2 by omega]
      ring
    have hdiff : qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (n + 1) ^ 2 -
        qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) (n + 1) =
        (P ^ 2 - Q) + (X : ℤ⟦X⟧) ^ (4 * n + 2) * (P ^ 2 - Q) +
          (2 : ℕ) • ((X : ℤ⟦X⟧) ^ (2 * n + 1) * P ^ 2) := by
      rw [hP, hQ]
      ring
    rw [hdiff, map_add, map_add, map_nsmul, coeff_X_pow_mul', coeff_X_pow_mul']
    refine dvd_add (dvd_add (ih k) ?_) ?_
    · split_ifs with hle
      · have hidx : 2 * k - (4 * n + 2) = 2 * (k - (2 * n + 1)) := by omega
        rw [hidx]
        exact ih (k - (2 * n + 1))
      · exact dvd_zero 4
    · split_ifs with hle
      · have hidx : 2 * k - (2 * n + 1) = 2 * (k - n - 1) + 1 := by omega
        rw [hidx]
        obtain ⟨c, hc⟩ := two_dvd_coeff_odd_qPochhammer_sq n (k - n - 1)
        exact ⟨c, by simp only [nsmul_eq_mul, Nat.cast_ofNat]; linarith⟩
      · exact dvd_zero 4

end LemmaThree

end Papers.arxiv_2610_20135
