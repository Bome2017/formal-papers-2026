module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.MultisetOps

/-!
# Parity Cones on Integer Multisets

Formalization of the parity-cone class `R(c)` (`Papers.«arxiv-2603.10728».ParityCone`) and Lemma 5
from Section 3 of Mario DeFranco, *On the leading and penultimate leading coefficients for NRS(2)
applied to a cubic polynomial* (`arXiv:2603.10728`), inside `Papers.«arxiv-2603.10728»`.

## Main declarations

* `Papers.«arxiv-2603.10728».parityCone_zero`, `Papers.«arxiv-2603.10728».ParityCone.add`,
  `Papers.«arxiv-2603.10728».parityCone_sum`, `Papers.«arxiv-2603.10728».singleton_mem_parityCone`,
  `Papers.«arxiv-2603.10728».stepTwoInterval_symm_mem_parityCone`,
  `Papers.«arxiv-2603.10728».stepTwoInterval_neg_mem_parityCone_zero`: closure and generator
  membership lemmas for `Papers.«arxiv-2603.10728».ParityCone`.
* `Papers.«arxiv-2603.10728».LiteralPaperRc.parityCone` and
  `Papers.«arxiv-2603.10728».not_literalPaperRc_zero_stepTwoInterval_neg_one_one`: relation between
  `Papers.«arxiv-2603.10728».LiteralPaperRc` and `Papers.«arxiv-2603.10728».ParityCone` and witness
  separating `[-1, 1]` from `LiteralPaperRc 0`.
* `Papers.«arxiv-2603.10728».mem_parityCone_iff_exists_union`: union-of-generators characterization
  of `Papers.«arxiv-2603.10728».ParityCone c` (`\label{d Rc}`, `\eqref{Rc}`).
* `Papers.«arxiv-2603.10728».parityCone_succ_subset`,
  `Papers.«arxiv-2603.10728».ParityCone.minkowskiAdd`,
  `Papers.«arxiv-2603.10728».ParityCone.multisetShift`: Lemma 5 (`\label{l Rc add}`), downward
  inclusion and closure under Minkowski addition and shifting.

## Formalization notes

* **`\label{d Rc}` (line 305 vs. `\eqref{Rc}`, lines 308–311, `arXiv:2603.10728`)**: Line 305 uses
  step-1 monotonicity (`Papers.«arxiv-2603.10728».LiteralPaperRc`), which fails on `[-1, 1]` at
  `c = 0` (`Papers.«arxiv-2603.10728».not_literalPaperRc_zero_stepTwoInterval_neg_one_one`). The
  intended step-2 condition (`Papers.«arxiv-2603.10728».ParityCone`) is equivalent to `\eqref{Rc}`
  (`Papers.«arxiv-2603.10728».mem_parityCone_iff_exists_union`) and satisfies Lemma 5.
-/

namespace Papers.arxiv_2603_10728

open Multiset

public section

section ParityCone

/-- The empty multiset belongs to `ParityCone c` for every `c : ℤ`. -/
theorem parityCone_zero (c : ℤ) : ParityCone c 0 := by
  simp [parityCone_def]

/-- `ParityCone c` is closed under multiset addition `+`. -/
theorem ParityCone.add {c : ℤ} {M₁ M₂ : Multiset ℤ}
    (h₁ : ParityCone c M₁) (h₂ : ParityCone c M₂) :
    ParityCone c (M₁ + M₂) := by
  rw [parityCone_def] at h₁ h₂ ⊢
  intro i
  simp only [count_add]
  exact ⟨Nat.add_le_add (h₁ i).1 (h₂ i).1, Nat.add_le_add (h₁ i).2 (h₂ i).2⟩

/-- `ParityCone c` is closed under arbitrary finite multiset sums. -/
theorem parityCone_sum {c : ℤ} {S : Multiset (Multiset ℤ)}
    (hS : ∀ M ∈ S, ParityCone c M) :
    ParityCone c S.sum := by
  induction S using Multiset.induction_on with
  | empty => exact parityCone_zero c
  | cons M S ih =>
    rw [sum_cons]
    exact (hS M (mem_cons_self M S)).add (ih fun N hN ↦ hS N (mem_cons_of_mem hN))

/-- A singleton `{m}` belongs to `ParityCone c` whenever `c ≤ m`. -/
theorem singleton_mem_parityCone {c m : ℤ} (hm : c ≤ m) : ParityCone c {m} := by
  rw [parityCone_def]
  intro i
  simp only [count_singleton]
  split_ifs <;> omega

private theorem ParityCone.of_forall_le {c : ℤ} {M : Multiset ℤ} (hM : ∀ m ∈ M, c ≤ m) :
    ParityCone c M := by
  induction M using Multiset.induction_on with
  | empty => exact parityCone_zero c
  | cons m M ih =>
    rw [← singleton_add]
    exact (singleton_mem_parityCone (hM m (mem_cons_self m M))).add
      (ih fun x hx ↦ hM x (mem_cons_of_mem hx))

private theorem stepTwoInterval_mem_parityCone_of_two_mul_le {c a b : ℤ} (hab : 2 * c ≤ a + b) :
    ParityCone c (stepTwoInterval a b) := by
  rw [parityCone_def]
  intro i
  simp only [count_stepTwoInterval, Int.even_iff]
  split_ifs <;> omega

/-- Every symmetric step-2 interval `[c - n, c + n]` belongs to `ParityCone c`. -/
theorem stepTwoInterval_symm_mem_parityCone (c n : ℤ) :
    ParityCone c (stepTwoInterval (c - n) (c + n)) :=
  stepTwoInterval_mem_parityCone_of_two_mul_le (by omega)

/-- Every centered symmetric interval `[-i, i]` belongs to `ParityCone 0`. -/
theorem stepTwoInterval_neg_mem_parityCone_zero (i : ℤ) :
    ParityCone 0 (stepTwoInterval (-i) i) :=
  stepTwoInterval_mem_parityCone_of_two_mul_le (by omega)

/-- Every multiset satisfying the literal step-1 condition `LiteralPaperRc c` also lies in
`ParityCone c`. -/
theorem LiteralPaperRc.parityCone {c : ℤ} {M : Multiset ℤ} (h : LiteralPaperRc c M) :
    ParityCone c M := by
  rw [literalPaperRc_def] at h
  rw [parityCone_def]
  intro i
  refine ⟨?_, (h i).2⟩
  have h1 := (h (i + 1)).1
  have h2 := (h i).1
  have hle : M.count (c - ↑i - 2) ≤ M.count (c - ↑i - 1) := by
    rwa [show c - ↑(i + 1) - 1 = c - ↑i - 2 by omega,
      show c - ↑(i + 1) = c - ↑i - 1 by omega] at h1
  exact hle.trans h2

/-- Witness separating `ParityCone 0` from `LiteralPaperRc 0`: the symmetric interval
`[-1, 1] = {-1, 1}` fails `LiteralPaperRc 0` at `i = 0` (`count (-1) = 1 > 0 = count 0`). -/
theorem not_literalPaperRc_zero_stepTwoInterval_neg_one_one :
    ¬ LiteralPaperRc 0 (stepTwoInterval (-1) 1) := by
  intro h
  have h0 := ((literalPaperRc_def _ _).mp h 0).1
  simp only [count_stepTwoInterval, Int.even_iff] at h0
  split_ifs at h0 <;> omega

private theorem ParityCone.count_sub_add_two_mul_le {c : ℤ} {M : Multiset ℤ}
    (hM : ParityCone c M) (j d : ℕ) :
    M.count (c - ↑(j + 2 * d)) ≤ M.count (c - ↑j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := ((parityCone_def _ _).mp hM (j + 2 * d)).1
    have hle : M.count (c - ↑(j + 2 * (d + 1))) ≤ M.count (c - ↑(j + 2 * d)) := by
      rwa [show c - ↑(j + 2 * d) - 2 = c - ↑(j + 2 * (d + 1)) by omega] at hstep
    exact hle.trans ih

private theorem fold_max_mem_of_ne_zero {S : Multiset ℕ} (hS : S ≠ 0) :
    S.fold max 0 ∈ S := by
  induction S using Multiset.induction_on with
  | empty => contradiction
  | cons a S ih =>
    rw [fold_cons_left]
    by_cases hS0 : S = 0
    · subst hS0
      simp
    · have hmem := ih hS0
      rcases le_total a (S.fold max 0) with hle | hle
      · rw [max_eq_right hle]
        exact mem_cons_of_mem hmem
      · rw [max_eq_left hle]
        exact mem_cons_self a S

private theorem le_fold_max_of_mem {S : Multiset ℕ} {a : ℕ} (ha : a ∈ S) :
    a ≤ S.fold max 0 := by
  induction S using Multiset.induction_on with
  | empty => simp at ha
  | cons b S ih =>
    rw [fold_cons_left]
    rcases mem_cons.mp ha with rfl | haS
    · exact le_max_left _ _
    · exact (ih haS).trans (le_max_right _ _)

/-- Characterization of `ParityCone c` as finite additive multiset unions of singletons `{m}` with
`c ≤ m` and symmetric step-2 intervals `[c - n, c + n]` with `1 ≤ n`. -/
theorem mem_parityCone_iff_exists_union {c : ℤ} {M : Multiset ℤ} :
    ParityCone c M ↔
      ∃ ms ns : Multiset ℤ, (∀ m ∈ ms, c ≤ m) ∧ (∀ n ∈ ns, 1 ≤ n) ∧
        M = ms + (ns.map fun n ↦ stepTwoInterval (c - n) (c + n)).sum := by
  constructor
  · intro hM
    suffices h : ∀ k : ℕ, ∀ M : Multiset ℤ, M.card = k → ParityCone c M →
        ∃ ms ns : Multiset ℤ, (∀ m ∈ ms, c ≤ m) ∧ (∀ n ∈ ns, 1 ≤ n) ∧
          M = ms + (ns.map fun n ↦ stepTwoInterval (c - n) (c + n)).sum from
      h M.card M rfl hM
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M hcard hM
      have hM' := (parityCone_def _ _).mp hM
      by_cases hall : ∀ x ∈ M, c ≤ x
      · exact ⟨M, 0, hall, by simp, by simp⟩
      · push Not at hall
        let S : Multiset ℕ := (M.filter (· < c)).map fun x ↦ (c - x).toNat
        have hS_ne : S ≠ 0 := by
          obtain ⟨x, hxM, hxc⟩ := hall
          intro h0
          have hxS : (c - x).toNat ∈ S :=
            mem_map.mpr ⟨x, mem_filter.mpr ⟨hxM, hxc⟩, rfl⟩
          rw [h0] at hxS
          exact notMem_zero _ hxS
        set n : ℕ := S.fold max 0
        have hnS : n ∈ S := fold_max_mem_of_ne_zero hS_ne
        obtain ⟨x₀, hx₀F, hx₀n⟩ := mem_map.mp hnS
        obtain ⟨hx₀M, hx₀c⟩ := mem_filter.mp hx₀F
        have hn_pos : 1 ≤ n := by omega
        have hx₀_eq : x₀ = c - (n : ℤ) := by omega
        have hcnM : c - (n : ℤ) ∈ M := hx₀_eq ▸ hx₀M
        have hminM : ∀ x ∈ M, c - (n : ℤ) ≤ x := by
          intro x hxM
          by_cases hxc : x < c
          · have hxS : (c - x).toNat ∈ S :=
              mem_map.mpr ⟨x, mem_filter.mpr ⟨hxM, hxc⟩, rfl⟩
            have hle := le_fold_max_of_mem hxS
            omega
          · omega
        let I := stepTwoInterval (c - (n : ℤ)) (c + (n : ℤ))
        have hI_le : I ≤ M := by
          rw [le_iff_count]
          intro x
          rw [count_stepTwoInterval]
          split_ifs with hxI
          · rcases hxI with ⟨hax, hxb, he1, he2⟩
            rw [Int.even_iff] at he1 he2
            have hcn_pos : 1 ≤ M.count (c - (n : ℤ)) := one_le_count_iff_mem.mpr hcnM
            by_cases hxc : x ≤ c
            · set j := (c - x).toNat
              have hjx : x = c - (j : ℤ) := by omega
              have hjn : j ≤ n := by omega
              have heven_diff : (n - j) % 2 = 0 := by omega
              set d := (n - j) / 2
              have hnd : n = j + 2 * d := by omega
              have hle := hM.count_sub_add_two_mul_le j d
              rw [← hnd] at hle
              rw [hjx]
              exact hcn_pos.trans hle
            · set j := (x - c).toNat
              have hjx : x = c + (j : ℤ) := by omega
              have hjn : j ≤ n := by omega
              have heven_diff : (n - j) % 2 = 0 := by omega
              set d := (n - j) / 2
              have hnd : n = j + 2 * d := by omega
              have hle1 := hM.count_sub_add_two_mul_le j d
              rw [← hnd] at hle1
              have hle2 := (hM' j).2
              rw [hjx]
              exact hcn_pos.trans (hle1.trans hle2)
          · exact Nat.zero_le _
        have hI_cone : ParityCone c (M - I) := by
          rw [parityCone_def]
          intro i
          have hsymm : I.count (c - i) = I.count (c + i) := by
            simp only [I, count_stepTwoInterval, Int.even_iff]
            have hiff :
                (c - n ≤ c - i ∧ c - i ≤ c + n ∧ (c - i - (c - n)) % 2 = 0 ∧
                    (c + n - (c - n)) % 2 = 0) ↔
                  c - n ≤ c + i ∧ c + i ≤ c + n ∧ (c + i - (c - n)) % 2 = 0 ∧
                    (c + n - (c - n)) % 2 = 0 := by
              constructor <;> intro h <;> refine ⟨by omega, by omega, by omega, by omega⟩
            simp only [hiff]
          refine ⟨?_, ?_⟩
          · rw [count_sub, count_sub]
            by_cases hci2 : c - i - 2 ∈ I
            · have hci : c - i ∈ I := by
                simp only [I, mem_stepTwoInterval, Int.even_iff] at hci2 ⊢
                refine ⟨by omega, by omega, by omega, by omega⟩
              rw [count_eq_one_of_mem (nodup_stepTwoInterval _ _) hci2,
                count_eq_one_of_mem (nodup_stepTwoInterval _ _) hci]
              exact Nat.sub_le_sub_right (hM' i).1 1
            · rw [count_eq_zero_of_notMem hci2, Nat.sub_zero]
              by_cases hci : c - i ∈ I
              · have hnot : c - i - 2 ∉ M := by
                  intro hmem
                  have hge := hminM _ hmem
                  simp only [I, mem_stepTwoInterval, Int.even_iff] at hci
                  apply hci2
                  simp only [I, mem_stepTwoInterval, Int.even_iff]
                  refine ⟨by omega, by omega, by omega, by omega⟩
                rw [count_eq_zero_of_notMem hnot]
                exact Nat.zero_le _
              · rw [count_eq_zero_of_notMem hci, Nat.sub_zero]
                exact (hM' i).1
          · rw [count_sub, count_sub, hsymm]
            exact Nat.sub_le_sub_right (hM' i).2 _
        have hI_mem : c - (n : ℤ) ∈ I := by
          simp only [I, mem_stepTwoInterval, Int.even_iff]
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hI_pos : 0 < I.card := card_pos.mpr fun h0 ↦ notMem_zero _ (h0 ▸ hI_mem)
        have hI_card_le : I.card ≤ M.card := card_le_card hI_le
        have hcard_lt : (M - I).card < k := by
          rw [card_sub hI_le, hcard]
          omega
        obtain ⟨ms, ns, hms, hns, hM_eq⟩ := ih (M - I).card hcard_lt (M - I) rfl hI_cone
        refine ⟨ms, (n : ℤ) ::ₘ ns, hms, ?_, ?_⟩
        · intro m hm
          rcases mem_cons.mp hm with rfl | hm'
          · exact Int.ofNat_le.mpr hn_pos
          · exact hns m hm'
        · calc
            M = (M - I) + I := (Multiset.sub_add_cancel hI_le).symm
            _ = (ms + (ns.map fun n ↦ stepTwoInterval (c - n) (c + n)).sum) + I := by
              rw [hM_eq]
            _ = ms + (((n : ℤ) ::ₘ ns).map fun n ↦ stepTwoInterval (c - n) (c + n)).sum := by
              rw [map_cons, sum_cons, add_assoc, Multiset.add_comm I]
  · rintro ⟨ms, ns, hms, hns, rfl⟩
    refine (ParityCone.of_forall_le hms).add (parityCone_sum fun J hJ ↦ ?_)
    obtain ⟨n, _, rfl⟩ := mem_map.mp hJ
    exact stepTwoInterval_symm_mem_parityCone c n

/-- Downward monotonicity of parity cones: `ParityCone (c + 1) ⊆ ParityCone c`. -/
theorem parityCone_succ_subset {c : ℤ} {M : Multiset ℤ}
    (h : ParityCone (c + 1) M) : ParityCone c M := by
  rw [parityCone_def] at h ⊢
  intro i
  refine ⟨?_, ?_⟩
  · have h1 := (h (i + 1)).1
    rwa [show c + 1 - ↑(i + 1) - 2 = c - ↑i - 2 by omega,
      show c + 1 - ↑(i + 1) = c - ↑i by omega] at h1
  · cases i with
    | zero => simp
    | succ j =>
      have h1 := (h j).1.trans (h j).2
      rwa [show c + 1 - ↑j - 2 = c - ↑(j + 1) by omega,
        show c + 1 + ↑j = c + ↑(j + 1) by omega] at h1

/-- Minkowski addition preserves parity cones: if `M₁ ∈ ParityCone c₁` and `M₂ ∈ ParityCone c₂`,
then `minkowskiAdd M₁ M₂ ∈ ParityCone (c₁ + c₂)`. -/
theorem ParityCone.minkowskiAdd {c₁ c₂ : ℤ} {M₁ M₂ : Multiset ℤ}
    (h₁ : ParityCone c₁ M₁) (h₂ : ParityCone c₂ M₂) :
    ParityCone (c₁ + c₂) (minkowskiAdd M₁ M₂) := by
  obtain ⟨ms₁, ns₁, hms₁, hns₁, rfl⟩ := mem_parityCone_iff_exists_union.mp h₁
  obtain ⟨ms₂, ns₂, hms₂, hns₂, rfl⟩ := mem_parityCone_iff_exists_union.mp h₂
  rw [minkowskiAdd_add_left, minkowskiAdd_add_right, minkowskiAdd_add_right]
  refine ParityCone.add (ParityCone.add ?_ ?_) (ParityCone.add ?_ ?_)
  · refine ParityCone.of_forall_le fun x hx ↦ ?_
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_minkowskiAdd.mp hx
    exact add_le_add (hms₁ m₁ hm₁) (hms₂ m₂ hm₂)
  · rw [minkowskiAdd_sum_right]
    refine parityCone_sum fun J hJ ↦ ?_
    obtain ⟨I₂, hI₂, rfl⟩ := mem_map.mp hJ
    obtain ⟨n₂, hn₂, rfl⟩ := mem_map.mp hI₂
    rw [← sum_map_singleton ms₁, minkowskiAdd_sum_left]
    refine parityCone_sum fun K hK ↦ ?_
    obtain ⟨S₁, hS₁, rfl⟩ := mem_map.mp hK
    obtain ⟨m₁, hm₁, rfl⟩ := mem_map.mp hS₁
    rw [singleton_minkowskiAdd, map_add_stepTwoInterval]
    exact stepTwoInterval_mem_parityCone_of_two_mul_le (by have := hms₁ m₁ hm₁; omega)
  · rw [minkowskiAdd_sum_left]
    refine parityCone_sum fun J hJ ↦ ?_
    obtain ⟨I₁, hI₁, rfl⟩ := mem_map.mp hJ
    obtain ⟨n₁, hn₁, rfl⟩ := mem_map.mp hI₁
    rw [← sum_map_singleton ms₂, minkowskiAdd_sum_right]
    refine parityCone_sum fun K hK ↦ ?_
    obtain ⟨S₂, hS₂, rfl⟩ := mem_map.mp hK
    obtain ⟨m₂, hm₂, rfl⟩ := mem_map.mp hS₂
    rw [minkowskiAdd_singleton]
    have hmap :
        ((stepTwoInterval (c₁ - n₁) (c₁ + n₁)).map fun a ↦ a + m₂) =
          (stepTwoInterval (c₁ - n₁) (c₁ + n₁)).map fun a ↦ m₂ + a :=
      map_congr rfl fun a _ ↦ add_comm a m₂
    rw [hmap, map_add_stepTwoInterval]
    exact stepTwoInterval_mem_parityCone_of_two_mul_le (by have := hms₂ m₂ hm₂; omega)
  · rw [minkowskiAdd_sum_left]
    refine parityCone_sum fun J hJ ↦ ?_
    obtain ⟨I₁, hI₁, rfl⟩ := mem_map.mp hJ
    obtain ⟨n₁, hn₁, rfl⟩ := mem_map.mp hI₁
    rw [minkowskiAdd_sum_right]
    refine parityCone_sum fun K hK ↦ ?_
    obtain ⟨I₂, hI₂, rfl⟩ := mem_map.mp hK
    obtain ⟨n₂, hn₂, rfl⟩ := mem_map.mp hI₂
    have hn₁' := hns₁ n₁ hn₁
    have hn₂' := hns₂ n₂ hn₂
    rw [stepTwoInterval_minkowskiAdd_stepTwoInterval (by omega) ⟨n₁, by omega⟩
      (by omega) ⟨n₂, by omega⟩]
    refine parityCone_sum fun L hL ↦ ?_
    obtain ⟨j, _, rfl⟩ := mem_map.mp hL
    exact stepTwoInterval_mem_parityCone_of_two_mul_le (by omega)

/-- Shifting by `i` maps `ParityCone c` into `ParityCone (c + i)`. -/
theorem ParityCone.multisetShift {c : ℤ} {M : Multiset ℤ}
    (h : ParityCone c M) (i : ℤ) :
    ParityCone (c + i) (multisetShift i M) := by
  rw [multisetShift_def]
  exact h.minkowskiAdd (singleton_mem_parityCone le_rfl)

end ParityCone

end

end Papers.arxiv_2603_10728
