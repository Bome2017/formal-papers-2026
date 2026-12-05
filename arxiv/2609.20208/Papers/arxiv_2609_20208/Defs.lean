module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "A characterization of
   Sophie Germain primes - II", arXiv:2609.20208, https://arxiv.org/abs/2609.20208. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20208/README.md.
-/

public import PaperLib.NumberTheory.Prime.SophieGermain
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq

/-!
# Definitions and Small Cases for Nice Integers and Sophie Germain Primes

This module defines nice integers (`IsNice`) on top of the canonical Sophie Germain and safe
prime predicates (`Nat.IsSophieGermainPrime`, `Nat.IsSafePrime` from
`PaperLib.NumberTheory.GoldbachTwin.SophieGermain`), establishes basic equivalent formulations
of niceness, and verifies that every integer `n ∈ {2, ..., 7}` is nice.

## Main declarations

* `Papers.arxiv_2609_20208.isSafePrime_iff_odd_isSophieGermainPrime`: equivalence between
  `Nat.IsSafePrime n` and `Odd n ∧ Nat.IsSophieGermainPrime ((n - 1) / 2)`.
* `Papers.arxiv_2609_20208.IsNice`: predicate for `n ≥ 2` admitting a permutation `σ` of
  `{1, ..., n}` such that `{1 ^ σ(1), ..., n ^ σ(n)}` is a complete residue system modulo `n`.
* `Papers.arxiv_2609_20208.isNice_two_to_seven`: every integer `n ∈ {2, ..., 7}` is nice.

## Source correspondence

* Definitions of Sophie Germain prime, safe prime, and nice integer:
  `main.tex` (Section 1, lines 121--124, `arXiv:2609.20208`).
* Small nice integers `n ∈ {2, ..., 7}`: `main.tex`
  (Section 1, line 139, citing Lemma 2.1 of `MR3786640`; Section 2, line 155 for `n = 6`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

open PaperLib

/-- Every safe prime is odd. -/
theorem isSafePrime_odd {q : ℕ} (hq : Nat.IsSafePrime q) : Odd q := by
  rw [Nat.isSafePrime_def] at hq
  rcases hq with ⟨_, p, _, rfl⟩
  exact ⟨p, by omega⟩

/-- An integer `n` is a safe prime if and only if `n` is odd and `(n - 1) / 2` is a Sophie
Germain prime. -/
theorem isSafePrime_iff_odd_isSophieGermainPrime {n : ℕ} :
    Nat.IsSafePrime n ↔ Odd n ∧ Nat.IsSophieGermainPrime ((n - 1) / 2) := by
  rw [Nat.isSafePrime_def]
  constructor
  · rintro ⟨hn, p, hp, rfl⟩
    refine ⟨⟨p, by omega⟩, ?_⟩
    have hdiv : (2 * p + 1 - 1) / 2 = p := by omega
    rw [hdiv, Nat.isSophieGermainPrime_def]
    exact ⟨hp, hn⟩
  · rintro ⟨⟨p, rfl⟩, hsg⟩
    rw [Nat.isSophieGermainPrime_def] at hsg
    have hdiv : (2 * p + 1 - 1) / 2 = p := by omega
    rw [hdiv] at hsg
    exact ⟨hsg.2, p, hsg.1, rfl⟩

/-- An integer `n ≥ 2` is *nice* if there exists a permutation `σ` of `{1, ..., n}` such that
`{1 ^ σ(1), 2 ^ σ(2), ..., n ^ σ(n)}` is a complete residue system modulo `n`. Here `{1, ..., n}`
is indexed via `i : Fin n` as `i.1 + 1`. -/
def IsNice (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ σ : Equiv.Perm (Fin n),
    Function.Bijective (fun i : Fin n ↦ (((i.1 + 1) ^ ((σ i).1 + 1) : ℕ) : ZMod n))

theorem isNice_def (n : ℕ) :
    IsNice n = (2 ≤ n ∧ ∃ σ : Equiv.Perm (Fin n),
      Function.Bijective (fun i : Fin n ↦ (((i.1 + 1) ^ ((σ i).1 + 1) : ℕ) : ZMod n))) := by
  rfl

theorem isNice_iff {n : ℕ} :
    IsNice n ↔ 2 ≤ n ∧ ∃ σ : Equiv.Perm (Fin n),
      Function.Bijective (fun i : Fin n ↦ (((i.1 + 1) ^ ((σ i).1 + 1) : ℕ) : ZMod n)) := by
  rfl

/-- Every nice integer is at least `2`. -/
theorem IsNice.two_le {n : ℕ} (hn : IsNice n) : 2 ≤ n := by
  exact hn.1

private def finToIccEquiv (n : ℕ) : Fin n ≃ {k : ℕ // k ∈ Finset.Icc 1 n} where
  toFun i := ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨k.1 - 1, by
    have hk := Finset.mem_Icc.mp k.2
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv k := Subtype.ext (by
    have hk := Finset.mem_Icc.mp k.2
    simp only [Nat.sub_add_cancel hk.1])

/-- Characterization of `IsNice n` via surjectivity modulo `n`. -/
theorem isNice_iff_surjective {n : ℕ} :
    IsNice n ↔ 2 ≤ n ∧ ∃ σ : Equiv.Perm (Fin n),
      Function.Surjective (fun i : Fin n ↦ (((i.1 + 1) ^ ((σ i).1 + 1) : ℕ) : ZMod n)) := by
  refine and_congr_right fun hn ↦ exists_congr fun σ ↦ ?_
  have : NeZero n := ⟨by omega⟩
  exact (Fintype.bijective_iff_surjective_and_card _).trans
    (and_iff_left (by simp))

/-- Characterization of `IsNice n` via injectivity modulo `n`. -/
theorem isNice_iff_injective {n : ℕ} :
    IsNice n ↔ 2 ≤ n ∧ ∃ σ : Equiv.Perm (Fin n),
      Function.Injective (fun i : Fin n ↦ (((i.1 + 1) ^ ((σ i).1 + 1) : ℕ) : ZMod n)) := by
  refine and_congr_right fun hn ↦ exists_congr fun σ ↦ ?_
  have : NeZero n := ⟨by omega⟩
  exact (Fintype.bijective_iff_injective_and_card _).trans
    (and_iff_left (by simp))

/-- Characterization of `IsNice n` using a permutation of `{1, ..., n}` (`Finset.Icc 1 n`). -/
theorem isNice_iff_Icc_perm {n : ℕ} :
    IsNice n ↔ 2 ≤ n ∧ ∃ σ : Equiv.Perm {k : ℕ // k ∈ Finset.Icc 1 n},
      Function.Bijective (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦
        ((k.1 ^ (σ k).1 : ℕ) : ZMod n)) := by
  refine and_congr_right fun _ ↦ ?_
  let e := finToIccEquiv n
  constructor
  · rintro ⟨σ, hbij⟩
    refine ⟨e.symm.trans (σ.trans e), ?_⟩
    have hfun : (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦
          ((k.1 ^ ((e.symm.trans (σ.trans e)) k).1 : ℕ) : ZMod n)) =
        (fun i : Fin n ↦ (((i.1 + 1) ^ ((σ i).1 + 1) : ℕ) : ZMod n)) ∘ e.symm := by
      ext k
      have hk := (Finset.mem_Icc.mp k.2).1
      simp only [Function.comp_apply, Equiv.trans_apply, e, finToIccEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]
      rw [Nat.sub_add_cancel hk]
    rw [hfun]
    exact hbij.comp e.symm.bijective
  · rintro ⟨τ, hbij⟩
    refine ⟨e.trans (τ.trans e.symm), ?_⟩
    have hfun : (fun i : Fin n ↦ (((i.1 + 1) ^ ((e.trans (τ.trans e.symm) i).1 + 1) : ℕ) :
          ZMod n)) =
        (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦ ((k.1 ^ (τ k).1 : ℕ) : ZMod n)) ∘ e := by
      ext i
      simp only [Function.comp_apply, Equiv.trans_apply, e, finToIccEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]
      have hk := (Finset.mem_Icc.mp (τ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).2).1
      rw [Nat.sub_add_cancel hk]
    rw [hfun]
    exact hbij.comp e.bijective

/-- Characterization of `IsNice n` asserting that the image set `{1 ^ σ(1), ..., n ^ σ(n)}`
equals all of `ZMod n`. -/
theorem isNice_iff_image_eq_univ {n : ℕ} [NeZero n] :
    IsNice n ↔ 2 ≤ n ∧ ∃ σ : Equiv.Perm {k : ℕ // k ∈ Finset.Icc 1 n},
      Finset.univ.image (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦
        ((k.1 ^ (σ k).1 : ℕ) : ZMod n)) = Finset.univ := by
  rw [isNice_iff_Icc_perm]
  refine and_congr_right fun hn ↦ exists_congr fun σ ↦ ?_
  constructor
  · intro hbij
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hbij.surjective y
  · intro himg
    have hsurj : Function.Surjective (fun k : {k : ℕ // k ∈ Finset.Icc 1 n} ↦
        ((k.1 ^ (σ k).1 : ℕ) : ZMod n)) := by
      intro y
      have hy : y ∈ (Finset.univ : Finset (ZMod n)) := Finset.mem_univ y
      rw [← himg] at hy
      rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
    rw [Fintype.card_coe, Nat.card_Icc, ZMod.card]
    omega

private lemma isNice_of_finList (n : ℕ) (hn : 2 ≤ n) (l : List ℕ)
    (hlen : l.length = n)
    (hmem : ∀ x ∈ l, x < n)
    (hnodup : l.Nodup)
    (hres : (List.ofFn fun i : Fin n ↦
      (((((i.1 + 1 : ℕ) : ZMod n)) ^ (l[i.1]'(by omega) + 1)))).Nodup) :
    IsNice n := by
  let f : Fin n → Fin n := fun i ↦ ⟨l[i.1]'(by omega), hmem _ (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hget : l[i.1]'(by omega) = l[j.1]'(by omega) := congrArg Fin.val hij
    have heq := List.nodup_iff_injective_getElem.mp hnodup
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hget
    exact Fin.ext (congrArg (fun x : Fin l.length ↦ x.1) heq)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
  refine (isNice_iff_injective).mpr ⟨hn, σ, fun i j hij ↦ ?_⟩
  have hij' : (((i.1 + 1 : ℕ) : ZMod n) ^ (l[i.1]'(by omega) + 1)) =
      (((j.1 + 1 : ℕ) : ZMod n) ^ (l[j.1]'(by omega) + 1)) := by
    simpa [σ, f, Nat.cast_pow] using hij
  have hinj_res := List.nodup_iff_injective_getElem.mp hres
  have hij_idx := @hinj_res ⟨i.1, by simp⟩ ⟨j.1, by simp⟩ (by
    simp only [List.getElem_ofFn]
    exact hij')
  have hval := congrArg Fin.val hij_idx
  exact Fin.ext hval

/-- `2` is nice. -/
theorem isNice_two : IsNice 2 := by
  refine isNice_of_finList 2 (by decide) [0, 1] rfl ?_ ?_ ?_ <;> decide

/-- `3` is nice. -/
theorem isNice_three : IsNice 3 := by
  refine isNice_of_finList 3 (by decide) [2, 0, 1] rfl ?_ ?_ ?_ <;> decide

/-- `4` is nice. -/
theorem isNice_four : IsNice 4 := by
  refine isNice_of_finList 4 (by decide) [3, 0, 2, 1] rfl ?_ ?_ ?_ <;> decide

/-- `5` is nice. -/
theorem isNice_five : IsNice 5 := by
  refine isNice_of_finList 5 (by decide) [1, 0, 4, 2, 3] rfl ?_ ?_ ?_ <;> decide

/-- `6` is nice. -/
theorem isNice_six : IsNice 6 := by
  refine isNice_of_finList 6 (by decide) [1, 0, 2, 3, 4, 5] rfl ?_ ?_ ?_ <;> decide

/-- `7` is nice. -/
theorem isNice_seven : IsNice 7 := by
  refine isNice_of_finList 7 (by decide) [3, 4, 0, 1, 6, 2, 5] rfl ?_ ?_ ?_ <;> decide

/-- Every integer `n ∈ {2, 3, ..., 7}` is nice (citing Lemma 2.1 of `MR3786640`). -/
theorem isNice_two_to_seven : ∀ n ∈ Finset.Icc 2 7, IsNice n := by
  intro n hn
  have hn' : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
    rw [Finset.mem_Icc] at hn
    omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isNice_two
  · exact isNice_three
  · exact isNice_four
  · exact isNice_five
  · exact isNice_six
  · exact isNice_seven

end Papers.arxiv_2609_20208
