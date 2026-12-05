module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.GroupEnumeration
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Introductory Group Enumeration Bounds and Squarefree Conditions

This module formalizes the introductory observations and examples from Section 1 of
`groups.tex` (`arXiv:2606.25230v1`) concerning the group
enumeration function `Group.numGroups n` (the number of isomorphism classes of groups of order
`n`), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25230.numGroups_two`, `Papers.arxiv_2606_25230.numGroups_three`,
  `Papers.arxiv_2606_25230.numGroups_four`, `Papers.arxiv_2606_25230.one_lt_numGroups_four`:
  uniqueness of groups of orders `2` and `3`, and `f(4) = 2 > 1`.
- `Papers.arxiv_2606_25230.not_nonempty_mulEquiv_zmod_four_prod_two`: non-isomorphism of
  `Multiplicative (ZMod 4)` and `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`.
- `Papers.arxiv_2606_25230.one_lt_numGroups_prime_sq`,
  `Papers.arxiv_2606_25230.one_lt_numGroups_of_prime_sq_dvd`: existence of at least two
  non-isomorphic groups of order `p ^ 2` and, more generally, of any positive order divisible by
  `p ^ 2` for a prime `p`.
- `Papers.arxiv_2606_25230.squarefree_ten`, `Papers.arxiv_2606_25230.not_squarefree_eighteen`,
  `Papers.arxiv_2606_25230.squarefree_of_numGroups_eq_one`: concrete squarefree checks and
  necessity of squarefreeness when `Group.numGroups n = 1`.
- `Papers.arxiv_2606_25230.not_isMulCommutative_dihedralGroup_three`,
  `Papers.arxiv_2606_25230.one_lt_numGroups_six`,
  `Papers.arxiv_2606_25230.not_isMulCommutative_dihedralGroup_iff`,
  `Papers.arxiv_2606_25230.isMulCommutative_dihedralGroup_two`,
  `Papers.arxiv_2606_25230.one_lt_numGroups_two_mul`: non-commutativity of `DihedralGroup n` for
  `n ≥ 3`, commutativity of `DihedralGroup 2`, and `1 < Group.numGroups (2 * n)` for `1 < n`.
- `Papers.arxiv_2606_25230.eq_two_or_squarefree_odd_of_numGroups_eq_one`: necessity that any `n`
  with `Group.numGroups n = 1` equals `2` or is squarefree and odd.

## Source correspondence

- `groups.tex` Section 1 (`\section{Introduction}`, lines 277–320):
  small-prime evaluations `f(2) = f(3) = 1`, cyclic vs. elementary abelian comparison at `p ^ 2`
  and `p ^ 2 * m`, squarefree examples `10` and `18`, necessity of squarefreeness when `f(n) = 1`,
  non-abelianness of `D_3` and `D_n`, `f(2n) > 1` for `n > 1`, and necessity of `n = 2` or
  squarefree odd `n` when `f(n) = 1`.

## Formalization notes

- Section 1 (`groups.tex`, line 314) states that the dihedral group `D_n` is non-abelian for
  every integer `n > 1`. For `n = 2`, `D_2` (isomorphic to the Klein four-group) is abelian
  (`isMulCommutative_dihedralGroup_two`), while `f(4) = 2 > 1` still holds; non-commutativity
  holds if and only if `n ≥ 3` (`not_isMulCommutative_dihedralGroup_iff`).
-/

public section

namespace Papers.arxiv_2606_25230

/-! ### Small Prime Evaluations -/

/-- There is a unique group of order `2` up to isomorphism. -/
theorem numGroups_two : Group.numGroups 2 = 1 :=
  Group.numGroups_prime Nat.prime_two

/-- There is a unique group of order `3` up to isomorphism. -/
theorem numGroups_three : Group.numGroups 3 = 1 :=
  Group.numGroups_prime Nat.prime_three

/-- There are `2` groups of order `4` up to isomorphism. -/
theorem numGroups_four : Group.numGroups 4 = 2 :=
  Group.numGroups_four

/-- For `n = 4`, there is more than one isomorphism class of groups of order `4`
(`groups.tex`, line 289). -/
theorem one_lt_numGroups_four : 1 < Group.numGroups 4 := by
  rw [numGroups_four]
  norm_num

/-! ### Prime-Square and Non-Squarefree Lower Bounds -/

/-- Cardinality of `Multiplicative (ZMod n)`. -/
private lemma natCard_multiplicative_zmod (n : ℕ) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Every element of `Multiplicative (ZMod p)` has `p`-th power equal to `1`. -/
private lemma pow_prime_eq_one_zmod (p : ℕ) (x : Multiplicative (ZMod p)) :
    x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The cyclic group of order `4` is not isomorphic to the direct product of two cyclic groups of
order `2`. -/
theorem not_nonempty_mulEquiv_zmod_four_prod_two :
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  rintro ⟨e⟩
  have hsq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 := by
    rintro ⟨a, b⟩
    ext <;> dsimp
    · exact pow_prime_eq_one_zmod 2 a
    · exact pow_prime_eq_one_zmod 2 b
  have h1 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 :=
    e.injective (by rw [map_pow, e.map_one, hsq])
  have h2 : (2 : ZMod 4) = 0 := by
    have hadd := congrArg Multiplicative.toAdd h1
    simpa [nsmul_eq_mul] using hadd
  revert h2
  decide

/-- For every prime `p`, the direct product `Multiplicative (ZMod p) × Multiplicative (ZMod p)` is
not isomorphic to `Multiplicative (ZMod (p ^ 2))`. -/
private lemma not_nonempty_mulEquiv_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ 2)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rintro ⟨e⟩
  have hcyc : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
    (MulEquiv.isCyclic e).mp inferInstance
  rcases hcyc with ⟨g, hg⟩
  have hpow : ∀ x : Multiplicative (ZMod p) × Multiplicative (ZMod p), x ^ p = 1 := by
    rintro ⟨a, b⟩
    ext <;> dsimp
    · exact pow_prime_eq_one_zmod p a
    · exact pow_prime_eq_one_zmod p b
  have hord : orderOf g ≤ p := orderOf_le_of_pow_eq_one hp.pos (hpow g)
  have hcard : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = orderOf g := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rcases hg x with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    rw [htop, Subgroup.card_top]
  rw [Nat.card_prod, natCard_multiplicative_zmod, ← sq] at hcard
  have hlt : p < p ^ 2 := lt_self_pow₀ hp.one_lt (by norm_num)
  omega

/-- For any prime `p`, there are at least two isomorphism classes of groups of order `p ^ 2`. -/
theorem one_lt_numGroups_prime_sq {p : ℕ} (hp : p.Prime) : 1 < Group.numGroups (p ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hG : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 :=
    natCard_multiplicative_zmod (p ^ 2)
  have hH : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = p ^ 2 := by
    rw [Nat.card_prod, natCard_multiplicative_zmod, sq]
  exact Group.one_lt_numGroups_of_not_mulEquiv hG hH (pow_ne_zero 2 hp.ne_zero)
    (not_nonempty_mulEquiv_zmod_prime_sq hp)

/-- Explicit bijection between `Fin p` and the `p`-torsion elements of
`Multiplicative (ZMod (p ^ 2))` for a prime `p`. -/
private def finEquivPrimeTorsionZModSq {p : ℕ} (hp : p.Prime) :
    Fin p ≃ {a : Multiplicative (ZMod (p ^ 2)) // a ^ p = 1} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine
    { toFun := fun i ↦ ⟨Multiplicative.ofAdd ((i.val * p : ℕ) : ZMod (p ^ 2)), ?_⟩
      invFun := fun a ↦
        ⟨a.1.toAdd.val / p, Nat.div_lt_of_lt_mul (by simpa [sq] using ZMod.val_lt a.1.toAdd)⟩
      left_inv := fun i ↦ ?_
      right_inv := fun a ↦ ?_ }
  · apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨i.val, by ring⟩
  · apply Fin.ext
    have hlt : i.val * p < p ^ 2 := by
      simpa [sq] using Nat.mul_lt_mul_of_pos_right i.isLt hp.pos
    dsimp
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hp.pos]
  · apply Subtype.ext
    apply Multiplicative.toAdd.injective
    have ha : ((p * a.1.toAdd.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      have h := congrArg Multiplicative.toAdd a.2
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h
    have hdvd : p ∣ a.1.toAdd.val := by
      have hdvd2 : p * p ∣ p * a.1.toAdd.val := by
        simpa [sq] using (ZMod.natCast_eq_zero_iff _ _).mp ha
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd2
    dsimp
    rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]

/-- Number of solutions to `a ^ p = 1` in `Multiplicative (ZMod (p ^ 2))`. -/
private lemma card_prime_torsion_zmod_sq {p : ℕ} (hp : p.Prime) :
    Nat.card {a : Multiplicative (ZMod (p ^ 2)) // a ^ p = 1} = p := by
  rw [← Nat.card_congr (finEquivPrimeTorsionZModSq hp), Nat.card_fin]

/-- Number of solutions to `a ^ p = 1` in `Multiplicative (ZMod p)`. -/
private lemma card_prime_torsion_zmod {p : ℕ} (hp : p.Prime) :
    Nat.card {a : Multiplicative (ZMod p) // a ^ p = 1} = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have e : {a : Multiplicative (ZMod p) // a ^ p = 1} ≃ Multiplicative (ZMod p) :=
    Equiv.subtypeUnivEquiv (pow_prime_eq_one_zmod p)
  rw [Nat.card_congr e, natCard_multiplicative_zmod]

/-- Equivalence between `p`-torsion elements of a product group and the product of the
`p`-torsion subtypes. -/
private def prodTorsionEquiv (G H : Type*) [Monoid G] [Monoid H] (p : ℕ) :
    {z : G × H // z ^ p = 1} ≃ {a : G // a ^ p = 1} × {b : H // b ^ p = 1} where
  toFun z := ⟨⟨z.1.1, (Prod.ext_iff.mp z.2).1⟩, ⟨z.1.2, (Prod.ext_iff.mp z.2).2⟩⟩
  invFun ab := ⟨(ab.1.1, ab.2.1), Prod.ext ab.1.2 ab.2.2⟩
  left_inv z := by ext <;> rfl
  right_inv ab := by ext <;> rfl

/-- If `n ≠ 0` is divisible by `p ^ 2` for a prime `p`, then there are at least two isomorphism
classes of groups of order `n`. -/
theorem one_lt_numGroups_of_prime_sq_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hdvd : p ^ 2 ∣ n) : 1 < Group.numGroups n := by
  set m : ℕ := n / p ^ 2
  have hmul : p ^ 2 * m = n := Nat.mul_div_cancel' hdvd
  have hm : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hmul
    exact hn hmul.symm
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero m := ⟨hm⟩
  let G := Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod m)
  let H := Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod m)
  have hcardG : Nat.card G = n := by
    dsimp [G]
    rw [Nat.card_prod, natCard_multiplicative_zmod, natCard_multiplicative_zmod, hmul]
  have hcardH : Nat.card H = n := by
    dsimp [H]
    rw [Nat.card_prod, Nat.card_prod, natCard_multiplicative_zmod, natCard_multiplicative_zmod,
      ← mul_assoc, ← sq, hmul]
  refine Group.one_lt_numGroups_of_not_mulEquiv hcardG hcardH hn ?_
  rintro ⟨e⟩
  have etor : {x : G // x ^ p = 1} ≃ {y : H // y ^ p = 1} :=
    { toFun := fun x ↦ ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have htor_eq : Nat.card {x : G // x ^ p = 1} = Nat.card {y : H // y ^ p = 1} :=
    Nat.card_congr etor
  rw [Nat.card_congr (prodTorsionEquiv _ _ p), Nat.card_prod, card_prime_torsion_zmod_sq hp]
    at htor_eq
  rw [Nat.card_congr (prodTorsionEquiv _ _ p), Nat.card_prod, card_prime_torsion_zmod hp,
    Nat.card_congr (prodTorsionEquiv _ _ p), Nat.card_prod, card_prime_torsion_zmod hp]
    at htor_eq
  have : Finite (Multiplicative (ZMod m)) := Finite.of_equiv (ZMod m) Multiplicative.toAdd.symm
  have hpos : 0 < Nat.card {c : Multiplicative (ZMod m) // c ^ p = 1} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, one_pow p⟩⟩, inferInstance⟩
  have hp_eq : p = p * p := Nat.eq_of_mul_eq_mul_right hpos (by simpa [mul_assoc] using htor_eq)
  have hlt : p < p * p := by nlinarith [hp.one_lt]
  omega

/-! ### Squarefree Numbers and Necessity of Squarefreeness -/

/-- `10` is squarefree. -/
theorem squarefree_ten : Squarefree 10 := by
  intro x hx
  have hle : x * x ≤ 10 := Nat.le_of_dvd (by norm_num) hx
  have hx_le : x ≤ 3 := by nlinarith
  interval_cases x <;> simp_all

/-- `18` is not squarefree, as `3 * 3` divides `18`. -/
theorem not_squarefree_eighteen : ¬ Squarefree 18 := by
  rw [Squarefree]
  push Not
  exact ⟨3, ⟨2, by norm_num⟩, by norm_num⟩

/-- If there is a unique group of order `n` up to isomorphism, then `n` is squarefree. -/
theorem squarefree_of_numGroups_eq_one {n : ℕ} (h : Group.numGroups n = 1) : Squarefree n := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [Group.numGroups_zero] at h
    norm_num at h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  rw [← sq] at hdvd
  have hgt := one_lt_numGroups_of_prime_sq_dvd hn hp hdvd
  omega

/-! ### Dihedral Groups, Even Orders, and Odd Squarefree Necessity -/

/-- The dihedral group of order `6` is not commutative. -/
theorem not_isMulCommutative_dihedralGroup_three : ¬ IsMulCommutative (DihedralGroup 3) := by
  intro hcomm
  have h := hcomm.is_comm.comm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr (0 : ZMod 3))
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
  have hinj : (0 - 1 : ZMod 3) = 0 + 1 := DihedralGroup.sr.inj h
  revert hinj
  decide

/-- There are at least two isomorphism classes of groups of order `6`. -/
theorem one_lt_numGroups_six : 1 < Group.numGroups 6 := by
  have hG : Nat.card (DihedralGroup 3) = 6 := DihedralGroup.nat_card
  have hH : Nat.card (Multiplicative (ZMod 6)) = 6 := natCard_multiplicative_zmod 6
  refine Group.one_lt_numGroups_of_not_mulEquiv hG hH (by norm_num) ?_
  rintro ⟨e⟩
  apply not_isMulCommutative_dihedralGroup_three
  refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
  rw [map_mul, map_mul]
  exact mul_comm (e a) (e b)

/-- The dihedral group of order `4` (`n = 2`) is commutative. -/
theorem isMulCommutative_dihedralGroup_two : IsMulCommutative (DihedralGroup 2) :=
  ⟨⟨fun a b ↦ by revert a b; decide⟩⟩

/-- For any positive integer `n ≥ 1`, the dihedral group `DihedralGroup n` of order `2 * n` is
non-commutative if and only if `3 ≤ n`. -/
theorem not_isMulCommutative_dihedralGroup_iff {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMulCommutative (DihedralGroup n) ↔ 3 ≤ n := by
  constructor
  · intro hnc
    by_contra hlt
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · exact hnc ⟨⟨fun a b ↦ by revert a b; decide⟩⟩
    · exact hnc isMulCommutative_dihedralGroup_two
  · intro hn3 hcomm
    have : NeZero n := ⟨by omega⟩
    have h := hcomm.is_comm.comm (DihedralGroup.r (1 : ZMod n)) (DihedralGroup.sr (0 : ZMod n))
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
    have hinj : (0 - 1 : ZMod n) = 0 + 1 := DihedralGroup.sr.inj h
    have htwo : (2 : ZMod n) = 0 := by
      have hsub : (0 + 1 : ZMod n) - (0 - 1 : ZMod n) = 0 := sub_eq_zero.mpr hinj.symm
      ring_nf at hsub
      exact hsub
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp htwo
    have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

/-- For every integer `n > 1`, there are at least two isomorphism classes of groups of order
`2 * n`. -/
theorem one_lt_numGroups_two_mul {n : ℕ} (hn : 1 < n) : 1 < Group.numGroups (2 * n) := by
  by_cases hn2 : n = 2
  · subst hn2
    simpa using (by rw [Group.numGroups_four]; norm_num : 1 < Group.numGroups 4)
  · have hn3 : 3 ≤ n := by omega
    have : NeZero (2 * n) := ⟨by omega⟩
    have hG : Nat.card (DihedralGroup n) = 2 * n := DihedralGroup.nat_card
    have hH : Nat.card (Multiplicative (ZMod (2 * n))) = 2 * n :=
      natCard_multiplicative_zmod (2 * n)
    refine Group.one_lt_numGroups_of_not_mulEquiv hG hH (by omega) ?_
    rintro ⟨e⟩
    apply (not_isMulCommutative_dihedralGroup_iff (by omega)).mpr hn3
    refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
    rw [map_mul, map_mul]
    exact mul_comm (e a) (e b)

/-- If there is a unique group of order `n` up to isomorphism, then either `n = 2` or `n` is an
odd squarefree natural number. -/
theorem eq_two_or_squarefree_odd_of_numGroups_eq_one {n : ℕ} (h : Group.numGroups n = 1) :
    n = 2 ∨ (Squarefree n ∧ Odd n) := by
  have hsq : Squarefree n := squarefree_of_numGroups_eq_one h
  rcases Nat.even_or_odd n with heven | hodd
  · rcases heven with ⟨k, rfl⟩
    have hk2 : 2 * k = k + k := two_mul k
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [add_zero, Group.numGroups_zero] at h
      norm_num at h
    have hkle : k ≤ 1 := by
      by_contra hgt
      have hnum : 1 < Group.numGroups (k + k) := by
        rw [← two_mul]
        exact one_lt_numGroups_two_mul (by omega)
      omega
    have hk1 : k = 1 := by omega
    exact Or.inl (by omega)
  · exact Or.inr ⟨hsq, hodd⟩

end Papers.arxiv_2606_25230

end
