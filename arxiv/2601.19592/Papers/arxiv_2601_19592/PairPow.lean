module

/- Source paper attribution (adapted work):
   Adapted from: Salvatore Tringali and Weihao Yan, "Torsion groups and the
   Bienvenu--Geroldinger conjecture", arXiv:2601.19592,
   https://arxiv.org/abs/2601.19592 (published in Bull. Lond. Math. Soc. 58 (2026),
   No. 7, e70439, DOI: 10.1112/blms.70439). Copyright (c) 2026 Salvatore Tringali
   and Weihao Yan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_19592.Order
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import PaperLib.GroupTheory.Semigroup.Monogenic

import Mathlib.Algebra.Group.WithOne.Basic

/-!
# Stabilization of Pair Powers and Minimal Power Relations

This module formalizes Section 2 (`02_order.tex`) of Salvatore Tringali and Weihao Yan,
"Torsion groups and the Bienvenu--Geroldinger conjecture" (`arXiv:2601.19592`), relating element
orders in a monoid $M$ to powers of elementary pairs $\{1_M, z\}$ in the reduced finitary power
monoid $\mathcal{P}_{\mathrm{fin}, 1}(M)$ (`ReducedFinPowerMonoid M`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19592.mem_pair_pow_iff`,
  `Papers.arxiv_2601_19592.pair_pow_le_pair_pow_of_le`,
  `Papers.arxiv_2601_19592.pair_pow_eq_pow_of_elemOrder_eq_coe`:
  membership, monotonicity, and stabilization of $\{1_M, z\}^k$ above $\mathrm{ord}_M(z) - 1$.
- `Papers.arxiv_2601_19592.elemOrder_eq_coe_iff_isLeast_pair_pow_eq`,
  `Papers.arxiv_2601_19592.isTorsionElem_iff_exists_pair_pow_eq`:
  characterization of $\mathrm{ord}_M(z)$ as the least $k \ge 1$ with
  $\{1_M, z\}^k = \{1_M, z\}^{k - 1}$.
- `Papers.arxiv_2601_19592.pair_pow_mul_pair_pow_eq`,
  `Papers.arxiv_2601_19592.pair_pow_mul_pair_pow_ne`,
  `Papers.arxiv_2601_19592.exists_noncancellative_pair_pow_mul_pair_pow_eq`:
  pair-power factorization and non-equality for $\{1_M, z^\ell\} \{1_M, z\}^r$
  ( and Example 2.3).
- `Papers.arxiv_2601_19592.pair_pow_mul_pair_mul_pair_pow_eq_left`,
  `Papers.arxiv_2601_19592.pair_pow_mul_pair_mul_pair_pow_eq_right`,
  `Papers.arxiv_2601_19592.pair_pow_mul_pair_mul_pair_pow_eq`:
  pair-power identities induced by a relation $x^r = y^s$.
- `Papers.arxiv_2601_19592.exists_minimal_pow_eq_of_isRegular_isTorsionElem`:
  minimal positive power relations $x^r = y^s$ and $x^u = y^v$ for cancellative torsion elements.

## Source correspondence

- `02_order.tex` (`arXiv:2601.19592`, Section 2):
  Lemma 2.1, Lemma 2.2, Example 2.3,
  Lemma 2.4,
  and Proposition 2.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19592

open ReducedFinPowerMonoid

section PairPow

/-- An element $x \in M$ lies in $\{1_M, z\}^k \in \mathcal{P}_{\mathrm{fin}, 1}(M)$ if and only if
$x = z^i$ for some $i \le k$. -/
theorem mem_pair_pow_iff {M : Type*} [Monoid M] {z x : M} {k : ℕ} :
    x ∈ (pair z) ^ k ↔ ∃ i ≤ k, z ^ i = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, mem_one_iff, Nat.le_zero, exists_eq_left, eq_comm]
  | succ k ih =>
    rw [pow_succ, mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := ih.mp hu
      rcases mem_pair_iff.mp hv with rfl | rfl
      · exact ⟨i, Nat.le_succ_of_le hi, (mul_one _).symm⟩
      · exact ⟨i + 1, Nat.succ_le_succ hi, pow_succ _ i⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact ⟨z ^ i, ih.mpr ⟨i, Nat.le_of_lt_succ hlt, rfl⟩,
          1, mem_pair_iff.mpr (Or.inl rfl), mul_one _⟩
      · exact ⟨z ^ k, ih.mpr ⟨k, le_rfl, rfl⟩,
          z, mem_pair_iff.mpr (Or.inr rfl), (pow_succ z k).symm⟩

/-- Powers of an elementary pair $\{1_M, z\}$ are monotone in the exponent. -/
theorem pair_pow_le_pair_pow_of_le {M : Type*} [Monoid M] (z : M) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (pair z) ^ k₁ ≤ (pair z) ^ k₂ := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_pair_pow_iff.mp hx
  exact mem_pair_pow_iff.mpr ⟨i, hi.trans h, rfl⟩

/-- If $\mathrm{ord}_M(z) = n \in \mathbb{N}$, then $\{1_M, z\}^k = \{1_M, z\}^{n - 1}$ for every
$k \ge n - 1$. -/
theorem pair_pow_eq_pow_of_elemOrder_eq_coe {M : Type*} [Monoid M] {z : M} {n k : ℕ}
    (hord : elemOrder z = (n : ℕ∞)) (hk : n - 1 ≤ k) :
    (pair z) ^ k = (pair z) ^ (n - 1) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_pair_pow_iff.mp hx
    obtain ⟨j, hj, hij⟩ := exists_lt_pow_eq_of_elemOrder_eq_coe hord i
    exact mem_pair_pow_iff.mpr ⟨j, Nat.le_sub_one_of_lt hj, hij.symm⟩
  · exact pair_pow_le_pair_pow_of_le z hk

/-- An element $z$ of a monoid $M$ has finite order $n \in \mathbb{N}$ if and only if $n$ is the
smallest integer $k \ge 1$ such that $\{1_M, z\}^k = \{1_M, z\}^{k - 1}$ in
$\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem elemOrder_eq_coe_iff_isLeast_pair_pow_eq {M : Type*} [Monoid M] {z : M} {n : ℕ} :
    elemOrder z = (n : ℕ∞) ↔
      IsLeast {k : ℕ | 1 ≤ k ∧ pair z ^ k = pair z ^ (k - 1)} n := by
  rw [elemOrder_eq_coe_iff_distinct_and_exists_eq]
  constructor
  · rintro ⟨hn, hinj, m, hm, hzm⟩
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · apply le_antisymm
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_pair_pow_iff.mp hx
        rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact mem_pair_pow_iff.mpr ⟨i, Nat.le_sub_one_of_lt hlt, rfl⟩
        · exact mem_pair_pow_iff.mpr ⟨m, Nat.le_sub_one_of_lt hm, hzm.symm⟩
      · exact pair_pow_le_pair_pow_of_le z (Nat.sub_le n 1)
    · rintro k ⟨hk, hkeq⟩
      by_contra hlt
      push Not at hlt
      have hmem : z ^ k ∈ pair z ^ (k - 1) := by
        rw [← hkeq]
        exact mem_pair_pow_iff.mpr ⟨k, le_rfl, rfl⟩
      obtain ⟨i, hi, hik⟩ := mem_pair_pow_iff.mp hmem
      have hi_lt_k : i < k := by omega
      have hi_eq_k : i = k := hinj (hi_lt_k.trans hlt) hlt hik
      omega
  · rintro ⟨⟨hn, hneq⟩, hmin⟩
    have hmem : z ^ n ∈ pair z ^ (n - 1) := by
      rw [← hneq]
      exact mem_pair_pow_iff.mpr ⟨n, le_rfl, rfl⟩
    obtain ⟨m, hm_le, hzm⟩ := mem_pair_pow_iff.mp hmem
    refine ⟨hn, ?_, ⟨m, by omega, hzm.symm⟩⟩
    intro i hi j hj hij
    by_contra hne
    have haux : ∀ {u v : ℕ}, u < v → v < n → z ^ u = z ^ v → False := by
      intro u v huv hvn huv_eq
      have hv_mem : 1 ≤ v ∧ pair z ^ v = pair z ^ (v - 1) := by
        refine ⟨by omega, le_antisymm ?_ (pair_pow_le_pair_pow_of_le z (Nat.sub_le v 1))⟩
        intro x hx
        obtain ⟨t, ht, rfl⟩ := mem_pair_pow_iff.mp hx
        rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact mem_pair_pow_iff.mpr ⟨t, Nat.le_sub_one_of_lt hlt, rfl⟩
        · exact mem_pair_pow_iff.mpr ⟨u, Nat.le_sub_one_of_lt huv, huv_eq⟩
      have hnv : n ≤ v := hmin hv_mem
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux hlt hj hij
    · exact haux hgt hi hij.symm

/-- An element $z$ of a monoid $M$ is torsion if and only if there exists $k \ge 1$ such that
$\{1_M, z\}^k = \{1_M, z\}^{k - 1}$ in $\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem isTorsionElem_iff_exists_pair_pow_eq {M : Type*} [Monoid M] {z : M} :
    IsTorsionElem z ↔ ∃ k : ℕ, 1 ≤ k ∧ pair z ^ k = pair z ^ (k - 1) := by
  constructor
  · intro hz
    cases h : elemOrder z with
    | top => exact False.elim (elemOrder_ne_top_iff.mpr hz h)
    | coe n =>
      exact ⟨n, (elemOrder_eq_coe_iff_isLeast_pair_pow_eq.mp h).1⟩
  · intro hex
    classical
    let n : ℕ := Nat.find hex
    have hleast : IsLeast {k : ℕ | 1 ≤ k ∧ pair z ^ k = pair z ^ (k - 1)} n :=
      ⟨Nat.find_spec hex, fun _ hk ↦ Nat.find_min' hex hk⟩
    have hord : elemOrder z = (n : ℕ∞) :=
      elemOrder_eq_coe_iff_isLeast_pair_pow_eq.mpr hleast
    exact elemOrder_ne_top_iff.mp (hord ▸ ENat.natCast_ne_top n)

end PairPow

section PairPowFactorization

/-- For any monoid $M$, $z \in M$, and integers $\ell \ge 1$ and $r \ge \ell - 1$,
$\{1_M, z^\ell\} \{1_M, z\}^r = \{1_M, z\}^{\ell + r}$ in $\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem pair_pow_mul_pair_pow_eq {M : Type*} [Monoid M] (z : M) {ℓ r : ℕ}
    (hℓ : 1 ≤ ℓ) (hr : ℓ - 1 ≤ r) :
    pair (z ^ ℓ) * (pair z) ^ r = (pair z) ^ (ℓ + r) := by
  ext x
  simp only [mem_mul, mem_pair_iff, mem_pair_pow_iff]
  constructor
  · rintro ⟨u, rfl | rfl, v, ⟨i, hi, rfl⟩, rfl⟩
    · exact ⟨i, hi.trans (Nat.le_add_left r ℓ), (one_mul _).symm⟩
    · exact ⟨ℓ + i, Nat.add_le_add_left hi ℓ, pow_add z ℓ i⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases hir : i ≤ r
    · exact ⟨1, Or.inl rfl, z ^ i, ⟨i, hir, rfl⟩, one_mul _⟩
    · have hℓi : ℓ ≤ i := by omega
      exact ⟨z ^ ℓ, Or.inr rfl, z ^ (i - ℓ), ⟨i - ℓ, by omega, rfl⟩, by
        rw [← pow_add, Nat.add_sub_of_le hℓi]⟩

/-- If $z$ is a cancellative element of a monoid $M$ and $1 \le \ell \le \mathrm{ord}_M(z)$, then
$\{1_M, z^\ell\} \{1_M, z\}^r \ne \{1_M, z\}^s$ in $\mathcal{P}_{\mathrm{fin}, 1}(M)$ for all
$r, s \in \mathbb{N}$ with $r < \ell - 1 \le s$. -/
theorem pair_pow_mul_pair_pow_ne {M : Type*} [Monoid M] {z : M} {ℓ r s : ℕ}
    (hℓ : 1 ≤ ℓ) (hz : IsRegular z) (hord : (ℓ : ℕ∞) ≤ elemOrder z)
    (hr : r < ℓ - 1) (hs : ℓ - 1 ≤ s) :
    pair (z ^ ℓ) * (pair z) ^ r ≠ (pair z) ^ s := by
  intro heq
  have hmem : z ^ (ℓ - 1) ∈ pair (z ^ ℓ) * (pair z) ^ r := by
    rw [heq]
    exact mem_pair_pow_iff.mpr ⟨ℓ - 1, hs, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := mem_mul.mp hmem
  obtain ⟨i, hi, rfl⟩ := mem_pair_pow_iff.mp hv
  rcases mem_pair_iff.mp hu with rfl | rfl
  · rw [one_mul] at huv
    have hlt : i < ℓ - 1 := Nat.lt_of_le_of_lt hi hr
    have hbound : ((ℓ - 1 : ℕ) : ℕ∞) < elemOrder z :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord
    exact pow_injective_on_Iio_elemOrder hlt hbound huv
  · rw [← pow_add] at huv
    have hsplit : ℓ + i = (ℓ - 1) + (i + 1) := by omega
    have hmul : z ^ (ℓ - 1) * z ^ (i + 1) = z ^ (ℓ - 1) * 1 := by
      rw [← pow_add, ← hsplit, mul_one, huv]
    have hone : z ^ (i + 1) = 1 := (hz.left.pow (ℓ - 1)) hmul
    have hbound : ((i + 1 : ℕ) : ℕ∞) < elemOrder z :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord
    exact pow_injective_on_Iio_elemOrder (Nat.succ_pos i) hbound (by rw [pow_zero, hone])

private lemma withOne_finMonogenic_pow_eq (k : ℕ) :
    ((Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) :
        WithOne (Semigroup.FinMonogenic 2 2)) ^ (k + 1) =
      WithOne.coe (Semigroup.ppow (Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2)
        (⟨k + 1, Nat.succ_pos k⟩ : ℕ+)) := by
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  change WithOne.coeMulHom (Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) ^ (n : ℕ) =
    WithOne.coeMulHom (Semigroup.ppow (Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) n)
  rw [← Semigroup.ppow_eq_pow]
  exact (Semigroup.map_ppow (WithOne.coeMulHom (α := Semigroup.FinMonogenic 2 2))
    Semigroup.FinMonogenic.gen n).symm

/-- Without cancellativity, the non-factorization inequality in
`Papers.arxiv_2601_19592.pair_pow_mul_pair_pow_ne` can fail: in the cyclic monoid
`WithOne (Semigroup.FinMonogenic 2 2)` of order $4$ and index $2$, the generator $z$ has
$\mathrm{ord}(z) = 4$, satisfies $z^2 = z^4$, is not cancellative, and satisfies
$\{1, z^3\} \{1, z\} = \{1, z\}^{3 + 1}$. -/
theorem exists_noncancellative_pair_pow_mul_pair_pow_eq :
    ∃ z : WithOne (Semigroup.FinMonogenic 2 2),
      elemOrder z = 4 ∧ z ^ 2 = z ^ 4 ∧ ¬ IsRegular z ∧
        pair (z ^ 3) * (pair z) ^ 1 = (pair z) ^ (3 + 1) := by
  let g : Semigroup.FinMonogenic 2 2 := Semigroup.FinMonogenic.gen
  let z : WithOne (Semigroup.FinMonogenic 2 2) := WithOne.coe g
  have hz24 : z ^ 2 = z ^ 4 := by
    have hidx := (Semigroup.hasIndexPeriod_gen 2 2).1
    have h2 : z ^ 2 = WithOne.coe (Semigroup.ppow g 2) := withOne_finMonogenic_pow_eq 1
    have h4 : z ^ 4 = WithOne.coe (Semigroup.ppow g (2 + 2)) := withOne_finMonogenic_pow_eq 3
    rw [h2, h4, hidx]
  have hval : ∀ k : ℕ, k < 3 →
      (Semigroup.ppow (Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2)
        ⟨k + 1, Nat.succ_pos k⟩).val.1 = k := by
    intro k hk
    interval_cases k <;> decide
  have hinj : Set.InjOn (z ^ ·) (Set.Iio 4) := by
    intro i hi j hj hij
    rw [Set.mem_Iio] at hi hj
    dsimp only at hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        rw [pow_zero] at hij
        change (1 : WithOne (Semigroup.FinMonogenic 2 2)) =
          ((Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) :
            WithOne (Semigroup.FinMonogenic 2 2)) ^ (j' + 1) at hij
        rw [withOne_finMonogenic_pow_eq] at hij
        exact False.elim (WithOne.one_ne_coe hij)
    | succ i' =>
      cases j with
      | zero =>
        rw [pow_zero] at hij
        change ((Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) :
            WithOne (Semigroup.FinMonogenic 2 2)) ^ (i' + 1) =
          (1 : WithOne (Semigroup.FinMonogenic 2 2)) at hij
        rw [withOne_finMonogenic_pow_eq] at hij
        exact False.elim (WithOne.coe_ne_one hij)
      | succ j' =>
        change ((Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) :
            WithOne (Semigroup.FinMonogenic 2 2)) ^ (i' + 1) =
          ((Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 2) :
            WithOne (Semigroup.FinMonogenic 2 2)) ^ (j' + 1) at hij
        rw [withOne_finMonogenic_pow_eq, withOne_finMonogenic_pow_eq] at hij
        have heq := WithOne.coe_injective hij
        have hvi := hval i' (by omega)
        have hvj := hval j' (by omega)
        have hval_eq := congrArg (fun a : Semigroup.FinMonogenic 2 2 ↦ a.val.1) heq
        omega
  have hord : elemOrder z = 4 :=
    (elemOrder_eq_coe_iff_distinct_and_exists_eq (n := 4)).mpr
      ⟨by omega, hinj, ⟨2, by omega, hz24.symm⟩⟩
  have hnot_reg : ¬ IsRegular z := by
    intro hreg
    have hmul : z * z ^ 1 = z * z ^ 3 := by
      rw [← pow_succ', ← pow_succ', hz24]
    have h13 : z ^ 1 = z ^ 3 := hreg.left hmul
    have hlt34 : ((3 : ℕ) : ℕ∞) < elemOrder z := by
      rw [hord]
      exact Nat.cast_lt.mpr (show (3 : ℕ) < 4 by omega)
    have hne : z ^ 1 ≠ z ^ 3 := pow_injective_on_Iio_elemOrder (by omega) hlt34
    exact hne h13
  have hpair : pair (z ^ 3) * (pair z) ^ 1 = (pair z) ^ (3 + 1) := by
    ext x
    simp only [mem_mul, mem_pair_iff, mem_pair_pow_iff]
    constructor
    · rintro ⟨u, rfl | rfl, v, ⟨i, hi, rfl⟩, rfl⟩
      · exact ⟨i, by omega, (one_mul _).symm⟩
      · exact ⟨3 + i, by omega, pow_add z 3 i⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact ⟨1, Or.inl rfl, z ^ 0, ⟨0, by omega, rfl⟩, one_mul _⟩
      · exact ⟨1, Or.inl rfl, z ^ 1, ⟨1, by omega, rfl⟩, one_mul _⟩
      · exact ⟨z ^ 3, Or.inr rfl, z ^ 1, ⟨1, by omega, rfl⟩, by rw [← pow_add, hz24]⟩
      · exact ⟨z ^ 3, Or.inr rfl, z ^ 0, ⟨0, by omega, rfl⟩, by rw [pow_zero, mul_one]⟩
      · exact ⟨z ^ 3, Or.inr rfl, z ^ 1, ⟨1, by omega, rfl⟩, (pow_add z 3 1).symm⟩
  exact ⟨z, hord, hz24, hnot_reg, hpair⟩

/-- First pair-power identity from a power relation $x^r = y^s$ ($r \ge 1$):
$\{1_M, x\}^{r - 1} \{1_M, xy\} \{1_M, y\}^s = \{1_M, x\}^r \{1_M, y\}^{s + 1}$ in
$\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem pair_pow_mul_pair_mul_pair_pow_eq_left {M : Type*} [Monoid M] {x y : M} {r s : ℕ}
    (hr : 1 ≤ r) (hxy : x ^ r = y ^ s) :
    (pair x) ^ (r - 1) * pair (x * y) * (pair y) ^ s = (pair x) ^ r * (pair y) ^ (s + 1) := by
  ext z
  simp only [mem_mul, mem_pair_iff, mem_pair_pow_iff]
  constructor
  · rintro ⟨w, ⟨a, ⟨i, hi, rfl⟩, b, rfl | rfl, rfl⟩, c, ⟨j, hj, rfl⟩, rfl⟩
    · refine ⟨x ^ i, ⟨i, by omega, rfl⟩, y ^ j, ⟨j, by omega, rfl⟩, by rw [mul_one]⟩
    · refine ⟨x ^ (i + 1), ⟨i + 1, by omega, rfl⟩, y ^ (j + 1), ⟨j + 1, by omega, rfl⟩, ?_⟩
      rw [pow_succ, pow_succ', mul_assoc, mul_assoc, mul_assoc]
  · rintro ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩
    by_cases h1 : i ≤ r - 1 ∧ j ≤ s
    · exact ⟨x ^ i * 1, ⟨x ^ i, ⟨i, h1.1, rfl⟩, 1, Or.inl rfl, rfl⟩,
        y ^ j, ⟨j, h1.2, rfl⟩, by rw [mul_one]⟩
    · by_cases h2 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨x ^ (i - 1) * (x * y), ⟨x ^ (i - 1), ⟨i - 1, by omega, rfl⟩, x * y, Or.inr rfl,
          rfl⟩, y ^ (j - 1), ⟨j - 1, by omega, rfl⟩, ?_⟩
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel h2.1, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel h2.2]
      · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · have hj_eq : j = s + 1 := by omega
          subst hj_eq
          refine ⟨x ^ (r - 1) * (x * y), ⟨x ^ (r - 1), ⟨r - 1, le_rfl, rfl⟩, x * y, Or.inr rfl,
            rfl⟩, y ^ 0, ⟨0, Nat.zero_le s, rfl⟩, ?_⟩
          rw [pow_zero, mul_one, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr, hxy, pow_zero,
            one_mul, ← pow_succ]
        · have hj0 : j = 0 := by omega
          have hi_eq : i = r := by omega
          subst hj0; subst hi_eq
          refine ⟨x ^ 0 * 1, ⟨x ^ 0, ⟨0, Nat.zero_le _, rfl⟩, 1, Or.inl rfl, rfl⟩,
            y ^ s, ⟨s, le_rfl, rfl⟩, ?_⟩
          rw [pow_zero, mul_one, one_mul, pow_zero, mul_one, hxy]

/-- Second pair-power identity from a power relation $x^r = y^s$ ($s \ge 1$):
$\{1_M, x\}^r \{1_M, xy\} \{1_M, y\}^{s - 1} = \{1_M, x\}^{r + 1} \{1_M, y\}^s$ in
$\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem pair_pow_mul_pair_mul_pair_pow_eq_right {M : Type*} [Monoid M] {x y : M} {r s : ℕ}
    (hs : 1 ≤ s) (hxy : x ^ r = y ^ s) :
    (pair x) ^ r * pair (x * y) * (pair y) ^ (s - 1) = (pair x) ^ (r + 1) * (pair y) ^ s := by
  ext z
  simp only [mem_mul, mem_pair_iff, mem_pair_pow_iff]
  constructor
  · rintro ⟨w, ⟨a, ⟨i, hi, rfl⟩, b, rfl | rfl, rfl⟩, c, ⟨j, hj, rfl⟩, rfl⟩
    · refine ⟨x ^ i, ⟨i, by omega, rfl⟩, y ^ j, ⟨j, by omega, rfl⟩, by rw [mul_one]⟩
    · refine ⟨x ^ (i + 1), ⟨i + 1, by omega, rfl⟩, y ^ (j + 1), ⟨j + 1, by omega, rfl⟩, ?_⟩
      rw [pow_succ, pow_succ', mul_assoc, mul_assoc, mul_assoc]
  · rintro ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩
    by_cases h1 : i ≤ r ∧ j ≤ s - 1
    · exact ⟨x ^ i * 1, ⟨x ^ i, ⟨i, h1.1, rfl⟩, 1, Or.inl rfl, rfl⟩,
        y ^ j, ⟨j, h1.2, rfl⟩, by rw [mul_one]⟩
    · by_cases h2 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨x ^ (i - 1) * (x * y), ⟨x ^ (i - 1), ⟨i - 1, by omega, rfl⟩, x * y, Or.inr rfl,
          rfl⟩, y ^ (j - 1), ⟨j - 1, by omega, rfl⟩, ?_⟩
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel h2.1, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel h2.2]
      · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · have hi_eq : i = r + 1 := by omega
          subst hi_eq
          refine ⟨x ^ 0 * (x * y), ⟨x ^ 0, ⟨0, Nat.zero_le r, rfl⟩, x * y, Or.inr rfl, rfl⟩,
            y ^ (s - 1), ⟨s - 1, le_rfl, rfl⟩, ?_⟩
          rw [pow_zero, one_mul, mul_assoc, ← pow_succ', Nat.sub_add_cancel hs, ← hxy, pow_zero,
            mul_one, ← pow_succ']
        · have hi0 : i = 0 := by omega
          have hj_eq : j = s := by omega
          subst hi0; subst hj_eq
          refine ⟨x ^ r * 1, ⟨x ^ r, ⟨r, le_rfl, rfl⟩, 1, Or.inl rfl, rfl⟩,
            y ^ 0, ⟨0, Nat.zero_le _, rfl⟩, ?_⟩
          rw [pow_zero, mul_one, mul_one, pow_zero, one_mul, hxy]

/-- Combined pair-power identities from a power relation $x^r = y^s$ ($r, s \ge 1$) in
$\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem pair_pow_mul_pair_mul_pair_pow_eq {M : Type*} [Monoid M] {x y : M} {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hxy : x ^ r = y ^ s) :
    (pair x) ^ (r - 1) * pair (x * y) * (pair y) ^ s = (pair x) ^ r * (pair y) ^ (s + 1) ∧
    (pair x) ^ r * pair (x * y) * (pair y) ^ (s - 1) = (pair x) ^ (r + 1) * (pair y) ^ s :=
  ⟨pair_pow_mul_pair_mul_pair_pow_eq_left hr hxy,
    pair_pow_mul_pair_mul_pair_pow_eq_right hs hxy⟩

end PairPowFactorization

section MinimalPowerRelation

private lemma exists_minimal_pow_eq_left {M : Type*} [Monoid M] {x y : M}
    (ux uy : Mˣ) (hux : (ux : M) = x) (huy : (uy : M) = y)
    (hx_fin : IsOfFinOrder x) (hy_fin : IsOfFinOrder y) :
    ∃ r s : ℕ,
      1 ≤ r ∧ r ≤ orderOf x ∧ 1 ≤ s ∧ s ≤ orderOf y ∧ x ^ r = y ^ s ∧
      ∀ c d : ℤ, ((ux ^ c : Mˣ) : M) = ((uy ^ d : Mˣ) : M) → (r : ℤ) ∣ c := by
  let m : ℕ := orderOf x
  let n : ℕ := orderOf y
  have hm_pos : 0 < m := hx_fin.orderOf_pos
  have hn_pos : 0 < n := hy_fin.orderOf_pos
  have hxm : x ^ m = 1 := pow_orderOf_eq_one x
  have hyn : y ^ n = 1 := pow_orderOf_eq_one y
  have huyn : uy ^ (n : ℤ) = 1 := Units.ext (by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, huy, hyn, Units.val_one])
  have hex : ∃ c : ℕ, 1 ≤ c ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ x ^ c = y ^ d :=
    ⟨m, hm_pos, n, hn_pos, le_rfl, hxm.trans hyn.symm⟩
  classical
  let r : ℕ := Nat.find hex
  obtain ⟨hr_pos, s, hs_pos, hs_le, hxrs⟩ := Nat.find_spec hex
  have hr_le : r ≤ m := Nat.find_min' hex ⟨hm_pos, n, hn_pos, le_rfl, hxm.trans hyn.symm⟩
  have hmin : ∀ (c : ℕ) (d : ℤ), 1 ≤ c →
      ((ux ^ (c : ℤ) : Mˣ) : M) = ((uy ^ d : Mˣ) : M) → r ≤ c := by
    intro c d hc hcd
    have hxc : ((ux ^ (c : ℤ) : Mˣ) : M) = x ^ c := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hux]
    have hmod_nonneg : 0 ≤ d % (n : ℤ) := Int.emod_nonneg d (Int.natCast_ne_zero.mpr hn_pos.ne')
    have hmod_lt : d % (n : ℤ) < (n : ℤ) :=
      Int.emod_lt_of_pos d (Int.natCast_pos.mpr hn_pos)
    let k : ℕ := (d % (n : ℤ)).toNat
    have hk_cast : (k : ℤ) = d % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hk_lt : k < n := by omega
    have huyd : uy ^ d = uy ^ (k : ℤ) := by
      have hdiv : (n : ℤ) * (d / (n : ℤ)) + (k : ℤ) = d := by
        rw [hk_cast, Int.mul_ediv_add_emod]
      rw [← hdiv, zpow_add, zpow_mul, huyn, one_zpow, one_mul]
    have hyd : ((uy ^ d : Mˣ) : M) = y ^ k := by
      rw [huyd, zpow_natCast, Units.val_pow_eq_pow_val, huy]
    rw [hxc, hyd] at hcd
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero] at hcd
      have hdvd : m ∣ c := orderOf_dvd_iff_pow_eq_one.mpr hcd
      exact hr_le.trans (Nat.le_of_dvd hc hdvd)
    · exact Nat.find_min' hex ⟨hc, k, hk_pos, hk_lt.le, hcd⟩
  refine ⟨r, s, hr_pos, hr_le, hs_pos, hs_le, hxrs, fun c d hcd ↦ ?_⟩
  have huxrs : ux ^ (r : ℤ) = uy ^ (s : ℤ) := Units.ext (by
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      hux, huy, hxrs])
  have hucd : ux ^ c = uy ^ d := Units.ext hcd
  have hr_ne : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hrem_nonneg : 0 ≤ c % (r : ℤ) := Int.emod_nonneg c hr_ne
  have hrem_lt : c % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos c (Int.natCast_pos.mpr hr_pos)
  let q : ℤ := c / (r : ℤ)
  let k : ℕ := (c % (r : ℤ)).toNat
  have hk_cast : (k : ℤ) = c % (r : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hk_lt : k < r := by omega
  have hdiv : (r : ℤ) * q + (k : ℤ) = c := by
    rw [hk_cast, Int.mul_ediv_add_emod]
  have huk : ux ^ (k : ℤ) = uy ^ (d - (s : ℤ) * q) := by
    have h1 : uy ^ ((s : ℤ) * q) * ux ^ (k : ℤ) = uy ^ d := by
      rw [zpow_mul, ← huxrs, ← zpow_mul, ← zpow_add, hdiv, hucd]
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · exact Int.dvd_of_emod_eq_zero (by rw [← hk_cast, hk0, Nat.cast_zero])
  · have hle : r ≤ k := hmin k (d - (s : ℤ) * q) hk_pos (congrArg Units.val huk)
    omega

/-- Given two cancellative torsion elements $x, y$ of a monoid $M$, both $x$ and $y$ are units and
there exist $r, u \in \llbracket 1, \mathrm{ord}_M(x) \rrbracket$ and
$s, v \in \llbracket 1, \mathrm{ord}_M(y) \rrbracket$ such that $x^r = y^s$, $x^u = y^v$, and
whenever $x^c = y^d$ for integers $c, d \in \mathbb{Z}$, we have $r \mid c$ and $v \mid d$. -/
theorem exists_minimal_pow_eq_of_isRegular_isTorsionElem {M : Type*} [Monoid M]
    {x y : M} (hx_reg : IsRegular x) (hy_reg : IsRegular y)
    (hx_tor : IsTorsionElem x) (hy_tor : IsTorsionElem y) :
    ∃ (ux uy : Mˣ) (r u s v : ℕ),
      (ux : M) = x ∧ (uy : M) = y ∧
      1 ≤ r ∧ (r : ℕ∞) ≤ elemOrder x ∧
      1 ≤ u ∧ (u : ℕ∞) ≤ elemOrder x ∧
      1 ≤ s ∧ (s : ℕ∞) ≤ elemOrder y ∧
      1 ≤ v ∧ (v : ℕ∞) ≤ elemOrder y ∧
      x ^ r = y ^ s ∧ x ^ u = y ^ v ∧
      ∀ c d : ℤ, ((ux ^ c : Mˣ) : M) = ((uy ^ d : Mˣ) : M) →
        ((r : ℤ) ∣ c) ∧ ((v : ℤ) ∣ d) := by
  obtain ⟨ux, hux⟩ := hx_tor.isUnit_of_isRegular hx_reg
  obtain ⟨uy, huy⟩ := hy_tor.isUnit_of_isRegular hy_reg
  have hx_fin : IsOfFinOrder x := hx_tor.isOfFinOrder_of_isRegular hx_reg
  have hy_fin : IsOfFinOrder y := hy_tor.isOfFinOrder_of_isRegular hy_reg
  have hordx : elemOrder x = (orderOf x : ℕ∞) :=
    elemOrder_eq_orderOf_of_isRegular hx_reg hx_tor
  have hordy : elemOrder y = (orderOf y : ℕ∞) :=
    elemOrder_eq_orderOf_of_isRegular hy_reg hy_tor
  obtain ⟨r, s, hr_pos, hr_le, hs_pos, hs_le, hxrs, hdiv_r⟩ :=
    exists_minimal_pow_eq_left ux uy hux huy hx_fin hy_fin
  obtain ⟨v, u, hv_pos, hv_le, hu_pos, hu_le, hyvu, hdiv_v⟩ :=
    exists_minimal_pow_eq_left uy ux huy hux hy_fin hx_fin
  refine ⟨ux, uy, r, u, s, v, hux, huy, hr_pos, ?_, hu_pos, ?_, hs_pos, ?_, hv_pos, ?_,
    hxrs, hyvu.symm, fun c d hcd ↦ ⟨hdiv_r c d hcd, hdiv_v d c hcd.symm⟩⟩
  · rw [hordx]; exact Nat.cast_le.mpr hr_le
  · rw [hordx]; exact Nat.cast_le.mpr hu_le
  · rw [hordy]; exact Nat.cast_le.mpr hs_le
  · rw [hordy]; exact Nat.cast_le.mpr hv_le

end MinimalPowerRelation

end Papers.arxiv_2601_19592
