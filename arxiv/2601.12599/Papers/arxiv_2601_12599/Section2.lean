module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon and Desmond MacHale, "Elementary Proofs of Ring Commutativity Theorems",
arXiv:2601.12599, https://arxiv.org/abs/2601.12599 (also published in Irish Mathematical Society
Bulletin, 96, Winter 2025/26, pp. 53-62, DOI: 10.33232/BIMS.0096.53.62). Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Noncommutative.Commutativity.Basic

import Mathlib.Tactic.Abel

/-!
# Section 2: Jacobson's Theorem for $n$-Potent Rings ($n = 2, 3, 4, 5$)

Formalization of the preliminaries and small-exponent cases ($n = 2, 3, 4, 5$) of Section 2 of
Michael Kinyon and Desmond MacHale, *Elementary Proofs of Ring Commutativity Theorems*
(`arXiv:2601.12599`), covering reduced, reversible, potent, and $n$-potent associative non-unital
rings (`NonUnitalRing R`) and equational proofs of commutativity for $n = 2, 3, 4, 5$ (including
all alternative proofs in the paper).

For $n = 7$, the infinite even families $n = 2^i + 2^j$ and $n = 2^i + 2$, and non-degenerate
intended-domain witnesses, see `Papers.arxiv_2601_12599.Section2Families`.

## Main declarations

- `Papers.arxiv_2601_12599.isNonUnitalReduced_iff_no_nilpotent` (`Eqn:reduced`)
- `Papers.arxiv_2601_12599.isNonUnitalReduced_of_isPotent` (`Eqn:reduced`)
- `Papers.arxiv_2601_12599.isReversible_of_isNonUnitalReduced` (`Lem:zero_comm`)
- `Papers.arxiv_2601_12599.isReversible_of_isNPotent_direct`
- `Papers.arxiv_2601_12599.idempotent_mem_center_of_isNonUnitalReduced`
- `Papers.arxiv_2601_12599.idempotent_mem_center_of_isReversible` (`Lem:rev_idem`)
- `Papers.arxiv_2601_12599.mem_center_of_sq_eq_zsmul` (`Lem:idem_center` / `Lem:ez`)
- `Papers.arxiv_2601_12599.ppow_pred_central_idempotent` (`Lem:red_n-1` / `Lem:n-1`)
- `Papers.arxiv_2601_12599.buckley_ppow_mem_center` (`Lem:buckley`)
- `Papers.arxiv_2601_12599.two_nsmul_eq_zero_of_even_isNPotent` (`Lem:char`)
- `Papers.arxiv_2601_12599.zsmul_sq_mem_center_of_anticommutator` (`Lem:ab+ba`)
- `Papers.arxiv_2601_12599.mul_comm_of_sq_add_self_mem_center` (`Lem:x2+x`)
- `Papers.arxiv_2601_12599.even_choose_two_pow` (`Lem:binom`)
- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two`,
  `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two_classic`,
  `Papers.arxiv_2601_12599.brandenburg_commutator_identity`,
  `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two_brandenburg` (`Thm:x2=x`)
- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_three`,
  `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_three_alt` (`thm:x3=x`)
- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_four` (`Thm:x4=x`)
- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_five` (`Thm:x5=x`)

## Source correspondence

All references are to `commutativity_theorems_bims.tex`:
- Equation `(1)` (, lines 131–135):
  `isNonUnitalReduced_iff_no_nilpotent`, `isNonUnitalReduced_of_isPotent`.
- Equation `(2)` (, lines 138–141): `isReversible_of_isNonUnitalReduced`.
- Direct equational reversibility of $n$-potent rings (line 143):
  `isReversible_of_isNPotent_direct`.
- Centrality of idempotents in reduced rings (line 145):
  `idempotent_mem_center_of_isNonUnitalReduced`.
- Lemma  (line 147): `idempotent_mem_center_of_isReversible`.
- Lemma  /  (line 157): `mem_center_of_sq_eq_zsmul`.
- Lemma  /  (line 175): `ppow_pred_central_idempotent`.
- Lemma  (line 186): `buckley_ppow_mem_center`.
- Lemma  (line 197): `two_nsmul_eq_zero_of_even_isNPotent`.
- Theorem  (line 207) and Alternative proofs 1–2 (lines 217–228):
  `mul_comm_of_isNPotent_two`, `mul_comm_of_isNPotent_two_classic`,
  `brandenburg_commutator_identity`, `mul_comm_of_isNPotent_two_brandenburg`.
- Theorem  (line 232) and Alternative proof (lines 240–247):
  `mul_comm_of_isNPotent_three`, `mul_comm_of_isNPotent_three_alt`.
- Lemma  (line 249): `zsmul_sq_mem_center_of_anticommutator`.
- Lemma  (line 257): `mul_comm_of_sq_add_self_mem_center`.
- Lemma  (line 265): `even_choose_two_pow`.
- Theorem  (line 273): `mul_comm_of_isNPotent_four`.
- Theorem  (line 282): `mul_comm_of_isNPotent_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12599

open PaperLib Semigroup PaperLib.Ring
open _root_.Ring (IsReversible)

section Preliminaries

variable {R : Type*} [NonUnitalRing R]

/-- A non-unital ring has no nonzero nilpotent elements if and only if it is reduced
(`x * x = 0 → x = 0`, `Eqn:reduced`). -/
theorem isNonUnitalReduced_iff_no_nilpotent :
    IsNonUnitalReduced R ↔ ∀ ⦃x : R⦄ (n : ℕ+), ppow x n = 0 → x = 0 :=
  Ring.isNonUnitalReduced_iff_forall_ppow_eq_zero

/-- Every potent non-unital ring is reduced (`Eqn:reduced`). -/
theorem isNonUnitalReduced_of_isPotent [IsPotent R] : IsNonUnitalReduced R :=
  Ring.isNonUnitalReduced_of_isPotent

/-- **Equation (2) (`Lem:zero_comm`)**: every reduced non-unital ring is reversible
(`x * y = 0 → y * x = 0`). -/
theorem isReversible_of_isNonUnitalReduced [IsNonUnitalReduced R] : IsReversible R :=
  Ring.isReversible_of_isNonUnitalReduced

/-- Direct equational proof that an `n`-potent non-unital ring (`n > 1`) is reversible:
if `x * y = 0`, then `y * x = (y * x)^n = y * (x * y)^(n - 1) * x = 0`. -/
theorem isReversible_of_isNPotent_direct {n : ℕ+} [IsNPotent R n] : IsReversible R := by
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have hn : 1 < (n : ℕ) := IsNPotent.one_lt (R := R) (n := n)
  let k : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩
  have hnk : n = k + 1 := PNat.eq (by
    rw [PNat.add_coe, PNat.one_coe]
    change (n : ℕ) = ((n : ℕ) - 1) + 1
    omega)
  have hshift : ∀ m : ℕ+, ppow (y * x) (m + 1) = y * ppow (x * y) m * x := by
    intro m
    induction m using PNat.recOn with
    | one => simp only [ppow_succ, ppow_one, mul_assoc]
    | succ m ih => simp only [ppow_succ, ih, mul_assoc]
  have hzero : ∀ m : ℕ+, ppow (0 : R) m = 0 := by
    intro m
    induction m using PNat.recOn with
    | one => exact ppow_one 0
    | succ m ih => rw [ppow_succ, ih, zero_mul]
  calc y * x = ppow (y * x) n := (IsNPotent.ppow_eq (n := n) (y * x)).symm
    _ = ppow (y * x) (k + 1) := by rw [hnk]
    _ = y * ppow (x * y) k * x := hshift k
    _ = y * ppow (0 : R) k * x := by rw [hxy]
    _ = y * 0 * x := by rw [hzero k]
    _ = 0 := by rw [mul_zero, zero_mul]

/-- In a non-unital reduced ring, every idempotent element is central (direct proof via
`(e * x - e * x * e)^2 = 0` and `(x * e - e * x * e)^2 = 0`). -/
theorem idempotent_mem_center_of_isNonUnitalReduced [IsNonUnitalReduced R] {e : R}
    (he : IsIdempotentElem e) : e ∈ NonUnitalSubring.center R := by
  rw [NonUnitalSubring.mem_center_iff]
  intro x
  have h1 : (e * x - e * x * e) * (e * x - e * x * e) = 0 := by
    have hee : e * x * e * (e * x) = e * x * (e * x) := by
      calc (e * x * e) * (e * x) = e * x * (e * (e * x)) := mul_assoc _ _ _
        _ = e * x * ((e * e) * x) := by rw [← mul_assoc e e x]
        _ = e * x * (e * x) := by rw [he.eq]
    have heee : e * x * e * (e * x * e) = e * x * (e * x * e) := by
      calc (e * x * e) * (e * x * e) = e * x * (e * (e * x * e)) := mul_assoc _ _ _
        _ = e * x * ((e * e) * x * e) := by simp only [mul_assoc]
        _ = e * x * (e * x * e) := by rw [he.eq]
    rw [sub_mul, mul_sub, mul_sub, hee, heee, sub_self]
  have h2 : (x * e - e * x * e) * (x * e - e * x * e) = 0 := by
    have hee : x * e * (e * x * e) = x * e * (x * e) := by
      calc (x * e) * (e * x * e) = x * (e * ((e * x) * e)) := mul_assoc _ _ _
        _ = x * ((e * e) * (x * e)) := by simp only [mul_assoc]
        _ = x * (e * (x * e)) := by rw [he.eq]
        _ = (x * e) * (x * e) := by simp only [mul_assoc]
    have heee : e * x * e * (e * x * e) = e * x * e * (x * e) := by
      calc (e * x * e) * (e * x * e) = e * x * (e * ((e * x) * e)) := mul_assoc _ _ _
        _ = e * x * ((e * e) * (x * e)) := by simp only [mul_assoc]
        _ = e * x * (e * (x * e)) := by rw [he.eq]
        _ = (e * x * e) * (x * e) := by simp only [mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, hee, heee, sub_self, sub_self, sub_zero]
  have hex : e * x = e * x * e := sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero h1)
  have hxe : x * e = e * x * e := sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero h2)
  exact hxe.trans hex.symm

/-- In a reversible non-unital ring, every idempotent element is central. -/
theorem idempotent_mem_center_of_isReversible [IsReversible R] {e : R}
    (he : IsIdempotentElem e) : e ∈ NonUnitalSubring.center R :=
  he.mem_center_of_isReversible

/-- In a non-unital reduced ring, if `c * c = t • c` for some integer `t : ℤ`, then `c` is central.
-/
theorem mem_center_of_sq_eq_zsmul [IsNonUnitalReduced R] {c : R} {t : ℤ}
    (hc : c * c = t • c) : c ∈ NonUnitalSubring.center R :=
  Ring.mem_center_of_sq_eq_zsmul hc

/-- In a non-unital reduced ring, if `c` satisfies `ppow c n = c` for an integer `n > 1`, then
`ppow c ⟨n - 1, _⟩` is a central idempotent. -/
theorem ppow_pred_central_idempotent [IsNonUnitalReduced R] {c : R} {n : ℕ+} (hn : 1 < n)
    (hc : ppow c n = c) :
    IsIdempotentElem (ppow c (⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩ : ℕ+)) ∧
      ppow c (⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩ : ℕ+) ∈ NonUnitalSubring.center R :=
  ⟨isIdempotentElem_ppow_pred_of_ppow_eq hn hc, ppow_pred_mem_center_of_ppow_eq hn hc⟩

/-- **Buckley's lemma**: if `k : ℕ+` and `R` is a `(2 * k + 1)`-potent non-unital ring, then
`ppow x k` is central for every `x : R`. -/
theorem buckley_ppow_mem_center (k : ℕ+) [IsNPotent R (2 * k + 1)] (x : R) :
    ppow x k ∈ NonUnitalSubring.center R :=
  ppow_mem_center_of_isNPotent_two_mul_add_one k x

/-- If `n > 1` is an even positive integer and `R` is an `n`-potent non-unital ring, then
`2 • x = 0` for all `x : R`. -/
theorem two_nsmul_eq_zero_of_even_isNPotent {n : ℕ+} [IsNPotent R n] (hn : Even (n : ℕ))
    (x : R) : 2 • x = 0 :=
  IsNPotent.two_nsmul_eq_zero_of_even n hn x

/-- If `k : ℤ` satisfies `k • (x * y + y * x) ∈ Z(R)` for all `x, y : R`, then
`k • (x * x) ∈ Z(R)` for all `x : R`. -/
theorem zsmul_sq_mem_center_of_anticommutator (k : ℤ)
    (h : ∀ x y : R, k • (x * y + y * x) ∈ NonUnitalSubring.center R) (x : R) :
    k • (x * x) ∈ NonUnitalSubring.center R :=
  zsmul_sq_mem_center_of_anticommutator_mem_center k h x

/-- If `x * x + x ∈ Z(R)` for all `x : R` in a non-unital ring, then `R` is commutative. -/
theorem mul_comm_of_sq_add_self_mem_center
    (h : ∀ x : R, x * x + x ∈ NonUnitalSubring.center R) (x y : R) : x * y = y * x :=
  Ring.mul_comm_of_sq_add_self_mem_center h x y

/-- If `n = 2 ^ m` is a power of two, then every binomial coefficient `n.choose k` with
`0 < k < n` is even. -/
theorem even_choose_two_pow {m k : ℕ} (hk0 : k ≠ 0) (hklt : k < 2 ^ m) :
    Even ((2 ^ m).choose k) :=
  PaperLib.Nat.even_choose_two_pow hk0 hklt

end Preliminaries

/-! ### Commutativity of 2-, 3-, 4-, and 5-Potent Rings -/

section SmallExponents

variable {R : Type*} [NonUnitalRing R]

private lemma ppow_two (x : R) : ppow x 2 = x * x := by
  simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]

private lemma ppow_three (x : R) : ppow x 3 = x * x * x := by
  simp [show (3 : ℕ+) = 2 + 1 from rfl, ppow_succ, ppow_two]

private lemma ppow_four (x : R) : ppow x 4 = x * x * x * x := by
  simp [show (4 : ℕ+) = 3 + 1 from rfl, ppow_succ, ppow_three]

private lemma ppow_five (x : R) : ppow x 5 = x * x * x * x * x := by
  simp [show (5 : ℕ+) = 4 + 1 from rfl, ppow_succ, ppow_four]

private lemma ppow_mul_sq_add_self (z : R) (a : ℕ+) :
    ppow z a * (z * z + z) = ppow z (a + 2) + ppow z (a + 1) := by
  calc ppow z a * (z * z + z) = ppow z a * ppow z 2 + ppow z a * ppow z 1 := by
        rw [mul_add, ppow_two, ppow_one]
    _ = ppow z (a + 2) + ppow z (a + 1) := by rw [← ppow_add, ← ppow_add]

/-- Every `2`-potent (Boolean) non-unital ring is commutative (via centrality of `x^(2-1) = x`). -/
theorem mul_comm_of_isNPotent_two [IsNPotent R 2] (x y : R) : x * y = y * x := by
  have : IsPotent R := IsNPotent.toIsPotent (n := 2)
  have hmem := ppow_pred_mem_center_of_ppow_eq (c := x) (n := 2) (by decide) (IsNPotent.ppow_eq x)
  have hx : x ∈ NonUnitalSubring.center R := by
    simpa [show (⟨((2 : ℕ+) : ℕ) - 1, by decide⟩ : ℕ+) = 1 from rfl] using hmem
  exact (NonUnitalSubring.mem_center_iff.mp hx y).symm

/-- Classic alternative proof that every `2`-potent non-unital ring is commutative, by expanding
`(x + y)^2 = x + y` and using `2 • z = 0`. -/
theorem mul_comm_of_isNPotent_two_classic [IsNPotent R 2] (x y : R) : x * y = y * x := by
  have hsq : ∀ z : R, z * z = z := fun z ↦ by
    simpa [ppow_two] using IsNPotent.ppow_eq (n := 2) z
  have hsum : x + y = x + x * y + y * x + y := by
    calc x + y = (x + y) * (x + y) := (hsq (x + y)).symm
      _ = x * x + x * y + (y * x + y * y) := by rw [add_mul, mul_add, mul_add]
      _ = x + x * y + y * x + y := by rw [hsq x, hsq y]; abel
  have hanti : x * y + y * x = 0 := by
    have h1 : (x + y) + (x * y + y * x) = (x + y) + 0 := by
      calc (x + y) + (x * y + y * x) = x + x * y + y * x + y := by abel
        _ = x + y := hsum.symm
        _ = (x + y) + 0 := (add_zero _).symm
    exact add_left_cancel h1
  have hneg : -(y * x) = y * x :=
    IsNPotent.neg_eq_self_of_even (n := 2) ⟨1, rfl⟩ (y * x)
  calc x * y = -(y * x) := eq_neg_of_add_eq_zero_left hanti
    _ = y * x := hneg

/-- Brandenburg's purely equational commutator identity in any non-unital ring:
`x * y - y * x = ((x + y)^2 - (x + y)) - (x^2 - x) - (y^2 - y) + ((y * x)^2 - y * x) -
((- (y * x))^2 - (- (y * x)))`. -/
theorem brandenburg_commutator_identity (x y : R) :
    x * y - y * x =
      ((x + y) * (x + y) - (x + y)) - (x * x - x) - (y * y - y) +
        ((y * x) * (y * x) - y * x) - ((-(y * x)) * (-(y * x)) - (-(y * x))) := by
  simp only [add_mul, mul_add, neg_mul_neg]
  abel

/-- Brandenburg's alternative proof that every `2`-potent non-unital ring is commutative. -/
theorem mul_comm_of_isNPotent_two_brandenburg [IsNPotent R 2] (x y : R) : x * y = y * x := by
  have hsq : ∀ z : R, z * z - z = 0 := fun z ↦
    sub_eq_zero.mpr (by simpa [ppow_two] using IsNPotent.ppow_eq (n := 2) z)
  have h0 : x * y - y * x = 0 := by
    rw [brandenburg_commutator_identity, hsq (x + y), hsq x, hsq y, hsq (y * x), hsq (-(y * x))]
    abel
  exact sub_eq_zero.mp h0

/-- Every `3`-potent non-unital ring is commutative (case `k = 1` of Buckley's lemma). -/
theorem mul_comm_of_isNPotent_three [IsNPotent R 3] (x y : R) : x * y = y * x := by
  have : IsNPotent R (2 * 1 + 1) := by
    simpa only [show (2 * 1 + 1 : ℕ+) = 3 from rfl] using (inferInstance : IsNPotent R 3)
  have hx : x ∈ NonUnitalSubring.center R := by
    simpa using buckley_ppow_mem_center (R := R) 1 x
  exact (NonUnitalSubring.mem_center_iff.mp hx y).symm

/-- Alternative proof that every `3`-potent non-unital ring is commutative, via centrality of
`x^2`, `2 • x`, and `x^2 + x = (x^2 + x)^3 = 4 • (x^2 + x)`. -/
theorem mul_comm_of_isNPotent_three_alt [IsNPotent R 3] (x y : R) : x * y = y * x := by
  have : IsPotent R := IsNPotent.toIsPotent (n := 3)
  have h3 : ∀ z : R, z * z * z = z := fun z ↦ by
    simpa [ppow_three] using IsNPotent.ppow_eq (n := 3) z
  have hsq_center : ∀ z : R, z * z ∈ NonUnitalSubring.center R := fun z ↦ by
    have hmem := ppow_pred_mem_center_of_ppow_eq (c := z) (n := 3) (by decide) (IsNPotent.ppow_eq z)
    have h2eq : (⟨((3 : ℕ+) : ℕ) - 1, by decide⟩ : ℕ+) = (2 : ℕ+) := PNat.eq rfl
    rw [h2eq, ppow_two] at hmem
    exact hmem
  have h2_center : ∀ z : R, 2 • z ∈ NonUnitalSubring.center R := fun z ↦ by
    have h4 : z * z * (z * z) = z * z := by
      calc z * z * (z * z) = (z * z * z) * z := by simp only [mul_assoc]
        _ = z * z := by rw [h3 z]
    have h2z : 2 • z = (z * z + z) * (z * z + z) - z * z * (z * z) - z * z := by
      rw [add_mul, mul_add, mul_add, h4, show z * z * z = z from h3 z,
        show z * (z * z) = z from by rw [← mul_assoc, h3 z], two_nsmul]
      abel
    rw [h2z]
    exact sub_mem (sub_mem (hsq_center (z * z + z)) (hsq_center (z * z))) (hsq_center z)
  have hsum_center : x * x + x ∈ NonUnitalSubring.center R := by
    have hx4 : x * x * x * x = x * x := by rw [h3 x]
    have hx5 : x * x * x * x * x = x := by rw [hx4, h3 x]
    have hx6 : x * x * x * x * x * x = x * x := by rw [hx5]
    have hcube : x * x + x = 2 • (2 • (x * x + x)) := by
      have hc := (h3 (x * x + x)).symm
      have hexp : (x * x + x) * (x * x + x) * (x * x + x) =
          (x * x * x * x * x * x) + 3 • (x * x * x * x * x) +
            3 • (x * x * x * x) + (x * x * x) := by
        simp only [add_mul, mul_add, mul_assoc, three_nsmul]
        abel
      rw [hexp, hx6, hx5, hx4, h3 x] at hc
      calc x * x + x = x * x + 3 • x + 3 • (x * x) + x := hc
        _ = 2 • (2 • (x * x + x)) := by
            simp only [two_nsmul, three_nsmul]; abel
    rw [hcube]
    exact h2_center (2 • (x * x + x))
  have hx_center : x ∈ NonUnitalSubring.center R := by
    have : x = (x * x + x) - x * x := by abel
    rw [this]
    exact sub_mem hsum_center (hsq_center x)
  exact (NonUnitalSubring.mem_center_iff.mp hx_center y).symm

/-- Every `4`-potent non-unital ring is commutative. -/
theorem mul_comm_of_isNPotent_four [IsNPotent R 4] (x y : R) : x * y = y * x := by
  have : IsPotent R := IsNPotent.toIsPotent (n := 4)
  have h2 : ∀ z : R, 2 • z = 0 := IsNPotent.two_nsmul_eq_zero_of_even (n := 4) ⟨2, rfl⟩
  have h4 : ∀ z : R, z * z * z * z = z := fun z ↦ by
    simpa [ppow_four] using IsNPotent.ppow_eq (n := 4) z
  refine mul_comm_of_sq_add_self_mem_center (fun z ↦ ?_) x y
  have hidem : (z * z + z) * (z * z + z) = (1 : ℤ) • (z * z + z) := by
    rw [one_zsmul]
    have hcomm : (z * z) * z = z * (z * z) := by simp only [mul_assoc]
    have h2z3 : z * z * z + z * (z * z) = 0 := by
      rw [← hcomm, ← two_nsmul]
      exact h2 _
    calc (z * z + z) * (z * z + z)
        = (z * z * z * z) + (z * z * z + z * (z * z)) + z * z := by
          simp only [add_mul, mul_add, mul_assoc]; abel
      _ = z * z + z := by rw [h4 z, h2z3, add_zero, add_comm]
  exact mem_center_of_sq_eq_zsmul hidem

/-- Every `5`-potent non-unital ring is commutative. -/
theorem mul_comm_of_isNPotent_five [IsNPotent R 5] (x y : R) : x * y = y * x := by
  have : IsNPotent R (2 * 2 + 1) := by
    simpa only [show (2 * 2 + 1 : ℕ+) = 5 from rfl] using (inferInstance : IsNPotent R 5)
  have h5 : ∀ z : R, z * z * z * z * z = z := fun z ↦ by
    simpa [ppow_five] using IsNPotent.ppow_eq (n := 5) z
  have hsq_center : ∀ z : R, z * z ∈ NonUnitalSubring.center R := fun z ↦ by
    simpa [ppow_two] using buckley_ppow_mem_center (R := R) 2 z
  have h2cube_center : ∀ z : R, 2 • (z * z * z) ∈ NonUnitalSubring.center R := fun z ↦ by
    have h2z3 : 2 • (z * z * z) =
        (z * z + z) * (z * z + z) - (z * z) * (z * z) - z * z := by
      simp only [add_mul, mul_add, mul_assoc, two_nsmul]
      abel
    rw [h2z3]
    exact sub_mem (sub_mem (hsq_center (z * z + z)) (hsq_center (z * z))) (hsq_center z)
  have h2_center : ∀ z : R, 2 • z ∈ NonUnitalSubring.center R := fun z ↦ by
    have hmul : 2 • z = (2 • (z * z * z)) * (z * z) := by
      rw [smul_mul_assoc, ← mul_assoc (z * z * z) z z, h5 z]
    rw [hmul]
    exact mul_mem (h2cube_center z) (hsq_center z)
  refine mul_comm_of_sq_add_self_mem_center (fun z ↦ ?_) x y
  have hp : ∀ k : ℕ+, ppow z (k + 4) = ppow z k := fun k ↦ by
    rcases eq_or_lt_of_le (show (1 : ℕ+) ≤ k from k.pos) with rfl | h1k
    · simpa [show (1 + 4 : ℕ+) = 5 from rfl] using IsNPotent.ppow_eq (n := 5) z
    · have h1k_nat : 1 < (k : ℕ) := h1k
      let km : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt h1k_nat⟩
      have hsplit : k + 4 = 5 + km := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe]
        change (k : ℕ) + 4 = 5 + ((k : ℕ) - 1); omega)
      have h1km : 1 + km = k := PNat.eq (by
        rw [PNat.add_coe, PNat.one_coe]; change 1 + ((k : ℕ) - 1) = (k : ℕ); omega)
      calc ppow z (k + 4) = ppow z (5 + km) := by rw [hsplit]
        _ = ppow z 5 * ppow z km := ppow_add z 5 km
        _ = z * ppow z km := by rw [IsNPotent.ppow_eq (n := 5) z]
        _ = ppow z 1 * ppow z km := rfl
        _ = ppow z (1 + km) := (ppow_add z 1 km).symm
        _ = ppow z k := by rw [h1km]
  have hpow_expand : z * z + z = 2 • (5 • ppow z 4 + 5 • ppow z 3 + 3 • ppow z 2 + 3 • z) := by
    have hz1 := (IsNPotent.ppow_eq (n := 5) (z * z + z)).symm
    have hsq_s : (z * z + z) * (z * z + z) = ppow z 4 + 2 • ppow z 3 + ppow z 2 := by
      simp only [add_mul, mul_add, ppow_four, ppow_three, ppow_two, mul_assoc, two_nsmul]
      abel
    have h3s : ppow (z * z + z) 3 = ppow z 2 + 3 • ppow z 1 + 3 • ppow z 4 + ppow z 3 := by
      rw [show (3 : ℕ+) = 2 + 1 from rfl, ppow_succ, ppow_two, hsq_s, add_mul, add_mul,
        smul_mul_assoc, ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3,
        ppow_mul_sq_add_self z 2,
        show (4 + 2 : ℕ+) = 2 + 4 from rfl, hp 2,
        show (4 + 1 : ℕ+) = 1 + 4 from rfl, hp 1,
        show (3 + 2 : ℕ+) = 1 + 4 from rfl, hp 1,
        show (3 + 1 : ℕ+) = 4 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, smul_add, two_nsmul, three_nsmul]
      abel
    have h4s : ppow (z * z + z) 4 = ppow z 4 + 4 • ppow z 3 + 6 • ppow z 2 + 4 • ppow z 1 +
        ppow z 4 := by
      rw [show (4 : ℕ+) = 3 + 1 from rfl, ppow_succ, h3s, add_mul, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, ppow_mul_sq_add_self z 2, ppow_mul_sq_add_self z 1,
        ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3,
        show (4 + 2 : ℕ+) = 2 + 4 from rfl, hp 2,
        show (4 + 1 : ℕ+) = 1 + 4 from rfl, hp 1,
        show (3 + 2 : ℕ+) = 1 + 4 from rfl, hp 1,
        show (3 + 1 : ℕ+) = 4 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, show (1 + 2 : ℕ+) = 3 from rfl,
        show (1 + 1 : ℕ+) = 2 from rfl]
      have : ∀ (a b c d : R),
          (a + b) + 3 • (b + c) + 3 • (c + d) + (d + a) =
            a + 4 • b + 6 • c + 4 • d + a := fun a b c d ↦ by
        simp only [smul_add, three_nsmul, show (4 : ℕ) = 3 + 1 from rfl,
          show (6 : ℕ) = 3 + 3 from rfl, add_nsmul, one_nsmul]
        abel
      exact this (ppow z 4) (ppow z 3) (ppow z 2) (ppow z 1)
    have h5s : ppow (z * z + z) 5 =
        2 • (5 • ppow z 4 + 5 • ppow z 3 + 3 • ppow z 2 + 3 • z) := by
      rw [show (5 : ℕ+) = 4 + 1 from rfl, ppow_succ, h4s, add_mul, add_mul, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3, ppow_mul_sq_add_self z 2,
        ppow_mul_sq_add_self z 1,
        show (4 + 2 : ℕ+) = 2 + 4 from rfl, hp 2,
        show (4 + 1 : ℕ+) = 1 + 4 from rfl, hp 1,
        show (3 + 2 : ℕ+) = 1 + 4 from rfl, hp 1,
        show (3 + 1 : ℕ+) = 4 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, show (1 + 2 : ℕ+) = 3 from rfl,
        show (1 + 1 : ℕ+) = 2 from rfl, ppow_one]
      have : ∀ (a b c d : R),
          (c + d) + 4 • (d + a) + 6 • (a + b) + 4 • (b + c) + (c + d) =
            2 • (5 • a + 5 • b + 3 • c + 3 • d) := fun a b c d ↦ by
        simp only [smul_add, ← mul_nsmul]
        simp only [show (6 : ℕ) = 1 + 4 + 1 from rfl, add_nsmul, one_nsmul]
        abel
      exact this (ppow z 4) (ppow z 3) (ppow z 2) z
    exact hz1.trans h5s
  rw [hpow_expand]
  exact h2_center _

end SmallExponents

end Papers.arxiv_2601_12599
