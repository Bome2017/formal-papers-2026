module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon and Desmond MacHale, "Elementary Proofs of Ring Commutativity Theorems",
arXiv:2601.12599, https://arxiv.org/abs/2601.12599 (also published in Irish Mathematical Society
Bulletin, 96, Winter 2025/26, pp. 53-62, DOI: 10.33232/BIMS.0096.53.62). Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Noncommutative.Commutativity.Adjoint
public import PaperLib.RingTheory.Noncommutative.Commutativity.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel

/-!
# Section 3: Herstein's Theorem for $n = 2, 4, 8$

Formalization of Section 3 of Michael Kinyon and Desmond MacHale, *Elementary Proofs of Ring
Commutativity Theorems* (`arXiv:2601.12599`), proving Herstein's commutativity theorem for
associative non-unital rings (`NonUnitalRing R`) satisfying $[x^n - x, y] = 0$ for all
$x, y \in R$ with fixed exponent $n = 2$, $n = 4$, and $n = 8$, together with all supporting
commutator lemmas under the even-polynomial condition `(E)`:

- `two_nsmul_ad_eq_zero_of_evenPoly` (`Lem:even`)
- `ad_pow_two_pow_eq` (`Lem:ad_squares`)
- `lie_eq_zero_of_lie_lie_eq_zero` (`Lem:NL`)
- `lie_eq_zero_of_lie_lie_eq` (`Lem:idem`)
- `mul_comm_of_sq_sub_self_central` (`Thm:sq`, Herstein $n = 2$)
- `lie_sum_two_pow_eq_zero` (`Lem:equiv`)
- `mul_comm_of_fourth_sub_self_central` (`Thm:fourth`, Herstein $n = 4$)
- `mul_comm_of_eighth_sub_self_central` (`Thm:exp8`, Herstein $n = 8$)

We also include non-degenerate intended-domain witnesses (`ZMod 4` and the genuinely non-unital
subring of finitely supported sequences `ℕ → ZMod 4`) demonstrating that the Herstein hypotheses
are strictly weaker than $n$-potency, jointly satisfiable on rings with nonzero nilpotent elements,
and apply strictly beyond unital rings.

## Main declarations

- `Papers.arxiv_2601_12599.two_nsmul_ad_eq_zero_of_evenPoly` (`Lem:even`)
- `Papers.arxiv_2601_12599.two_nsmul_ad_eq_zero_iff_lie_comm` (Section 3 remark after `Lem:even`)
- `Papers.arxiv_2601_12599.ad_pow_two_pow_eq` (`Lem:ad_squares`)
- `Papers.arxiv_2601_12599.lie_eq_zero_of_lie_lie_eq_zero` (`Lem:NL`)
- `Papers.arxiv_2601_12599.lie_eq_zero_of_lie_lie_eq` (`Lem:idem`)
- `Papers.arxiv_2601_12599.mul_comm_of_sq_sub_self_central` (`Thm:sq`)
- `Papers.arxiv_2601_12599.lie_sum_two_pow_eq_zero` (`Lem:equiv`)
- `Papers.arxiv_2601_12599.mul_comm_of_fourth_sub_self_central` (`Thm:fourth`)
- `Papers.arxiv_2601_12599.mul_comm_of_eighth_sub_self_central` (`Thm:exp8`)
- `Papers.arxiv_2601_12599.witness_herstein_not_npotent`
- `Papers.arxiv_2601_12599.witness_nonUnital_herstein`

## Source correspondence

All references are to `commutativity_theorems_bims.tex`:
- Section 3 preliminaries (commutator and `ad` identities, lines 370–383):
  `Ring.ad`, `Ring.adHom`, `Ring.ad_add`, `Ring.ad_lie`, `Ring.lie_self_ring`,
  `Ring.ad_skew`.
- Condition `(E)` (lines 386–389): `Ring.evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x`.
- Lemma  (line 392): `two_nsmul_ad_eq_zero_of_evenPoly`.
- Remark on equivalent formulations of `2 • ad x = 0` (line 400):
  `two_nsmul_ad_eq_zero_iff_lie_comm`.
- Lemma  (line 402): `ad_pow_two_pow_eq`.
- Lemma  (line 427): `lie_eq_zero_of_lie_lie_eq_zero`.
- Lemma  (line 442): `lie_eq_zero_of_lie_lie_eq`.
- Theorem  (line 461): `mul_comm_of_sq_sub_self_central`.
- Lemma  (line 471): `lie_sum_two_pow_eq_zero`.
- Theorem  (line 490): `mul_comm_of_fourth_sub_self_central`.
- Theorem  (line 500): `mul_comm_of_eighth_sub_self_central`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12599

open PaperLib Semigroup Polynomial PaperLib.Ring

section HersteinLemmas

variable {R : Type*} [NonUnitalRing R]

/-- **Lemma (`Lem:even`)**: if `R` satisfies condition `(E)` for `q : Polynomial ℤ`
(i.e. `⁅evalZeroConst (q.comp (X^2) * X^2) x - x, y⁆ = 0` for all `x, y : R`), then
`2 • ad x = 0` for all `x : R`. -/
theorem two_nsmul_ad_eq_zero_of_evenPoly (q : Polynomial ℤ)
    (hE : ∀ x y : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x, y⁆ = 0) (x : R) :
    2 • ad x = 0 :=
  two_nsmul_ad_eq_zero_of_evenPolyCentral q hE x

/-- **Section 3 remark**: the condition `2 • ad x = 0` for all `x : R` is equivalent to
symmetry of the ring commutator, `⁅x, y⁆ = ⁅y, x⁆` for all `x, y : R`. -/
theorem two_nsmul_ad_eq_zero_iff_lie_comm :
    (∀ x : R, 2 • ad x = 0) ↔ (∀ x y : R, ⁅x, y⁆ = ⁅y, x⁆) := by
  refine ⟨lie_comm_of_two_nsmul_ad_eq_zero, fun h x ↦ ?_⟩
  ext y
  rw [two_nsmul]
  change ⁅x, y⁆ + ⁅x, y⁆ = 0
  calc ⁅x, y⁆ + ⁅x, y⁆ = ⁅x, y⁆ + ⁅y, x⁆ := by nth_rw 2 [h x y]
    _ = (x * y - y * x) + (y * x - x * y) := by simp only [Ring.lie_def]
    _ = 0 := by abel

/-- **Lemma (`Lem:ad_squares`)**: if `2 • ad x = 0` for all `x : R`, then
`(ad x) ^ (2 ^ n) = ad (ppow x ⟨2 ^ n, _⟩)` for every `n : ℕ`. -/
theorem ad_pow_two_pow_eq (h2 : ∀ x : R, 2 • ad x = 0) (x : R) (n : ℕ) :
    (ad x) ^ (2 ^ n) = ad (ppow x (⟨2 ^ n, Nat.two_pow_pos n⟩ : ℕ+)) :=
  ad_pow_two_pow_eq_ad_ppow h2 x n

/-- **Lemma (`Lem:NL`)**: if `R` satisfies condition `(E)`, then `⁅x, ⁅x, y⁆⁆ = 0` implies
`⁅x, y⁆ = 0` for all `x, y : R`. -/
theorem lie_eq_zero_of_lie_lie_eq_zero (q : Polynomial ℤ)
    (hE : ∀ x y : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x, y⁆ = 0)
    {x y : R} (hy : ⁅x, ⁅x, y⁆⁆ = 0) : ⁅x, y⁆ = 0 :=
  ad_eq_zero_of_ad_sq_eq_zero_of_evenPolyCentral q hE hy

/-- **Lemma (`Lem:idem`)**: if `R` satisfies condition `(E)`, then `⁅x, ⁅x, y⁆⁆ = ⁅x, y⁆` implies
`⁅x, y⁆ = 0` for all `x, y : R`. -/
theorem lie_eq_zero_of_lie_lie_eq (q : Polynomial ℤ)
    (hE : ∀ x y : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x, y⁆ = 0)
    {x y : R} (hy : ⁅x, ⁅x, y⁆⁆ = ⁅x, y⁆) : ⁅x, y⁆ = 0 :=
  ad_eq_zero_of_ad_sq_eq_ad_of_evenPolyCentral q hE hy

/-- **Lemma (`Lem:equiv`)**: if `n ≥ 1` and `⁅x^(2^n) - x, y⁆ = 0` for all `x, y : R`, then
`⁅∑ i ∈ Finset.range n, x^(2^i), y⁆ = 0` for all `x, y : R`. -/
theorem lie_sum_two_pow_eq_zero (n : ℕ) (hn : 0 < n)
    (h : ∀ x y : R, ⁅ppow x (⟨2 ^ n, Nat.two_pow_pos n⟩ : ℕ+) - x, y⁆ = 0) (x y : R) :
    ⁅∑ i ∈ Finset.range n, ppow x (⟨2 ^ i, Nat.two_pow_pos i⟩ : ℕ+), y⁆ = 0 :=
  ad_sum_two_pow_eq_zero_of_ppow_sub_central n hn h x y

end HersteinLemmas

/-! ### Herstein's Theorem for $n = 2$, $n = 4$, and $n = 8$ -/

section HersteinTheorems

variable {R : Type*} [NonUnitalRing R]

private lemma ppow_two_h (x : R) : ppow x 2 = x * x := by
  simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]

/-- **Theorem (`Thm:sq`)**: Herstein's theorem for $n = 2$: if `[x^2 - x, y] = 0` for all
`x, y : R` in a non-unital ring `R`, then `R` is commutative. -/
theorem mul_comm_of_sq_sub_self_central (h : ∀ x y : R, ⁅x * x - x, y⁆ = 0) (x y : R) :
    x * y = y * x := by
  have hE : ∀ a b : R, ⁅evalZeroConst ((1 : Polynomial ℤ).comp (X ^ 2) * X ^ 2) a - a, b⁆ = 0 := by
    intro a b
    have hpoly : (1 : Polynomial ℤ).comp (X ^ 2) * X ^ 2 = (X : Polynomial ℤ) ^ 2 := by simp
    rw [hpoly, evalZeroConst_X_pow 2 (by norm_num) a,
      show ppow a (⟨2, by norm_num⟩ : ℕ+) = a * a from ppow_two_h a]
    exact h a b
  have h2 := two_nsmul_ad_eq_zero_of_evenPoly 1 hE
  have hsq : ad x y = ((ad x) ^ 2) y := by
    have h1 : ad (x * x) y = ad x y := by
      have hsub := congrArg (fun f : AddMonoid.End R ↦ f y) (ad_sub (x * x) x)
      exact sub_eq_zero.mp (hsub.symm.trans (h x y))
    have h2' := congrArg (fun f : AddMonoid.End R ↦ f y) (ad_pow_two_pow_eq h2 x 1)
    have hpp : ppow x (⟨2 ^ 1, Nat.two_pow_pos 1⟩ : ℕ+) = x * x := ppow_two_h x
    rw [hpp, h1] at h2'
    exact h2'.symm
  have h0 : ⁅x, y⁆ = 0 := lie_eq_zero_of_lie_lie_eq 1 hE hsq.symm
  exact sub_eq_zero.mp h0

/-- **Theorem (`Thm:fourth`)**: Herstein's theorem for $n = 4$: if `[x^4 - x, y] = 0` for all
`x, y : R` in a non-unital ring `R`, then `R` is commutative. -/
theorem mul_comm_of_fourth_sub_self_central
    (h : ∀ x y : R, ⁅ppow x 4 - x, y⁆ = 0) (x y : R) : x * y = y * x := by
  have h4eq : Eq (α := ℕ+) ⟨2 ^ 2, Nat.two_pow_pos 2⟩ 4 := PNat.eq (by change 2 ^ 2 = 4; decide)
  have h2_sum : ∀ a b : R, ⁅a * a + a, b⁆ = 0 := by
    intro a b
    have h' := lie_sum_two_pow_eq_zero 2 (by norm_num) (fun u v ↦ by
      rw [h4eq]; exact h u v) a b
    have hrange : ∑ i ∈ Finset.range 2, ppow a (⟨2 ^ i, Nat.two_pow_pos i⟩ : ℕ+) = a + a * a := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : ppow a (⟨2 ^ 0, Nat.two_pow_pos 0⟩ : ℕ+) = a := by
        change ppow a 1 = a; simp
      have h1 : ppow a (⟨2 ^ 1, Nat.two_pow_pos 1⟩ : ℕ+) = a * a := ppow_two_h a
      rw [h0, h1]
    rw [hrange, add_comm] at h'
    exact h'
  have hE : ∀ a b : R, ⁅evalZeroConst (X.comp (X ^ 2) * X ^ 2) a - a, b⁆ = 0 := by
    intro a b
    have hpoly : (X : Polynomial ℤ).comp (X ^ 2) * X ^ 2 = (X : Polynomial ℤ) ^ 4 := by
      rw [Polynomial.X_comp, ← pow_add]
    rw [hpoly, evalZeroConst_X_pow 4 (by norm_num) a]
    exact h a b
  have h2 := two_nsmul_ad_eq_zero_of_evenPoly X hE
  refine mul_comm_of_sq_sub_self_central (fun a b ↦ ?_) x y
  have hneg : ad (-a) = ad a := by
    have h0 : ad a + ad a = 0 := by rw [← two_nsmul]; exact h2 a
    rw [ad_neg]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hdiff : ad (a * a - a) = ad (a * a + a) := by
    rw [sub_eq_add_neg, ad_add, hneg, ad_add]
  exact (congrArg (fun f : AddMonoid.End R ↦ f b) hdiff).trans (h2_sum a b)

/-- **Theorem (`Thm:exp8`)**: Herstein's theorem for $n = 8$: if `[x^8 - x, y] = 0` for all
`x, y : R` in a non-unital ring `R`, then `R` is commutative. -/
theorem mul_comm_of_eighth_sub_self_central
    (h : ∀ x y : R, ⁅ppow x 8 - x, y⁆ = 0) (x y : R) : x * y = y * x := by
  have h2eq : Eq (α := ℕ+) ⟨2 ^ 1, Nat.two_pow_pos 1⟩ 2 := PNat.eq (by change 2 ^ 1 = 2; decide)
  have h4eq : Eq (α := ℕ+) ⟨2 ^ 2, Nat.two_pow_pos 2⟩ 4 := PNat.eq (by change 2 ^ 2 = 4; decide)
  have h8eq : Eq (α := ℕ+) ⟨2 ^ 3, Nat.two_pow_pos 3⟩ 8 := PNat.eq (by change 2 ^ 3 = 8; decide)
  -- Condition `(E)` holds with `q(t) = t^3` since `q(t^2) * t^2 = t^8`.
  have hE : ∀ a b : R,
      ⁅evalZeroConst ((X ^ 3 : Polynomial ℤ).comp (X ^ 2) * X ^ 2) a - a, b⁆ = 0 := by
    intro a b
    have hpoly : ((X ^ 3 : Polynomial ℤ).comp (X ^ 2) * X ^ 2) = (X : Polynomial ℤ) ^ 8 := by
      rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, ← pow_add]
    rw [hpoly, evalZeroConst_X_pow 8 (by norm_num) a]
    exact h a b
  have h2 : ∀ z : R, 2 • ad z = 0 := two_nsmul_ad_eq_zero_of_evenPoly (X ^ 3) hE
  have had_add_self : ∀ z : R, ad z + ad z = 0 := fun z ↦ by rw [← two_nsmul]; exact h2 z
  have hlie_comm : ∀ a b : R, ⁅a, b⁆ = ⁅b, a⁆ := lie_comm_of_two_nsmul_ad_eq_zero h2
  have h2_apply : ∀ a b : R, ⁅a, b⁆ + ⁅a, b⁆ = 0 := fun a b ↦
    congrArg (fun f : AddMonoid.End R ↦ f b) (had_add_self a)
  have hNL : ∀ a b : R, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0 := fun _ _ hy ↦
    lie_eq_zero_of_lie_lie_eq_zero (X ^ 3) hE hy
  have had_sq : ∀ z : R, ad (z * z) = (ad z) ^ 2 := fun z ↦ by
    have h1 := (ad_pow_two_pow_eq h2 z 1).symm
    have hpp : ppow z (⟨2 ^ 1, Nat.two_pow_pos 1⟩ : ℕ+) = z * z := by
      rw [h2eq, ppow_two_h]
    rw [hpp, pow_one] at h1
    exact h1
  -- By Lemma `Lem:equiv` with `n = 3`: `[z^4 + z^2 + z, w] = 0`, so `ad z^4 + ad z^2 + ad z = 0`.
  have hquartic : ∀ z : R, (ad z) ^ 4 + (ad z) ^ 2 + ad z = 0 := by
    intro z
    have hsum : ad (ppow z 4 + ppow z 2 + z) = 0 := by
      ext w
      have h' := lie_sum_two_pow_eq_zero 3 (by norm_num) (fun u v ↦ by
        rw [h8eq]; exact h u v) z w
      have hrange : ∑ i ∈ Finset.range 3, ppow z (⟨2 ^ i, Nat.two_pow_pos i⟩ : ℕ+) =
          ppow z 4 + ppow z 2 + z := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : ppow z (⟨2 ^ 0, Nat.two_pow_pos 0⟩ : ℕ+) = z := by change ppow z 1 = z; simp
        have h1 : ppow z (⟨2 ^ 1, Nat.two_pow_pos 1⟩ : ℕ+) = ppow z 2 := by rw [h2eq]
        have h2' : ppow z (⟨2 ^ 2, Nat.two_pow_pos 2⟩ : ℕ+) = ppow z 4 := by rw [h4eq]
        rw [h0, h1, h2']; abel
      rw [hrange] at h'
      exact h'
    rw [ad_add, ad_add] at hsum
    have h4 : ad (ppow z 4) = (ad z) ^ 4 := by
      have h1 := (ad_pow_two_pow_eq h2 z 2).symm
      have hpp : ppow z (⟨2 ^ 2, Nat.two_pow_pos 2⟩ : ℕ+) = ppow z 4 := by rw [h4eq]
      rw [hpp] at h1
      exact h1
    have h2' : ad (ppow z 2) = (ad z) ^ 2 := by
      rw [ppow_two_h z]; exact had_sq z
    rw [h4, h2'] at hsum
    exact hsum
  have had_pow4 : ∀ z : R, (ad z) ^ 4 = (ad z) ^ 2 + ad z := fun z ↦ by
    have hq := hquartic z
    have hneg2 : -((ad z) ^ 2 + ad z) = (ad z) ^ 2 + ad z := by
      have h2sq : (ad z) ^ 2 + (ad z) ^ 2 = 0 := by
        rw [← had_sq]; exact had_add_self (z * z)
      have hsum0 : ((ad z) ^ 2 + ad z) + ((ad z) ^ 2 + ad z) = 0 := by
        calc ((ad z) ^ 2 + ad z) + ((ad z) ^ 2 + ad z)
            = ((ad z) ^ 2 + (ad z) ^ 2) + (ad z + ad z) := by abel
          _ = 0 := by rw [h2sq, had_add_self z, add_zero]
      exact (eq_neg_of_add_eq_zero_left hsum0).symm
    calc (ad z) ^ 4 = -((ad z) ^ 2 + ad z) :=
          eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hq)
      _ = (ad z) ^ 2 + ad z := hneg2
  -- Helper: `ad (u + v) * ad v^3 (u) = ad (u + v) (v + ad u (v) + ad u^3 (v))`.
  have hmain_id : ∀ u v : R,
      (ad (u + v) * (ad v) ^ 3) u = ad (u + v) (v + ad u v + ((ad u) ^ 3) v) := by
    intro u v
    have h1 : ((ad u) ^ 2 + (ad v) ^ 2) ⁅u, v⁆ = ((ad (u + v)) ^ 3) v := by
      have had_uv_eq : (ad u) ^ 2 + ad ⁅u, v⁆ + (ad v) ^ 2 = (ad (u + v)) ^ 2 := by
        have hneg_vu : -(ad v * ad u) = ad v * ad u := by
          have h0 : ad v * ad u + ad v * ad u = 0 := by
            rw [← two_nsmul, ← smul_mul_assoc, h2 v, zero_mul]
          exact (eq_neg_of_add_eq_zero_left h0).symm
        rw [ad_lie, sub_eq_add_neg, hneg_vu, ad_add, sq, sq, sq, add_mul, mul_add, mul_add]
        abel
      have hzero : ad ⁅u, v⁆ ⁅u, v⁆ = 0 := ad_self ⁅u, v⁆
      have hstep : ((ad u) ^ 2 + (ad v) ^ 2) ⁅u, v⁆ = ((ad (u + v)) ^ 2) ⁅u, v⁆ := by
        have hsum := congrArg (fun f : AddMonoid.End R ↦ f ⁅u, v⁆) had_uv_eq
        change ((ad u) ^ 2) ⁅u, v⁆ + ad ⁅u, v⁆ ⁅u, v⁆ + ((ad v) ^ 2) ⁅u, v⁆ =
          ((ad (u + v)) ^ 2) ⁅u, v⁆ at hsum
        rw [hzero, add_zero] at hsum
        exact hsum
      have huv_eq : ⁅u, v⁆ = ⁅u + v, v⁆ := by
        change ad u v = ad (u + v) v
        rw [ad_add]
        change ⁅u, v⁆ = ⁅u, v⁆ + ⁅v, v⁆
        rw [lie_self_ring, add_zero]
      rw [hstep, huv_eq]
      change ((ad (u + v)) ^ 2) (ad (u + v) v) = ((ad (u + v)) ^ 3) v
      rw [pow_succ]
      rfl
    have h2_id : ad (u + v) (((ad u) ^ 2 + (ad v) ^ 2) ⁅u, v⁆) = ad (u + v) (v + ⁅u, v⁆) := by
      rw [h1]
      have h4step : ad (u + v) (((ad (u + v)) ^ 3) v) = ((ad (u + v)) ^ 4) v := by
        rw [pow_succ']; rfl
      rw [h4step, had_pow4 (u + v)]
      change ((ad (u + v)) ^ 2) v + ad (u + v) v = ad (u + v) (v + ⁅u, v⁆)
      have huv : ad (u + v) v = ⁅u, v⁆ := by
        rw [ad_add]
        change ⁅u, v⁆ + ⁅v, v⁆ = ⁅u, v⁆
        rw [lie_self_ring, add_zero]
      rw [sq]
      change ad (u + v) (ad (u + v) v) + ad (u + v) v = ad (u + v) (v + ⁅u, v⁆)
      rw [map_add, huv, add_comm]
    have hrearr : ad (u + v) (((ad v) ^ 2) ⁅u, v⁆) =
        ad (u + v) (v + ⁅u, v⁆ + ((ad u) ^ 2) ⁅u, v⁆) := by
      have h2_split : ad (u + v) (((ad u) ^ 2) ⁅u, v⁆) + ad (u + v) (((ad v) ^ 2) ⁅u, v⁆) =
          ad (u + v) (v + ⁅u, v⁆) := by
        have hadd_f : ((ad u) ^ 2 + (ad v) ^ 2) ⁅u, v⁆ =
            ((ad u) ^ 2) ⁅u, v⁆ + ((ad v) ^ 2) ⁅u, v⁆ := rfl
        rw [← map_add, ← hadd_f]
        exact h2_id
      have hadd_both := congrArg (fun z : R ↦ z + ad (u + v) (((ad u) ^ 2) ⁅u, v⁆)) h2_split
      have hcancel : ad (u + v) (((ad u) ^ 2) ⁅u, v⁆) + ad (u + v) (((ad u) ^ 2) ⁅u, v⁆) = 0 :=
        h2_apply (u + v) (((ad u) ^ 2) ⁅u, v⁆)
      rw [show ad (u + v) (((ad u) ^ 2) ⁅u, v⁆) + ad (u + v) (((ad v) ^ 2) ⁅u, v⁆) +
            ad (u + v) (((ad u) ^ 2) ⁅u, v⁆) =
          ad (u + v) (((ad v) ^ 2) ⁅u, v⁆) +
            (ad (u + v) (((ad u) ^ 2) ⁅u, v⁆) + ad (u + v) (((ad u) ^ 2) ⁅u, v⁆)) by abel,
        hcancel, add_zero, ← map_add] at hadd_both
      exact hadd_both
    have hlhs : (ad (u + v) * (ad v) ^ 3) u = ad (u + v) (((ad v) ^ 2) ⁅u, v⁆) := by
      change ad (u + v) (((ad v) ^ 3) u) = ad (u + v) (((ad v) ^ 2) ⁅u, v⁆)
      rw [pow_succ]
      change ad (u + v) (((ad v) ^ 2) (ad v u)) = ad (u + v) (((ad v) ^ 2) ⁅u, v⁆)
      rw [show ad v u = ⁅u, v⁆ from hlie_comm v u]
    have hrhs : ((ad u) ^ 2) ⁅u, v⁆ = ((ad u) ^ 3) v := by
      rw [pow_succ]; rfl
    rw [hlhs, hrearr, hrhs]; rfl
  -- Equation `(Eqn:exp8-1)`: replace `v` by `⁅u, v⁆`:
  have hexp8_1 : ∀ u v : R, ⁅u + ⁅u, v⁆, ((ad ⁅u, v⁆) ^ 3) u⁆ = 0 := by
    intro u v
    have hinst := hmain_id u ⁅u, v⁆
    have hrhs0 : ⁅u, v⁆ + ad u ⁅u, v⁆ + ((ad u) ^ 3) ⁅u, v⁆ = 0 := by
      have hsum : ad u v + ((ad u) ^ 2) v + ((ad u) ^ 4) v = 0 := by
        have := congrArg (fun f : AddMonoid.End R ↦ f v) (hquartic u)
        change ((ad u) ^ 4) v + ((ad u) ^ 2) v + ad u v = 0 at this
        calc ad u v + ((ad u) ^ 2) v + ((ad u) ^ 4) v
            = ((ad u) ^ 4) v + ((ad u) ^ 2) v + ad u v := by abel
          _ = 0 := this
      have h2v : ad u ⁅u, v⁆ = ((ad u) ^ 2) v := by rw [sq]; rfl
      have h4v : ((ad u) ^ 3) ⁅u, v⁆ = ((ad u) ^ 4) v := by rw [pow_succ]; rfl
      rw [h2v, h4v]
      exact hsum
    change (ad (u + ⁅u, v⁆) * (ad ⁅u, v⁆) ^ 3) u = 0
    rw [hinst, hrhs0, map_zero]
  -- Now specialize to `u = ⁅x * x, y * y + y⁆` and `v = y * y + y`.
  set u : R := ⁅x * x, y * y + y⁆
  set v : R := y * y + y
  have huv_eq : ⁅u, v⁆ = ⁅x * x, y⁆ := by
    have h1 : ⁅u, v⁆ = ((ad v) ^ 2) (x * x) := by
      rw [sq]
      change ⁅⁅x * x, v⁆, v⁆ = ⁅v, ⁅v, x * x⁆⁆
      rw [hlie_comm ⁅x * x, v⁆ v, hlie_comm (x * x) v]
    have h2' : (ad v) ^ 2 = ad y := by
      have hv_ad : ad v = (ad y) ^ 2 + ad y := by
        simp only [v, ad_add, had_sq y]
      rw [hv_ad, sq, add_mul, mul_add, mul_add]
      have hcomm_y : (ad y) ^ 2 * ad y = ad y * (ad y) ^ 2 := by
        rw [← pow_succ, ← pow_succ']
      have hcross : (ad y) ^ 2 * ad y + ad y * (ad y) ^ 2 = 0 := by
        rw [hcomm_y, ← two_nsmul, pow_succ', ← smul_mul_assoc, h2 y, zero_mul]
      have h42 : (ad y) ^ 2 * (ad y) ^ 2 = (ad y) ^ 4 := by rw [← pow_add]
      have h22 : ad y * ad y = (ad y) ^ 2 := (sq (ad y)).symm
      calc (ad y) ^ 2 * (ad y) ^ 2 + (ad y) ^ 2 * ad y + (ad y * (ad y) ^ 2 + ad y * ad y)
          = (ad y) ^ 4 + ((ad y) ^ 2 * ad y + ad y * (ad y) ^ 2) + (ad y) ^ 2 := by
              rw [h42, h22]; abel
        _ = (ad y) ^ 4 + (ad y) ^ 2 := by rw [hcross, add_zero]
        _ = ((ad y) ^ 2 + ad y) + (ad y) ^ 2 := by rw [had_pow4 y]
        _ = ((ad y) ^ 2 + (ad y) ^ 2) + ad y := by abel
        _ = ad y := by
            rw [← had_sq y, had_add_self (y * y), zero_add]
    rw [h1, h2', ad_apply, hlie_comm]
  have hu_add_uv : u + ⁅u, v⁆ = ⁅x * x, y * y⁆ := by
    rw [huv_eq]
    have hu_split : u = ⁅x * x, y * y⁆ + ⁅x * x, y⁆ := by
      simpa only [u, ad_apply] using map_add (ad (x * x)) (y * y) y
    rw [hu_split, add_assoc, h2_apply (x * x) y, add_zero]
  -- Equation `(Eqn:exp8-2)`:
  have hexp8_2 : ⁅⁅x * x, y * y⁆, ((ad ⁅x * x, y⁆) ^ 3) u⁆ = 0 := by
    have h0 := hexp8_1 u v
    rw [hu_add_uv, huv_eq] at h0
    exact h0
  -- Simplify `((ad ⁅x * x, y⁆) ^ 3) u = ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆ + ⁅x * x, y * y⁆`:
  have hxy2 : ⁅x * x, y * y⁆ = ((ad y) ^ 2) (x * x) := by
    rw [← had_sq y, ad_apply, hlie_comm]
  have hxy2_step : ((ad y) ^ 2) (x * x) = ⁅⁅x * x, y⁆, y⁆ := by
    rw [sq]
    change ⁅y, ⁅y, x * x⁆⁆ = ⁅⁅x * x, y⁆, y⁆
    rw [hlie_comm y ⁅y, x * x⁆, hlie_comm y (x * x)]
  have hcube_simp : ((ad ⁅x * x, y⁆) ^ 3) u = ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆ + ⁅x * x, y * y⁆ := by
    set w : R := ⁅x * x, y⁆
    have hu_split : u = ⁅x * x, y * y⁆ + w := by
      simpa only [u, w, ad_apply] using map_add (ad (x * x)) (y * y) y
    have hstep1 : ((ad w) ^ 3) u = ((ad w) ^ 3) ⁅x * x, y * y⁆ := by
      rw [hu_split, map_add]
      have hw0 : ((ad w) ^ 3) w = 0 := by
        rw [pow_succ]
        change ((ad w) ^ 2) (ad w w) = 0
        rw [ad_self, map_zero]
      rw [hw0, add_zero]
    have hstep2 : ((ad w) ^ 3) ⁅x * x, y * y⁆ = ((ad w) ^ 4) y := by
      rw [hxy2, hxy2_step]
      change ((ad w) ^ 3) (ad w y) = ((ad w) ^ 4) y
      rw [pow_succ]; rfl
    have hstep3 : ((ad w) ^ 4) y = ((ad w) ^ 2) y + ad w y := by
      rw [had_pow4 w]; rfl
    have hwy : ad w y = ⁅x * x, y * y⁆ := by
      change ⁅⁅x * x, y⁆, y⁆ = ⁅x * x, y * y⁆
      rw [hxy2, hxy2_step]
    have hstep4 : ((ad w) ^ 2) y = ⁅w, ⁅x * x, y * y⁆⁆ := by
      rw [sq]
      change ad w (ad w y) = ⁅w, ⁅x * x, y * y⁆⁆
      rw [hwy]; rfl
    rw [hstep1, hstep2, hstep3, hstep4, hwy]
  -- Plug into `hexp8_2` to obtain `ad ⁅x^2, y^2⁆^2 (⁅x^2, y⁆) = 0`:
  have hfinal1 : ⁅⁅x * x, y * y⁆, ⁅⁅x * x, y * y⁆, ⁅x * x, y⁆⁆⁆ = 0 := by
    rw [hcube_simp] at hexp8_2
    have hmap : ⁅⁅x * x, y * y⁆, ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆ + ⁅x * x, y * y⁆⁆ =
        ⁅⁅x * x, y * y⁆, ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆⁆ := by
      have := map_add (ad ⁅x * x, y * y⁆) ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆ ⁅x * x, y * y⁆
      change ⁅⁅x * x, y * y⁆, ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆ + ⁅x * x, y * y⁆⁆ =
        ⁅⁅x * x, y * y⁆, ⁅⁅x * x, y⁆, ⁅x * x, y * y⁆⁆⁆ + ⁅⁅x * x, y * y⁆, ⁅x * x, y * y⁆⁆ at this
      rw [this, lie_self_ring, add_zero]
    rw [hmap, hlie_comm ⁅x * x, y⁆ ⁅x * x, y * y⁆] at hexp8_2
    exact hexp8_2
  -- Four applications of Lemma `Lem:NL`:
  have hfinal2 : ⁅⁅x * x, y * y⁆, ⁅x * x, y⁆⁆ = 0 := hNL _ _ hfinal1
  have hfinal3 : ⁅⁅x * x, y⁆, ⁅⁅x * x, y⁆, y⁆⁆ = 0 := by
    rw [← hxy2_step, ← hxy2, hlie_comm ⁅x * x, y⁆ ⁅x * x, y * y⁆]
    exact hfinal2
  have hfinal4 : ⁅⁅x * x, y⁆, y⁆ = 0 := hNL _ _ hfinal3
  have hfinal5 : ⁅y, ⁅y, x * x⁆⁆ = 0 := by
    rw [hlie_comm y (x * x), hlie_comm y ⁅x * x, y⁆]
    exact hfinal4
  have hfinal6 : ⁅y, x * x⁆ = 0 := hNL _ _ hfinal5
  have hfinal7 : ⁅x, ⁅x, y⁆⁆ = 0 := by
    have hsq_x := congrArg (fun f : AddMonoid.End R ↦ f y) (had_sq x)
    change ⁅x * x, y⁆ = ⁅x, ⁅x, y⁆⁆ at hsq_x
    rw [← hsq_x, hlie_comm (x * x) y]
    exact hfinal6
  have hfinal8 : ⁅x, y⁆ = 0 := hNL _ _ hfinal7
  exact sub_eq_zero.mp hfinal8

end HersteinTheorems

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- The ring `ℤ/4ℤ` satisfies Herstein's condition `[x^n - x, y] = 0` for `n = 2, 4, 8`
(being commutative) while failing to be `8`-potent (since `2^8 = 0 ≠ 2` in `ZMod 4`), witnessing
that Section 3's Herstein hypotheses strictly generalize `n`-potency. -/
theorem witness_herstein_not_npotent :
    Nontrivial (ZMod 4) ∧
      (∀ x y : ZMod 4, ⁅x * x - x, y⁆ = 0) ∧
      (∀ x y : ZMod 4, ⁅ppow x 4 - x, y⁆ = 0) ∧
      (∀ x y : ZMod 4, ⁅ppow x 8 - x, y⁆ = 0) ∧
      ¬ IsNPotent (ZMod 4) 8 := by
  refine ⟨⟨0, 1, by decide⟩,
    fun x y ↦ by simp [Ring.lie_def, mul_comm],
    fun x y ↦ by simp [Ring.lie_def, mul_comm],
    fun x y ↦ by simp [Ring.lie_def, mul_comm],
    fun h ↦ ?_⟩
  have h2 := h.ppow_eq (2 : ZMod 4)
  rw [ppow_eq_pow] at h2
  change (2 : ZMod 4) ^ (8 : ℕ) = 2 at h2
  have hzero : (2 : ZMod 4) ^ (8 : ℕ) = 0 := by decide
  rw [hzero] at h2
  exact (by decide : (0 : ZMod 4) ≠ 2) h2

/-- The finite-support direct sum inside `ℕ → ZMod 4` is a genuinely non-unital, nontrivial
ring satisfying Herstein's condition `[x^8 - x, y] = 0` while failing to be `8`-potent,
witnessing that Section 3 applies strictly beyond unital rings and beyond `n`-potent rings. -/
theorem witness_nonUnital_herstein :
    ∃ (S : NonUnitalSubring (ℕ → ZMod 4)),
      Nontrivial S ∧
      (¬ ∃ e : S, ∀ x : S, e * x = x) ∧
      (∀ x y : S, ⁅ppow x 8 - x, y⁆ = 0) ∧
      ¬ IsNPotent S 8 := by
  let S : NonUnitalSubring (ℕ → ZMod 4) :=
    { carrier := { f | Set.Finite (Function.support f) }
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ (hf.union hg).subset (Function.support_add f g)
      neg_mem' := fun {f} hf ↦ by simpa [Function.support_neg] using hf
      mul_mem' := fun {f g} hf _ ↦ hf.subset (fun n hn ↦ by
        simp only [Function.mem_support, Pi.mul_apply, ne_eq] at hn ⊢
        intro h0; exact hn (by rw [h0, zero_mul])) }
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, by simp [S]⟩, ⟨fun n ↦ if n = 0 then 1 else 0,
      (Set.finite_singleton 0).subset
        (fun n hn ↦ by by_contra hne; exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hne))⟩, ?_⟩
    intro h
    have h0 := congrArg (fun u ↦ u.1 0) h
    change (0 : ZMod 4) = 1 at h0
    exact (by decide : (0 : ZMod 4) ≠ 1) h0
  · rintro ⟨e, he⟩
    obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff e.2).nonempty
    simp only [Set.mem_sdiff, Set.mem_univ, Function.mem_support, ne_eq, not_not, true_and] at hn
    let δ : S := ⟨fun k ↦ if k = n then (1 : ZMod 4) else 0,
      (Set.finite_singleton n).subset
        (fun k hk ↦ by by_contra hne; exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hne))⟩
    have hmul := congrArg (fun u : S ↦ u.1 n) (he δ)
    change e.1 n * (if n = n then (1 : ZMod 4) else 0) = (if n = n then (1 : ZMod 4) else 0) at hmul
    rw [hn, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hmul
    exact (by decide : (0 : ZMod 4) * 1 ≠ 1) hmul
  · intro x y
    have hcomm : (ppow x 8 - x) * y = y * (ppow x 8 - x) := by
      ext n
      change (ppow x 8 - x).1 n * y.1 n = y.1 n * (ppow x 8 - x).1 n
      exact mul_comm _ _
    exact sub_eq_zero.mpr hcomm
  · intro h
    let x₂ : S := ⟨fun k ↦ if k = 0 then (2 : ZMod 4) else 0,
      (Set.finite_singleton 0).subset
        (fun k hk ↦ by by_contra hne; exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hne))⟩
    have hx := congrArg (fun u : S ↦ u.1 0) (h.ppow_eq x₂)
    have h2 : ppow x₂ 2 = x₂ * x₂ := by
      simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]
    have h4 : ppow x₂ 4 = ppow x₂ 2 * ppow x₂ 2 := by
      rw [show (4 : ℕ+) = 2 + 2 from rfl, ppow_add]
    have h8 : ppow x₂ 8 = ppow x₂ 4 * ppow x₂ 4 := by
      rw [show (8 : ℕ+) = 4 + 4 from rfl, ppow_add]
    rw [h8, h4, h2] at hx
    change ((x₂.1 0 * x₂.1 0) * (x₂.1 0 * x₂.1 0)) *
      ((x₂.1 0 * x₂.1 0) * (x₂.1 0 * x₂.1 0)) = x₂.1 0 at hx
    have hx0 : x₂.1 0 = 2 := rfl
    rw [hx0] at hx
    exact (by decide : ((2 : ZMod 4) * 2 * (2 * 2)) * (2 * 2 * (2 * 2)) ≠ 2) hx

end Witnesses

end Papers.arxiv_2601_12599
