module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Geometry.Polygon.Pick
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Polynomial Period Theory and Square/Rectangle Ehrhart Examples

This module formalizes the period theory of `n ↦ gcd(a, b * n)` and sums of quasi-polynomials,
together with the Pick-based Ehrhart polynomial and $h^*$-polynomial of the unit square and the
period-`2` Ehrhart quasi-polynomial of the half-height rectangle from Aldrich, Gulbrandsen, and
Keddy (`arXiv:2610.20899`), proved under standard Lean axioms.

## Main declarations

- **Periodic GCDs and quasi-polynomial periods**:
  - `Papers.arxiv_2610_20899.gcd_mul_periodic`,
    `Papers.arxiv_2610_20899.dvd_of_gcd_mul_periodic`,
    `Papers.arxiv_2610_20899.minEventualQuasiPeriod_gcd_mul`: exact period `a` for
    `n ↦ gcd(a, b * n)` when `a.Coprime b`.
  - `Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_sum_periodic_mul_pow`,
    `Papers.arxiv_2610_20899.minEventualQuasiPeriod_sum_periodic_mul_pow`: exact period
    `Finset.univ.lcm p` for `∑ i, c i n * n ^ i` with minimally `p i`-periodic coefficients `c i`.
  - `Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_sum_quasi`,
    `Papers.arxiv_2610_20899.minEventualQuasiPeriod_dvd_lcm_sum_quasi`,
    `Papers.arxiv_2610_20899.minEventualQuasiPeriod_sum_quasi_strict_dvd`: `Finset.univ.lcm P`
    is a period of `∑ j, Q j`, so its minimal eventual quasi-period divides `Finset.univ.lcm P`
    (and can strictly divide it when oscillating terms cancel).
- **Unit square and half-height rectangle examples**:
  - `Papers.arxiv_2610_20899.unitSquareSet`,
    `Papers.arxiv_2610_20899.unitSquareSet_def`,
    `Papers.arxiv_2610_20899.mem_unitSquareSet_iff`,
    `Papers.arxiv_2610_20899.ehrCount_unitSquareSet`,
    `Papers.arxiv_2610_20899.hasEhrhartRationalSeries_unitSquareSet`,
    `Papers.arxiv_2610_20899.hStarPoly_unitSquareSet`.
  - `Papers.arxiv_2610_20899.halfHeightRectSet`,
    `Papers.arxiv_2610_20899.halfHeightRectSet_def`,
    `Papers.arxiv_2610_20899.mem_halfHeightRectSet_iff`,
    `Papers.arxiv_2610_20899.ehrCount_halfHeightRectSet`,
    `Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_ehrCount_halfHeightRectSet`,
    `Papers.arxiv_2610_20899.minEventualQuasiPeriod_ehrCount_halfHeightRectSet`.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), Subsection
`Quasi-Polynomials and Ehrhart Theory` (`L458-485`), including `\label{example:quasi polynomial}`
(`L473-483`).

## Formalization Notes

- In `L470`, the second sentence states that the period of a sum `Q₁(t) + ⋯ + Qₖ(t)` of
  quasi-polynomials of periods `P₁, …, Pₖ` equals `\mathrm{lcm}(P₁, …, Pₖ)`. Because same-degree
  oscillating terms across summands can cancel, the minimal period can strictly divide
  `\mathrm{lcm}(P₁, …, Pₖ)` (witnessed by
  `Papers.arxiv_2610_20899.minEventualQuasiPeriod_sum_quasi_strict_dvd`); the sharp general
  statement is that `\mathrm{lcm}(P₁, …, Pₖ)` is a quasi-period of the sum and the minimal period
  divides `\mathrm{lcm}(P₁, …, Pₖ)`
  (`Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_sum_quasi`,
  `Papers.arxiv_2610_20899.minEventualQuasiPeriod_dvd_lcm_sum_quasi`).
-/

public section

namespace Papers.arxiv_2610_20899

open Set MeasureTheory EuclideanGeometry AlgebraicGeometry LatticePolytope
open scoped Pointwise Polynomial

/-! ### Section 1: Periods of `gcd(a, b * n)` and Quasi-Polynomials -/

/-- `n ↦ Nat.gcd a (b * n)` is periodic with period `a`. -/
theorem gcd_mul_periodic (a b : ℕ) : Function.Periodic (fun n : ℕ ↦ Nat.gcd a (b * n)) a := by
  intro n
  dsimp only
  rw [mul_add, Nat.gcd_add_mul_right_right]

/-- When `0 < a` and `a.Coprime b`, any period `r` of `n ↦ Nat.gcd a (b * n)` is a multiple of
`a`. -/
theorem dvd_of_gcd_mul_periodic {a b r : ℕ} (ha : 0 < a) (hcop : a.Coprime b)
    (hr : Function.Periodic (fun n : ℕ ↦ Nat.gcd a (b * n)) r) : a ∣ r := by
  have h0 := hr 0
  dsimp only at h0
  rw [zero_add, mul_zero, Nat.gcd_zero_right, mul_comm b r,
    hcop.symm.gcd_mul_right_cancel_right] at h0
  have hmul : a * a ∣ a * r := by
    rw [← h0]
    exact mul_dvd_mul_left (Nat.gcd a r) (Nat.gcd_dvd_right a r)
  exact Nat.dvd_of_mul_dvd_mul_left ha hmul

/-- For `0 < a` and `a.Coprime b`, `n ↦ (Nat.gcd a (b * n) : ℚ)` is quasi-polynomial of period `a`
and has minimal eventual quasi-period `a`. -/
theorem minEventualQuasiPeriod_gcd_mul {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    IsQuasiPolynomialOfPeriod ℚ a (fun n : ℕ ↦ (Nat.gcd a (b * n) : ℚ)) ∧
      minEventualQuasiPeriod ℚ (fun n : ℕ ↦ (Nat.gcd a (b * n) : ℚ)) = a := by
  let f : ℕ → ℚ := fun n ↦ (Nat.gcd a (b * n) : ℚ)
  have hf_per : Function.Periodic (fun n : ℕ ↦ Nat.gcd a (b * n)) a := gcd_mul_periodic a b
  let P : Fin a → ℚ[X] := fun r ↦ Polynomial.C (Nat.gcd a (b * r.val) : ℚ)
  have hq : IsQuasiPolynomialOfPeriod ℚ a f :=
    ⟨ha, P, fun n ↦ by simp [f, P, hf_per.map_mod_nat n]⟩
  refine ⟨hq, ?_⟩
  set T := minEventualQuasiPeriod ℚ f
  have hT_pos : 0 < T := minEventualQuasiPeriod_pos hq.eventually.eventuallyIsQuasiPolynomial
  have hT_dvd : T ∣ a := minEventualQuasiPeriod_dvd_of_period hq.eventually
  obtain ⟨_, N, Q, hQ⟩ := minEventualQuasiPeriod_spec hq.eventually.eventuallyIsQuasiPolynomial
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := N)
    (f := f) ha P (fun r : Fin a ↦ Q ⟨r.val % T, Nat.mod_lt _ hT_pos⟩)
    (fun n _ ↦ by simp [f, P, hf_per.map_mod_nat n])
    (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hT_dvd] using hQ n hn)
  have hr_per : Function.Periodic (fun n : ℕ ↦ Nat.gcd a (b * n)) T := fun n ↦ by
    let r₁ : Fin a := ⟨n % a, Nat.mod_lt n ha⟩
    let r₂ : Fin a := ⟨(n + T) % a, Nat.mod_lt (n + T) ha⟩
    have hmod : r₁.val % T = r₂.val % T := by
      dsimp only [r₁, r₂]
      rw [Nat.mod_mod_of_dvd n hT_dvd, Nat.mod_mod_of_dvd (n + T) hT_dvd, Nat.add_mod_right]
    have hQeq : Q ⟨r₁.val % T, Nat.mod_lt _ hT_pos⟩ = Q ⟨r₂.val % T, Nat.mod_lt _ hT_pos⟩ := by
      congr 1; exact Fin.ext hmod
    have hPeq := congrArg (Polynomial.eval (0 : ℚ))
      ((congrFun heq r₁).trans (hQeq.trans (congrFun heq r₂).symm))
    simp only [P, Polynomial.eval_C] at hPeq
    have hnat : Nat.gcd a (b * (n % a)) = Nat.gcd a (b * ((n + T) % a)) :=
      Nat.cast_injective (R := ℚ) hPeq
    rw [hf_per.map_mod_nat n, hf_per.map_mod_nat (n + T)] at hnat
    exact hnat.symm
  exact Nat.dvd_antisymm hT_dvd (dvd_of_gcd_mul_periodic ha hcop hr_per)

/-- A sum `∑ i : Fin (d + 1), c i n * (n : ℚ) ^ i.val` whose coefficients `c i` are periodic with
positive periods `p i` is a quasi-polynomial of period `Finset.univ.lcm p`. -/
theorem isQuasiPolynomialOfPeriod_sum_periodic_mul_pow {d : ℕ} {c : Fin (d + 1) → ℕ → ℚ}
    {p : Fin (d + 1) → ℕ} (hp : ∀ i, 0 < p i ∧ Function.Periodic (c i) (p i)) :
    IsQuasiPolynomialOfPeriod ℚ (Finset.univ.lcm p)
      (fun n : ℕ ↦ ∑ i : Fin (d + 1), c i n * (n : ℚ) ^ i.val) := by
  have hL : 0 < Finset.univ.lcm p := Nat.pos_of_ne_zero <|
    Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hp i).1.ne'
  refine ⟨hL, fun r ↦ ∑ i : Fin (d + 1), Polynomial.C (c i r.val) * Polynomial.X ^ i.val,
    fun n ↦ ?_⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdvd : p i ∣ Finset.univ.lcm p := Finset.dvd_lcm (Finset.mem_univ i)
  have hci : c i (n % Finset.univ.lcm p) = c i n := by
    rw [← (hp i).2.map_mod_nat (n % Finset.univ.lcm p), Nat.mod_mod_of_dvd n hdvd,
      (hp i).2.map_mod_nat n]
  rw [hci]

/-- If the coefficients `c i` of `q(n) = ∑ i : Fin (d + 1), c i n * (n : ℚ) ^ i.val` have minimal
positive periods `p i`, then `minEventualQuasiPeriod ℚ q = Finset.univ.lcm p`. -/
theorem minEventualQuasiPeriod_sum_periodic_mul_pow {d : ℕ} {c : Fin (d + 1) → ℕ → ℚ}
    {p : Fin (d + 1) → ℕ} (hp : ∀ i, 0 < p i ∧ Function.Periodic (c i) (p i))
    (hmin : ∀ i r, 0 < r → Function.Periodic (c i) r → p i ∣ r) :
    minEventualQuasiPeriod ℚ (fun n : ℕ ↦ ∑ i : Fin (d + 1), c i n * (n : ℚ) ^ i.val) =
      Finset.univ.lcm p := by
  set L := Finset.univ.lcm p
  set q : ℕ → ℚ := fun n ↦ ∑ i : Fin (d + 1), c i n * (n : ℚ) ^ i.val
  have hqL : IsQuasiPolynomialOfPeriod ℚ L q := isQuasiPolynomialOfPeriod_sum_periodic_mul_pow hp
  have hL_pos : 0 < L := hqL.pos
  set T := minEventualQuasiPeriod ℚ q
  have hT_pos : 0 < T := minEventualQuasiPeriod_pos hqL.eventually.eventuallyIsQuasiPolynomial
  have hT_dvd : T ∣ L := minEventualQuasiPeriod_dvd_of_period hqL.eventually
  obtain ⟨_, N, Q, hQ⟩ := minEventualQuasiPeriod_spec hqL.eventually.eventuallyIsQuasiPolynomial
  let P : Fin L → ℚ[X] :=
    fun r ↦ ∑ i : Fin (d + 1), Polynomial.C (c i r.val) * Polynomial.X ^ i.val
  have hP_eval : ∀ n : ℕ, q n = (P ⟨n % L, Nat.mod_lt n hL_pos⟩).eval (n : ℚ) := fun n ↦ by
    simp only [q, P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdvd : p i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    rw [← (hp i).2.map_mod_nat (n % L), Nat.mod_mod_of_dvd n hdvd, (hp i).2.map_mod_nat n]
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := N) hL_pos
    P (fun r : Fin L ↦ Q ⟨r.val % T, Nat.mod_lt _ hT_pos⟩) (fun n _ ↦ hP_eval n)
    (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hT_dvd] using hQ n hn)
  have hc_per : ∀ i : Fin (d + 1), Function.Periodic (c i) T := fun i n ↦ by
    let r₁ : Fin L := ⟨n % L, Nat.mod_lt n hL_pos⟩
    let r₂ : Fin L := ⟨(n + T) % L, Nat.mod_lt (n + T) hL_pos⟩
    have hmod : r₁.val % T = r₂.val % T := by
      dsimp only [r₁, r₂]
      rw [Nat.mod_mod_of_dvd n hT_dvd, Nat.mod_mod_of_dvd (n + T) hT_dvd, Nat.add_mod_right]
    have hQeq : Q ⟨r₁.val % T, Nat.mod_lt _ hT_pos⟩ = Q ⟨r₂.val % T, Nat.mod_lt _ hT_pos⟩ := by
      congr 1; exact Fin.ext hmod
    have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff i.val)
      ((congrFun heq r₁).trans (hQeq.trans (congrFun heq r₂).symm))
    have hPcoeff : ∀ r : Fin L, (P r).coeff i.val = c i r.val := fun r ↦ by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hPcoeff r₁, hPcoeff r₂] at hcoeff
    have hdvd : p i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    have h1 : c i (n % L) = c i n := by
      rw [← (hp i).2.map_mod_nat (n % L), Nat.mod_mod_of_dvd n hdvd, (hp i).2.map_mod_nat n]
    have h2 : c i ((n + T) % L) = c i (n + T) := by
      rw [← (hp i).2.map_mod_nat ((n + T) % L), Nat.mod_mod_of_dvd (n + T) hdvd,
        (hp i).2.map_mod_nat (n + T)]
    dsimp only [r₁, r₂] at hcoeff
    rw [h1, h2] at hcoeff
    exact hcoeff.symm
  exact Nat.dvd_antisymm hT_dvd (Finset.lcm_dvd fun i _ ↦ hmin i T hT_pos (hc_per i))

/-- A finite sum of quasi-polynomials `Q j` of periods `P j` is a quasi-polynomial of period
`Finset.univ.lcm P`. -/
theorem isQuasiPolynomialOfPeriod_sum_quasi {k : ℕ} {Q : Fin k → ℕ → ℚ} {P : Fin k → ℕ}
    (hQ : ∀ j, IsQuasiPolynomialOfPeriod ℚ (P j) (Q j)) :
    IsQuasiPolynomialOfPeriod ℚ (Finset.univ.lcm P) (fun n : ℕ ↦ ∑ j : Fin k, Q j n) := by
  have hL : 0 < Finset.univ.lcm P := Nat.pos_of_ne_zero <|
    Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hQ j).pos.ne'
  have hsum : ∀ s : Finset (Fin k),
      IsQuasiPolynomialOfPeriod ℚ (Finset.univ.lcm P) (fun n : ℕ ↦ ∑ j ∈ s, Q j n) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simpa using (isQuasiPolynomialOfPeriod_const (R := ℚ) 0).of_dvd (one_dvd _) hL
    | insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact ((hQ a).of_dvd (Finset.dvd_lcm (Finset.mem_univ a)) hL).add ih
  exact hsum Finset.univ

/-- The minimal eventual quasi-period of a finite sum `∑ j, Q j` divides `Finset.univ.lcm P`. -/
theorem minEventualQuasiPeriod_dvd_lcm_sum_quasi {k : ℕ} {Q : Fin k → ℕ → ℚ} {P : Fin k → ℕ}
    (hQ : ∀ j, IsQuasiPolynomialOfPeriod ℚ (P j) (Q j)) :
    minEventualQuasiPeriod ℚ (fun n : ℕ ↦ ∑ j : Fin k, Q j n) ∣ Finset.univ.lcm P := by
  exact minEventualQuasiPeriod_dvd_of_period (isQuasiPolynomialOfPeriod_sum_quasi hQ).eventually

private lemma minEventualQuasiPeriod_two_of_const_ne {f : ℕ → ℚ} (c₀ c₁ : ℚ) (hc : c₀ ≠ c₁)
    (hf : ∀ n : ℕ, f n = if n % 2 = 0 then c₀ else c₁) :
    IsQuasiPolynomialOfPeriod ℚ 2 f ∧ minEventualQuasiPeriod ℚ f = 2 := by
  let P : Fin 2 → ℚ[X] := ![Polynomial.C c₀, Polynomial.C c₁]
  have hP : ∀ n : ℕ, f n = (P ⟨n % 2, Nat.mod_lt n (by norm_num)⟩).eval (n : ℚ) := fun n ↦ by
    rw [hf n]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [P, h]
  have hper : IsQuasiPolynomialOfPeriod ℚ 2 f := ⟨by norm_num, P, hP⟩
  refine ⟨hper, ?_⟩
  have hdvd : minEventualQuasiPeriod ℚ f ∣ 2 :=
    minEventualQuasiPeriod_dvd_of_period hper.eventually
  have hpos : 0 < minEventualQuasiPeriod ℚ f :=
    minEventualQuasiPeriod_pos hper.eventually.eventuallyIsQuasiPolynomial
  by_contra hne
  have h1 : minEventualQuasiPeriod ℚ f = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd; omega
  obtain ⟨_, N, R, hR⟩ := minEventualQuasiPeriod_spec hper.eventually.eventuallyIsQuasiPolynomial
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := N)
    (f := f) (by norm_num) P (fun _ : Fin 2 ↦ R ⟨0, by rw [h1]; norm_num⟩)
    (fun n _ ↦ hP n)
    (fun n hn ↦ by rw [hR n hn]; congr 2; exact Fin.ext (by simp [h1, Nat.mod_one]))
  have h01 := congrArg (Polynomial.eval (0 : ℚ))
    ((congrFun heq ⟨0, by norm_num⟩).trans (congrFun heq ⟨1, by norm_num⟩).symm)
  exact hc (by simpa [P] using h01)

/-- The minimal eventual quasi-period of a sum of quasi-polynomials can strictly divide the `lcm`
of the summands' minimal periods: `Q 0 n = n % 2` and `Q 1 n = (n + 1) % 2` both have minimal
period `2`, whereas their constant sum `1` has minimal period `1 ≠ 2`. -/
theorem minEventualQuasiPeriod_sum_quasi_strict_dvd :
    ∃ (Q : Fin 2 → ℕ → ℚ) (P : Fin 2 → ℕ),
      (∀ j, IsQuasiPolynomialOfPeriod ℚ (P j) (Q j) ∧ minEventualQuasiPeriod ℚ (Q j) = P j) ∧
        minEventualQuasiPeriod ℚ (fun n : ℕ ↦ ∑ j : Fin 2, Q j n) ≠ Finset.univ.lcm P := by
  let Q : Fin 2 → ℕ → ℚ := ![fun n ↦ ((n % 2 : ℕ) : ℚ), fun n ↦ (((n + 1) % 2 : ℕ) : ℚ)]
  let P : Fin 2 → ℕ := ![2, 2]
  have hQ0 := minEventualQuasiPeriod_two_of_const_ne (f := Q 0) 0 1 (by norm_num) fun n ↦ by
    dsimp [Q]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hQ1 := minEventualQuasiPeriod_two_of_const_ne (f := Q 1) 1 0 (by norm_num) fun n ↦ by
    dsimp [Q]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  have hsum : (fun n : ℕ ↦ ∑ j : Fin 2, Q j n) = fun _ : ℕ ↦ (1 : ℚ) := funext fun n ↦ by
    rw [Fin.sum_univ_two]
    dsimp [Q]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  have hper1 : IsQuasiPolynomialOfPeriod ℚ 1 (fun _ : ℕ ↦ (1 : ℚ)) :=
    isQuasiPolynomialOfPeriod_const 1
  have hmin_sum : minEventualQuasiPeriod ℚ (fun n : ℕ ↦ ∑ j : Fin 2, Q j n) = 1 := by
    rw [hsum]
    exact Nat.dvd_one.mp (minEventualQuasiPeriod_dvd_of_period hper1.eventually)
  have hlcm : Finset.univ.lcm P = 2 := Nat.dvd_antisymm
    (Finset.lcm_dvd fun j _ ↦ by fin_cases j <;> simp [P])
    (by simpa [P] using Finset.dvd_lcm (f := P) (Finset.mem_univ (0 : Fin 2)))
  refine ⟨Q, P, fun j ↦ by fin_cases j <;> assumption, ?_⟩
  rw [hmin_sum, hlcm]
  decide

/-! ### Section 2: Unit Square and Half-Height Rectangle Quasi-Polynomial Examples -/

/-- The unit square `[0, 1]² ⊆ Fin 2 → ℝ`. -/
def unitSquareSet : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional unfolding of `unitSquareSet`. -/
theorem unitSquareSet_def : unitSquareSet = {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  rfl

/-- Membership characterization for `unitSquareSet`. -/
@[simp, grind =]
theorem mem_unitSquareSet_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquareSet ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rfl

private noncomputable def scaledUnitSquarePolygon (t : ℕ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[(t : ℝ), 0], !₂[(t : ℝ), (t : ℝ)], !₂[0, (t : ℝ)]]⟩

private lemma scaledUnitSquarePolygon_map_eq (t : ℕ) :
    scaledUnitSquarePolygon t =
      Polygon.unitSquarePolygon.map
        (((t : ℝ) • (LinearMap.id :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).toAffineMap) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledUnitSquarePolygon]

private lemma scaledUnitSquarePolygon_isStrictlyPosConvex {t : ℕ} (ht : 1 ≤ t) :
    (scaledUnitSquarePolygon t).IsStrictlyPosConvex stdPlaneOrientation := by
  rw [scaledUnitSquarePolygon_map_eq]
  refine Polygon.isStrictlyPosConvex_unitSquarePolygon.isStrictlyPosConvex_map_affineMap ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).finrank_eq.trans (Module.finrank_fin_fun ℝ)
  have hdet : LinearMap.det (((t : ℝ) • (LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))) = (t : ℝ) ^ 2 := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hfin]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  change 0 < LinearMap.det (((t : ℝ) • (LinearMap.id :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))))
  rw [hdet]
  positivity

private lemma scaledUnitSquarePolygon_isLattice (t : ℕ) :
    (scaledUnitSquarePolygon t).IsLatticePolygon := by
  rw [Polygon.isLatticePolygon_iff]
  intro i; fin_cases i
  · exact ⟨![0, 0], by ext j; fin_cases j <;> simp [scaledUnitSquarePolygon]⟩
  · exact ⟨![(t : ℤ), 0], by ext j; fin_cases j <;> simp [scaledUnitSquarePolygon]⟩
  · exact ⟨![(t : ℤ), (t : ℤ)], by ext j; fin_cases j <;> simp [scaledUnitSquarePolygon]⟩
  · exact ⟨![0, (t : ℤ)], by ext j; fin_cases j <;> simp [scaledUnitSquarePolygon]⟩

private lemma scaledUnitSquarePolygon_zero (t : ℕ) :
    scaledUnitSquarePolygon t 0 = !₂[0, 0] := by rfl
private lemma scaledUnitSquarePolygon_one (t : ℕ) :
    scaledUnitSquarePolygon t 1 = !₂[(t : ℝ), 0] := by rfl
private lemma scaledUnitSquarePolygon_two (t : ℕ) :
    scaledUnitSquarePolygon t 2 = !₂[(t : ℝ), (t : ℝ)] := by rfl
private lemma scaledUnitSquarePolygon_three (t : ℕ) :
    scaledUnitSquarePolygon t 3 = !₂[0, (t : ℝ)] := by rfl

private lemma scaledUnitSquarePolygon_hull_eq {t : ℕ} (ht : 1 ≤ t) :
    (scaledUnitSquarePolygon t).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ (t : ℝ) ∧ 0 ≤ p 1 ∧ p 1 ≤ (t : ℝ)} := by
  have hconv := scaledUnitSquarePolygon_isStrictlyPosConvex ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  ext p
  simp only [Set.mem_iInter, Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def,
    vsub_eq_sub, Set.mem_ofPred_eq]
  have hr0 : finRotate 4 0 = 1 := by decide
  have hr1 : finRotate 4 1 = 2 := by decide
  have hr2 : finRotate 4 2 = 3 := by decide
  have hr3 : finRotate 4 3 = 0 := by decide
  constructor
  · intro hp
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    simp only [hr0, hr1, hr2, hr3, scaledUnitSquarePolygon_zero,
      scaledUnitSquarePolygon_one, scaledUnitSquarePolygon_two, scaledUnitSquarePolygon_three,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, zero_sub, zero_mul] at h0 h1 h2 h3
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hp0, hp0t, hp1, hp1t⟩ i
    fin_cases i
    · simp only [Fin.zero_eta, hr0, scaledUnitSquarePolygon_zero, scaledUnitSquarePolygon_one,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, zero_mul]
      nlinarith
    · simp only [Fin.mk_one, hr1, scaledUnitSquarePolygon_one, scaledUnitSquarePolygon_two,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, zero_mul, zero_sub]
      nlinarith
    · simp only [Fin.reduceFinMk, hr2, scaledUnitSquarePolygon_two, scaledUnitSquarePolygon_three,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_sub, sub_self, zero_mul]
      nlinarith
    · simp only [Fin.reduceFinMk, hr3, scaledUnitSquarePolygon_three, scaledUnitSquarePolygon_zero,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_sub, sub_zero, zero_mul]
      nlinarith

private lemma ncard_latticePoints_frontier_scaledUnitSquarePolygon {t : ℕ} (ht : 1 ≤ t) :
    (Polygon.latticePoints (frontier ((scaledUnitSquarePolygon t).hull ℝ))).ncard = 4 * t := by
  have hconv := scaledUnitSquarePolygon_isStrictlyPosConvex ht
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  let p0 : Fin 2 → ℤ := ![0, 0]
  let p1 : Fin 2 → ℤ := ![(t : ℤ), 0]
  let p2 : Fin 2 → ℤ := ![(t : ℤ), (t : ℤ)]
  let p3 : Fin 2 → ℤ := ![0, (t : ℤ)]
  let E0 := segment ℝ (intToEuclidean 2 p0) (intToEuclidean 2 p1)
  let E1 := segment ℝ (intToEuclidean 2 p1) (intToEuclidean 2 p2)
  let E2 := segment ℝ (intToEuclidean 2 p2) (intToEuclidean 2 p3)
  let E3 := segment ℝ (intToEuclidean 2 p3) (intToEuclidean 2 p0)
  have hbd_eq : frontier ((scaledUnitSquarePolygon t).hull ℝ) = (E0 ∪ E1) ∪ (E2 ∪ E3) := by
    rw [hconv.frontier_hull_eq_boundary]
    ext p
    simp only [Polygon.boundary, Set.mem_iUnion, Set.mem_union, Polygon.edgeSet,
      affineSegment_eq_segment]
    have hr0 : finRotate 4 0 = 1 := by decide
    have hr1 : finRotate 4 1 = 2 := by decide
    have hr2 : finRotate 4 2 = 3 := by decide
    have hr3 : finRotate 4 3 = 0 := by decide
    have hep : ∀ u : Fin 2 → ℤ, intToEuclidean 2 u = !₂[(u 0 : ℝ), (u 1 : ℝ)] := fun u ↦ by
      ext j; fin_cases j <;> simp
    have hE0 : E0 = segment ℝ !₂[0, 0] !₂[(t : ℝ), 0] := by simp [E0, hep, p0, p1]
    have hE1 : E1 = segment ℝ !₂[(t : ℝ), 0] !₂[(t : ℝ), (t : ℝ)] := by simp [E1, hep, p1, p2]
    have hE2 : E2 = segment ℝ !₂[(t : ℝ), (t : ℝ)] !₂[0, (t : ℝ)] := by simp [E2, hep, p2, p3]
    have hE3 : E3 = segment ℝ !₂[0, (t : ℝ)] !₂[0, 0] := by simp [E3, hep, p3, p0]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (by
          simpa [hE0, hr0, scaledUnitSquarePolygon_zero, scaledUnitSquarePolygon_one] using hi))
      · exact Or.inl (Or.inr (by
          simpa [hE1, hr1, scaledUnitSquarePolygon_one, scaledUnitSquarePolygon_two] using hi))
      · exact Or.inr (Or.inl (by
          simpa [hE2, hr2, scaledUnitSquarePolygon_two, scaledUnitSquarePolygon_three] using hi))
      · exact Or.inr (Or.inr (by
          simpa [hE3, hr3, scaledUnitSquarePolygon_three, scaledUnitSquarePolygon_zero] using hi))
    · rintro ((h | h) | (h | h))
      · exact ⟨0, by
          simpa [hE0, hr0, scaledUnitSquarePolygon_zero, scaledUnitSquarePolygon_one] using h⟩
      · exact ⟨1, by
          simpa [hE1, hr1, scaledUnitSquarePolygon_one, scaledUnitSquarePolygon_two] using h⟩
      · exact ⟨2, by
          simpa [hE2, hr2, scaledUnitSquarePolygon_two, scaledUnitSquarePolygon_three] using h⟩
      · exact ⟨3, by
          simpa [hE3, hr3, scaledUnitSquarePolygon_three, scaledUnitSquarePolygon_zero] using h⟩
  have hE_bdd : ∀ u v : Fin 2 → ℤ,
      Bornology.IsBounded (segment ℝ (intToEuclidean 2 u) (intToEuclidean 2 v)) := fun u v ↦ by
    rw [← convexHull_pair]
    exact ((Set.toFinite {intToEuclidean 2 u, intToEuclidean 2 v}).isCompact_convexHull ℝ).isBounded
  have h0_y : ∀ x ∈ E0, x 1 = 0 := by
    rintro x ⟨a, b, -, -, _, rfl⟩; simp [p0, p1]
  have h1_x : ∀ x ∈ E1, x 0 = (t : ℝ) := by
    rintro x ⟨a, b, -, -, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply, p1, p2,
      Matrix.cons_val_zero, Int.cast_natCast]
    linear_combination (t : ℝ) * hab
  have h2_y : ∀ x ∈ E2, x 1 = (t : ℝ) := by
    rintro x ⟨a, b, -, -, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply, p2, p3,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_natCast]
    linear_combination (t : ℝ) * hab
  have h3_x : ∀ x ∈ E3, x 0 = 0 := by
    rintro x ⟨a, b, -, -, _, rfl⟩; simp [p3, p0]
  have h01 : E0 ∩ E1 = {intToEuclidean 2 p1} := by
    refine Subset.antisymm (fun x ⟨hx0, hx1⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
    rw [Set.mem_singleton_iff]; ext i; fin_cases i
    · simp [h1_x x hx1, p1]
    · simp [h0_y x hx0, p1]
  have h23 : E2 ∩ E3 = {intToEuclidean 2 p3} := by
    refine Subset.antisymm (fun x ⟨hx2, hx3⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
    rw [Set.mem_singleton_iff]; ext i; fin_cases i
    · simp [h3_x x hx3, p3]
    · simp [h2_y x hx2, p3]
  have h02 : E0 ∩ E2 = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hx0, hx2⟩ ↦
    ht_ne ((h0_y x hx0).symm.trans (h2_y x hx2)).symm
  have h13 : E1 ∩ E3 = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx3⟩ ↦
    ht_ne ((h3_x x hx3).symm.trans (h1_x x hx1)).symm
  have h03 : E0 ∩ E3 = {intToEuclidean 2 p0} := by
    refine Subset.antisymm (fun x ⟨hx0, hx3⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨left_mem_segment _ _ _, right_mem_segment _ _ _⟩)
    rw [Set.mem_singleton_iff]; ext i; fin_cases i
    · simp [h3_x x hx3, p0]
    · simp [h0_y x hx0, p0]
  have h12 : E1 ∩ E2 = {intToEuclidean 2 p2} := by
    refine Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
    rw [Set.mem_singleton_iff]; ext i; fin_cases i
    · simp [h1_x x hx1, p2]
    · simp [h2_y x hx2, p2]
  have hinter : (E0 ∪ E1) ∩ (E2 ∪ E3) = {intToEuclidean 2 p0, intToEuclidean 2 p2} := by
    rw [Set.union_inter_distrib_right, Set.inter_union_distrib_left,
      Set.inter_union_distrib_left, h02, h03, h12, h13]
    ext x; simp [or_comm]
  have hc0 : (Polygon.latticePoints E0).ncard = t + 1 := by
    simpa [E0, p0, p1] using Polygon.ncard_latticePoints_segment p0 p1
  have hc1 : (Polygon.latticePoints E1).ncard = t + 1 := by
    simpa [E1, p1, p2] using Polygon.ncard_latticePoints_segment p1 p2
  have hc2 : (Polygon.latticePoints E2).ncard = t + 1 := by
    simpa [E2, p2, p3, Int.gcd, Int.natAbs_neg] using Polygon.ncard_latticePoints_segment p2 p3
  have hc3 : (Polygon.latticePoints E3).ncard = t + 1 := by
    simpa [E3, p3, p0, Int.gcd, Int.natAbs_neg] using Polygon.ncard_latticePoints_segment p3 p0
  have hfin0 := Polygon.finite_latticePoints_of_isBounded (hE_bdd p0 p1)
  have hfin1 := Polygon.finite_latticePoints_of_isBounded (hE_bdd p1 p2)
  have hfin2 := Polygon.finite_latticePoints_of_isBounded (hE_bdd p2 p3)
  have hfin3 := Polygon.finite_latticePoints_of_isBounded (hE_bdd p3 p0)
  have hu01 := Set.ncard_union_add_ncard_inter (Polygon.latticePoints E0)
    (Polygon.latticePoints E1) hfin0 hfin1
  have hu23 := Set.ncard_union_add_ncard_inter (Polygon.latticePoints E2)
    (Polygon.latticePoints E3) hfin2 hfin3
  have hu_all := Set.ncard_union_add_ncard_inter (Polygon.latticePoints (E0 ∪ E1))
    (Polygon.latticePoints (E2 ∪ E3))
    (Polygon.latticePoints_union E0 E1 ▸ hfin0.union hfin1)
    (Polygon.latticePoints_union E2 E3 ▸ hfin2.union hfin3)
  rw [← Polygon.latticePoints_union, ← Polygon.latticePoints_inter, h01,
    show Polygon.latticePoints {intToEuclidean 2 p1} = {p1} by ext z; simp, Set.ncard_singleton,
    hc0, hc1] at hu01
  rw [← Polygon.latticePoints_union, ← Polygon.latticePoints_inter, h23,
    show Polygon.latticePoints {intToEuclidean 2 p3} = {p3} by ext z; simp, Set.ncard_singleton,
    hc2, hc3] at hu23
  have hp02 : p0 ≠ p2 := fun h ↦ by
    have := congrFun h 0; dsimp [p0, p2] at this; omega
  rw [← Polygon.latticePoints_union, ← Polygon.latticePoints_inter, hinter,
    show Polygon.latticePoints {intToEuclidean 2 p0, intToEuclidean 2 p2} = {p0, p2} by
      ext z; simp, Set.ncard_pair hp02, ← hbd_eq] at hu_all
  omega

/-- Ehrhart polynomial of the unit square: for all `t : ℕ`,
`ehrCount unitSquareSet t = t ^ 2 + 4 * t / 2 + 1`, derived via Pick's theorem on the `t`-scaled
unit square for `1 ≤ t` and `ehrCount_zero` at `t = 0`. -/
theorem ehrCount_unitSquareSet (t : ℕ) :
    (ehrCount unitSquareSet t : ℝ) = (t : ℝ) ^ 2 + 4 * (t : ℝ) / 2 + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [ehrCount_zero ⟨0, mem_unitSquareSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩]
    norm_num
  · have hconv := scaledUnitSquarePolygon_isStrictlyPosConvex ht
    have hlat := scaledUnitSquarePolygon_isLattice t
    have hpick := hconv.pick_theorem_interior hlat
    have hvol : volume.real ((scaledUnitSquarePolygon t).hull ℝ) = (t : ℝ) ^ 2 := by
      rw [hconv.measureReal_hull_eq_signedArea, Polygon.signedArea_four_eq_diag]
      simp [scaledUnitSquarePolygon]
      ring
    have hclosed : IsClosed ((scaledUnitSquarePolygon t).hull ℝ) :=
      (scaledUnitSquarePolygon t).isCompact_hull.isClosed
    have hfin := Polygon.finite_latticePoints_of_isBounded
      (scaledUnitSquarePolygon t).isBounded_hull
    have hcard : (Polygon.latticePoints ((scaledUnitSquarePolygon t).hull ℝ)).ncard =
        (Polygon.latticePoints (interior ((scaledUnitSquarePolygon t).hull ℝ))).ncard +
          (Polygon.latticePoints (frontier ((scaledUnitSquarePolygon t).hull ℝ))).ncard := by
      have hsplit : (scaledUnitSquarePolygon t).hull ℝ =
          interior ((scaledUnitSquarePolygon t).hull ℝ) ∪
            frontier ((scaledUnitSquarePolygon t).hull ℝ) := by
        rw [hclosed.frontier_eq, union_sdiff_cancel interior_subset]
      have hdisj : Disjoint (Polygon.latticePoints (interior ((scaledUnitSquarePolygon t).hull ℝ)))
          (Polygon.latticePoints (frontier ((scaledUnitSquarePolygon t).hull ℝ))) :=
        Set.disjoint_iff.mpr fun _ ⟨hi, hf⟩ ↦
          (Polygon.mem_latticePoints.mp hf).2 (Polygon.mem_latticePoints.mp hi)
      conv_lhs => rw [hsplit]
      rw [Polygon.latticePoints_union,
        Set.ncard_union_eq hdisj
          (hfin.subset (Polygon.latticePoints_subset_latticePoints interior_subset))
          (hfin.subset (Polygon.latticePoints_subset_latticePoints hclosed.frontier_subset))]
    have hset : latticeSet unitSquareSet t =
        Polygon.latticePoints ((scaledUnitSquarePolygon t).hull ℝ) := by
      ext z
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      rw [mem_latticeSet, Set.mem_smul_set, Polygon.mem_latticePoints,
        scaledUnitSquarePolygon_hull_eq ht]
      simp only [Set.mem_ofPred_eq, intToEuclidean_apply]
      constructor
      · rintro ⟨x, hx, htx⟩
        rw [mem_unitSquareSet_iff] at hx
        have h0 : (z 0 : ℝ) = (t : ℝ) * x 0 := (congrFun htx 0).symm
        have h1 : (z 1 : ℝ) = (t : ℝ) * x 1 := (congrFun htx 1).symm
        exact ⟨h0 ▸ mul_nonneg ht_pos.le (hx 0).1,
          h0 ▸ (mul_le_mul_of_nonneg_left (hx 0).2 ht_pos.le).trans (mul_one _).le,
          h1 ▸ mul_nonneg ht_pos.le (hx 1).1,
          h1 ▸ (mul_le_mul_of_nonneg_left (hx 1).2 ht_pos.le).trans (mul_one _).le⟩
      · rintro ⟨hz0, hz0t, hz1, hz1t⟩
        refine ⟨fun i ↦ (z i : ℝ) / (t : ℝ), mem_unitSquareSet_iff.mpr fun i ↦ ?_,
          funext fun i ↦ mul_div_cancel₀ _ ht_pos.ne'⟩
        fin_cases i
        · exact ⟨div_nonneg hz0 ht_pos.le, (div_le_one ht_pos).mpr hz0t⟩
        · exact ⟨div_nonneg hz1 ht_pos.le, (div_le_one ht_pos).mpr hz1t⟩
    have hfr := ncard_latticePoints_frontier_scaledUnitSquarePolygon ht
    have hN : (ehrCount unitSquareSet t : ℝ) =
        ((Polygon.latticePoints ((scaledUnitSquarePolygon t).hull ℝ)).ncard : ℝ) := by
      rw [ehrCount_def, hset]
    rw [hN, hcard, Nat.cast_add, hfr]
    have hfr_r :
        ((Polygon.latticePoints (frontier ((scaledUnitSquarePolygon t).hull ℝ))).ncard : ℝ) =
          4 * (t : ℝ) := by
      exact_mod_cast hfr
    rw [hfr_r] at hpick
    rw [hvol] at hpick
    push_cast
    linarith

/-- The unit square `unitSquareSet` has a rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_unitSquareSet : HasEhrhartRationalSeries unitSquareSet := by
  rw [unitSquareSet_def]
  exact unitSquare_hasEhrhartRationalSeries

private lemma one_sub_X_pow_three_mul_quad_series (A B : ℝ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 *
      PowerSeries.mk (fun t : ℕ ↦ (t : ℝ) ^ 2 * A + (t : ℝ) * B + 1) =
      ((Polynomial.C 1 + Polynomial.C (A + B - 2) * Polynomial.X +
        Polynomial.C (A - B + 1) * Polynomial.X ^ 2 : ℝ[X]) : PowerSeries ℝ) := by
  have hcub : (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 =
      1 - PowerSeries.C 3 * PowerSeries.X ^ 1 + PowerSeries.C 3 * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3 := by
    simp only [map_ofNat, pow_one]; ring
  rw [hcub]
  ext q
  rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, sub_mul, add_mul, sub_mul, one_mul,
    mul_assoc, mul_assoc, map_sub, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  simp_rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rcases q with _ | _ | _ | k
  · simp
  · norm_num; ring
  · norm_num; ring
  · rw [show k + 1 + 1 + 1 = k + 3 by omega]
    simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      ↓reduceIte, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega]
    push_cast
    ring

/-- The intrinsic $h^*$-polynomial of the unit square `unitSquareSet` equals `1 + Polynomial.X`. -/
theorem hStarPoly_unitSquareSet : hStarPoly unitSquareSet = 1 + Polynomial.X := by
  let center : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  have hint : center ∈ interior unitSquareSet := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨2⁻¹, by norm_num, fun y hy ↦ ?_⟩)
    rw [mem_unitSquareSet_iff]
    intro i
    have hnorm : ‖(y - center) i‖ ≤ ‖y - center‖ := norm_le_pi_norm (y - center) i
    have hball : ‖y - center‖ < 2⁻¹ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    have hi : |y i - 2⁻¹| < 2⁻¹ := by
      simpa [center, Real.norm_eq_abs] using hnorm.trans_lt hball
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  have hdim : affineDim unitSquareSet = 2 := by
    simpa [Fintype.card_fin] using affineDim_eq_card_of_nonempty_interior ⟨_, hint⟩
  have hehr : ehrhartSeries unitSquareSet =
      PowerSeries.mk (fun t : ℕ ↦ (t : ℝ) ^ 2 * 1 + (t : ℝ) * 2 + 1) := by
    ext t
    rw [coeff_ehrhartSeries, PowerSeries.coeff_mk, ehrCount_unitSquareSet t]
    ring
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 + 1) * ehrhartSeries unitSquareSet =
      ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
    rw [hehr, one_sub_X_pow_three_mul_quad_series 1 2]
    congr 1
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
    split_ifs <;> first | omega | norm_num
  have hdeg : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      split_ifs <;> first | omega | norm_num
  exact hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries hdim hdeg hser

/-- The half-height rectangle `[0, 1] × [0, 1 / 2] ⊆ Fin 2 → ℝ`. -/
def halfHeightRectSet : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}

/-- Definitional unfolding of `halfHeightRectSet`. -/
theorem halfHeightRectSet_def :
    halfHeightRectSet = {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2} := by
  rfl

/-- Membership characterization for `halfHeightRectSet`. -/
@[simp, grind =]
theorem mem_halfHeightRectSet_iff {x : Fin 2 → ℝ} :
    x ∈ halfHeightRectSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2⁻¹ := by
  simp [halfHeightRectSet_def]

/-- Ehrhart quasi-polynomial of the half-height rectangle: for all `t : ℕ`,
`(ehrCount halfHeightRectSet t : ℚ) = t ^ 2 / 2 + ((3 - t % 2) / 2) * t + 1 - (t % 2) / 2`. -/
theorem ehrCount_halfHeightRectSet (t : ℕ) :
    (ehrCount halfHeightRectSet t : ℚ) =
      (t : ℚ) ^ 2 / 2 + ((3 - ((t % 2 : ℕ) : ℚ)) / 2) * (t : ℚ) + 1 -
        ((t % 2 : ℕ) : ℚ) / 2 := by
  have hcount : ehrCount halfHeightRectSet t = (t + 1) * (t / 2 + 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [ehrCount_zero ⟨0, by simp⟩]
    · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hset : latticeSet halfHeightRectSet t =
          {z : Fin 2 → ℤ | 0 ≤ z 0 ∧ z 0 ≤ (t : ℤ) ∧ 0 ≤ z 1 ∧ 2 * z 1 ≤ (t : ℤ)} := by
        ext z
        rw [mem_latticeSet, Set.mem_smul_set]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, htx⟩
          rw [mem_halfHeightRectSet_iff] at hx
          have h0 : (z 0 : ℝ) = (t : ℝ) * x 0 := (congrFun htx 0).symm
          have h1 : (z 1 : ℝ) = (t : ℝ) * x 1 := (congrFun htx 1).symm
          exact ⟨by exact_mod_cast (h0 ▸ mul_nonneg ht_pos.le hx.1 : (0 : ℝ) ≤ z 0),
            by exact_mod_cast (h0 ▸ (mul_le_mul_of_nonneg_left hx.2.1 ht_pos.le).trans
              (mul_one _).le),
            by exact_mod_cast (h1 ▸ mul_nonneg ht_pos.le hx.2.2.1 : (0 : ℝ) ≤ z 1),
            by exact_mod_cast (show (2 : ℝ) * (z 1 : ℝ) ≤ (t : ℝ) by
              rw [h1]; nlinarith [hx.2.2.2])⟩
        · rintro ⟨hz0, hz0t, hz1, hz1t⟩
          refine ⟨fun i ↦ (z i : ℝ) / (t : ℝ), mem_halfHeightRectSet_iff.mpr ⟨?_, ?_, ?_, ?_⟩,
            funext fun i ↦ mul_div_cancel₀ _ ht_pos.ne'⟩
          · exact div_nonneg (by exact_mod_cast hz0) ht_pos.le
          · exact (div_le_one ht_pos).mpr (by exact_mod_cast hz0t)
          · exact div_nonneg (by exact_mod_cast hz1) ht_pos.le
          · rw [div_le_iff₀ ht_pos]
            have hz1t_r : (2 : ℝ) * (z 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hz1t
            linarith
      have heq : latticeSet halfHeightRectSet t ≃ Fin (t + 1) × Fin (t / 2 + 1) :=
        { toFun := fun z ↦
            have hz := (Set.ext_iff.mp hset z.1).mp z.2
            ⟨⟨(z.1 0).toNat, by
              have hlt : ((z.1 0).toNat : ℤ) ≤ t := by rw [Int.toNat_of_nonneg hz.1]; exact hz.2.1
              omega⟩,
             ⟨(z.1 1).toNat, Nat.lt_succ_of_le (Nat.le_div_iff_mul_le zero_lt_two |>.mpr (by
              have hle : 2 * ((z.1 1).toNat : ℤ) ≤ t := by
                rw [Int.toNat_of_nonneg hz.2.2.1]; exact hz.2.2.2
              omega))⟩⟩
          invFun := fun p ↦
            ⟨![((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)],
              (Set.ext_iff.mp hset _).mpr ⟨by simp, by simp; omega, by simp, by
                have hp2 : (p.2 : ℕ) ≤ t / 2 := Nat.lt_succ_iff.mp p.2.isLt
                have hm : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
                simp; omega⟩⟩
          left_inv := fun z ↦ by
            have hz := (Set.ext_iff.mp hset z.1).mp z.2
            ext i; fin_cases i <;> simp [hz.1, hz.2.2.1]
          right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
      have hbdd : Bornology.IsBounded halfHeightRectSet := by
        refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)).mpr ⟨1, fun x hx ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        rw [mem_halfHeightRectSet_iff] at hx
        intro i; fin_cases i <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
      have hfin := finite_latticeSet_of_isBounded hbdd t
      rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcount]
  have hdiv : ((t / 2 : ℕ) : ℚ) = ((t : ℚ) - ((t % 2 : ℕ) : ℚ)) / 2 := by
    have hm : 2 * (t / 2) + t % 2 = t := by simpa [mul_comm] using Nat.div_add_mod t 2
    have hq := congrArg (Nat.cast (R := ℚ)) hm
    push_cast at hq
    linarith
  push_cast
  rw [hdiv]
  ring

/-- The Ehrhart count of `halfHeightRectSet` is a quasi-polynomial of period `2`. -/
theorem isQuasiPolynomialOfPeriod_ehrCount_halfHeightRectSet :
    IsQuasiPolynomialOfPeriod ℚ 2 (fun t : ℕ ↦ (ehrCount halfHeightRectSet t : ℚ)) := by
  let P : Fin 2 → ℚ[X] :=
    ![Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (3 / 2 : ℚ) * Polynomial.X + 1,
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 2 : ℚ)]
  refine ⟨by norm_num, P, fun t ↦ ?_⟩
  dsimp only
  rw [ehrCount_halfHeightRectSet t]
  rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod <;>
    simp [P, hmod] <;> ring

/-- The minimal eventual quasi-period of `ehrCount halfHeightRectSet` equals `2`. -/
theorem minEventualQuasiPeriod_ehrCount_halfHeightRectSet :
    minEventualQuasiPeriod ℚ (fun t : ℕ ↦ (ehrCount halfHeightRectSet t : ℚ)) = 2 := by
  let f : ℕ → ℚ := fun t ↦ (ehrCount halfHeightRectSet t : ℚ)
  have hper : IsQuasiPolynomialOfPeriod ℚ 2 f :=
    isQuasiPolynomialOfPeriod_ehrCount_halfHeightRectSet
  have hdvd : minEventualQuasiPeriod ℚ f ∣ 2 :=
    minEventualQuasiPeriod_dvd_of_period hper.eventually
  have hpos : 0 < minEventualQuasiPeriod ℚ f :=
    minEventualQuasiPeriod_pos hper.eventually.eventuallyIsQuasiPolynomial
  by_contra hne
  have h1 : minEventualQuasiPeriod ℚ f = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    change minEventualQuasiPeriod ℚ f ≠ 2 at hne
    omega
  obtain ⟨_, N, Q, hQ⟩ := minEventualQuasiPeriod_spec hper.eventually.eventuallyIsQuasiPolynomial
  let P : Fin 2 → ℚ[X] :=
    ![Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (3 / 2 : ℚ) * Polynomial.X + 1,
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 2 : ℚ)]
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := N)
    (f := f) (by norm_num) P (fun _ : Fin 2 ↦ Q ⟨0, by rw [h1]; norm_num⟩)
    (fun t _ ↦ by
      simp only [f, ehrCount_halfHeightRectSet t]
      rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod <;> simp [P, hmod] <;> ring)
    (fun t ht ↦ by rw [hQ t ht]; congr 2; exact Fin.ext (by simp [h1, Nat.mod_one]))
  have h01 := congrArg (Polynomial.eval (0 : ℚ))
    ((congrFun heq ⟨0, by norm_num⟩).trans (congrFun heq ⟨1, by norm_num⟩).symm)
  norm_num [P] at h01

end Papers.arxiv_2610_20899

end
