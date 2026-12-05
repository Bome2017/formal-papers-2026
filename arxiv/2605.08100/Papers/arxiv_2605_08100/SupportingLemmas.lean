module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristide F. J. -C. Launois, "On a $q$-Skew
   Amitsur's Theorem", arXiv:2605.08100 (v1), https://arxiv.org/abs/2605.08100. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Supporting Lemmas: Quasi-Inverses and Ore Formal Power Series

This module formalizes Section 2 ("Supporting Lemmas") of Aristide F. J.-C. Launois,
*On a $q$-Skew Amitsur's Theorem* (`arXiv:2605.08100v1`), together with the formal geometric
quasi-inverse interface in $R[[x; \sigma, \delta]]$ used in Section 3, under standard Lean axioms:

1. **Quasi-inverses, unitization, uniqueness, and Jacobson radical quasi-invertibility**:
   two-sided (`IsQuasiInverse`), left (`IsLeftQuasiInverse`), and right (`IsRightQuasiInverse`)
   quasi-inverses in arbitrary non-unital rings (`[NonUnitalRing R]`), equivalence with two-sided
   invertibility of $1 + r$ in `Unitization ℤ R` and in unital rings, equivalence of
   `IsQuasiInvertible` with `IsQuasiregular`, uniqueness of quasi-inverses
   (`eq_of_isLeftQuasiInverse_of_isRightQuasiInverse`, `isQuasiInverse_unique`), and
   quasi-invertibility of elements of `Ring.jacobson` and `TauCeti.nonUnitalJacobson`.
2. **Ore formal power series $R[[x; \sigma, \delta]]$ over locally nilpotent skew derivations**:
   for any `k`-algebra ring `R`, `k`-algebra endomorphism `σ : R →ₐ[k] R`, and locally nilpotent
   `σ`-derivation `δ : TauCeti.SigmaDerivation σ`, stabilization of the left coefficients of
   $x^m a$ in $R[x; \sigma, \delta]$, well-defined associative unital `Ring` and `Algebra k`
   structures on `OrePowerSeries σ δ hδ`, the injective `k`-algebra embedding
   `OrePowerSeries.ofOreExtension : TauCeti.OreExtension σ δ →ₐ[k] OrePowerSeries σ δ hδ`, and
   the Ore commutation relation `X * C a = C (σ a) * X + C (δ a)` in $R[[x; \sigma, \delta]]$.
3. **Formal geometric series quasi-inverses in $R[[x; \sigma, \delta]]$**:
   for any element `p` whose negated positive powers `(-p) ^ (m + 1)` vanish coefficientwise at
   every degree for large `m`, construction of `OrePowerSeries.formalPosSum (-p) hp`, proof that
   it is the unique quasi-inverse of `p` in $R[[x; \sigma, \delta]]$, and polynomial degree
   truncation when `p₀ ∈ Ring.jacobson (TauCeti.OreExtension σ δ)`.

## Main declarations

- `Papers.arxiv_2605_08100.IsQuasiInverse`, `Papers.arxiv_2605_08100.IsQuasiInvertible`,
  `Papers.arxiv_2605_08100.IsLeftQuasiInverse`, `Papers.arxiv_2605_08100.IsRightQuasiInverse`.
- `Papers.arxiv_2605_08100.isQuasiInverse_iff_unitization`,
  `Papers.arxiv_2605_08100.eq_of_isLeftQuasiInverse_of_isRightQuasiInverse`,
  `Papers.arxiv_2605_08100.isQuasiInverse_unique`,
  `Papers.arxiv_2605_08100.exists_isRightQuasiInverse_ne`.
- `Papers.arxiv_2605_08100.isQuasiInvertible_iff_isQuasiregular`,
  `Papers.arxiv_2605_08100.IsQuasiInvertible.of_mem_jacobson`,
  `Papers.arxiv_2605_08100.IsQuasiInvertible.of_mem_nonUnitalJacobson`.
- `Papers.arxiv_2605_08100.OrePowerSeries`,
  `Papers.arxiv_2605_08100.OrePowerSeries.instRing`,
  `Papers.arxiv_2605_08100.OrePowerSeries.instAlgebra`,
  `Papers.arxiv_2605_08100.OrePowerSeries.ofOreExtension`,
  `Papers.arxiv_2605_08100.OrePowerSeries.coeff_mul_eq_sum`.
- `Papers.arxiv_2605_08100.OrePowerSeries.formalPosSum`,
  `Papers.arxiv_2605_08100.OrePowerSeries.isQuasiInverse_formalPosSum_neg`,
  `Papers.arxiv_2605_08100.OrePowerSeries.ofOreExtension_eq_formalPosSum_of_isQuasiInverse`,
  `Papers.arxiv_2605_08100.OrePowerSeries.exists_degree_bound_of_mem_jacobson`.

## Source correspondence

- `\label{UniquenessofQuasiInverse}` (`main.tex`, lines 93–110):
  `IsQuasiInverse`, `IsQuasiInvertible`, `isQuasiInverse_iff_unitization`,
  `eq_of_isLeftQuasiInverse_of_isRightQuasiInverse`, `isQuasiInverse_unique`,
  `IsQuasiInvertible.of_mem_jacobson`, `IsQuasiInvertible.of_mem_nonUnitalJacobson`.
- `\label{OrePowerSeries}` (`main.tex`, lines 112–118):
  `exists_coeff_X_pow_mul_C_eq_zero`, `OrePowerSeries`, `OrePowerSeries.instRing`,
  `OrePowerSeries.instAlgebra`, `OrePowerSeries.ofOreExtension`,
  `OrePowerSeries.coeff_mul_eq_sum`.
- Formal power series quasi-inverse step for `\label{lemma}`
  (`main.tex`, lines 250–260):
  `OrePowerSeries.formalPosSum`, `OrePowerSeries.isQuasiInverse_formalPosSum_neg`,
  `OrePowerSeries.ofOreExtension_eq_formalPosSum_of_isQuasiInverse`,
  `OrePowerSeries.exists_degree_bound_of_mem_jacobson`, `monomial_mem_jacobson_of_le`.

## Formalization Notes

- Section 2 (`arXiv:2605.08100v1`, lines 93–108): the prose preceding
  `\label{UniquenessofQuasiInverse}` introduces a quasi-inverse $s$ of $r$ by the single
  right-handed equation $r + s + r s = 0$, i.e. $(1 + r)(1 + s) = 1$ in $R^1$, whereas the proof
  of `\label{UniquenessofQuasiInverse}` invokes $(1 + s)(1 + r) = 1 = (1 + r)(1 + s')$. In rings
  admitting one-sided units, right quasi-inverses alone need not be unique
  (`exists_isRightQuasiInverse_ne` on `Module.End ℤ (ℕ →₀ ℤ)`). Under the standard two-sided
  quasi-inverse relation $r + s + r s = 0 \wedge s + r + s r = 0$ (`IsQuasiInverse`), which holds
  in every application in the paper (elements of the Jacobson radical and convergent geometric
  power series $\sum_{i \ge 1} (-a x^n)^i$), as well as whenever a left quasi-inverse is compared
  with a right quasi-inverse (`eq_of_isLeftQuasiInverse_of_isRightQuasiInverse`), uniqueness holds
  (`isQuasiInverse_unique`).
-/

public section

namespace Papers.arxiv_2605_08100

/-! ### 1. Quasi-inverses, unitization, uniqueness, and Jacobson radical bridges -/

section NonUnitalQuasiInverse

variable {R : Type*} [NonUnitalRing R]

/-- `s` is a right quasi-inverse of `r` in `R` when `r + s + r * s = 0`, corresponding to
`(1 + r) * (1 + s) = 1` in the unitization. -/
def IsRightQuasiInverse (r s : R) : Prop := r + s + r * s = 0

/-- `s` is a left quasi-inverse of `r` in `R` when `s + r + s * r = 0`, corresponding to
`(1 + s) * (1 + r) = 1` in the unitization. -/
def IsLeftQuasiInverse (r s : R) : Prop := s + r + s * r = 0

/-- `s` is a (two-sided) quasi-inverse of `r` in `R` when `r + s + r * s = 0` and
`s + r + s * r = 0`, corresponding to `(1 + r) * (1 + s) = 1` and `(1 + s) * (1 + r) = 1` in the
unitization. -/
def IsQuasiInverse (r s : R) : Prop := r + s + r * s = 0 ∧ s + r + s * r = 0

/-- An element `r : R` is quasi-invertible when it admits a two-sided quasi-inverse in `R`. -/
def IsQuasiInvertible (r : R) : Prop := ∃ s : R, IsQuasiInverse r s

/-- Definitional unfolding of `IsRightQuasiInverse`. -/
theorem isRightQuasiInverse_def (r s : R) :
    IsRightQuasiInverse r s = (r + s + r * s = 0) := by rfl

@[simp, grind =]
theorem isRightQuasiInverse_iff {r s : R} :
    IsRightQuasiInverse r s ↔ r + s + r * s = 0 := by rfl

/-- Definitional unfolding of `IsLeftQuasiInverse`. -/
theorem isLeftQuasiInverse_def (r s : R) :
    IsLeftQuasiInverse r s = (s + r + s * r = 0) := by rfl

@[simp, grind =]
theorem isLeftQuasiInverse_iff {r s : R} :
    IsLeftQuasiInverse r s ↔ s + r + s * r = 0 := by rfl

/-- Definitional unfolding of `IsQuasiInverse`. -/
theorem isQuasiInverse_def (r s : R) :
    IsQuasiInverse r s = (r + s + r * s = 0 ∧ s + r + s * r = 0) := by rfl

@[simp, grind =]
theorem isQuasiInverse_iff {r s : R} :
    IsQuasiInverse r s ↔ r + s + r * s = 0 ∧ s + r + s * r = 0 := by rfl

/-- `IsQuasiInverse r s` is the conjunction of `IsRightQuasiInverse r s` and
`IsLeftQuasiInverse r s`. -/
theorem isQuasiInverse_iff_right_and_left {r s : R} :
    IsQuasiInverse r s ↔ IsRightQuasiInverse r s ∧ IsLeftQuasiInverse r s := by rfl

/-- Symmetry of the two-sided quasi-inverse relation. -/
theorem IsQuasiInverse.symm {r s : R} (h : IsQuasiInverse r s) : IsQuasiInverse s r := by
  rcases isQuasiInverse_iff.mp h with ⟨h₁, h₂⟩
  exact isQuasiInverse_iff.mpr ⟨h₂, h₁⟩

/-- `IsQuasiInverse` is symmetric in its two arguments. -/
theorem isQuasiInverse_comm {r s : R} : IsQuasiInverse r s ↔ IsQuasiInverse s r :=
  ⟨IsQuasiInverse.symm, IsQuasiInverse.symm⟩

theorem isQuasiInverse_zero : IsQuasiInverse (0 : R) (0 : R) := by simp

/-- Definitional unfolding of `IsQuasiInvertible`. -/
theorem isQuasiInvertible_def (r : R) :
    IsQuasiInvertible r = ∃ s : R, IsQuasiInverse r s := by rfl

@[simp, grind =]
theorem isQuasiInvertible_iff {r : R} :
    IsQuasiInvertible r ↔ ∃ s : R, IsQuasiInverse r s := by rfl

theorem isQuasiInvertible_zero : IsQuasiInvertible (0 : R) := by
  exact isQuasiInvertible_iff.mpr ⟨0, isQuasiInverse_zero⟩

/-- Non-unital ring homomorphisms preserve two-sided quasi-inverses. -/
theorem IsQuasiInverse.map {F S : Type*} [NonUnitalRing S] [FunLike F R S]
    [NonUnitalRingHomClass F R S] (f : F) {r s : R} (h : IsQuasiInverse r s) :
    IsQuasiInverse (f r) (f s) := by
  rcases isQuasiInverse_iff.mp h with ⟨h₁, h₂⟩
  rw [isQuasiInverse_iff]
  exact ⟨by simpa only [map_add, map_mul, map_zero] using congrArg f h₁,
    by simpa only [map_add, map_mul, map_zero] using congrArg f h₂⟩

/-- Non-unital ring homomorphisms preserve quasi-invertibility. -/
theorem IsQuasiInvertible.map {F S : Type*} [NonUnitalRing S] [FunLike F R S]
    [NonUnitalRingHomClass F R S] (f : F) {r : R} (h : IsQuasiInvertible r) :
    IsQuasiInvertible (f r) := by
  rcases isQuasiInvertible_iff.mp h with ⟨s, hs⟩
  exact isQuasiInvertible_iff.mpr ⟨f s, hs.map f⟩

/-- In `Unitization ℤ R`, `(1 + r) * (1 + s) = 1` holds if and only if `r + s + r * s = 0`. -/
theorem isRightQuasiInverse_iff_unitization {r s : R} :
    (1 + (r : Unitization ℤ R)) * (1 + (s : Unitization ℤ R)) = 1 ↔ IsRightQuasiInverse r s := by
  have expand :
      (1 + (r : Unitization ℤ R)) * (1 + (s : Unitization ℤ R)) =
        1 + ((r + s + r * s : R) : Unitization ℤ R) := by
    simp only [Unitization.inr_add, Unitization.inr_mul]
    noncomm_ring
  rw [expand, add_eq_left, ← Unitization.inr_zero ℤ, Unitization.inr_inj, isRightQuasiInverse_iff]

/-- In `Unitization ℤ R`, `(1 + s) * (1 + r) = 1` holds if and only if `s + r + s * r = 0`. -/
theorem isLeftQuasiInverse_iff_unitization {r s : R} :
    (1 + (s : Unitization ℤ R)) * (1 + (r : Unitization ℤ R)) = 1 ↔ IsLeftQuasiInverse r s :=
  isRightQuasiInverse_iff_unitization

/-- Two elements `r, s : R` are mutual two-sided quasi-inverses if and only if `1 + r` and `1 + s`
are two-sided multiplicative inverses in `Unitization ℤ R`. -/
theorem isQuasiInverse_iff_unitization {r s : R} :
    (1 + (r : Unitization ℤ R)) * (1 + (s : Unitization ℤ R)) = 1 ∧
        (1 + (s : Unitization ℤ R)) * (1 + (r : Unitization ℤ R)) = 1 ↔
      IsQuasiInverse r s := by
  rw [isRightQuasiInverse_iff_unitization, isLeftQuasiInverse_iff_unitization,
    isQuasiInverse_iff_right_and_left]

/-- Every left quasi-inverse `s` of `r` coincides with every right quasi-inverse `s'` of `r`: in
`Unitization ℤ R`, `1 + s = (1 + s) * (1 + r) * (1 + s') = 1 + s'`. -/
theorem eq_of_isLeftQuasiInverse_of_isRightQuasiInverse {r s s' : R}
    (hs : IsLeftQuasiInverse r s) (hs' : IsRightQuasiInverse r s') : s = s' := by
  have hleft : (1 + (s : Unitization ℤ R)) * (1 + (r : Unitization ℤ R)) = 1 :=
    isLeftQuasiInverse_iff_unitization.mpr hs
  have hright : (1 + (r : Unitization ℤ R)) * (1 + (s' : Unitization ℤ R)) = 1 :=
    isRightQuasiInverse_iff_unitization.mpr hs'
  have hunit : (1 : Unitization ℤ R) + s = 1 + s' :=
    calc
      (1 : Unitization ℤ R) + s
        = (1 + s) * ((1 + r) * (1 + s')) := by rw [hright, mul_one]
      _ = ((1 + s) * (1 + r)) * (1 + s') := by
          ext
          · simp
          · simp [mul_assoc, mul_add, add_mul]
      _ = 1 + s' := by rw [hleft, one_mul]
  exact Unitization.inr_injective (add_left_cancel hunit)

/-- Uniqueness of quasi-inverses: if `s` and `s'` are quasi-inverses of `r` in `R`, then
`s = s'`. -/
theorem isQuasiInverse_unique {r s s' : R} (hs : IsQuasiInverse r s)
    (hs' : IsQuasiInverse r s') : s = s' :=
  eq_of_isLeftQuasiInverse_of_isRightQuasiInverse
    (isQuasiInverse_iff_right_and_left.mp hs).2
    (isQuasiInverse_iff_right_and_left.mp hs').1

/-- Equivalence between `IsQuasiInvertible` and Mathlib's `IsQuasiregular` over any non-unital
ring. -/
theorem isQuasiInvertible_iff_isQuasiregular {r : R} :
    IsQuasiInvertible r ↔ IsQuasiregular r := by
  rw [isQuasiInvertible_iff, isQuasiregular_iff]
  refine exists_congr fun s ↦ ?_
  rw [isQuasiInverse_iff, add_comm s r, add_comm r s, and_comm]

/-- Every element of the non-unital Jacobson radical of an algebra is quasi-invertible. -/
theorem IsQuasiInvertible.of_mem_nonUnitalJacobson {R₀ : Type*} [CommRing R₀] [Module R₀ R]
    [IsScalarTower R₀ R R] [SMulCommClass R₀ R R] {r : R}
    (hr : r ∈ TauCeti.nonUnitalJacobson R₀ R) : IsQuasiInvertible r := by
  rw [isQuasiInvertible_iff_isQuasiregular]
  have h := (TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul R₀ R).mp hr 1 0
  rwa [one_smul, zero_mul, add_zero] at h

end NonUnitalQuasiInverse

section UnitalQuasiInverse

variable {A : Type*} [Ring A]

/-- In a unital ring `A`, `s` is a quasi-inverse of `r` if and only if `(1 + r) * (1 + s) = 1` and
`(1 + s) * (1 + r) = 1`. -/
theorem isQuasiInverse_iff_mul_one_add {r s : A} :
    IsQuasiInverse r s ↔ (1 + r) * (1 + s) = 1 ∧ (1 + s) * (1 + r) = 1 := by
  have h₁ : (1 + r) * (1 + s) = 1 + (r + s + r * s) := by noncomm_ring
  have h₂ : (1 + s) * (1 + r) = 1 + (s + r + s * r) := by noncomm_ring
  rw [isQuasiInverse_iff, h₁, h₂, add_eq_left, add_eq_left]

/-- In a unital ring `A`, `r` is quasi-invertible if and only if `1 + r` is a two-sided unit. -/
theorem isQuasiInvertible_iff_isUnit_one_add {r : A} :
    IsQuasiInvertible r ↔ IsUnit (1 + r) :=
  isQuasiInvertible_iff_isQuasiregular.trans isQuasiregular_iff_isUnit

/-- Every element of the Jacobson radical `Ring.jacobson A` of a unital ring `A` is
quasi-invertible. -/
theorem IsQuasiInvertible.of_mem_jacobson {r : A} (hr : r ∈ Ring.jacobson A) :
    IsQuasiInvertible r := by
  rw [isQuasiInvertible_iff_isUnit_one_add]
  simpa only [one_mul] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hr 1

end UnitalQuasiInverse

section OneSidedCounterexample

/-- One-sided right quasi-inverses need not be unique in a noncommutative ring: in the
endomorphism ring `Module.End ℤ (ℕ →₀ ℤ)` of the free `ℤ`-module of countable rank, the shifted
operator `r = L - 1` (where `L` is the left shift) admits two distinct right quasi-inverses `s`
and `s'`. -/
theorem exists_isRightQuasiInverse_ne :
    ∃ r s s' : Module.End ℤ (ℕ →₀ ℤ),
      IsRightQuasiInverse r s ∧ IsRightQuasiInverse r s' ∧ s ≠ s' := by
  let leftShift : Module.End ℤ (ℕ →₀ ℤ) :=
    Finsupp.lsum ℤ fun n ↦ if n = 0 then 0 else Finsupp.lsingle (n - 1)
  let rightShift : Module.End ℤ (ℕ →₀ ℤ) :=
    Finsupp.lsum ℤ fun n ↦ Finsupp.lsingle (n + 1)
  let projZero : Module.End ℤ (ℕ →₀ ℤ) :=
    (Finsupp.lsingle 0).comp (Finsupp.lapply 0)
  have hLR : leftShift * rightShift = 1 := by
    apply Finsupp.lhom_ext'; intro n; ext m; simp [leftShift, rightShift]
  have hLP : leftShift * projZero = 0 := by
    apply Finsupp.lhom_ext'; intro n; ext m
    by_cases hn : n = 0 <;> simp [leftShift, projZero, hn]
  refine ⟨leftShift - 1, rightShift - 1, rightShift + projZero - 1, ?_, ?_, ?_⟩
  · rw [isRightQuasiInverse_iff]
    have hcalc : (leftShift - 1) + (rightShift - 1) + (leftShift - 1) * (rightShift - 1) =
        leftShift * rightShift - 1 := by noncomm_ring
    rw [hcalc, hLR, sub_self]
  · rw [isRightQuasiInverse_iff]
    have hcalc :
        (leftShift - 1) + (rightShift + projZero - 1) +
          (leftShift - 1) * (rightShift + projZero - 1) =
          leftShift * rightShift + leftShift * projZero - 1 := by noncomm_ring
    rw [hcalc, hLR, hLP, add_zero, sub_self]
  · intro heq
    have hP : projZero = 0 := by
      have hsub := congrArg (fun f ↦ f - (rightShift - 1)) heq
      have hsimp : rightShift + projZero - 1 - (rightShift - 1) = projZero := by abel
      rwa [sub_self, hsimp, eq_comm] at hsub
    have heval := congrArg (fun f : Module.End ℤ (ℕ →₀ ℤ) ↦ f (Finsupp.single 0 1) 0) hP
    simp [projZero] at heval

end OneSidedCounterexample

/-! ### 2. Ore formal power series `R[[x; σ, δ]]` for locally nilpotent skew derivations -/

section OreExtensionStabilization

open TauCeti TauCeti.OreExtension

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

private theorem monomial_mul_X (n : ℕ) (a : R) :
    monomial (σ := σ) (δ := δ) n a * X = monomial (n + 1) a := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, C_mul_X_pow_eq_monomial]

private theorem coeff_mul_X_zero (p : OreExtension σ δ) : coeff (p * X) 0 = 0 := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [add_mul, coeff_add, monomial_mul_X, coeff_monomial, ih]
    simp

private theorem coeff_mul_X_succ (p : OreExtension σ δ) (i : ℕ) :
    coeff (p * X) (i + 1) = coeff p i := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [add_mul, coeff_add, monomial_mul_X, coeff_monomial, ih, coeff_add, coeff_monomial]
    simp

private theorem coeff_mul_X_pow_of_lt (p : OreExtension σ δ) {n i : ℕ} (hi : i < n) :
    coeff (p * X ^ n) i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    cases i with
    | zero => exact coeff_mul_X_zero (p * X ^ n)
    | succ j => rw [coeff_mul_X_succ]; exact ih (by omega)

private theorem coeff_mul_X_pow_of_le (p : OreExtension σ δ) {n i : ℕ} (hn : n ≤ i) :
    coeff (p * X ^ n) i = coeff p (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    cases i with
    | zero => omega
    | succ j => rw [coeff_mul_X_succ, ih (by omega), Nat.succ_sub_succ_eq_sub]

private theorem coeff_X_pow_mul_C_zero (m : ℕ) (a : R) :
    coeff (X (σ := σ) (δ := δ) ^ m * C a) 0 = (δ : R → R)^[m] a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, coeff_X_mul_zero, ih, Function.iterate_succ_apply']

private theorem iterate_eq_zero_of_ge {N m : ℕ} {a : R}
    (hN : (δ : R → R)^[N] a = 0) (hm : N ≤ m) : (δ : R → R)^[m] a = 0 := by
  have hm' : m = (m - N) + N := (Nat.sub_add_cancel hm).symm
  rw [hm', Function.iterate_add_apply, hN]
  exact Function.iterate_fixed (map_zero δ) (m - N)

private theorem coeff_X_pow_mul_C_succ (m i : ℕ) (a : R) :
    coeff (X (σ := σ) (δ := δ) ^ m * C a) (i + 1) =
      ∑ r ∈ Finset.range m,
        coeff (X (σ := σ) (δ := δ) ^ (m - 1 - r) * C (σ ((δ : R → R)^[r] a))) i := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have hstep : X (σ := σ) (δ := δ) ^ (m + 1) * C a =
        (X ^ m * C (σ a)) * X + X ^ m * C (δ a) := by
      rw [pow_succ, mul_assoc, X_mul_C, mul_add, ← mul_assoc]
    rw [hstep, coeff_add, coeff_mul_X_succ, ih (δ a), Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.iterate_zero, id_eq,
      Function.iterate_succ_apply]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub : m - (r + 1) = m - 1 - r := by omega
    rw [hsub]

/-- When `δ` is locally nilpotent, for every degree `i : ℕ` and element `a : R`, the degree-`i`
left coefficient of `X ^ m * C a` in `TauCeti.OreExtension σ δ` vanishes for all sufficiently
large `m`. -/
theorem exists_coeff_X_pow_mul_C_eq_zero
    (hδ : ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0) (i : ℕ) (a : R) :
    ∃ B : ℕ, ∀ m ≥ B, coeff (X (σ := σ) (δ := δ) ^ m * C a) i = 0 := by
  classical
  induction i generalizing a with
  | zero =>
    obtain ⟨N, hN⟩ := hδ a
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [coeff_X_pow_mul_C_zero]
    exact iterate_eq_zero_of_ge hN hm
  | succ i ih =>
    obtain ⟨N, hN⟩ := hδ a
    choose M hM using fun r : ℕ ↦ ih (σ ((δ : R → R)^[r] a))
    refine ⟨N + (Finset.range N).sup M, fun m hm ↦ ?_⟩
    rw [coeff_X_pow_mul_C_succ]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrN : N ≤ r
    · rw [iterate_eq_zero_of_ge hN hrN, map_zero, map_zero, mul_zero, coeff_zero]
    · have hr_mem : r ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hrN)
      have hMr : M r ≤ (Finset.range N).sup M := Finset.le_sup hr_mem
      exact hM r (m - 1 - r) (by omega)

/-- If `a : R`, `t ≤ n`, and `monomial t a` lies in `Ring.jacobson (TauCeti.OreExtension σ δ)`,
then `monomial n a` also lies in `Ring.jacobson (TauCeti.OreExtension σ δ)`. -/
theorem monomial_mem_jacobson_of_le {a : R} {t n : ℕ} (htn : t ≤ n)
    (ha : monomial (σ := σ) (δ := δ) t a ∈ Ring.jacobson (OreExtension σ δ)) :
    monomial (σ := σ) (δ := δ) n a ∈ Ring.jacobson (OreExtension σ δ) := by
  have hmul : monomial (σ := σ) (δ := δ) n a = monomial t a * X ^ (n - t) := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
      Nat.add_sub_of_le htn]
  rw [hmul]
  exact Ideal.mul_mem_right (X ^ (n - t)) (Ring.jacobson (OreExtension σ δ)) ha

end OreExtensionStabilization

/-- An Ore formal power series `∑_{n ≥ 0} a_n x^n ∈ R[[x; σ, δ]]`, represented by its sequence of
left coefficients `coeff : ℕ → R`, over a `k`-algebra endomorphism `σ` and a locally nilpotent
`σ`-derivation `δ`. -/
@[ext]
structure OrePowerSeries {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ)
    (hδ : ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0) where
  /-- The sequence of left coefficients `n ↦ a_n` of `∑_{n ≥ 0} a_n x^n`. -/
  coeff : ℕ → R

namespace OrePowerSeries

open TauCeti

section RingAndAlgebra

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
  {hδ : ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0}

/-- Two Ore formal power series are equal if and only if their left coefficient sequences agree. -/
theorem coeff_injective : Function.Injective (coeff : OrePowerSeries σ δ hδ → ℕ → R) := by
  rintro ⟨f⟩ ⟨g⟩ h; cases h; rfl

/-- Zero Ore formal power series. -/
instance instZero : Zero (OrePowerSeries σ δ hδ) := ⟨⟨0⟩⟩

/-- Coefficientwise addition of Ore formal power series. -/
instance instAdd : Add (OrePowerSeries σ δ hδ) := ⟨fun f g ↦ ⟨f.coeff + g.coeff⟩⟩

/-- Coefficientwise negation of Ore formal power series. -/
instance instNeg : Neg (OrePowerSeries σ δ hδ) := ⟨fun f ↦ ⟨-f.coeff⟩⟩

/-- Coefficientwise subtraction of Ore formal power series. -/
instance instSub : Sub (OrePowerSeries σ δ hδ) := ⟨fun f g ↦ ⟨f.coeff - g.coeff⟩⟩

/-- Coefficientwise scalar action on Ore formal power series. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (OrePowerSeries σ δ hδ) :=
  ⟨fun s f ↦ ⟨s • f.coeff⟩⟩

@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : OrePowerSeries σ δ hδ).coeff n = 0 := by rfl

@[simp, grind =]
theorem coeff_add (f g : OrePowerSeries σ δ hδ) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by rfl

@[simp, grind =]
theorem coeff_neg (f : OrePowerSeries σ δ hδ) (n : ℕ) : (-f).coeff n = -f.coeff n := by rfl

@[simp, grind =]
theorem coeff_sub (f g : OrePowerSeries σ δ hδ) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by rfl

@[simp, grind =]
theorem coeff_smul {S : Type*} [SMul S R] (s : S) (f : OrePowerSeries σ δ hδ) (n : ℕ) :
    (s • f).coeff n = s • f.coeff n := by rfl

/-- Pointwise `AddCommGroup` structure on `OrePowerSeries σ δ hδ`. -/
instance instAddCommGroup : AddCommGroup (OrePowerSeries σ δ hδ) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `Module` structure on `OrePowerSeries σ δ hδ`. -/
instance instModule {S : Type*} [Semiring S] [Module S R] : Module S (OrePowerSeries σ δ hδ) :=
  Function.Injective.module S
    ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ coeff_injective (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → OrePowerSeries σ δ hδ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def polyTrunc (M : ℕ) (p : OreExtension σ δ) : OreExtension σ δ :=
  ∑ m ∈ Finset.range M, OreExtension.monomial m (OreExtension.coeff p m)

private noncomputable def trunc (M : ℕ) (f : OrePowerSeries σ δ hδ) : OreExtension σ δ :=
  ∑ m ∈ Finset.range M, OreExtension.monomial m (f.coeff m)

private theorem coeff_polyTrunc (M : ℕ) (p : OreExtension σ δ) (i : ℕ) :
    OreExtension.coeff (polyTrunc M p) i = if i < M then OreExtension.coeff p i else 0 := by
  rw [polyTrunc, OreExtension.finsetSum_coeff]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [OreExtension.coeff_monomial, hmi]
    · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmi : m ≠ i := by have := Finset.mem_range.mp hm; omega
    simp [OreExtension.coeff_monomial, hmi]

private theorem coeff_trunc (M : ℕ) (f : OrePowerSeries σ δ hδ) (i : ℕ) :
    OreExtension.coeff (trunc M f) i = if i < M then f.coeff i else 0 := by
  rw [trunc, OreExtension.finsetSum_coeff]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [OreExtension.coeff_monomial, hmi]
    · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmi : m ≠ i := by have := Finset.mem_range.mp hm; omega
    simp [OreExtension.coeff_monomial, hmi]

private theorem polyTrunc_trunc_of_le {K M : ℕ} (hKM : K ≤ M) (f : OrePowerSeries σ δ hδ) :
    polyTrunc K (trunc M f) = trunc K f := by
  ext i; rw [coeff_polyTrunc, coeff_trunc, coeff_trunc]; split_ifs <;> first | rfl | omega

private theorem polyTrunc_eq_self_of_natDegree_lt {M : ℕ} {p : OreExtension σ δ}
    (hp : p.natDegree < M) : polyTrunc M p = p := by
  ext i; rw [coeff_polyTrunc]
  split_ifs with hi
  · rfl
  · exact (OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem coeff_mul_eq_zero_of_forall_lt_right (q r : OreExtension σ δ) {N i : ℕ}
    (hiN : i < N) (hr : ∀ n < N, OreExtension.coeff r n = 0) :
    OreExtension.coeff (q * r) i = 0 := by
  rw [← OreExtension.sum_monomial_eq r, Finset.mul_sum, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hne : OreExtension.coeff r n ≠ 0 := by
    simpa only [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hn
  have hnN : N ≤ n := le_of_not_gt fun hlt ↦ hne (hr n hlt)
  rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc]
  exact coeff_mul_X_pow_of_lt (q * OreExtension.C (OreExtension.coeff r n)) (by omega)

private theorem coeff_mul_polyTrunc_right (q r : OreExtension σ δ) {N i : ℕ} (hiN : i < N) :
    OreExtension.coeff (q * r) i = OreExtension.coeff (q * polyTrunc N r) i := by
  have hsplit : q * r = q * polyTrunc N r + q * (r - polyTrunc N r) := by
    rw [← mul_add, add_sub_cancel]
  rw [hsplit, OreExtension.coeff_add,
    coeff_mul_eq_zero_of_forall_lt_right q (r - polyTrunc N r) hiN, add_zero]
  intro n hn; rw [OreExtension.coeff_sub, coeff_polyTrunc]; split_ifs; exact sub_self _

private noncomputable def vanishBound
    (hδ : ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0) (j : ℕ) (b : R) : ℕ := by
  classical exact Nat.find (exists_coeff_X_pow_mul_C_eq_zero (σ := σ) hδ j b)

private theorem coeff_X_pow_mul_C_eq_zero_of_vanishBound_le {j m : ℕ} {b : R}
    (hm : vanishBound (σ := σ) hδ j b ≤ m) :
    OreExtension.coeff (OreExtension.X (σ := σ) (δ := δ) ^ m * OreExtension.C b) j = 0 := by
  classical exact Nat.find_spec (exists_coeff_X_pow_mul_C_eq_zero (σ := σ) hδ j b) m hm

private noncomputable def mulCutoff
    (hδ : ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0) (g : ℕ → R) (i : ℕ) : ℕ :=
  (Finset.range (i + 1)).sup fun n ↦ vanishBound (σ := σ) hδ (i - n) (g n)

private theorem mulCutoff_congr {g₁ g₂ : ℕ → R} {i : ℕ} (h : ∀ n ≤ i, g₁ n = g₂ n) :
    mulCutoff (σ := σ) hδ g₁ i = mulCutoff (σ := σ) hδ g₂ i := by
  refine Finset.sup_congr rfl fun n hn ↦ ?_
  rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]

private theorem coeff_mul_eq_zero_of_forall_lt_left (p r : OreExtension σ δ) {M i : ℕ}
    (hM : mulCutoff (σ := σ) hδ (OreExtension.coeff r) i ≤ M)
    (hp : ∀ m < M, OreExtension.coeff p m = 0) :
    OreExtension.coeff (p * r) i = 0 := by
  rw [coeff_mul_polyTrunc_right p r (Nat.lt_succ_self i)]
  rw [← OreExtension.sum_monomial_eq p, polyTrunc, Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hpm_ne : OreExtension.coeff p m ≠ 0 := by
    simpa only [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hm
  have hMm : M ≤ m := le_of_not_gt fun hlt ↦ hpm_ne (hp m hlt)
  rw [Finset.mul_sum, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hni : n ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hprod :
      OreExtension.monomial (σ := σ) (δ := δ) m (OreExtension.coeff p m) *
          OreExtension.monomial n (OreExtension.coeff r n) =
        (OreExtension.C (OreExtension.coeff p m) *
            (OreExtension.X ^ m * OreExtension.C (OreExtension.coeff r n))) *
          OreExtension.X ^ n := by
    simp only [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc]
  rw [hprod, coeff_mul_X_pow_of_le _ hni, OreExtension.coeff_C_mul]
  have hbound : vanishBound (σ := σ) hδ (i - n) (OreExtension.coeff r n) ≤ m :=
    (Finset.le_sup (f := fun s ↦ vanishBound (σ := σ) hδ (i - s) (OreExtension.coeff r s))
      hn).trans hM |>.trans hMm
  rw [coeff_X_pow_mul_C_eq_zero_of_vanishBound_le hbound, mul_zero]

private theorem coeff_polyTrunc_mul_left (p r : OreExtension σ δ) {M i : ℕ}
    (hM : mulCutoff (σ := σ) hδ (OreExtension.coeff r) i ≤ M) :
    OreExtension.coeff (p * r) i = OreExtension.coeff (polyTrunc M p * r) i := by
  have hsplit : p * r = polyTrunc M p * r + (p - polyTrunc M p) * r := by
    rw [← add_mul, add_sub_cancel]
  rw [hsplit, OreExtension.coeff_add,
    coeff_mul_eq_zero_of_forall_lt_left (p - polyTrunc M p) r hM, add_zero]
  intro m hm; rw [OreExtension.coeff_sub, coeff_polyTrunc]; split_ifs; exact sub_self _

/-- Multiplicative identity `1` in `OrePowerSeries σ δ hδ`. -/
instance instOne : One (OrePowerSeries σ δ hδ) := ⟨⟨fun n ↦ if n = 0 then 1 else 0⟩⟩

@[simp, grind =]
theorem coeff_one (n : ℕ) :
    (1 : OrePowerSeries σ δ hδ).coeff n = if n = 0 then 1 else 0 := by rfl

/-- Multiplication of Ore formal power series, extending multiplication on `R[x; σ, δ]` via
stabilized polynomial truncations. -/
@[no_expose] noncomputable instance instMul : Mul (OrePowerSeries σ δ hδ) where
  mul f g :=
    ⟨fun i ↦ OreExtension.coeff (trunc (mulCutoff (σ := σ) hδ g.coeff i) f * trunc (i + 1) g) i⟩

private theorem coeff_mul_raw (f g : OrePowerSeries σ δ hδ) (i : ℕ) :
    (f * g).coeff i =
      OreExtension.coeff (trunc (mulCutoff (σ := σ) hδ g.coeff i) f * trunc (i + 1) g) i := rfl

private theorem coeff_trunc_mul_trunc (f g : OrePowerSeries σ δ hδ) {M N i : ℕ}
    (hM : mulCutoff (σ := σ) hδ g.coeff i ≤ M) (hN : i + 1 ≤ N) :
    OreExtension.coeff (trunc M f * trunc N g) i = (f * g).coeff i := by
  rw [coeff_mul_raw, coeff_mul_polyTrunc_right (trunc M f) (trunc N g) (Nat.lt_succ_self i),
    polyTrunc_trunc_of_le hN g]
  have hcut :
      mulCutoff (σ := σ) hδ (OreExtension.coeff (trunc (i + 1) g)) i =
        mulCutoff (σ := σ) hδ g.coeff i :=
    mulCutoff_congr fun n hni ↦ by
      rw [coeff_trunc]
      have hn : n < i + 1 := Nat.lt_succ_of_le hni
      split_ifs; rfl
  rw [coeff_polyTrunc_mul_left (trunc M f) (trunc (i + 1) g) hcut.le,
    polyTrunc_trunc_of_le hM f]

private theorem trunc_zero (M : ℕ) : trunc M (0 : OrePowerSeries σ δ hδ) = 0 := by
  simp [trunc]

private theorem trunc_add (M : ℕ) (f g : OrePowerSeries σ δ hδ) :
    trunc M (f + g) = trunc M f + trunc M g := by
  simp [trunc, map_add, Finset.sum_add_distrib]

private theorem trunc_smul (M : ℕ) (c : k) (f : OrePowerSeries σ δ hδ) :
    trunc M (c • f) = c • trunc M f := by
  rw [trunc, trunc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [OreExtension.smul_monomial, coeff_smul]

private theorem trunc_one_of_pos {M : ℕ} (hM : 1 ≤ M) :
    trunc M (1 : OrePowerSeries σ δ hδ) = 1 := by
  ext i
  rw [coeff_trunc, coeff_one, ← OreExtension.C_one (σ := σ) (δ := δ), OreExtension.coeff_C]
  split_ifs <;> first | rfl | omega

/-- Associative unital `Ring` structure on `OrePowerSeries σ δ hδ` when `δ` is locally nilpotent. -/
noncomputable instance instRing : Ring (OrePowerSeries σ δ hδ) where
  zero_mul f := by
    ext i; rw [← coeff_trunc_mul_trunc 0 f le_rfl le_rfl, trunc_zero, zero_mul,
      OreExtension.coeff_zero, coeff_zero]
  mul_zero f := by
    ext i; rw [← coeff_trunc_mul_trunc f 0 le_rfl le_rfl, trunc_zero, mul_zero,
      OreExtension.coeff_zero, coeff_zero]
  left_distrib f g w := by
    ext i
    let M := max (mulCutoff (σ := σ) hδ (g + w).coeff i)
      (max (mulCutoff (σ := σ) hδ g.coeff i) (mulCutoff (σ := σ) hδ w.coeff i))
    have hM₁ : mulCutoff (σ := σ) hδ (g + w).coeff i ≤ M := le_max_left _ _
    have hM₂ : mulCutoff (σ := σ) hδ g.coeff i ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM₃ : mulCutoff (σ := σ) hδ w.coeff i ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    rw [coeff_add, ← coeff_trunc_mul_trunc f (g + w) hM₁ le_rfl,
      ← coeff_trunc_mul_trunc f g hM₂ le_rfl, ← coeff_trunc_mul_trunc f w hM₃ le_rfl,
      trunc_add, mul_add, OreExtension.coeff_add]
  right_distrib f g w := by
    ext i; rw [coeff_add, ← coeff_trunc_mul_trunc (f + g) w le_rfl le_rfl,
      ← coeff_trunc_mul_trunc f w le_rfl le_rfl, ← coeff_trunc_mul_trunc g w le_rfl le_rfl,
      trunc_add, add_mul, OreExtension.coeff_add]
  one_mul f := by
    ext i; let M := max 1 (mulCutoff (σ := σ) hδ f.coeff i)
    rw [← coeff_trunc_mul_trunc (M := M) (N := i + 1) 1 f (le_max_right 1 _) le_rfl,
      trunc_one_of_pos (le_max_left 1 _), one_mul, coeff_trunc]
    have hi : i < i + 1 := Nat.lt_succ_self i
    split_ifs; rfl
  mul_one f := by
    ext i; let M := max (i + 1) (mulCutoff (σ := σ) hδ (1 : OrePowerSeries σ δ hδ).coeff i)
    rw [← coeff_trunc_mul_trunc (M := M) (N := i + 1) f 1 (le_max_right (i + 1) _) le_rfl,
      trunc_one_of_pos (by omega), mul_one, coeff_trunc]
    have hi : i < M := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left (i + 1) _)
    split_ifs; rfl
  mul_assoc f g w := by
    ext i
    let M₂ := max (i + 1) ((Finset.range (i + 1)).sup fun j ↦ mulCutoff (σ := σ) hδ w.coeff j)
    let M₁ := max (mulCutoff (σ := σ) hδ (g * w).coeff i)
      ((Finset.range M₂).sup fun j ↦ mulCutoff (σ := σ) hδ g.coeff j)
    have hM₂_i : mulCutoff (σ := σ) hδ w.coeff i ≤ M₂ :=
      (Finset.le_sup (f := fun j ↦ mulCutoff (σ := σ) hδ w.coeff j)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (le_max_right _ _)
    have hlhs_trunc : trunc M₂ (f * g) = polyTrunc M₂ (trunc M₁ f * trunc M₂ g) := by
      ext j; rw [coeff_trunc, coeff_polyTrunc]
      split_ifs with hj
      · have hM₁_j : mulCutoff (σ := σ) hδ g.coeff j ≤ M₁ :=
          (Finset.le_sup (f := fun r ↦ mulCutoff (σ := σ) hδ g.coeff r)
            (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
        exact (coeff_trunc_mul_trunc f g hM₁_j (Nat.succ_le_of_lt hj)).symm
      · rfl
    have hcut_w : mulCutoff (σ := σ) hδ (OreExtension.coeff (trunc (i + 1) w)) i ≤ M₂ := by
      refine (mulCutoff_congr fun n hni ↦ ?_).trans_le hM₂_i
      rw [coeff_trunc]; have hn : n < i + 1 := Nat.lt_succ_of_le hni; split_ifs; rfl
    have hrhs_trunc :
        polyTrunc (i + 1) (trunc M₂ g * trunc (i + 1) w) = trunc (i + 1) (g * w) := by
      ext j; rw [coeff_polyTrunc, coeff_trunc]
      split_ifs with hj
      · have hM₂_j : mulCutoff (σ := σ) hδ w.coeff j ≤ M₂ :=
          (Finset.le_sup (f := fun r ↦ mulCutoff (σ := σ) hδ w.coeff r)
            (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
        exact coeff_trunc_mul_trunc g w hM₂_j (Nat.succ_le_of_lt hj)
      · rfl
    calc
      (f * g * w).coeff i
        = OreExtension.coeff (trunc M₂ (f * g) * trunc (i + 1) w) i :=
          (coeff_trunc_mul_trunc (f * g) w hM₂_i le_rfl).symm
      _ = OreExtension.coeff (polyTrunc M₂ (trunc M₁ f * trunc M₂ g) * trunc (i + 1) w) i := by
          rw [hlhs_trunc]
      _ = OreExtension.coeff ((trunc M₁ f * trunc M₂ g) * trunc (i + 1) w) i :=
          (coeff_polyTrunc_mul_left _ _ hcut_w).symm
      _ = OreExtension.coeff (trunc M₁ f * (trunc M₂ g * trunc (i + 1) w)) i := by
          rw [mul_assoc]
      _ = OreExtension.coeff
            (trunc M₁ f * polyTrunc (i + 1) (trunc M₂ g * trunc (i + 1) w)) i :=
          coeff_mul_polyTrunc_right _ _ (Nat.lt_succ_self i)
      _ = OreExtension.coeff (trunc M₁ f * trunc (i + 1) (g * w)) i := by
          rw [hrhs_trunc]
      _ = (f * (g * w)).coeff i :=
          coeff_trunc_mul_trunc f (g * w) (le_max_left _ _) le_rfl

/-- `k`-algebra structure on `OrePowerSeries σ δ hδ` compatible with `R`. -/
noncomputable instance instAlgebra : Algebra k (OrePowerSeries σ δ hδ) :=
  Algebra.ofModule
    (fun c f g ↦ by
      ext i
      rw [coeff_smul, ← coeff_trunc_mul_trunc (c • f) g le_rfl le_rfl,
        ← coeff_trunc_mul_trunc f g le_rfl le_rfl, trunc_smul, smul_mul_assoc,
        OreExtension.coeff_smul])
    (fun c f g ↦ by
      ext i
      let M := max (mulCutoff (σ := σ) hδ (c • g).coeff i) (mulCutoff (σ := σ) hδ g.coeff i)
      rw [coeff_smul, ← coeff_trunc_mul_trunc f (c • g) (le_max_left _ _) le_rfl,
        ← coeff_trunc_mul_trunc f g (le_max_right _ _) le_rfl, trunc_smul, mul_smul_comm,
        OreExtension.coeff_smul])

/-- When `R` is nontrivial, `OrePowerSeries σ δ hδ` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (OrePowerSeries σ δ hδ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R) (by simpa using congrArg (fun f ↦ f.coeff 0) h)⟩⟩

/-- Canonical injective `k`-algebra homomorphism embedding `TauCeti.OreExtension σ δ` into
`OrePowerSeries σ δ hδ`. -/
noncomputable def ofOreExtension : OreExtension σ δ →ₐ[k] OrePowerSeries σ δ hδ where
  toFun p := ⟨OreExtension.coeff p⟩
  map_one' := by
    ext n
    change OreExtension.coeff (1 : OreExtension σ δ) n = (1 : OrePowerSeries σ δ hδ).coeff n
    rw [coeff_one, ← OreExtension.C_one (σ := σ) (δ := δ), OreExtension.coeff_C]
  map_mul' p q := by
    ext i
    let fp : OrePowerSeries σ δ hδ := ⟨OreExtension.coeff p⟩
    let fq : OrePowerSeries σ δ hδ := ⟨OreExtension.coeff q⟩
    let M := max (p.natDegree + 1) (mulCutoff (σ := σ) hδ fq.coeff i)
    let N := max (q.natDegree + 1) (i + 1)
    have hpM : trunc M fp = p :=
      polyTrunc_eq_self_of_natDegree_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    have hqN : trunc N fq = q :=
      polyTrunc_eq_self_of_natDegree_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    have hmul :=
      coeff_trunc_mul_trunc (M := M) (N := N) (i := i) fp fq
        (le_max_right (p.natDegree + 1) _) (le_max_right (q.natDegree + 1) _)
    rw [hpM, hqN] at hmul
    exact hmul
  map_zero' := by ext n; simp
  map_add' p q := by ext n; simp
  commutes' c := by
    ext n
    change OreExtension.coeff (algebraMap k (OreExtension σ δ) c) n =
      (algebraMap k (OrePowerSeries σ δ hδ) c).coeff n
    rw [OreExtension.algebraMap_apply, OreExtension.coeff_C,
      Algebra.algebraMap_eq_smul_one (A := OrePowerSeries σ δ hδ), coeff_smul, coeff_one]
    split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem coeff_ofOreExtension (p : OreExtension σ δ) (n : ℕ) :
    (ofOreExtension (hδ := hδ) p).coeff n = OreExtension.coeff p n := by rfl

/-- `ofOreExtension` is injective: `R[x; σ, δ]` embeds faithfully as a `k`-subalgebra of
`R[[x; σ, δ]]`. -/
theorem ofOreExtension_injective :
    Function.Injective (ofOreExtension (σ := σ) (δ := δ) (hδ := hδ)) := by
  intro p q h; ext n; exact congrArg (fun f ↦ f.coeff n) h

/-- Constant `k`-algebra embedding `R →ₐ[k] OrePowerSeries σ δ hδ`. -/
noncomputable def C : R →ₐ[k] OrePowerSeries σ δ hδ :=
  (ofOreExtension (hδ := hδ)).comp OreExtension.CAlgHom

/-- The formal indeterminate `X` in `OrePowerSeries σ δ hδ`. -/
noncomputable def X : OrePowerSeries σ δ hδ :=
  ofOreExtension (hδ := hδ) OreExtension.X

/-- The left monomial `a * X ^ n` in `OrePowerSeries σ δ hδ`. -/
noncomputable def monomial (n : ℕ) (a : R) : OrePowerSeries σ δ hδ :=
  ofOreExtension (hδ := hδ) (OreExtension.monomial n a)

@[simp, grind =]
theorem ofOreExtension_C (a : R) : ofOreExtension (hδ := hδ) (OreExtension.C a) = C a := by
  simp [C]

@[simp, grind =]
theorem ofOreExtension_X : ofOreExtension (hδ := hδ) OreExtension.X = X := by rfl

@[simp, grind =]
theorem ofOreExtension_monomial (n : ℕ) (a : R) :
    ofOreExtension (hδ := hδ) (OreExtension.monomial n a) = monomial n a := by rfl

@[simp, grind =]
theorem coeff_C (a : R) (n : ℕ) :
    (C (σ := σ) (δ := δ) (hδ := hδ) a).coeff n = if n = 0 then a else 0 := by
  rw [← ofOreExtension_C, coeff_ofOreExtension, OreExtension.coeff_C]

@[simp, grind =]
theorem coeff_X (n : ℕ) :
    (X (σ := σ) (δ := δ) (hδ := hδ)).coeff n = if n = 1 then 1 else 0 := by
  rw [← ofOreExtension_X, coeff_ofOreExtension, OreExtension.coeff_X]

@[simp, grind =]
theorem coeff_monomial (m : ℕ) (a : R) (n : ℕ) :
    (monomial (σ := σ) (δ := δ) (hδ := hδ) m a).coeff n = if m = n then a else 0 := by
  rw [← ofOreExtension_monomial, coeff_ofOreExtension, OreExtension.coeff_monomial]

/-- In `OrePowerSeries σ δ hδ`, `C a * X ^ n = monomial n a`. -/
@[simp, grind =]
theorem C_mul_X_pow_eq_monomial (a : R) (n : ℕ) :
    C (σ := σ) (δ := δ) (hδ := hδ) a * X ^ n = monomial n a := by
  rw [← ofOreExtension_C, ← ofOreExtension_X, ← map_pow, ← map_mul,
    OreExtension.C_mul_X_pow_eq_monomial, ofOreExtension_monomial]

/-- The defining Ore commutation relation `X * C a = C (σ a) * X + C (δ a)` holds in
`OrePowerSeries σ δ hδ`. -/
theorem X_mul_C (a : R) :
    X (σ := σ) (δ := δ) (hδ := hδ) * C a = C (σ a) * X + C (δ a) := by
  rw [← ofOreExtension_X, ← ofOreExtension_C, ← map_mul, OreExtension.X_mul_C,
    map_add, map_mul, ofOreExtension_C, ofOreExtension_C, ofOreExtension_X]

/-- Explicit coefficient formula for multiplication in `OrePowerSeries σ δ hδ`: for any degree `i`
and any cutoff `M` above which `coeff (X ^ m * C (g.coeff n)) (i - n) = 0` for all `n ≤ i`, the
`i`-th coefficient of `f * g` is given by the finite double sum extending Ore polynomial
multiplication. -/
theorem coeff_mul_eq_sum (f g : OrePowerSeries σ δ hδ) {i M : ℕ}
    (hM : ∀ n ≤ i, ∀ m ≥ M,
      OreExtension.coeff (OreExtension.X (σ := σ) (δ := δ) ^ m * OreExtension.C (g.coeff n))
        (i - n) = 0) :
    (f * g).coeff i =
      ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range M,
        f.coeff m * OreExtension.coeff (OreExtension.X (σ := σ) (δ := δ) ^ m *
          OreExtension.C (g.coeff n)) (i - n) := by
  rw [← coeff_trunc_mul_trunc f g (le_max_right M _) le_rfl, trunc, trunc,
    Finset.mul_sum, OreExtension.finsetSum_coeff]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hni : n ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
  have hterm : ∀ m : ℕ,
      OreExtension.coeff
          (OreExtension.monomial (σ := σ) (δ := δ) m (f.coeff m) *
            OreExtension.monomial n (g.coeff n)) i =
        f.coeff m * OreExtension.coeff (OreExtension.X ^ m * OreExtension.C (g.coeff n))
          (i - n) := fun m ↦ by
    have hprod :
        OreExtension.monomial (σ := σ) (δ := δ) m (f.coeff m) *
            OreExtension.monomial n (g.coeff n) =
          (OreExtension.C (f.coeff m) * (OreExtension.X ^ m * OreExtension.C (g.coeff n))) *
            OreExtension.X ^ n := by
      simp only [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc]
    rw [hprod, coeff_mul_X_pow_of_le _ hni, OreExtension.coeff_C_mul]
  simp_rw [hterm]
  refine (Finset.sum_subset (Finset.range_mono (le_max_left M _)) fun m _ hmM ↦ ?_).symm
  have hMm : M ≤ m := Nat.le_of_not_lt fun hlt ↦ hmM (Finset.mem_range.mpr hlt)
  rw [hM n hni m hMm, mul_zero]

/-! ### 3. Formal geometric power series and quasi-inverse uniqueness bridge -/

/-- The formal positive-power geometric series `∑_{m ≥ 0} u ^ (m + 1) = ∑_{i ≥ 1} u ^ i` in
`OrePowerSeries σ δ hδ`, defined whenever for every degree `d` the `d`-th coefficient of
`u ^ (m + 1)` vanishes for all sufficiently large `m`. -/
noncomputable def formalPosSum (u : OrePowerSeries σ δ hδ)
    (hu : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, (u ^ (m + 1)).coeff d = 0) :
    OrePowerSeries σ δ hδ where
  coeff d := by
    classical exact ∑ m ∈ Finset.range (Nat.find (hu d)), (u ^ (m + 1)).coeff d

/-- For any cutoff `M` such that `(u ^ (m + 1)).coeff d = 0` for all `m ≥ M`, the `d`-th
coefficient of `formalPosSum u hu` equals the finite sum
`∑ m ∈ Finset.range M, (u ^ (m + 1)).coeff d`. -/
theorem coeff_formalPosSum_eq_sum_range (u : OrePowerSeries σ δ hδ)
    (hu : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, (u ^ (m + 1)).coeff d = 0) {d M : ℕ}
    (hM : ∀ m ≥ M, (u ^ (m + 1)).coeff d = 0) :
    (formalPosSum u hu).coeff d = ∑ m ∈ Finset.range M, (u ^ (m + 1)).coeff d := by
  classical
  change ∑ m ∈ Finset.range (Nat.find (hu d)), (u ^ (m + 1)).coeff d = _
  have hle : Nat.find (hu d) ≤ M := Nat.find_min' (hu d) hM
  refine Finset.sum_subset (Finset.range_mono hle) fun m _ hm ↦ ?_
  exact Nat.find_spec (hu d) m (Nat.le_of_not_lt fun hlt ↦ hm (Finset.mem_range.mpr hlt))

/-- One-indexed coefficient evaluation of `formalPosSum u hu`: if `(u ^ i).coeff d = 0` for all
`i > M`, then `(formalPosSum u hu).coeff d = ∑ i ∈ Finset.Icc 1 M, (u ^ i).coeff d`. -/
theorem coeff_formalPosSum_eq_sum_Icc (u : OrePowerSeries σ δ hδ)
    (hu : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, (u ^ (m + 1)).coeff d = 0) {d M : ℕ}
    (hM : ∀ i : ℕ, M < i → (u ^ i).coeff d = 0) :
    (formalPosSum u hu).coeff d = ∑ i ∈ Finset.Icc 1 M, (u ^ i).coeff d := by
  rw [coeff_formalPosSum_eq_sum_range u hu (M := M) fun m hm ↦ hM (m + 1) (by omega)]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm; have := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m₁ _ m₂ _ h; omega
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros; rfl

/-- Left geometric series identity `u + u * formalPosSum u hu = formalPosSum u hu` in
`OrePowerSeries σ δ hδ`. -/
theorem add_mul_formalPosSum (u : OrePowerSeries σ δ hδ)
    (hu : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, (u ^ (m + 1)).coeff d = 0) :
    u + u * formalPosSum u hu = formalPosSum u hu := by
  classical
  ext d
  let S := formalPosSum u hu
  let L := (Finset.range (d + 1)).sup fun n ↦ Nat.find (hu n)
  let SL : OrePowerSeries σ δ hδ := ∑ m ∈ Finset.range L, u ^ (m + 1)
  have hagree : ∀ n ≤ d, S.coeff n = SL.coeff n := fun n hnd ↦ by
    have hLn : ∀ m ≥ L, (u ^ (m + 1)).coeff n = 0 := fun m hm ↦
      Nat.find_spec (hu n) m
        ((Finset.le_sup (f := fun j ↦ Nat.find (hu j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hnd))).trans hm)
    rw [coeff_formalPosSum_eq_sum_range u hu hLn, coeff_sum]
  have htrunc : trunc (d + 1) S = trunc (d + 1) SL := by
    ext n; rw [coeff_trunc, coeff_trunc]
    split_ifs with hn
    · exact hagree n (Nat.lt_succ_iff.mp hn)
    · rfl
  have hcut : mulCutoff (σ := σ) hδ S.coeff d = mulCutoff (σ := σ) hδ SL.coeff d :=
    mulCutoff_congr hagree
  have hmul : (u * S).coeff d = (u * SL).coeff d := by
    rw [← coeff_trunc_mul_trunc u S le_rfl le_rfl, htrunc, hcut,
      coeff_trunc_mul_trunc u SL le_rfl le_rfl]
  have hgeom : u + u * SL = ∑ m ∈ Finset.range (L + 1), u ^ (m + 1) := by
    simp only [SL, Finset.mul_sum, ← pow_succ']
    rw [Finset.sum_range_succ', pow_one, add_comm]
  have hLd : Nat.find (hu d) ≤ L :=
    Finset.le_sup (f := fun n ↦ Nat.find (hu n)) (Finset.mem_range.mpr (Nat.lt_succ_self d))
  have hL1 : ∀ m ≥ L + 1, (u ^ (m + 1)).coeff d = 0 := fun m hm ↦
    Nat.find_spec (hu d) m (hLd.trans ((Nat.le_succ L).trans hm))
  rw [coeff_add, hmul, ← coeff_add, hgeom, coeff_sum,
    ← coeff_formalPosSum_eq_sum_range u hu hL1]

/-- Right geometric series identity `u + formalPosSum u hu * u = formalPosSum u hu` in
`OrePowerSeries σ δ hδ`. -/
theorem add_formalPosSum_mul (u : OrePowerSeries σ δ hδ)
    (hu : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, (u ^ (m + 1)).coeff d = 0) :
    u + formalPosSum u hu * u = formalPosSum u hu := by
  classical
  ext d
  let S := formalPosSum u hu
  let M := mulCutoff (σ := σ) hδ u.coeff d
  let L := max (Nat.find (hu d)) ((Finset.range M).sup fun m ↦ Nat.find (hu m))
  let SL : OrePowerSeries σ δ hδ := ∑ m ∈ Finset.range L, u ^ (m + 1)
  have htrunc : trunc M S = trunc M SL := by
    ext m; rw [coeff_trunc, coeff_trunc]
    split_ifs with hm
    · have hLm_le : Nat.find (hu m) ≤ L :=
        (Finset.le_sup (f := fun j ↦ Nat.find (hu j))
          (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
      have hLm : ∀ r ≥ L, (u ^ (r + 1)).coeff m = 0 := fun r hr ↦
        Nat.find_spec (hu m) r (hLm_le.trans hr)
      rw [coeff_formalPosSum_eq_sum_range u hu hLm, coeff_sum]
    · rfl
  have hmul : (S * u).coeff d = (SL * u).coeff d := by
    rw [← coeff_trunc_mul_trunc S u le_rfl le_rfl, htrunc,
      coeff_trunc_mul_trunc SL u le_rfl le_rfl]
  have hgeom : u + SL * u = ∑ m ∈ Finset.range (L + 1), u ^ (m + 1) := by
    simp only [SL, Finset.sum_mul, ← pow_succ]
    rw [Finset.sum_range_succ', pow_one, add_comm]
  have hLd : Nat.find (hu d) ≤ L := le_max_left _ _
  have hL1 : ∀ m ≥ L + 1, (u ^ (m + 1)).coeff d = 0 := fun m hm ↦
    Nat.find_spec (hu d) m (hLd.trans ((Nat.le_succ L).trans hm))
  rw [coeff_add, hmul, ← coeff_add, hgeom, coeff_sum,
    ← coeff_formalPosSum_eq_sum_range u hu hL1]

/-- Whenever the positive powers of `-p` vanish coefficientwise for large exponents at every
degree, `formalPosSum (-p) hp` is the two-sided quasi-inverse of `p` in
`OrePowerSeries σ δ hδ`. -/
theorem isQuasiInverse_formalPosSum_neg (p : OrePowerSeries σ δ hδ)
    (hp : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, ((-p) ^ (m + 1)).coeff d = 0) :
    IsQuasiInverse p (formalPosSum (-p) hp) := by
  let S := formalPosSum (-p) hp
  have hleft : -p + -p * S = S := add_mul_formalPosSum (-p) hp
  have hright : -p + S * -p = S := add_formalPosSum_mul (-p) hp
  rw [isQuasiInverse_iff]
  refine ⟨?_, ?_⟩
  · calc
      p + S + p * S = p + (-p + -p * S) + p * S := by rw [hleft]
      _ = 0 := by noncomm_ring
  · calc
      S + p + S * p = (-p + S * -p) + p + S * p := by rw [hright]
      _ = 0 := by noncomm_ring

/-- If an Ore polynomial `p₀` has a quasi-inverse `q₀` in `TauCeti.OreExtension σ δ` and the
positive powers of `-p₀` stabilize coefficientwise to `0`, then `ofOreExtension q₀` equals the
formal geometric series `formalPosSum (-ofOreExtension p₀) _`. -/
theorem ofOreExtension_eq_formalPosSum_of_isQuasiInverse
    {p₀ q₀ : OreExtension σ δ} (hq₀ : IsQuasiInverse p₀ q₀)
    (hp₀ : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, OreExtension.coeff ((-p₀) ^ (m + 1)) d = 0) :
    ofOreExtension (hδ := hδ) q₀ =
      formalPosSum (-ofOreExtension (hδ := hδ) p₀) (fun d ↦ by
        obtain ⟨M, hM⟩ := hp₀ d
        refine ⟨M, fun m hm ↦ ?_⟩
        rw [← map_neg, ← map_pow, coeff_ofOreExtension]
        exact hM m hm) := by
  have hq_ps : IsQuasiInverse (ofOreExtension (hδ := hδ) p₀) (ofOreExtension (hδ := hδ) q₀) :=
    hq₀.map (ofOreExtension (hδ := hδ)).toRingHom.toNonUnitalRingHom
  have hf_ps := isQuasiInverse_formalPosSum_neg (ofOreExtension (hδ := hδ) p₀) (fun d ↦ by
    obtain ⟨M, hM⟩ := hp₀ d
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [← map_neg, ← map_pow, coeff_ofOreExtension]
    exact hM m hm)
  exact isQuasiInverse_unique hq_ps hf_ps

/-- If `δ` is locally nilpotent, `p₀ ∈ Ring.jacobson (TauCeti.OreExtension σ δ)`, and the positive
powers of `-p₀` stabilize coefficientwise to `0` at every degree, then the formal geometric
quasi-inverse of `p₀` lies in the image of `R[x; σ, δ]`: there exists an Ore polynomial
quasi-inverse `q₀` of `p₀` above whose natural degree every stabilized partial sum of
`((-p₀) ^ i)_d` vanishes. -/
theorem exists_degree_bound_of_mem_jacobson
    (hδ : ∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0)
    {p₀ : OreExtension σ δ} (hp₀_jac : p₀ ∈ Ring.jacobson (OreExtension σ δ))
    (hp₀ : ∀ d : ℕ, ∃ M : ℕ, ∀ m ≥ M, OreExtension.coeff ((-p₀) ^ (m + 1)) d = 0) :
    ∃ q₀ : OreExtension σ δ,
      IsQuasiInverse p₀ q₀ ∧
        ∀ d : ℕ, q₀.natDegree < d →
          ∀ M : ℕ, (∀ i : ℕ, M < i → OreExtension.coeff ((-p₀) ^ i) d = 0) →
            ∑ i ∈ Finset.Icc 1 M, OreExtension.coeff ((-p₀) ^ i) d = 0 := by
  obtain ⟨q₀, hq₀⟩ := IsQuasiInvertible.of_mem_jacobson hp₀_jac
  refine ⟨q₀, hq₀, fun d hd M hM ↦ ?_⟩
  have hp_ps :
      ∀ r : ℕ, ∃ M : ℕ, ∀ m ≥ M, ((-ofOreExtension (hδ := hδ) p₀) ^ (m + 1)).coeff r = 0 :=
    fun r ↦ by
      obtain ⟨M', hM'⟩ := hp₀ r
      refine ⟨M', fun m hm ↦ ?_⟩
      rw [← map_neg, ← map_pow, coeff_ofOreExtension]
      exact hM' m hm
  have heq := ofOreExtension_eq_formalPosSum_of_isQuasiInverse (hδ := hδ) hq₀ hp₀
  have hcoeff := congrArg (fun f ↦ f.coeff d) heq
  rw [coeff_ofOreExtension, OreExtension.coeff_eq_zero_of_natDegree_lt hd,
    coeff_formalPosSum_eq_sum_Icc (-ofOreExtension (hδ := hδ) p₀) hp_ps (M := M) fun i hi ↦ by
      rw [← map_neg, ← map_pow, coeff_ofOreExtension]
      exact hM i hi] at hcoeff
  simpa only [← map_neg, ← map_pow, coeff_ofOreExtension] using hcoeff.symm

end RingAndAlgebra

end OrePowerSeries

end Papers.arxiv_2605_08100
