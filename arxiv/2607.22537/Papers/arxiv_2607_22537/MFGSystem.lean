/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alekos Cecchin, Luca Di Persio, Nicola
   Fraccarolo, "A uniqueness result for finite-state mean field games with non-separable
   Hamiltonian", arXiv:2607.22537, https://arxiv.org/abs/2607.22537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth

/-!
# Finite-State Mean Field Game System, Hamiltonian, and Uniqueness Assumptions

Formalization of the model setup, variational Hamiltonian derivation, coupled HJB–Kolmogorov
mean field game system, and uniqueness assumptions `(A1)`–`(A4)` from Alekos Cecchin,
Luca Di Persio, and Nicola Fraccarolo, *A uniqueness result for finite-state mean field games
with non-separable Hamiltonian* (`arXiv:2607.22537`, `Submission_arXiv.tex`).

## Main declarations

* **Metrics, finite differences, positive/negative parts, and sup-norm**:
  `Papers.arxiv_2607_22537.discreteRho`, `Papers.arxiv_2607_22537.l1Norm`,
  `Papers.arxiv_2607_22537.l1Dist`, `Papers.arxiv_2607_22537.finDiff`,
  `Papers.arxiv_2607_22537.finDiffVec`, `Papers.arxiv_2607_22537.negPart`,
  `Papers.arxiv_2607_22537.posPart`,
  `Papers.arxiv_2607_22537.half_negPart_sq_sub_add_negPart_mul_le`,
  `Papers.arxiv_2607_22537.le_half_negPart_sq_sub_add_negPart_mul`,
  `Papers.arxiv_2607_22537.gradSupNorm`.
* **Running control cost and Hamiltonian**:
  `Papers.arxiv_2607_22537.controlCost`, `Papers.arxiv_2607_22537.hamiltonianVariational`,
  `Papers.arxiv_2607_22537.hamiltonian`, `Papers.arxiv_2607_22537.isGreatest_hamiltonian`,
  `Papers.arxiv_2607_22537.hamiltonianVariational_eq_hamiltonian_iff`.
* **Mean field game system**: `Papers.arxiv_2607_22537.IsMFGSolution`.
* **Uniqueness assumptions `(A1)`–`(A4)` and Remark 1**:
  `Papers.arxiv_2607_22537.IsStrongL1Monotone`,
  `Papers.arxiv_2607_22537.IsMonotoneTerminalCost`, `Papers.arxiv_2607_22537.IsInteractionLip`,
  `Papers.arxiv_2607_22537.IsInteractionLip.nonneg_lb`,
  `Papers.arxiv_2607_22537.IsInteractionLip.le_const`,
  `Papers.arxiv_2607_22537.IsInteractionLip.abs_le_const`,
  `Papers.arxiv_2607_22537.IsUniquenessParamBound`,
  `Papers.arxiv_2607_22537.prodSqInteraction`,
  `Papers.arxiv_2607_22537.prodSqInteraction_isInteractionLip`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2607_22537.exists_isMFGSolution_assumptions_fin_two`,
  `Papers.arxiv_2607_22537.isInteractionLip_fin_one_neg`.

## Source correspondence

Read against `Submission_arXiv.tex` (`arXiv:2607.22537`):

* `\label{sec:model}` (lines 187–281): `discreteRho`, `l1Norm`, `l1Dist`, `finDiff`, `finDiffVec`,
  `negPart`, `posPart`, `gradSupNorm`, `controlCost`, `hamiltonianVariational`, `hamiltonian`,
  `isGreatest_hamiltonian`, `hamiltonianVariational_eq_hamiltonian_iff`, `IsMFGSolution`.
* `\label{sec:assumptions}` (`\label{ass:uniqueness}`, lines 284–316): `IsStrongL1Monotone`,
  `IsMonotoneTerminalCost`, `IsInteractionLip`, `IsUniquenessParamBound`, `prodSqInteraction`,
  `prodSqInteraction_isInteractionLip`.
* `\label{sec:uniqueness}` (line 498): `half_negPart_sq_sub_add_negPart_mul_le`,
  `le_half_negPart_sq_sub_add_negPart_mul`.

## Formalization Notes

In `\label{sec:uniqueness}` (line 498 of `Submission_arXiv.tex`), the inline statement of the
second negative-part quadratic inequality is printed with `\le`, whereas the deduction in
line 496 uses the reverse inequality `\ge`, formalized here as
`Papers.arxiv_2607_22537.le_half_negPart_sq_sub_add_negPart_mul`.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace Papers.arxiv_2607_22537

/-! ### Discrete metric -/

section DiscreteMetric

variable {S : Type*} [DecidableEq S]

/-- Discrete metric `discreteRho x y = 1` for `x ≠ y` and `0` for `x = y`. -/
def discreteRho (x y : S) : ℝ := if x ≠ y then 1 else 0

/-- Definitional unfolding of `discreteRho`. -/
theorem discreteRho_def (x y : S) : discreteRho x y = if x ≠ y then 1 else 0 := rfl

@[simp, grind =] theorem discreteRho_self (x : S) : discreteRho x x = 0 := by
  simp [discreteRho_def]

/-- Evaluation of `discreteRho` on distinct states. -/
theorem discreteRho_of_ne {x y : S} (h : x ≠ y) : discreteRho x y = 1 := by
  simp [discreteRho_def, h]

/-- Nonnegativity of `discreteRho`. -/
theorem discreteRho_nonneg (x y : S) : 0 ≤ discreteRho x y := by
  rw [discreteRho_def]; split_ifs <;> norm_num

/-- Upper bound `discreteRho x y ≤ 1`. -/
theorem discreteRho_le_one (x y : S) : discreteRho x y ≤ 1 := by
  rw [discreteRho_def]; split_ifs <;> norm_num

/-- Symmetry of `discreteRho`. -/
theorem discreteRho_symm (x y : S) : discreteRho x y = discreteRho y x := by
  rw [discreteRho_def, discreteRho_def]; by_cases h : x = y <;> simp [h, ne_comm]

/-- Triangle inequality for `discreteRho`. -/
theorem discreteRho_triangle (x y z : S) :
    discreteRho x z ≤ discreteRho x y + discreteRho y z := by
  rw [discreteRho_def, discreteRho_def, discreteRho_def]
  by_cases hxz : x = z
  · subst hxz; simp; split_ifs <;> norm_num
  · by_cases hxy : x = y
    · subst hxy; simp [hxz]
    · simp [hxz, hxy]; split_ifs <;> norm_num

end DiscreteMetric

/-! ### Discrete $L^1$ norm and distance on `EuclideanSpace ℝ S` -/

section L1Dist

variable {S : Type*} [Fintype S]

/-- Discrete $L^1$ norm `∑ x, |v x|` on `EuclideanSpace ℝ S`. -/
def l1Norm (v : EuclideanSpace ℝ S) : ℝ := ∑ x : S, |v x|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (v : EuclideanSpace ℝ S) : l1Norm v = ∑ x : S, |v x| := rfl

@[simp, grind =] theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ S) = 0 := by
  simp [l1Norm_def]

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (v : EuclideanSpace ℝ S) : 0 ≤ l1Norm v :=
  l1Norm_def v ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm v = 0` iff `v = 0`. -/
theorem l1Norm_eq_zero_iff {v : EuclideanSpace ℝ S} : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ abs_nonneg (v x)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero]
  exact ⟨fun h ↦ by ext x; simp [h x], fun h x ↦ by simp [h]⟩

/-- Symmetry of `l1Norm` under negation. -/
theorem l1Norm_neg (v : EuclideanSpace ℝ S) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm_def, abs_neg]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (u v : EuclideanSpace ℝ S) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_add_le (u x) (v x)

/-- Discrete $L^1$ distance `l1Norm (μ - μTilde)` on `EuclideanSpace ℝ S`. -/
def l1Dist (μ μTilde : EuclideanSpace ℝ S) : ℝ := l1Norm (μ - μTilde)

/-- Definitional unfolding of `l1Dist`. -/
theorem l1Dist_def (μ μTilde : EuclideanSpace ℝ S) :
    l1Dist μ μTilde = l1Norm (μ - μTilde) := rfl

/-- Coordinate-sum formula for `l1Dist`. -/
theorem l1Dist_eq_sum (μ μTilde : EuclideanSpace ℝ S) :
    l1Dist μ μTilde = ∑ x : S, |μ x - μTilde x| := by
  simp [l1Dist_def, l1Norm_def]

/-- Nonnegativity of `l1Dist`. -/
theorem l1Dist_nonneg (μ μTilde : EuclideanSpace ℝ S) : 0 ≤ l1Dist μ μTilde :=
  l1Dist_def μ μTilde ▸ l1Norm_nonneg (μ - μTilde)

@[simp, grind =] theorem l1Dist_self (μ : EuclideanSpace ℝ S) : l1Dist μ μ = 0 := by
  simp [l1Dist_def]

/-- Symmetry of `l1Dist`. -/
theorem l1Dist_symm (μ μTilde : EuclideanSpace ℝ S) : l1Dist μ μTilde = l1Dist μTilde μ := by
  rw [l1Dist_def, l1Dist_def, ← neg_sub μTilde μ, l1Norm_neg]

/-- Definiteness of `l1Dist`: `l1Dist μ μTilde = 0` iff `μ = μTilde`. -/
theorem l1Dist_eq_zero_iff {μ μTilde : EuclideanSpace ℝ S} : l1Dist μ μTilde = 0 ↔ μ = μTilde := by
  rw [l1Dist_def, l1Norm_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle (μ₁ μ₂ μ₃ : EuclideanSpace ℝ S) :
    l1Dist μ₁ μ₃ ≤ l1Dist μ₁ μ₂ + l1Dist μ₂ μ₃ := by
  simpa only [l1Dist_def, sub_add_sub_cancel] using l1Norm_add_le (μ₁ - μ₂) (μ₂ - μ₃)

/-- Any two distributions in `Convex.probSimplex S` have $L^1$ distance at most `2`. -/
theorem l1Dist_le_two_of_mem_probSimplex {μ μTilde : EuclideanSpace ℝ S}
    (hμ : μ ∈ Convex.probSimplex S) (hμTilde : μTilde ∈ Convex.probSimplex S) :
    l1Dist μ μTilde ≤ 2 := by
  have h1 := Convex.mem_probSimplex_iff.1 hμ
  have h2 := Convex.mem_probSimplex_iff.1 hμTilde
  rw [l1Dist_eq_sum]
  calc
    ∑ x : S, |μ x - μTilde x|
      ≤ ∑ x : S, (μ x + μTilde x) := Finset.sum_le_sum fun x _ ↦ by
        calc
          |μ x - μTilde x| ≤ |μ x| + |μTilde x| := abs_sub (μ x) (μTilde x)
          _ = μ x + μTilde x := by rw [abs_of_nonneg (h1.1 x), abs_of_nonneg (h2.1 x)]
    _ = ∑ x : S, μ x + ∑ x : S, μTilde x := Finset.sum_add_distrib
    _ = 2 := by rw [h1.2, h2.2]; norm_num

end L1Dist

/-! ### Finite differences -/

section FinDiff

variable {S : Type*}

/-- First finite difference `finDiff u y x = u y - u x` ($\Delta^y u(x)$). -/
def finDiff (u : S → ℝ) (y x : S) : ℝ := u y - u x

/-- Definitional unfolding of `finDiff`. -/
theorem finDiff_def (u : S → ℝ) (y x : S) : finDiff u y x = u y - u x := rfl

/-- Vector of finite differences `finDiffVec u x = fun y ↦ u y - u x` ($\Delta u(x)$). -/
def finDiffVec (u : S → ℝ) (x : S) : S → ℝ := fun y ↦ u y - u x

/-- Definitional unfolding of `finDiffVec`. -/
theorem finDiffVec_def (u : S → ℝ) (x : S) : finDiffVec u x = fun y ↦ u y - u x := rfl

@[simp, grind =] theorem finDiffVec_apply (u : S → ℝ) (x y : S) :
    finDiffVec u x y = finDiff u y x := rfl

@[simp, grind =] theorem finDiff_self (u : S → ℝ) (x : S) : finDiff u x x = 0 := by
  simp [finDiff_def]

/-- Antisymmetry of `finDiff`: `finDiff u y x = -finDiff u x y`. -/
theorem finDiff_skew (u : S → ℝ) (y x : S) : finDiff u y x = -finDiff u x y := by
  simp [finDiff_def]

/-- Linearity of `finDiff` under subtraction. -/
theorem finDiff_sub (u v : S → ℝ) (y x : S) :
    finDiff (fun z ↦ u z - v z) y x = finDiff u y x - finDiff v y x := by
  simp only [finDiff_def]; ring

end FinDiff

/-! ### Negative/positive parts and quadratic inequalities -/

section Parts

/-- Negative part `negPart p = max (-p) 0` ($p_-$). -/
def negPart (p : ℝ) : ℝ := max (-p) 0

/-- Positive part `posPart p = max p 0` ($p_+$). -/
def posPart (p : ℝ) : ℝ := max p 0

/-- Definitional unfolding of `negPart`. -/
theorem negPart_def (p : ℝ) : negPart p = max (-p) 0 := rfl

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (p : ℝ) : posPart p = max p 0 := rfl

@[simp, grind =] theorem negPart_zero : negPart 0 = 0 := by simp [negPart_def]

@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := by simp [posPart_def]

@[simp, grind =] theorem negPart_neg (p : ℝ) : negPart (-p) = posPart p := by
  simp [negPart_def, posPart_def]

@[simp, grind =] theorem posPart_neg (p : ℝ) : posPart (-p) = negPart p := by
  simp [negPart_def, posPart_def]

/-- Nonnegativity of `negPart`. -/
theorem negPart_nonneg (p : ℝ) : 0 ≤ negPart p :=
  negPart_def p ▸ le_max_right (-p) 0

/-- Nonnegativity of `posPart`. -/
theorem posPart_nonneg (p : ℝ) : 0 ≤ posPart p :=
  posPart_def p ▸ le_max_right p 0

/-- Decomposition `posPart p - negPart p = p`. -/
theorem posPart_sub_negPart (p : ℝ) : posPart p - negPart p = p := by
  rw [posPart_def, negPart_def]
  rcases le_total p 0 with hp | hp
  · rw [max_eq_right hp, max_eq_left (neg_nonneg.2 hp)]; ring
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.2 hp)]; ring

/-- Orthogonality of positive and negative parts: `negPart p * posPart p = 0`. -/
theorem negPart_mul_posPart (p : ℝ) : negPart p * posPart p = 0 := by
  rw [negPart_def, posPart_def]
  rcases le_total p 0 with hp | hp
  · rw [max_eq_right hp, mul_zero]
  · rw [max_eq_right (neg_nonpos.2 hp), zero_mul]

/-- Evaluation of `negPart` on `p ≤ 0`. -/
theorem negPart_of_nonpos {p : ℝ} (hp : p ≤ 0) : negPart p = -p := by
  rw [negPart_def, max_eq_left (neg_nonneg.2 hp)]

/-- Evaluation of `negPart` on `0 ≤ p`. -/
theorem negPart_of_nonneg {p : ℝ} (hp : 0 ≤ p) : negPart p = 0 := by
  rw [negPart_def, max_eq_right (neg_nonpos.2 hp)]

/-- Evaluation of `posPart` on `0 ≤ p`. -/
theorem posPart_of_nonneg {p : ℝ} (hp : 0 ≤ p) : posPart p = p := by
  rw [posPart_def, max_eq_left hp]

/-- Evaluation of `posPart` on `p ≤ 0`. -/
theorem posPart_of_nonpos {p : ℝ} (hp : p ≤ 0) : posPart p = 0 := by
  rw [posPart_def, max_eq_right hp]

/-- Relation between `negPart (finDiff u y x)` and `posPart (finDiff u x y)`. -/
theorem negPart_finDiff_eq_posPart {S : Type*} (u : S → ℝ) (y x : S) :
    negPart (finDiff u y x) = posPart (finDiff u x y) := by
  rw [finDiff_skew, negPart_neg]

/-- Relation between `posPart (finDiff u y x)` and `negPart (finDiff u x y)`. -/
theorem posPart_finDiff_eq_negPart {S : Type*} (u : S → ℝ) (y x : S) :
    posPart (finDiff u y x) = negPart (finDiff u x y) := by
  rw [finDiff_skew, posPart_neg]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  have hle (x y : ℝ) : max x 0 - max y 0 ≤ |x - y| := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left y 0, le_abs_self (x - y)])
      (by linarith [le_max_right y 0, abs_nonneg (x - y)])
  exact abs_sub_le_iff.2 ⟨hle a b, (hle b a).trans_eq (abs_sub_comm b a)⟩

/-- `1`-Lipschitz property of `negPart`. -/
theorem abs_negPart_sub_le (p q : ℝ) : |negPart p - negPart q| ≤ |p - q| := by
  rw [negPart_def, negPart_def]
  simpa only [neg_sub_neg, abs_sub_comm] using abs_max_zero_sub_le (-p) (-q)

/-- `1`-Lipschitz property of `posPart`. -/
theorem abs_posPart_sub_le (p q : ℝ) : |posPart p - posPart q| ≤ |p - q| := by
  rw [posPart_def, posPart_def]
  exact abs_max_zero_sub_le p q

/-- Splitting `|p - q|` by negative and positive parts. -/
theorem abs_sub_le_abs_negPart_sub_add_posPart_sub (p q : ℝ) :
    |p - q| ≤ |negPart p - negPart q| + |posPart p - posPart q| := by
  have heq : p - q = (posPart p - posPart q) - (negPart p - negPart q) := by
    have hp := posPart_sub_negPart p
    have hq := posPart_sub_negPart q
    linarith
  rw [heq]
  exact (abs_sub _ _).trans_eq (add_comm _ _)

/-- First quadratic inequality for `negPart`:
`(1/2) * p_-^2 - (1/2) * q_-^2 + p_- * (p - q) ≤ -(1/2) * (p_- - q_-)^2`. -/
theorem half_negPart_sq_sub_add_negPart_mul_le (p q : ℝ) :
    (1 / 2 : ℝ) * negPart p ^ 2 - (1 / 2 : ℝ) * negPart q ^ 2 + negPart p * (p - q) ≤
      -(1 / 2 : ℝ) * (negPart p - negPart q) ^ 2 := by
  have hpq : p - q = (posPart p - posPart q) - (negPart p - negPart q) := by
    linarith [posPart_sub_negPart p, posPart_sub_negPart q]
  have hid : (1 / 2 : ℝ) * negPart p ^ 2 - (1 / 2 : ℝ) * negPart q ^ 2 + negPart p * (p - q) +
      (1 / 2 : ℝ) * (negPart p - negPart q) ^ 2 =
      negPart p * posPart p - negPart p * posPart q := by
    rw [hpq]; ring
  rw [negPart_mul_posPart] at hid
  linarith [mul_nonneg (negPart_nonneg p) (posPart_nonneg q)]

/-- Second quadratic inequality for `negPart`:
`(1/2) * (p_- - q_-)^2 ≤ (1/2) * p_-^2 - (1/2) * q_-^2 + q_- * (p - q)`. -/
theorem le_half_negPart_sq_sub_add_negPart_mul (p q : ℝ) :
    (1 / 2 : ℝ) * (negPart p - negPart q) ^ 2 ≤
      (1 / 2 : ℝ) * negPart p ^ 2 - (1 / 2 : ℝ) * negPart q ^ 2 + negPart q * (p - q) := by
  have hpq : p - q = (posPart p - posPart q) - (negPart p - negPart q) := by
    linarith [posPart_sub_negPart p, posPart_sub_negPart q]
  have hid : (1 / 2 : ℝ) * negPart p ^ 2 - (1 / 2 : ℝ) * negPart q ^ 2 + negPart q * (p - q) -
      (1 / 2 : ℝ) * (negPart p - negPart q) ^ 2 =
      negPart q * posPart p - negPart q * posPart q := by
    rw [hpq]; ring
  rw [negPart_mul_posPart] at hid
  linarith [mul_nonneg (negPart_nonneg q) (posPart_nonneg p)]

end Parts

/-! ### Gradient sup-norm `gradSupNorm` -/

section GradSupNorm

variable {S : Type*}

/-- Uniform sup-norm of discrete finite differences `‖Δu‖_∞` over `t ∈ [0, T]` and `x, y ∈ S`. -/
def gradSupNorm (T : ℝ) (u : ℝ → S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ Set.Icc 0 T, ∃ x y : S, r = |finDiff (u t) y x|}

/-- Definitional unfolding of `gradSupNorm`. -/
theorem gradSupNorm_def (T : ℝ) (u : ℝ → S → ℝ) :
    gradSupNorm T u = sSup {r : ℝ | ∃ t ∈ Set.Icc 0 T, ∃ x y : S, r = |finDiff (u t) y x|} :=
  rfl

/-- Nonnegativity of `gradSupNorm`. -/
theorem gradSupNorm_nonneg (T : ℝ) (u : ℝ → S → ℝ) : 0 ≤ gradSupNorm T u :=
  gradSupNorm_def T u ▸ Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma bddAbove_gradSupNorm_set [Finite S] {T : ℝ} {u : ℝ → S → ℝ}
    (hu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T)) :
    BddAbove {r : ℝ | ∃ t ∈ Set.Icc 0 T, ∃ x y : S, r = |finDiff (u t) y x|} := by
  have : Fintype S := Fintype.ofFinite S
  have hpair (p : S × S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, |finDiff (u t) p.2 p.1| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
      (show ContinuousOn (fun t ↦ |finDiff (u t) p.2 p.1|) (Set.Icc 0 T) by
        simpa only [finDiff_def] using ((hu p.2).fun_sub (hu p.1)).abs)
    exact ⟨max M₀ 0, le_max_right M₀ 0, fun t ht ↦
      (hM₀ ⟨t, ht, rfl⟩).trans (le_max_left M₀ 0)⟩
  choose M hM_nonneg hM_le using hpair
  refine ⟨∑ p : S × S, M p, ?_⟩
  rintro _ ⟨t, ht, x, y, rfl⟩
  exact (hM_le (x, y) t ht).trans
    (Finset.single_le_sum (fun p _ ↦ hM_nonneg p) (Finset.mem_univ (x, y)))

/-- Pointwise bound `|finDiff (u t) y x| ≤ gradSupNorm T u` when `u` is continuous on `[0, T]`. -/
theorem abs_finDiff_le_gradSupNorm [Finite S] {T : ℝ} {u : ℝ → S → ℝ}
    (hu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (y x : S) :
    |finDiff (u t) y x| ≤ gradSupNorm T u := by
  rw [gradSupNorm_def]
  exact le_csSup (bddAbove_gradSupNorm_set hu) ⟨t, ht, x, y, rfl⟩

/-- Upper bound criterion for `gradSupNorm`. -/
theorem gradSupNorm_le_of_forall {T : ℝ} {u : ℝ → S → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ t ∈ Set.Icc 0 T, ∀ x y : S, |finDiff (u t) y x| ≤ C) :
    gradSupNorm T u ≤ C :=
  gradSupNorm_def T u ▸ Real.sSup_le (fun _ ⟨t, ht, x, y, hr⟩ ↦ hr ▸ hle t ht x y) hC

end GradSupNorm

/-! ### Running control cost and Hamiltonian -/

section Hamiltonian

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Running control cost `controlCost x a = (1 / 2) * ∑ y ≠ x, (a y)^2`. -/
def controlCost (x : S) (a : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ Finset.univ.erase x, (a y) ^ 2

/-- Definitional unfolding of `controlCost`. -/
theorem controlCost_def (x : S) (a : S → ℝ) :
    controlCost x a = (1 / 2 : ℝ) * ∑ y ∈ Finset.univ.erase x, (a y) ^ 2 := rfl

/-- Nonnegativity of `controlCost`. -/
theorem controlCost_nonneg (x : S) (a : S → ℝ) : 0 ≤ controlCost x a := by
  rw [controlCost_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variational objective maximized over nonnegative jump controls `a` in the Hamiltonian. -/
def hamiltonianVariational (x : S) (bval : ℝ) (p a : S → ℝ) : ℝ :=
  -∑ y ∈ Finset.univ.erase x, (a y + bval) * p y -
    (1 / 2 : ℝ) * ∑ y ∈ Finset.univ.erase x, (a y) ^ 2

/-- Definitional unfolding of `hamiltonianVariational`. -/
theorem hamiltonianVariational_def (x : S) (bval : ℝ) (p a : S → ℝ) :
    hamiltonianVariational x bval p a =
      -∑ y ∈ Finset.univ.erase x, (a y + bval) * p y -
        (1 / 2 : ℝ) * ∑ y ∈ Finset.univ.erase x, (a y) ^ 2 := rfl

/-- Closed-form Hamiltonian `H(x, μ, p) = ∑ y ≠ x, ((1 / 2) * (p y)_-^2 - b(x, μ) * p y)`. -/
def hamiltonian (x : S) (b : S → EuclideanSpace ℝ S → ℝ) (μ : EuclideanSpace ℝ S)
    (p : S → ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, ((1 / 2 : ℝ) * (negPart (p y)) ^ 2 - b x μ * p y)

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (x : S) (b : S → EuclideanSpace ℝ S → ℝ) (μ : EuclideanSpace ℝ S)
    (p : S → ℝ) :
    hamiltonian x b μ p =
      ∑ y ∈ Finset.univ.erase x, ((1 / 2 : ℝ) * (negPart (p y)) ^ 2 - b x μ * p y) := rfl

private lemma hamiltonian_sub_hamiltonianVariational (x : S)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : EuclideanSpace ℝ S) (p a : S → ℝ) :
    hamiltonian x b μ p - hamiltonianVariational x (b x μ) p a =
      ∑ y ∈ Finset.univ.erase x,
        ((1 / 2 : ℝ) * (a y - negPart (p y)) ^ 2 + a y * posPart (p y)) := by
  rw [hamiltonian_def, hamiltonianVariational_def, sub_sub_eq_add_sub,
    sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp : p y = posPart (p y) - negPart (p y) := (posPart_sub_negPart (p y)).symm
  linear_combination (a y) * hp

/-- Variational attainment of the Hamiltonian: `hamiltonian x b μ p` is the greatest value of
`hamiltonianVariational x (b x μ) p a` over controls `a` satisfying `∀ y ≠ x, 0 ≤ a y`. -/
theorem isGreatest_hamiltonian (x : S) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : EuclideanSpace ℝ S) (p : S → ℝ) :
    IsGreatest
      {r : ℝ | ∃ a : S → ℝ, (∀ y, y ≠ x → 0 ≤ a y) ∧ r = hamiltonianVariational x (b x μ) p a}
      (hamiltonian x b μ p) := by
  refine ⟨⟨fun y ↦ negPart (p y), fun y _ ↦ negPart_nonneg (p y), ?_⟩, ?_⟩
  · have hdiff := hamiltonian_sub_hamiltonianVariational x b μ p (fun y ↦ negPart (p y))
    have hzero :
        ∑ y ∈ Finset.univ.erase x,
          ((1 / 2 : ℝ) * (negPart (p y) - negPart (p y)) ^ 2 +
            negPart (p y) * posPart (p y)) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, negPart_mul_posPart]
    linarith
  · rintro r ⟨a, ha, rfl⟩
    have hdiff := hamiltonian_sub_hamiltonianVariational x b μ p a
    have hnonneg :
        0 ≤ ∑ y ∈ Finset.univ.erase x,
          ((1 / 2 : ℝ) * (a y - negPart (p y)) ^ 2 + a y * posPart (p y)) := by
      refine Finset.sum_nonneg fun y hy ↦ add_nonneg ?_ ?_
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
      · exact mul_nonneg (ha y (Finset.ne_of_mem_erase hy)) (posPart_nonneg (p y))
    linarith

/-- Characterization of optimal controls in the variational Hamiltonian: for `a` with
`∀ y ≠ x, 0 ≤ a y`, `hamiltonianVariational x (b x μ) p a = hamiltonian x b μ p` iff
`∀ y ≠ x, a y = negPart (p y)`. -/
theorem hamiltonianVariational_eq_hamiltonian_iff (x : S)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : EuclideanSpace ℝ S) (p a : S → ℝ)
    (ha : ∀ y, y ≠ x → 0 ≤ a y) :
    hamiltonianVariational x (b x μ) p a = hamiltonian x b μ p ↔
      ∀ y, y ≠ x → a y = negPart (p y) := by
  have hdiff := hamiltonian_sub_hamiltonianVariational x b μ p a
  have hterm_nonneg : ∀ y ∈ Finset.univ.erase x,
      0 ≤ (1 / 2 : ℝ) * (a y - negPart (p y)) ^ 2 + a y * posPart (p y) := fun y hy ↦
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (ha y (Finset.ne_of_mem_erase hy)) (posPart_nonneg (p y)))
  constructor
  · intro heq y hy
    have hsum0 :
        ∑ z ∈ Finset.univ.erase x,
          ((1 / 2 : ℝ) * (a z - negPart (p z)) ^ 2 + a z * posPart (p z)) = 0 := by
      linarith
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum0 y
      (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)
    have h1 : 0 ≤ (1 / 2 : ℝ) * (a y - negPart (p y)) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have h2 : 0 ≤ a y * posPart (p y) := mul_nonneg (ha y hy) (posPart_nonneg (p y))
    have hsq0 : (a y - negPart (p y)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  · intro hopt
    have hsum0 :
        ∑ y ∈ Finset.univ.erase x,
          ((1 / 2 : ℝ) * (a y - negPart (p y)) ^ 2 + a y * posPart (p y)) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [hopt y (Finset.ne_of_mem_erase hy), sub_self, zero_pow two_ne_zero, mul_zero,
        zero_add, negPart_mul_posPart]
    linarith

end Hamiltonian

/-! ### Mean field game system -/

section MFGSystem

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Classical solution `(u, μ)` on `[0, T]` to the finite-state mean field game system
`\eqref{eqn:MFG system}` with running cost `f`, terminal cost `g`, interaction rate `b`,
and initial distribution `μ₀`. -/
def IsMFGSolution (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ₀ : EuclideanSpace ℝ S) (u : ℝ → S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) : Prop :=
  (∀ t ∈ Set.Icc 0 T, μ t ∈ Convex.probSimplex S) ∧
    (∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T)) ∧
    ContinuousOn μ (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : S,
      HasDerivAt (fun s ↦ u s x) (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) t) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : S,
      HasDerivAt (fun s ↦ μ s x)
        (∑ y ∈ Finset.univ.erase x,
          (μ t y * (negPart (finDiff (u t) x y) + b y (μ t)) -
            μ t x * (negPart (finDiff (u t) y x) + b x (μ t)))) t) ∧
    (∀ x : S, u T x = g x (μ T)) ∧
    μ 0 = μ₀

/-- Definitional characterization of `IsMFGSolution`. -/
theorem isMFGSolution_def (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ₀ : EuclideanSpace ℝ S) (u : ℝ → S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) :
    IsMFGSolution T f g b μ₀ u μ =
      ((∀ t ∈ Set.Icc 0 T, μ t ∈ Convex.probSimplex S) ∧
        (∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T)) ∧
        ContinuousOn μ (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : S,
          HasDerivAt (fun s ↦ u s x)
            (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : S,
          HasDerivAt (fun s ↦ μ s x)
            (∑ y ∈ Finset.univ.erase x,
              (μ t y * (negPart (finDiff (u t) x y) + b y (μ t)) -
                μ t x * (negPart (finDiff (u t) y x) + b x (μ t)))) t) ∧
        (∀ x : S, u T x = g x (μ T)) ∧
        μ 0 = μ₀) := rfl

@[simp, grind =] theorem isMFGSolution_iff {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ₀ : EuclideanSpace ℝ S} {u : ℝ → S → ℝ} {μ : ℝ → EuclideanSpace ℝ S} :
    IsMFGSolution T f g b μ₀ u μ ↔
      (∀ t ∈ Set.Icc 0 T, μ t ∈ Convex.probSimplex S) ∧
        (∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Icc 0 T)) ∧
        ContinuousOn μ (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : S,
          HasDerivAt (fun s ↦ u s x)
            (hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : S,
          HasDerivAt (fun s ↦ μ s x)
            (∑ y ∈ Finset.univ.erase x,
              (μ t y * (negPart (finDiff (u t) x y) + b y (μ t)) -
                μ t x * (negPart (finDiff (u t) y x) + b x (μ t)))) t) ∧
        (∀ x : S, u T x = g x (μ T)) ∧
        μ 0 = μ₀ := Iff.rfl

end MFGSystem

/-! ### Uniqueness assumptions `(A1)`–`(A4)` and Remark 1 -/

section Assumptions

/-- Assumption `(A1)`: strong $L^1$ monotonicity of the running cost `f` with modulus `Cf ≥ 0`. -/
def IsStrongL1Monotone {S : Type*} [Fintype S]
    (f : S → EuclideanSpace ℝ S → ℝ) (Cf : ℝ) : Prop :=
  0 ≤ Cf ∧ ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
    Cf * l1Dist μ μTilde ^ 2 ≤ ∑ x : S, (f x μ - f x μTilde) * (μ x - μTilde x)

/-- Definitional characterization of `IsStrongL1Monotone`. -/
theorem isStrongL1Monotone_def {S : Type*} [Fintype S]
    (f : S → EuclideanSpace ℝ S → ℝ) (Cf : ℝ) :
    IsStrongL1Monotone f Cf =
      (0 ≤ Cf ∧ ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
        Cf * l1Dist μ μTilde ^ 2 ≤ ∑ x : S, (f x μ - f x μTilde) * (μ x - μTilde x)) := rfl

@[simp, grind =] theorem isStrongL1Monotone_iff {S : Type*} [Fintype S]
    {f : S → EuclideanSpace ℝ S → ℝ} {Cf : ℝ} :
    IsStrongL1Monotone f Cf ↔
      0 ≤ Cf ∧ ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
        Cf * l1Dist μ μTilde ^ 2 ≤ ∑ x : S, (f x μ - f x μTilde) * (μ x - μTilde x) := Iff.rfl

/-- Assumption `(A2)`: Lasry–Lions monotonicity of the terminal cost `g`. -/
def IsMonotoneTerminalCost {S : Type*} [Fintype S]
    (g : S → EuclideanSpace ℝ S → ℝ) : Prop :=
  ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
    0 ≤ ∑ x : S, (g x μ - g x μTilde) * (μ x - μTilde x)

/-- Definitional characterization of `IsMonotoneTerminalCost`. -/
theorem isMonotoneTerminalCost_def {S : Type*} [Fintype S]
    (g : S → EuclideanSpace ℝ S → ℝ) :
    IsMonotoneTerminalCost g =
      (∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
        0 ≤ ∑ x : S, (g x μ - g x μTilde) * (μ x - μTilde x)) := rfl

@[simp, grind =] theorem isMonotoneTerminalCost_iff {S : Type*} [Fintype S]
    {g : S → EuclideanSpace ℝ S → ℝ} :
    IsMonotoneTerminalCost g ↔
      ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
        0 ≤ ∑ x : S, (g x μ - g x μTilde) * (μ x - μTilde x) := Iff.rfl

/-- Assumption `(A3)`: nonnegativity and weighted $L^1$-Lipschitz continuity of the interaction
rate `b` with constant `Lb`. -/
def IsInteractionLip {S : Type*} [Fintype S] [DecidableEq S]
    (b : S → EuclideanSpace ℝ S → ℝ) (Lb : ℝ) : Prop :=
  (∀ x : S, ∀ μ ∈ Convex.probSimplex S, 0 ≤ b x μ) ∧
    ∀ x : S, ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
      |b x μ - b x μTilde| ≤
        Lb * (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μTilde z) *
          l1Dist μ μTilde

/-- Definitional characterization of `IsInteractionLip`. -/
theorem isInteractionLip_def {S : Type*} [Fintype S] [DecidableEq S]
    (b : S → EuclideanSpace ℝ S → ℝ) (Lb : ℝ) :
    IsInteractionLip b Lb =
      ((∀ x : S, ∀ μ ∈ Convex.probSimplex S, 0 ≤ b x μ) ∧
        ∀ x : S, ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
          |b x μ - b x μTilde| ≤
            Lb * (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μTilde z) *
              l1Dist μ μTilde) := rfl

@[simp, grind =] theorem isInteractionLip_iff {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ} :
    IsInteractionLip b Lb ↔
      (∀ x : S, ∀ μ ∈ Convex.probSimplex S, 0 ≤ b x μ) ∧
        ∀ x : S, ∀ μ ∈ Convex.probSimplex S, ∀ μTilde ∈ Convex.probSimplex S,
          |b x μ - b x μTilde| ≤
            Lb * (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μTilde z) *
              l1Dist μ μTilde := Iff.rfl

/-- Nonnegativity of `b x μ` on `Convex.probSimplex S` from `IsInteractionLip b Lb`. -/
theorem IsInteractionLip.nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ} (hb : IsInteractionLip b Lb)
    (x : S) {μ : EuclideanSpace ℝ S} (hμ : μ ∈ Convex.probSimplex S) : 0 ≤ b x μ :=
  (isInteractionLip_iff.1 hb).1 x μ hμ

/-- Weighted $L^1$-Lipschitz bound from `IsInteractionLip b Lb`. -/
theorem IsInteractionLip.abs_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ} (hb : IsInteractionLip b Lb)
    (x : S) {μ μTilde : EuclideanSpace ℝ S}
    (hμ : μ ∈ Convex.probSimplex S) (hμTilde : μTilde ∈ Convex.probSimplex S) :
    |b x μ - b x μTilde| ≤
      Lb * (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μTilde z) *
        l1Dist μ μTilde :=
  (isInteractionLip_iff.1 hb).2 x μ hμ μTilde hμTilde

/-- When the state space has at least two elements, any constant `Lb` satisfying
`IsInteractionLip b Lb` is nonnegative. -/
theorem IsInteractionLip.nonneg_lb {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ}
    (hb : IsInteractionLip b Lb) (hcard : 1 < Fintype.card S) : 0 ≤ Lb := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 hcard
  have : Nonempty S := ⟨x⟩
  let μ : EuclideanSpace ℝ S := Convex.simplexBarycenter S
  let μTilde : EuclideanSpace ℝ S := WithLp.toLp 2 (fun z : S ↦ if z = y then (1 : ℝ) else 0)
  have hμ : μ ∈ Convex.probSimplex S := Convex.simplexBarycenter_mem_probSimplex
  have hμTilde : μTilde ∈ Convex.probSimplex S := by
    rw [Convex.mem_probSimplex_iff]
    refine ⟨fun z ↦ by dsimp [μTilde]; split_ifs <;> norm_num, ?_⟩
    simp [μTilde]
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hprod_pos : 0 < ∏ z ∈ Finset.univ.erase x, μ z :=
    Finset.prod_pos fun z _ ↦ by
      simp only [μ, Convex.simplexBarycenter_apply]
      exact inv_pos.2 hcard_pos
  have hprod_nonneg : 0 ≤ ∏ z ∈ Finset.univ.erase x, μTilde z :=
    Finset.prod_nonneg fun z _ ↦ (Convex.mem_probSimplex_iff.1 hμTilde).1 z
  have hsum_pos :
      0 < ∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μTilde z := by linarith
  have hne : μ ≠ μTilde := by
    intro heq
    have hy_eq : μ y = μTilde y := congrArg (fun v : EuclideanSpace ℝ S ↦ v y) heq
    have hμy : μ y = (Fintype.card S : ℝ)⁻¹ := Convex.simplexBarycenter_apply y
    have hμTy : μTilde y = 1 := by change (if y = y then (1 : ℝ) else 0) = 1; simp
    rw [hμy, hμTy] at hy_eq
    have hcard_one : (Fintype.card S : ℝ) = 1 := by
      rw [← inv_inv (Fintype.card S : ℝ), hy_eq, inv_one]
    have : (1 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hcard
    linarith
  have hdist_pos : 0 < l1Dist μ μTilde :=
    lt_of_le_of_ne (l1Dist_nonneg μ μTilde) (Ne.symm (mt l1Dist_eq_zero_iff.1 hne))
  have hlip := (isInteractionLip_iff.1 hb).2 x μ hμ μTilde hμTilde
  have hnonneg : 0 ≤ Lb * (∏ z ∈ Finset.univ.erase x, μ z +
      ∏ z ∈ Finset.univ.erase x, μTilde z) * l1Dist μ μTilde :=
    (abs_nonneg _).trans hlip
  have hfactor :
      0 < (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μTilde z) *
        l1Dist μ μTilde :=
    mul_pos hsum_pos hdist_pos
  rw [mul_assoc] at hnonneg
  exact nonneg_of_mul_nonneg_left hnonneg hfactor

/-- Explicit barycenter-anchored uniform upper bound on `b x μ` over `Convex.probSimplex S`. -/
theorem IsInteractionLip.le_barycenter_add {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ}
    (hb : IsInteractionLip b Lb) (x : S) {μ : EuclideanSpace ℝ S}
    (hμ : μ ∈ Convex.probSimplex S) :
    b x μ ≤ b x (Convex.simplexBarycenter S) + 4 * max Lb 0 := by
  have : Nonempty S := ⟨x⟩
  let μ₀ : EuclideanSpace ℝ S := Convex.simplexBarycenter S
  have hμ₀ : μ₀ ∈ Convex.probSimplex S := Convex.simplexBarycenter_mem_probSimplex
  by_cases hcard : 1 < Fintype.card S
  · have hLb : 0 ≤ Lb := hb.nonneg_lb hcard
    have h1 := Convex.mem_probSimplex_iff.1 hμ
    have h0 := Convex.mem_probSimplex_iff.1 hμ₀
    have hp1 : ∏ z ∈ Finset.univ.erase x, μ z ≤ 1 := Finset.prod_le_one₀
      (fun z _ ↦ h1.1 z) (fun z _ ↦ Convex.coord_le_one_of_mem_probSimplex hμ z)
    have hp0 : ∏ z ∈ Finset.univ.erase x, μ₀ z ≤ 1 := Finset.prod_le_one₀
      (fun z _ ↦ h0.1 z) (fun z _ ↦ Convex.coord_le_one_of_mem_probSimplex hμ₀ z)
    have hdist : l1Dist μ μ₀ ≤ 2 := l1Dist_le_two_of_mem_probSimplex hμ hμ₀
    have hlip := hb.abs_sub_le x hμ hμ₀
    have hsum_nonneg :
        0 ≤ ∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μ₀ z :=
      add_nonneg (Finset.prod_nonneg fun z _ ↦ h1.1 z) (Finset.prod_nonneg fun z _ ↦ h0.1 z)
    have hbd : Lb * (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μ₀ z) *
        l1Dist μ μ₀ ≤ 4 * Lb := by
      have hmul1 :
          Lb * (∏ z ∈ Finset.univ.erase x, μ z + ∏ z ∈ Finset.univ.erase x, μ₀ z) ≤ 2 * Lb := by
        nlinarith
      nlinarith [l1Dist_nonneg μ μ₀]
    rw [max_eq_left hLb]
    linarith [(le_abs_self (b x μ - b x μ₀)).trans (hlip.trans hbd)]
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 hcard)
    have heq : μ = μ₀ := by
      ext z
      have h1 := (Convex.mem_probSimplex_iff.1 hμ).2
      have h0 := (Convex.mem_probSimplex_iff.1 hμ₀).2
      have hsum (ν : EuclideanSpace ℝ S) : ∑ y : S, ν y = ν z :=
        Finset.sum_eq_single z (fun y _ hy ↦ absurd (Subsingleton.elim y z) hy)
          (fun hz ↦ absurd (Finset.mem_univ z) hz)
      linarith [hsum μ, hsum μ₀]
    rw [heq]; linarith [le_max_right Lb 0]

/-- Uniform upper bound on `b x μ` for `x : S` and `μ ∈ Convex.probSimplex S`. -/
theorem IsInteractionLip.le_const {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ} (hb : IsInteractionLip b Lb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S, ∀ μ ∈ Convex.probSimplex S, b x μ ≤ C := by
  refine ⟨(∑ y : S, b y (Convex.simplexBarycenter S)) + 4 * max Lb 0, ?_, fun x μ hμ ↦ ?_⟩
  · by_cases hne : Nonempty S
    · have h0 := Convex.simplexBarycenter_mem_probSimplex (ι := S)
      have hsum : 0 ≤ ∑ y : S, b y (Convex.simplexBarycenter S) :=
        Finset.sum_nonneg fun y _ ↦ (isInteractionLip_iff.1 hb).1 y _ h0
      linarith [le_max_right Lb 0]
    · have : IsEmpty S := not_nonempty_iff.1 hne
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      linarith [le_max_right Lb 0]
  · have : Nonempty S := ⟨x⟩
    have h0 := Convex.simplexBarycenter_mem_probSimplex (ι := S)
    have hle := hb.le_barycenter_add x hμ
    have hsingle : b x (Convex.simplexBarycenter S) ≤ ∑ y : S, b y (Convex.simplexBarycenter S) :=
      Finset.single_le_sum (fun y _ ↦ (isInteractionLip_iff.1 hb).1 y _ h0) (Finset.mem_univ x)
    linarith

/-- Uniform absolute bound on `|b x μ|` for `x : S` and `μ ∈ Convex.probSimplex S`. -/
theorem IsInteractionLip.abs_le_const {S : Type*} [Fintype S] [DecidableEq S]
    {b : S → EuclideanSpace ℝ S → ℝ} {Lb : ℝ} (hb : IsInteractionLip b Lb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S, ∀ μ ∈ Convex.probSimplex S, |b x μ| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := hb.le_const
  refine ⟨C, hC, fun x μ hμ ↦ ?_⟩
  rw [abs_of_nonneg ((isInteractionLip_iff.1 hb).1 x μ hμ)]
  exact hbd x μ hμ

/-- Assumption `(A4)`: quantitative strong monotonicity threshold ensuring uniqueness. -/
def IsUniquenessParamBound (S : Type*) [Fintype S] (Cf Lb gradU : ℝ) : Prop :=
  Cf > (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (9 * Lb ^ 2 + 2 * gradU * Lb)

/-- Definitional characterization of `IsUniquenessParamBound`. -/
theorem isUniquenessParamBound_def (S : Type*) [Fintype S] (Cf Lb gradU : ℝ) :
    IsUniquenessParamBound S Cf Lb gradU =
      (Cf > (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) *
        (9 * Lb ^ 2 + 2 * gradU * Lb)) := rfl

@[simp, grind =] theorem isUniquenessParamBound_iff {S : Type*} [Fintype S]
    {Cf Lb gradU : ℝ} :
    IsUniquenessParamBound S Cf Lb gradU ↔
      Cf > (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) *
        (9 * Lb ^ 2 + 2 * gradU * Lb) := Iff.rfl

/-- Remark 1 interaction function `b(x, μ) = (∏_{y ≠ x} μ(y))^2`. -/
def prodSqInteraction {S : Type*} [Fintype S] [DecidableEq S]
    (x : S) (μ : EuclideanSpace ℝ S) : ℝ :=
  (∏ y ∈ Finset.univ.erase x, μ y) ^ 2

/-- Definitional unfolding of `prodSqInteraction`. -/
theorem prodSqInteraction_def {S : Type*} [Fintype S] [DecidableEq S]
    (x : S) (μ : EuclideanSpace ℝ S) :
    prodSqInteraction x μ = (∏ y ∈ Finset.univ.erase x, μ y) ^ 2 := rfl

/-- Nonnegativity of `prodSqInteraction`. -/
theorem prodSqInteraction_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (x : S) (μ : EuclideanSpace ℝ S) : 0 ≤ prodSqInteraction x μ :=
  prodSqInteraction_def x μ ▸ sq_nonneg _

private lemma abs_prod_sub_prod_le_sum_abs_sub {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    have haw : 0 ≤ a w ∧ a w ≤ 1 := ha w (Finset.mem_insert_self w s)
    have hbw : 0 ≤ b w ∧ b w ≤ 1 := hb w (Finset.mem_insert_self w s)
    have has : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hbs : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hprod_le : |∏ i ∈ s, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi ↦ (has i hi).1)]
      exact Finset.prod_le_one₀ (fun i hi ↦ (has i hi).1) (fun i hi ↦ (has i hi).2)
    have hbw_abs : |b w| ≤ 1 := by rw [abs_of_nonneg hbw.1]; exact hbw.2
    rw [Finset.prod_insert hw, Finset.prod_insert hw, Finset.sum_insert hw,
      show a w * ∏ i ∈ s, a i - b w * ∏ i ∈ s, b i =
        (a w - b w) * ∏ i ∈ s, a i + b w * (∏ i ∈ s, a i - ∏ i ∈ s, b i) by ring]
    calc
      |(a w - b w) * ∏ i ∈ s, a i + b w * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a w - b w) * ∏ i ∈ s, a i| + |b w * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a w - b w| * |∏ i ∈ s, a i| + |b w| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a w - b w| * 1 + 1 * ∑ i ∈ s, |a i - b i| := by gcongr; exact ih has hbs
      _ = |a w - b w| + ∑ i ∈ s, |a i - b i| := by ring

/-- Remark 1: `prodSqInteraction` satisfies Assumption `(A3)` with Lipschitz constant `1`. -/
theorem prodSqInteraction_isInteractionLip {S : Type*} [Fintype S] [DecidableEq S] :
    IsInteractionLip (prodSqInteraction (S := S)) 1 := by
  refine isInteractionLip_iff.2
    ⟨fun x _ _ ↦ prodSqInteraction_nonneg x _, fun x μ hμ μTilde hμTilde ↦ ?_⟩
  have h1 := Convex.mem_probSimplex_iff.1 hμ
  have h2 := Convex.mem_probSimplex_iff.1 hμTilde
  have ha : ∀ z ∈ Finset.univ.erase x, 0 ≤ μ z ∧ μ z ≤ 1 :=
    fun z _ ↦ ⟨h1.1 z, Convex.coord_le_one_of_mem_probSimplex hμ z⟩
  have hb : ∀ z ∈ Finset.univ.erase x, 0 ≤ μTilde z ∧ μTilde z ≤ 1 :=
    fun z _ ↦ ⟨h2.1 z, Convex.coord_le_one_of_mem_probSimplex hμTilde z⟩
  have hprod1_nonneg : 0 ≤ ∏ z ∈ Finset.univ.erase x, μ z :=
    Finset.prod_nonneg fun z _ ↦ h1.1 z
  have hprod2_nonneg : 0 ≤ ∏ z ∈ Finset.univ.erase x, μTilde z :=
    Finset.prod_nonneg fun z _ ↦ h2.1 z
  have hsum_abs :
      |∏ z ∈ Finset.univ.erase x, μ z - ∏ z ∈ Finset.univ.erase x, μTilde z| ≤
        l1Dist μ μTilde := by
    refine (abs_prod_sub_prod_le_sum_abs_sub (Finset.univ.erase x) μ μTilde ha hb).trans ?_
    rw [l1Dist_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
      fun _ _ _ ↦ abs_nonneg _
  rw [prodSqInteraction_def, prodSqInteraction_def, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg hprod1_nonneg hprod2_nonneg), one_mul]
  exact mul_le_mul_of_nonneg_left hsum_abs (add_nonneg hprod1_nonneg hprod2_nonneg)

/-- Shifted and nonnegatively scaled Remark 1 interaction `κ + c * prodSqInteraction x μ`
satisfies Assumption `(A3)` with constant `c` whenever `0 ≤ κ` and `0 ≤ c`. -/
theorem const_add_mul_prodSqInteraction_isInteractionLip {S : Type*} [Fintype S] [DecidableEq S]
    {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    IsInteractionLip (fun (x : S) (μ : EuclideanSpace ℝ S) ↦ κ + c * prodSqInteraction x μ) c := by
  have hbase : IsInteractionLip (prodSqInteraction (S := S)) 1 :=
    prodSqInteraction_isInteractionLip
  refine isInteractionLip_iff.2 ⟨fun x μ hμ ↦ ?_, fun x μ hμ μTilde hμTilde ↦ ?_⟩
  · exact add_nonneg hκ (mul_nonneg hc (hbase.nonneg x hμ))
  · have hlip := hbase.abs_sub_le x hμ hμTilde
    rw [one_mul] at hlip
    have heq :
        (κ + c * prodSqInteraction x μ) - (κ + c * prodSqInteraction x μTilde) =
          c * (prodSqInteraction x μ - prodSqInteraction x μTilde) := by ring
    rw [heq, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlip hc

/-- Shifted and arbitrarily scaled Remark 1 interaction `κ + c * prodSqInteraction x μ`
satisfies Assumption `(A3)` with constant `|c|` whenever it is nonnegative on
`Convex.probSimplex S`. -/
theorem const_add_mul_prodSqInteraction_isInteractionLip_abs
    {S : Type*} [Fintype S] [DecidableEq S] {κ c : ℝ}
    (hnonneg : ∀ x : S, ∀ μ ∈ Convex.probSimplex S, 0 ≤ κ + c * prodSqInteraction x μ) :
    IsInteractionLip
      (fun (x : S) (μ : EuclideanSpace ℝ S) ↦ κ + c * prodSqInteraction x μ) |c| := by
  have hbase : IsInteractionLip (prodSqInteraction (S := S)) 1 :=
    prodSqInteraction_isInteractionLip
  refine isInteractionLip_iff.2 ⟨hnonneg, fun x μ hμ μTilde hμTilde ↦ ?_⟩
  have hlip := hbase.abs_sub_le x hμ hμTilde
  rw [one_mul] at hlip
  have heq :
      (κ + c * prodSqInteraction x μ) - (κ + c * prodSqInteraction x μTilde) =
        c * (prodSqInteraction x μ - prodSqInteraction x μTilde) := by ring
  rw [heq, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlip (abs_nonneg c)

end Assumptions

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: a stationary two-state MFG system with nonlinear interaction
`b = prodSqInteraction`, strongly $L^1$-monotone running cost `f`, monotone terminal cost `g = 0`,
and constant interior equilibrium `μ t = Convex.simplexBarycenter (Fin 2)` jointly satisfying
`IsMFGSolution` and all assumptions `(A1)`–`(A4)`. -/
theorem exists_isMFGSolution_assumptions_fin_two :
    ∃ (T Cf Lb : ℝ) (f g b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (μ₀ : EuclideanSpace ℝ (Fin 2)) (u : ℝ → Fin 2 → ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < T ∧ f ≠ 0 ∧ μ₀ ∈ Convex.probSimplexInt (Fin 2) ∧
        IsMFGSolution T f g b μ₀ u μ ∧
        IsStrongL1Monotone f Cf ∧
        IsMonotoneTerminalCost g ∧
        IsInteractionLip b Lb ∧
        IsUniquenessParamBound (Fin 2) Cf Lb (gradSupNorm T u) := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := Convex.simplexBarycenter (Fin 2)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x μ ↦ 38 * (μ x - μ₀ x)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := prodSqInteraction
  let u : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ μ₀
  refine ⟨1, 19, 1, f, g, b, μ₀, u, μ, one_pos, ?_, Convex.simplexBarycenter_mem_probSimplexInt,
    ?_, ?_, ?_, prodSqInteraction_isInteractionLip, ?_⟩
  · intro hf
    have hval := congrFun (congrFun hf 0) (WithLp.toLp 2 ![1, 0])
    have hμ₀0 : μ₀ 0 = (2 : ℝ)⁻¹ := by simp [μ₀]
    dsimp [f] at hval; rw [hμ₀0] at hval; norm_num at hval
  · refine isMFGSolution_iff.2 ⟨fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex,
      fun _ ↦ continuousOn_const, continuousOn_const, fun t _ x ↦ ?_, fun t _ x ↦ ?_,
      fun _ ↦ rfl, rfl⟩
    · have h0 : hamiltonian x b (μ t) (finDiffVec (u t) x) - f x (μ t) = 0 := by
        fin_cases x <;> simp [hamiltonian_def, f, u, μ, finDiff_def]
      exact h0.symm ▸ hasDerivAt_const t (0 : ℝ)
    · have h0 :
          ∑ y ∈ Finset.univ.erase x,
            (μ t y * (negPart (finDiff (u t) x y) + b y (μ t)) -
              μ t x * (negPart (finDiff (u t) y x) + b x (μ t))) = 0 := by
        fin_cases x <;>
          simp [μ, μ₀, u, b, prodSqInteraction_def, finDiff_def, Convex.simplexBarycenter_apply]
      exact h0.symm ▸ hasDerivAt_const t (μ₀ x)
  · refine isStrongL1Monotone_iff.2 ⟨by norm_num, fun ν hν νTilde hνTilde ↦ ?_⟩
    have h1 := (Convex.mem_probSimplex_iff.1 hν).2
    have h2 := (Convex.mem_probSimplex_iff.1 hνTilde).2
    rw [Fin.sum_univ_two] at h1 h2
    have hdiff : ν 1 - νTilde 1 = -(ν 0 - νTilde 0) := by linarith
    have hl1 : l1Dist ν νTilde = 2 * |ν 0 - νTilde 0| := by
      rw [l1Dist_eq_sum, Fin.sum_univ_two, hdiff, abs_neg]; ring
    have hrhs :
        ∑ x : Fin 2, (f x ν - f x νTilde) * (ν x - νTilde x) = 76 * (ν 0 - νTilde 0) ^ 2 := by
      rw [Fin.sum_univ_two]; dsimp [f]
      rw [show (38 * (ν 0 - μ₀ 0) - 38 * (νTilde 0 - μ₀ 0)) * (ν 0 - νTilde 0) +
          (38 * (ν 1 - μ₀ 1) - 38 * (νTilde 1 - μ₀ 1)) * (ν 1 - νTilde 1) =
          38 * ((ν 0 - νTilde 0) ^ 2 + (ν 1 - νTilde 1) ^ 2) by ring, hdiff]
      ring
    rw [hl1, hrhs, mul_pow, sq_abs]; linarith [sq_nonneg (ν 0 - νTilde 0)]
  · refine isMonotoneTerminalCost_iff.2 fun ν _ νTilde _ ↦ by simp [g]
  · have hgrad : gradSupNorm 1 u = 0 := by
      refine le_antisymm (gradSupNorm_le_of_forall le_rfl fun _ _ x y ↦ ?_)
        (gradSupNorm_nonneg 1 u)
      simp [u, finDiff_def]
    rw [isUniquenessParamBound_iff, hgrad]; norm_num

/-- Sharpness witness for `IsInteractionLip.nonneg_lb`: on a one-state space `Fin 1`, the zero
interaction satisfies `IsInteractionLip` even with a negative constant `Lb = -1`. -/
theorem isInteractionLip_fin_one_neg :
    IsInteractionLip (fun (_ : Fin 1) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ)) (-1) := by
  refine isInteractionLip_iff.2 ⟨fun _ _ _ ↦ le_rfl, fun x μ hμ μTilde hμTilde ↦ ?_⟩
  have h1 := (Convex.mem_probSimplex_iff.1 hμ).2
  have h2 := (Convex.mem_probSimplex_iff.1 hμTilde).2
  have heq : μ = μTilde := by
    ext z; fin_cases z; simpa using h1.trans h2.symm
  subst heq; simp

end Witnesses

end Papers.arxiv_2607_22537
