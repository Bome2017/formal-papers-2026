module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Uri Yechiali,
   "Equilibrium Joining Strategies for Queues in Two-Phase Random Environment",
   arXiv:2609.32345 (v1), https://arxiv.org/abs/2609.32345v1. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Matrix.GroupInverse

/-!
# Kemeny-Snell Fundamental and Deviation Matrices

This module develops the finite-state algebraic theory of Kemeny-Snell fundamental matrices
$Z = (I - P + \mathbf{1}\pi)^{-1}$ and deviation matrices
$H = (I - \mathbf{1}\pi)(I - P + \mathbf{1}\pi)^{-1}$ over $\mathbb{R}$, together with their
group-inverse identification, finite-horizon power-sum identity, irreducible row-stochastic
specialization, and explicit two-state (`Fin 2`) closed forms:

1. **Rank-one stationary projectors and Kemeny-Snell matrices**: algebraic identities for the
   rank-one matrix `vecMulVec 1 π` (`Matrix.vecMulVec_one_mulVec`, `Matrix.vecMul_vecMulVec_one`,
   `Matrix.vecMulVec_one_mul_self`, `Matrix.mul_vecMulVec_one_of_rowSum`,
   `Matrix.vecMulVec_one_mul_of_vecMul`) alongside `Matrix.kemenyFundamental` and
   `Matrix.kemenyDeviation`.
2. **Nonsingularity, group inverse, and finite-horizon partial sums**: invertibility of
   `1 - P + vecMulVec 1 π` under a simple right `1`-eigenspace
   (`Matrix.isUnit_one_sub_add_vecMulVec_of_stationary`), fundamental and deviation matrix
   absorption laws (`Matrix.kemenyDeviation_eq_sub`, `Matrix.kemenyFundamental_mulVec_one`,
   `Matrix.vecMul_kemenyFundamental`, `Matrix.kemenyDeviation_mulVec_one`,
   `Matrix.vecMul_kemenyDeviation`, `Matrix.kemenyDeviation_mul_one_sub`,
   `Matrix.one_sub_mul_kemenyDeviation`), identification of `kemenyDeviation P π` as the group
   (Drazin index-`1`) inverse of `1 - P` (`Matrix.isDrazinInverseOf_one_sub_kemenyDeviation`,
   `Matrix.drazinInverse_one_sub_eq_kemenyDeviation`), and the finite-horizon geometric sum
   formula `Matrix.sum_range_pow_eq_kemenyDeviation`.
3. **Irreducible row-stochastic specialization**: simplicity of the right `1`-eigenspace for
   irreducible row-stochastic matrices
   (`Matrix.eq_const_of_mulVec_eq_of_isIrreducible_rowStochastic`) and the resulting
   nonsingularity and partial-sum identities
   (`Matrix.isUnit_one_sub_add_vecMulVec_of_isIrreducible`,
   `Matrix.sum_range_pow_eq_kemenyDeviation_of_isIrreducible`).
4. **Two-state (`Fin 2`) closed forms and sharpness**: the explicit stationary distribution
   `Matrix.twoStateStationary`, its normalization and invariance (`Matrix.sum_twoStateStationary`,
   `Matrix.twoStateStationary_vecMul_eq`), right `1`-eigenspace simplicity
   (`Matrix.eq_const_of_mulVec_eq_fin_two`), nonsingularity and partial-sum specializations
   (`Matrix.isUnit_one_sub_add_vecMulVec_fin_two`,
   `Matrix.sum_range_pow_eq_kemenyDeviation_fin_two`), the scalar-multiple formula
   `Matrix.kemenyDeviation_fin_two_eq`, and the reducible identity-matrix counterexample
   `Matrix.not_isUnit_one_sub_one_add_vecMulVec_fin_two`.

## Main declarations

* `kemenyFundamental`, `kemenyFundamental_def`: fundamental matrix
  `(1 - P + vecMulVec 1 π)⁻¹`.
* `kemenyDeviation`, `kemenyDeviation_def`: deviation matrix
  `(1 - vecMulVec 1 π) * (1 - P + vecMulVec 1 π)⁻¹`.
* `vecMulVec_one_mulVec`, `vecMul_vecMulVec_one`, `vecMulVec_one_mul_self`,
  `mul_vecMulVec_one_of_rowSum`, `vecMulVec_one_mul_of_vecMul`: rank-one identities
  for `vecMulVec (1 : S → ℝ) π`.
* `isUnit_one_sub_add_vecMulVec_of_stationary`, `kemenyDeviation_eq_sub`,
  `kemenyFundamental_mulVec_one`, `vecMul_kemenyFundamental`,
  `kemenyDeviation_mulVec_one`, `vecMul_kemenyDeviation`,
  `kemenyDeviation_mul_one_sub`, `one_sub_mul_kemenyDeviation`: nonsingularity and
  fundamental/deviation matrix identities.
* `isDrazinInverseOf_one_sub_kemenyDeviation`,
  `drazinInverse_one_sub_eq_kemenyDeviation`: group-inverse characterization of
  `kemenyDeviation P π` for `1 - P`.
* `sum_range_pow_eq_kemenyDeviation`: finite-horizon power-sum identity for
  `∑ k ∈ Finset.range (n + 1), P ^ k`.
* `eq_const_of_mulVec_eq_of_isIrreducible_rowStochastic`,
  `isUnit_one_sub_add_vecMulVec_of_isIrreducible`,
  `sum_range_pow_eq_kemenyDeviation_of_isIrreducible`: irreducible row-stochastic
  specialization.
* `twoStateStationary`, `twoStateStationary_def`, `twoStateStationary_zero`,
  `twoStateStationary_one`, `sum_twoStateStationary`,
  `twoStateStationary_vecMul_eq`, `eq_const_of_mulVec_eq_fin_two`,
  `isUnit_one_sub_add_vecMulVec_fin_two`,
  `sum_range_pow_eq_kemenyDeviation_fin_two`, `kemenyDeviation_fin_two_eq`,
  `not_isUnit_one_sub_one_add_vecMulVec_fin_two`: two-state closed forms and sharpness.

## Source correspondence

* `arXiv:2609.32345v1`, Section 2 (`FO case: fully observable system`), `\label{prop:Qclosed}`
  and its proof (`\label{eq:sn_1}`, lines 188–231 of
  `StrategicEnvConfarxiv.tex`):
  - Deviation matrix definition $H = (I - \mathbf{1}\pi)(I - Q + \mathbf{1}\pi)^{-1}$, projector
    identity $H(I - Q) = I - \mathbf{1}\pi$, and finite-horizon partial-sum formula
    $\sum_{k=0}^n Q^k = (n + 1)\mathbf{1}\pi + H(I - Q^{n+1})$:
    `kemenyFundamental`, `kemenyDeviation`,
    `isUnit_one_sub_add_vecMulVec_of_stationary`, `kemenyDeviation_mul_one_sub`,
    `one_sub_mul_kemenyDeviation`, `isDrazinInverseOf_one_sub_kemenyDeviation`,
    `drazinInverse_one_sub_eq_kemenyDeviation`, `sum_range_pow_eq_kemenyDeviation`,
    `sum_range_pow_eq_kemenyDeviation_of_isIrreducible`.
  - Two-phase invariant probability vector and explicit `2 × 2` deviation matrix specialization:
    `twoStateStationary`, `sum_twoStateStationary`,
    `twoStateStationary_vecMul_eq`, `isUnit_one_sub_add_vecMulVec_fin_two`,
    `sum_range_pow_eq_kemenyDeviation_fin_two`, `kemenyDeviation_fin_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32345

open Matrix

/-! ### 1. Rank-one stationary projectors and Kemeny-Snell matrix definitions -/

section RankOneVecMulVec

variable {S : Type*} [Fintype S]

/-- Right matrix-vector action of `vecMulVec (1 : S → ℝ) π` produces the constant vector with
value `π ⬝ᵥ x`. -/
theorem vecMulVec_one_mulVec (π x : S → ℝ) :
    vecMulVec (1 : S → ℝ) π *ᵥ x = fun _ ↦ π ⬝ᵥ x := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply]

/-- Left vector-matrix action on `vecMulVec (1 : S → ℝ) π` scales `π` by `∑ i, u i`. -/
theorem vecMul_vecMulVec_one (u π : S → ℝ) :
    u ᵥ* vecMulVec (1 : S → ℝ) π = (∑ i, u i) • π := by
  ext j
  simp [vecMul, dotProduct, vecMulVec_apply, Finset.sum_mul]

/-- When `∑ i, π i = 1`, the rank-one matrix `vecMulVec (1 : S → ℝ) π` is idempotent. -/
theorem vecMulVec_one_mul_self {π : S → ℝ} (hπ_sum : ∑ i, π i = 1) :
    vecMulVec (1 : S → ℝ) π * vecMulVec 1 π = vecMulVec 1 π := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, ← Finset.sum_mul, hπ_sum]

/-- If `P *ᵥ 1 = 1`, left multiplication by `P` fixes `vecMulVec (1 : S → ℝ) π`. -/
theorem mul_vecMulVec_one_of_rowSum {P : Matrix S S ℝ} (hP1 : P *ᵥ 1 = 1) (π : S → ℝ) :
    P * vecMulVec 1 π = vecMulVec 1 π := by
  ext i j
  have hi : ∑ k, P i k = 1 := by simpa [mulVec, dotProduct] using congrFun hP1 i
  simp [Matrix.mul_apply, vecMulVec_apply, ← Finset.sum_mul, hi]

/-- If `π ᵥ* P = π`, right multiplication by `P` fixes `vecMulVec (1 : S → ℝ) π`. -/
theorem vecMulVec_one_mul_of_vecMul {P : Matrix S S ℝ} {π : S → ℝ} (hπP : π ᵥ* P = π) :
    vecMulVec (1 : S → ℝ) π * P = vecMulVec 1 π := by
  ext i j
  have hj : ∑ k, π k * P k j = π j := by simpa [vecMul, dotProduct] using congrFun hπP j
  simpa [Matrix.mul_apply, vecMulVec_apply] using hj

end RankOneVecMulVec

section GeneralKemenySnell

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The Kemeny-Snell fundamental matrix `(1 - P + vecMulVec 1 π)⁻¹` associated with a transition
matrix `P : Matrix S S ℝ` and vector `π : S → ℝ`. -/
noncomputable def kemenyFundamental (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  (1 - P + vecMulVec 1 π)⁻¹

/-- Definitional unfolding of `Matrix.kemenyFundamental`. -/
theorem kemenyFundamental_def (P : Matrix S S ℝ) (π : S → ℝ) :
    kemenyFundamental P π = (1 - P + vecMulVec 1 π)⁻¹ := rfl

/-- The Kemeny-Snell deviation matrix `(1 - vecMulVec 1 π) * (1 - P + vecMulVec 1 π)⁻¹`
associated with `P : Matrix S S ℝ` and `π : S → ℝ`. -/
noncomputable def kemenyDeviation (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  (1 - vecMulVec 1 π) * (1 - P + vecMulVec 1 π)⁻¹

/-- Definitional unfolding of `Matrix.kemenyDeviation`. -/
theorem kemenyDeviation_def (P : Matrix S S ℝ) (π : S → ℝ) :
    kemenyDeviation P π = (1 - vecMulVec 1 π) * (1 - P + vecMulVec 1 π)⁻¹ := rfl

private lemma one_sub_vecMulVec_one_mul_self {π : S → ℝ} (hπ_sum : ∑ i, π i = 1) :
    (1 - vecMulVec (1 : S → ℝ) π) * (1 - vecMulVec 1 π) = 1 - vecMulVec 1 π := by
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, vecMulVec_one_mul_self hπ_sum]
  abel

/-! ### 2. Nonsingularity, fundamental identities, group inverse, and partial sums -/

/-- If `π ᵥ* P = π`, `∑ i, π i = 1`, and every right `1`-eigenvector of `P` is constant, then
`1 - P + vecMulVec 1 π` is a unit in `Matrix S S ℝ`. -/
theorem isUnit_one_sub_add_vecMulVec_of_stationary {P : Matrix S S ℝ} {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    IsUnit (1 - P + vecMulVec 1 π) := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  set v : S → ℝ := x - y
  have hv_exp : v - P *ᵥ v + (fun _ ↦ π ⬝ᵥ v) = 0 := by
    have hv0 : (1 - P + vecMulVec 1 π) *ᵥ v = 0 := by rw [mulVec_sub, hxy, sub_self]
    rwa [add_mulVec, sub_mulVec, one_mulVec, vecMulVec_one_mulVec] at hv0
  have hdot : π ⬝ᵥ v = 0 := by
    have hd := congrArg (π ⬝ᵥ ·) hv_exp
    rw [dotProduct_add, dotProduct_sub, dotProduct_mulVec, hπP, sub_self, zero_add, dotProduct_zero]
      at hd
    simpa [dotProduct, ← Finset.sum_mul, hπ_sum] using hd
  have hPv : P *ᵥ v = v := by
    rw [hdot, show (fun _ : S ↦ (0 : ℝ)) = 0 from rfl, add_zero] at hv_exp
    exact (sub_eq_zero.mp hv_exp).symm
  obtain ⟨c, hc⟩ := hker v hPv
  have hc0 : c = 0 := by
    rw [hc] at hdot
    simpa [dotProduct, ← Finset.sum_mul, hπ_sum] using hdot
  have hv_zero : v = 0 := by
    rw [hc, hc0]
    rfl
  exact sub_eq_zero.mp hv_zero

private lemma isUnit_det_one_sub_add_vecMulVec_of_stationary {P : Matrix S S ℝ} {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    IsUnit (1 - P + vecMulVec 1 π).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker)

private lemma vecMulVec_one_mul_kemenyFundamental {P : Matrix S S ℝ} {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    vecMulVec (1 : S → ℝ) π * kemenyFundamental P π = vecMulVec 1 π := by
  have hdet := isUnit_det_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker
  have hmul : vecMulVec (1 : S → ℝ) π * (1 - P + vecMulVec 1 π) = vecMulVec 1 π := by
    rw [mul_add, mul_sub, Matrix.mul_one, vecMulVec_one_mul_of_vecMul hπP, sub_self, zero_add,
      vecMulVec_one_mul_self hπ_sum]
  have hcancel := mul_nonsing_inv_cancel_right (1 - P + vecMulVec 1 π) (vecMulVec (1 : S → ℝ) π)
    hdet
  rwa [hmul, ← kemenyFundamental_def] at hcancel

private lemma kemenyFundamental_mul_vecMulVec_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    kemenyFundamental P π * vecMulVec (1 : S → ℝ) π = vecMulVec 1 π := by
  have hdet := isUnit_det_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker
  have hmul : (1 - P + vecMulVec 1 π) * vecMulVec (1 : S → ℝ) π = vecMulVec 1 π := by
    rw [add_mul, sub_mul, Matrix.one_mul, mul_vecMulVec_one_of_rowSum hP1, sub_self, zero_add,
      vecMulVec_one_mul_self hπ_sum]
  have hcancel := nonsing_inv_mul_cancel_left (1 - P + vecMulVec 1 π) (vecMulVec (1 : S → ℝ) π)
    hdet
  rwa [hmul, ← kemenyFundamental_def] at hcancel

/-- Under left stationarity `π ᵥ* P = π`, normalization `∑ i, π i = 1`, and constant right
`1`-eigenvectors of `P`, the deviation matrix equals `kemenyFundamental P π - vecMulVec 1 π`. -/
theorem kemenyDeviation_eq_sub {P : Matrix S S ℝ} {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    kemenyDeviation P π = kemenyFundamental P π - vecMulVec 1 π := by
  rw [kemenyDeviation_def, ← kemenyFundamental_def, sub_mul, Matrix.one_mul,
    vecMulVec_one_mul_kemenyFundamental hπP hπ_sum hker]

/-- Under unit row sums `P *ᵥ 1 = 1`, left stationarity `π ᵥ* P = π`, normalization `∑ i, π i = 1`,
and constant right `1`-eigenvectors, the fundamental matrix fixes the all-ones column vector. -/
theorem kemenyFundamental_mulVec_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    kemenyFundamental P π *ᵥ 1 = 1 := by
  have hdet := isUnit_det_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker
  have hZ1 : (1 - P + vecMulVec 1 π) *ᵥ (1 : S → ℝ) = 1 := by
    rw [add_mulVec, sub_mulVec, one_mulVec, hP1, sub_self, zero_add, vecMulVec_one_mulVec]
    ext i
    simpa [dotProduct] using hπ_sum
  have hstep := congrArg (kemenyFundamental P π *ᵥ ·) hZ1.symm
  rw [kemenyFundamental_def, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec,
    ← kemenyFundamental_def] at hstep
  exact hstep

/-- Under left stationarity `π ᵥ* P = π`, normalization `∑ i, π i = 1`, and constant right
`1`-eigenvectors of `P`, `π` is a left `1`-eigenvector of `kemenyFundamental P π`. -/
theorem vecMul_kemenyFundamental {P : Matrix S S ℝ} {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    π ᵥ* kemenyFundamental P π = π := by
  have hdet := isUnit_det_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker
  have hπZ : π ᵥ* (1 - P + vecMulVec 1 π) = π := by
    rw [vecMul_add, vecMul_sub, vecMul_one, hπP, sub_self, zero_add, vecMul_vecMulVec_one,
      hπ_sum, one_smul]
  have hstep := congrArg (· ᵥ* kemenyFundamental P π) hπZ.symm
  rw [kemenyFundamental_def, vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one,
    ← kemenyFundamental_def] at hstep
  exact hstep

/-- Under unit row sums `P *ᵥ 1 = 1`, left stationarity `π ᵥ* P = π`, normalization `∑ i, π i = 1`,
and constant right `1`-eigenvectors, the deviation matrix has zero row sums. -/
theorem kemenyDeviation_mulVec_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    kemenyDeviation P π *ᵥ 1 = 0 := by
  rw [kemenyDeviation_eq_sub hπP hπ_sum hker, sub_mulVec,
    kemenyFundamental_mulVec_one hP1 hπP hπ_sum hker, vecMulVec_one_mulVec]
  ext i
  simp [dotProduct, hπ_sum]

/-- Whenever `∑ i, π i = 1`, left multiplication by `π` annihilates `kemenyDeviation P π`. -/
theorem vecMul_kemenyDeviation (P : Matrix S S ℝ) {π : S → ℝ} (hπ_sum : ∑ i, π i = 1) :
    π ᵥ* kemenyDeviation P π = 0 := by
  rw [kemenyDeviation_def, ← vecMul_vecMul, vecMul_sub, vecMul_one, vecMul_vecMulVec_one,
    hπ_sum, one_smul, sub_self, zero_vecMul]

/-- Right projector identity `kemenyDeviation P π * (1 - P) = 1 - vecMulVec 1 π` under unit row
sums, left stationarity, normalization, and simple right `1`-eigenspace. -/
theorem kemenyDeviation_mul_one_sub {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    kemenyDeviation P π * (1 - P) = 1 - vecMulVec 1 π := by
  have hdet := isUnit_det_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker
  have hsplit : 1 - P = (1 - P + vecMulVec 1 π) - vecMulVec 1 π := (add_sub_cancel_right _ _).symm
  have hinv : kemenyFundamental P π * (1 - P) = 1 - vecMulVec 1 π := by
    rw [hsplit, mul_sub, kemenyFundamental_mul_vecMulVec_one hP1 hπP hπ_sum hker,
      kemenyFundamental_def, nonsing_inv_mul _ hdet]
  rw [kemenyDeviation_def, ← kemenyFundamental_def, Matrix.mul_assoc, hinv,
    one_sub_vecMulVec_one_mul_self hπ_sum]

/-- Left projector identity `(1 - P) * kemenyDeviation P π = 1 - vecMulVec 1 π` under unit row
sums, left stationarity, normalization, and simple right `1`-eigenspace. -/
theorem one_sub_mul_kemenyDeviation {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    (1 - P) * kemenyDeviation P π = 1 - vecMulVec 1 π := by
  have hdet := isUnit_det_one_sub_add_vecMulVec_of_stationary hπP hπ_sum hker
  have hsplit : 1 - P = (1 - P + vecMulVec 1 π) - vecMulVec 1 π := (add_sub_cancel_right _ _).symm
  have h1P_pi : (1 - P) * vecMulVec (1 : S → ℝ) π = 0 := by
    rw [sub_mul, Matrix.one_mul, mul_vecMulVec_one_of_rowSum hP1, sub_self]
  rw [kemenyDeviation_eq_sub hπP hπ_sum hker, mul_sub, h1P_pi, sub_zero, hsplit, sub_mul,
    vecMulVec_one_mul_kemenyFundamental hπP hπ_sum hker, kemenyFundamental_def,
    mul_nonsing_inv _ hdet]

/-- Under unit row sums, left stationarity, normalization, and simple right `1`-eigenspace,
`kemenyDeviation P π` is the group inverse (index-`1` Drazin inverse) of `1 - P`. -/
theorem isDrazinInverseOf_one_sub_kemenyDeviation {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    IsDrazinInverseOf (1 - P) (kemenyDeviation P π) 1 := by
  have hL := one_sub_mul_kemenyDeviation hP1 hπP hπ_sum hker
  have hR := kemenyDeviation_mul_one_sub hP1 hπP hπ_sum hker
  rw [isDrazinInverseOf_one_iff_mul_and_comm]
  refine ⟨?_, ?_, hL.trans hR.symm⟩
  · rw [hL, mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul,
      vecMulVec_one_mul_of_vecMul hπP]
    abel
  · rw [hR, kemenyDeviation_def, ← Matrix.mul_assoc, one_sub_vecMulVec_one_mul_self hπ_sum]

/-- Under unit row sums, left stationarity, normalization, and simple right `1`-eigenspace,
the canonical Drazin inverse `drazinInverse (1 - P)` coincides with `kemenyDeviation P π`. -/
theorem drazinInverse_one_sub_eq_kemenyDeviation {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) :
    drazinInverse (1 - P) = kemenyDeviation P π :=
  (isDrazinInverseOf_one_sub_kemenyDeviation hP1 hπP hπ_sum hker).eq_drazinInverse.symm

private lemma one_sub_mul_sum_range_pow (P : Matrix S S ℝ) (n : ℕ) :
    (1 - P) * ∑ k ∈ Finset.range (n + 1), P ^ k = 1 - P ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), mul_add, ih, sub_mul, Matrix.one_mul, ← pow_succ']
    abel

private lemma vecMulVec_one_mul_pow_of_vecMul {P : Matrix S S ℝ} {π : S → ℝ}
    (hπP : π ᵥ* P = π) (k : ℕ) :
    vecMulVec (1 : S → ℝ) π * P ^ k = vecMulVec 1 π := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, vecMulVec_one_mul_of_vecMul hπP]

/-- **Kemeny-Snell finite-horizon partial-sum formula**: under unit row sums, left stationarity,
normalization, and simple right `1`-eigenspace, the partial geometric sum of powers of `P` equals
`(n + 1 : ℝ) • vecMulVec 1 π + kemenyDeviation P π * (1 - P ^ (n + 1))`. -/
theorem sum_range_pow_eq_kemenyDeviation {P : Matrix S S ℝ} {π : S → ℝ}
    (hP1 : P *ᵥ 1 = 1) (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1)
    (hker : ∀ x : S → ℝ, P *ᵥ x = x → ∃ c : ℝ, x = fun _ ↦ c) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P ^ k =
      (n + 1 : ℝ) • vecMulVec 1 π + kemenyDeviation P π * (1 - P ^ (n + 1)) := by
  have htel : kemenyDeviation P π * (1 - P ^ (n + 1)) =
      (1 - vecMulVec 1 π) * ∑ k ∈ Finset.range (n + 1), P ^ k := by
    rw [← one_sub_mul_sum_range_pow, ← Matrix.mul_assoc,
      kemenyDeviation_mul_one_sub hP1 hπP hπ_sum hker]
  have hstat : vecMulVec (1 : S → ℝ) π * ∑ k ∈ Finset.range (n + 1), P ^ k =
      (n + 1 : ℝ) • vecMulVec 1 π := by
    rw [Finset.mul_sum]
    simp_rw [vecMulVec_one_mul_pow_of_vecMul hπP]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
      Nat.cast_one]
  rw [htel, sub_mul, Matrix.one_mul, hstat, add_sub_cancel]

end GeneralKemenySnell

/-! ### 3. Irreducible row-stochastic specialization -/

section IrreducibleRowStochastic

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Every right `1`-eigenvector of an irreducible row-stochastic matrix on a nonempty finite state
space is constant. -/
theorem eq_const_of_mulVec_eq_of_isIrreducible_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible) {x : S → ℝ} (hx : P *ᵥ x = x) :
    ∃ c : ℝ, x = fun _ ↦ c := by
  have hpow_x : ∀ k : ℕ, (P ^ k) *ᵥ x = x := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, hx]
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine ⟨x i₀, funext fun j ↦ ?_⟩
  obtain ⟨k, -, hk_pos⟩ := (isIrreducible_iff_exists_pow_pos hP.1).mp hirr i₀ j
  have hPk_sto : P ^ k ∈ rowStochastic ℝ S := pow_mem hP k
  have hdiff : ∑ l : S, (P ^ k) i₀ l * (x i₀ - x l) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hrow := sum_row_of_mem_rowStochastic hPk_sto i₀
    have hval : ∑ l : S, (P ^ k) i₀ l * x l = x i₀ := by
      simpa [mulVec, dotProduct] using congrFun (hpow_x k) i₀
    rw [hrow, one_mul, hval, sub_self]
  have hterm_zero : (P ^ k) i₀ j * (x i₀ - x j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (hPk_sto.1 i₀ l) (sub_nonneg.mpr (hmax l (Finset.mem_univ l)))).mp
      hdiff j (Finset.mem_univ j)
  have hsub_zero : x i₀ - x j = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hk_pos.ne'
  linarith

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space with stationary
vector `π` satisfying `π ᵥ* P = π` and `∑ i, π i = 1`, `1 - P + vecMulVec 1 π` is a unit. -/
theorem isUnit_one_sub_add_vecMulVec_of_isIrreducible {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible) {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1) :
    IsUnit (1 - P + vecMulVec 1 π) :=
  isUnit_one_sub_add_vecMulVec_of_stationary hπP hπ_sum fun _ hx ↦
    eq_const_of_mulVec_eq_of_isIrreducible_rowStochastic hP hirr hx

/-- Finite-horizon partial-sum formula for an irreducible row-stochastic matrix `P` on a nonempty
finite state space with stationary probability vector `π`. -/
theorem sum_range_pow_eq_kemenyDeviation_of_isIrreducible {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible) {π : S → ℝ}
    (hπP : π ᵥ* P = π) (hπ_sum : ∑ i, π i = 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P ^ k =
      (n + 1 : ℝ) • vecMulVec 1 π + kemenyDeviation P π * (1 - P ^ (n + 1)) :=
  sum_range_pow_eq_kemenyDeviation hP.2 hπP hπ_sum
    (fun _ hx ↦ eq_const_of_mulVec_eq_of_isIrreducible_rowStochastic hP hirr hx) n

end IrreducibleRowStochastic

/-! ### 4. Two-state (`Fin 2`) closed-form specialization and sharpness witness -/

section FinTwo

/-- Stationary distribution `![b / (a + b), a / (a + b)]` on `Fin 2` parameterized by the off-
diagonal transition rates or probabilities `a` (`0 → 1`) and `b` (`1 → 0`). -/
noncomputable def twoStateStationary (a b : ℝ) : Fin 2 → ℝ :=
  ![b / (a + b), a / (a + b)]

/-- Definitional unfolding of `Matrix.twoStateStationary`. -/
theorem twoStateStationary_def (a b : ℝ) :
    twoStateStationary a b = ![b / (a + b), a / (a + b)] := rfl

@[simp, grind =]
theorem twoStateStationary_zero (a b : ℝ) :
    twoStateStationary a b 0 = b / (a + b) := rfl

@[simp, grind =]
theorem twoStateStationary_one (a b : ℝ) :
    twoStateStationary a b 1 = a / (a + b) := rfl

/-- When `a + b ≠ 0`, the entries of `twoStateStationary a b` sum to `1`. -/
theorem sum_twoStateStationary {a b : ℝ} (hab : a + b ≠ 0) :
    ∑ i : Fin 2, twoStateStationary a b i = 1 := by
  rw [Fin.sum_univ_two, twoStateStationary_zero, twoStateStationary_one, ← add_div,
    add_comm b a, div_self hab]

private lemma one_sub_eq_smul_one_sub_vecMulVec_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP1 : P *ᵥ 1 = 1) (hsum : P 0 1 + P 1 0 ≠ 0) :
    1 - P = (P 0 1 + P 1 0) • (1 - vecMulVec 1 (twoStateStationary (P 0 1) (P 1 0))) := by
  have h0 : P 0 0 + P 0 1 = 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hP1 0
  have h1 : P 1 0 + P 1 1 = 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hP1 1
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    vecMulVec_apply, Pi.one_apply, one_mul, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      twoStateStationary_zero, twoStateStationary_one]
  · have h00 : 1 - P 0 0 = P 0 1 := by linarith
    rw [h00]
    field_simp [hsum]
    ring
  · field_simp [hsum]; ring
  · field_simp [hsum]; ring
  · have h11 : 1 - P 1 1 = P 1 0 := by linarith
    rw [h11]
    field_simp [hsum]
    ring

/-- For any `2 × 2` real matrix `P` with unit row sums `P *ᵥ 1 = 1` and `P 0 1 + P 1 0 ≠ 0`,
`twoStateStationary (P 0 1) (P 1 0)` is a left `1`-eigenvector of `P`. -/
theorem twoStateStationary_vecMul_eq {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP1 : P *ᵥ 1 = 1) (hsum : P 0 1 + P 1 0 ≠ 0) :
    twoStateStationary (P 0 1) (P 1 0) ᵥ* P = twoStateStationary (P 0 1) (P 1 0) := by
  set π := twoStateStationary (P 0 1) (P 1 0)
  have hdiff : π - π ᵥ* P = 0 := by
    calc π - π ᵥ* P
        = π ᵥ* (1 - P) := by rw [vecMul_sub, vecMul_one]
      _ = (P 0 1 + P 1 0) • (π ᵥ* ((1 : Matrix (Fin 2) (Fin 2) ℝ) - vecMulVec 1 π)) := by
          rw [one_sub_eq_smul_one_sub_vecMulVec_fin_two hP1 hsum, vecMul_smul]
      _ = 0 := by
          rw [vecMul_sub, vecMul_one, vecMul_vecMulVec_one, sum_twoStateStationary hsum,
            one_smul, sub_self, smul_zero]
  exact (sub_eq_zero.mp hdiff).symm

/-- For any `2 × 2` real matrix `P` with unit row sums `P *ᵥ 1 = 1` and `P 0 1 + P 1 0 ≠ 0`,
every right `1`-eigenvector of `P` is constant. -/
theorem eq_const_of_mulVec_eq_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP1 : P *ᵥ 1 = 1) (hsum : P 0 1 + P 1 0 ≠ 0) {x : Fin 2 → ℝ} (hx : P *ᵥ x = x) :
    ∃ c : ℝ, x = fun _ ↦ c := by
  set π := twoStateStationary (P 0 1) (P 1 0)
  have h0 : (P 0 1 + P 1 0) • (((1 : Matrix (Fin 2) (Fin 2) ℝ) - vecMulVec 1 π) *ᵥ x) = 0 := by
    rw [← smul_mulVec, ← one_sub_eq_smul_one_sub_vecMulVec_fin_two hP1 hsum, sub_mulVec,
      one_mulVec, hx, sub_self]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - vecMulVec 1 π) *ᵥ x = 0 :=
    (smul_eq_zero.mp h0).resolve_left hsum
  rw [sub_mulVec, one_mulVec, vecMulVec_one_mulVec, sub_eq_zero] at h1
  exact ⟨π ⬝ᵥ x, h1⟩

/-- For any `2 × 2` real matrix `P` with unit row sums `P *ᵥ 1 = 1` and `P 0 1 + P 1 0 ≠ 0`,
`1 - P + vecMulVec 1 (twoStateStationary (P 0 1) (P 1 0))` is a unit. -/
theorem isUnit_one_sub_add_vecMulVec_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP1 : P *ᵥ 1 = 1) (hsum : P 0 1 + P 1 0 ≠ 0) :
    IsUnit (1 - P + vecMulVec 1 (twoStateStationary (P 0 1) (P 1 0))) :=
  isUnit_one_sub_add_vecMulVec_of_stationary (twoStateStationary_vecMul_eq hP1 hsum)
    (sum_twoStateStationary hsum) fun _ hx ↦ eq_const_of_mulVec_eq_fin_two hP1 hsum hx

/-- Finite-horizon partial-sum formula for any `2 × 2` real matrix `P` with unit row sums
`P *ᵥ 1 = 1` and `P 0 1 + P 1 0 ≠ 0`. -/
theorem sum_range_pow_eq_kemenyDeviation_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP1 : P *ᵥ 1 = 1) (hsum : P 0 1 + P 1 0 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P ^ k =
      (n + 1 : ℝ) • vecMulVec 1 (twoStateStationary (P 0 1) (P 1 0)) +
        kemenyDeviation P (twoStateStationary (P 0 1) (P 1 0)) * (1 - P ^ (n + 1)) :=
  sum_range_pow_eq_kemenyDeviation hP1 (twoStateStationary_vecMul_eq hP1 hsum)
    (sum_twoStateStationary hsum) (fun _ hx ↦ eq_const_of_mulVec_eq_fin_two hP1 hsum hx) n

/-- Closed-form expression for the `2 × 2` Kemeny-Snell deviation matrix: whenever `P *ᵥ 1 = 1`
and `P 0 1 + P 1 0 ≠ 0`, `kemenyDeviation P π = (P 0 1 + P 1 0)⁻¹ • (1 - vecMulVec 1 π)` for
`π = twoStateStationary (P 0 1) (P 1 0)`. -/
theorem kemenyDeviation_fin_two_eq {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP1 : P *ᵥ 1 = 1) (hsum : P 0 1 + P 1 0 ≠ 0) :
    kemenyDeviation P (twoStateStationary (P 0 1) (P 1 0)) =
      (P 0 1 + P 1 0)⁻¹ • (1 - vecMulVec 1 (twoStateStationary (P 0 1) (P 1 0))) := by
  set π := twoStateStationary (P 0 1) (P 1 0)
  have hπ_sum := sum_twoStateStationary hsum
  have hidem : (1 - vecMulVec 1 π) * kemenyDeviation P π = kemenyDeviation P π := by
    rw [kemenyDeviation_def, ← Matrix.mul_assoc, one_sub_vecMulVec_one_mul_self hπ_sum]
  have hsmul : (P 0 1 + P 1 0) • kemenyDeviation P π = 1 - vecMulVec 1 π := by
    calc (P 0 1 + P 1 0) • kemenyDeviation P π
        = ((P 0 1 + P 1 0) • (1 - vecMulVec 1 π)) * kemenyDeviation P π := by
            rw [smul_mul, hidem]
      _ = (1 - P) * kemenyDeviation P π := by
            rw [← one_sub_eq_smul_one_sub_vecMulVec_fin_two hP1 hsum]
      _ = 1 - vecMulVec 1 π :=
            one_sub_mul_kemenyDeviation hP1 (twoStateStationary_vecMul_eq hP1 hsum) hπ_sum
              fun _ hx ↦ eq_const_of_mulVec_eq_fin_two hP1 hsum hx
  rw [← hsmul, smul_smul, inv_mul_cancel₀ hsum, one_smul]

/-- Sharpness of `P 0 1 + P 1 0 ≠ 0` (and of irreducibility): for the reducible `2 × 2` identity
matrix `P = 1`, `1 - 1 + vecMulVec 1 π` is not a unit for any vector `π : Fin 2 → ℝ`. -/
theorem not_isUnit_one_sub_one_add_vecMulVec_fin_two (π : Fin 2 → ℝ) :
    ¬ IsUnit (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) + vecMulVec 1 π) := by
  rw [sub_self, zero_add]
  rintro ⟨u, hu⟩
  let v : Fin 2 → ℝ := ![1, -1]
  have hv_mul : v ᵥ* vecMulVec 1 π = 0 := by
    rw [vecMul_vecMulVec_one]
    simp [v, Fin.sum_univ_two]
  have hv_eq : v = 0 := by
    calc v = v ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) := (vecMul_one v).symm
      _ = v ᵥ* ((u : Matrix (Fin 2) (Fin 2) ℝ) * ↑u⁻¹) := by rw [Units.mul_inv]
      _ = (v ᵥ* vecMulVec 1 π) ᵥ* ↑u⁻¹ := by rw [hu, vecMul_vecMul]
      _ = 0 := by rw [hv_mul, zero_vecMul]
  have h10 : (1 : ℝ) = 0 := by simpa [v] using congrFun hv_eq 0
  exact one_ne_zero h10

end FinTwo

end Papers.arxiv_2609_32345
