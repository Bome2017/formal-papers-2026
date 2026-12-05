module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21782.ExponentialTaylor

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Leading-Order and Un-Trotterized Commutator Product Formulas (`arXiv:2610.21782v1`)

Derives the $O(\mu^{3/2})$ approximation error for the leading-order group commutator, DB-QITE,
and Trotterized QCGD update (Eqs. (141), (163), (274)--(285)), together with the $O(\mu^2)$ error
bounds for the un-Trotterized golden-ratio commutator formula (Appendix B.1, Eqs. (569)--(585))
and its QCGD generator analogue (Appendix B.2, Eqs. (591)--(597)).

## Main declarations

* `groupCommutator_isBigO`, `dbqiteFullStep_isBigO`.
* `higherOrderCommutator_isBigO`, `higherOrderDbqiteFullStep_isBigO`,
  `higherOrderCommutator_qcgdPhi_isBigO`.
* `reflectionProdDesc_mul_reflectionProdAsc`, `reflectionProdAsc_mul_reflectionProdDesc`,
  `reflectionProdDesc_taylor1`, `reflectionProdAsc_taylor1`, `qcgdPhi_eq_univ`.
* `qcgdFullStep`, `qcgdFullStep_isBigO`, `qcgdStepUnitary_full_isBigO`.
* `rpow_three_halves_of_nonneg`, `rpow_four_halves_of_nonneg`, `commutator_mul_I`,
  `qbasis`, `qbasis_congr`, `descGenList`, `ascGenList`, `descGenList_prod`,
  `ascGenList_prod`, `descGenList_sum`, `ascGenList_sum`.

## Source correspondence

`main.tex` (`arXiv:2610.21782v1`):
* Section 2.1--2.2, Eqs. (141), (163), (168): `groupCommutator_isBigO`, `dbqiteFullStep_isBigO`.
* Section 3.1, Eqs. (274)--(285): `qcgdFullStep_isBigO`, `qcgdStepUnitary_full_isBigO`.
* Appendix B.1, Eqs. (569)--(585): `higherOrderCommutator_isBigO`,
  `higherOrderDbqiteFullStep_isBigO`.
* Appendix B.2, Eqs. (591)--(597): `higherOrderCommutator_qcgdPhi_isBigO`.
-/

public section

namespace Papers.arxiv_2610_21782

open Matrix Complex Filter Asymptotics
open scoped Matrix.Norms.Operator Topology BigOperators

section CommutatorFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rewrite `(√μ) ^ 3` as `μ ^ (3 / 2 : ℝ)` for `0 ≤ μ`. -/
theorem rpow_three_halves_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.sqrt μ ^ 3 = μ ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ]
  norm_num

/-- Rewrite `(√μ) ^ 4` as `μ ^ 2` for `0 ≤ μ`. -/
theorem rpow_four_halves_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.sqrt μ ^ 4 = μ ^ 2 := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ
  calc Real.sqrt μ ^ 4 = (Real.sqrt μ ^ 2) ^ 2 := by ring
    _ = μ ^ 2 := by rw [hsq]

omit [DecidableEq ι] in
/-- Commutator identity `(I • A) * (I • B) - (I • B) * (I • A) = -commutator A B`. -/
theorem commutator_mul_I (A B : Matrix ι ι ℂ) :
    (I • A) * (I • B) - (I • B) * (I • A) = -commutator A B := by
  rw [commutator_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Leading-order group commutator approximates $e^{-s[A, B]}$ to $O(s^{3/2})$ as $s \to 0^+$.
-/
theorem groupCommutator_isBigO (A B : Matrix ι ι ℂ) :
    (fun s : ℝ ↦ groupCommutator s A B - NormedSpace.exp ((-s : ℂ) • commutator A B)) =O[𝓝[>] 0]
      (fun s ↦ s ^ (3 / 2 : ℝ)) := by
  let X := I • A
  let Y := I • B
  let L : List (Matrix ι ι ℂ) := [X, Y, -X, -Y]
  have hsum : L.sum = 0 := by
    simp only [L, List.sum_cons, List.sum_nil, add_zero]
    abel
  have hquad : listQuadCoeff L = -commutator A B := by
    have hlin : listQuadCoeff L = X * Y - Y * X := by
      simp only [L, listQuadCoeff_cons, listQuadCoeff_nil, List.sum_cons, List.sum_nil,
        add_zero, mul_neg, neg_mul, neg_neg, mul_add, mul_zero]
      module
    rw [hlin]
    exact commutator_mul_I A B
  have hL := (exp_listProd_sub_poly2_isBigO L).comp_tendsto (tendsto_const_mul_sqrt_nhdsWithin 1)
  have hL' : (fun s : ℝ ↦ groupCommutator s A B - (1 + (-s : ℂ) • commutator A B)) =O[𝓝[>] 0]
      (fun s ↦ s ^ (3 / 2 : ℝ)) := by
    refine hL.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp only [Function.comp_def, one_mul, groupCommutator_def, L, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, hsum, hquad, smul_zero, add_zero,
        Real.sq_sqrt hs.le, smul_neg, neg_smul]
      simp only [X, Y, smul_smul, ← mul_assoc]
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [rpow_three_halves_of_nonneg hs.le]
  have hexp_self : (fun s : ℝ ↦ NormedSpace.exp ((-s : ℂ) • commutator A B) -
      (1 + (-s : ℂ) • commutator A B)) =O[𝓝[>] 0] (fun s ↦ s ^ (3 / 2 : ℝ)) := by
    have ht : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (-commutator A B)) -
        (1 + (s : ℂ) • (-commutator A B))) =O[𝓝 0] (fun s ↦ s ^ 2) :=
      exp_smul_sub_taylor_two_isBigO (-commutator A B)
    have ht' := (ht.mono nhdsWithin_le_nhds).trans
      (isBigO_rpow_nhdsWithin_Ioi (a := (3 / 2 : ℝ)) (b := 2) (by norm_num) (by norm_num)
        |>.congr_left fun s ↦ by norm_num)
    refine ht'.congr_left fun s ↦ by simp [neg_smul, smul_neg]
  simpa using hL'.sub hexp_self

/-- Full 4-factor DB-QITE operator approximates $e^{-\mu [H, \psi]}$ to $O(\mu^{3/2})$. -/
theorem dbqiteFullStep_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U : Matrix.unitaryGroup ι ℂ) :
    (fun μ : ℝ ↦ ((dbqiteStepUnitary H ρ₀ hH hρ μ U *
        (U * expHermitian (-Real.sqrt μ) ρ₀ hρ * U⁻¹) : Matrix.unitaryGroup ι ℂ) :
        Matrix ι ι ℂ) -
      NormedSpace.exp ((-μ : ℂ) • commutator H (preparedDensity U ρ₀))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  refine (groupCommutator_isBigO H (preparedDensity U ρ₀)).congr_left fun μ ↦ ?_
  congr 1
  simp only [dbqiteStepUnitary_def, Matrix.UnitaryGroup.mul_val, coe_expHermitian,
    conj_expHermitian, groupCommutator_def, Complex.ofReal_neg, neg_mul]

omit [DecidableEq ι] in
/-- Quadratic basis combination $a X^2 + b X Y + c Y X + d Y^2$ for symbolic list expansions. -/
noncomputable def qbasis (X Y : Matrix ι ι ℂ) (a b c d : ℂ) : Matrix ι ι ℂ :=
  a • (X * X) + b • (X * Y) + c • (Y * X) + d • (Y * Y)

omit [DecidableEq ι] in
/-- Congruence helper for `qbasis`. -/
theorem qbasis_congr {X Y : Matrix ι ι ℂ} {a b c d a' b' c' d' : ℂ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    qbasis X Y a b c d = qbasis X Y a' b' c' d' := by rw [ha, hb, hc, hd]

omit [DecidableEq ι] in
private noncomputable def cbasis (X Y : Matrix ι ι ℂ) (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) :
    Matrix ι ι ℂ :=
  a₁ • (X * (X * X)) + a₂ • (X * (X * Y)) + a₃ • (X * (Y * X)) + a₄ • (X * (Y * Y)) +
    a₅ • (Y * (X * X)) + a₆ • (Y * (X * Y)) + a₇ • (Y * (Y * X)) + a₈ • (Y * (Y * Y))

omit [DecidableEq ι] in
private lemma cbasis_congr {X Y : Matrix ι ι ℂ}
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : ℂ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄)
    (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) (h₇ : a₇ = b₇) (h₈ : a₈ = b₈) :
    cbasis X Y a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ = cbasis X Y b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ := by
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

omit [DecidableEq ι] in
private lemma higherOrder_list_coeffs (X Y : Matrix ι ι ℂ) :
    let φ : ℂ := goldenRatio
    let L : List (Matrix ι ι ℂ) :=
      [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X, Y]
    L.sum = 0 ∧ listQuadCoeff L = X * Y - Y * X ∧ listCubicCoeff L = 0 := by
  intro φ L
  have hphi : (goldenRatio : ℂ) ^ 2 + (goldenRatio : ℂ) = 1 := by
    exact_mod_cast goldenRatio_sq_add_self
  change φ ^ 2 + φ = 1 at hphi
  have hphi2 : φ ^ 2 = 1 - φ := by linear_combination hphi
  have hphi3 : φ ^ 3 = 2 * φ - 1 := by linear_combination (φ - 1) * hphi
  let L5 : List (Matrix ι ι ℂ) := [Y]
  let L4 : List (Matrix ι ι ℂ) := (1 - φ) • X :: L5
  let L3 : List (Matrix ι ι ℂ) := (-(1 + φ)) • Y :: L4
  let L2 : List (Matrix ι ι ℂ) := -X :: L3
  let L1 : List (Matrix ι ι ℂ) := φ • Y :: L2
  have hs5 : L5.sum = Y := by simp [L5]
  have hs4 : L4.sum = (1 - φ) • X + Y := by simp [L4, hs5]
  have hs3 : L3.sum = (1 - φ) • X + (-φ) • Y := by
    simp only [L3, List.sum_cons, hs4]; module
  have hs2 : L2.sum = (-φ) • X + (-φ) • Y := by
    simp only [L2, List.sum_cons, hs3]; module
  have hs1 : L1.sum = (-φ) • X := by
    simp only [L1, List.sum_cons, hs2]; module
  have hs0 : L.sum = 0 := by
    change (φ • X :: L1).sum = 0
    simp only [List.sum_cons, hs1]; module
  have hq5 : listQuadCoeff L5 = qbasis X Y 0 0 0 (2⁻¹) := by simp [L5, qbasis]
  have hq4 : listQuadCoeff L4 = qbasis X Y (1 - 3 / 2 * φ) (1 - φ) 0 (2⁻¹) := by
    rw [listQuadCoeff_cons, hs5, hq5]
    trans qbasis X Y (2⁻¹ * (1 - φ) ^ 2) (1 - φ) 0 (2⁻¹)
    · simp only [qbasis, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zero_smul]; module
    · exact qbasis_congr (by ring_nf; rw [hphi2]; ring) rfl rfl rfl
  have hq3 : listQuadCoeff L3 = qbasis X Y (1 - 3 / 2 * φ) (1 - φ) (-φ) ((1 - φ) / 2) := by
    rw [listQuadCoeff_cons, hs4, hq4]
    trans qbasis X Y (1 - 3 / 2 * φ) (1 - φ) (-(1 + φ) * (1 - φ))
        (2⁻¹ * (-(1 + φ)) ^ 2 + -(1 + φ) + 2⁻¹)
    · simp only [qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        zero_smul]; module
    · exact qbasis_congr rfl rfl (by ring_nf; rw [hphi2]; ring) (by ring_nf; rw [hphi2]; ring)
  have hq2 : listQuadCoeff L2 = qbasis X Y ((1 - φ) / 2) 1 (-φ) ((1 - φ) / 2) := by
    rw [listQuadCoeff_cons, hs3, hq3]
    trans qbasis X Y (2⁻¹ - (1 - φ) + (1 - 3 / 2 * φ)) (φ + (1 - φ)) (-φ) ((1 - φ) / 2)
    · simp only [qbasis, Matrix.mul_add, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg]; module
    · exact qbasis_congr (by ring) (by ring) rfl rfl
  have hq1 : listQuadCoeff L1 = qbasis X Y ((1 - φ) / 2) 1 (-1) 0 := by
    rw [listQuadCoeff_cons, hs2, hq2]
    trans qbasis X Y ((1 - φ) / 2) 1 (-(φ * φ) - φ) (2⁻¹ * φ ^ 2 - φ * φ + (1 - φ) / 2)
    · simp only [qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; module
    · exact qbasis_congr rfl rfl (by ring_nf; rw [hphi2]; ring) (by ring_nf; rw [hphi2]; ring)
  have hq0 : listQuadCoeff L = X * Y - Y * X := by
    change listQuadCoeff (φ • X :: L1) = X * Y - Y * X
    rw [listQuadCoeff_cons, hs1, hq1]
    trans qbasis X Y (2⁻¹ * φ ^ 2 - φ * φ + (1 - φ) / 2) 1 (-1) 0
    · simp only [qbasis, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zero_smul]; module
    · have h0q : 2⁻¹ * φ ^ 2 - φ * φ + (1 - φ) / 2 = (0 : ℂ) := by ring_nf; rw [hphi2]; ring
      rw [qbasis_congr h0q rfl rfl rfl]
      simp only [qbasis, zero_smul, one_smul, neg_one_smul, add_zero]; abel
  have hc5 : listCubicCoeff L5 = cbasis X Y 0 0 0 0 0 0 0 (6⁻¹) := by
    simp [L5, cbasis, mul_assoc]
  have hc4 : listCubicCoeff L4 =
      cbasis X Y ((5 - 8 * φ) / 6) ((2 - 3 * φ) / 2) 0 ((1 - φ) / 2) 0 0 0 (6⁻¹) := by
    rw [listCubicCoeff_cons, hs5, hq5, hc5]
    trans cbasis X Y (6⁻¹ * (1 - φ) ^ 3) (2⁻¹ * (1 - φ) ^ 2) 0 ((1 - φ) * 2⁻¹) 0 0 0 (6⁻¹)
    · simp only [cbasis, qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_assoc, zero_smul, Matrix.mul_zero]; module
    · exact cbasis_congr (by ring_nf; rw [hphi3, hphi2]; ring)
        (by ring_nf; rw [hphi2]; ring) rfl (by ring) rfl rfl rfl rfl
  have hc3 : listCubicCoeff L3 = cbasis X Y ((5 - 8 * φ) / 6) ((2 - 3 * φ) / 2) 0
      ((1 - φ) / 2) ((1 - 2 * φ) / 2) (-φ) (2⁻¹) ((1 - 2 * φ) / 6) := by
    rw [listCubicCoeff_cons, hs4, hq4, hc4]
    trans cbasis X Y ((5 - 8 * φ) / 6) ((2 - 3 * φ) / 2) 0 ((1 - φ) / 2)
        (-(1 + φ) * (1 - 3 / 2 * φ)) (-(1 + φ) * (1 - φ)) (2⁻¹ * (1 + φ) ^ 2 * (1 - φ))
        (6⁻¹ * (-(1 + φ)) ^ 3 + 2⁻¹ * (-(1 + φ)) ^ 2 + -(1 + φ) * 2⁻¹ + 6⁻¹)
    · simp only [cbasis, qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_assoc, zero_smul, Matrix.mul_zero]; module
    · exact cbasis_congr rfl rfl rfl rfl (by ring_nf; rw [hphi2]; ring)
        (by ring_nf; rw [hphi2]; ring) (by ring_nf; rw [hphi3, hphi2]; ring)
        (by linear_combination (-6⁻¹ * (φ - 1)) * hphi)
  have hc2 : listCubicCoeff L2 = cbasis X Y ((1 - 2 * φ) / 6) (-φ) φ 0
      ((1 - 2 * φ) / 2) (-φ) (2⁻¹) ((1 - 2 * φ) / 6) := by
    rw [listCubicCoeff_cons, hs3, hq3, hc3]
    trans cbasis X Y (-6⁻¹ + 2⁻¹ * (1 - φ) - (1 - 3 / 2 * φ) + (5 - 8 * φ) / 6)
        (2⁻¹ * (-φ) - (1 - φ) + (2 - 3 * φ) / 2) φ 0
        ((1 - 2 * φ) / 2) (-φ) (2⁻¹) ((1 - 2 * φ) / 6)
    · simp only [cbasis, qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_assoc, zero_smul]; module
    · exact cbasis_congr (by ring) (by ring) rfl rfl rfl rfl rfl rfl
  have hc1 : listCubicCoeff L1 = cbasis X Y ((1 - 2 * φ) / 6) (-φ) φ 0 0 0 0 0 := by
    rw [listCubicCoeff_cons, hs2, hq2, hc2]
    trans cbasis X Y ((1 - 2 * φ) / 6) (-φ) φ 0 (φ * ((1 - φ) / 2) + (1 - 2 * φ) / 2)
        (φ * 1 + -φ) (2⁻¹ * φ ^ 2 * (-φ) + φ * -φ + 2⁻¹)
        (6⁻¹ * φ ^ 3 + 2⁻¹ * φ ^ 2 * (-φ) + φ * ((1 - φ) / 2) + (1 - 2 * φ) / 6)
    · simp only [cbasis, qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_assoc, zero_smul]; module
    · exact cbasis_congr rfl rfl rfl rfl (by ring_nf; rw [hphi2]; ring) (by ring)
        (by ring_nf; rw [hphi3, hphi2]; ring) (by ring_nf; rw [hphi3, hphi2]; ring)
  have hc0 : listCubicCoeff L = 0 := by
    change listCubicCoeff (φ • X :: L1) = 0
    rw [listCubicCoeff_cons, hs1, hq1, hc1]
    trans cbasis X Y
        (6⁻¹ * φ ^ 3 + 2⁻¹ * φ ^ 2 * (-φ) + φ * ((1 - φ) / 2) + (1 - 2 * φ) / 6)
        (φ * 1 + -φ) (φ * -1 + φ) 0 0 0 0 0
    · simp only [cbasis, qbasis, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_assoc, zero_smul, Matrix.mul_zero]; module
    · have h1 : (6⁻¹ : ℂ) * φ ^ 3 + 2⁻¹ * φ ^ 2 * (-φ) + φ * ((1 - φ) / 2) +
          (1 - 2 * φ) / 6 = (0 : ℂ) := by ring_nf; rw [hphi3, hphi2]; ring
      have h2 : φ * 1 + -φ = (0 : ℂ) := by ring
      have h3 : φ * -1 + φ = (0 : ℂ) := by ring
      rw [cbasis_congr h1 h2 h3 rfl rfl rfl rfl rfl]
      simp [cbasis]
  exact ⟨hs0, hq0, hc0⟩

/-- Golden-ratio 6-factor product `higherOrderCommutator` approximates $e^{-\mu[A, B]}$
to $O(\mu^2)$ as $\mu \to 0^+$ (Appendix B.1, Eqs. (569)--(576)). -/
theorem higherOrderCommutator_isBigO (A B : Matrix ι ι ℂ) :
    (fun μ : ℝ ↦ higherOrderCommutator μ A B -
        NormedSpace.exp ((-μ : ℂ) • commutator A B)) =O[𝓝[>] 0] (fun μ ↦ μ ^ 2) := by
  let φ : ℂ := goldenRatio
  let X := I • A
  let Y := I • B
  let L : List (Matrix ι ι ℂ) := [φ • X, φ • Y, -X, (-(1 + φ)) • Y, (1 - φ) • X, Y]
  obtain ⟨hsum, hquad0, hcubic⟩ := higherOrder_list_coeffs X Y
  have hquad : listQuadCoeff L = -commutator A B := hquad0.trans (commutator_mul_I A B)
  have hL := (exp_listProd_sub_poly3_isBigO L).comp_tendsto (tendsto_const_mul_sqrt_nhdsWithin 1)
  have hL' : (fun μ : ℝ ↦ higherOrderCommutator μ A B - (1 + (-μ : ℂ) • commutator A B)) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ 2) := by
    refine hL.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      have hsc (c : ℝ) (M : Matrix ι ι ℂ) :
          (Real.sqrt μ : ℂ) • ((c : ℂ) • (I • M)) =
            (((c * Real.sqrt μ : ℝ) : ℂ) * I) • M := by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      have hL_prod :
          (L.map (fun M ↦ NormedSpace.exp (((1 * Real.sqrt μ : ℝ) : ℂ) • M))).prod =
            higherOrderCommutator μ A B := by
        simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_mul, mul_one,
          higherOrderCommutator_def, ← mul_assoc]
        have hs1 : (Real.sqrt μ : ℂ) • (φ • X) =
            (((goldenRatio * Real.sqrt μ : ℝ) : ℂ) * I) • A := hsc goldenRatio A
        have hs2 : (Real.sqrt μ : ℂ) • (φ • Y) =
            (((goldenRatio * Real.sqrt μ : ℝ) : ℂ) * I) • B := hsc goldenRatio B
        have hs3 : (Real.sqrt μ : ℂ) • (-X) =
            ((((-1 : ℝ) * Real.sqrt μ : ℝ) : ℂ) * I) • A := by
          dsimp only [X]
          rw [smul_neg, smul_smul, ← neg_smul]
          congr 1; push_cast; ring
        have hs4 : (Real.sqrt μ : ℂ) • ((-(1 + φ)) • Y) =
            ((((-(1 + goldenRatio)) * Real.sqrt μ : ℝ) : ℂ) * I) • B := by
          have heq : (-(1 + φ)) = ((-(1 + goldenRatio) : ℝ) : ℂ) := by
            dsimp only [φ]; push_cast; rfl
          rw [heq]; exact hsc (-(1 + goldenRatio)) B
        have hs5 : (Real.sqrt μ : ℂ) • ((1 - φ) • X) =
            ((((1 - goldenRatio) * Real.sqrt μ : ℝ) : ℂ) * I) • A := by
          have heq : (1 - φ) = ((1 - goldenRatio : ℝ) : ℂ) := by
            dsimp only [φ]; push_cast; rfl
          rw [heq]; exact hsc (1 - goldenRatio) A
        have hs6 : (Real.sqrt μ : ℂ) • Y = ((Real.sqrt μ : ℂ) * I) • B := by
          dsimp only [Y]; rw [smul_smul]
        rw [hs1, hs2, hs3, hs4, hs5, hs6]
      dsimp only [Function.comp_def]
      rw [hL_prod, hsum, hquad, hcubic]
      simp [Real.sq_sqrt hμ.le, smul_neg, neg_smul]
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      simp [rpow_four_halves_of_nonneg hμ.le]
  have hexp_self : (fun μ : ℝ ↦ NormedSpace.exp ((-μ : ℂ) • commutator A B) -
      (1 + (-μ : ℂ) • commutator A B)) =O[𝓝[>] 0] (fun μ ↦ μ ^ 2) := by
    have ht := (exp_smul_sub_taylor_two_isBigO (-commutator A B)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine ht.congr_left fun μ ↦ by simp [neg_smul, smul_neg]
  simpa using hL'.sub hexp_self

/-- Full 6-factor higher-order DB-QITE operator approximates $e^{-\mu [H, \psi]}$ to $O(\mu^2)$
(Appendix B.1, Eqs. (580)--(585)). -/
theorem higherOrderDbqiteFullStep_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U : Matrix.unitaryGroup ι ℂ) :
    (fun μ : ℝ ↦ ((higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ U *
        (U * expHermitian (Real.sqrt μ) ρ₀ hρ * U⁻¹) : Matrix.unitaryGroup ι ℂ) :
        Matrix ι ι ℂ) -
      NormedSpace.exp ((-μ : ℂ) • commutator H (preparedDensity U ρ₀))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ 2) := by
  refine (higherOrderCommutator_isBigO H (preparedDensity U ρ₀)).congr_left fun μ ↦ ?_
  congr 1
  simp only [higherOrderDbqiteStepUnitary_def, Matrix.UnitaryGroup.mul_val, coe_expHermitian,
    conj_expHermitian, higherOrderCommutator_def, one_mul, neg_one_mul]

/-- Un-Trotterized golden-ratio product `higherOrderCommutator μ H (qcgdPhi ρ₀ U γ k)`
approximates $e^{-\mu [H, \phi_k]}$ to $O(\mu^2)$ (Appendix B.2, Eqs. (591)--(597)). -/
theorem higherOrderCommutator_qcgdPhi_isBigO (H ρ₀ : Matrix ι ι ℂ) (k : ℕ)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    (fun μ : ℝ ↦ higherOrderCommutator μ H (qcgdPhi ρ₀ U γ k) -
      NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ 2) :=
  higherOrderCommutator_isBigO H (qcgdPhi ρ₀ U γ k)

end CommutatorFormulas

section ReflectionLists
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma reflectionProdAsc_succ_right (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    ∀ (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (θ : Fin (k + 1) → ℝ),
      reflectionProdAsc ρ₀ hρ (k + 1) U θ =
        reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc) *
          (U (Fin.last k) * expHermitian (-(θ (Fin.last k))) ρ₀ hρ * (U (Fin.last k))⁻¹)
  | 0, U, θ => by simp [reflectionProdAsc_succ, reflectionProdAsc_zero, Fin.last]
  | k + 1, U, θ => by
    have hU : (fun j : Fin k ↦ U j.castSucc.succ) = fun j ↦ U j.succ.castSucc :=
      funext fun _ ↦ congrArg U (Fin.ext rfl)
    have hθ : (fun j : Fin k ↦ θ j.castSucc.succ) = fun j ↦ θ j.succ.castSucc :=
      funext fun _ ↦ congrArg θ (Fin.ext rfl)
    have hl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    rw [reflectionProdAsc_succ, reflectionProdAsc_succ_right ρ₀ hρ k (fun j ↦ U j.succ)
      (fun j ↦ θ j.succ), ← mul_assoc, hU, hθ, hl]
    congr 1
    symm
    exact reflectionProdAsc_succ ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc)

/-- Cancellation identity `reflectionProdDesc * reflectionProdAsc = 1`. -/
theorem reflectionProdDesc_mul_reflectionProdAsc (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    ∀ (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (θ : Fin k → ℝ),
      reflectionProdDesc ρ₀ hρ k U θ * reflectionProdAsc ρ₀ hρ k U θ = 1
  | 0, _, _ => by simp
  | k + 1, U, θ => by
    rw [reflectionProdDesc_succ, reflectionProdAsc_succ_right, mul_assoc,
      ← mul_assoc (reflectionProdDesc _ _ _ _ _),
      reflectionProdDesc_mul_reflectionProdAsc ρ₀ hρ k, one_mul]
    calc (U (Fin.last k) * expHermitian (θ (Fin.last k)) ρ₀ hρ * (U (Fin.last k))⁻¹) *
          (U (Fin.last k) * expHermitian (-(θ (Fin.last k))) ρ₀ hρ * (U (Fin.last k))⁻¹)
        = U (Fin.last k) * (expHermitian (θ (Fin.last k)) ρ₀ hρ *
            expHermitian (-(θ (Fin.last k))) ρ₀ hρ) * (U (Fin.last k))⁻¹ := by group
      _ = 1 := by rw [← expHermitian_add, add_neg_cancel, expHermitian_zero]; group

/-- Cancellation identity `reflectionProdAsc * reflectionProdDesc = 1`. -/
theorem reflectionProdAsc_mul_reflectionProdDesc (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (θ : Fin k → ℝ) :
    reflectionProdAsc ρ₀ hρ k U θ * reflectionProdDesc ρ₀ hρ k U θ = 1 :=
  mul_eq_one_iff_eq_inv.mpr
    (inv_eq_of_mul_eq_one_right (reflectionProdDesc_mul_reflectionProdAsc ρ₀ hρ k U θ)).symm

/-- Descending generator list corresponding to `reflectionProdDesc`. -/
noncomputable def descGenList (ρ₀ : Matrix ι ι ℂ) :
    (k : ℕ) → (Fin k → Matrix.unitaryGroup ι ℂ) → (Fin k → ℝ) → List (Matrix ι ι ℂ)
  | 0, _, _ => []
  | k + 1, U, c =>
      (((c (Fin.last k) : ℝ) : ℂ) * I) • preparedDensity (U (Fin.last k)) ρ₀ ::
        descGenList ρ₀ k (fun j ↦ U j.castSucc) (fun j ↦ c j.castSucc)

/-- Ascending inverse generator list corresponding to `reflectionProdAsc`. -/
noncomputable def ascGenList (ρ₀ : Matrix ι ι ℂ) :
    (k : ℕ) → (Fin k → Matrix.unitaryGroup ι ℂ) → (Fin k → ℝ) → List (Matrix ι ι ℂ)
  | 0, _, _ => []
  | k + 1, U, c =>
      (((-(c 0) : ℝ) : ℂ) * I) • preparedDensity (U 0) ρ₀ ::
        ascGenList ρ₀ k (fun j ↦ U j.succ) (fun j ↦ c j.succ)

/-- Exponential product of `descGenList` evaluates to `reflectionProdDesc`. -/
theorem descGenList_prod (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    ∀ (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ) (α : ℝ),
      ((descGenList ρ₀ k U c).map (fun M ↦ NormedSpace.exp ((α : ℂ) • M))).prod =
        (reflectionProdDesc ρ₀ hρ k U (fun j ↦ α * c j) : Matrix ι ι ℂ)
  | 0, _, _, _ => by simp [descGenList]
  | k + 1, U, c, α => by
    rw [descGenList, List.map_cons, List.prod_cons, reflectionProdDesc_succ, conj_expHermitian,
      Matrix.UnitaryGroup.mul_val, coe_expHermitian]
    congr 1
    · rw [smul_smul, Complex.ofReal_mul, mul_assoc]
    · exact descGenList_prod ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ c j.castSucc) α

/-- Exponential product of `ascGenList` evaluates to `reflectionProdAsc`. -/
theorem ascGenList_prod (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    ∀ (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ) (α : ℝ),
      ((ascGenList ρ₀ k U c).map (fun M ↦ NormedSpace.exp ((α : ℂ) • M))).prod =
        (reflectionProdAsc ρ₀ hρ k U (fun j ↦ α * c j) : Matrix ι ι ℂ)
  | 0, _, _, _ => by simp [ascGenList]
  | k + 1, U, c, α => by
    rw [ascGenList, List.map_cons, List.prod_cons, reflectionProdAsc_succ, conj_expHermitian,
      Matrix.UnitaryGroup.mul_val, coe_expHermitian]
    congr 1
    · rw [smul_smul, Complex.ofReal_neg, Complex.ofReal_neg, Complex.ofReal_mul]
      congr 1; ring
    · exact ascGenList_prod ρ₀ hρ k (fun j ↦ U j.succ) (fun j ↦ c j.succ) α

/-- Sum of generators in `descGenList`. -/
theorem descGenList_sum (ρ₀ : Matrix ι ι ℂ) :
    ∀ (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ),
      (descGenList ρ₀ k U c).sum =
        I • ∑ j : Fin k, (c j : ℂ) • preparedDensity (U j) ρ₀
  | 0, _, _ => by simp [descGenList]
  | k + 1, U, c => by
    simp only [descGenList, List.sum_cons, descGenList_sum, Fin.sum_univ_castSucc, smul_add,
      smul_smul]
    rw [add_comm]
    congr 2; ring

/-- Sum of generators in `ascGenList`. -/
theorem ascGenList_sum (ρ₀ : Matrix ι ι ℂ) :
    ∀ (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ),
      (ascGenList ρ₀ k U c).sum =
        -(I • ∑ j : Fin k, (c j : ℂ) • preparedDensity (U j) ρ₀)
  | 0, _, _ => by simp [ascGenList]
  | k + 1, U, c => by
    simp only [ascGenList, List.sum_cons, ascGenList_sum, Fin.sum_univ_succ, smul_add, neg_add,
      smul_smul, Complex.ofReal_neg, neg_mul, neg_smul]
    congr 2; ring

/-- First-order Taylor expansion of `reflectionProdDesc` with error `O(α^2)`. -/
theorem reflectionProdDesc_taylor1 (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ) :
    (fun α : ℝ ↦ (reflectionProdDesc ρ₀ hρ k U (fun j ↦ α * c j) : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • (I • ∑ j : Fin k, (c j : ℂ) • preparedDensity (U j) ρ₀))) =O[𝓝 0]
      (fun α ↦ α ^ 2) := by
  let L := descGenList ρ₀ k U c
  have h2 := (exp_listProd_sub_poly2_isBigO L).trans
    (isBigO_pow_nhds_zero (n := 2) (m := 3) (by omega))
  have hq : (fun α : ℝ ↦ ((α ^ 2 : ℝ) : ℂ) • listQuadCoeff L) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    smul_pow_isBigO_pow (le_refl 2) _
  refine (h2.add hq).congr_left fun α ↦ ?_
  simp only [L, descGenList_prod ρ₀ hρ, descGenList_sum]; abel

/-- First-order Taylor expansion of `reflectionProdAsc` with error `O(α^2)`. -/
theorem reflectionProdAsc_taylor1 (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ) :
    (fun α : ℝ ↦ (reflectionProdAsc ρ₀ hρ k U (fun j ↦ α * c j) : Matrix ι ι ℂ) -
      (1 + (α : ℂ) • (-(I • ∑ j : Fin k, (c j : ℂ) • preparedDensity (U j) ρ₀)))) =O[𝓝 0]
      (fun α ↦ α ^ 2) := by
  let L := ascGenList ρ₀ k U c
  have h2 := (exp_listProd_sub_poly2_isBigO L).trans
    (isBigO_pow_nhds_zero (n := 2) (m := 3) (by omega))
  have hq : (fun α : ℝ ↦ ((α ^ 2 : ℝ) : ℂ) • listQuadCoeff L) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    smul_pow_isBigO_pow (le_refl 2) _
  refine (h2.add hq).congr_left fun α ↦ ?_
  simp only [L, ascGenList_prod ρ₀ hρ, ascGenList_sum]; abel

private lemma reflectionProdAsc_sub_one_isBigO (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin k → Matrix.unitaryGroup ι ℂ) (c : Fin k → ℝ) :
    (fun α : ℝ ↦ (reflectionProdAsc ρ₀ hρ k U (fun j ↦ α * c j) : Matrix ι ι ℂ) - 1) =O[𝓝 0]
      (fun α ↦ α) := by
  let S := -(I • ∑ j : Fin k, (c j : ℂ) • preparedDensity (U j) ρ₀)
  have h1 := ((reflectionProdAsc_taylor1 ρ₀ hρ k U c).trans
    (isBigO_pow_nhds_zero (n := 1) (m := 2) (by omega))).congr_right fun α ↦ pow_one α
  have hlin : (fun α : ℝ ↦ (α : ℂ) • S) =O[𝓝 0] (fun α ↦ α) :=
    (smul_pow_isBigO_pow (le_refl 1) S).congr (fun α ↦ by simp [pow_one]) (fun α ↦ pow_one α)
  refine (h1.add hlin).congr_left fun α ↦ ?_
  dsimp only [S]; abel

/-- Rewrite `qcgdPhi ρ₀ U γ k` as a `Fin (k + 1)` sum. -/
theorem qcgdPhi_eq_univ (ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ)
    (γ : ℕ → ℝ) (k : ℕ) :
    qcgdPhi ρ₀ U γ k =
      ∑ j : Fin (k + 1), (qcgdCoeff γ k j.1 : ℂ) • preparedDensity (U j.1) ρ₀ := by
  rw [qcgdPhi_def, ← Fin.sum_univ_eq_sum_range]

end ReflectionLists

section LeadingQCGD
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Full 4-factor Trotterized QCGD operator including the rightmost factor
$e^{-i\sqrt{\mu} c_k \psi_k}$ omitted in Eq. (295), for asymptotic comparison with
$e^{-\mu [H, \phi_k]}$ (Eqs. (274)--(285)). -/
noncomputable def qcgdFullStep (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) : Matrix.unitaryGroup ι ℂ :=
  qcgdStepUnitary H ρ₀ hH hρ k U μ (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) *
    (U (Fin.last k) * expHermitian (-Real.sqrt μ * qcgdCoeff γ k k) ρ₀ hρ *
      (U (Fin.last k))⁻¹)

/-- Unfolding definition of `qcgdFullStep`. -/
theorem qcgdFullStep_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) :
    qcgdFullStep H ρ₀ hH hρ k U μ γ =
      qcgdStepUnitary H ρ₀ hH hρ k U μ (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) *
        (U (Fin.last k) * expHermitian (-Real.sqrt μ * qcgdCoeff γ k k) ρ₀ hρ *
          (U (Fin.last k))⁻¹) := by rfl

private lemma unitary_commutator_isBigO (A B : Matrix ι ι ℂ) (V W : ℝ → Matrix ι ι ℂ)
    (hV : (fun α ↦ V α - (1 + (α : ℂ) • (I • B))) =O[𝓝 0] (fun α ↦ α ^ 2))
    (hW1 : (fun α ↦ W α - 1) =O[𝓝 0] (fun α ↦ α))
    (hVW : ∀ α, V α * W α = 1) :
    (fun α : ℝ ↦ NormedSpace.exp (((α : ℂ) * I) • A) * V α *
        NormedSpace.exp ((((-α : ℝ) : ℂ) * I) • A) * W α -
      (1 + ((α ^ 2 : ℝ) : ℂ) • (-commutator A B))) =O[𝓝 0] (fun α ↦ α ^ 3) := by
  let X := I • A; let Y := I • B
  let P : ℝ → Matrix ι ι ℂ := fun α ↦ NormedSpace.exp ((α : ℂ) • X)
  let Q : ℝ → Matrix ι ι ℂ := fun α ↦ NormedSpace.exp (((-α : ℝ) : ℂ) • X)
  let E₂ : ℝ → Matrix ι ι ℂ := fun α ↦ V α - (1 + (α : ℂ) • Y)
  have hPQ : ∀ α : ℝ, P α * Q α = 1 := fun α ↦ by
    dsimp only [P, Q]
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)]
    have h0 : ((α : ℂ) • X) + (((-α : ℝ) : ℂ) • X) = 0 := by
      rw [Complex.ofReal_neg, ← add_smul]; simp
    rw [h0, NormedSpace.exp_zero]
  have hP2 : (fun α ↦ P α - (1 + (α : ℂ) • X)) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    exp_smul_sub_taylor_two_isBigO X
  have hQ2 : (fun α ↦ Q α - (1 + (α : ℂ) • (-X))) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (exp_smul_sub_taylor_two_isBigO (-X)).congr_left fun α ↦ by
      simp [Q, Complex.ofReal_neg, neg_smul, smul_neg]
  have hP1 : (fun α ↦ P α - 1) =O[𝓝 0] (fun α ↦ α) := exp_smul_sub_taylor_one_isBigO X
  have hQ1_sub : (fun α ↦ Q α - 1) =O[𝓝 0] (fun α ↦ α) :=
    (exp_smul_sub_taylor_one_isBigO (-X)).congr_left fun α ↦ by
      simp [Q, Complex.ofReal_neg, neg_smul, smul_neg]
  have hQ1 : Q =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (exp_smul_isBigO_one (-X)).congr_left fun α ↦ by
      simp [Q, Complex.ofReal_neg, neg_smul, smul_neg]
  have hW1_bound : W =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    ((hW1.trans (isLittleO_id_one (E'' := ℝ) (F'' := ℝ)).isBigO).add
      (isBigO_const_one ℝ (1 : Matrix ι ι ℂ) (𝓝 0))).congr_left fun α ↦ by abel
  have hY0 : (fun α : ℝ ↦ Y - (Y + (α : ℂ) • (0 : Matrix ι ι ℂ))) =O[𝓝 0] (fun α ↦ α ^ 2) := by
    simpa only [smul_zero, add_zero, sub_self] using
      (isBigO_zero (fun α : ℝ ↦ α ^ 2) (𝓝 0) : (fun _ : ℝ ↦ (0 : Matrix ι ι ℂ)) =O[𝓝 0] _)
  have hPY : (fun α ↦ P α * Y - (Y + (α : ℂ) • (X * Y))) =O[𝓝 0] (fun α ↦ α ^ 2) :=
    (taylor1_mul le_rfl hP2 hY0).congr_left fun α ↦ by simp
  have hPYQ : (fun α ↦ (P α * Y * Q α - Y) - (α : ℂ) • (-commutator A B)) =O[𝓝 0]
      (fun α ↦ α ^ 2) := by
    refine (taylor1_mul le_rfl hPY hQ2).congr_left fun α ↦ ?_
    have hcom : Y * (-X) + X * Y = -commutator A B := by
      dsimp only [X, Y]; rw [mul_neg, add_comm, ← sub_eq_add_neg]; exact commutator_mul_I A B
    simp only [mul_one, hcom]; abel
  have hα : (fun α : ℝ ↦ (α : ℂ)) =O[𝓝 0] (fun α ↦ α) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun α ↦ by simp)
  have hlin_term : (fun α : ℝ ↦
      (α : ℂ) • (P α * Y * Q α - Y) - ((α ^ 2 : ℝ) : ℂ) • (-commutator A B)) =O[𝓝 0]
      (fun α ↦ α ^ 3) := by
    refine (hα.smul hPYQ).congr (fun α ↦ ?_) (fun α ↦ by ring)
    simp only [smul_sub, smul_smul, pow_two, Complex.ofReal_mul]
  have hE1 : (fun α ↦ (P α - 1) * E₂ α * Q α) =O[𝓝 0] (fun α ↦ α ^ 3) :=
    ((hP1.mul hV).mul hQ1).congr_right fun α ↦ by ring
  have hE2 : (fun α ↦ E₂ α * (Q α - 1)) =O[𝓝 0] (fun α ↦ α ^ 3) :=
    (hV.mul hQ1_sub).congr_right fun α ↦ by ring
  have hPVQ : (fun α ↦ (P α * V α * Q α - V α) -
      ((α ^ 2 : ℝ) : ℂ) • (-commutator A B)) =O[𝓝 0] (fun α ↦ α ^ 3) := by
    refine ((hlin_term.add hE1).add hE2).congr_left fun α ↦ ?_
    have hVeq : V α = 1 + (α : ℂ) • Y + E₂ α := by simp [E₂]
    calc ((α : ℂ) • (P α * Y * Q α - Y) - ((α ^ 2 : ℝ) : ℂ) • (-commutator A B)) +
          (P α - 1) * E₂ α * Q α + E₂ α * (Q α - 1)
        = (P α * (1 + (α : ℂ) • Y + E₂ α) * Q α - (1 + (α : ℂ) • Y + E₂ α)) -
            ((α ^ 2 : ℝ) : ℂ) • (-commutator A B) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            mul_one, one_mul, smul_sub, hPQ α]
          abel
      _ = (P α * V α * Q α - V α) - ((α ^ 2 : ℝ) : ℂ) • (-commutator A B) := by rw [← hVeq]
  have hmain1 : (fun α ↦ ((P α * V α * Q α - V α) -
      ((α ^ 2 : ℝ) : ℂ) • (-commutator A B)) * W α) =O[𝓝 0] (fun α ↦ α ^ 3) := by
    simpa using hPVQ.mul hW1_bound
  have hmain2 : (fun α ↦
      (((α ^ 2 : ℝ) : ℂ) • (-commutator A B)) * (W α - 1)) =O[𝓝 0] (fun α ↦ α ^ 3) :=
    ((smul_pow_isBigO_pow (le_refl 2) (-commutator A B)).mul hW1).congr_right fun α ↦ by ring
  refine (hmain1.add hmain2).congr_left fun α ↦ ?_
  have hVWa : (P α * V α * Q α - V α) * W α = P α * V α * Q α * W α - 1 := by
    rw [sub_mul, hVW α]
  have hPQ_eq : P α = NormedSpace.exp (((α : ℂ) * I) • A) := by simp [P, X, smul_smul]
  have hQQ_eq : Q α = NormedSpace.exp ((((-α : ℝ) : ℂ) * I) • A) := by simp [Q, X, smul_smul]
  rw [← hPQ_eq, ← hQQ_eq, sub_mul, hVWa]
  simp only [mul_sub, mul_one]; abel

private lemma qcgdFullStep_eq (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) :
    (qcgdFullStep H ρ₀ hH hρ k U μ γ : Matrix ι ι ℂ) =
      NormedSpace.exp (((Real.sqrt μ : ℂ) * I) • H) *
        (reflectionProdDesc ρ₀ hρ (k + 1) U
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) *
        NormedSpace.exp ((((-Real.sqrt μ : ℝ) : ℂ) * I) • H) *
        (reflectionProdAsc ρ₀ hρ (k + 1) U
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) : Matrix ι ι ℂ) := by
  have hdesc : (U (Fin.last k) * expHermitian (Real.sqrt μ) ρ₀ hρ * (U (Fin.last k))⁻¹) *
        reflectionProdDesc ρ₀ hρ k (fun j ↦ U j.castSucc)
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) =
      reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) := by
    rw [reflectionProdDesc_succ]; simp [Fin.val_last]
  have hasc : reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc)
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) *
        (U (Fin.last k) * expHermitian (-Real.sqrt μ * qcgdCoeff γ k k) ρ₀ hρ *
          (U (Fin.last k))⁻¹) =
      reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) := by
    rw [reflectionProdAsc_succ_right]; simp [Fin.val_last]
  have hunit : qcgdFullStep H ρ₀ hH hρ k U μ γ =
      expHermitian (Real.sqrt μ) H hH *
        reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) *
        expHermitian (-Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) := by
    rw [qcgdFullStep_def, qcgdStepUnitary_def, ← hdesc, ← hasc]; group
  rw [hunit]; simp only [Matrix.UnitaryGroup.mul_val, coe_expHermitian]

private lemma qcgdFullStep_fin_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (γ : ℕ → ℝ) :
    let Φ := ∑ j : Fin (k + 1), (qcgdCoeff γ k j.1 : ℂ) • preparedDensity (U j) ρ₀
    (fun μ : ℝ ↦ (qcgdFullStep H ρ₀ hH hρ k U μ γ : Matrix ι ι ℂ) -
      NormedSpace.exp ((-μ : ℂ) • commutator H Φ)) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  intro Φ
  let c : Fin (k + 1) → ℝ := fun j ↦ qcgdCoeff γ k j.1
  let V : ℝ → Matrix ι ι ℂ :=
    fun α ↦ (reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ α * c j) : Matrix ι ι ℂ)
  let W : ℝ → Matrix ι ι ℂ :=
    fun α ↦ (reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ α * c j) : Matrix ι ι ℂ)
  have hVW : ∀ α, V α * W α = 1 := fun α ↦ by
    dsimp only [V, W]; rw [← Matrix.UnitaryGroup.mul_val, reflectionProdDesc_mul_reflectionProdAsc]
    rfl
  have hcom := (unitary_commutator_isBigO H Φ V W (reflectionProdDesc_taylor1 ρ₀ hρ (k + 1) U c)
    (reflectionProdAsc_sub_one_isBigO ρ₀ hρ (k + 1) U c) hVW).comp_tendsto
    (tendsto_const_mul_sqrt_nhdsWithin 1)
  have hcom' : (fun μ : ℝ ↦ (qcgdFullStep H ρ₀ hH hρ k U μ γ : Matrix ι ι ℂ) -
      (1 + (-μ : ℂ) • commutator H Φ)) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
    refine hcom.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      dsimp only [Function.comp_def]
      rw [one_mul, ← qcgdFullStep_eq H ρ₀ hH hρ k U μ γ, Real.sq_sqrt hμ.le]
      simp [smul_neg, neg_smul]
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      simp [one_mul, rpow_three_halves_of_nonneg hμ.le]
  have hexp_self : (fun μ : ℝ ↦ NormedSpace.exp ((-μ : ℂ) • commutator H Φ) -
      (1 + (-μ : ℂ) • commutator H Φ)) =O[𝓝[>] 0] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
    have ht := ((exp_smul_sub_taylor_two_isBigO (-commutator H Φ)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).trans
      ((isBigO_rpow_nhdsWithin_Ioi (a := (3 / 2 : ℝ)) (b := 2) (by norm_num)
        (by norm_num)).congr_left fun s ↦ by norm_num)
    refine ht.congr_left fun μ ↦ by simp [neg_smul, smul_neg]
  simpa using hcom'.sub hexp_self

/-- Full 4-factor Trotterized QCGD operator `qcgdFullStep` approximates
$e^{-\mu [H, \phi_k]}$ to $O(\mu^{3/2})$ as $\mu \to 0^+$ (Section 3.1, Eqs. (274)--(285)). -/
theorem qcgdFullStep_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    (fun μ : ℝ ↦
      (qcgdFullStep H ρ₀ hH hρ k (fun j ↦ U j.1) μ γ : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  rw [qcgdPhi_eq_univ]
  exact qcgdFullStep_fin_isBigO H ρ₀ hH hρ k (fun j ↦ U j.1) γ

/-- Explicit 4-factor `qcgdStepUnitary` product with the rightmost reflection factor
approximates $e^{-\mu [H, \phi_k]}$ to $O(\mu^{3/2})$ as $\mu \to 0^+$ (Eq. (285)). -/
theorem qcgdStepUnitary_full_isBigO (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    (fun μ : ℝ ↦
      ((qcgdStepUnitary H ρ₀ hH hρ k (fun j ↦ U j.1) μ
          (fun j ↦ Real.sqrt μ * qcgdCoeff γ k j.1) *
        (U k * expHermitian (-Real.sqrt μ * qcgdCoeff γ k k) ρ₀ hρ * (U k)⁻¹) :
          Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) -
        NormedSpace.exp ((-μ : ℂ) • commutator H (qcgdPhi ρ₀ U γ k))) =O[𝓝[>] 0]
      (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  refine (qcgdFullStep_isBigO H ρ₀ hH hρ k U γ).congr_left fun μ ↦ ?_
  rw [qcgdFullStep_def]; simp [Fin.val_last]

end LeadingQCGD

end Papers.arxiv_2610_21782
