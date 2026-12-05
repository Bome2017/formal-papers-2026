module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.PeriodicBanded
public import PaperLib.LinearAlgebra.QuantumInformation.HermitianQSVT
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredOperator
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Applications to 1D Periodic Partial Differential Equations (Sections 4.1 & 4.2)

This module formalizes Sections 4.1 and 4.2 (and the corresponding QSVT links in Section 5) of
Zecchi et al., *Block encoding of sparse matrices with a periodic diagonal structure*
(`arXiv:2602.10589v1`), proving every result under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Section 4.1 (`eq:ellipticproblem`, Equation (28), `main.tex` lines 421–430 & 519)**:
   - Periodic elliptic reaction-diffusion equation $-u'' + (a_0 + \cos(\omega x)) u = f$ on
     $(0, 1)$ with $D = 1$, $a_0 > 1$, uniform grid step `unitGridStep n` ($h = 1 / 2^n$),
     centered finite-difference matrix `ellipticFDMat`, symmetry (`ellipticFDMat_isSymm`),
     Hermiticity (`ellipticFDMatC_isHermitian`), discrete energy Rayleigh quotient bounds
     (`ellipticFDMat_rayleigh_lower`, `ellipticFDMat_rayleigh_upper`), positive-definiteness
     (`ellipticFDMat_posDef`), invertibility (`ellipticFDMat_isUnit`), unique solvability
     (`existsUnique_ellipticFDMat_mulVec_eq`, `existsUnique_ellipticFDMat_mulVec_ones`), and
     spatial finite-difference consistency (`ellipticFDMat_mulVec_eq_centeredFunDiffOp`).
   - 4-term LCU decomposition (`ellipticFDMatC_eq_lcu`), exact 3-ancilla block encoding
     (`ellipticFDCircuit_isBlockEncoding`, `exists_ellipticFDCircuit_isBlockEncoding`), and
     Hermitian QSVT $1/x$ spectral inversion link (`ellipticCircuitBoolEquiv`,
     `ellipticFDCircuit_bool_block`, `ellipticFDMatC_normed_spectrum_subset`,
     `ellipticFDMat_qsvt_exists_realPoly_cfc`, `ellipticFDMat_qsvt_inv_approx`).
2. **Section 4.2 (`eq:ADRprob`, `eq:discr`, `eq:matrixdiscper`, `eq:feuler`, `main.tex` line 521)**:
   - Advection-diffusion-reaction (ADR) system with constant $D, c$ and periodically varying
     reaction $a(x) = a_0 + \cos(\omega x)$, centered semi-discretization `adrReactionMat` /
     `adrReactionMatC`, 4-term LCU and signed block encoding (`adrReactionMatC_eq_lcu`,
     `adrReactionCircuit_isBlockEncoding`, `exists_adrReactionCircuit_isBlockEncoding`),
     `centeredFunDiffOp` consistency (`adrReactionMat_mulVec_eq_centeredFunDiffOp`),
     zero-advection symmetry and negative-definiteness
     (`adrReactionMat_isSymm_of_advection_zero`, `adrReactionMat_negDef_of_advection_zero`), and
     exact semi-discrete matrix exponential solution $e^{tM}\mathbf{g}$
     (`adrReactionSemidiscreteSol`, `adrReactionSemidiscreteSol_zero`,
     `adrReactionSemidiscreteSol_hasDerivAt`).
   - Forward Euler update $A = I + \Delta t M$ (`adrReactionEulerMat`,
     `adrReactionEulerMat_mulVec_eq_forwardEulerStep`), exact 3-ancilla block encoding
     (`adrReactionEulerCircuit_isBlockEncoding`, `exists_adrReactionEulerCircuit_isBlockEncoding`),
     and $L^\infty$ CFL contraction (`adrReactionEuler_cfl_linfty_contraction`).

Shared grid helpers live in `Papers.arxiv_2602_10589.ShiftAndPeriodicBanded`, and Section 4.3
(periodically varying velocity $c(x) = \sin(\omega x)$) is formalized in
`Papers.arxiv_2602_10589.VelocityADR`.

## Source correspondence

- `main.tex` (`arXiv:2602.10589v1`):
  - Subsection 4.1 (`\label{eq:ellipticproblem}`, Equation (28) at lines 421–429, line 430)
  - Subsection 4.2
  - Section 5 (QSVT $1/x$ and $e^{Mt}$ applications, lines 519–521)

## Formalization Notes

None in this module (see `Papers/arxiv_2602_10589/VelocityADR.lean` for Section 4.3 and
`Papers/arxiv_2602_10589/ErrataWitnesses.lean` for formal counterexample witnesses).
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix

/-! ### 0. Shared periodic-grid and tridiagonal helpers -/

private lemma fin_pow_two_ne_sub_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ n)) :
    i ≠ i - 1 := fun h ↦
  fin_pow_two_ne_add_one hn (i - 1) (by rw [sub_add_cancel]; exact h.symm)

private lemma fin_pow_two_succ_ne_pred {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 ^ n)) :
    i + 1 ≠ i - 1 := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  intro h
  have h2 : i + 1 + 1 = i := by rw [h, sub_add_cancel]
  have hv2 := congr_arg Fin.val h2
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] at hv2
  have hi := i.isLt
  by_cases hw1 : i.val + 1 = 2 ^ n
  · rw [hw1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h1lt] at hv2; omega
  · have hmod1 : (i.val + 1) % 2 ^ n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1] at hv2
    by_cases hw2 : i.val + 1 + 1 = 2 ^ n
    · rw [hw2, Nat.mod_self] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega

private lemma fin_pow_two_not_succ_and_pred {n : ℕ} (hn : 2 ≤ n) (a b : Fin (2 ^ n)) :
    ¬(a = b + 1 ∧ b = a + 1) :=
  fun ⟨ha, hb⟩ ↦ fin_pow_two_succ_ne_pred hn a
    (hb.symm.trans (sub_eq_of_eq_add ha).symm)

private lemma fin_four_sum {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 2) → M) :
    (∑ k : Fin (2 ^ 2), f k) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  let e4 : Fin 4 ≃ Fin (2 ^ 2) := finCongr (by decide)
  rw [← Fintype.sum_equiv e4 (fun i ↦ f (e4 i)) f (fun _ ↦ rfl), Fin.sum_univ_four]
  simp [e4, add_assoc]

private lemma neg_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    -U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  simpa [star_neg, neg_mul, mul_neg, neg_neg] using hU

private lemma isBlockEncoding_qubitKron_one {n : ℕ}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    IsBlockEncoding 1 n 1 M
      (qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) M) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, qubitKron_mem_unitaryGroup (Submonoid.one_mem _) hM, ?_⟩
  ext i j
  rw [topLeftBlock_apply, qubitKron_apply_symm, Matrix.one_apply_eq, one_mul]
  simp

private lemma isBlockEncoding_neg_qubitKron_one {n : ℕ}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    IsBlockEncoding 1 n 1 (-M)
      (-(qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) M)) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one,
    neg_mem_unitaryGroup (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) hM), ?_⟩
  ext i j
  rw [topLeftBlock_apply, Matrix.neg_apply, qubitKron_apply_symm, Matrix.one_apply_eq, one_mul]
  simp

private lemma isBlockEncoding_one_one (n : ℕ) :
    IsBlockEncoding 1 n 1 (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (1 : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, Submonoid.one_mem _, ?_⟩
  ext i j
  simp [Matrix.one_apply]

private lemma tridiag_row_sum_eq {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) (i : Fin (2 ^ n))
    (hzero : ∀ j : Fin (2 ^ n), j ≠ i → j ≠ i + 1 → j ≠ i - 1 → M i j = 0) :
    (∑ j : Fin (2 ^ n), M i j) = M i i + M i (i + 1) + M i (i - 1) := by
  have hmem1 : i + 1 ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨(fin_pow_two_ne_add_one (by omega) i).symm, Finset.mem_univ _⟩
  have hmem2 : i - 1 ∈ (Finset.univ.erase i).erase (i + 1) :=
    Finset.mem_erase.mpr ⟨(fin_pow_two_succ_ne_pred hn i).symm,
      Finset.mem_erase.mpr ⟨(fin_pow_two_ne_sub_one (by omega) i).symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
    Finset.sum_eq_zero fun j hj ↦ ?_, add_zero, add_assoc]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
  exact hzero j hj.2.2 hj.2.1 hj.1

private lemma symmTridiag_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (d : Fin (2 ^ n) → ℝ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (hdiag : ∀ i, M i i = 2 * c + d i)
    (hsucc : ∀ i, M i (i + 1) = -c)
    (hpred : ∀ i, M i (i - 1) = -c)
    (hzero : ∀ i j, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → M i j = 0)
    (x : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    (M *ᵥ x) i = c * ((x i - x (i - 1)) + (x i - x (i + 1))) + d i * x i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [tridiag_row_sum_eq hn (fun r col ↦ M r col * x col) i
    (fun j hj1 hj2 hj3 ↦ by rw [hzero i j hj1 hj2 hj3, zero_mul]), hdiag i, hsucc i, hpred i]
  ring

private lemma periodic_grid_succ {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (u : ℝ → ℝ)
    (hper : ∀ x, u (x + L) = u x) (i : Fin (2 ^ n)) :
    u (((i + 1 : Fin (2 ^ n)).val : ℝ) * domainGridStep n L) =
      u ((i.val : ℝ) * domainGridStep n L + domainGridStep n L) := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  have h2pow_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt]
  have hi := i.isLt
  by_cases hwrap : i.val + 1 = 2 ^ n
  · rw [hwrap, Nat.mod_self, Nat.cast_zero, zero_mul]
    have harg : (i.val : ℝ) * domainGridStep n L + domainGridStep n L = 0 + L := by
      have hcast : (i.val : ℝ) + 1 = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hwrap
      rw [domainGridStep_def, ← add_one_mul, hcast]
      field_simp; ring
    rw [harg, hper 0]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_one]
    ring_nf

private lemma periodic_grid_pred {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (u : ℝ → ℝ)
    (hper : ∀ x, u (x + L) = u x) (i : Fin (2 ^ n)) :
    u (((i - 1 : Fin (2 ^ n)).val : ℝ) * domainGridStep n L) =
      u ((i.val : ℝ) * domainGridStep n L - domainGridStep n L) := by
  let dx := domainGridStep n L
  let v : ℝ → ℝ := fun y ↦ u (y - dx)
  have hv : ∀ y, v (y + L) = v y := fun y ↦ by simp [v, add_sub_right_comm, hper]
  simpa [v, dx] using (periodic_grid_succ hn L v hv (i - 1)).symm

private lemma symmetricTridiag_quadraticForm_eq {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) (c : ℝ) (d : Fin (2 ^ n) → ℝ)
    (hrow : ∀ (x : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)),
      (M *ᵥ x) i = c * ((x i - x (i - 1)) + (x i - x (i + 1))) + d i * x i)
    (x : Fin (2 ^ n) → ℝ) :
    dotProduct x (M *ᵥ x) =
      c * (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) +
        ∑ i : Fin (2 ^ n), d i * x i ^ 2 := by
  have hshift :
      (∑ i : Fin (2 ^ n), x i * (x i - x (i - 1))) =
        ∑ i : Fin (2 ^ n), x (i + 1) * (x (i + 1) - x i) :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin (2 ^ n))) _ _ fun i ↦ by
      simp [Equiv.subRight_apply]
  simp only [dotProduct, hrow, mul_add, Finset.sum_add_distrib]
  congr 1
  · have h1 : (∑ i : Fin (2 ^ n), x i * (c * (x i - x (i - 1)))) =
        c * ∑ i : Fin (2 ^ n), x i * (x i - x (i - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ i : Fin (2 ^ n), x i * (c * (x i - x (i + 1)))) =
        c * ∑ i : Fin (2 ^ n), x i * (x i - x (i + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, hshift, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_self_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

private lemma symmTridiag_cos_quadForm_lower {n : ℕ} (hn : 2 ≤ n) (c a₀ s : ℝ) (hc : 0 ≤ c)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
    (hdiag : ∀ i, M i i = 2 * c + (a₀ + Real.cos ((i.val : ℝ) * s)))
    (hsucc : ∀ i, M i (i + 1) = -c)
    (hpred : ∀ i, M i (i - 1) = -c)
    (hzero : ∀ i j, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → M i j = 0)
    (x : Fin (2 ^ n) → ℝ) :
    (a₀ - 1) * dotProduct x x ≤ dotProduct x (M *ᵥ x) := by
  rw [symmetricTridiag_quadraticForm_eq M c (fun i ↦ a₀ + Real.cos ((i.val : ℝ) * s))
    (symmTridiag_mulVec_apply hn c _ M hdiag hsucc hpred hzero) x]
  have hgrad : 0 ≤ c * (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) :=
    mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hreact : (a₀ - 1) * dotProduct x x ≤
      ∑ i : Fin (2 ^ n), (a₀ + Real.cos ((i.val : ℝ) * s)) * x i ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcos := Real.neg_one_le_cos ((i.val : ℝ) * s)
    rw [← sq (x i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-! ### 1. Section 4.1: Elliptic problem with periodically varying reaction (Equation (28)) -/

/-- Uniform grid spacing $h = 1 / 2^n$ on $(0, 1)$ (Section 4.1). -/
noncomputable def unitGridStep (n : ℕ) : ℝ :=
  1 / ((2 ^ n : ℕ) : ℝ)

theorem unitGridStep_pos (n : ℕ) : 0 < unitGridStep n := by
  unfold unitGridStep
  positivity

private lemma unitGridStep_eq_domainGridStep (n : ℕ) :
    unitGridStep n = domainGridStep n 1 := by
  rw [unitGridStep, domainGridStep_def]

/-- Centered finite-difference discretization matrix $A \in \mathbb{R}^{2^n \times 2^n}$ for the
periodic elliptic problem $-u'' + (a_0 + \cos(\omega x)) u = f$ on $(0, 1)$ (Equation (28) at
`main.tex:421-429`, 0-indexed grid $x_i = i h$ with $h = 1 / 2^n$). -/
noncomputable def ellipticFDMat (n : ℕ) (a₀ ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  let h := unitGridStep n
  Matrix.of fun i j : Fin (2 ^ n) ↦
    if i = j then (2 + (a₀ + Real.cos ((i.val : ℝ) * (ω * h))) * h ^ 2) / h ^ 2
    else if i = j + 1 ∨ j = i + 1 then -(1 / h ^ 2)
    else 0

/-- Complex-lifted elliptic finite-difference matrix $A \in \mathbb{C}^{2^n \times 2^n}$. -/
noncomputable def ellipticFDMatC (n : ℕ) (a₀ ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (ellipticFDMat n a₀ ω).map Complex.ofReal

/-- Symmetry of the periodic elliptic finite-difference matrix `ellipticFDMat`. -/
theorem ellipticFDMat_isSymm (n : ℕ) (a₀ ω : ℝ) :
    (ellipticFDMat n a₀ ω).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ellipticFDMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Hermiticity of the complex-lifted periodic elliptic matrix `ellipticFDMatC`. -/
theorem ellipticFDMatC_isHermitian (n : ℕ) (a₀ ω : ℝ) :
    (ellipticFDMatC n a₀ ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ellipticFDMatC, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (congr_fun (congr_fun (ellipticFDMat_isSymm n a₀ ω) j) i).symm

private lemma ellipticFDMat_mulVec_apply (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (x : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    (ellipticFDMat n a₀ ω *ᵥ x) i =
      (1 / (unitGridStep n) ^ 2) * ((x i - x (i - 1)) + (x i - x (i + 1))) +
        (a₀ + Real.cos ((i.val : ℝ) * (ω * unitGridStep n))) * x i := by
  have hh_ne : unitGridStep n ≠ 0 := (unitGridStep_pos n).ne'
  refine symmTridiag_mulVec_apply hn (1 / (unitGridStep n) ^ 2)
    (fun k ↦ a₀ + Real.cos ((k.val : ℝ) * (ω * unitGridStep n)))
    (ellipticFDMat n a₀ ω) ?_ ?_ ?_ ?_ x i
  · intro k
    simp only [ellipticFDMat, Matrix.of_apply, ↓reduceIte]
    field_simp
  · intro k
    have hk : k ≠ k + 1 := fin_pow_two_ne_add_one (by omega) k
    simp [ellipticFDMat, hk]
  · intro k
    have hk : k ≠ k - 1 := fin_pow_two_ne_sub_one (by omega) k
    have hpred : k = k - 1 + 1 := (sub_add_cancel k 1).symm
    simp only [ellipticFDMat, Matrix.of_apply, hk, ↓reduceIte]
    rw [← hpred]
    simp only [true_or, ↓reduceIte]
  · intro k j hj1 hj2 hj3
    have hj4 : k ≠ j + 1 := fun h ↦ hj3 (by rw [h, add_sub_cancel_right])
    simp [ellipticFDMat, Ne.symm hj1, hj2, hj4]

private lemma ellipticFDMat_energy_eq (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (x : Fin (2 ^ n) → ℝ) :
    dotProduct x ((ellipticFDMat n a₀ ω).mulVec x) =
      (1 / (unitGridStep n) ^ 2) * (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) +
        ∑ i : Fin (2 ^ n), (a₀ + Real.cos ((i.val : ℝ) * (ω * unitGridStep n))) * x i ^ 2 :=
  symmetricTridiag_quadraticForm_eq (ellipticFDMat n a₀ ω) (1 / (unitGridStep n) ^ 2)
    (fun i ↦ a₀ + Real.cos ((i.val : ℝ) * (ω * unitGridStep n)))
    (ellipticFDMat_mulVec_apply n a₀ ω hn) x

/-- Lower Rayleigh-quotient bound for `ellipticFDMat` ($n \ge 2$):
$(a_0 - 1)\,\|\mathbf{x}\|_2^2 \le \mathbf{x}^T A \mathbf{x}$. -/
theorem ellipticFDMat_rayleigh_lower (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (x : Fin (2 ^ n) → ℝ) :
    (a₀ - 1) * dotProduct x x ≤ dotProduct x (ellipticFDMat n a₀ ω *ᵥ x) := by
  rw [ellipticFDMat_energy_eq n a₀ ω hn x]
  have hgrad_nonneg :
      0 ≤ (1 / (unitGridStep n) ^ 2) * (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hreact_ge :
      (a₀ - 1) * dotProduct x x ≤
        ∑ i : Fin (2 ^ n), (a₀ + Real.cos ((i.val : ℝ) * (ω * unitGridStep n))) * x i ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcos := Real.neg_one_le_cos ((i.val : ℝ) * (ω * unitGridStep n))
    rw [← sq (x i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Upper Rayleigh-quotient bound for `ellipticFDMat` ($n \ge 2$):
$\mathbf{x}^T A \mathbf{x} \le (4 / h^2 + a_0 + 1)\,\|\mathbf{x}\|_2^2$. -/
theorem ellipticFDMat_rayleigh_upper (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (x : Fin (2 ^ n) → ℝ) :
    dotProduct x (ellipticFDMat n a₀ ω *ᵥ x) ≤
      (4 / (unitGridStep n) ^ 2 + a₀ + 1) * dotProduct x x := by
  rw [ellipticFDMat_energy_eq n a₀ ω hn x]
  have hdot : dotProduct x x = ∑ i : Fin (2 ^ n), x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
  have hshift_sq : (∑ i : Fin (2 ^ n), x (i + 1) ^ 2) = ∑ i : Fin (2 ^ n), x i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (2 ^ n))) (fun i ↦ x i ^ 2)
  have hdiff_le : (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) ≤ 4 * dotProduct x x := by
    have hpw :
        (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) ≤
          ∑ i : Fin (2 ^ n), (2 * x (i + 1) ^ 2 + 2 * x i ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (x (i + 1) + x i)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift_sq] at hpw
    linarith
  have hgrad_le :
      (1 / (unitGridStep n) ^ 2) * (∑ i : Fin (2 ^ n), (x (i + 1) - x i) ^ 2) ≤
        (4 / (unitGridStep n) ^ 2) * dotProduct x x :=
    (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq (by ring)
  have hreact_le :
      (∑ i : Fin (2 ^ n), (a₀ + Real.cos ((i.val : ℝ) * (ω * unitGridStep n))) * x i ^ 2) ≤
        (a₀ + 1) * dotProduct x x := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcos := Real.cos_le_one ((i.val : ℝ) * (ω * unitGridStep n))
    rw [← sq (x i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Discrete energy positivity of `ellipticFDMat` for $n \ge 2$ ($N = 2^n \ge 4$) and $a_0 > 1$:
$\mathbf{x}^T A \mathbf{x} > 0$ for every nonzero vector $\mathbf{x} \in \mathbb{R}^{2^n}$
(`eq:ellipticproblem`). -/
theorem ellipticFDMat_quadraticForm_pos (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀)
    (x : Fin (2 ^ n) → ℝ) (hx : x ≠ 0) :
    0 < dotProduct x ((ellipticFDMat n a₀ ω).mulVec x) :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr ha₀) (dotProduct_self_pos hx))
    (ellipticFDMat_rayleigh_lower n a₀ ω hn x)

/-- Positive-definiteness of `ellipticFDMat n a₀ ω` for $n \ge 2$ and $a_0 > 1$. -/
theorem ellipticFDMat_posDef (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀) :
    (ellipticFDMat n a₀ ω).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨ellipticFDMat_isSymm n a₀ ω, fun x hx ↦ ?_⟩
  simpa using ellipticFDMat_quadraticForm_pos n a₀ ω hn ha₀ x hx

/-- Invertibility of `ellipticFDMat n a₀ ω` for $n \ge 2$ and $a_0 > 1$. -/
theorem ellipticFDMat_isUnit (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀) :
    IsUnit (ellipticFDMat n a₀ ω) :=
  (ellipticFDMat_posDef n a₀ ω hn ha₀).isUnit

/-- Unique solvability of the discrete elliptic linear system $A \mathbf{u} = \mathbf{f}$
(Equation (28) at `main.tex:421-429`) for any right-hand side $\mathbf{f} \in \mathbb{R}^{2^n}$ when
$n \ge 2$ and $a_0 > 1$. -/
theorem existsUnique_ellipticFDMat_mulVec_eq (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀)
    (f : Fin (2 ^ n) → ℝ) :
    ∃! u : Fin (2 ^ n) → ℝ, ellipticFDMat n a₀ ω *ᵥ u = f := by
  set A := ellipticFDMat n a₀ ω
  have hdet : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp (ellipticFDMat_isUnit n a₀ ω hn ha₀)
  refine ⟨A⁻¹ *ᵥ f, ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  · calc
      v = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
      _ = A⁻¹ *ᵥ f := by rw [hv]

/-- Unique solvability of $A \mathbf{u} = \mathbf{1}$ (`main.tex` line 420) for $n \ge 2$ and
$a_0 > 1$. -/
theorem existsUnique_ellipticFDMat_mulVec_ones (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀) :
    ∃! u : Fin (2 ^ n) → ℝ, ellipticFDMat n a₀ ω *ᵥ u = fun _ ↦ 1 :=
  existsUnique_ellipticFDMat_mulVec_eq n a₀ ω hn ha₀ (fun _ ↦ 1)

/-- **Section 4.1 Spatial Finite-Difference Consistency Bridge**:
for $n \ge 2$ and any $1$-periodic function $u : \mathbb{R} \to \mathbb{R}$, multiplying
`ellipticFDMat n a₀ ω` by the grid-sampled vector $(u(j h))_j$ ($h = 1 / 2^n$) reproduces
$-\Delta_h^{2,1} u(x_i) + (a_0 + \cos(\omega x_i)) u(x_i)$ in terms of
`NumericalAnalysis.centeredFunDiffOp`. -/
theorem ellipticFDMat_mulVec_eq_centeredFunDiffOp (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (u : ℝ → ℝ) (hper : ∀ x, u (x + 1) = u x) (i : Fin (2 ^ n)) :
    (ellipticFDMat n a₀ ω *ᵥ (fun j ↦ u ((j.val : ℝ) * unitGridStep n))) i =
      -NumericalAnalysis.centeredFunDiffOp 2 1 (unitGridStep n) u
          ((i.val : ℝ) * unitGridStep n) +
        (a₀ + Real.cos ((i.val : ℝ) * (ω * unitGridStep n))) *
          u ((i.val : ℝ) * unitGridStep n) := by
  have hh_ne : unitGridStep n ≠ 0 := (unitGridStep_pos n).ne'
  rw [ellipticFDMat_mulVec_apply n a₀ ω hn]
  simp only [unitGridStep_eq_domainGridStep]
  rw [periodic_grid_succ hn 1 u hper i, periodic_grid_pred hn 1 u hper i,
    NumericalAnalysis.centeredFunDiffOp_two_one, smul_eq_mul, smul_eq_mul, zpow_neg, zpow_two,
    ← unitGridStep_eq_domainGridStep]
  field_simp
  ring

/-- LCU decomposition of the periodic elliptic matrix `ellipticFDMatC` (Equation (28) at
`main.tex:421-429`, `eq:M_dec_I`) for $n \ge 2$ ($N = 2^n \ge 4$). -/
theorem ellipticFDMatC_eq_lcu (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) :
    let h := unitGridStep n
    ellipticFDMatC n a₀ ω =
      periodicBandedMatC n (ω * h) 0 1 (-(1 / h ^ 2)) (-(1 / h ^ 2)) (2 / h ^ 2 + a₀) := by
  intro h
  have hn1 : 1 ≤ n := by omega
  ext i j
  rw [periodicBandedMatC_def, Matrix.map_apply]
  simp only [ellipticFDMatC, Matrix.map_apply]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [periodicBandedMat_diag_apply n (ω * h) 0 1 _ _ _ hn1 i]
    dsimp only [h]
    simp only [ellipticFDMat, Matrix.of_apply, ↓reduceIte, add_zero, one_mul]
    have hh_ne : unitGridStep n ≠ 0 := (unitGridStep_pos n).ne'
    field_simp
    ring
  · rw [periodicBandedMat_offDiag_apply n (ω * h) 0 1 _ _ _ hn hij]
    dsimp only [h]
    simp only [ellipticFDMat, Matrix.of_apply, hij, ↓reduceIte]
    by_cases h1 : i = j + 1
    · simp [h1]
    · by_cases h2 : j = i + 1
      · simp [h2]
      · simp [h1, h2]

/-- The 4 LCU unitaries for `ellipticFDMatC` with negative signs absorbed into the shift unitaries:
$|00\rangle \mapsto U_{C(\omega h)}$, $|01\rangle \mapsto -(I \otimes L)$,
$|10\rangle \mapsto -(I \otimes R)$, $|11\rangle \mapsto I \otimes I$. -/
noncomputable def ellipticFDBranches (n : ℕ) (ω : ℝ) :
    Fin (2 ^ 2) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => cosBlockEncodingCircuit n (ω * unitGridStep n) 0
  | ⟨1, _⟩ => -(qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n))
  | ⟨2, _⟩ => -(qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n))
  | ⟨3, _⟩ => 1

theorem ellipticFDBranches_mem_unitaryGroup (n : ℕ) (ω : ℝ) (k : Fin (2 ^ 2)) :
    ellipticFDBranches n ω k ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact cosBlockEncodingCircuit_mem_unitaryGroup n (ω * unitGridStep n) 0
  · exact neg_mem_unitaryGroup
      (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (leftShiftMatC_mem_unitaryGroup n))
  · exact neg_mem_unitaryGroup
      (qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (rightShiftMatC_mem_unitaryGroup n))
  · exact Submonoid.one_mem _
  · omega

/-- Full 3-ancilla LCU circuit block-encoding `ellipticFDMatC` (Section 4.1). -/
noncomputable def ellipticFDCircuit (n : ℕ) (ω : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 2 (1 + n) PREP (ellipticFDBranches n ω))

/-- **Section 4.1 Elliptic Block-Encoding Theorem**: For $n \ge 2$,
`ellipticFDCircuit` is an exact $(\alpha, 3)$-block encoding of `ellipticFDMatC` with
$\alpha = 1 + 4 / h^2 + a_0$. -/
theorem ellipticFDCircuit_isBlockEncoding (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2
      ![1, 1 / (unitGridStep n) ^ 2, 1 / (unitGridStep n) ^ 2, 2 / (unitGridStep n) ^ 2 + a₀]
      (1 + 4 / (unitGridStep n) ^ 2 + a₀) PREP) :
    IsBlockEncoding (2 + 1) n (1 + 4 / (unitGridStep n) ^ 2 + a₀)
      (ellipticFDMatC n a₀ ω) (ellipticFDCircuit n ω PREP) := by
  let h := unitGridStep n
  let A : Fin (2 ^ 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
    | ⟨0, _⟩ => cosDiagMatC n (ω * h) 0
    | ⟨1, _⟩ => -leftShiftMatC n
    | ⟨2, _⟩ => -rightShiftMatC n
    | ⟨3, _⟩ => 1
  have hW : ∀ k : Fin (2 ^ 2), IsBlockEncoding 1 n 1 (A k) (ellipticFDBranches n ω k) := by
    intro k
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · exact cosBlockEncodingCircuit_isBlockEncoding_phase n (ω * h) 0
    · exact isBlockEncoding_neg_qubitKron_one (leftShiftMatC_mem_unitaryGroup n)
    · exact isBlockEncoding_neg_qubitKron_one (rightShiftMatC_mem_unitaryGroup n)
    · exact isBlockEncoding_one_one n
    · omega
  have hα_eq :
      (1 : ℝ) + 1 / h ^ 2 + 1 / h ^ 2 + (2 / h ^ 2 + a₀) = 1 + 4 / h ^ 2 + a₀ := by ring
  have hsum :
      (∑ k : Fin (2 ^ 2),
        ((![1, 1 / h ^ 2, 1 / h ^ 2, 2 / h ^ 2 + a₀] k : ℝ) : ℂ) • A k) =
        ellipticFDMatC n a₀ ω := by
    rw [fin_four_sum]
    change (1 : ℂ) • cosDiagMatC n (ω * h) 0 +
      ((1 / h ^ 2 : ℝ) : ℂ) • (-leftShiftMatC n) +
      ((1 / h ^ 2 : ℝ) : ℂ) • (-rightShiftMatC n) +
      ((2 / h ^ 2 + a₀ : ℝ) : ℂ) • 1 = ellipticFDMatC n a₀ ω
    rw [ellipticFDMatC_eq_lcu n a₀ ω hn, periodicBandedMatC_eq_lcu]
    simp [h]
  have hPREP' :
      IsLcuPrep 2 ![1, 1 / h ^ 2, 1 / h ^ 2, 2 / h ^ 2 + a₀]
        (1 + 1 / h ^ 2 + 1 / h ^ 2 + (2 / h ^ 2 + a₀)) PREP :=
    hα_eq.symm ▸ hPREP
  rw [← hsum, ← hα_eq]
  exact isBlockEncoding_lcuBlockEncodings 2 1 n hPREP' hW

/-- Constructive existence of `PREP` for the 3-ancilla elliptic block encoding when $n \ge 2$ and
$a_0 > 1$. -/
theorem exists_ellipticFDCircuit_isBlockEncoding (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀) :
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsLcuPrep 2
        ![1, 1 / (unitGridStep n) ^ 2, 1 / (unitGridStep n) ^ 2, 2 / (unitGridStep n) ^ 2 + a₀]
        (1 + 4 / (unitGridStep n) ^ 2 + a₀) PREP ∧
      IsBlockEncoding (2 + 1) n (1 + 4 / (unitGridStep n) ^ 2 + a₀)
        (ellipticFDMatC n a₀ ω) (ellipticFDCircuit n ω PREP) := by
  let h := unitGridStep n
  let w : Fin (2 ^ 2) → ℝ := ![1, 1 / h ^ 2, 1 / h ^ 2, 2 / h ^ 2 + a₀]
  have hpos : 0 < 1 + 4 / h ^ 2 + a₀ := by positivity
  have hw : ∀ j : Fin (2 ^ 2), 0 ≤ w j := by
    intro j
    fin_cases j <;> dsimp [w] <;> positivity
  have hsum : (∑ j : Fin (2 ^ 2), w j) = 1 + 4 / h ^ 2 + a₀ := by
    rw [fin_four_sum]
    change (1 : ℝ) + 1 / h ^ 2 + 1 / h ^ 2 + (2 / h ^ 2 + a₀) = 1 + 4 / h ^ 2 + a₀
    ring
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 2 hpos hw hsum
  exact ⟨PREP, hPREP, ellipticFDCircuit_isBlockEncoding n a₀ ω hn PREP hPREP⟩

/-! #### QSVT $1/x$ spectral inversion link (`main.tex` lines 430, 519) -/

/-- Canonical little-endian multi-qubit register equivalence
`(Fin m → Bool) × (Fin n → Bool) ≃ Fin (2 ^ (m + n))`. -/
def ellipticCircuitBoolEquiv (m n : ℕ) :
    (Fin m → Bool) × (Fin n → Bool) ≃ Fin (2 ^ (m + n)) :=
  ((QuantumInformation.bitsFinEquiv m).prodCongr (QuantumInformation.bitsFinEquiv n)).trans
    (qubitSplitEquiv m n).symm

@[simp]
private lemma ellipticCircuitBoolEquiv_false_left (m n : ℕ) (j : Fin n → Bool) :
    ellipticCircuitBoolEquiv m n (fun _ : Fin m ↦ false, j) =
      (qubitSplitEquiv m n).symm
        (⟨0, Nat.two_pow_pos m⟩, QuantumInformation.bitsFinEquiv n j) := by
  have h0 : QuantumInformation.bitsFinEquiv m (fun _ : Fin m ↦ false) =
      ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext (by simp [QuantumInformation.bitsFinEquiv_apply])
  simp [ellipticCircuitBoolEquiv, h0]

/-- Top-left `false^3` block of the Boolean-register-reindexed elliptic circuit `ellipticFDCircuit`
equals `((1 / α : ℝ) : ℂ) • A_bool` (`main.tex` line 430). -/
theorem ellipticFDCircuit_bool_block (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2
      ![1, 1 / (unitGridStep n) ^ 2, 1 / (unitGridStep n) ^ 2, 2 / (unitGridStep n) ^ 2 + a₀]
      (1 + 4 / (unitGridStep n) ^ 2 + a₀) PREP) :
    QuantumInformation.topLeftBlock (fun _ : Fin (2 + 1) ↦ false)
        ((ellipticFDCircuit n ω PREP).reindex
          (ellipticCircuitBoolEquiv (2 + 1) n).symm
          (ellipticCircuitBoolEquiv (2 + 1) n).symm) =
      ((1 / (1 + 4 / (unitGridStep n) ^ 2 + a₀) : ℝ) : ℂ) •
        (ellipticFDMatC n a₀ ω).reindex
          (QuantumInformation.bitsFinEquiv n).symm
          (QuantumInformation.bitsFinEquiv n).symm := by
  ext j k
  rw [QuantumInformation.topLeftBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, ellipticCircuitBoolEquiv_false_left, ellipticCircuitBoolEquiv_false_left,
    ← topLeftBlock_apply (2 + 1) n (ellipticFDCircuit n ω PREP)]
  have hbe := (isBlockEncoding_iff (2 + 1) n (1 + 4 / (unitGridStep n) ^ 2 + a₀)
    (ellipticFDMatC n a₀ ω) (ellipticFDCircuit n ω PREP)).mp
    (ellipticFDCircuit_isBlockEncoding n a₀ ω hn PREP hPREP)
  rw [hbe.2.2]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma isHermitian_real_smul {ι : Type*}
    (r : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (((r : ℝ) : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma real_matrix_complex_quad_re {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℂ) :
    (star y ⬝ᵥ (M.map Complex.ofReal *ᵥ y)).re =
      dotProduct (fun i ↦ (y i).re) (M *ᵥ fun i ↦ (y i).re) +
        dotProduct (fun i ↦ (y i).im) (M *ᵥ fun i ↦ (y i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
    Pi.star_apply, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Spectral enclosure for the normalized elliptic operator**: for $n \ge 2$ and $a_0 > 1$, the
real spectrum of $\alpha^{-1} A$ lies inside the strictly positive interval
$[(a_0 - 1)/\alpha, 1] \subseteq (0, 1]$ (`main.tex` lines 430, 519). -/
theorem ellipticFDMatC_normed_spectrum_subset (n : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀) :
    let α := 1 + 4 / (unitGridStep n) ^ 2 + a₀
    let A_bool :=
      (ellipticFDMatC n a₀ ω).reindex
        (QuantumInformation.bitsFinEquiv n).symm
        (QuantumInformation.bitsFinEquiv n).symm
    spectrum ℝ (((1 / α : ℝ) : ℂ) • A_bool) ⊆ Set.Icc ((a₀ - 1) / α) 1 := by
  intro α A_bool μ hμ
  have hα_pos : 0 < α := by positivity
  set e := QuantumInformation.bitsFinEquiv n
  set A_norm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((1 / α : ℝ) : ℂ) • A_bool
  have hA_norm : A_norm.IsHermitian :=
    isHermitian_real_smul (1 / α) ((ellipticFDMatC_isHermitian n a₀ ω).reindex e.symm)
  rw [hA_norm.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨k, rfl⟩ := hμ
  let ψ : (Fin n → Bool) → ℂ := (hA_norm.eigenvectorBasis k).ofLp
  have hψ_norm : (∑ b : Fin n → Bool, ‖ψ b‖ ^ 2) = 1 := by
    have h2 := EuclideanSpace.norm_sq_eq (hA_norm.eigenvectorBasis k)
    rwa [hA_norm.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow, eq_comm] at h2
  have heig : A_norm *ᵥ ψ = ((hA_norm.eigenvalues k : ℝ) : ℂ) • ψ := by
    ext b; simpa [ψ,
      RCLike.real_smul_eq_coe_smul] using congr_fun (hA_norm.mulVec_eigenvectorBasis k) b
  have hlhs : (star ψ ⬝ᵥ (A_norm *ᵥ ψ)).re = hA_norm.eigenvalues k := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hdot : star ψ ⬝ᵥ ψ = (1 : ℂ) := by
      have hsum : (∑ b : Fin n → Bool, star (ψ b) * ψ b) =
          ((∑ b : Fin n → Bool, ‖ψ b‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
      rw [dotProduct]
      simp_rw [Pi.star_apply]
      rw [hsum, hψ_norm, Complex.ofReal_one]
    rw [hdot, mul_one, Complex.ofReal_re]
  let y : Fin (2 ^ n) → ℂ := fun i ↦ ψ (e.symm i)
  have hquad :
      star ψ ⬝ᵥ (A_norm *ᵥ ψ) =
        ((1 / α : ℝ) : ℂ) * (star y ⬝ᵥ (ellipticFDMatC n a₀ ω *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec, A_norm, A_bool, Matrix.smul_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, smul_eq_mul, Pi.star_apply]
    have h1 :
        (∑ x : Fin n → Bool,
          star (ψ x) * ∑ x_1 : Fin n → Bool,
            ((1 / α : ℝ) : ℂ) * ellipticFDMatC n a₀ ω (e x) (e x_1) * ψ x_1) =
          ∑ i : Fin (2 ^ n),
            star (y i) * ∑ j : Fin (2 ^ n),
              ((1 / α : ℝ) : ℂ) * ellipticFDMatC n a₀ ω i j * y j := by
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      congr 1
      · simp [y]
      · exact Fintype.sum_equiv e _ _ fun x_1 ↦ by simp [y]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  let yRe : Fin (2 ^ n) → ℝ := fun i ↦ (y i).re
  let yIm : Fin (2 ^ n) → ℝ := fun i ↦ (y i).im
  have hdots : dotProduct yRe yRe + dotProduct yIm yIm = 1 := by
    simp only [dotProduct, ← Finset.sum_add_distrib, yRe, yIm]
    simp_rw [fun i ↦ (Complex.normSq_apply (y i)).symm.trans (Complex.normSq_eq_norm_sq (y i))]
    exact (Equiv.sum_comp e.symm (fun b ↦ ‖ψ b‖ ^ 2)).trans hψ_norm
  have heig_eq :
      hA_norm.eigenvalues k =
        (1 / α) * (dotProduct yRe (ellipticFDMat n a₀ ω *ᵥ yRe) +
          dotProduct yIm (ellipticFDMat n a₀ ω *ᵥ yIm)) := by
    rw [← hlhs, hquad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg ((1 / α) * ·) (real_matrix_complex_quad_re (ellipticFDMat n a₀ ω) y)
  have hlow_sum :
      a₀ - 1 ≤
        dotProduct yRe (ellipticFDMat n a₀ ω *ᵥ yRe) +
          dotProduct yIm (ellipticFDMat n a₀ ω *ᵥ yIm) := by
    linarith [ellipticFDMat_rayleigh_lower n a₀ ω hn yRe,
      ellipticFDMat_rayleigh_lower n a₀ ω hn yIm,
      show (a₀ - 1) * dotProduct yRe yRe + (a₀ - 1) * dotProduct yIm yIm = a₀ - 1 by
        linear_combination (a₀ - 1) * hdots]
  have hupp_sum :
      dotProduct yRe (ellipticFDMat n a₀ ω *ᵥ yRe) +
          dotProduct yIm (ellipticFDMat n a₀ ω *ᵥ yIm) ≤ α := by
    set U := 4 / (unitGridStep n) ^ 2 + a₀ + 1
    have hU : U ≤ α := by dsimp only [U, α]; linarith
    linarith [ellipticFDMat_rayleigh_upper n a₀ ω hn yRe,
      ellipticFDMat_rayleigh_upper n a₀ ω hn yIm,
      show U * dotProduct yRe yRe + U * dotProduct yIm yIm = U by
        linear_combination U * hdots]
  rw [Set.mem_Icc, heig_eq]
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_left hlow_sum (by positivity)
  · exact (mul_le_mul_of_nonneg_left hupp_sum (by positivity)).trans_eq
      (one_div_mul_cancel hα_pos.ne')

/-- **Section 4.1 Hermitian QSVT Polynomial Realization**:
applying `QuantumInformation.qsvtHermitian_exists_realPoly_cfc` directly to the reindexed
3-ancilla elliptic block-encoding circuit `ellipticFDCircuit n ω PREP` (`main.tex` line 430). -/
theorem ellipticFDMat_qsvt_exists_realPoly_cfc (n d : ℕ) (a₀ ω : ℝ) (hn : 2 ≤ n)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2
      ![1, 1 / (unitGridStep n) ^ 2, 1 / (unitGridStep n) ^ 2, 2 / (unitGridStep n) ^ 2 + a₀]
      (1 + 4 / (unitGridStep n) ^ 2 + a₀) PREP)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : QuantumInformation.HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hq_exists : ∃ q : Polynomial ℂ,
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ QuantumInformation.HasParity q (d - 1)) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        f.eval t ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1)) :
    let α := 1 + 4 / (unitGridStep n) ^ 2 + a₀
    let U_A :=
      (ellipticFDCircuit n ω PREP).reindex
        (ellipticCircuitBoolEquiv (2 + 1) n).symm
        (ellipticCircuitBoolEquiv (2 + 1) n).symm
    let A_norm :=
      ((1 / α : ℝ) : ℂ) •
        (ellipticFDMatC n a₀ ω).reindex
          (QuantumInformation.bitsFinEquiv n).symm
          (QuantumInformation.bitsFinEquiv n).symm
    ∃ Φ : Fin (d + 1) → ℝ, ∀ i j : Fin n → Bool,
      QuantumInformation.qsvtHermitianCircuit (2 + 1) n U_A Φ
          (false, fun _ : Fin (2 + 1) ↦ false, i)
          (false, fun _ : Fin (2 + 1) ↦ false, j) =
        cfc (fun x : ℝ ↦ f.eval x) A_norm i j := by
  intro α U_A A_norm
  have hbe := (isBlockEncoding_iff (2 + 1) n α (ellipticFDMatC n a₀ ω)
    (ellipticFDCircuit n ω PREP)).mp (ellipticFDCircuit_isBlockEncoding n a₀ ω hn PREP hPREP)
  have hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin (2 + 1) → Bool) × (Fin n → Bool)) ℂ :=
    (QuantumInformation.reindex_mem_unitaryGroup_iff
      (ellipticCircuitBoolEquiv (2 + 1) n).symm _).mpr hbe.2.1
  have hA_herm : A_norm.IsHermitian :=
    isHermitian_real_smul (1 / α)
      ((ellipticFDMatC_isHermitian n a₀ ω).reindex (QuantumInformation.bitsFinEquiv n).symm)
  have hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin (2 + 1) ↦ false, j) (fun _ : Fin (2 + 1) ↦ false, k) = A_norm j k := by
    intro j k
    have hblk := congr_fun (congr_fun
      (ellipticFDCircuit_bool_block n a₀ ω hn PREP hPREP) j) k
    rw [QuantumInformation.topLeftBlock_apply] at hblk
    dsimp only [U_A, A_norm, α]
    exact hblk
  exact QuantumInformation.qsvtHermitian_exists_realPoly_cfc U_A hU_unit A_norm hA_herm hBE
    f hf_deg hf_par hq_exists

private lemma l2_opNorm_cfc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {g : ℝ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hg : ∀ x ∈ spectrum ℝ A, |g x| ≤ ε) :
    open scoped Matrix.Norms.L2Operator in ‖cfc g A‖ ≤ ε := by
  open scoped Matrix.Norms.L2Operator in
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp
  have hU_le : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self]
      exact h1_le
    nlinarith [norm_nonneg U]
  have hstarU_le : ‖star U‖ ≤ 1 := by rwa [norm_star]
  rw [hA.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues)
  have hD_le : ‖D‖ ≤ ε := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hε]
    intro i
    simpa [D, Complex.norm_real, Real.norm_eq_abs] using
      hg (hA.eigenvalues i) (hA.eigenvalues_mem_spectrum_real i)
  calc
    ‖U * D * star U‖
      ≤ ‖U * D‖ * ‖star U‖ := norm_mul_le (U * D) (star U)
    _ ≤ (‖U‖ * ‖D‖) * ‖star U‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le U D) (norm_nonneg _)
    _ ≤ (1 * ε) * 1 :=
        mul_le_mul (mul_le_mul hU_le hD_le (norm_nonneg D) zero_le_one) hstarU_le
          (norm_nonneg _) (by positivity)
    _ = ε := by ring

/-- **Section 4.1 QSVT Matrix Inversion Error Bound** (`main.tex` lines 430, 519):
if a QSP-admissible real polynomial $f$ approximates $\delta / x$ within $\varepsilon$ on the
spectral interval $[(a_0 - 1)/\alpha, 1]$ ($\alpha = 1 + 4/h^2 + a_0$), then there exists a QSVT
phase vector $\Phi \in \mathbb{R}^{d+1}$ whose Hadamard-sandwiched circuit
$(1, \varepsilon)$-block-encodes $(\delta \alpha) A_{\mathrm{bool}}^{-1}$ in $\ell^2$ operator norm,
and for every input state `rhs : EuclideanSpace ℂ (Fin n → Bool)`, the post-selected output error
is at most $\varepsilon \|\mathrm{rhs}\|_2$. -/
theorem ellipticFDMat_qsvt_inv_approx (n d : ℕ) (a₀ ω δ ε : ℝ) (hn : 2 ≤ n) (ha₀ : 1 < a₀)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2
      ![1, 1 / (unitGridStep n) ^ 2, 1 / (unitGridStep n) ^ 2, 2 / (unitGridStep n) ^ 2 + a₀]
      (1 + 4 / (unitGridStep n) ^ 2 + a₀) PREP)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : QuantumInformation.HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hq_exists : ∃ q : Polynomial ℂ,
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ QuantumInformation.HasParity q (d - 1)) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        f.eval t ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1))
    (happrox : ∀ x ∈ Set.Icc ((a₀ - 1) / (1 + 4 / (unitGridStep n) ^ 2 + a₀)) 1,
      |f.eval x - δ / x| ≤ ε) :
    let α := 1 + 4 / (unitGridStep n) ^ 2 + a₀
    let U_A :=
      (ellipticFDCircuit n ω PREP).reindex
        (ellipticCircuitBoolEquiv (2 + 1) n).symm
        (ellipticCircuitBoolEquiv (2 + 1) n).symm
    let A_bool :=
      (ellipticFDMatC n a₀ ω).reindex
        (QuantumInformation.bitsFinEquiv n).symm
        (QuantumInformation.bitsFinEquiv n).symm
    ∃ Φ : Fin (d + 1) → ℝ,
      let W :=
        (QuantumInformation.qsvtHermitianCircuit (2 + 1) n U_A Φ).reindex
          (Equiv.prodAssoc Bool (Fin (2 + 1) → Bool) (Fin n → Bool)).symm
          (Equiv.prodAssoc Bool (Fin (2 + 1) → Bool) (Fin n → Bool)).symm
      let anc0 : Bool × (Fin (2 + 1) → Bool) := (false, fun _ : Fin (2 + 1) ↦ false)
      QuantumInformation.IsBlockEncoding anc0 1 ε W (((δ * α : ℝ) : ℂ) • A_bool⁻¹) ∧
        (open scoped Matrix.Norms.L2Operator in
          ‖QuantumInformation.topLeftBlock anc0 W - ((δ * α : ℝ) : ℂ) • A_bool⁻¹‖ ≤ ε) ∧
        ∀ rhs : EuclideanSpace ℂ (Fin n → Bool),
          ‖QuantumInformation.postSelectVec W anc0 rhs -
            Matrix.toEuclideanLin (((δ * α : ℝ) : ℂ) • A_bool⁻¹) rhs‖ ≤ ε * ‖rhs‖ := by
  intro α U_A A_bool
  set A_norm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((1 / α : ℝ) : ℂ) • A_bool
  have hα_pos : 0 < α := by positivity
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have h1_mem : (1 : ℝ) ∈ Set.Icc ((a₀ - 1) / α) 1 := by
    have h0 : (0 : ℝ) ≤ 4 / (unitGridStep n) ^ 2 := by positivity
    exact ⟨(div_le_one hα_pos).mpr (by dsimp only [α]; linarith), le_rfl⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (happrox 1 h1_mem)
  obtain ⟨Φ, hΦ⟩ := ellipticFDMat_qsvt_exists_realPoly_cfc n d a₀ ω hn PREP hPREP
    f hf_deg hf_par hq_exists
  refine ⟨Φ, ?_⟩
  intro W anc0
  have hbe := (isBlockEncoding_iff (2 + 1) n α (ellipticFDMatC n a₀ ω)
    (ellipticFDCircuit n ω PREP)).mp (ellipticFDCircuit_isBlockEncoding n a₀ ω hn PREP hPREP)
  have hW_unit : W ∈ Matrix.unitaryGroup ((Bool × (Fin (2 + 1) → Bool)) × (Fin n → Bool)) ℂ :=
    (QuantumInformation.reindex_mem_unitaryGroup_iff
      (Equiv.prodAssoc Bool (Fin (2 + 1) → Bool) (Fin n → Bool)).symm _).mpr
      (QuantumInformation.qsvtHermitianCircuit_mem_unitaryGroup (2 + 1) n
        ((QuantumInformation.reindex_mem_unitaryGroup_iff
          (ellipticCircuitBoolEquiv (2 + 1) n).symm _).mpr hbe.2.1) Φ)
  have htop_eq : QuantumInformation.topLeftBlock anc0 W = cfc (fun x : ℝ ↦ f.eval x) A_norm := by
    ext i j
    dsimp only [W, anc0]
    rw [QuantumInformation.topLeftBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply]
    exact hΦ i j
  have hA_herm : A_norm.IsHermitian :=
    isHermitian_real_smul (1 / α)
      ((ellipticFDMatC_isHermitian n a₀ ω).reindex (QuantumInformation.bitsFinEquiv n).symm)
  have hspec : spectrum ℝ A_norm ⊆ Set.Icc ((a₀ - 1) / α) 1 :=
    ellipticFDMatC_normed_spectrum_subset n a₀ ω hn ha₀
  have hA_bool_unit : IsUnit A_bool := by
    let φ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ →+* Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      (Matrix.reindexAlgEquiv ℂ ℂ (QuantumInformation.bitsFinEquiv n).symm).toRingHom.comp
        (RingHom.mapMatrix (algebraMap ℝ ℂ))
    have hφ_eq : φ (ellipticFDMat n a₀ ω) = A_bool := by
      ext i j; simp [φ, A_bool, ellipticFDMatC]
    exact hφ_eq ▸ (ellipticFDMat_isUnit n a₀ ω hn ha₀).map φ
  have hA_bool_det : IsUnit A_bool.det := (Matrix.isUnit_iff_isUnit_det A_bool).mp hA_bool_unit
  have hmul_right : A_norm * ((α : ℂ) • A_bool⁻¹) = 1 := by
    dsimp only [A_norm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      one_div_mul_cancel hα_ne, Complex.ofReal_one, one_smul,
      Matrix.mul_nonsing_inv A_bool hA_bool_det]
  have hmul_left : ((α : ℂ) • A_bool⁻¹) * A_norm = 1 := by
    dsimp only [A_norm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      mul_one_div_cancel hα_ne, Complex.ofReal_one, one_smul,
      Matrix.nonsing_inv_mul A_bool hA_bool_det]
  have hA_norm_unit : IsUnit A_norm := ⟨⟨A_norm, (α : ℂ) • A_bool⁻¹, hmul_right, hmul_left⟩, rfl⟩
  have hA_norm_inv : A_norm⁻¹ = (α : ℂ) • A_bool⁻¹ := Matrix.inv_eq_right_inv hmul_right
  have hinv : cfc (fun x : ℝ ↦ x⁻¹) A_norm = Ring.inverse A_norm :=
    cfc_ringInverse_id (R := ℝ) (a := A_norm) hA_norm_unit hA_herm
  have hcfc_div : cfc (fun x : ℝ ↦ δ / x) A_norm = ((δ * α : ℝ) : ℂ) • A_bool⁻¹ := by
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ A_norm) :=
      A_norm.finite_real_spectrum.continuousOn _
    rw [show (fun x : ℝ ↦ δ / x) = fun x : ℝ ↦ δ * x⁻¹ by ext x; rw [div_eq_mul_inv],
      cfc_const_mul δ (fun x : ℝ ↦ x⁻¹) A_norm hcont_inv, hinv,
      ← Matrix.nonsing_inv_eq_ringInverse, hA_norm_inv,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    exact (Complex.ofReal_mul δ α).symm
  have hnorm_bound :
      open scoped Matrix.Norms.L2Operator in
      ‖QuantumInformation.topLeftBlock anc0 W - ((δ * α : ℝ) : ℂ) • A_bool⁻¹‖ ≤ ε := by
    rw [htop_eq, ← hcfc_div,
      ← cfc_sub (fun x : ℝ ↦ f.eval x) (fun x : ℝ ↦ δ / x) A_norm
        (A_norm.finite_real_spectrum.continuousOn _)
        (A_norm.finite_real_spectrum.continuousOn _)]
    exact l2_opNorm_cfc_le hA_herm hε fun x hx ↦ happrox x (hspec hx)
  refine ⟨?_, hnorm_bound, fun rhs ↦ ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [QuantumInformation.isBlockEncoding_iff]
    refine ⟨zero_le_one, hε, hW_unit, ?_⟩
    rw [Complex.ofReal_one, one_smul, norm_sub_rev]
    exact hnorm_bound
  · open scoped Matrix.Norms.L2Operator in
    rw [QuantumInformation.postSelectVec_eq_toEuclideanLin, ← LinearMap.sub_apply, ← map_sub]
    have hmul :
        ‖Matrix.toEuclideanLin
            (QuantumInformation.topLeftBlock anc0 W - ((δ * α : ℝ) : ℂ) • A_bool⁻¹) rhs‖ ≤
          ‖QuantumInformation.topLeftBlock anc0 W - ((δ * α : ℝ) : ℂ) • A_bool⁻¹‖ * ‖rhs‖ :=
      (QuantumInformation.topLeftBlock anc0 W -
        ((δ * α : ℝ) : ℂ) • A_bool⁻¹).l2_opNorm_mulVec rhs
    exact hmul.trans (mul_le_mul_of_nonneg_right hnorm_bound (norm_nonneg rhs))

/-! ### 2. Section 4.2: ADR system with periodically varying reaction
(`eq:matrixdiscper`, `eq:feuler`) -/

/-- Centered finite-difference semi-discretization matrix $M \in \mathbb{R}^{2^n \times 2^n}$
for the 1D periodic ADR problem with periodically varying reaction $a(x) = a_0 + \cos(\omega x)$
(`eq:matrixdiscper`, 0-indexed grid $x_i = i \Delta x$). -/
noncomputable def adrReactionMat (n : ℕ) (L D c a₀ ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  let dx := domainGridStep n L
  Matrix.of fun i j : Fin (2 ^ n) ↦
    if i = j then -(2 * D / dx ^ 2) - a₀ - Real.cos ((i.val : ℝ) * (ω * dx))
    else if j = i + 1 then D / dx ^ 2 - c / (2 * dx)
    else if i = j + 1 then D / dx ^ 2 + c / (2 * dx)
    else 0

/-- Complex-lifted semi-discretization matrix $M \in \mathbb{C}^{2^n \times 2^n}$ for the
periodic-reaction ADR system (`eq:matrixdiscper`). -/
noncomputable def adrReactionMatC (n : ℕ) (L D c a₀ ω : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (adrReactionMat n L D c a₀ ω).map Complex.ofReal

/-- LCU decomposition of the semi-discrete ADR matrix `adrReactionMatC`
(`eq:matrixdiscper`, `eq:M_dec_I`, `main.tex` line 484) for $n \ge 2$:
$M = -C(\omega \Delta x) + \left(\frac{D}{\Delta x^2} + \frac{c}{2\Delta x}\right) L +
  \left(\frac{D}{\Delta x^2} - \frac{c}{2\Delta x}\right) R -
  \left(\frac{2D}{\Delta x^2} + a_0\right) I$. -/
theorem adrReactionMatC_eq_lcu (n : ℕ) (L D c a₀ ω : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    adrReactionMatC n L D c a₀ ω =
      periodicBandedMatC n (ω * dx) 0 (-1)
        (D / dx ^ 2 + c / (2 * dx))
        (D / dx ^ 2 - c / (2 * dx))
        (-(2 * D / dx ^ 2 + a₀)) := by
  intro dx
  have hn1 : 1 ≤ n := by omega
  ext i j
  rw [periodicBandedMatC_def, Matrix.map_apply]
  simp only [adrReactionMatC, Matrix.map_apply]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [periodicBandedMat_diag_apply n (ω * dx) 0 (-1) _ _ _ hn1 i]
    dsimp only [dx]
    simp only [adrReactionMat, Matrix.of_apply, ↓reduceIte, neg_mul, one_mul, add_zero]
    ring
  · rw [periodicBandedMat_offDiag_apply n (ω * dx) 0 (-1) _ _ _ hn hij]
    dsimp only [dx]
    simp only [adrReactionMat, Matrix.of_apply, hij, ↓reduceIte]
    by_cases h1 : j = i + 1
    · have h3 : i ≠ i + 1 + 1 := fun h ↦ fin_pow_two_not_succ_and_pred hn i (i + 1) ⟨h, rfl⟩
      simp only [h1, h3, ↓reduceIte]
    · by_cases h2 : i = j + 1
      · have h3 : j ≠ j + 1 + 1 := fun h ↦ fin_pow_two_not_succ_and_pred hn (j + 1) j ⟨rfl, h⟩
        simp only [h2, h3, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]

/-- Signed 3-ancilla LCU circuit block-encoding the semi-discrete ADR matrix `adrReactionMatC`
for arbitrary parameters $L, D, c, a_0, \omega \in \mathbb{R}$ (`main.tex` line 484). -/
noncomputable def adrReactionCircuit (n : ℕ) (L D c a₀ ω : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  let dx := domainGridStep n L
  signedPeriodicBandedCircuit n (ω * dx) 0 (-1)
    (D / dx ^ 2 + c / (2 * dx))
    (D / dx ^ 2 - c / (2 * dx))
    (-(2 * D / dx ^ 2 + a₀)) PREP

/-- **Section 4.2 Semi-Discrete ADR Block-Encoding Theorem** (`main.tex` line 484):
for $n \ge 2$ and arbitrary $L, D, c, a_0, \omega \in \mathbb{R}$, `adrReactionCircuit` is an exact
$(\alpha, 3)$-block encoding of `adrReactionMatC` with
$\alpha = 1 + |D / \Delta x^2 + c / (2\Delta x)| + |D / \Delta x^2 - c / (2\Delta x)| +
|2D / \Delta x^2 + a_0|$. -/
theorem adrReactionCircuit_isBlockEncoding (n : ℕ) (L D c a₀ ω : ℝ) (hn : 2 ≤ n)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP :
      let dx := domainGridStep n L
      let α := 1 + |D / dx ^ 2 + c / (2 * dx)| + |D / dx ^ 2 - c / (2 * dx)| +
        |2 * D / dx ^ 2 + a₀|
      IsLcuPrep 2
        ![1, |D / dx ^ 2 + c / (2 * dx)|, |D / dx ^ 2 - c / (2 * dx)|, |2 * D / dx ^ 2 + a₀|]
        α PREP) :
    let dx := domainGridStep n L
    let α := 1 + |D / dx ^ 2 + c / (2 * dx)| + |D / dx ^ 2 - c / (2 * dx)| +
      |2 * D / dx ^ 2 + a₀|
    IsBlockEncoding (2 + 1) n α
      (adrReactionMatC n L D c a₀ ω) (adrReactionCircuit n L D c a₀ ω PREP) := by
  intro dx α
  have hbe := signedPeriodicBandedCircuit_isBlockEncoding n (ω * dx) 0 (-1)
    (D / dx ^ 2 + c / (2 * dx)) (D / dx ^ 2 - c / (2 * dx)) (-(2 * D / dx ^ 2 + a₀)) PREP
  rw [abs_neg 1, abs_one, abs_neg (2 * D / dx ^ 2 + a₀)] at hbe
  rw [adrReactionMatC_eq_lcu n L D c a₀ ω hn]
  exact hbe hPREP

/-- Constructive existence of `PREP` for `adrReactionCircuit` for arbitrary $L, D, c, a_0, \omega$
when $n \ge 2$. -/
theorem exists_adrReactionCircuit_isBlockEncoding_general (n : ℕ) (L D c a₀ ω : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    let α := 1 + |D / dx ^ 2 + c / (2 * dx)| + |D / dx ^ 2 - c / (2 * dx)| +
      |2 * D / dx ^ 2 + a₀|
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsLcuPrep 2
        ![1, |D / dx ^ 2 + c / (2 * dx)|, |D / dx ^ 2 - c / (2 * dx)|, |2 * D / dx ^ 2 + a₀|]
        α PREP ∧
      IsBlockEncoding (2 + 1) n α
        (adrReactionMatC n L D c a₀ ω) (adrReactionCircuit n L D c a₀ ω PREP) := by
  intro dx α
  have hpos : 0 < |(-1 : ℝ)| + |D / dx ^ 2 + c / (2 * dx)| + |D / dx ^ 2 - c / (2 * dx)| +
      |-(2 * D / dx ^ 2 + a₀)| := by
    rw [abs_neg 1]
    positivity
  obtain ⟨PREP, hPREP, hbe⟩ := exists_signedPeriodicBandedCircuit_isBlockEncoding n (ω * dx) 0 (-1)
    (D / dx ^ 2 + c / (2 * dx)) (D / dx ^ 2 - c / (2 * dx)) (-(2 * D / dx ^ 2 + a₀)) hpos
  rw [abs_neg 1, abs_one, abs_neg (2 * D / dx ^ 2 + a₀)] at hPREP hbe
  rw [← adrReactionMatC_eq_lcu n L D c a₀ ω hn] at hbe
  exact ⟨PREP, hPREP, hbe⟩

private lemma advection_diffusion_weights_nonneg {dx D c : ℝ} (hdx : 0 < dx)
    (hpeclet : |c| * dx ≤ 2 * D) :
    0 ≤ D / dx ^ 2 + c / (2 * dx) ∧ 0 ≤ D / dx ^ 2 - c / (2 * dx) := by
  have habs : -(2 * D) ≤ c * dx ∧ c * dx ≤ 2 * D :=
    abs_le.mp (by rw [abs_mul, abs_of_pos hdx]; exact hpeclet)
  refine ⟨?_, ?_⟩
  · rw [div_add_div _ _ (sq_pos_of_pos hdx).ne' (by positivity)]
    exact div_nonneg (by nlinarith [sq_pos_of_pos hdx]) (by positivity)
  · rw [div_sub_div _ _ (sq_pos_of_pos hdx).ne' (by positivity)]
    exact div_nonneg (by nlinarith [sq_pos_of_pos hdx]) (by positivity)

/-- Constructive existence of `PREP` for `adrReactionCircuit` in the physical regime
($L > 0$, $D > 0$, $a_0 \ge 0$, $|c|\Delta x \le 2D$), simplifying the sub-normalization factor
to $\alpha = 1 + 4D / \Delta x^2 + a_0$. -/
theorem exists_adrReactionCircuit_isBlockEncoding (n : ℕ) (L D c a₀ ω : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (hD : 0 < D) (ha₀ : 0 ≤ a₀)
    (hpeclet : |c| * domainGridStep n L ≤ 2 * D) :
    let dx := domainGridStep n L
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsLcuPrep 2
        ![1, D / dx ^ 2 + c / (2 * dx), D / dx ^ 2 - c / (2 * dx), 2 * D / dx ^ 2 + a₀]
        (1 + 4 * D / dx ^ 2 + a₀) PREP ∧
      IsBlockEncoding (2 + 1) n (1 + 4 * D / dx ^ 2 + a₀)
        (adrReactionMatC n L D c a₀ ω) (adrReactionCircuit n L D c a₀ ω PREP) := by
  intro dx
  have hdx : 0 < dx := domainGridStep_pos n hL
  obtain ⟨hw1, hw2⟩ := advection_diffusion_weights_nonneg hdx hpeclet
  have hw3 : 0 ≤ 2 * D / dx ^ 2 + a₀ := by positivity
  obtain ⟨PREP, hPREP, hbe⟩ := exists_adrReactionCircuit_isBlockEncoding_general n L D c a₀ ω hn
  have hα_eq :
      1 + (D / dx ^ 2 + c / (2 * dx)) + (D / dx ^ 2 - c / (2 * dx)) +
        (2 * D / dx ^ 2 + a₀) = 1 + 4 * D / dx ^ 2 + a₀ := by
    ring
  rw [abs_of_nonneg hw1, abs_of_nonneg hw2, abs_of_nonneg hw3, hα_eq] at hPREP hbe
  exact ⟨PREP, hPREP, hbe⟩

/-- **Section 4.2 Spatial Finite-Difference Consistency Bridge**:
for $n \ge 2$, $L > 0$, and any $L$-periodic function $u : \mathbb{R} \to \mathbb{R}$,
multiplying `adrReactionMat n L D c a₀ ω` by $(u(j\Delta x))_j$ reproduces
$D\,\Delta_{\Delta x}^{2,1} u(x_i) - c\,\Delta_{\Delta x}^{1,1} u(x_i) -
(a_0 + \cos(\omega x_i)) u(x_i)$ in terms of `NumericalAnalysis.centeredFunDiffOp`. -/
theorem adrReactionMat_mulVec_eq_centeredFunDiffOp (n : ℕ) (L D c a₀ ω : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (u : ℝ → ℝ) (hper : ∀ x, u (x + L) = u x)
    (i : Fin (2 ^ n)) :
    let dx := domainGridStep n L
    (adrReactionMat n L D c a₀ ω *ᵥ (fun j ↦ u ((j.val : ℝ) * dx))) i =
      D * NumericalAnalysis.centeredFunDiffOp 2 1 dx u ((i.val : ℝ) * dx) -
        c * NumericalAnalysis.centeredFunDiffOp 1 1 dx u ((i.val : ℝ) * dx) -
        (a₀ + Real.cos ((i.val : ℝ) * (ω * dx))) * u ((i.val : ℝ) * dx) := by
  intro dx
  have hdx_ne : dx ≠ 0 := (domainGridStep_pos n hL).ne'
  have hne_succ : i ≠ i + 1 := fin_pow_two_ne_add_one (by omega) i
  have hne_pred : i ≠ i - 1 := fin_pow_two_ne_sub_one (by omega) i
  have hdisj : i + 1 ≠ i - 1 := fin_pow_two_succ_ne_pred hn i
  let v : Fin (2 ^ n) → ℝ := fun j ↦ u ((j.val : ℝ) * dx)
  have hrow :
      (adrReactionMat n L D c a₀ ω *ᵥ v) i =
        adrReactionMat n L D c a₀ ω i i * v i +
          adrReactionMat n L D c a₀ ω i (i + 1) * v (i + 1) +
          adrReactionMat n L D c a₀ ω i (i - 1) * v (i - 1) := by
    simp only [Matrix.mulVec, dotProduct]
    refine tridiag_row_sum_eq hn (fun r col ↦ adrReactionMat n L D c a₀ ω r col * v col) i ?_
    intro j hj1 hj2 hj3
    have hj4 : i ≠ j + 1 := fun h ↦ hj3 (by rw [h, add_sub_cancel_right])
    simp [adrReactionMat, Ne.symm hj1, hj2, hj4]
  have hpred_eq : i = i - 1 + 1 := (sub_add_cancel i 1).symm
  have hmat_eval :
      (adrReactionMat n L D c a₀ ω *ᵥ v) i =
        (-(2 * D / dx ^ 2) - a₀ - Real.cos ((i.val : ℝ) * (ω * dx))) * v i +
          (D / dx ^ 2 - c / (2 * dx)) * v (i + 1) +
          (D / dx ^ 2 + c / (2 * dx)) * v (i - 1) := by
    rw [hrow]
    simp only [adrReactionMat, Matrix.of_apply, ↓reduceIte, hne_succ, hne_pred, hdisj.symm, dx]
    rw [← hpred_eq]
    simp only [↓reduceIte]
  rw [hmat_eval]
  dsimp only [v, dx]
  rw [periodic_grid_succ hn L u hper i, periodic_grid_pred hn L u hper i,
    NumericalAnalysis.centeredFunDiffOp_two_one, NumericalAnalysis.centeredFunDiffOp_one_one,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, zpow_neg, zpow_two]
  field_simp
  ring

/-- Symmetry of `adrReactionMat` when advection vanishes ($c = 0$, `main.tex` line 448). -/
theorem adrReactionMat_isSymm_of_advection_zero (n : ℕ) (L D a₀ ω : ℝ) :
    (adrReactionMat n L D 0 a₀ ω).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, adrReactionMat, Matrix.of_apply, zero_div, sub_zero,
    add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    split_ifs <;> rfl

/-- Negative-definiteness of `adrReactionMat` (i.e. positive-definiteness of `-M`) when
advection vanishes ($c = 0$), $n \ge 2$, $D \ge 0$, and $a_0 > 1$ (`main.tex` line 448). -/
theorem adrReactionMat_negDef_of_advection_zero (n : ℕ) (L D a₀ ω : ℝ)
    (hn : 2 ≤ n) (hD : 0 ≤ D) (ha₀ : 1 < a₀) :
    (-adrReactionMat n L D 0 a₀ ω).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(adrReactionMat_isSymm_of_advection_zero n L D a₀ ω).neg, fun x hx ↦ ?_⟩
  let dx := domainGridStep n L
  have hlow : (a₀ - 1) * dotProduct x x ≤ dotProduct x ((-adrReactionMat n L D 0 a₀ ω) *ᵥ x) := by
    refine symmTridiag_cos_quadForm_lower hn (D / dx ^ 2) a₀ (ω * dx)
      (div_nonneg hD (sq_nonneg dx)) (-adrReactionMat n L D 0 a₀ ω) ?_ ?_ ?_ ?_ x
    · intro k
      simp only [Matrix.neg_apply, adrReactionMat, Matrix.of_apply, ↓reduceIte, dx]
      ring
    · intro k
      have hk : k ≠ k + 1 := fin_pow_two_ne_add_one (by omega) k
      simp only [Matrix.neg_apply, adrReactionMat, Matrix.of_apply, hk, ↓reduceIte, zero_div,
        sub_zero, dx]
    · intro k
      have hk : k ≠ k - 1 := fin_pow_two_ne_sub_one (by omega) k
      have hdisj : k + 1 ≠ k - 1 := fin_pow_two_succ_ne_pred hn k
      have hpred : k = k - 1 + 1 := (sub_add_cancel k 1).symm
      simp only [Matrix.neg_apply, adrReactionMat, Matrix.of_apply, hk, hdisj.symm, ↓reduceIte,
        zero_div, add_zero, dx]
      rw [← hpred]
      simp only [↓reduceIte]
    · intro k j hj1 hj2 hj3
      have hj4 : k ≠ j + 1 := fun h ↦ hj3 (by rw [h, add_sub_cancel_right])
      simp [adrReactionMat, Ne.symm hj1, hj2, hj4]
  simp only [star_trivial]
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr ha₀) (dotProduct_self_pos hx)) hlow

/-- Exact semi-discrete matrix-exponential solution $\bm{\psi}(t) = e^{t M} \mathbf{g}$ of the
ADR ODE system $\frac{d\bm{\psi}}{dt} = M \bm{\psi}$, $\bm{\psi}(0) = \mathbf{g}$
(`eq:discr`, `main.tex` line 521). -/
noncomputable def adrReactionSemidiscreteSol (n : ℕ) (L D c a₀ ω : ℝ)
    (g : Fin (2 ^ n) → ℝ) (t : ℝ) : Fin (2 ^ n) → ℝ :=
  NormedSpace.exp (t • adrReactionMat n L D c a₀ ω) *ᵥ g

/-- Initial condition $\bm{\psi}(0) = \mathbf{g}$ for `adrReactionSemidiscreteSol` (`eq:discr`).
-/
@[simp]
theorem adrReactionSemidiscreteSol_zero (n : ℕ) (L D c a₀ ω : ℝ) (g : Fin (2 ^ n) → ℝ) :
    adrReactionSemidiscreteSol n L D c a₀ ω g 0 = g := by
  simp [adrReactionSemidiscreteSol]

/-- **Section 4.2 Semi-Discrete ODE Theorem** (`eq:discr`, `main.tex` line 521):
for every $t \in \mathbb{R}$, `adrReactionSemidiscreteSol n L D c a₀ ω g` satisfies the linear ODE
$\frac{d\bm{\psi}}{dt}(t) = M \bm{\psi}(t)$ with $M = \mathrm{adrReactionMat}(n, L, D, c, a_0,
\omega)$.
-/
theorem adrReactionSemidiscreteSol_hasDerivAt (n : ℕ) (L D c a₀ ω : ℝ)
    (g : Fin (2 ^ n) → ℝ) (t : ℝ) :
    HasDerivAt (adrReactionSemidiscreteSol n L D c a₀ ω g)
      (adrReactionMat n L D c a₀ ω *ᵥ adrReactionSemidiscreteSol n L D c a₀ ω g t) t := by
  open scoped Matrix.Norms.Operator in
  have hexp :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • adrReactionMat n L D c a₀ ω))
        (adrReactionMat n L D c a₀ ω * NormedSpace.exp (t • adrReactionMat n L D c a₀ ω)) t :=
    hasDerivAt_exp_smul_const' (adrReactionMat n L D c a₀ ω) t
  rw [hasDerivAt_pi]
  intro i
  let evalIJ : Fin (2 ^ n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ →L[ℝ] ℝ := fun j ↦
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply i j }
  have hevalIJ : ∀ (j : Fin (2 ^ n)) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ),
      evalIJ j A = A i j := fun _ _ ↦ rfl
  have hsum := HasDerivAt.sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    ((evalIJ j).hasFDerivAt.comp_hasDerivAt t hexp).mul_const (g j)
  convert hsum using 1
  · ext u
    simp only [Finset.sum_apply, Function.comp_apply, hevalIJ, adrReactionSemidiscreteSol,
      Matrix.mulVec, dotProduct]
  · rw [adrReactionSemidiscreteSol, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ rfl

/-- Forward Euler time-stepping matrix $A = I + \Delta t M$ for the periodic-reaction ADR system
(`eq:feuler`). -/
noncomputable def adrReactionEulerMat (n : ℕ) (L D c a₀ ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  1 + dt • adrReactionMat n L D c a₀ ω

/-- **Section 4.2 Time-Stepping Bridge (`forwardEulerStep`)**:
`adrReactionEulerMat n L D c a₀ ω dt` acts on any state vector `v : Fin (2 ^ n) → ℝ` as one
forward-Euler step `forwardEulerStep (adrReactionMat n L D c a₀ ω *ᵥ ·) dt v` (`eq:feuler`). -/
theorem adrReactionEulerMat_mulVec_eq_forwardEulerStep (n : ℕ) (L D c a₀ ω dt : ℝ)
    (v : Fin (2 ^ n) → ℝ) :
    adrReactionEulerMat n L D c a₀ ω dt *ᵥ v =
      forwardEulerStep (adrReactionMat n L D c a₀ ω *ᵥ ·) dt v := by
  rw [adrReactionEulerMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    forwardEulerStep_apply]

/-- Complex-lifted forward Euler matrix $A \in \mathbb{C}^{2^n \times 2^n}$ for the
periodic-reaction ADR system (`eq:feuler`). -/
noncomputable def adrReactionEulerMatC (n : ℕ) (L D c a₀ ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (adrReactionEulerMat n L D c a₀ ω dt).map Complex.ofReal

/-- LCU decomposition of `adrReactionEulerMatC` (`eq:feuler`, `eq:M_dec_I`) for $n \ge 2$:
$A = (-dt) C(\omega \Delta x) + dt \left(\frac{D}{\Delta x^2} + \frac{c}{2\Delta x}\right) L +
  dt \left(\frac{D}{\Delta x^2} - \frac{c}{2\Delta x}\right) R +
  \left(1 - dt\left(\frac{2D}{\Delta x^2} + a_0\right)\right) I$. -/
theorem adrReactionEulerMatC_eq_lcu (n : ℕ) (L D c a₀ ω dt : ℝ) (hn : 2 ≤ n) :
    let dx := domainGridStep n L
    adrReactionEulerMatC n L D c a₀ ω dt =
      periodicBandedMatC n (ω * dx) 0 (-dt)
        (dt * (D / dx ^ 2 + c / (2 * dx)))
        (dt * (D / dx ^ 2 - c / (2 * dx)))
        (1 - dt * (2 * D / dx ^ 2 + a₀)) := by
  intro dx
  have hsplit : adrReactionEulerMatC n L D c a₀ ω dt =
      1 + (dt : ℂ) • adrReactionMatC n L D c a₀ ω := by
    ext i j
    simp [adrReactionEulerMatC, adrReactionEulerMat, adrReactionMatC, Matrix.one_apply, apply_ite]
  rw [hsplit, adrReactionMatC_eq_lcu n L D c a₀ ω hn, periodicBandedMatC_eq_lcu,
    periodicBandedMatC_eq_lcu]
  ext i j
  simp only [dx, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  ring

/-- The 4 LCU unitaries for `adrReactionEulerMatC` with the negative sign on the cosine term
absorbed into branch `0`:
$|00\rangle \mapsto -U_{C(\omega \Delta x)}$, $|01\rangle \mapsto I \otimes L$,
$|10\rangle \mapsto I \otimes R$, $|11\rangle \mapsto I \otimes I$. -/
noncomputable def adrReactionEulerBranches (n : ℕ) (L ω : ℝ) :
    Fin (2 ^ 2) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => -(cosBlockEncodingCircuit n (ω * domainGridStep n L) 0)
  | ⟨1, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
  | ⟨2, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)
  | ⟨3, _⟩ => 1

theorem adrReactionEulerBranches_mem_unitaryGroup (n : ℕ) (L ω : ℝ) (k : Fin (2 ^ 2)) :
    adrReactionEulerBranches n L ω k ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · exact neg_mem_unitaryGroup
      (cosBlockEncodingCircuit_mem_unitaryGroup n (ω * domainGridStep n L) 0)
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (leftShiftMatC_mem_unitaryGroup n)
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (rightShiftMatC_mem_unitaryGroup n)
  · exact Submonoid.one_mem _
  · omega

/-- Full 3-ancilla LCU circuit block-encoding `adrReactionEulerMatC` (`eq:feuler`). -/
noncomputable def adrReactionEulerCircuit (n : ℕ) (L ω : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 2 (1 + n) PREP (adrReactionEulerBranches n L ω))

/-- **Section 4.2 Forward-Euler Block-Encoding Theorem** (`eq:feuler`):
For $n \ge 2$ and $\alpha = 1 + \Delta t (1 - a_0)$, `adrReactionEulerCircuit` is an exact
$(\alpha, 3)$-block encoding of `adrReactionEulerMatC`. -/
theorem adrReactionEulerCircuit_isBlockEncoding (n : ℕ) (L D c a₀ ω dt : ℝ) (hn : 2 ≤ n)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2
      ![dt, dt * (D / (domainGridStep n L) ^ 2 + c / (2 * domainGridStep n L)),
        dt * (D / (domainGridStep n L) ^ 2 - c / (2 * domainGridStep n L)),
        1 - dt * (2 * D / (domainGridStep n L) ^ 2 + a₀)]
      (1 + dt * (1 - a₀)) PREP) :
    IsBlockEncoding (2 + 1) n (1 + dt * (1 - a₀))
      (adrReactionEulerMatC n L D c a₀ ω dt) (adrReactionEulerCircuit n L ω PREP) := by
  let dx := domainGridStep n L
  let w : Fin (2 ^ 2) → ℝ :=
    ![dt, dt * (D / dx ^ 2 + c / (2 * dx)), dt * (D / dx ^ 2 - c / (2 * dx)),
      1 - dt * (2 * D / dx ^ 2 + a₀)]
  let A : Fin (2 ^ 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
    | ⟨0, _⟩ => -(cosDiagMatC n (ω * dx) 0)
    | ⟨1, _⟩ => leftShiftMatC n
    | ⟨2, _⟩ => rightShiftMatC n
    | ⟨3, _⟩ => 1
  have hW : ∀ k : Fin (2 ^ 2),
      IsBlockEncoding 1 n 1 (A k) (adrReactionEulerBranches n L ω k) := by
    intro k
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · rw [isBlockEncoding_iff]
      refine ⟨zero_lt_one, adrReactionEulerBranches_mem_unitaryGroup n L ω ⟨0, hk⟩, ?_⟩
      ext i j
      rw [topLeftBlock_apply, adrReactionEulerBranches, Matrix.neg_apply]
      have hcos := congr_fun (congr_fun (topLeftBlock_cosBlockEncodingCircuit n (ω * dx) 0) i) j
      rw [topLeftBlock_apply] at hcos
      dsimp only [dx] at hcos ⊢
      rw [hcos]
      dsimp only [A, dx]
      simp only [div_one, Complex.ofReal_one, one_smul, Matrix.neg_apply]
    · exact isBlockEncoding_qubitKron_one (leftShiftMatC_mem_unitaryGroup n)
    · exact isBlockEncoding_qubitKron_one (rightShiftMatC_mem_unitaryGroup n)
    · exact isBlockEncoding_one_one n
    · omega
  have hα_eq :
      dt + dt * (D / dx ^ 2 + c / (2 * dx)) + dt * (D / dx ^ 2 - c / (2 * dx)) +
        (1 - dt * (2 * D / dx ^ 2 + a₀)) = 1 + dt * (1 - a₀) := by ring
  have hsum :
      (∑ k : Fin (2 ^ 2), ((w k : ℝ) : ℂ) • A k) = adrReactionEulerMatC n L D c a₀ ω dt := by
    rw [fin_four_sum]
    change (dt : ℂ) • (-(cosDiagMatC n (ω * dx) 0)) +
      ((dt * (D / dx ^ 2 + c / (2 * dx)) : ℝ) : ℂ) • leftShiftMatC n +
      ((dt * (D / dx ^ 2 - c / (2 * dx)) : ℝ) : ℂ) • rightShiftMatC n +
      ((1 - dt * (2 * D / dx ^ 2 + a₀) : ℝ) : ℂ) • 1 = adrReactionEulerMatC n L D c a₀ ω dt
    rw [adrReactionEulerMatC_eq_lcu n L D c a₀ ω dt hn, periodicBandedMatC_eq_lcu]
    simp [dx]
  have hPREP' :
      IsLcuPrep 2 w
        (dt + dt * (D / dx ^ 2 + c / (2 * dx)) + dt * (D / dx ^ 2 - c / (2 * dx)) +
          (1 - dt * (2 * D / dx ^ 2 + a₀))) PREP :=
    hα_eq.symm ▸ hPREP
  rw [← hsum, ← hα_eq]
  exact isBlockEncoding_lcuBlockEncodings 2 1 n hPREP' hW

/-- Constructive existence of `PREP` for `adrReactionEulerCircuit` under the non-negativity
regime $n \ge 2$, $L > 0$, $\Delta t \ge 0$, $|c|\Delta x \le 2D$, and
$\Delta t (2D/\Delta x^2 + a_0) \le 1$. -/
theorem exists_adrReactionEulerCircuit_isBlockEncoding (n : ℕ) (L D c a₀ ω dt : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (hdt : 0 ≤ dt)
    (hpeclet : |c| * domainGridStep n L ≤ 2 * D)
    (hcfl : dt * (2 * D / (domainGridStep n L) ^ 2 + a₀) ≤ 1) :
    let dx := domainGridStep n L
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsLcuPrep 2
        ![dt, dt * (D / dx ^ 2 + c / (2 * dx)), dt * (D / dx ^ 2 - c / (2 * dx)),
          1 - dt * (2 * D / dx ^ 2 + a₀)]
        (1 + dt * (1 - a₀)) PREP ∧
      IsBlockEncoding (2 + 1) n (1 + dt * (1 - a₀))
        (adrReactionEulerMatC n L D c a₀ ω dt) (adrReactionEulerCircuit n L ω PREP) := by
  intro dx
  obtain ⟨h1, h2⟩ := advection_diffusion_weights_nonneg (domainGridStep_pos n hL) hpeclet
  have hw1 : 0 ≤ dt * (D / dx ^ 2 + c / (2 * dx)) := mul_nonneg hdt h1
  have hw2 : 0 ≤ dt * (D / dx ^ 2 - c / (2 * dx)) := mul_nonneg hdt h2
  have hw3 : 0 ≤ 1 - dt * (2 * D / dx ^ 2 + a₀) := sub_nonneg.mpr hcfl
  let w : Fin (2 ^ 2) → ℝ :=
    ![dt, dt * (D / dx ^ 2 + c / (2 * dx)), dt * (D / dx ^ 2 - c / (2 * dx)),
      1 - dt * (2 * D / dx ^ 2 + a₀)]
  have hw : ∀ j : Fin (2 ^ 2), 0 ≤ w j := by intro j; fin_cases j <;> assumption
  have hsum : (∑ j : Fin (2 ^ 2), w j) = 1 + dt * (1 - a₀) := by
    rw [fin_four_sum]; dsimp [w]; ring
  have hpos : 0 < 1 + dt * (1 - a₀) := by
    rcases hdt.eq_or_lt with rfl | _
    · norm_num
    · have hsum_val :
          dt + dt * (D / dx ^ 2 + c / (2 * dx)) + dt * (D / dx ^ 2 - c / (2 * dx)) +
            (1 - dt * (2 * D / dx ^ 2 + a₀)) = 1 + dt * (1 - a₀) := by ring
      linarith
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 2 hpos hw hsum
  exact ⟨PREP, hPREP, adrReactionEulerCircuit_isBlockEncoding n L D c a₀ ω dt hn PREP hPREP⟩

/-- **Section 4.2 Forward Euler $L^\infty$ CFL Stability**:
Under the parabolic-advective-reactive CFL condition ($L > 0$, $a_0 > 1$,
$|c| \Delta x \le 2 D$, $0 \le \Delta t$, and $\Delta t (2D / \Delta x^2 + a_0 + 1) \le 1$),
the forward Euler operator $A = I + \Delta t M$ has non-negative entries and row sums bounded
by $1$, so $\|A \mathbf{v}\|_\infty \le \|\mathbf{v}\|_\infty$ for every state vector
$\mathbf{v} \in \mathbb{R}^{2^n}$. -/
theorem adrReactionEuler_cfl_linfty_contraction (n : ℕ) (L D c a₀ ω dt : ℝ)
    (hn : 2 ≤ n) (hL : 0 < L) (ha₀ : 1 < a₀) (hdt : 0 ≤ dt)
    (hpeclet : |c| * domainGridStep n L ≤ 2 * D)
    (hcfl : dt * (2 * D / (domainGridStep n L) ^ 2 + a₀ + 1) ≤ 1)
    (v : Fin (2 ^ n) → ℝ) :
    ∀ i : Fin (2 ^ n),
      |(adrReactionEulerMat n L D c a₀ ω dt *ᵥ v) i| ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  let dx := domainGridStep n L
  obtain ⟨h1, h2⟩ := advection_diffusion_weights_nonneg (domainGridStep_pos n hL) hpeclet
  have hsup_nonneg : 0 ≤ dt * (D / dx ^ 2 - c / (2 * dx)) := mul_nonneg hdt h2
  have hsub_nonneg : 0 ≤ dt * (D / dx ^ 2 + c / (2 * dx)) := mul_nonneg hdt h1
  have hdiag_nonneg : ∀ i : Fin (2 ^ n), 0 ≤ adrReactionEulerMat n L D c a₀ ω dt i i := by
    intro i
    simp only [adrReactionEulerMat, adrReactionMat, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, ↓reduceIte, smul_eq_mul]
    have hcos := Real.cos_le_one ((i.val : ℝ) * (ω * dx))
    linarith [mul_le_mul_of_nonneg_left (show 2 * D / dx ^ 2 + a₀ +
      Real.cos ((i.val : ℝ) * (ω * dx)) ≤ 2 * D / dx ^ 2 + a₀ + 1 by linarith) hdt]
  intro i
  set M := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (2 ^ n) ↦ |v j|
  have hM_bound : ∀ j : Fin (2 ^ n), |v j| ≤ M := fun j ↦
    Finset.le_sup' (fun j : Fin (2 ^ n) ↦ |v j|) (Finset.mem_univ j)
  have hne_succ : i ≠ i + 1 := fin_pow_two_ne_add_one (by omega) i
  have hne_pred : i ≠ i - 1 := fin_pow_two_ne_sub_one (by omega) i
  have hdisj : i + 1 ≠ i - 1 := fin_pow_two_succ_ne_pred hn i
  have hrow_le_one : (∑ j : Fin (2 ^ n), adrReactionEulerMat n L D c a₀ ω dt i j) ≤ 1 := by
    have hpred_eq : i = i - 1 + 1 := (sub_add_cancel i 1).symm
    have hrow_eq : (∑ j : Fin (2 ^ n), adrReactionEulerMat n L D c a₀ ω dt i j) =
        1 - dt * (a₀ + Real.cos ((i.val : ℝ) * (ω * dx))) := by
      rw [tridiag_row_sum_eq hn (adrReactionEulerMat n L D c a₀ ω dt) i fun j hj1 hj2 hj3 ↦ by
        simp [adrReactionEulerMat, adrReactionMat, Ne.symm hj1, hj2,
          show i ≠ j + 1 from fun h ↦ hj3 (by rw [h, add_sub_cancel_right])]]
      simp only [adrReactionEulerMat, adrReactionMat, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, ↓reduceIte, smul_eq_mul,
        hne_succ, hne_pred, hdisj.symm, zero_add]
      rw [← hpred_eq]; simp only [↓reduceIte, dx]; ring
    rw [hrow_eq]
    have hcos := Real.neg_one_le_cos ((i.val : ℝ) * (ω * dx))
    linarith [mul_nonneg hdt (show 0 ≤ a₀ + Real.cos ((i.val : ℝ) * (ω * dx)) by linarith)]
  have hentry_nonneg : ∀ j : Fin (2 ^ n), 0 ≤ adrReactionEulerMat n L D c a₀ ω dt i j := by
    intro j
    by_cases hij : i = j
    · subst hij; exact hdiag_nonneg i
    · simp only [adrReactionEulerMat, adrReactionMat, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, hij, ↓reduceIte, smul_eq_mul, zero_add]
      split_ifs
      · exact hsup_nonneg
      · exact hsub_nonneg
      · exact mul_nonneg hdt (le_refl 0)
  calc
    |(adrReactionEulerMat n L D c a₀ ω dt *ᵥ v) i|
      = |∑ j : Fin (2 ^ n), adrReactionEulerMat n L D c a₀ ω dt i j * v j| := rfl
    _ ≤ ∑ j : Fin (2 ^ n), |adrReactionEulerMat n L D c a₀ ω dt i j * v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (2 ^ n), adrReactionEulerMat n L D c a₀ ω dt i j * |v j| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hentry_nonneg j)]
    _ ≤ ∑ j : Fin (2 ^ n), adrReactionEulerMat n L D c a₀ ω dt i j * M :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM_bound j) (hentry_nonneg j)
    _ = (∑ j : Fin (2 ^ n), adrReactionEulerMat n L D c a₀ ω dt i j) * M :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M :=
      mul_le_mul_of_nonneg_right hrow_le_one (le_trans (abs_nonneg _) (hM_bound i))
    _ = M := one_mul M

end Papers.arxiv_2602_10589
