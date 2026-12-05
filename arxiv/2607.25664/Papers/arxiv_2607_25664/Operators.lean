module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Forouhesh, "Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail", arXiv:2607.25664 (v1, 2026),
https://arxiv.org/abs/2607.25664v1. Original paper copyright (c) 2026 Mohammad Forouhesh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Kernel Families, Context-Modulated Operators, and Finite-Difference Smoothers

Formalization of the parametric supply-chain kernel families, causal context-modulated banded
operators, discrete first- and second-difference smoothness operators, symmetric tridiagonal
normal-equation matrices, and Henrici departure-from-normality bounds for single-event Toeplitz
operators from Mohammad Forouhesh, *Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail* (`arXiv:2607.25664v1`).

## Main declarations

* Supply-chain kernel families: `Papers.arxiv_2607_25664.impulseKernel`,
  `Papers.arxiv_2607_25664.impulseKernel_def`, `Papers.arxiv_2607_25664.impulseKernel_zero`,
  `Papers.arxiv_2607_25664.impulseKernel_succ`, `Papers.arxiv_2607_25664.expDecayKernel`,
  `Papers.arxiv_2607_25664.expDecayKernel_def`, `Papers.arxiv_2607_25664.expDecayKernel_zero`,
  `Papers.arxiv_2607_25664.expDecayKernel_pos`,
  `Papers.arxiv_2607_25664.expDecayKernel_antitone`,
  `Papers.arxiv_2607_25664.doeKernel`, `Papers.arxiv_2607_25664.doeKernel_def`,
  `Papers.arxiv_2607_25664.doeKernel_zero`, `Papers.arxiv_2607_25664.doeKernel_zero_pos`,
  `Papers.arxiv_2607_25664.doeKernel_neg_iff`,
  `Papers.arxiv_2607_25664.tendsto_doeKernel_atTop`.
* Causal shifts and context-modulated banded operators:
  `Papers.arxiv_2607_25664.causalShiftMatrix`, `Papers.arxiv_2607_25664.causalShiftMatrix_def`,
  `Papers.arxiv_2607_25664.causalShiftMatrix_apply`,
  `Papers.arxiv_2607_25664.causalShiftMatrix_zero`,
  `Papers.arxiv_2607_25664.l2_opNorm_causalShiftMatrix_le`,
  `Papers.arxiv_2607_25664.l2_opNorm_diagonal_le_one`,
  `Papers.arxiv_2607_25664.contextModulatedOp`,
  `Papers.arxiv_2607_25664.contextModulatedOp_def`,
  `Papers.arxiv_2607_25664.contextModulatedOp_apply`,
  `Papers.arxiv_2607_25664.contextModulatedOp_sub`,
  `Papers.arxiv_2607_25664.contextModulatedOp_lowerTriangular`,
  `Papers.arxiv_2607_25664.contextModulatedOp_eq_zero_of_lt`,
  `Papers.arxiv_2607_25664.contextModulatedOp_banded`,
  `Papers.arxiv_2607_25664.isUnit_contextModulatedOp`,
  `Papers.arxiv_2607_25664.l2_opNorm_contextModulatedOp_le_l1`,
  `Papers.arxiv_2607_25664.l2_opNorm_contextModulatedOp_le_l2`,
  `Papers.arxiv_2607_25664.colNormSq_contextModulatedOp_le`.
* Finite-difference smoothers and tridiagonal normal equations:
  `Papers.arxiv_2607_25664.firstDiffMatrix`, `Papers.arxiv_2607_25664.firstDiffMatrix_def`,
  `Papers.arxiv_2607_25664.firstDiffMatrix_apply`,
  `Papers.arxiv_2607_25664.firstDiffMatrix_mulVec_apply`,
  `Papers.arxiv_2607_25664.firstDiffMatrix_mulVec_const`,
  `Papers.arxiv_2607_25664.firstDiffMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2607_25664.secondDiffMatrix`, `Papers.arxiv_2607_25664.secondDiffMatrix_def`,
  `Papers.arxiv_2607_25664.secondDiffMatrix_apply`,
  `Papers.arxiv_2607_25664.secondDiffMatrix_mulVec_apply`,
  `Papers.arxiv_2607_25664.secondDiffMatrix_mulVec_affine`,
  `Papers.arxiv_2607_25664.secondDiffMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2607_25664.tridiagNormalMatrix_entries`.
* Henrici departure-from-normality analysis:
  `Papers.arxiv_2607_25664.henriciNumber`, `Papers.arxiv_2607_25664.henriciNumber_def`,
  `Papers.arxiv_2607_25664.henriciNumber_eq_frobenius`,
  `Papers.arxiv_2607_25664.sum_normSq_charpoly_roots_le`,
  `Papers.arxiv_2607_25664.henriciNumber_nonneg`,
  `Papers.arxiv_2607_25664.henriciNumber_eq_of_isLowerTriangular`,
  `Papers.arxiv_2607_25664.henriciNumber_eq_frobenius_of_isLowerTriangular`,
  `Papers.arxiv_2607_25664.henriciNumber_eq_zero_of_isStarNormal`,
  `Papers.arxiv_2607_25664.henriciNumber_eq_zero_of_isHermitian`,
  `Papers.arxiv_2607_25664.singleEventToeplitz`,
  `Papers.arxiv_2607_25664.singleEventToeplitz_def`,
  `Papers.arxiv_2607_25664.singleEventToeplitz_apply`,
  `Papers.arxiv_2607_25664.henriciNumber_singleEventToeplitz_eq`,
  `Papers.arxiv_2607_25664.henriciNumber_singleEventToeplitz_le`,
  `Papers.arxiv_2607_25664.henriciNumber_singleEventToeplitz_lt`,
  `Papers.arxiv_2607_25664.tendsto_henriciNumber_singleEventToeplitz`.

## Source correspondence

* `sections/method.tex` (`\label{tab:kernel_families}`, lines 48–56):
  `impulseKernel`, `expDecayKernel`, `doeKernel`, and their positivity, monotonicity,
  zero-crossing (`doeKernel_neg_iff`), and asymptotic decay (`tendsto_doeKernel_atTop`) lemmas.
* `sections/method.tex` (`\label{eq:operator}`, lines 79–91) and `sections/appendix.tex`
  (lines 216–222, 253, 388–390, 528–531): `causalShiftMatrix`, `contextModulatedOp`,
  lower-triangularity (`contextModulatedOp_lowerTriangular`), bandedness
  (`contextModulatedOp_banded`), invertibility (`isUnit_contextModulatedOp`), spectral-norm bounds
  (`l2_opNorm_contextModulatedOp_le_l1`, `l2_opNorm_contextModulatedOp_le_l2`), and column-norm
  bound (`colNormSq_contextModulatedOp_le`).
* `sections/method.tex` (line 26) and `sections/appendix.tex` (`\label{app:convergence}` lines
  102–111, `\label{app:theory}` line 410): `firstDiffMatrix`, `secondDiffMatrix`, nullspace
  characterizations (`firstDiffMatrix_mulVec_eq_zero_iff`,
  `secondDiffMatrix_mulVec_eq_zero_iff`), and `tridiagNormalMatrix_entries`.
* `sections/appendix.tex` (`\label{app:edmd}`, lines 1327, 1353): `henriciNumber`,
  `henriciNumber_eq_frobenius`, `sum_normSq_charpoly_roots_le`,
  `henriciNumber_eq_of_isLowerTriangular`, `henriciNumber_eq_zero_of_isStarNormal`,
  `henriciNumber_eq_zero_of_isHermitian`, `singleEventToeplitz`,
  `henriciNumber_singleEventToeplitz_eq`, `henriciNumber_singleEventToeplitz_le`,
  `henriciNumber_singleEventToeplitz_lt`, and `tendsto_henriciNumber_singleEventToeplitz`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2607_25664

/-! ### Supply-Chain Kernel Families -/

/-- Instantaneous shock impulse kernel `phi(k) = 1` if `k = 0` and `0` otherwise. -/
def impulseKernel (k : ℕ) : ℝ :=
  if k = 0 then 1 else 0

theorem impulseKernel_def (k : ℕ) :
    impulseKernel k = if k = 0 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem impulseKernel_zero : impulseKernel 0 = 1 := by
  simp [impulseKernel_def]

@[simp, grind =]
theorem impulseKernel_succ (k : ℕ) : impulseKernel (k + 1) = 0 := by
  simp [impulseKernel_def]

/-- Gradual carryover exponential decay kernel `phi(k; tau) = exp(-k / tau)`. -/
noncomputable def expDecayKernel (tau : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) / tau)

theorem expDecayKernel_def (tau : ℝ) (k : ℕ) :
    expDecayKernel tau k = Real.exp (-(k : ℝ) / tau) :=
  rfl

@[simp, grind =]
theorem expDecayKernel_zero (tau : ℝ) : expDecayKernel tau 0 = 1 := by
  simp [expDecayKernel_def]

/-- The exponential decay kernel is strictly positive at every lag. -/
theorem expDecayKernel_pos (tau : ℝ) (k : ℕ) : 0 < expDecayKernel tau k :=
  Real.exp_pos _

/-- For `0 < tau`, the exponential decay kernel is antitone in the lag `k`. -/
theorem expDecayKernel_antitone {tau : ℝ} (htau : 0 < tau) :
    Antitone (expDecayKernel tau) := by
  intro a b hab
  simp only [expDecayKernel_def]
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hab)) htau.le)

/-- Surge-and-vacuum Difference-of-Exponentials (DoE) kernel
`phi(k) = alpha * exp(-k / tau1) - beta * exp(-k / tau2)`. -/
noncomputable def doeKernel (alpha beta tau1 tau2 : ℝ) (k : ℕ) : ℝ :=
  alpha * Real.exp (-(k : ℝ) / tau1) - beta * Real.exp (-(k : ℝ) / tau2)

theorem doeKernel_def (alpha beta tau1 tau2 : ℝ) (k : ℕ) :
    doeKernel alpha beta tau1 tau2 k =
      alpha * Real.exp (-(k : ℝ) / tau1) - beta * Real.exp (-(k : ℝ) / tau2) :=
  rfl

@[simp, grind =]
theorem doeKernel_zero (alpha beta tau1 tau2 : ℝ) :
    doeKernel alpha beta tau1 tau2 0 = alpha - beta := by
  simp [doeKernel_def]

/-- When `beta < alpha`, the DoE kernel has a strictly positive initial surge at `k = 0`. -/
theorem doeKernel_zero_pos {alpha beta tau1 tau2 : ℝ} (h : beta < alpha) :
    0 < doeKernel alpha beta tau1 tau2 0 := by
  rw [doeKernel_zero]
  exact sub_pos.mpr h

/-- For `0 < beta < alpha` and `0 < tau1 < tau2`, the DoE kernel becomes strictly negative
precisely for lags `k > log(alpha / beta) / (1 / tau1 - 1 / tau2)`. -/
theorem doeKernel_neg_iff {alpha beta tau1 tau2 : ℝ}
    (hbeta : 0 < beta) (hba : beta < alpha) (htau1 : 0 < tau1) (htau12 : tau1 < tau2) (k : ℕ) :
    doeKernel alpha beta tau1 tau2 k < 0 ↔
      Real.log (alpha / beta) / (1 / tau1 - 1 / tau2) < (k : ℝ) := by
  have halpha : 0 < alpha := hbeta.trans hba
  have hrate : 0 < 1 / tau1 - 1 / tau2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt htau1 htau12)
  have hexp1 : 0 < Real.exp (-(k : ℝ) / tau1) := Real.exp_pos _
  have h_eq : alpha * Real.exp (-(k : ℝ) / tau1) < beta * Real.exp (-(k : ℝ) / tau2) ↔
      alpha / beta < Real.exp ((k : ℝ) * (1 / tau1 - 1 / tau2)) := by
    rw [div_lt_iff₀ hbeta]
    have hexp : Real.exp ((k : ℝ) * (1 / tau1 - 1 / tau2)) * Real.exp (-(k : ℝ) / tau1) =
        Real.exp (-(k : ℝ) / tau2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      alpha * Real.exp (-(k : ℝ) / tau1) < beta * Real.exp (-(k : ℝ) / tau2) ↔
          alpha * Real.exp (-(k : ℝ) / tau1) <
            beta * (Real.exp ((k : ℝ) * (1 / tau1 - 1 / tau2)) * Real.exp (-(k : ℝ) / tau1)) := by
        rw [hexp]
      _ ↔ alpha * Real.exp (-(k : ℝ) / tau1) <
            (Real.exp ((k : ℝ) * (1 / tau1 - 1 / tau2)) * beta) * Real.exp (-(k : ℝ) / tau1) := by
        ring_nf
      _ ↔ alpha < Real.exp ((k : ℝ) * (1 / tau1 - 1 / tau2)) * beta :=
        mul_lt_mul_iff_left₀ hexp1
  rw [doeKernel_def, sub_neg, div_lt_iff₀ hrate, h_eq,
    Real.log_lt_iff_lt_exp (div_pos halpha hbeta)]

/-- For `0 < tau1` and `0 < tau2`, the DoE kernel decays to `0` as `k → ∞`. -/
theorem tendsto_doeKernel_atTop {alpha beta tau1 tau2 : ℝ}
    (htau1 : 0 < tau1) (htau2 : 0 < tau2) :
    Filter.Tendsto (doeKernel alpha beta tau1 tau2) Filter.atTop (nhds 0) := by
  have h_exp : ∀ {tau : ℝ}, 0 < tau →
      Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) / tau)) Filter.atTop (nhds 0) := by
    intro tau htau
    refine Real.tendsto_exp_atBot.comp ?_
    have h_mul :
        (fun k : ℕ ↦ -(k : ℝ) / tau) = (fun k : ℕ ↦ (k : ℝ) * (-1 / tau)) := by
      ext k
      ring
    rw [h_mul]
    exact Filter.Tendsto.atTop_mul_const_of_neg
      (div_neg_of_neg_of_pos (by norm_num) htau) tendsto_natCast_atTop_atTop
  have h1 := (h_exp htau1).const_mul alpha
  have h2 := (h_exp htau2).const_mul beta
  have hsub := h1.sub h2
  simp only [mul_zero, sub_zero] at hsub
  exact hsub

/-! ### Causal Shift Matrices and Context-Modulated Banded Operators -/

private lemma sum_ite_eq_add {T k : ℕ} (g : Fin T → ℝ) (i : Fin T) :
    (∑ j : Fin T, if (i : ℕ) = (j : ℕ) + k then g j else 0) =
      if k ≤ (i : ℕ) then g ⟨(i : ℕ) - k, by omega⟩ else 0 := by
  split_ifs with h
  · let j0 : Fin T := ⟨(i : ℕ) - k, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have heq : (i : ℕ) = (j0 : ℕ) + k := by
        dsimp [j0]
        omega
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne heq))]
    · intro j _ hj
      have hne : (i : ℕ) ≠ (j : ℕ) + k := by
        intro heq
        apply hj
        ext
        dsimp [j0]
        omega
      simp only [hne, ↓reduceIte]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (i : ℕ) ≠ (j : ℕ) + k :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h) (Nat.le_add_left k (j : ℕ)))
    simp only [hne, ↓reduceIte]

private lemma sum_ite_eq_add' {T k : ℕ} (g : Fin T → ℝ) (j : Fin T) :
    (∑ i : Fin T, if (i : ℕ) = (j : ℕ) + k then g i else 0) =
      if h : (j : ℕ) + k < T then g ⟨(j : ℕ) + k, h⟩ else 0 := by
  split_ifs with h
  · let i0 : Fin T := ⟨(j : ℕ) + k, h⟩
    rw [Finset.sum_eq_single i0]
    · have heq : (i0 : ℕ) = (j : ℕ) + k := rfl
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne heq))]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (j : ℕ) + k := by
        intro heq
        apply hi
        ext
        dsimp [i0]
        omega
      simp only [hne, ↓reduceIte]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hiT : (i : ℕ) < T := i.isLt
    have hne : (i : ℕ) ≠ (j : ℕ) + k := by omega
    simp only [hne, ↓reduceIte]

private lemma sum_range_ite_eq_add (n : ℕ) (g : ℕ → ℝ) (a b : ℕ) :
    (∑ k ∈ Finset.range (n + 1), if a = b + k then g k else 0) =
      if b ≤ a ∧ a - b ≤ n then g (a - b) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (a - b)]
    · have heq : a = b + (a - b) := by omega
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne heq))]
    · intro k _ hk
      have hne : a ≠ b + k := by omega
      simp only [hne, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hne : a ≠ b + k := by omega
    simp only [hne, ↓reduceIte]

/-- Causal shift matrix `S_k` of size `T × T` with `1` on the `k`-th sub-diagonal (`i = j + k`)
and `0` elsewhere. -/
def causalShiftMatrix (T k : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun (i j : Fin T) ↦ if (i : ℕ) = (j : ℕ) + k then 1 else 0

theorem causalShiftMatrix_def (T k : ℕ) :
    causalShiftMatrix T k =
      Matrix.of fun (i j : Fin T) ↦ if (i : ℕ) = (j : ℕ) + k then 1 else 0 :=
  rfl

@[simp, grind =]
theorem causalShiftMatrix_apply (T k : ℕ) (i j : Fin T) :
    causalShiftMatrix T k i j = if (i : ℕ) = (j : ℕ) + k then 1 else 0 :=
  rfl

@[simp]
theorem causalShiftMatrix_zero (T : ℕ) : causalShiftMatrix T 0 = 1 := by
  ext i j
  simp [causalShiftMatrix_apply, Matrix.one_apply, Fin.ext_iff]

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Every causal shift matrix `S_k` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_causalShiftMatrix_le (T k : ℕ) :
    ‖causalShiftMatrix T k‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, causalShiftMatrix_apply]
  have hrow : ∀ i : Fin T,
      (∑ j : Fin T, (if (i : ℕ) = (j : ℕ) + k then (1 : ℝ) else 0) * x j) ^ 2 =
        ∑ j : Fin T, if (i : ℕ) = (j : ℕ) + k then x j ^ 2 else 0 := by
    intro i
    have h1 : (∑ j : Fin T, (if (i : ℕ) = (j : ℕ) + k then (1 : ℝ) else 0) * x j) =
        ∑ j : Fin T, if (i : ℕ) = (j : ℕ) + k then x j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [h1, sum_ite_eq_add x i, sum_ite_eq_add (fun j ↦ x j ^ 2) i]
    split_ifs <;> simp
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sum_ite_eq_add' (fun _ ↦ x j ^ 2) j]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- A diagonal matrix whose diagonal entries all have absolute value at most `1` has Euclidean
operator norm at most `1`. -/
theorem l2_opNorm_diagonal_le_one {T : ℕ} {d : Fin T → ℝ} (hd : ∀ i : Fin T, |d i| ≤ 1) :
    ‖Matrix.diagonal d‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa [Real.norm_eq_abs] using hd i

end L2OperatorNorm

/-- Context-modulated banded operator `∑ m, ∑ k ∈ range (n + 1), phi m k • (S_k * diag (f m))`. -/
def contextModulatedOp {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ) (phi : Fin K → ℕ → ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  ∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), phi m k • (causalShiftMatrix T k * Matrix.diagonal (f m))

theorem contextModulatedOp_def {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ) (phi : Fin K → ℕ → ℝ) :
    contextModulatedOp n f phi =
      ∑ m : Fin K, ∑ k ∈ Finset.range (n + 1),
        phi m k • (causalShiftMatrix T k * Matrix.diagonal (f m)) :=
  rfl

@[simp, grind =]
theorem contextModulatedOp_apply {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) (i j : Fin T) :
    contextModulatedOp n f phi i j =
      if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) ≤ n then
        ∑ m : Fin K, phi m ((i : ℕ) - (j : ℕ)) * f m j
      else 0 := by
  simp only [contextModulatedOp_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, causalShiftMatrix_apply, smul_eq_mul]
  have hinner : ∀ (m : Fin K) (k : ℕ),
      phi m k * ∑ x : Fin T,
        (if (i : ℕ) = (x : ℕ) + k then (1 : ℝ) else 0) * (if x = j then f m x else 0) =
      if (i : ℕ) = (j : ℕ) + k then phi m k * f m j else 0 := by
    intro m k
    have hsum : (∑ x : Fin T,
        (if (i : ℕ) = (x : ℕ) + k then (1 : ℝ) else 0) * (if x = j then f m x else 0)) =
        if (i : ℕ) = (j : ℕ) + k then f m j else 0 := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        split_ifs <;> simp
      · intro x _ hxj
        simp only [hxj, ↓reduceIte, mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum]
    split_ifs <;> simp
  simp_rw [hinner, sum_range_ite_eq_add]
  by_cases h : (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) ≤ n
  · have h1 : (∑ m : Fin K, if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) ≤ n then
        phi m ((i : ℕ) - (j : ℕ)) * f m j else 0) =
        ∑ m : Fin K, phi m ((i : ℕ) - (j : ℕ)) * f m j :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs; rfl
    rw [h1]
    split_ifs
    rfl
  · have h0 : (∑ m : Fin K, if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) ≤ n then
        phi m ((i : ℕ) - (j : ℕ)) * f m j else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by split_ifs; rfl
    rw [h0]
    split_ifs
    rfl

/-- Linearity of `contextModulatedOp` under subtraction of kernel families. -/
theorem contextModulatedOp_sub {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi1 phi2 : Fin K → ℕ → ℝ) :
    contextModulatedOp n f phi1 - contextModulatedOp n f phi2 =
      contextModulatedOp n f (fun m k ↦ phi1 m k - phi2 m k) := by
  ext i j
  simp only [Matrix.sub_apply, contextModulatedOp_apply]
  split_ifs
  · simp [sub_mul, Finset.sum_sub_distrib]
  · simp

/-- Entries of `contextModulatedOp n f phi` strictly above the main diagonal (`i < j`) vanish. -/
theorem contextModulatedOp_eq_zero_of_lt {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) {i j : Fin T} (hij : (i : ℕ) < (j : ℕ)) :
    contextModulatedOp n f phi i j = 0 := by
  simp [contextModulatedOp_apply, Nat.not_le_of_lt hij]

/-- `contextModulatedOp n f phi` is lower triangular (`Matrix.IsLowerTriangular`, i.e.,
`Matrix.BlockTriangular OrderDual.toDual`). -/
theorem contextModulatedOp_lowerTriangular {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) :
    (contextModulatedOp n f phi).IsLowerTriangular := by
  intro i j hij
  exact contextModulatedOp_eq_zero_of_lt n f phi hij

/-- Entries of `contextModulatedOp n f phi` beyond bandwidth `n` (`n < i - j`) vanish. -/
theorem contextModulatedOp_banded {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) {i j : Fin T} (h : n < (i : ℕ) - (j : ℕ)) :
    contextModulatedOp n f phi i j = 0 := by
  simp [contextModulatedOp_apply, Nat.not_le_of_lt h]

/-- If the diagonal entries `∑ m, phi m 0 * f m i` are everywhere nonzero, then
`contextModulatedOp n f phi` is an invertible matrix. -/
theorem isUnit_contextModulatedOp {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) (h : ∀ i : Fin T, (∑ m : Fin K, phi m 0 * f m i) ≠ 0) :
    IsUnit (contextModulatedOp n f phi) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isLowerTriangular _ (contextModulatedOp_lowerTriangular n f phi)]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  simpa [contextModulatedOp_apply] using h i

section L2OperatorNormOp

open scoped Matrix.Norms.L2Operator

/-- Spectral norm bound `‖A‖ ≤ ∑ m, ∑ k ≤ n, |phi m k|` when feature values lie in `[0, 1]`. -/
theorem l2_opNorm_contextModulatedOp_le_l1 {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) (hf : ∀ m i, f m i ∈ Set.Icc (0 : ℝ) 1) :
    ‖contextModulatedOp n f phi‖ ≤ ∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phi m k| := by
  rw [contextModulatedOp_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hmul : ‖causalShiftMatrix T k * Matrix.diagonal (f m)‖ ≤ 1 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hs : ‖causalShiftMatrix T k‖ ≤ 1 := l2_opNorm_causalShiftMatrix_le T k
    have hd : ‖Matrix.diagonal (f m)‖ ≤ 1 :=
      l2_opNorm_diagonal_le_one fun i ↦ abs_le.mpr ⟨by linarith [(hf m i).1], (hf m i).2⟩
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa using hd)
  exact mul_le_of_le_one_right (abs_nonneg _) hmul

/-- Spectral norm bound `‖A‖ ≤ √(K * (n + 1)) * √(∑ m, ∑ k ≤ n, phi m k ^ 2)` when feature
values lie in `[0, 1]`. -/
theorem l2_opNorm_contextModulatedOp_le_l2 {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) (hf : ∀ m i, f m i ∈ Set.Icc (0 : ℝ) 1) :
    ‖contextModulatedOp n f phi‖ ≤
      √((K * (n + 1) : ℕ) : ℝ) * √(∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), phi m k ^ 2) := by
  refine (l2_opNorm_contextModulatedOp_le_l1 n f phi hf).trans ?_
  let s : Finset (Fin K × ℕ) := Finset.univ ×ˢ Finset.range (n + 1)
  have hcard : (∑ _p ∈ s, (1 : ℝ) ^ 2) = ((K * (n + 1) : ℕ) : ℝ) := by
    simp [s, Finset.card_product, Finset.card_range]
  have hsum_abs :
      (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phi m k|) =
        ∑ p ∈ s, (1 : ℝ) * |phi p.1 p.2| := by
    simp [s, Finset.sum_product]
  have hsum_sq :
      (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), phi m k ^ 2) =
        ∑ p ∈ s, |phi p.1 p.2| ^ 2 := by
    simp [s, Finset.sum_product, sq_abs]
  rw [hsum_abs, hsum_sq, ← hcard]
  exact Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) (fun p ↦ |phi p.1 p.2|)

end L2OperatorNormOp

/-- Column `ℓ₂` norm bound: if `∑ m, f m j ^ 2 ≤ 1` for every day `j`, then every column of
`contextModulatedOp n f phi` has squared `ℓ₂` norm at most `∑ m, ∑ k ≤ n, phi m k ^ 2`. -/
theorem colNormSq_contextModulatedOp_le {K T : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ)
    (phi : Fin K → ℕ → ℝ) (hf : ∀ j : Fin T, ∑ m : Fin K, f m j ^ 2 ≤ 1) (j : Fin T) :
    ∑ i : Fin T, contextModulatedOp n f phi i j ^ 2 ≤
      ∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), phi m k ^ 2 := by
  have hentry : ∀ i : Fin T,
      contextModulatedOp n f phi i j ^ 2 ≤
        ∑ k ∈ Finset.range (n + 1),
          if (i : ℕ) = (j : ℕ) + k then ∑ m : Fin K, phi m k ^ 2 else 0 := by
    intro i
    rw [contextModulatedOp_apply, sum_range_ite_eq_add]
    split_ifs with h
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun m ↦ phi m ((i : ℕ) - (j : ℕ))) (fun m ↦ f m j)
      have hphi_nn : 0 ≤ ∑ m : Fin K, phi m ((i : ℕ) - (j : ℕ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_of_le_one_right hphi_nn (hf j))
    · simp
  refine (Finset.sum_le_sum fun i _ ↦ hentry i).trans ?_
  rw [Finset.sum_comm]
  have hcol :
      (∑ k ∈ Finset.range (n + 1),
        ∑ i : Fin T, if (i : ℕ) = (j : ℕ) + k then ∑ m : Fin K, phi m k ^ 2 else 0) ≤
      ∑ k ∈ Finset.range (n + 1), ∑ m : Fin K, phi m k ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [sum_ite_eq_add' (fun _ ↦ ∑ m : Fin K, phi m k ^ 2) j]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine hcol.trans_eq ?_
  exact Finset.sum_comm

/-! ### Finite-Difference Smoothers and Tridiagonal Normal Equations -/

/-- Discrete first-difference matrix `L₁ ∈ ℝ^{(T-1) × T}` with `(L₁ x)_i = x_{i+1} - x_i`. -/
def firstDiffMatrix (T : ℕ) : Matrix (Fin (T - 1)) (Fin T) ℝ :=
  Matrix.of fun (i : Fin (T - 1)) (j : Fin T) ↦
    if (j : ℕ) = (i : ℕ) + 1 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0

theorem firstDiffMatrix_def (T : ℕ) :
    firstDiffMatrix T =
      Matrix.of fun (i : Fin (T - 1)) (j : Fin T) ↦
        if (j : ℕ) = (i : ℕ) + 1 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0 :=
  rfl

@[simp, grind =]
theorem firstDiffMatrix_apply (T : ℕ) (i : Fin (T - 1)) (j : Fin T) :
    firstDiffMatrix T i j =
      if (j : ℕ) = (i : ℕ) + 1 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0 :=
  rfl

/-- Action of `firstDiffMatrix T` on a vector `x : Fin T → ℝ`. -/
theorem firstDiffMatrix_mulVec_apply (T : ℕ) (x : Fin T → ℝ) (i : Fin (T - 1)) :
    (firstDiffMatrix T *ᵥ x) i = x ⟨(i : ℕ) + 1, by omega⟩ - x ⟨(i : ℕ), by omega⟩ := by
  let j1 : Fin T := ⟨(i : ℕ) + 1, by omega⟩
  let j0 : Fin T := ⟨(i : ℕ), by omega⟩
  have hj10 : j0 ≠ j1 := by
    intro h
    have : (j0 : ℕ) = (j1 : ℕ) := congrArg Fin.val h
    simp [j0, j1] at this
  simp only [Matrix.mulVec, dotProduct, firstDiffMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj10, Finset.mem_univ j0⟩)]
  have hrest :
      (∑ j ∈ (Finset.univ.erase j1).erase j0,
        (if (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else
          if (j : ℕ) = (i : ℕ) then -1 else 0) * x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have hne1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have hne0 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj.1 (Fin.ext h)
    simp only [hne1, ↓reduceIte, hne0, zero_mul]
  have hi_ne : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [hrest, add_zero]
  dsimp only [j1, j0]
  simp only [↓reduceIte, hi_ne]
  ring

/-- Constant vectors lie in the nullspace of `firstDiffMatrix T`. -/
theorem firstDiffMatrix_mulVec_const (T : ℕ) (c : ℝ) :
    firstDiffMatrix T *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp [firstDiffMatrix_mulVec_apply]

/-- For `1 ≤ T`, `firstDiffMatrix T *ᵥ x = 0` if and only if `x` is constant. -/
theorem firstDiffMatrix_mulVec_eq_zero_iff {T : ℕ} (hT : 1 ≤ T) (x : Fin T → ℝ) :
    firstDiffMatrix T *ᵥ x = 0 ↔ ∀ i j : Fin T, x i = x j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hconst : ∀ k : ℕ, ∀ hk : k < T, x ⟨k, hk⟩ = x ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        have hrow := congr_fun h ⟨k, by omega⟩
        rw [Pi.zero_apply, firstDiffMatrix_mulVec_apply, sub_eq_zero] at hrow
        exact hrow.trans (ih (by omega))
    exact (hconst i.1 i.2).trans (hconst j.1 j.2).symm
  · ext i
    simp [firstDiffMatrix_mulVec_apply, h ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ), by omega⟩]

/-- Discrete second-difference matrix `L₂ ∈ ℝ^{(T-2) × T}` with
`(L₂ x)_i = x_{i+2} - 2 x_{i+1} + x_i`. -/
def secondDiffMatrix (T : ℕ) : Matrix (Fin (T - 2)) (Fin T) ℝ :=
  Matrix.of fun (i : Fin (T - 2)) (j : Fin T) ↦
    if (j : ℕ) = (i : ℕ) + 2 then 1
    else if (j : ℕ) = (i : ℕ) + 1 then -2
    else if (j : ℕ) = (i : ℕ) then 1
    else 0

theorem secondDiffMatrix_def (T : ℕ) :
    secondDiffMatrix T =
      Matrix.of fun (i : Fin (T - 2)) (j : Fin T) ↦
        if (j : ℕ) = (i : ℕ) + 2 then 1
        else if (j : ℕ) = (i : ℕ) + 1 then -2
        else if (j : ℕ) = (i : ℕ) then 1
        else 0 :=
  rfl

@[simp, grind =]
theorem secondDiffMatrix_apply (T : ℕ) (i : Fin (T - 2)) (j : Fin T) :
    secondDiffMatrix T i j =
      if (j : ℕ) = (i : ℕ) + 2 then 1
      else if (j : ℕ) = (i : ℕ) + 1 then -2
      else if (j : ℕ) = (i : ℕ) then 1
      else 0 :=
  rfl

/-- Action of `secondDiffMatrix T` on a vector `x : Fin T → ℝ`. -/
theorem secondDiffMatrix_mulVec_apply (T : ℕ) (x : Fin T → ℝ) (i : Fin (T - 2)) :
    (secondDiffMatrix T *ᵥ x) i =
      x ⟨(i : ℕ) + 2, by omega⟩ - 2 * x ⟨(i : ℕ) + 1, by omega⟩ + x ⟨(i : ℕ), by omega⟩ := by
  let j2 : Fin T := ⟨(i : ℕ) + 2, by omega⟩
  let j1 : Fin T := ⟨(i : ℕ) + 1, by omega⟩
  let j0 : Fin T := ⟨(i : ℕ), by omega⟩
  have hj12 : j1 ≠ j2 := by
    intro h
    have : (j1 : ℕ) = (j2 : ℕ) := congrArg Fin.val h
    simp [j1, j2] at this
  have hj02 : j0 ≠ j2 := by
    intro h
    have : (j0 : ℕ) = (j2 : ℕ) := congrArg Fin.val h
    simp [j0, j2] at this
  have hj01 : j0 ≠ j1 := by
    intro h
    have : (j0 : ℕ) = (j1 : ℕ) := congrArg Fin.val h
    simp [j0, j1] at this
  simp only [Matrix.mulVec, dotProduct, secondDiffMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j2)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12, Finset.mem_univ j1⟩)]
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hj01, Finset.mem_erase.mpr ⟨hj02, Finset.mem_univ j0⟩⟩)]
  have hrest :
      (∑ j ∈ ((Finset.univ.erase j2).erase j1).erase j0,
        (if (j : ℕ) = (i : ℕ) + 2 then (1 : ℝ) else
          if (j : ℕ) = (i : ℕ) + 1 then -2 else
          if (j : ℕ) = (i : ℕ) then 1 else 0) * x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
    have hne2 : (j : ℕ) ≠ (i : ℕ) + 2 := fun h ↦ hj.2.2.1 (Fin.ext h)
    have hne1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have hne0 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj.1 (Fin.ext h)
    simp only [hne2, ↓reduceIte, hne1, hne0, zero_mul]
  have hi12 : (i : ℕ) + 1 ≠ (i : ℕ) + 2 := by omega
  have hi02 : (i : ℕ) ≠ (i : ℕ) + 2 := by omega
  have hi01 : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
  rw [hrest, add_zero]
  dsimp only [j2, j1, j0]
  simp only [↓reduceIte, hi12, hi02, hi01]
  ring

/-- Affine vectors `i ↦ a + b * i` lie in the nullspace of `secondDiffMatrix T`. -/
theorem secondDiffMatrix_mulVec_affine (T : ℕ) (a b : ℝ) :
    secondDiffMatrix T *ᵥ (fun i : Fin T ↦ a + b * (i : ℝ)) = 0 := by
  ext i
  rw [Pi.zero_apply, secondDiffMatrix_mulVec_apply]
  push_cast
  ring

/-- For `2 ≤ T`, `secondDiffMatrix T *ᵥ x = 0` if and only if `x` is affine (`x i = a + b * i`),
so the nullspace of `secondDiffMatrix T` is two-dimensional. -/
theorem secondDiffMatrix_mulVec_eq_zero_iff {T : ℕ} (hT : 2 ≤ T) (x : Fin T → ℝ) :
    secondDiffMatrix T *ᵥ x = 0 ↔ ∃ a b : ℝ, ∀ i : Fin T, x i = a + b * (i : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · let a : ℝ := x ⟨0, by omega⟩
    let b : ℝ := x ⟨1, by omega⟩ - x ⟨0, by omega⟩
    refine ⟨a, b, fun i ↦ ?_⟩
    have haff : ∀ k : ℕ, ∀ hk : k < T, x ⟨k, hk⟩ = a + b * (k : ℝ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rcases k with _ | _ | k
        · simp [a]
        · simp [a, b]
        · have hrow := congr_fun h ⟨k, by omega⟩
          rw [Pi.zero_apply, secondDiffMatrix_mulVec_apply] at hrow
          have hk1 : x ⟨k + 1, by omega⟩ = a + b * ((k + 1 : ℕ) : ℝ) := ih (k + 1) (by omega) _
          have hk0 : x ⟨k, by omega⟩ = a + b * (k : ℝ) := ih k (by omega) _
          have hk2 : x ⟨k + 2, hk⟩ = 2 * x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ := by linarith
          rw [hk2, hk1, hk0]
          push_cast
          ring
    exact haff i.1 i.2
  · have hx : x = fun i : Fin T ↦ a + b * (i : ℝ) := funext hab
    rw [hx, secondDiffMatrix_mulVec_affine]

private lemma firstDiff_gram_entry {T : ℕ} (i j : Fin T) :
    ((firstDiffMatrix T)ᵀ * firstDiffMatrix T) i j =
      ∑ r : Fin (T - 1), firstDiffMatrix T r i * firstDiffMatrix T r j := by
  simp [Matrix.mul_apply]

/-- Explicit entries of the symmetric tridiagonal normal-equation matrix
`M = diag(w) + lam • (L₁ᵀ * L₁)` arising in IRLS Huber-smoothed detrending. -/
theorem tridiagNormalMatrix_entries {T : ℕ} (hT : 2 ≤ T) (w : Fin T → ℝ) (lam : ℝ) :
    (let M : Matrix (Fin T) (Fin T) ℝ :=
        Matrix.diagonal w + lam • ((firstDiffMatrix T)ᵀ * firstDiffMatrix T);
      M ⟨0, by omega⟩ ⟨0, by omega⟩ = w ⟨0, by omega⟩ + lam ∧
      (∀ i : Fin T, 0 < (i : ℕ) → (i : ℕ) + 1 < T → M i i = w i + 2 * lam) ∧
      M ⟨T - 1, by omega⟩ ⟨T - 1, by omega⟩ = w ⟨T - 1, by omega⟩ + lam ∧
      (∀ i j : Fin T, (j : ℕ) = (i : ℕ) + 1 → M i j = -lam ∧ M j i = -lam) ∧
      (∀ i j : Fin T, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → M i j = 0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      firstDiff_gram_entry]
    let r0 : Fin (T - 1) := ⟨0, by omega⟩
    have hsum :
        (∑ r : Fin (T - 1),
          firstDiffMatrix T r ⟨0, by omega⟩ * firstDiffMatrix T r ⟨0, by omega⟩) = 1 := by
      rw [Finset.sum_eq_single r0]
      · simp [r0, firstDiffMatrix_apply]
      · intro r _ hr
        have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
        simp [firstDiffMatrix_apply, Nat.ne_of_gt (Nat.succ_pos _), hr0.symm]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r0))
    rw [hsum, mul_one]
  · intro i hi0 hiT
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      firstDiff_gram_entry]
    let r1 : Fin (T - 1) := ⟨(i : ℕ) - 1, by omega⟩
    let r2 : Fin (T - 1) := ⟨(i : ℕ), by omega⟩
    have hr12 : r1 ≠ r2 := by
      intro h
      have : (r1 : ℕ) = (r2 : ℕ) := congrArg Fin.val h
      simp [r1, r2] at this
      omega
    have hsum : (∑ r : Fin (T - 1), firstDiffMatrix T r i * firstDiffMatrix T r i) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩)]
      have hrest :
          (∑ r ∈ (Finset.univ.erase r1).erase r2,
            firstDiffMatrix T r i * firstDiffMatrix T r i) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hr
        have hne1 : (i : ℕ) ≠ (r : ℕ) + 1 := fun h ↦ hr.2.1 (Fin.ext (by dsimp [r1]; omega))
        have hne2 : (i : ℕ) ≠ (r : ℕ) := fun h ↦ hr.1 (Fin.ext h.symm)
        simp [firstDiffMatrix_apply, hne1, hne2]
      have hr1_val : firstDiffMatrix T r1 i = 1 := by
        simp only [firstDiffMatrix_apply]
        dsimp [r1]
        split_ifs <;> first | rfl | omega
      have hr2_val : firstDiffMatrix T r2 i = -1 := by
        simp only [firstDiffMatrix_apply]
        dsimp [r2]
        split_ifs <;> first | rfl | omega
      rw [hrest, add_zero, hr1_val, hr2_val]
      ring
    rw [hsum]
    ring
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      firstDiff_gram_entry]
    let rlast : Fin (T - 1) := ⟨T - 2, by omega⟩
    have hsum :
        (∑ r : Fin (T - 1),
          firstDiffMatrix T r ⟨T - 1, by omega⟩ * firstDiffMatrix T r ⟨T - 1, by omega⟩) = 1 := by
      rw [Finset.sum_eq_single rlast]
      · have h1 : T - 1 = (rlast : ℕ) + 1 := by
          dsimp [rlast]
          omega
        simp only [firstDiffMatrix_apply, h1, ↓reduceIte, mul_one]
      · intro r _ hr
        have hne1 : T - 1 ≠ (r : ℕ) + 1 := fun h ↦ hr (Fin.ext (by dsimp [rlast]; omega))
        have hne2 : T - 1 ≠ (r : ℕ) := by omega
        simp [firstDiffMatrix_apply, hne1, hne2]
      · intro hr
        exact False.elim (hr (Finset.mem_univ rlast))
    rw [hsum, mul_one]
  · intro i j hij
    have hij_ne : i ≠ j := fun h ↦ by omega
    have hji_ne : j ≠ i := hij_ne.symm
    let r0 : Fin (T - 1) := ⟨(i : ℕ), by omega⟩
    have hsum_ij : (∑ r : Fin (T - 1), firstDiffMatrix T r i * firstDiffMatrix T r j) = -1 := by
      rw [Finset.sum_eq_single r0]
      · have hri : firstDiffMatrix T r0 i = -1 := by
          simp only [firstDiffMatrix_apply]
          dsimp [r0]
          split_ifs <;> first | rfl | omega
        have hrj : firstDiffMatrix T r0 j = 1 := by
          simp only [firstDiffMatrix_apply]
          dsimp [r0]
          split_ifs
          rfl
        rw [hri, hrj, neg_one_mul]
      · intro r _ hr
        have hne : (r : ℕ) ≠ (i : ℕ) := fun h ↦ hr (Fin.ext h)
        by_cases hi1 : (i : ℕ) = (r : ℕ) + 1
        · have hj1 : (j : ℕ) ≠ (r : ℕ) + 1 := by omega
          have hj2 : (j : ℕ) ≠ (r : ℕ) := by omega
          simp [firstDiffMatrix_apply, hj1, hj2]
        · simp [firstDiffMatrix_apply, hi1, hne.symm]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r0))
    have hsum_ji : (∑ r : Fin (T - 1), firstDiffMatrix T r j * firstDiffMatrix T r i) = -1 := by
      rw [← hsum_ij]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij_ne,
      Matrix.diagonal_apply_ne _ hji_ne, Matrix.smul_apply, smul_eq_mul, firstDiff_gram_entry,
      zero_add, hsum_ij, hsum_ji, mul_neg, mul_one, and_self]
  · intro i j hfar
    have hij_ne : i ≠ j := fun h ↦ by omega
    have hsum : (∑ r : Fin (T - 1), firstDiffMatrix T r i * firstDiffMatrix T r j) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hi1 : (i : ℕ) = (r : ℕ) + 1
      · have hj1 : (j : ℕ) ≠ (r : ℕ) + 1 := by omega
        have hj2 : (j : ℕ) ≠ (r : ℕ) := by omega
        simp [firstDiffMatrix_apply, hj1, hj2]
      · by_cases hi2 : (i : ℕ) = (r : ℕ)
        · have hj1 : (j : ℕ) ≠ (r : ℕ) + 1 := by omega
          have hj2 : (j : ℕ) ≠ (r : ℕ) := by omega
          simp [firstDiffMatrix_apply, hj1, hj2]
        · simp [firstDiffMatrix_apply, hi1, hi2]
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij_ne, Matrix.smul_apply, smul_eq_mul,
      firstDiff_gram_entry, hsum, mul_zero, add_zero]

/-! ### Henrici Departure-from-Normality Number -/

section SchurHelpers

open scoped InnerProductSpace

private lemma exists_orthonormalBasis_upperTriangular :
    ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = k →
      ∀ (f : E →ₗ[ℂ] E),
      ∃ (b : OrthonormalBasis (Fin k) ℂ E),
        ∀ i j : Fin k, j < i → ⟪b i, f (b j)⟫_ℂ = 0 := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ hdim f
    have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    refine ⟨OrthonormalBasis.mk (v := fun i : Fin 0 ↦ Fin.elim0 i) ?_ ?_, fun i ↦ Fin.elim0 i⟩
    · rw [orthonormal_iff_ite]
      intro i
      exact Fin.elim0 i
    · intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
  | succ k ih =>
    intro E _ _ _ hdim f
    have hpos : 0 < Module.finrank ℂ E := by omega
    have : Nontrivial E := Module.finrank_pos_iff.mp hpos
    let g : E →ₗ[ℂ] E := LinearMap.adjoint f
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue g
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_genEigenspace_one] at hv_eig
    let u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
    have hu_eig : g u = μ • u := by
      dsimp only [u]
      rw [map_smul, hv_eig, smul_comm]
    let S : Submodule ℂ E := (ℂ ∙ u)ᗮ
    have hS_inv : ∀ w ∈ S, f w ∈ S := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
      rw [← LinearMap.adjoint_inner_right f w u]
      change ⟪w, g u⟫_ℂ = 0
      rw [hu_eig, inner_smul_right, hw, mul_zero]
    have hS_dim : Module.finrank ℂ S = k := by
      have hadd : Module.finrank ℂ (ℂ ∙ u) + Module.finrank ℂ S = Module.finrank ℂ E :=
        Submodule.finrank_add_finrank_orthogonal (ℂ ∙ u)
      have hline : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton hu_ne
      omega
    obtain ⟨bS, hbS⟩ := ih hS_dim (f.restrict hS_inv)
    let vFam : Fin (k + 1) → E := Fin.snoc (fun j : Fin k ↦ (bS j : E)) u
    have hvFam_ortho : Orthonormal ℂ vFam := by
      rw [orthonormal_iff_ite]
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          simp only [vFam, Fin.snoc_last, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu_norm,
            Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
        | cast j =>
          simp only [vFam, Fin.snoc_last, Fin.snoc_castSucc,
            (Fin.castSucc_lt_last j).ne', ↓reduceIte]
          exact inner_eq_zero_symm.mp
            (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bS j).2)
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [vFam, Fin.snoc_castSucc, Fin.snoc_last,
            (Fin.castSucc_lt_last i).ne, ↓reduceIte]
          exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bS i).2)
        | cast j =>
          simp only [vFam, Fin.snoc_castSucc, Fin.castSucc_inj]
          change ⟪bS i, bS j⟫_ℂ = _
          exact orthonormal_iff_ite.mp bS.orthonormal i j
    have hvFam_span : ⊤ ≤ Submodule.span ℂ (Set.range vFam) := by
      have hli : LinearIndependent ℂ vFam := hvFam_ortho.linearIndependent
      have hcard : Fintype.card (Fin (k + 1)) = Module.finrank ℂ E := by simp [hdim]
      simpa using (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq.ge
    let b : OrthonormalBasis (Fin (k + 1)) ℂ E := OrthonormalBasis.mk hvFam_ortho hvFam_span
    refine ⟨b, fun i j hji ↦ ?_⟩
    simp only [b, OrthonormalBasis.coe_mk]
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hji.ne
      simp only [vFam, Fin.snoc_last, Fin.snoc_castSucc]
      exact inner_eq_zero_symm.mp
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hS_inv _ (bS j).2))
    | cast i =>
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (lt_trans hji (Fin.castSucc_lt_last i)).ne
      simp only [vFam, Fin.snoc_castSucc]
      rw [Fin.castSucc_lt_castSucc_iff] at hji
      exact hbS i j hji

private lemma exists_schur_decomposition {T : ℕ} (B : Matrix (Fin T) (Fin T) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin T) ℂ) (R : Matrix (Fin T) (Fin T) ℂ),
      R.IsUpperTriangular ∧
      B = (U : Matrix (Fin T) (Fin T) ℂ) * R * star (U : Matrix (Fin T) (Fin T) ℂ) := by
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin T)) = T := finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_upperTriangular T hdim (Matrix.toEuclideanLin B)
  let U : Matrix.unitaryGroup (Fin T) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin T) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin T) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  set U0 : Matrix (Fin T) (Fin T) ℂ := ↑U
  let R : Matrix (Fin T) (Fin T) ℂ := star U0 * B * U0
  have hU_apply : ∀ p q : Fin T, U0 p q = (b q).ofLp p := fun _ _ ↦ rfl
  refine ⟨U, R, fun i j hji ↦ ?_, ?_⟩
  · have hRij : R i j = ⟪b i, Matrix.toEuclideanLin B (b j)⟫_ℂ := by
      simp only [R, Matrix.mul_apply, Matrix.star_apply, hU_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
        Matrix.mulVec, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change star ((b i).ofLp k) * B k l * (b j).ofLp l =
        B k l * (b j).ofLp l * star ((b i).ofLp k)
      ring
    rw [hRij]
    exact hb i j hji
  · have h2 : U0 * star U0 = 1 := Unitary.coe_mul_star_self U
    dsimp only [R]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]

private lemma trace_star_mul_self_eq_sum_normSq {T : ℕ} (M : Matrix (Fin T) (Fin T) ℂ) :
    (star M * M).trace = ((∑ i : Fin T, ∑ j : Fin T, Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.ofReal_sum, Complex.star_def]
  simp_rw [mul_comm (starRingEnd ℂ _) _, Complex.mul_conj]
  rw [Finset.sum_comm]

private lemma sum_normSq_unitary_conj {T : ℕ}
    (U : Matrix.unitaryGroup (Fin T) ℂ) (R : Matrix (Fin T) (Fin T) ℂ) :
    (∑ i : Fin T, ∑ j : Fin T,
      Complex.normSq (((U : Matrix (Fin T) (Fin T) ℂ) * R *
        star (U : Matrix (Fin T) (Fin T) ℂ)) i j)) =
      ∑ i : Fin T, ∑ j : Fin T, Complex.normSq (R i j) := by
  set U0 : Matrix (Fin T) (Fin T) ℂ := ↑U
  have h1 : star U0 * U0 = 1 := Unitary.coe_star_mul_self U
  have htrace :
      (star (U0 * R * star U0) * (U0 * R * star U0)).trace = (star R * R).trace := by
    have hconj : star (U0 * R * star U0) = U0 * star R * star U0 := by
      simp [Matrix.mul_assoc]
    rw [hconj]
    calc
      ((U0 * star R * star U0) * (U0 * R * star U0)).trace
        = (U0 * (star R * (star U0 * U0) * R) * star U0).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U0 * (star R * R) * star U0).trace := by rw [h1, Matrix.mul_one]
      _ = ((star R * R) * (star U0 * U0)).trace := by
            rw [Matrix.mul_assoc U0, Matrix.trace_mul_comm, Matrix.mul_assoc (star R * R)]
      _ = (star R * R).trace := by rw [h1, Matrix.mul_one]
  rw [trace_star_mul_self_eq_sum_normSq, trace_star_mul_self_eq_sum_normSq] at htrace
  exact Complex.ofReal_injective htrace

private lemma sum_normSq_charpoly_roots_unitary_conj {T : ℕ}
    (U : Matrix.unitaryGroup (Fin T) ℂ) (R : Matrix (Fin T) (Fin T) ℂ)
    (hR : R.IsUpperTriangular) :
    ((((U : Matrix (Fin T) (Fin T) ℂ) * R *
        star (U : Matrix (Fin T) (Fin T) ℂ)).charpoly.roots).map
      fun z : ℂ ↦ Complex.normSq z).sum = ∑ i : Fin T, Complex.normSq (R i i) := by
  set U0 : Matrix (Fin T) (Fin T) ℂ := ↑U
  have h1 : star U0 * U0 = 1 := Unitary.coe_star_mul_self U
  have hcp : (U0 * R * star U0).charpoly = R.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [hcp, Matrix.charpoly_of_isUpperTriangular R hR, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C, List.sum_ofFn]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma eq_zero_of_isUpperTriangular_of_star_mul_self {T : ℕ}
    (R : Matrix (Fin T) (Fin T) ℂ) (hR : R.IsUpperTriangular) (hN : star R * R = R * star R) :
    ∀ i j : Fin T, i ≠ j → R i j = 0 := by
  have h_above : ∀ (k : ℕ) (i : Fin T), (i : ℕ) = k → ∀ j : Fin T, i < j → R i j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hik j hij
      have hdiag : (R * star R) i i = (star R * R) i i := congr_fun (congr_fun hN.symm i) i
      have hL : (R * star R) i i = ((∑ q : Fin T, Complex.normSq (R i q) : ℝ) : ℂ) := by
        simp only [Matrix.mul_apply, Matrix.star_apply, Complex.ofReal_sum, Complex.star_def,
          Complex.mul_conj]
      have hR_sum : (star R * R) i i = ((Complex.normSq (R i i) : ℝ) : ℂ) := by
        have hterm : ∀ m : Fin T, m ≠ i → Complex.normSq (R m i) = 0 := by
          intro m hmi
          rcases lt_or_gt_of_ne hmi with hlt | hgt
          · rw [ih (m : ℕ) (by omega) m rfl i hlt, Complex.normSq_zero]
          · rw [hR hgt, Complex.normSq_zero]
        have hsum_eq : (∑ m : Fin T, Complex.normSq (R m i)) = Complex.normSq (R i i) :=
          Finset.sum_eq_single i (fun m _ hmi ↦ hterm m hmi)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)
        simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
        simp_rw [mul_comm (starRingEnd ℂ _) _, Complex.mul_conj]
        rw [← Complex.ofReal_sum, hsum_eq]
      rw [hL, hR_sum] at hdiag
      have hsum_real : (∑ q : Fin T, Complex.normSq (R i q)) = Complex.normSq (R i i) :=
        Complex.ofReal_injective hdiag
      have hsplit : Complex.normSq (R i i) +
          ∑ q ∈ Finset.univ.erase i, Complex.normSq (R i q) = Complex.normSq (R i i) := by
        rw [Finset.add_sum_erase Finset.univ (fun q ↦ Complex.normSq (R i q)) (Finset.mem_univ i)]
        exact hsum_real
      have herase_zero : ∑ q ∈ Finset.univ.erase i, Complex.normSq (R i q) = 0 := by linarith
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
      have hj_le : Complex.normSq (R i j) ≤ 0 := by
        rw [← herase_zero]
        exact Finset.single_le_sum (fun q _ ↦ Complex.normSq_nonneg (R i q)) hj_mem
      exact Complex.normSq_eq_zero.mp (le_antisymm hj_le (Complex.normSq_nonneg (R i j)))
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h_above (i : ℕ) i rfl j hlt
  · exact hR hgt

end SchurHelpers

/-- Henrici departure-from-normality number
`H(A) = √(‖A‖_F^2 - ∑ i, |λ_i|^2) / ‖A‖_F` for a real square matrix `A`, where `λ_i` are the
complex eigenvalues of `A` (roots of `(A.map Complex.ofReal).charpoly`). -/
noncomputable def henriciNumber {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  √((∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) -
      ((A.map Complex.ofReal).charpoly.roots.map
        fun z : ℂ ↦ Complex.normSq z).sum) /
    √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2)

theorem henriciNumber_def {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    henriciNumber A =
      √((∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) -
          ((A.map Complex.ofReal).charpoly.roots.map
            fun z : ℂ ↦ Complex.normSq z).sum) /
        √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) :=
  rfl

/-- Schur's inequality: the sum of squared moduli of the complex eigenvalues of `A` is bounded
above by the squared Frobenius norm `∑ i, ∑ j, A i j ^ 2`. -/
theorem sum_normSq_charpoly_roots_le {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    ((A.map Complex.ofReal).charpoly.roots.map fun z : ℂ ↦ Complex.normSq z).sum ≤
      ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2 := by
  let B : Matrix (Fin T) (Fin T) ℂ := A.map Complex.ofReal
  obtain ⟨U, R, hR, hB⟩ := exists_schur_decomposition B
  have hB_frob : (∑ i : Fin T, ∑ j : Fin T, Complex.normSq (B i j)) =
      ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2 := by
    simp only [B, Matrix.map_apply, Complex.normSq_ofReal, sq]
  change ((B.charpoly.roots.map fun z : ℂ ↦ Complex.normSq z).sum) ≤
      ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2
  rw [← hB_frob, hB, sum_normSq_unitary_conj, sum_normSq_charpoly_roots_unitary_conj U R hR]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (R i j)) (Finset.mem_univ i)

/-- The Henrici departure-from-normality number is always nonnegative. -/
theorem henriciNumber_nonneg {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    0 ≤ henriciNumber A := by
  rw [henriciNumber_def]
  positivity

/-- For any lower-triangular real matrix `A`, the eigenvalues are its diagonal entries `A i i`,
so `henriciNumber A = √(‖A‖_F^2 - ∑ i, A i i ^ 2) / ‖A‖_F`. -/
theorem henriciNumber_eq_of_isLowerTriangular {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsLowerTriangular) :
    henriciNumber A =
      √((∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) - ∑ i : Fin T, A i i ^ 2) /
        √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) := by
  let B : Matrix (Fin T) (Fin T) ℂ := A.map Complex.ofReal
  have hBT : (Bᵀ).IsUpperTriangular := fun i j hij ↦ by
    simp [B, hA hij]
  have hcp : B.charpoly = ∏ i : Fin T, (Polynomial.X - Polynomial.C (Complex.ofReal (A i i))) := by
    rw [← Matrix.charpoly_transpose B, Matrix.charpoly_of_isUpperTriangular Bᵀ hBT]
    simp [B]
  have hroots :
      ((B.charpoly.roots.map fun z : ℂ ↦ Complex.normSq z).sum) = ∑ i : Fin T, A i i ^ 2 := by
    rw [hcp, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C, List.sum_ofFn, Complex.normSq_ofReal, sq]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [henriciNumber_def]
  change √((∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) -
      ((B.charpoly.roots.map fun z : ℂ ↦ Complex.normSq z).sum)) /
      √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) = _
  rw [hroots]

/-- Every normal real matrix (`IsStarNormal A`, i.e., `Aᵀ * A = A * Aᵀ`) has Henrici number `0`. -/
theorem henriciNumber_eq_zero_of_isStarNormal {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    [hA : IsStarNormal A] :
    henriciNumber A = 0 := by
  let B : Matrix (Fin T) (Fin T) ℂ := A.map Complex.ofRealHom
  obtain ⟨U, R, hR, hB⟩ := exists_schur_decomposition B
  set U0 : Matrix (Fin T) (Fin T) ℂ := ↑U
  have h1 : star U0 * U0 = 1 := Unitary.coe_star_mul_self U
  have h2 : U0 * star U0 = 1 := Unitary.coe_mul_star_self U
  have hB_normal : star B * B = B * star B := by
    have hA_normal : star A * A = A * star A := hA.star_comm_self
    have hstarB : star B = (star A).map Complex.ofRealHom := by
      ext i j
      simp [B]
    rw [hstarB]
    change (star A).map Complex.ofRealHom * A.map Complex.ofRealHom =
      A.map Complex.ofRealHom * (star A).map Complex.ofRealHom
    rw [← Matrix.map_mul, ← Matrix.map_mul, hA_normal]
  have hR_normal : star R * R = R * star R := by
    have hR_eq : R = star U0 * B * U0 := by
      rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
        Matrix.mul_one]
    have hstarR : star R = star U0 * star B * U0 := by
      rw [hR_eq]
      simp [Matrix.mul_assoc]
    rw [hstarR, hR_eq]
    calc
      (star U0 * star B * U0) * (star U0 * B * U0)
        = star U0 * (star B * (U0 * star U0) * B) * U0 := by simp only [Matrix.mul_assoc]
      _ = star U0 * (star B * B) * U0 := by rw [h2, Matrix.mul_one]
      _ = star U0 * (B * star B) * U0 := by rw [hB_normal]
      _ = star U0 * (B * (U0 * star U0) * star B) * U0 := by rw [h2, Matrix.mul_one]
      _ = (star U0 * B * U0) * (star U0 * star B * U0) := by simp only [Matrix.mul_assoc]
  have hR_diag : ∀ i j : Fin T, i ≠ j → R i j = 0 :=
    eq_zero_of_isUpperTriangular_of_star_mul_self R hR hR_normal
  have hsum_R : (∑ i : Fin T, ∑ j : Fin T, Complex.normSq (R i j)) =
      ∑ i : Fin T, Complex.normSq (R i i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hR_diag i j hji.symm, Complex.normSq_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have hB_frob : (∑ i : Fin T, ∑ j : Fin T, Complex.normSq (B i j)) =
      ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2 := by
    simp only [B, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.normSq_ofReal, sq]
  have heq : ((B.charpoly.roots.map fun z : ℂ ↦ Complex.normSq z).sum) =
      ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2 := by
    rw [← hB_frob, hB, sum_normSq_unitary_conj, sum_normSq_charpoly_roots_unitary_conj U R hR,
      hsum_R]
  rw [henriciNumber_def]
  change √((∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) -
      ((B.charpoly.roots.map fun z : ℂ ↦ Complex.normSq z).sum)) /
      √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) = 0
  rw [heq, sub_self, Real.sqrt_zero, zero_div]

/-- Every symmetric/Hermitian real matrix (`A.IsHermitian`) has Henrici number `0`. -/
theorem henriciNumber_eq_zero_of_isHermitian {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsHermitian) :
    henriciNumber A = 0 := by
  have : IsStarNormal A := hA.isSelfAdjoint.isStarNormal
  exact henriciNumber_eq_zero_of_isStarNormal A

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius norm,
`henriciNumber A = √(‖A‖ ^ 2 - ∑ i, |λ_i| ^ 2) / ‖A‖`. -/
theorem henriciNumber_eq_frobenius {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    henriciNumber A =
      √(‖A‖ ^ 2 -
          ((A.map Complex.ofReal).charpoly.roots.map
            fun z : ℂ ↦ Complex.normSq z).sum) /
        ‖A‖ := by
  have hfrob : ‖A‖ = √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hsq_nonneg : 0 ≤ ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [henriciNumber_def, hfrob, Real.sq_sqrt hsq_nonneg]

/-- In the Frobenius norm, for a lower-triangular real matrix `A`,
`henriciNumber A = √(‖A‖ ^ 2 - ∑ i, A i i ^ 2) / ‖A‖`. -/
theorem henriciNumber_eq_frobenius_of_isLowerTriangular {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsLowerTriangular) :
    henriciNumber A = √(‖A‖ ^ 2 - ∑ i : Fin T, A i i ^ 2) / ‖A‖ := by
  have hfrob : ‖A‖ = √(∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hsq_nonneg : 0 ≤ ∑ i : Fin T, ∑ j : Fin T, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [henriciNumber_eq_of_isLowerTriangular hA, hfrob, Real.sq_sqrt hsq_nonneg]

end FrobeniusNorm

/-- Single-event lower-triangular Toeplitz operator `A = ∑ k ≤ n, phi k • S_k`. -/
def singleEventToeplitz (T n : ℕ) (phi : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  contextModulatedOp (K := 1) n (fun _ _ ↦ 1) (fun _ ↦ phi)

theorem singleEventToeplitz_def (T n : ℕ) (phi : ℕ → ℝ) :
    singleEventToeplitz T n phi = contextModulatedOp (K := 1) n (fun _ _ ↦ 1) (fun _ ↦ phi) :=
  rfl

@[simp, grind =]
theorem singleEventToeplitz_apply (T n : ℕ) (phi : ℕ → ℝ) (i j : Fin T) :
    singleEventToeplitz T n phi i j =
      if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) ≤ n then phi ((i : ℕ) - (j : ℕ)) else 0 := by
  simp [singleEventToeplitz_def, contextModulatedOp_apply]

private lemma card_fin_add_lt (T k : ℕ) (hk : k ≤ T) :
    (Finset.univ.filter fun j : Fin T ↦ (j : ℕ) + k < T).card = T - k := by
  have hfilter :
      (Finset.univ.filter fun j : Fin T ↦ (j : ℕ) + k < T) =
        (Finset.univ : Finset (Fin (T - k))).map (Fin.castLEEmb (Nat.sub_le T k)) := by
    ext j
    have hjT : (j : ℕ) < T := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    refine ⟨fun hj ↦ ⟨⟨(j : ℕ), by omega⟩, Fin.ext rfl⟩, ?_⟩
    rintro ⟨x, _, rfl⟩
    have hxT : (x : ℕ) < T - k := x.isLt
    simp only [Fin.val_castLE]
    omega
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_ite_add_lt (T k : ℕ) (hk : k ≤ T) (c : ℝ) :
    (∑ j : Fin T, if (j : ℕ) + k < T then c else 0) = ((T - k : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_add_lt T k hk]

private lemma sum_range_succ_eq_zero_add_Icc (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), g k = g 0 + ∑ k ∈ Finset.Icc 1 n, g k := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ k ∈ s, Filter.Tendsto (f k) Filter.atTop (nhds (L k))) :
    Filter.Tendsto (fun T ↦ ∑ k ∈ s, f k T) Filter.atTop (nhds (∑ k ∈ s, L k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Closed-form Henrici number of the single-event Toeplitz operator `singleEventToeplitz T n phi`
for `n < T`. -/
theorem henriciNumber_singleEventToeplitz_eq {T n : ℕ} (hn : n < T) (phi : ℕ → ℝ) :
    henriciNumber (singleEventToeplitz T n phi) =
      √(∑ k ∈ Finset.Icc 1 n, ((T - k : ℕ) : ℝ) * phi k ^ 2) /
        √((T : ℝ) * phi 0 ^ 2 + ∑ k ∈ Finset.Icc 1 n, ((T - k : ℕ) : ℝ) * phi k ^ 2) := by
  let A := singleEventToeplitz T n phi
  have hA_lt : A.IsLowerTriangular :=
    contextModulatedOp_lowerTriangular (K := 1) n (fun _ _ ↦ 1) (fun _ ↦ phi)
  have hdiag : (∑ i : Fin T, A i i ^ 2) = (T : ℝ) * phi 0 ^ 2 := by
    have hterm : ∀ i : Fin T, A i i ^ 2 = phi 0 ^ 2 := by
      intro i
      simp [A, singleEventToeplitz_apply]
    simp [hterm]
  have hfrob :
      (∑ i : Fin T, ∑ j : Fin T, A i j ^ 2) =
        (T : ℝ) * phi 0 ^ 2 + ∑ k ∈ Finset.Icc 1 n, ((T - k : ℕ) : ℝ) * phi k ^ 2 := by
    have hentry : ∀ i j : Fin T,
        A i j ^ 2 = ∑ k ∈ Finset.range (n + 1), if (i : ℕ) = (j : ℕ) + k then phi k ^ 2 else 0 := by
      intro i j
      rw [sum_range_ite_eq_add]
      simp only [A, singleEventToeplitz_apply]
      split_ifs <;> simp
    simp_rw [hentry]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (n + 1))]
    have hdiag_sum :
        (∑ k ∈ Finset.range (n + 1),
          ∑ j : Fin T, ∑ i : Fin T, if (i : ℕ) = (j : ℕ) + k then phi k ^ 2 else 0) =
        ∑ k ∈ Finset.range (n + 1), ((T - k : ℕ) : ℝ) * phi k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hj_eq : ∀ j : Fin T,
          (∑ i : Fin T, if (i : ℕ) = (j : ℕ) + k then phi k ^ 2 else 0) =
            if (j : ℕ) + k < T then phi k ^ 2 else 0 := by
        intro j
        rw [sum_ite_eq_add' (fun _ ↦ phi k ^ 2) j, dite_eq_ite]
      simp_rw [hj_eq]
      exact sum_ite_add_lt T k (by omega) (phi k ^ 2)
    rw [hdiag_sum, sum_range_succ_eq_zero_add_Icc]
    simp
  rw [henriciNumber_eq_of_isLowerTriangular hA_lt, hfrob, hdiag, add_sub_cancel_left]

/-- Finite-horizon upper bound: for `n < T`, the Henrici number of `singleEventToeplitz T n phi`
is bounded above by its asymptotic Toeplitz limit
`√(∑ k=1..n, phi k ^ 2) / √(∑ k=0..n, phi k ^ 2)`. -/
theorem henriciNumber_singleEventToeplitz_le {T n : ℕ} (hn : n < T) (phi : ℕ → ℝ) :
    henriciNumber (singleEventToeplitz T n phi) ≤
      √(∑ k ∈ Finset.Icc 1 n, phi k ^ 2) / √(∑ k ∈ Finset.range (n + 1), phi k ^ 2) := by
  rw [henriciNumber_singleEventToeplitz_eq hn phi, sum_range_succ_eq_zero_add_Icc]
  set numT : ℝ := ∑ k ∈ Finset.Icc 1 n, ((T - k : ℕ) : ℝ) * phi k ^ 2
  set num : ℝ := ∑ k ∈ Finset.Icc 1 n, phi k ^ 2
  have hnumT_nn : 0 ≤ numT :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hnum_nn : 0 ≤ num := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdenT_nn : 0 ≤ (T : ℝ) * phi 0 ^ 2 + numT := by positivity
  by_cases hdenT : (T : ℝ) * phi 0 ^ 2 + numT = 0
  · have hnumT_zero : numT = 0 := by linarith [mul_nonneg (Nat.cast_nonneg T) (sq_nonneg (phi 0))]
    rw [hnumT_zero, Real.sqrt_zero, zero_div]
    positivity
  · have hdenT_pos : 0 < (T : ℝ) * phi 0 ^ 2 + numT := lt_of_le_of_ne hdenT_nn (Ne.symm hdenT)
    have hnumT_le : numT ≤ (T : ℝ) * num := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T k)) (sq_nonneg _)
    have hden_pos : 0 < phi 0 ^ 2 + num := by
      by_contra hle
      push Not at hle
      have h0 : phi 0 = 0 := by nlinarith [sq_nonneg (phi 0)]
      have hn0 : num = 0 := by linarith [sq_nonneg (phi 0)]
      have hnt0 : numT = 0 := by
        rw [hn0, mul_zero] at hnumT_le
        linarith
      rw [h0, hnt0] at hdenT
      simp at hdenT
    have hcross : numT * (phi 0 ^ 2 + num) ≤ num * ((T : ℝ) * phi 0 ^ 2 + numT) := by
      nlinarith [sq_nonneg (phi 0)]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hdenT_pos) (Real.sqrt_pos.mpr hden_pos),
      ← Real.sqrt_mul hnumT_nn, ← Real.sqrt_mul hnum_nn]
    exact Real.sqrt_le_sqrt hcross

/-- Strict finite-horizon inequality: when `2 ≤ T`, `1 ≤ n < T`, `phi 0 ≠ 0`, and `phi 1 ≠ 0`,
boundary truncation makes `henriciNumber (singleEventToeplitz T n phi)` strictly smaller than its
infinite-horizon limit. -/
theorem henriciNumber_singleEventToeplitz_lt {T n : ℕ}
    (hT : 2 ≤ T) (hn1 : 1 ≤ n) (hn : n < T) {phi : ℕ → ℝ} (h0 : phi 0 ≠ 0) (h1 : phi 1 ≠ 0) :
    henriciNumber (singleEventToeplitz T n phi) <
      √(∑ k ∈ Finset.Icc 1 n, phi k ^ 2) / √(∑ k ∈ Finset.range (n + 1), phi k ^ 2) := by
  rw [henriciNumber_singleEventToeplitz_eq hn phi, sum_range_succ_eq_zero_add_Icc]
  set numT : ℝ := ∑ k ∈ Finset.Icc 1 n, ((T - k : ℕ) : ℝ) * phi k ^ 2
  set num : ℝ := ∑ k ∈ Finset.Icc 1 n, phi k ^ 2
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
  have hphi0_pos : 0 < phi 0 ^ 2 := sq_pos_of_ne_zero h0
  have hphi1_pos : 0 < phi 1 ^ 2 := sq_pos_of_ne_zero h1
  have hnumT_nn : 0 ≤ numT :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hnum_nn : 0 ≤ num := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdenT_pos : 0 < (T : ℝ) * phi 0 ^ 2 + numT := by positivity
  have hden_pos : 0 < phi 0 ^ 2 + num := by positivity
  have hdiff_pos : 0 < (T : ℝ) * num - numT := by
    have hdiff_eq :
        (T : ℝ) * num - numT =
          ∑ k ∈ Finset.Icc 1 n, ((T : ℝ) - ((T - k : ℕ) : ℝ)) * phi k ^ 2 := by
      simp only [num, numT, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hdiff_eq]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨1, h1_mem, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.sub_le T k))) (sq_nonneg _)
    · have hsub1 : ((T - 1 : ℕ) : ℝ) < (T : ℝ) := Nat.cast_lt.mpr (by omega)
      exact mul_pos (sub_pos.mpr hsub1) hphi1_pos
  have hcross_lt : numT * (phi 0 ^ 2 + num) < num * ((T : ℝ) * phi 0 ^ 2 + numT) := by
    nlinarith
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hdenT_pos) (Real.sqrt_pos.mpr hden_pos),
    ← Real.sqrt_mul hnumT_nn, ← Real.sqrt_mul hnum_nn]
  exact Real.sqrt_lt_sqrt (mul_nonneg hnumT_nn hden_pos.le) hcross_lt

/-- Asymptotic convergence: as the horizon `T → ∞`, the Henrici number of
`singleEventToeplitz T n phi` converges to `√(∑ k=1..n, phi k ^ 2) / √(∑ k=0..n, phi k ^ 2)`. -/
theorem tendsto_henriciNumber_singleEventToeplitz (n : ℕ) {phi : ℕ → ℝ}
    (hphi : ∑ k ∈ Finset.range (n + 1), phi k ^ 2 ≠ 0) :
    Filter.Tendsto (fun T ↦ henriciNumber (singleEventToeplitz T n phi)) Filter.atTop
      (nhds (√(∑ k ∈ Finset.Icc 1 n, phi k ^ 2) / √(∑ k ∈ Finset.range (n + 1), phi k ^ 2))) := by
  let numT : ℕ → ℝ := fun T ↦ ∑ k ∈ Finset.Icc 1 n, ((T - k : ℕ) : ℝ) * phi k ^ 2
  let scaledNum : ℕ → ℝ := fun T ↦ numT T / (T : ℝ)
  let scaledDen : ℕ → ℝ := fun T ↦ phi 0 ^ 2 + scaledNum T
  have h_ev :
      (fun T ↦ henriciNumber (singleEventToeplitz T n phi)) =ᶠ[Filter.atTop]
        (fun T ↦ √(scaledNum T) / √(scaledDen T)) := by
    refine (Filter.eventually_gt_atTop n).mono fun T hT ↦ ?_
    dsimp only
    rw [henriciNumber_singleEventToeplitz_eq hT phi]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hnumT_nn : 0 ≤ numT T :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hden_nn : 0 ≤ (T : ℝ) * phi 0 ^ 2 + numT T :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg (phi 0))) hnumT_nn
    have hden_eq : ((T : ℝ) * phi 0 ^ 2 + numT T) / (T : ℝ) = scaledDen T := by
      simp only [scaledDen, scaledNum]
      rw [add_div, mul_div_cancel_left₀ _ hT_pos.ne']
    rw [← div_div_div_cancel_right₀ hsqrt_ne (√(numT T)),
      ← Real.sqrt_div hnumT_nn, ← Real.sqrt_div hden_nn, hden_eq]
  have h_num_tendsto :
      Filter.Tendsto scaledNum Filter.atTop (nhds (∑ k ∈ Finset.Icc 1 n, phi k ^ 2)) := by
    have h_eq : scaledNum =
        fun T : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (((T - k : ℕ) : ℝ) / (T : ℝ)) * phi k ^ 2 := by
      ext T
      simp only [scaledNum, numT, Finset.sum_div, div_mul_eq_mul_div]
    rw [h_eq]
    have h_term : ∀ k ∈ Finset.Icc 1 n,
        Filter.Tendsto (fun T : ℕ ↦ (((T - k : ℕ) : ℝ) / (T : ℝ)) * phi k ^ 2)
          Filter.atTop (nhds (phi k ^ 2)) := by
      intro k _
      have h_sub_tendsto :
          Filter.Tendsto (fun T : ℕ ↦ ((T - k : ℕ) : ℝ) / (T : ℝ)) Filter.atTop (nhds 1) := by
        have h_ev_sub :
            (fun T : ℕ ↦ ((T - k : ℕ) : ℝ) / (T : ℝ)) =ᶠ[Filter.atTop]
              (fun T : ℕ ↦ 1 - (k : ℝ) / (T : ℝ)) := by
          refine (Filter.eventually_ge_atTop (k + 1)).mono fun T hT ↦ ?_
          dsimp only
          have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Nat.cast_sub (by omega), sub_div, div_self hT_pos.ne']
        refine Filter.Tendsto.congr' h_ev_sub.symm ?_
        have h_div0 : Filter.Tendsto (fun T : ℕ ↦ (k : ℝ) / (T : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub h_div0
      simpa using h_sub_tendsto.mul_const (phi k ^ 2)
    exact tendsto_finset_sum_nat (Finset.Icc 1 n) _ _ h_term
  have h_den_tendsto :
      Filter.Tendsto scaledDen Filter.atTop (nhds (∑ k ∈ Finset.range (n + 1), phi k ^ 2)) := by
    rw [sum_range_succ_eq_zero_add_Icc]
    exact tendsto_const_nhds.add h_num_tendsto
  have h_den_pos : 0 < ∑ k ∈ Finset.range (n + 1), phi k ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hphi)
  have h_sqrt_den_ne : √(∑ k ∈ Finset.range (n + 1), phi k ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr h_den_pos).ne'
  refine Filter.Tendsto.congr' h_ev.symm ?_
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp h_num_tendsto).div
    (Real.continuous_sqrt.continuousAt.tendsto.comp h_den_tendsto) h_sqrt_den_ne

end Papers.arxiv_2607_25664

end
