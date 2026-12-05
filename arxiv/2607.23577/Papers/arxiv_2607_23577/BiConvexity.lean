module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bi-Convexity, Penalized Objectives, ADMM Gradients, and Soft-Thresholding Optimality

Penalized/unfactored Mglasso objectives, EBIC, single-population Glasso reduction, formulation
equivalence, spectral bi-convexity of `-\log \det(\Theta \odot \Gamma)`, ADMM smooth gradients,
exponential support surrogate gradients, dual `B`-updates, and unique soft-thresholding
optimality (`arXiv:2607.23577v1`).

## Main declarations

- **Objectives & updates**: `mglassoPenObj`, `mglassoObj`, `mglassoObj_eq_sum_on_support`,
  `mglassoAugLag`, `ebic`, `ebic_zero`, `monotoneOn_ebic`, `glassoObj`,
  `mglassoObj_unique_eq_glassoObj`, `admmRUpdate`, `isHermitian_admmRUpdate`,
  `centerGammaUpdate`, `meanMat_centerGammaUpdate`, `admmBUpdate`, `symmetrizeMat`,
  `isHermitian_symmetrizeMat`, `isHermitian_admmBUpdate`.
- **Equivalence**: `mglassoPenObj_eq_mglassoObj`, `exists_hadamard_decomp_mglassoPenObj_eq`,
  `isMinOn_mglassoObj_iff_mglassoPenObj`, `isMinOn_mglassoObj_posDef_iff_mglassoPenObj`.
- **Bi-convexity & subproblem convexity**: `convexOn_iff_forall_line`,
  `strictConvexOn_iff_forall_line`, `hadamard_pencil_posDef_iff`,
  `hadamard_pencil_neg_log_det_eq`, `hasDerivAt_neg_log_det_hadamard_line`,
  `hasDerivAt_deriv_neg_log_det_hadamard_line`, `convexOn_neg_log_det_hadamard_right`,
  `convexOn_neg_log_det_hadamard_left`, `convexOn_neg_log_det_hadamard_right_posDef`,
  `convexOn_neg_log_det_hadamard_left_posDef`, `convexOn_mglassoPenObj_gamma`,
  `convexOn_mglassoAugLagSmooth_theta`, `convexOn_mglassoAugLagSmooth_gamma`,
  `convexOn_mglassoAugLag_gamma`.
- **ADMM gradients & optimality**: `gradGamma`, `gradThetaSmooth`, `mglassoAugLagSmooth`,
  `hasFDerivAt_mglassoAugLagSmooth_gamma`, `fderiv_mglassoAugLagSmooth_gamma_apply`,
  `hasFDerivAt_mglassoAugLag_gamma`, `hasFDerivAt_mglassoAugLag_theta_smooth`,
  `smoothSupportIndicator`, `smoothSupportIndicatorDeriv`, `mglassoAugLagExpSurrogate`,
  `gradThetaExpSurrogate`, `hasFDerivAt_mglassoAugLagExpSurrogate_theta`,
  `fderiv_mglassoAugLagExpSurrogate_theta_apply`,
  `gradThetaFixedBarSurrogate_eq_gradThetaSmooth_of_meanMat_eq`,
  `gradThetaExpSurrogate_eq_gradThetaSmooth_of_meanMat_eq`,
  `symmetrizeMat_eq_self_of_isHermitian`, `symmetrizeMat_transpose`,
  `mglassoAugLag_sub_admmRUpdate_eq`, `admmRUpdate_proximal_gap_le`,
  `isMinOn_mglassoAugLag_admmRUpdate`, `eq_admmRUpdate_of_isMinOn_mglassoAugLag`,
  `isMinOn_mglassoAugLag_iff_eq_admmRUpdate`.

## Source correspondence (`main2.tex`)

- `\label{Section 2.1}`, `\label{(1)}`: `mglassoPenObj`, `mglassoPenObj_eq_mglassoObj`,
  `exists_hadamard_decomp_mglassoPenObj_eq`, `isMinOn_mglassoObj_iff_mglassoPenObj`.
- `\label{Section 2.2}`: `convexOn_iff_forall_line`, `hadamard_pencil_*`, `hasDerivAt_*`,
  `convexOn_neg_log_det_hadamard_*`, `convexOn_mglassoPenObj_gamma`,
  `convexOn_mglassoAugLagSmooth_*`, `convexOn_mglassoAugLag_gamma`.
- `\label{Section 2.3}`, Alg 1 step 2(d): `mglassoAugLag`, `ebic`,
  `ebic_zero`, `monotoneOn_ebic`, `centerGammaUpdate`, `meanMat_centerGammaUpdate`.
- `\label{Section 3.3}`, `\label{(30)}`: `mglassoObj`,
  `mglassoObj_eq_sum_on_support`, `glassoObj`, `mglassoObj_unique_eq_glassoObj`.
- `\label{Appendix A}`, Alg 1 step 2(a)–(f): `gradGamma`, `gradThetaSmooth`,
  `smoothSupportIndicator`, `smoothSupportIndicatorDeriv`, `mglassoAugLagExpSurrogate`,
  `gradThetaExpSurrogate`, `hasFDerivAt_*`,
  `gradThetaFixedBarSurrogate_eq_gradThetaSmooth_of_meanMat_eq`,
  `gradThetaExpSurrogate_eq_gradThetaSmooth_of_meanMat_eq`, `admmRUpdate`, `admmBUpdate`,
  `symmetrizeMat`, `isHermitian_symmetrizeMat`, `symmetrizeMat_eq_self_of_isHermitian`,
  `symmetrizeMat_transpose`, `isHermitian_admmBUpdate`, `isMinOn_mglassoAugLag_*`,
  `eq_admmRUpdate_of_isMinOn_mglassoAugLag`.

## Formalization notes

`mglassoObj` explicitly zero-masks `meanMat Ω i j = 0` in the heterogeneity denominator,
`meanMat_centerGammaUpdate` requires `[Nonempty ι]`, and `ebic` monotonicity requires
`1 ≤ Fintype.card V`. See `Papers/arxiv_2607_23577/README.md` (`## Formalization Notes`) for
package-wide formalization notes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_23577

private lemma isHermitian_supportIndicator {V : Type*} {Θ : Matrix V V ℝ} (hΘ : Θ.IsHermitian) :
    (supportIndicator Θ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  have hij : Θ j i = Θ i j := by simpa using hΘ.apply i j
  classical simp [supportIndicator_apply, hij]

/-! ### 1. Mglasso Objectives, EBIC, Graphical Lasso Reduction, and ADMM Updates -/

section MultiPopObjectives

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Penalized Schur–Hadamard Mglasso objective `(1)` over $(\Theta, \{\Gamma_l\})$. -/
def mglassoPenObj (S : ι → Matrix V V ℝ) (lam mu : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) : ℝ :=
  ∑ l : ι, (-Real.log (Θ ⊙ Γ l).det + (S l * (Θ ⊙ Γ l)).trace) +
    lam * offDiagL1Norm Θ + mu * ∑ l : ι, frobeniusNormSq (Γ l - supportIndicator Θ)

lemma mglassoPenObj_def (S : ι → Matrix V V ℝ) (lam mu : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) : mglassoPenObj S lam mu Θ Γ = ∑ l : ι, (-Real.log (Θ ⊙ Γ l).det +
      (S l * (Θ ⊙ Γ l)).trace) + lam * offDiagL1Norm Θ +
      mu * ∑ l : ι, frobeniusNormSq (Γ l - supportIndicator Θ) := rfl

/-- Unfactored Mglasso objective `Q(Ω)` from `(2)` / `(28)`, zero-masking
$\overline{\Omega}_{ij} = 0$. -/
def mglassoObj (S : ι → Matrix V V ℝ) (lam mu : ℝ) (Ω : ι → Matrix V V ℝ) : ℝ := by
  classical exact ∑ l : ι, (-Real.log (Ω l).det + (S l * Ω l).trace) +
    lam * offDiagL1Norm (meanMat Ω) + mu * ∑ l : ι, ∑ i : V, ∑ j : V,
      if meanMat Ω i j ≠ 0 then (Ω l i j - meanMat Ω i j) ^ 2 / (meanMat Ω i j) ^ 2 else 0

lemma mglassoObj_def (S : ι → Matrix V V ℝ) (lam mu : ℝ) (Ω : ι → Matrix V V ℝ) :
    mglassoObj S lam mu Ω = by
      classical exact ∑ l : ι, (-Real.log (Ω l).det + (S l * Ω l).trace) +
        lam * offDiagL1Norm (meanMat Ω) + mu * ∑ l : ι, ∑ i : V, ∑ j : V,
          if meanMat Ω i j ≠ 0 then (Ω l i j - meanMat Ω i j) ^ 2 / (meanMat Ω i j) ^ 2
          else 0 := rfl

/-- On support `E` where `meanMat Ω ≠ 0`, `mglassoObj` sums heterogeneity only over `E`. -/
theorem mglassoObj_eq_sum_on_support (S : ι → Matrix V V ℝ) (lam mu : ℝ) {Ω : ι → Matrix V V ℝ}
    {E : Finset (V × V)} (hsupp : ∀ l : ι, HasSupportIn (Ω l) E)
    (hmean : ∀ p ∈ E, meanMat Ω p.1 p.2 ≠ 0) :
    mglassoObj S lam mu Ω = ∑ l : ι, (-Real.log (Ω l).det + (S l * Ω l).trace) +
      lam * offDiagL1Norm (meanMat Ω) +
      mu * ∑ l : ι, ∑ p ∈ E, (Ω l p.1 p.2 - meanMat Ω p.1 p.2) ^ 2 / (meanMat Ω p.1 p.2) ^ 2 := by
  classical rw [mglassoObj_def]
  refine congrArg (_ + _ + mu * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [← Fintype.sum_prod_type']; symm
  calc ∑ p ∈ E, (Ω l p.1 p.2 - meanMat Ω p.1 p.2) ^ 2 / (meanMat Ω p.1 p.2) ^ 2
      = ∑ p ∈ E, if meanMat Ω p.1 p.2 ≠ 0
          then (Ω l p.1 p.2 - meanMat Ω p.1 p.2) ^ 2 / (meanMat Ω p.1 p.2) ^ 2 else 0 :=
        Finset.sum_congr rfl fun p hp ↦ (ite_eq_left (hmean p hp)).symm
    _ = ∑ p : V × V, if meanMat Ω p.1 p.2 ≠ 0
          then (Ω l p.1 p.2 - meanMat Ω p.1 p.2) ^ 2 / (meanMat Ω p.1 p.2) ^ 2 else 0 :=
        Finset.sum_subset (Finset.subset_univ E) fun p _ hpE ↦ ite_eq_right
          (not_not.mpr (by rw [meanMat_apply]; simp [fun l' ↦ hsupp l' p.1 p.2 hpE]))

/-- Augmented Lagrangian `(3)` for Mglasso ADMM with primal `R`, dual `B`, and step `delta`. -/
def mglassoAugLag (S : ι → Matrix V V ℝ) (lam mu delta : ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : ℝ :=
  -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
    lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
    mu * ∑ l : ι, frobeniusNormSq (Γ l - supportIndicator Θ)

lemma mglassoAugLag_def (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : mglassoAugLag S lam mu delta Θ Γ R B =
      -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
      lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
      mu * ∑ l : ι, frobeniusNormSq (Γ l - supportIndicator Θ) := rfl

@[simp] lemma mglassoAugLag_self (S : ι → Matrix V V ℝ) (lam mu delta : ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (B : Matrix V V ℝ) :
    mglassoAugLag S lam mu delta Θ Γ Θ B = mglassoPenObj S lam mu Θ Γ := by
  rw [mglassoAugLag_def, mglassoPenObj_def]; simp [Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Extended Bayesian Information Criterion `(16)` across `L` populations. -/
def ebic (S : ι → Matrix V V ℝ) (N gamma : ℝ) (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) : ℝ :=
  -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
    ((Fintype.card ι : ℝ) + 1) * (offDiagZeroNorm Θ : ℝ) * Real.log N + 4 * gamma *
      ((Fintype.card ι : ℝ) + 1) * (offDiagZeroNorm Θ : ℝ) * Real.log (Fintype.card V : ℝ)

lemma ebic_def (S : ι → Matrix V V ℝ) (N gamma : ℝ) (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) :
    ebic S N gamma Θ Γ = -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
      ((Fintype.card ι : ℝ) + 1) * (offDiagZeroNorm Θ : ℝ) * Real.log N + 4 * gamma *
        ((Fintype.card ι : ℝ) + 1) * (offDiagZeroNorm Θ : ℝ) * Real.log (Fintype.card V : ℝ) := rfl

@[simp, grind =] lemma ebic_zero (S : ι → Matrix V V ℝ) (N : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) :
    ebic S N 0 Θ Γ = -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
      ((Fintype.card ι : ℝ) + 1) * (offDiagZeroNorm Θ : ℝ) * Real.log N := by simp [ebic_def]

/-- When `1 ≤ Fintype.card V`, `gamma ↦ ebic S N gamma Θ Γ` is monotone on `ℝ`. -/
theorem monotone_ebic (hV : 1 ≤ Fintype.card V) (S : ι → Matrix V V ℝ) (N : ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) : Monotone (fun gamma ↦ ebic S N gamma Θ Γ) := by
  intro g₁ g₂ hg; simp only [ebic_def]
  have hlogV : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  linarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ 4 * ((Fintype.card ι : ℝ) + 1) *
    (offDiagZeroNorm Θ : ℝ) * Real.log (Fintype.card V : ℝ) by positivity)]

/-- When `1 ≤ Fintype.card V`, `gamma ↦ ebic S N gamma Θ Γ` is monotone on `[0, 1]`. -/
theorem monotoneOn_ebic (hV : 1 ≤ Fintype.card V) (S : ι → Matrix V V ℝ) (N : ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) :
    MonotoneOn (fun gamma ↦ ebic S N gamma Θ Γ) (Set.Icc 0 1) :=
  (monotone_ebic hV S N Θ Γ).monotoneOn _

end MultiPopObjectives

section SinglePopAndUpdates

variable {V ι : Type*}

/-- Single-population graphical lasso objective `(30)` with off-diagonal $\ell_1$ penalty. -/
def glassoObj [Fintype V] [DecidableEq V] (S : Matrix V V ℝ) (lam : ℝ) (Ω : Matrix V V ℝ) : ℝ :=
  -Real.log Ω.det + (S * Ω).trace + lam * offDiagL1Norm Ω

lemma glassoObj_def [Fintype V] [DecidableEq V] (S : Matrix V V ℝ) (lam : ℝ) (Ω : Matrix V V ℝ) :
    glassoObj S lam Ω = -Real.log Ω.det + (S * Ω).trace + lam * offDiagL1Norm Ω := rfl

@[simp] lemma meanMat_unique [Fintype ι] [Unique ι] (Ω : ι → Matrix V V ℝ) :
    meanMat Ω = Ω default := by ext i j; simp [meanMat_apply]

/-- For a single population (`[Unique ι]`, `L = 1`), `mglassoObj` reduces to `glassoObj`. -/
theorem mglassoObj_unique_eq_glassoObj [Fintype V] [DecidableEq V] [Fintype ι] [Unique ι]
    (S : ι → Matrix V V ℝ) (lam mu : ℝ) (Ω : ι → Matrix V V ℝ) :
    mglassoObj S lam mu Ω = glassoObj (S default) lam (Ω default) := by
  classical rw [mglassoObj_def, glassoObj_def, meanMat_unique]; simp

/-- Closed-form ADMM `R`-update `(14)` / `(15)`. -/
def admmRUpdate [DecidableEq V] (lam delta : ℝ) (Θ B : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then Θ i i + delta * B i i
    else Real.softThreshold (lam * delta) (Θ i j + delta * B i j)

lemma admmRUpdate_def [DecidableEq V] (lam delta : ℝ) (Θ B : Matrix V V ℝ) :
    admmRUpdate lam delta Θ B = Matrix.of fun i j ↦ if i = j then Θ i i + delta * B i i
      else Real.softThreshold (lam * delta) (Θ i j + delta * B i j) := rfl

@[simp, grind =] lemma admmRUpdate_apply [DecidableEq V] (lam delta : ℝ) (Θ B : Matrix V V ℝ)
    (i j : V) : admmRUpdate lam delta Θ B i j = if i = j then Θ i i + delta * B i i
      else Real.softThreshold (lam * delta) (Θ i j + delta * B i j) := rfl

lemma admmRUpdate_diag [DecidableEq V] (lam delta : ℝ) (Θ B : Matrix V V ℝ) (i : V) :
    admmRUpdate lam delta Θ B i i = Θ i i + delta * B i i := by simp

lemma admmRUpdate_offDiag_gt [DecidableEq V] {lam delta : ℝ} (hld : 0 ≤ lam * delta)
    {Θ B : Matrix V V ℝ} {i j : V} (hij : i ≠ j) (hgt : lam * delta < Θ i j + delta * B i j) :
    admmRUpdate lam delta Θ B i j = Θ i j + delta * B i j - lam * delta := by
  rw [admmRUpdate_apply, ite_eq_right hij, Real.softThreshold_of_ge hld hgt.le]

lemma admmRUpdate_offDiag_lt_neg [DecidableEq V] {lam delta : ℝ} (hld : 0 ≤ lam * delta)
    {Θ B : Matrix V V ℝ} {i j : V} (hij : i ≠ j) (hlt : Θ i j + delta * B i j < -(lam * delta)) :
    admmRUpdate lam delta Θ B i j = Θ i j + delta * B i j + lam * delta := by
  rw [admmRUpdate_apply, ite_eq_right hij, Real.softThreshold_of_le_neg hld hlt.le]

lemma admmRUpdate_offDiag_abs_le [DecidableEq V] (lam delta : ℝ)
    {Θ B : Matrix V V ℝ} {i j : V} (hij : i ≠ j) (habs : |Θ i j + delta * B i j| ≤ lam * delta) :
    admmRUpdate lam delta Θ B i j = 0 := by
  rw [admmRUpdate_apply, ite_eq_right hij, Real.softThreshold_of_abs_le habs]

/-- `admmRUpdate` preserves symmetry whenever `Θ` and `B` are symmetric. -/
theorem isHermitian_admmRUpdate [DecidableEq V] (lam delta : ℝ) {Θ B : Matrix V V ℝ}
    (hΘ : Θ.IsHermitian) (hB : B.IsHermitian) : (admmRUpdate lam delta Θ B).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, admmRUpdate_apply, admmRUpdate_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij,
      show Θ j i = Θ i j by simpa using hΘ.apply i j,
      show B j i = B i j by simpa using hB.apply i j]

/-- Centering projection in Algorithm 1 step 2(d): $\Gamma_l^k = \tilde{\Gamma}_l^k -
\frac{1}{L}\zeta$. -/
def centerGammaUpdate [Fintype ι] (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    ι → Matrix V V ℝ :=
  let zeta := (∑ l : ι, Γtilde l) - (Fintype.card ι : ℝ) • supportIndicator Θ
  fun l ↦ Γtilde l - (Fintype.card ι : ℝ)⁻¹ • zeta

lemma centerGammaUpdate_def [Fintype ι] (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    centerGammaUpdate Γtilde Θ =
      let zeta := (∑ l : ι, Γtilde l) - (Fintype.card ι : ℝ) • supportIndicator Θ
      fun l ↦ Γtilde l - (Fintype.card ι : ℝ)⁻¹ • zeta := rfl

@[simp, grind =] lemma centerGammaUpdate_apply [Fintype ι] (Γtilde : ι → Matrix V V ℝ)
    (Θ : Matrix V V ℝ) (l : ι) (i j : V) : centerGammaUpdate Γtilde Θ l i j = Γtilde l i j -
      (Fintype.card ι : ℝ)⁻¹ * ((∑ m : ι, Γtilde m i j) -
        (Fintype.card ι : ℝ) * supportIndicator Θ i j) := by
  simp [centerGammaUpdate_def, Matrix.sum_apply, smul_eq_mul]

/-- After applying `centerGammaUpdate` over nonempty `ι`, `meanMat = supportIndicator Θ`. -/
theorem meanMat_centerGammaUpdate [Fintype ι] [Nonempty ι]
    (Γtilde : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) :
    meanMat (centerGammaUpdate Γtilde Θ) = supportIndicator Θ := by
  ext i j; have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [meanMat_apply, centerGammaUpdate_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]; ring

/-- `centerGammaUpdate` preserves Hermitian symmetry across populations. -/
theorem isHermitian_centerGammaUpdate [Fintype ι] {Γtilde : ι → Matrix V V ℝ} {Θ : Matrix V V ℝ}
    (hΘ : Θ.IsHermitian) (hΓ : ∀ l, (Γtilde l).IsHermitian) (l : ι) :
    (centerGammaUpdate Γtilde Θ l).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, centerGammaUpdate_apply, centerGammaUpdate_apply,
    show Γtilde l j i = Γtilde l i j by simpa using (hΓ l).apply i j,
    Finset.sum_congr rfl fun m _ ↦ by simpa using (hΓ m).apply i j,
    show supportIndicator Θ j i = supportIndicator Θ i j by
      simpa using (isHermitian_supportIndicator hΘ).apply i j]

end SinglePopAndUpdates

/-! ### 2. Equivalence of Formulations `(1)` and `(2)` / `(28)` -/

section FormulationEquivalence

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Under $\Omega_l = \Theta \odot \Gamma_l$ and `IdentifiableHadamard Θ Γ`, `(1)` equals `(28)`.
-/
theorem mglassoPenObj_eq_mglassoObj (S : ι → Matrix V V ℝ) (lam mu : ℝ) (Ω : ι → Matrix V V ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (hprod : ∀ l, Ω l = Θ ⊙ Γ l)
    (hid : IdentifiableHadamard Θ Γ) : mglassoPenObj S lam mu Θ Γ = mglassoObj S lam mu Ω := by
  classical obtain ⟨hmeanΩ, _, hzero⟩ := (hadamard_identifiability_iff Ω Θ Γ hprod).mp hid
  rw [mglassoPenObj_def, mglassoObj_def, hmeanΩ]
  have hlog : (∑ l : ι, (-Real.log (Θ ⊙ Γ l).det + (S l * (Θ ⊙ Γ l)).trace)) =
      ∑ l : ι, (-Real.log (Ω l).det + (S l * Ω l).trace) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [← hprod l]
  have hpen : (∑ l : ι, frobeniusNormSq (Γ l - supportIndicator Θ)) = ∑ l : ι, ∑ i : V, ∑ j : V,
      if Θ i j ≠ 0 then (Ω l i j - Θ i j) ^ 2 / Θ i j ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [frobeniusNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.sub_apply]
    by_cases h0 : Θ i j = 0
    · rw [ite_eq_right (not_not.mpr h0), hzero i j h0 l,
        supportIndicator_apply_of_eq_zero h0, sub_zero, sq, mul_zero]
    · rw [ite_eq_left h0, supportIndicator_apply_of_ne_zero h0, hprod l, Matrix.hadamard_apply]
      field_simp [h0]
  rw [hlog, hpen]

/-- Every zero-masked family admits an identifiable Schur–Hadamard decomposition with equal
objectives `(1)` and `(28)`. -/
theorem exists_hadamard_decomp_mglassoPenObj_eq (S : ι → Matrix V V ℝ) (lam mu : ℝ)
    (Ω : ι → Matrix V V ℝ) (hmask : ∀ i j, meanMat Ω i j = 0 → ∀ l, Ω l i j = 0) :
    ∃ (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ), (∀ l, Ω l = Θ ⊙ Γ l) ∧
      IdentifiableHadamard Θ Γ ∧ Θ = meanMat Ω ∧
      mglassoPenObj S lam mu Θ Γ = mglassoObj S lam mu Ω := by
  obtain ⟨Θ, Γ, hprod, hid, hmean⟩ := exists_hadamard_decomp_of_zero_mask Ω hmask
  exact ⟨Θ, Γ, hprod, hid, hmean, mglassoPenObj_eq_mglassoObj S lam mu Ω Θ Γ hprod hid⟩

omit [Fintype V] [DecidableEq V] in
private lemma zero_mask_of_identifiable {Θ : Matrix V V ℝ} {Γ : ι → Matrix V V ℝ}
    (hid : IdentifiableHadamard Θ Γ) :
    ∀ i j, meanMat (fun l ↦ Θ ⊙ Γ l) i j = 0 → ∀ l, (Θ ⊙ Γ l) i j = 0 := by
  have hmean := ((hadamard_identifiability_iff (fun l ↦ Θ ⊙ Γ l) Θ Γ (fun _ ↦ rfl)).mp hid).1
  intro i j h0 l; rw [hmean] at h0; simp [Matrix.hadamard_apply, h0]

/-- Equivalence of global minimizers between `(28)` on zero-masked families and `(1)` on
identifiable factor pairs `(\Theta, \Gamma)`. -/
theorem isMinOn_mglassoObj_iff_mglassoPenObj (S : ι → Matrix V V ℝ) (lam mu : ℝ)
    (Ω : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ)
    (hprod : ∀ l, Ω l = Θ ⊙ Γ l) (hid : IdentifiableHadamard Θ Γ) :
    IsMinOn (mglassoObj S lam mu)
        {Ω' : ι → Matrix V V ℝ | ∀ i j, meanMat Ω' i j = 0 → ∀ l, Ω' l i j = 0} Ω ↔
      IsMinOn (fun p : Matrix V V ℝ × (ι → Matrix V V ℝ) ↦ mglassoPenObj S lam mu p.1 p.2)
        {p : Matrix V V ℝ × (ι → Matrix V V ℝ) | IdentifiableHadamard p.1 p.2} (Θ, Γ) := by
  have heq := mglassoPenObj_eq_mglassoObj S lam mu Ω Θ Γ hprod hid
  refine ⟨fun hmin ⟨Θ', Γ'⟩ hΓ' ↦ heq.trans_le ((isMinOn_iff.mp hmin _
      (zero_mask_of_identifiable hΓ')).trans_eq
      (mglassoPenObj_eq_mglassoObj S lam mu (fun l ↦ Θ' ⊙ Γ' l) Θ' Γ' (fun _ ↦ rfl) hΓ').symm),
    fun hmin Ω' hmask' ↦ ?_⟩
  obtain ⟨Θ', Γ', _, hid', _, heq'⟩ := exists_hadamard_decomp_mglassoPenObj_eq S lam mu Ω' hmask'
  exact heq.symm.trans_le ((isMinOn_iff.mp hmin (Θ', Γ') hid').trans_eq heq')

/-- Positive-definite equivalence of minimizers between `(28)` and `(1)`. -/
theorem isMinOn_mglassoObj_posDef_iff_mglassoPenObj (S : ι → Matrix V V ℝ) (lam mu : ℝ)
    (Ω : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ)
    (hprod : ∀ l, Ω l = Θ ⊙ Γ l) (hid : IdentifiableHadamard Θ Γ) :
    IsMinOn (mglassoObj S lam mu)
        {Ω' : ι → Matrix V V ℝ |
          ArePosDef Ω' ∧ ∀ i j, meanMat Ω' i j = 0 → ∀ l, Ω' l i j = 0} Ω ↔
      IsMinOn (fun p : Matrix V V ℝ × (ι → Matrix V V ℝ) ↦ mglassoPenObj S lam mu p.1 p.2)
        {p : Matrix V V ℝ × (ι → Matrix V V ℝ) |
          ArePosDef (fun l ↦ p.1 ⊙ p.2 l) ∧ IdentifiableHadamard p.1 p.2} (Θ, Γ) := by
  have heq := mglassoPenObj_eq_mglassoObj S lam mu Ω Θ Γ hprod hid
  refine ⟨fun hmin ⟨Θ', Γ'⟩ ⟨hpd', hΓ'⟩ ↦ heq.trans_le ((isMinOn_iff.mp hmin _
      ⟨hpd', zero_mask_of_identifiable hΓ'⟩).trans_eq
      (mglassoPenObj_eq_mglassoObj S lam mu (fun l ↦ Θ' ⊙ Γ' l) Θ' Γ' (fun _ ↦ rfl) hΓ').symm),
    fun hmin Ω' ⟨hpd', hmask'⟩ ↦ ?_⟩
  obtain ⟨Θ', Γ', hprod', hid', _, heq'⟩ :=
    exists_hadamard_decomp_mglassoPenObj_eq S lam mu Ω' hmask'
  exact heq.symm.trans_le ((isMinOn_iff.mp hmin (Θ', Γ')
    ⟨fun l ↦ by change (Θ' ⊙ Γ' l).PosDef; rw [← hprod' l]; exact hpd' l, hid'⟩).trans_eq heq')

end FormulationEquivalence

/-! ### 3. Line-Restriction Characterization and Bi-Convexity of `-log det (Θ ⊙ Γ)` -/

section BiConvexity

open Filter Topology

private lemma line_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x v : E) {a b : ℝ} (hab : a + b = 1) (t₁ t₂ : ℝ) :
    x + (a * t₁ + b * t₂) • v = a • (x + t₁ • v) + b • (x + t₂ • v) := by
  calc x + (a * t₁ + b * t₂) • v = (a + b) • x + (a * t₁ + b * t₂) • v := by rw [hab, one_smul]
    _ = a • (x + t₁ • v) + b • (x + t₂ • v) := by module

/-- Boyd–Vandenberghe line characterization of convexity. -/
theorem convexOn_iff_forall_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} : ConvexOn ℝ s f ↔ Convex ℝ s ∧
      ∀ x ∈ s, ∀ v : E, ConvexOn ℝ {t : ℝ | x + t • v ∈ s} (fun t ↦ f (x + t • v)) := by
  refine ⟨fun hf ↦ ⟨hf.1, fun x _ v ↦ ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_,
      fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩⟩,
    fun ⟨hs, hline⟩ ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · simpa only [Set.mem_ofPred_eq, smul_eq_mul, line_comb x v hab] using hf.1 ht₁ ht₂ ha hb hab
  · simpa only [smul_eq_mul, line_comb x v hab] using hf.2 ht₁ ht₂ ha hb hab
  · have hpt := (hline x hx (y - x)).2 (by simpa using hx : (0 : ℝ) ∈ _)
      (by simpa using hy : (1 : ℝ) ∈ _) ha hb hab
    have heq : x + (a * 0 + b * 1) • (y - x) = a • x + b • y := by
      rw [line_comb x (y - x) hab 0 1, zero_smul, add_zero, one_smul, add_sub_cancel]
    simpa only [smul_eq_mul, heq, zero_smul, add_zero, one_smul, add_sub_cancel] using hpt

/-- Boyd–Vandenberghe line characterization of strict convexity. -/
theorem strictConvexOn_iff_forall_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} : StrictConvexOn ℝ s f ↔ Convex ℝ s ∧ ∀ x ∈ s, ∀ v : E, v ≠ 0 →
      StrictConvexOn ℝ {t : ℝ | x + t • v ∈ s} (fun t ↦ f (x + t • v)) := by
  refine ⟨fun hf ↦ ⟨hf.1, fun x _ v hv ↦ ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_,
      fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩⟩,
    fun ⟨hs, hline⟩ ↦ ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩⟩
  · simpa only [Set.mem_ofPred_eq, smul_eq_mul, line_comb x v hab] using hf.1 ht₁ ht₂ ha hb hab
  · have hpt_ne : x + t₁ • v ≠ x + t₂ • v := fun heq ↦ ((smul_eq_zero.mp (show (t₁ - t₂) • v = 0
      by rw [sub_smul]; exact sub_eq_zero.mpr (by simpa [add_sub_add_left_eq_sub] using heq))).elim
      (fun ht0 ↦ hne (sub_eq_zero.mp ht0)) hv)
    simpa only [smul_eq_mul, line_comb x v hab] using hf.2 ht₁ ht₂ hpt_ne ha hb hab
  · have hpt := (hline x hx (y - x) (sub_ne_zero.mpr hxy.symm)).2
      (by simpa using hx : (0 : ℝ) ∈ _) (by simpa using hy : (1 : ℝ) ∈ _) zero_ne_one ha hb hab
    have heq : x + (a * 0 + b * 1) • (y - x) = a • x + b • y := by
      rw [line_comb x (y - x) hab 0 1, zero_smul, add_zero, one_smul, add_sub_cancel]
    simpa only [smul_eq_mul, heq, zero_smul, add_zero, one_smul, add_sub_cancel] using hpt

section SpectralLineConvexity

open scoped MatrixOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hadamard_add_smul_eq_inv_sub (Θ Γ Vm : Matrix V V ℝ) (hpd : (Θ ⊙ Γ).PosDef)
    (t : ℝ) : Θ ⊙ (Γ + t • Vm) = (Θ ⊙ Γ)⁻¹⁻¹ - (-t) • (Θ ⊙ Vm) := by
  have hinv_inv : (Θ ⊙ Γ)⁻¹⁻¹ = Θ ⊙ Γ :=
    Matrix.nonsing_inv_nonsing_inv (Θ ⊙ Γ) (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')
  rw [hinv_inv, Matrix.hadamard_add, Matrix.hadamard_smul, neg_smul, sub_neg_eq_add]

/-- Spectral characterization of positive definiteness along a Schur–Hadamard line. -/
theorem hadamard_pencil_posDef_iff {Θ Γ Vm : Matrix V V ℝ} (hpd : (Θ ⊙ Γ).PosDef)
    (hΘV : (Θ ⊙ Vm).IsHermitian) (t : ℝ) :
    (Θ ⊙ (Γ + t • Vm)).PosDef ↔ ∀ i : V,
      0 < 1 + t * (Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV).eigenvalues i := by
  have hInv : (Θ ⊙ Γ)⁻¹.PosDef := hpd.inv
  have hM := Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV
  rw [hadamard_add_smul_eq_inv_sub Θ Γ Vm hpd t, hInv.posDef_inv_sub_smul_iff,
    Matrix.IsHermitian.posDef_one_sub_smul_iff hM]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact pencil spectral identity for `-\log \det(\Theta \odot (\Gamma + t V))`. -/
theorem hadamard_pencil_neg_log_det_eq {Θ Γ Vm : Matrix V V ℝ} (hpd : (Θ ⊙ Γ).PosDef)
    (hΘV : (Θ ⊙ Vm).IsHermitian) {t : ℝ} (ht : (Θ ⊙ (Γ + t • Vm)).PosDef) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV).eigenvalues
    (∀ i : V, 0 < 1 + t * lam i) ∧ -Real.log (Θ ⊙ (Γ + t • Vm)).det =
      -Real.log (Θ ⊙ Γ).det - ∑ i : V, Real.log (1 + t * lam i) := by
  intro lam; have hlam : ∀ i : V, 0 < 1 + t * lam i := (hadamard_pencil_posDef_iff hpd hΘV t).mp ht
  refine ⟨hlam, ?_⟩
  have hInv : (Θ ⊙ Γ)⁻¹.PosDef := hpd.inv
  let hM := Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV
  set S : Matrix V V ℝ := CFC.sqrt (Θ ⊙ Γ)⁻¹
  have hconj := hInv.inv_sub_smul_eq_conjugate (Θ ⊙ Vm) (-t)
  rw [← hadamard_add_smul_eq_inv_sub Θ Γ Vm hpd t] at hconj
  have hS_sq : S * S = (Θ ⊙ Γ)⁻¹ := CFC.sqrt_mul_sqrt_self _ hInv.posSemidef.nonneg
  have hS_det_sq : (S⁻¹).det * (S⁻¹).det = (Θ ⊙ Γ).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← mul_inv, ← Matrix.det_mul, hS_sq,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_inv]
  have hdet1 : (1 - (-t) • (S * (Θ ⊙ Vm) * S)).det = ∏ i : V, (1 + t * lam i) := by
    rw [show S * (Θ ⊙ Vm) * S = CFC.sqrt (Θ ⊙ Γ)⁻¹ * (Θ ⊙ Vm) * CFC.sqrt (Θ ⊙ Γ)⁻¹ from rfl,
      Matrix.IsHermitian.det_one_sub_smul hM (-t)]
    simp [lam]
  have hdet_pencil : (Θ ⊙ (Γ + t • Vm)).det = (Θ ⊙ Γ).det * ∏ i : V, (1 + t * lam i) := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, hdet1, mul_right_comm, hS_det_sq]
  rw [hdet_pencil, Real.log_mul hpd.det_pos.ne' (Finset.prod_pos fun i _ ↦ hlam i).ne',
    Real.log_prod fun i _ ↦ (hlam i).ne']; ring

/-- Symmetric-factor corollary of `hadamard_pencil_neg_log_det_eq` for Hermitian `Θ, Vm`. -/
theorem hadamard_pencil_neg_log_det_eq_of_isHermitian {Θ Γ Vm : Matrix V V ℝ}
    (hΘ : Θ.IsHermitian) (hV : Vm.IsHermitian) (hpd : (Θ ⊙ Γ).PosDef)
    {t : ℝ} (ht : (Θ ⊙ (Γ + t • Vm)).PosDef) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ (hΘ.hadamard hV)).eigenvalues
    (∀ i : V, 0 < 1 + t * lam i) ∧ -Real.log (Θ ⊙ (Γ + t • Vm)).det =
      -Real.log (Θ ⊙ Γ).det - ∑ i : V, Real.log (1 + t * lam i) :=
  hadamard_pencil_neg_log_det_eq hpd (hΘ.hadamard hV) ht

omit [Fintype V] [DecidableEq V] in
private lemma isOpen_hadamard_pencil_posDef [Finite V] {Θ Γ Vm : Matrix V V ℝ}
    (hpd : (Θ ⊙ Γ).PosDef) (hΘV : (Θ ⊙ Vm).IsHermitian) :
    IsOpen {t : ℝ | (Θ ⊙ (Γ + t • Vm)).PosDef} := by
  let _ := Fintype.ofFinite V; classical
  let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV).eigenvalues
  rw [show {t : ℝ | (Θ ⊙ (Γ + t • Vm)).PosDef} = ⋂ i : V, {t : ℝ | 0 < 1 + t * lam i} by
    ext t; simpa [Set.mem_iInter] using hadamard_pencil_posDef_iff hpd hΘV t]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))

/-- First directional derivative of `s ↦ -Real.log (Θ ⊙ (Γ + s • Vm)).det`. -/
theorem hasDerivAt_neg_log_det_hadamard_line {Θ Γ Vm : Matrix V V ℝ}
    (hpd : (Θ ⊙ Γ).PosDef) (hΘV : (Θ ⊙ Vm).IsHermitian)
    {t : ℝ} (ht : (Θ ⊙ (Γ + t • Vm)).PosDef) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV).eigenvalues
    HasDerivAt (fun s : ℝ ↦ -Real.log (Θ ⊙ (Γ + s • Vm)).det)
      (-∑ i : V, lam i / (1 + t * lam i)) t := by
  intro lam
  refine HasDerivAt.congr_of_eventuallyEq
    ((HasDerivAt.fun_sum fun i _ ↦ (by simpa using ((hasDerivAt_id t).mul_const (lam i)).const_add 1
      : HasDerivAt (fun s : ℝ ↦ 1 + s * lam i) (lam i) t).log
      ((hadamard_pencil_posDef_iff hpd hΘV t).mp ht i).ne').const_sub (-Real.log (Θ ⊙ Γ).det)) ?_
  filter_upwards [(isOpen_hadamard_pencil_posDef hpd hΘV).mem_nhds ht] with s hs
  exact (hadamard_pencil_neg_log_det_eq hpd hΘV hs).2

/-- Second directional derivative along a symmetric Hadamard direction. -/
theorem hasDerivAt_deriv_neg_log_det_hadamard_line {Θ Γ Vm : Matrix V V ℝ}
    (hpd : (Θ ⊙ Γ).PosDef) (hΘV : (Θ ⊙ Vm).IsHermitian)
    {t : ℝ} (ht : (Θ ⊙ (Γ + t • Vm)).PosDef) :
    let lam := (Matrix.isHermitian_sqrt_mul_mul_sqrt (Θ ⊙ Γ)⁻¹ hΘV).eigenvalues
    HasDerivAt (fun s : ℝ ↦ -∑ i : V, lam i / (1 + s * lam i))
      (∑ i : V, lam i ^ 2 / (1 + t * lam i) ^ 2) t := by
  intro lam
  have hlam : ∀ i : V, 0 < 1 + t * lam i := (hadamard_pencil_posDef_iff hpd hΘV t).mp ht
  simpa only [← Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun i _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * lam i) (lam i) t := by
      simpa using ((hasDerivAt_id t).mul_const (lam i)).const_add 1
    refine ((hlin.inv (hlam i).ne').const_mul (lam i)).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv (by ring)
    change -(lam i * (1 + s * lam i)⁻¹) = -(lam i / (1 + s * lam i)); rw [div_eq_mul_inv]

end SpectralLineConvexity

section FactorConvexity

private lemma convex_setOf_hadamard_posDef_right {V : Type*} (Θ : Matrix V V ℝ) :
    Convex ℝ {Γ : Matrix V V ℝ | (Θ ⊙ Γ).PosDef} := by
  rw [convex_iff_forall_pos]; intro Γ₁ h₁ Γ₂ h₂ a b ha hb _; rw [Set.mem_ofPred_eq]
  rw [Matrix.hadamard_add, Matrix.hadamard_smul, Matrix.hadamard_smul]
  exact (h₁.smul ha).add (h₂.smul hb)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-factor convexity of `-\log \det(\Theta \odot \Gamma)` on `{Γ | (Θ ⊙ Γ).PosDef}`. -/
theorem convexOn_neg_log_det_hadamard_right (Θ : Matrix V V ℝ) :
    ConvexOn ℝ {Γ : Matrix V V ℝ | (Θ ⊙ Γ).PosDef} (fun Γ ↦ -Real.log (Θ ⊙ Γ).det) := by
  rw [convexOn_iff_forall_line]
  refine ⟨convex_setOf_hadamard_posDef_right Θ, fun Γ hΓ Vm ↦ ?_⟩
  let D : Set ℝ := {t : ℝ | Γ + t • Vm ∈ {Γ' : Matrix V V ℝ | (Θ ⊙ Γ').PosDef}}
  have hD_conv : Convex ℝ D := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    simpa only [D, Set.mem_ofPred_eq, smul_eq_mul, line_comb Γ Vm hab] using
      (convex_setOf_hadamard_posDef_right Θ) ht₁ ht₂ ha hb hab
  by_cases hsingleton : ∀ t ∈ D, t = 0
  · refine ⟨hD_conv, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    rw [hsingleton t₁ ht₁, hsingleton t₂ ht₂]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_smul]; rw [← add_mul, hab, one_mul]
  · push Not at hsingleton; obtain ⟨t₀, ht₀, ht₀_ne⟩ := hsingleton
    have hΘV : (Θ ⊙ Vm).IsHermitian := by
      have hsmul : (t₀ • (Θ ⊙ Vm)).IsHermitian := by
        rw [show t₀ • (Θ ⊙ Vm) = Θ ⊙ (Γ + t₀ • Vm) - Θ ⊙ Γ by
          rw [Matrix.hadamard_add, Matrix.hadamard_smul, add_sub_cancel_left]]
        exact ht₀.isHermitian.sub hΓ.isHermitian
      rw [(inv_smul_smul₀ ht₀_ne (Θ ⊙ Vm)).symm]; exact hsmul.smul (star_trivial t₀⁻¹)
    exact convexOn_of_hasDerivWithinAt2_nonneg hD_conv
      (fun t ht ↦ (hasDerivAt_neg_log_det_hadamard_line hΓ hΘV ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasDerivAt_neg_log_det_hadamard_line hΓ hΘV
        (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hasDerivAt_deriv_neg_log_det_hadamard_line hΓ hΘV
        (interior_subset ht)).hasDerivWithinAt)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Left-factor convexity of `-\log \det(\Theta \odot \Gamma)` on `{Θ | (Θ ⊙ Γ).PosDef}`. -/
theorem convexOn_neg_log_det_hadamard_left (Γ : Matrix V V ℝ) :
    ConvexOn ℝ {Θ : Matrix V V ℝ | (Θ ⊙ Γ).PosDef} (fun Θ ↦ -Real.log (Θ ⊙ Γ).det) := by
  rw [show {Θ : Matrix V V ℝ | (Θ ⊙ Γ).PosDef} = {Θ : Matrix V V ℝ | (Γ ⊙ Θ).PosDef} by
    ext Θ; simp [Matrix.hadamard_comm]]
  exact (convexOn_neg_log_det_hadamard_right Γ).congr fun Θ _ ↦ by rw [Matrix.hadamard_comm]

/-- Right-factor convexity on `{Γ | Γ.PosDef}` when `Θ.PosDef` via `Matrix.PosDef.hadamard`. -/
theorem convexOn_neg_log_det_hadamard_right_posDef {Θ : Matrix V V ℝ} (hΘ : Θ.PosDef) :
    ConvexOn ℝ {Γ : Matrix V V ℝ | Γ.PosDef} (fun Γ ↦ -Real.log (Θ ⊙ Γ).det) :=
  (convexOn_neg_log_det_hadamard_right Θ).subset (fun _ hΓ ↦ hΘ.hadamard hΓ)
    TauCeti.convex_setOfPred_posDef

/-- Left-factor convexity on `{Θ | Θ.PosDef}` when `Γ.PosDef`. -/
theorem convexOn_neg_log_det_hadamard_left_posDef {Γ : Matrix V V ℝ} (hΓ : Γ.PosDef) :
    ConvexOn ℝ {Θ : Matrix V V ℝ | Θ.PosDef} (fun Θ ↦ -Real.log (Θ ⊙ Γ).det) :=
  (convexOn_neg_log_det_hadamard_left Γ).subset (fun _ hΘ ↦ hΘ.hadamard hΓ)
    TauCeti.convex_setOfPred_posDef

end FactorConvexity

end BiConvexity

/-! ### 4. ADMM Gradients and Soft-Thresholding Optimality (Section 2.3 & Appendix A) -/

section GradientDefs

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- Smooth gradient `(10)` of the augmented Lagrangian with respect to $\Gamma_l$. -/
def gradGamma (S_l : Matrix V V ℝ) (mu : ℝ) (Θ Γ_l Γbar : Matrix V V ℝ) : Matrix V V ℝ :=
  S_l ⊙ Θ - Θ ⊙ (Θ ⊙ Γ_l)⁻¹ + 2 • mu • (Γ_l - Γbar)

lemma gradGamma_def (S_l : Matrix V V ℝ) (mu : ℝ) (Θ Γ_l Γbar : Matrix V V ℝ) :
    gradGamma S_l mu Θ Γ_l Γbar = S_l ⊙ Θ - Θ ⊙ (Θ ⊙ Γ_l)⁻¹ + 2 • mu • (Γ_l - Γbar) := rfl

@[simp, grind =] lemma gradGamma_apply (S_l : Matrix V V ℝ) (mu : ℝ) (Θ Γ_l Γbar : Matrix V V ℝ)
    (i j : V) : gradGamma S_l mu Θ Γ_l Γbar i j =
      S_l i j * Θ i j - Θ i j * (Θ ⊙ Γ_l)⁻¹ i j + 2 * (mu * (Γ_l i j - Γbar i j)) := by
  simp [gradGamma_def, two_smul, smul_eq_mul]; ring

variable [Fintype ι]

/-- Smooth part of the $\Theta$-gradient `(8)` / `(12)` holding $\overline{\Gamma}$ fixed. -/
def gradThetaSmooth (S : ι → Matrix V V ℝ) (delta : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : Matrix V V ℝ :=
  -∑ l : ι, Γ l ⊙ (Θ ⊙ Γ l)⁻¹ + ∑ l : ι, S l ⊙ Γ l + B + delta⁻¹ • (Θ - R)

lemma gradThetaSmooth_def (S : ι → Matrix V V ℝ) (delta : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : gradThetaSmooth S delta Θ Γ R B =
      -∑ l : ι, Γ l ⊙ (Θ ⊙ Γ l)⁻¹ + ∑ l : ι, S l ⊙ Γ l + B + delta⁻¹ • (Θ - R) := rfl

@[simp, grind =] lemma gradThetaSmooth_apply (S : ι → Matrix V V ℝ) (delta : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (i j : V) : gradThetaSmooth S delta Θ Γ R B i j =
      -(∑ l : ι, Γ l i j * (Θ ⊙ Γ l)⁻¹ i j) + (∑ l : ι, S l i j * Γ l i j) + B i j +
        delta⁻¹ * (Θ i j - R i j) := by
  simp [gradThetaSmooth_def, Matrix.sum_apply, smul_eq_mul]

/-- Augmented Lagrangian with fixed indicator `Γbar` for the inner `Θ`-subproblem `(12)`. -/
def mglassoAugLagSmooth (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Γbar Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : ℝ :=
  -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
    lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
    mu * ∑ l : ι, frobeniusNormSq (Γ l - Γbar)

lemma mglassoAugLagSmooth_def (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Γbar Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : mglassoAugLagSmooth S lam mu delta Γbar Θ Γ R B =
      -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
      lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
      mu * ∑ l : ι, frobeniusNormSq (Γ l - Γbar) := rfl

@[simp] lemma mglassoAugLagSmooth_supportIndicator (S : ι → Matrix V V ℝ) (lam mu delta : ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) :
    mglassoAugLagSmooth S lam mu delta (supportIndicator Θ) Θ Γ R B =
      mglassoAugLag S lam mu delta Θ Γ R B := rfl

end GradientDefs

section SubproblemConvexity

private lemma convex_pi_hadamard_posDef {V ι : Type*} (Θ : Matrix V V ℝ) :
    Convex ℝ {Γ : ι → Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef} :=
  fun _ h₁ _ h₂ _ _ ha hb hab l ↦
    (convex_setOf_hadamard_posDef_right Θ) (h₁ l) (h₂ l) ha hb hab

private lemma convex_pi_hadamard_posDef_left {V ι : Type*} (Γ : ι → Matrix V V ℝ) :
    Convex ℝ {Θ : Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef} := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb hab l
  rw [Matrix.hadamard_comm]
  have h₁' : (Γ l ⊙ Θ₁).PosDef := by rw [Matrix.hadamard_comm]; exact h₁ l
  have h₂' : (Γ l ⊙ Θ₂).PosDef := by rw [Matrix.hadamard_comm]; exact h₂ l
  exact (convex_setOf_hadamard_posDef_right (Γ l)) h₁' h₂' ha hb hab

private lemma convexOn_finset_sum {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset κ) (f : κ → E → ℝ)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_frobeniusNormSq_sub {V : Type*} [Fintype V] (C : Matrix V V ℝ) :
    ConvexOn ℝ Set.univ (fun M : Matrix V V ℝ ↦ frobeniusNormSq (M - C)) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  change frobeniusNormSq (a • M₁ + b • M₂ - C) ≤
    a * frobeniusNormSq (M₁ - C) + b * frobeniusNormSq (M₂ - C)
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set x := M₁ i j - C i j
  set y := M₂ i j - C i j
  have hxy : a * M₁ i j + b * M₂ i j - C i j = a * x + b * y := by
    calc a * M₁ i j + b * M₂ i j - C i j
        = a * M₁ i j + b * M₂ i j - (a + b) * C i j := by rw [hab, one_mul]
      _ = a * x + b * y := by dsimp only [x, y]; ring
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  rw [hxy]
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private def evalGammaLM {V ι : Type*} (l : ι) : (ι → Matrix V V ℝ) →ₗ[ℝ] Matrix V V ℝ where
  toFun Γ := Γ l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

private lemma convexOn_gamma_core
    (S : ι → Matrix V V ℝ) {mu : ℝ} (hmu : 0 ≤ mu) (Θ Γbar : Matrix V V ℝ) (c₀ : ℝ) :
    ConvexOn ℝ {Γ : ι → Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
      (fun Γ ↦ (∑ l : ι, (-Real.log (Θ ⊙ Γ l).det + (S l * (Θ ⊙ Γ l)).trace)) + c₀ +
        mu * ∑ l : ι, frobeniusNormSq (Γ l - Γbar)) := by
  let s : Set (ι → Matrix V V ℝ) := {Γ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
  have hs : Convex ℝ s := convex_pi_hadamard_posDef Θ
  have hlog : ConvexOn ℝ s (fun Γ ↦ ∑ l : ι, -Real.log (Θ ⊙ Γ l).det) :=
    convexOn_finset_sum hs Finset.univ (fun l Γ ↦ -Real.log (Θ ⊙ Γ l).det) fun l _ ↦
      ((convexOn_neg_log_det_hadamard_right Θ).comp_linearMap (evalGammaLM l)).subset
        (fun _ hΓ ↦ hΓ l) hs
  let htrLM : (ι → Matrix V V ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Γ ↦ ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace
      map_add' := fun Γ₁ Γ₂ ↦ by
        simp only [Pi.add_apply, Matrix.hadamard_add, Matrix.mul_add, Matrix.trace_add,
          Finset.sum_add_distrib]
      map_smul' := fun c Γ ↦ by
        simp only [Pi.smul_apply, Matrix.hadamard_smul, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  have hpen : ConvexOn ℝ s (fun Γ ↦ mu * ∑ l : ι, frobeniusNormSq (Γ l - Γbar)) :=
    (convexOn_finset_sum hs Finset.univ (fun l Γ ↦ frobeniusNormSq (Γ l - Γbar)) fun l _ ↦
      ((convexOn_frobeniusNormSq_sub Γbar).comp_linearMap (evalGammaLM l)).subset
        (Set.subset_univ s) hs).smul hmu
  refine (((hlog.add (htrLM.convexOn hs)).add (convexOn_const c₀ hs)).add hpen).congr
    fun Γ _ ↦ ?_
  dsimp only [Pi.add_apply, htrLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.sum_add_distrib]

/-- For `0 ≤ mu` and fixed `Θ`, the penalized Mglasso objective `(1)`
`Γ ↦ mglassoPenObj S lam mu Θ Γ` is convex on `{Γ | ∀ l, (Θ ⊙ Γ l).PosDef}`. -/
theorem convexOn_mglassoPenObj_gamma
    (S : ι → Matrix V V ℝ) (lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) (Θ : Matrix V V ℝ) :
    ConvexOn ℝ {Γ : ι → Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
      (fun Γ ↦ mglassoPenObj S lam mu Θ Γ) :=
  convexOn_gamma_core S hmu Θ (supportIndicator Θ) (lam * offDiagL1Norm Θ)

/-- For `0 < delta`, the fixed-indicator augmented Lagrangian `(12)`
`Θ ↦ mglassoAugLagSmooth S lam mu delta Γbar Θ Γ R B` is convex on `{Θ | ∀ l, (Θ ⊙ Γ l).PosDef}`.
-/
theorem convexOn_mglassoAugLagSmooth_theta
    (S : ι → Matrix V V ℝ) (lam mu : ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (Γbar : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) :
    ConvexOn ℝ {Θ : Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
      (fun Θ ↦ mglassoAugLagSmooth S lam mu delta Γbar Θ Γ R B) := by
  let s : Set (Matrix V V ℝ) := {Θ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
  have hs : Convex ℝ s := convex_pi_hadamard_posDef_left Γ
  have hlog : ConvexOn ℝ s (fun Θ ↦ ∑ l : ι, -Real.log (Θ ⊙ Γ l).det) :=
    convexOn_finset_sum hs Finset.univ (fun l Θ ↦ -Real.log (Θ ⊙ Γ l).det) fun l _ ↦
      (convexOn_neg_log_det_hadamard_left (Γ l)).subset (fun _ hΘ ↦ hΘ l) hs
  let hlinLM : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Θ ↦ (∑ l : ι, (S l * (Θ ⊙ Γ l)).trace) + (B * Θ).trace
      map_add' := fun Θ₁ Θ₂ ↦ by
        simp only [Matrix.add_hadamard, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c Θ ↦ by
        simp only [Matrix.smul_hadamard, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          RingHom.id_apply]
        rw [← Finset.mul_sum]; ring }
  have hfrob : ConvexOn ℝ s (fun Θ ↦ (1 / (2 * delta)) * frobeniusNormSq (Θ - R)) :=
    ((convexOn_frobeniusNormSq_sub R).subset (Set.subset_univ s) hs).smul (by positivity)
  let c₀ : ℝ := lam * offDiagL1Norm R - (B * R).trace +
    mu * ∑ l : ι, frobeniusNormSq (Γ l - Γbar)
  refine (((hlog.add (hlinLM.convexOn hs)).add hfrob).add (convexOn_const c₀ hs)).congr
    fun Θ _ ↦ ?_
  dsimp only [Pi.add_apply, hlinLM, LinearMap.coe_mk, AddHom.coe_mk, c₀]
  simp only [mglassoAugLagSmooth_def, Finset.sum_neg_distrib, Matrix.mul_sub, Matrix.trace_sub]
  ring

/-- For `0 ≤ mu` and fixed `Γbar, Θ`, the fixed-indicator augmented Lagrangian
`Γ ↦ mglassoAugLagSmooth S lam mu delta Γbar Θ Γ R B` is convex on `{Γ | ∀ l, (Θ ⊙ Γ l).PosDef}`.
-/
theorem convexOn_mglassoAugLagSmooth_gamma
    (S : ι → Matrix V V ℝ) (lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) (delta : ℝ)
    (Γbar Θ R B : Matrix V V ℝ) :
    ConvexOn ℝ {Γ : ι → Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
      (fun Γ ↦ mglassoAugLagSmooth S lam mu delta Γbar Θ Γ R B) := by
  let c₀ : ℝ := lam * offDiagL1Norm R + (B * (Θ - R)).trace +
    (1 / (2 * delta)) * frobeniusNormSq (Θ - R)
  refine (convexOn_gamma_core S hmu Θ Γbar c₀).congr fun Γ _ ↦ ?_
  simp only [mglassoAugLagSmooth_def, Finset.sum_add_distrib, Finset.sum_neg_distrib, c₀]
  ring

/-- For `0 ≤ mu` and fixed `Θ`, the augmented Lagrangian `(3)`
`Γ ↦ mglassoAugLag S lam mu delta Θ Γ R B` is convex on `{Γ | ∀ l, (Θ ⊙ Γ l).PosDef}`. -/
theorem convexOn_mglassoAugLag_gamma
    (S : ι → Matrix V V ℝ) (lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) (delta : ℝ)
    (Θ R B : Matrix V V ℝ) :
    ConvexOn ℝ {Γ : ι → Matrix V V ℝ | ∀ l : ι, (Θ ⊙ Γ l).PosDef}
      (fun Γ ↦ mglassoAugLag S lam mu delta Θ Γ R B) :=
  convexOn_mglassoAugLagSmooth_gamma S lam hmu delta (supportIndicator Θ) Θ R B

end SubproblemConvexity

section MatrixCalculus

open scoped Matrix.Norms.Operator

private lemma sum_update_eq {V ι α : Type*} [AddCommMonoid α] [Fintype ι] [DecidableEq ι]
    (g : ι → Matrix V V ℝ) (l₀ : ι) (X : Matrix V V ℝ) (f : ι → Matrix V V ℝ → α) :
    (∑ l : ι, f l (Function.update g l₀ X l)) = f l₀ X + ∑ l ∈ Finset.univ.erase l₀, f l (g l) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀), Function.update_self]
  exact congrArg (f l₀ X + ·) <| Finset.sum_congr rfl fun l hl ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

variable {V ι : Type*} [Fintype V]

private noncomputable def hadamardLeftCLM (A : Matrix V V ℝ) :=
  ({ toFun := fun X : Matrix V V ℝ ↦ A ⊙ X, map_add' := fun X Y ↦ Matrix.hadamard_add A X Y,
     map_smul' := fun c X ↦ Matrix.hadamard_smul A X c } :
    Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ).mkContinuous (Matrix.entryMaxNorm A) fun X ↦ by
      change ‖A ⊙ X‖ ≤ Matrix.entryMaxNorm A * ‖X‖
      rw [← lInfOpNorm_eq_linfty_opNorm, lInfOpNorm_le_iff]
      refine ⟨mul_nonneg (Matrix.entryMaxNorm_nonneg A) (norm_nonneg X), fun i ↦ ?_⟩
      calc ∑ j : V, |A i j * X i j|
          ≤ ∑ j : V, Matrix.entryMaxNorm A * |X i j| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right
              (Matrix.abs_entry_le_entryMaxNorm A i j) (abs_nonneg _)
        _ ≤ Matrix.entryMaxNorm A * ‖X‖ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (((lInfOpNorm_le_iff X).mp (lInfOpNorm_eq_linfty_opNorm X).le).2 i)
              (Matrix.entryMaxNorm_nonneg A)

@[simp] private lemma hadamardLeftCLM_apply (A H : Matrix V V ℝ) :
    hadamardLeftCLM A H = A ⊙ H := rfl

private noncomputable def entryEvalCLM (i j : V) :=
  ({ toFun := fun X : Matrix V V ℝ ↦ X i j, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : Matrix V V ℝ →ₗ[ℝ] ℝ).mkContinuous 1 fun X ↦ by
      change ‖X i j‖ ≤ 1 * ‖X‖
      simpa only [one_mul, Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm X i j

@[simp] private lemma entryEvalCLM_apply (i j : V) (H : Matrix V V ℝ) :
    entryEvalCLM i j H = H i j := rfl

private noncomputable def tracePairingCLM (G : Matrix V V ℝ) :=
  ({ toFun := fun H : Matrix V V ℝ ↦ (G * H).trace,
     map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add],
     map_smul' := fun c H ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl } :
    Matrix V V ℝ →ₗ[ℝ] ℝ).mkContinuous (Matrix.entryL1Norm G) fun H ↦ by
      change ‖(G * H).trace‖ ≤ Matrix.entryL1Norm G * ‖H‖; rw [Real.norm_eq_abs]
      dsimp only [Matrix.trace, Matrix.diag_apply]; simp_rw [Matrix.mul_apply]
      calc |∑ i : V, ∑ j : V, G i j * H j i|
          ≤ ∑ i : V, ∑ j : V, |G i j * H j i| := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : V, ∑ j : V, |G i j| * ‖H‖ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
            fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm H j i)
                (abs_nonneg _)
        _ = Matrix.entryL1Norm G * ‖H‖ := by
            rw [Matrix.entryL1Norm_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

@[simp] private lemma tracePairingCLM_apply (G H : Matrix V V ℝ) :
    tracePairingCLM G H = (G * H).trace := rfl

private lemma hasFDerivAt_frobeniusNormSq_sub (C X : Matrix V V ℝ) :
    HasFDerivAt (fun M : Matrix V V ℝ ↦ frobeniusNormSq (M - C))
      (∑ i : V, ∑ j : V, (2 * (X i j - C i j)) • entryEvalCLM i j) X := by
  rw [show (fun M : Matrix V V ℝ ↦ frobeniusNormSq (M - C)) =
      fun M : Matrix V V ℝ ↦ ∑ i : V, ∑ j : V, (M i j - C i j) • (M i j - C i j) from
    funext fun M ↦ by simp [frobeniusNormSq_def, sq, smul_eq_mul]]
  refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hsub := ((entryEvalCLM i j).hasFDerivAt (x := X)).sub_const (C i j)
  refine (hsub.smul hsub).congr_fderiv ?_
  ext H; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    entryEvalCLM_apply, smul_eq_mul]; ring

private lemma trace_mul_hadamard_left {A B H : Matrix V V ℝ} (hB : B.IsHermitian) :
    (A * (B ⊙ H)).trace = ((B ⊙ A) * H).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show B k i = B i k by simpa using hB.apply i k]; ring

private lemma trace_mul_sub_scale {A H : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    c * (∑ i : V, ∑ j : V, 2 * A i j * H i j) = ((2 * c) • A * H).trace := by
  have htr : (∑ i : V, ∑ j : V, A i j * H i j) = (A * H).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [show A i j = A j i by simpa using hA.apply j i]
  calc c * (∑ i : V, ∑ j : V, 2 * A i j * H i j)
      = (2 * c) * ∑ i : V, ∑ j : V, A i j * H i j := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    _ = ((2 * c) • A * H).trace := by rw [htr]; simp [Matrix.smul_mul, Matrix.trace_smul]

variable [DecidableEq V] [Fintype ι]

/-- Exact Fréchet derivative of `mglassoAugLagSmooth` wrt `Γ_{l₀}` for general `Γbar` (`(10)`). -/
theorem hasFDerivAt_mglassoAugLagSmooth_gamma [DecidableEq ι]
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Γbar Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (l₀ : ι)
    (hΘ : Θ.IsHermitian) (hΓbar : Γbar.IsHermitian) (hΓ : (Γ l₀).IsHermitian)
    (hpd : (Θ ⊙ Γ l₀).PosDef) :
    HasFDerivAt
      (fun X : Matrix V V ℝ ↦
        mglassoAugLagSmooth S lam mu delta Γbar Θ (Function.update Γ l₀ X) R B)
      ((⟨Matrix.traceLinearMap V ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix V V ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix V V ℝ) (gradGamma (S l₀) mu Θ (Γ l₀) Γbar))) (Γ l₀) := by
  let constRest : ℝ := -(∑ l ∈ Finset.univ.erase l₀, Real.log (Θ ⊙ Γ l).det) +
    (∑ l ∈ Finset.univ.erase l₀, (S l * (Θ ⊙ Γ l)).trace) + lam * offDiagL1Norm R +
    (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
    mu * ∑ l ∈ Finset.univ.erase l₀, frobeniusNormSq (Γ l - Γbar)
  rw [show (fun X ↦ mglassoAugLagSmooth S lam mu delta Γbar Θ (Function.update Γ l₀ X) R B) =
      fun X ↦ (-Real.log (Θ ⊙ X).det + (S l₀ * (Θ ⊙ X)).trace +
        mu * frobeniusNormSq (X - Γbar)) + constRest from funext fun X ↦ by
    rw [mglassoAugLagSmooth_def, sum_update_eq Γ l₀ X (fun _ M ↦ Real.log (Θ ⊙ M).det),
      sum_update_eq Γ l₀ X (fun l M ↦ (S l * (Θ ⊙ M)).trace),
      sum_update_eq Γ l₀ X (fun _ M ↦ frobeniusNormSq (M - Γbar))]
    dsimp only [constRest]; ring]
  have hlog := ((Matrix.hasFDerivAt_log_det_of_posDef hpd).comp (Γ l₀)
    (hadamardLeftCLM Θ).hasFDerivAt).neg
  have htr : HasFDerivAt (fun X : Matrix V V ℝ ↦ (S l₀ * (Θ ⊙ X)).trace)
      ((tracePairingCLM (S l₀)).comp (hadamardLeftCLM Θ)) (Γ l₀) :=
    ((tracePairingCLM (S l₀)).comp (hadamardLeftCLM Θ)).hasFDerivAt
  have hfrob := (hasFDerivAt_frobeniusNormSq_sub Γbar (Γ l₀)).const_smul mu
  refine ((hlog.add htr).add hfrob).add_const constRest |>.congr_fderiv ?_
  ext H; simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    hadamardLeftCLM_apply, entryEvalCLM_apply, tracePairingCLM_apply, smul_eq_mul]
  have h3 := trace_mul_sub_scale (H := H) (hΓ.sub hΓbar) mu
  simp only [Matrix.sub_apply] at h3
  change -((Θ ⊙ Γ l₀)⁻¹ * (Θ ⊙ H)).trace + (S l₀ * (Θ ⊙ H)).trace +
      mu * ∑ i : V, ∑ j : V, 2 * (Γ l₀ i j - Γbar i j) * H i j =
    (gradGamma (S l₀) mu Θ (Γ l₀) Γbar * H).trace
  rw [trace_mul_hadamard_left hΘ, trace_mul_hadamard_left hΘ, Matrix.hadamard_comm Θ (S l₀), h3,
    gradGamma_def, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
    show (2 • mu • (Γ l₀ - Γbar) * H).trace = ((2 * mu) • (Γ l₀ - Γbar) * H).trace by
      simp [two_smul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]; ring]; ring

/-- Evaluation of the Fréchet derivative of `mglassoAugLagSmooth` with respect to `Γ_{l₀}`. -/
theorem fderiv_mglassoAugLagSmooth_gamma_apply [DecidableEq ι]
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Γbar Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (l₀ : ι)
    (hΘ : Θ.IsHermitian) (hΓbar : Γbar.IsHermitian) (hΓ : (Γ l₀).IsHermitian)
    (hpd : (Θ ⊙ Γ l₀).PosDef) (H : Matrix V V ℝ) :
    fderiv ℝ
      (fun X : Matrix V V ℝ ↦
        mglassoAugLagSmooth S lam mu delta Γbar Θ (Function.update Γ l₀ X) R B)
      (Γ l₀) H = (gradGamma (S l₀) mu Θ (Γ l₀) Γbar * H).trace :=
  DFunLike.congr_fun
    (hasFDerivAt_mglassoAugLagSmooth_gamma S lam mu delta Γbar Θ Γ R B l₀
      hΘ hΓbar hΓ hpd).fderiv H

/-- Exact Fréchet derivative of the augmented Lagrangian `(3)` wrt `Γ_{l₀}` (`(10)`). -/
theorem hasFDerivAt_mglassoAugLag_gamma [DecidableEq ι]
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (l₀ : ι)
    (hΘ : Θ.IsHermitian) (hΓ : (Γ l₀).IsHermitian) (hpd : (Θ ⊙ Γ l₀).PosDef) :
    HasFDerivAt
      (fun X : Matrix V V ℝ ↦ mglassoAugLag S lam mu delta Θ (Function.update Γ l₀ X) R B)
      ((⟨Matrix.traceLinearMap V ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix V V ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix V V ℝ)
          (gradGamma (S l₀) mu Θ (Γ l₀) (supportIndicator Θ)))) (Γ l₀) :=
  hasFDerivAt_mglassoAugLagSmooth_gamma S lam mu delta (supportIndicator Θ) Θ Γ R B l₀
    hΘ (isHermitian_supportIndicator hΘ) hΓ hpd

/-- Evaluation of the Fréchet derivative of `mglassoAugLag` with respect to `Γ_{l₀}`. -/
theorem fderiv_mglassoAugLag_gamma_apply [DecidableEq ι]
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (l₀ : ι) (hΘ : Θ.IsHermitian)
    (hΓ : (Γ l₀).IsHermitian) (hpd : (Θ ⊙ Γ l₀).PosDef) (H : Matrix V V ℝ) :
    fderiv ℝ (fun X : Matrix V V ℝ ↦ mglassoAugLag S lam mu delta Θ (Function.update Γ l₀ X) R B)
      (Γ l₀) H = (gradGamma (S l₀) mu Θ (Γ l₀) (supportIndicator Θ) * H).trace :=
  DFunLike.congr_fun
    (hasFDerivAt_mglassoAugLag_gamma S lam mu delta Θ Γ R B l₀ hΘ hΓ hpd).fderiv H

/-- Exact Fréchet derivative of `mglassoAugLagSmooth` wrt `Θ` holding `Γbar` fixed (`(8)`/`(12)`).
-/
theorem hasFDerivAt_mglassoAugLag_theta_smooth
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Γbar Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hΘ : Θ.IsHermitian) (hR : R.IsHermitian)
    (hΓ : ∀ l, (Γ l).IsHermitian) (hpd : ∀ l, (Θ ⊙ Γ l).PosDef) :
    HasFDerivAt (fun X : Matrix V V ℝ ↦ mglassoAugLagSmooth S lam mu delta Γbar X Γ R B)
      ((⟨Matrix.traceLinearMap V ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix V V ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix V V ℝ) (gradThetaSmooth S delta Θ Γ R B))) Θ := by
  let constRest : ℝ := lam * offDiagL1Norm R + mu * ∑ l : ι, frobeniusNormSq (Γ l - Γbar)
  rw [show (fun X ↦ mglassoAugLagSmooth S lam mu delta Γbar X Γ R B) =
      fun X ↦ (-∑ l : ι, Real.log (X ⊙ Γ l).det + ∑ l : ι, (S l * (X ⊙ Γ l)).trace +
        (B * (X - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (X - R)) + constRest from
    funext fun X ↦ by rw [mglassoAugLagSmooth_def]; dsimp only [constRest]; ring]
  have hlog : HasFDerivAt (fun X : Matrix V V ℝ ↦ -∑ l : ι, Real.log (X ⊙ Γ l).det)
      (-∑ l : ι, (tracePairingCLM (Θ ⊙ Γ l)⁻¹).comp (hadamardLeftCLM (Γ l))) Θ := by
    refine (HasFDerivAt.fun_sum fun l _ ↦ ?_).neg
    have hpd' : (Γ l ⊙ Θ).PosDef := by rw [Matrix.hadamard_comm]; exact hpd l
    rw [show (fun X : Matrix V V ℝ ↦ Real.log (X ⊙ Γ l).det) =
      fun X ↦ Real.log (Γ l ⊙ X).det from funext fun X ↦ by rw [Matrix.hadamard_comm]]
    refine ((Matrix.hasFDerivAt_log_det_of_posDef hpd').comp Θ
      (hadamardLeftCLM (Γ l)).hasFDerivAt).congr_fderiv ?_
    ext H; change ((Γ l ⊙ Θ)⁻¹ * (Γ l ⊙ H)).trace = ((Θ ⊙ Γ l)⁻¹ * (Γ l ⊙ H)).trace
    rw [Matrix.hadamard_comm (Γ l) Θ]
  have htr : HasFDerivAt (fun X : Matrix V V ℝ ↦ ∑ l : ι, (S l * (X ⊙ Γ l)).trace)
      (∑ l : ι, (tracePairingCLM (S l)).comp (hadamardLeftCLM (Γ l))) Θ :=
    HasFDerivAt.fun_sum fun l _ ↦ by
      rw [show (fun X : Matrix V V ℝ ↦ (S l * (X ⊙ Γ l)).trace) =
        fun X ↦ (tracePairingCLM (S l)).comp (hadamardLeftCLM (Γ l)) X from
        funext fun X ↦ by simp [Matrix.hadamard_comm]]
      exact ((tracePairingCLM (S l)).comp (hadamardLeftCLM (Γ l))).hasFDerivAt
  have hB : HasFDerivAt (fun X : Matrix V V ℝ ↦ (B * (X - R)).trace) (tracePairingCLM B) Θ := by
    rw [show (fun X : Matrix V V ℝ ↦ (B * (X - R)).trace) =
      fun X ↦ tracePairingCLM B X - (B * R).trace from
      funext fun X ↦ by simp [Matrix.mul_sub, Matrix.trace_sub]]
    exact (tracePairingCLM B).hasFDerivAt.sub_const (B * R).trace
  have hfrob := (hasFDerivAt_frobeniusNormSq_sub R Θ).const_smul (1 / (2 * delta))
  refine (((hlog.add htr).add hB).add hfrob).add_const constRest |>.congr_fderiv ?_
  ext H; simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    hadamardLeftCLM_apply, entryEvalCLM_apply, tracePairingCLM_apply, smul_eq_mul]
  have h1 : (∑ l : ι, ((Θ ⊙ Γ l)⁻¹ * (Γ l ⊙ H)).trace) =
      ((∑ l : ι, Γ l ⊙ (Θ ⊙ Γ l)⁻¹) * H).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun l _ ↦ trace_mul_hadamard_left (hΓ l)
  have h2 : (∑ l : ι, (S l * (Γ l ⊙ H)).trace) = ((∑ l : ι, S l ⊙ Γ l) * H).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Matrix.hadamard_comm (S l) (Γ l)]; exact trace_mul_hadamard_left (hΓ l)
  have h3 := trace_mul_sub_scale (H := H) (hΘ.sub hR) (1 / (2 * delta))
  simp only [Matrix.sub_apply, show 2 * (1 / (2 * delta)) = delta⁻¹ by ring] at h3
  change -(∑ l : ι, ((Θ ⊙ Γ l)⁻¹ * (Γ l ⊙ H)).trace) + (∑ l : ι, (S l * (Γ l ⊙ H)).trace) +
      (B * H).trace + (1 / (2 * delta)) * ∑ i : V, ∑ j : V, 2 * (Θ i j - R i j) * H i j =
    (gradThetaSmooth S delta Θ Γ R B * H).trace
  rw [h1, h2, h3, gradThetaSmooth_def, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.neg_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg]

/-- Evaluation of the Fréchet derivative of `mglassoAugLagSmooth` with respect to `Θ`. -/
theorem fderiv_mglassoAugLag_theta_smooth_apply
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (Γbar Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hΘ : Θ.IsHermitian) (hR : R.IsHermitian)
    (hΓ : ∀ l, (Γ l).IsHermitian) (hpd : ∀ l, (Θ ⊙ Γ l).PosDef) (H : Matrix V V ℝ) :
    fderiv ℝ (fun X : Matrix V V ℝ ↦ mglassoAugLagSmooth S lam mu delta Γbar X Γ R B) Θ H =
      (gradThetaSmooth S delta Θ Γ R B * H).trace :=
  DFunLike.congr_fun
    (hasFDerivAt_mglassoAugLag_theta_smooth S lam mu delta Γbar Θ Γ R B hΘ hR hΓ hpd).fderiv H

end MatrixCalculus

section ADMMOptimality

private lemma trace_mul_sub_hermitian_eq {V : Type*} [Fintype V] {B Θ R : Matrix V V ℝ}
    (hB : B.IsHermitian) : (B * (Θ - R)).trace = ∑ i : V, ∑ j : V, B i j * (Θ i j - R i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [show B j i = B i j by simpa using hB.apply i j]

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Exact entrywise proximal decomposition of `mglassoAugLag ... R - mglassoAugLag ... R*`. -/
theorem mglassoAugLag_sub_admmRUpdate_eq
    (S : ι → Matrix V V ℝ) (lam mu delta : ℝ) (hdelta : delta ≠ 0)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hB : B.IsHermitian) :
    mglassoAugLag S lam mu delta Θ Γ R B -
        mglassoAugLag S lam mu delta Θ Γ (admmRUpdate lam delta Θ B) B =
      delta⁻¹ * ∑ i : V, ∑ j : V,
        if i = j then (1 / 2) * (Θ i i + delta * B i i - R i i) ^ 2
        else ((1 / 2) * (Θ i j + delta * B i j - R i j) ^ 2 + (lam * delta) * |R i j|) -
          ((1 / 2) * (Θ i j + delta * B i j - admmRUpdate lam delta Θ B i j) ^ 2 +
            (lam * delta) * |admmRUpdate lam delta Θ B i j|) := by
  let Rstar := admmRUpdate lam delta Θ B
  have hQuad (M : Matrix V V ℝ) : lam * offDiagL1Norm M + (B * (Θ - M)).trace +
      (1 / (2 * delta)) * frobeniusNormSq (Θ - M) = delta⁻¹ * (∑ i : V, ∑ j : V,
        if i = j then (1 / 2) * (Θ i j + delta * B i j - M i j) ^ 2
        else (1 / 2) * (Θ i j + delta * B i j - M i j) ^ 2 + (lam * delta) * |M i j|) -
        (delta / 2) * frobeniusNormSq B := by
    rw [offDiagL1Norm_eq_sum, trace_mul_sub_hermitian_eq hB, frobeniusNormSq_def,
      frobeniusNormSq_def]
    simp only [Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_zero]; field_simp [hdelta]; ring
    · simp only [ite_eq_right hij]; field_simp [hdelta]; ring
  rw [show mglassoAugLag S lam mu delta Θ Γ R B - mglassoAugLag S lam mu delta Θ Γ Rstar B =
      (lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R)) -
        (lam * offDiagL1Norm Rstar + (B * (Θ - Rstar)).trace +
          (1 / (2 * delta)) * frobeniusNormSq (Θ - Rstar)) by
      rw [mglassoAugLag_def, mglassoAugLag_def]; ring,
    hQuad R, hQuad Rstar, show ∀ a b c : ℝ, (a - c) - (b - c) = a - b from fun _ _ _ ↦ by ring,
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (delta⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, show Θ i i + delta * B i i - Rstar i i = 0 by simp [Rstar]]
    ring
  · simp only [ite_eq_right hij]; rfl

/-- Strong-convexity quadratic gap for the ADMM `R`-subproblem. -/
theorem admmRUpdate_proximal_gap_le
    (S : ι → Matrix V V ℝ) {lam mu delta : ℝ} (hlam : 0 ≤ lam) (hdelta : 0 < delta)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hB : B.IsHermitian) :
    mglassoAugLag S lam mu delta Θ Γ (admmRUpdate lam delta Θ B) B +
        (1 / (2 * delta)) * frobeniusNormSq (R - admmRUpdate lam delta Θ B) ≤
      mglassoAugLag S lam mu delta Θ Γ R B := by
  have hdiff := mglassoAugLag_sub_admmRUpdate_eq S lam mu delta hdelta.ne' Θ Γ R B hB
  have hld : 0 ≤ lam * delta := mul_nonneg hlam hdelta.le
  have hgap_sum : (1 / 2) * frobeniusNormSq (R - admmRUpdate lam delta Θ B) ≤
      ∑ i : V, ∑ j : V, if i = j then (1 / 2) * (Θ i i + delta * B i i - R i i) ^ 2
        else ((1 / 2) * (Θ i j + delta * B i j - R i j) ^ 2 + (lam * delta) * |R i j|) -
          ((1 / 2) * (Θ i j + delta * B i j - admmRUpdate lam delta Θ B i j) ^ 2 +
            (lam * delta) * |admmRUpdate lam delta Θ B i j|) := by
    rw [frobeniusNormSq_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, admmRUpdate_diag]
      nlinarith [sq (R i i - (Θ i i + delta * B i i))]
    · simp only [ite_eq_right hij, admmRUpdate_apply]
      linarith [Real.proximal_gap_softThreshold hld (Θ i j + delta * B i j) (R i j)]
  have hscaled := mul_le_mul_of_nonneg_left hgap_sum (inv_pos.mpr hdelta).le
  rw [← hdiff, show delta⁻¹ * ((1 / 2) * frobeniusNormSq (R - admmRUpdate lam delta Θ B)) =
    (1 / (2 * delta)) * frobeniusNormSq (R - admmRUpdate lam delta Θ B) by ring] at hscaled
  linarith

/-- For `0 < delta`, `0 ≤ lam`, and symmetric `B`, `admmRUpdate lam delta Θ B` is a global
minimizer of the ADMM `R`-subproblem `R ↦ mglassoAugLag S lam mu delta Θ Γ R B`. -/
theorem isMinOn_mglassoAugLag_admmRUpdate
    (S : ι → Matrix V V ℝ) {lam mu delta : ℝ} (hlam : 0 ≤ lam) (hdelta : 0 < delta)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (B : Matrix V V ℝ) (hB : B.IsHermitian) :
    IsMinOn (fun R ↦ mglassoAugLag S lam mu delta Θ Γ R B) Set.univ
      (admmRUpdate lam delta Θ B) := by
  rw [isMinOn_iff]; intro R _
  have hgap := admmRUpdate_proximal_gap_le (mu := mu) S hlam hdelta Θ Γ R B hB
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * delta))
    (frobeniusNormSq_nonneg (R - admmRUpdate lam delta Θ B))]

/-- Uniqueness of the ADMM `R`-subproblem minimizer. -/
theorem eq_admmRUpdate_of_isMinOn_mglassoAugLag
    (S : ι → Matrix V V ℝ) {lam mu delta : ℝ} (hlam : 0 ≤ lam) (hdelta : 0 < delta)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) {R B : Matrix V V ℝ} (hB : B.IsHermitian)
    (hmin : IsMinOn (fun R' ↦ mglassoAugLag S lam mu delta Θ Γ R' B) Set.univ R) :
    R = admmRUpdate lam delta Θ B := by
  have hgap := admmRUpdate_proximal_gap_le (mu := mu) S hlam hdelta Θ Γ R B hB
  have hle := isMinOn_iff.mp hmin _ (Set.mem_univ (admmRUpdate lam delta Θ B))
  have hsq_le : (1 / (2 * delta)) * frobeniusNormSq (R - admmRUpdate lam delta Θ B) ≤ 0 := by
    linarith
  exact sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff _).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hsq_le (by positivity)) (frobeniusNormSq_nonneg _)))

/-- Exact variational characterization of the ADMM `R`-subproblem: `R` is a global minimizer iff
`R = admmRUpdate lam delta Θ B`. -/
theorem isMinOn_mglassoAugLag_iff_eq_admmRUpdate
    (S : ι → Matrix V V ℝ) {lam mu delta : ℝ} (hlam : 0 ≤ lam) (hdelta : 0 < delta)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hB : B.IsHermitian) :
    IsMinOn (fun R' ↦ mglassoAugLag S lam mu delta Θ Γ R' B) Set.univ R ↔
      R = admmRUpdate lam delta Θ B :=
  ⟨eq_admmRUpdate_of_isMinOn_mglassoAugLag S hlam hdelta Θ Γ hB, fun hR ↦
    hR ▸ isMinOn_mglassoAugLag_admmRUpdate S hlam hdelta Θ Γ B hB⟩

end ADMMOptimality

/-! ### 5. Exponential Support Surrogate Gradient and Dual `B`-Update -/

section ExpSurrogateAndDualUpdate

variable {V : Type*}

private lemma isHermitian_hadamard {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊙ B).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
    show A j i = A i j by simpa using hA.apply i j,
    show B j i = B i j by simpa using hB.apply i j]

private lemma isHermitian_sum {ι : Type*} [Fintype ι] {A : ι → Matrix V V ℝ}
    (hA : ∀ l, (A l).IsHermitian) : (∑ l : ι, A l).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp only [Matrix.transpose_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by simpa using (hA l).apply i j

/-- Smooth exponential surrogate $1 - \exp(-c \Theta_{ij}^2)$ for the support indicator. -/
def smoothSupportIndicator (c : ℝ) (Θ : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ 1 - Real.exp (-c * Θ i j ^ 2)

lemma smoothSupportIndicator_def (c : ℝ) (Θ : Matrix V V ℝ) :
    smoothSupportIndicator c Θ = Matrix.of fun i j ↦ 1 - Real.exp (-c * Θ i j ^ 2) := rfl

@[simp, grind =] lemma smoothSupportIndicator_apply (c : ℝ) (Θ : Matrix V V ℝ) (i j : V) :
    smoothSupportIndicator c Θ i j = 1 - Real.exp (-c * Θ i j ^ 2) := rfl

private lemma isHermitian_smoothSupportIndicator (c : ℝ) {Θ : Matrix V V ℝ}
    (hΘ : Θ.IsHermitian) : (smoothSupportIndicator c Θ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, smoothSupportIndicator_apply, smoothSupportIndicator_apply,
    show Θ j i = Θ i j by simpa using hΘ.apply i j]

/-- Entrywise derivative $2 c \Theta_{ij} \exp(-c \Theta_{ij}^2)$ of `smoothSupportIndicator`. -/
def smoothSupportIndicatorDeriv (c : ℝ) (Θ : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ 2 * c * Θ i j * Real.exp (-c * Θ i j ^ 2)

lemma smoothSupportIndicatorDeriv_def (c : ℝ) (Θ : Matrix V V ℝ) :
    smoothSupportIndicatorDeriv c Θ =
      Matrix.of fun i j ↦ 2 * c * Θ i j * Real.exp (-c * Θ i j ^ 2) := rfl

@[simp, grind =] lemma smoothSupportIndicatorDeriv_apply (c : ℝ) (Θ : Matrix V V ℝ) (i j : V) :
    smoothSupportIndicatorDeriv c Θ i j = 2 * c * Θ i j * Real.exp (-c * Θ i j ^ 2) := rfl

private lemma isHermitian_smoothSupportIndicatorDeriv (c : ℝ) {Θ : Matrix V V ℝ}
    (hΘ : Θ.IsHermitian) : (smoothSupportIndicatorDeriv c Θ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, smoothSupportIndicatorDeriv_apply, smoothSupportIndicatorDeriv_apply,
    show Θ j i = Θ i j by simpa using hΘ.apply i j]

/-- Dual variable ADMM update $\mathbf{B}^k = \mathbf{B}^{k-1} + \delta^{-1}(\mathbf{\Theta}^k -
\mathbf{R}^k)$. -/
def admmBUpdate (delta : ℝ) (B Θ R : Matrix V V ℝ) : Matrix V V ℝ :=
  B + delta⁻¹ • (Θ - R)

lemma admmBUpdate_def (delta : ℝ) (B Θ R : Matrix V V ℝ) :
    admmBUpdate delta B Θ R = B + delta⁻¹ • (Θ - R) := rfl

@[simp, grind =] lemma admmBUpdate_apply (delta : ℝ) (B Θ R : Matrix V V ℝ) (i j : V) :
    admmBUpdate delta B Θ R i j = B i j + delta⁻¹ * (Θ i j - R i j) := by
  simp [admmBUpdate_def, smul_eq_mul]

/-- Matrix symmetrization $\frac{1}{2}(M + M^{\top})$ applied after ADMM updates. -/
def symmetrizeMat (M : Matrix V V ℝ) : Matrix V V ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

lemma symmetrizeMat_def (M : Matrix V V ℝ) : symmetrizeMat M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

@[simp, grind =] lemma symmetrizeMat_apply (M : Matrix V V ℝ) (i j : V) :
    symmetrizeMat M i j = (2 : ℝ)⁻¹ * (M i j + M j i) := by
  simp [symmetrizeMat_def, smul_eq_mul]

/-- `symmetrizeMat M` is always Hermitian (symmetric for real matrices). -/
theorem isHermitian_symmetrizeMat (M : Matrix V V ℝ) : (symmetrizeMat M).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [add_comm]

/-- `symmetrizeMat M` equals `M` whenever `M` is symmetric. -/
@[simp] theorem symmetrizeMat_eq_self_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm) :
    symmetrizeMat M = M := by
  ext i j
  rw [symmetrizeMat_apply, hM.apply j i]
  ring

/-- `symmetrizeMat M` equals `M` whenever `M` is Hermitian (symmetric for real matrices). -/
theorem symmetrizeMat_eq_self_of_isHermitian {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    symmetrizeMat M = M :=
  symmetrizeMat_eq_self_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM)

/-- `symmetrizeMat M` is invariant under matrix transpose. -/
@[simp] lemma symmetrizeMat_transpose (M : Matrix V V ℝ) :
    (symmetrizeMat M)ᵀ = symmetrizeMat M :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_symmetrizeMat M)

/-- `admmBUpdate` preserves Hermitian symmetry whenever `B`, `Θ`, and `R` are symmetric. -/
theorem isHermitian_admmBUpdate (delta : ℝ) {B Θ R : Matrix V V ℝ}
    (hB : B.IsHermitian) (hΘ : Θ.IsHermitian) (hR : R.IsHermitian) :
    (admmBUpdate delta B Θ R).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  rw [Matrix.transpose_apply, admmBUpdate_apply, admmBUpdate_apply,
    show B j i = B i j by simpa using hB.apply i j,
    show Θ j i = Θ i j by simpa using hΘ.apply i j,
    show R j i = R i j by simpa using hR.apply i j]

variable {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Augmented Lagrangian with smooth exponential support surrogate `smoothSupportIndicator c Θ`. -/
def mglassoAugLagExpSurrogate (S : ι → Matrix V V ℝ) (lam mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : ℝ :=
  -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
    lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
    mu * ∑ l : ι, frobeniusNormSq (Γ l - smoothSupportIndicator c Θ)

lemma mglassoAugLagExpSurrogate_def (S : ι → Matrix V V ℝ) (lam mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) :
    mglassoAugLagExpSurrogate S lam mu delta c Θ Γ R B =
      -∑ l : ι, Real.log (Θ ⊙ Γ l).det + ∑ l : ι, (S l * (Θ ⊙ Γ l)).trace +
      lam * offDiagL1Norm R + (B * (Θ - R)).trace + (1 / (2 * delta)) * frobeniusNormSq (Θ - R) +
      mu * ∑ l : ι, frobeniusNormSq (Γ l - smoothSupportIndicator c Θ) := rfl

/-- Full $\Theta$-gradient of the augmented Lagrangian with exponential support surrogate. -/
def gradThetaExpSurrogate (S : ι → Matrix V V ℝ) (mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) : Matrix V V ℝ :=
  -∑ l : ι, Γ l ⊙ (Θ ⊙ Γ l)⁻¹ + ∑ l : ι, S l ⊙ Γ l + B + delta⁻¹ • (Θ - R) -
    (2 * mu) • ∑ l : ι, (Γ l - smoothSupportIndicator c Θ) ⊙ smoothSupportIndicatorDeriv c Θ

lemma gradThetaExpSurrogate_def (S : ι → Matrix V V ℝ) (mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) :
    gradThetaExpSurrogate S mu delta c Θ Γ R B =
      -∑ l : ι, Γ l ⊙ (Θ ⊙ Γ l)⁻¹ + ∑ l : ι, S l ⊙ Γ l + B + delta⁻¹ • (Θ - R) -
      (2 * mu) • ∑ l : ι, (Γ l - smoothSupportIndicator c Θ) ⊙ smoothSupportIndicatorDeriv c Θ :=
  rfl

@[simp, grind =] lemma gradThetaExpSurrogate_apply (S : ι → Matrix V V ℝ) (mu delta c : ℝ)
    (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (i j : V) :
    gradThetaExpSurrogate S mu delta c Θ Γ R B i j =
      -(∑ l : ι, Γ l i j * (Θ ⊙ Γ l)⁻¹ i j) + (∑ l : ι, S l i j * Γ l i j) + B i j +
        delta⁻¹ * (Θ i j - R i j) -
        2 * mu * ∑ l : ι, (Γ l i j - smoothSupportIndicator c Θ i j) *
          smoothSupportIndicatorDeriv c Θ i j := by
  simp [gradThetaExpSurrogate_def, Matrix.sum_apply, smul_eq_mul]

private lemma hasDerivAt_sq_sub_one_sub_exp_neg_mul_sq (c g t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (g - (1 - Real.exp (-c * x ^ 2))) ^ 2)
      (-2 * (g - (1 - Real.exp (-c * t ^ 2))) * (2 * c * t * Real.exp (-c * t ^ 2))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -c * x ^ 2) (-2 * c * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x ^ 2))
      (-2 * c * t * Real.exp (-c * t ^ 2)) t :=
    h1.exp.congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ ↦ g - (1 - Real.exp (-c * x ^ 2)))
      (-2 * c * t * Real.exp (-c * t ^ 2)) t :=
    ((h2.const_sub 1).const_sub g).congr_deriv (neg_neg _)
  exact (h3.pow 2).congr_deriv (by norm_num)

omit [DecidableEq V] in
open scoped Matrix.Norms.Operator in
private lemma hasFDerivAt_frobeniusNormSq_sub_smoothSupportIndicator (c : ℝ) (G Θ : Matrix V V ℝ) :
    HasFDerivAt (fun X : Matrix V V ℝ ↦ frobeniusNormSq (G - smoothSupportIndicator c X))
      (∑ i : V, ∑ j : V,
        (-2 * (G i j - smoothSupportIndicator c Θ i j) *
          smoothSupportIndicatorDeriv c Θ i j) • entryEvalCLM i j) Θ := by
  rw [show (fun X : Matrix V V ℝ ↦ frobeniusNormSq (G - smoothSupportIndicator c X)) =
      fun X : Matrix V V ℝ ↦ ∑ i : V, ∑ j : V, (G i j - (1 - Real.exp (-c * X i j ^ 2))) ^ 2 from
    funext fun X ↦ by simp [frobeniusNormSq_def, smoothSupportIndicator_apply]]
  refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  exact (hasDerivAt_sq_sub_one_sub_exp_neg_mul_sq c (G i j) (Θ i j)).comp_hasFDerivAt Θ
    (entryEvalCLM i j).hasFDerivAt

open scoped Matrix.Norms.Operator in
/-- Exact Fréchet derivative of `mglassoAugLagExpSurrogate` with respect to `Θ`. -/
theorem hasFDerivAt_mglassoAugLagExpSurrogate_theta
    (S : ι → Matrix V V ℝ) (lam mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hΘ : Θ.IsHermitian) (hR : R.IsHermitian)
    (hΓ : ∀ l, (Γ l).IsHermitian) (hpd : ∀ l, (Θ ⊙ Γ l).PosDef) :
    HasFDerivAt (fun X : Matrix V V ℝ ↦ mglassoAugLagExpSurrogate S lam mu delta c X Γ R B)
      ((⟨Matrix.traceLinearMap V ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix V V ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix V V ℝ)
          (gradThetaExpSurrogate S mu delta c Θ Γ R B))) Θ := by
  let constRest : ℝ := mu * ∑ l : ι, frobeniusNormSq (Γ l - 0)
  rw [show (fun X : Matrix V V ℝ ↦ mglassoAugLagExpSurrogate S lam mu delta c X Γ R B) =
      fun X ↦ (mglassoAugLagSmooth S lam mu delta 0 X Γ R B +
        mu * ∑ l : ι, frobeniusNormSq (Γ l - smoothSupportIndicator c X)) - constRest from
    funext fun X ↦ by
      rw [mglassoAugLagExpSurrogate_def, mglassoAugLagSmooth_def]; dsimp only [constRest]; ring]
  have hsmooth := hasFDerivAt_mglassoAugLag_theta_smooth S lam mu delta 0 Θ Γ R B hΘ hR hΓ hpd
  have hpen := (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
    hasFDerivAt_frobeniusNormSq_sub_smoothSupportIndicator c (Γ l) Θ).const_smul mu
  refine ((hsmooth.add hpen).sub_const constRest).congr_fderiv ?_
  ext H
  simp only [add_apply, smul_apply, sum_apply, entryEvalCLM_apply, smul_eq_mul]
  let A : Matrix V V ℝ :=
    ∑ l : ι, (Γ l - smoothSupportIndicator c Θ) ⊙ smoothSupportIndicatorDeriv c Θ
  have hA : A.IsHermitian := isHermitian_sum fun l ↦
    isHermitian_hadamard ((hΓ l).sub (isHermitian_smoothSupportIndicator c hΘ))
      (isHermitian_smoothSupportIndicatorDeriv c hΘ)
  have htr := trace_mul_sub_scale (H := H) hA (-mu)
  have hsum_swap :
      mu * ∑ l : ι, ∑ i : V, ∑ j : V,
        (-2 * (Γ l i j - smoothSupportIndicator c Θ i j) *
          smoothSupportIndicatorDeriv c Θ i j) * H i j =
      (-mu) * ∑ i : V, ∑ j : V, 2 * A i j * H i j := by
    dsimp only [A]; simp only [Matrix.sum_apply, Matrix.hadamard_apply]
    rw [Finset.sum_comm, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg (mu * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [Matrix.sub_apply]; ring
  change (gradThetaSmooth S delta Θ Γ R B * H).trace +
      mu * ∑ l : ι, ∑ i : V, ∑ j : V,
        (-2 * (Γ l i j - smoothSupportIndicator c Θ i j) *
          smoothSupportIndicatorDeriv c Θ i j) * H i j =
    (gradThetaExpSurrogate S mu delta c Θ Γ R B * H).trace
  rw [hsum_swap, htr, gradThetaExpSurrogate_def, gradThetaSmooth_def, Matrix.sub_mul,
    Matrix.trace_sub]
  have hscale : (2 * -mu) • A = -((2 * mu) • A) := by
    ext i j; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  rw [hscale, Matrix.neg_mul, Matrix.trace_neg]; ring

/-- Evaluation of the Fréchet derivative of `mglassoAugLagExpSurrogate` with respect to `Θ`. -/
theorem fderiv_mglassoAugLagExpSurrogate_theta_apply
    (S : ι → Matrix V V ℝ) (lam mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ) (hΘ : Θ.IsHermitian) (hR : R.IsHermitian)
    (hΓ : ∀ l, (Γ l).IsHermitian) (hpd : ∀ l, (Θ ⊙ Γ l).PosDef) (H : Matrix V V ℝ) :
    fderiv ℝ (fun X : Matrix V V ℝ ↦ mglassoAugLagExpSurrogate S lam mu delta c X Γ R B) Θ H =
      (gradThetaExpSurrogate S mu delta c Θ Γ R B * H).trace :=
  DFunLike.congr_fun
    (hasFDerivAt_mglassoAugLagExpSurrogate_theta S lam mu delta c Θ Γ R B hΘ hR hΓ hpd).fderiv H

omit [Fintype V] [DecidableEq V] in
private lemma sum_sub_hadamard_eq_zero_of_meanMat_eq
    {Γ : ι → Matrix V V ℝ} {Γbar : Matrix V V ℝ} (hmean : meanMat Γ = Γbar)
    (W : Matrix V V ℝ) :
    ∑ l : ι, (Γ l - Γbar) ⊙ W = 0 := by
  by_cases hne : Nonempty ι
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext i j
    have hij := congrFun (congrFun hmean i) j
    rw [meanMat_apply] at hij
    have hsum_ij : ∑ l : ι, Γ l i j = (Fintype.card ι : ℝ) * Γbar i j := by
      calc ∑ l : ι, Γ l i j
          = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, Γ l i j) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
        _ = (Fintype.card ι : ℝ) * Γbar i j := by rw [hij]
    simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.zero_apply,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hsum_ij, sub_self, zero_mul]
  · rw [not_nonempty_iff] at hne
    simp

/-- Exact `(9) → (12)` cancellation: when `meanMat Γ = Γbar`, the fixed-bar exponential surrogate
correction `(2 * mu) • ∑ l, (Γ l - Γbar) ⊙ smoothSupportIndicatorDeriv c Θ` vanishes for arbitrary
`Θ`. -/
theorem gradThetaFixedBarSurrogate_eq_gradThetaSmooth_of_meanMat_eq
    (S : ι → Matrix V V ℝ) (mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (Γbar R B : Matrix V V ℝ)
    (hmean : meanMat Γ = Γbar) :
    gradThetaSmooth S delta Θ Γ R B -
        (2 * mu) • ∑ l : ι, (Γ l - Γbar) ⊙ smoothSupportIndicatorDeriv c Θ =
      gradThetaSmooth S delta Θ Γ R B := by
  rw [sum_sub_hadamard_eq_zero_of_meanMat_eq hmean, smul_zero, sub_zero]

/-- When `meanMat Γ = smoothSupportIndicator c Θ`, the surrogate gradient
`gradThetaExpSurrogate` coincides with `gradThetaSmooth`. -/
theorem gradThetaExpSurrogate_eq_gradThetaSmooth_of_meanMat_eq
    (S : ι → Matrix V V ℝ) (mu delta c : ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (R B : Matrix V V ℝ)
    (hmean : meanMat Γ = smoothSupportIndicator c Θ) :
    gradThetaExpSurrogate S mu delta c Θ Γ R B = gradThetaSmooth S delta Θ Γ R B := by
  rw [gradThetaExpSurrogate_def, gradThetaSmooth_def,
    sum_sub_hadamard_eq_zero_of_meanMat_eq hmean, smul_zero, sub_zero]

end ExpSurrogateAndDualUpdate

end Papers.arxiv_2607_23577
