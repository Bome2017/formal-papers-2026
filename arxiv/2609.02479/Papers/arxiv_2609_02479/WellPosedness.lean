module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.Operators
public import Papers.arxiv_2609_02479.CaratheodoryOpial
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Well-Posedness of the Second-Order Forward-Backward Splitting Dynamical System

This module formalizes under standard Lean axioms the standing assumptions, strong-solution
concept, first-order reformulation, global Cauchy–Lipschitz well-posedness, and operator
time-derivative sensitivity bound for `arXiv:2609.02479` on arbitrary complete real Hilbert spaces
`H` (without finite-dimensionality or separability assumptions):

- Auxiliary parameter combinations $\Gamma(t)$ and coefficients $\alpha(t)$, $\beta(t)$, $b(t)$,
  with local integrability and local absolute continuity under $C^1$ parameter hypotheses.
- Standing assumptions on maximally $\rho$-comonotone $A$, $\nu$-cocoercive $B$, nonempty
  $\mathrm{zer}(A + B)$, and time-dependent parameters and coefficients.
- Local absolute continuity of $t \mapsto R_{\gamma(t)}(x(t))$ and
  $t \mapsto T_{\lambda(t), \gamma(t)}(x(t))$ along locally absolutely continuous trajectories, and
  the sharp almost-everywhere bound on $\frac{d}{dt}\bigl(\lambda(t) T_{\lambda(t),
  \gamma(t)}(x(t))\bigr)$.
- Strong global solutions on $[t_0, +\infty)$, equivalence with the first-order $(x, z)$ system,
  global existence and uniqueness on `WithLp 2 (H × H)`, and an infinite-dimensional non-monotone
  comonotone witness.

## Main declarations

- `Papers.«arxiv-2609.02479».auxGamma`, `Papers.«arxiv-2609.02479».auxAlpha`,
  `Papers.«arxiv-2609.02479».auxBeta`, `Papers.«arxiv-2609.02479».auxB`
- `Papers.«arxiv-2609.02479».AssumptionH1Core`, `Papers.«arxiv-2609.02479».AssumptionH1Full`,
  `Papers.«arxiv-2609.02479».AssumptionH2`, `Papers.«arxiv-2609.02479».AssumptionH3`
- `Papers.«arxiv-2609.02479».isLocallyACOnIci_fbResidualOp`,
  `Papers.«arxiv-2609.02479».isLocallyACOnIci_splittingOp`,
  `Papers.«arxiv-2609.02479».ae_norm_deriv_lam_smul_splittingOp_le`
- `Papers.«arxiv-2609.02479».IsStrongGlobalSol`, `Papers.«arxiv-2609.02479».IsFirstOrderSHDSSol`,
  `Papers.«arxiv-2609.02479».strongGlobalSol_iff_exists_firstOrderSHDSSol`
- `Papers.«arxiv-2609.02479».shdsVectorField`, `Papers.«arxiv-2609.02479».shdsInitialState`,
  `Papers.«arxiv-2609.02479».existsUnique_firstOrderSHDSSol`,
  `Papers.«arxiv-2609.02479».existsUnique_strongGlobalSol_with_deriv`,
  `Papers.«arxiv-2609.02479».existsUnique_strongGlobalSol`,
  `Papers.«arxiv-2609.02479».exists_infiniteDimensional_nonmonotone_shds_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Equation (6) (`\label{eq:coefficients_definition}`, lines 376–386): `auxGamma`, `auxAlpha`,
  `auxBeta`, `auxB`, `contDiffOn_auxGamma`, `contDiffOn_auxBeta`, `isLocallyACOnIci_auxBeta`,
  `integrableOn_auxAlpha`, `integrableOn_auxB`.
- Assumptions (H1)–(H3) (lines 389–396): `AssumptionH1Core`, `AssumptionH1Full`, `AssumptionH2`,
  `AssumptionH3`, `assumptionH3_auxCoeffs_of_pos`.
- Definition 3.1 (`\label{def:strong_global_solution}`, lines 400–407): `IsStrongGlobalSol`,
  `IsStrongGlobalSol.congr`, `IsStrongGlobalSol.hasDerivWithinAt`, `IsStrongGlobalSol.ae_ode_deriv`.
- Theorem 3.1 (`\label{thm:First-order formulation}`, lines 409–465): `IsFirstOrderSHDSSol`,
  `IsFirstOrderSHDSSol.isStrongGlobalSol`, `IsStrongGlobalSol.isFirstOrderSHDSSol`,
  `IsStrongGlobalSol.firstOrderZ_eq_integral`, `strongGlobalSol_iff_exists_firstOrderSHDSSol`.
- Theorem 3.2 (`\label{thm:existence-uniqueness_SHDS}`, lines 467–547): `shdsVectorField`,
  `shdsInitialState`, `isFirstOrderSHDSSol_iff_isCaratheodoryGlobalSol`,
  `norm_shdsVectorField_sub_le`, `norm_shdsVectorField_le_growth`, `existsUnique_firstOrderSHDSSol`,
  `existsUnique_strongGlobalSol_with_deriv`, `existsUnique_strongGlobalSol`,
  `existsUnique_strongGlobalSol_of_assumptionH1Full`,
  `exists_infiniteDimensional_nonmonotone_shds_witness`.
- Lemma 4.2(iii) (`\label{lem:sharp_sensitivity_final}`(iii), lines 580–584 & 654–664):
  `isLocallyACOnIci_fbResidualOp`, `isLocallyACOnIci_splittingOp`,
  `ae_norm_deriv_fbResidualOp_le_of_omegaLow`, `ae_norm_deriv_lam_smul_splittingOp_le_of_omegaLow`,
  `ae_norm_deriv_lam_smul_splittingOp_le`,
  `IsStrongGlobalSol.ae_norm_deriv_lam_smul_splittingOp_le`.

## Formalization notes

None in Section 3 or Lemma 4.2(iii).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Auxiliary coefficient formulas and standing assumptions -/

section CoefficientsAndAssumptions

/-- Convex-like auxiliary combination $\Gamma(t) = \theta(t)\phi(t) + (1 - \theta(t))\psi(t)$. -/
def auxGamma (θ φ ψ : ℝ → ℝ) (t : ℝ) : ℝ := θ t * φ t + (1 - θ t) * ψ t

/-- Definitional unfolding of `auxGamma`. -/
theorem auxGamma_def (θ φ ψ : ℝ → ℝ) : auxGamma θ φ ψ = fun t ↦ θ t * φ t + (1 - θ t) * ψ t := rfl

/-- Pointwise evaluation formula for `auxGamma`. -/
@[simp, grind =] theorem auxGamma_apply (θ φ ψ : ℝ → ℝ) (t : ℝ) :
    auxGamma θ φ ψ t = θ t * φ t + (1 - θ t) * ψ t := rfl

/-- Auxiliary viscous damping coefficient
$\alpha(t) = \frac{\delta(t) - \dot{\Gamma}(t)}{1 - \Gamma(t)} - \frac{\dot{\delta}(t)}{\delta(t)}$.
-/
noncomputable def auxAlpha (δ Γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (δ t - deriv Γ t) / (1 - Γ t) - deriv δ t / δ t

/-- Definitional unfolding of `auxAlpha`. -/
theorem auxAlpha_def (δ Γ : ℝ → ℝ) :
    auxAlpha δ Γ = fun t ↦ (δ t - deriv Γ t) / (1 - Γ t) - deriv δ t / δ t := rfl

/-- Pointwise evaluation formula for `auxAlpha`. -/
@[simp, grind =] theorem auxAlpha_apply (δ Γ : ℝ → ℝ) (t : ℝ) :
    auxAlpha δ Γ t = (δ t - deriv Γ t) / (1 - Γ t) - deriv δ t / δ t := rfl

/-- Auxiliary geometric damping coefficient $\beta(t) = \frac{\lambda(t)\theta(t)}{1 - \Gamma(t)}$.
-/
noncomputable def auxBeta (lam θ Γ : ℝ → ℝ) (t : ℝ) : ℝ := (lam t * θ t) / (1 - Γ t)

/-- Definitional unfolding of `auxBeta`. -/
theorem auxBeta_def (lam θ Γ : ℝ → ℝ) : auxBeta lam θ Γ = fun t ↦ (lam t * θ t) / (1 - Γ t) := rfl

/-- Pointwise evaluation formula for `auxBeta`. -/
@[simp, grind =] theorem auxBeta_apply (lam θ Γ : ℝ → ℝ) (t : ℝ) :
    auxBeta lam θ Γ t = (lam t * θ t) / (1 - Γ t) := rfl

/-- Auxiliary driving-term coefficient
$b(t) = \frac{\frac{d}{dt}(\lambda(t)\theta(t)) -
\lambda(t)\theta(t)\frac{\dot{\delta}(t)}{\delta(t)}}{1 - \Gamma(t)}$. -/
noncomputable def auxB (lam θ δ Γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (fun s ↦ lam s * θ s) t - lam t * θ t * (deriv δ t / δ t)) / (1 - Γ t)

/-- Definitional unfolding of `auxB`. -/
theorem auxB_def (lam θ δ Γ : ℝ → ℝ) : auxB lam θ δ Γ = fun t ↦
    (deriv (fun s ↦ lam s * θ s) t - lam t * θ t * (deriv δ t / δ t)) / (1 - Γ t) := rfl

/-- Pointwise evaluation formula for `auxB`. -/
@[simp, grind =] theorem auxB_apply (lam θ δ Γ : ℝ → ℝ) (t : ℝ) : auxB lam θ δ Γ t =
    (deriv (fun s ↦ lam s * θ s) t - lam t * θ t * (deriv δ t / δ t)) / (1 - Γ t) := rfl

private lemma ae_gt_of_restrict_Ici (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Ici t₀), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ici] with t ht_ne ht_ge
  exact lt_of_le_of_ne ht_ge (Ne.symm ht_ne)

private lemma ae_gt_of_restrict_Icc {t₀ T : ℝ} : ∀ᵐ t ∂volume.restrict (Icc t₀ T), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t ht_ne ht_mem
  exact lt_of_le_of_ne ht_mem.1 (Ne.symm ht_ne)

private lemma integrableOn_Icc_smul_of_integrableOn_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {φ : ℝ → ℝ} {g : ℝ → E}
    (hφ : IntegrableOn φ (Icc a b) volume) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun t ↦ φ t • g t) (Icc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hφ.norm.mul_const (max C 0)).mono'
    (hφ.aestronglyMeasurable.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hC t ht).trans (le_max_left C 0)) (norm_nonneg _)

private lemma integrableOn_deriv_of_contDiffOn {t₀ T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici t₀)) : IntegrableOn (deriv f) (Icc t₀ T) volume := by
  refine ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono
    Icc_subset_Ici_self).integrableOn_Icc.congr_fun_ae ?_
  filter_upwards [ae_gt_of_restrict_Icc] with t ht using derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- Smoothness preservation for `auxGamma`: if $\theta, \phi, \psi$ are $C^n$ on $s$, then so is
`auxGamma θ φ ψ`. -/
theorem contDiffOn_auxGamma {n : WithTop ℕ∞} {s : Set ℝ} {θ φ ψ : ℝ → ℝ}
    (hθ : ContDiffOn ℝ n θ s) (hφ : ContDiffOn ℝ n φ s) (hψ : ContDiffOn ℝ n ψ s) :
    ContDiffOn ℝ n (auxGamma θ φ ψ) s := (hθ.mul hφ).add ((contDiffOn_const.sub hθ).mul hψ)

/-- $C^1$ regularity of `auxBeta lam θ (auxGamma θ φ ψ)` on $[t_0, +\infty)$. -/
theorem contDiffOn_auxBeta {t₀ : ℝ} {lam θ φ ψ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Ici t₀)) (hθ : ContDiffOn ℝ 1 θ (Ici t₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici t₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici t₀))
    (hΓ : ∀ t ∈ Ici t₀, auxGamma θ φ ψ t < 1) :
    ContDiffOn ℝ 1 (auxBeta lam θ (auxGamma θ φ ψ)) (Ici t₀) :=
  (hlam.mul hθ).div (contDiffOn_const.sub (contDiffOn_auxGamma hθ hφ hψ))
    fun t ht ↦ sub_ne_zero.mpr (hΓ t ht).ne'

/-- Local absolute continuity of `auxBeta lam θ (auxGamma θ φ ψ)` on $[t_0, +\infty)$. -/
theorem isLocallyACOnIci_auxBeta {t₀ : ℝ} {lam θ φ ψ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Ici t₀)) (hθ : ContDiffOn ℝ 1 θ (Ici t₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici t₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici t₀))
    (hΓ : ∀ t ∈ Ici t₀, auxGamma θ φ ψ t < 1) :
    IsLocallyACOnIci t₀ (auxBeta lam θ (auxGamma θ φ ψ)) :=
  isLocallyACOnIci_of_contDiffOn (contDiffOn_auxBeta hlam hθ hφ hψ hΓ)

/-- Local integrability of `auxAlpha δ (auxGamma θ φ ψ)` on $[t_0, T]$ when
$\delta, \theta, \phi, \psi$ are $C^1$ on $[t_0, +\infty)$ with $\delta(t) > 0$ and
$\Gamma(t) < 1$. -/
theorem integrableOn_auxAlpha {t₀ T : ℝ} {δ θ φ ψ : ℝ → ℝ}
    (hδ : ContDiffOn ℝ 1 δ (Ici t₀)) (hθ : ContDiffOn ℝ 1 θ (Ici t₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici t₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici t₀))
    (hδ_pos : ∀ t ∈ Ici t₀, 0 < δ t) (hΓ_lt : ∀ t ∈ Ici t₀, auxGamma θ φ ψ t < 1) :
    IntegrableOn (auxAlpha δ (auxGamma θ φ ψ)) (Icc t₀ T) volume := by
  set Γ := auxGamma θ φ ψ
  have hΓ_c1 : ContDiffOn ℝ 1 Γ (Ici t₀) := contDiffOn_auxGamma hθ hφ hψ
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  have hinv_Γ : ContinuousOn (fun t ↦ (1 - Γ t)⁻¹) (Icc t₀ T) :=
    (continuousOn_const.sub (hΓ_c1.continuousOn.mono hsub)).inv₀
      fun t ht ↦ sub_ne_zero.mpr (hΓ_lt t (hsub ht)).ne'
  have hinv_δ : ContinuousOn (fun t ↦ (δ t)⁻¹) (Icc t₀ T) :=
    (hδ.continuousOn.mono hsub).inv₀ fun t ht ↦ (hδ_pos t (hsub ht)).ne'
  have hnum : IntegrableOn (fun t ↦ δ t - deriv Γ t) (Icc t₀ T) volume :=
    (hδ.continuousOn.mono hsub).integrableOn_Icc.sub (integrableOn_deriv_of_contDiffOn hΓ_c1)
  have hterm1 := integrableOn_Icc_smul_of_integrableOn_of_continuousOn hnum hinv_Γ
  have hterm2 := integrableOn_Icc_smul_of_integrableOn_of_continuousOn
    (integrableOn_deriv_of_contDiffOn hδ) hinv_δ
  refine (hterm1.sub hterm2).congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  simp only [Pi.sub_apply, auxAlpha_apply, smul_eq_mul, div_eq_mul_inv]

/-- Local integrability of `auxB lam θ δ (auxGamma θ φ ψ)` on $[t_0, T]$ when
$\lambda, \theta, \delta, \phi, \psi$ are $C^1$ on $[t_0, +\infty)$ with $\delta(t) > 0$ and
$\Gamma(t) < 1$. -/
theorem integrableOn_auxB {t₀ T : ℝ} {lam θ δ φ ψ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Ici t₀)) (hθ : ContDiffOn ℝ 1 θ (Ici t₀))
    (hδ : ContDiffOn ℝ 1 δ (Ici t₀)) (hφ : ContDiffOn ℝ 1 φ (Ici t₀))
    (hψ : ContDiffOn ℝ 1 ψ (Ici t₀))
    (hδ_pos : ∀ t ∈ Ici t₀, 0 < δ t) (hΓ_lt : ∀ t ∈ Ici t₀, auxGamma θ φ ψ t < 1) :
    IntegrableOn (auxB lam θ δ (auxGamma θ φ ψ)) (Icc t₀ T) volume := by
  set Γ := auxGamma θ φ ψ
  have hΓ_c1 : ContDiffOn ℝ 1 Γ (Ici t₀) := contDiffOn_auxGamma hθ hφ hψ
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  have hinv_Γ : ContinuousOn (fun t ↦ (1 - Γ t)⁻¹) (Icc t₀ T) :=
    (continuousOn_const.sub (hΓ_c1.continuousOn.mono hsub)).inv₀
      fun t ht ↦ sub_ne_zero.mpr (hΓ_lt t (hsub ht)).ne'
  have hfactor : ContinuousOn (fun t ↦ lam t * θ t * (δ t)⁻¹) (Icc t₀ T) :=
    ((hlam.continuousOn.mono hsub).mul (hθ.continuousOn.mono hsub)).mul
      ((hδ.continuousOn.mono hsub).inv₀ fun t ht ↦ (hδ_pos t (hsub ht)).ne')
  have hd_prod : IntegrableOn (deriv (fun s ↦ lam s * θ s)) (Icc t₀ T) volume :=
    integrableOn_deriv_of_contDiffOn (hlam.mul hθ)
  have hd_δ := integrableOn_Icc_smul_of_integrableOn_of_continuousOn
    (integrableOn_deriv_of_contDiffOn hδ) hfactor
  have htot := integrableOn_Icc_smul_of_integrableOn_of_continuousOn (hd_prod.sub hd_δ) hinv_Γ
  refine htot.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  simp only [Pi.sub_apply, auxB_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Nonemptiness hypothesis $\mathrm{zer}(A + B) \ne \emptyset$ for the structured inclusion
$0 \in (A + B)(x)$. -/
def AssumptionH2 {H : Type*} [AddGroup H] (A : H → Set H) (B : H → H) : Prop :=
  (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty

/-- Definitional unfolding of `AssumptionH2`. -/
theorem assumptionH2_def {H : Type*} [AddGroup H] (A : H → Set H) (B : H → H) :
    AssumptionH2 A B =
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty :=
  rfl

/-- Equivalence characterization of `AssumptionH2`. -/
@[simp, grind =] theorem assumptionH2_iff {H : Type*} [AddGroup H] {A : H → Set H} {B : H → H} :
    AssumptionH2 A B ↔
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty :=
  Iff.rfl

/-- Standing coefficient hypothesis on $[t_0, +\infty)$: $\alpha(t) > 0$, $b(t) \ge 0$, and
$\beta(t) > 0$ for all $t \ge t_0$, $\alpha$ and $b$ are locally integrable on $[t_0, +\infty)$,
and $\beta$ is locally absolutely continuous on $[t_0, +\infty)$. -/
def AssumptionH3 (t₀ : ℝ) (α β b : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici t₀, 0 < α t ∧ 0 ≤ b t ∧ 0 < β t) ∧ (∀ T ≥ t₀, IntegrableOn α (Icc t₀ T) volume) ∧
    (∀ T ≥ t₀, IntegrableOn b (Icc t₀ T) volume) ∧ IsLocallyACOnIci t₀ β

/-- Definitional unfolding of `AssumptionH3`. -/
theorem assumptionH3_def (t₀ : ℝ) (α β b : ℝ → ℝ) :
    AssumptionH3 t₀ α β b = ((∀ t ∈ Ici t₀, 0 < α t ∧ 0 ≤ b t ∧ 0 < β t) ∧
      (∀ T ≥ t₀, IntegrableOn α (Icc t₀ T) volume) ∧
      (∀ T ≥ t₀, IntegrableOn b (Icc t₀ T) volume) ∧ IsLocallyACOnIci t₀ β) := rfl

/-- Equivalence characterization of `AssumptionH3`. -/
@[simp, grind =] theorem assumptionH3_iff {t₀ : ℝ} {α β b : ℝ → ℝ} :
    AssumptionH3 t₀ α β b ↔ (∀ t ∈ Ici t₀, 0 < α t ∧ 0 ≤ b t ∧ 0 < β t) ∧
      (∀ T ≥ t₀, IntegrableOn α (Icc t₀ T) volume) ∧
      (∀ T ≥ t₀, IntegrableOn b (Icc t₀ T) volume) ∧ IsLocallyACOnIci t₀ β := Iff.rfl

section OperatorAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing operator and splitting-parameter hypothesis on $[t_0, +\infty)$:
$A$ is maximally $\rho$-comonotone, $B$ is $\nu$-cocoercive with $\nu > 0$, $\lambda$ and $\gamma$
are $C^1$ on $[t_0, +\infty)$ with $\lambda(t) > 0$ and
$\gamma(t) \in [\underline{\gamma}, \bar{\gamma}] \subset (\max(0, -2\rho), 2\nu)$, and the
cocoercivity modulus $\Lambda(t) = \lambda(t)\Omega(\rho, \nu, \gamma(t))$ is uniformly bounded
away from zero on $[t_0, +\infty)$. -/
def AssumptionH1Core (ρ ν t₀ γMin γMax : ℝ) (A : H → Set H) (B : H → H) (lam γ : ℝ → ℝ) : Prop :=
  IsMaximalRhoComonotone ρ A ∧ 0 < ν ∧ IsCocoercive ν B ∧
    ContDiffOn ℝ 1 lam (Ici t₀) ∧ ContDiffOn ℝ 1 γ (Ici t₀) ∧
    max 0 (-2 * ρ) < γMin ∧ γMax < 2 * ν ∧ (∀ t ∈ Ici t₀, 0 < lam t ∧ γ t ∈ Icc γMin γMax) ∧
    ∃ ΛLow : ℝ, 0 < ΛLow ∧ ∀ t ∈ Ici t₀, ΛLow ≤ cocoercivityConst ρ ν (lam t) (γ t)

/-- Definitional unfolding of `AssumptionH1Core`. -/
theorem assumptionH1Core_def (ρ ν t₀ γMin γMax : ℝ) (A : H → Set H) (B : H → H) (lam γ : ℝ → ℝ) :
    AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ =
      (IsMaximalRhoComonotone ρ A ∧ 0 < ν ∧ IsCocoercive ν B ∧
        ContDiffOn ℝ 1 lam (Ici t₀) ∧ ContDiffOn ℝ 1 γ (Ici t₀) ∧
        max 0 (-2 * ρ) < γMin ∧ γMax < 2 * ν ∧ (∀ t ∈ Ici t₀, 0 < lam t ∧ γ t ∈ Icc γMin γMax) ∧
        ∃ ΛLow : ℝ, 0 < ΛLow ∧ ∀ t ∈ Ici t₀, ΛLow ≤ cocoercivityConst ρ ν (lam t) (γ t)) := rfl

/-- Equivalence characterization of `AssumptionH1Core`. -/
@[simp, grind =] theorem assumptionH1Core_iff {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ ↔
      IsMaximalRhoComonotone ρ A ∧ 0 < ν ∧ IsCocoercive ν B ∧
        ContDiffOn ℝ 1 lam (Ici t₀) ∧ ContDiffOn ℝ 1 γ (Ici t₀) ∧
        max 0 (-2 * ρ) < γMin ∧ γMax < 2 * ν ∧ (∀ t ∈ Ici t₀, 0 < lam t ∧ γ t ∈ Icc γMin γMax) ∧
        ∃ ΛLow : ℝ, 0 < ΛLow ∧ ∀ t ∈ Ici t₀, ΛLow ≤ cocoercivityConst ρ ν (lam t) (γ t) := Iff.rfl

/-- Local absolute continuity of $\lambda$ on $[t_0, +\infty)$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.isLocallyACOnIci_lam {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) : IsLocallyACOnIci t₀ lam :=
  isLocallyACOnIci_of_contDiffOn h.2.2.2.1

/-- Local absolute continuity of $\gamma$ on $[t_0, +\infty)$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.isLocallyACOnIci_gamma {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) : IsLocallyACOnIci t₀ γ :=
  isLocallyACOnIci_of_contDiffOn h.2.2.2.2.1

/-- Strict positivity $\underline{\gamma} > 0$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.gammaMin_pos {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) : 0 < γMin :=
  (max_lt_iff.mp h.2.2.2.2.2.1).1

/-- Pointwise positivity $\lambda(t) > 0$ for $t \ge t_0$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.lam_pos {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H} {lam γ : ℝ → ℝ}
    (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) {t : ℝ} (ht : t ∈ Ici t₀) : 0 < lam t :=
  (h.2.2.2.2.2.2.2.1 t ht).1

/-- Compact containment $\gamma(t) \in [\underline{\gamma}, \bar{\gamma}]$ under
`AssumptionH1Core`. -/
theorem AssumptionH1Core.gamma_mem_Icc {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) {t : ℝ} (ht : t ∈ Ici t₀) :
    γ t ∈ Icc γMin γMax := (h.2.2.2.2.2.2.2.1 t ht).2

/-- Open-interval containment $\gamma(t) \in (\max(0, -2\rho), 2\nu)$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.gamma_mem_Ioo {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) {t : ℝ} (ht : t ∈ Ici t₀) :
    γ t ∈ Ioo (max 0 (-2 * ρ)) (2 * ν) :=
  ⟨lt_of_lt_of_le h.2.2.2.2.2.1 (h.gamma_mem_Icc ht).1,
    lt_of_le_of_lt (h.gamma_mem_Icc ht).2 h.2.2.2.2.2.2.1⟩

/-- Pointwise positivity $\gamma(t) > 0$ for $t \ge t_0$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.gamma_pos {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) {t : ℝ} (ht : t ∈ Ici t₀) :
    0 < γ t := lt_of_lt_of_le h.gammaMin_pos (h.gamma_mem_Icc ht).1

/-- Infimum formulation $\inf_{t \ge t_0} \Lambda(t) > 0$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.sInf_cocoercivityConst_pos {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) :
    0 < sInf ((fun t ↦ cocoercivityConst ρ ν (lam t) (γ t)) '' Ici t₀) := by
  obtain ⟨ΛLow, hΛ_pos, hΛ_le⟩ := h.2.2.2.2.2.2.2.2
  exact lt_of_lt_of_le hΛ_pos (le_csInf ⟨cocoercivityConst ρ ν (lam t₀) (γ t₀), t₀, le_rfl, rfl⟩
    fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hΛ_le t ht)

/-- Uniform positive lower bound on $\Omega(\rho, \nu, \gamma(t))$ under `AssumptionH1Core`. -/
theorem AssumptionH1Core.exists_pos_le_omegaConst {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) :
    ∃ ΩLow : ℝ, 0 < ΩLow ∧ ∀ t ∈ Ici t₀, ΩLow ≤ omegaConst ρ ν (γ t) :=
  exists_pos_le_omegaConst_of_mapsTo_Icc h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    fun _ ht ↦ h.gamma_mem_Icc ht

/-- Infimum positivity $\inf_{t \ge t_0} \Omega(\rho, \nu, \gamma(t)) > 0$ under
`AssumptionH1Core`. -/
theorem AssumptionH1Core.sInf_omegaConst_pos {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (h : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) :
    0 < sInf ((fun t ↦ omegaConst ρ ν (γ t)) '' Ici t₀) :=
  sInf_image_omegaConst_pos h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 fun _ ht ↦ h.gamma_mem_Icc ht

/-- Full parameter hypothesis on $[t_0, +\infty)$, extending `AssumptionH1Core` with $C^1$
auxiliary parameter functions $\delta, \theta, \phi, \psi$ satisfying $\delta(t) > 0$,
$\theta(t) \in [0, 1]$, $\phi(t) \ge 0$, $\psi(t) \ge 0$, and $\Gamma(t) < 1$ for $t \ge t_0$. -/
def AssumptionH1Full (ρ ν t₀ γMin γMax : ℝ) (A : H → Set H) (B : H → H)
    (lam γ δ θ φ ψ : ℝ → ℝ) : Prop :=
  AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ ∧ ContDiffOn ℝ 1 δ (Ici t₀) ∧
    ContDiffOn ℝ 1 θ (Ici t₀) ∧ ContDiffOn ℝ 1 φ (Ici t₀) ∧ ContDiffOn ℝ 1 ψ (Ici t₀) ∧
    ∀ t ∈ Ici t₀, 0 < δ t ∧ θ t ∈ Icc 0 1 ∧ 0 ≤ φ t ∧ 0 ≤ ψ t ∧ auxGamma θ φ ψ t < 1

/-- Definitional unfolding of `AssumptionH1Full`. -/
theorem assumptionH1Full_def (ρ ν t₀ γMin γMax : ℝ) (A : H → Set H) (B : H → H)
    (lam γ δ θ φ ψ : ℝ → ℝ) : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ =
      (AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ ∧ ContDiffOn ℝ 1 δ (Ici t₀) ∧
        ContDiffOn ℝ 1 θ (Ici t₀) ∧ ContDiffOn ℝ 1 φ (Ici t₀) ∧ ContDiffOn ℝ 1 ψ (Ici t₀) ∧
        ∀ t ∈ Ici t₀, 0 < δ t ∧ θ t ∈ Icc 0 1 ∧ 0 ≤ φ t ∧ 0 ≤ ψ t ∧ auxGamma θ φ ψ t < 1) := rfl

/-- Equivalence characterization of `AssumptionH1Full`. -/
@[simp, grind =] theorem assumptionH1Full_iff {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ δ θ φ ψ : ℝ → ℝ} : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ ↔
      AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ ∧ ContDiffOn ℝ 1 δ (Ici t₀) ∧
        ContDiffOn ℝ 1 θ (Ici t₀) ∧ ContDiffOn ℝ 1 φ (Ici t₀) ∧ ContDiffOn ℝ 1 ψ (Ici t₀) ∧
        ∀ t ∈ Ici t₀, 0 < δ t ∧ θ t ∈ Icc 0 1 ∧ 0 ≤ φ t ∧ 0 ≤ ψ t ∧ auxGamma θ φ ψ t < 1 := Iff.rfl

/-- Projection from `AssumptionH1Full` to `AssumptionH1Core`. -/
theorem AssumptionH1Full.core {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ δ θ φ ψ : ℝ → ℝ} (h : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) :
    AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ := h.1

/-- Under `AssumptionH1Full`, the local integrability of `auxAlpha` and `auxB` and the local
absolute continuity of `auxBeta` hold automatically, so `AssumptionH3` reduces to their pointwise
sign conditions on $[t_0, +\infty)$. -/
theorem assumptionH3_auxCoeffs_of_pos {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ δ θ φ ψ : ℝ → ℝ} (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ)
    (hsign : ∀ t ∈ Ici t₀, 0 < auxAlpha δ (auxGamma θ φ ψ) t ∧
      0 ≤ auxB lam θ δ (auxGamma θ φ ψ) t ∧ 0 < auxBeta lam θ (auxGamma θ φ ψ) t) :
    AssumptionH3 t₀ (auxAlpha δ (auxGamma θ φ ψ)) (auxBeta lam θ (auxGamma θ φ ψ))
      (auxB lam θ δ (auxGamma θ φ ψ)) :=
  ⟨hsign,
    fun _ _ ↦ integrableOn_auxAlpha hH1.2.1 hH1.2.2.1 hH1.2.2.2.1 hH1.2.2.2.2.1
      (fun t ht ↦ (hH1.2.2.2.2.2 t ht).1) (fun t ht ↦ (hH1.2.2.2.2.2 t ht).2.2.2.2),
    fun _ _ ↦ integrableOn_auxB hH1.core.2.2.2.1 hH1.2.2.1 hH1.2.1 hH1.2.2.2.1
      hH1.2.2.2.2.1 (fun t ht ↦ (hH1.2.2.2.2.2 t ht).1) (fun t ht ↦ (hH1.2.2.2.2.2 t ht).2.2.2.2),
    isLocallyACOnIci_auxBeta hH1.core.2.2.2.1 hH1.2.2.1 hH1.2.2.2.1 hH1.2.2.2.2.1
      fun t ht ↦ (hH1.2.2.2.2.2 t ht).2.2.2.2⟩
end OperatorAssumptions
end CoefficientsAndAssumptions

/-! ### 2. Trajectory regularity of the splitting operator and time-derivative sensitivity -/

section SplittingTrajectorySensitivity

private lemma isLocallyACOnIci_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {t₀ : ℝ} {f : ℝ → E} {g : ℝ → F} (hf : IsLocallyACOnIci t₀ f) (hg : IsLocallyACOnIci t₀ g) :
    IsLocallyACOnIci t₀ (fun t ↦ (f t, g t)) :=
  fun T hT ↦ (hf T hT).prodMk (hg T hT)

private lemma isLocallyACOnIci_congr {E : Type*} [PseudoMetricSpace E] {t₀ : ℝ} {f g : ℝ → E}
    (hf : IsLocallyACOnIci t₀ f) (hEq : EqOn f g (Ici t₀)) : IsLocallyACOnIci t₀ g :=
  fun T hT ↦ (hf T hT).congr fun _ ht ↦ hEq (uIcc_of_le hT.le ▸ ht).1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Along any locally absolutely continuous trajectory $x$ on $[t_0, +\infty)$, the composite
unscaled forward-backward residual $t \mapsto R_{\gamma(t)}(x(t))$ is locally absolutely continuous
on $[t_0, +\infty)$ under `AssumptionH1Core` and `AssumptionH2`. -/
theorem isLocallyACOnIci_fbResidualOp {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) (hH2 : AssumptionH2 A B)
    {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    IsLocallyACOnIci t₀ (fun t ↦ fbResidualOp A B (γ t) (x t)) := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ := hH1.exists_pos_le_omegaConst
  refine (isLocallyACOnIci_prodMk hx hH1.isLocallyACOnIci_gamma).comp_lipschitzOnWith_Icc
    (g := fun q : H × ℝ ↦ fbResidualOp A B q.2 q.1) fun T _ ↦ ?_
  have hx_cont : ContinuousOn x (Icc t₀ T) := hx.continuousOn.mono Icc_subset_Ici_self
  have hB_cont : Continuous B := (hH1.2.2.1.lipschitzWith hH1.2.1).continuous
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx_cont.sub (continuousOn_const : ContinuousOn (fun _ ↦ xBar) (Icc t₀ T)))
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hB_cont.comp_continuousOn hx_cont)
  set Mx' : ℝ := max Mx 0; set MB' : ℝ := max MB 0
  have hMx'_nn : 0 ≤ Mx' := le_max_right Mx 0; have hMB'_nn : 0 ≤ MB' := le_max_right MB 0
  have hν_pos : 0 < ν := hH1.2.1; have hγMin_pos : 0 < γMin := hH1.gammaMin_pos
  set C₁ : ℝ := 4 * (1 / ΩLow + 4) * (ν / γMin)
  set C₂ : ℝ := (2 * Mx' + 8 * ν * MB') / γMin
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨Real.toNNReal (C₁ + C₂), LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rcases hq₁ with ⟨s, hs_Icc, rfl⟩; rcases hq₂ with ⟨t, ht_Icc, rfl⟩
  rw [Real.coe_toNNReal _ (add_nonneg hC₁_nn hC₂_nn), dist_eq_norm]
  have hs_Ici : s ∈ Ici t₀ := hs_Icc.1; have ht_Ici : t ∈ Ici t₀ := ht_Icc.1
  have hγs_ge : γMin ≤ γ s := (hH1.gamma_mem_Icc hs_Ici).1
  have hγs_pos : 0 < γ s := hH1.gamma_pos hs_Ici
  have hsens := norm_smul_splittingOp_sub_le hH1.1 hν_pos hH1.2.2.1 zero_lt_one zero_lt_one
    (hH1.gamma_mem_Ioo hs_Ici) (hH1.gamma_mem_Ioo ht_Ici) hxBar (x s) (x t)
  rw [one_smul, one_smul, splittingOp_one, splittingOp_one, cocoercivityConst_def, one_mul] at hsens
  have h1_le : 4 * (1 / omegaConst ρ ν (γ s) + 4) * (ν / γ s) ≤ C₁ :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add_left (one_div_le_one_div_of_le hΩ_pos (hΩ_le s hs_Ici)) 4) (by norm_num))
      (div_le_div_of_nonneg_left hν_pos.le hγMin_pos hγs_ge) (by positivity) (by positivity)
  have hxs_le : ‖x s - xBar‖ ≤ Mx' := (hMx s hs_Icc).trans (le_max_left Mx 0)
  have hBs_le : ‖B (x s)‖ ≤ MB' := (hMB s hs_Icc).trans (le_max_left MB 0)
  have hdiv_le : (2 * ‖x s - xBar‖ + 8 * ν * ‖B (x s)‖) / γ s ≤ C₂ :=
    (div_le_div_of_nonneg_right (by nlinarith) hγs_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hγMin_pos hγs_ge)
  have h2_le : 2 * |γ s - γ t| / γ s * ‖x s - xBar‖ +
      8 * ν * |γ s - γ t| / γ s * ‖B (x s)‖ ≤ C₂ * |γ s - γ t| := by
    rw [show 2 * |γ s - γ t| / γ s * ‖x s - xBar‖ + 8 * ν * |γ s - γ t| / γ s * ‖B (x s)‖ =
      ((2 * ‖x s - xBar‖ + 8 * ν * ‖B (x s)‖) / γ s) * |γ s - γ t| by ring]
    exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)
  have hdist_x : ‖x s - x t‖ ≤ dist (x s, γ s) (x t, γ t) := by
    rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
  have hdist_γ : |γ s - γ t| ≤ dist (x s, γ s) (x t, γ t) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  linarith [mul_le_mul_of_nonneg_right h1_le (norm_nonneg (x s - x t)),
    mul_le_mul_of_nonneg_left hdist_x hC₁_nn, mul_le_mul_of_nonneg_left hdist_γ hC₂_nn]

/-- Along any locally absolutely continuous trajectory $x$ on $[t_0, +\infty)$, the composite scaled
splitting operator $t \mapsto T_{\lambda(t), \gamma(t)}(x(t))$ is locally absolutely continuous on
$[t_0, +\infty)$ under `AssumptionH1Core` and `AssumptionH2`. -/
theorem isLocallyACOnIci_splittingOp {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) (hH2 : AssumptionH2 A B)
    {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    IsLocallyACOnIci t₀ (fun t ↦ splittingOp A B (lam t) (γ t) (x t)) :=
  (hH1.isLocallyACOnIci_lam.inv fun _ ht ↦ (hH1.lam_pos ht).ne').smul
    (isLocallyACOnIci_fbResidualOp hH1 hH2 hx)

/-- Almost-everywhere time-derivative sensitivity bound for $t \mapsto R_{\gamma(t)}(x(t))$ given
any positive lower bound $\underline{\Omega} > 0$ on $\Omega(\rho, \nu, \gamma(t))$. -/
theorem ae_norm_deriv_fbResidualOp_le_of_omegaLow {ρ ν t₀ γMin γMax ΩLow : ℝ} {A : H → Set H}
    {B : H → H} {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hΩ_pos : 0 < ΩLow) (hΩ_le : ∀ t ∈ Ici t₀, ΩLow ≤ omegaConst ρ ν (γ t)) {xBar : H}
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      ‖deriv (fun s ↦ fbResidualOp A B (γ s) (x s)) t‖ ≤
        4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ +
          2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ := by
  set U : ℝ → H := fun s ↦ fbResidualOp A B (γ s) (x s)
  have hU_ac : IsLocallyACOnIci t₀ U := isLocallyACOnIci_fbResidualOp hH1 ⟨xBar, hxBar⟩ hx
  have hB_cont : Continuous B := (hH1.2.2.1.lipschitzWith hH1.2.1).continuous
  filter_upwards [ae_gt_of_restrict_Ici t₀, hU_ac.ae_hasDerivAt, hx.ae_hasDerivAt,
    hH1.isLocallyACOnIci_gamma.ae_hasDerivAt] with t ht hU_d hx_d hγ_d
  have ht_Ici : t ∈ Ici t₀ := ht.le; have hγt_pos : 0 < γ t := hH1.gamma_pos ht_Ici
  have hshift_c : Continuous (fun h : ℝ ↦ t + h) := by fun_prop
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 t) := by
    simpa only [add_zero] using
      (hshift_c.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hx_tend : Tendsto (fun h : ℝ ↦ x (t + h)) (𝓝[>] 0) (𝓝 (x t)) :=
    hx_d.continuousAt.tendsto.comp hshift
  have hγ_tend : Tendsto (fun h : ℝ ↦ γ (t + h)) (𝓝[>] 0) (𝓝 (γ t)) :=
    hγ_d.continuousAt.tendsto.comp hshift
  have hU_slope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (U (t + h) - U t)‖) (𝓝[>] 0) (𝓝 ‖deriv U t‖) :=
    hU_d.tendsto_slope_zero_right.norm
  have hx_slope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (x (t + h) - x t)‖) (𝓝[>] 0) (𝓝 ‖deriv x t‖) :=
    hx_d.tendsto_slope_zero_right.norm
  have hγ_slope : Tendsto (fun h : ℝ ↦ |h⁻¹ * (γ (t + h) - γ t)|) (𝓝[>] 0) (𝓝 |deriv γ t|) := by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hγ_d.tendsto_slope_zero_right.norm
  have hrhs_tend : Tendsto (fun h : ℝ ↦
      4 * (1 / ΩLow + 4) * (ν / γ (t + h)) * ‖h⁻¹ • (x (t + h) - x t)‖ +
        (2 * |h⁻¹ * (γ (t + h) - γ t)| / γ (t + h)) * ‖x (t + h) - xBar‖ +
        (8 * ν * |h⁻¹ * (γ (t + h) - γ t)| / γ (t + h)) * ‖B (x (t + h))‖) (𝓝[>] 0)
      (𝓝 (4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ +
        2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖)) :=
    (((tendsto_const_nhds.mul (tendsto_const_nhds.div hγ_tend hγt_pos.ne')).mul hx_slope).add
      (((tendsto_const_nhds.mul hγ_slope).div hγ_tend hγt_pos.ne').mul
        (hx_tend.sub tendsto_const_nhds).norm)).add
      (((tendsto_const_nhds.mul hγ_slope).div hγ_tend hγt_pos.ne').mul
        (hB_cont.continuousAt.tendsto.comp hx_tend).norm)
  refine le_of_tendsto_of_tendsto hU_slope hrhs_tend ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := mem_Ioi.mp hh
  have hth_Ici : t + h ∈ Ici t₀ := (lt_add_of_lt_of_pos ht hh_pos).le
  have hγth_pos : 0 < γ (t + h) := hH1.gamma_pos hth_Ici
  have hsens := norm_smul_splittingOp_sub_le hH1.1 hH1.2.1 hH1.2.2.1 zero_lt_one zero_lt_one
    (hH1.gamma_mem_Ioo hth_Ici) (hH1.gamma_mem_Ioo ht_Ici) hxBar (x (t + h)) (x t)
  rw [one_smul, one_smul, splittingOp_one, splittingOp_one, cocoercivityConst_def, one_mul] at hsens
  have hcoef_le : 4 * (1 / omegaConst ρ ν (γ (t + h)) + 4) * (ν / γ (t + h)) ≤
      4 * (1 / ΩLow + 4) * (ν / γ (t + h)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (one_div_le_one_div_of_le hΩ_pos (hΩ_le (t + h) hth_Ici)) 4) (by norm_num))
      (div_nonneg hH1.2.1.le hγth_pos.le)
  have hsens' : ‖U (t + h) - U t‖ ≤
      4 * (1 / ΩLow + 4) * (ν / γ (t + h)) * ‖x (t + h) - x t‖ +
        2 * |γ (t + h) - γ t| / γ (t + h) * ‖x (t + h) - xBar‖ +
        8 * ν * |γ (t + h) - γ t| / γ (t + h) * ‖B (x (t + h))‖ := by
    dsimp only [U]; linarith [mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg (x (t + h) - x t))]
  have hmul := mul_le_mul_of_nonneg_left hsens' (inv_nonneg.mpr hh_pos.le)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  linarith [show h⁻¹ * (4 * (1 / ΩLow + 4) * (ν / γ (t + h)) * ‖x (t + h) - x t‖ +
        2 * |γ (t + h) - γ t| / γ (t + h) * ‖x (t + h) - xBar‖ +
        8 * ν * |γ (t + h) - γ t| / γ (t + h) * ‖B (x (t + h))‖) =
      4 * (1 / ΩLow + 4) * (ν / γ (t + h)) * (h⁻¹ * ‖x (t + h) - x t‖) +
        (2 * (h⁻¹ * |γ (t + h) - γ t|) / γ (t + h)) * ‖x (t + h) - xBar‖ +
        (8 * ν * (h⁻¹ * |γ (t + h) - γ t|) / γ (t + h)) * ‖B (x (t + h))‖ by ring]

/-- Almost-everywhere time-derivative sensitivity bound for
$t \mapsto \lambda(t) T_{\lambda(t), \gamma(t)}(x(t))$ given $\underline{\Omega} > 0$. -/
theorem ae_norm_deriv_lam_smul_splittingOp_le_of_omegaLow {ρ ν t₀ γMin γMax ΩLow : ℝ}
    {A : H → Set H} {B : H → H} {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hΩ_pos : 0 < ΩLow) (hΩ_le : ∀ t ∈ Ici t₀, ΩLow ≤ omegaConst ρ ν (γ t)) {xBar : H}
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), ‖deriv (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) t‖
      ≤ 4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ +
        2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ := by
  filter_upwards [ae_gt_of_restrict_Ici t₀,
    ae_norm_deriv_fbResidualOp_le_of_omegaLow hH1 hΩ_pos hΩ_le hxBar hx] with t ht hbound
  have hev : (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) =ᶠ[𝓝 t]
      fun s ↦ fbResidualOp A B (γ s) (x s) := by
    filter_upwards [Ici_mem_nhds ht] with s hs using lam_smul_splittingOp (hH1.lam_pos hs).ne' (x s)
  rwa [hev.deriv_eq]

/-- Almost-everywhere time-derivative sensitivity bound for
$t \mapsto \lambda(t) T_{\lambda(t), \gamma(t)}(x(t))$ with
$\underline{\Omega} = \inf_{s \ge t_0} \Omega(\rho, \nu, \gamma(s)) > 0$. -/
theorem ae_norm_deriv_lam_smul_splittingOp_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) {xBar : H}
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    let ΩLow := sInf ((fun s ↦ omegaConst ρ ν (γ s)) '' Ici t₀)
    ∀ᵐ t ∂volume.restrict (Ici t₀), ‖deriv (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) t‖
      ≤ 4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ +
        2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ :=
  ae_norm_deriv_lam_smul_splittingOp_le_of_omegaLow hH1 hH1.sInf_omegaConst_pos
    (fun _ ht ↦ sInf_image_omegaConst_le hH1.2.1 hH1.2.2.2.2.2.1 hH1.2.2.2.2.2.2.1
      (fun _ hs ↦ hH1.gamma_mem_Icc hs) ht) hxBar hx
end SplittingTrajectorySensitivity

/-! ### 3. Strong global solutions and equivalent first-order formulation -/

section FirstOrderEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A trajectory $x : \mathbb{R} \to H$ is a **strong global solution** on $[t_0, +\infty)$ of
$\ddot{x}(t) + \alpha(t)\dot{x}(t) + \beta(t)\frac{d}{dt}T_{\lambda(t), \gamma(t)}(x(t)) +
b(t)T_{\lambda(t), \gamma(t)}(x(t)) = 0$ with Cauchy data $(x_0, u_0)$ if $x$ and
`derivWithin x (Ici t₀)` are locally absolutely continuous on $[t_0, +\infty)$, the second-order
equation holds almost everywhere on $[t_0, +\infty)$, and $x(t_0) = x_0$,
`derivWithin x (Ici t₀) t₀ = u₀`. -/
def IsStrongGlobalSol (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (x₀ u₀ : H) (x : ℝ → H) : Prop :=
  IsLocallyACOnIci t₀ x ∧ IsLocallyACOnIci t₀ (derivWithin x (Ici t₀)) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀), deriv (derivWithin x (Ici t₀)) t +
      α t • derivWithin x (Ici t₀) t + β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t +
      b t • splittingOp A B (lam t) (γ t) (x t) = 0) ∧
    x t₀ = x₀ ∧ derivWithin x (Ici t₀) t₀ = u₀

/-- Definitional unfolding of `IsStrongGlobalSol`. -/
theorem isStrongGlobalSol_def (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (x₀ u₀ : H) (x : ℝ → H) : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x =
      (IsLocallyACOnIci t₀ x ∧ IsLocallyACOnIci t₀ (derivWithin x (Ici t₀)) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), deriv (derivWithin x (Ici t₀)) t +
          α t • derivWithin x (Ici t₀) t +
          β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t +
          b t • splittingOp A B (lam t) (γ t) (x t) = 0) ∧
        x t₀ = x₀ ∧ derivWithin x (Ici t₀) t₀ = u₀) := rfl

/-- Equivalence characterization of `IsStrongGlobalSol`. -/
@[simp, grind =] theorem isStrongGlobalSol_iff {t₀ : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H} :
    IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x ↔
      IsLocallyACOnIci t₀ x ∧ IsLocallyACOnIci t₀ (derivWithin x (Ici t₀)) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), deriv (derivWithin x (Ici t₀)) t +
          α t • derivWithin x (Ici t₀) t +
          β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t +
          b t • splittingOp A B (lam t) (γ t) (x t) = 0) ∧
        x t₀ = x₀ ∧ derivWithin x (Ici t₀) t₀ = u₀ := Iff.rfl

/-- A trajectory pair $(x, z) : \mathbb{R} \to H \times H$ solves the **equivalent first-order
splitting dynamical system** on $[t_0, +\infty)$ with Cauchy data $(x_0, u_0)$ if $x, z$ are
locally absolutely continuous on $[t_0, +\infty)$, satisfy the coupled $(x, z)$ differential
equations almost everywhere on $[t_0, +\infty)$, and satisfy $x(t_0) = x_0$ and
$z(t_0) = -u_0 - \beta(t_0) T_{\lambda(t_0), \gamma(t_0)}(x_0)$. -/
def IsFirstOrderSHDSSol (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (x₀ u₀ : H) (x z : ℝ → H) : Prop :=
  IsLocallyACOnIci t₀ x ∧ IsLocallyACOnIci t₀ z ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv x t + β t • splittingOp A B (lam t) (γ t) (x t) + z t = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv z t - α t • deriv x t - (b t - deriv β t) • splittingOp A B (lam t) (γ t) (x t) = 0) ∧
    x t₀ = x₀ ∧ z t₀ = -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀

/-- Definitional unfolding of `IsFirstOrderSHDSSol`. -/
theorem isFirstOrderSHDSSol_def (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (x₀ u₀ : H) (x z : ℝ → H) : IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z =
      (IsLocallyACOnIci t₀ x ∧ IsLocallyACOnIci t₀ z ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          deriv x t + β t • splittingOp A B (lam t) (γ t) (x t) + z t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), deriv z t - α t • deriv x t -
          (b t - deriv β t) • splittingOp A B (lam t) (γ t) (x t) = 0) ∧
        x t₀ = x₀ ∧ z t₀ = -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀) := rfl

/-- Equivalence characterization of `IsFirstOrderSHDSSol`. -/
@[simp, grind =] theorem isFirstOrderSHDSSol_iff {t₀ : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x z : ℝ → H} :
    IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z ↔
      IsLocallyACOnIci t₀ x ∧ IsLocallyACOnIci t₀ z ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          deriv x t + β t • splittingOp A B (lam t) (γ t) (x t) + z t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), deriv z t - α t • deriv x t -
          (b t - deriv β t) • splittingOp A B (lam t) (γ t) (x t) = 0) ∧
        x t₀ = x₀ ∧ z t₀ = -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀ := Iff.rfl

/-- `IsStrongGlobalSol` depends only on the restriction of $x$ to $[t_0, +\infty)$. -/
theorem IsStrongGlobalSol.congr {t₀ : ℝ} {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ}
    {x₀ u₀ : H} {x₁ x₂ : ℝ → H} (h₁ : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x₁)
    (hEq : EqOn x₁ x₂ (Ici t₀)) : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x₂ := by
  have hd_eq : EqOn (derivWithin x₁ (Ici t₀)) (derivWithin x₂ (Ici t₀)) (Ici t₀) :=
    fun _ ht ↦ derivWithin_congr hEq (hEq ht)
  refine ⟨isLocallyACOnIci_congr h₁.1 hEq, isLocallyACOnIci_congr h₁.2.1 hd_eq, ?_,
    (hEq le_rfl).symm.trans h₁.2.2.2.1, (hd_eq le_rfl).symm.trans h₁.2.2.2.2⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀, h₁.2.2.1] with t ht hode
  have hev_d : derivWithin x₁ (Ici t₀) =ᶠ[𝓝 t] derivWithin x₂ (Ici t₀) := by
    filter_upwards [Ici_mem_nhds ht] with s hs using hd_eq hs
  have hev_T : (fun s ↦ splittingOp A B (lam s) (γ s) (x₁ s)) =ᶠ[𝓝 t]
      fun s ↦ splittingOp A B (lam s) (γ s) (x₂ s) := by
    filter_upwards [Ici_mem_nhds ht] with s hs using congrArg _ (hEq hs)
  rwa [hev_d.deriv_eq, hd_eq ht.le, hev_T.deriv_eq, hEq ht.le] at hode

/-- On $(t_0, +\infty)$, `derivWithin x (Ici t₀) t` agrees with `deriv x t`. -/
theorem IsStrongGlobalSol.derivWithin_eq_deriv_of_gt {t₀ : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (_ : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) {t : ℝ} (ht : t₀ < t) :
    derivWithin x (Ici t₀) t = deriv x t := derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- On $(t_0, +\infty)$, `deriv (derivWithin x (Ici t₀)) t` agrees with `deriv (deriv x) t`. -/
theorem IsStrongGlobalSol.deriv_derivWithin_eq_deriv_deriv_of_gt {t₀ : ℝ} {A : H → Set H}
    {B : H → H} {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (_ : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv (derivWithin x (Ici t₀)) t = deriv (deriv x) t := by
  have hev : derivWithin x (Ici t₀) =ᶠ[𝓝 t] deriv x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using derivWithin_of_mem_nhds (Ici_mem_nhds hs)
  exact hev.deriv_eq

/-- Almost-everywhere second-order dynamical equation for a strong global solution written in terms
of the two-sided derivatives `deriv x` and `deriv (deriv x)`. -/
theorem IsStrongGlobalSol.ae_ode_deriv {t₀ : ℝ} {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H} (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), deriv (deriv x) t + α t • deriv x t +
      β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t +
      b t • splittingOp A B (lam t) (γ t) (x t) = 0 := by
  filter_upwards [ae_gt_of_restrict_Ici t₀, h.2.2.1] with t ht hode
  rwa [h.deriv_derivWithin_eq_deriv_deriv_of_gt ht, h.derivWithin_eq_deriv_of_gt ht] at hode

/-- `IsFirstOrderSHDSSol` depends only on the restrictions of $x$ and $z$ to $[t_0, +\infty)$. -/
theorem IsFirstOrderSHDSSol.congr {t₀ : ℝ} {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ}
    {x₀ u₀ : H} {x₁ x₂ z₁ z₂ : ℝ → H} (h₁ : IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x₁ z₁)
    (hEx : EqOn x₁ x₂ (Ici t₀)) (hEz : EqOn z₁ z₂ (Ici t₀)) :
    IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x₂ z₂ := by
  refine ⟨isLocallyACOnIci_congr h₁.1 hEx, isLocallyACOnIci_congr h₁.2.1 hEz, ?_, ?_,
    (hEx le_rfl).symm.trans h₁.2.2.2.2.1, (hEz le_rfl).symm.trans h₁.2.2.2.2.2⟩
  · filter_upwards [ae_gt_of_restrict_Ici t₀, h₁.2.2.1] with t ht heq1
    have hev_x : x₁ =ᶠ[𝓝 t] x₂ := by filter_upwards [Ici_mem_nhds ht] with s hs using hEx hs
    rwa [hev_x.deriv_eq, hEx ht.le, hEz ht.le] at heq1
  · filter_upwards [ae_gt_of_restrict_Ici t₀, h₁.2.2.2.1] with t ht heq2
    have hev_x : x₁ =ᶠ[𝓝 t] x₂ := by filter_upwards [Ici_mem_nhds ht] with s hs using hEx hs
    have hev_z : z₁ =ᶠ[𝓝 t] z₂ := by filter_upwards [Ici_mem_nhds ht] with s hs using hEz hs
    rwa [hev_z.deriv_eq, hev_x.deriv_eq, hEx ht.le] at heq2

section CompleteHilbertEquivalence

variable [CompleteSpace H]

private lemma hasDerivWithinAt_of_eq_add_integral_continuousOn {t₀ : ℝ} {x g : ℝ → H}
    (hg : ContinuousOn g (Ici t₀)) (hx : ∀ t ∈ Ici t₀, x t = x t₀ + ∫ s in t₀..t, g s) :
    (∀ t ∈ Ici t₀, HasDerivWithinAt x (g t) (Ici t₀) t) ∧
      (∀ t ∈ Ici t₀, derivWithin x (Ici t₀) t = g t) ∧ (∀ t > t₀, HasDerivAt x (g t) t) := by
  let g_ext : ℝ → H := fun s ↦ g (max s t₀)
  have hg_ext : Continuous g_ext :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s t₀
  have hx_ext : EqOn x (fun t ↦ x t₀ + ∫ s in t₀..t, g_ext s) (Ici t₀) := fun t ht ↦ by
    have hint_eq : (∫ s in t₀..t, g s) = ∫ s in t₀..t, g_ext s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp [g_ext, max_eq_left hs.1]
    rw [hx t ht, hint_eq]
  have hd_within : ∀ t ∈ Ici t₀, HasDerivWithinAt x (g t) (Ici t₀) t := fun t ht ↦ by
    have hd_all : HasDerivAt (fun u ↦ x t₀ + ∫ s in t₀..u, g_ext s) (g_ext t) t :=
      (hg_ext.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add (x t₀)
    have hgt : g_ext t = g t := by simp [g_ext, max_eq_left ht]
    exact hgt ▸ hd_all.hasDerivWithinAt.congr hx_ext (hx_ext ht)
  refine ⟨hd_within, fun t ht ↦ (hd_within t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht),
    fun t ht ↦ (hd_within t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩

/-- Every strong global solution has `HasDerivWithinAt x (derivWithin x (Ici t₀) t) (Ici t₀) t` at
every $t \in [t_0, +\infty)$ (including $t = t_0$). -/
theorem IsStrongGlobalSol.hasDerivWithinAt {t₀ : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt x (derivWithin x (Ici t₀) t) (Ici t₀) t := by
  have hrep : ∀ u ∈ Ici t₀, x u = x t₀ + ∫ s in t₀..u, derivWithin x (Ici t₀) s := fun u hu ↦ by
    have hint_eq : (∫ s in t₀..u, deriv x s) = ∫ s in t₀..u, derivWithin x (Ici t₀) s := by
      rcases hu.eq_or_lt with rfl | hlt
      · simp
      · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hlt.le] at hs; exact (derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)).symm
    rw [h.1.eq_add_intervalIntegral hu, hint_eq]
  exact (hasDerivWithinAt_of_eq_add_integral_continuousOn h.2.1.continuousOn hrep).1 t ht

/-- Every strong global solution is two-sidedly differentiable at every $t > t_0$. -/
theorem IsStrongGlobalSol.hasDerivAt_of_gt {t₀ : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (deriv x t) t :=
  h.derivWithin_eq_deriv_of_gt ht ▸ (h.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time-derivative sensitivity bound for $\lambda(t) T_{\lambda(t), \gamma(t)}(x(t))$ specialized
to any strong global solution $x$ on $[t_0, +\infty)$. -/
theorem IsStrongGlobalSol.ae_norm_deriv_lam_smul_splittingOp_le {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) {xBar : H}
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    let ΩLow := sInf ((fun s ↦ omegaConst ρ ν (γ s)) '' Ici t₀)
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      ‖deriv (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) t‖ ≤
        4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ +
          2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ :=
  Papers.arxiv_2609_02479.ae_norm_deriv_lam_smul_splittingOp_le hH1 hxBar h.1

/-- Every solution $(x, z)$ of the first-order system satisfies
`derivWithin x (Ici t₀) t + β t • splittingOp A B (lam t) (γ t) (x t) + z t = 0` at **every**
$t \in [t_0, +\infty)$ (not merely almost everywhere). -/
theorem IsFirstOrderSHDSSol.first_eq_on_Ici {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x z : ℝ → H}
    (h : IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) (hH2 : AssumptionH2 A B)
    (hH3 : AssumptionH3 t₀ α β b) :
    (∀ t ∈ Ici t₀,
      HasDerivWithinAt x (-z t - β t • splittingOp A B (lam t) (γ t) (x t)) (Ici t₀) t) ∧
      ∀ t ∈ Ici t₀, derivWithin x (Ici t₀) t + β t • splittingOp A B (lam t) (γ t) (x t) + z t =
        0 := by
  let g : ℝ → H := fun t ↦ -z t - β t • splittingOp A B (lam t) (γ t) (x t)
  have hg_ac := h.2.1.neg.sub (hH3.2.2.2.smul (isLocallyACOnIci_splittingOp hH1 hH2 h.1))
  have hrep : ∀ t ∈ Ici t₀, x t = x t₀ + ∫ s in t₀..t, g s := fun t ht ↦ by
    have hint_eq : (∫ s in t₀..t, deriv x s) = ∫ s in t₀..t, g s := by
      rcases ht.eq_or_lt with rfl | hlt
      · simp
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp h.2.2.1] with s hs hmem
        rw [uIoc_of_le hlt.le] at hmem; dsimp only [g]
        exact eq_of_sub_eq_zero (by rw [← hs hmem.1.le]; abel)
    rw [h.1.eq_add_intervalIntegral ht, hint_eq]
  obtain ⟨hd_within, hd_eq, -⟩ :=
    hasDerivWithinAt_of_eq_add_integral_continuousOn hg_ac.continuousOn hrep
  exact ⟨hd_within, fun t ht ↦ by rw [hd_eq t ht]; abel⟩

/-- Every first-order trajectory pair $(x, z)$ yields a strong global solution $x$ on
$[t_0, +\infty)$. -/
theorem IsFirstOrderSHDSSol.isStrongGlobalSol {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x z : ℝ → H}
    (h : IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) (hH2 : AssumptionH2 A B)
    (hH3 : AssumptionH3 t₀ α β b) : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x := by
  let Tx : ℝ → H := fun t ↦ splittingOp A B (lam t) (γ t) (x t)
  let g : ℝ → H := fun t ↦ -z t - β t • Tx t
  have hTx_ac : IsLocallyACOnIci t₀ Tx := isLocallyACOnIci_splittingOp hH1 hH2 h.1
  obtain ⟨_, hfirst_all⟩ := h.first_eq_on_Ici hH1 hH2 hH3
  have hd_eq_g : EqOn g (derivWithin x (Ici t₀)) (Ici t₀) := fun t ht ↦ by
    have hsub : (-z t - β t • splittingOp A B (lam t) (γ t) (x t)) - derivWithin x (Ici t₀) t =
        -(derivWithin x (Ici t₀) t + β t • splittingOp A B (lam t) (γ t) (x t) + z t) := by abel
    exact eq_of_sub_eq_zero (by rw [hsub, hfirst_all t ht, neg_zero])
  have hu₀_eq : derivWithin x (Ici t₀) t₀ = u₀ := by
    rw [← hd_eq_g le_rfl]
    change -z t₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) (x t₀) = u₀
    rw [h.2.2.2.2.2, h.2.2.2.2.1]; abel
  refine ⟨h.1, isLocallyACOnIci_congr (h.2.1.neg.sub (hH3.2.2.2.smul hTx_ac)) hd_eq_g, ?_,
    h.2.2.2.2.1, hu₀_eq⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀, h.2.1.ae_hasDerivAt,
    hH3.2.2.2.ae_hasDerivAt_smul hTx_ac, h.2.2.2.1] with t ht hz_d hβT_d hz_ode
  have hev_dg : derivWithin x (Ici t₀) =ᶠ[𝓝 t] g := by
    filter_upwards [Ici_mem_nhds ht] with s hs using (hd_eq_g hs).symm
  have hz_eq : deriv z t = α t • deriv x t + (b t - deriv β t) • Tx t :=
    eq_of_sub_eq_zero (by rw [← hz_ode]; abel)
  have hg_d : HasDerivAt g (-deriv z t - (deriv β t • Tx t + β t • deriv Tx t)) t :=
    hz_d.neg.sub hβT_d
  change deriv (derivWithin x (Ici t₀)) t + α t • derivWithin x (Ici t₀) t +
    β t • deriv Tx t + b t • Tx t = 0
  rw [hev_dg.deriv_eq, hg_d.deriv, derivWithin_of_mem_nhds (Ici_mem_nhds ht), hz_eq]; module

/-- Every strong global solution $x$ yields a canonical auxiliary trajectory
$z(t) = -\dot{x}(t) - \beta(t) T_{\lambda(t), \gamma(t)}(x(t))$ solving the first-order system. -/
theorem IsStrongGlobalSol.isFirstOrderSHDSSol {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) (hH2 : AssumptionH2 A B)
    (hH3 : AssumptionH3 t₀ α β b) :
    IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x
      (fun t ↦ -derivWithin x (Ici t₀) t - β t • splittingOp A B (lam t) (γ t) (x t)) := by
  let Tx : ℝ → H := fun t ↦ splittingOp A B (lam t) (γ t) (x t)
  let z : ℝ → H := fun t ↦ -derivWithin x (Ici t₀) t - β t • Tx t
  have hTx_ac : IsLocallyACOnIci t₀ Tx := isLocallyACOnIci_splittingOp hH1 hH2 h.1
  refine ⟨h.1, h.2.1.neg.sub (hH3.2.2.2.smul hTx_ac), ?_, ?_, h.2.2.2.1, by simp [h.2.2.2]⟩
  · filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht
    rw [← h.derivWithin_eq_deriv_of_gt ht]; abel
  · filter_upwards [ae_gt_of_restrict_Ici t₀, h.2.1.ae_hasDerivAt,
      hH3.2.2.2.ae_hasDerivAt_smul hTx_ac, h.2.2.1] with t ht hdx_d hβT_d hode
    have hz_d : HasDerivAt z
        (-deriv (derivWithin x (Ici t₀)) t - (deriv β t • Tx t + β t • deriv Tx t)) t :=
      hdx_d.neg.sub hβT_d
    have hddx_eq : deriv (derivWithin x (Ici t₀)) t =
        -(α t • derivWithin x (Ici t₀) t) - β t • deriv Tx t - b t • Tx t :=
      eq_of_sub_eq_zero (by
        change (deriv (derivWithin x (Ici t₀)) t -
          (-(α t • derivWithin x (Ici t₀) t) - β t • deriv Tx t - b t • Tx t)) = 0
        rw [← hode]; abel)
    change deriv z t - α t • deriv x t - (b t - deriv β t) • Tx t = 0
    rw [hz_d.deriv, hddx_eq, h.derivWithin_eq_deriv_of_gt ht]; module

/-- Integral representation of $z(t) = -\dot{x}(t) - \beta(t) T_{\lambda(t), \gamma(t)}(x(t))$ for
any strong global solution $x$. -/
theorem IsStrongGlobalSol.firstOrderZ_eq_integral {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ) (hH2 : AssumptionH2 A B)
    (hH3 : AssumptionH3 t₀ α β b) {t : ℝ} (ht : t ∈ Ici t₀) :
    -derivWithin x (Ici t₀) t - β t • splittingOp A B (lam t) (γ t) (x t) =
      (∫ s in t₀..t, α s • derivWithin x (Ici t₀) s) +
        (∫ s in t₀..t, (b s - deriv β s) • splittingOp A B (lam s) (γ s) (x s)) -
        u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀ := by
  have hz_fo := h.isFirstOrderSHDSSol hH1 hH2 hH3
  set z : ℝ → H := fun s ↦ -derivWithin x (Ici t₀) s - β s • splittingOp A B (lam s) (γ s) (x s)
  have hTx_ac : IsLocallyACOnIci t₀ (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) :=
    isLocallyACOnIci_splittingOp hH1 hH2 h.1
  have hi1 : IntervalIntegrable (fun s ↦ α s • derivWithin x (Ici t₀) s) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_Icc_smul_of_integrableOn_of_continuousOn (hH3.2.1 t ht)
        (h.2.1.continuousOn.mono Icc_subset_Ici_self))
  have hi2 : IntervalIntegrable
      (fun s ↦ (b s - deriv β s) • splittingOp A B (lam s) (γ s) (x s)) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_Icc_smul_of_integrableOn_of_continuousOn
        ((hH3.2.2.1 t ht).sub (hH3.2.2.2.locallyIntegrableOn_deriv ht))
        (hTx_ac.continuousOn.mono Icc_subset_Ici_self))
  have hcongr : (∫ s in t₀..t, deriv z s) = ∫ s in t₀..t, (α s • derivWithin x (Ici t₀) s +
      (b s - deriv β s) • splittingOp A B (lam s) (γ s) (x s)) := by
    rcases ht.eq_or_lt with rfl | hlt
    · simp
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hz_fo.2.2.2.1] with s hs hmem
      rw [uIoc_of_le hlt.le] at hmem; have heq0 := hs hmem.1.le
      rw [h.derivWithin_eq_deriv_of_gt hmem.1]; exact eq_of_sub_eq_zero (by rw [← heq0]; abel)
  change z t = _
  rw [hz_fo.2.1.eq_add_intervalIntegral ht,
    (hz_fo.2.2.2.2.2 : z t₀ = -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀), hcongr,
    intervalIntegral.integral_add hi1 hi2]; abel

/-- Uniqueness of the auxiliary trajectory $z$ on $[t_0, +\infty)$ for a given primal trajectory
$x$ solving the first-order system. -/
theorem IsFirstOrderSHDSSol.eqOn_z {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x z₁ z₂ : ℝ → H}
    (h₁ : IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z₁)
    (h₂ : IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z₂)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) : EqOn z₁ z₂ (Ici t₀) := fun t ht ↦ by
  have heq1 := (h₁.first_eq_on_Ici hH1 hH2 hH3).2 t ht
  have heq2 := (h₂.first_eq_on_Ici hH1 hH2 hH3).2 t ht
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero_of_eq (heq1.trans heq2.symm)]; abel)

/-- **Equivalence of the second-order Cauchy problem and the first-order $(x, z)$ formulation.**
Under `AssumptionH1Core`, `AssumptionH2`, and `AssumptionH3`, a trajectory $x$ is a strong global
solution of the second-order Cauchy problem on $[t_0, +\infty)$ with Cauchy data $(x_0, u_0)$ if
and only if there exists an auxiliary trajectory $z$ on $[t_0, +\infty)$ such that $(x, z)$ solves
the first-order splitting dynamical system. -/
theorem strongGlobalSol_iff_exists_firstOrderSHDSSol {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ α β b : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (x₀ u₀ : H) (x : ℝ → H) :
    IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x ↔
      ∃ z : ℝ → H, IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z :=
  ⟨fun h ↦ ⟨_, h.isFirstOrderSHDSSol hH1 hH2 hH3⟩, fun ⟨_, hz⟩ ↦ hz.isStrongGlobalSol hH1 hH2 hH3⟩

end CompleteHilbertEquivalence
end FirstOrderEquivalence

/-! ### 4. Global existence and uniqueness on `WithLp 2 (H × H)` and non-monotone witness -/

section ExistenceAndUniqueness

private lemma withLp_prod_ext {E F : Type*} {x y : WithLp 2 (E × F)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma norm_fst_le_of_L2 {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (W : WithLp 2 (E × F)) : ‖W.fst‖ ≤ ‖W‖ := (abs_le_of_sq_le_sq'
  (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖W.snd‖]) (norm_nonneg W)).2

private lemma norm_snd_le_of_L2 {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (W : WithLp 2 (E × F)) : ‖W.snd‖ ≤ ‖W‖ := (abs_le_of_sq_le_sq'
  (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖W.fst‖]) (norm_nonneg W)).2

private lemma norm_le_add_norm_of_L2 {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (W : WithLp 2 (E × F)) : ‖W‖ ≤ ‖W.fst‖ + ‖W.snd‖ :=
  (abs_le_of_sq_le_sq'
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [norm_nonneg W.fst, norm_nonneg W.snd])
    (add_nonneg (norm_nonneg W.fst) (norm_nonneg W.snd))).2

section HilbertCauchyLipschitz
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order Carathéodory vector field on the Euclidean Hilbert product `WithLp 2 (H × H)`:
$F(t, x, z) = \bigl(-z - \beta(t) T_{\lambda(t), \gamma(t)}(x),\,
-\alpha(t)z + (b(t) - \dot{\beta}(t) - \alpha(t)\beta(t)) T_{\lambda(t), \gamma(t)}(x)\bigr)$. -/
noncomputable def shdsVectorField (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (t : ℝ) (X : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (-X.snd - β t • splittingOp A B (lam t) (γ t) X.fst,
    -α t • X.snd + (b t - deriv β t - α t * β t) • splittingOp A B (lam t) (γ t) X.fst)

/-- Definitional unfolding of `shdsVectorField`. -/
theorem shdsVectorField_def (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (t : ℝ) (X : WithLp 2 (H × H)) : shdsVectorField A B lam γ α β b t X =
      WithLp.toLp 2 (-X.snd - β t • splittingOp A B (lam t) (γ t) X.fst,
        -α t • X.snd + (b t - deriv β t - α t * β t) • splittingOp A B (lam t) (γ t) X.fst) := rfl

/-- First coordinate of `shdsVectorField`. -/
@[simp, grind =] theorem shdsVectorField_fst (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (t : ℝ) (X : WithLp 2 (H × H)) : (shdsVectorField A B lam γ α β b t X).fst =
      -X.snd - β t • splittingOp A B (lam t) (γ t) X.fst := rfl

/-- Second coordinate of `shdsVectorField`. -/
@[simp, grind =] theorem shdsVectorField_snd (A : H → Set H) (B : H → H) (lam γ α β b : ℝ → ℝ)
    (t : ℝ) (X : WithLp 2 (H × H)) : (shdsVectorField A B lam γ α β b t X).snd =
      -α t • X.snd + (b t - deriv β t - α t * β t) • splittingOp A B (lam t) (γ t) X.fst := rfl

/-- Initial state $X_0 = (x_0, -u_0 - \beta(t_0) T_{\lambda(t_0), \gamma(t_0)}(x_0))$ in
`WithLp 2 (H × H)` corresponding to second-order Cauchy data $(x_0, u_0)$. -/
noncomputable def shdsInitialState (A : H → Set H) (B : H → H) (lam γ β : ℝ → ℝ)
    (t₀ : ℝ) (x₀ u₀ : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (x₀, -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀)

/-- Definitional unfolding of `shdsInitialState`. -/
theorem shdsInitialState_def (A : H → Set H) (B : H → H) (lam γ β : ℝ → ℝ) (t₀ : ℝ) (x₀ u₀ : H) :
    shdsInitialState A B lam γ β t₀ x₀ u₀ =
      WithLp.toLp 2 (x₀, -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀) := rfl

/-- First coordinate of `shdsInitialState`. -/
@[simp, grind =] theorem shdsInitialState_fst (A : H → Set H) (B : H → H) (lam γ β : ℝ → ℝ)
    (t₀ : ℝ) (x₀ u₀ : H) : (shdsInitialState A B lam γ β t₀ x₀ u₀).fst = x₀ := rfl

/-- Second coordinate of `shdsInitialState`. -/
@[simp, grind =] theorem shdsInitialState_snd (A : H → Set H) (B : H → H) (lam γ β : ℝ → ℝ)
    (t₀ : ℝ) (x₀ u₀ : H) : (shdsInitialState A B lam γ β t₀ x₀ u₀).snd =
      -u₀ - β t₀ • splittingOp A B (lam t₀) (γ t₀) x₀ := rfl

section CompleteHilbertWellPosedness

variable [CompleteSpace H]

/-- Equivalence between `IsFirstOrderSHDSSol` on pairs $(x, z)$ and `IsCaratheodoryGlobalSol` for
`shdsVectorField` on the Hilbert product `WithLp 2 (H × H)`. -/
theorem isFirstOrderSHDSSol_iff_isCaratheodoryGlobalSol {t₀ : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x z : ℝ → H} :
    IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z ↔
      IsCaratheodoryGlobalSol t₀ (shdsVectorField A B lam γ α β b)
        (shdsInitialState A B lam γ β t₀ x₀ u₀) (fun t ↦ WithLp.toLp 2 (x t, z t)) := by
  set X : ℝ → WithLp 2 (H × H) := fun t ↦ WithLp.toLp 2 (x t, z t)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  constructor
  · rintro ⟨hx_ac, hz_ac, heq1, heq2, hx₀, hz₀⟩
    refine ⟨(isLocallyACOnIci_prodMk hx_ac hz_ac).comp_lipschitzWith
      e.symm.toContinuousLinearMap.lipschitzWith, withLp_prod_ext hx₀ hz₀, ?_⟩
    filter_upwards [hx_ac.ae_hasDerivAt, hz_ac.ae_hasDerivAt, heq1, heq2]
      with t hx_d hz_d h1 h2
    have hdx_eq : deriv x t = -z t - β t • splittingOp A B (lam t) (γ t) (x t) :=
      eq_of_sub_eq_zero (by rw [← h1]; abel)
    have hdz_eq : deriv z t =
        -α t • z t + (b t - deriv β t - α t * β t) • splittingOp A B (lam t) (γ t) (x t) := by
      rw [eq_of_sub_eq_zero (by rw [← h2]; abel :
          deriv z t - (α t • deriv x t + (b t - deriv β t) • splittingOp A B (lam t) (γ t) (x t)) =
            0), hdx_eq]
      module
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hdx_eq ▸ hx_d).prodMk (hdz_eq ▸ hz_d))
  · rintro ⟨hX_ac, hX₀, hX_d⟩
    refine ⟨hX_ac.comp_lipschitzWith (WithLp.fstL 2 ℝ H H).lipschitzWith,
      hX_ac.comp_lipschitzWith (WithLp.sndL 2 ℝ H H).lipschitzWith, ?_, ?_,
      congrArg WithLp.fst hX₀, congrArg WithLp.snd hX₀⟩
    · filter_upwards [hX_d] with t ht
      have hdx : HasDerivAt x (-z t - β t • splittingOp A B (lam t) (γ t) (x t)) t :=
        (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t ht
      rw [hdx.deriv]; abel
    · filter_upwards [hX_d] with t ht
      have hdx : HasDerivAt x (-z t - β t • splittingOp A B (lam t) (γ t) (x t)) t :=
        (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t ht
      have hdz : HasDerivAt z (-α t • z t +
          (b t - deriv β t - α t * β t) • splittingOp A B (lam t) (γ t) (x t)) t :=
        (WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t ht
      rw [hdz.deriv, hdx.deriv]; module

/-- Pointwise state-independent Lipschitz estimate for `shdsVectorField` on `WithLp 2 (H × H)`
for every $t \in [t_0, +\infty)$ given a positive lower bound $\underline{\Lambda} > 0$ on
$\Lambda(t)$. -/
theorem norm_shdsVectorField_sub_le {ρ ν t₀ γMin γMax ΛLow : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hΛ_pos : 0 < ΛLow) (hΛ_le : ∀ t ∈ Ici t₀, ΛLow ≤ cocoercivityConst ρ ν (lam t) (γ t))
    {t : ℝ} (ht : t ∈ Ici t₀) (X Y : WithLp 2 (H × H)) :
    ‖shdsVectorField A B lam γ α β b t X - shdsVectorField A B lam γ α β b t Y‖ ≤
      (1 + |α t| + (|β t| + |b t - deriv β t - α t * β t|) / ΛLow) * ‖X - Y‖ := by
  set Hc : ℝ := b t - deriv β t - α t * β t
  set dT : H := splittingOp A B (lam t) (γ t) X.fst - splittingOp A B (lam t) (γ t) Y.fst
  have hdT_le : ‖dT‖ ≤ ΛLow⁻¹ * ‖X - Y‖ :=
    (norm_splittingOp_sub_le hH1.1 hH1.2.1 hH1.2.2.1 (hH1.lam_pos ht) (hH1.gamma_mem_Ioo ht)
      X.fst Y.fst).trans ((mul_le_mul_of_nonneg_right (inv_anti₀ hΛ_pos (hΛ_le t ht))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (norm_fst_le_of_L2 (X - Y))
      (inv_nonneg.mpr hΛ_pos.le)))
  have hfst_eq : (shdsVectorField A B lam γ α β b t X -
      shdsVectorField A B lam γ α β b t Y).fst = -(X - Y).snd - β t • dT := by
    simp only [WithLp.sub_fst, shdsVectorField_fst, WithLp.sub_snd, dT]; module
  have hsnd_eq : (shdsVectorField A B lam γ α β b t X -
      shdsVectorField A B lam γ α β b t Y).snd = -α t • (X - Y).snd + Hc • dT := by
    simp only [WithLp.sub_snd, shdsVectorField_snd, Hc, dT]; module
  have hfst_le : ‖(shdsVectorField A B lam γ α β b t X -
      shdsVectorField A B lam γ α β b t Y).fst‖ ≤ (1 + |β t| / ΛLow) * ‖X - Y‖ := by
    rw [hfst_eq, div_eq_mul_inv]; have htri := norm_sub_le (-(X - Y).snd) (β t • dT)
    rw [norm_neg, norm_smul, Real.norm_eq_abs] at htri
    linarith [norm_snd_le_of_L2 (X - Y), mul_le_mul_of_nonneg_left hdT_le (abs_nonneg (β t))]
  have hsnd_le : ‖(shdsVectorField A B lam γ α β b t X -
      shdsVectorField A B lam γ α β b t Y).snd‖ ≤ (|α t| + |Hc| / ΛLow) * ‖X - Y‖ := by
    rw [hsnd_eq, div_eq_mul_inv]; have htri := norm_add_le (-α t • (X - Y).snd) (Hc • dT)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at htri
    linarith [mul_le_mul_of_nonneg_left (norm_snd_le_of_L2 (X - Y)) (abs_nonneg (α t)),
      mul_le_mul_of_nonneg_left hdT_le (abs_nonneg Hc)]
  linarith [norm_le_add_norm_of_L2
      (shdsVectorField A B lam γ α β b t X - shdsVectorField A B lam γ α β b t Y),
    show (1 + |β t| / ΛLow) * ‖X - Y‖ + (|α t| + |Hc| / ΛLow) * ‖X - Y‖ =
      (1 + |α t| + (|β t| + |Hc|) / ΛLow) * ‖X - Y‖ by ring]

/-- Pointwise linear growth bound for `shdsVectorField` on `WithLp 2 (H × H)` anchored at any zero
$\bar{x} \in \mathrm{zer}(A + B)$. -/
theorem norm_shdsVectorField_le_growth {ρ ν t₀ γMin γMax ΛLow : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hΛ_pos : 0 < ΛLow) (hΛ_le : ∀ t ∈ Ici t₀, ΛLow ≤ cocoercivityConst ρ ν (lam t) (γ t))
    {xBar : H}
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    {t : ℝ} (ht : t ∈ Ici t₀) (X : WithLp 2 (H × H)) :
    ‖shdsVectorField A B lam γ α β b t X‖ ≤
      ((1 + |α t| + (|β t| + |b t - deriv β t - α t * β t|) / ΛLow) * (1 + ‖xBar‖)) *
        (1 + ‖X‖) := by
  let XBar : WithLp 2 (H × H) := WithLp.toLp 2 (xBar, 0)
  obtain ⟨hγ0, h2ρ⟩ := max_lt_iff.mp (hH1.gamma_mem_Ioo ht).1
  have hT_zero : splittingOp A B (lam t) (γ t) xBar = 0 :=
    (splittingOp_eq_zero_iff_mem_zeroSet hH1.1 (hH1.lam_pos ht).ne' hγ0 (by linarith) xBar).mpr
      hxBar
  have hFXBar : shdsVectorField A B lam γ α β b t XBar = 0 :=
    withLp_prod_ext
      (by rw [shdsVectorField_fst, WithLp.toLp_fst, WithLp.toLp_snd, hT_zero, smul_zero, neg_zero,
            sub_zero, WithLp.zero_fst])
      (by rw [shdsVectorField_snd, WithLp.toLp_fst, WithLp.toLp_snd, hT_zero, smul_zero, smul_zero,
            add_zero, WithLp.zero_snd])
  set L : ℝ := 1 + |α t| + (|β t| + |b t - deriv β t - α t * β t|) / ΛLow
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hlip := norm_shdsVectorField_sub_le (α := α) (β := β) (b := b) hH1 hΛ_pos hΛ_le ht X XBar
  rw [hFXBar, sub_zero] at hlip
  have h1 : ‖X - XBar‖ ≤ ‖X‖ + ‖xBar‖ :=
    WithLp.norm_toLp_fst 2 H H xBar ▸ norm_sub_le X XBar
  have htri : ‖X - XBar‖ ≤ (1 + ‖xBar‖) * (1 + ‖X‖) := by
    nlinarith [norm_nonneg X, norm_nonneg xBar]
  linarith [mul_le_mul_of_nonneg_left htri hL_nn,
    show L * ((1 + ‖xBar‖) * (1 + ‖X‖)) = (L * (1 + ‖xBar‖)) * (1 + ‖X‖) by ring]

private lemma integrableOn_shdsAuxCoeff {t₀ T : ℝ} {α β b : ℝ → ℝ}
    (hH3 : AssumptionH3 t₀ α β b) (hT : t₀ ≤ T) :
    IntegrableOn (fun t ↦ b t - deriv β t - α t * β t) (Icc t₀ T) volume :=
  ((hH3.2.2.1 T hT).sub (hH3.2.2.2.locallyIntegrableOn_deriv hT)).sub
    (integrableOn_Icc_smul_of_integrableOn_of_continuousOn (hH3.2.1 T hT)
      (hH3.2.2.2.continuousOn.mono Icc_subset_Ici_self))

/-- **Global existence and uniqueness for the first-order splitting system.**
Under `AssumptionH1Core`, `AssumptionH2`, and `AssumptionH3`, for every $(x_0, u_0) \in H \times H$
there exists a global solution pair $(x, z)$ of the first-order system on $[t_0, +\infty)$, unique
up to equality on $[t_0, +\infty)$. -/
theorem existsUnique_firstOrderSHDSSol {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (x₀ u₀ : H) :
    ∃ x z : ℝ → H,
      IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ x z ∧
        ∀ y w : ℝ → H, IsFirstOrderSHDSSol t₀ A B lam γ α β b x₀ u₀ y w →
          EqOn y x (Ici t₀) ∧ EqOn w z (Ici t₀) := by
  obtain ⟨ΛLow, hΛ_pos, hΛ_le⟩ := hH1.2.2.2.2.2.2.2.2
  let F := shdsVectorField A B lam γ α β b
  let X₀ := shdsInitialState A B lam γ β t₀ x₀ u₀
  let L : ℝ → ℝ := fun t ↦ 1 + |α t| + (|β t| + |b t - deriv β t - α t * β t|) / ΛLow
  have hL_int : ∀ T ≥ t₀, IntegrableOn L (Icc t₀ T) volume := fun T hT ↦
    ((continuousOn_const.integrableOn_Icc.add (hH3.2.1 T hT).norm).add
      (((hH3.2.2.2.continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc.norm.add
        (integrableOn_shdsAuxCoeff hH3 hT).norm).div_const ΛLow))
  have hF_lip : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ X Y : WithLp 2 (H × H),
      ‖F t X - F t Y‖ ≤ L t * ‖X - Y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht X Y
    exact norm_shdsVectorField_sub_le hH1 hΛ_pos hΛ_le ht X Y
  have hF_loc : ∀ X : WithLp 2 (H × H), ∀ T ≥ t₀,
      IntegrableOn (fun t ↦ F t X) (Icc t₀ T) volume := fun X T hT ↦ by
    have hTx_cont : ContinuousOn (fun t ↦ splittingOp A B (lam t) (γ t) X.fst) (Icc t₀ T) :=
      (isLocallyACOnIci_splittingOp hH1 hH2
        (isLocallyACOnIci_of_contDiffOn contDiffOn_const)).continuousOn.mono Icc_subset_Ici_self
    have hfst_int : IntegrableOn
        (fun t ↦ -X.snd - β t • splittingOp A B (lam t) (γ t) X.fst) (Icc t₀ T) volume :=
      (continuousOn_const.sub
        ((hH3.2.2.2.continuousOn.mono Icc_subset_Ici_self).smul hTx_cont)).integrableOn_Icc
    have hsnd_int : IntegrableOn
        (fun t ↦ -α t • X.snd +
          (b t - deriv β t - α t * β t) • splittingOp A B (lam t) (γ t) X.fst)
        (Icc t₀ T) volume :=
      ((integrableOn_Icc_smul_of_integrableOn_of_continuousOn (hH3.2.1 T hT).neg
        continuousOn_const).add (integrableOn_Icc_smul_of_integrableOn_of_continuousOn
          (integrableOn_shdsAuxCoeff hH3 hT) hTx_cont)).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.integrable_comp
      (hfst_int.prodMk hsnd_int)
  obtain ⟨X, hX_sol, hX_uniq⟩ :=
    existsUnique_caratheodoryGlobalSol_of_lipschitz hL_int hF_lip hF_loc X₀
  refine ⟨fun t ↦ (X t).fst, fun t ↦ (X t).snd,
    isFirstOrderSHDSSol_iff_isCaratheodoryGlobalSol.mpr hX_sol, fun y w hyw ↦ ?_⟩
  have hYw_eq := hX_uniq (fun t ↦ WithLp.toLp 2 (y t, w t))
    (isFirstOrderSHDSSol_iff_isCaratheodoryGlobalSol.mp hyw)
  exact ⟨fun t ht ↦ congrArg WithLp.fst (hYw_eq ht), fun t ht ↦ congrArg WithLp.snd (hYw_eq ht)⟩

/-- **Global existence and uniqueness of a strong global solution (with two-sided $C^1$ regularity
at $t_0$).** Under `AssumptionH1Core`, `AssumptionH2`, and `AssumptionH3`, for any Cauchy data
$(x_0, u_0) \in H \times H$, there exists a global trajectory $x : \mathbb{R} \to H$ that is a
strong global solution on $[t_0, +\infty)$, is two-sidedly differentiable on $[t_0, +\infty)$ with
`IsLocallyACOnIci t₀ (deriv x)` and `deriv x t₀ = u₀`, and is unique on $[t_0, +\infty)$. -/
theorem existsUnique_strongGlobalSol_with_deriv {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (x₀ u₀ : H) :
    ∃ x : ℝ → H,
      IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x ∧ (∀ t ∈ Ici t₀, HasDerivAt x (deriv x t) t) ∧
        IsLocallyACOnIci t₀ (deriv x) ∧ deriv x t₀ = u₀ ∧
        ∀ y : ℝ → H, IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ y → EqOn y x (Ici t₀) := by
  obtain ⟨x_raw, _, hfo_raw, huniq_fo⟩ := existsUnique_firstOrderSHDSSol hH1 hH2 hH3 x₀ u₀
  have hsol_raw : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x_raw :=
    hfo_raw.isStrongGlobalSol hH1 hH2 hH3
  let v_ext : ℝ → H := fun s ↦ derivWithin x_raw (Ici t₀) (max s t₀)
  have hv_ext_cont : Continuous v_ext :=
    hsol_raw.2.1.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s t₀
  let x : ℝ → H := fun t ↦ x₀ + ∫ s in t₀..t, v_ext s
  have hx_deriv_all : ∀ t : ℝ, HasDerivAt x (v_ext t) t := fun t ↦
    (hv_ext_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x₀
  have hEq_raw : EqOn x_raw x (Ici t₀) := fun t ht ↦ by
    have hint_eq : (∫ s in t₀..t, deriv x_raw s) = ∫ s in t₀..t, v_ext s := by
      rcases ht.eq_or_lt with rfl | hlt
      · simp
      · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hlt.le] at hs; dsimp only [v_ext]
        rw [max_eq_left hs.1.le, hsol_raw.derivWithin_eq_deriv_of_gt hs.1]
    rw [hsol_raw.1.eq_add_intervalIntegral ht, hsol_raw.2.2.2.1, hint_eq]
  have hderiv_eq : EqOn (derivWithin x_raw (Ici t₀)) (deriv x) (Ici t₀) := fun t ht ↦ by
    rw [(hx_deriv_all t).deriv]; simp [v_ext, max_eq_left ht]
  refine ⟨x, hsol_raw.congr hEq_raw, fun t _ ↦ (hx_deriv_all t).deriv ▸ hx_deriv_all t,
    isLocallyACOnIci_congr hsol_raw.2.1 hderiv_eq, (hderiv_eq le_rfl).symm.trans hsol_raw.2.2.2.2,
    fun y hy t ht ↦ ((huniq_fo y _ (hy.isFirstOrderSHDSSol hH1 hH2 hH3)).1 ht).trans (hEq_raw ht)⟩

/-- **Global existence and uniqueness of strong global solutions.** Under `AssumptionH1Core`,
`AssumptionH2`, and `AssumptionH3`, for any $(x_0, u_0) \in H \times H$, there exists a strong
global solution $x$ on $[t_0, +\infty)$, unique up to equality on $[t_0, +\infty)$. -/
theorem existsUnique_strongGlobalSol {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (x₀ u₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ y → EqOn y x (Ici t₀) := by
  obtain ⟨x, hx, -, -, -, huniq⟩ := existsUnique_strongGlobalSol_with_deriv hH1 hH2 hH3 x₀ u₀
  exact ⟨x, hx, huniq⟩

/-- Specialization of global existence and uniqueness to `AssumptionH1Full` with `auxAlpha`,
`auxBeta`, and `auxB`. -/
theorem existsUnique_strongGlobalSol_of_assumptionH1Full {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B)
    (hsign : ∀ t ∈ Ici t₀, 0 < auxAlpha δ (auxGamma θ φ ψ) t ∧
      0 ≤ auxB lam θ δ (auxGamma θ φ ψ) t ∧ 0 < auxBeta lam θ (auxGamma θ φ ψ) t) (x₀ u₀ : H) :
    let Γ := auxGamma θ φ ψ
    ∃ x : ℝ → H,
      IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ Γ) (auxBeta lam θ Γ) (auxB lam θ δ Γ) x₀ u₀ x ∧
        ∀ y : ℝ → H,
          IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ Γ) (auxBeta lam θ Γ) (auxB lam θ δ Γ)
            x₀ u₀ y → EqOn y x (Ici t₀) :=
  existsUnique_strongGlobalSol hH1.core hH2 (assumptionH3_auxCoeffs_of_pos hH1 hsign) x₀ u₀
end CompleteHilbertWellPosedness
end HilbertCauchyLipschitz

section NonMonotoneInfiniteDimensionalWitness

private abbrev SpiralL2Space : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin 2) × lp (fun _ : ℕ ↦ ℝ) 2)

private noncomputable def spiralL2Map (a b c : ℝ) (x : SpiralL2Space) : SpiralL2Space :=
  WithLp.toLp 2 (MonotoneOperator.planarSpiralOp a b x.fst, c • x.snd)

private lemma spiralL2Map_comp_inv (x : SpiralL2Space) :
    spiralL2Map (-1 / 5) (-2 / 5) 1 (spiralL2Map (-1) 2 1 x) = x ∧
      spiralL2Map (-1) 2 1 (spiralL2Map (-1 / 5) (-2 / 5) 1 x) = x := by
  have hp1 : MonotoneOperator.planarSpiralOp (-1 / 5) (-2 / 5)
      (MonotoneOperator.planarSpiralOp (-1) 2 x.fst) = x.fst := by
    ext i; fin_cases i
    · change (-1 / 5) * ((-1) * x.fst 0 - 2 * x.fst 1) -
        (-2 / 5) * (2 * x.fst 0 + (-1) * x.fst 1) = x.fst 0; ring
    · change (-2 / 5) * ((-1) * x.fst 0 - 2 * x.fst 1) +
        (-1 / 5) * (2 * x.fst 0 + (-1) * x.fst 1) = x.fst 1; ring
  have hp2 : MonotoneOperator.planarSpiralOp (-1) 2
      (MonotoneOperator.planarSpiralOp (-1 / 5) (-2 / 5) x.fst) = x.fst := by
    ext i; fin_cases i
    · change (-1) * ((-1 / 5) * x.fst 0 - (-2 / 5) * x.fst 1) -
        2 * ((-2 / 5) * x.fst 0 + (-1 / 5) * x.fst 1) = x.fst 0; ring
    · change 2 * ((-1 / 5) * x.fst 0 - (-2 / 5) * x.fst 1) +
        (-1) * ((-2 / 5) * x.fst 0 + (-1 / 5) * x.fst 1) = x.fst 1; ring
  exact ⟨withLp_prod_ext hp1 (by simp [spiralL2Map]), withLp_prod_ext hp2 (by simp [spiralL2Map])⟩

private lemma not_finiteDimensional_spiralL2Space : ¬ FiniteDimensional ℝ SpiralL2Space := by
  intro _
  let inr : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] SpiralL2Space :=
    { toFun := fun v ↦ WithLp.toLp 2 (0, v)
      map_add' := fun _ _ ↦ withLp_prod_ext (by simp) rfl
      map_smul' := fun _ _ ↦ withLp_prod_ext (by simp) rfl }
  have _ : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    FiniteDimensional.of_injective inr fun _ _ huv ↦ congrArg WithLp.snd huv
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have _ : Finite ℕ :=
    Module.Finite.finite_basis (Module.Basis.span b.orthonormal.linearIndependent)
  exact _root_.not_finite ℕ

/-- **Infinite-dimensional non-monotone comonotone joint witness.** On the infinite-dimensional
real Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin 2) × lp (fun _ : ℕ ↦ ℝ) 2)`, there exist a
maximally $(-1/5)$-comonotone yet non-monotone operator $A$, $1$-cocoercive $B = \mathrm{id}$, and
$C^1$ parameters $(\lambda, \gamma, \delta, \theta, \phi, \psi)$ jointly satisfying
`AssumptionH1Full`, `AssumptionH2`, and `AssumptionH3` (via `auxAlpha`, `auxBeta`, `auxB`) so that
every $(x_0, u_0)$ admits a unique strong global solution. -/
theorem exists_infiniteDimensional_nonmonotone_shds_witness :
    let H := WithLp 2 (EuclideanSpace ℝ (Fin 2) × lp (fun _ : ℕ ↦ ℝ) 2)
    ¬ FiniteDimensional ℝ H ∧
      ∃ (A : H → Set H) (B : H → H) (lam γ δ θ φ ψ : ℝ → ℝ),
        IsMaximalRhoComonotone (-1 / 5) A ∧ ¬ MonotoneOperator.IsSetMonotone A ∧
        AssumptionH1Full (-1 / 5) 1 1 1 1 A B lam γ δ θ φ ψ ∧ AssumptionH2 A B ∧
        AssumptionH3 1 (auxAlpha δ (auxGamma θ φ ψ)) (auxBeta lam θ (auxGamma θ φ ψ))
          (auxB lam θ δ (auxGamma θ φ ψ)) ∧
        ∀ x₀ u₀ : H, ∃ x : ℝ → H,
          IsStrongGlobalSol 1 A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
            (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x ∧
            ∀ y : ℝ → H,
              IsStrongGlobalSol 1 A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
                (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ y →
                EqOn y x (Ici 1) := by
  dsimp only; refine ⟨not_finiteDimensional_spiralL2Space, ?_⟩
  let A : SpiralL2Space → Set SpiralL2Space := MonotoneOperator.ofFun (spiralL2Map (-1) 2 1)
  let B : SpiralL2Space → SpiralL2Space := id
  let lam : ℝ → ℝ := fun _ ↦ 1; let γ : ℝ → ℝ := fun _ ↦ 1
  let δ : ℝ → ℝ := fun _ ↦ 1; let θ : ℝ → ℝ := fun _ ↦ 1 / 2
  let φ : ℝ → ℝ := fun _ ↦ 0; let ψ : ℝ → ℝ := fun _ ↦ 0
  have hA_max : IsMaximalRhoComonotone (-1 / 5) A := by
    rw [isMaximalRhoComonotone_iff_isMaximalMonotone_opInv_sub]
    have hopInv : MonotoneOperator.opInv A =
        MonotoneOperator.ofFun (spiralL2Map (-1 / 5) (-2 / 5) 1) := by
      funext u; ext x
      simp only [A, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff]
      exact ⟨fun hxu ↦ hxu ▸ (spiralL2Map_comp_inv x).1.symm,
        fun hux ↦ hux ▸ (spiralL2Map_comp_inv u).2.symm⟩
    have hshift : MonotoneOperator.opAdd
        (MonotoneOperator.ofFun (spiralL2Map (-1 / 5) (-2 / 5) 1))
        (MonotoneOperator.ofFun fun u : SpiralL2Space ↦ -((-1 / 5 : ℝ) • u)) =
        MonotoneOperator.ofFun (spiralL2Map 0 (-2 / 5) (6 / 5)) := by
      rw [MonotoneOperator.opAdd_ofFun]; congr 1; funext u; refine withLp_prod_ext ?_ ?_
      · rw [WithLp.add_fst, WithLp.neg_fst, WithLp.smul_fst]
        ext i; (fin_cases i <;> simp [spiralL2Map]); ring
      · rw [WithLp.add_snd, WithLp.neg_snd, WithLp.smul_snd]
        simp only [spiralL2Map, WithLp.toLp_snd]; module
    rw [hopInv, hshift]
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) (lp (fun _ : ℕ ↦ ℝ) 2)
    have hcont : Continuous (spiralL2Map 0 (-2 / 5) (6 / 5)) :=
      e.symm.continuous.comp
        (((MonotoneOperator.lipschitzWith_planarSpiralOp 0 (-2 / 5)).continuous.comp
          (WithLp.fstL 2 ℝ _ _).continuous).prodMk
          (((WithLp.sndL 2 ℝ _ _).continuous).const_smul (6 / 5 : ℝ)))
    refine MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_) hcont
    have hsub_map : spiralL2Map 0 (-2 / 5) (6 / 5) x - spiralL2Map 0 (-2 / 5) (6 / 5) y =
        spiralL2Map 0 (-2 / 5) (6 / 5) (x - y) :=
      withLp_prod_ext (MonotoneOperator.planarSpiralOp_sub 0 (-2 / 5) x.fst y.fst).symm
        (by change (6 / 5 : ℝ) • x.snd - (6 / 5 : ℝ) • y.snd = (6 / 5 : ℝ) • (x - y).snd
            rw [WithLp.sub_snd, smul_sub])
    rw [hsub_map, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, spiralL2Map,
      MonotoneOperator.inner_planarSpiralOp_self, zero_mul, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hA_not_mono : ¬ MonotoneOperator.IsSetMonotone A := fun hmono ↦ by
    apply isMaximalRhoComonotone_planarSpiralOp_witness.2
    rw [MonotoneOperator.isSetMonotone_iff]; intro x y u v hu hv
    rw [MonotoneOperator.mem_ofFun_iff] at hu hv; subst hu hv
    have hin := hmono (x := WithLp.toLp 2 (x, 0)) (y := WithLp.toLp 2 (y, 0))
      (MonotoneOperator.mem_ofFun_iff.mpr rfl) (MonotoneOperator.mem_ofFun_iff.mpr rfl)
    rw [WithLp.prod_inner_apply] at hin; simpa [spiralL2Map] using hin
  have hH1_core : AssumptionH1Core (-1 / 5) 1 1 1 1 A B lam γ :=
    ⟨hA_max, zero_lt_one, fun _ _ ↦ by simp [B], contDiffOn_const, contDiffOn_const, by norm_num,
      by norm_num, fun _ _ ↦ ⟨zero_lt_one, le_rfl, le_rfl⟩, 11 / 16, by norm_num, fun _ _ ↦ by
        simp only [cocoercivityConst_def, omegaConst_def, lam, γ]; norm_num⟩
  have hH1_full : AssumptionH1Full (-1 / 5) 1 1 1 1 A B lam γ δ θ φ ψ :=
    ⟨hH1_core, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      fun _ _ ↦ ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, le_rfl, le_rfl, by simp [φ, ψ]⟩⟩
  have hH2 : AssumptionH2 A B := by
    refine ⟨0, 0, ?_, 0, rfl, by simp⟩; rw [MonotoneOperator.mem_ofFun_iff]
    refine withLp_prod_ext ?_ (by simp [spiralL2Map])
    ext i; fin_cases i <;> simp [spiralL2Map]
  have hΓ_zero : auxGamma θ φ ψ = fun _ ↦ 0 := by funext t; simp [φ, ψ]
  have hsign : ∀ t ∈ Ici (1 : ℝ), 0 < auxAlpha δ (auxGamma θ φ ψ) t ∧
      0 ≤ auxB lam θ δ (auxGamma θ φ ψ) t ∧ 0 < auxBeta lam θ (auxGamma θ φ ψ) t := fun t _ ↦ by
    rw [hΓ_zero]
    have hd_δ : deriv δ t = 0 := deriv_const t (1 : ℝ)
    have hd_0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := deriv_const t (0 : ℝ)
    have hd_lt : deriv (fun s ↦ lam s * θ s) t = 0 := by simp [lam, θ]
    simp only [auxAlpha_apply, auxB_apply, auxBeta_apply, hd_δ, hd_0, hd_lt, δ, lam, θ]; norm_num
  exact ⟨A, B, lam, γ, δ, θ, φ, ψ, hA_max, hA_not_mono, hH1_full, hH2,
    assumptionH3_auxCoeffs_of_pos hH1_full hsign,
    fun x₀ u₀ ↦ existsUnique_strongGlobalSol_of_assumptionH1Full hH1_full hH2 hsign x₀ u₀⟩
end NonMonotoneInfiniteDimensionalWitness
end ExistenceAndUniqueness
end Papers.arxiv_2609_02479
