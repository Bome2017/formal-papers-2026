module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs
public import Papers.arxiv_2609_19679.GartnerEllisBridge
public import Papers.arxiv_2609_19679.ViscosityHomogenization
public import Papers.arxiv_2609_19679.ViscosityInfSup

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variational Eigenvalue Formula and Gärtner–Ellis LDP for Entropy Production

Formalization of Section 4.3 (Part 2) of *Contact Large Deviations of
Stochastic Vector Bundles* (`arXiv:2609.19679v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Variational characterization of `μ(q)` (Proposition 4.16)**: `convexOn_tiltedHJBOperator`,
  `mu_le_sSup_tiltedHJBOperator_of_extremum`, `sInf_sSup_tiltedHJBOperator_eq` (full viscosity
  existence + inf-sup on `PerC1` and `BoundedC1`), `sInf_sSup_tiltedHJBOperator_eq_classical`,
  `vanishing_discount_error_bound`, `tendsto_vanishing_discount_tiltedHJBOperator` (full viscosity
  existence + vanishing-discount limit), `tendsto_vanishing_discount_tiltedHJBOperator_classical`,
  `tendsto_vanishing_discount_tiltedHJBOperator_periodic`, `tiltedHJBOperator_zero_A_and_tendsto`.
- **Gärtner–Ellis LDP (Theorem 4.18)**:
  `hoelder_tiltedPathWeight_le`, `convexOn_scgf_from_tiltedPathWeights`,
  `convexOn_scgf_iterated_limit`, `chernoff_tightness_bound_entropyProd`,
  `isExponentiallyTight_of_bounded_entropyProd`,
  `isExponentiallyTight_of_subgaussian_entropyProd`, `hasLDP_entropyProd_of_scgf`,
  `hasLDP_entropyProd_const`.

## Source correspondence

- `CLDT-theory-2026-09-14-ver-2.4.tex` (`arXiv:2609.19679v1`), Section 4.3:
  - Proposition 4.16: `sInf_sSup_tiltedHJBOperator_eq`,
    `tendsto_vanishing_discount_tiltedHJBOperator`, `convexOn_tiltedHJBOperator`,
    `mu_le_sSup_tiltedHJBOperator_of_extremum`, `sInf_sSup_tiltedHJBOperator_eq_classical`,
    `vanishing_discount_error_bound`, `tendsto_vanishing_discount_tiltedHJBOperator_classical`,
    `tendsto_vanishing_discount_tiltedHJBOperator_periodic`,
    `tiltedHJBOperator_zero_A_and_tendsto`.
  - Theorem 4.18:
    `hoelder_tiltedPathWeight_le`, `convexOn_scgf_from_tiltedPathWeights`,
    `convexOn_scgf_iterated_limit`, `chernoff_tightness_bound_entropyProd`,
    `isExponentiallyTight_of_bounded_entropyProd`,
    `isExponentiallyTight_of_subgaussian_entropyProd`, `hasLDP_entropyProd_of_scgf`,
    `hasLDP_entropyProd_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix Interval ProbabilityTheory

/-! ### Variational characterization of `μ(q)` -/

section VariationalCharacterization

private lemma isUnitPeriodic_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : EuclideanSpace ℝ ι → ℝ} (hW : IsUnitPeriodic W) :
    IsUnitPeriodic (gradient W) := isUnitPeriodic_iff.mpr fun y i ↦ by
  have hfun : (fun z ↦ W (z + EuclideanSpace.single i 1)) = W :=
    funext fun z ↦ isUnitPeriodic_iff.mp hW z i
  have hfd : fderiv ℝ W (y + EuclideanSpace.single i 1) = fderiv ℝ W y := by
    rw [← fderiv_comp_add_right (𝕜 := ℝ) (EuclideanSpace.single i 1) (f := W) (x := y), hfun]
  rw [gradient, gradient, hfd]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any fixed `W` whose tilted HJB operator is bounded above in `y`,
`q ↦ sup_y H_q[W](y)` is convex on `ℝ` (Proposition 4.16, Theorem 4.18). -/
theorem convexOn_tiltedHJBOperator (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (W : EuclideanSpace ℝ ι → ℝ)
    (hbdd : ∀ q : ℝ, BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) :
    ConvexOn ℝ Set.univ (fun q : ℝ ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have haff : tiltedHJBOperator γ₀ ρ₀ ρ v A (a * q₁ + b * q₂) W y =
      a * tiltedHJBOperator γ₀ ρ₀ ρ v A q₁ W y + b * tiltedHJBOperator γ₀ ρ₀ ρ v A q₂ W y := by
    simp only [tiltedHJBOperator_apply, statTiltedPotential_apply]
    calc _ + (a * q₁ + b * q₂) * entropyProdRate ρ v A y
        = (a + b) * (statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, gradient W y⟫_ℝ +
            (1 / 2 : ℝ) * ⟪gradient W y, (A y).toEuclideanLin (gradient W y)⟫_ℝ) +
          (a * q₁ + b * q₂) * entropyProdRate ρ v A y := by rw [hab, one_mul]
      _ = _ := by ring
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd q₁) ⟨y, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd q₂) ⟨y, rfl⟩) hb)

/-- At any local maximum or local minimum `y*` of `W - W_q`, `∇W(y*) = ∇W_q(y*)`, so
`H_q[W](y*) = H_q[W_q](y*) = μ` (Proposition 4.16). -/
theorem mu_le_sSup_tiltedHJBOperator_of_extremum {γ₀ ρ₀ : ℝ} {ρ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {q μ : ℝ} {W W_q : EuclideanSpace ℝ ι → ℝ} {yStar : EuclideanSpace ℝ ι}
    (hW : DifferentiableAt ℝ W yStar) (hWq : DifferentiableAt ℝ W_q yStar)
    (hExt : IsLocalMax (fun y ↦ W y - W_q y) yStar ∨ IsLocalMin (fun y ↦ W y - W_q y) yStar)
    (heig : tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q yStar = μ) :
    tiltedHJBOperator γ₀ ρ₀ ρ v A q W yStar = μ ∧
      μ ≤ tiltedHJBOperator γ₀ ρ₀ ρ v A q W yStar ∧
      (BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W)) →
        μ ≤ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) := by
  have hfd0 : fderiv ℝ (fun y ↦ W y - W_q y) yStar = 0 :=
    hExt.elim (fun h ↦ h.fderiv_eq_zero) (fun h ↦ h.fderiv_eq_zero)
  have hgrad_eq : gradient W yStar = gradient W_q yStar := by
    rw [gradient, gradient]
    congr 1
    exact sub_eq_zero.mp ((fderiv_sub hW hWq).symm.trans hfd0)
  have heq : tiltedHJBOperator γ₀ ρ₀ ρ v A q W yStar = μ := by
    rw [tiltedHJBOperator_apply, hgrad_eq, ← tiltedHJBOperator_apply, heig]
  exact ⟨heq, heq.ge, fun hbdd ↦ heq ▸ le_csSup hbdd ⟨yStar, rfl⟩⟩

private lemma continuous_and_periodic_tiltedHJBOperator {γ₀ ρ₀ : ℝ}
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hρ₀ : 0 < ρ₀) (hρ_c1 : ContDiff ℝ 1 ρ)
    (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ) (hv_c1 : ContDiff ℝ 1 v)
    (hv_per : IsUnitPeriodic v) (hA_cont : Continuous A) (hA_per : IsUnitPeriodic A)
    (q : ℝ) {W : EuclideanSpace ℝ ι → ℝ} (hW_mem : W ∈ PerC1 ι) :
    Continuous (tiltedHJBOperator γ₀ ρ₀ ρ v A q W) ∧
      IsUnitPeriodic (tiltedHJBOperator γ₀ ρ₀ ρ v A q W) := by
  obtain ⟨hW_c1, hW_per⟩ := mem_PerC1_iff.mp hW_mem
  have hlog_c1 : ContDiff ℝ 1 (fun z ↦ Real.log (ρ z)) :=
    ContDiff.log hρ_c1 fun z ↦ (hρ_pos z).ne'
  have hgrad_log : Continuous (logDensityGrad ρ) := by
    rw [show logDensityGrad ρ = fun z ↦ gradient (fun u ↦ Real.log (ρ u)) z from
      funext fun z ↦ logDensityGrad_apply ρ z]
    exact hlog_c1.continuous_gradient one_ne_zero
  have hgrad_W : Continuous (gradient W) := hW_c1.continuous_gradient one_ne_zero
  have hdiv_cont : Continuous (spatialDivergence v) := by
    have hfd := hv_c1.continuous_fderiv one_ne_zero
    rw [show spatialDivergence v =
        fun y ↦ ∑ i : ι, fderiv ℝ v y (EuclideanSpace.single i 1) i from
      funext fun y ↦ spatialDivergence_def v y]
    exact continuous_finsetSum _ fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).continuous.comp (hfd.clm_apply continuous_const)
  have hA_clm : Continuous (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) :=
    Matrix.continuous_toEuclideanCLM.comp hA_cont
  have he_cont : Continuous (entropyProdRate ρ v A) := by
    have he_eq : entropyProdRate ρ v A = fun y ↦ (1 / 2 : ℝ) * ⟪logDensityGrad ρ y,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (logDensityGrad ρ y)⟫_ℝ + spatialDivergence v y :=
      funext fun y ↦ by rw [entropyProdRate_def, Matrix.toEuclideanCLM_apply]; ring
    rw [he_eq]
    exact (continuous_const.mul (hgrad_log.inner (hA_clm.clm_apply hgrad_log))).add hdiv_cont
  have hH0_cont : Continuous (statZeroOrderPotential γ₀ ρ₀ ρ) := by
    rw [show statZeroOrderPotential γ₀ ρ₀ ρ = fun y ↦ γ₀ * Real.log (ρ y / ρ₀) from
      funext fun y ↦ statZeroOrderPotential_apply γ₀ ρ₀ ρ y]
    exact continuous_const.mul
      ((hρ_c1.continuous.div_const ρ₀).log fun z ↦ (div_pos (hρ_pos z) hρ₀).ne')
  have hcont : Continuous (tiltedHJBOperator γ₀ ρ₀ ρ v A q W) := by
    have h_eq : tiltedHJBOperator γ₀ ρ₀ ρ v A q W = fun y ↦
        statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, gradient W y⟫_ℝ +
          (1 / 2 : ℝ) * ⟪gradient W y, Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (gradient W y)⟫_ℝ +
          q * entropyProdRate ρ v A y :=
      funext fun y ↦ by
        rw [tiltedHJBOperator_apply, statTiltedPotential_apply, Matrix.toEuclideanCLM_apply]
    rw [h_eq]
    exact ((hH0_cont.add (hv_c1.continuous.inner hgrad_W)).add
      (continuous_const.mul (hgrad_W.inner (hA_clm.clm_apply hgrad_W)))).add
      (continuous_const.mul he_cont)
  have hper_g : IsUnitPeriodic (logDensityGrad ρ) := by
    have hg : IsUnitPeriodic (fun z ↦ Real.log (ρ z)) :=
      isUnitPeriodic_iff.mpr fun y i ↦ by simp [isUnitPeriodic_iff.mp hρ_per y i]
    rw [show logDensityGrad ρ = gradient (fun z ↦ Real.log (ρ z)) from
      funext fun z ↦ logDensityGrad_apply ρ z]
    exact isUnitPeriodic_gradient hg
  have hper_div : IsUnitPeriodic (spatialDivergence v) := isUnitPeriodic_iff.mpr fun y i ↦ by
    have hfun : (fun z ↦ v (z + EuclideanSpace.single i 1)) = v :=
      funext fun z ↦ isUnitPeriodic_iff.mp hv_per z i
    have hfd : fderiv ℝ v (y + EuclideanSpace.single i 1) = fderiv ℝ v y := by
      rw [← fderiv_comp_add_right (𝕜 := ℝ) (EuclideanSpace.single i 1) (f := v) (x := y), hfun]
    simp only [spatialDivergence_def, hfd]
  have hper_e : IsUnitPeriodic (entropyProdRate ρ v A) := isUnitPeriodic_iff.mpr fun y i ↦ by
    simp only [entropyProdRate_def, isUnitPeriodic_iff.mp hper_g y i,
      isUnitPeriodic_iff.mp hA_per y i, isUnitPeriodic_iff.mp hper_div y i]
  have hper_W : IsUnitPeriodic (gradient W) := isUnitPeriodic_gradient hW_per
  have hper_op : IsUnitPeriodic (tiltedHJBOperator γ₀ ρ₀ ρ v A q W) :=
    isUnitPeriodic_iff.mpr fun y i ↦ by
      simp only [tiltedHJBOperator_apply, statTiltedPotential_apply, statZeroOrderPotential_apply,
        isUnitPeriodic_iff.mp hρ_per y i, isUnitPeriodic_iff.mp hv_per y i,
        isUnitPeriodic_iff.mp hper_W y i, isUnitPeriodic_iff.mp hA_per y i,
        isUnitPeriodic_iff.mp hper_e y i]
  exact ⟨hcont, hper_op⟩

/-- Classical `C¹` torus specialization of the Donsker–Varadhan variational formula
(Proposition 4.16): when a classical `W_q ∈ PerC1 ι` solves `H_q[W_q] = μ`,
`inf_W sup_y H_q[W](y) = μ` is attained at `W_q`. -/
theorem sInf_sSup_tiltedHJBOperator_eq_classical {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c1 : ContDiff ℝ 1 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c1 : ContDiff ℝ 1 v) (hv_per : IsUnitPeriodic v)
    (hA_cont : Continuous A) (hA_per : IsUnitPeriodic A)
    {q μ : ℝ} {W_q : EuclideanSpace ℝ ι → ℝ} (hWq_mem : W_q ∈ PerC1 ι)
    (heig : ∀ y, tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q y = μ) :
    W_q ∈ PerC1 ι ∧
      sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q)) = μ ∧
      sInf ((fun W ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) '' PerC1 ι) = μ := by
  obtain ⟨hWq_c1, hWq_per⟩ := mem_PerC1_iff.mp hWq_mem
  have hsup_Wq : sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q)) = μ := by
    have hrange : Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q) = {μ} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff, heig, exists_const, eq_comm]
    rw [hrange, csSup_singleton]
  have hle : ∀ W ∈ PerC1 ι, μ ≤ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W)) := by
    intro W hW
    obtain ⟨hW_c1, hW_per⟩ := mem_PerC1_iff.mp hW
    obtain ⟨hcont_W, hper_W⟩ := continuous_and_periodic_tiltedHJBOperator
      hρ₀ hρ_c1 hρ_pos hρ_per hv_c1 hv_per hA_cont hA_per q hW
    have hbdd : BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W)) :=
      (periodic_exists_isMaxOn_isMinOn hcont_W hper_W).2.2.1
    have hdiff_sub : Continuous (fun y ↦ W y - W_q y) := hW_c1.continuous.sub hWq_c1.continuous
    have hper_sub : IsUnitPeriodic (fun y ↦ W y - W_q y) :=
      isUnitPeriodic_iff.mpr fun y i ↦ by
        simp only [(isUnitPeriodic_iff.mp hW_per) y i, (isUnitPeriodic_iff.mp hWq_per) y i]
    obtain ⟨⟨yStar, hyStar⟩, _, _, _⟩ := periodic_exists_isMaxOn_isMinOn hdiff_sub hper_sub
    have hloc : IsLocalMax (fun y ↦ W y - W_q y) yStar := hyStar.isLocalMax Filter.univ_mem
    exact (mu_le_sSup_tiltedHJBOperator_of_extremum
      (hW_c1.differentiable one_ne_zero yStar) (hWq_c1.differentiable one_ne_zero yStar)
      (Or.inl hloc) (heig yStar)).2.2 hbdd
  refine ⟨hWq_mem, hsup_Wq, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨μ, by rintro _ ⟨W, hW, rfl⟩; exact hle W hW⟩ ⟨W_q, hWq_mem, hsup_Wq⟩
  · refine le_csInf ⟨μ, ⟨W_q, hWq_mem, hsup_Wq⟩⟩ ?_
    rintro _ ⟨W, hW, rfl⟩; exact hle W hW

/-- **Donsker–Varadhan variational formula (viscosity + existence)** (Proposition 4.16):
without assuming existence of a classical `C¹` eigenfunction,
proves existence of the unique ergodic viscosity eigenvalue `μ` and Lipschitz periodic viscosity
corrector `W_q`, and establishes `inf_W sup_y H_q[W](y) = μ` over both `PerC1 ι` (in `ℝ`) and
all non-periodic bounded `C¹` test functions `BoundedC1 ι` (in `EReal` and in `ℝ` over functions
with bounded-above HJB image). -/
theorem sInf_sSup_tiltedHJBOperator_eq {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : IsUnitPeriodic v)
    (hA_c1 : ContDiff ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)))
    (hA_per : IsUnitPeriodic A) (hA_symm : ∀ y, (A y).IsSymm)
    (hA_coerc : ∃ c₀ > 0, ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) (q : ℝ) :
    ∃ (μ : ℝ) (W_q : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0),
      IsUnitPeriodic W_q ∧ LipschitzWith L W_q ∧
      Viscosity.IsFirstOrderViscositySolutionOn Set.univ
        (ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ) W_q ∧
      (∀ (μ' : ℝ) (W' : EuclideanSpace ℝ ι → ℝ), IsUnitPeriodic W' →
        Viscosity.IsFirstOrderViscositySolutionOn Set.univ
          (ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ') W' → μ' = μ) ∧
      sInf ((fun W ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) '' PerC1 ι) = μ ∧
      (⨅ W ∈ BoundedC1 ι, ⨆ y, (tiltedHJBOperator γ₀ ρ₀ ρ v A q W y : EReal)) = (μ : EReal) ∧
      sInf ((fun W ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) ''
        {W ∈ BoundedC1 ι | BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))}) = μ := by
  obtain ⟨μ, W_q, L, hWq_per, hWq_lip, hWq_sol, hμ_uniq, _, _⟩ :=
    exists_ergodic_tiltedHJB_viscosity_and_vanishing_discount
      hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per hA_coerc q
  obtain ⟨hPer, hBddE, hBddR⟩ := sInf_sSup_tiltedHJBOperator_eq_of_viscosity
    hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per hA_symm hA_coerc q μ hWq_per hWq_sol
  exact ⟨μ, W_q, L, hWq_per, hWq_lip, hWq_sol, hμ_uniq, hPer, hBddE, hBddR⟩

/-- Quantitative pointwise error bound for the discounted HJB equation
`δ W_δ + H_q[W_δ] = 0` when `W_δ - W_q` attains a global minimum `y_min` and maximum `y_max`. -/
theorem vanishing_discount_error_bound {γ₀ ρ₀ : ℝ} {ρ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {q μ δ : ℝ} (hδ : 0 < δ) {W_δ W_q : EuclideanSpace ℝ ι → ℝ}
    {y_min y_max : EuclideanSpace ℝ ι}
    (hWδ_min : DifferentiableAt ℝ W_δ y_min) (hWδ_max : DifferentiableAt ℝ W_δ y_max)
    (hWq_min : DifferentiableAt ℝ W_q y_min) (hWq_max : DifferentiableAt ℝ W_q y_max)
    (hmin : IsMinOn (fun z ↦ W_δ z - W_q z) Set.univ y_min)
    (hmax : IsMaxOn (fun z ↦ W_δ z - W_q z) Set.univ y_max)
    (hdisc_min : δ * W_δ y_min + tiltedHJBOperator γ₀ ρ₀ ρ v A q W_δ y_min = 0)
    (hdisc_max : δ * W_δ y_max + tiltedHJBOperator γ₀ ρ₀ ρ v A q W_δ y_max = 0)
    (heig_min : tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q y_min = μ)
    (heig_max : tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q y_max = μ)
    (y : EuclideanSpace ℝ ι) :
    |-(δ * W_δ y) - μ| ≤ δ * (|W_q y - W_q y_min| ⊔ |W_q y - W_q y_max|) := by
  have hop_min := (mu_le_sSup_tiltedHJBOperator_of_extremum hWδ_min hWq_min
    (Or.inr (hmin.isLocalMin Filter.univ_mem)) heig_min).1
  have hop_max := (mu_le_sSup_tiltedHJBOperator_of_extremum hWδ_max hWq_max
    (Or.inl (hmax.isLocalMax Filter.univ_mem)) heig_max).1
  have hδmin : δ * W_δ y_min = -μ := by linarith
  have hδmax : δ * W_δ y_max = -μ := by linarith
  have hle_max : W_δ y - W_q y ≤ W_δ y_max - W_q y_max := hmax (mem_univ y)
  have hge_min : W_δ y_min - W_q y_min ≤ W_δ y - W_q y := hmin (mem_univ y)
  have hlow : -(δ * (|W_q y - W_q y_min| ⊔ |W_q y - W_q y_max|)) ≤ -(δ * W_δ y) - μ := by
    have h1 : δ * (W_δ y - W_q y) ≤ δ * (W_δ y_max - W_q y_max) :=
      mul_le_mul_of_nonneg_left hle_max hδ.le
    have h2 : δ * (W_q y_max - W_q y) ≤ -(δ * W_δ y) - μ := by linarith
    have h3 : -(δ * |W_q y - W_q y_max|) ≤ δ * (W_q y_max - W_q y) := by
      have hab : W_q y - W_q y_max ≤ |W_q y - W_q y_max| := le_abs_self _
      nlinarith
    have h4 : |W_q y - W_q y_max| ≤ |W_q y - W_q y_min| ⊔ |W_q y - W_q y_max| := le_max_right _ _
    nlinarith
  have hupp : -(δ * W_δ y) - μ ≤ δ * (|W_q y - W_q y_min| ⊔ |W_q y - W_q y_max|) := by
    have h1 : δ * (W_δ y_min - W_q y_min) ≤ δ * (W_δ y - W_q y) :=
      mul_le_mul_of_nonneg_left hge_min hδ.le
    have h2 : -(δ * W_δ y) - μ ≤ δ * (W_q y_min - W_q y) := by linarith
    have h3 : δ * (W_q y_min - W_q y) ≤ δ * |W_q y - W_q y_min| := by
      have hab : -(W_q y - W_q y_min) ≤ |W_q y - W_q y_min| := neg_le_abs _
      nlinarith
    have h4 : |W_q y - W_q y_min| ≤ |W_q y - W_q y_min| ⊔ |W_q y - W_q y_max| := le_max_left _ _
    nlinarith
  exact abs_le.mpr ⟨hlow, hupp⟩

/-- **Vanishing-discount homogenization limit (viscosity + existence)** (Proposition 4.16):
proves existence and uniqueness of both the discounted viscosity
solutions `W_δ` (`δ > 0`) and the ergodic viscosity pair `(μ, W_q)` via Lions–Papanicolaou–Varadhan
homogenization, together with `-(δ * W_δ y) → μ` as `δ → 0⁺`. -/
theorem tendsto_vanishing_discount_tiltedHJBOperator {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : IsUnitPeriodic v)
    (hA_c1 : ContDiff ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)))
    (hA_per : IsUnitPeriodic A)
    (hA_coerc : ∃ c₀ > 0, ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) (q : ℝ) :
    ∃ (μ : ℝ) (W_q : EuclideanSpace ℝ ι → ℝ) (W_δ : ℝ → EuclideanSpace ℝ ι → ℝ),
      IsUnitPeriodic W_q ∧
      Viscosity.IsFirstOrderViscositySolutionOn Set.univ
        (ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ) W_q ∧
      (∀ δ > 0, IsUnitPeriodic (W_δ δ) ∧
        Viscosity.IsFirstOrderViscositySolutionOn Set.univ
          (discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ) (W_δ δ)) ∧
      (∀ y, Tendsto (fun δ : ℝ ↦ -(δ * W_δ δ y)) (𝓝[>] 0) (𝓝 μ)) := by
  obtain ⟨μ, W_q, _, hWq_per, _, hWq_sol, _, _, hlim⟩ :=
    exists_ergodic_tiltedHJB_viscosity_and_vanishing_discount
      hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per hA_coerc q
  obtain ⟨_, _, _, huniq⟩ := existsUnique_discounted_tiltedHJB_viscosity (γ₀ := γ₀)
    hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per hA_coerc q
  have hdisc : ∀ δ : ℝ, 0 < δ → ∃ W : EuclideanSpace ℝ ι → ℝ,
      IsUnitPeriodic W ∧
        Viscosity.IsFirstOrderViscositySolutionOn Set.univ
          (discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ) W := fun δ hδ ↦ by
    obtain ⟨W, ⟨hW_per, hW_sol, _, _⟩, _⟩ := huniq δ hδ
    exact ⟨W, hW_per, hW_sol⟩
  let W_δ : ℝ → EuclideanSpace ℝ ι → ℝ := fun δ ↦
    if hδ : 0 < δ then (hdisc δ hδ).choose else 0
  have hWδ : ∀ δ > 0, IsUnitPeriodic (W_δ δ) ∧
      Viscosity.IsFirstOrderViscositySolutionOn Set.univ
        (discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ) (W_δ δ) := fun δ hδ ↦ by
    simp only [W_δ, hδ, ↓reduceDIte]
    exact (hdisc δ hδ).choose_spec
  exact ⟨μ, W_q, W_δ, hWq_per, hWq_sol, hWδ, hlim W_δ hWδ⟩

/-- Classical differentiable specialization of the vanishing-discount homogenization limit
(Proposition 4.16). -/
theorem tendsto_vanishing_discount_tiltedHJBOperator_classical {γ₀ ρ₀ : ℝ}
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {q μ : ℝ} {W_δ : ℝ → EuclideanSpace ℝ ι → ℝ} {W_q : EuclideanSpace ℝ ι → ℝ}
    (hWq_diff : Differentiable ℝ W_q) (hWq_bd : ∃ C : ℝ, ∀ z, |W_q z| ≤ C)
    (heig : ∀ z, tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q z = μ)
    (hWδ : ∀ δ > 0, Differentiable ℝ (W_δ δ) ∧
      (∀ z, δ * W_δ δ z + tiltedHJBOperator γ₀ ρ₀ ρ v A q (W_δ δ) z = 0) ∧
      (∃ y_min y_max,
        IsMinOn (fun z ↦ W_δ δ z - W_q z) Set.univ y_min ∧
        IsMaxOn (fun z ↦ W_δ δ z - W_q z) Set.univ y_max))
    (y : EuclideanSpace ℝ ι) :
    Tendsto (fun δ : ℝ ↦ -(δ * W_δ δ y)) (𝓝[>] 0) (𝓝 μ) := by
  obtain ⟨C, hC⟩ := hWq_bd
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (2 * C + 1), by positivity, fun {δ} hδ_pos hδ_dist ↦ ?_⟩
  obtain ⟨hdiff, hdisc, y_min, y_max, hmin, hmax⟩ := hWδ δ hδ_pos
  have hbd := vanishing_discount_error_bound hδ_pos (hdiff y_min) (hdiff y_max)
    (hWq_diff y_min) (hWq_diff y_max) hmin hmax (hdisc y_min) (hdisc y_max)
    (heig y_min) (heig y_max) y
  have hosc : |W_q y - W_q y_min| ⊔ |W_q y - W_q y_max| ≤ 2 * C := by
    refine max_le ?_ ?_
    · exact (abs_sub _ _).trans (by linarith [hC y, hC y_min])
    · exact (abs_sub _ _).trans (by linarith [hC y, hC y_max])
  have hδ_lt : δ < ε / (2 * C + 1) := by
    simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_dist
  rw [Real.dist_eq]
  calc |-(δ * W_δ δ y) - μ|
      ≤ δ * (|W_q y - W_q y_min| ⊔ |W_q y - W_q y_max|) := hbd
    _ ≤ δ * (2 * C) := mul_le_mul_of_nonneg_left hosc hδ_pos.le
    _ ≤ δ * (2 * C + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    _ < (ε / (2 * C + 1)) * (2 * C + 1) := mul_lt_mul_of_pos_right hδ_lt (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Periodic `C¹` specialization of `tendsto_vanishing_discount_tiltedHJBOperator_classical`,
deriving both the extremal points `(y_min, y_max)` and the uniform bound on `W_q` from
`periodic_exists_isMaxOn_isMinOn`. -/
theorem tendsto_vanishing_discount_tiltedHJBOperator_periodic {γ₀ ρ₀ : ℝ}
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q μ : ℝ}
    {W_δ : ℝ → EuclideanSpace ℝ ι → ℝ} {W_q : EuclideanSpace ℝ ι → ℝ}
    (hWq_mem : W_q ∈ PerC1 ι) (heig : ∀ z, tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q z = μ)
    (hWδ : ∀ δ > 0, W_δ δ ∈ PerC1 ι ∧
      ∀ z, δ * W_δ δ z + tiltedHJBOperator γ₀ ρ₀ ρ v A q (W_δ δ) z = 0)
    (y : EuclideanSpace ℝ ι) :
    Tendsto (fun δ : ℝ ↦ -(δ * W_δ δ y)) (𝓝[>] 0) (𝓝 μ) := by
  obtain ⟨hWq_c1, hWq_per⟩ := mem_PerC1_iff.mp hWq_mem
  obtain ⟨⟨yM, hyM⟩, ⟨ym, hym⟩, _, _⟩ :=
    periodic_exists_isMaxOn_isMinOn hWq_c1.continuous hWq_per
  have hbd : ∃ C : ℝ, ∀ z, |W_q z| ≤ C := ⟨max |W_q ym| |W_q yM|, fun z ↦ by
    have hmin_z : W_q ym ≤ W_q z := hym (mem_univ z)
    have hmax_z : W_q z ≤ W_q yM := hyM (mem_univ z)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (W_q ym), le_max_left |W_q ym| |W_q yM|],
      by linarith [le_abs_self (W_q yM), le_max_right |W_q ym| |W_q yM|]⟩⟩
  refine tendsto_vanishing_discount_tiltedHJBOperator_classical
    (hWq_c1.differentiable one_ne_zero) hbd heig (fun δ hδ ↦ ?_) y
  obtain ⟨hmem, hdisc⟩ := hWδ δ hδ
  obtain ⟨hmem_c1, hmem_per⟩ := mem_PerC1_iff.mp hmem
  obtain ⟨⟨y_max, hy_max⟩, ⟨y_min, hy_min⟩, _, _⟩ := periodic_exists_isMaxOn_isMinOn
    (hmem_c1.continuous.sub hWq_c1.continuous) <|
    isUnitPeriodic_iff.mpr fun z i ↦ by
      simp [(isUnitPeriodic_iff.mp hmem_per) z i, (isUnitPeriodic_iff.mp hWq_per) z i]
  exact ⟨hmem_c1.differentiable one_ne_zero, hdisc, y_min, y_max, hy_min, hy_max⟩

/-- Degenerate `A → 0` limit of the tilted HJB operator (Section 4.3). -/
theorem tiltedHJBOperator_zero_A_and_tendsto (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (q : ℝ) (W : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    tiltedHJBOperator γ₀ ρ₀ ρ v (fun _ ↦ 0) q W y =
        statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, gradient W y⟫_ℝ +
          q * spatialDivergence v y ∧
      Tendsto (fun M : Matrix ι ι ℝ ↦ tiltedHJBOperator γ₀ ρ₀ ρ v (fun _ ↦ M) q W y)
        (𝓝 0) (𝓝 (tiltedHJBOperator γ₀ ρ₀ ρ v (fun _ ↦ 0) q W y)) := by
  refine ⟨?_, ?_⟩
  · simp [tiltedHJBOperator_apply, statTiltedPotential_apply, entropyProdRate_def]
  · have hc : Continuous (fun M : Matrix ι ι ℝ ↦
        statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, gradient W y⟫_ℝ +
          (1 / 2 : ℝ) * ⟪gradient W y, Matrix.toEuclideanCLM (𝕜 := ℝ) M (gradient W y)⟫_ℝ +
          q * ((1 / 2 : ℝ) *
            ⟪logDensityGrad ρ y, Matrix.toEuclideanCLM (𝕜 := ℝ) M (logDensityGrad ρ y)⟫_ℝ -
            (-spatialDivergence v y))) := by
      have hM : Continuous (fun M : Matrix ι ι ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M) :=
        Matrix.continuous_toEuclideanCLM
      exact (continuous_const.add (continuous_const.mul (continuous_const.inner
        (hM.clm_apply continuous_const)))).add (continuous_const.mul
        ((continuous_const.mul (continuous_const.inner
          (hM.clm_apply continuous_const))).sub continuous_const))
    simpa [tiltedHJBOperator_apply, statTiltedPotential_apply, entropyProdRate_def,
      Matrix.toEuclideanCLM_apply] using hc.tendsto 0

end VariationalCharacterization

/-! ### Gärtner–Ellis large deviation principle for the entropy production -/

section GartnerEllisLDP

/-- Finite-time Hölder log-convexity for tilted exponential path weights under any probability
measure `P` (Theorem 4.18). -/
theorem hoelder_tiltedPathWeight_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {q₁ q₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : Integrable (fun ω ↦ Real.exp (q₁ * X ω)) P)
    (h2 : Integrable (fun ω ↦ Real.exp (q₂ * X ω)) P) :
    Integrable (fun ω ↦ Real.exp ((a * q₁ + b * q₂) * X ω)) P ∧
      Real.log (∫ ω, Real.exp ((a * q₁ + b * q₂) * X ω) ∂P) ≤
        a * Real.log (∫ ω, Real.exp (q₁ * X ω) ∂P) +
          b * Real.log (∫ ω, Real.exp (q₂ * X ω) ∂P) := by
  have hint_combo : Integrable (fun ω ↦ Real.exp ((a * q₁ + b * q₂) * X ω)) P := by
    refine (h1.add h2).mono'
      (Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : (a * q₁ + b * q₂) * X ω ≤ max (q₁ * X ω) (q₂ * X ω) := by
      rw [show (a * q₁ + b * q₂) * X ω = a * (q₁ * X ω) + b * (q₂ * X ω) by ring]
      calc a * (q₁ * X ω) + b * (q₂ * X ω)
          ≤ a * max (q₁ * X ω) (q₂ * X ω) + b * max (q₁ * X ω) (q₂ * X ω) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = max (q₁ * X ω) (q₂ * X ω) := by rw [← add_mul, hab, one_mul]
    exact (Real.exp_le_exp.mpr hle).trans (by
      rcases le_total (q₁ * X ω) (q₂ * X ω) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.exp_pos _).le)
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (q₁ * X ω))
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (q₂ * X ω))
  have hprod : ∀ ω, f ω ^ a * g ω ^ b = ENNReal.ofReal (Real.exp ((a * q₁ + b * q₂) * X ω)) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  have hholder := ENNReal.lintegral_mul_norm_pow_le (f := f) (g := g) (μ := P)
    (Real.measurable_exp.comp (measurable_const.mul hX)).ennreal_ofReal.aemeasurable
    (Real.measurable_exp.comp (measurable_const.mul hX)).ennreal_ofReal.aemeasurable ha hb hab
  simp_rw [hprod] at hholder
  have hpos : ∀ {q : ℝ}, Integrable (fun ω ↦ Real.exp (q * X ω)) P →
      0 < ∫ ω, Real.exp (q * X ω) ∂P := fun {q} hq ↦ by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hq]
    have hsup : Function.support (fun ω ↦ Real.exp (q * X ω)) = Set.univ := by
      ext ω; simp [(Real.exp_pos _).ne']
    simp [hsup]
  have hp1 := hpos h1
  have hp2 := hpos h2
  have hp3 := hpos hint_combo
  have hlog := ENNReal.log_monotone hholder
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow] at hlog
  rw [← ofReal_integral_eq_lintegral_ofReal hint_combo (.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos hp3, ENNReal.log_ofReal_of_pos hp1,
    ENNReal.log_ofReal_of_pos hp2] at hlog
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlog
  exact ⟨hint_combo, hlog⟩

/-- Convexity and `Λ 0 = 0` for the SCGF limit of tilted path weights via
`hoelder_tiltedPathWeight_le` (Theorem 4.18). -/
theorem convexOn_scgf_from_tiltedPathWeights {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (eBar : ∀ t, Ω t → ℝ) (heBar : ∀ t, Measurable (eBar t))
    {D : Set ℝ} (hD : Convex ℝ D) (h0 : (0 : ℝ) ∈ D) {Λ : ℝ → ℝ}
    (hΛ : ∀ q ∈ D,
      (∀ᶠ t : ℝ in atTop, Integrable (fun ω ↦ Real.exp (q * t * eBar t ω)) (P t)) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (∫ ω, Real.exp (q * t * eBar t ω) ∂(P t)))
        atTop (𝓝 (Λ q))) :
    ConvexOn ℝ D Λ ∧ Λ 0 = 0 := by
  refine ⟨⟨hD, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩, ?_⟩
  · simp only [smul_eq_mul]
    have hq₃ : a * q₁ + b * q₂ ∈ D := by
      simpa only [smul_eq_mul] using hD hq₁ hq₂ ha hb hab
    have hle : ∀ᶠ t : ℝ in atTop,
        t⁻¹ * Real.log (∫ ω, Real.exp ((a * q₁ + b * q₂) * t * eBar t ω) ∂(P t)) ≤
          a * (t⁻¹ * Real.log (∫ ω, Real.exp (q₁ * t * eBar t ω) ∂(P t))) +
            b * (t⁻¹ * Real.log (∫ ω, Real.exp (q₂ * t * eBar t ω) ∂(P t))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), (hΛ q₁ hq₁).1, (hΛ q₂ hq₂).1]
        with t ht h1 h2
      have h1' : Integrable (fun ω ↦ Real.exp (q₁ * (t * eBar t ω))) (P t) := by
        simpa [mul_assoc] using h1
      have h2' : Integrable (fun ω ↦ Real.exp (q₂ * (t * eBar t ω))) (P t) := by
        simpa [mul_assoc] using h2
      have hho := (hoelder_tiltedPathWeight_le (P t) ((heBar t).const_mul t)
        ha hb hab h1' h2').2
      have hlog : Real.log (∫ ω, Real.exp ((a * q₁ + b * q₂) * t * eBar t ω) ∂(P t)) ≤
          a * Real.log (∫ ω, Real.exp (q₁ * t * eBar t ω) ∂(P t)) +
            b * Real.log (∫ ω, Real.exp (q₂ * t * eBar t ω) ∂(P t)) := by
        simpa only [mul_assoc] using hho
      calc t⁻¹ * Real.log (∫ ω, Real.exp ((a * q₁ + b * q₂) * t * eBar t ω) ∂(P t))
          ≤ t⁻¹ * (a * Real.log (∫ ω, Real.exp (q₁ * t * eBar t ω) ∂(P t)) +
              b * Real.log (∫ ω, Real.exp (q₂ * t * eBar t ω) ∂(P t))) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht.le)
        _ = a * (t⁻¹ * Real.log (∫ ω, Real.exp (q₁ * t * eBar t ω) ∂(P t))) +
              b * (t⁻¹ * Real.log (∫ ω, Real.exp (q₂ * t * eBar t ω) ∂(P t))) := by ring
    exact le_of_tendsto_of_tendsto (hΛ _ hq₃).2
      (((hΛ q₁ hq₁).2.const_mul a).add ((hΛ q₂ hq₂).2.const_mul b)) hle
  · have hzero : (fun t : ℝ ↦ t⁻¹ * Real.log (∫ ω, Real.exp (0 * t * eBar t ω) ∂(P t))) =
        fun _ ↦ 0 := funext fun t ↦ by
      simp [integral_const, probReal_univ]
    have hlim := (hΛ 0 h0).2
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Iterated limit stability (`N → ∞`, then `t → ∞`) preserves convexity and `Λ 0 = 0`
(Theorem 4.18). -/
theorem convexOn_scgf_iterated_limit {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℕ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ}
    (hconv : ∀ᶠ t : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ConvexOn ℝ D (f t N))
    (hf0 : ∀ᶠ t : ℝ in atTop, ∀ᶠ N : ℕ in atTop, f t N 0 = 0)
    (hlimN : ∀ q ∈ D, ∀ᶠ t : ℝ in atTop, Tendsto (fun N ↦ f t N q) atTop (𝓝 (g t q)))
    (hlimt : ∀ q ∈ D, Tendsto (fun t ↦ g t q) atTop (𝓝 (Λ q)))
    (h0 : (0 : ℝ) ∈ D) :
    ConvexOn ℝ D Λ ∧ Λ 0 = 0 := by
  refine ⟨⟨hD, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩, ?_⟩
  · simp only [smul_eq_mul]
    have hq₃ : a * q₁ + b * q₂ ∈ D := hD hq₁ hq₂ ha hb hab
    have hg_le : ∀ᶠ t : ℝ in atTop, g t (a * q₁ + b * q₂) ≤ a * g t q₁ + b * g t q₂ := by
      filter_upwards [hconv, hlimN q₁ hq₁, hlimN q₂ hq₂, hlimN _ hq₃] with t ht h1 h2 h3
      have hle : ∀ᶠ N in atTop, f t N (a * q₁ + b * q₂) ≤ a * f t N q₁ + b * f t N q₂ := by
        filter_upwards [ht] with N hN
        simpa only [smul_eq_mul] using hN.2 hq₁ hq₂ ha hb hab
      exact le_of_tendsto_of_tendsto h3 ((h1.const_mul a).add (h2.const_mul b)) hle
    exact le_of_tendsto_of_tendsto (hlimt _ hq₃)
      (((hlimt q₁ hq₁).const_mul a).add ((hlimt q₂ hq₂).const_mul b)) hg_le
  · have hg0 : ∀ᶠ t : ℝ in atTop, g t 0 = 0 := by
      filter_upwards [hf0, hlimN 0 h0] with t ht0 hlim0
      exact tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr' (ht0.mono fun _ h ↦ h.symm))
    exact tendsto_nhds_unique (hlimt 0 h0) (tendsto_const_nhds.congr' (hg0.mono fun _ h ↦ h.symm))

/-- Exponential tail bound (Theorem 4.18) for time-averaged entropy production:
(a) in the bounded regime `|eBar| ≤ C_e < M`, the tail probability vanishes identically;
(b) in the sub-Gaussian regime around `m` (`|m| ≤ C_e < M`) with variance proxy `4 Λ_max / t`,
Chernoff's inequality gives `P.real {ω | M < |eBar ω|} ≤ 2 exp(-((M - C_e)^2 / (8 Λ_max)) t)`. -/
theorem chernoff_tightness_bound_entropyProd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (eBar : Ω → ℝ) {C_e M Λ_max t : ℝ} (hM : C_e < M)
    (hΛ : 0 < Λ_max) (ht : 0 < t) :
    ((∀ ω, |eBar ω| ≤ C_e) →
      P.real {ω | M < |eBar ω|} = 0 ∧
        P.real {ω | M < |eBar ω|} ≤ 2 * Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t)) ∧
    (∀ m : ℝ, |m| ≤ C_e →
      (∀ q : ℝ, Integrable (fun ω ↦ Real.exp (q * t * (eBar ω - m))) P ∧
        ∫ ω, Real.exp (q * t * (eBar ω - m)) ∂P ≤ Real.exp (t * 2 * Λ_max * q ^ 2)) →
      P.real {ω | M < |eBar ω|} ≤ 2 * Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t)) := by
  refine ⟨fun hbd ↦ ?_, fun m hm hsub ↦ ?_⟩
  · have hempty : {ω | M < |eBar ω|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hbd ω).trans hM.le
    rw [hempty, measureReal_empty]
    exact ⟨rfl, by positivity⟩
  · let X : Ω → ℝ := fun ω ↦ eBar ω - m
    let q₀ : ℝ := (M - C_e) / (4 * Λ_max)
    have hq₀_pos : 0 < q₀ := div_pos (sub_pos.mpr hM) (by positivity)
    have h_up : P.real {ω | M - C_e ≤ X ω} ≤ Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) := by
      have hc := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P) (X := X)
        (t := q₀ * t) (M - C_e) (mul_nonneg hq₀_pos.le ht.le) (hsub q₀).1
      rw [ProbabilityTheory.mgf] at hc
      have hmul := mul_le_mul_of_nonneg_left (hsub q₀).2
        (Real.exp_pos (-(q₀ * t) * (M - C_e))).le
      refine hc.trans (hmul.trans_eq ?_)
      rw [← Real.exp_add]; congr 1; dsimp only [q₀]; field_simp [hΛ.ne']; ring
    have h_dn : P.real {ω | X ω ≤ -(M - C_e)} ≤
        Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) := by
      have hc := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := P) (X := X)
        (t := (-q₀) * t) (-(M - C_e)) (by nlinarith [hq₀_pos, ht]) (hsub (-q₀)).1
      rw [ProbabilityTheory.mgf] at hc
      have hmul := mul_le_mul_of_nonneg_left (hsub (-q₀)).2
        (Real.exp_pos (-((-q₀) * t) * -(M - C_e))).le
      refine hc.trans (hmul.trans_eq ?_)
      rw [← Real.exp_add]; congr 1; dsimp only [q₀]; field_simp [hΛ.ne']; ring
    have hsub_set : {ω | M < |eBar ω|} ⊆ {ω | M - C_e ≤ X ω} ∪ {ω | X ω ≤ -(M - C_e)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, lt_abs] at hω
      rcases hω with hgt | hlt
      · refine Or.inl (show M - C_e ≤ eBar ω - m by linarith [(abs_le.mp hm).2])
      · refine Or.inr (show eBar ω - m ≤ -(M - C_e) by linarith [(abs_le.mp hm).1])
    calc P.real {ω | M < |eBar ω|}
        ≤ P.real ({ω | M - C_e ≤ X ω} ∪ {ω | X ω ≤ -(M - C_e)}) := measureReal_mono hsub_set
      _ ≤ P.real {ω | M - C_e ≤ X ω} + P.real {ω | X ω ≤ -(M - C_e)} := measureReal_union_le _ _
      _ ≤ Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) +
          Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) := add_le_add h_up h_dn
      _ = 2 * Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) := (two_mul _).symm

/-- Boundedness `|eBar t| ≤ C_e` implies exponential tightness of `(P t).map (eBar t)` at speed
`t ↦ t.toNNReal⁻¹` (Theorem 4.18). -/
theorem isExponentiallyTight_of_bounded_entropyProd {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) (eBar : ∀ t, Ω t → ℝ) (heBar : ∀ t, Measurable (eBar t))
    {C_e : ℝ} (hbd : ∀ᶠ t : ℝ in atTop, ∀ ω, |eBar t ω| ≤ C_e) :
    TauCeti.Probability.IsExponentiallyTight atTop (fun t : ℝ ↦ t.toNNReal⁻¹)
      (fun t ↦ (P t).map (eBar t)) := by
  rw [TauCeti.Probability.isExponentiallyTight_def]
  intro M
  refine ⟨Set.Icc (-C_e) C_e, isCompact_Icc, ?_⟩
  have hbot : (fun t : ℝ ↦ (((t.toNNReal⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (((P t).map (eBar t)) (Set.Icc (-C_e) C_e)ᶜ)) =ᶠ[atTop]
        fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hbd] with t ht hbt
    have hempty : eBar t ⁻¹' (Set.Icc (-C_e) C_e)ᶜ = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le,
        Set.mem_empty_iff_false, iff_false]
      exact (hbt ω).not_gt
    rw [Measure.map_apply (heBar t) measurableSet_Icc.compl, hempty, measure_empty,
      ENNReal.log_zero]
    have hpos : (0 : ℝ) < (t.toNNReal⁻¹ : ℝ≥0) := by simp [Real.coe_toNNReal t ht.le, ht]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos)
  calc limsup (fun t : ℝ ↦ (((t.toNNReal⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (((P t).map (eBar t)) (Set.Icc (-C_e) C_e)ᶜ)) atTop
      = limsup (fun _ : ℝ ↦ (⊥ : EReal)) atTop := limsup_congr hbot
    _ = ⊥ := limsup_const_bot
    _ < -(M : EReal) := bot_lt_iff_ne_bot.mpr (by simp)

/-- Sub-Gaussian Chernoff hypothesis around `m t` (`|m t| ≤ C_e`) implies exponential tightness of
`(P t).map (eBar t)` at speed `t ↦ t.toNNReal⁻¹` (Theorem 4.18). -/
theorem isExponentiallyTight_of_subgaussian_entropyProd {Ω : ℝ → Type*}
    [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (eBar : ∀ t, Ω t → ℝ) (heBar : ∀ t, Measurable (eBar t))
    {C_e Λ_max : ℝ} (hΛ : 0 < Λ_max) (m : ℝ → ℝ) (hm : ∀ᶠ t : ℝ in atTop, |m t| ≤ C_e)
    (hsub : ∀ᶠ t : ℝ in atTop, ∀ q : ℝ,
      Integrable (fun ω ↦ Real.exp (q * t * (eBar t ω - m t))) (P t) ∧
      ∫ ω, Real.exp (q * t * (eBar t ω - m t)) ∂(P t) ≤ Real.exp (t * 2 * Λ_max * q ^ 2)) :
    TauCeti.Probability.IsExponentiallyTight atTop (fun t : ℝ ↦ t.toNNReal⁻¹)
      (fun t ↦ (P t).map (eBar t)) := by
  rw [TauCeti.Probability.isExponentiallyTight_def]
  intro R
  let c : ℝ := Real.sqrt (8 * Λ_max * ((R : ℝ) + 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let M : ℝ := max C_e 0 + c
  have hCM : C_e < M := by dsimp only [M]; linarith [le_max_left C_e 0]
  have hrate : (R : ℝ) + 1 ≤ (M - C_e) ^ 2 / (8 * Λ_max) := by
    have hMC : c ≤ M - C_e := by dsimp only [M]; linarith [le_max_left C_e 0]
    have hsq : 8 * Λ_max * ((R : ℝ) + 1) ≤ (M - C_e) ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ 8 * Λ_max * ((R : ℝ) + 1) by positivity)]
      exact sq_le_sq' (by linarith) hMC
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨Set.Icc (-M) M, isCompact_Icc, ?_⟩
  have hev : ∀ᶠ t : ℝ in atTop,
      (((t.toNNReal⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (((P t).map (eBar t)) (Set.Icc (-M) M)ᶜ) ≤
        ((t⁻¹ * Real.log 2 - ((R : ℝ) + 1) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hm, hsub] with t ht hmt hsubt
    have hch := (chernoff_tightness_bound_entropyProd (P t) (eBar t) hCM hΛ ht).2
      (m t) hmt hsubt
    have hpre : eBar t ⁻¹' (Set.Icc (-M) M)ᶜ = {ω | M < |eBar t ω|} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]; rfl
    have hreal_le : (P t).real {ω | M < |eBar t ω|} ≤
        Real.exp (Real.log 2 - ((R : ℝ) + 1) * t) := by
      have hexp_le : Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) ≤
          Real.exp (-((R : ℝ) + 1) * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht])
      calc (P t).real {ω | M < |eBar t ω|}
          ≤ 2 * Real.exp (-((M - C_e) ^ 2 / (8 * Λ_max)) * t) := hch
        _ ≤ 2 * Real.exp (-((R : ℝ) + 1) * t) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 2 * Real.exp (-(((R : ℝ) + 1) * t)) := by ring_nf
        _ = Real.exp (Real.log 2 - ((R : ℝ) + 1) * t) := by
            rw [Real.exp_sub, Real.exp_log zero_lt_two, Real.exp_neg, div_eq_mul_inv]
    have hmeas_le : ((P t).map (eBar t)) (Set.Icc (-M) M)ᶜ ≤
        ENNReal.ofReal (Real.exp (Real.log 2 - ((R : ℝ) + 1) * t)) := by
      rw [Measure.map_apply (heBar t) measurableSet_Icc.compl, hpre,
        ← MeasureTheory.ofReal_measureReal (μ := P t) (s := {ω | M < |eBar t ω|})]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hεt : ((t.toNNReal⁻¹ : ℝ≥0) : ℝ) = t⁻¹ := by simp [Real.coe_toNNReal t ht.le]
    have hlog_le := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas_le)
      (EReal.coe_nonneg.mpr (NNReal.coe_nonneg t.toNNReal⁻¹))
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul] at hlog_le
    refine hlog_le.trans (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
    rw [hεt]; field_simp [ht.ne']
  have hlim : Tendsto (fun t : ℝ ↦ ((t⁻¹ * Real.log 2 - ((R : ℝ) + 1) : ℝ) : EReal))
      atTop (𝓝 ((-((R : ℝ) + 1) : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    simpa using (tendsto_inv_atTop_zero.mul_const (Real.log 2)).sub_const ((R : ℝ) + 1)
  have hsup : limsup (fun t : ℝ ↦ (((t.toNNReal⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (((P t).map (eBar t)) (Set.Icc (-M) M)ᶜ)) atTop ≤
      ((-((R : ℝ) + 1) : ℝ) : EReal) :=
    (limsup_le_limsup hev).trans hlim.limsup_eq.le
  refine hsup.trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
  linarith

/-- **Gärtner–Ellis large deviation principle for time-averaged entropy production**
(Theorem 4.18): under essential smoothness of the SCGF
limit `Λ` on `{q : ℝ | a < (q : EReal) ∧ (q : EReal) < b}` containing `0`,
`(P t).map (eBar t)` satisfies `HasLDP` at speed `t⁻¹` with good rate function
`ProbabilityTheory.legendreIntervalRate a b Λ`, attaining its unique zero at
`s* = deriv Λ 0`. -/
theorem hasLDP_entropyProd_of_scgf {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (eBar : ∀ t, Ω t → ℝ) (heBar : ∀ t, Measurable (eBar t))
    {a b : EReal} (ha : a < 0) (hb : 0 < b) {Λ : ℝ → ℝ}
    (hsmooth : IsEssentiallySmoothOn {q : ℝ | a < (q : EReal) ∧ (q : EReal) < b} Λ)
    (hΛ : ∀ q : ℝ, a < (q : EReal) → (q : EReal) < b →
      (∀ᶠ t : ℝ in atTop, Integrable (fun ω ↦ Real.exp (q * t * eBar t ω)) (P t)) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (∫ ω, Real.exp (q * t * eBar t ω) ∂(P t)))
        atTop (𝓝 (Λ q))) :
    ConvexOn ℝ {q : ℝ | a < (q : EReal) ∧ (q : EReal) < b} Λ ∧ Λ 0 = 0 ∧
      TauCeti.Probability.HasLDP atTop (fun t : ℝ ↦ t.toNNReal⁻¹)
        (fun t ↦ (P t).map (eBar t)) (ProbabilityTheory.legendreIntervalRate a b Λ) ∧
      TauCeti.Probability.IsGoodRateFunction (ProbabilityTheory.legendreIntervalRate a b Λ) ∧
      ProbabilityTheory.legendreIntervalRate a b Λ (deriv Λ 0) = 0 ∧
      (∀ s : ℝ, s ≠ deriv Λ 0 → 0 < ProbabilityTheory.legendreIntervalRate a b Λ s) := by
  let D : Set ℝ := {q : ℝ | a < (q : EReal) ∧ (q : EReal) < b}
  have h0 : (0 : ℝ) ∈ D := ⟨ha, hb⟩
  have hΛ_mem : ∀ q ∈ D,
      (∀ᶠ t : ℝ in atTop, Integrable (fun ω ↦ Real.exp (q * t * eBar t ω)) (P t)) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (∫ ω, Real.exp (q * t * eBar t ω) ∂(P t)))
        atTop (𝓝 (Λ q)) := fun q ⟨hqa, hqb⟩ ↦ hΛ q hqa hqb
  obtain ⟨hconv, hΛ0⟩ :=
    convexOn_scgf_from_tiltedPathWeights P eBar heBar (convex_ereal_Ioo a b) h0 hΛ_mem
  have hsmooth' := (isEssentiallySmoothOn_def D Λ).mp hsmooth
  have hderiv0 : HasDerivAt Λ (deriv Λ 0) 0 :=
    (hsmooth'.2.2.2.1.differentiableAt (hsmooth'.1.mem_nhds h0)).hasDerivAt
  have hrate0 : ProbabilityTheory.legendreIntervalRate a b Λ (deriv Λ 0) = 0 := by
    rw [ProbabilityTheory.legendreIntervalRate_eq_of_hasDerivAt hconv ha hb hderiv0,
      zero_mul, hΛ0, sub_zero, ENNReal.ofReal_zero]
  exact ⟨hconv, hΛ0,
    hasLDP_of_essentiallySmooth_atTop_real P eBar heBar ha hb hsmooth hΛ,
    ProbabilityTheory.isGoodRateFunction_legendreIntervalRate ha hb Λ,
    hrate0,
    fun s hs ↦ legendreIntervalRate_pos_of_ne_deriv_zero ha hb hΛ0 hderiv0 hs⟩

/-- Constant-observable specialization (`eBar ≡ γ₀`): the SCGF is `Λ(q) = γ₀ q` with
`s* = deriv Λ 0 = γ₀`, rate `0` at `γ₀` and `⊤` off `γ₀`, and speed-`t` `HasLDP`. -/
theorem hasLDP_entropyProd_const {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)] (γ₀ : ℝ) :
    let Λ : ℝ → ℝ := fun q ↦ γ₀ * q
    deriv Λ 0 = γ₀ ∧
      (∀ s : ℝ, ProbabilityTheory.legendreIntervalRate ⊥ ⊤ Λ s = if s = γ₀ then 0 else ⊤) ∧
      TauCeti.Probability.HasLDP atTop (fun t : ℝ ↦ t.toNNReal⁻¹)
        (fun t ↦ (P t).map (fun _ : Ω t ↦ γ₀))
        (ProbabilityTheory.legendreIntervalRate ⊥ ⊤ Λ) ∧
      TauCeti.Probability.IsGoodRateFunction (ProbabilityTheory.legendreIntervalRate ⊥ ⊤ Λ) ∧
      ProbabilityTheory.legendreIntervalRate ⊥ ⊤ Λ γ₀ = 0 ∧
      (∀ s : ℝ, s ≠ γ₀ → 0 < ProbabilityTheory.legendreIntervalRate ⊥ ⊤ Λ s) := by
  intro Λ
  have hd : ∀ q : ℝ, HasDerivAt Λ γ₀ q := fun q ↦ by
    simpa using (hasDerivAt_id q).const_mul γ₀
  have hderiv0 : deriv Λ 0 = γ₀ := (hd 0).deriv
  have hD : {q : ℝ | (⊥ : EReal) < (q : EReal) ∧ (q : EReal) < (⊤ : EReal)} = Set.univ := by
    ext q; simp [EReal.bot_lt_coe, EReal.coe_lt_top]
  have hsmooth :
      IsEssentiallySmoothOn {q : ℝ | (⊥ : EReal) < (q : EReal) ∧ (q : EReal) < (⊤ : EReal)} Λ :=
    hD ▸ isEssentiallySmoothOn_univ_of_differentiable fun q ↦ (hd q).differentiableAt
  have hΛ : ∀ q : ℝ, (⊥ : EReal) < (q : EReal) → (q : EReal) < (⊤ : EReal) →
      (∀ᶠ t : ℝ in atTop, Integrable (fun _ : Ω t ↦ Real.exp (q * t * γ₀)) (P t)) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (∫ _ : Ω t, Real.exp (q * t * γ₀) ∂(P t)))
        atTop (𝓝 (Λ q)) := fun q _ _ ↦ by
    refine ⟨.of_forall fun t ↦ integrable_const _, ?_⟩
    have hconst : ∀ᶠ t : ℝ in atTop,
        t⁻¹ * Real.log (∫ _ : Ω t, Real.exp (q * t * γ₀) ∂(P t)) = Λ q := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [integral_const, probReal_univ, one_smul, Real.log_exp]
      dsimp only [Λ]; field_simp [ht.ne']
    exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
  obtain ⟨_, _, hldp, hgood, hz, hpos⟩ :=
    hasLDP_entropyProd_of_scgf P (fun _ _ ↦ γ₀) (fun _ ↦ measurable_const)
      (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0) hsmooth hΛ
  have hrate : ∀ s : ℝ,
      ProbabilityTheory.legendreIntervalRate ⊥ ⊤ Λ s = if s = γ₀ then 0 else ⊤ := fun s ↦ by
    rw [ProbabilityTheory.legendreIntervalRate_def]
    split_ifs with hs
    · subst hs; refine le_antisymm (sSup_le ?_) bot_le
      rintro _ ⟨q, -, -, rfl⟩; simp [Λ, mul_comm]
    · refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
      lift b to ℝ≥0 using hb.ne_top
      let q : ℝ := ((b : ℝ) + 1) / (s - γ₀)
      have hq : q * s - Λ q = (b : ℝ) + 1 := by
        dsimp only [Λ, q]
        rw [show ((b : ℝ) + 1) / (s - γ₀) * s - γ₀ * (((b : ℝ) + 1) / (s - γ₀)) =
          (((b : ℝ) + 1) / (s - γ₀)) * (s - γ₀) by ring, div_mul_cancel₀ _ (sub_ne_zero.mpr hs)]
      refine lt_sSup_iff.mpr ⟨_, ⟨q, EReal.bot_lt_coe q, EReal.coe_lt_top q, rfl⟩, ?_⟩
      rw [hq, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  rw [hderiv0] at hz hpos
  exact ⟨hderiv0, hrate, hldp, hgood, hz, hpos⟩

end GartnerEllisLDP

end Papers.arxiv_2609_19679
end
