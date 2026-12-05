module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2605_11806.RandomDesign
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Compact

/-!
# $L^2(\rho)$ Projection Simplification and Explicit Bounds (`arXiv:2605.11806`)

Formalizes the $L^2(\rho)$ orthogonal-projection simplification of the oracle infimum and Remarks
`rem_correct` (Remark 4, `\eqref{bound_simp_1}`, `\eqref{bound_simp_2}`, `\eqref{bound_simp}`,
and its standard KRR counterpart) and `rem_bd_appro` (universal kernels on compact sets) from
Section 3.2 (lines 508–549) of Bing and Wang (`arXiv:2605.11806`).

## Main declarations

* `linearMapL2`, `linearSpanL2`, `projLinearL2`, `projLinearOrthL2`: $L^2(\rho)$ embedding of
  linear predictors `x ↦ ⟪x, α⟫` and orthogonal projections `Π_X`, `Π_X^⊥`.
* `iInf_predRisk_eq_iInf_projLinearOrthL2`: simplifies
  `inf_{α, f} { 𝔼[(⟨α, X⟩ + f(X) - f*(X))^2] + λ ‖f‖^2 }` to
  `inf_{f ∈ H} { ‖Π_X^⊥ (f - f*)‖_ρ^2 + λ ‖f‖^2 }`.
* `akrr_random_predRisk_wellSpecified_le`, `akrr_random_predRisk_ge_criticalRadius_le`,
  `akrr_random_predRisk_kappa_le`, `akrr_random_predRisk_wellSpecified_min_le`,
  `akrr_random_predRisk_wellSpecified_piecewise_le`, `krr_random_predRisk_wellSpecified_min_le`,
  `krr_random_predRisk_wellSpecified_piecewise_le`: Remark 4 (`rem_correct`) explicit bounds.
* `akrr_random_predRisk_universal_le`, `akrr_random_predRisk_universal_piecewise_le`: Remark
  `rem_bd_appro` explicit approximation bounds for universal kernels on compact domains.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter MeasureTheory ProbabilityTheory RKHS ContinuousLinearMap InnerProductSpace
open scoped BigOperators InnerProductSpace Topology

/-! ### $L^2(\rho)$ linear span and orthogonal projections `Π_X` and `Π_X^⊥` -/

section L2LinearProjection

variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
  {ρ : Measure ↥𝒳}

/-- Continuous linear map embedding linear predictors `α ↦ (x ↦ ⟪x, α⟫_ℝ)` into `Lp ℝ 2 ρ`. -/
noncomputable def linearMapL2
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 ρ :=
  let toLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Lp ℝ 2 ρ :=
    { toFun := fun α ↦
        (memLp_linear_of_integrable_sq hX2 α).toLp
          (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ)
      map_add' := fun α β ↦ by
        have ha := memLp_linear_of_integrable_sq hX2 α
        have hb := memLp_linear_of_integrable_sq hX2 β
        have hab := memLp_linear_of_integrable_sq hX2 (α + β)
        have hae : (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α + β⟫_ℝ) =ᵐ[ρ]
            (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) +
              (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), β⟫_ℝ) :=
          ae_of_all _ fun x ↦ inner_add_right _ _ _
        rw [← ha.toLp_add hb, MemLp.toLp_eq_toLp_iff]
        exact hae
      map_smul' := fun c α ↦ by
        have ha := memLp_linear_of_integrable_sq hX2 α
        have hae : (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), c • α⟫_ℝ) =ᵐ[ρ]
            c • (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) :=
          ae_of_all _ fun x ↦ real_inner_smul_right _ _ _
        rw [RingHom.id_apply, ← ha.toLp_const_smul c, MemLp.toLp_eq_toLp_iff]
        exact hae }
  { toLinearMap := toLin
    cont := LinearMap.continuous_of_finiteDimensional toLin }

/-- Finite-dimensional `L²(ρ)` subspace spanned by linear functions `x ↦ ⟪x, α⟫_ℝ`. -/
noncomputable def linearSpanL2
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    Submodule ℝ (Lp ℝ 2 ρ) :=
  LinearMap.range (linearMapL2 hX2 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Lp ℝ 2 ρ)

instance instFiniteDimensional_linearSpanL2
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    FiniteDimensional ℝ (linearSpanL2 hX2) :=
  LinearMap.finiteDimensional_range _

instance instHasOrthogonalProjection_linearSpanL2
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    (linearSpanL2 hX2).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (linearSpanL2 hX2)

/-- Orthogonal projection `Π_X` in `L²(ρ)` onto `linearSpanL2 hX2`. -/
noncomputable def projLinearL2
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ :=
  (linearSpanL2 hX2).starProjection

/-- Orthogonal complement projection `Π_X^⊥ = I - Π_X` in `L²(ρ)`. -/
noncomputable def projLinearOrthL2
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ :=
  (linearSpanL2 hX2)ᗮ.starProjection

theorem projLinearOrthL2_eq_one_sub
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    projLinearOrthL2 hX2 = 1 - projLinearL2 hX2 :=
  Submodule.starProjection_orthogonal' (linearSpanL2 hX2)

theorem projLinearOrthL2_idempotent
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) (u : Lp ℝ 2 ρ) :
    projLinearOrthL2 hX2 (projLinearOrthL2 hX2 u) = projLinearOrthL2 hX2 u :=
  (Submodule.starProjection_eq_self_iff (K := (linearSpanL2 hX2)ᗮ)).mpr
    (Submodule.starProjection_apply_mem _ u)

omit [BorelSpace ↥𝒳] in
theorem norm_sq_toLp_sub {f g : ↥𝒳 → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x : ↥𝒳, (f x - g x) ^ 2 ∂ρ := by
  have hin : ⟪hf.toLp f - hg.toLp g, hf.toLp f - hg.toLp g⟫_ℝ =
      ∫ x : ↥𝒳, ⟪(hf.toLp f - hg.toLp g) x, (hf.toLp f - hg.toLp g) x⟫_ℝ ∂ρ :=
    L2.inner_def _ _
  rw [real_inner_self_eq_norm_sq] at hin
  rw [hin]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp,
    (Lp.coeFn_sub (hf.toLp f) (hg.toLp g))] with x hfx hgx hsubx
  rw [hsubx, Pi.sub_apply, hfx, hgx, RCLike.inner_apply, conj_trivial, sq]

/-- Simplifies the infimum in Theorem 3 (`main.tex` ll. 512–515):
`inf_{α, f} { predRisk (⟨α,·⟩ + f) f* + λ‖f‖^2 } = inf_{f ∈ H} { ‖Π_X^⊥(f-f*)‖_ρ^2 + λ‖f‖^2 }`. -/
theorem iInf_predRisk_eq_iInf_projLinearOrthL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥𝒳 ℝ] (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ p : EuclideanSpace ℝ (Fin d) × H,
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        lam * ‖p.2‖ ^ 2) =
      ⨅ f : H,
        ‖projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M f).toLp (⇑f) - hfStar.toLp fStar)‖ ^ 2 +
          lam * ‖f‖ ^ 2 := by
  have hterm : ∀ (α : EuclideanSpace ℝ (Fin d)) (f : H),
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + f x) fStar =
        ‖(hfStar.toLp fStar - (memLp_rkhs_of_mercer M f).toLp (⇑f)) -
          linearMapL2 hX2 α‖ ^ 2 := by
    intro α f
    have hlin := memLp_linear_of_integrable_sq hX2 α
    have hf := memLp_rkhs_of_mercer M f
    have hcomb : MemLp (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + f x) 2 ρ :=
      hlin.add hf
    obtain ⟨hpred, -, -⟩ := predRisk_det_eq_integral hn hX_meas hX_dist hcomb hfStar
    rw [hpred, ← norm_sq_toLp_sub hcomb hfStar]
    have hdiff_eq : hcomb.toLp (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + f x) -
        hfStar.toLp fStar =
        -((hfStar.toLp fStar - hf.toLp (⇑f)) - linearMapL2 hX2 α) := by
      have h1 : hcomb.toLp (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + f x) =
          linearMapL2 hX2 α + hf.toLp (⇑f) := by
        change hcomb.toLp (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + f x) =
          hlin.toLp (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) + hf.toLp (⇑f)
        rw [← hlin.toLp_add hf, MemLp.toLp_eq_toLp_iff]
        exact ae_of_all _ fun _ ↦ rfl
      rw [h1, neg_sub, sub_sub_eq_add_sub]
    rw [hdiff_eq, norm_neg]
  have hinner : ∀ f : H,
      (⨅ α : EuclideanSpace ℝ (Fin d),
        ‖(hfStar.toLp fStar - (memLp_rkhs_of_mercer M f).toLp (⇑f)) - linearMapL2 hX2 α‖ ^ 2) =
        ‖projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M f).toLp (⇑f) - hfStar.toLp fStar)‖ ^ 2 := by
    intro f
    let y : Lp ℝ 2 ρ := hfStar.toLp fStar - (memLp_rkhs_of_mercer M f).toLp (⇑f)
    have hbdd_α : BddBelow (Set.range fun α : EuclideanSpace ℝ (Fin d) ↦
        ‖y - linearMapL2 hX2 α‖ ^ 2) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩
    have hbdd_u : BddBelow (Set.range fun u : linearSpanL2 hX2 ↦ ‖y - (u : Lp ℝ 2 ρ)‖) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
    have hproj_eq :
        ‖(linearSpanL2 hX2)ᗮ.starProjection y‖ ^ 2 =
          ⨅ α : EuclideanSpace ℝ (Fin d), ‖y - linearMapL2 hX2 α‖ ^ 2 := by
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun α ↦ ?_
        have hle : ‖(linearSpanL2 hX2)ᗮ.starProjection y‖ ≤ ‖y - linearMapL2 hX2 α‖ := by
          rw [Submodule.starProjection_orthogonal_val,
            Submodule.starProjection_minimal (U := linearSpanL2 hX2) y]
          exact ciInf_le hbdd_u ⟨linearMapL2 hX2 α, α, rfl⟩
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      · obtain ⟨α₀, hα₀⟩ := Submodule.starProjection_apply_mem (linearSpanL2 hX2) y
        refine (ciInf_le hbdd_α α₀).trans_eq ?_
        rw [Submodule.starProjection_orthogonal_val]
        have hα₀' : linearMapL2 hX2 α₀ = (linearSpanL2 hX2).starProjection y := hα₀
        rw [hα₀']
    rw [← hproj_eq, ← neg_sub (hfStar.toLp fStar) ((memLp_rkhs_of_mercer M f).toLp (⇑f)),
      projLinearOrthL2, map_neg, norm_neg]
  have hprod_bdd : BddBelow (Set.range fun p : EuclideanSpace ℝ (Fin d) × H ↦
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        lam * ‖p.2‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [hterm p.1 p.2]
    positivity
  have hrhs_bdd : BddBelow (Set.range fun f : H ↦
      ‖projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M f).toLp (⇑f) - hfStar.toLp fStar)‖ ^ 2 +
        lam * ‖f‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, rfl⟩
    positivity
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun f ↦ ?_
    rw [← hinner f]
    have h_all : ∀ α : EuclideanSpace ℝ (Fin d),
        (⨅ p : EuclideanSpace ℝ (Fin d) × H,
          predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
            lam * ‖p.2‖ ^ 2) - lam * ‖f‖ ^ 2 ≤
          ‖(hfStar.toLp fStar - (memLp_rkhs_of_mercer M f).toLp (⇑f)) -
            linearMapL2 hX2 α‖ ^ 2 := fun α ↦ by
      refine sub_le_iff_le_add.mpr ?_
      refine (ciInf_le hprod_bdd (α, f)).trans_eq ?_
      dsimp only
      rw [hterm α f]
    exact sub_le_iff_le_add.mp (le_ciInf h_all)
  · refine le_ciInf fun p ↦ ?_
    refine (ciInf_le hrhs_bdd p.2).trans ?_
    rw [← hinner p.2, hterm p.1 p.2]
    refine add_le_add ?_ le_rfl
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩ p.1

end L2LinearProjection

/-! ### Explicit bounds under well-specified `Π_X^⊥ f* ∈ H_K` (Remark 4 / `rem_correct`) -/

section WellSpecifiedAndUniversal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
variable {ρ : Measure ↥𝒳}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

omit [IsProbabilityMeasure P] in
private lemma akrr_inf_le_of_projOrth_eq_mem_rkhs (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} (hn : 0 < n) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) =
      projLinearOrthL2 hX2 (hfStar.toLp fStar))
    {lam : ℝ} (hlam : 0 < lam) :
    (⨅ p : EuclideanSpace ℝ (Fin d) × H,
      predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
        lam * ‖p.2‖ ^ 2) ≤ lam * ‖gStar‖ ^ 2 := by
  rw [iInf_predRisk_eq_iInf_projLinearOrthL2 hn H M hX_meas hX_dist hX2 hfStar hlam.le]
  have hbdd : BddBelow (Set.range fun f : H ↦
      ‖projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M f).toLp (⇑f) - hfStar.toLp fStar)‖ ^ 2 +
        lam * ‖f‖ ^ 2) := ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
  refine (ciInf_le hbdd gStar).trans_eq ?_
  rw [map_sub, hgStar, projLinearOrthL2_idempotent, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add]

/-- **Remark 4 (`rem_correct`, line 521)**: when `Π_X^⊥ f* ∈ H_K`, represented by `gStar : H` in
`L²(ρ)`, then for every `λ > 0`:
`predRisk ≤ λ ‖gStar‖^2 + σ^2 R(λ)^2 / λ + σ^2 d / n`. -/
theorem akrr_random_predRisk_wellSpecified_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) =
      projLinearOrthL2 hX2 (hfStar.toLp fStar))
    {lam : ℝ} (hlam : 0 < lam) :
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      lam * ‖gStar‖ ^ 2 + σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) +
        σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
  have h1 := akrr_random_predRisk_le H hn M hε hX_dist hX_full hfStar hX2 hlam
  have h2 := akrr_inf_le_of_projOrth_eq_mem_rkhs H M hn hε.measurable_X hX_dist hX2 hfStar hgStar
    hlam
  linarith

/-- **Remark 4 (`\eqref{bound_simp_1}`, line 525)**: for all `λ ≥ δ_n`,
`predRisk ≤ (‖gStar‖^2 + σ^2) λ + σ^2 d / n`. -/
theorem akrr_random_predRisk_ge_criticalRadius_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) =
      projLinearOrthL2 hX2 (hfStar.toLp fStar))
    {lam : ℝ}
    (hlam : criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos ≤ lam) :
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      (‖gStar‖ ^ 2 + σ ^ 2) * lam + σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
  have hlam_pos : 0 < lam :=
    lt_of_lt_of_le (criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos) hlam
  have hR_le : kernelComplexity n M.μ lam ≤ lam :=
    (criticalRadius_le_iff hn M.mu_nonneg M.summable_mu M.mu_zero_pos hlam_pos).mp hlam
  have hR_div : kernelComplexity n M.μ lam ^ 2 / lam ≤ lam := by
    rw [div_le_iff₀ hlam_pos, ← sq]
    exact pow_le_pow_left₀ (kernelComplexity_nonneg _ _ _) hR_le 2
  have hbd := akrr_random_predRisk_wellSpecified_le H hn M hε hX_dist hX_full hfStar hX2 hgStar
    hlam_pos
  have hvar : σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) ≤ σ ^ 2 * lam :=
    mul_le_mul_of_nonneg_left hR_div (sq_nonneg _)
  linarith

/-- **Remark 4 (`\eqref{bound_simp_2}`, line 529)**: using `∑' j, μ_j ≤ κ^2 := ∫ K(x, x) ∂ρ`,
for all `λ > 0`:
`predRisk ≤ λ ‖gStar‖^2 + σ^2 κ^2 / (n λ) + σ^2 d / n`. -/
theorem akrr_random_predRisk_kappa_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) =
      projLinearOrthL2 hX2 (hfStar.toLp fStar))
    {lam : ℝ} (hlam : 0 < lam) :
    let κ2 := ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ
    predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      lam * ‖gStar‖ ^ 2 + σ ^ 2 * (κ2 / ((n : ℝ) * lam)) + σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
  intro κ2
  have hbd := akrr_random_predRisk_wellSpecified_le H hn M hε hX_dist hX_full hfStar hX2 hgStar
    hlam
  have hsum_le : ∑' j : ℕ, min lam (M.μ j) ≤ κ2 := by
    have h1 : ∑' j : ℕ, min lam (M.μ j) ≤ ∑' j : ℕ, M.μ j :=
      (summable_min_eigenvalue M.mu_nonneg M.summable_mu hlam.le).tsum_le_tsum
        (fun _ ↦ min_le_right _ _) M.summable_mu
    exact h1.trans M.tsum_mu_le_integral_diag
  have hR_bd : kernelComplexity n M.μ lam ^ 2 / lam ≤ κ2 / ((n : ℝ) * lam) := by
    rw [kernelComplexity_sq M.mu_nonneg hlam.le, inv_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_right hsum_le (mul_nonneg (Nat.cast_nonneg n) hlam.le)
  have hvar := mul_le_mul_of_nonneg_left hR_bd (sq_nonneg σ)
  linarith

private lemma opt_tradeoff_min_of_forall_lam {R_const A σ κ : ℝ} {n : ℕ} (hn : 0 < n)
    (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ)
    (h_all : ∀ lam > 0, R_const ≤ lam * A ^ 2 + σ ^ 2 * (κ ^ 2 / ((n : ℝ) * lam))) :
    R_const ≤ 2 * σ * A * κ / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hlim : Tendsto (fun k : ℕ ↦ (σ ^ 2 * κ ^ 2 / (n : ℝ)) * (((k : ℝ) + 1)⁻¹))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := σ ^ 2 * κ ^ 2 / (n : ℝ))).mul hinv_lim
    have h0 : R_const ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k : ℕ ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hstep := h_all ((k : ℝ) + 1) hk_pos
        have heq : (σ ^ 2 * κ ^ 2 / (n : ℝ)) * (((k : ℝ) + 1)⁻¹) =
            ((k : ℝ) + 1) * (0 : ℝ) ^ 2 + σ ^ 2 * (κ ^ 2 / ((n : ℝ) * ((k : ℝ) + 1))) := by
          field_simp [hn_pos.ne', hk_pos.ne']
          ring
        dsimp only
        exact heq ▸ hstep)
    simpa only [mul_zero, zero_mul, zero_div] using h0
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have hlim : Tendsto (fun k : ℕ ↦ A ^ 2 * (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := A ^ 2)).mul hinv_lim
      have h0 : R_const ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k : ℕ ↦ by
          have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          have hstep := h_all (((k : ℝ) + 1)⁻¹) hk_pos
          simpa only [zero_pow two_ne_zero, zero_mul, add_zero, mul_comm] using hstep)
      simpa only [mul_zero, zero_mul, zero_div] using h0
    · rcases eq_or_lt_of_le hκ with rfl | hκ_pos
      · have hlim : Tendsto (fun k : ℕ ↦ A ^ 2 * (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := A ^ 2)).mul hinv_lim
        have h0 : R_const ≤ 0 :=
          le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k : ℕ ↦ by
            have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
            have hstep := h_all (((k : ℝ) + 1)⁻¹) hk_pos
            simpa only [zero_pow two_ne_zero, zero_div, mul_zero, add_zero, mul_comm] using hstep)
        simpa only [mul_zero, zero_div] using h0
      · let lamStar : ℝ := σ * κ / (A * Real.sqrt (n : ℝ))
        have hlamStar_pos : 0 < lamStar := by positivity
        refine (h_all lamStar hlamStar_pos).trans_eq ?_
        dsimp only [lamStar]
        have hn_eq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hA_pos.ne', hσ_pos.ne', hκ_pos.ne', hsq_pos.ne', hn_pos.ne']
        rw [hn_eq]
        ring

/-- **Remark 4 (`\eqref{bound_simp}`, minimum form, lines 531–536)**: optimizing over `λ > 0`
gives both `(‖gStar‖^2 + σ^2) δ_n` and `2 σ ‖gStar‖ κ / √n` simultaneously. -/
theorem akrr_random_predRisk_wellSpecified_min_le (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) =
      projLinearOrthL2 hX2 (hfStar.toLp fStar)) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let κ := Real.sqrt (∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ)
    (∀ lam > 0, predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      lam * ‖gStar‖ ^ 2 + σ ^ 2 * (κ ^ 2 / ((n : ℝ) * lam)) + σ ^ 2 * ((d : ℝ) / (n : ℝ))) ∧
    ((∀ lam ≥ δn, predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      (‖gStar‖ ^ 2 + σ ^ 2) * lam + σ ^ 2 * ((d : ℝ) / (n : ℝ))) ∧
    (∃ lam₁ > 0, predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam₁) fStar ≤
      σ ^ 2 * ((d : ℝ) / (n : ℝ)) + (‖gStar‖ ^ 2 + σ ^ 2) * δn) ∧
    (∀ η > 0, ∃ lam₂ > 0, predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam₂) fStar ≤
      σ ^ 2 * ((d : ℝ) / (n : ℝ)) + 2 * σ * ‖gStar‖ * κ / Real.sqrt (n : ℝ) + η)) := by
  intro δn κ
  have hκ_sq : κ ^ 2 = ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ :=
    Real.sq_sqrt (integral_nonneg fun x ↦ HasMercerDecomposition.diag_nonneg x)
  have hkappa : ∀ lam > 0, predRisk P X
      (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      lam * ‖gStar‖ ^ 2 + σ ^ 2 * (κ ^ 2 / ((n : ℝ) * lam)) + σ ^ 2 * ((d : ℝ) / (n : ℝ)) :=
    fun lam hlam ↦ by
      rw [hκ_sq]
      exact akrr_random_predRisk_kappa_le H hn M hε hX_dist hX_full hfStar hX2 hgStar hlam
  have hge : ∀ lam ≥ δn, predRisk P X
      (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      (‖gStar‖ ^ 2 + σ ^ 2) * lam + σ ^ 2 * ((d : ℝ) / (n : ℝ)) :=
    fun lam hlam ↦ akrr_random_predRisk_ge_criticalRadius_le H hn M hε hX_dist hX_full hfStar hX2
      hgStar hlam
  refine ⟨hkappa, hge, ⟨δn, criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos, ?_⟩,
    fun η hη ↦ ?_⟩
  · linarith [hge δn le_rfl]
  · let M₀ : ℝ :=
      ⨅ t : {l : ℝ // 0 < l}, (predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) t.1) fStar -
        σ ^ 2 * ((d : ℝ) / (n : ℝ)))
    have hbdd : BddBelow (Set.range fun t : {l : ℝ // 0 < l} ↦ predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) t.1) fStar -
        σ ^ 2 * ((d : ℝ) / (n : ℝ))) := by
      refine ⟨-(σ ^ 2 * ((d : ℝ) / (n : ℝ))), ?_⟩
      rintro _ ⟨t, rfl⟩
      have h0 : 0 ≤ predRisk P X
          (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) t.1) fStar := by
        rw [predRisk_def]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      linarith
    have hM₀_le : ∀ lam > 0,
        M₀ ≤ lam * ‖gStar‖ ^ 2 + σ ^ 2 * (κ ^ 2 / ((n : ℝ) * lam)) := fun lam hlam ↦ by
      have hle : M₀ ≤ predRisk P X
          (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar -
          σ ^ 2 * ((d : ℝ) / (n : ℝ)) := ciInf_le hbdd ⟨lam, hlam⟩
      have hk := hkappa lam hlam
      linarith
    have hM₀_bd : M₀ ≤ 2 * σ * ‖gStar‖ * κ / Real.sqrt (n : ℝ) :=
      opt_tradeoff_min_of_forall_lam hn (norm_nonneg gStar) hε.sigma_nonneg (Real.sqrt_nonneg _)
        hM₀_le
    have : Nonempty {l : ℝ // 0 < l} := ⟨⟨1, zero_lt_one⟩⟩
    obtain ⟨⟨lam₂, hlam₂⟩, hlt⟩ :=
      exists_lt_of_ciInf_lt (lt_of_le_of_lt hM₀_bd (lt_add_of_pos_right _ hη))
    refine ⟨lam₂, hlam₂, ?_⟩
    dsimp only at hlt
    linarith

omit [BorelSpace ↥𝒳] in
private lemma piecewise_optimal_tradeoff {n : ℕ} (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    {F : {l : ℝ // 0 < l} → ℝ} {c_lin A σ : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (P_cond : Prop) [Decidable P_cond]
    (h_all : ∀ l : {l : ℝ // 0 < l},
      F l ≤ c_lin + l.1 * A ^ 2 + σ ^ 2 * (kernelComplexity n M.μ l.1 ^ 2 / l.1)) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let κ := Real.sqrt (∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ)
    ∃ l : {l : ℝ // 0 < l}, F l ≤ c_lin +
      if P_cond then (A ^ 2 + σ ^ 2) * δn else 2 * σ * A * κ / Real.sqrt (n : ℝ) := by
  intro δn κ
  have hκ_pos : 0 < κ := by
    have hμ0 : M.μ 0 ≤ ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ :=
      (M.summable_mu.le_tsum 0 fun _ _ ↦ M.mu_nonneg _).trans M.tsum_mu_le_integral_diag
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le M.mu_zero_pos hμ0)
  have hκ_sq : κ ^ 2 = ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ :=
    Real.sq_sqrt (integral_nonneg fun x ↦ HasMercerDecomposition.diag_nonneg x)
  split_ifs
  · have hdn_pos : 0 < δn := criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    refine ⟨⟨δn, hdn_pos⟩, ?_⟩
    have hR : kernelComplexity n M.μ δn ^ 2 / δn ≤ δn := by
      rw [kernelComplexity_criticalRadius, sq, mul_div_cancel_right₀ _ hdn_pos.ne']
    have hvar : σ ^ 2 * (kernelComplexity n M.μ δn ^ 2 / δn) ≤ σ ^ 2 * δn :=
      mul_le_mul_of_nonneg_left hR (sq_nonneg _)
    linarith [h_all ⟨δn, hdn_pos⟩]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let lam₂ : ℝ := σ * κ / (A * Real.sqrt (n : ℝ))
    have hlam₂_pos : 0 < lam₂ := div_pos (mul_pos hσ hκ_pos) (mul_pos hA hsq_pos)
    refine ⟨⟨lam₂, hlam₂_pos⟩, ?_⟩
    have hsum_le : ∑' j : ℕ, min lam₂ (M.μ j) ≤ κ ^ 2 :=
      ((summable_min_eigenvalue M.mu_nonneg M.summable_mu hlam₂_pos.le).tsum_le_tsum
        (fun _ ↦ min_le_right _ _) M.summable_mu).trans
        (M.tsum_mu_le_integral_diag.trans_eq hκ_sq.symm)
    have hR_bd : kernelComplexity n M.μ lam₂ ^ 2 / lam₂ ≤ κ ^ 2 / ((n : ℝ) * lam₂) := by
      rw [kernelComplexity_sq M.mu_nonneg hlam₂_pos.le, inv_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_right hsum_le (mul_nonneg (Nat.cast_nonneg n) hlam₂_pos.le)
    have heq : lam₂ * A ^ 2 + σ ^ 2 * (κ ^ 2 / ((n : ℝ) * lam₂)) =
        2 * σ * A * κ / Real.sqrt (n : ℝ) := by
      dsimp only [lam₂]
      have hn_eq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hσ.ne', hA.ne', hκ_pos.ne', hsq_pos.ne', hn_pos.ne']
      rw [hn_eq]
      ring
    have hvar := mul_le_mul_of_nonneg_left hR_bd (sq_nonneg σ)
    linarith [h_all ⟨lam₂, hlam₂_pos⟩]

/-- **Remark 4 (`\eqref{bound_simp}`, exact two-branch statement, lines 533–536)**: there exists a
regularization schedule attaining `\eqref{bound_simp}` when `‖gStar‖ > 0` and `σ > 0`. -/
theorem akrr_random_predRisk_wellSpecified_piecewise_le (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) =
      projLinearOrthL2 hX2 (hfStar.toLp fStar))
    (hpos : 0 < σ ∧ 0 < ‖gStar‖) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let κ := Real.sqrt (∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ)
    ∃ lam > 0, predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
      σ ^ 2 * ((d : ℝ) / (n : ℝ)) +
        if 1 / (2 * σ) * ‖gStar‖ ∈
            Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ)))
        then (‖gStar‖ ^ 2 + σ ^ 2) * δn
        else 2 * σ * ‖gStar‖ * κ / Real.sqrt (n : ℝ) := by
  intro δn κ
  obtain ⟨⟨lam, hlam⟩, hbd⟩ := piecewise_optimal_tradeoff H hn M
    (F := fun l : {l : ℝ // 0 < l} ↦ predRisk P X
      (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) l.1) fStar)
    (c_lin := σ ^ 2 * ((d : ℝ) / (n : ℝ))) hpos.1 hpos.2
    (1 / (2 * σ) * ‖gStar‖ ∈
      Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ))))
    (fun l ↦ by
      have hws := akrr_random_predRisk_wellSpecified_le H hn M hε hX_dist hX_full hfStar hX2
        hgStar l.2
      linarith)
  exact ⟨lam, hlam, hbd⟩

/-- **Remark 4 (standard KRR counterpart, line 538)**: under the stronger hypothesis `f* ∈ H_K`,
standard KRR satisfies `\eqref{bound_simp}` with `f*` replacing `Π_X^⊥ f*` and no `σ^2 d/n`. -/
theorem krr_random_predRisk_wellSpecified_piecewise_le (hn : 0 < n)
    (M : HasMercerDecomposition ρ H) {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    {gStar : H} (hgStar : (memLp_rkhs_of_mercer M gStar).toLp (⇑gStar) = hfStar.toLp fStar)
    (hpos : 0 < σ ∧ 0 < ‖gStar‖) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let κ := Real.sqrt (∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ)
    ∃ (lam : ℝ) (hlam : 0 < lam), predRisk P X
        (fun ω ↦ RKHS.krrEstimator H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) hlam)
        fStar ≤
      if 1 / (2 * σ) * ‖gStar‖ ∈
          Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ)))
      then (‖gStar‖ ^ 2 + σ ^ 2) * δn
      else 2 * σ * ‖gStar‖ * κ / Real.sqrt (n : ℝ) := by
  intro δn κ
  have hinf_le : ∀ l : {l : ℝ // 0 < l}, predRisk P X
      (fun ω ↦ RKHS.krrEstimator H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) l.2)
      fStar ≤ 0 + l.1 * ‖gStar‖ ^ 2 + σ ^ 2 * (kernelComplexity n M.μ l.1 ^ 2 / l.1) := by
    intro ⟨lam, hlam⟩
    have h1 := krr_random_predRisk_le H hn M hε hX_dist hfStar hlam
    have hbdd : BddBelow (Set.range fun f : H ↦
        predRisk P X (fun _ ↦ ⇑f) fStar + lam * ‖f‖ ^ 2) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨f, rfl⟩
      dsimp only
      rw [predRisk_def]
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg hlam.le (sq_nonneg _))
    have hzero : predRisk P X (fun _ ↦ ⇑gStar) fStar = 0 := by
      obtain ⟨hpred, -, -⟩ := predRisk_det_eq_integral hn hε.measurable_X hX_dist
        (memLp_rkhs_of_mercer M gStar) hfStar
      rw [hpred, ← norm_sq_toLp_sub (memLp_rkhs_of_mercer M gStar) hfStar, hgStar, sub_self,
        norm_zero, zero_pow two_ne_zero]
    have h2 : (⨅ f : H, predRisk P X (fun _ ↦ ⇑f) fStar + lam * ‖f‖ ^ 2) ≤
        lam * ‖gStar‖ ^ 2 := by
      refine (ciInf_le hbdd gStar).trans_eq ?_
      rw [hzero, zero_add]
    linarith
  obtain ⟨⟨lam, hlam⟩, hbd⟩ := piecewise_optimal_tradeoff H hn M
    (F := fun l : {l : ℝ // 0 < l} ↦ predRisk P X
      (fun ω ↦ RKHS.krrEstimator H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + ε ω i) l.2) fStar)
    hpos.1 hpos.2
    (1 / (2 * σ) * ‖gStar‖ ∈
      Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ))))
    hinf_le
  exact ⟨lam, hlam, by simpa only [zero_add] using hbd⟩

omit [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] in
private lemma exists_rkhs_coe_eq_of_mem_span_kernel {g : C(↥𝒳, ℝ)}
    (hg : g ∈ Submodule.span ℝ {f : C(↥𝒳, ℝ) | ∃ x, ⇑f = fun y ↦ RKHS.kernel H x y 1}) :
    ∃ f : H, (⇑f : ↥𝒳 → ℝ) = ⇑g := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
      rcases hu with ⟨x, hxu⟩
      refine ⟨RKHS.kerFun H x 1, funext fun y ↦ ?_⟩
      rw [hxu, RKHS.kerFun_apply]
      exact (isScalarIdKernel_self H).symm y x
  | zero =>
      exact ⟨0, funext fun x ↦ by rw [RKHS.coe_zero]; rfl⟩
  | add u v _ _ ihu ihv =>
      obtain ⟨f₁, hf₁⟩ := ihu
      obtain ⟨f₂, hf₂⟩ := ihv
      refine ⟨f₁ + f₂, funext fun x ↦ ?_⟩
      rw [RKHS.coe_add, Pi.add_apply, hf₁, hf₂, ContinuousMap.coe_add, Pi.add_apply]
  | smul a u _ ihu =>
      obtain ⟨f₁, hf₁⟩ := ihu
      refine ⟨a • f₁, funext fun x ↦ ?_⟩
      rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hf₁, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul]

/-- Every continuous function on a compact space is in `L²(ρ)` under any finite measure `ρ`. -/
theorem memLp_continuous_of_compact {ρ : Measure ↥𝒳} [IsFiniteMeasure ρ] [CompactSpace ↥𝒳]
    (h : C(↥𝒳, ℝ)) :
    MemLp (⇑h) 2 ρ := by
  by_cases hE : Nonempty ↥𝒳
  · obtain ⟨C, hC⟩ :=
      CompactSpace.isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
    exact MemLp.of_bound h.continuous.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ hC x (Set.mem_univ x))
  · exact MemLp.of_bound h.continuous.aestronglyMeasurable 0
      (ae_of_all _ fun x ↦ False.elim (hE ⟨x⟩))

/-- **Remark `rem_bd_appro` (lines 542–549)**: when `𝒳` is compact, the kernel is universal
(`TauCeti.IsUniversalKernel`), and `Π_X^⊥ f*` agrees in `L²(ρ)` with a continuous function on
`𝒳`, for any `ε > 0` there exists `f_ε ∈ H` achieving `ε` approximation error uniformly for all
`λ > 0`. -/
theorem akrr_random_predRisk_universal_le [CompactSpace ↥𝒳] (hn : 0 < n)
    (M : HasMercerDecomposition ρ H)
    (hU : TauCeti.IsUniversalKernel (fun x y : ↥𝒳 ↦ RKHS.kernel H x y 1))
    {X : Fin n → Ω → ↥𝒳} {εn : Ω → Fin n → ℝ} {σ : ℝ}
    (hεn : IsCondZeroMeanVarNoise P X εn σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {hCont : C(↥𝒳, ℝ)} (hhCont_mem : MemLp (⇑hCont) 2 ρ)
    (hhCont : hhCont_mem.toLp ⇑hCont = projLinearOrthL2 hX2 (hfStar.toLp fStar))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ fEps : H, ∀ {lam : ℝ}, 0 < lam →
      predRisk P X
          (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + εn ω i) lam) fStar ≤
        eps + lam * ‖fEps‖ ^ 2 + σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) +
          σ ^ 2 * ((d : ℝ) / (n : ℝ)) := by
  have hprob : IsProbabilityMeasure ρ := by
    rw [← hX_dist ⟨0, hn⟩]
    exact (Measure.isProbabilityMeasure_map_iff
      (hεn.measurable_X ⟨0, hn⟩).aemeasurable).mpr inferInstance
  have hdense := (TauCeti.isUniversalKernel_def (fun x y : ↥𝒳 ↦ RKHS.kernel H x y 1)).mp hU
  obtain ⟨g, hg_ball, hg_mem⟩ :=
    Metric.dense_iff.mp hdense hCont (Real.sqrt eps) (Real.sqrt_pos.mpr heps)
  have hg_dist : dist g hCont < Real.sqrt eps := Metric.mem_ball.mp hg_ball
  obtain ⟨fEps, hfEps_eq⟩ := exists_rkhs_coe_eq_of_mem_span_kernel H hg_mem
  refine ⟨fEps, fun {lam} hlam ↦ ?_⟩
  have hL2_le :
      ‖projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M fEps).toLp (⇑fEps) - hfStar.toLp fStar)‖ ^ 2 ≤
        eps := by
    let fL2 := (memLp_rkhs_of_mercer M fEps).toLp (⇑fEps)
    let hL2 := hhCont_mem.toLp ⇑hCont
    have hdiff_eq : projLinearOrthL2 hX2 (fL2 - hfStar.toLp fStar) =
        projLinearOrthL2 hX2 (fL2 - hL2) := by
      rw [map_sub, map_sub]
      dsimp only [hL2]
      rw [hhCont, projLinearOrthL2_idempotent]
    have hproj_norm : ‖projLinearOrthL2 hX2 (fL2 - hL2)‖ ≤ ‖fL2 - hL2‖ := by
      have h1 := (projLinearOrthL2 hX2).le_opNorm (fL2 - hL2)
      have h2 : ‖projLinearOrthL2 hX2‖ ≤ 1 :=
        Submodule.starProjection_norm_le (K := (linearSpanL2 hX2)ᗮ)
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
    have hfh_sq : ‖fL2 - hL2‖ ^ 2 ≤ eps := by
      rw [norm_sq_toLp_sub (memLp_rkhs_of_mercer M fEps) hhCont_mem]
      have hpw : ∀ x : ↥𝒳, (fEps x - hCont x) ^ 2 ≤ eps := fun x ↦ by
        have hdx : |fEps x - hCont x| ≤ Real.sqrt eps := by
          have h1 : dist (g x) (hCont x) ≤ dist g hCont := ContinuousMap.dist_apply_le_dist x
          have h2 : g x = fEps x := by rw [← hfEps_eq]
          rw [Real.dist_eq, h2] at h1
          exact h1.trans hg_dist.le
        calc (fEps x - hCont x) ^ 2 = |fEps x - hCont x| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt eps) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdx 2
          _ = eps := Real.sq_sqrt heps.le
      calc ∫ x : ↥𝒳, (fEps x - hCont x) ^ 2 ∂ρ
          ≤ ∫ _x : ↥𝒳, eps ∂ρ :=
            integral_mono ((memLp_rkhs_of_mercer M fEps).sub hhCont_mem).integrable_sq
              (integrable_const eps) hpw
        _ = eps := by simp [measureReal_def]
    calc ‖projLinearOrthL2 hX2 (fL2 - hfStar.toLp fStar)‖ ^ 2
        = ‖projLinearOrthL2 hX2 (fL2 - hL2)‖ ^ 2 := by rw [hdiff_eq]
      _ ≤ ‖fL2 - hL2‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hproj_norm 2
      _ ≤ eps := hfh_sq
  have hinf_le :
      (⨅ p : EuclideanSpace ℝ (Fin d) × H,
        predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ + p.2 x) fStar +
          lam * ‖p.2‖ ^ 2) ≤ eps + lam * ‖fEps‖ ^ 2 := by
    rw [iInf_predRisk_eq_iInf_projLinearOrthL2 hn H M hεn.measurable_X hX_dist hX2 hfStar hlam.le]
    have hbdd : BddBelow (Set.range fun f : H ↦
        ‖projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M f).toLp (⇑f) - hfStar.toLp fStar)‖ ^ 2 +
          lam * ‖f‖ ^ 2) := ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
    exact (ciInf_le hbdd fEps).trans (add_le_add hL2_le le_rfl)
  have hthm3 := akrr_random_predRisk_le H hn M hεn hX_dist hX_full hfStar hX2 hlam
  linarith

/-- **Remark 5 (`rem_bd_appro`, piecewise counterpart of `\eqref{bound_simp}`, line 548)**:
universal kernels on compact domains yield the same two-branch rate as `\eqref{bound_simp}` with
`f_ε` replacing `Π_X^⊥ f*` plus `ε`. -/
theorem akrr_random_predRisk_universal_piecewise_le [CompactSpace ↥𝒳] (hn : 0 < n)
    (M : HasMercerDecomposition ρ H)
    (hU : TauCeti.IsUniversalKernel (fun x y : ↥𝒳 ↦ RKHS.kernel H x y 1))
    {X : Fin n → Ω → ↥𝒳} {εn : Ω → Fin n → ℝ} {σ : ℝ}
    (hεn : IsCondZeroMeanVarNoise P X εn σ) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec)
    {fStar : ↥𝒳 → ℝ} (hfStar : MemLp fStar 2 ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {hCont : C(↥𝒳, ℝ)} (hhCont_mem : MemLp (⇑hCont) 2 ρ)
    (hhCont : hhCont_mem.toLp ⇑hCont = projLinearOrthL2 hX2 (hfStar.toLp fStar))
    {eps : ℝ} (heps : 0 < eps) (hσ : 0 < σ) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let κ := Real.sqrt (∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ)
    ∃ fEps : H, ∃ lam > 0, predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + εn ω i) lam) fStar ≤
      eps + σ ^ 2 * ((d : ℝ) / (n : ℝ)) +
        if 1 / (2 * σ) * ‖fEps‖ ∈
            Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ)))
        then (‖fEps‖ ^ 2 + σ ^ 2) * δn
        else 2 * σ * ‖fEps‖ * κ / Real.sqrt (n : ℝ) := by
  intro δn κ
  have heps2 : 0 < eps / 2 := half_pos heps
  obtain ⟨fEps, hfEps⟩ := akrr_random_predRisk_universal_le H hn M hU hεn hX_dist hX_full hfStar
    hX2 hhCont_mem hhCont heps2
  refine ⟨fEps, ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg fEps) with h0 | hf_pos
  · let κ2 := ∫ x : ↥𝒳, RKHS.kernel H x x 1 ∂ρ
    let lam := max 1 (2 * σ ^ 2 * κ2 / ((n : ℝ) * eps))
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsum_le : ∑' j : ℕ, min lam (M.μ j) ≤ κ2 :=
      ((summable_min_eigenvalue M.mu_nonneg M.summable_mu hlam.le).tsum_le_tsum
        (fun _ ↦ min_le_right _ _) M.summable_mu).trans M.tsum_mu_le_integral_diag
    have hR_bd : kernelComplexity n M.μ lam ^ 2 / lam ≤ κ2 / ((n : ℝ) * lam) := by
      rw [kernelComplexity_sq M.mu_nonneg hlam.le, inv_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_right hsum_le (mul_nonneg (Nat.cast_nonneg n) hlam.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlam_ge : 2 * σ ^ 2 * κ2 / ((n : ℝ) * eps) ≤ lam := le_max_right _ _
    have hmul_le : 2 * σ ^ 2 * κ2 ≤ lam * ((n : ℝ) * eps) :=
      (div_le_iff₀ (mul_pos hn_pos heps)).mp hlam_ge
    have hvar_le : σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) ≤ eps / 2 := by
      have h1 : σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam) ≤
          (σ ^ 2 * κ2) / ((n : ℝ) * lam) := by
        calc σ ^ 2 * (kernelComplexity n M.μ lam ^ 2 / lam)
            ≤ σ ^ 2 * (κ2 / ((n : ℝ) * lam)) :=
              mul_le_mul_of_nonneg_left hR_bd (sq_nonneg σ)
          _ = (σ ^ 2 * κ2) / ((n : ℝ) * lam) := (mul_div_assoc _ _ _).symm
      refine h1.trans ((div_le_iff₀ (mul_pos hn_pos hlam)).mpr ?_)
      linarith
    have hstep := hfEps hlam
    rw [← h0] at hstep
    have hdn_nn : 0 ≤ δn :=
      (criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos).le
    have hite_nn : 0 ≤ (if 1 / (2 * σ) * ‖fEps‖ ∈
          Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ)))
        then (‖fEps‖ ^ 2 + σ ^ 2) * δn
        else 2 * σ * ‖fEps‖ * κ / Real.sqrt (n : ℝ)) := by
      split_ifs <;> positivity
    exact ⟨lam, hlam, by linarith⟩
  · obtain ⟨⟨lam, hlam⟩, hbd⟩ := piecewise_optimal_tradeoff H hn M
      (F := fun l : {l : ℝ // 0 < l} ↦ predRisk P X
        (fun ω ↦ akrrPred H (fun i ↦ X i ω) (fun i ↦ fStar (X i ω) + εn ω i) l.1) fStar)
      (c_lin := eps / 2 + σ ^ 2 * ((d : ℝ) / (n : ℝ))) hσ hf_pos
      (1 / (2 * σ) * ‖fEps‖ ∈
        Set.Icc (δn * Real.sqrt (n : ℝ) / κ) (κ / (δn * Real.sqrt (n : ℝ))))
      (fun l ↦ by linarith [hfEps l.2])
    exact ⟨lam, hlam, by linarith⟩

end WellSpecifiedAndUniversal

end Papers.arxiv_2605_11806
