module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10575.ParabolicAndFixedPoint
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import TauCeti.Analysis.Complex.Poisson.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shadowing for Composition Operators on $H^p(\mathbb{D})$ ($1 \le p \le \infty$)

This module formalizes Section 4 of `arXiv:2603.10575v2` under standard Lean axioms, establishing
failure of the positive shadowing property for composition operators on $H^\infty(\mathbb{D})$
(`TauCeti.boundedHolomorphicFunctions`) and on $H^p(\mathbb{D})$ ($1 \le p < \infty$,
`Complex.DiskHardySpace p`) for holomorphic self-maps with an interior fixed point and for
parabolic linear fractional self-maps.

## Main declarations

- `diskOpens`, `hInfCompOp`, `hInfCompOp_apply`, `hInfCompOp_pow_apply`,
  `hInfCompOp_not_hasPositiveShadowing`: composition operators on $H^\infty(\mathbb{D})$ and
  Proposition 4.1 (every composition operator on $H^\infty(\mathbb{D})$ fails positive shadowing).
- `diskHardySpace_norm_apply_le`: sharp $H^p(\mathbb{D})$ pointwise growth estimate
  $\|f(z)\| \le \|f\|_p / (1 - |z|^2)^{1/p}$ (`\eqref{pointwiseHp}`).
- `diskHardy_compOp_not_hasPositiveShadowing_of_fixedPt`,
  `lftDiskHardyCompOp_not_hasPositiveShadowing_of_fixedPt`,
  `lftDiskHardyCompOp_not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX`: Theorem 4.2 (failure
  of positive shadowing on $H^p(\mathbb{D})$ for self-maps with an interior fixed point, hence for
  `EA`, `HNA II`, and `LOX`).
- `parabolicForm_diskHardy_not_hasPositiveShadowing`,
  `IsParabolic.diskHardy_not_hasPositiveShadowing`: prove failure of positive shadowing for both
  `PA` and `PNA` across all $1 \le p < \infty$, covering Theorem 4.3
  and resolving Question 1 (`PA` on $H^1(\mathbb{D})$) in the negative.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`, Section 4,
lines 686–779):
- Proposition 4.1 (`Arquivo_corrigido.tex:698-699`): `hInfCompOp_not_hasPositiveShadowing`.
- Equation `\eqref{pointwiseHp}` (`Arquivo_corrigido.tex:714`): `diskHardySpace_norm_apply_le`.
- Theorem 4.2 (`Arquivo_corrigido.tex:719-721`):
  `diskHardy_compOp_not_hasPositiveShadowing_of_fixedPt` and its linear fractional corollaries.
- Theorem 4.3 (`\label{Teo para H^p's}`, `Arquivo_corrigido.tex:727-732`) and Open Question 1
  (`Arquivo_corrigido.tex:770-772`): `parabolicForm_diskHardy_not_hasPositiveShadowing` and
  `IsParabolic.diskHardy_not_hasPositiveShadowing` prove failure of positive shadowing for both
  `PA` and `PNA` across all $1 \le p < \infty$, covering Theorem 4.3 and resolving Question 1
  (`PA` on $H^1(\mathbb{D})$) in the negative.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ComplexConjugate

/-! ### Shadowing failure on $H^\infty(\mathbb{D})$ (Proposition 4.1) -/

/-- The open unit disk `Metric.ball (0 : ℂ) 1` as a `TopologicalSpace.Opens ℂ`. -/
@[expose] def diskOpens : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

/-- Bounded composition operator `C_φ` on `H^∞(𝔻)` induced by a holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1`. -/
def hInfCompOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    TauCeti.boundedHolomorphicFunctions ℂ diskOpens →L[ℂ]
      TauCeti.boundedHolomorphicFunctions ℂ diskOpens :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        TauCeti.BoundedHolomorphicFunctions.of diskOpens
          (TauCeti.BoundedHolomorphicFunctions.extend f ∘ φ)
          ((TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).comp hφ hmaps)
          ‖f‖
          (fun z _ ↦ TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f (φ z))
      map_add' := fun f g ↦ Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        have hz : φ z.1 ∈ diskOpens := hmaps z.2
        simp only [Submodule.coe_add, add_apply, TauCeti.BoundedHolomorphicFunctions.of_apply,
          Function.comp_apply]
        rw [TauCeti.BoundedHolomorphicFunctions.extend_apply (f + g) (⟨φ z.1, hz⟩ : diskOpens),
          TauCeti.BoundedHolomorphicFunctions.extend_apply f (⟨φ z.1, hz⟩ : diskOpens),
          TauCeti.BoundedHolomorphicFunctions.extend_apply g (⟨φ z.1, hz⟩ : diskOpens),
          Submodule.coe_add, add_apply])
      map_smul' := fun c f ↦ Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        have hz : φ z.1 ∈ diskOpens := hmaps z.2
        simp only [RingHom.id_apply, SetLike.val_smul, smul_apply,
          TauCeti.BoundedHolomorphicFunctions.of_apply, Function.comp_apply]
        rw [TauCeti.BoundedHolomorphicFunctions.extend_apply (c • f) (⟨φ z.1, hz⟩ : diskOpens),
          TauCeti.BoundedHolomorphicFunctions.extend_apply f (⟨φ z.1, hz⟩ : diskOpens),
          SetLike.val_smul, smul_apply]) }
    1
    (fun f ↦ by
      rw [one_mul, ← Submodule.norm_coe]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [TauCeti.BoundedHolomorphicFunctions.of_apply, Function.comp_apply]
      exact TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f (φ z.1))

/-- Definitional expansion of `hInfCompOp`. -/
theorem hInfCompOp_def {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : TauCeti.boundedHolomorphicFunctions ℂ diskOpens) :
    hInfCompOp hφ hmaps f =
      TauCeti.BoundedHolomorphicFunctions.of diskOpens
        (TauCeti.BoundedHolomorphicFunctions.extend f ∘ φ)
        ((TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend f).comp hφ hmaps)
        ‖f‖
        (fun z _ ↦ TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le f (φ z)) := by
  dsimp only [hInfCompOp]
  rw [LinearMap.mkContinuous_apply]
  rfl

@[simp]
theorem hInfCompOp_apply {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : TauCeti.boundedHolomorphicFunctions ℂ diskOpens) (z : diskOpens) :
    ((hInfCompOp hφ hmaps f : diskOpens →ᵇ ℂ) z) =
      TauCeti.BoundedHolomorphicFunctions.extend f (φ z.1) := by
  rw [hInfCompOp_def, TauCeti.BoundedHolomorphicFunctions.of_apply]
  rfl

@[simp]
theorem hInfCompOp_pow_apply {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (f : TauCeti.boundedHolomorphicFunctions ℂ diskOpens) (z : diskOpens) :
    (((hInfCompOp hφ hmaps ^ n) f : diskOpens →ᵇ ℂ) z) =
      TauCeti.BoundedHolomorphicFunctions.extend f ((φ^[n]) z.1) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq,
      ← TauCeti.BoundedHolomorphicFunctions.extend_apply]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, hInfCompOp_apply,
      TauCeti.BoundedHolomorphicFunctions.extend_apply _ (⟨φ z.1, hmaps z.2⟩ : diskOpens),
      ih ⟨φ z.1, hmaps z.2⟩, Function.iterate_succ_apply]

private def oneHInf : TauCeti.boundedHolomorphicFunctions ℂ diskOpens :=
  TauCeti.BoundedHolomorphicFunctions.of diskOpens (fun _ ↦ (1 : ℂ))
    (differentiableOn_const 1) 1 (fun _ _ ↦ by simp)

private lemma oneHInf_apply (z : diskOpens) : (oneHInf : diskOpens →ᵇ ℂ) z = 1 := by
  dsimp only [oneHInf]
  rw [TauCeti.BoundedHolomorphicFunctions.of_apply]

private lemma norm_oneHInf_le : ‖oneHInf‖ ≤ 1 := by
  rw [← Submodule.norm_coe]
  exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    simp [oneHInf_apply]

private lemma hInfCompOp_oneHInf {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    hInfCompOp hφ hmaps oneHInf = oneHInf := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun z ↦ ?_)
  rw [hInfCompOp_apply,
    TauCeti.BoundedHolomorphicFunctions.extend_apply oneHInf (⟨φ z.1, hmaps z.2⟩ : diskOpens),
    oneHInf_apply, oneHInf_apply]

/-- Proposition 4.1 (`Arquivo_corrigido.tex:698-699`): Every composition operator on
$H^\infty(\mathbb{D})$ induced by a holomorphic self-map of `Metric.ball (0 : ℂ) 1` fails
positive shadowing. -/
theorem hInfCompOp_not_hasPositiveShadowing {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ¬ HasPositiveShadowing (hInfCompOp hφ hmaps) := by
  let T := hInfCompOp hφ hmaps
  let z0 : diskOpens := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  refine not_hasPositiveShadowing_of_forall_delta zero_lt_one fun δ hδ ↦ ?_
  let x : ℕ → TauCeti.boundedHolomorphicFunctions ℂ diskOpens :=
    fun n ↦ (((n : ℝ) * δ / 2 : ℝ) : ℂ) • oneHInf
  refine ⟨x, fun n ↦ ?_, fun g ↦ ?_⟩
  · have hstep : T (x n) - x (n + 1) = ((-(δ / 2) : ℝ) : ℂ) • oneHInf := by
      have hcast : (((n : ℝ) * δ / 2 - ((n + 1 : ℕ) : ℝ) * δ / 2 : ℝ) : ℂ) =
          ((-(δ / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      dsimp only [x, T]
      rw [map_smul, hInfCompOp_oneHInf, ← sub_smul, ← Complex.ofReal_sub, hcast]
    rw [hstep, norm_smul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (half_pos hδ).le]
    calc
      δ / 2 * ‖oneHInf‖ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left norm_oneHInf_le (half_pos hδ).le
      _ ≤ δ := by linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt (2 * (‖g‖ + 1) / δ)
    let n : ℕ := max m 1
    have hlt_n : 2 * (‖g‖ + 1) / δ < (n : ℝ) := hm.trans_le (Nat.cast_le.mpr (le_max_left m 1))
    have h1lt : 1 < (n : ℝ) * δ / 2 - ‖g‖ := by
      have hmul : 2 * (‖g‖ + 1) < (n : ℝ) * δ := by
        rwa [div_lt_iff₀ hδ] at hlt_n
      linarith
    have hpt : (n : ℝ) * δ / 2 - ‖g‖ ≤ ‖(T ^ n) g - x n‖ := by
      have hval : ((x n - (T ^ n) g : diskOpens →ᵇ ℂ) z0) =
          (((n : ℝ) * δ / 2 : ℝ) : ℂ) -
            TauCeti.BoundedHolomorphicFunctions.extend g ((φ^[n]) z0.1) := by
        simp [x, T, oneHInf_apply]
      have hle_pt : ‖((x n - (T ^ n) g : diskOpens →ᵇ ℂ) z0)‖ ≤ ‖(T ^ n) g - x n‖ := by
        rw [norm_sub_rev, ← Submodule.norm_coe, Submodule.coe_sub]
        exact BoundedContinuousFunction.norm_coe_le_norm _ z0
      have htri : (n : ℝ) * δ / 2 - ‖g‖ ≤ ‖((x n - (T ^ n) g : diskOpens →ᵇ ℂ) z0)‖ := by
        have hnn : 0 ≤ (n : ℝ) * δ / 2 := by positivity
        have h1 : (n : ℝ) * δ / 2 - ‖TauCeti.BoundedHolomorphicFunctions.extend g ((φ^[n]) z0.1)‖ ≤
            ‖(((n : ℝ) * δ / 2 : ℝ) : ℂ) -
              TauCeti.BoundedHolomorphicFunctions.extend g ((φ^[n]) z0.1)‖ := by
          have hnorm : ‖(((n : ℝ) * δ / 2 : ℝ) : ℂ)‖ = (n : ℝ) * δ / 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
          linarith [norm_sub_norm_le (((n : ℝ) * δ / 2 : ℝ) : ℂ)
            (TauCeti.BoundedHolomorphicFunctions.extend g ((φ^[n]) z0.1))]
        have h2 := TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le g ((φ^[n]) z0.1)
        linarith [hval ▸ h1]
      exact htri.trans hle_pt
    exact ⟨n, h1lt.trans_le hpt⟩

/-! ### Pointwise growth bound on $H^p(\mathbb{D})$ (`\eqref{pointwiseHp}`) -/

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

private lemma circleAverage_eq_integral_circleChar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
    dsimp only
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, add_zero])

private lemma norm_rpow_le_planarPoissonIntegral {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {p R : ℝ} (hp : 1 ≤ p)
    (hR0 : 0 < R) (hR1 : R < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    ‖g w‖ ^ p ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖g ζ‖ ^ p) 0 R w := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hgcl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) :=
    ⟨hg.mono (ball_subset_ball hR1.le),
      hg.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR1))⟩
  let K : AddCircle (1 : ℝ) → ℝ :=
    fun θ ↦ poissonKernel 0 w ((R : ℂ) * PolydiscHardyCore.circleChar θ)
  let F : AddCircle (1 : ℝ) → ℂ :=
    fun θ ↦ g ((R : ℂ) * PolydiscHardyCore.circleChar θ)
  have hmem_sph : ∀ θ : AddCircle (1 : ℝ),
      (R : ℂ) * PolydiscHardyCore.circleChar θ ∈ sphere (0 : ℂ) |R| := fun θ ↦ by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      PolydiscHardyCore.norm_circleChar, mul_one]
  have hK_nn : ∀ θ, 0 ≤ K θ := fun _ ↦ TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact (mem_ball_zero_iff.mp hw).le)
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_of_pos hR0] using sphere_disjoint_ball) hw)).comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem_sph
  have hF_cont : Continuous F := hg.continuousOn.comp_continuous
    (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hR0.le hR1)
  let μ : Measure (AddCircle (1 : ℝ)) :=
    PolydiscHardyCore.unitCircleMeasure.withDensity (fun θ ↦ ENNReal.ofReal (K θ))
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall hK_nn),
      ← circleAverage_eq_integral_circleChar (poissonKernel 0 w) R,
      TauCeti.circleAverage_poissonKernel (by simpa [abs_of_pos hR0] using hw),
      ENNReal.ofReal_one]⟩
  have hgw_eq : g w = ∫ θ, F θ ∂μ := by
    rw [← hgcl.circleAverage_poissonKernel_smul hw,
      circleAverage_eq_integral_circleChar (poissonKernel 0 w • g) R,
      integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
      dsimp only [Pi.smul_apply, K, F]
      rw [ENNReal.toReal_ofReal (hK_nn θ)]
      rfl)
  have hF1 : Integrable (fun θ ↦ ‖F θ‖) μ :=
    hF_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFp : Integrable (fun θ ↦ ‖F θ‖ ^ p) μ :=
    (hF_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hjensen := Complex.DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) hF1 hFp
  refine ((Real.rpow_le_rpow (norm_nonneg _) (hgw_eq ▸ norm_integral_le_integral_norm _)
    hp0.le).trans hjensen).trans_eq ?_
  rw [TauCeti.planarPoissonIntegral_def,
    circleAverage_eq_integral_circleChar (poissonKernel 0 w • fun ζ ↦ ‖g ζ‖ ^ p) R,
    integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
    dsimp only [Pi.smul_apply, K, F]
    rw [ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]
    rfl)

private lemma one_sub_star_mul_mem_slitPlane {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - star z * w ∈ Complex.slitPlane := by
  left
  have hmul : ‖star z * w‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg z, norm_nonneg w, mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw]
  have hre := Complex.re_le_norm (star z * w)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Sharp pointwise interior growth estimate `\eqref{pointwiseHp}` (`Arquivo_corrigido.tex:714`)
on `Complex.DiskHardySpace p`: `‖f z‖ ≤ ‖f‖ / (1 - ‖z‖ ^ 2) ^ (1 / p)` for `z ∈ ball 0 1`. -/
theorem diskHardySpace_norm_apply_le (p : ℝ) [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖f‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let h : ℂ → ℂ := fun w ↦ (1 - star z * w) ^ ((2 / p : ℝ) : ℂ) * f w
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hslit := one_sub_star_mul_mem_slitPlane hz hw
    have hpow : DifferentiableAt ℂ (fun u : ℂ ↦ (1 - star z * u) ^ ((2 / p : ℝ) : ℂ)) w :=
      ((differentiableAt_const 1).sub
        ((differentiableAt_const (star z)).mul differentiableAt_id)).cpow_const hslit
    exact (hpow.differentiableWithinAt).mul (f.differentiableOn w hw)
  have hhz_pow : ‖h z‖ ^ p = (1 - ‖z‖ ^ 2) ^ 2 * ‖f z‖ ^ p := by
    have h1zz : 1 - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']
      push_cast
      ring
    have hpow_norm : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ ((2 / p : ℝ) : ℂ)‖ =
        (1 - ‖z‖ ^ 2) ^ (2 / p) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos h1z, Complex.ofReal_re]
    dsimp only [h]
    rw [h1zz, norm_mul, hpow_norm, Real.mul_rpow (Real.rpow_nonneg h1z.le _) (norm_nonneg _),
      ← Real.rpow_mul h1z.le, div_mul_cancel₀ 2 hp0.ne', Real.rpow_two]
  let C : ℝ → ℝ := fun R ↦
    (R ^ 2 - ‖z‖ ^ 2) * (1 + (1 - R ^ 2) * (1 - ‖z‖ ^ 2) / (R - ‖z‖) ^ 2)
  have hC_lim : Tendsto (fun R : ℝ ↦ C R * Complex.DiskHardySpace.radialMean p f R)
      (𝓝[<] (1 : ℝ)) (𝓝 ((1 - ‖z‖ ^ 2) * ‖f‖ ^ p)) := by
    have hsub_ne : (1 - ‖z‖) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hznorm).ne'
    have hC_at : ContinuousAt C 1 := by
      have hden : ContinuousAt (fun R : ℝ ↦ (R - ‖z‖) ^ 2) 1 :=
        (continuousAt_id.sub continuousAt_const).pow 2
      have hnum : ContinuousAt (fun R : ℝ ↦ (1 - R ^ 2) * (1 - ‖z‖ ^ 2)) 1 :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const
      exact ((continuousAt_id.pow 2).sub continuousAt_const).mul
        (continuousAt_const.add (hnum.div hden (by simpa using hsub_ne)))
    have hC_val : C 1 = 1 - ‖z‖ ^ 2 := by
      dsimp only [C]
      ring
    have hC_tend : Tendsto C (𝓝[<] (1 : ℝ)) (𝓝 (1 - ‖z‖ ^ 2)) :=
      hC_val ▸ (hC_at.tendsto.mono_left nhdsWithin_le_nhds)
    exact hC_tend.mul (Complex.DiskHardySpace.tendsto_radialMean f)
  have hmain_le : (1 - ‖z‖ ^ 2) ^ 2 * ‖f z‖ ^ p ≤ (1 - ‖z‖ ^ 2) * ‖f‖ ^ p := by
    refine ge_of_tendsto hC_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hznorm] with R ⟨hR_lo, hR1⟩
    have hR0 : 0 < R := (norm_nonneg z).trans_lt hR_lo
    have hwR : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hR_lo
    have hsph_ball : sphere (0 : ℂ) |R| ⊆ Metric.ball (0 : ℂ) 1 := by
      rw [abs_of_pos hR0]
      exact sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
    have hci_h : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ * ‖h ζ‖ ^ p) 0 R := by
      have hpow : ContinuousOn (fun ζ ↦ ‖h ζ‖ ^ p) (sphere (0 : ℂ) |R|) :=
        (hh_diff.continuousOn.mono hsph_ball).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
      exact hpow.circleIntegrable'.continuousOn_smul
        (TauCeti.continuousOn_poissonKernel
          (Set.disjoint_right.mp (by simpa [abs_of_pos hR0] using sphere_disjoint_ball) hwR))
    have hci_f : CircleIntegrable (fun ζ ↦ ‖f ζ‖ ^ p) 0 R :=
      ((f.continuousOn.mono hsph_ball).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).circleIntegrable'
    have hpt_le : ∀ ζ ∈ sphere (0 : ℂ) |R|,
        poissonKernel 0 z ζ * ‖h ζ‖ ^ p ≤ C R * ‖f ζ‖ ^ p := fun ζ hζ ↦ by
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR0] using hζ
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := hsph_ball hζ
      have hne : 1 - star z * ζ ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_star_mul_mem_slitPlane hz hζ_ball)
      have hcpow_norm : ‖(1 - star z * ζ) ^ ((2 / p : ℝ) : ℂ)‖ =
          ‖1 - star z * ζ‖ ^ (2 / p) := by
        rw [Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          Real.exp_zero, div_one]
      have hhζ_pow : ‖h ζ‖ ^ p = ‖1 - star z * ζ‖ ^ 2 * ‖f ζ‖ ^ p := by
        dsimp only [h]
        rw [norm_mul, hcpow_norm, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
          (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ 2 hp0.ne',
          Real.rpow_two]
      have hsub_pos : 0 < R - ‖z‖ := sub_pos.mpr hR_lo
      have hdist_ge : R - ‖z‖ ≤ ‖ζ - z‖ := by
        rw [← hζR]
        exact norm_sub_norm_le ζ z
      have hζz_pos : 0 < ‖ζ - z‖ := hsub_pos.trans_le hdist_ge
      have hns_eq : ‖1 - star z * ζ‖ ^ 2 = ‖ζ - z‖ ^ 2 + (1 - R ^ 2) * (1 - ‖z‖ ^ 2) := by
        rw [Complex.sq_norm, Complex.sq_norm, ← hζR, Complex.sq_norm, Complex.sq_norm]
        simp [Complex.normSq_apply]
        ring
      have h1R : 0 ≤ 1 - R ^ 2 := by nlinarith
      have hratio_le : ‖1 - star z * ζ‖ ^ 2 / ‖ζ - z‖ ^ 2 ≤
          1 + (1 - R ^ 2) * (1 - ‖z‖ ^ 2) / (R - ‖z‖) ^ 2 := by
        rw [hns_eq, add_div, div_self (pow_ne_zero 2 hζz_pos.ne')]
        refine add_le_add_right ?_ 1
        exact div_le_div_of_nonneg_left (mul_nonneg h1R h1z.le) (sq_pos_of_pos hsub_pos)
          (pow_le_pow_left₀ hsub_pos.le hdist_ge 2)
      have hR2_z2 : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hker_eq : poissonKernel 0 z ζ * ‖h ζ‖ ^ p =
          ((R ^ 2 - ‖z‖ ^ 2) * (‖1 - star z * ζ‖ ^ 2 / ‖ζ - z‖ ^ 2)) * ‖f ζ‖ ^ p := by
        rw [poissonKernel_def, sub_zero, sub_zero, hζR, hhζ_pow]
        ring
      rw [hker_eq]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio_le hR2_z2) (Real.rpow_nonneg (norm_nonneg _) _)
    have hmono : Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖h ζ‖ ^ p) 0 R ≤
        Real.circleAverage (fun ζ ↦ C R * ‖f ζ‖ ^ p) 0 R :=
      Real.circleAverage_mono hci_h (hci_f.const_mul (C R)) hpt_le
    have hradial_eq : Complex.DiskHardySpace.radialMean p f R =
        Real.circleAverage (fun ζ ↦ ‖f ζ‖ ^ p) 0 R := by
      rw [circleAverage_eq_integral_circleChar, Complex.DiskHardySpace.radialMean_def]
    calc
      (1 - ‖z‖ ^ 2) ^ 2 * ‖f z‖ ^ p = ‖h z‖ ^ p := hhz_pow.symm
      _ ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖h ζ‖ ^ p) 0 R z :=
        norm_rpow_le_planarPoissonIntegral hh_diff hp hR0 hR1 hwR
      _ = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖h ζ‖ ^ p) 0 R := by
        rw [TauCeti.planarPoissonIntegral_def]; rfl
      _ ≤ Real.circleAverage (fun ζ ↦ C R * ‖f ζ‖ ^ p) 0 R := hmono
      _ = C R * Complex.DiskHardySpace.radialMean p f R := by
        rw [hradial_eq, Real.circleAverage_def, Real.circleAverage_def,
          intervalIntegral.integral_const_mul, smul_eq_mul, smul_eq_mul]
        ring
  have hdiv : ‖f z‖ ^ p ≤ ‖f‖ ^ p / (1 - ‖z‖ ^ 2) := by
    have hsq : 0 < (1 - ‖z‖ ^ 2) ^ 2 := sq_pos_of_pos h1z
    have h1 := (div_le_div_iff_of_pos_right hsq).mpr hmain_le
    have hL : (1 - ‖z‖ ^ 2) ^ 2 * ‖f z‖ ^ p / (1 - ‖z‖ ^ 2) ^ 2 = ‖f z‖ ^ p := by
      field_simp [h1z.ne']
    have hR : (1 - ‖z‖ ^ 2) * ‖f‖ ^ p / (1 - ‖z‖ ^ 2) ^ 2 = ‖f‖ ^ p / (1 - ‖z‖ ^ 2) := by
      field_simp [h1z.ne']
    rwa [hL, hR] at h1
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hdiv
    (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1z.le,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  exact hrpow

/-! ### Theorem 4.2: Interior fixed points on $H^p(\mathbb{D})$ ($1 \le p < \infty$) -/

private lemma diskHardy_compOp_pow_apply {p : ℝ} [Fact (1 ≤ p)]
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (((Complex.DiskHardySpace.compOp p hφ hmaps) ^ n) f) z = f ((φ^[n]) z) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp,
      Complex.DiskHardySpace.compOp_apply_of_mem p hφ hmaps _ hz, ih (hmaps hz),
      Function.iterate_succ_apply]

private lemma iterate_fixedPt' {α : ℂ} {φ : ℂ → ℂ} (hfix : φ α = α) :
    ∀ j : ℕ, (φ^[j]) α = α
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iterate_fixedPt' hfix j, hfix]

/-- Theorem 4.2 (`Arquivo_corrigido.tex:719-721`): Every composition operator on
`Complex.DiskHardySpace p` ($1 \le p < \infty$) induced by a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` having an interior fixed point fails positive shadowing. -/
theorem diskHardy_compOp_not_hasPositiveShadowing_of_fixedPt (p : ℝ) [Fact (1 ≤ p)]
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hfix : φ α = α) :
    ¬ HasPositiveShadowing (Complex.DiskHardySpace.compOp p hφ hmaps) := by
  let T := Complex.DiskHardySpace.compOp p hφ hmaps
  let e0 := Complex.DiskHardySpace.monomial p 0
  have he0_ne : e0 ≠ 0 := Complex.DiskHardySpace.monomial_zero_ne_zero p
  have he0_norm : ‖e0‖ = 1 := Complex.DiskHardySpace.norm_monomial p 0
  have he0_apply : e0 α = 1 := by
    rw [Complex.DiskHardySpace.monomial_apply_of_mem 0 hα, pow_zero]
  have hα_norm : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have h1α : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hpow_pos : 0 < (1 - ‖α‖ ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos h1α _
  refine not_hasPositiveShadowing_of_forall_delta zero_lt_one fun δ hδ ↦
    ⟨naturalPseudoOrbit T δ e0, isPseudoOrbit_naturalPseudoOrbit T he0_ne hδ, fun g ↦ ?_⟩
  let x := naturalPseudoOrbit T δ e0
  have hx_val : ∀ n : ℕ, x n α = (n : ℂ) * (δ : ℂ) := fun n ↦ by
    dsimp only [x]
    rw [naturalPseudoOrbit_of_norm_eq_one T δ he0_norm n,
      ← Complex.DiskHardySpace.evalCLM_apply p α hα, map_smul, map_sum, smul_eq_mul]
    simp only [Complex.DiskHardySpace.evalCLM_apply]
    have hterm : ∀ j : ℕ, ((T ^ j) e0) α = 1 := fun j ↦ by
      dsimp only [T]
      rw [diskHardy_compOp_pow_apply hφ hmaps j e0 hα, iterate_fixedPt' hfix, he0_apply]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm]
  obtain ⟨m, hm⟩ := exists_nat_gt ((‖g α‖ + ((1 - ‖α‖ ^ 2) ^ (1 / p))⁻¹ + 1) / δ)
  let n : ℕ := max m 1
  have hlt_n : (‖g α‖ + ((1 - ‖α‖ ^ 2) ^ (1 / p))⁻¹ + 1) / δ < (n : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (le_max_left m 1))
  have h1lt : 1 < (1 - ‖α‖ ^ 2) ^ (1 / p) * (δ * (n : ℝ) - ‖g α‖) := by
    have hmul : ‖g α‖ + ((1 - ‖α‖ ^ 2) ^ (1 / p))⁻¹ + 1 < δ * (n : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hlt_n
    have hsub : ((1 - ‖α‖ ^ 2) ^ (1 / p))⁻¹ < δ * (n : ℝ) - ‖g α‖ := by linarith
    have hmul2 := mul_lt_mul_of_pos_left hsub hpow_pos
    rwa [mul_inv_cancel₀ hpow_pos.ne'] at hmul2
  have hpt : (1 - ‖α‖ ^ 2) ^ (1 / p) * (δ * (n : ℝ) - ‖g α‖) ≤ ‖(T ^ n) g - x n‖ := by
    have hdiff : ((T ^ n) g - x n) α = g α - (n : ℂ) * (δ : ℂ) := by
      rw [Complex.DiskHardySpace.sub_apply, diskHardy_compOp_pow_apply hφ hmaps n g hα,
        iterate_fixedPt' hfix, hx_val n]
    have htri : δ * (n : ℝ) - ‖g α‖ ≤ ‖g α - (n : ℂ) * (δ : ℂ)‖ := by
      have hnorm : ‖(n : ℂ) * (δ : ℂ)‖ = δ * (n : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hδ.le, mul_comm]
      rw [← hnorm, norm_sub_rev (g α)]
      exact norm_sub_norm_le _ _
    have hbound := diskHardySpace_norm_apply_le p ((T ^ n) g - x n) hα
    rw [hdiff, le_div_iff₀ hpow_pos] at hbound
    exact (mul_le_mul_of_nonneg_left htri hpow_pos.le).trans (by rwa [mul_comm])
  exact ⟨n, h1lt.trans_le hpt⟩

/-- Every linear fractional composition operator on `Complex.DiskHardySpace p` ($1 \le p < \infty$)
with an interior fixed point fails the positive shadowing property. -/
theorem lftDiskHardyCompOp_not_hasPositiveShadowing_of_fixedPt (p : ℝ) [Fact (1 ≤ p)]
    (φ : LinearFractionalSelfMap) {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hfix : φ α = α) :
    ¬ HasPositiveShadowing (lftDiskHardyCompOp p φ) := by
  rw [lftDiskHardyCompOp_def]
  exact diskHardy_compOp_not_hasPositiveShadowing_of_fixedPt p φ.differentiableOn_disk
    (fun _ hz ↦ φ.apply_mem_disk hz) hα hfix

/-- Linear fractional composition operators of types `EA`, `HNA II`, and `LOX` fail the positive
shadowing property on `Complex.DiskHardySpace p` ($1 \le p < \infty$). -/
theorem lftDiskHardyCompOp_not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX
    (p : ℝ) [Fact (1 ≤ p)] (φ : LinearFractionalSelfMap)
    (hφ : φ.IsEA ∨ φ.IsHNAII ∨ φ.IsLOX) :
    ¬ HasPositiveShadowing (lftDiskHardyCompOp p φ) := by
  obtain ⟨α, hα, hfix⟩ := φ.hasFixedPtInDisk_of_isEA_or_isHNAII_or_isLOX hφ
  exact lftDiskHardyCompOp_not_hasPositiveShadowing_of_fixedPt p φ hα hfix

/-! ### Theorem 4.3: Parabolic self-maps on $H^p(\mathbb{D})$ ($1 \le p < \infty$) -/

private lemma cpow_ofReal_re' {w : ℂ} (hw : w ≠ 0) (s : ℝ) :
    (w ^ (s : ℂ)).re = ‖w‖ ^ s * Real.cos (s * Complex.arg w) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  have hre : (Complex.log w * (s : ℂ)).re = s * Real.log ‖w‖ := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re]
    ring
  have him : (Complex.log w * (s : ℂ)).im = s * Complex.arg w := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.log_im]
    ring
  rw [hre, him, mul_comm s (Real.log ‖w‖), ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma cpow_neg_div_eq' {u : ℂ} (hu : 0 < u.re) (s : ℝ) :
    ((2 : ℂ) / u) ^ (-(s : ℂ)) = (2 : ℂ) ^ (-(s : ℂ)) * u ^ (s : ℂ) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  have h2u_re : 0 < ((2 : ℂ) / u).re := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hmul : (2 * (starRingEnd ℂ) u).re = 2 * u.re := by simp
    rw [hmul]
    exact mul_pos (mul_pos two_pos hu) (inv_pos.mpr (Complex.normSq_pos.mpr hu_ne))
  have harg_2u : Complex.arg ((2 : ℂ) / u) ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2u_re)
    intro hpi; rw [hpi, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]
  have harg_2 : Complex.arg (2 : ℂ) ≠ Real.pi := by
    change Complex.arg ((2 : ℝ) : ℂ) ≠ Real.pi
    rw [Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm
  have hmul_cpow : (((1 / 2 : ℝ) : ℂ) * u) ^ (s : ℂ) =
      ((1 / 2 : ℝ) : ℂ) ^ (s : ℂ) * u ^ (s : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hu_ne),
      Complex.cpow_def_of_ne_zero (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0),
      Complex.cpow_def_of_ne_zero hu_ne,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 2) hu_ne,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2), add_mul, Complex.exp_add]
  rw [Complex.cpow_neg, ← Complex.inv_cpow _ _ harg_2u, inv_div,
    show u / 2 = (((1 / 2 : ℝ) : ℂ)) * u by push_cast; ring, hmul_cpow,
    show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
    Complex.inv_cpow _ _ harg_2, ← Complex.cpow_neg]

private lemma parabolicForm_iterate_sample_pt (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ((parabolicForm a ha_re ha_ne)^[j]) ((((n : ℝ) - 1) / ((n : ℝ) + 1) : ℝ) : ℂ) =
      ((n : ℂ) - 1 + (j : ℂ) * a) / ((n : ℂ) + 1 + (j : ℂ) * a) := by
  let z : ℂ := ((((n : ℝ) - 1) / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn])
        (by linarith)), div_lt_one (by linarith)]
    linarith
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : (n : ℝ) + 1 ≠ 0)
  have hden_ne : (n : ℂ) + 1 + (j : ℂ) * a ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.mul_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.zero_re] at hre
    linarith [mul_nonneg (Nat.cast_nonneg j) ha_re]
  rw [← (parabolicForm a ha_re ha_ne).iterateLFT_apply_of_mem j hz_mem,
    parabolicForm_iterateLFT a ha_re ha_ne j hz_mem]
  have hz_eq : z = ((n : ℂ) - 1) / ((n : ℂ) + 1) := by dsimp only [z]; push_cast; rfl
  rw [hz_eq]
  have hnum : (2 - (j : ℂ) * a) * (((n : ℂ) - 1) / ((n : ℂ) + 1)) + (j : ℂ) * a =
      2 * ((n : ℂ) - 1 + (j : ℂ) * a) / ((n : ℂ) + 1) := by
    field_simp [hn1]; ring
  have hden : -(j : ℂ) * a * (((n : ℂ) - 1) / ((n : ℂ) + 1)) + (2 + (j : ℂ) * a) =
      2 * ((n : ℂ) + 1 + (j : ℂ) * a) / ((n : ℂ) + 1) := by
    field_simp [hn1]; ring
  dsimp only
  rw [hnum, hden, div_div_div_cancel_right₀ hn1, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]

private lemma norm_sum_shifted_cpow_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a : ℂ} (ha_re : 0 ≤ a.re) {n : ℕ} (hn : 1 ≤ n) :
    Real.cos (s * Real.pi / 2) * (n : ℝ) ^ (s + 1) ≤
      ‖∑ j ∈ Finset.range n, ((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ)‖ := by
  let c1 : ℝ := Real.cos (s * Real.pi / 2)
  have hs_pi_pos : 0 < s * Real.pi / 2 := div_pos (mul_pos hs0 Real.pi_pos) two_pos
  have hs_pi_lt : s * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hc1_pos : 0 < c1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hs_pi_lt⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j : ℕ, c1 * (n : ℝ) ^ s ≤ (((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ)).re := by
    intro j
    let w : ℂ := (n : ℂ) + 1 + (j : ℂ) * a
    have hw_re : (n : ℝ) < w.re := by
      dsimp only [w]
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.mul_re,
        Complex.natCast_im, zero_mul, sub_zero]
      linarith [mul_nonneg (Nat.cast_nonneg j) ha_re]
    have hw_re_pos : 0 < w.re := hn_pos.trans hw_re
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hw_re_pos
      exact lt_irrefl 0 hw_re_pos
    have harg_lt : |Complex.arg w| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
    have hcos_le : c1 ≤ Real.cos (s * Complex.arg w) := by
      have habs : |s * Complex.arg w| ≤ s * Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hs0]
        nlinarith [harg_lt.le]
      rw [← Real.cos_abs (s * Complex.arg w)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨hs_pi_pos.le, by linarith [Real.pi_pos]⟩ habs
    have hw_norm_ge : (n : ℝ) ≤ ‖w‖ := hw_re.le.trans (Complex.re_le_norm w)
    have hrpow_le : (n : ℝ) ^ s ≤ ‖w‖ ^ s := Real.rpow_le_rpow hn_pos.le hw_norm_ge hs0.le
    rw [cpow_ofReal_re' hw_ne s]
    calc
      c1 * (n : ℝ) ^ s = (n : ℝ) ^ s * c1 := by ring
      _ ≤ ‖w‖ ^ s * Real.cos (s * Complex.arg w) :=
        mul_le_mul hrpow_le hcos_le hc1_pos.le (Real.rpow_nonneg (norm_nonneg w) s)
  have hsum_re : (n : ℝ) * (c1 * (n : ℝ) ^ s) ≤
      (∑ j ∈ Finset.range n, ((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ)).re := by
    rw [Complex.re_sum]
    have hconst : ∑ _j ∈ Finset.range n, c1 * (n : ℝ) ^ s = (n : ℝ) * (c1 * (n : ℝ) ^ s) := by
      simp [Finset.sum_const, Finset.card_range]
    exact hconst ▸ Finset.sum_le_sum fun j _ ↦ hterm j
  have hre_norm : (∑ j ∈ Finset.range n, ((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ)).re ≤
      ‖∑ j ∈ Finset.range n, ((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hpow : c1 * (n : ℝ) ^ (s + 1) = (n : ℝ) * (c1 * (n : ℝ) ^ s) := by
    rw [Real.rpow_add_one hn_pos.ne']
    ring
  exact hpow ▸ (hsum_re.trans hre_norm)

private lemma parabolicForm_one_sub_norm_sq_iterate_sample_pt (a : ℂ) (ha_re : 0 ≤ a.re)
    (ha_ne : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    4 / ((n : ℝ) * (2 + ‖a‖) ^ 2) ≤
      1 - ‖((parabolicForm a ha_re ha_ne)^[n])
        ((((n : ℝ) - 1) / ((n : ℝ) + 1) : ℝ) : ℂ)‖ ^ 2 := by
  rw [parabolicForm_iterate_sample_pt a ha_re ha_ne hn n]
  let u : ℂ := (n : ℂ) + 1 + (n : ℂ) * a
  let v : ℂ := (n : ℂ) - 1 + (n : ℂ) * a
  have hu_re : (n : ℝ) + 1 ≤ u.re := by
    dsimp only [u]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.mul_re,
      Complex.natCast_im, zero_mul, sub_zero]
    linarith [mul_nonneg (Nat.cast_nonneg n) ha_re]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr fun h0 ↦ by
    rw [h0, Complex.zero_re] at hu_re; linarith
  have hdiff : Complex.normSq u - Complex.normSq v = 4 * (n : ℝ) + 4 * (n : ℝ) * a.re := by
    dsimp only [u, v]
    simp [Complex.normSq_apply]
    ring
  have hnum_ge : 4 * (n : ℝ) ≤ Complex.normSq u - Complex.normSq v := by
    rw [hdiff]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg n)) ha_re]
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_norm_le : ‖u‖ ≤ (n : ℝ) * (2 + ‖a‖) := by
    calc
      ‖u‖ = ‖((n : ℂ) + 1) + (n : ℂ) * a‖ := rfl
      _ ≤ ‖(n : ℂ) + 1‖ + ‖(n : ℂ) * a‖ := norm_add_le _ _
      _ ≤ ‖(n : ℂ)‖ + ‖(1 : ℂ)‖ + ‖(n : ℂ) * a‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = (n : ℝ) + 1 + (n : ℝ) * ‖a‖ := by
        rw [Complex.norm_natCast, norm_one, norm_mul, Complex.norm_natCast]
      _ ≤ (n : ℝ) + (n : ℝ) + (n : ℝ) * ‖a‖ := by linarith
      _ = (n : ℝ) * (2 + ‖a‖) := by ring
  have hns_le : Complex.normSq u ≤ (n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2 := by
    rw [← Complex.sq_norm]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hu_norm_le 2
  have hsub_eq : 1 - ‖v / u‖ ^ 2 = (Complex.normSq u - Complex.normSq v) / Complex.normSq u := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, one_sub_div hu_pos.ne']
  rw [hsub_eq]
  calc
    4 / ((n : ℝ) * (2 + ‖a‖) ^ 2)
        = (4 * (n : ℝ)) / ((n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2) := by
          field_simp [hn_pos.ne']
    _ ≤ (4 * (n : ℝ)) / Complex.normSq u :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hns_le
    _ ≤ (Complex.normSq u - Complex.normSq v) / Complex.normSq u :=
      div_le_div_of_nonneg_right hnum_ge hu_pos.le

/-- Theorem 4.3 (`\label{Teo para H^p's}`, `Arquivo_corrigido.tex:727-732`) and negative answer
to Question 1 (`Arquivo_corrigido.tex:770-772`) for canonical parabolic forms:
`lftDiskHardyCompOp p (parabolicForm a ha_re ha_ne)` fails positive shadowing for all
`1 ≤ p` (both `PA` and `PNA`, including `PA` on $H^1(\mathbb{D})$). -/
theorem parabolicForm_diskHardy_not_hasPositiveShadowing (p : ℝ) [Fact (1 ≤ p)]
    (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) :
    ¬ HasPositiveShadowing (lftDiskHardyCompOp p (parabolicForm a ha_re ha_ne)) := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let φ := parabolicForm a ha_re ha_ne
  let T := lftDiskHardyCompOp p φ
  let s : ℝ := 1 / (2 * p)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs_lt_inv : s < 1 / p := by
    dsimp [s]
    rw [one_div_lt_one_div (by positivity) hp0]
    linarith
  have hs1 : s < 1 := hs_lt_inv.trans_le ((div_le_one hp0).mpr hp)
  have hs_re : (s : ℂ).re < 1 / p := by simpa [s] using hs_lt_inv
  let f : Complex.DiskHardySpace p := Complex.DiskHardySpace.powerSubOne p (s : ℂ) hs_re
  have hf0 : f 0 = 1 := by
    rw [Complex.DiskHardySpace.powerSubOne_apply_of_mem (s : ℂ) hs_re
      (mem_ball_self zero_lt_one), sub_zero, Complex.one_cpow]
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.DiskHardySpace.zero_apply] at hf0
    exact zero_ne_one hf0
  have hf_norm : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  let c1 : ℝ := Real.cos (s * Real.pi / 2)
  have hc1_pos : 0 < c1 := by
    have hpos : 0 < s * Real.pi / 2 := div_pos (mul_pos hs0 Real.pi_pos) two_pos
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h2_norm : 0 < ‖(2 : ℂ) ^ (-(s : ℂ))‖ := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
    positivity
  refine not_hasPositiveShadowing_of_forall_delta zero_lt_one fun δ hδ ↦
    ⟨naturalPseudoOrbit T δ f, isPseudoOrbit_naturalPseudoOrbit T hf_ne hδ, fun g ↦ ?_⟩
  let x := naturalPseudoOrbit T δ f
  let z_pt : ℕ → ℂ := fun n ↦ ((((n : ℝ) - 1) / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hz_mem : ∀ n : ℕ, 1 ≤ n → z_pt n ∈ Metric.ball (0 : ℂ) 1 := fun n hn ↦ by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [mem_ball_zero_iff]
    dsimp only [z_pt]
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_lt_one (by linarith)]
    linarith
  have hx_val : ∀ n : ℕ, 1 ≤ n → x n (z_pt n) = ((δ / ‖f‖ : ℝ) : ℂ) * (2 : ℂ) ^ (-(s : ℂ)) *
      ∑ j ∈ Finset.range n, ((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ) := fun n hn ↦ by
    dsimp only [x]
    rw [naturalPseudoOrbit_apply, ← Complex.DiskHardySpace.evalCLM_apply p (z_pt n) (hz_mem n hn),
      map_smul, map_sum, smul_eq_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_mem : (φ^[j]) (z_pt n) ∈ Metric.ball (0 : ℂ) 1 :=
      φ.mapsTo_disk.iterate j (hz_mem n hn)
    have hre_pos : 0 < ((n : ℂ) + 1 + (j : ℂ) * a).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.mul_re,
        Complex.natCast_im, zero_mul, sub_zero]
      linarith [mul_nonneg (Nat.cast_nonneg j) ha_re, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne : (n : ℂ) + 1 + (j : ℂ) * a ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    dsimp only [T]
    rw [Complex.DiskHardySpace.evalCLM_apply,
      diskHardy_lftDiskHardyCompOp_pow p φ j f (hz_mem n hn),
      Complex.DiskHardySpace.powerSubOne_apply_of_mem (s : ℂ) hs_re hj_mem,
      parabolicForm_iterate_sample_pt a ha_re ha_ne hn j, one_sub_div hne,
      show ((n : ℂ) + 1 + (j : ℂ) * a) - ((n : ℂ) - 1 + (j : ℂ) * a) = 2 by ring,
      cpow_neg_div_eq' hre_pos s]
  let Cg : ℝ := ((2 + ‖a‖) ^ 2 / 4) ^ (1 / p) * ‖g‖
  let K : ℝ := (δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * c1
  have hK_pos : 0 < K := by positivity
  have hmain_ge : ∀ n : ℕ, 1 ≤ n → K * (n : ℝ) ^ s - Cg ≤ ‖(T ^ n) g - x n‖ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hzn_mem : z_pt n ∈ Metric.ball (0 : ℂ) 1 := hz_mem n hn
    have hwn_mem : (φ^[n]) (z_pt n) ∈ Metric.ball (0 : ℂ) 1 := φ.mapsTo_disk.iterate n hzn_mem
    have h1zn : 0 < 1 - ‖z_pt n‖ ^ 2 := by
      nlinarith [norm_nonneg (z_pt n), mem_ball_zero_iff.mp hzn_mem]
    have h1wn : 0 < 1 - ‖(φ^[n]) (z_pt n)‖ ^ 2 := by
      nlinarith [norm_nonneg ((φ^[n]) (z_pt n)), mem_ball_zero_iff.mp hwn_mem]
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 - ‖z_pt n‖ ^ 2 := by
      have hz_norm : ‖z_pt n‖ = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        dsimp only [z_pt]
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
      have h1z_eq : 1 - ‖z_pt n‖ ^ 2 = 4 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        rw [hz_norm]
        field_simp [show (n : ℝ) + 1 ≠ 0 by linarith]
        ring
      rw [h1z_eq, inv_eq_one_div, div_le_div_iff₀ hn_pos (sq_pos_of_pos (by linarith))]
      nlinarith
    have hinv_pow_le : ((n : ℝ)⁻¹) ^ (1 / p) ≤ (1 - ‖z_pt n‖ ^ 2) ^ (1 / p) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hn_pos.le) hinv_le (by positivity)
    have h1 : ((n : ℝ)⁻¹) ^ (1 / p) * ‖g ((φ^[n]) (z_pt n)) - x n (z_pt n)‖ ≤
        ‖(T ^ n) g - x n‖ := by
      have heq : ((T ^ n) g - x n) (z_pt n) = g ((φ^[n]) (z_pt n)) - x n (z_pt n) := by
        dsimp only [T]
        rw [Complex.DiskHardySpace.sub_apply, diskHardy_lftDiskHardyCompOp_pow p φ n g hzn_mem]
      have hbd := diskHardySpace_norm_apply_le p ((T ^ n) g - x n) hzn_mem
      rw [heq, le_div_iff₀ (Real.rpow_pos_of_pos h1zn _), mul_comm] at hbd
      exact (mul_le_mul_of_nonneg_right hinv_pow_le (norm_nonneg _)).trans hbd
    have h2 : ((n : ℝ)⁻¹) ^ (1 / p) * ‖g ((φ^[n]) (z_pt n))‖ ≤ Cg := by
      have hbd := diskHardySpace_norm_apply_le p g hwn_mem
      rw [le_div_iff₀ (Real.rpow_pos_of_pos h1wn _), mul_comm] at hbd
      have hwn_ge : 4 / ((n : ℝ) * (2 + ‖a‖) ^ 2) ≤ 1 - ‖(φ^[n]) (z_pt n)‖ ^ 2 :=
        parabolicForm_one_sub_norm_sq_iterate_sample_pt a ha_re ha_ne hn
      have hwn_pow_ge : (4 / ((n : ℝ) * (2 + ‖a‖) ^ 2)) ^ (1 / p) ≤
          (1 - ‖(φ^[n]) (z_pt n)‖ ^ 2) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hwn_ge (by positivity)
      have hsplit : (4 / ((n : ℝ) * (2 + ‖a‖) ^ 2)) ^ (1 / p) =
          (4 / (2 + ‖a‖) ^ 2) ^ (1 / p) * ((n : ℝ)⁻¹) ^ (1 / p) := by
        rw [show 4 / ((n : ℝ) * (2 + ‖a‖) ^ 2) = (4 / (2 + ‖a‖) ^ 2) * (n : ℝ)⁻¹ by
              field_simp [hn_pos.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hn_pos.le)]
      have hmul_c : (4 / (2 + ‖a‖) ^ 2) ^ (1 / p) * (((n : ℝ)⁻¹) ^ (1 / p) *
          ‖g ((φ^[n]) (z_pt n))‖) ≤ ‖g‖ := by
        rw [← mul_assoc, ← hsplit]
        exact (mul_le_mul_of_nonneg_right hwn_pow_ge (norm_nonneg _)).trans hbd
      have hconst_pos : 0 < (4 / (2 + ‖a‖) ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
      have hinv_const : ((4 / (2 + ‖a‖) ^ 2) ^ (1 / p))⁻¹ = ((2 + ‖a‖) ^ 2 / 4) ^ (1 / p) := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      calc
        ((n : ℝ)⁻¹) ^ (1 / p) * ‖g ((φ^[n]) (z_pt n))‖
            ≤ ((4 / (2 + ‖a‖) ^ 2) ^ (1 / p))⁻¹ * ‖g‖ :=
              (le_inv_mul_iff₀ hconst_pos).mpr hmul_c
        _ = Cg := by rw [hinv_const]
    have htri : ‖x n (z_pt n)‖ ≤
        ‖g ((φ^[n]) (z_pt n)) - x n (z_pt n)‖ + ‖g ((φ^[n]) (z_pt n))‖ := by
      have heq : x n (z_pt n) =
          -(g ((φ^[n]) (z_pt n)) - x n (z_pt n)) + g ((φ^[n]) (z_pt n)) := by ring
      calc
        ‖x n (z_pt n)‖ = ‖-(g ((φ^[n]) (z_pt n)) - x n (z_pt n)) + g ((φ^[n]) (z_pt n))‖ :=
          congrArg norm heq
        _ ≤ ‖-(g ((φ^[n]) (z_pt n)) - x n (z_pt n))‖ + ‖g ((φ^[n]) (z_pt n))‖ := norm_add_le _ _
        _ = ‖g ((φ^[n]) (z_pt n)) - x n (z_pt n)‖ + ‖g ((φ^[n]) (z_pt n))‖ := by rw [norm_neg]
    have hmul_tri := mul_le_mul_of_nonneg_left htri
      (Real.rpow_nonneg (inv_nonneg.mpr hn_pos.le) (1 / p))
    rw [mul_add] at hmul_tri
    have hx_norm : K * (n : ℝ) ^ (s + 1) ≤ ‖x n (z_pt n)‖ := by
      rw [hx_val n hn, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hδ hf_norm).le]
      have hsum := norm_sum_shifted_cpow_ge hs0 hs1 ha_re hn
      calc
        K * (n : ℝ) ^ (s + 1) = (δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * (c1 * (n : ℝ) ^ (s + 1)) := by
          dsimp only [K]; ring
        _ ≤ (δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ *
            ‖∑ j ∈ Finset.range n, ((n : ℂ) + 1 + (j : ℂ) * a) ^ (s : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    have hpow_le : (n : ℝ) ^ s ≤ ((n : ℝ)⁻¹) ^ (1 / p) * (n : ℝ) ^ (s + 1) := by
      rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le h1n ?_
      have hinv1 : 1 / p ≤ 1 := (div_le_one hp0).mpr hp
      linarith
    have hx_scaled : K * (n : ℝ) ^ s ≤ ((n : ℝ)⁻¹) ^ (1 / p) * ‖x n (z_pt n)‖ := by
      calc
        K * (n : ℝ) ^ s ≤ K * (((n : ℝ)⁻¹) ^ (1 / p) * (n : ℝ) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hpow_le hK_pos.le
        _ = ((n : ℝ)⁻¹) ^ (1 / p) * (K * (n : ℝ) ^ (s + 1)) := by ring
        _ ≤ ((n : ℝ)⁻¹) ^ (1 / p) * ‖x n (z_pt n)‖ :=
          mul_le_mul_of_nonneg_left hx_norm (Real.rpow_nonneg (inv_nonneg.mpr hn_pos.le) _)
    linarith [hmul_tri, h1, h2, hx_scaled]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop ((1 + Cg) / K))
  let n : ℕ := max m 1
  have hn1 : 1 ≤ n := le_max_right m 1
  have hrpow_gt : (1 + Cg) / K < (n : ℝ) ^ s := hm n (le_max_left m 1)
  have hlt1 : 1 < K * (n : ℝ) ^ s - Cg := by
    have hmul := mul_lt_mul_of_pos_left hrpow_gt hK_pos
    rw [mul_div_cancel₀ _ hK_pos.ne'] at hmul
    linarith
  exact ⟨n, hlt1.trans_le (hmain_ge n hn1)⟩

/-- Theorem 4.3 (`\label{Teo para H^p's}`, `Arquivo_corrigido.tex:727-732`) and negative
resolution of Question 1 (`Arquivo_corrigido.tex:770-772`): every parabolic linear fractional
composition operator (`PA` or `PNA`) fails the positive shadowing property on
`Complex.DiskHardySpace p` for all $1 \le p < \infty$, including `PA` on $H^1(\mathbb{D})$. -/
theorem IsParabolic.diskHardy_not_hasPositiveShadowing (p : ℝ) [Fact (1 ≤ p)]
    (φ : LinearFractionalSelfMap) (hφ : φ.IsParabolic) :
    ¬ HasPositiveShadowing (lftDiskHardyCompOp p φ) := by
  obtain ⟨σ, hσ, a, ha_re, ha_ne, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_parabolicForm hφ
  have hsim : AreSimilar (lftDiskHardyCompOp p φ)
      (lftDiskHardyCompOp p (parabolicForm a ha_re ha_ne)) := by
    rw [← lftDiskHardyCompOp_congr p hconj]
    exact areSimilar_lftDiskHardyCompOp_conj p φ σ hσ
  rw [hsim.hasPositiveShadowing_iff]
  exact parabolicForm_diskHardy_not_hasPositiveShadowing p a ha_re ha_ne

end Papers.arxiv_2603_10575
