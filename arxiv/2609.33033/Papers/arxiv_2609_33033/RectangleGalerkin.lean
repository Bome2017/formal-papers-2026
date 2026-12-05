module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33033.LadyzhenskayaPoincare
public import Papers.arxiv_2609_33033.RellichGalerkinSpaces
public import Papers.arxiv_2609_33033.VariationalODE

/-!
# Spectral Galerkin Dual Estimates and Forced/Unforced Galerkin Families on Rectangles

This module develops the spectral Galerkin dual time-derivative bounds, admissible dual forcing,
and global existence plus compactness-ready subsequence extraction for forced and unforced spectral
Galerkin approximations of the two-dimensional Navier--Stokes equations on axis-aligned rectangles
$Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33033.boxSpectralDualDeriv`: spectral Galerkin dual time-derivative
  functional $\mathcal{D}_m(t) \in V_Q'$.
- `Papers.arxiv_2609_33033.norm_boxSpectralDualDeriv_le` and
  `Papers.arxiv_2609_33033.memLp_and_integral_norm_boxSpectralDualDeriv_sq_le`: Proposition 6.2
  (`prop:box-spectral-dual-l2`).
- `Papers.arxiv_2609_33033.IsAdmissibleBoxForcing`,
  `Papers.arxiv_2609_33033.isAdmissibleBoxForcing_of_continuous`, and
  `Papers.arxiv_2609_33033.isAdmissibleBoxForcing_zero`: admissible dual forcing predicate and
  canonical Riesz construction.
- `Papers.arxiv_2609_33033.boxForcedGalerkinRadius`: energy radius $R$ for forced Galerkin
  solutions on $[t_{\min}, t_{\max}]$.
- `Papers.arxiv_2609_33033.exists_forced_boxSpectralGalerkin_family`: Theorem 9.1
  (`thm:forced-galerkin`).
- `Papers.arxiv_2609_33033.exists_unforced_boxSpectralGalerkin_family`: Proposition 6.3
  (`prop:box-zero-forcing-spectral-family`).

## Source correspondence

- Proposition 6.2 (`prop:box-spectral-dual-l2`, `eq:box-spectral-dual-square`, `main.tex`
  lines 1512--1560): `boxSpectralDualDeriv`, `norm_boxSpectralDualDeriv_le`,
  `memLp_and_integral_norm_boxSpectralDualDeriv_sq_le`.
- Admissible forcing (`main.tex` lines 322--333): `IsAdmissibleBoxForcing`,
  `isAdmissibleBoxForcing_zero`, `isAdmissibleBoxForcing_of_continuous`.
- Proposition 6.3 (`prop:box-zero-forcing-spectral-family`, `main.tex` lines 1562--1618):
  `exists_unforced_boxSpectralGalerkin_family`.
- Theorem 9.1 (`thm:forced-galerkin`, `eq:forced-bounds`, `main.tex` lines 1961--2017):
  `boxForcedGalerkinRadius`, `exists_forced_boxSpectralGalerkin_family`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_33033

/-! ### 1. Two-Dimensional Spectral Dual Estimate (Proposition 6.2) -/

section BoxSpectralDualL2

private noncomputable def boxIccMeasure (tmin tmax : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc tmin tmax)

private noncomputable def boxLiftTraj
    (a b : Fin 2 → ℝ) (m : ℕ) (U : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    boxEnergySpace a b :=
  boxGalerkinLift a b m (U t)

private noncomputable def boxVelTraj
    (a b : Fin 2 → ℝ) (m : ℕ) (U : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    boxVelocitySpace a b :=
  boxVelocityProj a b (boxLiftTraj a b m U t)

private theorem norm_boxVelTraj_eq
    (a b : Fin 2 → ℝ) (m : ℕ) (U : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    ‖boxVelTraj a b m U t‖ = ‖U t‖ :=
  norm_boxVelocityProj_boxGalerkinLift a b m (U t)

private noncomputable def precompStrongDual
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ.comp L
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    ‖L‖
    fun ψ ↦ (ContinuousLinearMap.opNorm_comp_le ψ L).trans_eq (mul_comm _ _)

/-- Spectral Galerkin dual time-derivative functional $\mathcal{D}_m(t) \in V_Q'$ defined by
$\mathcal{D}_m(t)(\phi) = -A_Q(E_m U_m(t), E_m Q_m \phi) - b_Q(E_m U_m(t), E_m U_m(t), E_m Q_m \phi)
+ \mathcal{F}(t)(E_m Q_m \phi)$. -/
noncomputable def boxSpectralDualDeriv
    (a b : Fin 2 → ℝ) (m : ℕ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (U_m : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    StrongDual ℝ (boxEnergySpace a b) :=
  variationalDualDeriv
    (boxGalerkinDiffusionForm a b m)
    (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
    (fun s ↦ boxGalerkinForcing a b m (ℱ s))
    (boxGalerkinTestProj a b m)
    U_m t

/-- Definitional unfolding of `boxSpectralDualDeriv`. -/
theorem boxSpectralDualDeriv_def
    (a b : Fin 2 → ℝ) (m : ℕ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (U_m : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    boxSpectralDualDeriv a b m ℱ U_m t =
      variationalDualDeriv
        (boxGalerkinDiffusionForm a b m)
        (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
        (fun s ↦ boxGalerkinForcing a b m (ℱ s))
        (boxGalerkinTestProj a b m)
        U_m t := by
  rfl

/-- Pointwise evaluation of `boxSpectralDualDeriv` on a test field $\phi \in V_Q$. -/
@[simp, grind =]
theorem boxSpectralDualDeriv_apply
    (a b : Fin 2 → ℝ) (m : ℕ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (U_m : ℝ → boxGalerkinSpace a b m) (t : ℝ) (φ : boxEnergySpace a b) :
    boxSpectralDualDeriv a b m ℱ U_m t φ =
      -boxDiffusionForm a b (boxGalerkinLift a b m (U_m t))
        (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)) -
      boxConvectionForm a b (boxGalerkinLift a b m (U_m t))
        (boxGalerkinLift a b m (U_m t))
        (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)) +
      ℱ t (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)) := by
  rw [boxSpectralDualDeriv_def, variationalDualDeriv_apply]
  rfl

/-- Pointwise dual norm estimate for `boxSpectralDualDeriv`:
$\|\mathcal{D}_m(t)\|_{V_Q'} \le (1 + c_Q C_L H_*)\|E_m U_m(t)\|_{V_Q} + f(t)$. -/
theorem norm_boxSpectralDualDeriv_le
    (a b : Fin 2 → ℝ) (m : ℕ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (U_m : ℝ → boxGalerkinSpace a b m) (t : ℝ)
    {Hstar f_t : ℝ}
    (hf_t : 0 ≤ f_t)
    (hℱ : ∀ φ : boxEnergySpace a b, |ℱ t φ| ≤ f_t * ‖φ‖)
    (hH : ‖boxVelocityProj a b (boxGalerkinLift a b m (U_m t))‖ ≤ Hstar) :
    ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ≤
      (1 + boxConvectionConst * boxLadyzhenskayaConst * Hstar) *
        ‖boxGalerkinLift a b m (U_m t)‖ + f_t := by
  change ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ≤
    (1 + boxConvectionConst * boxLadyzhenskayaConst * Hstar) *
      ‖boxLiftTraj a b m U_m t‖ + f_t
  have hH' : ‖boxVelTraj a b m U_m t‖ ≤ Hstar := hH
  have hP_le : ∀ φ : boxEnergySpace a b,
      ‖boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)‖ ≤ ‖φ‖ :=
    fun φ ↦ norm_boxGalerkinLift_boxGalerkinTestProj_le a b m φ
  have ha : ∀ φ : boxEnergySpace a b,
      |boxGalerkinDiffusionForm a b m (U_m t) (boxGalerkinTestProj a b m φ)| ≤
        1 * ‖boxLiftTraj a b m U_m t‖ * ‖φ‖ := fun φ ↦ by
    rw [boxGalerkinDiffusionForm_apply]
    calc
      |boxDiffusionForm a b (boxLiftTraj a b m U_m t)
          (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ))|
          ≤ ‖boxLiftTraj a b m U_m t‖ *
              ‖boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)‖ :=
            abs_boxDiffusionForm_le a b _ _
      _ ≤ ‖boxLiftTraj a b m U_m t‖ * ‖φ‖ :=
            mul_le_mul_of_nonneg_left (hP_le φ) (norm_nonneg _)
      _ = 1 * ‖boxLiftTraj a b m U_m t‖ * ‖φ‖ := by ring
  have hb : ∀ φ : boxEnergySpace a b,
      |boxGalerkinConvectionForm a b m (boxConvectionForm a b) (U_m t) (U_m t)
          (boxGalerkinTestProj a b m φ)| ≤
        (boxConvectionConst * boxLadyzhenskayaConst) *
          ‖boxVelTraj a b m U_m t‖ * ‖boxLiftTraj a b m U_m t‖ * ‖φ‖ := fun φ ↦ by
    rw [boxGalerkinConvectionForm_apply]
    calc
      |boxConvectionForm a b (boxLiftTraj a b m U_m t) (boxLiftTraj a b m U_m t)
          (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ))|
          ≤ ‖boxConvectionForm a b (boxLiftTraj a b m U_m t) (boxLiftTraj a b m U_m t)‖ *
              ‖boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)‖ :=
            (boxConvectionForm a b _ _).le_opNorm _
      _ ≤ (boxConvectionConst * boxLadyzhenskayaConst *
            ‖boxVelTraj a b m U_m t‖ * ‖boxLiftTraj a b m U_m t‖) * ‖φ‖ :=
          mul_le_mul (norm_boxConvectionForm_diag_le a b _) (hP_le φ) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le
              boxLadyzhenskayaConst_nonneg) (norm_nonneg _)) (norm_nonneg _))
  have hℱ_Q : ∀ φ : boxEnergySpace a b,
      |boxGalerkinForcing a b m (ℱ t) (boxGalerkinTestProj a b m φ)| ≤ f_t * ‖φ‖ := fun φ ↦ by
    rw [boxGalerkinForcing_apply]
    exact (hℱ (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ))).trans
      (mul_le_mul_of_nonneg_left (hP_le φ) hf_t)
  have hbase := norm_variationalDualDeriv_le
    (a := boxGalerkinDiffusionForm a b m)
    (b := boxGalerkinConvectionForm a b m (boxConvectionForm a b))
    (ℱ := fun s ↦ boxGalerkinForcing a b m (ℱ s))
    (Q := boxGalerkinTestProj a b m) (u := U_m) (t := t)
    zero_le_one (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg)
    (norm_nonneg (boxVelTraj a b m U_m t)) (norm_nonneg (boxLiftTraj a b m U_m t))
    hf_t ha hb hℱ_Q
  have hmul :
      boxConvectionConst * boxLadyzhenskayaConst * ‖boxVelTraj a b m U_m t‖ *
        ‖boxLiftTraj a b m U_m t‖ ≤
      boxConvectionConst * boxLadyzhenskayaConst * Hstar * ‖boxLiftTraj a b m U_m t‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH'
        (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg))
      (norm_nonneg _)
  rw [boxSpectralDualDeriv_def]
  linarith

/-- Proposition 6.2 (`prop:box-spectral-dual-l2`, `eq:box-spectral-dual-square`):
on a two-dimensional rectangle $Q$, if $\mathcal{F}$ is strongly measurable on
$[t_{\min}, t_{\max}]$ with $L^2$ control $f \ge 0$, $\|J_Q E_m U_m(t)\|_{H_Q} \le H_*$, and
$E_m U_m \in L^2(t_{\min}, t_{\max}; V_Q)$, then $\mathcal{D}_m \in L^2(t_{\min}, t_{\max}; V_Q')$
and $\int_{t_{\min}}^{t_{\max}} \|\mathcal{D}_m(t)\|_{V_Q'}^2\,dt \le
2(1 + c_Q C_L H_*)^2 R_*^2 + 2 F_*^2$. -/
theorem memLp_and_integral_norm_boxSpectralDualDeriv_sq_le
    (a b : Fin 2 → ℝ) (m : ℕ)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)}
    {f : ℝ → ℝ}
    {U_m : ℝ → boxGalerkinSpace a b m}
    {tmin tmax Hstar Rstar Fstar : ℝ}
    (hℱ_meas : AEStronglyMeasurable ℱ (volume.restrict (Set.Icc tmin tmax)))
    (hf_memLp : MemLp f 2 (volume.restrict (Set.Icc tmin tmax)))
    (hf_nonneg : ∀ t ∈ Set.Icc tmin tmax, 0 ≤ f t)
    (hℱ_bound : ∀ t ∈ Set.Icc tmin tmax, ∀ φ : boxEnergySpace a b, |ℱ t φ| ≤ f t * ‖φ‖)
    (hH_star : 0 ≤ Hstar)
    (hH_bound : ∀ t ∈ Set.Icc tmin tmax,
      ‖boxVelocityProj a b (boxGalerkinLift a b m (U_m t))‖ ≤ Hstar)
    (hv_memLp : MemLp (fun t ↦ boxGalerkinLift a b m (U_m t)) 2
      (volume.restrict (Set.Icc tmin tmax)))
    (hv_l2 : ∫ t in Set.Icc tmin tmax, ‖boxGalerkinLift a b m (U_m t)‖ ^ 2 ≤ Rstar ^ 2)
    (hf_l2 : ∫ t in Set.Icc tmin tmax, |f t| ^ 2 ≤ Fstar ^ 2) :
    MemLp (boxSpectralDualDeriv a b m ℱ U_m) 2 (volume.restrict (Set.Icc tmin tmax)) ∧
      ∫ t in Set.Icc tmin tmax, ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ^ 2 ≤
        2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * Hstar) ^ 2 * Rstar ^ 2 +
          2 * Fstar ^ 2 := by
  change MemLp (boxSpectralDualDeriv a b m ℱ U_m) 2 (boxIccMeasure tmin tmax) ∧
    ∫ t, ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ^ 2 ∂(boxIccMeasure tmin tmax) ≤
      2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * Hstar) ^ 2 * Rstar ^ 2 + 2 * Fstar ^ 2
  have hv_memLp' : MemLp (boxLiftTraj a b m U_m) 2 (boxIccMeasure tmin tmax) := hv_memLp
  have hℱ_meas' : AEStronglyMeasurable ℱ (boxIccMeasure tmin tmax) := hℱ_meas
  have hf_memLp' : MemLp f 2 (boxIccMeasure tmin tmax) := hf_memLp
  have h𝒟_eq : boxSpectralDualDeriv a b m ℱ U_m =
      fun t ↦ precompStrongDual ((boxGalerkinLift a b m).comp (boxGalerkinTestProj a b m))
        (-(boxDiffusionForm a b (boxLiftTraj a b m U_m t)) -
          boxConvectionForm a b (boxLiftTraj a b m U_m t) (boxLiftTraj a b m U_m t) + ℱ t) := by
    ext t φ; rw [boxSpectralDualDeriv_apply]; rfl
  have h𝒟_meas :
      AEStronglyMeasurable (boxSpectralDualDeriv a b m ℱ U_m) (boxIccMeasure tmin tmax) := by
    rw [h𝒟_eq]
    have hd := (boxDiffusionForm a b).continuous.comp_aestronglyMeasurable
      hv_memLp'.aestronglyMeasurable
    have hc :=
      ((boxConvectionForm a b).continuous.clm_apply continuous_id).comp_aestronglyMeasurable
        hv_memLp'.aestronglyMeasurable
    exact (precompStrongDual _).continuous.comp_aestronglyMeasurable ((hd.neg.sub hc).add hℱ_meas')
  obtain ⟨C, hC_def⟩ :
      ∃ C : ℝ, C = 1 + boxConvectionConst * boxLadyzhenskayaConst * Hstar := ⟨_, rfl⟩
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    have h1 : 0 ≤ boxConvectionConst := boxConvectionConst_pos.le
    have h2 : 0 ≤ boxLadyzhenskayaConst := boxLadyzhenskayaConst_nonneg
    positivity
  have hae_norm :
      ∀ᵐ t ∂boxIccMeasure tmin tmax,
        ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ≤ C * ‖boxLiftTraj a b m U_m t‖ + ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hpt := norm_boxSpectralDualDeriv_le a b m ℱ U_m t
      (hf_nonneg t ht) (hℱ_bound t ht) (hH_bound t ht)
    rw [hC_def, Real.norm_of_nonneg (hf_nonneg t ht)]
    exact hpt
  have h𝒟_memLp : MemLp (boxSpectralDualDeriv a b m ℱ U_m) 2 (boxIccMeasure tmin tmax) :=
    ((hv_memLp'.norm.const_mul C).add hf_memLp'.norm).mono' h𝒟_meas hae_norm
  refine ⟨h𝒟_memLp, ?_⟩
  have hv_sq_int :
      Integrable (fun t ↦ ‖boxLiftTraj a b m U_m t‖ ^ 2) (boxIccMeasure tmin tmax) :=
    hv_memLp'.integrable_norm_pow two_ne_zero
  have hf_sq_int : Integrable (fun t ↦ |f t| ^ 2) (boxIccMeasure tmin tmax) := by
    simpa only [Real.norm_eq_abs] using hf_memLp'.integrable_norm_pow two_ne_zero
  have hae_sq :
      ∀ᵐ t ∂boxIccMeasure tmin tmax,
        ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ^ 2 ≤
          2 * C ^ 2 * ‖boxLiftTraj a b m U_m t‖ ^ 2 + 2 * |f t| ^ 2 := by
    filter_upwards [hae_norm] with t ht
    rw [Real.norm_eq_abs] at ht
    have h1 : ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ^ 2 ≤
        (C * ‖boxLiftTraj a b m U_m t‖ + |f t|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [sq_nonneg (C * ‖boxLiftTraj a b m U_m t‖ - |f t|)]
  calc
    (∫ t, ‖boxSpectralDualDeriv a b m ℱ U_m t‖ ^ 2 ∂(boxIccMeasure tmin tmax))
        ≤ ∫ t, (2 * C ^ 2 * ‖boxLiftTraj a b m U_m t‖ ^ 2 + 2 * |f t| ^ 2)
            ∂(boxIccMeasure tmin tmax) :=
          integral_mono_ae (h𝒟_memLp.integrable_norm_pow two_ne_zero)
            ((hv_sq_int.const_mul (2 * C ^ 2)).add (hf_sq_int.const_mul 2)) hae_sq
    _ = 2 * C ^ 2 * (∫ t, ‖boxLiftTraj a b m U_m t‖ ^ 2 ∂(boxIccMeasure tmin tmax)) +
          2 * (∫ t, |f t| ^ 2 ∂(boxIccMeasure tmin tmax)) := by
          rw [integral_add (hv_sq_int.const_mul _) (hf_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ 2 * C ^ 2 * Rstar ^ 2 + 2 * Fstar ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hv_l2 (by positivity))
            (mul_le_mul_of_nonneg_left hf_l2 zero_le_two)
    _ = 2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * Hstar) ^ 2 * Rstar ^ 2 +
          2 * Fstar ^ 2 := by rw [hC_def]

end BoxSpectralDualL2

/-! ### 2. Admissible Forcing and Energy Radius -/

section AdmissibleForcing

/-- A continuous path $\mathcal{F} : \mathbb{R} \to V_Q'$ is an *admissible forcing* with
*control function* $f : \mathbb{R} \to \mathbb{R}$ when $\mathcal{F}$ and $f$ are continuous,
$f \ge 0$, $|\mathcal{F}(t)(w)| \le f(t)\|w\|_{V_Q}$ for all $t \in \mathbb{R}$ and $w \in V_Q$,
and $\mathcal{F}(t)(w) = \langle r(t), w \rangle_{V_Q}$ for some continuous path
$r : \mathbb{R} \to V_Q$. -/
def IsAdmissibleBoxForcing
    (a b : Fin 2 → ℝ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (f : ℝ → ℝ) : Prop :=
  Continuous ℱ ∧
    Continuous f ∧
    (∀ t : ℝ, 0 ≤ f t) ∧
    (∀ (t : ℝ) (w : boxEnergySpace a b), |ℱ t w| ≤ f t * ‖w‖) ∧
    ∃ r : ℝ → boxEnergySpace a b, Continuous r ∧
      ∀ (t : ℝ) (w : boxEnergySpace a b), ℱ t w = ⟪r t, w⟫_ℝ

/-- Definitional unfolding of `IsAdmissibleBoxForcing`. -/
theorem isAdmissibleBoxForcing_def
    (a b : Fin 2 → ℝ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (f : ℝ → ℝ) :
    IsAdmissibleBoxForcing a b ℱ f ↔
      Continuous ℱ ∧
        Continuous f ∧
        (∀ t : ℝ, 0 ≤ f t) ∧
        (∀ (t : ℝ) (w : boxEnergySpace a b), |ℱ t w| ≤ f t * ‖w‖) ∧
        ∃ r : ℝ → boxEnergySpace a b, Continuous r ∧
          ∀ (t : ℝ) (w : boxEnergySpace a b), ℱ t w = ⟪r t, w⟫_ℝ := by
  rfl

/-- Characterization of `IsAdmissibleBoxForcing`. -/
@[simp, grind =]
theorem isAdmissibleBoxForcing_iff
    (a b : Fin 2 → ℝ)
    (ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b))
    (f : ℝ → ℝ) :
    IsAdmissibleBoxForcing a b ℱ f ↔
      Continuous ℱ ∧
        Continuous f ∧
        (∀ t : ℝ, 0 ≤ f t) ∧
        (∀ (t : ℝ) (w : boxEnergySpace a b), |ℱ t w| ≤ f t * ‖w‖) ∧
        ∃ r : ℝ → boxEnergySpace a b, Continuous r ∧
          ∀ (t : ℝ) (w : boxEnergySpace a b), ℱ t w = ⟪r t, w⟫_ℝ := by
  rfl

/-- Every continuous $V_Q$-valued path $r \in C(\mathbb{R}; V_Q)$ defines an admissible forcing
$\mathcal{F}(t)(w) = \langle r(t), w \rangle_{V_Q}$ with control function
$f(t) = \|r(t)\|_{V_Q}$. -/
theorem isAdmissibleBoxForcing_of_continuous
    (a b : Fin 2 → ℝ) {r : ℝ → boxEnergySpace a b} (hr : Continuous r) :
    IsAdmissibleBoxForcing a b
      (fun t ↦ InnerProductSpace.toDual ℝ (boxEnergySpace a b) (r t))
      (fun t ↦ ‖r t‖) :=
  ⟨(InnerProductSpace.toDual ℝ (boxEnergySpace a b)).continuous.comp hr,
    hr.norm, fun t ↦ norm_nonneg (r t), fun t w ↦ abs_real_inner_le_norm (r t) w,
    ⟨r, hr, fun _ _ ↦ rfl⟩⟩

/-- The zero functional $\mathcal{F} = 0$ with control function $f = 0$ is admissible. -/
theorem isAdmissibleBoxForcing_zero (a b : Fin 2 → ℝ) :
    IsAdmissibleBoxForcing a b 0 0 :=
  ⟨continuous_zero, continuous_zero, fun _ ↦ le_rfl, fun _ _ ↦ by simp,
    ⟨0, continuous_zero, fun _ _ ↦ by simp⟩⟩

/-- Energy radius $R = \bigl(\|u_0\|_{H_Q}^2 + (1 + C_Q^2)\int_{t_{\min}}^{t_{\max}}
f(t)^2\,dt\bigr)^{1/2}$ governing forced Galerkin solutions on $[t_{\min}, t_{\max}]$. -/
noncomputable def boxForcedGalerkinRadius
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ)
    (u₀ : boxVelocitySpace a b) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt
    (‖u₀‖ ^ 2 + (1 + boxPoincareConst a b ^ 2) * ∫ t in Set.Icc tmin tmax, f t ^ 2)

/-- Definitional unfolding of `boxForcedGalerkinRadius`. -/
theorem boxForcedGalerkinRadius_def
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ)
    (u₀ : boxVelocitySpace a b) (f : ℝ → ℝ) :
    boxForcedGalerkinRadius a b tmin tmax u₀ f =
      Real.sqrt
        (‖u₀‖ ^ 2 + (1 + boxPoincareConst a b ^ 2) * ∫ t in Set.Icc tmin tmax, f t ^ 2) := by
  rfl

/-- Nonnegativity of `boxForcedGalerkinRadius`. -/
theorem boxForcedGalerkinRadius_nonneg
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ)
    (u₀ : boxVelocitySpace a b) (f : ℝ → ℝ) :
    0 ≤ boxForcedGalerkinRadius a b tmin tmax u₀ f :=
  Real.sqrt_nonneg _

/-- Squared identity for `boxForcedGalerkinRadius`. -/
theorem sq_boxForcedGalerkinRadius
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ)
    (u₀ : boxVelocitySpace a b) (f : ℝ → ℝ) :
    boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 =
      ‖u₀‖ ^ 2 + (1 + boxPoincareConst a b ^ 2) * ∫ t in Set.Icc tmin tmax, f t ^ 2 := by
  have hnonneg :
      0 ≤ ‖u₀‖ ^ 2 + (1 + boxPoincareConst a b ^ 2) * ∫ t in Set.Icc tmin tmax, f t ^ 2 := by
    have h1 : 0 ≤ ‖u₀‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 1 + boxPoincareConst a b ^ 2 := by positivity
    have h3 : 0 ≤ ∫ t in Set.Icc tmin tmax, f t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  exact Real.sq_sqrt hnonneg

/-- For $f = 0$, `boxForcedGalerkinRadius` reduces to $\|u_0\|_{H_Q}$. -/
@[simp, grind =]
theorem boxForcedGalerkinRadius_zero_forcing
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (u₀ : boxVelocitySpace a b) :
    boxForcedGalerkinRadius a b tmin tmax u₀ 0 = ‖u₀‖ := by
  simp [boxForcedGalerkinRadius_def]

/-- Bochner $L^2([t_{\min}, t_{\max}]; V_Q)$ element represented by a continuous Galerkin
trajectory $U_m : [t_{\min}, t_{\max}] \to H_m$. -/
noncomputable def boxGalerkinLiftLp
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U_m : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U_m (Set.Icc tmin tmax)) :
    Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)) :=
  (memLp_boxGalerkinLift a b (boxGalerkinLift a b m) U_m hU_cont).toLp
    (fun t ↦ boxGalerkinLift a b m (U_m t))

/-- Almost-everywhere pointwise value of `boxGalerkinLiftLp`. -/
theorem coeFn_boxGalerkinLiftLp
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U_m : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U_m (Set.Icc tmin tmax)) :
    (boxGalerkinLiftLp a b tmin tmax m U_m hU_cont : ℝ → boxEnergySpace a b) =ᵐ[
      volume.restrict (Set.Icc tmin tmax)]
      fun t ↦ boxGalerkinLift a b m (U_m t) :=
  (memLp_boxGalerkinLift a b (boxGalerkinLift a b m) U_m hU_cont).coeFn_toLp

/-- Bochner $L^2([t_{\min}, t_{\max}]; H_Q)$ element represented by a continuous Galerkin
trajectory $U_m : [t_{\min}, t_{\max}] \to H_m$. -/
noncomputable def boxGalerkinVelLp
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U_m : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U_m (Set.Icc tmin tmax)) :
    Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)) :=
  (memLp_Icc_of_continuousOn
    ((boxVelocityProj a b).continuous.comp_continuousOn
      ((boxGalerkinLift a b m).continuous.comp_continuousOn hU_cont)) 2).toLp
    (fun t ↦ boxVelocityProj a b (boxGalerkinLift a b m (U_m t)))

/-- Almost-everywhere pointwise value of `boxGalerkinVelLp`. -/
theorem coeFn_boxGalerkinVelLp
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U_m : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U_m (Set.Icc tmin tmax)) :
    (boxGalerkinVelLp a b tmin tmax m U_m hU_cont : ℝ → boxVelocitySpace a b) =ᵐ[
      volume.restrict (Set.Icc tmin tmax)]
      fun t ↦ boxVelocityProj a b (boxGalerkinLift a b m (U_m t)) :=
  (memLp_Icc_of_continuousOn
    ((boxVelocityProj a b).continuous.comp_continuousOn
      ((boxGalerkinLift a b m).continuous.comp_continuousOn hU_cont)) 2).coeFn_toLp

/-- Compatibility `(boxVelocityProj a b).compLp (boxGalerkinLiftLp ...) = boxGalerkinVelLp ...`. -/
@[simp, grind =]
theorem compLp_boxVelocityProj_boxGalerkinLiftLp
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U_m : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U_m (Set.Icc tmin tmax)) :
    (boxVelocityProj a b).compLp (boxGalerkinLiftLp a b tmin tmax m U_m hU_cont) =
      boxGalerkinVelLp a b tmin tmax m U_m hU_cont := by
  apply Lp.ext
  filter_upwards [(boxVelocityProj a b).coeFn_compLp _,
    coeFn_boxGalerkinLiftLp a b tmin tmax m U_m hU_cont,
    coeFn_boxGalerkinVelLp a b tmin tmax m U_m hU_cont] with t h1 h2 h3
  rw [h1, h2, h3]

end AdmissibleForcing

/-! ### 3. Forced and Unforced Spectral Galerkin Families (Theorem 9.1 & Proposition 6.3) -/

section SpectralGalerkinFamilies

private theorem exists_forced_boxGalerkin_solution
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f) (m : ℕ) :
    ∃ U_m : ℝ → boxGalerkinSpace a b m,
      U_m tmin = hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀ ∧
      IsVariationalSolution
        (boxGalerkinDiffusionForm a b m)
        (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
        (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax U_m ∧
      (∀ t ∈ Set.Icc tmin tmax, ‖U_m t‖ ≤ boxForcedGalerkinRadius a b tmin tmax u₀ f) ∧
      (∫ t in Set.Icc tmin tmax,
        boxDiffusionForm a b (boxGalerkinLift a b m (U_m t))
          (boxGalerkinLift a b m (U_m t))) ≤
        boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 ∧
      (∀ (hu_cont : ContinuousOn U_m (Set.Icc tmin tmax)),
        ‖boxGalerkinLiftLp a b tmin tmax m U_m hu_cont‖ ≤
          Real.sqrt (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f) ∧
      (∀ t ∈ Set.Icc tmin tmax,
        ‖U_m t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
          boxDiffusionForm a b (boxGalerkinLift a b m (U_m s))
            (boxGalerkinLift a b m (U_m s)) =
          ‖U_m tmin‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
            ℱ s (boxGalerkinLift a b m (U_m s))) := by
  have hg_int :
      IntegrableOn (fun t ↦ (1 + boxPoincareConst a b ^ 2) * f t ^ 2) (Set.Icc tmin tmax) :=
    (continuous_const.mul (hℱ.2.1.pow 2)).continuousOn.integrableOn_Icc
  have hℱ_m_cont :
      ContinuousOn (fun s ↦ boxGalerkinForcing a b m (ℱ s)) (Set.Icc tmin tmax) :=
    ((precompStrongDual (boxGalerkinLift a b m)).continuous.comp hℱ.1).continuousOn
  have hwork : ∀ t ∈ Set.Icc tmin tmax, ∀ x : boxGalerkinSpace a b m,
      2 * boxGalerkinForcing a b m (ℱ t) x ≤
        (1 + boxPoincareConst a b ^ 2) * f t ^ 2 + boxGalerkinDiffusionForm a b m x x := by
    intro t _ x
    rw [boxGalerkinForcing_apply, boxGalerkinDiffusionForm_apply, boxDiffusionForm_self]
    exact two_mul_dual_apply_le_poincare a b (ℱ t) (hℱ.2.2.1 t) (hℱ.2.2.2.1 t)
      (boxGalerkinLift a b m x)
  have hinit_le :
      ‖hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀‖ ^ 2 +
        ∫ t in Set.Icc tmin tmax, (1 + boxPoincareConst a b ^ 2) * f t ^ 2 ≤
      boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 := by
    have hu₀_le :
        ‖(hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀ :
            boxVelocitySpace a b)‖ ≤ ‖u₀‖ := by
      rw [coe_hilbertBasisProjOnto_apply]
      exact norm_hilbertBasisProj_apply_le (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀
    change ‖hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀‖ ≤
      ‖u₀‖ at hu₀_le
    have hu₀_sq :
        ‖hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀‖ ^ 2 ≤
          ‖u₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu₀_le 2
    rw [sq_boxForcedGalerkinRadius, integral_const_mul]
    linarith
  have hvg := isVariationalGalerkin_boxGalerkin a b m (boxConvectionForm a b)
    (boxConvectionForm_skew a b)
  obtain ⟨U_m, hU_init, hU_sol, hU_norm, hU_diss, hU_energy⟩ :=
    exists_variationalSolution_global_with_energy
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b m (ℱ s))
      (hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀)
      ht hvg.1 hvg.2.1 hℱ_m_cont hg_int (fun _ _ ↦ by positivity) hwork
      (boxForcedGalerkinRadius_nonneg a b tmin tmax u₀ f) hinit_le
  refine ⟨U_m, hU_init, hU_sol, hU_norm, hU_diss, ?_, ?_⟩
  · intro hu_cont
    have hgrad_bound :
        ∫ t in Set.Icc tmin tmax,
          ⟪boxGradProj a b (boxGalerkinLift a b m (U_m t)),
            boxGradProj a b (boxGalerkinLift a b m (U_m t))⟫_ℝ ≤
          boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 := by
      simpa only [boxGalerkinDiffusionForm_apply, boxDiffusionForm_apply] using hU_diss
    have h_toLp := norm_toLp_boxGalerkinLift_le a b (boxGalerkinLift a b m)
      (norm_boxVelocityProj_boxGalerkinLift a b m) ht U_m hu_cont hU_norm hgrad_bound
    have hfac :
        (tmax - tmin) * boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 +
          boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 =
        (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 := by ring
    dsimp only [boxGalerkinLiftLp]
    calc
      ‖(memLp_boxGalerkinLift a b (boxGalerkinLift a b m) U_m hu_cont).toLp
          (fun t ↦ boxGalerkinLift a b m (U_m t))‖
          ≤ Real.sqrt ((tmax - tmin) * boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2 +
              boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2) := h_toLp
      _ = Real.sqrt ((1 + (tmax - tmin)) *
            boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2) := by rw [hfac]
      _ = Real.sqrt (1 + (tmax - tmin)) *
            boxForcedGalerkinRadius a b tmin tmax u₀ f := by
          rw [Real.sqrt_mul (by linarith),
            Real.sqrt_sq (boxForcedGalerkinRadius_nonneg a b tmin tmax u₀ f)]
  · intro t ht_mem
    have he := hU_energy t ht_mem
    have hnorm_init :
        ‖hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀‖ ^ 2 =
          ‖U_m tmin‖ ^ 2 :=
      congrArg (fun x : boxGalerkinSpace a b m ↦ ‖x‖ ^ 2) hU_init.symm
    exact he.trans (congrArg (· + _) hnorm_init)

private theorem norm_hilbertBasisProj_boxVelTraj_sub_le
    (a b : Fin 2 → ℝ) {tmin tmax R R_V Fstar M : ℝ}
    (hR_nn : 0 ≤ R) (hM_nn : 0 ≤ M)
    (hM_sq :
      2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * R) ^ 2 * R_V ^ 2 + 2 * Fstar ^ 2 =
        M ^ 2)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    (hf_memLp : MemLp f 2 (boxIccMeasure tmin tmax))
    (hf_l2 : ∫ t in Set.Icc tmin tmax, |f t| ^ 2 ≤ Fstar ^ 2)
    (n m : ℕ) (U_n : ℝ → boxGalerkinSpace a b n)
    (hU_sol : IsVariationalSolution
      (boxGalerkinDiffusionForm a b n)
      (boxGalerkinConvectionForm a b n (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b n (ℱ s)) tmin tmax U_n)
    (hv_memLp : MemLp (boxLiftTraj a b n U_n) 2 (boxIccMeasure tmin tmax))
    (hv_bdd : ‖hv_memLp.toLp (boxLiftTraj a b n U_n)‖ ≤ R_V)
    (hu_bdd : ∀ t ∈ Set.Icc tmin tmax, ‖boxVelTraj a b n U_n t‖ ≤ R)
    {s t : ℝ} (hs : s ∈ Set.Icc tmin tmax) (ht_mem : t ∈ Set.Icc tmin tmax) :
    ‖hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
        (boxVelocityProj a b (boxLiftTraj a b n U_n t)) -
      hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
        (boxVelocityProj a b (boxLiftTraj a b n U_n s))‖ ≤
      (spectralTestNormSum (boxSpectralFinset a b) (boxScaledEnergyMode a b) m * M) *
        |t - s| ^ ((1 : ℝ) / 2) := by
  have hv_l2 :
      ∫ r in Set.Icc tmin tmax, ‖boxGalerkinLift a b n (U_n r)‖ ^ 2 ≤ R_V ^ 2 := by
    have hnorm_eq :
        ∫ r in Set.Icc tmin tmax, ‖boxGalerkinLift a b n (U_n r)‖ ^ 2 =
          ‖hv_memLp.toLp (boxLiftTraj a b n U_n)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv_memLp.coeFn_toLp] with r hr
      rw [hr, real_inner_self_eq_norm_sq]; rfl
    rw [hnorm_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hv_bdd 2
  have hℱ_meas : AEStronglyMeasurable ℱ (boxIccMeasure tmin tmax) := by
    obtain ⟨r, hr_cont, hr_eq⟩ := hℱ.2.2.2.2
    have hℱ_eq : ℱ = fun t ↦ InnerProductSpace.toDual ℝ (boxEnergySpace a b) (r t) := by
      ext t w; exact hr_eq t w
    rw [hℱ_eq]
    exact (InnerProductSpace.toDual ℝ (boxEnergySpace a b)).continuous.comp_aestronglyMeasurable
      (hr_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
  obtain ⟨h𝒟_memLp, h𝒟_l2⟩ :=
    memLp_and_integral_norm_boxSpectralDualDeriv_sq_le a b n
      hℱ_meas hf_memLp
      (fun r _ ↦ hℱ.2.2.1 r) (fun r _ φ ↦ hℱ.2.2.2.1 r φ)
      hR_nn hu_bdd hv_memLp hv_l2 hf_l2
  rw [hM_sq] at h𝒟_l2
  exact norm_hilbertBasisProj_sub_le_of_dual_l2
    (boxVelocityBasis a b) (boxSpectralFinset a b) m
    (boxVelocityProj a b) (boxScaledEnergyMode a b) hM_nn
    (fun r _ i ↦ inner_boxGalerkinTestProj_scaledMode a b n (U_n r) i)
    (fun r hr i ↦ hasDerivWithinAt_inner_map_variationalSolution hU_sol
      (boxGalerkinTestProj a b n) (boxScaledEnergyMode a b i) hr)
    h𝒟_memLp h𝒟_l2 s hs t ht_mem

private theorem exists_subseq_boxVel_Lp_and_uniform_proj
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ}
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
    (hU_cont : ∀ m : ℕ, ContinuousOn (U_m m) (Set.Icc tmin tmax))
    (hU_sol : ∀ m : ℕ, IsVariationalSolution
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax (U_m m))
    (hU_norm : ∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax,
      ‖U_m m t‖ ≤ boxForcedGalerkinRadius a b tmin tmax u₀ f)
    (hU_vnorm : ∀ m : ℕ,
      ‖boxGalerkinLiftLp a b tmin tmax m (U_m m) (hU_cont m)‖ ≤
        Real.sqrt (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f) :
    ∃ (φ₁ : ℕ → ℕ)
      (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))),
      StrictMono φ₁ ∧
      Tendsto
        (fun k ↦ boxGalerkinVelLp a b tmin tmax (φ₁ k) (U_m (φ₁ k)) (hU_cont (φ₁ k)))
        atTop (𝓝 u_H) ∧
      ∀ m : ℕ, ∃ w_m : ℝ → boxVelocitySpace a b,
        TendstoUniformlyOn
          (fun k t ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
            (boxVelocityProj a b (boxGalerkinLift a b (φ₁ k) (U_m (φ₁ k) t))))
          w_m atTop (Set.Icc tmin tmax) := by
  have hv_cont : ∀ n : ℕ, ContinuousOn (boxLiftTraj a b n (U_m n)) (Set.Icc tmin tmax) :=
    fun n ↦ (boxGalerkinLift a b n).continuous.comp_continuousOn (hU_cont n)
  have hv_memLp : ∀ n : ℕ, MemLp (boxLiftTraj a b n (U_m n)) 2 (boxIccMeasure tmin tmax) :=
    fun n ↦ memLp_boxGalerkinLift a b (boxGalerkinLift a b n) (U_m n) (hU_cont n)
  have hu_memLp :
      ∀ n : ℕ, MemLp (boxVelTraj a b n (U_m n)) 2 (volume.restrict (Set.Icc tmin tmax)) :=
    fun n ↦ memLp_Icc_of_continuousOn
      ((boxVelocityProj a b).continuous.comp_continuousOn (hv_cont n)) 2
  have hv_toLp_eq : ∀ n : ℕ,
      (hv_memLp n).toLp (boxLiftTraj a b n (U_m n)) =
        boxGalerkinLiftLp a b tmin tmax n (U_m n) (hU_cont n) := fun _ ↦ rfl
  have hu_toLp_eq : ∀ n : ℕ,
      (hu_memLp n).toLp (boxVelTraj a b n (U_m n)) =
        boxGalerkinVelLp a b tmin tmax n (U_m n) (hU_cont n) := fun _ ↦ rfl
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = boxForcedGalerkinRadius a b tmin tmax u₀ f := ⟨_, rfl⟩
  have hR_nn : 0 ≤ R := hR_def ▸ boxForcedGalerkinRadius_nonneg a b tmin tmax u₀ f
  obtain ⟨R_V, hRV_def⟩ : ∃ R_V : ℝ, R_V = Real.sqrt (1 + (tmax - tmin)) * R := ⟨_, rfl⟩
  have hv_bdd : ∀ n : ℕ, ‖(hv_memLp n).toLp (boxLiftTraj a b n (U_m n))‖ ≤ R_V := fun n ↦ by
    rw [hv_toLp_eq, hRV_def, hR_def]; exact hU_vnorm n
  have hu_bdd : ∀ n : ℕ, ∀ t ∈ Set.Icc tmin tmax, ‖boxVelTraj a b n (U_m n) t‖ ≤ R :=
    fun n t ht_m ↦ by rw [norm_boxVelTraj_eq, hR_def]; exact hU_norm n t ht_m
  have hf_memLp : MemLp f 2 (boxIccMeasure tmin tmax) :=
    memLp_Icc_of_continuousOn hℱ.2.1.continuousOn 2
  obtain ⟨Fstar, hFstar_def⟩ :
      ∃ Fstar : ℝ, Fstar = Real.sqrt (∫ t in Set.Icc tmin tmax, f t ^ 2) := ⟨_, rfl⟩
  have hf_l2 : ∫ t in Set.Icc tmin tmax, |f t| ^ 2 ≤ Fstar ^ 2 := by
    have hnonneg : 0 ≤ ∫ t in Set.Icc tmin tmax, f t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have habs : (fun t ↦ |f t| ^ 2) = fun t ↦ f t ^ 2 := by ext t; exact sq_abs (f t)
    rw [hFstar_def, habs, Real.sq_sqrt hnonneg]
  obtain ⟨M, hM_def⟩ :
      ∃ M : ℝ,
        M = Real.sqrt (2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * R) ^ 2 * R_V ^ 2 +
          2 * Fstar ^ 2) := ⟨_, rfl⟩
  have hM_nn : 0 ≤ M := hM_def ▸ Real.sqrt_nonneg _
  have hM_sq :
      2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * R) ^ 2 * R_V ^ 2 + 2 * Fstar ^ 2 =
        M ^ 2 := by
    have hnonneg :
        0 ≤ 2 * (1 + boxConvectionConst * boxLadyzhenskayaConst * R) ^ 2 * R_V ^ 2 +
          2 * Fstar ^ 2 := by
      have h1 : 0 ≤ boxConvectionConst := boxConvectionConst_pos.le
      have h2 : 0 ≤ boxLadyzhenskayaConst := boxLadyzhenskayaConst_nonneg
      have hRV_nn : 0 ≤ R_V := hRV_def ▸ mul_nonneg (Real.sqrt_nonneg _) hR_nn
      positivity
    rw [hM_def]
    exact (Real.sq_sqrt hnonneg).symm
  obtain ⟨φ₁, u_H, hφ₁, huH_lim, hw₁⟩ :=
    exists_subseq_tendsto_Lp_and_uniform_proj
      (boxVelocityBasis a b) (boxSpectralFinset_mono a b) (iUnion_boxSpectralFinset a b)
      (isCompactOperator_boxVelocityProj a b) (by norm_num : (0 : ℝ) < 1 / 2)
      hv_cont hv_memLp hu_memLp hv_bdd hu_bdd
      (fun m ↦ ⟨spectralTestNormSum (boxSpectralFinset a b) (boxScaledEnergyMode a b) m * M,
        fun n s hs t ht_mem ↦
          norm_hilbertBasisProj_boxVelTraj_sub_le a b hR_nn hM_nn hM_sq hℱ hf_memLp hf_l2
            n m (U_m n) (hU_sol n) (hv_memLp n) (hv_bdd n) (hu_bdd n) hs ht_mem⟩)
  exact ⟨φ₁, u_H, hφ₁, huH_lim, hw₁⟩

private theorem exists_subseq_forced_boxGalerkin_limits
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ}
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
    (hU_cont : ∀ m : ℕ, ContinuousOn (U_m m) (Set.Icc tmin tmax))
    (hU_sol : ∀ m : ℕ, IsVariationalSolution
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax (U_m m))
    (hU_norm : ∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax,
      ‖U_m m t‖ ≤ boxForcedGalerkinRadius a b tmin tmax u₀ f)
    (hU_vnorm : ∀ m : ℕ,
      ‖boxGalerkinLiftLp a b tmin tmax m (U_m m) (hU_cont m)‖ ≤
        Real.sqrt (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f) :
    ∃ (φ : ℕ → ℕ)
      (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))),
      StrictMono φ ∧
      Tendsto
        (fun k ↦ boxGalerkinVelLp a b tmin tmax (φ k) (U_m (φ k)) (hU_cont (φ k)))
        atTop (𝓝 u_H) ∧
      (∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
        Tendsto
          (fun k ↦ ⟪boxGalerkinLiftLp a b tmin tmax (φ k) (U_m (φ k)) (hU_cont (φ k)), ψ⟫_ℝ)
          atTop (𝓝 ⟪u_V, ψ⟫_ℝ)) ∧
      (boxVelocityProj a b).compLp u_V = u_H ∧
      ‖u_V‖ ≤ Real.sqrt (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f ∧
      ∀ m : ℕ, ∃ w_m : ℝ → boxVelocitySpace a b,
        TendstoUniformlyOn
          (fun k t ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
            (boxVelocityProj a b (boxGalerkinLift a b (φ k) (U_m (φ k) t))))
          w_m atTop (Set.Icc tmin tmax) := by
  obtain ⟨φ₁, u_H, hφ₁, huH_lim, hw₁⟩ :=
    exists_subseq_boxVel_Lp_and_uniform_proj a b u₀ hℱ U_m hU_cont hU_sol hU_norm hU_vnorm
  obtain ⟨u_V, huV_norm, φ₂, hφ₂, huV_weak⟩ :=
    exists_subseq_weak_inner_tendsto_of_bounded
      (x := fun k ↦ boxGalerkinLiftLp a b tmin tmax (φ₁ k) (U_m (φ₁ k)) (hU_cont (φ₁ k)))
      (fun k ↦ hU_vnorm (φ₁ k))
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have huH_sub :
      Tendsto
        (fun j ↦ boxGalerkinVelLp a b tmin tmax ((φ₁ ∘ φ₂) j)
          (U_m ((φ₁ ∘ φ₂) j)) (hU_cont ((φ₁ ∘ φ₂) j)))
        atTop (𝓝 u_H) :=
    huH_lim.comp hφ₂.tendsto_atTop
  have hJuV : (boxVelocityProj a b).compLp u_V = u_H :=
    eq_of_weak_inner_tendsto_and_tendsto
      (x_k := fun j ↦ (boxVelocityProj a b).compLp
        (boxGalerkinLiftLp a b tmin tmax ((φ₁ ∘ φ₂) j)
          (U_m ((φ₁ ∘ φ₂) j)) (hU_cont ((φ₁ ∘ φ₂) j))))
      (weak_inner_tendsto_comp ((boxVelocityProj a b).compLpL 2 (boxIccMeasure tmin tmax)) huV_weak)
      (by simpa only [compLp_boxVelocityProj_boxGalerkinLiftLp] using huH_sub)
  have hw_sub :
      ∀ m : ℕ, ∃ w_m : ℝ → boxVelocitySpace a b,
        TendstoUniformlyOn
          (fun k t ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
            (boxVelocityProj a b (boxGalerkinLift a b ((φ₁ ∘ φ₂) k) (U_m ((φ₁ ∘ φ₂) k) t))))
          w_m atTop (Set.Icc tmin tmax) := fun m ↦ by
    obtain ⟨w_m, hw_m⟩ := hw₁ m
    refine ⟨w_m, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hw_m ⊢
    intro ε hε
    exact hφ₂.tendsto_atTop.eventually (hw_m ε hε)
  exact ⟨φ₁ ∘ φ₂, u_H, u_V, hφ, huH_sub, huV_weak, hJuV, huV_norm, hw_sub⟩

/-- Theorem 9.1 (`thm:forced-galerkin`, `eq:forced-bounds`):
for every rectangle $Q \subset \mathbb{R}^2$, interval $[t_{\min}, t_{\max}]$ ($t_{\min} \le
t_{\max}$), initial datum $u_0 \in H_Q$, and admissible forcing $\mathcal{F}$ with control function
$f$, every Galerkin space $H_m$ admits a global solution $U_m : [t_{\min}, t_{\max}] \to H_m$
with $U_m(t_{\min}) = P_m u_0$ obeying uniform $L^\infty(I; H_m)$, dissipation, and $L^2(I; V_Q)$
bounds with radius $R$, and there exist a strictly increasing subsequence $\varphi : \mathbb{N} \to
\mathbb{N}$ and limits $u_H \in L^2(I; H_Q)$, $u_V \in L^2(I; V_Q)$ such that
$J_Q E_{\varphi(k)} U_{\varphi(k)} \to u_H$ strongly in $L^2(I; H_Q)$,
$E_{\varphi(k)} U_{\varphi(k)} \rightharpoonup u_V$ weakly in $L^2(I; V_Q)$,
$J_Q u_V = u_H$, and every fixed finite-dimensional projection converges uniformly on $I$. -/
theorem exists_forced_boxSpectralGalerkin_family
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f) :
    ∃ (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
      (hU_cont : ∀ m : ℕ, ContinuousOn (U_m m) (Set.Icc tmin tmax))
      (φ : ℕ → ℕ)
      (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))),
      (∀ m : ℕ,
        U_m m tmin = hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀) ∧
      (∀ m : ℕ, IsVariationalSolution
        (boxGalerkinDiffusionForm a b m)
        (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
        (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax (U_m m)) ∧
      (∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax,
        ‖U_m m t‖ ≤ boxForcedGalerkinRadius a b tmin tmax u₀ f) ∧
      (∀ m : ℕ, ∫ t in Set.Icc tmin tmax,
        boxDiffusionForm a b (boxGalerkinLift a b m (U_m m t))
          (boxGalerkinLift a b m (U_m m t)) ≤
        boxForcedGalerkinRadius a b tmin tmax u₀ f ^ 2) ∧
      (∀ m : ℕ,
        ‖boxGalerkinLiftLp a b tmin tmax m (U_m m) (hU_cont m)‖ ≤
          Real.sqrt (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f) ∧
      (∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax,
        ‖U_m m t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
          boxDiffusionForm a b (boxGalerkinLift a b m (U_m m s))
            (boxGalerkinLift a b m (U_m m s)) =
          ‖U_m m tmin‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
            ℱ s (boxGalerkinLift a b m (U_m m s))) ∧
      StrictMono φ ∧
      Tendsto
        (fun k ↦ boxGalerkinVelLp a b tmin tmax (φ k) (U_m (φ k)) (hU_cont (φ k)))
        atTop (𝓝 u_H) ∧
      (∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
        Tendsto
          (fun k ↦ ⟪boxGalerkinLiftLp a b tmin tmax (φ k) (U_m (φ k)) (hU_cont (φ k)), ψ⟫_ℝ)
          atTop (𝓝 ⟪u_V, ψ⟫_ℝ)) ∧
      (boxVelocityProj a b).compLp u_V = u_H ∧
      ‖u_V‖ ≤ Real.sqrt (1 + (tmax - tmin)) * boxForcedGalerkinRadius a b tmin tmax u₀ f ∧
      ∀ m : ℕ, ∃ w_m : ℝ → boxVelocitySpace a b,
        TendstoUniformlyOn
          (fun k t ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
            (boxVelocityProj a b (boxGalerkinLift a b (φ k) (U_m (φ k) t))))
          w_m atTop (Set.Icc tmin tmax) := by
  choose U_m hU_init hU_sol hU_norm hU_diss hU_vnorm hU_energy using
    fun m : ℕ ↦ exists_forced_boxGalerkin_solution a b ht u₀ hℱ m
  have hU_cont : ∀ m : ℕ, ContinuousOn (U_m m) (Set.Icc tmin tmax) :=
    fun m ↦ ((isVariationalSolution_iff _ _ _ _ _ _).mp (hU_sol m)).1
  obtain ⟨φ, u_H, u_V, hφ, huH_sub, huV_weak, hJuV, huV_norm, hw_sub⟩ :=
    exists_subseq_forced_boxGalerkin_limits a b u₀ hℱ U_m hU_cont hU_sol hU_norm
      (fun m ↦ hU_vnorm m (hU_cont m))
  exact ⟨U_m, hU_cont, φ, u_H, u_V,
    hU_init, hU_sol, hU_norm, hU_diss, fun m ↦ hU_vnorm m (hU_cont m), hU_energy,
    hφ, huH_sub, huV_weak, hJuV, huV_norm, hw_sub⟩

/-- Proposition 6.3 (`prop:box-zero-forcing-spectral-family`, `eq:box-zero-h-bound`,
`eq:box-zero-energy-bound`):
specialization of the spectral Galerkin construction to zero forcing $\mathcal{F} = 0$, $f = 0$,
yielding solutions $U_m : [t_{\min}, t_{\max}] \to H_m$ with $U_m(t_{\min}) = P_m u_0$,
$\sup_{t \in [t_{\min}, t_{\max}]} \|U_m(t)\|_{H_m} \le \|u_0\|_{H_Q}$,
$\|E_m U_m\|_{L^2(t_{\min}, t_{\max}; V_Q)} \le \sqrt{1 + (t_{\max} - t_{\min})}\,\|u_0\|_{H_Q}$,
strong convergence $J_Q E_m U_m(t_{\min}) = P_m u_0 \to u_0$ in $H_Q$, and a subsequence of
$(J_Q E_m U_m)_m$ converging strongly in $L^2(t_{\min}, t_{\max}; H_Q)$. -/
theorem exists_unforced_boxSpectralGalerkin_family
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    (u₀ : boxVelocitySpace a b) :
    ∃ (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
      (hU_cont : ∀ m : ℕ, ContinuousOn (U_m m) (Set.Icc tmin tmax))
      (φ : ℕ → ℕ)
      (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))),
      (∀ m : ℕ,
        U_m m tmin = hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀) ∧
      (∀ m : ℕ, IsVariationalSolution
        (boxGalerkinDiffusionForm a b m)
        (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
        0 tmin tmax (U_m m)) ∧
      (∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax, ‖U_m m t‖ ≤ ‖u₀‖) ∧
      (∀ m : ℕ, ∫ t in Set.Icc tmin tmax,
        boxDiffusionForm a b (boxGalerkinLift a b m (U_m m t))
          (boxGalerkinLift a b m (U_m m t)) ≤ ‖u₀‖ ^ 2) ∧
      (∀ m : ℕ,
        ‖boxGalerkinLiftLp a b tmin tmax m (U_m m) (hU_cont m)‖ ≤
          Real.sqrt (1 + (tmax - tmin)) * ‖u₀‖) ∧
      Tendsto
        (fun m ↦ boxVelocityProj a b (boxGalerkinLift a b m (U_m m tmin)))
        atTop (𝓝 u₀) ∧
      StrictMono φ ∧
      Tendsto
        (fun k ↦ boxGalerkinVelLp a b tmin tmax (φ k) (U_m (φ k)) (hU_cont (φ k)))
        atTop (𝓝 u_H) ∧
      (∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
        Tendsto
          (fun k ↦ ⟪boxGalerkinLiftLp a b tmin tmax (φ k) (U_m (φ k)) (hU_cont (φ k)), ψ⟫_ℝ)
          atTop (𝓝 ⟪u_V, ψ⟫_ℝ)) ∧
      (boxVelocityProj a b).compLp u_V = u_H := by
  obtain ⟨U_m, hU_cont, φ, u_H, u_V, hU_init, hU_sol, hU_norm, hU_diss, hU_vnorm, _,
    hφ, huH_lim, huV_weak, hJuV, _, _⟩ :=
    exists_forced_boxSpectralGalerkin_family a b ht u₀ (isAdmissibleBoxForcing_zero a b)
  rw [boxForcedGalerkinRadius_zero_forcing] at hU_norm hU_diss hU_vnorm
  have hsol0 : ∀ m : ℕ, IsVariationalSolution
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      0 tmin tmax (U_m m) := fun m ↦ by
    have h0 :
        (fun s ↦ boxGalerkinForcing a b m ((0 : ℝ → StrongDual ℝ (boxEnergySpace a b)) s)) = 0 := by
      ext s x; rfl
    have hm := hU_sol m
    rwa [h0] at hm
  have hinit_lim :
      Tendsto (fun m ↦ boxVelocityProj a b (boxGalerkinLift a b m (U_m m tmin)))
        atTop (𝓝 u₀) := by
    have heq : (fun m ↦ boxVelocityProj a b (boxGalerkinLift a b m (U_m m tmin))) =
        fun m ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀ := by
      ext m
      rw [boxVelocityProj_boxGalerkinLift, hU_init m, coe_hilbertBasisProjOnto_apply]
    rw [heq]
    exact tendsto_hilbertBasisProj_boxVelocityBasis a b u₀
  exact ⟨U_m, hU_cont, φ, u_H, u_V,
    hU_init, hsol0, hU_norm, hU_diss, hU_vnorm, hinit_lim, hφ, huH_lim, huV_weak, hJuV⟩

end SpectralGalerkinFamilies

end Papers.arxiv_2609_33033
