module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.AuxiliaryEstimates
public import PaperLib.Analysis.Microlocal.SphereStationaryPhase
public import PaperLib.Analysis.Microlocal.NonstationaryPhase

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Lambert Cone Chart, Tangential IBP, and Vector-Field Jet Estimates

This module constructs local smooth Lambert coordinates on the characteristic cone $\mathcal{C}$,
reduces the localized dyadic cone integral $I^\beta_{\varkappa, j}(\tau)$ to an oscillatory
integral on the parameter ball in `ParamQ d n`, and establishes iterated vector-field integration
by parts and $C^k$ jet bounds for Lemma 5 and Lemma 6 of `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.ParamU`, `Papers.arxiv_2605_05839.ParamQ`,
  `Papers.arxiv_2605_05839.coneChart`: Lambert chart coordinates on $\Sigma \times \mathbb{R}_+$
  and its smooth extension to the parameter ball.
- `Papers.arxiv_2605_05839.exists_coneParam_polar`,
  `Papers.arxiv_2605_05839.exists_fderiv_coneChart_eq`: polar chart existence and tangent
  surjectivity onto $T_{z^*}\mathcal{C}$.
- `Papers.arxiv_2605_05839.cutoffRayIntegral_eq_integral_paramQ`: coordinate change reducing
  `cutoffRayIntegral` to `ParamQ d n`.
- `Papers.arxiv_2605_05839.norm_oscillatory_le_integral_transposeVecFieldOp`,
  `Papers.arxiv_2605_05839.exists_norm_transposeVecFieldOp_iterate_mul_comp_le`: iterated
  transpose vector-field integration by parts and uniform jet derivative bounds.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 6 setup for Lemmas 5 and 6 `\label{lemma-cover2}`, `\label{lemma-cover3}`
    (lines 846–970).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Lambert Chart Coordinates and Tangent Space Surjectivity -/

/-- Tangent parameter space $\mathbb{R}^d \times \mathbb{R}^n$ for the cone chart. -/
abbrev ParamU (d n : ℕ) : Type := WithLp 2 (BarX d × BarY n)

/-- Radial-and-angular parameter space $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^n$ for
the cone chart. -/
abbrev ParamQ (d n : ℕ) : Type := WithLp 2 (ℝ × ParamU d n)

/-- Continuous linear projection onto the radial coordinate of `ParamQ d n`. -/
def qRCLM (d n : ℕ) : ParamQ d n →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ (ParamU d n)

/-- Continuous linear projection onto the angular parameter `ParamU d n` of `ParamQ d n`. -/
def qUCLM (d n : ℕ) : ParamQ d n →L[ℝ] ParamU d n := WithLp.sndL 2 ℝ ℝ (ParamU d n)

/-- Continuous linear projection onto the first angular component `BarX d` of `ParamU d n`. -/
def uXCLM (d n : ℕ) : ParamU d n →L[ℝ] BarX d := WithLp.fstL 2 ℝ (BarX d) (BarY n)

/-- Continuous linear projection onto the second angular component `BarY n` of `ParamU d n`. -/
def uYCLM (d n : ℕ) : ParamU d n →L[ℝ] BarY n := WithLp.sndL 2 ℝ (BarX d) (BarY n)

/-- Continuous linear map assembling $(\xi, \eta) \in \mathrm{SpaceX}\, d \times
\mathrm{SpaceY}\, n$ into `Spacetime d n`. -/
def mkXYCLM (d n : ℕ) : SpaceX d × SpaceY n →L[ℝ] Spacetime d n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ mkXY p.1 p.2
      map_add' := fun p q ↦ mkXY_add p.1 q.1 p.2 q.2
      map_smul' := fun r p ↦ mkXY_smul r p.1 p.2 }

@[simp]
lemma qRCLM_apply (d n : ℕ) (q : ParamQ d n) : qRCLM d n q = q.fst := by rfl

@[simp]
lemma qUCLM_apply (d n : ℕ) (q : ParamQ d n) : qUCLM d n q = q.snd := by rfl

@[simp]
lemma uXCLM_apply (d n : ℕ) (u : ParamU d n) : uXCLM d n u = u.fst := by rfl

@[simp]
lemma uYCLM_apply (d n : ℕ) (u : ParamU d n) : uYCLM d n u = u.snd := by rfl

@[simp]
lemma mkXYCLM_apply (d n : ℕ) (p : SpaceX d × SpaceY n) : mkXYCLM d n p = mkXY p.1 p.2 := by rfl

lemma norm_fst_le {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] (z : WithLp 2 (A × B)) :
    ‖z.fst‖ ≤ ‖z‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.snd‖]

lemma norm_snd_le {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] (z : WithLp 2 (A × B)) :
    ‖z.snd‖ ≤ ‖z‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖]

lemma contDiff_of_tsupport_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (hsupp : tsupport f ⊆ Ω) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ Ω
  · exact (hf x hx).contDiffAt (hΩ.mem_nhds hx)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h ↦ hx (hsupp h)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private lemma sum_choose_mul_le {m : ℕ} {f : ℕ → ℝ} (B S : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ≤ m, f i ≤ S) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B * f i ≤ (2 : ℝ) ^ m * B * S := by
  refine (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (hf i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (mul_nonneg (Nat.cast_nonneg _) hB)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    show (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m from by
      exact_mod_cast Nat.sum_range_choose m]

private lemma half_lt_inner_of_norm_sub_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ ζ : sphere (0 : F) 1} (h : ‖(ζ : F) - (θ : F)‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) < ⟪(θ : F), (ζ : F)⟫_ℝ := by
  have hsq : ‖(ζ : F) - (θ : F)‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg ((ζ : F) - (θ : F))]
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere θ, real_inner_comm] at hsq
  linarith

lemma contDiffOn_lambertSphereCap_ball {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F) :
    ContDiffOn ℝ ∞ (Microlocal.lambertSphereCap θ U) (ball (0 : E) 1) := by
  rw [show Microlocal.lambertSphereCap θ U = fun u ↦
      (1 - ‖u‖ ^ 2 / 2) • (θ : F) + Real.sqrt (1 - ‖u‖ ^ 2 / 4) • U u from
    funext (Microlocal.lambertSphereCap_def θ U)]
  intro u hu; rw [mem_ball_zero_iff] at hu
  have hpos : 1 - ‖u‖ ^ 2 / 4 ≠ 0 := by nlinarith [norm_nonneg u]
  have hnsq : ContDiff ℝ ∞ (fun v : E ↦ ‖v‖ ^ 2) := contDiff_norm_sq ℝ
  exact (((contDiffAt_const.sub (hnsq.contDiffAt.div_const 2)).smul contDiffAt_const).add
    (((contDiffAt_const.sub (hnsq.contDiffAt.div_const 4)).sqrt hpos).smul
      U.toContinuousLinearMap.contDiff.contDiffAt)).contDiffWithinAt

private lemma hasFDerivAt_lambertSphereCap_zero {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F) :
    HasFDerivAt (Microlocal.lambertSphereCap θ U) U.toContinuousLinearMap 0 := by
  have hnsq0 : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
  have hd : ∀ c : ℝ, HasFDerivAt (fun u : E ↦ 1 - ‖u‖ ^ 2 * c) (0 : E →L[ℝ] ℝ) 0 := fun c ↦ by
    refine ((hasFDerivAt_const (1 : ℝ) (0 : E)).sub (hnsq0.mul_const c)).congr_fderiv ?_
    ext v; simp
  have hrad0 : HasFDerivAt (fun u : E ↦ Real.sqrt (1 - ‖u‖ ^ 2 * 4⁻¹)) (0 : E →L[ℝ] ℝ) 0 := by
    refine ((hd 4⁻¹).sqrt (by norm_num)).congr_fderiv ?_; ext v; simp
  rw [show Microlocal.lambertSphereCap θ U = fun u ↦
      (1 - ‖u‖ ^ 2 * 2⁻¹) • (θ : F) + Real.sqrt (1 - ‖u‖ ^ 2 * 4⁻¹) • U u from
    funext fun u ↦ by simp [Microlocal.lambertSphereCap_def, div_eq_mul_inv]]
  refine (((hd 2⁻¹).smul_const (θ : F)).add
    (hrad0.smul U.toContinuousLinearMap.hasFDerivAt)).congr_fderiv ?_; ext v; simp

private lemma range_linearIsometry_eq_orthogonal_singleton {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ζ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(ζ : F), U u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F) :
    LinearMap.range U.toLinearMap = (ℝ ∙ (ζ : F))ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩; rw [Submodule.mem_orthogonal]; intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; simp [inner_smul_left, hU u]
  · have h1 := U.toLinearMap.finrank_range_of_inj U.injective
    have h2 : Module.finrank ℝ (ℝ ∙ (ζ : F)) = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by simp))
    have h3 := (ℝ ∙ (ζ : F)).finrank_add_finrank_orthogonal; omega

lemma exists_coneParam_polar {d n : ℕ} {zStar : Spacetime d n} (hz : zStar ∈ coneC d n) :
    ∃ (rStar : ℝ) (ζStar : SphereX d) (σStar : SphereY n)
      (Um : BarX d →ₗᵢ[ℝ] SpaceX d) (Up : BarY n →ₗᵢ[ℝ] SpaceY n),
      0 < rStar ∧ (∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0) ∧
      (∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0) ∧ coneParam ζStar σStar rStar = zStar := by
  rcases mem_coneC_iff.mp hz with ⟨hz0, hups⟩; rw [upsilon_def, sub_eq_zero] at hups
  let rStar : ℝ := ‖fstX zStar‖
  have hrStar_pos : 0 < rStar := by
    by_contra! hle
    have h0 : ‖fstX zStar‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact hz0 (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sq_spacetime_eq, ← hups, h0]; ring)))
  have hnormY : ‖sndY zStar‖ = rStar := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hups.symm
  let ζStar : SphereX d := ⟨rStar⁻¹ • fstX zStar, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hrStar_pos), inv_mul_cancel₀ hrStar_pos.ne']⟩
  let σStar : SphereY n := ⟨rStar⁻¹ • sndY zStar, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hrStar_pos), hnormY, inv_mul_cancel₀ hrStar_pos.ne']⟩
  obtain ⟨Um, hUm⟩ := Microlocal.exists_orthogonal_linearIsometry finrank_euclideanSpace_fin ζStar
  obtain ⟨Up, hUp⟩ := Microlocal.exists_orthogonal_linearIsometry finrank_euclideanSpace_fin σStar
  refine ⟨rStar, ζStar, σStar, Um, Up, hrStar_pos, hUm, hUp, ?_⟩
  rw [coneParam_def]
  simp only [ζStar, σStar, smul_smul, mul_inv_cancel₀ hrStar_pos.ne', one_smul, mkXY_fstX_sndY]

/-- Local Lambert polar parameterization $\Psi : \mathbb{R} \times \mathbb{R}^d \times
\mathbb{R}^n \to \mathcal{C}$ of the characteristic cone around $(\zeta^*, \sigma^*)$. -/
def coneChart {d n : ℕ} {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0) (q : ParamQ d n) : Spacetime d n :=
  coneParam (Microlocal.lambertSphereCapPoint hUm q.snd.fst)
    (Microlocal.lambertSphereCapPoint hUp q.snd.snd) q.fst

/-- Ambient smooth extension of `coneChart` used to differentiate across the unit sphere chart. -/
def coneChartSmooth {d n : ℕ} (ζStar : SphereX d) (σStar : SphereY n)
    (Um : BarX d →ₗᵢ[ℝ] SpaceX d) (Up : BarY n →ₗᵢ[ℝ] SpaceY n)
    (q : ParamQ d n) : Spacetime d n :=
  mkXYCLM d n
    (qRCLM d n q • Microlocal.lambertSphereCap ζStar Um (uXCLM d n (qUCLM d n q)),
      qRCLM d n q • Microlocal.lambertSphereCap σStar Up (uYCLM d n (qUCLM d n q)))

@[simp]
lemma coneChart_rStar_zero {d n : ℕ} (rStar : ℝ) {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0) :
    coneChart hUm hUp (WithLp.toLp 2 (rStar, (0 : ParamU d n))) = coneParam ζStar σStar rStar := by
  rw [coneChart]; simp [WithLp.toLp_fst, WithLp.toLp_snd, Microlocal.lambertSphereCapPoint_zero]

@[simp]
lemma coneChartSmooth_apply {d n : ℕ} (ζStar : SphereX d) (σStar : SphereY n)
    (Um : BarX d →ₗᵢ[ℝ] SpaceX d) (Up : BarY n →ₗᵢ[ℝ] SpaceY n) (q : ParamQ d n) :
    coneChartSmooth ζStar σStar Um Up q =
      mkXY (q.fst • Microlocal.lambertSphereCap ζStar Um q.snd.fst)
        (q.fst • Microlocal.lambertSphereCap σStar Up q.snd.snd) := by rfl

lemma coneChart_eq_coneChartSmooth_of_ball {d n : ℕ}
    {rStar : ℝ} {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    {δ : ℝ} (hδ1 : δ ≤ rStar / 2) (hδ2 : δ ≤ 1 / 2) :
    let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
    ∀ q ∈ ball q₀ δ, rStar / 2 < q.fst ∧ q.fst < 3 * rStar / 2 ∧
      ‖q.snd.fst‖ < 1 / 2 ∧ ‖q.snd.snd‖ < 1 / 2 ∧
      coneChart hUm hUp q = coneChartSmooth ζStar σStar Um Up q := by
  intro q₀ q hq
  have hnorm : ‖q - q₀‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hq
  have h1 : |q.fst - rStar| < δ := by
    simpa [q₀, Real.norm_eq_abs] using (norm_fst_le (q - q₀)).trans_lt hnorm
  have heq : (q - q₀).snd = q.snd := by simp [q₀]
  have hu1 : ‖q.snd.fst‖ < 1 / 2 :=
    ((norm_fst_le q.snd).trans (heq ▸ norm_snd_le (q - q₀))).trans_lt hnorm |>.trans_le hδ2
  have hu2 : ‖q.snd.snd‖ < 1 / 2 :=
    ((norm_snd_le q.snd).trans (heq ▸ norm_snd_le (q - q₀))).trans_lt hnorm |>.trans_le hδ2
  rcases abs_lt.mp h1 with ⟨_, _⟩
  refine ⟨by linarith, by linarith, hu1, hu2, ?_⟩
  rw [coneChart, coneChartSmooth, coneParam_def, mkXYCLM]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    qRCLM, qUCLM, uXCLM, uYCLM, WithLp.fstL_apply, WithLp.sndL_apply,
    Microlocal.coe_lambertSphereCapPoint_of_norm_le hUm (hu1.le.trans (by norm_num)),
    Microlocal.coe_lambertSphereCapPoint_of_norm_le hUp (hu2.le.trans (by norm_num))]

lemma contDiffOn_coneChart {d n : ℕ}
    {rStar : ℝ} {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    {δ : ℝ} (hδ1 : δ ≤ rStar / 2) (hδ2 : δ ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (coneChart hUm hUp) (ball (WithLp.toLp 2 (rStar, (0 : ParamU d n))) δ) := by
  have hprop := coneChart_eq_coneChartSmooth_of_ball hUm hUp hδ1 hδ2
  refine ContDiffOn.congr (f := coneChartSmooth ζStar σStar Um Up) (fun q hq ↦ ?_)
    fun q hq ↦ (hprop q hq).2.2.2.2
  have hp := hprop q hq
  have hx := ((contDiffOn_lambertSphereCap_ball ζStar Um _
    (mem_ball_zero_iff.mpr (hp.2.2.1.trans (by norm_num)))).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hp.2.2.1.trans (by norm_num))))).comp q
    ((uXCLM d n).comp (qUCLM d n)).contDiff.contDiffAt
  have hy := ((contDiffOn_lambertSphereCap_ball σStar Up _
    (mem_ball_zero_iff.mpr (hp.2.2.2.1.trans (by norm_num)))).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hp.2.2.2.1.trans (by norm_num))))).comp q
    ((uYCLM d n).comp (qUCLM d n)).contDiff.contDiffAt
  exact ((mkXYCLM d n).contDiff.contDiffAt.comp q
    (((qRCLM d n).contDiff.contDiffAt.smul hx).prodMk
      ((qRCLM d n).contDiff.contDiffAt.smul hy))).contDiffWithinAt

private lemma hasFDerivAt_smul_lambertCap {F E Q : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (rStar : ℝ) (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F)
    (rL : Q →L[ℝ] ℝ) (p : Q →L[ℝ] E) (q₀ : Q) (hr₀ : rL q₀ = rStar) (hp₀ : p q₀ = 0) :
    HasFDerivAt (fun q ↦ rL q • Microlocal.lambertSphereCap θ U (p q))
      (rL.smulRight (θ : F) + rStar • U.toContinuousLinearMap.comp p) q₀ := by
  have hcap : HasFDerivAt (Microlocal.lambertSphereCap θ U) U.toContinuousLinearMap (p q₀) := by
    rw [hp₀]; exact hasFDerivAt_lambertSphereCap_zero θ U
  refine (rL.hasFDerivAt.smul (hcap.comp q₀ p.hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, hr₀, hp₀,
    Microlocal.lambertSphereCap_zero]
  abel

lemma exists_fderiv_coneChart_eq {d n : ℕ}
    {zStar : Spacetime d n} {rStar : ℝ} (hrStar : 0 < rStar)
    {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    (hz_eq : coneParam ζStar σStar rStar = zStar)
    {v : Spacetime d n} (hv : fderiv ℝ upsilon zStar v = 0) :
    ∃ vQ : ParamQ d n,
      fderiv ℝ (coneChart hUm hUp) (WithLp.toLp 2 (rStar, (0 : ParamU d n))) vQ = v := by
  let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
  have hδ_pos : 0 < min (rStar / 2) (1 / 2) := lt_min (half_pos hrStar) (by norm_num)
  have hev : coneChart hUm hUp =ᶠ[𝓝 q₀] coneChartSmooth ζStar σStar Um Up :=
    Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)) fun q hq ↦
      (coneChart_eq_coneChartSmooth_of_ball hUm hUp
        (min_le_left _ _) (min_le_right _ _) q hq).2.2.2.2
  have hLx := hasFDerivAt_smul_lambertCap rStar ζStar Um (qRCLM d n)
    ((uXCLM d n).comp (qUCLM d n)) q₀ rfl
    (by change (0 : ParamU d n).fst = 0; exact WithLp.zero_fst)
  have hLy := hasFDerivAt_smul_lambertCap rStar σStar Up (qRCLM d n)
    ((uYCLM d n).comp (qUCLM d n)) q₀ rfl
    (by change (0 : ParamU d n).snd = 0; exact WithLp.zero_snd)
  have hfd := ((mkXYCLM d n).hasFDerivAt.comp q₀ (hLx.prodMk hLy)).congr_of_eventuallyEq hev
  have hip : ⟪(ζStar : SpaceX d), fstX v⟫_ℝ = ⟪(σStar : SpaceY n), sndY v⟫_ℝ := by
    simp only [fderiv_upsilon_apply, ← hz_eq, fstX_coneParam, sndY_coneParam,
      inner_smul_left, starRingEnd_apply, star_trivial] at hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      rStar * (⟪(ζStar : SpaceX d), fstX v⟫_ℝ - ⟪(σStar : SpaceY n), sndY v⟫_ℝ) = 0)).resolve_left
      hrStar.ne')
  let vr : ℝ := ⟪(ζStar : SpaceX d), fstX v⟫_ℝ
  have horth : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (η : sphere (0 : F) 1) (w : F), ⟪(η : F), w⟫_ℝ = vr → w - vr • (η : F) ∈ (ℝ ∙ (η : F))ᗮ :=
    fun η w hw ↦ by
      rw [Submodule.mem_orthogonal]; intro x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      simp only [inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere η, one_pow, mul_one,
        hw]; ring
  have hrx := horth (F := SpaceX d) ζStar (fstX v) rfl
  have hry := horth (F := SpaceY n) σStar (sndY v) hip.symm
  rw [← range_linearIsometry_eq_orthogonal_singleton hUm (by simp)] at hrx
  rw [← range_linearIsometry_eq_orthogonal_singleton hUp (by simp)] at hry
  rcases LinearMap.mem_range.mp hrx with ⟨wx, hwx⟩
  rcases LinearMap.mem_range.mp hry with ⟨wy, hwy⟩
  let vQ : ParamQ d n := WithLp.toLp 2 (vr, WithLp.toLp 2 (rStar⁻¹ • wx, rStar⁻¹ • wy))
  refine ⟨vQ, ?_⟩; rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, qRCLM, qUCLM, uXCLM, uYCLM,
    WithLp.fstL_apply, WithLp.sndL_apply, vQ, LinearIsometry.coe_toContinuousLinearMap]
  change mkXY (vr • (ζStar : SpaceX d) + rStar • Um (rStar⁻¹ • wx))
    (vr • (σStar : SpaceY n) + rStar • Up (rStar⁻¹ • wy)) = v
  rw [map_smul, map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hrStar.ne', one_smul, one_smul,
    show Um wx = fstX v - vr • (ζStar : SpaceX d) from hwx,
    show Up wy = sndY v - vr • (σStar : SpaceY n) from hwy,
    add_sub_cancel, add_sub_cancel, mkXY_fstX_sndY]

/-! ### 2. Reduction of `cutoffRayIntegral` to `ParamQ d n` -/

private lemma sphere_sub_bound_of_smul_norm_lt {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r rStar ρ : ℝ}
    {ζ ζStar : sphere (0 : F) 1} (hr : 0 < r) (hrStar : 0 < rStar)
    (hlt : ‖r • (ζ : F) - rStar • (ζStar : F)‖ < ρ) :
    |r - rStar| < ρ ∧ rStar * ‖(ζ : F) - (ζStar : F)‖ < 2 * ρ := by
  have hn : ∀ {s : ℝ} (hs : 0 < s) (η : sphere (0 : F) 1), ‖s • (η : F)‖ = s := fun hs η ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_eq_of_mem_sphere η, mul_one]
  have hr_abs : |r - rStar| < ρ := by
    simpa [hn hr ζ, hn hrStar ζStar] using
      (abs_norm_sub_norm_le (r • (ζ : F)) (rStar • (ζStar : F))).trans_lt hlt
  have hid : rStar • ((ζ : F) - (ζStar : F)) =
      (r • (ζ : F) - rStar • (ζStar : F)) + (rStar - r) • (ζ : F) := by
    rw [smul_sub, sub_smul]; abel
  refine ⟨hr_abs, ?_⟩
  calc rStar * ‖(ζ : F) - (ζStar : F)‖
      = ‖rStar • ((ζ : F) - (ζStar : F))‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrStar]
    _ ≤ ‖r • (ζ : F) - rStar • (ζStar : F)‖ + |r - rStar| := by
        rw [hid]; refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ζ, mul_one, abs_sub_comm]
    _ < 2 * ρ := by linarith

private lemma coneParam_mem_ball_paramQ {d n : ℕ}
    {zStar : Spacetime d n} {rStar : ℝ} (hrStar : 0 < rStar)
    {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    (hz_eq : coneParam ζStar σStar rStar = zStar) {δ : ℝ} (_hδ : 0 < δ) :
    let ρ : ℝ := min (rStar / 4) (min (δ / 4) (rStar * δ / 8))
    (∀ {r : ℝ} {ζ : SphereX d} {σ : SphereY n}, 0 < r → coneParam ζ σ r ∈ ball zStar ρ →
      ‖(ζ : SpaceX d) - (ζStar : SpaceX d)‖ ≤ 1 / 2 ∧
        ‖(σ : SpaceY n) - (σStar : SpaceY n)‖ ≤ 1 / 2) ∧
    (∀ {r : ℝ} {u₁ : BarX d} {u₂ : BarY n}, 0 < r → u₁ ∈ ball 0 1 → u₂ ∈ ball 0 1 →
      coneParam (Microlocal.lambertSphereCapPoint hUm u₁)
        (Microlocal.lambertSphereCapPoint hUp u₂) r ∈ ball zStar ρ →
      WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂)) ∈ closedBall
        (WithLp.toLp 2 (rStar, (0 : ParamU d n))) (δ / 2)) := by
  intro ρ
  have hstep : ∀ {r : ℝ} {ζ : SphereX d} {σ : SphereY n}, 0 < r →
      coneParam ζ σ r ∈ ball zStar ρ →
      |r - rStar| < ρ ∧ rStar * ‖(ζ : SpaceX d) - (ζStar : SpaceX d)‖ < 2 * ρ ∧
        rStar * ‖(σ : SpaceY n) - (σStar : SpaceY n)‖ < 2 * ρ := by
    intro r ζ σ hr hball
    have hdist : ‖coneParam ζ σ r - zStar‖ < ρ := mem_ball.mp hball
    have hsq : ‖coneParam ζ σ r - zStar‖ ^ 2 =
        ‖fstX (coneParam ζ σ r) - fstX zStar‖ ^ 2 +
          ‖sndY (coneParam ζ σ r) - sndY zStar‖ ^ 2 := by
      rw [← fstX_sub, ← sndY_sub, ← norm_sq_spacetime_eq]
    have hx := sphere_sub_bound_of_smul_norm_lt hr hrStar (ζ := ζ) (ζStar := ζStar) <| by
      have h1 : ‖fstX (coneParam ζ σ r) - fstX zStar‖ ≤ ‖coneParam ζ σ r - zStar‖ := by
        nlinarith [norm_nonneg (fstX (coneParam ζ σ r) - fstX zStar),
          norm_nonneg (sndY (coneParam ζ σ r) - sndY zStar), norm_nonneg (coneParam ζ σ r - zStar)]
      simpa only [← hz_eq, fstX_coneParam] using h1.trans_lt hdist
    have hy := sphere_sub_bound_of_smul_norm_lt hr hrStar (ζ := σ) (ζStar := σStar) <| by
      have h1 : ‖sndY (coneParam ζ σ r) - sndY zStar‖ ≤ ‖coneParam ζ σ r - zStar‖ := by
        nlinarith [norm_nonneg (fstX (coneParam ζ σ r) - fstX zStar),
          norm_nonneg (sndY (coneParam ζ σ r) - sndY zStar), norm_nonneg (coneParam ζ σ r - zStar)]
      simpa only [← hz_eq, sndY_coneParam] using h1.trans_lt hdist
    exact ⟨hx.1, hx.2, hy.2⟩
  refine ⟨fun {r ζ σ} hr hball ↦ ?_, fun {r u₁ u₂} hr hu₁ hu₂ hball ↦ ?_⟩
  · rcases hstep hr hball with ⟨_, _, _⟩
    have : ρ ≤ rStar / 4 := min_le_left _ _; constructor <;> nlinarith
  · rcases hstep hr hball with ⟨hr_abs, hζ_le, hσ_le⟩
    have hu₁2 : ‖u₁‖ ≤ 2 := (mem_ball_zero_iff.mp hu₁).le.trans (by norm_num)
    have hu₂2 : ‖u₂‖ ≤ 2 := (mem_ball_zero_iff.mp hu₂).le.trans (by norm_num)
    rw [Microlocal.coe_lambertSphereCapPoint_of_norm_le hUm hu₁2,
      Microlocal.norm_lambertSphereCap_sub hUm hu₁2] at hζ_le
    rw [Microlocal.coe_lambertSphereCapPoint_of_norm_le hUp hu₂2,
      Microlocal.norm_lambertSphereCap_sub hUp hu₂2] at hσ_le
    have hρ_δ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_rδ : ρ ≤ rStar * δ / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hr_lt : |r - rStar| < δ / 4 := hr_abs.trans_le hρ_δ
    have hu1_lt : ‖u₁‖ < δ / 4 := by nlinarith
    have hu2_lt : ‖u₂‖ < δ / 4 := by nlinarith
    rw [mem_closedBall, dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hsq : ‖WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂)) -
        WithLp.toLp 2 (rStar, (0 : ParamU d n))‖ ^ 2 =
        |r - rStar| ^ 2 + (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    rw [hsq]; nlinarith [abs_nonneg (r - rStar), norm_nonneg u₁, norm_nonneg u₂]

private lemma integral_paramQ_eq_iterated {d n : ℕ} {H : ParamQ d n → ℂ} (hH_cont : Continuous H)
    {q₀ : ParamQ d n} {R : ℝ} (hH_tsupp : tsupport H ⊆ closedBall q₀ R) :
    ∫ q : ParamQ d n, H q =
      ∫ r : ℝ, ∫ u₁ : BarX d, ∫ u₂ : BarY n, H (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂))) := by
  have hH_mp : Integrable (fun p : ℝ × ParamU d n ↦ H (WithLp.toLp 2 p)) :=
    ((WithLp.volume_preserving_toLp ℝ (ParamU d n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × ParamU d n)).measurableEmbedding).mpr
      (hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall q₀ R) ((subset_tsupport H).trans hH_tsupp)))
  rw [← (WithLp.volume_preserving_toLp ℝ (ParamU d n)).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × ParamU d n)).measurableEmbedding]
  change ∫ p : ℝ × ParamU d n, H (WithLp.toLp 2 p) ∂(volume.prod volume) = _
  rw [integral_prod _ hH_mp]; refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
  have hr_cont : Continuous (fun u : ParamU d n ↦ H (WithLp.toLp 2 (r, u))) :=
    hH_cont.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (ParamU d n)).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hr_cpt : HasCompactSupport (fun u : ParamU d n ↦ H (WithLp.toLp 2 (r, u))) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q₀.snd R) fun u hu ↦
      mem_closedBall.mpr <|
        (by simpa [dist_eq_norm] using norm_snd_le (WithLp.toLp 2 (r, u) - q₀) :
          dist u q₀.snd ≤ ‖WithLp.toLp 2 (r, u) - q₀‖).trans
          ((dist_eq_norm _ _).symm.trans_le (mem_closedBall.mp (hH_tsupp (subset_tsupport H hu))))
  have hr_mp : Integrable (fun p : BarX d × BarY n ↦ H (WithLp.toLp 2 (r, WithLp.toLp 2 p))) :=
    ((WithLp.volume_preserving_toLp (BarX d) (BarY n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (BarX d × BarY n)).measurableEmbedding).mpr
      (hr_cont.integrable_of_hasCompactSupport hr_cpt)
  rw [← (WithLp.volume_preserving_toLp (BarX d) (BarY n)).integral_comp
    (MeasurableEquiv.toLp 2 (BarX d × BarY n)).measurableEmbedding
    (g := fun u : ParamU d n ↦ H (WithLp.toLp 2 (r, u)))]
  exact integral_prod _ hr_mp

lemma cutoffRayIntegral_eq_integral_paramQ {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n)
    {zStar : Spacetime d n} {rStar : ℝ} (hrStar : 0 < rStar)
    {ζStar : SphereX d} {σStar : SphereY n}
    {Um : BarX d →ₗᵢ[ℝ] SpaceX d} {Up : BarY n →ₗᵢ[ℝ] SpaceY n}
    (hUm : ∀ u, ⟪(ζStar : SpaceX d), Um u⟫_ℝ = 0)
    (hUp : ∀ v, ⟪(σStar : SpaceY n), Up v⟫_ℝ = 0)
    (hz_eq : coneParam ζStar σStar rStar = zStar)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ1 : δ ≤ rStar / 2) (hδ2 : δ ≤ 1 / 2)
    {U : Set (Spacetime d n)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ ball zStar (min (rStar / 4) (min (δ / 4) (rStar * δ / 8))))
    {κ : Spacetime d n → ℂ} (hκ : IsSmoothConeCutoff (coneC d n ∩ U) κ) :
    let q₀ : ParamQ d n := WithLp.toLp 2 (rStar, (0 : ParamU d n))
    ∃ κQ : ParamQ d n → ℂ, ContDiff ℝ ∞ κQ ∧ tsupport κQ ⊆ closedBall q₀ (3 * δ / 4) ∧
      (∀ (X : SpaceX d) (Y : SpaceY n) (j : ℤ) (τ : ℝ),
        cutoffRayIntegral v₀ χTil β X Y θ om κ j τ =
          ∫ q : ParamQ d n,
            Complex.exp (Complex.I * (((τ * (2 : ℝ) ^ j) *
              phasePhi θ om (coneChart hUm hUp q) : ℝ) : ℂ)) *
              (κQ q * shiftedDyadicAmp v₀ χTil β X Y j (coneChart hUm hUp q))) := by
  intro q₀
  let bQ : ContDiffBump q₀ := ⟨δ / 2, 3 * δ / 4, by positivity, by linarith⟩
  let jacReal : ParamQ d n → ℝ := fun q ↦ bQ q * ((1 / 2 : ℝ) * q.fst ^ (d + n - 1) *
    (1 - ‖q.snd.fst‖ ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) *
    (1 - ‖q.snd.snd‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2))
  let jacWeight : ParamQ d n → ℂ := fun q ↦ (jacReal q : ℂ)
  obtain ⟨Fext, hF_smooth, -, hF_tsupp, hF_eq⟩ :=
    exists_ambient_extension_of_isSmoothConeCutoff hU_open rfl hκ
  let Ψ := coneChart hUm hUp; let κQ : ParamQ d n → ℂ := fun q ↦ jacWeight q * Fext (Ψ q)
  have hball_prop := coneChart_eq_coneChartSmooth_of_ball hUm hUp hδ1 hδ2
  have hΨ_smooth := contDiffOn_coneChart hUm hUp hδ1 hδ2
  have hjac_tsupp : tsupport jacReal ⊆ ball q₀ δ :=
    tsupport_mul_subset_left.trans
      (bQ.tsupport_eq.le.trans (closedBall_subset_ball (by dsimp [bQ]; linarith)))
  have hjac_smooth : ContDiff ℝ ∞ jacWeight := by
    have hr1 : ContDiff ℝ ∞ (fun y : ParamQ d n ↦ 1 - ‖uXCLM d n (qUCLM d n y)‖ ^ 2 / 4) :=
      contDiff_const.sub
        (((contDiff_norm_sq ℝ).comp ((uXCLM d n).comp (qUCLM d n)).contDiff).div_const 4)
    have hr2 : ContDiff ℝ ∞ (fun y : ParamQ d n ↦ 1 - ‖uYCLM d n (qUCLM d n y)‖ ^ 2 / 4) :=
      contDiff_const.sub
        (((contDiff_norm_sq ℝ).comp ((uYCLM d n).comp (qUCLM d n)).contDiff).div_const 4)
    refine Complex.ofRealCLM.contDiff.comp (contDiff_of_tsupport_subset isOpen_ball
      (fun q hq ↦ ?_) hjac_tsupp)
    have hp := hball_prop q hq
    have h1 : ContDiffAt ℝ ∞ (fun y : ParamQ d n ↦ (1 / 2 : ℝ) * (qRCLM d n y) ^ (d + n - 1)) q :=
      contDiffAt_const.mul ((qRCLM d n).contDiff.contDiffAt.pow _)
    exact (bQ.contDiff.contDiffAt.mul ((h1.mul
      (hr1.contDiffAt.rpow_const_of_ne (by
        change 1 - ‖q.snd.fst‖ ^ 2 / 4 ≠ 0; nlinarith [norm_nonneg q.snd.fst, hp.2.2.1]))).mul
      (hr2.contDiffAt.rpow_const_of_ne (by
        change 1 - ‖q.snd.snd‖ ^ 2 / 4 ≠ 0
        nlinarith [norm_nonneg q.snd.snd, hp.2.2.2.1])))).contDiffWithinAt
  have hκQ_tsupp : tsupport κQ ⊆ closedBall q₀ (3 * δ / 4) :=
    (closure_mono fun q hq ↦ by
      rw [Function.mem_support] at hq ⊢
      exact fun h0 ↦ hq (by simp [κQ, jacWeight, jacReal, h0])).trans bQ.tsupport_eq.le
  have hκQ_smooth : ContDiff ℝ ∞ κQ := contDiff_of_tsupport_subset isOpen_ball
    (hjac_smooth.contDiffOn.mul (hF_smooth.comp_contDiffOn hΨ_smooth))
    (hκQ_tsupp.trans (closedBall_subset_ball (by linarith)))
  refine ⟨κQ, hκQ_smooth, hκQ_tsupp, fun X Y j τ ↦ ?_⟩
  rw [cutoffRayIntegral_eq_shifted]
  let b := shiftedDyadicAmp v₀ χTil β X Y j
  let G : Spacetime d n → ℂ := fun z ↦
    Fext z * b z * Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ))
  have hG_ae : (∫ z, κ z * b z *
        Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ))
        ∂(coneMeasure d n)) = ∫ z, G z ∂(coneMeasure d n) :=
    integral_congr_ae <| (ae_iff.mpr (coneMeasure_compl_coneC_eq_zero d n)).mono fun z hz ↦ by
      simp [G, hF_eq hz]
  have hG_cont : Continuous G :=
    ((hF_smooth.continuous.mul (continuous_shiftedDyadicAmp v₀ hχ β X Y j)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (contDiff_phasePhi θ om).continuous)))))
  have hG_cpt : HasCompactSupport (fun z : coneC d n ↦ G z.1) := by
    have heq : (fun z : coneC d n ↦ G z.1) = fun z : coneC d n ↦
        κ z.1 * (b z.1 *
          Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z.1 : ℝ) : ℂ))) := by
      ext z; simp [G, hF_eq z.2, mul_assoc]
    rw [heq]; exact hκ.hasCompactSupport_on_cone.mul_right
  rw [hG_ae,
    integral_coneMeasure_eq_of_continuousOn_hasCompactSupport hG_cont.continuousOn hG_cpt]
  have hball_maps := coneParam_mem_ball_paramQ hrStar hUm hUp hz_eq hδ_pos
  have hG_supp : ∀ {r : ℝ} {ζ : SphereX d} {σ : SphereY n}, 0 < r → G (coneParam ζ σ r) ≠ 0 →
      ‖(ζ : SpaceX d) - (ζStar : SpaceX d)‖ ≤ 1 / 2 ∧
        ‖(σ : SpaceY n) - (σStar : SpaceY n)‖ ≤ 1 / 2 := fun {r ζ σ} hr hne ↦
    hball_maps.1 hr (hU_sub (hF_tsupp (subset_tsupport _ fun h0 ↦ hne (by simp [G, h0]))).1)
  have hcone_step : ∀ r ∈ Ioi (0 : ℝ),
      (∫ p : SigmaManifold d n, G (coneParam p.1 p.2 r)
        ∂(((volume : Measure (SpaceX d)).toSphere).prod
          ((volume : Measure (SpaceY n)).toSphere))) =
        ∫ u₁ in ball (0 : BarX d) 1,
          (((1 - ‖u₁‖ ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) : ℝ) : ℂ) *
            ∫ u₂ in ball (0 : BarY n) 1,
              (((1 - ‖u₂‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) *
                G (Ψ (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂)))) := fun r hr ↦ by
    have hcont_p : Continuous (fun p : SigmaManifold d n ↦ G (coneParam p.1 p.2 r)) := by
      simp_rw [coneParam_def]
      exact hG_cont.comp ((mkXYCLM d n).continuous.comp
        (((continuous_const (y := r)).smul (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_const (y := r)).smul (continuous_subtype_val.comp continuous_snd))))
    rw [integral_prod _ (hcont_p.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ ζ : SphereX d,
        (∫ σ : SphereY n, G (coneParam ζ σ r) ∂(volume : Measure (SpaceY n)).toSphere) =
          ∫ u₂ in ball (0 : BarY n) 1,
            (((1 - ‖u₂‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) *
              G (mkXY (r • (ζ : SpaceX d)) (r • Microlocal.lambertSphereCap σStar Up u₂)) :=
      fun ζ ↦ by
        have h1 := Microlocal.integral_toSphere_coe_eq_lambertSphereCap hUp
          (by simp : Module.finrank ℝ (BarY n) + 1 = Module.finrank ℝ (SpaceY n))
          (g := fun y : SpaceY n ↦ G (mkXY (r • (ζ : SpaceX d)) (r • y))) fun σ _ ↦ by
            by_cases h0 : G (coneParam ζ σ r) = 0
            · simpa [coneParam_def] using h0
            · exfalso; linarith [half_lt_inner_of_norm_sub_le (hG_supp hr h0).2]
        rw [show (Module.finrank ℝ (BarY n) : ℝ) = n by simp] at h1
        simpa only [coneParam_def, Complex.real_smul] using h1
    simp_rw [hinner]
    have houter := Microlocal.integral_toSphere_coe_eq_lambertSphereCap hUm
      (by simp : Module.finrank ℝ (BarX d) + 1 = Module.finrank ℝ (SpaceX d))
      (g := fun x : SpaceX d ↦ ∫ u₂ in ball (0 : BarY n) 1,
        (((1 - ‖u₂‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) *
          G (mkXY (r • x) (r • Microlocal.lambertSphereCap σStar Up u₂))) fun ζ _ ↦ by
        refine (setIntegral_congr_fun measurableSet_ball fun u₂ hu₂ ↦ ?_).trans
          (integral_zero _ _)
        let σ : SphereY n := ⟨Microlocal.lambertSphereCap σStar Up u₂,
          Microlocal.lambertSphereCap_mem_sphere hUp
            ((mem_ball_zero_iff.mp hu₂).le.trans (by norm_num))⟩
        have h0 : G (coneParam ζ σ r) = 0 := by
          by_contra hne; linarith [half_lt_inner_of_norm_sub_le (hG_supp hr hne).1]
        simp [σ, coneParam_def] at h0; simp [h0]
    rw [show (Module.finrank ℝ (BarX d) : ℝ) = d by simp] at houter
    refine houter.trans (setIntegral_congr_fun measurableSet_ball fun u₁ hu₁ ↦ ?_)
    rw [Complex.real_smul]; congr 1
    refine setIntegral_congr_fun measurableSet_ball fun u₂ hu₂ ↦ ?_
    dsimp only [Ψ, coneChart]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [coneParam_def,
      Microlocal.coe_lambertSphereCapPoint_of_norm_le hUm
        ((mem_ball_zero_iff.mp hu₁).le.trans (by norm_num)),
      Microlocal.coe_lambertSphereCapPoint_of_norm_le hUp
        ((mem_ball_zero_iff.mp hu₂).le.trans (by norm_num))]
  let H : ParamQ d n → ℂ := fun q ↦
    Complex.exp (Complex.I * (((τ * (2 : ℝ) ^ j) * phasePhi θ om (Ψ q) : ℝ) : ℂ)) *
      (κQ q * b (Ψ q))
  have hH_tsupp : tsupport H ⊆ closedBall q₀ (3 * δ / 4) :=
    tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hκQ_tsupp)
  have hH_cont : Continuous H :=
    ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((contDiff_phasePhi θ om).continuous.comp_continuousOn hΨ_smooth.continuousOn))))).mul
      (hκQ_smooth.continuous.continuousOn.mul
        ((continuous_shiftedDyadicAmp v₀ hχ β X Y j).comp_continuousOn
          hΨ_smooth.continuousOn))).continuous_of_tsupport_subset
      isOpen_ball (hH_tsupp.trans (closedBall_subset_ball (by linarith)))
  have hH_zero_out : ∀ r u₁ u₂, (r ∉ Ioi (0 : ℝ) ∨ u₁ ∉ ball (0 : BarX d) 1 ∨
      u₂ ∉ ball (0 : BarY n) 1) → H (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂))) = 0 :=
    fun r u₁ u₂ hout ↦ by
      by_contra hne
      have hp := hball_prop _
        (closedBall_subset_ball (by linarith) (hH_tsupp (subset_tsupport H hne)))
      have hr1 : rStar / 2 < r := hp.1
      rcases hout with hr | hu₁ | hu₂
      · exact hr (by change 0 < r; linarith)
      · exact hu₁ (mem_ball_zero_iff.mpr ((hp.2.2.1).trans (by norm_num)))
      · exact hu₂ (mem_ball_zero_iff.mpr ((hp.2.2.2.1).trans (by norm_num)))
  have hz_r : ∀ r ∉ Ioi (0 : ℝ),
      (∫ u₁ : BarX d, ∫ u₂ : BarY n, H (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂)))) = 0 :=
    fun r hr ↦ (integral_congr_ae (ae_of_all _ fun u₁ ↦
      (integral_congr_ae (ae_of_all _ fun u₂ ↦
        hH_zero_out r u₁ u₂ (Or.inl hr))).trans (integral_zero _ _))).trans (integral_zero _ _)
  have hz_u₁ : ∀ r, ∀ u₁ ∉ ball (0 : BarX d) 1,
      (∫ u₂ : BarY n, H (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂)))) = 0 :=
    fun r u₁ hu₁ ↦ (integral_congr_ae (ae_of_all _ fun u₂ ↦
      hH_zero_out r u₁ u₂ (Or.inr (Or.inl hu₁)))).trans (integral_zero _ _)
  rw [integral_paramQ_eq_iterated hH_cont hH_tsupp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) hz_r]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [hcone_step r hr, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : BarX d) 1) (hz_u₁ r)]
  refine setIntegral_congr_fun measurableSet_ball fun u₁ hu₁ ↦ ?_
  rw [← mul_assoc, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : BarY n) 1) fun u₂ hu₂ ↦
      hH_zero_out r u₁ u₂ (Or.inr (Or.inr hu₂))]
  refine setIntegral_congr_fun measurableSet_ball fun u₂ hu₂ ↦ ?_
  by_cases hF0 : Fext (Ψ (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂)))) = 0
  · simp [H, G, κQ, hF0]
  · have hb1 : bQ (WithLp.toLp 2 (r, WithLp.toLp 2 (u₁, u₂))) = 1 := bQ.one_of_mem_closedBall
      (hball_maps.2 hr hu₁ hu₂ (hU_sub (hF_tsupp (subset_tsupport _ hF0)).1))
    dsimp [H, G, κQ, jacWeight, jacReal]; rw [hb1, one_mul]; push_cast; ring

/-! ### 3. Vector-Field Integration by Parts and Jet Derivative Bounds -/

lemma tsupport_iterate_transposeVecFieldOp_subset {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (X : Q → Q) (u : Q → ℂ) (k : ℕ) :
    tsupport ((Microlocal.transposeVecFieldOp X)^[k] u) ⊆ tsupport u := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Microlocal.tsupport_transposeVecFieldOp_subset X _).trans ih

lemma contDiff_iterate_transposeVecFieldOp {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    {Ω : Set Q} (hΩ : IsOpen Ω) {X : Q → Q} {u : Q → ℂ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ω) (k : ℕ) :
    ContDiff ℝ ∞ ((Microlocal.transposeVecFieldOp X)^[k] u) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Microlocal.contDiff_transposeVecFieldOp (n := ∞) hΩ (by simpa using hX)
      (by simpa using ih) ((tsupport_iterate_transposeVecFieldOp_subset X u k).trans hsupp)

lemma norm_oscillatory_le_integral_transposeVecFieldOp {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {Ω : Set Q} (hΩ : IsOpen Ω) {X : Q → Q} {φ : Q → ℝ} {u : Q → ℂ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hφX : ∀ q ∈ Ω, fderiv ℝ φ q (X q) = 1)
    (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω)
    {freq : ℝ} (hfreq : freq ≠ 0) (k : ℕ) :
    ‖∫ q, Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * u q‖ ≤
      |freq|⁻¹ ^ k * ∫ q, ‖(Microlocal.transposeVecFieldOp X)^[k] u q‖ := by
  have hid : ∀ m : ℕ, ∫ q, Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) * u q =
      ((Complex.I * (freq : ℂ))⁻¹ ^ m) *
        ∫ q, Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ)) *
          ((Microlocal.transposeVecFieldOp X)^[m] u q) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      let um := (Microlocal.transposeVecFieldOp X)^[m] u
      have hum := contDiff_iterate_transposeVecFieldOp hΩ hX hu hsupp m
      have hcpt_m := hcpt.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_iterate_transposeVecFieldOp_subset X u m)
      have hsupp_m := (tsupport_iterate_transposeVecFieldOp_subset X u m).trans hsupp
      let ψ : Q → ℂ := fun q ↦ Complex.exp (Complex.I * ((freq * φ q : ℝ) : ℂ))
      have hψ_eq : ψ = fun q ↦ Complex.exp ((Complex.I * (freq : ℂ)) * (φ q : ℂ)) := by
        ext q; dsimp [ψ]; push_cast; ring_nf
      have hψ_smooth : ContDiffOn ℝ 1 ψ Ω := hψ_eq ▸ (contDiffOn_const.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ.of_le (by simp)))).cexp
      have hibp : ∫ q, (fderiv ℝ ψ q (X q)) * um q =
          ∫ q, ψ q * Microlocal.transposeVecFieldOp X um q := by
        simpa only [smul_eq_mul] using
          Microlocal.integral_fderiv_apply_smul_eq_integral_transposeVecFieldOp
            hΩ (hX.of_le (by simp)) hψ_smooth (hum.of_le (by simp)) hcpt_m hsupp_m
      have hlhs : ∫ q, (fderiv ℝ ψ q (X q)) * um q =
          (Complex.I * (freq : ℂ)) * ∫ q, ψ q * um q := by
        rw [← integral_const_mul]; congr 1 with q
        by_cases hq : q ∈ tsupport um
        · have hφq := (hφ.differentiableOn (by simp) q (hsupp_m hq)).differentiableAt
            (hΩ.mem_nhds (hsupp_m hq))
          have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp q
            hφq.hasFDerivAt).const_mul (Complex.I * (freq : ℂ))).cexp
          have happ := congrArg (fun L : Q →L[ℝ] ℂ ↦ L (X q)) (hψ_eq ▸ h3).fderiv
          simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
            hφX q (hsupp_m hq), Complex.ofReal_one, smul_eq_mul, mul_one] at happ
          have hmul_eq : Complex.I * ((freq * φ q : ℝ) : ℂ) =
              (Complex.I * (freq : ℂ)) * (φ q : ℂ) := by push_cast; ring
          rw [happ]; dsimp [ψ]; rw [hmul_eq]; ring
        · simp [image_eq_zero_of_notMem_tsupport hq]
      have hne : Complex.I * (freq : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hfreq)
      have hstep : ∫ q, ψ q * um q =
          (Complex.I * (freq : ℂ))⁻¹ * ∫ q, ψ q * Microlocal.transposeVecFieldOp X um q := by
        calc ∫ q, ψ q * um q
            = (Complex.I * (freq : ℂ))⁻¹ * ((Complex.I * (freq : ℂ)) * ∫ q, ψ q * um q) := by
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          _ = (Complex.I * (freq : ℂ))⁻¹ * ∫ q, ψ q * Microlocal.transposeVecFieldOp X um q := by
              rw [← hlhs, hibp]
      rw [ih, hstep, Function.iterate_succ_apply', pow_succ]; change _ * (_ * _) = _ * _; ring
  rw [hid k, norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
  congr 1 with q; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_iteratedFDeriv_transposeVecFieldOp_step {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    {Ω K : Set Q} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {X : Q → Q} (hX : ContDiffOn ℝ ∞ X Ω) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q → ℂ) (q : Q), q ∈ K → ContDiffAt ℝ (m + 1) u q →
      ContDiffAt ℝ m (Microlocal.transposeVecFieldOp X u) q ∧
      ‖iteratedFDeriv ℝ m (Microlocal.transposeVecFieldOp X u) q‖ ≤
        C * ∑ i ∈ Finset.range (m + 2), ‖iteratedFDeriv ℝ i u q‖ := by
  let a : Q → ℂ := fun q ↦ -((LinearMap.trace ℝ Q (fderiv ℝ X q : Q →ₗ[ℝ] Q) : ℝ) : ℂ)
  have ha_smooth : ContDiffOn ℝ ∞ a Ω := by
    have hreal : ContDiffOn ℝ ∞ (fun q ↦ LinearMap.trace ℝ Q (fderiv ℝ X q : Q →ₗ[ℝ] Q)) Ω := by
      simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
        (TauCeti.traceCLM ℝ Q).contDiff.comp_contDiffOn
          (hX.fderiv_of_isOpen hΩ (m := ∞) (by simp))
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal).neg
  obtain ⟨Ba, hBa_nn, hBa⟩ :=
    (ha_smooth.of_le (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen hΩ hK hKΩ
  obtain ⟨BX, hBX_nn, hBX⟩ :=
    (hX.of_le (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen hΩ hK hKΩ
  refine ⟨(2 : ℝ) ^ m * (Ba + BX), by positivity, fun u q hq hu ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hu.eventually (by simp))
  let W : Set Q := ball q r ∩ Ω; have hW_open : IsOpen W := isOpen_ball.inter hΩ
  have hqW : q ∈ W := ⟨mem_ball_self hr, hKΩ hq⟩
  have huW : ContDiffOn ℝ (m + 1) u W := fun y hy ↦ (hball y hy.1).contDiffWithinAt
  have huW_m : ContDiffOn ℝ m u W := huW.of_le (by exact_mod_cast Nat.le_succ m)
  have hduW : ContDiffOn ℝ m (fderiv ℝ u) W := huW.fderiv_of_isOpen hW_open le_rfl
  have hXW : ContDiffOn ℝ m X W := (hX.of_le (by simp)).mono inter_subset_right
  have haW : ContDiffOn ℝ m a W := (ha_smooth.of_le (by simp)).mono inter_subset_right
  let B_app : Q →L[ℝ] (Q →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ
  have hB_app_le : ‖B_app‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun L ↦ by
      simpa [B_app, mul_comm] using L.le_opNorm x
  have happW : ContDiffOn ℝ m (fun y ↦ B_app (X y) (fderiv ℝ u y)) W :=
    (B_app.contDiff.comp_contDiffOn hXW).clm_apply hduW
  have heqW : EqOn (Microlocal.transposeVecFieldOp X u)
      (fun y ↦ a y * u y - B_app (X y) (fderiv ℝ u y)) W := fun y _ ↦ by
    simp [Microlocal.transposeVecFieldOp_apply, a, B_app, Complex.real_smul]
  refine ⟨(((haW.mul huW_m).sub happW).congr heqW q hqW).contDiffAt (hW_open.mem_nhds hqW), ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen m hW_open hqW, iteratedFDerivWithin_congr heqW hqW m,
    show (fun y ↦ a y * u y - B_app (X y) (fderiv ℝ u y)) =
      (fun y ↦ a y * u y) - (fun y ↦ B_app (X y) (fderiv ℝ u y)) from rfl,
    iteratedFDerivWithin_sub_apply ((haW.mul huW_m) q hqW) (happW q hqW) hW_open.uniqueDiffOn hqW]
  let S := ∑ j ∈ Finset.range (m + 2), ‖iteratedFDeriv ℝ j u q‖
  have h1 : ‖iteratedFDerivWithin ℝ m (fun y ↦ a y * u y) W q‖ ≤ (2 : ℝ) ^ m * Ba * S := by
    refine (norm_iteratedFDerivWithin_mul_le haW huW_m hW_open.uniqueDiffOn hqW le_rfl).trans
      ((Finset.sum_le_sum fun i hi ↦ ?_).trans (sum_choose_mul_le Ba S hBa_nn fun i hi ↦
        Finset.single_le_sum (a := m - i) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (by omega))))
    have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW_open hqW,
      iteratedFDerivWithin_of_isOpen (m - i) hW_open hqW]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBa i him q hq) (Nat.cast_nonneg _)) (norm_nonneg _)
  have h2 : ‖iteratedFDerivWithin ℝ m (fun y ↦ B_app (X y) (fderiv ℝ u y)) W q‖ ≤
      (2 : ℝ) ^ m * BX * S := by
    refine (B_app.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hXW hduW
      hW_open.uniqueDiffOn hqW le_rfl hB_app_le).trans
      ((Finset.sum_le_sum fun i hi ↦ ?_).trans (sum_choose_mul_le BX S hBX_nn fun i hi ↦
        Finset.single_le_sum (a := m - i + 1) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (by omega))))
    have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW_open hqW,
      iteratedFDerivWithin_of_isOpen (m - i) hW_open hqW, norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBX i him q hq) (Nat.cast_nonneg _)) (norm_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma exists_norm_iteratedFDeriv_transposeVecFieldOp_iterate_le {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    {Ω K : Set Q} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {X : Q → Q} (hX : ContDiffOn ℝ ∞ X Ω) :
    ∀ k m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Q → ℂ) (q : Q), q ∈ K → ContDiffAt ℝ (k + m) u q →
        ‖iteratedFDeriv ℝ m ((Microlocal.transposeVecFieldOp X)^[k] u) q‖ ≤
          C * ∑ i ∈ Finset.range (k + m + 1), ‖iteratedFDeriv ℝ i u q‖ := by
  intro k; induction k with
  | zero =>
    intro m; refine ⟨1, zero_le_one, fun u q _ _ ↦ ?_⟩
    rw [Function.iterate_zero_apply, one_mul, zero_add]
    exact Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i u q‖) (a := m)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  | succ k ih =>
    intro m; obtain ⟨Ck, hCk_nn, hCk⟩ := ih m
    choose Cstep hCstep_nn hCstep using fun j : ℕ ↦
      norm_iteratedFDeriv_transposeVecFieldOp_step hΩ hK hKΩ hX j
    let Csum : ℝ := ∑ j ∈ Finset.range (k + m + 1), Cstep j
    refine ⟨Ck * Csum, mul_nonneg hCk_nn (Finset.sum_nonneg fun j _ ↦ hCstep_nn j),
      fun u q hq hu ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    have hv_cd := (hCstep (k + m) u q hq
      (hu.of_le (by exact_mod_cast le_of_eq (by omega : k + m + 1 = k + 1 + m)))).1
    have hsum_le : ∑ j ∈ Finset.range (k + m + 1),
          ‖iteratedFDeriv ℝ j (Microlocal.transposeVecFieldOp X u) q‖ ≤
        Csum * ∑ i ∈ Finset.range (k + 1 + m + 1), ‖iteratedFDeriv ℝ i u q‖ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≤ k + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hCstep j u q hq
        (hu.of_le (by exact_mod_cast (by omega : j + 1 ≤ k + 1 + m)))).2.trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ ↦ norm_nonneg _)) (hCstep_nn j))
    exact (hCk _ q hq hv_cd).trans ((mul_le_mul_of_nonneg_left hsum_le hCk_nn).trans_eq (by ring))

lemma exists_norm_transposeVecFieldOp_iterate_mul_comp_le {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {R : ℝ} (hR : 0 ≤ R)
    {Ω K : Set (ParamQ d n)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {X : ParamQ d n → ParamQ d n} (hX : ContDiffOn ℝ ∞ X Ω)
    {Ψ : ParamQ d n → Spacetime d n} (hΨ : ContDiffOn ℝ ∞ Ψ Ω)
    (hsep : ∀ z ∈ Ψ '' K, |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ ≠ 0)
    {κQ : ParamQ d n → ℂ} (hκQ : ContDiff ℝ ∞ κQ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X₀ : SpaceX d) (Y₀ : SpaceY n), ‖X₀‖ + ‖Y₀‖ ≤ R → ∀ j : ℤ,
      ∀ q ∈ K, upsilon0 (Ψ q) ≠ 0 →
        ‖(Microlocal.transposeVecFieldOp X)^[k]
          (fun y ↦ κQ y * shiftedDyadicAmp v₀ χTil β X₀ Y₀ j (Ψ y)) q‖ ≤
          C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
  obtain ⟨Cop, hCop_nn, hCop⟩ :=
    exists_norm_iteratedFDeriv_transposeVecFieldOp_iterate_le hΩ hK hKΩ hX k 0
  obtain ⟨Bκ, hBκ_nn, hBκ⟩ :=
    (hκQ.contDiffOn.of_le (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen hΩ hK hKΩ
      (n := k)
  obtain ⟨D₀, _, hD₀⟩ :=
    (hΨ.of_le (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen hΩ hK hKΩ (n := k)
  let D : ℝ := max 1 D₀; have hD_ge1 : 1 ≤ D := le_max_left 1 D₀
  obtain ⟨Cjet, hCjet_nn, hCjet⟩ :=
    norm_iteratedFDeriv_le_const_mul_jetMaxNorm ((d + 1) + (n + 1)) k
  obtain ⟨Cb, _, hCb⟩ := jetMaxNorm_shiftedDyadicAmp_le_of_compact v₀ hχ β
    (hK.image_of_continuousOn (hΨ.continuousOn.mono hKΩ)) hsep hR k 0
  let C_comp : ℝ := (2 : ℝ) ^ k * Bκ * (k.factorial * Cjet * D ^ k * Cb)
  refine ⟨Cop * ((k + 1 : ℝ) * C_comp), by positivity, fun X₀ Y₀ hXY j q hq hups ↦ ?_⟩
  let b := shiftedDyadicAmp v₀ χTil β X₀ Y₀ j
  have hb_at : ContDiffAt ℝ k b (Ψ q) :=
    ((contDiffOn_shiftedDyadicAmp v₀ hχ β X₀ Y₀ j).contDiffAt
      ((isOpen_ne.preimage contDiff_upsilon0.continuous).mem_nhds hups)).of_le (by simp)
  have hΨ_at : ContDiffAt ℝ k Ψ q :=
    ((hΨ q (hKΩ hq)).contDiffAt (hΩ.mem_nhds (hKΩ hq))).of_le (by simp)
  have hbΨ_at : ContDiffAt ℝ k (b ∘ Ψ) q := hb_at.comp q hΨ_at
  have hop := hCop (fun y ↦ κQ y * b (Ψ y)) q hq (((hκQ.of_le (by simp)).contDiffAt).mul hbΨ_at)
  rw [Nat.add_zero, norm_iteratedFDeriv_zero] at hop
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hbΨ_at.eventually (by simp))
  let W : Set (ParamQ d n) := ball q r ∩ Ω; have hW_open : IsOpen W := isOpen_ball.inter hΩ
  have hqW : q ∈ W := ⟨mem_ball_self hr, hKΩ hq⟩
  have hbΨ_W : ContDiffOn ℝ k (b ∘ Ψ) W := fun y hy ↦ (hball y hy.1).contDiffWithinAt
  have hjet_b : jetMaxNorm b (Ψ q) k ≤ Cb * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
    simpa only [pow_zero, div_one] using hCb X₀ Y₀ hXY (Ψ q) (mem_image_of_mem Ψ hq) hups j
  have hcomp_le : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (b ∘ Ψ) q‖ ≤
      (k.factorial * Cjet * D ^ k * Cb) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
    intro m hm
    have hfac := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
      (hb_at.of_le (by exact_mod_cast hm)) (hΨ_at.of_le (by exact_mod_cast hm))
      (C := Cjet * jetMaxNorm b (Ψ q) k) (D := D)
      (fun r hr_le ↦ hCjet b (Ψ q) hb_at r (hr_le.trans hm))
      fun r _ hr2 ↦ (hD₀ r (hr2.trans hm) q hq).trans
        ((le_max_right 1 D₀).trans (le_self_pow₀ hD_ge1 (by omega)))
    have hfact_le : (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hm
    have hD_pow : D ^ m ≤ D ^ k := pow_le_pow_right₀ hD_ge1 hm
    calc ‖iteratedFDeriv ℝ m (b ∘ Ψ) q‖
        ≤ m.factorial * (Cjet * jetMaxNorm b (Ψ q) k) * D ^ m := hfac
      _ ≤ k.factorial * (Cjet * (Cb * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j))) * D ^ k := by
          gcongr; exact mul_nonneg hCjet_nn (jetMaxNorm_nonneg _ _)
      _ = (k.factorial * Cjet * D ^ k * Cb) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by ring
  have hi_le : ∀ i ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ i (fun y ↦ κQ y * b (Ψ y)) q‖ ≤
        C_comp * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
    intro i hi; have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmul := norm_iteratedFDerivWithin_mul_le ((hκQ.of_le (by simp)).contDiffOn)
      (hbΨ_W.of_le (by exact_mod_cast hik)) hW_open.uniqueDiffOn hqW le_rfl
    rw [iteratedFDerivWithin_of_isOpen i hW_open hqW] at hmul
    refine hmul.trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans
      ((sum_choose_mul_le Bκ _ hBκ_nn fun p _ ↦
        hcomp_le (i - p) ((Nat.sub_le i p).trans hik)).trans ?_))
    · have hpi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [iteratedFDerivWithin_of_isOpen p hW_open hqW,
        iteratedFDerivWithin_of_isOpen (i - p) hW_open hqW]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBκ p (hpi.trans hik) q hq) (Nat.cast_nonneg _))
        (norm_nonneg _)
    · dsimp [C_comp]; rw [← mul_assoc ((2 : ℝ) ^ i * Bκ)]; gcongr; norm_num
  calc ‖(Microlocal.transposeVecFieldOp X)^[k] (fun y ↦ κQ y * b (Ψ y)) q‖
      ≤ Cop * ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i (fun y ↦ κQ y * b (Ψ y)) q‖ := hop
    _ ≤ Cop * ∑ _i ∈ Finset.range (k + 1),
          (C_comp * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi_le) hCop_nn
    _ = Cop * ((k + 1 : ℝ) * C_comp) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Papers.arxiv_2605_05839

end
