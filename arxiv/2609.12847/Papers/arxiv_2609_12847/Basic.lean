module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Foundations for the Liouville Equation with Nonlinear Robin Boundary Condition

Core partial differential operators, smooth boundary holomorphic regularity (`IsAInfty`),
two-component spinor algebra, projective potential identities, nonexistence for nonpositive
boundary parameter, and radial bubble root classification on the closed unit disk for
Jingbo Dou, Yunyun Hu, and Keqing Peng, *Classification of solutions to the Liouville equation
with a nonlinear Robin boundary condition on the unit disk* (`arXiv:2609.12847`).

## Main declarations

- **Radial and boundary-holomorphic operators**:
  `Papers.arxiv_2609_12847.radialDeriv`, `Papers.arxiv_2609_12847.IsAInfty`,
  `Papers.arxiv_2609_12847.holoDerivWithin`,
  `Papers.arxiv_2609_12847.IsAInfty.holoDerivWithin`,
  `Papers.arxiv_2609_12847.IsAInfty.fderivWithin_eq_smul_holoDerivWithin`,
  `Papers.arxiv_2609_12847.IsAInfty.radialDeriv_eq_of_mem_sphere`,
  `Papers.arxiv_2609_12847.IsAInfty.hasDerivAt_circle`.
- **Boundary value problem and radial symmetry**:
  `Papers.arxiv_2609_12847.IsLiouvilleRobinSol`, `Papers.arxiv_2609_12847.IsRadial`,
  `Papers.arxiv_2609_12847.isRadial_iff_rotation_invariant`,
  `Papers.arxiv_2609_12847.radialBubble`, `Papers.arxiv_2609_12847.radialParamEq`.
- **Wirtinger operators on the closed disk and spinor algebra**:
  `Papers.arxiv_2609_12847.dZ`, `Papers.arxiv_2609_12847.dZBar`,
  `Papers.arxiv_2609_12847.contDiffOn_dZ`, `Papers.arxiv_2609_12847.contDiffOn_dZBar`,
  `Papers.arxiv_2609_12847.uZ`, `Papers.arxiv_2609_12847.uZZ`,
  `Papers.arxiv_2609_12847.uZBar`,
  `Papers.arxiv_2609_12847.projPotential`, `Papers.arxiv_2609_12847.hermInner`,
  `Papers.arxiv_2609_12847.vecNormSq`, `Papers.arxiv_2609_12847.wronskianDet`,
  `Papers.arxiv_2609_12847.gram_identity`, `Papers.arxiv_2609_12847.wronskianDet_mulVec`,
  `Papers.arxiv_2609_12847.vecNormSq_mulVec_of_mem_unitaryGroup`.
- **Projective potential identities and radial classification**:
  `Papers.arxiv_2609_12847.u_zzbar_eq`, `Papers.arxiv_2609_12847.p_diff_identity`,
  `Papers.arxiv_2609_12847.p_zz_add_projPotential_mul`,
  `Papers.arxiv_2609_12847.isAInfty_projPotential`,
  `Papers.arxiv_2609_12847.isLiouvilleRobinSol_radialBubble`,
  `Papers.arxiv_2609_12847.isRadial_radialBubble`,
  `Papers.arxiv_2609_12847.not_isLiouvilleRobinSol_of_nonpos`,
  `Papers.arxiv_2609_12847.radialParamEq_unique_of_lt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_iff_of_eq_two`,
  `Papers.arxiv_2609_12847.radialParamEq_iff_of_two_lt_lt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_iff_of_eq_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.not_radialParamEq_of_gt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_unique_of_pos_le_two`.

## Source correspondence

- Equation `\label{Onofri-E-L}`: `Papers.arxiv_2609_12847.IsLiouvilleRobinSol`.
- Equations `\label{R-class-large}` and `\label{R-disc-range}`:
  `Papers.arxiv_2609_12847.radialBubble`, `Papers.arxiv_2609_12847.radialParamEq`,
  `Papers.arxiv_2609_12847.isLiouvilleRobinSol_radialBubble`,
  `Papers.arxiv_2609_12847.isRadial_radialBubble`.
- Theorem `\label{radial-rigidity}` (i):
  `Papers.arxiv_2609_12847.not_isLiouvilleRobinSol_of_nonpos`.
- Corollary `\label{radial-all-lambda}` (algebraic root classification of `\label{R-equation}`):
  `Papers.arxiv_2609_12847.radialParamEq_unique_of_lt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_iff_of_eq_two`,
  `Papers.arxiv_2609_12847.radialParamEq_iff_of_two_lt_lt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_pos_distinct_of_two_lt_lt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_iff_of_eq_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.not_radialParamEq_of_gt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radialParamEq_unique_of_pos_le_two`.
- Lemma `\label{p-identities}`:
  `Papers.arxiv_2609_12847.u_zzbar_eq`, `Papers.arxiv_2609_12847.p_diff_identity`,
  `Papers.arxiv_2609_12847.p_zz_add_projPotential_mul`,
  `Papers.arxiv_2609_12847.isAInfty_projPotential`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff ComplexConjugate Gradient Laplacian

namespace Papers.arxiv_2609_12847

private lemma uniqueDiffOn_closedBall_one : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) := by
  refine uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_
  rw [interior_closedBall (0 : ℂ) one_ne_zero]
  exact Metric.nonempty_ball.mpr zero_lt_one

private lemma closedBall_mem_nhds_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall

private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma exp_I_mul_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by simp

private lemma exp_I_mul_mem_closedBall (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 :=
  Metric.sphere_subset_closedBall (exp_I_mul_mem_sphere θ)

/-! ### 1. Radial derivative, `IsAInfty`, `holoDerivWithin`, and core PDE definitions -/

section RadialAndHoloDeriv

section RealSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial directional derivative `z ↦ Df|_{\overline{\mathbb{D}}}(z)(z)` on the closed unit disk;
on `|z| = 1`, this coincides with the outward unit normal derivative `∂_ν f = ∂_r f`,
and on the whole closed disk it represents the radial Euler operator `r ∂_r f`. -/
noncomputable def radialDeriv (f : ℂ → E) (z : ℂ) : E :=
  fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z z

theorem radialDeriv_def (f : ℂ → E) (z : ℂ) :
    radialDeriv f z = fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z z :=
  (rfl)

/-- Complex directional derivative in direction `1` within the closed unit disk
`Df|_{\overline{\mathbb{D}}}(z)(1)`, extending the interior complex derivative continuously up to
the unit circle for functions in `A^∞(\mathbb{D})`. -/
noncomputable def holoDerivWithin (f : ℂ → E) (z : ℂ) : E :=
  fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z 1

theorem holoDerivWithin_def (f : ℂ → E) (z : ℂ) :
    holoDerivWithin f z = fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z 1 :=
  (rfl)

/-- On the open unit disk `ball 0 1`, `radialDeriv f z` agrees with `fderiv ℝ f z z`. -/
theorem radialDeriv_eq_fderiv_of_mem_ball {f : ℂ → E} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    radialDeriv f z = fderiv ℝ f z z := by
  rw [radialDeriv_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz)]

/-- At any point `z ∈ closedBall 0 1` where `f` is `ℝ`-differentiable in the ambient plane,
`radialDeriv f z` agrees with `fderiv ℝ f z z`. -/
theorem radialDeriv_eq_fderiv_of_differentiableAt {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    radialDeriv f z = fderiv ℝ f z z := by
  rw [radialDeriv_def, fderivWithin_eq_fderiv (uniqueDiffOn_closedBall_one z hz) hf]

/-- For `f` of class `C¹` on the closed unit disk and `z` on the unit circle, the radial ray
`r ↦ f (r * z)` has left-sided derivative `radialDeriv f z` at `r = 1` within `(-∞, 1]`. -/
theorem hasDerivWithinAt_radial_of_contDiffOn {f : ℂ → E} {z : ℂ}
    (hf : ContDiffOn ℝ 1 f (Metric.closedBall (0 : ℂ) 1))
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    HasDerivWithinAt (fun r : ℝ ↦ f ((r : ℂ) * z)) (radialDeriv f z) (Set.Iic 1) 1 := by
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
  have hdf : HasFDerivWithinAt f (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z)
      (Metric.closedBall (0 : ℂ) 1) ((1 : ℂ) * z) := by
    simpa [one_mul] using (hf.differentiableOn one_ne_zero z hz_cb).hasFDerivWithinAt
  have hray : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * z) z 1 := by
    simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z
  have hmaps : Set.MapsTo (fun r : ℝ ↦ (r : ℂ) * z) (Set.Icc 0 1)
      (Metric.closedBall (0 : ℂ) 1) := by
    intro r hr
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1, mem_sphere_zero_iff_norm.mp hz, mul_one]
    exact hr.2
  have hIcc : HasDerivWithinAt (fun r : ℝ ↦ f ((r : ℂ) * z)) (radialDeriv f z)
      (Set.Icc 0 1) 1 := by
    rw [radialDeriv_def]
    exact hdf.comp_hasDerivWithinAt (1 : ℝ) (hray.hasDerivWithinAt (s := Set.Icc 0 1)) hmaps
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Iic 1] (1 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Ici 0, Ici_mem_nhds zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  exact hIcc.mono_of_mem_nhdsWithin hnhds

/-- For `f` of class `C¹` on the closed unit disk, `z` on the unit circle, and `r ∈ (0, 1)`,
the radial slice `t ↦ f (t * z)` has derivative `fderiv ℝ f (r * z) z` at `r`. -/
theorem hasDerivAt_radial_of_contDiffOn {f : ℂ → E} {z : ℂ} {r : ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.closedBall (0 : ℂ) 1))
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * z)) (fderiv ℝ f ((r : ℂ) * z) z) r := by
  have hrz_ball : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.mp hz, mul_one]
    exact hr.2
  have hdf : DifferentiableAt ℝ f ((r : ℂ) * z) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (closedBall_mem_nhds_of_mem_ball hrz_ball)
  have hray : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z r := by
    simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const z
  exact hdf.hasFDerivAt.comp_hasDerivAt r hray

end RealSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The boundary-smooth disk algebra `A^∞(\mathbb{D}; E)` of maps `f : ℂ → E` that are holomorphic
on the open unit disk `ball 0 1` and smooth (`C^∞` over `ℝ`) on the closed unit disk
`closedBall 0 1`. -/
def IsAInfty (f : ℂ → E) : Prop :=
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1)

theorem isAInfty_def (f : ℂ → E) :
    IsAInfty f = (DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1)) :=
  (rfl)

@[simp]
theorem isAInfty_iff {f : ℂ → E} :
    IsAInfty f ↔ DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1) :=
  Iff.rfl

/-- Any `f ∈ A^∞(\mathbb{D}; E)` is complex differentiable on `ball 0 1`. -/
theorem IsAInfty.differentiableOn {f : ℂ → E} (hf : IsAInfty f) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := hf.1

/-- Any `f ∈ A^∞(\mathbb{D}; E)` is `ℝ`-smooth on `closedBall 0 1`. -/
theorem IsAInfty.contDiffOn {f : ℂ → E} (hf : IsAInfty f) :
    ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1) := hf.2

/-- Any `f ∈ A^∞(\mathbb{D}; E)` is continuous on `closedBall 0 1`. -/
theorem IsAInfty.continuousOn {f : ℂ → E} (hf : IsAInfty f) :
    ContinuousOn f (Metric.closedBall (0 : ℂ) 1) := hf.2.continuousOn

/-- Any constant function belongs to `A^∞(\mathbb{D}; E)`. -/
theorem isAInfty_const (c : E) : IsAInfty (fun _ : ℂ ↦ c) :=
  ⟨differentiableOn_const c, contDiffOn_const⟩

/-- The identity map `z ↦ z` belongs to `A^∞(\mathbb{D}; ℂ)`. -/
theorem isAInfty_id : IsAInfty (fun z : ℂ ↦ z) := ⟨differentiableOn_id, contDiffOn_id⟩

/-- Closure of `A^∞(\mathbb{D}; E)` under pointwise addition. -/
theorem IsAInfty.add {f g : ℂ → E} (hf : IsAInfty f) (hg : IsAInfty g) :
    IsAInfty (fun z ↦ f z + g z) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Closure of `A^∞(\mathbb{D}; E)` under pointwise subtraction. -/
theorem IsAInfty.sub {f g : ℂ → E} (hf : IsAInfty f) (hg : IsAInfty g) :
    IsAInfty (fun z ↦ f z - g z) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Closure of `A^∞(\mathbb{D}; E)` under pointwise negation. -/
theorem IsAInfty.neg {f : ℂ → E} (hf : IsAInfty f) :
    IsAInfty (fun z ↦ -f z) := ⟨hf.1.neg, hf.2.neg⟩

/-- Closure of `A^∞(\mathbb{D}; E)` under constant complex scalar multiplication. -/
theorem IsAInfty.const_smul {f : ℂ → E} (c : ℂ) (hf : IsAInfty f) :
    IsAInfty (fun z ↦ c • f z) := ⟨hf.1.const_smul c, hf.2.const_smul c⟩

/-- Closure of `A^∞(\mathbb{D}; E)` under scalar multiplication by `c ∈ A^∞(\mathbb{D}; ℂ)`. -/
theorem IsAInfty.smul {c : ℂ → ℂ} {f : ℂ → E} (hc : IsAInfty c) (hf : IsAInfty f) :
    IsAInfty (fun z ↦ c z • f z) := ⟨hc.1.smul hf.1, hc.2.smul hf.2⟩

/-- Closure of `A^∞(\mathbb{D}; ℂ)` under pointwise multiplication. -/
theorem IsAInfty.mul {f g : ℂ → ℂ} (hf : IsAInfty f) (hg : IsAInfty g) :
    IsAInfty (fun z ↦ f z * g z) := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

/-- Closure of `A^∞(\mathbb{D}; ℂ)` under natural powers. -/
theorem IsAInfty.pow {f : ℂ → ℂ} (hf : IsAInfty f) (n : ℕ) :
    IsAInfty (fun z ↦ f z ^ n) := ⟨hf.1.pow n, hf.2.pow n⟩

/-- Closure of `A^∞(\mathbb{D}; ℂ)` under postcomposition with `Complex.exp`. -/
theorem IsAInfty.cexp {f : ℂ → ℂ} (hf : IsAInfty f) :
    IsAInfty (fun z ↦ Complex.exp (f z)) :=
  ⟨hf.1.cexp, Complex.contDiff_exp.comp_contDiffOn hf.2⟩

/-- Closure of `A^∞(\mathbb{D}; ℂ)` under inversion when nonvanishing on `closedBall 0 1`. -/
theorem IsAInfty.inv {f : ℂ → ℂ} (hf : IsAInfty f)
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0) :
    IsAInfty (fun z ↦ (f z)⁻¹) :=
  ⟨hf.1.inv (fun z hz ↦ hne z (Metric.ball_subset_closedBall hz)), hf.2.inv hne⟩

/-- Closure of `A^∞(\mathbb{D}; ℂ)` under division by a denominator nonvanishing on
`closedBall 0 1`. -/
theorem IsAInfty.div {f g : ℂ → ℂ} (hf : IsAInfty f) (hg : IsAInfty g)
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0) :
    IsAInfty (fun z ↦ f z / g z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

/-- On the open unit disk `ball 0 1`, `holoDerivWithin f z` equals the complex derivative
`deriv f z` whenever `f` is holomorphic on `ball 0 1`. -/
theorem holoDerivWithin_eq_deriv_of_mem_ball {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    holoDerivWithin f z = deriv f z := by
  have hdf : DifferentiableAt ℂ f z := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  rw [holoDerivWithin_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz),
    hdf.fderiv_restrictScalars ℝ]
  exact fderiv_apply_one_eq_deriv

/-- For `f ∈ A^∞(\mathbb{D}; E)`, the real differential on the closed unit disk is complex-linear
everywhere up to the boundary: `Df|_{\overline{\mathbb{D}}}(z)(v) = v • holoDerivWithin f z`. -/
theorem IsAInfty.fderivWithin_eq_smul_holoDerivWithin {f : ℂ → E} (hf : IsAInfty f)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (v : ℂ) :
    fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z v = v • holoDerivWithin f z := by
  have hcont_df : ContinuousOn (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1))
      (Metric.closedBall (0 : ℂ) 1) :=
    (hf.2.fderivWithin uniqueDiffOn_closedBall_one (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn
  have hcont_lhs : ContinuousOn
      (fun w ↦ fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) w v)
      (Metric.closedBall (0 : ℂ) 1) :=
    hcont_df.clm_apply continuousOn_const
  have hcont_rhs : ContinuousOn (fun w ↦ v • holoDerivWithin f w)
      (Metric.closedBall (0 : ℂ) 1) :=
    (hcont_df.clm_apply continuousOn_const).const_smul v
  have heq_ball : Set.EqOn
      (fun w ↦ fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) w v)
      (fun w ↦ v • holoDerivWithin f w)
      (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    dsimp only
    have hdw : DifferentiableAt ℂ f w := hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    rw [holoDerivWithin_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw),
      hdw.fderiv_restrictScalars ℝ]
    simpa only [ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one] using
      (fderiv ℂ f w).map_smul v (1 : ℂ)
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact heq_ball.of_subset_closure hcont_lhs hcont_rhs Metric.ball_subset_closedBall hsub hz

/-- The boundary-extended complex derivative `holoDerivWithin f` preserves `A^∞(\mathbb{D}; E)`. -/
theorem IsAInfty.holoDerivWithin {f : ℂ → E} (hf : IsAInfty f) :
    IsAInfty (Papers.arxiv_2609_12847.holoDerivWithin f) := by
  have hsmooth : ContDiffOn ℝ ∞ (Papers.arxiv_2609_12847.holoDerivWithin f)
      (Metric.closedBall (0 : ℂ) 1) :=
    (hf.2.fderivWithin uniqueDiffOn_closedBall_one (m := ∞) le_rfl).clm_apply contDiffOn_const
  refine ⟨?_, hsmooth⟩
  intro z hz
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have hf2 : ContDiffAt ℝ 2 f z := (hf.2.contDiffAt hnhds).of_le (by simp)
  have hsymm := hf2.isSymmSndFDerivAt (by simp)
  have hdf1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf2.fderiv_right (by norm_num)
  have hd_g : DifferentiableAt ℝ (Papers.arxiv_2609_12847.holoDerivWithin f) z :=
    (hsmooth.contDiffAt hnhds).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hd_g]
  have heq_one : Papers.arxiv_2609_12847.holoDerivWithin f =ᶠ[𝓝 z] fun w ↦ fderiv ℝ f w 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [holoDerivWithin_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]
  have heq_I : (fun w ↦ fderiv ℝ f w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ Complex.I • fderiv ℝ f w 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hdw : DifferentiableAt ℂ f w := hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    rw [hdw.fderiv_restrictScalars ℝ]
    simpa only [ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one] using
      (fderiv ℂ f w).map_smul Complex.I (1 : ℂ)
  have hd_f1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    (hdf1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)
  have hH_one (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z v =
      fderiv ℝ (fderiv ℝ f) z v 1 := by
    rw [fderiv_clm_apply (hdf1.differentiableAt one_ne_zero) (differentiableAt_const 1)]
    simp
  have hH_I : fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 =
      fderiv ℝ (fderiv ℝ f) z 1 Complex.I := by
    rw [fderiv_clm_apply (hdf1.differentiableAt one_ne_zero) (differentiableAt_const Complex.I)]
    simp
  have hsmul_f1 : fderiv ℝ (fun w ↦ Complex.I • fderiv ℝ f w 1) z =
      Complex.I • fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    (hd_f1.hasFDerivAt.const_smul Complex.I).fderiv
  have hCR : fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I =
      Complex.I • fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 := by
    rw [hH_one Complex.I, ← hsymm 1 Complex.I, ← hH_I, heq_I.fderiv_eq, hsmul_f1, smul_apply]
  rw [heq_one.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one, hCR,
    smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

/-- For `f ∈ A^∞(\mathbb{D}; E)` and `z` in the closed unit disk, `radialDeriv f z` equals
`z • holoDerivWithin f z` (the Euler derivative `D f = z f'`). -/
theorem IsAInfty.radialDeriv_eq_of_mem_closedBall {f : ℂ → E} (hf : IsAInfty f)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    radialDeriv f z = z • Papers.arxiv_2609_12847.holoDerivWithin f z := by
  rw [radialDeriv_def, hf.fderivWithin_eq_smul_holoDerivWithin hz]

/-- On the unit circle `sphere 0 1`, any `f ∈ A^∞(\mathbb{D}; E)` satisfies
`radialDeriv f z = z • holoDerivWithin f z` (`∂_r f = D f`). -/
theorem IsAInfty.radialDeriv_eq_of_mem_sphere {f : ℂ → E} (hf : IsAInfty f)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv f z = z • Papers.arxiv_2609_12847.holoDerivWithin f z :=
  hf.radialDeriv_eq_of_mem_closedBall (Metric.sphere_subset_closedBall hz)

/-- Angular differentiation along `θ ↦ e^{iθ}` of `f ∈ A^∞(\mathbb{D}; E)` satisfies
`d/dθ f(e^{iθ}) = (i e^{iθ}) • holoDerivWithin f (e^{iθ})` (`\dot{f} = i D f` on `S¹`). -/
theorem IsAInfty.hasDerivAt_circle {f : ℂ → E} (hf : IsAInfty f) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
      ((Complex.I * Complex.exp (Complex.I * (θ : ℂ))) •
        Papers.arxiv_2609_12847.holoDerivWithin f (Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  set z₀ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := exp_I_mul_mem_closedBall θ
  have hdf : HasFDerivWithinAt f (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z₀)
      (Metric.closedBall (0 : ℂ) 1) z₀ :=
    (hf.2.differentiableOn (by simp) z₀ hz₀).hasFDerivWithinAt
  have hγ : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * z₀) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa [mul_one] using Complex.ofRealCLM.hasDerivAt (x := θ) |>.const_mul Complex.I
    simpa [z₀, mul_comm] using hlin.cexp
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
      (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z₀ (Complex.I * z₀)) Set.univ θ :=
    hdf.comp_hasDerivWithinAt θ hγ.hasDerivWithinAt (fun t _ ↦ exp_I_mul_mem_closedBall t)
  rw [hasDerivWithinAt_univ, hf.fderivWithin_eq_smul_holoDerivWithin hz₀] at hcomp
  exact hcomp

end ComplexSpace

end RadialAndHoloDeriv

/-! ### Liouville-Robin boundary value problem, radiality, and radial bubbles -/

/-- Smooth solution predicate for the Liouville equation with nonlinear Robin boundary condition
on the unit disk: `u ∈ C^∞(\overline{\mathbb{D}})`, `-Δ u = e^{2u}` in `\mathbb{D}`, and
`∂_ν u + λ = e^u` on `S¹`. -/
def IsLiouvilleRobinSol (lam : ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, -Laplacian.laplacian u z = Real.exp (2 * u z)) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, radialDeriv u z + lam = Real.exp (u z))

theorem isLiouvilleRobinSol_def (lam : ℝ) (u : ℂ → ℝ) :
    IsLiouvilleRobinSol lam u =
      (ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, -Laplacian.laplacian u z = Real.exp (2 * u z)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, radialDeriv u z + lam = Real.exp (u z))) :=
  (rfl)

@[simp]
theorem isLiouvilleRobinSol_iff {lam : ℝ} {u : ℂ → ℝ} :
    IsLiouvilleRobinSol lam u ↔
      ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, -Laplacian.laplacian u z = Real.exp (2 * u z)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, radialDeriv u z + lam = Real.exp (u z)) :=
  Iff.rfl

/-- Smoothness of a Liouville-Robin solution on `closedBall 0 1`. -/
theorem IsLiouvilleRobinSol.contDiffOn {lam : ℝ} {u : ℂ → ℝ} (h : IsLiouvilleRobinSol lam u) :
    ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1) := h.1

/-- Interior Liouville equation `-Δ u = e^{2u}` on `ball 0 1`. -/
theorem IsLiouvilleRobinSol.neg_laplacian_eq {lam : ℝ} {u : ℂ → ℝ}
    (h : IsLiouvilleRobinSol lam u) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -Laplacian.laplacian u z = Real.exp (2 * u z) := h.2.1 z hz

/-- Signed interior Liouville equation `Δ u = -e^{2u}` on `ball 0 1`. -/
theorem IsLiouvilleRobinSol.laplacian_eq {lam : ℝ} {u : ℂ → ℝ}
    (h : IsLiouvilleRobinSol lam u) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Laplacian.laplacian u z = -Real.exp (2 * u z) := by linarith [h.neg_laplacian_eq hz]

/-- Nonlinear Robin boundary equation `∂_ν u + λ = e^u` on `sphere 0 1`. -/
theorem IsLiouvilleRobinSol.radialDeriv_add_eq {lam : ℝ} {u : ℂ → ℝ}
    (h : IsLiouvilleRobinSol lam u) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv u z + lam = Real.exp (u z) := h.2.2 z hz

/-- Rearranged Robin boundary equation `∂_ν u = e^u - λ` on `sphere 0 1`. -/
theorem IsLiouvilleRobinSol.radialDeriv_eq {lam : ℝ} {u : ℂ → ℝ}
    (h : IsLiouvilleRobinSol lam u) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv u z = Real.exp (u z) - lam := by linarith [h.radialDeriv_add_eq hz]

/-- Radial symmetry on the closed unit disk: `u z` depends on `z ∈ closedBall 0 1` only through
its Euclidean norm `‖z‖`. -/
def IsRadial (u : ℂ → ℝ) : Prop :=
  ∀ z w : ℂ, z ∈ Metric.closedBall (0 : ℂ) 1 → w ∈ Metric.closedBall (0 : ℂ) 1 →
    ‖z‖ = ‖w‖ → u z = u w

theorem isRadial_def (u : ℂ → ℝ) :
    IsRadial u = (∀ z w : ℂ, z ∈ Metric.closedBall (0 : ℂ) 1 → w ∈ Metric.closedBall (0 : ℂ) 1 →
      ‖z‖ = ‖w‖ → u z = u w) :=
  (rfl)

/-- Radial symmetry on the closed unit disk is equivalent to invariance under rotations
`z ↦ e^{iθ} z` for all `θ ∈ ℝ` and `z ∈ closedBall 0 1`. -/
theorem isRadial_iff_rotation_invariant {u : ℂ → ℝ} :
    IsRadial u ↔ ∀ (θ : ℝ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) 1 →
      u (Complex.exp (Complex.I * (θ : ℂ)) * z) = u z := by
  constructor
  · intro hu θ z hz
    have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) * z‖ = ‖z‖ := by
      rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
    have hmem : Complex.exp (Complex.I * (θ : ℂ)) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, hnorm] using hz
    exact hu _ _ hmem hz hnorm
  · intro hrot z w hz hw hzw
    have hpolar (ζ : ℂ) (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) : u ζ = u (‖ζ‖ : ℂ) := by
      have hnorm_mem : (‖ζ‖ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hζ
      have hdecomp : Complex.exp (Complex.I * (ζ.arg : ℂ)) * (‖ζ‖ : ℂ) = ζ := by
        rw [mul_comm, mul_comm Complex.I]
        exact Complex.norm_mul_exp_arg_mul_I ζ
      simpa [hdecomp] using hrot ζ.arg (‖ζ‖ : ℂ) hnorm_mem
    rw [hpolar z hz, hpolar w hw, hzw]

/-- Explicit radial spherical bubble profile `u_R(z) = log (2 R / (1 + R² ‖z‖²))`. -/
noncomputable def radialBubble (R : ℝ) (z : ℂ) : ℝ :=
  Real.log (2 * R / (1 + R ^ 2 * ‖z‖ ^ 2))

theorem radialBubble_def (R : ℝ) (z : ℂ) :
    radialBubble R z = Real.log (2 * R / (1 + R ^ 2 * ‖z‖ ^ 2)) :=
  (rfl)

/-- Compatibility quadratic `(λ - 2) R² - 2 R + λ = 0` governing radial bubble solutions. -/
def radialParamEq (lam R : ℝ) : Prop :=
  (lam - 2) * R ^ 2 - 2 * R + lam = 0

theorem radialParamEq_def (lam R : ℝ) :
    radialParamEq lam R = ((lam - 2) * R ^ 2 - 2 * R + lam = 0) :=
  (rfl)

@[simp]
theorem radialParamEq_iff {lam R : ℝ} :
    radialParamEq lam R ↔ (lam - 2) * R ^ 2 - 2 * R + lam = 0 :=
  Iff.rfl

/-! ### 2. Wirtinger derivatives within `closedBall 0 1` and 2D spinor algebra -/

/-- Holomorphic Wirtinger derivative `∂_z f = (∂_{x₁} f - i ∂_{x₂} f) / 2` computed from the
real derivative within the closed unit disk `closedBall 0 1`. -/
noncomputable def dZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z 1 -
    Complex.I * fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z Complex.I)

theorem dZ_def (f : ℂ → ℂ) (z : ℂ) :
    dZ f z = (2 : ℂ)⁻¹ * (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z 1 -
      Complex.I * fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z Complex.I) :=
  (rfl)

/-- Antiholomorphic Wirtinger derivative `∂_{\bar z} f = (∂_{x₁} f + i ∂_{x₂} f) / 2` computed from
the real derivative within the closed unit disk `closedBall 0 1`. -/
noncomputable def dZBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z 1 +
    Complex.I * fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z Complex.I)

theorem dZBar_def (f : ℂ → ℂ) (z : ℂ) :
    dZBar f z = (2 : ℂ)⁻¹ * (fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z 1 +
      Complex.I * fderivWithin ℝ f (Metric.closedBall (0 : ℂ) 1) z Complex.I) :=
  (rfl)

/-- On the open unit disk `ball 0 1`, `dZ f z` coincides with `TauCeti.wirtingerDeriv f z 1`. -/
theorem dZ_eq_wirtingerDeriv_of_mem_ball {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZ f z = TauCeti.wirtingerDeriv f z 1 := by
  rw [dZ_def, TauCeti.wirtingerDeriv_apply,
    fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz)]
  simp [smul_eq_mul]

/-- On the open unit disk `ball 0 1`, `dZBar f z` coincides with
`TauCeti.conjWirtingerDeriv f z 1`. -/
theorem dZBar_eq_conjWirtingerDeriv_of_mem_ball {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZBar f z = TauCeti.conjWirtingerDeriv f z 1 := by
  rw [dZBar_def, TauCeti.conjWirtingerDeriv_apply,
    fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz)]
  simp [smul_eq_mul]

/-- Smoothness of `f` on `closedBall 0 1` implies smoothness of `dZ f` on `closedBall 0 1`. -/
theorem contDiffOn_dZ {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1)) :
    ContDiffOn ℝ ∞ (dZ f) (Metric.closedBall (0 : ℂ) 1) := by
  have hdf := hf.fderivWithin uniqueDiffOn_closedBall_one (m := ∞) le_rfl
  exact contDiffOn_const.mul
    ((hdf.clm_apply contDiffOn_const).sub
      (contDiffOn_const.mul (hdf.clm_apply contDiffOn_const)))

/-- Smoothness of `f` on `closedBall 0 1` implies smoothness of `dZBar f` on `closedBall 0 1`. -/
theorem contDiffOn_dZBar {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1)) :
    ContDiffOn ℝ ∞ (dZBar f) (Metric.closedBall (0 : ℂ) 1) := by
  have hdf := hf.fderivWithin uniqueDiffOn_closedBall_one (m := ∞) le_rfl
  exact contDiffOn_const.mul
    ((hdf.clm_apply contDiffOn_const).add
      (contDiffOn_const.mul (hdf.clm_apply contDiffOn_const)))

/-- First complex derivative `u_z = ∂_z u` of a real-valued function `u : ℂ → ℝ` on the closed
unit disk. -/
noncomputable def uZ (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  dZ (fun w ↦ (u w : ℂ)) z

theorem uZ_def (u : ℂ → ℝ) (z : ℂ) :
    uZ u z = dZ (fun w ↦ (u w : ℂ)) z :=
  (rfl)

/-- Second complex derivative `u_{zz} = ∂_z (∂_z u)` of `u : ℂ → ℝ` on the closed unit disk. -/
noncomputable def uZZ (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  dZ (uZ u) z

theorem uZZ_def (u : ℂ → ℝ) (z : ℂ) :
    uZZ u z = dZ (uZ u) z :=
  (rfl)

/-- Conjugate complex derivative `u_{\bar z} = ∂_{\bar z} u` of `u : ℂ → ℝ` on the closed unit
disk. -/
noncomputable def uZBar (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  dZBar (fun w ↦ (u w : ℂ)) z

theorem uZBar_def (u : ℂ → ℝ) (z : ℂ) :
    uZBar u z = dZBar (fun w ↦ (u w : ℂ)) z :=
  (rfl)

/-- Scalar projective potential `ϕ = u_{zz} - u_z²` associated with `u : ℂ → ℝ` (negative of the
projective ODE coefficient `q = u_z² - u_{zz}`). -/
noncomputable def projPotential (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  uZZ u z - (uZ u z) ^ 2

theorem projPotential_def (u : ℂ → ℝ) (z : ℂ) :
    projPotential u z = uZZ u z - (uZ u z) ^ 2 :=
  (rfl)

/-! ### Two-component spinor operations on `Fin 2 → ℂ` -/

/-- Standard Hermitian inner product `⟨ξ, η⟩ = ξ₀ \overline{η₀} + ξ₁ \overline{η₁}` on `ℂ²`
(complex-linear in the first slot and conjugate-linear in the second, matching the paper's
convention). -/
def hermInner (ξ η : Fin 2 → ℂ) : ℂ :=
  ξ 0 * star (η 0) + ξ 1 * star (η 1)

theorem hermInner_def (ξ η : Fin 2 → ℂ) :
    hermInner ξ η = ξ 0 * star (η 0) + ξ 1 * star (η 1) :=
  (rfl)

/-- Squared Euclidean norm `|ξ|² = ‖ξ₀‖² + ‖ξ₁‖²` of a two-component spinor `ξ : Fin 2 → ℂ`. -/
noncomputable def vecNormSq (ξ : Fin 2 → ℂ) : ℝ :=
  ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2

theorem vecNormSq_def (ξ : Fin 2 → ℂ) :
    vecNormSq ξ = ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 :=
  (rfl)

/-- Two-dimensional determinant / Wronskian pairing `det(ξ, η) = ξ₀ η₁ - ξ₁ η₀` on `Fin 2 → ℂ`. -/
def wronskianDet (ξ η : Fin 2 → ℂ) : ℂ :=
  ξ 0 * η 1 - ξ 1 * η 0

theorem wronskianDet_def (ξ η : Fin 2 → ℂ) :
    wronskianDet ξ η = ξ 0 * η 1 - ξ 1 * η 0 :=
  (rfl)

@[simp]
theorem hermInner_self (ξ : Fin 2 → ℂ) :
    hermInner ξ ξ = (vecNormSq ξ : ℂ) := by
  simp only [hermInner_def, vecNormSq_def, Complex.star_def, Complex.mul_conj', Complex.ofReal_add,
    Complex.ofReal_pow]

@[simp]
theorem hermInner_conj_symm (ξ η : Fin 2 → ℂ) :
    star (hermInner ξ η) = hermInner η ξ := by
  simp only [hermInner_def, star_add, star_mul, star_star]

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg (ξ : Fin 2 → ℂ) : 0 ≤ vecNormSq ξ := by rw [vecNormSq_def]; positivity

@[simp]
theorem vecNormSq_zero : vecNormSq 0 = 0 := by simp [vecNormSq_def]

@[simp]
theorem vecNormSq_eq_zero {ξ : Fin 2 → ℂ} : vecNormSq ξ = 0 ↔ ξ = 0 := by
  rw [vecNormSq_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : ‖ξ 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ξ 0‖, sq_nonneg ‖ξ 1‖]
  have h1 : ‖ξ 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ξ 0‖, sq_nonneg ‖ξ 1‖]
  ext i; fin_cases i
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)

theorem vecNormSq_pos_iff {ξ : Fin 2 → ℂ} : 0 < vecNormSq ξ ↔ ξ ≠ 0 := by
  rw [(vecNormSq_nonneg ξ).lt_iff_ne', ne_eq, vecNormSq_eq_zero]

@[simp]
theorem wronskianDet_self (ξ : Fin 2 → ℂ) : wronskianDet ξ ξ = 0 := by rw [wronskianDet_def]; ring

/-- Antisymmetry of `wronskianDet`. -/
theorem wronskianDet_swap (ξ η : Fin 2 → ℂ) : wronskianDet η ξ = -wronskianDet ξ η := by
  rw [wronskianDet_def, wronskianDet_def]; ring

/-- Two-dimensional Lagrange / Gram identity `|ξ|² |η|² - |⟨ξ, η⟩|² = |det(ξ, η)|²`. -/
theorem gram_identity (ξ η : Fin 2 → ℂ) :
    vecNormSq ξ * vecNormSq η - ‖hermInner ξ η‖ ^ 2 = ‖wronskianDet ξ η‖ ^ 2 := by
  simp only [vecNormSq_def, hermInner_def, wronskianDet_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Left multiplication by a `2 × 2` complex matrix scales `wronskianDet` by `M.det`. -/
theorem wronskianDet_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (ξ η : Fin 2 → ℂ) :
    wronskianDet (M.mulVec ξ) (M.mulVec η) = M.det * wronskianDet ξ η := by
  simp only [wronskianDet_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.det_fin_two]
  ring

/-- Unitary `2 × 2` matrices preserve `hermInner`. -/
theorem hermInner_mulVec_of_mem_unitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ξ η : Fin 2 → ℂ) :
    hermInner (M.mulVec ξ) (M.mulVec η) = hermInner ξ η := by
  have hstar : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have hdot (u v : Fin 2 → ℂ) : hermInner u v = dotProduct (star v) u := by
    simp [hermInner_def, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hdot, hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_eq_conjTranspose,
    Matrix.vecMul_vecMul, hstar, Matrix.vecMul_one]

/-- Unitary `2 × 2` matrices preserve `vecNormSq`. -/
theorem vecNormSq_mulVec_of_mem_unitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ξ : Fin 2 → ℂ) :
    vecNormSq (M.mulVec ξ) = vecNormSq ξ := by
  apply Complex.ofReal_injective
  rw [← hermInner_self, ← hermInner_self, hermInner_mulVec_of_mem_unitaryGroup hM]

/-! ### 3. Projective potential and `p = e^{-u}` differential identities -/

section PIdentities

private lemma dZ_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hfg : f =ᶠ[𝓝 z] g) : dZ f z = dZ g z := by
  rw [dZ_eq_wirtingerDeriv_of_mem_ball hz, dZ_eq_wirtingerDeriv_of_mem_ball hz,
    hfg.wirtingerDeriv_eq]

private lemma dZBar_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hfg : f =ᶠ[𝓝 z] g) : dZBar f z = dZBar g z := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, dZBar_eq_conjWirtingerDeriv_of_mem_ball hz,
    hfg.conjWirtingerDeriv_eq]

private lemma dZ_mul_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZ (fun w ↦ f w * g w) z = f z * dZ g z + dZ f z * g z := by
  rw [dZ_eq_wirtingerDeriv_of_mem_ball hz, dZ_eq_wirtingerDeriv_of_mem_ball hz,
    dZ_eq_wirtingerDeriv_of_mem_ball hz]
  simpa only [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hf hg 1

private lemma dZBar_mul_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZBar (fun w ↦ f w * g w) z = f z * dZBar g z + g z * dZBar f z := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, dZBar_eq_conjWirtingerDeriv_of_mem_ball hz,
    dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, TauCeti.conjWirtingerDeriv_fun_mul hf hg]
  simp [smul_eq_mul]

private lemma dZ_neg_of_mem_ball {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZ (fun w ↦ -f w) z = -dZ f z := by
  have h1 := closedBall_mem_nhds_of_mem_ball hz
  rw [dZ_def, dZ_def, fderivWithin_of_mem_nhds h1, fderivWithin_of_mem_nhds h1]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (-f) z 1 - Complex.I * fderiv ℝ (-f) z Complex.I) = _
  rw [fderiv_neg, neg_apply, neg_apply]; ring

private lemma dZBar_neg_of_mem_ball {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZBar (fun w ↦ -f w) z = -dZBar f z := by
  have h1 := closedBall_mem_nhds_of_mem_ball hz
  rw [dZBar_def, dZBar_def, fderivWithin_of_mem_nhds h1, fderivWithin_of_mem_nhds h1]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (-f) z 1 + Complex.I * fderiv ℝ (-f) z Complex.I) = _
  rw [fderiv_neg, neg_apply, neg_apply]; ring

private lemma dZBar_sub_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZBar (fun w ↦ f w - g w) z = dZBar f z - dZBar g z := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, dZBar_eq_conjWirtingerDeriv_of_mem_ball hz,
    dZBar_eq_conjWirtingerDeriv_of_mem_ball hz]
  change TauCeti.conjWirtingerDeriv (f - g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_sub hf hg, sub_apply]

private lemma dZ_const_mul_of_mem_ball (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hf : DifferentiableAt ℝ f z) :
    dZ (fun w ↦ c * f w) z = c * dZ f z := by
  rw [dZ_mul_of_mem_ball hz (differentiableAt_const c) hf]
  have hc : dZ (fun _ : ℂ ↦ c) z = 0 := by
    rw [dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz)]; simp
  rw [hc, zero_mul, add_zero]

private lemma fderiv_cexp_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w ↦ Complex.exp (f w)) z =
      ((ContinuousLinearMap.mulLeftRight ℂ ℂ (Complex.exp (f z)) 1).restrictScalars ℝ).comp
        (fderiv ℝ f z) := by
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.mulLeftRight ℂ ℂ (Complex.exp (f z)) 1).restrictScalars ℝ) (f z) := by
    convert (Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ using 1
    ext v; simp [mul_comm]
  exact (hexp.comp z hf.hasFDerivAt).fderiv

private lemma dZ_cexp_of_mem_ball {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) :
    dZ (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dZ f z := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  rw [dZ_def, dZ_def, fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds,
    fderiv_cexp_comp hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mulLeftRight_apply, mul_one]; ring

private lemma dZBar_cexp_of_mem_ball {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) :
    dZBar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dZBar f z := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  rw [dZBar_def, dZBar_def, fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds,
    fderiv_cexp_comp hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mulLeftRight_apply, mul_one]; ring

private lemma fderiv_linear_comb_fderiv (a b : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hdf : DifferentiableAt ℝ (fderiv ℝ f) z) (u : ℂ) :
    fderiv ℝ (fun w ↦ a * fderiv ℝ f w 1 + b * fderiv ℝ f w Complex.I) z u =
      a * fderiv ℝ (fderiv ℝ f) z u 1 + b * fderiv ℝ (fderiv ℝ f) z u Complex.I := by
  have hd (v : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z :=
    hdf.clm_apply (differentiableAt_const v)
  have hval (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
    rw [fderiv_clm_apply hdf (differentiableAt_const v)]; simp
  rw [fderiv_fun_add ((hd 1).const_mul a) ((hd Complex.I).const_mul b), add_apply,
    fderiv_const_mul (hd 1), fderiv_const_mul (hd Complex.I), smul_apply, smul_apply,
    hval 1, hval Complex.I, smul_eq_mul, smul_eq_mul]

private lemma second_wirtinger_eq_quarter_laplacian {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffOn ℝ ∞ f (Metric.closedBall (0 : ℂ) 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZBar (dZ f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z ∧
      dZ (dZBar f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have hf2 : ContDiffAt ℝ 2 f z := (hf.contDiffAt hnhds).of_le (by simp)
  have hsymm := hf2.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
    rw [fderiv_clm_apply hdf (differentiableAt_const v)]; simp
  have hev1 : dZ f =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * fderiv ℝ f w 1 + (-(2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ f w Complex.I := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]; ring
  have hev2 : dZBar f =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * fderiv ℝ f w 1 + ((2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ f w Complex.I := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [dZBar_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]; ring
  constructor
  · rw [dZBar_congr_of_mem_ball hz hev1, dZBar_def, fderivWithin_of_mem_nhds hnhds,
      fderiv_linear_comb_fderiv _ _ hdf 1, fderiv_linear_comb_fderiv _ _ hdf Complex.I,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdf,
      hH 1, hH Complex.I, hsymm 1 Complex.I]
    linear_combination -(1 / 4 : ℂ) * Complex.I_sq * fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I
  · rw [dZ_congr_of_mem_ball hz hev2, dZ_def, fderivWithin_of_mem_nhds hnhds,
      fderiv_linear_comb_fderiv _ _ hdf 1, fderiv_linear_comb_fderiv _ _ hdf Complex.I,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdf,
      hH 1, hH Complex.I, hsymm 1 Complex.I]
    linear_combination -(1 / 4 : ℂ) * Complex.I_sq * fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I

/-- Mixed complex derivative `u_{z\bar z} = -(1/4) e^{2u}` on the open unit disk for any solution
`u` of the Liouville-Robin problem. -/
theorem u_zzbar_eq {lam : ℝ} {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol lam u)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZBar (uZ u) z = -(1 / 4 : ℂ) * (Real.exp (2 * u z) : ℂ) := by
  have huC : ContDiffOn ℝ ∞ (fun w ↦ (u w : ℂ)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsol.1
  have hu2 : ContDiffAt ℝ 2 u z :=
    (hsol.1.contDiffAt (closedBall_mem_nhds_of_mem_ball hz)).of_le (by simp)
  have hlapC : Laplacian.laplacian (fun w ↦ (u w : ℂ)) z = (Laplacian.laplacian u z : ℂ) :=
    hu2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [show uZ u = dZ (fun w ↦ (u w : ℂ)) from funext (uZ_def u),
    (second_wirtinger_eq_quarter_laplacian huC hz).1, hlapC, hsol.laplacian_eq hz,
    Complex.ofReal_neg]
  ring

private lemma dZ_exp_neg_u_of_mem_ball {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZ (fun w ↦ (Real.exp (-u w) : ℂ)) z = -uZ u z * (Real.exp (-u z) : ℂ) := by
  have huC : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hu).contDiffAt
      (closedBall_mem_nhds_of_mem_ball hz)).differentiableAt (by simp)
  have heq : (fun w ↦ (Real.exp (-u w) : ℂ)) = fun w ↦ Complex.exp (-(u w : ℂ)) := by
    ext w; rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [heq, dZ_cexp_of_mem_ball hz huC.fun_neg, dZ_neg_of_mem_ball hz, ← uZ_def,
    Complex.ofReal_exp, Complex.ofReal_neg]; ring

private lemma dZBar_exp_neg_u_of_mem_ball {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZBar (fun w ↦ (Real.exp (-u w) : ℂ)) z = -uZBar u z * (Real.exp (-u z) : ℂ) := by
  have huC : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hu).contDiffAt
      (closedBall_mem_nhds_of_mem_ball hz)).differentiableAt (by simp)
  have heq : (fun w ↦ (Real.exp (-u w) : ℂ)) = fun w ↦ Complex.exp (-(u w : ℂ)) := by
    ext w; rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [heq, dZBar_cexp_of_mem_ball hz huC.fun_neg, dZBar_neg_of_mem_ball hz, ← uZBar_def,
    Complex.ofReal_exp, Complex.ofReal_neg]; ring

/-- Quadratic differential identity `p p_{z\bar z} - p_z p_{\bar z} = 1 / 4` on `ball 0 1` for
`p = e^{-u}` when `u` solves the Liouville-Robin problem. -/
theorem p_diff_identity {lam : ℝ} {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol lam u)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let pC : ℂ → ℂ := fun w ↦ (Real.exp (-u w) : ℂ)
    pC z * dZBar (dZ pC) z - dZ pC z * dZBar pC z = 1 / 4 := by
  intro pC
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have huC_cd : ContDiffOn ℝ ∞ (fun w ↦ (u w : ℂ)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsol.1
  have huZ_diff : DifferentiableAt ℝ (uZ u) z :=
    ((contDiffOn_dZ huC_cd).contDiffAt hnhds).differentiableAt (by simp)
  have hpC_diff : DifferentiableAt ℝ pC z :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiff_exp.comp_contDiffOn hsol.1.neg)).contDiffAt hnhds).differentiableAt (by simp)
  have hev : dZ pC =ᶠ[𝓝 z] fun w ↦ (-uZ u w) * pC w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact dZ_exp_neg_u_of_mem_ball hsol.1 hw
  have hdZBar_dZ : dZBar (dZ pC) z =
      (-uZ u z) * dZBar pC z + pC z * (-dZBar (uZ u) z) := by
    rw [dZBar_congr_of_mem_ball hz hev, dZBar_mul_of_mem_ball hz huZ_diff.fun_neg hpC_diff,
      dZBar_neg_of_mem_ball hz]
  rw [hdZBar_dZ, dZ_exp_neg_u_of_mem_ball hsol.1 hz, dZBar_exp_neg_u_of_mem_ball hsol.1 hz,
    u_zzbar_eq hsol hz]
  have hexp_cancel : (Real.exp (2 * u z) : ℂ) * pC z ^ 2 = 1 := by
    dsimp only [pC]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, sq, ← Real.exp_add, ← Real.exp_add]
    have hsum : 2 * u z + (-u z + -u z) = 0 := by ring
    rw [hsum, Real.exp_zero, Complex.ofReal_one]
  linear_combination (1 / 4 : ℂ) * hexp_cancel

/-- Linear complex second-order ODE `p_{zz} + ϕ p = 0` on `ball 0 1` for `p = e^{-u}` and
`ϕ = projPotential u` when `u` solves the Liouville-Robin problem. -/
theorem p_zz_add_projPotential_mul {lam : ℝ} {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol lam u)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let pC : ℂ → ℂ := fun w ↦ (Real.exp (-u w) : ℂ)
    dZ (dZ pC) z + projPotential u z * pC z = 0 := by
  intro pC
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have huC_cd : ContDiffOn ℝ ∞ (fun w ↦ (u w : ℂ)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsol.1
  have huZ_diff : DifferentiableAt ℝ (uZ u) z :=
    ((contDiffOn_dZ huC_cd).contDiffAt hnhds).differentiableAt (by simp)
  have hpC_diff : DifferentiableAt ℝ pC z :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiff_exp.comp_contDiffOn hsol.1.neg)).contDiffAt hnhds).differentiableAt (by simp)
  have hev : dZ pC =ᶠ[𝓝 z] fun w ↦ (-uZ u w) * pC w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact dZ_exp_neg_u_of_mem_ball hsol.1 hw
  rw [dZ_congr_of_mem_ball hz hev, dZ_mul_of_mem_ball hz huZ_diff.fun_neg hpC_diff,
    dZ_neg_of_mem_ball hz, dZ_exp_neg_u_of_mem_ball hsol.1 hz, projPotential_def, uZZ_def]
  ring

/-- The projective potential `ϕ = u_{zz} - u_z²` of a smooth Liouville-Robin solution belongs to
`A^∞(\mathbb{D})`. -/
theorem isAInfty_projPotential {lam : ℝ} {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol lam u) :
    IsAInfty (projPotential u) := by
  have huC_cd : ContDiffOn ℝ ∞ (fun w ↦ (u w : ℂ)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsol.1
  have huZ_cd : ContDiffOn ℝ ∞ (uZ u) (Metric.closedBall (0 : ℂ) 1) := contDiffOn_dZ huC_cd
  have huZZ_cd : ContDiffOn ℝ ∞ (uZZ u) (Metric.closedBall (0 : ℂ) 1) := contDiffOn_dZ huZ_cd
  have hphi_cd : ContDiffOn ℝ ∞ (projPotential u) (Metric.closedBall (0 : ℂ) 1) :=
    huZZ_cd.sub (huZ_cd.pow 2)
  refine ⟨?_, hphi_cd⟩
  intro z hz
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have hphi_diff : DifferentiableAt ℝ (projPotential u) z :=
    (hphi_cd.contDiffAt hnhds).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hphi_diff,
    ← dZBar_eq_conjWirtingerDeriv_of_mem_ball hz]
  have huZZ_diff : DifferentiableAt ℝ (uZZ u) z :=
    (huZZ_cd.contDiffAt hnhds).differentiableAt (by simp)
  have huZ_diff : DifferentiableAt ℝ (uZ u) z :=
    (huZ_cd.contDiffAt hnhds).differentiableAt (by simp)
  have huC_diff : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z :=
    (huC_cd.contDiffAt hnhds).differentiableAt (by simp)
  have hcomm : dZBar (uZZ u) z = dZ (dZBar (uZ u)) z := by
    have h2 := second_wirtinger_eq_quarter_laplacian huZ_cd hz
    rw [show uZZ u = dZ (uZ u) from funext (uZZ_def u), h2.1, h2.2]
  have hev : dZBar (uZ u) =ᶠ[𝓝 z]
      fun w ↦ -(1 / 4 : ℂ) * Complex.exp ((2 : ℂ) * (u w : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [u_zzbar_eq hsol hw, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hdZ_rhs : dZ (fun w ↦ -(1 / 4 : ℂ) * Complex.exp ((2 : ℂ) * (u w : ℂ))) z =
      -(1 / 2 : ℂ) * (Real.exp (2 * u z) : ℂ) * uZ u z := by
    have h2u : DifferentiableAt ℝ (fun w ↦ (2 : ℂ) * (u w : ℂ)) z :=
      (differentiableAt_const (2 : ℂ)).mul huC_diff
    rw [dZ_const_mul_of_mem_ball _ hz h2u.cexp, dZ_cexp_of_mem_ball hz h2u,
      dZ_const_mul_of_mem_ball _ hz huC_diff, ← uZ_def, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hdZBar_sq : dZBar (fun w ↦ uZ u w ^ 2) z =
      -(1 / 2 : ℂ) * (Real.exp (2 * u z) : ℂ) * uZ u z := by
    have hsq : (fun w ↦ uZ u w ^ 2) = fun w ↦ uZ u w * uZ u w := by
      ext w
      ring
    rw [hsq, dZBar_mul_of_mem_ball hz huZ_diff huZ_diff, u_zzbar_eq hsol hz]
    ring
  rw [show projPotential u = fun w ↦ uZZ u w - uZ u w ^ 2 from funext (projPotential_def u),
    dZBar_sub_of_mem_ball hz huZZ_diff (huZ_diff.fun_pow 2), hcomm,
    dZ_congr_of_mem_ball hz hev, hdZ_rhs, hdZBar_sq, sub_self]

end PIdentities

/-! ### 4. Radial bubble verification, nonexistence for `λ ≤ 0`, and root classification -/

section RadialClassification

/-- Every radial bubble `radialBubble R` is radially symmetric on the closed unit disk. -/
theorem isRadial_radialBubble (R : ℝ) : IsRadial (radialBubble R) := by
  intro z w _ _ hzw
  rw [radialBubble_def, radialBubble_def, hzw]

/-- For `R > 0` satisfying `radialParamEq lam R`, `radialBubble R` is a smooth solution of the
Liouville-Robin problem on the unit disk. -/
theorem isLiouvilleRobinSol_radialBubble {lam R : ℝ} (hR : 0 < R) (hparam : radialParamEq lam R) :
    IsLiouvilleRobinSol lam (radialBubble R) := by
  let q : ℂ → ℝ := fun z ↦ 1 + R ^ 2 * ‖z‖ ^ 2
  have hq_pos : ∀ z : ℂ, 0 < q z := fun z ↦ by positivity
  have hq_cd : ContDiff ℝ ∞ q :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hdiv_pos : ∀ z : ℂ, 0 < 2 * R / q z := fun z ↦ div_pos (by positivity) (hq_pos z)
  have hbubble_eq : radialBubble R = fun z ↦ Real.log (2 * R) - Real.log (q z) := by
    ext z
    exact Real.log_div (by positivity) (hq_pos z).ne'
  have hbubble_cd : ContDiff ℝ ∞ (radialBubble R) := by
    rw [hbubble_eq]
    exact contDiff_const.sub (hq_cd.log fun z ↦ (hq_pos z).ne')
  have hfderiv_q (z : ℂ) : HasFDerivAt q (toDual ℝ ℂ ((2 * R ^ 2) • z)) z := by
    have hnsq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (R ^ 2)
    have hadd := (hasFDerivAt_const (1 : ℝ) z).add hnsq
    convert hadd using 1
    ext v
    simp only [zero_add, smul_apply, toDual_apply_apply,
      innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring
  refine ⟨hbubble_cd.contDiffOn, ?_, ?_⟩
  · intro z _
    let F : ℝ → ℝ := fun t ↦ Real.log (2 * R) - Real.log t
    have hqz : 0 < q z := hq_pos z
    have hF_cd : ContDiffAt ℝ 2 F (q z) :=
      contDiffAt_const.sub (Real.contDiffAt_log.mpr hqz.ne')
    have hF_deriv1 : ∀ᶠ t in 𝓝 (q z), deriv F t = -t⁻¹ := by
      filter_upwards [Ioi_mem_nhds hqz] with t ht
      have hd : HasDerivAt F (0 - t⁻¹) t :=
        (hasDerivAt_const t (Real.log (2 * R))).sub (Real.hasDerivAt_log ht.ne')
      rw [hd.deriv, zero_sub]
    have hdF : deriv F (q z) = -(q z)⁻¹ := hF_deriv1.self_of_nhds
    have hddF : deriv (deriv F) (q z) = (q z)⁻¹ ^ 2 := by
      rw [Filter.EventuallyEq.deriv_eq hF_deriv1]
      have hd : HasDerivAt (fun s : ℝ ↦ -s⁻¹) (-(-(q z ^ 2)⁻¹)) (q z) :=
        (hasDerivAt_inv hqz.ne').neg
      rw [hd.deriv, neg_neg, inv_pow]
    have hgrad_q : ∇ q z = (2 * R ^ 2) • z :=
      (hasGradientAt_iff_hasFDerivAt.mpr (hfderiv_q z)).gradient
    have hlap_q : Laplacian.laplacian q z = 4 * R ^ 2 := by
      have hnsq2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
      have h1 : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (1 : ℝ)) z := contDiffAt_const
      have h2 : ContDiffAt ℝ 2 ((R ^ 2) • fun w : ℂ ↦ ‖w‖ ^ 2) z := hnsq2.const_smul (R ^ 2)
      have hfin : Module.finrank ℝ ℂ = 2 := by
        rw [Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis, Fintype.card_fin]
      change Laplacian.laplacian ((fun _ : ℂ ↦ (1 : ℝ)) + ((R ^ 2) • fun w : ℂ ↦ ‖w‖ ^ 2)) z = _
      rw [h1.laplacian_add h2, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add,
        InnerProductSpace.laplacian_smul (R ^ 2) hnsq2, TauCeti.laplacian_norm_sq, hfin]
      norm_num; ring
    have hexp2 : Real.exp (2 * radialBubble R z) = (2 * R / q z) ^ 2 := by
      rw [radialBubble_def, mul_comm, Real.exp_mul, Real.exp_log (hdiv_pos z), Real.rpow_two]
    rw [hexp2, hbubble_eq]
    change -(Laplacian.laplacian (F ∘ q) z) = (2 * R / q z) ^ 2
    rw [hF_cd.laplacian_comp (hq_cd.contDiffAt.of_le (by simp)), hdF, hddF, hgrad_q, hlap_q,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * R ^ 2)]
    have hq_ne : q z ≠ 0 := hqz.ne'
    dsimp only [q] at hq_ne ⊢
    field_simp [hq_ne]; ring
  · intro z hz
    have hnorm1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hqz : q z = 1 + R ^ 2 := by simp [q, hnorm1]
    have hq_pos' : 0 < 1 + R ^ 2 := by positivity
    have hfderiv_bubble : HasFDerivAt (radialBubble R)
        (0 - (q z)⁻¹ • toDual ℝ ℂ ((2 * R ^ 2) • z)) z := by
      rw [hbubble_eq]
      exact (hasFDerivAt_const (Real.log (2 * R)) z).sub ((hfderiv_q z).log (hq_pos z).ne')
    rw [radialDeriv_eq_fderiv_of_differentiableAt hfderiv_bubble.differentiableAt
      (Metric.sphere_subset_closedBall hz), hfderiv_bubble.fderiv]
    simp only [zero_sub, neg_apply, smul_apply, toDual_apply_apply, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm1, one_pow, smul_eq_mul, mul_one, hqz]
    rw [radialBubble_def, hnorm1, one_pow, mul_one,
      Real.exp_log (div_pos (by positivity) hq_pos')]
    have hparam' : (lam - 2) * R ^ 2 - 2 * R + lam = 0 := hparam
    have hq_ne : 1 + R ^ 2 ≠ 0 := hq_pos'.ne'
    field_simp [hq_ne]; linarith

private lemma polar_laplacian_identity {u : ℂ → ℝ} {r : ℝ} (θ : ℝ)
    (hu : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let e := fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))
    let z := (r : ℂ) * e θ
    (fderiv ℝ u z (e θ) + r * fderiv ℝ (fderiv ℝ u) z (e θ) (e θ)) +
        deriv (fun t : ℝ ↦ fderiv ℝ u ((r : ℂ) * e t) (Complex.I * e t)) θ =
      r * Laplacian.laplacian u z := by
  intro e z
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [z, e, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, norm_exp_I_mul_ofReal, mul_one]
    exact hr.2
  have hu2 : ContDiffAt ℝ 2 u z :=
    (hu.contDiffAt (closedBall_mem_nhds_of_mem_ball hz_ball)).of_le (by simp)
  have hsymm := hu2.isSymmSndFDerivAt (by simp)
  have hdf_at : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he_d : HasDerivAt e (Complex.I * e θ) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa [mul_one] using Complex.ofRealCLM.hasDerivAt (x := θ) |>.const_mul Complex.I
    simpa [e, mul_comm] using hlin.cexp
  have hn_d : HasDerivAt (fun t : ℝ ↦ Complex.I * e t) (-e θ) θ := by
    convert he_d.const_mul Complex.I using 1
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hγ_θ : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * e t) (r • (Complex.I * e θ)) θ := by
    convert he_d.const_mul (r : ℂ) using 1
  have hψ_d : deriv (fun t : ℝ ↦ fderiv ℝ u ((r : ℂ) * e t) (Complex.I * e t)) θ =
      r * fderiv ℝ (fderiv ℝ u) z (Complex.I * e θ) (Complex.I * e θ) -
        fderiv ℝ u z (e θ) := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u ((r : ℂ) * e t))
        (fderiv ℝ (fderiv ℝ u) z (r • (Complex.I * e θ))) θ :=
      hdf_at.hasFDerivAt.comp_hasDerivAt θ hγ_θ
    have hc := hcomp.clm_apply hn_d
    change HasDerivAt (fun t : ℝ ↦ fderiv ℝ u ((r : ℂ) * e t) (Complex.I * e t)) _ θ at hc
    rw [hc.deriv]
    simp only [map_smul, smul_apply, map_neg, smul_eq_mul, sub_eq_add_neg]
    rfl
  let H := fderiv ℝ (fderiv ℝ u) z
  have hsymmH : H 1 Complex.I = H Complex.I 1 := hsymm 1 Complex.I
  have he_decomp : e θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [e, mul_comm Complex.I, Complex.exp_mul_I, Complex.real_smul]
  have hn_decomp : Complex.I * e θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I := by
    rw [he_decomp, mul_add, Complex.real_smul, Complex.real_smul, Complex.real_smul,
      Complex.real_smul, Complex.ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * Complex.I_mul_I
  have htrace : H (e θ) (e θ) + H (Complex.I * e θ) (Complex.I * e θ) =
      H 1 1 + H Complex.I Complex.I := by
    rw [hn_decomp, he_decomp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymmH]
    linear_combination (H 1 1 + H Complex.I Complex.I) * Real.cos_sq_add_sin_sq θ
  have hlap_H : Laplacian.laplacian u z = H 1 1 + H Complex.I Complex.I := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdf_at]
    have hpart (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ u w v) z v = H v v := by
      rw [fderiv_clm_apply hdf_at (differentiableAt_const v)]; simp [H]
    rw [hpart 1, hpart Complex.I]
  rw [hψ_d, hlap_H, ← htrace]; ring

/-- Nonexistence of smooth solutions to the Liouville-Robin problem when `λ ≤ 0`. -/
theorem not_isLiouvilleRobinSol_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (u : ℂ → ℝ) :
    ¬ IsLiouvilleRobinSol lam u := by
  intro hsol
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  let γ : ℝ → ℝ → ℂ := fun r θ ↦ (r : ℂ) * e θ
  let duCB : ℂ → ℂ →L[ℝ] ℝ := fderivWithin ℝ u (Metric.closedBall (0 : ℂ) 1)
  let g : ℝ → ℝ → ℝ := fun r θ ↦ r * duCB (γ r θ) (e θ)
  let Φ : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g r θ
  have he_cd : ContDiff ℝ ∞ e :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hγ_cb : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, γ r θ ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro r hr θ
    simp only [γ, e, Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1, norm_exp_I_mul_ofReal, mul_one]
    exact hr.2
  have hγ_ball : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, γ r θ ∈ Metric.ball (0 : ℂ) 1 := by
    intro r hr θ
    simp only [γ, e, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, norm_exp_I_mul_ofReal, mul_one]
    exact hr.2
  have hduCB_cd : ContDiffOn ℝ ∞ duCB (Metric.closedBall (0 : ℂ) 1) :=
    hsol.1.fderivWithin uniqueDiffOn_closedBall_one (m := ∞) le_rfl
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let gSub : Set.Icc (0 : ℝ) 1 → ℝ → ℝ := fun x θ ↦ g x.1 θ
    have hgSub_cont : Continuous (Function.uncurry gSub) := by
      have hγ_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ γ p.1.1 p.2) :=
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (he_cd.continuous.comp continuous_snd)
      have hdu_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ duCB (γ p.1.1 p.2)) :=
        hduCB_cd.continuousOn.comp_continuous hγ_cont fun p ↦ hγ_cb p.1.1 p.1.2 p.2
      exact (continuous_subtype_val.comp continuous_fst).mul
        (hdu_cont.clm_apply (he_cd.continuous.comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgSub_cont
      0 (2 * Real.pi)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, g]
  have hΦ1_nonneg : 0 ≤ Φ 1 := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
    have hg1 : g 1 θ = Real.exp (u (e θ)) - lam := by
      have h1 : γ 1 θ = e θ := by simp [γ]
      have h2 : g 1 θ = radialDeriv u (e θ) := by simp [g, duCB, h1, radialDeriv_def]
      rw [h2, hsol.radialDeriv_eq (exp_I_mul_mem_sphere θ)]
    rw [hg1]
    linarith [Real.exp_pos (u (e θ))]
  let Φ' : ℝ → ℝ := fun r ↦
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (-r * Real.exp (2 * u (γ r θ)))
  have hΦ_deriv : ∀ r₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' r₀) r₀ := by
    intro r₀ hr₀
    let gOpen : ℝ → ℝ → ℝ := fun r θ ↦ r * fderiv ℝ u (γ r θ) (e θ)
    let g' : ℝ → ℝ → ℝ := fun r θ ↦
      fderiv ℝ u (γ r θ) (e θ) + r * fderiv ℝ (fderiv ℝ u) (γ r θ) (e θ) (e θ)
    let s : Set ℝ := Set.Icc (r₀ / 2) ((r₀ + 1) / 2)
    have hs_sub : s ⊆ Set.Ioo (0 : ℝ) 1 := fun r hr ↦ ⟨by linarith [hr.1, hr₀.1],
      by linarith [hr.2, hr₀.2]⟩
    have hs_nhds : s ∈ 𝓝 r₀ := Icc_mem_nhds (by linarith [hr₀.1]) (by linarith [hr₀.2])
    have hΦ_ev : Φ =ᶠ[𝓝 r₀] fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), gOpen r θ := by
      filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [g, gOpen, duCB]
      rw [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball (hγ_ball r hr θ))]
    have hgOpen_cont_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Continuous (gOpen r) := by
      intro r hr
      have hdu_c : Continuous (fun θ : ℝ ↦ fderiv ℝ u (γ r θ)) := by
        refine (hduCB_cd.continuousOn.comp_continuous
          (continuous_const.mul he_cd.continuous) fun θ ↦
            Metric.ball_subset_closedBall (hγ_ball r hr θ)).congr fun θ ↦ ?_
        exact fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball (hγ_ball r hr θ))
      exact continuous_const.mul (hdu_c.clm_apply he_cd.continuous)
    have hg'_cont : ContinuousOn (Function.uncurry g') (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
      intro p hp
      have hp_ball : γ p.1 p.2 ∈ Metric.ball (0 : ℂ) 1 := hγ_ball p.1 hp.1 p.2
      have hu_at : ContDiffAt ℝ ∞ u (γ p.1 p.2) :=
        hsol.1.contDiffAt (closedBall_mem_nhds_of_mem_ball hp_ball)
      have hγ_p : ContinuousAt (fun q : ℝ × ℝ ↦ γ q.1 q.2) p :=
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (he_cd.continuous.comp continuous_snd)).continuousAt
      have he_p : ContinuousAt (fun q : ℝ × ℝ ↦ e q.2) p :=
        (he_cd.continuous.comp continuous_snd).continuousAt
      have hdu_p : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ u (γ q.1 q.2)) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ γ q.1 q.2)
          ((hu_at.fderiv_right (m := ∞) le_rfl).continuousAt) hγ_p
      have hdd_p : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ u) (γ q.1 q.2)) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ γ q.1 q.2)
          (((hu_at.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl).continuousAt) hγ_p
      exact ((hdu_p.clm_apply he_p).add
        (continuousAt_fst.mul ((hdd_p.clm_apply he_p).clm_apply he_p))).continuousWithinAt
    have hK_sub : s ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ :=
      fun p hp ↦ ⟨hs_sub hp.1, trivial⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hg'_cont.mono hK_sub)
    have hg_diff : ∀ r ∈ s, ∀ θ : ℝ, HasDerivAt (fun t ↦ gOpen t θ) (g' r θ) r := by
      intro r hr θ
      have hu2 : ContDiffAt ℝ 2 u (γ r θ) :=
        (hsol.1.contDiffAt (closedBall_mem_nhds_of_mem_ball (hγ_ball r (hs_sub hr) θ))).of_le
          (by simp)
      have hdf_at : DifferentiableAt ℝ (fderiv ℝ u) (γ r θ) :=
        (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hγ_d : HasDerivAt (fun t : ℝ ↦ γ t θ) (e θ) r := by
        simpa [γ, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (e θ)
      have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (γ t θ))
          (fderiv ℝ (fderiv ℝ u) (γ r θ) (e θ)) r :=
        hdf_at.hasFDerivAt.comp_hasDerivAt r hγ_d
      have hslice_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (γ t θ) (e θ))
          (fderiv ℝ (fderiv ℝ u) (γ r θ) (e θ) (e θ)) r := by
        simpa using hcomp.clm_apply (hasDerivAt_const r (e θ))
      exact ((hasDerivAt_id r).fun_mul hslice_d).congr_deriv (by simp only [one_mul, id_eq]; rfl)
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ ↦ M) hs_nhds
      (by
        filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
        exact (hgOpen_cont_r r hr).aestronglyMeasurable)
      ((hgOpen_cont_r r₀ hr₀).intervalIntegrable 0 (2 * Real.pi))
      ((hg'_cont.comp_continuous (Continuous.prodMk_right r₀)
        fun θ ↦ ⟨hr₀, trivial⟩).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ hθ r hr ↦ by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        exact hM (r, θ) ⟨hr, hθ.1.le, hθ.2⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ r hr ↦ hg_diff r hr θ)
    let ψ : ℝ → ℝ := fun θ ↦ fderiv ℝ u (γ r₀ θ) (Complex.I * e θ)
    have hψ_cd : ContDiff ℝ ∞ ψ := by
      rw [contDiff_iff_contDiffAt]
      intro θ
      have hu_at : ContDiffAt ℝ ∞ u (γ r₀ θ) :=
        hsol.1.contDiffAt (closedBall_mem_nhds_of_mem_ball (hγ_ball r₀ hr₀ θ))
      exact ((hu_at.fderiv_right (m := ∞) le_rfl).comp θ
        (contDiff_const.mul he_cd).contDiffAt).clm_apply (contDiff_const.mul he_cd).contDiffAt
    have hψ_int_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv ψ θ = 0 := by
      have he_per : e (2 * Real.pi) = e 0 := by
        simp only [e, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring]
        exact Complex.exp_two_pi_mul_I
      rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hψ_cd.contDiffOn.of_le (by simp)) (by positivity)]
      simp [ψ, γ, he_per]
    have hint_ψ : IntervalIntegrable (deriv ψ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hψ_cd.continuous_deriv (by simp)).intervalIntegrable 0 (2 * Real.pi)
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g' r₀ θ = Φ' r₀ := by
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi), g' r₀ θ
          = (∫ θ in (0 : ℝ)..(2 * Real.pi), g' r₀ θ) +
              ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv ψ θ := by rw [hψ_int_zero, add_zero]
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (g' r₀ θ + deriv ψ θ) :=
            (intervalIntegral.integral_add hdom.1 hint_ψ).symm
        _ = Φ' r₀ := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            have hp := polar_laplacian_identity θ hsol.1 hr₀
            dsimp only [g', ψ, γ, e, Φ'] at hp ⊢
            rw [hp, hsol.laplacian_eq (hγ_ball r₀ hr₀ θ)]; ring
    exact (hint_eq ▸ hdom.2).congr_of_eventuallyEq hΦ_ev
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hΦ_cont hΦ_deriv
  have hΦ'c_neg : Φ' c < 0 := by
    have hexp_int_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (2 * u (γ c θ)) := by
      have hcont_int : Continuous (fun θ : ℝ ↦ Real.exp (2 * u (γ c θ))) := by
        have huc : Continuous (fun θ : ℝ ↦ u (γ c θ)) :=
          hsol.1.continuousOn.comp_continuous (continuous_const.mul he_cd.continuous) fun θ ↦
            Metric.ball_subset_closedBall (hγ_ball c hc θ)
        exact Real.continuous_exp.comp (continuous_const.mul huc)
      exact intervalIntegral.integral_pos (by positivity) hcont_int.continuousOn
        (fun θ _ ↦ (Real.exp_pos _).le) ⟨0, by simp [Real.pi_nonneg], Real.exp_pos _⟩
    have hpull : Φ' c = -c * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (2 * u (γ c θ)) := by
      simp only [Φ', intervalIntegral.integral_const_mul]
    rw [hpull]
    nlinarith [hc.1, hexp_int_pos]
  rw [hΦ0, sub_zero, sub_zero, div_one] at hc_eq
  linarith

/-! ### Algebraic positive-root classification for `(λ - 2) R² - 2 R + λ = 0` -/

private lemma complete_sq_radialParam (lam R : ℝ) :
    (lam - 2) * ((lam - 2) * R ^ 2 - 2 * R + lam) =
      ((lam - 2) * R - 1) ^ 2 - (1 + 2 * lam - lam ^ 2) := by
  ring

/-- For `0 < λ < 2`, the unique positive root of `radialParamEq lam R` is
`R = λ / (1 + √(1 + 2λ - λ²))`. -/
theorem radialParamEq_unique_of_lt_two {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2)
    {R : ℝ} (hR : 0 < R) :
    radialParamEq lam R ↔ R = lam / (1 + Real.sqrt (1 + 2 * lam - lam ^ 2)) := by
  set d : ℝ := 1 + 2 * lam - lam ^ 2
  set s : ℝ := Real.sqrt d
  have hd_gt_one : 1 < d := by
    have hprod : 0 < lam * (2 - lam) := mul_pos hlam0 (sub_pos.mpr hlam2)
    dsimp only [d]
    linarith
  have hs_sq : s ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs_gt_one : 1 < s := by nlinarith [Real.sqrt_nonneg d, hs_sq]
  have h1s_pos : 0 < 1 + s := by linarith
  have hlam2_ne : lam - 2 ≠ 0 := by linarith
  have hconj : (1 + s) * (s - 1) = (2 - lam) * lam := by
    calc (1 + s) * (s - 1) = s ^ 2 - 1 := by ring
      _ = d - 1 := by rw [hs_sq]
      _ = (2 - lam) * lam := by dsimp only [d]; ring
  rw [radialParamEq_iff]
  constructor
  · intro h
    have hsq : ((lam - 2) * R - 1) ^ 2 = s ^ 2 := by
      have h0 := complete_sq_radialParam lam R
      rw [h, mul_zero] at h0
      linarith [hs_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso
      nlinarith
    · rw [eq_div_iff h1s_pos.ne']
      have hR_lin : (2 - lam) * R = s - 1 := by linarith
      have h2lam_ne : 2 - lam ≠ 0 := by linarith
      apply mul_left_cancel₀ h2lam_ne
      calc (2 - lam) * (R * (1 + s)) = ((2 - lam) * R) * (1 + s) := by ring
        _ = (s - 1) * (1 + s) := by rw [hR_lin]
        _ = (2 - lam) * lam := by linarith [hconj]
  · rintro rfl
    have hR_lin : (lam - 2) * (lam / (1 + s)) - 1 = -s := by
      field_simp [h1s_pos.ne']
      linarith [hconj]
    have h0 := complete_sq_radialParam lam (lam / (1 + s))
    rw [hR_lin] at h0
    have hprod_zero : (lam - 2) * ((lam - 2) * (lam / (1 + s)) ^ 2 -
        2 * (lam / (1 + s)) + lam) = 0 := by
      linarith [hs_sq, h0]
    exact (mul_eq_zero.mp hprod_zero).resolve_left hlam2_ne

/-- At `λ = 2`, `radialParamEq 2 R` holds if and only if `R = 1`. -/
theorem radialParamEq_iff_of_eq_two {R : ℝ} :
    radialParamEq 2 R ↔ R = 1 := by
  rw [radialParamEq_iff]
  constructor <;> intro h <;> linarith

/-- For `2 < λ < 1 + √2`, `radialParamEq lam R` has exact roots
`R = (1 ± √(1 + 2λ - λ²)) / (λ - 2)`. -/
theorem radialParamEq_iff_of_two_lt_lt_one_add_sqrt_two {lam : ℝ}
    (hlam2 : 2 < lam) (hlam_ub : lam < 1 + Real.sqrt 2) {R : ℝ} :
    radialParamEq lam R ↔
      R = (1 + Real.sqrt (1 + 2 * lam - lam ^ 2)) / (lam - 2) ∨
        R = (1 - Real.sqrt (1 + 2 * lam - lam ^ 2)) / (lam - 2) := by
  set d : ℝ := 1 + 2 * lam - lam ^ 2
  set s : ℝ := Real.sqrt d
  have hd_pos : 0 < d := by
    have h2 : lam - 1 < Real.sqrt 2 := by linarith
    have hsq2 : (lam - 1) ^ 2 < 2 := by
      calc (lam - 1) ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith) h2
        _ = 2 := Real.sq_sqrt (by positivity)
    dsimp only [d]
    linarith
  have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hlam2_ne : lam - 2 ≠ 0 := by linarith
  rw [radialParamEq_iff]
  constructor
  · intro h
    have hsq : ((lam - 2) * R - 1) ^ 2 = s ^ 2 := by
      have h0 := complete_sq_radialParam lam R
      rw [h, mul_zero] at h0
      linarith [hs_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      rw [eq_div_iff hlam2_ne]
      linarith
    · right
      rw [eq_div_iff hlam2_ne]
      linarith
  · intro h
    have hsq : ((lam - 2) * R - 1) ^ 2 = d := by
      rcases h with rfl | rfl
      · have hlin : (lam - 2) * ((1 + s) / (lam - 2)) - 1 = s := by
          field_simp [hlam2_ne]
          ring
        rw [hlin, hs_sq]
      · have hlin : (lam - 2) * ((1 - s) / (lam - 2)) - 1 = -s := by
          field_simp [hlam2_ne]
          ring
        rw [hlin, neg_sq, hs_sq]
    have h0 := complete_sq_radialParam lam R
    have hprod_zero : (lam - 2) * ((lam - 2) * R ^ 2 - 2 * R + lam) = 0 := by
      linarith [h0, hsq]
    exact (mul_eq_zero.mp hprod_zero).resolve_left hlam2_ne

/-- For `2 < λ < 1 + √2`, both roots `(1 ± √(1 + 2λ - λ²)) / (λ - 2)` of `radialParamEq lam R`
are strictly positive and distinct. -/
theorem radialParamEq_pos_distinct_of_two_lt_lt_one_add_sqrt_two {lam : ℝ}
    (hlam2 : 2 < lam) (hlam_ub : lam < 1 + Real.sqrt 2) :
    let s := Real.sqrt (1 + 2 * lam - lam ^ 2)
    0 < (1 + s) / (lam - 2) ∧ 0 < (1 - s) / (lam - 2) ∧
      (1 + s) / (lam - 2) ≠ (1 - s) / (lam - 2) := by
  intro s
  have hd_pos : 0 < 1 + 2 * lam - lam ^ 2 := by
    have h2 : lam - 1 < Real.sqrt 2 := by linarith
    have hsq2 : (lam - 1) ^ 2 < 2 := by
      calc (lam - 1) ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith) h2
        _ = 2 := Real.sq_sqrt (by positivity)
    linarith
  have hd_lt_one : 1 + 2 * lam - lam ^ 2 < 1 := by
    have hprod : 0 < lam * (lam - 2) := by positivity
    linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = 1 + 2 * lam - lam ^ 2 := Real.sq_sqrt hd_pos.le
  have hs_lt_one : s < 1 := by nlinarith
  have hden_pos : 0 < lam - 2 := by linarith
  refine ⟨div_pos (by linarith) hden_pos, div_pos (by linarith) hden_pos, ?_⟩
  intro heq
  have h1 := (div_eq_div_iff hden_pos.ne' hden_pos.ne').mp heq
  nlinarith

/-- At the critical fold `λ = 1 + √2`, `radialParamEq (1 + √2) R` holds iff `R = 1 + √2`. -/
theorem radialParamEq_iff_of_eq_one_add_sqrt_two {R : ℝ} :
    radialParamEq (1 + Real.sqrt 2) R ↔ R = 1 + Real.sqrt 2 := by
  rw [radialParamEq_iff]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
  have hden_ne : 1 + Real.sqrt 2 - 2 ≠ 0 := by linarith
  have hdisc : 1 + 2 * (1 + Real.sqrt 2) - (1 + Real.sqrt 2) ^ 2 = 0 := by
    linear_combination -hsq2
  constructor
  · intro h
    have h0 := complete_sq_radialParam (1 + Real.sqrt 2) R
    rw [h, mul_zero, hdisc, sub_zero] at h0
    have hlin : (1 + Real.sqrt 2 - 2) * R - 1 = 0 := sq_eq_zero_iff.mp h0.symm
    apply mul_left_cancel₀ hden_ne
    linear_combination hlin - hsq2
  · rintro rfl
    linear_combination (Real.sqrt 2 + 1) * hsq2

/-- For `λ > 1 + √2`, `radialParamEq lam R` has no real root (and in particular no positive
root). -/
theorem not_radialParamEq_of_gt_one_add_sqrt_two {lam : ℝ}
    (hlam : 1 + Real.sqrt 2 < lam) (R : ℝ) :
    ¬ radialParamEq lam R := by
  rw [radialParamEq_iff]
  intro h
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hgt : 2 < (lam - 1) ^ 2 := by
    calc 2 = (Real.sqrt 2) ^ 2 := hsq2.symm
      _ < (lam - 1) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) (by linarith)
  have h0 := complete_sq_radialParam lam R
  rw [h, mul_zero] at h0
  nlinarith [sq_nonneg ((lam - 2) * R - 1)]

/-- For `0 < λ ≤ 2`, there exists a unique positive root `R > 0` of `radialParamEq lam R`. -/
theorem radialParamEq_unique_of_pos_le_two {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    ∃! R : ℝ, 0 < R ∧ radialParamEq lam R := by
  rcases hlam2.lt_or_eq with hlt | rfl
  · set R₀ : ℝ := lam / (1 + Real.sqrt (1 + 2 * lam - lam ^ 2))
    have hR₀_pos : 0 < R₀ := by
      refine div_pos hlam0 ?_
      linarith [Real.sqrt_nonneg (1 + 2 * lam - lam ^ 2)]
    refine ⟨R₀, ⟨hR₀_pos, (radialParamEq_unique_of_lt_two hlam0 hlt hR₀_pos).mpr rfl⟩, ?_⟩
    rintro R ⟨hR_pos, hR_eq⟩
    exact (radialParamEq_unique_of_lt_two hlam0 hlt hR_pos).mp hR_eq
  · refine ⟨1, ⟨zero_lt_one, radialParamEq_iff_of_eq_two.mpr rfl⟩, ?_⟩
    rintro R ⟨_, hR_eq⟩
    exact radialParamEq_iff_of_eq_two.mp hR_eq

end RadialClassification

end Papers.arxiv_2609_12847
