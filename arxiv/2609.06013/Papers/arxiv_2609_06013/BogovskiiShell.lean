module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Papers.arxiv_2609_06013.Defs
public import TauCeti.Analysis.Distribution.TestFunction.Integral

import PaperLib.Analysis.StokesOseenExterior.BogovskiiGlue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scale-Invariant Real Bogovskii Right-Inverse on Dyadic Spherical Shells

This module constructs a universal, scale-invariant real-valued Bogovskii divergence right-inverse
on the dyadic spherical shells $A_R = \{ x \in \mathbb{R}^3 : R / 2 < \|x\| < R \}$ ($R > 0$) with
simultaneous $L^2$ and $L^3$ gradient estimates.

Starting from an annular star-shaped cover on the unit shell $A_1$ and its glued complex-valued
Bogovskii operator `TauCeti.PDE.AnnularStarCover.bogovskiiAnnCl`, we extract the real part on
$A_1$, translate the Frobenius $W^{1,2}$ and $W^{1,3}$ `eLpNorm` estimates into operator-norm
$L^2$ and $L^3$ Bochner integral bounds, and rescale to arbitrary $A_R$ ($R > 0$) using
$g(y) = R\,h(R y)$ and $w(x) = u_1(R^{-1} x)$, where all factors of $R$ cancel in three spatial
dimensions.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.exists_real_bogovskii_annulusAR_one`: real Bogovskii right-inverse
  on the unit dyadic shell $A_1$ with simultaneous $L^2$ and $L^3$ gradient control.
* `Papers.arxiv_2609_06013.exists_real_bogovskii_annulusAR`: universal scale-invariant real
  Bogovskii right-inverse on $A_R$ ($R > 0$) with simultaneous $L^2$ and $L^3$ gradient bounds.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 3 (`\ref{section.proof.main.result}`, lines 544–546) and `Remark \ref{rem.4}`: pressure
    cutoff/Bogovskii step on dyadic spherical shells $A_R$ underlying the Caccioppoli estimate.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Support, Complex-to-Real Projection, and Operator-Norm Helpers -/

private lemma sphericalShell_half_one_eq :
    TauCeti.PDE.sphericalShell 3 (1 / 2 : ℝ) 1 = annulusAR 1 := by
  ext x
  simp [TauCeti.PDE.mem_sphericalShell, mem_annulusAR]

private lemma hasCompactSupport_of_tsupport_subset_annulusAR {E : Type*} [Zero E]
    {R : ℝ} {f : Vec3 → E} (hf : tsupport f ⊆ annulusAR R) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R)
    ((subset_tsupport f).trans (hf.trans
      ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)))

private lemma tsupport_comp_smul_subset {E : Type*} [Zero E] (c : ℝ) (f : Vec3 → E) :
    tsupport (fun x : Vec3 ↦ f (c • x)) ⊆ (fun x : Vec3 ↦ c • x) ⁻¹' tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_)
    ((isClosed_tsupport f).preimage (continuous_const_smul c))
  rw [Function.mem_support] at hx
  exact subset_tsupport f hx

private lemma tsupport_mul_comp_smul_subset (R : ℝ) (h : Vec3 → ℝ) :
    tsupport (fun y : Vec3 ↦ R * h (R • y)) ⊆ (fun y : Vec3 ↦ R • y) ⁻¹' tsupport h := by
  refine closure_minimal (fun y hy ↦ ?_)
    ((isClosed_tsupport h).preimage (continuous_const_smul R))
  rw [Function.mem_support] at hy
  exact subset_tsupport h fun h0 ↦ hy (by simp [h0])

private lemma tsupport_dilate_annulusAR {R : ℝ} (hR : 0 < R) {h : Vec3 → ℝ}
    (hh : tsupport h ⊆ annulusAR R) :
    tsupport (fun y : Vec3 ↦ R * h (R • y)) ⊆ annulusAR 1 := by
  intro y hy
  have hRy : R • y ∈ annulusAR R := hh (tsupport_mul_comp_smul_subset R h hy)
  rw [mem_annulusAR, norm_smul, Real.norm_of_nonneg hR.le] at hRy
  rw [mem_annulusAR]
  exact ⟨lt_of_mul_lt_mul_left (by linarith [hRy.1] : R * (1 / 2) < R * ‖y‖) hR.le,
    lt_of_mul_lt_mul_left (by linarith [hRy.2] : R * ‖y‖ < R * 1) hR.le⟩

private lemma tsupport_inv_dilate_annulusAR {R : ℝ} (hR : 0 < R) {E : Type*} [Zero E]
    {u : Vec3 → E} (hu : tsupport u ⊆ annulusAR 1) :
    tsupport (fun x : Vec3 ↦ u (R⁻¹ • x)) ⊆ annulusAR R := by
  intro x hx
  have hRx : R⁻¹ • x ∈ annulusAR 1 := hu (tsupport_comp_smul_subset R⁻¹ u hx)
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  rw [mem_annulusAR, norm_smul, Real.norm_of_nonneg hRinv.le] at hRx
  rw [mem_annulusAR]
  have h1 : R⁻¹ * (R / 2) < R⁻¹ * ‖x‖ := by
    rw [show R⁻¹ * (R / 2) = 1 / 2 by field_simp [hR.ne']]
    exact hRx.1
  have h2 : R⁻¹ * ‖x‖ < R⁻¹ * R := by
    rw [inv_mul_cancel₀ hR.ne']
    exact hRx.2
  exact ⟨lt_of_mul_lt_mul_left h1 hRinv.le, lt_of_mul_lt_mul_left h2 hRinv.le⟩

private lemma fderiv_coord_realPart {U : Vec3 → Vec3C}
    (hU : ContDiff ℝ ∞ U) (y : Vec3) (j k : Fin 3) :
    fderiv ℝ (fun z : Vec3 ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (U z i).re) y
        (EuclideanSpace.single k 1) j =
      (TauCeti.PDE.classicalGradVec3C U y (j, k)).re := by
  let u : Vec3 → Vec3 := fun z ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (U z i).re
  have hu_cd : ContDiff ℝ ∞ u := by
    have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : Vec3 ↦ (U z i).re) := fun i ↦
      Complex.reCLM.contDiff.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) i).contDiff.comp hU)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hcoord)
  have hproj : (fun z : Vec3 ↦ u z j) =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j) ∘ u := rfl
  have hcomp := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp y
    (hu_cd.differentiable (by simp) y).hasFDerivAt).fderiv
  have heq : fderiv ℝ (fun z : Vec3 ↦ (U z j).re) y (EuclideanSpace.single k 1) =
      fderiv ℝ u y (EuclideanSpace.single k 1) j := by
    have heqf : (fun z : Vec3 ↦ (U z j).re) = fun z : Vec3 ↦ u z j := rfl
    rw [heqf, hproj, hcomp]
    rfl
  rw [← heq]
  simp [TauCeti.PDE.classicalGradVec3C_apply, MeasureTheory.partialDerivReal_apply]

private lemma opNorm_fderiv_realPart_le {U : Vec3 → Vec3C}
    (hU : ContDiff ℝ ∞ U) (y : Vec3) :
    ‖fderiv ℝ (fun z : Vec3 ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (U z i).re) y‖ ≤
      ‖TauCeti.PDE.classicalGradVec3C U y‖ := by
  let u : Vec3 → Vec3 := fun z ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (U z i).re
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have hz_rep : z = ∑ k : Fin 3, (z k) • EuclideanSpace.single k (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z).symm
  have hcoord_sq : ∀ j : Fin 3, ‖(fderiv ℝ u y z) j‖ ^ 2 ≤
      (∑ k : Fin 3, ‖TauCeti.PDE.classicalGradVec3C U y (j, k)‖ ^ 2) *
        (∑ k : Fin 3, ‖z k‖ ^ 2) := by
    intro j
    have hj : (fderiv ℝ u y z) j =
        ∑ k : Fin 3, z k * (TauCeti.PDE.classicalGradVec3C U y (j, k)).re := by
      conv_lhs => rw [hz_rep, map_sum]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, fderiv_coord_realPart hU y j k]
    rw [hj, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun k ↦ (TauCeti.PDE.classicalGradVec3C U y (j, k)).re) (fun k ↦ z k)
    have hcs' : (∑ k : Fin 3, z k * (TauCeti.PDE.classicalGradVec3C U y (j, k)).re) ^ 2 ≤
        (∑ k : Fin 3, ((TauCeti.PDE.classicalGradVec3C U y (j, k)).re) ^ 2) *
          ∑ k : Fin 3, ‖z k‖ ^ 2 := by
      simpa only [mul_comm, Real.norm_eq_abs, sq_abs] using hcs
    refine hcs'.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hre_le : |(TauCeti.PDE.classicalGradVec3C U y (j, k)).re| ≤
        ‖TauCeti.PDE.classicalGradVec3C U y (j, k)‖ :=
      Complex.abs_re_le_norm _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre_le 2
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc ∑ j : Fin 3, ‖(fderiv ℝ u y z) j‖ ^ 2
      ≤ ∑ j : Fin 3,
          (∑ k : Fin 3, ‖TauCeti.PDE.classicalGradVec3C U y (j, k)‖ ^ 2) *
            (∑ k : Fin 3, ‖z k‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hcoord_sq j
    _ = (∑ j : Fin 3, ∑ k : Fin 3, ‖TauCeti.PDE.classicalGradVec3C U y (j, k)‖ ^ 2) *
          ∑ k : Fin 3, ‖z k‖ ^ 2 := by
        rw [Finset.sum_mul]

private lemma pointwiseDiv_realPart_eq {U : Vec3 → Vec3C}
    (hU : ContDiff ℝ ∞ U) (y : Vec3) :
    TauCeti.PDE.pointwiseDiv (fun z : Vec3 ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (U z i).re) y =
      (TauCeti.PDE.divOfGrad (TauCeti.PDE.classicalGradVec3C U y)).re := by
  let u : Vec3 → Vec3 := fun z ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (U z i).re
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    TauCeti.PDE.divOfGrad_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin 3) ℝ k = EuclideanSpace.single k (1 : ℝ) := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hb]
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial, one_mul]
  exact fderiv_coord_realPart hU y k k

private lemma integral_fderiv_pow_le_of_eLpNorm_le {p : ℕ} (hp : 1 < p) {C : ℝ} (hC : 0 < C)
    {u : Vec3 → Vec3} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    {U : Vec3 → Vec3C}
    (hU_test : IsSmoothCompactVec3TestOn (annulusAR 1) U)
    (hnorm : ∀ y : Vec3, ‖fderiv ℝ u y‖ ≤ ‖TauCeti.PDE.classicalGradVec3C U y‖)
    {g : Vec3 → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (heLp : eLpNorm (TauCeti.PDE.classicalGradVec3C U) (ENNReal.ofReal (p : ℝ)) volume ≤
      ENNReal.ofReal C *
        eLpNorm (fun y : Vec3 ↦ (g y : ℂ)) (ENNReal.ofReal (p : ℝ)) volume) :
    ∫ y, ‖fderiv ℝ u y‖ ^ p ≤ C ^ p * ∫ y, |g y| ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans hp)
  have hp_ne0 : ENNReal.ofReal (p : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hp_netop : ENNReal.ofReal (p : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGrad_mem : MemLp (TauCeti.PDE.classicalGradVec3C U) (ENNReal.ofReal (p : ℝ)) volume := by
    simpa only [Measure.restrict_univ] using
      (TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp hU_test (ENNReal.ofReal (p : ℝ))
        (U := Set.univ)).2.1
  have hgC_mem : MemLp (fun y : Vec3 ↦ (g y : ℂ)) (ENNReal.ofReal (p : ℝ)) volume :=
    (Complex.continuous_ofReal.comp hg_cont).memLp_of_hasCompactSupport
      (hg_cs.comp_left Complex.ofReal_zero)
  rw [hGrad_mem.eLpNorm_eq_integral_rpow_norm hp_ne0 hp_netop,
    hgC_mem.eLpNorm_eq_integral_rpow_norm hp_ne0 hp_netop,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.ofReal_mul hC.le] at heLp
  have hbase : (∫ y, ‖TauCeti.PDE.classicalGradVec3C U y‖ ^ (p : ℝ)) ^ (p : ℝ)⁻¹ ≤
      C * (∫ y, ‖(g y : ℂ)‖ ^ (p : ℝ)) ^ (p : ℝ)⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC.le (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))).mp heLp
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    hbase hp_pos.le
  rw [Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hp_pos.ne',
    Real.mul_rpow hC.le (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hp_pos.ne'] at hpow
  have hgrad_le : ∫ y, ‖TauCeti.PDE.classicalGradVec3C U y‖ ^ p ≤ C ^ p * ∫ y, |g y| ^ p := by
    simpa only [Real.rpow_natCast, Complex.norm_real, Real.norm_eq_abs] using hpow
  have hint_u : Integrable (fun y : Vec3 ↦ ‖fderiv ℝ u y‖ ^ p) volume :=
    (((hu_cd.continuous_fderiv (by simp)).norm.pow p).integrable_of_hasCompactSupport
      (((hu_cs.fderiv (𝕜 := ℝ)).norm).comp_left (zero_pow (by omega : p ≠ 0))))
  have hGrad_mem_nat : MemLp (TauCeti.PDE.classicalGradVec3C U) p volume := by
    simpa only [ENNReal.ofReal_natCast] using hGrad_mem
  have hint_grad : Integrable (fun y : Vec3 ↦ ‖TauCeti.PDE.classicalGradVec3C U y‖ ^ p) volume :=
    hGrad_mem_nat.integrable_norm_pow (by omega)
  have hint_le : ∫ y, ‖fderiv ℝ u y‖ ^ p ≤ ∫ y, ‖TauCeti.PDE.classicalGradVec3C U y‖ ^ p :=
    integral_mono hint_u hint_grad fun y ↦ pow_le_pow_left₀ (norm_nonneg _) (hnorm y) p
  exact hint_le.trans hgrad_le

/-! ### Unit-Shell Real Bogovskii Solver (`R = 1`) -/

/-- **Unit-shell real Bogovskii right-inverse on $A_1$.**
There exists a universal constant $C_1 > 0$ such that for every smooth scalar function
$g : \mathbb{R}^3 \to \mathbb{R}$ supported in $A_1$ with $\int_{\mathbb{R}^3} g(y)\,dy = 0$,
there exists $u \in \mathcal{D}(\mathbb{R}^3, \mathbb{R}^3)$ supported in $A_1$ with
$\mathrm{div}\,u = g$ pointwise, $\int \|Du\|^2 \le C_1 \int |g|^2$, and
$\int \|Du\|^3 \le C_1 \int |g|^3$. -/
theorem exists_real_bogovskii_annulusAR_one :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {g : Vec3 → ℝ}, ContDiff ℝ ∞ g →
        tsupport g ⊆ annulusAR 1 →
        ∫ y, g y = 0 →
        ∃ u : 𝓓((⊤ : Opens Vec3), Vec3),
          tsupport (u : Vec3 → Vec3) ⊆ annulusAR 1 ∧
          (∀ y : Vec3, TauCeti.PDE.pointwiseDiv (u : Vec3 → Vec3) y = g y) ∧
          ∫ y, ‖fderiv ℝ (u : Vec3 → Vec3) y‖ ^ 2 ≤ C₁ * ∫ y, |g y| ^ 2 ∧
          ∫ y, ‖fderiv ℝ (u : Vec3 → Vec3) y‖ ^ 3 ≤ C₁ * ∫ y, |g y| ^ 3 := by
  have hcov : Nonempty (TauCeti.PDE.AnnularStarCover (1 / 2 : ℝ) 1) :=
    TauCeti.PDE.exists_annularStarCover (by norm_num) (by norm_num)
  let d : TauCeti.PDE.AnnularStarCover (1 / 2 : ℝ) 1 := Classical.choice hcov
  obtain ⟨C₂, hC₂_pos, hC₂_bd⟩ :=
    d.exists_eLpNorm_bogovskiiAnnCl_W1_le (q := 2) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃_pos, hC₃_bd⟩ :=
    d.exists_eLpNorm_bogovskiiAnnCl_W1_le (q := 3) (by norm_num) (by norm_num)
  let C₁ : ℝ := max (C₂ ^ 2) (C₃ ^ 3)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (pow_pos hC₂_pos 2) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun {g} hg_cd hg_supp hg_int ↦ ?_⟩
  have hg_cs : HasCompactSupport g := hasCompactSupport_of_tsupport_subset_annulusAR hg_supp
  let gℂ : Vec3 → ℂ := fun y ↦ (g y : ℂ)
  have hgℂ_cd : ContDiff ℝ ∞ gℂ := Complex.ofRealCLM.contDiff.comp hg_cd
  have hgℂ_supp : tsupport gℂ ⊆ TauCeti.PDE.sphericalShell 3 (1 / 2 : ℝ) 1 := by
    rw [sphericalShell_half_one_eq]
    refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport g)).trans hg_supp
    rw [Function.mem_support] at hy
    exact subset_tsupport g fun h0 ↦ hy (by simp [gℂ, h0])
  have hgℂ_re : IsSmoothCompactSupportedOn (TauCeti.PDE.sphericalShell 3 (1 / 2 : ℝ) 1)
      (fun y ↦ (gℂ y).re) := by
    rw [sphericalShell_half_one_eq]
    exact ⟨hg_cs, hg_cd, hg_supp⟩
  have hgℂ_im : IsSmoothCompactSupportedOn (TauCeti.PDE.sphericalShell 3 (1 / 2 : ℝ) 1)
      (fun y ↦ (gℂ y).im) :=
    ⟨HasCompactSupport.zero, contDiff_const, by simp [gℂ]⟩
  have hgℂ_mean :
      TauCeti.PDE.IsZeroMeanOn (TauCeti.PDE.sphericalShell 3 (1 / 2 : ℝ) 1) gℂ := by
    have hgℂ_int : Integrable gℂ volume :=
      hgℂ_cd.continuous.integrable_of_hasCompactSupport (hg_cs.comp_left Complex.ofReal_zero)
    refine ⟨hgℂ_int.integrableOn, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hgℂ_supp hm)]
    change ∫ y : Vec3, (g y : ℂ) = 0
    rw [integral_complex_ofReal, hg_int, Complex.ofReal_zero]
  let U : Vec3 → Vec3C := d.bogovskiiAnnCl gℂ
  have hU_cd : ContDiff ℝ ∞ U := d.contDiff_bogovskiiAnnCl hgℂ_cd
  have hU_test : IsSmoothCompactVec3TestOn (annulusAR 1) U := by
    simpa only [sphericalShell_half_one_eq] using
      d.isSmoothCompactVec3TestOn_bogovskiiAnnCl hgℂ_re hgℂ_im
  let u_fun : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (U y j).re
  have hu_cd : ContDiff ℝ ∞ u_fun := by
    have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y : Vec3 ↦ (U y j).re) := fun j ↦
      (hU_test j).1.2.1
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hcoord)
  have hu_supp : tsupport u_fun ⊆ annulusAR 1 := by
    have hsub : Function.support u_fun ⊆ ⋃ j : Fin 3, tsupport (fun y : Vec3 ↦ (U y j).re) := by
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hnot
      apply hy
      ext j
      exact image_eq_zero_of_notMem_tsupport (f := fun z : Vec3 ↦ (U z j).re) fun hm ↦
        hnot (mem_iUnion.mpr ⟨j, hm⟩)
    exact (closure_minimal hsub (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)).trans
      (iUnion_subset fun j ↦ (hU_test j).1.2.2)
  have hu_cs : HasCompactSupport u_fun := hasCompactSupport_of_tsupport_subset_annulusAR hu_supp
  let u : 𝓓((⊤ : Opens Vec3), Vec3) := ⟨u_fun, hu_cd, hu_cs, fun _ _ ↦ trivial⟩
  refine ⟨u, hu_supp, fun y ↦ ?_, ?_, ?_⟩
  · change TauCeti.PDE.pointwiseDiv u_fun y = g y
    rw [pointwiseDiv_realPart_eq hU_cd y,
      d.divOfGrad_classicalGrad_bogovskiiAnnCl hgℂ_cd hgℂ_supp hgℂ_mean y]
    rfl
  · have h2 := integral_fderiv_pow_le_of_eLpNorm_le (p := 2) (by norm_num) hC₂_pos hu_cd hu_cs
      hU_test (opNorm_fderiv_realPart_le hU_cd) hg_cd.continuous hg_cs (by
        simpa only [show ((2 : ℕ) : ℝ) = 2 by norm_num] using (hC₂_bd gℂ hgℂ_cd).2)
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  · have h3 := integral_fderiv_pow_le_of_eLpNorm_le (p := 3) (by norm_num) hC₃_pos hu_cd hu_cs
      hU_test (opNorm_fderiv_realPart_le hU_cd) hg_cd.continuous hg_cs (by
        simpa only [show ((3 : ℕ) : ℝ) = 3 by norm_num] using (hC₃_bd gℂ hgℂ_cd).2)
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3))

/-! ### Dilation Scaling Helpers and Scale-Invariant Bogovskii Theorem on $A_R$ -/

private lemma fderiv_comp_inv_smul {R : ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u (R⁻¹ • x)) :
    fderiv ℝ (fun z : Vec3 ↦ u (R⁻¹ • z)) x = R⁻¹ • fderiv ℝ u (R⁻¹ • x) := by
  let L : Vec3 →L[ℝ] Vec3 := R⁻¹ • ContinuousLinearMap.id ℝ Vec3
  have hcomp : HasFDerivAt (fun z : Vec3 ↦ u (L z)) ((fderiv ℝ u (L x)).comp L) x :=
    hu.hasFDerivAt.comp x L.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ (fun z : Vec3 ↦ u (L z)) x) v = _
  rw [hcomp.fderiv]
  simp [L]

private lemma pointwiseDiv_comp_inv_smul {R : ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u (R⁻¹ • x)) :
    TauCeti.PDE.pointwiseDiv (fun z : Vec3 ↦ u (R⁻¹ • z)) x =
      R⁻¹ * TauCeti.PDE.pointwiseDiv u (R⁻¹ • x) := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    fderiv_comp_inv_smul hu]
  have hlin : ((R⁻¹ • fderiv ℝ u (R⁻¹ • x) : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
      R⁻¹ • ((fderiv ℝ u (R⁻¹ • x) : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) := rfl
  rw [hlin, map_smul, smul_eq_mul]

private lemma integral_dilate_pow_le {R C₁ : ℝ} (hR : 0 < R) (_hC₁ : 0 < C₁) (p : ℕ)
    {u : Vec3 → Vec3} {h : Vec3 → ℝ} (hu_diff : Differentiable ℝ u)
    (hbd : ∫ y, ‖fderiv ℝ u y‖ ^ p ≤ C₁ * ∫ y, |R * h (R • y)| ^ p) :
    ∫ x, ‖fderiv ℝ (fun z : Vec3 ↦ u (R⁻¹ • z)) x‖ ^ p ≤ C₁ * ∫ x, |h x| ^ p := by
  have hfin : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  have hL : ∫ x, ‖fderiv ℝ (fun z : Vec3 ↦ u (R⁻¹ • z)) x‖ ^ p =
      (R⁻¹) ^ p * R ^ 3 * ∫ y, ‖fderiv ℝ u y‖ ^ p := by
    have heq : (fun x : Vec3 ↦ ‖fderiv ℝ (fun z : Vec3 ↦ u (R⁻¹ • z)) x‖ ^ p) =
        fun x : Vec3 ↦ (R⁻¹) ^ p * ‖fderiv ℝ u (R⁻¹ • x)‖ ^ p := by
      ext x
      rw [fderiv_comp_inv_smul (hu_diff (R⁻¹ • x)), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow]
    rw [heq, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
        (fun y : Vec3 ↦ ‖fderiv ℝ u y‖ ^ p) hR.le,
      hfin, smul_eq_mul, mul_assoc]
  have hR_rhs : ∫ y, |R * h (R • y)| ^ p = R ^ p * (R ^ 3)⁻¹ * ∫ x, |h x| ^ p := by
    have heq : (fun y : Vec3 ↦ |R * h (R • y)| ^ p) =
        fun y : Vec3 ↦ R ^ p * |h (R • y)| ^ p := by
      ext y
      rw [abs_mul, abs_of_nonneg hR.le, mul_pow]
    rw [heq, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun x : Vec3 ↦ |h x| ^ p) R (hR := hR.le),
      hfin, smul_eq_mul, mul_assoc]
  rw [hL]
  have hcoeff : 0 ≤ (R⁻¹) ^ p * R ^ 3 := by positivity
  calc (R⁻¹) ^ p * R ^ 3 * ∫ y, ‖fderiv ℝ u y‖ ^ p
      ≤ (R⁻¹) ^ p * R ^ 3 * (C₁ * ∫ y, |R * h (R • y)| ^ p) :=
        mul_le_mul_of_nonneg_left hbd hcoeff
    _ = (R⁻¹) ^ p * R ^ 3 * (C₁ * (R ^ p * (R ^ 3)⁻¹ * ∫ x, |h x| ^ p)) := by rw [hR_rhs]
    _ = C₁ * (R⁻¹ * R) ^ p * (R ^ 3 * (R ^ 3)⁻¹) * ∫ x, |h x| ^ p := by
        rw [mul_pow]; ring
    _ = C₁ * ∫ x, |h x| ^ p := by
        rw [inv_mul_cancel₀ hR.ne', one_pow, mul_inv_cancel₀ (pow_ne_zero 3 hR.ne')]
        ring

/-- **Scale-invariant real Bogovskii right-inverse on dyadic shells $A_R$.**
There exists a universal constant $C_B > 0$ such that for every $R > 0$ and every smooth scalar
function $h : \mathbb{R}^3 \to \mathbb{R}$ supported in $A_R$ with zero total integral
$\int_{\mathbb{R}^3} h(x)\,dx = 0$, there exists a smooth compactly supported vector test field
$w \in \mathcal{D}(\mathbb{R}^3, \mathbb{R}^3)$ supported in $A_R$ satisfying
$\mathrm{div}\,w = h$ pointwise and the scale-invariant $L^2$ and $L^3$ gradient bounds
$\int \|D w\|^2 \le C_B \int |h|^2$ and $\int \|D w\|^3 \le C_B \int |h|^3$. -/
theorem exists_real_bogovskii_annulusAR :
    ∃ CB : ℝ, 0 < CB ∧
      ∀ {R : ℝ}, 0 < R →
      ∀ {h : Vec3 → ℝ}, ContDiff ℝ ∞ h →
        tsupport h ⊆ annulusAR R →
        ∫ x, h x = 0 →
        ∃ w : 𝓓((⊤ : Opens Vec3), Vec3),
          tsupport (w : Vec3 → Vec3) ⊆ annulusAR R ∧
          (∀ x : Vec3, TauCeti.PDE.pointwiseDiv (w : Vec3 → Vec3) x = h x) ∧
          ∫ x, ‖fderiv ℝ (w : Vec3 → Vec3) x‖ ^ 2 ≤ CB * ∫ x, |h x| ^ 2 ∧
          ∫ x, ‖fderiv ℝ (w : Vec3 → Vec3) x‖ ^ 3 ≤ CB * ∫ x, |h x| ^ 3 := by
  obtain ⟨C₁, hC₁_pos, hunit⟩ := exists_real_bogovskii_annulusAR_one
  refine ⟨C₁, hC₁_pos, fun {R} hR {h} hh_cd hh_supp hh_int ↦ ?_⟩
  let g : Vec3 → ℝ := fun y ↦ R * h (R • y)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_const.mul (hh_cd.comp (contDiff_id.const_smul R))
  have hg_supp : tsupport g ⊆ annulusAR 1 := tsupport_dilate_annulusAR hR hh_supp
  have hg_int : ∫ y, g y = 0 := by
    simp [g, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := volume) h R (hR := hR.le), hh_int]
  obtain ⟨u, hu_supp, hu_div, hu_L2, hu_L3⟩ := hunit hg_cd hg_supp hg_int
  let w_fun : Vec3 → Vec3 := fun x ↦ (u : Vec3 → Vec3) (R⁻¹ • x)
  have hw_cd : ContDiff ℝ ∞ w_fun := u.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hw_supp : tsupport w_fun ⊆ annulusAR R := tsupport_inv_dilate_annulusAR hR hu_supp
  have hw_cs : HasCompactSupport w_fun := hasCompactSupport_of_tsupport_subset_annulusAR hw_supp
  let w : 𝓓((⊤ : Opens Vec3), Vec3) := ⟨w_fun, hw_cd, hw_cs, fun _ _ ↦ trivial⟩
  have hu_diff : Differentiable ℝ (u : Vec3 → Vec3) := u.contDiff.differentiable (by simp)
  refine ⟨w, hw_supp, fun x ↦ ?_, ?_, ?_⟩
  · change TauCeti.PDE.pointwiseDiv w_fun x = h x
    rw [pointwiseDiv_comp_inv_smul (hu_diff (R⁻¹ • x)), hu_div (R⁻¹ • x)]
    simp [g, smul_smul, hR.ne']
  · exact integral_dilate_pow_le hR hC₁_pos 2 hu_diff hu_L2
  · exact integral_dilate_pow_le hR hC₁_pos 3 hu_diff hu_L3

end Papers.arxiv_2609_06013
