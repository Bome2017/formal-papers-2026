module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.TransportSettings
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Relaxed PINN Poisson Residual, Non-Coercivity (`Example 3.1`), and 1D Elliptic Regularity

Formalization of Section 3.4 Example 3.1 (`\label{ex:poisson-relaxed-loss}`, `analysis.tex:290–297`)
and the constructive 1D $H^2$ Dirichlet elliptic regularity verification (`analysis.tex:92`) of
`arXiv:2605.00308`:

* `unitDiskOpens`, `isBoundedLipschitzDomain_unitDisk`, `poissonRelaxedOp`,
  `residualLoss_poissonRelaxedOp`: the relaxed PINN Poisson operator from $W^{2,2}(B_1)$ into
  $\overline{Y} = L^2(B_1) \times L^2(\partial B_1, \sigma_\partial)$ and its squared integral
  residual loss matching `analysis.tex:294`.
* `poisson_relaxed_norm_not_coercive`: constructive proof via the harmonic polynomials
  $u_n(x, y) = \mathrm{Re}((x + i y)^n)$ ($n \ge 3$) on the open unit disk $B_1 \subset
  \mathbb{R}^2$ that $\|u\|_{H^2(B_1)}$ cannot be bounded by
  $\|\Delta u\|_{L^2(B_1)} + \|u|_{\partial B_1}\|_{L^2(\partial B_1)}$, and `poissonRelaxedOp γ`
  is not coercive for any $\gamma \in \mathbb{R}$.
* `unitIntervalOpens_ellipticRegularity`, `exists_isWellPosed_poissonH2Op_unitInterval`,
  `unitIntervalOpens_quadratic_solution`: constructive double-integration proof of Dirichlet $H^2$
  elliptic regularity and well-posedness of `poissonH2Op unitIntervalOpens γ` on $(-1, 1)$ under
  standard Lean axioms.

## Source correspondence

* `analysis.tex`, Section 2 (`line 92`, 1D $H^2$ elliptic
  regularity verification) and Section 3.4, Example 3.1 (`\label{ex:poisson-relaxed-loss}`,
  `lines 290–297`): `unitDiskOpens`, `poissonRelaxedOp`, `residualLoss_poissonRelaxedOp`,
  `poisson_relaxed_norm_not_coercive`, `unitIntervalOpens_ellipticRegularity`,
  `exists_isWellPosed_poissonH2Op_unitInterval`, `unitIntervalOpens_quadratic_solution`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2605_00308
open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The 2D open unit disk `B(0, 1) ⊂ ℝ²`. -/
def unitDiskOpens : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩

/-- Definitional unfolding of `unitDiskOpens`. -/
theorem unitDiskOpens_def : (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := rfl

/-- The 2D unit disk is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitDisk :
    IsBoundedLipschitzDomain (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  MeasureTheory.isBoundedLipschitzDomain_ball zero_lt_two 0 one_pos

/-- Relaxed PINN residual operator `W²'²(B₁) →L[ℝ] L²(B₁) × L²(∂B₁, σ_∂)`. -/
def poissonRelaxedOp (γ : ℝ) : Wkp volume unitDiskOpens 2 2 →L[ℝ]
    WithLp 2 (Lp ℝ 2 (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) ×
      Lp ℝ 2 (euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))) :=
  weightedProdResidualOp (-wkpWeakLaplacianL unitDiskOpens 2)
    ((frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk).comp
      (Wkp.firstOrderL 1)) γ

/-- Definitional unfolding of `poissonRelaxedOp`. -/
theorem poissonRelaxedOp_def (γ : ℝ) : poissonRelaxedOp γ =
    weightedProdResidualOp (-wkpWeakLaplacianL unitDiskOpens 2)
      ((frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk).comp
        (Wkp.firstOrderL 1)) γ := rfl

/-- Pointwise evaluation of `poissonRelaxedOp`. -/
@[grind =] theorem poissonRelaxedOp_apply (γ : ℝ) (v : Wkp volume unitDiskOpens 2 2) :
    poissonRelaxedOp γ v = WithLp.toLp 2 (-wkpWeakLaplacianL unitDiskOpens 2 v,
      Real.sqrt γ • frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk
        (Wkp.firstOrderL 1 v)) := rfl

/-- Exact relaxed PINN loss formula matching `analysis.tex` line 294 (`p = 2`). -/
theorem residualLoss_poissonRelaxedOp {γ : ℝ} (hγ : 0 ≤ γ)
    (fΩ : Lp ℝ 2 (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))))
    (g : Lp ℝ 2 (euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))))
    (v : Wkp volume unitDiskOpens 2 2) :
    residualLoss (poissonRelaxedOp γ) (WithLp.toLp 2 (fΩ, Real.sqrt γ • g)) 2 v =
      (∫ x in (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
        (wkpWeakLaplacian v x + fΩ x) ^ 2) +
      γ * ∫ x in frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
        (frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk
          (Wkp.firstOrderL 1 v) x - g x) ^ 2
        ∂euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S := (unitDiskOpens : Set E2)
  let τ := frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk
  have h := residualLoss_weightedProdResidualOp_pow_two_div (-wkpWeakLaplacianL unitDiskOpens 2)
    (τ.comp (Wkp.firstOrderL (mu := volume) (Omega := unitDiskOpens) (p := 2) 1)) hγ fΩ g
    zero_lt_two v
  rw [div_self two_ne_zero, Real.rpow_one, ← poissonRelaxedOp_def] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  have hfst : ‖(-wkpWeakLaplacianL unitDiskOpens 2) v - fΩ‖ ^ 2 =
      ∫ x in S, (wkpWeakLaplacian v x + fΩ x) ^ 2 := by
    rw [neg_apply, lp_sub_norm_sq_eq_integral (-(wkpWeakLaplacianL unitDiskOpens 2 v)) fΩ
      (f := fun x ↦ -wkpWeakLaplacian v x) (by
        filter_upwards [Lp.coeFn_neg (wkpWeakLaplacianL unitDiskOpens 2 v)] with x hx
        rw [hx, Pi.neg_apply, wkpWeakLaplacianL_apply])]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hsnd : ‖τ (Wkp.firstOrderL 1 v) - g‖ ^ 2 =
      ∫ x in frontier S, (τ (Wkp.firstOrderL 1 v) x - g x) ^ 2 ∂euclideanSurfaceMeasure S := by
    rw [lp_sub_norm_sq_eq_integral (τ (Wkp.firstOrderL 1 v)) g (f := τ (Wkp.firstOrderL 1 v))
      EventuallyEq.rfl]
    exact congrArg (fun μ ↦ ∫ x, (τ (Wkp.firstOrderL 1 v) x - g x) ^ 2 ∂μ)
      (restrict_frontier_euclideanSurfaceMeasure S).symm
  exact h.trans (congrArg₂ (· + ·) hfst (congrArg (γ * ·) hsnd))

private def fin2ToComplex : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩; invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl; map_add' _ _ := Complex.ext (by simp) (by simp)
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq]

private def mulℂL (c : ℂ) : ℂ →L[ℝ] ℂ where
  toFun z := c * z; map_add' := mul_add c
  map_smul' _ _ := by simp only [Complex.real_smul, RingHom.id_apply]; ring

private lemma hasFDerivAt_pow_real (n : ℕ) (z : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ y ^ n) (mulℂL ((n : ℂ) * z ^ (n - 1))) z :=
  ((hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (by ext v; simp [mulℂL, mul_comm])

private def harmPoly (n : ℕ) (x : E2) : ℝ := ((fin2ToComplex x) ^ n).re

private lemma contDiff_harmPoly (n : ℕ) : ContDiff ℝ ⊤ (harmPoly n) :=
  Complex.reCLM.contDiff.comp ((contDiff_id.pow n).comp
    fin2ToComplex.toContinuousLinearMap.contDiff)

private lemma fderiv_harmPoly_complex (n : ℕ) (z v : ℂ) :
    fderiv ℝ (fun y : ℂ ↦ (y ^ n).re) z v = ((n : ℂ) * z ^ (n - 1) * v).re := by
  rw [show (fun y : ℂ ↦ (y ^ n).re) = Complex.reCLM ∘ fun y ↦ y ^ n from rfl,
    (Complex.reCLM.hasFDerivAt.comp z (hasFDerivAt_pow_real n z)).fderiv]; simp [mulℂL, mul_assoc]

private lemma fderiv2_harmPoly_complex {n : ℕ} (hn : 2 ≤ n) (z v w : ℂ) :
    fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun u : ℂ ↦ (u ^ n).re) y v) z w =
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * v * w).re := by
  have heq : (fun y : ℂ ↦ fderiv ℝ (fun u : ℂ ↦ (u ^ n).re) y v) =
      Complex.reCLM ∘ fun y : ℂ ↦ (n : ℂ) * y ^ (n - 1) * v :=
    funext fun y ↦ fderiv_harmPoly_complex n y v
  let L : ℂ →L[ℝ] ℂ := mulℂL ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * v)
  have hpow : HasFDerivAt (fun y : ℂ ↦ (n : ℂ) * y ^ (n - 1) * v) L z := by
    refine (((((hasDerivAt_pow (n - 1) z).const_mul (n : ℂ)).mul_const
      v).hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
    ext u; simp only [L, mulℂL, show n - 1 - 1 = n - 2 by omega, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  rw [heq, (Complex.reCLM.hasFDerivAt.comp z hpow).fderiv]; simp [L, mulℂL]

private lemma laplacian_harmPoly_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : E2) : Δ (harmPoly n) x = 0 := by
  let g : ℂ → ℝ := fun z ↦ (z ^ n).re; have hg_cd : ContDiff ℝ ⊤ g :=
    Complex.reCLM.contDiff.comp (contDiff_id.pow n)
  rw [show harmPoly n = g ∘ fin2ToComplex from rfl, laplacian_comp_linearIsometryEquiv_right
    fin2ToComplex, Function.comp_apply,
    laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hg_cd.fderiv_right (by simp)).differentiable one_ne_zero (fin2ToComplex x)),
    fderiv2_harmPoly_complex hn (fin2ToComplex x) 1 1,
    fderiv2_harmPoly_complex hn (fin2ToComplex x) Complex.I Complex.I]
  have hI : (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (fin2ToComplex x) ^ (n - 2) * Complex.I * Complex.I =
      -((n : ℂ) * ((n - 1 : ℕ) : ℂ) * (fin2ToComplex x) ^ (n - 2)) := by
    rw [mul_assoc _ Complex.I, Complex.I_mul_I, mul_neg_one]
  rw [mul_one, mul_one, hI, Complex.neg_re, add_neg_cancel]

private lemma norm_iteratedFDeriv_two_harmPoly_lower {n : ℕ} (hn : 2 ≤ n) (x : E2) :
    (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ‖x‖ ^ (2 * (n - 2)) ≤
      2 * ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := by
  let g : ℂ → ℝ := fun z ↦ (z ^ n).re; let L := fin2ToComplex.toContinuousLinearMap
  let e₀ := fin2ToComplex.symm 1; let e₁ := fin2ToComplex.symm Complex.I
  have he₀ : ‖e₀‖ = 1 := (fin2ToComplex.symm.norm_map 1).trans norm_one
  have he₁ : ‖e₁‖ = 1 := (fin2ToComplex.symm.norm_map _).trans Complex.norm_I
  have hg_cd : ContDiff ℝ ⊤ g := Complex.reCLM.contDiff.comp (contDiff_id.pow n)
  have hiter : iteratedFDeriv ℝ 2 (harmPoly n) x = (iteratedFDeriv ℝ 2 g (L
    x)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right (hg_cd.of_le (by simp)) x le_rfl
  have heval : ∀ u v, iteratedFDeriv ℝ 2 (harmPoly n) x ![u, v] =
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ g y (L v)) (L x) (L u) := fun u v ↦ by
    rw [hiter, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply,
      fderiv_clm_apply ((hg_cd.fderiv_right (by simp)).differentiable one_ne_zero (L x))
        (differentiableAt_const (L v))]; simp
  let W : ℂ := (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (fin2ToComplex x) ^ (n - 2)
  have h00 : iteratedFDeriv ℝ 2 (harmPoly n) x ![e₀, e₀] = W.re := (heval e₀ e₀).trans <|
    by dsimp [L]; rw [fin2ToComplex.apply_symm_apply 1, fderiv2_harmPoly_complex hn]; simp [W]
  have h10 : iteratedFDeriv ℝ 2 (harmPoly n) x ![e₁, e₀] = -W.im := by
    rw [heval e₁ e₀]; dsimp [L]; rw [fin2ToComplex.apply_symm_apply 1,
      fin2ToComplex.apply_symm_apply Complex.I, fderiv2_harmPoly_complex hn]; simp [W]
  have hle0 : W.re ^ 2 ≤ ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := by
    rw [← h00]; have h := (iteratedFDeriv ℝ 2 (harmPoly n) x).le_opNorm ![e₀, e₀]
    rw [show ∏ i : Fin 2, ‖![e₀, e₀] i‖ = 1 by simp [Fin.prod_univ_two, he₀], mul_one,
      Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hle1 : W.im ^ 2 ≤ ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := by
    have h := (iteratedFDeriv ℝ 2 (harmPoly n) x).le_opNorm ![e₁, e₀]
    rw [show ∏ i : Fin 2, ‖![e₁, e₀] i‖ = 1 by simp [Fin.prod_univ_two, he₀, he₁],
      mul_one, h10, norm_neg, Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hW_sq : W.re ^ 2 + W.im ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ‖x‖ ^ (2 * (n - 2)) := by
    have hW_norm : ‖W‖ = (n : ℝ) * ((n : ℝ) - 1) * ‖x‖ ^ (n - 2) := by
      simp only [W, norm_mul, norm_pow, Complex.norm_natCast, fin2ToComplex.norm_map]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [show W.re ^ 2 + W.im ^ 2 = ‖W‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq],
      hW_norm, mul_pow, mul_pow, ← pow_mul, mul_comm (n - 2) 2]
  linarith

private lemma bernoulli_one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by simp
  | m + 1 => by
      have hrem : 1 - ((m + 1 : ℕ) : ℝ) * t ≤ (1 - (m : ℝ) * t) * (1 - t) := by
        push_cast; nlinarith [sq_nonneg t, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg t)]
      exact hrem.trans ((mul_le_mul_of_nonneg_right (bernoulli_one_sub_mul_le_pow ht0 ht1 m)
        (sub_nonneg.mpr ht1)).trans_eq (pow_succ _ _).symm)

private lemma volume_rect_fin2 (a b c d : ℝ) : volume {x : E2 | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} =
    ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  let Φ : E2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving Φ volume volume := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : Φ ⁻¹' (Icc a b ×ˢ Icc c d) = {x : E2 | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} := by
    ext x; simp only [Φ, mem_preimage, mem_prod, mem_Icc, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.toLp_symm_apply, Fin.isValue,
      mem_ofPred_eq]
  rw [← hpre, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

private lemma harmPoly_integral_lower (n : ℕ) (hn : 3 ≤ n) :
    (((n : ℝ) - 1) / Real.sqrt 128) ^ 2 ≤
      ∫ x in (unitDiskOpens : Set E2), ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := by
  let S := (unitDiskOpens : Set E2); have hn2 : 2 ≤ n := by omega
  let a : ℝ := 1 - 1 / (4 * (n : ℝ)); let b : ℝ := 1 - 1 / (8 * (n : ℝ))
  let c : ℝ := -(1 / (8 * (n : ℝ))); let d : ℝ := 1 / (8 * (n : ℝ))
  let B : Set E2 := {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}; have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; have hab : a ≤ b := by
    dsimp [a, b]; gcongr; linarith
  have ha_pos : 0 < a := by dsimp [a]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith [show (0 : ℝ) ≤ 1 / (8 * n) by positivity]
  have hB_sub : B ⊆ S := by
    rintro x ⟨hx0, hx1⟩; dsimp only [S]; rw [unitDiskOpens_def, mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, one_pow]
    have hx0_le := pow_le_pow_left₀ (ha_pos.le.trans hx0.1) hx0.2 2
    have hx1_le : (x 1) ^ 2 ≤ d ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx1) 2
    have hsq : b ^ 2 + d ^ 2 = 1 - (8 * (n : ℝ) - 1) / (32 * (n : ℝ) ^ 2) := by
      dsimp [b, d]; field_simp; ring
    linarith [show 0 < (8 * (n : ℝ) - 1) / (32 * (n : ℝ) ^ 2) by apply div_pos <;> nlinarith]
  have hB_meas : MeasurableSet B :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Icc).inter
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurableSet_Icc)
  have hint_2 : IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2) S :=
    (((contDiff_harmPoly n).continuous_iteratedFDeriv (by simp)).norm.pow
      2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
      (ball_subset_closedBall : ball (0 : E2) 1 ⊆ closedBall 0 1)
  have hpt : ∀ x ∈ B, ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 / 4 ≤
      ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := by
    rintro x ⟨hx0, _⟩
    have hx_sq : 1 - 1 / (2 * (n : ℝ)) ≤ ‖x‖ ^ 2 := by
      have h1 : (1 - 1 / (4 * (n : ℝ))) ^ 2 = 1 - 1 / (2 * (n : ℝ)) + (1 / (4 * (n : ℝ))) ^ 2 := by
        ring
      have hx0_sq : a ^ 2 ≤ (x 0) ^ 2 := pow_le_pow_left₀ ha_pos.le hx0.1 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖x 1‖, sq_nonneg (1 / (4 * (n : ℝ)))]
    have hpow_ge : (1 / 2 : ℝ) ≤ ‖x‖ ^ (2 * (n - 2)) := by
      have ht0 : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
      have ht1 : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hpow1 := pow_le_pow_left₀ (sub_nonneg.mpr ht1) hx_sq (n - 2); rw [← pow_mul] at hpow1
      linarith [bernoulli_one_sub_mul_le_pow ht0 ht1 (n - 2), mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le n 2) : ((n - 2 : ℕ) : ℝ) ≤ n) ht0,
        (by field_simp : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2)]
    linarith [norm_iteratedFDeriv_two_harmPoly_lower hn2 x,
      mul_le_mul_of_nonneg_left hpow_ge (by positivity : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)]
  have hB_fin : volume B < ⊤ := (volume_rect_fin2 a b c d).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hvol_B : (volume B).toReal = 1 / (32 * (n : ℝ) ^ 2) := by
    have hba : b - a = 1 / (8 * (n : ℝ)) := by dsimp [a, b]; field_simp [hn0]; ring
    have hdc : d - c = 1 / (4 * (n : ℝ)) := by dsimp [c, d]; field_simp [hn0]; ring
    rw [volume_rect_fin2 a b c d, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), hba, hdc]; ring
  have hconst_val : ∫ _ in B, ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 / 4 = ((n : ℝ) - 1) ^ 2 / 128 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_B]; field_simp [hn0]; ring
  calc (((n : ℝ) - 1) / Real.sqrt 128) ^ 2
    _ = ((n : ℝ) - 1) ^ 2 / 128 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    _ = ∫ _ in B, ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 / 4 := hconst_val.symm
    _ ≤ ∫ x in B, ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := setIntegral_mono_on (integrableOn_const
      hB_fin.ne) (hint_2.mono_set hB_sub) hB_meas hpt
    _ ≤ ∫ x in S, ‖iteratedFDeriv ℝ 2 (harmPoly n) x‖ ^ 2 := setIntegral_mono_set hint_2 (ae_of_all
      _ fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset

private lemma harmPoly_norm_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    let σ := euclideanSurfaceMeasure (unitDiskOpens : Set E2)
    ∃ u : Wkp volume unitDiskOpens 2 2, wkpWeakLaplacian u = 0 ∧
      ‖frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk
        (Wkp.firstOrderL 1 u)‖ ≤ Real.sqrt (σ Set.univ).toReal ∧
      ((n : ℝ) - 1) / Real.sqrt 128 ≤ ‖u‖ := by
  intro σ; have hn2 : 2 ≤ n := by omega
  let τ := frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk
  have hcd_univ : ContDiffOn ℝ 2 (harmPoly n) univ :=
    (contDiff_harmPoly n).contDiffOn.of_le (by simp)
  have hcd : ContDiffOn ℝ 2 (harmPoly n) (unitDiskOpens : Set E2) := hcd_univ.mono (subset_univ _)
  have hu_ex := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitDiskOpens) (p := 2) 2 isOpen_univ hcd_univ (isCompact_closedBall 0 1)
    (ball_subset_closedBall : ball (0 : E2) 1 ⊆ closedBall 0 1) (subset_univ _)
  rcases hu_ex with ⟨u, hu_ae⟩; have hlap0 : wkpWeakLaplacian u = 0 := Lp.ext <| by
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn u hcd hu_ae,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitDiskOpens : Set E2))] with x hx1 hx0
    rw [hx1, laplacian_harmPoly_eq_zero hn2 x, hx0, Pi.zero_apply]
  have htr_le : ‖τ (Wkp.firstOrderL 1 u)‖ ≤ Real.sqrt (σ Set.univ).toReal := by
    have hu1_ae : W1p.value (Wkp.firstOrderL (mu := volume) (Omega := unitDiskOpens) (p := 2) 1 u)
        =ᵐ[volume.restrict (unitDiskOpens : Set _)] harmPoly n :=
      Wkp.firstOrderL_apply 1 u ▸ (Wkp.value_firstOrder 1 u).symm ▸ hu_ae
    have htr_ae := frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
      isBoundedLipschitzDomain_unitDisk (contDiff_harmPoly n).continuous.continuousOn hu1_ae
    have hsurf_fin : IsFiniteMeasure σ :=
      isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain
        isBoundedLipschitzDomain_unitDisk; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [← Lp.integral_norm_sq_eq_norm_sq, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hle_int : ∫ x, ‖τ (Wkp.firstOrderL 1 u) x‖ ^ 2 ∂σ ≤ ∫ _ : E2, (1 : ℝ) ∂σ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const (1 : ℝ)) ?_
      filter_upwards [htr_ae, ae_mem_frontier_euclideanSurfaceMeasure unitDiskOpens]
        with x hx1 hxfr
      rw [unitDiskOpens_def, frontier_ball (0 : E2) one_ne_zero, mem_sphere_zero_iff_norm] at hxfr
      rw [hx1, Real.norm_eq_abs, sq_abs]
      have hpoly : |harmPoly n x| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (by
        rw [norm_pow, fin2ToComplex.norm_map, hxfr, one_pow])
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hpoly 2
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def] using hle_int
  have hnorm_u : ((n : ℝ) - 1) / Real.sqrt 128 ≤ ‖u‖ := by
    have hlp_le := Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 u hcd hu_ae 2 le_rfl
    have hmem_2 := Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 u hcd hu_ae 2 le_rfl
    refine le_trans ?_ hlp_le; refine le_of_sq_le_sq ?_ lpNorm_nonneg
    rw [show lpNorm (iteratedFDeriv ℝ 2 (harmPoly n)) 2 (volume.restrict (unitDiskOpens : Set E2)) =
        ‖hmem_2.toLp (iteratedFDeriv ℝ 2 (harmPoly n))‖ by rw [Lp.norm_toLp]; rfl,
      hmem_2.norm_toLp_sq]; exact harmPoly_integral_lower n hn
  exact ⟨u, hlap0, htr_le, hnorm_u⟩

private lemma harmPoly_contradiction {K : ℝ}
    (hK : ∀ n : ℕ, 3 ≤ n → ((n : ℝ) - 1) / Real.sqrt 128 ≤ K) : False := by
  rcases exists_nat_gt (K * Real.sqrt 128 + 1) with ⟨N, hN⟩
  linarith [(div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 128))).mp
    (hK (max N 3) (le_max_right N 3)), (Nat.cast_le.mpr (le_max_left N 3) : (N : ℝ) ≤ max N 3)]

private lemma norm_pair_le_snd_of_fst_eq_zero {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁]
    [NormedAddCommGroup Y₂] {a : Y₁} {b : Y₂} (ha : a = 0) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖b‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [ha]) (norm_nonneg b)

/-- Counterexample on the 2D unit disk `B(0, 1)`:
`‖Δ_w u‖_{L²} + ‖u|_{∂Ω}‖_{L²(∂Ω)}` and `poissonRelaxedOp γ` fail to control `‖u‖_{H²(Ω)}`. -/
theorem poisson_relaxed_norm_not_coercive :
    (¬ ∃ C : ℝ, ∀ u : Wkp volume unitDiskOpens 2 2,
      ‖u‖ ≤ C * (‖wkpWeakLaplacian u‖ +
        ‖frontierTraceEuclidL zero_lt_two isBoundedLipschitzDomain_unitDisk
          (Wkp.firstOrderL 1 u)‖)) ∧
    (∀ γ : ℝ, ¬ ∃ α : ℝ, 0 < α ∧ ∀ u : Wkp volume unitDiskOpens 2 2,
      α * ‖u‖ ≤ ‖poissonRelaxedOp γ u‖) := by
  let M₀ : ℝ := Real.sqrt ((euclideanSurfaceMeasure (unitDiskOpens : Set E2)) Set.univ).toReal
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩; refine harmPoly_contradiction (K := max C 0 * M₀) fun n hn ↦ ?_
    rcases harmPoly_norm_lower_bound n hn with ⟨u, hlap, htr, hu⟩
    have huC := hC u; rw [hlap, norm_zero, zero_add] at huC
    exact hu.trans (huC.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left htr (le_max_right C 0))))
  · rintro γ ⟨α, hα, hcoer⟩
    refine harmPoly_contradiction (K := (|Real.sqrt γ| * M₀) / α) fun n hn ↦ ?_
    rcases harmPoly_norm_lower_bound n hn with ⟨u, hlap, htr, hu⟩
    have hfst0 : -(wkpWeakLaplacianL unitDiskOpens 2 u) = 0 := by
      rw [wkpWeakLaplacianL_apply, hlap, neg_zero]
    have hnorm_op : ‖poissonRelaxedOp γ u‖ ≤ |Real.sqrt γ| * M₀ := ((congrArg norm
      (poissonRelaxedOp_apply γ u)).trans_le (norm_pair_le_snd_of_fst_eq_zero hfst0)).trans
        (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left htr (abs_nonneg _))
    exact hu.trans ((le_div_iff₀' hα).mpr ((hcoer u).trans hnorm_op))

section Poisson1DRegularity
private lemma inner_realToFin1LIE_left (t : ℝ) (v : E1) : ⟪realToFin1LIE t, v⟫_ℝ = t * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

private lemma realToFin1LIE_preimage_unitInterval :
    realToFin1LIE ⁻¹' (unitIntervalOpens : Set E1) = Ioo (-1 : ℝ) 1 := by
  ext t
  rw [mem_preimage, unitIntervalOpens_def, mem_ball_zero_iff, realToFin1LIE.norm_map,
    Real.norm_eq_abs, abs_lt]
  rfl

private lemma realToFin1LIE_symm_mapsTo_unitInterval :
    MapsTo realToFin1LIE.symm (unitIntervalOpens : Set E1) (Ioo (-1 : ℝ) 1) := fun _ hx ↦ by
  rwa [← realToFin1LIE_preimage_unitInterval, mem_preimage, realToFin1LIE.apply_symm_apply]

private lemma trace_rankOne_fin1 (r : ℝ) : LinearMap.trace ℝ E1 (((r •
    realToFin1LIE.symm.toContinuousLinearMap).smulRight (realToFin1LIE 1) : E1 →L[ℝ] E1) :
    E1 →ₗ[ℝ] E1) = r := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_one, show b 0 = realToFin1LIE 1 by
    ext i; fin_cases i; dsimp [b]; rw [EuclideanSpace.basisFun_apply]
    exact Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℝ) 0 1]
  change ⟪realToFin1LIE 1, (r * realToFin1LIE.symm (realToFin1LIE 1)) • realToFin1LIE 1⟫_ℝ = r
  rw [realToFin1LIE.symm_apply_apply, mul_one, real_inner_smul_right, inner_realToFin1LIE_left,
    realToFin1LIE_apply, mul_one, mul_one]

private lemma hasWeakFDerivOn_Ioo_of_lineDeriv {u u' : ℝ → ℝ} (h : HasWeakLineDerivOn volume ⟨Ioo
    (-1 : ℝ) 1, isOpen_Ioo⟩ u u' 1) : HasWeakFDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ u (fun t ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u' t)) :=
  hasWeakFDerivOn_iff.mpr fun v ↦ HasWeakLineDerivOn.congr_ae_deriv
    (by simpa only [smul_eq_mul, mul_one] using h.smul_direction v)
    (EventuallyEq.of_eq (by ext t; simp [ContinuousLinearMap.smulRight_apply]))

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1 : ℝ) 1) :
    ContinuousOn (fun t ↦ ∫ s in (-1 : ℝ)..t, f s) (Icc (-1 : ℝ) 1) :=
  (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc).mono
    (by rw [uIcc_of_le (by norm_num)])

/-- Homogeneous Dirichlet `H²` elliptic regularity on `(-1, 1)` via explicit double integration. -/
theorem unitIntervalOpens_ellipticRegularity (f : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set
    (EuclideanSpace ℝ (Fin 1))))) : ∃ u : Wkp volume unitIntervalOpens 2 2, -wkpWeakLaplacianL
    unitIntervalOpens 2 u = f ∧ Wkp.firstOrderL (mu := volume) (Omega := unitIntervalOpens) (p :=
    2) 1 u ∈ w1p0Submodule volume unitIntervalOpens 2 := by
  let S := (unitIntervalOpens : Set E1); let μ := volume.restrict S
  let I : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩; let μI := volume.restrict (I : Set ℝ)
  have hI : MeasurableSet (I : Set ℝ) := isOpen_Ioo.measurableSet
  have hmp_res : MeasurePreserving realToFin1LIE μI μ := by
    have h := realToFin1LIE.measurePreserving.restrict_preimage
      unitIntervalOpens.isOpen.measurableSet; rwa [realToFin1LIE_preimage_unitInterval] at h
  have hmp_symm : MeasurePreserving realToFin1LIE.symm μ μI := by
    have hpre : realToFin1LIE.symm ⁻¹' (I : Set ℝ) = S := Set.ext fun x ↦ by
      change realToFin1LIE.symm x ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ S
      rw [← realToFin1LIE_preimage_unitInterval, mem_preimage, realToFin1LIE.apply_symm_apply]
    have h := realToFin1LIE.symm.measurePreserving.restrict_preimage hI; rwa [hpre] at h
  let f₁ : ℝ → ℝ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 1 then -(f (realToFin1LIE t)) else 0
  have hf₁_memLp : MemLp f₁ 2 μI := (((Lp.memLp f).comp_measurePreserving hmp_res).neg).ae_eq (by
    filter_upwards [ae_restrict_mem hI] with t (ht : t ∈ Ioo (-1 : ℝ) 1)
    change -f (realToFin1LIE t) = if t ∈ Ioo (-1 : ℝ) 1 then -f (realToFin1LIE t) else 0
    split_ifs; rfl)
  have hf₁_intOn : IntegrableOn f₁ (Ioo (-1 : ℝ) 1) volume :=
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    hf₁_memLp.integrable Fact.out
  let F₁ : ℝ → ℝ := fun t ↦ ∫ s in (-1 : ℝ)..t, f₁ s; let c : ℝ := (∫ s in (-1 : ℝ)..1, F₁ s) / 2
  let g₁ : ℝ → ℝ := fun t ↦ F₁ t - c; let u₁ : ℝ → ℝ := fun t ↦ ∫ s in (-1 : ℝ)..t, g₁ s
  have hF₁_cont : ContinuousOn F₁ (Icc (-1 : ℝ) 1) := continuousOn_primitive_Icc
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hf₁_intOn)
  have hg₁_cont : ContinuousOn g₁ (Icc (-1 : ℝ) 1) := hF₁_cont.sub continuousOn_const
  have hu₁_cont : ContinuousOn u₁ (Icc (-1 : ℝ) 1) := continuousOn_primitive_Icc
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 hg₁_cont.integrableOn_Icc)
  have hf_u₁ := hasWeakFDerivOn_Ioo_of_lineDeriv <| hasWeakLineDerivOn_intervalIntegral_left
      (hg₁_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hf_g₁ := hasWeakFDerivOn_Ioo_of_lineDeriv <| ((hasWeakLineDerivOn_intervalIntegral_left
    hf₁_intOn).sub (hasWeakLineDerivOn_const c)).congr_ae_deriv (EventuallyEq.of_eq (sub_zero f₁))
  let eCLM := realToFin1LIE.symm.toContinuousLinearMap; let u₀ := u₁ ∘ realToFin1LIE.symm
  let eInv := realToFin1LIE.toContinuousLinearMap; let g₀ : E1 → E1 := fun x ↦ eInv (g₁ (x 0))
  let H₀ : E1 → E1 →L[ℝ] E1 := fun x ↦ (f₁ (realToFin1LIE.symm x) • eCLM).smulRight
    (realToFin1LIE 1)
  have hu₀_memLp : MemLp u₀ 2 μ := (hu₁_cont.memLp_restrict_of_subset_isCompact isCompact_Icc hI
    Ioo_subset_Icc_self 2).comp_measurePreserving hmp_symm
  have hg₀_memLp : MemLp g₀ 2 μ := eInv.comp_memLp' ((hg₁_cont.memLp_restrict_of_subset_isCompact
    isCompact_Icc hI Ioo_subset_Icc_self 2).comp_measurePreserving hmp_symm)
  let mkH : ℝ →L[ℝ] E1 →L[ℝ] E1 :=
    { toFun := fun r ↦ (r • eCLM).smulRight (realToFin1LIE 1)
      map_add' := fun _ _ ↦ by ext _ _; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext _ _; simp [mul_smul] }
  have hH₀_memLp : MemLp H₀ 2 μ := mkH.comp_memLp' (hf₁_memLp.comp_measurePreserving hmp_symm)
  have hw_u₀ : HasWeakFDerivOn volume unitIntervalOpens u₀ fun x ↦ innerSL ℝ (g₀ x) := by
    refine (hf_u₁.comp_continuousLinearEquiv realToFin1LIE.symm.toContinuousLinearEquiv
      realToFin1LIE.symm.measurePreserving realToFin1LIE_symm_mapsTo_unitInterval).congr_ae_deriv
      (ae_of_all _ fun x ↦ ?_)
    ext v; exact (mul_comm _ _).trans (inner_realToFin1LIE_left _ v).symm
  have hw_g₀ : HasWeakFDerivOn volume unitIntervalOpens g₀ H₀ := by
    refine ((hf_g₁.clm_comp eInv).comp_continuousLinearEquiv
      realToFin1LIE.symm.toContinuousLinearEquiv realToFin1LIE.symm.measurePreserving
      realToFin1LIE_symm_mapsTo_unitInterval).congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
    ext v i; fin_cases i; change realToFin1LIE.symm v * f₁ (realToFin1LIE.symm x) = f₁
      (realToFin1LIE.symm x) * realToFin1LIE.symm v * 1; ring
  let uL := hu₀_memLp.toLp u₀; let gL := hg₀_memLp.toLp g₀; let HL := hH₀_memLp.toLp H₀
  let u₁W : Wkp volume unitIntervalOpens 2 (0 + 1) := W1p.mk uL gL ((hw_u₀.congr_ae
    hu₀_memLp.coeFn_toLp.symm).congr_ae_deriv (by
      filter_upwards [hg₀_memLp.coeFn_toLp] with x hx; rw [hx]))
  have hw_grad : HasWeakFDerivOn volume unitIntervalOpens (Wkp.iteratedGradient 0 u₁W) HL := by
    rw [Wkp.iteratedGradient_zero]; exact (hw_g₀.congr_ae ((W1p.gradient_mk uL gL _).symm ▸
      hg₀_memLp.coeFn_toLp.symm)).congr_ae_deriv hH₀_memLp.coeFn_toLp.symm
  let u : Wkp volume unitIntervalOpens 2 2 := Wkp.mk 0 u₁W HL hw_grad
  refine ⟨u, neg_eq_iff_eq_neg.mpr (Lp.ext ?_), ?_⟩
  · filter_upwards [wkpWeakLaplacian_apply_ae u, hH₀_memLp.coeFn_toLp, Lp.coeFn_neg f,
      ae_restrict_mem unitIntervalOpens.isOpen.measurableSet] with x hx1 hx2 hxneg hxΩ
    have hxI := realToFin1LIE_symm_mapsTo_unitInterval hxΩ
    have hgeq : Wkp.iteratedGradient 1 u x = H₀ x := (congrArg (fun g : Lp _ 2 _ ↦ g x)
      (Wkp.iteratedGradient_mk 0 u₁W HL hw_grad)).trans hx2
    rw [wkpWeakLaplacianL_apply, hx1, hgeq, trace_rankOne_fin1, hxneg, Pi.neg_apply]
    dsimp only [f₁]; rw [ite_eq_left hxI, realToFin1LIE.apply_symm_apply]
  · rw [show Wkp.firstOrderL 1 u = u₁W from (Wkp.firstOrderL_apply 1 u).trans
      ((Wkp.firstOrder_one u).trans (Wkp.lowerOrder_mk 0 u₁W _ _))]
    have hmaps_cl :
        MapsTo realToFin1LIE.symm (closure (unitIntervalOpens : Set E1)) (Icc (-1 : ℝ) 1) :=
      fun x hx ↦ abs_le.mp (le_of_eq_of_le (Real.norm_eq_abs _).symm ((realToFin1LIE.symm.norm_map
        x).trans_le (by rwa [unitIntervalOpens_def, closure_ball _ one_ne_zero,
          mem_closedBall_zero_iff] at hx)))
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top isBounded_ball
      (hu₁_cont.comp realToFin1LIE.symm.continuous.continuousOn hmaps_cl) (fun x hx ↦ ?_)
      (W1p.value_mk uL gL _ ▸ hu₀_memLp.coeFn_toLp)
    have hu1_pos1 : u₁ 1 = 0 := by
      change ∫ s in (-1 : ℝ)..1, (F₁ s - c) = 0
      rw [intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Icc_of_le (by
        norm_num)).2 hF₁_cont.integrableOn_Icc) intervalIntegrable_const,
        intervalIntegral.integral_const]; simp only [c, smul_eq_mul]; ring
    change u₁ (x 0) = 0; rcases abs_eq zero_le_one |>.mp (unitInterval_abs_zero_of_mem_frontier hx)
      with h1 | hm1; exacts [h1.symm ▸ hu1_pos1, hm1.symm ▸ intervalIntegral.integral_same]

/-- Well-posedness of `poissonH2Op unitIntervalOpens γ` (`γ > 0`) under standard Lean axioms. -/
theorem exists_isWellPosed_poissonH2Op_unitInterval {γ : ℝ} (hγ : 0 < γ) : ∃ C_T α : ℝ,
    IsWellPosedResidualOp (poissonH2Op unitIntervalOpens γ) C_T α :=
  exists_isWellPosed_poissonH2Op one_pos isBounded_ball hγ unitIntervalOpens_ellipticRegularity

/-- Quadratic witness on `(-1, 1)`: `u(x) = (1 - (x 0)^2) / 2` has `-Δ_w u = 1` and zero trace. -/
theorem unitIntervalOpens_quadratic_solution : ∃ u : Wkp volume unitIntervalOpens 2 2, u ∈
    H2ZeroTraceSubmodule unitIntervalOpens ∧ ((-wkpWeakLaplacianL unitIntervalOpens 2 u :
    EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ
    (Fin 1)))] fun _ ↦ (1 : ℝ)) ∧ u ≠ 0 := by
  let μ := volume.restrict (unitIntervalOpens : Set E1); let ρ : ℝ → ℝ := fun t ↦ (1 - t) / 2
  let q : E1 → ℝ := fun x ↦ ρ (‖x‖ ^ 2); have hρ : ContDiff ℝ ⊤ ρ := by fun_prop
  have hq_cd : ContDiff ℝ ⊤ q := hρ.comp (by simpa only [id_eq, real_inner_self_eq_norm_sq] using
    (contDiff_id.inner ℝ contDiff_id : ContDiff ℝ ⊤ fun y : E1 ↦ ⟪y, y⟫_ℝ))
  have hρ' : deriv ρ = fun _ ↦ -(1 / 2 : ℝ) := funext fun t ↦
    (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).div_const 2).deriv.trans (by ring)
  have hρ'' : deriv (deriv ρ) = fun _ ↦ 0 := hρ' ▸ funext fun t ↦ (hasDerivAt_const t _).deriv
  have hq_lap : ∀ x : E1, Δ q x = -1 := fun x ↦ by
    rw [(hρ.of_le (by simp)).laplacian_comp_norm_sq x, hρ'', hρ', finrank_euclideanSpace_fin]; simp
  rcases Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitIntervalOpens) (p := 2) 2 isOpen_univ (hq_cd.contDiffOn.of_le (by simp))
    (isCompact_closedBall 0 1) (ball_subset_closedBall : ball (0 : E1) 1 ⊆ closedBall 0 1)
    (subset_univ _) with ⟨u, hu_ae⟩
  have hlap_u : (-wkpWeakLaplacianL unitIntervalOpens 2 u : E1 → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn u (hq_cd.contDiffOn.of_le (by simp))
      hu_ae] with x hlap; rw [Pi.neg_apply, wkpWeakLaplacianL_apply, hlap, hq_lap x, neg_neg]
  refine ⟨u, (mem_H2ZeroTraceSubmodule_iff _ u).mpr (W1p.mem_w1p0Submodule_of_continuousOn_closure
    ENNReal.ofNat_ne_top isBounded_ball hq_cd.continuous.continuousOn (fun x hx ↦ by
      rw [unitIntervalOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
      simp [q, ρ, hx]) (by rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]; exact hu_ae)),
    hlap_u, fun h0 ↦ ?_⟩; rw [h0, map_zero] at hlap_u
  have hne : (ae μ).NeBot := ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact
    (unitIntervalOpens.isOpen.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne')
  have hzero : (fun _ : E1 ↦ (0 : ℝ)) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [hlap_u, Lp.coeFn_zero ℝ 2 μ] with _ hx h0x
    rwa [Pi.neg_apply, h0x, Pi.zero_apply, neg_zero] at hx
  rcases hzero.exists with ⟨x, hx⟩; norm_num at hx
end Poisson1DRegularity

end Papers.arxiv_2605_00308
