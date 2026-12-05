module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.FisherHessian
public import PaperLib.Probability.Concentration.MatrixHoeffding
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.ConvexSmoothDescent
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczSGD
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Gradient-Descent Convergence and Empirical Hessian Concentration (Section 7)

Monotone local gradient-descent convergence (`thm:T4`) and Matrix Hoeffding empirical
Hessian concentration (`prop:hess_conc`) for `arXiv:2608.13201v1` under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2608_13201

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {L F K : ℕ} {a b : Fin K → ℝ} {ε : ℝ} {Φ : Fin F → Mat K}

section TheoremT4

private theorem continuous_sndFDeriv {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fun θ : ParamSpace F ↦ fderiv ℝ (fderiv ℝ f) θ) :=
  (hf.fderiv_right (m := 2) (by simp)).continuous_fderiv (by simp)

private theorem norm_fderiv_gradient_eq {f : ParamSpace F → ℝ}
    (_hf : ContDiff ℝ (⊤ : ℕ∞) f) (θ : ParamSpace F) :
    ‖fderiv ℝ (gradient f) θ‖ = ‖fderiv ℝ (fderiv ℝ f) θ‖ := by
  rw [TauCeti.fderiv_gradient]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ f) θ)) fun u ↦ ?_
    rw [TauCeti.hessianOperator_eq_continuousLinearMapOfBilin]
    exact ((InnerProductSpace.toDual ℝ (ParamSpace F)).symm.norm_map _).trans_le
      ((fderiv ℝ (fderiv ℝ f) θ).le_opNorm u)
  · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (TauCeti.hessianOperator f θ)) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg (TauCeti.hessianOperator f θ)) (norm_nonneg u)) fun v ↦ ?_
    rw [← TauCeti.inner_hessianOperator_left]
    exact (abs_real_inner_le_norm _ v).trans
      (mul_le_mul_of_nonneg_right ((TauCeti.hessianOperator f θ).le_opNorm u) (norm_nonneg v))

private theorem descent_lemma_on_convex {f : ParamSpace F → ℝ} {U : Set (ParamSpace F)}
    (hU : Convex ℝ U) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {L_f : ℝ}
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖)
    {x y : ParamSpace F} (hx : x ∈ U) (hy : y ∈ U) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L_f / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪gradient f x, y - x⟫_ℝ + L_f * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [φ, Function.comp_def, hasGradientAt_iff_hasFDerivAt] using
      (hf.differentiable (by simp) (x +
        t • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient f x, y - x⟫_ℝ + L_f * ‖y - x‖ ^ 2 * t) t :=
    fun t ↦ by
      have h1 := ((hasDerivAt_id t).mul_const ⟪gradient f x, y - x⟫_ℝ).const_add (f x)
      have hss := (hasDerivAt_id t).mul (hasDerivAt_id t)
      have h2 := (hss.div_const 2).const_mul (L_f * ‖y - x‖ ^ 2)
      refine (h1.add h2).congr_deriv ?_
      simp only [id_eq, one_mul]
      ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ ≤
        ⟪gradient f x, y - x⟫_ℝ + L_f * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hmem : x + t • (y - x) ∈ U := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
      exact hU hx hy (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
    have hcs := real_inner_le_norm (gradient f (x + t • (y - x)) - gradient f x) (y - x)
    rw [inner_sub_left] at hcs
    have hlp := hlip (x + t • (y - x)) hmem x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlp
    nlinarith [mul_le_mul_of_nonneg_right hlp (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ t).hasDerivWithinAt)
    (by simp [φ, B]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪gradient f x, y - x⟫_ℝ + L_f / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

private theorem intervalIntegrable_hessQuad_line {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z₀ w v : ParamSpace F) :
    IntervalIntegrable (fun t : ℝ ↦ hessQuad f (z₀ + t • w) w v) volume 0 1 := by
  have hcd2 := continuous_sndFDeriv hf
  have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (z₀ + t • w) w v) :=
    ((hcd2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).clm_apply continuous_const
  simpa [hessQuad_apply] using hcont.intervalIntegrable 0 1

private theorem hasDerivAt_inner_gradient_line {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z₀ w v : ParamSpace F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪gradient f (z₀ + s • w), v⟫_ℝ)
      (hessQuad f (z₀ + t • w) w v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ z₀ + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z₀
  have hg := ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (x := z₀ + t • w)).hasFDerivAt_gradient
  have hcomp := ((innerSL ℝ v).hasFDerivAt.comp (z₀ + t • w) hg).comp_hasDerivAt t hline
  have hfn : ((innerSL ℝ v : ParamSpace F → ℝ) ∘ gradient f) ∘ (fun s : ℝ ↦ z₀ + s • w) =
      fun s : ℝ ↦ ⟪gradient f (z₀ + s • w), v⟫_ℝ := by
    ext s; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  change ⟪v, TauCeti.hessianOperator f (z₀ + t • w) w⟫_ℝ = hessQuad f (z₀ + t • w) w v
  rw [real_inner_comm]
  rw [TauCeti.inner_hessianOperator_left, hessQuad_apply]

private theorem ball_step_contraction [NeZero F] {f : ParamSpace F → ℝ} {θStar : ParamSpace F}
    {r : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg0 : gradient f θStar = 0)
    {μ₀ L_f : ℝ} (_hμ₀ : 0 < μ₀)
    (hcurv : ∀ θ ∈ Metric.ball θStar r, ∀ u, μ₀ * ‖u‖ ^ 2 ≤ hessQuad f θ u u)
    (hupper : ∀ θ ∈ Metric.ball θStar r, ∀ u, hessQuad f θ u u ≤ L_f * ‖u‖ ^ 2)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L_f) (hL_pos : 0 < L_f) (hμL : μ₀ ≤ L_f)
    {x : ParamSpace F} (hx : x ∈ Metric.ball θStar r) :
    ‖Optimization.gradDescentStep (gradient f) η x - θStar‖ ≤ (1 - η * μ₀) * ‖x - θStar‖ := by
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  set w := x - θStar
  have hsub_eq : Optimization.gradDescentStep (gradient f) η x - θStar = w - η • gradient f x := by
    rw [Optimization.gradDescentStep_apply]; dsimp [w]; abel
  rw [hsub_eq]
  have hftc : ∀ v : ParamSpace F, ⟪gradient f x, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, hessQuad f (θStar + t • w) w v := fun v ↦ by
    let ψ : ℝ → ℝ := fun t ↦ ⟪gradient f (θStar + t • w), v⟫_ℝ
    have hψ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (hessQuad f (θStar + t • w) w v) t :=
      fun t _ ↦ hasDerivAt_inner_gradient_line hf θStar w v t
    have hint := intervalIntegrable_hessQuad_line hf θStar w v
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ hint
    have hψ1 : ψ 1 = ⟪gradient f x, v⟫_ℝ := by simp [ψ, w]
    have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [zero_smul, add_zero, hg0, inner_zero_left]
    linarith
  have hinner_bound : ∀ v : ParamSpace F,
      |⟪w - η • gradient f x, v⟫_ℝ| ≤ (1 - η * μ₀) * ‖w‖ * ‖v‖ := fun v ↦ by
    rw [inner_sub_left, real_inner_smul_left, hftc v]
    have hconst_int : ⟪w, v⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪w, v⟫_ℝ := by simp
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ⟪w, v⟫_ℝ) volume 0 1 := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ η * hessQuad f (θStar + t • w) w v)
        volume 0 1 :=
      (intervalIntegrable_hessQuad_line hf θStar w v).const_mul η
    have hsub_int := intervalIntegral.integral_sub hint1 hint2
    have hcm : (∫ t : ℝ in (0 : ℝ)..1, η * hessQuad f (θStar + t • w) w v) =
        η * ∫ t : ℝ in (0 : ℝ)..1, hessQuad f (θStar + t • w) w v :=
      intervalIntegral.integral_const_mul η (fun t : ℝ ↦ hessQuad f (θStar + t • w) w v)
    rw [← hconst_int, hcm] at hsub_int
    rw [← hsub_int]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        |⟪w, v⟫_ℝ - η * hessQuad f (θStar + t • w) w v| ≤ (1 - η * μ₀) * ‖w‖ * ‖v‖ := by
      intro t ht
      let z := θStar + t • w
      have hz : z ∈ Metric.ball θStar r := by
        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
        have hzw : z - θStar = t • w := by dsimp [z]; abel
        rw [hzw, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hx
      let M : Matrix (Fin F) (Fin F) ℝ := (1 : Matrix (Fin F) (Fin F) ℝ) - η • hessianMat f z
      have hcd2_z : ContDiffAt ℝ 2 f z :=
        (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hMs : M.IsSymm := isSymm_one.sub ((hessianMat_isSymm hcd2_z).smul η)
      have h1μ : 0 ≤ 1 - η * μ₀ := by
        have : η * μ₀ ≤ 1 :=
          (mul_le_mul_of_nonneg_left hμL hη0.le).trans ((le_div_iff₀ hL_pos).mp hηL)
        linarith
      have h1L : 0 ≤ 1 - η * L_f := sub_nonneg.mpr ((le_div_iff₀ hL_pos).mp hηL)
      have hone_lin : (1 : Matrix (Fin F) (Fin F) ℝ).toEuclideanLin = LinearMap.id := by
        ext u i; simp [toEuclideanLin]
      have hM_norm : ‖M‖ ≤ 1 - η * μ₀ := by
        rw [hMs.norm_le_iff_lambdaMax_le, hMs.lambdaMax_le_iff_le_smul_one,
          hMs.neg.lambdaMax_le_iff_le_smul_one]
        refine ⟨posSemidef_of_inner_nonneg ((isSymm_one.smul _).sub hMs) fun u ↦ ?_,
          posSemidef_of_inner_nonneg ((isSymm_one.smul _).sub hMs.neg) fun u ↦ ?_⟩
        · simp only [M, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            hone_lin, LinearMap.id_apply, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, inner_hessianMat_toEuclideanLin]
          nlinarith [mul_le_mul_of_nonneg_left (hcurv z hz u) hη0.le]
        · simp only [M, sub_neg_eq_add, map_add, map_sub, map_smul, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.smul_apply, hone_lin, LinearMap.id_apply,
            inner_add_right, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, inner_hessianMat_toEuclideanLin]
          nlinarith [mul_le_mul_of_nonneg_left (hupper z hz u) hη0.le,
            mul_nonneg h1L (sq_nonneg ‖u‖)]
      have heq_in : ⟪w, v⟫_ℝ - η * hessQuad f z w v =
          ⟪Matrix.toEuclideanCLM (n := Fin F) (𝕜 := ℝ) M w, v⟫_ℝ := by
        have hMw : Matrix.toEuclideanCLM (n := Fin F) (𝕜 := ℝ) M w =
            w - η • (hessianMat f z).toEuclideanLin w := by
          rw [Matrix.toEuclideanCLM_apply]
          simp [M, hone_lin]
        rw [hMw]
        have hinner_rhs : ⟪w - η • (hessianMat f z).toEuclideanLin w, v⟫_ℝ =
            ⟪w, v⟫_ℝ - η * ⟪(hessianMat f z).toEuclideanLin w, v⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left]
        have hcomm : ⟪(hessianMat f z).toEuclideanLin w, v⟫_ℝ =
            ⟪v, (hessianMat f z).toEuclideanLin w⟫_ℝ := real_inner_comm _ _
        rw [hinner_rhs, hcomm, inner_hessianMat_toEuclideanLin, hessQuad_apply, hessQuad_apply,
          (hcd2_z.isSymmSndFDerivAt (by simp)).eq w v]
      rw [heq_in]
      have hMw : ‖Matrix.toEuclideanCLM (n := Fin F) (𝕜 := ℝ) M w‖ ≤ (1 - η * μ₀) * ‖w‖ :=
        ((Matrix.toEuclideanCLM (n := Fin F) (𝕜 := ℝ) M).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg w))
      exact (abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right hMw (norm_nonneg v))
    have habs_int := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ ⟪w, v⟫_ℝ - η * hessQuad f (θStar + t • w) w v) zero_le_one
    have hint_abs : IntervalIntegrable
        (fun t : ℝ ↦ |⟪w, v⟫_ℝ - η * hessQuad f (θStar + t • w) w v|) volume 0 1 :=
      (intervalIntegrable_const.sub (intervalIntegrable_hessQuad_line hf θStar w v |>.const_mul
        η)).abs
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_abs
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)
        (c := (1 - η * μ₀) * ‖w‖ * ‖v‖)) hpt
    simpa using habs_int.trans hmono
  by_cases h0 : w - η • gradient f x = 0
  · rw [h0, norm_zero]
    have h1μ : 0 ≤ 1 - η * μ₀ := by
      have : η * μ₀ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hμL hη0.le).trans ((le_div_iff₀ hL_pos).mp hηL)
      linarith
    exact mul_nonneg h1μ (norm_nonneg w)
  have hpos : 0 < ‖w - η • gradient f x‖ := norm_pos_iff.mpr h0
  have hv := hinner_bound (w - η • gradient f x)
  rw [real_inner_self_eq_norm_sq, abs_of_pos (sq_pos_of_pos hpos)] at hv
  nlinarith

private theorem local_ball_curvature_and_smoothness {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {θStar : ParamSpace F} {μ : ℝ}
    (hcurv : ∀ u, μ * ‖u‖ ^ 2 ≤ hessQuad f θStar u u) {μ₀ : ℝ}
    (hμ₀_lt : μ₀ < μ) :
    ∃ r L_f : ℝ, 0 < r ∧ μ₀ < L_f ∧
      (∀ θ ∈ Metric.ball θStar r, ∀ u, μ₀ * ‖u‖ ^ 2 ≤ hessQuad f θ u u) ∧
      (∀ θ ∈ Metric.ball θStar r, ∀ u, hessQuad f θ u u ≤ L_f * ‖u‖ ^ 2) ∧
      (∀ θ ∈ Metric.ball θStar r, ‖fderiv ℝ (fderiv ℝ f) θ‖ ≤ L_f) := by
  have hH_cont : ContinuousAt (fun θ : ParamSpace F ↦ fderiv ℝ (fderiv ℝ f) θ) θStar :=
    (continuous_sndFDeriv hf).continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    (Metric.continuousAt_iff (f := fun θ : ParamSpace F ↦ fderiv ℝ (fderiv ℝ f) θ)
      (a := θStar)).mp hH_cont (μ - μ₀) (sub_pos.mpr hμ₀_lt)
  let L_f : ℝ := max (μ + 1) (‖fderiv ℝ (fderiv ℝ f) θStar‖ + (μ - μ₀))
  have hμ₀_L : μ₀ < L_f := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hnorm_H : ∀ θ ∈ Metric.ball θStar r, ‖fderiv ℝ (fderiv ℝ f) θ‖ ≤ L_f := fun θ hθ ↦ by
    have hdist : ‖fderiv ℝ (fderiv ℝ f) θ - fderiv ℝ (fderiv ℝ f) θStar‖ < μ - μ₀ := by
      have h1 := hr_ball hθ
      rwa [dist_eq_norm] at h1
    have htri : ‖fderiv ℝ (fderiv ℝ f) θ‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) θStar‖ + (μ - μ₀) := by
      have hsub := norm_add_le (fderiv ℝ (fderiv ℝ f) θStar)
        (fderiv ℝ (fderiv ℝ f) θ - fderiv ℝ (fderiv ℝ f) θStar)
      rw [add_sub_cancel] at hsub
      exact hsub.trans (add_le_add le_rfl hdist.le)
    exact htri.trans (le_max_right _ _)
  have hcurv_U : ∀ θ ∈ Metric.ball θStar r, ∀ u : ParamSpace F,
      μ₀ * ‖u‖ ^ 2 ≤ hessQuad f θ u u := fun θ hθ u ↦ by
    have hdist : ‖fderiv ℝ (fderiv ℝ f) θ - fderiv ℝ (fderiv ℝ f) θStar‖ ≤ μ - μ₀ := by
      have h1 := hr_ball hθ
      rw [dist_eq_norm] at h1
      exact h1.le
    have hdiff : |hessQuad f θ u u - hessQuad f θStar u u| ≤ (μ - μ₀) * ‖u‖ ^ 2 := by
      rw [hessQuad_apply, hessQuad_apply, ← sub_apply, ← sub_apply]
      have h1 := ((fderiv ℝ (fderiv ℝ f) θ - fderiv ℝ (fderiv ℝ f) θStar) u).le_opNorm u
      have h2 := (fderiv ℝ (fderiv ℝ f) θ - fderiv ℝ (fderiv ℝ f) θStar).le_opNorm u
      rw [Real.norm_eq_abs] at h1
      nlinarith [norm_nonneg u]
    linarith [(abs_le.mp hdiff).1, hcurv u]
  have hupper_U : ∀ θ ∈ Metric.ball θStar r, ∀ u : ParamSpace F,
      hessQuad f θ u u ≤ L_f * ‖u‖ ^ 2 := fun θ hθ u ↦ by
    rw [hessQuad_apply]
    have h1 := (fderiv ℝ (fderiv ℝ f) θ u).le_opNorm u
    have h2 := (fderiv ℝ (fderiv ℝ f) θ).le_opNorm u
    rw [Real.norm_eq_abs] at h1
    have hbd := hnorm_H θ hθ
    nlinarith [le_abs_self ((fderiv ℝ (fderiv ℝ f) θ u) u), norm_nonneg u]
  exact ⟨r, L_f, hr_pos, hμ₀_L, hcurv_U, hupper_U, hnorm_H⟩

private theorem strongConvexOn_of_hessQuad_ge {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {U : Set (ParamSpace F)} (hU : Convex ℝ U)
    {μ₀ : ℝ} (hcurv : ∀ θ ∈ U, ∀ u, μ₀ * ‖u‖ ^ 2 ≤ hessQuad f θ u u) :
    StrongConvexOn U μ₀ f := by
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt hU
    (fun x _ ↦ (hf.differentiable (by simp) x).hasGradientAt)]
  intro x hx y hy
  set wv := y - x
  let φ : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • wv), wv⟫_ℝ
  have hφ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (hessQuad f (x + t • wv) wv wv) t :=
    fun t _ ↦ hasDerivAt_inner_gradient_line hf x wv wv t
  have hint := intervalIntegrable_hessQuad_line hf x wv wv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ hint
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := μ₀ * ‖wv‖ ^ 2)) hint
    fun t ht ↦ by
      have hmem : x + t • wv ∈ U := by
        rw [show x + t • wv = (1 - t) • x + t • y by module]
        exact hU hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      exact hcurv (x + t • wv) hmem wv
  have hsub : φ 1 - φ 0 = ⟪gradient f y - gradient f x, y - x⟫_ℝ := by
    simp [φ, wv, inner_sub_left]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  linarith

private theorem isPolyakLojasiewiczOn_of_strongConvexOn {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {U : Set (ParamSpace F)} {θStar : ParamSpace F}
    (hθStar : θStar ∈ U) (hmin : ∀ θ ∈ U, f θStar ≤ f θ)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hstrong : StrongConvexOn U μ₀ f) :
    Optimization.IsPolyakLojasiewiczOn μ₀ (f θStar) U f (gradient f) := by
  refine ⟨hμ₀, fun θ hθ ↦ ⟨hmin θ hθ, ?_⟩⟩
  have htan := hstrong.add_add_le_of_hasFDerivWithinAt hθ hθStar
    (hf.differentiable (by simp) θ).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at htan
  have hsq : 0 ≤ ‖(Real.sqrt μ₀)⁻¹ • gradient f θ - Real.sqrt μ₀ • (θ - θStar)‖ ^ 2 :=
    sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
    (Real.sqrt_nonneg _)), Real.norm_of_nonneg (Real.sqrt_nonneg _), real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hμ₀.le] at hsq
  have hinv_mul : (Real.sqrt μ₀)⁻¹ * Real.sqrt μ₀ = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hμ₀).ne'
  have hmid : (Real.sqrt μ₀)⁻¹ * (Real.sqrt μ₀ * ⟪gradient f θ, θ - θStar⟫_ℝ) =
      ⟪gradient f θ, θ - θStar⟫_ℝ := by
    rw [← mul_assoc, hinv_mul, one_mul]
  have hinner_eq : ⟪gradient f θ, θStar - θ⟫_ℝ = -⟪gradient f θ, θ - θStar⟫_ℝ := by
    rw [show θStar - θ = -(θ - θStar) by abel, inner_neg_right]
  have hnorm_eq : ‖θStar - θ‖ = ‖θ - θStar‖ := norm_sub_rev θStar θ
  rw [hinner_eq, hnorm_eq] at htan
  rw [hmid] at hsq
  have hmul : 2 * μ₀ * (f θ - f θStar) ≤
      2 * μ₀ * ⟪gradient f θ, θ - θStar⟫_ℝ - μ₀ ^ 2 * ‖θ - θStar‖ ^ 2 := by nlinarith
  have hsq2 : ‖gradient f θ‖ ^ 2 = μ₀ * (μ₀⁻¹ * ‖gradient f θ‖ ^ 2) := by
    field_simp [hμ₀.ne']
  nlinarith

private theorem gd_convergence_of_local_curv [NeZero F] {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {θStar : ParamSpace F} (hg0 : gradient f θStar = 0)
    {r μ₀ L_f : ℝ} (hμ₀ : 0 < μ₀) (hμL : μ₀ < L_f)
    (hcurv : ∀ θ ∈ Metric.ball θStar r, ∀ u, μ₀ * ‖u‖ ^ 2 ≤ hessQuad f θ u u)
    (hupper : ∀ θ ∈ Metric.ball θStar r, ∀ u, hessQuad f θ u u ≤ L_f * ‖u‖ ^ 2)
    (hpl : Optimization.IsPolyakLojasiewiczOn μ₀ (f θStar) (Metric.ball θStar r) f (gradient f))
    (hdesc : ∀ x ∈ Metric.ball θStar r, ∀ y ∈ Metric.ball θStar r,
      f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L_f / 2 * ‖y - x‖ ^ 2) :
    ∀ η : ℝ, 0 < η → η ≤ 1 / L_f →
      (∀ θ ∈ Metric.ball θStar r,
        Optimization.gradDescentStep (gradient f) η θ ∈ Metric.ball θStar r) ∧
      (∀ c : ℝ, ∀ θ ∈ {x ∈ Metric.ball θStar r | f x ≤ c},
        Optimization.gradDescentStep (gradient f) η θ ∈ {x ∈ Metric.ball θStar r | f x ≤ c}) ∧
      (∀ θ₀ : ParamSpace F,
        (∀ k : ℕ, Optimization.gradDescentIter (gradient f) η θ₀ k ∈ Metric.ball θStar r) →
          (∀ k : ℕ, f (Optimization.gradDescentIter (gradient f) η θ₀ (k + 1)) ≤
            f (Optimization.gradDescentIter (gradient f) η θ₀ k)) ∧
          (∀ k : ℕ, f (Optimization.gradDescentIter (gradient f) η θ₀ k) - f θStar ≤
            (1 - η * μ₀) ^ k * (f θ₀ - f θStar)) ∧
          Tendsto (fun k : ℕ ↦ f (Optimization.gradDescentIter (gradient f) η θ₀ k))
            atTop (𝓝 (f θStar)) ∧
          Tendsto (Optimization.gradDescentIter (gradient f) η θ₀) atTop (𝓝 θStar)) := by
  intro η hη0 hηL
  have hL_pos : 0 < L_f := hμ₀.trans hμL
  have hηL_le : η * L_f ≤ 1 := (le_div_iff₀ hL_pos).mp hηL
  have h1μ_lt : 1 - η * μ₀ < 1 := by nlinarith [mul_pos hη0 hμ₀]
  have h1μ_nonneg : 0 ≤ 1 - η * μ₀ := by
    have : η * μ₀ ≤ 1 := (mul_le_mul_of_nonneg_left hμL.le hη0.le).trans hηL_le
    linarith
  have hball_inv : ∀ θ ∈ Metric.ball θStar r,
      Optimization.gradDescentStep (gradient f) η θ ∈ Metric.ball θStar r := fun θ hθ ↦ by
    have hc := ball_step_contraction hf hg0 hμ₀ hcurv hupper hη0 hηL hL_pos hμL.le hθ
    rw [Metric.mem_ball, dist_eq_norm] at hθ ⊢
    exact hc.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) h1μ_lt.le).trans_lt hθ)
  have hstep_desc : ∀ θ ∈ Metric.ball θStar r,
      f (Optimization.gradDescentStep (gradient f) η θ) ≤
        f θ - η * (1 - η * L_f / 2) * ‖gradient f θ‖ ^ 2 := fun θ hθ ↦ by
    have hsm := hdesc θ hθ (Optimization.gradDescentStep (gradient f) η θ) (hball_inv θ hθ)
    have hdiff : Optimization.gradDescentStep (gradient f) η θ - θ = -(η • gradient f θ) := by
      rw [Optimization.gradDescentStep_apply]; abel
    have hin : ⟪gradient f θ, Optimization.gradDescentStep (gradient f) η θ - θ⟫_ℝ =
        -η * ‖gradient f θ‖ ^ 2 := by
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hnsq : ‖Optimization.gradDescentStep (gradient f) η θ - θ‖ ^ 2 =
        η ^ 2 * ‖gradient f θ‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow]
    rw [hin, hnsq] at hsm
    linarith
  refine ⟨hball_inv, fun c θ ⟨hθU, hθc⟩ ↦ ⟨hball_inv θ hθU, ?_⟩, fun θ₀ htraj ↦ ?_⟩
  · have hsm := hstep_desc θ hθU
    have hfac : 0 ≤ η * (1 - η * L_f / 2) * ‖gradient f θ‖ ^ 2 :=
      mul_nonneg (mul_nonneg hη0.le (by linarith)) (sq_nonneg _)
    linarith
  · have hrate : ∀ k : ℕ, f (Optimization.gradDescentIter (gradient f) η θ₀ k) - f θStar ≤
        (1 - η * μ₀) ^ k * (f θ₀ - f θStar) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Optimization.gradDescentIter_succ]
        set θk := Optimization.gradDescentIter (gradient f) η θ₀ k
        have hsm := hstep_desc θk (htraj k)
        have hplk := hpl.two_mul_sub_le_norm_sq (htraj k)
        have hhalf : 1 / 2 ≤ 1 - η * L_f / 2 := by linarith
        have hdrop : (η / 2) * (2 * μ₀ * (f θk - f θStar)) ≤
            η * (1 - η * L_f / 2) * ‖gradient f θk‖ ^ 2 := by
          calc (η / 2) * (2 * μ₀ * (f θk - f θStar))
              ≤ (η / 2) * ‖gradient f θk‖ ^ 2 := mul_le_mul_of_nonneg_left hplk (by positivity)
            _ = η * (1 / 2) * ‖gradient f θk‖ ^ 2 := by ring
            _ ≤ η * (1 - η * L_f / 2) * ‖gradient f θk‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hη0.le) (sq_nonneg _)
        have hstep1 : f (Optimization.gradDescentStep (gradient f) η θk) - f θStar ≤
            (1 - η * μ₀) * (f θk - f θStar) := by linarith
        calc f (Optimization.gradDescentStep (gradient f) η θk) - f θStar
            ≤ (1 - η * μ₀) * (f θk - f θStar) := hstep1
          _ ≤ (1 - η * μ₀) * ((1 - η * μ₀) ^ k * (f θ₀ - f θStar)) :=
              mul_le_mul_of_nonneg_left ih h1μ_nonneg
          _ = (1 - η * μ₀) ^ (k + 1) * (f θ₀ - f θStar) := by ring
    refine ⟨fun k ↦ ?_, hrate, ?_, ?_⟩
    · rw [Optimization.gradDescentIter_succ]
      have hsm := hstep_desc (Optimization.gradDescentIter (gradient f) η θ₀ k) (htraj k)
      have hfac : 0 ≤ η * (1 - η * L_f / 2) *
          ‖gradient f (Optimization.gradDescentIter (gradient f) η θ₀ k)‖ ^ 2 :=
        mul_nonneg (mul_nonneg hη0.le (by linarith)) (sq_nonneg _)
      linarith
    · have hpow : Tendsto (fun k : ℕ ↦ (1 - η * μ₀) ^ k * (f θ₀ - f θStar)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1μ_nonneg h1μ_lt).mul_const
          (f θ₀ - f θStar)
      have hsub_tendsto : Tendsto
          (fun k : ℕ ↦ f (Optimization.gradDescentIter (gradient f) η θ₀ k) - f θStar)
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
          (fun k ↦ hpl.sub_nonneg (htraj k)) hrate
      simpa using hsub_tendsto.add_const (f θStar)
    · have hnorm_le : ∀ k : ℕ,
          ‖Optimization.gradDescentIter (gradient f) η θ₀ k - θStar‖ ≤
            (1 - η * μ₀) ^ k * ‖θ₀ - θStar‖ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Optimization.gradDescentIter_succ]
          exact (ball_step_contraction hf hg0 hμ₀ hcurv hupper hη0 hηL hL_pos
            hμL.le (htraj k)).trans
            ((mul_le_mul_of_nonneg_left ih h1μ_nonneg).trans_eq (by ring))
      have hpow : Tendsto (fun k : ℕ ↦ (1 - η * μ₀) ^ k * ‖θ₀ - θStar‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1μ_nonneg h1μ_lt).mul_const
          ‖θ₀ - θStar‖
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun _ ↦ norm_nonneg _) hnorm_le

private theorem gradient_lipschitzOn_ball {f : ParamSpace F → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {θStar : ParamSpace F} {r L_f : ℝ} (hL_pos : 0 < L_f)
    (hnorm_H : ∀ θ ∈ Metric.ball θStar r, ‖fderiv ℝ (fderiv ℝ f) θ‖ ≤ L_f) :
    LipschitzOnWith (Real.toNNReal L_f) (gradient f) (Metric.ball θStar r) ∧
      (∀ x ∈ Metric.ball θStar r, ∀ y ∈ Metric.ball θStar r,
        ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖) := by
  have hgrad_lip : ∀ x ∈ Metric.ball θStar r, ∀ y ∈ Metric.ball θStar r,
      ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖ := by
    intro x hx y hy
    let w := y - x
    let ψ : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • w), gradient f y - gradient f x⟫_ℝ
    have hψ : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt ψ (hessQuad f (x + t • w) w (gradient f y - gradient f x)) t :=
      fun t _ ↦ hasDerivAt_inner_gradient_line hf x w (gradient f y - gradient f x) t
    have hint := intervalIntegrable_hessQuad_line hf x w (gradient f y - gradient f x)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ hint
    have hsub : ψ 1 - ψ 0 = ‖gradient f y - gradient f x‖ ^ 2 := by
      dsimp [ψ, w]
      rw [one_smul, add_sub_cancel, zero_smul, add_zero, ← inner_sub_left,
        real_inner_self_eq_norm_sq]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        hessQuad f (x + t • w) w (gradient f y - gradient f x) ≤
          L_f * ‖w‖ * ‖gradient f y - gradient f x‖ := fun t ht ↦ by
      have hmem : x + t • w ∈ Metric.ball θStar r := by
        rw [show x + t • w = (1 - t) • x + t • y by module]
        exact convex_ball θStar r hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rw [hessQuad_apply]
      have h1 := (fderiv ℝ (fderiv ℝ f) (x + t • w) w).le_opNorm (gradient f y - gradient f x)
      have h2 := (fderiv ℝ (fderiv ℝ f) (x + t • w)).le_opNorm w
      have h3 := hnorm_H (x + t • w) hmem
      have hle : fderiv ℝ (fderiv ℝ f) (x + t • w) w (gradient f y - gradient f x) ≤
          ‖fderiv ℝ (fderiv ℝ f) (x + t • w) w (gradient f y - gradient f x)‖ :=
        le_abs_self _
      have h23 : ‖fderiv ℝ (fderiv ℝ f) (x + t • w) w‖ ≤ L_f * ‖w‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg w))
      exact hle.trans (h1.trans (mul_le_mul_of_nonneg_right h23 (norm_nonneg _)))
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)
        (c := L_f * ‖w‖ * ‖gradient f y - gradient f x‖)) hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    have hsq : ‖gradient f y - gradient f x‖ ^ 2 ≤
        (L_f * ‖x - y‖) * ‖gradient f y - gradient f x‖ := by
      have hw_norm : ‖w‖ = ‖x - y‖ := norm_sub_rev y x
      rw [hw_norm] at hmono
      linarith
    rw [norm_sub_rev]
    by_cases h0 : gradient f y - gradient f x = 0
    · rw [h0, norm_zero]; exact mul_nonneg hL_pos.le (norm_nonneg _)
    · have hp : 0 < ‖gradient f y - gradient f x‖ := norm_pos_iff.mpr h0
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hp
  have hlip_on : LipschitzOnWith (Real.toNNReal L_f) (gradient f) (Metric.ball θStar r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L_f hL_pos.le] using hgrad_lip x hx y hy
  exact ⟨hlip_on, hgrad_lip⟩

private theorem thm_T4_aux [NeZero F] (ℓ : ParamSpace F → ℝ)
    (hℓ_cd : ContDiff ℝ (⊤ : ℕ∞) ℓ) (θStar : ParamSpace F) (hg0 : gradient ℓ θStar = 0)
    (hmin : ∀ θ : ParamSpace F, ℓ θStar ≤ ℓ θ)
    {μ μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_lt : μ₀ < μ)
    (hcurv_star : ∀ u, μ * ‖u‖ ^ 2 ≤ hessQuad ℓ θStar u u) :
    ∃ (r L_ℓ : ℝ), 0 < r ∧ μ₀ < L_ℓ ∧
      let U := Metric.ball θStar r
      StrongConvexOn U μ₀ ℓ ∧
      Optimization.IsPolyakLojasiewiczOn μ₀ (ℓ θStar) U ℓ (gradient ℓ) ∧
      LipschitzOnWith (Real.toNNReal L_ℓ) (gradient ℓ) U ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖gradient ℓ x - gradient ℓ y‖ ≤ L_ℓ * ‖x - y‖) ∧
      (∀ x ∈ U, ∀ y ∈ U, ℓ y ≤ ℓ x + ⟪gradient ℓ x, y - x⟫_ℝ + L_ℓ / 2 * ‖y - x‖ ^ 2) ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 / L_ℓ →
        (∀ θ ∈ U, Optimization.gradDescentStep (gradient ℓ) η θ ∈ U) ∧
        (∀ c : ℝ, ∀ θ ∈ {x ∈ U | ℓ x ≤ c},
          Optimization.gradDescentStep (gradient ℓ) η θ ∈ {x ∈ U | ℓ x ≤ c}) ∧
        (∀ θ₀ : ParamSpace F,
          (∀ k : ℕ, Optimization.gradDescentIter (gradient ℓ) η θ₀ k ∈ U) →
            (∀ k : ℕ, ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ (k + 1)) ≤
              ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ k)) ∧
            (∀ k : ℕ, ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ k) - ℓ θStar ≤
              (1 - η * μ₀) ^ k * (ℓ θ₀ - ℓ θStar)) ∧
            Tendsto (fun k : ℕ ↦ ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ k))
              atTop (𝓝 (ℓ θStar)) ∧
            Tendsto (Optimization.gradDescentIter (gradient ℓ) η θ₀) atTop (𝓝 θStar))) := by
  obtain ⟨r, L_ℓ, hr_pos, hμ₀_L, hcurv_U, hupper_U, hnorm_H⟩ :=
    local_ball_curvature_and_smoothness hℓ_cd hcurv_star hμ₀_lt
  have hL_pos : 0 < L_ℓ := hμ₀_pos.trans hμ₀_L
  have hstrong := strongConvexOn_of_hessQuad_ge hℓ_cd (convex_ball θStar r) hcurv_U
  have hpl := isPolyakLojasiewiczOn_of_strongConvexOn hℓ_cd (Metric.mem_ball_self hr_pos)
    (fun θ _ ↦ hmin θ) hμ₀_pos hstrong
  obtain ⟨hlip_on, hgrad_lip⟩ := gradient_lipschitzOn_ball hℓ_cd hL_pos hnorm_H
  have hdesc : ∀ x ∈ Metric.ball θStar r, ∀ y ∈ Metric.ball θStar r,
      ℓ y ≤ ℓ x + ⟪gradient ℓ x, y - x⟫_ℝ + L_ℓ / 2 * ‖y - x‖ ^ 2 :=
    fun x hx y hy ↦ descent_lemma_on_convex (convex_ball θStar r) hℓ_cd hgrad_lip hx hy
  exact ⟨r, L_ℓ, hr_pos, hμ₀_L, hstrong, hpl, hlip_on, hgrad_lip, hdesc,
    gd_convergence_of_local_curv hℓ_cd hg0 hμ₀_pos hμ₀_L hcurv_U hupper_U hpl hdesc⟩

/-- Forward invariance of `U = Metric.ball θStar r` and sublevel sets `{θ ∈ U | ℓ θ ≤ c}` under
gradient descent with `0 < η ≤ 1 / L_ℓ`, plus monotone decrease and geometric convergence
(`thm:T4`, `sections/t4_convergence.tex:71–75`). -/
theorem thm_T4_monotone_gd_convergence [NeZero F] [NeZero L]
    (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (θStar : ParamSpace F)
    {ε : ℝ} (hε : 0 < ε) {w : Fin L → ℝ} (hw : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1)
    (hfull : IsFullRankOffGauge Φ) {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀)
    (hμ₀_lt : μ₀ < (multiPlanMin (fun l ↦ sinkhornPlan (paramCost Φ θStar) (a l) (b l) ε) ^ 2 /
      ε ^ 2) * (cleanedGram Φ).lambdaMin) :
    let ℓ := popCrossEntropyObj Φ a b θStar ε w (fun _ _ ↦ 1)
    ∃ (r L_ℓ : ℝ), 0 < r ∧ μ₀ < L_ℓ ∧
      let U := Metric.ball θStar r
      StrongConvexOn U μ₀ ℓ ∧
      Optimization.IsPolyakLojasiewiczOn μ₀ (ℓ θStar) U ℓ (gradient ℓ) ∧
      LipschitzOnWith (Real.toNNReal L_ℓ) (gradient ℓ) U ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖gradient ℓ x - gradient ℓ y‖ ≤ L_ℓ * ‖x - y‖) ∧
      (∀ x ∈ U, ∀ y ∈ U, ℓ y ≤ ℓ x + ⟪gradient ℓ x, y - x⟫_ℝ + L_ℓ / 2 * ‖y - x‖ ^ 2) ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 / L_ℓ →
        (∀ θ ∈ U, Optimization.gradDescentStep (gradient ℓ) η θ ∈ U) ∧
        (∀ c : ℝ, ∀ θ ∈ {x ∈ U | ℓ x ≤ c},
          Optimization.gradDescentStep (gradient ℓ) η θ ∈ {x ∈ U | ℓ x ≤ c}) ∧
        (∀ θ₀ : ParamSpace F,
          (∀ k : ℕ, Optimization.gradDescentIter (gradient ℓ) η θ₀ k ∈ U) →
            (∀ k : ℕ, ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ (k + 1)) ≤
              ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ k)) ∧
            (∀ k : ℕ, ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ k) - ℓ θStar ≤
              (1 - η * μ₀) ^ k * (ℓ θ₀ - ℓ θStar)) ∧
            Tendsto (fun k : ℕ ↦ ℓ (Optimization.gradDescentIter (gradient ℓ) η θ₀ k))
              atTop (𝓝 (ℓ θStar)) ∧
            Tendsto (Optimization.gradDescentIter (gradient ℓ) η θ₀) atTop (𝓝 θStar))) := by
  intro ℓ
  exact thm_T4_aux ℓ (contDiff_popCrossEntropyObj Φ hab θStar hε w (fun _ _ ↦ 1)) θStar
    (gradient_popCrossEntropyObj_self Φ hab θStar hε hw (fun _ _ ↦ zero_le_one))
    (popCrossEntropyObj_self_le Φ hab θStar hε hw (fun _ _ ↦ zero_le_one))
    hμ₀_pos hμ₀_lt (hessQuad_popCrossEntropyObj_lower_bound Φ hab θStar hε hw hw_sum hfull).2

end TheoremT4

/-! ### 3. Concentration of the Empirical Hessian (Proposition 7.2) -/

section PropositionHessConc

/-- Empirical average Hessian `∇²ℓ_n(θ) = (1 / n) ∑_{i=1}^n H_i(θ)`. -/
noncomputable def empiricalHessian {Ω : Type*} {F n : ℕ}
    (H_sample : Fin n → Ω → ParamSpace F → Matrix (Fin F) (Fin F) ℝ)
    (ω : Ω) (θ : ParamSpace F) : Matrix (Fin F) (Fin F) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, H_sample i ω θ

theorem empiricalHessian_def {Ω : Type*} {F n : ℕ}
    (H_sample : Fin n → Ω → ParamSpace F → Matrix (Fin F) (Fin F) ℝ)
    (ω : Ω) (θ : ParamSpace F) :
    empiricalHessian H_sample ω θ = (n : ℝ)⁻¹ • ∑ i : Fin n, H_sample i ω θ := by rfl

@[simp, grind =] theorem empiricalHessian_apply {Ω : Type*} {F n : ℕ}
    (H_sample : Fin n → Ω → ParamSpace F → Matrix (Fin F) (Fin F) ℝ)
    (ω : Ω) (θ : ParamSpace F) :
    empiricalHessian H_sample ω θ = (n : ℝ)⁻¹ • ∑ i : Fin n, H_sample i ω θ := by rfl

private theorem weyl_lambdaMin_sub_norm_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A B : Matrix d d ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    A.lambdaMin - ‖B - A‖ ≤ B.lambdaMin := by
  rw [hB.le_lambdaMin_iff_smul_one_le]
  have h1 := (hA.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have h2 := ((hA.sub hB).lambdaMax_le_iff_le_smul_one _).mp (hA.sub hB).lambdaMax_le_norm
  rw [Matrix.le_iff] at h1 h2 ⊢
  rw [norm_sub_rev] at h2
  have heq : B - (A.lambdaMin - ‖B - A‖) • (1 : Matrix d d ℝ) =
      (A - A.lambdaMin • (1 : Matrix d d ℝ)) + (‖B - A‖ • (1 : Matrix d d ℝ) - (A - B)) := by
    rw [sub_smul]; abel
  rw [heq]
  exact h1.add h2

private theorem aemeasurable_comp_countable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {g : Ω → α} (hg : AEMeasurable g P) {f : α → Ω → β} (hf : ∀ a, AEMeasurable (f a) P) :
    AEMeasurable (fun ω ↦ f (g ω) ω) P := by
  refine ⟨fun ω ↦ (hf (hg.mk g ω)).mk (f (hg.mk g ω)) ω, ?_, ?_⟩
  · intro s hs
    have hpre : (fun ω ↦ (hf (hg.mk g ω)).mk (f (hg.mk g ω)) ω) ⁻¹' s =
        ⋃ a : α, (hg.mk g ⁻¹' {a}) ∩ ((hf a).mk (f a) ⁻¹' s) := by
      ext ω; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      (hg.measurable_mk (measurableSet_singleton a)).inter ((hf a).measurable_mk hs)
  · have hae : ∀ᵐ ω ∂P, ∀ a : α, f a ω = (hf a).mk (f a) ω :=
      ae_all_iff.mpr fun a ↦ (hf a).ae_eq_mk
    filter_upwards [hg.ae_eq_mk, hae] with ω hω1 hω2
    rw [hω1, hω2]

private noncomputable def denseSeqIdx (s : ℕ → ParamSpace F) (hs : DenseRange s) (m : ℕ)
    (θ : ParamSpace F) : ℕ := by
  classical
  exact Nat.find (hs.exists_dist_lt θ (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)))

private theorem measurable_denseSeqIdx (s : ℕ → ParamSpace F) (hs : DenseRange s) (m : ℕ) :
    Measurable (denseSeqIdx s hs m) := by
  classical
  refine measurable_to_countable' fun (k : ℕ) ↦ ?_
  have hpre : denseSeqIdx s hs m ⁻¹' {k} =
      Metric.ball (s k) (1 / (m + 1 : ℝ)) ∩
        ⋂ j < k, (Metric.ball (s j) (1 / (m + 1 : ℝ)))ᶜ := by
    ext θ
    simp only [mem_preimage, mem_singleton_iff, denseSeqIdx, Nat.find_eq_iff, mem_inter_iff,
      Metric.mem_ball, dist_comm θ, mem_iInter, mem_compl_iff]
  rw [hpre]
  exact Metric.isOpen_ball.measurableSet.inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      Metric.isOpen_ball.measurableSet.compl)

private theorem aemeasurable_empiricalHessian_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F n : ℕ} (H_sample : Fin n → Ω → ParamSpace F → Matrix (Fin F) (Fin F) ℝ)
    (hMeas : ∀ i θ, AEMeasurable (fun ω ↦ H_sample i ω θ) P)
    {L_H : ℝ} (hLip : ∀ ω θ θ',
      ‖empiricalHessian H_sample ω θ - empiricalHessian H_sample ω θ'‖ ≤ L_H * ‖θ - θ'‖)
    {θHat : Ω → ParamSpace F} (hθHat : AEMeasurable θHat P) :
    AEMeasurable (fun ω ↦ empiricalHessian H_sample ω (θHat ω)) P := by
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ParamSpace F)
  have hH_meas : ∀ θ : ParamSpace F,
      AEMeasurable (fun ω ↦ empiricalHessian H_sample ω θ) P := fun θ ↦ by
    have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, H_sample i ω θ) P := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp [aemeasurable_const]
      | @insert i s' hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hMeas i θ).add ih
    exact hsum.const_smul (n : ℝ)⁻¹
  have happrox_meas : ∀ m : ℕ, AEMeasurable (fun ω ↦
      empiricalHessian H_sample ω (s (denseSeqIdx s hs m (θHat ω)))) P := fun m ↦
    aemeasurable_comp_countable ((measurable_denseSeqIdx s hs m).comp_aemeasurable hθHat)
      (fun k ↦ hH_meas (s k))
  refine aemeasurable_of_tendsto_metrizable_ae' happrox_meas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ m : ℕ,
      ‖empiricalHessian H_sample ω (s (denseSeqIdx s hs m (θHat ω))) -
        empiricalHessian H_sample ω (θHat ω)‖ ≤
      max L_H 0 * (1 / (m + 1 : ℝ)) := fun m ↦ by
    have hsp : dist (θHat ω) (s (denseSeqIdx s hs m (θHat ω))) < 1 / (m + 1 : ℝ) :=
      Nat.find_spec (hs.exists_dist_lt (θHat ω) (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)))
    rw [dist_comm, dist_eq_norm] at hsp
    exact (hLip ω _ _).trans ((mul_le_mul_of_nonneg_left hsp.le (le_max_right L_H 0)).trans'
      (mul_le_mul_of_nonneg_right (le_max_left L_H 0) (norm_nonneg _)))
  have ht0 : Tendsto (fun m : ℕ ↦ max L_H 0 * (1 / (m + 1 : ℝ))) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := max L_H 0)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun _ ↦ norm_nonneg _) hle

/-- **Proposition 7.2 Part 1 (`prop:hess_conc`, `sections/t4_convergence.tex:76–101`)**:
Matrix Hoeffding + Lipschitz empirical Hessian + estimator error bound yield
`P(‖H_n(θHat) - H(θ*)‖ > t + L_H r_n) ≤ 2 F exp(-n t² / (2 M_H²)) + δ_θ`. -/
theorem empiricalHessian_norm_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F n : ℕ} (hn : 0 < n)
    (H_sample : Fin n → Ω → ParamSpace F → Matrix (Fin F) (Fin F) ℝ)
    (H_pop : Matrix (Fin F) (Fin F) ℝ) (θStar : ParamSpace F) (θHat : Ω → ParamSpace F)
    (hIndep : iIndepFun (fun i ω ↦ H_sample i ω θStar) P)
    (hMeas : ∀ i, AEMeasurable (fun ω ↦ H_sample i ω θStar) P)
    (hSymm : ∀ i, ∀ᵐ ω ∂P, (H_sample i ω θStar).IsSymm)
    {M_H : ℝ} (hMH : 0 < M_H) (hBound : ∀ i, ∀ᵐ ω ∂P, ‖H_sample i ω θStar‖ ≤ M_H)
    (hMean : ∀ i, ∫ ω, H_sample i ω θStar ∂P = H_pop)
    {L_H : ℝ} (hLH : 0 ≤ L_H) (hLip : ∀ ω θ θ',
      ‖empiricalHessian H_sample ω θ - empiricalHessian H_sample ω θ'‖ ≤ L_H * ‖θ - θ'‖)
    {r_n δ_θ : ℝ} (hEst : P.real {ω | r_n < ‖θHat ω - θStar‖} ≤ δ_θ)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t + L_H * r_n < ‖empiricalHessian H_sample ω (θHat ω) - H_pop‖} ≤
      2 * (F : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * M_H ^ 2)) + δ_θ := by
  have havg_eq : ∀ ω : Ω, empiricalHessian H_sample ω θStar - H_pop =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (H_sample i ω θStar - ∫ ω', H_sample i ω' θStar ∂P) := fun ω ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [empiricalHessian_apply, hMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
    rw [inv_mul_cancel₀ hn0, one_smul]
  have hsub : {ω | t + L_H * r_n < ‖empiricalHessian H_sample ω (θHat ω) - H_pop‖} ⊆
      {ω | t < ‖empiricalHessian H_sample ω θStar - H_pop‖} ∪
        {ω | r_n < ‖θHat ω - θStar‖} := by
    intro ω hω
    by_cases hθ : r_n < ‖θHat ω - θStar‖
    · exact Or.inr hθ
    · left
      rw [mem_ofPred_eq] at hω ⊢
      have hle : ‖θHat ω - θStar‖ ≤ r_n := not_lt.mp hθ
      have htri : ‖empiricalHessian H_sample ω (θHat ω) - H_pop‖ ≤
          ‖empiricalHessian H_sample ω (θHat ω) - empiricalHessian H_sample ω θStar‖ +
            ‖empiricalHessian H_sample ω θStar - H_pop‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (empiricalHessian H_sample ω (θHat ω) - empiricalHessian H_sample ω θStar)
          (empiricalHessian H_sample ω θStar - H_pop)
      have hlip_ω := hLip ω (θHat ω) θStar
      have hLr : L_H * ‖θHat ω - θStar‖ ≤ L_H * r_n := mul_le_mul_of_nonneg_left hle hLH
      linarith
  have hhoeff := Matrix.matrix_hoeffding_avg_norm_gt hn hIndep hMeas hSymm hMH hBound ht.le
  simp_rw [← havg_eq, Fintype.card_fin] at hhoeff
  calc P.real {ω | t + L_H * r_n < ‖empiricalHessian H_sample ω (θHat ω) - H_pop‖}
      ≤ P.real ({ω | t < ‖empiricalHessian H_sample ω θStar - H_pop‖} ∪
          {ω | r_n < ‖θHat ω - θStar‖}) := measureReal_mono hsub
    _ ≤ P.real {ω | t < ‖empiricalHessian H_sample ω θStar - H_pop‖} +
          P.real {ω | r_n < ‖θHat ω - θStar‖} := measureReal_union_le _ _
    _ ≤ 2 * (F : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * M_H ^ 2)) + δ_θ :=
        add_le_add hhoeff hEst

private theorem forall_quad_nonneg_of_dense {F : ℕ} (s : ℕ → ParamSpace F) (hs : DenseRange s)
    (M : Matrix (Fin F) (Fin F) ℝ) (hk : ∀ m : ℕ, 0 ≤ (s m).ofLp ⬝ᵥ M *ᵥ (s m).ofLp)
    (x : Fin F → ℝ) : 0 ≤ x ⬝ᵥ M *ᵥ x := by
  let T := Matrix.toEuclideanCLM (n := Fin F) (𝕜 := ℝ) M
  let xE : ParamSpace F := WithLp.toLp 2 x
  have heq_in : ∀ z : ParamSpace F, ⟪z, T z⟫_ℝ = z.ofLp ⬝ᵥ M *ᵥ z.ofLp :=
    fun z ↦ Matrix.inner_toEuclideanCLM M z z
  by_contra! hlt
  have hxE : ⟪xE, T xE⟫_ℝ < 0 := by rwa [heq_in]
  have hden_pos : 0 < 4 * (‖T‖ * (‖xE‖ + 1) + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
      (mul_nonneg (norm_nonneg T) (add_nonneg (norm_nonneg xE) zero_le_one)) one_pos)
  let ε₀ : ℝ := (-⟪xE, T xE⟫_ℝ) / (4 * (‖T‖ * (‖xE‖ + 1) + 1))
  have hε₀_pos : 0 < ε₀ := div_pos (neg_pos.mpr hxE) hden_pos
  obtain ⟨m, hm⟩ := hs.exists_dist_lt xE (lt_min hε₀_pos one_pos)
  rw [dist_eq_norm] at hm
  have hm' : ‖s m - xE‖ < min ε₀ 1 := by rwa [norm_sub_rev]
  have hsm_norm : ‖s m‖ ≤ ‖xE‖ + 1 := by
    calc ‖s m‖ = ‖xE + (s m - xE)‖ := by rw [add_sub_cancel]
      _ ≤ ‖xE‖ + ‖s m - xE‖ := norm_add_le _ _
      _ ≤ ‖xE‖ + 1 := add_le_add le_rfl (hm'.le.trans (min_le_right _ _))
  set a : ℝ := ⟪xE, T xE⟫_ℝ
  set b : ℝ := ⟪s m, T (s m)⟫_ℝ
  have hsm_nn : 0 ≤ b := by dsimp [b]; rw [heq_in]; exact hk m
  have hba : b - a = ⟪s m - xE, T xE⟫_ℝ + ⟪s m, T (s m - xE)⟫_ℝ := by
    dsimp [a, b]; rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h1b : |⟪s m - xE, T xE⟫_ℝ| ≤ ‖s m - xE‖ * (‖T‖ * ‖xE‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm xE) (norm_nonneg _))
  have h2b : |⟪s m, T (s m - xE)⟫_ℝ| ≤ ‖s m‖ * (‖T‖ * ‖s m - xE‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm (s m - xE)) (norm_nonneg _))
  have hdist_le' : ‖s m - xE‖ ≤ ε₀ := hm'.le.trans (min_le_left _ _)
  have hmul : b - a ≤ -a / 2 := by
    calc b - a
        ≤ |b - a| := le_abs_self _
      _ ≤ |⟪s m - xE, T xE⟫_ℝ| + |⟪s m, T (s m - xE)⟫_ℝ| := by rw [hba]; exact abs_add_le _ _
      _ ≤ ‖s m - xE‖ * (‖T‖ * ‖xE‖) + ‖s m‖ * (‖T‖ * ‖s m - xE‖) := add_le_add h1b h2b
      _ = ‖s m - xE‖ * (‖T‖ * ‖xE‖ + ‖T‖ * ‖s m‖) := by ring
      _ ≤ ε₀ * (2 * (‖T‖ * (‖xE‖ + 1) + 1)) := by
          refine mul_le_mul hdist_le' ?_ (by positivity) hε₀_pos.le
          nlinarith [norm_nonneg T, norm_nonneg xE]
      _ = -a / 2 := by
          dsimp [ε₀, a]; field_simp [hden_pos.ne']; ring
  linarith [show a < 0 from hxE]

/-- **Proposition 7.2 Part 2 (`prop:hess_conc`, `sections/t4_convergence.tex:102–112`)**:
for `L_H r_n ≤ μ / 4`, `n ≥ (32 M_H² / μ²) log(2F / δ_H)`, and `δ_H + δ_θ ≤ δ`, with probability
at least `1 - δ` the empirical Hessian at `θHat` satisfies `λ_min(H_n(θHat)) ≥ μ / 2` and is
positive definite. -/
theorem empiricalHessian_lambdaMin_posDef_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F n : ℕ} (hn : 0 < n) (hF : 0 < F)
    (H_sample : Fin n → Ω → ParamSpace F → Matrix (Fin F) (Fin F) ℝ)
    (H_pop : Matrix (Fin F) (Fin F) ℝ) (θStar : ParamSpace F) (θHat : Ω → ParamSpace F)
    (hIndep : iIndepFun (fun i ω ↦ H_sample i ω θStar) P)
    (hMeas : ∀ i θ, AEMeasurable (fun ω ↦ H_sample i ω θ) P)
    (hθHat_meas : AEMeasurable θHat P)
    (hSymm : ∀ i ω θ, (H_sample i ω θ).IsSymm)
    {M_H : ℝ} (hMH : 0 < M_H) (hBound : ∀ i, ∀ᵐ ω ∂P, ‖H_sample i ω θStar‖ ≤ M_H)
    (hMean : ∀ i, ∫ ω, H_sample i ω θStar ∂P = H_pop)
    (hHpop_symm : H_pop.IsSymm) {μ : ℝ} (hμ : 0 < μ) (hμ_pop : μ ≤ H_pop.lambdaMin)
    {L_H : ℝ} (hLH : 0 ≤ L_H) (hLip : ∀ ω θ θ',
      ‖empiricalHessian H_sample ω θ - empiricalHessian H_sample ω θ'‖ ≤ L_H * ‖θ - θ'‖)
    {r_n δ_θ δ_H δ : ℝ} (hEst : P.real {ω | r_n < ‖θHat ω - θStar‖} ≤ δ_θ)
    (hLr : L_H * r_n ≤ μ / 4) (hδH : 0 < δ_H)
    (hn_log : (32 * M_H ^ 2 / μ ^ 2) * Real.log (2 * (F : ℝ) / δ_H) ≤ (n : ℝ))
    (hδ : δ_H + δ_θ ≤ δ) :
    1 - δ ≤ P.real {ω | μ / 2 ≤ (empiricalHessian H_sample ω (θHat ω)).lambdaMin ∧
      (empiricalHessian H_sample ω (θHat ω)).PosDef} := by
  have : NeZero F := ⟨hF.ne'⟩
  have hHn_symm : ∀ ω θ, (empiricalHessian H_sample ω θ).IsSymm := fun ω θ ↦ by
    rw [empiricalHessian_apply]
    refine IsSymm.smul ?_ _
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp [IsSymm]
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hSymm i ω θ).add ih
  let E := {ω | μ / 2 ≤ (empiricalHessian H_sample ω (θHat ω)).lambdaMin ∧
    (empiricalHessian H_sample ω (θHat ω)).PosDef}
  have hE_eq : E = {ω | μ / 2 ≤ (empiricalHessian H_sample ω (θHat ω)).lambdaMin} := by
    ext ω
    simp only [E, mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hlam ↦ posDef_of_lambdaMin_pos (hHn_symm ω (θHat ω)) (by positivity) hlam
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ParamSpace F)
  have hE_null : NullMeasurableSet E P := by
    rw [hE_eq]
    have hset_eq : {ω | μ / 2 ≤ (empiricalHessian H_sample ω (θHat ω)).lambdaMin} =
        ⋂ k : ℕ, {ω | 0 ≤ (s k).ofLp ⬝ᵥ
          (empiricalHessian H_sample ω (θHat ω) - (μ / 2) • (1 : Matrix (Fin F) (Fin F) ℝ)) *ᵥ
            (s k).ofLp} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, (hHn_symm ω (θHat ω)).le_lambdaMin_iff_smul_one_le,
        Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
        isHermitian_iff_isSymm.mpr ((hHn_symm ω (θHat ω)).sub (isSymm_one.smul (μ / 2))),
        true_and]
      exact ⟨fun h k ↦ h _, fun hk x ↦ forall_quad_nonneg_of_dense s hs _ hk x⟩
    rw [hset_eq]
    refine NullMeasurableSet.iInter fun k ↦ ?_
    have hHn_meas := aemeasurable_empiricalHessian_comp H_sample hMeas hLip hθHat_meas
    have hφ_cont : Continuous fun M : Matrix (Fin F) (Fin F) ℝ ↦
        (s k).ofLp ⬝ᵥ (M - (μ / 2) • (1 : Matrix (Fin F) (Fin F) ℝ)) *ᵥ (s k).ofLp := by
      simp only [dotProduct, mulVec]; fun_prop
    exact nullMeasurableSet_le aemeasurable_const (hφ_cont.measurable.comp_aemeasurable hHn_meas)
  have hcompl_sub : Eᶜ ⊆
      {ω | (μ / 4) + L_H * r_n < ‖empiricalHessian H_sample ω (θHat ω) - H_pop‖} := by
    intro ω hω
    rw [mem_compl_iff, hE_eq, mem_ofPred_eq, not_le] at hω
    rw [mem_ofPred_eq]
    linarith [weyl_lambdaMin_sub_norm_le hHpop_symm (hHn_symm ω (θHat ω))]
  have htail := empiricalHessian_norm_tail hn H_sample H_pop θStar θHat hIndep
    (fun i ↦ hMeas i θStar) (fun i ↦ Filter.Eventually.of_forall fun ω ↦ hSymm i ω θStar)
    hMH hBound hMean hLH hLip hEst (t := μ / 4) (by positivity)
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF
  have hexp_le : 2 * (F : ℝ) * Real.exp (-(n : ℝ) * (μ / 4) ^ 2 / (2 * M_H ^ 2)) ≤ δ_H := by
    have hfac_pos : 0 < μ ^ 2 / (32 * M_H ^ 2) := by positivity
    have hlog_le : Real.log (2 * (F : ℝ) / δ_H) ≤ (n : ℝ) * μ ^ 2 / (32 * M_H ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hn_log hfac_pos.le
      have hcancel : (32 * M_H ^ 2 / μ ^ 2) * Real.log (2 * (F : ℝ) / δ_H) *
          (μ ^ 2 / (32 * M_H ^ 2)) = Real.log (2 * (F : ℝ) / δ_H) := by
        field_simp [hμ.ne', hMH.ne']
      have hrhs : (n : ℝ) * (μ ^ 2 / (32 * M_H ^ 2)) = (n : ℝ) * μ ^ 2 / (32 * M_H ^ 2) := by
        ring
      linarith
    have harg : -(n : ℝ) * (μ / 4) ^ 2 / (2 * M_H ^ 2) ≤ Real.log (δ_H / (2 * (F : ℝ))) := by
      have heq1 : -(n : ℝ) * (μ / 4) ^ 2 / (2 * M_H ^ 2) =
          -((n : ℝ) * μ ^ 2 / (32 * M_H ^ 2)) := by ring
      have heq2 : Real.log (δ_H / (2 * (F : ℝ))) = -Real.log (2 * (F : ℝ) / δ_H) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hexp := Real.exp_le_exp.mpr harg
    rw [Real.exp_log (div_pos hδH (by positivity))] at hexp
    calc 2 * (F : ℝ) * Real.exp (-(n : ℝ) * (μ / 4) ^ 2 / (2 * M_H ^ 2))
        ≤ 2 * (F : ℝ) * (δ_H / (2 * (F : ℝ))) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = δ_H := by field_simp
  have hcompl_le : P.real Eᶜ ≤ δ :=
    (measureReal_mono hcompl_sub).trans (htail.trans (by linarith))
  linarith [MeasureTheory.probReal_compl_eq_one_sub₀ hE_null]

end PropositionHessConc

end Papers.arxiv_2608_13201
