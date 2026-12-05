module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Trede, Charlotte Ricarda Doll, Elias
   Weber, Daniel Durstewitz, "Topological Out-of-Domain Generalization in Dynamical Systems
   Reconstruction", arXiv:2606.22969 (v1), https://arxiv.org/abs/2606.22969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_22969.Benchmarks

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Asymptotic Entanglement of Positional and Dynamical Scaling and Orthogonal Feature Splitting

Formalizes Subsection 4.2, Theorem 1,
Corollary 1.1, Orthogonal Feature Splitting,
Appendices G.3–G.4 of `arXiv:2606.22969v1`,
and the three sharpness counterexamples in `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_22969

open Asymptotics Filter Function Matrix Set Topology WithLp
open scoped Matrix Matrix.Norms.L2Operator

private lemma isTheta_rpow_of_bounds {f : ℝ → ℝ} {k c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hb : ∀ᶠ p : ℝ in atTop, c₁ * p ^ k ≤ f p ∧ f p ≤ c₂ * p ^ k) :
    f =Θ[atTop] (fun p : ℝ ↦ p ^ k) := by
  refine ⟨isBigO_iff.mpr ⟨c₂, ?_⟩, isBigO_iff.mpr ⟨c₁⁻¹, ?_⟩⟩
  · filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with p ⟨h₁, h₂⟩ hp
    have hpk := Real.rpow_pos_of_pos hp k
    rw [Real.norm_of_nonneg (by nlinarith : 0 ≤ f p), Real.norm_of_nonneg hpk.le]; exact h₂
  · filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with p ⟨h₁, _⟩ hp
    have hpk := Real.rpow_pos_of_pos hp k
    rw [Real.norm_of_nonneg hpk.le, Real.norm_of_nonneg (by nlinarith : 0 ≤ f p)]
    exact (le_inv_mul_iff₀ hc₁).mpr h₁

private lemma deriv_relu_of_pos {u : ℝ} (hu : 0 < u) : deriv (fun v : ℝ ↦ max 0 v) u = 1 := by
  have hev : (fun v : ℝ ↦ max 0 v) =ᶠ[𝓝 u] id :=
    (eventually_gt_nhds hu).mono fun _ hv ↦ max_eq_right hv.le
  rw [Filter.EventuallyEq.deriv_eq hev, deriv_id]

/-! ### 1. Minimal Singular Value Coercivity and Inverse Jacobian Decay -/

private lemma norm_toEuclideanCLM_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.toEuclideanCLM_apply, ← Matrix.spectralNorm_eq_l2OpNorm]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm A v

private lemma coercive_of_singularValue_ge {N : ℕ} (hN : 1 ≤ N) {J : Matrix (Fin N) (Fin N) ℝ}
    {σ : ℝ} (hsv : σ ≤ J.singularValue (N - 1)) (v : EuclideanSpace ℝ (Fin N)) :
    σ * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N) J v‖ := by
  rw [Matrix.toEuclideanCLM_apply]; exact (mul_le_mul_of_nonneg_right hsv (norm_nonneg v)).trans
    (Matrix.singularValue_min_mul_norm_le_norm_apply hN J v)

/-- Coercive matrices are invertible with Euclidean operator norm `‖J⁻¹‖ ≤ σ⁻¹`. -/
theorem isUnit_and_l2_opNorm_inv_le_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hcoerc : ∀ v : EuclideanSpace ℝ ι, σ * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J v‖) :
    IsUnit J ∧ ‖J⁻¹‖ ≤ σ⁻¹ := by
  have hdet : J.det ≠ 0 := fun hd0 ↦ by
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hu : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J (toLp 2 v) = 0 := by
      ext i; simpa [Matrix.toEuclideanCLM_apply] using congrFun hv0 i
    exact hv_ne (congrArg ofLp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right (by simpa [hu] using hcoerc (toLp 2 v)) hσ)))
  refine ⟨(Matrix.isUnit_iff_isUnit_det J).mpr hdet.isUnit, ?_⟩
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (inv_nonneg.mpr hσ.le)]; intro w
  have hJw := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet w
  rw [← Matrix.toEuclideanCLM_apply J⁻¹ w]; exact (le_inv_mul_iff₀ hσ).mpr
    (by have hc := hcoerc (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹ w); rw [hJw] at hc; exact hc)

/-- Minimal singular value bound: `0 < σ ≤ σ_min(J)` gives `‖J⁻¹‖ ≤ σ⁻¹`. -/
theorem l2_opNorm_inv_le_of_singularValue_ge {N : ℕ} (hN : 1 ≤ N) {J : Matrix (Fin N) (Fin N) ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hsv : σ ≤ J.singularValue (N - 1)) : IsUnit J ∧ ‖J⁻¹‖ ≤ σ⁻¹ :=
  isUnit_and_l2_opNorm_inv_le_of_coercive hσ (coercive_of_singularValue_ge hN hsv)

/-- Discrete-time `(1 - J)⁻¹` companion: `‖(1 - J)⁻¹‖ ≤ 2 / σ` for `2 ≤ σ`. -/
theorem isUnit_one_sub_and_l2_opNorm_inv_le_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} {σ : ℝ} (hσ : 2 ≤ σ)
    (hcoerc : ∀ v : EuclideanSpace ℝ ι, σ * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J v‖) :
    IsUnit (1 - J) ∧ ‖(1 - J)⁻¹‖ ≤ 2 / σ := by
  have hσ1 : 0 < σ - 1 := by linarith
  obtain ⟨hu, hnorm⟩ := isUnit_and_l2_opNorm_inv_le_of_coercive hσ1 fun v ↦ by
    rw [map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)) 1 J, map_one, sub_apply,
      one_apply_eq_self, norm_sub_rev]
    linarith [norm_sub_norm_le (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J v) v, hcoerc v]
  exact ⟨hu, hnorm.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hσ1 (by linarith)]; linarith)⟩

/-- Linear minimal singular value growth `c * |l| ≤ σ_min(J l)` forces `O(l⁻¹)` inverse decay. -/
theorem inv_jacobian_isBigO_inv_of_singularValue_ge {N : ℕ} (hN : 1 ≤ N)
    {J : ℝ → Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 < c)
    (hsv : ∀ᶠ l : ℝ in atTop, c * |l| ≤ (J l).singularValue (N - 1)) :
    (fun l : ℝ ↦ ‖(J l)⁻¹‖) =O[atTop] (fun l : ℝ ↦ l⁻¹) ∧
      (fun l : ℝ ↦ ‖(1 - J l)⁻¹‖) =O[atTop] (fun l : ℝ ↦ l⁻¹) := by
  refine ⟨isBigO_iff.mpr ⟨c⁻¹, ?_⟩, isBigO_iff.mpr ⟨2 / c, ?_⟩⟩
  · filter_upwards [hsv, eventually_ge_atTop (1 : ℝ)] with l hl hl1
    have hl_pos : 0 < l := zero_lt_one.trans_le hl1
    rw [norm_norm, Real.norm_of_nonneg (inv_nonneg.mpr hl_pos.le), ← mul_inv]
    exact (l2_opNorm_inv_le_of_singularValue_ge hN (mul_pos hc hl_pos)
      (by simpa [abs_of_pos hl_pos] using hl)).2
  · filter_upwards [hsv, eventually_ge_atTop (max 1 (2 / c))] with l hl hmax
    have hl_pos : 0 < l := zero_lt_one.trans_le (le_of_max_le_left hmax)
    have hdiv : 2 / c ≤ l := le_of_max_le_right hmax
    have hcl2 : 2 ≤ c * l := by rwa [div_le_iff₀ hc, mul_comm] at hdiv
    rw [norm_norm, Real.norm_of_nonneg (inv_nonneg.mpr hl_pos.le)]
    exact (isUnit_one_sub_and_l2_opNorm_inv_le_of_coercive hcl2 (coercive_of_singularValue_ge hN
      (by simpa [abs_of_pos hl_pos] using hl))).2.trans_eq (by ring)

/-! ### 2. Logarithmic Fixed-Point Bound for Bounded Smooth Activations -/

private lemma norm_dsrFeatureDeriv_le {ι : Type*} [Fintype ι] [DecidableEq ι] (Wv : Matrix ι ι ℝ)
    (hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ} {B : ℝ} (hψB : ∀ u : ℝ, |ψ u| ≤ B)
    (z : EuclideanSpace ℝ ι) : ‖dsrFeatureDeriv Wv hv ψ z‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv‖ * (Real.sqrt (Fintype.card ι : ℝ) * B) + ‖hv‖ :=
  (dsrFeatureDeriv_apply Wv hv ψ z).symm ▸ (norm_add_le _ _).trans (add_le_add_left
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_elemAct_le_of_forall_abs_le ((abs_nonneg (ψ 0)).trans (hψB 0)) hψB z)
      (norm_nonneg _))) _)

private lemma isBigO_log_of_norm_deriv_le_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {zStar : ℝ → E} {l₁ K : ℝ} (hl₁ : 1 < l₁)
    (hderiv : ∀ s ≥ l₁, DifferentiableAt ℝ zStar s ∧ ‖deriv zStar s‖ ≤ K / s) :
    (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] Real.log := by
  have hl₁_pos : 0 < l₁ := zero_lt_one.trans hl₁
  have hlog_b : ∀ l ≥ l₁, ‖zStar l - zStar l₁‖ ≤ K * (Real.log l - Real.log l₁) := fun l hl ↦ by
    have hexp_ge : ∀ {u : ℝ}, Real.log l₁ ≤ u → l₁ ≤ Real.exp u := fun hu ↦ by
      simpa [Real.exp_log hl₁_pos] using Real.exp_le_exp.mpr hu
    have hγ_d : ∀ u ∈ Icc (Real.log l₁) (Real.log l),
        HasDerivWithinAt (fun v ↦ zStar (Real.exp v)) (Real.exp u • deriv zStar (Real.exp u))
          (Icc (Real.log l₁) (Real.log l)) u := fun u hu ↦
      ((hderiv _ (hexp_ge hu.1)).1.hasDerivAt.scomp u (Real.hasDerivAt_exp u)).hasDerivWithinAt
    have hγ_n : ∀ u ∈ Ico (Real.log l₁) (Real.log l),
        ‖Real.exp u • deriv zStar (Real.exp u)‖ ≤ K := fun u hu ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le]
      exact (mul_le_mul_of_nonneg_left (hderiv _ (hexp_ge hu.1)).2 (Real.exp_pos u).le).trans_eq
        (mul_div_cancel₀ K (Real.exp_pos u).ne')
    simpa [Real.exp_log (hl₁_pos.trans_le hl), Real.exp_log hl₁_pos] using
      norm_image_sub_le_of_norm_deriv_le_segment' hγ_d hγ_n (Real.log l)
        ⟨Real.log_le_log hl₁_pos hl, le_rfl⟩
  refine isBigO_iff.mpr ⟨|K| + ‖zStar l₁‖, ?_⟩
  filter_upwards [eventually_ge_atTop (max l₁ (Real.exp 1))] with l hmax
  have hl_ge : l₁ ≤ l := le_of_max_le_left hmax
  have hlog1 : 1 ≤ Real.log l := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_of_max_le_right hmax)
  have htri : ‖zStar l‖ ≤ ‖zStar l - zStar l₁‖ + ‖zStar l₁‖ := by
    simpa only [sub_add_cancel] using norm_add_le (zStar l - zStar l₁) (zStar l₁)
  have hsub : 0 ≤ Real.log l - Real.log l₁ := sub_nonneg.mpr (Real.log_le_log hl₁_pos hl_ge)
  rw [norm_norm, Real.norm_of_nonneg (zero_le_one.trans hlog1)]
  linarith [hlog_b l hl_ge, mul_le_mul_of_nonneg_right (le_abs_self K) hsub,
    mul_nonneg (abs_nonneg K) (Real.log_nonneg hl₁.le),
    mul_le_mul_of_nonneg_right hlog1 (norm_nonneg (zStar l₁))]

/-- Continuous-time Neural ODE logarithmic equilibrium bound. -/
theorem node_equilibrium_isBigO_log {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ} {zStar : ℝ → EuclideanSpace ℝ ι} {l₀ c B : ℝ}
    (hl₀ : 1 ≤ l₀) (hc_pos : 0 < c) (hψ_diff : Differentiable ℝ ψ) (hψB : ∀ u : ℝ, |ψ u| ≤ B)
    (hz : ∀ l ≥ l₀, DifferentiableAt ℝ zStar l)
    (heq : ∀ l ≥ l₀, dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l) ψ (zStar l) = 0)
    (hcoerc : ∀ l ≥ l₀, ∀ v : EuclideanSpace ℝ ι, c * l * ‖v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ l (zStar l)) v‖) :
    (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] Real.log := by
  set M := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv‖ *
    (Real.sqrt (Fintype.card ι : ℝ) * B) + ‖hv‖
  refine isBigO_log_of_norm_deriv_le_div (l₁ := l₀ + 1) (K := M / c) (by linarith)
    fun s hs ↦ ⟨hz s (by linarith), ?_⟩
  have hs_pos : 0 < s := by linarith
  have hcs : 0 < c * s := mul_pos hc_pos hs_pos
  obtain ⟨hinv, hnorm_inv⟩ := isUnit_and_l2_opNorm_inv_le_of_coercive hcs (hcoerc s (by linarith))
  rw [hasDerivAt_node_equilibrium Wc Wv hc hv
    ((eventually_gt_nhds (by linarith : l₀ < s)).mono fun r hr ↦ heq r hr.le)
    (hz s (by linarith)).hasDerivAt (fun _ ↦ hψ_diff _) hinv, norm_neg]
  exact ((norm_toEuclideanCLM_le _ _).trans (mul_le_mul hnorm_inv
    (norm_dsrFeatureDeriv_le Wv hv hψB (zStar s)) (norm_nonneg _) (inv_nonneg.mpr hcs.le))).trans_eq
    (by simp only [M]; field_simp [hc_pos.ne', hs_pos.ne'])

/-- Discrete-time RNN logarithmic fixed-point bound. -/
theorem rnn_fixedPoint_isBigO_log {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ} {zStar : ℝ → EuclideanSpace ℝ ι} {l₀ c B : ℝ}
    (hl₀ : 1 ≤ l₀) (hc_pos : 0 < c) (hψ_diff : Differentiable ℝ ψ) (hψB : ∀ u : ℝ, |ψ u| ≤ B)
    (hz : ∀ l ≥ l₀, DifferentiableAt ℝ zStar l)
    (hfp : ∀ l ≥ l₀,
      dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l) ψ (zStar l) = zStar l)
    (hcoerc : ∀ l ≥ l₀, ∀ v : EuclideanSpace ℝ ι, c * l * ‖v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ l (zStar l)) v‖) :
    (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] Real.log := by
  set M := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv‖ *
    (Real.sqrt (Fintype.card ι : ℝ) * B) + ‖hv‖
  refine isBigO_log_of_norm_deriv_le_div (l₁ := max (l₀ + 1) (2 / c)) (K := 2 * M / c)
    (lt_of_lt_of_le (by linarith) (le_max_left _ _)) fun s hs ↦ ?_
  have hs_l₀ : l₀ < s := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hs)
  have hs_pos : 0 < s := by linarith
  have hdiv : 2 / c ≤ s := (le_max_right _ _).trans hs
  have hcs2 : 2 ≤ c * s := by rwa [div_le_iff₀ hc_pos, mul_comm] at hdiv
  obtain ⟨hinv, hnorm_inv⟩ :=
    isUnit_one_sub_and_l2_opNorm_inv_le_of_coercive hcs2 (hcoerc s hs_l₀.le)
  refine ⟨hz s hs_l₀.le, ?_⟩
  rw [hasDerivAt_rnn_fixedPoint Wc Wv hc hv ((eventually_gt_nhds hs_l₀).mono fun r hr ↦ hfp r hr.le)
    (hz s hs_l₀.le).hasDerivAt (fun _ ↦ hψ_diff _) hinv]
  exact ((norm_toEuclideanCLM_le _ _).trans (mul_le_mul hnorm_inv
    (norm_dsrFeatureDeriv_le Wv hv hψB (zStar s)) (norm_nonneg _) (by positivity))).trans_eq
    (by simp only [M]; field_simp [hc_pos.ne', hs_pos.ne'])

/-! ### 3. Degree-1 Activations: Constant `O(1)` Bound and Exact Limit -/

private lemma affine_linear_residual_asymp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B A Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {zStar r : ℝ → EuclideanSpace ℝ ι}
    (hA : IsUnit A)
    (heq : ∀ᶠ l : ℝ in atTop, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) B (zStar l) +
      l • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A (zStar l) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wc (r l) +
      l • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv (r l) + (hc + l • hv) = 0) :
    (Tendsto r atTop (𝓝 0) →
        Tendsto zStar atTop (𝓝 (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A⁻¹ hv)))) ∧
      ((fun l : ℝ ↦ ‖r l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) →
        (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  set Tinv := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A⁻¹
  set zInf : EuclideanSpace ℝ ι := -Tinv hv; set α : ℝ := max ‖Tinv‖ 1
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAzInf : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A zInf = -hv := by
    simp only [zInf, Tinv, map_neg]
    exact neg_inj.mpr (Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet hv)
  have hA_lo : ∀ v, α⁻¹ * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A v‖ := fun v ↦ by
    have hv : Tinv (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul A hdet.isUnit, map_one,
        one_apply_eq_self]
    exact (inv_mul_le_iff₀ hα).mpr ((hv ▸ Tinv.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  set TB := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) B
  set TWc := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wc
  set TWv := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv
  set C₁ : ℝ := 2 * α * ‖hc + TB zInf‖; set C₂ : ℝ := 2 * α * ‖TWc‖
  have hbound : ∀ᶠ l : ℝ in atTop,
      ‖zStar l - zInf‖ ≤ (C₁ + C₂ * ‖r l‖) / l + 2 * α * ‖TWv‖ * ‖r l‖ := by
    filter_upwards [heq, eventually_ge_atTop (max 1 (2 * α * ‖TB‖))] with l hl hmax
    have hl_pos : 0 < l := zero_lt_one.trans_le (le_of_max_le_left hmax)
    set d := zStar l - zInf
    have hid : l • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A d =
        -(TB d + (hc + TB zInf) + TWc (r l) + l • TWv (r l)) := by
      simp only [d, map_sub, hAzInf, smul_sub, smul_neg]
      exact eq_neg_of_add_eq_zero_left (by convert hl using 1; abel)
    have hnorm_eq := congrArg norm hid
    rw [norm_smul, Real.norm_of_nonneg hl_pos.le, norm_neg] at hnorm_eq
    have h1 := norm_add_le (TB d + (hc + TB zInf) + TWc (r l)) (l • TWv (r l))
    rw [norm_smul, Real.norm_of_nonneg hl_pos.le] at h1
    have htb_le : ‖TB‖ ≤ l * α⁻¹ / 2 := by
      have := mul_le_mul_of_nonneg_right (le_of_max_le_right hmax) (inv_nonneg.mpr hα.le)
      have : 2 * α * ‖TB‖ * α⁻¹ = 2 * ‖TB‖ := by field_simp [hα.ne']
      linarith
    have hkey : l / (2 * α) * ‖d‖ ≤ ‖hc + TB zInf‖ + ‖TWc‖ * ‖r l‖ + l * (‖TWv‖ * ‖r l‖) := by
      have : l / (2 * α) = l * α⁻¹ / 2 := by ring
      nlinarith [norm_add_le (TB d + (hc + TB zInf)) (TWc (r l)), norm_add_le (TB d) (hc + TB zInf),
        TB.le_opNorm d, TWc.le_opNorm (r l),
        mul_le_mul_of_nonneg_left (TWv.le_opNorm (r l)) hl_pos.le,
        mul_le_mul_of_nonneg_left (hA_lo d) hl_pos.le, norm_nonneg d]
    exact ((le_div_iff₀' (by positivity : 0 < l / (2 * α))).mpr hkey).trans_eq
      (by simp only [C₁, C₂]; field_simp [hl_pos.ne', hα.ne'])
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hr_n : Tendsto (fun l : ℝ ↦ ‖r l‖) atTop (𝓝 0) := by simpa using hr.norm
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using (((tendsto_const_nhds (x := C₁)).add (hr_n.const_mul C₂)).div_atTop
        tendsto_id).add (hr_n.const_mul (2 * α * ‖TWv‖)))
  · obtain ⟨R, hR⟩ := isBigO_iff.mp hr
    refine isBigO_iff.mpr ⟨C₁ + C₂ * |R| + 2 * α * ‖TWv‖ * |R| + ‖zInf‖, ?_⟩
    filter_upwards [hbound, hR, eventually_ge_atTop (1 : ℝ)] with l hb hrl hl1
    have hrl' : ‖r l‖ ≤ |R| := (by simpa using hrl : ‖r l‖ ≤ R).trans (le_abs_self R)
    have hdiv : (C₁ + C₂ * ‖r l‖) / l ≤ C₁ + C₂ * |R| := (div_le_self (by positivity) hl1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hrl' (by positivity)) C₁)
    have htri : ‖zStar l‖ ≤ ‖zStar l - zInf‖ + ‖zInf‖ := by
      simpa only [sub_add_cancel] using norm_add_le (zStar l - zInf) zInf
    rw [norm_norm, norm_one, mul_one]
    linarith [mul_le_mul_of_nonneg_left hrl' (by positivity : 0 ≤ 2 * α * ‖TWv‖)]

private lemma dsrLayer_linear_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv P : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) (c : ℝ) {ψ : ℝ → ℝ}
    {zStar r : ℝ → EuclideanSpace ℝ ι}
    (hlin : ∀ᶠ l : ℝ in atTop,
      elemAct ψ (zStar l) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) P (zStar l) + r l)
    (heq : ∀ᶠ l : ℝ in atTop,
      dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l) ψ (zStar l) = c • zStar l) :
    ∀ᶠ l : ℝ in atTop, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Wc * P - c • 1) (zStar l) +
      l • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Wv * P) (zStar l) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wc (r l) +
      l • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Wv (r l) + (hc + l • hv) = 0 := by
  filter_upwards [hlin, heq] with l hlin_l heq_l
  rw [dsrLayer_apply, scalarAffineMap_apply, scalarAffineMap_apply, hlin_l, map_add, map_add,
    map_smul, add_apply, add_apply, smul_apply, smul_apply, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← sub_eq_zero] at heq_l
  rw [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self]
  convert heq_l using 1; abel

/-- Neural ODE exact limit `-(Wv * P)⁻¹ hv` (`r → 0`) and `O(1)` bound (`‖r‖ = O(1)`) for degree-1
activations. -/
theorem node_equilibrium_degree_one_asymp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv P : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ}
    {zStar r : ℝ → EuclideanSpace ℝ ι} (hunit : IsUnit (Wv * P))
    (hlin : ∀ᶠ l : ℝ in atTop,
      elemAct ψ (zStar l) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) P (zStar l) + r l)
    (heq : ∀ᶠ l : ℝ in atTop,
      dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l) ψ (zStar l) = 0) :
    (Tendsto r atTop (𝓝 0) →
        Tendsto zStar atTop (𝓝 (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Wv * P)⁻¹ hv)))) ∧
      ((fun l : ℝ ↦ ‖r l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) →
        (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :=
  affine_linear_residual_asymp _ (Wv * P) Wc Wv hc hv hunit
    (dsrLayer_linear_eq Wc Wv P hc hv 0 hlin (heq.mono fun _ hl ↦ by simpa using hl))

/-- Discrete-time RNN exact limit `-(Wv * P)⁻¹ hv` (`r → 0`) and `O(1)` bound (`‖r‖ = O(1)`) for
degree-1 activations. -/
theorem rnn_fixedPoint_degree_one_asymp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv P : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ}
    {zStar r : ℝ → EuclideanSpace ℝ ι} (hunit : IsUnit (Wv * P))
    (hlin : ∀ᶠ l : ℝ in atTop,
      elemAct ψ (zStar l) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) P (zStar l) + r l)
    (hfp : ∀ᶠ l : ℝ in atTop,
      dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l) ψ (zStar l) = zStar l) :
    (Tendsto r atTop (𝓝 0) →
        Tendsto zStar atTop (𝓝 (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Wv * P)⁻¹ hv)))) ∧
      ((fun l : ℝ ↦ ‖r l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) →
        (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :=
  affine_linear_residual_asymp _ (Wv * P) Wc Wv hc hv hunit
    (dsrLayer_linear_eq Wc Wv P hc hv 1 hlin (hfp.mono fun _ hl ↦ by simpa using hl))

/-! ### 4. Dynamical-to-Feature Forcing, Theorem 1, Benchmarks, and Sharpness Counterexamples -/

private lemma l2_opNorm_dsrJacobian_le {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    {ψ : ℝ → ℝ} {M' : ℝ} (hM' : ∀ u : ℝ, |deriv ψ u| ≤ M') (z : EuclideanSpace ℝ ι) :
    ‖dsrJacobian W ψ z‖ ≤ ‖W‖ * M' := by
  have hM'0 : 0 ≤ M' := (abs_nonneg (deriv ψ 0)).trans (hM' 0)
  rw [dsrJacobian_apply, ← Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.spectralNorm_mul_le W _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg W))
  rw [Matrix.spectralNorm_le_iff hM'0]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM'0 (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((Matrix.diagonal fun j ↦ deriv ψ (z.ofLp j)).toEuclideanLin x).ofLp i =
      deriv ψ (z.ofLp i) * x.ofLp i := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by simpa [abs_of_nonneg hM'0] using hM' (z.ofLp i))) (sq_nonneg _)

/-- Dynamical-to-feature forcing: `‖J_θ(g(p), z(p))‖ = Θ(p^n)` (`n > 0`)
forces `p^n = O(|g(p)|)` and `|g(p)| → ∞` (and `|g(p)| = Θ(p^n)` under coercivity). -/
theorem feature_isTheta_of_jacobian_isTheta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) {ψ : ℝ → ℝ} {g : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ ι} {M' n : ℝ}
    (hM' : ∀ u : ℝ, |deriv ψ u| ≤ M') (hn : 0 < n)
    (hJ : (fun p : ℝ ↦ ‖affineDsrJacobian Wc Wv ψ (g p) (z p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ n)) :
    (fun p : ℝ ↦ p ^ n) =O[atTop] g ∧ Tendsto (fun p : ℝ ↦ |g p|) atTop atTop ∧
      (∀ {c : ℝ}, 0 < c → (∀ᶠ p : ℝ in atTop, ∀ v : EuclideanSpace ℝ ι, c * |g p| * ‖v‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ (g p) (z p)) v‖) →
        (fun p : ℝ ↦ |g p|) =Θ[atTop] (fun p : ℝ ↦ p ^ n)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hJ.2.exists_pos; rw [isBigOWith_iff] at hC₁
  have hpow_top : Tendsto (fun p : ℝ ↦ p ^ n) atTop atTop := tendsto_rpow_atTop hn
  have hlower : (fun p : ℝ ↦ p ^ n) =O[atTop] g := by
    refine isBigO_iff.mpr ⟨2 * C₁ * ‖Wv‖ * M' + 1, ?_⟩
    filter_upwards [hC₁, eventually_ge_atTop (1 : ℝ),
      hpow_top.eventually_ge_atTop (2 * (C₁ * (‖Wc‖ * M')))] with p hp hp1 hp_big
    have hpn_pos : 0 < p ^ n := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp1) n
    rw [Real.norm_of_nonneg hpn_pos.le, Real.norm_eq_abs]
    have hJ_up : ‖affineDsrJacobian Wc Wv ψ (g p) (z p)‖ ≤ ‖Wc‖ * M' + |g p| * (‖Wv‖ * M') := by
      rw [affineDsrJacobian_eq_add_smul]; refine (norm_add_le _ _).trans ?_
      rw [← Matrix.spectralNorm_eq_l2OpNorm (g p • _), Matrix.spectralNorm_smul,
        Matrix.spectralNorm_eq_l2OpNorm]
      exact add_le_add (l2_opNorm_dsrJacobian_le Wc hM' (z p))
        (mul_le_mul_of_nonneg_left (l2_opNorm_dsrJacobian_le Wv hM' (z p)) (abs_nonneg _))
    rw [Real.norm_of_nonneg hpn_pos.le, norm_norm] at hp
    have := hp.trans (mul_le_mul_of_nonneg_left hJ_up hC₁_pos.le)
    nlinarith [abs_nonneg (g p), (abs_nonneg (deriv ψ 0)).trans (hM' 0)]
  have hg_top : Tendsto (fun p : ℝ ↦ |g p|) atTop atTop := by
    obtain ⟨K, hK_pos, hK⟩ := hlower.exists_pos; rw [isBigOWith_iff] at hK
    refine tendsto_atTop_mono' atTop ?_ (hpow_top.const_mul_atTop (inv_pos.mpr hK_pos))
    filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with p hp hp0
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp0 n).le, Real.norm_eq_abs] at hp
    exact (inv_mul_le_iff₀ hK_pos).mpr hp
  refine ⟨hlower, hg_top, fun {c} hc hcoerc ↦ ⟨(isBigO_iff.mpr ⟨c⁻¹, ?_⟩).trans hJ.1,
    hlower.norm_right⟩⟩
  have hne_ι : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    obtain ⟨p, hp1, hp⟩ := ((eventually_ge_atTop (1 : ℝ)).and hC₁).exists
    have hzero : affineDsrJacobian Wc Wv ψ (g p) (z p) = 0 := by ext i; exact hempty.elim i
    have hpn_pos : 0 < p ^ n := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp1) n
    rw [hzero, norm_zero, norm_zero, mul_zero, Real.norm_of_nonneg hpn_pos.le] at hp; linarith
  obtain ⟨i₀⟩ := hne_ι; let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  filter_upwards [hcoerc] with p hp
  have h1 := hp e₀; have h2 := norm_toEuclideanCLM_le (affineDsrJacobian Wc Wv ψ (g p) (z p)) e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀, mul_one] at h1 h2; rw [Real.norm_of_nonneg (abs_nonneg _), norm_norm]
  exact (le_inv_mul_iff₀ hc).mpr (h1.trans h2)

/-- **Theorem 1: Asymptotic entanglement in affine feature mappings**: for `0 < m` and
`‖xTrue(p)‖ = Θ(p^m)`, bounded (`O(log l)` with
polynomially bounded `g(p) → ∞`) or degree-1 (`O(1)` with `g(p) → ∞`) affine DSR fixed points
satisfy `‖z*(g(p))‖ = o(p^m)` and `‖xTrue(p) - z*(g(p))‖ = Θ(p^m) → ∞`. -/
theorem theorem_1_asymptotic_entanglement {ι : Type*} [Fintype ι]
    {xTrue zStar : ℝ → EuclideanSpace ℝ ι} {g : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (htrue : (fun p : ℝ ↦ ‖xTrue p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ m))
    (hmodel : ((fun l : ℝ ↦ ‖zStar l‖) =O[atTop] Real.log ∧ Tendsto g atTop atTop ∧
        ∃ K : ℝ, 0 < K ∧ (fun p : ℝ ↦ |g p|) =O[atTop] (fun p : ℝ ↦ p ^ K)) ∨
      ((fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧ Tendsto g atTop atTop)) :
    (fun p : ℝ ↦ ‖zStar (g p)‖) =o[atTop] (fun p : ℝ ↦ p ^ m) ∧
      ¬ ((fun p : ℝ ↦ ‖zStar (g p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ m)) ∧
      (fun p : ℝ ↦ ‖xTrue p - zStar (g p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ m) ∧
      Tendsto (fun p : ℝ ↦ ‖xTrue p - zStar (g p)‖) atTop atTop := by
  have ho : (fun p : ℝ ↦ ‖zStar (g p)‖) =o[atTop] (fun p : ℝ ↦ p ^ m) := by
    rcases hmodel with ⟨hz_log, hg_top, K, _, hg_poly⟩ | ⟨hz_one, hg_top⟩
    · obtain ⟨C, hC_pos, hC⟩ := hg_poly.exists_pos; rw [isBigOWith_iff] at hC
      refine ((hz_log.comp_tendsto hg_top).trans (isBigO_iff.mpr ⟨|Real.log C| + K, ?_⟩))
        |>.trans_isLittleO (isLittleO_log_rpow_atTop hm)
      filter_upwards [hg_top.eventually_ge_atTop 1, hC,
        eventually_ge_atTop (Real.exp 1)] with p hgp1 hgp_le hp_exp
      have hp_pos : 0 < p := (Real.exp_pos 1).trans_le hp_exp
      have hlog_p1 : 1 ≤ Real.log p := by simpa using Real.log_le_log (Real.exp_pos 1) hp_exp
      have hgp_pos : 0 < g p := zero_lt_one.trans_le hgp1
      have hpk_pos : 0 < p ^ K := Real.rpow_pos_of_pos hp_pos K
      have hgp_le' : g p ≤ C * p ^ K := by
        simpa [Real.norm_of_nonneg (abs_nonneg _), abs_of_pos hgp_pos,
          Real.norm_of_nonneg hpk_pos.le] using hgp_le
      have hlog_le := (Real.log_le_log hgp_pos hgp_le').trans_eq
        (by rw [Real.log_mul hC_pos.ne' hpk_pos.ne', Real.log_rpow hp_pos])
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (Real.log_nonneg hgp1),
        Real.norm_of_nonneg (zero_le_one.trans hlog_p1)]
      nlinarith [le_abs_self (Real.log C), abs_nonneg (Real.log C)]
    · refine (hz_one.comp_tendsto hg_top).trans_isLittleO (isLittleO_iff.mpr fun ε hε ↦ ?_)
      filter_upwards [(tendsto_rpow_atTop hm).eventually_ge_atTop ε⁻¹,
        eventually_gt_atTop (0 : ℝ)] with p hp hp0
      dsimp only [Function.comp_apply]
      rw [norm_one, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp0 m).le]
      exact (inv_le_iff_one_le_mul₀' hε).mp hp
  have hnot_theta : ¬ ((fun p : ℝ ↦ ‖zStar (g p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ m)) := fun hth ↦ by
    obtain ⟨p, hp1, hle⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      ((hth.2.trans_isLittleO ho).bound (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hpm : 0 < p ^ m := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp1) m
    rw [Real.norm_of_nonneg hpm.le] at hle; linarith
  obtain ⟨C, hC_pos, hC⟩ := htrue.2.exists_pos; rw [isBigOWith_iff] at hC
  have herr_lower : ∀ᶠ p : ℝ in atTop, (2 * C)⁻¹ * p ^ m ≤ ‖xTrue p - zStar (g p)‖ := by
    filter_upwards [hC, ho.bound (show 0 < (2 * C)⁻¹ by positivity),
      eventually_gt_atTop (0 : ℝ)] with p hxp hzp hp0
    have hpm : 0 < p ^ m := Real.rpow_pos_of_pos hp0 m
    rw [Real.norm_of_nonneg hpm.le, norm_norm] at hxp hzp
    have hhalf : C⁻¹ * p ^ m - (2 * C)⁻¹ * p ^ m = (2 * C)⁻¹ * p ^ m := by
      field_simp [hC_pos.ne']; ring
    linarith [(inv_mul_le_iff₀ hC_pos).mpr hxp, norm_sub_norm_le (xTrue p) (zStar (g p))]
  refine ⟨ho, hnot_theta, ?_,
    tendsto_atTop_mono' atTop herr_lower ((tendsto_rpow_atTop hm).const_mul_atTop (by positivity))⟩
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp htrue.1; obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp ho.isBigO
  refine isTheta_rpow_of_bounds (c₁ := (2 * C)⁻¹) (c₂ := |C₁| + |C₂|) (by positivity) ?_
  filter_upwards [herr_lower, hC₁, hC₂, eventually_gt_atTop (0 : ℝ)] with p hl hp₁ hp₂ hp0
  have hpm : 0 < p ^ m := Real.rpow_pos_of_pos hp0 m
  rw [norm_norm, Real.norm_of_nonneg hpm.le] at hp₁ hp₂
  exact ⟨hl, (norm_sub_le _ _).trans (by nlinarith [le_abs_self C₁, le_abs_self C₂])⟩

/-- Instantiation of Theorem 1 on the supercritical pitchfork normal form (`m = 1/2 ≠ 1 = n`). -/
theorem pitchfork_asymptotic_entanglement {zStar : ℝ → EuclideanSpace ℝ (Fin 1)} {g : ℝ → ℝ}
    (hmodel : ((fun l : ℝ ↦ ‖zStar l‖) =O[atTop] Real.log ∧ Tendsto g atTop atTop ∧
        ∃ K : ℝ, 0 < K ∧ (fun p : ℝ ↦ |g p|) =O[atTop] (fun p : ℝ ↦ p ^ K)) ∨
      ((fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧ Tendsto g atTop atTop)) :
    (∀ p : ℝ, 0 ≤ p → pitchforkField p (pitchforkPosEq p) = 0) ∧
      (fun p : ℝ ↦ ‖pitchforkJacobian p (pitchforkPosEq p)‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ (1 : ℝ)) ∧
      (fun p : ℝ ↦ ‖pitchforkPosEq p - zStar (g p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ (1 / 2 : ℝ)) ∧
      Tendsto (fun p : ℝ ↦ ‖pitchforkPosEq p - zStar (g p)‖) atTop atTop := by
  obtain ⟨heq, hx, hJ⟩ := pitchfork_equilibrium_and_decoupled_scaling
  obtain ⟨-, -, herr_th, herr_top⟩ :=
    theorem_1_asymptotic_entanglement (by norm_num : (0 : ℝ) < 1 / 2) hx hmodel
  exact ⟨heq, hJ, herr_th, herr_top⟩

/-- Instantiation of Theorem 1 on the planar Selkov glycolysis oscillator (`m = 1 ≠ 2 = n`). -/
theorem selkov_asymptotic_entanglement {a : ℝ} (ha : 0 < a)
    {zStar : ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ}
    (hmodel : ((fun l : ℝ ↦ ‖zStar l‖) =O[atTop] Real.log ∧ Tendsto g atTop atTop ∧
        ∃ K : ℝ, 0 < K ∧ (fun p : ℝ ↦ |g p|) =O[atTop] (fun p : ℝ ↦ p ^ K)) ∨
      ((fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧ Tendsto g atTop atTop)) :
    (∀ b : ℝ, selkovField a b (selkovEq a b) = 0) ∧
      (fun b : ℝ ↦ ‖selkovJacobian a (selkovEq a b)‖) =Θ[atTop] (fun b : ℝ ↦ b ^ (2 : ℝ)) ∧
      (fun b : ℝ ↦ ‖selkovEq a b - zStar (g b)‖) =Θ[atTop] (fun b : ℝ ↦ b ^ (1 : ℝ)) ∧
      Tendsto (fun b : ℝ ↦ ‖selkovEq a b - zStar (g b)‖) atTop atTop := by
  obtain ⟨heq, hx, hJ⟩ := selkov_equilibrium_and_decoupled_scaling ha
  obtain ⟨-, -, herr_th, herr_top⟩ := theorem_1_asymptotic_entanglement zero_lt_one hx hmodel
  exact ⟨heq, hJ, herr_th, herr_top⟩

private def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private def mat1 (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := a • 1
private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by simp [vec1, norm_smul]
private lemma l2_opNorm_mat1 (a : ℝ) : ‖mat1 a‖ = |a| := by
  rw [mat1, Matrix.l2_opNorm_smul_one, Real.norm_eq_abs]

private lemma dsrLayer_vec1 (wc wv hc hv l u : ℝ) (ψ : ℝ → ℝ) :
    dsrLayer (scalarAffineMap (mat1 wc) (mat1 wv) l) (scalarAffineMap (vec1 hc) (vec1 hv) l)
      ψ (vec1 u) = vec1 ((wc + l * wv) * ψ u + (hc + l * hv)) := by
  have hact : elemAct ψ (vec1 u) = vec1 (ψ u) := by ext i; fin_cases i; simp [vec1]
  rw [dsrLayer_apply, scalarAffineMap_apply, scalarAffineMap_apply, hact]
  simp only [vec1, mat1, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self,
    smul_smul]; module

private lemma affineDsrJacobian_vec1 (wc wv l u : ℝ) (ψ : ℝ → ℝ) :
    affineDsrJacobian (mat1 wc) (mat1 wv) ψ l (vec1 u) = mat1 ((wc + l * wv) * deriv ψ u) := by
  ext i j; fin_cases i; fin_cases j; simp [affineDsrJacobian_apply, mat1, vec1, Matrix.mul_apply]

private lemma hasFDerivAt_vec1 (d : ℝ) {ϕ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hϕ : HasDerivAt ϕ d (x.ofLp (0 : Fin 1))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ vec1 (ϕ (y.ofLp (0 : Fin 1))))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (mat1 d)) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  refine ((hϕ.hasFDerivAt.comp x p0.hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
  ext v i; fin_cases i; simp [p0, mat1]; ring

private lemma hasDerivAt_real_tanh (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  rw [show Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u)
    (Real.cosh_pos u).ne').congr_deriv (by rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq u])

private lemma abs_real_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 :=
  (abs_lt.mpr ⟨Real.neg_one_lt_tanh u, Real.tanh_lt_one u⟩).le

private lemma exp_tanh_identities (p : ℝ) :
    (-2 + (Real.exp (2 * p) - 1) * -1) * Real.tanh p + (0 + (Real.exp (2 * p) - 1) * 1) = 0 ∧
      (-2 + (Real.exp (2 * p) - 1) * -1) * (1 / Real.cosh p ^ 2) =
        -(4 * Real.exp (2 * p) / (Real.exp (2 * p) + 1)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add, Real.exp_neg]
  have hexp : Real.exp p ≠ 0 := (Real.exp_pos p).ne'
  have h1 : Real.exp p + (Real.exp p)⁻¹ ≠ 0 := by positivity
  have h2 : Real.exp p * Real.exp p + 1 ≠ 0 := by positivity
  exact ⟨by field_simp [hexp, h1]; ring, by field_simp [hexp, h1, h2]; ring⟩

/-- **Errata Counterexample 1 (`main.tex:217`, `m = 0 ≠ 1 = n`)**: for `ẋ = (1 + p)(1 - x)` with
`x*(p) = 1`, an affine DSR model (`ψ = Real.tanh`, `g = id`) matches both `‖z*(g(p))‖ = Θ(p^0)` and
`‖J_θ(g(p), z*(g(p)))‖ = Θ(p^1)` with `x*(p) = z*(g(p))`. -/
theorem counterexample_thm1_nonpos_m :
    ∃ (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (J₀ J₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (xTrue zStar : ℝ → EuclideanSpace ℝ (Fin 1)) (Wc Wv : Matrix (Fin 1) (Fin 1) ℝ)
      (hc hv : EuclideanSpace ℝ (Fin 1)) (g : ℝ → ℝ), Injective g ∧ (∀ u : ℝ, |Real.tanh u| ≤ 1) ∧
      (∀ p x, HasFDerivAt (affineParamField f₀ f₁ p)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (affineParamJacobian J₀ J₁ p x)) x) ∧
      (∀ p : ℝ, affineParamField f₀ f₁ p (xTrue p) = 0) ∧
      (fun p : ℝ ↦ ‖xTrue p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ (0 : ℝ)) ∧
      (fun p : ℝ ↦ ‖affineParamJacobian J₀ J₁ p (xTrue p)‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ (1 : ℝ)) ∧
      (∀ l : ℝ, dsrLayer (scalarAffineMap Wc Wv l) (scalarAffineMap hc hv l)
        Real.tanh (zStar l) = 0) ∧
      (fun p : ℝ ↦ ‖affineDsrJacobian Wc Wv Real.tanh (g p) (zStar (g p))‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ (1 : ℝ)) ∧ ∀ p : ℝ, xTrue p = zStar (g p) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ vec1 (1 - x.ofLp (0 : Fin 1))
  let Jc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 (-1)
  let c1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 1
  refine ⟨f, f, Jc, Jc, c1, c1, mat1 (-1), mat1 (-1), vec1 (Real.tanh 1), vec1 (Real.tanh 1), id,
    injective_id, abs_real_tanh_le_one, fun p x ↦ ?_, fun p ↦ ?_, ?_, ?_, fun l ↦ ?_, ?_,
    fun _ ↦ rfl⟩
  · have hf := hasFDerivAt_vec1 (-1) (((hasDerivAt_const (x.ofLp (0 : Fin 1)) (1 : ℝ)).sub
      (hasDerivAt_id (x.ofLp (0 : Fin 1)))).congr_deriv (by ring))
    exact hasFDerivAt_affineParamField p hf hf
  · ext i; fin_cases i; simp [f, c1, vec1]
  · exact Filter.EventuallyEq.isTheta (Eventually.of_forall fun p ↦ by simp [c1, norm_vec1])
  · refine isTheta_rpow_of_bounds (c₁ := 1) (c₂ := 2) zero_lt_one ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hJ : affineParamJacobian Jc Jc p (c1 p) = mat1 (-(1 + p)) := by
      ext i j; simp [Jc, mat1]; ring
    rw [hJ, l2_opNorm_mat1, Real.rpow_one, abs_neg, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [dsrLayer_vec1, show (-1 + l * -1) * Real.tanh 1 + (Real.tanh 1 + l * Real.tanh 1) = 0
      by ring, vec1, zero_smul]
  · set κ : ℝ := 1 / Real.cosh 1 ^ 2; have hκ : 0 < κ := by positivity
    refine isTheta_rpow_of_bounds (c₁ := κ) (c₂ := 2 * κ) hκ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hneg : (-1 + p * -1) * κ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
    dsimp only [id, c1]; rw [affineDsrJacobian_vec1, (hasDerivAt_real_tanh 1).deriv, l2_opNorm_mat1,
      Real.rpow_one, abs_of_nonpos hneg]
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Errata Counterexample 2 (`main.tex:217, 634`, `m = 1 > 0`, `n = 0`, `g(p) = e^{2p} - 1`)**:
for `ẋ = -2x + 2p`, an affine DSR model (`ψ = Real.tanh`) coupled via injective `g(p) = e^{2p} - 1`
matches both `‖z*(g(p))‖ = Θ(p^1)` and `‖J_θ(g(p), z*(g(p)))‖ = Θ(p^0)` with `x*(p) = z*(g(p))`. -/
theorem counterexample_thm1_exp_feature :
    ∃ (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (J₀ J₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (xTrue zStar : ℝ → EuclideanSpace ℝ (Fin 1)) (Wc Wv : Matrix (Fin 1) (Fin 1) ℝ)
      (hc hv : EuclideanSpace ℝ (Fin 1)) (g : ℝ → ℝ), Injective g ∧ Tendsto g atTop atTop ∧
      (∀ u : ℝ, |Real.tanh u| ≤ 1) ∧
      (∀ p x, HasFDerivAt (affineParamField f₀ f₁ p)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (affineParamJacobian J₀ J₁ p x)) x) ∧
      (∀ p : ℝ, affineParamField f₀ f₁ p (xTrue p) = 0) ∧
      (fun p : ℝ ↦ ‖xTrue p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ (1 : ℝ)) ∧
      (fun p : ℝ ↦ ‖affineParamJacobian J₀ J₁ p (xTrue p)‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ (0 : ℝ)) ∧
      (∀ p : ℝ, dsrLayer (scalarAffineMap Wc Wv (g p)) (scalarAffineMap hc hv (g p))
        Real.tanh (zStar (g p)) = 0) ∧
      (fun p : ℝ ↦ ‖affineDsrJacobian Wc Wv Real.tanh (g p) (zStar (g p))‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ (0 : ℝ)) ∧ ∀ p : ℝ, xTrue p = zStar (g p) := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ vec1 (-2 * x.ofLp (0 : Fin 1))
  let f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 2
  let J₀ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ mat1 (-2)
  let J₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let xTrue : ℝ → EuclideanSpace ℝ (Fin 1) := vec1
  let zStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun l ↦ vec1 (Real.log (1 + l) / 2)
  let g : ℝ → ℝ := fun p ↦ Real.exp (2 * p) - 1
  have hzg : ∀ p : ℝ, xTrue p = zStar (g p) := fun p ↦ by simp [xTrue, zStar, g]
  refine ⟨f₀, f₁, J₀, J₁, xTrue, zStar, mat1 (-2), mat1 (-1), vec1 0, vec1 1, g,
    fun p₁ p₂ heq ↦ by
      have : 2 * p₁ = 2 * p₂ := Real.exp_injective (by dsimp [g] at heq; linarith)
      linarith,
    tendsto_atTop_add_const_right atTop (-1)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)),
    abs_real_tanh_le_one, fun p x ↦ ?_, fun p ↦ ?_, ?_, ?_, fun p ↦ ?_, ?_, hzg⟩
  · have hf₀ := hasFDerivAt_vec1 (-2)
      (((hasDerivAt_id (x.ofLp (0 : Fin 1))).const_mul (-2)).congr_deriv (by ring))
    exact hasFDerivAt_affineParamField p hf₀
      ((hasFDerivAt_const (vec1 2) x).congr_fderiv (map_zero _).symm)
  · ext i; fin_cases i; simp [f₀, f₁, xTrue, vec1]; ring
  · refine Filter.EventuallyEq.isTheta ((eventually_ge_atTop (0 : ℝ)).mono fun p hp ↦ ?_)
    dsimp only [xTrue]; rw [norm_vec1, abs_of_nonneg hp, Real.rpow_one]
  · refine isTheta_rpow_of_bounds (c₁ := 2) (c₂ := 2) zero_lt_two ?_
    filter_upwards with p; simp [affineParamJacobian_apply, J₀, J₁, l2_opNorm_mat1]
  · rw [← hzg p, dsrLayer_vec1, (exp_tanh_identities p).1, vec1, zero_smul]
  · refine isTheta_rpow_of_bounds (c₁ := 2) (c₂ := 4) zero_lt_two ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
    have hexp1 : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by linarith)
    rw [← hzg p, affineDsrJacobian_vec1, (hasDerivAt_real_tanh p).deriv, l2_opNorm_mat1,
      (exp_tanh_identities p).2, abs_neg, abs_of_nonneg (by positivity), Real.rpow_zero, mul_one,
      mul_one, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by linarith, by linarith⟩

/-! ### 5. Corollary 1.1: Boundary Taylor Divergence and Isolated-Crossing Sharpness -/

/-- **Corollary 1.1: Analytic boundary Taylor divergence**: real-analytic `xTrue` and `zModel`
on preconnected `U ⊇ [pMax, ∞)`
matching to first order at `pMax` with `‖xTrue(p)‖ = Θ(p^m)` vs. `‖zModel(p)‖ = o(p^m)` diverge at
a smallest order `κ ≥ 2` with `‖zModel(pMax + Δp) - xTrue(pMax + Δp)‖ = Θ(Δp^κ)` as `Δp → 0⁺`. -/
theorem cor_1_1_boundary_divergence {ι : Type*} [Fintype ι]
    {xTrue zModel : ℝ → EuclideanSpace ℝ ι} {U : Set ℝ} {pMax m : ℝ}
    (hx_an : AnalyticOnNhd ℝ xTrue U) (hz_an : AnalyticOnNhd ℝ zModel U)
    (hU : IsPreconnected U) (hIci : Ici pMax ⊆ U)
    (hval : zModel pMax = xTrue pMax) (hderiv : deriv zModel pMax = deriv xTrue pMax)
    (hx_scale : (fun p : ℝ ↦ ‖xTrue p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ m))
    (hz_scale : (fun p : ℝ ↦ ‖zModel p‖) =o[atTop] (fun p : ℝ ↦ p ^ m)) :
    ¬ (zModel =ᶠ[𝓝 pMax] xTrue) ∧
      (∃ κ : ℕ, 2 ≤ κ ∧ iteratedDeriv κ (fun p ↦ zModel p - xTrue p) pMax ≠ 0 ∧
        (∀ j < κ, iteratedDeriv j (fun p ↦ zModel p - xTrue p) pMax = 0) ∧
        (fun Δp : ℝ ↦ ‖zModel (pMax + Δp) - xTrue (pMax + Δp)‖) =Θ[𝓝[>] 0]
          (fun Δp : ℝ ↦ Δp ^ κ)) ∧
      (∃ δ > 0, ∀ Δp ∈ Ioo 0 δ, 0 < ‖zModel (pMax + Δp) - xTrue (pMax + Δp)‖) ∧
      ∀ Δp > 0, ∃ q ∈ Ioo pMax (pMax + Δp), 0 < ‖zModel q - xTrue q‖ := by
  have hpMax : pMax ∈ U := hIci (le_rfl : pMax ∈ Ici pMax)
  have hnot_ev : ¬ (zModel =ᶠ[𝓝 pMax] xTrue) := fun hev ↦ by
    have heqU := hz_an.eqOn_of_preconnected_of_eventuallyEq hx_an hU hpMax hev
    have heq_top : (fun p : ℝ ↦ ‖xTrue p‖) =ᶠ[atTop] (fun p : ℝ ↦ ‖zModel p‖) :=
      (eventually_ge_atTop pMax).mono fun p hp ↦ by dsimp only; rw [heqU (hIci hp)]
    obtain ⟨p, hp1, hle⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (((hx_scale.2.trans heq_top.isBigO).trans_isLittleO hz_scale).bound
        (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hpm : 0 < p ^ m := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp1) m
    rw [Real.norm_of_nonneg hpm.le] at hle; linarith
  set d : ℝ → EuclideanSpace ℝ ι := fun p ↦ zModel p - xTrue p
  have hd_an : AnalyticAt ℝ d pMax := (hz_an pMax hpMax).sub (hx_an pMax hpMax)
  have hne_top : analyticOrderAt d pMax ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    exact fun hd0 ↦ hnot_ev (hd0.mono fun _ hp ↦ sub_eq_zero.mp hp)
  set κ : ℕ := analyticOrderNatAt d pMax
  have hκ_cast : analyticOrderAt d pMax = (κ : ℕ∞) := (Nat.cast_analyticOrderNatAt hne_top).symm
  have hd0 : iteratedDeriv 0 d pMax = 0 := by simp [d, hval]
  have hd_has : HasDerivAt d (deriv zModel pMax - deriv xTrue pMax) pMax :=
    (hz_an pMax hpMax).differentiableAt.hasDerivAt.sub
      (hx_an pMax hpMax).differentiableAt.hasDerivAt
  have hd1 : iteratedDeriv 1 d pMax = 0 := by rw [iteratedDeriv_one, hd_has.deriv, hderiv, sub_self]
  have hκ_ge2 : 2 ≤ κ := by
    have hle_enat : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt d pMax := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd_an]
      intro i hi; interval_cases i <;> assumption
    rw [hκ_cast] at hle_enat; exact Nat.cast_le.mp hle_enat
  obtain ⟨hlow_zero, hκ_ne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hd_an).mp hκ_cast
  have hshift : Tendsto (fun Δp : ℝ ↦ pMax + Δp) (𝓝[>] 0) (𝓝 pMax) := by
    have hc : Tendsto (fun Δp : ℝ ↦ pMax + Δp) (𝓝 0) (𝓝 (pMax + 0)) :=
      (tendsto_const_nhds (x := pMax)).add tendsto_id
    rw [add_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hd_raw := (hd_an.isTheta_pow_sub hne_top).comp_tendsto hshift
  have hsub : ∀ Δp : ℝ,
      ((fun p : ℝ ↦ (p - pMax) ^ analyticOrderNatAt d pMax) ∘ fun Δp ↦ pMax + Δp) Δp = Δp ^ κ :=
    fun Δp ↦ by dsimp only [Function.comp_apply]; rw [add_sub_cancel_left]
  have hnorm_theta : (fun Δp : ℝ ↦ ‖d (pMax + Δp)‖) =Θ[𝓝[>] 0] (fun Δp : ℝ ↦ Δp ^ κ) :=
    ⟨(hd_raw.1.congr (fun _ ↦ rfl) hsub).norm_left, (hd_raw.2.congr hsub (fun _ ↦ rfl)).norm_right⟩
  obtain ⟨C, hC_pos, hC⟩ := hnorm_theta.2.exists_pos
  rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  have hδ_pos_on : ∀ Δp ∈ Ioo 0 δ, 0 < ‖d (pMax + Δp)‖ := fun Δp hΔp ↦ by
    have hdist : dist Δp 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hΔp.1]; exact hΔp.2
    have hpow := hδ hdist hΔp.1; have hΔp_pow : 0 < Δp ^ κ := pow_pos hΔp.1 κ
    rw [Real.norm_of_nonneg hΔp_pow.le, norm_norm] at hpow
    exact pos_of_mul_pos_right (hΔp_pow.trans_le hpow) hC_pos.le
  refine ⟨hnot_ev, ⟨κ, hκ_ge2, hκ_ne, hlow_zero, hnorm_theta⟩, ⟨δ, hδ_pos, hδ_pos_on⟩,
    fun Δp hΔp ↦ ?_⟩
  set η : ℝ := min (δ / 2) (Δp / 2); have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hΔp)
  exact ⟨pMax + η, ⟨by linarith, by linarith [min_le_right (δ / 2) (Δp / 2)]⟩,
    hδ_pos_on η ⟨hη_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩⟩

private def cubicTrueScalar (p : ℝ) : ℝ :=
  1 + 1 / 2 * (p - 1) - 2 / 3 * (p - 1) ^ 2 + 1 / 2 * (p - 1) ^ 3
private def cubicDerivScalar (p : ℝ) : ℝ := 1 / 2 - 4 / 3 * (p - 1) + 3 / 2 * (p - 1) ^ 2

private lemma hasDerivAt_cubicTrueScalar (p : ℝ) :
    HasDerivAt cubicTrueScalar (cubicDerivScalar p) p := by
  unfold cubicTrueScalar cubicDerivScalar
  have hs : HasDerivAt (fun x : ℝ ↦ x - 1) 1 p := (hasDerivAt_id p).sub_const 1
  exact ((((hasDerivAt_const p (1 : ℝ)).add (hs.const_mul (1 / 2 : ℝ))).sub
    ((hs.pow 2).const_mul (2 / 3 : ℝ))).add ((hs.pow 3).const_mul (1 / 2 : ℝ))).congr_deriv
    (by ring)

private lemma cubicDerivScalar_ge (p : ℝ) : 11 / 54 ≤ cubicDerivScalar p := by
  unfold cubicDerivScalar; nlinarith [sq_nonneg (p - 1 - 4 / 9)]

private lemma cubicTrueScalar_bijective : Bijective cubicTrueScalar := by
  have hmono : StrictMono cubicTrueScalar := strictMono_of_deriv_pos fun p ↦
    (hasDerivAt_cubicTrueScalar p).deriv.symm ▸ (by linarith [cubicDerivScalar_ge p])
  refine ⟨hmono.injective, fun y ↦ ?_⟩
  set pLo : ℝ := min 1 (1 + 54 / 11 * (y - 1)); set pHi : ℝ := max 1 (1 + 54 / 11 * (y - 1))
  have hlo : cubicTrueScalar pLo ≤ y := by
    have : 0 ≤ 1 / 2 * (pLo - 1 - 2 / 3) ^ 2 + 7 / 54 := by positivity
    unfold cubicTrueScalar
    nlinarith [min_le_left 1 (1 + 54 / 11 * (y - 1)), min_le_right 1 (1 + 54 / 11 * (y - 1))]
  have hhi : y ≤ cubicTrueScalar pHi := by
    have : 0 ≤ 1 / 2 * (pHi - 1 - 2 / 3) ^ 2 + 7 / 54 := by positivity
    unfold cubicTrueScalar
    nlinarith [le_max_left 1 (1 + 54 / 11 * (y - 1)), le_max_right 1 (1 + 54 / 11 * (y - 1))]
  obtain ⟨p, -, hp⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
    (Differentiable.continuous fun x ↦ (hasDerivAt_cubicTrueScalar x).differentiableAt).continuousOn
    ⟨hlo, hhi⟩
  exact ⟨p, hp⟩

private lemma cubicTrueScalar_bounds {p : ℝ} (hp : 4 ≤ p) :
    (1 / 8 : ℝ) * p ^ 3 ≤ cubicTrueScalar p ∧ cubicTrueScalar p ≤ 1 * p ^ 3 ∧
      (1 / 16 : ℝ) * p ≤ cubicTrueScalar p / cubicDerivScalar p ∧
      cubicTrueScalar p / cubicDerivScalar p ≤ 1 * p := by
  have hcd : 0 < cubicDerivScalar p := by linarith [cubicDerivScalar_ge p]
  refine ⟨by unfold cubicTrueScalar; nlinarith [sq_nonneg (p - 4)],
    by unfold cubicTrueScalar; nlinarith [sq_nonneg (p - 4)], ?_, ?_⟩
  · rw [le_div_iff₀ hcd]; unfold cubicTrueScalar cubicDerivScalar; nlinarith [sq_nonneg (p - 4)]
  · rw [div_le_iff₀ hcd]; unfold cubicTrueScalar cubicDerivScalar; nlinarith [sq_nonneg (p - 4)]

/-- **Errata Counterexample 3 (`main.tex:223`, isolated crossing at finite `Δp₀ = 1`)**: there
exist a smooth 1D affine-in-`p` ODE (`‖xTrue(p)‖ = Θ(p^3)`, `‖J_true(p)‖ = Θ(p^1)`) and a
continuous-time ReLU DSR model (`l(p) = p`, `σ_min(J_model(p)) ≥ p` on `(0, ∞)`,
`‖zModel(p)‖ = Θ(1)`), both real-analytic on `(0, ∞)` with matching value and first derivative at
`pMax = 1`, yet crossing at `Δp₀ = 1 > 0` (`zModel(2) = xTrue(2)`). -/
theorem counterexample_cor1_1_isolated_crossing :
    ∃ (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (JTrue : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (xTrue zModel : ℝ → EuclideanSpace ℝ (Fin 1)) (Wc Wv : Matrix (Fin 1) (Fin 1) ℝ)
      (hc hv : EuclideanSpace ℝ (Fin 1)) (pMax Δp₀ : ℝ),
      0 < pMax ∧ 0 < Δp₀ ∧ AnalyticOnNhd ℝ xTrue (Ioi 0) ∧ AnalyticOnNhd ℝ zModel (Ioi 0) ∧
      (∀ p x, HasFDerivAt (affineParamField f₀ f₁ p)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (JTrue p x)) x) ∧
      (∀ p : ℝ, affineParamField f₀ f₁ p (xTrue p) = 0) ∧
      (fun p : ℝ ↦ ‖xTrue p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ (3 : ℝ)) ∧
      (fun p : ℝ ↦ ‖JTrue p (xTrue p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ (1 : ℝ)) ∧
      (∀ p > 0, dsrLayer (scalarAffineMap Wc Wv p) (scalarAffineMap hc hv p)
        (fun u ↦ max 0 u) (zModel p) = 0) ∧
      (∀ p > 0, p ≤ (affineDsrJacobian Wc Wv (fun u ↦ max 0 u) p (zModel p)).singularValue 0) ∧
      (fun p : ℝ ↦ ‖zModel p‖) =Θ[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      zModel pMax = xTrue pMax ∧ deriv zModel pMax = deriv xTrue pMax ∧
      zModel (pMax + Δp₀) = xTrue (pMax + Δp₀) := by
  have hmono : StrictMono cubicTrueScalar := strictMono_of_deriv_pos fun p ↦
    (hasDerivAt_cubicTrueScalar p).deriv.symm ▸ (by linarith [cubicDerivScalar_ge p])
  let iso := (hmono.orderIsoOfSurjective cubicTrueScalar cubicTrueScalar_bijective.2).toHomeomorph
  let Φ : ℝ → ℝ := iso.symm
  have hΦ_left : ∀ p : ℝ, Φ (cubicTrueScalar p) = p := iso.symm_apply_apply
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (cubicDerivScalar (Φ y))⁻¹ y := fun y ↦
    HasDerivAt.of_local_left_inverse iso.symm.continuous.continuousAt
      (hasDerivAt_cubicTrueScalar (Φ y)) (by linarith [cubicDerivScalar_ge (Φ y)])
      (Eventually.of_forall iso.apply_symm_apply)
  let d₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    -((cubicDerivScalar (Φ (x.ofLp (0 : Fin 1))))⁻¹ * x.ofLp (0 : Fin 1) + Φ (x.ofLp (0 : Fin 1)))
  let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ vec1 (-Φ (x.ofLp (0 : Fin 1)) * x.ofLp (0 : Fin 1))
  let J₀ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ mat1 (d₀ x)
  let JTrue := fun p x ↦ affineParamJacobian J₀ (fun _ ↦ mat1 1) p x
  let xTrue := fun p ↦ vec1 (cubicTrueScalar p); let zModel := fun p ↦ vec1 (2 * p / (1 + p))
  refine ⟨f₀, id, JTrue, xTrue, zModel, mat1 (-1), mat1 (-1), vec1 0, vec1 2, 1, 1,
    zero_lt_one, zero_lt_one, ?_, ?_, fun p x ↦ ?_, fun p ↦ ?_, ?_, ?_, fun p hp ↦ ?_,
    fun p hp ↦ ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; change AnalyticAt ℝ (fun q ↦ cubicTrueScalar q •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) p
    exact (by unfold cubicTrueScalar; fun_prop : AnalyticAt ℝ cubicTrueScalar p).smul
      analyticAt_const
  · intro p hp; change AnalyticAt ℝ (fun q ↦ (2 * q / (1 + q)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) p
    have hden : 1 + p ≠ 0 := by linarith [mem_Ioi.mp hp]
    exact (by fun_prop (disch := exact hden) : AnalyticAt ℝ (fun q ↦ 2 * q / (1 + q)) p).smul
      analyticAt_const
  · have hf₀ := hasFDerivAt_vec1 (d₀ x)
      ((((hΦ_deriv (x.ofLp (0 : Fin 1))).neg).mul (hasDerivAt_id (x.ofLp (0 : Fin 1)))).congr_deriv
        (by simp [d₀]; ring))
    exact hasFDerivAt_affineParamField p hf₀
      ((hasFDerivAt_id x).congr_fderiv (by rw [mat1, one_smul, map_one]; rfl))
  · ext i; fin_cases i; simp [f₀, xTrue, vec1, hΦ_left]
  · refine isTheta_rpow_of_bounds (c₁ := 1 / 8) (c₂ := 1) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
    obtain ⟨h1, h2, -, -⟩ := cubicTrueScalar_bounds hp
    have hct : 0 ≤ cubicTrueScalar p := by nlinarith [pow_nonneg (by linarith : 0 ≤ p) 3]
    dsimp only [xTrue]; rw [norm_vec1, abs_of_nonneg hct, Real.rpow_ofNat]; exact ⟨h1, h2⟩
  · refine isTheta_rpow_of_bounds (c₁ := 1 / 16) (c₂ := 1) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
    obtain ⟨-, -, h3, h4⟩ := cubicTrueScalar_bounds hp
    have hJ : JTrue p (xTrue p) = mat1 (-(cubicTrueScalar p / cubicDerivScalar p)) := by
      ext i j; simp [JTrue, J₀, d₀, xTrue, vec1, hΦ_left, mat1, div_eq_inv_mul]; ring
    rw [hJ, l2_opNorm_mat1, Real.rpow_one, abs_neg, abs_of_nonneg (by linarith)]; exact ⟨h3, h4⟩
  · rw [dsrLayer_vec1]
    have h0 : (-1 + p * -1) * max 0 (2 * p / (1 + p)) + (0 + p * 2) = 0 := by
      rw [max_eq_right (by positivity)]; field_simp [(by linarith : 1 + p ≠ 0)]; ring
    rw [h0, vec1, zero_smul]
  · rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_eq_l2OpNorm,
      affineDsrJacobian_vec1, deriv_relu_of_pos (by positivity), l2_opNorm_mat1,
      abs_of_nonpos (by linarith)]; linarith
  · have hth := isTheta_rpow_of_bounds (f := fun p ↦ ‖zModel p‖) (k := 0) (c₁ := 1) (c₂ := 2)
      zero_lt_one ?_
    · exact ⟨hth.1.congr (fun _ ↦ rfl) Real.rpow_zero, hth.2.congr Real.rpow_zero (fun _ ↦ rfl)⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
      dsimp only [zModel]; rw [norm_vec1, abs_of_nonneg (by positivity), Real.rpow_zero, mul_one,
        mul_one, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      exact ⟨by linarith, by linarith⟩
  · simp [zModel, xTrue, cubicTrueScalar]; norm_num
  · have hz_d : HasDerivAt zModel (vec1 (1 / 2)) 1 :=
      (((hasDerivAt_id (1 : ℝ)).const_mul 2 |>.div ((hasDerivAt_id 1).const_add 1)
        (by norm_num)).congr_deriv (by norm_num)).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hx_d : HasDerivAt xTrue (vec1 (1 / 2)) 1 :=
      ((hasDerivAt_cubicTrueScalar 1).congr_deriv
        (by unfold cubicDerivScalar; norm_num)).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [hz_d.deriv, hx_d.deriv]
  · simp [zModel, xTrue, cubicTrueScalar]; norm_num

/-! ### 6. Orthogonal Feature Splitting -/

/-- Single-layer DSR map with orthogonal feature splitting. -/
def splitDsrLayer {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (hc hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (lDyn lPos : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  dsrLayer (scalarAffineMap Wc Wv lDyn) (scalarAffineMap hc hv lPos) ψ z

/-- Definitional expansion of `splitDsrLayer`. -/
theorem splitDsrLayer_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (hc hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (lDyn lPos : ℝ) (z : EuclideanSpace ℝ ι) :
    splitDsrLayer Wc Wv hc hv ψ lDyn lPos z =
      dsrLayer (scalarAffineMap Wc Wv lDyn) (scalarAffineMap hc hv lPos) ψ z := by rfl

/-- Evaluation of `splitDsrLayer`. -/
@[simp, grind =]
theorem splitDsrLayer_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Wc Wv : Matrix ι ι ℝ)
    (hc hv : EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) (lDyn lPos : ℝ) (z : EuclideanSpace ℝ ι) :
    splitDsrLayer Wc Wv hc hv ψ lDyn lPos z =
      dsrLayer (scalarAffineMap Wc Wv lDyn) (scalarAffineMap hc hv lPos) ψ z := by rfl

/-- Spatial Fréchet derivative of `splitDsrLayer`, independent of `lPos`. -/
theorem hasFDerivAt_splitDsrLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ} (lDyn lPos : ℝ)
    {z : EuclideanSpace ℝ ι} (hψ : ∀ i : ι, DifferentiableAt ℝ ψ (z.ofLp i)) :
    HasFDerivAt (splitDsrLayer Wc Wv hc hv ψ lDyn lPos)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ lDyn z)) z := by
  have hf := funext (splitDsrLayer_apply Wc Wv hc hv ψ lDyn lPos)
  have hJ : dsrJacobian (scalarAffineMap Wc Wv lDyn) ψ z = affineDsrJacobian Wc Wv ψ lDyn z := by
    rw [dsrJacobian_apply, scalarAffineMap_apply, affineDsrJacobian_apply]
  rw [hf, ← hJ]; exact hasFDerivAt_dsrLayer (scalarAffineMap Wc Wv lDyn)
    (scalarAffineMap hc hv lPos) hψ

/-- Certification of `h ∈ P_pos` (`∂J_model/∂lPos = 0`). -/
theorem hasDerivAt_splitDsrJacobian_lPos_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι) {ψ : ℝ → ℝ} (lDyn lPos : ℝ)
    {z : EuclideanSpace ℝ ι} (hψ : ∀ i : ι, DifferentiableAt ℝ ψ (z.ofLp i)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (splitDsrLayer Wc Wv hc hv ψ lDyn s) z) 0 lPos := by
  rw [show (fun s : ℝ ↦ fderiv ℝ (splitDsrLayer Wc Wv hc hv ψ lDyn s) z) =
    fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (affineDsrJacobian Wc Wv ψ lDyn z) from
    funext fun s ↦ (hasFDerivAt_splitDsrLayer Wc Wv hc hv lDyn s hψ).fderiv]
  exact hasDerivAt_const lPos _

/-- Zero excess Jacobian feature leakage (`\label{eq:criteria_dyn_pos}`, line 252). -/
theorem splitDsrJacobian_sub_mem_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc Wv : Matrix ι ι ℝ) (ψ : ℝ → ℝ) (lDyn : ℝ) (z : EuclideanSpace ℝ ι)
    {S : Submodule ℝ (Matrix ι ι ℝ)} (hS : dsrJacobian Wv ψ z ∈ S) :
    affineDsrJacobian Wc Wv ψ lDyn z - dsrJacobian Wc ψ z ∈ S := by
  rw [affineDsrJacobian_eq_add_smul, add_sub_cancel_left]; exact S.smul_mem lDyn hS

/-- Arbitrary `(m, n)` exponent decoupling via orthogonal feature splitting (`lDyn = p^n`,
`lPos = p^(m + n)`). -/
theorem splitDsrLayer_decouples_arbitrary_exponents {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (m n : ℝ) :
    ∃ (Wc Wv : Matrix ι ι ℝ) (hc hv : EuclideanSpace ℝ ι)
      (lDyn lPos : ℝ → ℝ) (zStar : ℝ → EuclideanSpace ℝ ι),
      (∀ p > 0, splitDsrLayer Wc Wv hc hv (fun u ↦ max 0 u) (lDyn p) (lPos p) (zStar p) = 0) ∧
      (fun p : ℝ ↦ ‖zStar p‖) =Θ[atTop] (fun p : ℝ ↦ p ^ m) ∧
      (fun p : ℝ ↦ ‖affineDsrJacobian Wc Wv (fun u ↦ max 0 u) (lDyn p) (zStar p)‖) =Θ[atTop]
        (fun p : ℝ ↦ p ^ n) := by
  let ones : EuclideanSpace ℝ ι := toLp 2 fun _ ↦ 1
  have hones_pos : 0 < ‖ones‖ := norm_pos_iff.mpr fun h0 ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; have h10 : ones.ofLp i₀ = 0 := by simp [h0]
    norm_num [ones] at h10
  let zStar : ℝ → EuclideanSpace ℝ ι := fun p ↦ p ^ m • ones
  refine ⟨0, -1, 0, ones, fun p ↦ p ^ n, fun p ↦ p ^ (m + n), zStar, fun p hp ↦ ?_, ?_, ?_⟩
  · have hpm : 0 < p ^ m := Real.rpow_pos_of_pos hp m
    have hact : elemAct (fun u ↦ max 0 u) (zStar p) = zStar p := by
      ext i; simp [zStar, ones, max_eq_right hpm.le]
    simp only [splitDsrLayer_apply, dsrLayer_apply, scalarAffineMap_apply, zero_add, hact, zStar,
      map_smul, map_neg, map_one, smul_apply, neg_apply, one_apply_eq_self, smul_neg, smul_smul]
    rw [mul_comm (p ^ m) (p ^ n), ← Real.rpow_add hp n m, add_comm n m, neg_add_cancel]
  · refine isTheta_rpow_of_bounds (c₁ := ‖ones‖) (c₂ := ‖ones‖) hones_pos ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hpm : 0 < p ^ m := Real.rpow_pos_of_pos hp m
    dsimp only [zStar]; rw [norm_smul, Real.norm_of_nonneg hpm.le, mul_comm]; exact ⟨le_rfl, le_rfl⟩
  · refine Filter.EventuallyEq.isTheta ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hpm : 0 < p ^ m := Real.rpow_pos_of_pos hp m
    have hpn : 0 < p ^ n := Real.rpow_pos_of_pos hp n
    have hd_one : ∀ i : ι, deriv (fun u : ℝ ↦ max 0 u) ((zStar p).ofLp i) = 1 := fun i ↦ by
      rw [show (zStar p).ofLp i = p ^ m by simp [zStar, ones], deriv_relu_of_pos hpm]
    have hmat : affineDsrJacobian 0 (-1) (fun u ↦ max 0 u) (p ^ n) (zStar p) =
        (-(p ^ n)) • (1 : Matrix ι ι ℝ) := by ext i j; simp [affineDsrJacobian_apply, hd_one]
    rw [hmat, Matrix.l2_opNorm_smul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hpn]

end Papers.arxiv_2606_22969
