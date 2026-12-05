module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.LegendreCurvature
public import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Potential Hessian Sandwich and Gaussian Squashing Integral Bounds

Uniform Hessian sandwich bounds for mirror-descent and
Gibbs target potentials, together with the Gaussian squashing constant $c_{\Sigma, \mathrm{R}}$
and its integral lower bound (`main_arxiv.tex` Eq. (1205)–(1222)) for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `sndFDeriv_two_sum_log_cosh`, `contDiff_two_sum_log_cosh`: second Fréchet derivative and $C^2$
  regularity of the entropy Jacobian term $2 \sum_{i=1}^M \log \cosh u_i$.
* `potentialHessian_bounds_mirror` & `potentialHessian_bounds_gibbs`: statewise quadratic form
  bounds between
  $(2 \mp R_{\widehat{Q}}/\tau) \sum_{i=1}^M (1 - \tanh^2 u_i) y_i^2$ (plus the `n = 0` uniform
  prior case `potentialHessian_bounds_zero`).
* `gaussianSquashConst` $c_{\Sigma, \mathrm{R}}$, `gaussianSquashConst_pos`,
  `integral_one_sub_tanh_sq_le_one`, and `gaussianSquashConst_le_integral_one_sub_tanh_sq`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 8 (Eq. (440)).
  * Appendix D (`\label{eq:uniform_derivative_bounds_u}`, Eq. (1114)–(1162), Eq. (1205)–(1222)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Entropy potential derivatives and Hessian sandwiches (`eq:uniform_derivative_bounds_u`) -/

/-- Second Fréchet derivative of $u \mapsto 2 \sum_{i=1}^M \log \cosh u_i$. -/
theorem sndFDeriv_two_sum_log_cosh {M : ℕ} (u d₁ d₂ : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i))) v d₁) u d₂ =
      2 * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * d₁.ofLp i * d₂.ofLp i := by
  have hf1 : ∀ v : EuclideanSpace ℝ (Fin M),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i)))
        ((2 : ℝ) • ∑ i : Fin M,
          (Real.tanh (v.ofLp i)) •
            (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) v := by
    intro v
    have hterm : ∀ i : Fin M,
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (w.ofLp i)))
          ((Real.tanh (v.ofLp i)) •
            (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) v := by
      intro i
      have hfun_i : (fun w : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (w.ofLp i))) =
          (fun r : ℝ ↦ Real.log (Real.cosh r)) ∘
            (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) := by
        ext w; simp
      rw [hfun_i]
      exact (Real.hasDerivAt_log_cosh (v.ofLp i)).comp_hasFDerivAt v
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul 2
  have heq : (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i))) v d₁) =
      fun v ↦ 2 * ∑ i : Fin M, Real.tanh (v.ofLp i) * d₁.ofLp i := by
    ext v
    rw [(hf1 v).fderiv]
    simp [smul_apply, sum_apply, smul_eq_mul]
  rw [heq]
  have hf2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.tanh (v.ofLp i) * d₁.ofLp i)
      ((2 : ℝ) • ∑ i : Fin M,
        ((1 - Real.tanh (u.ofLp i) ^ 2) * d₁.ofLp i) •
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u := by
    have hterm : ∀ i : Fin M,
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ Real.tanh (v.ofLp i) * d₁.ofLp i)
          (((1 - Real.tanh (u.ofLp i) ^ 2) * d₁.ofLp i) •
            (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u := by
      intro i
      have ht : HasDerivAt Real.tanh (1 - Real.tanh (u.ofLp i) ^ 2) (u.ofLp i) := by
        rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh (u.ofLp i)
      have h1 := (HasDerivAt.comp_hasFDerivAt (h₂ := Real.tanh) u ht
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
          EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt).mul_const (d₁.ofLp i)
      refine h1.congr_fderiv ?_
      ext x; simp [smul_eq_mul]; ring
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul 2
  rw [hf2.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, PiLp.proj_apply]

/-- Smoothness (`C^2`) of $u \mapsto 2 \sum_{i=1}^M \log \cosh u_i$. -/
theorem contDiff_two_sum_log_cosh (M : ℕ) :
    ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))) := by
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  have hcosh : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin M) ↦ Real.cosh (u.ofLp i)) :=
    Real.contDiff_cosh.comp
      ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff)
  exact hcosh.log fun u ↦ (Real.cosh_pos _).ne'

private lemma toEuclideanLin_mul_apply {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    Matrix.toEuclideanLin (A * B) v =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma abs_sndFDeriv_comp_vecTanh_le {M : ℕ} {f : ActionSpace M → ℝ}
    (hf : IsC2OnAction f) (u y : EuclideanSpace ℝ (Fin M)) :
    |fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ f (vecTanh w)) v y) u y| ≤
      euclMatrixOpNorm (legendreDiffOp f (vecTanh u)) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
  rw [sndFDeriv_comp_vecTanh_eq hf u y y]
  set Dhalf := actionSqrtDiagMatrix (vecTanh u)
  set T := legendreDiffOp f (vecTanh u)
  set z : EuclideanSpace ℝ (Fin M) := Matrix.toEuclideanLin Dhalf y
  have hinner :
      ⟪y, Matrix.toEuclideanLin (Dhalf * T * Dhalf) y⟫ = ⟪z, Matrix.toEuclideanLin T z⟫ := by
    have hmul : Matrix.toEuclideanLin (Dhalf * T * Dhalf) y =
        Matrix.toEuclideanLin Dhalf (Matrix.toEuclideanLin T z) := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    rw [hmul]
    have hadj : (Matrix.toEuclideanLin Dhalf).adjoint = Matrix.toEuclideanLin Dhalf := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (isHermitian_actionSqrtDiagMatrix _).eq]
    rw [← LinearMap.adjoint_inner_left, hadj]
  have hznorm : ‖z‖ ^ 2 = ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz_i : z.ofLp i = √(1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i := by
      simp only [z, Dhalf]
      rw [actionSqrtDiagMatrix_def]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_diagonal, coe_vecTanh, vecTanhVal_ofLp]
    rw [hz_i, mul_pow, Real.sq_sqrt (by rw [Real.one_sub_tanh_sq]; positivity)]
  rw [hinner, ← hznorm]
  exact abs_inner_toEuclideanLin_le_opNorm T z

private lemma geom_sum_weight_le_inv {tau lam : ℝ} (htau : 0 < tau) (hlam_pos : 0 < tau * lam)
    (hlam_lt : tau * lam < 1) (n : ℕ) :
    lam * ∑ k ∈ Finset.range (n + 1), (1 - tau * lam) ^ (n - k) ≤ tau⁻¹ := by
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left htau).mp hlam_pos
  set r : ℝ := 1 - tau * lam
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hrev : ∑ k ∈ Finset.range (n + 1), r ^ (n - k) = ∑ j ∈ Finset.range (n + 1), r ^ j := by
    rw [← Finset.sum_range_reflect (fun j ↦ r ^ j) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp
  rw [hrev, geom_sum_eq hr1.ne]
  have h1r : 1 - r = tau * lam := by simp [r]
  have hrpow : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
  rw [show (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) by
    field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']; ring]
  rw [h1r]
  calc lam * ((1 - r ^ (n + 1)) / (tau * lam))
      = (1 - r ^ (n + 1)) / tau := by field_simp [htau.ne', hlam.ne']
    _ ≤ 1 / tau := by gcongr; linarith
    _ = tau⁻¹ := one_div tau

private lemma potentialHessian_sandwich_aux {M : ℕ} (R : ℝ) (u y : EuclideanSpace ℝ (Fin M))
    (h_eq : ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i =
      ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) :
    0 ≤ ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ∧
      (∀ (term : ℝ), |term| ≤ R * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 →
        (2 - R) * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
          2 * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i + term ∧
        2 * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i + term ≤
          (2 + R) * ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) := by
  have hS_nn : 0 ≤ ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by rw [Real.one_sub_tanh_sq]; positivity) (sq_nonneg _)
  refine ⟨hS_nn, fun term hterm ↦ ?_⟩
  rw [h_eq]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hterm
  constructor <;> nlinarith

private lemma potentialHessian_sum_eq {M : ℕ} (u y : EuclideanSpace ℝ (Fin M)) :
    ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * y.ofLp i * y.ofLp i =
      ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Potential Hessian sandwich for the initial uniform target ($n = 0$)** (`main_arxiv.tex`
Theorem 2): for $\widetilde{F}(u) = 2 \sum_{i=1}^M \log \cosh u_i$, the Hessian quadratic form lies
between $(2 \mp R_{\widehat{Q}}/\tau) \sum_i (1 - \tanh^2 u_i) y_i^2$. -/
theorem potentialHessian_bounds_zero {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat) [Nonempty S] (u y : EuclideanSpace ℝ (Fin M)) :
    (2 - criticCurvatureSup QHat / mdp.tau) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i))) v y) u y ∧
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i))) v y) u y ≤
      (2 + criticCurvatureSup QHat / mdp.tau) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
  rw [sndFDeriv_two_sum_log_cosh u y y]
  obtain ⟨hS_nn, hsand⟩ := potentialHessian_sandwich_aux (criticCurvatureSup QHat / mdp.tau) u y
    (potentialHessian_sum_eq u y)
  have hR_nn : 0 ≤ criticCurvatureSup QHat / mdp.tau :=
    div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le
  simpa using hsand 0 (by simpa using mul_nonneg hR_nn hS_nn)

/-- **Potential Hessian sandwich for mirror-descent targets**
(`\label{eq:uniform_derivative_bounds_u}`, Eq. (1157)): for
$\widetilde{F}_n(s, u) = 2 \sum_{i=1}^M \log \cosh u_i + F_n(s, \tanh u)$ with $F_n$ the
mirror-descent cumulative potential `mirrorCumPot mdp lam QHat n` (`0 < τ λ < 1`), the Hessian
quadratic form in direction $y \in \mathbb{R}^M$ is sandwiched between
$(2 \mp R_{\widehat{Q}} / \tau) \sum_{i=1}^M (1 - \tanh^2 u_i) y_i^2$. -/
theorem potentialHessian_bounds_mirror {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam : ℝ} (hlam_pos : 0 < mdp.tau * lam)
    (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat)
    (n : ℕ) (s : S) (u y : EuclideanSpace ℝ (Fin M)) :
    (2 - criticCurvatureSup QHat / mdp.tau) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i)) +
            mirrorCumPot mdp lam QHat n (s, vecTanh w)) v y) u y ∧
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i)) +
            mirrorCumPot mdp lam QHat n (s, vecTanh w)) v y) u y ≤
      (2 + criticCurvatureSup QHat / mdp.tau) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left mdp.tau_pos).mp hlam_pos
  have hweight_nn : ∀ k, 0 ≤ (1 - mdp.tau * lam) ^ (n - k) := fun k ↦
    pow_nonneg (by linarith) _
  let φ : EuclideanSpace ℝ (Fin M) → ℝ :=
    fun w ↦ 2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i))
  let ψ : ℕ → EuclideanSpace ℝ (Fin M) → ℝ := fun k w ↦ QHat k (s, vecTanh w)
  have hφ2 : ContDiff ℝ 2 φ := contDiff_two_sum_log_cosh M
  have hψ2 : ∀ k, ContDiff ℝ 2 (ψ k) := fun k ↦ contDiff_comp_vecTanh (hC2 k s)
  have hf1_eq : (fun v ↦ fderiv ℝ (fun w ↦ φ w + mirrorCumPot mdp lam QHat n (s, vecTanh w)) v y) =
      fun v ↦ fderiv ℝ φ v y +
        lam * ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * fderiv ℝ (ψ k) v y := by
    ext v
    have hadd : (fun w ↦ φ w + mirrorCumPot mdp lam QHat n (s, vecTanh w)) =
        fun w ↦ φ w +
          lam * ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * ψ k w := by
      ext w; rw [mirrorCumPot_apply]
    rw [hadd]
    have hdφ : DifferentiableAt ℝ φ v := hφ2.differentiable two_ne_zero v
    have hdψ : ∀ k, DifferentiableAt ℝ (ψ k) v := fun k ↦ (hψ2 k).differentiable two_ne_zero v
    have hsum : HasFDerivAt
        (fun w ↦ ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * ψ k w)
        (∑ k ∈ Finset.range (n + 1), ((1 - mdp.tau * lam) ^ (n - k)) • fderiv ℝ (ψ k) v) v :=
      HasFDerivAt.fun_sum fun k _ ↦ (hdψ k).hasFDerivAt.const_mul _
    have htot := hdφ.hasFDerivAt.fun_add (hsum.const_mul lam)
    rw [htot.fderiv]
    simp [add_apply, smul_apply, sum_apply, smul_eq_mul]
  have hf2_eq :
      fderiv ℝ (fun v ↦ fderiv ℝ
        (fun w ↦ φ w + mirrorCumPot mdp lam QHat n (s, vecTanh w)) v y) u y =
        fderiv ℝ (fun v ↦ fderiv ℝ φ v y) u y +
          lam * ∑ k ∈ Finset.range (n + 1),
            (1 - mdp.tau * lam) ^ (n - k) * fderiv ℝ (fun v ↦ fderiv ℝ (ψ k) v y) u y := by
    rw [hf1_eq]
    have hdφ' : DifferentiableAt ℝ (fun v ↦ fderiv ℝ φ v y) u := by
      have h1 := (hφ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero u
      exact ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp u h1.hasFDerivAt).differentiableAt
    have hdψ' : ∀ k, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (ψ k) v y) u := by
      intro k
      have h1 := ((hψ2 k).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero u
      exact ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp u h1.hasFDerivAt).differentiableAt
    have hsum := HasFDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦
      (hdψ' k).hasFDerivAt.const_mul ((1 - mdp.tau * lam) ^ (n - k))
    have htot := hdφ'.hasFDerivAt.fun_add (hsum.const_mul lam)
    rw [htot.fderiv]
    simp [add_apply, smul_apply, sum_apply, smul_eq_mul]
  change (2 - criticCurvatureSup QHat / mdp.tau) * _ ≤
    fderiv ℝ (fun v ↦ fderiv ℝ
      (fun w ↦ φ w + mirrorCumPot mdp lam QHat n (s, vecTanh w)) v y) u y ∧ _
  rw [hf2_eq, sndFDeriv_two_sum_log_cosh u y y]
  obtain ⟨hS_nn, hsand⟩ := potentialHessian_sandwich_aux (criticCurvatureSup QHat / mdp.tau) u y
    (potentialHessian_sum_eq u y)
  have hR_nn : 0 ≤ criticCurvatureSup QHat := by
    have : Nonempty S := ⟨s⟩
    exact criticCurvatureSup_nonneg hbdd
  refine hsand _ ?_
  rw [abs_mul, abs_of_pos hlam]
  calc lam * |∑ k ∈ Finset.range (n + 1),
          (1 - mdp.tau * lam) ^ (n - k) * fderiv ℝ (fun v ↦ fderiv ℝ (ψ k) v y) u y|
      ≤ lam * ∑ k ∈ Finset.range (n + 1),
          |(1 - mdp.tau * lam) ^ (n - k) * fderiv ℝ (fun v ↦ fderiv ℝ (ψ k) v y) u y| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ lam * ∑ k ∈ Finset.range (n + 1),
          (1 - mdp.tau * lam) ^ (n - k) * (criticCurvatureSup QHat *
            ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) := by
        gcongr with k
        rw [abs_mul, abs_of_nonneg (hweight_nn k)]
        gcongr
        exact (abs_sndFDeriv_comp_vecTanh_le (hC2 k s) u y).trans
          (mul_le_mul_of_nonneg_right
            (euclMatrixOpNorm_legendreDiffOp_le_criticCurvatureSup hbdd k s (vecTanh u)) hS_nn)
    _ = (lam * ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) *
          (criticCurvatureSup QHat *
            ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ mdp.tau⁻¹ * (criticCurvatureSup QHat *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) := by
        gcongr
        exact geom_sum_weight_le_inv mdp.tau_pos hlam_pos hlam_lt n
    _ = (criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by ring

/-- **Potential Hessian sandwich for classical Gibbs targets** (`main_arxiv.tex` L1276–1277):
for $2 \sum_{i=1}^M \log \cosh u_i + \tau^{-1} \widehat{Q}^n(s, \tanh u)$, the Hessian quadratic
form in direction $y \in \mathbb{R}^M$ lies in
$[(2 - R_{\widehat{Q}} / \tau) \sum_i (1 - \tanh^2 u_i) y_i^2,
  (2 + R_{\widehat{Q}} / \tau) \sum_i (1 - \tanh^2 u_i) y_i^2]$. -/
theorem potentialHessian_bounds_gibbs {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat)
    (n : ℕ) (s : S) (u y : EuclideanSpace ℝ (Fin M)) :
    (2 - criticCurvatureSup QHat / mdp.tau) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i)) +
            (mdp.tau⁻¹ • QHat n) (s, vecTanh w)) v y) u y ∧
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i)) +
            (mdp.tau⁻¹ • QHat n) (s, vecTanh w)) v y) u y ≤
      (2 + criticCurvatureSup QHat / mdp.tau) *
        ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin M) → ℝ :=
    fun w ↦ 2 * ∑ i : Fin M, Real.log (Real.cosh (w.ofLp i))
  let ψ : EuclideanSpace ℝ (Fin M) → ℝ := fun w ↦ QHat n (s, vecTanh w)
  have hφ2 : ContDiff ℝ 2 φ := contDiff_two_sum_log_cosh M
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_comp_vecTanh (hC2 n s)
  have hf1_eq : (fun v ↦ fderiv ℝ (fun w ↦ φ w + (mdp.tau⁻¹ • QHat n) (s, vecTanh w)) v y) =
      fun v ↦ fderiv ℝ φ v y + mdp.tau⁻¹ * fderiv ℝ ψ v y := by
    ext v
    have hsmul : (fun w ↦ φ w + (mdp.tau⁻¹ • QHat n) (s, vecTanh w)) =
        fun w ↦ φ w + mdp.tau⁻¹ * ψ w := by ext w; simp [ψ]
    rw [hsmul]
    have htot := (hφ2.differentiable two_ne_zero v).hasFDerivAt.fun_add
      ((hψ2.differentiable two_ne_zero v).hasFDerivAt.const_mul mdp.tau⁻¹)
    rw [htot.fderiv]
    simp [add_apply, smul_apply, smul_eq_mul]
  have hf2_eq :
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ φ w + (mdp.tau⁻¹ • QHat n) (s, vecTanh w)) v y) u y =
        fderiv ℝ (fun v ↦ fderiv ℝ φ v y) u y +
          mdp.tau⁻¹ * fderiv ℝ (fun v ↦ fderiv ℝ ψ v y) u y := by
    rw [hf1_eq]
    have hdφ' : DifferentiableAt ℝ (fun v ↦ fderiv ℝ φ v y) u := by
      have h1 := (hφ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero u
      exact ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp u h1.hasFDerivAt).differentiableAt
    have hdψ' : DifferentiableAt ℝ (fun v ↦ fderiv ℝ ψ v y) u := by
      have h1 := (hψ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero u
      exact ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp u h1.hasFDerivAt).differentiableAt
    have htot := hdφ'.hasFDerivAt.fun_add (hdψ'.hasFDerivAt.const_mul mdp.tau⁻¹)
    rw [htot.fderiv]
    simp [add_apply, smul_apply, smul_eq_mul]
  change (2 - criticCurvatureSup QHat / mdp.tau) * _ ≤
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ φ w + (mdp.tau⁻¹ • QHat n) (s, vecTanh w)) v y) u y ∧ _
  rw [hf2_eq, sndFDeriv_two_sum_log_cosh u y y]
  obtain ⟨hS_nn, hsand⟩ := potentialHessian_sandwich_aux (criticCurvatureSup QHat / mdp.tau) u y
    (potentialHessian_sum_eq u y)
  refine hsand _ ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr mdp.tau_pos)]
  calc mdp.tau⁻¹ * |fderiv ℝ (fun v ↦ fderiv ℝ ψ v y) u y|
      ≤ mdp.tau⁻¹ * (criticCurvatureSup QHat *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((abs_sndFDeriv_comp_vecTanh_le (hC2 n s) u y).trans
            (mul_le_mul_of_nonneg_right
              (euclMatrixOpNorm_legendreDiffOp_le_criticCurvatureSup hbdd n s (vecTanh u)) hS_nn))
          (inv_nonneg.mpr mdp.tau_pos.le)
    _ = (criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 := by ring

/-! ### Gaussian squashing constant $c_{\Sigma, \mathrm{R}}$ and integral bounds (`L1205–1222`) -/

/-- Gaussian squashing constant
$c_{\Sigma, \mathrm{R}} = \min_{1 \le i \le M} (1 - \tanh^2(\mathrm{R} + \sigma_i))(2\Phi(1) - 1)$
(`main_arxiv.tex` L440, L1221), extended cleanly by $2\Phi(1) - 1$ for $M = 0$. -/
def gaussianSquashConst {M : ℕ} (σ : Fin M → ℝ) (R : ℝ) : ℝ :=
  if hM : M = 0 then
    2 * cdf (gaussianReal 0 1) 1 - 1
  else
    have : NeZero M := ⟨hM⟩
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin M ↦ 1 - Real.tanh (R + σ i) ^ 2) *
      (2 * cdf (gaussianReal 0 1) 1 - 1)

theorem gaussianSquashConst_eq_inf' {M : ℕ} [NeZero M] (σ : Fin M → ℝ) (R : ℝ) :
    gaussianSquashConst σ R =
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin M ↦ 1 - Real.tanh (R + σ i) ^ 2) *
        (2 * cdf (gaussianReal 0 1) 1 - 1) := by
  simp [gaussianSquashConst, NeZero.ne M]

private lemma gaussianReal_Icc_neg_one_one_eq :
    (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) = 2 * cdf (gaussianReal 0 1) 1 - 1 := by
  have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : (gaussianReal 0 1).real (Iic (1 : ℝ)) = cdf (gaussianReal 0 1) 1 :=
    (cdf_eq_real (gaussianReal 0 1) 1).symm
  have hneg1 : (gaussianReal 0 1).real (Iio (-1 : ℝ)) = 1 - cdf (gaussianReal 0 1) 1 := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
      ext x; simp [lt_neg]
    have hmap : (gaussianReal 0 1) (Ioi (1 : ℝ)) = (gaussianReal 0 1) (Iio (-1 : ℝ)) := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
    have hcompl : (gaussianReal 0 1).real (Ioi (1 : ℝ)) =
        1 - (gaussianReal 0 1).real (Iic (1 : ℝ)) := by
      have hdisj : Disjoint (Iic (1 : ℝ)) (Ioi (1 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
      have hunion : Iic (1 : ℝ) ∪ Ioi (1 : ℝ) = univ := Iic_union_Ioi
      have hadd := measureReal_union hdisj measurableSet_Ioi (μ := gaussianReal 0 1)
      rw [hunion, probReal_univ] at hadd
      linarith
    rw [measureReal_def, ← hmap, ← measureReal_def, hcompl, h1]
  have hsplit : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 = Iic (1 : ℝ) := by
    ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]; constructor
    · rintro (h | ⟨_, h⟩) <;> linarith
    · intro h; by_cases hx : x < -1 <;> [exact Or.inl hx; exact Or.inr ⟨not_lt.mp hx, h⟩]
  have hdisj : Disjoint (Iio (-1 : ℝ)) (Icc (-1 : ℝ) 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [mem_Iio.mp hx1, (mem_Icc.mp hx2).1]
  have hadd := measureReal_union hdisj measurableSet_Icc (μ := gaussianReal 0 1)
  rw [hsplit, h1, hneg1] at hadd
  linarith

private lemma two_mul_cdf_gaussianReal_one_sub_one_pos :
    0 < 2 * cdf (gaussianReal 0 1) 1 - 1 := by
  rw [← gaussianReal_Icc_neg_one_one_eq, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Icc (-1 : ℝ) 1)]
  have hint : 0 < ∫ x in Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 x := by
    have hmin : ∀ x ∈ Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
      positivity
    have hpos_const : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
    have hvol : 0 < (volume : Measure ℝ).real (Icc (-1 : ℝ) 1) := by
      simp [measureReal_def, Real.volume_Icc]
    have hle : (volume : Measure ℝ).real (Icc (-1 : ℝ) 1) * gaussianPDFReal 0 1 1 ≤
        ∫ x in Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 x := by
      calc (volume : Measure ℝ).real (Icc (-1 : ℝ) 1) * gaussianPDFReal 0 1 1
          = ∫ _ in Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 1 := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 x := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              ((integrable_gaussianPDFReal 0 1).integrableOn) measurableSet_Icc hmin
    exact lt_of_lt_of_le (mul_pos hvol hpos_const) hle
  rw [ENNReal.toReal_ofReal hint.le]
  exact hint

/-- Strict positivity $0 < c_{\Sigma, \mathrm{R}}$ for all $M \in \mathbb{N}$, $\sigma$, and $R$. -/
theorem gaussianSquashConst_pos {M : ℕ} (σ : Fin M → ℝ) (R : ℝ) :
    0 < gaussianSquashConst σ R := by
  by_cases hM : M = 0
  · simp only [gaussianSquashConst, hM, ↓reduceDIte]
    exact two_mul_cdf_gaussianReal_one_sub_one_pos
  · have : NeZero M := ⟨hM⟩
    rw [gaussianSquashConst_eq_inf']
    refine mul_pos ?_ two_mul_cdf_gaussianReal_one_sub_one_pos
    rw [Finset.lt_inf'_iff]
    intro i _
    rw [Real.one_sub_tanh_sq]
    positivity

/-- Upper bound $\int_{\mathbb{R}^M} (1 - \tanh^2 u_i) \, \mathcal{N}(m, \Sigma)(du) \le 1$
(`main_arxiv.tex` L1258). -/
theorem integral_one_sub_tanh_sq_le_one {M : ℕ} (m : EuclideanSpace ℝ (Fin M))
    (σ : Fin M → ℝ) (i : Fin M) :
    ∫ u, (1 - Real.tanh (u.ofLp i) ^ 2) ∂multivariateGaussian m (diagCov σ) ≤ 1 := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ 1 - Real.tanh (u.ofLp i) ^ 2)
      (multivariateGaussian m (diagCov σ)) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u ↦ ?_)
    · exact (continuous_const.sub ((Real.continuous_tanh.comp
        (PiLp.continuous_apply 2 _ i)).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by rw [Real.one_sub_tanh_sq]; positivity)]
      nlinarith [sq_nonneg (Real.tanh (u.ofLp i))]
  calc ∫ u, (1 - Real.tanh (u.ofLp i) ^ 2) ∂multivariateGaussian m (diagCov σ)
      ≤ ∫ _ : EuclideanSpace ℝ (Fin M), (1 : ℝ) ∂multivariateGaussian m (diagCov σ) := by
        refine integral_mono hint (integrable_const 1) fun u ↦ ?_
        nlinarith [sq_nonneg (Real.tanh (u.ofLp i))]
    _ = 1 := by simp

/-- **Gaussian squashing integral lower bound** (`main_arxiv.tex` Eq. (1205)–(1222)):
for $\|m\|_2 \le R$, $\sigma_j > 0$, and every coordinate $i \in \mathrm{Fin}\,M$,
$c_{\Sigma, \mathrm{R}} \le \int_{\mathbb{R}^M} (1 - \tanh^2 u_i) \, \mathcal{N}(m, \Sigma)(du)$. -/
theorem gaussianSquashConst_le_integral_one_sub_tanh_sq {M : ℕ}
    {m : EuclideanSpace ℝ (Fin M)} {σ : Fin M → ℝ} {R : ℝ}
    (hm : ‖m‖ ≤ R) (hσ : ∀ j, 0 < σ j) (i : Fin M) :
    gaussianSquashConst σ R ≤
      ∫ u, (1 - Real.tanh (u.ofLp i) ^ 2) ∂multivariateGaussian m (diagCov σ) := by
  have hNe : NeZero M := ⟨Nat.ne_of_gt i.pos⟩
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i)
      (multivariateGaussian m (diagCov σ))
      (gaussianReal (m.ofLp i) ((σ i) ^ 2).toNNReal) := by
    simpa [diagCov_apply_same] using
      measurePreserving_eval_multivariateGaussian (μ := m) (posSemidef_diagCov σ) (i := i)
  have hcont : Continuous (fun x : ℝ ↦ 1 - Real.tanh x ^ 2) :=
    continuous_const.sub (Real.continuous_tanh.pow 2)
  have h1d : ∫ u, (1 - Real.tanh (u.ofLp i) ^ 2) ∂multivariateGaussian m (diagCov σ) =
      ∫ x, (1 - Real.tanh x ^ 2) ∂gaussianReal (m.ofLp i) ((σ i) ^ 2).toNNReal := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hmap_aff : (gaussianReal 0 1).map (fun z : ℝ ↦ m.ofLp i + σ i * z) =
      gaussianReal (m.ofLp i) ((σ i) ^ 2).toNNReal := by
    have hcomp : (fun z : ℝ ↦ m.ofLp i + σ i * z) = (fun y ↦ m.ofLp i + y) ∘ (fun z ↦ σ i * z) :=
      rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg (σ i))]
  rw [h1d, ← hmap_aff, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have hint_g : Integrable (fun z : ℝ ↦ 1 - Real.tanh (m.ofLp i + σ i * z) ^ 2)
      (gaussianReal 0 1) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact (continuous_const.sub ((Real.continuous_tanh.comp
        (continuous_const.add (continuous_const.mul continuous_id))).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by rw [Real.one_sub_tanh_sq]; positivity)]
      nlinarith [sq_nonneg (Real.tanh (m.ofLp i + σ i * z))]
  have hmi : |m.ofLp i| ≤ R := (PiLp.norm_apply_le m i).trans hm
  have hpt : ∀ z ∈ Icc (-1 : ℝ) 1,
      1 - Real.tanh (R + σ i) ^ 2 ≤ 1 - Real.tanh (m.ofLp i + σ i * z) ^ 2 := by
    intro z hz
    have habs : |m.ofLp i + σ i * z| ≤ R + σ i := by
      calc |m.ofLp i + σ i * z|
          ≤ |m.ofLp i| + |σ i * z| := abs_add_le _ _
        _ = |m.ofLp i| + σ i * |z| := by rw [abs_mul, abs_of_pos (hσ i)]
        _ ≤ R + σ i * 1 :=
            add_le_add hmi (mul_le_mul_of_nonneg_left (abs_le.mpr hz) (hσ i).le)
        _ = R + σ i := by ring
    have htan : |Real.tanh (m.ofLp i + σ i * z)| ≤ Real.tanh (R + σ i) := by
      have h1 : Real.tanh (|m.ofLp i + σ i * z|) ≤ Real.tanh (R + σ i) :=
        Real.tanh_strictMono.monotone habs
      have h2 : |Real.tanh (m.ofLp i + σ i * z)| = Real.tanh (|m.ofLp i + σ i * z|) := by
        rcases le_or_gt 0 (m.ofLp i + σ i * z) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.tanh_nonneg h)]
        · rw [abs_of_neg h, abs_of_neg (Real.tanh_neg_iff.mpr h), Real.tanh_neg]
      rwa [h2]
    have hsq : Real.tanh (m.ofLp i + σ i * z) ^ 2 ≤ Real.tanh (R + σ i) ^ 2 := by
      rw [← sq_abs (Real.tanh (m.ofLp i + σ i * z))]
      exact pow_le_pow_left₀ (abs_nonneg _) htan 2
    linarith
  have hset : (1 - Real.tanh (R + σ i) ^ 2) * (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) ≤
      ∫ z in Icc (-1 : ℝ) 1, (1 - Real.tanh (m.ofLp i + σ i * z) ^ 2) ∂gaussianReal 0 1 := by
    calc (1 - Real.tanh (R + σ i) ^ 2) * (gaussianReal 0 1).real (Icc (-1 : ℝ) 1)
        = ∫ _ in Icc (-1 : ℝ) 1, (1 - Real.tanh (R + σ i) ^ 2) ∂gaussianReal 0 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in Icc (-1 : ℝ) 1, (1 - Real.tanh (m.ofLp i + σ i * z) ^ 2) ∂gaussianReal 0 1 :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint_g.integrableOn
            measurableSet_Icc hpt
  have hfull : ∫ z in Icc (-1 : ℝ) 1, (1 - Real.tanh (m.ofLp i + σ i * z) ^ 2) ∂gaussianReal 0 1 ≤
      ∫ z, (1 - Real.tanh (m.ofLp i + σ i * z) ^ 2) ∂gaussianReal 0 1 :=
    setIntegral_le_integral hint_g (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.zero_apply]; rw [Real.one_sub_tanh_sq]; positivity)
  have hinf : gaussianSquashConst σ R ≤
      (1 - Real.tanh (R + σ i) ^ 2) * (2 * cdf (gaussianReal 0 1) 1 - 1) := by
    rw [gaussianSquashConst_eq_inf']
    gcongr
    · exact two_mul_cdf_gaussianReal_one_sub_one_pos.le
    · exact Finset.inf'_le _ (Finset.mem_univ i)
  rw [gaussianReal_Icc_neg_one_one_eq] at hset
  exact hinf.trans (hset.trans hfull)

end Papers.arxiv_2609_35466
