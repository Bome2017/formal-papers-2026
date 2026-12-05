module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Caraballo, Macarena Gómez-Mármol,
   Ignacio Roldán, "A Stochastic Model of Intracellular Calcium Concentrations",
   arXiv:2609.13213 (v1), https://arxiv.org/abs/2609.13213. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13213.SingleCellWellPosedness

/-!
# Single-Cell Asymptotic Oscillation Bounds and Remark 2.6

This file formalizes:
1. **Weighted quadratic $C^2$ Lyapunov calculus (`weightedSqDist`)**: Fréchet derivatives, second
   derivatives, and quadratic growth bounds on `EuclideanSpace ℝ (Fin d)`.
2. **Concave parabolic splitting (`concave_parabola_bound`)**: explicit global upper bound for
   $\bigl(\tau(b_1 - x^2 - x x^* - (x^*)^2) + M\bigr)(x - x^*)^2$ matching `main.tex:498-520`.
3. **Theorem 2.5 (`\label{th}`, `\eqref{LV1}`, `\eqref{LV2}`, `\eqref{condi}`,
   `main.tex:388-552`)**:
   both at the trajectory level (proved purely under standard Lean axioms) and combined with
   Theorem 2.3 for `\eqref{SICC}`.
4. **Remark 2.6 (`\label{remark2}`, `main.tex:554-564`) and Non-Vacuity Witness**:
   vanishing of the parabolic remainder far from the fold curves $\Gamma^\pm$, monotonicity of the
   parabolic remainder (and of the full constant at $K = 0$) in $|x^*|$, monotonicity of the full
   constant in the noise intensity $K$, strict increase of the full constant in $|x^*|$ when
   $K > 0$ far from the fold curves, deterministic global asymptotic stability at $K = 0$, and
   explicit `ICCParams` regimes possessing a unique globally asymptotically stable equilibrium in
   $\mathcal{R}$.
-/

namespace Papers.arxiv_2609_13213

open MeasureTheory ProbabilityTheory TauCeti Filter Set Finset Topology
open scoped NNReal ENNReal InnerProductSpace

@[expose] public section

noncomputable section

/-! ### 1. General Weighted Quadratic $C^2$ Lyapunov Calculus on `EuclideanSpace ℝ (Fin d)` -/

/-- Weighted squared Euclidean distance
$V_w(u) = \sum_{i=0}^{d-1} \frac{w_i}{2}(u_i - u^*_i)^2$ centered at $u^* \in \mathbb{R}^d$. -/
def weightedSqDist {d : ℕ} (w : Fin d → ℝ) (uStar u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (w i / 2) * (u.ofLp i - uStar.ofLp i) ^ 2

lemma weightedSqDist_def {d : ℕ} (w : Fin d → ℝ) (uStar : EuclideanSpace ℝ (Fin d)) :
    weightedSqDist w uStar =
      fun u ↦ ∑ i : Fin d, (w i / 2) * (u.ofLp i - uStar.ofLp i) ^ 2 := rfl

@[simp]
lemma weightedSqDist_apply {d : ℕ} (w : Fin d → ℝ) (uStar u : EuclideanSpace ℝ (Fin d)) :
    weightedSqDist w uStar u = ∑ i : Fin d, (w i / 2) * (u.ofLp i - uStar.ofLp i) ^ 2 := rfl

lemma contDiff_weightedSqDist {d : ℕ} (w : Fin d → ℝ) (uStar : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (weightedSqDist w uStar) := by
  unfold weightedSqDist
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const).pow 2)

lemma weightedSqDist_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (uStar u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedSqDist w uStar u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hw i) (by norm_num)) (sq_nonneg _)

lemma weightedSqDist_quad_le {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (uStar u : EuclideanSpace ℝ (Fin d)) :
    weightedSqDist w uStar u ≤
      ((∑ i : Fin d, w i) * (1 + ‖uStar‖ ^ 2)) * (1 + ‖u‖ ^ 2) := by
  have hcoord_sq (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (v.ofLp i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hmem : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
    have hterm : (v.ofLp i) ^ 2 = ‖v.ofLp i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v.ofLp j‖) hmem
  calc
    weightedSqDist w uStar u
      ≤ ∑ i : Fin d, w i * ((u.ofLp i) ^ 2 + (uStar.ofLp i) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 : (1 / 2 : ℝ) * (u.ofLp i - uStar.ofLp i) ^ 2 ≤
            (u.ofLp i) ^ 2 + (uStar.ofLp i) ^ 2 := by
          nlinarith [sq_nonneg (u.ofLp i + uStar.ofLp i)]
        have hm := mul_le_mul_of_nonneg_left h2 (hw i)
        linarith
    _ ≤ ∑ i : Fin d, w i * ((1 + ‖uStar‖ ^ 2) * (1 + ‖u‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
        have hu := hcoord_sq u i
        have hs := hcoord_sq uStar i
        nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖uStar‖]
    _ = ((∑ i : Fin d, w i) * (1 + ‖uStar‖ ^ 2)) * (1 + ‖u‖ ^ 2) := by
        rw [← Finset.sum_mul, mul_assoc]

lemma hasFDerivAt_weightedSqDist {d : ℕ} (w : Fin d → ℝ)
    (uStar u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (weightedSqDist w uStar)
      (∑ i : Fin d, (w i * (u.ofLp i - uStar.ofLp i)) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
  unfold weightedSqDist
  have hterm (i : Fin d) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (w i / 2) * (x.ofLp i - uStar.ofLp i) ^ 2)
        ((w i * (u.ofLp i - uStar.ofLp i)) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
    let r := u.ofLp i - uStar.ofLp i
    have hg : HasDerivAt (fun s : ℝ ↦ (w i / 2) * s ^ 2) (w i * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (w i / 2) using 1
      ring
    have hφ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i - uStar.ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (uStar.ofLp i)
    change HasFDerivAt
      ((fun s : ℝ ↦ (w i / 2) * s ^ 2) ∘
        fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i - uStar.ofLp i)
      ((w i * (u.ofLp i - uStar.ofLp i)) • EuclideanSpace.proj (𝕜 := ℝ) i) u
    exact hg.comp_hasFDerivAt u hφ
  convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i using 1
  ext x; simp

lemma fderiv_weightedSqDist_apply {d : ℕ} (w : Fin d → ℝ)
    (uStar u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (weightedSqDist w uStar) u v =
      ∑ i : Fin d, w i * (u.ofLp i - uStar.ofLp i) * v.ofLp i := by
  rw [(hasFDerivAt_weightedSqDist w uStar u).fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (w i * (u.ofLp i - uStar.ofLp i)) * v.ofLp i =
    w i * (u.ofLp i - uStar.ofLp i) * v.ofLp i
  ring

lemma fderiv_fderiv_weightedSqDist_apply {d : ℕ} (w : Fin d → ℝ)
    (uStar u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (weightedSqDist w uStar)) u v v =
      ∑ i : Fin d, w i * (v.ofLp i) ^ 2 := by
  let B_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    ∑ i : Fin d,
      (w i • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)
  let c_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ∑ i : Fin d, (w i * uStar.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i
  have hf1_eq : fderiv ℝ (weightedSqDist w uStar) = fun x ↦ B_lin x - c_lin := by
    ext x y
    rw [(hasFDerivAt_weightedSqDist w uStar x).fderiv]
    simp only [B_lin, c_lin, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (w i * (x.ofLp i - uStar.ofLp i)) * y.ofLp i =
      (w i * x.ofLp i) * y.ofLp i - (w i * uStar.ofLp i) * y.ofLp i
    ring
  have hd2 : HasFDerivAt (fderiv ℝ (weightedSqDist w uStar)) B_lin u := by
    rw [hf1_eq]
    exact B_lin.hasFDerivAt.sub_const c_lin
  rw [hd2.fderiv]
  simp only [B_lin, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (w i * v.ofLp i) * v.ofLp i = w i * (v.ofLp i) ^ 2
  ring

/-! ### 2. Concave Parabolic Splitting Bound (`main.tex:498-520`) -/

/-- Parabolic remainder $\tilde{E}(Q, \tau, x^*) = \frac{8 Q}{\tau}\,\max\bigl(Q - \frac{3}{4}\tau
(x^*)^2,\; 0\bigr)$ controlling the positive part of the concave parabola
$\bigl(\tau(b_1 - x^2 - x x^* - (x^*)^2) + M + \gamma\bigr)(x - x^*)^2$ (`main.tex:498-519`). -/
def parabolicRemainder (τ Q xStar : ℝ) : ℝ :=
  (8 * Q / τ) * max (Q - (3 / 4) * τ * xStar ^ 2) 0

lemma parabolicRemainder_nonneg {τ Q : ℝ} (hτ : 0 < τ) (hQ : 0 ≤ Q) (xStar : ℝ) :
    0 ≤ parabolicRemainder τ Q xStar := by
  unfold parabolicRemainder
  exact mul_nonneg (div_nonneg (by linarith) hτ.le) (le_max_right _ _)

/-- **Concave parabola inequality (`main.tex:498-520`)**: for $\tau > 0$, $M, \gamma \in \mathbb{R}$
with $Q \coloneqq \tau b_1 + M + \gamma \ge 0$, and all $x, x^* \in \mathbb{R}$,
$$\bigl(\tau(b_1 - x^2 - x x^* - (x^*)^2) + M\bigr)(x - x^*)^2
  \le -\gamma (x - x^*)^2 + \mathrm{parabolicRemainder}(\tau, Q, x^*).$$ -/
theorem concave_parabola_bound {τ b₁ M γ : ℝ} (hτ : 0 < τ)
    (hQ : 0 ≤ τ * b₁ + M + γ) (xStar x : ℝ) :
    (τ * (b₁ - x ^ 2 - x * xStar - xStar ^ 2) + M) * (x - xStar) ^ 2 ≤
      -γ * (x - xStar) ^ 2 + parabolicRemainder τ (τ * b₁ + M + γ) xStar := by
  set Q := τ * b₁ + M + γ
  have hid : τ * (b₁ - x ^ 2 - x * xStar - xStar ^ 2) + M + γ =
      (Q - (3 / 4) * τ * xStar ^ 2) - τ * (x + xStar / 2) ^ 2 := by
    dsimp [Q]; ring
  suffices h : (τ * (b₁ - x ^ 2 - x * xStar - xStar ^ 2) + M + γ) * (x - xStar) ^ 2 ≤
      parabolicRemainder τ Q xStar by linarith
  rw [hid]
  rcases le_or_gt (Q - (3 / 4) * τ * xStar ^ 2) (τ * (x + xStar / 2) ^ 2) with hout | hin
  · have hnp : ((Q - (3 / 4) * τ * xStar ^ 2) - τ * (x + xStar / 2) ^ 2) * (x - xStar) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact hnp.trans (parabolicRemainder_nonneg hτ hQ xStar)
  · have hpos_top : 0 < Q - (3 / 4) * τ * xStar ^ 2 :=
      lt_of_le_of_lt (mul_nonneg hτ.le (sq_nonneg _)) hin
    have hxStar_sq : xStar ^ 2 ≤ (4 / (3 * τ)) * Q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hshift_sq : (x + xStar / 2) ^ 2 ≤ Q / τ := by
      rw [le_div_iff₀ hτ]
      linarith [sq_nonneg xStar, mul_nonneg (by positivity : (0 : ℝ) ≤ (3 / 4) * τ)
        (sq_nonneg xStar)]
    have hdiff_sq : (x - xStar) ^ 2 ≤ 8 * Q / τ := by
      have hdecomp : (x - xStar) ^ 2 ≤ 2 * (x + xStar / 2) ^ 2 + (9 / 2) * xStar ^ 2 := by
        nlinarith [sq_nonneg ((x + xStar / 2) + (3 / 2) * xStar)]
      have h92 : (9 / 2) * xStar ^ 2 ≤ 6 * Q / τ := by
        have hm := mul_le_mul_of_nonneg_left hxStar_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)
        have heq : (9 / 2 : ℝ) * ((4 / (3 * τ)) * Q) = 6 * Q / τ := by
          field_simp [hτ.ne']; ring
        linarith
      have h2 : 2 * (x + xStar / 2) ^ 2 ≤ 2 * (Q / τ) := by linarith
      have hsum : 2 * (Q / τ) + 6 * Q / τ = 8 * Q / τ := by ring
      linarith
    have hcoef_nn : 0 ≤ (Q - (3 / 4) * τ * xStar ^ 2) - τ * (x + xStar / 2) ^ 2 := by linarith
    have hcoef_le : (Q - (3 / 4) * τ * xStar ^ 2) - τ * (x + xStar / 2) ^ 2 ≤
        max (Q - (3 / 4) * τ * xStar ^ 2) 0 := by
      rw [max_eq_left hpos_top.le]
      linarith [mul_nonneg hτ.le (sq_nonneg (x + xStar / 2))]
    unfold parabolicRemainder
    calc
      ((Q - (3 / 4) * τ * xStar ^ 2) - τ * (x + xStar / 2) ^ 2) * (x - xStar) ^ 2
        ≤ max (Q - (3 / 4) * τ * xStar ^ 2) 0 * (8 * Q / τ) :=
          mul_le_mul hcoef_le hdiff_sq (sq_nonneg _) (le_max_right _ _)
      _ = (8 * Q / τ) * max (Q - (3 / 4) * τ * xStar ^ 2) 0 := mul_comm _ _

/-! ### 3. Single-Cell Lyapunov Function, `\eqref{LV1}`, `\eqref{LV2}`, and Theorem 2.5 -/

/-- Weight $\alpha = -\frac{b_0}{\varepsilon k a_0} > 0$ eliminating the mixed $D \epsilon_x
\epsilon_y$ term in `\eqref{LV1}` (`main.tex:455`). -/
def ICCParams.lyapunovAlpha (p : ICCParams) : ℝ :=
  -p.b₀ / (p.ε * p.k * p.a₀)

lemma ICCParams.lyapunovAlpha_pos (p : ICCParams) : 0 < p.lyapunovAlpha :=
  div_pos (neg_pos.mpr p.hb₀) (mul_pos (mul_pos p.hε p.hk) p.ha₀)

/-- Factor $\beta = \max\bigl\{1, -\frac{b_0}{\varepsilon k a_0}\bigr\} \ge 1$ (`main.tex:397`). -/
def ICCParams.lyapunovBeta (p : ICCParams) : ℝ :=
  max 1 p.lyapunovAlpha

lemma ICCParams.one_le_lyapunovBeta (p : ICCParams) : 1 ≤ p.lyapunovBeta :=
  le_max_left _ _

lemma ICCParams.lyapunovAlpha_le_lyapunovBeta (p : ICCParams) :
    p.lyapunovAlpha ≤ p.lyapunovBeta :=
  le_max_right _ _

lemma ICCParams.lyapunovBeta_pos (p : ICCParams) : 0 < p.lyapunovBeta :=
  lt_of_lt_of_le zero_lt_one p.one_le_lyapunovBeta

/-- Single-cell Lyapunov function
$V(\xi) = \frac{1}{2}(x - x^*)^2 + \frac{\alpha}{2}(y - y^*)^2 + \frac{1}{2}(z - z^*)^2$
(`main.tex:407`). -/
def ICCParams.lyapunov (p : ICCParams) (ξStar ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  weightedSqDist ![1, p.lyapunovAlpha, 1] ξStar ξ

/-- **Generator inequality `\eqref{LV1}`–`\eqref{LV2}` (`main.tex:420-531`)**: for any equilibrium
$\xi^* \in \mathcal{R}$, noise growth bound $K \ge 0$ on $\mathcal{R}$, and parameters
$\delta_1, \delta_2 > 0$, every $\xi \in \mathcal{R}$ satisfies
$$LV(\xi) \le \tilde{A}(x)\epsilon_x^2 + \tilde{B}\epsilon_y^2 + \tilde{C}\epsilon_z^2
  + \tilde{D}.$$
-/
theorem ICCParams.lyapunov_generator_le_parabolic (p : ICCParams)
    {ξStar : EuclideanSpace ℝ (Fin 3)} (heq : p.IsEquilibrium ξStar)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : ℝ}
    (hg_growth : ∀ ξ ∈ iccDomain,
      (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.ε * (g₂ ξ) ^ 2 ≤ K * (1 + ‖ξ‖ ^ 2))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ iccDomain) :
    let L₁ := p.τ * p.μ / p.z₀
    let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
    let ex := ξ.ofLp 0 - ξStar.ofLp 0
    let ey := ξ.ofLp 1 - ξStar.ofLp 1
    let ez := ξ.ofLp 2 - ξStar.ofLp 2
    fderiv ℝ (p.lyapunov ξStar) ξ (p.drift ξ) +
      (1 / 2) * ∑ k : Fin 2,
        fderiv ℝ (fderiv ℝ (p.lyapunov ξStar)) ξ
          (p.diffusionVec g₁ g₂ k ξ) (p.diffusionVec g₁ g₂ k ξ) ≤
      (p.τ * (p.b₁ - (ξ.ofLp 0) ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 2) +
        L₁ / (2 * δ₁) + L₂ / (2 * δ₂) + 2 * p.lyapunovBeta * K) * ex ^ 2 +
      (-(p.τ * p.b₀ * p.a₁ / p.a₀) + 2 * p.lyapunovBeta * K) * ey ^ 2 +
      (-(p.τ * p.ε / p.τz) + L₁ * δ₁ / 2 + L₂ * δ₂ / 2 + 2 * p.lyapunovBeta * K) * ez ^ 2 +
      2 * p.lyapunovBeta * K * (1 + ‖ξStar‖ ^ 2) := by
  intro L₁ L₂ ex ey ez
  obtain ⟨hzStar, hf0Star, hf1Star, hf2Star⟩ := (p.isEquilibrium_iff).mp heq
  have hd1 : fderiv ℝ (p.lyapunov ξStar) ξ (p.drift ξ) =
      ex * (p.drift ξ).ofLp 0 + p.lyapunovAlpha * ey * (p.drift ξ).ofLp 1 +
        ez * (p.drift ξ).ofLp 2 := by
    unfold ICCParams.lyapunov
    rw [fderiv_weightedSqDist_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ex, ey, ez]
    have h2 : (![1, p.lyapunovAlpha, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [h2]; ring
  have hd2 : (1 / 2) * ∑ k : Fin 2,
        fderiv ℝ (fderiv ℝ (p.lyapunov ξStar)) ξ
          (p.diffusionVec g₁ g₂ k ξ) (p.diffusionVec g₁ g₂ k ξ) =
      (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.lyapunovAlpha * p.ε * (g₂ ξ) ^ 2 := by
    unfold ICCParams.lyapunov
    rw [Fin.sum_univ_two, fderiv_fderiv_weightedSqDist_apply,
      fderiv_fderiv_weightedSqDist_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ICCParams.diffusionVec_zero, ICCParams.diffusionVec_one, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, Real.sq_sqrt p.hε.le]; ring
  rw [hd1, hd2]
  have hD_cancel : p.b₀ + p.lyapunovAlpha * p.ε * p.k * p.a₀ = 0 := by
    unfold ICCParams.lyapunovAlpha
    field_simp [p.hε.ne', p.hk.ne', p.ha₀.ne']
    ring
  have hB_eq : p.lyapunovAlpha * p.τ * p.ε * p.k * p.a₁ = -(p.τ * p.b₀ * p.a₁ / p.a₀) := by
    unfold ICCParams.lyapunovAlpha
    field_simp [p.hε.ne', p.hk.ne', p.ha₀.ne']
  have hLV1 : ex * (p.drift ξ).ofLp 0 + p.lyapunovAlpha * ey * (p.drift ξ).ofLp 1 +
        ez * (p.drift ξ).ofLp 2 =
      p.τ * (p.b₁ - (ξ.ofLp 0) ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 2) * ex ^ 2 +
        (-(p.τ * p.b₀ * p.a₁ / p.a₀)) * ey ^ 2 +
        (-(p.τ * p.ε / p.τz)) * ez ^ 2 -
        p.τ * (hillFeedback p.μ p.z₀ (ξ.ofLp 2) - hillFeedback p.μ p.z₀ (ξStar.ofLp 2)) * ex +
        p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
          sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) * ez := by
    simp only [ICCParams.drift_apply_zero, ICCParams.drift_apply_one, ICCParams.drift_apply_two]
    have hcub : (ξ.ofLp 0) ^ 3 - (ξStar.ofLp 0) ^ 3 =
        ((ξ.ofLp 0) ^ 2 + ξ.ofLp 0 * ξStar.ofLp 0 + (ξStar.ofLp 0) ^ 2) * ex := by
      dsimp only [ex]; ring
    have heq0 : p.b₀ * ξ.ofLp 1 + p.b₁ * ξ.ofLp 0 - (ξ.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (ξ.ofLp 2) =
        p.b₀ * ey + (p.b₁ - (ξ.ofLp 0) ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 2) * ex -
          (hillFeedback p.μ p.z₀ (ξ.ofLp 2) - hillFeedback p.μ p.z₀ (ξStar.ofLp 2)) := by
      have hp : (p.b₁ - (ξ.ofLp 0) ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 2) * ex =
          p.b₁ * ex - ((ξ.ofLp 0) ^ 2 + ξ.ofLp 0 * ξStar.ofLp 0 + (ξStar.ofLp 0) ^ 2) * ex := by
        ring
      rw [hp, ← hcub]
      dsimp only [ex, ey]; linarith [hf0Star]
    have heq1 : p.a₀ * ξ.ofLp 0 + p.a₁ * ξ.ofLp 1 + p.a₂ = p.a₀ * ex + p.a₁ * ey := by
      dsimp only [ex, ey]; linarith [hf1Star]
    have heq2 : sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) - (ξ.ofLp 2 - p.zb) / p.τz =
        (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
          sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) - ez / p.τz := by
      dsimp only [ez]
      have hsub : (ξ.ofLp 2 - p.zb) / p.τz - (ξStar.ofLp 2 - p.zb) / p.τz =
          (ξ.ofLp 2 - ξStar.ofLp 2) / p.τz := by ring
      linarith [hf2Star]
    rw [heq0, heq1, heq2]
    calc
      ex * (p.τ * (p.b₀ * ey +
          (p.b₁ - ξ.ofLp 0 ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - ξStar.ofLp 0 ^ 2) * ex -
          (hillFeedback p.μ p.z₀ (ξ.ofLp 2) - hillFeedback p.μ p.z₀ (ξStar.ofLp 2)))) +
        p.lyapunovAlpha * ey * (p.τ * p.ε * p.k * (p.a₀ * ex + p.a₁ * ey)) +
        ez * (p.τ * p.ε * ((sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
          sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) - ez / p.τz))
        = p.τ * (p.b₁ - ξ.ofLp 0 ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - ξStar.ofLp 0 ^ 2) * ex ^ 2 +
          (p.lyapunovAlpha * p.τ * p.ε * p.k * p.a₁) * ey ^ 2 +
          (-(p.τ * p.ε / p.τz)) * ez ^ 2 +
          p.τ * (p.b₀ + p.lyapunovAlpha * p.ε * p.k * p.a₀) * ex * ey -
          p.τ * (hillFeedback p.μ p.z₀ (ξ.ofLp 2) - hillFeedback p.μ p.z₀ (ξStar.ofLp 2)) * ex +
          p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
            sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) * ez := by ring
      _ = _ := by rw [hB_eq, hD_cancel]; ring
  rw [hLV1]
  have heqE : -p.τ * (hillFeedback p.μ p.z₀ (ξ.ofLp 2) -
      hillFeedback p.μ p.z₀ (ξStar.ofLp 2)) * ex ≤
      (L₁ / (2 * δ₁)) * ex ^ 2 + (L₁ * δ₁ / 2) * ez ^ 2 := by
    have hlip := abs_hillFeedback_sub_le p.hμ p.hz₀ hξ hzStar
    have hprod : |-p.τ * (hillFeedback p.μ p.z₀ (ξ.ofLp 2) -
        hillFeedback p.μ p.z₀ (ξStar.ofLp 2)) * ex| ≤ L₁ * (|ex| * |ez|) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos p.hτ]
      have hm := mul_le_mul_of_nonneg_left hlip p.hτ.le
      have hm2 := mul_le_mul_of_nonneg_right hm (abs_nonneg ex)
      dsimp only [L₁, ez]
      linarith [show p.τ * (p.μ / p.z₀ * |ez|) * |ex| =
        (p.τ * p.μ / p.z₀) * (|ex| * |ez|) by ring]
    have hyoung := young_mul_le |ex| |ez| hδ₁
    rw [sq_abs, sq_abs] at hyoung
    have hL₁_pos : 0 < L₁ := div_pos (mul_pos p.hτ p.hμ) p.hz₀
    have hm3 := mul_le_mul_of_nonneg_left hyoung hL₁_pos.le
    have hrw : L₁ * ((1 / (2 * δ₁)) * ex ^ 2 + (δ₁ / 2) * ez ^ 2) =
        (L₁ / (2 * δ₁)) * ex ^ 2 + (L₁ * δ₁ / 2) * ez ^ 2 := by ring
    linarith [le_abs_self (-p.τ * (hillFeedback p.μ p.z₀ (ξ.ofLp 2) -
      hillFeedback p.μ p.z₀ (ξStar.ofLp 2)) * ex)]
  have heqF : p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
      sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) * ez ≤
      (L₂ / (2 * δ₂)) * ex ^ 2 + (L₂ * δ₂ / 2) * ez ^ 2 := by
    have hlip := abs_sigmoidActivation_sub_le (xon := p.xon) p.hlam p.hρ
      (ξ.ofLp 0) (ξStar.ofLp 0)
    have hprod : |p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
        sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) * ez| ≤ L₂ * (|ex| * |ez|) := by
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos p.hτ p.hε)]
      have hm := mul_le_mul_of_nonneg_left hlip (mul_pos p.hτ p.hε).le
      have hm2 := mul_le_mul_of_nonneg_right hm (abs_nonneg ez)
      dsimp only [L₂, ex]
      linarith [show p.τ * p.ε * (p.lam * p.ρ / 4 * |ex|) * |ez| =
        (p.τ * p.ε * p.lam * p.ρ / 4) * (|ex| * |ez|) by ring]
    have hyoung := young_mul_le |ex| |ez| hδ₂
    rw [sq_abs, sq_abs] at hyoung
    have hL₂_pos : 0 < L₂ :=
      div_pos (mul_pos (mul_pos (mul_pos p.hτ p.hε) p.hlam) p.hρ) (by norm_num)
    have hm3 := mul_le_mul_of_nonneg_left hyoung hL₂_pos.le
    have hrw : L₂ * ((1 / (2 * δ₂)) * ex ^ 2 + (δ₂ / 2) * ez ^ 2) =
        (L₂ / (2 * δ₂)) * ex ^ 2 + (L₂ * δ₂ / 2) * ez ^ 2 := by ring
    linarith [le_abs_self (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
      sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0)) * ez)]
  have heqG : (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.lyapunovAlpha * p.ε * (g₂ ξ) ^ 2 ≤
      2 * p.lyapunovBeta * K * (1 + ex ^ 2 + ey ^ 2 + ez ^ 2 + ‖ξStar‖ ^ 2) := by
    have hK_nn : 0 ≤ K := by
      have h0 := hg_growth 0 (by simp)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        mul_one] at h0
      exact (by have := p.hε; positivity :
        0 ≤ (1 / 2) * (g₁ 0) ^ 2 + (1 / 2) * p.ε * (g₂ 0) ^ 2).trans h0
    have hβ1 : 1 ≤ p.lyapunovBeta := p.one_le_lyapunovBeta
    have hβα : p.lyapunovAlpha ≤ p.lyapunovBeta := p.lyapunovAlpha_le_lyapunovBeta
    have hβ_pos : 0 < p.lyapunovBeta := p.lyapunovBeta_pos
    have hscale : (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.lyapunovAlpha * p.ε * (g₂ ξ) ^ 2 ≤
        p.lyapunovBeta * ((1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.ε * (g₂ ξ) ^ 2) := by
      have hs1 := mul_le_mul_of_nonneg_right hβ1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (g₁ ξ)))
      have hs2 := mul_le_mul_of_nonneg_right hβα
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p.hε.le) (sq_nonneg (g₂ ξ)))
      linarith
    have hgrow := mul_le_mul_of_nonneg_left (hg_growth ξ hξ) hβ_pos.le
    have hnorm_split : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ex ^ 2 + ey ^ 2 + ez ^ 2 + ‖ξStar‖ ^ 2) := by
      have hsub (a b : ℝ) : a ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * b ^ 2 := by
        have h : (2 * b - a) ^ 2 = 2 * (a - b) ^ 2 + 2 * b ^ 2 - a ^ 2 := by ring
        linarith [h ▸ sq_nonneg (2 * b - a)]
      have hnξ : ‖ξ‖ ^ 2 = (ξ.ofLp 0) ^ 2 + (ξ.ofLp 1) ^ 2 + (ξ.ofLp 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, add_assoc]
      have hnStar : ‖ξStar‖ ^ 2 = (ξStar.ofLp 0) ^ 2 + (ξStar.ofLp 1) ^ 2 + (ξStar.ofLp 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, add_assoc]
      rw [hnξ, hnStar]
      dsimp only [ex, ey, ez]
      linarith [hsub (ξ.ofLp 0) (ξStar.ofLp 0), hsub (ξ.ofLp 1) (ξStar.ofLp 1),
        hsub (ξ.ofLp 2) (ξStar.ofLp 2)]
    have hm := mul_le_mul_of_nonneg_left hnorm_split (mul_nonneg hβ_pos.le hK_nn)
    linarith
  have heqG_exp : 2 * p.lyapunovBeta * K * (1 + ex ^ 2 + ey ^ 2 + ez ^ 2 + ‖ξStar‖ ^ 2) =
      2 * p.lyapunovBeta * K * ex ^ 2 + 2 * p.lyapunovBeta * K * ey ^ 2 +
        2 * p.lyapunovBeta * K * ez ^ 2 + 2 * p.lyapunovBeta * K * (1 + ‖ξStar‖ ^ 2) := by
    ring
  linarith

/-- Explicit closed-form oscillation bound constant $C(p, \xi^*, K) \ge 0$ in Theorem 2.5
(`\eqref{condi}`, `main.tex:399, 527-550`). -/
def ICCParams.singleCellAsymptoticConst (p : ICCParams)
    (ξStar : EuclideanSpace ℝ (Fin 3)) (K : ℝ) : ℝ :=
  let L₁ := p.τ * p.μ / p.z₀
  let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
  let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
  let c := min η_y (η_z / 2)
  let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z + 2 * p.lyapunovBeta * K
  let D_tilde := 2 * p.lyapunovBeta * K * (1 + ‖ξStar‖ ^ 2)
  let E_tilde := parabolicRemainder p.τ (p.τ * p.b₁ + M + c) (ξStar.ofLp 0)
  (D_tilde + E_tilde) / c

private lemma ICCParams.eta_pos_of_lt_threshold (p : ICCParams) {K : ℝ}
    (hK_lt : K < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta))) :
    0 < p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K ∧
      0 < p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K := by
  have hβ_pos := p.lyapunovBeta_pos
  have hK1 : K < p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta) :=
    lt_of_lt_of_le hK_lt (min_le_left _ _)
  have hK2 : K < p.τ * p.ε / (2 * p.τz * p.lyapunovBeta) :=
    lt_of_lt_of_le hK_lt (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) p.ha₀) hβ_pos)] at hK1
    rw [sub_pos, lt_div_iff₀ p.ha₀]
    linarith
  · rw [lt_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) p.hτz) hβ_pos)] at hK2
    rw [sub_pos, lt_div_iff₀ p.hτz]
    linarith

/-- **Trajectory-level Theorem 2.5 (`\label{th}`, `\eqref{condi}`, `main.tex:388-552`) under
standard Lean axioms**: for any equilibrium $\xi^* \in \mathcal{R}$ and any global strong $L^2$
solution $\xi_t$ of `\eqref{SICC}` starting in $\mathcal{R}$ under the noise threshold
$$K < \min\!\left\{\frac{\tau b_0 a_1}{2 a_0 \beta},\;
  \frac{\tau \varepsilon}{2 \tau_z \beta}\right\},$$
the Cesàro mean-square deviation around $\xi^*$ satisfies
$$\limsup_{t \to \infty} \frac{1}{t}\,
  \mathbb{E}\!\left[\int_0^t \|\xi_s - \xi^*\|^2\,\mathrm{d}s\right]
  \le \mathrm{singleCellAsymptoticConst}(p, \xi^*, K),$$
and in particular there exists a strictly positive constant $C > 0$ bounding the $\limsup$. -/
theorem ICCParams.cesaro_oscillation_bound_of_solution (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {ξStar : EuclideanSpace ℝ (Fin 3)} (heq : p.IsEquilibrium ξStar)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : ℝ}
    (hg_growth : ∀ ξ ∈ iccDomain,
      (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.ε * (g₂ ξ) ^ 2 ≤ K * (1 + ‖ξ‖ ^ 2))
    (hK_lt : K < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta)))
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hsol : p.IsStochasticSolution hB g₁ g₂ ξ₀ ξ)
    (hinit : ∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) :
    let q : ℝ → ℝ := fun t ↦ (1 / t) * ∫ ω, (∫ s in Ioc 0 t.toNNReal,
      ((ξ s ω).ofLp 0 - ξStar.ofLp 0) ^ 2 + ((ξ s ω).ofLp 1 - ξStar.ofLp 1) ^ 2 +
        ((ξ s ω).ofLp 2 - ξStar.ofLp 2) ^ 2 ∂nnvolume) ∂P
    IsBoundedUnder (· ≤ ·) atTop q ∧
      IsCoboundedUnder (· ≤ ·) atTop q ∧
      Filter.limsup q atTop ≤ p.singleCellAsymptoticConst ξStar K ∧
      ∃ C > 0, Filter.limsup q atTop ≤ C := by
  intro q
  have hK_nn : 0 ≤ K := by
    have h0 := hg_growth 0 (by simp)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    exact (by have := p.hε; positivity :
      0 ≤ (1 / 2) * (g₁ 0) ^ 2 + (1 / 2) * p.ε * (g₂ 0) ^ 2).trans h0
  have hβ_pos := p.lyapunovBeta_pos
  let L₁ := p.τ * p.μ / p.z₀
  let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  have hL₁_pos : 0 < L₁ := div_pos (mul_pos p.hτ p.hμ) p.hz₀
  have hL₂_pos : 0 < L₂ := by
    dsimp [L₂]; have := p.hτ; have := p.hε; have := p.hlam; have := p.hρ; positivity
  let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
  let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
  obtain ⟨hη_y_pos, hη_z_pos⟩ := p.eta_pos_of_lt_threshold hK_lt
  change 0 < η_y at hη_y_pos
  change 0 < η_z at hη_z_pos
  let c := min η_y (η_z / 2)
  have hc_pos : 0 < c := lt_min hη_y_pos (half_pos hη_z_pos)
  let δ₁ := η_z / (2 * L₁)
  let δ₂ := η_z / (2 * L₂)
  have hδ₁_pos : 0 < δ₁ := div_pos hη_z_pos (by positivity)
  have hδ₂_pos : 0 < δ₂ := div_pos hη_z_pos (by positivity)
  let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z + 2 * p.lyapunovBeta * K
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let D_tilde := 2 * p.lyapunovBeta * K * (1 + ‖ξStar‖ ^ 2)
  let E_tilde := parabolicRemainder p.τ (p.τ * p.b₁ + M + c) (ξStar.ofLp 0)
  have hQ_pos : 0 ≤ p.τ * p.b₁ + M + c := by have := p.hτ; have := p.hb₁; positivity
  have hC₁_nn : 0 ≤ D_tilde + E_tilde :=
    add_nonneg (by dsimp [D_tilde]; positivity) (parabolicRemainder_nonneg p.hτ hQ_pos _)
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
    (u.ofLp 0 - ξStar.ofLp 0) ^ 2 + (u.ofLp 1 - ξStar.ofLp 1) ^ 2 +
      (u.ofLp 2 - ξStar.ofLp 2) ^ 2
  have hψ_eq : ψ = weightedSqDist ![2, 2, 2] ξStar := by
    ext u; unfold ψ weightedSqDist; rw [Fin.sum_univ_three]
    have h2 : (![2, 2, 2] : Fin 3 → ℝ) 2 = 2 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]; ring
  have hw_nn : ∀ i : Fin 3, 0 ≤ (![1, p.lyapunovAlpha, 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [p.lyapunovAlpha_pos.le]
  have hw2_nn : ∀ i : Fin 3, 0 ≤ (![2, 2, 2] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hS : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ∈ iccDomain := fun T ↦ by
    filter_upwards [p.calcium_positivity_global hcW hsol hinit] with ω hω t _
    exact hω.1 t
  have hLV_all : ∀ (_ : ℝ≥0), ∀ u ∈ iccDomain,
      fderiv ℝ (p.lyapunov ξStar) u (p.drift u) +
        (1 / 2) * ∑ k : Fin 2,
          fderiv ℝ (fderiv ℝ (p.lyapunov ξStar)) u
            (p.diffusionVec g₁ g₂ k u) (p.diffusionVec g₁ g₂ k u) ≤
        (D_tilde + E_tilde) - c * ψ u := by
    intro _ u hu
    have hgen := p.lyapunov_generator_le_parabolic heq hg_growth hδ₁_pos hδ₂_pos hu
    have hM_eq : L₁ / (2 * δ₁) + L₂ / (2 * δ₂) + 2 * p.lyapunovBeta * K = M := by
      dsimp [δ₁, δ₂, M]
      field_simp [hL₁_pos.ne', hL₂_pos.ne', hη_z_pos.ne']
    have hC_eq : -(p.τ * p.ε / p.τz) + L₁ * δ₁ / 2 + L₂ * δ₂ / 2 + 2 * p.lyapunovBeta * K =
        -(η_z / 2) := by
      dsimp [δ₁, δ₂, η_z]
      field_simp [hL₁_pos.ne', hL₂_pos.ne']
      ring
    have hB_eq : -(p.τ * p.b₀ * p.a₁ / p.a₀) + 2 * p.lyapunovBeta * K = -η_y := by
      dsimp [η_y]; ring
    have hpar := concave_parabola_bound (b₁ := p.b₁) (M := M) (γ := c)
      p.hτ hQ_pos (ξStar.ofLp 0) (u.ofLp 0)
    have hc_le_y : c ≤ η_y := min_le_left _ _
    have hc_le_z : c ≤ η_z / 2 := min_le_right _ _
    dsimp only [ψ] at *
    dsimp only [L₁, L₂] at hM_eq hC_eq
    have hA_M :
        p.τ * (p.b₁ - u.ofLp 0 ^ 2 - u.ofLp 0 * ξStar.ofLp 0 - ξStar.ofLp 0 ^ 2) +
          p.τ * p.μ / p.z₀ / (2 * δ₁) + p.τ * p.ε * p.lam * p.ρ / 4 / (2 * δ₂) +
          2 * p.lyapunovBeta * K =
        p.τ * (p.b₁ - u.ofLp 0 ^ 2 - u.ofLp 0 * ξStar.ofLp 0 - ξStar.ofLp 0 ^ 2) + M := by
      linarith [hM_eq]
    rw [hA_M, hB_eq, hC_eq] at hgen
    linarith [mul_le_mul_of_nonneg_right hc_le_y (sq_nonneg (u.ofLp 1 - ξStar.ofLp 1)),
      mul_le_mul_of_nonneg_right hc_le_z (sq_nonneg (u.ofLp 2 - ξStar.ofLp 2))]
  have hres := hsol.limsup_cesaro_le_of_lyapunov hcW hS
    (contDiff_weightedSqDist ![1, p.lyapunovAlpha, 1] ξStar)
    (weightedSqDist_nonneg hw_nn ξStar)
    (weightedSqDist_quad_le hw_nn ξStar)
    (hψ_eq ▸ (contDiff_weightedSqDist ![2, 2, 2] ξStar).continuous)
    (hψ_eq ▸ weightedSqDist_nonneg hw2_nn ξStar)
    (hψ_eq ▸ weightedSqDist_quad_le hw2_nn ξStar)
    hC₁_nn hc_pos hLV_all
  refine ⟨hres.1, hres.2.1, hres.2.2, ⟨max (p.singleCellAsymptoticConst ξStar K) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hres.2.2.trans (le_max_left _ _)⟩⟩

/-- **Full Theorem 2.5 (`\label{th}`, `main.tex:388-402`)**: combining Theorem 2.3
with the Lyapunov oscillation estimate yields global strong existence, positivity, and
`\eqref{condi}` for `\eqref{SICC}` whenever `\eqref{ICC}` possesses a unique globally asymptotically
stable equilibrium $\xi^* \in \mathcal{R}$. -/
theorem ICCParams.theorem_2_5_asymptotic_oscillation (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {ξStar : EuclideanSpace ℝ (Fin 3)}
    (hGAS : ODE.IsGloballyAsymptoticallyStableIn p.drift iccDomain ξStar)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ u v : EuclideanSpace ℝ (Fin 3),
      u ∈ iccDomain → v ∈ iccDomain → ‖u‖ ≤ n → ‖v‖ ≤ n →
        |g₁ u - g₁ v| ≤ L_g * ‖u - v‖ ∧ |g₂ u - g₂ v| ≤ L_g * ‖u - v‖)
    (hg_growth : ∀ ξ ∈ iccDomain,
      (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.ε * (g₂ ξ) ^ 2 ≤ K * (1 + ‖ξ‖ ^ 2))
    (hK_lt : K < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta)))
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀_lp : MemLp ξ₀ 2 P)
    (hξ₀_dom : ∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) :
    ∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      p.IsStochasticSolution hB g₁ g₂ ξ₀ ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ iccDomain) ∧
      let q : ℝ → ℝ := fun t ↦ (1 / t) * ∫ ω, (∫ s in Ioc 0 t.toNNReal,
        ((ξ s ω).ofLp 0 - ξStar.ofLp 0) ^ 2 + ((ξ s ω).ofLp 1 - ξStar.ofLp 1) ^ 2 +
          ((ξ s ω).ofLp 2 - ξStar.ofLp 2) ^ 2 ∂nnvolume) ∂P
      IsBoundedUnder (· ≤ ·) atTop q ∧
        IsCoboundedUnder (· ≤ ·) atTop q ∧
        ∃ C > 0, Filter.limsup q atTop ≤ C := by
  obtain ⟨ξ, hsol, hdom, _⟩ := p.exists_unique_stochasticSolution hB hcW
    hg₁_meas hg₂_meas hg_lip hg_growth hξ₀_meas hξ₀_lp hξ₀_dom
  obtain ⟨hbdd, hcobdd, _, C, hC_pos, hlim⟩ := p.cesaro_oscillation_bound_of_solution hcW
    (p.isEquilibrium_of_isGloballyAsymptoticallyStableIn hGAS) hg_growth hK_lt hsol hξ₀_dom
  exact ⟨ξ, hsol, hdom, hbdd, hcobdd, C, hC_pos, hlim⟩

/-! ### 4. Remark 2.6 (`\label{remark2}`, `main.tex:554-564`) and Non-Vacuity Witness -/

/-- **Remark 2.6 (`\label{remark2}`, `main.tex:557-560`)**:
1. `parabolicRemainder` decreases monotonically as $|x^*|$ increases (`|x₁^*| ≤ |x₂^*|`);
2. when $\frac{3}{4}\tau (x^*)^2 \ge Q$ (equilibrium sufficiently far from the fold curves
   $\Gamma^\pm$), `parabolicRemainder` vanishes identically ($\tilde{E} = 0$). -/
theorem parabolicRemainder_antitone_and_vanishing {τ Q : ℝ} (hτ : 0 < τ) (hQ : 0 ≤ Q) :
    (∀ x₁ x₂ : ℝ, |x₁| ≤ |x₂| → parabolicRemainder τ Q x₂ ≤ parabolicRemainder τ Q x₁) ∧
      (∀ xStar : ℝ, Q ≤ (3 / 4) * τ * xStar ^ 2 → parabolicRemainder τ Q xStar = 0) := by
  refine ⟨fun x₁ x₂ habs ↦ ?_, fun xStar hfar ↦ ?_⟩
  · unfold parabolicRemainder
    have hsq : x₁ ^ 2 ≤ x₂ ^ 2 := by
      rw [← sq_abs, ← sq_abs x₂]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine mul_le_mul_of_nonneg_left (max_le_max_right 0 ?_) (div_nonneg (by linarith) hτ.le)
    linarith [mul_le_mul_of_nonneg_left hsq (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hτ).le]
  · unfold parabolicRemainder
    rw [max_eq_right (by linarith), mul_zero]

/-- **Remark 2.6 deterministic global asymptotic stability (`main.tex:557`)**: when $K = 0$ and an
equilibrium $\xi^* \in \mathcal{R}$ lies sufficiently far past the fold curves that
$\frac{3}{4}\tau (x^*)^2 > \tau b_1 + \frac{L_1}{2\delta_1} + \frac{L_2}{2\delta_2}$ for some
$\delta_1, \delta_2 > 0$ with $-\frac{\tau \varepsilon}{\tau_z} + \frac{L_1 \delta_1}{2} +
\frac{L_2 \delta_2}{2} < 0$, $\xi^*$ is the **unique** equilibrium of `\eqref{ICC}` in $\mathcal{R}$
and is globally asymptotically stable (`ODE.IsGloballyAsymptoticallyStableIn`). -/
theorem ICCParams.deterministic_GAS_of_far_from_folds (p : ICCParams)
    {ξStar : EuclideanSpace ℝ (Fin 3)} (heq : p.IsEquilibrium ξStar)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hC_neg : -(p.τ * p.ε / p.τz) + (p.τ * p.μ / p.z₀) * δ₁ / 2 +
      (p.τ * p.ε * p.lam * p.ρ / 4) * δ₂ / 2 < 0)
    (hA_neg : p.τ * (p.b₁ - (3 / 4) * (ξStar.ofLp 0) ^ 2) +
      (p.τ * p.μ / p.z₀) / (2 * δ₁) + (p.τ * p.ε * p.lam * p.ρ / 4) / (2 * δ₂) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn p.drift iccDomain ξStar ∧
      ∀ η, p.IsEquilibrium η → η = ξStar := by
  let L₁ := p.τ * p.μ / p.z₀
  let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  let cA := -(p.τ * (p.b₁ - (3 / 4) * (ξStar.ofLp 0) ^ 2) + L₁ / (2 * δ₁) + L₂ / (2 * δ₂))
  let cB := p.τ * p.b₀ * p.a₁ / p.a₀
  let cC := -(-(p.τ * p.ε / p.τz) + L₁ * δ₁ / 2 + L₂ * δ₂ / 2)
  have hcA_pos : 0 < cA := neg_pos.mpr hA_neg
  have hcB_pos : 0 < cB := div_pos
    (by rw [mul_assoc]; exact mul_pos p.hτ (mul_pos_of_neg_of_neg p.hb₀ p.ha₁)) p.ha₀
  have hcC_pos : 0 < cC := neg_pos.mpr hC_neg
  let c_min := min cA (min cB cC)
  have hc_min_pos : 0 < c_min := lt_min hcA_pos (lt_min hcB_pos hcC_pos)
  let m := min 1 p.lyapunovAlpha
  have hm_pos : 0 < m := lt_min zero_lt_one p.lyapunovAlpha_pos
  let β := p.lyapunovBeta
  have hβ_pos : 0 < β := p.lyapunovBeta_pos
  let κ := 2 * c_min / β
  have hκ_pos : 0 < κ := div_pos (by linarith) hβ_pos
  have hv_sq (v : EuclideanSpace ℝ (Fin 3)) :
      ‖v - ξStar‖ ^ 2 = (v.ofLp 0 - ξStar.ofLp 0) ^ 2 +
        (v.ofLp 1 - ξStar.ofLp 1) ^ 2 + (v.ofLp 2 - ξStar.ofLp 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have hV_low (v : EuclideanSpace ℝ (Fin 3)) :
      (m / 2) * ‖v - ξStar‖ ^ 2 ≤ p.lyapunov ξStar v := by
    have hmin1 : m ≤ 1 := min_le_left _ _
    have hminα : m ≤ p.lyapunovAlpha := min_le_right _ _
    rw [hv_sq]; unfold ICCParams.lyapunov weightedSqDist; rw [Fin.sum_univ_three]
    have hw2 : (![1, p.lyapunovAlpha, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw2]
    linarith [mul_le_mul_of_nonneg_right hmin1 (sq_nonneg (v.ofLp 0 - ξStar.ofLp 0)),
      mul_le_mul_of_nonneg_right hminα (sq_nonneg (v.ofLp 1 - ξStar.ofLp 1)),
      mul_le_mul_of_nonneg_right hmin1 (sq_nonneg (v.ofLp 2 - ξStar.ofLp 2))]
  have hV_high (v : EuclideanSpace ℝ (Fin 3)) :
      p.lyapunov ξStar v ≤ (β / 2) * ‖v - ξStar‖ ^ 2 := by
    rw [hv_sq]; unfold ICCParams.lyapunov weightedSqDist; rw [Fin.sum_univ_three]
    have hw2 : (![1, p.lyapunovAlpha, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw2]
    linarith [mul_le_mul_of_nonneg_right p.one_le_lyapunovBeta
        (sq_nonneg (v.ofLp 0 - ξStar.ofLp 0)),
      mul_le_mul_of_nonneg_right p.lyapunovAlpha_le_lyapunovBeta
        (sq_nonneg (v.ofLp 1 - ξStar.ofLp 1)),
      mul_le_mul_of_nonneg_right p.one_le_lyapunovBeta
        (sq_nonneg (v.ofLp 2 - ξStar.ofLp 2))]
  have hV_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ p.lyapunov ξStar v :=
    (mul_nonneg (div_nonneg hm_pos.le (by norm_num)) (sq_nonneg _)).trans (hV_low v)
  have hderiv_le (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ∈ iccDomain) :
      fderiv ℝ (p.lyapunov ξStar) ξ (p.drift ξ) ≤ -κ * p.lyapunov ξStar ξ := by
    have h0 := p.lyapunov_generator_le_parabolic heq
      (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0) (K := 0)
      (fun _ _ ↦ by simp) hδ₁ hδ₂ hξ
    have hdiff0 : ∑ k : Fin 2, fderiv ℝ (fderiv ℝ (p.lyapunov ξStar)) ξ
        (p.diffusionVec (fun _ ↦ 0) (fun _ ↦ 0) k ξ)
        (p.diffusionVec (fun _ ↦ 0) (fun _ ↦ 0) k ξ) = 0 := by
      unfold ICCParams.lyapunov
      rw [Fin.sum_univ_two, fderiv_fderiv_weightedSqDist_apply,
        fderiv_fderiv_weightedSqDist_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Matrix.cons_val]
    rw [hdiff0] at h0
    simp only [mul_zero, zero_mul, add_zero] at h0
    have hparab : p.τ * (p.b₁ - (ξ.ofLp 0) ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 2) +
        L₁ / (2 * δ₁) + L₂ / (2 * δ₂) ≤ -cA := by
      have hsq : p.b₁ - (ξ.ofLp 0) ^ 2 - ξ.ofLp 0 * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 2 =
          (p.b₁ - (3 / 4) * (ξStar.ofLp 0) ^ 2) - (ξ.ofLp 0 + ξStar.ofLp 0 / 2) ^ 2 := by ring
      rw [hsq]
      dsimp [cA]
      linarith [mul_nonneg p.hτ.le (sq_nonneg (ξ.ofLp 0 + ξStar.ofLp 0 / 2))]
    have hcminA : c_min ≤ cA := min_le_left _ _
    have hcminB : c_min ≤ cB := (min_le_right _ _).trans (min_le_left _ _)
    have hcminC : c_min ≤ cC := (min_le_right _ _).trans (min_le_right _ _)
    have hnorm_le : fderiv ℝ (p.lyapunov ξStar) ξ (p.drift ξ) ≤ -c_min * ‖ξ - ξStar‖ ^ 2 := by
      rw [hv_sq]
      have hmA := mul_le_mul_of_nonneg_right hparab (sq_nonneg (ξ.ofLp 0 - ξStar.ofLp 0))
      have hmA' := mul_le_mul_of_nonneg_right (neg_le_neg hcminA)
        (sq_nonneg (ξ.ofLp 0 - ξStar.ofLp 0))
      have hmB := mul_le_mul_of_nonneg_right (neg_le_neg hcminB)
        (sq_nonneg (ξ.ofLp 1 - ξStar.ofLp 1))
      have hmC := mul_le_mul_of_nonneg_right (neg_le_neg hcminC)
        (sq_nonneg (ξ.ofLp 2 - ξStar.ofLp 2))
      dsimp only [cB, cC, L₁, L₂] at *
      linarith
    have hκV : κ * p.lyapunov ξStar ξ ≤ c_min * ‖ξ - ξStar‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (hV_high ξ) hκ_pos.le
      have hrew : κ * (β / 2) = c_min := by
        dsimp [κ]; field_simp [hβ_pos.ne']
      rwa [← mul_assoc, hrew] at hm
    linarith
  have hlocal_decay {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
      (hT : 0 ≤ T) (hx : ODE.IsLocalForwardODESol p.drift Set.univ (x 0) T x)
      (hx0_dom : x 0 ∈ iccDomain) {t : ℝ} (ht : t ∈ Icc 0 T) :
      Real.exp (κ * t) * p.lyapunov ξStar (x t) ≤ p.lyapunov ξStar (x 0) := by
    have hpos_T := (p.calcium_positivity_of_localForwardODESol hT hx hx0_dom).1
    let E : ℝ → ℝ := fun s ↦ Real.exp (κ * s) * p.lyapunov ξStar (x s)
    change E t ≤ p.lyapunov ξStar (x 0)
    have hE0 : E 0 = p.lyapunov ξStar (x 0) := by simp [E]
    rw [← hE0]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_rfl
    · have hcV : ContinuousOn (fun s ↦ p.lyapunov ξStar (x s)) (Icc 0 t) :=
        (contDiff_weightedSqDist ![1, p.lyapunovAlpha, 1] ξStar).continuous.comp_continuousOn
          (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
      have hcE : ContinuousOn E (Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcV
      have hdE : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt E (Real.exp (κ * s) * (κ * p.lyapunov ξStar (x s) +
            fderiv ℝ (p.lyapunov ξStar) (x s) (p.drift (x s)))) s := by
        intro s hs
        have hVx : HasDerivAt (fun r ↦ p.lyapunov ξStar (x r))
            (fderiv ℝ (p.lyapunov ξStar) (x s) (p.drift (x s))) s :=
          (((contDiff_weightedSqDist ![1, p.lyapunovAlpha, 1] ξStar).differentiable
            (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
              (hx.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (κ * r))
            (Real.exp (κ * s) * (κ * 1)) s :=
          ((hasDerivAt_id s).const_mul κ).exp
        convert hexp.mul hVx using 1
        ring
      obtain ⟨s₀, hs₀, hslope⟩ := exists_hasDerivAt_eq_slope E _ ht_pos hcE hdE
      have hd_nonpos : Real.exp (κ * s₀) * (κ * p.lyapunov ξStar (x s₀) +
          fderiv ℝ (p.lyapunov ξStar) (x s₀) (p.drift (x s₀))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [hderiv_le (x s₀) (hpos_T s₀ ⟨hs₀.1.le, hs₀.2.le.trans ht.2⟩)])
      rw [sub_zero] at hslope
      have hdiff : E t - E 0 = Real.exp (κ * s₀) * (κ * p.lyapunov ξStar (x s₀) +
          fderiv ℝ (p.lyapunov ξStar) (x s₀) (p.drift (x s₀))) * t := by
        field_simp [ht_pos.ne'] at hslope; linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hd_nonpos ht_pos.le]
  have hLyap : ODE.IsLyapunovStable p.drift ξStar := by
    rw [ODE.isLyapunovStable_iff]
    refine ⟨heq.2, fun ε hε ↦ ?_⟩
    have hzStar_pos : 0 < ξStar.ofLp 2 := heq.z_pos
    let δ := min (ξStar.ofLp 2) (ε * Real.sqrt (m / β))
    have hδ_pos : 0 < δ :=
      lt_min hzStar_pos (mul_pos hε (Real.sqrt_pos.mpr (div_pos hm_pos hβ_pos)))
    refine ⟨δ, hδ_pos, fun T hT x hx hx0 t ht ↦ ?_⟩
    have hx0_dom : x 0 ∈ iccDomain := by
      have hcoord : |(x 0).ofLp 2 - ξStar.ofLp 2| ≤ ‖x 0 - ξStar‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x 0 - ξStar) (2 : Fin 3)
      have hlt_z : |(x 0).ofLp 2 - ξStar.ofLp 2| < ξStar.ofLp 2 :=
        lt_of_le_of_lt hcoord (lt_of_lt_of_le hx0 (min_le_left _ _))
      have hsub := neg_abs_le ((x 0).ofLp 2 - ξStar.ofLp 2)
      rw [mem_iccDomain_iff]
      linarith
    have hdecay := hlocal_decay hT hx hx0_dom ht
    have hVt_le : p.lyapunov ξStar (x t) ≤ p.lyapunov ξStar (x 0) :=
      calc
        p.lyapunov ξStar (x t) = 1 * p.lyapunov ξStar (x t) := (one_mul _).symm
        _ ≤ Real.exp (κ * t) * p.lyapunov ξStar (x t) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hκ_pos.le ht.1))
            (hV_nonneg (x t))
        _ ≤ p.lyapunov ξStar (x 0) := hdecay
    have hnorm0_lt : ‖x 0 - ξStar‖ < ε * Real.sqrt (m / β) :=
      lt_of_lt_of_le hx0 (min_le_right _ _)
    have hnorm0_sq : ‖x 0 - ξStar‖ ^ 2 < ε ^ 2 * (m / β) := by
      have hsq := pow_lt_pow_left₀ hnorm0_lt (norm_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [mul_pow, Real.sq_sqrt (div_nonneg hm_pos.le hβ_pos.le)] at hsq
    have hm_lt : (m / 2) * ‖x t - ξStar‖ ^ 2 < (m / 2) * ε ^ 2 := by
      have hstep := (hV_low (x t)).trans (hVt_le.trans (hV_high (x 0)))
      have hβ_lt : (β / 2) * ‖x 0 - ξStar‖ ^ 2 < (β / 2) * (ε ^ 2 * (m / β)) :=
        mul_lt_mul_of_pos_left hnorm0_sq (half_pos hβ_pos)
      have hsimp : (β / 2) * (ε ^ 2 * (m / β)) = (m / 2) * ε ^ 2 := by
        field_simp [hβ_pos.ne']
      linarith
    have hsq_lt : ‖x t - ξStar‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hm_lt (div_nonneg hm_pos.le (by norm_num))
    nlinarith [norm_nonneg (x t - ξStar)]
  have hGAS : ODE.IsGloballyAsymptoticallyStableIn p.drift iccDomain ξStar := by
    rw [ODE.isGloballyAsymptoticallyStableIn_iff]
    refine ⟨heq.1, hLyap, fun u hu hu0 ↦ ?_⟩
    have hnorm_decay (t : ℝ) (ht : 0 ≤ t) :
        ‖u t - ξStar‖ ^ 2 ≤ ((2 / m) * p.lyapunov ξStar (u 0)) * Real.exp (-κ * t) := by
      have hEt := hlocal_decay ht (hu.restrict_Icc ht) hu0 ⟨ht, le_rfl⟩
      have hVt : p.lyapunov ξStar (u t) ≤ p.lyapunov ξStar (u 0) * Real.exp (-κ * t) := by
        have hmul := mul_le_mul_of_nonneg_right hEt (Real.exp_pos (-κ * t)).le
        have hexp1 : p.lyapunov ξStar (u t) * (Real.exp (κ * t) * Real.exp (-κ * t)) =
            p.lyapunov ξStar (u t) := by
          rw [← Real.exp_add]; simp
        linarith
      have hm1 := mul_le_mul_of_nonneg_left (hV_low (u t))
        (div_pos (by norm_num : (0 : ℝ) < 2) hm_pos).le
      have hcancel : (2 / m) * ((m / 2) * ‖u t - ξStar‖ ^ 2) = ‖u t - ξStar‖ ^ 2 := by
        field_simp [hm_pos.ne']
      have hm2 := mul_le_mul_of_nonneg_left hVt (div_pos (by norm_num : (0 : ℝ) < 2) hm_pos).le
      linarith
    have hsq_tendsto : Tendsto (fun t : ℝ ↦ ‖u t - ξStar‖ ^ 2) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ ((2 / m) * p.lyapunov ξStar (u 0)) *
          Real.exp (-κ * t)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
          Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ_pos)
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul
          ((2 / m) * p.lyapunov ξStar (u 0))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (.of_forall fun t ↦ sq_nonneg _)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnorm_decay t ht)
    have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖u t - ξStar‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
  exact ⟨hGAS, fun η hη ↦ p.eq_of_isGloballyAsymptoticallyStableIn_of_isEquilibrium hGAS hη⟩

/-- **Remark 2.6 general far-from-folds simplification (`\label{remark2}`, `main.tex:557`)**:
for any admissible noise level $0 \le K < \min\{\frac{\tau b_0 a_1}{2 a_0 \beta},
\frac{\tau \varepsilon}{2 \tau_z \beta}\}$, whenever the equilibrium $\xi^*$ lies sufficiently
far past the fold curves $\Gamma^\pm$ that $\frac{3}{4}\tau (x^*)^2 \ge \tau b_1 + M + c$, the
parabolic remainder $\tilde{E}$ vanishes and `singleCellAsymptoticConst p ξStar K` reduces to the
pure noise contribution $\tilde{D} / c = \frac{2 \beta K (1 + \|\xi^*\|^2)}{c}$. -/
theorem ICCParams.singleCellAsymptoticConst_of_far_from_folds (p : ICCParams)
    (ξStar : EuclideanSpace ℝ (Fin 3)) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_lt : K < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta)))
    (hfar :
      let L₁ := p.τ * p.μ / p.z₀
      let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
      let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
      let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
      let c := min η_y (η_z / 2)
      let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z + 2 * p.lyapunovBeta * K
      p.τ * p.b₁ + M + c ≤ (3 / 4) * p.τ * (ξStar.ofLp 0) ^ 2) :
    let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
    let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
    let c := min η_y (η_z / 2)
    p.singleCellAsymptoticConst ξStar K =
      (2 * p.lyapunovBeta * K * (1 + ‖ξStar‖ ^ 2)) / c := by
  dsimp only at hfar ⊢
  unfold ICCParams.singleCellAsymptoticConst
  obtain ⟨hη_y_pos, hη_z_pos⟩ := p.eta_pos_of_lt_threshold hK_lt
  have hβ_pos := p.lyapunovBeta_pos
  have hc_pos : 0 < min (p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K)
      ((p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) / 2) :=
    lt_min hη_y_pos (half_pos hη_z_pos)
  have hQ_nn : 0 ≤ p.τ * p.b₁ +
      ((p.τ * p.μ / p.z₀) ^ 2 / (p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) +
        (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2 /
          (p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) +
        2 * p.lyapunovBeta * K) +
      min (p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K)
        ((p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) / 2) := by
    have := p.hτ; have := p.hb₁; have := hη_z_pos; have := hc_pos; positivity
  dsimp only
  rw [(parabolicRemainder_antitone_and_vanishing p.hτ hQ_nn).2 (ξStar.ofLp 0) hfar, add_zero]

/-- **Remark 2.6 vanishing of $C(p, \xi^*, 0)$ far from the fold curves (`\label{remark2}`,
`main.tex:557`)**: when $K = 0$ and the equilibrium $\xi^*$ lies sufficiently far past the fold
curves $\Gamma^\pm$ that $\frac{3}{4}\tau (x^*)^2 \ge \tau b_1 + M + c$, the asymptotic
oscillation constant `singleCellAsymptoticConst p ξStar 0` vanishes identically. -/
theorem ICCParams.singleCellAsymptoticConst_eq_zero_of_far_from_folds (p : ICCParams)
    (ξStar : EuclideanSpace ℝ (Fin 3))
    (hfar :
      let L₁ := p.τ * p.μ / p.z₀
      let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
      let η_y := p.τ * p.b₀ * p.a₁ / p.a₀
      let η_z := p.τ * p.ε / p.τz
      let c := min η_y (η_z / 2)
      let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z
      p.τ * p.b₁ + M + c ≤ (3 / 4) * p.τ * (ξStar.ofLp 0) ^ 2) :
    p.singleCellAsymptoticConst ξStar 0 = 0 := by
  have hK_lt : (0 : ℝ) < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta)) := by
    refine lt_min ?_ ?_
    · exact div_pos (by rw [mul_assoc]; exact mul_pos p.hτ (mul_pos_of_neg_of_neg p.hb₀ p.ha₁))
        (mul_pos (mul_pos (by norm_num) p.ha₀) p.lyapunovBeta_pos)
    · exact div_pos (mul_pos p.hτ p.hε)
        (mul_pos (mul_pos (by norm_num) p.hτz) p.lyapunovBeta_pos)
  have h0 := p.singleCellAsymptoticConst_of_far_from_folds ξStar le_rfl hK_lt
    (by simpa only [mul_zero, sub_zero, add_zero] using hfar)
  simpa only [mul_zero, zero_mul, zero_div] using h0

/-- **Remark 2.6 monotonicity in the noise level $K$ (`\label{remark2}`, `main.tex:561-562`)**:
for any equilibrium $\xi^* \in \mathbb{R}^3$ and admissible noise intensities
$0 \le K_1 \le K_2 < \min\{\frac{\tau b_0 a_1}{2 a_0 \beta}, \frac{\tau \varepsilon}{2 \tau_z
\beta}\}$, the oscillation bound constant satisfies
`singleCellAsymptoticConst p ξStar K₁ ≤ singleCellAsymptoticConst p ξStar K₂`. -/
theorem ICCParams.singleCellAsymptoticConst_monotone_K (p : ICCParams)
    (ξStar : EuclideanSpace ℝ (Fin 3)) {K₁ K₂ : ℝ}
    (hK₁_nn : 0 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (hK₂_lt : K₂ < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta))) :
    p.singleCellAsymptoticConst ξStar K₁ ≤ p.singleCellAsymptoticConst ξStar K₂ := by
  unfold ICCParams.singleCellAsymptoticConst
  dsimp only
  set β := p.lyapunovBeta
  have hβ_pos : 0 < β := p.lyapunovBeta_pos
  set L₁ := p.τ * p.μ / p.z₀
  set L₂ := p.τ * p.ε * p.lam * p.ρ / 4
  set η_y₀ := p.τ * p.b₀ * p.a₁ / p.a₀
  set η_z₀ := p.τ * p.ε / p.τz
  set η_y1 := η_y₀ - 2 * β * K₁
  set η_y2 := η_y₀ - 2 * β * K₂
  set η_z1 := η_z₀ - 2 * β * K₁
  set η_z2 := η_z₀ - 2 * β * K₂
  set c₁ := min η_y1 (η_z1 / 2)
  set c₂ := min η_y2 (η_z2 / 2)
  set M₁ := L₁ ^ 2 / η_z1 + L₂ ^ 2 / η_z1 + 2 * β * K₁
  set M₂ := L₁ ^ 2 / η_z2 + L₂ ^ 2 / η_z2 + 2 * β * K₂
  set Q₁ := p.τ * p.b₁ + M₁ + c₁
  set Q₂ := p.τ * p.b₁ + M₂ + c₂
  set D₁ := 2 * β * K₁ * (1 + ‖ξStar‖ ^ 2)
  set D₂ := 2 * β * K₂ * (1 + ‖ξStar‖ ^ 2)
  set E₁ := parabolicRemainder p.τ Q₁ (ξStar.ofLp 0)
  set E₂ := parabolicRemainder p.τ Q₂ (ξStar.ofLp 0)
  obtain ⟨hη_y2_pos, hη_z2_pos⟩ := p.eta_pos_of_lt_threshold hK₂_lt
  change 0 < η_y2 at hη_y2_pos
  change 0 < η_z2 at hη_z2_pos
  have hη_y_le : η_y2 ≤ η_y1 := by dsimp [η_y1, η_y2]; nlinarith
  have hη_z_le : η_z2 ≤ η_z1 := by dsimp [η_z1, η_z2]; nlinarith
  have hη_z1_pos : 0 < η_z1 := lt_of_lt_of_le hη_z2_pos hη_z_le
  have hc2_pos : 0 < c₂ := lt_min hη_y2_pos (half_pos hη_z2_pos)
  have hc_le : c₂ ≤ c₁ := min_le_min hη_y_le (by linarith)
  have hc1_pos : 0 < c₁ := lt_of_lt_of_le hc2_pos hc_le
  have hK2_nn : 0 ≤ K₂ := hK₁_nn.trans hK₁₂
  have hD_le : D₁ ≤ D₂ := by
    dsimp [D₁, D₂]
    have hnorm_pos : 0 ≤ 1 + ‖ξStar‖ ^ 2 := by positivity
    nlinarith
  have hD2_nn : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have h2βc (K : ℝ) :
      2 * β * K + min (η_y₀ - 2 * β * K) ((η_z₀ - 2 * β * K) / 2) =
        min η_y₀ (η_z₀ / 2 + β * K) := by
    rw [add_min]
    congr 1 <;> ring
  have h2βc_le : 2 * β * K₁ + c₁ ≤ 2 * β * K₂ + c₂ := by
    dsimp only [c₁, c₂, η_y1, η_y2, η_z1, η_z2]
    rw [h2βc K₁, h2βc K₂]
    exact min_le_min le_rfl (by nlinarith)
  have hL1_le : L₁ ^ 2 / η_z1 ≤ L₁ ^ 2 / η_z2 :=
    div_le_div_of_nonneg_left (sq_nonneg L₁) hη_z2_pos hη_z_le
  have hL2_le : L₂ ^ 2 / η_z1 ≤ L₂ ^ 2 / η_z2 :=
    div_le_div_of_nonneg_left (sq_nonneg L₂) hη_z2_pos hη_z_le
  have hQ_le : Q₁ ≤ Q₂ := by dsimp only [Q₁, Q₂, M₁, M₂]; linarith
  have hQ1_nn : 0 ≤ Q₁ := by
    dsimp only [Q₁, M₁]
    have := p.hτ; have := p.hb₁; positivity
  have hQ2_nn : 0 ≤ Q₂ := hQ1_nn.trans hQ_le
  have hE_le : E₁ ≤ E₂ := by
    dsimp only [E₁, E₂]
    unfold parabolicRemainder
    refine mul_le_mul ?_ (max_le_max_right 0 (by linarith)) (le_max_right _ _)
      (div_nonneg (by linarith) p.hτ.le)
    exact div_le_div_of_nonneg_right (by linarith) p.hτ.le
  have hE2_nn : 0 ≤ E₂ := parabolicRemainder_nonneg p.hτ hQ2_nn _
  calc
    (D₁ + E₁) / c₁ ≤ (D₂ + E₂) / c₁ :=
      div_le_div_of_nonneg_right (add_le_add hD_le hE_le) hc1_pos.le
    _ ≤ (D₂ + E₂) / c₂ :=
      div_le_div_of_nonneg_left (add_nonneg hD2_nn hE2_nn) hc2_pos hc_le

/-- **Remark 2.6 parabolic-part antitonicity in $|x^*|$ (`\label{remark2}`, `main.tex:557-560`)**:
1. For any admissible noise level $0 \le K < \min\{\frac{\tau b_0 a_1}{2 a_0 \beta},
   \frac{\tau \varepsilon}{2 \tau_z \beta}\}$, the parabolic remainder term $\tilde{E}(x^*)$ in
   `singleCellAsymptoticConst` decreases monotonically as $|x^*|$ increases (`|x₁| ≤ |x₂|`).
2. Whenever $\frac{3}{4}\tau (x^*)^2 \ge \tau b_1 + M + c$, $\tilde{E}(x^*) = 0$.
3. At $K = 0$ (where $\tilde{D} = 0$), the full oscillation constant
   `singleCellAsymptoticConst p (WithLp.toLp 2 ![xStar, yStar, zStar]) 0` is antitone in $|x^*|$.
(When $K > 0$ and $\tilde{E} = 0$, the noise baseline $\tilde{D} = 2\beta K(1 + \|\xi^*\|^2)$
increases strictly with $|x^*|$; see
`ICCParams.singleCellAsymptoticConst_strictMono_abs_xStar_of_far_from_folds`.) -/
theorem ICCParams.singleCellAsymptoticConst_parabolic_part_antitone_abs_xStar (p : ICCParams)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_lt : K < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta))) :
    let L₁ := p.τ * p.μ / p.z₀
    let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
    let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
    let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
    let c := min η_y (η_z / 2)
    let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z + 2 * p.lyapunovBeta * K
    (∀ x₁ x₂ : ℝ, |x₁| ≤ |x₂| →
      parabolicRemainder p.τ (p.τ * p.b₁ + M + c) x₂ ≤
        parabolicRemainder p.τ (p.τ * p.b₁ + M + c) x₁) ∧
      (∀ xStar : ℝ, p.τ * p.b₁ + M + c ≤ (3 / 4) * p.τ * xStar ^ 2 →
        parabolicRemainder p.τ (p.τ * p.b₁ + M + c) xStar = 0) ∧
      (∀ yStar zStar x₁ x₂ : ℝ, |x₁| ≤ |x₂| →
        p.singleCellAsymptoticConst (WithLp.toLp 2 ![x₂, yStar, zStar]) 0 ≤
          p.singleCellAsymptoticConst (WithLp.toLp 2 ![x₁, yStar, zStar]) 0) := by
  dsimp only
  obtain ⟨hη_y_pos, hη_z_pos⟩ := p.eta_pos_of_lt_threshold hK_lt
  have hβ_pos := p.lyapunovBeta_pos
  have hc_pos : 0 < min (p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K)
      ((p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) / 2) :=
    lt_min hη_y_pos (half_pos hη_z_pos)
  have hQ_nn : 0 ≤ p.τ * p.b₁ +
      ((p.τ * p.μ / p.z₀) ^ 2 / (p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) +
        (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2 /
          (p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) +
        2 * p.lyapunovBeta * K) +
      min (p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K)
        ((p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) / 2) := by
    have := p.hτ; have := p.hb₁; have := hη_z_pos; have := hc_pos; positivity
  have hmain := parabolicRemainder_antitone_and_vanishing p.hτ hQ_nn
  refine ⟨hmain.1, hmain.2, fun yStar zStar x₁ x₂ habs ↦ ?_⟩
  unfold ICCParams.singleCellAsymptoticConst
  have hη_y0_pos : 0 < p.τ * p.b₀ * p.a₁ / p.a₀ :=
    div_pos (by rw [mul_assoc]; exact mul_pos p.hτ (mul_pos_of_neg_of_neg p.hb₀ p.ha₁)) p.ha₀
  have hη_z0_pos : 0 < p.τ * p.ε / p.τz := div_pos (mul_pos p.hτ p.hε) p.hτz
  have hc0_pos : 0 < min (p.τ * p.b₀ * p.a₁ / p.a₀) ((p.τ * p.ε / p.τz) / 2) :=
    lt_min hη_y0_pos (half_pos hη_z0_pos)
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_add, Matrix.cons_val_zero]
  have hQ0_nn : 0 ≤ p.τ * p.b₁ +
      ((p.τ * p.μ / p.z₀) ^ 2 / (p.τ * p.ε / p.τz) +
        (p.τ * p.ε * p.lam * p.ρ / 4) ^ 2 / (p.τ * p.ε / p.τz)) +
      min (p.τ * p.b₀ * p.a₁ / p.a₀) ((p.τ * p.ε / p.τz) / 2) := by
    have := p.hτ; have := p.hb₁; have := hη_z0_pos; have := hc0_pos; positivity
  exact div_le_div_of_nonneg_right
    ((parabolicRemainder_antitone_and_vanishing p.hτ hQ0_nn).1 x₁ x₂ habs) hc0_pos.le

/-- **Sharpness boundary for Remark 2.6 (`\label{remark2}`, `main.tex:559`) at positive noise
$K > 0$**: once $\frac{3}{4}\tau x_1^2 \ge \tau b_1 + M + c$ so the parabolic remainder
$\tilde{E}$ vanishes, increasing $|x^*|$ (`|x₁| < |x₂|`) strictly *increases* both the noise
baseline $\tilde{D} = 2\beta K(1 + \|\xi^*\|^2)$ and `singleCellAsymptoticConst` whenever
$K > 0$. -/
theorem ICCParams.singleCellAsymptoticConst_strictMono_abs_xStar_of_far_from_folds
    (p : ICCParams) {K : ℝ} (hK_pos : 0 < K)
    (hK_lt : K < min (p.τ * p.b₀ * p.a₁ / (2 * p.a₀ * p.lyapunovBeta))
      (p.τ * p.ε / (2 * p.τz * p.lyapunovBeta)))
    (yStar zStar x₁ x₂ : ℝ) (habs : |x₁| < |x₂|)
    (hfar :
      let L₁ := p.τ * p.μ / p.z₀
      let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
      let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
      let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
      let c := min η_y (η_z / 2)
      let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z + 2 * p.lyapunovBeta * K
      p.τ * p.b₁ + M + c ≤ (3 / 4) * p.τ * x₁ ^ 2) :
    p.singleCellAsymptoticConst (WithLp.toLp 2 ![x₁, yStar, zStar]) K <
      p.singleCellAsymptoticConst (WithLp.toLp 2 ![x₂, yStar, zStar]) K := by
  have hsq : x₁ ^ 2 < x₂ ^ 2 := by
    rw [← sq_abs, ← sq_abs x₂]
    exact pow_lt_pow_left₀ habs (abs_nonneg x₁) (by norm_num)
  have hfar₂ :
      let L₁ := p.τ * p.μ / p.z₀
      let L₂ := p.τ * p.ε * p.lam * p.ρ / 4
      let η_y := p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K
      let η_z := p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K
      let c := min η_y (η_z / 2)
      let M := L₁ ^ 2 / η_z + L₂ ^ 2 / η_z + 2 * p.lyapunovBeta * K
      p.τ * p.b₁ + M + c ≤ (3 / 4) * p.τ * x₂ ^ 2 := by
    dsimp only at hfar ⊢
    have hτ_pos : 0 < (3 / 4) * p.τ := mul_pos (by norm_num) p.hτ
    linarith [mul_lt_mul_of_pos_left hsq hτ_pos]
  rw [p.singleCellAsymptoticConst_of_far_from_folds (WithLp.toLp 2 ![x₁, yStar, zStar])
      hK_pos.le hK_lt (by simpa [Matrix.cons_val_zero] using hfar),
    p.singleCellAsymptoticConst_of_far_from_folds (WithLp.toLp 2 ![x₂, yStar, zStar])
      hK_pos.le hK_lt (by simpa [Matrix.cons_val_zero] using hfar₂)]
  obtain ⟨hη_y_pos, hη_z_pos⟩ := p.eta_pos_of_lt_threshold hK_lt
  have hc_pos : 0 < min (p.τ * p.b₀ * p.a₁ / p.a₀ - 2 * p.lyapunovBeta * K)
      ((p.τ * p.ε / p.τz - 2 * p.lyapunovBeta * K) / 2) :=
    lt_min hη_y_pos (half_pos hη_z_pos)
  refine div_lt_div_of_pos_right ?_ hc_pos
  have hnorm_lt : ‖(WithLp.toLp 2 ![x₁, yStar, zStar] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 <
      ‖(WithLp.toLp 2 ![x₂, yStar, zStar] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    linarith
  have hcoeff_pos : 0 < 2 * p.lyapunovBeta * K :=
    mul_pos (mul_pos (by norm_num) p.lyapunovBeta_pos) hK_pos
  linarith [mul_lt_mul_of_pos_left hnorm_lt hcoeff_pos]

/-- Explicit rational parameter witness in the deep stable-sheet regime (`main.tex:557`). -/
def witnessICCParams : ICCParams where
  τ := 1
  b₀ := -41 / 40
  b₁ := 1 / 2
  z₀ := 2
  ε := 1
  k := 1
  a₀ := 1
  a₁ := -1
  a₂ := 64
  lam := 1
  ρ := 1
  xon := -4
  zb := 3 / 2
  τz := 1
  μ := 1
  hτ := by norm_num
  hb₀ := by norm_num
  hb₁ := by norm_num
  hz₀ := by norm_num
  hε := by norm_num
  hk := by norm_num
  ha₀ := by norm_num
  ha₁ := by norm_num
  ha₂ := by norm_num
  hlam := by norm_num
  hρ := by norm_num
  hzb := by norm_num
  hτz := by norm_num
  hμ := by norm_num

/-- Explicit equilibrium $(-4, 60, 2)^\top \in \mathcal{R}$ of `witnessICCParams`. -/
def witnessICCEquilibrium : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-4, 60, 2]

/-- **Non-vacuity of Theorem 2.5's equilibrium hypothesis**: `witnessICCParams` admits a unique
equilibrium in $\mathcal{R}$, and that equilibrium is globally asymptotically stable for the
deterministic 3D ICC system `\eqref{ICC}` (proved purely under standard Lean axioms). -/
theorem witnessICCParams_unique_GAS_equilibrium :
    ODE.IsGloballyAsymptoticallyStableIn witnessICCParams.drift iccDomain witnessICCEquilibrium ∧
      ∀ η, witnessICCParams.IsEquilibrium η → η = witnessICCEquilibrium := by
  have heq : witnessICCParams.IsEquilibrium witnessICCEquilibrium := by
    rw [ICCParams.isEquilibrium_iff]
    simp only [witnessICCParams, witnessICCEquilibrium, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hillFeedback_apply, sigmoidActivation_apply, sub_self,
      mul_zero, Real.exp_zero]
    norm_num
  exact witnessICCParams.deterministic_GAS_of_far_from_folds heq
    (δ₁ := 1) (δ₂ := 1) zero_lt_one zero_lt_one
    (by simp [witnessICCParams]; norm_num)
    (by simp [witnessICCParams, witnessICCEquilibrium]; norm_num)

/-- Companion parameter bundle identical to `witnessICCParams` on all Lyapunov-bound parameters
($\tau, b_0, b_1, z_0, \varepsilon, k, a_0, a_1, \lambda, \rho, z_b, \tau_z, \mu$), shifting only
$a_2$ and $x_{\mathrm{on}}$ so the unique GAS equilibrium moves deeper into $S_l$
($|x^*| = 5 > 4$). -/
def witnessICCParamsFar : ICCParams where
  τ := 1
  b₀ := -41 / 40
  b₁ := 1 / 2
  z₀ := 2
  ε := 1
  k := 1
  a₀ := 1
  a₁ := -1
  a₂ := 5085 / 41
  lam := 1
  ρ := 1
  xon := -5
  zb := 3 / 2
  τz := 1
  μ := 1
  hτ := by norm_num
  hb₀ := by norm_num
  hb₁ := by norm_num
  hz₀ := by norm_num
  hε := by norm_num
  hk := by norm_num
  ha₀ := by norm_num
  ha₁ := by norm_num
  ha₂ := by norm_num
  hlam := by norm_num
  hρ := by norm_num
  hzb := by norm_num
  hτz := by norm_num
  hμ := by norm_num

/-- Explicit equilibrium $(-5, 4880/41, 2)^\top \in \mathcal{R}$ of `witnessICCParamsFar`. -/
def witnessICCEquilibriumFar : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-5, 4880 / 41, 2]

/-- **Concrete GAS-equilibrium counterexample to the prose claim in Remark 2.6 (`main.tex:559`)
for $K > 0$**: both `witnessICCParams` and `witnessICCParamsFar` share identical Lyapunov
coefficients and unique globally asymptotically stable equilibria in $\mathcal{R}$ with
$|x_1^*| = 4 < 5 = |x_2^*|$ and admissible noise level $K = 1/8 > 0$, yet in the zero-parabola
regime ($\tilde{E} = 0$) both the paper's constant $C_1 = \tilde{D} = 2\beta K(1 + \|\xi^*\|^2)$
(`main.tex:491, 528`) and `singleCellAsymptoticConst` strictly *increase* with $|x^*|$. -/
theorem witnessICCParams_remark_2_6_strictMono_at_pos_K :
    ODE.IsGloballyAsymptoticallyStableIn witnessICCParams.drift iccDomain witnessICCEquilibrium ∧
      ODE.IsGloballyAsymptoticallyStableIn witnessICCParamsFar.drift iccDomain
        witnessICCEquilibriumFar ∧
      (1 / 8 : ℝ) < min
        (witnessICCParams.τ * witnessICCParams.b₀ * witnessICCParams.a₁ /
          (2 * witnessICCParams.a₀ * witnessICCParams.lyapunovBeta))
        (witnessICCParams.τ * witnessICCParams.ε /
          (2 * witnessICCParams.τz * witnessICCParams.lyapunovBeta)) ∧
      |witnessICCEquilibrium.ofLp 0| < |witnessICCEquilibriumFar.ofLp 0| ∧
      2 * witnessICCParams.lyapunovBeta * (1 / 8 : ℝ) * (1 + ‖witnessICCEquilibrium‖ ^ 2) <
        2 * witnessICCParamsFar.lyapunovBeta * (1 / 8 : ℝ) *
          (1 + ‖witnessICCEquilibriumFar‖ ^ 2) ∧
      witnessICCParams.singleCellAsymptoticConst witnessICCEquilibrium (1 / 8) <
        witnessICCParamsFar.singleCellAsymptoticConst witnessICCEquilibriumFar (1 / 8) := by
  have heqFar : witnessICCParamsFar.IsEquilibrium witnessICCEquilibriumFar := by
    rw [ICCParams.isEquilibrium_iff]
    simp only [witnessICCParamsFar, witnessICCEquilibriumFar, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hillFeedback_apply,
      sigmoidActivation_apply, sub_self, mul_zero, Real.exp_zero]
    norm_num
  have hGASFar : ODE.IsGloballyAsymptoticallyStableIn witnessICCParamsFar.drift iccDomain
      witnessICCEquilibriumFar :=
    (witnessICCParamsFar.deterministic_GAS_of_far_from_folds heqFar
      (δ₁ := 1) (δ₂ := 1) zero_lt_one zero_lt_one
      (by simp [witnessICCParamsFar]; norm_num)
      (by simp [witnessICCParamsFar, witnessICCEquilibriumFar]; norm_num)).1
  have hK : (1 / 8 : ℝ) < min
      (witnessICCParams.τ * witnessICCParams.b₀ * witnessICCParams.a₁ /
        (2 * witnessICCParams.a₀ * witnessICCParams.lyapunovBeta))
      (witnessICCParams.τ * witnessICCParams.ε /
        (2 * witnessICCParams.τz * witnessICCParams.lyapunovBeta)) := by
    unfold ICCParams.lyapunovBeta ICCParams.lyapunovAlpha
    simp only [witnessICCParams]
    norm_num
  have hnorm1 : ‖witnessICCEquilibrium‖ ^ 2 = 3620 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [witnessICCEquilibrium, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    norm_num
  have hnorm2 : ‖witnessICCEquilibriumFar‖ ^ 2 = 29 + (4880 / 41 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [witnessICCEquilibriumFar, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    norm_num
  have hβ1 : witnessICCParams.lyapunovBeta = 41 / 40 := by
    unfold ICCParams.lyapunovBeta ICCParams.lyapunovAlpha; simp [witnessICCParams]; norm_num
  have hβ2 : witnessICCParamsFar.lyapunovBeta = 41 / 40 := by
    unfold ICCParams.lyapunovBeta ICCParams.lyapunovAlpha; simp [witnessICCParamsFar]; norm_num
  refine ⟨witnessICCParams_unique_GAS_equilibrium.1, hGASFar, hK, ?_, ?_, ?_⟩
  · simp [witnessICCEquilibrium, witnessICCEquilibriumFar]; norm_num
  · rw [hβ1, hβ2, hnorm1, hnorm2]; norm_num
  · unfold ICCParams.singleCellAsymptoticConst parabolicRemainder
    dsimp only
    rw [hβ1, hβ2, hnorm1, hnorm2]
    simp only [witnessICCParams, witnessICCParamsFar,
      witnessICCEquilibrium, witnessICCEquilibriumFar, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    norm_num

end

end

end Papers.arxiv_2609_13213

