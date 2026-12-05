module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.GulerProximal
public import Papers.arxiv_2608_07336.ExtragradientRates
public import Papers.arxiv_2608_07336.QPReformulation

/-!
# Accelerated Projected Gradient (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of Section 4.3 (Accelerated Projected Gradient) of
Alberto Bemporad and Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash
Equilibrium Problems via Quadratic Programming* (`arXiv:2608.07336v1`,
`main.tex`, lines 494–527).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Smooth objective gradient and Lipschitz smoothness: `spectralNorm_pos_iff_ne_zero`,
  `primalDualQPGrad`, `primalDualQPGrad_eq_two_smul_symPart`,
  `hasGradientAt_primalDualQPPackedObj_grad`, `norm_primalDualQPGrad_sub_le`,
  `primalDualQPPackedObj_le_quad_upper`, `primalDualQPPackedObj_add_inner_grad_le`.
- Extrapolation weights and bridges to Güler and Nesterov sequences: `apgThetaStep`,
  `apgThetaSeq`, `apgThetaSeq_mem_Ioc`, `apgThetaSeq_eq_gulerThetaSeq`,
  `apgThetaSeq_eq_inv_nesterovWeight`, `apgThetaSeq_momentum_eq_nesterovWeight`.
- Projected-gradient step and APG trajectory: `proximalMap_erealIndicator_eq_hilbertProjection`,
  `proxGradStep_primalDualQP_eq_hilbertProjection`, `apgProjStep`, `isMinOn_sq_norm_apgProjStep`,
  `apgState`, `apgSeq`, `apgExtrapSeq`, `apgPrimalX`, `apgCanonicalSeq`,
  `apgCanonicalExtrapSeq`, `apgCanonicalPrimalX`, `apgSeq_eq_fistaX`, `apgExtrapSeq_eq_fistaY`,
  `isAcceleratedProxGradSeq_apgSeq`.
- Beck–Teboulle $O(1/k^2)$ complementarity rate and approximate GNE guarantee:
  `apgSeq_complSlack_eq_and_le`, `apgCanonicalSeq_complSlack_le`,
  `isAppGNE_apgPrimalX_complSlack`, `isAppGNE_apgPrimalX`, `prop_acc_gd_of_le`, `prop_acc_gd`,
  `prop_acc_gd_of_exists_isVGNE`.
- Section 4.3 formula counterexamples: `literalApgGrad`, `literalApgProjStep`,
  `literalApgState`, `literalApgSeq`, `exists_literalApgSeq_stationary_not_appGNE`,
  `exists_apg_complGap_gt_literal_z1_bound`.

## Source correspondence

Anchored to `main.tex` (lines 494–527):
- `\label{sec:APG}`, Lipschitz constant $L = 2 \|F_s\|_2$ (line 498), and smooth gradient
  (line 502): `primalDualQPGrad`..`primalDualQPPackedObj_add_inner_grad_le`.
- `\label{eq:APG_theta}` (lines 505, 509): `apgThetaStep`..
  `apgThetaSeq_momentum_eq_nesterovWeight`.
- `\label{eq:APG_prox}`, `\label{eq:APG}` (lines 500–511):
  `proximalMap_erealIndicator_eq_hilbertProjection`..`isAcceleratedProxGradSeq_apgSeq`.
- Complementarity bound (lines 513–521) and `\label{prop:AccGD}` (lines 523–525):
  `apgSeq_complSlack_eq_and_le`..`prop_acc_gd_of_exists_isVGNE`.


## Formalization Notes

Two formula discrepancies in Section 4.3 of `arXiv:2608.07336v1`
(`main.tex`) are repaired and documented with genuine-carrier
counterexamples:
1. **Missing factor of $2$ in $\nabla f_k$ (`\label{eq:APG}`, line 502)**: Line 502 writes
   $\nabla f_k = [f + (F_s \bar{x}^k)^\top,\; b^\top,\; e^\top]^\top$ for the gradient of the
   smooth part $x^\top F_s x + f^\top x + b^\top \lambda + e^\top \nu$ of `\label{eq:non-smooth}`,
   omitting the factor of $2$ on $F_s \bar{x}^k$ (whereas line 498 uses the exact Lipschitz
   constant $L = 2 \|F_s\|_2$ of $x \mapsto 2 F_s x + f$). On a strictly monotone 1-player game
   with $L = 2 \|F_s\|_2 = 2$ and feasible $z^0$ (`exists_literalApgSeq_stationary_not_appGNE`),
   the literal iteration `literalApgSeq` remains stationary at a non-equilibrium point for all
   $k \in \mathbb{N}$ with constant complementarity gap $2$ and unilateral suboptimality $1/2$.
   Using the exact gradient `primalDualQPGrad` ($2 F_s \bar{x}^k + f$) restores the $O(1/k^2)$
   guarantee (`prop_acc_gd`).
2. **Initial iterate index in numerator of line 519**: Line 519 states
   $(\lambda^k)^\top (b - A x^k) \le 4 \|F_s\|_2 \|z^1 - z^\star\|^2 / (k + 1)^2$ with $z^1$ in
   place of the initial point $z^0$ of Beck and Teboulle (2009, Theorem 4.4). Even with the
   exact gradient `primalDualQPGrad` and $L = 2 \|F_s\|_2 = 2$, on a strictly monotone 1-player
   game started at a feasible $z^0$ (`exists_apg_complGap_gt_literal_z1_bound`), the first APG
   iterate $z^1$ has $(\lambda^1)^\top (b - A x^1) = 11/100 > 2/100 =
   4 \|F_s\|_2 \|z^1 - z^\star\|^2 / (1 + 1)^2$, whereas the bound with $\|z^0 - z^\star\|^2$
   holds for every $k \ge 1$ (`apgCanonicalSeq_complSlack_le`).
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators NNReal Topology

namespace Papers.arxiv_2608_07336

open GameTheory Optimization

/-! ### 1. Smooth Objective Gradient, Lipschitz Constant $L = 2 \|F_s\|_2$, and Convexity -/

section SmoothGradient

/-- Positivity of `Matrix.spectralNorm M` is equivalent to `M ≠ 0`. -/
theorem spectralNorm_pos_iff_ne_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) :
    0 < Matrix.spectralNorm M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (Matrix.spectralNorm_nonneg M), ne_comm, ne_eq,
    Matrix.spectralNorm_eq_zero_iff]

section GradDefs
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}

/-- Exact Euclidean gradient $\nabla f(z) = ((F + F^\top) x + f,\; b,\; e) =
(2 F_s x + f,\; b,\; e)$ of the smooth primal-dual objective `primalDualQPPackedObj F f b e`. -/
noncomputable def primalDualQPGrad (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (b : μ → ℝ) (e : κ → ℝ) (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e

theorem primalDualQPGrad_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (b : μ → ℝ) (e : κ → ℝ) : primalDualQPGrad F f b e = fun z ↦
      packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e := by rfl

theorem primalDualQPGrad_apply (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (b : μ → ℝ) (e : κ → ℝ) (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualQPGrad F f b e z =
      packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e := by rfl

@[simp, grind =] theorem primalDualQPGrad_packPrimalDual (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    primalDualQPGrad F f b e (packPrimalDual x lam nu) =
      packPrimalDual (WithLp.toLp 2 ((F + Fᵀ) *ᵥ x.ofLp + f)) b e := by
  rw [primalDualQPGrad_apply, unpackPrimalDual_packPrimalDual]

/-- Symmetric-part representation $\nabla f(z) = (2 F_s x + f,\; b,\; e)$ of
`primalDualQPGrad`. -/
theorem primalDualQPGrad_eq_two_smul_symPart (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ)
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualQPGrad F f b e z = packPrimalDual
      (WithLp.toLp 2 ((2 : ℝ) • (Matrix.symPart F *ᵥ (unpackPrimalDual z).1.ofLp) + f)) b e := by
  have h2 : (F + Fᵀ) *ᵥ (unpackPrimalDual z).1.ofLp =
      (2 : ℝ) • (Matrix.symPart F *ᵥ (unpackPrimalDual z).1.ofLp) := by
    rw [Matrix.symPart_def, smul_mulVec, smul_smul]; norm_num
  rw [primalDualQPGrad_apply, h2]

end GradDefs

variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- `primalDualQPGrad F f b e z` is the Euclidean gradient of `primalDualQPPackedObj F f b e`. -/
theorem hasGradientAt_primalDualQPPackedObj_grad (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ)
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    HasGradientAt (primalDualQPPackedObj F f b e) (primalDualQPGrad F f b e z) z :=
  hasGradientAt_primalDualQPPackedObj F f b e z

private lemma norm_fst_unpackPrimalDual_le_self
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) : ‖(unpackPrimalDual z).1‖ ≤ ‖z‖ := by
  have hlam : 0 ≤ (unpackPrimalDual z).2.1 ⬝ᵥ (unpackPrimalDual z).2.1 :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnu : 0 ≤ (unpackPrimalDual z).2.2 ⬝ᵥ (unpackPrimalDual z).2.2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : ‖(unpackPrimalDual z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← packPrimalDual_unpackPrimalDual z]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_packPrimalDual]; linarith
  nlinarith [norm_nonneg (unpackPrimalDual z).1, norm_nonneg z]

/-- **Global Lipschitz bound with $L = 2 \|F_s\|_2$**: for all primal-dual vectors `z₁, z₂`,
`‖primalDualQPGrad F f b e z₁ - primalDualQPGrad F f b e z₂‖ ≤
2 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₁ - z₂‖`. -/
theorem norm_primalDualQPGrad_sub_le [DecidableEq (Σ k, ν k)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ)
    (z₁ z₂ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ‖primalDualQPGrad F f b e z₁ - primalDualQPGrad F f b e z₂‖ ≤
      2 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₁ - z₂‖ := by
  set dx := (unpackPrimalDual (z₁ - z₂)).1
  have hdiff : primalDualQPGrad F f b e z₁ - primalDualQPGrad F f b e z₂ =
      packPrimalDual ((2 : ℝ) • WithLp.toLp 2 (Matrix.symPart F *ᵥ dx.ofLp)) 0 0 := by
    rw [primalDualQPGrad_eq_two_smul_symPart, primalDualQPGrad_eq_two_smul_symPart]
    ext (p | j | r)
    · simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_packPrimalDual_inl,
        Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hm : (Matrix.symPart F *ᵥ dx.ofLp) p =
          (Matrix.symPart F *ᵥ (unpackPrimalDual z₁).1.ofLp) p -
            (Matrix.symPart F *ᵥ (unpackPrimalDual z₂).1.ofLp) p := by
        have hdx : dx.ofLp = (unpackPrimalDual z₁).1.ofLp - (unpackPrimalDual z₂).1.ofLp := by
          ext q; simp [dx, unpackPrimalDual_def]
        rw [hdx, mulVec_sub, Pi.sub_apply]
      linarith
    · simp
    · simp
  have hnorm0 : ∀ u : EuclideanSpace ℝ (Σ k, ν k),
      ‖(packPrimalDual u (0 : μ → ℝ) (0 : κ → ℝ))‖ = ‖u‖ := fun u ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_packPrimalDual,
        zero_dotProduct, zero_dotProduct, add_zero, add_zero])
  have hmul : ‖(WithLp.toLp 2 (Matrix.symPart F *ᵥ dx.ofLp) : EuclideanSpace ℝ (Σ k, ν k))‖ ≤
      Matrix.spectralNorm (Matrix.symPart F) * ‖dx‖ :=
    Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.symPart F) dx
  rw [hdiff, hnorm0, norm_smul, Real.norm_of_nonneg zero_le_two]
  exact (mul_le_mul_of_nonneg_left hmul zero_le_two).trans <| by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_fst_unpackPrimalDual_le_self (z₁ - z₂))
      (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg (Matrix.symPart F)))

/-- **Quadratic smoothness upper bound (`L`-smoothness)**: for any `L` satisfying
`2 * Matrix.spectralNorm (Matrix.symPart F) ≤ L` and any `w, y`,
`primalDualQPPackedObj F f b e w ≤ primalDualQPPackedObj F f b e y +
⟪primalDualQPGrad F f b e y, w - y⟫_ℝ + (L / 2) * ‖w - y‖ ^ 2`. -/
theorem primalDualQPPackedObj_le_quad_upper [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ} {b : μ → ℝ} {e : κ → ℝ} {L : ℝ}
    (hL : 2 * Matrix.spectralNorm (Matrix.symPart F) ≤ L)
    (w y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualQPPackedObj F f b e w ≤ primalDualQPPackedObj F f b e y +
      ⟪primalDualQPGrad F f b e y, w - y⟫_ℝ + (L / 2) * ‖w - y‖ ^ 2 :=
  TauCeti.apply_le_add_inner_add_div_norm_sq
    (fun z ↦ (hasGradientAt_primalDualQPPackedObj_grad F f b e z).hasFDerivAt)
    (fun u v ↦ (norm_primalDualQPGrad_sub_le F f b e u v).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) y w

/-- **First-order convexity tangent lower bound**: under `IsMonotonePseudograd F f`,
`primalDualQPPackedObj F f b e y + ⟪primalDualQPGrad F f b e y, z - y⟫_ℝ ≤
primalDualQPPackedObj F f b e z` for all `y, z`. -/
theorem primalDualQPPackedObj_add_inner_grad_le {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} (hmon : IsMonotonePseudograd F f) (b : μ → ℝ) (e : κ → ℝ)
    (y z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualQPPackedObj F f b e y + ⟪primalDualQPGrad F f b e y, z - y⟫_ℝ ≤
      primalDualQPPackedObj F f b e z := by
  set xy := (unpackPrimalDual y).1; set xz := (unpackPrimalDual z).1; set dx := xz - xy
  have hxz : xz.ofLp = xy.ofLp + dx.ofLp := by simp [dx]
  have hsymm : xy.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ dx.ofLp) =
      dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ xy.ofLp) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, (isSymm_symPart F).eq,
      ← dotProduct_mulVec, dotProduct_comm]
  have hinner : ⟪primalDualQPGrad F f b e y, z - y⟫_ℝ =
      2 * (dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ xy.ofLp)) + f ⬝ᵥ dx.ofLp +
        b ⬝ᵥ ((unpackPrimalDual z).2.1 - (unpackPrimalDual y).2.1) +
        e ⬝ᵥ ((unpackPrimalDual z).2.2 - (unpackPrimalDual y).2.2) := by
    have hsub : z - y = packPrimalDual dx ((unpackPrimalDual z).2.1 - (unpackPrimalDual y).2.1)
        ((unpackPrimalDual z).2.2 - (unpackPrimalDual y).2.2) := by
      ext (p | j | r) <;> simp [dx, xz, xy, unpackPrimalDual_def]
    rw [primalDualQPGrad_eq_two_smul_symPart, hsub, inner_packPrimalDual,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
    change dx.ofLp ⬝ᵥ ((2 : ℝ) • (Matrix.symPart F *ᵥ xy.ofLp) + f) +
        b ⬝ᵥ ((unpackPrimalDual z).2.1 - (unpackPrimalDual y).2.1) +
        e ⬝ᵥ ((unpackPrimalDual z).2.2 - (unpackPrimalDual y).2.2) = _
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm dx.ofLp f]
  have hquad : 0 ≤ dx.ofLp ⬝ᵥ (Matrix.symPart F *ᵥ dx.ofLp) := by
    rw [dotProduct_symPart_mulVec]
    exact (isMonotonePseudograd_iff_dotProduct_nonneg F f).mp hmon dx.ofLp
  rw [hinner, primalDualQPPackedObj_def, primalDualQPPackedObj_def, primalDualQPObj_def,
    primalDualQPObj_def]
  dsimp only [xy, xz] at hxz hsymm ⊢
  rw [hxz, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add f,
    dotProduct_sub, dotProduct_sub]; linarith

end SmoothGradient

/-! ### 2. APG Extrapolation Weights and Exact Bridges to Güler and Nesterov Sequences -/

section ExtrapolationWeights

/-- One-step update $\theta_+ = \theta (\sqrt{\theta^2 + 4} - \theta) / 2$ of the APG
extrapolation coefficient. -/
noncomputable def apgThetaStep (θ : ℝ) : ℝ := θ * (Real.sqrt (θ ^ 2 + 4) - θ) / 2
theorem apgThetaStep_def (θ : ℝ) : apgThetaStep θ = θ * (Real.sqrt (θ ^ 2 + 4) - θ) / 2 := by rfl

/-- APG extrapolation weight sequence $\theta_0 = 1$, $\theta_{k+1} =
\theta_k (\sqrt{\theta_k^2 + 4} - \theta_k) / 2$. -/
noncomputable def apgThetaSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => apgThetaStep (apgThetaSeq k)

@[simp, grind =] theorem apgThetaSeq_zero : apgThetaSeq 0 = 1 := by rfl
@[simp, grind =] theorem apgThetaSeq_succ (k : ℕ) :
    apgThetaSeq (k + 1) = apgThetaStep (apgThetaSeq k) := by rfl
theorem apgThetaSeq_def (k : ℕ) : apgThetaSeq k = match k with
    | 0 => 1 | m + 1 => apgThetaStep (apgThetaSeq m) := by cases k <;> rfl

/-- **Exact bridge to Güler's constant-stepsize sequence**: for every constant proximal parameter
`0 < γ`, `apgThetaSeq k = Optimization.gulerThetaSeq (fun _ ↦ γ) k`. -/
theorem apgThetaSeq_eq_gulerThetaSeq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    apgThetaSeq k = Optimization.gulerThetaSeq (fun _ ↦ γ) k := by
  induction k with
  | zero => rw [apgThetaSeq_zero, Optimization.gulerThetaSeq_zero]
  | succ m ih =>
    rw [apgThetaSeq_succ, ih, Optimization.gulerThetaSeq_succ,
      Optimization.gulerThetaStep_const hγ (Optimization.gulerThetaSeq_pos (fun _ ↦ hγ) m),
      apgThetaStep_def]

/-- Strict positivity `0 < apgThetaSeq k` for all `k : ℕ`. -/
theorem apgThetaSeq_pos (k : ℕ) : 0 < apgThetaSeq k := by
  rw [apgThetaSeq_eq_gulerThetaSeq zero_lt_one]
  exact Optimization.gulerThetaSeq_pos (fun _ ↦ zero_lt_one) k

/-- Upper bound `apgThetaSeq k ≤ 1` for all `k : ℕ`. -/
theorem apgThetaSeq_le_one (k : ℕ) : apgThetaSeq k ≤ 1 := by
  rw [apgThetaSeq_eq_gulerThetaSeq zero_lt_one]
  exact Optimization.gulerThetaSeq_le_one (fun _ ↦ zero_lt_one) k

/-- Strict upper bound `apgThetaSeq k < 1` for all `1 ≤ k`. -/
theorem apgThetaSeq_lt_one_of_one_le {k : ℕ} (hk : 1 ≤ k) : apgThetaSeq k < 1 := by
  rw [apgThetaSeq_eq_gulerThetaSeq zero_lt_one]
  exact Optimization.gulerThetaSeq_lt_one_of_one_le (fun _ ↦ zero_lt_one) hk

/-- Range inclusion `apgThetaSeq k ∈ Set.Ioc 0 1` ($\theta_k \in (0, 1]$). -/
theorem apgThetaSeq_mem_Ioc (k : ℕ) : apgThetaSeq k ∈ Set.Ioc 0 1 :=
  ⟨apgThetaSeq_pos k, apgThetaSeq_le_one k⟩

/-- Constant-$\gamma$ Güler quadratic recurrence solved by `apgThetaSeq` (line 509). -/
theorem apgThetaSeq_sq_div_const {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    apgThetaSeq (k + 1) ^ 2 / γ = (1 - apgThetaSeq (k + 1)) * (apgThetaSeq k ^ 2 / γ) := by
  rw [apgThetaSeq_eq_gulerThetaSeq hγ k, apgThetaSeq_eq_gulerThetaSeq hγ (k + 1)]
  exact Optimization.gulerThetaSeq_sq_div_succ (fun _ ↦ hγ) k

/-- Unscaled quadratic recurrence `apgThetaSeq (k + 1) ^ 2 =
(1 - apgThetaSeq (k + 1)) * apgThetaSeq k ^ 2`. -/
theorem apgThetaSeq_sq_succ (k : ℕ) :
    apgThetaSeq (k + 1) ^ 2 = (1 - apgThetaSeq (k + 1)) * apgThetaSeq k ^ 2 := by
  simpa using apgThetaSeq_sq_div_const zero_lt_one k

/-- **Exact reciprocal identity with Nesterov's weight**: `apgThetaSeq k =
(TauCeti.nesterovWeight k)⁻¹` for every `k : ℕ`. -/
theorem apgThetaSeq_eq_inv_nesterovWeight (k : ℕ) :
    apgThetaSeq k = (TauCeti.nesterovWeight k)⁻¹ := by
  induction k with
  | zero => rw [apgThetaSeq_zero, TauCeti.nesterovWeight_zero, inv_one]
  | succ m ih =>
    set tm := TauCeti.nesterovWeight m
    have htm_pos : 0 < tm := TauCeti.nesterovWeight_pos m
    have htm_ne : tm ≠ 0 := htm_pos.ne'
    set s := Real.sqrt (1 + 4 * tm ^ 2)
    have hs_sq : s ^ 2 = 1 + 4 * tm ^ 2 := Real.sq_sqrt (by positivity)
    have hrad : tm⁻¹ ^ 2 + 4 = (s / tm) ^ 2 := by rw [div_pow, hs_sq]; field_simp
    have hsqrt : Real.sqrt (tm⁻¹ ^ 2 + 4) = s / tm := by rw [hrad, Real.sqrt_sq (by positivity)]
    have hprod : apgThetaStep tm⁻¹ * TauCeti.nesterovWeight (m + 1) = 1 := by
      rw [apgThetaStep_def, hsqrt, TauCeti.nesterovWeight_succ]
      change tm⁻¹ * (s / tm - tm⁻¹) / 2 * ((1 + s) / 2) = 1
      field_simp; nlinarith [hs_sq]
    rw [apgThetaSeq_succ, ih]; exact eq_inv_of_mul_eq_one_left hprod

/-- **Exact momentum coefficient bridge**:
`apgThetaSeq (k + 1) * (1 / apgThetaSeq k - 1) =
(TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)`. -/
theorem apgThetaSeq_momentum_eq_nesterovWeight (k : ℕ) :
    apgThetaSeq (k + 1) * (1 / apgThetaSeq k - 1) =
      (TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1) := by
  rw [apgThetaSeq_eq_inv_nesterovWeight, apgThetaSeq_eq_inv_nesterovWeight, one_div, inv_inv]; ring

end ExtrapolationWeights

/-! ### 3. Indicator Proximal-Gradient Bridge and APG Trajectory -/

section IndicatorProxAndTrajectory

/-- On any nonempty closed convex subset `C` of a complete real inner product space, the
Moreau proximal map of `TauCeti.erealIndicator C` with positive parameter `γ` coincides with the
Euclidean metric projection `GameTheory.hilbertProjection`. -/
theorem proximalMap_erealIndicator_eq_hilbertProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) {γ : ℝ≥0} (hγ : 0 < γ) (u : H) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) γ u =
      hilbertProjection C hne hcl.isComplete hconv u := by
  set p := hilbertProjection C hne hcl.isComplete hconv u
  have hp_mem : p ∈ C := hilbertProjection_mem C hne hcl.isComplete hconv u
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (TauCeti.isProper_erealIndicator_iff.mpr hne)
      (TauCeti.convex_epigraph_erealIndicator_iff.mpr hconv)
      (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hcl) hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_isExactInfimalConvAt _ hγ,
    TauCeti.isExactInfimalConvAt_iff_forall_le]
  intro w; rw [TauCeti.erealIndicator_of_mem hp_mem, zero_add]
  by_cases hw : w ∈ C
  · rw [TauCeti.erealIndicator_of_mem hw, zero_add, EReal.coe_le_coe_iff]
    have hnorm : ‖u - p‖ ≤ ‖u - w‖ := by
      rw [show p = hilbertProjection C hne hcl.isComplete hconv u from rfl,
        norm_sub_hilbertProjection_eq_iInf]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (Subtype.mk w hw)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
  · rw [TauCeti.erealIndicator_of_notMem hw, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- **Proximal-gradient to metric-projection bridge**: for `0 < γ`, `TauCeti.proxGradStep` of
`primalDualQPGrad` with `TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e)` equals
the Euclidean metric projection of `y - (γ : ℝ) • primalDualQPGrad F f b e y`. -/
theorem proxGradStep_primalDualQP_eq_hilbertProjection
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) {γ : ℝ≥0} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    TauCeti.proxGradStep (primalDualQPGrad F f b e)
      (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e)) γ y =
      hilbertProjection (primalDualQPFeasibleSet F f A b E e) hne
        (isComplete_primalDualQPFeasibleSet F f A b E e)
        (convex_primalDualQPFeasibleSet F f A b E e)
        (y - (γ : ℝ) • primalDualQPGrad F f b e y) := by
  rw [TauCeti.proxGradStep_def,
    proximalMap_erealIndicator_eq_hilbertProjection hne
      (isClosed_primalDualQPFeasibleSet F f A b E e)
      (convex_primalDualQPFeasibleSet F f A b E e) hγ]

section APGDefs
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
  (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)

/-- Single projected-gradient step $z^+ = P_{\mathcal{C}}(y - \frac{1}{L} \nabla f(y))$ solving
the strongly convex projection QP `\label{eq:APG_prox}` over `primalDualQPFeasibleSet`. -/
noncomputable def apgProjStep (L : ℝ) (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  hilbertProjection (primalDualQPFeasibleSet F f A b E e) hne
    (isComplete_primalDualQPFeasibleSet F f A b E e)
    (convex_primalDualQPFeasibleSet F f A b E e)
    (y - (1 / L) • primalDualQPGrad F f b e y)

theorem apgProjStep_def (L : ℝ) (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgProjStep F f A b E e hne L y =
      hilbertProjection (primalDualQPFeasibleSet F f A b E e) hne
        (isComplete_primalDualQPFeasibleSet F f A b E e)
        (convex_primalDualQPFeasibleSet F f A b E e)
        (y - (1 / L) • primalDualQPGrad F f b e y) := by rfl

/-- Feasibility of `apgProjStep` in `primalDualQPFeasibleSet F f A b E e`. -/
theorem apgProjStep_mem (L : ℝ) (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgProjStep F f A b E e hne L y ∈ primalDualQPFeasibleSet F f A b E e :=
  hilbertProjection_mem (primalDualQPFeasibleSet F f A b E e) hne
    (isComplete_primalDualQPFeasibleSet F f A b E e)
    (convex_primalDualQPFeasibleSet F f A b E e) _

/-- Variational optimality of `apgProjStep`: it uniquely minimizes
$\|z - (y - \frac{1}{L} \nabla f(y))\|_2^2$ over `primalDualQPFeasibleSet`. -/
theorem isMinOn_sq_norm_apgProjStep (L : ℝ) (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    IsMinOn (fun z ↦ ‖z - (y - (1 / L) • primalDualQPGrad F f b e y)‖ ^ 2)
      (primalDualQPFeasibleSet F f A b E e) (apgProjStep F f A b E e hne L y) ∧
    ∀ w ∈ primalDualQPFeasibleSet F f A b E e,
      IsMinOn (fun z ↦ ‖z - (y - (1 / L) • primalDualQPGrad F f b e y)‖ ^ 2)
        (primalDualQPFeasibleSet F f A b E e) w →
      w = apgProjStep F f A b E e hne L y := by
  set u := y - (1 / L) • primalDualQPGrad F f b e y
  set p := apgProjStep F f A b E e hne L y
  have hp_mem : p ∈ primalDualQPFeasibleSet F f A b E e := apgProjStep_mem F f A b E e hne L y
  have hstrict : ∀ z ∈ primalDualQPFeasibleSet F f A b E e,
      ‖p - u‖ ^ 2 + ‖z - p‖ ^ 2 ≤ ‖z - u‖ ^ 2 := fun z hz ↦ by
    have hvi := inner_hilbertProjection_le_zero hne
      (isComplete_primalDualQPFeasibleSet F f A b E e)
      (convex_primalDualQPFeasibleSet F f A b E e) u hz
    have hinner : 0 ≤ ⟪z - p, p - u⟫_ℝ := by
      rw [real_inner_comm, show p - u = -(u - p) by abel, inner_neg_left]
      linarith [show ⟪u - p, z - p⟫_ℝ ≤ 0 from hvi]
    rw [show z - u = (z - p) + (p - u) by abel, norm_add_sq_real]; linarith
  refine ⟨fun z hz ↦ ?_, fun w hw hmin_w ↦ ?_⟩
  · change ‖p - u‖ ^ 2 ≤ ‖z - u‖ ^ 2; linarith [hstrict z hz, sq_nonneg ‖z - p‖]
  · have hle : ‖w - u‖ ^ 2 ≤ ‖p - u‖ ^ 2 := hmin_w hp_mem
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [hstrict w hw]) (sq_nonneg ‖w - p‖))))

/-- Coupled primal-dual APG state $(z^k, y^k)$ initialized at $(z^0, z^0)$. -/
noncomputable def apgState (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) × EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)
  | 0 => (z₀, z₀)
  | k + 1 =>
    let p := apgState L z₀ k
    let zNext := apgProjStep F f A b E e hne L p.2
    (zNext, zNext + (apgThetaSeq (k + 1) * (1 / apgThetaSeq k - 1)) • (zNext - p.1))

@[simp, grind =] theorem apgState_zero (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgState F f A b E e hne L z₀ 0 = (z₀, z₀) := by rfl
@[simp, grind =] theorem apgState_succ (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    (k : ℕ) : apgState F f A b E e hne L z₀ (k + 1) =
      let p := apgState F f A b E e hne L z₀ k
      let zNext := apgProjStep F f A b E e hne L p.2
      (zNext, zNext + (apgThetaSeq (k + 1) * (1 / apgThetaSeq k - 1)) • (zNext - p.1)) := by rfl
theorem apgState_def (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgState F f A b E e hne L z₀ k = match k with
      | 0 => (z₀, z₀)
      | m + 1 =>
        let p := apgState F f A b E e hne L z₀ m
        let zNext := apgProjStep F f A b E e hne L p.2
        (zNext, zNext + (apgThetaSeq (m + 1) * (1 / apgThetaSeq m - 1)) • (zNext - p.1)) := by
  cases k <;> rfl

/-- Primal-dual APG iterate sequence $z^k = (x^k, \lambda^k, \nu^k)$. -/
noncomputable def apgSeq (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) := (apgState F f A b E e hne L z₀ k).1
theorem apgSeq_def (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgSeq F f A b E e hne L z₀ k = (apgState F f A b E e hne L z₀ k).1 := by rfl

/-- Extrapolated primal-dual APG sequence $y^k = (\bar{x}^k, \bar{\lambda}^k, \bar{\nu}^k)$. -/
noncomputable def apgExtrapSeq (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) := (apgState F f A b E e hne L z₀ k).2
theorem apgExtrapSeq_def (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgExtrapSeq F f A b E e hne L z₀ k = (apgState F f A b E e hne L z₀ k).2 := by rfl

@[simp, grind =] theorem apgSeq_zero (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgSeq F f A b E e hne L z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem apgExtrapSeq_zero (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgExtrapSeq F f A b E e hne L z₀ 0 = z₀ := by rfl
@[simp, grind =] theorem apgSeq_succ (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgSeq F f A b E e hne L z₀ (k + 1) =
      apgProjStep F f A b E e hne L (apgExtrapSeq F f A b E e hne L z₀ k) := by rfl
@[simp, grind =] theorem apgExtrapSeq_succ (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    (k : ℕ) : apgExtrapSeq F f A b E e hne L z₀ (k + 1) =
      apgSeq F f A b E e hne L z₀ (k + 1) +
        (apgThetaSeq (k + 1) * (1 / apgThetaSeq k - 1)) •
          (apgSeq F f A b E e hne L z₀ (k + 1) - apgSeq F f A b E e hne L z₀ k) := by rfl

/-- Primal strategy iterate $x^k \in \mathbb{R}^n$ extracted from `apgSeq`. -/
noncomputable def apgPrimalX (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ (Σ k, ν k) := (unpackPrimalDual (apgSeq F f A b E e hne L z₀ k)).1
theorem apgPrimalX_def (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgPrimalX F f A b E e hne L z₀ k = (unpackPrimalDual (apgSeq F f A b E e hne L z₀ k)).1 := by
  rfl
@[simp, grind =] theorem apgPrimalX_zero (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgPrimalX F f A b E e hne L z₀ 0 = (unpackPrimalDual z₀).1 := by rfl

/-- Canonical APG iterate sequence at $L = 2 \|F_s\|_2$
(`2 * Matrix.spectralNorm (Matrix.symPart F)`). -/
noncomputable def apgCanonicalSeq [DecidableEq (Σ k, ν k)]
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  apgSeq F f A b E e hne (2 * Matrix.spectralNorm (Matrix.symPart F)) z₀ k
theorem apgCanonicalSeq_def [DecidableEq (Σ k, ν k)]
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgCanonicalSeq F f A b E e hne z₀ k =
      apgSeq F f A b E e hne (2 * Matrix.spectralNorm (Matrix.symPart F)) z₀ k := by rfl

/-- Canonical APG extrapolated sequence at $L = 2 \|F_s\|_2$. -/
noncomputable def apgCanonicalExtrapSeq [DecidableEq (Σ k, ν k)]
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  apgExtrapSeq F f A b E e hne (2 * Matrix.spectralNorm (Matrix.symPart F)) z₀ k
theorem apgCanonicalExtrapSeq_def [DecidableEq (Σ k, ν k)]
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgCanonicalExtrapSeq F f A b E e hne z₀ k =
      apgExtrapSeq F f A b E e hne (2 * Matrix.spectralNorm (Matrix.symPart F)) z₀ k := by rfl

/-- Canonical APG primal iterate $x^k$ at $L = 2 \|F_s\|_2$. -/
noncomputable def apgCanonicalPrimalX [DecidableEq (Σ k, ν k)]
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ (Σ k, ν k) :=
  apgPrimalX F f A b E e hne (2 * Matrix.spectralNorm (Matrix.symPart F)) z₀ k
theorem apgCanonicalPrimalX_def [DecidableEq (Σ k, ν k)]
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgCanonicalPrimalX F f A b E e hne z₀ k =
      apgPrimalX F f A b E e hne (2 * Matrix.spectralNorm (Matrix.symPart F)) z₀ k := by rfl

/-- Every APG iterate `apgSeq ... k` with `1 ≤ k` is feasible for the primal-dual QP. -/
theorem apgSeq_mem_of_one_le (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {k : ℕ} (hk : 1 ≤ k) : apgSeq F f A b E e hne L z₀ k ∈ primalDualQPFeasibleSet F f A b E e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact apgProjStep_mem F f A b E e hne L _

/-- When `z₀ ∈ primalDualQPFeasibleSet F f A b E e`, every APG iterate `apgSeq ... k` is
feasible. -/
theorem apgSeq_mem_of_mem (L : ℝ) {z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hz₀ : z₀ ∈ primalDualQPFeasibleSet F f A b E e) (k : ℕ) :
    apgSeq F f A b E e hne L z₀ k ∈ primalDualQPFeasibleSet F f A b E e := by
  cases k with
  | zero => exact hz₀
  | succ _ => exact apgProjStep_mem F f A b E e hne L _

/-- Every primal iterate `apgPrimalX ... k` with `1 ≤ k` belongs to `sharedConstraintSet`. -/
theorem apgPrimalX_mem_of_one_le (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {k : ℕ} (hk : 1 ≤ k) : apgPrimalX F f A b E e hne L z₀ k ∈ sharedConstraintSet A b E e :=
  (mem_primalDualQPFeasibleSet_iff.mp
    (apgSeq_mem_of_one_le F f A b E e hne L z₀ hk)).mem_sharedConstraintSet

end APGDefs

section FISTABridge
variable {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Coupled state identification between `apgState` and `TauCeti.fistaState` for `0 < L`. -/
theorem apgState_eq_fistaState (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)
    {L : ℝ} (hL : 0 < L) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    apgState F f A b E e hne L z₀ k =
      TauCeti.fistaState (primalDualQPGrad F f b e)
        (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e))
        (Real.toNNReal (1 / L)) TauCeti.nesterovWeight z₀ k := by
  have hγ_pos : 0 < Real.toNNReal (1 / L) := Real.toNNReal_pos.mpr (one_div_pos.mpr hL)
  have hγ_coe : (Real.toNNReal (1 / L) : ℝ) = 1 / L := Real.coe_toNNReal _ (by positivity)
  induction k with
  | zero => rw [apgState_zero, TauCeti.fistaState_zero]
  | succ m ih =>
    rw [apgState_succ, ih, TauCeti.fistaState_succ]
    have hstep : ∀ y, apgProjStep F f A b E e hne L y =
        TauCeti.proxGradStep (primalDualQPGrad F f b e)
          (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e))
          (Real.toNNReal (1 / L)) y := fun y ↦ by
      rw [proxGradStep_primalDualQP_eq_hilbertProjection F f A b E e hne hγ_pos, hγ_coe,
        apgProjStep_def]
    dsimp only; rw [hstep, apgThetaSeq_momentum_eq_nesterovWeight]

/-- Exact trajectory equality `apgSeq = TauCeti.fistaX` for `0 < L`. -/
theorem apgSeq_eq_fistaX (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)
    {L : ℝ} (hL : 0 < L) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgSeq F f A b E e hne L z₀ =
      TauCeti.fistaX (primalDualQPGrad F f b e)
        (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e))
        (Real.toNNReal (1 / L)) TauCeti.nesterovWeight z₀ := by
  ext k; rw [apgSeq_def, TauCeti.fistaX_def, apgState_eq_fistaState hne hL z₀ k]

/-- Exact extrapolated-sequence equality `apgExtrapSeq = TauCeti.fistaY` for `0 < L`. -/
theorem apgExtrapSeq_eq_fistaY (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)
    {L : ℝ} (hL : 0 < L) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    apgExtrapSeq F f A b E e hne L z₀ =
      TauCeti.fistaY (primalDualQPGrad F f b e)
        (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e))
        (Real.toNNReal (1 / L)) TauCeti.nesterovWeight z₀ := by
  ext k; rw [apgExtrapSeq_def, TauCeti.fistaY_def, apgState_eq_fistaState hne hL z₀ k]

/-- For every `0 < L`, `(apgSeq, apgExtrapSeq)` satisfies `TauCeti.IsAcceleratedProxGradSeq` with
stepsize `Real.toNNReal (1 / L)` and weights `TauCeti.nesterovWeight`. -/
theorem isAcceleratedProxGradSeq_apgSeq (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)
    {L : ℝ} (hL : 0 < L) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    TauCeti.IsAcceleratedProxGradSeq (primalDualQPGrad F f b e)
      (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e))
      (Real.toNNReal (1 / L)) (apgSeq F f A b E e hne L z₀)
      (apgExtrapSeq F f A b E e hne L z₀) TauCeti.nesterovWeight := by
  rw [apgSeq_eq_fistaX hne hL z₀, apgExtrapSeq_eq_fistaY hne hL z₀]
  exact TauCeti.isAcceleratedProxGradSeq_fista _ _ _ TauCeti.isNesterovWeightSeq_nesterovWeight z₀

end FISTABridge
end IndicatorProxAndTrajectory

/-! ### 4. Beck–Teboulle $O(1/k^2)$ Rate and Proposition 4.5 -/

section BeckTeboulleAndPropAccGD
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

private lemma isBigO_const_div_add_one_sq (C : ℝ) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2)
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound |C| (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (pow_le_pow_left₀ hk_pos.le (by linarith) 2)
  rw [show C / ((k : ℝ) + 1) ^ 2 = C * (1 / ((k : ℝ) + 1) ^ 2) from div_eq_mul_one_div _ _,
    norm_mul, Real.norm_eq_abs C, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg C)

/-- **Beck–Teboulle $O(1/k^2)$ complementarity-slackness bound**: under
`IsMonotonePseudograd F f`, any valid `0 < L` with `2 * Matrix.spectralNorm (Matrix.symPart F) ≤ L`,
any initial `z₀`, and any joint KKT solution `(xStar, lamStar, nuStar)`, every iterate `k ≥ 1` of
`apgSeq` is primal-dual feasible and satisfies $0 \le (\lambda^k)^\top (b - A x^k) =
f_{\mathrm{QP}}(z^k) \le \frac{2 L \|z^0 - z^\star\|^2}{(k + 1)^2}$. -/
theorem apgSeq_complSlack_eq_and_le [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hmon : IsMonotonePseudograd F f) (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)
    {L : ℝ} (hL_pos : 0 < L) (hL : 2 * Matrix.spectralNorm (Matrix.symPart F) ≤ L)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) {k : ℕ} (hk : 1 ≤ k) :
    apgSeq F f A b E e hne L z₀ k ∈ primalDualQPFeasibleSet F f A b E e ∧
    0 ≤ (unpackPrimalDual (apgSeq F f A b E e hne L z₀ k)).2.1 ⬝ᵥ
      (b - A *ᵥ (apgPrimalX F f A b E e hne L z₀ k).ofLp) ∧
    (unpackPrimalDual (apgSeq F f A b E e hne L z₀ k)).2.1 ⬝ᵥ
      (b - A *ᵥ (apgPrimalX F f A b E e hne L z₀ k).ofLp) =
      primalDualQPPackedObj F f b e (apgSeq F f A b E e hne L z₀ k) ∧
    (unpackPrimalDual (apgSeq F f A b E e hne L z₀ k)).2.1 ⬝ᵥ
      (b - A *ᵥ (apgPrimalX F f A b E e hne L z₀ k).ofLp) ≤
      2 * L * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  let zStar := packPrimalDual xStar lamStar nuStar
  let zk := apgSeq F f A b E e hne L z₀ k
  obtain ⟨hfeasStar, hobjStar⟩ :=
    (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e xStar lamStar nuStar).mp
      hkkt
  have hzStar_mem : zStar ∈ primalDualQPFeasibleSet F f A b E e :=
    packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeasStar
  have hzk_mem : zk ∈ primalDualQPFeasibleSet F f A b E e :=
    apgSeq_mem_of_one_le F f A b E e hne L z₀ hk
  have hcompl_eq : (unpackPrimalDual zk).2.1 ⬝ᵥ
      (b - A *ᵥ (apgPrimalX F f A b E e hne L z₀ k).ofLp) = primalDualQPPackedObj F f b e zk := by
    rw [apgPrimalX_def, primalDualQPPackedObj_def]
    exact (primalDualQPObj_eq_complSlack (mem_primalDualQPFeasibleSet_iff.mp hzk_mem)).symm
  have hnonneg : 0 ≤ (unpackPrimalDual zk).2.1 ⬝ᵥ
      (b - A *ᵥ (apgPrimalX F f A b E e hne L z₀ k).ofLp) := by
    rw [hcompl_eq, primalDualQPPackedObj_def]
    exact primalDualQPObj_nonneg_of_feasible (mem_primalDualQPFeasibleSet_iff.mp hzk_mem)
  let γ : ℝ≥0 := Real.toNNReal (1 / L)
  have hγ_pos : 0 < γ := Real.toNNReal_pos.mpr (one_div_pos.mpr hL_pos)
  have hγ_coe : (γ : ℝ) = 1 / L := Real.coe_toNNReal _ (by positivity)
  have hbt := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (f := primalDualQPPackedObj F f b e) (g := primalDualQPGrad F f b e)
    (ψ := TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e)) (γ := γ) (L := L)
    (TauCeti.isProper_erealIndicator_iff.mpr hne)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr
      (isClosed_primalDualQPFeasibleSet F f A b E e))
    (TauCeti.convex_epigraph_erealIndicator_iff.mpr
      (convex_primalDualQPFeasibleSet F f A b E e))
    hγ_pos (primalDualQPPackedObj_le_quad_upper hL)
    (primalDualQPPackedObj_add_inner_grad_le hmon b e)
    (by rw [hγ_coe, one_div_mul_cancel hL_pos.ne'])
    (isAcceleratedProxGradSeq_apgSeq hne hL_pos z₀)
    (by rw [TauCeti.erealIndicator_of_mem hzStar_mem]; exact EReal.zero_ne_top) hk
  have hcomp_zk : TauCeti.compositeObj (primalDualQPPackedObj F f b e)
      (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e)) zk =
      primalDualQPPackedObj F f b e zk := by
    rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hzk_mem, EReal.toReal_zero,
      add_zero]
  have hcomp_zStar : TauCeti.compositeObj (primalDualQPPackedObj F f b e)
      (TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e)) zStar = 0 := by
    rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hzStar_mem, EReal.toReal_zero,
      add_zero, primalDualQPPackedObj_packPrimalDual, hobjStar]
  have hrhs_eq : 2 * ‖apgSeq F f A b E e hne L z₀ 0 - zStar‖ ^ 2 /
      ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) = 2 * L * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    rw [apgSeq_zero, hγ_coe]; field_simp
  rw [hcomp_zk, hcomp_zStar, sub_zero, hrhs_eq] at hbt
  exact ⟨hzk_mem, hnonneg, hcompl_eq, hcompl_eq.trans_le hbt⟩

/-- **Canonical $L = 2 \|F_s\|_2$ complementarity-slackness bound** (repaired line 519): when
`0 < Matrix.spectralNorm (Matrix.symPart F)`, for every `k ≥ 1`,
$(\lambda^k)^\top (b - A x^k) \le \frac{4 \|F_s\|_2 \|z^0 - z^\star\|^2}{(k + 1)^2}$. -/
theorem apgCanonicalSeq_complSlack_le [DecidableEq (Σ k, ν k)]
    {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ}
    {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} (hmon : IsMonotonePseudograd F f)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)
    (hFs : 0 < Matrix.spectralNorm (Matrix.symPart F))
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) {k : ℕ} (hk : 1 ≤ k) :
    (unpackPrimalDual (apgCanonicalSeq F f A b E e hne z₀ k)).2.1 ⬝ᵥ
      (b - A *ᵥ (apgCanonicalPrimalX F f A b E e hne z₀ k).ofLp) ≤
      4 * Matrix.spectralNorm (Matrix.symPart F) *
        ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have h := (apgSeq_complSlack_eq_and_le hmon hne (mul_pos zero_lt_two hFs) le_rfl z₀ hkkt hk).2.2.2
  rw [← apgCanonicalSeq_def, ← apgCanonicalPrimalX_def] at h
  exact h.trans_eq (by ring)

/-- **A posteriori stopping-criterion certificate** (line 511): for every `k ≥ 1`, `apgPrimalX`
is an $\varepsilon_k$-appGNE with exact tolerance $\varepsilon_k = (\lambda^k)^\top (b - A x^k)$. -/
theorem isAppGNE_apgPrimalX_complSlack {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty)
    (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) {k : ℕ} (hk : 1 ≤ k) :
    IsAppGNE Q c A b E e
      ((unpackPrimalDual
        (apgSeq (pseudogradMat Q) (pseudogradVec c) A b E e hne L z₀ k)).2.1 ⬝ᵥ
        (b - A *ᵥ
          (apgPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e hne L z₀ k).ofLp))
      (apgPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e hne L z₀ k) := by
  have hfeas := mem_primalDualQPFeasibleSet_iff.mp
    (apgSeq_mem_of_one_le (pseudogradMat Q) (pseudogradVec c) A b E e hne L z₀ hk)
  exact isAppGNE_of_primalDualQP_le hQ hmon hfeas (primalDualQPObj_eq_complSlack hfeas).le

/-- **General-$L$ APG $O(1/k^2)$-appGNE bound** (covering both $F_s \neq 0$ and $F_s = 0$). -/
theorem isAppGNE_apgPrimalX [DecidableEq (Σ k, ν k)]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty)
    {L : ℝ} (hL_pos : 0 < L)
    (hL : 2 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q)) ≤ L)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {k : ℕ} (hk : 1 ≤ k) :
    IsAppGNE Q c A b E e
      (2 * L * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2)
      (apgPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e hne L z₀ k) :=
  (isAppGNE_apgPrimalX_complSlack hQ hmon hne L z₀ hk).mono
    (apgSeq_complSlack_eq_and_le hmon hne hL_pos hL z₀ hkkt hk).2.2.2

/-- **General-$L$ APG $O(1/k^2)$-appGNE rate (`\label{prop:AccGD}`, general stepsize)**. -/
theorem prop_acc_gd_of_le [DecidableEq (Σ k, ν k)]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty)
    {L : ℝ} (hL_pos : 0 < L)
    (hL : 2 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q)) ≤ L)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧
      Asymptotics.IsBigO Filter.atTop ε (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      ∀ k ≥ 1, IsAppGNE Q c A b E e (ε k)
        (apgPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e hne L z₀ k) := by
  obtain ⟨xStar, hvgne⟩ :=
    (nonempty_primalDualQPFeasibleSet_iff_exists_isVGNE hmon A b E e).mp hne
  obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT _ _ A b E e xStar).mp hvgne
  let C : ℝ := 2 * L * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2
  exact ⟨fun k ↦ C / ((k : ℝ) + 1) ^ 2, fun _ ↦ by positivity, isBigO_const_div_add_one_sq C,
    fun _ hk ↦ isAppGNE_apgPrimalX hQ hmon hne hL_pos hL z₀ hkkt hk⟩

/-- **Proposition 4.5 (`\label{prop:AccGD}`, explicit KKT bound)**: under symmetric player
Hessians `hQ`, `IsMonotonePseudograd`,
`0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q))`, and a joint KKT triple
`(xStar, lamStar, nuStar)`, `apgCanonicalPrimalX` ($L = 2 \|F_s\|_2$) belongs to
`sharedConstraintSet A b E e` and is an $\varepsilon_k$-appGNE for every `k ≥ 1` with
$\varepsilon_k = 4 \|F_s\|_2 \|z^0 - z^\star\|^2 / (k + 1)^2 = \mathcal{O}(1 / k^2)$. -/
theorem prop_acc_gd [DecidableEq (Σ k, ν k)]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty)
    (hFs : 0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q)))
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar) :
    let ε : ℕ → ℝ := fun k ↦
      4 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q)) *
        ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2
    Asymptotics.IsBigO Filter.atTop ε (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      ∀ k ≥ 1,
        apgCanonicalPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e hne z₀ k ∈
          sharedConstraintSet A b E e ∧
        IsAppGNE Q c A b E e (ε k)
          (apgCanonicalPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e hne z₀ k) := by
  intro ε
  refine ⟨isBigO_const_div_add_one_sq _, fun k hk ↦ ?_⟩
  rw [apgCanonicalPrimalX_def]
  refine ⟨apgPrimalX_mem_of_one_le _ _ A b E e hne _ z₀ hk, ?_⟩
  have happ := isAppGNE_apgPrimalX hQ hmon hne (mul_pos zero_lt_two hFs) le_rfl z₀ hkkt hk
  exact happ.mono (le_of_eq (by dsimp only [ε]; ring))

/-- **Proposition 4.5 (`\label{prop:AccGD}`, v-GNE existence form)**: if a v-GNE exists and
`0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q))`, then for any feasible `z₀`,
`apgCanonicalPrimalX` generates an $\mathcal{O}(1 / k^2)$-appGNE sequence for `k ≥ 1`. -/
theorem prop_acc_gd_of_exists_isVGNE [DecidableEq (Σ k, ν k)]
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (hFs : 0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat Q)))
    (hSol : ∃ xStar, IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xStar)
    {z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hz₀ : z₀ ∈ primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧
      Asymptotics.IsBigO Filter.atTop ε (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
      ∀ k ≥ 1, IsAppGNE Q c A b E e (ε k)
        (apgCanonicalPrimalX (pseudogradMat Q) (pseudogradVec c) A b E e
          (Set.nonempty_of_mem hz₀) z₀ k) := by
  rcases hSol with ⟨xStar, hvgne⟩
  obtain ⟨lamStar, nuStar, hkkt⟩ := (isVGNE_iff_exists_isJointKKT _ _ A b E e xStar).mp hvgne
  obtain ⟨hbigO, hiter⟩ := prop_acc_gd hQ hmon (Set.nonempty_of_mem hz₀) hFs z₀ hkkt
  exact ⟨_, fun _ ↦ by positivity, hbigO, fun k hk ↦ (hiter k hk).2⟩

end BeckTeboulleAndPropAccGD

/-! ### 5. Genuine-Carrier Counterexamples for Section 4.3 Formula Discrepancies -/

section FormulaDiscrepancyCounterexamples

section LiteralGradOnly
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}

/-- Literal gradient vector $[f + F_s x,\; b,\; e]$ written on line 502 of `main.tex` without the
factor of $2$ on $F_s x$. -/
noncomputable def literalApgGrad (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (b : μ → ℝ) (e : κ → ℝ) (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  packPrimalDual (WithLp.toLp 2 (Matrix.symPart F *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e

theorem literalApgGrad_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (b : μ → ℝ) (e : κ → ℝ) (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    literalApgGrad F f b e z =
      packPrimalDual (WithLp.toLp 2 (Matrix.symPart F *ᵥ (unpackPrimalDual z).1.ofLp + f)) b e :=
  by rfl
end LiteralGradOnly

section LiteralTrajDefs
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]
  (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
  (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty)

/-- Single projected step using `literalApgGrad` with stepsize `1 / L`. -/
noncomputable def literalApgProjStep (L : ℝ) (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  hilbertProjection (primalDualQPFeasibleSet F f A b E e) hne
    (isComplete_primalDualQPFeasibleSet F f A b E e)
    (convex_primalDualQPFeasibleSet F f A b E e) (y - (1 / L) • literalApgGrad F f b e y)

theorem literalApgProjStep_def (L : ℝ) (y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    literalApgProjStep F f A b E e hne L y =
      hilbertProjection (primalDualQPFeasibleSet F f A b E e) hne
        (isComplete_primalDualQPFeasibleSet F f A b E e)
        (convex_primalDualQPFeasibleSet F f A b E e)
        (y - (1 / L) • literalApgGrad F f b e y) := by rfl

/-- Coupled APG state generated by `literalApgGrad` (line 502 verbatim). -/
noncomputable def literalApgState (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) × EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)
  | 0 => (z₀, z₀)
  | k + 1 =>
    let p := literalApgState L z₀ k
    let zNext := literalApgProjStep F f A b E e hne L p.2
    (zNext, zNext + (apgThetaSeq (k + 1) * (1 / apgThetaSeq k - 1)) • (zNext - p.1))

theorem literalApgState_def (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    literalApgState F f A b E e hne L z₀ k = match k with
      | 0 => (z₀, z₀)
      | m + 1 =>
        let p := literalApgState F f A b E e hne L z₀ m
        let zNext := literalApgProjStep F f A b E e hne L p.2
        (zNext, zNext + (apgThetaSeq (m + 1) * (1 / apgThetaSeq m - 1)) • (zNext - p.1)) := by
  cases k <;> rfl

/-- Primal-dual iterate sequence generated by `literalApgGrad`. -/
noncomputable def literalApgSeq (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) := (literalApgState F f A b E e hne L z₀ k).1
theorem literalApgSeq_def (L : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    literalApgSeq F f A b E e hne L z₀ k = (literalApgState F f A b E e hne L z₀ k).1 := by rfl
end LiteralTrajDefs

private def errIdx : Σ _ : Fin 1, Fin 1 := ⟨0, 0⟩
private def errQ : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1
private def errC : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ := fun _ _ ↦ -2
private def errE : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ := Matrix.of fun r _ ↦ Fin.elim0 r

private lemma sum_sigma_one (g : (Σ _ : Fin 1, Fin 1) → ℝ) :
    (∑ p : Σ _ : Fin 1, Fin 1, g p) = g errIdx := by
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]; rfl

private lemma spectralNorm_symPart_errQ :
    Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) = 1 := by
  have hiso : ∀ x : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1),
      ‖(WithLp.toLp 2 (Matrix.symPart (pseudogradMat errQ) *ᵥ x.ofLp) :
        EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1))‖ = ‖x‖ := fun x ↦ by
    congr 1; ext ⟨i, j⟩; fin_cases i; fin_cases j
    simp [mulVec, dotProduct, sum_sigma_one, errIdx, symPart_apply, pseudogradMat_apply, errQ]
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact (hiso x).le
  · let e₀ : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    have he₀ : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [PiLp.norm_sq_eq_of_L2, sum_sigma_one]; simp [e₀])
    have hle :
        ‖(WithLp.toLp 2 (Matrix.symPart (pseudogradMat errQ) *ᵥ e₀.ofLp) :
          EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1))‖ ≤
          Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) * ‖e₀‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm _ e₀
    rw [hiso e₀, he₀, mul_one] at hle; exact hle

private lemma isMonotone_errQ : IsMonotonePseudograd (pseudogradMat errQ) (pseudogradVec errC) := by
  rw [isMonotonePseudograd_iff_dotProduct_nonneg]; intro v
  have hv : v ⬝ᵥ (pseudogradMat errQ *ᵥ v) = v errIdx ^ 2 := by
    simp [dotProduct, mulVec, sum_sigma_one, errIdx, pseudogradMat_apply, errQ, sq]
  rw [hv]; exact sq_nonneg _

private lemma err1D_feasible_iff (a rhs xv lv : ℝ) :
    IsPrimalDualQPFeasible (pseudogradMat errQ) (pseudogradVec errC)
      (Matrix.of fun (_ : Fin 1) (_ : Σ _ : Fin 1, Fin 1) ↦ a) (fun _ : Fin 1 ↦ rhs) errE
      Fin.elim0 (WithLp.toLp 2 fun _ ↦ xv) (fun _ : Fin 1 ↦ lv) Fin.elim0 ↔
      xv - 2 + a * lv = 0 ∧ a * xv ≤ rhs ∧ 0 ≤ lv := by
  rw [isPrimalDualQPFeasible_iff]
  refine ⟨fun ⟨hstat, _, hp, hd⟩ ↦ ⟨?_, ?_, hd 0⟩,
      fun ⟨hstat, hp, hd⟩ ↦ ⟨?_, funext fun r ↦ Fin.elim0 r, fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · have hs : xv + (-2) + a * lv = 0 := by
      simpa [mulVec, dotProduct, errQ, errC, errE, errIdx] using congrFun hstat errIdx
    linarith
  · simpa [mulVec, dotProduct] using hp 0
  · ext ⟨i, j⟩; fin_cases i; fin_cases j
    simp [mulVec, dotProduct, errQ, errC, errE]
    linarith
  · fin_cases j
    simpa [mulVec, dotProduct, sum_sigma_one, errIdx] using hp
  · fin_cases j; exact hd

private lemma err1D_eq_pack (y : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0)) :
    y = packPrimalDual (WithLp.toLp 2 fun _ ↦ y.ofLp (Sum.inl errIdx))
      (fun _ ↦ y.ofLp (Sum.inr (Sum.inl 0))) Fin.elim0 := by
  ext (⟨i, j⟩ | j | r)
  · fin_cases i; fin_cases j; simp [errIdx]
  · fin_cases j; simp
  · exact Fin.elim0 r

private lemma err1D_norm_sq_sub (z w : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0)) :
    ‖z - w‖ ^ 2 = (z.ofLp (Sum.inl errIdx) - w.ofLp (Sum.inl errIdx)) ^ 2 +
      (z.ofLp (Sum.inr (Sum.inl 0)) - w.ofLp (Sum.inr (Sum.inl 0))) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_sigma_one, Fin.sum_univ_one,
    Fin.sum_univ_zero, add_zero]
  simp [sq]

private lemma err1D_inner (z w : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0)) :
    ⟪z, w⟫_ℝ = z.ofLp (Sum.inl errIdx) * w.ofLp (Sum.inl errIdx) +
      z.ofLp (Sum.inr (Sum.inl 0)) * w.ofLp (Sum.inr (Sum.inl 0)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_sum_type, sum_sigma_one, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
  ring

private lemma updatePlayer_eq_of_fin1 {ν : Fin 1 → Type*}
    (x y : EuclideanSpace ℝ (Σ k, ν k)) :
    updatePlayer x 0 (playerSlice y 0) = y := by
  ext ⟨k, j⟩; fin_cases k; simp

/-- **Counterexample to line 502 missing factor of 2 in $\nabla f_k$**: on a genuine 1-player
strictly monotone inequality-constrained LQ-GNEP ($J_0(x) = \frac{1}{2} x^2 - 2 x$, $x \ge 1$,
$L = 2 \|F_s\|_2 = 2$), starting from the feasible point $z^0 = (3, 1)$, the literal APG gradient
`literalApgGrad` satisfies `literalApgProjStep ... 2 z₀ = z₀`, so `literalApgSeq` remains
stationary at $x^k = 3$ for all $k \in \mathbb{N}$ with constant complementarity gap $2$ and
unilateral deviation suboptimality $1/2$ (`¬ IsAppGNE ... ε z₀` for any $\varepsilon < 1/2$),
whereas the repaired `apgCanonicalPrimalX` converges to `0`-appGNE at $O(1/k^2)$. -/
theorem exists_literalApgSeq_stationary_not_appGNE :
    ∃ (Q : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ)
      (c : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0))
      (hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty)
      (xStar : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1)) (lamStar : Fin 1 → ℝ) (nuStar : Fin 0 → ℝ),
      let F := pseudogradMat Q; let f := pseudogradVec c
      let L : ℝ := 2 * Matrix.spectralNorm (Matrix.symPart F)
      (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd F f ∧ L = 2 ∧
      IsJointKKT F f A b E e xStar lamStar nuStar ∧ z₀ ∈ primalDualQPFeasibleSet F f A b E e ∧
      (∀ k : ℕ, literalApgSeq F f A b E e hne L z₀ k = z₀) ∧
      (∀ k : ℕ,
        (unpackPrimalDual (literalApgSeq F f A b E e hne L z₀ k)).2.1 ⬝ᵥ
          (b - A *ᵥ (unpackPrimalDual (literalApgSeq F f A b E e hne L z₀ k)).1.ofLp) = 2) ∧
      (∀ ε : ℝ, ε < 1 / 2 →
        ∀ k : ℕ, ¬ IsAppGNE Q c A b E e ε
          (unpackPrimalDual (literalApgSeq F f A b E e hne L z₀ k)).1) := by
  let A : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let b : Fin 1 → ℝ := fun _ ↦ -1
  let z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0) :=
    packPrimalDual (WithLp.toLp 2 fun _ ↦ 3) (fun _ ↦ 1) Fin.elim0
  let xStar : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1) := WithLp.toLp 2 fun _ ↦ 2
  let lamStar : Fin 1 → ℝ := fun _ ↦ 0
  have hQ : ∀ i, (errQ i).IsSymm := fun _ ↦ by ext p q; simp [errQ]
  have hL : 2 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) = 2 := by
    rw [spectralNorm_symPart_errQ, mul_one]
  have hz₀_mem : z₀ ∈ primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC)
      A b errE Fin.elim0 := by
    rw [packPrimalDual_mem_primalDualQPFeasibleSet_iff, err1D_feasible_iff]
    norm_num
  have hne : (primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC)
      A b errE Fin.elim0).Nonempty := ⟨z₀, hz₀_mem⟩
  have hkkt : IsJointKKT (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0
      xStar lamStar Fin.elim0 := by
    rw [isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero]
    refine ⟨(err1D_feasible_iff (-1) (-1) 2 0).mpr (by norm_num), ?_⟩
    rw [primalDualQPObj_def, dotProduct_symPart_mulVec]
    simp [dotProduct, mulVec, errQ, errC, xStar, lamStar, b]
  have hstep_fix : literalApgProjStep (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0
      hne 2 z₀ = z₀ := by
    symm
    rw [literalApgProjStep_def, eq_hilbertProjection_iff]
    refine ⟨hz₀_mem, fun y hy ↦ ?_⟩
    have hy' : y.ofLp (Sum.inl errIdx) - 2 + (-1) * y.ofLp (Sum.inr (Sum.inl 0)) = 0 ∧
        (-1) * y.ofLp (Sum.inl errIdx) ≤ -1 ∧ 0 ≤ y.ofLp (Sum.inr (Sum.inl 0)) := by
      have h : packPrimalDual (WithLp.toLp 2 fun _ ↦ y.ofLp (Sum.inl errIdx))
          (fun _ ↦ y.ofLp (Sum.inr (Sum.inl 0))) Fin.elim0 ∈
          primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0 :=
        err1D_eq_pack y ▸ hy
      exact (err1D_feasible_iff (-1) (-1) (y.ofLp (Sum.inl errIdx))
        (y.ofLp (Sum.inr (Sum.inl 0)))).mp
        (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mp h)
    rw [err1D_inner]
    have hx_eq : y.ofLp (Sum.inl errIdx) = 2 + y.ofLp (Sum.inr (Sum.inl 0)) := by linarith [hy'.1]
    have hgrad_x : (literalApgGrad (pseudogradMat errQ) (pseudogradVec errC) b Fin.elim0 z₀).ofLp
        (Sum.inl errIdx) = 1 := by
      simp only [literalApgGrad, ofLp_packPrimalDual_inl, WithLp.ofLp_toLp, Pi.add_apply,
        mulVec, dotProduct, sum_sigma_one, symPart_apply, pseudogradMat_apply,
        pseudogradVec_apply, errQ, errC, errIdx, Matrix.of_apply, z₀,
        unpackPrimalDual_packPrimalDual]
      norm_num
    have hgrad_l : (literalApgGrad (pseudogradMat errQ) (pseudogradVec errC) b Fin.elim0 z₀).ofLp
        (Sum.inr (Sum.inl 0)) = -1 := by
      simp [literalApgGrad, b]
    have hz₀_x : z₀.ofLp (Sum.inl errIdx) = 3 := by simp [z₀]
    have hz₀_l : z₀.ofLp (Sum.inr (Sum.inl 0)) = 1 := by simp [z₀]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hgrad_x, hgrad_l, hz₀_x, hz₀_l, hx_eq]
    linarith
  have hstate : ∀ k : ℕ, literalApgState (pseudogradMat errQ) (pseudogradVec errC)
      A b errE Fin.elim0 hne 2 z₀ k = (z₀, z₀) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [literalApgState, ih, hstep_fix, sub_self, smul_zero, add_zero]
  have hseq : ∀ k : ℕ, literalApgSeq (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0
      hne (2 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ))) z₀ k = z₀ := fun k ↦ by
    rw [hL, literalApgSeq_def, hstate]
  have hgap : (unpackPrimalDual z₀).2.1 ⬝ᵥ (b - A *ᵥ (unpackPrimalDual z₀).1.ofLp) = 2 := by
    simp [dotProduct, mulVec, z₀, A, b]; norm_num
  have hnot_app : ∀ ε : ℝ, ε < 1 / 2 → ¬ IsAppGNE errQ errC A b errE Fin.elim0 ε
      (unpackPrimalDual z₀).1 := by
    intro ε hε happ
    have hhapp := isAppGNE_iff.mp happ
    have hxStar_mem : updatePlayer (unpackPrimalDual z₀).1 0 (playerSlice xStar 0) ∈
        sharedConstraintSet A b errE Fin.elim0 := by
      rw [updatePlayer_eq_of_fin1, mem_sharedConstraintSet_iff]
      exact ⟨(isJointKKT_iff.mp hkkt).2.2.1, funext fun r ↦ Fin.elim0 r⟩
    have hcost := hhapp.2 0 (playerSlice xStar 0) hxStar_mem
    rw [updatePlayer_eq_of_fin1] at hcost
    have hJ0 : lqPlayerCost errQ errC 0 (unpackPrimalDual z₀).1 = -(3 / 2 : ℝ) := by
      simp [lqPlayerCost_def, dotProduct, mulVec, errQ, errC, z₀]; norm_num
    have hJx : lqPlayerCost errQ errC 0 xStar = -2 := by
      simp [lqPlayerCost_def, dotProduct, mulVec, errQ, errC, xStar]; norm_num
    linarith
  exact ⟨errQ, errC, A, b, errE, Fin.elim0, z₀, hne, xStar, lamStar, Fin.elim0, hQ, isMonotone_errQ,
    hL, hkkt, hz₀_mem, hseq, fun k ↦ by rw [hseq k]; exact hgap,
    fun ε hε k ↦ by rw [hseq k]; exact hnot_app ε hε⟩

/-- **Counterexample to line 519 initial iterate index $z^1$ in place of $z^0$**: on the same
strictly monotone 1-player game ($L = 2 \|F_s\|_2 = 2$, $x^\star = 2$, $\lambda^\star = 0$) started
at feasible $z^0 = (27/10, 7/10)$, the first canonical APG iterate is $z^1 = (21/10, 1/10)$,
satisfying $(\lambda^1)^\top (b - A x^1) = 11/100 > 2/100 = 4 \|F_s\|_2 \|z^1 - z^\star\|^2 /
(1 + 1)^2$, whereas the repaired Beck–Teboulle bound with $\|z^0 - z^\star\|^2$ holds (`11/100 ≤
98/100`). -/
theorem exists_apg_complGap_gt_literal_z1_bound :
    ∃ (Q : Fin 1 → Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ)
      (c : Fin 1 → (Σ _ : Fin 1, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 1, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0))
      (hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty)
      (xStar : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1)) (lamStar : Fin 1 → ℝ) (nuStar : Fin 0 → ℝ),
      let F := pseudogradMat Q; let f := pseudogradVec c
      let z₁ := apgCanonicalSeq F f A b E e hne z₀ 1
      let x₁ := apgCanonicalPrimalX F f A b E e hne z₀ 1
      let zStar := packPrimalDual xStar lamStar nuStar
      (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd F f ∧
      0 < Matrix.spectralNorm (Matrix.symPart F) ∧
      IsJointKKT F f A b E e xStar lamStar nuStar ∧ z₀ ∈ primalDualQPFeasibleSet F f A b E e ∧
      (unpackPrimalDual z₁).2.1 ⬝ᵥ (b - A *ᵥ x₁.ofLp) = 11 / 100 ∧
      4 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₁ - zStar‖ ^ 2 / ((1 : ℝ) + 1) ^ 2 =
        2 / 100 ∧
      4 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₁ - zStar‖ ^ 2 / ((1 : ℝ) + 1) ^ 2 <
        (unpackPrimalDual z₁).2.1 ⬝ᵥ (b - A *ᵥ x₁.ofLp) ∧
      (unpackPrimalDual z₁).2.1 ⬝ᵥ (b - A *ᵥ x₁.ofLp) ≤
        4 * Matrix.spectralNorm (Matrix.symPart F) * ‖z₀ - zStar‖ ^ 2 /
          ((1 : ℝ) + 1) ^ 2 := by
  let A : Matrix (Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let b : Fin 1 → ℝ := fun _ ↦ -1
  let z₀ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0) :=
    packPrimalDual (WithLp.toLp 2 fun _ ↦ 27 / 10) (fun _ ↦ 7 / 10) Fin.elim0
  let z₁Val : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1) ⊕ Fin 1 ⊕ Fin 0) :=
    packPrimalDual (WithLp.toLp 2 fun _ ↦ 21 / 10) (fun _ ↦ 1 / 10) Fin.elim0
  let xStar : EuclideanSpace ℝ (Σ _ : Fin 1, Fin 1) := WithLp.toLp 2 fun _ ↦ 2
  let lamStar : Fin 1 → ℝ := fun _ ↦ 0
  have hQ : ∀ i, (errQ i).IsSymm := fun _ ↦ by ext p q; simp [errQ]
  have hFs : 0 < Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) := by
    rw [spectralNorm_symPart_errQ]; exact zero_lt_one
  have hz₀_mem : z₀ ∈ primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC)
      A b errE Fin.elim0 := by
    rw [packPrimalDual_mem_primalDualQPFeasibleSet_iff, err1D_feasible_iff]
    norm_num
  have hz₁_mem : z₁Val ∈ primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC)
      A b errE Fin.elim0 := by
    rw [packPrimalDual_mem_primalDualQPFeasibleSet_iff, err1D_feasible_iff]
    norm_num
  have hne : (primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC)
      A b errE Fin.elim0).Nonempty := ⟨z₀, hz₀_mem⟩
  have hkkt : IsJointKKT (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0
      xStar lamStar Fin.elim0 := by
    rw [isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero]
    refine ⟨(err1D_feasible_iff (-1) (-1) 2 0).mpr (by norm_num), ?_⟩
    rw [primalDualQPObj_def, dotProduct_symPart_mulVec]
    simp [dotProduct, mulVec, errQ, errC, xStar, lamStar, b]
  have hz₁_eq : apgCanonicalSeq (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0
      hne z₀ 1 = z₁Val := by
    rw [apgCanonicalSeq_def, apgSeq_succ, apgExtrapSeq_zero, apgProjStep_def,
      spectralNorm_symPart_errQ, mul_one]
    symm
    rw [eq_hilbertProjection_iff]
    refine ⟨hz₁_mem, fun y hy ↦ ?_⟩
    have hy' : y.ofLp (Sum.inl errIdx) - 2 + (-1) * y.ofLp (Sum.inr (Sum.inl 0)) = 0 ∧
        (-1) * y.ofLp (Sum.inl errIdx) ≤ -1 ∧ 0 ≤ y.ofLp (Sum.inr (Sum.inl 0)) := by
      have h : packPrimalDual (WithLp.toLp 2 fun _ ↦ y.ofLp (Sum.inl errIdx))
          (fun _ ↦ y.ofLp (Sum.inr (Sum.inl 0))) Fin.elim0 ∈
          primalDualQPFeasibleSet (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0 :=
        err1D_eq_pack y ▸ hy
      exact (err1D_feasible_iff (-1) (-1) (y.ofLp (Sum.inl errIdx))
        (y.ofLp (Sum.inr (Sum.inl 0)))).mp
        (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mp h)
    rw [err1D_inner]
    have hx_eq : y.ofLp (Sum.inl errIdx) = 2 + y.ofLp (Sum.inr (Sum.inl 0)) := by linarith [hy'.1]
    have hgrad_x : (primalDualQPGrad (pseudogradMat errQ) (pseudogradVec errC) b Fin.elim0
        z₀).ofLp (Sum.inl errIdx) = 34 / 10 := by
      rw [primalDualQPGrad_packPrimalDual, ofLp_packPrimalDual_inl, WithLp.ofLp_toLp]
      simp [mulVec, dotProduct, errQ, errC]
      norm_num
    have hgrad_l : (primalDualQPGrad (pseudogradMat errQ) (pseudogradVec errC) b Fin.elim0
        z₀).ofLp (Sum.inr (Sum.inl 0)) = -1 := by
      simp [z₀, b]
    have hz₀_x : z₀.ofLp (Sum.inl errIdx) = 27 / 10 := by simp [z₀]
    have hz₀_l : z₀.ofLp (Sum.inr (Sum.inl 0)) = 7 / 10 := by simp [z₀]
    have hz₁_x : z₁Val.ofLp (Sum.inl errIdx) = 21 / 10 := by simp [z₁Val]
    have hz₁_l : z₁Val.ofLp (Sum.inr (Sum.inl 0)) = 1 / 10 := by simp [z₁Val]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hgrad_x, hgrad_l, hz₀_x, hz₀_l, hz₁_x, hz₁_l, hx_eq]
    linarith
  have hx₁_eq : apgCanonicalPrimalX (pseudogradMat errQ) (pseudogradVec errC) A b errE Fin.elim0
      hne z₀ 1 = (unpackPrimalDual z₁Val).1 := by
    rw [apgCanonicalPrimalX_def, apgPrimalX_def, ← apgCanonicalSeq_def, hz₁_eq]
  have hgap : (unpackPrimalDual z₁Val).2.1 ⬝ᵥ (b - A *ᵥ (unpackPrimalDual z₁Val).1.ofLp) =
      11 / 100 := by
    simp [dotProduct, mulVec, z₁Val, A, b]; norm_num
  have hlit_rhs : 4 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) *
      ‖z₁Val - packPrimalDual xStar lamStar Fin.elim0‖ ^ 2 / ((1 : ℝ) + 1) ^ 2 = 2 / 100 := by
    rw [spectralNorm_symPart_errQ, err1D_norm_sq_sub]
    simp only [z₁Val, xStar, lamStar, ofLp_packPrimalDual_inl, ofLp_packPrimalDual_inr_inl]
    norm_num
  have hrep : (unpackPrimalDual z₁Val).2.1 ⬝ᵥ
      (b - A *ᵥ (unpackPrimalDual z₁Val).1.ofLp) ≤
      4 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) *
        ‖z₀ - packPrimalDual xStar lamStar Fin.elim0‖ ^ 2 / ((1 : ℝ) + 1) ^ 2 := by
    have h := apgCanonicalSeq_complSlack_le isMonotone_errQ hne hFs z₀ hkkt le_rfl
    simp only [Nat.cast_one] at h
    rwa [hz₁_eq, hx₁_eq] at h
  have hlt : 4 * Matrix.spectralNorm (Matrix.symPart (pseudogradMat errQ)) *
      ‖z₁Val - packPrimalDual xStar lamStar Fin.elim0‖ ^ 2 / ((1 : ℝ) + 1) ^ 2 <
      (unpackPrimalDual z₁Val).2.1 ⬝ᵥ (b - A *ᵥ (unpackPrimalDual z₁Val).1.ofLp) := by
    rw [hgap, hlit_rhs]; norm_num
  refine ⟨errQ, errC, A, b, errE, Fin.elim0, z₀, hne, xStar, lamStar, Fin.elim0,
    hQ, isMonotone_errQ, hFs, hkkt, hz₀_mem, ?_⟩
  rw [hz₁_eq, hx₁_eq]
  exact ⟨hgap, by simpa using hlit_rhs, by simpa using hlt, by simpa using hrep⟩

end FormulaDiscrepancyCounterexamples

end Papers.arxiv_2608_07336

