module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Zhang, Reza Parvaz, Rui Yang,
   "Framelet-Based Blind Image Restoration with Minimax Concave Regularization",
   arXiv:2604.19314 (v1), https://arxiv.org/abs/2604.19314. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2604_19314.McpSplitting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Forward–Backward Splitting for the MCP Subproblem (Proposition 3.2)

This module formalizes the gradient Lipschitz bound, Baillon–Haddad co-coercivity, Fejér
monotonicity, and global sequence convergence of Forward–Backward Splitting for the MCP
subproblem `(3.5)`–`(3.8)` (Proposition 3.2, `rezatext.tex:555–686`) on
`EuclideanSpace ℝ m`:

- Continuous differentiability and exact gradient formula
  $\nabla f_1(\mathbf{u}) = \frac{2\beta}{\lambda\sigma}(\mathbf{u} - \mathbf{y}_W) -
  \alpha(\mathbf{u} - \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{u}))$
  (`hasGradientAt_mcpSubproblemSmooth`, `gradient_mcpSubproblemSmooth`).
- Firm nonexpansiveness of the proximal residual
  $\mathrm{id} - \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}$ (`firmlyNonexpansive_proximalL1`),
  Lipschitz continuity of $\nabla f_1$ with constant $\rho = \frac{2\beta}{\lambda\sigma} + \alpha$
  (`lipschitz_gradientMcpSmooth`), descent lemma (`descent_lemma_of_lipschitz_grad`), and
  Baillon–Haddad co-coercivity (`cocoercive_gradientMcpSmooth`).
- Global convergence of the Forward–Backward Splitting iteration `(3.8)` (`fbsMcpSeq`) to a
  global minimizer of `(3.5)` for every step size $0 < \tau < 2/\rho$ (`tendsto_fbsMcpSeq`,
  Proposition 3.2).

## Main declarations

- `Papers.arxiv_2604_19314.gradientMcpSmooth`
- `Papers.arxiv_2604_19314.hasGradientAt_mcpSubproblemSmooth`
- `Papers.arxiv_2604_19314.lipschitz_gradientMcpSmooth`
- `Papers.arxiv_2604_19314.cocoercive_gradientMcpSmooth`
- `Papers.arxiv_2604_19314.fbsMcpStep`
- `Papers.arxiv_2604_19314.fbsMcpSeq`
- `Papers.arxiv_2604_19314.tendsto_fbsMcpSeq`

## Source correspondence

- Eq. (3.8) (`\label{tt1}`, `rezatext.tex:561–585`)
- Proposition 3.2 (`rezatext.tex:555–686`)

## Formalization Notes

- None.
-/

public section

open scoped RealInnerProductSpace Topology
open Filter Metric

namespace Papers.arxiv_2604_19314

section GradientAndLipschitz

variable {m : Type*} [Fintype m]

/-- Explicit gradient $\nabla f_1(\mathbf{u}) = \frac{2\beta}{\lambda\sigma}(\mathbf{u} -
\mathbf{y}_W) - \alpha(\mathbf{u} - \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{u}))$
(`rezatext.tex:609–619`). -/
@[expose] noncomputable def gradientMcpSmooth (β lam σ α : ℝ)
    (yW u : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  (2 * β / (lam * σ)) • (u - yW) - α • (u - proximalL1 α u)

omit [Fintype m] in
/-- Definitional unfolding lemma for `gradientMcpSmooth`. -/
lemma gradientMcpSmooth_def (β lam σ α : ℝ) (yW u : EuclideanSpace ℝ m) :
    gradientMcpSmooth β lam σ α yW u =
      (2 * β / (lam * σ)) • (u - yW) - α • (u - proximalL1 α u) := rfl

private lemma hasGradientAt_norm_sub_sq (yW u : EuclideanSpace ℝ m) :
    HasGradientAt (fun z : EuclideanSpace ℝ m ↦ ‖z - yW‖ ^ 2) ((2 : ℝ) • (u - yW)) u := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds u hc] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hid : ‖z - yW‖ ^ 2 - ‖u - yW‖ ^ 2 - ⟪(2 : ℝ) • (u - yW), z - u⟫ = ‖z - u‖ ^ 2 := by
    have hsplit : z - yW = (u - yW) + (z - u) := by module
    rw [hsplit, norm_add_sq_real, inner_smul_left]
    simp only [conj_trivial]
    ring
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

/-- Exact gradient theorem for $f_1$ (`rezatext.tex:606–620`): for $\alpha > 0$,
$\nabla f_1(\mathbf{u}) = \frac{2\beta}{\lambda\sigma}(\mathbf{u} - \mathbf{y}_W) -
\alpha(\mathbf{u} - \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{u}))$. -/
theorem hasGradientAt_mcpSubproblemSmooth {β lam σ α : ℝ} (hα : 0 < α)
    (yW u : EuclideanSpace ℝ m) :
    HasGradientAt (mcpSubproblemSmooth β lam σ α yW)
      (gradientMcpSmooth β lam σ α yW u) u := by
  have hq := (hasGradientAt_iff_isLittleO).mp (hasGradientAt_norm_sub_sq yW u)
  have hs := (hasGradientAt_iff_isLittleO).mp (hasGradientAt_scaledL1Moreau hα u)
  rw [hasGradientAt_iff_isLittleO]
  have hdiff := (hq.const_smul_left (β / (lam * σ))).sub hs
  refine hdiff.congr' ?_ EventuallyEq.rfl
  filter_upwards with z
  simp only [mcpSubproblemSmooth_def, gradientMcpSmooth_def, Pi.smul_apply, smul_eq_mul,
    inner_sub_left, inner_smul_left, conj_trivial]
  ring

/-- `gradient (mcpSubproblemSmooth β lam σ α yW) u = gradientMcpSmooth β lam σ α yW u`. -/
theorem gradient_mcpSubproblemSmooth {β lam σ α : ℝ} (hα : 0 < α)
    (yW u : EuclideanSpace ℝ m) :
    gradient (mcpSubproblemSmooth β lam σ α yW) u =
      gradientMcpSmooth β lam σ α yW u :=
  (hasGradientAt_mcpSubproblemSmooth hα yW u).gradient

/-- Firm nonexpansiveness of the residual $\mathrm{id} - \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}$
(`rezatext.tex:624–636`): for $\alpha > 0$ and all $\mathbf{u}_1, \mathbf{u}_2$,
$\|(\mathbf{u}_1 - \mathbf{u}_2) - (\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{u}_1) -
\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{u}_2))\|_2^2 \le
\|\mathbf{u}_1 - \mathbf{u}_2\|_2^2$. -/
theorem firmlyNonexpansive_proximalL1 {α : ℝ} (hα : 0 < α)
    (u₁ u₂ : EuclideanSpace ℝ m) :
    ‖(u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂)‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by
  have hfirm := EuclideanSpace.norm_softThreshold_sub_sq_add_residual_sq_le
    (inv_nonneg.mpr hα.le) u₁ u₂
  have hnonneg : 0 ≤ ‖proximalL1 α u₁ - proximalL1 α u₂‖ ^ 2 := sq_nonneg _
  have heq : (u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂) =
      (u₁ - proximalL1 α u₁) - (u₂ - proximalL1 α u₂) := by module
  rw [heq]
  rw [proximalL1_def, proximalL1_def] at hnonneg ⊢
  linarith

/-- Lipschitz continuity of $\nabla f_1$ (`rezatext.tex:639–679`): for $\beta \ge 0$, $\lambda > 0$,
$\sigma > 0$, and $\alpha > 0$, $\nabla f_1$ is Lipschitz continuous with constant
$\rho = \frac{2\beta}{\lambda\sigma} + \alpha$. -/
theorem lipschitz_gradientMcpSmooth {β lam σ α : ℝ} (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 < α) (yW u₁ u₂ : EuclideanSpace ℝ m) :
    ‖gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂‖ ≤
      (2 * β / (lam * σ) + α) * ‖u₁ - u₂‖ := by
  have hdiff :
      gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂ =
        (2 * β / (lam * σ)) • (u₁ - u₂) -
          α • ((u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂)) := by
    rw [gradientMcpSmooth_def, gradientMcpSmooth_def]
    module
  have hres_norm :
      ‖(u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂)‖ ≤ ‖u₁ - u₂‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (firmlyNonexpansive_proximalL1 hα u₁ u₂)
  have hc1 : 0 ≤ 2 * β / (lam * σ) := by positivity
  calc
    ‖gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂‖
        = ‖(2 * β / (lam * σ)) • (u₁ - u₂) -
            α • ((u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂))‖ := by rw [hdiff]
    _ ≤ ‖(2 * β / (lam * σ)) • (u₁ - u₂)‖ +
          ‖α • ((u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂))‖ := norm_sub_le _ _
    _ = (2 * β / (lam * σ)) * ‖u₁ - u₂‖ +
          α * ‖(u₁ - u₂) - (proximalL1 α u₁ - proximalL1 α u₂)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hα.le]
    _ ≤ (2 * β / (lam * σ)) * ‖u₁ - u₂‖ + α * ‖u₁ - u₂‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hres_norm hα.le)
          ((2 * β / (lam * σ)) * ‖u₁ - u₂‖)
    _ = (2 * β / (lam * σ) + α) * ‖u₁ - u₂‖ := by ring

private lemma hasDerivAt_comp_line {f : EuclideanSpace ℝ m → ℝ}
    {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    (hg : ∀ x, HasGradientAt f (g x) x) (u d : EuclideanSpace ℝ m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (u + s • d)) ⟪g (u + t • d), d⟫ t := by
  rw [hasDerivAt_iff_isLittleO]
  have hgt := (hasGradientAt_iff_isLittleO).mp (hg (u + t • d))
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  by_cases hd : ‖d‖ = 0
  · have hd0 : d = 0 := norm_eq_zero.mp hd
    filter_upwards with s
    simp only [hd0, smul_zero, add_zero, sub_self, inner_zero_right, norm_zero]
    exact mul_nonneg hc.le (abs_nonneg _)
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
    have hε : 0 < c / ‖d‖ := div_pos hc hd_pos
    have hev := (Asymptotics.isLittleO_iff.mp hgt) hε
    rw [Metric.eventually_nhds_iff] at hev ⊢
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨δ / ‖d‖, div_pos hδ_pos hd_pos, fun {s} hs ↦ ?_⟩
    rw [Real.dist_eq] at hs
    have hdist : dist (u + s • d) (u + t • d) < δ := by
      rw [dist_eq_norm]
      have hvec : (u + s • d) - (u + t • d) = (s - t) • d := by module
      rw [hvec, norm_smul, Real.norm_eq_abs]
      calc
        |s - t| * ‖d‖ < (δ / ‖d‖) * ‖d‖ := mul_lt_mul_of_pos_right hs hd_pos
        _ = δ := div_mul_cancel₀ δ hd
    have hbound := hδ hdist
    have hvec : (u + s • d) - (u + t • d) = (s - t) • d := by module
    rw [hvec, inner_smul_right, norm_smul, Real.norm_eq_abs] at hbound
    have hsmul_eq : (s - t) • ⟪g (u + t • d), d⟫ = (s - t) * ⟪g (u + t • d), d⟫ := rfl
    rw [hsmul_eq, Real.norm_eq_abs]
    calc
      ‖f (u + s • d) - f (u + t • d) - (s - t) * ⟪g (u + t • d), d⟫‖
          ≤ (c / ‖d‖) * (|s - t| * ‖d‖) := hbound
      _ = c * |s - t| := by
        calc
          (c / ‖d‖) * (|s - t| * ‖d‖) = (c / ‖d‖ * ‖d‖) * |s - t| := by ring
          _ = c * |s - t| := by rw [div_mul_cancel₀ c hd]

/-- Quadratic descent upper bound for any $C^1$ function on `EuclideanSpace ℝ m` with
$\rho$-Lipschitz gradient:
$f(\mathbf{v}) \le f(\mathbf{u}) + \langle \nabla f(\mathbf{u}), \mathbf{v} - \mathbf{u}\rangle +
\frac{\rho}{2}\|\mathbf{v} - \mathbf{u}\|_2^2$. -/
theorem descent_lemma_of_lipschitz_grad {f : EuclideanSpace ℝ m → ℝ}
    {g : EuclideanSpace ℝ m → EuclideanSpace ℝ m} {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ ρ * ‖x - y‖)
    (u v : EuclideanSpace ℝ m) :
    f v ≤ f u + ⟪g u, v - u⟫ + (ρ / 2) * ‖v - u‖ ^ 2 := by
  let d : EuclideanSpace ℝ m := v - u
  let φ : ℝ → ℝ := fun t ↦ f (u + t • d) - t * ⟪g u, d⟫
  let ψ : ℝ → ℝ := fun t ↦ f u + (ρ / 2) * t ^ 2 * ‖d‖ ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (⟪g (u + t • d) - g u, d⟫) t := by
    intro t
    have hcomp := hasDerivAt_comp_line hg u d t
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g u, d⟫) ⟪g u, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g u, d⟫
    convert hcomp.sub hlin using 1
    rw [inner_sub_left]
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ρ * t * ‖d‖ ^ 2) t := by
    intro t
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert ((hpow.const_mul (ρ / 2)).mul_const (‖d‖ ^ 2)).const_add (f u) using 1
    ring
  have hmono : MonotoneOn (fun t ↦ ψ t - φ t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ ((hψ_deriv t).sub (hφ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hψ_deriv t).sub (hφ_deriv t)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    have hsub_deriv : deriv (fun s ↦ ψ s - φ s) t = ρ * t * ‖d‖ ^ 2 - ⟪g (u + t • d) - g u, d⟫ :=
      ((hψ_deriv t).sub (hφ_deriv t)).deriv
    rw [hsub_deriv]
    have hcs : ⟪g (u + t • d) - g u, d⟫ ≤ ‖g (u + t • d) - g u‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip_t : ‖g (u + t • d) - g u‖ ≤ ρ * (t * ‖d‖) := by
      calc
        ‖g (u + t • d) - g u‖ ≤ ρ * ‖(u + t • d) - u‖ := hlip _ _
        _ = ρ * (t * ‖d‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hbound : ⟪g (u + t • d) - g u, d⟫ ≤ ρ * t * ‖d‖ ^ 2 := by
      calc
        ⟪g (u + t • d) - g u, d⟫ ≤ ‖g (u + t • d) - g u‖ * ‖d‖ := hcs
        _ ≤ (ρ * (t * ‖d‖)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right hlip_t (norm_nonneg d)
        _ = ρ * t * ‖d‖ ^ 2 := by ring
    linarith
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  dsimp only at h01
  have h0 : ψ 0 - φ 0 = 0 := by
    dsimp only [ψ, φ]
    simp
  have h1 : ψ 1 - φ 1 = (f u + ⟪g u, d⟫ + (ρ / 2) * ‖d‖ ^ 2) - f v := by
    dsimp only [ψ, φ, d]
    simp only [one_pow, mul_one, one_smul, add_sub_cancel]
    ring
  rw [h0, h1] at h01
  linarith

/-- Baillon–Haddad co-coercivity of $\nabla f_1$: when $0 < \alpha \le
\frac{2\beta}{\lambda\sigma}$ and $\rho = \frac{2\beta}{\lambda\sigma} + \alpha$,
$\frac{1}{\rho}\|\nabla f_1(\mathbf{u}_1) - \nabla f_1(\mathbf{u}_2)\|_2^2 \le
\langle \nabla f_1(\mathbf{u}_1) - \nabla f_1(\mathbf{u}_2), \mathbf{u}_1 - \mathbf{u}_2\rangle$. -/
theorem cocoercive_gradientMcpSmooth {β lam σ α : ℝ} (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 < α) (hcond : α ≤ 2 * β / (lam * σ))
    (yW u₁ u₂ : EuclideanSpace ℝ m) :
    let ρ : ℝ := 2 * β / (lam * σ) + α
    (1 / ρ) * ‖gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂‖ ^ 2 ≤
      ⟪gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂, u₁ - u₂⟫ := by
  intro ρ
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hlip_norm : ∀ x y,
      ‖gradientMcpSmooth β lam σ α yW x - gradientMcpSmooth β lam σ α yW y‖ ≤ ρ * ‖x - y‖ :=
    fun x y ↦ lipschitz_gradientMcpSmooth hβ hlam hσ hα yW x y
  have hconv := convexOn_mcpSubproblemSmooth (m := m) hα hcond yW
  have hgrad := hasGradientAt_mcpSubproblemSmooth (m := m) (β := β) (lam := lam) (σ := σ) hα yW
  have h_one_side : ∀ a b : EuclideanSpace ℝ m,
      (1 / (2 * ρ)) *
          ‖gradientMcpSmooth β lam σ α yW a - gradientMcpSmooth β lam σ α yW b‖ ^ 2 ≤
        mcpSubproblemSmooth β lam σ α yW b - mcpSubproblemSmooth β lam σ α yW a -
          ⟪gradientMcpSmooth β lam σ α yW a, b - a⟫ := by
    intro a b
    let f := mcpSubproblemSmooth β lam σ α yW
    let g := gradientMcpSmooth β lam σ α yW
    let h : EuclideanSpace ℝ m → ℝ := fun z ↦ f z - ⟪g a, z⟫
    let gh : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun z ↦ g z - g a
    have hh_conv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
      have hfc := hconv.2 (Set.mem_univ u) (Set.mem_univ v) hs ht hst
      simp only [smul_eq_mul] at hfc
      simp only [h, inner_add_right, inner_smul_right, smul_eq_mul]
      linarith
    have hh_grad : ∀ z, HasGradientAt h (gh z) z := by
      intro z
      have hlin_grad : HasGradientAt (fun x ↦ ⟪g a, x⟫) (g a) z := by
        rw [hasGradientAt_iff_isLittleO]
        refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
        filter_upwards with x
        have hzero : ⟪g a, x⟫ - ⟪g a, z⟫ - ⟪g a, x - z⟫ = 0 := by
          rw [inner_sub_right]
          ring
        rw [hzero, norm_zero]
        exact mul_nonneg hc.le (norm_nonneg _)
      rw [hasGradientAt_iff_isLittleO] at hlin_grad ⊢
      have hfz := (hasGradientAt_iff_isLittleO).mp (hgrad z)
      refine (hfz.sub hlin_grad).congr' ?_ EventuallyEq.rfl
      filter_upwards with x
      simp only [h, gh, inner_sub_left]
      ring
    have hh_min : ∀ z, h a ≤ h z := by
      intro z
      have hsupp : ⟪gh a, z - a⟫ ≤ h z - h a := by
        have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
            (h (a + t • (z - a)) - h a) / t ≤ h z - h a := by
          intro t ht0 ht1
          have hc := hh_conv.2 (Set.mem_univ a) (Set.mem_univ z)
            (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
          have hpt : (1 - t) • a + t • z = a + t • (z - a) := by module
          rw [hpt, smul_eq_mul, smul_eq_mul] at hc
          rw [div_le_iff₀ ht0]
          linarith
        have hderiv : HasDerivAt (fun t : ℝ ↦ h (a + t • (z - a)))
            ⟪gh a, z - a⟫ 0 := by
          simpa only [zero_smul, add_zero] using hasDerivAt_comp_line hh_grad a (z - a) 0
        have hslope := hderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t⁻¹ * (h (a + t • (z - a)) - h a) ≤ h z - h a := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          rw [inv_mul_eq_div]
          exact h1 t ht.1 ht.2.le
        exact le_of_tendsto hslope hev
      have hga0 : gh a = 0 := sub_self (g a)
      rw [hga0, inner_zero_left] at hsupp
      linarith
    let w : EuclideanSpace ℝ m := b - (1 / ρ) • gh b
    have hdesc := descent_lemma_of_lipschitz_grad hρ.le hh_grad
      (fun x y ↦ by
        have hsub : gh x - gh y = g x - g y := sub_sub_sub_cancel_right _ _ _
        rw [hsub]
        exact hlip_norm x y) b w
    have hw_min := hh_min w
    have hw_diff : w - b = -(1 / ρ) • gh b := by
      dsimp only [w]
      module
    have hw_inner : ⟪gh b, w - b⟫ = -(1 / ρ) * ‖gh b‖ ^ 2 := by
      rw [hw_diff, inner_smul_right, real_inner_self_eq_norm_sq]
    have hw_norm : ‖w - b‖ ^ 2 = (1 / ρ) ^ 2 * ‖gh b‖ ^ 2 := by
      rw [hw_diff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (one_div_pos.mpr hρ), mul_pow]
    rw [hw_inner, hw_norm] at hdesc
    have h_alg : h b + -(1 / ρ) * ‖gh b‖ ^ 2 + ρ / 2 * ((1 / ρ) ^ 2 * ‖gh b‖ ^ 2) =
        h b - (1 / (2 * ρ)) * ‖gh b‖ ^ 2 := by
      field_simp [hρ.ne']
      ring
    rw [h_alg] at hdesc
    have h1 : (1 / (2 * ρ)) * ‖gh b‖ ^ 2 ≤ h b - h a := by linarith
    have h2 : h b - h a = mcpSubproblemSmooth β lam σ α yW b -
        mcpSubproblemSmooth β lam σ α yW a -
        ⟪gradientMcpSmooth β lam σ α yW a, b - a⟫ := by
      dsimp only [h, f, g]
      rw [inner_sub_right]
      ring
    have h3 : ‖g a - g b‖ ^ 2 = ‖gh b‖ ^ 2 := by
      dsimp only [gh]
      rw [norm_sub_rev]
    rw [h3]
    exact h1.trans_eq h2
  have hs1 := h_one_side u₁ u₂
  have hs2 := h_one_side u₂ u₁
  rw [norm_sub_rev] at hs2
  have hinner_id :
      ⟪gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂, u₁ - u₂⟫ =
        -⟪gradientMcpSmooth β lam σ α yW u₁, u₂ - u₁⟫ -
          ⟪gradientMcpSmooth β lam σ α yW u₂, u₁ - u₂⟫ := by
    have hneg : u₂ - u₁ = -(u₁ - u₂) := by module
    rw [hneg, inner_neg_right, inner_sub_left]
    ring
  rw [hinner_id]
  have hdouble :
      (1 / ρ) * ‖gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂‖ ^ 2 =
        (1 / (2 * ρ)) *
            ‖gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂‖ ^ 2 +
          (1 / (2 * ρ)) *
            ‖gradientMcpSmooth β lam σ α yW u₁ - gradientMcpSmooth β lam σ α yW u₂‖ ^ 2 := by
    field_simp [hρ.ne']
    ring
  linarith

end GradientAndLipschitz

section FbsConvergence

variable {m : Type*} [Fintype m]

/-- Single Forward–Backward Splitting step
$\mathbf{u}^{(k+1)} = \mathrm{prox}_{\tau\|\cdot\|_1}(\mathbf{u}^{(k)} -
\tau \nabla f_1(\mathbf{u}^{(k)}))$. -/
@[expose] noncomputable def fbsMcpStep (β lam σ α τ : ℝ)
    (yW u : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  EuclideanSpace.softThreshold τ (u - τ • gradientMcpSmooth β lam σ α yW u)

omit [Fintype m] in
/-- Definitional unfolding lemma for `fbsMcpStep`. -/
lemma fbsMcpStep_def (β lam σ α τ : ℝ) (yW u : EuclideanSpace ℝ m) :
    fbsMcpStep β lam σ α τ yW u =
      EuclideanSpace.softThreshold τ (u - τ • gradientMcpSmooth β lam σ α yW u) := rfl

/-- Sequence $\{\mathbf{u}^{(k)}\}_{k \ge 0}$ generated by Forward–Backward Splitting
starting from $\mathbf{u}^{(0)}$. -/
@[expose] noncomputable def fbsMcpSeq (β lam σ α τ : ℝ)
    (yW u₀ : EuclideanSpace ℝ m) : ℕ → EuclideanSpace ℝ m
  | 0 => u₀
  | k + 1 => fbsMcpStep β lam σ α τ yW (fbsMcpSeq β lam σ α τ yW u₀ k)

omit [Fintype m] in
/-- Step recurrence for `fbsMcpSeq`. -/
lemma fbsMcpSeq_succ (β lam σ α τ : ℝ) (yW u₀ : EuclideanSpace ℝ m) (k : ℕ) :
    fbsMcpSeq β lam σ α τ yW u₀ (k + 1) =
      fbsMcpStep β lam σ α τ yW (fbsMcpSeq β lam σ α τ yW u₀ k) := rfl

omit [Fintype m] in
/-- Continuity of the FBS operator `fbsMcpStep`. -/
theorem continuous_fbsMcpStep (β lam σ α τ : ℝ) (yW : EuclideanSpace ℝ m) :
    Continuous (fbsMcpStep β lam σ α τ yW) := by
  have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ m → (m → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)
  have hto : Continuous (WithLp.toLp 2 : (m → ℝ) → EuclideanSpace ℝ m) :=
    PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)
  have harg : Continuous (fun u : EuclideanSpace ℝ m ↦
      u - τ • gradientMcpSmooth β lam σ α yW u) := by
    have hcoord : Continuous (fun u : EuclideanSpace ℝ m ↦ fun i : m ↦
        u i - τ * ((2 * β / (lam * σ)) * (u i - yW i) -
          α * (u i - Real.softThreshold α⁻¹ (u i)))) := by
      refine continuous_pi fun i ↦ ?_
      have hi : Continuous (fun u : EuclideanSpace ℝ m ↦ u i) :=
        (continuous_apply i).comp hof
      have hst : Continuous (fun u : EuclideanSpace ℝ m ↦ Real.softThreshold α⁻¹ (u i)) :=
        (Real.continuous_softThreshold α⁻¹).comp hi
      exact hi.sub (continuous_const.mul
        ((continuous_const.mul (hi.sub continuous_const)).sub
          (continuous_const.mul (hi.sub hst))))
    have heq : (fun u : EuclideanSpace ℝ m ↦ u - τ • gradientMcpSmooth β lam σ α yW u) =
        fun u ↦ WithLp.toLp 2 (fun i : m ↦
          u i - τ * ((2 * β / (lam * σ)) * (u i - yW i) -
            α * (u i - Real.softThreshold α⁻¹ (u i)))) := by
      ext u i
      simp [gradientMcpSmooth_def, proximalL1_def, EuclideanSpace.softThreshold_apply, smul_eq_mul]
    rw [heq]
    exact hto.comp hcoord
  unfold fbsMcpStep
  exact (EuclideanSpace.continuous_softThreshold τ).comp harg

/-- Variational characterization of one FBS proximal-gradient step: for $\tau > 0$,
$\mathbf{u}^+ = \mathrm{fbsMcpStep}(\mathbf{u})$ satisfies for every $\mathbf{v}$,
$\tau(\|\mathbf{u}^+\|_1 - \|\mathbf{v}\|_1 + \langle \nabla f_1(\mathbf{u}), \mathbf{u}^+ -
\mathbf{v}\rangle) + \frac{1}{2}\|\mathbf{u}^+ - \mathbf{u}\|_2^2 +
\frac{1}{2}\|\mathbf{v} - \mathbf{u}^+\|_2^2 \le
\frac{1}{2}\|\mathbf{v} - \mathbf{u}\|_2^2$. -/
theorem fbsMcpStep_variational_ineq {τ : ℝ} (hτ : 0 < τ) (β lam σ α : ℝ)
    (yW u v : EuclideanSpace ℝ m) :
    let uNext := fbsMcpStep β lam σ α τ yW u
    let g := gradientMcpSmooth β lam σ α yW u
    τ * (l1Norm uNext - l1Norm v + ⟪g, uNext - v⟫) +
        (1 / 2) * ‖uNext - u‖ ^ 2 + (1 / 2) * ‖v - uNext‖ ^ 2 ≤
      (1 / 2) * ‖v - u‖ ^ 2 := by
  intro uNext g
  let z : EuclideanSpace ℝ m := u - τ • g
  have hprox :
      (1 / 2) * ‖z - uNext‖ ^ 2 + τ * (∑ j : m, |uNext j|) +
          (1 / 2) * ‖v - uNext‖ ^ 2 ≤
        (1 / 2) * ‖z - v‖ ^ 2 + τ * (∑ j : m, |v j|) :=
    EuclideanSpace.proximal_gap_softThreshold hτ.le z v
  have hz_next : z - uNext = -(uNext - u) - τ • g := by
    dsimp only [z]
    module
  have hz_v : z - v = -(v - u) - τ • g := by
    dsimp only [z]
    module
  have hnorm_next :
      ‖z - uNext‖ ^ 2 = ‖uNext - u‖ ^ 2 + 2 * τ * ⟪g, uNext - u⟫ + τ ^ 2 * ‖g‖ ^ 2 := by
    rw [hz_next, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le,
      inner_neg_left, inner_smul_right, real_inner_comm g (uNext - u)]
    ring
  have hnorm_v :
      ‖z - v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * τ * ⟪g, v - u⟫ + τ ^ 2 * ‖g‖ ^ 2 := by
    rw [hz_v, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le,
      inner_neg_left, inner_smul_right, real_inner_comm g (v - u)]
    ring
  rw [hnorm_next, hnorm_v, ← l1Norm_def, ← l1Norm_def] at hprox
  have hinner_diff : ⟪g, uNext - u⟫ - ⟪g, v - u⟫ = ⟪g, uNext - v⟫ := by
    rw [← inner_sub_right]
    congr 1
    module
  have hring :
      τ * (l1Norm uNext - l1Norm v + ⟪g, uNext - v⟫) +
          (1 / 2) * ‖uNext - u‖ ^ 2 + (1 / 2) * ‖v - uNext‖ ^ 2 -
        (1 / 2) * ‖v - u‖ ^ 2 =
      (1 / 2 * (‖uNext - u‖ ^ 2 + 2 * τ * ⟪g, uNext - u⟫ + τ ^ 2 * ‖g‖ ^ 2) +
          τ * l1Norm uNext + (1 / 2) * ‖v - uNext‖ ^ 2) -
        (1 / 2 * (‖v - u‖ ^ 2 + 2 * τ * ⟪g, v - u⟫ + τ ^ 2 * ‖g‖ ^ 2) + τ * l1Norm v) := by
    rw [← hinner_diff]
    ring
  linarith

/-- Fixed-point optimality characterization: for $0 < \alpha \le \frac{2\beta}{\lambda\sigma}$
and $\tau > 0$, $\mathbf{u}^*$ is a global minimizer of $F$ on `Set.univ` if and only if
$\mathbf{u}^* = \mathrm{fbsMcpStep}(\mathbf{u}^*)$. -/
theorem isMinOn_mcpSubproblemObj_iff_fixedPoint {β lam σ α τ : ℝ} (hα : 0 < α)
    (hcond : α ≤ 2 * β / (lam * σ)) (hτ : 0 < τ) (yW uStar : EuclideanSpace ℝ m) :
    IsMinOn (mcpSubproblemObj β lam σ α yW) Set.univ uStar ↔
      fbsMcpStep β lam σ α τ yW uStar = uStar := by
  have hconv_f1 := convexOn_mcpSubproblemSmooth (m := m) hα hcond yW
  have hgrad_f1 := hasGradientAt_mcpSubproblemSmooth (m := m) (β := β) (lam := lam) (σ := σ) hα yW
  constructor
  · intro hmin
    have hopt : ∀ v : EuclideanSpace ℝ m,
        0 ≤ ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ + (l1Norm v - l1Norm uStar) := by
      intro v
      have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
          0 ≤ (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
            mcpSubproblemSmooth β lam σ α yW uStar) / t + (l1Norm v - l1Norm uStar) := by
        intro t ht0 ht1
        have hle := isMinOn_univ_iff.mp hmin (uStar + t • (v - uStar))
        have hl1_conv := convexOn_l1Norm.2 (Set.mem_univ uStar) (Set.mem_univ v)
          (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
        have hpt : (1 - t) • uStar + t • v = uStar + t • (v - uStar) := by module
        rw [hpt, smul_eq_mul, smul_eq_mul] at hl1_conv
        rw [mcpSubproblemObj_def, mcpSubproblemObj_def] at hle
        have hnum : 0 ≤ (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
            mcpSubproblemSmooth β lam σ α yW uStar) + t * (l1Norm v - l1Norm uStar) := by
          nlinarith
        calc
          0 ≤ ((mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
              mcpSubproblemSmooth β lam σ α yW uStar) + t * (l1Norm v - l1Norm uStar)) / t :=
            div_nonneg hnum ht0.le
          _ = (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
              mcpSubproblemSmooth β lam σ α yW uStar) / t + (l1Norm v - l1Norm uStar) := by
            field_simp [ht0.ne']
      have hderiv : HasDerivAt
          (fun t : ℝ ↦ mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)))
          ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ 0 := by
        simpa only [zero_smul, add_zero] using hasDerivAt_comp_line hgrad_f1 uStar (v - uStar) 0
      have hslope := hderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
      have htend : Tendsto
          (fun t : ℝ ↦ t⁻¹ * (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
            mcpSubproblemSmooth β lam σ α yW uStar) + (l1Norm v - l1Norm uStar))
          (𝓝[>] 0)
          (𝓝 (⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ +
            (l1Norm v - l1Norm uStar))) :=
        hslope.add_const _
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 ≤ t⁻¹ * (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
            mcpSubproblemSmooth β lam σ α yW uStar) + (l1Norm v - l1Norm uStar) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [inv_mul_eq_div]
        exact h1 t ht.1 ht.2.le
      exact ge_of_tendsto htend hev
    rw [fbsMcpStep_def, eq_comm, ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hτ.le]
    intro v
    let z : EuclideanSpace ℝ m := uStar - τ • gradientMcpSmooth β lam σ α yW uStar
    have hz_u : z - uStar = -τ • gradientMcpSmooth β lam σ α yW uStar := by
      dsimp only [z]
      module
    have hz_v : z - v = -(v - uStar) - τ • gradientMcpSmooth β lam σ α yW uStar := by
      dsimp only [z]
      module
    have hnorm_u : ‖z - uStar‖ ^ 2 = τ ^ 2 * ‖gradientMcpSmooth β lam σ α yW uStar‖ ^ 2 := by
      rw [hz_u, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hτ, mul_pow]
    have hnorm_v :
        ‖z - v‖ ^ 2 = ‖v - uStar‖ ^ 2 +
          2 * τ * ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ +
          τ ^ 2 * ‖gradientMcpSmooth β lam σ α yW uStar‖ ^ 2 := by
      rw [hz_v, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le,
        inner_neg_left, inner_smul_right,
        real_inner_comm (gradientMcpSmooth β lam σ α yW uStar) (v - uStar)]
      ring
    rw [hnorm_u, hnorm_v, ← l1Norm_def, ← l1Norm_def]
    have h0 := hopt v
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖v - uStar‖ ^ 2 := by positivity
    nlinarith
  · intro hfix
    rw [isMinOn_univ_iff]
    intro v
    have hfirst : ∀ w : EuclideanSpace ℝ m,
        τ * (l1Norm uStar - l1Norm w + ⟪gradientMcpSmooth β lam σ α yW uStar, uStar - w⟫) ≤
          (1 / 2) * ‖w - uStar‖ ^ 2 := by
      intro w
      have hw := fbsMcpStep_variational_ineq hτ β lam σ α yW uStar w
      dsimp only at hw
      rw [hfix, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at hw
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w - uStar‖ ^ 2 := by positivity
      linarith
    have hsubgrad : 0 ≤ ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ +
        (l1Norm v - l1Norm uStar) := by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := -(⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ + (l1Norm v - l1Norm uStar))
      have hδ : 0 < δ := by linarith
      by_cases hvu : ‖v - uStar‖ = 0
      · have hv_eq : v = uStar := sub_eq_zero.mp (norm_eq_zero.mp hvu)
        rw [hv_eq, sub_self, inner_zero_right, sub_self, add_zero] at hlt
        exact lt_irrefl 0 hlt
      · have hnorm_pos : 0 < ‖v - uStar‖ ^ 2 := sq_pos_of_ne_zero hvu
        let t : ℝ := min (1 / 2) (τ * δ / ‖v - uStar‖ ^ 2)
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        let w : EuclideanSpace ℝ m := uStar + t • (v - uStar)
        have hw_step := hfirst w
        have hwu : w - uStar = t • (v - uStar) := by
          dsimp only [w]
          module
        have huw : uStar - w = -t • (v - uStar) := by
          dsimp only [w]
          module
        have hl1_w : l1Norm w ≤ (1 - t) * l1Norm uStar + t * l1Norm v := by
          have hc := convexOn_l1Norm.2 (Set.mem_univ uStar) (Set.mem_univ v)
            (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
          have hpt : (1 - t) • uStar + t • v = w := by
            dsimp only [w]
            module
          rw [hpt, smul_eq_mul, smul_eq_mul] at hc
          exact hc
        rw [hwu, huw, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
          inner_smul_right] at hw_step
        have hbound :
            t * (τ * δ) ≤ (1 / 2) * (t ^ 2 * ‖v - uStar‖ ^ 2) := by
          have : -t * ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ +
              (l1Norm uStar - l1Norm w) ≥ t * δ := by
            dsimp only [δ]
            linarith
          nlinarith
        have ht_le_rhs : t ≤ τ * δ / ‖v - uStar‖ ^ 2 := min_le_right _ _
        have hquad_lt : (1 / 2) * (t ^ 2 * ‖v - uStar‖ ^ 2) < t * (τ * δ) := by
          have hmul : t * ‖v - uStar‖ ^ 2 ≤ τ * δ := (le_div_iff₀ hnorm_pos).mp ht_le_rhs
          nlinarith [sq_pos_of_pos ht_pos]
        linarith
    have hf1_subgrad :
        ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ ≤
          mcpSubproblemSmooth β lam σ α yW v - mcpSubproblemSmooth β lam σ α yW uStar := by
      have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
          (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
            mcpSubproblemSmooth β lam σ α yW uStar) / t ≤
            mcpSubproblemSmooth β lam σ α yW v - mcpSubproblemSmooth β lam σ α yW uStar := by
        intro t ht0 ht1
        have hc := hconv_f1.2 (Set.mem_univ uStar) (Set.mem_univ v)
          (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
        have hpt : (1 - t) • uStar + t • v = uStar + t • (v - uStar) := by module
        rw [hpt, smul_eq_mul, smul_eq_mul] at hc
        rw [div_le_iff₀ ht0]
        linarith
      have hderiv : HasDerivAt
          (fun t : ℝ ↦ mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)))
          ⟪gradientMcpSmooth β lam σ α yW uStar, v - uStar⟫ 0 := by
        simpa only [zero_smul, add_zero] using hasDerivAt_comp_line hgrad_f1 uStar (v - uStar) 0
      have hslope := hderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ * (mcpSubproblemSmooth β lam σ α yW (uStar + t • (v - uStar)) -
            mcpSubproblemSmooth β lam σ α yW uStar) ≤
            mcpSubproblemSmooth β lam σ α yW v - mcpSubproblemSmooth β lam σ α yW uStar := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [inv_mul_eq_div]
        exact h1 t ht.1 ht.2.le
      exact le_of_tendsto hslope hev
    rw [mcpSubproblemObj_def, mcpSubproblemObj_def]
    linarith

omit [Fintype m] in
private lemma continuous_sum_pi {s : Finset m} {g : m → (m → ℝ) → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a : m → ℝ ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : m → ℝ ↦ (0 : ℝ)))
  | @insert j s hj ih =>
    have h1 := hg j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have heq : (fun a : m → ℝ ↦ ∑ i ∈ insert j s, g i a) =
        fun a : m → ℝ ↦ g j a + ∑ i ∈ s, g i a := by
      ext a
      exact Finset.sum_insert hj
    rw [heq]
    exact h1.add h2

/-- Existence of a global minimizer of $F$ on `EuclideanSpace ℝ m` whenever $\beta > 0$,
$\lambda > 0$, $\sigma > 0$, and $\alpha > 0$. -/
theorem exists_isMinOn_mcpSubproblemObj {β lam σ α : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 < α) (yW : EuclideanSpace ℝ m) :
    ∃ uStar : EuclideanSpace ℝ m, IsMinOn (mcpSubproblemObj β lam σ α yW) Set.univ uStar := by
  let c : ℝ := β / (lam * σ)
  have hc : 0 < c := by dsimp only [c]; positivity
  let R : ℝ := Real.sqrt (mcpSubproblemObj β lam σ α yW yW / c)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let M : ℝ := R + ‖yW‖
  let cube : Set (m → ℝ) := Set.pi Set.univ (fun _ : m ↦ Set.Icc (-M) M)
  have hcomp : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hyW_mem : yW.ofLp ∈ cube := by
    intro i _
    have hcoord : |yW i| ≤ ‖yW‖ := Real.norm_eq_abs (yW i) ▸ PiLp.norm_apply_le yW i
    exact abs_le.mp (hcoord.trans (le_add_of_nonneg_left hR_nonneg))
  have hne : cube.Nonempty := ⟨yW.ofLp, hyW_mem⟩
  have hcont : Continuous (fun a : m → ℝ ↦ mcpSubproblemObj β lam σ α yW (WithLp.toLp 2 a)) := by
    have hcoord_eq :
        (fun a : m → ℝ ↦ mcpSubproblemObj β lam σ α yW (WithLp.toLp 2 a)) =
          fun a : m → ℝ ↦
            c * (∑ i : m, (a i - yW i) ^ 2) -
              (∑ i : m, (|Real.softThreshold α⁻¹ (a i)| +
                (α / 2) * (a i - Real.softThreshold α⁻¹ (a i)) ^ 2)) +
              (∑ i : m, |a i|) := by
      ext a
      simp only [mcpSubproblemObj_def, mcpSubproblemSmooth_def, scaledL1Moreau_pos_eq_prox hα,
        proximalL1_def, l1Norm_def, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.softThreshold_apply, WithLp.ofLp_sub, Pi.sub_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib, c]
    rw [hcoord_eq]
    have h1 : Continuous (fun a : m → ℝ ↦ ∑ i : m, (a i - yW i) ^ 2) :=
      continuous_sum_pi fun i _ ↦ ((continuous_apply i).sub continuous_const).pow 2
    have h2 : Continuous (fun a : m → ℝ ↦ ∑ i : m, (|Real.softThreshold α⁻¹ (a i)| +
        (α / 2) * (a i - Real.softThreshold α⁻¹ (a i)) ^ 2)) :=
      continuous_sum_pi fun i _ ↦ by
        have hi : Continuous (fun a : m → ℝ ↦ a i) := continuous_apply i
        have hst := (Real.continuous_softThreshold α⁻¹).comp hi
        exact hst.abs.add (continuous_const.mul ((hi.sub hst).pow 2))
    have h3 : Continuous (fun a : m → ℝ ↦ ∑ i : m, |a i|) :=
      continuous_sum_pi fun i _ ↦ (continuous_apply i).abs
    exact ((continuous_const.mul h1).sub h2).add h3
  obtain ⟨aStar, _, haStar_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  let uStar : EuclideanSpace ℝ m := WithLp.toLp 2 aStar
  refine ⟨uStar, isMinOn_univ_iff.mpr fun u ↦ ?_⟩
  by_cases hu : ‖u - yW‖ ≤ R
  · have hu_mem : u.ofLp ∈ cube := by
      intro i _
      have hcoord : |u i| ≤ ‖u‖ := Real.norm_eq_abs (u i) ▸ PiLp.norm_apply_le u i
      have htri : ‖u‖ ≤ M := by
        calc
          ‖u‖ = ‖(u - yW) + yW‖ := by congr 1; module
          _ ≤ ‖u - yW‖ + ‖yW‖ := norm_add_le _ _
          _ ≤ R + ‖yW‖ := add_le_add_left hu _
      exact abs_le.mp (hcoord.trans htri)
    exact haStar_min hu_mem
  · have hu_gt : R < ‖u - yW‖ := not_le.mp hu
    have hquad := quad_le_mcpSubproblemObj hα.le β lam σ yW u
    have hR_sq : R ^ 2 = mcpSubproblemObj β lam σ α yW yW / c := by
      refine Real.sq_sqrt ?_
      have h0 := mcpSubproblemObj_nonneg hβ.le hlam hσ hα.le yW yW
      positivity
    have hnorm_sq : R ^ 2 ≤ ‖u - yW‖ ^ 2 :=
      (sq_le_sq₀ hR_nonneg (norm_nonneg _)).mpr hu_gt.le
    have hyW_lt : mcpSubproblemObj β lam σ α yW yW ≤ mcpSubproblemObj β lam σ α yW u := by
      calc
        mcpSubproblemObj β lam σ α yW yW = c * R ^ 2 := by
          rw [hR_sq]
          field_simp [hc.ne']
        _ ≤ c * ‖u - yW‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq hc.le
        _ ≤ mcpSubproblemObj β lam σ α yW u := hquad
    exact (haStar_min hyW_mem).trans hyW_lt

/-- Single-step Fejér descent identity for FBS when $0 < \alpha \le \frac{2\beta}{\lambda\sigma}$,
$\rho = \frac{2\beta}{\lambda\sigma} + \alpha$, and $\tau > 0$:
for any fixed point $\mathbf{u}^*$ of `fbsMcpStep`,
$\|\mathbf{u}^+ - \mathbf{u}^*\|_2^2 + \left(1 - \frac{\tau\rho}{2}\right)\|\mathbf{u}^+ -
\mathbf{u}\|_2^2 \le \|\mathbf{u} - \mathbf{u}^*\|_2^2$. -/
theorem fbsMcpStep_fejer_desc {β lam σ α τ : ℝ} (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 < α) (hcond : α ≤ 2 * β / (lam * σ))
    (hτ_pos : 0 < τ) (yW u uStar : EuclideanSpace ℝ m)
    (hfix : fbsMcpStep β lam σ α τ yW uStar = uStar) :
    let ρ : ℝ := 2 * β / (lam * σ) + α
    let uNext := fbsMcpStep β lam σ α τ yW u
    ‖uNext - uStar‖ ^ 2 + (1 - τ * ρ / 2) * ‖uNext - u‖ ^ 2 ≤ ‖u - uStar‖ ^ 2 := by
  intro ρ uNext
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hv1 := fbsMcpStep_variational_ineq hτ_pos β lam σ α yW u uStar
  have hv2 := fbsMcpStep_variational_ineq hτ_pos β lam σ α yW uStar uNext
  dsimp only at hv1 hv2
  rw [hfix, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at hv2
  let g := gradientMcpSmooth β lam σ α yW u
  let gStar := gradientMcpSmooth β lam σ α yW uStar
  have hcoc := cocoercive_gradientMcpSmooth (m := m) hβ hlam hσ hα hcond yW u uStar
  dsimp only at hcoc
  have hinner_split :
      ⟪g - gStar, uNext - uStar⟫ = ⟪g - gStar, u - uStar⟫ + ⟪g - gStar, uNext - u⟫ := by
    rw [← inner_add_right]
    congr 1
    module
  have hyoung :
      -2 * τ * ⟪g - gStar, uNext - u⟫ ≤
        (2 * τ / ρ) * ‖g - gStar‖ ^ 2 + (τ * ρ / 2) * ‖uNext - u‖ ^ 2 := by
    have hcs : -⟪g - gStar, uNext - u⟫ ≤ ‖g - gStar‖ * ‖uNext - u‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have hcs2 : -2 * τ * ⟪g - gStar, uNext - u⟫ ≤ 2 * τ * (‖g - gStar‖ * ‖uNext - u‖) := by
      have : -2 * τ * ⟪g - gStar, uNext - u⟫ = (2 * τ) * (-⟪g - gStar, uNext - u⟫) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hs1 : Real.sqrt (2 * τ / ρ) ^ 2 = 2 * τ / ρ := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (τ * ρ / 2) ^ 2 = τ * ρ / 2 := Real.sq_sqrt (by positivity)
    have hs12 :
        Real.sqrt (2 * τ / ρ) * Real.sqrt (τ * ρ / 2) = τ := by
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : (2 * τ / ρ) * (τ * ρ / 2) = τ ^ 2 := by
        field_simp [hρ.ne']
      rw [hprod, Real.sqrt_sq hτ_pos.le]
    have hquad : 2 * τ * (‖g - gStar‖ * ‖uNext - u‖) ≤
        (2 * τ / ρ) * ‖g - gStar‖ ^ 2 + (τ * ρ / 2) * ‖uNext - u‖ ^ 2 := by
      calc
        2 * τ * (‖g - gStar‖ * ‖uNext - u‖)
            = 2 * (Real.sqrt (2 * τ / ρ) * Real.sqrt (τ * ρ / 2)) *
                (‖g - gStar‖ * ‖uNext - u‖) := by rw [hs12]
        _ = 2 * (Real.sqrt (2 * τ / ρ) * ‖g - gStar‖) *
              (Real.sqrt (τ * ρ / 2) * ‖uNext - u‖) := by ring
        _ ≤ (Real.sqrt (2 * τ / ρ) * ‖g - gStar‖) ^ 2 +
              (Real.sqrt (τ * ρ / 2) * ‖uNext - u‖) ^ 2 := two_mul_le_add_sq _ _
        _ = (2 * τ / ρ) * ‖g - gStar‖ ^ 2 + (τ * ρ / 2) * ‖uNext - u‖ ^ 2 := by
              rw [mul_pow, mul_pow, hs1, hs2]
    linarith
  have hsum :
      ‖uNext - uStar‖ ^ 2 + ‖uNext - u‖ ^ 2 ≤
        ‖u - uStar‖ ^ 2 - 2 * τ * ⟪g - gStar, uNext - uStar⟫ := by
    have hv1' : τ * (l1Norm uNext - l1Norm uStar + ⟪g, uNext - uStar⟫) +
        (1 / 2) * ‖uNext - u‖ ^ 2 + (1 / 2) * ‖uNext - uStar‖ ^ 2 ≤
        (1 / 2) * ‖u - uStar‖ ^ 2 := by
      have hnorm_symm1 : ‖uStar - u‖ ^ 2 = ‖u - uStar‖ ^ 2 :=
        congrArg (· ^ 2) (norm_sub_rev uStar u)
      have hnorm_symm2 : ‖uStar - uNext‖ ^ 2 = ‖uNext - uStar‖ ^ 2 :=
        congrArg (· ^ 2) (norm_sub_rev uStar uNext)
      have := hv1
      rwa [hnorm_symm1, hnorm_symm2] at this
    have hv2' : τ * (l1Norm uStar - l1Norm uNext + ⟪gStar, uStar - uNext⟫) ≤ 0 := by
      have := hv2
      linarith
    have hg_diff : ⟪g, uNext - uStar⟫ + ⟪gStar, uStar - uNext⟫ = ⟪g - gStar, uNext - uStar⟫ := by
      have hneg : uStar - uNext = -(uNext - uStar) := by module
      rw [hneg, inner_neg_right, inner_sub_left]
      ring
    have hcomb :
        (‖uNext - uStar‖ ^ 2 + ‖uNext - u‖ ^ 2) -
          (‖u - uStar‖ ^ 2 - 2 * τ * ⟪g - gStar, uNext - uStar⟫) =
        2 * ((τ * (l1Norm uNext - l1Norm uStar + ⟪g, uNext - uStar⟫) +
            (1 / 2) * ‖uNext - u‖ ^ 2 + (1 / 2) * ‖uNext - uStar‖ ^ 2 -
            (1 / 2) * ‖u - uStar‖ ^ 2) +
          (τ * (l1Norm uStar - l1Norm uNext + ⟪gStar, uStar - uNext⟫))) := by
      rw [← hg_diff]
      ring
    linarith
  have hcoc_scaled : (2 * τ / ρ) * ‖g - gStar‖ ^ 2 ≤ 2 * τ * ⟪g - gStar, u - uStar⟫ := by
    have := mul_le_mul_of_nonneg_left hcoc (by positivity : 0 ≤ 2 * τ)
    calc
      (2 * τ / ρ) * ‖g - gStar‖ ^ 2 = (2 * τ) * ((1 / ρ) * ‖g - gStar‖ ^ 2) := by ring
      _ ≤ (2 * τ) * ⟪g - gStar, u - uStar⟫ := this
      _ = 2 * τ * ⟪g - gStar, u - uStar⟫ := by ring
  have hfinal :
      (‖uNext - uStar‖ ^ 2 + (1 - τ * ρ / 2) * ‖uNext - u‖ ^ 2) - ‖u - uStar‖ ^ 2 =
        ((‖uNext - uStar‖ ^ 2 + ‖uNext - u‖ ^ 2) -
          (‖u - uStar‖ ^ 2 - 2 * τ * ⟪g - gStar, uNext - uStar⟫)) +
        (-2 * τ * ⟪g - gStar, uNext - u⟫ -
          ((2 * τ / ρ) * ‖g - gStar‖ ^ 2 + (τ * ρ / 2) * ‖uNext - u‖ ^ 2)) +
        ((2 * τ / ρ) * ‖g - gStar‖ ^ 2 - 2 * τ * ⟪g - gStar, u - uStar⟫) := by
    rw [hinner_split]
    ring
  linarith

/-- Global sequence convergence of Forward–Backward Splitting for the MCP subproblem:
assume $\beta > 0$, $\lambda > 0$, $\sigma > 0$, $0 < \alpha \le \frac{2\beta}{\lambda\sigma}$,
and let $\rho := \frac{2\beta}{\lambda\sigma} + \alpha$. If the step size satisfies
$0 < \tau < \frac{2}{\rho}$, then for every initial point $\mathbf{u}^{(0)} \in \mathbb{R}^m$,
the sequence $\{\mathbf{u}^{(k)}\}_{k \ge 0}$ generated by `fbsMcpStep` converges to a global
minimizer $\hat{\mathbf{u}}$ of `mcpSubproblemObj β lam σ α yW`. -/
theorem tendsto_fbsMcpSeq {β lam σ α τ : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 < α) (hcond : α ≤ 2 * β / (lam * σ))
    (hτ_pos : 0 < τ) (hτ_lt : τ < 2 / (2 * β / (lam * σ) + α))
    (yW u₀ : EuclideanSpace ℝ m) :
    ∃ uHat : EuclideanSpace ℝ m,
      IsMinOn (mcpSubproblemObj β lam σ α yW) Set.univ uHat ∧
      Tendsto (fbsMcpSeq β lam σ α τ yW u₀) atTop (𝓝 uHat) := by
  let ρ : ℝ := 2 * β / (lam * σ) + α
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hc_pos : 0 < 1 - τ * ρ / 2 := by
    have hmul : τ * ρ < 2 := (lt_div_iff₀ hρ).mp hτ_lt
    linarith
  obtain ⟨uStar, huStar_min⟩ := exists_isMinOn_mcpSubproblemObj hβ hlam hσ hα yW
  have huStar_fix : fbsMcpStep β lam σ α τ yW uStar = uStar :=
    (isMinOn_mcpSubproblemObj_iff_fixedPoint hα hcond hτ_pos yW uStar).mp huStar_min
  let u : ℕ → EuclideanSpace ℝ m := fbsMcpSeq β lam σ α τ yW u₀
  have hu0 : u 0 = u₀ := rfl
  have hstep_all : ∀ k : ℕ,
      ‖u (k + 1) - uStar‖ ^ 2 + (1 - τ * ρ / 2) * ‖u (k + 1) - u k‖ ^ 2 ≤
        ‖u k - uStar‖ ^ 2 := fun k ↦
    fbsMcpStep_fejer_desc hβ.le hlam hσ hα hcond hτ_pos yW (u k) uStar huStar_fix
  have hfejer_mono : Antitone (fun k : ℕ ↦ ‖u k - uStar‖ ^ 2) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := hstep_all k
    have hnonneg : 0 ≤ (1 - τ * ρ / 2) * ‖u (k + 1) - u k‖ ^ 2 := by positivity
    linarith
  let M : ℝ := ‖u₀ - uStar‖ + ‖uStar‖
  let cube : Set (m → ℝ) := Set.pi Set.univ (fun _ : m ↦ Set.Icc (-M) M)
  have hcube_mem : ∀ k : ℕ, (u k).ofLp ∈ cube := by
    intro k i _
    have hball_k : ‖u k - uStar‖ ≤ ‖u₀ - uStar‖ := by
      have hsq := hfejer_mono (Nat.zero_le k)
      dsimp only at hsq
      rw [hu0] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hcoord : |(u k) i| ≤ ‖u k‖ :=
      Real.norm_eq_abs ((u k) i) ▸ PiLp.norm_apply_le (u k) i
    have htri : ‖u k‖ ≤ M := by
      calc
        ‖u k‖ = ‖(u k - uStar) + uStar‖ := by congr 1; module
        _ ≤ ‖u k - uStar‖ + ‖uStar‖ := norm_add_le _ _
        _ ≤ ‖u₀ - uStar‖ + ‖uStar‖ := add_le_add_left hball_k _
    exact abs_le.mp (hcoord.trans htri)
  obtain ⟨aHat, _, φ, hφ_mono, hφ_coord⟩ :=
    (isCompact_univ_pi fun _ : m ↦ isCompact_Icc (a := -M) (b := M)).tendsto_subseq hcube_mem
  let uHat : EuclideanSpace ℝ m := WithLp.toLp 2 aHat
  have hφ_tendsto : Tendsto (u ∘ φ) atTop (𝓝 uHat) :=
    ((PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).tendsto aHat).comp hφ_coord
  have hdiff_tendsto : Tendsto (fun k : ℕ ↦ ‖u (k + 1) - u k‖ ^ 2) atTop (𝓝 0) := by
    have hconv_d := tendsto_atTop_ciInf hfejer_mono
      ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    have hconv_d_succ : Tendsto (fun k : ℕ ↦ ‖u (k + 1) - uStar‖ ^ 2) atTop
        (𝓝 (⨅ k, ‖u k - uStar‖ ^ 2)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hconv_d
    have hdiff_outer :
        Tendsto (fun k : ℕ ↦ ‖u k - uStar‖ ^ 2 - ‖u (k + 1) - uStar‖ ^ 2) atTop (𝓝 0) := by
      simpa using hconv_d.sub hconv_d_succ
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hdiff_outer.const_mul (1 - τ * ρ / 2)⁻¹)
    have hk := hstep_all k
    rw [le_inv_mul_iff₀ hc_pos]
    linarith
  have hstep_norm_zero : Tendsto (fun k : ℕ ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
    have hsqrt := hdiff_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hsucc_subseq : Tendsto (fun n : ℕ ↦ u (φ n + 1)) atTop (𝓝 uHat) := by
    have hsub := hstep_norm_zero.comp hφ_mono.tendsto_atTop
    have hvec : Tendsto (fun n : ℕ ↦ u (φ n + 1) - u (φ n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hsub
    have hadd : Tendsto (fun n : ℕ ↦ u (φ n) + (u (φ n + 1) - u (φ n))) atTop (𝓝 (uHat + 0)) :=
      hφ_tendsto.add hvec
    simpa only [add_sub_cancel, add_zero] using hadd
  have hcont_step := continuous_fbsMcpStep β lam σ α τ yW
  have hsucc_eq : (fun n : ℕ ↦ u (φ n + 1)) =
      fun n : ℕ ↦ fbsMcpStep β lam σ α τ yW (u (φ n)) :=
    funext fun n ↦ fbsMcpSeq_succ β lam σ α τ yW u₀ (φ n)
  have hstep_subseq : Tendsto (fun n : ℕ ↦ fbsMcpStep β lam σ α τ yW (u (φ n)))
      atTop (𝓝 (fbsMcpStep β lam σ α τ yW uHat)) :=
    (hcont_step.tendsto uHat).comp hφ_tendsto
  have huHat_fix : fbsMcpStep β lam σ α τ yW uHat = uHat :=
    tendsto_nhds_unique hstep_subseq (hsucc_eq ▸ hsucc_subseq)
  have huHat_min : IsMinOn (mcpSubproblemObj β lam σ α yW) Set.univ uHat :=
    (isMinOn_mcpSubproblemObj_iff_fixedPoint hα hcond hτ_pos yW uHat).mpr huHat_fix
  refine ⟨uHat, huHat_min, ?_⟩
  have hfejer_hat : Antitone (fun k : ℕ ↦ ‖u k - uHat‖ ^ 2) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := fbsMcpStep_fejer_desc hβ.le hlam hσ hα hcond hτ_pos yW (u k) uHat huHat_fix
    change ‖u (k + 1) - uHat‖ ^ 2 + (1 - τ * ρ / 2) * ‖u (k + 1) - u k‖ ^ 2 ≤
      ‖u k - uHat‖ ^ 2 at hk
    have hnonneg : 0 ≤ (1 - τ * ρ / 2) * ‖u (k + 1) - u k‖ ^ 2 := by positivity
    linarith
  have hconv_hat := tendsto_atTop_ciInf hfejer_hat
    ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hsub_hat_zero : Tendsto (fun n : ℕ ↦ ‖u (φ n) - uHat‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ u (φ n) - uHat) atTop (𝓝 0) := by
      simpa using hφ_tendsto.sub_const uHat
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h0).pow 2
  have hinf_eq : (⨅ k, ‖u k - uHat‖ ^ 2) = 0 :=
    tendsto_nhds_unique (hconv_hat.comp hφ_mono.tendsto_atTop) hsub_hat_zero
  rw [hinf_eq] at hconv_hat
  have hnorm_hat_zero : Tendsto (fun k : ℕ ↦ ‖u k - uHat‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hconv_hat.sqrt
  have hdiff_hat : Tendsto (fun k : ℕ ↦ u k - uHat) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_hat_zero
  simpa using hdiff_hat.add_const uHat

end FbsConvergence

end Papers.arxiv_2604_19314
