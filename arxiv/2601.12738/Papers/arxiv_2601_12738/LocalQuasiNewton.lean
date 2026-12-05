module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2601_12738.WarpedResolvent

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Strong Monotonicity and Quasi-Newton Iteration

This module formalizes the positive local convergence theory of Section 3.2 ("Local Strong
Monotonicity and Quasi-Newton's Algorithm") of `arXiv:2601.12738v1` for nonlinear operators on real
Hilbert spaces:

1. **Local strong pair monotonicity around a regular reference point**: for a $C^1$ operator
   $f : H \to H$ at $x^* \in H$ whose Fréchet derivative $f'(x^*)$ is bijective, the pair
   $(f, f'(x^*))$ is $\alpha$-strongly monotone (and $f$ is Lipschitz continuous) on an open ball
   $B(x^*, \varepsilon)$.
2. **Preimage neighborhood and quasi-Newton iteration**: the neighborhood
   $W = v^{-1}(B(v(x^*), \varepsilon_1))$ around $x^*$ together with the fixed-derivative
   quasi-Newton recurrence $x_{k+1} = x_k - h\,(f'(x^*))^{-1} f(x_k)$.
3. **Uniqueness of zeros and local linear convergence**: unconditional uniqueness of a solution
   $\tilde{x} \in W$ of $f(x) = 0$, together with neighborhood invariance and $R$-linear (and
   warped $Q$-linear) convergence of $(x_k)$ to $\tilde{x}$ under step sizes
   $h \in (0, 2 \alpha / L_f^2)$ and the centering margin
   $\|f'(x^*)(x_0 - \tilde{x})\| + \|f'(x^*)(\tilde{x} - x^*)\| < \varepsilon_1$ (in particular
   when $\tilde{x}, x_0 \in v^{-1}(B(v(x^*), \varepsilon_1 / 3))$ at $h = \alpha / L_f^2$), as well
   as the end-to-end $C^1$ local linear convergence theorem composing the derivative-based ball
   construction directly with the quasi-Newton iteration.

Sharpness counterexamples on $\mathbb{R}$ and $\mathbb{R}^2$ showing the necessity of both the
step-size upper bound and the centering margin are proved in
`Papers.arxiv_2601_12738.QuasiNewtonSharpness`.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- Single-valued local strong pair monotonicity: `isStronglyMonotonePairOn_ofFun_iff`,
  `exists_isStronglyMonotonePairOn_and_lipschitzOnWith_ball_of_contDiffAt`,
  `exists_isStronglyMonotonePairOn_ball_of_contDiffAt`.
- Preimage neighborhood and quasi-Newton recurrence: `quasiNewtonNeighborhood`,
  `quasiNewtonNeighborhood_def`, `mem_quasiNewtonNeighborhood_iff`,
  `exists_quasiNewtonNeighborhood_subset_ball`, `quasiNewtonSeq`, `quasiNewtonSeq_def`,
  `quasiNewtonSeq_zero`, `quasiNewtonSeq_succ`, `dfStar_quasiNewtonSeq_succ`.
- Local uniqueness and linear convergence: `quasiNewton_unique_zero_in_neighborhood`,
  `quasiNewtonSeq_mem_and_linear_convergence`,
  `quasiNewtonSeq_linear_convergence_of_inner_third`,
  `exists_quasiNewton_linear_convergence_of_contDiffAt`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 3.2,
lines 619–803):
- Local strong monotonicity of $(f, f'(x^*))$ (`\label{locs}`, lines 632–667 and
  736–741): `exists_isStronglyMonotonePairOn_ball_of_contDiffAt`,
  `exists_isStronglyMonotonePairOn_and_lipschitzOnWith_ball_of_contDiffAt` (proved via the convex
  mean-value remainder estimate for $z \mapsto f(z) - f'(x^*) z$ on arbitrary real Hilbert spaces).
- Preimage neighborhood $W$ and quasi-Newton algorithm (`\label{quan}`, lines 742–752):
  `quasiNewtonNeighborhood`, `exists_quasiNewtonNeighborhood_subset_ball`, `quasiNewtonSeq`,
  `dfStar_quasiNewtonSeq_succ`.
- Uniqueness and local linear convergence (`\label{thm310}`, lines 754–802):
  `quasiNewton_unique_zero_in_neighborhood`, `quasiNewtonSeq_mem_and_linear_convergence`,
  `quasiNewtonSeq_linear_convergence_of_inner_third`,
  `exists_quasiNewton_linear_convergence_of_contDiffAt`.

## Formalization Notes

- **Step-size and centering hypotheses in `\label{thm310}` (lines 748–802)**: Uniqueness of the
  zero $\tilde{x}$ in $W$ holds unconditionally (`quasiNewton_unique_zero_in_neighborhood`). For
  linear convergence of the quasi-Newton sequence (`\label{quan}`, equation (6)), two conditions
  used implicitly in the proof are needed in the theorem statement:
  1. Equation (6) allows arbitrary $h > 0$ (whereas line 782 specializes to
     $h = \alpha / L_f^2$); without an upper bound $h < 2 \alpha / L_f^2$, even for
     $f = \mathrm{id}$ on $\mathbb{R}$ at $h = 2$ the iterates stay in $W$ and oscillate without
     converging (`quasiNewton_oversize_step_counterexample` in `QuasiNewtonSharpness.lean`).
  2. Line 801 infers $x_{k+1} \in W = v^{-1}(B(v(x^*), \varepsilon_1))$ from contraction of
     $\|v(x_{k+1}) - v(\tilde{x})\|$. When $\tilde{x} \ne x^*$, contraction centered at
     $v(\tilde{x})$ need not preserve a ball centered at $v(x^*)$ even at $h = \alpha / L_f^2$
     (`quasiNewton_exit_neighborhood_counterexample` in `QuasiNewtonSharpness.lean`). Adding the
     sharp triangle-inequality margin
     $\|v(x_0) - v(\tilde{x})\| + \|v(\tilde{x}) - v(x^*)\| < \varepsilon_1$ (satisfied in
     particular whenever $\tilde{x}, x_0 \in v^{-1}(B(v(x^*), \varepsilon_1 / 3))$) ensures
     neighborhood invariance and linear convergence (`quasiNewtonSeq_mem_and_linear_convergence`,
     `quasiNewtonSeq_linear_convergence_of_inner_third`,
     `exists_quasiNewton_linear_convergence_of_contDiffAt`).
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Local Strong Monotonicity Around a Regular Point -/

section LocalStrongMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of `IsStronglyMonotonePairOn` on single-valued lifts `(ofFun f₁, ofFun f₂)`.
-/
theorem isStronglyMonotonePairOn_ofFun_iff {α : ℝ} {f₁ f₂ : H → H} {U : Set H} :
    IsStronglyMonotonePairOn α (ofFun f₁) (ofFun f₂) U ↔
      0 < α ∧ ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → α * ‖x - y‖ ^ 2 ≤ ⟪f₁ x - f₁ y, f₂ x - f₂ y⟫_ℝ := by
  simp only [isStronglyMonotonePairOn_iff, mem_ofFun_iff]
  refine and_congr_right' ⟨fun h x hx y hy ↦ h hx hy rfl rfl rfl rfl,
    fun h x hx y hy _ _ _ _ hx₁ hy₁ hx₂ hy₂ ↦ ?_⟩
  subst hx₁ hy₁ hx₂ hy₂
  exact h hx hy

section Complete

variable [CompleteSpace H]

/-- If $f : H \to H$ on a real Hilbert space $H$ is $C^1$ at $x^*$ and its Fréchet derivative
$f'(x^*)$ is bijective, then there exist $\varepsilon > 0$, $\alpha > 0$, and $L_f > 0$ such that
$(f, f'(x^*))$ is an $\alpha$-strongly monotone pair on $B(x^*, \varepsilon)$ and $f$ is
$L_f$-Lipschitz on $B(x^*, \varepsilon)$. -/
theorem exists_isStronglyMonotonePairOn_and_lipschitzOnWith_ball_of_contDiffAt
    {f : H → H} {xStar : H} (hf : ContDiffAt ℝ 1 f xStar)
    (hbij : Function.Bijective (fderiv ℝ f xStar)) :
    ∃ ε > 0, ∃ α > 0, ∃ Lf : ℝ≥0, 0 < (Lf : ℝ) ∧
      IsStronglyMonotonePairOn α (ofFun f) (ofFun (fderiv ℝ f xStar)) (Metric.ball xStar ε) ∧
      LipschitzOnWith Lf f (Metric.ball xStar ε) := by
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, ?_, ?_⟩
    · rw [isStronglyMonotonePairOn_ofFun_iff]
      refine ⟨zero_lt_one, fun x _ y _ ↦ ?_⟩
      rw [Subsingleton.elim x y, sub_self, sub_self, norm_zero, inner_zero_left]
      norm_num
    · rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      rw [Subsingleton.elim x y, dist_self, dist_self, mul_zero]
  · set φ : H →L[ℝ] H := fderiv ℝ f xStar
    let e : H ≃L[ℝ] H :=
      ContinuousLinearEquiv.ofBijective φ (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2)
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
    have hφ_pos : 0 < ‖φ‖ := by
      have hφu : φ u₀ ≠ 0 := fun h0 ↦ hu₀ (hbij.1 (h0.trans φ.map_zero.symm))
      have hle := φ.le_opNorm u₀
      have hpos : 0 < ‖φ u₀‖ := norm_pos_iff.mpr hφu
      exact pos_of_mul_pos_left (hpos.trans_le hle) (norm_nonneg u₀)
    have hesymm_pos : 0 < ‖(e.symm : H →L[ℝ] H)‖ := by
      have heu : e.symm u₀ ≠ 0 := fun h0 ↦
        hu₀ (by simpa using congrArg e h0)
      have hle := (e.symm : H →L[ℝ] H).le_opNorm u₀
      have hpos : 0 < ‖e.symm u₀‖ := norm_pos_iff.mpr heu
      exact pos_of_mul_pos_left (hpos.trans_le hle) (norm_nonneg u₀)
    set c : ℝ := ‖(e.symm : H →L[ℝ] H)‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hesymm_pos
    have hc_le : ∀ w : H, c * ‖w‖ ≤ ‖φ w‖ := fun w ↦ by
      have hw : ‖w‖ ≤ ‖(e.symm : H →L[ℝ] H)‖ * ‖φ w‖ := by
        simpa [e] using (e.symm : H →L[ℝ] H).le_opNorm (φ w)
      rwa [inv_mul_le_iff₀ hesymm_pos]
    set δ : ℝ := c ^ 2 / (2 * ‖φ‖)
    have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hc_pos) (mul_pos zero_lt_two hφ_pos)
    have hev_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ f z :=
      (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
    have hev_cont : ∀ᶠ z in 𝓝 xStar, ‖fderiv ℝ f z - φ‖ ≤ δ := by
      have hca : ContinuousAt (fderiv ℝ f) xStar := hf.continuousAt_fderiv one_ne_zero
      filter_upwards [Metric.tendsto_nhds.mp hca δ hδ_pos] with z hz
      rw [dist_eq_norm] at hz
      exact hz.le
    obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev_diff.and hev_cont)
    set L : ℝ := ‖φ‖ + δ
    have hL_pos : 0 < L := add_pos hφ_pos hδ_pos
    let Lf : ℝ≥0 := ⟨L, hL_pos.le⟩
    refine ⟨ε, hε_pos, c ^ 2 / 2, half_pos (sq_pos_of_pos hc_pos), Lf, hL_pos, ?_, ?_⟩
    · rw [isStronglyMonotonePairOn_ofFun_iff]
      refine ⟨half_pos (sq_pos_of_pos hc_pos), fun x hx y hy ↦ ?_⟩
      have hrem : ‖f x - f y - φ (x - y)‖ ≤ δ * ‖x - y‖ :=
        (convex_ball xStar ε).norm_image_sub_le_of_norm_fderiv_le'
          (fun z hz ↦ (hball z hz).1) (fun z hz ↦ (hball z hz).2) hy hx
      set r : H := f x - f y - φ (x - y)
      set w : H := x - y
      have hfx : f x - f y = φ w + r := by simp [r, w]
      have hφx : φ x - φ y = φ w := (map_sub φ x y).symm
      have hcs : -⟪r, φ w⟫_ℝ ≤ (c ^ 2 / 2) * ‖w‖ ^ 2 := by
        have h1 : -⟪r, φ w⟫_ℝ ≤ ‖r‖ * ‖φ w‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm r (φ w))
        have h2 : ‖r‖ * ‖φ w‖ ≤ (δ * ‖w‖) * (‖φ‖ * ‖w‖) :=
          mul_le_mul hrem (φ.le_opNorm w) (norm_nonneg _) (mul_nonneg hδ_pos.le (norm_nonneg _))
        have h3 : (δ * ‖w‖) * (‖φ‖ * ‖w‖) = (c ^ 2 / 2) * ‖w‖ ^ 2 := by
          have hφ_ne : ‖φ‖ ≠ 0 := hφ_pos.ne'
          simp only [δ]
          field_simp
        exact h1.trans (h2.trans_eq h3)
      have hlow : c ^ 2 * ‖w‖ ^ 2 ≤ ‖φ w‖ ^ 2 := by
        have hmul := pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg w)) (hc_le w) 2
        rwa [mul_pow] at hmul
      rw [hfx, hφx, inner_add_left, real_inner_self_eq_norm_sq]
      linarith
    · refine (convex_ball xStar ε).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z hz ↦ (hball z hz).1) (fun z hz ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      calc ‖fderiv ℝ f z‖ = ‖(fderiv ℝ f z - φ) + φ‖ := by rw [sub_add_cancel]
        _ ≤ ‖fderiv ℝ f z - φ‖ + ‖φ‖ := norm_add_le _ _
        _ ≤ δ + ‖φ‖ := add_le_add_left (hball z hz).2 _
        _ = L := add_comm _ _

/-- If $f : H \to H$ on a real Hilbert space $H$ is $C^1$ at $x^*$ and its Fréchet derivative
$f'(x^*)$ is bijective, then there exist $\varepsilon > 0$ and $\alpha > 0$ such that the pair
$(f, f'(x^*))$ is $\alpha$-strongly monotone on $B(x^*, \varepsilon)$. -/
theorem exists_isStronglyMonotonePairOn_ball_of_contDiffAt
    {f : H → H} {xStar : H} (hf : ContDiffAt ℝ 1 f xStar)
    (hbij : Function.Bijective (fderiv ℝ f xStar)) :
    ∃ ε > 0, ∃ α > 0,
      IsStronglyMonotonePairOn α (ofFun f) (ofFun (fderiv ℝ f xStar)) (Metric.ball xStar ε) := by
  obtain ⟨ε, hε, α, hα, _, -, hstrong, -⟩ :=
    exists_isStronglyMonotonePairOn_and_lipschitzOnWith_ball_of_contDiffAt hf hbij
  exact ⟨ε, hε, α, hα, hstrong⟩

end Complete

end LocalStrongMonotonicity

/-! ### Preimage Neighborhood and Quasi-Newton Iteration -/

section QuasiNewtonIteration

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H]

/-- The preimage neighborhood $W = v^{-1}(B(v(x^*), \varepsilon_1)) =
\{x \in H \mid \|v(x) - v(x^*)\| < \varepsilon_1\}$ associated with an auxiliary map $v : H \to H$
around a reference point $x^* \in H$. -/
def quasiNewtonNeighborhood (v : H → H) (xStar : H) (ε₁ : ℝ) : Set H :=
  v ⁻¹' Metric.ball (v xStar) ε₁

/-- Definitional unfolding of `quasiNewtonNeighborhood`. -/
theorem quasiNewtonNeighborhood_def (v : H → H) (xStar : H) (ε₁ : ℝ) :
    quasiNewtonNeighborhood v xStar ε₁ = v ⁻¹' Metric.ball (v xStar) ε₁ :=
  rfl

@[simp, grind =]
theorem mem_quasiNewtonNeighborhood_iff {v : H → H} {xStar : H} {ε₁ : ℝ} {x : H} :
    x ∈ quasiNewtonNeighborhood v xStar ε₁ ↔ ‖v x - v xStar‖ < ε₁ := by
  simp [quasiNewtonNeighborhood_def, dist_eq_norm]

end Seminormed

section Normed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For every continuous linear equivalence `dfStar : H ≃L[ℝ] H`, reference point $x^* \in H$, and
radius $\varepsilon > 0$, there exists $\varepsilon_1 > 0$ such that
`quasiNewtonNeighborhood dfStar xStar ε₁` is a neighborhood of $x^*$ contained in
$B(x^*, \varepsilon)$. -/
theorem exists_quasiNewtonNeighborhood_subset_ball (dfStar : H ≃L[ℝ] H) (xStar : H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ε₁ > 0,
      quasiNewtonNeighborhood dfStar xStar ε₁ ⊆ Metric.ball xStar ε ∧
        quasiNewtonNeighborhood dfStar xStar ε₁ ∈ 𝓝 xStar := by
  set K : ℝ := max ‖(dfStar.symm : H →L[ℝ] H)‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / K, div_pos hε hK_pos, fun x hx ↦ ?_, ?_⟩
  · rw [mem_quasiNewtonNeighborhood_iff] at hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x - xStar = dfStar.symm (dfStar x - dfStar xStar) := by
      rw [map_sub, dfStar.symm_apply_apply, dfStar.symm_apply_apply]
    calc ‖x - xStar‖ = ‖dfStar.symm (dfStar x - dfStar xStar)‖ := by rw [hsub]
      _ ≤ ‖(dfStar.symm : H →L[ℝ] H)‖ * ‖dfStar x - dfStar xStar‖ :=
          (dfStar.symm : H →L[ℝ] H).le_opNorm _
      _ ≤ K * ‖dfStar x - dfStar xStar‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  · exact (Metric.isOpen_ball.preimage dfStar.continuous).mem_nhds
      (by simp [div_pos hε hK_pos])

/-- Fixed-derivative quasi-Newton iteration sequence on $H$ defined by $x_0$ at $0$ and
$x_{k+1} = x_k - h\,(f'(x^*))^{-1} f(x_k)$ for $k \in \mathbb{N}$. -/
def quasiNewtonSeq (f : H → H) (dfStar : H ≃L[ℝ] H) (h : ℝ) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun _ x ↦ x - h • dfStar.symm (f x)

/-- Definitional unfolding of `quasiNewtonSeq`. -/
theorem quasiNewtonSeq_def (f : H → H) (dfStar : H ≃L[ℝ] H) (h : ℝ) (x₀ : H) :
    quasiNewtonSeq f dfStar h x₀ = Nat.rec x₀ fun _ x ↦ x - h • dfStar.symm (f x) :=
  rfl

@[simp, grind =]
theorem quasiNewtonSeq_zero (f : H → H) (dfStar : H ≃L[ℝ] H) (h : ℝ) (x₀ : H) :
    quasiNewtonSeq f dfStar h x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem quasiNewtonSeq_succ (f : H → H) (dfStar : H ≃L[ℝ] H) (h : ℝ) (x₀ : H) (k : ℕ) :
    quasiNewtonSeq f dfStar h x₀ (k + 1) =
      quasiNewtonSeq f dfStar h x₀ k - h • dfStar.symm (f (quasiNewtonSeq f dfStar h x₀ k)) :=
  rfl

/-- Applying `dfStar` to a quasi-Newton step yields the transformed forward iteration
$v(x_{k+1}) = v(x_k) - h f(x_k)$. -/
theorem dfStar_quasiNewtonSeq_succ (f : H → H) (dfStar : H ≃L[ℝ] H) (h : ℝ) (x₀ : H) (k : ℕ) :
    dfStar (quasiNewtonSeq f dfStar h x₀ (k + 1)) =
      dfStar (quasiNewtonSeq f dfStar h x₀ k) - h • f (quasiNewtonSeq f dfStar h x₀ k) := by
  simp [map_sub, map_smul]

end Normed

end QuasiNewtonIteration

/-! ### Uniqueness of Zeros and Local Linear Convergence -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $(f, v)$ is $\alpha$-strongly monotone on $B(x^*, \varepsilon)$ and
$W = v^{-1}(B(v(x^*), \varepsilon_1)) \subseteq B(x^*, \varepsilon)$, then any solution
$\tilde{x} \in W$ of $f(x) = 0$ is the unique zero of $f$ in $W$. -/
theorem quasiNewton_unique_zero_in_neighborhood
    {f v : H → H} {xStar xTilde : H} {α ε ε₁ : ℝ}
    (hstrong : IsStronglyMonotonePairOn α (ofFun f) (ofFun v) (Metric.ball xStar ε))
    (hW : quasiNewtonNeighborhood v xStar ε₁ ⊆ Metric.ball xStar ε)
    (hxTilde : xTilde ∈ quasiNewtonNeighborhood v xStar ε₁)
    (hfz : f xTilde = 0) :
    ∀ x ∈ quasiNewtonNeighborhood v xStar ε₁, f x = 0 → x = xTilde := by
  intro x hx hfx
  exact (hstrong.mono hW).eq_of_mem_zeroSet hx hxTilde
    (mem_zeroSet_iff.mpr (mem_ofFun_iff.mpr hfx.symm))
    (mem_zeroSet_iff.mpr (mem_ofFun_iff.mpr hfz.symm))
    ⟨v x, mem_ofFun_iff.mpr rfl⟩ ⟨v xTilde, mem_ofFun_iff.mpr rfl⟩

/-- Local uniqueness, neighborhood invariance, and linear convergence of the quasi-Newton iteration
under $\alpha$-strong pair monotonicity of $(f, \mathrm{dfStar})$ and $L_f$-Lipschitz continuity of
$f$ on $B(x^*, \varepsilon)$, step size $h \in (0, 2 \alpha / L_f^2)$, and centering margin
$\|\mathrm{dfStar}(x_0) - \mathrm{dfStar}(\tilde{x})\| +
\|\mathrm{dfStar}(\tilde{x}) - \mathrm{dfStar}(x^*)\| < \varepsilon_1$. -/
theorem quasiNewtonSeq_mem_and_linear_convergence
    {f : H → H} {dfStar : H ≃L[ℝ] H} {xStar xTilde x₀ : H} {α ε ε₁ h : ℝ} {Lf : ℝ≥0}
    (hstrong : IsStronglyMonotonePairOn α (ofFun f) (ofFun dfStar) (Metric.ball xStar ε))
    (hlip : LipschitzOnWith Lf f (Metric.ball xStar ε))
    (hLf : 0 < (Lf : ℝ))
    (hW : quasiNewtonNeighborhood dfStar xStar ε₁ ⊆ Metric.ball xStar ε)
    (hxTilde : xTilde ∈ quasiNewtonNeighborhood dfStar xStar ε₁)
    (hfz : f xTilde = 0)
    (hx₀ : x₀ ∈ quasiNewtonNeighborhood dfStar xStar ε₁)
    (hh : h ∈ Set.Ioo 0 (2 * α / (Lf : ℝ) ^ 2))
    (hmargin : ‖dfStar x₀ - dfStar xTilde‖ + ‖dfStar xTilde - dfStar xStar‖ < ε₁) :
    (∀ x ∈ quasiNewtonNeighborhood dfStar xStar ε₁, f x = 0 → x = xTilde) ∧
      (∀ k, quasiNewtonSeq f dfStar h x₀ k ∈ quasiNewtonNeighborhood dfStar xStar ε₁) ∧
      Tendsto (quasiNewtonSeq f dfStar h x₀) atTop (𝓝 xTilde) ∧
      ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ k, ‖quasiNewtonSeq f dfStar h x₀ k - xTilde‖ ≤ C * ρ ^ k := by
  have huniq := quasiNewton_unique_zero_in_neighborhood hstrong hW hxTilde hfz
  have hh_pos : 0 < h := hh.1
  have hLf_sq : 0 < (Lf : ℝ) ^ 2 := sq_pos_of_pos hLf
  have h2α_pos : 0 < 2 * α - h * (Lf : ℝ) ^ 2 := by
    have hlt : h * (Lf : ℝ) ^ 2 < 2 * α := (lt_div_iff₀ hLf_sq).mp hh.2
    linarith
  set μ : ℝ := h * (2 * α - h * (Lf : ℝ) ^ 2)
  have hμ_pos : 0 < μ := mul_pos hh_pos h2α_pos
  set M : ℝ := max ‖(dfStar : H →L[ℝ] H)‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_sq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hdf_le : ∀ u z : H, ‖dfStar u - dfStar z‖ ^ 2 ≤ M ^ 2 * ‖u - z‖ ^ 2 := fun u z ↦ by
    have h1 : ‖dfStar u - dfStar z‖ ≤ M * ‖u - z‖ := by
      calc ‖dfStar u - dfStar z‖ = ‖(dfStar : H →L[ℝ] H) (u - z)‖ := by rw [← dfStar.map_sub]; rfl
        _ ≤ ‖(dfStar : H →L[ℝ] H)‖ * ‖u - z‖ := (dfStar : H →L[ℝ] H).le_opNorm _
        _ ≤ M * ‖u - z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  set q : ℝ := max 0 (1 - μ / M ^ 2)
  have hq_nonneg : 0 ≤ q := le_max_left _ _
  have hq_lt_one : q < 1 := by
    refine max_lt zero_lt_one ?_
    have hdiv_pos : 0 < μ / M ^ 2 := div_pos hμ_pos hM_sq_pos
    linarith
  set ρ : ℝ := max (Real.sqrt q) (1 / 2)
  have hρ_pos : 0 < ρ := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    exact hhalf.trans_le (le_max_right _ _)
  have hρ_lt_one : ρ < 1 := by
    refine max_lt ?_ (by norm_num)
    calc Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_nonneg hq_lt_one
      _ = 1 := Real.sqrt_one
  have hq_le_ρ_sq : q ≤ ρ ^ 2 := by
    calc q = Real.sqrt q ^ 2 := (Real.sq_sqrt hq_nonneg).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg q) (le_max_left _ _) 2
  set seq := quasiNewtonSeq f dfStar h x₀
  have hstep : ∀ k, seq k ∈ quasiNewtonNeighborhood dfStar xStar ε₁ →
      ‖dfStar (seq (k + 1)) - dfStar xTilde‖ ≤ ρ * ‖dfStar (seq k) - dfStar xTilde‖ := by
    intro k hxk
    have hxk_ball : seq k ∈ Metric.ball xStar ε := hW hxk
    have hxT_ball : xTilde ∈ Metric.ball xStar ε := hW hxTilde
    have hy_succ : dfStar (seq (k + 1)) - dfStar xTilde =
        (dfStar (seq k) - dfStar xTilde) - h • (f (seq k) - f xTilde) := by
      rw [dfStar_quasiNewtonSeq_succ, hfz, sub_zero]
      abel
    have hinner : α * ‖seq k - xTilde‖ ^ 2 ≤
        ⟪f (seq k) - f xTilde, dfStar (seq k) - dfStar xTilde⟫_ℝ :=
      hstrong.le_inner hxk_ball hxT_ball (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
        (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    have hfl : ‖f (seq k) - f xTilde‖ ^ 2 ≤ (Lf : ℝ) ^ 2 * ‖seq k - xTilde‖ ^ 2 := by
      have hd : ‖f (seq k) - f xTilde‖ ≤ (Lf : ℝ) * ‖seq k - xTilde‖ := by
        simpa only [dist_eq_norm] using hlip.dist_le_mul (seq k) hxk_ball xTilde hxT_ball
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
      rwa [mul_pow] at hsq
    have hexp : ‖dfStar (seq (k + 1)) - dfStar xTilde‖ ^ 2 ≤
        ‖dfStar (seq k) - dfStar xTilde‖ ^ 2 - μ * ‖seq k - xTilde‖ ^ 2 := by
      rw [hy_succ, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg hh_pos.le, mul_pow]
      have h1 : 2 * h * (α * ‖seq k - xTilde‖ ^ 2) ≤
          2 * (h * ⟪f (seq k) - f xTilde, dfStar (seq k) - dfStar xTilde⟫_ℝ) := by
        nlinarith
      have h2 : h ^ 2 * ‖f (seq k) - f xTilde‖ ^ 2 ≤
          h ^ 2 * ((Lf : ℝ) ^ 2 * ‖seq k - xTilde‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hfl (sq_nonneg h)
      have hμ_eq : μ * ‖seq k - xTilde‖ ^ 2 =
          2 * h * (α * ‖seq k - xTilde‖ ^ 2) - h ^ 2 * ((Lf : ℝ) ^ 2 * ‖seq k - xTilde‖ ^ 2) := by
        simp only [μ]
        ring
      linarith
    have hlow_y : (μ / M ^ 2) * ‖dfStar (seq k) - dfStar xTilde‖ ^ 2 ≤
        μ * ‖seq k - xTilde‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_sq_pos]
      calc μ * ‖dfStar (seq k) - dfStar xTilde‖ ^ 2
          ≤ μ * (M ^ 2 * ‖seq k - xTilde‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hdf_le (seq k) xTilde) hμ_pos.le
        _ = μ * ‖seq k - xTilde‖ ^ 2 * M ^ 2 := by ring
    have hsq_le : ‖dfStar (seq (k + 1)) - dfStar xTilde‖ ^ 2 ≤
        (ρ * ‖dfStar (seq k) - dfStar xTilde‖) ^ 2 := by
      calc ‖dfStar (seq (k + 1)) - dfStar xTilde‖ ^ 2
          ≤ (1 - μ / M ^ 2) * ‖dfStar (seq k) - dfStar xTilde‖ ^ 2 := by linarith
        _ ≤ q * ‖dfStar (seq k) - dfStar xTilde‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
        _ ≤ ρ ^ 2 * ‖dfStar (seq k) - dfStar xTilde‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hq_le_ρ_sq (sq_nonneg _)
        _ = (ρ * ‖dfStar (seq k) - dfStar xTilde‖) ^ 2 := (mul_pow _ _ 2).symm
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ_pos.le (norm_nonneg _))).mp hsq_le
  have hind : ∀ k, seq k ∈ quasiNewtonNeighborhood dfStar xStar ε₁ ∧
      ‖dfStar (seq k) - dfStar xTilde‖ ≤ ρ ^ k * ‖dfStar x₀ - dfStar xTilde‖ := by
    intro k
    induction k with
    | zero =>
      exact ⟨hx₀, by simp [seq]⟩
    | succ k ih =>
      have hcontr : ‖dfStar (seq (k + 1)) - dfStar xTilde‖ ≤
          ρ ^ (k + 1) * ‖dfStar x₀ - dfStar xTilde‖ := by
        calc ‖dfStar (seq (k + 1)) - dfStar xTilde‖
            ≤ ρ * ‖dfStar (seq k) - dfStar xTilde‖ := hstep k ih.1
          _ ≤ ρ * (ρ ^ k * ‖dfStar x₀ - dfStar xTilde‖) :=
              mul_le_mul_of_nonneg_left ih.2 hρ_pos.le
          _ = ρ ^ (k + 1) * ‖dfStar x₀ - dfStar xTilde‖ := by rw [pow_succ', mul_assoc]
      refine ⟨?_, hcontr⟩
      rw [mem_quasiNewtonNeighborhood_iff]
      have hpow_le : ρ ^ (k + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
      have hle_init : ‖dfStar (seq (k + 1)) - dfStar xTilde‖ ≤ ‖dfStar x₀ - dfStar xTilde‖ := by
        calc ‖dfStar (seq (k + 1)) - dfStar xTilde‖
            ≤ ρ ^ (k + 1) * ‖dfStar x₀ - dfStar xTilde‖ := hcontr
          _ ≤ 1 * ‖dfStar x₀ - dfStar xTilde‖ :=
              mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
          _ = ‖dfStar x₀ - dfStar xTilde‖ := one_mul _
      have htri : ‖dfStar (seq (k + 1)) - dfStar xStar‖ ≤
          ‖dfStar (seq (k + 1)) - dfStar xTilde‖ + ‖dfStar xTilde - dfStar xStar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  set C : ℝ := ‖(dfStar.symm : H →L[ℝ] H)‖ * ‖dfStar x₀ - dfStar xTilde‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrate : ∀ k, ‖seq k - xTilde‖ ≤ C * ρ ^ k := fun k ↦ by
    have hsub : seq k - xTilde = dfStar.symm (dfStar (seq k) - dfStar xTilde) := by
      rw [map_sub, dfStar.symm_apply_apply, dfStar.symm_apply_apply]
    calc ‖seq k - xTilde‖ = ‖dfStar.symm (dfStar (seq k) - dfStar xTilde)‖ := by rw [hsub]
      _ ≤ ‖(dfStar.symm : H →L[ℝ] H)‖ * ‖dfStar (seq k) - dfStar xTilde‖ :=
          (dfStar.symm : H →L[ℝ] H).le_opNorm _
      _ ≤ ‖(dfStar.symm : H →L[ℝ] H)‖ * (ρ ^ k * ‖dfStar x₀ - dfStar xTilde‖) :=
          mul_le_mul_of_nonneg_left (hind k).2 (norm_nonneg _)
      _ = C * ρ ^ k := by simp only [C]; ring
  have htend : Tendsto seq atTop (𝓝 xTilde) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow0 : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt_one).const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hrate hpow0
  exact ⟨huniq, fun k ↦ (hind k).1, htend, C, hC_nonneg, ρ, ⟨hρ_pos, hρ_lt_one⟩, hrate⟩

/-- Specialization of `quasiNewtonSeq_mem_and_linear_convergence` to the step size
$h = \alpha / L_f^2$ when both $\tilde{x}$ and $x_0$ lie in the inner preimage neighborhood
$\{x \mid \|\mathrm{dfStar}(x) - \mathrm{dfStar}(x^*)\| < \varepsilon_1 / 3\}$. -/
theorem quasiNewtonSeq_linear_convergence_of_inner_third
    {f : H → H} {dfStar : H ≃L[ℝ] H} {xStar xTilde x₀ : H} {α ε ε₁ : ℝ} {Lf : ℝ≥0}
    (hstrong : IsStronglyMonotonePairOn α (ofFun f) (ofFun dfStar) (Metric.ball xStar ε))
    (hlip : LipschitzOnWith Lf f (Metric.ball xStar ε))
    (hLf : 0 < (Lf : ℝ))
    (hW : quasiNewtonNeighborhood dfStar xStar ε₁ ⊆ Metric.ball xStar ε)
    (hxTilde : xTilde ∈ quasiNewtonNeighborhood dfStar xStar (ε₁ / 3))
    (hfz : f xTilde = 0)
    (hx₀ : x₀ ∈ quasiNewtonNeighborhood dfStar xStar (ε₁ / 3)) :
    (∀ x ∈ quasiNewtonNeighborhood dfStar xStar ε₁, f x = 0 → x = xTilde) ∧
      (∀ k, quasiNewtonSeq f dfStar (α / (Lf : ℝ) ^ 2) x₀ k ∈
        quasiNewtonNeighborhood dfStar xStar ε₁) ∧
      Tendsto (quasiNewtonSeq f dfStar (α / (Lf : ℝ) ^ 2) x₀) atTop (𝓝 xTilde) ∧
      ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ k, ‖quasiNewtonSeq f dfStar (α / (Lf : ℝ) ^ 2) x₀ k - xTilde‖ ≤ C * ρ ^ k := by
  rw [mem_quasiNewtonNeighborhood_iff] at hxTilde hx₀
  have hε₁_pos : 0 < ε₁ := by linarith [norm_nonneg (dfStar xTilde - dfStar xStar)]
  have hxTilde_W : xTilde ∈ quasiNewtonNeighborhood dfStar xStar ε₁ := by
    rw [mem_quasiNewtonNeighborhood_iff]
    linarith
  have hx₀_W : x₀ ∈ quasiNewtonNeighborhood dfStar xStar ε₁ := by
    rw [mem_quasiNewtonNeighborhood_iff]
    linarith
  have hh_mem : α / (Lf : ℝ) ^ 2 ∈ Set.Ioo 0 (2 * α / (Lf : ℝ) ^ 2) := by
    have hα_pos : 0 < α := hstrong.pos
    have hLf_sq : 0 < (Lf : ℝ) ^ 2 := sq_pos_of_pos hLf
    exact ⟨div_pos hα_pos hLf_sq,
      (div_lt_div_iff_of_pos_right hLf_sq).mpr (by linarith)⟩
  have hmargin : ‖dfStar x₀ - dfStar xTilde‖ + ‖dfStar xTilde - dfStar xStar‖ < ε₁ := by
    have htri : ‖dfStar x₀ - dfStar xTilde‖ ≤
        ‖dfStar x₀ - dfStar xStar‖ + ‖dfStar xStar - dfStar xTilde‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (dfStar xStar) (dfStar xTilde)] at htri
    linarith
  exact quasiNewtonSeq_mem_and_linear_convergence hstrong hlip hLf hW hxTilde_W hfz hx₀_W
    hh_mem hmargin

/-- End-to-end $C^1$ local linear convergence of the fixed-derivative quasi-Newton method on a real
Hilbert space: if $f : H \to H$ is $C^1$ at $x^*$ with invertible Fréchet derivative
$\mathrm{dfStar} : H \simeq_L H$, then there exist $\varepsilon, \alpha, \varepsilon_1 > 0$ and a
Lipschitz constant $L_f > 0$ on $B(x^*, \varepsilon)$ such that
$W = \mathrm{dfStar}^{-1}(B(\mathrm{dfStar}(x^*), \varepsilon_1)) \subseteq B(x^*, \varepsilon)$ is
a neighborhood of $x^*$, any zero $\tilde{x} \in W$ is unique in $W$, and for every $x_0 \in W$ and
$h \in (0, 2 \alpha / L_f^2)$ satisfying the centering margin, `quasiNewtonSeq f dfStar h x₀`
remains in $W$ and converges linearly to $\tilde{x}$. -/
theorem exists_quasiNewton_linear_convergence_of_contDiffAt [CompleteSpace H]
    {f : H → H} {xStar : H} {dfStar : H ≃L[ℝ] H} (hf : ContDiffAt ℝ 1 f xStar)
    (hdf : HasFDerivAt f (dfStar : H →L[ℝ] H) xStar) :
    ∃ ε > 0, ∃ α > 0, ∃ Lf : ℝ≥0, 0 < (Lf : ℝ) ∧ ∃ ε₁ > 0,
      IsStronglyMonotonePairOn α (ofFun f) (ofFun dfStar) (Metric.ball xStar ε) ∧
      quasiNewtonNeighborhood dfStar xStar ε₁ ⊆ Metric.ball xStar ε ∧
      quasiNewtonNeighborhood dfStar xStar ε₁ ∈ 𝓝 xStar ∧
      ∀ ⦃xTilde : H⦄, xTilde ∈ quasiNewtonNeighborhood dfStar xStar ε₁ → f xTilde = 0 →
        (∀ x ∈ quasiNewtonNeighborhood dfStar xStar ε₁, f x = 0 → x = xTilde) ∧
        ∀ ⦃x₀ : H⦄, x₀ ∈ quasiNewtonNeighborhood dfStar xStar ε₁ →
        ∀ ⦃h : ℝ⦄, h ∈ Set.Ioo 0 (2 * α / (Lf : ℝ) ^ 2) →
          ‖dfStar x₀ - dfStar xTilde‖ + ‖dfStar xTilde - dfStar xStar‖ < ε₁ →
          (∀ k, quasiNewtonSeq f dfStar h x₀ k ∈ quasiNewtonNeighborhood dfStar xStar ε₁) ∧
            Tendsto (quasiNewtonSeq f dfStar h x₀) atTop (𝓝 xTilde) ∧
            ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
              ∀ k, ‖quasiNewtonSeq f dfStar h x₀ k - xTilde‖ ≤ C * ρ ^ k := by
  have hfd_eq : fderiv ℝ f xStar = (dfStar : H →L[ℝ] H) := hdf.fderiv
  have hbij : Function.Bijective (fderiv ℝ f xStar) := by
    rw [hfd_eq]
    exact dfStar.bijective
  obtain ⟨ε, hε, α, hα, Lf, hLf, hstrong, hlip⟩ :=
    exists_isStronglyMonotonePairOn_and_lipschitzOnWith_ball_of_contDiffAt hf hbij
  rw [hfd_eq] at hstrong
  have hstrong' : IsStronglyMonotonePairOn α (ofFun f) (ofFun dfStar) (Metric.ball xStar ε) :=
    hstrong
  obtain ⟨ε₁, hε₁, hW_sub, hW_nhds⟩ := exists_quasiNewtonNeighborhood_subset_ball dfStar xStar hε
  refine ⟨ε, hε, α, hα, Lf, hLf, ε₁, hε₁, hstrong', hW_sub, hW_nhds, ?_⟩
  intro xTilde hxTilde hfz
  refine ⟨quasiNewton_unique_zero_in_neighborhood hstrong' hW_sub hxTilde hfz, ?_⟩
  intro x₀ hx₀ h hh hmargin
  obtain ⟨-, hmem, htend, hrate⟩ :=
    quasiNewtonSeq_mem_and_linear_convergence hstrong' hlip hLf hW_sub hxTilde hfz hx₀ hh hmargin
  exact ⟨hmem, htend, hrate⟩

end Convergence

end Papers.arxiv_2601_12738
