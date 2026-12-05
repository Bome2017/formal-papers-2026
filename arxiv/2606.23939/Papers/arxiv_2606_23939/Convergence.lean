module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zangrando, Sara Venturini,
   Francesco Rinaldi, Francesco Tudisco, "Constrained Variable Projection for Structured
   Problems", arXiv:2606.23939, https://arxiv.org/abs/2606.23939. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23939.Defs
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Convergence Analysis for Constrained Regularized Variable Projection (`arXiv:2606.23939`)

This module formalizes Sections 4 and 5 of Zangrando, Venturini, Rinaldi, and Tudisco,
*Constrained Variable Projection for Structured Problems* (`arXiv:2606.23939`), working
over general real inner product spaces `E₁` and `E₂` with `BlockSpace E₁ E₂ = WithLp 2 (E₁ × E₂)`:

- Well-posedness and closed-form properties of the Block Linear Minimization Oracle (Algorithm 2)
  and feasibility invariance of Algorithm 1 (CR-VarPro);
- Nonnegativity of the block Frank–Wolfe gap components and exact equivalence between vanishing
  Frank–Wolfe gap and first-order stationarity on $\mathcal{C}_A \times E_2$;
- Theorem 5.1 (`theorem_convergence`): the $\mathcal{O}(1/\sqrt{T})$ and $\mathcal{O}(1/T)$
  nonconvex convergence rate for the minimum Frank–Wolfe gap;
- Lemma 5.2 (`lemma_stepsize_canonical`, `lemma_stepsize_armijo_lower_bound`,
  `lemma_stepsize_armijo_sufficient_decrease`, `lemma_stepsize_armijo_repaired`): verification of
  the stepsize and sufficient-decrease hypotheses for the canonical stepsize $\bar\alpha_t$ and
  Armijo backtracking, together with the concrete counterexample
  (`counterexample_lemma_stepsize_armijo_lower_bound`) showing that the unrescaled lower bound
  $\alpha_t \ge \bar\alpha_t$ requires the rescaled Lipschitz constant $\tilde L = L / c$ when
  $2\delta(1 - \gamma) < 1$, the resulting end-to-end Armijo convergence theorem
  (`theorem_convergence_armijo`), and a non-vacuity witness (`nonvacuity_convergence_witness`).

All theorems are proved under the standard Lean axioms.
-/

namespace Papers.arxiv_2606_23939

open scoped InnerProductSpace

public section

section AlgorithmProperties

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The explicit unconstrained BLMO step `blmoUnconstrainedStep θB gB` lies in the unit ball
around `θB`, minimizes `⟪·, gB⟫_ℝ` over that ball, equivalently yields a direction `dB` minimizing
`⟪d, gB⟫_ℝ` over the closed unit ball `‖d‖ ≤ 1`, and satisfies `-⟪gB, dB⟫_ℝ = ‖gB‖`. -/
theorem blmoUnconstrainedStep_spec (θB gB : E₂) :
    ‖blmoUnconstrainedStep θB gB - θB‖ ≤ 1 ∧
    (∀ y : E₂, ‖y - θB‖ ≤ 1 →
      ⟪blmoUnconstrainedStep θB gB, gB⟫_ℝ ≤ ⟪y, gB⟫_ℝ) ∧
    (∀ d : E₂, ‖d‖ ≤ 1 →
      ⟪blmoUnconstrainedStep θB gB - θB, gB⟫_ℝ ≤ ⟪d, gB⟫_ℝ) ∧
    -⟪gB, blmoUnconstrainedStep θB gB - θB⟫_ℝ = ‖gB‖ := by
  by_cases hg : gB = 0
  · subst hg
    simp [blmoUnconstrainedStep_zero]
  · have hstep : blmoUnconstrainedStep θB gB - θB = -(‖gB‖⁻¹ • gB) := by
      rw [blmoUnconstrainedStep_of_ne_zero θB hg]
      abel
    have hnorm_pos : 0 < ‖gB‖ := norm_pos_iff.mpr hg
    have hnorm_eq : ‖blmoUnconstrainedStep θB gB - θB‖ = 1 := by
      rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hinner : -⟪gB, blmoUnconstrainedStep θB gB - θB⟫_ℝ = ‖gB‖ := by
      rw [hstep, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    have hdir : ∀ d : E₂, ‖d‖ ≤ 1 →
        ⟪blmoUnconstrainedStep θB gB - θB, gB⟫_ℝ ≤ ⟪d, gB⟫_ℝ := by
      intro d hd
      have hcs : |⟪d, gB⟫_ℝ| ≤ ‖d‖ * ‖gB‖ := abs_real_inner_le_norm d gB
      have hlb : -‖gB‖ ≤ ⟪d, gB⟫_ℝ := by
        have hmul : ‖d‖ * ‖gB‖ ≤ ‖gB‖ := by
          calc ‖d‖ * ‖gB‖ ≤ 1 * ‖gB‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg gB)
            _ = ‖gB‖ := one_mul _
        linarith [(abs_le.mp hcs).1]
      rw [real_inner_comm]
      linarith
    refine ⟨hnorm_eq.le, ?_, hdir, hinner⟩
    intro y hy
    have hsub := hdir (y - θB) hy
    rw [inner_sub_left, inner_sub_left] at hsub
    linarith

/-- Existence of a BLMO output whenever the constrained block `CA` is compact and nonempty. -/
theorem exists_isBLMOOutput_of_isCompact {CA : Set E₁} (hCA_comp : IsCompact CA)
    (hCA_ne : CA.Nonempty) (g θ : BlockSpace E₁ E₂) :
    ∃ θBar : BlockSpace E₁ E₂, IsBLMOOutput CA g θ θBar := by
  have hcont : ContinuousOn (fun x : E₁ ↦ ⟪x, g.ofLp.1⟫_ℝ) CA :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨xA, hxA_mem, hxA_min⟩ := hCA_comp.exists_isMinOn hCA_ne hcont
  refine ⟨WithLp.toLp 2 (xA, blmoUnconstrainedStep θ.ofLp.2 g.ofLp.2), ?_⟩
  have hspec := blmoUnconstrainedStep_spec θ.ofLp.2 g.ofLp.2
  rw [isBLMOOutput_def]
  exact ⟨hxA_mem, fun x hx ↦ hxA_min hx, hspec.1, hspec.2.1⟩

/-- Convexity of the product feasible set `prodFeasible CA` from convexity of `CA`. -/
lemma prodFeasible_convex {CA : Set E₁} (hCA_conv : Convex ℝ CA) :
    Convex ℝ (prodFeasible (E₂ := E₂) CA) := by
  intro x hx y hy a b ha hb hab
  rw [mem_prodFeasible_iff] at hx hy ⊢
  simpa using hCA_conv hx hy ha hb hab

/-- Any convex combination `θ + α • (θBar - θ)` with `α ∈ [0, 1]` stays in `prodFeasible CA`
when `CA` is convex and `θ, θBar ∈ prodFeasible CA`. -/
lemma add_smul_sub_mem_prodFeasible {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hθBar : θBar ∈ prodFeasible CA) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    θ + α • (θBar - θ) ∈ prodFeasible CA := by
  have heq : θ + α • (θBar - θ) = (1 - α) • θ + α • θBar := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  exact prodFeasible_convex hCA_conv hθ hθBar (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

/-- Every iterate of a CR-VarPro sequence remains in the product feasible set `prodFeasible CA`
when `CA` is convex. -/
theorem IsCRVarProSeq.mem_prodFeasible {CA : Set E₁}
    {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {θ θBar : ℕ → BlockSpace E₁ E₂} {α : ℕ → ℝ}
    (hseq : IsCRVarProSeq CA grad θ θBar α) (hCA_conv : Convex ℝ CA) :
    ∀ t : ℕ, θ t ∈ prodFeasible CA := by
  rw [isCRVarProSeq_def] at hseq
  rcases hseq with ⟨hθ0, hblmo, hα, hupd⟩
  intro t
  induction t with
  | zero => exact hθ0
  | succ t ih =>
    rw [hupd t]
    have hbar : θBar t ∈ prodFeasible CA := by
      rw [mem_prodFeasible_iff]
      exact (isBLMOOutput_def .. |>.mp (hblmo t)).1
    exact add_smul_sub_mem_prodFeasible hCA_conv ih hbar ⟨(hα t).1.le, (hα t).2⟩

omit [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂] in
/-- Squared Euclidean norm decomposition of a difference in `BlockSpace E₁ E₂`. -/
lemma norm_block_sub_sq (u v : BlockSpace E₁ E₂) :
    ‖u - v‖ ^ 2 = ‖u.ofLp.1 - v.ofLp.1‖ ^ 2 + ‖u.ofLp.2 - v.ofLp.2‖ ^ 2 := by
  simpa using WithLp.prod_norm_sq_eq_of_L2 (u - v)

/-- Boundedness of the BLMO search direction norm squared by `Metric.diam CA ^ 2 + 1` and
`augDiam CA ^ 2`. -/
theorem norm_dir_sq_le_augDiam_sq {CA : Set E₁} (hCA_bdd : Bornology.IsBounded CA)
    {g θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA g θ θBar) :
    ‖θBar - θ‖ ^ 2 = ‖θBar.ofLp.1 - θ.ofLp.1‖ ^ 2 + ‖θBar.ofLp.2 - θ.ofLp.2‖ ^ 2 ∧
    ‖θBar - θ‖ ^ 2 ≤ Metric.diam CA ^ 2 + 1 ∧
    ‖θBar - θ‖ ^ 2 ≤ augDiam CA ^ 2 := by
  rw [mem_prodFeasible_iff] at hθ
  rw [isBLMOOutput_def] at hblmo
  rcases hblmo with ⟨hA_mem, _, hB_norm, _⟩
  have hsplit := norm_block_sub_sq θBar θ
  have hA_le : ‖θBar.ofLp.1 - θ.ofLp.1‖ ≤ Metric.diam CA := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hCA_bdd hA_mem hθ
  have hA_sq : ‖θBar.ofLp.1 - θ.ofLp.1‖ ^ 2 ≤ Metric.diam CA ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (θBar.ofLp.1 - θ.ofLp.1), Metric.diam_nonneg (s := CA)])
      hA_le
  have hB_sq : ‖θBar.ofLp.2 - θ.ofLp.2‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (θBar.ofLp.2 - θ.ofLp.2)]
  have hdiam : ‖θBar - θ‖ ^ 2 ≤ Metric.diam CA ^ 2 + 1 := by linarith
  refine ⟨hsplit, hdiam, ?_⟩
  rw [augDiam_sq]
  exact hdiam

end AlgorithmProperties

section Stationarity

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Decomposition of the Frank–Wolfe gap into constrained-block and unconstrained-block terms. -/
lemma fwGap_eq_add (g θ θBar : BlockSpace E₁ E₂) :
    fwGap g θ θBar =
      -⟪g.ofLp.1, θBar.ofLp.1 - θ.ofLp.1⟫_ℝ + -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ := by
  rw [fwGap_def, WithLp.prod_inner_apply]
  change -(⟪g.ofLp.1, θBar.ofLp.1 - θ.ofLp.1⟫_ℝ + ⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ) = _
  ring

/-- Nonnegativity of the constrained-block component of the Frank–Wolfe gap. -/
theorem fwGap_blockA_nonneg {CA : Set E₁} {g θ θBar : BlockSpace E₁ E₂}
    (hθ : θ ∈ prodFeasible CA) (hblmo : IsBLMOOutput CA g θ θBar) :
    0 ≤ -⟪g.ofLp.1, θBar.ofLp.1 - θ.ofLp.1⟫_ℝ := by
  rw [mem_prodFeasible_iff] at hθ
  rw [isBLMOOutput_def] at hblmo
  have hmin := hblmo.2.1 θ.ofLp.1 hθ
  rw [inner_sub_right, real_inner_comm θBar.ofLp.1 g.ofLp.1, real_inner_comm θ.ofLp.1 g.ofLp.1]
  linarith

/-- For any BLMO output, the unconstrained-block component of the Frank–Wolfe gap equals the
norm of the unconstrained gradient block `‖g.ofLp.2‖`. -/
theorem fwGap_blockB_eq_norm {CA : Set E₁} {g θ θBar : BlockSpace E₁ E₂}
    (hblmo : IsBLMOOutput CA g θ θBar) :
    -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ = ‖g.ofLp.2‖ := by
  rw [isBLMOOutput_def] at hblmo
  rcases hblmo with ⟨_, _, hB_norm, hB_min⟩
  have hspec := blmoUnconstrainedStep_spec θ.ofLp.2 g.ofLp.2
  have hle1 : ⟪θBar.ofLp.2, g.ofLp.2⟫_ℝ ≤
      ⟪blmoUnconstrainedStep θ.ofLp.2 g.ofLp.2, g.ofLp.2⟫_ℝ :=
    hB_min _ hspec.1
  have hge : ‖g.ofLp.2‖ ≤ -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ := by
    have hsub : ⟪θBar.ofLp.2 - θ.ofLp.2, g.ofLp.2⟫_ℝ ≤
        ⟪blmoUnconstrainedStep θ.ofLp.2 g.ofLp.2 - θ.ofLp.2, g.ofLp.2⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
      linarith
    rw [real_inner_comm g.ofLp.2 (θBar.ofLp.2 - θ.ofLp.2),
      real_inner_comm g.ofLp.2 (blmoUnconstrainedStep θ.ofLp.2 g.ofLp.2 - θ.ofLp.2)] at hsub
    linarith [hspec.2.2.2]
  have hle : -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ ≤ ‖g.ofLp.2‖ := by
    have hcs := abs_real_inner_le_norm g.ofLp.2 (θBar.ofLp.2 - θ.ofLp.2)
    have hmul : ‖g.ofLp.2‖ * ‖θBar.ofLp.2 - θ.ofLp.2‖ ≤ ‖g.ofLp.2‖ := by
      calc ‖g.ofLp.2‖ * ‖θBar.ofLp.2 - θ.ofLp.2‖
          ≤ ‖g.ofLp.2‖ * 1 := mul_le_mul_of_nonneg_left hB_norm (norm_nonneg _)
        _ = ‖g.ofLp.2‖ := mul_one _
    linarith [(abs_le.mp hcs).1]
  exact le_antisymm hle hge

/-- Nonnegativity of the unconstrained-block component of the Frank–Wolfe gap. -/
theorem fwGap_blockB_nonneg {CA : Set E₁} {g θ θBar : BlockSpace E₁ E₂}
    (hblmo : IsBLMOOutput CA g θ θBar) :
    0 ≤ -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ := by
  rw [fwGap_blockB_eq_norm hblmo]
  exact norm_nonneg _

/-- Nonnegativity of the total Frank–Wolfe gap for any feasible point and BLMO output. -/
theorem fwGap_nonneg {CA : Set E₁} {g θ θBar : BlockSpace E₁ E₂}
    (hθ : θ ∈ prodFeasible CA) (hblmo : IsBLMOOutput CA g θ θBar) :
    0 ≤ fwGap g θ θBar := by
  rw [fwGap_eq_add]
  exact add_nonneg (fwGap_blockA_nonneg hθ hblmo) (fwGap_blockB_nonneg hblmo)

/-- Exact equivalence between vanishing Frank–Wolfe gap and first-order stationarity on the
product feasible set `CA × E₂`. -/
theorem fwGap_eq_zero_iff_isStationary {CA : Set E₁} {g θ θBar : BlockSpace E₁ E₂}
    (hθ : θ ∈ prodFeasible CA) (hblmo : IsBLMOOutput CA g θ θBar) :
    fwGap g θ θBar = 0 ↔ IsStationary CA g θ := by
  rw [isStationary_def, fwGap_eq_add]
  have hA0 := fwGap_blockA_nonneg hθ hblmo
  have hBeq := fwGap_blockB_eq_norm hblmo
  have hB0 : 0 ≤ -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ := by
    rw [hBeq]; exact norm_nonneg _
  constructor
  · intro hsum
    have hA_zero : -⟪g.ofLp.1, θBar.ofLp.1 - θ.ofLp.1⟫_ℝ = 0 := by linarith
    have hB_zero : -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ = 0 := by linarith
    refine ⟨?_, ?_⟩
    · intro x hx
      have hmin := (isBLMOOutput_def .. |>.mp hblmo).2.1 x hx
      rw [inner_sub_right] at hA_zero ⊢
      rw [real_inner_comm g.ofLp.1 θBar.ofLp.1, real_inner_comm g.ofLp.1 x] at hmin
      linarith
    · rw [hBeq, norm_eq_zero] at hB_zero
      exact hB_zero
  · rintro ⟨hstatA, hstatB⟩
    have hbar_mem : θBar.ofLp.1 ∈ CA := (isBLMOOutput_def .. |>.mp hblmo).1
    have hA_nonpos : -⟪g.ofLp.1, θBar.ofLp.1 - θ.ofLp.1⟫_ℝ ≤ 0 := by
      linarith [hstatA θBar.ofLp.1 hbar_mem]
    have hA_zero : -⟪g.ofLp.1, θBar.ofLp.1 - θ.ofLp.1⟫_ℝ = 0 := le_antisymm hA_nonpos hA0
    have hB_zero : -⟪g.ofLp.2, θBar.ofLp.2 - θ.ofLp.2⟫_ℝ = 0 := by
      rw [hBeq, hstatB, norm_zero]
    linarith

end Stationarity

section DescentAndConvergence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Descent lemma along a feasible segment for a function with `L`-Lipschitz gradient on
`prodFeasible CA`. -/
theorem descent_bound_along_dir {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂} {L : ℝ}
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hθBar : θBar ∈ prodFeasible CA) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * fwGap (grad θ) θ θBar - α ^ 2 * (L / 2) * ‖θBar - θ‖ ^ 2 ≤
      f θ - f (θ + α • (θBar - θ)) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) α, θ + t • (θBar - θ) ∈ prodFeasible CA := fun t ht ↦
    add_smul_sub_mem_prodFeasible hCA_conv hθ hθBar ⟨ht.1, ht.2.trans hα.2⟩
  have hdiff : ∀ z ∈ prodFeasible CA, DifferentiableAt ℝ f z := fun z hz ↦
    (hgrad z hz).differentiableAt
  have hgrad_eq : ∀ z ∈ prodFeasible CA, gradient f z = grad z := fun z hz ↦
    (hgrad z hz).gradient
  have hlip' : ∀ y ∈ prodFeasible CA, ∀ z ∈ prodFeasible CA,
      ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖ := fun y hy z hz ↦ by
    rw [hgrad_eq y hy, hgrad_eq z hz]
    exact hlip y hy z hz
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
    hα.1 hseg hdiff hlip'
  rw [hgrad_eq θ hθ] at hdesc
  rw [fwGap_def]
  linarith

/-- Descent bound along a BLMO direction using the augmented diameter bound
`‖θBar - θ‖ ^ 2 ≤ augDiam CA ^ 2`. -/
theorem descent_bound_along_dir_augDiam {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂} {L : ℝ}
    (hL : 0 ≤ L)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * fwGap (grad θ) θ θBar - α ^ 2 * (L / 2) * augDiam CA ^ 2 ≤
      f θ - f (θ + α • (θBar - θ)) := by
  have hθBar : θBar ∈ prodFeasible CA := by
    rw [mem_prodFeasible_iff]
    exact (isBLMOOutput_def .. |>.mp hblmo).1
  have hbase := descent_bound_along_dir hCA_conv hgrad hlip hθ hθBar hα
  have hdiam := (norm_dir_sq_le_augDiam_sq hCA_bdd hθ hblmo).2.2
  have hcoef : 0 ≤ α ^ 2 * (L / 2) := by positivity
  have hmul : α ^ 2 * (L / 2) * ‖θBar - θ‖ ^ 2 ≤ α ^ 2 * (L / 2) * augDiam CA ^ 2 :=
    mul_le_mul_of_nonneg_left hdiam hcoef
  linarith

/-- Convergence rate of Algorithm 1 (CR-VarPro): for any positive horizon `T`, the minimum
Frank–Wolfe gap over `t ∈ {0, ..., T - 1}` satisfies the $\mathcal{O}(1/\sqrt{T})$ and
$\mathcal{O}(1/T)$ upper bound. -/
theorem theorem_convergence {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L ρ fStar : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hfStar : ∀ x ∈ prodFeasible CA, fStar ≤ f x)
    {θ θBar : ℕ → BlockSpace E₁ E₂} {α : ℕ → ℝ}
    (hseq : IsCRVarProSeq CA grad θ θBar α)
    (hα_lb : ∀ t, alphaBar L CA (fwGap (grad (θ t)) (θ t) (θBar t)) ≤ α t)
    (hdec : ∀ t, ρ * alphaBar L CA (fwGap (grad (θ t)) (θ t) (θBar t)) *
        fwGap (grad (θ t)) (θ t) (θBar t) ≤ f (θ t) - f (θ (t + 1)))
    {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ fwGap (grad (θ t)) (θ t) (θBar t)) ≤
      max (Real.sqrt (L * augDiam CA ^ 2 * (f (θ 0) - fStar) / (ρ * T)))
          (2 * (f (θ 0) - fStar) / T) := by
  classical
  set g : ℕ → ℝ := fun t ↦ fwGap (grad (θ t)) (θ t) (θBar t)
  set ab : ℕ → ℝ := fun t ↦ alphaBar L CA (g t)
  set D2 : ℝ := augDiam CA ^ 2
  set gStar : ℝ := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') g
  have hD2_pos : 0 < D2 := sq_pos_of_pos (augDiam_pos CA)
  have hLD2_pos : 0 < L * D2 := mul_pos hL hD2_pos
  have hmem : ∀ t, θ t ∈ prodFeasible CA := hseq.mem_prodFeasible hCA_conv
  have hseq' := (isCRVarProSeq_def ..).mp hseq
  rcases hseq' with ⟨_, hblmo, hα_Ioc, hupd⟩
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ fwGap_nonneg (hmem t) (hblmo t)
  have hgStar_nonneg : 0 ≤ gStar := by
    rw [Finset.le_inf'_iff]
    intro t _
    exact hg_nonneg t
  have hgStar_le : ∀ t ∈ Finset.range T, gStar ≤ g t := fun t ht ↦
    Finset.inf'_le g ht
  have hab_def : ∀ t, ab t = min 1 (g t / (L * D2)) := fun t ↦ alphaBar_def L CA (g t)
  have hcase1 : ∀ t, ab t < 1 → ρ * g t ^ 2 / (L * D2) ≤ f (θ t) - f (θ (t + 1)) := by
    intro t hab_lt
    have hab_eq : ab t = g t / (L * D2) := by
      rw [hab_def t] at hab_lt ⊢
      exact min_eq_right (le_of_lt ((min_lt_iff.mp hab_lt).resolve_left (lt_irrefl 1)))
    have hd := hdec t
    change ρ * ab t * g t ≤ f (θ t) - f (θ (t + 1)) at hd
    rw [hab_eq] at hd
    calc ρ * g t ^ 2 / (L * D2) = ρ * (g t / (L * D2)) * g t := by ring
      _ ≤ f (θ t) - f (θ (t + 1)) := hd
  have hcase2 : ∀ t, ¬ ab t < 1 → g t / 2 ≤ f (θ t) - f (θ (t + 1)) := by
    intro t hab_ge
    push Not at hab_ge
    have hab_le : ab t ≤ 1 := by
      rw [hab_def t]
      exact min_le_left _ _
    have hab_eq1 : ab t = 1 := le_antisymm hab_le hab_ge
    have hα_eq1 : α t = 1 := le_antisymm (hα_Ioc t).2 (hab_eq1 ▸ hα_lb t)
    have hdesc := descent_bound_along_dir_augDiam hCA_conv hCA_bdd hL.le hgrad hlip
      (hmem t) (hblmo t) (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    have hstep_eq : θ (t + 1) = θ t + (1 : ℝ) • (θBar t - θ t) := by
      rw [hupd t, hα_eq1]
    rw [← hstep_eq] at hdesc
    have hge_LD2 : L * D2 ≤ g t := by
      rw [hab_def t] at hab_ge
      exact (one_le_div hLD2_pos).mp (le_min_iff.mp hab_ge).2
    change 1 * g t - 1 ^ 2 * (L / 2) * D2 ≤ f (θ t) - f (θ (t + 1)) at hdesc
    linarith
  set N₁ := (Finset.range T).filter (fun t ↦ ab t < 1)
  set N₂ := (Finset.range T).filter (fun t ↦ ¬ ab t < 1)
  set m : ℝ := min (ρ * gStar ^ 2 / (L * D2)) (gStar / 2)
  have htele : ∑ t ∈ Finset.range T, (f (θ t) - f (θ (t + 1))) ≤ f (θ 0) - fStar := by
    have hsum : ∑ t ∈ Finset.range T, (f (θ t) - f (θ (t + 1))) = f (θ 0) - f (θ T) := by
      simpa using Finset.sum_range_sub' (fun t ↦ f (θ t)) T
    rw [hsum]
    linarith [hfStar (θ T) (hmem T)]
  have hN1_lb : (N₁.card : ℝ) * m ≤ ∑ t ∈ N₁, (f (θ t) - f (θ (t + 1))) := by
    calc (N₁.card : ℝ) * m = ∑ _t ∈ N₁, m := by simp
      _ ≤ ∑ t ∈ N₁, (f (θ t) - f (θ (t + 1))) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hmem_range : t ∈ Finset.range T := (Finset.mem_filter.mp ht).1
        have hlt : ab t < 1 := (Finset.mem_filter.mp ht).2
        have hsq : gStar ^ 2 ≤ g t ^ 2 :=
          sq_le_sq' (by linarith [hgStar_nonneg, hg_nonneg t]) (hgStar_le t hmem_range)
        have h1 : m ≤ ρ * gStar ^ 2 / (L * D2) := min_le_left _ _
        have h2 : ρ * gStar ^ 2 / (L * D2) ≤ ρ * g t ^ 2 / (L * D2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hρ.le) hLD2_pos.le
        exact (h1.trans h2).trans (hcase1 t hlt)
  have hN2_lb : (N₂.card : ℝ) * m ≤ ∑ t ∈ N₂, (f (θ t) - f (θ (t + 1))) := by
    calc (N₂.card : ℝ) * m = ∑ _t ∈ N₂, m := by simp
      _ ≤ ∑ t ∈ N₂, (f (θ t) - f (θ (t + 1))) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hmem_range : t ∈ Finset.range T := (Finset.mem_filter.mp ht).1
        have hge : ¬ ab t < 1 := (Finset.mem_filter.mp ht).2
        have h1 : m ≤ gStar / 2 := min_le_right _ _
        have h2 : gStar / 2 ≤ g t / 2 := by linarith [hgStar_le t hmem_range]
        exact (h1.trans h2).trans (hcase2 t hge)
  have hcard : (N₁.card : ℝ) + (N₂.card : ℝ) = (T : ℝ) := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not (Finset.range T) (fun t ↦ ab t < 1)
      (fun _ ↦ (1 : ℝ))
    simpa [N₁, N₂] using hsum1
  have hsplit_sum :
      ∑ t ∈ N₁, (f (θ t) - f (θ (t + 1))) + ∑ t ∈ N₂, (f (θ t) - f (θ (t + 1))) =
        ∑ t ∈ Finset.range T, (f (θ t) - f (θ (t + 1))) :=
    Finset.sum_filter_add_sum_filter_not (Finset.range T) (fun t ↦ ab t < 1)
      (fun t ↦ f (θ t) - f (θ (t + 1)))
  have hTm : (T : ℝ) * m ≤ f (θ 0) - fStar := by
    calc (T : ℝ) * m = ((N₁.card : ℝ) + (N₂.card : ℝ)) * m := by rw [hcard]
      _ = (N₁.card : ℝ) * m + (N₂.card : ℝ) * m := add_mul _ _ _
      _ ≤ ∑ t ∈ N₁, (f (θ t) - f (θ (t + 1))) + ∑ t ∈ N₂, (f (θ t) - f (θ (t + 1))) :=
          add_le_add hN1_lb hN2_lb
      _ = ∑ t ∈ Finset.range T, (f (θ t) - f (θ (t + 1))) := hsplit_sum
      _ ≤ f (θ 0) - fStar := htele
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rcases le_total (gStar / 2) (ρ * gStar ^ 2 / (L * D2)) with hlin | hquad
  · have hm_eq : m = gStar / 2 := min_eq_right hlin
    rw [hm_eq] at hTm
    have hg_le : gStar ≤ 2 * (f (θ 0) - fStar) / (T : ℝ) := by
      rw [le_div_iff₀ hT_pos]
      linarith
    exact hg_le.trans (le_max_right _ _)
  · have hm_eq : m = ρ * gStar ^ 2 / (L * D2) := min_eq_left hquad
    rw [hm_eq] at hTm
    have hsq_le : gStar ^ 2 ≤ L * D2 * (f (θ 0) - fStar) / (ρ * (T : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hρ hT_pos)]
      rw [← mul_div_assoc] at hTm
      have h1 : (T : ℝ) * (ρ * gStar ^ 2) ≤ (f (θ 0) - fStar) * (L * D2) :=
        (div_le_iff₀ hLD2_pos).mp hTm
      linarith
    have hg_le : gStar ≤ Real.sqrt (L * D2 * (f (θ 0) - fStar) / (ρ * (T : ℝ))) :=
      Real.le_sqrt_of_sq_le hsq_le
    exact hg_le.trans (le_max_left _ _)

end DescentAndConvergence

section StepsizeRules

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Canonical stepsize verification: taking `α = alphaBar L CA g` satisfies `α ∈ [0, 1]`,
the stepsize lower bound `alphaBar L CA g ≤ α`, and the sufficient-decrease inequality
with `ρ = 1 / 2`. -/
theorem lemma_stepsize_canonical {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L : ℝ} (hL : 0 < L)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar) :
    let g := fwGap (grad θ) θ θBar
    let α := alphaBar L CA g
    α ∈ Set.Icc (0 : ℝ) 1 ∧
    alphaBar L CA g ≤ α ∧
    (1 / 2 : ℝ) * alphaBar L CA g * g ≤ f θ - f (θ + α • (θBar - θ)) := by
  intro g α
  have hg_nonneg : 0 ≤ g := fwGap_nonneg hθ hblmo
  have hLD2_pos : 0 < L * augDiam CA ^ 2 := mul_pos hL (sq_pos_of_pos (augDiam_pos CA))
  have hα_def : α = min 1 (g / (L * augDiam CA ^ 2)) := alphaBar_def L CA g
  have hα_nonneg : 0 ≤ α := by
    rw [hα_def]
    exact le_min zero_le_one (div_nonneg hg_nonneg hLD2_pos.le)
  have hα_le1 : α ≤ 1 := by
    rw [hα_def]
    exact min_le_left _ _
  have hα_le_ratio : α ≤ g / (L * augDiam CA ^ 2) := by
    rw [hα_def]
    exact min_le_right _ _
  have hα_mul : α * (L * augDiam CA ^ 2) ≤ g := (le_div_iff₀ hLD2_pos).mp hα_le_ratio
  have hdesc := descent_bound_along_dir_augDiam hCA_conv hCA_bdd hL.le hgrad hlip
    hθ hblmo ⟨hα_nonneg, hα_le1⟩
  have hquad : α ^ 2 * (L / 2) * augDiam CA ^ 2 ≤ (1 / 2 : ℝ) * α * g := by
    have h1 : (1 / 2 : ℝ) * α * (α * (L * augDiam CA ^ 2)) ≤ (1 / 2 : ℝ) * α * g :=
      mul_le_mul_of_nonneg_left hα_mul (by positivity)
    linarith
  refine ⟨⟨hα_nonneg, hα_le1⟩, le_rfl, ?_⟩
  change (1 / 2 : ℝ) * α * g ≤ f θ - f (θ + α • (θBar - θ))
  linarith

/-- Termination and uniqueness of Armijo backtracking for any non-stationary iterate (`0 < g`). -/
theorem exists_isArmijoStep {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L γ δ : ℝ} (hL : 0 < L) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar)
    (hg : 0 < fwGap (grad θ) θ θBar) :
    ∃! α : ℝ, α ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsArmijoStep f θ (θBar - θ) (fwGap (grad θ) θ θBar) γ δ α := by
  classical
  set g := fwGap (grad θ) θ θBar
  have hLD2_pos : 0 < L * augDiam CA ^ 2 := mul_pos hL (sq_pos_of_pos (augDiam_pos CA))
  have hc0_pos : 0 < 2 * (1 - γ) * g / (L * augDiam CA ^ 2) := by
    have : 0 < 1 - γ := by linarith [hγ.2]
    positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦ δ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1.le hδ.2
  have hev : ∀ᶠ n : ℕ in Filter.atTop, δ ^ n < 2 * (1 - γ) * g / (L * augDiam CA ^ 2) :=
    htend.eventually (gt_mem_nhds hc0_pos)
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hsat : ∃ n : ℕ, SatisfiesArmijo f θ (θBar - θ) g γ (δ ^ n) := by
    refine ⟨n₀, ?_⟩
    rw [satisfiesArmijo_def]
    have hpow_pos : 0 < δ ^ n₀ := pow_pos hδ.1 n₀
    have hpow_le1 : δ ^ n₀ ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
    have hdesc := descent_bound_along_dir_augDiam hCA_conv hCA_bdd hL.le hgrad hlip
      hθ hblmo ⟨hpow_pos.le, hpow_le1⟩
    have hmul : δ ^ n₀ * (L * augDiam CA ^ 2) ≤ 2 * (1 - γ) * g :=
      ((le_div_iff₀ hLD2_pos).mp hn₀.le)
    have hquad : (δ ^ n₀) ^ 2 * (L / 2) * augDiam CA ^ 2 ≤ (1 - γ) * δ ^ n₀ * g := by
      have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (1 / 2 : ℝ) * δ ^ n₀)
      linarith
    linarith
  let j : ℕ := Nat.find hsat
  refine ⟨δ ^ j, ⟨⟨pow_pos hδ.1 j, pow_le_one₀ hδ.1.le hδ.2.le⟩, ?_⟩, ?_⟩
  · rw [isArmijoStep_def]
    exact ⟨j, rfl, Nat.find_spec hsat, fun k hk ↦ Nat.find_min hsat hk⟩
  · rintro α ⟨_, harm⟩
    rw [isArmijoStep_def] at harm
    rcases harm with ⟨j', rfl, hj'_sat, hj'_min⟩
    have hj_le : j ≤ j' := Nat.find_min' hsat hj'_sat
    have hj'_le : j' ≤ j := by
      by_contra hgt
      push Not at hgt
      exact hj'_min j hgt (Nat.find_spec hsat)
    rw [le_antisymm hj'_le hj_le]

/-- Armijo backtracking lower bound: any Armijo-accepted stepsize satisfies
`min 1 (2 * δ * (1 - γ) * (g / (L * augDiam CA ^ 2))) ≤ α`, and hence
`min 1 (2 * δ * (1 - γ)) * alphaBar L CA g ≤ α`. -/
theorem lemma_stepsize_armijo_lower_bound {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L γ δ α : ℝ} (hL : 0 < L) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar)
    (harm : IsArmijoStep f θ (θBar - θ) (fwGap (grad θ) θ θBar) γ δ α) :
    let g := fwGap (grad θ) θ θBar
    min 1 (2 * δ * (1 - γ) * (g / (L * augDiam CA ^ 2))) ≤ α ∧
    min 1 (2 * δ * (1 - γ)) * alphaBar L CA g ≤ α := by
  intro g
  rw [isArmijoStep_def] at harm
  rcases harm with ⟨j, rfl, _, hj_min⟩
  have hg_nonneg : 0 ≤ g := fwGap_nonneg hθ hblmo
  have hLD2_pos : 0 < L * augDiam CA ^ 2 := mul_pos hL (sq_pos_of_pos (augDiam_pos CA))
  have h1 : min 1 (2 * δ * (1 - γ) * (g / (L * augDiam CA ^ 2))) ≤ δ ^ j := by
    cases j with
    | zero =>
      simp
    | succ k =>
      have hfail := hj_min k (Nat.lt_succ_self k)
      rw [satisfiesArmijo_def, not_le] at hfail
      have hpow_pos : 0 < δ ^ k := pow_pos hδ.1 k
      have hpow_le1 : δ ^ k ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
      have hdesc := descent_bound_along_dir_augDiam hCA_conv hCA_bdd hL.le hgrad hlip
        hθ hblmo ⟨hpow_pos.le, hpow_le1⟩
      have hlt : δ ^ k * g - (δ ^ k) ^ 2 * (L / 2) * augDiam CA ^ 2 < γ * δ ^ k * g :=
        lt_of_le_of_lt hdesc hfail
      have hlt2 : 2 * (1 - γ) * g < δ ^ k * (L * augDiam CA ^ 2) := by
        have hcancel : δ ^ k * (2 * (1 - γ) * g) < δ ^ k * (δ ^ k * (L * augDiam CA ^ 2)) := by
          linarith
        exact lt_of_mul_lt_mul_left hcancel hpow_pos.le
      have hdiv : 2 * (1 - γ) * (g / (L * augDiam CA ^ 2)) < δ ^ k := by
        rw [show 2 * (1 - γ) * (g / (L * augDiam CA ^ 2)) =
            (2 * (1 - γ) * g) / (L * augDiam CA ^ 2) by ring]
        exact (div_lt_iff₀ hLD2_pos).mpr hlt2
      have hmul : 2 * δ * (1 - γ) * (g / (L * augDiam CA ^ 2)) < δ ^ (k + 1) := by
        have := mul_lt_mul_of_pos_left hdiv hδ.1
        rw [pow_succ' δ k]
        linarith
      exact (min_le_right _ _).trans hmul.le
  refine ⟨h1, le_trans ?_ h1⟩
  have hδ_pos : 0 < δ := hδ.1
  have h1γ_pos : 0 < 1 - γ := by linarith [hγ.2]
  have hc_nonneg : 0 ≤ 2 * δ * (1 - γ) := by positivity
  have hx_nonneg : 0 ≤ g / (L * augDiam CA ^ 2) := div_nonneg hg_nonneg hLD2_pos.le
  rw [alphaBar_def]
  refine le_min ?_ ?_
  · calc min 1 (2 * δ * (1 - γ)) * min 1 (g / (L * augDiam CA ^ 2))
        ≤ 1 * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (le_min zero_le_one hx_nonneg) zero_le_one
      _ = 1 := one_mul 1
  · exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min zero_le_one hx_nonneg) hc_nonneg

/-- Sufficient decrease under Armijo backtracking: with `ρ = γ * min 1 (2 * δ * (1 - γ))`,
we have `ρ * alphaBar L CA g * g ≤ f θ - f (θ + α • (θBar - θ))`. -/
theorem lemma_stepsize_armijo_sufficient_decrease {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L γ δ α : ℝ} (hL : 0 < L) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar)
    (harm : IsArmijoStep f θ (θBar - θ) (fwGap (grad θ) θ θBar) γ δ α) :
    let g := fwGap (grad θ) θ θBar
    (γ * min 1 (2 * δ * (1 - γ))) * alphaBar L CA g * g ≤
      f θ - f (θ + α • (θBar - θ)) := by
  intro g
  have hlb := (lemma_stepsize_armijo_lower_bound hCA_conv hCA_bdd hL hγ hδ hgrad hlip
    hθ hblmo harm).2
  have hg_nonneg : 0 ≤ g := fwGap_nonneg hθ hblmo
  have hsat : γ * α * g ≤ f θ - f (θ + α • (θBar - θ)) := by
    rw [isArmijoStep_def] at harm
    rcases harm with ⟨j, rfl, hsat, _⟩
    exact (satisfiesArmijo_def ..).mp hsat
  calc (γ * min 1 (2 * δ * (1 - γ))) * alphaBar L CA g * g
      = γ * (min 1 (2 * δ * (1 - γ)) * alphaBar L CA g) * g := by ring
    _ ≤ γ * α * g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlb hγ.1.le) hg_nonneg
    _ ≤ f θ - f (θ + α • (θBar - θ)) := hsat

/-- When `1 ≤ 2 * δ * (1 - γ)`, the Armijo stepsize satisfies the unrescaled lower bound
`alphaBar L CA g ≤ α` verbatim with the original Lipschitz constant `L`. -/
theorem lemma_stepsize_armijo_verbatim_of_ge_one {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L γ δ α : ℝ} (hL : 0 < L) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hge : 1 ≤ 2 * δ * (1 - γ))
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar)
    (harm : IsArmijoStep f θ (θBar - θ) (fwGap (grad θ) θ θBar) γ δ α) :
    alphaBar L CA (fwGap (grad θ) θ θBar) ≤ α := by
  have hlb := (lemma_stepsize_armijo_lower_bound hCA_conv hCA_bdd hL hγ hδ hgrad hlip
    hθ hblmo harm).2
  rwa [min_eq_left hge, one_mul] at hlb

/-- Sharp repair for general Armijo parameters `γ ∈ (0, 1/2)` and `δ ∈ (0, 1)`: with
`c = min 1 (2 * δ * (1 - γ))` and rescaled Lipschitz constant `Ltilde = L / c`,
(1) `grad` is `Ltilde`-Lipschitz on `prodFeasible CA`, (2) `alphaBar Ltilde CA g ≤ α`, and
(3) `γ * alphaBar Ltilde CA g * g ≤ f θ - f (θ + α • (θBar - θ))`. -/
theorem lemma_stepsize_armijo_repaired {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L γ δ α : ℝ} (hL : 0 < L) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {θ θBar : BlockSpace E₁ E₂} (hθ : θ ∈ prodFeasible CA)
    (hblmo : IsBLMOOutput CA (grad θ) θ θBar)
    (harm : IsArmijoStep f θ (θBar - θ) (fwGap (grad θ) θ θBar) γ δ α) :
    let c := min 1 (2 * δ * (1 - γ))
    let Ltilde := L / c
    let g := fwGap (grad θ) θ θBar
    0 < c ∧ L ≤ Ltilde ∧
    (∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ Ltilde * ‖x - y‖) ∧
    alphaBar Ltilde CA g ≤ α ∧
    γ * alphaBar Ltilde CA g * g ≤ f θ - f (θ + α • (θBar - θ)) := by
  intro c Ltilde g
  have hδ_pos : 0 < δ := hδ.1
  have h1γ_pos : 0 < 1 - γ := by linarith [hγ.2]
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hL_le : L ≤ Ltilde := (le_div_iff₀ hc_pos).mpr (by nlinarith)
  have hlip_tilde : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA,
      ‖grad x - grad y‖ ≤ Ltilde * ‖x - y‖ := fun x hx y hy ↦
    (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
  have hlb1 := (lemma_stepsize_armijo_lower_bound hCA_conv hCA_bdd hL hγ hδ hgrad hlip
    hθ hblmo harm).1
  have hg_nonneg : 0 ≤ g := fwGap_nonneg hθ hblmo
  have hLD2_pos : 0 < L * augDiam CA ^ 2 := mul_pos hL (sq_pos_of_pos (augDiam_pos CA))
  have hα_lb : alphaBar Ltilde CA g ≤ α := by
    refine le_trans ?_ hlb1
    rw [alphaBar_def]
    have hratio : g / (Ltilde * augDiam CA ^ 2) = c * (g / (L * augDiam CA ^ 2)) := by
      change g / (L / c * augDiam CA ^ 2) = c * (g / (L * augDiam CA ^ 2))
      field_simp [hc_pos.ne', hLD2_pos.ne']
    rw [hratio]
    exact min_le_min_left 1
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hg_nonneg hLD2_pos.le))
  have hsat : γ * α * g ≤ f θ - f (θ + α • (θBar - θ)) := by
    rw [isArmijoStep_def] at harm
    rcases harm with ⟨j, rfl, hsat, _⟩
    exact (satisfiesArmijo_def ..).mp hsat
  have hdec : γ * alphaBar Ltilde CA g * g ≤ f θ - f (θ + α • (θBar - θ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_lb hγ.1.le) hg_nonneg).trans hsat
  exact ⟨hc_pos, hL_le, hlip_tilde, hα_lb, hdec⟩

/-- End-to-end convergence rate for CR-VarPro with Armijo backtracking: applying
`theorem_convergence` to the rescaled Lipschitz constant `Ltilde = L / c` with decrease factor
`γ` recovers the exact convergence rate with the original `L` and
`ρ = γ * min 1 (2 * δ * (1 - γ))`. -/
theorem theorem_convergence_armijo {CA : Set E₁} (hCA_conv : Convex ℝ CA)
    (hCA_bdd : Bornology.IsBounded CA)
    {f : BlockSpace E₁ E₂ → ℝ} {grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂}
    {L γ δ fStar : ℝ} (hL : 0 < L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrad : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x)
    (hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hfStar : ∀ x ∈ prodFeasible CA, fStar ≤ f x)
    {θ θBar : ℕ → BlockSpace E₁ E₂} {α : ℕ → ℝ}
    (hseq : IsCRVarProSeq CA grad θ θBar α)
    (harm : ∀ t, IsArmijoStep f (θ t) (θBar t - θ t)
      (fwGap (grad (θ t)) (θ t) (θBar t)) γ δ (α t))
    {T : ℕ} (hT : 0 < T) :
    let ρ := γ * min 1 (2 * δ * (1 - γ))
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ fwGap (grad (θ t)) (θ t) (θBar t)) ≤
      max (Real.sqrt (L * augDiam CA ^ 2 * (f (θ 0) - fStar) / (ρ * T)))
          (2 * (f (θ 0) - fStar) / T) := by
  intro ρ
  set c := min 1 (2 * δ * (1 - γ))
  set Ltilde := L / c
  have hδ_pos : 0 < δ := hδ.1
  have h1γ_pos : 0 < 1 - γ := by linarith [hγ.2]
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hLtilde_pos : 0 < Ltilde := div_pos hL hc_pos
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hL_le : L ≤ Ltilde := (le_div_iff₀ hc_pos).mpr (by nlinarith)
  have hlip_tilde : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA,
      ‖grad x - grad y‖ ≤ Ltilde * ‖x - y‖ := fun x hx y hy ↦
    (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
  have hmem : ∀ t, θ t ∈ prodFeasible CA := hseq.mem_prodFeasible hCA_conv
  have hseq' := (isCRVarProSeq_def ..).mp hseq
  rcases hseq' with ⟨_, hblmo, _, hupd⟩
  have hrep : ∀ t,
      alphaBar Ltilde CA (fwGap (grad (θ t)) (θ t) (θBar t)) ≤ α t ∧
      γ * alphaBar Ltilde CA (fwGap (grad (θ t)) (θ t) (θBar t)) *
          fwGap (grad (θ t)) (θ t) (θBar t) ≤ f (θ t) - f (θ (t + 1)) := by
    intro t
    have hr := lemma_stepsize_armijo_repaired hCA_conv hCA_bdd hL hγ hδ hgrad hlip
      (hmem t) (hblmo t) (harm t)
    refine ⟨hr.2.2.2.1, ?_⟩
    rw [hupd t]
    exact hr.2.2.2.2
  have hconv := theorem_convergence hCA_conv hCA_bdd hLtilde_pos hγ.1 hgrad hlip_tilde hfStar
    hseq (fun t ↦ (hrep t).1) (fun t ↦ (hrep t).2) hT
  have heq : Ltilde * augDiam CA ^ 2 * (f (θ 0) - fStar) / (γ * T) =
      L * augDiam CA ^ 2 * (f (θ 0) - fStar) / (ρ * T) := by
    change L / c * augDiam CA ^ 2 * (f (θ 0) - fStar) / (γ * T) =
      L * augDiam CA ^ 2 * (f (θ 0) - fStar) / (γ * c * T)
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    field_simp [hc_pos.ne', hγ.1.ne', hT_ne]
  rwa [heq] at hconv

end StepsizeRules

section CounterexampleAndNonvacuity

private lemma hasGradientAt_block_quad (a : ℝ) (x : BlockSpace ℝ ℝ) :
    HasGradientAt (fun θ : BlockSpace ℝ ℝ ↦ (1 / 2 : ℝ) * (θ.ofLp.1 - a) ^ 2 +
        (1 / 2 : ℝ) * θ.ofLp.2 ^ 2)
      (WithLp.toLp 2 (x.ofLp.1 - a, x.ofLp.2)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hrem : (1 / 2 : ℝ) * ((x + h).ofLp.1 - a) ^ 2 + (1 / 2 : ℝ) * (x + h).ofLp.2 ^ 2 -
      ((1 / 2 : ℝ) * (x.ofLp.1 - a) ^ 2 + (1 / 2 : ℝ) * x.ofLp.2 ^ 2) -
      InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ) (WithLp.toLp 2 (x.ofLp.1 - a, x.ofLp.2)) h =
      (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    have hnorm : ‖h‖ ^ 2 = h.ofLp.1 ^ 2 + h.ofLp.2 ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 h
    rw [hnorm]
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, RCLike.inner_apply, conj_trivial]
    ring
  rw [hrem, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

private lemma hasGradientAt_block2_quad (x : BlockSpace ℝ ℝ) :
    HasGradientAt (fun θ : BlockSpace ℝ ℝ ↦ (1 / 2 : ℝ) * θ.ofLp.2 ^ 2)
      (WithLp.toLp 2 ((0 : ℝ), x.ofLp.2)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hrem : (1 / 2 : ℝ) * (x + h).ofLp.2 ^ 2 - (1 / 2 : ℝ) * x.ofLp.2 ^ 2 -
      InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ) (WithLp.toLp 2 ((0 : ℝ), x.ofLp.2)) h =
      (1 / 2 : ℝ) * h.ofLp.2 ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_add, Prod.snd_add, RCLike.inner_apply, conj_trivial]
    ring
  have hnorm_le : h.ofLp.2 ^ 2 ≤ ‖h‖ ^ 2 := by
    have hnorm : ‖h‖ ^ 2 = h.ofLp.1 ^ 2 + h.ofLp.2 ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 h
    nlinarith [sq_nonneg h.ofLp.1]
  rw [hrem, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

/-- Concrete counterexample showing that the unrescaled stepsize lower bound
`alphaBar L CA g ≤ α` can fail under Armijo backtracking when `2 * δ * (1 - γ) < 1`:
with `CA = {0}`, `f(θ₁, θ₂) = θ₂² / 2`, `L = 1`, `γ = 1/4`, `δ = 1/4`, `θ = (0, 1/2)`,
and `θBar = (0, -1/2)`, all standing hypotheses hold and Armijo selects `α = 1/4`,
whereas `alphaBar 1 CA (1/2) = 1/2`. -/
theorem counterexample_lemma_stepsize_armijo_lower_bound :
    let CA : Set ℝ := {0}
    let f : BlockSpace ℝ ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * θ.ofLp.2 ^ 2
    let grad : BlockSpace ℝ ℝ → BlockSpace ℝ ℝ := fun θ ↦ WithLp.toLp 2 ((0 : ℝ), θ.ofLp.2)
    let θ : BlockSpace ℝ ℝ := WithLp.toLp 2 ((0 : ℝ), (1 / 2 : ℝ))
    let θBar : BlockSpace ℝ ℝ := WithLp.toLp 2 ((0 : ℝ), (-1 / 2 : ℝ))
    IsCompact CA ∧ Convex ℝ CA ∧ Bornology.IsBounded CA ∧
    (∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x) ∧
    (∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ (1 : ℝ) * ‖x - y‖) ∧
    θ ∈ prodFeasible CA ∧
    IsBLMOOutput CA (grad θ) θ θBar ∧
    ((1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
    ((1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
    fwGap (grad θ) θ θBar = (1 / 2 : ℝ) ∧
    IsArmijoStep f θ (θBar - θ) (1 / 2 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) ∧
    alphaBar 1 CA (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧
    ¬ (alphaBar 1 CA (1 / 2 : ℝ) ≤ (1 / 4 : ℝ)) := by
  intro CA f grad θ θBar
  have hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA,
      ‖grad x - grad y‖ ≤ (1 : ℝ) * ‖x - y‖ := by
    intro x _ y _
    rw [one_mul]
    have hsq : ‖grad x - grad y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_block_sub_sq, norm_block_sub_sq]
      simp only [grad, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_add, le_add_iff_nonneg_left]
      positivity
    nlinarith [norm_nonneg (grad x - grad y), norm_nonneg (x - y)]
  have hblmo : IsBLMOOutput CA (grad θ) θ θBar := by
    rw [isBLMOOutput_def]
    refine ⟨by simp [CA, θBar], ?_, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [grad, θBar]
    · simp only [θBar, θ]
      norm_num
    · intro y hy
      simp only [θBar, θ, grad, RCLike.inner_apply, conj_trivial] at hy ⊢
      rw [Real.norm_eq_abs, abs_le] at hy
      linarith
  have hgap : fwGap (grad θ) θ θBar = (1 / 2 : ℝ) := by
    rw [fwGap_def, WithLp.prod_inner_apply]
    simp [grad, θ, θBar]
    norm_num
  have harm : IsArmijoStep f θ (θBar - θ) (1 / 2 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) := by
    rw [isArmijoStep_def]
    refine ⟨1, by norm_num, ?_, ?_⟩
    · rw [satisfiesArmijo_def]
      simp [f, θ, θBar]
      norm_num
    · intro k hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rw [satisfiesArmijo_def]
      simp [f, θ, θBar]
      norm_num
  have hab : alphaBar 1 CA (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
    rw [alphaBar_def, augDiam_sq]
    have hdiam : Metric.diam CA = 0 := Metric.diam_singleton
    rw [hdiam]
    norm_num
  refine ⟨isCompact_singleton, convex_singleton 0, Bornology.isBounded_singleton,
    fun x _ ↦ hasGradientAt_block2_quad x, hlip, by simp [CA, θ], hblmo,
    by constructor <;> norm_num, by constructor <;> norm_num, hgap, harm, hab, ?_⟩
  rw [hab]
  norm_num

/-- Non-vacuity witness showing that all hypotheses of `theorem_convergence` and
`lemma_stepsize_canonical` are jointly inhabited on a nontrivial constrained quadratic problem
with active boundary constraint `CA = [-1, 1]` and canonical stepsizes `α_t = alphaBar 1 CA g_t`. -/
theorem nonvacuity_convergence_witness :
    let CA : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f : BlockSpace ℝ ℝ → ℝ := fun θ ↦
      (1 / 2 : ℝ) * (θ.ofLp.1 - 2) ^ 2 + (1 / 2 : ℝ) * θ.ofLp.2 ^ 2
    let grad : BlockSpace ℝ ℝ → BlockSpace ℝ ℝ := fun θ ↦
      WithLp.toLp 2 (θ.ofLp.1 - 2, θ.ofLp.2)
    ∃ (θ θBar : ℕ → BlockSpace ℝ ℝ) (α : ℕ → ℝ),
      IsCompact CA ∧ Convex ℝ CA ∧ Bornology.IsBounded CA ∧
      (∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x) ∧
      (∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA, ‖grad x - grad y‖ ≤ (1 : ℝ) * ‖x - y‖) ∧
      (∀ x ∈ prodFeasible CA, (0 : ℝ) ≤ f x) ∧
      IsCRVarProSeq CA grad θ θBar α ∧
      (∀ t, α t = alphaBar 1 CA (fwGap (grad (θ t)) (θ t) (θBar t))) ∧
      (∀ t, (1 / 2 : ℝ) * alphaBar 1 CA (fwGap (grad (θ t)) (θ t) (θBar t)) *
          fwGap (grad (θ t)) (θ t) (θBar t) ≤ f (θ t) - f (θ (t + 1))) := by
  intro CA f grad
  let xSeq : ℕ → ℝ := Nat.rec 0 (fun _ x ↦ x + (((2 - x) * (1 - x)) / 5) * (1 - x))
  let θ : ℕ → BlockSpace ℝ ℝ := fun t ↦ WithLp.toLp 2 (xSeq t, (0 : ℝ))
  let θBar : ℕ → BlockSpace ℝ ℝ := fun _ ↦ WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  let α : ℕ → ℝ := fun t ↦ alphaBar 1 CA (fwGap (grad (θ t)) (θ t) (θBar t))
  have hdiam : Metric.diam CA = 2 := by
    change Metric.diam (Set.Icc (-1 : ℝ) 1) = 2
    rw [Real.diam_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hD2 : augDiam CA ^ 2 = 5 := by
    rw [augDiam_sq, hdiam]
    norm_num
  have hx_bounds : ∀ t : ℕ, 0 ≤ xSeq t ∧ xSeq t < 1 := by
    intro t
    induction t with
    | zero =>
      exact ⟨le_rfl, by dsimp only [xSeq]; norm_num⟩
    | succ t ih =>
      rcases ih with ⟨hx0, hx1⟩
      have h1x : 0 < 1 - xSeq t := by linarith
      have h2x : 0 < 2 - xSeq t := by linarith
      have hstep_pos : 0 < ((2 - xSeq t) * (1 - xSeq t)) / 5 := by positivity
      have hstep_lt1 : ((2 - xSeq t) * (1 - xSeq t)) / 5 < 1 := by nlinarith
      change 0 ≤ xSeq t + (((2 - xSeq t) * (1 - xSeq t)) / 5) * (1 - xSeq t) ∧
        xSeq t + (((2 - xSeq t) * (1 - xSeq t)) / 5) * (1 - xSeq t) < 1
      constructor <;> nlinarith
  have hgap_eq : ∀ t, fwGap (grad (θ t)) (θ t) (θBar t) = (2 - xSeq t) * (1 - xSeq t) := by
    intro t
    rw [fwGap_def, WithLp.prod_inner_apply]
    simp [grad, θ, θBar]
    ring
  have hα_eq : ∀ t, α t = ((2 - xSeq t) * (1 - xSeq t)) / 5 := by
    intro t
    change alphaBar 1 CA (fwGap (grad (θ t)) (θ t) (θBar t)) = _
    rw [alphaBar_def, hgap_eq t, hD2, one_mul]
    rcases hx_bounds t with ⟨hx0, hx1⟩
    exact min_eq_right (by nlinarith)
  have hlip : ∀ x ∈ prodFeasible CA, ∀ y ∈ prodFeasible CA,
      ‖grad x - grad y‖ ≤ (1 : ℝ) * ‖x - y‖ := by
    intro x _ y _
    rw [one_mul]
    have hsq : ‖grad x - grad y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_block_sub_sq, norm_block_sub_sq]
      simp [grad]
    nlinarith [norm_nonneg (grad x - grad y), norm_nonneg (x - y)]
  have hblmo : ∀ t, IsBLMOOutput CA (grad (θ t)) (θ t) (θBar t) := by
    intro t
    rcases hx_bounds t with ⟨hx0, hx1⟩
    rw [isBLMOOutput_def]
    refine ⟨by simp [CA, θBar], ?_, by simp [θ, θBar], by intro y _; simp [grad, θ, θBar]⟩
    intro x hx
    simp only [CA, Set.mem_Icc] at hx
    simp only [grad, θ, θBar, RCLike.inner_apply, conj_trivial]
    nlinarith
  have hseq : IsCRVarProSeq CA grad θ θBar α := by
    rw [isCRVarProSeq_def]
    refine ⟨?_, hblmo, ?_, ?_⟩
    · simp [CA, θ, xSeq]
    · intro t
      rw [hα_eq t]
      rcases hx_bounds t with ⟨hx0, hx1⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro t
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      ext
      · simp [θ, θBar, hα_eq t, xSeq]
      · simp [θ, θBar]
  have hconv_CA : Convex ℝ CA := convex_Icc (-1 : ℝ) 1
  have hbdd_CA : Bornology.IsBounded CA := Metric.isBounded_Icc (-1 : ℝ) 1
  have hgrad_all : ∀ x ∈ prodFeasible CA, HasGradientAt f (grad x) x :=
    fun x _ ↦ hasGradientAt_block_quad 2 x
  have hdec : ∀ t, (1 / 2 : ℝ) * alphaBar 1 CA (fwGap (grad (θ t)) (θ t) (θBar t)) *
      fwGap (grad (θ t)) (θ t) (θBar t) ≤ f (θ t) - f (θ (t + 1)) := by
    intro t
    have hmem_t : θ t ∈ prodFeasible CA := hseq.mem_prodFeasible hconv_CA t
    have hcan := lemma_stepsize_canonical hconv_CA hbdd_CA zero_lt_one hgrad_all hlip
      hmem_t (hblmo t)
    have hupd_t : θ (t + 1) = θ t + α t • (θBar t - θ t) :=
      ((isCRVarProSeq_def ..).mp hseq).2.2.2 t
    rw [hupd_t]
    exact hcan.2.2
  refine ⟨θ, θBar, α, isCompact_Icc, hconv_CA, hbdd_CA, hgrad_all, hlip,
    fun x _ ↦ by positivity, hseq, fun _ ↦ rfl, hdec⟩

end CounterexampleAndNonvacuity

end

end Papers.arxiv_2606_23939
