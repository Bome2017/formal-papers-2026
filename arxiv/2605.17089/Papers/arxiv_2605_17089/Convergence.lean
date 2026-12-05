module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Tang, Kim-Chuan Toh, "A
   preconditioned augmented Lagrangian method for solving semidefinite programming problems",
   arXiv:2605.17089v1, https://arxiv.org/abs/2605.17089v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17089.Defs
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Global Convergence Analysis for the Preconditioned Augmented Lagrangian Method

This module proves the global KKT convergence of the preconditioned augmented Lagrangian method
(Algorithm 2) for general semidefinite programming problems (Tang and Toh, `arXiv:2605.17089v1`),
following the subdifferential decomposition and Lagrangian telescoping argument of Appendix A. All
proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_17089.convex_hasGradientAt_sub_le`: subgradient inequality for convex
  differentiable functions on a real Hilbert space.
- `Papers.arxiv_2605_17089.mem_erealSubdifferential_sdpgExtendedObj_iff`,
  `Papers.arxiv_2605_17089.mem_erealSubdifferential_sub_adjoint_iff`: product-space
  subdifferential decomposition for $g(X, y) = f(X) + \delta_{\mathbb{S}^\iota_+}(X) +
  \delta_{\mathcal{P}}(y)$ and $\partial_z g(z) - \mathcal{H}^*(\gamma)$.
- `Papers.arxiv_2605_17089.nonempty_subproblem_subdiff`,
  `Papers.arxiv_2605_17089.nonempty_kkt_subdiff`: nonemptiness guards for `Metric.infDist`.
- `Papers.arxiv_2605_17089.palmg_y_mem`, `Papers.arxiv_2605_17089.palmg_y_stationarity`,
  `Papers.arxiv_2605_17089.palmgSubproblemGrad_eq_dualSlack`,
  `Papers.arxiv_2605_17089.palmg_x_stationarity_dist`,
  `Papers.arxiv_2605_17089.palmg_exists_subdiff_residual`,
  `Papers.arxiv_2605_17089.palmg_dual_residual_tendsto_zero`: dual stationarity residuals.
- `Papers.arxiv_2605_17089.palmgLagrangian`,
  `Papers.arxiv_2605_17089.palmg_lagrangian_step_lower_bound`,
  `Papers.arxiv_2605_17089.palmg_telescoping_sum_bound`,
  `Papers.arxiv_2605_17089.palmg_primal_residual_tendsto_zero`: Lagrangian telescoping and
  primal residual convergence.
- `Papers.arxiv_2605_17089.palmg_kktResidual_tendsto_zero`: main convergence theorem showing
  that the combined KKT residual converges to zero.

## Source correspondence

Compiled source `SDPF+.tex` (`arXiv:2605.17089v1`):
- Section 2.4 & Appendix A (Theorem 1, Proof of Theorem 1, Eq. (24), Eq. (43)):
  subdifferential decomposition, Lagrangian telescoping, and `palmg_kktResidual_tendsto_zero`.

## Formalization notes

In `HasSummableSubproblemAccuracy` (Assumption 2, Eq. (23)), the adjoint operator
$\mathcal{A}^*$ is restored in front of $W^k(\mathcal{A}(X^{k+1})-b)$; see
`README.md#formalization-notes` and
`Papers.arxiv_2605_17089.counterexample_omitted_adjoint_assALMsub` in `Residuals.lean`.
-/

public section

namespace Papers.arxiv_2605_17089

open scoped InnerProductSpace Matrix Pointwise Topology

/-! ### Auxiliary helpers -/

private lemma mem_add_singleton_iff {G : Type*} [AddCommGroup G] {s : Set G} {a x : G} :
    x ∈ s + {a} ↔ x - a ∈ s := by
  simp only [Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, _, rfl, rfl⟩
    simpa using hu
  · intro h
    exact ⟨x - a, h, a, rfl, sub_add_cancel x a⟩

private lemma mem_sub_singleton_iff {G : Type*} [AddCommGroup G] {s : Set G} {a x : G} :
    x ∈ s - {a} ↔ x + a ∈ s := by
  simp only [Set.mem_sub, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, _, rfl, rfl⟩
    simpa using hu
  · intro h
    exact ⟨x + a, h, a, rfl, add_sub_cancel_right x a⟩

private lemma withLp_fst_toLp {α β : Type*} (a : α) (b : β) :
    WithLp.fst (WithLp.toLp 2 (a, b)) = a := rfl

private lemma withLp_snd_toLp {α β : Type*} (a : α) (b : β) :
    WithLp.snd (WithLp.toLp 2 (a, b)) = b := rfl

private lemma tendsto_directional_slope_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {gX X : E}
    (hg : HasGradientAt f gX X) (X' : E) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (X + t • (X' - X)) - f X))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gX, X' - X⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ X + t • (X' - X)) (X' - X) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (X' - X)).const_add X
  have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E gX) (X + (0 : ℝ) • (X' - X)) := by
    simpa using (hasGradientAt_iff_hasFDerivAt.mp hg)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (X + t • (X' - X))) ⟪gX, X' - X⟫_ℝ 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_gt ht
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
  simpa [smul_eq_mul] using htend

/-! ### Subdifferential decomposition -/

section SubdifferentialDecomposition

/-- Subgradient inequality for a convex differentiable function on a real Hilbert space:
$f(X) + \langle g_X, X' - X \rangle \le f(X')$. -/
theorem convex_hasGradientAt_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gX X : E}
    (hf : ConvexOn ℝ Set.univ f) (hg : HasGradientAt f gX X) (X' : E) :
    f X + ⟪gX, X' - X⟫_ℝ ≤ f X' := by
  have htend := tendsto_directional_slope_right hg X'
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (X + t • (X' - X)) - f X) ≤ f X' - f X := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hcomb : X + t • (X' - X) = (1 - t) • X + t • X' := by module
    have hconv := hf.2 (Set.mem_univ X) (Set.mem_univ X') (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hdiff : f (X + t • (X' - X)) - f X ≤ t * (f X' - f X) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  have hle : ⟪gX, X' - X⟫_ℝ ≤ f X' - f X := le_of_tendsto htend hev
  linarith

/-- Product-space subdifferential characterization for the extended-real objective
$g(X, y) = f(X) + \delta_{\mathbb{S}^\iota_+}(X) + \delta_{\mathcal{P}}(y)$. -/
theorem mem_erealSubdifferential_sdpgExtendedObj_iff
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    {f : Matrix.SymmFrobenius ι → ℝ} {P : Set (EuclideanSpace ℝ ρ)}
    {z w : SdpgPrimalSpace ι ρ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hz : z ∈ sdpgConeSet P) :
    w ∈ Optimization.erealSubdifferential (sdpgExtendedObj f P) z ↔
      WithLp.fst w ∈ Optimization.normalCone (ProperCone.psdCone ι : Set _) (WithLp.fst z) +
          {gradient f (WithLp.fst z)} ∧
        WithLp.snd w ∈ Optimization.normalCone P (WithLp.snd z) := by
  have hzX : WithLp.fst z ∈ ProperCone.psdCone ι := (mem_sdpgConeSet_iff.mp hz).1
  have hzy : WithLp.snd z ∈ P := (mem_sdpgConeSet_iff.mp hz).2
  rw [Optimization.mem_erealSubdifferential_iff, sdpgExtendedObj_of_mem hz]
  have hbot : (f (WithLp.fst z) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have htop : (f (WithLp.fst z) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  simp only [hbot, htop, ne_eq, not_false_eq_true, true_and]
  have hsub_iff :
      (∀ z' : SdpgPrimalSpace ι ρ,
        (f (WithLp.fst z) : EReal) + (⟪w, z' - z⟫_ℝ : EReal) ≤ sdpgExtendedObj f P z') ↔
      (∀ z' ∈ sdpgConeSet P,
        f (WithLp.fst z) + ⟪WithLp.fst w, WithLp.fst z' - WithLp.fst z⟫_ℝ +
          ⟪WithLp.snd w, WithLp.snd z' - WithLp.snd z⟫_ℝ ≤ f (WithLp.fst z')) := by
    constructor
    · intro h z' hz'
      have h' := h z'
      rw [sdpgExtendedObj_of_mem hz', ← EReal.coe_add, EReal.coe_le_coe_iff,
        WithLp.prod_inner_apply] at h'
      change f (WithLp.fst z) +
          (⟪WithLp.fst w, WithLp.fst z' - WithLp.fst z⟫_ℝ +
            ⟪WithLp.snd w, WithLp.snd z' - WithLp.snd z⟫_ℝ) ≤ f (WithLp.fst z') at h'
      linarith
    · intro h z'
      by_cases hz' : z' ∈ sdpgConeSet P
      · rw [sdpgExtendedObj_of_mem hz', ← EReal.coe_add, EReal.coe_le_coe_iff,
          WithLp.prod_inner_apply]
        have h' := h z' hz'
        change f (WithLp.fst z) +
            (⟪WithLp.fst w, WithLp.fst z' - WithLp.fst z⟫_ℝ +
              ⟪WithLp.snd w, WithLp.snd z' - WithLp.snd z⟫_ℝ) ≤ f (WithLp.fst z')
        linarith
      · rw [sdpgExtendedObj_of_notMem hz']
        exact le_top
  rw [hsub_iff, mem_add_singleton_iff, Optimization.mem_normalCone_iff,
    Optimization.mem_normalCone_iff]
  constructor
  · intro h
    refine ⟨⟨hzX, fun X' hX' ↦ ?_⟩, ⟨hzy, fun y' hy' ↦ ?_⟩⟩
    · have htend := tendsto_directional_slope_right (hf_diff (WithLp.fst z)).hasGradientAt X'
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ⟪WithLp.fst w, X' - WithLp.fst z⟫_ℝ ≤
            t⁻¹ * (f (WithLp.fst z + t • (X' - WithLp.fst z)) - f (WithLp.fst z)) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        have hXt : WithLp.fst z + t • (X' - WithLp.fst z) ∈ ProperCone.psdCone ι := by
          have hcomb : WithLp.fst z + t • (X' - WithLp.fst z) =
              (1 - t) • WithLp.fst z + t • X' := by module
          rw [hcomb]
          exact (ProperCone.psdCone ι).convex hzX hX' (sub_nonneg.mpr ht.2.le) ht.1.le
            (sub_add_cancel 1 t)
        have hzt : WithLp.toLp 2 (WithLp.fst z + t • (X' - WithLp.fst z), WithLp.snd z) ∈
            sdpgConeSet P := mem_sdpgConeSet_iff.mpr ⟨hXt, hzy⟩
        have hineq := h _ hzt
        simp only [withLp_fst_toLp, withLp_snd_toLp, add_sub_cancel_left, sub_self,
          inner_zero_right, add_zero, real_inner_smul_right] at hineq
        have hdiff : t * ⟪WithLp.fst w, X' - WithLp.fst z⟫_ℝ ≤
            f (WithLp.fst z + t • (X' - WithLp.fst z)) - f (WithLp.fst z) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
        rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
      have hle : ⟪WithLp.fst w, X' - WithLp.fst z⟫_ℝ ≤
          ⟪gradient f (WithLp.fst z), X' - WithLp.fst z⟫_ℝ := ge_of_tendsto htend hev
      rw [inner_sub_left]
      linarith
    · have hzt : WithLp.toLp 2 (WithLp.fst z, y') ∈ sdpgConeSet P :=
        mem_sdpgConeSet_iff.mpr ⟨hzX, hy'⟩
      have hineq := h _ hzt
      simp only [withLp_fst_toLp, withLp_snd_toLp, sub_self, inner_zero_right, add_zero] at hineq
      linarith
  · rintro ⟨⟨_, hX⟩, ⟨_, hy⟩⟩ z' hz'
    have h1 := hX (WithLp.fst z') (mem_sdpgConeSet_iff.mp hz').1
    have h2 := hy (WithLp.snd z') (mem_sdpgConeSet_iff.mp hz').2
    have h3 := convex_hasGradientAt_sub_le hf_conv (hf_diff (WithLp.fst z)).hasGradientAt
      (WithLp.fst z')
    rw [inner_sub_left] at h1
    linarith

/-- Product-space characterization of $\partial_z g(z) - \mathcal{H}^*(\gamma)$ in terms of
normal cones and the dual slack matrix. -/
theorem mem_erealSubdifferential_sub_adjoint_iff
    {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    {f : Matrix.SymmFrobenius ι → ℝ}
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ}
    {B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ}
    {P : Set (EuclideanSpace ℝ ρ)} {z : SdpgPrimalSpace ι ρ}
    {γ : SdpgDualSpace κ ρ} {v : SdpgPrimalSpace ι ρ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hz : z ∈ sdpgConeSet P) :
    v ∈ Optimization.erealSubdifferential (sdpgExtendedObj f P) z -
        {(sdpgLinearOp A B).adjoint γ} ↔
      WithLp.fst v ∈ Optimization.normalCone (ProperCone.psdCone ι : Set _) (WithLp.fst z) +
          {dualSlack f A B (WithLp.fst z) (WithLp.fst γ) (WithLp.snd γ)} ∧
        WithLp.snd v ∈ Optimization.normalCone P (WithLp.snd z) + {WithLp.snd γ} := by
  rw [mem_sub_singleton_iff, mem_erealSubdifferential_sdpgExtendedObj_iff hf_conv hf_diff hz,
    mem_add_singleton_iff, mem_add_singleton_iff, mem_add_singleton_iff,
    sdpgLinearOp_adjoint_apply, dualSlack_def]
  have hfst : WithLp.fst (v + WithLp.toLp 2
        (A.adjoint (WithLp.fst γ) + B.adjoint (WithLp.snd γ), -WithLp.snd γ)) -
      gradient f (WithLp.fst z) =
    WithLp.fst v - (gradient f (WithLp.fst z) - A.adjoint (WithLp.fst γ) -
      B.adjoint (WithLp.snd γ)) := by
    change WithLp.fst v + (A.adjoint (WithLp.fst γ) + B.adjoint (WithLp.snd γ)) -
      gradient f (WithLp.fst z) = _
    abel
  have hsnd : WithLp.snd (v + WithLp.toLp 2
        (A.adjoint (WithLp.fst γ) + B.adjoint (WithLp.snd γ), -WithLp.snd γ)) =
      WithLp.snd v - WithLp.snd γ := by
    change WithLp.snd v + -WithLp.snd γ = WithLp.snd v - WithLp.snd γ
    abel
  rw [hfst, hsnd]

/-- The subproblem subdifferential set appearing in `HasSummableSubproblemAccuracy` is always
nonempty, guarding `Metric.infDist` against empty-set totalization. -/
theorem nonempty_subproblem_subdiff {ι κ ρ τ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    [Fintype τ] (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (W : Matrix.SymmFrobenius κ) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) (R : Matrix ι τ ℝ) :
    (Optimization.erealSubdifferential
        (Optimization.erealIndicator (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
        (factorMatrix R) +
      {palmgSubproblemGrad f A b B P W β₁ β₂ lam mu (factorMatrix R)}).Nonempty := by
  rw [Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
  refine ⟨palmgSubproblemGrad f A b B P W β₁ β₂ lam mu (factorMatrix R), ?_⟩
  rw [mem_add_singleton_iff, sub_self]
  exact Optimization.zero_mem_normalCone (factorMatrix_mem_psdCone R)

/-- The shifted subdifferential set $\partial_z g(z) - \mathcal{H}^*(\gamma)$ is nonempty at
every point $z \in \mathcal{Q}$. -/
theorem nonempty_kkt_subdiff {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    {f : Matrix.SymmFrobenius ι → ℝ}
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ}
    {B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ}
    {P : Set (EuclideanSpace ℝ ρ)} {z : SdpgPrimalSpace ι ρ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hz : z ∈ sdpgConeSet P) (γ : SdpgDualSpace κ ρ) :
    (Optimization.erealSubdifferential (sdpgExtendedObj f P) z -
      {(sdpgLinearOp A B).adjoint γ}).Nonempty := by
  refine ⟨WithLp.toLp 2
      (dualSlack f A B (WithLp.fst z) (WithLp.fst γ) (WithLp.snd γ), WithLp.snd γ), ?_⟩
  rw [mem_erealSubdifferential_sub_adjoint_iff hf_conv hf_diff hz]
  refine ⟨?_, ?_⟩
  · change dualSlack f A B (WithLp.fst z) (WithLp.fst γ) (WithLp.snd γ) ∈ _
    rw [mem_add_singleton_iff, sub_self]
    exact Optimization.zero_mem_normalCone (mem_sdpgConeSet_iff.mp hz).1
  · change WithLp.snd γ ∈ _
    rw [mem_add_singleton_iff, sub_self]
    exact Optimization.zero_mem_normalCone (mem_sdpgConeSet_iff.mp hz).2

end SubdifferentialDecomposition

/-! ### Convergence analysis of the preconditioned ALM -/

section ConvergenceAnalysis

variable {ι κ ρ τ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype τ]
variable {f : Matrix.SymmFrobenius ι → ℝ}
  {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
  {B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ} {P : Set (EuclideanSpace ℝ ρ)}
  {β₁ β₂ σ : ℝ} {W : ℕ → Matrix.SymmFrobenius κ}
  {R : ℕ → Matrix ι τ ℝ} {y : ℕ → EuclideanSpace ℝ ρ}
  {lam : ℕ → EuclideanSpace ℝ κ} {mu : ℕ → EuclideanSpace ℝ ρ} {ε : ℕ → ℝ}

/-- Every updated slack iterate $y^{k+1}$ of the preconditioned ALM belongs to $\mathcal{P}$. -/
theorem palmg_y_mem (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu) (k : ℕ) :
    y (k + 1) ∈ P := by
  rw [isPALMGSequence_def] at hAlg
  rw [(hAlg k).1]
  exact Optimization.metricProj_mem hP_ne hP_closed hP_conv _

/-- Exact stationarity in the slack variable $y^{k+1}$:
$0 \in N_{\mathcal{P}}(y^{k+1}) + \{\mu^{k+1}\}$. -/
theorem palmg_y_stationarity (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) (hβ₂ : 0 < β₂)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu) (k : ℕ) :
    (0 : EuclideanSpace ℝ ρ) ∈ Optimization.normalCone P (y (k + 1)) + {mu (k + 1)} := by
  have hyP : y (k + 1) ∈ P := palmg_y_mem hP_ne hP_closed hP_conv hAlg k
  rw [isPALMGSequence_def] at hAlg
  obtain ⟨hy_eq, _, hmu_eq⟩ := hAlg k
  rw [mem_add_singleton_iff, zero_sub, Optimization.mem_normalCone_iff]
  refine ⟨hyP, fun y' hy' ↦ ?_⟩
  set u := B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k
  have hneg : -mu (k + 1) = β₂ • (u - Optimization.metricProj P u) := by
    rw [hmu_eq, ← smul_neg, neg_sub]
  rw [hneg, hy_eq, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hβ₂.le
    (Optimization.inner_sub_metricProj_le_zero hP_ne hP_closed hP_conv u hy')

/-- Under the dual updates of the preconditioned ALM, the subproblem gradient term coincides
with the dual slack matrix at the updated multipliers $(\lambda^{k+1}, \mu^{k+1})$. -/
theorem palmgSubproblemGrad_eq_dualSlack
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu) (k : ℕ) :
    palmgSubproblemGrad f A b B P (W k) β₁ β₂ (lam k) (mu k) (factorMatrix (R (k + 1))) =
      dualSlack f A B (factorMatrix (R (k + 1))) (lam (k + 1)) (mu (k + 1)) := by
  rw [isPALMGSequence_def] at hAlg
  obtain ⟨_, hlam_eq, hmu_eq⟩ := hAlg k
  rw [palmgSubproblemGrad_def, dualSlack_def, hlam_eq, hmu_eq]
  simp only [map_sub, map_smul, smul_sub]
  abel

/-- Approximate stationarity in the matrix variable $X^{k+1} = R^{k+1}(R^{k+1})^\top$:
$\mathrm{dist}(0, N_{\mathbb{S}^\iota_+}(X^{k+1}) + \{S^{k+1}\}) < \varepsilon_k$. -/
theorem palmg_x_stationarity_dist
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (hAcc : HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε) (k : ℕ) :
    Metric.infDist (0 : Matrix.SymmFrobenius ι)
        (Optimization.normalCone (ProperCone.psdCone ι : Set _) (factorMatrix (R (k + 1))) +
          {dualSlack f A B (factorMatrix (R (k + 1))) (lam (k + 1)) (mu (k + 1))}) <
      ε k := by
  rw [hasSummableSubproblemAccuracy_def] at hAcc
  have hk := hAcc.2.2 k
  rw [Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    palmgSubproblemGrad_eq_dualSlack hAlg k] at hk
  exact hk

/-- Existence of a subdifferential residual $v^{k+1} \in \partial_z g(z^{k+1}) -
\mathcal{H}^*(\gamma^{k+1})$ with $\lVert v^{k+1} \rVert_2 < \varepsilon_k$. -/
theorem palmg_exists_subdiff_residual
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hβ₂ : 0 < β₂)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (hAcc : HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε) (k : ℕ) :
    ∃ v : SdpgPrimalSpace ι ρ,
      v ∈ Optimization.erealSubdifferential (sdpgExtendedObj f P)
            (palmgPrimalIterate R y (k + 1)) -
          {(sdpgLinearOp A B).adjoint (palmgDualIterate lam mu (k + 1))} ∧
        ‖v‖ < ε k := by
  have hdist := palmg_x_stationarity_dist hAlg hAcc k
  have hne : (Optimization.normalCone (ProperCone.psdCone ι : Set _) (factorMatrix (R (k + 1))) +
      {dualSlack f A B (factorMatrix (R (k + 1))) (lam (k + 1)) (mu (k + 1))}).Nonempty := by
    refine ⟨dualSlack f A B (factorMatrix (R (k + 1))) (lam (k + 1)) (mu (k + 1)), ?_⟩
    rw [mem_add_singleton_iff, sub_self]
    exact Optimization.zero_mem_normalCone (factorMatrix_mem_psdCone _)
  obtain ⟨v₁, hv₁, hnorm₁⟩ := (Metric.infDist_lt_iff hne).mp hdist
  refine ⟨WithLp.toLp 2 (v₁, (0 : EuclideanSpace ℝ ρ)), ?_, ?_⟩
  · have hz_mem : palmgPrimalIterate R y (k + 1) ∈ sdpgConeSet P := by
      rw [mem_sdpgConeSet_iff, palmgPrimalIterate_fst, palmgPrimalIterate_snd]
      exact ⟨factorMatrix_mem_psdCone _, palmg_y_mem hP_ne hP_closed hP_conv hAlg k⟩
    rw [mem_erealSubdifferential_sub_adjoint_iff hf_conv hf_diff hz_mem,
      palmgPrimalIterate_fst, palmgPrimalIterate_snd,
      palmgDualIterate_fst, palmgDualIterate_snd]
    exact ⟨hv₁, palmg_y_stationarity hP_ne hP_closed hP_conv hβ₂ hAlg k⟩
  · have hv_norm : ‖WithLp.toLp 2 (v₁, (0 : EuclideanSpace ℝ ρ))‖ = ‖v₁‖ := by
      have hsq : ‖WithLp.toLp 2 (v₁, (0 : EuclideanSpace ℝ ρ))‖ ^ 2 = ‖v₁‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (v₁, (0 : EuclideanSpace ℝ ρ))), norm_nonneg v₁]
    rw [hv_norm]
    simpa [dist_zero_left] using hnorm₁

/-- The dual KKT residual $\mathrm{dist}(0, \partial_z g(z^k) - \mathcal{H}^*(\gamma^k))$
converges to zero. -/
theorem palmg_dual_residual_tendsto_zero
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P) (hβ₂ : 0 < β₂)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (hAcc : HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε) :
    Filter.Tendsto
      (fun k ↦ Metric.infDist (0 : SdpgPrimalSpace ι ρ)
        (Optimization.erealSubdifferential (sdpgExtendedObj f P) (palmgPrimalIterate R y k) -
          {(sdpgLinearOp A B).adjoint (palmgDualIterate lam mu k)}))
      Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hε_sum : Summable ε := by
    rw [hasSummableSubproblemAccuracy_def] at hAcc
    exact hAcc.2.1
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hε_sum.tendsto_atTop_zero
  obtain ⟨v, hv, hvn⟩ := palmg_exists_subdiff_residual hf_conv hf_diff hP_ne hP_closed hP_conv
    hβ₂ hAlg hAcc k
  calc
    Metric.infDist (0 : SdpgPrimalSpace ι ρ)
        (Optimization.erealSubdifferential (sdpgExtendedObj f P)
            (palmgPrimalIterate R y (k + 1)) -
          {(sdpgLinearOp A B).adjoint (palmgDualIterate lam mu (k + 1))})
      ≤ dist (0 : SdpgPrimalSpace ι ρ) v := Metric.infDist_le_dist_of_mem hv
    _ = ‖v‖ := dist_zero_left v
    _ ≤ ε k := hvn.le

/-- Finite-valued Lagrangian $L_k = f(X^k) - \langle \gamma^k, \mathcal{H}(z^k) - c \rangle$
evaluated along the iterates of the preconditioned ALM. -/
noncomputable def palmgLagrangian
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ)
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) : ℝ :=
  f (factorMatrix (R k)) -
    ⟪palmgDualIterate lam mu k, sdpgLinearOp A B (palmgPrimalIterate R y k) - sdpgRhs b⟫_ℝ

/-- Definitional unfolding of `palmgLagrangian`. -/
theorem palmgLagrangian_def
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ)
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    palmgLagrangian f A b B R y lam mu k =
      f (factorMatrix (R k)) -
        ⟪palmgDualIterate lam mu k,
          sdpgLinearOp A B (palmgPrimalIterate R y k) - sdpgRhs b⟫_ℝ := by rfl

/-- One-step Lagrangian lower bound driven by the preconditioned dual updates and the
subdifferential residual at iterate $k + 1$. -/
theorem palmg_lagrangian_step_lower_bound [DecidableEq κ]
    (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hW : ∀ k : ℕ, ((W k).toMatrix - σ • (1 : Matrix κ κ ℝ)).PosSemidef)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (k : ℕ) {v : SdpgPrimalSpace ι ρ}
    (hv : v ∈ Optimization.erealSubdifferential (sdpgExtendedObj f P)
        (palmgPrimalIterate R y (k + 1)) -
      {(sdpgLinearOp A B).adjoint (palmgDualIterate lam mu (k + 1))}) :
    palmgLagrangian f A b B R y lam mu (k + 1) +
        β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
        β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 +
        ⟪v, palmgPrimalIterate R y (k + 2) - palmgPrimalIterate R y (k + 1)⟫_ℝ ≤
      palmgLagrangian f A b B R y lam mu (k + 2) := by
  have hz1 : palmgPrimalIterate R y (k + 1) ∈ sdpgConeSet P := by
    rw [mem_sdpgConeSet_iff, palmgPrimalIterate_fst, palmgPrimalIterate_snd]
    exact ⟨factorMatrix_mem_psdCone _, palmg_y_mem hP_ne hP_closed hP_conv hAlg k⟩
  have hz2 : palmgPrimalIterate R y (k + 2) ∈ sdpgConeSet P := by
    rw [mem_sdpgConeSet_iff, palmgPrimalIterate_fst, palmgPrimalIterate_snd]
    exact ⟨factorMatrix_mem_psdCone _, palmg_y_mem hP_ne hP_closed hP_conv hAlg (k + 1)⟩
  rw [mem_sub_singleton_iff, Optimization.mem_erealSubdifferential_iff] at hv
  have hsub := hv.2.2 (palmgPrimalIterate R y (k + 2))
  rw [sdpgExtendedObj_of_mem hz1, sdpgExtendedObj_of_mem hz2, ← EReal.coe_add,
    EReal.coe_le_coe_iff, palmgPrimalIterate_fst, palmgPrimalIterate_fst, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, map_sub] at hsub
  have hinner_diff :
      ⟪palmgDualIterate lam mu (k + 1),
          sdpgLinearOp A B (palmgPrimalIterate R y (k + 2)) -
            sdpgLinearOp A B (palmgPrimalIterate R y (k + 1))⟫_ℝ -
        ⟪palmgDualIterate lam mu (k + 2),
          sdpgLinearOp A B (palmgPrimalIterate R y (k + 2)) - sdpgRhs b⟫_ℝ +
        ⟪palmgDualIterate lam mu (k + 1),
          sdpgLinearOp A B (palmgPrimalIterate R y (k + 1)) - sdpgRhs b⟫_ℝ =
      ⟪palmgDualIterate lam mu (k + 1) - palmgDualIterate lam mu (k + 2),
        sdpgLinearOp A B (palmgPrimalIterate R y (k + 2)) - sdpgRhs b⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hdual_step :
      β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
        β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 ≤
      ⟪palmgDualIterate lam mu (k + 1) - palmgDualIterate lam mu (k + 2),
        sdpgLinearOp A B (palmgPrimalIterate R y (k + 2)) - sdpgRhs b⟫_ℝ := by
    rw [isPALMGSequence_def] at hAlg
    obtain ⟨hy2, hlam2, hmu2⟩ := hAlg (k + 1)
    rw [WithLp.prod_inner_apply]
    change β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
        β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 ≤
      ⟪WithLp.fst (palmgDualIterate lam mu (k + 1)) - WithLp.fst (palmgDualIterate lam mu (k + 2)),
          WithLp.fst (sdpgLinearOp A B (palmgPrimalIterate R y (k + 2))) -
            WithLp.fst (sdpgRhs b : SdpgDualSpace κ ρ)⟫_ℝ +
        ⟪WithLp.snd (palmgDualIterate lam mu (k + 1)) -
            WithLp.snd (palmgDualIterate lam mu (k + 2)),
          WithLp.snd (sdpgLinearOp A B (palmgPrimalIterate R y (k + 2))) -
            WithLp.snd (sdpgRhs b : SdpgDualSpace κ ρ)⟫_ℝ
    simp only [palmgDualIterate_fst, palmgDualIterate_snd, sdpgLinearOp_fst, sdpgLinearOp_snd,
      sdpgRhs_fst, sdpgRhs_snd, palmgPrimalIterate_fst, palmgPrimalIterate_snd, sub_zero]
    have hlam_diff : lam (k + 1) - lam (k + 2) =
        β₁ • symmMulVec (W (k + 1)) (A (factorMatrix (R (k + 2))) - b) := by
      rw [hlam2]; abel
    have hmu_diff : mu (k + 1) - mu (k + 2) =
        β₂ • (B (factorMatrix (R (k + 2))) - y (k + 2)) := by
      have h1 : mu (k + 2) = β₂ • (y (k + 2) - B (factorMatrix (R (k + 2)))) + mu (k + 1) := by
        rw [hmu2, ← hy2, smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hβ₂.ne', one_smul]
        abel
      rw [h1, smul_sub, smul_sub]
      abel
    have hterm1 : β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 ≤
        ⟪lam (k + 1) - lam (k + 2), A (factorMatrix (R (k + 2))) - b⟫_ℝ := by
      rw [hlam_diff, real_inner_smul_left, real_inner_comm, ← weightedNormSq_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_norm_sq_le_weightedNormSq (hW (k + 1)) _) hβ₁.le
    have hterm2 : β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 =
        ⟪mu (k + 1) - mu (k + 2), B (factorMatrix (R (k + 2))) - y (k + 2)⟫_ℝ := by
      rw [hmu_diff, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  rw [palmgLagrangian_def, palmgLagrangian_def]
  linarith

private lemma palmg_lagrangian_upper_bound
    (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    {zStar : SdpgPrimalSpace ι ρ} (hzStar : zStar ∈ sdpgConeSet P)
    (hHStar : sdpgLinearOp A B zStar = sdpgRhs b) (K : ℕ) {vK : SdpgPrimalSpace ι ρ}
    (hvK : vK ∈ Optimization.erealSubdifferential (sdpgExtendedObj f P)
        (palmgPrimalIterate R y (K + 1)) -
      {(sdpgLinearOp A B).adjoint (palmgDualIterate lam mu (K + 1))}) :
    palmgLagrangian f A b B R y lam mu (K + 1) +
      ⟪vK, zStar - palmgPrimalIterate R y (K + 1)⟫_ℝ ≤ f (WithLp.fst zStar) := by
  have hzK : palmgPrimalIterate R y (K + 1) ∈ sdpgConeSet P := by
    rw [mem_sdpgConeSet_iff, palmgPrimalIterate_fst, palmgPrimalIterate_snd]
    exact ⟨factorMatrix_mem_psdCone _, palmg_y_mem hP_ne hP_closed hP_conv hAlg K⟩
  rw [mem_sub_singleton_iff, Optimization.mem_erealSubdifferential_iff] at hvK
  have hsub := hvK.2.2 zStar
  rw [sdpgExtendedObj_of_mem hzK, sdpgExtendedObj_of_mem hzStar, ← EReal.coe_add,
    EReal.coe_le_coe_iff, palmgPrimalIterate_fst, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, map_sub, hHStar] at hsub
  have hneg : ⟪palmgDualIterate lam mu (K + 1),
      sdpgRhs b - sdpgLinearOp A B (palmgPrimalIterate R y (K + 1))⟫_ℝ =
    -⟪palmgDualIterate lam mu (K + 1),
      sdpgLinearOp A B (palmgPrimalIterate R y (K + 1)) - sdpgRhs b⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [palmgLagrangian_def]
  linarith

private lemma neg_inner_sub_le_of_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u a b : E} {c A B : ℝ}
    (hu : ‖u‖ ≤ c) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    -⟪u, a - b⟫_ℝ ≤ c * (A + B) := by
  have hc : 0 ≤ c := le_trans (norm_nonneg u) hu
  have h1 : ‖a - b‖ ≤ A + B := le_trans (norm_sub_le a b) (add_le_add ha hb)
  calc
    -⟪u, a - b⟫_ℝ = ⟪-u, a - b⟫_ℝ := (inner_neg_left u (a - b)).symm
    _ ≤ ‖-u‖ * ‖a - b‖ := real_inner_le_norm (-u) (a - b)
    _ = ‖u‖ * ‖a - b‖ := by rw [norm_neg]
    _ ≤ c * (A + B) := mul_le_mul hu h1 (norm_nonneg (a - b)) hc

/-- Telescoping partial-sum bound on the squared primal residuals over the first $K$ steps. -/
theorem palmg_telescoping_sum_bound [DecidableEq κ]
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hW : ∀ k : ℕ, ((W k).toMatrix - σ • (1 : Matrix κ κ ℝ)).PosSemidef)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (hAcc : HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε)
    {zStar : SdpgPrimalSpace ι ρ} (hzStar : zStar ∈ sdpgConeSet P)
    (hHStar : sdpgLinearOp A B zStar = sdpgRhs b)
    {M : ℝ} (hM_bound : ∀ k : ℕ, ‖palmgPrimalIterate R y k‖ < M) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        (β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
          β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2) ≤
      f (WithLp.fst zStar) - palmgLagrangian f A b B R y lam mu 1 +
        ε K * (‖zStar‖ + M) + 2 * M * ∑ k ∈ Finset.range K, ε k := by
  have hP_ne : P.Nonempty := ⟨WithLp.snd zStar, (mem_sdpgConeSet_iff.mp hzStar).2⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice
    (fun k ↦ palmg_exists_subdiff_residual hf_conv hf_diff hP_ne hP_closed hP_conv hβ₂ hAlg hAcc k)
  have hstep : ∀ k : ℕ,
      β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
          β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 +
          ⟪v k, palmgPrimalIterate R y (k + 2) - palmgPrimalIterate R y (k + 1)⟫_ℝ ≤
        palmgLagrangian f A b B R y lam mu (k + 2) -
          palmgLagrangian f A b B R y lam mu (k + 1) := fun k ↦ by
    linarith [palmg_lagrangian_step_lower_bound hP_ne hP_closed hP_conv hβ₁ hβ₂ hW hAlg k (hv k).1]
  have hsum_step :
      ∑ k ∈ Finset.range K,
          (β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
            β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2) +
        ∑ k ∈ Finset.range K,
          ⟪v k, palmgPrimalIterate R y (k + 2) - palmgPrimalIterate R y (k + 1)⟫_ℝ ≤
      palmgLagrangian f A b B R y lam mu (K + 1) -
        palmgLagrangian f A b B R y lam mu 1 := by
    rw [← Finset.sum_add_distrib]
    have hle := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hstep k
    have htel : ∑ k ∈ Finset.range K,
        (palmgLagrangian f A b B R y lam mu (k + 2) -
          palmgLagrangian f A b B R y lam mu (k + 1)) =
      palmgLagrangian f A b B R y lam mu (K + 1) -
        palmgLagrangian f A b B R y lam mu 1 := by
      simpa using Finset.sum_range_sub
        (fun k ↦ palmgLagrangian f A b B R y lam mu (k + 1)) K
    linarith
  have hupper := palmg_lagrangian_upper_bound hP_ne hP_closed hP_conv hAlg hzStar hHStar K (hv K).1
  have hcs_K : -⟪v K, zStar - palmgPrimalIterate R y (K + 1)⟫_ℝ ≤ ε K * (‖zStar‖ + M) :=
    neg_inner_sub_le_of_bounds (hv K).2.le le_rfl (hM_bound (K + 1)).le
  have hcs_sum :
      -∑ k ∈ Finset.range K,
          ⟪v k, palmgPrimalIterate R y (k + 2) - palmgPrimalIterate R y (k + 1)⟫_ℝ ≤
        2 * M * ∑ k ∈ Finset.range K, ε k := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := neg_inner_sub_le_of_bounds (hv k).2.le (hM_bound (k + 2)).le (hM_bound (k + 1)).le
    linarith
  linarith

/-- The primal feasibility residual $\lVert \mathcal{H}(z^k) - c \rVert_2$ converges to zero. -/
theorem palmg_primal_residual_tendsto_zero [DecidableEq κ]
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hσ : 0 < σ)
    (hW : ∀ k : ℕ, ((W k).toMatrix - σ • (1 : Matrix κ κ ℝ)).PosSemidef)
    (hFeas : HasSDPGFeasible A b B P)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (hAcc : HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε)
    (hBdd : Bornology.IsBounded (Set.range (palmgPrimalIterate R y))) :
    Filter.Tendsto
      (fun k ↦ ‖sdpgLinearOp A B (palmgPrimalIterate R y k) - sdpgRhs b‖)
      Filter.atTop (nhds 0) := by
  rw [hasSDPGFeasible_def] at hFeas
  obtain ⟨zStar, hzStar, hHStar⟩ := hFeas
  obtain ⟨r, hr⟩ := hBdd.subset_ball 0
  set M := max r 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hM_bound : ∀ k : ℕ, ‖palmgPrimalIterate R y k‖ < M := by
    intro k
    have hk : palmgPrimalIterate R y k ∈ Metric.ball (0 : SdpgPrimalSpace ι ρ) r :=
      hr ⟨k, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hk
    exact lt_of_lt_of_le hk (le_max_left r 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := by
    rw [hasSummableSubproblemAccuracy_def] at hAcc
    exact hAcc.1
  have hε_sum : Summable ε := by
    rw [hasSummableSubproblemAccuracy_def] at hAcc
    exact hAcc.2.1
  let term : ℕ → ℝ := fun k ↦
    β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 +
      β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦
    add_nonneg (mul_nonneg (mul_nonneg hβ₁.le hσ.le) (sq_nonneg _))
      (mul_nonneg hβ₂.le (sq_nonneg _))
  have hterm_sum : Summable term := by
    refine summable_of_sum_range_le hterm_nonneg
      (c := f (WithLp.fst zStar) - palmgLagrangian f A b B R y lam mu 1 +
        (∑' k, ε k) * (‖zStar‖ + M) + 2 * M * (∑' k, ε k)) fun K ↦ ?_
    have htele := palmg_telescoping_sum_bound hf_conv hf_diff hP_closed hP_conv hβ₁ hβ₂ hW
      hAlg hAcc hzStar hHStar hM_bound K
    have hK_le : ε K ≤ ∑' k, ε k := hε_sum.le_tsum K fun k _ ↦ (hε_pos k).le
    have hsum_le : ∑ k ∈ Finset.range K, ε k ≤ ∑' k, ε k :=
      hε_sum.sum_le_tsum (Finset.range K) fun k _ ↦ (hε_pos k).le
    have h1 : ε K * (‖zStar‖ + M) ≤ (∑' k, ε k) * (‖zStar‖ + M) :=
      mul_le_mul_of_nonneg_right hK_le (add_nonneg (norm_nonneg _) hM_pos.le)
    have h2 : 2 * M * ∑ k ∈ Finset.range K, ε k ≤ 2 * M * ∑' k, ε k :=
      mul_le_mul_of_nonneg_left hsum_le (by linarith)
    linarith
  have hterm_zero : Filter.Tendsto term Filter.atTop (nhds 0) := hterm_sum.tendsto_atTop_zero
  set c := min (β₁ * σ) β₂
  have hc_pos : 0 < c := lt_min (mul_pos hβ₁ hσ) hβ₂
  have hsq_zero : Filter.Tendsto
      (fun k ↦ ‖sdpgLinearOp A B (palmgPrimalIterate R y (k + 2)) - sdpgRhs b‖ ^ 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hterm_zero.div_const c)
    rw [le_div_iff₀ hc_pos, norm_sdpgLinearOp_sub_sdpgRhs_sq, palmgPrimalIterate_fst,
      palmgPrimalIterate_snd, add_mul]
    have h1 : ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 * c ≤
        β₁ * σ * ‖A (factorMatrix (R (k + 2))) - b‖ ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 * c ≤
        β₂ * ‖B (factorMatrix (R (k + 2))) - y (k + 2)‖ ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    exact add_le_add h1 h2
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end ConvergenceAnalysis

/-- Global KKT convergence of the preconditioned augmented Lagrangian method: under primal
feasibility, summable subproblem accuracy, uniform lower Loewner bounds $W^k \succeq \sigma I$,
and boundedness of primal iterates, the combined KKT residual converges to zero. -/
theorem palmg_kktResidual_tendsto_zero
    {ι κ ρ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [Fintype τ]
    {f : Matrix.SymmFrobenius ι → ℝ}
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
    {B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ} {P : Set (EuclideanSpace ℝ ρ)}
    {β₁ β₂ σ : ℝ} {W : ℕ → Matrix.SymmFrobenius κ}
    {R : ℕ → Matrix ι τ ℝ} {y : ℕ → EuclideanSpace ℝ ρ}
    {lam : ℕ → EuclideanSpace ℝ κ} {mu : ℕ → EuclideanSpace ℝ ρ} {ε : ℕ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hσ : 0 < σ)
    (hW : ∀ k : ℕ, ((W k).toMatrix - σ • (1 : Matrix κ κ ℝ)).PosSemidef)
    (hFeas : HasSDPGFeasible A b B P)
    (hAlg : IsPALMGSequence A b B P β₁ β₂ W R y lam mu)
    (hAcc : HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε)
    (hBdd : Bornology.IsBounded (Set.range (palmgPrimalIterate R y))) :
    Filter.Tendsto
      (fun k ↦ kktResidual f A b B P (palmgPrimalIterate R y k) (palmgDualIterate lam mu k))
      Filter.atTop (nhds 0) := by
  have hP_ne : P.Nonempty := by
    rw [hasSDPGFeasible_def] at hFeas
    obtain ⟨zStar, hzStar, _⟩ := hFeas
    exact ⟨WithLp.snd zStar, (mem_sdpgConeSet_iff.mp hzStar).2⟩
  have hdual := palmg_dual_residual_tendsto_zero hf_conv hf_diff hP_ne hP_closed hP_conv hβ₂
    hAlg hAcc
  have hprimal := palmg_primal_residual_tendsto_zero hf_conv hf_diff hP_closed hP_conv hβ₁ hβ₂
    hσ hW hFeas hAlg hAcc hBdd
  have hmax := hdual.max hprimal
  simpa [kktResidual_def, max_self] using hmax

end Papers.arxiv_2605_17089
