module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shuting Wu, Karl H. Johansson,
   Apostolos I. Rikos, "CADMM-Prox: A Bi-level Consensus ADMM for Non-smooth Non-convex
   Distributed Consensus Optimization", arXiv:2607.17495, https://arxiv.org/abs/2607.17495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Convex.Strong

/-!
# Problem Formulation and Proximal Regularization for CADMM-Prox

Core definitions and convexity properties for the non-smooth, non-convex distributed consensus
optimization problem and its strongly convex proximal surrogate from Sections II, III, and IV of
Du, Wu, Johansson, and Rikos (`arXiv:2607.17495`).

## Main declarations

- `proxRegFun`: quadratic proximal regularization $F^z(x) = f(x) + \frac{\gamma}{2}\|x - z\|^2$.
- `isWeaklyConvex_iff_subgradient_le`: equivalence of `NonsmoothOptimization.IsWeaklyConvex α f`
  and the global subgradient inequality with modulus `α`.
- `strongConvexOn_proxRegFun`, `strictConvexOn_proxRegFun`, `geodesicallyConvex_proxRegFun`:
  `(γ - α)`-strong convexity, strict convexity, and geodesic convexity of `proxRegFun f γ z`.
- `consensusObj`, `distConsensusObj`, `IsConsensus`, `surrogateMerit`, `surrogateMinimizer`:
  objectives **P1** and **P2**, global merit function $\Phi(z, y)$, and unique surrogate minimizer.
- `Assumptions`: standing assumptions of Assumption 1 (closedness, properness, `α`-semi-convexity,
  lower boundedness, and `0 < α < γ`).
- `consensusAugLagrangian`: augmented Lagrangian $\mathcal{L}(x, y, \lambda)$ for **P1**.

## Source correspondence

Anchored to `arxiv_version.tex`:
- `\label{eq:semi-convex}`: `isWeaklyConvex_iff_subgradient_le`, `subgradient_le_of_isWeaklyConvex`.
- `\label{eq: convex}`: `proxRegFun`, `strongConvexOn_proxRegFun`, `strictConvexOn_proxRegFun`.
- `\label{eq: DC0}`, `\label{eq: DC}`: `consensusObj`, `distConsensusObj`, `IsConsensus`,
  `isMinOn_consensusObj_iff_isConstrainedMin`.
- `\label{eq: Convex DC}`, `\label{eq: global function2}`:
  `surrogateMerit`, `surrogateMerit_self`, `surrogateMerit_eq_consensusObj_add`,
  `surrogateMinimizer`, `existsUnique_isMinOn_surrogateMerit`.
- `\label{eq: AL}`: `consensusAugLagrangian`.
- `\label{ass}`: `Assumptions`, `assumptions_iff`.

## Formalization Notes

Equation (1) (`\label{eq:semi-convex}`, `arxiv_version.tex:217`) prints `\frac{\gamma}{2}` in
place of `\frac{\alpha}{2}` in the subgradient inequality for an `α`-semi-convex function; see
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_17495

/-! ### Proximal Regularization and `α`-Semi-Convexity -/

section ProxRegDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic proximal regularization $F^z(x) = f(x) + \frac{\gamma}{2}\|x - z\|^2$. -/
@[expose] noncomputable def proxRegFun (f : E → ℝ) (γ : ℝ) (z x : E) : ℝ :=
  f x + (γ / 2) * ‖x - z‖ ^ 2

/-- Definitional unfolding of `proxRegFun`. -/
theorem proxRegFun_def (f : E → ℝ) (γ : ℝ) (z x : E) :
    proxRegFun f γ z x = f x + (γ / 2) * ‖x - z‖ ^ 2 :=
  rfl

/-- Evaluating `proxRegFun f γ z` at the center `x = z` recovers `f z`. -/
@[simp]
theorem proxRegFun_self (f : E → ℝ) (γ : ℝ) (z : E) :
    proxRegFun f γ z z = f z := by
  simp [proxRegFun_def]

/-- Lower semicontinuity of `proxRegFun f γ z` when `f` is lower semicontinuous. -/
theorem lowerSemicontinuous_proxRegFun {f : E → ℝ} (hf : LowerSemicontinuous f)
    (γ : ℝ) (z : E) : LowerSemicontinuous (proxRegFun f γ z) :=
  hf.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).lowerSemicontinuous

end ProxRegDefs

section SemiConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic decomposition separating the quadratic shift `x ↦ f x + (α / 2) * ‖x‖ ^ 2`
from the affine and `(γ - α)`-strong-convex terms in `proxRegFun f γ z x`. -/
theorem proxRegFun_sub_half_norm_sq (f : E → ℝ) (α γ : ℝ) (z x : E) :
    proxRegFun f γ z x - ((γ - α) / 2) * ‖x‖ ^ 2 =
      (f x + (α / 2) * ‖x‖ ^ 2) + (-(γ * ⟪x, z⟫) + (γ / 2) * ‖z‖ ^ 2) := by
  rw [proxRegFun_def, norm_sub_sq_real]
  ring

/-- If `f` is `α`-semi-convex (`NonsmoothOptimization.IsWeaklyConvex α f`), then
`proxRegFun f γ z` is `(γ - α)`-strongly convex on `Set.univ` for every `z : E`. -/
theorem strongConvexOn_proxRegFun {f : E → ℝ} {α : ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex α f) (γ : ℝ) (z : E) :
    StrongConvexOn Set.univ (γ - α) (proxRegFun f γ z) := by
  rw [strongConvexOn_iff_convex]
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ f x + (α / 2) * ‖x‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.mp hf
  have haff : ConvexOn ℝ Set.univ (fun x : E ↦ -(γ * ⟪x, z⟫) + (γ / 2) * ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    calc
      -(γ * (a * ⟪x, z⟫ + b * ⟪y, z⟫)) + (γ / 2) * ‖z‖ ^ 2
        = a * (-(γ * ⟪x, z⟫) + (γ / 2) * ‖z‖ ^ 2) +
            b * (-(γ * ⟪y, z⟫) + (γ / 2) * ‖z‖ ^ 2) +
            (1 - (a + b)) * ((γ / 2) * ‖z‖ ^ 2) := by ring
      _ ≤ a * (-(γ * ⟪x, z⟫) + (γ / 2) * ‖z‖ ^ 2) +
            b * (-(γ * ⟪y, z⟫) + (γ / 2) * ‖z‖ ^ 2) := by rw [hab]; simp
  convert hconv.add haff using 1
  ext x
  exact proxRegFun_sub_half_norm_sq f α γ z x

/-- When `f` is `α`-semi-convex and `α < γ`, `proxRegFun f γ z` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_proxRegFun {f : E → ℝ} {α γ : ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex α f) (hαγ : α < γ) (z : E) :
    StrictConvexOn ℝ Set.univ (proxRegFun f γ z) :=
  (strongConvexOn_proxRegFun hf γ z).strictConvexOn (sub_pos.mpr hαγ)

/-- Counterexample showing why Equation (1) (`\label{eq:semi-convex}`, `arxiv_version.tex:217`)
requires modulus `α / 2` rather than the misprinted `γ / 2`: on `ℝ` with `α = 1 < γ = 2`,
`f(x) = -(γ / 2) * ‖x‖ ^ 2` satisfies the subgradient inequality with modulus `γ / 2`, yet
`proxRegFun f γ 0` vanishes identically and is not `(γ - α)`-strongly convex. -/
theorem not_strongConvexOn_proxRegFun_of_gamma_modulus :
    let f : ℝ → ℝ := fun x ↦ -(2 / 2 : ℝ) * ‖x‖ ^ 2
    (∀ ξ ζ : ℝ, f ξ + ⟪(-2 : ℝ) * ξ, ζ - ξ⟫ ≤ f ζ + (2 / 2 : ℝ) * ‖ξ - ζ‖ ^ 2) ∧
      ¬ StrongConvexOn Set.univ (2 - 1 : ℝ) (proxRegFun f 2 0) := by
  refine ⟨fun ξ ζ ↦ ?_, fun hsc ↦ ?_⟩
  · simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real]
    nlinarith [sq_nonneg (ξ - ζ)]
  · have hc := (strongConvexOn_iff_convex.mp hsc).2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (half_pos zero_lt_one).le (half_pos zero_lt_one).le (add_halves 1)
    simp only [proxRegFun_def, sub_zero, smul_eq_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, Real.norm_eq_abs, sq_abs] at hc
    norm_num at hc

/-- Lifting an `m`-strongly convex real function `g : E → ℝ` to `EReal` yields an
`m`-geodesically convex function (`TauCeti.GeodesicallyConvex m`). -/
theorem geodesicallyConvex_coe_of_strongConvexOn {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn Set.univ m g) :
    TauCeti.GeodesicallyConvex m (fun x : E ↦ (g x : EReal)) := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub (fun _ ↦ EReal.coe_ne_bot _)]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := (strongConvexOn_iff_convex.mp hg).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- `EReal`-lifted `proxRegFun f γ z` is `(γ - α)`-geodesically convex when `f` is
`α`-semi-convex. -/
theorem geodesicallyConvex_proxRegFun {f : E → ℝ} {α : ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex α f) (γ : ℝ) (z : E) :
    TauCeti.GeodesicallyConvex (γ - α) (fun x : E ↦ (proxRegFun f γ z x : EReal)) :=
  geodesicallyConvex_coe_of_strongConvexOn (strongConvexOn_proxRegFun hf γ z)

/-- Forward subgradient inequality: if `f` is `α`-semi-convex and
continuous on a real Hilbert space, then for all `ξ ζ : E` and
`d ∈ NonsmoothOptimization.clarkeGradSet f ξ`,
$f(\xi) + \langle d, \zeta - \xi \rangle \le f(\zeta) + \frac{\alpha}{2}\|\xi - \zeta\|^2$. -/
theorem subgradient_le_of_isWeaklyConvex [CompleteSpace E] {α : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex α f) (hcont : Continuous f) (ξ ζ : E)
    {d : E} (hd : d ∈ NonsmoothOptimization.clarkeGradSet f ξ) :
    f ξ + ⟪d, ζ - ξ⟫ ≤ f ζ + (α / 2) * ‖ξ - ζ‖ ^ 2 := by
  have h := hf.subgradient_le hcont hd ζ
  rw [norm_sub_rev] at h
  linarith

/-- Equivalence between `NonsmoothOptimization.IsWeaklyConvex α f` and the global Clarke
subgradient inequality for locally Lipschitz functions on a Hilbert
space. -/
theorem isWeaklyConvex_iff_subgradient_le [CompleteSpace E] {α : ℝ} {f : E → ℝ}
    (hlip : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    NonsmoothOptimization.IsWeaklyConvex α f ↔
      ∀ ξ ζ : E, ∀ d ∈ NonsmoothOptimization.clarkeGradSet f ξ,
        f ξ + ⟪d, ζ - ξ⟫ ≤ f ζ + (α / 2) * ‖ξ - ζ‖ ^ 2 := by
  have htfae := NonsmoothOptimization.isWeaklyConvex_tfae (ρ := α) hlip
  have h13 : NonsmoothOptimization.IsWeaklyConvex α f ↔
      ∀ x y v : E, v ∈ NonsmoothOptimization.clarkeGradSet f x →
        f x + ⟪v, y - x⟫ - (α / 2) * ‖y - x‖ ^ 2 ≤ f y :=
    htfae.out 1 3
  refine ⟨fun hf ξ ζ d hd ↦ ?_, fun hsub ↦ ?_⟩
  · have h := h13.mp hf ξ ζ d hd
    rw [norm_sub_rev] at h
    linarith
  · refine h13.mpr fun ξ ζ d hd ↦ ?_
    have h := hsub ξ ζ d hd
    rw [norm_sub_rev] at h
    linarith

end SemiConvexity

/-! ### Distributed Consensus Problem & Surrogate -/

section ConsensusDefs

variable {V E : Type*}

/-- Consensus constraint $x_i = y$ for all $i \in \mathcal{V}$. -/
@[expose] def IsConsensus (x : V → E) (y : E) : Prop :=
  ∀ i : V, x i = y

/-- Logical characterization of `IsConsensus`. -/
@[simp]
theorem isConsensus_iff {x : V → E} {y : E} :
    IsConsensus x y ↔ ∀ i : V, x i = y :=
  Iff.rfl

/-- Global objective function $\sum_{i \in \mathcal{V}} f_i(y)$ of the consensus problem. -/
@[expose] def consensusObj [Fintype V] (f : V → E → ℝ) (y : E) : ℝ :=
  ∑ i : V, f i y

/-- Definitional unfolding of `consensusObj`. -/
theorem consensusObj_def [Fintype V] (f : V → E → ℝ) (y : E) :
    consensusObj f y = ∑ i : V, f i y :=
  rfl

/-- Separable distributed objective $\sum_{i \in \mathcal{V}} f_i(x_i)$ of problem **P1**. -/
@[expose] def distConsensusObj [Fintype V] (f : V → E → ℝ) (x : V → E) : ℝ :=
  ∑ i : V, f i (x i)

/-- Definitional unfolding of `distConsensusObj`. -/
theorem distConsensusObj_def [Fintype V] (f : V → E → ℝ) (x : V → E) :
    distConsensusObj f x = ∑ i : V, f i (x i) :=
  rfl

/-- On any consensus profile `x i = y`, `distConsensusObj f x` coincides with `consensusObj f y`. -/
theorem distConsensusObj_of_isConsensus [Fintype V] (f : V → E → ℝ) {x : V → E} {y : E}
    (h : IsConsensus x y) : distConsensusObj f x = consensusObj f y := by
  simp only [distConsensusObj_def, consensusObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- Equivalence between unconstrained global optimality for `\eqref{eq: DC0}` and consensus-
constrained optimality for problem **P1**. -/
theorem isMinOn_consensusObj_iff_isConstrainedMin [Fintype V] (f : V → E → ℝ) (yStar : E) :
    IsMinOn (consensusObj f) Set.univ yStar ↔
      ∀ (x : V → E) (y : E), IsConsensus x y → consensusObj f yStar ≤ distConsensusObj f x := by
  refine ⟨fun hmin x y hxy ↦ ?_, fun hcon y _ ↦ ?_⟩
  · rw [distConsensusObj_of_isConsensus f hxy]
    exact hmin (mem_univ y)
  · simpa [distConsensusObj_def, consensusObj_def] using hcon (fun _ ↦ y) y fun _ ↦ rfl

end ConsensusDefs

section MeritAndLagrangian

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E]

/-- Global surrogate merit function $\Phi(z, y) \doteq \sum_{i \in \mathcal{V}} F_i^z(y)$. -/
@[expose] noncomputable def surrogateMerit (f : V → E → ℝ) (γ : ℝ) (z y : E) : ℝ :=
  ∑ i : V, proxRegFun (f i) γ z y

/-- Definitional unfolding of `surrogateMerit`. -/
theorem surrogateMerit_def (f : V → E → ℝ) (γ : ℝ) (z y : E) :
    surrogateMerit f γ z y = ∑ i : V, proxRegFun (f i) γ z y :=
  rfl

/-- Diagonal identity $\Phi(z, z) = \sum_{i \in \mathcal{V}} f_i(z)$. -/
@[simp]
theorem surrogateMerit_self (f : V → E → ℝ) (γ : ℝ) (z : E) :
    surrogateMerit f γ z z = consensusObj f z := by
  simp [surrogateMerit_def, consensusObj_def]

/-- Exact expansion of $\Phi(z, y)$ as $\sum_{i \in \mathcal{V}} f_i(y) + \frac{\gamma N}{2}
\|y - z\|^2$. -/
theorem surrogateMerit_eq_consensusObj_add (f : V → E → ℝ) (γ : ℝ) (z y : E) :
    surrogateMerit f γ z y =
      consensusObj f y + (γ * (Fintype.card V : ℝ) / 2) * ‖y - z‖ ^ 2 := by
  simp only [surrogateMerit_def, consensusObj_def, proxRegFun_def, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Augmented Lagrangian $\mathcal{L}(x, y, \lambda) = \sum_{i \in \mathcal{V}}
\left(f_i(x_i) + \langle \lambda_i, x_i - y \rangle + \frac{\rho}{2}\|x_i - y\|^2\right)$
of problem **P1**. -/
@[expose] noncomputable def consensusAugLagrangian [InnerProductSpace ℝ E]
    (f : V → E → ℝ) (ρ : ℝ) (x : V → E) (y : E) (lam : V → E) : ℝ :=
  ∑ i : V, (f i (x i) + ⟪lam i, x i - y⟫ + (ρ / 2) * ‖x i - y‖ ^ 2)

/-- Definitional unfolding of `consensusAugLagrangian`. -/
theorem consensusAugLagrangian_def [InnerProductSpace ℝ E]
    (f : V → E → ℝ) (ρ : ℝ) (x : V → E) (y : E) (lam : V → E) :
    consensusAugLagrangian f ρ x y lam =
      ∑ i : V, (f i (x i) + ⟪lam i, x i - y⟫ + (ρ / 2) * ‖x i - y‖ ^ 2) :=
  rfl

/-- On any consensus profile `x i = y`, `consensusAugLagrangian` equals `consensusObj f y`. -/
theorem consensusAugLagrangian_of_isConsensus [InnerProductSpace ℝ E]
    (f : V → E → ℝ) (ρ : ℝ) {x : V → E} {y : E}
    (h : IsConsensus x y) (lam : V → E) :
    consensusAugLagrangian f ρ x y lam = consensusObj f y := by
  simp only [consensusAugLagrangian_def, consensusObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [h i]

end MeritAndLagrangian

/-! ### Standing Assumptions & Surrogate Minimizer -/

section AssumptionsSection

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Assumption 1: each local cost function `f i` is closed (`LowerSemicontinuous`),
proper (everywhere finite real-valued), `α`-semi-convex (`NonsmoothOptimization.IsWeaklyConvex α`),
and bounded from below, with `0 < α` and `α < γ`. -/
@[expose] def Assumptions (f : V → E → ℝ) (α γ : ℝ) : Prop :=
  0 < α ∧ α < γ ∧
    (∀ i : V, LowerSemicontinuous (f i)) ∧
    (∀ i : V, NonsmoothOptimization.IsWeaklyConvex α (f i)) ∧
    (∀ i : V, BddBelow (Set.range (f i)))

/-- Logical characterization of `Assumptions`. -/
@[simp]
theorem assumptions_iff {f : V → E → ℝ} {α γ : ℝ} :
    Assumptions f α γ ↔
      0 < α ∧ α < γ ∧
        (∀ i : V, LowerSemicontinuous (f i)) ∧
        (∀ i : V, NonsmoothOptimization.IsWeaklyConvex α (f i)) ∧
        (∀ i : V, BddBelow (Set.range (f i))) :=
  Iff.rfl

/-- Every `f i` under `Assumptions` is proper when lifted to `EReal`. -/
theorem Assumptions.isProper_coe {f : V → E → ℝ} {α γ : ℝ} (_h : Assumptions f α γ) (i : V) :
    TauCeti.IsProper (fun x : E ↦ (f i x : EReal)) :=
  TauCeti.isProper_coe (f i)

/-- Under `Assumptions`, `consensusObj f` is bounded below on `Set.univ`. -/
theorem Assumptions.bddBelow_consensusObj [Fintype V] {f : V → E → ℝ} {α γ : ℝ}
    (h : Assumptions f α γ) : BddBelow (Set.range (consensusObj f)) := by
  choose m hm using h.2.2.2.2
  refine ⟨∑ i : V, m i, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact Finset.sum_le_sum fun i _ ↦ hm i ⟨y, rfl⟩

/-- Lower semicontinuity of `y ↦ surrogateMerit f γ z y` under `Assumptions`. -/
theorem Assumptions.lowerSemicontinuous_surrogateMerit [Fintype V] {f : V → E → ℝ} {α γ : ℝ}
    (h : Assumptions f α γ) (z : E) : LowerSemicontinuous (surrogateMerit f γ z) :=
  lowerSemicontinuous_sum fun i _ ↦ lowerSemicontinuous_proxRegFun (h.2.2.1 i) γ z

/-- Under `Assumptions`, `y ↦ surrogateMerit f γ z y` is
`((γ - α) * Fintype.card V)`-strongly convex on `Set.univ`. -/
theorem Assumptions.strongConvexOn_surrogateMerit [Fintype V] {f : V → E → ℝ}
    {α γ : ℝ} (h : Assumptions f α γ) (z : E) :
    StrongConvexOn Set.univ ((γ - α) * (Fintype.card V : ℝ)) (surrogateMerit f γ z) := by
  classical
  rw [strongConvexOn_iff_convex]
  have hsum : ConvexOn ℝ Set.univ
      (fun y : E ↦ ∑ i : V, (proxRegFun (f i) γ z y - ((γ - α) / 2) * ‖y‖ ^ 2)) := by
    refine Finset.induction_on (Finset.univ : Finset V) ?_ ?_
    · simpa using (convexOn_const (0 : ℝ) convex_univ)
    · intro a s ha ih
      convert (strongConvexOn_iff_convex.mp (strongConvexOn_proxRegFun (h.2.2.2.1 a) γ z)).add ih
        using 1
      ext y
      simp only [Finset.sum_insert ha, Pi.add_apply]
  convert hsum using 1
  ext y
  simp only [surrogateMerit_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Under `Assumptions` and `[Nonempty V]`, `y ↦ surrogateMerit f γ z y` is strictly convex on
`Set.univ`. -/
theorem Assumptions.strictConvexOn_surrogateMerit [Fintype V] [Nonempty V] {f : V → E → ℝ}
    {α γ : ℝ} (h : Assumptions f α γ) (z : E) :
    StrictConvexOn ℝ Set.univ (surrogateMerit f γ z) := by
  have hpos : 0 < (γ - α) * (Fintype.card V : ℝ) :=
    mul_pos (sub_pos.mpr h.2.1) (Nat.cast_pos.mpr Fintype.card_pos)
  exact (h.strongConvexOn_surrogateMerit z).strictConvexOn hpos

/-- Existence and uniqueness of the global minimizer of `y ↦ surrogateMerit f γ z y` on any
real Hilbert space `E` under `Assumptions` and `[Nonempty V]`. -/
theorem Assumptions.existsUnique_isMinOn_surrogateMerit [Fintype V] [Nonempty V] [CompleteSpace E]
    {f : V → E → ℝ} {α γ : ℝ} (h : Assumptions f α γ) (z : E) :
    ∃! yStar : E, IsMinOn (surrogateMerit f γ z) Set.univ yStar := by
  let m : ℝ := (γ - α) * (Fintype.card V : ℝ)
  have hm : 0 < m := mul_pos (sub_pos.mpr h.2.1) (Nat.cast_pos.mpr Fintype.card_pos)
  let g : E → ℝ := fun y ↦ surrogateMerit f γ z y - (m / 2) * ‖y‖ ^ 2
  have hg_conv : ConvexOn ℝ Set.univ g :=
    strongConvexOn_iff_convex.mp (h.strongConvexOn_surrogateMerit z)
  have hg_lsc : LowerSemicontinuous g :=
    (h.lowerSemicontinuous_surrogateMerit z).add
      (continuous_const.mul (continuous_norm.pow 2)).neg.lowerSemicontinuous
  have hg_gc : TauCeti.GeodesicallyConvex 0 (fun y : E ↦ (g y : EReal)) := by
    rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub (fun _ ↦ EReal.coe_ne_bot _)]
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, zero_div, zero_mul, EReal.coe_zero, sub_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hc := hg_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  have hg_coe_lsc : LowerSemicontinuous (fun y : E ↦ (g y : EReal)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    induction r using EReal.rec with
    | bot =>
      convert isClosed_empty
      ext y
      simp
    | coe r =>
      convert (lowerSemicontinuous_iff_isClosed_preimage.mp hg_lsc) r using 1
      ext y
      simp
    | top =>
      convert isClosed_univ
      ext y
      simp
  let τ : ℝ≥0 := Real.toNNReal m⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hm)
  have hτ_coe : (τ : ℝ) = m⁻¹ := Real.coe_toNNReal m⁻¹ (inv_nonneg.mpr hm.le)
  have hres := TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    (TauCeti.isProper_coe g) hg_coe_lsc hg_gc hτ (by simp) (0 : E)
  have hiff : ∀ y : E,
      y ∈ TauCeti.moreauYosidaResolvent (fun w : E ↦ (g w : EReal)) τ 0 ↔
        IsMinOn (surrogateMerit f γ z) Set.univ y := by
    intro y
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun w ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left, dist_zero_left,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hrew : ∀ u : E, g u + ‖u‖ ^ 2 / (2 * (τ : ℝ)) = surrogateMerit f γ z u := by
      intro u
      dsimp only [g]
      rw [hτ_coe]
      field_simp [hm.ne']
      ring
    rw [hrew y, hrew w]
  simpa only [hiff] using hres

/-- The unique global minimizer $y^*(z) = \arg\min_y \Phi(z, y)$ of the strongly convex surrogate
merit function. -/
noncomputable def surrogateMinimizer [Fintype V] [Nonempty V] [CompleteSpace E]
    {f : V → E → ℝ} {α γ : ℝ} (h : Assumptions f α γ) (z : E) : E :=
  (h.existsUnique_isMinOn_surrogateMerit z).choose

/-- Optimality specification for `surrogateMinimizer`. -/
theorem surrogateMinimizer_isMinOn [Fintype V] [Nonempty V] [CompleteSpace E]
    {f : V → E → ℝ} {α γ : ℝ} (h : Assumptions f α γ) (z : E) :
    IsMinOn (surrogateMerit f γ z) Set.univ (surrogateMinimizer h z) :=
  (h.existsUnique_isMinOn_surrogateMerit z).choose_spec.1

/-- Uniqueness characterization of `surrogateMinimizer`. -/
theorem eq_surrogateMinimizer_of_isMinOn [Fintype V] [Nonempty V] [CompleteSpace E]
    {f : V → E → ℝ} {α γ : ℝ} (h : Assumptions f α γ) (z y : E)
    (hy : IsMinOn (surrogateMerit f γ z) Set.univ y) :
    y = surrogateMinimizer h z :=
  (h.existsUnique_isMinOn_surrogateMerit z).choose_spec.2 y hy

/-- Strict objective decrease at `surrogateMinimizer h z` whenever `z` is not already the
minimizer of `surrogateMerit f γ z`. -/
theorem surrogateMerit_surrogateMinimizer_lt_self [Fintype V] [Nonempty V] [CompleteSpace E]
    {f : V → E → ℝ} {α γ : ℝ} (h : Assumptions f α γ) {z : E}
    (hne : surrogateMinimizer h z ≠ z) :
    surrogateMerit f γ z (surrogateMinimizer h z) < surrogateMerit f γ z z := by
  have hle : surrogateMerit f γ z (surrogateMinimizer h z) ≤ surrogateMerit f γ z z :=
    surrogateMinimizer_isMinOn h z (mem_univ z)
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  symm
  exact eq_surrogateMinimizer_of_isMinOn h z z fun w _ ↦
    heq ▸ surrogateMinimizer_isMinOn h z (mem_univ w)

end AssumptionsSection

end Papers.arxiv_2607_17495
