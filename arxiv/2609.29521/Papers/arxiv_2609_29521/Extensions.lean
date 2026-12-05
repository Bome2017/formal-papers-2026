/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_2609_29521.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Extensions and Applications of Envelopt

Formalization of Section 5 (`Extensions and applications`) of
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §§5.1–5.4):

1. **Standard ALM (§5.1)**: proximal map and Moreau envelope of `ι_C`, `stdALMAsProblem`, KKT
   equivalence when `h = 0`, and subproblem `f(x) + (2 μ)⁻¹ dist(c(x) + μ ŷ, C)²`.
2. **NCL extension (§5.2)**: residual-variable NCL subproblem `nclSubproblemProblem` (`0 < ρ`) on
   `WithLp 2 (X × Z)` and combined problem `combinedNCLProblem`, with Moreau-envelope splitting.
3. **Exact penalty method (§5.3)**: casting `minimize f(x) + τ p(F(x)) s.t. x ∈ B` for any
   `p : Seminorm ℝ Y` into `exactPenaltySubproblem` (plus `normExactPenaltySubproblem` and
   `boxExactPenaltySubproblem` on `EuclideanSpace ℝ (Fin n)`), dual-ball / block-shrinkage /
   soft-thresholding proximal formulas, `AlgExactPenalty`, and `eqConstrainedAsProblem`.
4. **Proximal operator of a composite sum (§5.4)**: casting
   `minimize (2 λ)⁻¹ ‖x - u‖² + h(F(x)) + g(x)` (`0 < λ`) into `compositeProxIndicatorProblem`,
   the epigraph reformulation `compositeProxEpigraphProblem` (keeping `g(x)` unsmoothed under a
   single multiplier `ŷ : Y`), and the product-regularizer formulation `compositeProxProblem`.

## Main declarations

* `Papers.arxiv_2609_29521.proximalMap_erealIndicator_eq`,
  `Papers.arxiv_2609_29521.moreauEnvelope_erealIndicator_eq`,
  `Papers.arxiv_2609_29521.stdALMAsProblem`,
  `Papers.arxiv_2609_29521.stdALMAsProblem_subproblemObj_eq` (§5.1).
* `Papers.arxiv_2609_29521.nclSubproblemProblem`, `Papers.arxiv_2609_29521.combinedNCLProblem`,
  `Papers.arxiv_2609_29521.moreauEnvelope_prod_add`,
  `Papers.arxiv_2609_29521.moreauEnvelope_prod_add_erealIndicator`,
  `Papers.arxiv_2609_29521.combinedNCLProblem_subproblemObj` (§5.2).
* `Papers.arxiv_2609_29521.exactPenaltySubproblem`,
  `Papers.arxiv_2609_29521.normExactPenaltySubproblem`,
  `Papers.arxiv_2609_29521.boxExactPenaltySubproblem`,
  `Papers.arxiv_2609_29521.sub_proximalMap_gauge_eq_nearestPointProj`,
  `Papers.arxiv_2609_29521.proximalMap_mul_norm_eq_sub_nearestPointProj_closedBall`,
  `Papers.arxiv_2609_29521.proximalMap_mul_norm_eq_blockShrinkage`,
  `Papers.arxiv_2609_29521.proximalMap_mul_l1_eq_softThreshold`,
  `Papers.arxiv_2609_29521.AlgExactPenalty`, `Papers.arxiv_2609_29521.eqConstrainedAsProblem`
  (§5.3).
* `Papers.arxiv_2609_29521.compositeProxIndicatorProblem`,
  `Papers.arxiv_2609_29521.compositeProxEpigraphProblem`,
  `Papers.arxiv_2609_29521.iInf_compositeProxEpigraphProblem_compositeObj`,
  `Papers.arxiv_2609_29521.iInf_compositeProxEpigraphProblem_subproblem`,
  `Papers.arxiv_2609_29521.compositeProxProblem` (§5.4).

## Source correspondence

* `envelopt.tex`: §5.1 (lines 936–953), §5.2 (`sec:ncl`,
  lines 955–986), §5.3 (`sec:exact_penalty_method`, `\eqref{eq:equality-constrained-problem}`,
  `\eqref{eq:exact-penalty-subproblem}`, lines 987–1035),
  §5.4 (`sec:prox_composite_sum`, `\eqref{eq:prox_composite_sum}`, lines 1036–1052).

## Formalization Notes

In §5.4 (`envelopt.tex:1038`), casting `\eqref{eq:prox_composite_sum}` (`(5.3)`) into `(1.1)` omits
convexity of `g` (needed for convexity of `{(x, t) | g(x) ≤ t}` in `compositeProxEpigraphProblem`
and of `(y, v) ↦ h(y) + g(v)` in `compositeProxProblem`); see `README.md#formalization-notes`
and `Papers.arxiv_2609_29521.Errata`.
-/

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Gradient

public section
noncomputable section
namespace Papers.arxiv_2609_29521

section ExactPenaltyDef
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Casts `minimize f(x) + τ * p(F(x)) subject to x ∈ B` for a seminorm `p` on `Y` and `0 ≤ τ`
into `Problem X Y X` with `c = id` and `h(y) = τ * p(y)`. -/
def exactPenaltySubproblem (f : X → ℝ) (F : X → Y) (p : Seminorm ℝ Y) (B : Set X) (τ : ℝ)
    (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBcv : Convex ℝ B) (hτ : 0 ≤ τ) : Problem X Y X where
  f := f; F := F; c := id; h y := ((τ * p y : ℝ) : EReal); C := B
  contDiff_f := hf; contDiff_F := hF; contDiff_c := contDiff_id
  isProper_h := TauCeti.isProper_coe (fun y : Y ↦ τ * p y)
  lsc_h :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul p.continuous_of_finiteDimensional)).lowerSemicontinuous
  convex_h := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have htri : p (a • p₁.1 + b • p₂.1) ≤ a * p p₁.1 + b * p p₂.1 :=
      (map_add_le_add p _ _).trans_eq (by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    nlinarith [mul_le_mul_of_nonneg_left htri hτ, mul_le_mul_of_nonneg_left hp₁ ha,
      mul_le_mul_of_nonneg_left hp₂ hb]
  nonempty_C := hBne; isClosed_C := hBcl; convex_C := hBcv

end ExactPenaltyDef
end Papers.arxiv_2609_29521
end
end

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_29521

section AlgExactPenaltyStruct
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Iterative sequence generated by the exact penalty method with seminorm penalty `p` for
`minimize f(x) subject to F(x) = 0, x ∈ B`. -/
structure AlgExactPenalty (f : X → ℝ) (F : X → Y) (p : Seminorm ℝ Y) (B : Set X)
    (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBcv : Convex ℝ B) where
  /-- Target stopping tolerance `ε > 0`. -/
  epsTarget : ℝ
  /-- Tolerance contraction factor `κ_ε ∈ (0, 1)`. -/
  kappaEps : ℝ
  /-- Penalty growth factor `κ_τ > 1`. -/
  kappaTau : ℝ
  /-- Primal iterate sequence `x_k`. -/
  x : ℕ → X
  /-- Penalty parameter sequence `τ_k`. -/
  tau : ℕ → ℝ
  /-- Subproblem stationarity tolerance sequence `ε_k`. -/
  eps : ℕ → ℝ
  epsTarget_pos : 0 < epsTarget
  kappaEps_pos : 0 < kappaEps
  kappaEps_lt_one : kappaEps < 1
  one_lt_kappaTau : 1 < kappaTau
  tau_pos : ∀ k, 0 < tau k
  epsTarget_le_eps_zero : epsTarget ≤ eps 0
  tau_succ : ∀ k, tau (k + 1) = kappaTau * tau k
  eps_succ : ∀ k, eps (k + 1) = kappaEps * eps k
  subproblem_epsKKT : ∀ k,
    (exactPenaltySubproblem f F p B (tau k) hf hF hBne hBcl hBcv (tau_pos k).le).IsEpsKKT
      (eps k) (x k)

end AlgExactPenaltyStruct
end Papers.arxiv_2609_29521
end
end

public section
noncomputable section
namespace Papers.arxiv_2609_29521

section Helpers

private local instance instFiniteDimensionalWithLpTwo (A B : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] :
    FiniteDimensional ℝ (WithLp 2 (A × B)) :=
  (WithLp.linearEquiv 2 ℝ (A × B)).symm.finiteDimensional

private lemma mem_subdifferential_erealIndicator_iff {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {C : Set Z} {x z : Z} (hx : x ∈ C) :
    z ∈ TauCeti.subdifferential (innerₗ Z) (TauCeti.erealIndicator C) x ↔
      z ∈ VariationalAnalysis.convexNormalCone C x := by
  rw [TauCeti.mem_subdifferential_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [TauCeti.erealIndicator_of_mem hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
    EReal.zero_ne_top, zero_add, innerₗ_apply_apply, hx, true_and]
  refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
  · have h1 := h y
    rwa [TauCeti.erealIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      real_inner_comm] at h1
  · by_cases hy : y ∈ C
    · rw [TauCeti.erealIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        real_inner_comm]; exact h y hy
    · rw [TauCeti.erealIndicator_of_notMem hy]; exact le_top

private lemma subdifferential_zero_eq_singleton {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (x : Y) :
    TauCeti.subdifferential (innerₗ Y) (0 : Y → EReal) x = {(0 : Y)} := by
  ext y
  rw [TauCeti.mem_subdifferential_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hy ↦ ⟨by simp, by simp, fun w ↦ by simp [hy]⟩⟩
  have h1 := h.2.2 (x + y)
  simp only [Pi.zero_apply, add_sub_cancel_left, innerₗ_apply_apply, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_le_coe_iff, zero_add] at h1
  exact real_inner_self_nonpos.1 h1

private lemma isProper_prod_add {A B : Type*} {h₁ : A → EReal} {h₂ : B → EReal}
    (hh₁ : TauCeti.IsProper h₁) (hh₂ : TauCeti.IsProper h₂) :
    TauCeti.IsProper (fun q : WithLp 2 (A × B) ↦ h₁ q.fst + h₂ q.snd) := by
  rw [TauCeti.isProper_def]
  refine ⟨fun q ↦ EReal.add_ne_bot_iff.2 ⟨hh₁.ne_bot q.fst, hh₂.ne_bot q.snd⟩, ?_⟩
  obtain ⟨a₀, ha₀⟩ := hh₁.exists_ne_top; obtain ⟨b₀, hb₀⟩ := hh₂.exists_ne_top
  exact ⟨WithLp.toLp 2 (a₀, b₀), EReal.add_ne_top ha₀ hb₀⟩

private lemma lowerSemicontinuous_prod_add {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {h₁ : A → EReal} {h₂ : B → EReal} (hh₁_bot : ∀ a, h₁ a ≠ ⊥) (hh₂_bot : ∀ b, h₂ b ≠ ⊥)
    (hh₁ : LowerSemicontinuous h₁) (hh₂ : LowerSemicontinuous h₂) :
    LowerSemicontinuous (fun q : WithLp 2 (A × B) ↦ h₁ q.fst + h₂ q.snd) :=
  (hh₁.comp (WithLp.continuous_fst 2 A B)).add' (hh₂.comp (WithLp.continuous_snd 2 A B))
    fun q ↦ EReal.continuousAt_add (.inr (hh₂_bot q.snd)) (.inl (hh₁_bot q.fst))

private lemma convex_epigraph_prod_add {A B : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B] {h₁ : A → EReal} {h₂ : B → EReal}
    (hh₁_bot : ∀ a, h₁ a ≠ ⊥) (hh₂_bot : ∀ b, h₂ b ≠ ⊥)
    (hh₁ : Convex ℝ {p : A × ℝ | h₁ p.1 ≤ p.2}) (hh₂ : Convex ℝ {p : B × ℝ | h₂ p.1 ≤ p.2}) :
    Convex ℝ {p : WithLp 2 (A × B) × ℝ | h₁ p.1.fst + h₂ p.1.snd ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have h1_top : h₁ p₁.1.fst ≠ ⊤ ∧ h₂ p₁.1.snd ≠ ⊤ :=
    ⟨fun ht ↦ EReal.coe_ne_top p₁.2
      (top_le_iff.1 (by rwa [ht, EReal.top_add_of_ne_bot (hh₂_bot _)] at hp₁)),
     fun ht ↦ EReal.coe_ne_top p₁.2
      (top_le_iff.1 (by rwa [ht, EReal.add_top_of_ne_bot (hh₁_bot _)] at hp₁))⟩
  have h2_top : h₁ p₂.1.fst ≠ ⊤ ∧ h₂ p₂.1.snd ≠ ⊤ :=
    ⟨fun ht ↦ EReal.coe_ne_top p₂.2
      (top_le_iff.1 (by rwa [ht, EReal.top_add_of_ne_bot (hh₂_bot _)] at hp₂)),
     fun ht ↦ EReal.coe_ne_top p₂.2
      (top_le_iff.1 (by rwa [ht, EReal.add_top_of_ne_bot (hh₁_bot _)] at hp₂))⟩
  have h1_le : (h₁ p₁.1.fst).toReal + (h₂ p₁.1.snd).toReal ≤ p₁.2 := by
    rwa [← EReal.coe_toReal h1_top.1 (hh₁_bot _), ← EReal.coe_toReal h1_top.2 (hh₂_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁
  have h2_le : (h₁ p₂.1.fst).toReal + (h₂ p₂.1.snd).toReal ≤ p₂.2 := by
    rwa [← EReal.coe_toReal h2_top.1 (hh₁_bot _), ← EReal.coe_toReal h2_top.2 (hh₂_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₂
  have hc1 := hh₁ (x := (p₁.1.fst, (h₁ p₁.1.fst).toReal)) (y := (p₂.1.fst, (h₁ p₂.1.fst).toReal))
    (by simp [EReal.coe_toReal h1_top.1 (hh₁_bot _)])
    (by simp [EReal.coe_toReal h2_top.1 (hh₁_bot _)]) ha hb hab
  have hc2 := hh₂ (x := (p₁.1.snd, (h₂ p₁.1.snd).toReal)) (y := (p₂.1.snd, (h₂ p₂.1.snd).toReal))
    (by simp [EReal.coe_toReal h1_top.2 (hh₂_bot _)])
    (by simp [EReal.coe_toReal h2_top.2 (hh₂_bot _)]) ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hc1 hc2
  have hsum : h₁ (a • p₁.1.fst + b • p₂.1.fst) + h₂ (a • p₁.1.snd + b • p₂.1.snd) ≤
      ((a * (h₁ p₁.1.fst).toReal + b * (h₁ p₂.1.fst).toReal +
        (a * (h₂ p₁.1.snd).toReal + b * (h₂ p₂.1.snd).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_add]; exact add_le_add hc1 hc2
  exact hsum.trans (EReal.coe_le_coe_iff.2 (by nlinarith))

private lemma isClosed_polarSublinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → ℝ) : IsClosed {w : H | ∀ y : H, ⟪w, y⟫ ≤ ψ y} := by
  have heq : {w : H | ∀ y : H, ⟪w, y⟫ ≤ ψ y} = ⋂ y : H, {w : H | ⟪w, y⟫ ≤ ψ y} := by ext w; simp
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma convex_polarSublinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → ℝ) : Convex ℝ {w : H | ∀ y : H, ⟪w, y⟫ ≤ ψ y} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab y
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hw₁ y) ha
  have h2 := mul_le_mul_of_nonneg_left (hw₂ y) hb
  have h3 : a * ψ y + b * ψ y = ψ y := by rw [← add_mul, hab, one_mul]
  linarith

private lemma nonempty_polarSublinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → ℝ} (hsub : ∀ y₁ y₂ : H, φ (y₁ + y₂) ≤ φ y₁ + φ y₂)
    (hhom : ∀ {a : ℝ}, 0 ≤ a → ∀ y : H, φ (a • y) = a * φ y) (hcont : Continuous φ) :
    {w : H | ∀ y : H, ⟪w, y⟫ ≤ φ y}.Nonempty := by
  have hconv : Convex ℝ {p : H × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    exact (hsub _ _).trans (by rw [hhom ha, hhom hb]; nlinarith)
  have hlsc : LowerSemicontinuous (fun y : H ↦ ((φ y : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc
    (fun y ↦ EReal.coe_ne_bot _) (EReal.coe_lt_coe_iff.2 (sub_one_lt (φ 0)))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, fun y ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  by_contra! hgt
  set t : ℝ := max 1 ((|c| + 1) / (ℓ y - φ y))
  have ht_pos : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have h1 := EReal.coe_le_coe_iff.1 (hle (t • y))
  rw [map_smul, smul_eq_mul, hhom ht_pos.le y] at h1
  have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((|c| + 1) / (ℓ y - φ y)))
    (sub_pos.2 hgt).le
  rw [div_mul_cancel₀ _ (sub_pos.2 hgt).ne'] at hm
  nlinarith [neg_abs_le c]

end Helpers

/-! ### §5.1 Standard Augmented Lagrangian Method -/

section StandardALM
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {f : X → ℝ} {c : X → Z} {C : Set Z} {hf : ContDiff ℝ 1 f} {hc : ContDiff ℝ 1 c}
  {hCne : C.Nonempty} {hCcl : IsClosed C} {hCcv : Convex ℝ C}

/-- The proximal map of `ι_C` on a Hilbert space coincides with `Metric.nearestPointProj C`. -/
theorem proximalMap_erealIndicator_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) {μ : ℝ≥0} (hμ : 0 < μ) (v : H) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) μ v = Metric.nearestPointProj C v := by
  have hunp : v ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hCne hCcl hCcv]; trivial
  set p := Metric.nearestPointProj C v
  have hnorm : (μ : ℝ)⁻¹ • (v - p) ∈ VariationalAnalysis.convexNormalCone C p :=
    VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.2 μ.coe_nonneg)
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hCne hCcl hCcv v)
  have hsub := (mem_subdifferential_erealIndicator_iff
    (Metric.nearestPointProj_mem_of_mem_unpSet hunp)).2 hnorm
  have hφ := TauCeti.isProper_erealIndicator_iff.2 hCne
  have hconv := TauCeti.convex_epigraph_erealIndicator_iff.2 hCcv
  have hlsc := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hCcl
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hμ).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hμ).2 hsub)).symm

/-- The Moreau envelope of `ι_C` (`μ > 0`) equals `(2 * μ)⁻¹ * Metric.infDist v C ^ 2`. -/
theorem moreauEnvelope_erealIndicator_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) {μ : ℝ≥0} (hμ : 0 < μ) (v : H) :
    TauCeti.moreauEnvelope (TauCeti.erealIndicator C) μ v =
      (2 * (μ : ℝ))⁻¹ * Metric.infDist v C ^ 2 := by
  have hunp : v ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hCne hCcl hCcv]; trivial
  have hφ := TauCeti.isProper_erealIndicator_iff.2 hCne
  have hconv := TauCeti.convex_epigraph_erealIndicator_iff.2 hCcv
  have hlsc := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hCcl
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hμ v,
    proximalMap_erealIndicator_eq hCne hCcl hCcv hμ v,
    TauCeti.erealIndicator_of_mem (Metric.nearestPointProj_mem_of_mem_unpSet hunp),
    EReal.toReal_zero, zero_add, ← dist_eq_norm,
    Metric.dist_nearestPointProj_of_mem_unpSet hunp, div_eq_inv_mul, mul_comm]

/-- Casts `minimize f(x) subject to c(x) ∈ C` into `Problem X Z Z` with `F = c`, `h = ι_C`,
zero explicit constraint map, and constraint set `{0}`. -/
def stdALMAsProblem (f : X → ℝ) (c : X → Z) (C : Set Z)
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c)
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) : Problem X Z Z where
  f := f; F := c; c := 0; h := TauCeti.erealIndicator C; C := {(0 : Z)}
  contDiff_f := hf; contDiff_F := hc; contDiff_c := contDiff_const
  isProper_h := TauCeti.isProper_erealIndicator_iff.2 hCne
  lsc_h := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hCcl
  convex_h := TauCeti.convex_epigraph_erealIndicator_iff.2 hCcv
  nonempty_C := singleton_nonempty (0 : Z); isClosed_C := isClosed_singleton
  convex_C := convex_singleton (0 : Z)

/-- Feasibility of `stdALMAsProblem` reduces to `c(x) ∈ C`. -/
theorem stdALMAsProblem_isFeasible_iff (x : X) :
    (stdALMAsProblem f c C hf hc hCne hCcl hCcv).IsFeasible x ↔ c x ∈ C := by
  rw [Problem.isFeasible_def]; simp [stdALMAsProblem]

/-- Exact KKT stationarity of `stdALMAsProblem` reduces to `c(x) ∈ C` and
`0 ∈ ∇f(x) + ∇c(x) N_C(c(x))`. -/
theorem stdALMAsProblem_isKKT_iff (x : X) :
    (stdALMAsProblem f c C hf hc hCne hCcl hCcv).IsKKT x ↔
      c x ∈ C ∧ ∃ y : Z, y ∈ VariationalAnalysis.convexNormalCone C (c x) ∧
        gradient f x + (fderiv ℝ c x).adjoint y = 0 := by
  rw [Problem.isKKT_def, stdALMAsProblem_isFeasible_iff]
  refine and_congr_right fun hxC ↦ ?_
  have hadj0 : ∀ z : Z, (stdALMAsProblem f c C hf hc hCne hCcl hCcv).adjC x z = 0 := fun z ↦ by
    rw [Problem.adjC_def]; simp [stdALMAsProblem]
  simp only [Problem.gradF_def, Problem.adjF_def, hadj0, add_zero]
  dsimp [stdALMAsProblem]
  exact ⟨fun ⟨y, z, hy, _, hgrad⟩ ↦ ⟨y, (mem_subdifferential_erealIndicator_iff hxC).1 hy, hgrad⟩,
    fun ⟨y, hy, hgrad⟩ ↦ ⟨y, 0, (mem_subdifferential_erealIndicator_iff hxC).2 hy,
      VariationalAnalysis.zero_mem_convexNormalCone (mem_singleton 0), hgrad⟩⟩

/-- Subproblem objective for `stdALMAsProblem`: `f(x) + (2 * μ)⁻¹ * dist(c(x) + μ • ŷ, C) ^ 2`. -/
theorem stdALMAsProblem_subproblemObj_eq (yhat : Z) {μ : ℝ≥0} (hμ : 0 < μ) (x : X) :
    (stdALMAsProblem f c C hf hc hCne hCcl hCcv).subproblemObj yhat μ x =
      f x + (2 * (μ : ℝ))⁻¹ * Metric.infDist (c x + (μ : ℝ) • yhat) C ^ 2 := by
  rw [Problem.subproblemObj_def]; dsimp [stdALMAsProblem]
  rw [moreauEnvelope_erealIndicator_eq hCne hCcl hCcv hμ]

/-- When `P.h = 0`, `P.compositeObj` coincides with `stdALMAsProblem.compositeObj`. -/
theorem compositeObj_eq_stdALM_of_h_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (P : Problem X Y Z) (hh : P.h = 0) (x : X) :
    P.compositeObj x =
      (stdALMAsProblem P.f P.c P.C P.contDiff_f P.contDiff_c
        P.nonempty_C P.isClosed_C P.convex_C).compositeObj x := by
  rw [Problem.compositeObj_def, Problem.compositeObj_def]; dsimp [stdALMAsProblem]
  rw [hh, Pi.zero_apply, add_zero, TauCeti.erealIndicator_of_mem (mem_singleton (0 : Z)), add_zero]

/-- When `P.h = 0`, exact KKT stationarity for `P` is equivalent to `stdALMAsProblem.IsKKT`. -/
theorem isKKT_iff_stdALM_of_h_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (P : Problem X Y Z) (hh : P.h = 0) (x : X) :
    P.IsKKT x ↔
      (stdALMAsProblem P.f P.c P.C P.contDiff_f P.contDiff_c
        P.nonempty_C P.isClosed_C P.convex_C).IsKKT x := by
  rw [stdALMAsProblem_isKKT_iff, Problem.isKKT_def, Problem.isFeasible_def]
  simp only [hh, Pi.zero_apply, ne_eq, EReal.zero_ne_top, not_false_eq_true, true_and,
    subdifferential_zero_eq_singleton, mem_singleton_iff, Problem.adjF_def, Problem.gradF_def,
    Problem.adjC_def]
  refine ⟨fun ⟨hc, y, z, hy, hz, hgrad⟩ ↦ ?_, fun ⟨hc, z, hz, hgrad⟩ ↦ ?_⟩
  · rw [hy, map_zero, add_zero] at hgrad; exact ⟨hc, z, hz, hgrad⟩
  · refine ⟨hc, 0, z, rfl, hz, ?_⟩; rw [map_zero, add_zero]; exact hgrad

end StandardALM

/-! ### §5.2 NCL Extension (`sec:ncl`) -/

section NCLExtension
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Residual-variable NCL augmented Lagrangian subproblem on `WithLp 2 (X × Z)` for `0 < ρ`. -/
def nclSubproblemProblem (P : Problem X Y Z) (zhat : Z) (ρ : ℝ≥0) (hρ : 0 < ρ) :
    Problem (WithLp 2 (X × Z)) Y Z where
  f p := P.f p.fst + (2 * (ρ : ℝ))⁻¹ * ‖p.snd + (ρ : ℝ) • zhat‖ ^ 2
  F p := P.F p.fst
  c p := P.c p.fst - p.snd
  h := P.h; C := P.C
  contDiff_f :=
    (P.contDiff_f.comp (WithLp.fstL 2 ℝ X Z).contDiff).add
      ((contDiff_const.inv fun _ ↦ mul_ne_zero two_ne_zero (NNReal.coe_pos.2 hρ).ne').mul
        ((contDiff_norm_sq ℝ).comp ((WithLp.sndL 2 ℝ X Z).contDiff.add contDiff_const)))
  contDiff_F := P.contDiff_F.comp (WithLp.fstL 2 ℝ X Z).contDiff
  contDiff_c :=
    (P.contDiff_c.comp (WithLp.fstL 2 ℝ X Z).contDiff).sub (WithLp.sndL 2 ℝ X Z).contDiff
  isProper_h := P.isProper_h; lsc_h := P.lsc_h; convex_h := P.convex_h
  nonempty_C := P.nonempty_C; isClosed_C := P.isClosed_C; convex_C := P.convex_C

/-- Feasibility of `(x, r)` in `nclSubproblemProblem` (`0 < ρ`) means `P.h (P.F x) ≠ ⊤` and
`P.c x - r ∈ P.C`. -/
theorem nclSubproblemProblem_isFeasible_iff (P : Problem X Y Z) (zhat : Z) {ρ : ℝ≥0}
    (hρ : 0 < ρ) (x : X) (r : Z) :
    (nclSubproblemProblem P zhat ρ hρ).IsFeasible (WithLp.toLp 2 (x, r)) ↔
      P.h (P.F x) ≠ ⊤ ∧ P.c x - r ∈ P.C := by
  rw [Problem.isFeasible_def]; rfl

/-- For `0 < ρ` and `0 < μ`, the partially-eliminated subproblem objective for
`nclSubproblemProblem` equals `f(x) + h_μ(F(x) + μ • ŷ) + (2 * ρ)⁻¹ * ‖r + ρ • ẑ‖ ^ 2`. -/
theorem nclSubproblemProblem_subproblemObj (P : Problem X Y Z) (zhat : Z) {ρ : ℝ≥0}
    (hρ : 0 < ρ) (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ) (x : X) (r : Z) :
    (nclSubproblemProblem P zhat ρ hρ).subproblemObj yhat μ (WithLp.toLp 2 (x, r)) =
      P.f x + TauCeti.moreauEnvelope P.h μ (P.F x + (μ : ℝ) • yhat) +
        (2 * (ρ : ℝ))⁻¹ * ‖r + (ρ : ℝ) • zhat‖ ^ 2 := by
  rw [Problem.subproblemObj_def]; dsimp [nclSubproblemProblem]
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div P.isProper_h P.convex_h P.lsc_h hμ]; ring

/-- Combined composite-indicator reformulation with `F'(x) = (F(x), c(x))`,
`h'(u, v) = h(u) + ι_C(v)`, zero hard-constraint map, and constraint set `{0}`. -/
def combinedNCLProblem (P : Problem X Y Z) : Problem X (WithLp 2 (Y × Z)) Z where
  f := P.f; F x := WithLp.toLp 2 (P.F x, P.c x); c := 0
  h q := P.h q.fst + TauCeti.erealIndicator P.C q.snd; C := {(0 : Z)}
  contDiff_f := P.contDiff_f
  contDiff_F :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.contDiff.comp (P.contDiff_F.prodMk P.contDiff_c)
  contDiff_c := contDiff_const
  isProper_h := isProper_prod_add P.isProper_h (TauCeti.isProper_erealIndicator_iff.2 P.nonempty_C)
  lsc_h :=
    lowerSemicontinuous_prod_add P.isProper_h.ne_bot (TauCeti.erealIndicator_ne_bot P.C)
      P.lsc_h (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 P.isClosed_C)
  convex_h :=
    convex_epigraph_prod_add P.isProper_h.ne_bot (TauCeti.erealIndicator_ne_bot P.C)
      P.convex_h (TauCeti.convex_epigraph_erealIndicator_iff.2 P.convex_C)
  nonempty_C := singleton_nonempty (0 : Z); isClosed_C := isClosed_singleton
  convex_C := convex_singleton (0 : Z)

/-- The composite objective of `combinedNCLProblem P` equals `P.compositeObj`. -/
theorem combinedNCLProblem_compositeObj (P : Problem X Y Z) (x : X) :
    (combinedNCLProblem P).compositeObj x = P.compositeObj x := by
  rw [Problem.compositeObj_def, Problem.compositeObj_def]; dsimp [combinedNCLProblem]
  rw [TauCeti.erealIndicator_of_mem (mem_singleton (0 : Z)), add_zero, add_assoc]

/-- Feasibility for `combinedNCLProblem P` coincides with `P.IsFeasible`. -/
theorem combinedNCLProblem_isFeasible_iff (P : Problem X Y Z) (x : X) :
    (combinedNCLProblem P).IsFeasible x ↔ P.IsFeasible x := by
  rw [Problem.isFeasible_def, Problem.isFeasible_def]; dsimp [combinedNCLProblem]
  simp only [mem_singleton_iff, and_true]
  by_cases hc : P.c x ∈ P.C
  · simp [hc]
  · simp [EReal.add_top_of_ne_bot (P.isProper_h.ne_bot _), hc]

/-- Separable Moreau envelope splitting on `WithLp 2 (A × B)` for proper lsc convex `h₁, h₂`
and `0 < μ`. -/
theorem moreauEnvelope_prod_add {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {h₁ : A → EReal} {h₂ : B → EReal}
    (hh₁_prop : TauCeti.IsProper h₁) (hh₁_lsc : LowerSemicontinuous h₁)
    (hh₁_conv : Convex ℝ {p : A × ℝ | h₁ p.1 ≤ p.2})
    (hh₂_prop : TauCeti.IsProper h₂) (hh₂_lsc : LowerSemicontinuous h₂)
    (hh₂_conv : Convex ℝ {p : B × ℝ | h₂ p.1 ≤ p.2})
    {μ : ℝ≥0} (hμ : 0 < μ) (u : A) (v : B) :
    TauCeti.moreauEnvelope (fun q : WithLp 2 (A × B) ↦ h₁ q.fst + h₂ q.snd) μ
        (WithLp.toLp 2 (u, v)) =
      TauCeti.moreauEnvelope h₁ μ u + TauCeti.moreauEnvelope h₂ μ v := by
  set φ : WithLp 2 (A × B) → EReal := fun q ↦ h₁ q.fst + h₂ q.snd
  have hφ_prop := isProper_prod_add hh₁_prop hh₂_prop
  have hφ_lsc := lowerSemicontinuous_prod_add hh₁_prop.ne_bot hh₂_prop.ne_bot hh₁_lsc hh₂_lsc
  have hφ_conv := convex_epigraph_prod_add hh₁_prop.ne_bot hh₂_prop.ne_bot hh₁_conv hh₂_conv
  set p₁ := TauCeti.proximalMap h₁ μ u; set p₂ := TauCeti.proximalMap h₂ μ v
  set p : WithLp 2 (A × B) := WithLp.toLp 2 (p₁, p₂)
  have hp₁_top := TauCeti.apply_proximalMap_ne_top hh₁_prop hh₁_conv hh₁_lsc hμ u
  have hp₂_top := TauCeti.apply_proximalMap_ne_top hh₂_prop hh₂_conv hh₂_lsc hμ v
  have hp_sub : (μ : ℝ)⁻¹ • (WithLp.toLp 2 (u, v) - p) ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (A × B))) φ p := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hφ_prop.ne_bot p, EReal.add_ne_top hp₁_top hp₂_top, fun q ↦ ?_⟩
    have hq₁ := ((TauCeti.mem_subdifferential_iff (innerₗ A)).1
      (TauCeti.smul_sub_proximalMap_mem_subdifferential hh₁_prop hh₁_conv hh₁_lsc hμ u)).2.2 q.fst
    have hq₂ := ((TauCeti.mem_subdifferential_iff (innerₗ B)).1
      (TauCeti.smul_sub_proximalMap_mem_subdifferential hh₂_prop hh₂_conv hh₂_lsc hμ v)).2.2 q.snd
    have hinn : innerₗ (WithLp 2 (A × B)) (q - p) ((μ : ℝ)⁻¹ • (WithLp.toLp 2 (u, v) - p)) =
        innerₗ A (q.fst - p₁) ((μ : ℝ)⁻¹ • (u - p₁)) +
          innerₗ B (q.snd - p₂) ((μ : ℝ)⁻¹ • (v - p₂)) := by
      simp only [innerₗ_apply_apply, WithLp.prod_inner_apply]; rfl
    rw [hinn, EReal.coe_add]
    exact (add_add_add_comm (h₁ p₁) (h₂ p₂) _ _).le.trans (add_le_add hq₁ hq₂)
  have hp_eq : p = TauCeti.proximalMap φ μ (WithLp.toLp 2 (u, v)) :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hμ).2
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ_prop hφ_conv hμ).2 hp_sub)
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hφ_prop hφ_conv hφ_lsc hμ, ← hp_eq,
    TauCeti.moreauEnvelope_eq_toReal_add_div hh₁_prop hh₁_conv hh₁_lsc hμ u,
    TauCeti.moreauEnvelope_eq_toReal_add_div hh₂_prop hh₂_conv hh₂_lsc hμ v]
  have hfst : p.fst = p₁ := rfl; have hsnd : p.snd = p₂ := rfl
  rw [hfst, hsnd, EReal.toReal_add hp₁_top (hh₁_prop.ne_bot p₁) hp₂_top (hh₂_prop.ne_bot p₂),
    show ‖WithLp.toLp 2 (u, v) - p‖ ^ 2 = ‖u - p₁‖ ^ 2 + ‖v - p₂‖ ^ 2 from by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl]
  ring

/-- Separable Moreau-envelope splitting for `h(u) + ι_C(v)` on `WithLp 2 (H₁ × H₂)` for `0 < μ`. -/
theorem moreauEnvelope_prod_add_erealIndicator {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {h : H₁ → EReal} (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H₁ × ℝ | h p.1 ≤ p.2})
    {C : Set H₂} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) {μ : ℝ≥0}
    (hμ : 0 < μ) (u : H₁) (v : H₂) :
    TauCeti.moreauEnvelope (fun q : WithLp 2 (H₁ × H₂) ↦ h q.fst + TauCeti.erealIndicator C q.snd)
        μ (WithLp.toLp 2 (u, v)) =
      TauCeti.moreauEnvelope h μ u + (2 * (μ : ℝ))⁻¹ * Metric.infDist v C ^ 2 := by
  rw [moreauEnvelope_prod_add hh_prop hh_lsc hh_conv
    (TauCeti.isProper_erealIndicator_iff.2 hCne)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hCcl)
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hCcv) hμ u v,
    moreauEnvelope_erealIndicator_eq hCne hCcl hCcv hμ v]

/-- Subproblem objective of `combinedNCLProblem P` at `(yhat, zhat)` for `0 < μ`. -/
theorem combinedNCLProblem_subproblemObj (P : Problem X Y Z) (yhat : Y) (zhat : Z)
    {μ : ℝ≥0} (hμ : 0 < μ) (x : X) :
    (combinedNCLProblem P).subproblemObj (WithLp.toLp 2 (yhat, zhat)) μ x =
      P.f x + TauCeti.moreauEnvelope P.h μ (P.F x + (μ : ℝ) • yhat) +
        (2 * (μ : ℝ))⁻¹ * Metric.infDist (P.c x + (μ : ℝ) • zhat) P.C ^ 2 := by
  rw [Problem.subproblemObj_def]; dsimp [combinedNCLProblem]
  have harg : WithLp.toLp 2 (P.F x, P.c x) + (μ : ℝ) • WithLp.toLp 2 (yhat, zhat) =
      WithLp.toLp 2 (P.F x + (μ : ℝ) • yhat, P.c x + (μ : ℝ) • zhat) := rfl
  rw [harg, moreauEnvelope_prod_add_erealIndicator P.isProper_h P.lsc_h P.convex_h
    P.nonempty_C P.isClosed_C P.convex_C hμ, add_assoc]

/-- Matching with partial minimization over `r` (`c(x) - r ∈ P.C`) when `ρ = μ` and `0 < μ`. -/
theorem combinedNCLProblem_subproblemObj_le_ncl (P : Problem X Y Z) (yhat : Y) (zhat : Z)
    {μ : ℝ≥0} (hμ : 0 < μ) (x : X) {r : Z} (hr : P.c x - r ∈ P.C) :
    (combinedNCLProblem P).subproblemObj (WithLp.toLp 2 (yhat, zhat)) μ x ≤
      (nclSubproblemProblem P zhat μ hμ).subproblemObj yhat μ (WithLp.toLp 2 (x, r)) := by
  rw [combinedNCLProblem_subproblemObj P yhat zhat hμ x,
    nclSubproblemProblem_subproblemObj P zhat hμ yhat hμ x r]
  have hdist : Metric.infDist (P.c x + (μ : ℝ) • zhat) P.C ≤ ‖r + (μ : ℝ) • zhat‖ := by
    have hle := Metric.infDist_le_dist_of_mem (x := P.c x + (μ : ℝ) • zhat) hr
    rwa [dist_eq_norm, show P.c x + (μ : ℝ) • zhat - (P.c x - r) = r + (μ : ℝ) • zhat by abel]
      at hle
  gcongr; exact Metric.infDist_nonneg

end NCLExtension

/-! ### §5.3 Exact Penalty Method (`sec:exact_penalty_method`, `alg:exact-penalty`) -/

section ExactPenalty
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {f : X → ℝ} {F : X → Y} {p : Seminorm ℝ Y} {B : Set X} {τ : ℝ}
  {hf : ContDiff ℝ 1 f} {hF : ContDiff ℝ 1 F}
  {hBne : B.Nonempty} {hBcl : IsClosed B} {hBcv : Convex ℝ B} {hτ : 0 ≤ τ}

/-- On `x ∈ B`, the composite objective of `exactPenaltySubproblem` equals `f(x) + τ * p(F(x))`. -/
theorem exactPenaltySubproblem_compositeObj {x : X} (hxB : x ∈ B) :
    (exactPenaltySubproblem f F p B τ hf hF hBne hBcl hBcv hτ).compositeObj x =
      ((f x + τ * p (F x) : ℝ) : EReal) := by
  rw [Problem.compositeObj_def]; dsimp [exactPenaltySubproblem]
  rw [TauCeti.erealIndicator_of_mem hxB, add_zero]

/-- Specializes `exactPenaltySubproblem` to the ambient norm seminorm `normSeminorm ℝ Y`. -/
def normExactPenaltySubproblem (f : X → ℝ) (F : X → Y) (B : Set X) (τ : ℝ)
    (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBcv : Convex ℝ B) (hτ : 0 ≤ τ) : Problem X Y X :=
  exactPenaltySubproblem f F (normSeminorm ℝ Y) B τ hf hF hBne hBcl hBcv hτ

/-- On `x ∈ B`, the composite objective of `normExactPenaltySubproblem` equals
`f(x) + τ * ‖F(x)‖`. -/
theorem normExactPenaltySubproblem_compositeObj {x : X} (hxB : x ∈ B) :
    (normExactPenaltySubproblem f F B τ hf hF hBne hBcl hBcv hτ).compositeObj x =
      ((f x + τ * ‖F x‖ : ℝ) : EReal) := by
  simpa only [normExactPenaltySubproblem, coe_normSeminorm] using
    exactPenaltySubproblem_compositeObj (p := normSeminorm ℝ Y) (hf := hf) (hF := hF)
      (hBne := hBne) (hBcl := hBcl) (hBcv := hBcv) (hτ := hτ) hxB

private lemma isClosed_box {n : ℕ} (xlo xhi : EuclideanSpace ℝ (Fin n)) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (xlo i) (xhi i)} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

private lemma convex_box {n : ℕ} (xlo xhi : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (xlo i) (xhi i)} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (xlo i) (xhi i) (hx i) (hy i) ha hb hab

/-- Box-constrained exact penalty subproblem on `EuclideanSpace ℝ (Fin n)` with coordinate bounds
`xlo ≤ x ≤ xhi` and seminorm penalty `τ * p(F(x))`. -/
def boxExactPenaltySubproblem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → Y) (p : Seminorm ℝ Y)
    (xlo xhi : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hbox : ∀ i, xlo i ≤ xhi i) (hτ : 0 ≤ τ) :
    Problem (EuclideanSpace ℝ (Fin n)) Y (EuclideanSpace ℝ (Fin n)) :=
  exactPenaltySubproblem f F p {x | ∀ i, x i ∈ Set.Icc (xlo i) (xhi i)} τ hf hF
    ⟨xlo, fun i ↦ Set.left_mem_Icc.2 (hbox i)⟩ (isClosed_box xlo xhi) (convex_box xlo xhi) hτ

/-- On `xlo ≤ x ≤ xhi`, the composite objective of `boxExactPenaltySubproblem` equals
`f(x) + τ * p(F(x))`. -/
theorem boxExactPenaltySubproblem_compositeObj {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Y} {p : Seminorm ℝ Y} {xlo xhi : EuclideanSpace ℝ (Fin n)}
    {τ : ℝ} {hf : ContDiff ℝ 1 f} {hF : ContDiff ℝ 1 F} {hbox : ∀ i, xlo i ≤ xhi i} {hτ : 0 ≤ τ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, x i ∈ Set.Icc (xlo i) (xhi i)) :
    (boxExactPenaltySubproblem f F p xlo xhi τ hf hF hbox hτ).compositeObj x =
      ((f x + τ * p (F x) : ℝ) : EReal) :=
  exactPenaltySubproblem_compositeObj (f := f) (F := F) (p := p) (τ := τ)
    (hf := hf) (hF := hF) (hτ := hτ) hx

/-- Moreau decomposition dual-ball projection formula for a continuous sublinear gauge `φ`:
`v - prox_{μ φ}(v) = Metric.nearestPointProj {w | ∀ y, ⟪w, y⟫ ≤ μ * φ y} v`. -/
theorem sub_proximalMap_gauge_eq_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ)
    (hsub : ∀ y₁ y₂ : H, φ (y₁ + y₂) ≤ φ y₁ + φ y₂)
    (hhom : ∀ {a : ℝ}, 0 ≤ a → ∀ y : H, φ (a • y) = a * φ y)
    (hcont : Continuous φ) {μ : ℝ≥0} (hμ : 0 < μ) (v : H) :
    v - TauCeti.proximalMap (fun y : H ↦ ((φ y : ℝ) : EReal)) μ v =
      Metric.nearestPointProj {w : H | ∀ y : H, ⟪w, y⟫ ≤ (μ : ℝ) * φ y} v := by
  have hφ0 : φ 0 = 0 := by simpa using hhom le_rfl (0 : H)
  let K₀ : Set H := {w : H | ∀ y : H, ⟪w, y⟫ ≤ φ y}
  let K : Set H := {w : H | ∀ y : H, ⟪w, y⟫ ≤ (μ : ℝ) * φ y}
  have hK₀_ne : K₀.Nonempty := nonempty_polarSublinear hsub hhom hcont
  have hK₀_cl : IsClosed K₀ := isClosed_polarSublinear φ
  have hK₀_cv : Convex ℝ K₀ := convex_polarSublinear φ
  have hconj : TauCeti.fenchelConjugate (innerₗ H) (fun y : H ↦ ((φ y : ℝ) : EReal)) =
      TauCeti.erealIndicator K₀ := by
    ext z
    by_cases hz : z ∈ K₀
    · rw [TauCeti.erealIndicator_of_mem hz]
      refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun y ↦ ?_) ?_
      · simp only [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        rw [real_inner_comm]; linarith [hz y]
      · simpa [hφ0] using
          TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun y : H ↦ ((φ y : ℝ) : EReal)) 0 z
    · rw [TauCeti.erealIndicator_of_notMem hz]
      simp only [K₀, mem_ofPred_eq, not_forall, not_le] at hz
      obtain ⟨y₀, hy₀⟩ := hz
      have hδ : 0 < ⟪z, y₀⟫ - φ y₀ := sub_pos.2 hy₀
      refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
      set t : ℝ := max 0 ((r + 1) / (⟪z, y₀⟫ - φ y₀))
      have hval := TauCeti.sub_le_fenchelConjugate (innerₗ H)
        (fun y : H ↦ ((φ y : ℝ) : EReal)) (t • y₀) z
      simp only [innerₗ_apply_apply, ← EReal.coe_sub] at hval
      refine (EReal.coe_le_coe_iff.2 ?_).trans hval
      have hm := mul_le_mul_of_nonneg_right (le_max_right 0 ((r + 1) / (⟪z, y₀⟫ - φ y₀))) hδ.le
      rw [div_mul_cancel₀ _ hδ.ne'] at hm
      rw [real_inner_smul_left, real_inner_comm z y₀, hhom (le_max_left _ _) y₀]; linarith
  have hφ_conv : Convex ℝ {p : H × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    exact (hsub _ _).trans (by rw [hhom ha, hhom hb]; nlinarith)
  have hmor := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate
    (TauCeti.isProper_coe φ) hφ_conv
    ((continuous_coe_real_ereal.comp hcont).lowerSemicontinuous) hμ v
  rw [hconj, proximalMap_erealIndicator_eq hK₀_ne hK₀_cl hK₀_cv (inv_pos.2 hμ)] at hmor
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  set p₀ := Metric.nearestPointProj K₀ ((μ : ℝ)⁻¹ • v)
  have hunp₀ : (μ : ℝ)⁻¹ • v ∈ Metric.unpSet K₀ := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hK₀_ne hK₀_cl hK₀_cv]; trivial
  have hp₀_mem : p₀ ∈ K₀ := Metric.nearestPointProj_mem_of_mem_unpSet hunp₀
  have hp₀_opt : ∀ q₀ ∈ K₀, ⟪(μ : ℝ)⁻¹ • v - p₀, q₀ - p₀⟫ ≤ 0 :=
    ((Metric.mem_metricProjSet_iff_inner_le_zero hK₀_cv).1
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp₀)).2
  have hpK : (μ : ℝ) • p₀ ∈ K := fun y ↦ by
    rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (hp₀_mem y) hμ'.le
  have hunp : v ∈ Metric.unpSet K := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨(μ : ℝ) • p₀, hpK⟩
      (isClosed_polarSublinear _) (convex_polarSublinear _)]; trivial
  have hproj_eq : (μ : ℝ) • p₀ = Metric.nearestPointProj K v := by
    refine Metric.eq_nearestPointProj_of_mem_unpSet hunp
      ((Metric.mem_metricProjSet_iff_inner_le_zero (convex_polarSublinear _)).2
        ⟨hpK, fun q hq ↦ ?_⟩)
    have hq₀ : (μ : ℝ)⁻¹ • q ∈ K₀ := fun y ↦ by
      rw [real_inner_smul_left]; exact (inv_mul_le_iff₀ hμ').2 (hq y)
    have hinner_eq : ⟪v - (μ : ℝ) • p₀, q - (μ : ℝ) • p₀⟫ =
        (μ : ℝ) ^ 2 * ⟪(μ : ℝ)⁻¹ • v - p₀, (μ : ℝ)⁻¹ • q - p₀⟫ := by
      have hv1 : v - (μ : ℝ) • p₀ = (μ : ℝ) • ((μ : ℝ)⁻¹ • v - p₀) := by
        rw [smul_sub, smul_inv_smul₀ hμ'.ne']
      have hq1 : q - (μ : ℝ) • p₀ = (μ : ℝ) • ((μ : ℝ)⁻¹ • q - p₀) := by
        rw [smul_sub, smul_inv_smul₀ hμ'.ne']
      rw [hv1, hq1, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hinner_eq]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hp₀_opt _ hq₀)
  calc v - TauCeti.proximalMap (fun y : H ↦ ((φ y : ℝ) : EReal)) μ v
      = (μ : ℝ) • p₀ := (eq_sub_of_add_eq' hmor.symm).symm
    _ = Metric.nearestPointProj K v := hproj_eq

/-- For `0 ≤ r` and `0 < μ`, `prox_{μ (r ‖·‖)}(v)` equals
`v - Metric.nearestPointProj (Metric.closedBall 0 (μ * r)) v`. -/
theorem proximalMap_mul_norm_eq_sub_nearestPointProj_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} (hr : 0 ≤ r) {μ : ℝ≥0} (hμ : 0 < μ) (v : H) :
    TauCeti.proximalMap (fun y : H ↦ ((r * ‖y‖ : ℝ) : EReal)) μ v =
      v - Metric.nearestPointProj (Metric.closedBall (0 : H) ((μ : ℝ) * r)) v := by
  have hgauge := sub_proximalMap_gauge_eq_nearestPointProj (fun y : H ↦ r * ‖y‖)
    (fun y₁ y₂ ↦ by nlinarith [norm_add_le y₁ y₂])
    (fun ha y ↦ by rw [norm_smul, Real.norm_of_nonneg ha]; ring)
    (continuous_const.mul continuous_norm) hμ v
  have hball : {w : H | ∀ y : H, ⟪w, y⟫ ≤ (μ : ℝ) * (r * ‖y‖)} =
      Metric.closedBall (0 : H) ((μ : ℝ) * r) := by
    ext w
    rw [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun h ↦ ?_, fun hw y ↦ (real_inner_le_norm w y).trans (by nlinarith [norm_nonneg y])⟩
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]; exact mul_nonneg μ.coe_nonneg hr
    · have hww := h w; rw [real_inner_self_eq_norm_sq, sq] at hww
      exact le_of_mul_le_mul_right (by linarith) hw_pos
  rw [hball] at hgauge; rw [← hgauge, sub_sub_cancel]

/-- Explicit Hilbert block soft-thresholding formula:
`prox_{μ (r ‖·‖)}(v) = (1 - min (μ * r / ‖v‖) 1) • v`. -/
theorem proximalMap_mul_norm_eq_blockShrinkage {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} (hr : 0 ≤ r) {μ : ℝ≥0} (hμ : 0 < μ) (v : H) :
    TauCeti.proximalMap (fun y : H ↦ ((r * ‖y‖ : ℝ) : EReal)) μ v =
      (1 - min ((μ : ℝ) * r / ‖v‖) 1) • v := by
  rw [proximalMap_mul_norm_eq_sub_nearestPointProj_closedBall hr hμ v]
  set R : ℝ := (μ : ℝ) * r
  have hR : 0 ≤ R := mul_nonneg μ.coe_nonneg hr
  rcases le_or_gt ‖v‖ R with hv | hv
  · rw [Metric.nearestPointProj_of_mem (by rwa [Metric.mem_closedBall, dist_zero_right]), sub_self]
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · rw [norm_eq_zero.1 hv0.symm, smul_zero]
    · rw [min_eq_right ((one_le_div hv_pos).2 hv), sub_self, zero_smul]
  · have hv_pos : 0 < ‖v‖ := hR.trans_lt hv
    have hlt1 : R / ‖v‖ < 1 := (div_lt_one hv_pos).2 hv
    have hunp : v ∈ Metric.unpSet (Metric.closedBall (0 : H) R) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Metric.nonempty_closedBall.2 hR)
        Metric.isClosed_closedBall (convex_closedBall (0 : H) R)]; trivial
    set p : H := (R / ‖v‖) • v
    have hp_mem : p ∈ Metric.closedBall (0 : H) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    have hproj : Metric.nearestPointProj (Metric.closedBall (0 : H) R) v = p := by
      refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp
        ((Metric.mem_metricProjSet_iff_inner_le_zero (convex_closedBall (0 : H) R)).2
          ⟨hp_mem, fun q hq ↦ ?_⟩)).symm
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      rw [show v - p = (1 - R / ‖v‖) • v by simp only [p, sub_smul, one_smul],
        real_inner_smul_left]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hlt1.le) ?_
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hv_pos.ne']
      nlinarith [real_inner_le_norm v q]
    rw [hproj, min_eq_left hlt1.le, sub_smul, one_smul]

/-- On `EuclideanSpace ℝ (Fin p)`, `prox_{μ (r ‖·‖₁)}(v)` equals
`EuclideanSpace.softThreshold (μ * r) v`. -/
theorem proximalMap_mul_l1_eq_softThreshold {p : ℕ} {r : ℝ} (hr : 0 ≤ r) {μ : ℝ≥0} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin p)) :
    TauCeti.proximalMap (fun y : EuclideanSpace ℝ (Fin p) ↦ ((r * ∑ i, |y i| : ℝ) : EReal)) μ v =
      EuclideanSpace.softThreshold ((μ : ℝ) * r) v := by
  let h₁ : EuclideanSpace ℝ (Fin p) → EReal := fun y ↦ ((r * ∑ i, |y i| : ℝ) : EReal)
  have hh₁_lsc : LowerSemicontinuous h₁ := by
    refine (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous; fun_prop
  have hh₁_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | h₁ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [h₁, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have hsum : (∑ i : Fin p, |(a • q₁.1 + b • q₂.1) i|) ≤
        a * (∑ i : Fin p, |q₁.1 i|) + b * (∑ i : Fin p, |q₂.1 i|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * q₁.1 i + b * q₂.1 i|
          ≤ |a * q₁.1 i| + |b * q₂.1 i| := abs_add_le _ _
        _ = a * |q₁.1 i| + b * |q₂.1 i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_le_mul_of_nonneg_left hsum hr, mul_le_mul_of_nonneg_left hq₁ ha,
      mul_le_mul_of_nonneg_left hq₂ hb]
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  symm
  refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_coe _) hh₁_conv hh₁_lsc hμ).2 ?_
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ, dist_eq_norm, dist_eq_norm]
  dsimp only [h₁]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hdiv := div_le_div_of_nonneg_right ((EuclideanSpace.proximal_le_forall_iff_eq_softThreshold
    (mul_nonneg hμ'.le hr) v (EuclideanSpace.softThreshold ((μ : ℝ) * r) v)).2 rfl z) hμ'.le
  have hleft : ((1 / 2 : ℝ) * ‖v - EuclideanSpace.softThreshold ((μ : ℝ) * r) v‖ ^ 2 +
      (μ : ℝ) * r * ∑ i, |(EuclideanSpace.softThreshold ((μ : ℝ) * r) v) i|) / (μ : ℝ) =
      r * ∑ i, |(EuclideanSpace.softThreshold ((μ : ℝ) * r) v) i| +
        ‖v - EuclideanSpace.softThreshold ((μ : ℝ) * r) v‖ ^ 2 / (2 * (μ : ℝ)) := by
    field_simp; ring
  have hright : ((1 / 2 : ℝ) * ‖v - z‖ ^ 2 + (μ : ℝ) * r * ∑ i, |z i|) / (μ : ℝ) =
      r * ∑ i, |z i| + ‖v - z‖ ^ 2 / (2 * (μ : ℝ)) := by
    field_simp; ring
  linarith

/-- Closed-form geometric formula `τ_k = τ_0 * κ_τ ^ k` in `AlgExactPenalty`. -/
theorem AlgExactPenalty.tau_eq (A : AlgExactPenalty f F p B hf hF hBne hBcl hBcv) (k : ℕ) :
    A.tau k = A.tau 0 * A.kappaTau ^ k := by
  induction k with | zero => simp | succ k ih => rw [A.tau_succ k, ih, pow_succ]; ring

/-- Closed-form geometric formula `ε_k = ε_0 * κ_ε ^ k` in `AlgExactPenalty`. -/
theorem AlgExactPenalty.eps_eq (A : AlgExactPenalty f F p B hf hF hBne hBcl hBcv) (k : ℕ) :
    A.eps k = A.eps 0 * A.kappaEps ^ k := by
  induction k with | zero => simp | succ k ih => rw [A.eps_succ k, ih, pow_succ]; ring

/-- Penalty parameters diverge to `+∞` (`τ_k → +∞`) in `AlgExactPenalty`. -/
theorem AlgExactPenalty.tau_tendsto_atTop (A : AlgExactPenalty f F p B hf hF hBne hBcl hBcv) :
    Tendsto A.tau atTop atTop := by
  rw [show A.tau = fun k ↦ A.tau 0 * A.kappaTau ^ k from funext A.tau_eq]
  exact Filter.Tendsto.const_mul_atTop (A.tau_pos 0)
    (tendsto_pow_atTop_atTop_of_one_lt A.one_lt_kappaTau)

/-- Stationarity tolerances vanish (`ε_k → 0`) in `AlgExactPenalty`. -/
theorem AlgExactPenalty.eps_tendsto_zero (A : AlgExactPenalty f F p B hf hF hBne hBcl hBcv) :
    Tendsto A.eps atTop (𝓝 0) := by
  rw [show A.eps = fun k ↦ A.eps 0 * A.kappaEps ^ k from funext A.eps_eq]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one A.kappaEps_pos.le A.kappaEps_lt_one).const_mul (A.eps 0)

/-- Casts `minimize f(x) subject to F(x) = 0, x ∈ B` into `Problem X Y X` with `h = ι_{0}` and
`c = id`. -/
def eqConstrainedAsProblem (f : X → ℝ) (F : X → Y) (B : Set X)
    (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBcv : Convex ℝ B) : Problem X Y X where
  f := f; F := F; c := id; h := TauCeti.erealIndicator {(0 : Y)}; C := B
  contDiff_f := hf; contDiff_F := hF; contDiff_c := contDiff_id
  isProper_h := TauCeti.isProper_erealIndicator_iff.2 (singleton_nonempty (0 : Y))
  lsc_h := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  convex_h := TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton (0 : Y))
  nonempty_C := hBne; isClosed_C := hBcl; convex_C := hBcv

/-- Exact stationarity transfer from `exactPenaltySubproblem` to `eqConstrainedAsProblem`
when `F(x) = 0`. -/
theorem isKKT_eqConstrained_of_isKKT_exactPenalty {x : X}
    (hkkt : (exactPenaltySubproblem f F p B τ hf hF hBne hBcl hBcv hτ).IsKKT x) (hFx : F x = 0) :
    (eqConstrainedAsProblem f F B hf hF hBne hBcl hBcv).IsKKT x := by
  rw [Problem.isKKT_def, Problem.isFeasible_def] at hkkt ⊢
  obtain ⟨⟨_, hxB⟩, y, z, _, hz, hgrad⟩ := hkkt
  rw [Problem.gradF_def, Problem.adjF_def, Problem.adjC_def] at hgrad ⊢
  dsimp [exactPenaltySubproblem, eqConstrainedAsProblem] at hz hgrad ⊢
  refine ⟨⟨by simp [hFx], hxB⟩, y, z, ?_, hz, hgrad⟩
  rw [hFx]
  exact (mem_subdifferential_erealIndicator_iff (mem_singleton (0 : Y))).2
    (VariationalAnalysis.mem_convexNormalCone_iff.2 ⟨mem_singleton 0, fun w hw ↦ by
      rw [mem_singleton_iff.1 hw, sub_self, inner_zero_right]⟩)

/-- Approximate stationarity stopping sufficiency in `AlgExactPenalty` when `ε_k ≤ ε` and
`‖F(x_k)‖ ≤ ε`. -/
theorem AlgExactPenalty.isEpsKKT_eqConstrained_of_le
    (A : AlgExactPenalty f F p B hf hF hBne hBcl hBcv) {k : ℕ} {ε : ℝ}
    (heps : A.eps k ≤ ε) (hFeas : ‖F (A.x k)‖ ≤ ε) :
    (eqConstrainedAsProblem f F B hf hF hBne hBcl hBcv).IsEpsKKT ε (A.x k) := by
  obtain ⟨_, y, w, z, _, _, hw, hz, hgrad, _, hxw⟩ :=
    (Problem.isEpsKKT_iff _).1 (A.subproblem_epsKKT k)
  rw [Problem.isEpsKKT_def]
  rw [Problem.gradF_def, Problem.adjF_def, Problem.adjC_def] at hgrad ⊢
  dsimp [exactPenaltySubproblem, eqConstrainedAsProblem] at hw hz hgrad hxw ⊢
  refine ⟨0, y, w, z, by simp, ?_, hw, hz, hgrad.trans heps, ?_, hxw.trans heps⟩
  · exact (mem_subdifferential_erealIndicator_iff (mem_singleton (0 : Y))).2
      (VariationalAnalysis.mem_convexNormalCone_iff.2 ⟨mem_singleton 0, fun q hq ↦ by
        rw [mem_singleton_iff.1 hq, sub_self, inner_zero_right]⟩)
  · simpa only [sub_zero] using hFeas

end ExactPenalty

/-! ### §5.4 Proximal Operator of a Composite Sum (`sec:prox_composite_sum`) -/

section CompositeProximalSum
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : X → Y} {h : Y → EReal} {C : Set X} {g : X → EReal} {u : X} {lam : ℝ≥0} {hlam : 0 < lam}
  {hF : ContDiff ℝ 1 F} {hh_prop : TauCeti.IsProper h} {hh_lsc : LowerSemicontinuous h}
  {hh_conv : Convex ℝ {p : Y × ℝ | h p.1 ≤ p.2}}
  {hCne : C.Nonempty} {hCcl : IsClosed C} {hCcv : Convex ℝ C}
  {hg_prop : TauCeti.IsProper g} {hg_lsc : LowerSemicontinuous g}
  {hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}}

private lemma iInf_add_erealIndicator_epigraph {α : Type*} (g : α → EReal)
    (hg_bot : ∀ x, g x ≠ ⊥) (x : α) (a : ℝ) {b : EReal} (hb_bot : b ≠ ⊥) :
    (⨅ t : ℝ, ((a + t : ℝ) : EReal) + b +
      TauCeti.erealIndicator {q : WithLp 2 (α × ℝ) | g q.fst ≤ (q.snd : EReal)}
        (WithLp.toLp 2 (x, t))) = (a : EReal) + b + g x := by
  rcases eq_or_ne (g x) ⊤ with hgx_top | hgx_top
  · have hterm (t : ℝ) : ((a + t : ℝ) : EReal) + b +
        TauCeti.erealIndicator {q : WithLp 2 (α × ℝ) | g q.fst ≤ (q.snd : EReal)}
          (WithLp.toLp 2 (x, t)) = ⊤ := by
      rw [TauCeti.erealIndicator_of_notMem (by simp [hgx_top]),
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hb_bot⟩)]
    simp_rw [hterm, hgx_top, iInf_const]
    exact (EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hb_bot⟩)).symm
  · set r : ℝ := (g x).toReal
    have hr : (r : EReal) = g x := EReal.coe_toReal hgx_top (hg_bot x)
    have hcomm : ((a + r : ℝ) : EReal) + b = (a : EReal) + b + (r : EReal) := by
      rcases eq_or_ne b ⊤ with rfl | hb_top
      · rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      · rw [← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
        congr 1; ring
    rw [← hr, ← hcomm]
    refine le_antisymm ((iInf_le _ r).trans ?_) (le_iInf fun t ↦ ?_)
    · rw [TauCeti.erealIndicator_of_mem (by simp [hr]), add_zero]
    · by_cases ht : WithLp.toLp 2 (x, t) ∈ {q : WithLp 2 (α × ℝ) | g q.fst ≤ (q.snd : EReal)}
      · rw [TauCeti.erealIndicator_of_mem ht, add_zero]
        have hrt : r ≤ t := EReal.coe_le_coe_iff.1 (hr.trans_le ht); gcongr
      · rw [TauCeti.erealIndicator_of_notMem ht,
          EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hb_bot⟩)]
        exact le_top

/-- Casts `minimize (2 * λ)⁻¹ * ‖x - u‖² + h(F(x)) + ι_C(x)` (`0 < λ`) into `Problem X Y X`. -/
def compositeProxIndicatorProblem (F : X → Y) (h : Y → EReal) (C : Set X) (u : X) (lam : ℝ≥0)
    (hlam : 0 < lam) (hF : ContDiff ℝ 1 F) (hh_prop : TauCeti.IsProper h)
    (hh_lsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : Y × ℝ | h p.1 ≤ p.2})
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) : Problem X Y X where
  f x := (2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2; F := F; c := id; h := h; C := C
  contDiff_f :=
    (contDiff_const.inv fun _ ↦ mul_ne_zero two_ne_zero (NNReal.coe_pos.2 hlam).ne').mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  contDiff_F := hF; contDiff_c := contDiff_id
  isProper_h := hh_prop; lsc_h := hh_lsc; convex_h := hh_conv
  nonempty_C := hCne; isClosed_C := hCcl; convex_C := hCcv

/-- Composite objective of `compositeProxIndicatorProblem`. -/
theorem compositeProxIndicatorProblem_compositeObj (x : X) :
    (compositeProxIndicatorProblem F h C u lam hlam hF hh_prop hh_lsc hh_conv
        hCne hCcl hCcv).compositeObj x =
      (((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 : ℝ) : EReal) + h (F x) + TauCeti.erealIndicator C x := by
  rw [Problem.compositeObj_def]; rfl

/-- Subproblem objective of `compositeProxIndicatorProblem` for `0 < μ`. -/
theorem compositeProxIndicatorProblem_subproblemObj (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ) (x : X) :
    (compositeProxIndicatorProblem F h C u lam hlam hF hh_prop hh_lsc hh_conv
        hCne hCcl hCcv).subproblemObj yhat μ x =
      (2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 + TauCeti.moreauEnvelope h μ (F x + (μ : ℝ) • yhat) :=
  (Problem.subproblemObj_def _ yhat μ x).trans
    ((congrArg ((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 + ·)
      (TauCeti.moreauEnvelope_eq_toReal_add_div hh_prop hh_conv hh_lsc hμ _)).trans
      (congrArg ((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 + ·)
        (TauCeti.moreauEnvelope_eq_toReal_add_div hh_prop hh_conv hh_lsc hμ _).symm))

/-- Epigraph reformulation of `minimize (2 * λ)⁻¹ * ‖x - u‖² + h(F(x)) + g(x)` (`0 < λ`) on
`WithLp 2 (X × ℝ)` with epigraph constraint `g(x) ≤ t`, keeping `g` unsmoothed under `ŷ : Y`. -/
def compositeProxEpigraphProblem (F : X → Y) (h : Y → EReal) (g : X → EReal) (u : X)
    (lam : ℝ≥0) (hlam : 0 < lam) (hF : ContDiff ℝ 1 F) (hh_prop : TauCeti.IsProper h)
    (hh_lsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : Y × ℝ | h p.1 ≤ p.2})
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) :
    Problem (WithLp 2 (X × ℝ)) Y (WithLp 2 (X × ℝ)) where
  f q := (2 * (lam : ℝ))⁻¹ * ‖q.fst - u‖ ^ 2 + q.snd; F q := F q.fst; c := id; h := h
  C := {q : WithLp 2 (X × ℝ) | g q.fst ≤ (q.snd : EReal)}
  contDiff_f :=
    ((contDiff_const.inv fun _ ↦ mul_ne_zero two_ne_zero (NNReal.coe_pos.2 hlam).ne').mul
      ((contDiff_norm_sq ℝ).comp ((WithLp.fstL 2 ℝ X ℝ).contDiff.sub contDiff_const))).add
      (WithLp.sndL 2 ℝ X ℝ).contDiff
  contDiff_F := hF.comp (WithLp.fstL 2 ℝ X ℝ).contDiff; contDiff_c := contDiff_id
  isProper_h := hh_prop; lsc_h := hh_lsc; convex_h := hh_conv
  nonempty_C := by
    obtain ⟨x₀, hx₀⟩ := hg_prop.exists_ne_top
    exact ⟨WithLp.toLp 2 (x₀, (g x₀).toReal), by simp [EReal.coe_toReal hx₀ (hg_prop.ne_bot x₀)]⟩
  isClosed_C :=
    (lowerSemicontinuous_iff_isClosed_epigraph.1 hg_lsc).preimage
      ((WithLp.continuous_fst 2 X ℝ).prodMk
        (continuous_coe_real_ereal.comp (WithLp.continuous_snd 2 X ℝ)))
  convex_C := fun _ hq₁ _ hq₂ _ _ ha hb hab ↦ hg_conv hq₁ hq₂ ha hb hab

/-- Infimum over `t : ℝ` of the composite objective of `compositeProxEpigraphProblem`. -/
theorem iInf_compositeProxEpigraphProblem_compositeObj (x : X) :
    (⨅ t : ℝ, (compositeProxEpigraphProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
        hg_prop hg_lsc hg_conv).compositeObj (WithLp.toLp 2 (x, t))) =
      (((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 : ℝ) : EReal) + h (F x) + g x := by
  have hobj (t : ℝ) :
      (compositeProxEpigraphProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
          hg_prop hg_lsc hg_conv).compositeObj (WithLp.toLp 2 (x, t)) =
        (((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 + t : ℝ) : EReal) + h (F x) +
          TauCeti.erealIndicator {q : WithLp 2 (X × ℝ) | g q.fst ≤ (q.snd : EReal)}
            (WithLp.toLp 2 (x, t)) := Problem.compositeObj_def _ _
  simp_rw [hobj]
  exact iInf_add_erealIndicator_epigraph g hg_prop.ne_bot x
    ((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2) (hh_prop.ne_bot (F x))

/-- For `0 < μ`, minimizing the epigraph-constrained subproblem of `compositeProxEpigraphProblem`
over `t : ℝ` yields `(2 * λ)⁻¹ * ‖x - u‖² + h_μ(F(x) + μ • ŷ) + g(x)` with unsmoothed `g(x)`. -/
theorem iInf_compositeProxEpigraphProblem_subproblem (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ) (x : X) :
    (⨅ t : ℝ,
      (((compositeProxEpigraphProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
          hg_prop hg_lsc hg_conv).subproblemObj yhat μ (WithLp.toLp 2 (x, t)) : ℝ) : EReal) +
        TauCeti.erealIndicator
          (compositeProxEpigraphProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
            hg_prop hg_lsc hg_conv).C (WithLp.toLp 2 (x, t))) =
      (((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 +
        TauCeti.moreauEnvelope h μ (F x + (μ : ℝ) • yhat) : ℝ) : EReal) + g x := by
  have hsub (t : ℝ) :
      (compositeProxEpigraphProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
          hg_prop hg_lsc hg_conv).subproblemObj yhat μ (WithLp.toLp 2 (x, t)) =
        (2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 +
          TauCeti.moreauEnvelope h μ (F x + (μ : ℝ) • yhat) + t := by
    rw [Problem.subproblemObj_def]; dsimp [compositeProxEpigraphProblem]
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hh_prop hh_conv hh_lsc hμ]; ring
  simp_rw [hsub]
  simpa only [compositeProxEpigraphProblem, add_zero] using
    iInf_add_erealIndicator_epigraph g hg_prop.ne_bot x
      ((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 + TauCeti.moreauEnvelope h μ (F x + (μ : ℝ) • yhat))
      EReal.zero_ne_bot

/-- Alternative product-regularizer reformulation casting
`minimize (2 * λ)⁻¹ * ‖x - u‖² + h(F(x)) + g(x)` (`0 < λ`) into `Problem X (WithLp 2 (Y × X)) X`
via `F'(x) = (F(x), x)` and `h'(y, v) = h(y) + g(v)`. -/
def compositeProxProblem (F : X → Y) (h : Y → EReal) (g : X → EReal) (u : X) (lam : ℝ≥0)
    (hlam : 0 < lam) (hF : ContDiff ℝ 1 F) (hh_prop : TauCeti.IsProper h)
    (hh_lsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : Y × ℝ | h p.1 ≤ p.2})
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) : Problem X (WithLp 2 (Y × X)) X where
  f x := (2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2; F x := WithLp.toLp 2 (F x, x); c := 0
  h q := h q.fst + g q.snd; C := {(0 : X)}
  contDiff_f :=
    (contDiff_const.inv fun _ ↦ mul_ne_zero two_ne_zero (NNReal.coe_pos.2 hlam).ne').mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  contDiff_F :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y X).symm.contDiff.comp (hF.prodMk contDiff_id)
  contDiff_c := contDiff_const; isProper_h := isProper_prod_add hh_prop hg_prop
  lsc_h := lowerSemicontinuous_prod_add hh_prop.ne_bot hg_prop.ne_bot hh_lsc hg_lsc
  convex_h := convex_epigraph_prod_add hh_prop.ne_bot hg_prop.ne_bot hh_conv hg_conv
  nonempty_C := singleton_nonempty (0 : X); isClosed_C := isClosed_singleton
  convex_C := convex_singleton (0 : X)

/-- Composite objective of `compositeProxProblem`. -/
theorem compositeProxProblem_compositeObj (x : X) :
    (compositeProxProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
        hg_prop hg_lsc hg_conv).compositeObj x =
      (((2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 : ℝ) : EReal) + h (F x) + g x := by
  rw [Problem.compositeObj_def]; dsimp [compositeProxProblem]
  rw [TauCeti.erealIndicator_of_mem (mem_singleton (0 : X)), add_zero, add_assoc]

/-- Subproblem objective of `compositeProxProblem` for `0 < μ`. -/
theorem compositeProxProblem_subproblemObj (yhat : Y) (xhat : X) {μ : ℝ≥0} (hμ : 0 < μ) (x : X) :
    (compositeProxProblem F h g u lam hlam hF hh_prop hh_lsc hh_conv
        hg_prop hg_lsc hg_conv).subproblemObj (WithLp.toLp 2 (yhat, xhat)) μ x =
      (2 * (lam : ℝ))⁻¹ * ‖x - u‖ ^ 2 +
        TauCeti.moreauEnvelope h μ (F x + (μ : ℝ) • yhat) +
        TauCeti.moreauEnvelope g μ (x + (μ : ℝ) • xhat) := by
  rw [Problem.subproblemObj_def]; dsimp [compositeProxProblem]
  have harg : WithLp.toLp 2 (F x, x) + (μ : ℝ) • WithLp.toLp 2 (yhat, xhat) =
      WithLp.toLp 2 (F x + (μ : ℝ) • yhat, x + (μ : ℝ) • xhat) := rfl
  rw [harg, moreauEnvelope_prod_add hh_prop hh_lsc hh_conv hg_prop hg_lsc hg_conv hμ, add_assoc]

end CompositeProximalSum
end Papers.arxiv_2609_29521
end
end
