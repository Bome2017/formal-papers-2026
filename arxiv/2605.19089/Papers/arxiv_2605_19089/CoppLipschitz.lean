module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19089.ConvexityAndReachability
public import Papers.arxiv_2605_19089.DomainClarke
public import Papers.arxiv_2605_19089.Problem

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# RDDP Backward Cut-Generation Pass, Uniform Lipschitz Continuity, and Value Lower Bounds

Formalizes Section 3.1.1 (`sub2sec:backward_cut_pass`) and Section 3.2 Propositions 1–2
(`prop:Lipschitz`, `prop:bound_of_value_function`) of `arXiv:2605.19089v2 (2026-10-30)` under
standard Lean axioms:

1. **Backward cut-generation pass (`RddpCutPass`, Eqs. 8–10)**: cut-based value approximations
   `RddpCutPass.cutApproxValue` (`\mathcal{V}_k^p`) and `RddpCutPass.oneStepApproxValue`
   (`\widehat{\mathcal{V}}_k^p`), stage-tail congruence (`cutApproxValue_congr`,
   `oneStepApproxValue_congr`), bounded subgradient admissibility (`IsBoundedSubgradCutPass`), and
   Clarke cut-pass compatibility (`IsClarkeCutPass`, `IsClarkeCutPass.isBoundedSubgradCutPass`).
2. **Uniform Lipschitz & subgradient bounds (Proposition 1)**: `p`-independent stage Lipschitz
   constants `C_V k > 0`, convexity and `C_V`-Lipschitzness on `\mathcal{B}_k` for every
   `IsBoundedSubgradCutPass P C_V C` (`exists_uniform_lipschitz_subgrad`, `prop_lipschitz_rddp_v2`),
   existence for nonempty reachable sample sets (`exists_clarkeCutPass_of_sampleSet`), and derived
   `IsClarkeCutPass` forms (`exists_uniform_lipschitz_rddp`, `prop_lipschitz_rddp`).
3. **Pointwise value-function sandwich (Proposition 2, Eq. 16)**: lower-bound chain
   `\mathcal{V}_k^p(x_k) ≤ \widehat{\mathcal{V}}_k^p(x_k) ≤ V_k^*(x_k) ≤ J_k(x, u)` and
   exactness at sampled states for `IsBoundedSubgradCutPass` (`*_of_subgrad`) and derived
   `IsClarkeCutPass` compatibility theorems.

## Main declarations

- `Papers.arxiv_2605_19089.RddpCutPass`, `RddpCutPass.cutApproxValue`,
  `RddpCutPass.oneStepApproxValue`, `cutApproxValue_congr`, `oneStepApproxValue_congr`,
  `IsBoundedSubgradCutPass`, `isBoundedSubgradCutPass_def`, `isBoundedSubgradCutPass_iff`,
  `IsClarkeCutPass`, `IsClarkeCutPass.isBoundedSubgradCutPass`
- `Papers.arxiv_2605_19089.exists_uniform_lipschitz_subgrad`, `prop_lipschitz_rddp_v2`,
  `convexOn_cutApproxValue_of_subgrad`, `convexOn_oneStepApproxValue_of_subgrad`,
  `continuousOn_cutApproxValue_of_subgrad`, `continuousOn_oneStepApproxValue_of_subgrad`,
  `exists_uniform_lipschitz_rddp`, `prop_lipschitz_rddp`, `exists_clarkeCutPass_of_sampleSet`
- `Papers.arxiv_2605_19089.cutApproxValue_le_oneStepApproxValue_of_subgrad`,
  `cutApproxValue_eq_oneStepApproxValue_of_mem_sampleSet_of_subgrad`,
  `cutApproxValue_le_valueFunction_of_subgrad`, `oneStepApproxValue_le_valueFunction_of_subgrad`,
  `prop_bound_of_value_function_of_subgrad`,
  `prop_bound_of_value_function_of_isFeasibleTrajectory_subgrad`,
  `prop_bound_of_value_function`, `prop_bound_of_value_function_of_isFeasibleTrajectory`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 3.1.1 (`sub2sec:backward_cut_pass`), Eqs. (`eq:approximation_terminal_value`),
  (`eq:approximate_value_function_backward`), (`eq:support_plane`)
- Section 3.2 (`subsec:optimality_adrp_copp`) & Appendix B: Proposition `\label{prop:Lipschitz}`,
  Proposition `\label{prop:bound_of_value_function}`, Eq. (`eq:bound_of_value_function`), and
  Eq. (`eq:proof_ardp_previous_sample`)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2605_19089

/-! ### 1. Backward Cut-Generation Pass (Section 3.1.1, Eqs. 8–10) -/

section BackwardCutPass

/-- Cut-generation pass configuration at loop `p` of RDDP, storing nonempty stage sample sets
`\mathcal{S}_k^p` and cut slopes `g_k^i` at sampled states. -/
structure RddpCutPass (d N : ℕ) where
  /-- Sampled state set `\mathcal{S}_k^p` at stage `k : Fin N`. -/
  sampleSet : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d))
  /-- Each stage sample set `\mathcal{S}_k^p` is nonempty (`I_k^p ≥ 1`). -/
  sampleSet_nonempty : ∀ k : Fin N, (sampleSet k).Nonempty
  /-- Cut slope map assigning `g_k^i ∈ ℝ^d` to each sampled state `x_k^i` at stage `k`. -/
  cutSlope : (k : Fin N) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

namespace RddpCutPass

private def oneStepFromNext {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (k : Fin N) (vNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun u ↦ P.stageCost k x u + vNext (P.dynMat k x + u • P.dynVec k)) ''
    P.admissibleControlSet k x)

private def cutStepAt {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) (k : Fin N)
    (vNext : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (C.sampleSet k).sup' (C.sampleSet_nonempty k) fun xi ↦
    oneStepFromNext P k vNext xi + ⟪C.cutSlope k xi, x - xi⟫_ℝ

private def cutApproxFromEnd {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) :
    (r : ℕ) → r ≤ N → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, _, x => P.termCost x
  | r + 1, hr, x =>
      C.cutStepAt P ⟨N - (r + 1), by omega⟩ (C.cutApproxFromEnd P r (by omega)) x

private lemma cutApproxFromEnd_congr_idx {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) {r₁ r₂ : ℕ} (heq : r₁ = r₂)
    (hr₁ : r₁ ≤ N) (hr₂ : r₂ ≤ N) :
    C.cutApproxFromEnd P r₁ hr₁ = C.cutApproxFromEnd P r₂ hr₂ := by
  subst heq; rfl

/-- Cut-based lower approximate value function `\mathcal{V}_k^p` defined recursively from `k = N`
down to `0` by Eqs. (8)–(10). -/
def cutApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) (k : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C.cutApproxFromEnd P (N - (k : ℕ)) (Nat.sub_le N (k : ℕ)) x

/-- One-step backward Bellman approximate value function `\widehat{\mathcal{V}}_k^p` at stage
`k : Fin N` defined by Eq. (9). -/
def oneStepApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun u ↦ P.stageCost k x u + C.cutApproxValue P k.succ (P.dynMat k x + u • P.dynVec k)) ''
    P.admissibleControlSet k x)

/-- Terminal boundary condition `\mathcal{V}_N^p(x) = \Phi(x)` (Eq. 8). -/
@[simp] theorem cutApproxValue_last {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) (x : EuclideanSpace ℝ (Fin d)) :
    C.cutApproxValue P (Fin.last N) x = P.termCost x :=
  congrFun (C.cutApproxFromEnd_congr_idx P (by simp) (Nat.sub_le N _) (Nat.zero_le N)) x

/-- Definitional characterization of `\widehat{\mathcal{V}}_k^p(x)` (Eq. 9). -/
theorem oneStepApproxValue_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    C.oneStepApproxValue P k x =
      sInf ((fun u ↦
        P.stageCost k x u + C.cutApproxValue P k.succ (P.dynMat k x + u • P.dynVec k)) ''
        P.admissibleControlSet k x) := by
  rfl

/-- Supporting-hyperplane recursion for `\mathcal{V}_k^p(x)` at stage `k < N` (Eq. 10). -/
theorem cutApproxValue_castSucc {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (C : RddpCutPass d N) (P : OppProgram d N ιf ιh) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    C.cutApproxValue P k.castSucc x =
      (C.sampleSet k).sup' (C.sampleSet_nonempty k) fun xi ↦
        C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, x - xi⟫_ℝ := by
  let r : ℕ := N - 1 - (k : ℕ)
  have heq1 : C.cutApproxValue P k.castSucc x = C.cutApproxFromEnd P (r + 1) (by omega) x :=
    congrFun (C.cutApproxFromEnd_congr_idx P (by simp [r]; omega) _ (by omega)) x
  have hk : (⟨N - (r + 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp [r]; omega)
  have hv : C.cutApproxFromEnd P r (by omega) = C.cutApproxValue P k.succ :=
    C.cutApproxFromEnd_congr_idx P (by simp [r]; omega) (by omega) _
  rw [heq1]
  change C.cutStepAt P ⟨N - (r + 1), _⟩ (C.cutApproxFromEnd P r _) x = _
  rw [hk, hv]; rfl

end RddpCutPass

private lemma backwardInduction_fin {N : ℕ} {P : Fin (N + 1) → Prop}
    (hlast : P (Fin.last N)) (hstep : ∀ k : Fin N, P k.succ → P k.castSucc) :
    ∀ k : Fin (N + 1), P k := by
  suffices h : ∀ r : ℕ, (hr : r ≤ N) → P ⟨N - r, by omega⟩ from fun k ↦
    (Fin.ext (by dsimp; omega) : (⟨N - (N - (k : ℕ)), by omega⟩ : Fin (N + 1)) = k) ▸
      h (N - (k : ℕ)) (Nat.sub_le N k)
  intro r; induction r with
  | zero =>
      intro _; exact (Fin.ext (by simp) : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N) ▸ hlast
  | succ r ih =>
      intro hr
      let k : Fin N := ⟨N - (r + 1), by omega⟩
      have hcs : k.castSucc = ⟨N - (r + 1), by omega⟩ := rfl
      exact hcs ▸ hstep k ((Fin.ext (by dsimp [k]; omega) : k.succ =
        ⟨N - r, by omega⟩) ▸ ih (by omega))

/-- Stage-tail congruence for `cutApproxValue`: `\mathcal{V}_k^p` depends only on `sampleSet j`
and `cutSlope j` for stages `(k : ℕ) ≤ (j : ℕ)`. -/
theorem cutApproxValue_congr {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) {C₁ C₂ : RddpCutPass d N} {k : Fin (N + 1)}
    (hsample : ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) → C₁.sampleSet j = C₂.sampleSet j)
    (hslope : ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
      ∀ xi ∈ C₁.sampleSet j, C₁.cutSlope j xi = C₂.cutSlope j xi) :
    C₁.cutApproxValue P k = C₂.cutApproxValue P k := by
  revert hsample hslope
  refine backwardInduction_fin (P := fun t ↦
      (∀ j : Fin N, (t : ℕ) ≤ (j : ℕ) → C₁.sampleSet j = C₂.sampleSet j) →
      (∀ j : Fin N, (t : ℕ) ≤ (j : ℕ) →
        ∀ xi ∈ C₁.sampleSet j, C₁.cutSlope j xi = C₂.cutSlope j xi) →
      C₁.cutApproxValue P t = C₂.cutApproxValue P t) (fun _ _ ↦ by ext x; simp) ?_ k
  intro j ih hs hsl
  have hone : C₁.oneStepApproxValue P j = C₂.oneStepApproxValue P j := by
    have hnext := ih (fun m hm ↦ hs m (by simp at hm ⊢; omega))
      (fun m hm ↦ hsl m (by simp at hm ⊢; omega))
    ext z; simp [RddpCutPass.oneStepApproxValue_def, hnext]
  ext x; rw [C₁.cutApproxValue_castSucc P j x, C₂.cutApproxValue_castSucc P j x]
  refine Finset.sup'_congr (C₁.sampleSet_nonempty j) (hs j (by simp)) fun xi hxi ↦ ?_
  rw [hone, hsl j (by simp) xi hxi]

/-- Stage-tail congruence for `oneStepApproxValue`: `\widehat{\mathcal{V}}_k^p` depends only on
`sampleSet j` and `cutSlope j` for strictly later stages `(k : ℕ) < (j : ℕ)`. -/
theorem oneStepApproxValue_congr {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) {C₁ C₂ : RddpCutPass d N} {k : Fin N}
    (hsample : ∀ j : Fin N, (k : ℕ) < (j : ℕ) → C₁.sampleSet j = C₂.sampleSet j)
    (hslope : ∀ j : Fin N, (k : ℕ) < (j : ℕ) →
      ∀ xi ∈ C₁.sampleSet j, C₁.cutSlope j xi = C₂.cutSlope j xi) :
    C₁.oneStepApproxValue P k = C₂.oneStepApproxValue P k := by
  have hnext : C₁.cutApproxValue P k.succ = C₂.cutApproxValue P k.succ :=
    cutApproxValue_congr P (fun j hj ↦ hsample j (by simpa [Fin.val_succ] using hj))
      (fun j hj ↦ hslope j (by simpa [Fin.val_succ] using hj))
  ext x; simp [RddpCutPass.oneStepApproxValue_def, hnext]

/-- Predicate stating that `C` is a valid RDDP backward cut-generation pass for `P`: every stage
sample set lies in `\mathcal{B}_k` and every cut slope `g_k^i` belongs to the domain-restricted
Clarke generalized gradient `\partial^\circ_{\mathcal{B}_k} \widehat{\mathcal{V}}_k^p(x_k^i)`. -/
def IsClarkeCutPass {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) : Prop :=
  (∀ k : Fin N, (C.sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      P.backwardReachableSet k.castSucc) ∧
    ∀ k : Fin N, ∀ xi ∈ C.sampleSet k,
      C.cutSlope k xi ∈
        domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) xi

/-- Definitional unfolding of `IsClarkeCutPass`. -/
theorem isClarkeCutPass_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) :
    IsClarkeCutPass P C =
      ((∀ k : Fin N, (C.sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
          P.backwardReachableSet k.castSucc) ∧
        ∀ k : Fin N, ∀ xi ∈ C.sampleSet k,
          C.cutSlope k xi ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (C.oneStepApproxValue P k) xi) := by
  rfl

/-- Logical characterization of `IsClarkeCutPass`. -/
@[simp, grind =] theorem isClarkeCutPass_iff {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {C : RddpCutPass d N} :
    IsClarkeCutPass P C ↔
      (∀ k : Fin N, (C.sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
          P.backwardReachableSet k.castSucc) ∧
        ∀ k : Fin N, ∀ xi ∈ C.sampleSet k,
          C.cutSlope k xi ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (C.oneStepApproxValue P k) xi :=
  Iff.rfl

/-- Predicate stating that `C` is a valid RDDP backward cut-generation pass for `P` with
cut-slope norm bounds `C_V`: every stage sample set lies in `\mathcal{B}_k`, and every cut slope
`g_k^i` is a convex subgradient of `\widehat{\mathcal{V}}_k^p` (extended by `\infty` outside
`\mathcal{B}_k`) with `‖g_k^i‖ ≤ C_V k.castSucc`. -/
def IsBoundedSubgradCutPass {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ) (C : RddpCutPass d N) : Prop :=
  (∀ k : Fin N, (C.sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      P.backwardReachableSet k.castSucc) ∧
    ∀ k : Fin N, ∀ xi ∈ C.sampleSet k,
      ‖C.cutSlope k xi‖ ≤ C_V k.castSucc ∧
        ∀ y ∈ P.backwardReachableSet k.castSucc,
          C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, y - xi⟫_ℝ ≤
            C.oneStepApproxValue P k y

/-- Definitional unfolding of `IsBoundedSubgradCutPass`. -/
theorem isBoundedSubgradCutPass_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ) (C : RddpCutPass d N) :
    IsBoundedSubgradCutPass P C_V C =
      ((∀ k : Fin N, (C.sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
          P.backwardReachableSet k.castSucc) ∧
        ∀ k : Fin N, ∀ xi ∈ C.sampleSet k,
          ‖C.cutSlope k xi‖ ≤ C_V k.castSucc ∧
            ∀ y ∈ P.backwardReachableSet k.castSucc,
              C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, y - xi⟫_ℝ ≤
                C.oneStepApproxValue P k y) := by
  rfl

/-- Logical characterization of `IsBoundedSubgradCutPass`. -/
@[simp, grind =] theorem isBoundedSubgradCutPass_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} :
    IsBoundedSubgradCutPass P C_V C ↔
      (∀ k : Fin N, (C.sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
          P.backwardReachableSet k.castSucc) ∧
        ∀ k : Fin N, ∀ xi ∈ C.sampleSet k,
          ‖C.cutSlope k xi‖ ≤ C_V k.castSucc ∧
            ∀ y ∈ P.backwardReachableSet k.castSucc,
              C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, y - xi⟫_ℝ ≤
                C.oneStepApproxValue P k y :=
  Iff.rfl

end BackwardCutPass

/-! ### 2. Proposition 1: Uniform Lipschitz Continuity and Subgradient Bounds -/

section Proposition1Lipschitz

private lemma exists_ball_lipschitz_of_isLocallyLipschitzAt {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    ∃ ε > 0, ∃ K > 0, ∀ y₁ ∈ Metric.ball x ε, ∀ y₂ ∈ Metric.ball x ε,
      |f y₁ - f y₂| ≤ K * ‖y₁ - y₂‖ := by
  rcases hf with ⟨K₀, hK₀, U, hU, hlip⟩
  rcases Metric.mem_nhds_iff.1 hU with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, max K₀ 1, by positivity, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  exact (hlip y₁ (hball hy₁) y₂ (hball hy₂)).trans
    (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (norm_nonneg _))

private lemma exists_global_lipschitz_on_compact_convex {E α : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (hBne : B.Nonempty) (hBconv : Convex ℝ B) (hBcomp : IsCompact B) {f : α → E → ℝ}
    (hloc : ∀ x ∈ B, ∃ ε > 0, ∃ K > 0,
      ∀ a : α, ∀ y₁ ∈ B ∩ Metric.ball x ε, ∀ y₂ ∈ B ∩ Metric.ball x ε,
        |f a y₁ - f a y₂| ≤ K * ‖y₁ - y₂‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : α, ∀ y₁ ∈ B, ∀ y₂ ∈ B, |f a y₁ - f a y₂| ≤ C * ‖y₁ - y₂‖ := by
  classical
  choose ε hε K hK hlip using fun x : B ↦ hloc x.1 x.2
  have hcov : B ⊆ ⋃ x : B, Metric.ball (x : E) (ε x / 2) := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hε ⟨z, hz⟩))⟩
  obtain ⟨s, hs_cov⟩ := hBcomp.elim_finite_subcover
    (fun x : B ↦ Metric.ball (x : E) (ε x / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    rcases hBne with ⟨z₀, hz₀⟩
    rcases mem_iUnion₂.1 (hs_cov hz₀) with ⟨x₀, hx₀, _⟩
    exact ⟨x₀, hx₀⟩
  let C : ℝ := s.sup' hs_ne K
  let δ : ℝ := s.inf' hs_ne fun x ↦ ε x / 2
  have hC_pos : 0 < C := by
    rcases hs_ne with ⟨x₀, hx₀⟩; exact (hK x₀).trans_le (Finset.le_sup' K hx₀)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hε x)
  have hsmall : ∀ a : α, ∀ p ∈ B, ∀ q ∈ B, ‖q - p‖ < δ → |f a q - f a p| ≤ C * ‖q - p‖ := by
    intro a p hp q hq hqp
    rcases mem_iUnion₂.1 (hs_cov hp) with ⟨x, hx_s, hp_ball⟩
    have hp_x : p ∈ Metric.ball (x : E) (ε x) :=
      Metric.ball_subset_ball (half_le_self (hε x).le) hp_ball
    have hq_x : q ∈ Metric.ball (x : E) (ε x) := by
      rw [Metric.mem_ball] at hp_ball ⊢
      have hδ_le : δ ≤ ε x / 2 := Finset.inf'_le (fun y ↦ ε y / 2) hx_s
      calc dist q (x : E) ≤ dist q p + dist p (x : E) := dist_triangle q p x
        _ = ‖q - p‖ + dist p (x : E) := by rw [dist_eq_norm]
        _ < δ + ε x / 2 := add_lt_add hqp hp_ball
        _ ≤ ε x / 2 + ε x / 2 := add_le_add_left hδ_le _
        _ = ε x := add_halves (ε x)
    exact (hlip x a q ⟨hq, hq_x⟩ p ⟨hp, hp_x⟩).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' K hx_s) (norm_nonneg _))
  refine ⟨C, hC_pos, fun a y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (‖y₂ - y₁‖ / δ)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_pos M₀
  have hstep_lt : ‖y₂ - y₁‖ / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).1 (hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀))
  let z : ℕ → E := fun i ↦ ((1 : ℝ) - (i : ℝ) / (M : ℝ)) • y₁ + ((i : ℝ) / (M : ℝ)) • y₂
  have hzB : ∀ i : ℕ, i ≤ M → z i ∈ B := fun i hi ↦
    hBconv hy₁ hy₂ (sub_nonneg.2 ((div_le_one hM_pos).2 (by exact_mod_cast hi)))
      (div_nonneg (Nat.cast_nonneg i) hM_pos.le) (sub_add_cancel 1 _)
  have hz_diff : ∀ i : ℕ, z (i + 1) - z i = ((1 : ℝ) / (M : ℝ)) • (y₂ - y₁) := fun i ↦ by
    dsimp only [z]
    rw [show (1 : ℝ) - ((i + 1 : ℕ) : ℝ) / (M : ℝ) = ((1 : ℝ) - (i : ℝ) / (M : ℝ)) -
        (1 : ℝ) / (M : ℝ) by push_cast; ring,
      show ((i + 1 : ℕ) : ℝ) / (M : ℝ) = (i : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) by
        push_cast; ring, sub_smul, add_smul, smul_sub]
    abel
  have htel : f a y₂ - f a y₁ = ∑ i ∈ Finset.range M, (f a (z (i + 1)) - f a (z i)) := by
    have hz0 : z 0 = y₁ := by simp [z]
    have hzM : z M = y₂ := by simp [z]
    rw [← hz0, ← hzM]; exact (Finset.sum_range_sub (fun i ↦ f a (z i)) M).symm
  rw [abs_sub_comm, htel]
  calc |∑ i ∈ Finset.range M, (f a (z (i + 1)) - f a (z i))|
      ≤ ∑ i ∈ Finset.range M, |f a (z (i + 1)) - f a (z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range M, C * (‖y₂ - y₁‖ / (M : ℝ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiM : i < M := Finset.mem_range.1 hi
        have hnorm_i : ‖z (i + 1) - z i‖ = ‖y₂ - y₁‖ / (M : ℝ) := by
          rw [hz_diff i, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
        exact (hsmall a (z i) (hzB i hiM.le) (z (i + 1)) (hzB (i + 1) hiM)
          (hnorm_i ▸ hstep_lt)).trans_eq (by rw [hnorm_i])
    _ = C * ‖y₁ - y₂‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_sub_rev]
        field_simp [hM_pos.ne']

private lemma continuous_of_forall_locLip {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} (hf : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt

private def stageFeasiblePairs {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (k : Fin N) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  { p | p.1 ∈ P.backwardReachableSet k.castSucc ∧ p.2 ∈ P.admissibleControlSet k p.1 }

private lemma stageFeasiblePairs_nonempty_convex_compact {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin N) :
    (stageFeasiblePairs P k).Nonempty ∧ Convex ℝ (stageFeasiblePairs P k) ∧
      IsCompact (stageFeasiblePairs P k) := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  refine ⟨?_, ?_, ?_⟩
  · rcases backwardReachableSet_nonempty hcopp k.castSucc with ⟨x₀, hx₀⟩
    rcases ((P.mem_backwardReachableSet_castSucc_iff k x₀).1 hx₀).2 with ⟨u₀, hu₀⟩
    exact ⟨(x₀, u₀), hx₀, hu₀⟩
  · rintro ⟨x₁, u₁⟩ ⟨hx₁, hu₁⟩ ⟨x₂, u₂⟩ ⟨hx₂, hu₂⟩ a b ha hb hab
    rw [P.mem_admissibleControlSet_iff] at hu₁ hu₂
    refine ⟨convex_backwardReachableSet hcopp k.castSucc hx₁ hx₂ ha hb hab,
      P.mem_admissibleControlSet_iff.2 ⟨fun j ↦ ?_, ?_⟩⟩
    · have hcv := (hcopp.mixCon_convex k j).2 (mem_univ (x₁, u₁)) (mem_univ (x₂, u₂)) ha hb hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcv ⊢
      linarith [mul_nonpos_of_nonneg_of_nonpos ha (hu₁.1 j),
        mul_nonpos_of_nonneg_of_nonpos hb (hu₂.1 j)]
    · have hlin : P.dynMat k (a • x₁ + b • x₂) + (a * u₁ + b * u₂) • P.dynVec k =
          a • (P.dynMat k x₁ + u₁ • P.dynVec k) + b • (P.dynMat k x₂ + u₂ • P.dynVec k) := by
        rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
      change P.dynMat k (a • x₁ + b • x₂) + (a * u₁ + b * u₂) • P.dynVec k ∈ _
      rw [hlin]
      exact convex_backwardReachableSet hcopp k.succ hu₁.2 hu₂.2 ha hb hab
  · have hcl : IsClosed (stageFeasiblePairs P k) := by
      rw [show stageFeasiblePairs P k =
          { p | p.1 ∈ P.backwardReachableSet k.castSucc } ∩
            ({ p | ∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0 } ∩
              { p | P.dynMat k p.1 + p.2 • P.dynVec k ∈ P.backwardReachableSet k.succ }) by
        ext p; simp [stageFeasiblePairs]]
      refine ((isCompact_backwardReachableSet hsm k.castSucc).isClosed.preimage
        continuous_fst).inter (IsClosed.inter ?_ ?_)
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le
          (continuous_of_forall_locLip (hsm.mixCon_locLip k j)) continuous_const
      · exact (isCompact_backwardReachableSet hsm k.succ).isClosed.preimage
          (((P.dynMat k).continuous.comp continuous_fst).add (continuous_snd.smul continuous_const))
    exact IsCompact.of_isClosed_subset (hsm.stageSet_compact k) hcl fun p ⟨hp₁, hp₂⟩ ↦
      ⟨((P.mem_backwardReachableSet_castSucc_iff k p.1).1 hp₁).1,
        (P.mem_admissibleControlSet_iff.1 hp₂).1⟩

private lemma clamp_mem_and_abs_sub_le {a₁ b₁ a₂ b₂ v : ℝ}
    (hv : v ∈ Set.Icc a₁ b₁) (h₂ : a₂ ≤ b₂) :
    max (min v b₂) a₂ ∈ Set.Icc a₂ b₂ ∧
      |max (min v b₂) a₂ - v| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  refine ⟨⟨le_max_right _ _, max_le (min_le_right _ _) h₂⟩, ?_⟩
  rcases hv with ⟨ha₁, hb₁⟩
  by_cases hlow : v < a₂
  · rw [min_eq_left (hlow.le.trans h₂), max_eq_right hlow.le, abs_of_nonneg (by linarith)]
    exact ((by linarith : a₂ - v ≤ a₂ - a₁).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)).trans (le_max_left _ _)
  · push Not at hlow
    by_cases hupp : b₂ < v
    · rw [min_eq_right hupp.le, max_eq_left h₂, abs_of_nonpos (by linarith)]
      exact ((by linarith : -(b₂ - v) ≤ b₁ - b₂).trans (le_abs_self _)).trans (le_max_right _ _)
    · push Not at hupp
      rw [min_eq_left hupp, max_eq_left hlow, sub_self, abs_zero]
      positivity

private lemma continuousOn_of_lipschitz_on_set {E : Type*} [SeminormedAddCommGroup E]
    {B : Set E} {f : E → ℝ} {C : ℝ}
    (hlip : ∀ y₁ ∈ B, ∀ y₂ ∈ B, |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖) :
    ContinuousOn f B := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  refine ⟨ε / C', div_pos hε hC'_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
  calc |f y - f x| ≤ C * ‖y - x‖ := hlip y hy x hx
    _ ≤ C' * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
    _ < C' * (ε / C') := mul_lt_mul_of_pos_left hdist hC'_pos
    _ = ε := mul_div_cancel₀ ε hC'_pos.ne'

private lemma oneStepFromNext_exists_min {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : Fin N)
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_cont : ContinuousOn W (P.backwardReachableSet k.succ))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ P.backwardReachableSet k.castSucc) :
    ∃ v ∈ P.admissibleControlSet k y,
      RddpCutPass.oneStepFromNext P k W y =
          P.stageCost k y v + W (P.dynMat k y + v • P.dynVec k) ∧
        ∀ u ∈ P.admissibleControlSet k y,
          P.stageCost k y v + W (P.dynMat k y + v • P.dynVec k) ≤
            P.stageCost k y u + W (P.dynMat k y + u • P.dynVec k) := by
  have hC_ne := ((P.mem_backwardReachableSet_castSucc_iff k y).1 hy).2
  have hC_comp := isCompact_admissibleControlSet hsm hy
  have hL_cont : Continuous (fun u : ℝ ↦ P.stageCost k y u) :=
    (continuous_of_forall_locLip (hsm.stageCost_locLip k)).comp
      (continuous_const.prodMk continuous_id)
  have hW_u_cont : ContinuousOn (fun u : ℝ ↦ W (P.dynMat k y + u • P.dynVec k))
      (P.admissibleControlSet k y) :=
    hW_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun u hu ↦ (P.mem_admissibleControlSet_iff.1 hu).2
  obtain ⟨v, hv, hvmin⟩ :=
    hC_comp.exists_isMinOn hC_ne (hL_cont.continuousOn.add hW_u_cont)
  have hle : ∀ u ∈ P.admissibleControlSet k y,
      P.stageCost k y v + W (P.dynMat k y + v • P.dynVec k) ≤
        P.stageCost k y u + W (P.dynMat k y + u • P.dynVec k) :=
    fun u hu ↦ isMinOn_iff.1 hvmin u hu
  exact ⟨v, hv, IsLeast.csInf_eq ⟨⟨v, hv, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hle u hu⟩, hle⟩

private lemma oneStepFromNext_convexOn {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin N)
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_conv : ConvexOn ℝ (P.backwardReachableSet k.succ) W)
    (hW_cont : ContinuousOn W (P.backwardReachableSet k.succ)) :
    ConvexOn ℝ (P.backwardReachableSet k.castSucc) (RddpCutPass.oneStepFromNext P k W) := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases stageFeasiblePairs_nonempty_convex_compact hcopp k with ⟨_, hΩ_conv, _⟩
  let JW : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ P.stageCost k p.1 p.2 + W (P.dynMat k p.1 + p.2 • P.dynVec k)
  have hJW_conv : ConvexOn ℝ (stageFeasiblePairs P k) JW := by
    refine ⟨hΩ_conv, ?_⟩
    rintro ⟨x₁, u₁⟩ ⟨_, hu₁⟩ ⟨x₂, u₂⟩ ⟨_, hu₂⟩ a b ha hb hab
    have h1 := (hcopp.stageCost_convex k).2 (mem_univ (x₁, u₁)) (mem_univ (x₂, u₂)) ha hb hab
    have hlin : P.dynMat k (a • x₁ + b • x₂) + (a * u₁ + b * u₂) • P.dynVec k =
        a • (P.dynMat k x₁ + u₁ • P.dynVec k) + b • (P.dynMat k x₂ + u₂ • P.dynVec k) := by
      rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
    have h2 := hW_conv.2 (P.mem_admissibleControlSet_iff.1 hu₁).2
      (P.mem_admissibleControlSet_iff.1 hu₂).2 ha hb hab
    simp only [JW, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 ⊢
    rw [hlin]; linarith
  have hdom : parametricDom (stageFeasiblePairs P k) = P.backwardReachableSet k.castSucc := by
    ext y; simp only [mem_parametricDom_iff, stageFeasiblePairs, mem_ofPred_eq]
    exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦
      let ⟨u, hu⟩ := ((P.mem_backwardReachableSet_castSucc_iff k y).1 hy).2; ⟨u, hy, hu⟩⟩
  have hp_conv : ConvexOn ℝ (P.backwardReachableSet k.castSucc)
      (parametricInf (stageFeasiblePairs P k) JW) := by
    rw [← hdom]
    refine convexOn_parametricInf_of_exists_isLeast hJW_conv fun y hy ↦ ?_
    rw [hdom] at hy
    rcases oneStepFromNext_exists_min hsm k hW_cont hy with ⟨v, hv, _, hle⟩
    exact ⟨v, ⟨hy, hv⟩, fun u hu ↦ hle u hu.2⟩
  refine hp_conv.congr fun y hy ↦ ?_
  rw [parametricInf_def]; dsimp only [RddpCutPass.oneStepFromNext, JW]
  congr 1; ext c; exact exists_congr fun u ↦ and_congr_left fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩

private lemma oneStepBellman_convex_and_lipschitz {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) (k : Fin N) {C_next : ℝ} (hC_next : 0 < C_next) :
    ∃ C_k > 0, ∀ W : EuclideanSpace ℝ (Fin d) → ℝ,
      ConvexOn ℝ (P.backwardReachableSet k.succ) W →
      (∀ z₁ ∈ P.backwardReachableSet k.succ, ∀ z₂ ∈ P.backwardReachableSet k.succ,
        |W z₁ - W z₂| ≤ C_next * ‖z₁ - z₂‖) →
      ConvexOn ℝ (P.backwardReachableSet k.castSucc) (RddpCutPass.oneStepFromNext P k W) ∧
        ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
          |RddpCutPass.oneStepFromNext P k W y₁ - RddpCutPass.oneStepFromNext P k W y₂| ≤
            C_k * ‖y₁ - y₂‖ := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases stageFeasiblePairs_nonempty_convex_compact hcopp k with ⟨hΩ_ne, hΩ_conv, hΩ_comp⟩
  obtain ⟨C_L, hC_L_pos, hL_lip⟩ :=
    exists_global_lipschitz_on_compact_convex hΩ_ne hΩ_conv hΩ_comp
      (f := fun _ : Unit ↦ fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ P.stageCost k q.1 q.2)
      (fun p _ ↦ by
        rcases exists_ball_lipschitz_of_isLocallyLipschitzAt (hsm.stageCost_locLip k p) with
          ⟨ε, hε, K, hK, hb⟩
        exact ⟨ε, hε, K, hK, fun _ y₁ hy₁ y₂ hy₂ ↦ hb y₁ hy₁.2 y₂ hy₂.2⟩)
  rcases (hasLipschitzControlBounds_iff.1 hlip) k with ⟨uLow, uUpp, hIcc, _, _, hu_loc⟩
  obtain ⟨C_u, hC_u_pos, hu_lip⟩ :=
    exists_global_lipschitz_on_compact_convex (backwardReachableSet_nonempty hcopp k.castSucc)
      (convex_backwardReachableSet hcopp k.castSucc) (isCompact_backwardReachableSet hsm k.castSucc)
      (f := fun b : Bool ↦ if b then uLow else uUpp)
      (fun x hx ↦ by
        rcases hu_loc x hx with ⟨ε, hε, K, hK, hb⟩
        refine ⟨ε, hε, K, hK, fun b y₁ hy₁ y₂ hy₂ ↦ ?_⟩
        cases b <;> [exact (hb y₁ hy₁ y₂ hy₂).2; exact (hb y₁ hy₁ y₂ hy₂).1])
  let Kx : ℝ := C_L + C_next * ‖P.dynMat k‖
  let Ku : ℝ := C_L + C_next * ‖P.dynVec k‖
  have hKu_pos : 0 < Ku := add_pos_of_pos_of_nonneg hC_L_pos (mul_nonneg hC_next.le (norm_nonneg _))
  refine ⟨Kx + Ku * C_u, by positivity, fun W hW_conv hW_lip ↦ ?_⟩
  let JW : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ P.stageCost k p.1 p.2 + W (P.dynMat k p.1 + p.2 • P.dynVec k)
  have hW_cont := continuousOn_of_lipschitz_on_set hW_lip
  have hJW_lip : ∀ p₁ ∈ stageFeasiblePairs P k, ∀ p₂ ∈ stageFeasiblePairs P k,
      |JW p₁ - JW p₂| ≤ Kx * ‖p₁.1 - p₂.1‖ + Ku * |p₁.2 - p₂.2| := by
    intro p₁ hp₁ p₂ hp₂
    have hprod : ‖p₁ - p₂‖ ≤ ‖p₁.1 - p₂.1‖ + |p₁.2 - p₂.2| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hL_bd := (hL_lip () p₁ hp₁ p₂ hp₂).trans (mul_le_mul_of_nonneg_left hprod hC_L_pos.le)
    have hdyn_norm : ‖(P.dynMat k p₁.1 + p₁.2 • P.dynVec k) -
        (P.dynMat k p₂.1 + p₂.2 • P.dynVec k)‖ ≤
        ‖P.dynMat k‖ * ‖p₁.1 - p₂.1‖ + |p₁.2 - p₂.2| * ‖P.dynVec k‖ := by
      rw [show (P.dynMat k p₁.1 + p₁.2 • P.dynVec k) - (P.dynMat k p₂.1 + p₂.2 • P.dynVec k) =
        P.dynMat k (p₁.1 - p₂.1) + (p₁.2 - p₂.2) • P.dynVec k by rw [map_sub, sub_smul]; abel]
      exact (norm_add_le _ _).trans (add_le_add ((P.dynMat k).le_opNorm _)
        (by rw [norm_smul, Real.norm_eq_abs]))
    have hW_bd := (hW_lip _ (P.mem_admissibleControlSet_iff.1 hp₁.2).2 _
      (P.mem_admissibleControlSet_iff.1 hp₂.2).2).trans
      (mul_le_mul_of_nonneg_left hdyn_norm hC_next.le)
    have htri : |JW p₁ - JW p₂| ≤ |P.stageCost k p₁.1 p₁.2 - P.stageCost k p₂.1 p₂.2| +
        |W (P.dynMat k p₁.1 + p₁.2 • P.dynVec k) - W (P.dynMat k p₂.1 + p₂.2 • P.dynVec k)| := by
      dsimp only [JW]
      rw [show P.stageCost k p₁.1 p₁.2 + W (P.dynMat k p₁.1 + p₁.2 • P.dynVec k) -
        (P.stageCost k p₂.1 p₂.2 + W (P.dynMat k p₂.1 + p₂.2 • P.dynVec k)) =
        (P.stageCost k p₁.1 p₁.2 - P.stageCost k p₂.1 p₂.2) + (W (P.dynMat k p₁.1 +
          p₁.2 • P.dynVec k) - W (P.dynMat k p₂.1 + p₂.2 • P.dynVec k)) by ring]
      exact abs_add_le _ _
    dsimp only [Kx, Ku]; linarith
  have hsub_le : ∀ y₁ ∈ P.backwardReachableSet k.castSucc,
      ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
        RddpCutPass.oneStepFromNext P k W y₂ - RddpCutPass.oneStepFromNext P k W y₁ ≤
          (Kx + Ku * C_u) * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    rcases oneStepFromNext_exists_min hsm k hW_cont hy₁ with ⟨vStar, hvStar, hval₁, _⟩
    rcases oneStepFromNext_exists_min hsm k hW_cont hy₂ with ⟨v₂, hv₂, hval₂, hle₂⟩
    have hvStar_Icc : vStar ∈ Set.Icc (uLow y₁) (uUpp y₁) := hIcc y₁ hy₁ ▸ hvStar
    have hv₂_Icc : v₂ ∈ Set.Icc (uLow y₂) (uUpp y₂) := hIcc y₂ hy₂ ▸ hv₂
    let vHat : ℝ := max (min vStar (uUpp y₂)) (uLow y₂)
    rcases clamp_mem_and_abs_sub_le hvStar_Icc (hv₂_Icc.1.trans hv₂_Icc.2) with ⟨hvHat_Icc, hv_diff⟩
    have hvHat_adm : vHat ∈ P.admissibleControlSet k y₂ := (hIcc y₂ hy₂).symm ▸ hvHat_Icc
    have hv_lip : |vHat - vStar| ≤ C_u * ‖y₁ - y₂‖ :=
      hv_diff.trans (max_le (hu_lip true y₁ hy₁ y₂ hy₂) (hu_lip false y₁ hy₁ y₂ hy₂))
    have hJW_step : JW (y₂, vHat) - JW (y₁, vStar) ≤ Kx * ‖y₁ - y₂‖ + Ku * |vHat - vStar| := by
      have habs := hJW_lip (y₂, vHat) ⟨hy₂, hvHat_adm⟩ (y₁, vStar) ⟨hy₁, hvStar⟩
      dsimp only at habs; rw [norm_sub_rev] at habs; exact (le_abs_self _).trans habs
    have hopt₂ : RddpCutPass.oneStepFromNext P k W y₂ ≤ JW (y₂, vHat) :=
      hval₂ ▸ hle₂ vHat hvHat_adm
    have hku_mul := mul_le_mul_of_nonneg_left hv_lip hKu_pos.le
    rw [hval₁]; linarith
  exact ⟨oneStepFromNext_convexOn hcopp k hW_conv hW_cont,
    fun y₁ hy₁ y₂ hy₂ ↦ abs_sub_le_iff.2
      ⟨(hsub_le y₂ hy₂ y₁ hy₁).trans_eq (by rw [norm_sub_rev]), hsub_le y₁ hy₁ y₂ hy₂⟩⟩

private lemma cutApproxValue_castSucc_convex_and_lipschitz {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) (k : Fin N)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBconv : Convex ℝ B) {C_k : ℝ}
    (hslope_norm : ∀ xi ∈ C.sampleSet k, ‖C.cutSlope k xi‖ ≤ C_k) :
    ConvexOn ℝ B (C.cutApproxValue P k.castSucc) ∧
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
        |C.cutApproxValue P k.castSucc y₁ - C.cutApproxValue P k.castSucc y₂| ≤
          C_k * ‖y₁ - y₂‖ := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun xi x ↦ C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, x - xi⟫_ℝ
  have hconv_φ : ∀ xi, ConvexOn ℝ B (φ xi) := fun xi ↦
    ⟨hBconv, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      dsimp only [φ]
      rw [show (a • x₁ + b • x₂) - xi = a • (x₁ - xi) + b • (x₂ - xi) by
          calc (a • x₁ + b • x₂) - xi = (a • x₁ + b • x₂) - (a + b) • xi := by rw [hab, one_smul]
            _ = a • (x₁ - xi) + b • (x₂ - xi) := by rw [add_smul, smul_sub, smul_sub]; abel,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hc : C.oneStepApproxValue P k xi =
          a * C.oneStepApproxValue P k xi + b * C.oneStepApproxValue P k xi := by
        rw [← add_mul, hab, one_mul]
      simp only [smul_eq_mul]; linarith⟩
  have hconv_sup : ∀ (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : s.Nonempty),
      ConvexOn ℝ B (fun x ↦ s.sup' hs fun xi ↦ φ xi x) := by
    intro s hs; classical
    induction s using Finset.cons_induction with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | cons a s has ih =>
        rcases s.eq_empty_or_nonempty with rfl | hs'
        · simpa using hconv_φ a
        · rw [show (fun x ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has)
              fun xi ↦ φ xi x) = fun x ↦ max (φ a x) (s.sup' hs' fun xi ↦ φ xi x) by
            ext x; exact Finset.sup'_cons hs' _]
          exact (hconv_φ a).sup (ih hs')
  have hconv : ConvexOn ℝ B (C.cutApproxValue P k.castSucc) := by
    rw [show C.cutApproxValue P k.castSucc =
        fun x ↦ (C.sampleSet k).sup' (C.sampleSet_nonempty k) fun xi ↦ φ xi x by
      ext x; exact C.cutApproxValue_castSucc P k x]
    exact hconv_sup (C.sampleSet k) (C.sampleSet_nonempty k)
  have hsub : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      C.cutApproxValue P k.castSucc y₁ - C.cutApproxValue P k.castSucc y₂ ≤ C_k * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    rw [C.cutApproxValue_castSucc P k y₁, sub_le_iff_le_add', Finset.sup'_le_iff]
    intro xi hxi
    have hdiff : φ xi y₁ - φ xi y₂ = ⟪C.cutSlope k xi, y₁ - y₂⟫_ℝ := by
      dsimp only [φ]
      rw [show C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, y₁ - xi⟫_ℝ -
          (C.oneStepApproxValue P k xi + ⟪C.cutSlope k xi, y₂ - xi⟫_ℝ) =
          ⟪C.cutSlope k xi, y₁ - xi⟫_ℝ - ⟪C.cutSlope k xi, y₂ - xi⟫_ℝ by ring,
        ← inner_sub_right, show (y₁ - xi) - (y₂ - xi) = y₁ - y₂ by abel]
    have hinn := (real_inner_le_norm (C.cutSlope k xi) (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right (hslope_norm xi hxi) (norm_nonneg _))
    have hle_sup : φ xi y₂ ≤ C.cutApproxValue P k.castSucc y₂ := by
      rw [C.cutApproxValue_castSucc P k y₂]; exact Finset.le_sup' (fun z ↦ φ z y₂) hxi
    dsimp only [φ] at hdiff hle_sup ⊢; linarith
  exact ⟨hconv, fun y₁ y₂ ↦ abs_sub_le_iff.2 ⟨hsub y₁ y₂,
    (hsub y₂ y₁).trans_eq (by rw [norm_sub_rev])⟩⟩

private lemma termCost_global_lipschitz {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) :
    ∃ cN > 0, ∀ y₁ ∈ P.backwardReachableSet (Fin.last N),
      ∀ y₂ ∈ P.backwardReachableSet (Fin.last N),
        |P.termCost y₁ - P.termCost y₂| ≤ cN * ‖y₁ - y₂‖ := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  obtain ⟨cN, hcN_pos, hterm_lip⟩ := exists_global_lipschitz_on_compact_convex
    (backwardReachableSet_nonempty hcopp (Fin.last N))
    (convex_backwardReachableSet hcopp (Fin.last N))
    (isCompact_backwardReachableSet hsm (Fin.last N)) (f := fun _ : Unit ↦ P.termCost)
    (fun x _ ↦ by
      rcases exists_ball_lipschitz_of_isLocallyLipschitzAt (hsm.termCost_locLip x) with
        ⟨ε, hε, K, hK, hb⟩
      exact ⟨ε, hε, K, hK, fun _ y₁ hy₁ y₂ hy₂ ↦ hb y₁ hy₁.2 y₂ hy₂.2⟩)
  exact ⟨cN, hcN_pos, fun y₁ hy₁ y₂ hy₂ ↦ hterm_lip () y₁ hy₁ y₂ hy₂⟩

private def BellmanLipStep {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ) (k : Fin N) : Prop :=
  ∀ W : EuclideanSpace ℝ (Fin d) → ℝ,
    ConvexOn ℝ (P.backwardReachableSet k.succ) W →
    (∀ z₁ ∈ P.backwardReachableSet k.succ, ∀ z₂ ∈ P.backwardReachableSet k.succ,
      |W z₁ - W z₂| ≤ C_V k.succ * ‖z₁ - z₂‖) →
    ConvexOn ℝ (P.backwardReachableSet k.castSucc) (RddpCutPass.oneStepFromNext P k W) ∧
      ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
        |RddpCutPass.oneStepFromNext P k W y₁ -
          RddpCutPass.oneStepFromNext P k W y₂| ≤ C_V k.castSucc * ‖y₁ - y₂‖

private lemma exists_bellman_lip_seq {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) :
    ∃ C_V : Fin (N + 1) → ℝ,
      (∀ t : Fin (N + 1), 0 < C_V t) ∧
      (∀ y₁ ∈ P.backwardReachableSet (Fin.last N),
        ∀ y₂ ∈ P.backwardReachableSet (Fin.last N),
          |P.termCost y₁ - P.termCost y₂| ≤ C_V (Fin.last N) * ‖y₁ - y₂‖) ∧
      ∀ k : Fin N, BellmanLipStep P C_V k := by
  obtain ⟨cN, hcN_pos, hterm_lip⟩ := termCost_global_lipschitz hcopp
  suffices hrec : ∀ r : ℕ, r ≤ N → ∃ f : Fin (N + 1) → ℝ,
      (∀ t : Fin (N + 1), 0 < f t) ∧
      (∀ y₁ ∈ P.backwardReachableSet (Fin.last N),
        ∀ y₂ ∈ P.backwardReachableSet (Fin.last N),
          |P.termCost y₁ - P.termCost y₂| ≤ f (Fin.last N) * ‖y₁ - y₂‖) ∧
      ∀ k : Fin N, N - r ≤ (k : ℕ) → BellmanLipStep P f k by
    rcases hrec N le_rfl with ⟨C_V, hpos, hterm, hstep⟩
    exact ⟨C_V, hpos, hterm, fun k ↦ hstep k (by simp)⟩
  intro r
  induction r with
  | zero =>
      intro _
      exact ⟨fun _ ↦ cN, fun _ ↦ hcN_pos, hterm_lip, fun k hk ↦ absurd hk (not_le.2 k.isLt)⟩
  | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨f, hf_pos, hf_term, hf_step⟩
      let k₀ : Fin N := ⟨N - (r + 1), by omega⟩
      obtain ⟨c_k, hc_k_pos, hbell⟩ :=
        oneStepBellman_convex_and_lipschitz hcopp hlip k₀ (hf_pos k₀.succ)
      classical
      let f' : Fin (N + 1) → ℝ := fun t ↦ if t = k₀.castSucc then c_k else f t
      have hlast_ne : Fin.last N ≠ k₀.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp [k₀] at this; omega
      have hk_last : f' (Fin.last N) = f (Fin.last N) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hlast_ne
      refine ⟨f', fun t ↦ ?_, ?_, fun k hk ↦ ?_⟩
      · dsimp only [f']; split_ifs <;> [exact hc_k_pos; exact hf_pos t]
      · rw [hk_last]; exact hf_term
      · by_cases heq : k = k₀
        · rw [heq]
          have hk_cs : f' k₀.castSucc = c_k := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          have hk_succ_ne : k₀.succ ≠ k₀.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          have hk_succ : f' k₀.succ = f k₀.succ :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hk_succ_ne
          intro W hWc hWl; rw [hk_cs]; exact hbell W hWc (by simpa [hk_succ] using hWl)
        · have hk_ge : N - r ≤ (k : ℕ) := by
            have hval : (k : ℕ) ≠ (k₀ : ℕ) := fun h ↦ heq (Fin.ext h); dsimp [k₀] at hval; omega
          have hcs_ne : k.castSucc ≠ k₀.castSucc := fun h ↦
            heq (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
          have hsucc_ne : k.succ ≠ k₀.castSucc := fun h ↦ by
            have hval := congrArg Fin.val h
            rw [Fin.val_succ, Fin.val_castSucc] at hval; dsimp [k₀] at hval; omega
          have hk_cs : f' k.castSucc = f k.castSucc :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hcs_ne
          have hk_succ : f' k.succ = f k.succ :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hsucc_ne
          intro W hWc hWl; rw [hk_cs]; exact hf_step k hk_ge W hWc (by simpa [hk_succ] using hWl)

private def IsBoundedSubgradCutPassFrom {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ) (C : RddpCutPass d N) (m : ℕ) : Prop :=
  (∀ j : Fin N, m ≤ (j : ℕ) →
    (C.sampleSet j : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet j.castSucc) ∧
  ∀ j : Fin N, m ≤ (j : ℕ) → ∀ xi ∈ C.sampleSet j,
    ‖C.cutSlope j xi‖ ≤ C_V j.castSucc ∧
      ∀ y ∈ P.backwardReachableSet j.castSucc,
        C.oneStepApproxValue P j xi + ⟪C.cutSlope j xi, y - xi⟫_ℝ ≤
          C.oneStepApproxValue P j y

private lemma isBoundedSubgradCutPassFrom_zero_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} :
    IsBoundedSubgradCutPassFrom P C_V C 0 ↔ IsBoundedSubgradCutPass P C_V C := by
  simp [IsBoundedSubgradCutPassFrom, IsBoundedSubgradCutPass]

private lemma isBoundedSubgradCutPassFrom_mono {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : IsBoundedSubgradCutPassFrom P C_V C m₁) : IsBoundedSubgradCutPassFrom P C_V C m₂ :=
  ⟨fun j hj ↦ h.1 j (hm.trans hj), fun j hj ↦ h.2 j (hm.trans hj)⟩

private def IsClarkeCutPassFrom {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) (m : ℕ) : Prop :=
  (∀ j : Fin N, m ≤ (j : ℕ) →
    (C.sampleSet j : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet j.castSucc) ∧
  ∀ j : Fin N, m ≤ (j : ℕ) → ∀ xi ∈ C.sampleSet j,
    C.cutSlope j xi ∈
      domainClarkeGradSubdiff (P.backwardReachableSet j.castSucc) (C.oneStepApproxValue P j) xi

private lemma isClarkeCutPassFrom_zero_iff {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {C : RddpCutPass d N} :
    IsClarkeCutPassFrom P C 0 ↔ IsClarkeCutPass P C := by
  simp [IsClarkeCutPassFrom, IsClarkeCutPass]

private lemma isClarkeCutPassFrom_mono {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {C : RddpCutPass d N} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : IsClarkeCutPassFrom P C m₁) : IsClarkeCutPassFrom P C m₂ :=
  ⟨fun j hj ↦ h.1 j (hm.trans hj), fun j hj ↦ h.2 j (hm.trans hj)⟩

private lemma valueFunction_lip_of_bellman {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    (hterm_lip : ∀ y₁ ∈ P.backwardReachableSet (Fin.last N),
      ∀ y₂ ∈ P.backwardReachableSet (Fin.last N),
        |P.termCost y₁ - P.termCost y₂| ≤ C_V (Fin.last N) * ‖y₁ - y₂‖)
    (hbell : ∀ k : Fin N, BellmanLipStep P C_V k) :
    ∀ t : Fin (N + 1), ∀ y₁ ∈ P.backwardReachableSet t, ∀ y₂ ∈ P.backwardReachableSet t,
      |P.valueFunction t y₁ - P.valueFunction t y₂| ≤ C_V t * ‖y₁ - y₂‖ := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  refine backwardInduction_fin ?_ ?_
  · intro y₁ hy₁ y₂ hy₂
    rw [P.valueFunction_last (P.backwardReachableSet_last ▸ hy₁),
      P.valueFunction_last (P.backwardReachableSet_last ▸ hy₂)]
    exact hterm_lip y₁ hy₁ y₂ hy₂
  · intro k ih y₁ hy₁ y₂ hy₂
    rw [valueFunction_castSucc_eq_sInf hsm hy₁, valueFunction_castSucc_eq_sInf hsm hy₂]
    exact (hbell k (P.valueFunction k.succ) (convexOn_valueFunction hcopp k.succ) ih).2
      y₁ hy₁ y₂ hy₂

private lemma cutApproxValue_of_bellman {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    (hterm_lip : ∀ y₁ ∈ P.backwardReachableSet (Fin.last N),
      ∀ y₂ ∈ P.backwardReachableSet (Fin.last N),
        |P.termCost y₁ - P.termCost y₂| ≤ C_V (Fin.last N) * ‖y₁ - y₂‖)
    (t : Fin (N + 1)) (C : RddpCutPass d N) (hC : IsBoundedSubgradCutPassFrom P C_V C (t : ℕ)) :
    ConvexOn ℝ (P.backwardReachableSet t) (C.cutApproxValue P t) ∧
      ∀ y₁ ∈ P.backwardReachableSet t, ∀ y₂ ∈ P.backwardReachableSet t,
        |C.cutApproxValue P t y₁ - C.cutApproxValue P t y₂| ≤ C_V t * ‖y₁ - y₂‖ := by
  by_cases ht : t = Fin.last N
  · subst ht
    have hconvN : ConvexOn ℝ (P.backwardReachableSet (Fin.last N)) P.termCost :=
      hcopp.termCost_convex.subset (subset_univ _) (convex_backwardReachableSet hcopp _)
    refine ⟨hconvN.congr fun x _ ↦ (C.cutApproxValue_last P x).symm, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [C.cutApproxValue_last P y₁, C.cutApproxValue_last P y₂]
    exact hterm_lip y₁ hy₁ y₂ hy₂
  · let k : Fin N := ⟨t, lt_of_le_of_ne (Nat.lt_succ_iff.1 t.isLt) fun h ↦ ht (Fin.ext h)⟩
    have htk : t = k.castSucc := Fin.ext rfl
    have htk_val : (t : ℕ) = (k : ℕ) := by rw [htk, Fin.val_castSucc]
    rw [htk]
    rcases cutApproxValue_castSucc_convex_and_lipschitz P C k
        (convex_backwardReachableSet hcopp k.castSucc)
        (fun xi hxi ↦ (hC.2 k (by rw [htk_val]) xi hxi).1) with ⟨hcv, hlip_k⟩
    exact ⟨hcv, fun y₁ _ y₂ _ ↦ hlip_k y₁ y₂⟩

private lemma isClarkeCutPassFrom_imp_subgrad {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    (hC_V_pos : ∀ t : Fin (N + 1), 0 < C_V t)
    (hterm_lip : ∀ y₁ ∈ P.backwardReachableSet (Fin.last N),
      ∀ y₂ ∈ P.backwardReachableSet (Fin.last N),
        |P.termCost y₁ - P.termCost y₂| ≤ C_V (Fin.last N) * ‖y₁ - y₂‖)
    (hbell : ∀ k : Fin N, BellmanLipStep P C_V k) :
    ∀ (t : Fin (N + 1)) (C : RddpCutPass d N),
      IsClarkeCutPassFrom P C (t : ℕ) → IsBoundedSubgradCutPassFrom P C_V C (t : ℕ) := by
  refine backwardInduction_fin ?_ ?_
  · intro C _
    exact ⟨fun j hj ↦ absurd (by simpa [Fin.val_last] using hj) (not_le.2 j.isLt),
      fun j hj ↦ absurd (by simpa [Fin.val_last] using hj) (not_le.2 j.isLt)⟩
  · intro k ih C hCl
    have hSub_succ := ih C (isClarkeCutPassFrom_mono (by simp) hCl)
    rcases cutApproxValue_of_bellman hcopp hterm_lip k.succ C hSub_succ with ⟨hcv_succ, hlip_succ⟩
    have hlip_one := (hbell k (C.cutApproxValue P k.succ) hcv_succ hlip_succ).2
    have hcont_one := continuousOn_of_lipschitz_on_set hlip_one
    refine ⟨hCl.1, fun j hj xi hxi ↦ ?_⟩
    have hkj : (k : ℕ) ≤ (j : ℕ) := by simpa [Fin.val_castSucc] using hj
    rcases eq_or_lt_of_le hkj with hjk | hjk
    · have hjeq : j = k := Fin.ext hjk.symm; subst hjeq
      have hg := hCl.2 j (by simp) xi hxi
      exact ⟨norm_le_of_mem_domainClarkeGradSubdiff (hC_V_pos j.castSucc).le zero_lt_one
          (fun y₁ hy₁ y₂ hy₂ ↦ hlip_one y₁ hy₁.1 y₂ hy₂.1) hg,
        fun y hy ↦ supporting_hyperplane_of_mem_domainClarkeGradSubdiff
          hcont_one (hCl.1 j (by simp) hxi) hg y hy⟩
    · exact hSub_succ.2 j (by simp; omega) xi hxi

private lemma exists_stage_lipschitz_from {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) :
    ∃ C_V : Fin (N + 1) → ℝ,
      (∀ t : Fin (N + 1), 0 < C_V t) ∧
      (∀ t : Fin (N + 1),
        ∀ y₁ ∈ P.backwardReachableSet t, ∀ y₂ ∈ P.backwardReachableSet t,
          |P.valueFunction t y₁ - P.valueFunction t y₂| ≤ C_V t * ‖y₁ - y₂‖) ∧
      (∀ (t : Fin (N + 1)) (C : RddpCutPass d N),
        IsBoundedSubgradCutPassFrom P C_V C (t : ℕ) →
        ConvexOn ℝ (P.backwardReachableSet t) (C.cutApproxValue P t) ∧
          ∀ y₁ ∈ P.backwardReachableSet t, ∀ y₂ ∈ P.backwardReachableSet t,
            |C.cutApproxValue P t y₁ - C.cutApproxValue P t y₂| ≤ C_V t * ‖y₁ - y₂‖) ∧
      (∀ (k : Fin N) (C : RddpCutPass d N),
        IsBoundedSubgradCutPassFrom P C_V C (k.succ : ℕ) →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) ∧
          ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
            |C.oneStepApproxValue P k y₁ - C.oneStepApproxValue P k y₂| ≤
              C_V k.castSucc * ‖y₁ - y₂‖) ∧
      ∀ (t : Fin (N + 1)) (C : RddpCutPass d N),
        IsClarkeCutPassFrom P C (t : ℕ) → IsBoundedSubgradCutPassFrom P C_V C (t : ℕ) := by
  obtain ⟨C_V, hpos, hterm_lip, hbell⟩ := exists_bellman_lip_seq hcopp hlip
  refine ⟨C_V, hpos, valueFunction_lip_of_bellman hcopp hterm_lip hbell,
    cutApproxValue_of_bellman hcopp hterm_lip, fun k C hC_succ ↦ ?_,
    isClarkeCutPassFrom_imp_subgrad hcopp hpos hterm_lip hbell⟩
  rcases cutApproxValue_of_bellman hcopp hterm_lip k.succ C hC_succ with ⟨hcv_succ, hlip_succ⟩
  exact hbell k (C.cutApproxValue P k.succ) hcv_succ hlip_succ

private lemma clarkeSubdiff_nonempty_and_norm_le {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hBcl : IsClosed B) (hBconv : Convex ℝ B) (hfconv : ConvexOn ℝ B f) (hC : 0 < C)
    (hlip : ∀ y₁ ∈ B, ∀ y₂ ∈ B, |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖) :
    ∀ x ∈ B, (domainClarkeGradSubdiff B f x).Nonempty ∧
      ∀ g ∈ domainClarkeGradSubdiff B f x, ‖g‖ ≤ C := fun x hx ↦
  let hloc : ∀ y₁ ∈ B ∩ Metric.ball x 1, ∀ y₂ ∈ B ∩ Metric.ball x 1,
      |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ hlip y₁ hy₁.1 y₂ hy₂.1
  ⟨nonempty_domainClarkeGradSubdiff hBcl hBconv hfconv hx hC.le zero_lt_one hloc,
    fun _ hg ↦ norm_le_of_mem_domainClarkeGradSubdiff hC.le zero_lt_one hloc hg⟩

/-- Existence of a well-posed backward cut-generation pass (`exists_clarkeCutPass_of_sampleSet`):
for any nonempty stage sample sets `\mathcal{S}_k^p ⊆ \mathcal{B}_k`, there exist Clarke cut
slopes `cutSlope` forming a valid `IsClarkeCutPass P ⟨sampleSet, hne, cutSlope⟩`. -/
theorem exists_clarkeCutPass_of_sampleSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    (sampleSet : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ k : Fin N, (sampleSet k).Nonempty)
    (hsub : ∀ k : Fin N,
      (sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet k.castSucc) :
    ∃ cutSlope : (k : Fin N) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsClarkeCutPass P ⟨sampleSet, hne, cutSlope⟩ := by
  classical
  have hsm := hcopp.toHasSmoothCompactAssumptions
  obtain ⟨C_V, hpos, _, _, hone_from, hclarke_from⟩ := exists_stage_lipschitz_from hcopp hlip
  suffices hrec : ∀ r : ℕ, r ≤ N →
      ∃ cutSlope : (k : Fin N) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsClarkeCutPassFrom P ⟨sampleSet, hne, cutSlope⟩ (N - r) by
    rcases hrec N le_rfl with ⟨cutSlope, h0⟩
    rw [Nat.sub_self] at h0; exact ⟨cutSlope, isClarkeCutPassFrom_zero_iff.1 h0⟩
  intro r; induction r with
  | zero => intro _; exact ⟨fun _ _ ↦ 0, fun j hj ↦ absurd hj (not_le.2 j.isLt),
      fun j hj ↦ absurd hj (not_le.2 j.isLt)⟩
  | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨slopePrev, hPrev⟩
      let CPrev : RddpCutPass d N := ⟨sampleSet, hne, slopePrev⟩
      let k : Fin N := ⟨N - (r + 1), by omega⟩
      have hk_succ : (k.succ : ℕ) = N - r := by dsimp [k]; omega
      rcases hone_from k CPrev (hclarke_from k.succ CPrev (hk_succ.symm ▸ hPrev)) with
        ⟨hcv_k, hlip_k⟩
      have hne_subdiff : ∀ xi ∈ sampleSet k,
          (domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (CPrev.oneStepApproxValue P k) xi).Nonempty := fun xi hxi ↦
        (clarkeSubdiff_nonempty_and_norm_le (isCompact_backwardReachableSet hsm k.castSucc).isClosed
          (convex_backwardReachableSet hcopp k.castSucc) hcv_k (hpos k.castSucc) hlip_k
          xi (hsub k hxi)).1
      let slopeNext : (j : Fin N) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun j xi ↦ if j = k then
          if hxi : xi ∈ sampleSet k then Classical.choose (hne_subdiff xi hxi) else 0
        else slopePrev j xi
      have hcongr_gt : ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
          (⟨sampleSet, hne, slopeNext⟩ : RddpCutPass d N).oneStepApproxValue P j =
            CPrev.oneStepApproxValue P j := fun j _ ↦
        oneStepApproxValue_congr P (fun _ _ ↦ rfl) fun m hm xi _ ↦ by
          have hmk : m ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
          simp [CPrev, slopeNext, hmk]
      refine ⟨slopeNext, fun j _ ↦ hsub j, fun j hj xi hxi ↦ ?_⟩
      change slopeNext j xi ∈ domainClarkeGradSubdiff (P.backwardReachableSet j.castSucc)
        ((⟨sampleSet, hne, slopeNext⟩ : RddpCutPass d N).oneStepApproxValue P j) xi
      have hkj : (k : ℕ) ≤ (j : ℕ) := by dsimp [k]; exact hj
      rw [hcongr_gt j hkj]
      rcases eq_or_lt_of_le hkj with hjk | hjk
      · have hjeq : j = k := Fin.ext hjk.symm; subst hjeq
        simp only [slopeNext, ↓reduceIte, hxi, ↓reduceDIte]
        exact Classical.choose_spec (hne_subdiff xi hxi)
      · have hjne : j ≠ k := fun h ↦ absurd (congrArg Fin.val h) hjk.ne'
        simp only [slopeNext, hjne, ↓reduceIte]
        exact hPrev.2 j (by dsimp [k] at hjk; omega) xi hxi

/-- **Uniform global Lipschitz and subgradient bounds for RDDP
(`exists_uniform_lipschitz_subgrad`)**:
under `IsCOPP P` and `HasLipschitzControlBounds P`, there exist stage constants `C_V k > 0`
(independent of the cut pass `C` and loop index `p`) bounding the Lipschitz constants and
domain-restricted Clarke subgradients of `P.valueFunction`, `C.cutApproxValue P`, and
`C.oneStepApproxValue P` across all bounded-subgradient passes `IsBoundedSubgradCutPass P C_V C`.
Moreover, every `IsClarkeCutPass P C` satisfies `IsBoundedSubgradCutPass P C_V C`, and every
nonempty reachable sample family admits a cut pass satisfying both predicates. -/
theorem exists_uniform_lipschitz_subgrad {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) :
    ∃ C_V : Fin (N + 1) → ℝ,
      (∀ k : Fin (N + 1), 0 < C_V k) ∧
      (∀ k : Fin (N + 1),
        (∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |P.valueFunction k y₁ - P.valueFunction k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
        ∀ x ∈ P.backwardReachableSet k,
          (domainClarkeGradSubdiff (P.backwardReachableSet k) (P.valueFunction k) x).Nonempty ∧
          ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k) (P.valueFunction k) x,
            ‖g‖ ≤ C_V k) ∧
      (∀ (k : Fin (N + 1)) (C : RddpCutPass d N), IsBoundedSubgradCutPass P C_V C →
        ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) ∧
        (∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |C.cutApproxValue P k y₁ - C.cutApproxValue P k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
        ∀ x ∈ P.backwardReachableSet k,
          (domainClarkeGradSubdiff (P.backwardReachableSet k) (C.cutApproxValue P k) x).Nonempty ∧
          ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k) (C.cutApproxValue P k) x,
            ‖g‖ ≤ C_V k) ∧
      (∀ (k : Fin N) (C : RddpCutPass d N), IsBoundedSubgradCutPass P C_V C →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) ∧
        (∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
          |C.oneStepApproxValue P k y₁ - C.oneStepApproxValue P k y₂| ≤
            C_V k.castSucc * ‖y₁ - y₂‖) ∧
        ∀ x ∈ P.backwardReachableSet k.castSucc,
          (domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (C.oneStepApproxValue P k) x).Nonempty ∧
          ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
              (C.oneStepApproxValue P k) x,
            ‖g‖ ≤ C_V k.castSucc) ∧
      (∀ C : RddpCutPass d N, IsClarkeCutPass P C → IsBoundedSubgradCutPass P C_V C) ∧
      ∀ (S : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d)))
          (hne : ∀ k : Fin N, (S k).Nonempty),
        (∀ k : Fin N,
          (S k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet k.castSucc) →
        ∃ cutSlope : (k : Fin N) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          IsClarkeCutPass P ⟨S, hne, cutSlope⟩ ∧
          IsBoundedSubgradCutPass P C_V ⟨S, hne, cutSlope⟩ := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  obtain ⟨C_V, hpos, hv_lip, hcut_lip, hone_lip, hclarke_from⟩ :=
    exists_stage_lipschitz_from hcopp hlip
  have hclarke_all : ∀ C : RddpCutPass d N,
      IsClarkeCutPass P C → IsBoundedSubgradCutPass P C_V C := fun C hC ↦
    isBoundedSubgradCutPassFrom_zero_iff.1 (hclarke_from 0 C (isClarkeCutPassFrom_zero_iff.2 hC))
  refine ⟨C_V, hpos, fun k ↦ ⟨hv_lip k, clarkeSubdiff_nonempty_and_norm_le
      (isCompact_backwardReachableSet hsm k).isClosed (convex_backwardReachableSet hcopp k)
      (convexOn_valueFunction hcopp k) (hpos k) (hv_lip k)⟩,
    fun k C hC ↦ ?_, fun k C hC ↦ ?_, hclarke_all, fun S hne hsub ↦ ?_⟩
  · rcases hcut_lip k C (isBoundedSubgradCutPassFrom_mono (Nat.zero_le _)
        (isBoundedSubgradCutPassFrom_zero_iff.2 hC)) with ⟨hcv, hlip_k⟩
    exact ⟨hcv, hlip_k, clarkeSubdiff_nonempty_and_norm_le
      (isCompact_backwardReachableSet hsm k).isClosed (convex_backwardReachableSet hcopp k)
      hcv (hpos k) hlip_k⟩
  · rcases hone_lip k C (isBoundedSubgradCutPassFrom_mono (Nat.zero_le _)
        (isBoundedSubgradCutPassFrom_zero_iff.2 hC)) with ⟨hcv, hlip_k⟩
    exact ⟨hcv, hlip_k, clarkeSubdiff_nonempty_and_norm_le
      (isCompact_backwardReachableSet hsm k.castSucc).isClosed
      (convex_backwardReachableSet hcopp k.castSucc) hcv (hpos k.castSucc) hlip_k⟩
  · obtain ⟨cutSlope, hclarke_s⟩ := exists_clarkeCutPass_of_sampleSet hcopp hlip S hne hsub
    exact ⟨cutSlope, hclarke_s, hclarke_all ⟨S, hne, cutSlope⟩ hclarke_s⟩

/-- Any valid Clarke cut pass `IsClarkeCutPass P C` satisfies `IsBoundedSubgradCutPass P C_V C`
for the uniform stage Lipschitz bounds `C_V`. -/
theorem IsClarkeCutPass.isBoundedSubgradCutPass {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {C : RddpCutPass d N}
    (hcut : IsClarkeCutPass P C) :
    ∃ C_V : Fin (N + 1) → ℝ, (∀ k : Fin (N + 1), 0 < C_V k) ∧
      IsBoundedSubgradCutPass P C_V C := by
  obtain ⟨C_V, hpos, _, _, _, hclarke, _⟩ := exists_uniform_lipschitz_subgrad hcopp hlip
  exact ⟨C_V, hpos, hclarke C hcut⟩

/-- **Uniform global Lipschitz and Clarke subgradient bounds for RDDP
(`exists_uniform_lipschitz_rddp`)**:
under `IsCOPP P` and `HasLipschitzControlBounds P`, there exist stage constants `C_V k > 0`
(independent of the cut pass `C` and loop index `p`) bounding the Lipschitz constants and
domain-restricted Clarke subgradients of `P.valueFunction`, `C.cutApproxValue P`, and
`C.oneStepApproxValue P` across all valid Clarke cut passes `IsClarkeCutPass P C`. -/
theorem exists_uniform_lipschitz_rddp {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) :
    ∃ C_V : Fin (N + 1) → ℝ,
      (∀ k : Fin (N + 1), 0 < C_V k) ∧
      (∀ k : Fin (N + 1),
        (∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |P.valueFunction k y₁ - P.valueFunction k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
        ∀ x ∈ P.backwardReachableSet k,
          (domainClarkeGradSubdiff (P.backwardReachableSet k) (P.valueFunction k) x).Nonempty ∧
          ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k) (P.valueFunction k) x,
            ‖g‖ ≤ C_V k) ∧
      (∀ (k : Fin (N + 1)) (C : RddpCutPass d N), IsClarkeCutPass P C →
        ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) ∧
        (∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |C.cutApproxValue P k y₁ - C.cutApproxValue P k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
        ∀ x ∈ P.backwardReachableSet k,
          (domainClarkeGradSubdiff (P.backwardReachableSet k) (C.cutApproxValue P k) x).Nonempty ∧
          ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k) (C.cutApproxValue P k) x,
            ‖g‖ ≤ C_V k) ∧
      ∀ (k : Fin N) (C : RddpCutPass d N), IsClarkeCutPass P C →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) ∧
        (∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
          |C.oneStepApproxValue P k y₁ - C.oneStepApproxValue P k y₂| ≤
            C_V k.castSucc * ‖y₁ - y₂‖) ∧
        ∀ x ∈ P.backwardReachableSet k.castSucc,
          (domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (C.oneStepApproxValue P k) x).Nonempty ∧
          ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
              (C.oneStepApproxValue P k) x,
            ‖g‖ ≤ C_V k.castSucc := by
  obtain ⟨C_V, hpos, hv_all, hcut_all, hone_all, hclarke, _⟩ :=
    exists_uniform_lipschitz_subgrad hcopp hlip
  exact ⟨C_V, hpos, hv_all,
    fun k C hC ↦ hcut_all k C (hclarke C hC), fun k C hC ↦ hone_all k C (hclarke C hC)⟩

private lemma cutApproxValue_conv_lip_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin (N + 1)) :
    ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) ∧
      ∃ c > 0, ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
        |C.cutApproxValue P k y₁ - C.cutApproxValue P k y₂| ≤ c * ‖y₁ - y₂‖ := by
  by_cases hk : k = Fin.last N
  · subst hk
    obtain ⟨cN, hcN_pos, hterm_lip⟩ := termCost_global_lipschitz hcopp
    have hconvN : ConvexOn ℝ (P.backwardReachableSet (Fin.last N)) P.termCost :=
      hcopp.termCost_convex.subset (subset_univ _) (convex_backwardReachableSet hcopp _)
    refine ⟨hconvN.congr fun x _ ↦ (C.cutApproxValue_last P x).symm, cN, hcN_pos,
      fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [C.cutApproxValue_last P y₁, C.cutApproxValue_last P y₂]
    exact hterm_lip y₁ hy₁ y₂ hy₂
  · let j : Fin N := ⟨k, lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) fun h ↦ hk (Fin.ext h)⟩
    have hkj : k = j.castSucc := Fin.ext rfl
    rw [hkj]
    rcases cutApproxValue_castSucc_convex_and_lipschitz P C j
        (convex_backwardReachableSet hcopp j.castSucc)
        (fun xi hxi ↦ (hcut.2 j xi hxi).1) with ⟨hcv, hlip_j⟩
    exact ⟨hcv, max (C_V j.castSucc) 1, by positivity, fun y₁ _ y₂ _ ↦
      (hlip_j y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- Convexity of `C.cutApproxValue P k` on `\mathcal{B}_k` for any bounded-subgradient pass. -/
theorem convexOn_cutApproxValue_of_subgrad {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin (N + 1)) :
    ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) :=
  (cutApproxValue_conv_lip_of_subgrad hcopp hcut k).1

/-- Continuity of `C.cutApproxValue P k` on `\mathcal{B}_k` for any bounded-subgradient pass. -/
theorem continuousOn_cutApproxValue_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin (N + 1)) :
    ContinuousOn (C.cutApproxValue P k) (P.backwardReachableSet k) :=
  let ⟨_, _, hlip_k⟩ := (cutApproxValue_conv_lip_of_subgrad hcopp hcut k).2
  continuousOn_of_lipschitz_on_set hlip_k

/-- Convexity of `C.oneStepApproxValue P k` on `\mathcal{B}_k` for any bounded-subgradient pass. -/
theorem convexOn_oneStepApproxValue_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N) :
    ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) :=
  oneStepFromNext_convexOn hcopp k
    (convexOn_cutApproxValue_of_subgrad hcopp hcut k.succ)
    (continuousOn_cutApproxValue_of_subgrad hcopp hcut k.succ)

/-- Continuity of `C.oneStepApproxValue P k` on `\mathcal{B}_k` for any bounded-subgradient pass. -/
theorem continuousOn_oneStepApproxValue_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N) :
    ContinuousOn (C.oneStepApproxValue P k) (P.backwardReachableSet k.castSucc) := by
  obtain ⟨hcv_succ, _, hc_succ, hlip_succ⟩ := cutApproxValue_conv_lip_of_subgrad hcopp hcut k.succ
  obtain ⟨_, _, hbell⟩ := oneStepBellman_convex_and_lipschitz hcopp hlip k hc_succ
  exact continuousOn_of_lipschitz_on_set (hbell (C.cutApproxValue P k.succ) hcv_succ hlip_succ).2

/-- Convexity of `C.cutApproxValue P k` on `\mathcal{B}_k` for any Clarke cut pass. -/
theorem convexOn_cutApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin (N + 1)) :
    ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  convexOn_cutApproxValue_of_subgrad hcopp hsub k

/-- Convexity of `C.oneStepApproxValue P k` on `\mathcal{B}_k` for any Clarke cut pass. -/
theorem convexOn_oneStepApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin N) :
    ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  convexOn_oneStepApproxValue_of_subgrad hcopp hsub k

/-- Continuity of `C.cutApproxValue P k` on `\mathcal{B}_k` for any Clarke cut pass. -/
theorem continuousOn_cutApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin (N + 1)) :
    ContinuousOn (C.cutApproxValue P k) (P.backwardReachableSet k) :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  continuousOn_cutApproxValue_of_subgrad hcopp hsub k

/-- Continuity of `C.oneStepApproxValue P k` on `\mathcal{B}_k` for any Clarke cut pass. -/
theorem continuousOn_oneStepApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin N) :
    ContinuousOn (C.oneStepApproxValue P k) (P.backwardReachableSet k.castSucc) :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  continuousOn_oneStepApproxValue_of_subgrad hcopp hlip hsub k

/-- **Proposition 1 (`prop:Lipschitz`, local Clarke form)**: for each stage `k : Fin N` and
`x ∈ \mathcal{B}_k`, there exist neighborhood radius `ε > 0` and local Lipschitz constant `C_V > 0`
independent of the RDDP loop `p` (uniform across all `C` satisfying `IsClarkeCutPass P C`) such
that `\widehat{\mathcal{V}}_k^p`, `\mathcal{V}_k^p`, and `V_k^*` are convex on `\mathcal{B}_k`,
`C_V`-Lipschitz on `\mathcal{B}_k ∩ \mathbb{B}(x, ε)`, and have nonempty domain-restricted Clarke
subdifferentials at `x` bounded in norm by `C_V`. -/
theorem prop_lipschitz_rddp {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    (k : Fin N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.backwardReachableSet k.castSucc) :
    ∃ ε > 0, ∃ C_V > 0,
      (∀ C : RddpCutPass d N, IsClarkeCutPass P C →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) ∧
        (∀ y₁ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
         ∀ y₂ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
           |C.oneStepApproxValue P k y₁ - C.oneStepApproxValue P k y₂| ≤ C_V * ‖y₁ - y₂‖) ∧
        (domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
          (C.oneStepApproxValue P k) x).Nonempty ∧
        ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (C.oneStepApproxValue P k) x, ‖g‖ ≤ C_V) ∧
      (∀ C : RddpCutPass d N, IsClarkeCutPass P C →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.cutApproxValue P k.castSucc) ∧
        (∀ y₁ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
         ∀ y₂ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
           |C.cutApproxValue P k.castSucc y₁ - C.cutApproxValue P k.castSucc y₂| ≤
             C_V * ‖y₁ - y₂‖) ∧
        (domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
          (C.cutApproxValue P k.castSucc) x).Nonempty ∧
        ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
            (C.cutApproxValue P k.castSucc) x, ‖g‖ ≤ C_V) ∧
      ConvexOn ℝ (P.backwardReachableSet k.castSucc) (P.valueFunction k.castSucc) ∧
      (∀ y₁ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
       ∀ y₂ ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball x ε,
         |P.valueFunction k.castSucc y₁ - P.valueFunction k.castSucc y₂| ≤ C_V * ‖y₁ - y₂‖) ∧
      (domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
        (P.valueFunction k.castSucc) x).Nonempty ∧
      ∀ g ∈ domainClarkeGradSubdiff (P.backwardReachableSet k.castSucc)
          (P.valueFunction k.castSucc) x, ‖g‖ ≤ C_V := by
  obtain ⟨C_V, hpos, hv_all, hcut_all, hone_all⟩ := exists_uniform_lipschitz_rddp hcopp hlip
  refine ⟨1, zero_lt_one, C_V k.castSucc, hpos k.castSucc, ?_, ?_,
    convexOn_valueFunction hcopp k.castSucc,
    fun y₁ hy₁ y₂ hy₂ ↦ (hv_all k.castSucc).1 y₁ hy₁.1 y₂ hy₂.1, (hv_all k.castSucc).2 x hx⟩
  · intro C hC
    rcases hone_all k C hC with ⟨hcv, hlip_one, hcl_one⟩
    exact ⟨hcv, fun y₁ hy₁ y₂ hy₂ ↦ hlip_one y₁ hy₁.1 y₂ hy₂.1, hcl_one x hx⟩
  · intro C hC
    rcases hcut_all k.castSucc C hC with ⟨hcv, hlip_cut, hcl_cut⟩
    exact ⟨hcv, fun y₁ hy₁ y₂ hy₂ ↦ hlip_cut y₁ hy₁.1 y₂ hy₂.1, hcl_cut x hx⟩

/-- **Proposition 1 (`prop:Lipschitz`, `arXiv:2605.19089v2`)**: there exist uniform stage constants
`C_V k > 0` (independent of `p` and the cut-generation sets) such that for any nonempty finite
sample sets `S k ⊆ \mathcal{B}_k`, backward cut generation admits bounded-subgradient slopes
satisfying `IsBoundedSubgradCutPass P C_V ⟨S, hne, cutSlope⟩`; and for every pass `C` satisfying
`IsBoundedSubgradCutPass P C_V C`, `\widehat{\mathcal{V}}_k^p`, `\mathcal{V}_k^p`, and `V_k^*`
are convex and `C_V`-Lipschitz continuous on `\mathcal{B}_k`. -/
theorem prop_lipschitz_rddp_v2 {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) :
    ∃ C_V : Fin (N + 1) → ℝ,
      (∀ k : Fin (N + 1), 0 < C_V k) ∧
      (∀ (S : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d)))
          (hne : ∀ k : Fin N, (S k).Nonempty),
          (∀ k : Fin N,
            (S k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet k.castSucc) →
          ∃ cutSlope : (k : Fin N) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
            IsBoundedSubgradCutPass P C_V ⟨S, hne, cutSlope⟩) ∧
      (∀ (k : Fin N) (C : RddpCutPass d N), IsBoundedSubgradCutPass P C_V C →
        ConvexOn ℝ (P.backwardReachableSet k.castSucc) (C.oneStepApproxValue P k) ∧
        ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
          |C.oneStepApproxValue P k y₁ - C.oneStepApproxValue P k y₂| ≤
            C_V k.castSucc * ‖y₁ - y₂‖) ∧
      (∀ (k : Fin (N + 1)) (C : RddpCutPass d N), IsBoundedSubgradCutPass P C_V C →
        ConvexOn ℝ (P.backwardReachableSet k) (C.cutApproxValue P k) ∧
        ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |C.cutApproxValue P k y₁ - C.cutApproxValue P k y₂| ≤ C_V k * ‖y₁ - y₂‖) ∧
      ∀ k : Fin (N + 1),
        ConvexOn ℝ (P.backwardReachableSet k) (P.valueFunction k) ∧
        ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
          |P.valueFunction k y₁ - P.valueFunction k y₂| ≤ C_V k * ‖y₁ - y₂‖ := by
  obtain ⟨C_V, hpos, hv_all, hcut_all, hone_all, _, hsample⟩ :=
    exists_uniform_lipschitz_subgrad hcopp hlip
  refine ⟨C_V, hpos, fun S hne hsub ↦ let ⟨cutSlope, _, hs⟩ := hsample S hne hsub; ⟨cutSlope, hs⟩,
    fun k C hC ↦ let ⟨hcv, hl, _⟩ := hone_all k C hC; ⟨hcv, hl⟩,
    fun k C hC ↦ let ⟨hcv, hl, _⟩ := hcut_all k C hC; ⟨hcv, hl⟩,
    fun k ↦ ⟨convexOn_valueFunction hcopp k, (hv_all k).1⟩⟩

end Proposition1Lipschitz

/-! ### 3. Proposition 2: Pointwise Lower Bounds and Value-Function Sandwich -/

section Proposition2ValueBounds

/-- Supporting-hyperplane lower bound `\mathcal{V}_k^p(z) ≤ \widehat{\mathcal{V}}_k^p(z)` on
`\mathcal{B}_k` for any bounded-subgradient pass (Proposition 2, first inequality of Eq. 16). -/
theorem cutApproxValue_le_oneStepApproxValue_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    C.cutApproxValue P k.castSucc z ≤ C.oneStepApproxValue P k z := by
  rw [C.cutApproxValue_castSucc P k z, Finset.sup'_le_iff]
  exact fun xi hxi ↦ (hcut.2 k xi hxi).2 z hz

/-- Exactness at sampled states (`eq:proof_ardp_previous_sample`, Eq. 38) for any
bounded-subgradient pass: `\mathcal{V}_k^p(z) = \widehat{\mathcal{V}}_k^p(z)` for
`z ∈ \mathcal{S}_k^p`. -/
theorem cutApproxValue_eq_oneStepApproxValue_of_mem_sampleSet_of_subgrad {d N : ℕ}
    {ιf : Fin N → Type*} {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh}
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) {k : Fin N}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ C.sampleSet k) :
    C.cutApproxValue P k.castSucc z = C.oneStepApproxValue P k z := by
  refine le_antisymm (cutApproxValue_le_oneStepApproxValue_of_subgrad hcut k (hcut.1 k hz)) ?_
  rw [C.cutApproxValue_castSucc P k z]; exact Finset.le_sup'_of_le _ hz (by simp)

private lemma oneStepApproxValue_le_valueFunction_of_cut_le {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N)
    (ih : ∀ z ∈ P.backwardReachableSet k.succ,
      C.cutApproxValue P k.succ z ≤ P.valueFunction k.succ z)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    C.oneStepApproxValue P k z ≤ P.valueFunction k.castSucc z := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases oneStepFromNext_exists_min hsm k
      (continuousOn_cutApproxValue_of_subgrad hcopp hcut k.succ) hz with ⟨v, _, hval, hle⟩
  rcases exists_mem_admissibleControlSet_eq_valueFunction hsm hz with ⟨uStar, huStar, hbell⟩
  change RddpCutPass.oneStepFromNext P k (C.cutApproxValue P k.succ) z ≤ _
  rw [hval, ← hbell]
  linarith [hle uStar huStar, ih _ (P.mem_admissibleControlSet_iff.1 huStar).2]

/-- Pointwise lower bound `\mathcal{V}_k^p(z) ≤ V_k^*(z)` on `\mathcal{B}_k` for any
bounded-subgradient pass and every stage `k : Fin (N + 1)` (Proposition 2). -/
theorem cutApproxValue_le_valueFunction_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) :
    ∀ (k : Fin (N + 1)) {z : EuclideanSpace ℝ (Fin d)},
      z ∈ P.backwardReachableSet k → C.cutApproxValue P k z ≤ P.valueFunction k z := by
  refine backwardInduction_fin ?_ ?_
  · intro z hz
    rw [C.cutApproxValue_last P z, P.valueFunction_last (P.backwardReachableSet_last ▸ hz)]
  · intro k ih z hz
    exact (cutApproxValue_le_oneStepApproxValue_of_subgrad hcut k hz).trans
      (oneStepApproxValue_le_valueFunction_of_cut_le hcopp hcut k (fun _ hw ↦ ih hw) hz)

/-- Pointwise lower bound `\widehat{\mathcal{V}}_k^p(z) ≤ V_k^*(z)` on `\mathcal{B}_k` for any
bounded-subgradient pass and every stage `k : Fin N` (Proposition 2, Eq. 16). -/
theorem oneStepApproxValue_le_valueFunction_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    C.oneStepApproxValue P k z ≤ P.valueFunction k.castSucc z :=
  oneStepApproxValue_le_valueFunction_of_cut_le hcopp hcut k
    (fun _ hw ↦ cutApproxValue_le_valueFunction_of_subgrad hcopp hcut k.succ hw) hz

/-- **Proposition 2 (`prop:bound_of_value_function`, Eq. 16, bounded-subgradient form)**: for any
tail-feasible solution `(x, u)` from stage `k : Fin N`, the cut-based approximation, one-step
Bellman approximation, optimal value function, and real tail cost satisfy
`\mathcal{V}_k^p(x_k) ≤ \widehat{\mathcal{V}}_k^p(x_k) ≤ V_k^*(x_k) ≤ J_k(x, u)`. -/
theorem prop_bound_of_value_function_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (htail : P.IsTailFeasibleFrom (k : ℕ) x u) :
    C.cutApproxValue P k.castSucc (x k.castSucc) ≤ C.oneStepApproxValue P k (x k.castSucc) ∧
      C.oneStepApproxValue P k (x k.castSucc) ≤ P.valueFunction k.castSucc (x k.castSucc) ∧
      P.valueFunction k.castSucc (x k.castSucc) ≤ P.tailCost (k : ℕ) x u := by
  have htail_cs : P.IsTailFeasibleFrom (k.castSucc : ℕ) x u := by
    simpa [Fin.val_castSucc] using htail
  have hxk : x k.castSucc ∈ P.backwardReachableSet k.castSucc :=
    OppProgram.IsTailFeasibleFrom.mem_backwardReachableSet P htail_cs
  refine ⟨cutApproxValue_le_oneStepApproxValue_of_subgrad hcut k hxk,
    oneStepApproxValue_le_valueFunction_of_subgrad hcopp hcut k hxk, ?_⟩
  simpa [Fin.val_castSucc] using
    valueFunction_le_tailCost hcopp.toHasSmoothCompactAssumptions k.castSucc htail_cs

/-- Specialization of `prop_bound_of_value_function_of_subgrad` to any full feasible trajectory
`(x, u)` of `P`. -/
theorem prop_bound_of_value_function_of_isFeasibleTrajectory_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) :
    C.cutApproxValue P k.castSucc (x k.castSucc) ≤ C.oneStepApproxValue P k (x k.castSucc) ∧
      C.oneStepApproxValue P k (x k.castSucc) ≤ P.valueFunction k.castSucc (x k.castSucc) ∧
      P.valueFunction k.castSucc (x k.castSucc) ≤ P.tailCost (k : ℕ) x u := by
  rcases (P.isFeasibleTrajectory_iff x u).1 hfeas with ⟨hd, hs, hm, _, hterm⟩
  exact prop_bound_of_value_function_of_subgrad hcopp hcut k
    ((P.isTailFeasibleFrom_iff _ _ _).2 ⟨fun j _ ↦ hd j, fun j _ ↦ hs j, fun j _ ↦ hm j, hterm⟩)

/-- Supporting-hyperplane lower bound `\mathcal{V}_k^p(z) ≤ \widehat{\mathcal{V}}_k^p(z)` on
`\mathcal{B}_k` (Proposition 2, first inequality of Eq. 16). -/
theorem cutApproxValue_le_oneStepApproxValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin N)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    C.cutApproxValue P k.castSucc z ≤ C.oneStepApproxValue P k z :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  cutApproxValue_le_oneStepApproxValue_of_subgrad hsub k hz

/-- Exactness at sampled states (`eq:proof_ardp_previous_sample`, Eq. 38): for every sampled point
`z ∈ \mathcal{S}_k^p`, `\mathcal{V}_k^p(z) = \widehat{\mathcal{V}}_k^p(z)`. -/
theorem cutApproxValue_eq_oneStepApproxValue_of_mem_sampleSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ C.sampleSet k) :
    C.cutApproxValue P k.castSucc z = C.oneStepApproxValue P k z :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  cutApproxValue_eq_oneStepApproxValue_of_mem_sampleSet_of_subgrad hsub hz

/-- Pointwise lower bound `\mathcal{V}_k^p(z) ≤ V_k^*(z)` on `\mathcal{B}_k` for every stage
`k : Fin (N + 1)` (Proposition 2). -/
theorem cutApproxValue_le_valueFunction {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) :
    ∀ (k : Fin (N + 1)) {z : EuclideanSpace ℝ (Fin d)},
      z ∈ P.backwardReachableSet k → C.cutApproxValue P k z ≤ P.valueFunction k z :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  cutApproxValue_le_valueFunction_of_subgrad hcopp hsub

/-- Pointwise lower bound `\widehat{\mathcal{V}}_k^p(z) ≤ V_k^*(z)` on `\mathcal{B}_k` for every
stage `k : Fin N` (Proposition 2, second inequality of Eq. 16). -/
theorem oneStepApproxValue_le_valueFunction {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin N)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    C.oneStepApproxValue P k z ≤ P.valueFunction k.castSucc z :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  oneStepApproxValue_le_valueFunction_of_subgrad hcopp hsub k hz

/-- **Proposition 2 (`prop:bound_of_value_function`, Eq. 16)**: for any tail-feasible solution
`(x, u)` from stage `k : Fin N`, the cut-based approximation, one-step Bellman approximation,
optimal value function, and real tail cost satisfy
`\mathcal{V}_k^p(x_k) ≤ \widehat{\mathcal{V}}_k^p(x_k) ≤ V_k^*(x_k) ≤ J_k(x, u)`. -/
theorem prop_bound_of_value_function {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) (k : Fin N)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (htail : P.IsTailFeasibleFrom (k : ℕ) x u) :
    C.cutApproxValue P k.castSucc (x k.castSucc) ≤ C.oneStepApproxValue P k (x k.castSucc) ∧
      C.oneStepApproxValue P k (x k.castSucc) ≤ P.valueFunction k.castSucc (x k.castSucc) ∧
      P.valueFunction k.castSucc (x k.castSucc) ≤ P.tailCost (k : ℕ) x u :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  prop_bound_of_value_function_of_subgrad hcopp hsub k htail

/-- Specialization of Proposition 2 (`prop_bound_of_value_function`) to any full feasible
trajectory `(x, u)` of `P`. -/
theorem prop_bound_of_value_function_of_isFeasibleTrajectory {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    (k : Fin N) {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) :
    C.cutApproxValue P k.castSucc (x k.castSucc) ≤ C.oneStepApproxValue P k (x k.castSucc) ∧
      C.oneStepApproxValue P k (x k.castSucc) ≤ P.valueFunction k.castSucc (x k.castSucc) ∧
      P.valueFunction k.castSucc (x k.castSucc) ≤ P.tailCost (k : ℕ) x u :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  prop_bound_of_value_function_of_isFeasibleTrajectory_subgrad hcopp hsub k hfeas

end Proposition2ValueBounds

end Papers.arxiv_2605_19089
