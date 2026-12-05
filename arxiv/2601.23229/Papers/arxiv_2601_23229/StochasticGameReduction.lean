module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Ehsan
   Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano, "Strongly Polynomial Time
   Complexity of Policy Iteration for $L_\infty$ Robust MDPs", arXiv:2601.23229,
   https://arxiv.org/abs/2601.23229. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2601_23229.Homotopy
public import Papers.arxiv_2601_23229.MarkovChain
public import Papers.arxiv_2601_23229.RMDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction from Turn-Based Stochastic Games to $L_\infty$ Robust MDPs

This module formalizes Appendix A (`app:stochastic-games`, `appendix.tex:1-32`) of
`arXiv:2601.23229`: any discounted turn-based stochastic game `G = (S₁, S₂, Sr, c, Succ, P)`
is equivalent to an $(s, a)$-rectangular $L_\infty$ Robust MDP `G.toLInfRMDP`, with a
transition-preserving correspondence between strategy profiles in `G` and policy profiles in
`G.toLInfRMDP`.

## Main definitions

* `Papers.arxiv_2601_23229.SGState`: disjoint union `S₁ ⊕ S₂ ⊕ Sr` of player-1, player-2,
  and randomized states.
* `Papers.arxiv_2601_23229.TurnBasedStochasticGame`: finite turn-based stochastic game.
* `Papers.arxiv_2601_23229.TurnBasedStochasticGame.toLInfRMDP`: the $L_\infty$ RMDP
  encoding of `G` (radii `0` on `S₁ ∪ Sr`, radius `1` on `S₂`).
* `Papers.arxiv_2601_23229.SGStrategyProfile`: stationary deterministic player-1 and
  randomized player-2 strategy profile `(σ₁, σ₂)`.

## Main results

* `Papers.arxiv_2601_23229.game_to_rmdp_profile`: every strategy profile in `G` maps to
  a policy profile in `G.toLInfRMDP` with identical transition matrix and discounted value.
* `Papers.arxiv_2601_23229.rmdp_to_game_profile`: every policy profile in `G.toLInfRMDP`
  maps to a strategy profile in `G` with identical transition matrix and discounted value.
-/

public section

namespace Papers.arxiv_2601_23229

open scoped BigOperators Matrix

/-- Disjoint state space `S₁ ⊎ S₂ ⊎ Sr` of a turn-based stochastic game (`appendix.tex:4`). -/
abbrev SGState (S₁ S₂ Sr : Type*) := S₁ ⊕ S₂ ⊕ Sr

/-- A finite turn-based stochastic game `G = (S₁, S₂, Sr, c, Succ, P)` (`appendix.tex:2-9`). -/
structure TurnBasedStochasticGame (S₁ S₂ Sr : Type*)
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr] where
  /-- Cost of visiting each state. -/
  cost : SGState S₁ S₂ Sr → ℝ
  /-- Successor set for each player-1 state (nonempty). -/
  succ₁ : S₁ → Finset (SGState S₁ S₂ Sr)
  /-- Successor set for each player-2 state (nonempty). -/
  succ₂ : S₂ → Finset (SGState S₁ S₂ Sr)
  /-- Nonemptiness of player-1 successor sets. -/
  succ₁_nonempty : ∀ s : S₁, (succ₁ s).Nonempty
  /-- Nonemptiness of player-2 successor sets. -/
  succ₂_nonempty : ∀ s : S₂, (succ₂ s).Nonempty
  /-- Transition probability distribution at each randomized state. -/
  trans : Sr → SGState S₁ S₂ Sr → ℝ
  /-- Nonnegativity of randomized transitions. -/
  trans_nonneg : ∀ s t, 0 ≤ trans s t
  /-- Randomized transitions sum to `1`. -/
  trans_sum : ∀ s, ∑ t : SGState S₁ S₂ Sr, trans s t = 1

/-- A stationary (deterministic player-1, randomized player-2) strategy profile in `G`. -/
structure SGStrategyProfile {S₁ S₂ Sr : Type*}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr] (G : TurnBasedStochasticGame S₁ S₂ Sr) where
  /-- Player-1 deterministic strategy choosing a successor in `G.succ₁ s`. -/
  strat₁ : S₁ → SGState S₁ S₂ Sr
  /-- Player-1 strategy respects successor sets. -/
  strat₁_mem : ∀ s : S₁, strat₁ s ∈ G.succ₁ s
  /-- Player-2 randomized strategy choosing a distribution in `Δ(G.succ₂ s)`. -/
  strat₂ : S₂ → SGState S₁ S₂ Sr → ℝ
  /-- Nonnegativity of player-2 strategy. -/
  strat₂_nonneg : ∀ s t, 0 ≤ strat₂ s t
  /-- Player-2 strategy sums to `1`. -/
  strat₂_sum : ∀ s, ∑ t : SGState S₁ S₂ Sr, strat₂ s t = 1
  /-- Player-2 strategy is supported on `G.succ₂ s`. -/
  strat₂_supp : ∀ s t, t ∉ G.succ₂ s → strat₂ s t = 0

/-- Transition matrix induced by a strategy profile `(σ₁, σ₂)` in `G`. -/
def SGStrategyProfile.toMatrix {S₁ S₂ Sr : Type*}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr] {G : TurnBasedStochasticGame S₁ S₂ Sr}
    (π : SGStrategyProfile G) : Matrix (SGState S₁ S₂ Sr) (SGState S₁ S₂ Sr) ℝ :=
  Matrix.of fun s t ↦
    match s with
    | Sum.inl s₁ => if t = π.strat₁ s₁ then 1 else 0
    | Sum.inr (Sum.inl s₂) => π.strat₂ s₂ t
    | Sum.inr (Sum.inr sr) => G.trans sr t

/-- Induced transition matrix of a stochastic game strategy profile is row-stochastic. -/
theorem SGStrategyProfile.toMatrix_mem_rowStochastic {S₁ S₂ Sr : Type*}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr] {G : TurnBasedStochasticGame S₁ S₂ Sr}
    (π : SGStrategyProfile G) :
    π.toMatrix ∈ Matrix.rowStochastic ℝ (SGState S₁ S₂ Sr) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
  · cases s with
    | inl s₁ => dsimp [toMatrix]; split_ifs <;> norm_num
    | inr s' =>
      cases s' with
      | inl s₂ => exact π.strat₂_nonneg s₂ t
      | inr sr => exact G.trans_nonneg sr t
  · cases s with
    | inl s₁ =>
      dsimp [toMatrix]
      simp [Finset.sum_ite_eq']
    | inr s' =>
      cases s' with
      | inl s₂ => exact π.strat₂_sum s₂
      | inr sr => exact G.trans_sum sr

/-- Canonical reduction from a turn-based stochastic game `G` to an $L_\infty$ RMDP
(`appendix.tex:19-26`): actions are target states `SGState S₁ S₂ Sr`, with `radius = 0` at
`S₁ ∪ Sr` and `radius = 1` at `S₂`. -/
noncomputable def TurnBasedStochasticGame.toLInfRMDP {S₁ S₂ Sr : Type*}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr]
    (G : TurnBasedStochasticGame S₁ S₂ Sr) :
    LInfRMDP (SGState S₁ S₂ Sr) (SGState S₁ S₂ Sr) where
  cost := G.cost
  succ s a :=
    match s with
    | Sum.inl s₁ => {if a ∈ G.succ₁ s₁ then a else (G.succ₁_nonempty s₁).choose}
    | Sum.inr (Sum.inl s₂) => G.succ₂ s₂
    | Sum.inr (Sum.inr _) => Finset.univ
  nominal s a t :=
    match s with
    | Sum.inl s₁ =>
      let target := if a ∈ G.succ₁ s₁ then a else (G.succ₁_nonempty s₁).choose
      if t = target then 1 else 0
    | Sum.inr (Sum.inl s₂) =>
      if t = (G.succ₂_nonempty s₂).choose then 1 else 0
    | Sum.inr (Sum.inr sr) => G.trans sr t
  radius s _ :=
    match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 0
  nominal_nonneg s a t := by
    cases s with
    | inl s₁ => dsimp; split_ifs <;> norm_num
    | inr s' =>
      cases s' with
      | inl s₂ => dsimp; split_ifs <;> norm_num
      | inr sr => exact G.trans_nonneg sr t
  nominal_sum s a := by
    cases s with
    | inl s₁ => dsimp; simp [Finset.sum_ite_eq']
    | inr s' =>
      cases s' with
      | inl s₂ => dsimp; simp [Finset.sum_ite_eq']
      | inr sr => exact G.trans_sum sr
  nominal_supp s a t ht := by
    cases s with
    | inl s₁ =>
      dsimp at ht ⊢
      rw [Finset.mem_singleton] at ht
      simp [ht]
    | inr s' =>
      cases s' with
      | inl s₂ =>
        dsimp at ht ⊢
        have hch : (G.succ₂_nonempty s₂).choose ∈ G.succ₂ s₂ :=
          (G.succ₂_nonempty s₂).choose_spec
        have hne : t ≠ (G.succ₂_nonempty s₂).choose := fun heq ↦ ht (heq ▸ hch)
        simp [hne]
      | inr sr => exact (ht (Finset.mem_univ t)).elim
  radius_nonneg s _ := by
    cases s with
    | inl _ => norm_num
    | inr s' => cases s' <;> norm_num

/-- Part 1 of Appendix A (`appendix.tex:30`): every strategy profile `(σ₁, σ₂)` in `G` induces
a policy profile `(σ, ρ)` in `G.toLInfRMDP` with identical transition matrix and hence identical
discounted value. -/
theorem game_to_rmdp_profile {S₁ S₂ Sr : Type*}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr]
    (G : TurnBasedStochasticGame S₁ S₂ Sr) (π : SGStrategyProfile G) (γ : ℝ) :
    ∃ (σ : AgentPolicy (SGState S₁ S₂ Sr) (SGState S₁ S₂ Sr))
      (ρ : EnvPolicy (G.toLInfRMDP.induceRMC σ)),
      ρ.toMatrix = π.toMatrix ∧
      mcValue ρ.toMatrix G.toLInfRMDP.cost γ = mcValue π.toMatrix G.cost γ := by
  let σ : AgentPolicy (SGState S₁ S₂ Sr) (SGState S₁ S₂ Sr) := fun s ↦
    match s with
    | Sum.inl s₁ => π.strat₁ s₁
    | Sum.inr s' => Sum.inr s'
  let ρ : EnvPolicy (G.toLInfRMDP.induceRMC σ) :=
    { toFun := fun s t ↦ π.toMatrix s t
      mem := fun s ↦ by
        refine ⟨fun t ↦ (Matrix.mem_rowStochastic_iff_sum.mp π.toMatrix_mem_rowStochastic).1 s t,
          (Matrix.mem_rowStochastic_iff_sum.mp π.toMatrix_mem_rowStochastic).2 s,
          fun t ht ↦ ?_, fun t ↦ ?_⟩
        · cases s with
          | inl s₁ =>
            rw [LInfRMDP.induceRMC_succ] at ht
            dsimp [TurnBasedStochasticGame.toLInfRMDP, σ] at ht
            rw [ite_eq_left (π.strat₁_mem s₁), Finset.mem_singleton] at ht
            simp [SGStrategyProfile.toMatrix, ht]
          | inr s' =>
            cases s' with
            | inl s₂ =>
              rw [LInfRMDP.induceRMC_succ] at ht
              dsimp [TurnBasedStochasticGame.toLInfRMDP] at ht
              exact π.strat₂_supp s₂ t ht
            | inr sr => exact (ht (Finset.mem_univ t)).elim
        · cases s with
          | inl s₁ =>
            rw [LInfRMDP.induceRMC_nominal, LInfRMDP.induceRMC_radius]
            dsimp [TurnBasedStochasticGame.toLInfRMDP, σ, SGStrategyProfile.toMatrix]
            rw [ite_eq_left (π.strat₁_mem s₁)]
            simp
          | inr s' =>
            cases s' with
            | inl s₂ =>
              rw [LInfRMDP.induceRMC_nominal, LInfRMDP.induceRMC_radius]
              dsimp [TurnBasedStochasticGame.toLInfRMDP, SGStrategyProfile.toMatrix]
              have hnn : 0 ≤ π.strat₂ s₂ t := π.strat₂_nonneg s₂ t
              have hle1 : π.strat₂ s₂ t ≤ 1 := by
                have h := Finset.single_le_sum (fun u _ ↦ π.strat₂_nonneg s₂ u) (Finset.mem_univ t)
                linarith [π.strat₂_sum s₂]
              split_ifs <;> rw [abs_le] <;> constructor <;> linarith
            | inr sr =>
              rw [LInfRMDP.induceRMC_nominal, LInfRMDP.induceRMC_radius]
              simp [TurnBasedStochasticGame.toLInfRMDP, SGStrategyProfile.toMatrix] }
  refine ⟨σ, ρ, ?_, ?_⟩
  · ext s t; rfl
  · rfl

/-- Part 2 of Appendix A (`appendix.tex:31`): every policy profile `(σ, ρ)` in `G.toLInfRMDP`
induces a strategy profile `(σ₁, σ₂)` in `G` with identical transition matrix and hence identical
discounted value. -/
theorem rmdp_to_game_profile {S₁ S₂ Sr : Type*}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    [Fintype Sr] [DecidableEq Sr]
    (G : TurnBasedStochasticGame S₁ S₂ Sr)
    (σ : AgentPolicy (SGState S₁ S₂ Sr) (SGState S₁ S₂ Sr))
    (ρ : EnvPolicy (G.toLInfRMDP.induceRMC σ)) (γ : ℝ) :
    ∃ π : SGStrategyProfile G,
      π.toMatrix = ρ.toMatrix ∧
      mcValue π.toMatrix G.cost γ = mcValue ρ.toMatrix G.toLInfRMDP.cost γ := by
  let π : SGStrategyProfile G :=
    { strat₁ := fun s₁ ↦
        if σ (Sum.inl s₁) ∈ G.succ₁ s₁ then σ (Sum.inl s₁) else (G.succ₁_nonempty s₁).choose
      strat₁_mem := fun s₁ ↦ by
        split_ifs with h
        · exact h
        · exact (G.succ₁_nonempty s₁).choose_spec
      strat₂ := fun s₂ t ↦ ρ.toFun (Sum.inr (Sum.inl s₂)) t
      strat₂_nonneg := fun s₂ t ↦ (ρ.mem (Sum.inr (Sum.inl s₂))).1 t
      strat₂_sum := fun s₂ ↦ (ρ.mem (Sum.inr (Sum.inl s₂))).2.1
      strat₂_supp := fun s₂ t ht ↦ (ρ.mem (Sum.inr (Sum.inl s₂))).2.2.1 t ht }
  have hmat : π.toMatrix = ρ.toMatrix := by
    ext s t
    cases s with
    | inl s₁ =>
      have hbox := (ρ.mem (Sum.inl s₁)).2.2.2 t
      rw [LInfRMDP.induceRMC_nominal, LInfRMDP.induceRMC_radius] at hbox
      simp only [TurnBasedStochasticGame.toLInfRMDP, abs_nonpos_iff, sub_eq_zero] at hbox
      rw [EnvPolicy.toMatrix_apply]
      simpa [SGStrategyProfile.toMatrix, π] using hbox.symm
    | inr s' =>
      cases s' with
      | inl s₂ => rfl
      | inr sr =>
        have hbox := (ρ.mem (Sum.inr (Sum.inr sr))).2.2.2 t
        rw [LInfRMDP.induceRMC_nominal, LInfRMDP.induceRMC_radius] at hbox
        simp only [TurnBasedStochasticGame.toLInfRMDP, abs_nonpos_iff, sub_eq_zero] at hbox
        rw [EnvPolicy.toMatrix_apply]
        simpa [SGStrategyProfile.toMatrix] using hbox.symm
  exact ⟨π, hmat, by rw [hmat]; rfl⟩

end Papers.arxiv_2601_23229
