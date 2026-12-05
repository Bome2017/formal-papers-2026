module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "Towards A
   Goldfarb-Idnani Variant for Strongly Monotone Linear-Quadratic Games", arXiv:2605.16002v1,
   https://arxiv.org/abs/2605.16002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NormalMap
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2605_16002.Problem

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Tactic.FinCases

/-!
# Polyhedral KKT / Variational Inequality / GNE Equivalences (`arXiv:2605.16002v1`)

This module formalizes the equilibrium and KKT characterization results in Section 2 of Alberto
Bemporad, *Towards A Goldfarb-Idnani Variant for Strongly Monotone Linear-Quadratic Games*
(`arXiv:2605.16002v1`):

1. **VI / Joint KKT / Shared-Multiplier GNE equivalences**: unconditional equivalence between
   `VI(X, F)` (`IsVariationalInequalityGNE`), existence of shared joint KKT multipliers
   (`IsJointKKT`), and shared-multiplier GNEs (`HasSharedMultipliersGNE`), proved via
   `VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron`.
2. **Player-level QP optimality and GNE characterizations**: equivalence between player `i`'s
   unilateral QP optimality and existence of per-player KKT multipliers
   (`isQPPrimalOpt_playerSubproblem_iff_exists_hasPlayerKKT`), KKT sufficiency for `IsGNE`
   (`isJointKKT_implies_isGNE`), and characterization of general GNEs via per-player multipliers
   (`isGNE_iff_forall_exists_hasPlayerKKT`).
3. **Local constraint decoupling**: when constraint rows involve only a single player's variables
   (`IsLocalIneqRow`, `IsLocalEqRow`), multiplier updates do not affect other players' stationarity
   conditions, the feasible set factors as a Cartesian product, and GNEs coincide with v-GNEs.
4. **Concrete non-degenerate intended-domain witness**: `twoPlayerCoupledExample`, a coupled
   non-symmetric `2`-player strongly monotone LQ-GNEP with shared inequality and equality
   constraints, verifying joint consistency of all standing assumptions and computing its unique
   v-GNE.

## Main declarations

- `LinearQuadraticGame.isVariationalInequalityGNE_iff_exists_isJointKKT`,
  `LinearQuadraticGame.hasSharedMultipliersGNE_iff_exists_isJointKKT`,
  `LinearQuadraticGame.isVariationalInequalityGNE_iff_hasSharedMultipliersGNE`,
  `LinearQuadraticGame.isQPPrimalOpt_playerSubproblem_iff_exists_hasPlayerKKT`,
  `LinearQuadraticGame.isJointKKT_implies_isGNE`,
  `LinearQuadraticGame.isGNE_iff_forall_exists_hasPlayerKKT`,
  `LinearQuadraticGame.isVariationalInequalityGNE_implies_isGNE`,
  `LinearQuadraticGame.isVariationalInequalityGNE_implies_isGNE_of_posDef`.
- `LinearQuadraticGame.IsLocalIneqRow`, `LinearQuadraticGame.IsLocalEqRow`,
  `LinearQuadraticGame.isLocalIneqRow_blockVec_transpose_mulVec_update`,
  `LinearQuadraticGame.isLocalEqRow_blockVec_transpose_mulVec_update`,
  `LinearQuadraticGame.feasibleSet_eq_pi_of_local`,
  `LinearQuadraticGame.isGNE_iff_isVariationalInequalityGNE_of_local`,
  `LinearQuadraticGame.isGNE_iff_isCostNashEquilibriumOn_of_local`.
- `Papers.arxiv_2605_16002.twoPlayerCoupledExample`,
  `Papers.arxiv_2605_16002.twoPlayerCoupledExample_satisfies_assumptions`,
  `Papers.arxiv_2605_16002.twoPlayerCoupledExample_unique_vgne`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.16002v1`), Section 2
(`\label{sec:problem}`):
- GNE, v-GNE, and joint KKT `\eqref{eq:KKT}` (lines 176–188):
  `isVariationalInequalityGNE_iff_exists_isJointKKT`,
  `hasSharedMultipliersGNE_iff_exists_isJointKKT`, `isJointKKT_implies_isGNE`,
  `isVariationalInequalityGNE_implies_isGNE_of_posDef`.
- Local-constraint decoupling (line 189): `IsLocalIneqRow`, `IsLocalEqRow`,
  `isLocalIneqRow_blockVec_transpose_mulVec_update`,
  `isGNE_iff_isVariationalInequalityGNE_of_local`.
-/

@[expose] public section

namespace Papers.arxiv_2605_16002

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix

namespace LinearQuadraticGame

section EquilibriumAndKKT

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)]

private lemma euclidean_inner_eq_dot (u v : EuclideanSpace ℝ (Σ i, act i)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma transpose_mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

section JointKKTEquivalences

variable [Fintype κ] [Fintype ρ] {game : LinearQuadraticGame ι act κ ρ}
  {x : (Σ i, act i) → ℝ}

/-- **VI / Joint KKT equivalence**: on any `LinearQuadraticGame`, a profile `x` solves `VI(X, F)`
if and only if there exist shared multipliers `(lam, nu)` solving the joint KKT system
`\eqref{eq:KKT}` (no regularity assumption beyond polyhedrality is required). -/
theorem isVariationalInequalityGNE_iff_exists_isJointKKT :
    game.IsVariationalInequalityGNE x ↔ ∃ lam nu, game.IsJointKKT x lam nu := by
  classical
  rw [isVariationalInequalityGNE_iff]
  constructor
  · rintro ⟨hx, hvi⟩
    let cA : κ ⊕ ρ ⊕ ρ → EuclideanSpace ℝ (Σ i, act i) :=
      Sum.elim (fun k ↦ WithLp.toLp 2 (game.A k))
        (Sum.elim (fun r ↦ WithLp.toLp 2 (game.E r))
          (fun r ↦ WithLp.toLp 2 (-game.E r)))
    let dB : κ ⊕ ρ ⊕ ρ → ℝ := Sum.elim game.b (Sum.elim game.f (-game.f))
    have hc_inner : ∀ j (z : EuclideanSpace ℝ (Σ i, act i)), ⟪cA j, z⟫_ℝ = match j with
        | Sum.inl k => (game.A *ᵥ z.ofLp) k
        | Sum.inr (Sum.inl r) => (game.E *ᵥ z.ofLp) r
        | Sum.inr (Sum.inr r) => -(game.E *ᵥ z.ofLp) r := by
      intro j z
      rcases j with k | (r | r) <;> simp [cA, euclidean_inner_eq_dot, mulVec]
    let x₀ : EuclideanSpace ℝ (Σ i, act i) := WithLp.toLp 2 x
    let gGrad : EuclideanSpace ℝ (Σ i, act i) := WithLp.toLp 2 (game.G *ᵥ x + game.g)
    let S : Set (EuclideanSpace ℝ (Σ i, act i)) :=
      Set.univ ∩ {z | ∀ j, ⟪cA j, z⟫_ℝ ≤ dB j}
    have hSeq : S = game.feasibleSetEuclidean := by
      ext z
      simp only [S, mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, Sum.forall,
        hc_inner, dB, Sum.elim_inl, Sum.elim_inr, mem_feasibleSetEuclidean_iff, isFeasible_iff]
      constructor
      · rintro ⟨hA, hE1, hE2⟩
        refine ⟨hA, funext fun r ↦ ?_⟩
        have h1 := hE1 r
        have h2 : -(game.E *ᵥ z.ofLp) r ≤ -game.f r := hE2 r
        linarith
      · rintro ⟨hA, hE⟩
        refine ⟨hA, fun r ↦ ?_, fun r ↦ ?_⟩ <;> simp [hE]
    have hx₀S : x₀ ∈ S := by rw [hSeq]; exact hx
    have hmin_on : IsMinOn (fun z : EuclideanSpace ℝ (Σ i, act i) ↦ ⟪gGrad, z⟫_ℝ) S x₀ :=
      fun z hz ↦ sub_nonneg.mp <| by
        have hz' : z ∈ game.feasibleSetEuclidean := hSeq ▸ hz
        have hdot := hvi z.ofLp hz'
        rwa [← inner_sub_right, euclidean_inner_eq_dot]
    have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Σ i, act i) ↦ ⟪gGrad, z⟫_ℝ) gGrad x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ gGrad).hasFDerivAt
    obtain ⟨μ, hμ_nonneg, hμ_comp, hμ_vi, _⟩ :=
      VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
        (X := (Set.univ : Set (EuclideanSpace ℝ (Σ i, act i))))
        TauCeti.isConvexPolyhedron_univ cA dB hx₀S hmin_on.isLocalMinOn hgrad
    let lam : κ → ℝ := fun k ↦ μ (Sum.inl k)
    let nu : ρ → ℝ := fun r ↦ μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r))
    refine ⟨lam, nu, ?_, hx.2, hx.1, fun k ↦ hμ_nonneg (Sum.inl k), ?_⟩
    · let v : EuclideanSpace ℝ (Σ i, act i) := gGrad + ∑ j, μ j • cA j
      have hv_nn : 0 ≤ ⟪v, -v⟫_ℝ := by
        simpa [v, sub_sub_cancel_left] using hμ_vi (x₀ - v) (mem_univ _)
      have hv_zero : v = 0 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hv_nn
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_nn (sq_nonneg _)))
      ext p
      have hvp : v.ofLp p = 0 := by rw [hv_zero]; rfl
      have hsum_p : (∑ j : κ ⊕ ρ ⊕ ρ, μ j • cA j).ofLp p =
          (game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu) p := by
        rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [PiLp.smul_apply, smul_eq_mul, Pi.add_apply, mulVec, dotProduct, transpose_apply,
          cA, Sum.elim_inl, Sum.elim_inr, lam, nu]
        have hsumK : (∑ k : κ, μ (Sum.inl k) * game.A k p) = ∑ k : κ, game.A k p * μ (Sum.inl k) :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        have hsumE : (∑ r : ρ, μ (Sum.inr (Sum.inl r)) * game.E r p +
            ∑ r : ρ, μ (Sum.inr (Sum.inr r)) * (-game.E r) p) =
            ∑ r : ρ, game.E r p * (μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          change _ + _ * (-(game.E r p)) = _
          ring
        change (∑ k : κ, μ (Sum.inl k) * game.A k p) +
            ((∑ r : ρ, μ (Sum.inr (Sum.inl r)) * game.E r p) +
              (∑ r : ρ, μ (Sum.inr (Sum.inr r)) * (-game.E r) p)) =
          (∑ k : κ, game.A k p * μ (Sum.inl k)) +
            ∑ r : ρ, game.E r p * (μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r)))
        rw [hsumK, hsumE]
      change gGrad.ofLp p + (∑ j, μ j • cA j).ofLp p = 0 at hvp
      rw [hsum_p] at hvp
      simpa [gGrad, add_assoc] using hvp
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := hμ_comp (Sum.inl k)
      simpa [lam, hc_inner, dB, x₀] using hk
  · rintro ⟨lam, nu, hkkt⟩
    refine ⟨hkkt.feasible, fun y hy ↦ ?_⟩
    have hstat : game.G *ᵥ x + game.g = -(game.Aᵀ *ᵥ lam + game.Eᵀ *ᵥ nu) := by
      have h1 := hkkt.stationarity
      ext p
      have hp := congrFun h1 p
      simp only [Pi.add_apply, Pi.zero_apply] at hp
      simp only [Pi.neg_apply, Pi.add_apply]
      linarith
    rw [hstat, neg_dotProduct, add_dotProduct, transpose_mulVec_dotProduct,
      transpose_mulVec_dotProduct]
    have hE : lam ⬝ᵥ (game.A *ᵥ (y - x)) + nu ⬝ᵥ (game.E *ᵥ (y - x)) =
        lam ⬝ᵥ (game.A *ᵥ y - game.b) - lam ⬝ᵥ (game.A *ᵥ x - game.b) := by
      have hEz : game.E *ᵥ (y - x) = 0 := by
        rw [mulVec_sub, hy.2, hkkt.feasible.2, sub_self]
      rw [hEz, dotProduct_zero, add_zero, mulVec_sub, dotProduct_sub, dotProduct_sub,
        dotProduct_sub]
      ring
    rw [hE, hkkt.comp_slack, sub_zero, neg_nonneg]
    exact Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hkkt.lam_nonneg k) (sub_nonpos.mpr (hy.1 k))

/-- Shared-multiplier GNEs coincide with solutions admitting joint KKT multipliers. -/
theorem hasSharedMultipliersGNE_iff_exists_isJointKKT (game : LinearQuadraticGame ι act κ ρ)
    (x : (Σ i, act i) → ℝ) :
    game.HasSharedMultipliersGNE x ↔ ∃ lam nu, game.IsJointKKT x lam nu := by
  constructor
  · rintro ⟨hfeas, lam, nu, hplayer⟩
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      refine ⟨lam, nu, ?_, hfeas.2, hfeas.1, (hplayer i₀).2.1, (hplayer i₀).2.2.1⟩
      ext ⟨i, a⟩
      have hi := congrFun (hplayer i).2.2.2 a
      simpa [mulVec, dotProduct] using hi
    · refine ⟨0, 0, ?_, hfeas.2, hfeas.1, fun _ ↦ le_rfl, by simp⟩
      ext p; exact (hι ⟨p.1⟩).elim
  · rintro ⟨lam, nu, hkkt⟩
    refine ⟨hkkt.feasible, lam, nu, fun i ↦ ⟨hkkt.feasible, hkkt.lam_nonneg, hkkt.comp_slack, ?_⟩⟩
    ext a
    have ha := congrFun hkkt.stationarity ⟨i, a⟩
    simpa [mulVec, dotProduct] using ha

/-- Variational inequality GNEs coincide with shared-multiplier GNEs. -/
theorem isVariationalInequalityGNE_iff_hasSharedMultipliersGNE
    (game : LinearQuadraticGame ι act κ ρ) (x : (Σ i, act i) → ℝ) :
    game.IsVariationalInequalityGNE x ↔ game.HasSharedMultipliersGNE x :=
  (game.isVariationalInequalityGNE_iff_exists_isJointKKT).trans
    (game.hasSharedMultipliersGNE_iff_exists_isJointKKT x).symm

end JointKKTEquivalences

section PlayerKKTEquivalences

variable [Fintype κ] [Fintype ρ]

/-- Player `i`'s unilateral QP optimality at a feasible profile `x` is equivalent to existence of
KKT multipliers `(lam, nu)` satisfying `HasPlayerKKT i x lam nu` when `diagBlock i` is positive
semidefinite. -/
theorem isQPPrimalOpt_playerSubproblem_iff_exists_hasPlayerKKT [DecidableEq ι]
    (game : LinearQuadraticGame ι act κ ρ) (hsymm : game.IsSymmetricCosts)
    (i : ι) (hpsd : (game.diagBlock i).PosSemidef)
    (x : (Σ j, act j) → ℝ) (hfeas : game.IsFeasible x) :
    (∀ yi : act i → ℝ, game.IsFeasible (blockUpdate x i yi) →
      game.playerCost i x ≤ game.playerCost i (blockUpdate x i yi)) ↔
      ∃ lam nu, game.HasPlayerKKT i x lam nu := by
  let x0 : (Σ j, act j) → ℝ := blockUpdate x i 0
  let Ai : Matrix κ (act i) ℝ := game.A.submatrix id (Sigma.mk i)
  let Ei : Matrix ρ (act i) ℝ := game.E.submatrix id (Sigma.mk i)
  let Asub : Matrix (κ ⊕ ρ ⊕ ρ) (act i) ℝ :=
    Matrix.of fun row a ↦ match row with
      | Sum.inl k => Ai k a
      | Sum.inr (Sum.inl r) => Ei r a
      | Sum.inr (Sum.inr r) => -Ei r a
  let bsub : κ ⊕ ρ ⊕ ρ → ℝ := fun row ↦ match row with
    | Sum.inl k => game.b k - (game.A *ᵥ x0) k
    | Sum.inr (Sum.inl r) => game.f r - (game.E *ᵥ x0) r
    | Sum.inr (Sum.inr r) => -(game.f r - (game.E *ᵥ x0) r)
  let gsub : act i → ℝ := blockVec (game.Q i *ᵥ x0 + game.c i) i
  have hA_update : ∀ yi k, (game.A *ᵥ blockUpdate x i yi) k = (game.A *ᵥ x0) k + (Ai *ᵥ yi) k :=
    fun yi k ↦ by
      rw [blockUpdate_eq_add_blockSingle, mulVec_add, mulVec_blockSingle]
      rfl
  have hE_update : ∀ yi r, (game.E *ᵥ blockUpdate x i yi) r = (game.E *ᵥ x0) r + (Ei *ᵥ yi) r :=
    fun yi r ↦ by
      rw [blockUpdate_eq_add_blockSingle, mulVec_add, mulVec_blockSingle]
      rfl
  have hAsub_mul : ∀ yi row, (Asub *ᵥ yi) row = match row with
      | Sum.inl k => (Ai *ᵥ yi) k
      | Sum.inr (Sum.inl r) => (Ei *ᵥ yi) r
      | Sum.inr (Sum.inr r) => -(Ei *ᵥ yi) r := fun yi row ↦ by
    rcases row with k | (r | r) <;>
      simp [Asub, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  have hfeas_iff : ∀ yi : act i → ℝ,
      game.IsFeasible (blockUpdate x i yi) ↔ Optimization.IsQPFeasible Asub bsub yi := by
    intro yi
    rw [isFeasible_iff, Optimization.isQPFeasible_iff]
    simp only [Sum.forall, hAsub_mul, bsub]
    constructor
    · rintro ⟨hA, hE⟩
      refine ⟨fun k ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
      · have hk := hA k; rw [hA_update yi k] at hk; linarith
      · have hr := congrFun hE r; rw [hE_update yi r] at hr; linarith
      · have hr := congrFun hE r; rw [hE_update yi r] at hr; linarith
    · rintro ⟨hA, hE1, hE2⟩
      refine ⟨fun k ↦ ?_, funext fun r ↦ ?_⟩
      · rw [hA_update yi k]; linarith [hA k]
      · rw [hE_update yi r]; linarith [hE1 r, hE2 r]
  have hx0_self : x0 + blockSingle i (blockVec x i) = x := by
    rw [← blockUpdate_eq_add_blockSingle, blockUpdate_blockVec_self]
  have hgrad_eq : gsub + game.diagBlock i *ᵥ blockVec x i =
      blockVec (game.Q i *ᵥ x + game.c i) i := by
    change blockVec (game.Q i *ᵥ x0 + game.c i) i +
        (game.Q i).submatrix (Sigma.mk i) (Sigma.mk i) *ᵥ blockVec x i =
      blockVec (game.Q i *ᵥ x + game.c i) i
    have hvec : game.Q i *ᵥ x0 + game.c i + game.Q i *ᵥ blockSingle i (blockVec x i) =
        game.Q i *ᵥ x + game.c i := by
      rw [add_right_comm, ← mulVec_add, hx0_self]
    rw [← blockVec_submatrix_mulVec, ← blockVec_add, hvec]
  have hAx_sub : ∀ k, (Asub *ᵥ blockVec x i) (Sum.inl k) - bsub (Sum.inl k) =
      (game.A *ᵥ x) k - game.b k := fun k ↦ by
    have hx_eq := hA_update (blockVec x i) k
    rw [blockUpdate_blockVec_self] at hx_eq
    rw [hAsub_mul, hx_eq]
    dsimp only [bsub]
    ring
  have hEx_sub1 : ∀ r, (Asub *ᵥ blockVec x i) (Sum.inr (Sum.inl r)) - bsub (Sum.inr (Sum.inl r)) =
      (game.E *ᵥ x) r - game.f r := fun r ↦ by
    have hx_eq := hE_update (blockVec x i) r
    rw [blockUpdate_blockVec_self] at hx_eq
    rw [hAsub_mul, hx_eq]
    dsimp only [bsub]
    ring
  have hEx_sub2 : ∀ r, (Asub *ᵥ blockVec x i) (Sum.inr (Sum.inr r)) - bsub (Sum.inr (Sum.inr r)) =
      -((game.E *ᵥ x) r - game.f r) := fun r ↦ by
    have hx_eq := hE_update (blockVec x i) r
    rw [blockUpdate_blockVec_self] at hx_eq
    rw [hAsub_mul, hx_eq]
    dsimp only [bsub]
    ring
  have hT_eq : ∀ (μ : κ ⊕ ρ ⊕ ρ → ℝ),
      Asubᵀ *ᵥ μ =
        blockVec (game.Aᵀ *ᵥ (fun k ↦ μ (Sum.inl k)) +
          game.Eᵀ *ᵥ (fun r ↦ μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r)))) i := by
    intro μ
    rw [blockVec_add, transpose_mulVec_blockVec, transpose_mulVec_blockVec]
    ext a
    simp only [mulVec, dotProduct, transpose_apply, Pi.add_apply, Asub, Matrix.of_apply,
      Fintype.sum_sum_type]
    have hsumE : (∑ r : ρ, Ei r a * μ (Sum.inr (Sum.inl r)) +
        ∑ r : ρ, (-Ei r a) * μ (Sum.inr (Sum.inr r))) =
        ∑ r : ρ, Ei r a * (μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    change ∑ k : κ, Ai k a * μ (Sum.inl k) +
        (∑ r : ρ, Ei r a * μ (Sum.inr (Sum.inl r)) +
          ∑ r : ρ, (-Ei r a) * μ (Sum.inr (Sum.inr r))) =
      ∑ k : κ, Ai k a * μ (Sum.inl k) +
        ∑ r : ρ, Ei r a * (μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r)))
    rw [hsumE]
  have hopt_iff : (∀ yi : act i → ℝ, game.IsFeasible (blockUpdate x i yi) →
      game.playerCost i x ≤ game.playerCost i (blockUpdate x i yi)) ↔
      Optimization.IsQPPrimalOpt (game.diagBlock i) gsub Asub bsub (blockVec x i) := by
    rw [Optimization.isQPPrimalOpt_iff]
    refine ⟨fun h ↦ ⟨(hfeas_iff (blockVec x i)).mp (by simpa using hfeas), fun yi hyi ↦ ?_⟩,
      fun ⟨_, h⟩ yi hyi ↦ ?_⟩
    · have hle := h yi ((hfeas_iff yi).mpr hyi)
      have hc1 := game.playerCost_blockUpdate_eq_qpObj hsymm x i (blockVec x i)
      have hc2 := game.playerCost_blockUpdate_eq_qpObj hsymm x i yi
      rw [blockUpdate_blockVec_self] at hc1
      linarith
    · have hle := h yi ((hfeas_iff yi).mp hyi)
      have hc1 := game.playerCost_blockUpdate_eq_qpObj hsymm x i (blockVec x i)
      have hc2 := game.playerCost_blockUpdate_eq_qpObj hsymm x i yi
      rw [blockUpdate_blockVec_self] at hc1
      linarith
  rw [hopt_iff, Optimization.isQPPrimalOpt_iff_exists_isQPKKT hpsd gsub Asub bsub (blockVec x i)]
  constructor
  · rintro ⟨μ, _, hnonneg, hcomp, hstat⟩
    let lam : κ → ℝ := fun k ↦ μ (Sum.inl k)
    let nu : ρ → ℝ := fun r ↦ μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r))
    refine ⟨lam, nu, hfeas, fun k ↦ hnonneg (Sum.inl k), ?_, ?_⟩
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      simpa [lam, hAx_sub k] using hcomp (Sum.inl k)
    · have hT := hT_eq μ
      rw [hgrad_eq, hT, ← blockVec_add] at hstat
      simpa [lam, nu, add_assoc] using hstat
  · rintro ⟨lam, nu, _, hnonneg, hcomp, hstat⟩
    let μ : κ ⊕ ρ ⊕ ρ → ℝ := fun row ↦ match row with
      | Sum.inl k => lam k
      | Sum.inr (Sum.inl r) => max (nu r) 0
      | Sum.inr (Sum.inr r) => max (-nu r) 0
    have hcomp_coord : ∀ k, lam k * ((game.A *ᵥ x) k - game.b k) = 0 :=
      comp_slack_coord_of_dot hnonneg (fun j ↦ sub_nonpos.mpr (hfeas.1 j)) hcomp
    have hlam_eq : (fun k ↦ μ (Sum.inl k)) = lam := rfl
    have hnu_eq : (fun r ↦ μ (Sum.inr (Sum.inl r)) - μ (Sum.inr (Sum.inr r))) = nu := by
      ext r
      dsimp only [μ]
      rcases le_total 0 (nu r) with h | h <;> simp [h]
    refine ⟨μ, (hfeas_iff (blockVec x i)).mp (by simpa using hfeas), ?_, ?_, ?_⟩
    · rintro (k | (r | r))
      · exact hnonneg k
      · exact le_max_right _ _
      · exact le_max_right _ _
    · rintro (k | (r | r))
      · rw [hAx_sub k]
        exact hcomp_coord k
      · rw [hEx_sub1 r, congrFun hfeas.2 r, sub_self, mul_zero]
      · rw [hEx_sub2 r, congrFun hfeas.2 r, sub_self, neg_zero, mul_zero]
    · have hT := hT_eq μ
      rw [hlam_eq, hnu_eq] at hT
      rw [hgrad_eq, hT, ← blockVec_add]
      simpa [add_assoc] using hstat

variable {game : LinearQuadraticGame ι act κ ρ}

/-- Every joint KKT point is a generalized Nash equilibrium under symmetric costs and positive
semidefinite diagonal Hessian blocks. -/
theorem isJointKKT_implies_isGNE [DecidableEq ι] (hsymm : game.IsSymmetricCosts)
    (hpsd : ∀ i, (game.diagBlock i).PosSemidef) {x : (Σ i, act i) → ℝ} {lam : κ → ℝ}
    {nu : ρ → ℝ} (hkkt : game.IsJointKKT x lam nu) :
    game.IsGNE x := by
  refine ⟨hkkt.feasible, fun i yi hyi ↦ ?_⟩
  refine (game.isQPPrimalOpt_playerSubproblem_iff_exists_hasPlayerKKT hsymm i (hpsd i) x
    hkkt.feasible).mpr ?_ yi hyi
  refine ⟨lam, nu, hkkt.feasible, hkkt.lam_nonneg, hkkt.comp_slack, ?_⟩
  ext a
  have ha := congrFun hkkt.stationarity ⟨i, a⟩
  simpa [mulVec, dotProduct] using ha

/-- Characterization of general GNEs by per-player KKT multipliers `(lam_i, nu_i)`. -/
theorem isGNE_iff_forall_exists_hasPlayerKKT [DecidableEq ι] (hsymm : game.IsSymmetricCosts)
    (hpsd : ∀ i, (game.diagBlock i).PosSemidef) (x : (Σ i, act i) → ℝ) :
    game.IsGNE x ↔
      game.IsFeasible x ∧ ∀ i, ∃ lam nu, game.HasPlayerKKT i x lam nu := by
  refine ⟨fun ⟨hfeas, hopt⟩ ↦ ⟨hfeas, fun i ↦ ?_⟩, fun ⟨hfeas, hkkt⟩ ↦ ⟨hfeas, fun i ↦ ?_⟩⟩
  · exact (game.isQPPrimalOpt_playerSubproblem_iff_exists_hasPlayerKKT hsymm i (hpsd i) x
      hfeas).mp (hopt i)
  · exact (game.isQPPrimalOpt_playerSubproblem_iff_exists_hasPlayerKKT hsymm i (hpsd i) x
      hfeas).mpr (hkkt i)

end PlayerKKTEquivalences

section VariationalToGNE

variable [Finite κ] [Finite ρ] {game : LinearQuadraticGame ι act κ ρ}

/-- Every variational inequality GNE is a generalized Nash equilibrium under symmetric costs and
positive semidefinite diagonal Hessian blocks. -/
theorem isVariationalInequalityGNE_implies_isGNE [DecidableEq ι] (hsymm : game.IsSymmetricCosts)
    (hpsd : ∀ i, (game.diagBlock i).PosSemidef) {x : (Σ i, act i) → ℝ}
    (hvi : game.IsVariationalInequalityGNE x) :
    game.IsGNE x := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ρ
  obtain ⟨lam, nu, hkkt⟩ := game.isVariationalInequalityGNE_iff_exists_isJointKKT.mp hvi
  exact game.isJointKKT_implies_isGNE hsymm hpsd hkkt

/-- Under `IsStrictBlockDiagPosDef`, every variational inequality GNE is a GNE. -/
theorem isVariationalInequalityGNE_implies_isGNE_of_posDef [DecidableEq ι]
    (hsymm : game.IsSymmetricCosts) (hpd : game.IsStrictBlockDiagPosDef)
    {x : (Σ i, act i) → ℝ} (hvi : game.IsVariationalInequalityGNE x) :
    game.IsGNE x :=
  game.isVariationalInequalityGNE_implies_isGNE hsymm (fun i ↦ (hpd i).posSemidef) hvi

end VariationalToGNE

end EquilibriumAndKKT

/-! ### Local Constraint Decoupling -/

section LocalDecoupling

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}

/-- Inequality row `k` is local to player `i` if all columns `j ≠ i` vanish. -/
def IsLocalIneqRow (game : LinearQuadraticGame ι act κ ρ) (i : ι) (k : κ) : Prop :=
  ∀ j ≠ i, ∀ a : act j, game.A k ⟨j, a⟩ = 0

lemma isLocalIneqRow_def (game : LinearQuadraticGame ι act κ ρ) (i : ι) (k : κ) :
    game.IsLocalIneqRow i k = (∀ j ≠ i, ∀ a : act j, game.A k ⟨j, a⟩ = 0) := rfl

/-- Equality row `r` is local to player `i` if all columns `j ≠ i` vanish. -/
def IsLocalEqRow (game : LinearQuadraticGame ι act κ ρ) (i : ι) (r : ρ) : Prop :=
  ∀ j ≠ i, ∀ a : act j, game.E r ⟨j, a⟩ = 0

lemma isLocalEqRow_def (game : LinearQuadraticGame ι act κ ρ) (i : ι) (r : ρ) :
    game.IsLocalEqRow i r = (∀ j ≠ i, ∀ a : act j, game.E r ⟨j, a⟩ = 0) := rfl

/-- Updating the multiplier of a local inequality row for player `i` does not alter any other
player `j ≠ i`'s stationarity term `(Aᵀ *ᵥ lam)_j`. -/
theorem isLocalIneqRow_blockVec_transpose_mulVec_update [Fintype κ] [DecidableEq κ]
    (game : LinearQuadraticGame ι act κ ρ) {i j : ι} {k : κ} (hk : game.IsLocalIneqRow i k)
    (hij : j ≠ i) (lam : κ → ℝ) (t : ℝ) :
    blockVec (game.Aᵀ *ᵥ Function.update lam k t) j = blockVec (game.Aᵀ *ᵥ lam) j := by
  ext a
  simp only [blockVec_apply, mulVec, dotProduct, transpose_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m = k
  · subst hm; simp [hk j hij a]
  · simp [Function.update_of_ne hm]

/-- Updating the multiplier of a local equality row for player `i` does not alter any other
player `j ≠ i`'s stationarity term `(Eᵀ *ᵥ nu)_j`. -/
theorem isLocalEqRow_blockVec_transpose_mulVec_update [Fintype ρ] [DecidableEq ρ]
    (game : LinearQuadraticGame ι act κ ρ) {i j : ι} {r : ρ} (hr : game.IsLocalEqRow i r)
    (hij : j ≠ i) (nu : ρ → ℝ) (t : ℝ) :
    blockVec (game.Eᵀ *ᵥ Function.update nu r t) j = blockVec (game.Eᵀ *ᵥ nu) j := by
  ext a
  simp only [blockVec_apply, mulVec, dotProduct, transpose_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m = r
  · subst hm; simp [hr j hij a]
  · simp [Function.update_of_ne hm]

section FintypeLocal

variable [Fintype ι] [∀ i, Fintype (act i)]

private lemma local_ineq_eval (game : LinearQuadraticGame ι act κ ρ) {i : ι} {k : κ}
    (hk : game.IsLocalIneqRow i k) (x : (Σ j, act j) → ℝ) :
    (game.A *ᵥ x) k = ∑ a : act i, game.A k ⟨i, a⟩ * x ⟨i, a⟩ := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun a _ ↦ ?_) (by simp)
  rw [hk j hji a, zero_mul]

private lemma local_eq_eval (game : LinearQuadraticGame ι act κ ρ) {i : ι} {r : ρ}
    (hr : game.IsLocalEqRow i r) (x : (Σ j, act j) → ℝ) :
    (game.E *ᵥ x) r = ∑ a : act i, game.E r ⟨i, a⟩ * x ⟨i, a⟩ := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun a _ ↦ ?_) (by simp)
  rw [hr j hji a, zero_mul]

/-- Local-constraint decoupling of the feasible set: when every row of `A` and `E` belongs to
a single player via `ineqOwner` and `eqOwner`, `game.feasibleSet` factors as a Cartesian product
`Set.pi Set.univ S`. -/
theorem feasibleSet_eq_pi_of_local (game : LinearQuadraticGame ι act κ ρ)
    (ineqOwner : κ → ι) (eqOwner : ρ → ι)
    (hA : ∀ k, game.IsLocalIneqRow (ineqOwner k) k)
    (hE : ∀ r, game.IsLocalEqRow (eqOwner r) r) :
    let S : ∀ i, Set (act i → ℝ) := fun i ↦ {yi |
      (∀ k, ineqOwner k = i → (∑ a : act i, game.A k ⟨i, a⟩ * yi a) ≤ game.b k) ∧
      (∀ r, eqOwner r = i → (∑ a : act i, game.E r ⟨i, a⟩ * yi a) = game.f r)}
    ∀ x, game.IsFeasible x ↔ ∀ i, blockVec x i ∈ S i := by
  intro S x
  constructor
  · rintro ⟨hAx, hEx⟩ i
    refine ⟨fun k hk ↦ ?_, fun r hr ↦ ?_⟩
    · subst hk; simpa [local_ineq_eval game (hA k) x] using hAx k
    · subst hr; simpa [local_eq_eval game (hE r) x] using congrFun hEx r
  · intro hmem
    refine ⟨fun k ↦ ?_, funext fun r ↦ ?_⟩
    · rw [local_ineq_eval game (hA k) x]; exact (hmem (ineqOwner k)).1 k rfl
    · rw [local_eq_eval game (hE r) x]; exact (hmem (eqOwner r)).2 r rfl

/-- When all constraints are local to individual players, GNEs and variational GNEs coincide
(under symmetric costs and positive semidefinite diagonal blocks). -/
theorem isGNE_iff_isVariationalInequalityGNE_of_local [DecidableEq ι] [Finite κ] [Finite ρ]
    (game : LinearQuadraticGame ι act κ ρ) (hsymm : game.IsSymmetricCosts)
    (hpsd : ∀ i, (game.diagBlock i).PosSemidef) (ineqOwner : κ → ι) (eqOwner : ρ → ι)
    (hA : ∀ k, game.IsLocalIneqRow (ineqOwner k) k)
    (hE : ∀ r, game.IsLocalEqRow (eqOwner r) r) (x : (Σ i, act i) → ℝ) :
    game.IsGNE x ↔ game.IsVariationalInequalityGNE x := by
  have hprod := game.feasibleSet_eq_pi_of_local ineqOwner eqOwner hA hE
  refine ⟨fun ⟨hfeas, hopt⟩ ↦ game.isVariationalInequalityGNE_iff.mpr ⟨hfeas, fun y hy ↦ ?_⟩,
    game.isVariationalInequalityGNE_implies_isGNE hsymm hpsd⟩
  have hblock : ∀ i, 0 ≤ blockVec (game.pseudogradient x) i ⬝ᵥ (blockVec y i - blockVec x i) := by
    intro i
    let d : act i → ℝ := blockVec y i - blockVec x i
    have hfeas_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        game.IsFeasible (blockUpdate x i (blockVec x i + t • d)) := by
      intro t ht
      rw [hprod]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [blockVec_blockUpdate_self]
        have hxmem := (hprod x).mp hfeas j
        have hymem := (hprod y).mp hy j
        refine ⟨fun k hk ↦ ?_, fun r hr ↦ ?_⟩
        · have hexp : (∑ a : act j, game.A k ⟨j, a⟩ * (blockVec x j + t • d) a) =
              (1 - t) * (∑ a : act j, game.A k ⟨j, a⟩ * blockVec x j a) +
                t * (∑ a : act j, game.A k ⟨j, a⟩ * blockVec y j a) := by
            simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          rw [hexp]
          nlinarith [ht.1, ht.2, hxmem.1 k hk, hymem.1 k hk]
        · have hexp : (∑ a : act j, game.E r ⟨j, a⟩ * (blockVec x j + t • d) a) =
              (1 - t) * (∑ a : act j, game.E r ⟨j, a⟩ * blockVec x j a) +
                t * (∑ a : act j, game.E r ⟨j, a⟩ * blockVec y j a) := by
            simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          rw [hexp, hxmem.2 r hr, hymem.2 r hr]; ring
      · rw [blockVec_blockUpdate_of_ne _ hji]
        exact (hprod x).mp hfeas j
    by_contra hlt
    push Not at hlt
    set q := d ⬝ᵥ (game.diagBlock i *ᵥ d)
    have hq_nn : 0 ≤ q := by simpa [q] using (hpsd i).dotProduct_mulVec_nonneg d
    set L := blockVec (game.pseudogradient x) i ⬝ᵥ d
    set t : ℝ := min (1 : ℝ) ((-L) / (q + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith))
    have hmem := hfeas_seg t ⟨ht_pos.le, min_le_left _ _⟩
    have hle := hopt i (blockVec x i + t • d) hmem
    have hinc := game.playerCost_blockUpdate_sub hsymm x i (blockVec x i + t • d)
    have hsub_eq : blockVec x i + t • d - blockVec x i = t • d := add_sub_cancel_left _ _
    rw [hsub_eq, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul] at hinc
    simp only [smul_eq_mul] at hinc
    have ht_bound : t * (q + 1) ≤ -L := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hneg : t * L + (1 / 2 : ℝ) * (t * (t * q)) < 0 := by
      have h1 : t * q ≤ t * (q + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have h2 : t * (1 / 2 : ℝ) * q ≤ (1 / 2 : ℝ) * (-L) := by nlinarith
      nlinarith
    have hle' : 0 ≤ t * L + (1 / 2 : ℝ) * (t * (t * q)) := by
      have h0 : 0 ≤ game.playerCost i (blockUpdate x i (blockVec x i + t • d)) -
          game.playerCost i x := sub_nonneg.mpr hle
      simpa [L, q, mul_left_comm, mul_assoc] using hinc.symm.trans_ge h0
    linarith
  have hsum : (game.G *ᵥ x + game.g) ⬝ᵥ (y - x) =
      ∑ i : ι, blockVec (game.pseudogradient x) i ⬝ᵥ (blockVec y i - blockVec x i) := by
    rw [dotProduct_block_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦ hblock i

/-- Equivalence between `IsGNE` and `GameTheory.IsCostNashEquilibriumOn` when all constraints
are local to individual players. -/
theorem isGNE_iff_isCostNashEquilibriumOn_of_local [DecidableEq ι]
    (game : LinearQuadraticGame ι act κ ρ) (ineqOwner : κ → ι) (eqOwner : ρ → ι)
    (hA : ∀ k, game.IsLocalIneqRow (ineqOwner k) k)
    (hE : ∀ r, game.IsLocalEqRow (eqOwner r) r) (x : (Σ i, act i) → ℝ) :
    let S : ∀ i, Set (act i → ℝ) := fun i ↦ {yi |
      (∀ k, ineqOwner k = i → (∑ a : act i, game.A k ⟨i, a⟩ * yi a) ≤ game.b k) ∧
      (∀ r, eqOwner r = i → (∑ a : act i, game.E r ⟨i, a⟩ * yi a) = game.f r)}
    game.IsGNE x ↔
      GameTheory.IsCostNashEquilibriumOn S (fun i y ↦ game.playerCost i (blockUncurry y))
        (blockVec x) := by
  intro S
  have hprod := game.feasibleSet_eq_pi_of_local ineqOwner eqOwner hA hE
  rw [isGNE_iff, GameTheory.isCostNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(hprod x).mp hfeas, fun i yi hyi ↦ ?_⟩
    have hy_feas : game.IsFeasible (blockUpdate x i yi) := by
      rw [hprod]
      intro j
      by_cases hji : j = i
      · subst hji; simpa only [blockVec_blockUpdate_self] using hyi
      · simpa only [blockVec_blockUpdate_of_ne _ hji] using (hprod x).mp hfeas j
    simpa only [blockUncurry_blockVec, blockUncurry_function_update] using hopt i yi hy_feas
  · rintro ⟨hmem, hopt⟩
    refine ⟨(hprod x).mpr hmem, fun i yi hy_feas ↦ ?_⟩
    have hyi : yi ∈ S i := by
      simpa only [blockVec_blockUpdate_self] using (hprod (blockUpdate x i yi)).mp hy_feas i
    simpa only [blockUncurry_blockVec, blockUncurry_function_update] using hopt i yi hyi

end FintypeLocal

end LocalDecoupling

end LinearQuadraticGame

/-! ### Concrete Non-Degenerate Intended-Domain Instantiation -/

section ConcreteExample

/-- Concrete `2`-player coupled non-symmetric strongly monotone LQ-GNEP with `2` inequalities and
`1` shared equality constraint:
`Q¹ = [[2, 1], [1, 2]]`, `c¹ = 0`, `Q² = [[2, 0], [0, 2]]`, `c² = [0, -2]`,
`x₁ ≤ 1`, `x₂ ≤ 3 / 2`, `x₁ + x₂ = 2`. -/
noncomputable def twoPlayerCoupledExample :
    LinearQuadraticGame (Fin 2) (fun _ ↦ Fin 1) (Fin 2) (Fin 1) where
  Q i := match i with
    | 0 => Matrix.of fun p q ↦ if p.1 = q.1 then 2 else 1
    | 1 => Matrix.of fun p q ↦ if p.1 = q.1 then 2 else 0
  c i := match i with
    | 0 => fun _ ↦ 0
    | 1 => fun p ↦ if p.1 = 1 then -2 else 0
  A := Matrix.of fun k p ↦ if (k : ℕ) = (p.1 : ℕ) then 1 else 0
  b := ![1, 3 / 2]
  E := Matrix.of fun _ _ ↦ 1
  f := ![2]

lemma twoPlayerCoupledExample_def :
    twoPlayerCoupledExample =
      { Q := fun i ↦ match i with
          | 0 => Matrix.of fun p q ↦ if p.1 = q.1 then 2 else 1
          | 1 => Matrix.of fun p q ↦ if p.1 = q.1 then 2 else 0
        c := fun i ↦ match i with
          | 0 => fun _ ↦ 0
          | 1 => fun p ↦ if p.1 = 1 then -2 else 0
        A := Matrix.of fun k p ↦ if (k : ℕ) = (p.1 : ℕ) then 1 else 0
        b := ![1, 3 / 2]
        E := Matrix.of fun _ _ ↦ 1
        f := ![2] } := rfl

private lemma sigmaFin2Fin1_eq_or (p : Σ _ : Fin 2, Fin 1) :
    p = ⟨0, 0⟩ ∨ p = ⟨1, 0⟩ := by
  rcases p with ⟨i, a⟩
  fin_cases i <;> fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Joint non-vacuity check: `twoPlayerCoupledExample` satisfies symmetric costs, strict
block-diagonal positive definiteness, strong monotonicity of `G_s`, nonempty feasibility, and full
row rank of `E`. -/
theorem twoPlayerCoupledExample_satisfies_assumptions :
    twoPlayerCoupledExample.IsSymmetricCosts ∧
      twoPlayerCoupledExample.IsStrictBlockDiagPosDef ∧
      twoPlayerCoupledExample.symPartG.PosDef ∧
      twoPlayerCoupledExample.feasibleSet.Nonempty ∧
      twoPlayerCoupledExample.E.rank = Fintype.card (Fin 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · ext p q
    fin_cases i <;> rcases sigmaFin2Fin1_eq_or p with rfl | rfl <;>
      rcases sigmaFin2Fin1_eq_or q with rfl | rfl <;>
      simp [twoPlayerCoupledExample]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext a b; fin_cases a; fin_cases b
      fin_cases i <;> simp [LinearQuadraticGame.diagBlock_def, twoPlayerCoupledExample]
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun a ↦ by fin_cases a; exact h)
      fin_cases i <;>
        · simp only [LinearQuadraticGame.diagBlock_def, twoPlayerCoupledExample, dotProduct, mulVec,
            star_trivial, Fin.sum_univ_one, submatrix_apply, Matrix.of_apply, ↓reduceIte]
          nlinarith [sq_pos_of_ne_zero hv0]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_symPartMatrix twoPlayerCoupledExample.G) fun x hx ↦ ?_
    simp only [star_trivial]
    rw [LinearQuadraticGame.symPartG_def, dotProduct_symPartMatrix_mulVec]
    have hne : x ⟨0, 0⟩ ≠ 0 ∨ x ⟨1, 0⟩ ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun p ↦ by rcases sigmaFin2Fin1_eq_or p with rfl | rfl <;> simp [h.1, h.2])
    have hquad : x ⬝ᵥ (twoPlayerCoupledExample.G *ᵥ x) =
        2 * (x ⟨0, 0⟩) ^ 2 + x ⟨0, 0⟩ * x ⟨1, 0⟩ + 2 * (x ⟨1, 0⟩) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
        LinearQuadraticGame.G_apply, twoPlayerCoupledExample, Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    have hsplit : 2 * (x ⟨0, 0⟩) ^ 2 + x ⟨0, 0⟩ * x ⟨1, 0⟩ + 2 * (x ⟨1, 0⟩) ^ 2 =
        (x ⟨0, 0⟩ + (1 / 2 : ℝ) * x ⟨1, 0⟩) ^ 2 + (x ⟨0, 0⟩) ^ 2 +
          (7 / 4 : ℝ) * (x ⟨1, 0⟩) ^ 2 := by ring
    rw [hsplit]
    rcases hne with h0 | h1
    · have : 0 < (x ⟨0, 0⟩) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x ⟨0, 0⟩ + (1 / 2 : ℝ) * x ⟨1, 0⟩), sq_nonneg (x ⟨1, 0⟩)]
    · have : 0 < (x ⟨1, 0⟩) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x ⟨0, 0⟩ + (1 / 2 : ℝ) * x ⟨1, 0⟩), sq_nonneg (x ⟨0, 0⟩)]
  · refine ⟨fun _ ↦ 1, fun k ↦ ?_, ?_⟩
    · fin_cases k <;>
        · simp only [twoPlayerCoupledExample, mulVec, dotProduct, Matrix.of_apply,
            Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
          norm_num
    · ext r; fin_cases r
      simp only [twoPlayerCoupledExample, mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
  · have hE1 : (twoPlayerCoupledExample.E.submatrix id (fun _ : Fin 1 ↦ (⟨0, 0⟩ :
        Σ _ : Fin 2, Fin 1))).det ≠ 0 := by
      simp [twoPlayerCoupledExample]
    have hge : 1 ≤ twoPlayerCoupledExample.E.rank := by
      have h := Matrix.rank_submatrix_le twoPlayerCoupledExample.E (id : Fin 1 → Fin 1)
        (fun _ : Fin 1 ↦ (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1))
      rw [Matrix.rank_of_det_ne_zero hE1, Fintype.card_fin] at h
      exact h
    have hle : twoPlayerCoupledExample.E.rank ≤ 1 := by
      simpa using twoPlayerCoupledExample.E.rank_le_card_height
    simpa using le_antisymm hle hge

/-- Explicit joint KKT, v-GNE, and GNE solution `(1 / 2, 3 / 2)` for `twoPlayerCoupledExample`
with multipliers `lam = ![0, 3 / 2]` and `nu = ![-5 / 2]`. -/
theorem twoPlayerCoupledExample_unique_vgne :
    let xStar : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 1 / 2 else 3 / 2
    let lamStar : Fin 2 → ℝ := ![0, 3 / 2]
    let nuStar : Fin 1 → ℝ := ![-5 / 2]
    twoPlayerCoupledExample.IsJointKKT xStar lamStar nuStar ∧
      twoPlayerCoupledExample.IsVariationalInequalityGNE xStar ∧
      twoPlayerCoupledExample.IsGNE xStar := by
  intro xStar lamStar nuStar
  have hkkt : twoPlayerCoupledExample.IsJointKKT xStar lamStar nuStar := by
    refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · ext p
      rcases sigmaFin2Fin1_eq_or p with rfl | rfl <;>
        · simp [xStar, lamStar, nuStar, twoPlayerCoupledExample, mulVec, dotProduct,
            Fintype.sum_sigma, Matrix.vecHead, Matrix.vecTail]; norm_num
    · ext r; fin_cases r
      simp only [xStar, twoPlayerCoupledExample, mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
    · fin_cases k <;>
        · simp only [xStar, twoPlayerCoupledExample, mulVec, dotProduct, Matrix.of_apply,
            Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
          norm_num
    · fin_cases k <;> simp [lamStar]; norm_num
    · have hAx1 : (twoPlayerCoupledExample.A *ᵥ xStar) 1 = 3 / 2 := by
        simp only [twoPlayerCoupledExample, mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [xStar]
      have hterm1 : (twoPlayerCoupledExample.A *ᵥ xStar - twoPlayerCoupledExample.b) 1 = 0 := by
        rw [Pi.sub_apply, hAx1]
        simp [twoPlayerCoupledExample]
      rw [dotProduct, Fin.sum_univ_two]
      simp [lamStar, hterm1]
  have hvi : twoPlayerCoupledExample.IsVariationalInequalityGNE xStar :=
    twoPlayerCoupledExample.isVariationalInequalityGNE_iff_exists_isJointKKT.mpr
      ⟨lamStar, nuStar, hkkt⟩
  have hass := twoPlayerCoupledExample_satisfies_assumptions
  exact ⟨hkkt, hvi, twoPlayerCoupledExample.isJointKKT_implies_isGNE hass.1
    (fun i ↦ (hass.2.1 i).posSemidef) hkkt⟩

end ConcreteExample

end Papers.arxiv_2605_16002
