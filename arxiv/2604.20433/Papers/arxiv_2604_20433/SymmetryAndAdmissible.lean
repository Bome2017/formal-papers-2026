module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20433.NormalMDP

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# MDP Symmetries and the Admissible Set of Reward Transformations

Formalization of the MDP symmetry theory (Sections 3 and 4.1) and Section 4.2
(`subsec:section_1B`) of Baroncini, Gharesifard, and Notarstefano (`arXiv:2604.20433`):

1. Group-invariant MDPs (`IsGroupInvariantMDP`, Definition `def:group_invariant_mdp`),
   matrix permutation form (`permActionMatrix`), `lem:reward_transform_group_invariant_mdp`,
   `prop:g_invariance`, and the concrete 3-state / 6-action cyclic corridor `S_2`-invariant
   MDP and its 2-state / 3-action reduced quotient MDP.
2. Nonpositivity shift (`wlog_reward_nonpositivity`), action half-spaces and hyperplanes
   (`actionHalfSpace`, `actionHyperplane`), `rem:geometric_actions`, and `nonposTransformSet`.
3. Value-contraction ball `valueContractionBall` ($\mathcal{B}_*(r)$), overestimates
   `overestimateSet` ($\mathcal{C}^*(r)$), the admissible set `admissibleSet`
   ($\mathcal{A}_{\gamma f}(r)$), `prop:properties_feasible_set` (nonempty, compact, convex),
   `prop:feas_set_as_overestimates`, and `prop:alternative_definition_feasible_set`.

## Source correspondence

- `main_on_rb_methods.tex`, Sections 3, 4.1, and 4.2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Set

namespace Papers.arxiv_2604_20433

section GroupInvariantMDP

/-- An MDP `(proj, f, r)` equipped with left actions of a group `G` on `X` and `U` is
`G`-invariant iff `proj` is `G`-equivariant and both `r` and `f` are `G`-invariant. -/
structure IsGroupInvariantMDP (G : Type*) [Group G] {X U : Type*} [MulAction G X] [MulAction G U]
    (proj : U → X) (f : U → PMF X) (r : U → ℝ) : Prop where
  /-- Reward invariance: `r(g • u) = r(u)`. -/
  reward_inv : ∀ (g : G) (u : U), r (g • u) = r u
  /-- Transition invariance: `f(g • u)(g • z) = f(u)(z)`. -/
  trans_inv : ∀ (g : G) (z : X) (u : U), f (g • u) (g • z) = f u z
  /-- Bundle projection equivariance: `proj (g • u) = g • proj u`. -/
  proj_equivariant : ∀ (g : G) (u : U), proj (g • u) = g • proj u

/-- Permutation matrix `A_g ∈ ℝ^{α × α}` representing a group element `g : G` acting on `α`,
with `(A_g)_{i, j} = 1` if `g • i = j` else `0`. -/
def permActionMatrix (G α : Type*) [Group G] [MulAction G α] (g : G) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ by classical exact if g • i = j then 1 else 0

@[simp]
lemma permActionMatrix_apply (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] (g : G)
    (i j : α) :
    permActionMatrix G α g i j = if g • i = j then 1 else 0 := by
  classical
  simp [permActionMatrix]

lemma permActionMatrix_mulVec (G α : Type*) [Fintype α] [Group G] [MulAction G α] (g : G)
    (v : α → ℝ) (i : α) :
    (permActionMatrix G α g *ᵥ v) i = v (g • i) := by
  classical
  simp [Matrix.mulVec, dotProduct, permActionMatrix_apply]

lemma permActionMatrix_mulVec_fun (G α : Type*) [Fintype α] [Group G] [MulAction G α] (g : G)
    (v : α → ℝ) :
    permActionMatrix G α g *ᵥ v = fun i ↦ v (g • i) :=
  funext (permActionMatrix_mulVec G α g v)

lemma permActionMatrix_mul_transpose (G α : Type*) [Fintype α] [DecidableEq α] [Group G]
    [MulAction G α] (g : G) :
    permActionMatrix G α g * (permActionMatrix G α g)ᵀ = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, permActionMatrix_apply]
  rw [Finset.sum_eq_single (g • i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : g • j ≠ g • i := fun h ↦ hij (MulAction.injective g h.symm)
      simp [hij, hne]
  · intro k _ hk
    simp [hk.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (g • i)) hmem

theorem IsGroupInvariantMDP.permActionMatrix_mulVec_reward {G X U : Type*} [Fintype U] [Group G]
    [MulAction G X] [MulAction G U] {proj : U → X} {f : U → PMF X} {r : U → ℝ}
    (hinv : IsGroupInvariantMDP G proj f r) (g : G) :
    permActionMatrix G U g *ᵥ r = r := by
  ext u
  rw [permActionMatrix_mulVec, hinv.reward_inv]

theorem IsGroupInvariantMDP.permActionMatrix_mul_transMatrix_mul_transpose {G X U : Type*}
    [Fintype X] [Fintype U] [Group G] [MulAction G X] [MulAction G U] {proj : U → X}
    {f : U → PMF X} {r : U → ℝ} (hinv : IsGroupInvariantMDP G proj f r) (g : G) :
    permActionMatrix G U g * transMatrix f * (permActionMatrix G X g)ᵀ = transMatrix f := by
  classical
  ext u z
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (g • u)]
  · simp only [permActionMatrix_apply, ↓reduceIte, one_mul, Matrix.mul_apply,
      Matrix.transpose_apply, transMatrix_apply]
    rw [Finset.sum_eq_single (g • z)]
    · simp [hinv.trans_inv]
    · intro k _ hk
      simp [hk.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (g • z)) hmem
  · intro u' _ hu'
    simp [permActionMatrix_apply, hu'.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (g • u)) hmem

/-- Lemma `lem:reward_transform_group_invariant_mdp`: for a `G`-invariant MDP,
`ℓ_δ(r)(g • u) = ℓ_{δ ∘ g}(r)(u)`. -/
theorem rewardTransform_group_invariant_mdp {G X U : Type*} [Fintype X] [Group G]
    [MulAction G X] [MulAction G U] {proj : U → X} {f : U → PMF X} {r : U → ℝ}
    (hinv : IsGroupInvariantMDP G proj f r) (γ : ℝ) (δ : X → ℝ) (g : G) (u : U) :
    rewardTransform proj f γ δ r (g • u) =
      rewardTransform proj f γ (fun x ↦ δ (g • x)) r u := by
  rw [rewardTransform_apply, rewardTransform_apply, hinv.reward_inv g u,
    hinv.proj_equivariant g u]
  have hsum : ∑ y : X, (f (g • u) y).toReal * δ y =
      ∑ z : X, (f u z).toReal * δ (g • z) := by
    symm
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun z ↦ ?_
    change (f u z).toReal * δ (g • z) = (f (g • u) (g • z)).toReal * δ (g • z)
    rw [hinv.trans_inv g z u]
  rw [hsum]

theorem rewardTransform_group_invariant_mdp_vec {G X U : Type*} [Fintype X] [Fintype U]
    [Group G] [MulAction G X] [MulAction G U] {proj : U → X} {f : U → PMF X}
    {r : U → ℝ} (hinv : IsGroupInvariantMDP G proj f r) (γ : ℝ) (δ : X → ℝ) (g : G) :
    permActionMatrix G U g *ᵥ rewardTransform proj f γ δ r =
      rewardTransform proj f γ (permActionMatrix G X g *ᵥ δ) r := by
  ext u
  rw [permActionMatrix_mulVec, permActionMatrix_mulVec_fun]
  exact rewardTransform_group_invariant_mdp hinv γ δ g u

/-- Proposition `prop:g_invariance`: for a `G`-invariant MDP, `ℓ_δ(r)` preserves `G`-invariance
iff `δ` is `G`-invariant (`∀ g x, δ (g • x) = δ x`). -/
theorem g_invariance_iff {G X U : Type*} [Fintype X] [Finite U] [Group G]
    [MulAction G X] [MulAction G U] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ)
    (hinv : IsGroupInvariantMDP G proj f r) (δ : X → ℝ) :
    IsGroupInvariantMDP G proj f (rewardTransform proj f γ δ r) ↔
      ∀ (g : G) (x : X), δ (g • x) = δ x := by
  have : Fintype U := Fintype.ofFinite U
  constructor
  · intro hnew g
    have heq : rewardTransform proj f γ (fun x ↦ δ (g • x)) r =
        rewardTransform proj f γ δ r := by
      ext u
      rw [← rewardTransform_group_invariant_mdp hinv γ δ g u, hnew.reward_inv g u]
    exact funext_iff.mp (rewardTransform_injective_param proj f hγ₀ hγ₁ r heq)
  · intro hδ
    refine ⟨fun g u ↦ ?_, hinv.trans_inv, hinv.proj_equivariant⟩
    rw [rewardTransform_group_invariant_mdp hinv γ δ g u]
    have hfun : (fun x ↦ δ (g • x)) = δ := funext (hδ g)
    rw [hfun]

end GroupInvariantMDP

section CyclicCorridorExample

/-- State projection for the 3-state, 6-action cyclic corridor example (`Fin 3 × Bool → Fin 3`). -/
def cyclicCorridorProj : Fin 3 × Bool → Fin 3 := Prod.fst

/-- Transition dynamics for the cyclic corridor: `false` moves left (`i - 1 mod 3`) and `true`
moves right (`i + 1 mod 3`). -/
def cyclicCorridorTrans : Fin 3 × Bool → PMF (Fin 3)
  | (i, false) => PMF.pure (i - 1)
  | (i, true) => PMF.pure (i + 1)

/-- Reward function for the cyclic corridor rewarding transitions into state `1` (`x₂`). -/
def cyclicCorridorReward : Fin 3 × Bool → ℝ
  | (0, false) => -1
  | (0, true) => 0
  | (1, false) => -1
  | (1, true) => -1
  | (2, false) => 0
  | (2, true) => -1

private lemma perm_fin2_cases (g : Equiv.Perm (Fin 2)) :
    (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0) := by
  have h0 : g 0 = 0 ∨ g 0 = 1 := by omega
  have h1 : g 1 = 0 ∨ g 1 = 1 := by omega
  have hne : g 0 ≠ g 1 := g.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

/-- `S_2 ≃ Equiv.Perm (Fin 2)` action swapping `0 ↔ 2` and fixing `1` on `Fin 3`. -/
scoped instance instCyclicStateMulAction : MulAction (Equiv.Perm (Fin 2)) (Fin 3) where
  smul g i := if g 0 = 0 then i else (2 : Fin 3) - i
  one_smul i := by
    change (if (1 : Equiv.Perm (Fin 2)) 0 = 0 then i else (2 : Fin 3) - i) = i
    simp
  mul_smul g h i := by
    change (if (g * h) 0 = 0 then i else (2 : Fin 3) - i) =
      if g 0 = 0 then (if h 0 = 0 then i else (2 : Fin 3) - i)
      else (2 : Fin 3) - (if h 0 = 0 then i else (2 : Fin 3) - i)
    rcases perm_fin2_cases g with ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩ <;>
      rcases perm_fin2_cases h with ⟨hh0, hh1⟩ | ⟨hh0, hh1⟩ <;>
      fin_cases i <;>
      simp [Equiv.Perm.mul_apply, hg0, hg1, hh0]

/-- Simultaneous `S_2` action on `Fin 3 × Bool`: swaps `false ↔ true` in each fiber and swaps
fibers `0 ↔ 2`. -/
scoped instance instCyclicActMulAction : MulAction (Equiv.Perm (Fin 2)) (Fin 3 × Bool) where
  smul g u := (g • u.1, if g 0 = 0 then u.2 else !u.2)
  one_smul u := by
    apply Prod.ext
    · exact one_smul _ u.1
    · change (if (1 : Equiv.Perm (Fin 2)) 0 = 0 then u.2 else !u.2) = u.2
      simp
  mul_smul g h u := by
    apply Prod.ext
    · exact mul_smul g h u.1
    · change (if (g * h) 0 = 0 then u.2 else !u.2) =
        if g 0 = 0 then (if h 0 = 0 then u.2 else !u.2)
        else !(if h 0 = 0 then u.2 else !u.2)
      rcases perm_fin2_cases g with ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩ <;>
        rcases perm_fin2_cases h with ⟨hh0, hh1⟩ | ⟨hh0, hh1⟩ <;>
        simp [Equiv.Perm.mul_apply, hg0, hg1, hh0]

theorem cyclicCorridor_isGroupInvariant :
    IsGroupInvariantMDP (Equiv.Perm (Fin 2)) cyclicCorridorProj cyclicCorridorTrans
      cyclicCorridorReward := by
  refine ⟨?_, ?_, ?_⟩
  · intro g u
    rcases u with ⟨i, b⟩
    change cyclicCorridorReward (if g 0 = 0 then i else 2 - i,
      if g 0 = 0 then b else !b) = cyclicCorridorReward (i, b)
    rcases perm_fin2_cases g with ⟨hg0, _⟩ | ⟨hg0, _⟩ <;>
      fin_cases i <;> cases b <;> simp [cyclicCorridorReward, hg0]
  · intro g z u
    rcases u with ⟨i, b⟩
    change cyclicCorridorTrans (if g 0 = 0 then i else 2 - i, if g 0 = 0 then b else !b)
      (if g 0 = 0 then z else 2 - z) = cyclicCorridorTrans (i, b) z
    have hneg : (-1 : Fin 3) = 2 := rfl
    rcases perm_fin2_cases g with ⟨hg0, _⟩ | ⟨hg0, _⟩ <;>
      fin_cases i <;> cases b <;> fin_cases z <;>
      simp [cyclicCorridorTrans, hg0, hneg]
  · intro g u
    rfl

/-- Reduced 2-state space `{[x₁], x₂}` represented by `Fin 2`. -/
def cyclicReducedProj : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Reduced transition probabilities on the 2-state quotient MDP. -/
def cyclicReducedTrans : Fin 3 → PMF (Fin 2)
  | 0 => PMF.pure 0
  | 1 => PMF.pure 1
  | 2 => PMF.pure 0

/-- Reduced rewards on the 2-state quotient MDP. -/
def cyclicReducedReward : Fin 3 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => -1

/-- Quotient map sending cyclic corridor states `{x₁, x₂, x₃}` to reduced states `{[x₁], x₂}`. -/
def cyclicStateQuot : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- Quotient map sending cyclic corridor actions to reduced action orbits `{[u_l^1], [u_r^1],
[u_l^2]}`. -/
def cyclicActQuot : Fin 3 × Bool → Fin 3
  | (0, false) => 0
  | (0, true) => 1
  | (1, _) => 2
  | (2, false) => 1
  | (2, true) => 0

theorem cyclicCorridor_quotient_compatibility (u : Fin 3 × Bool) (z' : Fin 2) :
    cyclicReducedProj (cyclicActQuot u) = cyclicStateQuot (cyclicCorridorProj u) ∧
      cyclicReducedReward (cyclicActQuot u) = cyclicCorridorReward u ∧
      (∑ z ∈ Finset.univ.filter (fun z ↦ cyclicStateQuot z = z'),
        (cyclicCorridorTrans u z).toReal) = (cyclicReducedTrans (cyclicActQuot u) z').toReal := by
  have hneg : (-1 : Fin 3) = 2 := rfl
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> fin_cases z' <;>
    refine ⟨by simp [cyclicReducedProj, cyclicActQuot, cyclicStateQuot, cyclicCorridorProj],
      by simp [cyclicReducedReward, cyclicActQuot, cyclicCorridorReward], ?_⟩ <;>
    · rw [Finset.sum_filter, Fin.sum_univ_three]
      simp [cyclicActQuot, cyclicStateQuot, cyclicCorridorTrans, cyclicReducedTrans, hneg]

end CyclicCorridorExample

section AdmissibleSetBasic

variable {X U : Type*} [Fintype X]

/-- Proposition `lem:wlog_reward_nonpositivity`: subtracting `max_a r(a)` via
`δ = (max_a r(a) / (1 - γ)) • 1` yields an affine-equivalent nonpositive reward function. -/
theorem wlog_reward_nonpositivity [Fintype U] [Nonempty U] (proj : U → X) (f : U → PMF X) {γ : ℝ}
    (hγ₁ : γ < 1) (r : U → ℝ) :
    let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let δ : X → ℝ := fun _ ↦ rmax / (1 - γ)
    (∀ u : U, rewardTransform proj f γ δ r u = r u - rmax) ∧
      (∀ u : U, rewardTransform proj f γ δ r u ≤ 0) ∧
      AffineEquiv proj f γ r (rewardTransform proj f γ δ r) := by
  intro rmax δ
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have heq : ∀ u : U, rewardTransform proj f γ δ r u = r u - rmax := fun u ↦ by
    rw [rewardTransform_apply]
    have hsum : ∑ y : X, (f u y).toReal = 1 := by
      simpa [transMatrix_apply] using transMatrix_row_sum f u
    dsimp only [δ]
    rw [← Finset.sum_mul, hsum, one_mul]
    have hring : r u + γ * (rmax / (1 - γ)) - rmax / (1 - γ) =
        r u - rmax * ((1 - γ) / (1 - γ)) := by ring
    rw [hring, div_self h1γ, mul_one]
  refine ⟨heq, fun u ↦ ?_, (affineEquiv_def proj f γ r _).mpr ⟨δ, rfl⟩⟩
  rw [heq u]
  exact sub_nonpos.mpr (Finset.le_sup' r (Finset.mem_univ u))

/-- Closed half-space `𝒞_u(r) = {δ : X → ℝ | ℓ_δ(r)(u) ≤ 0}` enforcing nonpositivity at `u`. -/
def actionHalfSpace (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (u : U) : Set (X → ℝ) :=
  {δ : X → ℝ | rewardTransform proj f γ δ r u ≤ 0}

@[simp]
lemma mem_actionHalfSpace_iff (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (u : U)
    (δ : X → ℝ) :
    δ ∈ actionHalfSpace proj f γ r u ↔ rewardTransform proj f γ δ r u ≤ 0 := Iff.rfl

/-- Boundary hyperplane `∂𝒞_u(r) = {δ : X → ℝ | ℓ_δ(r)(u) = 0}` corresponding to action `u`. -/
def actionHyperplane (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (u : U) : Set (X → ℝ) :=
  {δ : X → ℝ | rewardTransform proj f γ δ r u = 0}

@[simp]
lemma mem_actionHyperplane_iff (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (u : U)
    (δ : X → ℝ) :
    δ ∈ actionHyperplane proj f γ r u ↔ rewardTransform proj f γ δ r u = 0 := Iff.rfl

/-- Remark `rem:geometric_actions`: the policy value `v_{π, r}` is the unique intersection
point of the action hyperplanes `∂𝒞_{π x}(r)`. -/
theorem iInter_actionHyperplane_eq_singleton_policyValue (proj : U → X) (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) :
    (⋂ x : X, actionHyperplane proj f γ r (π x)) = {policyValue proj f hγ₀ hγ₁ r π} := by
  ext δ
  simp only [mem_iInter, mem_actionHyperplane_iff, mem_singleton_iff]
  constructor
  · intro h
    refine policyValue_unique proj f hγ₀ hγ₁ r π ?_
    ext x
    have hx := h x
    rw [rewardTransform_apply, π.proj_coe] at hx
    rw [policyBellmanOp_apply, bellmanActionVal_def]
    linarith
  · rintro rfl x
    rw [rewardTransform_apply, π.proj_coe]
    have hbell := policyValue_eq_bellman proj f hγ₀ hγ₁ r π x
    linarith

/-- The polyhedral set `𝒞^-(r) = ⋂ u, 𝒞_u(r)` of transformations preserving `r ≤ 0`. -/
def nonposTransformSet (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) : Set (X → ℝ) :=
  ⋂ u : U, actionHalfSpace proj f γ r u

@[simp]
lemma mem_nonposTransformSet_iff (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ)
    (δ : X → ℝ) :
    δ ∈ nonposTransformSet proj f γ r ↔ ∀ u : U, rewardTransform proj f γ δ r u ≤ 0 := by
  simp [nonposTransformSet]

lemma isClosed_actionHalfSpace (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (u : U) :
    IsClosed (actionHalfSpace proj f γ r u) := by
  have hcont : Continuous fun δ : X → ℝ ↦ rewardTransform proj f γ δ r u := by
    simp_rw [rewardTransform_def]
    exact (continuous_apply u).comp (continuous_const.add (continuous_rewardShiftOp proj f γ))
  exact isClosed_le hcont continuous_const

lemma isClosed_nonposTransformSet (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) :
    IsClosed (nonposTransformSet proj f γ r) :=
  isClosed_iInter (isClosed_actionHalfSpace proj f γ r)

lemma convex_actionHalfSpace (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) (u : U) :
    Convex ℝ (actionHalfSpace proj f γ r u) := by
  intro δ₁ h₁ δ₂ h₂ a b ha hb hab
  simp only [mem_actionHalfSpace_iff] at h₁ h₂ ⊢
  rw [rewardTransform_def, Pi.add_apply]
  have hadd : r u + rewardShiftOp proj f γ (a • δ₁ + b • δ₂) u =
      a * rewardTransform proj f γ δ₁ r u + b * rewardTransform proj f γ δ₂ r u := by
    rw [rewardShiftOp_add, rewardShiftOp_smul, rewardShiftOp_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      rewardTransform_def, rewardTransform_def, Pi.add_apply, Pi.add_apply]
    have hr : r u = a * r u + b * r u := by rw [← add_mul, hab, one_mul]
    linarith
  change r u + rewardShiftOp proj f γ (a • δ₁ + b • δ₂) u ≤ 0
  rw [hadd]
  nlinarith

lemma convex_nonposTransformSet (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) :
    Convex ℝ (nonposTransformSet proj f γ r) :=
  convex_iInter (convex_actionHalfSpace proj f γ r)

end AdmissibleSetBasic

section AdmissibleSet

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

/-- Value-contraction ball `ℬ_*(r) = {δ | ∀ x, |v^*_r x - δ x| ≤ |v^*_r x|}`. -/
def valueContractionBall (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : Set (X → ℝ) :=
  {δ : X → ℝ | ∀ x : X, |optValue proj f hγ₀ hγ₁ r x - δ x| ≤ |optValue proj f hγ₀ hγ₁ r x|}

@[simp]
lemma mem_valueContractionBall_iff (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (δ : X → ℝ) :
    δ ∈ valueContractionBall proj f hγ₀ hγ₁ r ↔
      ∀ x : X, |optValue proj f hγ₀ hγ₁ r x - δ x| ≤ |optValue proj f hγ₀ hγ₁ r x| := Iff.rfl

lemma isCompact_valueContractionBall (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    IsCompact (valueContractionBall proj f hγ₀ hγ₁ r) := by
  let v := optValue proj f hγ₀ hγ₁ r
  have hclosed : IsClosed (valueContractionBall proj f hγ₀ hγ₁ r) := by
    have heq : valueContractionBall proj f hγ₀ hγ₁ r =
        ⋂ x : X, {δ : X → ℝ | |v x - δ x| ≤ |v x|} := by
      ext δ; simp [v]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_le
      ((continuous_const.sub (continuous_apply x)).abs) continuous_const
  have hsub : valueContractionBall proj f hγ₀ hγ₁ r ⊆
      Set.univ.pi fun x ↦ Metric.closedBall (v x) |v x| := by
    intro δ hδ x _
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
    exact hδ x
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun x ↦ isCompact_closedBall (v x) |v x|) hclosed hsub

lemma convex_valueContractionBall (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    Convex ℝ (valueContractionBall proj f hγ₀ hγ₁ r) := by
  intro δ₁ h₁ δ₂ h₂ a b ha hb hab x
  simp only [mem_valueContractionBall_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  let v := optValue proj f hγ₀ hγ₁ r x
  have hcomb : v - (a * δ₁ x + b * δ₂ x) = a * (v - δ₁ x) + b * (v - δ₂ x) := by
    calc v - (a * δ₁ x + b * δ₂ x)
        = (a + b) * v - (a * δ₁ x + b * δ₂ x) := by rw [hab, one_mul]
      _ = a * (v - δ₁ x) + b * (v - δ₂ x) := by ring
  rw [hcomb]
  have h1x : |v - δ₁ x| ≤ |v| := h₁ x
  have h2x : |v - δ₂ x| ≤ |v| := h₂ x
  calc |a * (v - δ₁ x) + b * (v - δ₂ x)|
      ≤ |a * (v - δ₁ x)| + |b * (v - δ₂ x)| := abs_add_le _ _
    _ = a * |v - δ₁ x| + b * |v - δ₂ x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * |v| + b * |v| :=
        add_le_add (mul_le_mul_of_nonneg_left h1x ha) (mul_le_mul_of_nonneg_left h2x hb)
    _ = |v| := by rw [← add_mul, hab, one_mul]

/-- Set of overestimates `𝒞^*(r) = {δ | v^*_r ≤ δ}` of the optimal value function. -/
def overestimateSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : Set (X → ℝ) :=
  {δ : X → ℝ | optValue proj f hγ₀ hγ₁ r ≤ δ}

@[simp]
lemma mem_overestimateSet_iff (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (δ : X → ℝ) :
    δ ∈ overestimateSet proj f hγ₀ hγ₁ r ↔ optValue proj f hγ₀ hγ₁ r ≤ δ := Iff.rfl

/-- Admissible set `𝒜_{γ f}(r) = 𝒞^-(r) ∩ ℬ_*(r)` of reward transformations (Definition
`eq:admissible_set_def`). -/
def admissibleSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : Set (X → ℝ) :=
  nonposTransformSet proj f γ r ∩ valueContractionBall proj f hγ₀ hγ₁ r

lemma admissibleSet_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    admissibleSet proj f hγ₀ hγ₁ r =
      nonposTransformSet proj f γ r ∩ valueContractionBall proj f hγ₀ hγ₁ r := (rfl)

@[simp]
lemma mem_admissibleSet_iff (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (δ : X → ℝ) :
    δ ∈ admissibleSet proj f hγ₀ hγ₁ r ↔
      (∀ u : U, rewardTransform proj f γ δ r u ≤ 0) ∧
        (∀ x : X, |optValue proj f hγ₀ hγ₁ r x - δ x| ≤ |optValue proj f hγ₀ hγ₁ r x|) := by
  simp [admissibleSet_def]

lemma zero_mem_admissibleSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    (0 : X → ℝ) ∈ admissibleSet proj f hγ₀ hγ₁ r := by
  simp [hr]

lemma optValue_mem_admissibleSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    optValue proj f hγ₀ hγ₁ r ∈ admissibleSet proj f hγ₀ hγ₁ r :=
  (mem_admissibleSet_iff _ _ _ _ _ _).mpr
    ⟨(ideal_transformation proj f hγ₀ hγ₁ r).1, fun x ↦ by simp⟩

/-- Proposition `prop:properties_feasible_set`: for any nonpositive reward `r`, the admissible set
`𝒜_{γ f}(r)` is nonempty, compact, and convex. -/
theorem admissibleSet_nonempty_compact_convex (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    (admissibleSet proj f hγ₀ hγ₁ r).Nonempty ∧
      IsCompact (admissibleSet proj f hγ₀ hγ₁ r) ∧
      Convex ℝ (admissibleSet proj f hγ₀ hγ₁ r) := by
  refine ⟨⟨0, zero_mem_admissibleSet proj f hγ₀ hγ₁ hr⟩, ?_, ?_⟩
  · exact (isCompact_valueContractionBall proj f hγ₀ hγ₁ r).inter_left
      (isClosed_nonposTransformSet proj f γ r)
  · exact (convex_nonposTransformSet proj f γ r).inter
      (convex_valueContractionBall proj f hγ₀ hγ₁ r)

/-- Proposition `prop:feas_set_as_overestimates`: every `δ ∈ 𝒞^-(r)` is an overestimate of
`v^*_r`, i.e., `𝒞^-(r) ⊆ 𝒞^*(r)`. -/
theorem nonposTransformSet_subset_overestimateSet (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) :
    nonposTransformSet proj f γ r ⊆ overestimateSet proj f hγ₀ hγ₁ r := by
  intro δ hδ
  rw [mem_overestimateSet_iff, ← policyValue_optPolicy proj f hγ₀ hγ₁ r]
  have hle : ∀ π : Policy proj, policyValue proj f hγ₀ hγ₁ r π ≤ δ := by
    intro π
    have hnonpos : ∀ x : X, policyValue proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) π x ≤ 0 :=
      policyValue_nonpos_of_nonpos proj f hγ₀ hγ₁ ((mem_nonposTransformSet_iff _ _ _ _ _).mp hδ) π
    intro x
    have h := congr_fun (policyValue_rewardTransform proj f hγ₀ hγ₁ δ r π) x
    rw [Pi.sub_apply] at h
    linarith [hnonpos x]
  exact hle (optPolicy proj f hγ₀ hγ₁ r)

/-- Proposition `prop:alternative_definition_feasible_set`: for any nonpositive reward `r`,
`𝒜_{γ f}(r) = {δ : X → ℝ | δ ≤ 0 ∧ ℓ_δ(r) ≤ 0}`. -/
theorem admissibleSet_eq_nonpos_and_transform_nonpos (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    admissibleSet proj f hγ₀ hγ₁ r =
      {δ : X → ℝ | δ ≤ 0 ∧ ∀ u : U, rewardTransform proj f γ δ r u ≤ 0} := by
  have hv_nonpos : optValue proj f hγ₀ hγ₁ r ≤ 0 :=
    optValue_nonpos_of_nonpos proj f hγ₀ hγ₁ hr
  ext δ
  simp only [mem_admissibleSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hC, hB⟩
    refine ⟨fun x ↦ ?_, hC⟩
    have hvx : optValue proj f hγ₀ hγ₁ r x ≤ 0 := hv_nonpos x
    have hbx := hB x
    rw [abs_of_nonpos hvx] at hbx
    rw [Pi.zero_apply]
    linarith [neg_le_abs (optValue proj f hγ₀ hγ₁ r x - δ x)]
  · rintro ⟨hδ0, hC⟩
    refine ⟨hC, fun x ↦ ?_⟩
    have hov : optValue proj f hγ₀ hγ₁ r x ≤ δ x :=
      nonposTransformSet_subset_overestimateSet proj f hγ₀ hγ₁ r
        ((mem_nonposTransformSet_iff _ _ _ _ _).mpr hC) x
    have hvx : optValue proj f hγ₀ hγ₁ r x ≤ 0 := hv_nonpos x
    have hδx : δ x ≤ 0 := hδ0 x
    rw [abs_of_nonpos hvx, abs_of_nonpos (sub_nonpos.mpr hov)]
    linarith

end AdmissibleSet

end Papers.arxiv_2604_20433

end
