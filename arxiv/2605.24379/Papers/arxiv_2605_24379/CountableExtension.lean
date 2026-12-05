module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.SemidirectProduct
public import Papers.arxiv_2605_24379.HierarchyPermanence
public import Papers.arxiv_2605_24379.BalancedEquivalence

import PaperLib.Topology.Algebra.Group.OpenMapping
import Papers.arxiv_2605_24379.LowRankCharacterization

/-!
# Countable-Group Semidirect Extensions and Refutation of the Additive Rank Problem

This module formalizes in Lean with standard axioms Section 5 and Theorem 1.2 of
`arXiv:2605.24379v1`, together with a self-contained transfinite construction of closed proper
$\alpha$-CLI subgroups of $\mathrm{Sym}(\mathbb{N})$ for all $\alpha < \omega_1$:

1. **Automorphism groups `autPermSubgroup Γ`**: the closed subgroup
   $\mathrm{Aut}(\Gamma) \le S_\Gamma$ for any discrete countable group $\Gamma$, conjugation
   isomorphisms `Equiv.Perm Γ ≃ₜ* Equiv.Perm ℕ`, and joint continuity of the twisting action
   `autPermMulAut`.
2. **Closed embedding of $\Gamma \rtimes G$ into $S_\Gamma$**: the topological group embedding
   `semidirectCountableToPerm : (Γ ⋊[autPermMulAut hG] G) →* Equiv.Perm Γ` with closed image when
   $G$ is closed.
3. **Theorem 5.1 / Theorem 1.2 (`isProperLAlphaCLI_semidirectProduct_countable`)**: for any
   countably infinite discrete group $\Gamma$ and closed proper $\alpha$-CLI subgroup
   $G \le \mathrm{Aut}(\Gamma)$, the semidirect product $\Gamma \rtimes G$ is proper
   $\mathrm{L}$-$\alpha$-CLI.
4. **Transfinite proper $\alpha$-CLI realization and Example 5.2**: closed embedding of
   $\mathrm{Sym}(\mathbb{N})$ into $\mathrm{Aut}(\Gamma)$ for $\Gamma = \mathbb{Z}^{(\mathbb{N})}$
   (`FinSupportZ`), existence of closed proper $\alpha$-CLI subgroups of
   $\mathrm{Sym}(\mathbb{N})$ for every $\alpha < \omega_1$, the countable-group extension
   counterexample `exists_properLAlphaCLI_not_alphaCLI_countable_extension` for all
   $\omega \le \alpha < \omega_1$, and the resulting refutations of `DingWangProblem` and
   `AllisonPanagiotopoulosProblem`.

## Source correspondence

- `manuV1.tex`, Section 1 (lines 198–206) and Section 5
  (lines 1065–1136): Theorem 1.2 / 5.1, Example 5.2, and negative answer to Problem 2 (and
  hence Problem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

/-! ### 1. Automorphism Groups of Countable Discrete Groups -/

section AutPermSubgroup

universe u v

/-- The subgroup $\mathrm{Aut}(\Gamma) \le S_\Gamma$ consisting of permutations of a group
$\Gamma$ that preserve multiplication. -/
def autPermSubgroup (Γ : Type u) [Group Γ] : Subgroup (Equiv.Perm Γ) where
  carrier := { σ : Equiv.Perm Γ | ∀ x y : Γ, σ (x * y) = σ x * σ y }
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ x y := by
    change σ (τ (x * y)) = σ (τ x) * σ (τ y)
    rw [hτ x y, hσ]
  inv_mem' {σ} hσ x y := by
    apply σ.injective
    change σ (σ.symm (x * y)) = σ (σ.symm x * σ.symm y)
    rw [σ.apply_symm_apply, hσ, σ.apply_symm_apply, σ.apply_symm_apply]

/-- Definitional unfolding of `autPermSubgroup`. -/
theorem autPermSubgroup_def (Γ : Type u) [Group Γ] :
    (autPermSubgroup Γ : Set (Equiv.Perm Γ)) =
      { σ : Equiv.Perm Γ | ∀ x y : Γ, σ (x * y) = σ x * σ y } := by
  rfl

/-- Membership in `autPermSubgroup Γ` means preserving multiplication on $\Gamma$. -/
@[simp, grind =]
theorem mem_autPermSubgroup_iff {Γ : Type u} [Group Γ] {σ : Equiv.Perm Γ} :
    σ ∈ autPermSubgroup Γ ↔ ∀ x y : Γ, σ (x * y) = σ x * σ y := by
  rfl

/-- Every permutation in `autPermSubgroup Γ` fixes `1 : Γ`. -/
@[simp]
theorem map_one_of_mem_autPermSubgroup {Γ : Type u} [Group Γ] {σ : Equiv.Perm Γ}
    (hσ : σ ∈ autPermSubgroup Γ) : σ 1 = 1 := by
  have h : σ (1 * 1) = σ 1 * σ 1 := hσ 1 1
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

/-- Under the discrete topology on $\Gamma$, `autPermSubgroup Γ` is closed in `Equiv.Perm Γ`. -/
theorem isClosed_autPermSubgroup {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    IsClosed (autPermSubgroup Γ : Set (Equiv.Perm Γ)) := by
  have heq : (autPermSubgroup Γ : Set (Equiv.Perm Γ)) =
      ⋂ p : Γ × Γ, { σ : Equiv.Perm Γ | σ (p.1 * p.2) = σ p.1 * σ p.2 } := by
    ext σ
    simp [Prod.forall]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_eq (Equiv.Perm.continuous_apply (p.1 * p.2)) ?_
  have hmul : Continuous (fun q : Γ × Γ ↦ q.1 * q.2) := continuous_of_discreteTopology
  exact hmul.comp ((Equiv.Perm.continuous_apply p.1).prodMk (Equiv.Perm.continuous_apply p.2))

/-- Any bijection `e : α ≃ β` between discrete spaces induces a topological group isomorphism
`Equiv.Perm α ≃ₜ* Equiv.Perm β` via conjugation. -/
def permCongrContinuousMulEquiv {α : Type u} {β : Type v} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β] (e : α ≃ β) :
    Equiv.Perm α ≃ₜ* Equiv.Perm β where
  toFun := Equiv.permCongr e
  invFun := Equiv.permCongr e.symm
  left_inv σ := by ext a; simp [Equiv.permCongr_apply]
  right_inv τ := by ext b; simp [Equiv.permCongr_apply]
  map_mul' σ₁ σ₂ := Equiv.permCongr_mul e σ₁ σ₂
  continuous_toFun := Equiv.Perm.continuous_iff_apply.mpr fun b ↦
    continuous_of_discreteTopology.comp (Equiv.Perm.continuous_apply (e.symm b))
  continuous_invFun := Equiv.Perm.continuous_iff_apply.mpr fun a ↦
    continuous_of_discreteTopology.comp (Equiv.Perm.continuous_apply (e a))

/-- Definitional unfolding of `permCongrContinuousMulEquiv`. -/
theorem permCongrContinuousMulEquiv_def {α : Type u} {β : Type v} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β] (e : α ≃ β)
    (σ : Equiv.Perm α) :
    permCongrContinuousMulEquiv e σ = Equiv.permCongr e σ := by
  rfl

/-- Definitional unfolding of `(permCongrContinuousMulEquiv e).symm`. -/
theorem permCongrContinuousMulEquiv_symm_def {α : Type u} {β : Type v} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β] (e : α ≃ β)
    (τ : Equiv.Perm β) :
    (permCongrContinuousMulEquiv e).symm τ = Equiv.permCongr e.symm τ := by
  rfl

/-- Pointwise evaluation of `permCongrContinuousMulEquiv e σ`. -/
@[simp, grind =]
theorem permCongrContinuousMulEquiv_apply {α : Type u} {β : Type v} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β] (e : α ≃ β)
    (σ : Equiv.Perm α) (b : β) :
    permCongrContinuousMulEquiv e σ b = e (σ (e.symm b)) := by
  rw [permCongrContinuousMulEquiv_def, Equiv.permCongr_apply]

/-- Pointwise evaluation of `(permCongrContinuousMulEquiv e).symm τ`. -/
@[simp, grind =]
theorem permCongrContinuousMulEquiv_symm_apply {α : Type u} {β : Type v} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β] (e : α ≃ β)
    (τ : Equiv.Perm β) (a : α) :
    (permCongrContinuousMulEquiv e).symm τ a = e.symm (τ (e a)) := by
  rw [permCongrContinuousMulEquiv_symm_def, Equiv.permCongr_apply, Equiv.symm_symm]

/-- Every subgroup $G \le \mathrm{Aut}(\Gamma)$ acts on $\Gamma$ by automorphisms. -/
def autPermMulAut {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) : G →* MulAut Γ where
  toFun g :=
    { toEquiv := (g : Equiv.Perm Γ)
      map_mul' := hG g.2 }
  map_one' := by ext x; rfl
  map_mul' g₁ g₂ := by ext x; rfl

/-- Definitional unfolding of `autPermMulAut`. -/
theorem autPermMulAut_def {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) (g : G) :
    (autPermMulAut hG g : Γ → Γ) = (g : Equiv.Perm Γ) := by
  rfl

/-- Evaluation of `autPermMulAut hG g` on $\gamma \in \Gamma$. -/
@[simp, grind =]
theorem autPermMulAut_apply {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) (g : G) (γ : Γ) :
    autPermMulAut hG g γ = (g : Equiv.Perm Γ) γ := by
  rfl

/-- Evaluation of `(autPermMulAut hG g).symm` on $\gamma \in \Gamma$. -/
@[simp, grind =]
theorem autPermMulAut_symm_apply {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) (g : G) (γ : Γ) :
    (autPermMulAut hG g).symm γ = (g⁻¹ : Equiv.Perm Γ) γ := by
  rfl

/-- When $\Gamma$ is discrete, the twisting homomorphism `autPermMulAut hG` is jointly
continuous. -/
theorem continuousAction_autPermMulAut {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ) :
    SemidirectProduct.ContinuousAction (autPermMulAut hG) where
  continuous_apply :=
    continuous_prod_of_discrete_right.mpr fun γ ↦
      (Equiv.Perm.continuous_apply γ).comp continuous_subtype_val

/-- Scoped `SemidirectProduct.ContinuousAction` instance for `autPermMulAut hG` on discrete
$\Gamma$. -/
scoped instance instContinuousActionAutPermMulAut {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ) :
    SemidirectProduct.ContinuousAction (autPermMulAut hG) :=
  continuousAction_autPermMulAut hG

end AutPermSubgroup

/-! ### 2. Closed Embedding of $\Gamma \rtimes G$ into $S_\Gamma$ -/

section SemidirectEmbedding

universe u

/-- Canonical group homomorphism `φ : (Γ ⋊[autPermMulAut hG] G) →* Equiv.Perm Γ` sending
`⟨γ, g⟩` to the permutation `λ ↦ γ * g λ`. -/
def semidirectCountableToPerm {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) : (Γ ⋊[autPermMulAut hG] G) →* Equiv.Perm Γ where
  toFun a :=
    { toFun := fun x ↦ a.left * (a.right : Equiv.Perm Γ) x
      invFun := fun x ↦ (a.right⁻¹ : Equiv.Perm Γ) (a.left⁻¹ * x)
      left_inv := fun x ↦ by
        change (a.right : Equiv.Perm Γ).symm
          (a.left⁻¹ * (a.left * (a.right : Equiv.Perm Γ) x)) = x
        rw [inv_mul_cancel_left, Equiv.symm_apply_apply]
      right_inv := fun x ↦ by
        change a.left * (a.right : Equiv.Perm Γ)
          ((a.right : Equiv.Perm Γ).symm (a.left⁻¹ * x)) = x
        rw [Equiv.apply_symm_apply, mul_inv_cancel_left] }
  map_one' := by
    ext x
    change (1 : Γ) * (1 : Equiv.Perm Γ) x = x
    simp
  map_mul' a b := by
    ext x
    change (a.left * (a.right : Equiv.Perm Γ) b.left) *
        ((a.right * b.right : G) : Equiv.Perm Γ) x =
      a.left * (a.right : Equiv.Perm Γ) (b.left * (b.right : Equiv.Perm Γ) x)
    have hmul : (a.right : Equiv.Perm Γ) (b.left * (b.right : Equiv.Perm Γ) x) =
        (a.right : Equiv.Perm Γ) b.left *
          (a.right : Equiv.Perm Γ) ((b.right : Equiv.Perm Γ) x) :=
      hG a.right.2 b.left ((b.right : Equiv.Perm Γ) x)
    rw [hmul, ← mul_assoc]
    rfl

/-- Definitional unfolding of `semidirectCountableToPerm`. -/
theorem semidirectCountableToPerm_def {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) (a : Γ ⋊[autPermMulAut hG] G) (x : Γ) :
    semidirectCountableToPerm hG a x = a.left * (a.right : Equiv.Perm Γ) x := by
  rfl

/-- Action of `semidirectCountableToPerm hG a` on `x : Γ`. -/
@[simp, grind =]
theorem semidirectCountableToPerm_apply {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) (a : Γ ⋊[autPermMulAut hG] G) (x : Γ) :
    semidirectCountableToPerm hG a x = a.left * (a.right : Equiv.Perm Γ) x := by
  rfl

/-- Inverse action of `semidirectCountableToPerm hG a` on `x : Γ`. -/
@[simp, grind =]
theorem semidirectCountableToPerm_symm_apply {Γ : Type u} [Group Γ]
    {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ)
    (a : Γ ⋊[autPermMulAut hG] G) (x : Γ) :
    (semidirectCountableToPerm hG a).symm x = (a.right⁻¹ : Equiv.Perm Γ) (a.left⁻¹ * x) := by
  rfl

/-- `semidirectCountableToPerm hG` is injective. -/
theorem injective_semidirectCountableToPerm {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) :
    Injective (semidirectCountableToPerm hG) := by
  intro a b hab
  have h1 : semidirectCountableToPerm hG a 1 = semidirectCountableToPerm hG b 1 :=
    congrArg (fun σ : Equiv.Perm Γ ↦ σ 1) hab
  simp only [semidirectCountableToPerm_apply, map_one_of_mem_autPermSubgroup (hG a.right.2),
    map_one_of_mem_autPermSubgroup (hG b.right.2), mul_one] at h1
  refine SemidirectProduct.ext h1 (Subtype.ext (Equiv.Perm.ext fun x ↦ ?_))
  have hx : semidirectCountableToPerm hG a x = semidirectCountableToPerm hG b x :=
    congrArg (fun σ : Equiv.Perm Γ ↦ σ x) hab
  simp only [semidirectCountableToPerm_apply, h1] at hx
  exact mul_left_cancel hx

/-- When $\Gamma$ is discrete, `semidirectCountableToPerm hG` is continuous. -/
theorem continuous_semidirectCountableToPerm {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ) :
    Continuous (semidirectCountableToPerm hG) := by
  refine Equiv.Perm.continuous_iff_apply.mpr fun x ↦ ?_
  have hmul : Continuous (fun p : Γ × Γ ↦ p.1 * p.2) := continuous_of_discreteTopology
  have hr : Continuous (fun a : Γ ⋊[autPermMulAut hG] G ↦ (a.right : Equiv.Perm Γ) x) :=
    (Equiv.Perm.continuous_apply x).comp
      (continuous_subtype_val.comp SemidirectProduct.continuous_right)
  exact hmul.comp (SemidirectProduct.continuous_left.prodMk hr)

private def permShiftToOne {Γ : Type u} [Group Γ] (σ : Equiv.Perm Γ) : Equiv.Perm Γ :=
  Equiv.mulLeft (σ 1)⁻¹ * σ

private theorem continuous_permShiftToOne {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    Continuous (permShiftToOne (Γ := Γ)) := by
  refine Equiv.Perm.continuous_iff_apply.mpr fun x ↦ ?_
  have hmul : Continuous (fun p : Γ × Γ ↦ p.1⁻¹ * p.2) := continuous_of_discreteTopology
  exact hmul.comp ((Equiv.Perm.continuous_apply 1).prodMk (Equiv.Perm.continuous_apply x))

/-- `semidirectCountableToPerm hG` is a topological embedding whenever $\Gamma$ is discrete. -/
theorem isEmbedding_semidirectCountableToPerm {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ) :
    Topology.IsEmbedding (semidirectCountableToPerm hG) := by
  let retract : Equiv.Perm Γ → Γ × Equiv.Perm Γ := fun σ ↦ (σ 1, permShiftToOne σ)
  have hret_cont : Continuous retract :=
    (Equiv.Perm.continuous_apply 1).prodMk continuous_permShiftToOne
  have hcomp_eq : (retract ∘ semidirectCountableToPerm hG) =
      Prod.map (id : Γ → Γ) (Subtype.val : G → Equiv.Perm Γ) ∘
        (SemidirectProduct.toProd (φ := autPermMulAut hG)) := by
    funext a
    apply Prod.ext
    · simp [retract, SemidirectProduct.toProd_def,
        map_one_of_mem_autPermSubgroup (hG a.right.2)]
    · simp only [Function.comp_apply, retract]
      rw [SemidirectProduct.toProd_def]
      ext x
      change (semidirectCountableToPerm hG a 1)⁻¹ * semidirectCountableToPerm hG a x =
        (a.right : Equiv.Perm Γ) x
      simp [map_one_of_mem_autPermSubgroup (hG a.right.2)]
  have hcomp_ind : Topology.IsInducing (retract ∘ semidirectCountableToPerm hG) := by
    rw [hcomp_eq]
    exact (Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal).comp
      (SemidirectProduct.isInducing_toProd (φ := autPermMulAut hG))
  exact ⟨Topology.IsInducing.of_comp
    (continuous_semidirectCountableToPerm hG) hret_cont hcomp_ind,
    injective_semidirectCountableToPerm hG⟩

/-- Exact characterization of the range of `semidirectCountableToPerm hG`. -/
theorem range_semidirectCountableToPerm {Γ : Type u} [Group Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) :
    Set.range (semidirectCountableToPerm hG) =
      { σ : Equiv.Perm Γ | Equiv.mulLeft (σ 1)⁻¹ * σ ∈ (G : Set (Equiv.Perm Γ)) } := by
  ext σ
  constructor
  · rintro ⟨⟨γ, g⟩, rfl⟩
    change permShiftToOne (semidirectCountableToPerm hG ⟨γ, g⟩) ∈ (G : Set (Equiv.Perm Γ))
    have hperm : permShiftToOne (semidirectCountableToPerm hG ⟨γ, g⟩) = (g : Equiv.Perm Γ) := by
      ext x
      simp [permShiftToOne, map_one_of_mem_autPermSubgroup (hG g.2)]
    rw [hperm]
    exact g.2
  · intro hmem
    refine ⟨⟨σ 1, ⟨Equiv.mulLeft (σ 1)⁻¹ * σ, hmem⟩⟩, ?_⟩
    ext x
    change σ 1 * ((σ 1)⁻¹ * σ x) = σ x
    simp

/-- When $G$ is closed in `Equiv.Perm Γ` and $\Gamma$ is discrete,
`semidirectCountableToPerm hG` is a closed topological embedding onto a closed subgroup of
`Equiv.Perm Γ`. -/
theorem isClosedEmbedding_semidirectCountableToPerm {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ)
    (hG_closed : IsClosed (G : Set (Equiv.Perm Γ))) :
    Topology.IsClosedEmbedding (semidirectCountableToPerm hG) := by
  refine ⟨isEmbedding_semidirectCountableToPerm hG, ?_⟩
  rw [range_semidirectCountableToPerm hG]
  exact hG_closed.preimage continuous_permShiftToOne

/-- When $\Gamma$ is countable and discrete and $G \le \mathrm{Aut}(\Gamma)$ is closed,
$\Gamma \rtimes G$ is a Polish group. -/
theorem polishSpace_semidirectCountable {Γ : Type u} [Group Γ] [Countable Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ)
    (hG_closed : IsClosed (G : Set (Equiv.Perm Γ))) :
    PolishSpace (Γ ⋊[autPermMulAut hG] G) := by
  have _ : PolishSpace Γ := inferInstance
  have _ : PolishSpace G := hG_closed.polishSpace
  exact (SemidirectProduct.homeomorphProd
    (φ := autPermMulAut hG)).isClosedEmbedding.polishSpace

/-- When $\Gamma$ is discrete and $G \le \mathrm{Aut}(\Gamma)$, $\Gamma \rtimes G$ is a
non-archimedean topological group. -/
theorem nonarchimedeanGroup_semidirectCountable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ) :
    NonarchimedeanGroup (Γ ⋊[autPermMulAut hG] G) := by
  have _ : NonarchimedeanGroup (Equiv.Perm Γ) := instNonarchimedeanGroupPerm Γ
  have _ : NonarchimedeanGroup G := inferInstance
  refine ⟨fun U hU ↦ ?_⟩
  rw [SemidirectProduct.nhds_eq] at hU
  obtain ⟨S₁, hS₁, S₂, hS₂, hSsub⟩ := Filter.mem_inf_iff.mp hU
  obtain ⟨V₁, hV₁, hV₁sub⟩ := Filter.mem_comap.mp hS₁
  obtain ⟨V₂, hV₂, hV₂sub⟩ := Filter.mem_comap.mp hS₂
  obtain ⟨W, hWsub⟩ := NonarchimedeanGroup.is_nonarchimedean V₂ hV₂
  refine ⟨{
    toSubgroup :=
      { carrier := { a : Γ ⋊[autPermMulAut hG] G | a.left = 1 ∧ a.right ∈ W }
        one_mem' := ⟨rfl, W.one_mem⟩
        mul_mem' := by
          rintro a b ⟨ha1, haW⟩ ⟨hb1, hbW⟩
          exact ⟨by
            change a.left * autPermMulAut hG a.right b.left = 1
            rw [ha1, hb1, one_mul, map_one], W.mul_mem haW hbW⟩
        inv_mem' := by
          rintro a ⟨ha1, haW⟩
          exact ⟨by
            change autPermMulAut hG a.right⁻¹ a.left⁻¹ = 1
            rw [ha1, inv_one, map_one], W.inv_mem haW⟩ }
    isOpen' := (isOpen_discrete ({1} : Set Γ)).preimage SemidirectProduct.continuous_left |>.inter
      (W.isOpen.preimage SemidirectProduct.continuous_right) }, ?_⟩
  rintro a ⟨ha1, haW⟩
  rw [hSsub]
  refine ⟨hV₁sub ?_, hV₂sub (hWsub haW)⟩
  change a.left ∈ V₁
  rw [ha1]
  exact mem_of_mem_nhds hV₁

end SemidirectEmbedding

/-! ### 3. Theorem 5.1 / Theorem 1.2: Proper $\mathrm{L}$-$\alpha$-CLI Semidirect Products -/

section Theorem51

universe u

private structure SemidirectGammaSpace (Γ : Type u) (G : Subgroup (Equiv.Perm Γ)) where
  val : Γ

private instance instTopSemidirectGammaSpace (Γ : Type u) (G : Subgroup (Equiv.Perm Γ))
    [TopologicalSpace Γ] : TopologicalSpace (SemidirectGammaSpace Γ G) :=
  TopologicalSpace.induced SemidirectGammaSpace.val ‹TopologicalSpace Γ›

private instance instDiscreteSemidirectGammaSpace (Γ : Type u) (G : Subgroup (Equiv.Perm Γ))
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    DiscreteTopology (SemidirectGammaSpace Γ G) :=
  DiscreteTopology.of_continuous_injective
    (f := SemidirectGammaSpace.val) continuous_induced_dom fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h

private instance instMulActionSemidirectGammaSpace {Γ : Type u} [Group Γ]
    {G : Subgroup (Equiv.Perm Γ)} (hG : G ≤ autPermSubgroup Γ) :
    MulAction (Γ ⋊[autPermMulAut hG] G) (SemidirectGammaSpace Γ G) where
  smul a z := ⟨semidirectCountableToPerm hG a z.val⟩
  one_smul z := by cases z; exact congrArg SemidirectGammaSpace.mk (by simp)
  mul_smul a₁ a₂ z := by
    cases z
    exact congrArg SemidirectGammaSpace.mk (by
      change semidirectCountableToPerm hG (a₁ * a₂) _ = _
      rw [map_mul]
      rfl)

private instance instContinuousSMulSemidirectGammaSpace {Γ : Type u} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG : G ≤ autPermSubgroup Γ) :
    ContinuousSMul (Γ ⋊[autPermMulAut hG] G) (SemidirectGammaSpace Γ G) where
  continuous_smul :=
    continuous_prod_of_discrete_right.mpr fun z ↦
      continuous_induced_rng.mpr
        ((Equiv.Perm.continuous_apply z.val).comp (continuous_semidirectCountableToPerm hG))

private theorem exists_nat_equiv_one {Γ : Type u} [One Γ] [Countable Γ] [Infinite Γ] :
    ∃ e : ℕ ≃ Γ, e 0 = 1 := by
  obtain ⟨f_inj, hf_inj⟩ := Countable.exists_injective_nat Γ
  obtain ⟨f_bij, hf_bij⟩ :=
    Function.Embedding.schroeder_bernstein hf_inj (Infinite.natEmbedding Γ).injective
  let e₀ : Γ ≃ ℕ := Equiv.ofBijective f_bij hf_bij
  let e₁ : Γ ≃ ℕ := e₀.trans (Equiv.swap (e₀ 1) 0)
  refine ⟨e₁.symm, ?_⟩
  rw [Equiv.symm_apply_eq]
  simp [e₁]

/-- For a discrete countable group $\Gamma$ and a closed $\alpha$-CLI subgroup
$G \le \mathrm{Aut}(\Gamma)$, $\Gamma \rtimes G$ is $\mathrm{L}$-$\alpha$-CLI. -/
theorem isLAlphaCLI_semidirectProduct_countable {Γ : Type u} [Group Γ] [Countable Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG_le : G ≤ autPermSubgroup Γ) (hG_closed : IsClosed (G : Set (Equiv.Perm Γ)))
    {α : Ordinal.{u}} (hG_alpha : IsAlphaCLI G α) :
    IsLAlphaCLI (Γ ⋊[autPermMulAut hG_le] G) α := by
  let A := Γ ⋊[autPermMulAut hG_le] G
  have _ : PolishSpace A := polishSpace_semidirectCountable hG_le hG_closed
  have _ : NonarchimedeanGroup A := nonarchimedeanGroup_semidirectCountable hG_le
  let A₁ : OpenSubgroup A :=
    { toSubgroup :=
        { carrier := { a : A | a.left = 1 }
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb ↦ by
            change a.left * autPermMulAut hG_le a.right b.left = 1
            rw [ha, hb, one_mul, map_one]
          inv_mem' := fun {a} ha ↦ by
            change autPermMulAut hG_le a.right⁻¹ a.left⁻¹ = 1
            rw [ha, inv_one, map_one] }
      isOpen' := (isOpen_discrete ({1} : Set Γ)).preimage SemidirectProduct.continuous_left }
  let e : G ≃ₜ* A₁ :=
    { toFun g := ⟨SemidirectProduct.inr g, rfl⟩
      invFun a := a.1.right
      left_inv _ := rfl
      right_inv a := Subtype.ext (SemidirectProduct.ext a.2.symm rfl)
      map_mul' g₁ g₂ := Subtype.ext (map_mul SemidirectProduct.inr g₁ g₂)
      continuous_toFun := SemidirectProduct.continuous_inr.subtype_mk _
      continuous_invFun := SemidirectProduct.continuous_right.comp continuous_subtype_val }
  exact (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mpr
    ⟨A₁, (isAlphaCLI_iff_of_continuousMulEquiv e α).mp hG_alpha⟩

/-- If $\Gamma$ is a countably infinite discrete group and $G \le \mathrm{Aut}(\Gamma)$ is a
closed proper $\alpha$-CLI subgroup, then the semidirect product $\Gamma \rtimes G$ is proper
$\mathrm{L}$-$\alpha$-CLI. -/
theorem isProperLAlphaCLI_semidirectProduct_countable {Γ : Type u} [Group Γ] [Countable Γ]
    [Infinite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] {G : Subgroup (Equiv.Perm Γ)}
    (hG_le : G ≤ autPermSubgroup Γ) (hG_closed : IsClosed (G : Set (Equiv.Perm Γ)))
    {α : Ordinal.{u}} (hG_proper : IsProperAlphaCLI G α) :
    IsProperLAlphaCLI (Γ ⋊[autPermMulAut hG_le] G) α := by
  let A := Γ ⋊[autPermMulAut hG_le] G
  have _ : PolishSpace G := hG_closed.polishSpace
  have _ : NonarchimedeanGroup G := inferInstance
  have _ : PolishSpace A := polishSpace_semidirectCountable hG_le hG_closed
  have _ : NonarchimedeanGroup A := nonarchimedeanGroup_semidirectCountable hG_le
  have hL : IsLAlphaCLI A α := isLAlphaCLI_semidirectProduct_countable hG_le hG_closed hG_proper.1
  refine ⟨hL, fun hA_alpha ↦ ?_⟩
  obtain ⟨e, _⟩ := exists_nat_equiv_one (Γ := Γ)
  let Φ : Equiv.Perm Γ ≃ₜ* Equiv.Perm ℕ := permCongrContinuousMulEquiv e.symm
  let H : Subgroup (Equiv.Perm ℕ) := G.map Φ.toMonoidHom
  have hH_closed : IsClosed (H : Set (Equiv.Perm ℕ)) := by
    have heq : (H : Set (Equiv.Perm ℕ)) = Φ.symm ⁻¹' (G : Set (Equiv.Perm Γ)) := by
      ext τ
      refine ⟨?_, fun hmem ↦ ⟨Φ.symm τ, hmem, Φ.apply_symm_apply τ⟩⟩
      rintro ⟨σ, hσ, rfl⟩
      change Φ.symm (Φ σ) ∈ G
      rwa [Φ.symm_apply_apply]
    rw [heq]
    exact hG_closed.preimage Φ.symm.continuous
  let eGH : G ≃ₜ* H :=
    { toFun g := ⟨Φ (g : Equiv.Perm Γ), ⟨g, g.2, rfl⟩⟩
      invFun h := ⟨Φ.symm (h : Equiv.Perm ℕ), by
        obtain ⟨g, hg, hgh⟩ := h.2
        have hmem : Φ.symm (h : Equiv.Perm ℕ) = g := by
          rw [← hgh]
          exact Φ.symm_apply_apply g
        exact hmem ▸ hg⟩
      left_inv g := Subtype.ext (Φ.symm_apply_apply (g : Equiv.Perm Γ))
      right_inv h := Subtype.ext (Φ.apply_symm_apply (h : Equiv.Perm ℕ))
      map_mul' g₁ g₂ := Subtype.ext (map_mul Φ (g₁ : Equiv.Perm Γ) (g₂ : Equiv.Perm Γ))
      continuous_toFun := continuous_induced_rng.mpr (Φ.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (Φ.symm.continuous.comp continuous_subtype_val) }
  let G_seq : ℕ → OpenSubgroup G :=
    fun n ↦ (permSubgroupOpenSubgroup H n).comap eGH.toMonoidHom eGH.continuous
  have hG_dgnb : IsDGNB G_seq := (isDGNB_permSubgroupOpenSubgroup H).comap_continuousMulEquiv eGH
  have hG_rank : dgnbRank G_seq = Ordinal.omega0 * α := by
    have hle : dgnbRank G_seq ≤ Ordinal.omega0 * α :=
      ((isAlphaCLI_iff_of_isDGNB hG_dgnb α).mp hG_proper.1).2
    refine le_antisymm hle ?_
    by_contra hlt
    have hlt' : dgnbRank G_seq < Ordinal.omega0 * α := lt_of_not_ge hlt
    have hω_lt : Ordinal.omega0 * cliRank G < Ordinal.omega0 * α := by
      rw [← omegaPart_dgnbRank_eq_omega_mul_cliRank hG_dgnb]
      exact (omegaPart_le _).trans_lt hlt'
    have hcli_lt : cliRank G < α := (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mp hω_lt
    have hL_cli : IsLAlphaCLI G (cliRank G) :=
      (isLAlphaCLI_iff_cliRank_le (cliRank G)).mpr ⟨hG_proper.1.isCLIGroup, le_rfl⟩
    exact hG_proper.2 (cliRank G) hcli_lt hL_cli
  have hred_GH : ∀ n : ℕ,
      IsEquivReduction (groupOrbitSeq (permSubgroupOpenSubgroup H) ℕ n)
        (groupOrbitSeq G_seq Γ n) e := by
    intro n x y
    simp only [groupOrbitSeq_rel]
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨eGH.symm h, ?_, ?_⟩
      · change eGH (eGH.symm h) ∈ permSubgroupOpenSubgroup H n
        rw [eGH.apply_symm_apply]
        exact hh
      · change Φ.symm (h : Equiv.Perm ℕ) (e x) = e ((h : Equiv.Perm ℕ) x)
        rw [permCongrContinuousMulEquiv_symm_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
    · rintro ⟨g, hg, hgx⟩
      change (g : Equiv.Perm Γ) (e x) = e y at hgx
      refine ⟨eGH g, hg, ?_⟩
      change Φ (g : Equiv.Perm Γ) x = y
      rw [permCongrContinuousMulEquiv_apply, Equiv.symm_symm, Equiv.symm_apply_eq]
      exact hgx
  have hG_tree_rank : treeRank (GroupOrbitTreeRel G_seq Γ) = Ordinal.omega0 * α := by
    have h1 := lift_dgnbRank_eq_of_continuousMulEquiv eGH G_seq
    have hsub : (fun n ↦ (G_seq n).comap eGH.symm.toMonoidHom eGH.symm.continuous) =
        permSubgroupOpenSubgroup H := by
      funext n
      ext h
      change eGH (eGH.symm h) ∈ permSubgroupOpenSubgroup H n ↔ h ∈ permSubgroupOpenSubgroup H n
      rw [eGH.apply_symm_apply]
    rw [hsub] at h1
    have h2 : dgnbRank (permSubgroupOpenSubgroup H) =
        treeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup H) ℕ) :=
      dgnbRank_permSubgroupOpenSubgroup_eq_treeRank_nat hH_closed
    have h3 : Ordinal.lift.{u} (treeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup H) ℕ)) =
        Ordinal.lift.{0} (treeRank (GroupOrbitTreeRel G_seq Γ)) :=
      lift_treeRank_orbitTree_eq_of_bijective_uniform_reduction
        (antitone_groupOrbitSeq (isDGNB_permSubgroupOpenSubgroup H).antitone ℕ)
        (antitone_groupOrbitSeq hG_dgnb.antitone Γ) e.bijective hred_GH
    have h4 : Ordinal.lift.{0} (dgnbRank G_seq) =
        Ordinal.lift.{0} (treeRank (GroupOrbitTreeRel G_seq Γ)) :=
      h1.trans (by rw [h2, h3])
    rw [Ordinal.lift_uzero, Ordinal.lift_uzero] at h4
    exact h4.symm.trans hG_rank
  let A_seq : ℕ → OpenSubgroup A
    | 0 => ⊤
    | n + 1 =>
      { toSubgroup :=
          { carrier := { a : A | a.left = 1 ∧ a.right ∈ G_seq n }
            one_mem' := ⟨rfl, (G_seq n).one_mem⟩
            mul_mem' := fun {a b} ⟨ha1, haG⟩ ⟨hb1, hbG⟩ ↦
              ⟨by change a.left * autPermMulAut hG_le a.right b.left = 1
                  rw [ha1, hb1, one_mul, map_one],
               (G_seq n).toSubgroup.mul_mem haG hbG⟩
            inv_mem' := fun {a} ⟨ha1, haG⟩ ↦
              ⟨by change autPermMulAut hG_le a.right⁻¹ a.left⁻¹ = 1
                  rw [ha1, inv_one, map_one],
               (G_seq n).toSubgroup.inv_mem haG⟩ }
        isOpen' :=
          ((isOpen_discrete ({1} : Set Γ)).preimage SemidirectProduct.continuous_left).inter
            ((G_seq n).isOpen.preimage SemidirectProduct.continuous_right) }
  have hA_dgnb : IsDGNB A_seq :=
    ⟨rfl,
     antitone_nat_of_succ_le fun n ↦ by
       cases n with
       | zero => exact le_top
       | succ n => rintro a ⟨ha1, haG⟩; exact ⟨ha1, hG_dgnb.antitone (Nat.le_succ n) haG⟩,
     Filter.hasBasis_iff.mpr fun S ↦
       ⟨fun hS ↦ by
          rw [SemidirectProduct.nhds_eq] at hS
          obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ := Filter.mem_inf_iff.mp hS
          obtain ⟨V₁, hV₁, hV₁sub⟩ := Filter.mem_comap.mp hS₁
          obtain ⟨V₂, hV₂, hV₂sub⟩ := Filter.mem_comap.mp hS₂
          obtain ⟨n, hn⟩ := hG_dgnb.exists_subset hV₂
          refine ⟨n + 1, trivial, fun a ha ↦ ?_⟩
          obtain ⟨ha1, haG⟩ := ha
          rw [hsub]
          refine ⟨hV₁sub ?_, hV₂sub (hn haG)⟩
          change a.left ∈ V₁
          rw [ha1]
          exact mem_of_mem_nhds hV₁,
        fun ⟨n, _, hn⟩ ↦ mem_of_superset (A_seq n).mem_nhds_one hn⟩⟩
  let X := SemidirectGammaSpace Γ G
  have hA_cli : IsCLIGroup A := hL.isCLIGroup
  have hwfA : IsWellFoundedTree (GroupOrbitTreeRel A_seq X) :=
    hA_cli.isWellFoundedTree_groupOrbitTreeRel hA_dgnb (X := X)
  have hG_cli : IsCLIGroup G := hG_proper.1.isCLIGroup
  have _ : ContinuousSMul G Γ :=
    ⟨continuous_prod_of_discrete_right.mpr fun γ ↦
      (Equiv.Perm.continuous_apply γ).comp continuous_subtype_val⟩
  have hwfG : IsWellFoundedTree (GroupOrbitTreeRel G_seq Γ) :=
    hG_cli.isWellFoundedTree_groupOrbitTreeRel hG_dgnb (X := Γ)
  have huniv : equivClass (groupOrbitSeq A_seq X 0) ⟨1⟩ = Set.univ := by
    ext ⟨γ⟩
    simp only [mem_equivClass_iff, groupOrbitSeq_rel, Set.mem_univ, iff_true]
    exact ⟨SemidirectProduct.inl γ, trivial, congrArg SemidirectGammaSpace.mk (by simp)⟩
  have hnt_X : (Set.univ : Set X).Nontrivial := by
    obtain ⟨γ₁, γ₂, hne⟩ := (inferInstance : Nontrivial Γ)
    exact ⟨⟨γ₁⟩, trivial, ⟨γ₂⟩, trivial, fun h ↦ hne (congrArg SemidirectGammaSpace.val h)⟩
  let r₀ : GroupOrbitTree A_seq X := ⟨(0, Set.univ), ⟨⟨⟨1⟩, huniv.symm⟩, hnt_X⟩⟩
  have hrel_step : ∀ (p : ℕ) (x y : Γ),
      groupOrbitSeq G_seq Γ p x y ↔ groupOrbitSeq A_seq X (p + 1) ⟨x⟩ ⟨y⟩ := by
    intro p x y
    simp only [groupOrbitSeq_rel]
    constructor
    · rintro ⟨g, hg, hgx⟩
      change (g : Equiv.Perm Γ) x = y at hgx
      refine ⟨⟨1, g⟩, ⟨rfl, hg⟩, congrArg SemidirectGammaSpace.mk ?_⟩
      simpa [semidirectCountableToPerm_apply] using hgx
    · rintro ⟨a, ⟨ha1, haG⟩, hax⟩
      refine ⟨a.right, haG, ?_⟩
      have hval := congrArg SemidirectGammaSpace.val hax
      change a.left * (a.right : Equiv.Perm Γ) x = y at hval
      change (a.right : Equiv.Perm Γ) x = y
      rwa [ha1, one_mul] at hval
  let ψ : GroupOrbitTree G_seq Γ → GroupOrbitTree A_seq X := fun s ↦ by
    let x₀ : Γ := s.2.2.nonempty.some
    have hx₀ : x₀ ∈ s.val.2 := s.2.2.nonempty.some_mem
    let C : Set X := equivClass (groupOrbitSeq A_seq X (s.val.1 + 1)) ⟨x₀⟩
    refine ⟨(s.val.1 + 1, C), ?_⟩
    obtain ⟨y, hy, hyne⟩ := s.2.2.exists_ne x₀
    have hs_eq : s.val.2 = equivClass (groupOrbitSeq G_seq Γ s.val.1) x₀ :=
      eq_equivClass_of_mem s.2.1 hx₀
    have hxy : groupOrbitSeq G_seq Γ s.val.1 x₀ y := by
      rw [← mem_equivClass_iff, ← hs_eq]; exact hy
    exact isNonsingletonEquivClass_equivClass_iff.mpr
      ⟨⟨y⟩, fun h ↦ hyne (congrArg SemidirectGammaSpace.val h), (hrel_step s.val.1 x₀ y).mp hxy⟩
  have hψ_snd : ∀ (s : GroupOrbitTree G_seq Γ) (x : Γ),
      x ∈ s.val.2 ↔ (⟨x⟩ : X) ∈ (ψ s).val.2 := fun s x ↦ by
    dsimp only [ψ]
    set x₀ := s.2.2.nonempty.some
    have hx₀ : x₀ ∈ s.val.2 := s.2.2.nonempty.some_mem
    have hs_eq : s.val.2 = equivClass (groupOrbitSeq G_seq Γ s.val.1) x₀ :=
      eq_equivClass_of_mem s.2.1 hx₀
    rw [hs_eq]
    exact hrel_step s.val.1 x₀ x
  have hψ_ord :
      IsTreeOrderPreserving (GroupOrbitTreeRel G_seq Γ) (GroupOrbitTreeRel A_seq X) ψ := by
    intro s t hst
    refine ⟨by dsimp only [ψ]; exact Nat.add_lt_add_right hst.1 1, ?_⟩
    rintro ⟨y⟩ hy
    exact (hψ_snd s y).mp (hst.2 ((hψ_snd t y).mpr hy))
  have hr₀_lt : ∀ s : GroupOrbitTree G_seq Γ, GroupOrbitTreeRel A_seq X r₀ (ψ s) := fun s ↦
    ⟨by dsimp only [r₀, ψ]; exact Nat.succ_pos s.val.1, Set.subset_univ _⟩
  have hrank_lt :
      treeRank (GroupOrbitTreeRel G_seq Γ) < treeRank (GroupOrbitTreeRel A_seq X) := by
    have hle_r₀ : treeRank (GroupOrbitTreeRel G_seq Γ) ≤
        treeNodeRank (GroupOrbitTreeRel A_seq X) r₀ := by
      rw [treeRank_eq hwfG]
      refine Ordinal.iSup_le fun s ↦ Order.succ_le_of_lt ?_
      exact (treeNodeRank_le_of_orderPreserving hψ_ord hwfA s).trans_lt
        (treeNodeRank_lt_of_rel hwfA (hr₀_lt s))
    exact hle_r₀.trans_lt (treeNodeRank_lt_treeRank hwfA r₀)
  have hA_le : dgnbRank A_seq ≤ Ordinal.omega0 * α :=
    ((isAlphaCLI_iff_of_isDGNB hA_dgnb α).mp hA_alpha).2
  have hcontra : Ordinal.omega0 * α < Ordinal.omega0 * α := by
    calc Ordinal.omega0 * α = treeRank (GroupOrbitTreeRel G_seq Γ) := hG_tree_rank.symm
      _ < treeRank (GroupOrbitTreeRel A_seq X) := hrank_lt
      _ ≤ dgnbRank A_seq := treeRank_groupOrbitTreeRel_le_dgnbRank hA_cli hA_dgnb (X := X)
      _ ≤ Ordinal.omega0 * α := hA_le
  exact (lt_irrefl _ hcontra).elim

end Theorem51

/-! ### 4. Finitely Supported $\mathbb{Z}$-Sequences (`FinSupportZ`) and Closed Embedding -/

section FinSupportZSection

/-- The countably infinite discrete abelian group $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}$,
written multiplicatively. -/
@[ext]
structure FinSupportZ : Type where
  /-- Underlying finitely supported sequence $\mathbb{N} \to_0 \mathbb{Z}$. -/
  val : ℕ →₀ ℤ

/-- Coordinatewise additive commutative group structure on `FinSupportZ`, written
multiplicatively. -/
noncomputable instance instCommGroupFinSupportZ : CommGroup FinSupportZ where
  mul x y := ⟨x.val + y.val⟩
  one := ⟨0⟩
  inv x := ⟨-x.val⟩
  mul_assoc _ _ _ := FinSupportZ.ext (add_assoc _ _ _)
  one_mul _ := FinSupportZ.ext (zero_add _)
  mul_one _ := FinSupportZ.ext (add_zero _)
  inv_mul_cancel _ := FinSupportZ.ext (neg_add_cancel _)
  mul_comm _ _ := FinSupportZ.ext (add_comm _ _)

/-- Definitional identity `(1 : FinSupportZ).val = 0`. -/
@[simp]
theorem FinSupportZ.val_one : (1 : FinSupportZ).val = 0 := by rfl

/-- Definitional identity `(x * y).val = x.val + y.val`. -/
@[simp]
theorem FinSupportZ.val_mul (x y : FinSupportZ) : (x * y).val = x.val + y.val := by rfl

/-- Definitional identity `(x⁻¹).val = -x.val`. -/
@[simp]
theorem FinSupportZ.val_inv (x : FinSupportZ) : (x⁻¹).val = -x.val := by rfl

/-- `FinSupportZ` is countable. -/
instance instCountableFinSupportZ : Countable FinSupportZ :=
  Function.Injective.countable
    (f := fun x : FinSupportZ ↦ x.val.support.image fun n ↦ (n, x.val n))
    fun x y h ↦ by
      ext n
      have h' : x.val.support.image (fun m ↦ (m, x.val m)) =
          y.val.support.image (fun m ↦ (m, y.val m)) := h
      by_cases hnx : n ∈ x.val.support
      · have hmem : (n, x.val n) ∈ y.val.support.image fun m ↦ (m, y.val m) := by
          rw [← h']
          exact Finset.mem_image_of_mem _ hnx
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, hval⟩ := Prod.ext_iff.mp hm
        exact hval.symm
      · by_cases hny : n ∈ y.val.support
        · have hmem : (n, y.val n) ∈ x.val.support.image fun m ↦ (m, x.val m) := by
            rw [h']
            exact Finset.mem_image_of_mem _ hny
          obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
          obtain ⟨rfl, hval⟩ := Prod.ext_iff.mp hm
          exact hval
        · rw [Finsupp.notMem_support_iff.mp hnx, Finsupp.notMem_support_iff.mp hny]

/-- `FinSupportZ` is infinite. -/
instance instInfiniteFinSupportZ : Infinite FinSupportZ :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨Finsupp.single n (1 : ℤ)⟩ : FinSupportZ))
    fun _ _ h ↦ Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)
      (congrArg FinSupportZ.val h)

/-- Discrete topology on `FinSupportZ`. -/
instance instTopologicalSpaceFinSupportZ : TopologicalSpace FinSupportZ :=
  ⊥

/-- Discreteness witness for `FinSupportZ`. -/
instance instDiscreteTopologyFinSupportZ : DiscreteTopology FinSupportZ :=
  ⟨rfl⟩

/-- `FinSupportZ` is a topological group under the discrete topology. -/
instance instIsTopologicalGroupFinSupportZ : IsTopologicalGroup FinSupportZ where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- `FinSupportZ` is a non-archimedean topological group. -/
instance instNonarchimedeanGroupFinSupportZ : NonarchimedeanGroup FinSupportZ where
  is_nonarchimedean _ hU := ⟨⟨⊥, isOpen_discrete _⟩, fun _ hx ↦
    (Subgroup.mem_bot.mp hx).symm ▸ mem_of_mem_nhds hU⟩

/-- Action of $f \in \mathrm{Sym}(\mathbb{N})$ on `FinSupportZ` via $x \mapsto x \circ f^{-1}$. -/
def permEmbedAutFinSupportZ : Equiv.Perm ℕ →* autPermSubgroup FinSupportZ where
  toFun f :=
    ⟨{ toFun := fun x ↦ ⟨Finsupp.equivMapDomain f x.val⟩
       invFun := fun x ↦ ⟨Finsupp.equivMapDomain f.symm x.val⟩
       left_inv := fun x ↦ by
         ext n
         change (Finsupp.equivMapDomain f.symm (Finsupp.equivMapDomain f x.val)) n = x.val n
         rw [← Finsupp.equivMapDomain_trans]
         simp
       right_inv := fun x ↦ by
         ext n
         change (Finsupp.equivMapDomain f (Finsupp.equivMapDomain f.symm x.val)) n = x.val n
         rw [← Finsupp.equivMapDomain_trans]
         simp },
     fun x y ↦ by
       ext n
       change Finsupp.equivMapDomain f (x.val + y.val) n =
         (Finsupp.equivMapDomain f x.val + Finsupp.equivMapDomain f y.val) n
       rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add,
         ← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_eq_mapDomain]⟩
  map_one' := Subtype.ext (Equiv.Perm.ext fun x ↦ by
    ext n
    change Finsupp.equivMapDomain (Equiv.refl ℕ) x.val n = x.val n
    rw [Finsupp.equivMapDomain_refl])
  map_mul' f g := Subtype.ext (Equiv.Perm.ext fun x ↦ by
    ext n
    change Finsupp.equivMapDomain (g.trans f) x.val n =
      Finsupp.equivMapDomain f (Finsupp.equivMapDomain g x.val) n
    rw [Finsupp.equivMapDomain_trans])

/-- Definitional unfolding of `permEmbedAutFinSupportZ`. -/
theorem permEmbedAutFinSupportZ_def (f : Equiv.Perm ℕ) (x : FinSupportZ) :
    ((permEmbedAutFinSupportZ f : autPermSubgroup FinSupportZ) : Equiv.Perm FinSupportZ) x =
      ⟨Finsupp.equivMapDomain f x.val⟩ := by
  rfl

/-- Evaluation of `permEmbedAutFinSupportZ f` on the $n$-th standard basis element of
`FinSupportZ`. -/
@[simp]
theorem permEmbedAutFinSupportZ_single (f : Equiv.Perm ℕ) (n : ℕ) :
    ((permEmbedAutFinSupportZ f : autPermSubgroup FinSupportZ) : Equiv.Perm FinSupportZ)
        ⟨Finsupp.single n (1 : ℤ)⟩ =
      ⟨Finsupp.single (f n) (1 : ℤ)⟩ := by
  rw [permEmbedAutFinSupportZ_def, Finsupp.equivMapDomain_single]

private theorem equivMapDomain_eq_of_eq_on_support {f₁ f₂ : Equiv.Perm ℕ} (l : ℕ →₀ ℤ)
    (heq : ∀ n ∈ l.support, f₁ n = f₂ n) :
    Finsupp.equivMapDomain f₁ l = Finsupp.equivMapDomain f₂ l := by
  ext m
  rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
  by_cases h₁ : f₁.symm m ∈ l.support
  · have hfeq : f₂ (f₁.symm m) = m := (heq _ h₁).symm.trans (f₁.apply_symm_apply m)
    have hsym : f₂.symm m = f₁.symm m := (Equiv.symm_apply_eq f₂).mpr hfeq.symm
    rw [hsym]
  · have h₂ : f₂.symm m ∉ l.support := fun hmem ↦ by
      have hfeq : f₁ (f₂.symm m) = m := (heq _ hmem).trans (f₂.apply_symm_apply m)
      have hsym : f₁.symm m = f₂.symm m := (Equiv.symm_apply_eq f₁).mpr hfeq.symm
      exact h₁ (hsym ▸ hmem)
    rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

/-- `permEmbedAutFinSupportZ : Equiv.Perm ℕ →* autPermSubgroup FinSupportZ` is a closed
topological embedding. -/
theorem isClosedEmbedding_permEmbedAutFinSupportZ :
    Topology.IsClosedEmbedding permEmbedAutFinSupportZ := by
  let ψ : Equiv.Perm ℕ →* Equiv.Perm FinSupportZ :=
    (autPermSubgroup FinSupportZ).subtype.comp permEmbedAutFinSupportZ
  let basis : ℕ → FinSupportZ := fun n ↦ ⟨Finsupp.single n (1 : ℤ)⟩
  have hbasis_inj : Injective basis := fun _ _ h ↦
    Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg FinSupportZ.val h)
  have hψ_cont : Continuous ψ := by
    refine Equiv.Perm.continuous_iff_apply.mpr fun x ↦ continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
    let l : ℕ →₀ ℤ := x.val
    let W : Set (Equiv.Perm ℕ) :=
      ⋂ n ∈ l.support, (fun f : Equiv.Perm ℕ ↦ f n) ⁻¹' {f₀ n}
    have hW_open : IsOpen W := l.support.finite_toSet.isOpen_biInter fun n _ ↦
      (isOpen_discrete ({f₀ n} : Set ℕ)).preimage (Equiv.Perm.continuous_apply n)
    have hf₀W : f₀ ∈ W := mem_iInter₂.mpr fun _ _ ↦ rfl
    refine tendsto_nhds.mpr fun U _ hU ↦ mem_of_superset (hW_open.mem_nhds hf₀W) fun f hf ↦ ?_
    have heq_supp : ∀ n ∈ l.support, f n = f₀ n := fun n hn ↦ mem_iInter₂.mp hf n hn
    have hval : ψ f x = ψ f₀ x := by
      change ((permEmbedAutFinSupportZ f : autPermSubgroup FinSupportZ) :
          Equiv.Perm FinSupportZ) x =
        ((permEmbedAutFinSupportZ f₀ : autPermSubgroup FinSupportZ) :
          Equiv.Perm FinSupportZ) x
      rw [permEmbedAutFinSupportZ_def, permEmbedAutFinSupportZ_def]
      exact congrArg FinSupportZ.mk (equivMapDomain_eq_of_eq_on_support l heq_supp)
    change ψ f x ∈ U
    rw [hval]
    exact hU
  have hψ_inj : Injective ψ := fun f₁ f₂ heq ↦ Equiv.Perm.ext fun n ↦ by
    have h1 : ψ f₁ (basis n) = ψ f₂ (basis n) :=
      congrArg (fun σ : Equiv.Perm FinSupportZ ↦ σ _) heq
    change ((permEmbedAutFinSupportZ f₁ : autPermSubgroup FinSupportZ) :
        Equiv.Perm FinSupportZ) (basis n) =
      ((permEmbedAutFinSupportZ f₂ : autPermSubgroup FinSupportZ) :
        Equiv.Perm FinSupportZ) (basis n) at h1
    rw [permEmbedAutFinSupportZ_single, permEmbedAutFinSupportZ_single] at h1
    exact hbasis_inj h1
  have hψ_ind : Topology.IsInducing ψ := isInducing_iff_nhds.mpr fun f₀ ↦
    le_antisymm (hψ_cont.tendsto f₀).le_comap fun U hU ↦ by
      have hU₁ : (fun x : Equiv.Perm ℕ ↦ f₀ * x) ⁻¹' U ∈ 𝓝 (1 : Equiv.Perm ℕ) :=
        ((continuous_const_mul f₀).continuousAt).preimage_mem_nhds (by rwa [mul_one])
      obtain ⟨s, hs, hsU⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hU₁
      let W : Set (Equiv.Perm FinSupportZ) :=
        ⋂ n ∈ hs.toFinset, (fun σ : Equiv.Perm FinSupportZ ↦ σ (basis n)) ⁻¹'
          {ψ f₀ (basis n)}
      have hW_open : IsOpen W := hs.toFinset.finite_toSet.isOpen_biInter fun n _ ↦
        (isOpen_discrete ({ψ f₀ (basis n)} : Set FinSupportZ)).preimage
          (Equiv.Perm.continuous_apply (basis n))
      have hW_nhds : W ∈ 𝓝 (ψ f₀) := hW_open.mem_nhds (mem_iInter₂.mpr fun _ _ ↦ rfl)
      refine Filter.mem_comap.mpr ⟨W, hW_nhds, fun f hf ↦ ?_⟩
      have hmem : f₀⁻¹ * f ∈ fixingSubgroup (Equiv.Perm ℕ) s := by
        rw [mem_fixingSubgroup_iff]
        intro n hn
        have hn' : ψ f (basis n) = ψ f₀ (basis n) :=
          mem_iInter₂.mp hf n (hs.mem_toFinset.mpr hn)
        have hfn : f n = f₀ n := by
          change ((permEmbedAutFinSupportZ f : autPermSubgroup FinSupportZ) :
              Equiv.Perm FinSupportZ) (basis n) =
            ((permEmbedAutFinSupportZ f₀ : autPermSubgroup FinSupportZ) :
              Equiv.Perm FinSupportZ) (basis n) at hn'
          rw [permEmbedAutFinSupportZ_single, permEmbedAutFinSupportZ_single] at hn'
          exact hbasis_inj hn'
        change f₀⁻¹ (f n) = n
        rw [hfn]
        exact f₀.symm_apply_apply n
      have hmul := hsU hmem
      change f₀ * (f₀⁻¹ * f) ∈ U at hmul
      rwa [mul_inv_cancel_left] at hmul
  have hψ_emb : Topology.IsEmbedding ψ := ⟨hψ_ind, hψ_inj⟩
  have hemb : Topology.IsEmbedding permEmbedAutFinSupportZ :=
    Topology.IsEmbedding.of_comp (f := permEmbedAutFinSupportZ)
      (continuous_induced_rng.mpr hψ_cont) continuous_subtype_val hψ_emb
  have _ : PolishSpace (Equiv.Perm FinSupportZ) := inferInstance
  have _ : PolishSpace (autPermSubgroup FinSupportZ) := isClosed_autPermSubgroup.polishSpace
  let H : Subgroup (autPermSubgroup FinSupportZ) := permEmbedAutFinSupportZ.range
  let hHomeo : Equiv.Perm ℕ ≃ₜ H :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr permEmbedAutFinSupportZ.coe_range.symm)
  have _ : PolishSpace H := hHomeo.symm.isClosedEmbedding.polishSpace
  exact ⟨hemb, by
    rw [← permEmbedAutFinSupportZ.coe_range]
    exact Subgroup.isClosed_of_isCompletelyMetrizableSpace⟩

/-- Transport a closed subgroup $G_0 \le \mathrm{Sym}(\mathbb{N})$ along
`permEmbedAutFinSupportZ` to a closed subgroup
$G \le \mathrm{Aut}(\mathrm{FinSupportZ}) \le S_{\mathrm{FinSupportZ}}$ topologically isomorphic
to $G_0$. -/
theorem exists_closedSubgroup_autFinSupportZ_of_permNat (G₀ : Subgroup (Equiv.Perm ℕ))
    (hG₀_closed : IsClosed (G₀ : Set (Equiv.Perm ℕ))) :
    ∃ G : Subgroup (Equiv.Perm FinSupportZ),
      G ≤ autPermSubgroup FinSupportZ ∧ IsClosed (G : Set (Equiv.Perm FinSupportZ)) ∧
        Nonempty (G₀ ≃ₜ* G) := by
  let ι : Equiv.Perm ℕ →* Equiv.Perm FinSupportZ :=
    (autPermSubgroup FinSupportZ).subtype.comp permEmbedAutFinSupportZ
  have hι_closed : Topology.IsClosedEmbedding ι :=
    (isClosed_autPermSubgroup (Γ := FinSupportZ)).isClosedEmbedding_subtypeVal.comp
      isClosedEmbedding_permEmbedAutFinSupportZ
  let G : Subgroup (Equiv.Perm FinSupportZ) := G₀.map ι
  refine ⟨G, ?_, ?_, ?_⟩
  · rintro _ ⟨f, -, rfl⟩
    exact (permEmbedAutFinSupportZ f).2
  · have himg : (G : Set (Equiv.Perm FinSupportZ)) = ι '' (G₀ : Set (Equiv.Perm ℕ)) := rfl
    rw [himg]
    exact hι_closed.isClosedMap _ hG₀_closed
  · let e : G₀ ≃ₜ* G :=
      { toFun g := ⟨ι (g : Equiv.Perm ℕ), ⟨g, g.2, rfl⟩⟩
        invFun h := ⟨Function.invFun ι (h : Equiv.Perm FinSupportZ), by
          obtain ⟨g, hg, hgh⟩ := h.2
          have hmem : Function.invFun ι (h : Equiv.Perm FinSupportZ) = g :=
            hι_closed.injective (by rw [Function.invFun_eq ⟨g, hgh⟩, hgh])
          exact hmem ▸ hg⟩
        left_inv g := Subtype.ext (hι_closed.injective
          (Function.invFun_eq ⟨(g : Equiv.Perm ℕ), rfl⟩))
        right_inv h := by
          obtain ⟨g, -, hgh⟩ := h.2
          exact Subtype.ext (Function.invFun_eq ⟨g, hgh⟩)
        map_mul' g₁ g₂ := Subtype.ext (map_mul ι (g₁ : Equiv.Perm ℕ) (g₂ : Equiv.Perm ℕ))
        continuous_toFun :=
          (hι_closed.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          have hcomp : ((↑) : G₀ → Equiv.Perm ℕ) ∘
              (fun h : G ↦ ⟨Function.invFun ι (h : Equiv.Perm FinSupportZ), by
                obtain ⟨g, hg, hgh⟩ := h.2
                have hmem : Function.invFun ι (h : Equiv.Perm FinSupportZ) = g :=
                  hι_closed.injective (by rw [Function.invFun_eq ⟨g, hgh⟩, hgh])
                exact hmem ▸ hg⟩ : G → G₀) =
              fun h : G ↦ Function.invFun ι (h : Equiv.Perm FinSupportZ) := rfl
          refine continuous_induced_rng.mpr ?_
          rw [hcomp, hι_closed.isInducing.continuous_iff]
          have heq : (ι ∘ fun h : G ↦ Function.invFun ι (h : Equiv.Perm FinSupportZ)) =
              ((↑) : G → Equiv.Perm FinSupportZ) := funext fun h ↦ by
            obtain ⟨g, -, hgh⟩ := h.2
            exact Function.invFun_eq ⟨g, hgh⟩
          rw [heq]
          exact continuous_subtype_val }
    exact ⟨e⟩

end FinSupportZSection

/-! ### 5. Transfinite Construction for All $\alpha < \omega_1$, Example 5.2, and Refutations -/

section TransfiniteRealization

private theorem isProperAlphaCLI_pi_nat_of_isProperLAlphaCLI {A : Type} [Group A]
    [TopologicalSpace A] [PolishSpace A] [NonarchimedeanGroup A] {γ : Ordinal.{0}}
    (hA : IsProperLAlphaCLI A γ) :
    IsProperAlphaCLI (ℕ → A) (γ + 1) := by
  let P := ℕ → A
  have _ : PolishSpace P := inferInstance
  have _ : NonarchimedeanGroup P := inferInstance
  have hP_succ : IsAlphaCLI P (γ + 1) := IsAlphaCLI.pi_nat fun _ ↦ hA.1.isAlphaCLI_succ
  refine ⟨hP_succ, fun β hβ hP_L ↦ ?_⟩
  have hβ_le : β ≤ γ := Order.lt_succ_iff.mp (Order.succ_eq_add_one γ ▸ hβ)
  have hP_Lγ : IsLAlphaCLI P γ := hP_L.mono hβ_le
  obtain ⟨U, hU⟩ := (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI γ).mp hP_Lγ
  have _ : PolishSpace U := U.isClosed.polishSpace
  have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  have hU_nhds : (U : Set P) ∈ 𝓝 (1 : P) := U.mem_nhds_one
  rw [nhds_pi] at hU_nhds
  obtain ⟨F, t, ht, htU⟩ := Filter.mem_pi'.mp hU_nhds
  obtain ⟨k, hkF⟩ := Infinite.exists_notMem_finset F
  let ι : A →* P :=
    { toFun a i := if i = k then a else 1
      map_one' := funext fun i ↦ by
        rw [Pi.one_apply]
        by_cases h : i = k <;> simp [h]
      map_mul' a₁ a₂ := funext fun i ↦ by
        rw [Pi.mul_apply]
        by_cases h : i = k <;> simp [h] }
  have hι_cont : Continuous ι :=
    continuous_pi fun i ↦ by
      by_cases hik : i = k
      · subst hik
        have hid : (fun a : A ↦ ι a i) = id := funext fun a ↦ by simp [ι]
        rw [hid]
        exact continuous_id
      · have hconst : (fun a : A ↦ ι a i) = fun _ ↦ 1 := funext fun a ↦ by simp [ι, hik]
        rw [hconst]
        exact continuous_const
  have hι_mem : ∀ a : A, ι a ∈ U := fun a ↦ htU fun i hi ↦ by
    have hik : i ≠ k := fun h ↦ hkF (h ▸ hi)
    change (if i = k then a else 1) ∈ t i
    simp only [hik, ↓reduceIte]
    exact mem_of_mem_nhds (ht i)
  have hleft : Function.LeftInverse (fun f : P ↦ f k) ι := fun a ↦ by simp [ι]
  have hι_closed : Topology.IsClosedEmbedding ι :=
    hleft.isClosedEmbedding (continuous_apply k) hι_cont
  let ιU : A →* U :=
    { toFun a := ⟨ι a, hι_mem a⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' a b := Subtype.ext (map_mul ι a b) }
  let K : Subgroup U := ιU.range
  have hK_closed : IsClosed (K : Set U) := by
    have heq : (K : Set U) = Subtype.val ⁻¹' Set.range ι := by
      ext ⟨u, hu⟩
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩,
        fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
    rw [heq]
    exact hι_closed.isClosed_range.preimage continuous_subtype_val
  have hK_alpha : IsAlphaCLI K γ := hU.closedSubgroup K hK_closed
  let eAK : A ≃ₜ* K :=
    { toFun a := ⟨ιU a, ⟨a, rfl⟩⟩
      invFun x := (x.1 : P) k
      left_inv a := by simp [ιU, ι]
      right_inv x := by
        obtain ⟨a, ha⟩ := x.2
        refine Subtype.ext (Subtype.ext ?_)
        have ha' : ι a = (x.1 : P) := congrArg Subtype.val ha
        have hxk : (x.1 : P) k = a := by
          rw [← ha']
          simp [ι]
        change ι ((x.1 : P) k) = (x.1 : P)
        rw [hxk, ha']
      map_mul' a₁ a₂ := Subtype.ext (map_mul ιU a₁ a₂)
      continuous_toFun := ((hι_cont.subtype_mk hι_mem).subtype_mk _)
      continuous_invFun := (continuous_apply k).comp
        (continuous_subtype_val.comp continuous_subtype_val) }
  exact hA.2 ((isAlphaCLI_iff_of_continuousMulEquiv eAK γ).mpr hK_alpha)

private theorem exists_surjective_nat_lt_of_isSuccLimit {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hα : α < Ordinal.omega 1) :
    ∃ β : ℕ → Ordinal.{0}, (∀ i : ℕ, β i < α) ∧ (∀ γ < α, ∃ i : ℕ, β i = γ) := by
  have hcard_lt : α.card < Cardinal.aleph 1 :=
    (Cardinal.lt_omega_iff_card_lt (x := α) (o := 1)).mp hα
  have hcard_le : α.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.succ_aleph0] at hcard_lt
    exact Order.lt_succ_iff.mp hcard_lt
  have _ : Countable α.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact hcard_le
  have _ : Nonempty α.ToType :=
    ⟨Ordinal.enum (α := α.ToType) (· < ·) ⟨0, (Ordinal.type_toType α).symm ▸ hlim.bot_lt⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat α.ToType
  refine ⟨fun i ↦ Ordinal.typein (α := α.ToType) (· < ·) (f i),
    fun i ↦ Ordinal.typein_lt_self (f i), fun γ hγ ↦ ?_⟩
  let x : α.ToType :=
    Ordinal.enum (α := α.ToType) (· < ·) ⟨γ, (Ordinal.type_toType α).symm ▸ hγ⟩
  obtain ⟨i, hi⟩ := hf x
  refine ⟨i, ?_⟩
  change Ordinal.typein (α := α.ToType) (· < ·) (f i) = γ
  rw [hi]
  exact Ordinal.typein_enum (α := α.ToType) (· < ·) (by rwa [Ordinal.type_toType])

private theorem isProperAlphaCLI_pi_nat_of_isSuccLimit {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) {β : ℕ → Ordinal.{0}} (hβ_lt : ∀ i, β i < α)
    (hβ_surj : ∀ γ < α, ∃ i, β i = γ) (G : ℕ → Subgroup (Equiv.Perm ℕ))
    (hG_closed : ∀ i, IsClosed (G i : Set (Equiv.Perm ℕ)))
    (hG_proper : ∀ i, IsProperAlphaCLI (G i) (β i)) :
    IsProperAlphaCLI (∀ i : ℕ, G i) α := by
  let P := ∀ i : ℕ, G i
  have _ : ∀ i, PolishSpace (G i) := fun i ↦ (hG_closed i).polishSpace
  have _ : ∀ i, NonarchimedeanGroup (G i) := fun _ ↦ inferInstance
  have _ : PolishSpace P := inferInstance
  have _ : NonarchimedeanGroup P := inferInstance
  have hP_alpha : IsAlphaCLI P α :=
    IsAlphaCLI.pi_nat fun i ↦ (hG_proper i).1.mono (hβ_lt i).le
  refine ⟨hP_alpha, fun γ hγ hP_L ↦ ?_⟩
  have hγ_succ_lt : γ + 1 < α := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hγ
  obtain ⟨i, hi⟩ := hβ_surj (γ + 1) hγ_succ_lt
  let eval_i : P →* G i := Pi.evalMonoidHom (fun j ↦ G j) i
  have heval_cont : Continuous eval_i := continuous_apply i
  let s : G i → P := fun g j ↦ if h : j = i then h ▸ g else 1
  have hs_eval : ∀ g : G i, eval_i (s g) = g := fun g ↦ by
    change (if h : i = i then h ▸ g else 1) = g
    simp
  have heval_surj : Surjective eval_i := fun g ↦ ⟨s g, hs_eval g⟩
  have hs_cont : Continuous s := continuous_pi fun j ↦ by
    by_cases h : j = i
    · subst h
      have hid : (fun g : G j ↦ s g j) = id := funext fun g ↦ by simp [s]
      rw [hid]
      exact continuous_id
    · have hconst : (fun g : G i ↦ s g j) = fun _ ↦ 1 := funext fun g ↦ by simp [s, h]
      rw [hconst]
      exact continuous_const
  let N : Subgroup P := eval_i.ker
  have _ : N.Normal := MonoidHom.normal_ker eval_i
  have hN_closed : IsClosed (N : Set P) := isClosed_singleton.preimage heval_cont
  let eqv : P ⧸ N ≃* G i := QuotientGroup.quotientKerEquivOfSurjective eval_i heval_surj
  have heqv_cont : Continuous eqv := by
    rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
    exact heval_cont
  have heqv_symm : Continuous eqv.symm := by
    have hcomp : (eqv.symm : G i → P ⧸ N) = QuotientGroup.mk ∘ s := funext fun g ↦ by
      apply eqv.injective
      change eqv (eqv.symm g) = eqv (QuotientGroup.mk (s g))
      rw [eqv.apply_symm_apply]
      exact (hs_eval g).symm
    rw [hcomp]
    exact QuotientGroup.continuous_mk.comp hs_cont
  let eQN : P ⧸ N ≃ₜ* G i :=
    { eqv with
      continuous_toFun := heqv_cont
      continuous_invFun := heqv_symm }
  have hQ_L : IsLAlphaCLI (P ⧸ N) γ := hP_L.quotientGroup N hN_closed
  have hGi_L : IsLAlphaCLI (G i) γ := (isLAlphaCLI_iff_of_continuousMulEquiv eQN γ).mp hQ_L
  have hγ_lt_βi : γ < β i := hi ▸ (Order.lt_succ γ).trans_eq (Order.succ_eq_add_one γ)
  exact (hG_proper i).2 γ hγ_lt_βi hGi_L

/-- **Self-contained transfinite construction**: for every countable ordinal $\alpha < \omega_1$,
there exists a closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ that is proper $\alpha$-CLI. -/
theorem exists_properAlphaCLI_closedSubgroup_permNat :
    ∀ α : Ordinal.{0}, α < Ordinal.omega 1 →
      ∃ G : Subgroup (Equiv.Perm ℕ),
        IsClosed (G : Set (Equiv.Perm ℕ)) ∧ IsProperAlphaCLI G α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with rfl | hα0
    · refine ⟨⊥, isClosed_singleton, isAlphaCLI_zero_iff_subsingleton.mpr inferInstance,
        fun β hβ ↦ (not_lt_bot hβ).elim⟩
    · by_cases hlim : Order.IsSuccLimit α
      · obtain ⟨β, hβ_lt, hβ_surj⟩ := exists_surjective_nat_lt_of_isSuccLimit hlim hα
        choose G hG_closed hG_proper using fun i : ℕ ↦ ih (β i) (hβ_lt i) ((hβ_lt i).trans hα)
        let P := ∀ i : ℕ, G i
        have _ : ∀ i, PolishSpace (G i) := fun i ↦ (hG_closed i).polishSpace
        have _ : ∀ i, NonarchimedeanGroup (G i) := fun _ ↦ inferInstance
        have _ : PolishSpace P := inferInstance
        have _ : NonarchimedeanGroup P := inferInstance
        have hP_proper : IsProperAlphaCLI P α :=
          isProperAlphaCLI_pi_nat_of_isSuccLimit hlim hβ_lt hβ_surj G hG_closed hG_proper
        obtain ⟨H, hH_closed, ⟨e⟩⟩ := exists_closedSubgroup_permNat_continuousMulEquiv P
        exact ⟨H, hH_closed, (isProperAlphaCLI_iff_of_continuousMulEquiv e α).mp hP_proper⟩
      · have hnot_pre : ¬ Order.IsSuccPrelimit α :=
          (Order.not_isSuccLimit_iff.mp hlim).resolve_left fun hmin ↦
            hα0 (le_bot_iff.mp (hmin bot_le))
        obtain ⟨γ, hγα⟩ := Order.not_isSuccPrelimit_iff.mp hnot_pre
        have hγα_eq : Order.succ γ = α := hγα.succ_eq
        have hγα_lt : γ < α := hγα.lt
        obtain ⟨G₀, hG₀_closed, hG₀_proper⟩ := ih γ hγα_lt (hγα_lt.trans hα)
        obtain ⟨G₁, hG₁_le, hG₁_closed, ⟨e₀₁⟩⟩ :=
          exists_closedSubgroup_autFinSupportZ_of_permNat G₀ hG₀_closed
        have _ : PolishSpace G₀ := hG₀_closed.polishSpace
        have _ : PolishSpace G₁ := hG₁_closed.polishSpace
        have hG₁_proper : IsProperAlphaCLI G₁ γ :=
          (isProperAlphaCLI_iff_of_continuousMulEquiv e₀₁ γ).mp hG₀_proper
        have hA_proper : IsProperLAlphaCLI (FinSupportZ ⋊[autPermMulAut hG₁_le] G₁) γ :=
          isProperLAlphaCLI_semidirectProduct_countable hG₁_le hG₁_closed hG₁_proper
        let A := FinSupportZ ⋊[autPermMulAut hG₁_le] G₁
        have _ : PolishSpace A := polishSpace_semidirectCountable hG₁_le hG₁_closed
        have _ : NonarchimedeanGroup A := nonarchimedeanGroup_semidirectCountable hG₁_le
        let P := ℕ → A
        have _ : PolishSpace P := inferInstance
        have _ : NonarchimedeanGroup P := inferInstance
        have hP_proper : IsProperAlphaCLI P α := by
          rw [← hγα_eq, Order.succ_eq_add_one]
          exact isProperAlphaCLI_pi_nat_of_isProperLAlphaCLI hA_proper
        obtain ⟨H, hH_closed, ⟨e⟩⟩ := exists_closedSubgroup_permNat_continuousMulEquiv P
        exact ⟨H, hH_closed, (isProperAlphaCLI_iff_of_continuousMulEquiv e α).mp hP_proper⟩

/-- For every countably infinite ordinal $\omega \le \alpha < \omega_1$, there exists a
closed proper $\alpha$-CLI subgroup $G \le \mathrm{Aut}(\mathrm{FinSupportZ})$ such that
$A = \mathrm{FinSupportZ} \rtimes G$ is a non-archimedean Polish group with closed normal
subgroup $N \simeq_{\mathrm{t}}^* \mathrm{FinSupportZ}$ ($\mathrm{L}$-$0$-CLI and $1$-CLI)
and quotient $A / N \simeq_{\mathrm{t}}^* G$ (proper $\alpha$-CLI), while $A$ is proper
$\mathrm{L}$-$\alpha$-CLI and hence not $(1 + \alpha)$-CLI. -/
theorem exists_properLAlphaCLI_not_alphaCLI_countable_extension {α : Ordinal.{0}}
    (hωα : Ordinal.omega0 ≤ α) (hα : α < Ordinal.omega 1) :
    ∃ (G : Subgroup (Equiv.Perm FinSupportZ)) (hG_le : G ≤ autPermSubgroup FinSupportZ),
      IsClosed (G : Set (Equiv.Perm FinSupportZ)) ∧
        IsProperAlphaCLI G α ∧
        PolishSpace (FinSupportZ ⋊[autPermMulAut hG_le] G) ∧
        NonarchimedeanGroup (FinSupportZ ⋊[autPermMulAut hG_le] G) ∧
        IsLAlphaCLI FinSupportZ 0 ∧
        IsAlphaCLI FinSupportZ 1 ∧
        ∃ (N : Subgroup (FinSupportZ ⋊[autPermMulAut hG_le] G)) (_ : N.Normal),
          IsClosed (N : Set (FinSupportZ ⋊[autPermMulAut hG_le] G)) ∧
          Nonempty (N ≃ₜ* FinSupportZ) ∧
          IsLAlphaCLI N 0 ∧
          IsAlphaCLI N 1 ∧
          Nonempty ((FinSupportZ ⋊[autPermMulAut hG_le] G) ⧸ N ≃ₜ* G) ∧
          IsProperAlphaCLI ((FinSupportZ ⋊[autPermMulAut hG_le] G) ⧸ N) α ∧
          IsProperLAlphaCLI (FinSupportZ ⋊[autPermMulAut hG_le] G) α ∧
          ¬ IsAlphaCLI (FinSupportZ ⋊[autPermMulAut hG_le] G) (1 + α) := by
  obtain ⟨G₀, hG₀_closed, hG₀_proper⟩ := exists_properAlphaCLI_closedSubgroup_permNat α hα
  obtain ⟨G, hG_le, hG_closed, ⟨e₀⟩⟩ :=
    exists_closedSubgroup_autFinSupportZ_of_permNat G₀ hG₀_closed
  have _ : PolishSpace G₀ := hG₀_closed.polishSpace
  have _ : PolishSpace G := hG_closed.polishSpace
  have hG_proper : IsProperAlphaCLI G α :=
    (isProperAlphaCLI_iff_of_continuousMulEquiv e₀ α).mp hG₀_proper
  let A := FinSupportZ ⋊[autPermMulAut hG_le] G
  have hA_polish : PolishSpace A := polishSpace_semidirectCountable hG_le hG_closed
  have hA_nonarch : NonarchimedeanGroup A := nonarchimedeanGroup_semidirectCountable hG_le
  have hFS_0 : IsLAlphaCLI FinSupportZ 0 :=
    isLAlphaCLI_zero_iff_discreteTopology.mpr inferInstance
  have hFS_1 : IsAlphaCLI FinSupportZ 1 := isAlphaCLI_one_of_commGroup FinSupportZ
  have hA_proper : IsProperLAlphaCLI A α :=
    isProperLAlphaCLI_semidirectProduct_countable hG_le hG_closed hG_proper
  let N : Subgroup A := (SemidirectProduct.inl : FinSupportZ →* A).range
  have hker : (SemidirectProduct.rightHom : A →* G).ker = N :=
    SemidirectProduct.ker_rightHom_eq_range_inl
  have hN_norm : N.Normal := hker ▸ MonoidHom.normal_ker _
  have hN_closed : IsClosed (N : Set A) := SemidirectProduct.isClosedEmbedding_inl.isClosed_range
  let eN : N ≃ₜ* FinSupportZ :=
    { toFun n := n.1.left
      invFun γ := ⟨SemidirectProduct.inl γ, ⟨γ, rfl⟩⟩
      left_inv := by
        rintro ⟨_, ⟨γ, rfl⟩⟩
        exact Subtype.ext (SemidirectProduct.ext rfl rfl)
      right_inv _ := rfl
      map_mul' := by
        rintro ⟨_, ⟨γ₁, rfl⟩⟩ ⟨_, ⟨γ₂, rfl⟩⟩
        change (SemidirectProduct.inl γ₁ * SemidirectProduct.inl γ₂ : A).left = γ₁ * γ₂
        rw [← map_mul SemidirectProduct.inl]
        rfl
      continuous_toFun := SemidirectProduct.continuous_left.comp continuous_subtype_val
      continuous_invFun := SemidirectProduct.continuous_inl.subtype_mk _ }
  have hN_0 : IsLAlphaCLI N 0 := (isLAlphaCLI_iff_of_continuousMulEquiv eN 0).mpr hFS_0
  have hN_1 : IsAlphaCLI N 1 := (isAlphaCLI_iff_of_continuousMulEquiv eN 1).mpr hFS_1
  have hsurj : Surjective (SemidirectProduct.rightHom : A →* G) := fun g ↦ ⟨⟨1, g⟩, rfl⟩
  let eqvQ : A ⧸ N ≃* G :=
    QuotientGroup.liftEquiv N hsurj hker.symm
  have heqvQ_cont : Continuous eqvQ := by
    rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
    exact SemidirectProduct.continuous_right
  have heqvQ_symm : Continuous eqvQ.symm := by
    have hcomp : (eqvQ.symm : G → A ⧸ N) = QuotientGroup.mk ∘ SemidirectProduct.inr :=
      funext fun g ↦ by
        apply eqvQ.injective
        rw [eqvQ.apply_symm_apply]
        dsimp only [eqvQ]
        change g =
          QuotientGroup.liftEquiv N hsurj hker.symm (QuotientGroup.mk (SemidirectProduct.inr g))
        rw [QuotientGroup.liftEquiv_mk]
        rfl
    rw [hcomp]
    exact QuotientGroup.continuous_mk.comp SemidirectProduct.continuous_inr
  let eQ : A ⧸ N ≃ₜ* G :=
    { eqvQ with
      continuous_toFun := heqvQ_cont
      continuous_invFun := heqvQ_symm }
  have hQ_proper : IsProperAlphaCLI (A ⧸ N) α :=
    (isProperAlphaCLI_iff_of_continuousMulEquiv eQ α).mpr hG_proper
  have hA_not : ¬ IsAlphaCLI A (1 + α) := by
    rw [Ordinal.one_add_of_omega0_le hωα]
    exact hA_proper.2
  exact ⟨G, hG_le, hG_closed, hG_proper, hA_polish, hA_nonarch, hFS_0, hFS_1,
    N, hN_norm, hN_closed, ⟨eN⟩, hN_0, hN_1, ⟨eQ⟩, hQ_proper, hA_proper, hA_not⟩

/-- Refutation of `DingWangProblem.{0}` via a countable-group semidirect extension with
normal subgroup `N ≃ₜ* FinSupportZ` (`1`-CLI) and quotient `G` (proper $\omega$-CLI). -/
theorem not_dingWangProblem_of_countable_extension : ¬ DingWangProblem.{0} := by
  intro hDW
  rw [dingWangProblem_def] at hDW
  have hω_lt : Ordinal.omega0 < Ordinal.omega 1 := by
    rw [← Ordinal.omega_zero]
    exact Ordinal.omega_lt_omega.mpr zero_lt_one
  have h1_lt : (1 : Ordinal.{0}) < Ordinal.omega 1 :=
    (by rw [← Nat.cast_one]; exact Ordinal.natCast_lt_omega0 1 :
      (1 : Ordinal.{0}) < Ordinal.omega0).trans hω_lt
  obtain ⟨G, hG_le, _, _, hPolish, hNonarch, _, _, N, hN_norm, hN_closed,
      _, _, hN_1, _, hQ_proper, _, hA_not⟩ :=
    exists_properLAlphaCLI_not_alphaCLI_countable_extension le_rfl hω_lt
  exact hA_not (hDW (FinSupportZ ⋊[autPermMulAut hG_le] G) N hN_closed 1 Ordinal.omega0
    h1_lt hω_lt hN_1 hQ_proper.1)

/-- Refutation of `AllisonPanagiotopoulosProblem.{0}` deduced from
`not_dingWangProblem_of_countable_extension`. -/
theorem not_allisonPanagiotopoulosProblem_of_countable_extension :
    ¬ AllisonPanagiotopoulosProblem.{0} :=
  fun hAP ↦ not_dingWangProblem_of_countable_extension
    (allisonPanagiotopoulosProblem_imp_dingWangProblem hAP)

end TransfiniteRealization

end Papers.arxiv_2605_24379
