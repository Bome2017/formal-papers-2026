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

public import Papers.arxiv_2605_24379.RowFiniteEndomorphisms
public import Papers.arxiv_2605_24379.SemidirectPositive

/-!
# The Automorphism Group $\mathrm{Aut}(\mathbb{Z}^\omega)$ and Semidirect CLI Bound

This module formalizes in Lean with standard Lean axioms Section 4.2 of `arXiv:2605.24379v1`:

1. **The topological automorphism group `TopologicalAddAutZOmega`**: continuous additive
   automorphisms $f$ of $\mathbb{Z}^\omega = \mathbb{N} \to \mathbb{Z}$ whose inverse $f^{-1}$ is
   also continuous (`toEnd` and `invEnd` in `TopologicalAddEndZOmega`), equipped with the
   compact-open topology $\mathcal{T}$ induced solely by `toEnd : TopologicalAddAutZOmega →
   TopologicalAddEndZOmega` (not the `Units` product topology on `(toEnd, invEnd)`), together with
   the group homomorphism `autZOmegaMulAut : TopologicalAddAutZOmega →* MulAut (Multiplicative
   (ℕ → ℤ))` and subgroup restrictions `autZOmegaMulAutSubgroup`.
2. **Open subgroups $L_n$ and Proposition 4.5**: the open subgroups `autZOmegaOpenSubgroup n`,
   their compact-open formula `coe_autZOmegaOpenSubgroup_eq_compactOpen` via
   `zOmegaTailCompact n`, the identity neighborhood basis `hasBasis_nhds_one_autZOmega`,
   left/right coset neighborhood bases `hasBasis_nhds_autZOmega_left` and
   `hasBasis_nhds_autZOmega_right`, conjugation absorption
   `conj_mem_autZOmegaOpenSubgroup_of_maxRowSupportBound_le`, topological group structure
   `instIsTopologicalGroupTopologicalAddAutZOmega`, and joint evaluation continuity
   `continuous_eval_topologicalAddAutZOmega` / `continuousAction_autZOmegaMulAut`.
3. **Non-archimedean Polish group structure (Proposition 4.6)**:
   `isDGNB_autZOmegaOpenSubgroup`, `instNonarchimedeanGroupTopologicalAddAutZOmega`, and
   `polishSpace_autZOmega` via the closed embedding $f \mapsto (f, f^{-1})$ into
   `TopologicalAddEndZOmega × TopologicalAddEndZOmega`.
4. **Semidirect product complexity bound (Theorem 4.7)**: for every closed subgroup
   $G \le \mathrm{Aut}(\mathbb{Z}^\omega)$, the semidirect product
   `Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G` is a non-archimedean Polish group,
   and if $G$ is $\alpha$-CLI then $G \ltimes \mathbb{Z}^\omega$ is $(1 + \alpha)$-CLI
   (`isAlphaCLI_semidirectProduct_autZOmega`).

## Main declarations

- `Papers.arxiv_2605_24379.TopologicalAddAutZOmega`,
  `Papers.arxiv_2605_24379.autZOmegaMulAut`,
  `Papers.arxiv_2605_24379.autZOmegaMulAutSubgroup`,
  `Papers.arxiv_2605_24379.TopologicalAddAutZOmega.isInducing_toEnd`,
  `Papers.arxiv_2605_24379.TopologicalAddAutZOmega.isEmbedding_toEnd`.
- `Papers.arxiv_2605_24379.autZOmegaOpenSubgroup`,
  `Papers.arxiv_2605_24379.zOmegaTailCompact`,
  `Papers.arxiv_2605_24379.coe_autZOmegaOpenSubgroup_eq_compactOpen`,
  `Papers.arxiv_2605_24379.hasBasis_nhds_one_autZOmega`,
  `Papers.arxiv_2605_24379.hasBasis_nhds_autZOmega_left`,
  `Papers.arxiv_2605_24379.hasBasis_nhds_autZOmega_right`,
  `Papers.arxiv_2605_24379.instIsTopologicalGroupTopologicalAddAutZOmega`,
  `Papers.arxiv_2605_24379.continuous_eval_topologicalAddAutZOmega`,
  `Papers.arxiv_2605_24379.continuousAction_autZOmegaMulAut`,
  `Papers.arxiv_2605_24379.continuousAction_autZOmegaMulAutSubgroup`.
- `Papers.arxiv_2605_24379.isDGNB_autZOmegaOpenSubgroup`,
  `Papers.arxiv_2605_24379.instNonarchimedeanGroupTopologicalAddAutZOmega`,
  `Papers.arxiv_2605_24379.polishSpace_autZOmega`,
  `Papers.arxiv_2605_24379.instPolishSpaceTopologicalAddAutZOmega`.
- `Papers.arxiv_2605_24379.polishSpace_semidirectProduct_autZOmega`,
  `Papers.arxiv_2605_24379.nonarchimedeanGroup_semidirectProduct_autZOmega`,
  `Papers.arxiv_2605_24379.isAlphaCLI_semidirectProduct_autZOmega`.

## Source correspondence

- `manuV1.tex`, Section 4.2 (lines 886–1003):
  definition of $\mathrm{Aut}(\mathbb{Z}^\omega)$, compact-open topology $\mathcal{T}$, open
  subgroups $L_n$, Proposition 4.5, Proposition 4.6, and the semidirect product theorem for closed
  $\alpha$-CLI subgroups $G \le \mathrm{Aut}(\mathbb{Z}^\omega)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Filter Function Order Set Topology
open scoped Pointwise

/-! ### 1. The Group $\mathrm{Aut}(\mathbb{Z}^\omega)$ and Its Compact-Open Topology -/

section AutZOmegaCarrier

/-- Continuous additive group automorphisms of $\mathbb{Z}^\omega = \mathbb{N} \to \mathbb{Z}$
with continuous inverse, equipped with composition multiplication and the compact-open topology
induced by `toEnd`. -/
structure TopologicalAddAutZOmega where
  /-- Underlying forward continuous additive endomorphism. -/
  toEnd : TopologicalAddEndZOmega
  /-- Underlying inverse continuous additive endomorphism. -/
  invEnd : TopologicalAddEndZOmega
  /-- Left-composition with `invEnd` yields the identity endomorphism. -/
  mul_inv_eq_one : toEnd * invEnd = 1
  /-- Right-composition with `invEnd` yields the identity endomorphism. -/
  inv_mul_eq_one : invEnd * toEnd = 1

private theorem TopologicalAddAutZOmega.invEnd_eq_of_toEnd_eq
    {f g : TopologicalAddAutZOmega} (h : f.toEnd = g.toEnd) : f.invEnd = g.invEnd := by
  calc f.invEnd = 1 * f.invEnd := (one_mul _).symm
    _ = (g.invEnd * g.toEnd) * f.invEnd := by rw [g.inv_mul_eq_one]
    _ = g.invEnd * (f.toEnd * f.invEnd) := by rw [mul_assoc, h]
    _ = g.invEnd * 1 := by rw [f.mul_inv_eq_one]
    _ = g.invEnd := mul_one _

/-- The forgetful map `TopologicalAddAutZOmega.toEnd` is injective. -/
theorem TopologicalAddAutZOmega.toEnd_injective :
    Function.Injective TopologicalAddAutZOmega.toEnd := by
  intro f g h
  have hinv : f.invEnd = g.invEnd := TopologicalAddAutZOmega.invEnd_eq_of_toEnd_eq h
  cases f; cases g; congr

/-- The inverse forgetful map `TopologicalAddAutZOmega.invEnd` is injective. -/
theorem TopologicalAddAutZOmega.invEnd_injective :
    Function.Injective TopologicalAddAutZOmega.invEnd := by
  intro f g h
  apply TopologicalAddAutZOmega.toEnd_injective
  calc f.toEnd = f.toEnd * 1 := (mul_one _).symm
    _ = f.toEnd * (g.invEnd * g.toEnd) := by rw [g.inv_mul_eq_one]
    _ = (f.toEnd * f.invEnd) * g.toEnd := by rw [mul_assoc, h]
    _ = 1 * g.toEnd := by rw [f.mul_inv_eq_one]
    _ = g.toEnd := one_mul _

/-- Coercion and inverse equivalence structure on `TopologicalAddAutZOmega`. -/
instance instEquivLikeTopologicalAddAutZOmega :
    EquivLike TopologicalAddAutZOmega (ℕ → ℤ) (ℕ → ℤ) where
  coe f := f.toEnd
  inv f := f.invEnd
  left_inv f x := by
    rw [← TopologicalAddEndZOmega.mul_apply, f.inv_mul_eq_one, TopologicalAddEndZOmega.one_apply]
  right_inv f x := by
    rw [← TopologicalAddEndZOmega.mul_apply, f.mul_inv_eq_one, TopologicalAddEndZOmega.one_apply]
  coe_injective' f g h _ := TopologicalAddAutZOmega.toEnd_injective (DFunLike.coe_injective h)

/-- Extensionality for `TopologicalAddAutZOmega` by pointwise evaluation on `ℕ → ℤ`. -/
@[ext]
theorem TopologicalAddAutZOmega.ext {f g : TopologicalAddAutZOmega}
    (h : ∀ x : ℕ → ℤ, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `TopologicalAddAutZOmega` acts as additive equivalences of `ℕ → ℤ`. -/
instance instAddEquivClassTopologicalAddAutZOmega :
    AddEquivClass TopologicalAddAutZOmega (ℕ → ℤ) (ℕ → ℤ) where
  map_add f := map_add f.toEnd

/-- Every element of `TopologicalAddAutZOmega` is a continuous self-map of `ℕ → ℤ`. -/
instance instContinuousMapClassTopologicalAddAutZOmega :
    ContinuousMapClass TopologicalAddAutZOmega (ℕ → ℤ) (ℕ → ℤ) where
  map_continuous f := map_continuous f.toEnd

@[simp]
theorem TopologicalAddAutZOmega.coe_toEnd (f : TopologicalAddAutZOmega) :
    ⇑f.toEnd = f := by rfl

@[simp]
theorem TopologicalAddAutZOmega.mk_apply (a b : TopologicalAddEndZOmega)
    (hab : a * b = 1) (hba : b * a = 1) (x : ℕ → ℤ) :
    (TopologicalAddAutZOmega.mk a b hab hba) x = a x := by rfl

/-- Forgetful map sending `f : TopologicalAddAutZOmega` to `C(ℕ → ℤ, ℕ → ℤ)`. -/
def TopologicalAddAutZOmega.toContinuousMap (f : TopologicalAddAutZOmega) : C(ℕ → ℤ, ℕ → ℤ) :=
  f.toEnd.toContinuousMap

theorem TopologicalAddAutZOmega.toContinuousMap_def (f : TopologicalAddAutZOmega) :
    f.toContinuousMap = f.toEnd.toContinuousMap := by rfl

@[simp]
theorem TopologicalAddAutZOmega.coe_toContinuousMap (f : TopologicalAddAutZOmega) :
    ⇑f.toContinuousMap = f := by
  rw [TopologicalAddAutZOmega.toContinuousMap_def, TopologicalAddEndZOmega.coe_toContinuousMap,
    TopologicalAddAutZOmega.coe_toEnd]

/-- Forgetful map `TopologicalAddAutZOmega.toContinuousMap` is injective. -/
theorem TopologicalAddAutZOmega.toContinuousMap_injective :
    Function.Injective TopologicalAddAutZOmega.toContinuousMap :=
  TopologicalAddEndZOmega.toContinuousMap_injective.comp
    TopologicalAddAutZOmega.toEnd_injective

/-- Composition group structure on `TopologicalAddAutZOmega`. -/
instance instGroupTopologicalAddAutZOmega : Group TopologicalAddAutZOmega where
  one := ⟨1, 1, mul_one 1, one_mul 1⟩
  mul f g :=
    ⟨f.toEnd * g.toEnd, g.invEnd * f.invEnd,
      by rw [mul_assoc, ← mul_assoc g.toEnd, g.mul_inv_eq_one, one_mul, f.mul_inv_eq_one],
      by rw [mul_assoc, ← mul_assoc f.invEnd, f.inv_mul_eq_one, one_mul, g.inv_mul_eq_one]⟩
  inv f := ⟨f.invEnd, f.toEnd, f.inv_mul_eq_one, f.mul_inv_eq_one⟩
  mul_assoc _ _ _ := TopologicalAddAutZOmega.toEnd_injective (mul_assoc _ _ _)
  one_mul _ := TopologicalAddAutZOmega.toEnd_injective (one_mul _)
  mul_one _ := TopologicalAddAutZOmega.toEnd_injective (mul_one _)
  inv_mul_cancel f := TopologicalAddAutZOmega.toEnd_injective f.inv_mul_eq_one

@[simp] theorem TopologicalAddAutZOmega.toEnd_one :
    (1 : TopologicalAddAutZOmega).toEnd = 1 := by rfl
@[simp] theorem TopologicalAddAutZOmega.invEnd_one :
    (1 : TopologicalAddAutZOmega).invEnd = 1 := by rfl
@[simp] theorem TopologicalAddAutZOmega.toEnd_mul (f g : TopologicalAddAutZOmega) :
    (f * g).toEnd = f.toEnd * g.toEnd := by rfl
@[simp] theorem TopologicalAddAutZOmega.invEnd_mul (f g : TopologicalAddAutZOmega) :
    (f * g).invEnd = g.invEnd * f.invEnd := by rfl
@[simp] theorem TopologicalAddAutZOmega.toEnd_inv (f : TopologicalAddAutZOmega) :
    f⁻¹.toEnd = f.invEnd := by rfl
@[simp] theorem TopologicalAddAutZOmega.invEnd_inv (f : TopologicalAddAutZOmega) :
    f⁻¹.invEnd = f.toEnd := by rfl
/-- Coercion equality between `f.invEnd` and `f⁻¹`. -/
theorem TopologicalAddAutZOmega.coe_invEnd (f : TopologicalAddAutZOmega) :
    ⇑f.invEnd = ⇑f⁻¹ := by rfl
@[simp] theorem TopologicalAddAutZOmega.invEnd_apply (f : TopologicalAddAutZOmega) (x : ℕ → ℤ) :
    f.invEnd x = f⁻¹ x := by rfl

@[simp] theorem TopologicalAddAutZOmega.one_apply (x : ℕ → ℤ) :
    (1 : TopologicalAddAutZOmega) x = x := TopologicalAddEndZOmega.one_apply x
@[simp] theorem TopologicalAddAutZOmega.mul_apply (f g : TopologicalAddAutZOmega) (x : ℕ → ℤ) :
    (f * g) x = f (g x) := TopologicalAddEndZOmega.mul_apply f.toEnd g.toEnd x

@[simp]
theorem TopologicalAddAutZOmega.apply_inv_apply (f : TopologicalAddAutZOmega) (x : ℕ → ℤ) :
    f (f⁻¹ x) = x := by
  rw [← TopologicalAddAutZOmega.mul_apply, mul_inv_cancel, TopologicalAddAutZOmega.one_apply]

@[simp]
theorem TopologicalAddAutZOmega.inv_apply_apply (f : TopologicalAddAutZOmega) (x : ℕ → ℤ) :
    f⁻¹ (f x) = x := by
  rw [← TopologicalAddAutZOmega.mul_apply, inv_mul_cancel, TopologicalAddAutZOmega.one_apply]

/-- Negation automorphism `-id` on `ℕ → ℤ`, witnessing nontriviality of
`TopologicalAddAutZOmega`. -/
def negOneAutZOmega : TopologicalAddAutZOmega := ⟨-1, -1, by simp, by simp⟩

theorem negOneAutZOmega_def : negOneAutZOmega = ⟨-1, -1, by simp, by simp⟩ := by rfl

@[simp]
theorem negOneAutZOmega_apply (x : ℕ → ℤ) : negOneAutZOmega x = -x := by
  change (-1 : TopologicalAddEndZOmega) x = -x; ext i; simp

/-- `TopologicalAddAutZOmega` is nontrivial (witnessed by `-1`). -/
theorem nontrivial_topologicalAddAutZOmega : Nontrivial TopologicalAddAutZOmega := by
  refine ⟨⟨negOneAutZOmega, 1, fun h ↦ ?_⟩⟩
  have h0 := congrFun (DFunLike.congr_fun h (zOmegaBasisVec 0)) 0
  simp at h0

/-- Nontriviality instance for `TopologicalAddAutZOmega`. -/
instance instNontrivialTopologicalAddAutZOmega : Nontrivial TopologicalAddAutZOmega :=
  nontrivial_topologicalAddAutZOmega

/-- Canonical group homomorphism `TopologicalAddAutZOmega →* MulAut (Multiplicative (ℕ → ℤ))`
acting via `Multiplicative.ofAdd ∘ f ∘ Multiplicative.toAdd`. -/
def autZOmegaMulAut : TopologicalAddAutZOmega →* MulAut (Multiplicative (ℕ → ℤ)) where
  toFun f :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (f⁻¹ x.toAdd)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by simp }
  map_one' := by ext x; simp
  map_mul' f g := by ext x; simp

theorem autZOmegaMulAut_def (f : TopologicalAddAutZOmega) :
    autZOmegaMulAut f =
      { toFun := fun x ↦ Multiplicative.ofAdd (f x.toAdd)
        invFun := fun x ↦ Multiplicative.ofAdd (f⁻¹ x.toAdd)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp
        map_mul' := fun x y ↦ by simp } := by rfl

@[simp] theorem autZOmegaMulAut_apply (f : TopologicalAddAutZOmega)
    (x : Multiplicative (ℕ → ℤ)) :
    autZOmegaMulAut f x = Multiplicative.ofAdd (f x.toAdd) := by rfl

@[simp] theorem autZOmegaMulAut_symm_apply (f : TopologicalAddAutZOmega)
    (x : Multiplicative (ℕ → ℤ)) :
    (autZOmegaMulAut f).symm x = Multiplicative.ofAdd (f⁻¹ x.toAdd) := by rfl

/-- Restriction of `autZOmegaMulAut` to any subgroup `G ≤ TopologicalAddAutZOmega`. -/
def autZOmegaMulAutSubgroup (G : Subgroup TopologicalAddAutZOmega) :
    G →* MulAut (Multiplicative (ℕ → ℤ)) :=
  autZOmegaMulAut.comp G.subtype

theorem autZOmegaMulAutSubgroup_def (G : Subgroup TopologicalAddAutZOmega) :
    autZOmegaMulAutSubgroup G = autZOmegaMulAut.comp G.subtype := by rfl

@[simp]
theorem autZOmegaMulAutSubgroup_apply (G : Subgroup TopologicalAddAutZOmega)
    (g : G) (x : Multiplicative (ℕ → ℤ)) :
    autZOmegaMulAutSubgroup G g x =
      Multiplicative.ofAdd ((g : TopologicalAddAutZOmega) x.toAdd) := by rfl

/-- The compact-open topology $\mathcal{T}$ on `TopologicalAddAutZOmega`, induced solely along
`toEnd : TopologicalAddAutZOmega → TopologicalAddEndZOmega`. -/
instance instTopologicalSpaceTopologicalAddAutZOmega :
    TopologicalSpace TopologicalAddAutZOmega :=
  TopologicalSpace.induced TopologicalAddAutZOmega.toEnd inferInstance

/-- `toEnd` induces the topology on `TopologicalAddAutZOmega`. -/
theorem TopologicalAddAutZOmega.isInducing_toEnd :
    Topology.IsInducing TopologicalAddAutZOmega.toEnd := ⟨rfl⟩

/-- `toEnd` is a topological embedding into `TopologicalAddEndZOmega`. -/
theorem TopologicalAddAutZOmega.isEmbedding_toEnd :
    Topology.IsEmbedding TopologicalAddAutZOmega.toEnd :=
  ⟨TopologicalAddAutZOmega.isInducing_toEnd, TopologicalAddAutZOmega.toEnd_injective⟩

/-- Continuity of the forward forgetful map `TopologicalAddAutZOmega.toEnd`. -/
@[continuity, fun_prop]
theorem TopologicalAddAutZOmega.continuous_toEnd :
    Continuous TopologicalAddAutZOmega.toEnd :=
  TopologicalAddAutZOmega.isInducing_toEnd.continuous

/-- `toContinuousMap` induces the compact-open topology on `TopologicalAddAutZOmega`. -/
theorem TopologicalAddAutZOmega.isInducing_toContinuousMap :
    Topology.IsInducing TopologicalAddAutZOmega.toContinuousMap :=
  TopologicalAddEndZOmega.isInducing_toContinuousMap.comp
    TopologicalAddAutZOmega.isInducing_toEnd

/-- `toContinuousMap` embeds `TopologicalAddAutZOmega` topologically in `C(ℕ → ℤ, ℕ → ℤ)`. -/
theorem TopologicalAddAutZOmega.isEmbedding_toContinuousMap :
    Topology.IsEmbedding TopologicalAddAutZOmega.toContinuousMap :=
  ⟨TopologicalAddAutZOmega.isInducing_toContinuousMap,
   TopologicalAddAutZOmega.toContinuousMap_injective⟩

/-- Continuity of `TopologicalAddAutZOmega.toContinuousMap`. -/
@[continuity, fun_prop]
theorem TopologicalAddAutZOmega.continuous_toContinuousMap :
    Continuous TopologicalAddAutZOmega.toContinuousMap :=
  TopologicalAddAutZOmega.isInducing_toContinuousMap.continuous

/-- `TopologicalAddAutZOmega` is Hausdorff. -/
instance instT2SpaceTopologicalAddAutZOmega : T2Space TopologicalAddAutZOmega :=
  TopologicalAddAutZOmega.isEmbedding_toEnd.t2Space

end AutZOmegaCarrier

/-! ### 2. Open Subgroups $L_n$, Compact-Open Description, and Topological Group Structure -/

section OpenSubgroupsAndProp45

/-- The open subgroup $L_n = \{ f \in \mathrm{Aut}(\mathbb{Z}^\omega) :
f - \mathrm{id} \in \mathrm{End}_n \}$ fixing the first $n$ coordinates. -/
def autZOmegaOpenSubgroup (n : ℕ) : OpenSubgroup TopologicalAddAutZOmega where
  carrier := { f : TopologicalAddAutZOmega | f.toEnd - 1 ∈ endZOmegaAddSubgroup n }
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    have heq : (f * g).toEnd - 1 = (f.toEnd - 1) * g.toEnd + (g.toEnd - 1) := by
      rw [TopologicalAddAutZOmega.toEnd_mul]
      noncomm_ring
    rw [Set.mem_ofPred_eq, heq]
    exact (endZOmegaAddSubgroup n).add_mem
      (mul_mem_endZOmegaAddSubgroup_of_left_mem hf g.toEnd) hg
  inv_mem' {f} hf := by
    have heq : f⁻¹.toEnd - 1 = -((f.toEnd - 1) * f.invEnd) := by
      rw [TopologicalAddAutZOmega.toEnd_inv, sub_mul, one_mul, neg_sub, f.mul_inv_eq_one]
    rw [Set.mem_ofPred_eq, heq]
    exact (endZOmegaAddSubgroup n).neg_mem
      (mul_mem_endZOmegaAddSubgroup_of_left_mem hf f.invEnd)
  isOpen' :=
    (endZOmegaAddSubgroup n).isOpen.preimage
      (TopologicalAddAutZOmega.continuous_toEnd.sub continuous_const)

theorem autZOmegaOpenSubgroup_def (n : ℕ) :
    (autZOmegaOpenSubgroup n : Set TopologicalAddAutZOmega) =
      { f : TopologicalAddAutZOmega | f.toEnd - 1 ∈ endZOmegaAddSubgroup n } := by rfl

@[simp]
theorem mem_autZOmegaOpenSubgroup_iff {n : ℕ} {f : TopologicalAddAutZOmega} :
    f ∈ autZOmegaOpenSubgroup n ↔ f.toEnd - 1 ∈ endZOmegaAddSubgroup n := by rfl

/-- `f ∈ autZOmegaOpenSubgroup n` iff `f` fixes the first `n` coordinates on all inputs. -/
theorem mem_autZOmegaOpenSubgroup_iff_forall {n : ℕ} {f : TopologicalAddAutZOmega} :
    f ∈ autZOmegaOpenSubgroup n ↔ ∀ i < n, ∀ x : ℕ → ℤ, f x i = x i := by
  rw [mem_autZOmegaOpenSubgroup_iff, mem_endZOmegaAddSubgroup_iff]
  refine ⟨fun h i hi x ↦ ?_, fun h i hi x ↦ ?_⟩ <;> simpa [sub_eq_zero] using h i hi x

/-- Matrix-entry characterization of membership in `autZOmegaOpenSubgroup n`. -/
theorem mem_autZOmegaOpenSubgroup_iff_endMatrixEntry {n : ℕ} {f : TopologicalAddAutZOmega} :
    f ∈ autZOmegaOpenSubgroup n ↔
      ∀ i < n, ∀ j : ℕ, endMatrixEntry f.toEnd i j = if i = j then 1 else 0 := by
  rw [mem_autZOmegaOpenSubgroup_iff, mem_endZOmegaAddSubgroup_iff_endMatrixEntry]
  refine ⟨fun h i hi j ↦ ?_, fun h i hi j ↦ ?_⟩ <;> simpa [sub_eq_zero] using h i hi j

@[simp]
theorem autZOmegaOpenSubgroup_zero : autZOmegaOpenSubgroup 0 = ⊤ := by ext f; simp

/-- The open subgroup sequence `autZOmegaOpenSubgroup` is antitone. -/
theorem antitone_autZOmegaOpenSubgroup : Antitone autZOmegaOpenSubgroup :=
  fun _ _ hmn _ hf ↦ antitone_endZOmegaAddSubgroup hmn hf

/-- Elements of `autZOmegaOpenSubgroup n` displace vectors into `zOmegaAddSubgroup n`. -/
theorem apply_sub_mem_zOmegaAddSubgroup_of_mem {n : ℕ} {f : TopologicalAddAutZOmega}
    (hf : f ∈ autZOmegaOpenSubgroup n) (x : ℕ → ℤ) :
    f x - x ∈ zOmegaAddSubgroup n := by
  rw [mem_zOmegaAddSubgroup_iff]
  intro i hi
  simp [mem_autZOmegaOpenSubgroup_iff_forall.mp hf i hi x]

/-- Compact tail set
$K_n = \{0\} \cup \{e_{n + k} : k \in \mathbb{N}\} \subseteq \mathbb{Z}^\omega$ used in the
compact-open presentation of `autZOmegaOpenSubgroup n`. -/
def zOmegaTailCompact (n : ℕ) : Set (ℕ → ℤ) :=
  insert 0 (Set.range fun k : ℕ ↦ zOmegaBasisVec (n + k))

theorem zOmegaTailCompact_def (n : ℕ) :
    zOmegaTailCompact n = insert 0 (Set.range fun k : ℕ ↦ zOmegaBasisVec (n + k)) := by rfl

@[simp]
theorem mem_zOmegaTailCompact_iff {n : ℕ} {x : ℕ → ℤ} :
    x ∈ zOmegaTailCompact n ↔ x = 0 ∨ ∃ k : ℕ, zOmegaBasisVec (n + k) = x := by rfl

/-- Each tail set `zOmegaTailCompact n` is compact in `ℕ → ℤ`. -/
theorem isCompact_zOmegaTailCompact (n : ℕ) : IsCompact (zOmegaTailCompact n) := by
  have hshift : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  exact (tendsto_zOmegaBasisVec_atTop.comp hshift).isCompact_insert_range

/-- Explicit compact-open presentation of `autZOmegaOpenSubgroup n` in terms of
`zOmegaBasisVec i` ($i < n$) and `zOmegaTailCompact n`. -/
theorem coe_autZOmegaOpenSubgroup_eq_compactOpen (n : ℕ) :
    (autZOmegaOpenSubgroup n : Set TopologicalAddAutZOmega) =
      (⋂ i < n,
        { f : TopologicalAddAutZOmega |
          f (zOmegaBasisVec i) - zOmegaBasisVec i ∈ zOmegaAddSubgroup n }) ∩
        { f : TopologicalAddAutZOmega |
          MapsTo f (zOmegaTailCompact n) (zOmegaAddSubgroup n) } := by
  ext f
  simp only [SetLike.mem_coe, mem_autZOmegaOpenSubgroup_iff_endMatrixEntry, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_ofPred_eq, Set.MapsTo, mem_zOmegaAddSubgroup_iff]
  refine ⟨fun hf ↦ ⟨fun j hj i hi ↦ ?_, fun x hx i hi ↦ ?_⟩, fun ⟨hhead, htail⟩ i hi j ↦ ?_⟩
  · have h := hf i hi j
    rw [endMatrixEntry_def, TopologicalAddAutZOmega.coe_toEnd] at h
    simp [h, zOmegaBasisVec_apply]
  · rcases mem_zOmegaTailCompact_iff.mp hx with rfl | ⟨k, rfl⟩
    · simp
    · have h := hf i hi (n + k)
      rw [endMatrixEntry_def, TopologicalAddAutZOmega.coe_toEnd] at h
      have hne : i ≠ n + k := by omega
      simpa [hne] using h
  · rw [endMatrixEntry_def, TopologicalAddAutZOmega.coe_toEnd]
    by_cases hj : j < n
    · have h := hhead j hj i hi
      simp only [Pi.sub_apply] at h
      rw [sub_eq_zero.mp h, zOmegaBasisVec_apply]
    · have hmem : zOmegaBasisVec j ∈ zOmegaTailCompact n :=
        Or.inr ⟨j - n, by dsimp; rw [Nat.add_sub_of_le (Nat.le_of_not_lt hj)]⟩
      have h0 : f (zOmegaBasisVec j) i = 0 := htail hmem i hi
      have hne : i ≠ j := by omega
      simp [h0, hne]

/-- The open subgroups `autZOmegaOpenSubgroup n` form a neighborhood basis of `1` in
`TopologicalAddAutZOmega`. -/
theorem hasBasis_nhds_one_autZOmega :
    (𝓝 (1 : TopologicalAddAutZOmega)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (autZOmegaOpenSubgroup n : Set TopologicalAddAutZOmega)) := by
  rw [TopologicalAddAutZOmega.isInducing_toEnd.nhds_eq_comap, TopologicalAddAutZOmega.toEnd_one]
  refine ((hasBasis_nhds_topologicalAddEndZOmega 1).comap
    TopologicalAddAutZOmega.toEnd).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
  ext f
  simp

private theorem hasBasis_nhds_autZOmega_end (b₀ : TopologicalAddAutZOmega) :
    (𝓝 b₀).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦
        { a : TopologicalAddAutZOmega | a.toEnd - b₀.toEnd ∈ endZOmegaAddSubgroup n }) := by
  rw [TopologicalAddAutZOmega.isInducing_toEnd.nhds_eq_comap]
  exact (hasBasis_nhds_topologicalAddEndZOmega b₀.toEnd).comap TopologicalAddAutZOmega.toEnd

/-- Conjugation absorption: if `maxRowSupportBound n g.toEnd ≤ p`, then conjugating any
element of `autZOmegaOpenSubgroup p` by `g` lands in `autZOmegaOpenSubgroup n`. -/
theorem conj_mem_autZOmegaOpenSubgroup_of_maxRowSupportBound_le (g : TopologicalAddAutZOmega)
    {n p : ℕ} (hgp : maxRowSupportBound n g.toEnd ≤ p) {b : TopologicalAddAutZOmega}
    (hb : b ∈ autZOmegaOpenSubgroup p) :
    g * b * g⁻¹ ∈ autZOmegaOpenSubgroup n := by
  rw [mem_autZOmegaOpenSubgroup_iff] at hb ⊢
  have heq : (g * b * g⁻¹).toEnd - 1 = g.toEnd * (b.toEnd - 1) * g.invEnd := by
    rw [TopologicalAddAutZOmega.toEnd_mul, TopologicalAddAutZOmega.toEnd_mul,
      TopologicalAddAutZOmega.toEnd_inv, mul_sub, sub_mul, mul_one, g.mul_inv_eq_one]
  rw [heq]
  have hleft : g.toEnd * (b.toEnd - 1) ∈ endZOmegaAddSubgroup n :=
    forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr hgp (b.toEnd - 1) hb
  exact mul_mem_endZOmegaAddSubgroup_of_left_mem hleft g.invEnd

/-- Specialization of conjugation absorption at `M := max n (maxRowSupportBound n g.toEnd)`. -/
theorem conj_mem_autZOmegaOpenSubgroup (g : TopologicalAddAutZOmega) (n : ℕ)
    {b : TopologicalAddAutZOmega}
    (hb : b ∈ autZOmegaOpenSubgroup (max n (maxRowSupportBound n g.toEnd))) :
    g * b * g⁻¹ ∈ autZOmegaOpenSubgroup n :=
  conj_mem_autZOmegaOpenSubgroup_of_maxRowSupportBound_le g
    (le_max_right n (maxRowSupportBound n g.toEnd)) hb

/-- Left cosets `{ a | b₀⁻¹ * a ∈ autZOmegaOpenSubgroup n }` form a neighborhood basis of
`b₀` in `TopologicalAddAutZOmega`. -/
theorem hasBasis_nhds_autZOmega_left (b₀ : TopologicalAddAutZOmega) :
    (𝓝 b₀).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ { a : TopologicalAddAutZOmega | b₀⁻¹ * a ∈ autZOmegaOpenSubgroup n }) := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
  · obtain ⟨n, -, hnS⟩ := (hasBasis_nhds_autZOmega_end b₀).mem_iff.mp hS
    refine ⟨maxRowSupportBound n b₀.toEnd, trivial, fun a ha ↦ hnS ?_⟩
    rw [Set.mem_ofPred_eq, mem_autZOmegaOpenSubgroup_iff] at ha
    have heq : a.toEnd - b₀.toEnd = b₀.toEnd * ((b₀⁻¹ * a).toEnd - 1) := by
      rw [TopologicalAddAutZOmega.toEnd_mul, TopologicalAddAutZOmega.toEnd_inv, mul_sub, mul_one,
        ← mul_assoc, b₀.mul_inv_eq_one, one_mul]
    rw [Set.mem_ofPred_eq, heq]
    exact forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr le_rfl _ ha
  · refine mem_of_superset ((hasBasis_nhds_autZOmega_end b₀).mem_of_mem
      (i := maxRowSupportBound n b₀.invEnd) trivial) fun a ha ↦ hn ?_
    rw [Set.mem_ofPred_eq] at ha
    have heq : (b₀⁻¹ * a).toEnd - 1 = b₀.invEnd * (a.toEnd - b₀.toEnd) := by
      rw [TopologicalAddAutZOmega.toEnd_mul, TopologicalAddAutZOmega.toEnd_inv, mul_sub,
        b₀.inv_mul_eq_one]
    change b₀⁻¹ * a ∈ autZOmegaOpenSubgroup n
    rw [mem_autZOmegaOpenSubgroup_iff, heq]
    exact forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr le_rfl _ ha

/-- Right cosets `{ a | a * b₀⁻¹ ∈ autZOmegaOpenSubgroup n }` form a neighborhood basis of
`b₀` in `TopologicalAddAutZOmega`. -/
theorem hasBasis_nhds_autZOmega_right (b₀ : TopologicalAddAutZOmega) :
    (𝓝 b₀).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ { a : TopologicalAddAutZOmega | a * b₀⁻¹ ∈ autZOmegaOpenSubgroup n }) := by
  refine (hasBasis_nhds_autZOmega_end b₀).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
  ext a
  simp only [Set.mem_ofPred_eq, mem_autZOmegaOpenSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : (a * b₀⁻¹).toEnd - 1 = (a.toEnd - b₀.toEnd) * b₀.invEnd := by
      rw [TopologicalAddAutZOmega.toEnd_mul, TopologicalAddAutZOmega.toEnd_inv, sub_mul,
        b₀.mul_inv_eq_one]
    rw [heq]
    exact mul_mem_endZOmegaAddSubgroup_of_left_mem h b₀.invEnd
  · have heq : a.toEnd - b₀.toEnd = ((a * b₀⁻¹).toEnd - 1) * b₀.toEnd := by
      rw [TopologicalAddAutZOmega.toEnd_mul, TopologicalAddAutZOmega.toEnd_inv, sub_mul, one_mul,
        mul_assoc, b₀.inv_mul_eq_one, mul_one]
    rw [heq]
    exact mul_mem_endZOmegaAddSubgroup_of_left_mem h b₀.toEnd

private theorem continuous_div_topologicalAddAutZOmega :
    Continuous (fun p : TopologicalAddAutZOmega × TopologicalAddAutZOmega ↦ p.1 * p.2⁻¹) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, f₀⟩
  rw [ContinuousAt, nhds_prod_eq,
    ((hasBasis_nhds_autZOmega_right g₀).prod
      (hasBasis_nhds_autZOmega_left f₀)).tendsto_iff
      (hasBasis_nhds_autZOmega_right (g₀ * f₀⁻¹))]
  rintro n -
  let M : ℕ := max n (maxRowSupportBound n g₀.toEnd)
  refine ⟨(n, M), ⟨trivial, trivial⟩, fun ⟨g, f⟩ ⟨hg, hf⟩ ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hg hf ⊢
  have hfinv : f⁻¹ * f₀ ∈ autZOmegaOpenSubgroup M := by
    have h := (autZOmegaOpenSubgroup M).toSubgroup.inv_mem hf
    simpa [mul_inv_rev] using h
  have hconj : g₀ * (f⁻¹ * f₀) * g₀⁻¹ ∈ autZOmegaOpenSubgroup n :=
    conj_mem_autZOmegaOpenSubgroup g₀ n hfinv
  have heq : (g * f⁻¹) * (g₀ * f₀⁻¹)⁻¹ = (g * g₀⁻¹) * (g₀ * (f⁻¹ * f₀) * g₀⁻¹) := by group
  rw [heq]
  exact (autZOmegaOpenSubgroup n).toSubgroup.mul_mem hg hconj

/-- Inversion on `TopologicalAddAutZOmega` is continuous. -/
instance instContinuousInvTopologicalAddAutZOmega : ContinuousInv TopologicalAddAutZOmega where
  continuous_inv := by
    have h : (fun a : TopologicalAddAutZOmega ↦ a⁻¹) =
        fun a ↦ (1 : TopologicalAddAutZOmega) * a⁻¹ := by ext a; rw [one_mul]
    rw [h]
    exact continuous_div_topologicalAddAutZOmega.comp (continuous_const.prodMk continuous_id)

/-- Multiplication on `TopologicalAddAutZOmega` is jointly continuous. -/
instance instContinuousMulTopologicalAddAutZOmega : ContinuousMul TopologicalAddAutZOmega where
  continuous_mul := by
    have h : (fun p : TopologicalAddAutZOmega × TopologicalAddAutZOmega ↦ p.1 * p.2) =
        fun p ↦ p.1 * (p.2⁻¹)⁻¹ := by ext p; simp
    rw [h]
    exact continuous_div_topologicalAddAutZOmega.comp
      (continuous_fst.prodMk (continuous_inv.comp continuous_snd))

/-- `TopologicalAddAutZOmega` is a topological group under the compact-open topology. -/
instance instIsTopologicalGroupTopologicalAddAutZOmega :
    IsTopologicalGroup TopologicalAddAutZOmega where

/-- Continuity of `TopologicalAddAutZOmega.invEnd`. -/
@[continuity, fun_prop]
theorem TopologicalAddAutZOmega.continuous_invEnd :
    Continuous TopologicalAddAutZOmega.invEnd :=
  TopologicalAddAutZOmega.continuous_toEnd.comp continuous_inv

/-- Evaluation `(f, x) ↦ f x` from `TopologicalAddAutZOmega × (ℕ → ℤ)` to `ℕ → ℤ` is jointly
continuous. -/
theorem continuous_eval_topologicalAddAutZOmega :
    Continuous (fun q : TopologicalAddAutZOmega × (ℕ → ℤ) ↦ q.1 q.2) :=
  continuous_eval_topologicalAddEndZOmega.comp
    (TopologicalAddAutZOmega.continuous_toEnd.prodMap continuous_id)

/-- The canonical action `autZOmegaMulAut` on `Multiplicative (ℕ → ℤ)` is jointly continuous. -/
theorem continuousAction_autZOmegaMulAut :
    SemidirectProduct.ContinuousAction autZOmegaMulAut where
  continuous_apply :=
    continuous_ofAdd.comp
      (continuous_eval_topologicalAddAutZOmega.comp (continuous_id.prodMap continuous_toAdd))

/-- Scoped continuous-action instance for `autZOmegaMulAut`. -/
scoped instance instContinuousActionAutZOmegaMulAut :
    SemidirectProduct.ContinuousAction autZOmegaMulAut :=
  continuousAction_autZOmegaMulAut

/-- For every subgroup `G ≤ TopologicalAddAutZOmega`, the restricted action
`autZOmegaMulAutSubgroup G` on `Multiplicative (ℕ → ℤ)` is jointly continuous. -/
theorem continuousAction_autZOmegaMulAutSubgroup (G : Subgroup TopologicalAddAutZOmega) :
    SemidirectProduct.ContinuousAction (autZOmegaMulAutSubgroup G) where
  continuous_apply :=
    continuous_ofAdd.comp
      (continuous_eval_topologicalAddAutZOmega.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_toAdd.comp continuous_snd)))

/-- Scoped continuous-action instance for `autZOmegaMulAutSubgroup G`. -/
scoped instance instContinuousActionAutZOmegaMulAutSubgroup
    (G : Subgroup TopologicalAddAutZOmega) :
    SemidirectProduct.ContinuousAction (autZOmegaMulAutSubgroup G) :=
  continuousAction_autZOmegaMulAutSubgroup G

end OpenSubgroupsAndProp45

/-! ### 3. Non-Archimedean Polish Group Structure on $\mathrm{Aut}(\mathbb{Z}^\omega)$ -/

section NonarchimedeanPolish

/-- `autZOmegaOpenSubgroup` is a decreasing group neighborhood basis of
`TopologicalAddAutZOmega`. -/
theorem isDGNB_autZOmegaOpenSubgroup : IsDGNB autZOmegaOpenSubgroup where
  zero_eq_top := autZOmegaOpenSubgroup_zero
  antitone := antitone_autZOmegaOpenSubgroup
  hasBasis := hasBasis_nhds_one_autZOmega

/-- `TopologicalAddAutZOmega` is a non-archimedean topological group. -/
instance instNonarchimedeanGroupTopologicalAddAutZOmega :
    NonarchimedeanGroup TopologicalAddAutZOmega where
  is_nonarchimedean U hU := by
    obtain ⟨n, hn⟩ := isDGNB_autZOmegaOpenSubgroup.exists_subset hU
    exact ⟨autZOmegaOpenSubgroup n, hn⟩

/-- Explicit non-archimedean group witness for `TopologicalAddAutZOmega`. -/
theorem nonarchimedeanGroup_topologicalAddAutZOmega :
    NonarchimedeanGroup TopologicalAddAutZOmega :=
  instNonarchimedeanGroupTopologicalAddAutZOmega

/-- `TopologicalAddAutZOmega` with the compact-open topology is a Polish space, witnessed by the
closed embedding $f \mapsto (f, f^{-1})$ into
`TopologicalAddEndZOmega × TopologicalAddEndZOmega`. -/
theorem polishSpace_autZOmega : PolishSpace TopologicalAddAutZOmega := by
  let ι : TopologicalAddAutZOmega → TopologicalAddEndZOmega × TopologicalAddEndZOmega :=
    fun f ↦ (f.toEnd, f⁻¹.toEnd)
  have hι_cont : Continuous ι :=
    TopologicalAddAutZOmega.continuous_toEnd.prodMk
      (TopologicalAddAutZOmega.continuous_toEnd.comp continuous_inv)
  have hι_ind : Topology.IsInducing ι :=
    Topology.IsInducing.of_comp hι_cont continuous_fst TopologicalAddAutZOmega.isInducing_toEnd
  have hι_inj : Function.Injective ι := fun f g h ↦
    TopologicalAddAutZOmega.toEnd_injective (Prod.ext_iff.mp h).1
  have hrange : Set.range ι =
      { p : TopologicalAddEndZOmega × TopologicalAddEndZOmega |
        p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 } := by
    ext ⟨a, b⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, ι, Prod.ext_iff]
    refine ⟨?_, fun ⟨hab, hba⟩ ↦ ⟨⟨a, b, hab, hba⟩, rfl, rfl⟩⟩
    rintro ⟨f, rfl, rfl⟩
    exact ⟨f.mul_inv_eq_one, f.inv_mul_eq_one⟩
  have hclosed : IsClosed (Set.range ι) := by
    rw [hrange]
    exact ((isClosed_singleton (x := (1 : TopologicalAddEndZOmega))).preimage
      (continuous_fst.mul continuous_snd)).inter
      ((isClosed_singleton (x := (1 : TopologicalAddEndZOmega))).preimage
        (continuous_snd.mul continuous_fst))
  exact (⟨⟨hι_ind, hι_inj⟩, hclosed⟩ : Topology.IsClosedEmbedding ι).polishSpace

/-- `TopologicalAddAutZOmega` is a Polish space. -/
instance instPolishSpaceTopologicalAddAutZOmega : PolishSpace TopologicalAddAutZOmega :=
  polishSpace_autZOmega

end NonarchimedeanPolish

/-! ### 4. Semidirect Products with Closed $\alpha$-CLI Subgroups -/

section SemidirectAutZOmega

/-- For every closed subgroup `G ≤ TopologicalAddAutZOmega`, the semidirect product
`Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G` is a Polish space. -/
theorem polishSpace_semidirectProduct_autZOmega (G : Subgroup TopologicalAddAutZOmega)
    (hG_closed : IsClosed (G : Set TopologicalAddAutZOmega)) :
    PolishSpace (Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G) := by
  have _ : PolishSpace (Multiplicative (ℕ → ℤ)) := polishSpace_multiplicative_zOmega
  have _ : PolishSpace G := hG_closed.polishSpace
  exact polishSpace_semidirectProduct (Multiplicative (ℕ → ℤ)) G (autZOmegaMulAutSubgroup G)

/-- For every subgroup `G ≤ TopologicalAddAutZOmega`, the semidirect product
`Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G` is a non-archimedean topological group. -/
theorem nonarchimedeanGroup_semidirectProduct_autZOmega (G : Subgroup TopologicalAddAutZOmega) :
    NonarchimedeanGroup (Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G) := by
  have _ : NonarchimedeanGroup (Multiplicative (ℕ → ℤ)) :=
    nonarchimedeanGroup_multiplicative_zOmega
  have _ : SemidirectProduct.ContinuousAction (autZOmegaMulAutSubgroup G) :=
    continuousAction_autZOmegaMulAutSubgroup G
  exact nonarchimedeanGroup_semidirectProduct (Multiplicative (ℕ → ℤ)) G
    (autZOmegaMulAutSubgroup G)

private theorem autZOmega_sub_mem_zOmegaOpenSubgroup {n : ℕ}
    {f : TopologicalAddAutZOmega} (hf : f ∈ autZOmegaOpenSubgroup n)
    (y : Multiplicative (ℕ → ℤ)) :
    y⁻¹ * autZOmegaMulAut f y ∈ zOmegaOpenSubgroup n := by
  rw [mem_zOmegaOpenSubgroup_iff]
  intro i hi
  simp only [toAdd_mul, toAdd_inv, autZOmegaMulAut_apply, toAdd_ofAdd, Pi.add_apply,
    Pi.neg_apply]
  rw [mem_autZOmegaOpenSubgroup_iff_forall.mp hf i hi y.toAdd, neg_add_cancel]

/-- If `G ≤ TopologicalAddAutZOmega` is a closed $\alpha$-CLI subgroup, then the semidirect
product `Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G` is $(1 + \alpha)$-CLI. -/
theorem isAlphaCLI_semidirectProduct_autZOmega {G : Subgroup TopologicalAddAutZOmega}
    (hG_closed : IsClosed (G : Set TopologicalAddAutZOmega)) {α : Ordinal.{0}}
    (hG_CLI : IsAlphaCLI G α) :
    IsAlphaCLI (Multiplicative (ℕ → ℤ) ⋊[autZOmegaMulAutSubgroup G] G) (1 + α) := by
  have _ : PolishSpace G := hG_closed.polishSpace
  have _ : PolishSpace (Multiplicative (ℕ → ℤ)) := polishSpace_multiplicative_zOmega
  have _ : NonarchimedeanGroup (Multiplicative (ℕ → ℤ)) :=
    nonarchimedeanGroup_multiplicative_zOmega
  have _ : SemidirectProduct.ContinuousAction (autZOmegaMulAutSubgroup G) :=
    continuousAction_autZOmegaMulAutSubgroup G
  let ρ := autZOmegaMulAutSubgroup G
  let G_seq : ℕ → OpenSubgroup G :=
    fun n ↦ (autZOmegaOpenSubgroup n).comap G.subtype continuous_subtype_val
  have hG : IsDGNB G_seq := isDGNB_autZOmegaOpenSubgroup.comap_subgroup G
  let H_seq : ℕ → OpenSubgroup (Multiplicative (ℕ → ℤ)) := zOmegaOpenSubgroup
  have hH : IsDGNB H_seq := isDGNB_zOmegaOpenSubgroup
  have hinv : ∀ (n : ℕ), ∀ f ∈ G_seq n, ∀ y ∈ H_seq n, ρ f y ∈ H_seq n := by
    intro n f hf y hy
    rw [mem_zOmegaOpenSubgroup_iff] at hy ⊢
    intro i hi
    have hf' : (f : TopologicalAddAutZOmega) ∈ autZOmegaOpenSubgroup n := hf
    change ((f : TopologicalAddAutZOmega) y.toAdd) i = 0
    rw [mem_autZOmegaOpenSubgroup_iff_forall.mp hf' i hi y.toAdd]
    exact hy i hi
  let A_seq : ℕ → OpenSubgroup (Multiplicative (ℕ → ℤ) ⋊[ρ] G) :=
    fun n ↦ semidirectProductOpenSubgroup ρ (H_seq n) (G_seq n) (hinv n)
  have hA : IsDGNB A_seq := isDGNB_semidirectProductOpenSubgroup ρ hH hG hinv
  have hcond : ∀ (n : ℕ) (f : G), f ∈ G_seq n →
      ∀ y : Multiplicative (ℕ → ℤ),
        (ρ f) '' (y • (H_seq n : Set (Multiplicative (ℕ → ℤ)))) =
          y • (H_seq n : Set (Multiplicative (ℕ → ℤ))) := by
    intro n f hf y
    have hf_diff : y⁻¹ * ρ f y ∈ H_seq n := autZOmega_sub_mem_zOmegaOpenSubgroup hf y
    ext z
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨(y⁻¹ * ρ f y) * ρ f h,
        (H_seq n).toSubgroup.mul_mem hf_diff (hinv n f hf h hh), ?_⟩
      change y * (y⁻¹ * ρ f y * ρ f h) = ρ f (y * h)
      rw [map_mul, ← mul_assoc, mul_inv_cancel_left]
    · rintro ⟨h, hh, rfl⟩
      have hfinv : f⁻¹ ∈ G_seq n := (G_seq n).toSubgroup.inv_mem hf
      have hfinv_diff : y⁻¹ * ρ f⁻¹ y ∈ H_seq n := autZOmega_sub_mem_zOmegaOpenSubgroup hfinv y
      have hk : (y⁻¹ * ρ f⁻¹ y) * ρ f⁻¹ h ∈ H_seq n :=
        (H_seq n).toSubgroup.mul_mem hfinv_diff (hinv n f⁻¹ hfinv h hh)
      refine ⟨y * ((y⁻¹ * ρ f⁻¹ y) * ρ f⁻¹ h), ⟨_, hk, rfl⟩, ?_⟩
      change ρ f (y * ((y⁻¹ * ρ f⁻¹ y) * ρ f⁻¹ h)) = y * h
      simp only [map_mul, map_inv, MulAut.apply_inv_self, mul_assoc, mul_inv_cancel_left]
  exact isAlphaCLI_semidirectProduct G_seq hG H_seq hH A_seq hA
    (fun _ _ ↦ mem_semidirectProductOpenSubgroup_iff) hcond hG_CLI isAlphaCLI_one_zOmega

end SemidirectAutZOmega

end Papers.arxiv_2605_24379
