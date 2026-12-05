module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2611_20987.SubgroupsOP

/-!
# The Monoid of Orientation-Preserving or Orientation-Reversing Mappings on a Chain

Formalization of Section 5 (`lines 1076–1249`) of P. M. Catarino and P. M. Higgins,
*The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.orientationReversingSet`, `Papers.arxiv_2611_20987.reflectionMap`,
  `Papers.arxiv_2611_20987.gammaRight`, `Papers.arxiv_2611_20987.gammaLeft`: the set
  $\mathrm{OR}_n$ of orientation-reversing transformations on `Fin n`, the order-reversing
  reflection $\gamma$, and the right/left reflection involutions $\Gamma_r, \Gamma_l$.
- `Papers.arxiv_2611_20987.gammaRight_involutive`, `Papers.arxiv_2611_20987.gammaLeft_involutive`,
  `Papers.arxiv_2611_20987.bijOn_gammaRight_orientationPreserving_orientationReversing`,
  `Papers.arxiv_2611_20987.bijOn_gammaLeft_orientationPreserving_orientationReversing`, and
  set-product identities: involution and coset-like multiplication laws relating $\mathrm{OP}_n$ and
  $\mathrm{OR}_n$.
- `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid`: the submonoid
  $P_n = \mathrm{OP}_n \cup \mathrm{OR}_n$ of `(Function.End (Fin n))ᵐᵒᵖ`.
- `Papers.arxiv_2611_20987.inter_orientationPreservingMonoid_orientationReversingSet`,
  `Papers.arxiv_2611_20987.natCard_inter_orientationPreserving_orientationReversing`:
  characterization and size $n + 2\binom{n}{2}^2$ of $\mathrm{OP}_n \cap \mathrm{OR}_n$.
- `Papers.arxiv_2611_20987.natCard_orientationReversingSet`,
  `Papers.arxiv_2611_20987.natCard_orientationPreservingOrReversingMonoid`,
  `Papers.arxiv_2611_20987.natCard_orientationPreservingOrReversingMonoid_rat`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_eq_top_of_le_three`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_four_ne_top`: cardinality of
  $P_n$, closed rational formula, and equality $P_n = T_n$ for $n \le 3$ vs.\ strict inclusion for
  $n = 4$.
- `Papers.arxiv_2611_20987.isRegular_orientationPreservingOrReversingMonoid`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenR_iff_ker_eq`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenL_iff_range_eq`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenH_iff`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenD_eq_greenJ`,
  `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenD_iff_card_range_eq`:
  regularity and Green's relations on $P_n$.
- `Papers.arxiv_2611_20987.natCard_greenHClass_orientationPreservingOrReversingMonoid`,
  `Papers.arxiv_2611_20987.maximalSubgroupMulEquivDihedralGroup`,
  `Papers.arxiv_2611_20987.nonempty_maximalSubgroup_mulEquiv_dihedralGroup`: sizes of
  $\mathcal{H}$-classes of rank $t \ge 3$ ($|H_\alpha| = 2t$) and isomorphism of maximal subgroups
  in $D_t^{P_n}$ with the dihedral group $D_t$.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 5 (`lines 1079–1091`): `Papers.arxiv_2611_20987.orientationReversingSet`,
    `Papers.arxiv_2611_20987.reflectionMap`, `Papers.arxiv_2611_20987.gammaRight`,
    `Papers.arxiv_2611_20987.gammaLeft`.
  - Section 5 (`lines 1093–1096`, Lemma 5.1):
    `Papers.arxiv_2611_20987.gammaRight_involutive`,
    `Papers.arxiv_2611_20987.gammaLeft_involutive`,
    `Papers.arxiv_2611_20987.bijOn_gammaRight_orientationPreserving_orientationReversing`,
    `Papers.arxiv_2611_20987.bijOn_gammaRight_orientationReversing_orientationPreserving`,
    `Papers.arxiv_2611_20987.bijOn_gammaLeft_orientationPreserving_orientationReversing`,
    `Papers.arxiv_2611_20987.bijOn_gammaLeft_orientationReversing_orientationPreserving`.
  - Section 5 (`lines 1098–1103`, Corollary 5.2):
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_mul_orientationReversingSet`,
    `Papers.arxiv_2611_20987.orientationReversingSet_mul_orientationPreservingMonoid`,
    `Papers.arxiv_2611_20987.orientationReversingSet_mul_orientationReversingSet`,
    `Papers.arxiv_2611_20987.orientationPreservingMonoid_mul_orientationPreservingMonoid`.
  - Section 5 (`lines 1105–1110`, Theorem 5.3):
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid`.
  - Section 5 (`lines 1112–1116`, `\label{lem:5.4}`):
    `Papers.arxiv_2611_20987.inter_orientationPreservingMonoid_orientationReversingSet`,
    `Papers.arxiv_2611_20987.natCard_inter_orientationPreserving_orientationReversing`.
  - Section 5 (`lines 1118–1139`, Theorem 5.5 and Remark):
    `Papers.arxiv_2611_20987.natCard_orientationReversingSet`,
    `Papers.arxiv_2611_20987.natCard_orientationPreservingOrReversingMonoid`,
    `Papers.arxiv_2611_20987.natCard_orientationPreservingOrReversingMonoid_rat`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_eq_top_of_le_three`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_four_ne_top`.
  - Section 5 (`lines 1141–1154`, Theorem 5.6 and Remark):
    `Papers.arxiv_2611_20987.isRegular_orientationPreservingOrReversingMonoid`,
    `Papers.arxiv_2611_20987.isRegularSubsemigroup_orientationPreservingOrReversingMonoid`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenLLE_iff_range_subset`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenRLE_iff_ker_le`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenR_iff_ker_eq`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenL_iff_range_eq`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenH_iff`,
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenD_eq_greenJ`.
  - Section 5 (`lines 1156–1177`, Lemma 5.7):
    `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid_greenD_iff_card_range_eq`.
  - Section 5 (`lines 1179–1202`, Lemma 5.8):
    `Papers.arxiv_2611_20987.natCard_greenHClass_orientationPreservingOrReversingMonoid`.
  - Section 5 (`lines 1204–1249`, Theorem 5.9):
    `Papers.arxiv_2611_20987.maximalSubgroupMulEquivDihedralGroup`,
    `Papers.arxiv_2611_20987.nonempty_maximalSubgroup_mulEquiv_dihedralGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

open Semigroup hiding IsRegular

section ReflectionAndInvolutions

/-- The set $\mathrm{OR}_n$ of orientation-reversing self-mappings on `Fin n`, consisting of all
$\alpha \in (Function.End (Fin n))^{op}$ whose sequence $(\alpha(0), \dots, \alpha(n-1))$ is
anti-cyclic. -/
def orientationReversingSet (n : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  {α | IsAntiCyclicSeq α.unop}

/-- Definitional unfolding of `Papers.arxiv_2611_20987.orientationReversingSet`. -/
lemma orientationReversingSet_def (n : ℕ) :
    orientationReversingSet n = {α | IsAntiCyclicSeq α.unop} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.orientationReversingSet`. -/
@[simp, grind =] theorem mem_orientationReversingSet_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ orientationReversingSet n ↔ IsAntiCyclicSeq α.unop :=
  Iff.rfl

/-- The order-reversing reflection $\gamma : i \mapsto n - 1 - i$ (`Fin.rev`) on `Fin n` as an
element of `(Function.End (Fin n))ᵐᵒᵖ`. -/
def reflectionMap (n : ℕ) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op Fin.rev

/-- Evaluation of `Papers.arxiv_2611_20987.reflectionMap n` at `i : Fin n`. -/
@[simp, grind =] theorem reflectionMap_apply (n : ℕ) (i : Fin n) :
    (reflectionMap n).unop i = Fin.rev i :=
  rfl

/-- The reflection `Papers.arxiv_2611_20987.reflectionMap n` is an involution: $\gamma^2 = 1$. -/
@[simp] theorem reflectionMap_mul_self (n : ℕ) : reflectionMap n * reflectionMap n = 1 :=
  MulOpposite.unop_injective (funext Fin.rev_rev)

/-- The reflection `Papers.arxiv_2611_20987.reflectionMap n` is orientation-reversing. -/
theorem reflectionMap_mem_orientationReversingSet (n : ℕ) :
    reflectionMap n ∈ orientationReversingSet n :=
  IsAntiCyclicSeq.of_antitone fun _ _ h ↦ Fin.rev_le_rev.mpr h

/-- Right multiplication by the reflection `Papers.arxiv_2611_20987.reflectionMap n`:
$\alpha \mapsto \alpha \gamma$. -/
def gammaRight (n : ℕ) : (Function.End (Fin n))ᵐᵒᵖ → (Function.End (Fin n))ᵐᵒᵖ :=
  fun α ↦ α * reflectionMap n

/-- Definitional unfolding of `Papers.arxiv_2611_20987.gammaRight`. -/
lemma gammaRight_def (n : ℕ) : gammaRight n = fun α ↦ α * reflectionMap n :=
  rfl

/-- Evaluation of `Papers.arxiv_2611_20987.gammaRight`. -/
@[simp, grind =] theorem gammaRight_apply {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    gammaRight n α = α * reflectionMap n :=
  rfl

/-- Left multiplication by the reflection `Papers.arxiv_2611_20987.reflectionMap n`:
$\alpha \mapsto \gamma \alpha$. -/
def gammaLeft (n : ℕ) : (Function.End (Fin n))ᵐᵒᵖ → (Function.End (Fin n))ᵐᵒᵖ :=
  fun α ↦ reflectionMap n * α

/-- Definitional unfolding of `Papers.arxiv_2611_20987.gammaLeft`. -/
lemma gammaLeft_def (n : ℕ) : gammaLeft n = fun α ↦ reflectionMap n * α :=
  rfl

/-- Evaluation of `Papers.arxiv_2611_20987.gammaLeft`. -/
@[simp, grind =] theorem gammaLeft_apply {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    gammaLeft n α = reflectionMap n * α :=
  rfl

/-- Right multiplication by `Papers.arxiv_2611_20987.reflectionMap n` is an involution on
`(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem gammaRight_involutive (n : ℕ) : Function.Involutive (gammaRight n) := fun α ↦ by
  simp only [gammaRight_apply, mul_assoc, reflectionMap_mul_self, mul_one]

/-- Left multiplication by `Papers.arxiv_2611_20987.reflectionMap n` is an involution on
`(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem gammaLeft_involutive (n : ℕ) : Function.Involutive (gammaLeft n) := fun α ↦ by
  simp only [gammaLeft_apply, ← mul_assoc, reflectionMap_mul_self, one_mul]

private lemma isAntiCyclicSeq_rev_comp_iff {n : ℕ} (a : Fin n → Fin n) :
    IsAntiCyclicSeq (Fin.rev ∘ a) ↔ IsCyclicSeq a := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [isAntiCyclicSeq_iff, isCyclicSeq_iff, Function.comp_apply, Fin.rev_lt_rev]

private lemma isCyclicSeq_rev_comp_iff {n : ℕ} (a : Fin n → Fin n) :
    IsCyclicSeq (Fin.rev ∘ a) ↔ IsAntiCyclicSeq a := by
  have h := isAntiCyclicSeq_rev_comp_iff (Fin.rev ∘ a)
  have hcomp : Fin.rev ∘ (Fin.rev ∘ a) = a := funext fun x ↦ Fin.rev_rev (a x)
  rw [hcomp] at h
  exact h.symm

/-- `Papers.arxiv_2611_20987.gammaRight n α` is orientation-reversing if and only if `α` is
orientation-preserving. -/
theorem gammaRight_mem_orientationReversingSet_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    gammaRight n α ∈ orientationReversingSet n ↔ α ∈ orientationPreservingMonoid n := by
  rw [mem_orientationReversingSet_iff, mem_orientationPreservingMonoid_iff, gammaRight_apply]
  exact isAntiCyclicSeq_rev_comp_iff α.unop

/-- `Papers.arxiv_2611_20987.gammaRight n α` is orientation-preserving if and only if `α` is
orientation-reversing. -/
theorem gammaRight_mem_orientationPreservingMonoid_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    gammaRight n α ∈ orientationPreservingMonoid n ↔ α ∈ orientationReversingSet n := by
  rw [mem_orientationPreservingMonoid_iff, mem_orientationReversingSet_iff, gammaRight_apply]
  exact isCyclicSeq_rev_comp_iff α.unop

/-- `Papers.arxiv_2611_20987.gammaLeft n α` is orientation-reversing if and only if `α` is
orientation-preserving. -/
theorem gammaLeft_mem_orientationReversingSet_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    gammaLeft n α ∈ orientationReversingSet n ↔ α ∈ orientationPreservingMonoid n := by
  rw [mem_orientationReversingSet_iff, mem_orientationPreservingMonoid_iff, gammaLeft_apply]
  exact isAntiCyclicSeq_revSeq_iff

/-- `Papers.arxiv_2611_20987.gammaLeft n α` is orientation-preserving if and only if `α` is
orientation-reversing. -/
theorem gammaLeft_mem_orientationPreservingMonoid_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    gammaLeft n α ∈ orientationPreservingMonoid n ↔ α ∈ orientationReversingSet n := by
  rw [mem_orientationPreservingMonoid_iff, mem_orientationReversingSet_iff, gammaLeft_apply]
  exact isCyclicSeq_revSeq_iff

/-- `Papers.arxiv_2611_20987.gammaRight n` maps
`Papers.arxiv_2611_20987.orientationPreservingMonoid n` bijectively onto
`Papers.arxiv_2611_20987.orientationReversingSet n`. -/
theorem bijOn_gammaRight_orientationPreserving_orientationReversing (n : ℕ) :
    Set.BijOn (gammaRight n) (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ)
      (orientationReversingSet n) :=
  ⟨fun _ hα ↦ gammaRight_mem_orientationReversingSet_iff.mpr hα,
    (gammaRight_involutive n).injective.injOn,
    fun β hβ ↦ ⟨gammaRight n β, gammaRight_mem_orientationPreservingMonoid_iff.mpr hβ,
      gammaRight_involutive n β⟩⟩

/-- `Papers.arxiv_2611_20987.gammaRight n` maps
`Papers.arxiv_2611_20987.orientationReversingSet n` bijectively onto
`Papers.arxiv_2611_20987.orientationPreservingMonoid n`. -/
theorem bijOn_gammaRight_orientationReversing_orientationPreserving (n : ℕ) :
    Set.BijOn (gammaRight n) (orientationReversingSet n)
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  ⟨fun _ hα ↦ gammaRight_mem_orientationPreservingMonoid_iff.mpr hα,
    (gammaRight_involutive n).injective.injOn,
    fun β hβ ↦ ⟨gammaRight n β, gammaRight_mem_orientationReversingSet_iff.mpr hβ,
      gammaRight_involutive n β⟩⟩

/-- `Papers.arxiv_2611_20987.gammaLeft n` maps
`Papers.arxiv_2611_20987.orientationPreservingMonoid n` bijectively onto
`Papers.arxiv_2611_20987.orientationReversingSet n`. -/
theorem bijOn_gammaLeft_orientationPreserving_orientationReversing (n : ℕ) :
    Set.BijOn (gammaLeft n) (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ)
      (orientationReversingSet n) :=
  ⟨fun _ hα ↦ gammaLeft_mem_orientationReversingSet_iff.mpr hα,
    (gammaLeft_involutive n).injective.injOn,
    fun β hβ ↦ ⟨gammaLeft n β, gammaLeft_mem_orientationPreservingMonoid_iff.mpr hβ,
      gammaLeft_involutive n β⟩⟩

/-- `Papers.arxiv_2611_20987.gammaLeft n` maps
`Papers.arxiv_2611_20987.orientationReversingSet n` bijectively onto
`Papers.arxiv_2611_20987.orientationPreservingMonoid n`. -/
theorem bijOn_gammaLeft_orientationReversing_orientationPreserving (n : ℕ) :
    Set.BijOn (gammaLeft n) (orientationReversingSet n)
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  ⟨fun _ hα ↦ gammaLeft_mem_orientationPreservingMonoid_iff.mpr hα,
    (gammaLeft_involutive n).injective.injOn,
    fun β hβ ↦ ⟨gammaLeft n β, gammaLeft_mem_orientationReversingSet_iff.mpr hβ,
      gammaLeft_involutive n β⟩⟩

/-- Image of `Papers.arxiv_2611_20987.orientationPreservingMonoid n` under
`Papers.arxiv_2611_20987.gammaRight n`. -/
@[simp] theorem image_gammaRight_orientationPreservingMonoid (n : ℕ) :
    gammaRight n '' (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      orientationReversingSet n :=
  (bijOn_gammaRight_orientationPreserving_orientationReversing n).image_eq

/-- Image of `Papers.arxiv_2611_20987.orientationReversingSet n` under
`Papers.arxiv_2611_20987.gammaRight n`. -/
@[simp] theorem image_gammaRight_orientationReversingSet (n : ℕ) :
    gammaRight n '' orientationReversingSet n =
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  (bijOn_gammaRight_orientationReversing_orientationPreserving n).image_eq

/-- Image of `Papers.arxiv_2611_20987.orientationPreservingMonoid n` under
`Papers.arxiv_2611_20987.gammaLeft n`. -/
@[simp] theorem image_gammaLeft_orientationPreservingMonoid (n : ℕ) :
    gammaLeft n '' (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      orientationReversingSet n :=
  (bijOn_gammaLeft_orientationPreserving_orientationReversing n).image_eq

/-- Image of `Papers.arxiv_2611_20987.orientationReversingSet n` under
`Papers.arxiv_2611_20987.gammaLeft n`. -/
@[simp] theorem image_gammaLeft_orientationReversingSet (n : ℕ) :
    gammaLeft n '' orientationReversingSet n =
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  (bijOn_gammaLeft_orientationReversing_orientationPreserving n).image_eq

end ReflectionAndInvolutions

section ProductLawsAndMonoidP

open scoped Pointwise

private lemma mul_mem_or_of_op_of_or {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) (hβ : β ∈ orientationReversingSet n) :
    α * β ∈ orientationReversingSet n := by
  rw [← gammaRight_mem_orientationPreservingMonoid_iff]
  have hβ' : gammaRight n β ∈ orientationPreservingMonoid n :=
    gammaRight_mem_orientationPreservingMonoid_iff.mpr hβ
  have hmul : α * gammaRight n β ∈ orientationPreservingMonoid n :=
    (orientationPreservingMonoid n).mul_mem hα hβ'
  simpa only [gammaRight_apply, mul_assoc] using hmul

private lemma mul_mem_or_of_or_of_op {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationReversingSet n) (hβ : β ∈ orientationPreservingMonoid n) :
    α * β ∈ orientationReversingSet n := by
  rw [← gammaLeft_mem_orientationPreservingMonoid_iff]
  have hα' : gammaLeft n α ∈ orientationPreservingMonoid n :=
    gammaLeft_mem_orientationPreservingMonoid_iff.mpr hα
  have hmul : gammaLeft n α * β ∈ orientationPreservingMonoid n :=
    (orientationPreservingMonoid n).mul_mem hα' hβ
  simpa only [gammaLeft_apply, mul_assoc] using hmul

private lemma mul_mem_op_of_or_of_or {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationReversingSet n) (hβ : β ∈ orientationReversingSet n) :
    α * β ∈ orientationPreservingMonoid n := by
  have hα' : gammaRight n α ∈ orientationPreservingMonoid n :=
    gammaRight_mem_orientationPreservingMonoid_iff.mpr hα
  have hβ' : gammaLeft n β ∈ orientationPreservingMonoid n :=
    gammaLeft_mem_orientationPreservingMonoid_iff.mpr hβ
  have hmul : gammaRight n α * gammaLeft n β ∈ orientationPreservingMonoid n :=
    (orientationPreservingMonoid n).mul_mem hα' hβ'
  have heq : gammaRight n α * gammaLeft n β = α * β := by
    simp only [gammaRight_apply, gammaLeft_apply, mul_assoc]
    rw [← mul_assoc (reflectionMap n), reflectionMap_mul_self, one_mul]
  exact heq ▸ hmul

/-- Set product identity $\mathrm{OP}_n \cdot \mathrm{OR}_n = \mathrm{OR}_n$. -/
theorem orientationPreservingMonoid_mul_orientationReversingSet (n : ℕ) :
    (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) *
        orientationReversingSet n =
      orientationReversingSet n := by
  ext δ
  rw [Set.mem_mul]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact mul_mem_or_of_op_of_or hα hβ
  · intro hδ
    exact ⟨1, (orientationPreservingMonoid n).one_mem, δ, hδ, one_mul δ⟩

/-- Set product identity $\mathrm{OR}_n \cdot \mathrm{OP}_n = \mathrm{OR}_n$. -/
theorem orientationReversingSet_mul_orientationPreservingMonoid (n : ℕ) :
    orientationReversingSet n *
        (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      orientationReversingSet n := by
  ext δ
  rw [Set.mem_mul]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact mul_mem_or_of_or_of_op hα hβ
  · intro hδ
    exact ⟨δ, hδ, 1, (orientationPreservingMonoid n).one_mem, mul_one δ⟩

/-- Set product identity $\mathrm{OR}_n \cdot \mathrm{OR}_n = \mathrm{OP}_n$. -/
theorem orientationReversingSet_mul_orientationReversingSet (n : ℕ) :
    orientationReversingSet n * orientationReversingSet n =
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  ext δ
  rw [Set.mem_mul]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact mul_mem_op_of_or_of_or hα hβ
  · intro hδ
    refine ⟨gammaRight n δ, gammaRight_mem_orientationReversingSet_iff.mpr hδ,
      reflectionMap n, reflectionMap_mem_orientationReversingSet n, ?_⟩
    simp only [gammaRight_apply, mul_assoc, reflectionMap_mul_self, mul_one]

/-- Set product identity $\mathrm{OP}_n \cdot \mathrm{OP}_n = \mathrm{OP}_n$. -/
theorem orientationPreservingMonoid_mul_orientationPreservingMonoid (n : ℕ) :
    (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) *
        (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  ext δ
  rw [Set.mem_mul]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact (orientationPreservingMonoid n).mul_mem hα hβ
  · intro hδ
    exact ⟨δ, hδ, 1, (orientationPreservingMonoid n).one_mem, mul_one δ⟩

/-- The monoid $P_n = \mathrm{OP}_n \cup \mathrm{OR}_n$ of orientation-preserving or
orientation-reversing self-mappings on `Fin n`, realized as a submonoid of
`(Function.End (Fin n))ᵐᵒᵖ`. -/
def orientationPreservingOrReversingMonoid (n : ℕ) :
    Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∪
    orientationReversingSet n
  one_mem' := Or.inl (orientationPreservingMonoid n).one_mem
  mul_mem' {_ _} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl ((orientationPreservingMonoid n).mul_mem ha hb)
    · exact Or.inr (mul_mem_or_of_op_of_or ha hb)
    · exact Or.inr (mul_mem_or_of_or_of_op ha hb)
    · exact Or.inl (mul_mem_op_of_or_of_or ha hb)

/-- Definitional unfolding of `Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid`. -/
lemma orientationPreservingOrReversingMonoid_def (n : ℕ) :
    (orientationPreservingOrReversingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∪
        orientationReversingSet n :=
  rfl

/-- Membership characterization for
`Papers.arxiv_2611_20987.orientationPreservingOrReversingMonoid`. -/
@[simp, grind =] theorem mem_orientationPreservingOrReversingMonoid_iff {n : ℕ}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ orientationPreservingOrReversingMonoid n ↔
      α ∈ orientationPreservingMonoid n ∨ α ∈ orientationReversingSet n :=
  Iff.rfl

/-- Inclusion $\mathrm{OP}_n \le P_n$. -/
theorem orientationPreservingMonoid_le_orientationPreservingOrReversingMonoid (n : ℕ) :
    orientationPreservingMonoid n ≤ orientationPreservingOrReversingMonoid n :=
  fun _ hα ↦ Or.inl hα

/-- Inclusion $\mathrm{OR}_n \subseteq P_n$. -/
theorem orientationReversingSet_subset_orientationPreservingOrReversingMonoid (n : ℕ) :
    orientationReversingSet n ⊆
      (orientationPreservingOrReversingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ hα ↦ Or.inr hα

end ProductLawsAndMonoidP

section IntersectionAndCardinality

private lemma card_image_eq_ncard_range {n : ℕ} (f : Fin n → Fin n) :
    (Finset.univ.image f).card = (Set.range f).ncard := by
  have hset : (Set.range f) = ((Finset.univ.image f : Finset (Fin n)) : Set (Fin n)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hset, Set.ncard_coe_finset]

/-- Characterization of $\mathrm{OP}_n \cap \mathrm{OR}_n$ as the maps in $\mathrm{OP}_n$ of rank
at most $2$. -/
theorem inter_orientationPreservingMonoid_orientationReversingSet (n : ℕ) :
    (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∩
        orientationReversingSet n =
      {α | α ∈ orientationPreservingMonoid n ∧ (Finset.univ.image α.unop).card ≤ 2} := by
  ext α
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_orientationReversingSet_iff]
  constructor
  · rintro ⟨hOP, hOR⟩
    refine ⟨hOP, ?_⟩
    change (Finset.univ.image fun x ↦ α.unop x).card ≤ 2
    rw [card_image_eq_ncard_range]
    exact (isCyclicSeq_and_isAntiCyclicSeq_iff hOP).mp hOR
  · rintro ⟨hOP, hcard⟩
    refine ⟨hOP, ?_⟩
    change (Finset.univ.image fun x ↦ α.unop x).card ≤ 2 at hcard
    rw [card_image_eq_ncard_range] at hcard
    exact (isCyclicSeq_and_isAntiCyclicSeq_iff hOP).mpr hcard

private lemma finite_endOp (n : ℕ) : Finite (Function.End (Fin n))ᵐᵒᵖ :=
  Finite.of_injective (fun α (x : Fin n) ↦ α.unop x) fun _ _ h ↦
    MulOpposite.unop_injective (funext (congrFun h))

private lemma natCard_subtype_finset_card_two (n : ℕ) :
    Nat.card {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = 2} =
      2 * (Nat.choose n 2) ^ 2 := by
  have eK : {K : Finset (Fin n) // K.card = 2} ≃
      Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) :=
    { toFun := fun K ↦ ⟨K.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, K.2⟩⟩
      invFun := fun K ↦ ⟨K.1, (Finset.mem_powersetCard.mp K.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcK : Nat.card {K : Finset (Fin n) // K.card = 2} = Nat.choose n 2 := by
    rw [Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [← Nat.card_congr (rankTriplesEquivOP (by omega : 2 ≤ 2)), Nat.card_prod, Nat.card_prod,
    hcK, Nat.card_fin]
  ring

private lemma natCard_subtype_finset_card_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = 1} =
      n := by
  have : NeZero n := ⟨by omega⟩
  have e :
      {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = 1} ≃ Fin n :=
    { toFun := fun α ↦ α.1.1.unop 0
      invFun := fun c ↦ ⟨⟨MulOpposite.op fun _ ↦ c, IsCyclicSeq.const c⟩, by
        have himg : Finset.univ.image (fun _ : Fin n ↦ c) = {c} := by
          ext y; simp [Finset.mem_image, eq_comm]
        change (Finset.univ.image (fun _ : Fin n ↦ c)).card = 1
        rw [himg, Finset.card_singleton]⟩
      left_inv := fun α ↦ by
        have hsub : (Finset.univ.image α.1.1.unop).card ≤ 1 := α.2.le
        apply Subtype.ext; apply Subtype.ext; apply MulOpposite.unop_injective
        refine funext fun x ↦ ?_
        exact Finset.card_le_one.mp hsub _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Cardinality of $\mathrm{OP}_n \cap \mathrm{OR}_n$ for $n \ge 1$:
$|\mathrm{OP}_n \cap \mathrm{OR}_n| = n + 2 \binom{n}{2}^2$. -/
theorem natCard_inter_orientationPreserving_orientationReversing {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ↑((orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∩
        orientationReversingSet n) =
      n + 2 * (Nat.choose n 2) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Finite (Function.End (Fin n))ᵐᵒᵖ := finite_endOp n
  have e₀ : ↑((orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∩
        orientationReversingSet n) ≃
      {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card ≤ 2} :=
    { toFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, by
        change (Finset.univ.image fun x ↦ α.1.unop x).card ≤ 2
        rw [card_image_eq_ncard_range]
        exact (isCyclicSeq_and_isAntiCyclicSeq_iff α.2.1).mp α.2.2⟩
      invFun := fun α ↦ ⟨α.1.1, α.1.2, by
        have hcard : (Finset.univ.image fun x ↦ α.1.1.unop x).card ≤ 2 := α.2
        rw [card_image_eq_ncard_range] at hcard
        exact (isCyclicSeq_and_isAntiCyclicSeq_iff α.1.2).mpr hcard⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have e₁ : {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card ≤ 2} ≃
      {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = 1} ⊕
      {α : orientationPreservingMonoid n // (Finset.univ.image α.1.unop).card = 2} :=
    { toFun := fun α ↦
        if h : (Finset.univ.image α.1.1.unop).card = 1 then Sum.inl ⟨α.1, h⟩
        else Sum.inr ⟨α.1, by
          have hpos : 0 < (Finset.univ.image α.1.1.unop).card :=
            Finset.card_pos.mpr ⟨α.1.1.unop 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
          have hle := α.2
          omega⟩
      invFun := Sum.elim
        (fun α ↦ ⟨α.1, by rw [α.2]; decide⟩) (fun α ↦ ⟨α.1, α.2.le⟩)
      left_inv := fun α ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with α | α
        · have h1 : (Finset.univ.image α.1.1.unop).card = 1 := α.2
          simp only [Sum.elim_inl, h1, ↓reduceDIte]
        · have hne : (Finset.univ.image α.1.1.unop).card ≠ 1 := by omega
          simp only [Sum.elim_inr, hne, ↓reduceDIte] }
  rw [Nat.card_congr e₀, Nat.card_congr e₁, Nat.card_sum, natCard_subtype_finset_card_one hn,
    natCard_subtype_finset_card_two]

/-- Cardinality equality $|\mathrm{OR}_n| = |\mathrm{OP}_n|$. -/
theorem natCard_orientationReversingSet (n : ℕ) :
    Nat.card ↑(orientationReversingSet n) = Nat.card (orientationPreservingMonoid n) := by
  have e : ↑(orientationReversingSet n) ≃ orientationPreservingMonoid n :=
    { toFun := fun α ↦
        ⟨gammaRight n α.1, gammaRight_mem_orientationPreservingMonoid_iff.mpr α.2⟩
      invFun := fun α ↦
        ⟨gammaRight n α.1, gammaRight_mem_orientationReversingSet_iff.mpr α.2⟩
      left_inv := fun α ↦ Subtype.ext (gammaRight_involutive n α.1)
      right_inv := fun α ↦ Subtype.ext (gammaRight_involutive n α.1) }
  exact Nat.card_congr e

/-- Cardinality of $P_n = \mathrm{OP}_n \cup \mathrm{OR}_n$ for $n \ge 1$:
$|P_n| = 2|\mathrm{OP}_n| - n - 2\binom{n}{2}^2$. -/
theorem natCard_orientationPreservingOrReversingMonoid {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (orientationPreservingOrReversingMonoid n) =
      2 * Nat.card (orientationPreservingMonoid n) - n - 2 * (Nat.choose n 2) ^ 2 := by
  have : Finite (Function.End (Fin n))ᵐᵒᵖ := finite_endOp n
  let A : Set (Function.End (Fin n))ᵐᵒᵖ := orientationPreservingMonoid n
  let B : Set (Function.End (Fin n))ᵐᵒᵖ := orientationReversingSet n
  have hnc : (A ∪ B).ncard + (A ∩ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B)
  have hU : Nat.card (orientationPreservingOrReversingMonoid n) = (A ∪ B).ncard := by
    calc Nat.card (orientationPreservingOrReversingMonoid n)
        = ((orientationPreservingOrReversingMonoid n :
            Set (Function.End (Fin n))ᵐᵒᵖ)).ncard :=
          (Set.ncard_def _).symm
      _ = (A ∪ B).ncard := by rw [orientationPreservingOrReversingMonoid_def]
  have hI : Nat.card ↑(A ∩ B) = (A ∩ B).ncard := (Set.ncard_def (A ∩ B)).symm
  have hA : Nat.card (orientationPreservingMonoid n) = A.ncard := (Set.ncard_def A).symm
  have hB : Nat.card ↑(orientationReversingSet n) = B.ncard := (Set.ncard_def B).symm
  rw [← hI, ← hA, ← hB] at hnc
  rw [natCard_orientationReversingSet,
    natCard_inter_orientationPreserving_orientationReversing hn] at hnc
  omega

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.mul_add, ih, Nat.choose_one_right]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_two_rat {n : ℕ} (hn : 1 ≤ n) :
    (Nat.choose n 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (two_mul_choose_two n)
  push_cast [hn] at h
  linarith

private lemma two_mul_n_mul_choose_rat {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℚ) * (Nat.choose (2 * n - 1) (n - 1) : ℚ) =
      ((2 * n).factorial : ℚ) / (n.factorial * (n - 1).factorial) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hle : m ≤ 2 * m + 1 := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hch
  have hfac : (2 * m + 2) * (2 * m + 1).factorial = (2 * (m + 1)).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1)]
  have hnat : 2 * (m + 1) * Nat.choose (2 * m + 1) m *
      (m.factorial * (m + 1).factorial) = (2 * (m + 1)).factorial := by
    calc 2 * (m + 1) * Nat.choose (2 * m + 1) m * (m.factorial * (m + 1).factorial)
        = (2 * m + 2) * (Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial) := by ring
      _ = (2 * m + 2) * (2 * m + 1).factorial := by rw [hch]
      _ = (2 * (m + 1)).factorial := hfac
  have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
  push_cast at hq
  have hm1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm2 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega]
  rw [eq_div_iff (mul_ne_zero hm2 hm1), ← hq]
  push_cast
  ring

/-- Rational closed form for $|P_n|$ ($n \ge 1$):
$|P_n| = \frac{(2n)!}{n!(n-1)!} - \frac{n}{2}(n^3 - 2n^2 + 5n - 2)$. -/
theorem natCard_orientationPreservingOrReversingMonoid_rat {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (orientationPreservingOrReversingMonoid n) : ℚ) =
      ((2 * n).factorial : ℚ) / (n.factorial * (n - 1).factorial) -
        (n : ℚ) / 2 * ((n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 + 5 * (n : ℚ) - 2) := by
  have : NeZero n := ⟨by omega⟩
  have hP := natCard_orientationPreservingOrReversingMonoid hn
  have hI_le_OP : n + 2 * (Nat.choose n 2) ^ 2 ≤ Nat.card (orientationPreservingMonoid n) := by
    rw [← natCard_inter_orientationPreserving_orientationReversing hn]
    have : Finite (Function.End (Fin n))ᵐᵒᵖ := finite_endOp n
    have hsub : (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∩
        orientationReversingSet n ⊆ orientationPreservingMonoid n := Set.inter_subset_left
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_def, Set.ncard_def] at hnc
    exact hnc
  have hOP := natCard_orientationPreservingMonoid n
  have hOP_le : n * (n - 1) ≤ n * Nat.choose (2 * n - 1) (n - 1) := by
    have h1 := natCard_orientationPreservingMonoid_eq_sum hn
    have h2 := sum_rank_formula_eq_natCard_orientationPreservingMonoid hn
    have h3 := sum_mul_choose_sq hn
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), one_mul, Nat.choose_one_right] at h3
    omega
  have hPq : (Nat.card (orientationPreservingOrReversingMonoid n) : ℚ) =
      2 * (Nat.card (orientationPreservingMonoid n) : ℚ) - (n : ℚ) -
        2 * (Nat.choose n 2 : ℚ) ^ 2 := by
    have hP' : Nat.card (orientationPreservingOrReversingMonoid n) +
        (n + 2 * (Nat.choose n 2) ^ 2) = 2 * Nat.card (orientationPreservingMonoid n) := by
      omega
    have hq := congrArg (Nat.cast : ℕ → ℚ) hP'
    push_cast at hq
    linarith
  have hOPq : (Nat.card (orientationPreservingMonoid n) : ℚ) =
      (n : ℚ) * (Nat.choose (2 * n - 1) (n - 1) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) := by
    have hOP' : Nat.card (orientationPreservingMonoid n) + n * (n - 1) =
        n * Nat.choose (2 * n - 1) (n - 1) := by omega
    have hq := congrArg (Nat.cast : ℕ → ℚ) hOP'
    push_cast [hn] at hq
    linarith
  rw [hPq, hOPq, choose_two_rat hn]
  have hfac := two_mul_n_mul_choose_rat hn
  linarith

/-- For $n \le 3$, every transformation on `Fin n` is orientation-preserving or
orientation-reversing: $P_n = T_n$. -/
theorem orientationPreservingOrReversingMonoid_eq_top_of_le_three {n : ℕ} (hn : n ≤ 3) :
    orientationPreservingOrReversingMonoid n = ⊤ := by
  rw [eq_top_iff]
  intro α _
  rw [mem_orientationPreservingOrReversingMonoid_iff, mem_orientationPreservingMonoid_iff,
    mem_orientationReversingSet_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnot_cyc, hnot_anti⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact hnot_cyc (isCyclicSeq_zero _)
  · have : NeZero n := ⟨hpos.ne'⟩
    have hnot_cyc' : ¬ IsCyclicSeq (fun i : Fin n ↦ α.unop i) := hnot_cyc
    have hnot_anti' : ¬ IsAntiCyclicSeq (fun i : Fin n ↦ α.unop i) := hnot_anti
    rw [isCyclicSeq_iff] at hnot_cyc'
    rw [isAntiCyclicSeq_iff] at hnot_anti'
    push Not at hnot_cyc' hnot_anti'
    obtain ⟨i₁, i₂, hi₁, hi₂, hi_ne⟩ := hnot_cyc'
    obtain ⟨j₁, j₂, hj₁, hj₂, hj_ne⟩ := hnot_anti'
    let S : Finset (Fin n) := {i₁, i₂, j₁, j₂}
    have hij₁₁ : i₁ ≠ j₁ := fun h ↦ lt_asymm hi₁ (h ▸ hj₁)
    have hij₁₂ : i₁ ≠ j₂ := fun h ↦ lt_asymm hi₁ (h ▸ hj₂)
    have hij₂₁ : i₂ ≠ j₁ := fun h ↦ lt_asymm hi₂ (h ▸ hj₁)
    have hij₂₂ : i₂ ≠ j₂ := fun h ↦ lt_asymm hi₂ (h ▸ hj₂)
    have hcard : S.card = 4 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hi_ne, hij₁₁, hij₁₂]),
        Finset.card_insert_of_notMem (by simp [hij₂₁, hij₂₂]),
        Finset.card_pair hj_ne]
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    omega

/-- For $n = 4$, $P_4 \subsetneq T_4$ is a proper submonoid. -/
theorem orientationPreservingOrReversingMonoid_four_ne_top :
    orientationPreservingOrReversingMonoid 4 ≠ ⊤ := by
  intro heq
  let α : (Function.End (Fin 4))ᵐᵒᵖ := MulOpposite.op fun i : Fin 4 ↦ [0, 2, 1, 3][i]
  have hmem : α ∈ orientationPreservingOrReversingMonoid 4 := heq ▸ Submonoid.mem_top α
  change IsCyclicSeq (fun i : Fin 4 ↦ α.unop i) ∨ IsAntiCyclicSeq (fun i : Fin 4 ↦ α.unop i)
    at hmem
  rw [isCyclicSeq_iff, isAntiCyclicSeq_iff] at hmem
  revert hmem
  decide

end IntersectionAndCardinality

section RegularityAndGreenRelations

/-- The monoid $P_n = \mathrm{OP}_n \cup \mathrm{OR}_n$ is von Neumann regular. -/
theorem isRegular_orientationPreservingOrReversingMonoid (n : ℕ) :
    Semigroup.IsRegular (orientationPreservingOrReversingMonoid n) := by
  intro β
  rcases β.2 with hβ | hβ
  · obtain ⟨β', hβ'⟩ := isRegular_orientationPreservingMonoid n ⟨β.1, hβ⟩
    refine ⟨⟨β'.1, Or.inl β'.2⟩,
      Subtype.ext (congrArg (fun x : orientationPreservingMonoid n ↦ x.1) hβ'.eq)⟩
  · have hα_mem : gammaRight n β.1 ∈ orientationPreservingMonoid n :=
      gammaRight_mem_orientationPreservingMonoid_iff.mpr hβ
    obtain ⟨α', hα'⟩ :=
      isRegular_orientationPreservingMonoid n ⟨gammaRight n β.1, hα_mem⟩
    have hα'_eq : gammaRight n β.1 * α'.1 * gammaRight n β.1 = gammaRight n β.1 :=
      congrArg Subtype.val hα'.eq
    have hβ'_mem : gammaLeft n α'.1 ∈ orientationReversingSet n :=
      gammaLeft_mem_orientationReversingSet_iff.mpr α'.2
    refine ⟨⟨gammaLeft n α'.1, Or.inr hβ'_mem⟩, Subtype.ext ?_⟩
    change β.1 * gammaLeft n α'.1 * β.1 = β.1
    have hrel : (β.1 * gammaLeft n α'.1 * β.1) * reflectionMap n =
        gammaRight n β.1 * α'.1 * gammaRight n β.1 := by
      simp only [gammaLeft_apply, gammaRight_apply, mul_assoc]
    rw [hα'_eq, gammaRight_apply] at hrel
    have hres := congrArg (· * reflectionMap n) hrel
    simpa only [mul_assoc, reflectionMap_mul_self, mul_one] using hres

/-- $P_n$ is a regular subsemigroup of `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_orientationPreservingOrReversingMonoid (n : ℕ) :
    IsRegularSubsemigroup (orientationPreservingOrReversingMonoid n).toSubsemigroup := by
  rw [isRegularSubsemigroup_iff]
  intro a ha
  obtain ⟨x, hx⟩ := isRegular_orientationPreservingOrReversingMonoid n ⟨a, ha⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- In $P_n$, $\alpha \le_{\mathcal{L}} \beta$ holds iff
$\mathrm{im}(\alpha) \subseteq \mathrm{im}(\beta)$. -/
theorem orientationPreservingOrReversingMonoid_greenLLE_iff_range_subset {n : ℕ}
    {α β : orientationPreservingOrReversingMonoid n} :
    GreenLLE α β ↔ Set.range α.1.unop ⊆ Set.range β.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingOrReversingMonoid n).greenLLE_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenLLE_iff_range_subset

/-- In $P_n$, $\alpha \le_{\mathcal{R}} \beta$ holds iff
$\ker(\beta) \le \ker(\alpha)$. -/
theorem orientationPreservingOrReversingMonoid_greenRLE_iff_ker_le {n : ℕ}
    {α β : orientationPreservingOrReversingMonoid n} :
    GreenRLE α β ↔ Setoid.ker β.1.unop ≤ Setoid.ker α.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingOrReversingMonoid n).greenRLE_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenRLE_iff_ker_le

/-- In $P_n$, $\alpha \mathrel{\mathcal{R}} \beta$ holds iff $\ker(\alpha) = \ker(\beta)$. -/
theorem orientationPreservingOrReversingMonoid_greenR_iff_ker_eq {n : ℕ}
    {α β : orientationPreservingOrReversingMonoid n} :
    GreenR α β ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingOrReversingMonoid n).greenR_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenR_iff_ker_eq

/-- In $P_n$, $\alpha \mathrel{\mathcal{L}} \beta$ holds iff
$\mathrm{im}(\alpha) = \mathrm{im}(\beta)$. -/
theorem orientationPreservingOrReversingMonoid_greenL_iff_range_eq {n : ℕ}
    {α β : orientationPreservingOrReversingMonoid n} :
    GreenL α β ↔ Set.range α.1.unop = Set.range β.1.unop := by
  rw [(isRegularSubsemigroup_orientationPreservingOrReversingMonoid n).greenL_iff,
    ← MulOpposite.op_unop α.1, ← MulOpposite.op_unop β.1]
  exact endOp_greenL_iff_range_eq

/-- In $P_n$, $\alpha \mathrel{\mathcal{H}} \beta$ holds iff
$\mathrm{im}(\alpha) = \mathrm{im}(\beta)$ and $\ker(\alpha) = \ker(\beta)$. -/
theorem orientationPreservingOrReversingMonoid_greenH_iff {n : ℕ}
    {α β : orientationPreservingOrReversingMonoid n} :
    GreenH α β ↔
      Set.range α.1.unop = Set.range β.1.unop ∧
        Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  rw [greenH_iff, orientationPreservingOrReversingMonoid_greenL_iff_range_eq,
    orientationPreservingOrReversingMonoid_greenR_iff_ker_eq]

private lemma finite_orientationPreservingOrReversingMonoid (n : ℕ) :
    Finite (orientationPreservingOrReversingMonoid n) :=
  Finite.of_injective (fun α (x : Fin n) ↦ α.1.unop x) fun _ _ h ↦
    Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))

/-- Since $P_n$ is finite, $\mathcal{D} = \mathcal{J}$ on $P_n$. -/
theorem orientationPreservingOrReversingMonoid_greenD_eq_greenJ (n : ℕ) :
    GreenD (S := orientationPreservingOrReversingMonoid n) = GreenJ :=
  have : Finite (orientationPreservingOrReversingMonoid n) :=
    finite_orientationPreservingOrReversingMonoid n
  (isStable_of_finite (S := orientationPreservingOrReversingMonoid n)).greenD_eq_greenJ

private def opToP (n : ℕ) :
    orientationPreservingMonoid n →* orientationPreservingOrReversingMonoid n where
  toFun α := ⟨α.1, Or.inl α.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma ker_gammaRight {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    Setoid.ker (gammaRight n α).unop = Setoid.ker α.unop := by
  ext x y
  change Fin.rev (α.unop x) = Fin.rev (α.unop y) ↔ α.unop x = α.unop y
  exact Fin.rev_injective.eq_iff

private lemma card_image_gammaRight {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    (Finset.univ.image (gammaRight n α).unop).card = (Finset.univ.image α.unop).card := by
  have himg : Finset.univ.image (fun x ↦ (gammaRight n α).unop x) =
      (Finset.univ.image fun x ↦ α.unop x).image Fin.rev := by
    change Finset.univ.image (Fin.rev ∘ fun x ↦ α.unop x) =
      (Finset.univ.image fun x ↦ α.unop x).image Fin.rev
    rw [Finset.image_image]
  change (Finset.univ.image (fun x ↦ (gammaRight n α).unop x)).card =
    (Finset.univ.image fun x ↦ α.unop x).card
  rw [himg, Finset.card_image_of_injective _ Fin.rev_injective]

private lemma card_image_eq_of_ker_eq' {n : ℕ} (f g : Fin n → Fin n)
    (hker : Setoid.ker f = Setoid.ker g) :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  classical
  refine Finset.card_bij
    (fun y hy ↦ g (Classical.choose (Finset.mem_image.mp hy)))
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun y₁ hy₁ y₂ hy₂ hEq ↦ by
      have hx₁ := (Classical.choose_spec (Finset.mem_image.mp hy₁)).2
      have hx₂ := (Classical.choose_spec (Finset.mem_image.mp hy₂)).2
      have hker_g : Setoid.ker g (Classical.choose (Finset.mem_image.mp hy₁))
          (Classical.choose (Finset.mem_image.mp hy₂)) := hEq
      rw [← hker] at hker_g
      exact hx₁.symm.trans (hker_g.trans hx₂))
    (fun z hz ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      have hfx : f x ∈ Finset.univ.image f := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      refine ⟨f x, hfx, ?_⟩
      have hker_f : Setoid.ker f (Classical.choose (Finset.mem_image.mp hfx)) x :=
        (Classical.choose_spec (Finset.mem_image.mp hfx)).2
      rw [hker] at hker_f
      exact hker_f)

private lemma exists_op_greenD_in_P {n : ℕ} (α : orientationPreservingOrReversingMonoid n) :
    ∃ α' : orientationPreservingMonoid n,
      GreenD α (opToP n α') ∧
      (Finset.univ.image α'.1.unop).card = (Finset.univ.image α.1.unop).card := by
  rcases α.2 with hα | hα
  · exact ⟨⟨α.1, hα⟩, GreenD.refl α, rfl⟩
  · refine ⟨⟨gammaRight n α.1, gammaRight_mem_orientationPreservingMonoid_iff.mpr hα⟩, ?_,
      card_image_gammaRight α.1⟩
    apply GreenR.greenD
    rw [orientationPreservingOrReversingMonoid_greenR_iff_ker_eq]
    exact (ker_gammaRight α.1).symm

/-- In $P_n$, $\alpha \mathrel{\mathcal{D}} \beta$ holds iff
$|\mathrm{im}(\alpha)| = |\mathrm{im}(\beta)|$. -/
theorem orientationPreservingOrReversingMonoid_greenD_iff_card_range_eq {n : ℕ}
    {α β : orientationPreservingOrReversingMonoid n} :
    GreenD α β ↔ (Finset.univ.image α.1.unop).card = (Finset.univ.image β.1.unop).card := by
  constructor
  · rintro ⟨γ, hL, hR⟩
    have hrange : Set.range α.1.unop = Set.range γ.1.unop :=
      orientationPreservingOrReversingMonoid_greenL_iff_range_eq.mp hL
    have himg : Finset.univ.image α.1.unop = Finset.univ.image γ.1.unop := by
      change Finset.univ.image (fun x ↦ α.1.unop x) = Finset.univ.image (fun x ↦ γ.1.unop x)
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.image_univ]
      exact hrange
    rw [himg]
    exact card_image_eq_of_ker_eq' γ.1.unop β.1.unop
      (orientationPreservingOrReversingMonoid_greenR_iff_ker_eq.mp hR)
  · intro hcard
    obtain ⟨α', hα'D, hα'card⟩ := exists_op_greenD_in_P α
    obtain ⟨β', hβ'D, hβ'card⟩ := exists_op_greenD_in_P β
    have hOP : GreenD α' β' :=
      orientationPreservingMonoid_greenD_iff_card_range_eq.mpr (by omega)
    exact hα'D.trans ((hOP.map (opToP n).toMulHom).trans hβ'D.symm)

end RegularityAndGreenRelations

section HClassesAndMaximalSubgroups

private def revFinset {n t : ℕ} (R : {R : Finset (Fin n) // R.card = t}) :
    {R' : Finset (Fin n) // R'.card = t} :=
  ⟨R.1.image Fin.rev, (Finset.card_image_of_injective _ Fin.rev_injective).trans R.2⟩

private lemma orderEmbOfFin_revFinset {n t : ℕ} (R : {R : Finset (Fin n) // R.card = t})
    (k : Fin t) :
    (revFinset R).1.orderEmbOfFin (revFinset R).2 k =
      Fin.rev (R.1.orderEmbOfFin R.2 (Fin.rev k)) := by
  let f : Fin t → Fin n := fun j ↦ Fin.rev (R.1.orderEmbOfFin R.2 (Fin.rev j))
  have hf_strict : StrictMono f := fun j₁ j₂ hlt ↦
    Fin.rev_lt_rev.mpr ((R.1.orderEmbOfFin R.2).strictMono (Fin.rev_lt_rev.mpr hlt))
  have hf_img : Set.range f = ((revFinset R).1 : Set (Fin n)) := by
    ext y
    simp only [Set.mem_range, f, Finset.mem_coe, revFinset, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨R.1.orderEmbOfFin R.2 (Fin.rev j), Finset.orderEmbOfFin_mem R.1 R.2 _, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj⟩ := (R.1.orderIsoOfFin R.2).surjective ⟨z, hz⟩
      refine ⟨Fin.rev j, ?_⟩
      rw [Fin.rev_rev, show R.1.orderEmbOfFin R.2 j = z from congrArg Subtype.val hj]
  have hemb : OrderEmbedding.ofStrictMono f hf_strict =
      (revFinset R).1.orderEmbOfFin (revFinset R).2 := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    rw [← Finset.mem_coe, ← hf_img]
    exact ⟨j, rfl⟩
  exact congrArg (fun g : Fin t ↪o Fin n ↦ g k) hemb.symm

private def rankTripleToOR {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (j : Fin t) :
    orientationPreservingOrReversingMonoid n :=
  ⟨gammaRight n (rankTripleToOP K (revFinset R) (j + 1)).1,
    Or.inr (gammaRight_mem_orientationReversingSet_iff.mpr
      (rankTripleToOP K (revFinset R) (j + 1)).2)⟩

private lemma fin_rev_eq_neg_one_sub {t : ℕ} [NeZero t] (k : Fin t) :
    Fin.rev k = -1 - k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  conv_lhs => rw [← zero_add k]
  rw [Fin.rev_add, Fin.rev_zero]
  congr 1
  ext; simp [Fin.coe_neg_one]

private lemma fin_rev_sub_add_one {t : ℕ} [NeZero t] (k j : Fin t) :
    Fin.rev (k - (j + 1)) = j - k := by
  rw [fin_rev_eq_neg_one_sub]
  abel

private lemma rankTripleToOR_apply {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (j : Fin t) (x : Fin n) :
    (rankTripleToOR K R j).1.unop x =
      R.1.orderEmbOfFin R.2 (j - rankIndex K x) := by
  change Fin.rev ((rankTripleToOP K (revFinset R) (j + 1)).1.unop x) = _
  rw [rankTripleToOP_apply, orderEmbOfFin_revFinset, Fin.rev_rev, fin_rev_sub_add_one]

private lemma rankTripleToOR_apply_orderEmb {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (j k : Fin t) :
    (rankTripleToOR K R j).1.unop (K.1.orderEmbOfFin K.2 k) =
      R.1.orderEmbOfFin R.2 (j - k) := by
  change Fin.rev ((rankTripleToOP K (revFinset R) (j + 1)).1.unop (K.1.orderEmbOfFin K.2 k)) = _
  rw [rankTripleToOP_apply_orderEmb, orderEmbOfFin_revFinset, Fin.rev_rev, fin_rev_sub_add_one]

private lemma range_rankTripleToOR {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (j : Fin t) :
    Set.range (rankTripleToOR K R j).1.unop = (R.1 : Set (Fin n)) := by
  change Set.range (Fin.rev ∘ fun x ↦ (rankTripleToOP K (revFinset R) (j + 1)).1.unop x) =
    (R.1 : Set (Fin n))
  rw [Set.range_comp, range_rankTripleToOP]
  ext y
  simp only [Set.mem_image, Finset.mem_coe, revFinset, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hrev⟩ ↦ by rw [← hrev, Fin.rev_rev]; exact hz,
    fun hy ↦ ⟨Fin.rev y, ⟨y, hy, rfl⟩, Fin.rev_rev y⟩⟩

private lemma ker_rankTripleToOR_eq_ker_rankTripleToOP {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R R' : {R : Finset (Fin n) // R.card = t}) (j i : Fin t) :
    Setoid.ker (rankTripleToOR K R j).1.unop =
      Setoid.ker (rankTripleToOP K R' i).1.unop := by
  ext x y
  change (rankTripleToOR K R j).1.unop x = (rankTripleToOR K R j).1.unop y ↔
    (rankTripleToOP K R' i).1.unop x = (rankTripleToOP K R' i).1.unop y
  rw [rankTripleToOR_apply, rankTripleToOR_apply, rankTripleToOP_apply, rankTripleToOP_apply]
  have hinj1 : Function.Injective (fun m : Fin t ↦ R.1.orderEmbOfFin R.2 (j - m)) :=
    (R.1.orderEmbOfFin R.2).injective.comp sub_right_injective
  have hinj2 : Function.Injective (fun m : Fin t ↦ R'.1.orderEmbOfFin R'.2 (m - i)) :=
    (R'.1.orderEmbOfFin R'.2).injective.comp sub_left_injective
  rw [hinj1.eq_iff, hinj2.eq_iff]

private lemma ker_rankTripleToOP_eq_ker_rankTripleToOP {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R R' : {R : Finset (Fin n) // R.card = t}) (j i : Fin t) :
    Setoid.ker (rankTripleToOP K R j).1.unop =
      Setoid.ker (rankTripleToOP K R' i).1.unop := by
  ext x y
  change (rankTripleToOP K R j).1.unop x = (rankTripleToOP K R j).1.unop y ↔
    (rankTripleToOP K R' i).1.unop x = (rankTripleToOP K R' i).1.unop y
  rw [rankTripleToOP_apply, rankTripleToOP_apply, rankTripleToOP_apply, rankTripleToOP_apply]
  have hinj1 : Function.Injective (fun m : Fin t ↦ R.1.orderEmbOfFin R.2 (m - j)) :=
    (R.1.orderEmbOfFin R.2).injective.comp sub_left_injective
  have hinj2 : Function.Injective (fun m : Fin t ↦ R'.1.orderEmbOfFin R'.2 (m - i)) :=
    (R'.1.orderEmbOfFin R'.2).injective.comp sub_left_injective
  rw [hinj1.eq_iff, hinj2.eq_iff]

private lemma rankTripleToOR_of_or {n t : ℕ} [NeZero t] (ht : 2 ≤ t)
    {β : (Function.End (Fin n))ᵐᵒᵖ} (hβOR : β ∈ orientationReversingSet n)
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t})
    (hR : Set.range β.unop = (R.1 : Set (Fin n)))
    (hK : kernelInitialPoints β = K.1) :
    ∃ j : Fin t, (rankTripleToOR K R j).1 = β := by
  let β' : orientationPreservingMonoid n :=
    ⟨gammaRight n β, gammaRight_mem_orientationPreservingMonoid_iff.mpr hβOR⟩
  have hR' : Finset.univ.image (fun x ↦ β'.1.unop x) = (revFinset R).1 := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    change Set.range (Fin.rev ∘ fun x ↦ β.unop x) =
      ((R.1.image Fin.rev : Finset (Fin n)) : Set (Fin n))
    rw [Set.range_comp, hR, Finset.coe_image]
  have hcard : (Finset.univ.image β'.1.unop).card = t := by
    change (Finset.univ.image (fun x ↦ β'.1.unop x)).card = t
    rw [hR', (revFinset R).2]
  obtain ⟨⟨K', R', i'⟩, hi'⟩ := (rankTriplesEquivOP ht).surjective ⟨β', hcard⟩
  have hβ'eq : rankTripleToOP K' R' i' = β' :=
    congrArg (Subtype.val :
      {δ : orientationPreservingMonoid n // (Finset.univ.image δ.1.unop).card = t} →
        orientationPreservingMonoid n) hi'
  have hK' : K' = K := by
    apply Subtype.ext
    rw [← kernelInitialPoints_rankTripleToOP ht K' R' i', hβ'eq]
    have hn0 : 0 < R.1.card := R.2.symm ▸ NeZero.pos t
    obtain ⟨y, _⟩ := Finset.card_pos.mp hn0
    have : NeZero n := ⟨y.pos.ne'⟩
    have hki : kernelInitialPoints (gammaRight n β) = kernelInitialPoints β := by
      ext x; simp only [mem_kernelInitialPoints_iff]
      exact not_congr (Setoid.ext_iff.mp (ker_gammaRight β) (x - 1) x)
    exact hki.trans hK
  have hR'_eq : R' = revFinset R := by
    apply Subtype.ext
    rw [← image_rankTripleToOP K' R' i', hβ'eq]
    exact hR'
  have hβ'_op : rankTripleToOP K (revFinset R) i' = β' := by rw [← hK', ← hR'_eq, hβ'eq]
  refine ⟨i' - 1, ?_⟩
  change gammaRight n (rankTripleToOP K (revFinset R) (i' - 1 + 1)).1 = β
  rw [sub_add_cancel, hβ'_op]
  exact gammaRight_involutive n β

private lemma greenHClass_P_eq_union {n t : ℕ} [NeZero t] (ht : 3 ≤ t)
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t})
    (α : orientationPreservingOrReversingMonoid n)
    (hRα : Set.range α.1.unop = (R.1 : Set (Fin n)))
    (hKα : kernelInitialPoints α.1 = K.1)
    (hkerα : Setoid.ker α.1.unop = Setoid.ker (rankTripleToOP K R 0).1.unop) :
    greenHClass α =
      (Set.range fun j : Fin t ↦ opToP n (rankTripleToOP K R j)) ∪
        Set.range (rankTripleToOR K R) := by
  have : NeZero n := by
    have hpos : 0 < R.1.card := R.2.symm ▸ by omega
    obtain ⟨y, _⟩ := Finset.card_pos.mp hpos
    exact ⟨y.pos.ne'⟩
  ext β
  rw [mem_greenHClass_iff, orientationPreservingOrReversingMonoid_greenH_iff, Set.mem_union]
  constructor
  · rintro ⟨hRβ, hKβ⟩
    have hRβ' : Set.range β.1.unop = (R.1 : Set (Fin n)) := hRβ.trans hRα
    have hkiβ : kernelInitialPoints β.1 = K.1 := by
      rw [← hKα]
      ext x; simp only [mem_kernelInitialPoints_iff]
      exact not_congr (Setoid.ext_iff.mp hKβ (x - 1) x)
    rcases β.2 with hβOP | hβOR
    · left
      have hcard : (Finset.univ.image β.1.unop).card = t := by
        have himg : Finset.univ.image (fun x ↦ β.1.unop x) = R.1 := by
          rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
          exact hRβ'
        change (Finset.univ.image fun x ↦ β.1.unop x).card = t
        rw [himg, R.2]
      obtain ⟨⟨K', R', j⟩, hj⟩ := (rankTriplesEquivOP (by omega : 2 ≤ t)).surjective
        ⟨⟨β.1, hβOP⟩, hcard⟩
      have hβ_eq : rankTripleToOP K' R' j = ⟨β.1, hβOP⟩ :=
        congrArg (Subtype.val :
          {δ : orientationPreservingMonoid n // (Finset.univ.image δ.1.unop).card = t} →
            orientationPreservingMonoid n) hj
      have hK' : K' = K := by
        apply Subtype.ext
        rw [← kernelInitialPoints_rankTripleToOP (by omega : 2 ≤ t) K' R' j, hβ_eq]
        exact hkiβ
      have hR' : R' = R := by
        apply Subtype.ext
        rw [← Finset.coe_inj, ← range_rankTripleToOP K' R' j, hβ_eq]
        exact hRβ'
      refine ⟨j, Subtype.ext ?_⟩
      change (rankTripleToOP K R j).1 = β.1
      rw [← hK', ← hR', hβ_eq]
    · right
      obtain ⟨j, hj⟩ := rankTripleToOR_of_or (by omega : 2 ≤ t) hβOR K R hRβ' hkiβ
      exact ⟨j, Subtype.ext hj⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨?_, ?_⟩
      · change Set.range (rankTripleToOP K R j).1.unop = Set.range α.1.unop
        rw [range_rankTripleToOP, hRα]
      · change Setoid.ker (rankTripleToOP K R j).1.unop = Setoid.ker α.1.unop
        rw [hkerα]
        exact ker_rankTripleToOP_eq_ker_rankTripleToOP K R R j 0
    · refine ⟨(range_rankTripleToOR K R j).trans hRα.symm, ?_⟩
      rw [hkerα]
      exact ker_rankTripleToOR_eq_ker_rankTripleToOP K R R j 0

private lemma injective_opToP_rankTripleToOP {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) :
    Function.Injective (fun j : Fin t ↦ opToP n (rankTripleToOP K R j)) :=
  fun j₁ j₂ heq ↦ by
  have heval := congrArg (fun γ : orientationPreservingOrReversingMonoid n ↦
    γ.1.unop (K.1.orderEmbOfFin K.2 0)) heq
  change (rankTripleToOP K R j₁).1.unop (K.1.orderEmbOfFin K.2 0) =
    (rankTripleToOP K R j₂).1.unop (K.1.orderEmbOfFin K.2 0) at heval
  rw [rankTripleToOP_apply_orderEmb, rankTripleToOP_apply_orderEmb] at heval
  have hsub := (R.1.orderEmbOfFin R.2).injective heval
  simpa using congrArg (- ·) hsub

private lemma injective_rankTripleToOR {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) :
    Function.Injective (rankTripleToOR K R) := fun j₁ j₂ heq ↦ by
  have heval := congrArg (fun γ : orientationPreservingOrReversingMonoid n ↦
    γ.1.unop (K.1.orderEmbOfFin K.2 0)) heq
  rw [rankTripleToOR_apply_orderEmb, rankTripleToOR_apply_orderEmb] at heval
  have hsub := (R.1.orderEmbOfFin R.2).injective heval
  simpa using hsub

private lemma disjoint_rankTripleToOP_rankTripleToOR {n t : ℕ} [NeZero t] (ht : 3 ≤ t)
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (j₁ j₂ : Fin t) :
    opToP n (rankTripleToOP K R j₁) ≠ rankTripleToOR K R j₂ := by
  intro heq
  have hmemOP : (rankTripleToOR K R j₂).1 ∈ orientationPreservingMonoid n := by
    rw [← congrArg Subtype.val heq]
    exact (rankTripleToOP K R j₁).2
  have hmemOR : (rankTripleToOR K R j₂).1 ∈ orientationReversingSet n :=
    gammaRight_mem_orientationReversingSet_iff.mpr (rankTripleToOP K (revFinset R) (j₂ + 1)).2
  have hmem : (rankTripleToOR K R j₂).1 ∈
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∩
        orientationReversingSet n := ⟨hmemOP, hmemOR⟩
  rw [inter_orientationPreservingMonoid_orientationReversingSet] at hmem
  have hcard := hmem.2
  have himg : Finset.univ.image (fun x ↦ (rankTripleToOR K R j₂).1.unop x) = R.1 := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact range_rankTripleToOR K R j₂
  change (Finset.univ.image (fun x ↦ (rankTripleToOR K R j₂).1.unop x)).card ≤ 2 at hcard
  rw [himg, R.2] at hcard
  omega

/-- Size of an $\mathcal{H}$-class $H_\alpha$ of rank $t \ge 3$ in $P_n$: $|H_\alpha| = 2t$. -/
theorem natCard_greenHClass_orientationPreservingOrReversingMonoid {n : ℕ}
    {α : orientationPreservingOrReversingMonoid n}
    (ht : 3 ≤ (Finset.univ.image α.1.unop).card) :
    Nat.card (greenHClass α) = 2 * (Finset.univ.image α.1.unop).card := by
  classical
  set t := (Finset.univ.image α.1.unop).card
  have : NeZero t := ⟨by omega⟩
  have : NeZero n := by
    have hpos : 0 < t := by omega
    obtain ⟨y, _⟩ := Finset.card_pos.mp hpos
    exact ⟨y.pos.ne'⟩
  have ht2 : 2 ≤ t := by omega
  let α' : orientationPreservingMonoid n :=
    if h : α.1 ∈ orientationPreservingMonoid n then ⟨α.1, h⟩
    else ⟨gammaRight n α.1, gammaRight_mem_orientationPreservingMonoid_iff.mpr
      (α.2.resolve_left h)⟩
  have hα'_card : (Finset.univ.image α'.1.unop).card = t := by
    dsimp only [α']; split_ifs
    · rfl
    · exact card_image_gammaRight α.1
  have hker_eq : kernelInitialPoints α'.1 = kernelInitialPoints α.1 := by
    dsimp only [α']; split_ifs
    · rfl
    · ext x; simp only [mem_kernelInitialPoints_iff]
      exact not_congr (Setoid.ext_iff.mp (ker_gammaRight α.1) (x - 1) x)
  let K : {K : Finset (Fin n) // K.card = t} :=
    ⟨kernelInitialPoints α.1, by
      rw [← hker_eq]
      exact (card_kernelInitialPoints_eq (hα'_card.symm ▸ ht2)).trans hα'_card⟩
  let R : {R : Finset (Fin n) // R.card = t} := ⟨Finset.univ.image α.1.unop, rfl⟩
  have hRα : Set.range α.1.unop = (R.1 : Set (Fin n)) := by
    change Set.range (fun x ↦ α.1.unop x) = (R.1 : Set (Fin n))
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
  have hkerα : Setoid.ker α.1.unop = Setoid.ker (rankTripleToOP K R 0).1.unop := by
    let R' : {R : Finset (Fin n) // R.card = t} := ⟨Finset.univ.image α'.1.unop, hα'_card⟩
    obtain ⟨i', hi'⟩ := rankTripleToOP_of_alpha ht2 ⟨α', hα'_card⟩
    have hK_eq : (⟨kernelInitialPoints α'.1,
        (card_kernelInitialPoints_eq (hα'_card.symm ▸ ht2)).trans hα'_card⟩ :
        {K : Finset (Fin n) // K.card = t}) = K := Subtype.ext hker_eq
    have hα'_eq : rankTripleToOP K R' i' = α' := by dsimp only [R']; rwa [hK_eq] at hi'
    have hker_α_α' : Setoid.ker α.1.unop = Setoid.ker α'.1.unop := by
      dsimp only [α']; split_ifs
      · rfl
      · exact (ker_gammaRight α.1).symm
    rw [hker_α_α', ← hα'_eq]
    exact ker_rankTripleToOP_eq_ker_rankTripleToOP K R' R i' 0
  rw [greenHClass_P_eq_union ht K R α hRα rfl hkerα]
  have e : Fin t ⊕ Fin t ≃
      ↑((Set.range fun j : Fin t ↦ opToP n (rankTripleToOP K R j)) ∪
        Set.range (rankTripleToOR K R)) :=
    { toFun := Sum.elim
        (fun j ↦ ⟨opToP n (rankTripleToOP K R j), Or.inl ⟨j, rfl⟩⟩)
        (fun j ↦ ⟨rankTripleToOR K R j, Or.inr ⟨j, rfl⟩⟩)
      invFun := fun x ↦
        if h : x.1 ∈ Set.range fun j : Fin t ↦ opToP n (rankTripleToOP K R j)
          then Sum.inl (Classical.choose h)
          else Sum.inr (Classical.choose (x.2.resolve_left h))
      left_inv := fun s ↦ by
        rcases s with j | j
        · have hmem : opToP n (rankTripleToOP K R j) ∈
              Set.range fun m : Fin t ↦ opToP n (rankTripleToOP K R m) := ⟨j, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte]
          exact congrArg Sum.inl (injective_opToP_rankTripleToOP K R (Classical.choose_spec hmem))
        · have hnot : rankTripleToOR K R j ∉
              Set.range fun m : Fin t ↦ opToP n (rankTripleToOP K R m) := by
            rintro ⟨m, hm⟩
            exact disjoint_rankTripleToOP_rankTripleToOR ht K R m j hm
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          have hmem : rankTripleToOR K R j ∈ Set.range (rankTripleToOR K R) :=
            (Or.inr ⟨j, rfl⟩ : rankTripleToOR K R j ∈
              (Set.range fun m : Fin t ↦ opToP n (rankTripleToOP K R m)) ∪
                Set.range (rankTripleToOR K R)).resolve_left hnot
          exact congrArg Sum.inr (injective_rankTripleToOR K R (Classical.choose_spec hmem))
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with h
        · exact Subtype.ext (Classical.choose_spec h)
        · exact Subtype.ext (Classical.choose_spec (x.2.resolve_left h)) }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_fin, two_mul]

private lemma idempotent_of_three_le_mem_op {n : ℕ}
    (e : IdempotentPoset (orientationPreservingOrReversingMonoid n))
    (ht : 3 ≤ (Finset.univ.image e.val.1.unop).card) :
    e.val.1 ∈ orientationPreservingMonoid n := by
  rcases e.val.2 with hOP | hOR
  · exact hOP
  · exfalso
    set R := Finset.univ.image e.val.1.unop
    have hR : R.card = R.card := rfl
    let emb := R.orderEmbOfFin hR
    have hfix : (fun k ↦ e.val.1.unop (emb k)) = emb := by
      ext k
      have hk : emb k ∈ R := Finset.orderEmbOfFin_mem R hR k
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hk
      have hid :=
        congrFun (congrArg (fun γ : orientationPreservingOrReversingMonoid n ↦ γ.1.unop)
          e.isIdempotent.eq) x
      change e.val.1.unop (e.val.1.unop x) = e.val.1.unop x at hid
      rw [← hx, hid]
    have hanti : IsAntiCyclicSeq emb := by
      rw [← hfix]
      exact hOR.comp_strictMono emb.strictMono
    have hcyc : IsCyclicSeq emb := IsCyclicSeq.of_monotone emb.monotone
    have hle : (Set.range emb).ncard ≤ 2 := (isCyclicSeq_and_isAntiCyclicSeq_iff hcyc).mp hanti
    have hrange : Set.range emb = (R : Set (Fin n)) := by
      ext y
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ Finset.orderEmbOfFin_mem R hR k, fun hy ↦ by
        obtain ⟨k, hk⟩ := (R.orderIsoOfFin hR).surjective ⟨y, hy⟩
        exact ⟨k, congrArg Subtype.val hk⟩⟩
    rw [hrange, Set.ncard_coe_finset] at hle
    omega

private lemma rankIndex_orderEmb_of_idem {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t)
    (he : IsIdempotentElem (rankTripleToOP K R i)) (k : Fin t) :
    rankIndex K (R.1.orderEmbOfFin R.2 k) = k + i := by
  have hid := congrFun (congrArg (fun γ : orientationPreservingMonoid n ↦ γ.1.unop) he.eq)
    (K.1.orderEmbOfFin K.2 (k + i))
  change (rankTripleToOP K R i).1.unop
      ((rankTripleToOP K R i).1.unop (K.1.orderEmbOfFin K.2 (k + i))) =
    (rankTripleToOP K R i).1.unop (K.1.orderEmbOfFin K.2 (k + i)) at hid
  rw [rankTripleToOP_apply_orderEmb, add_sub_cancel_right, rankTripleToOP_apply] at hid
  have hsub := (R.1.orderEmbOfFin R.2).injective hid
  simpa using congrArg (· + i) hsub

private lemma op_mul_op_of_idem {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t)
    (he : IsIdempotentElem (rankTripleToOP K R i)) (j m : Fin t) :
    opToP n (rankTripleToOP K R j) * opToP n (rankTripleToOP K R m) =
      opToP n (rankTripleToOP K R (j + m - i)) := by
  apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
  change (rankTripleToOP K R m).1.unop ((rankTripleToOP K R j).1.unop x) =
    (rankTripleToOP K R (j + m - i)).1.unop x
  rw [rankTripleToOP_apply, rankTripleToOP_apply, rankIndex_orderEmb_of_idem K R i he,
    rankTripleToOP_apply]
  congr 1; abel

private lemma op_mul_or_of_idem {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t)
    (he : IsIdempotentElem (rankTripleToOP K R i)) (j m : Fin t) :
    opToP n (rankTripleToOP K R j) * rankTripleToOR K R m =
      rankTripleToOR K R (m + j - i) := by
  apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
  change (rankTripleToOR K R m).1.unop ((rankTripleToOP K R j).1.unop x) =
    (rankTripleToOR K R (m + j - i)).1.unop x
  rw [rankTripleToOP_apply, rankTripleToOR_apply, rankIndex_orderEmb_of_idem K R i he,
    rankTripleToOR_apply]
  congr 1; abel

private lemma or_mul_op_of_idem {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t)
    (he : IsIdempotentElem (rankTripleToOP K R i)) (j m : Fin t) :
    rankTripleToOR K R j * opToP n (rankTripleToOP K R m) =
      rankTripleToOR K R (j + i - m) := by
  apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
  change (rankTripleToOP K R m).1.unop ((rankTripleToOR K R j).1.unop x) =
    (rankTripleToOR K R (j + i - m)).1.unop x
  rw [rankTripleToOR_apply, rankTripleToOP_apply, rankIndex_orderEmb_of_idem K R i he,
    rankTripleToOR_apply]
  congr 1; abel

private lemma or_mul_or_of_idem {n t : ℕ} [NeZero t]
    (K : {K : Finset (Fin n) // K.card = t})
    (R : {R : Finset (Fin n) // R.card = t}) (i : Fin t)
    (he : IsIdempotentElem (rankTripleToOP K R i)) (j m : Fin t) :
    rankTripleToOR K R j * rankTripleToOR K R m =
      opToP n (rankTripleToOP K R (j + i - m)) := by
  apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
  change (rankTripleToOR K R m).1.unop ((rankTripleToOR K R j).1.unop x) =
    (rankTripleToOP K R (j + i - m)).1.unop x
  rw [rankTripleToOR_apply, rankTripleToOR_apply, rankIndex_orderEmb_of_idem K R i he,
    rankTripleToOP_apply]
  congr 1; abel

private def zmodToFin {t : ℕ} [NeZero t] : ZMod t ≃+ Fin t :=
  match t, ‹NeZero t› with
  | _ + 1, _ => AddEquiv.refl _

end HClassesAndMaximalSubgroups

end Papers.arxiv_2611_20987

end

public section

namespace Papers.arxiv_2611_20987

open Semigroup hiding IsRegular

section MaximalSubgroupDihedral

/-- For an idempotent `e` of rank $t \ge 3$ in $P_n$, its maximal subgroup
`IdempotentPoset.MaximalSubgroup e` is isomorphic to `DihedralGroup t`. -/
noncomputable def maximalSubgroupMulEquivDihedralGroup {n : ℕ}
    (e : IdempotentPoset (orientationPreservingOrReversingMonoid n))
    (ht : 3 ≤ (Finset.univ.image e.val.1.unop).card) :
    IdempotentPoset.MaximalSubgroup e ≃*
      DihedralGroup (Finset.univ.image e.val.1.unop).card := by
  set t := (Finset.univ.image e.val.1.unop).card
  have : NeZero t := ⟨by omega⟩
  have heOP : e.val.1 ∈ orientationPreservingMonoid n := idempotent_of_three_le_mem_op e ht
  let eOP : orientationPreservingMonoid n := ⟨e.val.1, heOP⟩
  let tri := (rankTriplesEquivOP (by omega : 2 ≤ t)).symm ⟨eOP, rfl⟩
  let K' := tri.1
  let R' := tri.2.1
  let i := tri.2.2
  have he_op_eq : rankTripleToOP K' R' i = eOP :=
    congrArg (Subtype.val :
      {δ : orientationPreservingMonoid n // (Finset.univ.image δ.1.unop).card = t} →
        orientationPreservingMonoid n)
      ((rankTriplesEquivOP (by omega : 2 ≤ t)).apply_symm_apply ⟨eOP, rfl⟩)
  have he_idem : IsIdempotentElem (rankTripleToOP K' R' i) := by
    apply Subtype.ext
    rw [he_op_eq]
    exact congrArg (fun γ : orientationPreservingOrReversingMonoid n ↦ γ.1) e.isIdempotent.eq
  have he_P_eq : opToP n (rankTripleToOP K' R' i) = e.val :=
    Subtype.ext (congrArg (fun γ : orientationPreservingMonoid n ↦ γ.1) he_op_eq)
  have hR_eq : Set.range e.val.1.unop = (R'.1 : Set (Fin n)) := by
    rw [← he_P_eq]
    exact range_rankTripleToOP K' R' i
  have hK_eq : kernelInitialPoints e.val.1 = K'.1 := by
    rw [← kernelInitialPoints_rankTripleToOP (by omega : 2 ≤ t) K' R' i]
    exact (congrArg (fun δ : orientationPreservingMonoid n ↦ kernelInitialPoints δ.1)
      he_op_eq).symm
  have hker_eq : Setoid.ker e.val.1.unop = Setoid.ker (rankTripleToOP K' R' 0).1.unop := by
    rw [← he_P_eq]
    exact ker_rankTripleToOP_eq_ker_rankTripleToOP K' R' R' i 0
  have hH := greenHClass_P_eq_union ht K' R' e.val hR_eq hK_eq hker_eq
  let ψ : DihedralGroup t →* IdempotentPoset.MaximalSubgroup e :=
    { toFun := fun g ↦ match g with
        | DihedralGroup.r k =>
          ⟨opToP n (rankTripleToOP K' R' (i - zmodToFin k)),
            hH ▸ Or.inl ⟨i - zmodToFin k, rfl⟩⟩
        | DihedralGroup.sr k =>
          ⟨rankTripleToOR K' R' (i + zmodToFin k),
            hH ▸ Or.inr ⟨i + zmodToFin k, rfl⟩⟩
      map_one' := by
        apply IdempotentPoset.MaximalSubgroup.ext
        change opToP n (rankTripleToOP K' R' (i - zmodToFin 0)) = e.val
        rw [map_zero, sub_zero, he_P_eq]
      map_mul' := fun x y ↦ by
        apply IdempotentPoset.MaximalSubgroup.ext
        rw [IdempotentPoset.MaximalSubgroup.val_mul]
        rcases x with a | a <;> rcases y with b | b
        · rw [DihedralGroup.r_mul_r]; dsimp only
          rw [op_mul_op_of_idem K' R' i he_idem, map_add]
          congr 2; abel
        · rw [DihedralGroup.r_mul_sr]; dsimp only
          rw [op_mul_or_of_idem K' R' i he_idem, map_sub]
          congr 1; abel
        · rw [DihedralGroup.sr_mul_r]; dsimp only
          rw [or_mul_op_of_idem K' R' i he_idem, map_add]
          congr 1; abel
        · rw [DihedralGroup.sr_mul_sr]; dsimp only
          rw [or_mul_or_of_idem K' R' i he_idem, map_sub]
          congr 2; abel }
  have hinj : Function.Injective ψ := by
    intro x y hxy
    have hval := congrArg IdempotentPoset.MaximalSubgroup.val hxy
    rcases x with a | a <;> rcases y with b | b
    · have hsub := injective_opToP_rankTripleToOP K' R' hval
      have heq : zmodToFin a = zmodToFin b := by
        have := congrArg (i - ·) hsub
        simpa using this
      exact congrArg DihedralGroup.r (zmodToFin.injective heq)
    · exact absurd hval (disjoint_rankTripleToOP_rankTripleToOR ht K' R' _ _)
    · exact absurd hval.symm (disjoint_rankTripleToOP_rankTripleToOR ht K' R' _ _)
    · have hsub := injective_rankTripleToOR K' R' hval
      have heq : zmodToFin a = zmodToFin b := add_left_cancel hsub
      exact congrArg DihedralGroup.sr (zmodToFin.injective heq)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨g, hg⟩
    rw [hH, Set.mem_union] at hg
    rcases hg with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨DihedralGroup.r (zmodToFin.symm (i - j)), IdempotentPoset.MaximalSubgroup.ext ?_⟩
      change opToP n (rankTripleToOP K' R' (i - zmodToFin (zmodToFin.symm (i - j)))) = g
      dsimp only at hj
      rw [zmodToFin.apply_symm_apply, sub_sub_cancel, hj]
    · refine ⟨DihedralGroup.sr (zmodToFin.symm (j - i)),
        IdempotentPoset.MaximalSubgroup.ext ?_⟩
      change rankTripleToOR K' R' (i + zmodToFin (zmodToFin.symm (j - i))) = g
      rw [zmodToFin.apply_symm_apply, add_sub_cancel, hj]
  exact (MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm

/-- For every idempotent `e` of rank $t \ge 3$ in $P_n$, its maximal subgroup is isomorphic to the
dihedral group $D_t$ of order $2t$. -/
theorem nonempty_maximalSubgroup_mulEquiv_dihedralGroup {n : ℕ}
    (e : IdempotentPoset (orientationPreservingOrReversingMonoid n))
    (ht : 3 ≤ (Finset.univ.image e.val.1.unop).card) :
    Nonempty (IdempotentPoset.MaximalSubgroup e ≃*
      DihedralGroup (Finset.univ.image e.val.1.unop).card) :=
  ⟨maximalSubgroupMulEquivDihedralGroup e ht⟩

end MaximalSubgroupDihedral

end Papers.arxiv_2611_20987

end
