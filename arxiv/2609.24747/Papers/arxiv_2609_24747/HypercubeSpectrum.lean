module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "Three-Layer Intersecting
   Temperate Families", arXiv:2609.24747, https://arxiv.org/abs/2609.24747. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.SupIndep

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Decomposition of Hypercube Layers

This module formalizes the graded rational vector space on the Boolean hypercube, the up and down
incidence operators between adjacent set-size layers, their commutator algebra, the orthogonal
harmonic decomposition of layers below the middle dimension, and the eigenvalue decomposition of
$u^2 d^2$ and $d^2 u^2$ on the middle layer when $|X| = 2k$. All results are proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2609_24747.cubeInner`, `Papers.arxiv_2609_24747.basisVec`,
  `Papers.arxiv_2609_24747.layerSubspace`: standard dot product on `Finset α → ℚ`, coordinate
  basis vectors $\mathbf{e}_A$, and the $k$-th layer subspace $V_k$ of dimension
  $\binom{|\alpha|}{k}$.
* `Papers.arxiv_2609_24747.upOp`, `Papers.arxiv_2609_24747.downOp`,
  `Papers.arxiv_2609_24747.upLayerOp`, `Papers.arxiv_2609_24747.downLayerOp`: global and
  layer-restricted up and down incidence operators and their adjointness.
* `Papers.arxiv_2609_24747.downOp_upOp_sub_upOp_downOp`,
  `Papers.arxiv_2609_24747.downLayerOp_comp_upLayerOp_sub`,
  `Papers.arxiv_2609_24747.kerSubspace`, `Papers.arxiv_2609_24747.finrank_kerSubspace`:
  commutator identity $(d u - u d)|_{V_k} = (n - 2k) \mathrm{id}_{V_k}$ and primitive harmonic
  subspaces $W_j = V_j \cap \ker d$ of dimension $\binom{n}{j} - \binom{n}{j-1}$ for
  $1 \le j \le n/2$.
* `Papers.arxiv_2609_24747.downOp_upOp_pow_of_mem_kerSubspace`,
  `Papers.arxiv_2609_24747.harmonicPiece`, `Papers.arxiv_2609_24747.iSupIndep_harmonicPiece`,
  `Papers.arxiv_2609_24747.iSup_harmonicPiece_eq_layerSubspace`,
  `Papers.arxiv_2609_24747.harmonicComp`: iterated commutator and orthogonal decomposition
  $V_k = \bigoplus_{j=0}^k u^{k-j} W_j$ for $2k \le n$.
* `Papers.arxiv_2609_24747.upOp_sq_downOp_sq_of_mem_harmonicPiece`,
  `Papers.arxiv_2609_24747.downOp_sq_upOp_sq_eq_upOp_sq_downOp_sq`,
  `Papers.arxiv_2609_24747.cubeInner_upOp_sq_downOp_sq_eq_sum`,
  `Papers.arxiv_2609_24747.layerOnes`, `Papers.arxiv_2609_24747.harmonicComp_zero_eq`,
  `Papers.arxiv_2609_24747.kerSubspace_one_eq_span`,
  `Papers.arxiv_2609_24747.harmonicPiece_one_apply_compl`: middle-layer spectrum of $u^2 d^2$
  and explicit degree-$0$ and degree-$1$ harmonic structure.

## Source correspondence

* Section 4 (`arXiv:2609.24747v1`, lines 88–109): `cubeInner`, `basisVec`, `layerSubspace`,
  `upOp`, `downOp`, `upLayerOp`, `downLayerOp`, `\label{harmonic}` (`downOp_upOp_sub_upOp_downOp`,
  `downLayerOp_comp_upLayerOp_sub`), `upLayerOp_injective`, `downLayerOp_surjective`,
  `kerSubspace`, and `finrank_kerSubspace`.
* Section 4 (`arXiv:2609.24747v1`, lines 111–128): `\label{commute}`
  (`downOp_upOp_pow_of_mem_kerSubspace`) and the orthogonal decomposition of $V_k$
  (`harmonicPiece`, `iSupIndep_harmonicPiece`, `iSup_harmonicPiece_eq_layerSubspace`,
  `harmonicComp`).
* Section 4 (`arXiv:2609.24747v1`, lines 130–146): `\label{spectrum}`
  (`upOp_sq_downOp_sq_of_mem_harmonicPiece`, `upOp_sq_downOp_sq_of_mem_harmonicPiece_sub`,
  `downOp_sq_upOp_sq_eq_upOp_sq_downOp_sq`, `cubeInner_upOp_sq_downOp_sq_eq_sum`) and the level-$0$
  and level-$1$ harmonic structure (`layerOnes`, `harmonicComp_zero_eq`, `kerSubspace_one_eq_span`,
  `harmonicPiece_one_apply_compl`).

## Formalization Notes

* In the second sentence of `\label{spectrum}` (`arXiv:2609.24747v1`, line 135), `$W_{k-j}$`
  denotes the summand `$u^j W_{k-j} \le V_k$` from the first sentence rather than the primitive
  subspace `$W_{k-j} \le V_{k-j}$` itself (for example, when `$n = 4$`, `$k = 2$`, and `$j = 2$`,
  `$u^2 d^2$` vanishes on `$W_0 = V_0$` whereas it scales `$u^2 W_0 \le V_2$` by
  `$24 \binom{4}{4} = 24$`; see `exists_kerSubspace_upOp_sq_downOp_sq_ne_fin_four`).
-/

public section

namespace Papers.arxiv_2609_24747

open scoped Finset

/-! ### 1. Hypercube Space, Standard Inner Product, Basis Vectors, and Layer Subspaces -/

section InnerOnly

variable {α : Type*} [Fintype α]

/-- Standard rational inner product on functions on the Boolean hypercube `Finset α`. -/
def cubeInner (x y : Finset α → ℚ) : ℚ :=
  ∑ A : Finset α, x A * y A

theorem cubeInner_def (x y : Finset α → ℚ) : cubeInner x y = ∑ A : Finset α, x A * y A := by
  rfl

/-- Symmetry of `cubeInner`. -/
theorem cubeInner_comm (x y : Finset α → ℚ) : cubeInner x y = cubeInner y x := by
  simp only [cubeInner, mul_comm]

/-- Left additivity of `cubeInner`. -/
theorem cubeInner_add_left (x y z : Finset α → ℚ) :
    cubeInner (x + y) z = cubeInner x z + cubeInner y z := by
  simp only [cubeInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `cubeInner`. -/
theorem cubeInner_add_right (x y z : Finset α → ℚ) :
    cubeInner x (y + z) = cubeInner x y + cubeInner x z := by
  simp only [cubeInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left subtraction linearity of `cubeInner`. -/
theorem cubeInner_sub_left (x y z : Finset α → ℚ) :
    cubeInner (x - y) z = cubeInner x z - cubeInner y z := by
  simp only [cubeInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `cubeInner`. -/
theorem cubeInner_sub_right (x y z : Finset α → ℚ) :
    cubeInner x (y - z) = cubeInner x y - cubeInner x z := by
  simp only [cubeInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar linearity of `cubeInner`. -/
theorem cubeInner_smul_left (c : ℚ) (x y : Finset α → ℚ) :
    cubeInner (c • x) y = c * cubeInner x y := by
  simp only [cubeInner, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `cubeInner`. -/
theorem cubeInner_smul_right (c : ℚ) (x y : Finset α → ℚ) :
    cubeInner x (c • y) = c * cubeInner x y := by
  rw [cubeInner_comm, cubeInner_smul_left, cubeInner_comm]

/-- Left finite-sum linearity of `cubeInner`. -/
theorem cubeInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Finset α → ℚ)
    (y : Finset α → ℚ) :
    cubeInner (∑ i ∈ s, f i) y = ∑ i ∈ s, cubeInner (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cubeInner]
  | insert i s hi ih => rw [Finset.sum_insert hi, cubeInner_add_left, ih, Finset.sum_insert hi]

/-- Right finite-sum linearity of `cubeInner`. -/
theorem cubeInner_sum_right {ι : Type*} (x : Finset α → ℚ) (s : Finset ι)
    (f : ι → Finset α → ℚ) :
    cubeInner x (∑ i ∈ s, f i) = ∑ i ∈ s, cubeInner x (f i) := by
  rw [cubeInner_comm, cubeInner_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ cubeInner_comm _ _

@[simp]
theorem cubeInner_zero_left (y : Finset α → ℚ) : cubeInner (0 : Finset α → ℚ) y = 0 := by
  simp [cubeInner]

@[simp]
theorem cubeInner_zero_right (x : Finset α → ℚ) : cubeInner x (0 : Finset α → ℚ) = 0 := by
  simp [cubeInner]

/-- Nonnegativity of `cubeInner x x`. -/
theorem cubeInner_self_nonneg (x : Finset α → ℚ) : 0 ≤ cubeInner x x :=
  Finset.sum_nonneg fun A _ ↦ mul_self_nonneg (x A)

@[simp]
theorem cubeInner_self_eq_zero {x : Finset α → ℚ} : cubeInner x x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun A ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦ mul_self_nonneg (x B)).mp h A
      (Finset.mem_univ A)), ?_⟩
  rintro rfl
  exact cubeInner_zero_left 0

private def cubeInnerLeftLinear (x : Finset α → ℚ) : (Finset α → ℚ) →ₗ[ℚ] ℚ where
  toFun y := cubeInner x y
  map_add' := cubeInner_add_right x
  map_smul' _ _ := by simp [cubeInner_smul_right]

end InnerOnly

/-- The `k`-th hypercube layer subspace consisting of functions supported on `k`-element sets. -/
def layerSubspace (α : Type*) (k : ℕ) : Submodule ℚ (Finset α → ℚ) where
  carrier := {x | ∀ A : Finset α, #A ≠ k → x A = 0}
  add_mem' hx hy A hA := by simp [hx A hA, hy A hA]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx A hA := by simp [hx A hA]

@[simp]
theorem mem_layerSubspace_iff {α : Type*} {k : ℕ} {x : Finset α → ℚ} :
    x ∈ layerSubspace α k ↔ ∀ A : Finset α, #A ≠ k → x A = 0 := by
  rfl

section BasisOnly

variable {α : Type*} [DecidableEq α]

/-- Standard coordinate basis vector supported on the single finite subset `A`. -/
def basisVec (A : Finset α) : Finset α → ℚ :=
  Pi.single A 1

theorem basisVec_def (A : Finset α) : basisVec A = Pi.single A 1 := by
  rfl

theorem basisVec_apply (A B : Finset α) : basisVec A B = if B = A then 1 else 0 := by
  exact Pi.single_apply A (1 : ℚ) B

/-- A basis vector supported on a `k`-element set lies in `layerSubspace α k`. -/
theorem basisVec_mem_layerSubspace {k : ℕ} {A : Finset α} (hA : #A = k) :
    basisVec A ∈ layerSubspace α k := by
  intro B hB
  rw [basisVec_apply]
  split_ifs with hBA
  · exact absurd (hBA ▸ hA) hB
  · rfl

private theorem erase_injOn (A : Finset α) : Set.InjOn (fun a ↦ A.erase a) A := by
  intro a ha b _ hab
  dsimp only at hab
  rw [Finset.mem_coe] at ha
  by_contra hne
  have ha_mem : a ∈ A.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
  rw [← hab] at ha_mem
  exact (Finset.mem_erase.mp ha_mem).1 rfl

end BasisOnly

section LayersBasis

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp]
theorem cubeInner_basisVec_left (A : Finset α) (x : Finset α → ℚ) :
    cubeInner (basisVec A) x = x A := by
  simp [cubeInner, basisVec_apply]

@[simp]
theorem cubeInner_basisVec_right (x : Finset α → ℚ) (A : Finset α) :
    cubeInner x (basisVec A) = x A := by
  rw [cubeInner_comm, cubeInner_basisVec_left]

/-- Orthonormality of the coordinate basis vectors `basisVec A` under `cubeInner`. -/
theorem cubeInner_basisVec_basisVec (A B : Finset α) :
    cubeInner (basisVec A) (basisVec B) = if A = B then 1 else 0 := by
  rw [cubeInner_basisVec_left, basisVec_apply, eq_comm]

/-- Coordinate expansion of a vector `x ∈ V_k` over `k`-element subsets. -/
theorem eq_sum_basisVec_of_mem_layerSubspace {k : ℕ} {x : Finset α → ℚ}
    (hx : x ∈ layerSubspace α k) :
    x = ∑ A ∈ Finset.univ.powersetCard k, x A • basisVec A := by
  funext B
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, basisVec_apply, mul_ite, mul_one, mul_zero]
  by_cases hB : #B = k
  · have hBmem : B ∈ (Finset.univ : Finset α).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB⟩
    rw [Finset.sum_eq_single B]
    · simp
    · intro A _ hAB
      split_ifs with hBA
      · exact absurd hBA.symm hAB
      · rfl
    · exact fun hnot ↦ absurd hBmem hnot
  · rw [hx B hB, eq_comm]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    have hcardA : #A = k := (Finset.mem_powersetCard.mp hA).2
    split_ifs with hBA
    · exact absurd (hBA ▸ hcardA) hB
    · rfl

variable (α) in
private def layerCoordEquiv (k : ℕ) :
    layerSubspace α k ≃ₗ[ℚ] (↥((Finset.univ : Finset α).powersetCard k) → ℚ) where
  toFun x A := x.1 A.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨∑ A : ↥((Finset.univ : Finset α).powersetCard k), f A • basisVec A.1,
      Submodule.sum_mem _ fun A _ ↦
        Submodule.smul_mem _ _ (basisVec_mem_layerSubspace (Finset.mem_powersetCard.mp A.2).2)⟩
  left_inv x := by
    ext B
    have hexp := congr_fun (eq_sum_basisVec_of_mem_layerSubspace x.2) B
    change (∑ A : ↥((Finset.univ : Finset α).powersetCard k), x.1 A.1 • basisVec A.1) B = x.1 B
    rw [hexp, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_coe_sort ((Finset.univ : Finset α).powersetCard k)
      (fun c ↦ (x.1 c • basisVec c) B)
  right_inv f := by
    funext B
    change (∑ A : ↥((Finset.univ : Finset α).powersetCard k), f A • basisVec A.1) B.1 = f B
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, basisVec_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single B]
    · simp
    · intro A _ hAB
      split_ifs with hBA
      · exact absurd (Subtype.ext hBA.symm) hAB
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_univ B) hnot

end LayersBasis

/-- Dimension of the `k`-th hypercube layer subspace `V_k` equals `C(|α|, k)`. -/
theorem finrank_layerSubspace (α : Type*) [Fintype α] (k : ℕ) :
    Module.finrank ℚ (layerSubspace α k) = (Fintype.card α).choose k := by
  classical
  rw [(layerCoordEquiv α k).finrank_eq, Module.finrank_pi, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-! ### 2. Up and Down Incidence Operators and Adjointness -/

section LayersAndOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Global up operator sending `x` at `B` to the sum of `x A` over covered subsets `A ⊆ B` with
`#A + 1 = #B`. -/
def upOp : (Finset α → ℚ) →ₗ[ℚ] (Finset α → ℚ) where
  toFun x B := ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ A ⊆ B ∧ #A + 1 = #B), x A
  map_add' _ _ := funext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

/-- Global down operator sending `x` at `B` to the sum of `x A` over covering supersets `B ⊆ A`
with `#B + 1 = #A`. -/
def downOp : (Finset α → ℚ) →ₗ[ℚ] (Finset α → ℚ) where
  toFun x B := ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ B ⊆ A ∧ #B + 1 = #A), x A
  map_add' _ _ := funext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

theorem upOp_apply (x : Finset α → ℚ) (B : Finset α) :
    upOp x B = ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ A ⊆ B ∧ #A + 1 = #B), x A := by rfl

theorem downOp_apply (x : Finset α → ℚ) (B : Finset α) :
    downOp x B = ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ B ⊆ A ∧ #B + 1 = #A), x A := by rfl

/-- Action of `upOp` on a standard basis vector `basisVec A`. -/
theorem upOp_basisVec (A : Finset α) :
    upOp (basisVec A) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset α ↦ A ⊆ B ∧ #A + 1 = #B), basisVec B := by
  funext C; rw [upOp_apply, Finset.sum_apply]
  simp only [basisVec_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Action of `downOp` on a standard basis vector `basisVec A`. -/
theorem downOp_basisVec (A : Finset α) :
    downOp (basisVec A) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset α ↦ B ⊆ A ∧ #B + 1 = #A), basisVec B := by
  funext C; rw [downOp_apply, Finset.sum_apply]
  simp only [basisVec_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- `upOp` maps the `k`-th layer subspace into the `(k + 1)`-th layer subspace. -/
theorem upOp_mem_layerSubspace {k : ℕ} {x : Finset α → ℚ} (hx : x ∈ layerSubspace α k) :
    upOp x ∈ layerSubspace α (k + 1) := by
  intro B hB; rw [upOp_apply]
  refine Finset.sum_eq_zero fun A hA ↦ hx A ?_
  have hcard : #A + 1 = #B := (Finset.mem_filter.mp hA).2.2
  omega

/-- Iterated `upOp ^ l` maps `V_k` into `V_{k + l}`. -/
theorem upOp_pow_mem_layerSubspace {k : ℕ} (l : ℕ) {x : Finset α → ℚ}
    (hx : x ∈ layerSubspace α k) :
    (upOp ^ l) x ∈ layerSubspace α (k + l) := by
  induction l with
  | zero => simpa using hx
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc]
    exact upOp_mem_layerSubspace ih

/-- `downOp` maps the `k`-th layer subspace (`1 ≤ k`) into the `(k - 1)`-th layer subspace. -/
theorem downOp_mem_layerSubspace {k : ℕ} (hk : 1 ≤ k) {x : Finset α → ℚ}
    (hx : x ∈ layerSubspace α k) :
    downOp x ∈ layerSubspace α (k - 1) := by
  intro B hB; rw [downOp_apply]
  refine Finset.sum_eq_zero fun A hA ↦ hx A ?_
  have hcard : #B + 1 = #A := (Finset.mem_filter.mp hA).2.2
  omega

/-- `downOp` vanishes on the `0`-th layer subspace `V_0`. -/
theorem downOp_eq_zero_of_mem_layerSubspace_zero {x : Finset α → ℚ}
    (hx : x ∈ layerSubspace α 0) :
    downOp x = 0 := by
  funext B; rw [downOp_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun A hA ↦ hx A ?_
  have hcard : #B + 1 = #A := (Finset.mem_filter.mp hA).2.2
  omega

/-- Adjointness of `downOp` and `upOp` with respect to `cubeInner`. -/
theorem cubeInner_downOp_left (x y : Finset α → ℚ) :
    cubeInner (downOp x) y = cubeInner x (upOp y) := by
  simp only [cubeInner, downOp_apply, upOp_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs <;> ring

/-- Adjointness `⟨x, d y⟩ = ⟨u x, y⟩` with `downOp` in the second slot. -/
theorem cubeInner_downOp_right (x y : Finset α → ℚ) :
    cubeInner x (downOp y) = cubeInner (upOp x) y := by
  rw [cubeInner_comm, cubeInner_downOp_left, cubeInner_comm]

/-- Squared norm identity `⟨d x, d x⟩ = ⟨x, u (d x)⟩`. -/
theorem cubeInner_downOp_self (x : Finset α → ℚ) :
    cubeInner (downOp x) (downOp x) = cubeInner x (upOp (downOp x)) :=
  cubeInner_downOp_left x (downOp x)

/-- Iterated adjointness `⟨d^m x, y⟩ = ⟨x, u^m y⟩`. -/
theorem cubeInner_downOp_pow_left (m : ℕ) (x y : Finset α → ℚ) :
    cubeInner ((downOp ^ m) x) y = cubeInner x ((upOp ^ m) y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, cubeInner_downOp_left, ih, ← mul_apply_eq_comp, ← pow_succ]

/-- Restriction of `upOp` to a linear map from `layerSubspace α (k - 1)` to `layerSubspace α k`. -/
def upLayerOp {k : ℕ} (hk : 1 ≤ k) : layerSubspace α (k - 1) →ₗ[ℚ] layerSubspace α k where
  toFun x := ⟨upOp x.1, by have h := upOp_mem_layerSubspace x.2; rwa [Nat.sub_add_cancel hk] at h⟩
  map_add' x y := Subtype.ext (map_add upOp x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul upOp c x.1)

/-- Restriction of `downOp` to a linear map from `layerSubspace α k` to
`layerSubspace α (k - 1)`. -/
def downLayerOp {k : ℕ} (hk : 1 ≤ k) : layerSubspace α k →ₗ[ℚ] layerSubspace α (k - 1) where
  toFun x := ⟨downOp x.1, downOp_mem_layerSubspace hk x.2⟩
  map_add' x y := Subtype.ext (map_add downOp x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul downOp c x.1)

@[simp]
theorem coe_upLayerOp {k : ℕ} (hk : 1 ≤ k) (x : layerSubspace α (k - 1)) :
    (upLayerOp hk x : Finset α → ℚ) = upOp x.1 := by rfl

@[simp]
theorem coe_downLayerOp {k : ℕ} (hk : 1 ≤ k) (x : layerSubspace α k) :
    (downLayerOp hk x : Finset α → ℚ) = downOp x.1 := by rfl

/-! ### 3. Commutator Identity, Primitive Harmonic Subspaces, and Rank-Nullity -/

private theorem filter_covers_eq_image_insert (A : Finset α) :
    Finset.univ.filter (fun B : Finset α ↦ A ⊆ B ∧ #A + 1 = #B) =
      Aᶜ.image (fun a ↦ insert a A) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨hAB, hcard⟩
    have hsdiff : #(B \ A) = 1 := by rw [Finset.card_sdiff_of_subset hAB]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsdiff
    have ha_mem : a ∈ B \ A := ha ▸ Finset.mem_singleton_self a
    refine ⟨a, (Finset.mem_sdiff.mp ha_mem).2, ?_⟩
    ext x
    simp only [Finset.mem_insert]
    refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ (Finset.mem_sdiff.mp ha_mem).1) (fun h ↦ hAB h),
      fun hxB ↦ ?_⟩
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · have hxs : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
      exact Or.inl (Finset.mem_singleton.mp (ha ▸ hxs))
  · rintro ⟨a, haA, rfl⟩
    exact ⟨Finset.subset_insert a A, (Finset.card_insert_of_notMem haA).symm⟩

private theorem filter_covered_eq_image_erase (A : Finset α) :
    Finset.univ.filter (fun D : Finset α ↦ D ⊆ A ∧ #D + 1 = #A) =
      A.image (fun a ↦ A.erase a) := by
  ext D
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hDA, hcard⟩
    have hsdiff : #(A \ D) = 1 := by rw [Finset.card_sdiff_of_subset hDA]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsdiff
    have ha_mem : a ∈ A \ D := ha ▸ Finset.mem_singleton_self a
    refine ⟨a, (Finset.mem_sdiff.mp ha_mem).1, ?_⟩
    ext x
    simp only [Finset.mem_erase]
    refine ⟨fun ⟨hxa, hxA⟩ ↦ ?_, fun hxD ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp ha_mem).2 (h ▸ hxD),
      hDA hxD⟩⟩
    by_contra hxD
    exact hxa (Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hxA, hxD⟩))
  · rintro ⟨a, haA, rfl⟩
    exact ⟨Finset.erase_subset a A, Finset.card_erase_add_one haA⟩

private theorem card_covers_eq_sub (A : Finset α) :
    #(Finset.univ.filter (fun B : Finset α ↦ A ⊆ B ∧ #A + 1 = #B)) = Fintype.card α - #A := by
  rw [filter_covers_eq_image_insert, Finset.card_image_of_injOn, Finset.card_compl]
  intro a ha b _ hab
  dsimp only at hab
  rw [Finset.mem_coe, Finset.mem_compl] at ha
  have hmem : a ∈ insert b A := by rw [← hab]; exact Finset.mem_insert_self a A
  rcases Finset.mem_insert.mp hmem with heq | haA
  · exact heq
  · exact absurd haA ha

private theorem card_covered_eq_card (A : Finset α) :
    #(Finset.univ.filter (fun D : Finset α ↦ D ⊆ A ∧ #D + 1 = #A)) = #A := by
  rw [filter_covered_eq_image_erase, Finset.card_image_of_injOn (erase_injOn A)]

private theorem upOp_basisVec_apply (A B : Finset α) :
    upOp (basisVec A) B = if A ⊆ B ∧ #A + 1 = #B then 1 else 0 := by
  rw [upOp_apply]
  simp only [basisVec_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

private theorem downOp_basisVec_apply (A B : Finset α) :
    downOp (basisVec A) B = if B ⊆ A ∧ #B + 1 = #A then 1 else 0 := by
  rw [downOp_apply]
  simp only [basisVec_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

private theorem downOp_upOp_sub_upOp_downOp_basisVec (A : Finset α) :
    downOp (upOp (basisVec A)) - upOp (downOp (basisVec A)) =
      ((Fintype.card α : ℚ) - 2 * (#A : ℚ)) • basisVec A := by
  funext C
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply, downOp_apply, upOp_apply]
  simp_rw [upOp_basisVec_apply, downOp_basisVec_apply]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, Finset.filter_filter, Finset.filter_filter]
  by_cases hCA : C = A
  · subst hCA
    simp only [↓reduceIte, mul_one]
    have h1 : Finset.univ.filter (fun B : Finset α ↦ (C ⊆ B ∧ #C + 1 = #B) ∧ C ⊆ B ∧ #C + 1 = #B) =
        Finset.univ.filter (fun B : Finset α ↦ C ⊆ B ∧ #C + 1 = #B) := by ext; simp
    have h2 : Finset.univ.filter (fun D : Finset α ↦ (D ⊆ C ∧ #D + 1 = #C) ∧ D ⊆ C ∧ #D + 1 = #C) =
        Finset.univ.filter (fun D : Finset α ↦ D ⊆ C ∧ #D + 1 = #C) := by ext; simp
    rw [h1, h2, card_covers_eq_sub, card_covered_eq_card, Nat.cast_sub (Finset.card_le_univ C)]
    ring
  · simp only [hCA, ↓reduceIte, mul_zero]
    suffices hcard_eq :
        #(Finset.univ.filter (fun B : Finset α ↦ (C ⊆ B ∧ #C + 1 = #B) ∧ A ⊆ B ∧ #A + 1 = #B)) =
          #(Finset.univ.filter
            (fun D : Finset α ↦ (D ⊆ C ∧ #D + 1 = #C) ∧ D ⊆ A ∧ #D + 1 = #A)) by
      rw [hcard_eq, sub_self]
    by_cases hcond : #C = #A ∧ #(A ∪ C) = #A + 1
    · have hinter : #(A ∩ C) + 1 = #A := by
        have hu := Finset.card_union_add_card_inter A C; omega
      have hS1 : Finset.univ.filter
          (fun B : Finset α ↦ (C ⊆ B ∧ #C + 1 = #B) ∧ A ⊆ B ∧ #A + 1 = #B) = {A ∪ C} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨⟨hCB, _⟩, hAB, _⟩ ↦
          (Finset.eq_of_subset_of_card_le (Finset.union_subset hAB hCB) (by omega)).symm,
          fun h ↦ h ▸ ⟨⟨Finset.subset_union_right, by omega⟩, Finset.subset_union_left,
            hcond.2.symm⟩⟩
      have hS2 : Finset.univ.filter
          (fun D : Finset α ↦ (D ⊆ C ∧ #D + 1 = #C) ∧ D ⊆ A ∧ #D + 1 = #A) = {A ∩ C} := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨⟨hDC, _⟩, hDA, _⟩ ↦
          Finset.eq_of_subset_of_card_le (Finset.subset_inter hDA hDC) (by omega),
          fun h ↦ h ▸ ⟨⟨Finset.inter_subset_right, by omega⟩, Finset.inter_subset_left, hinter⟩⟩
      rw [hS1, hS2, Finset.card_singleton, Finset.card_singleton]
    · have hS1 : Finset.univ.filter
          (fun B : Finset α ↦ (C ⊆ B ∧ #C + 1 = #B) ∧ A ⊆ B ∧ #A + 1 = #B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro B _ ⟨⟨hCB, hcardC⟩, hAB, hcardA⟩
        have hnotSub : ¬C ⊆ A := fun hsub ↦
          hCA (Finset.eq_of_subset_of_card_le hsub (by omega))
        have hlt : #A < #(A ∪ C) := Finset.card_lt_card
          ⟨Finset.subset_union_left, fun h ↦ hnotSub (Finset.subset_union_right.trans h)⟩
        have hle : #(A ∪ C) ≤ #B := Finset.card_le_card (Finset.union_subset hAB hCB)
        exact hcond ⟨by omega, by omega⟩
      have hS2 : Finset.univ.filter
          (fun D : Finset α ↦ (D ⊆ C ∧ #D + 1 = #C) ∧ D ⊆ A ∧ #D + 1 = #A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro D _ ⟨⟨hDC, hcardC⟩, hDA, hcardA⟩
        have hnotSub : ¬A ⊆ C := fun hsub ↦
          hCA (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hlt : #(A ∩ C) < #A := Finset.card_lt_card
          ⟨Finset.inter_subset_left, fun h ↦ hnotSub (h.trans Finset.inter_subset_right)⟩
        have hle : #D ≤ #(A ∩ C) := Finset.card_le_card (Finset.subset_inter hDA hDC)
        have hu := Finset.card_union_add_card_inter A C
        exact hcond ⟨by omega, by omega⟩
      rw [hS1, hS2]

/-- Commutator identity `(d u - u d) x = (|α| - 2k) x` for any vector `x` in the `k`-th layer. -/
theorem downOp_upOp_sub_upOp_downOp {k : ℕ} {x : Finset α → ℚ} (hx : x ∈ layerSubspace α k) :
    downOp (upOp x) - upOp (downOp x) = ((Fintype.card α : ℚ) - 2 * k) • x := by
  conv_lhs => rw [eq_sum_basisVec_of_mem_layerSubspace hx]
  conv_rhs => rw [eq_sum_basisVec_of_mem_layerSubspace hx]
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hcard : #A = k := (Finset.mem_powersetCard.mp hA).2
  rw [← smul_sub, downOp_upOp_sub_upOp_downOp_basisVec, hcard, smul_comm]

/-- Layer-restricted commutator identity `d_{k+1} ∘ u_{k+1} = u_k ∘ d_k + (|α| - 2k) id` on
`V_k`. -/
theorem downLayerOp_comp_upLayerOp_eq {k : ℕ} (hk : 1 ≤ k) :
    (downLayerOp (α := α) (Nat.le_add_left 1 k)).comp
        (upLayerOp (α := α) (Nat.le_add_left 1 k)) =
      (upLayerOp (α := α) hk).comp (downLayerOp (α := α) hk) +
        ((Fintype.card α : ℚ) - 2 * k) • LinearMap.id := by
  ext x A
  have h := congr_fun (downOp_upOp_sub_upOp_downOp x.2) A
  simp only [Nat.add_sub_cancel, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  change downOp (upOp x.1) A = upOp (downOp x.1) A + (↑(Fintype.card α) - 2 * ↑k) * x.1 A
  linarith

/-- Elementwise layer-restricted commutator identity
`(d_{k+1} (u_{k+1} x) : Finset α → ℚ) - u_k (d_k x) = (|α| - 2k) x` for `x ∈ V_k` (`1 ≤ k`). -/
theorem downLayerOp_comp_upLayerOp_sub {k : ℕ} (hk : 1 ≤ k) (x : layerSubspace α k) :
    (downLayerOp (α := α) (Nat.le_add_left 1 k)
        (upLayerOp (α := α) (Nat.le_add_left 1 k) x) : Finset α → ℚ) -
      (upLayerOp (α := α) hk (downLayerOp (α := α) hk x) : Finset α → ℚ) =
      ((Fintype.card α : ℚ) - 2 * k) • (x : Finset α → ℚ) :=
  downOp_upOp_sub_upOp_downOp x.2

/-- Norm difference identity `⟨u x, u x⟩ - ⟨d x, d x⟩ = (|α| - 2k) ⟨x, x⟩` for `x ∈ V_k`. -/
theorem cubeInner_upOp_self_sub_downOp_self {k : ℕ} {x : Finset α → ℚ}
    (hx : x ∈ layerSubspace α k) :
    cubeInner (upOp x) (upOp x) - cubeInner (downOp x) (downOp x) =
      ((Fintype.card α : ℚ) - 2 * k) * cubeInner x x := by
  rw [← cubeInner_downOp_right, cubeInner_downOp_left, ← cubeInner_sub_right,
    downOp_upOp_sub_upOp_downOp hx, cubeInner_smul_right]

variable (α) in
/-- Primitive harmonic subspace `W_j = V_j ∩ ker d` of `j`-layer vectors annihilated by `downOp`. -/
def kerSubspace (j : ℕ) : Submodule ℚ (Finset α → ℚ) :=
  layerSubspace α j ⊓ LinearMap.ker downOp

@[simp]
theorem mem_kerSubspace_iff {j : ℕ} {x : Finset α → ℚ} :
    x ∈ kerSubspace α j ↔ x ∈ layerSubspace α j ∧ downOp x = 0 :=
  Submodule.mem_inf.trans (and_congr_right' LinearMap.mem_ker)

variable (α) in
/-- At degree `0`, the primitive harmonic subspace `W_0` equals `V_0`. -/
theorem kerSubspace_zero : kerSubspace α 0 = layerSubspace α 0 :=
  inf_eq_left.mpr fun _ hx ↦ downOp_eq_zero_of_mem_layerSubspace_zero hx

/-- Injectivity of the restricted up map `u_j : V_{j-1} → V_j` for `1 ≤ j` and `2j ≤ |α|`. -/
theorem upLayerOp_injective {j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ Fintype.card α) :
    Function.Injective (upLayerOp (α := α) hj) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Subtype.ext_iff] at hx
  change upOp x.1 = 0 at hx
  have hnorm := cubeInner_upOp_self_sub_downOp_self x.2
  rw [hx, cubeInner_zero_left, zero_sub] at hnorm
  have hnonneg_down : 0 ≤ cubeInner (downOp x.1) (downOp x.1) := cubeInner_self_nonneg _
  have hnonneg_self : 0 ≤ cubeInner x.1 x.1 := cubeInner_self_nonneg _
  have hcoef : (2 : ℚ) ≤ (Fintype.card α : ℚ) - 2 * ((j - 1 : ℕ) : ℚ) := by
    have hnat : 2 + 2 * (j - 1) ≤ Fintype.card α := by omega
    have hcast : (2 : ℚ) + 2 * ((j - 1 : ℕ) : ℚ) ≤ (Fintype.card α : ℚ) := by exact_mod_cast hnat
    linarith
  have hprod_nonneg :
      0 ≤ ((Fintype.card α : ℚ) - 2 * ((j - 1 : ℕ) : ℚ)) * cubeInner x.1 x.1 :=
    mul_nonneg (by linarith) hnonneg_self
  have hprod_zero :
      ((Fintype.card α : ℚ) - 2 * ((j - 1 : ℕ) : ℚ)) * cubeInner x.1 x.1 = 0 := by linarith
  rcases mul_eq_zero.mp hprod_zero with hc | hx0
  · linarith
  · exact Subtype.ext (cubeInner_self_eq_zero.mp hx0)

/-- Surjectivity of the restricted down map `d_j : V_j → V_{j-1}` for `1 ≤ j` and `2j ≤ |α|`. -/
theorem downLayerOp_surjective {j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ Fintype.card α) :
    Function.Surjective (downLayerOp (α := α) hj) := by
  let T : layerSubspace α (j - 1) →ₗ[ℚ] layerSubspace α (j - 1) :=
    (downLayerOp (α := α) hj).comp (upLayerOp (α := α) hj)
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hz
    change downOp (upOp z.1) = 0 at hz
    have hinner : cubeInner (upOp z.1) (upOp z.1) = 0 := by
      rw [← cubeInner_downOp_right, hz, cubeInner_zero_right]
    have hup : upLayerOp hj z = 0 := Subtype.ext (cubeInner_self_eq_zero.mp hinner)
    exact upLayerOp_injective hj h2j (hup.trans (map_zero _).symm)
  intro y
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hT_inj y
  exact ⟨upLayerOp hj z, hz⟩

private def kerSubspaceEquivKerDownLayerOp {j : ℕ} (hj : 1 ≤ j) :
    kerSubspace α j ≃ₗ[ℚ] LinearMap.ker (downLayerOp (α := α) hj) where
  toFun x := ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1.1, ⟨y.1.2, congr_arg Subtype.val y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (α) in
/-- Dimension of `W_0` equals `1`. -/
theorem finrank_kerSubspace_zero : Module.finrank ℚ (kerSubspace α 0) = 1 := by
  rw [kerSubspace_zero, finrank_layerSubspace, Nat.choose_zero_right]

/-- Dimension formula `dim W_j = C(|α|, j) - C(|α|, j - 1)` for `1 ≤ j` and `2j ≤ |α|`. -/
theorem finrank_kerSubspace {j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ Fintype.card α) :
    Module.finrank ℚ (kerSubspace α j) =
      (Fintype.card α).choose j - (Fintype.card α).choose (j - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (downLayerOp (α := α) hj)
  have hrange : LinearMap.range (downLayerOp (α := α) hj) = ⊤ :=
    LinearMap.range_eq_top.mpr (downLayerOp_surjective hj h2j)
  rw [hrange, finrank_top, finrank_layerSubspace, finrank_layerSubspace,
    ← (kerSubspaceEquivKerDownLayerOp hj).finrank_eq] at hrn
  omega

end LayersAndOperators

/-! ### 4. Iterated Commutator and Orthogonal Harmonic Decomposition -/

private theorem choose_pred_le_choose_of_two_mul_le {n j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    n.choose (j - 1) ≤ n.choose j := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (downLayerOp (α := Fin n) hj)
  have h2j' : 2 * j ≤ Fintype.card (Fin n) := by simpa using h2j
  have hrange : LinearMap.range (downLayerOp (α := Fin n) hj) = ⊤ :=
    LinearMap.range_eq_top.mpr (downLayerOp_surjective hj h2j')
  rw [hrange, finrank_top, finrank_layerSubspace, finrank_layerSubspace, Fintype.card_fin] at hrn
  omega

private def iterDownUpScalar (n j : ℕ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => ((m : ℚ) + 1) * ((n : ℚ) - 2 * j - m) * iterDownUpScalar n j m

private theorem iterDownUpScalar_pos {n j m : ℕ} (h2 : 2 * (j + m) ≤ n) :
    0 < iterDownUpScalar n j m := by
  induction m with
  | zero => simp [iterDownUpScalar]
  | succ m ih =>
    rw [iterDownUpScalar]
    have hm1 : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have hm2 : (0 : ℚ) < (n : ℚ) - 2 * j - m := by
      have hlt : 2 * j + m + 1 ≤ n := by omega
      have hle : (2 * j + m : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hlt
      linarith
    exact mul_pos (mul_pos hm1 hm2) (ih (by omega))

section HarmonicDecomposition

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem downOp_upOp_pow_succ_of_mem_kerSubspace {j : ℕ} (m : ℕ) {x : Finset α → ℚ}
    (hx : x ∈ kerSubspace α j) :
    downOp ((upOp ^ (m + 1)) x) =
      (((m : ℚ) + 1) * ((Fintype.card α : ℚ) - 2 * j - m)) • ((upOp ^ m) x) := by
  induction m with
  | zero =>
    have h := downOp_upOp_sub_upOp_downOp hx.1
    rw [hx.2, map_zero, sub_zero] at h
    simpa using h
  | succ m ih =>
    have hpow_mem : (upOp ^ (m + 1)) x ∈ layerSubspace α (j + (m + 1)) :=
      upOp_pow_mem_layerSubspace (m + 1) hx.1
    have hcomm := downOp_upOp_sub_upOp_downOp hpow_mem
    have hdu : downOp ((upOp ^ (m + 2)) x) =
        upOp (downOp ((upOp ^ (m + 1)) x)) +
          ((Fintype.card α : ℚ) - 2 * ((j + (m + 1) : ℕ) : ℚ)) • ((upOp ^ (m + 1)) x) := by
      rw [pow_succ' upOp (m + 1), mul_apply_eq_comp, ← sub_eq_iff_eq_add']
      exact hcomm
    rw [hdu, ih, map_smul, ← mul_apply_eq_comp, ← pow_succ' upOp m, ← add_smul]
    congr 1; push_cast; ring

/-- Iterated commutator formula `d (u^l x) = l (|α| - 2j - l + 1) u^{l-1} x` for `x ∈ W_j` and
`1 ≤ l`. -/
theorem downOp_upOp_pow_of_mem_kerSubspace {j l : ℕ} (hl : 1 ≤ l) {x : Finset α → ℚ}
    (hx : x ∈ kerSubspace α j) :
    downOp ((upOp ^ l) x) =
      ((l : ℚ) * ((Fintype.card α : ℚ) - 2 * j - l + 1)) • ((upOp ^ (l - 1)) x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Nat.add_sub_cancel, downOp_upOp_pow_succ_of_mem_kerSubspace m hx]
  congr 1; push_cast; ring

private theorem downOp_pow_upOp_pow_of_mem_kerSubspace {j : ℕ} (m : ℕ) {x : Finset α → ℚ}
    (hx : x ∈ kerSubspace α j) :
    (downOp ^ m) ((upOp ^ m) x) = iterDownUpScalar (Fintype.card α) j m • x := by
  induction m with
  | zero => simp [iterDownUpScalar]
  | succ m ih =>
    rw [pow_succ downOp m, mul_apply_eq_comp, downOp_upOp_pow_succ_of_mem_kerSubspace m hx,
      map_smul, ih, smul_smul, iterDownUpScalar]

private theorem downOp_pow_upOp_pow_eq_zero_of_lt {j m r : ℕ} (hmr : m < r) {x : Finset α → ℚ}
    (hx : x ∈ kerSubspace α j) :
    (downOp ^ r) ((upOp ^ m) x) = 0 := by
  have hr : r = (r - m - 1) + 1 + m := by omega
  rw [hr, pow_add, mul_apply_eq_comp, downOp_pow_upOp_pow_of_mem_kerSubspace m hx, pow_succ,
    mul_apply_eq_comp, map_smul, hx.2, smul_zero, map_zero]

variable (α) in
/-- Lifted harmonic subspace `u^{k-j} W_j` inside the `k`-th hypercube layer. -/
def harmonicPiece (k j : ℕ) : Submodule ℚ (Finset α → ℚ) :=
  (kerSubspace α j).map (upOp ^ (k - j))

/-- Each lifted harmonic piece `u^{k-j} W_j` (`j ≤ k`) is contained in `V_k`. -/
theorem harmonicPiece_le_layerSubspace {k j : ℕ} (hjk : j ≤ k) :
    harmonicPiece α k j ≤ layerSubspace α k := by
  rintro _ ⟨x, hx, rfl⟩
  have h := upOp_pow_mem_layerSubspace (k - j) hx.1
  rwa [Nat.add_sub_of_le hjk] at h

/-- Distinct lifted harmonic pieces `u^{k-i} W_i` and `u^{k-j} W_j` (`i ≠ j`) are orthogonal. -/
theorem cubeInner_eq_zero_of_mem_harmonicPiece {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k)
    (hij : i ≠ j) {x y : Finset α → ℚ} (hx : x ∈ harmonicPiece α k i)
    (hy : y ∈ harmonicPiece α k j) :
    cubeInner x y = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [cubeInner_comm, ← cubeInner_downOp_pow_left (k - i),
      downOp_pow_upOp_pow_eq_zero_of_lt (by omega) hy₀, cubeInner_zero_left]
  · exact absurd rfl hij
  · rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [← cubeInner_downOp_pow_left (k - j),
      downOp_pow_upOp_pow_eq_zero_of_lt (by omega) hx₀, cubeInner_zero_left]

private noncomputable def kerSubspaceEquivHarmonicPiece {k j : ℕ} (hjk : j ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) :
    kerSubspace α j ≃ₗ[ℚ] harmonicPiece α k j :=
  LinearEquiv.ofBijective
    (((upOp ^ (k - j)).comp (kerSubspace α j).subtype).codRestrict (harmonicPiece α k j)
      fun x ↦ ⟨x.1, x.2, rfl⟩)
    ⟨by
      intro x y hxy
      have hval : (upOp ^ (k - j)) x.1 = (upOp ^ (k - j)) y.1 := congr_arg Subtype.val hxy
      have hsub_mem : x.1 - y.1 ∈ kerSubspace α j := Submodule.sub_mem _ x.2 y.2
      have hsub_up : (upOp ^ (k - j)) (x.1 - y.1) = 0 := by rw [map_sub, hval, sub_self]
      have hdown := downOp_pow_upOp_pow_of_mem_kerSubspace (k - j) hsub_mem
      rw [hsub_up, map_zero, eq_comm, smul_eq_zero] at hdown
      have hpos : 0 < iterDownUpScalar (Fintype.card α) j (k - j) :=
        iterDownUpScalar_pos (by omega)
      rcases hdown with hc | hxy0
      · linarith
      · exact Subtype.ext (sub_eq_zero.mp hxy0),
    fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- `upOp ^ (k - j)` maps `W_j` isomorphically onto `harmonicPiece α k j` for `j ≤ k` and
`2k ≤ |α|`. -/
theorem finrank_harmonicPiece_eq_finrank_kerSubspace {k j : ℕ} (hjk : j ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) :
    Module.finrank ℚ (harmonicPiece α k j) = Module.finrank ℚ (kerSubspace α j) := by
  exact (kerSubspaceEquivHarmonicPiece hjk h2k).symm.finrank_eq

/-- Dimension of the `0`-th harmonic piece `u^k W_0` equals `1` for `2k ≤ |α|`. -/
theorem finrank_harmonicPiece_zero {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) :
    Module.finrank ℚ (harmonicPiece α k 0) = 1 := by
  rw [finrank_harmonicPiece_eq_finrank_kerSubspace (Nat.zero_le k) h2k, finrank_kerSubspace_zero]

/-- Dimension formula `dim(u^{k-j} W_j) = C(|α|, j) - C(|α|, j - 1)` for `1 ≤ j ≤ k` and
`2k ≤ |α|`. -/
theorem finrank_harmonicPiece {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) :
    Module.finrank ℚ (harmonicPiece α k j) =
      (Fintype.card α).choose j - (Fintype.card α).choose (j - 1) := by
  rw [finrank_harmonicPiece_eq_finrank_kerSubspace hjk h2k, finrank_kerSubspace hj (by omega)]

/-- Mutual independence of the harmonic summands `(u^{k-j} W_j)_{0 ≤ j ≤ k}`. -/
theorem iSupIndep_harmonicPiece {k : ℕ} :
    iSupIndep (fun j : Fin (k + 1) ↦ harmonicPiece α k j.1) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hxi hxsup
  have hle : (⨆ (j : Fin (k + 1)) (_ : j ≠ i), harmonicPiece α k j.1) ≤
      LinearMap.ker (cubeInnerLeftLinear x) := by
    refine iSup₂_le fun j hji y hy ↦ ?_
    rw [LinearMap.mem_ker]
    exact cubeInner_eq_zero_of_mem_harmonicPiece (Nat.lt_succ_iff.mp i.2)
      (Nat.lt_succ_iff.mp j.2) (fun hval ↦ hji (Fin.ext hval.symm)) hxi hy
  exact cubeInner_self_eq_zero.mp (hle hxsup)

variable (α) in
private def harmonicSumMap (k : ℕ) :
    (∀ j : Fin (k + 1), harmonicPiece α k j.1) →ₗ[ℚ] layerSubspace α k where
  toFun f :=
    ⟨∑ j : Fin (k + 1), (f j).1,
      Submodule.sum_mem _ fun j _ ↦
        harmonicPiece_le_layerSubspace (Nat.lt_succ_iff.mp j.2) (f j).2⟩
  map_add' _ _ := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (by simp [Finset.smul_sum])

variable (α) in
private theorem harmonicSumMap_injective (k : ℕ) :
    Function.Injective (harmonicSumMap α k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, Subtype.ext_iff] at hf
  change ∑ j : Fin (k + 1), (f j).1 = 0 at hf
  funext i
  apply Subtype.ext
  have hinner : cubeInner (f i).1 (∑ j : Fin (k + 1), (f j).1) = 0 := by
    rw [hf, cubeInner_zero_right]
  rw [cubeInner_sum_right, Finset.sum_eq_single i] at hinner
  · exact cubeInner_self_eq_zero.mp hinner
  · intro j _ hji
    exact cubeInner_eq_zero_of_mem_harmonicPiece (Nat.lt_succ_iff.mp i.2)
      (Nat.lt_succ_iff.mp j.2) (fun hval ↦ hji (Fin.ext hval.symm)) (f i).2 (f j).2
  · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot

private theorem sum_finrank_harmonicPiece_range {k m : ℕ} (hmk : m ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) :
    ∑ j ∈ Finset.range (m + 1), Module.finrank ℚ (harmonicPiece α k j) =
      (Fintype.card α).choose m := by
  induction m with
  | zero => rw [Finset.sum_range_one, finrank_harmonicPiece_zero h2k, Nat.choose_zero_right]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega),
      finrank_harmonicPiece (Nat.le_add_left 1 m) hmk h2k]
    simp only [Nat.add_sub_cancel]
    have hle : (Fintype.card α).choose m ≤ (Fintype.card α).choose (m + 1) :=
      choose_pred_le_choose_of_two_mul_le (Nat.le_add_left 1 m) (by omega)
    omega

private noncomputable def harmonicDecompEquiv {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) :
    (∀ j : Fin (k + 1), harmonicPiece α k j.1) ≃ₗ[ℚ] layerSubspace α k := by
  have hinj : Function.Injective (harmonicSumMap α k) := harmonicSumMap_injective α k
  have hdim : Module.finrank ℚ (∀ j : Fin (k + 1), harmonicPiece α k j.1) =
      Module.finrank ℚ (layerSubspace α k) := by
    rw [Module.finrank_pi_fintype, Fin.sum_univ_eq_sum_range
      (fun j ↦ Module.finrank ℚ (harmonicPiece α k j)),
      sum_finrank_harmonicPiece_range le_rfl h2k, finrank_layerSubspace]
  exact LinearEquiv.ofBijective (harmonicSumMap α k)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Orthogonal decomposition `⨆_{j : Fin (k + 1)} u^{k-j} W_j = V_k` for `2k ≤ |α|`. -/
theorem iSup_harmonicPiece_eq_layerSubspace {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) :
    (⨆ j : Fin (k + 1), harmonicPiece α k j.1) = layerSubspace α k := by
  apply le_antisymm
  · exact iSup_le fun j ↦ harmonicPiece_le_layerSubspace (Nat.lt_succ_iff.mp j.2)
  · intro v hv
    let f := (harmonicDecompEquiv h2k).symm ⟨v, hv⟩
    have hv_eq : v = ∑ j : Fin (k + 1), (f j).1 :=
      congr_arg Subtype.val ((harmonicDecompEquiv h2k).apply_symm_apply ⟨v, hv⟩).symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      le_iSup (fun i : Fin (k + 1) ↦ harmonicPiece α k i.1) j (f j).2

/-- Finset-range form of the orthogonal decomposition `⨆_{j < k + 1} u^{k-j} W_j = V_k`. -/
theorem iSup_range_harmonicPiece_eq_layerSubspace {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) :
    (⨆ j ∈ Finset.range (k + 1), harmonicPiece α k j) = layerSubspace α k := by
  rw [← iSup_harmonicPiece_eq_layerSubspace h2k]
  exact le_antisymm
    (iSup₂_le fun j hj ↦
      le_iSup (fun i : Fin (k + 1) ↦ harmonicPiece α k i.1) ⟨j, Finset.mem_range.mp hj⟩)
    (iSup_le fun j ↦ le_biSup (fun i ↦ harmonicPiece α k i) (Finset.mem_range.mpr j.2))

/-- Orthogonal projection component of `v ∈ V_k` in the `j`-th harmonic piece `u^{k-j} W_j`
(totalized to `0` outside `2k ≤ |α|`, `v ∈ V_k`, and `j ≤ k`). -/
noncomputable def harmonicComp (k j : ℕ) (v : Finset α → ℚ) : Finset α → ℚ := by
  classical
  exact
    if h : 2 * k ≤ Fintype.card α ∧ v ∈ layerSubspace α k ∧ j ≤ k then
      ((harmonicDecompEquiv h.1).symm ⟨v, h.2.1⟩ ⟨j, Nat.lt_succ_of_le h.2.2⟩).1
    else 0

@[simp]
theorem harmonicComp_mem (k j : ℕ) (v : Finset α → ℚ) :
    harmonicComp k j v ∈ harmonicPiece α k j := by
  classical
  rw [harmonicComp]
  split_ifs with h
  · exact ((harmonicDecompEquiv h.1).symm ⟨v, h.2.1⟩ ⟨j, Nat.lt_succ_of_le h.2.2⟩).2
  · exact Submodule.zero_mem _

/-- Every harmonic component `harmonicComp k j v` (`j ≤ k`) lies in `V_k`. -/
theorem harmonicComp_mem_layerSubspace {k j : ℕ} (hjk : j ≤ k) (v : Finset α → ℚ) :
    harmonicComp k j v ∈ layerSubspace α k :=
  harmonicPiece_le_layerSubspace hjk (harmonicComp_mem k j v)

/-- `harmonicComp k j v` vanishes for `k < j`. -/
theorem harmonicComp_eq_zero_of_gt {k j : ℕ} (hjk : k < j) (v : Finset α → ℚ) :
    harmonicComp k j v = 0 := by
  classical
  rw [harmonicComp]
  split_ifs with h
  · omega
  · rfl

@[simp]
theorem harmonicComp_zero_vec (k j : ℕ) : harmonicComp k j (0 : Finset α → ℚ) = 0 := by
  classical
  rw [harmonicComp]
  split_ifs with h
  · change (((harmonicDecompEquiv h.1).symm 0) ⟨j, Nat.lt_succ_of_le h.2.2⟩).1 = 0
    simp
  · rfl

/-- Sum of harmonic components `∑_{j=0}^k harmonicComp k j v = v` for `v ∈ V_k` (`2k ≤ |α|`). -/
theorem sum_harmonicComp_eq {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) {v : Finset α → ℚ}
    (hv : v ∈ layerSubspace α k) :
    ∑ j ∈ Finset.range (k + 1), harmonicComp k j v = v := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ harmonicComp k j v)]
  have hterm : ∀ j : Fin (k + 1),
      harmonicComp k j.1 v = ((harmonicDecompEquiv h2k).symm ⟨v, hv⟩ j).1 := by
    intro j
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    rw [harmonicComp]
    split_ifs with h
    · rfl
    · exact absurd ⟨h2k, hv, hj⟩ h
  simp_rw [hterm]
  exact congr_arg Subtype.val ((harmonicDecompEquiv h2k).apply_symm_apply ⟨v, hv⟩)

/-- Orthogonality of harmonic components of distinct degrees `i ≠ j`. -/
theorem cubeInner_harmonicComp_eq_zero {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) (hij : i ≠ j)
    (u v : Finset α → ℚ) :
    cubeInner (harmonicComp k i u) (harmonicComp k j v) = 0 :=
  cubeInner_eq_zero_of_mem_harmonicPiece hik hjk hij (harmonicComp_mem k i u)
    (harmonicComp_mem k j v)

/-- Pythagorean norm decomposition `⟨v, v⟩ = ∑_{j=0}^k ⟨v_j, v_j⟩` across harmonic pieces. -/
theorem cubeInner_self_eq_sum_harmonicComp {k : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    {v : Finset α → ℚ} (hv : v ∈ layerSubspace α k) :
    cubeInner v v =
      ∑ j ∈ Finset.range (k + 1), cubeInner (harmonicComp k j v) (harmonicComp k j v) := by
  conv_lhs => rw [← sum_harmonicComp_eq h2k hv]
  rw [cubeInner_sum_left]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [cubeInner_sum_right, Finset.sum_eq_single i]
  · intro j hj hji
    exact cubeInner_harmonicComp_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hji.symm v v
  · exact fun hnot ↦ absurd hi hnot

/-- Uniqueness of the decomposition of `v ∈ V_k` into harmonic summands `u^{k-j} W_j`. -/
theorem harmonicComp_unique {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) {v : Finset α → ℚ}
    (hv : v ∈ layerSubspace α k) {f : ℕ → Finset α → ℚ}
    (hf_mem : ∀ j ≤ k, f j ∈ harmonicPiece α k j)
    (hf_sum : ∑ j ∈ Finset.range (k + 1), f j = v) {j : ℕ} (hjk : j ≤ k) :
    f j = harmonicComp k j v := by
  let g : ∀ i : Fin (k + 1), harmonicPiece α k i.1 :=
    fun i ↦ ⟨f i.1, hf_mem i.1 (Nat.lt_succ_iff.mp i.2)⟩
  let h : ∀ i : Fin (k + 1), harmonicPiece α k i.1 :=
    fun i ↦ ⟨harmonicComp k i.1 v, harmonicComp_mem k i.1 v⟩
  have hmap : harmonicSumMap α k g = harmonicSumMap α k h := by
    apply Subtype.ext
    change (∑ i : Fin (k + 1), f i.1) = ∑ i : Fin (k + 1), harmonicComp k i.1 v
    rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range (fun i ↦ harmonicComp k i v),
      hf_sum, sum_harmonicComp_eq h2k hv]
  exact congr_arg Subtype.val (congr_fun (harmonicSumMap_injective α k hmap)
    ⟨j, Nat.lt_succ_of_le hjk⟩)

/-- Idempotence of `harmonicComp` on elements of `harmonicPiece α k m`. -/
theorem harmonicComp_of_mem_harmonicPiece {k m j : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (hmk : m ≤ k) (hjk : j ≤ k) {z : Finset α → ℚ} (hz : z ∈ harmonicPiece α k m) :
    harmonicComp k j z = if j = m then z else 0 := by
  have hz_layer : z ∈ layerSubspace α k := harmonicPiece_le_layerSubspace hmk hz
  symm
  refine harmonicComp_unique h2k hz_layer (f := fun i ↦ if i = m then z else 0) ?_ ?_ hjk
  · intro i _
    split_ifs with him
    · exact him ▸ hz
    · exact Submodule.zero_mem _
  · rw [Finset.sum_ite_eq']; simp [Finset.mem_range, Nat.lt_succ_of_le hmk]

/-- Additivity of `harmonicComp k j` on `V_k` (`2k ≤ |α|`, `j ≤ k`). -/
theorem harmonicComp_add {k j : ℕ} (h2k : 2 * k ≤ Fintype.card α) (hjk : j ≤ k)
    {u v : Finset α → ℚ} (hu : u ∈ layerSubspace α k) (hv : v ∈ layerSubspace α k) :
    harmonicComp k j (u + v) = harmonicComp k j u + harmonicComp k j v := by
  symm
  refine harmonicComp_unique h2k (Submodule.add_mem _ hu hv)
    (f := fun i ↦ harmonicComp k i u + harmonicComp k i v)
    (fun i _ ↦ Submodule.add_mem _ (harmonicComp_mem k i u) (harmonicComp_mem k i v)) ?_ hjk
  rw [Finset.sum_add_distrib, sum_harmonicComp_eq h2k hu, sum_harmonicComp_eq h2k hv]

/-- Scalar homogeneity of `harmonicComp k j` on `V_k` (`2k ≤ |α|`, `j ≤ k`). -/
theorem harmonicComp_smul {k j : ℕ} (h2k : 2 * k ≤ Fintype.card α) (hjk : j ≤ k) (c : ℚ)
    {v : Finset α → ℚ} (hv : v ∈ layerSubspace α k) :
    harmonicComp k j (c • v) = c • harmonicComp k j v := by
  symm
  refine harmonicComp_unique h2k (Submodule.smul_mem _ c hv)
    (f := fun i ↦ c • harmonicComp k i v)
    (fun i _ ↦ Submodule.smul_mem _ c (harmonicComp_mem k i v)) ?_ hjk
  rw [← Finset.smul_sum, sum_harmonicComp_eq h2k hv]

/-- Subtraction linearity of `harmonicComp k j` on `V_k` (`2k ≤ |α|`, `j ≤ k`). -/
theorem harmonicComp_sub {k j : ℕ} (h2k : 2 * k ≤ Fintype.card α) (hjk : j ≤ k)
    {u v : Finset α → ℚ} (hu : u ∈ layerSubspace α k) (hv : v ∈ layerSubspace α k) :
    harmonicComp k j (u - v) = harmonicComp k j u - harmonicComp k j v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ v,
    harmonicComp_add h2k hjk hu (Submodule.smul_mem _ (-1) hv),
    harmonicComp_smul h2k hjk (-1) hv, neg_one_smul, ← sub_eq_add_neg]

end HarmonicDecomposition

/-! ### 5. Spectrum of `u^2 d^2` and `d^2 u^2` on the Middle Layer and Degree 0 / 1 Structure -/

private theorem four_choose_poly_eq (j : ℕ) :
    ((j + 2 : ℚ) * (j + 1) * j * (j - 1)) = (24 * (j + 2).choose 4 : ℚ) := by
  rcases j with _ | t
  · have hc : (2 : ℕ).choose 4 = 0 := by decide
    simp [hc]
  · have hdesc := Nat.descFactorial_eq_factorial_mul_choose (t + 3) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel,
      Nat.reduceSubDiff, mul_one] at hdesc
    have hfact : (4 : ℕ).factorial = 24 := by decide
    rw [hfact] at hdesc
    have hcast : ((t * ((t + 1) * ((t + 2) * (t + 3))) : ℕ) : ℚ) =
        (24 * (t + 3).choose 4 : ℚ) := by exact_mod_cast hdesc
    push_cast at hcast ⊢; linarith

section MiddleLayerSpectrum

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem upOp_sq_downOp_sq_poly_of_mem_harmonicPiece {k m : ℕ}
    (hcard : Fintype.card α = 2 * k) (hmk : m ≤ k) {z : Finset α → ℚ}
    (hz : z ∈ harmonicPiece α k m) :
    (upOp ^ 2) ((downOp ^ 2) z) =
      (((k - m : ℕ) + 2 : ℚ) * ((k - m : ℕ) + 1) * (k - m : ℕ) * ((k - m : ℕ) - 1)) • z := by
  rcases hz with ⟨x, hx, rfl⟩
  obtain ⟨_, hx_ker⟩ := mem_kerSubspace_iff.mp hx
  set j := k - m
  have hkm : m + j = k := Nat.add_sub_of_le hmk
  rcases j with _ | _ | r
  · rw [pow_zero, one_apply_eq_self, pow_two downOp, mul_apply_eq_comp, hx_ker, map_zero, map_zero]
    simp
  · have hd1 := downOp_upOp_pow_of_mem_kerSubspace (le_refl 1) hx
    rw [pow_one, Nat.sub_self, pow_zero, one_apply_eq_self] at hd1
    rw [pow_one, pow_two downOp, mul_apply_eq_comp, hd1, map_smul, hx_ker, smul_zero, map_zero]
    simp
  · have hd1 := downOp_upOp_pow_of_mem_kerSubspace (Nat.le_add_left 1 (r + 1)) hx
    have hd2 := downOp_upOp_pow_of_mem_kerSubspace (Nat.le_add_left 1 r) hx
    simp only [Nat.add_sub_cancel] at hd1 hd2
    have hu_rejoin : (upOp ^ 2) ((upOp ^ r) x) = (upOp ^ (r + 2)) x := by
      rw [← mul_apply_eq_comp, ← pow_add, add_comm]
    rw [pow_two downOp, mul_apply_eq_comp, hd1, map_smul, hd2, smul_smul, map_smul, hu_rejoin]
    congr 1; rw [hcard, ← hkm]; push_cast; ring

/-- On the middle layer (`|α| = 2k`), `u^2 d^2` acts on `u^{k-m} W_m` by the eigenvalue
`24 C(k - m + 2, 4)`. -/
theorem upOp_sq_downOp_sq_of_mem_harmonicPiece {k m : ℕ} (hcard : Fintype.card α = 2 * k)
    (hmk : m ≤ k) {z : Finset α → ℚ} (hz : z ∈ harmonicPiece α k m) :
    (upOp ^ 2) ((downOp ^ 2) z) = (24 * (k - m + 2).choose 4 : ℚ) • z := by
  rw [upOp_sq_downOp_sq_poly_of_mem_harmonicPiece hcard hmk hz, ← four_choose_poly_eq (k - m)]

/-- Eigenvalue action of `u^2 d^2` on `u^j W_{k-j}` (`j ≤ k`) when `|α| = 2k`, in both falling
polynomial and binomial form. -/
theorem upOp_sq_downOp_sq_of_mem_harmonicPiece_sub {k j : ℕ} (hcard : Fintype.card α = 2 * k)
    (hjk : j ≤ k) {z : Finset α → ℚ} (hz : z ∈ harmonicPiece α k (k - j)) :
    (upOp ^ 2) ((downOp ^ 2) z) = ((j + 2 : ℚ) * (j + 1) * j * (j - 1)) • z ∧
      ((j + 2 : ℚ) * (j + 1) * j * (j - 1)) = (24 * (j + 2).choose 4 : ℚ) := by
  have hsub : k - (k - j) = j := Nat.sub_sub_self hjk
  refine ⟨?_, four_choose_poly_eq j⟩
  simpa [hsub] using upOp_sq_downOp_sq_poly_of_mem_harmonicPiece hcard (Nat.sub_le k j) hz

/-- Symmetry identity `d^2 u^2 v = u^2 d^2 v` on the middle layer `V_k` when `|α| = 2k`. -/
theorem downOp_sq_upOp_sq_eq_upOp_sq_downOp_sq {k : ℕ} (hcard : Fintype.card α = 2 * k)
    {v : Finset α → ℚ} (hv : v ∈ layerSubspace α k) :
    (downOp ^ 2) ((upOp ^ 2) v) = (upOp ^ 2) ((downOp ^ 2) v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hup_zero : ∀ w : Finset α → ℚ, upOp w = 0 := fun w ↦ funext fun B ↦ by
      rw [upOp_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hcardB : #B ≤ Fintype.card α := Finset.card_le_univ B
      have hAB : #A + 1 = #B := (Finset.mem_filter.mp hA).2.2
      omega
    have hdown_zero : ∀ w : Finset α → ℚ, downOp w = 0 := fun w ↦ funext fun B ↦ by
      rw [downOp_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hcardA : #A ≤ Fintype.card α := Finset.card_le_univ A
      have hBA : #B + 1 = #A := (Finset.mem_filter.mp hA).2.2
      omega
    simp only [pow_two, mul_apply_eq_comp, hup_zero, hdown_zero]
  · have h0 : downOp (upOp v) = upOp (downOp v) := by
      have hc := downOp_upOp_sub_upOp_downOp hv
      rw [hcard] at hc; push_cast at hc
      rw [sub_self, zero_smul, sub_eq_zero] at hc; exact hc
    have h1 : downOp (upOp (upOp v)) = upOp (upOp (downOp v)) - (2 : ℚ) • upOp v := by
      have hc := downOp_upOp_sub_upOp_downOp (upOp_mem_layerSubspace hv)
      rw [hcard, h0] at hc
      have hcoef : ((2 * k : ℕ) : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) = -2 := by push_cast; ring
      rw [hcoef] at hc; funext B
      have hcB := congr_fun hc B
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcB ⊢; linarith
    have hdv_mem : downOp v ∈ layerSubspace α (k - 1) := downOp_mem_layerSubspace hk hv
    have hudv_mem : upOp (downOp v) ∈ layerSubspace α k := by
      have h := upOp_mem_layerSubspace hdv_mem; rwa [Nat.sub_add_cancel hk] at h
    have h2 : downOp (upOp (upOp (downOp v))) = upOp (downOp (upOp (downOp v))) := by
      have hc := downOp_upOp_sub_upOp_downOp hudv_mem
      rw [hcard] at hc; push_cast at hc
      rw [sub_self, zero_smul, sub_eq_zero] at hc; exact hc
    have h3 : downOp (upOp (downOp v)) = upOp (downOp (downOp v)) + (2 : ℚ) • downOp v := by
      have hc := downOp_upOp_sub_upOp_downOp hdv_mem
      rw [hcard] at hc
      have hcoef : ((2 * k : ℕ) : ℚ) - 2 * ((k - 1 : ℕ) : ℚ) = 2 := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [hcoef] at hc; funext B
      have hcB := congr_fun hc B
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcB ⊢; linarith
    simp only [pow_two, mul_apply_eq_comp]
    rw [h1, map_sub, map_smul, h2, h3, map_add, map_smul, h0, add_sub_cancel_right]

/-- Equality `⟨u^2 v, u^2 v⟩ = ⟨v, u^2 d^2 v⟩` on the middle layer `V_k` (`|α| = 2k`). -/
theorem cubeInner_upOp_sq_self_eq {k : ℕ} (hcard : Fintype.card α = 2 * k) {v : Finset α → ℚ}
    (hv : v ∈ layerSubspace α k) :
    cubeInner ((upOp ^ 2) v) ((upOp ^ 2) v) = cubeInner v ((upOp ^ 2) ((downOp ^ 2) v)) := by
  rw [cubeInner_comm, ← cubeInner_downOp_pow_left 2, cubeInner_comm,
    downOp_sq_upOp_sq_eq_upOp_sq_downOp_sq hcard hv]

/-- Spectral expansion of `⟨v, u^2 d^2 v⟩` on the middle layer `V_k` (`|α| = 2k`). -/
theorem cubeInner_upOp_sq_downOp_sq_eq_sum {k : ℕ} (hcard : Fintype.card α = 2 * k)
    {v : Finset α → ℚ} (hv : v ∈ layerSubspace α k) :
    cubeInner v ((upOp ^ 2) ((downOp ^ 2) v)) =
      ∑ m ∈ Finset.range (k + 1),
        (24 * (k - m + 2).choose 4 : ℚ) * cubeInner (harmonicComp k m v) (harmonicComp k m v) := by
  have h2k : 2 * k ≤ Fintype.card α := hcard.ge
  have hexp : (upOp ^ 2) ((downOp ^ 2) v) =
      ∑ m ∈ Finset.range (k + 1),
        (24 * (k - m + 2).choose 4 : ℚ) • harmonicComp k m v := by
    conv_lhs => rw [← sum_harmonicComp_eq h2k hv]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun m hm ↦ upOp_sq_downOp_sq_of_mem_harmonicPiece hcard
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (harmonicComp_mem k m v)
  rw [hexp, cubeInner_sum_right]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [cubeInner_smul_right]
  congr 1
  let w := harmonicComp k m v
  change cubeInner v w = cubeInner w w
  rw [← sum_harmonicComp_eq h2k hv, cubeInner_sum_left, Finset.sum_eq_single m]
  · intro i hi him
    exact cubeInner_harmonicComp_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) him v v
  · exact fun hnot ↦ absurd hm hnot

end MiddleLayerSpectrum

/-- Witness on `Fin 4` (`k = 2`, `j = 2`) illustrating that `u^2 d^2` vanishes on `W_0` itself
while scaling the lifted summand `u^2 W_0 ≤ V_2` by `24 C(4, 4) = 24`. -/
theorem exists_kerSubspace_upOp_sq_downOp_sq_ne_fin_four :
    ∃ x ∈ kerSubspace (Fin 4) 0,
      x ≠ 0 ∧
        (upOp ^ 2) ((downOp ^ 2) x) ≠ (24 * (2 + 2).choose 4 : ℚ) • x ∧
        (upOp ^ 2) ((downOp ^ 2) ((upOp ^ 2) x)) =
          (24 * (2 + 2).choose 4 : ℚ) • ((upOp ^ 2) x) := by
  let x : Finset (Fin 4) → ℚ := basisVec ∅
  have hx_ker : x ∈ kerSubspace (Fin 4) 0 := by
    rw [kerSubspace_zero]
    exact basisVec_mem_layerSubspace (Finset.card_empty (α := Fin 4))
  refine ⟨x, hx_ker, ?_, ?_, ?_⟩
  · intro hx0
    have h1 : x ∅ = 1 := by simp [x, basisVec_apply]
    rw [hx0, Pi.zero_apply] at h1; norm_num at h1
  · intro heq
    have hd0 : (upOp ^ 2) ((downOp ^ 2) x) = 0 := by
      rw [pow_two downOp, mul_apply_eq_comp, (mem_kerSubspace_iff.mp hx_ker).2, map_zero, map_zero]
    rw [hd0] at heq
    have hat := congr_fun heq ∅
    have hchoose : (2 + 2).choose 4 = 1 := by decide
    rw [hchoose] at hat; simp [x, basisVec_apply] at hat
  · have hmem : (upOp ^ 2) x ∈ harmonicPiece (Fin 4) 2 0 := ⟨x, hx_ker, rfl⟩
    have hcard : Fintype.card (Fin 4) = 2 * 2 := by decide
    simpa using upOp_sq_downOp_sq_of_mem_harmonicPiece hcard (Nat.zero_le 2) hmem

/-! ### 6. Explicit Level-0 and Level-1 Harmonic Structure -/

section LevelZeroAndOne

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- All-ones indicator vector of the `k`-th hypercube layer `[n]^{(k)}`. -/
def layerOnes (k : ℕ) : Finset α → ℚ :=
  ∑ A ∈ Finset.univ.powersetCard k, basisVec A

variable (α) in
theorem layerOnes_def (k : ℕ) : layerOnes α k = ∑ A ∈ Finset.univ.powersetCard k, basisVec A := by
  rfl

theorem layerOnes_apply (k : ℕ) (B : Finset α) :
    layerOnes α k B = if #B = k then 1 else 0 := by
  rw [layerOnes, Finset.sum_apply]
  simp only [basisVec_apply, Finset.sum_ite_eq, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]

variable (α) in
/-- The all-ones `k`-layer vector `layerOnes α k` belongs to `layerSubspace α k`. -/
theorem layerOnes_mem_layerSubspace (k : ℕ) : layerOnes α k ∈ layerSubspace α k := by
  intro B hB; rw [layerOnes_apply]
  split_ifs with hBk
  · exact absurd hBk hB
  · rfl

private theorem upOp_layerOnes (m : ℕ) :
    upOp (layerOnes α m) = ((m : ℚ) + 1) • layerOnes α (m + 1) := by
  funext B
  rw [upOp_apply, Pi.smul_apply, smul_eq_mul, layerOnes_apply]
  by_cases hB : #B = m + 1
  · have hite : (if #B = m + 1 then (1 : ℚ) else 0) = 1 := by simp [hB]
    rw [hite, mul_one]
    have hval : ∀ A ∈ Finset.univ.filter (fun A : Finset α ↦ A ⊆ B ∧ #A + 1 = #B),
        layerOnes α m A = 1 := by
      intro A hA
      have hcard : #A + 1 = #B := (Finset.mem_filter.mp hA).2.2
      have hAm : #A = m := by omega
      simp [layerOnes_apply, hAm]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_covered_eq_card, hB]
    push_cast; ring
  · have hite : (if #B = m + 1 then (1 : ℚ) else 0) = 0 := by simp [hB]
    rw [hite, mul_zero]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    have hcard : #A + 1 = #B := (Finset.mem_filter.mp hA).2.2
    have hAm : #A ≠ m := by omega
    simp [layerOnes_apply, hAm]

private theorem upOp_pow_basisVec_empty (k : ℕ) :
    (upOp ^ k) (basisVec (∅ : Finset α)) = (k.factorial : ℚ) • layerOnes α k := by
  induction k with
  | zero => funext B; simp [layerOnes_apply, basisVec_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, upOp_layerOnes, smul_smul, Nat.factorial_succ]
    congr 1; push_cast; ring

/-- The all-ones layer vector `layerOnes α k` lies in the degree-0 harmonic piece `u^k W_0`. -/
theorem layerOnes_mem_harmonicPiece_zero {k : ℕ} :
    layerOnes α k ∈ harmonicPiece α k 0 := by
  have hmem0 : (k.factorial : ℚ)⁻¹ • basisVec (∅ : Finset α) ∈ kerSubspace α 0 := by
    rw [kerSubspace_zero]
    exact Submodule.smul_mem _ _ (basisVec_mem_layerSubspace (Finset.card_empty (α := α)))
  refine ⟨(k.factorial : ℚ)⁻¹ • basisVec ∅, hmem0, ?_⟩
  have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Nat.sub_zero, map_smul, upOp_pow_basisVec_empty, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Inner product with `layerOnes α k` sums coordinates over `k`-element subsets. -/
theorem cubeInner_layerOnes_right (k : ℕ) (v : Finset α → ℚ) :
    cubeInner v (layerOnes α k) = ∑ A ∈ Finset.univ.powersetCard k, v A := by
  rw [layerOnes, cubeInner_sum_right]; simp

/-- Squared norm of `layerOnes α k` equals `C(|α|, k)`. -/
theorem cubeInner_layerOnes_self (k : ℕ) :
    cubeInner (layerOnes α k) (layerOnes α k) = ((Fintype.card α).choose k : ℚ) := by
  rw [cubeInner_layerOnes_right]
  have h1 : ∀ A ∈ (Finset.univ : Finset α).powersetCard k, layerOnes α k A = 1 := fun A hA ↦ by
    simp [layerOnes_apply, (Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, Finset.card_univ]

/-- Explicit projection onto `u^k W_0`: for `v ∈ V_k` (`2k ≤ |α|`), `harmonicComp k 0 v` is the
constant layer vector with entries equal to the average of `v` over `[n]^{(k)}`. -/
theorem harmonicComp_zero_eq {k : ℕ} (h2k : 2 * k ≤ Fintype.card α) {v : Finset α → ℚ}
    (hv : v ∈ layerSubspace α k) :
    harmonicComp k 0 v =
      ((∑ A ∈ Finset.univ.powersetCard k, v A) / ((Fintype.card α).choose k : ℚ)) •
        layerOnes α k := by
  obtain ⟨x, hx, hx_eq⟩ := harmonicComp_mem k 0 v
  rw [kerSubspace_zero] at hx
  have hx_empty : x = x ∅ • basisVec ∅ := by
    simpa [Finset.powersetCard_zero] using eq_sum_basisVec_of_mem_layerSubspace hx
  let c : ℚ := x ∅ * (k.factorial : ℚ)
  have hc : harmonicComp k 0 v = c • layerOnes α k := by
    rw [← hx_eq, Nat.sub_zero]; conv_lhs => rw [hx_empty]
    rw [map_smul, upOp_pow_basisVec_empty, smul_smul]
  have hinner : cubeInner v (layerOnes α k) = c * ((Fintype.card α).choose k : ℚ) := by
    conv_lhs => rw [← sum_harmonicComp_eq h2k hv]
    rw [cubeInner_sum_left, Finset.sum_eq_single 0]
    · rw [hc, cubeInner_smul_left, cubeInner_layerOnes_self]
    · intro j hj hj0
      exact cubeInner_eq_zero_of_mem_harmonicPiece
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Nat.zero_le k) hj0
        (harmonicComp_mem k j v) layerOnes_mem_harmonicPiece_zero
    · simp
  have hchoose_ne : ((Fintype.card α).choose k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc_val : c = (∑ A ∈ Finset.univ.powersetCard k, v A) / ((Fintype.card α).choose k : ℚ) := by
    rw [← cubeInner_layerOnes_right, hinner, mul_div_cancel_right₀ _ hchoose_ne]
  rw [hc, hc_val]

/-- Squared norm of the degree-0 harmonic component `⟨v_0, v_0⟩ = (∑_{|A|=k} v_A)^2 / C(|α|, k)`. -/
theorem cubeInner_harmonicComp_zero_self {k : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    {v : Finset α → ℚ} (hv : v ∈ layerSubspace α k) :
    cubeInner (harmonicComp k 0 v) (harmonicComp k 0 v) =
      (∑ A ∈ Finset.univ.powersetCard k, v A) ^ 2 / ((Fintype.card α).choose k : ℚ) := by
  have hchoose_ne : ((Fintype.card α).choose k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [harmonicComp_zero_eq h2k hv, cubeInner_smul_left, cubeInner_smul_right,
    cubeInner_layerOnes_self]
  field_simp

private theorem downOp_apply_empty_eq_sum_singletons (y : Finset α → ℚ) :
    downOp y ∅ = ∑ a : α, y {a} := by
  rw [downOp_apply]
  have hfilt :
      Finset.univ.filter (fun A : Finset α ↦ (∅ : Finset α) ⊆ A ∧ #(∅ : Finset α) + 1 = #A) =
        Finset.univ.image (fun a : α ↦ ({a} : Finset α)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.empty_subset, Finset.card_empty,
      zero_add, true_and, Finset.mem_image, eq_comm (a := 1), Finset.card_eq_one]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [hfilt, Finset.sum_image fun _ _ _ _ hab ↦ Finset.singleton_injective hab]

private theorem mem_kerSubspace_one_iff {y : Finset α → ℚ} :
    y ∈ kerSubspace α 1 ↔ y ∈ layerSubspace α 1 ∧ ∑ a : α, y {a} = 0 := by
  rw [mem_kerSubspace_iff]
  refine and_congr_right fun hy ↦ ⟨fun hd ↦ ?_, fun hsum ↦ funext fun B ↦ ?_⟩
  · rw [← downOp_apply_empty_eq_sum_singletons, hd, Pi.zero_apply]
  · by_cases hB : B = ∅
    · subst hB
      rw [downOp_apply_empty_eq_sum_singletons, hsum, Pi.zero_apply]
    · exact downOp_mem_layerSubspace (le_refl 1) hy B (mt Finset.card_eq_zero.mp hB)

/-- The primitive level-1 harmonic subspace `W_1` is spanned by the differences `e_{a} - e_{a₀}`
for any base element `a₀ : α`. -/
theorem kerSubspace_one_eq_span (a₀ : α) :
    kerSubspace α 1 =
      Submodule.span ℚ (Set.range fun a : α ↦ basisVec ({a} : Finset α) - basisVec {a₀}) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨hy_layer, hy_sum⟩ := mem_kerSubspace_one_iff.mp hy
    have hexp : y = ∑ a : α, y {a} • basisVec ({a} : Finset α) := by
      conv_lhs => rw [eq_sum_basisVec_of_mem_layerSubspace hy_layer]
      have hp1 : (Finset.univ : Finset α).powersetCard 1 =
          Finset.univ.image (fun a : α ↦ ({a} : Finset α)) := by
        ext A
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
          Finset.mem_univ, Finset.card_eq_one]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
      rw [hp1, Finset.sum_image fun _ _ _ _ hab ↦ Finset.singleton_injective hab]
    have hy_diff : y = ∑ a : α, y {a} • (basisVec ({a} : Finset α) - basisVec {a₀}) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy_sum, zero_smul, sub_zero]
      exact hexp
    rw [hy_diff]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change basisVec ({a} : Finset α) - basisVec {a₀} ∈ kerSubspace α 1
    rw [mem_kerSubspace_one_iff]
    refine ⟨Submodule.sub_mem _ (basisVec_mem_layerSubspace (Finset.card_singleton a))
      (basisVec_mem_layerSubspace (Finset.card_singleton a₀)), ?_⟩
    simp [Pi.sub_apply, Finset.sum_sub_distrib, basisVec_apply, Finset.singleton_inj]

private theorem upOp_pow_apply_card_succ (y : Finset α → ℚ) (m : ℕ) :
    ∀ {B : Finset α}, #B = m + 1 → ((upOp ^ m) y) B = (m.factorial : ℚ) * ∑ a ∈ B, y {a} := by
  induction m with
  | zero =>
    intro B hB
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB
    simp
  | succ m ih =>
    intro B hB
    rw [pow_succ', mul_apply_eq_comp, upOp_apply, filter_covered_eq_image_erase,
      Finset.sum_image (erase_injOn B)]
    have hterm : ∀ b ∈ B,
        ((upOp ^ m) y) (B.erase b) = (m.factorial : ℚ) * ((∑ a ∈ B, y {a}) - y {b}) := by
      intro b hb
      have hcard_erase : #(B.erase b) = m + 1 := by
        have := Finset.card_erase_add_one hb; omega
      rw [ih hcard_erase, eq_sub_of_add_eq (Finset.sum_erase_add B (fun a ↦ y {a}) hb)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      hB, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

/-- Vectors in the lifted level-1 harmonic piece `u^{k-1} W_1` take opposite values on
complementary `k`-sets when `|α| = 2k`. -/
theorem harmonicPiece_one_apply_compl {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    {z : Finset α → ℚ} (hz : z ∈ harmonicPiece α k 1) {A : Finset α} (hA : #A = k) :
    z (Aᶜ) = -z A := by
  rcases hz with ⟨y, hy, rfl⟩
  obtain ⟨_, hy_sum⟩ := mem_kerSubspace_one_iff.mp hy
  have hA_card : #A = (k - 1) + 1 := hA.trans (Nat.sub_add_cancel hk).symm
  have hAc_card : #(Aᶜ) = (k - 1) + 1 := by rw [Finset.card_compl, hcard, hA]; omega
  rw [upOp_pow_apply_card_succ y (k - 1) hAc_card, upOp_pow_apply_card_succ y (k - 1) hA_card]
  have hcompl_sum : (∑ a ∈ A, y {a}) + ∑ a ∈ Aᶜ, y {a} = 0 := by
    rw [Finset.sum_add_sum_compl, hy_sum]
  have hneg : ∑ a ∈ Aᶜ, y {a} = -∑ a ∈ A, y {a} := eq_neg_of_add_eq_zero_right hcompl_sum
  rw [hneg, mul_neg]

end LevelZeroAndOne

end Papers.arxiv_2609_24747
