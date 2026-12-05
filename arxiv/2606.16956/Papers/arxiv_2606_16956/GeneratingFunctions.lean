module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.SourceFactorizable
public import Papers.arxiv_2606_16956.QuiverReps
public import Papers.arxiv_2606_16956.GraphEncoding
public import Papers.arxiv_2606_16956.CardVectors
public import Papers.arxiv_2606_16956.RepresentableDAGs
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Edge- and Vertex-Variable Generating Functions

Formalizes Sections 4.2 and 4.3 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`), under
standard Lean axioms.

## Main declarations

- `attachingWeightMatrix_repDAGAssignment`, `setWeight_stabilizingReps_eq_inv`,
  `setWeight_stabilizingReps_eq_chain`, `setWeight_repGraphs_transversal`,
  `edgeGenFun_eq_sum_transversals`, `edgeGenFun_eq_sum_transversals_inv`: matrix and chain
  enumerator formulas for `w(EC_S(U))` and `P(x)` in directed edge variables.
- `repVertexPermHom`, `repEdgePermHom`, `edgePermHom`, `card_stabilizer_transversal`,
  `edgeGenFun_orbitSum_quotient`, `edgeGenFun_orbitSum_zsmul`, `edgeGenFun_orbitSum_rat`,
  `edgePermHom_edgeGenFun`: product symmetric group action, equivariance, orbit-sum formulas,
  and invariance of `P(x)`.
- `setWeight_stabilizingReps_rec`, `edgeGenFunOn_of_mem_transversals`, `edgeGenFunOn_rec`,
  `SubquiverType`, `quiverNonterminal_induced_of_partition`, `edgeGenFun_prod_of_partition`,
  `edgeGenFun_prod_of_finpartition`: edge-variable recurrence and factorization across
  successor-closed partitions of `Q₀`.
- `targetSpec_setWeight_repGraphsTo`, `targetAttachingMatrix`, `targetAttachingMatrix_apply`,
  `targetSpec_stabilizingReps_eq_chain`, `targetGenFun_eq_inv`, `targetGenFun_eq_sum_chainProd`,
  `vertexPermHom`, `targetSpec_edgePermHom`, `vertexPermHom_targetGenFun`,
  `targetGenFunOn_of_mem_transversals`, `targetGenFunOn_rec`: target-variable specialization,
  invariance, orbit sums, and recurrence.

## Source correspondence

- `main.tex`: Section 4.2 and
  Section 4.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Matrix Nat Papers.arxiv_2606_16956

private lemma map_chainProd {α F R S : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    [CommMonoid R] [CommMonoid S] [FunLike F R S] [MonoidHomClass F R S] (φ : F)
    (f : α → α → R) (Γ : Finset α) :
    φ (chainProd f Γ) = chainProd (fun x y ↦ φ (f x y)) Γ := by
  by_cases hc : IsChain (· < ·) (Γ : Set α)
  · rw [chainProd_of_isChain f hc, chainProd_of_isChain _ hc, map_prod]
  · rw [chainProd_of_not_isChain f hc, chainProd_of_not_isChain _ hc, map_one]

private lemma rat_orbit_of_zsmul {σ : Type*} {n : ℕ} (hn : 0 < n)
    {p s : MvPolynomial σ ℤ} (h : (n : ℤ) • p = s) :
    MvPolynomial.map (Int.castRingHom ℚ) p =
      (n : ℚ)⁻¹ • MvPolynomial.map (Int.castRingHom ℚ) s := by
  have hm := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h
  have hc : MvPolynomial.map (Int.castRingHom ℚ) ((n : ℤ) : MvPolynomial σ ℤ) =
      MvPolynomial.C (n : ℚ) := by simp
  rw [zsmul_eq_mul, map_mul, hc, ← MvPolynomial.smul_eq_C_mul] at hm
  rw [← hm, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn.ne')]

/-! ### Section 4.2: Generating Function in Edge Variables -/

section EdgeGenFunFormulas

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Equation `\eqref{eq_W_quiver_full_var}`: entries of the attaching weight matrix $M$. -/
theorem attachingWeightMatrix_repDAGAssignment (hQ : IsSinkless Q₀)
    (T U : Finset (RepVertex V)) :
    attachingWeightMatrix (repDAGAssignment V) T U =
      if T ⊂ U then
        (-1 : EdgePoly (RepVertex V)) ^ (#(U \ T) - 1) *
          ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber (U \ T) e.left, ∑ v ∈ fiber T e.right,
            MvPolynomial.X
              (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V))
      else 0 := by
  rw [attachingWeightMatrix_apply]
  split_ifs with hTU
  · rw [attachingWeight_repDAGAssignment hQ Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hTU.subset]
  · rfl

/-- Edge-variable matrix enumerator for $w(\mathrm{EC}_S(U))$ when $S \subseteq U$. -/
theorem setWeight_stabilizingReps_eq_inv (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    ∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W) =
      (∏ e : Quiver.Total Q₀, ∏ u ∈ fiber S e.left, ∑ v ∈ fiber S e.right,
        MvPolynomial.X (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V))) *
        (1 - attachingWeightMatrix (repDAGAssignment V))⁻¹ S U := by
  rw [setWeight_stabilizingReps_eq_mul hQ hSU,
    setWeight_sinkSet_eq_inv_one_sub (isSourceFactorizable_repDAGAssignment hQ),
    setWeight_repGraphs, mul_comm]

/-- Chain formulation for $w(\mathrm{EC}_S(U))$ in terms of attaching weights. -/
theorem setWeight_stabilizingReps_eq_chain_attaching (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    ∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W) =
      setWeight (repGraphs S) *
        ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
          (-1 : EdgePoly (RepVertex V)) ^ (#(U \ S) - chainLen Γ) *
            chainProd (fun T₁ T₂ ↦ attachingWeight (repDAGAssignment V) (T₂ \ T₁) T₂) Γ := by
  rw [setWeight_stabilizingReps_eq_mul hQ hSU,
    setWeight_sinkSet_eq_sum_neg_one_pow_chainProd (isSourceFactorizable_repDAGAssignment hQ) hSU,
    mul_comm]

/-- Expanded chain formulation for $w(\mathrm{EC}_S(U))$ in directed edge variables. -/
theorem setWeight_stabilizingReps_eq_chain (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    ∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W) =
      (∏ e : Quiver.Total Q₀, ∏ u ∈ fiber S e.left, ∑ v ∈ fiber S e.right,
        MvPolynomial.X (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V))) *
        ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
          (-1 : EdgePoly (RepVertex V)) ^ (#(U \ S) - chainLen Γ) *
            chainProd (fun T₁ T₂ ↦
              ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber (T₂ \ T₁) e.left, ∑ v ∈ fiber T₁ e.right,
                MvPolynomial.X
                  (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V))) Γ := by
  rw [setWeight_stabilizingReps_eq_chain_attaching hQ hSU, setWeight_repGraphs]
  congr 1; refine Finset.sum_congr rfl fun Γ _ ↦ ?_; congr 1
  refine chainProd_congr fun T₁ _ T₂ _ hlt ↦ ?_
  rw [attachingWeight_repDAGAssignment hQ Finset.sdiff_subset,
    Finset.sdiff_sdiff_eq_self hlt.subset]

/-- Edge weight $w(\mathcal{R}(C))$ of a transversal $C \in \mathcal{T}(V)$. -/
theorem setWeight_repGraphs_transversal {C : Finset (RepVertex V)} (hC : C ∈ transversals V) :
    setWeight (repGraphs C) =
      ∏ e : Quiver.Total Q₀, MvPolynomial.X
        (⟨⟨e.left, transversalElem hC e.left⟩, ⟨e.right, transversalElem hC e.right⟩, e.hom⟩ :
          Quiver.Total (RepVertex V)) := by
  rw [setWeight_repGraphs]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [fiber_transversal_eq_singleton hC e.left, fiber_transversal_eq_singleton hC e.right,
    Finset.prod_singleton, Finset.sum_singleton]

/-- Partition expansion $P_U(\mathbf{x}) = \sum_{C \in \mathcal{T}(V), C \subseteq U}
w(\mathrm{EC}_C(U))$. -/
theorem edgeGenFunOn_eq_sum_transversals (hQ : QuiverNonterminal Q₀)
    (U : Finset (RepVertex V)) :
    edgeGenFunOn V U =
      ∑ C ∈ (transversals V).filter (· ⊆ U),
        ∑ W ∈ stabilizingReps V C U, graphWeight (repGraph W) := by
  rw [edgeGenFunOn_def, eventuallyConstantRepsOn_eq_biUnion,
    Finset.sum_biUnion (stabilizingReps_pairwiseDisjoint_transversals hQ U)]

/-- Partition expansion
$P(\mathbf{x}) = \sum_{C \in \mathcal{T}(V)} w(\mathrm{EC}_C(\overline V))$. -/
theorem edgeGenFun_eq_sum_transversals (hQ : QuiverNonterminal Q₀) :
    edgeGenFun V =
      ∑ C ∈ transversals V, ∑ W ∈ stabilizingReps V C Finset.univ, graphWeight (repGraph W) := by
  rw [edgeGenFun_def, edgeGenFunOn_eq_sum_transversals hQ]; congr 1; ext C; simp

/-- Equation `\eqref{eq:transversals_partition_EC}`: transversal expansion of $P(\mathbf{x})$
with $(I - M)^{-1}_{C, \overline V}$. -/
theorem edgeGenFun_eq_sum_transversals_inv (hQ : QuiverNonterminal Q₀) :
    edgeGenFun V =
      ∑ C : ↥(transversals V),
        (∏ e : Quiver.Total Q₀, MvPolynomial.X
          (⟨⟨e.left, transversalElem C.2 e.left⟩,
            ⟨e.right, transversalElem C.2 e.right⟩, e.hom⟩ : Quiver.Total (RepVertex V))) *
          (1 - attachingWeightMatrix (repDAGAssignment V))⁻¹ C.1 Finset.univ := by
  rw [edgeGenFun_eq_sum_transversals hQ, ← Finset.sum_coe_sort (transversals V)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [setWeight_stabilizingReps_eq_mul hQ.no_sink (Finset.subset_univ C.1),
    setWeight_sinkSet_eq_inv_one_sub (isSourceFactorizable_repDAGAssignment hQ.no_sink),
    setWeight_repGraphs_transversal C.2, mul_comm]

end EdgeGenFunFormulas

/-! ### Product Symmetric Group Action, Orbit Sums, and Invariance -/

section SymmetricGroupAction

section PermDefs

variable {Q₀ : Type*} {V : Q₀ → Type*}

/-- Vertex permutation of $\overline V$ induced by $\sigma \in \prod_{a \in Q_0} \mathfrak{S}_a$.
-/
def repVertexPerm (σ : ∀ a : Q₀, Equiv.Perm (V a)) : Equiv.Perm (RepVertex V) where
  toFun u := ⟨u.vertex, σ u.vertex u.elem⟩
  invFun u := ⟨u.vertex, (σ u.vertex)⁻¹ u.elem⟩
  left_inv u := by cases u; simp
  right_inv u := by cases u; simp

@[simp] theorem repVertexPerm_apply (σ : ∀ a : Q₀, Equiv.Perm (V a)) (a : Q₀) (v : V a) :
    repVertexPerm σ ⟨a, v⟩ = ⟨a, σ a v⟩ := rfl
@[simp] theorem repVertexPerm_vertex (σ : ∀ a : Q₀, Equiv.Perm (V a)) (u : RepVertex V) :
    (repVertexPerm σ u).vertex = u.vertex := rfl

/-- Bundled group homomorphism from $\prod_{a \in Q_0} \mathfrak{S}_a$ to
$\mathrm{Sym}(\overline V)$. -/
def repVertexPermHom : (∀ a : Q₀, Equiv.Perm (V a)) →* Equiv.Perm (RepVertex V) where
  toFun := repVertexPerm
  map_one' := Equiv.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := Equiv.ext fun ⟨_, _⟩ ↦ rfl

theorem repVertexPermHom_apply (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    repVertexPermHom σ = repVertexPerm σ := rfl
@[simp] theorem repVertexPerm_one : repVertexPerm (1 : ∀ a : Q₀, Equiv.Perm (V a)) = 1 :=
  repVertexPermHom.map_one
@[simp] theorem repVertexPerm_mul (μ σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    repVertexPerm (μ * σ) = repVertexPerm μ * repVertexPerm σ :=
  repVertexPermHom.map_mul μ σ
@[simp] theorem repVertexPerm_inv (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    repVertexPerm σ⁻¹ = (repVertexPerm σ)⁻¹ := repVertexPermHom.map_inv σ

theorem fiber_map_repVertexPerm [DecidableEq Q₀] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (σ : ∀ a : Q₀, Equiv.Perm (V a)) (U : Finset (RepVertex V)) (a : Q₀) :
    fiber (U.map (repVertexPerm σ).toEmbedding) a = (fiber U a).map (σ a).toEmbedding := by
  ext v; simp only [mem_fiber, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨⟨b, u⟩, hu, h⟩ ↦ by
      have hb : b = a := congrArg RepVertex.vertex h
      subst hb; exact ⟨u, hu, eq_of_heq (by cases h; rfl)⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨⟨a, u⟩, hu, h ▸ rfl⟩⟩

/-- Edge permutation of $G(Q)_E$ induced by $\sigma \in \prod_{a \in Q_0} \mathfrak{S}_a$. -/
def repEdgePerm [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    Equiv.Perm (Quiver.Total (RepVertex V)) where
  toFun e := ⟨repVertexPerm σ e.left, repVertexPerm σ e.right, e.hom⟩
  invFun e := ⟨repVertexPerm σ⁻¹ e.left, repVertexPerm σ⁻¹ e.right, e.hom⟩
  left_inv e := by cases e; simp [repVertexPerm]
  right_inv e := by cases e; simp [repVertexPerm]

@[simp] theorem repEdgePerm_mk [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a)) {a b : Q₀}
    (u : V a) (v : V b) (α : a ⟶ b) :
    repEdgePerm σ (⟨⟨a, u⟩, ⟨b, v⟩, α⟩ : Quiver.Total (RepVertex V)) =
      ⟨⟨a, σ a u⟩, ⟨b, σ b v⟩, α⟩ := rfl

/-- Bundled group homomorphism from $\prod_{a \in Q_0} \mathfrak{S}_a$ to
$\mathrm{Sym}(G(Q)_E)$. -/
def repEdgePermHom [Quiver Q₀] :
    (∀ a : Q₀, Equiv.Perm (V a)) →* Equiv.Perm (Quiver.Total (RepVertex V)) where
  toFun := repEdgePerm
  map_one' := Equiv.ext fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl
  map_mul' _ _ := Equiv.ext fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl

theorem repEdgePermHom_apply [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    repEdgePermHom σ = repEdgePerm σ := rfl
@[simp] theorem repEdgePerm_one [Quiver Q₀] :
    repEdgePerm (V := V) (1 : ∀ a : Q₀, Equiv.Perm (V a)) = 1 := repEdgePermHom.map_one
@[simp] theorem repEdgePerm_mul [Quiver Q₀] (μ σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    repEdgePerm (V := V) (μ * σ) = repEdgePerm μ * repEdgePerm σ := repEdgePermHom.map_mul μ σ

/-- Algebra automorphism of $R_{G(Q)_E}$ induced by $\sigma \in \prod_{a \in Q_0} \mathfrak{S}_a$.
-/
noncomputable def edgePermHom [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    EdgePoly (RepVertex V) ≃ₐ[ℤ] EdgePoly (RepVertex V) :=
  MvPolynomial.renameEquiv ℤ (repEdgePerm σ)

theorem edgePermHom_def [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    edgePermHom (V := V) σ = MvPolynomial.renameEquiv ℤ (repEdgePerm σ) := rfl
@[simp] theorem edgePermHom_X [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a))
    (e : Quiver.Total (RepVertex V)) :
    edgePermHom σ (MvPolynomial.X e) = MvPolynomial.X (repEdgePerm σ e) := by simp [edgePermHom]
@[simp] theorem edgePermHom_one [Quiver Q₀] (p : EdgePoly (RepVertex V)) :
    edgePermHom (1 : ∀ a : Q₀, Equiv.Perm (V a)) p = p := by simp [edgePermHom]
theorem edgePermHom_mul [Quiver Q₀] (μ σ : ∀ a : Q₀, Equiv.Perm (V a))
    (p : EdgePoly (RepVertex V)) :
    edgePermHom (μ * σ) p = edgePermHom μ (edgePermHom σ p) := by
  simp only [edgePermHom, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
    repEdgePerm_mul]; rfl

end PermDefs

section Equivariance

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

private lemma repGraphsTo_eq_empty_of_not_subset {U T S : Finset (RepVertex V)}
    (h : ¬ (T ⊆ U ∧ S ⊆ U)) : repGraphsTo U T S = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hH ↦
    let ⟨h1, h2, _⟩ := mem_repGraphsTo.1 hH; h ⟨h1, h2⟩

/-- Equivariance of $w(\mathcal{R}_U(T \to S))$ under $\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem edgePermHom_setWeight_repGraphsTo (σ : ∀ a : Q₀, Equiv.Perm (V a))
    (U T S : Finset (RepVertex V)) :
    edgePermHom σ (setWeight (repGraphsTo U T S)) =
      setWeight (repGraphsTo (U.map (repVertexPerm σ).toEmbedding)
        (T.map (repVertexPerm σ).toEmbedding) (S.map (repVertexPerm σ).toEmbedding)) := by
  by_cases h : T ⊆ U ∧ S ⊆ U
  · have hm : T.map (repVertexPerm σ).toEmbedding ⊆ U.map (repVertexPerm σ).toEmbedding ∧
        S.map (repVertexPerm σ).toEmbedding ⊆ U.map (repVertexPerm σ).toEmbedding :=
      ⟨Finset.map_subset_map.2 h.1, Finset.map_subset_map.2 h.2⟩
    rw [setWeight_repGraphsTo h.1 h.2, setWeight_repGraphsTo hm.1 hm.2, map_prod]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [map_prod, fiber_map_repVertexPerm, Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [map_sum, fiber_map_repVertexPerm, Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · have hnot : ¬ (T.map (repVertexPerm σ).toEmbedding ⊆ U.map (repVertexPerm σ).toEmbedding ∧
        S.map (repVertexPerm σ).toEmbedding ⊆ U.map (repVertexPerm σ).toEmbedding) :=
      fun ⟨h1, h2⟩ ↦ h ⟨Finset.map_subset_map.1 h1, Finset.map_subset_map.1 h2⟩
    rw [repGraphsTo_eq_empty_of_not_subset h, repGraphsTo_eq_empty_of_not_subset hnot,
      setWeight_empty, map_zero]

/-- Equivariance of $w(\mathcal{R}(S))$ under $\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem edgePermHom_setWeight_repGraphs (σ : ∀ a : Q₀, Equiv.Perm (V a))
    (S : Finset (RepVertex V)) :
    edgePermHom σ (setWeight (repGraphs S)) =
      setWeight (repGraphs (S.map (repVertexPerm σ).toEmbedding)) := by
  rw [repGraphs_def, repGraphs_def, edgePermHom_setWeight_repGraphsTo]

/-- Equivariance of attaching weights $A(T, U)$ under $\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem edgePermHom_attachingWeight (hQ : IsSinkless Q₀) (σ : ∀ a : Q₀, Equiv.Perm (V a))
    (T U : Finset (RepVertex V)) :
    edgePermHom σ (attachingWeight (repDAGAssignment V) T U) =
      attachingWeight (repDAGAssignment V) (T.map (repVertexPerm σ).toEmbedding)
        (U.map (repVertexPerm σ).toEmbedding) := by
  by_cases hTU : T ⊆ U
  · rw [attachingWeight_def, attachingSet_repDAGAssignment_eq hQ hTU,
      attachingWeight_def, attachingSet_repDAGAssignment_eq hQ (Finset.map_subset_map.2 hTU),
      edgePermHom_setWeight_repGraphsTo, Finset.map_sdiff]
  · have hm : ¬ T.map (repVertexPerm σ).toEmbedding ⊆ U.map (repVertexPerm σ).toEmbedding :=
      fun h ↦ hTU (Finset.map_subset_map.1 h)
    rw [attachingWeight_eq_zero_of_not_subset hTU, attachingWeight_eq_zero_of_not_subset hm,
      map_zero]

private def finsetPermEquiv (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    Finset (RepVertex V) ≃ Finset (RepVertex V) where
  toFun T := T.map (repVertexPerm σ).toEmbedding
  invFun T := T.map (repVertexPerm σ⁻¹).toEmbedding
  left_inv T := by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hz,
      fun hx ↦ ⟨repVertexPerm σ x, ⟨x, hx, rfl⟩, by simp⟩⟩
  right_inv T := by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hz,
      fun hx ↦ ⟨repVertexPerm σ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩⟩

private lemma edgePermHom_attachingWeightMatrix (hQ : IsSinkless Q₀)
    (σ : ∀ a : Q₀, Equiv.Perm (V a)) (T U : Finset (RepVertex V)) :
    edgePermHom σ (attachingWeightMatrix (repDAGAssignment V) T U) =
      attachingWeightMatrix (repDAGAssignment V) (finsetPermEquiv σ T)
        (finsetPermEquiv σ U) := by
  rw [attachingWeightMatrix_apply, attachingWeightMatrix_apply]
  have hss : T ⊂ U ↔ finsetPermEquiv σ T ⊂ finsetPermEquiv σ U := by
    simp only [finsetPermEquiv, Equiv.coe_fn_mk, Finset.ssubset_iff_subset_ne,
      Finset.map_subset_map, ne_eq, (Finset.map_injective _).eq_iff]
  split_ifs with h1 h2 h2
  · have hsdiff : finsetPermEquiv σ U \ finsetPermEquiv σ T =
        (U \ T).map (repVertexPerm σ).toEmbedding := (Finset.map_sdiff ..).symm
    rw [map_mul, map_pow, map_neg, map_one, edgePermHom_attachingWeight hQ, hsdiff,
      Finset.card_map]; rfl
  · exact absurd (hss.1 h1) h2
  · exact absurd (hss.2 h2) h1
  · rw [map_zero]

private lemma edgePermHom_pow_attachingWeightMatrix (hQ : IsSinkless Q₀)
    (σ : ∀ a : Q₀, Equiv.Perm (V a)) (d : ℕ) (S U : Finset (RepVertex V)) :
    edgePermHom σ ((attachingWeightMatrix (repDAGAssignment V) ^ d) S U) =
      (attachingWeightMatrix (repDAGAssignment V) ^ d)
        (finsetPermEquiv σ S) (finsetPermEquiv σ U) := by
  induction d generalizing S U with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, (finsetPermEquiv σ).injective.eq_iff]
    split_ifs <;> simp
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum,
      Fintype.sum_equiv (finsetPermEquiv σ) _
        (fun T' ↦ (attachingWeightMatrix (repDAGAssignment V) ^ d) (finsetPermEquiv σ S) T' *
          attachingWeightMatrix (repDAGAssignment V) T' (finsetPermEquiv σ U))
        fun T ↦ by rw [map_mul, ih, edgePermHom_attachingWeightMatrix hQ]]

/-- Equivariance of $w(\mathrm{EC}_S(U))$ under $\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem edgePermHom_setWeight_stabilizingReps (hQ : IsSinkless Q₀)
    (σ : ∀ a : Q₀, Equiv.Perm (V a)) {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    edgePermHom σ (∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W)) =
      ∑ W ∈ stabilizingReps V (S.map (repVertexPerm σ).toEmbedding)
          (U.map (repVertexPerm σ).toEmbedding),
        graphWeight (repGraph W) := by
  have hm : S.map (repVertexPerm σ).toEmbedding ⊆ U.map (repVertexPerm σ).toEmbedding :=
    Finset.map_subset_map.2 hSU
  have hinv := inv_one_sub_eq_sum_pow_of_strictUpper
    (attachingWeightMatrix_strictUpper (repDAGAssignment V))
  rw [setWeight_stabilizingReps_eq_mul hQ hSU, setWeight_stabilizingReps_eq_mul hQ hm,
    setWeight_sinkSet_eq_inv_one_sub (isSourceFactorizable_repDAGAssignment hQ),
    setWeight_sinkSet_eq_inv_one_sub (isSourceFactorizable_repDAGAssignment hQ),
    map_mul, edgePermHom_setWeight_repGraphs, hinv, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  congr 1; exact Finset.sum_congr rfl fun d _ ↦ edgePermHom_pow_attachingWeightMatrix hQ σ d S U

/-- Equivariance of $w(\mathrm{EC}_C(\overline V))$ under $\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem edgePermHom_setWeight_stabilizingReps_univ (hQ : IsSinkless Q₀)
    (σ : ∀ a : Q₀, Equiv.Perm (V a)) (C : Finset (RepVertex V)) :
    edgePermHom σ (∑ W ∈ stabilizingReps V C Finset.univ, graphWeight (repGraph W)) =
      ∑ W ∈ stabilizingReps V (C.map (repVertexPerm σ).toEmbedding) Finset.univ,
        graphWeight (repGraph W) := by
  have huniv : (Finset.univ : Finset (RepVertex V)).map (repVertexPerm σ).toEmbedding =
      Finset.univ := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨(repVertexPerm σ).symm x, (repVertexPerm σ).apply_symm_apply x⟩
  have h := edgePermHom_setWeight_stabilizingReps hQ σ (Finset.subset_univ C)
  rwa [huniv] at h

end Equivariance

section TransitivityAndOrbitSum

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Action of $\prod_{a \in Q_0} \mathfrak{S}_a$ preserves transversals. -/
theorem map_repVertexPerm_mem_transversals (σ : ∀ a : Q₀, Equiv.Perm (V a))
    {C : Finset (RepVertex V)} (hC : C ∈ transversals V) :
    C.map (repVertexPerm σ).toEmbedding ∈ transversals V :=
  mem_transversals.2 fun a ↦ by
    rw [fiber_map_repVertexPerm, Finset.card_map, mem_transversals.1 hC a]

/-- Group action of $\prod_{a \in Q_0} \mathfrak{S}_a$ on the set of transversals
$\mathcal{T}(V)$. -/
scoped instance instMulActionPermTransversals :
    MulAction (∀ a : Q₀, Equiv.Perm (V a)) ↥(transversals V) where
  smul σ C := ⟨C.1.map (repVertexPerm σ).toEmbedding, map_repVertexPerm_mem_transversals σ C.2⟩
  one_smul C := Subtype.ext <| by
    change C.1.map (repVertexPerm 1).toEmbedding = C.1
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, repVertexPerm_one,
      Equiv.Perm.coe_one, id_eq, exists_eq_right]
  mul_smul μ σ C := Subtype.ext <| by
    change C.1.map (repVertexPerm (μ * σ)).toEmbedding =
      (C.1.map (repVertexPerm σ).toEmbedding).map (repVertexPerm μ).toEmbedding
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, repVertexPerm_mul, Equiv.Perm.mul_apply]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨repVertexPerm σ y, ⟨y, hy, rfl⟩, h⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h⟩⟩

open scoped Papers.arxiv_2606_16956

@[simp] theorem perm_smul_transversal_val (σ : ∀ a : Q₀, Equiv.Perm (V a))
    (C : ↥(transversals V)) : (σ • C).1 = C.1.map (repVertexPerm σ).toEmbedding := rfl

/-- The action of $\prod_{a \in Q_0} \mathfrak{S}_a$ on $\mathcal{T}(V)$ is transitive. -/
theorem isPretransitive_perm_transversals :
    MulAction.IsPretransitive (∀ a : Q₀, Equiv.Perm (V a)) ↥(transversals V) :=
  ⟨fun C₁ C₂ ↦ by
    refine ⟨fun a ↦ Equiv.swap (transversalElem C₁.2 a) (transversalElem C₂.2 a), Subtype.ext ?_⟩
    refine fiber_ext fun a ↦ ?_
    rw [perm_smul_transversal_val, fiber_map_repVertexPerm,
      fiber_transversal_eq_singleton C₁.2 a, fiber_transversal_eq_singleton C₂.2 a,
      Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left]⟩

private lemma card_stabilizer_perm_elem {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm α) x) = (Fintype.card α - 1)! := by
  classical
  have horb : MulAction.orbit (Equiv.Perm α) x = Set.univ :=
    Set.eq_univ_iff_forall.2 fun y ↦ ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := Equiv.Perm α) x
  have hcard_orb : Fintype.card (MulAction.orbit (Equiv.Perm α) x) = Fintype.card α := by
    rw [horb, Fintype.card_setUniv]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
  rw [hcard_orb, Fintype.card_perm, ← Nat.mul_factorial_pred hpos.ne'] at hmul
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Cardinality of the stabilizer of $C_0 \in \mathcal{T}(V)$ as a `Finset` filter. -/
theorem card_stabilizer_transversal {C₀ : Finset (RepVertex V)} (hC₀ : C₀ ∈ transversals V) :
    #(Finset.univ.filter fun σ : ∀ a : Q₀, Equiv.Perm (V a) ↦
        C₀.map (repVertexPerm σ).toEmbedding = C₀) =
      ∏ a : Q₀, (Fintype.card (V a) - 1)! := by
  let stab := Finset.univ.filter fun σ : ∀ a : Q₀, Equiv.Perm (V a) ↦
    C₀.map (repVertexPerm σ).toEmbedding = C₀
  have hmem : ∀ σ : ∀ a : Q₀, Equiv.Perm (V a),
      σ ∈ stab ↔ ∀ a : Q₀, σ a (transversalElem hC₀ a) = transversalElem hC₀ a := fun σ ↦ by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h a ↦ ?_, fun h ↦ fiber_ext fun a ↦ ?_⟩
    · have hf := congrArg (fun T ↦ fiber T a) h
      rw [fiber_map_repVertexPerm, fiber_transversal_eq_singleton hC₀ a,
        Finset.map_singleton, Equiv.coe_toEmbedding] at hf
      exact Finset.singleton_injective hf
    · rw [fiber_map_repVertexPerm, fiber_transversal_eq_singleton hC₀ a,
        Finset.map_singleton, Equiv.coe_toEmbedding, h a]
  let e : ↥stab ≃ ∀ a : Q₀, ↥(MulAction.stabilizer (Equiv.Perm (V a)) (transversalElem hC₀ a)) :=
    { toFun := fun ⟨σ, hσ⟩ a ↦ ⟨σ a, (hmem σ).1 hσ a⟩
      invFun := fun f ↦ ⟨fun a ↦ (f a).1, (hmem _).2 fun a ↦ (f a).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun a _ ↦ card_stabilizer_perm_elem (transversalElem hC₀ a)

/-- Cardinality of `MulAction.stabilizer` of a transversal $C_0 \in \mathcal{T}(V)$. -/
theorem card_stabilizer_transversal_subgroup {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    Fintype.card (MulAction.stabilizer (∀ a : Q₀, Equiv.Perm (V a))
        (⟨C₀, hC₀⟩ : ↥(transversals V))) =
      ∏ a : Q₀, (Fintype.card (V a) - 1)! := by
  rw [← card_stabilizer_transversal hC₀, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Subtype.val hσ⟩⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, Subtype.ext (Finset.mem_filter.1 hσ).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

section OrbitSums

variable [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]

/-- Orbit-sum formula `\eqref{orbit_sum_edges}` over left cosets
$\mathfrak{S}/\mathrm{Stab}(C_0)$. -/
theorem edgeGenFun_orbitSum_quotient (hQ : QuiverNonterminal Q₀) {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    edgeGenFun V =
      ∑ q : (∀ a : Q₀, Equiv.Perm (V a)) ⧸
          MulAction.stabilizer (∀ a : Q₀, Equiv.Perm (V a)) (⟨C₀, hC₀⟩ : ↥(transversals V)),
        edgePermHom q.out
          (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W)) := by
  let c₀ : ↥(transversals V) := ⟨C₀, hC₀⟩
  let _ : MulAction.IsPretransitive (∀ a : Q₀, Equiv.Perm (V a)) ↥(transversals V) :=
    isPretransitive_perm_transversals
  let e : ((∀ a : Q₀, Equiv.Perm (V a)) ⧸
      MulAction.stabilizer (∀ a : Q₀, Equiv.Perm (V a)) c₀) ≃ ↥(transversals V) :=
    (MulAction.orbitEquivQuotientStabilizer (∀ a : Q₀, Equiv.Perm (V a)) c₀).symm.trans
      { toFun := Subtype.val
        invFun := fun C ↦
          ⟨C, (MulAction.orbit_eq_univ (∀ a : Q₀, Equiv.Perm (V a)) c₀).symm ▸ Set.mem_univ C⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have he : ∀ q : (∀ a : Q₀, Equiv.Perm (V a)) ⧸
      MulAction.stabilizer (∀ a : Q₀, Equiv.Perm (V a)) c₀, e q = q.out • c₀ := fun q ↦ by
    have hq : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
    conv_lhs => rw [← hq]
    exact MulAction.orbitEquivQuotientStabilizer_symm_apply (G := ∀ a : Q₀, Equiv.Perm (V a)) c₀
      q.out
  rw [edgeGenFun_eq_sum_transversals hQ, ← Finset.sum_coe_sort (transversals V)]
  refine (Fintype.sum_equiv e _ _ fun q ↦ ?_).symm
  rw [edgePermHom_setWeight_stabilizingReps_univ hQ.no_sink q.out C₀,
    ← perm_smul_transversal_val q.out c₀, ← congrArg Subtype.val (he q)]

/-- Integer orbit-sum formula `\eqref{orbit_sum_edges}` for $P(\mathbf{x})$ in edge variables. -/
theorem edgeGenFun_orbitSum_zsmul (hQ : QuiverNonterminal Q₀) {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    ((∏ a : Q₀, (Fintype.card (V a) - 1)!) : ℤ) • edgeGenFun V =
      ∑ σ : ∀ a : Q₀, Equiv.Perm (V a),
        edgePermHom σ (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W)) := by
  let c₀ : ↥(transversals V) := ⟨C₀, hC₀⟩
  let _ : MulAction.IsPretransitive (∀ a : Q₀, Equiv.Perm (V a)) ↥(transversals V) :=
    isPretransitive_perm_transversals
  have hfiber : ∀ C : ↥(transversals V),
      #(Finset.univ.filter fun σ : ∀ a : Q₀, Equiv.Perm (V a) ↦ σ • c₀ = C) =
        ∏ a : Q₀, (Fintype.card (V a) - 1)! := fun C ↦ by
    obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (∀ a : Q₀, Equiv.Perm (V a)) c₀ C
    rw [← card_stabilizer_transversal hC₀]
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ)
      (fun σ hσ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have hsm : (τ⁻¹ * σ) • c₀ = c₀ := by
          rw [mul_smul, (Finset.mem_filter.1 hσ).2, ← hτ, inv_smul_smul]
        exact congrArg Subtype.val hsm⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h) fun σ hσ ↦ ⟨τ * σ, Finset.mem_filter.2
        ⟨Finset.mem_univ _, by rw [mul_smul, show σ • c₀ = c₀ from
          Subtype.ext (Finset.mem_filter.1 hσ).2, hτ]⟩, inv_mul_cancel_left τ σ⟩
  have hsum : ∑ σ : ∀ a : Q₀, Equiv.Perm (V a), edgePermHom σ
        (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W)) =
      ∑ C : ↥(transversals V),
        ∑ _σ ∈ Finset.univ.filter (fun σ : ∀ a : Q₀, Equiv.Perm (V a) ↦ σ • c₀ = C),
          ∑ W ∈ stabilizingReps V C.1 Finset.univ, graphWeight (repGraph W) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : ∀ a : Q₀, Equiv.Perm (V a) ↦ σ • c₀) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [edgePermHom_setWeight_stabilizingReps_univ hQ.no_sink σ C₀,
      ← perm_smul_transversal_val σ c₀, (Finset.mem_filter.1 hσ).2]
  rw [hsum]
  simp_rw [Finset.sum_const, hfiber]
  rw [← Finset.smul_sum, Finset.sum_coe_sort (transversals V)
    (fun C ↦ ∑ W ∈ stabilizingReps V C Finset.univ, graphWeight (repGraph W)),
    ← edgeGenFun_eq_sum_transversals hQ, ← natCast_zsmul, Nat.cast_prod]

/-- Rational orbit-sum formula `\eqref{orbit_sum_edges}` for $P(\mathbf{x})$ in edge variables.
-/
theorem edgeGenFun_orbitSum_rat (hQ : QuiverNonterminal Q₀) {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    MvPolynomial.map (Int.castRingHom ℚ) (edgeGenFun V) =
      (∏ a : Q₀, (Fintype.card (V a) - 1)! : ℚ)⁻¹ •
        ∑ σ : ∀ a : Q₀, Equiv.Perm (V a),
          MvPolynomial.map (Int.castRingHom ℚ) (edgePermHom σ
            (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W))) := by
  have hz := edgeGenFun_orbitSum_zsmul hQ hC₀
  rw [← Nat.cast_prod] at hz
  have h := rat_orbit_of_zsmul (Finset.prod_pos fun a _ ↦ Nat.factorial_pos _) hz
  simpa [Nat.cast_prod, map_sum] using h

/-- Invariance of the edge-variable generating function $P(\mathbf{x})$ under
$\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem edgePermHom_edgeGenFun (hQ : QuiverNonterminal Q₀) (μ : ∀ a : Q₀, Equiv.Perm (V a)) :
    edgePermHom μ (edgeGenFun V) = edgeGenFun V := by
  rw [edgeGenFun_eq_sum_transversals hQ, map_sum]
  refine Finset.sum_bij (fun C _ ↦ C.map (repVertexPerm μ).toEmbedding)
    (fun _ hC ↦ map_repVertexPerm_mem_transversals μ hC)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun C hC ↦ ⟨C.map (repVertexPerm μ⁻¹).toEmbedding,
      map_repVertexPerm_mem_transversals μ⁻¹ hC, (finsetPermEquiv μ).right_inv C⟩)
    fun C _ ↦ edgePermHom_setWeight_stabilizingReps_univ hQ.no_sink μ C

end OrbitSums

end TransitivityAndOrbitSum

end SymmetricGroupAction

/-! ### Edge Recurrence and Successor-Closed Partition Factorization -/

section EdgeRecurrence

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Recurrence for $w(\mathrm{EC}_S(U))$ when $S \subseteq U$. -/
theorem setWeight_stabilizingReps_rec (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    ∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W) =
      (if U = S then setWeight (repGraphs S) else 0) +
        ∑ T ∈ Finset.Ico S U,
          (∑ W ∈ stabilizingReps V S T, graphWeight (repGraph W)) *
            attachingWeightMatrix (repDAGAssignment V) T U := by
  have hrec := setWeight_sinkSet_rec (isSourceFactorizable_repDAGAssignment hQ) S U
  rw [Finset.erase_eq_self.2 fun h ↦ (Finset.mem_Ico.1 h).2.false] at hrec
  rw [setWeight_stabilizingReps_eq_mul hQ hSU, hrec, add_mul, Finset.sum_mul]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [mul_right_comm, ← setWeight_stabilizingReps_eq_mul hQ (Finset.mem_Ico.1 hT).1]

/-- Base case of the edge recurrence: when $U \in \mathcal{T}(V)$, $P_U(\mathbf{x}) =
w(\mathcal{R}(U))$. -/
theorem edgeGenFunOn_of_mem_transversals (hQ : QuiverNonterminal Q₀)
    {U : Finset (RepVertex V)} (hU : U ∈ transversals V) :
    edgeGenFunOn V U = setWeight (repGraphs U) := by
  have hfil : (transversals V).filter (· ⊆ U) = {U} := by
    ext C; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hC, hCU⟩ ↦ Finset.eq_of_subset_of_card_le hCU ?_,
      by rintro rfl; exact ⟨hU, Subset.rfl⟩⟩
    rw [card_mem_transversals hC, card_mem_transversals hU]
  rw [edgeGenFunOn_eq_sum_transversals hQ, hfil, Finset.sum_singleton,
    setWeight_stabilizingReps_eq_mul hQ.no_sink Subset.rfl,
    setWeight_sinkSet_self (isSourceFactorizable_repDAGAssignment hQ.no_sink), one_mul]

/-- General edge-variable recurrence for $P_U(\mathbf{x})$. -/
theorem edgeGenFunOn_rec_eq (hQ : QuiverNonterminal Q₀) (U : Finset (RepVertex V)) :
    edgeGenFunOn V U =
      (if U ∈ transversals V then setWeight (repGraphs U) else 0) +
        ∑ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : Q₀, 1 ≤ #(fiber T a)),
          (-1 : EdgePoly (RepVertex V)) ^ (#(U \ T) - 1) * edgeGenFunOn V T *
            ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber (U \ T) e.left, ∑ v ∈ fiber T e.right,
              MvPolynomial.X
                (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [edgeGenFunOn_eq_sum_transversals hQ]
  have hstep : ∀ C ∈ (transversals V).filter (· ⊆ U),
      ∑ W ∈ stabilizingReps V C U, graphWeight (repGraph W) =
        (if U = C then setWeight (repGraphs C) else 0) +
          ∑ T ∈ Finset.Ico C U,
            (∑ W ∈ stabilizingReps V C T, graphWeight (repGraph W)) *
              attachingWeightMatrix (repDAGAssignment V) T U :=
    fun C hC ↦ setWeight_stabilizingReps_rec hQ.no_sink (Finset.mem_filter.1 hC).2
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  congr 1
  · by_cases hU : U ∈ transversals V
    · refine Eq.trans (Finset.sum_eq_single_of_mem U (Finset.mem_filter.2 ⟨hU, Subset.rfl⟩)
        fun C _ hne ↦ by simp [hne.symm]) (by simp [hU])
    · refine Eq.trans (Finset.sum_eq_zero fun C hC ↦ ?_) (by simp [hU])
      have hne : U ≠ C := fun h ↦ hU (h ▸ (Finset.mem_filter.1 hC).1)
      simp [hne]
  · rw [Finset.sum_comm' (t' := U.ssubsets.filter fun T ↦ ∀ a : Q₀, 1 ≤ #(fiber T a))
      (s' := fun T ↦ (transversals V).filter (· ⊆ T)) fun C T ↦ ?_]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [← Finset.sum_mul, ← edgeGenFunOn_eq_sum_transversals hQ,
        attachingWeightMatrix_repDAGAssignment hQ.no_sink]
      have hss : T ⊂ U := Finset.mem_ssubsets.1 (Finset.mem_filter.1 hT).1
      split_ifs; ring
    · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_ssubsets]
      exact ⟨fun ⟨⟨hC, _⟩, hCT, hTU⟩ ↦
          ⟨⟨hC, hCT⟩, hTU, exists_transversal_subset_iff.1 ⟨C, hC, hCT⟩⟩,
        fun ⟨⟨hC, hCT⟩, hTU, _⟩ ↦ ⟨⟨hC, hCT.trans hTU.subset⟩, hCT, hTU⟩⟩

/-- Equation `\eqref{eq:edge_recurrence}`: edge-variable recurrence for $P_U(\mathbf{x})$ when
$U$ is not a transversal. -/
theorem edgeGenFunOn_rec (hQ : QuiverNonterminal Q₀) {U : Finset (RepVertex V)}
    (hU : U ∉ transversals V) :
    edgeGenFunOn V U =
      ∑ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : Q₀, 1 ≤ #(fiber T a)),
        (-1 : EdgePoly (RepVertex V)) ^ (#(U \ T) - 1) * edgeGenFunOn V T *
          ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber (U \ T) e.left, ∑ v ∈ fiber T e.right,
            MvPolynomial.X
              (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [edgeGenFunOn_rec_eq hQ]; simp [hU]

end EdgeRecurrence

section SubquiverPartition

/-- Vertex type `{ a : Q₀ // a ∈ X }` of the induced subquiver $Q(X)$ on `X : Finset Q₀`. -/
abbrev SubquiverType {Q₀ : Type*} (X : Finset Q₀) : Type _ := { a : Q₀ // a ∈ X }

/-- Induced quiver structure on `SubquiverType X`. -/
scoped instance instQuiverSubquiverType {Q₀ : Type*} [Quiver Q₀] (X : Finset Q₀) :
    Quiver (SubquiverType X) where Hom a b := a.1 ⟶ b.1

/-- `Fintype` instance for arrows in `SubquiverType X`. -/
scoped instance instFintypeSubquiverTypeHom {Q₀ : Type*} [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (X : Finset Q₀) (a b : SubquiverType X) :
    Fintype (a ⟶ b) := ‹∀ a b : Q₀, Fintype (a ⟶ b)› a.1 b.1

/-- `DecidableEq` instance for arrows in `SubquiverType X`. -/
scoped instance instDecidableEqSubquiverTypeHom {Q₀ : Type*} [Quiver Q₀]
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] (X : Finset Q₀) (a b : SubquiverType X) :
    DecidableEq (a ⟶ b) := ‹∀ a b : Q₀, DecidableEq (a ⟶ b)› a.1 b.1

private def subquiverMapPath {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀} {a : SubquiverType X} :
    ∀ {b : SubquiverType X}, Quiver.Path a b → Quiver.Path a.1 b.1
  | _, .nil => .nil
  | _, .cons p α => (subquiverMapPath p).cons α

private lemma length_subquiverMapPath {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀}
    {a b : SubquiverType X} (p : Quiver.Path a b) : (subquiverMapPath p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [subquiverMapPath, ih]

private lemma exists_liftPathToSubquiver {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀}
    (hXc' : ∀ {u v : Q₀}, v ∈ X → (u ⟶ v) → u ∈ X) {a : Q₀} :
    ∀ {b : Q₀} (p : Quiver.Path a b) (hb : b ∈ X),
      ∃ ha : a ∈ X, ∃ q : Quiver.Path (⟨a, ha⟩ : SubquiverType X) ⟨b, hb⟩,
        q.length = p.length
  | _, .nil, hb => ⟨hb, .nil, rfl⟩
  | _, .cons p α, hb =>
    let ⟨ha, q, hlen⟩ := exists_liftPathToSubquiver hXc' p (hXc' hb α)
    ⟨ha, q.cons α, by simp [hlen]⟩

/-- When `X` and `Xᶜ` are both successor-closed in a nonterminal quiver `Q₀`, the induced
subquiver `SubquiverType X` is also nonterminal. -/
theorem quiverNonterminal_induced_of_partition {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    [Quiver Q₀] (hQ : QuiverNonterminal Q₀) {X : Finset Q₀} (hX : IsQuiverSuccessorClosed X)
    (hXc : IsQuiverSuccessorClosed Xᶜ) : QuiverNonterminal (SubquiverType X) where
  no_sink a :=
    let ⟨b, ⟨α⟩⟩ := hQ.no_sink a.1
    ⟨⟨b, isQuiverSuccessorClosed_iff_arrow.1 hX a.1 a.2 b ⟨α⟩⟩, ⟨α⟩⟩
  long_path b := by
    obtain ⟨a, p, hp⟩ := hQ.long_path b.1
    have hXc' : ∀ {u v : Q₀}, v ∈ X → (u ⟶ v) → u ∈ X := fun hv α ↦ by
      by_contra hu
      exact (Finset.mem_compl.1 (isQuiverSuccessorClosed_iff_arrow.1 hXc _
        (Finset.mem_compl.2 hu) _ ⟨α⟩)) hv
    obtain ⟨ha, q, hlen⟩ := exists_liftPathToSubquiver hXc' p b.2
    exact ⟨⟨a, ha⟩, q, hlen.symm ▸ (Fintype.card_subtype_le _).trans hp⟩

/-- Restriction of the fiber family `V` to the induced subquiver `SubquiverType X`. -/
abbrev subquiverFamily {Q₀ : Type*} (V : Q₀ → Type*) (X : Finset Q₀) :
    SubquiverType X → Type _ := fun a ↦ V a.1

/-- Canonical injection of edges of $G(Q(X))$ into edges of $G(Q)$. -/
def subquiverEdgeIncl {Q₀ : Type*} [Quiver Q₀] (V : Q₀ → Type*) (X : Finset Q₀) :
    Quiver.Total (RepVertex (subquiverFamily V X)) ↪ Quiver.Total (RepVertex V) where
  toFun e := ⟨⟨e.left.vertex.1, e.left.elem⟩, ⟨e.right.vertex.1, e.right.elem⟩, e.hom⟩
  inj' e₁ e₂ h := by
    rcases e₁ with ⟨⟨⟨la₁, hla₁⟩, u₁⟩, ⟨⟨rb₁, hrb₁⟩, v₁⟩, α₁⟩
    rcases e₂ with ⟨⟨⟨la₂, hla₂⟩, u₂⟩, ⟨⟨rb₂, hrb₂⟩, v₂⟩, α₂⟩
    dsimp at h; cases h; rfl

@[simp] theorem subquiverEdgeIncl_apply {Q₀ : Type*} [Quiver Q₀] (V : Q₀ → Type*)
    (X : Finset Q₀) {a b : SubquiverType X} (u : V a.1) (v : V b.1) (α : a ⟶ b) :
    subquiverEdgeIncl V X ⟨⟨a, u⟩, ⟨b, v⟩, α⟩ = ⟨⟨a.1, u⟩, ⟨b.1, v⟩, α⟩ := rfl

/-- Algebra inclusion $R_{G(Q(X))_E} \to R_{G(Q)_E}$ induced by `subquiverEdgeIncl`. -/
noncomputable def subquiverEdgeMap {Q₀ : Type*} [Quiver Q₀] (V : Q₀ → Type*) (X : Finset Q₀) :
    EdgePoly (RepVertex (subquiverFamily V X)) →ₐ[ℤ] EdgePoly (RepVertex V) :=
  MvPolynomial.rename (subquiverEdgeIncl V X)

@[simp] theorem subquiverEdgeMap_X {Q₀ : Type*} [Quiver Q₀] (V : Q₀ → Type*) (X : Finset Q₀)
    (e : Quiver.Total (RepVertex (subquiverFamily V X))) :
    subquiverEdgeMap V X (MvPolynomial.X e) = MvPolynomial.X (subquiverEdgeIncl V X e) :=
  MvPolynomial.rename_X _ e

section FinpartitionFactorization

private lemma arrow_mem_of_closed {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀}
    (hX : IsQuiverSuccessorClosed X) {a b : Q₀} (ha : a ∈ X) (α : a ⟶ b) : b ∈ X :=
  isQuiverSuccessorClosed_iff_arrow.1 hX a ha b ⟨α⟩

private lemma path_mem_of_closed {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀}
    (hX : IsQuiverSuccessorClosed X) {a : Q₀} :
    ∀ {b : Q₀} (_p : Quiver.Path a b), a ∈ X → b ∈ X
  | _, .nil, ha => ha
  | _, .cons p α, ha => arrow_mem_of_closed hX (path_mem_of_closed hX p ha) α

private def pullPathToBlock {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀}
    (hX : IsQuiverSuccessorClosed X) {a : Q₀} (ha : a ∈ X) :
    ∀ {b : Q₀} (p : Quiver.Path a b),
      Quiver.Path (⟨a, ha⟩ : SubquiverType X) ⟨b, path_mem_of_closed hX p ha⟩
  | _, .nil => .nil
  | _, .cons p α => (pullPathToBlock hX ha p).cons α

private lemma length_pullPathToBlock {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀}
    (hX : IsQuiverSuccessorClosed X) {a : Q₀} (ha : a ∈ X) {b : Q₀} (p : Quiver.Path a b) :
    (pullPathToBlock hX ha p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [pullPathToBlock, ih]

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]

private noncomputable def blockOf (P : Finset (Finset Q₀)) (hcov : P.biUnion id = Finset.univ)
    (a : Q₀) : ↥P :=
  ⟨Classical.choose (Finset.mem_biUnion.1 (hcov ▸ Finset.mem_univ a)),
    (Classical.choose_spec (Finset.mem_biUnion.1 (hcov ▸ Finset.mem_univ a))).1⟩

private lemma mem_blockOf (P : Finset (Finset Q₀)) (hcov : P.biUnion id = Finset.univ)
    (a : Q₀) : a ∈ (blockOf P hcov a).1 :=
  (Classical.choose_spec (Finset.mem_biUnion.1 (hcov ▸ Finset.mem_univ a))).2

private lemma blockOf_eq {P : Finset (Finset Q₀)}
    (hdisj : (P : Set (Finset Q₀)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    {X : ↥P} {a : Q₀} (ha : a ∈ X.1) : blockOf P hcov a = X := by
  by_contra hne
  exact Finset.disjoint_left.1
    (hdisj (blockOf P hcov a).2 X.2 (fun h ↦ hne (Subtype.ext h)))
    (mem_blockOf P hcov a) ha

variable [Quiver Q₀] {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

omit [Fintype Q₀] in
private lemma block_map_eq {P : Finset (Finset Q₀)}
    (W_ : ∀ X : ↥P, RepOn (subquiverFamily V X.1) Finset.univ)
    {X Y : ↥P} (hYX : Y = X) {a b : Q₀} (ha' : a ∈ Y.1) (hb' : b ∈ Y.1)
    (ha : a ∈ X.1) (hb : b ∈ X.1) (α : a ⟶ b)
    (u : ↥(fiber Finset.univ (⟨a, ha⟩ : SubquiverType X.1))) :
    (((W_ Y).map (a := (⟨a, ha'⟩ : SubquiverType Y.1)) (b := (⟨b, hb'⟩ : SubquiverType Y.1))
      α ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩).1 : V b) =
      (((W_ X).map (a := (⟨a, ha⟩ : SubquiverType X.1)) (b := (⟨b, hb⟩ : SubquiverType X.1))
        α u).1 : V b) := by
  subst hYX
  exact congrArg (fun x ↦ ((W_ Y).map (a := (⟨a, ha'⟩ : SubquiverType Y.1))
    (b := (⟨b, hb'⟩ : SubquiverType Y.1)) α x).1) (Subtype.ext rfl)

private noncomputable def finpartitionRepEquiv (P : Finset (Finset Q₀))
    (hdisj : (P : Set (Finset Q₀)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    (hclosed : ∀ X ∈ P, IsQuiverSuccessorClosed X) :
    RepOn V Finset.univ ≃ ∀ X : ↥P, RepOn (subquiverFamily V X.1) Finset.univ where
  toFun W X :=
    ⟨fun {a b} α u ↦ ⟨(W.map (a := a.1) (b := b.1) α
      ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩).1, mem_fiber.2 (Finset.mem_univ _)⟩⟩
  invFun W_ :=
    ⟨fun {a b} α u ↦
      let X := blockOf P hcov a
      let hb : b ∈ X.1 := arrow_mem_of_closed (hclosed X.1 X.2) (mem_blockOf P hcov a) α
      let v := (W_ X).map (a := (⟨a, mem_blockOf P hcov a⟩ : SubquiverType X.1))
        (b := (⟨b, hb⟩ : SubquiverType X.1)) α ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩
      ⟨v.1, mem_fiber.2 (Finset.mem_univ _)⟩⟩
  left_inv W := by
    ext a b α u
    exact congrArg (fun x ↦ (W.map α x).1) (Subtype.ext rfl)
  right_inv W_ := by
    funext X; ext a b α u
    exact block_map_eq W_ (blockOf_eq hdisj hcov a.2) (mem_blockOf P hcov a.1) _ a.2 b.2 α u

private lemma evalPath_finpartition_toFun (P : Finset (Finset Q₀))
    (hdisj : (P : Set (Finset Q₀)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    (hclosed : ∀ X ∈ P, IsQuiverSuccessorClosed X) (W : RepOn V Finset.univ) (X : ↥P)
    {a b : SubquiverType X.1} (p : Quiver.Path a b) (u : ↥(fiber Finset.univ a)) :
    ((finpartitionRepEquiv P hdisj hcov hclosed W X).evalPath p u).1 =
      (W.evalPath (subquiverMapPath p) ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩).1 := by
  induction p with
  | nil => rfl
  | cons p α ih =>
    simp only [SetRep.evalPath_cons, subquiverMapPath, finpartitionRepEquiv]
    exact congrArg (fun x ↦ (W.map α x).1) (Subtype.ext ih)

private lemma eventuallyConstantReps_eq_on_univ {W₀ : Type*} [Fintype W₀] [DecidableEq W₀]
    [Quiver W₀] [∀ a b : W₀, Fintype (a ⟶ b)] [∀ a b : W₀, DecidableEq (a ⟶ b)]
    {V₀ : W₀ → Type*} [∀ a, Fintype (V₀ a)] [∀ a, DecidableEq (V₀ a)] :
    eventuallyConstantReps V₀ = eventuallyConstantRepsOn V₀ Finset.univ := by
  ext W; simp [mem_eventuallyConstantReps, mem_eventuallyConstantRepsOn, isEventuallyConstant_def]

variable [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]

omit [∀ a b : Q₀, DecidableEq (a ⟶ b)] in
private lemma graphWeight_repGraph_finpartition (P : Finset (Finset Q₀))
    (hdisj : (P : Set (Finset Q₀)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    (hclosed : ∀ X ∈ P, IsQuiverSuccessorClosed X) (W : RepOn V Finset.univ) :
    graphWeight (repGraph W) =
      ∏ X : ↥P, subquiverEdgeMap V X.1
        (graphWeight (repGraph (finpartitionRepEquiv P hdisj hcov hclosed W X))) := by
  classical
  have hedges : (repGraph W).edges = (Finset.univ : Finset ↥P).biUnion fun X ↦
      (repGraph (finpartitionRepEquiv P hdisj hcov hclosed W X)).edges.map
        (subquiverEdgeIncl V X.1) := by
    ext e
    simp only [mem_repGraph_edges, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    refine ⟨fun ⟨_, he⟩ ↦ ?_, fun ⟨_, e', ⟨_, he'⟩, hre⟩ ↦ ⟨trivial, hre ▸ he'⟩⟩
    let X := blockOf P hcov e.left.vertex
    have hb : e.right.vertex ∈ X.1 :=
      arrow_mem_of_closed (hclosed X.1 X.2) (mem_blockOf P hcov e.left.vertex) e.hom
    refine ⟨X, ⟨⟨⟨e.left.vertex, mem_blockOf P hcov e.left.vertex⟩, e.left.elem⟩,
      ⟨⟨e.right.vertex, hb⟩, e.right.elem⟩, e.hom⟩, ⟨trivial, he⟩, ?_⟩
    cases e; rfl
  have hpdisj : ((Finset.univ : Finset ↥P) : Set ↥P).PairwiseDisjoint fun X ↦
      (repGraph (finpartitionRepEquiv P hdisj hcov hclosed W X)).edges.map
        (subquiverEdgeIncl V X.1) := by
    intro X₁ _ X₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro _ h1 h2; simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨e₁, _, rfl⟩; rcases h2 with ⟨e₂, _, heq⟩
    have hv2 : e₁.left.vertex.1 ∈ X₂.1 := by
      have hL : e₁.left.vertex.1 = e₂.left.vertex.1 :=
        congrArg (fun x : Quiver.Total (RepVertex V) ↦ x.left.vertex) heq.symm
      rw [hL]; exact e₂.left.vertex.2
    exact False.elim (Finset.disjoint_left.1
      (hdisj X₁.2 X₂.2 (fun h ↦ hne (Subtype.ext h))) e₁.left.vertex.2 hv2)
  rw [graphWeight_def, hedges, Finset.prod_biUnion hpdisj]
  refine Finset.prod_congr rfl fun X _ ↦ ?_
  rw [Finset.prod_map, graphWeight_def, map_prod]
  exact Finset.prod_congr rfl fun e' _ ↦ by simp

private lemma mem_eventuallyConstantReps_finpartition (P : Finset (Finset Q₀))
    (hdisj : (P : Set (Finset Q₀)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    (hclosed : ∀ X ∈ P, IsQuiverSuccessorClosed X) (W : RepOn V Finset.univ) :
    W ∈ eventuallyConstantReps V ↔
      ∀ X : ↥P, finpartitionRepEquiv P hdisj hcov hclosed W X ∈
        eventuallyConstantReps (subquiverFamily V X.1) := by
  classical
  simp only [mem_eventuallyConstantReps, stabilizesIn_def]
  constructor
  · rintro ⟨C, hC, hcl, l₀, hl₀⟩ X
    refine ⟨mkTransversal (fun a ↦ transversalElem hC a.1), mkTransversal_mem_transversals _,
      fun {a b} α u hu ↦ ?_, l₀, fun {a b} p hp u ↦ ?_⟩
    · rw [fiber_mkTransversal, Finset.mem_singleton] at hu ⊢
      have hu' : u.1 ∈ fiber C a.1 := by
        rw [fiber_transversal_eq_singleton hC a.1, Finset.mem_singleton]; exact hu
      have hres := hcl α ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩ hu'
      rw [fiber_transversal_eq_singleton hC b.1, Finset.mem_singleton] at hres
      dsimp only [finpartitionRepEquiv]; exact hres
    · rw [evalPath_finpartition_toFun, fiber_mkTransversal, Finset.mem_singleton]
      have hres := hl₀ (subquiverMapPath p)
        (by rw [length_subquiverMapPath]; exact hp) ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩
      rwa [fiber_transversal_eq_singleton hC b.1, Finset.mem_singleton] at hres
  · intro h
    choose C_ hC_ hstab using h; choose hcl_ l_ hl_ using hstab
    let C := mkTransversal (fun a : Q₀ ↦
      transversalElem (hC_ (blockOf P hcov a)) ⟨a, mem_blockOf P hcov a⟩)
    refine ⟨C, mkTransversal_mem_transversals _, fun {a b} α u hu ↦ ?_, ∑ X : ↥P, l_ X, ?_⟩
    · let X := blockOf P hcov a
      have hb : b ∈ X.1 := arrow_mem_of_closed (hclosed X.1 X.2) (mem_blockOf P hcov a) α
      rw [fiber_mkTransversal, Finset.mem_singleton] at hu ⊢
      have hres := hcl_ X (a := ⟨a, mem_blockOf P hcov a⟩) (b := ⟨b, hb⟩) α
        ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩
        (by rw [fiber_transversal_eq_singleton (hC_ X) ⟨a, mem_blockOf P hcov a⟩,
          Finset.mem_singleton]; exact hu)
      dsimp only [finpartitionRepEquiv] at hres
      rw [fiber_transversal_eq_singleton (hC_ X) ⟨b, hb⟩, Finset.mem_singleton] at hres
      have hsub : ∀ (Y : ↥P) (hb' : b ∈ Y.1), Y = X →
          transversalElem (hC_ Y) ⟨b, hb'⟩ = transversalElem (hC_ X) ⟨b, hb⟩ := by
        rintro Y _ rfl; rfl
      exact hres.trans (hsub (blockOf P hcov b) (mem_blockOf P hcov b)
        (blockOf_eq hdisj hcov hb)).symm
    · intro a b p hp u
      let X := blockOf P hcov a
      let p_X := pullPathToBlock (hclosed X.1 X.2) (mem_blockOf P hcov a) p
      have hlen : l_ X < p_X.length := by
        have hle := Finset.single_le_sum (f := l_) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ X)
        rw [length_pullPathToBlock]; omega
      have heq_map : subquiverMapPath p_X = p := by
        clear hlen hp; induction p with | nil => rfl | cons p α ih =>
        simp only [p_X, pullPathToBlock, subquiverMapPath] at ih ⊢; rw [ih]
      have heval : (W.evalPath p u).1 =
          ((finpartitionRepEquiv P hdisj hcov hclosed W X).evalPath p_X
            ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩).1 := by
        rw [evalPath_finpartition_toFun, heq_map]
      have hb : b ∈ X.1 := path_mem_of_closed (hclosed X.1 X.2) p (mem_blockOf P hcov a)
      have hres := hl_ X p_X hlen ⟨u.1, mem_fiber.2 (Finset.mem_univ _)⟩
      rw [fiber_transversal_eq_singleton (hC_ X) ⟨b, hb⟩, Finset.mem_singleton] at hres
      rw [fiber_mkTransversal, Finset.mem_singleton, heval, hres]
      have hsub : ∀ (Y : ↥P) (hb' : b ∈ Y.1), Y = X →
          transversalElem (hC_ X) ⟨b, hb⟩ = transversalElem (hC_ Y) ⟨b, hb'⟩ := by
        rintro Y _ rfl; rfl
      exact hsub (blockOf P hcov b) (mem_blockOf P hcov b) (blockOf_eq hdisj hcov hb)

/-- Factorization of $P(\mathbf{x})$ across any finite partition of $Q_0$ into successor-closed
subsets. -/
theorem edgeGenFun_prod_of_finpartition (P : Finset (Finset Q₀))
    (hdisj : (P : Set (Finset Q₀)).PairwiseDisjoint id) (hcov : P.biUnion id = Finset.univ)
    (hclosed : ∀ X ∈ P, IsQuiverSuccessorClosed X) :
    edgeGenFun V = ∏ X ∈ P, subquiverEdgeMap V X (edgeGenFun (subquiverFamily V X)) := by
  let equivRep := finpartitionRepEquiv (V := V) P hdisj hcov hclosed
  let equivEC : ↥(eventuallyConstantReps V) ≃
      ∀ X : ↥P, ↥(eventuallyConstantReps (subquiverFamily V X.1)) :=
    { toFun := fun W X ↦ ⟨equivRep W.1 X,
        (mem_eventuallyConstantReps_finpartition P hdisj hcov hclosed W.1).1 W.2 X⟩
      invFun := fun W_ ↦ ⟨equivRep.symm (fun X ↦ (W_ X).1),
        (mem_eventuallyConstantReps_finpartition P hdisj hcov hclosed _).2 fun X ↦ by
          have h := congrFun (equivRep.apply_symm_apply (fun Y ↦ (W_ Y).1)) X
          simpa only [equivRep, h] using (W_ X).2⟩
      left_inv := fun W ↦ Subtype.ext (equivRep.symm_apply_apply W.1)
      right_inv := fun W_ ↦ funext fun X ↦
        Subtype.ext (congrFun (equivRep.apply_symm_apply (fun Y ↦ (W_ Y).1)) X) }
  rw [edgeGenFun_def, edgeGenFunOn_def, ← eventuallyConstantReps_eq_on_univ,
    ← Finset.sum_coe_sort (eventuallyConstantReps V),
    Fintype.sum_equiv equivEC _
      (fun W_ ↦ ∏ X : ↥P, subquiverEdgeMap V X.1 (graphWeight (repGraph (W_ X).1)))
      fun W ↦ graphWeight_repGraph_finpartition P hdisj hcov hclosed W.1,
    ← Fintype.prod_sum fun (X : ↥P) (W : ↥(eventuallyConstantReps (subquiverFamily V X.1))) ↦
      subquiverEdgeMap V X.1 (graphWeight (repGraph W.1)),
    ← Finset.prod_coe_sort P]
  refine Finset.prod_congr rfl fun X _ ↦ ?_
  rw [← map_sum, Finset.sum_coe_sort (eventuallyConstantReps (subquiverFamily V X.1))
    (fun W ↦ graphWeight (repGraph W)), eventuallyConstantReps_eq_on_univ, ← edgeGenFunOn_def,
    ← edgeGenFun_def]

/-- Binary factorization $P(\mathbf{x}) = P^{Q(X)}_U(\mathbf{x}) P^{Q(Y)}_T(\mathbf{x})$
across a successor-closed bipartition $(X, X^c)$ of $Q_0$. -/
theorem edgeGenFun_prod_of_partition {X : Finset Q₀} (hX : IsQuiverSuccessorClosed X)
    (hXc : IsQuiverSuccessorClosed Xᶜ) :
    edgeGenFun V =
      subquiverEdgeMap V X (edgeGenFun (subquiverFamily V X)) *
        subquiverEdgeMap V Xᶜ (edgeGenFun (subquiverFamily V Xᶜ)) := by
  by_cases hne : X = Xᶜ
  · have : IsEmpty Q₀ := ⟨fun a ↦ by have ha := congrArg (a ∈ ·) hne; simp at ha⟩
    have h1 := edgeGenFun_prod_of_finpartition (V := V) ∅ (by simp)
      (by ext a; exact (IsEmpty.false a).elim) (by simp)
    have h2 := edgeGenFun_prod_of_finpartition (V := subquiverFamily V X) ∅ (by simp)
      (by ext a; exact (IsEmpty.false a.1).elim) (by simp)
    have h3 := edgeGenFun_prod_of_finpartition (V := subquiverFamily V Xᶜ) ∅ (by simp)
      (by ext a; exact (IsEmpty.false a.1).elim) (by simp)
    simp only [Finset.prod_empty] at h1 h2 h3
    rw [h1, h2, h3, map_one, map_one, mul_one]
  · have hdisj : (({X, Xᶜ} : Finset (Finset Q₀)) : Set (Finset Q₀)).PairwiseDisjoint id := by
      intro A hA B hB hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hab
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hab
    have hcov : ({X, Xᶜ} : Finset (Finset Q₀)).biUnion id = Finset.univ := by ext; simp
    have hcl : ∀ Y ∈ ({X, Xᶜ} : Finset (Finset Q₀)), IsQuiverSuccessorClosed Y := by
      intro Y hY; rcases Finset.mem_insert.1 hY with rfl | hY
      · exact hX
      · rw [Finset.mem_singleton.1 hY]; exact hXc
    rw [edgeGenFun_prod_of_finpartition {X, Xᶜ} hdisj hcov hcl, Finset.prod_pair hne]

end FinpartitionFactorization

end SubquiverPartition

/-! ### Section 4.3: Generating Function in Target Variables -/

section TargetGenFun

theorem toNat_mulVec_quiverAdjMatrix {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (v : Q₀ → ℕ) (b : Q₀) :
    ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (v a : ℤ)) b).toNat =
      ∑ a : Q₀, Fintype.card (a ⟶ b) * v a := by
  have hnonneg : 0 ≤ (quiverAdjMatrix Q₀ *ᵥ fun a ↦ (v a : ℤ)) b := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (quiverAdjMatrix_nonneg b a) (Int.natCast_nonneg _)
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnonneg, Matrix.mulVec_apply_eq_sum]
  simp only [quiverAdjMatrix_apply, Nat.cast_sum, Nat.cast_mul]

section TargetFormulas

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

private lemma vecPow_e1Vec_sdiff {T U : Finset (RepVertex V)} (hTU : T ⊆ U) :
    vecPow (e1Vec T)
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber (U \ T) a) : ℤ)) b).toNat) =
      vecPow (e1Vec T) (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ
        fun a ↦ (#(fiber U a) : ℤ) - (#(fiber T a) : ℤ)) b).toNat) := by
  congr 1; ext b; congr 2; ext a
  rw [fiber_sdiff, Finset.card_sdiff_of_subset (subset_iff_fiber_subset.1 hTU a),
    Int.ofNat_sub (Finset.card_le_card (subset_iff_fiber_subset.1 hTU a))]

private lemma vecPow_e1Vec_transversal {C : Finset (RepVertex V)} (hC : C ∈ transversals V) :
    vecPow (e1Vec C)
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber C a) : ℤ)) b).toNat) =
      ∏ b : Q₀, MvPolynomial.X (⟨b, transversalElem hC b⟩ : RepVertex V) ^ quiverInDeg Q₀ b := by
  rw [vecPow_def]; refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [e1Vec_apply, fiber_transversal_eq_singleton hC b, e1_singleton]
  have hfun : (fun a : Q₀ ↦ (#(fiber C a) : ℤ)) = fun _ ↦ (1 : ℤ) := by
    ext a; simp [mem_transversals.1 hC a]
  rw [hfun, quiverAdjMatrix_mulVec_one, Int.toNat_natCast]

variable [∀ a b : Q₀, DecidableEq (a ⟶ b)]

/-- Unsimplified target-variable formula `\eqref{w(R_U(TtoS))_var_unsimplified}`. -/
theorem targetSpec_setWeight_repGraphsTo_prod_edges {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) :
    targetSpec (RepVertex V) (setWeight (repGraphsTo U T S)) =
      ∏ e : Quiver.Total Q₀, e1 (fiber S e.right) ^ #(fiber T e.left) := by
  rw [setWeight_repGraphsTo hTU hSU, map_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [map_prod]; simp_rw [map_sum, targetSpec_X]; rw [Finset.prod_const, e1_def]

/-- Equation `\eqref{R_U(S,T)_weight_targets_2}`:
$w(\mathcal{R}_U(T \to S)) \mapsto \mathbf{e}_1(S)^{\mathsf{A}(Q)\mathbf{T}}$. -/
theorem targetSpec_setWeight_repGraphsTo {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) :
    targetSpec (RepVertex V) (setWeight (repGraphsTo U T S)) =
      vecPow (e1Vec S)
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber T a) : ℤ)) b).toNat) := by
  let equivTot : Quiver.Total Q₀ ≃ Σ b : Q₀, Σ a : Q₀, (a ⟶ b) :=
    { toFun := fun e ↦ ⟨e.right, e.left, e.hom⟩
      invFun := fun p ↦ ⟨p.2.1, p.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [targetSpec_setWeight_repGraphsTo_prod_edges hTU hSU, vecPow_def,
    Fintype.prod_equiv equivTot (fun e ↦ e1 (fiber S e.right) ^ #(fiber T e.left))
      (fun p ↦ e1 (fiber S p.1) ^ #(fiber T p.2.1)) (fun _ ↦ rfl),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [Fintype.prod_sigma, e1Vec_apply, toNat_mulVec_quiverAdjMatrix]
  simp_rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm #(fiber T _),
    Finset.prod_pow_eq_pow_sum]

/-- Target specialization of $w(\mathcal{R}(S))$. -/
theorem targetSpec_setWeight_repGraphs (S : Finset (RepVertex V)) :
    targetSpec (RepVertex V) (setWeight (repGraphs S)) =
      vecPow (e1Vec S)
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber S a) : ℤ)) b).toNat) := by
  rw [repGraphs_def, targetSpec_setWeight_repGraphsTo Subset.rfl Subset.rfl]

/-- Target specialization of attaching weights $A(T, U)$. -/
theorem targetSpec_attachingWeight (hQ : IsSinkless Q₀) {T U : Finset (RepVertex V)}
    (hTU : T ⊆ U) :
    targetSpec (RepVertex V) (attachingWeight (repDAGAssignment V) T U) =
      vecPow (e1Vec (U \ T))
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber T a) : ℤ)) b).toNat) := by
  rw [attachingWeight_def, attachingSet_repDAGAssignment_eq hQ hTU,
    targetSpec_setWeight_repGraphsTo hTU Finset.sdiff_subset]

/-- Target-variable attaching weight matrix $M$. -/
noncomputable def targetAttachingMatrix (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] :
    Matrix (Finset (RepVertex V)) (Finset (RepVertex V)) (VertexPoly (RepVertex V)) :=
  (attachingWeightMatrix (repDAGAssignment V)).map (targetSpec (RepVertex V))

theorem targetAttachingMatrix_def :
    targetAttachingMatrix V =
      (attachingWeightMatrix (repDAGAssignment V)).map (targetSpec (RepVertex V)) := rfl

@[simp, grind =] theorem targetAttachingMatrix_entry (T U : Finset (RepVertex V)) :
    targetAttachingMatrix V T U =
      targetSpec (RepVertex V) (attachingWeightMatrix (repDAGAssignment V) T U) := rfl

/-- Equation `\eqref{eq_W_quiver_tar_var}`: entries of the target-specialized attaching weight
matrix. -/
theorem targetAttachingMatrix_apply (hQ : IsSinkless Q₀) (T U : Finset (RepVertex V)) :
    targetAttachingMatrix V T U =
      if T ⊂ U then
        (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) *
          vecPow (e1Vec T)
            (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ
              fun a ↦ (#(fiber U a) : ℤ) - (#(fiber T a) : ℤ)) b).toNat)
      else 0 := by
  rw [targetAttachingMatrix_def, Matrix.map_apply, attachingWeightMatrix_apply]
  split_ifs with hTU
  · rw [map_mul, map_pow, map_neg, map_one,
      targetSpec_attachingWeight hQ Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hTU.subset,
      vecPow_e1Vec_sdiff hTU.subset]
  · simp

theorem targetAttachingMatrix_strictUpper (T U : Finset (RepVertex V))
    (hne : targetAttachingMatrix V T U ≠ 0) : T < U := by
  rw [targetAttachingMatrix_def, Matrix.map_apply] at hne
  exact attachingWeightMatrix_strictUpper (repDAGAssignment V) T U
    fun h0 ↦ hne (by rw [h0, map_zero])

private lemma targetSpec_inv_one_sub_attachingWeightMatrix (S U : Finset (RepVertex V)) :
    targetSpec (RepVertex V) ((1 - attachingWeightMatrix (repDAGAssignment V))⁻¹ S U) =
      (1 - targetAttachingMatrix V)⁻¹ S U := by
  have h1 := inv_one_sub_eq_sum_pow_of_strictUpper
    (attachingWeightMatrix_strictUpper (repDAGAssignment V))
  have h2 := inv_one_sub_eq_sum_pow_of_strictUpper (targetAttachingMatrix_strictUpper (V := V))
  rw [h1, h2, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hpow : ∀ k : ℕ, (targetAttachingMatrix V) ^ k =
      ((attachingWeightMatrix (repDAGAssignment V)) ^ k).map (targetSpec (RepVertex V)) := by
    intro k; induction k with
    | zero => ext a b; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.map_apply, targetAttachingMatrix_entry,
        map_mul]
  rw [hpow d, Matrix.map_apply]

/-- Target specialization of $w(\mathrm{EC}_S(U))$ via $(I - M)^{-1}_{S, U}$. -/
theorem targetSpec_stabilizingReps_eq_inv (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    targetSpec (RepVertex V) (∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W)) =
      vecPow (e1Vec S)
          (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber S a) : ℤ)) b).toNat) *
        (1 - targetAttachingMatrix V)⁻¹ S U := by
  rw [setWeight_stabilizingReps_eq_mul hQ hSU,
    setWeight_sinkSet_eq_inv_one_sub (isSourceFactorizable_repDAGAssignment hQ),
    map_mul, targetSpec_setWeight_repGraphs, targetSpec_inv_one_sub_attachingWeightMatrix,
    mul_comm]

/-- Equation `\eqref{eq:target_specialized_DSU_chain}`: chain formula for
$w(\mathrm{EC}_S(U))$ in target variables. -/
theorem targetSpec_stabilizingReps_eq_chain (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    targetSpec (RepVertex V) (∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W)) =
      vecPow (e1Vec S)
          (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber S a) : ℤ)) b).toNat) *
        ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
          (-1 : VertexPoly (RepVertex V)) ^ (#(U \ S) - chainLen Γ) *
            chainProd (fun T₁ T₂ ↦
              vecPow (e1Vec T₁)
                (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ
                  fun a ↦ (#(fiber T₂ a) : ℤ) - (#(fiber T₁ a) : ℤ)) b).toNat)) Γ := by
  rw [setWeight_stabilizingReps_eq_chain_attaching hQ hSU, map_mul,
    targetSpec_setWeight_repGraphs, map_sum]
  congr 1; refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, map_chainProd (targetSpec (RepVertex V))]
  congr 1; refine chainProd_congr fun T₁ _ T₂ _ hlt ↦ ?_
  rw [targetSpec_attachingWeight hQ Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hlt.subset,
    vecPow_e1Vec_sdiff hlt.subset]

/-- First equation of `\eqref{eq:target_specialized_gen_fun_chains}`: target-variable generating
function $P(\mathbf{x})$ via $(I - M)^{-1}$. -/
theorem targetGenFun_eq_inv (hQ : QuiverNonterminal Q₀) :
    targetGenFun V =
      ∑ C : ↥(transversals V),
        (∏ b : Q₀,
          MvPolynomial.X (⟨b, transversalElem C.2 b⟩ : RepVertex V) ^ quiverInDeg Q₀ b) *
          (1 - targetAttachingMatrix V)⁻¹ C.1 Finset.univ := by
  rw [targetGenFun_def, edgeGenFun_eq_sum_transversals hQ, map_sum,
    ← Finset.sum_coe_sort (transversals V)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [targetSpec_stabilizingReps_eq_inv hQ.no_sink (Finset.subset_univ C.1),
    vecPow_e1Vec_transversal C.2]

/-- Second equation of `\eqref{eq:target_specialized_gen_fun_chains}`: chain expansion of
target-variable $P(\mathbf{x})$. -/
theorem targetGenFun_eq_sum_chainProd (hQ : QuiverNonterminal Q₀) :
    targetGenFun V =
      ∑ C : ↥(transversals V),
        (∏ b : Q₀,
          MvPolynomial.X (⟨b, transversalElem C.2 b⟩ : RepVertex V) ^ quiverInDeg Q₀ b) *
          ∑ Γ ∈ PosetChain.strictChainFinsetsIcc C.1 Finset.univ,
            (-1 : VertexPoly (RepVertex V)) ^ (#(Finset.univ \ C.1) - chainLen Γ) *
              chainProd (fun T₁ T₂ ↦
                vecPow (e1Vec T₁)
                  (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ
                    fun a ↦ (#(fiber T₂ a) : ℤ) - (#(fiber T₁ a) : ℤ)) b).toNat)) Γ := by
  rw [targetGenFun_def, edgeGenFun_eq_sum_transversals hQ, map_sum,
    ← Finset.sum_coe_sort (transversals V)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [targetSpec_stabilizingReps_eq_chain hQ.no_sink (Finset.subset_univ C.1),
    vecPow_e1Vec_transversal C.2]

end TargetFormulas

section TargetSymmetry

section VertexPerm

variable {Q₀ : Type*} {V : Q₀ → Type*}

/-- Algebra automorphism of $R_{\overline V}$ induced by $\sigma \in \prod_{a \in Q_0}
\mathfrak{S}_a$. -/
noncomputable def vertexPermHom (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    VertexPoly (RepVertex V) ≃ₐ[ℤ] VertexPoly (RepVertex V) :=
  MvPolynomial.renameEquiv ℤ (repVertexPerm σ)

theorem vertexPermHom_def (σ : ∀ a : Q₀, Equiv.Perm (V a)) :
    vertexPermHom (V := V) σ = MvPolynomial.renameEquiv ℤ (repVertexPerm σ) := rfl
@[simp] theorem vertexPermHom_X (σ : ∀ a : Q₀, Equiv.Perm (V a)) (u : RepVertex V) :
    vertexPermHom σ (MvPolynomial.X u) = MvPolynomial.X (repVertexPerm σ u) := by
  simp [vertexPermHom]
@[simp] theorem vertexPermHom_one (p : VertexPoly (RepVertex V)) :
    vertexPermHom (1 : ∀ a : Q₀, Equiv.Perm (V a)) p = p := by simp [vertexPermHom]
theorem vertexPermHom_mul (μ σ : ∀ a : Q₀, Equiv.Perm (V a)) (p : VertexPoly (RepVertex V)) :
    vertexPermHom (μ * σ) p = vertexPermHom μ (vertexPermHom σ p) := by
  simp only [vertexPermHom, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
    repVertexPerm_mul]; rfl

/-- Equivariance of $\varphi : R_{G(Q)_E} \to R_{\overline V}$ under
$\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem targetSpec_edgePermHom [Quiver Q₀] (σ : ∀ a : Q₀, Equiv.Perm (V a))
    (p : EdgePoly (RepVertex V)) :
    targetSpec (RepVertex V) (edgePermHom σ p) =
      vertexPermHom σ (targetSpec (RepVertex V) p) := by
  simp only [targetSpec_def, edgePermHom_def, vertexPermHom_def, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_rename]; rfl

end VertexPerm

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Invariance of the target-variable generating function $P(\mathbf{x})$ under
$\prod_{a \in Q_0} \mathfrak{S}_a$. -/
theorem vertexPermHom_targetGenFun (hQ : QuiverNonterminal Q₀) (μ : ∀ a : Q₀, Equiv.Perm (V a)) :
    vertexPermHom μ (targetGenFun V) = targetGenFun V := by
  rw [targetGenFun_def, ← targetSpec_edgePermHom, edgePermHom_edgeGenFun hQ μ]

/-- Quotient orbit-sum formula for the target-variable generating function $P(\mathbf{x})$. -/
theorem targetGenFun_orbitSum_quotient (hQ : QuiverNonterminal Q₀) {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    targetGenFun V =
      ∑ q : (∀ a : Q₀, Equiv.Perm (V a)) ⧸
          MulAction.stabilizer (∀ a : Q₀, Equiv.Perm (V a)) (⟨C₀, hC₀⟩ : ↥(transversals V)),
        vertexPermHom q.out (targetSpec (RepVertex V)
          (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W))) := by
  rw [targetGenFun_def]
  conv_lhs => rw [edgeGenFun_orbitSum_quotient hQ hC₀]
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ targetSpec_edgePermHom q.out _

/-- Integer orbit-sum formula for the target-variable generating function $P(\mathbf{x})$. -/
theorem targetGenFun_orbitSum_zsmul (hQ : QuiverNonterminal Q₀) {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    ((∏ a : Q₀, (Fintype.card (V a) - 1)!) : ℤ) • targetGenFun V =
      ∑ σ : ∀ a : Q₀, Equiv.Perm (V a),
        vertexPermHom σ (targetSpec (RepVertex V)
          (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W))) := by
  rw [targetGenFun_def, ← map_zsmul, edgeGenFun_orbitSum_zsmul hQ hC₀, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ targetSpec_edgePermHom σ _

/-- Rational orbit-sum formula for the target-variable generating function $P(\mathbf{x})$. -/
theorem targetGenFun_orbitSum_rat (hQ : QuiverNonterminal Q₀) {C₀ : Finset (RepVertex V)}
    (hC₀ : C₀ ∈ transversals V) :
    MvPolynomial.map (Int.castRingHom ℚ) (targetGenFun V) =
      (∏ a : Q₀, (Fintype.card (V a) - 1)! : ℚ)⁻¹ •
        ∑ σ : ∀ a : Q₀, Equiv.Perm (V a),
          MvPolynomial.map (Int.castRingHom ℚ) (vertexPermHom σ (targetSpec (RepVertex V)
            (∑ W ∈ stabilizingReps V C₀ Finset.univ, graphWeight (repGraph W)))) := by
  have hz := targetGenFun_orbitSum_zsmul hQ hC₀
  rw [← Nat.cast_prod] at hz
  have h := rat_orbit_of_zsmul (Finset.prod_pos fun a _ ↦ Nat.factorial_pos _) hz
  simpa [Nat.cast_prod, map_sum] using h

end TargetSymmetry

section TargetRecursion

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Base case of Remark `\label{rmk:target_recursion}`: when $U \in \mathcal{T}(V)$,
$P_U(\mathbf{x}) = \prod_{b \in Q_0} x_{u_b}^{d_{\mathrm{in}}^Q(b)}$. -/
theorem targetGenFunOn_of_mem_transversals (hQ : QuiverNonterminal Q₀)
    {U : Finset (RepVertex V)} (hU : U ∈ transversals V) :
    targetGenFunOn V U =
      ∏ b : Q₀, MvPolynomial.X (⟨b, transversalElem hU b⟩ : RepVertex V) ^ quiverInDeg Q₀ b := by
  rw [targetGenFunOn_def, edgeGenFunOn_of_mem_transversals hQ hU,
    targetSpec_setWeight_repGraphs, vecPow_e1Vec_transversal hU]

/-- General target-variable recurrence for $P_U(\mathbf{x})$. -/
theorem targetGenFunOn_rec_eq (hQ : QuiverNonterminal Q₀) (U : Finset (RepVertex V)) :
    targetGenFunOn V U =
      (if U ∈ transversals V then
          vecPow (e1Vec U)
            (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (#(fiber U a) : ℤ)) b).toNat)
        else 0) +
        ∑ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : Q₀, 1 ≤ #(fiber T a)),
          (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * targetGenFunOn V T *
            vecPow (e1Vec T)
              (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ
                fun a ↦ (#(fiber U a) : ℤ) - (#(fiber T a) : ℤ)) b).toNat) := by
  rw [targetGenFunOn_def, edgeGenFunOn_rec_eq hQ U, map_add, map_sum]
  congr 1
  · split_ifs
    · exact targetSpec_setWeight_repGraphs U
    · exact map_zero _
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTU : T ⊆ U := (Finset.mem_ssubsets.1 (Finset.mem_filter.1 hT).1).subset
    rw [map_mul, map_mul, map_pow, map_neg, map_one, targetGenFunOn_def]
    congr 1
    rw [← setWeight_repGraphsTo Finset.sdiff_subset hTU,
      targetSpec_setWeight_repGraphsTo Finset.sdiff_subset hTU, vecPow_e1Vec_sdiff hTU]

/-- Equation `\eqref{eq:target_recurrence}`: target-variable recurrence for $P_U(\mathbf{x})$
when $U$ is not a transversal. -/
theorem targetGenFunOn_rec (hQ : QuiverNonterminal Q₀) {U : Finset (RepVertex V)}
    (hU : U ∉ transversals V) :
    targetGenFunOn V U =
      ∑ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : Q₀, 1 ≤ #(fiber T a)),
        (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * targetGenFunOn V T *
          vecPow (e1Vec T)
            (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ
              fun a ↦ (#(fiber U a) : ℤ) - (#(fiber T a) : ℤ)) b).toNat) := by
  rw [targetGenFunOn_rec_eq hQ]; simp [hU]

end TargetRecursion

end TargetGenFun

end Papers.arxiv_2606_16956
