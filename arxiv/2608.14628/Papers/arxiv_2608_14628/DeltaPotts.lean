module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Polymatroid.Hypergraphical
public import Papers.arxiv_2608_14628.PolymatroidRank
public import Papers.arxiv_2608_14628.RelatedPolynomials

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Delta Potts Interaction Family

Formalization of Section 5.3 of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`).

## Source correspondence (`mainaxv.tex`)
- `\label{sec:potts}` (Properties): `deltaPotts_isGroupCoset`, `deltaPotts_isGloballySatisfiable`,
  `deltaPottsDecomp`, `deltaPotts_isFuncRepr`, `deltaPotts_isContractionClosed`,
  `deltaPotts_properties`.
- `\label{prop:delta_potts_rank}`: `deltaPotts_countingFunc_eq_pow_edgeCompCount`,
  `deltaPotts_rankFunc_eq_hypergraphicalPolymatroid`, `deltaPotts_toPolymatroid_eq_hypergraphical`.
- `\label{rem:delta_potts_poincare}`: `deltaPotts_rankGenFunc_eq_poincarePoly`,
  `deltaPotts_partitionFunction_eq_poincarePoly`, `deltaPotts_isProperColoring_iff`,
  `deltaPotts_evalRankPoly_neg_one_eq_weakColorings`,
  `deltaPotts_weakColorings_eq_poincarePoly_zero`.
- `\label{prop:potts_contraction}`: `pottsProj`, `deltaPotts_contractEdgeVerts_eq`,
  `deltaPotts_projHypergraph`, `deltaPotts_projHypergraph_model_phi_eq`,
  `deltaPotts_projHypergraph_partitionFunction_eq`,
  `deltaPotts_contraction_unamended_counterexample`.
- `\label{rem:potts_contraction_bem}`: `hypergraphTuttePoly`, `hypergraphTuttePoly_eq_rankGenFunc`.

## Formalization notes
In `\label{prop:potts_contraction}`, the unamended edge formula `E' = {π(f) | f ∈ E \ {e}}` yields
a singleton blister `{v}` whenever `f ⊆ e` is nonempty, whereas the induced contraction replaces
constant restricted interactions by `∅`. We prove `deltaPotts_contraction_unamended_counterexample`,
the sharp repair `deltaPotts_contractEdgeVerts_eq`, and model-level equivalences
`deltaPotts_projHypergraph_model_phi_eq` and `deltaPotts_projHypergraph_partitionFunction_eq`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Algebraic and Contraction-Closure Properties of the Delta Potts Family -/

section Properties

private lemma ite_one_zero_eq_one_iff (p : Prop) [Decidable p] :
    ((if p then (1 : ℂ) else 0) = 1) ↔ p := by split_ifs with h <;> simp [h]

private lemma one_lt_natCard_zmod {q : ℕ} [NeZero q] (hq : 1 < q) : 1 < Nat.card (ZMod q) := by
  rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq

/-- The Delta Potts interaction family is group–coset: each solution set is the diagonal
additive subgroup of `(ZMod q)^k`. -/
theorem deltaPotts_isGroupCoset (q : ℕ) : (deltaPottsFamily q).IsGroupCoset := by
  refine InteractionFamily.isGroupCoset_of_addSubgroup fun k ↦ ⟨{
    carrier := {s : Fin k → ZMod q | ∀ i j : Fin k, s i = s j}
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun hs ht i j ↦ by simp only [Pi.add_apply, hs i j, ht i j]
    neg_mem' := fun hs i j ↦ by simp only [Pi.neg_apply, hs i j]
  }, ?_⟩
  ext s; simp only [InteractionFamily.mem_solutionSet, deltaPottsFamily_phi]
  exact ite_one_zero_eq_one_iff _

/-- The Delta Potts interaction family is globally satisfiable, witnessed by the all-zero state. -/
theorem deltaPotts_isGloballySatisfiable (q : ℕ) : (deltaPottsFamily q).IsGloballySatisfiable :=
  (InteractionFamily.isGloballySatisfiable_iff _).mpr ⟨0, fun k ↦ by simp [deltaPottsFamily_phi]⟩

/-- Explicit functional decomposition of `deltaPottsFamily q` at arity `k`: empty for `k = 0`, and
independent singleton `{Fin.last n}` with constant dependency map for `k = n + 1`. -/
def deltaPottsDecomp (q : ℕ) : (k : ℕ) → FuncDecomp (deltaPottsFamily q) k
  | 0 =>
    { indep := ∅, dep := ∅, disjoint := Finset.disjoint_empty_left ∅
      union_univ := by ext i; exact Fin.elim0 i
      sigma := fun _ j ↦ Fin.elim0 j.1
      mem_iff := fun s ↦ by
        rw [deltaPottsFamily_phi, ite_one_zero_eq_one_iff]
        exact ⟨fun _ j ↦ Fin.elim0 j.1, fun _ i ↦ Fin.elim0 i⟩ }
  | n + 1 =>
    { indep := {Fin.last n}, dep := Finset.univ.erase (Fin.last n), disjoint := by simp
      union_univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, and_true, iff_true]; exact eq_or_ne i (Fin.last n)
      sigma := fun sI _ ↦ sI ⟨Fin.last n, Finset.mem_singleton_self _⟩
      mem_iff := fun s ↦ by
        rw [deltaPottsFamily_phi, ite_one_zero_eq_one_iff]
        refine ⟨fun h j ↦ h j.1 (Fin.last n), fun h i j ↦ ?_⟩
        have hlast : ∀ x : Fin (n + 1), s x = s (Fin.last n) := fun x ↦
          (eq_or_ne x (Fin.last n)).elim (fun hx ↦ hx ▸ rfl) fun hne ↦
            h ⟨x, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩⟩
        exact (hlast i).trans (hlast j).symm }

/-- Independent set of `deltaPottsDecomp q 0`. -/
@[simp] lemma deltaPottsDecomp_zero_indep (q : ℕ) : (deltaPottsDecomp q 0).indep = ∅ := by rfl

/-- Dependent set of `deltaPottsDecomp q 0`. -/
@[simp] lemma deltaPottsDecomp_zero_dep (q : ℕ) : (deltaPottsDecomp q 0).dep = ∅ := by rfl

/-- Independent set of `deltaPottsDecomp q (n + 1)`. -/
@[simp] lemma deltaPottsDecomp_succ_indep (q n : ℕ) :
    (deltaPottsDecomp q (n + 1)).indep = {Fin.last n} := by rfl

/-- Dependent set of `deltaPottsDecomp q (n + 1)`. -/
@[simp] lemma deltaPottsDecomp_succ_dep (q n : ℕ) :
    (deltaPottsDecomp q (n + 1)).dep = Finset.univ.erase (Fin.last n) := by rfl

/-- Dependency map of `deltaPottsDecomp q (n + 1)` copies the spin at `Fin.last n`. -/
@[simp] lemma deltaPottsDecomp_succ_sigma (q n : ℕ)
    (sI : (deltaPottsDecomp q (n + 1)).indep → ZMod q) (j : (deltaPottsDecomp q (n + 1)).dep) :
    (deltaPottsDecomp q (n + 1)).sigma sI j =
      sI ⟨Fin.last n, (deltaPottsDecomp_succ_indep q n).symm ▸ Finset.mem_singleton_self _⟩ := by
  rfl

/-- The Delta Potts interaction family is functionally representable. -/
theorem deltaPotts_isFuncRepr (q : ℕ) : (deltaPottsFamily q).IsFuncRepr :=
  (InteractionFamily.isFuncRepr_iff _).mpr
    ⟨deltaPotts_isLoopblind q, deltaPottsFamily_isBoolean q, fun k ↦ ⟨deltaPottsDecomp q k⟩⟩

private lemma deltaPotts_evalMultiset_eq_of_mem_iff (q : ℕ) {m₁ m₂ : Multiset (ZMod q)}
    (h : ∀ x : ZMod q, x ∈ m₁ ↔ x ∈ m₂) :
    (deltaPottsFamily q).evalMultiset m₁ = (deltaPottsFamily q).evalMultiset m₂ := by
  simp only [deltaPottsFamily_evalMultiset]; congr 1
  exact propext ⟨fun h₁ x hx y hy ↦ h₁ x ((h x).mpr hx) y ((h y).mpr hy),
    fun h₂ x hx y hy ↦ h₂ x ((h x).mp hx) y ((h y).mp hy)⟩

/-- Contraction-closure of `deltaPottsFamily q` at `deltaPottsDecomp`. -/
theorem deltaPotts_isContractionClosedAt (q k : ℕ) :
    (deltaPottsFamily q).IsContractionClosedAt (deltaPottsDecomp q k) := by
  refine InteractionFamily.isContractionClosedAt_of_exists _ _ fun k' hk A _ ↦ ?_
  have hproj : ∃ proj : Fin k' → {j : Fin k' // j ∉ (deltaPottsDecomp q k).depCast hk},
      ∀ (s : {j : Fin k' // j ∉ (deltaPottsDecomp q k).depCast hk} → ZMod q) (j : Fin k'),
        (deltaPottsDecomp q k).extendSigma hk s j = s (proj j) := by
    cases k with
    | zero =>
      have hdep : ∀ j : Fin k', j ∉ (deltaPottsDecomp q 0).depCast hk := fun j hj ↦ by
        obtain ⟨i, hi, _⟩ := ((deltaPottsDecomp q 0).mem_depCast hk j).mp hj
        exact Finset.notMem_empty i hi
      exact ⟨fun j ↦ ⟨j, hdep j⟩, fun s j ↦ (deltaPottsDecomp q 0).extendSigma_of_notMem hk s _⟩
    | succ n =>
      let d := deltaPottsDecomp q (n + 1); let piv : Fin k' := Fin.castLE hk (Fin.last n)
      have hpiv : piv ∉ d.depCast hk := d.castLE_indep_notMem_depCast hk (by simp [d])
      refine ⟨fun j ↦ if hj : j ∈ d.depCast hk then ⟨piv, hpiv⟩ else ⟨j, hj⟩, fun s j ↦ ?_⟩
      by_cases hj : j ∈ d.depCast hk
      · rw [d.extendSigma_def, dite_eq_left hj]
        simp only [dite_eq_left hj, d, deltaPottsDecomp_succ_sigma, piv]
      · rw [d.extendSigma_of_notMem hk s hj]; simp only [dite_eq_right hj]
  obtain ⟨proj, hext⟩ := hproj
  refine ⟨A.image proj, fun s ↦ deltaPotts_evalMultiset_eq_of_mem_iff q fun x ↦ ?_⟩
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨proj a, ⟨a, ha, rfl⟩, (hext s a).symm.trans h⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, (hext s a).trans h⟩⟩

/-- For `1 < q`, the Delta Potts interaction family is contraction-closed. -/
theorem deltaPotts_isContractionClosed (q : ℕ) (hq : 1 < q) :
    (deltaPottsFamily q).IsContractionClosed := by
  have : NeZero q := ⟨by omega⟩
  exact InteractionFamily.contractionClosed_of_decomp (one_lt_natCard_zmod hq)
    (deltaPotts_isFuncRepr q) fun k ↦ ⟨deltaPottsDecomp q k, deltaPotts_isContractionClosedAt q k⟩

/-- Bundled algebraic and contraction-closure properties of `deltaPottsFamily q` for `1 < q`. -/
theorem deltaPotts_properties (q : ℕ) (hq : 1 < q) :
    (deltaPottsFamily q).IsGroupCoset ∧ (deltaPottsFamily q).IsGloballySatisfiable ∧
      (deltaPottsFamily q).IsFuncRepr ∧ (deltaPottsFamily q).IsContractionClosed :=
  ⟨deltaPotts_isGroupCoset q, deltaPotts_isGloballySatisfiable q,
    deltaPotts_isFuncRepr q, deltaPotts_isContractionClosed q hq⟩

end Properties

/-! ### 2. Hypergraphical Polymatroid Identification -/

section PolymatroidId

variable {V E : Type*}

/-- Local interaction satisfaction criterion for the loopless Delta Potts model on a
`MultiHypergraph`: an edge `e ∈ H.edges` has `φ^e(s) = 1` iff `s` is constant on `H.inc e`. -/
lemma deltaPotts_inducedLooplessModel_phi_eq_one_iff [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) {e : E} (he : e ∈ H.edges)
    (s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod q) :
    ((deltaPottsFamily q).inducedLooplessModel H).phi e s = 1 ↔
      ∀ u : (MultisetHypergraph.ofMultiHypergraph H).verts, u.1 ∈ H.inc e →
        ∀ v : (MultisetHypergraph.ofMultiHypergraph H).verts, v.1 ∈ H.inc e → s u = s v := by
  have he' : e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges := he
  change ((deltaPottsFamily q).inducedModel (MultisetHypergraph.ofMultiHypergraph H)).phi e s = 1
    ↔ _
  rw [InteractionFamily.inducedModel_phi_of_mem _ _ he', MultisetHypergraph.restrictState_def,
    deltaPottsFamily_evalMultiset, ite_one_zero_eq_one_iff]
  simp only [Multiset.mem_pmap, MultisetHypergraph.ofMultiHypergraph_inc, Finset.mem_val]
  exact ⟨fun h u hu v hv ↦ h (s u) ⟨u.1, hu, rfl⟩ (s v) ⟨v.1, hv, rfl⟩,
    fun h _ ⟨u, hu, hux⟩ _ ⟨v, hv, hvy⟩ ↦ hux ▸ hvy ▸
      h ⟨u, H.inc_subset_verts he hu⟩ hu ⟨v, H.inc_subset_verts he hv⟩ hv⟩

private lemma deltaPotts_const_on_edges_iff_vertReachable [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) (A : Finset E)
    (s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod q) :
    (∀ e ∈ A, e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges →
        ((deltaPottsFamily q).inducedLooplessModel H).phi e s = 1) ↔
      ∀ u v : (MultisetHypergraph.ofMultiHypergraph H).verts,
        (H.edgeSub (A : Set E)).VertReachable u.1 v.1 → s u = s v := by
  refine ⟨fun hs u v huv ↦ ?_, fun hr e heA heH ↦ ?_⟩
  · obtain ⟨_, _, hrt⟩ := (Hypergraph.vertReachable_def _ _ _).mp huv
    have hrec : ∀ {x y : V}, Relation.ReflTransGen (H.edgeSub (A : Set E)).Adj x y →
        ∀ (hx : x ∈ H.verts) (hy : y ∈ H.verts), s ⟨x, hx⟩ = s ⟨y, hy⟩ := fun h ↦ by
      induction h with
      | refl => intro _ _; rfl
      | @tail b c _ hbc ih =>
        intro hx hc; obtain ⟨S, hS, hbe, hce⟩ := hbc; rw [H.edgeSub_edgeSet] at hS
        obtain ⟨e, ⟨heA, heH⟩, rfl⟩ := hS
        exact (ih hx (H.inc_subset_verts heH hbe)).trans
          (((deltaPotts_inducedLooplessModel_phi_eq_one_iff H q heH s).mp (hs e heA heH))
            ⟨b, H.inc_subset_verts heH hbe⟩ hbe ⟨c, hc⟩ hce)
    exact hrec hrt u.2 v.2
  · rw [deltaPotts_inducedLooplessModel_phi_eq_one_iff H q heH]
    exact fun u hu v hv ↦ hr u v (Hypergraph.VertReachable.of_mem_edgeSet (e := (H.inc e : Set V))
      (by rw [H.edgeSub_edgeSet]; exact ⟨e, ⟨heA, heH⟩, rfl⟩) hu hv)

/-- For any finite `MultiHypergraph` `H` and edge subset `A`, the Delta Potts counting function
equals `q ^ κ(H_A)`. -/
theorem deltaPotts_countingFunc_eq_pow_edgeCompCount [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) [NeZero q] (A : Finset E) :
    ((deltaPottsFamily q).inducedLooplessModel H).countingFunc A =
      q ^ H.edgeCompCount (A : Set E) := by
  let HA := H.edgeSub (A : Set E); let M := (deltaPottsFamily q).inducedLooplessModel H
  have hV : HA.vertexSet = (H.verts : Set V) := H.edgeSub_vertexSet (A : Set E)
  have : Finite HA.components := (HA.finite_components (hV.symm ▸ H.verts.finite_toSet)).to_subtype
  rw [HypergraphicalModel.countingFunc_def]
  have heq :
      {s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod q //
          ∀ e ∈ A, e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges → M.phi e s = 1} ≃
        (HA.components → ZMod q) :=
    { toFun := fun ⟨s, _⟩ C ↦
        let hne := HA.nonempty_of_mem_components C.2
        s ⟨hne.some, Finset.mem_coe.mp
          (hV ▸ HA.subset_vertexSet_of_mem_components C.2 hne.some_mem)⟩
      invFun := fun f ↦
        ⟨fun u ↦ f ⟨HA.componentOf u.1, HA.componentOf_mem_components (hV ▸ u.2)⟩,
          (deltaPotts_const_on_edges_iff_vertReachable H q A _).mpr fun u v huv ↦ by
            congr 1; exact Subtype.ext ((HA.componentOf_eq_componentOf_iff (hV ▸ u.2)).mpr huv)⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; funext u; dsimp only
        have hcm := HA.componentOf_mem_components (by rw [hV]; exact u.2)
        have hne := HA.nonempty_of_mem_components hcm
        have hmem : hne.some ∈ (MultisetHypergraph.ofMultiHypergraph H).verts :=
          Finset.mem_coe.mp (hV ▸ HA.subset_vertexSet_of_mem_components hcm hne.some_mem)
        exact ((deltaPotts_const_on_edges_iff_vertReachable H q A s).mp hs
          u ⟨hne.some, hmem⟩ (HA.mem_componentOf_iff.mp hne.some_mem)).symm
      right_inv := fun f ↦ funext fun C ↦ by
        dsimp only; congr 1
        exact Subtype.ext (HA.componentOf_eq_of_mem_components C.2
          (HA.nonempty_of_mem_components C.2).some_mem) }
  rw [Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card,
    Nat.card_coe_set_eq, ← Hypergraph.componentCount_def, ← MultiHypergraph.edgeCompCount_def]

/-- For `1 < q`, the Delta Potts rank function on `H` coincides with the rank function of the
hypergraphical polymatroid `H.toPolymatroid`. -/
theorem deltaPotts_rankFunc_eq_hypergraphicalPolymatroid [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) (hq : 1 < q) (A : Finset E) :
    ((deltaPottsFamily q).inducedLooplessModel H).rankFunc A =
      ((H.toPolymatroid.rk (A : Set E) : ℝ) : WithTop ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hcnt := deltaPotts_countingFunc_eq_pow_edgeCompCount H q A
  conv_rhs at hcnt => rw [← ZMod.card q, ← Nat.card_eq_fintype_card]
  rw [HypergraphicalModel.rankFunc_eq_of_countingFunc_eq_pow _ (one_lt_natCard_zmod hq) hcnt,
    MultisetHypergraph.ofMultiHypergraph_verts, H.toPolymatroid_rk,
    Nat.cast_sub (H.edgeCompCount_le_card_verts (A : Set E))]

/-- For `1 < q`, the polymatroid associated to `deltaPottsFamily q` on `H` equals the
hypergraphical polymatroid `H.toPolymatroid`. -/
theorem deltaPotts_toPolymatroid_eq_hypergraphical [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) [NeZero q] (hq : 1 < q) :
    (deltaPottsFamily q).toPolymatroid (by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq)
        (deltaPotts_isContractionClosed q hq) (deltaPotts_isGroupCoset q)
        (MultisetHypergraph.ofMultiHypergraph_isLoopless H) =
      H.toPolymatroid := by
  refine Polymatroid.ext (by rw [InteractionFamily.toPolymatroid_ground,
    MultisetHypergraph.ofMultiHypergraph_edges, H.toPolymatroid_ground]) fun X hX ↦ ?_
  rw [InteractionFamily.toPolymatroid_ground, MultisetHypergraph.ofMultiHypergraph_edges] at hX
  let A : Finset E := (H.edges.finite_toSet.subset hX).toFinset
  have hA : (A : Set E) = X := by ext e; simp [A]
  rw [← hA, InteractionFamily.toPolymatroid_rk_coe]
  have hle := H.edgeCompCount_le_card_verts (A : Set E)
  refine HypergraphicalModel.natRank_eq_of_countingFunc_eq_pow _ (one_lt_natCard_zmod hq)
    (by rw [H.toPolymatroid_rk]; exact Nat.sub_le _ _) ?_
  rw [MultisetHypergraph.ofMultiHypergraph_verts, H.toPolymatroid_rk, Nat.sub_sub_self hle,
    Nat.card_eq_fintype_card, ZMod.card]
  exact deltaPotts_countingFunc_eq_pow_edgeCompCount H q A

end PolymatroidId

/-! ### 3. Poincaré Polynomial and Weak Colorings -/

section PoincareAndColorings

variable {V E : Type*}

/-- Specialization of the Delta Potts rank generating function at uniform edge weight `eta - 1`
to the Poincaré polynomial of the hypergraphical polymatroid. -/
theorem deltaPotts_rankGenFunc_eq_poincarePoly [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) (hq : 1 < q) (eta : ℂ) :
    rankGenFunc (q : ℂ) (fun _ ↦ eta - 1) H.edges
        ((deltaPottsFamily q).inducedLooplessModel H).rankFunc =
      (q : ℂ) ^ (-(H.toPolymatroid.r : ℂ)) * poincarePoly H.toPolymatroid (q : ℂ) eta := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hfin : H.toPolymatroid.finite_ground.toFinset = H.edges := by ext e; simp
  rw [rankGenFunc_congr (fun _ _ ↦ rfl)
      (fun A _ ↦ deltaPotts_rankFunc_eq_hypergraphicalPolymatroid H q hq A), ← hfin]
  exact rankGenFunc_eq_poincarePoly H.toPolymatroid (q : ℂ) eta hq0

/-- Evaluation of `evalRankPoly` for the Delta Potts model at uniform edge weight `eta - 1`. -/
theorem deltaPotts_evalRankPoly_eq_poincarePoly [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) (hq : 1 < q) (eta : ℂ) :
    ((deltaPottsFamily q).inducedLooplessModel H).evalRankPoly (fun _ ↦ eta - 1) =
      (q : ℂ) ^ H.edgeCompCount (H.edges : Set E) * poincarePoly H.toPolymatroid (q : ℂ) eta := by
  have : NeZero q := ⟨by omega⟩
  have hE : H.toPolymatroid.E = ((MultisetHypergraph.ofMultiHypergraph H).edges : Set E) := by
    rw [H.toPolymatroid_ground, MultisetHypergraph.ofMultiHypergraph_edges]
  rw [evalRankPoly_eq_poincarePoly_of_polymatroid_nat _ (one_lt_natCard_zmod hq) H.toPolymatroid hE
      (fun A _ ↦ deltaPotts_rankFunc_eq_hypergraphicalPolymatroid H q hq A) eta,
    Nat.card_eq_fintype_card, ZMod.card, MultisetHypergraph.ofMultiHypergraph_verts,
    H.toPolymatroid_r, Nat.sub_sub_self (H.edgeCompCount_le_card_verts (H.edges : Set E))]

/-- Partition function of the Delta Potts model when `exp (g e) = eta` on every edge `e ∈ H.edges`,
expressed via the Poincaré polynomial of `H.toPolymatroid`. -/
theorem deltaPotts_partitionFunction_eq_poincarePoly [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) (hq : 1 < q) (eta : ℂ) (g : E → ℂ)
    (hg : ∀ e ∈ H.edges, Complex.exp (g e) = eta) :
    ((deltaPottsFamily q).inducedLooplessModel H).partitionFunction g =
      (q : ℂ) ^ H.edgeCompCount (H.edges : Set E) * poincarePoly H.toPolymatroid (q : ℂ) eta := by
  have : NeZero q := ⟨by omega⟩
  have hbool : ((deltaPottsFamily q).inducedLooplessModel H).IsBoolean :=
    (deltaPottsFamily_isBoolean q).inducedModel (MultisetHypergraph.ofMultiHypergraph H)
  rw [HypergraphicalModel.partitionFunction_eq_evalRankPoly _ hbool g,
    HypergraphicalModel.evalRankPoly_congr _ (v₂ := fun _ ↦ eta - 1) fun e he ↦ by rw [hg e he]]
  exact deltaPotts_evalRankPoly_eq_poincarePoly H q hq eta

/-- A `ZMod q`-coloring of `H.verts` extends to a proper (weak) coloring of `H.toHypergraph` iff
no edge of `H` is monochromatic. -/
theorem deltaPotts_isProperColoring_iff [DecidableEq V]
    (H : MultiHypergraph V E) (q : ℕ) (c : H.verts → ZMod q) :
    H.toHypergraph.IsProperColoring (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else 0) ↔
      ∀ e ∈ H.edges,
        ¬ ∀ u : H.verts, u.1 ∈ H.inc e → ∀ v : H.verts, v.1 ∈ H.inc e → c u = c v := by
  rw [Hypergraph.isProperColoring_def, H.toHypergraph_edgeSet]
  simp only [Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h e he hmono ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, hne⟩ := h e he
    have huV := H.inc_subset_verts he hu; have hvV := H.inc_subset_verts he hv
    simp only [dite_eq_left huV, dite_eq_left hvV] at hne
    exact hne (hmono ⟨u, huV⟩ hu ⟨v, hvV⟩ hv)
  · have hnot := h e he; push Not at hnot
    obtain ⟨u, hu, v, hv, hne⟩ := hnot
    exact ⟨u.1, hu, v.1, hv, by simp only [dite_eq_left u.2, dite_eq_left v.2]; exact hne⟩

/-- Evaluating `evalRankPoly` at `-1` for the Delta Potts model counts the weak (proper)
`q`-colorings of `H.toHypergraph`. -/
theorem deltaPotts_evalRankPoly_neg_one_eq_weakColorings [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) [NeZero q] :
    ((deltaPottsFamily q).inducedLooplessModel H).evalRankPoly (fun _ ↦ -1) =
      (Nat.card {c : H.verts → ZMod q //
        H.toHypergraph.IsProperColoring
          (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else 0)} : ℂ) := by
  let M := (deltaPottsFamily q).inducedLooplessModel H
  have hM : M.IsBoolean :=
    (deltaPottsFamily_isBoolean q).inducedModel (MultisetHypergraph.ofMultiHypergraph H)
  rw [HypergraphicalModel.evalRankPoly_neg_one M hM]
  congr 1; refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun c ↦ ?_)
  rw [deltaPotts_isProperColoring_iff]
  refine forall₂_congr fun e he ↦ ?_
  have hzero : M.phi e c = 0 ↔ M.phi e c ≠ 1 := by
    rcases (HypergraphicalModel.isBoolean_iff M).mp hM e he c with h | h <;> simp [h]
  rw [hzero, not_iff_not]; exact deltaPotts_inducedLooplessModel_phi_eq_one_iff H q he c

/-- Evaluating `evalRankPoly` at `-1` for the Delta Potts model equals
`q ^ κ(H) * τ(q, 0; H.toPolymatroid)`. -/
theorem deltaPotts_evalRankPoly_neg_one_eq_poincarePoly_zero [DecidableEq E]
    (H : MultiHypergraph V E) (q : ℕ) (hq : 1 < q) :
    ((deltaPottsFamily q).inducedLooplessModel H).evalRankPoly (fun _ ↦ -1) =
      (q : ℂ) ^ H.edgeCompCount (H.edges : Set E) * poincarePoly H.toPolymatroid (q : ℂ) 0 := by
  simpa only [zero_sub] using deltaPotts_evalRankPoly_eq_poincarePoly H q hq 0

/-- For `1 < q`, the number of weak `q`-colorings of `H.toHypergraph` equals
`q ^ κ(H) * τ(q, 0; H.toPolymatroid)`. -/
theorem deltaPotts_weakColorings_eq_poincarePoly_zero [DecidableEq V]
    (H : MultiHypergraph V E) (q : ℕ) (hq : 1 < q) :
    (Nat.card {c : H.verts → ZMod q //
        H.toHypergraph.IsProperColoring
          (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else 0)} : ℂ) =
      (q : ℂ) ^ H.edgeCompCount (H.edges : Set E) * poincarePoly H.toPolymatroid (q : ℂ) 0 := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [← deltaPotts_evalRankPoly_neg_one_eq_weakColorings H q,
    deltaPotts_evalRankPoly_neg_one_eq_poincarePoly_zero H q hq]

end PoincareAndColorings

/-! ### 4. Induced Hypergraph Contraction for Delta Potts -/

section Contraction

variable {V E : Type*}

section PottsProj

variable [DecidableEq V]

/-- Vertex projection map identifying every vertex of `D` with the pivot vertex `v`. -/
def pottsProj (D : Finset V) (v u : V) : V := if u ∈ D then v else u

/-- Definitional unfolding of `pottsProj`. -/
lemma pottsProj_def (D : Finset V) (v : V) :
    pottsProj D v = fun u ↦ if u ∈ D then v else u := by rfl

/-- Pointwise evaluation of `pottsProj`. -/
@[simp] lemma pottsProj_apply (D : Finset V) (v u : V) :
    pottsProj D v u = if u ∈ D then v else u := by rfl

/-- On vertices in `D`, `pottsProj D v` evaluates to `v`. -/
lemma pottsProj_of_mem {D : Finset V} {v u : V} (hu : u ∈ D) : pottsProj D v u = v :=
  ite_eq_left_iff.mpr fun h ↦ (h hu).elim

/-- On vertices outside `D`, `pottsProj D v` is the identity. -/
lemma pottsProj_of_notMem {D : Finset V} {v u : V} (hu : u ∉ D) : pottsProj D v u = u :=
  ite_eq_right_iff.mpr fun h ↦ (hu h).elim

private lemma deltaPotts_pottsProj_mem_sdiff {H : MultisetHypergraph V E} {e : E} {v : V}
    (hv : v ∈ H.verts) {u : V} (hu : u ∈ H.verts) :
    pottsProj ((H.edgeVerts e).erase v) v u ∈ H.verts \ (H.edgeVerts e).erase v := by
  rw [Finset.mem_sdiff]
  by_cases h : u ∈ (H.edgeVerts e).erase v
  · rw [pottsProj_of_mem h]; exact ⟨hv, Finset.notMem_erase v _⟩
  · rw [pottsProj_of_notMem h]; exact ⟨hu, h⟩

private lemma deltaPotts_proj_subset_sdiff {H : MultisetHypergraph V E} {e f : E}
    (hf : f ∈ H.edges) {v : V} (hv : v ∈ H.verts) :
    (H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v) ⊆
      H.verts \ (H.edgeVerts e).erase v := fun _ hw ↦ by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  exact deltaPotts_pottsProj_mem_sdiff hv (H.inc_subset_verts hf ((H.mem_edgeVerts f u).mp hu))

private lemma deltaPotts_extendVerts_eq_pottsProj {q : ℕ} {H : MultisetHypergraph V E}
    {e : E} (he : e ∈ H.edges) {v : V} (hv : v ∈ H.edgeVerts e)
    (d : FuncDecomp (deltaPottsFamily q) (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (hI : d.indepVerts enum = {v}) (hD : d.depVerts enum = (H.edgeVerts e).erase v)
    (s' : (H.verts \ d.depVerts enum : Finset V) → ZMod q) (u : H.verts) :
    d.extendVerts he enum s' u = s' ⟨pottsProj ((H.edgeVerts e).erase v) v u.1, hD.symm ▸
      deltaPotts_pottsProj_mem_sdiff (H.inc_subset_verts he ((H.mem_edgeVerts e v).mp hv)) u.2⟩
        := by
  by_cases hu : u.1 ∈ d.depVerts enum
  · rw [d.extendVerts_of_mem he enum s' hu, d.sigmaVerts_def]
    let a : ZMod q := s' ⟨v, d.indepVerts_subset_sdiff_depVerts he enum
      (hI.symm ▸ Finset.mem_singleton_self v)⟩
    have hmem := (d.mem_iff (fun _ ↦ a)).mp (by simp [deltaPottsFamily_phi])
    have hfun : (fun i : d.indep ↦ s' ⟨(enum i.1).1, d.indepVerts_subset_sdiff_depVerts he enum
        ((d.mem_indepVerts enum _).mpr ⟨i.1, i.2, rfl⟩)⟩) = fun _ ↦ a := funext fun i ↦ by
      have hm := (d.mem_indepVerts enum _).mpr ⟨i.1, i.2, rfl⟩
      rw [hI, Finset.mem_singleton] at hm; congr 1; exact Subtype.ext hm
    rw [hfun, ← hmem ⟨enum.symm ⟨u.1, d.depVerts_subset_edgeVerts enum hu⟩,
      d.enum_symm_mem_dep enum hu⟩]
    dsimp only [a]; congr 1; exact Subtype.ext (pottsProj_of_mem (hD ▸ hu)).symm
  · rw [d.extendVerts_of_notMem he enum s' hu]
    congr 1; exact Subtype.ext (pottsProj_of_notMem (hD ▸ hu)).symm

variable [DecidableEq E]

private lemma deltaPotts_restrictedPhi_eq_proj {q : ℕ} {H : MultisetHypergraph V E}
    {e : E} (he : e ∈ H.edges) {v : V} (hv : v ∈ H.edgeVerts e)
    (d : FuncDecomp (deltaPottsFamily q) (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (hI : d.indepVerts enum = {v}) (hD : d.depVerts enum = (H.edgeVerts e).erase v)
    {f : E} (hf : f ∈ H.edges)
    (hP : (H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v) ⊆
      H.verts \ d.depVerts enum) (s' : (H.verts \ d.depVerts enum : Finset V) → ZMod q) :
    d.restrictedPhi he enum f s' = (deltaPottsFamily q).evalMultiset
      (((H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v)).val.pmap
        (fun w hw ↦ s' ⟨w, hw⟩) hP) := by
  rw [d.restrictedPhi_apply, InteractionFamily.inducedModel_phi_of_mem _ _ hf,
    MultisetHypergraph.restrictState_def]
  refine deltaPotts_evalMultiset_eq_of_mem_iff q fun x ↦ ?_
  simp only [Multiset.mem_pmap, Finset.mem_val, Finset.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨pottsProj ((H.edgeVerts e).erase v) v u,
      ⟨u, (H.mem_edgeVerts f u).mpr hu, rfl⟩,
      (deltaPotts_extendVerts_eq_pottsProj he hv d enum hI hD s'
        ⟨u, H.inc_subset_verts hf hu⟩).symm.trans h⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, (H.mem_edgeVerts f u).mp hu,
      (deltaPotts_extendVerts_eq_pottsProj he hv d enum hI hD s'
        ⟨u, H.inc_subset_verts hf ((H.mem_edgeVerts f u).mp hu)⟩).trans h⟩⟩

/-- Sharp characterization of contracted edge vertex sets for the Delta Potts family: each edge
`f ∈ H.edges.erase e` projects under `pottsProj`, collapsing to `∅` whenever the projected edge
has cardinality at most `1`. -/
theorem deltaPotts_contractEdgeVerts_eq {q : ℕ} (hq : 1 < q) {H : MultisetHypergraph V E}
    (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) {v : V} (hv : v ∈ H.edgeVerts e)
    (d : FuncDecomp (deltaPottsFamily q) (H.inc e).card)
    (hcc : (deltaPottsFamily q).IsContractionClosedAt d)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (hI : d.indepVerts enum = {v}) (hD : d.depVerts enum = (H.edgeVerts e).erase v)
    {f : E} (hf : f ∈ H.edges.erase e) :
    d.contractEdgeVerts hcc hH he enum f =
      if #((H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v)) ≤ 1 then ∅
      else (H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v) := by
  have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
  have hvV : v ∈ H.verts := H.inc_subset_verts he ((H.mem_edgeVerts e v).mp hv)
  let P := (H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v)
  have hP : P ⊆ H.verts \ d.depVerts enum := hD.symm ▸ deltaPotts_proj_subset_sdiff hfH hvV
  have hrep := deltaPotts_restrictedPhi_eq_proj he hv d enum hI hD hfH hP
  by_cases hcard : #P ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcard).elim]
    refine d.contractEdgeVerts_of_const hcc hH he enum f ⟨1, fun s' ↦ ?_⟩
    rw [hrep s', deltaPottsFamily_evalMultiset, ite_one_zero_eq_one_iff]
    simp only [Multiset.mem_pmap, Finset.mem_val]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    cases Finset.card_le_one.mp hcard w₁ hw₁ w₂ hw₂; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hcard h).elim]
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hcard)
    have hnc : ¬ ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → ZMod q,
        d.restrictedPhi he enum f s' = c := by
      rintro ⟨c, hc⟩
      have h0 : d.restrictedPhi he enum f (fun _ ↦ 0) = 1 := by
        rw [hrep, deltaPottsFamily_evalMultiset, ite_one_zero_eq_one_iff]
        simp only [Multiset.mem_pmap]; rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl
      have h01 : (0 : ZMod q) ≠ 1 := by
        have : Fact (1 < q) := ⟨hq⟩
        intro heq; have hval := congrArg ZMod.val heq
        rw [ZMod.val_zero, ZMod.val_one] at hval; exact zero_ne_one hval
      let s₁ : (H.verts \ d.depVerts enum : Finset V) → ZMod q := fun w ↦ if w.1 = w₁ then 1 else 0
      have h1 : d.restrictedPhi he enum f s₁ = 0 := by
        rw [hrep, deltaPottsFamily_evalMultiset, ite_eq_right_iff]
        intro hall; simp only [Multiset.mem_pmap, Finset.mem_val] at hall
        have heq := hall (s₁ ⟨w₁, hP hw₁⟩) ⟨w₁, hw₁, rfl⟩ (s₁ ⟨w₂, hP hw₂⟩) ⟨w₂, hw₂, rfl⟩
        have h1' : s₁ ⟨w₁, hP hw₁⟩ = 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        have h2' : s₁ ⟨w₂, hP hw₂⟩ = 0 := ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim
        rw [h1', h2'] at heq; exact (h01 heq.symm).elim
      exact one_ne_zero (h0.symm.trans ((hc (fun _ ↦ 0)).trans ((hc s₁).symm.trans h1)))
    exact d.contractEdgeVerts_eq_of_nonconst hcc hH he enum hf hnc hP hrep

/-- The vertex-identified projected hypergraph `(V \ D, {π(f) | f ∈ E \ {e}})` obtained by
identifying `D = e \ {v}` with `v`. -/
def deltaPotts_projHypergraph (H : MultisetHypergraph V E) (e : E) (v : V) (hv : v ∈ H.verts) :
    MultisetHypergraph V E where
  verts := H.verts \ (H.edgeVerts e).erase v
  edges := H.edges.erase e
  inc f := if f ∈ H.edges.erase e then
      ((H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v)).val else 0
  inc_subset_verts f hf w hw := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim, Finset.mem_val] at hw
    exact deltaPotts_proj_subset_sdiff (Finset.mem_erase.mp hf).2 hv hw
  inc_eq_zero_of_notMem f hf := ite_eq_right_iff.mpr fun h ↦ (hf h).elim

/-- Vertex set of `deltaPotts_projHypergraph`. -/
@[simp] lemma deltaPotts_projHypergraph_verts (H : MultisetHypergraph V E) (e : E) (v : V)
    (hv : v ∈ H.verts) :
    (deltaPotts_projHypergraph H e v hv).verts = H.verts \ (H.edgeVerts e).erase v := by rfl

/-- Edge set of `deltaPotts_projHypergraph`. -/
@[simp] lemma deltaPotts_projHypergraph_edges (H : MultisetHypergraph V E) (e : E) (v : V)
    (hv : v ∈ H.verts) : (deltaPotts_projHypergraph H e v hv).edges = H.edges.erase e := by rfl

/-- Incidence multiset of `deltaPotts_projHypergraph` on an active edge `f ∈ H.edges.erase e`. -/
@[simp] lemma deltaPotts_projHypergraph_inc_of_mem (H : MultisetHypergraph V E) (e : E) (v : V)
    (hv : v ∈ H.verts) {f : E} (hf : f ∈ H.edges.erase e) :
    (deltaPotts_projHypergraph H e v hv).inc f =
      ((H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v)).val :=
  ite_eq_left_iff.mpr fun h ↦ (h hf).elim

/-- The projected hypergraph `deltaPotts_projHypergraph` and the induced contraction
`d.contractHypergraph` induce identical Delta Potts local interaction functions on every edge. -/
theorem deltaPotts_projHypergraph_model_phi_eq {q : ℕ} {H : MultisetHypergraph V E}
    (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) {v : V} (hv : v ∈ H.edgeVerts e)
    (d : FuncDecomp (deltaPottsFamily q) (H.inc e).card)
    (hcc : (deltaPottsFamily q).IsContractionClosedAt d)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (hI : d.indepVerts enum = {v}) (hD : d.depVerts enum = (H.edgeVerts e).erase v)
    (f : E) (s' : (d.contractHypergraph hcc hH he enum).verts → ZMod q) :
    ((deltaPottsFamily q).inducedModel (deltaPotts_projHypergraph H e v
        (H.inc_subset_verts he ((H.mem_edgeVerts e v).mp hv)))).phi f
        (fun x ↦ s' ⟨x.1, by rw [d.contractHypergraph_verts, hD]; exact x.2⟩) =
      ((deltaPottsFamily q).inducedModel (d.contractHypergraph hcc hH he enum)).phi f s' := by
  have hvV : v ∈ H.verts := H.inc_subset_verts he ((H.mem_edgeVerts e v).mp hv)
  let Hproj := deltaPotts_projHypergraph H e v hvV
  let Hcon := d.contractHypergraph hcc hH he enum
  by_cases hf : f ∈ H.edges.erase e
  · have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
    have hfProj : f ∈ Hproj.edges := hf
    let s'' : (H.verts \ d.depVerts enum : Finset V) → ZMod q := s'
    have hphi_con : ((deltaPottsFamily q).inducedModel Hcon).phi f s' =
        d.restrictedPhi he enum f s'' :=
      (d.contractHypergraph_phi_eq_of_globallySatisfiable hcc hH he enum
        (deltaPotts_isGloballySatisfiable q) (by simp [deltaPottsFamily_phi]) hf s').trans
        (d.restrictedPhi_apply he enum f s'').symm
    have hP : (H.edgeVerts f).image (pottsProj ((H.edgeVerts e).erase v) v) ⊆
        H.verts \ d.depVerts enum := hD.symm ▸ deltaPotts_proj_subset_sdiff hfH hvV
    rw [hphi_con, deltaPotts_restrictedPhi_eq_proj he hv d enum hI hD hfH hP s'',
      InteractionFamily.inducedModel_phi_of_mem _ Hproj hfProj,
      MultisetHypergraph.restrictState_def]
    refine deltaPotts_evalMultiset_eq_of_mem_iff q fun x ↦ ?_
    simp only [Multiset.mem_pmap, Hproj, deltaPotts_projHypergraph_inc_of_mem H e v hvV hf]; rfl
  · rw [InteractionFamily.inducedModel_phi_of_notMem _ Hproj hf,
      InteractionFamily.inducedModel_phi_of_notMem _ Hcon hf]

/-- The projected hypergraph `deltaPotts_projHypergraph` and the induced contraction
`d.contractHypergraph` have the exact same Delta Potts partition function. -/
theorem deltaPotts_projHypergraph_partitionFunction_eq {q : ℕ} (hq : 1 < q)
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges)
    {v : V} (hv : v ∈ H.edgeVerts e) (d : FuncDecomp (deltaPottsFamily q) (H.inc e).card)
    (hcc : (deltaPottsFamily q).IsContractionClosedAt d)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (hI : d.indepVerts enum = {v}) (hD : d.depVerts enum = (H.edgeVerts e).erase v) (g : E → ℂ) :
    ((deltaPottsFamily q).inducedModel (deltaPotts_projHypergraph H e v
        (H.inc_subset_verts he ((H.mem_edgeVerts e v).mp hv)))).partitionFunction g =
      ((deltaPottsFamily q).inducedModel
        (d.contractHypergraph hcc hH he enum)).partitionFunction g := by
  have : NeZero q := ⟨by omega⟩
  have hvV : v ∈ H.verts := H.inc_subset_verts he ((H.mem_edgeVerts e v).mp hv)
  let Hproj := deltaPotts_projHypergraph H e v hvV
  let Hcon := d.contractHypergraph hcc hH he enum
  rw [HypergraphicalModel.partitionFunction_eq_sum, HypergraphicalModel.partitionFunction_eq_sum]
  let eS : (Hcon.verts → ZMod q) ≃ (Hproj.verts → ZMod q) :=
    { toFun := fun s' x ↦ s' ⟨x.1, by rw [d.contractHypergraph_verts, hD]; exact x.2⟩
      invFun := fun s' x ↦ s' ⟨x.1, by rw [deltaPotts_projHypergraph_verts, ← hD]; exact x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  symm; refine Fintype.sum_equiv eS _ _ fun s' ↦ Finset.prod_congr rfl fun f _ ↦ ?_
  rw [← deltaPotts_projHypergraph_model_phi_eq hH he hv d hcc enum hI hD f s']; rfl

end PottsProj

/-- Counterexample to the literal unamended hyperedge set formula `{π(f) | f ∈ E \ {e}}` for
Delta Potts contraction: on `V = Fin 3`, `E = Fin 2` with `e = {0, 1, 2}`, `f = {0, 1}`, `q = 2`,
and pivot `v = 0`, `contractEdgeVerts` of `f` is `∅`, whereas `π(f) = {0}`. -/
theorem deltaPotts_contraction_unamended_counterexample :
    ∃ (H : MultisetHypergraph (Fin 3) (Fin 2)) (hH : H.IsLoopless) (he : (0 : Fin 2) ∈ H.edges)
      (d : FuncDecomp (deltaPottsFamily 2) (H.inc 0).card)
      (hcc : (deltaPottsFamily 2).IsContractionClosedAt d)
      (enum : Fin (H.inc 0).card ≃ H.edgeVerts 0),
      d.indepVerts enum = {0} ∧ d.depVerts enum = (H.edgeVerts 0).erase 0 ∧
      d.contractEdgeVerts hcc hH he enum 1 = ∅ ∧
      (H.edgeVerts 1).image (pottsProj ((H.edgeVerts 0).erase 0) 0) = {0} ∧
      d.contractEdgeVerts hcc hH he enum 1 ≠
        (H.edgeVerts 1).image (pottsProj ((H.edgeVerts 0).erase 0) 0) := by
  let H : MultisetHypergraph (Fin 3) (Fin 2) :=
    { verts := Finset.univ, edges := Finset.univ
      inc := fun e ↦ if e = 0 then (0 : Fin 3) ::ₘ (1 : Fin 3) ::ₘ (2 : Fin 3) ::ₘ 0
        else (0 : Fin 3) ::ₘ (1 : Fin 3) ::ₘ 0
      inc_subset_verts := fun _ _ v _ ↦ Finset.mem_univ v
      inc_eq_zero_of_notMem := fun e he ↦ (he (Finset.mem_univ e)).elim }
  have hH : H.IsLoopless :=
    (MultisetHypergraph.isLoopless_iff H).mpr fun e _ ↦ by fin_cases e <;> decide
  have he : (0 : Fin 2) ∈ H.edges := Finset.mem_univ 0
  let d : FuncDecomp (deltaPottsFamily 2) (H.inc 0).card := deltaPottsDecomp 2 3
  have hcc : (deltaPottsFamily 2).IsContractionClosedAt d := deltaPotts_isContractionClosedAt 2 3
  have hEV0 : H.edgeVerts 0 = Finset.univ := by
    ext x; rw [MultisetHypergraph.mem_edgeVerts]; fin_cases x <;> decide
  have hEV1 : H.edgeVerts 1 = {0, 1} := by
    ext x; rw [MultisetHypergraph.mem_edgeVerts]; fin_cases x <;> decide
  let enum : Fin (H.inc 0).card ≃ H.edgeVerts 0 :=
    { toFun := fun i ↦ ⟨⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩, hEV0.symm ▸ Finset.mem_univ _⟩
      invFun := fun x ↦ ⟨(x.1.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i ↦ by apply Fin.ext; dsimp; have : i.1 < 3 := i.2; omega
      right_inv := fun ⟨x, _⟩ ↦ by apply Subtype.ext; apply Fin.ext; dsimp; omega }
  have hI : d.indepVerts enum = {0} := by
    ext x; rw [FuncDecomp.mem_indepVerts, Finset.mem_singleton]
    refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, fun hx ↦ ⟨Fin.last 2, Finset.mem_singleton_self _, by
      rw [hx]; apply Fin.ext; dsimp [enum]⟩⟩
    let j : Fin 3 := i
    have hj2 : i.1 = 2 := congrArg Fin.val (Finset.mem_singleton.mp (hi : j ∈ {Fin.last 2}))
    rw [← hx]; apply Fin.ext; change (i.1 + 1) % 3 = 0; omega
  have hD : d.depVerts enum = (H.edgeVerts 0).erase 0 := by
    have hdisj := hI ▸ d.disjoint_indepVerts_depVerts enum
    have hunion := hI ▸ d.indepVerts_union_depVerts enum
    ext x; simp only [Finset.mem_erase]
    exact ⟨fun hx ↦ ⟨fun hx0 ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_singleton_self 0) (hx0 ▸ hx), hunion ▸ Finset.mem_union_right _ hx⟩,
      fun ⟨hne, hx⟩ ↦ ((Finset.mem_union.mp (hunion.symm ▸ hx)).resolve_left
        (Finset.mem_singleton.not.mpr hne))⟩
  have himg : (H.edgeVerts 1).image (pottsProj ((H.edgeVerts 0).erase 0) 0) = {0} := by
    rw [hEV0, hEV1]; decide
  have hcon : d.contractEdgeVerts hcc hH he enum 1 = ∅ := by
    rw [deltaPotts_contractEdgeVerts_eq (by decide : 1 < 2) hH he
      (hEV0.symm ▸ Finset.mem_univ 0) d hcc enum hI hD (by decide), himg]; simp
  exact ⟨H, hH, he, d, hcc, enum, hI, hD, hcon, himg, by rw [hcon, himg]; decide⟩

end Contraction

/-! ### 5. Relation to the Hypergraph Tutte Polynomial -/

section HypergraphTutte

variable {V E : Type*}

/-- The hypergraph Tutte polynomial
`T_HG(H; x, y) = ∑_{A ⊆ E} (x - 1)^{κ(H_A) - κ(H)} (y - 1)^{d(A) - |A| - |V| + κ(H_A)}`,
using integer powers for the `y - 1` exponent so empty hyperedges incur no truncation. -/
noncomputable def hypergraphTuttePoly (H : MultiHypergraph V E) (x y : ℂ) : ℂ :=
  ∑ A ∈ H.edges.powerset,
    (x - 1) ^ (H.edgeCompCount (A : Set E) - H.edgeCompCount (H.edges : Set E)) *
      (y - 1) ^ (((∑ e ∈ A, (#(H.inc e) : ℤ)) - (#A : ℤ) - (#H.verts : ℤ) +
        (H.edgeCompCount (A : Set E) : ℤ)) : ℤ)

/-- Definitional unfolding of `hypergraphTuttePoly`. -/
lemma hypergraphTuttePoly_def (H : MultiHypergraph V E) (x y : ℂ) :
    hypergraphTuttePoly H x y =
      ∑ A ∈ H.edges.powerset,
        (x - 1) ^ (H.edgeCompCount (A : Set E) - H.edgeCompCount (H.edges : Set E)) *
          (y - 1) ^ (((∑ e ∈ A, (#(H.inc e) : ℤ)) - (#A : ℤ) - (#H.verts : ℤ) +
            (H.edgeCompCount (A : Set E) : ℤ)) : ℤ) := by rfl

private lemma sum_card_inc_sub_one_cast (H : MultiHypergraph V E) {A : Finset E}
    (hne : ∀ e ∈ A, 1 ≤ #(H.inc e)) :
    ((∑ e ∈ A, (#(H.inc e) - 1) : ℕ) : ℤ) = (∑ e ∈ A, (#(H.inc e) : ℤ)) - (#A : ℤ) := by
  have hcard : (#A : ℤ) = ∑ _ ∈ A, (1 : ℤ) := by simp
  rw [Nat.cast_sum, hcard, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e he ↦ by rw [Nat.cast_sub (hne e he), Nat.cast_one]

/-- When every hyperedge of `H` is nonempty, the `y - 1` exponent in `hypergraphTuttePoly` is
nonnegative for every edge subset `A ⊆ H.edges`. -/
lemma hypergraphTuttePoly_y_exp_nonneg (H : MultiHypergraph V E)
    (hne : ∀ e ∈ H.edges, 1 ≤ #(H.inc e)) {A : Finset E} (hA : A ⊆ H.edges) :
    0 ≤ (∑ e ∈ A, (#(H.inc e) : ℤ)) - (#A : ℤ) - (#H.verts : ℤ) +
      (H.edgeCompCount (A : Set E) : ℤ) := by
  classical
  have hrk : ∀ B : Finset E, H.toPolymatroid.rk (B : Set E) ≤ ∑ e ∈ B, H.toPolymatroid.rk {e} :=
    fun B ↦ by
      induction B using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        rw [Finset.coe_insert, Finset.sum_insert he]
        have hsub := H.toPolymatroid.rk_submod {e} (s : Set E)
        change _ + H.toPolymatroid.rk (insert e (s : Set E)) ≤ _ at hsub; omega
  have hrk' : H.toPolymatroid.rk (A : Set E) ≤ ∑ e ∈ A, (#(H.inc e) - 1) :=
    (hrk A).trans (le_of_eq <| Finset.sum_congr rfl fun e he ↦
      H.toPolymatroid_rk_singleton_of_mem (hA he))
  have hrkZ : (#H.verts : ℤ) - (H.edgeCompCount (A : Set E) : ℤ) ≤
      (∑ e ∈ A, (#(H.inc e) : ℤ)) - (#A : ℤ) := by
    rw [← sum_card_inc_sub_one_cast H fun e he ↦ hne e (hA he),
      ← Nat.cast_sub (H.edgeCompCount_le_card_verts (A : Set E)), ← H.toPolymatroid_rk]
    exact_mod_cast hrk'
  linarith

/-- Degree-dependent rank generating function specialization recovering `hypergraphTuttePoly`. -/
theorem hypergraphTuttePoly_eq_rankGenFunc (H : MultiHypergraph V E)
    {x y : ℂ} (hx : x ≠ 1) (hy : y ≠ 1) (hne : ∀ e ∈ H.edges, 1 ≤ #(H.inc e)) :
    hypergraphTuttePoly H x y =
      (x - 1) ^ (#H.verts - H.edgeCompCount (H.edges : Set E)) *
        rankGenFunc ((x - 1) * (y - 1)) (fun e ↦ (y - 1) ^ (#(H.inc e) - 1)) H.edges
          (fun A ↦ ((H.toPolymatroid.rk (A : Set E) : ℝ) : WithTop ℝ)) := by
  have hx0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx; have hy0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  rw [hypergraphTuttePoly_def, rankGenFunc_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAsub : A ⊆ H.edges := Finset.mem_powerset.mp hA
  have hleE := H.edgeCompCount_le_card_verts (H.edges : Set E)
  have hleA := H.edgeCompCount_le_card_verts (A : Set E)
  have hanti := H.edgeCompCount_antitone (Finset.coe_subset.mpr hAsub)
  have hcpow : ((x - 1) * (y - 1)) ^ (-(H.toPolymatroid.rk (A : Set E) : ℂ)) =
      (x - 1) ^ (-(H.toPolymatroid.rk (A : Set E) : ℤ)) *
        (y - 1) ^ (-(H.toPolymatroid.rk (A : Set E) : ℤ)) := by
    rw [show (-(H.toPolymatroid.rk (A : Set E) : ℂ)) =
        ((-(H.toPolymatroid.rk (A : Set E) : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      Complex.cpow_intCast, mul_zpow]
  rw [rankPow_coe, Complex.ofReal_natCast, hcpow, Finset.prod_pow_eq_pow_sum]
  have hxpow : (x - 1) ^ (H.edgeCompCount (A : Set E) - H.edgeCompCount (H.edges : Set E)) =
      (x - 1) ^ (#H.verts - H.edgeCompCount (H.edges : Set E)) *
        (x - 1) ^ (-(H.toPolymatroid.rk (A : Set E) : ℤ)) := by
    rw [← zpow_natCast (x - 1), ← zpow_natCast (x - 1), ← zpow_add₀ hx0]; congr 1
    rw [H.toPolymatroid_rk, Nat.cast_sub hanti, Nat.cast_sub hleE, Nat.cast_sub hleA]; ring
  have hypow : (y - 1) ^ (((∑ e ∈ A, (#(H.inc e) : ℤ)) - (#A : ℤ) - (#H.verts : ℤ) +
        (H.edgeCompCount (A : Set E) : ℤ)) : ℤ) =
      (y - 1) ^ (-(H.toPolymatroid.rk (A : Set E) : ℤ)) * (y - 1) ^ ∑ e ∈ A, (#(H.inc e) - 1) := by
    rw [← zpow_natCast (y - 1), ← zpow_add₀ hy0]; congr 1
    rw [H.toPolymatroid_rk, Nat.cast_sub hleA,
      sum_card_inc_sub_one_cast H fun e he ↦ hne e (hAsub he)]; ring
  rw [hxpow, hypow]; ring

end HypergraphTutte

end Papers.arxiv_2608_14628
