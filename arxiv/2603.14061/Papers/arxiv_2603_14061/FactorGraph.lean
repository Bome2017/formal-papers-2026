module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   "Induced paths and cycles in factor graphs of split graphs", arXiv:2603.14061,
   https://arxiv.org/abs/2603.14061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Factor Graph of a Split Graph

This module formalizes 2-switches, the 2-switch degree, and the factor graph `Φ(S)` associated
to a split graph `(S, K, I)`, together with the edge-multiplicity formula, basic neighborhood
and degree properties, the total multiplicity bound for pairwise distinct vertex pairs, and a
concrete verification on the 4-vertex path graph.

## Main declarations

- `Papers.arxiv_2603_14061.TwoSwitch`, `Papers.arxiv_2603_14061.TwoSwitch.mkSwitch`,
  `Papers.arxiv_2603_14061.TwoSwitch.IsValid`,
  `Papers.arxiv_2603_14061.twoSwitchDegree`: 2-switch operations on a simple graph and their
  total count.
- `Papers.arxiv_2603_14061.factorGraph`,
  `Papers.arxiv_2603_14061.factorSimpleGraph`,
  `Papers.arxiv_2603_14061.sigma`, `Papers.arxiv_2603_14061.eta`: the factor multigraph on
  the independent set `I`, its underlying simple graph, edge multiplicities `σ`, and common
  neighborhood sizes `η`.
- `Papers.arxiv_2603_14061.sigma_eq_ncard_sdiff_mul`,
  `Papers.arxiv_2603_14061.sigma_eq_degree_sub_eta_mul`: explicit multiplicity formulas in
  terms of neighborhood differences and vertex degrees.
- `Papers.arxiv_2603_14061.sigma_eq_zero_and_degree_le_iff`,
  `Papers.arxiv_2603_14061.sigma_eq_zero_and_degree_eq_iff`,
  `Papers.arxiv_2603_14061.factorSimpleGraph_neighborSet_eq_of_neighborSet_eq`,
  `Papers.arxiv_2603_14061.degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one`: basic relations
  between factor-graph multiplicities, degrees, and neighborhoods in `S`.
- `Papers.arxiv_2603_14061.pairSigma`,
  `Papers.arxiv_2603_14061.sum_pairSigma_le_twoSwitchDegree`,
  `Papers.arxiv_2603_14061.sum_sigma_le_twoSwitchDegree`: edge-disjointness bound summing
  multiplicities over distinct pairs against the 2-switch degree.
- `Papers.arxiv_2603_14061.sigma_pathGraph_four_zero_three`,
  `Papers.arxiv_2603_14061.twoSwitchDegree_pathGraph_four`: non-vacuity check on `pathGraph 4`.

## Source correspondence

Compiled source (`arXiv:2603.14061`):
`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex`.

- Section 1: `TwoSwitch`, `TwoSwitch.IsValid`, `twoSwitchDegree`,
  `factorGraph`, `factorSimpleGraph`, `edgeSet_factorGraph_ncard_eq_twoSwitchDegree`,
  `twoSwitchDegree_eq_sum_pairSigma`.
- Section 2: `sigma`, `eta`, `sigma_eq_ncard_sdiff_mul`,
  `sigma_eq_degree_sub_eta_mul`.
- `\label{prop.basicas.sigma_uv}` (items (1)--(4)): `sigma_eq_zero_and_degree_le_iff`,
  `sigma_eq_zero_and_degree_eq_iff`, `factorSimpleGraph_neighborSet_eq_of_neighborSet_eq`,
  `degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_2603_14061

section TwoSwitches

variable {V : Type*}

/-- A 2-switch operation on a vertex type `V`, recording the unordered pair of removed edges
`removed` and the unordered pair of added edges `added`. -/
@[ext]
structure TwoSwitch (V : Type*) where
  /-- The unordered pair of edges removed by the 2-switch. -/
  removed : Sym2 (Sym2 V)
  /-- The unordered pair of non-edges added by the 2-switch. -/
  added : Sym2 (Sym2 V)
  deriving DecidableEq

/-- Equivalence identifying `TwoSwitch V` with `Sym2 (Sym2 V) × Sym2 (Sym2 V)`. -/
def TwoSwitch.equivProd (V : Type*) : TwoSwitch V ≃ Sym2 (Sym2 V) × Sym2 (Sym2 V) where
  toFun sw := (sw.removed, sw.added)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `TwoSwitch.equivProd`. -/
@[simp, grind =]
theorem TwoSwitch.equivProd_apply (sw : TwoSwitch V) :
    TwoSwitch.equivProd V sw = (sw.removed, sw.added) := rfl

/-- Evaluation of `(TwoSwitch.equivProd V).symm`. -/
@[simp, grind =]
theorem TwoSwitch.equivProd_symm_apply (p : Sym2 (Sym2 V) × Sym2 (Sym2 V)) :
    (TwoSwitch.equivProd V).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finiteness of `TwoSwitch V` inherited from `Sym2 (Sym2 V) × Sym2 (Sym2 V)`. -/
instance [Finite V] : Finite (TwoSwitch V) :=
  Finite.of_equiv _ (TwoSwitch.equivProd V).symm

/-- `Fintype` instance on `TwoSwitch V` induced by `TwoSwitch.equivProd`. -/
noncomputable instance [Fintype V] : Fintype (TwoSwitch V) :=
  Fintype.ofEquiv _ (TwoSwitch.equivProd V).symm

/-- Construct the 2-switch replacing edges `{u, x}` and `{v, y}` with `{u, y}` and `{v, x}`. -/
def TwoSwitch.mkSwitch (u x v y : V) : TwoSwitch V :=
  ⟨s(s(u, x), s(v, y)), s(s(u, y), s(v, x))⟩

/-- Definitional expansion of `TwoSwitch.mkSwitch`. -/
theorem TwoSwitch.mkSwitch_def (u x v y : V) :
    TwoSwitch.mkSwitch u x v y = ⟨s(s(u, x), s(v, y)), s(s(u, y), s(v, x))⟩ := rfl

/-- Removed-edge pair of `TwoSwitch.mkSwitch`. -/
@[simp, grind =]
theorem TwoSwitch.mkSwitch_removed (u x v y : V) :
    (TwoSwitch.mkSwitch u x v y).removed = s(s(u, x), s(v, y)) := rfl

/-- Added-edge pair of `TwoSwitch.mkSwitch`. -/
@[simp, grind =]
theorem TwoSwitch.mkSwitch_added (u x v y : V) :
    (TwoSwitch.mkSwitch u x v y).added = s(s(u, y), s(v, x)) := rfl

/-- Swapping the two active edges `(u, x)` and `(v, y)` yields the same 2-switch. -/
theorem TwoSwitch.mkSwitch_swap (u x v y : V) :
    TwoSwitch.mkSwitch v y u x = TwoSwitch.mkSwitch u x v y := by
  ext <;> simp [TwoSwitch.mkSwitch_def, Sym2.eq_swap]

/-- A 2-switch `sw` is valid on a simple graph `G` if there exist vertices `a, b, c, d` with
`a ≠ c`, `b ≠ d`, edges `ab, cd ∈ E(G)`, and non-edges `ac, bd ∉ E(G)` such that `sw` replaces
`{ab, cd}` with `{ac, bd}`. -/
def TwoSwitch.IsValid (G : SimpleGraph V) (sw : TwoSwitch V) : Prop :=
  ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
    sw = ⟨s(s(a, b), s(c, d)), s(s(a, c), s(b, d))⟩

/-- Definitional expansion of `TwoSwitch.IsValid`. -/
theorem TwoSwitch.isValid_def (G : SimpleGraph V) (sw : TwoSwitch V) :
    sw.IsValid G =
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
        sw = ⟨s(s(a, b), s(c, d)), s(s(a, c), s(b, d))⟩ := rfl

/-- Logical characterization of `TwoSwitch.IsValid`. -/
theorem TwoSwitch.isValid_iff (G : SimpleGraph V) (sw : TwoSwitch V) :
    sw.IsValid G ↔
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧
        sw = ⟨s(s(a, b), s(c, d)), s(s(a, c), s(b, d))⟩ := Iff.rfl

/-- `TwoSwitch.mkSwitch u x v y` is valid whenever `{u, x}`, `{v, y}` are edges, `{u, y}`,
`{v, x}` are non-edges, `u ≠ y`, and `x ≠ v`. -/
theorem TwoSwitch.mkSwitch_isValid {G : SimpleGraph V} {u x v y : V}
    (hux : G.Adj u x) (hvy : G.Adj v y) (hnuy : ¬ G.Adj u y) (hnvx : ¬ G.Adj v x)
    (huy : u ≠ y) (hxv : x ≠ v) :
    (TwoSwitch.mkSwitch u x v y).IsValid G := by
  refine ⟨u, x, y, v, huy, hxv, hux, hvy.symm, hnuy, fun h ↦ hnvx h.symm, ?_⟩
  simp [TwoSwitch.mkSwitch_def, Sym2.eq_swap]

/-- The 2-switch degree of a simple graph `G`: the number of valid 2-switches acting on `G`. -/
noncomputable def twoSwitchDegree (G : SimpleGraph V) : ℕ :=
  {sw : TwoSwitch V | sw.IsValid G}.ncard

/-- Definitional expansion of `twoSwitchDegree`. -/
theorem twoSwitchDegree_def (G : SimpleGraph V) :
    twoSwitchDegree G = {sw : TwoSwitch V | sw.IsValid G}.ncard := rfl

end TwoSwitches

section FactorGraphDef

variable {V : Type*}

/-- The factor graph `Φ(S)` associated to a split graph `(S, K, I)`: a loopless multigraph on
vertex set `I` whose edges are valid 2-switches of `S`, linking `u, v ∈ I` for each choice of
`x ∈ N_S(u) \ N_S(v)` and `y ∈ N_S(v) \ N_S(u)`. -/
def factorGraph (S : SimpleGraph V) (K I : Set V) (hKI : S.IsSplitPartition K I) :
    Graph V (TwoSwitch V) where
  vertexSet := I
  edgeSet := {sw : TwoSwitch V | sw.IsValid S}
  IsLink sw u v :=
    u ∈ I ∧ v ∈ I ∧ u ≠ v ∧
      ∃ x ∈ S.neighborSet u \ S.neighborSet v, ∃ y ∈ S.neighborSet v \ S.neighborSet u,
        sw = TwoSwitch.mkSwitch u x v y
  isLink_symm _ _ := ⟨fun u v ⟨hu, hv, huv, x, hx, y, hy, hsw⟩ ↦
    ⟨hv, hu, huv.symm, y, hy, x, hx, hsw.trans (TwoSwitch.mkSwitch_swap u x v y).symm⟩⟩
  eq_or_eq_of_isLink_of_isLink sw u v a b huv hab := by
    rcases huv with ⟨hu, hv, _, x, hx, y, hy, rfl⟩
    rcases hab with ⟨ha, hb, _, x', hx', y', hy', heq⟩
    have memK : ∀ {w z : V}, w ∈ I → S.Adj w z → z ∈ K := fun hw hwz ↦
      (hKI.mem_or_mem _).resolve_right fun hzI ↦ hKI.isIndepSet hw hzI hwz.ne hwz
    have hxK : x ∈ K := memK hu hx.1
    have hyK : y ∈ K := memK hv hy.1
    have hx'K : x' ∈ K := memK ha hx'.1
    have hy'K : y' ∈ K := memK hb hy'.1
    have hrem : s(s(u, x), s(v, y)) = s(s(a, x'), s(b, y')) :=
      congrArg TwoSwitch.removed heq
    have eq_left {p q r s : V} (hp : p ∈ I) (hr : r ∈ I) (hs : s ∈ K)
        (h : s(p, q) = s(r, s)) : p = r := by
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd hp (Set.disjoint_left.mp hKI.disjoint hs)
    rcases Sym2.eq_iff.mp hrem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (eq_left hu ha hx'K h1)
    · exact Or.inr (eq_left hu hb hy'K h1)
  edge_mem_iff_exists_isLink sw := by
    have memK : ∀ {w z : V}, w ∈ I → S.Adj w z → z ∈ K := fun hw hwz ↦
      (hKI.mem_or_mem _).resolve_right fun hzI ↦ hKI.isIndepSet hw hzI hwz.ne hwz
    constructor
    · rintro ⟨a, b, c, d, hac, hbd, hab, hcd, hnac, hnbd, rfl⟩
      rcases hKI.mem_or_mem a with haK | haI
      · have hcI : c ∈ I := (hKI.mem_or_mem c).resolve_left fun hcK ↦
          hnac (hKI.isClique haK hcK hac)
        have hdK : d ∈ K := memK hcI hcd
        have hbI : b ∈ I := (hKI.mem_or_mem b).resolve_left fun hbK ↦
          hnbd (hKI.isClique hbK hdK hbd)
        have hbc : b ≠ c := fun h ↦ hnbd (h ▸ hcd)
        refine ⟨b, c, hbI, hcI, hbc, a, ⟨hab.symm, fun h ↦ hnac h.symm⟩, d, ⟨hcd, hnbd⟩, ?_⟩
        simp [TwoSwitch.mkSwitch_def, Sym2.eq_swap]
      · have hbK : b ∈ K := memK haI hab
        have hdI : d ∈ I := (hKI.mem_or_mem d).resolve_left fun hdK ↦
          hnbd (hKI.isClique hbK hdK hbd)
        have had : a ≠ d := fun h ↦ hnac (h ▸ hcd.symm)
        refine ⟨a, d, haI, hdI, had, b, ⟨hab, fun h ↦ hnbd h.symm⟩, c, ⟨hcd.symm, hnac⟩, ?_⟩
        simp [TwoSwitch.mkSwitch_def, Sym2.eq_swap]
    · rintro ⟨u, v, hu, hv, _, x, ⟨hux, hnvx⟩, y, ⟨hvy, hnuy⟩, rfl⟩
      have huy : u ≠ y := fun h ↦ by
        subst h
        exact hKI.isIndepSet hv hu hvy.ne hvy
      have hxv : x ≠ v := fun h ↦ by
        subst h
        exact hKI.isIndepSet hu hv hux.ne hux
      exact TwoSwitch.mkSwitch_isValid hux hvy hnuy hnvx huy hxv
  left_mem_of_isLink _ _ _ h := h.1

/-- The vertex set of `factorGraph S K I hKI` is `I`. -/
@[simp, grind =]
theorem vertexSet_factorGraph (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) :
    V(factorGraph S K I hKI) = I := rfl

/-- The edge set of `factorGraph S K I hKI` is the set of valid 2-switches of `S`. -/
@[simp, grind =]
theorem edgeSet_factorGraph (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) :
    E(factorGraph S K I hKI) = {sw : TwoSwitch V | sw.IsValid S} := rfl

/-- Link characterization for `factorGraph S K I hKI`. -/
@[simp, grind =]
theorem isLink_factorGraph_iff (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (sw : TwoSwitch V) (u v : V) :
    (factorGraph S K I hKI).IsLink sw u v ↔
      u ∈ I ∧ v ∈ I ∧ u ≠ v ∧
        ∃ x ∈ S.neighborSet u \ S.neighborSet v, ∃ y ∈ S.neighborSet v \ S.neighborSet u,
          sw = TwoSwitch.mkSwitch u x v y := Iff.rfl

/-- Every factor graph is loopless. -/
instance instLooplessFactorGraph (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) :
    (factorGraph S K I hKI).Loopless where
  not_isLoopAt _ u h := by
    rw [← Graph.isLink_self_iff, isLink_factorGraph_iff] at h
    exact h.2.2.1 rfl

/-- The size of the edge set of `factorGraph S K I hKI` equals `twoSwitchDegree S`. -/
theorem edgeSet_factorGraph_ncard_eq_twoSwitchDegree (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) :
    E(factorGraph S K I hKI).ncard = twoSwitchDegree S := rfl

/-- The underlying simple graph of `factorGraph S K I hKI` on the vertex subtype `↑I`. -/
abbrev factorSimpleGraph (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) : SimpleGraph ↑I :=
  (factorGraph S K I hKI).toSimpleGraph

/-- Edge multiplicity `σ_{uv}(S)` between vertices `u` and `v` in `factorGraph S K I hKI`. -/
noncomputable def sigma (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : V) : ℕ :=
  (factorGraph S K I hKI).edgeMultiplicity u v

/-- Definitional expansion of `sigma`. -/
theorem sigma_def (S : SimpleGraph V) (K I : Set V) (hKI : S.IsSplitPartition K I)
    (u v : V) :
    sigma S K I hKI u v = (factorGraph S K I hKI).edgeMultiplicity u v := rfl

/-- Symmetry of edge multiplicity `σ_{uv} = σ_{vu}` in the factor graph. -/
theorem sigma_symm (S : SimpleGraph V) (K I : Set V) (hKI : S.IsSplitPartition K I)
    (u v : V) :
    sigma S K I hKI u v = sigma S K I hKI v u :=
  (factorGraph S K I hKI).edgeMultiplicity_symm u v

/-- Every vertex in `factorGraph` has empty self-link edge set. -/
@[simp]
theorem linkEdgeSet_factorGraph_eq_empty_of_eq (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u : V) :
    (factorGraph S K I hKI).linkEdgeSet u u = ∅ := by
  ext sw
  simp [Graph.mem_linkEdgeSet_iff]

/-- Self-multiplicity `σ_{uu}` vanishes for every `u`. -/
@[simp]
theorem sigma_self (S : SimpleGraph V) (K I : Set V) (hKI : S.IsSplitPartition K I)
    (u : V) :
    sigma S K I hKI u u = 0 := by
  rw [sigma_def, Graph.edgeMultiplicity_def, linkEdgeSet_factorGraph_eq_empty_of_eq,
    Set.ncard_empty]

/-- Edge multiplicity vanishes if the first endpoint lies outside `I`. -/
theorem sigma_eq_zero_of_notMem_left (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∉ I) :
    sigma S K I hKI u v = 0 := by
  have hemp : (factorGraph S K I hKI).linkEdgeSet u v = ∅ := by
    ext sw
    simp only [Graph.mem_linkEdgeSet_iff, isLink_factorGraph_iff, mem_empty_iff_false, iff_false]
    exact fun h ↦ hu h.1
  rw [sigma_def, Graph.edgeMultiplicity_def, hemp, Set.ncard_empty]

/-- Edge multiplicity vanishes if the second endpoint lies outside `I`. -/
theorem sigma_eq_zero_of_notMem_right (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hv : v ∉ I) :
    sigma S K I hKI u v = 0 := by
  rw [sigma_symm]
  exact sigma_eq_zero_of_notMem_left S K I hKI hv

/-- Number of common neighbors `η_{uv} = |N_S(u) ∩ N_S(v)|` in `S`. -/
noncomputable def eta (S : SimpleGraph V) (u v : V) : ℕ :=
  (S.neighborSet u ∩ S.neighborSet v).ncard

/-- Definitional expansion of `eta`. -/
theorem eta_def (S : SimpleGraph V) (u v : V) :
    eta S u v = (S.neighborSet u ∩ S.neighborSet v).ncard := rfl

/-- Symmetry of common-neighbor count `η_{uv} = η_{vu}`. -/
theorem eta_symm (S : SimpleGraph V) (u v : V) : eta S u v = eta S v u := by
  rw [eta_def, eta_def, Set.inter_comm]

/-- Self-common-neighbor count `η_{uu}` equals `S.degree u`. -/
@[simp]
theorem eta_self (S : SimpleGraph V) (u : V) [Fintype (S.neighborSet u)] :
    eta S u u = S.degree u := by
  rw [eta_def, Set.inter_self, S.ncard_neighborSet]

/-- Common-neighbor count `η_{uv}` is at most `S.degree u`. -/
theorem eta_le_degree_left (S : SimpleGraph V) (u v : V) [Fintype (S.neighborSet u)] :
    eta S u v ≤ S.degree u := by
  rw [eta_def, ← S.ncard_neighborSet u]
  exact Set.ncard_inter_le_ncard_left _ _ (Set.toFinite _)

/-- Common-neighbor count `η_{uv}` is at most `S.degree v`. -/
theorem eta_le_degree_right (S : SimpleGraph V) (u v : V) [Fintype (S.neighborSet v)] :
    eta S u v ≤ S.degree v := by
  rw [eta_symm]
  exact eta_le_degree_left S v u

end FactorGraphDef

section MultiplicityFormula

variable {V : Type*}

/-- Explicit bijection between the link edge set of `u ≠ v` in `factorGraph S K I hKI` and
`(N_S(u) \ N_S(v)) × (N_S(v) \ N_S(u))`. -/
noncomputable def linkEdgeSetFactorGraphEquiv (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≠ v) :
    ↥((factorGraph S K I hKI).linkEdgeSet u v) ≃
      ↥(S.neighborSet u \ S.neighborSet v) × ↥(S.neighborSet v \ S.neighborSet u) := by
  refine (Equiv.ofBijective
    (fun p : ↥(S.neighborSet u \ S.neighborSet v) × ↥(S.neighborSet v \ S.neighborSet u) ↦
      (⟨TwoSwitch.mkSwitch u p.1.1 v p.2.1,
        (Graph.mem_linkEdgeSet_iff _ _ _ _).mpr
          ⟨hu, hv, huv, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩ :
        ↥((factorGraph S K I hKI).linkEdgeSet u v)))
    ⟨?_, ?_⟩).symm
  · rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
    have hrem : s(s(u, x₁), s(v, y₁)) = s(s(u, x₂), s(v, y₂)) :=
      congrArg (fun sw : ↥((factorGraph S K I hKI).linkEdgeSet u v) ↦ sw.1.removed) heq
    have memK : ∀ {w z : V}, w ∈ I → S.Adj w z → z ∈ K := fun hw hwz ↦
      (hKI.mem_or_mem _).resolve_right fun hzI ↦ hKI.isIndepSet hw hzI hwz.ne hwz
    have hx₁K : x₁ ∈ K := memK hu hx₁.1
    have hy₁K : y₁ ∈ K := memK hv hy₁.1
    have hx₂K : x₂ ∈ K := memK hu hx₂.1
    have hy₂K : y₂ ∈ K := memK hv hy₂.1
    have eq_pair {a b c d : V} (ha : a ∈ I) (hc : c ∈ I) (hd : d ∈ K)
        (h : s(a, b) = s(c, d)) : a = c ∧ b = d := by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd ha (Set.disjoint_left.mp hKI.disjoint hd)
    rcases Sym2.eq_iff.mp hrem with ⟨h1, h2⟩ | ⟨h1, _⟩
    · obtain ⟨_, rfl⟩ := eq_pair hu hu hx₂K h1
      obtain ⟨_, rfl⟩ := eq_pair hv hv hy₂K h2
      rfl
    · obtain ⟨huv', _⟩ := eq_pair hu hv hy₂K h1
      exact absurd huv' huv
  · rintro ⟨sw, hsw⟩
    rw [Graph.mem_linkEdgeSet_iff, isLink_factorGraph_iff] at hsw
    obtain ⟨_, _, _, x, hx, y, hy, rfl⟩ := hsw
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

/-- Applying the inverse of `linkEdgeSetFactorGraphEquiv` builds `TwoSwitch.mkSwitch u x v y`. -/
@[simp]
theorem linkEdgeSetFactorGraphEquiv_symm_apply (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≠ v)
    (x : ↥(S.neighborSet u \ S.neighborSet v)) (y : ↥(S.neighborSet v \ S.neighborSet u)) :
    ((linkEdgeSetFactorGraphEquiv S K I hKI hu hv huv).symm (x, y) : TwoSwitch V) =
      TwoSwitch.mkSwitch u x.1 v y.1 := rfl

/-- Multiplicity formula in terms of neighborhood differences:
`σ_{uv} = |N_S(u) \ N_S(v)| · |N_S(v) \ N_S(u)|` for all `u, v ∈ I`. -/
theorem sigma_eq_ncard_sdiff_mul (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I) :
    sigma S K I hKI u v =
      (S.neighborSet u \ S.neighborSet v).ncard *
        (S.neighborSet v \ S.neighborSet u).ncard := by
  by_cases huv : u = v
  · subst huv
    simp
  · have heq := (linkEdgeSetFactorGraphEquiv S K I hKI hu hv huv).trans
      (Equiv.Set.prod (S.neighborSet u \ S.neighborSet v) (S.neighborSet v \ S.neighborSet u)).symm
    rw [sigma_def, Graph.edgeMultiplicity_def, Set.ncard_congr' heq, Set.ncard_prod]

/-- Cardinality of a neighborhood difference expressed via degree and `eta`. -/
theorem ncard_sdiff_neighborSet_eq_degree_sub_eta (S : SimpleGraph V) (u v : V)
    [Fintype (S.neighborSet u)] :
    (S.neighborSet u \ S.neighborSet v).ncard = S.degree u - eta S u v := by
  rw [eta_def, ← S.ncard_neighborSet u]
  exact Set.ncard_sdiff'' ((Set.toFinite _).inter_of_left _)

/-- Multiplicity formula in terms of degrees and common neighbors:
`σ_{uv} = (d_S(u) - η_{uv}) · (d_S(v) - η_{uv})` for all `u, v ∈ I`. -/
theorem sigma_eq_degree_sub_eta_mul (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V}
    [Fintype (S.neighborSet u)] [Fintype (S.neighborSet v)]
    (hu : u ∈ I) (hv : v ∈ I) :
    sigma S K I hKI u v = (S.degree u - eta S u v) * (S.degree v - eta S u v) := by
  rw [sigma_eq_ncard_sdiff_mul S K I hKI hu hv,
    ncard_sdiff_neighborSet_eq_degree_sub_eta S u v,
    ncard_sdiff_neighborSet_eq_degree_sub_eta S v u, eta_symm S v u]

/-- Adjacency characterization in `factorGraph S K I hKI`. -/
theorem factorGraph_adj_iff (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : V) :
    (factorGraph S K I hKI).Adj u v ↔
      u ∈ I ∧ v ∈ I ∧
        (S.neighborSet u \ S.neighborSet v).Nonempty ∧
        (S.neighborSet v \ S.neighborSet u).Nonempty := by
  constructor
  · rintro ⟨sw, hsw⟩
    rw [isLink_factorGraph_iff] at hsw
    rcases hsw with ⟨hu, hv, _, x, hx, y, hy, _⟩
    exact ⟨hu, hv, ⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨hu, hv, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have huv : u ≠ v := fun h ↦ by subst h; exact hx.2 hx.1
    exact ⟨TwoSwitch.mkSwitch u x v y, hu, hv, huv, x, hx, y, hy, rfl⟩

/-- Two vertices are adjacent in `factorGraph S K I hKI` iff `0 < σ_{uv}`. -/
theorem factorGraph_adj_iff_sigma_pos [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : V) :
    (factorGraph S K I hKI).Adj u v ↔ 0 < sigma S K I hKI u v := by
  rw [sigma_def, Graph.edgeMultiplicity_def, Set.ncard_pos (Set.toFinite _)]
  simp only [Set.Nonempty, Graph.mem_linkEdgeSet_iff, Graph.Adj]

/-- Two vertices are adjacent in `factorGraph S K I hKI` iff `σ_{uv} ≠ 0`. -/
theorem factorGraph_adj_iff_sigma_ne_zero [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : V) :
    (factorGraph S K I hKI).Adj u v ↔ sigma S K I hKI u v ≠ 0 := by
  rw [factorGraph_adj_iff_sigma_pos, Nat.pos_iff_ne_zero]

/-- Adjacency in `factorSimpleGraph S K I hKI` matches adjacency in `factorGraph S K I hKI`. -/
@[simp]
theorem factorSimpleGraph_adj_iff (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : ↑I) :
    (factorSimpleGraph S K I hKI).Adj u v ↔ (factorGraph S K I hKI).Adj u.1 v.1 :=
  (factorGraph S K I hKI).toSimpleGraph_adj_iff u v

/-- Two vertices in `↑I` are adjacent in `factorSimpleGraph` iff `0 < σ_{uv}`. -/
theorem factorSimpleGraph_adj_iff_sigma_pos [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : ↑I) :
    (factorSimpleGraph S K I hKI).Adj u v ↔ 0 < sigma S K I hKI u.1 v.1 := by
  rw [factorSimpleGraph_adj_iff, factorGraph_adj_iff_sigma_pos]

/-- Two vertices in `↑I` are adjacent in `factorSimpleGraph` iff `σ_{uv} ≠ 0`. -/
theorem factorSimpleGraph_adj_iff_sigma_ne_zero [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : ↑I) :
    (factorSimpleGraph S K I hKI).Adj u v ↔ sigma S K I hKI u.1 v.1 ≠ 0 := by
  rw [factorSimpleGraph_adj_iff, factorGraph_adj_iff_sigma_ne_zero]

/-- Non-adjacency in `factorSimpleGraph` is equivalent to `σ_{uv} = 0`. -/
theorem not_factorSimpleGraph_adj_iff_sigma_eq_zero [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (u v : ↑I) :
    ¬ (factorSimpleGraph S K I hKI).Adj u v ↔ sigma S K I hKI u.1 v.1 = 0 := by
  rw [factorSimpleGraph_adj_iff_sigma_ne_zero, not_ne_iff]

/-- Vanishing of `σ_{uv}` for `u, v ∈ I` means one neighborhood is contained in the other. -/
theorem sigma_eq_zero_iff_subset_or_subset_of_finite (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (hfinu : (S.neighborSet u).Finite) (hfinv : (S.neighborSet v).Finite) :
    sigma S K I hKI u v = 0 ↔
      S.neighborSet u ⊆ S.neighborSet v ∨ S.neighborSet v ⊆ S.neighborSet u := by
  rw [sigma_eq_ncard_sdiff_mul S K I hKI hu hv, mul_eq_zero,
    Set.ncard_eq_zero hfinu.sdiff, Set.ncard_eq_zero hfinv.sdiff,
    Set.sdiff_eq_empty, Set.sdiff_eq_empty]

/-- Vanishing of `σ_{uv}` on a finite graph means one neighborhood is contained in the other. -/
theorem sigma_eq_zero_iff_subset_or_subset [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I) :
    sigma S K I hKI u v = 0 ↔
      S.neighborSet u ⊆ S.neighborSet v ∨ S.neighborSet v ⊆ S.neighborSet u :=
  sigma_eq_zero_iff_subset_or_subset_of_finite S K I hKI hu hv (Set.toFinite _) (Set.toFinite _)

/-- Non-adjacency in `factorSimpleGraph` means one neighborhood in `S` contains the other. -/
theorem not_factorSimpleGraph_adj_iff_subset_or_subset [Finite V] (S : SimpleGraph V)
    (K I : Set V) (hKI : S.IsSplitPartition K I) (u v : ↑I) :
    ¬ (factorSimpleGraph S K I hKI).Adj u v ↔
      S.neighborSet u.1 ⊆ S.neighborSet v.1 ∨ S.neighborSet v.1 ⊆ S.neighborSet u.1 := by
  rw [not_factorSimpleGraph_adj_iff_sigma_eq_zero,
    sigma_eq_zero_iff_subset_or_subset S K I hKI u.2 v.2]

/-- `σ_{uv} = 0` and `d_S(v) ≤ d_S(u)` hold if and only if `N_S(v) ⊆ N_S(u)`. -/
theorem sigma_eq_zero_and_degree_le_iff (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V}
    [Fintype (S.neighborSet u)] [Fintype (S.neighborSet v)]
    (hu : u ∈ I) (hv : v ∈ I) :
    sigma S K I hKI u v = 0 ∧ S.degree v ≤ S.degree u ↔ S.neighborSet v ⊆ S.neighborSet u := by
  have hfinu : (S.neighborSet u).Finite := Set.toFinite _
  have hfinv : (S.neighborSet v).Finite := Set.toFinite _
  constructor
  · rintro ⟨hσ, hdeg⟩
    rcases (sigma_eq_zero_iff_subset_or_subset_of_finite S K I hKI hu hv hfinu hfinv).mp hσ with
      hsub | hsub
    · have hcard : (S.neighborSet v).ncard ≤ (S.neighborSet u).ncard := by
        simpa [S.ncard_neighborSet] using hdeg
      exact (Set.eq_of_subset_of_ncard_le hsub hcard hfinv).superset
    · exact hsub
  · intro hsub
    refine ⟨(sigma_eq_zero_iff_subset_or_subset_of_finite S K I hKI hu hv hfinu hfinv).mpr
      (Or.inr hsub), ?_⟩
    rw [← S.ncard_neighborSet v, ← S.ncard_neighborSet u]
    exact Set.ncard_le_ncard hsub hfinu

/-- Non-adjacency in `factorSimpleGraph` together with `d_S(v) ≤ d_S(u)` is equivalent to
`N_S(v) ⊆ N_S(u)`. -/
theorem not_factorSimpleGraph_adj_and_degree_le_iff [Finite V] (S : SimpleGraph V)
    (K I : Set V) (hKI : S.IsSplitPartition K I) (u v : ↑I)
    [Fintype (S.neighborSet u.1)] [Fintype (S.neighborSet v.1)] :
    ¬ (factorSimpleGraph S K I hKI).Adj u v ∧ S.degree v.1 ≤ S.degree u.1 ↔
      S.neighborSet v.1 ⊆ S.neighborSet u.1 := by
  rw [not_factorSimpleGraph_adj_iff_sigma_eq_zero]
  exact sigma_eq_zero_and_degree_le_iff S K I hKI u.2 v.2

/-- `σ_{uv} = 0` and `d_S(u) = d_S(v)` hold if and only if `N_S(u) = N_S(v)`. -/
theorem sigma_eq_zero_and_degree_eq_iff (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V}
    [Fintype (S.neighborSet u)] [Fintype (S.neighborSet v)]
    (hu : u ∈ I) (hv : v ∈ I) :
    sigma S K I hKI u v = 0 ∧ S.degree u = S.degree v ↔ S.neighborSet u = S.neighborSet v := by
  constructor
  · rintro ⟨hσ, hdeg⟩
    have hvu : S.neighborSet v ⊆ S.neighborSet u :=
      (sigma_eq_zero_and_degree_le_iff S K I hKI hu hv).mp ⟨hσ, hdeg.ge⟩
    have huv : S.neighborSet u ⊆ S.neighborSet v :=
      (sigma_eq_zero_and_degree_le_iff S K I hKI hv hu).mp
        ⟨(sigma_symm S K I hKI u v).symm.trans hσ, hdeg.le⟩
    exact Set.Subset.antisymm huv hvu
  · intro hN
    have h1 := (sigma_eq_zero_and_degree_le_iff S K I hKI hu hv).mpr hN.superset
    have h2 := (sigma_eq_zero_and_degree_le_iff S K I hKI hv hu).mpr hN.subset
    exact ⟨h1.1, le_antisymm h2.2 h1.2⟩

/-- Vertices in `I` with identical neighborhoods in `S` have the same adjacent vertices in
`factorGraph S K I hKI`. -/
theorem factorGraph_adj_iff_of_neighborSet_eq (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (hN : S.neighborSet u = S.neighborSet v) (w : V) :
    (factorGraph S K I hKI).Adj u w ↔ (factorGraph S K I hKI).Adj v w := by
  simp only [factorGraph_adj_iff, hu, hv, hN, true_and]

/-- Vertices in `I` with identical neighborhoods in `S` have identical multiplicities in
`factorGraph S K I hKI`. -/
theorem sigma_eq_of_neighborSet_eq (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (hN : S.neighborSet u = S.neighborSet v) (w : V) :
    sigma S K I hKI u w = sigma S K I hKI v w := by
  by_cases hw : w ∈ I
  · rw [sigma_eq_ncard_sdiff_mul S K I hKI hu hw, sigma_eq_ncard_sdiff_mul S K I hKI hv hw, hN]
  · rw [sigma_eq_zero_of_notMem_right S K I hKI hw,
      sigma_eq_zero_of_notMem_right S K I hKI hw]

/-- Vertices in `↑I` with identical neighborhoods in `S` have the same neighbor set in
`factorSimpleGraph S K I hKI`. -/
theorem factorSimpleGraph_neighborSet_eq_of_neighborSet_eq (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : ↑I} (hN : S.neighborSet u.1 = S.neighborSet v.1) :
    (factorSimpleGraph S K I hKI).neighborSet u =
      (factorSimpleGraph S K I hKI).neighborSet v := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, factorSimpleGraph_adj_iff]
  exact factorGraph_adj_iff_of_neighborSet_eq S K I hKI u.2 v.2 hN w.1

/-- If `σ_{uv} = 1`, then `|N_S(u) \ N_S(v)| = 1` and `|N_S(v) \ N_S(u)| = 1`. -/
theorem ncard_sdiff_eq_one_of_sigma_eq_one (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (hσ : sigma S K I hKI u v = 1) :
    (S.neighborSet u \ S.neighborSet v).ncard = 1 ∧
      (S.neighborSet v \ S.neighborSet u).ncard = 1 := by
  rw [sigma_eq_ncard_sdiff_mul S K I hKI hu hv] at hσ
  exact mul_eq_one.mp hσ

/-- If `σ_{uv} = 1`, then `d_S(u) = d_S(v)` and `|N_S(u) \ N_S(v)| = |N_S(v) \ N_S(u)| = 1`. -/
theorem degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {u v : V}
    [Fintype (S.neighborSet u)] [Fintype (S.neighborSet v)]
    (hu : u ∈ I) (hv : v ∈ I) (hσ : sigma S K I hKI u v = 1) :
    S.degree u = S.degree v ∧
      (S.neighborSet u \ S.neighborSet v).ncard = 1 ∧
      (S.neighborSet v \ S.neighborSet u).ncard = 1 := by
  obtain ⟨huv, hvu⟩ := ncard_sdiff_eq_one_of_sigma_eq_one S K I hKI hu hv hσ
  have huv' := huv
  have hvu' := hvu
  rw [ncard_sdiff_neighborSet_eq_degree_sub_eta S u v] at huv'
  rw [ncard_sdiff_neighborSet_eq_degree_sub_eta S v u, eta_symm S v u] at hvu'
  have hle_u := eta_le_degree_left S u v
  have hle_v := eta_le_degree_right S u v
  exact ⟨by omega, huv, hvu⟩

end MultiplicityFormula

section MultiplicitySumBound

variable {V : Type*}

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private noncomputable def ambientPairSigma (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y ↦ sigma S K I hKI x y, fun x y ↦ sigma_symm S K I hKI x y⟩

private def ambientPairLinkEdgeSet (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) : Sym2 V → Set (TwoSwitch V) :=
  Sym2.lift ⟨fun x y ↦ (factorGraph S K I hKI).linkEdgeSet x y,
    fun x y ↦ (factorGraph S K I hKI).linkEdgeSet_symm x y⟩

private lemma ambientPairLinkEdgeSet_subset (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (p : Sym2 V) :
    ambientPairLinkEdgeSet S K I hKI p ⊆ E(factorGraph S K I hKI) := by
  induction p using Sym2.inductionOn with
  | _ x y => exact (factorGraph S K I hKI).linkEdgeSet_subset_edgeSet x y

private lemma ambientPairLinkEdgeSet_disjoint (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {p q : Sym2 V} (hpq : p ≠ q) :
    Disjoint (ambientPairLinkEdgeSet S K I hKI p) (ambientPairLinkEdgeSet S K I hKI q) := by
  induction p using Sym2.inductionOn with
  | _ x₁ y₁ =>
    induction q using Sym2.inductionOn with
    | _ x₂ y₂ =>
      rw [Set.disjoint_left]
      intro sw h1 h2
      rw [ambientPairLinkEdgeSet, Sym2.lift_mk, Graph.mem_linkEdgeSet_iff] at h1 h2
      exact hpq ((h1.isLink_iff_sym2_eq).mp h2)

private lemma sum_ambientPairSigma_le_twoSwitchDegree [Finite V] (S : SimpleGraph V)
    (K I : Set V) (hKI : S.IsSplitPartition K I) (T : Finset (Sym2 V)) :
    ∑ p ∈ T, ambientPairSigma S K I hKI p ≤ twoSwitchDegree S := by
  have hEq : ∀ p, (ambientPairLinkEdgeSet S K I hKI p).ncard =
      ambientPairSigma S K I hKI p := by
    intro p
    induction p using Sym2.inductionOn with
    | _ x y =>
      rw [ambientPairLinkEdgeSet, ambientPairSigma, Sym2.lift_mk, Sym2.lift_mk,
        ← Graph.edgeMultiplicity_def, ← sigma_def]
  have hsub : (⋃ p ∈ T, ambientPairLinkEdgeSet S K I hKI p) ⊆ E(factorGraph S K I hKI) :=
    Set.iUnion₂_subset fun p _ ↦ ambientPairLinkEdgeSet_subset S K I hKI p
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_biUnion_finset T _ (fun p _ q _ hpq ↦ ambientPairLinkEdgeSet_disjoint S K I hKI hpq)
    (fun _ _ ↦ Set.toFinite _), edgeSet_factorGraph_ncard_eq_twoSwitchDegree] at hle
  simpa only [hEq] using hle

/-- Edge multiplicity lifted to unordered pairs `Sym2 ↑I`. -/
noncomputable def pairSigma (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) : Sym2 ↑I → ℕ :=
  Sym2.lift ⟨fun u v ↦ sigma S K I hKI u.1 v.1, fun u v ↦ sigma_symm S K I hKI u.1 v.1⟩

/-- Evaluation of `pairSigma` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
theorem pairSigma_mk (S : SimpleGraph V) (K I : Set V) (hKI : S.IsSplitPartition K I)
    (u v : ↑I) :
    pairSigma S K I hKI s(u, v) = sigma S K I hKI u.1 v.1 := rfl

private theorem pairSigma_eq_ambient (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (p : Sym2 ↑I) :
    pairSigma S K I hKI p = ambientPairSigma S K I hKI (p.map Subtype.val) := by
  induction p using Sym2.inductionOn with
  | _ u v => rfl

/-- Summing `pairSigma` over any finite set of unordered pairs in `I` is at most
`twoSwitchDegree S`. -/
theorem sum_pairSigma_le_twoSwitchDegree [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (T : Finset (Sym2 ↑I)) :
    ∑ p ∈ T, pairSigma S K I hKI p ≤ twoSwitchDegree S := by
  classical
  have hinj : (Sym2.map (Subtype.val : ↑I → V)).Injective :=
    Sym2.map.injective Subtype.coe_injective
  have hsum : ∑ p ∈ T, pairSigma S K I hKI p =
      ∑ q ∈ T.image (Sym2.map (Subtype.val : ↑I → V)), ambientPairSigma S K I hKI q := by
    rw [Finset.sum_image (fun p _ q _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun p _ ↦ pairSigma_eq_ambient S K I hKI p
  rw [hsum]
  exact sum_ambientPairSigma_le_twoSwitchDegree S K I hKI _

/-- Summing `σ_{u_i, v_i}` over an indexed family of pairwise distinct unordered pairs in `I`
is at most `twoSwitchDegree S`. -/
theorem sum_sigma_le_twoSwitchDegree [Finite V] {ι : Type*} (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) (s : Finset ι) (u v : ι → ↑I)
    (hinj : Set.InjOn (fun i ↦ s(u i, v i)) (s : Set ι)) :
    ∑ i ∈ s, sigma S K I hKI (u i).1 (v i).1 ≤ twoSwitchDegree S := by
  classical
  have hsum : ∑ i ∈ s, sigma S K I hKI (u i).1 (v i).1 =
      ∑ p ∈ s.image (fun i ↦ s(u i, v i)), pairSigma S K I hKI p := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hsum]
  exact sum_pairSigma_le_twoSwitchDegree S K I hKI _

/-- Ambient-vertex form of `sum_sigma_le_twoSwitchDegree`. -/
theorem sum_sigma_ambient_le_twoSwitchDegree [Finite V] {ι : Type*} (S : SimpleGraph V)
    (K I : Set V) (hKI : S.IsSplitPartition K I) (s : Finset ι) (u v : ι → V)
    (hinj : Set.InjOn (fun i ↦ s(u i, v i)) (s : Set ι)) :
    ∑ i ∈ s, sigma S K I hKI (u i) (v i) ≤ twoSwitchDegree S := by
  classical
  have hsum : ∑ i ∈ s, sigma S K I hKI (u i) (v i) =
      ∑ p ∈ s.image (fun i ↦ s(u i, v i)), ambientPairSigma S K I hKI p := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hsum]
  exact sum_ambientPairSigma_le_twoSwitchDegree S K I hKI _

/-- The 2-switch degree of `(S, K, I)` equals the sum of `pairSigma` over all unordered pairs
in `I`. -/
theorem twoSwitchDegree_eq_sum_pairSigma [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) [Fintype (Sym2 ↑I)] :
    twoSwitchDegree S = ∑ p : Sym2 ↑I, pairSigma S K I hKI p := by
  have hcov : E(factorGraph S K I hKI) =
      ⋃ p ∈ (Finset.univ : Finset (Sym2 ↑I)),
        ambientPairLinkEdgeSet S K I hKI (p.map Subtype.val) := by
    ext sw
    constructor
    · intro hsw
      obtain ⟨u, v, huv⟩ := (factorGraph S K I hKI).exists_isLink_of_mem_edgeSet hsw
      have hu : u ∈ I := huv.left_mem
      have hv : v ∈ I := huv.right_mem
      refine Set.mem_iUnion₂.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_univ _, ?_⟩
      simpa [ambientPairLinkEdgeSet] using huv
    · intro hsw
      obtain ⟨p, -, hp⟩ := Set.mem_iUnion₂.mp hsw
      exact ambientPairLinkEdgeSet_subset S K I hKI (p.map Subtype.val) hp
  have hinj : (Sym2.map (Subtype.val : ↑I → V)).Injective :=
    Sym2.map.injective Subtype.coe_injective
  rw [← edgeSet_factorGraph_ncard_eq_twoSwitchDegree S K I hKI, hcov, ncard_biUnion_finset]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pairSigma_eq_ambient]
    induction p using Sym2.inductionOn with
    | _ u v =>
      rw [ambientPairLinkEdgeSet, ambientPairSigma, Sym2.map_mk, Sym2.lift_mk, Sym2.lift_mk,
        ← Graph.edgeMultiplicity_def, ← sigma_def]
  · intro p _ q _ hpq
    exact ambientPairLinkEdgeSet_disjoint S K I hKI (hinj.ne hpq)
  · intro _ _
    exact Set.toFinite _

end MultiplicitySumBound

section NonVacuityWitness

/-- On `pathGraph 4` with split partition `({1, 2}, {0, 3})`, the factor-graph multiplicity
between `0` and `3` is `1`. -/
theorem sigma_pathGraph_four_zero_three :
    sigma (SimpleGraph.pathGraph 4) ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4))
      SimpleGraph.isSplitPartition_pathGraph_four 0 3 = 1 := by
  rw [sigma_eq_ncard_sdiff_mul (SimpleGraph.pathGraph 4) ({1, 2} : Set (Fin 4))
    ({0, 3} : Set (Fin 4)) SimpleGraph.isSplitPartition_pathGraph_four (by simp) (by simp)]
  have hs03 : (SimpleGraph.pathGraph 4).neighborSet 0 \
      (SimpleGraph.pathGraph 4).neighborSet 3 = {1} := by
    ext x
    fin_cases x <;> simp [SimpleGraph.pathGraph_adj]
  have hs30 : (SimpleGraph.pathGraph 4).neighborSet 3 \
      (SimpleGraph.pathGraph 4).neighborSet 0 = {2} := by
    ext x
    fin_cases x <;> simp [SimpleGraph.pathGraph_adj]
  rw [hs03, hs30, Set.ncard_singleton, Set.ncard_singleton, mul_one]

/-- The unique valid 2-switch of `pathGraph 4` is `TwoSwitch.mkSwitch 0 1 3 2`. -/
theorem edgeSet_factorGraph_pathGraph_four :
    E(factorGraph (SimpleGraph.pathGraph 4) ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4))
      SimpleGraph.isSplitPartition_pathGraph_four) =
      {TwoSwitch.mkSwitch (0 : Fin 4) 1 3 2} := by
  let Φ := factorGraph (SimpleGraph.pathGraph 4) ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4))
    SimpleGraph.isSplitPartition_pathGraph_four
  have hlink : E(Φ) = Φ.linkEdgeSet 0 3 := by
    refine Set.Subset.antisymm (fun sw hsw ↦ ?_) (Φ.linkEdgeSet_subset_edgeSet 0 3)
    obtain ⟨u, v, huv⟩ := Φ.exists_isLink_of_mem_edgeSet hsw
    have hu : u ∈ ({0, 3} : Set (Fin 4)) := huv.left_mem
    have hv : v ∈ ({0, 3} : Set (Fin 4)) := huv.right_mem
    have hne : u ≠ v := by
      rw [isLink_factorGraph_iff] at huv
      exact huv.2.2.1
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact (Graph.mem_linkEdgeSet_iff _ _ _ _).mpr huv
    · exact (Graph.mem_linkEdgeSet_iff _ _ _ _).mpr huv.symm
    · exact absurd rfl hne
  rw [hlink]
  ext sw
  rw [Graph.mem_linkEdgeSet_iff, isLink_factorGraph_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ne_eq,
    Fin.reduceEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx1 : x = 1 := by
      fin_cases x <;> simp_all [SimpleGraph.pathGraph_adj]
    have hy2 : y = 2 := by
      fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]
    subst hx1 hy2
    rfl
  · rintro rfl
    exact ⟨1, by simp [SimpleGraph.pathGraph_adj], 2, by simp [SimpleGraph.pathGraph_adj], rfl⟩

/-- The 4-vertex path graph `pathGraph 4` has 2-switch degree `1`. -/
theorem twoSwitchDegree_pathGraph_four : twoSwitchDegree (SimpleGraph.pathGraph 4) = 1 := by
  rw [← edgeSet_factorGraph_ncard_eq_twoSwitchDegree (SimpleGraph.pathGraph 4)
    ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) SimpleGraph.isSplitPartition_pathGraph_four,
    edgeSet_factorGraph_pathGraph_four, Set.ncard_singleton]

end NonVacuityWitness

end Papers.arxiv_2603_14061
