module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Saraswati Girish Nanoti, "On
   Eternal Connected Vertex Cover", arXiv:2609.39103, https://arxiv.org/abs/2609.39103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2609_39103.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Structural Criterion and Forest Characterization for Eternal Connected Vertex Cover

Sharp edge-counting lower bound for the connected vertex cover number on graphs of minimum degree
at least two, the tight counting class $\mathcal{F}$ (`InTightClass`), the diamond-graph separation
witnessing that membership in $\mathcal{F}$ alone does not force eternal equality, the three-way
characterization of $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$ within $\mathcal{F}$ together with
eternal winning for all minimum connected vertex covers, the explicit tree-cover corollary, and the
recognition criterion characterizing $\mathcal{F}$ by acyclicity of the subgraph induced by vertices
of degree at least three, formalized under standard Lean axioms.

## Main declarations

- **Tight counting bound and class $\mathcal{F}$**:
  `Papers.arxiv_2609_39103.InTightClass`,
  `Papers.arxiv_2609_39103.inTightClass_def`,
  `Papers.arxiv_2609_39103.inTightClass_iff`,
  `Papers.arxiv_2609_39103.Iso.inTightClass_iff`,
  `Papers.arxiv_2609_39103.two_mul_card_sub_edges_sub_one_le_cvc`,
  `Papers.arxiv_2609_39103.two_mul_natCard_le_cvc_add_edgeSet_ncard_add_one`,
  `Papers.arxiv_2609_39103.cvc_eq_tight_bound_iff`,
  `Papers.arxiv_2609_39103.inTightClass_iff_exists_isTree_cover`,
  `Papers.arxiv_2609_39103.InTightClass.isTree_and_compl_degree_two`,
  `IsConnectedVertexCover.isMinConnectedVertexCover_of_isTree_of_compl_degree_two`.
- **Diamond graph benchmark ($K_4 - e$)**:
  `Papers.arxiv_2609_39103.diamondGraph`,
  `Papers.arxiv_2609_39103.inTightClass_diamondGraph`,
  `Papers.arxiv_2609_39103.cvc_diamondGraph`,
  `Papers.arxiv_2609_39103.isMinConnectedVertexCover_diamondGraph_iff`,
  `Papers.arxiv_2609_39103.ecvc_diamondGraph`,
  `Papers.arxiv_2609_39103.ecvc_ne_cvc_diamondGraph`.
- **Characterization of eternal equality in $\mathcal{F}$ and tree-cover corollary**:
  `Papers.arxiv_2609_39103.InTightClass.ecvc_eq_cvc_tfae`,
  `Papers.arxiv_2609_39103.InTightClass.ecvc_eq_cvc_iff_forall_mem_isMinConnectedVertexCover`,
  `Papers.arxiv_2609_39103.InTightClass.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two`,
  `Papers.arxiv_2609_39103.InTightClass.isEternallyWinning_of_isMinConnectedVertexCover`,
  `Papers.arxiv_2609_39103.ecvc_eq_cvc_of_isTree_cover`.
- **High-degree forest recognition test**:
  `Papers.arxiv_2609_39103.inTightClass_iff_induce_three_le_isAcyclic`.

## Source correspondence

Corresponds to `main.tex`, Section `sec:structural-criterion`
(lines 1125–1342):
- Lemma `counting-bound` and inequality `cvc-lower-bound` (lines 1144–1180): `InTightClass`,
  `two_mul_card_sub_edges_sub_one_le_cvc`, `cvc_eq_tight_bound_iff`,
  `inTightClass_iff_exists_isTree_cover`, `InTightClass.isTree_and_compl_degree_two`,
  `IsConnectedVertexCover.isMinConnectedVertexCover_of_isTree_of_compl_degree_two`.
- Diamond example $K_4 - e$ (lines 1183–1188): `diamondGraph`, `inTightClass_diamondGraph`,
  `cvc_diamondGraph`, `ecvc_diamondGraph`, `ecvc_ne_cvc_diamondGraph`.
- Theorem `thm:equality-F` (lines 1196–1266): `InTightClass.ecvc_eq_cvc_tfae`,
  `InTightClass.ecvc_eq_cvc_iff_forall_mem_isMinConnectedVertexCover`,
  `InTightClass.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two`,
  `InTightClass.isEternallyWinning_of_isMinConnectedVertexCover`.
- Corollary `tree-cover-condition` (lines 1272–1286): `ecvc_eq_cvc_of_isTree_cover`.
- Proposition `prop:forest-test` (lines 1297–1336):
  `inTightClass_iff_induce_three_le_isAcyclic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39103

/-! ### 1. Tight Counting Class $\mathcal{F}$ and Sharp Lower Bound -/

/-- The tight counting class $\mathcal{F}$: connected graphs of minimum degree at least two that
attain the edge-counting lower bound $\mathrm{cvc}(G) = 2|V(G)| - |E(G)| - 1$. Stated in `ℤ` so
subtraction never truncates when $|E(G)| \ge 2|V(G)|$. -/
def InTightClass {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧
    (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1

theorem inTightClass_def {V : Type*} (G : SimpleGraph V) :
    InTightClass G =
      (G.Connected ∧
        (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧
        (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1) :=
  rfl

@[simp, grind =]
theorem inTightClass_iff {V : Type*} {G : SimpleGraph V} :
    InTightClass G ↔
      G.Connected ∧
        (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧
        (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 :=
  Iff.rfl

theorem InTightClass.connected {V : Type*} {G : SimpleGraph V} (h : InTightClass G) :
    G.Connected :=
  h.1

theorem InTightClass.two_le_ncard_neighborSet {V : Type*} {G : SimpleGraph V}
    (h : InTightClass G) (v : V) :
    2 ≤ (G.neighborSet v).ncard :=
  h.2.1 v

theorem InTightClass.cvc_eq {V : Type*} {G : SimpleGraph V} (h : InTightClass G) :
    (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 :=
  h.2.2

private theorem three_le_natCard_of_min_deg_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    3 ≤ Nat.card V := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hv₀ : v₀ ∉ G.neighborSet v₀ := fun h ↦ G.loopless.irrefl v₀ h
  have hle : (insert v₀ (G.neighborSet v₀)).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [Set.ncard_insert_of_notMem hv₀, Set.ncard_univ] at hle
  have h2 := hdeg v₀
  omega

/-- Every finite graph in the tight counting class $\mathcal{F}$ has at least three vertices. -/
theorem InTightClass.three_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : InTightClass G) :
    3 ≤ Nat.card V :=
  three_le_natCard_of_min_deg_two h.connected h.two_le_ncard_neighborSet

private theorem ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  have hEq : φ '' G.neighborSet v = H.neighborSet (φ v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    refine ⟨fun ⟨u, hu, hφu⟩ ↦ hφu ▸ φ.map_rel_iff.mpr hu, fun hw ↦ ?_⟩
    exact ⟨φ.symm w, φ.map_rel_iff.mp (by simpa using hw), φ.apply_symm_apply w⟩
  rw [← hEq, Set.ncard_image_of_injective _ φ.injective]

private theorem ncard_edgeSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have hEq : Sym2.map φ '' G.edgeSet = H.edgeSet := by
    ext e
    simp only [Set.mem_image]
    refine ⟨fun ⟨e₀, he₀, hmap⟩ ↦ ?_, fun he ↦ ?_⟩
    · subst hmap
      induction e₀ using Sym2.ind with
      | _ a b => exact φ.map_rel_iff.mpr he₀
    · refine ⟨e.map φ.symm, ?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact φ.symm.map_rel_iff.mpr he
      · induction e using Sym2.ind with
        | _ a b => simp
  rw [← hEq, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

/-- Graph isomorphisms preserve membership in the tight counting class $\mathcal{F}$. -/
theorem Iso.inTightClass_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    InTightClass G ↔ InTightClass H := by
  rw [inTightClass_def, inTightClass_def, φ.connected_iff, Iso.cvc_eq φ,
    Nat.card_congr φ.toEquiv, ncard_edgeSet_iso φ]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have h' := h (φ.symm w)
    rwa [ncard_neighborSet_iso φ (φ.symm w), φ.apply_symm_apply] at h'
  · rw [ncard_neighborSet_iso φ v]
    exact h (φ v)

/-- Edge decomposition for a vertex cover `C`: the edges of `G` partition into the edges of
`G.induce C` and the incident edges of each vertex in `Cᶜ`. -/
private theorem edgeSet_ncard_eq_induce_add_sum_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Set V} (hvc : G.IsVertexCover C)
    {I : Finset V} (hI : ∀ v : V, v ∈ I ↔ v ∉ C) :
    G.edgeSet.ncard =
      (G.induce C).edgeSet.ncard + ∑ v ∈ I, (G.neighborSet v).ncard := by
  let _ := Fintype.ofFinite V
  classical
  let E_in : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C)
  let E_out : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ¬∀ x ∈ e, x ∈ C)
  have hsplit : G.edgeFinset.card = E_in.card + E_out.card :=
    (Finset.card_filter_add_card_filter_not (fun e ↦ ∀ x ∈ e, x ∈ C)).symm
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
  have hin : (G.induce C).edgeSet.ncard = E_in.card := by
    have hEq : Sym2.map (Subtype.val : ↥C → V) '' (G.induce C).edgeSet = (E_in : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, E_in, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨fun ⟨e₀, he₀, hmap⟩ ↦ ?_, fun ⟨he, hall⟩ ↦ ?_⟩
      · subst hmap
        induction e₀ using Sym2.ind with
        | _ a b =>
          refine ⟨he₀, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact a.2
          · exact b.2
      · induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∈ C := hall a (Sym2.mem_mk_left a b)
          have hb : b ∈ C := hall b (Sym2.mem_mk_right a b)
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩
    rw [← Set.ncard_coe_finset, ← hEq,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)]
  let inc : V → Finset (Sym2 V) := fun v ↦ (G.neighborFinset v).image (fun u ↦ s(v, u))
  have hinc_card : ∀ v : V, (inc v).card = (G.neighborSet v).ncard := fun v ↦ by
    have hinj : Function.Injective (fun u : V ↦ s(v, u)) := by
      intro u₁ u₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset (G.neighborFinset v),
      SimpleGraph.coe_neighborFinset]
  have hbiU : I.biUnion inc = E_out := by
    ext e
    simp only [Finset.mem_biUnion, hI, inc, Finset.mem_image, SimpleGraph.mem_neighborFinset,
      E_out, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨v, hvNot, u, huv, he⟩ ↦ ?_, fun ⟨he, hnotall⟩ ↦ ?_⟩
    · subst he
      exact ⟨huv, fun hall ↦ hvNot (hall v (Sym2.mem_mk_left v u))⟩
    · induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        by_cases ha : a ∈ C
        · have hb : b ∉ C := fun hb ↦ hnotall fun x hx ↦ by
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
          exact ⟨b, hb, a, hab.symm, Sym2.eq_swap⟩
        · exact ⟨a, ha, b, hab, rfl⟩
  have hdisj : (I : Set V).PairwiseDisjoint inc := by
    intro v₁ hv₁ v₂ hv₂ hne
    have hv₁Not : v₁ ∉ C := (hI v₁).mp hv₁
    have hv₂Not : v₂ ∉ C := (hI v₂).mp hv₂
    change Disjoint (inc v₁) (inc v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [inc, Finset.mem_image, SimpleGraph.mem_neighborFinset] at he₁ he₂
    obtain ⟨u₁, hu₁, rfl⟩ := he₁
    obtain ⟨_, _, heq⟩ := he₂
    have hu₁C : u₁ ∈ C := (hvc hu₁).resolve_left hv₁Not
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hv₂Not hu₁C
  have hout : E_out.card = ∑ v ∈ I, (G.neighborSet v).ncard := by
    rw [← hbiU, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun v _ ↦ hinc_card v
  rw [hGcard, hsplit, hin, hout]

/-- Cover-level counting bound and equality characterization for any connected vertex cover `C` on
a finite graph of minimum degree at least two. -/
private theorem connectedVertexCover_counting_bound_and_eq_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {C : Set V} (hC : IsConnectedVertexCover G C) :
    2 * Nat.card V ≤ C.ncard + G.edgeSet.ncard + 1 ∧
      (2 * Nat.card V = C.ncard + G.edgeSet.ncard + 1 ↔
        (G.induce C).IsTree ∧ ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2) := by
  let _ := Fintype.ofFinite V
  classical
  let I : Finset V := Finset.univ.filter (· ∉ C)
  have hI : ∀ v : V, v ∈ I ↔ v ∉ C := fun v ↦ by simp [I]
  have hedge := edgeSet_ncard_eq_induce_add_sum_compl hC.isVertexCover hI
  have hIcard : I.card = Cᶜ.ncard := by
    have hcoe : (I : Set V) = Cᶜ := by
      ext x
      simp [I]
    rw [← Set.ncard_coe_finset, hcoe]
  have hpart : C.ncard + I.card = Nat.card V := by
    rw [hIcard, Set.ncard_add_ncard_compl]
  have hind_le : C.ncard ≤ (G.induce C).edgeSet.ncard + 1 :=
    hC.connected.card_vert_le_card_edgeSet_add_one
  have hsum_le : 2 * I.card ≤ ∑ v ∈ I, (G.neighborSet v).ncard := by
    calc
      2 * I.card = ∑ _v ∈ I, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ I, (G.neighborSet v).ncard := Finset.sum_le_sum fun v _ ↦ hdeg v
  have hmain_le : 2 * Nat.card V ≤ C.ncard + G.edgeSet.ncard + 1 := by
    omega
  refine ⟨hmain_le, ⟨fun heq ↦ ?_, fun ⟨htree, hcompl⟩ ↦ ?_⟩⟩
  · have hind_eq : (G.induce C).edgeSet.ncard + 1 = C.ncard := by omega
    have hsum_eq : ∑ v ∈ I, (G.neighborSet v).ncard = ∑ _v ∈ I, 2 := by
      have : ∑ _v ∈ I, 2 = 2 * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have htree : (G.induce C).IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hC.connected, hind_eq⟩
    have hall : ∀ v ∈ I, (G.neighborSet v).ncard = 2 := by
      have hiff := (Finset.sum_eq_sum_iff_of_le (s := I)
        (f := fun _ ↦ 2) (g := fun v ↦ (G.neighborSet v).ncard) (fun v _ ↦ hdeg v)).mp hsum_eq.symm
      exact fun v hv ↦ (hiff v hv).symm
    exact ⟨htree, fun v hv ↦ hall v ((hI v).mpr hv)⟩
  · have hind_eq : (G.induce C).edgeSet.ncard + 1 = C.ncard :=
      htree.ncard_edgeSet_add_one
    have hsum_eq : ∑ v ∈ I, (G.neighborSet v).ncard = 2 * I.card := by
      calc
        ∑ v ∈ I, (G.neighborSet v).ncard = ∑ _v ∈ I, 2 :=
          Finset.sum_congr rfl fun v hv ↦ hcompl v ((hI v).mp hv)
        _ = 2 * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- Subtraction-free `ℕ` form of the edge-counting lower bound: for any finite connected graph `G`
with minimum degree at least two, $2|V(G)| \le \mathrm{cvc}(G) + |E(G)| + 1$. -/
theorem two_mul_natCard_le_cvc_add_edgeSet_ncard_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    2 * Nat.card V ≤ cvc G + G.edgeSet.ncard + 1 := by
  obtain ⟨C, hC, hCcard⟩ := exists_isConnectedVertexCover_ncard_eq_cvc hconn
  rw [← hCcard]
  exact (connectedVertexCover_counting_bound_and_eq_iff hdeg hC).1

/-- Sharp edge-counting lower bound: every finite connected graph `G` of minimum degree at least
two satisfies $2|V(G)| - |E(G)| - 1 \le \mathrm{cvc}(G)$ in `ℤ`. -/
theorem two_mul_card_sub_edges_sub_one_le_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 ≤ (cvc G : ℤ) := by
  have h := two_mul_natCard_le_cvc_add_edgeSet_ncard_add_one hconn hdeg
  omega

/-- Equality in $\mathrm{cvc}(G) \ge 2|V(G)| - |E(G)| - 1$ holds on a finite connected graph of
minimum degree at least two if and only if `G` admits a connected vertex cover `C` whose induced
subgraph is a tree and whose complement consists entirely of degree-two vertices. -/
theorem cvc_eq_tight_bound_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 ↔
      ∃ C : Set V,
        IsConnectedVertexCover G C ∧
        (G.induce C).IsTree ∧
        ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2 := by
  refine ⟨fun heq ↦ ?_, fun ⟨C, hC, htree, hcompl⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hCcard⟩ := exists_isConnectedVertexCover_ncard_eq_cvc hconn
    have hnat : 2 * Nat.card V = C.ncard + G.edgeSet.ncard + 1 := by omega
    obtain ⟨htree, hcompl⟩ := (connectedVertexCover_counting_bound_and_eq_iff hdeg hC).2.mp hnat
    exact ⟨C, hC, htree, hcompl⟩
  · have hnat := (connectedVertexCover_counting_bound_and_eq_iff hdeg hC).2.mpr ⟨htree, hcompl⟩
    have hle1 : cvc G ≤ C.ncard := hC.cvc_le_ncard
    have hle2 := two_mul_card_sub_edges_sub_one_le_cvc hconn hdeg
    omega

/-- Structural characterization of the tight counting class $\mathcal{F}$ via existence of a
tree-inducing connected vertex cover whose complement has degree two in `G`. -/
theorem inTightClass_iff_exists_isTree_cover {V : Type*} [Finite V] {G : SimpleGraph V} :
    InTightClass G ↔
      G.Connected ∧
        (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧
        ∃ C : Set V,
          IsConnectedVertexCover G C ∧
          (G.induce C).IsTree ∧
          ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2 := by
  rw [inTightClass_iff]
  refine and_congr_right fun hconn ↦ and_congr_right fun hdeg ↦ ?_
  exact cvc_eq_tight_bound_iff hconn hdeg

/-- For any graph `G` in $\mathcal{F}$, every minimum connected vertex cover `C` induces a tree and
every vertex outside `C` has degree two in `G`. -/
theorem InTightClass.isTree_and_compl_degree_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : InTightClass G) {C : Set V} (hC : IsMinConnectedVertexCover G C) :
    (G.induce C).IsTree ∧ ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2 := by
  have hCcard : C.ncard = cvc G := hC.ncard_eq_cvc
  have hcvc_eq := hG.cvc_eq
  have hnat : 2 * Nat.card V = C.ncard + G.edgeSet.ncard + 1 := by omega
  exact (connectedVertexCover_counting_bound_and_eq_iff
    hG.two_le_ncard_neighborSet hC.isConnectedVertexCover).2.mp hnat

/-- Conversely, any connected vertex cover `C` inducing a tree whose omitted vertices all have
degree two attains the sharp lower bound, is a minimum connected vertex cover, and certifies
`InTightClass G`. -/
theorem IsConnectedVertexCover.isMinConnectedVertexCover_of_isTree_of_compl_degree_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {C : Set V} (hC : IsConnectedVertexCover G C) (htree : (G.induce C).IsTree)
    (hcompl : ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2) :
    IsMinConnectedVertexCover G C ∧
      InTightClass G ∧
      (C.ncard : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 := by
  have hnat := (connectedVertexCover_counting_bound_and_eq_iff hdeg hC).2.mpr ⟨htree, hcompl⟩
  have hle1 : cvc G ≤ C.ncard := hC.cvc_le_ncard
  have hle2 := two_mul_card_sub_edges_sub_one_le_cvc hconn hdeg
  have hCcard : C.ncard = cvc G := by omega
  have hCeq : (C.ncard : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 := by omega
  refine ⟨(isMinConnectedVertexCover_iff_ncard_eq_cvc hconn).mpr ⟨hC, hCcard⟩,
    ⟨hconn, hdeg, by omega⟩, hCeq⟩

/-! ### 2. Diamond Graph Benchmark ($K_4 - e$) -/

/-- The diamond graph $K_4 - e$ on `Fin 4`, obtained by deleting the edge `s(0, 3)` from the
complete graph on four vertices. -/
def diamondGraph : SimpleGraph (Fin 4) :=
  (SimpleGraph.completeGraph (Fin 4)).deleteEdges {s(0, 3)}

theorem diamondGraph_def :
    diamondGraph = (SimpleGraph.completeGraph (Fin 4)).deleteEdges {s(0, 3)} :=
  rfl

@[simp, grind =]
theorem diamondGraph_adj {u v : Fin 4} :
    diamondGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 3) := by
  simp [diamondGraph]

private theorem connected_diamondGraph : diamondGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun v ↦ ?_⟩
  fin_cases v
  · exact SimpleGraph.Adj.reachable (diamondGraph_adj.mpr (by decide))
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (diamondGraph_adj.mpr (by decide))
  · exact SimpleGraph.Adj.reachable (diamondGraph_adj.mpr (by decide))

private theorem neighborSet_diamondGraph_zero :
    diamondGraph.neighborSet 0 = ({1, 2} : Set (Fin 4)) := by
  ext v
  fin_cases v <;> simp [diamondGraph_adj]

private theorem neighborSet_diamondGraph_one :
    diamondGraph.neighborSet 1 = ({0, 2, 3} : Set (Fin 4)) := by
  ext v
  fin_cases v <;> simp [diamondGraph_adj]

private theorem neighborSet_diamondGraph_two :
    diamondGraph.neighborSet 2 = ({0, 1, 3} : Set (Fin 4)) := by
  ext v
  fin_cases v <;> simp [diamondGraph_adj]

private theorem neighborSet_diamondGraph_three :
    diamondGraph.neighborSet 3 = ({1, 2} : Set (Fin 4)) := by
  ext v
  fin_cases v <;> simp [diamondGraph_adj]

private theorem ncard_neighborSet_diamondGraph (v : Fin 4) :
    (diamondGraph.neighborSet v).ncard = if v = 1 ∨ v = 2 then 3 else 2 := by
  fin_cases v <;>
    simp [neighborSet_diamondGraph_zero, neighborSet_diamondGraph_one,
      neighborSet_diamondGraph_two, neighborSet_diamondGraph_three]

private theorem two_le_ncard_neighborSet_diamondGraph (v : Fin 4) :
    2 ≤ (diamondGraph.neighborSet v).ncard := by
  rw [ncard_neighborSet_diamondGraph]
  split_ifs <;> omega

private theorem isConnectedVertexCover_diamondGraph_pair :
    IsConnectedVertexCover diamondGraph ({1, 2} : Set (Fin 4)) := by
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [diamondGraph_adj]
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨1, by simp⟩, ?_⟩
    rintro ⟨v, hv⟩
    rcases hv with rfl | hv2
    · exact SimpleGraph.Reachable.rfl
    · rw [Set.mem_singleton_iff] at hv2
      subst hv2
      exact SimpleGraph.Adj.reachable (by simp [diamondGraph_adj])

private theorem isTree_induce_diamondGraph_pair :
    (diamondGraph.induce ({1, 2} : Set (Fin 4))).IsTree := by
  refine ⟨isConnectedVertexCover_diamondGraph_pair.connected, ?_⟩
  apply SimpleGraph.IsAcyclic.of_card_le_two
  have hcard : ({1, 2} : Set (Fin 4)).ncard = 2 := by simp
  rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, hcard]
  rfl

private theorem isMinConnectedVertexCover_diamondGraph_pair_and_tight :
    IsMinConnectedVertexCover diamondGraph ({1, 2} : Set (Fin 4)) ∧
      InTightClass diamondGraph := by
  obtain ⟨hmin, htight, _⟩ :=
    isConnectedVertexCover_diamondGraph_pair.isMinConnectedVertexCover_of_isTree_of_compl_degree_two
      connected_diamondGraph two_le_ncard_neighborSet_diamondGraph isTree_induce_diamondGraph_pair
      (fun v hv ↦ by
        fin_cases v
        · simpa using ncard_neighborSet_diamondGraph 0
        · simp at hv
        · simp at hv
        · simpa using ncard_neighborSet_diamondGraph 3)
  exact ⟨hmin, htight⟩

/-- The diamond graph $K_4 - e$ belongs to the tight counting class $\mathcal{F}$. -/
theorem inTightClass_diamondGraph : InTightClass diamondGraph :=
  isMinConnectedVertexCover_diamondGraph_pair_and_tight.2

/-- The connected vertex cover number of the diamond graph $K_4 - e$ is `2`. -/
theorem cvc_diamondGraph : cvc diamondGraph = 2 := by
  rw [← isMinConnectedVertexCover_diamondGraph_pair_and_tight.1.ncard_eq_cvc]
  simp

/-- The set `{1, 2}` of degree-three vertices is the unique minimum connected vertex cover of
`diamondGraph`. -/
theorem isMinConnectedVertexCover_diamondGraph_iff {C : Set (Fin 4)} :
    IsMinConnectedVertexCover diamondGraph C ↔ C = ({1, 2} : Set (Fin 4)) := by
  refine ⟨fun hC ↦ ?_, fun hEq ↦ hEq ▸ isMinConnectedVertexCover_diamondGraph_pair_and_tight.1⟩
  obtain ⟨_, hcompl⟩ := inTightClass_diamondGraph.isTree_and_compl_degree_two hC
  have h1 : (1 : Fin 4) ∈ C := by
    by_contra h1
    have hdeg1 := hcompl 1 h1
    rw [ncard_neighborSet_diamondGraph 1] at hdeg1
    simp at hdeg1
  have h2 : (2 : Fin 4) ∈ C := by
    by_contra h2
    have hdeg2 := hcompl 2 h2
    rw [ncard_neighborSet_diamondGraph 2] at hdeg2
    simp at hdeg2
  have hsub : ({1, 2} : Set (Fin 4)) ⊆ C := by
    rintro x (rfl | hx)
    · exact h1
    · exact (Set.mem_singleton_iff.mp hx) ▸ h2
  have hcard : C.ncard = 2 := hC.ncard_eq_cvc.trans cvc_diamondGraph
  have hpair : ({1, 2} : Set (Fin 4)).ncard = 2 := by simp
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega)).symm

/-- On the diamond graph $K_4 - e \in \mathcal{F}$, eternal equality fails:
$\mathrm{ecvc}(K_4 - e) \ne \mathrm{cvc}(K_4 - e)$. -/
theorem ecvc_ne_cvc_diamondGraph : ecvc diamondGraph ≠ cvc diamondGraph := by
  intro heq
  have hcard : 2 ≤ Nat.card (Fin 4) := by simp
  obtain ⟨S, hSmin, h0S⟩ :=
    exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc connected_diamondGraph hcard heq 0
  rw [isMinConnectedVertexCover_diamondGraph_iff] at hSmin
  subst hSmin
  simp at h0S

/-- The eternal connected vertex cover number of the diamond graph $K_4 - e$ is `3`. -/
theorem ecvc_diamondGraph : ecvc diamondGraph = 3 := by
  have hcard : 2 ≤ Nat.card (Fin 4) := by simp
  obtain ⟨hle1, hle2⟩ := cvc_le_ecvc_and_ecvc_le_cvc_add_one connected_diamondGraph hcard
  have hne := ecvc_ne_cvc_diamondGraph
  rw [cvc_diamondGraph] at hle1 hle2 hne
  omega

/-! ### 3. Characterizing Eternal Equality Within $\mathcal{F}$ -/

/-- A cycle in `G` cannot have all of its vertices in an acyclic induced subgraph `G.induce S`. -/
private theorem not_subset_support_of_isCycle_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hacyc : (G.induce S).IsAcyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hsub : ∀ x ∈ c.support, x ∈ S) : False := by
  let c' := c.induce S hsub
  have hmap : c'.map (SimpleGraph.Embedding.induce S).toHom = c :=
    SimpleGraph.Walk.map_induce c hsub
  have hc' : c'.IsCycle := SimpleGraph.Walk.IsCycle.of_map (hmap ▸ hc)
  exact hacyc c' hc'

/-- Implication `(2) → (3)` of the equality characterization in $\mathcal{F}$: if every vertex lies
in some minimum connected vertex cover, then every cycle of `G` contains at least two vertices of
degree two. -/
private theorem InTightClass.two_le_degree_two_on_isCycle_of_forall_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InTightClass G)
    (hmem : ∀ v : V, ∃ C : Set V, IsMinConnectedVertexCover G C ∧ v ∈ C)
    (u₀ : V) (c : G.Walk u₀ u₀) (hc : c.IsCycle) :
    2 ≤ {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}.ncard := by
  let D : Set V := {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}
  change 2 ≤ D.ncard
  by_contra hlt
  have hle1 : D.ncard ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos D.ncard with h0 | hpos
  · have hDempty : D = ∅ := (Set.ncard_eq_zero (s := D)).mp h0
    obtain ⟨C, hCmin, _⟩ := exists_isMinConnectedVertexCover_ncard_eq_cvc hG.connected
    obtain ⟨htree, hcompl⟩ := hG.isTree_and_compl_degree_two hCmin
    refine not_subset_support_of_isCycle_of_isAcyclic htree.isAcyclic hc fun x hx ↦ ?_
    by_contra hxC
    have hdeg2 : (G.neighborSet x).ncard = 2 := hcompl x hxC
    have hxD : x ∈ D := ⟨hx, hdeg2⟩
    rw [hDempty] at hxD
    exact hxD
  · have h1 : D.ncard = 1 := by omega
    obtain ⟨v, hvD⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨C, hCmin, hvC⟩ := hmem v
    obtain ⟨htree, hcompl⟩ := hG.isTree_and_compl_degree_two hCmin
    refine not_subset_support_of_isCycle_of_isAcyclic htree.isAcyclic hc fun x hx ↦ ?_
    by_cases hxv : x = v
    · exact hxv ▸ hvC
    · by_contra hxC
      have hxD : x ∈ D := ⟨hx, hcompl x hxC⟩
      rw [hvD, Set.mem_singleton_iff] at hxD
      exact hxv hxD

/-- Lift connectivity of `G.induce C` to a path in `G` whose support lies in `C`. -/
private theorem exists_isPath_subset_of_connected_induce {V : Type*} {G : SimpleGraph V}
    {C : Set V} (hconn : (G.induce C).Connected) {u w : V} (hu : u ∈ C) (hw : w ∈ C) :
    ∃ q : G.Walk u w, q.IsPath ∧ ∀ x ∈ q.support, x ∈ C := by
  obtain ⟨p₀, hp₀⟩ := hconn.exists_isPath ⟨u, hu⟩ ⟨w, hw⟩
  let emb : G.induce C ↪g G := SimpleGraph.Embedding.induce C
  let q : G.Walk u w := (p₀.map emb.toHom).copy rfl rfl
  refine ⟨q, (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp₀.map emb.injective), fun x hx ↦ ?_⟩
  change x ∈ ((p₀.map emb.toHom).copy rfl rfl).support at hx
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

/-- Any vertex `x ≠ z` on a path `p : G.Walk a z` inside `C` whose start `a` is adjacent to `v` is
reachable from `v` inside `G.induce (insert v C \ {z})`. -/
private theorem reachable_insert_sdiff_of_isPath_to_removed {V : Type*} {G : SimpleGraph V}
    {C : Set V} {v a z x : V} (hvC' : v ∈ insert v C \ {z}) (hva : G.Adj v a)
    {p : G.Walk a z} (hp : p.IsPath) (hp_supp : ∀ b ∈ p.support, b ∈ C)
    (hx : x ∈ p.support) (hxz : x ≠ z) :
    (G.induce (insert v C \ {z})).Reachable ⟨v, hvC'⟩ ⟨x, Or.inr (hp_supp x hx), hxz⟩ := by
  classical
  have haC : a ∈ C := hp_supp a p.start_mem_support
  have haz : a ≠ z := by
    intro haz
    subst haz
    have hnil : p.Nil := p.isPath_iff_nil.mp hp
    rw [SimpleGraph.Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hx
    exact hxz hx
  have haC' : a ∈ insert v C \ {z} := ⟨Or.inr haC, haz⟩
  have hz_not_seg : z ∉ (p.takeUntil x hx).support :=
    SimpleGraph.Walk.endpoint_notMem_support_takeUntil hp hx hxz.symm
  have hseg_C' : ∀ b ∈ (p.takeUntil x hx).support, b ∈ insert v C \ {z} := fun b hb ↦
    ⟨Or.inr (hp_supp b (p.support_takeUntil_subset_support hx hb)),
      fun hbz ↦ hz_not_seg (hbz ▸ hb)⟩
  have hva' : (G.induce (insert v C \ {z})).Adj ⟨v, hvC'⟩ ⟨a, haC'⟩ := hva
  exact hva'.reachable.trans ⟨(p.takeUntil x hx).induce (insert v C \ {z}) hseg_C'⟩

/-- Deleting a degree-two vertex `z ≠ v` on the fundamental cycle formed by `v` and the `u`–`w`
path `q` in `G.induce C` leaves `G.induce (insert v C \ {z})` connected. -/
private theorem connected_induce_insert_sdiff_of_cycle_vertex {V : Type*} {G : SimpleGraph V}
    {C : Set V} (hconn : (G.induce C).Connected) {u v w z : V}
    (huC : u ∈ C) (hvNot : v ∉ C) (huv : G.Adj u v) (hvw : G.Adj v w) (hzv : z ≠ v)
    {q : G.Walk u w} (hq : q.IsPath) (hq_supp : ∀ x ∈ q.support, x ∈ C) (hz_q : z ∈ q.support)
    (hz_nb : ∀ y : V, G.Adj z y → (y = v ∨ y ∈ q.support) ∧ y ≠ z) :
    (G.induce (insert v C \ {z})).Connected := by
  classical
  let C' : Set V := insert v C \ {z}
  have hvC' : v ∈ C' := ⟨Or.inl rfl, hzv.symm⟩
  have hreach_q : ∀ (x : V) (hx_q : x ∈ q.support) (hxz : x ≠ z),
      (G.induce C').Reachable ⟨v, hvC'⟩ ⟨x, Or.inr (hq_supp x hx_q), hxz⟩ := by
    intro x hx_q hxz
    have hsplit : (q.takeUntil z hz_q).append (q.dropUntil z hz_q) = q :=
      SimpleGraph.Walk.take_spec q hz_q
    have hx_app : x ∈ ((q.takeUntil z hz_q).append (q.dropUntil z hz_q)).support := by
      rwa [hsplit]
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx_app
    rcases hx_app with hx_left | hx_right
    · exact reachable_insert_sdiff_of_isPath_to_removed hvC' huv.symm (hq.takeUntil hz_q)
        (fun a ha ↦ hq_supp a (q.support_takeUntil_subset_support hz_q ha)) hx_left hxz
    · have hx_drop : x ∈ (q.dropUntil z hz_q).support := List.tail_subset _ hx_right
      let q₂ : G.Walk w z := (q.dropUntil z hz_q).reverse
      have hx_q₂ : x ∈ q₂.support := by
        change x ∈ (q.dropUntil z hz_q).reverse.support
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      have hq₂_supp : ∀ a ∈ q₂.support, a ∈ C := by
        intro a ha
        change a ∈ (q.dropUntil z hz_q).reverse.support at ha
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha
        exact hq_supp a (q.support_dropUntil_subset_support hz_q ha)
      exact reachable_insert_sdiff_of_isPath_to_removed hvC' hvw (hq.dropUntil hz_q).reverse
        hq₂_supp hx_q₂ hxz
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hvC'⟩, ?_⟩
  rintro ⟨y, rfl | hyC, hyz⟩
  · exact SimpleGraph.Reachable.rfl
  · obtain ⟨s, hs, hs_supp⟩ := exists_isPath_subset_of_connected_induce hconn hyC huC
    by_cases hzs : z ∈ s.support
    · let s₁ : G.Walk y z := s.takeUntil z hzs
      have hs₁ : s₁.IsPath := hs.takeUntil hzs
      have hs₁_supp : ∀ a ∈ s₁.support, a ∈ C :=
        fun a ha ↦ hs_supp a (s.support_takeUntil_subset_support hzs ha)
      have hs₁_not_nil : ¬s₁.Nil := SimpleGraph.Walk.not_nil_of_ne hyz
      let t := s₁.penultimate
      have htz_adj : G.Adj t z := s₁.adj_penultimate hs₁_not_nil
      have ht_s₁ : t ∈ s₁.support := s₁.getVert_mem_support (s₁.length - 1)
      have htC : t ∈ C := hs₁_supp t ht_s₁
      obtain ⟨ht_vq, htz⟩ := hz_nb t htz_adj.symm
      have ht_q : t ∈ q.support := ht_vq.resolve_left fun htv ↦ hvNot (htv ▸ htC)
      have hz_not_seg : z ∉ (s₁.takeUntil t ht_s₁).support :=
        SimpleGraph.Walk.endpoint_notMem_support_takeUntil hs₁ ht_s₁ htz.symm
      have hseg_C' : ∀ a ∈ (s₁.takeUntil t ht_s₁).support, a ∈ C' := fun a ha ↦
        ⟨Or.inr (hs₁_supp a (s₁.support_takeUntil_subset_support ht_s₁ ha)),
          fun haz ↦ hz_not_seg (haz ▸ ha)⟩
      have hyt : (G.induce C').Reachable ⟨y, Or.inr hyC, hyz⟩ ⟨t, Or.inr htC, htz⟩ :=
        ⟨(s₁.takeUntil t ht_s₁).induce C' hseg_C'⟩
      exact (hreach_q t ht_q htz).trans hyt.symm
    · have huz : u ≠ z := fun huz ↦ hzs (huz ▸ s.end_mem_support)
      have hs_C' : ∀ a ∈ s.support, a ∈ C' := fun a ha ↦
        ⟨Or.inr (hs_supp a ha), fun haz ↦ hzs (haz ▸ ha)⟩
      have hyu : (G.induce C').Reachable ⟨y, Or.inr hyC, hyz⟩ ⟨u, Or.inr huC, huz⟩ :=
        ⟨s.induce C' hs_C'⟩
      exact (hreach_q u q.start_mem_support huz).trans hyu.symm

/-- Core one-step exchange in $\mathcal{F}$ under the cycle condition: when `C` is a minimum
connected vertex cover, `u ∈ C`, `v ∉ C`, and `G.Adj u v`, there is a degree-two vertex `z ∈ C` on
the fundamental cycle of `v` with `C` such that `C' = insert v C \ {z}` is again a minimum
connected vertex cover reachable from `C` by a legal guard move across `s(u, v)`. -/
private theorem InTightClass.exists_minCover_response_of_cycle_cond {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InTightClass G)
    (hcyc : ∀ (u₀ : V) (c : G.Walk u₀ u₀),
      c.IsCycle → 2 ≤ {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}.ncard)
    {C : Set V} (hCmin : IsMinConnectedVertexCover G C)
    {u v : V} (huC : u ∈ C) (hvNot : v ∉ C) (huv : G.Adj u v) :
    ∃ C' : Set V, IsMinConnectedVertexCover G C' ∧ IsLegalGuardMove G s(u, v) C C' := by
  classical
  have hC : IsConnectedVertexCover G C := hCmin.isConnectedVertexCover
  obtain ⟨htree, hcompl⟩ := hG.isTree_and_compl_degree_two hCmin
  have hv_deg : (G.neighborSet v).ncard = 2 := hcompl v hvNot
  have hsdiff_card : (G.neighborSet v \ {u}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem huv.symm, hv_deg]
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hsdiff_card
  have hw_mem : w ∈ G.neighborSet v \ {u} := hw_eq ▸ Set.mem_singleton w
  have hvw : G.Adj v w := hw_mem.1
  have hwu : w ≠ u := hw_mem.2
  have hwC : w ∈ C := (hC.isVertexCover hvw).resolve_left hvNot
  obtain ⟨q, hq, hq_supp⟩ := exists_isPath_subset_of_connected_induce htree.connected huC hwC
  have hv_not_q : v ∉ q.support := fun hvq ↦ hvNot (hq_supp v hvq)
  let r : G.Walk u v := q.concat hvw.symm
  have hr : r.IsPath := hq.concat hv_not_q hvw.symm
  have hvu_not_r : s(v, u) ∉ r.edges := by
    change s(v, u) ∉ (q.concat hvw.symm).edges
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hmem_q | heq_wv)
    · exact hv_not_q (q.fst_mem_support_of_mem_edges hmem_q)
    · rcases Sym2.eq_iff.mp heq_wv with ⟨hvw_eq, _⟩ | ⟨_, huw_eq⟩
      · exact hvw.ne hvw_eq
      · exact hwu huw_eq.symm
  let c : G.Walk v v := SimpleGraph.Walk.cons huv.symm r
  have hc : c.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff r huv.symm).mpr ⟨hr, hvu_not_r⟩
  have hc_supp : ∀ x, x ∈ c.support ↔ x = v ∨ x ∈ q.support := by
    intro x
    change x ∈ (SimpleGraph.Walk.cons huv.symm (q.concat hvw.symm)).support ↔ _
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
      List.mem_cons, List.mem_append, List.mem_singleton]
    tauto
  let D : Set V := {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}
  have hD2 : 2 ≤ D.ncard := hcyc v c hc
  have hDdiff_ne : (D \ {v}).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hEmpty
    have hle1 : D.ncard ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hEmpty
    rw [Set.ncard_singleton] at hle1
    omega
  obtain ⟨z, ⟨hz_c, hz_deg⟩, hzv⟩ := hDdiff_ne
  have hzv' : z ≠ v := Set.notMem_singleton_iff.mp hzv
  have hz_q : z ∈ q.support := (hc_supp z).mp hz_c |>.resolve_left hzv'
  have hzC : z ∈ C := hq_supp z hz_q
  let C' : Set V := insert v C \ {z}
  obtain ⟨p_zu, hp_zu, hp_zu_supp⟩ :=
    exists_isPath_subset_of_connected_induce htree.connected hzC huC
  have hm : IsLegalGuardMove G s(u, v) C C' :=
    isLegalGuardMove_insert_diff_of_isPath p_zu hp_zu hp_zu_supp huv hvNot
  have hz_nb_eq : c.toSubgraph.neighborSet z = G.neighborSet z := by
    have hsub : c.toSubgraph.neighborSet z ⊆ G.neighborSet z :=
      fun y hy ↦ c.toSubgraph.adj_sub hy
    have hcard2 : (c.toSubgraph.neighborSet z).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two hz_c
    exact Set.eq_of_subset_of_ncard_le hsub (by omega)
  have hz_nb_mem : ∀ y : V, G.Adj z y → (y = v ∨ y ∈ q.support) ∧ y ≠ z := by
    intro y hzy
    have hy_sub : y ∈ c.toSubgraph.neighborSet z := by
      rw [hz_nb_eq]
      exact hzy
    have hy_adj : c.toSubgraph.Adj z y := hy_sub
    have hy_verts : y ∈ c.toSubgraph.verts := c.toSubgraph.edge_vert hy_adj.symm
    rw [SimpleGraph.Walk.verts_toSubgraph] at hy_verts
    exact ⟨(hc_supp y).mp hy_verts, hzy.ne.symm⟩
  have hz_nb_C' : ∀ y : V, G.Adj z y → y ∈ C' := by
    intro y hzy
    obtain ⟨rfl | hy_q, hyz⟩ := hz_nb_mem y hzy
    · exact ⟨Or.inl rfl, hyz⟩
    · exact ⟨Or.inr (hq_supp y hy_q), hyz⟩
  have hvc' : G.IsVertexCover C' := by
    intro a b hab
    by_cases haz : a = z
    · exact haz ▸ Or.inr (hz_nb_C' b (haz ▸ hab))
    · by_cases hbz : b = z
      · exact hbz ▸ Or.inl (hz_nb_C' a (hbz ▸ hab.symm))
      · rcases hC.isVertexCover hab with haC | hbC
        · exact Or.inl ⟨Or.inr haC, haz⟩
        · exact Or.inr ⟨Or.inr hbC, hbz⟩
  have hconn' : (G.induce C').Connected :=
    connected_induce_insert_sdiff_of_cycle_vertex htree.connected huC hvNot huv hvw hzv'
      hq hq_supp hz_q hz_nb_mem
  have hC'card : C'.ncard = cvc G := hm.ncard_eq.trans hCmin.ncard_eq_cvc
  have hC'min : IsMinConnectedVertexCover G C' :=
    (isMinConnectedVertexCover_iff_ncard_eq_cvc hG.connected).mpr ⟨⟨hvc', hconn'⟩, hC'card⟩
  exact ⟨C', hC'min, hm⟩

/-- Under the cycle condition in $\mathcal{F}$, every minimum connected vertex cover is eternally
winning. -/
private theorem InTightClass.isEternallyWinning_of_cycle_cond {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InTightClass G)
    (hcyc : ∀ (u₀ : V) (c : G.Walk u₀ u₀),
      c.IsCycle → 2 ≤ {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}.ncard)
    {C₀ : Set V} (hC₀ : IsMinConnectedVertexCover G C₀) :
    IsEternallyWinning G C₀ := by
  refine isEternallyWinning_of_invariant_cvc (W := {C : Set V | IsMinConnectedVertexCover G C})
    hC₀ fun C hCmin ↦ ⟨hCmin.isConnectedVertexCover, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · exact ⟨C, hCmin, isLegalGuardMove_self_of_mem_of_mem hab ha hb⟩
      · exact hG.exists_minCover_response_of_cycle_cond hcyc hCmin ha hb hab
    · have hb : b ∈ C := (hCmin.isConnectedVertexCover.isVertexCover hab).resolve_left ha
      obtain ⟨C', hC'min, hm⟩ :=
        hG.exists_minCover_response_of_cycle_cond hcyc hCmin hb ha hab.symm
      rw [Sym2.eq_swap] at hm
      exact ⟨C', hC'min, hm⟩

/-- For any finite graph `G` in $\mathcal{F}$, $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$ if and only if
every cycle of `G` contains at least two vertices of degree two in `G`. -/
theorem InTightClass.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InTightClass G) :
    ecvc G = cvc G ↔
      ∀ (u₀ : V) (c : G.Walk u₀ u₀),
        c.IsCycle → 2 ≤ {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}.ncard := by
  have hcard : 2 ≤ Nat.card V := by
    have := hG.three_le_natCard
    omega
  refine ⟨fun heq u₀ c hc ↦ hG.two_le_degree_two_on_isCycle_of_forall_mem
    (exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc hG.connected hcard heq) u₀ c hc,
    fun hcyc ↦ ?_⟩
  obtain ⟨C₀, hC₀, _⟩ := exists_isMinConnectedVertexCover_ncard_eq_cvc hG.connected
  exact ecvc_eq_cvc_of_exists_isMinConnectedVertexCover_isEternallyWinning hG.connected
    ⟨C₀, hC₀, hG.isEternallyWinning_of_cycle_cond hcyc hC₀⟩

/-- For any finite graph `G` in $\mathcal{F}$, $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$ if and only if
every vertex of `G` belongs to some minimum connected vertex cover of `G`. -/
theorem InTightClass.ecvc_eq_cvc_iff_forall_mem_isMinConnectedVertexCover {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InTightClass G) :
    ecvc G = cvc G ↔ ∀ v : V, ∃ C : Set V, IsMinConnectedVertexCover G C ∧ v ∈ C := by
  have hcard : 2 ≤ Nat.card V := by
    have := hG.three_le_natCard
    omega
  refine ⟨exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc hG.connected hcard, fun hmem ↦ ?_⟩
  exact hG.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two.mpr
    (hG.two_le_degree_two_on_isCycle_of_forall_mem hmem)

/-- Within the tight counting class $\mathcal{F}$, the following three conditions are equivalent:
(1) $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$;
(2) every vertex of `G` belongs to some minimum connected vertex cover of `G`;
(3) every cycle of `G` contains at least two vertices whose degree in `G` is two. -/
theorem InTightClass.ecvc_eq_cvc_tfae {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : InTightClass G) :
    List.TFAE
      [ecvc G = cvc G,
       ∀ v : V, ∃ C : Set V, IsMinConnectedVertexCover G C ∧ v ∈ C,
       ∀ (u₀ : V) (c : G.Walk u₀ u₀),
         c.IsCycle → 2 ≤ {x : V | x ∈ c.support ∧ (G.neighborSet x).ncard = 2}.ncard] := by
  have h12 := hG.ecvc_eq_cvc_iff_forall_mem_isMinConnectedVertexCover
  have h13 := hG.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two
  exact List.tfae_cons_cons.mpr
    ⟨h12, List.tfae_cons_cons.mpr ⟨h12.symm.trans h13, List.tfae_singleton _⟩⟩

/-- Whenever $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$ holds for a finite graph `G` in $\mathcal{F}$,
every minimum connected vertex cover of `G` is an eternally winning configuration. -/
theorem InTightClass.isEternallyWinning_of_isMinConnectedVertexCover {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InTightClass G) (heq : ecvc G = cvc G)
    {C : Set V} (hC : IsMinConnectedVertexCover G C) :
    IsEternallyWinning G C :=
  hG.isEternallyWinning_of_cycle_cond
    (hG.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two.mp heq) hC

/-! ### 4. Explicit Tree-Cover Sufficient Condition -/

/-- Explicit tree-cover criterion: if a finite connected graph `G` of minimum degree at least two
has a connected vertex cover `C` inducing a tree whose omitted vertices all have degree two, and
every vertex of `G` belongs to some minimum connected vertex cover, then
$\mathrm{ecvc}(G) = \mathrm{cvc}(G) = |C| = 2|V(G)| - |E(G)| - 1$ and every minimum connected
vertex cover is eternally winning. -/
theorem ecvc_eq_cvc_of_isTree_cover {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {C : Set V} (hC : IsConnectedVertexCover G C) (htree : (G.induce C).IsTree)
    (hcompl : ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2)
    (hmem : ∀ v : V, ∃ S : Set V, IsMinConnectedVertexCover G S ∧ v ∈ S) :
    ecvc G = cvc G ∧
      cvc G = C.ncard ∧
      (C.ncard : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 ∧
      ∀ S : Set V, IsMinConnectedVertexCover G S → IsEternallyWinning G S := by
  obtain ⟨hCmin, hG, hCeq⟩ :=
    hC.isMinConnectedVertexCover_of_isTree_of_compl_degree_two hconn hdeg htree hcompl
  have heq : ecvc G = cvc G :=
    hG.ecvc_eq_cvc_iff_forall_mem_isMinConnectedVertexCover.mpr hmem
  exact ⟨heq, hCmin.ncard_eq_cvc.symm, hCeq,
    fun S hS ↦ hG.isEternallyWinning_of_isMinConnectedVertexCover heq hS⟩

/-! ### 5. High-Degree Forest Recognition Criterion -/

/-- Spanning subgraph of `G` retaining only edges whose endpoints both belong to `B`, leaving
vertices outside `B` isolated. -/
private def coreSpanningSubgraph {V : Type*} (G : SimpleGraph V) (B : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ B ∧ v ∈ B
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

private theorem coreSpanningSubgraph_le {V : Type*} (G : SimpleGraph V) (B : Set V) :
    coreSpanningSubgraph G B ≤ G :=
  fun _ _ h ↦ h.1

private theorem support_subset_of_walk_coreSpanningSubgraph {V : Type*} {G : SimpleGraph V}
    {B : Set V} {u v : V} (p : (coreSpanningSubgraph G B).Walk u v) (hnp : ¬p.Nil) :
    ∀ x ∈ p.support, x ∈ B := by
  induction p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hnp
  | @cons a b c hab q ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact hab.2.1
    · by_cases hqnil : q.Nil
      · rw [SimpleGraph.Walk.nil_iff_support_eq.mp hqnil, List.mem_singleton] at hxq
        exact hxq ▸ hab.2.2
      · exact ih hqnil x hxq

private theorem isAcyclic_coreSpanningSubgraph {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : (G.induce B).IsAcyclic) :
    (coreSpanningSubgraph G B).IsAcyclic := by
  intro u₀ c hc
  have hsub : ∀ x ∈ c.support, x ∈ B :=
    support_subset_of_walk_coreSpanningSubgraph c hc.not_nil
  let cG : G.Walk u₀ u₀ := c.mapLe (coreSpanningSubgraph_le G B)
  have hcG : cG.IsCycle := (SimpleGraph.Walk.isCycle_mapLe _).mpr hc
  have hsubG : ∀ x ∈ cG.support, x ∈ B := by
    intro x hx
    change x ∈ (c.mapLe (coreSpanningSubgraph_le G B)).support at hx
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE,
      List.map_id_fun, id_eq] at hx
    exact hsub x hx
  exact not_subset_support_of_isCycle_of_isAcyclic hB hcG hsubG

/-- Two adjacent degree-one vertices in a connected graph force the entire vertex set to have at
most two vertices. -/
private theorem natCard_le_two_of_adj_subsingleton_neighborSet {V : Type*} [Finite V]
    {T : SimpleGraph V} (hconn : T.Connected) {u v : V} (huv : T.Adj u v)
    (hu : ∀ x, T.Adj u x → x = v) (hv : ∀ x, T.Adj v x → x = u) :
    Nat.card V ≤ 2 := by
  have hSub : (Set.univ : Set V) ⊆ ({u, v} : Set V) := by
    intro z _
    obtain ⟨p⟩ := hconn u z
    have hclosed : ∀ {a b : V} (q : T.Walk a b), a ∈ ({u, v} : Set V) → b ∈ ({u, v} : Set V) := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y w hxy _ ih =>
        apply ih
        rcases ha with rfl | ha'
        · exact Or.inr (Set.mem_singleton_iff.mpr (hu y hxy))
        · rw [Set.mem_singleton_iff] at ha'
          subst ha'
          exact Or.inl (hv y hxy)
    exact hclosed p (Or.inl rfl)
  have hle : (Set.univ : Set V).ncard ≤ ({u, v} : Set V).ncard := Set.ncard_le_ncard hSub
  rw [Set.ncard_univ, Set.ncard_pair huv.ne] at hle
  exact hle

/-- If `T ≤ G` is a spanning tree on a nontrivial vertex type and `w` is a degree-two vertex of `G`
incident to a non-`T` edge `e ∈ G.edgeSet \ T.edgeSet`, then `w` has degree one in `T` and `e` is
the unique edge of `G.edgeSet \ T.edgeSet` incident to `w`. -/
private theorem leaf_and_unique_rem_edge_of_deg_two {V : Type*} [Finite V] [Nontrivial V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hTconn : T.Connected) {e : Sym2 V}
    (he : e ∈ G.edgeSet \ T.edgeSet) {w : V} (hw_mem : w ∈ e)
    (hw_deg : (G.neighborSet w).ncard = 2) :
    (∃ t : V, T.Adj w t ∧ ∀ x, T.Adj w x → x = t) ∧
      ∀ e' ∈ G.edgeSet \ T.edgeSet, w ∈ e' → e' = e := by
  obtain ⟨a₀, b₀, he_ab⟩ : ∃ a₀ b₀ : V, e = s(a₀, b₀) := by
    induction e using Sym2.ind with
    | _ a₀ b₀ => exact ⟨a₀, b₀, rfl⟩
  have habG : G.Adj a₀ b₀ := by
    have h : e ∈ G.edgeSet := he.1
    rwa [he_ab] at h
  have habNotT : ¬T.Adj a₀ b₀ := by
    have h : e ∉ T.edgeSet := he.2
    rwa [he_ab] at h
  obtain ⟨u, he_eq, hwuG, hwuNotT⟩ :
      ∃ u : V, e = s(w, u) ∧ G.Adj w u ∧ ¬T.Adj w u := by
    rw [he_ab] at hw_mem ⊢
    rcases Sym2.mem_iff.mp hw_mem with hwa | hwb
    · exact ⟨b₀, hwa ▸ rfl, hwa ▸ habG, hwa ▸ habNotT⟩
    · exact ⟨a₀, hwb ▸ Sym2.eq_swap, hwb ▸ habG.symm, fun h ↦ habNotT (hwb ▸ h.symm)⟩
  obtain ⟨t, hwtT⟩ := hTconn.preconnected.exists_adj_of_nontrivial w
  have hwtG : G.Adj w t := hTG hwtT
  have htu : t ≠ u := fun h ↦ hwuNotT (h ▸ hwtT)
  have hpair_sub : ({t, u} : Set V) ⊆ G.neighborSet w := by
    rintro x (rfl | hx)
    · exact hwtG
    · exact (Set.mem_singleton_iff.mp hx) ▸ hwuG
  have hnb_eq : G.neighborSet w = ({t, u} : Set V) :=
    (Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hw_deg, Set.ncard_pair htu])).symm
  have ht_uniq : ∀ x : V, T.Adj w x → x = t := by
    intro x hwxT
    have hwxG : x ∈ G.neighborSet w := hTG hwxT
    rw [hnb_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hwxG
    exact hwxG.resolve_right fun hxu ↦ hwuNotT (hxu ▸ hwxT)
  refine ⟨⟨t, hwtT, ht_uniq⟩, fun e' ⟨he'G, he'NotT⟩ hw_e' ↦ ?_⟩
  induction e' using Sym2.ind with
  | _ a b =>
    have habG' : G.Adj a b := he'G
    have habNotT' : ¬T.Adj a b := he'NotT
    rcases Sym2.mem_iff.mp hw_e' with hwa | hwb
    · have hb_nb : b ∈ G.neighborSet w := by
        rw [hwa]
        exact habG'
      rw [hnb_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hb_nb
      have hbu : b = u := hb_nb.resolve_left fun hbt ↦ habNotT' (hwa ▸ hbt ▸ hwtT)
      rw [← hwa, hbu, he_eq]
    · have ha_nb : a ∈ G.neighborSet w := by
        rw [hwb]
        exact habG'.symm
      rw [hnb_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha_nb
      have hau : a = u := ha_nb.resolve_left fun hat ↦ habNotT' (hwb ▸ hat ▸ hwtT.symm)
      rw [← hwb, hau, he_eq, Sym2.eq_swap]

/-- High-degree forest recognition test: a finite connected graph `G` with minimum degree at least
two belongs to the tight counting class $\mathcal{F}$ if and only if the subgraph induced by
$B = \{v \in V(G) : d_G(v) \ge 3\}$ is a forest (`IsAcyclic`). -/
theorem inTightClass_iff_induce_three_le_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    InTightClass G ↔ (G.induce {v : V | 3 ≤ (G.neighborSet v).ncard}).IsAcyclic := by
  let B : Set V := {v : V | 3 ≤ (G.neighborSet v).ncard}
  refine ⟨fun hG ↦ ?_, fun hBacyc ↦ ?_⟩
  · obtain ⟨C, hCmin, _⟩ := exists_isMinConnectedVertexCover_ncard_eq_cvc hconn
    obtain ⟨htree, hcompl⟩ := hG.isTree_and_compl_degree_two hCmin
    have hBC : B ⊆ C := by
      intro v hvB
      by_contra hvNot
      have h2 := hcompl v hvNot
      have h3 : 3 ≤ (G.neighborSet v).ncard := hvB
      omega
    exact htree.isAcyclic.embedding (G.induceHomOfLE hBC)
  · classical
    have hcard3 : 3 ≤ Nat.card V := three_le_natCard_of_min_deg_two hconn hdeg
    let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨T, hF₀T, hTG, hTtree⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic
      (coreSpanningSubgraph_le G B) (isAcyclic_coreSpanningSubgraph hBacyc)
    let E_rem : Set (Sym2 V) := G.edgeSet \ T.edgeSet
    have hex_deg2 : ∀ e : ↥E_rem, ∃ v : V, v ∈ e.1 ∧ (G.neighborSet v).ncard = 2 := by
      rintro ⟨e, heG, heNotT⟩
      induction e using Sym2.ind with
      | _ a b =>
        have habG : G.Adj a b := heG
        have habNotT : ¬T.Adj a b := heNotT
        by_cases haB : a ∈ B
        · have hbNotB : b ∉ B := fun hbB ↦ habNotT (hF₀T ⟨habG, haB, hbB⟩)
          have hb2 : (G.neighborSet b).ncard = 2 := by
            have hle := hdeg b
            have hlt : ¬3 ≤ (G.neighborSet b).ncard := hbNotB
            omega
          exact ⟨b, Sym2.mem_mk_right a b, hb2⟩
        · have ha2 : (G.neighborSet a).ncard = 2 := by
            have hle := hdeg a
            have hlt : ¬3 ≤ (G.neighborSet a).ncard := haB
            omega
          exact ⟨a, Sym2.mem_mk_left a b, ha2⟩
    let v_fn : ↥E_rem → V := fun e ↦ (hex_deg2 e).choose
    have hv_mem : ∀ e : ↥E_rem, v_fn e ∈ e.1 := fun e ↦ (hex_deg2 e).choose_spec.1
    have hv_deg : ∀ e : ↥E_rem, (G.neighborSet (v_fn e)).ncard = 2 :=
      fun e ↦ (hex_deg2 e).choose_spec.2
    have hv_structure : ∀ e : ↥E_rem,
        (∃ t : V, T.Adj (v_fn e) t ∧ ∀ x, T.Adj (v_fn e) x → x = t) ∧
        (∀ e' ∈ E_rem, v_fn e ∈ e' → e' = e.1) :=
      fun e ↦ leaf_and_unique_rem_edge_of_deg_two hTG hTtree.connected e.2 (hv_mem e) (hv_deg e)
    let I : Set V := Set.range v_fn
    let C : Set V := Iᶜ
    have hnot_Tadj_I : ∀ e₁ e₂ : ↥E_rem, ¬T.Adj (v_fn e₁) (v_fn e₂) := by
      intro e₁ e₂ hadjT
      obtain ⟨⟨t₁, _, ht₁_uniq⟩, _⟩ := hv_structure e₁
      obtain ⟨⟨t₂, _, ht₂_uniq⟩, _⟩ := hv_structure e₂
      have ht₁ : v_fn e₂ = t₁ := ht₁_uniq (v_fn e₂) hadjT
      have ht₂ : v_fn e₁ = t₂ := ht₂_uniq (v_fn e₁) hadjT.symm
      have hle2 := natCard_le_two_of_adj_subsingleton_neighborSet hTtree.connected hadjT
        (fun x hx ↦ (ht₁_uniq x hx).trans ht₁.symm)
        (fun x hx ↦ (ht₂_uniq x hx).trans ht₂.symm)
      omega
    have hI_indep : G.IsIndepSet I := by
      rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne hadjG
      by_cases hadjT : T.Adj (v_fn e₁) (v_fn e₂)
      · exact hnot_Tadj_I e₁ e₂ hadjT
      · have he_rem : s(v_fn e₁, v_fn e₂) ∈ E_rem := ⟨hadjG, hadjT⟩
        have h1 := (hv_structure e₁).2 _ he_rem (Sym2.mem_mk_left _ _)
        have h2 := (hv_structure e₂).2 _ he_rem (Sym2.mem_mk_right _ _)
        exact hne (congrArg v_fn (Subtype.ext (h1.symm.trans h2)))
    have hvc : G.IsVertexCover C := SimpleGraph.isVertexCover_compl.mpr hI_indep
    have hind_eq : G.induce C = T.induce C := by
      ext x y
      simp only [SimpleGraph.induce_adj]
      refine ⟨fun hxyG ↦ ?_, fun hxyT ↦ hTG hxyT⟩
      by_contra hxyNotT
      have he_rem : s(x.1, y.1) ∈ E_rem := ⟨hxyG, hxyNotT⟩
      rcases Sym2.mem_iff.mp (hv_mem ⟨s(x.1, y.1), he_rem⟩) with hvx | hvy
      · exact x.2 ⟨⟨s(x.1, y.1), he_rem⟩, hvx⟩
      · exact y.2 ⟨⟨s(x.1, y.1), he_rem⟩, hvy⟩
    have hC_ne : C.Nonempty := by
      by_contra hC_empty
      rw [Set.not_nonempty_iff_eq_empty] at hC_empty
      have hI_univ : I = Set.univ := Set.compl_empty_iff.mp hC_empty
      obtain ⟨v₀⟩ := hconn.nonempty
      obtain ⟨v₁, hv₀₁⟩ := hTtree.connected.preconnected.exists_adj_of_nontrivial v₀
      obtain ⟨e₀, rfl⟩ : v₀ ∈ I := hI_univ ▸ Set.mem_univ v₀
      obtain ⟨e₁, rfl⟩ : v₁ ∈ I := hI_univ ▸ Set.mem_univ v₁
      exact hnot_Tadj_I e₀ e₁ hv₀₁
    have hT_connC : (T.induce C).Connected := by
      obtain ⟨c₀, hc₀⟩ := hC_ne
      have hpre : (T.induce C).Preconnected := by
        intro x y
        obtain ⟨p, hp⟩ := hTtree.connected.exists_isPath x.1 y.1
        have hp_C : ∀ z ∈ p.support, z ∈ C := by
          intro z hzp ⟨e, hze⟩
          subst hze
          have hzx : v_fn e ≠ x.1 := fun h ↦ x.2 (h ▸ ⟨e, rfl⟩)
          have hzy : v_fn e ≠ y.1 := fun h ↦ y.2 (h ▸ ⟨e, rfl⟩)
          obtain ⟨⟨_, _, ht_uniq⟩, _⟩ := hv_structure e
          have hsub_nb : (T.neighborSet (v_fn e)).Subsingleton :=
            fun w₁ hw₁ w₂ hw₂ ↦ (ht_uniq w₁ hw₁).trans (ht_uniq w₂ hw₂).symm
          exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hzx hzy hsub_nb hzp
        exact ⟨p.induce C hp_C⟩
      exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨c₀, hc₀⟩⟩
    have htreeC : (G.induce C).IsTree := by
      rw [hind_eq]
      exact ⟨hT_connC, hTtree.isAcyclic.induce C⟩
    have hcompl_deg2 : ∀ v ∈ Cᶜ, (G.neighborSet v).ncard = 2 := by
      intro v hv
      rw [compl_compl] at hv
      obtain ⟨e, rfl⟩ := hv
      exact hv_deg e
    exact inTightClass_iff_exists_isTree_cover.mpr
      ⟨hconn, hdeg, C, ⟨hvc, hind_eq ▸ hT_connC⟩, htreeC, hcompl_deg2⟩

end Papers.arxiv_2609_39103
