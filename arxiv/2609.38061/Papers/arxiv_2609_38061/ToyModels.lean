module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.ThreeCompUp
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Two-Layer Molecules, Submolecule Classification, and Toy Model Regimes

This module formalizes Section 2 (`root` particle lines, layer slices `M_ℓ`), Section 3 (`Two-layer
molecule`, connecting set `X`, `#2-conn`, `#comp(X)`, `IsProper`, `HasAdjacentDegThree`, `Table 1`
free-cut and empty-end quality classifications on `Molecule α β`), the four toy model regimes
(I, I+, II, III), and cutting-preservation invariants for the four toy model algorithms of
Bruned–Clarisse (`arXiv:2609.38061v1`).

## Main declarations

* `Molecule.isRootLine`, `Molecule.layerAtoms`: root particle lines (`main.tex` line 1398) and
  layer slices `M_{ℓ'}` (`main.tex` line 1379).
* `Molecule.isTwoLayer`, `Molecule.connectingSet`, `Molecule.twoConnections`,
  `Molecule.numTwoConnections`, `Molecule.crossLayerBonds`, `Molecule.numComponentsX`: two-layer
  decomposition, connecting set `X`, `2`-connections `#2-conn`, cross-layer bonds, and `#comp(X)`
  (`main.tex` lines 1658–1673).
* `Molecule.numComponentsX_le_card`, `Molecule.numTwoConnections_le_two_mul_card`: sharp structural
  upper bounds `#comp(X) ≤ |X|` and `#2-conn ≤ 2 |X|`.
* `Molecule.IsProper`, `Molecule.HasAdjacentDegThree`, `Molecule.SubmoleculeQuality`,
  `Molecule.internalBonds`, `Molecule.emptyEndQuality`, `Molecule.freeCutQuality`: properness of
  `M_D` (`main.tex` lines 1760–1767) and genuine `Molecule`-carrier `Table 1` classification.
* `IsToyModelI`, `IsToyModelIPlusRegime`, `IsToyModelIILiteral`, `IsToyModelIIRegime`,
  `IsToyModelIIILiteral`, `IsToyModelIIIRegime`, `isToyModelIILiteral_false`: toy model definitions
  and proof that literal `#comp(X) > |X|` is unsatisfiable.
* `cuttingTrace_exists_of_steps`, `residualMolecule_bondGraph_eq_induce`,
  `cutAtoms_noTopFixedEnd_at`, `cutAtoms_noBottomFixedEnd_at`: trace-replaying and localized
  fixed-end invariants used to verify all four toy-model cutting algorithms.

## Source correspondence

* Section 2.1 (`main.tex` lines 1375–1402): `Molecule.layerAtoms`, `Molecule.isRootLine`.
* Section 3 (`main.tex` lines 1658–1807): `Molecule.isTwoLayer`, `Molecule.connectingSet`,
  `Molecule.numTwoConnections`, `Molecule.numComponentsX`, `Molecule.IsProper`,
  `Molecule.SubmoleculeQuality`, `Molecule.emptyEndQuality`, `Molecule.freeCutQuality`.
* Sections 3.1–3.4 (`main.tex` lines 1812–1817, 2793–2796, 4617–4620, 5923–5926):
  `IsToyModelI`, `IsToyModelIPlusRegime`, `IsToyModelIILiteral`, `IsToyModelIIRegime`,
  `IsToyModelIIILiteral`, `IsToyModelIIIRegime`.

## Formalization Notes

* `Molecule.numComponentsX_le_card` and `isToyModelIILiteral_false` establish the source erratum
  on Toy model II (`main.tex` lines 1302, 4619): `#comp(X) ≫ |X|` cannot hold as `#comp(X) > |X|`.
* `IsToyModelIIILiteral` vs `IsToyModelIIIRegime` captures both the literal `#2-conn > |X|` regime
  (inhabited by molecules with fixed ends) and the general multi-cross-bond regime (`|X| <
  |crossLayerBonds|`, inhabited by fixed-end-free `typeIIIMolecule`; see
  `README.md#formalization-notes` §5).
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

namespace Molecule

section LayersAndRoots

variable {α β : Type*}

/-- A particle line `p ∈ M.particleLines` is a *root* (`main.tex` line 1398) if it ends at a
top edge of an atom in `M` (rather than an empty end). -/
def isRootLine (M : Molecule α β) (p : ParticleLine β) : Prop :=
  p ∈ M.particleLines ∧ ∃ h : p.edges ≠ [], (M.edgeChild (p.edges.getLast h)).isSome

theorem isRootLine_def (M : Molecule α β) (p : ParticleLine β) :
    M.isRootLine p ↔
      p ∈ M.particleLines ∧ ∃ h : p.edges ≠ [], (M.edgeChild (p.edges.getLast h)).isSome :=
  Iff.rfl

/-- Particle lines terminating at the top horizontal boundary `M.maxLayer` (`r(M)`, `main.tex`
line 1489). -/
def isTopBoundaryLine (M : Molecule α β) (p : ParticleLine β) : Prop :=
  M.isRootLine p ∧ p.upperLayer = M.maxLayer

theorem isTopBoundaryLine_def (M : Molecule α β) (p : ParticleLine β) :
    M.isTopBoundaryLine p ↔ M.isRootLine p ∧ p.upperLayer = M.maxLayer :=
  Iff.rfl

/-- Equivalence between `noTopFixedEnd ∧ noBottomFixedEnd` and having no fixed ends at all. -/
theorem noTop_and_noBottom_iff_all_not_fixed (M : Molecule α β) :
    (M.noTopFixedEnd ∧ M.noBottomFixedEnd) ↔ ∀ e ∈ M.edges, M.edgeFixed e = false := by
  constructor
  · rintro ⟨hnoT, hnoB⟩ e heM
    by_contra hfix
    have hfixT : M.edgeFixed e = true := Bool.eq_true_of_not_eq_false hfix
    cases hc : M.edgeChild e with
    | none =>
      cases hp : M.edgeParent e with
      | none =>
        have hf := M.emptyEnd_free e heM hc hp
        rw [hf] at hfixT
        cases hfixT
      | some p => exact hnoB e p ⟨heM, hc, hp, hfixT⟩
    | some c =>
      cases hp : M.edgeParent e with
      | none => exact hnoT e c ⟨heM, hc, hp, hfixT⟩
      | some p =>
        have hbf := M.bond_not_fixed e heM (by simp [hc]) (by simp [hp])
        rw [hbf] at hfixT
        cases hfixT
  · intro hall
    refine ⟨fun e a htop ↦ ?_, fun e a hbot ↦ ?_⟩
    · have h := hall e htop.1
      rw [htop.2.2.2] at h
      cases h
    · have h := hall e hbot.1
      rw [hbot.2.2.2] at h
      cases h

/-- Layer slice `M_{ℓ'} = { n ∈ M.atoms : ℓ[n] = ℓ' }` (`main.tex` line 1379). -/
def layerAtoms (M : Molecule α β) (ℓ : ℕ) : Finset α :=
  M.atoms.filter (fun a ↦ M.layer a = ℓ)

@[simp]
theorem mem_layerAtoms_iff {M : Molecule α β} {ℓ : ℕ} {a : α} :
    a ∈ M.layerAtoms ℓ ↔ a ∈ M.atoms ∧ M.layer a = ℓ := by
  simp [layerAtoms]

theorem layerAtoms_subset_atoms (M : Molecule α β) (ℓ : ℕ) : M.layerAtoms ℓ ⊆ M.atoms :=
  Finset.filter_subset _ _

/-- Two-layer molecule predicate (`main.tex` lines 1658–1663): `M = M_U ∪ M_D` with `ℓD < ℓU` and
every atom lying in layer `ℓU` or layer `ℓD`. -/
def isTwoLayer (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  ℓD < ℓU ∧ ∀ a ∈ M.atoms, M.layer a = ℓU ∨ M.layer a = ℓD

theorem isTwoLayer_def (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.isTwoLayer ℓD ℓU ↔ ℓD < ℓU ∧ ∀ a ∈ M.atoms, M.layer a = ℓU ∨ M.layer a = ℓD :=
  Iff.rfl

theorem isTwoLayer.union_eq [DecidableEq α] {M : Molecule α β} {ℓD ℓU : ℕ}
    (h : M.isTwoLayer ℓD ℓU) :
    M.layerAtoms ℓU ∪ M.layerAtoms ℓD = M.atoms := by
  ext a
  simp only [Finset.mem_union, mem_layerAtoms_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · intro ha
    rcases h.2 a ha with hU | hD
    · exact Or.inl ⟨ha, hU⟩
    · exact Or.inr ⟨ha, hD⟩

theorem isTwoLayer.disjoint {M : Molecule α β} {ℓD ℓU : ℕ} (h : M.isTwoLayer ℓD ℓU) :
    Disjoint (M.layerAtoms ℓU) (M.layerAtoms ℓD) := by
  rw [Finset.disjoint_left]
  intro a haU haD
  rw [mem_layerAtoms_iff] at haU haD
  have hlt := h.1
  omega

theorem isTwoLayer.no_adj_upper_to_lower {M : Molecule α β} {ℓD ℓU : ℕ}
    (h : M.isTwoLayer ℓD ℓU) {u d : α} (hu : u ∈ M.layerAtoms ℓU) (hd : d ∈ M.layerAtoms ℓD) :
    ¬ M.parentDigraph.Adj u d := by
  intro hadj
  obtain ⟨_, _, e, he, hce, hpe⟩ := M.parentDigraph_adj_iff.mp hadj
  have hle := M.layer_le_of_bond e he u d hce hpe
  rw [mem_layerAtoms_iff] at hu hd
  have hlt := h.1
  omega

theorem isTwoLayer.upper_upwardClosed {M : Molecule α β} {ℓD ℓU : ℕ}
    (h : M.isTwoLayer ℓD ℓU) :
    ∀ c p, c ∈ M.layerAtoms ℓU → M.parentDigraph.Adj c p → p ∈ M.layerAtoms ℓU := by
  intro c p hc hcp
  have hpM : p ∈ M.atoms := (M.parentDigraph_adj_iff.mp hcp).2.1
  rcases h.2 p hpM with hU | hD
  · exact mem_layerAtoms_iff.mpr ⟨hpM, hU⟩
  · exact False.elim (h.no_adj_upper_to_lower hc (mem_layerAtoms_iff.mpr ⟨hpM, hD⟩) hcp)

theorem isTwoLayer.lower_downwardClosed {M : Molecule α β} {ℓD ℓU : ℕ}
    (h : M.isTwoLayer ℓD ℓU) :
    ∀ c p, p ∈ M.layerAtoms ℓD → M.parentDigraph.Adj c p → c ∈ M.layerAtoms ℓD := by
  intro c p hp hcp
  have hcM : c ∈ M.atoms := (M.parentDigraph_adj_iff.mp hcp).1
  rcases h.2 c hcM with hU | hD
  · exact False.elim (h.no_adj_upper_to_lower (mem_layerAtoms_iff.mpr ⟨hcM, hU⟩) hp hcp)
  · exact mem_layerAtoms_iff.mpr ⟨hcM, hD⟩

theorem isTwoLayer.cutAtoms {M : Molecule α β} {ℓD ℓU : ℕ} (h : M.isTwoLayer ℓD ℓU)
    [DecidableEq α] [DecidableEq β] (S : Finset α) :
    (M.cutAtoms S).isTwoLayer ℓD ℓU := by
  refine ⟨h.1, fun a ha ↦ ?_⟩
  rw [cutAtoms_atoms, Finset.mem_sdiff] at ha
  rw [cutAtoms_layer]
  exact h.2 a ha.1

theorem cutAtoms_layerAtoms [DecidableEq α] [DecidableEq β] (M : Molecule α β)
    (S : Finset α) (ℓ : ℕ) :
    (M.cutAtoms S).layerAtoms ℓ = M.layerAtoms ℓ \ S := by
  ext a
  simp only [mem_layerAtoms_iff, cutAtoms_atoms, Finset.mem_sdiff, cutAtoms_layer]
  tauto

end LayersAndRoots

/-! ### Connecting set `X`, `2`-connections `#2-conn`, `#comp(X)`, and `IsProper` -/

section ConnectingSetAndProper

variable {α β : Type*}

/-- Connecting set `X = { n ∈ M_U : ∃ m ∈ M_D, M.bondGraph.Adj n m }` (`main.tex` line 1665). -/
noncomputable def connectingSet (M : Molecule α β) (ℓD ℓU : ℕ) : Finset α := by
  classical
  exact (M.layerAtoms ℓU).filter (fun u ↦ ∃ d ∈ M.layerAtoms ℓD, M.bondGraph.Adj u d)

@[simp]
theorem mem_connectingSet_iff {M : Molecule α β} {ℓD ℓU : ℕ} {u : α} :
    u ∈ M.connectingSet ℓD ℓU ↔
      u ∈ M.layerAtoms ℓU ∧ ∃ d ∈ M.layerAtoms ℓD, M.bondGraph.Adj u d := by
  classical
  simp [connectingSet]

theorem connectingSet_subset_upper (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.connectingSet ℓD ℓU ⊆ M.layerAtoms ℓU := fun _ hu ↦ (mem_connectingSet_iff.mp hu).1

/-- Whether bond `e` is a *2-connection* (`main.tex` lines 1306, 1670): a bond joining two
degree-2 atoms, one in `M_U` and one in `M_D`. -/
def isTwoConnection [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) (e : β) : Prop :=
  e ∈ M.bonds ∧ ∃ u ∈ M.layerAtoms ℓU, ∃ d ∈ M.layerAtoms ℓD,
    M.bondGraph.IsLink e u d ∧ M.degree u = 2 ∧ M.degree d = 2

theorem isTwoConnection_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) (e : β) :
    M.isTwoConnection ℓD ℓU e ↔
      e ∈ M.bonds ∧ ∃ u ∈ M.layerAtoms ℓU, ∃ d ∈ M.layerAtoms ℓD,
        M.bondGraph.IsLink e u d ∧ M.degree u = 2 ∧ M.degree d = 2 :=
  Iff.rfl

/-- Finset of all `2`-connections between `M_U` and `M_D`. -/
noncomputable def twoConnections [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : Finset β := by
  classical
  exact M.bonds.filter (fun e ↦ M.isTwoConnection ℓD ℓU e)

@[simp]
theorem mem_twoConnections_iff [DecidableEq α] {M : Molecule α β} {ℓD ℓU : ℕ} {e : β} :
    e ∈ M.twoConnections ℓD ℓU ↔ M.isTwoConnection ℓD ℓU e := by
  classical
  simp only [twoConnections, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- `#2-conn`: number of `2`-connections (`main.tex` line 1671). -/
noncomputable def numTwoConnections [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : ℕ :=
  (M.twoConnections ℓD ℓU).card

theorem numTwoConnections_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.numTwoConnections ℓD ℓU = (M.twoConnections ℓD ℓU).card := rfl

/-- `#comp(X)`: number of connected components of the induced subgraph on `X` (`main.tex` line
1672). -/
noncomputable def numComponentsX (M : Molecule α β) (ℓD ℓU : ℕ) : ℕ :=
  (M.bondGraph.induce (M.connectingSet ℓD ℓU : Set α)).componentCount

theorem numComponentsX_def (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.numComponentsX ℓD ℓU =
      (M.bondGraph.induce (M.connectingSet ℓD ℓU : Set α)).componentCount := rfl

/-- Universal upper bound `#comp(X) ≤ |X|`. -/
theorem numComponentsX_le_card (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.numComponentsX ℓD ℓU ≤ (M.connectingSet ℓD ℓU).card := by
  let H := M.bondGraph.induce (M.connectingSet ℓD ℓU : Set α)
  have hfin : Finite V(H) := by
    rw [Graph.vertexSet_induce]
    exact (M.connectingSet ℓD ℓU).finite_toSet
  have hle := H.componentCount_le_ncard_vertexSet
  simpa [H, numComponentsX, Graph.vertexSet_induce] using hle

/-- Sharp upper bound `#2-conn ≤ 2 |X|`: every `2`-connection enters `X ⊆ M_U` as one of the at
most `2` bottom edges of its upper endpoint. -/
theorem numTwoConnections_le_two_mul_card [DecidableEq α]
    (M : Molecule α β) {ℓD ℓU : ℕ} (h2 : M.isTwoLayer ℓD ℓU) :
    M.numTwoConnections ℓD ℓU ≤ 2 * (M.connectingSet ℓD ℓU).card := by
  classical
  have hsub : M.twoConnections ℓD ℓU ⊆
      (M.connectingSet ℓD ℓU).biUnion
        (fun u ↦ M.edges.filter (fun e ↦ M.edgeParent e = some u)) := by
    intro e he
    rw [mem_twoConnections_iff] at he
    obtain ⟨heB, u, huU, d, hdD, hlink, _, _⟩ := he
    have huX : u ∈ M.connectingSet ℓD ℓU :=
      mem_connectingSet_iff.mpr ⟨huU, d, hdD, hlink.adj⟩
    rw [bondGraph_isLink_iff] at hlink
    have hpe : M.edgeParent e = some u := by
      rcases hlink.2 with ⟨hcu, hpd⟩ | ⟨hcd, hpu⟩
      · have hle := M.layer_le_of_bond e hlink.1 u d hcu hpd
        rw [mem_layerAtoms_iff] at huU hdD
        have hlt := h2.1
        omega
      · exact hpu
    exact Finset.mem_biUnion.mpr ⟨u, huX, Finset.mem_filter.mpr ⟨hlink.1, hpe⟩⟩
  have hcard := Finset.card_le_card hsub
  refine hcard.trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  calc ∑ u ∈ M.connectingSet ℓD ℓU, (M.edges.filter (fun e ↦ M.edgeParent e = some u)).card
      = ∑ _u ∈ M.connectingSet ℓD ℓU, 2 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        exact M.card_bottomEdges
          (M.layerAtoms_subset_atoms ℓU (M.connectingSet_subset_upper ℓD ℓU hu))
    _ = 2 * (M.connectingSet ℓD ℓU).card := by simp [mul_comm]

/-- Whether an atom subset `A` (typically `M_D`) is *proper* (`main.tex` lines 1760–1767):
(1) no atoms of degree 1 or 2, (2) no two adjacent degree-3 atoms, and (3) no degree-4 atom
adjacent to two distinct degree-3 atoms. -/
def IsProper [DecidableEq α] (M : Molecule α β) (A : Finset α) : Prop :=
  (∀ a ∈ A, M.degree a ≠ 1 ∧ M.degree a ≠ 2) ∧
  (∀ a ∈ A, ∀ b ∈ A, M.bondGraph.Adj a b → M.degree a = 3 → M.degree b ≠ 3) ∧
  (∀ c ∈ A, M.degree c = 4 → ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    M.bondGraph.Adj c a → M.bondGraph.Adj c b → M.degree a = 3 → M.degree b ≠ 3)

theorem isProper_def [DecidableEq α] (M : Molecule α β) (A : Finset α) :
    M.IsProper A ↔
      (∀ a ∈ A, M.degree a ≠ 1 ∧ M.degree a ≠ 2) ∧
      (∀ a ∈ A, ∀ b ∈ A, M.bondGraph.Adj a b → M.degree a = 3 → M.degree b ≠ 3) ∧
      (∀ c ∈ A, M.degree c = 4 → ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        M.bondGraph.Adj c a → M.bondGraph.Adj c b → M.degree a = 3 → M.degree b ≠ 3) :=
  Iff.rfl

/-- Explicit witness decomposition whenever `¬ M.IsProper A` holds and `∀ a ∈ A, 3 ≤ M.degree a`:
either a `{33}` pair or a `{343}` triple exists inside `A`. -/
theorem exists_pair_or_triple_of_not_isProper [DecidableEq α] {M : Molecule α β} {A : Finset α}
    (hnot : ¬ M.IsProper A) (hge3 : ∀ a ∈ A, 3 ≤ M.degree a) :
    (∃ r ∈ A, ∃ r' ∈ A, r ≠ r' ∧ M.degree r = 3 ∧ M.degree r' = 3 ∧ M.bondGraph.Adj r r') ∨
      (∃ r ∈ A, ∃ r' ∈ A, ∃ r'' ∈ A,
        r ≠ r' ∧ r' ≠ r'' ∧ r ≠ r'' ∧
        M.degree r = 3 ∧ M.degree r' = 4 ∧ M.degree r'' = 3 ∧
        M.bondGraph.Adj r r' ∧ M.bondGraph.Adj r' r'') := by
  classical
  have h1 : ∀ a ∈ A, M.degree a ≠ 1 ∧ M.degree a ≠ 2 := fun a ha ↦ by
    have := hge3 a ha; omega
  by_cases h2 : ∀ a ∈ A, ∀ b ∈ A, M.bondGraph.Adj a b → M.degree a = 3 → M.degree b ≠ 3
  · right
    have hnot3 : ¬ ∀ c ∈ A, M.degree c = 4 → ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        M.bondGraph.Adj c a → M.bondGraph.Adj c b → M.degree a = 3 → M.degree b ≠ 3 :=
      fun h3 ↦ hnot ⟨h1, h2, h3⟩
    push Not at hnot3
    obtain ⟨r', hr'A, hdr', r, hrA, r'', hr''A, hne, hadj1, hadj2, hdr, hdr''⟩ := hnot3
    have hrr' : r ≠ r' := fun hEq ↦ by rw [hEq, hdr'] at hdr; cases hdr
    have hr'r'' : r' ≠ r'' := fun hEq ↦ by rw [← hEq, hdr'] at hdr''; cases hdr''
    exact ⟨r, hrA, r', hr'A, r'', hr''A, hrr', hr'r'', hne, hdr, hdr', hdr'', hadj1.symm, hadj2⟩
  · left
    push Not at h2
    obtain ⟨r, hrA, r', hr'A, hadj, hdr, hdr'⟩ := h2
    have hrr' : r ≠ r' := fun hEq ↦ by
      obtain ⟨e, he⟩ := hadj
      rw [← hEq] at he
      exact M.loopless_bondGraph.not_isLoopAt e r (Graph.isLink_self_iff.mpr he)
    exact ⟨r, hrA, r', hr'A, hrr', hdr, hdr', hadj⟩

/-- Whether an atom subset `A` (typically `M_D`) contains two distinct adjacent degree-3 atoms
(`{33}` submolecule, Step (3) / Priority (1) in `Table 3`, `main.tex` lines 1863, 1967). -/
def HasAdjacentDegThree [DecidableEq α] (M : Molecule α β) (A : Finset α) : Prop :=
  ∃ r ∈ A, ∃ r' ∈ A, r ≠ r' ∧ M.degree r = 3 ∧ M.degree r' = 3 ∧ M.bondGraph.Adj r r'

theorem hasAdjacentDegThree_def [DecidableEq α] (M : Molecule α β) (A : Finset α) :
    M.HasAdjacentDegThree A ↔
      ∃ r ∈ A, ∃ r' ∈ A, r ≠ r' ∧ M.degree r = 3 ∧ M.degree r' = 3 ∧ M.bondGraph.Adj r r' :=
  Iff.rfl

theorem not_hasAdjacentDegThree_of_isProper [DecidableEq α] {M : Molecule α β} {A : Finset α}
    (h : M.IsProper A) : ¬ M.HasAdjacentDegThree A := by
  rintro ⟨r, hrA, r', hr'A, _, hdr, hdr', hadj⟩
  exact h.2.1 r hrA r' hr'A hadj hdr hdr'

/-- Finset of cross-layer bonds joining an atom in `M_D` and an atom in `M_U`. -/
noncomputable def crossLayerBonds (M : Molecule α β) (ℓD ℓU : ℕ) : Finset β := by
  classical
  exact M.bonds.filter (fun e ↦
    ∃ u ∈ M.layerAtoms ℓU, ∃ d ∈ M.layerAtoms ℓD, M.bondGraph.IsLink e u d)

@[simp]
theorem mem_crossLayerBonds_iff {M : Molecule α β} {ℓD ℓU : ℕ} {e : β} :
    e ∈ M.crossLayerBonds ℓD ℓU ↔
      e ∈ M.bonds ∧ ∃ u ∈ M.layerAtoms ℓU, ∃ d ∈ M.layerAtoms ℓD, M.bondGraph.IsLink e u d := by
  classical
  simp [crossLayerBonds]

theorem twoConnections_subset_crossLayerBonds [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.twoConnections ℓD ℓU ⊆ M.crossLayerBonds ℓD ℓU := by
  intro e he
  rw [mem_twoConnections_iff] at he
  obtain ⟨heB, u, huU, d, hdD, hlink, _, _⟩ := he
  exact mem_crossLayerBonds_iff.mpr ⟨heB, u, huU, d, hdD, hlink⟩

theorem numTwoConnections_le_card_crossLayerBonds [DecidableEq α]
    (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.numTwoConnections ℓD ℓU ≤ (M.crossLayerBonds ℓD ℓU).card :=
  Finset.card_le_card (M.twoConnections_subset_crossLayerBonds ℓD ℓU)

end ConnectingSetAndProper

/-! ### Submolecule classification (`Table 1`) and Toy Model Regimes -/

section ClassificationAndRegimes

variable {α β : Type*}

/-- Phase-integral quality classification (`Table 1`, `main.tex` lines 1773–1807). -/
inductive SubmoleculeQuality where
  | good
  | normal
  | bad
  deriving DecidableEq, Repr

/-- Bonds of `M` having both endpoints inside `S`. -/
noncomputable def internalBonds (M : Molecule α β) (S : Finset α) : Finset β := by
  classical
  exact M.bonds.filter (fun e ↦
    (∃ x ∈ S, M.edgeChild e = some x) ∧ (∃ y ∈ S, M.edgeParent e = some y))

@[simp]
theorem mem_internalBonds_iff {M : Molecule α β} {S : Finset α} {e : β} :
    e ∈ M.internalBonds S ↔
      e ∈ M.bonds ∧ (∃ x ∈ S, M.edgeChild e = some x) ∧ (∃ y ∈ S, M.edgeParent e = some y) := by
  classical
  simp [internalBonds]

/-- `Table 1` quality of an empty end `e` (`M.isEmptyEnd e`, `main.tex` lines 1785, 1799):
`.good` when `e` belongs to a pair in `M.initialLinks`, and `.bad` otherwise. -/
noncomputable def emptyEndQuality (M : Molecule α β) (e : β) : SubmoleculeQuality := by
  classical
  exact if ∃ p ∈ M.initialLinks, p.1 = e ∨ p.2 = e then .good else .bad

theorem emptyEndQuality_eq_good_iff {M : Molecule α β} {e : β} :
    M.emptyEndQuality e = .good ↔ ∃ p ∈ M.initialLinks, p.1 = e ∨ p.2 = e := by
  unfold emptyEndQuality
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Any empty end belonging to an initial link `p ∈ M.initialLinks` has `.good` quality
(`Table 1`, `main.tex` line 1785). -/
theorem emptyEndQuality_eq_good_of_mem_initialLinks {M : Molecule α β} {e : β} {p : β × β}
    (hp : p ∈ M.initialLinks) (hep : p.1 = e ∨ p.2 = e) :
    M.emptyEndQuality e = .good :=
  emptyEndQuality_eq_good_iff.mpr ⟨p, hp, hep⟩

theorem emptyEndQuality_eq_bad_of_not_initialLinks {M : Molecule α β} {e : β}
    (hnot : ¬ ∃ p ∈ M.initialLinks, p.1 = e ∨ p.2 = e) :
    M.emptyEndQuality e = .bad := by
  unfold emptyEndQuality
  split_ifs
  rfl

/-- Phase-integral quality (`Table 1`, `main.tex` lines 1773–1807, and cut tables `main.tex`
lines 1939–1956, 5999–6035) of cutting an atom subset `S ⊆ M.atoms` as free (`M.cutAtoms S`):
* singletons `S = {a}`: `.normal` when `M.degree a ≤ 3` (`{2}`, `{3}`) and `.bad` when
  `M.degree a = 4` (`{4}`);
* connected 2-atom submolecules `S = {a, b}`: `.good` when boundary degree satisfies
  `∑ x ∈ S, M.degree x ≤ 2 * (M.internalBonds S).card + 4` (`{33}` with two fixed ends on the
  `3`-atoms, or `{44}` with a double bond), `.normal` when equal to `2 * card + 5`, and `.bad`
  otherwise. -/
noncomputable def freeCutQuality [DecidableEq α] (M : Molecule α β) (S : Finset α) :
    SubmoleculeQuality := by
  classical
  exact if S.card = 1 then
    if ∑ x ∈ S, M.degree x ≤ 3 then .normal else .bad
  else if S.card = 2 ∧ (M.bondGraph.induce (S : Set α)).Connected then
    if ∑ x ∈ S, M.degree x ≤ 2 * (M.internalBonds S).card + 4 then .good
    else if ∑ x ∈ S, M.degree x = 2 * (M.internalBonds S).card + 5 then .normal
    else .bad
  else .bad

theorem freeCutQuality_singleton [DecidableEq α] (M : Molecule α β) (a : α) :
    M.freeCutQuality {a} = if M.degree a ≤ 3 then .normal else .bad := by
  unfold freeCutQuality
  split_ifs <;> simp_all

private lemma induce_pair_connected [DecidableEq α] {M : Molecule α β} {a b : α}
    (hadj : M.bondGraph.Adj a b) :
    (M.bondGraph.induce (({a, b} : Finset α) : Set α)).Connected := by
  let H := M.bondGraph.induce (({a, b} : Finset α) : Set α)
  obtain ⟨e, he⟩ := hadj
  have haS : a ∈ (({a, b} : Finset α) : Set α) := by simp
  have hbS : b ∈ (({a, b} : Finset α) : Set α) := by simp
  have hlinkH : H.IsLink e a b := by
    rw [Graph.induce_isLink]
    exact ⟨he, haS, hbS⟩
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨a, by simp⟩, fun x y hx hy ↦ ?_⟩
  have hx' : x = a ∨ x = b := by simpa [H] using hx
  have hy' : y = a ∨ y = b := by simpa [H] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact Graph.Reachable.refl (by simp)
  · exact hlinkH.reachable
  · exact hlinkH.symm.reachable
  · exact Graph.Reachable.refl (by simp)

theorem internalBonds_pair_nonempty [DecidableEq α] {M : Molecule α β} {a b : α}
    (hadj : M.bondGraph.Adj a b) : (M.internalBonds {a, b}).Nonempty := by
  obtain ⟨e, he⟩ := hadj
  rw [bondGraph_isLink_iff] at he
  refine ⟨e, mem_internalBonds_iff.mpr ?_⟩
  rcases he.2 with ⟨hca, hpb⟩ | ⟨hcb, hpa⟩
  · exact ⟨mem_bonds_iff.mpr ⟨he.1, by simp [hca], by simp [hpb]⟩,
      ⟨a, by simp, hca⟩, ⟨b, by simp, hpb⟩⟩
  · exact ⟨mem_bonds_iff.mpr ⟨he.1, by simp [hcb], by simp [hpa]⟩,
      ⟨b, by simp, hcb⟩, ⟨a, by simp, hpa⟩⟩

/-- Any `{33}` pair (`a ≠ b ∈ M.atoms`, `M.degree a = 3`, `M.degree b = 3`, `M.bondGraph.Adj a b`)
has exactly one fixed end on each `3`-atom (`2` fixed ends total, `Table 1` line 1783) and is
classified as `.good` (`M.freeCutQuality {a, b} = .good`). -/
theorem freeCutQuality_pair33 [DecidableEq α] {M : Molecule α β} {a b : α}
    (ha : a ∈ M.atoms) (hb : b ∈ M.atoms) (hab : a ≠ b)
    (hda : M.degree a = 3) (hdb : M.degree b = 3) (hadj : M.bondGraph.Adj a b) :
    (M.fixedEndsAt a).card = 1 ∧ (M.fixedEndsAt b).card = 1 ∧
      M.freeCutQuality {a, b} = .good := by
  have hfa := M.degree_add_card_fixedEndsAt ha
  have hfb := M.degree_add_card_fixedEndsAt hb
  have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  have hconn := induce_pair_connected hadj
  have hpos : 1 ≤ (M.internalBonds {a, b}).card :=
    Finset.card_pos.mpr (internalBonds_pair_nonempty hadj)
  have hsum : ∑ x ∈ ({a, b} : Finset α), M.degree x = 6 := by
    rw [Finset.sum_pair hab, hda, hdb]
  refine ⟨by omega, by omega, ?_⟩
  unfold freeCutQuality
  split_ifs <;> first | rfl | omega | (exfalso; exact ‹¬(_ ∧ _)› ⟨hcard, hconn⟩)

/-- Any `{44}` pair linked by at least `2` parallel bonds (`Table 1` line 1784) is `.good`. -/
theorem freeCutQuality_pair44_of_doubleBond [DecidableEq α] {M : Molecule α β} {a b : α}
    (hab : a ≠ b) (hda : M.degree a = 4) (hdb : M.degree b = 4)
    (hadj : M.bondGraph.Adj a b) (h2 : 2 ≤ (M.internalBonds {a, b}).card) :
    M.freeCutQuality {a, b} = .good := by
  have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  have hconn := induce_pair_connected hadj
  have hsum : ∑ x ∈ ({a, b} : Finset α), M.degree x = 8 := by
    rw [Finset.sum_pair hab, hda, hdb]
  unfold freeCutQuality
  split_ifs <;> first | rfl | omega | (exfalso; exact ‹¬(_ ∧ _)› ⟨hcard, hconn⟩)

/-- Toy model I (`main.tex` lines 1812–1817): two-layer molecule with `X = M_U` and
`#2-conn = 0`. -/
def IsToyModelI [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  M.isTwoLayer ℓD ℓU ∧ M.connectingSet ℓD ℓU = M.layerAtoms ℓU ∧ M.numTwoConnections ℓD ℓU = 0

theorem isToyModelI_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.IsToyModelI ℓD ℓU ↔
      M.isTwoLayer ℓD ℓU ∧ M.connectingSet ℓD ℓU = M.layerAtoms ℓU ∧
        M.numTwoConnections ℓD ℓU = 0 :=
  Iff.rfl

/-- Toy model I+ regime (`main.tex` lines 2793–2796): two-layer molecule with `#2-conn = 0` and
`#comp(X) < |X|` whenever `1 < |X|` (together with explicit `r`-cluster predicate `numComponentsX
≤ r * |X|`). -/
def IsToyModelIPlusRegime [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  M.isTwoLayer ℓD ℓU ∧ M.numTwoConnections ℓD ℓU = 0 ∧
    (1 < (M.connectingSet ℓD ℓU).card → M.numComponentsX ℓD ℓU < (M.connectingSet ℓD ℓU).card)

theorem isToyModelIPlusRegime_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.IsToyModelIPlusRegime ℓD ℓU ↔
      M.isTwoLayer ℓD ℓU ∧ M.numTwoConnections ℓD ℓU = 0 ∧
        (1 < (M.connectingSet ℓD ℓU).card →
          M.numComponentsX ℓD ℓU < (M.connectingSet ℓD ℓU).card) :=
  Iff.rfl

/-- Literal Toy model II wording (`main.tex` lines 1302, 4619): `#comp(X) > |X|`. Proved
unsatisfiable by `numComponentsX_le_card`. -/
def IsToyModelIILiteral [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  M.isTwoLayer ℓD ℓU ∧ M.numTwoConnections ℓD ℓU = 0 ∧
    (M.connectingSet ℓD ℓU).card < M.numComponentsX ℓD ℓU

theorem isToyModelIILiteral_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.IsToyModelIILiteral ℓD ℓU ↔
      M.isTwoLayer ℓD ℓU ∧ M.numTwoConnections ℓD ℓU = 0 ∧
        (M.connectingSet ℓD ℓU).card < M.numComponentsX ℓD ℓU :=
  Iff.rfl

theorem isToyModelIILiteral_false [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    ¬ M.IsToyModelIILiteral ℓD ℓU := by
  rintro ⟨_, _, hlt⟩
  exact absurd (M.numComponentsX_le_card ℓD ℓU) (Nat.not_le_of_lt hlt)

/-- Combinatorial Toy model II regime (`main.tex` lines 4617–4620, 5205–5209): two-layer molecule
with `#2-conn = 0` whose upper layer `M_U` induces a forest (the assumption under which `3COMPUP`
runs after `DOWN` cuts `M_D`). -/
def IsToyModelIIRegime [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  M.isTwoLayer ℓD ℓU ∧ M.numTwoConnections ℓD ℓU = 0 ∧
    (M.bondGraph.induce (M.layerAtoms ℓU : Set α)).IsForest

theorem isToyModelIIRegime_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.IsToyModelIIRegime ℓD ℓU ↔
      M.isTwoLayer ℓD ℓU ∧ M.numTwoConnections ℓD ℓU = 0 ∧
        (M.bondGraph.induce (M.layerAtoms ℓU : Set α)).IsForest :=
  Iff.rfl

/-- Literal Toy model III regime (`main.tex` lines 5923–5926): two-layer molecule with strictly
more `2`-connections than upper connecting atoms (`|X| < #2-conn`). -/
def IsToyModelIIILiteral [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  M.isTwoLayer ℓD ℓU ∧ (M.connectingSet ℓD ℓU).card < M.numTwoConnections ℓD ℓU

theorem isToyModelIIILiteral_def [DecidableEq α] (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.IsToyModelIIILiteral ℓD ℓU ↔
      M.isTwoLayer ℓD ℓU ∧ (M.connectingSet ℓD ℓU).card < M.numTwoConnections ℓD ℓU :=
  Iff.rfl

/-- Combinatorial Toy model III regime (`main.tex` lines 5923–5926, 6068–6177): two-layer molecule
with strictly more cross-layer bonds than upper connecting atoms (`|X| < |crossLayerBonds|`).
Every `IsToyModelIIILiteral` molecule satisfies `IsToyModelIIIRegime`, as does the fixed-end-free
14-atom TikZ molecule `typeIIIMolecule` (`|X| = 4 < 6 = |crossLayerBonds|`). -/
def IsToyModelIIIRegime (M : Molecule α β) (ℓD ℓU : ℕ) : Prop :=
  M.isTwoLayer ℓD ℓU ∧ (M.connectingSet ℓD ℓU).card < (M.crossLayerBonds ℓD ℓU).card

theorem isToyModelIIIRegime_def (M : Molecule α β) (ℓD ℓU : ℕ) :
    M.IsToyModelIIIRegime ℓD ℓU ↔
      M.isTwoLayer ℓD ℓU ∧ (M.connectingSet ℓD ℓU).card < (M.crossLayerBonds ℓD ℓU).card :=
  Iff.rfl

theorem IsToyModelIIILiteral.isToyModelIIIRegime [DecidableEq α]
    {M : Molecule α β} {ℓD ℓU : ℕ} (h : M.IsToyModelIIILiteral ℓD ℓU) :
    M.IsToyModelIIIRegime ℓD ℓU :=
  ⟨h.1, lt_of_lt_of_le h.2 (M.numTwoConnections_le_card_crossLayerBonds ℓD ℓU)⟩

/-- Every component of `M` either meets `M.layerAtoms ℓU` or contains an atom of degree `< 4`.
This holds automatically whenever `M.bondGraph.Connected ∧ (M.layerAtoms ℓU).Nonempty`. -/
def EveryComponentReachesUpperOrLtFour [DecidableEq α] (M : Molecule α β) (ℓU : ℕ) : Prop :=
  ∀ x ∈ M.atoms, ∃ y ∈ M.atoms, M.bondGraph.Reachable x y ∧
    (y ∈ M.layerAtoms ℓU ∨ M.degree y < 4)

theorem everyComponentReachesUpperOrLtFour_def [DecidableEq α] (M : Molecule α β) (ℓU : ℕ) :
    M.EveryComponentReachesUpperOrLtFour ℓU ↔
      ∀ x ∈ M.atoms, ∃ y ∈ M.atoms, M.bondGraph.Reachable x y ∧
        (y ∈ M.layerAtoms ℓU ∨ M.degree y < 4) :=
  Iff.rfl

theorem everyComponentReachesUpperOrLtFour_of_connected [DecidableEq α]
    {M : Molecule α β} {ℓU : ℕ} (hconn : M.bondGraph.Connected)
    (hUne : (M.layerAtoms ℓU).Nonempty) :
    M.EveryComponentReachesUpperOrLtFour ℓU := by
  intro x hx
  obtain ⟨u, hu⟩ := hUne
  have huM := M.layerAtoms_subset_atoms ℓU hu
  exact ⟨u, huM, hconn.reachable hx huM, Or.inl hu⟩

end ClassificationAndRegimes

/-! ### Localized fixed-end preservation, trace replay, and bond-graph reduction -/

section TraceHelpers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- Localized version of `no_parent_of_noBottomFixedEnd_degree_eq_two`: if atom `a ∈ M.atoms` has
no bottom fixed end and `M.degree a = 2`, then `a` has no parents in `M.parentDigraph`. -/
theorem no_parent_of_not_bottomFixed_degree_eq_two (M : Molecule α β) {a : α}
    (ha : a ∈ M.atoms) (hnoBot : ∀ e, ¬ M.isBottomFixedEnd e a) (hdeg : M.degree a = 2) :
    ∀ p, ¬ M.parentDigraph.Adj a p := by
  have hnoTop_rev : ∀ e, ¬ M.reverse.isTopFixedEnd e a := fun e htop ↦
    hnoBot e ⟨htop.1, htop.2.2.1, htop.2.1, htop.2.2.2⟩
  have h := M.reverse.no_child_of_not_topFixed_degree_eq_two (by simpa using ha) hnoTop_rev
    (by simpa using hdeg)
  intro p hp
  exact h p (by simpa [reverse_parentDigraph] using hp)

/-- No bottom fixed end is created on `a ∈ (M.cutAtoms S).atoms` whenever every `c ∈ S` satisfies
`¬ M.parentDigraph.Adj c a` (no child in `S`). -/
theorem cutAtoms_noBottomFixedEnd_at (M : Molecule α β) {S : Finset α} {a : α}
    (hnoBot : ∀ e, ¬ M.isBottomFixedEnd e a)
    (hnoChild : ∀ c ∈ S, ¬ M.parentDigraph.Adj c a) :
    ∀ e, ¬ (M.cutAtoms S).isBottomFixedEnd e a := by
  intro e hbot
  rw [cutAtoms_isBottomFixedEnd_iff] at hbot
  rcases hbot.2 with hbase | ⟨heM, c, hcS, hcp, hpa⟩
  · exact hnoBot e hbase
  · have haM : a ∈ M.atoms := M.edgeParent_mem e heM a hpa
    have hcM : c ∈ M.atoms := (Finset.mem_inter.mp hcS).1
    exact hnoChild c (Finset.mem_inter.mp hcS).2 ⟨hcM, haM, e, heM, hcp, hpa⟩

/-- No top fixed end is created on `a ∈ (M.cutAtoms S).atoms` whenever every `p ∈ S` satisfies
`¬ M.parentDigraph.Adj a p` (no parent in `S`). -/
theorem cutAtoms_noTopFixedEnd_at (M : Molecule α β) {S : Finset α} {a : α}
    (hnoTop : ∀ e, ¬ M.isTopFixedEnd e a)
    (hnoPar : ∀ p ∈ S, ¬ M.parentDigraph.Adj a p) :
    ∀ e, ¬ (M.cutAtoms S).isTopFixedEnd e a := by
  intro e htop
  rw [cutAtoms_isTopFixedEnd_iff] at htop
  rcases htop.2 with hbase | ⟨heM, hca, p, hpS, hpa⟩
  · exact hnoTop e hbase
  · have haM : a ∈ M.atoms := M.edgeChild_mem e heM a hca
    have hpM : p ∈ M.atoms := (Finset.mem_inter.mp hpS).1
    exact hnoPar p (Finset.mem_inter.mp hpS).2 ⟨haM, hpM, e, heM, hca, hpa⟩

/-- Every molecule cut sequence `steps` can be extended to a valid `CuttingTrace` from any
forest `G ≤s M₀.bondGraph` disjoint from `M.bonds` (`M.bondGraph ≤ M₀.bondGraph`). -/
theorem cuttingTrace_exists_of_steps (M₀ : Molecule α β) :
    ∀ (steps : List (Finset α)) (M : Molecule α β) (G : Graph α β),
      M.bondGraph ≤ M₀.bondGraph → G ≤s M₀.bondGraph → G.IsForest →
      Disjoint E(G) (M.bonds : Set β) →
      ∃ G_final, CuttingTrace M G steps G_final := by
  intro steps
  induction steps with
  | nil =>
    intro M G _ _ _ _
    exact ⟨G, CuttingTrace.nil M G⟩
  | cons S rest ih =>
    intro M G hMle hGspan hGF hGdisj
    have hGV : (M.atoms : Set α) ⊆ V(G) := by
      rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
      exact hMle.vertexSet_mono
    let R := M.removedBonds S
    have hdisjR : Disjoint E(G) (R : Set β) :=
      hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds S))
    have hcardR : R.card = Fintype.card ↥R := (Fintype.card_coe R).symm
    let σ : Fin R.card ≃ ↥R := (finCongr hcardR).trans (Fintype.equivFin ↥R).symm
    let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R σ
    obtain ⟨hKsub, ⟨hKdisj, hKforest⟩, _, hKmax, -⟩ :=
      main_proposition_greedy hGF hGV hGdisj S σ
    have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
      Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds S))
    have hG'eq : augmentGraph G M (K : Set β) hKdisj =
        M₀.bondGraph.restrict (E(G) ∪ (K : Set β)) :=
      augmentGraph_eq_restrict hGspan hMle hKB hKdisj
    have hG'span : augmentGraph G M (K : Set β) hKdisj ≤s M₀.bondGraph := by
      rw [hG'eq]; exact M₀.bondGraph.restrict_isSpanningSubgraph _
    have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
        ((M.cutAtoms S).bonds : Set β) := by
      rw [edgeSet_augmentGraph hKdisj hKB]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact hGdisj.mono_right (Finset.coe_subset.mpr (by
          rw [M.cutAtoms_bonds S]; exact Finset.sdiff_subset))
      · rw [Set.disjoint_right]
        intro e heC heK
        exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds S)
          (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
    obtain ⟨G_final, htail⟩ := ih (M.cutAtoms S) (augmentGraph G M (K : Set β) hKdisj)
      ((cutAtoms_bondGraph_le M S).trans hMle) hG'span hKforest hdisj'
    exact ⟨G_final, CuttingTrace.cons M G S rest K hKsub hKdisj hKforest
      (fun e he hKins ↦ hKmax e he hKins) G_final htail⟩

/-- Every cut set recorded by `UpBlockTrace` is a subset of `S₀ ∩ M.atoms`. -/
theorem upBlockTrace_steps_subset {M : Molecule α β} {S₀ : Finset α}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (hb : UpBlockTrace M S₀ G steps G_final) :
    ∀ T ∈ steps, T ⊆ M.atoms := by
  induction hb with
  | done => intro T hT; simp at hT
  | stepSingle M S₀ G m hm _ _ _ _ _ _ _ rest G_final _ ih =>
    intro T hT
    rw [List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hm).1
    · exact (ih T hT).trans (by rw [cutAtoms_atoms]; exact Finset.sdiff_subset)
  | stepPairChild M S₀ G m m' hm _ _ hm' _ _ _ _ _ _ _ rest G_final _ ih =>
    intro T hT
    rw [List.mem_cons] at hT
    rcases hT with rfl | hT
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_inter.mp hm).1
      · exact hm'
    · exact (ih T hT).trans (by rw [cutAtoms_atoms]; exact Finset.sdiff_subset)
  | stepPairParent M S₀ G m m' hm _ _ hm' _ _ _ _ _ _ _ rest G_final _ ih =>
    intro T hT
    rw [List.mem_cons] at hT
    rcases hT with rfl | hT
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_inter.mp hm).1
      · exact hm'
    · exact (ih T hT).trans (by rw [cutAtoms_atoms]; exact Finset.sdiff_subset)

/-- Every cut set recorded by `UpTrace` is a subset of `M.atoms`. -/
theorem upTrace_steps_subset {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (hu : UpTrace M G steps G_final) :
    ∀ T ∈ steps, T ⊆ M.atoms := by
  induction hu with
  | nil => intro T hT; simp at hT
  | cutDegTwo M G n hn _ _ _ _ _ _ rest G_final _ ih =>
    intro T hT
    rw [List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact Finset.singleton_subset_iff.mpr hn
    · exact (ih T hT).trans (by rw [cutAtoms_atoms]; exact Finset.sdiff_subset)
  | cutBlock M G n _ _ _ steps_b rest G_mid G_final hblock _ ih =>
    intro T hT
    rw [List.mem_append] at hT
    rcases hT with hT | hT
    · exact upBlockTrace_steps_subset hblock T hT
    · exact (ih T hT).trans (residualMolecule_atoms_subset M steps_b)

/-- Every cut set recorded by `DownTrace` is a subset of `M.atoms`. -/
theorem downTrace_steps_subset {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (hd : DownTrace M G steps G_final) :
    ∀ T ∈ steps, T ⊆ M.atoms := by
  have h := upTrace_steps_subset hd
  intro T hT
  simpa [reverse_atoms] using h T hT

/-- An atom survives `residualMolecule M steps` iff it belongs to `M.atoms` and avoids every step
in `steps`. -/
theorem mem_residualMolecule_atoms_iff (M : Molecule α β) (steps : List (Finset α)) {a : α} :
    a ∈ (residualMolecule M steps).atoms ↔ a ∈ M.atoms ∧ ∀ T ∈ steps, a ∉ T := by
  induction steps generalizing M with
  | nil => simp [residualMolecule_nil]
  | cons S rest ih =>
    rw [residualMolecule_cons, ih (M.cutAtoms S), cutAtoms_atoms, Finset.mem_sdiff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- If every cut set in `steps` is contained in `D` and `residualMolecule (M.cutSubmolecule D)
steps` has no surviving atoms, then `(residualMolecule M steps).atoms = M.atoms \ D`. -/
theorem residualMolecule_atoms_eq_sdiff_of_exhaustive (M : Molecule α β) (D : Finset α)
    (steps : List (Finset α)) (hsteps : ∀ T ∈ steps, T ⊆ D)
    (hempty : (residualMolecule (M.cutSubmolecule D) steps).atoms = ∅) :
    (residualMolecule M steps).atoms = M.atoms \ D := by
  ext a
  rw [mem_residualMolecule_atoms_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨haM, hnot⟩
    refine ⟨haM, fun haD ↦ ?_⟩
    have ha_sub : a ∈ (residualMolecule (M.cutSubmolecule D) steps).atoms := by
      rw [mem_residualMolecule_atoms_iff, cutSubmolecule_atoms]
      exact ⟨Finset.mem_inter.mpr ⟨haM, haD⟩, hnot⟩
    rw [hempty] at ha_sub
    exact Finset.notMem_empty a ha_sub
  · rintro ⟨haM, haD⟩
    exact ⟨haM, fun T hT haT ↦ haD (hsteps T hT haT)⟩

/-- Any residual bond graph equals the induced subgraph of `M.bondGraph` on surviving atoms. -/
theorem residualMolecule_bondGraph_eq_induce (M : Molecule α β) (steps : List (Finset α)) :
    (residualMolecule M steps).bondGraph =
      M.bondGraph.induce ((residualMolecule M steps).atoms : Set α) := by
  induction steps generalizing M with
  | nil =>
    rw [residualMolecule_nil, ← Molecule.vertexSet_bondGraph, Graph.induce_vertexSet]
  | cons S rest ih =>
    rw [residualMolecule_cons, ih (M.cutAtoms S), M.cutAtoms_bondGraph_eq_deleteVerts S]
    refine Graph.ext ?_ fun e x y ↦ ?_
    · rw [Graph.vertexSet_induce, Graph.vertexSet_induce]
    · simp only [Graph.induce_isLink, Graph.deleteVerts_isLink, Finset.mem_coe]
      constructor
      · rintro ⟨⟨he, _, _⟩, hx, hy⟩
        exact ⟨he, hx, hy⟩
      · rintro ⟨he, hx, hy⟩
        have hx' : x ∈ (M.cutAtoms S).atoms := residualMolecule_atoms_subset _ rest hx
        have hy' : y ∈ (M.cutAtoms S).atoms := residualMolecule_atoms_subset _ rest hy
        rw [cutAtoms_atoms, Finset.mem_sdiff] at hx' hy'
        exact ⟨⟨he, hx'.2, hy'.2⟩, hx, hy⟩

/-- Every top fixed end in `residualMolecule M steps` either was already a top fixed end in `M`
or arose from cutting a parent atom `p ∈ M.atoms \ (residualMolecule M steps).atoms`. -/
theorem residualMolecule_isTopFixedEnd_cases (M : Molecule α β) (steps : List (Finset α))
    {e : β} {a : α} (h : (residualMolecule M steps).isTopFixedEnd e a) :
    a ∈ (residualMolecule M steps).atoms ∧
      (M.isTopFixedEnd e a ∨
        ∃ p ∈ M.atoms \ (residualMolecule M steps).atoms, M.parentDigraph.Adj a p) := by
  induction steps generalizing M with
  | nil =>
    rw [residualMolecule_nil] at h ⊢
    exact ⟨M.edgeChild_mem e h.1 a h.2.1, Or.inl h⟩
  | cons S rest ih =>
    rw [residualMolecule_cons] at h ⊢
    obtain ⟨ha_res, hbase | ⟨p, hp_sdiff, hadj⟩⟩ := ih (M.cutAtoms S) h
    · refine ⟨ha_res, ?_⟩
      rw [cutAtoms_isTopFixedEnd_iff] at hbase
      rcases hbase.2 with hM | ⟨heM, hca, p, hpS, hpa⟩
      · exact Or.inl hM
      · right
        obtain ⟨hpM, hpS'⟩ := Finset.mem_inter.mp hpS
        have hp_not_res : p ∉ (residualMolecule (M.cutAtoms S) rest).atoms := fun hmem ↦
          (Finset.mem_sdiff.mp (by simpa [cutAtoms_atoms] using
            residualMolecule_atoms_subset _ rest hmem)).2 hpS'
        have haM : a ∈ M.atoms := M.edgeChild_mem e heM a hca
        exact ⟨p, Finset.mem_sdiff.mpr ⟨hpM, hp_not_res⟩, ⟨haM, hpM, e, heM, hca, hpa⟩⟩
    · refine ⟨ha_res, Or.inr ?_⟩
      rw [Finset.mem_sdiff] at hp_sdiff
      have hp_sub : p ∈ (M.cutAtoms S).atoms := hp_sdiff.1
      rw [cutAtoms_atoms, Finset.mem_sdiff] at hp_sub
      obtain ⟨ha_cut, _, e', he', hc', hp'⟩ := M.cutAtoms S |>.parentDigraph_adj_iff.mp hadj
      have haM : a ∈ M.atoms := (Finset.mem_sdiff.mp (by simpa [cutAtoms_atoms] using ha_cut)).1
      have hcM := (M.cutAtoms_edgeChild_eq_some_iff S e' a).mp hc'
      have hpM := (M.cutAtoms_edgeParent_eq_some_iff S e' p).mp hp'
      have heM : e' ∈ M.edges := by
        have hmem : e' ∈ (M.cutAtoms S).incidentEdges a :=
          Molecule.mem_incidentEdges_iff.mpr ⟨he', Or.inl hc'⟩
        rw [M.cutAtoms_incidentEdges (by simpa [cutAtoms_atoms] using ha_cut),
          Molecule.mem_incidentEdges_iff] at hmem
        exact hmem.1
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hp_sub.1, hp_sdiff.2⟩,
        ⟨haM, hp_sub.1, e', heM, hcM.1, hpM.1⟩⟩

/-- When `M.isTwoLayer ℓD ℓU` holds with `M.noTopFixedEnd` and `steps` cuts only atoms in
`M.layerAtoms ℓD` (exhaustively or in part), `(residualMolecule M steps).noTopFixedEnd` holds
provided `(residualMolecule M steps).atoms ⊆ M.layerAtoms ℓU` (and in particular when
`(residualMolecule M steps).atoms = M.layerAtoms ℓU`). -/
theorem residualMolecule_noTopFixedEnd_of_upper (M : Molecule α β) {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU) (hnoTop : M.noTopFixedEnd) (steps : List (Finset α))
    (hsteps : ∀ T ∈ steps, T ⊆ M.layerAtoms ℓD)
    (hupper : (residualMolecule M steps).atoms ⊆ M.layerAtoms ℓU) :
    (residualMolecule M steps).noTopFixedEnd := by
  intro e a htop
  obtain ⟨ha_res, hbase | ⟨p, hp_sdiff, hadj⟩⟩ :=
    residualMolecule_isTopFixedEnd_cases M steps htop
  · exact hnoTop e a hbase
  · have hp_not_res : p ∉ (residualMolecule M steps).atoms := (Finset.mem_sdiff.mp hp_sdiff).2
    have hpM : p ∈ M.atoms := (Finset.mem_sdiff.mp hp_sdiff).1
    have hp_notU : p ∉ M.layerAtoms ℓU := by
      intro hpU
      have hp_mem : p ∈ (residualMolecule M steps).atoms := by
        rw [mem_residualMolecule_atoms_iff]
        exact ⟨hpM, fun T hT hpT ↦
          Finset.disjoint_left.mp h2.disjoint hpU (hsteps T hT hpT)⟩
      exact hp_not_res hp_mem
    have hpD : p ∈ M.layerAtoms ℓD := by
      rcases h2.2 p hpM with hU | hD
      · exact False.elim (hp_notU (mem_layerAtoms_iff.mpr ⟨hpM, hU⟩))
      · exact mem_layerAtoms_iff.mpr ⟨hpM, hD⟩
    exact h2.no_adj_upper_to_lower (hupper ha_res) hpD hadj

omit [DecidableEq β] in
/-- Any atom in a fixed-end-free molecule has degree `4`. -/
theorem degree_eq_four_of_noFixed (M : Molecule α β)
    (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd) {a : α} (ha : a ∈ M.atoms) :
    M.degree a = 4 := by
  have hall := (M.noTop_and_noBottom_iff_all_not_fixed).mp ⟨hnoTop, hnoBot⟩
  have hfix : M.fixedEndsAt a = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_fixedEndsAt_iff] at he
    have hf := hall e he.1
    rw [he.2.2] at hf
    cases hf
  have hsum := M.degree_add_card_fixedEndsAt ha
  rw [hfix, Finset.card_empty] at hsum
  omega

/-- Any extracted submolecule `M.cutSubmolecule D` of a fixed-end-free molecule has no bottom
fixed ends. -/
theorem cutSubmolecule_noBottomFixedEnd_of_noFixed (M : Molecule α β)
    (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd) (D : Finset α) :
    (M.cutSubmolecule D).noBottomFixedEnd := by
  intro e a ⟨he_sub, _, hp_sub, hfix⟩
  have ha_sub : a ∈ (M.cutSubmolecule D).atoms :=
    (M.cutSubmolecule D).edgeParent_mem e he_sub a hp_sub
  have ha_inter : a ∈ M.atoms ∩ D := by simpa [cutSubmolecule_atoms] using ha_sub
  have hdeg : (M.cutSubmolecule D).degree a = 4 := by
    rw [M.cutSubmolecule_degree_eq ha_inter]
    exact M.degree_eq_four_of_noFixed hnoTop hnoBot (Finset.mem_inter.mp ha_inter).1
  have hsum := (M.cutSubmolecule D).degree_add_card_fixedEndsAt ha_sub
  have he_fix : e ∈ (M.cutSubmolecule D).fixedEndsAt a :=
    mem_fixedEndsAt_iff.mpr ⟨he_sub, Or.inr hp_sub, hfix⟩
  have hpos := Finset.card_pos.mpr ⟨e, he_fix⟩
  omega

/-- Any extracted submolecule `M.cutSubmolecule D` of a fixed-end-free molecule has no top fixed
ends. -/
theorem cutSubmolecule_noTopFixedEnd_of_noFixed (M : Molecule α β)
    (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd) (D : Finset α) :
    (M.cutSubmolecule D).noTopFixedEnd := by
  intro e a ⟨he_sub, hc_sub, _, hfix⟩
  have ha_sub : a ∈ (M.cutSubmolecule D).atoms :=
    (M.cutSubmolecule D).edgeChild_mem e he_sub a hc_sub
  have ha_inter : a ∈ M.atoms ∩ D := by simpa [cutSubmolecule_atoms] using ha_sub
  have hdeg : (M.cutSubmolecule D).degree a = 4 := by
    rw [M.cutSubmolecule_degree_eq ha_inter]
    exact M.degree_eq_four_of_noFixed hnoTop hnoBot (Finset.mem_inter.mp ha_inter).1
  have hsum := (M.cutSubmolecule D).degree_add_card_fixedEndsAt ha_sub
  have he_fix : e ∈ (M.cutSubmolecule D).fixedEndsAt a :=
    mem_fixedEndsAt_iff.mpr ⟨he_sub, Or.inl hc_sub, hfix⟩
  have hpos := Finset.card_pos.mpr ⟨e, he_fix⟩
  omega

end TraceHelpers

end Molecule

end Papers.arxiv_2609_38061
