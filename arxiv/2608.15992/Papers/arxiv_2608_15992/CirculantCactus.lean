module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15992.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Combinatorics.SimpleGraph.ParitySigned

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open

/-!
# Circulant Graphs and Structural Characterization of $2$- and $k$-Cacti

This module formalizes the vertex-transitive, circulant, and structural cactus results in
Section 2 of Metrose Metsidik and Xian'an Jin, "Two conjectures on graphs and their edge-path
matrices" (`arXiv:2608.15992`):

1. **Vertex-transitive graphs**: connected finite vertex-transitive graphs have edge-path matrix
   `G.degree v₀ • offDiagOnes V` and are `(G.degree v₀)`-cacti.
2. **Circulant graphs**: every `circulantGraphFin n S` is vertex-transitive; if `2 ≤ n` and `S`
   contains an element coprime to `n`, then `circulantGraphFin n S` contains a spanning Hamilton
   cycle (`cycleGraph n`), is connected, has edge connectivity `S.card`, has edge-path matrix
   `S.card • offDiagOnes (ZMod n)`, and is an `S.card`-cactus.
3. **Characterization of $k$-cacti**: for `1 ≤ q` on a nonempty finite vertex type,
   `edgePathMatrix G = q • offDiagOnes V ↔ IsKCactus G q` (proved by strong induction on
   `Nat.card V` via leaf-block branch-component peeling in `G.blockCutGraph`).
4. **Characterization of $2$-cacti**: on a nontrivial finite vertex type,
   `edgePathMatrix G = 2 • offDiagOnes V ↔ IsTwoCactus G` (using Whitney's open ear decomposition
   of `2`-vertex-connected blocks).
5. **Edge-count bounds for $2$-cacti**: every nontrivial finite $2$-cactus on `n` vertices satisfies
   `n ≤ |E(G)|` and `2 * |E(G)| ≤ 3 * (n - 1)`.

## Main declarations

- `edgePathMatrix_eq_degree_smul_offDiagOnes_of_isVertexTransitive`,
  `edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus`, `isKCactus_of_isVertexTransitive`
- `isVertexTransitive_circulantGraphFin`, `cycleGraph_iso_circulantGraphFin_pair`,
  `cycleGraph_hom_circulantGraphFin`, `connected_circulantGraphFin_of_coprime`,
  `connected_circulantGraphFin_of_coprime_one_le`,
  `edgeConnectivity_circulantGraphFin_of_coprime`,
  `edgePathMatrix_circulantGraphFin_of_coprime`, `isKCactus_circulantGraphFin_of_coprime`
- `IsKCactus.edgePathMatrix_eq`, `edgePathMatrix_eq_smul_offDiagOnes_iff_isKCactus`
- `edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus`
- `IsTwoCactus.ncard_edgeSet_bounds`, `twoCactus_edge_bounds`
- Concrete `[Nontrivial]` witnesses on `Fin 4` and `ZMod 5`

## Source correspondence

Corresponds to the structural lemmas, propositions, and $2$- and $k$-cactus characterizations of
`arXiv:2608.15992` (Section 2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset Matrix SimpleGraph
open scoped PaperLib.MatrixEntrywiseOrder

universe u

variable {V W : Type*}

section VertexTransitive

private theorem Iso.degree_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] :
    H.degree (e v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v).symm

/-- For a finite nontrivial connected vertex-transitive graph `G` with representative vertex
`v₀`, `edgePathMatrix G = G.degree v₀ • offDiagOnes V`. -/
theorem edgePathMatrix_eq_degree_smul_offDiagOnes_of_isVertexTransitive
    [Finite V] [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (v₀ : V)
    [Fintype (G.neighborSet v₀)] :
    edgePathMatrix G = G.degree v₀ • offDiagOnes V := by
  have := Fintype.ofFinite V
  classical
  rw [edgePathMatrix_eq_smul_offDiagOnes_iff]
  intro u v huv
  obtain ⟨φ, hφ⟩ := hvt v₀ u
  have hdeg_u : G.degree u = G.degree v₀ := by
    have h1 := Iso.degree_eq φ v₀
    rw [hφ] at h1
    convert h1
  have hle : edgePathMatrix G u v ≤ G.degree v₀ := by
    rw [← hdeg_u]
    exact edgePathMatrix_le_degree G v
  have hge : G.degree v₀ ≤ edgePathMatrix G u v := by
    have hec : G.edgeConnectivity = G.degree v₀ := by
      have h' := hvt.edgeConnectivity_eq_degree hconn v₀
      rwa [congrArg (fun inst ↦ ((@SimpleGraph.degree V G v₀ inst : ℕ) : ℕ∞))
        (Subsingleton.elim _ _)] at h'
    have hreach : ((G.degree v₀ : ℕ) : ℕ∞) ≤ G.edgeReachability u v :=
      hec ▸ G.edgeConnectivity_le_edgeReachability u v
    rw [← coe_edgePathMatrix_of_ne G huv, Nat.cast_le] at hreach
    exact hreach
  omega

/-- If `G` is connected and `edgePathMatrix G = q • offDiagOnes V`, then `G` is a `q`-cactus. -/
theorem edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus
    [Finite V] [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hconn : G.Connected) (hEP : edgePathMatrix G = q • offDiagOnes V) :
    IsKCactus G q := by
  refine ⟨hconn, fun B hB ↦ ?_⟩
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    rw [edgePathMatrix_induce_isBlock hB u v,
      (edgePathMatrix_eq_smul_offDiagOnes_iff G q).mp hEP u.1 v.1 huv']
    simp only [Matrix.smul_apply, offDiagOnes_apply, smul_eq_mul, mul_ite, mul_zero, mul_one,
      right_eq_ite_iff]
    exact fun h ↦ absurd h huv

/-- Every finite nontrivial connected vertex-transitive graph is a `q`-cactus for its common
degree `q = G.degree v₀`. -/
theorem isKCactus_of_isVertexTransitive
    [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (v₀ : V)
    [Fintype (G.neighborSet v₀)] :
    IsKCactus G (G.degree v₀) := by
  classical
  exact edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus hconn
    (edgePathMatrix_eq_degree_smul_offDiagOnes_of_isVertexTransitive hconn hvt v₀)

end VertexTransitive

section Circulants

/-- Every circulant graph `circulantGraphFin n S` is vertex-transitive. -/
theorem isVertexTransitive_circulantGraphFin (n : ℕ) (S : Finset (ZMod n)) :
    (circulantGraphFin n S).IsVertexTransitive := by
  rw [circulantGraphFin_def]
  exact SimpleGraph.circulantGraph_isVertexTransitive (S : Set (ZMod n))

private theorem natCast_val_sub {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    ((a - b).val : ZMod n) = (a.val : ZMod n) - (b.val : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  refine eq_sub_of_add_eq ?_
  rw [← Nat.cast_add, ← ZMod.natCast_mod]
  have hadd : (a - b) + b = a := sub_add_cancel a b
  have hval := congrArg Fin.val hadd
  rw [Fin.val_add] at hval
  rw [hval]

/-- For `n ≥ 2` and `Nat.Coprime i n`, `cycleGraph n` is isomorphic to the circulant graph
`circulantGraphFin n {(i : ZMod n), -(i : ZMod n)}`. -/
def cycleGraph_iso_circulantGraphFin_pair {n i : ℕ} (hn : 2 ≤ n) (hi : Nat.Coprime i n) :
    cycleGraph n ≃g circulantGraphFin n {(i : ZMod n), -(i : ZMod n)} := by
  have : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime i hi
  let e : Fin n ≃ ZMod n :=
    { toFun := fun k ↦ (k.val : ZMod n) * (u : ZMod n)
      invFun := fun z ↦ ⟨(z * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val, ZMod.val_lt _⟩
      left_inv := fun k ↦ by
        refine Fin.ext ?_
        dsimp only
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
          ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun z ↦ by
        dsimp only
        rw [ZMod.natCast_zmod_val, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          mul_one] }
  have hu : (u : ZMod n) = (i : ZMod n) := ZMod.coe_unitOfCoprime i hi
  have he_sub : ∀ a b : Fin n, e a - e b = ((a - b).val : ZMod n) * (i : ZMod n) :=
    fun a b ↦ by
      change (a.val : ZMod n) * (u : ZMod n) - (b.val : ZMod n) * (u : ZMod n) = _
      rw [← sub_mul, natCast_val_sub hn a b, hu]
  have h1_val : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨e, fun {a b} ↦ ?_⟩
  rw [circulantGraphFin_adj, cycleGraph_adj']
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hmem⟩
    have hstep : ∀ x y : Fin n,
        e x - e y = (i : ZMod n) ∨ e x - e y = -(i : ZMod n) →
        (x - y).val = 1 ∨ (y - x).val = 1 := by
      intro x y hxy
      rcases hxy with hpos | hneg
      · left
        rw [he_sub] at hpos
        have hmul := congrArg (· * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) hpos
        rw [← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
        have hv := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (x - y).isLt, ZMod.val_one'' (by omega)] at hv
        exact hv
      · right
        have hpos : e y - e x = (i : ZMod n) := by
          have := congrArg Neg.neg hneg
          simpa [neg_sub] using this
        rw [he_sub] at hpos
        have hmul := congrArg (· * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) hpos
        rw [← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
        have hv := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (y - x).isLt, ZMod.val_one'' (by omega)] at hv
        exact hv
    rcases hmem with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm
  · intro hadj
    have hab : a ≠ b := by
      rintro rfl
      rw [sub_self, Fin.val_zero] at hadj
      rcases hadj with h | h <;> omega
    refine ⟨e.injective.ne hab, ?_⟩
    rcases hadj with h | h
    · left; left
      have h1 : a - b = 1 := Fin.ext (h.trans h1_val.symm)
      rw [he_sub, h1, h1_val, Nat.cast_one, one_mul]
    · right; left
      have h1 : b - a = 1 := Fin.ext (h.trans h1_val.symm)
      rw [he_sub, h1, h1_val, Nat.cast_one, one_mul]

/-- For `n ≥ 2` and `Nat.Coprime i n` with `(i : ZMod n) ∈ S`, `cycleGraph n` embeds as a
spanning Hamilton cycle into `circulantGraphFin n S`. -/
def cycleGraph_hom_circulantGraphFin {n i : ℕ} (hn : 2 ≤ n) (hi : Nat.Coprime i n)
    {S : Finset (ZMod n)} (hiS : (i : ZMod n) ∈ S) :
    cycleGraph n →g circulantGraphFin n S :=
  let φ := cycleGraph_iso_circulantGraphFin_pair hn hi
  have hle : circulantGraphFin n {(i : ZMod n), -(i : ZMod n)} ≤ circulantGraphFin n S := by
    intro u v huv
    rw [circulantGraphFin_adj] at huv ⊢
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
    · rcases h with h1 | h2
      · exact Or.inl (h1 ▸ hiS)
      · exact Or.inr (by rw [← neg_sub, h2, neg_neg]; exact hiS)
    · rcases h with h1 | h2
      · exact Or.inr (h1 ▸ hiS)
      · exact Or.inl (by rw [← neg_sub, h2, neg_neg]; exact hiS)
  (SimpleGraph.Hom.ofLE hle).comp φ.toHom

/-- If `2 ≤ n` and `S` contains an element `i` coprime to `n`, then `circulantGraphFin n S` is
connected. -/
theorem connected_circulantGraphFin_of_coprime {n i : ℕ} (hn : 2 ≤ n) (hi : Nat.Coprime i n)
    {S : Finset (ZMod n)} (hiS : (i : ZMod n) ∈ S) :
    (circulantGraphFin n S).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hcyc_conn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  let φ := cycleGraph_iso_circulantGraphFin_pair hn hi
  let hom := cycleGraph_hom_circulantGraphFin hn hi hiS
  have : Nonempty (ZMod n) := ⟨0⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := φ.surjective x
  obtain ⟨b, rfl⟩ := φ.surjective y
  exact (hcyc_conn.preconnected a b).map hom

/-- Variant of `connected_circulantGraphFin_of_coprime` valid for all `1 ≤ n`. -/
theorem connected_circulantGraphFin_of_coprime_one_le {n i : ℕ} (hn : 1 ≤ n) (hi : Nat.Coprime i n)
    {S : Finset (ZMod n)} (hiS : (i : ZMod n) ∈ S) :
    (circulantGraphFin n S).Connected := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact Connected.of_subsingleton
  · exact connected_circulantGraphFin_of_coprime hgt hi hiS

/-- If `2 ≤ n`, `S` is a valid connection set, and `S` contains an element `i` coprime to `n`,
then the edge connectivity of `circulantGraphFin n S` equals `S.card`. -/
theorem edgeConnectivity_circulantGraphFin_of_coprime {n i : ℕ} (hn : 2 ≤ n)
    (hi : Nat.Coprime i n) {S : Finset (ZMod n)} (hS : IsValidConnectionSet n S)
    (hiS : (i : ZMod n) ∈ S) :
    (circulantGraphFin n S).edgeConnectivity = S.card := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hconn := connected_circulantGraphFin_of_coprime hn hi hiS
  have hvt := isVertexTransitive_circulantGraphFin n S
  rw [hvt.edgeConnectivity_eq_degree hconn 0, isRegularOfDegree_circulantGraphFin n hS 0]

/-- If `2 ≤ n`, `S` is a valid connection set, and `S` contains an element `i` coprime to `n`,
then `edgePathMatrix (circulantGraphFin n S) = S.card • offDiagOnes (ZMod n)`. -/
theorem edgePathMatrix_circulantGraphFin_of_coprime {n i : ℕ} (hn : 2 ≤ n)
    (hi : Nat.Coprime i n) {S : Finset (ZMod n)} (hS : IsValidConnectionSet n S)
    (hiS : (i : ZMod n) ∈ S) :
    edgePathMatrix (circulantGraphFin n S) = S.card • offDiagOnes (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hconn := connected_circulantGraphFin_of_coprime hn hi hiS
  have hvt := isVertexTransitive_circulantGraphFin n S
  rw [edgePathMatrix_eq_degree_smul_offDiagOnes_of_isVertexTransitive hconn hvt 0,
    isRegularOfDegree_circulantGraphFin n hS 0]

/-- If `2 ≤ n`, `S` is a valid connection set, and `S` contains an element `i` coprime to `n`,
then `circulantGraphFin n S` is an `S.card`-cactus. -/
theorem isKCactus_circulantGraphFin_of_coprime {n i : ℕ} (hn : 2 ≤ n)
    (hi : Nat.Coprime i n) {S : Finset (ZMod n)} (hS : IsValidConnectionSet n S)
    (hiS : (i : ZMod n) ∈ S) :
    IsKCactus (circulantGraphFin n S) S.card := by
  have : NeZero n := ⟨by omega⟩
  exact edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus
    (connected_circulantGraphFin_of_coprime hn hi hiS)
    (edgePathMatrix_circulantGraphFin_of_coprime hn hi hS hiS)

end Circulants

section KCactusChar

open PaperLib.SimpleGraph

private lemma edgePathMatrix_induce_of_hasNoExternalBypass {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : HasNoExternalBypass G S) (u v : S) :
    edgePathMatrix (G.induce S) u v = edgePathMatrix G u.1 v.1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    refine le_antisymm ?_ ?_
    · rw [le_edgePathMatrix_iff_exists_paths G huv']
      obtain ⟨P, hcard, hdisj⟩ :=
        (le_edgePathMatrix_iff_exists_paths (G.induce S) huv
          (edgePathMatrix (G.induce S) u v)).mp le_rfl
      have hinj : Function.Injective (fun p : {q : (G.induce S).Walk u v // q.IsPath} ↦
          (⟨p.1.map (Embedding.induce (G := G) S).toHom,
            p.2.map (Embedding.induce (G := G) S).injective⟩ :
            {q : G.Walk u.1 v.1 // q.IsPath})) := by
        intro p₁ p₂ hp
        exact Subtype.ext (Walk.map_injective_of_injective
          (Embedding.induce (G := G) S).injective _ _ (congrArg Subtype.val hp))
      classical
      refine ⟨P.image (fun p ↦ ⟨p.1.map (Embedding.induce (G := G) S).toHom,
        p.2.map (Embedding.induce (G := G) S).injective⟩), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, hcard]
      · intro p hp q hq hpq
        simp only [Finset.mem_image] at hp hq
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        have hpq₀ : p₀ ≠ q₀ := fun heq ↦ hpq (by subst heq; rfl)
        have hdisj₀ := hdisj p₀ hp₀ q₀ hq₀ hpq₀
        rw [List.disjoint_left] at hdisj₀ ⊢
        intro e he₁ he₂
        change e ∈ (p₀.1.map (Embedding.induce (G := G) S).toHom).edges at he₁
        change e ∈ (q₀.1.map (Embedding.induce (G := G) S).toHom).edges at he₂
        rw [Walk.edges_map, List.mem_map] at he₁ he₂
        obtain ⟨e₁, he₁', rfl⟩ := he₁
        obtain ⟨e₂, he₂', heq⟩ := he₂
        have he12 : e₁ = e₂ :=
          Sym2.map.injective (Embedding.induce (G := G) S).injective heq.symm
        exact hdisj₀ he₁' (he12 ▸ he₂')
    · rw [le_edgePathMatrix_iff_exists_paths (G.induce S) huv]
      obtain ⟨P, hcard, hdisj⟩ :=
        (le_edgePathMatrix_iff_exists_paths G huv' (edgePathMatrix G u.1 v.1)).mp le_rfl
      have hsupp : ∀ p : {q : G.Walk u.1 v.1 // q.IsPath}, ∀ z ∈ p.1.support, z ∈ S :=
        fun p z hz ↦ (hasNoExternalBypass_iff.mp hS) u.2 v.2 p.2 z hz
      let liftPath : {q : G.Walk u.1 v.1 // q.IsPath} →
          {q : (G.induce S).Walk u v // q.IsPath} := fun p ↦
        ⟨p.1.induce S (hsupp p), by
          rw [← Walk.isPath_map_iff_of_injective
            (f := (Embedding.induce (G := G) S).toHom)
            (Embedding.induce (G := G) S).injective, Walk.map_induce]
          exact p.2⟩
      have hinj : Function.Injective liftPath := by
        intro p₁ p₂ hp
        apply Subtype.ext
        have hval :=
          congrArg (Walk.map (Embedding.induce (G := G) S).toHom) (congrArg Subtype.val hp)
        simpa [liftPath, Walk.map_induce] using hval
      classical
      refine ⟨P.image liftPath, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, hcard]
      · intro p hp q hq hpq
        simp only [Finset.mem_image] at hp hq
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        have hpq₀ : p₀ ≠ q₀ := fun heq ↦ hpq (by subst heq; rfl)
        have hdisj₀ := hdisj p₀ hp₀ q₀ hq₀ hpq₀
        rw [List.disjoint_left] at hdisj₀ ⊢
        intro e hep heq
        have hep' : Sym2.map (Embedding.induce (G := G) S).toHom e ∈ p₀.1.edges := by
          have hmem : Sym2.map (Embedding.induce (G := G) S).toHom e ∈
              ((p₀.1.induce S (hsupp p₀)).map (Embedding.induce (G := G) S).toHom).edges := by
            rw [Walk.edges_map]
            exact List.mem_map_of_mem hep
          rwa [Walk.map_induce] at hmem
        have heq' : Sym2.map (Embedding.induce (G := G) S).toHom e ∈ q₀.1.edges := by
          have hmem : Sym2.map (Embedding.induce (G := G) S).toHom e ∈
              ((q₀.1.induce S (hsupp q₀)).map (Embedding.induce (G := G) S).toHom).edges := by
            rw [Walk.edges_map]
            exact List.mem_map_of_mem heq
          rwa [Walk.map_induce] at hmem
        exact hdisj₀ hep' heq'

private noncomputable def induceSubtypeIso (G : SimpleGraph V) (S : Set V)
    (C' : Set S) : (G.induce S).induce C' ≃g G.induce (Subtype.val '' C') where
  toFun p := ⟨p.1.1, p.1, p.2, rfl⟩
  invFun q :=
    ⟨⟨q.1, q.2.choose_spec.2 ▸ q.2.choose.2⟩,
      by
        have h := q.2.choose_spec
        have ha : q.2.choose = (⟨q.1, q.2.choose_spec.2 ▸ q.2.choose.2⟩ : S) :=
          Subtype.ext h.2
        exact ha ▸ h.1⟩
  left_inv p := by ext; rfl
  right_inv q := by ext; rfl
  map_rel_iff' := Iff.rfl

private def inducePreimageIso (G : SimpleGraph V) {S D : Set V} (hDS : D ⊆ S) :
    (G.induce S).induce (Subtype.val ⁻¹' D) ≃g G.induce D where
  toFun p := ⟨p.1.1, p.2⟩
  invFun q := ⟨⟨q.1, hDS q.2⟩, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma nontrivial_of_not_isBlock_univ {G : SimpleGraph V}
    (hconn : G.Connected) (hnot : ¬ G.IsBlock Set.univ) : Nontrivial V := by
  rw [← not_subsingleton_iff_nontrivial]
  intro _
  exact hnot (isBlock_univ_of_forall_not_isCutVertex hconn fun v hcut ↦ by
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨u, _, huv, -⟩ := hcut
    exact huv (Subsingleton.elim u v))

private lemma exists_leaf_block_branch [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnot : ¬ G.IsBlock Set.univ) :
    ∃ (B : Set V) (x : V), G.IsBlock B ∧ x ∈ B ∧ G.IsCutVertex x ∧
      (∀ y ∈ B, G.IsCutVertex y → y = x) := by
  classical
  have := Fintype.ofFinite G.BlockCutVertex
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
  have hbc_ne1 : G.blockCount ≠ 1 := (isBlock_univ_iff_blockCount_eq_one hconn).not.mpr hnot
  have hbc_pos : 1 ≤ G.blockCount := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨B₀, hB₀, -⟩ := G.exists_isBlock_mem v₀
    rw [← card_blockFinset]
    exact Finset.card_pos.mpr ⟨B₀, (mem_blockFinset G B₀).mpr hB₀⟩
  have hbc2 : 2 ≤ (blockFinset G).card := by rw [card_blockFinset]; omega
  obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := Finset.one_lt_card.mp hbc2
  rw [mem_blockFinset] at hB₁ hB₂
  have hntBCV : Nontrivial G.BlockCutVertex :=
    ⟨⟨.inl ⟨B₁, hB₁⟩, .inl ⟨B₂, hB₂⟩, fun h ↦ hB12 (congrArg Subtype.val (Sum.inl.inj h))⟩⟩
  obtain ⟨z, hz⟩ := htree.exists_vert_degree_one_of_nontrivial
  rcases z with ⟨B, hB⟩ | ⟨c, hc⟩
  · obtain ⟨w, hadj, hw_uniq⟩ :=
      (G.blockCutGraph.degree_eq_one_iff_existsUnique_adj (v := .inl ⟨B, hB⟩)).mp hz
    rcases w with C | ⟨x, hx⟩
    · exact (G.not_blockCutGraph_adj_block_block ⟨B, hB⟩ C hadj).elim
    · have hxB : x ∈ B := (G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨x, hx⟩).mp hadj
      refine ⟨B, x, hB, hxB, hx, fun y hyB hy_cut ↦ ?_⟩
      have hadj_y : G.blockCutGraph.Adj (.inl ⟨B, hB⟩) (.inr ⟨y, hy_cut⟩) :=
        (G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨y, hy_cut⟩).mpr hyB
      exact congrArg Subtype.val (Sum.inr.inj (hw_uniq (.inr ⟨y, hy_cut⟩) hadj_y))
  · exfalso
    obtain ⟨C₁, C₂, hC₁, hC₂, hC12, hc₁, hc₂⟩ := hc.exists_isBlock_ne
    let v₁ : G.BlockCutVertex := .inl ⟨C₁, hC₁⟩
    let v₂ : G.BlockCutVertex := .inl ⟨C₂, hC₂⟩
    have hv12 : v₁ ≠ v₂ := fun h ↦ hC12 (congrArg Subtype.val (Sum.inl.inj h))
    have hmem1 : v₁ ∈ G.blockCutGraph.neighborFinset (.inr ⟨c, hc⟩) :=
      (G.blockCutGraph.mem_neighborFinset _ _).mpr
        ((G.blockCutGraph_adj_cutVertex_block ⟨c, hc⟩ ⟨C₁, hC₁⟩).mpr hc₁)
    have hmem2 : v₂ ∈ G.blockCutGraph.neighborFinset (.inr ⟨c, hc⟩) :=
      (G.blockCutGraph.mem_neighborFinset _ _).mpr
        ((G.blockCutGraph_adj_cutVertex_block ⟨c, hc⟩ ⟨C₂, hC₂⟩).mpr hc₂)
    have hcard2 : 2 ≤ (G.blockCutGraph.neighborFinset (.inr ⟨c, hc⟩)).card :=
      Finset.one_lt_card.mpr ⟨v₁, hmem1, v₂, hmem2, hv12⟩
    rw [G.blockCutGraph.card_neighborFinset_eq_degree, hz] at hcard2
    omega

private lemma branchComponent_leaf_eq_compl [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) {B : Set V} {x : V} (hB : G.IsBlock B) (hxB : x ∈ B)
    (hx_uniq : ∀ y ∈ B, G.IsCutVertex y → y = x) :
    branchComponent G B x = (B \ {x})ᶜ := by
  ext w
  rw [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hw ⟨hwB, hwx⟩
    exact hwx (mem_of_mem_branchComponent_of_mem hxB hw hwB)
  · intro hw
    obtain ⟨y, hyB, hwy⟩ := exists_mem_branchComponent_of_connected hconn hB.nonempty w
    by_cases hyx : y = x
    · exact hyx ▸ hwy
    · exfalso
      have hy_not_cut : ¬ G.IsCutVertex y := fun hyc ↦ hyx (hx_uniq y hyB hyc)
      have hy_not_nt : ¬ (branchComponent G B y).Nontrivial := by
        rwa [← IsBlock.isCutVertex_iff_branchComponent_nontrivial hconn hB hyB]
      have hwy_eq : w = y := by
        by_contra hne
        exact hy_not_nt ⟨w, hwy, y, self_mem_branchComponent G B y, hne⟩
      exact hw ⟨hwy_eq ▸ hyB, hwy_eq ▸ hyx⟩

private lemma hasNoExternalBypass_branchComponent_leaf [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) {B : Set V} {x : V} (hB : G.IsBlock B) (hxB : x ∈ B)
    (hx_uniq : ∀ y ∈ B, G.IsCutVertex y → y = x) :
    HasNoExternalBypass G (branchComponent G B x) := by
  classical
  have hS_eq := branchComponent_leaf_eq_compl hconn hB hxB hx_uniq
  rw [hasNoExternalBypass_iff]
  intro a b ha hb p hp z hz
  by_contra hz_not
  have hz_diff : z ∈ B \ {x} := by
    have hz' : z ∉ (B \ {x})ᶜ := hS_eq ▸ hz_not
    rwa [Set.notMem_compl_iff] at hz'
  have hx1 : x ∈ (p.takeUntil z hz).support :=
    (IsBlock.hasNoExternalBypass hB).mem_support_of_branchComponent_of_notMem hxB ha hz_not
      (p.takeUntil z hz)
  have hx2 : x ∈ (p.dropUntil z hz).support := by
    have hrev := (IsBlock.hasNoExternalBypass hB).mem_support_of_branchComponent_of_notMem
      hxB hb hz_not (p.dropUntil z hz).reverse
    simpa [Walk.support_reverse] using hrev
  have hxz : x = z := by
    by_contra hne
    exact (p.take_spec hz ▸ hp).ne_of_mem_support_of_append hne hx1 hx2 rfl
  exact hz_diff.2 hxz.symm

private lemma isKCactus_induce_branchComponent [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) {B : Set V} {x : V} (hB : G.IsBlock B)
    (hxB : x ∈ B) (hx_cut : G.IsCutVertex x) (hx_uniq : ∀ y ∈ B, G.IsCutVertex y → y = x)
    {q : ℕ} (hKC : IsKCactus G q) :
    IsKCactus (G.induce (branchComponent G B x)) q := by
  classical
  let S := branchComponent G B x
  have hS_conn : (G.induce S).Connected := connected_induce_branchComponent G B x
  have hS_nt : S.Nontrivial :=
    (IsBlock.isCutVertex_iff_branchComponent_nontrivial hconn hB hxB).mp hx_cut
  have : Nontrivial S := Set.nontrivial_coe_sort.mpr hS_nt
  refine ⟨hS_conn, fun C' hC' ↦ ?_⟩
  let C : Set V := Subtype.val '' C'
  have hC'_nt : C'.Nontrivial := hC'.nontrivial_of_connected hS_conn
  have hC_nt : C.Nontrivial := hC'_nt.image Subtype.val_injective
  let ψ : (G.induce S).induce C' ≃g G.induce C := induceSubtypeIso G S C'
  have hC_conn : (G.induce C).Connected := ψ.connected_iff.mp hC'.connected
  have hC_nocut : ∀ w, ¬ (G.induce C).IsCutVertex w := fun w ↦ by
    obtain ⟨v, rfl⟩ := ψ.surjective w
    rw [ψ.isCutVertex_iff]
    exact hC'.not_isCutVertex v
  obtain ⟨D, hD, hCD⟩ := exists_isBlock_superset hC_conn hC_nocut
  have hCS : C ⊆ S := Set.image_subset_iff.mpr fun a _ ↦ a.2
  have hDB : D ≠ B := by
    intro rfl
    have hsub : C ⊆ {x} := (branchComponent_inter_eq hxB) ▸ (Set.subset_inter hCS hCD)
    exact hC_nt.not_subsingleton (Set.subsingleton_singleton.anti hsub)
  obtain ⟨y, hyB, hDy⟩ := IsBlock.subset_branchComponent_of_ne hconn hB hD hDB
  obtain ⟨c, hcC⟩ := hC_nt.nonempty
  have hxy : x = y :=
    (IsBlock.hasNoExternalBypass hB).eq_of_mem_branchComponent hxB hyB (hCS hcC) (hDy (hCD hcC))
  have hDS : D ⊆ S := by
    change D ⊆ branchComponent G B x
    exact hxy ▸ hDy
  let D' : Set S := Subtype.val ⁻¹' D
  let φ : (G.induce S).induce D' ≃g G.induce D := inducePreimageIso G hDS
  have hD'_conn : ((G.induce S).induce D').Connected := φ.connected_iff.mpr hD.connected
  have hD'_nocut : ∀ w, ¬ ((G.induce S).induce D').IsCutVertex w := fun w ↦ by
    rw [← φ.isCutVertex_iff]
    exact hD.not_isCutVertex (φ w)
  have hC'D' : C' ⊆ D' := fun a ha ↦ hCD ⟨a, ha, rfl⟩
  have hC'eqD' : C' = D' := hC'.eq_of_subset hD'_conn hD'_nocut hC'D'
  have hCD_eq : C = D := by
    ext v
    constructor
    · intro hv; exact hCD hv
    · intro hvD
      refine ⟨⟨v, hDS hvD⟩, ?_, rfl⟩
      rw [hC'eqD']
      exact hvD
  have hC_block : G.IsBlock C := hCD_eq ▸ hD
  have hC_ep := hKC.2 C hC_block
  ext u v
  have hiso := edgePathMatrix_iso ψ u v
  have hmat := congrFun (congrFun hC_ep (ψ u)) (ψ v)
  rw [hiso] at hmat
  rw [hmat]
  by_cases huv : u = v
  · subst huv; simp
  · have hψ : ψ u ≠ ψ v := ψ.injective.ne huv
    simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_apply]
    split_ifs <;> first | rfl | contradiction

private lemma edgePathMatrix_eq_smul_offDiagOnes_of_isKCactus_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] [DecidableEq V] {G : SimpleGraph V} {q : ℕ},
      Nat.card V = n → IsKCactus G q → edgePathMatrix G = q • offDiagOnes V := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G q hcard hKC
    have hconn : G.Connected := hKC.1
    by_cases hUniv : G.IsBlock Set.univ
    · rw [edgePathMatrix_eq_smul_offDiagOnes_iff]
      intro u v huv
      have huv' : (⟨u, Set.mem_univ u⟩ : Set.univ) ≠ ⟨v, Set.mem_univ v⟩ :=
        fun h ↦ huv (congrArg Subtype.val h)
      have hB := hKC.2 Set.univ hUniv
      have hmat := congrFun (congrFun hB ⟨u, Set.mem_univ u⟩) ⟨v, Set.mem_univ v⟩
      rw [edgePathMatrix_induce_isBlock hUniv] at hmat
      simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_apply] at hmat
      split_ifs at hmat
      · exact absurd ‹_› huv'
      · simpa using hmat
    · have hntV : Nontrivial V := nontrivial_of_not_isBlock_univ hconn hUniv
      obtain ⟨B, x, hB, hxB, hx_cut, hx_uniq⟩ := exists_leaf_block_branch hconn hUniv
      let S := branchComponent G B x
      have hS_eq : S = (B \ {x})ᶜ := branchComponent_leaf_eq_compl hconn hB hxB hx_uniq
      have hS_inter : S ∩ B = {x} := branchComponent_inter_eq hxB
      have hS_bypass : HasNoExternalBypass G S :=
        hasNoExternalBypass_branchComponent_leaf hconn hB hxB hx_uniq
      have hS_kc : IsKCactus (G.induce S) q :=
        isKCactus_induce_branchComponent hconn hB hxB hx_cut hx_uniq hKC
      have hB_nt : B.Nontrivial := hB.nontrivial_of_connected hconn
      obtain ⟨y₀, hy₀B, hy₀x⟩ := hB_nt.exists_ne x
      have hy₀_notS : y₀ ∉ S := fun hy₀S ↦ by
        have hmem : y₀ ∈ S ∩ B := ⟨hy₀S, hy₀B⟩
        rw [hS_inter, Set.mem_singleton_iff] at hmem
        exact hy₀x hmem
      have hm_lt : Nat.card S < n := by
        rw [← hcard]
        have hss : S ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h ↦ hy₀_notS (h ▸ Set.mem_univ y₀)
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ (α := V)]
        exact Set.ncard_lt_ncard hss Set.finite_univ
      classical
      have hS_ep : edgePathMatrix (G.induce S) = q • offDiagOnes S :=
        ih (Nat.card S) hm_lt rfl hS_kc
      have hS_off : ∀ {a b : V}, a ∈ S → b ∈ S → a ≠ b → edgePathMatrix G a b = q := by
        intro a b ha hb hab
        have hab' : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        have hmat := (edgePathMatrix_eq_smul_offDiagOnes_iff (G.induce S) q).mp hS_ep
          ⟨a, ha⟩ ⟨b, hb⟩ hab'
        rwa [edgePathMatrix_induce_of_hasNoExternalBypass hS_bypass] at hmat
      have hB_ep := hKC.2 B hB
      have hB_off : ∀ {a b : V}, a ∈ B → b ∈ B → a ≠ b → edgePathMatrix G a b = q := by
        intro a b ha hb hab
        have hab' : (⟨a, ha⟩ : B) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        have hmat := congrFun (congrFun hB_ep ⟨a, ha⟩) ⟨b, hb⟩
        rw [edgePathMatrix_induce_isBlock hB] at hmat
        simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_apply] at hmat
        split_ifs at hmat
        · exact absurd ‹_› hab'
        · simpa using hmat
      have hcross : ∀ {u v : V}, u ∈ S → u ≠ x → v ∈ B → v ≠ x → edgePathMatrix G u v = q := by
        intro u v huS hux hvB hvx
        have huv : u ≠ v := fun h ↦ by
          have hmem : v ∈ S ∩ B := ⟨h ▸ huS, hvB⟩
          rw [hS_inter, Set.mem_singleton_iff] at hmem
          exact hvx hmem
        have hv_notS : v ∉ S := fun hvS ↦ by
          have hmem : v ∈ S ∩ B := ⟨hvS, hvB⟩
          rw [hS_inter, Set.mem_singleton_iff] at hmem
          exact hvx hmem
        have hle : edgePathMatrix G u v ≤ q := by
          obtain ⟨P, hcardP, hdisjP⟩ :=
            (le_edgePathMatrix_iff_exists_paths G huv (edgePathMatrix G u v)).mp le_rfl
          have htake_mem : ∀ p : G.Walk u v, x ∈ p.support := fun p ↦
            (IsBlock.hasNoExternalBypass hB).mem_support_of_branchComponent_of_notMem
              hxB huS hv_notS p
          let cutPath : {p : G.Walk u v // p.IsPath} → {p : G.Walk u x // p.IsPath} :=
            fun p ↦ ⟨p.1.takeUntil x (htake_mem p.1), p.2.takeUntil (htake_mem p.1)⟩
          have hinj : Set.InjOn cutPath (P : Set {p : G.Walk u v // p.IsPath}) := by
            intro p₁ hp₁ p₂ hp₂ heq
            by_contra hpne
            have hdisj := hdisjP p₁ hp₁ p₂ hp₂ hpne
            have hne_nil : ¬ (cutPath p₁).1.Nil := Walk.not_nil_of_ne hux
            have hne_nil_edges : (cutPath p₁).1.edges ≠ [] := by
              intro hemp
              cases hcut : (cutPath p₁).1 with
              | nil => exact hne_nil (hcut ▸ Walk.Nil.nil)
              | cons _ _ => simp [hcut] at hemp
            obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne_nil_edges
            have he2 : e ∈ (cutPath p₂).1.edges := by
              have hval : (cutPath p₁).1 = (cutPath p₂).1 := congrArg Subtype.val heq
              rwa [← hval]
            exact hdisj (p₁.1.edges_takeUntil_subset_edges (htake_mem p₁.1) he)
              (p₂.1.edges_takeUntil_subset_edges (htake_mem p₂.1) he2)
          have hsub_le : edgePathMatrix G u v ≤ edgePathMatrix G u x := by
            rw [le_edgePathMatrix_iff_exists_paths G hux]
            refine ⟨P.image cutPath, ?_, ?_⟩
            · rw [Finset.card_image_of_injOn hinj, hcardP]
            · intro a ha b hb hab
              simp only [Finset.mem_image] at ha hb
              obtain ⟨p₁, hp₁, rfl⟩ := ha
              obtain ⟨p₂, hp₂, rfl⟩ := hb
              have hp12 : p₁ ≠ p₂ := fun h ↦ hab (by subst h; rfl)
              have hdisj := hdisjP p₁ hp₁ p₂ hp₂ hp12
              rw [List.disjoint_left] at hdisj ⊢
              intro e he1 he2
              exact hdisj (p₁.1.edges_takeUntil_subset_edges (htake_mem p₁.1) he1)
                (p₂.1.edges_takeUntil_subset_edges (htake_mem p₂.1) he2)
          exact hsub_le.trans (hS_off huS (self_mem_branchComponent G B x) hux).le
        have hge : q ≤ edgePathMatrix G u v := by
          rw [le_edgePathMatrix_iff_isEdgeReachable G huv q, isEdgeReachable_iff_exists_paths]
          have hux' : (⟨u, huS⟩ : S) ≠ ⟨x, self_mem_branchComponent G B x⟩ :=
            fun h ↦ hux (congrArg Subtype.val h)
          have hxv' : (⟨x, hxB⟩ : B) ≠ ⟨v, hvB⟩ :=
            fun h ↦ hvx (congrArg Subtype.val h).symm
          have hq_ux : q ≤ edgePathMatrix (G.induce S) ⟨u, huS⟩
              ⟨x, self_mem_branchComponent G B x⟩ := by
            rw [edgePathMatrix_induce_of_hasNoExternalBypass hS_bypass,
              hS_off huS (self_mem_branchComponent G B x) hux]
          have hq_xv : q ≤ edgePathMatrix (G.induce B) ⟨x, hxB⟩ ⟨v, hvB⟩ := by
            rw [edgePathMatrix_induce_isBlock hB, hB_off hxB hvB hvx.symm]
          rw [le_edgePathMatrix_iff_isEdgeReachable (G.induce S) hux' q,
            isEdgeReachable_iff_exists_paths] at hq_ux
          rw [le_edgePathMatrix_iff_isEdgeReachable (G.induce B) hxv' q,
            isEdgeReachable_iff_exists_paths] at hq_xv
          obtain ⟨PA, hPA_path, hPA_disj⟩ := hq_ux
          obtain ⟨PB, hPB_path, hPB_disj⟩ := hq_xv
          let A : Fin q → G.Walk u x := fun i ↦ (PA i).map (Embedding.induce S).toHom
          let C : Fin q → G.Walk x v := fun i ↦ (PB i).map (Embedding.induce B).toHom
          have hA_path : ∀ i, (A i).IsPath := fun i ↦
            (hPA_path i).map (Embedding.induce (G := G) S).injective
          have hC_path : ∀ i, (C i).IsPath := fun i ↦
            (hPB_path i).map (Embedding.induce (G := G) B).injective
          have hA_supp : ∀ i, ∀ z ∈ (A i).support, z ∈ S := fun i z hz ↦ by
            have hz' : z ∈ ((PA i).map (Embedding.induce (G := G) S).toHom).support := hz
            rw [Walk.support_map, List.mem_map] at hz'
            obtain ⟨w, _, rfl⟩ := hz'
            exact w.2
          have hC_supp : ∀ i, ∀ z ∈ (C i).support, z ∈ B := fun i z hz ↦ by
            have hz' : z ∈ ((PB i).map (Embedding.induce (G := G) B).toHom).support := hz
            rw [Walk.support_map, List.mem_map] at hz'
            obtain ⟨w, _, rfl⟩ := hz'
            exact w.2
          have hAC_edge_disj : ∀ i j, (A i).edges.Disjoint (C j).edges := fun i j ↦ by
            rw [List.disjoint_left]
            intro e heA heC
            induction e using Sym2.ind with | _ a b =>
              have hadj := (A i).adj_of_mem_edges heA
              have haS : a ∈ S := hA_supp i a ((A i).fst_mem_support_of_mem_edges heA)
              have hbS : b ∈ S := hA_supp i b ((A i).snd_mem_support_of_mem_edges heA)
              have haB : a ∈ B := hC_supp j a ((C j).fst_mem_support_of_mem_edges heC)
              have hbB : b ∈ B := hC_supp j b ((C j).snd_mem_support_of_mem_edges heC)
              have ha_eq : a = x := by
                have hmem : a ∈ S ∩ B := ⟨haS, haB⟩
                rwa [hS_inter, Set.mem_singleton_iff] at hmem
              have hb_eq : b = x := by
                have hmem : b ∈ S ∩ B := ⟨hbS, hbB⟩
                rwa [hS_inter, Set.mem_singleton_iff] at hmem
              exact hadj.ne (ha_eq.trans hb_eq.symm)
          have hAA_disj : ∀ {i j}, i ≠ j → (A i).edges.Disjoint (A j).edges := fun {i j} hij ↦ by
            rw [List.disjoint_left]
            intro e he1 he2
            have he1' : e ∈ ((PA i).map (Embedding.induce (G := G) S).toHom).edges := he1
            have he2' : e ∈ ((PA j).map (Embedding.induce (G := G) S).toHom).edges := he2
            rw [Walk.edges_map, List.mem_map] at he1' he2'
            obtain ⟨e₁, he₁, rfl⟩ := he1'
            obtain ⟨e₂, he₂, heq⟩ := he2'
            have he12 : e₁ = e₂ :=
              Sym2.map.injective (Embedding.induce (G := G) S).injective heq.symm
            exact hPA_disj hij he₁ (he12 ▸ he₂)
          have hCC_disj : ∀ {i j}, i ≠ j → (C i).edges.Disjoint (C j).edges := fun {i j} hij ↦ by
            rw [List.disjoint_left]
            intro e he1 he2
            have he1' : e ∈ ((PB i).map (Embedding.induce (G := G) B).toHom).edges := he1
            have he2' : e ∈ ((PB j).map (Embedding.induce (G := G) B).toHom).edges := he2
            rw [Walk.edges_map, List.mem_map] at he1' he2'
            obtain ⟨e₁, he₁, rfl⟩ := he1'
            obtain ⟨e₂, he₂, heq⟩ := he2'
            have he12 : e₁ = e₂ :=
              Sym2.map.injective (Embedding.induce (G := G) B).injective heq.symm
            exact hPB_disj hij he₁ (he12 ▸ he₂)
          refine ⟨fun i ↦ (A i).append (C i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
          · rw [Walk.isPath_append]
            refine ⟨hA_path i, (hC_path i).tail, ?_⟩
            rw [List.disjoint_left]
            intro w hwA hwC
            have hwS : w ∈ S := hA_supp i w hwA
            have hwB : w ∈ B := hC_supp i w (List.mem_of_mem_tail hwC)
            have hwx : w = x := by
              have hmem : w ∈ S ∩ B := ⟨hwS, hwB⟩
              rwa [hS_inter, Set.mem_singleton_iff] at hmem
            exact (hC_path i).start_notMem_tail_support (hwx ▸ hwC)
          · dsimp only
            rw [Walk.edges_append, Walk.edges_append, List.disjoint_append_left,
              List.disjoint_append_right, List.disjoint_append_right]
            exact ⟨⟨hAA_disj hij, hAC_edge_disj i j⟩,
              ⟨(hAC_edge_disj j i).symm, hCC_disj hij⟩⟩
        omega
      rw [edgePathMatrix_eq_smul_offDiagOnes_iff]
      intro u v huv
      have hu_cov : u ∈ S ∨ u ∈ B := by
        by_cases huB : u ∈ B
        · exact Or.inr huB
        · left; rw [hS_eq, Set.mem_compl_iff, Set.mem_sdiff]; exact fun h ↦ huB h.1
      have hv_cov : v ∈ S ∨ v ∈ B := by
        by_cases hvB : v ∈ B
        · exact Or.inr hvB
        · left; rw [hS_eq, Set.mem_compl_iff, Set.mem_sdiff]; exact fun h ↦ hvB h.1
      rcases hu_cov with huS | huB <;> rcases hv_cov with hvS | hvB
      · exact hS_off huS hvS huv
      · by_cases hux : u = x
        · subst hux; exact hB_off hxB hvB huv
        · by_cases hvx : v = x
          · subst hvx; exact hS_off huS (self_mem_branchComponent G B v) huv
          · exact hcross huS hux hvB hvx
      · by_cases hvx : v = x
        · subst hvx; exact hB_off huB hxB huv
        · by_cases hux : u = x
          · subst hux; exact hS_off (self_mem_branchComponent G B u) hvS huv
          · rw [edgePathMatrix_symm]; exact hcross hvS hvx huB hux
      · exact hB_off huB hvB huv

/-- Every `q`-cactus graph has edge-path matrix `q • offDiagOnes V`. -/
theorem IsKCactus.edgePathMatrix_eq [Finite V] [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (hKC : IsKCactus G q) :
    edgePathMatrix G = q • offDiagOnes V :=
  edgePathMatrix_eq_smul_offDiagOnes_of_isKCactus_aux (Nat.card V) rfl hKC

/-- For `1 ≤ q` on a finite nonempty vertex type, `edgePathMatrix G = q • offDiagOnes V` if and
only if `G` is a `q`-cactus graph. -/
theorem edgePathMatrix_eq_smul_offDiagOnes_iff_isKCactus [Finite V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (hq : 1 ≤ q) :
    edgePathMatrix G = q • offDiagOnes V ↔ IsKCactus G q := by
  constructor
  · intro hEP
    have hconn : G.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; rfl
      · have h1 : 1 ≤ edgePathMatrix G u v := by
          have := (edgePathMatrix_eq_smul_offDiagOnes_iff G q).mp hEP u v huv
          omega
        rw [le_edgePathMatrix_iff_isEdgeReachable G huv 1, Nat.cast_one, isEdgeReachable_one] at h1
        exact h1
    exact edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus hconn hEP
  · exact IsKCactus.edgePathMatrix_eq

end KCactusChar

section TwoCactusChar

private lemma earStart_isCycle_exists {G : SimpleGraph V} {K : G.Subgraph}
    (s : G.EarStart K) (hs : s.IsCycle) :
    ∃ (w₀ : V) (c : G.Walk w₀ w₀), c.IsCycle ∧ K = c.toSubgraph := by
  cases s with
  | vertex _ => simp at hs
  | cycle c hc => exact ⟨_, c, hc, rfl⟩

private lemma ear_open_exists {G : SimpleGraph V} {K : G.Subgraph}
    (e : G.Ear K) (he : e.kind = .«open») :
    ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ u ∈ K.verts ∧ v ∈ K.verts ∧ u ≠ v ∧ ∀ f ∈ p.edges, f ∉ K.edgeSet := by
  cases e with
  | «open» p hp hu hv huv _ hedge => exact ⟨_, _, p, hp, hu, hv, huv, hedge⟩
  | closed _ _ _ _ => simp at he

private lemma cycle_toSubgraph_eq_top_iso_cycleGraph {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) (htop : c.toSubgraph = ⊤) :
    ∃ i : ℕ, 3 ≤ i ∧ Nonempty (G ≃g cycleGraph i) := by
  let n := c.length
  have hn : 3 ≤ n := hc.three_le_length
  have : NeZero n := ⟨by omega⟩
  let f : Fin n → V := fun k ↦ c.getVert k.val
  have hinj : Function.Injective f := fun j k hjk ↦ Fin.ext <|
    hc.getVert_injOn' (Set.mem_ofPred_eq.mpr (Nat.le_sub_one_of_lt j.isLt))
      (Set.mem_ofPred_eq.mpr (Nat.le_sub_one_of_lt k.isLt)) hjk
  have hsurj : Function.Surjective f := fun v ↦ by
    have hv_verts : v ∈ c.toSubgraph.verts := by rw [htop]; exact Set.mem_univ v
    have hv_supp : v ∈ c.support := c.mem_verts_toSubgraph.mp hv_verts
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
    rcases eq_or_lt_of_le hk_le with rfl | hlt
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simpa [f] using hk_eq
    · exact ⟨⟨k, hlt⟩, hk_eq⟩
  let e : Fin n ≃ V := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have h1_val : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have he_succ : ∀ m : Fin n, c.getVert (m.val + 1) = e (m + 1) := fun m ↦ by
    change c.getVert (m.val + 1) = c.getVert (m + 1).val
    by_cases hlt : m.val + 1 < n
    · have hval : (m + 1 : Fin n).val = m.val + 1 := by
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hlt]
      rw [hval]
    · have hm_eq : m.val + 1 = n := by omega
      have hval : (m + 1 : Fin n).val = 0 := by
        rw [Fin.val_add, h1_val, hm_eq, Nat.mod_self]
      rw [hval, hm_eq, Walk.getVert_length, Walk.getVert_zero]
  have hadj_iff : ∀ j k : Fin n, (cycleGraph n).Adj j k ↔ G.Adj (e j) (e k) := by
    intro j k
    rw [cycleGraph_adj']
    constructor
    · intro hjk
      have hstep : ∀ x y : Fin n, (x - y).val = 1 → G.Adj (e y) (e x) := fun x y hxy ↦ by
        have hsub1 : x - y = 1 := Fin.ext (hxy.trans h1_val.symm)
        have hadd1 : y + 1 = x := by
          rw [add_comm]
          exact (sub_eq_iff_eq_add.mp hsub1).symm
        have hsub_adj := c.toSubgraph_adj_getVert y.isLt
        have hadj' : G.Adj (c.getVert y.val) (c.getVert (y.val + 1)) :=
          c.toSubgraph.adj_sub hsub_adj
        have h0 : c.getVert y.val = e y := rfl
        have h1 : c.getVert (y.val + 1) = e x := hadd1 ▸ he_succ y
        rwa [h0, h1] at hadj'
      rcases hjk with h | h
      · exact (hstep j k h).symm
      · exact hstep k j h
    · intro hadj
      have hsub_adj : c.toSubgraph.Adj (e j) (e k) := by
        rw [htop]
        exact hadj
      obtain ⟨p, hp_eq, hp_lt⟩ := c.toSubgraph_adj_iff.mp hsub_adj
      let m : Fin n := ⟨p, hp_lt⟩
      have hm_eq : s(e m, e (m + 1)) = s(e j, e k) := by
        change s(c.getVert p, c.getVert (p + 1)) = s(e j, e k) at hp_eq
        rwa [← he_succ m]
      rcases Sym2.eq_iff.mp hm_eq with ⟨hmj, hm1k⟩ | ⟨hmk, hm1j⟩
      · right
        have hmj' : m = j := e.injective hmj
        have hm1k' : m + 1 = k := e.injective hm1k
        have hsub : k - j = 1 := by rw [← hm1k', ← hmj', add_sub_cancel_left]
        rw [hsub, h1_val]
      · left
        have hmk' : m = k := e.injective hmk
        have hm1j' : m + 1 = j := e.injective hm1j
        have hsub : j - k = 1 := by rw [← hm1j', ← hmk', add_sub_cancel_left]
        rw [hsub, h1_val]
  let φ : cycleGraph n ≃g G := ⟨e, fun {j k} ↦ (hadj_iff j k).symm⟩
  exact ⟨n, hn, ⟨φ.symm⟩⟩

/-- On a finite nontrivial vertex type, `edgePathMatrix G = 2 • offDiagOnes V` if and only if
`G` is a `2`-cactus (every block is a cycle block). -/
theorem edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus
    [Finite V] [Nontrivial V] [DecidableEq V] {G : SimpleGraph V} :
    edgePathMatrix G = 2 • offDiagOnes V ↔ IsTwoCactus G := by
  constructor
  · intro hEP
    have hKC : IsKCactus G 2 :=
      (edgePathMatrix_eq_smul_offDiagOnes_iff_isKCactus (by omega : 1 ≤ 2)).mp hEP
    have hconn : G.Connected := hKC.1
    refine ⟨hconn, fun B hB ↦ ⟨hB, ?_⟩⟩
    have hB_nt : B.Nontrivial := hB.nontrivial_of_connected hconn
    have hB_fin : B.Finite := Set.toFinite B
    have h2_ncard : 2 ≤ B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hB_nt
    have hne2 : B.ncard ≠ 2 := by
      intro hcard2
      have hedge : G.IsEdgeBlock B := ⟨hB, hcard2⟩
      obtain ⟨-, ⟨φ⟩⟩ := isEdgeBlock_iff_nonempty_iso_completeGraph_two.mp hedge
      have hB_ep := hKC.2 B hB
      have h01 : edgePathMatrix (completeGraph (Fin 2)) 0 1 = 2 := by
        have hne : φ.symm 0 ≠ φ.symm 1 := φ.symm.injective.ne (by decide)
        have hmat := congrFun (congrFun hB_ep (φ.symm 0)) (φ.symm 1)
        have hiso := edgePathMatrix_iso φ (φ.symm 0) (φ.symm 1)
        simp only [RelIso.apply_symm_apply] at hiso
        rw [hiso, hmat]
        simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_apply]
        split_ifs
        · exact absurd ‹_› hne
        · norm_num
      have hdeg := edgePathMatrix_le_degree (completeGraph (Fin 2)) (u := 0) 1
      have hdeg1 : (completeGraph (Fin 2)).degree 0 = 1 := by decide
      omega
    have h3_ncard : 3 ≤ B.ncard := by omega
    have h3_encard : (3 : ℕ∞) ≤ B.encard := by
      rw [← hB_fin.cast_ncard_eq]
      exact Nat.cast_le.mpr h3_ncard
    have hv2 : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two h3_encard
    obtain ⟨d, hd⟩ := isVertexConnected_two_iff_exists_isOpen_earDecomposition.mp hv2
    obtain ⟨w₀, c, hc, hinit_eq⟩ := earStart_isCycle_exists d.start hd.start_isCycle
    have hlen0 : d.length = 0 := by
      by_contra hlen_ne
      have hlen_pos : 0 < d.length := Nat.pos_of_ne_zero hlen_ne
      let i₀ : Fin d.length := ⟨0, hlen_pos⟩
      have hsub0 : d.subgraphAfter i₀.castSucc = c.toSubgraph := by
        change d.subgraphAfter 0 = c.toSubgraph
        exact hinit_eq
      obtain ⟨u, v, p, hp, hu, hv, huv, hedge⟩ :=
        ear_open_exists (d.earAt i₀) (hd.earAt_kind_eq_open i₀)
      have hu_supp : u ∈ c.support := by
        rw [← Walk.mem_verts_toSubgraph, ← hsub0]
        exact hu
      have hv_supp : v ∈ c.support := by
        rw [← Walk.mem_verts_toSubgraph, ← hsub0]
        exact hv
      classical
      let c' := c.rotate u hu_supp
      have hc' : c'.IsCycle := hc.rotate hu_supp
      have hv_supp' : v ∈ c'.support := by
        rw [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate]
        exact c.mem_verts_toSubgraph.mpr hv_supp
      let q₁ := (c'.takeUntil v hv_supp').bypass
      let q₂ := (c'.dropUntil v hv_supp').reverse.bypass
      have hq₁_path : q₁.IsPath := (c'.takeUntil v hv_supp').bypass_isPath
      have hq₂_path : q₂.IsPath := (c'.dropUntil v hv_supp').reverse.bypass_isPath
      have hq12_disj : q₁.edges.Disjoint q₂.edges := by
        have hraw := hc'.isTrail.disjoint_edges_takeUntil_dropUntil hv_supp'
        rw [List.disjoint_left] at hraw ⊢
        intro e he1 he2
        have he1' := (c'.takeUntil v hv_supp').edges_bypass_subset_edges he1
        have he2' := (c'.dropUntil v hv_supp').reverse.edges_bypass_subset_edges he2
        rw [Walk.edges_reverse, List.mem_reverse] at he2'
        exact hraw he1' he2'
      have hp_not_c : ∀ e ∈ p.edges, e ∉ c.edges := fun e he hec ↦ by
        have he_sub : e ∈ (d.subgraphAfter i₀.castSucc).edgeSet := by
          rw [hsub0, Walk.edgeSet_toSubgraph]
          exact hec
        exact hedge e he he_sub
      have hc'_sub_c : ∀ e ∈ c'.edges, e ∈ c.edges := fun e he ↦ by
        rw [← Walk.mem_edges_toSubgraph, Walk.toSubgraph_rotate,
          Walk.mem_edges_toSubgraph] at he
        exact he
      have hp_q1_disj : p.edges.Disjoint q₁.edges := by
        rw [List.disjoint_left]
        intro e hep heq1
        have hec' := c'.edges_takeUntil_subset_edges hv_supp'
          ((c'.takeUntil v hv_supp').edges_bypass_subset_edges heq1)
        exact hp_not_c e hep (hc'_sub_c e hec')
      have hp_q2_disj : p.edges.Disjoint q₂.edges := by
        rw [List.disjoint_left]
        intro e hep heq2
        have he2' := (c'.dropUntil v hv_supp').reverse.edges_bypass_subset_edges heq2
        rw [Walk.edges_reverse, List.mem_reverse] at he2'
        have hec' := c'.edges_dropUntil_subset_edges hv_supp' he2'
        exact hp_not_c e hep (hc'_sub_c e hec')
      let P : Fin 3 → (G.induce B).Walk u v := fun k ↦
        match k with
        | ⟨0, _⟩ => p
        | ⟨1, _⟩ => q₁
        | ⟨2, _⟩ => q₂
      have h3_reach : (G.induce B).IsEdgeReachable 3 u v := by
        rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, isEdgeReachable_iff_exists_paths]
        refine ⟨P, fun k ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases k <;> assumption
        · fin_cases i <;> fin_cases j
          all_goals
            try exact absurd rfl hij
          · exact hp_q1_disj
          · exact hp_q2_disj
          · exact hp_q1_disj.symm
          · exact hq12_disj
          · exact hp_q2_disj.symm
          · exact hq12_disj.symm
      have h3_le : 3 ≤ edgePathMatrix (G.induce B) u v :=
        (le_edgePathMatrix_iff_isEdgeReachable (G.induce B) huv 3).mpr h3_reach
      have h2_eq : edgePathMatrix (G.induce B) u v = 2 := by
        have hmat := congrFun (congrFun (hKC.2 B hB) u) v
        simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_apply] at hmat
        split_ifs at hmat
        · exact absurd ‹_› huv
        · simpa using hmat
      omega
    have hlast : (0 : Fin (d.length + 1)) = Fin.last d.length := Fin.ext hlen0.symm
    have htop : c.toSubgraph = ⊤ := by
      rw [← hinit_eq, hlast, d.subgraphAfter_last]
    exact cycle_toSubgraph_eq_top_iso_cycleGraph hc htop
  · intro h2
    refine IsKCactus.edgePathMatrix_eq ⟨h2.1, fun B hB ↦ ?_⟩
    obtain ⟨-, i, hi, ⟨e⟩⟩ := h2.2 B hB
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · rw [← edgePathMatrix_iso e u v, edgePathMatrix_cycleGraph hi]
      have heuv : e u ≠ e v := e.injective.ne huv
      simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_apply]
      split_ifs <;> first | rfl | contradiction

end TwoCactusChar

section TwoCactusBounds

private lemma ncard_edgeSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [← (cycleGraph (m + 3)).coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  omega

/-- Every finite `2`-cactus on `n` vertices satisfies `n ≤ |E(G)|` and
`2 * |E(G)| ≤ 3 * (n - 1)`. -/
theorem IsTwoCactus.ncard_edgeSet_bounds [Finite V] {G : SimpleGraph V}
    (h : IsTwoCactus G) :
    Nat.card V ≤ G.edgeSet.ncard ∧ 2 * G.edgeSet.ncard ≤ 3 * (Nat.card V - 1) := by
  have hedge_sum := sum_block_ncard_edgeSet G
  have hcard_sum := sum_block_card_sub_one h.1
  have hblock_edge : ∀ B ∈ blockFinset G, (G.induce B).edgeSet.ncard = B.ncard := by
    intro B hB
    rw [mem_blockFinset] at hB
    obtain ⟨-, i, hi, ⟨e⟩⟩ := h.2 B hB
    have hcard_eq : B.ncard = i := IsCycleBlock.ncard_eq ⟨e⟩
    have he_eq : (G.induce B).edgeSet.ncard = (cycleGraph i).edgeSet.ncard := by
      classical
      have := (Set.toFinite B).fintype
      rw [← (G.induce B).coe_edgeFinset, ← (cycleGraph i).coe_edgeFinset,
        Set.ncard_coe_finset, Set.ncard_coe_finset, e.card_edgeFinset_eq]
    rw [he_eq, ncard_edgeSet_cycleGraph hi, hcard_eq]
  have hblock_ge3 : ∀ B ∈ blockFinset G, 3 ≤ B.ncard := by
    intro B hB
    rw [mem_blockFinset] at hB
    exact (h.2 B hB).three_le_ncard
  have htotal : G.edgeSet.ncard = ∑ B ∈ blockFinset G, B.ncard := by
    rw [hedge_sum]
    exact Finset.sum_congr rfl hblock_edge
  have hsplit : ∑ B ∈ blockFinset G, B.ncard =
      (∑ B ∈ blockFinset G, (B.ncard - 1)) + (blockFinset G).card := by
    calc
      ∑ B ∈ blockFinset G, B.ncard
        = ∑ B ∈ blockFinset G, ((B.ncard - 1) + 1) :=
          Finset.sum_congr rfl fun B hB ↦ by have h3 := hblock_ge3 B hB; omega
      _ = (∑ B ∈ blockFinset G, (B.ncard - 1)) + (blockFinset G).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have h2s : 2 * (blockFinset G).card ≤ Nat.card V - 1 := by
    rw [← hcard_sum]
    calc
      2 * (blockFinset G).card = ∑ _B ∈ blockFinset G, 2 := by simp [mul_comm]
      _ ≤ ∑ B ∈ blockFinset G, (B.ncard - 1) := by
        refine Finset.sum_le_sum fun B hB ↦ ?_
        have h3 := hblock_ge3 B hB
        omega
  have hs1 : 1 ≤ (blockFinset G).card := by
    obtain ⟨v₀⟩ := h.1.nonempty
    obtain ⟨B₀, hB₀, -⟩ := G.exists_isBlock_mem v₀
    exact Finset.card_pos.mpr ⟨B₀, (mem_blockFinset G B₀).mpr hB₀⟩
  have hn1 : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨h.1.nonempty, inferInstance⟩
  rw [htotal, hsplit, hcard_sum]
  omega

/-- Every finite nontrivial simple graph `G` with `edgePathMatrix G = 2 • offDiagOnes V`
satisfies `Nat.card V ≤ G.edgeSet.ncard` and `2 * G.edgeSet.ncard ≤ 3 * (Nat.card V - 1)`. -/
theorem twoCactus_edge_bounds [Finite V] [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    (h : edgePathMatrix G = 2 • offDiagOnes V) :
    Nat.card V ≤ G.edgeSet.ncard ∧ 2 * G.edgeSet.ncard ≤ 3 * (Nat.card V - 1) :=
  (edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus.mp h).ncard_edgeSet_bounds

end TwoCactusBounds

section Witnesses

/-- Positive witness: `circulantGraphFin 5 {1, 2, 3, 4}` is a `4`-cactus. -/
theorem isKCactus_circulantGraphFin_five :
    IsKCactus (circulantGraphFin 5 {1, 2, 3, 4}) 4 := by
  have hS : IsValidConnectionSet 5 {1, 2, 3, 4} := ⟨by decide, by decide⟩
  have hi : Nat.Coprime 2 5 := by decide
  have hiS : (2 : ZMod 5) ∈ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  have hcard : ({1, 2, 3, 4} : Finset (ZMod 5)).card = 4 := by decide
  have h := isKCactus_circulantGraphFin_of_coprime (by omega : 2 ≤ 5) hi hS hiS
  rwa [hcard] at h

/-- Positive witness: `circulantGraphFin 5 {2, 3}` is a `2`-cactus. -/
theorem isTwoCactus_circulantGraphFin_five_two_three :
    IsTwoCactus (circulantGraphFin 5 {2, 3}) := by
  have : Fact (1 < 5) := ⟨by decide⟩
  have hS : IsValidConnectionSet 5 {2, 3} := ⟨by decide, by decide⟩
  have hEP := edgePathMatrix_circulantGraphFin_of_coprime (by omega : 2 ≤ 5)
    (by decide : Nat.Coprime 2 5) hS (by decide)
  rw [show ({2, 3} : Finset (ZMod 5)).card = 2 by decide] at hEP
  exact edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus.mp hEP

/-- Positive witness: `cycleGraph 4` has edge-path matrix `2 • offDiagOnes (Fin 4)`. -/
theorem edgePathMatrix_cycleGraph_four :
    edgePathMatrix (cycleGraph 4) = 2 • offDiagOnes (Fin 4) :=
  edgePathMatrix_cycleGraph (by omega)

/-- Positive witness: `cycleGraph 4` is a `2`-cactus. -/
theorem isTwoCactus_cycleGraph_four : IsTwoCactus (cycleGraph 4) :=
  edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus.mp edgePathMatrix_cycleGraph_four

/-- Edge-count bounds witness on `cycleGraph 4`: `4 ≤ |E(C_4)|` and `2 * |E(C_4)| ≤ 9`. -/
theorem twoCactus_edge_bounds_cycleGraph_four :
    Nat.card (Fin 4) ≤ (cycleGraph 4).edgeSet.ncard ∧
      2 * (cycleGraph 4).edgeSet.ncard ≤ 3 * (Nat.card (Fin 4) - 1) :=
  twoCactus_edge_bounds edgePathMatrix_cycleGraph_four

/-- Negative witness: `completeGraph (Fin 4)` is not a `2`-cactus. -/
theorem not_isTwoCactus_completeGraph_four : ¬ IsTwoCactus (completeGraph (Fin 4)) :=
  fun h ↦ not_isCactus_completeGraph_four h.isCactus

/-- Negative witness: `edgePathMatrix (completeGraph (Fin 4)) ≠ 2 • offDiagOnes (Fin 4)`. -/
theorem edgePathMatrix_completeGraph_four_ne_two_smul :
    edgePathMatrix (completeGraph (Fin 4)) ≠ 2 • offDiagOnes (Fin 4) :=
  mt edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus.mp not_isTwoCactus_completeGraph_four

end Witnesses

end Papers.arxiv_2608_15992
