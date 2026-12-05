module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Shared Definitions for Claw-Free Cubic Graphs and Zero Forcing (`arXiv:2607.12890v1`)

Canonical definitions, structural unit predicates, and explicit graph families for the
formalization of *Claw-free cubic graphs and zero forcing* (`arXiv:2607.12890v1`) by Jorge Lozano,
Shahla Nasserasr, and Thomas Wall.

## Main declarations

- **Structural predicates & unit decompositions**: `IsDiamondFree`, `IsDiamondUnit`,
  `IsTriangleUnit`, `diamondUnits`, `triangleUnits`, `diamondUnitCount`, `triangleUnitCount`.
- **Canonical graph families**: `prismC3K2`, `diamondNecklace`, `diamondBracelet`, `diamondChain`,
  `HasDiamondBracelet`.
- **Maximum nullity & minimum rank bridge**: `maxNullity` ($M(G) = |V(G)| - \mathrm{mr}(G)$).

## Source correspondence

Corresponds to Section 1 of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`:
- Zero forcing & forcing chains (`103–109`): reused from `SimpleGraph.zeroForcingNumber`.
- Claw-free & cubic (`115–119`): reused from `SimpleGraph.IsClawFree` and
  `SimpleGraph.IsRegularOfDegree`.
- Maximum nullity $M(G)$ (`121`): `maxNullity` via `SimpleGraph.minRank`.
- Triangle & diamond units (`118–119`): `IsTriangleUnit`, `IsDiamondUnit`, `triangleUnitCount`,
  `diamondUnitCount`.
- Diamond necklaces $N_m$, bracelets $B_m$, chains $L_m$, prism $C_3 \Box K_2$
  (`129–146`, `458`): `diamondNecklace`, `diamondBracelet`, `diamondChain`, `prismC3K2`.

## Formalization Notes

None in this module (see `Papers/arxiv_2607_12890/README.md` for paper-level formalization notes).
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section StructuralPredicates

variable {V W : Type*}

/-- A simple graph `G` is **diamond-free** if it contains no induced subgraph isomorphic to the
4-vertex diamond `SimpleGraph.diamondGraph` ($K_4 \setminus e$). -/
def IsDiamondFree (G : SimpleGraph V) : Prop :=
  IsEmpty (SimpleGraph.diamondGraph ↪g G)

/-- Definitional expansion of `IsDiamondFree`. -/
lemma isDiamondFree_def (G : SimpleGraph V) :
    IsDiamondFree G = IsEmpty (SimpleGraph.diamondGraph ↪g G) := rfl

/-- Characterization of `IsDiamondFree`. -/
@[simp, grind =]
lemma isDiamondFree_iff (G : SimpleGraph V) :
    IsDiamondFree G ↔ IsEmpty (SimpleGraph.diamondGraph ↪g G) := Iff.rfl

/-- Graph isomorphisms preserve diamond-freeness. -/
lemma isDiamondFree_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsDiamondFree G ↔ IsDiamondFree H := by
  rw [isDiamondFree_iff, isDiamondFree_iff, isEmpty_iff, isEmpty_iff]
  exact ⟨fun h f ↦ h (e.symm.toEmbedding.comp f), fun h f ↦ h (e.toEmbedding.comp f)⟩

/-- A vertex subset `s : Finset V` forms a **diamond unit** in `G` if the induced subgraph
`G.induce (s : Set V)` is isomorphic to `SimpleGraph.diamondGraph`. -/
def IsDiamondUnit (G : SimpleGraph V) (s : Finset V) : Prop :=
  Nonempty (SimpleGraph.diamondGraph ≃g G.induce (s : Set V))

/-- Definitional expansion of `IsDiamondUnit`. -/
lemma isDiamondUnit_def (G : SimpleGraph V) (s : Finset V) :
    IsDiamondUnit G s = Nonempty (SimpleGraph.diamondGraph ≃g G.induce (s : Set V)) := rfl

/-- Characterization of `IsDiamondUnit`. -/
@[simp, grind =]
lemma isDiamondUnit_iff (G : SimpleGraph V) (s : Finset V) :
    IsDiamondUnit G s ↔ Nonempty (SimpleGraph.diamondGraph ≃g G.induce (s : Set V)) := Iff.rfl

/-- Every diamond unit has cardinality `4`. -/
lemma IsDiamondUnit.card_eq {G : SimpleGraph V} {s : Finset V} (hs : IsDiamondUnit G s) :
    s.card = 4 := by
  obtain ⟨e⟩ := hs
  simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv.symm

/-- A diamond-free graph contains no diamond units. -/
lemma not_isDiamondUnit_of_isDiamondFree {G : SimpleGraph V} (hG : IsDiamondFree G)
    (s : Finset V) : ¬ IsDiamondUnit G s := by
  rintro ⟨e⟩
  have emb : SimpleGraph.diamondGraph ↪g G :=
    (SimpleGraph.Embedding.induce (s : Set V)).comp e.toEmbedding
  exact hG.false emb

/-- A vertex subset `s : Finset V` forms a **triangle unit** in `G` if `s` induces a `3`-clique
that is not contained in any diamond unit of `G`. -/
def IsTriangleUnit (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsNClique 3 s ∧ ∀ d : Finset V, IsDiamondUnit G d → ¬ s ⊆ d

/-- Definitional expansion of `IsTriangleUnit`. -/
lemma isTriangleUnit_def (G : SimpleGraph V) (s : Finset V) :
    IsTriangleUnit G s = (G.IsNClique 3 s ∧ ∀ d : Finset V, IsDiamondUnit G d → ¬ s ⊆ d) := rfl

/-- Characterization of `IsTriangleUnit`. -/
@[simp, grind =]
lemma isTriangleUnit_iff (G : SimpleGraph V) (s : Finset V) :
    IsTriangleUnit G s ↔ G.IsNClique 3 s ∧ ∀ d : Finset V, IsDiamondUnit G d → ¬ s ⊆ d := Iff.rfl

/-- Every triangle unit has cardinality `3`. -/
lemma IsTriangleUnit.card_eq {G : SimpleGraph V} {s : Finset V} (hs : IsTriangleUnit G s) :
    s.card = 3 := hs.1.card_eq

/-- In a diamond-free graph, triangle units coincide with `3`-cliques. -/
lemma isTriangleUnit_iff_isNClique_of_isDiamondFree {G : SimpleGraph V}
    (hG : IsDiamondFree G) (s : Finset V) : IsTriangleUnit G s ↔ G.IsNClique 3 s :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun d hd _ ↦ not_isDiamondUnit_of_isDiamondFree hG d hd⟩⟩

/-- Diamond units correspond bijectively under graph isomorphisms. -/
lemma isDiamondUnit_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    IsDiamondUnit H (s.map e.toEquiv.toEmbedding) ↔ IsDiamondUnit G s := by
  classical
  let hSub : G.induce (s : Set V) ≃g H.induce ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_adj_iff }
  exact ⟨fun ⟨f⟩ ↦ ⟨hSub.symm.comp f⟩, fun ⟨f⟩ ↦ ⟨hSub.comp f⟩⟩

private lemma isNClique_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) (s : Finset V) :
    H.IsNClique n (s.map e.toEquiv.toEmbedding) ↔ G.IsNClique n s := by
  rw [SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
  refine and_congr ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩ Iff.rfl
  · refine (e.map_adj_iff).mp (h (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩)) (e.injective.ne hab))
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact (e.map_adj_iff).mpr (h ha' hb' fun heq ↦ hab (congrArg e heq))

/-- Triangle units correspond bijectively under graph isomorphisms. -/
lemma isTriangleUnit_map_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    IsTriangleUnit H (s.map e.toEquiv.toEmbedding) ↔ IsTriangleUnit G s := by
  classical
  simp only [isTriangleUnit_iff]
  refine and_congr (isNClique_map_iso_iff e 3 s) ⟨fun h d hd hsd ↦ ?_, fun h d hd hsd ↦ ?_⟩
  · have hd' : IsDiamondUnit H (d.map e.toEquiv.toEmbedding) :=
      (isDiamondUnit_map_iso_iff e d).mpr hd
    exact h (d.map e.toEquiv.toEmbedding) hd' (Finset.map_subset_map.mpr hsd)
  · let d' : Finset V := d.map e.symm.toEquiv.toEmbedding
    have hd' : IsDiamondUnit G d' := (isDiamondUnit_map_iso_iff e.symm d).mpr hd
    refine h d' hd' fun v hv ↦ ?_
    have hmem : e v ∈ d := hsd (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    exact Finset.mem_map.mpr ⟨e v, hmem, e.symm_apply_apply v⟩

/-- The finset of all diamond units of a finite graph `G`. -/
noncomputable def diamondUnits [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsDiamondUnit G)

/-- Definitional expansion of `diamondUnits`. -/
lemma diamondUnits_def [Fintype V] (G : SimpleGraph V) :
    diamondUnits G =
      @Finset.filter (Finset V) (IsDiamondUnit G) (Classical.decPred _) Finset.univ := by
  classical
  rfl

/-- Membership characterization for `diamondUnits`. -/
@[simp, grind =]
lemma mem_diamondUnits_iff [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    s ∈ diamondUnits G ↔ IsDiamondUnit G s := by
  classical
  simp [diamondUnits]

/-- The finset of all triangle units of a finite graph `G`. -/
noncomputable def triangleUnits [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsTriangleUnit G)

/-- Definitional expansion of `triangleUnits`. -/
lemma triangleUnits_def [Fintype V] (G : SimpleGraph V) :
    triangleUnits G =
      @Finset.filter (Finset V) (IsTriangleUnit G) (Classical.decPred _) Finset.univ := by
  classical
  rfl

/-- Membership characterization for `triangleUnits`. -/
@[simp, grind =]
lemma mem_triangleUnits_iff [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    s ∈ triangleUnits G ↔ IsTriangleUnit G s := by
  classical
  simp [triangleUnits]

/-- The number `D` of diamond units in a finite graph `G`. -/
noncomputable def diamondUnitCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (diamondUnits G).card

/-- The number `T` of triangle units in a finite graph `G`. -/
noncomputable def triangleUnitCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (triangleUnits G).card

/-- Definitional expansion of `diamondUnitCount`. -/
lemma diamondUnitCount_def [Fintype V] (G : SimpleGraph V) :
    diamondUnitCount G = (diamondUnits G).card := rfl

/-- Definitional expansion of `triangleUnitCount`. -/
lemma triangleUnitCount_def [Fintype V] (G : SimpleGraph V) :
    triangleUnitCount G = (triangleUnits G).card := rfl

/-- In a diamond-free graph, `diamondUnitCount G = 0`. -/
lemma diamondUnitCount_eq_zero_of_isDiamondFree [Fintype V] {G : SimpleGraph V}
    (hG : IsDiamondFree G) : diamondUnitCount G = 0 := by
  classical
  rw [diamondUnitCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  exact not_isDiamondUnit_of_isDiamondFree hG s ((mem_diamondUnits_iff G s).mp hs)

/-- Graph isomorphisms preserve `diamondUnitCount`. -/
lemma diamondUnitCount_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : diamondUnitCount G = diamondUnitCount H := by
  classical
  simp only [diamondUnitCount_def]
  refine Finset.card_bij (fun s _ ↦ s.map e.toEquiv.toEmbedding)
    (fun s hs ↦ (mem_diamondUnits_iff H _).mpr
      ((isDiamondUnit_map_iso_iff e s).mpr ((mem_diamondUnits_iff G s).mp hs)))
    (fun s₁ _ s₂ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h)
    (fun t ht ↦ ⟨t.map e.symm.toEquiv.toEmbedding,
      (mem_diamondUnits_iff G _).mpr
        ((isDiamondUnit_map_iso_iff e.symm t).mpr ((mem_diamondUnits_iff H t).mp ht)),
      (by ext x
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
              obtain ⟨z, hz, rfl⟩ := hy
              simpa [← hyx] using hz,
            fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩)⟩)

/-- Graph isomorphisms preserve `triangleUnitCount`. -/
lemma triangleUnitCount_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : triangleUnitCount G = triangleUnitCount H := by
  classical
  simp only [triangleUnitCount_def]
  refine Finset.card_bij (fun s _ ↦ s.map e.toEquiv.toEmbedding)
    (fun s hs ↦ (mem_triangleUnits_iff H _).mpr
      ((isTriangleUnit_map_iso_iff e s).mpr ((mem_triangleUnits_iff G s).mp hs)))
    (fun s₁ _ s₂ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h)
    (fun t ht ↦ ⟨t.map e.symm.toEquiv.toEmbedding,
      (mem_triangleUnits_iff G _).mpr
        ((isTriangleUnit_map_iso_iff e.symm t).mpr ((mem_triangleUnits_iff H t).mp ht)),
      (by ext x
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
              obtain ⟨z, hz, rfl⟩ := hy
              simpa [← hyx] using hz,
            fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩)⟩)

end StructuralPredicates

section MaximumNullity

variable {V : Type*} [Fintype V]

/-- The **maximum nullity** $M(G)$ over $\mathbb{R}$ of a finite simple graph `G`, defined as
$|V(G)| - \mathrm{mr}(G)$ via `SimpleGraph.minRank`. -/
noncomputable def maxNullity (G : SimpleGraph V) : ℕ :=
  Fintype.card V - G.minRank ℝ

/-- Definitional expansion of `maxNullity`. -/
lemma maxNullity_def (G : SimpleGraph V) :
    maxNullity G = Fintype.card V - G.minRank ℝ := rfl

/-- `maxNullity G` equals `Fintype.card V - G.minRank ℝ`. -/
@[simp, grind =]
lemma maxNullity_eq (G : SimpleGraph V) :
    maxNullity G = Fintype.card V - G.minRank ℝ := rfl

end MaximumNullity

section GraphFamilies

/-- The triangular prism graph $C_3 \Box K_2$ on `Fin 3 × Fin 2`. -/
def prismC3K2 : SimpleGraph (Fin 3 × Fin 2) :=
  SimpleGraph.cycleGraph 3 □ (⊤ : SimpleGraph (Fin 2))

/-- Decidable adjacency instance for `prismC3K2`. -/
instance instDecidableRelPrismC3K2 : DecidableRel prismC3K2.Adj := fun x y ↦
  inferInstanceAs (Decidable
    ((SimpleGraph.cycleGraph 3).Adj x.1 y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1))

/-- Definitional expansion of `prismC3K2`. -/
lemma prismC3K2_def :
    prismC3K2 = SimpleGraph.cycleGraph 3 □ (⊤ : SimpleGraph (Fin 2)) := rfl

/-- Adjacency characterization for `prismC3K2`. -/
@[simp, grind =]
lemma prismC3K2_adj (x y : Fin 3 × Fin 2) :
    prismC3K2.Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  simp [prismC3K2_def, SimpleGraph.boxProd_adj, SimpleGraph.cycleGraph_three_eq_top]

/-- The **diamond necklace** $N_m$ on `Fin m × Fin 4`: `m` diamond units (`0 = a_k`, `1 = b_k`,
`2 = c_k`, `3 = d_k`, missing edge `{a_k, b_k}`) linked cyclically by edges
`{(k, 0), ((k + 1) % m, 1)}` for `m ≥ 2`. -/
def diamondNecklace (m : ℕ) : SimpleGraph (Fin m × Fin 4) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
      (u.1 ≠ v.1 ∧
        ((v.1.val = (u.1.val + 1) % m ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = (v.1.val + 1) % m ∧ v.2 = 0 ∧ u.2 = 1)))
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨hne, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)⟩
    · refine Or.inl ⟨h1.symm, h2.symm, ?_⟩
      intro hswap
      exact h3 (hswap.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))
    · exact Or.inr ⟨hne.symm, Or.inr ⟨h1, h2, h3⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨h1, h2, h3⟩⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h2, _⟩ | ⟨hne, _⟩
    · exact h2 rfl
    · exact hne rfl⟩

/-- Decidable adjacency instance for `diamondNecklace m`. -/
instance instDecidableRelDiamondNecklace (m : ℕ) : DecidableRel (diamondNecklace m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
      (u.1 ≠ v.1 ∧
        ((v.1.val = (u.1.val + 1) % m ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = (v.1.val + 1) % m ∧ v.2 = 0 ∧ u.2 = 1)))))

/-- Adjacency characterization for `diamondNecklace m`. -/
@[simp, grind =]
lemma diamondNecklace_adj (m : ℕ) (u v : Fin m × Fin 4) :
    (diamondNecklace m).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
        (u.1 ≠ v.1 ∧
          ((v.1.val = (u.1.val + 1) % m ∧ u.2 = 0 ∧ v.2 = 1) ∨
            (u.1.val = (v.1.val + 1) % m ∧ v.2 = 0 ∧ u.2 = 1))) := Iff.rfl

/-- The **diamond bracelet** $B_m$ on `Fin 3 ⊕ (Fin m × Fin 4)` (`m ≥ 1`): triangle
`T_0 = {a_0, b_0, c_0}` (`0, 1, 2`) linked to a chain of `m` diamonds by `{b_0, b_1}`
and `{a_0, a_m}`, with `{a_i, b_{i+1}}` for `i + 1 < m`. -/
def diamondBracelet (m : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin m × Fin 4)) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inl x, .inr v =>
      (x = 1 ∧ v.1.val = 0 ∧ v.2 = 1) ∨ (x = 0 ∧ v.1.val + 1 = m ∧ v.2 = 0)
    | .inr u, .inl y =>
      (y = 1 ∧ u.1.val = 0 ∧ u.2 = 1) ∨ (y = 0 ∧ u.1.val + 1 = m ∧ u.2 = 0)
    | .inr u, .inr v =>
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
        ((v.1.val = u.1.val + 1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 0 ∧ u.2 = 1))
  symm := ⟨by
    rintro (x | u) (y | v) h
    · exact ne_comm.mp h
    · exact h
    · exact h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine Or.inl ⟨h1.symm, h2.symm, ?_⟩
        intro hswap
        exact h3 (hswap.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨by
    rintro (x | u) h
    · exact h rfl
    · rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h2 rfl
      · omega
      · omega⟩

/-- Decidable adjacency instance for `diamondBracelet m`. -/
instance instDecidableRelDiamondBracelet (m : ℕ) :
    DecidableRel (diamondBracelet m).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x ≠ y))
  | .inl x, .inr v => inferInstanceAs (Decidable (
      (x = 1 ∧ v.1.val = 0 ∧ v.2 = 1) ∨ (x = 0 ∧ v.1.val + 1 = m ∧ v.2 = 0)))
  | .inr u, .inl y => inferInstanceAs (Decidable (
      (y = 1 ∧ u.1.val = 0 ∧ u.2 = 1) ∨ (y = 0 ∧ u.1.val + 1 = m ∧ u.2 = 0)))
  | .inr u, .inr v => inferInstanceAs (Decidable (
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
        ((v.1.val = u.1.val + 1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 0 ∧ u.2 = 1))))

/-- Adjacency characterization inside `diamondBracelet m` (triangle vertices). -/
@[simp, grind =]
lemma diamondBracelet_adj_inl_inl (m : ℕ) (x y : Fin 3) :
    (diamondBracelet m).Adj (.inl x) (.inl y) ↔ x ≠ y := Iff.rfl

/-- Adjacency characterization inside `diamondBracelet m` (triangle to diamond). -/
@[simp, grind =]
lemma diamondBracelet_adj_inl_inr (m : ℕ) (x : Fin 3) (v : Fin m × Fin 4) :
    (diamondBracelet m).Adj (.inl x) (.inr v) ↔
      (x = 1 ∧ v.1.val = 0 ∧ v.2 = 1) ∨ (x = 0 ∧ v.1.val + 1 = m ∧ v.2 = 0) := Iff.rfl

/-- Adjacency characterization inside `diamondBracelet m` (diamond to triangle). -/
@[simp, grind =]
lemma diamondBracelet_adj_inr_inl (m : ℕ) (u : Fin m × Fin 4) (y : Fin 3) :
    (diamondBracelet m).Adj (.inr u) (.inl y) ↔
      (y = 1 ∧ u.1.val = 0 ∧ u.2 = 1) ∨ (y = 0 ∧ u.1.val + 1 = m ∧ u.2 = 0) := Iff.rfl

/-- Adjacency characterization inside `diamondBracelet m` (diamond vertices). -/
@[simp, grind =]
lemma diamondBracelet_adj_inr_inr (m : ℕ) (u v : Fin m × Fin 4) :
    (diamondBracelet m).Adj (.inr u) (.inr v) ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
        ((v.1.val = u.1.val + 1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 0 ∧ u.2 = 1)) := Iff.rfl

/-- Predicate asserting that `G` contains a diamond bracelet $B_m$ (`m ≥ 1`) as an induced
subgraph. (In any cubic graph, every subgraph isomorphic to $B_m$ is automatically induced.) -/
def HasDiamondBracelet {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (diamondBracelet m ↪g G)

/-- Definitional expansion of `HasDiamondBracelet`. -/
lemma hasDiamondBracelet_def {V : Type*} (G : SimpleGraph V) :
    HasDiamondBracelet G = (∃ m : ℕ, 1 ≤ m ∧ Nonempty (diamondBracelet m ↪g G)) := rfl

/-- Characterization of `HasDiamondBracelet`. -/
@[simp, grind =]
lemma hasDiamondBracelet_iff {V : Type*} (G : SimpleGraph V) :
    HasDiamondBracelet G ↔ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (diamondBracelet m ↪g G) := Iff.rfl

/-- The **diamond chain** $L_m$ on `Fin 3 ⊕ (Fin m × Fin 4) ⊕ Fin 3` (`m ≥ 1`): two disjoint
triangles `T_1, T_2` linked by a path of `m` diamonds (`inl 0 ~ (0, 1)`, `(i, 0) ~ (i+1, 1)`,
`(m-1, 0) ~ inr 0`). -/
def diamondChain (m : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin m × Fin 4) ⊕ Fin 3) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inl x, .inr (.inl v) => x = 0 ∧ v.1.val = 0 ∧ v.2 = 1
    | .inr (.inl u), .inl y => y = 0 ∧ u.1.val = 0 ∧ u.2 = 1
    | .inr (.inr x), .inr (.inr y) => x ≠ y
    | .inr (.inl u), .inr (.inr y) => y = 0 ∧ u.1.val + 1 = m ∧ u.2 = 0
    | .inr (.inr x), .inr (.inl v) => x = 0 ∧ v.1.val + 1 = m ∧ v.2 = 0
    | .inr (.inl u), .inr (.inl v) =>
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
        ((v.1.val = u.1.val + 1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 0 ∧ u.2 = 1))
    | _, _ => False
  symm := ⟨by
    rintro (x | (u | x)) (y | (v | y)) h
    · exact ne_comm.mp h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine Or.inl ⟨h1.symm, h2.symm, ?_⟩
        intro hswap
        exact h3 (hswap.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact h
    · exact h
    · exact h
    · exact ne_comm.mp h⟩
  loopless := ⟨by
    rintro (x | (u | x)) h
    · exact h rfl
    · rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h2 rfl
      · omega
      · omega
    · exact h rfl⟩

/-- Adjacency characterization for `diamondChain m` on the left triangle. -/
@[simp, grind =]
lemma diamondChain_adj_inl_inl (m : ℕ) (x y : Fin 3) :
    (diamondChain m).Adj (.inl x) (.inl y) ↔ x ≠ y := Iff.rfl

/-- Adjacency characterization for `diamondChain m` from left triangle to diamond chain. -/
@[simp, grind =]
lemma diamondChain_adj_inl_mid (m : ℕ) (x : Fin 3) (v : Fin m × Fin 4) :
    (diamondChain m).Adj (.inl x) (.inr (.inl v)) ↔
      x = 0 ∧ v.1.val = 0 ∧ v.2 = 1 := Iff.rfl

/-- Adjacency characterization for `diamondChain m` from diamond chain to left triangle. -/
@[simp, grind =]
lemma diamondChain_adj_mid_inl (m : ℕ) (u : Fin m × Fin 4) (y : Fin 3) :
    (diamondChain m).Adj (.inr (.inl u)) (.inl y) ↔
      y = 0 ∧ u.1.val = 0 ∧ u.2 = 1 := Iff.rfl

/-- Adjacency characterization for `diamondChain m` on the right triangle. -/
@[simp, grind =]
lemma diamondChain_adj_inr_inr (m : ℕ) (x y : Fin 3) :
    (diamondChain m).Adj (.inr (.inr x)) (.inr (.inr y)) ↔ x ≠ y := Iff.rfl

/-- Adjacency characterization for `diamondChain m` from diamond chain to right triangle. -/
@[simp, grind =]
lemma diamondChain_adj_mid_inr (m : ℕ) (u : Fin m × Fin 4) (y : Fin 3) :
    (diamondChain m).Adj (.inr (.inl u)) (.inr (.inr y)) ↔
      y = 0 ∧ u.1.val + 1 = m ∧ u.2 = 0 := Iff.rfl

/-- Adjacency characterization for `diamondChain m` from right triangle to diamond chain. -/
@[simp, grind =]
lemma diamondChain_adj_inr_mid (m : ℕ) (x : Fin 3) (v : Fin m × Fin 4) :
    (diamondChain m).Adj (.inr (.inr x)) (.inr (.inl v)) ↔
      x = 0 ∧ v.1.val + 1 = m ∧ v.2 = 0 := Iff.rfl

/-- Adjacency characterization for `diamondChain m` inside the diamond chain. -/
@[simp, grind =]
lemma diamondChain_adj_mid (m : ℕ) (u v : Fin m × Fin 4) :
    (diamondChain m).Adj (.inr (.inl u)) (.inr (.inl v)) ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1 ∨ u.2 = 1 ∧ v.2 = 0)) ∨
        ((v.1.val = u.1.val + 1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
          (u.1.val = v.1.val + 1 ∧ v.2 = 0 ∧ u.2 = 1)) := Iff.rfl

end GraphFamilies

end Papers.arxiv_2607_12890
