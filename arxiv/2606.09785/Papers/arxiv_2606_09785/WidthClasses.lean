module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09785.RankWidthLinear
public import Papers.arxiv_2606_09785.TwinWidthLinear
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.ModelTheory.Graph

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Width-Parameter Graph Classes and Corollary `cor:width`

This module formalizes Corollary `cor:width` of Cardinal, McCarty, and Yuditsky
(*Biclique decompositions from Welzl orders*, `arXiv:2606.09785`):

* **Unconditional branches** (under standard Lean axioms):
  - `cor_width_twinWidth`: every graph class of bounded twin-width admits `O(n log² n)` biclique
    decompositions (answering the question of `[CY25]`).
  - `cor_width_rankWidth`: every graph class of bounded rank-width admits `O(n log² n)` biclique
    decompositions (also used in Section 3.3 for quantum circuit complexity).
  - `cor_width_flipWidth`: every graph class of bounded flip-width admits `O(n log² n)` biclique
    decompositions (proving linear neighborhood complexity `η_G(m) ≤ (k * 2^k + 1) * m` from
    radius-2 flip-width `≤ k` directly via the hideout lemma).
  - `cor_width_mergeWidth`: every graph class of bounded merge-width admits `O(n log² n)` biclique
    decompositions (proving `HasBoundedMergeWidth 𝒞 → HasBoundedFlipWidth 𝒞` directly via
    `mw_{2r}(G) ≤ w → fw_r(G) ≤ w + 2^w`).
* **Conditional branch on the monadic-dependence conjecture (`[monDep26]`)**:
  - Genuine mathematical carrier for monadically dependent graph classes (`IsMonadicallyDependent`,
    via `FirstOrder.Language` FO transductions), with non-vacuity witnesses
    (`isMonadicallyDependent_edgeless`, `isMonadicallyDependent_complete`).
  - `cor_width_monadicallyDependent`, taking the almost-linear neighborhood complexity conjecture
    for monadically dependent graph classes (`MonadicallyDependentAlmostLinearConjecture`, cited as
    the announced proof `[monDep26]` at `main.tex:243`, subsequently posted as `arXiv:2607.10941`)
    as an explicit named `Prop` hypothesis.
-/

namespace Papers.arxiv_2606_09785

public section

universe u

/-- A class of finite simple graphs at universe level `u`. -/
abbrev GraphClass : Type (u + 1) :=
  ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop

/-! ### 1. Flip-Width (Toruńczyk 2023) -/

section FlipWidth

/-- A `k`-flip of a vertex set `V`: a partition `part : V → Fin k` together with a symmetric
relation `flip` indicating which pairs of parts have their adjacency toggled. -/
structure GraphFlip (V : Type u) (k : ℕ) where
  /-- Assignment of vertices to at most `k` parts. -/
  part : V → Fin k
  /-- Pairs of parts whose inter-part adjacency is complemented. -/
  flip : Fin k → Fin k → Prop
  /-- Symmetry of the flip relation. -/
  flip_symm : ∀ a b, flip a b → flip b a

/-- Apply a `k`-flip `F` to a simple graph `G`, toggling adjacency between distinct vertices
whose parts are related by `F.flip`. -/
def GraphFlip.apply {V : Type u} {k : ℕ} (F : GraphFlip V k) (G : SimpleGraph V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ ¬ F.flip (F.part u) (F.part v))
  symm := ⟨fun _ _ ⟨hne, hiff⟩ ↦ ⟨hne.symm, by
    rw [G.adj_comm, show F.flip (F.part _) (F.part _) ↔ F.flip (F.part _) (F.part _) from
      ⟨fun h ↦ F.flip_symm _ _ h, fun h ↦ F.flip_symm _ _ h⟩]
    exact hiff⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The trivial (identity) `k`-flip for `1 ≤ k`, which toggles no edges. -/
def GraphFlip.trivial (V : Type u) {k : ℕ} (hk : 1 ≤ k) : GraphFlip V k where
  part _ := ⟨0, hk⟩
  flip _ _ := False
  flip_symm _ _ h := h

/-- Applying the trivial flip leaves `G` unchanged. -/
theorem GraphFlip.trivial_apply {V : Type u} {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph V) :
    (GraphFlip.trivial V hk).apply G = G := by
  ext u v
  simp only [GraphFlip.apply, GraphFlip.trivial, not_false_eq_true, iff_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- Inductive winning predicate for Cop in Toruńczyk's radius-`r`, `k`-flip Cops-and-Robber game on
`G`: from Robber position `v` and current `k`-flip `F`, Cop wins if `v` is isolated in `F.apply G`,
or if Cop can choose a next `k`-flip `F'` such that Cop wins from every position `v'` reachable by
Robber within distance `≤ r` in `F.apply G`. -/
inductive CopWinsFlipGame {V : Type u} (G : SimpleGraph V) (r k : ℕ) :
    V → GraphFlip V k → Prop
  | isolated (v : V) (F : GraphFlip V k)
      (hiso : ∀ w : V, ¬ (F.apply G).Adj v w) : CopWinsFlipGame G r k v F
  | move (v : V) (F F' : GraphFlip V k)
      (hstep : ∀ v' : V, (F.apply G).edist v v' ≤ r → CopWinsFlipGame G r k v' F') :
      CopWinsFlipGame G r k v F

/-- A graph `G` has radius-`r` flip-width at most `k` if `1 ≤ k` and Cop has a winning strategy in
the radius-`r`, `k`-flip game from every starting Robber vertex. -/
def HasRadiusFlipWidthLe {V : Type u} (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ hk : 1 ≤ k, ∀ v : V, CopWinsFlipGame G r k v (GraphFlip.trivial V hk)

/-- A graph class `𝒞` has *bounded flip-width* if for every radius `r ≥ 1`, there exists `k : ℕ`
such that every graph `G ∈ 𝒞` has radius-`r` flip-width at most `k`. -/
def HasBoundedFlipWidth (𝒞 : GraphClass.{u}) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    𝒞 G → HasRadiusFlipWidthLe G r k

/-- Non-vacuity witness: the class of edgeless graphs has bounded flip-width (width `1` at every
radius `r ≥ 1`). -/
theorem hasBoundedFlipWidth_edgeless :
    HasBoundedFlipWidth (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G = ⊥) := by
  intro r _
  refine ⟨1, fun G hG ↦ ⟨le_rfl, fun v ↦ CopWinsFlipGame.isolated v _ fun w hadj ↦ ?_⟩⟩
  rw [GraphFlip.trivial_apply, hG] at hadj
  exact hadj

/-- Non-vacuity witness: the class of complete graphs has bounded flip-width (width `1` at every
radius `r ≥ 1`). -/
theorem hasBoundedFlipWidth_complete :
    HasBoundedFlipWidth (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G = ⊤) := by
  intro r _
  refine ⟨1, fun {V} _ G hG ↦ ⟨le_rfl, fun v ↦ ?_⟩⟩
  let Fcompl : GraphFlip V 1 :=
    { part := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      flip := fun _ _ ↦ True
      flip_symm := fun _ _ h ↦ h }
  refine CopWinsFlipGame.move v _ Fcompl fun v' _ ↦ CopWinsFlipGame.isolated v' Fcompl fun w hw ↦ ?_
  have h1 := hw.2
  simp only [Fcompl, hG, SimpleGraph.top_adj, hw.1, not_true_eq_false, iff_false,
    not_not] at h1

end FlipWidth

/-! ### 2. Merge-Width (Dreier–Toruńczyk 2025) -/

section MergeWidth

/-- A merge sequence `(part 0, resolved 0), …, (part steps, resolved steps)` for a simple graph
`G : SimpleGraph V` (Dreier–Toruńczyk 2025; Bonamy–Geniet, arXiv:2504.08266):
* `part 0` is the discrete partition into singletons and `part (Fin.last steps)` is the indiscrete
  partition `{V}`;
* `part` coarsens monotonically (`part i ≤ part (i + 1)`);
* `resolved : Fin (steps + 1) → SimpleGraph V` is a monotonically increasing sequence of symmetric
  irreflexive graphs of resolved pairs starting at `resolved 0 = ⊥`;
* at every stage `t`, unresolved distinct pairs between equivalent vertices agree in `G`. -/
structure MergeConstructionSeq {V : Type u} (G : SimpleGraph V) where
  /-- Number of construction steps. -/
  steps : ℕ
  /-- Partition of `V` at each stage `t : Fin (steps + 1)`. -/
  part : Fin (steps + 1) → Setoid V
  /-- Graph of resolved vertex pairs at each stage `t : Fin (steps + 1)`. -/
  resolved : Fin (steps + 1) → SimpleGraph V
  /-- Initial partition is discrete (`u ≈ v ↔ u = v`). -/
  part_zero : ∀ u v : V, (part 0).r u v ↔ u = v
  /-- Final partition is indiscrete (`∀ u v, u ≈ v`). -/
  part_last : ∀ u v : V, (part (Fin.last steps)).r u v
  /-- Partitions coarsen monotonically at every step. -/
  part_mono : ∀ (i : Fin steps) (u v : V), (part i.castSucc).r u v → (part i.succ).r u v
  /-- Initially no pair is resolved. -/
  resolved_zero : resolved 0 = ⊥
  /-- Resolved pairs grow monotonically. -/
  resolved_mono : ∀ (i : Fin steps) (u v : V),
    (resolved i.castSucc).Adj u v → (resolved i.succ).Adj u v
  /-- Unresolved distinct pairs between equivalent vertices agree in `G`. -/
  unresolved_homogeneous : ∀ (t : Fin (steps + 1)) (u₁ u₂ v₁ v₂ : V),
    (part t).r u₁ u₂ → (part t).r v₁ v₂ → u₁ ≠ v₁ → u₂ ≠ v₂ →
    ¬ (resolved t).Adj u₁ v₁ → ¬ (resolved t).Adj u₂ v₂ →
    (G.Adj u₁ v₁ ↔ G.Adj u₂ v₂)

/-- A graph `G` has radius-`r` merge-width at most `w` (Dreier–Toruńczyk 2025; Bonamy–Geniet,
arXiv:2504.08266) if `1 ≤ w` and `G` admits a merge sequence `(part, resolved)` such that at every
step `i : Fin steps` and every vertex `v : V`, the radius-`r` ball around `v` in `resolved i.succ`
intersects at most `w` equivalence classes of the previous partition `part i.castSucc`. -/
def HasRadiusMergeWidthLe {V : Type u} (G : SimpleGraph V) (r w : ℕ) : Prop :=
  1 ≤ w ∧ ∃ seq : MergeConstructionSeq G,
    ∀ (i : Fin seq.steps) (v : V),
      ((Quotient.mk (seq.part i.castSucc)) ''
        {u : V | (seq.resolved i.succ).edist v u ≤ r}).ncard ≤ w

/-- A graph class `𝒞` has *bounded merge-width* if for every radius `r ≥ 1`, there exists `w : ℕ`
such that every graph `G ∈ 𝒞` has radius-`r` merge-width at most `w`. -/
def HasBoundedMergeWidth (𝒞 : GraphClass.{u}) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ w : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    𝒞 G → HasRadiusMergeWidthLe G r w

private lemma ncard_image_edist_bot_le_one {V : Type u} (s : Setoid V) (r : ℕ) (v : V) :
    ((Quotient.mk s) '' {u : V | (⊥ : SimpleGraph V).edist v u ≤ r}).ncard ≤ 1 := by
  have hsub : {u : V | (⊥ : SimpleGraph V).edist v u ≤ r} ⊆ {v} := by
    intro u hu
    rw [Set.mem_singleton_iff]
    by_contra huv
    have htop : (⊥ : SimpleGraph V).edist v u = ⊤ := by
      refine SimpleGraph.edist_eq_top_of_not_reachable fun hreach ↦ ?_
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact huv rfl
      | cons hadj _ => exact hadj
    have hu' : (⊥ : SimpleGraph V).edist v u ≤ r := hu
    rw [htop] at hu'
    exact not_le_of_gt (WithTop.coe_lt_top r) hu'
  calc ((Quotient.mk s) '' {u : V | (⊥ : SimpleGraph V).edist v u ≤ r}).ncard
      ≤ ({u : V | (⊥ : SimpleGraph V).edist v u ≤ r}).ncard :=
        Set.ncard_image_le ((Set.finite_singleton v).subset hsub)
    _ ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub
    _ = 1 := Set.ncard_singleton v

/-- Non-vacuity witness: the class of edgeless graphs has bounded merge-width (width `1`). -/
theorem hasBoundedMergeWidth_edgeless :
    HasBoundedMergeWidth (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G = ⊥) := by
  classical
  intro r _
  refine ⟨1, fun {V} _ G hG ↦ ⟨le_rfl, ?_⟩⟩
  let botS : Setoid V := ⟨Eq, eq_equivalence⟩
  let topS : Setoid V := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  exact ⟨{
    steps := 1
    part := fun t ↦ if t = 0 then botS else topS
    resolved := fun _ ↦ ⊥
    part_zero := fun _ _ ↦ by simp [botS]
    part_last := fun _ _ ↦ by simp [topS]
    part_mono := fun i _ _ _ ↦ by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero i))]
      trivial
    resolved_zero := rfl
    resolved_mono := fun _ _ _ h ↦ h
    unresolved_homogeneous := fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [hG]
  }, fun i v ↦ ncard_image_edist_bot_le_one _ r v⟩

/-- Non-edgeless non-vacuity witness: the class of complete graphs `G = ⊤` has bounded merge-width
(width `1`). -/
theorem hasBoundedMergeWidth_complete :
    HasBoundedMergeWidth (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G = ⊤) := by
  classical
  intro r _
  refine ⟨1, fun {V} _ G hG ↦ ⟨le_rfl, ?_⟩⟩
  let botS : Setoid V := ⟨Eq, eq_equivalence⟩
  let topS : Setoid V := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  exact ⟨{
    steps := 1
    part := fun t ↦ if t = 0 then botS else topS
    resolved := fun _ ↦ ⊥
    part_zero := fun _ _ ↦ by simp [botS]
    part_last := fun _ _ ↦ by simp [topS]
    part_mono := fun i _ _ _ ↦ by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero i))]
      trivial
    resolved_zero := rfl
    resolved_mono := fun _ _ _ h ↦ h
    unresolved_homogeneous := fun _ _ _ _ _ _ _ h1 h2 _ _ ↦ by simp [hG, h1, h2]
  }, fun i v ↦ ncard_image_edist_bot_le_one _ r v⟩

end MergeWidth

/-! ### 3. Monadically Dependent Graph Classes -/

section MonadicallyDependent

/-- Relations for `c`-colored graphs: one binary adjacency relation and `c` unary color
predicates. -/
inductive ColoredGraphRel (c : ℕ) : ℕ → Type
  | adj : ColoredGraphRel c 2
  | color (i : Fin c) : ColoredGraphRel c 1

/-- First-order language of `c`-colored simple graphs. -/
@[expose] def coloredGraphLang (c : ℕ) : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := ColoredGraphRel c

/-- First-order `(coloredGraphLang c)`-structure associated to a simple graph `G` and vertex
coloring `col : V → Fin c`. -/
@[instance_reducible] def coloredGraphStructure {V : Type u} (G : SimpleGraph V) {c : ℕ}
    (col : V → Fin c) : (coloredGraphLang c).Structure V where
  funMap f := f.elim
  RelMap
    | .adj, x => G.Adj (x 0) (x 1)
    | .color i, x => col (x 0) = i

/-- A finite graph `H : SimpleGraph (Fin m)` is *realized by the FO transduction `(c, φ)`* from a
graph class `𝒞` if there exist a graph `G ∈ 𝒞`, a `c`-coloring `col` of `G`, and an embedding
`f : Fin m ↪ V` realizing `H` as the symmetrized irreflexive relation defined by `φ` on `(G, col)`.
-/
def FOTransducedBy (c : ℕ) (φ : (coloredGraphLang c).Formula (Fin 2)) (𝒞 : GraphClass.{u})
    {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (col : V → Fin c) (f : Fin m ↪ V),
    𝒞 G ∧ ∀ i j : Fin m,
      let _ : (coloredGraphLang c).Structure V := coloredGraphStructure G col
      H.Adj i j ↔ i ≠ j ∧ (φ.Realize ![f i, f j] ∨ φ.Realize ![f j, f i])

/-- A graph class `𝒞` is *monadically dependent* (monadically NIP) if no first-order transduction
`(c, φ)` over `c`-colored graphs in `𝒞` realizes the class of all finite graphs. -/
def IsMonadicallyDependent (𝒞 : GraphClass.{u}) : Prop :=
  ¬ ∃ (c : ℕ) (φ : (coloredGraphLang c).Formula (Fin 2)),
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)), FOTransducedBy c φ 𝒞 H

private lemma pathGraph_no_twins {n : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧
      ((SimpleGraph.pathGraph n).Adj i k ↔ ¬ (SimpleGraph.pathGraph n).Adj j k) := by
  have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  have aux : ∀ {a b : Fin n}, a.1 < b.1 →
      ∃ k : Fin n, k ≠ a ∧ k ≠ b ∧
        ((SimpleGraph.pathGraph n).Adj a k ↔ ¬ (SimpleGraph.pathGraph n).Adj b k) := by
    intro a b hab
    by_cases h1 : a.1 + 1 = b.1
    · by_cases h2 : b.1 + 1 < n
      · refine ⟨⟨b.1 + 1, h2⟩, Fin.ne_of_val_ne (by change b.1 + 1 ≠ a.1; omega),
          Fin.ne_of_val_ne (by change b.1 + 1 ≠ b.1; omega), ?_⟩
        simp only [SimpleGraph.pathGraph_adj]
        constructor
        · intro h _; omega
        · intro hn; exact absurd (Or.inl trivial) hn
      · refine ⟨⟨a.1 - 1, by omega⟩, Fin.ne_of_val_ne (by change a.1 - 1 ≠ a.1; omega),
          Fin.ne_of_val_ne (by change a.1 - 1 ≠ b.1; omega), ?_⟩
        simp only [SimpleGraph.pathGraph_adj]
        constructor
        · intro _ h; omega
        · intro _; right; omega
    · by_cases h2 : a.1 + 2 = b.1
      · by_cases h3 : b.1 + 1 < n
        · refine ⟨⟨b.1 + 1, h3⟩, Fin.ne_of_val_ne (by change b.1 + 1 ≠ a.1; omega),
            Fin.ne_of_val_ne (by change b.1 + 1 ≠ b.1; omega), ?_⟩
          simp only [SimpleGraph.pathGraph_adj]
          constructor
          · intro h _; omega
          · intro hn; exact absurd (Or.inl trivial) hn
        · refine ⟨⟨a.1 - 1, by omega⟩, Fin.ne_of_val_ne (by change a.1 - 1 ≠ a.1; omega),
            Fin.ne_of_val_ne (by change a.1 - 1 ≠ b.1; omega), ?_⟩
          simp only [SimpleGraph.pathGraph_adj]
          constructor
          · intro _ h; omega
          · intro _; right; omega
      · refine ⟨⟨a.1 + 1, by omega⟩, Fin.ne_of_val_ne (by change a.1 + 1 ≠ a.1; omega),
          Fin.ne_of_val_ne (by change a.1 + 1 ≠ b.1; omega), ?_⟩
        simp only [SimpleGraph.pathGraph_adj]
        constructor
        · intro _ h; omega
        · intro _; left; trivial
  rcases hlt_or with h | h
  · exact aux h
  · obtain ⟨k, hkj, hki, hiff⟩ := aux h
    exact ⟨k, hki, hkj, ⟨fun hi hj ↦ (hiff.mp hj) hi,
      fun hnj ↦ Classical.byContradiction fun hni ↦ hnj (hiff.mpr hni)⟩⟩

/-- Non-vacuity witness: the class of edgeless graphs is monadically dependent (no `c`-color FO
transduction can realize `pathGraph (c + 4)`, because swapping two identically colored vertices of
an edgeless graph is an automorphism whereas `pathGraph (c + 4)` has no twins). -/
theorem isMonadicallyDependent_edgeless :
    IsMonadicallyDependent (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G = ⊥) := by
  classical
  rintro ⟨c, φ, hall⟩
  obtain ⟨V, _, G, col, f, hG, hreal⟩ := hall (c + 4) (SimpleGraph.pathGraph (c + 4))
  have hcard : Fintype.card (Fin c) < Fintype.card (Fin (c + 4)) := by simp
  obtain ⟨i, j, hij, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt (col ∘ f) hcard
  obtain ⟨k, hki, hkj, hdiff⟩ := pathGraph_no_twins (n := c + 4) (by omega) hij
  let _instS : (coloredGraphLang c).Structure V := coloredGraphStructure G col
  let sw : V ≃ V := Equiv.swap (f i) (f j)
  have hcol' : col (f i) = col (f j) := hcol
  let eqv : FirstOrder.Language.Equiv (coloredGraphLang c) V V :=
    { toEquiv := sw
      map_fun' := fun fn _ ↦ fn.elim
      map_rel' := fun r x ↦ by
        cases r with
        | adj =>
          change G.Adj (sw (x 0)) (sw (x 1)) ↔ G.Adj (x 0) (x 1)
          rw [hG]
          simp
        | color q =>
          change col (sw (x 0)) = q ↔ col (x 0) = q
          by_cases h1 : x 0 = f i
          · rw [h1, show sw (f i) = f j from Equiv.swap_apply_left _ _, hcol']
          · by_cases h2 : x 0 = f j
            · rw [h2, show sw (f j) = f i from Equiv.swap_apply_right _ _, hcol']
            · rw [show sw (x 0) = x 0 from Equiv.swap_apply_of_ne_of_ne h1 h2] }
  have hfk : sw (f k) = f k :=
    Equiv.swap_apply_of_ne_of_ne (f.injective.ne hki) (f.injective.ne hkj)
  have hfi : sw (f i) = f j := Equiv.swap_apply_left _ _
  have hcomp1 : (eqv ∘ ![f i, f k]) = ![f j, f k] := by
    funext t
    fin_cases t
    · exact hfi
    · exact hfk
  have hcomp2 : (eqv ∘ ![f k, f i]) = ![f k, f j] := by
    funext t
    fin_cases t
    · exact hfk
    · exact hfi
  have hr1 : φ.Realize ![f j, f k] ↔ φ.Realize ![f i, f k] := by
    rw [← hcomp1]; exact FirstOrder.Language.StrongHomClass.realize_formula eqv φ
  have hr2 : φ.Realize ![f k, f j] ↔ φ.Realize ![f k, f i] := by
    rw [← hcomp2]; exact FirstOrder.Language.StrongHomClass.realize_formula eqv φ
  have hik := hreal i k
  have hjk := hreal j k
  simp only [hki.symm, hkj.symm, ne_eq, not_false_eq_true, true_and] at hik hjk
  tauto

/-- Non-edgeless non-vacuity witness: the class of complete graphs `G = ⊤` is monadically
dependent. -/
theorem isMonadicallyDependent_complete :
    IsMonadicallyDependent (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G = ⊤) := by
  classical
  rintro ⟨c, φ, hall⟩
  obtain ⟨V, _, G, col, f, hG, hreal⟩ := hall (c + 4) (SimpleGraph.pathGraph (c + 4))
  have hcard : Fintype.card (Fin c) < Fintype.card (Fin (c + 4)) := by simp
  obtain ⟨i, j, hij, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt (col ∘ f) hcard
  obtain ⟨k, hki, hkj, hdiff⟩ := pathGraph_no_twins (n := c + 4) (by omega) hij
  let _instS : (coloredGraphLang c).Structure V := coloredGraphStructure G col
  let sw : V ≃ V := Equiv.swap (f i) (f j)
  have hcol' : col (f i) = col (f j) := hcol
  let eqv : FirstOrder.Language.Equiv (coloredGraphLang c) V V :=
    { toEquiv := sw
      map_fun' := fun fn _ ↦ fn.elim
      map_rel' := fun r x ↦ by
        cases r with
        | adj =>
          change G.Adj (sw (x 0)) (sw (x 1)) ↔ G.Adj (x 0) (x 1)
          rw [hG]
          simp [sw.injective.eq_iff]
        | color q =>
          change col (sw (x 0)) = q ↔ col (x 0) = q
          by_cases h1 : x 0 = f i
          · rw [h1, show sw (f i) = f j from Equiv.swap_apply_left _ _, hcol']
          · by_cases h2 : x 0 = f j
            · rw [h2, show sw (f j) = f i from Equiv.swap_apply_right _ _, hcol']
            · rw [show sw (x 0) = x 0 from Equiv.swap_apply_of_ne_of_ne h1 h2] }
  have hfk : sw (f k) = f k :=
    Equiv.swap_apply_of_ne_of_ne (f.injective.ne hki) (f.injective.ne hkj)
  have hfi : sw (f i) = f j := Equiv.swap_apply_left _ _
  have hcomp1 : (eqv ∘ ![f i, f k]) = ![f j, f k] := by
    funext t; fin_cases t
    · exact hfi
    · exact hfk
  have hcomp2 : (eqv ∘ ![f k, f i]) = ![f k, f j] := by
    funext t; fin_cases t
    · exact hfk
    · exact hfi
  have hr1 : φ.Realize ![f j, f k] ↔ φ.Realize ![f i, f k] := by
    rw [← hcomp1]; exact FirstOrder.Language.StrongHomClass.realize_formula eqv φ
  have hr2 : φ.Realize ![f k, f j] ↔ φ.Realize ![f k, f i] := by
    rw [← hcomp2]; exact FirstOrder.Language.StrongHomClass.realize_formula eqv φ
  have hik := hreal i k
  have hjk := hreal j k
  simp only [hki.symm, hkj.symm, ne_eq, not_false_eq_true, true_and] at hik hjk
  tauto

end MonadicallyDependent

/-! ### 4. Unconditional Linear Neighborhood Complexity for Flip-Width and Merge-Width -/

section FlipAndMergeLinear

private lemma edist_le_one_of_adj {V : Type u} {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    H.edist u v ≤ 1 :=
  (SimpleGraph.edist_le (SimpleGraph.Walk.cons h .nil)).trans (by simp)

private lemma edist_le_two_of_adj_adj {V : Type u} {H : SimpleGraph V} {a v b : V}
    (h1 : H.Adj a v) (h2 : H.Adj v b) : H.edist a b ≤ 2 := by
  have h12 : H.edist a b ≤ H.edist a v + H.edist v b := SimpleGraph.edist_triangle
  have ha : H.edist a v ≤ 1 := edist_le_one_of_adj h1
  have hb : H.edist v b ≤ 1 := edist_le_one_of_adj h2
  calc H.edist a b ≤ H.edist a v + H.edist v b := h12
    _ ≤ 1 + 1 := add_le_add ha hb
    _ = 2 := by norm_num

private lemma eq_of_isolated_of_edist_le {V : Type u} {H : SimpleGraph V} {v u : V} {r : ℕ}
    (hiso : ∀ w : V, ¬ H.Adj v w) (hd : H.edist v u ≤ r) : u = v := by
  by_contra huv
  have htop : H.edist v u = ⊤ := by
    refine SimpleGraph.edist_eq_top_of_not_reachable fun hreach ↦ ?_
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact huv rfl
    | cons hadj _ => exact hiso _ hadj
  rw [htop] at hd
  exact not_le_of_gt (WithTop.coe_lt_top r) hd

/-- **Hideout lemma for radius-2 flip-width**: if `HasRadiusFlipWidthLe G 2 k` and `A : Finset V`
has `k < A.card`, then there exists a `k`-flip `F` for which strictly more than `k` vertices of `A`
have radius-2 ball in `(F.apply G) ∩ A` of cardinality at most `k`. -/
private lemma exists_flip_many_small_balls {V : Type u} (G : SimpleGraph V) {k : ℕ}
    (hfw : HasRadiusFlipWidthLe G 2 k) (A : Finset V) (hA : k < A.card) :
    ∃ F : GraphFlip V k,
      k < ({a ∈ (A : Set V) |
        ({a' ∈ (A : Set V) | (F.apply G).edist a a' ≤ 2}).ncard ≤ k}).ncard := by
  classical
  obtain ⟨hk, hwin⟩ := hfw
  by_contra hno
  push Not at hno
  have hnot_good : ∀ (v : V) (F : GraphFlip V k), CopWinsFlipGame G 2 k v F →
      ¬ (v ∈ A ∧ k < ({a' ∈ (A : Set V) | (F.apply G).edist v a' ≤ 2}).ncard) := by
    intro v F hcw
    induction hcw with
    | isolated v F hiso =>
      rintro ⟨_, hgt⟩
      have hsub : {a' ∈ (A : Set V) | (F.apply G).edist v a' ≤ 2} ⊆ {v} := by
        intro a' ha'
        rw [Set.mem_singleton_iff]
        exact eq_of_isolated_of_edist_le hiso ha'.2
      have hle : ({a' ∈ (A : Set V) | (F.apply G).edist v a' ≤ 2}).ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub).trans (by rw [Set.ncard_singleton])
      omega
    | move v F F' hstep ih =>
      rintro ⟨_, hgt⟩
      let B : Set V := {a' ∈ (A : Set V) | (F.apply G).edist v a' ≤ 2}
      let Bad' : Set V :=
        {a' ∈ (A : Set V) | ({a'' ∈ (A : Set V) | (F'.apply G).edist a' a'' ≤ 2}).ncard ≤ k}
      have hBad' : Bad'.ncard ≤ k := hno F'
      have hBfin : B.Finite := A.finite_toSet.subset fun _ h ↦ h.1
      have hBad'fin : Bad'.Finite := A.finite_toSet.subset fun _ h ↦ h.1
      have hnsub : ¬ (B ⊆ Bad') := fun hsub ↦ by
        have hle := Set.ncard_le_ncard hsub hBad'fin
        have hBgt : k < B.ncard := hgt
        omega
      obtain ⟨v', hv'B, hv'nBad⟩ := Set.not_subset.mp hnsub
      have hv'A : v' ∈ A := hv'B.1
      have hdist : (F.apply G).edist v v' ≤ (2 : ℕ) := hv'B.2
      have hgt' : k < ({a'' ∈ (A : Set V) | (F'.apply G).edist v' a'' ≤ 2}).ncard := by
        by_contra hle'
        exact hv'nBad ⟨hv'A, Nat.le_of_not_lt hle'⟩
      exact ih v' hdist ⟨hv'A, hgt'⟩
  let F0 : GraphFlip V k := GraphFlip.trivial V hk
  let Bad0 : Set V :=
    {a ∈ (A : Set V) | ({a' ∈ (A : Set V) | (F0.apply G).edist a a' ≤ 2}).ncard ≤ k}
  have hBad0 : Bad0.ncard ≤ k := hno F0
  have hBad0fin : Bad0.Finite := A.finite_toSet.subset fun _ h ↦ h.1
  have hnsub0 : ¬ ((A : Set V) ⊆ Bad0) := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub hBad0fin
    rw [Set.ncard_coe_finset] at hle
    omega
  obtain ⟨v0, hv0A, hv0nBad⟩ := Set.not_subset.mp hnsub0
  have hgt0 : k < ({a' ∈ (A : Set V) | (F0.apply G).edist v0 a' ≤ 2}).ncard := by
    by_contra hle0
    exact hv0nBad ⟨hv0A, Nat.le_of_not_lt hle0⟩
  exact hnot_good v0 F0 (hwin v0) ⟨hv0A, hgt0⟩

private lemma card_image_adj_of_ball_le {V : Type u} (G : SimpleGraph V) {k : ℕ}
    (F : GraphFlip V k) (A U : Finset V) (hdisj : Disjoint U A) {a0 : V} (ha0 : a0 ∈ A)
    (hball : ({a' ∈ (A : Set V) | (F.apply G).edist a0 a' ≤ 2}).ncard ≤ k) :
    ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) ''
      {v ∈ (U : Set V) | (F.apply G).Adj v a0}).ncard ≤ k * 2 ^ (k - 1) := by
  classical
  let B : Finset V := A.filter fun a' ↦ (F.apply G).edist a0 a' ≤ 2
  have hBset : (B : Set V) = {a' ∈ (A : Set V) | (F.apply G).edist a0 a' ≤ 2} := by
    ext a'; simp [B]
  have hBcard : B.card ≤ k := by
    rw [← Set.ncard_coe_finset, hBset]; exact hball
  have ha0B : a0 ∈ B := Finset.mem_filter.mpr ⟨ha0, by simp⟩
  let B0 : Finset V := B.erase a0
  have hB0_card : B0.card ≤ k - 1 := by
    have h1 : B0.card = B.card - 1 := Finset.card_erase_of_mem ha0B
    omega
  let recon : Fin k × Finset V → Set V := fun pT ↦
    {a' ∈ (A : Set V) | (a' = a0 ∨ a' ∈ pT.2) ↔ ¬ F.flip pT.1 (F.part a')}
  let dom : Finset (Fin k × Finset V) := Finset.univ ×ˢ B0.powerset
  have hsub : ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) ''
      {v ∈ (U : Set V) | (F.apply G).Adj v a0}) ⊆ (dom.image recon : Set (Set V)) := by
    rintro S ⟨v, ⟨hvU, hvAdj⟩, rfl⟩
    let T : Finset V := (A.filter ((F.apply G).Adj v)).erase a0
    have hTsub : T ⊆ B0 := by
      intro a' ha'
      obtain ⟨hne, ha'f⟩ := Finset.mem_erase.mp ha'
      obtain ⟨ha'A, hva'⟩ := Finset.mem_filter.mp ha'f
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨ha'A,
        edist_le_two_of_adj_adj hvAdj.symm hva'⟩⟩
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨(F.part v, T),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr hTsub⟩, ?_⟩
    ext a'
    simp only [recon, Set.mem_ofPred_eq]
    refine and_congr_right fun ha'A ↦ ?_
    have hva'_ne : v ≠ a' := fun h ↦ Finset.disjoint_left.mp hdisj hvU (h ▸ ha'A)
    have hflip : (F.apply G).Adj v a' ↔ (G.Adj v a' ↔ ¬ F.flip (F.part v) (F.part a')) := by
      simp only [GraphFlip.apply, hva'_ne, ne_eq, not_false_eq_true, true_and]
    have hTiff : (a' = a0 ∨ a' ∈ T) ↔ (F.apply G).Adj v a' := by
      constructor
      · rintro (rfl | ha'T)
        · exact hvAdj
        · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha'T)).2
      · intro hva'
        by_cases hEq : a' = a0
        · exact Or.inl hEq
        · exact Or.inr (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨ha'A, hva'⟩⟩)
    rw [hTiff]
    tauto
  calc ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) ''
        {v ∈ (U : Set V) | (F.apply G).Adj v a0}).ncard
      ≤ (dom.image recon : Set (Set V)).ncard := Set.ncard_le_ncard hsub
    _ = (dom.image recon).card := Set.ncard_coe_finset _
    _ ≤ dom.card := Finset.card_image_le
    _ = k * 2 ^ B0.card := by simp [dom]
    _ ≤ k * 2 ^ (k - 1) := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by norm_num) hB0_card)

private lemma card_disjoint_traces_le_of_hasRadiusFlipWidthLe {V : Type u} (G : SimpleGraph V)
    {k : ℕ} (hfw : HasRadiusFlipWidthLe G 2 k) :
    ∀ (m : ℕ) (A U : Finset V), A.card = m → 1 ≤ m → Disjoint U A →
      ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) '' (U : Set V)).ncard ≤ (k * 2 ^ k) * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    intro A U hAm hm1 hdisj
    have hk1 : 1 ≤ k := hfw.1
    by_cases hmk : m ≤ k
    · have hsub : ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) '' (U : Set V)) ⊆
          (A.powerset.image (fun S : Finset V ↦ (S : Set V)) : Set (Set V)) := by
        rintro _ ⟨v, _, rfl⟩
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨A.filter (G.Adj v),
          Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
        ext a'; simp
      have h1 : ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) '' (U : Set V)).ncard ≤ 2 ^ m := by
        calc ((fun v : V ↦ {a' ∈ (A : Set V) | G.Adj v a'}) '' (U : Set V)).ncard
            ≤ (A.powerset.image (fun S : Finset V ↦ (S : Set V)) : Set (Set V)).ncard :=
              Set.ncard_le_ncard hsub
          _ = (A.powerset.image (fun S : Finset V ↦ (S : Set V))).card := Set.ncard_coe_finset _
          _ ≤ A.powerset.card := Finset.card_image_le
          _ = 2 ^ m := by rw [Finset.card_powerset, hAm]
      have h2 : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
      have h3 : 2 ^ k ≤ (k * 2 ^ k) * m := by
        calc 2 ^ k = (1 * 2 ^ k) * 1 := by ring
          _ ≤ (k * 2 ^ k) * m := Nat.mul_le_mul (Nat.mul_le_mul_right _ hk1) hm1
      exact h1.trans (h2.trans h3)
    · have hAgt : k < A.card := by omega
      obtain ⟨F, hBad⟩ := exists_flip_many_small_balls G hfw A hAgt
      let Bad : Finset V :=
        A.filter fun a ↦ ({a' ∈ (A : Set V) | (F.apply G).edist a a' ≤ 2}).ncard ≤ k
      have hBad_set : (Bad : Set V) =
          {a ∈ (A : Set V) | ({a' ∈ (A : Set V) | (F.apply G).edist a a' ≤ 2}).ncard ≤ k} := by
        ext a; simp [Bad]
      have hBad_gt : Fintype.card (Fin k) < Fintype.card Bad := by
        rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_coe_finset, hBad_set]
        exact hBad
      obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, hne_sub, hpart⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun x : Bad ↦ F.part x.1) hBad_gt
      have hne : a1 ≠ a2 := fun h ↦ hne_sub (Subtype.ext h)
      have ha1A : a1 ∈ A := (Finset.mem_filter.mp ha1).1
      have ha2A : a2 ∈ A := (Finset.mem_filter.mp ha2).1
      have hball1 : ({a' ∈ (A : Set V) | (F.apply G).edist a1 a' ≤ 2}).ncard ≤ k :=
        (Finset.mem_filter.mp ha1).2
      have hball2 : ({a' ∈ (A : Set V) | (F.apply G).edist a2 a' ≤ 2}).ncard ≤ k :=
        (Finset.mem_filter.mp ha2).2
      let A' : Finset V := A.erase a2
      have hA'card : A'.card = m - 1 := by rw [Finset.card_erase_of_mem ha2A, hAm]
      have ha1A' : a1 ∈ A' := Finset.mem_erase.mpr ⟨hne, ha1A⟩
      have hdisj' : Disjoint U A' := hdisj.mono_right (Finset.erase_subset _ _)
      let fA : V → Set V := fun v ↦ {a' ∈ (A : Set V) | G.Adj v a'}
      let fA' : V → Set V := fun v ↦ {a' ∈ (A' : Set V) | G.Adj v a'}
      let Usame : Set V := {v ∈ (U : Set V) | G.Adj v a1 ↔ G.Adj v a2}
      let Udiff : Set V := {v ∈ (U : Set V) | ¬ (G.Adj v a1 ↔ G.Adj v a2)}
      have hUcov : (U : Set V) ⊆ Usame ∪ Udiff := by
        intro v hv
        by_cases h : G.Adj v a1 ↔ G.Adj v a2
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, h⟩
      have hsplit : (fA '' (U : Set V)).ncard ≤ (fA '' Usame).ncard + (fA '' Udiff).ncard := by
        have hfinS : (fA '' Usame).Finite :=
          (U.finite_toSet.subset (t := Usame) fun _ h ↦ h.1).image fA
        have hfinD : (fA '' Udiff).Finite :=
          (U.finite_toSet.subset (t := Udiff) fun _ h ↦ h.1).image fA
        calc (fA '' (U : Set V)).ncard
            ≤ (fA '' (Usame ∪ Udiff)).ncard :=
              Set.ncard_le_ncard (Set.image_mono hUcov)
                (by rw [Set.image_union]; exact hfinS.union hfinD)
          _ = (fA '' Usame ∪ fA '' Udiff).ncard := by rw [Set.image_union]
          _ ≤ (fA '' Usame).ncard + (fA '' Udiff).ncard := Set.ncard_union_le _ _
      have hsame_le : (fA '' Usame).ncard ≤ (fA' '' (U : Set V)).ncard := by
        let liftS : Set V → Set V := fun S ↦ if a1 ∈ S then insert a2 S else S
        have hsub : fA '' Usame ⊆ liftS '' (fA' '' (U : Set V)) := by
          rintro _ ⟨v, ⟨hvU, hiff⟩, rfl⟩
          refine ⟨fA' v, ⟨v, hvU, rfl⟩, ?_⟩
          ext x
          dsimp only [liftS, fA, fA']
          split_ifs with h1
          · have hv1 : G.Adj v a1 := h1.2
            by_cases hx2 : x = a2
            · rw [hx2]; simp [ha2A, hiff.mp hv1]
            · simp [A', hx2]
          · have hv1 : ¬ G.Adj v a1 := fun h ↦ h1 ⟨ha1A', h⟩
            by_cases hx2 : x = a2
            · rw [hx2]
              have ha2n : a2 ∉ A' := by simp [A']
              simp [ha2n, ha2A, mt hiff.mpr hv1]
            · simp [A', hx2]
        have hfin : (fA' '' (U : Set V)).Finite := U.finite_toSet.image fA'
        exact (Set.ncard_le_ncard hsub (hfin.image liftS)).trans (Set.ncard_image_le hfin)
      have hIH := ih (m - 1) (by omega) A' U hA'card (by omega) hdisj'
      let D1 : Set V := {v ∈ (U : Set V) | (F.apply G).Adj v a1}
      let D2 : Set V := {v ∈ (U : Set V) | (F.apply G).Adj v a2}
      have hUdiff_sub : Udiff ⊆ D1 ∪ D2 := by
        intro v ⟨hvU, hneq⟩
        have hne1 : v ≠ a1 := fun h ↦ Finset.disjoint_left.mp hdisj hvU (h ▸ ha1A)
        have hne2 : v ≠ a2 := fun h ↦ Finset.disjoint_left.mp hdisj hvU (h ▸ ha2A)
        have hf1 : (F.apply G).Adj v a1 ↔ (G.Adj v a1 ↔ ¬ F.flip (F.part v) (F.part a1)) := by
          simp only [GraphFlip.apply, hne1, ne_eq, not_false_eq_true, true_and]
        have hf2 : (F.apply G).Adj v a2 ↔ (G.Adj v a2 ↔ ¬ F.flip (F.part v) (F.part a1)) := by
          simp only [GraphFlip.apply, hne2, ne_eq, not_false_eq_true, true_and, ← hpart]
        have hor : (F.apply G).Adj v a1 ∨ (F.apply G).Adj v a2 := by tauto
        exact hor.imp (fun h1 ↦ ⟨hvU, h1⟩) (fun h2 ↦ ⟨hvU, h2⟩)
      have hdiff_le : (fA '' Udiff).ncard ≤ k * 2 ^ k := by
        have h1 := card_image_adj_of_ball_le G F A U hdisj ha1A hball1
        have h2 := card_image_adj_of_ball_le G F A U hdisj ha2A hball2
        have hpow : k * 2 ^ (k - 1) + k * 2 ^ (k - 1) = k * 2 ^ k := by
          have hkpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
            have : 2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
            rw [this, pow_succ]; omega
          rw [← Nat.mul_add, hkpow]
        have hfin1 : (fA '' D1).Finite :=
          (U.finite_toSet.subset (t := D1) fun _ h ↦ h.1).image fA
        have hfin2 : (fA '' D2).Finite :=
          (U.finite_toSet.subset (t := D2) fun _ h ↦ h.1).image fA
        calc (fA '' Udiff).ncard
            ≤ (fA '' (D1 ∪ D2)).ncard :=
              Set.ncard_le_ncard (Set.image_mono hUdiff_sub)
                (by rw [Set.image_union]; exact hfin1.union hfin2)
          _ = (fA '' D1 ∪ fA '' D2).ncard := by rw [Set.image_union]
          _ ≤ (fA '' D1).ncard + (fA '' D2).ncard := Set.ncard_union_le _ _
          _ ≤ k * 2 ^ (k - 1) + k * 2 ^ (k - 1) := Nat.add_le_add h1 h2
          _ = k * 2 ^ k := hpow
      have hstep : (k * 2 ^ k) * (m - 1) + k * 2 ^ k = (k * 2 ^ k) * m := by
        have hmEq : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hmEq, Nat.mul_add, mul_one]
      exact hsplit.trans ((Nat.add_le_add (hsame_le.trans hIH) hdiff_le).trans_eq hstep)

/-- **Unconditional linear neighborhood complexity for bounded radius-2 flip-width**
(Bonamy–Geniet, `arXiv:2504.08266`, Theorem 1.6 with constant `k * 2^k + 1`):
every finite simple graph `G` with radius-2 flip-width at most `k` satisfies
`η_G(m) ≤ (k * 2^k + 1) * m`. -/
theorem hasLinearNeighborhoodComplexity_of_hasRadiusFlipWidthLe {V : Type u} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hfw : HasRadiusFlipWidthLe G 2 k) :
    HasLinearNeighborhoodComplexity G ((k * 2 ^ k + 1 : ℕ) : ℝ) := by
  classical
  rw [hasLinearNeighborhoodComplexity_iff]
  intro m hm _
  have hnat : openNeighborhoodComplexity G m ≤ (k * 2 ^ k + 1) * m := by
    rw [openNeighborhoodComplexity_le_iff]
    intro A hAm
    rw [openNeighborhoodComplexityOn_eq_card_trace]
    let fA : V → Set V := fun v ↦ {a' ∈ (A : Set V) | G.Adj v a'}
    let toSet : Finset V → Set V := fun S ↦ (S : Set V)
    have hcard_eq : (openNeighborhoodTrace G A).card =
        (toSet '' (openNeighborhoodTrace G A : Set (Finset V))).ncard := by
      rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    have hsub : toSet '' (openNeighborhoodTrace G A : Set (Finset V)) ⊆
        fA '' ((Finset.univ \ A : Finset V) : Set V) ∪ fA '' (A : Set V) := by
      rintro _ ⟨S, hS, rfl⟩
      rw [Finset.mem_coe] at hS
      obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G A S).mp hS
      have hSeq : (S : Set V) = fA v := by
        ext u; exact hv u
      rw [show toSet S = fA v from hSeq]
      by_cases hvA : v ∈ A
      · exact Or.inr ⟨v, hvA, rfl⟩
      · exact Or.inl ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩), rfl⟩
    have hdisj : Disjoint (Finset.univ \ A) A := Finset.sdiff_disjoint
    have h1 := card_disjoint_traces_le_of_hasRadiusFlipWidthLe G hfw m A (Finset.univ \ A)
      hAm hm hdisj
    have h2 : (fA '' (A : Set V)).ncard ≤ m := by
      calc (fA '' (A : Set V)).ncard ≤ (A : Set V).ncard := Set.ncard_image_le
        _ = m := by rw [Set.ncard_coe_finset, hAm]
    have hfin1 : (fA '' ((Finset.univ \ A : Finset V) : Set V)).Finite :=
      (Finset.univ \ A).finite_toSet.image fA
    have hfin2 : (fA '' (A : Set V)).Finite := A.finite_toSet.image fA
    calc (openNeighborhoodTrace G A).card
        = (toSet '' (openNeighborhoodTrace G A : Set (Finset V))).ncard := hcard_eq
      _ ≤ (fA '' ((Finset.univ \ A : Finset V) : Set V) ∪ fA '' (A : Set V)).ncard :=
          Set.ncard_le_ncard hsub (hfin1.union hfin2)
      _ ≤ (fA '' ((Finset.univ \ A : Finset V) : Set V)).ncard + (fA '' (A : Set V)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (k * 2 ^ k) * m + m := Nat.add_le_add h1 h2
      _ = (k * 2 ^ k + 1) * m := by ring
  exact_mod_cast hnat

private lemma walk_edist_le_of_edge_in_resolved {V : Type u} {R_prev R_next F_G : SimpleGraph V}
    (hRle : R_prev ≤ R_next) {v_next : V} {r : ℕ}
    (hkill : ∀ x y : V, R_next.edist v_next x ≤ (2 * r : ℕ) → F_G.Adj x y → R_prev.Adj x y) :
    ∀ {u z : V} (p : F_G.Walk u z) (d : ℕ),
      R_next.edist v_next u ≤ d → d + p.length ≤ 2 * r → R_prev.edist u z ≤ p.length := by
  intro u z p
  induction p with
  | nil =>
    intro _ _ _
    simp
  | @cons u w z hadj q ih =>
    intro d hd hlen
    have hu_in : R_next.edist v_next u ≤ (2 * r : ℕ) :=
      hd.trans (by exact_mod_cast (by omega : d ≤ 2 * r))
    have hRuw : R_prev.Adj u w := hkill u w hu_in hadj
    have hNext_uw : R_next.Adj u w := hRle hRuw
    have hdw : R_next.edist v_next w ≤ ((d + 1 : ℕ) : ENat) := by
      have h1 : R_next.edist v_next w ≤ R_next.edist v_next u + R_next.edist u w :=
        SimpleGraph.edist_triangle
      have h2 : R_next.edist u w ≤ 1 := edist_le_one_of_adj hNext_uw
      calc R_next.edist v_next w ≤ R_next.edist v_next u + R_next.edist u w := h1
        _ ≤ (d : ENat) + 1 := add_le_add hd h2
        _ = ((d + 1 : ℕ) : ENat) := by push_cast; rfl
    have hq_len : (d + 1) + q.length ≤ 2 * r := by
      simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    have hqz := ih (d + 1) hdw hq_len
    have huw1 : R_prev.edist u w ≤ 1 := edist_le_one_of_adj hRuw
    calc R_prev.edist u z ≤ R_prev.edist u w + R_prev.edist w z := SimpleGraph.edist_triangle
      _ ≤ 1 + (q.length : ENat) := add_le_add huw1 hqz
      _ = ((q.length + 1 : ℕ) : ENat) := by push_cast; rw [add_comm]

/-- **Unconditional bounded merge-width implies bounded flip-width** (Dreier–Toruńczyk 2025):
for any `r ≥ 1`, radius-`2r` merge-width at most `w` implies radius-`r` flip-width at most
`w + 2 ^ w`. -/
theorem hasRadiusFlipWidthLe_of_hasRadiusMergeWidthLe {V : Type u} [Finite V]
    (G : SimpleGraph V) {r w : ℕ} (hr : 1 ≤ r) (hmw : HasRadiusMergeWidthLe G (2 * r) w) :
    HasRadiusFlipWidthLe G r (w + 2 ^ w) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hw1, seq, hwidth⟩ := hmw
  have h2w_pos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hk : 1 ≤ w + 2 ^ w := by omega
  have hstepFlip : ∀ (i : Fin seq.steps) (v_next : V),
      ∃ F : GraphFlip V (w + 2 ^ w),
        ∀ x y : V, (seq.resolved i.succ).edist v_next x ≤ (2 * r : ℕ) →
          (F.apply G).Adj x y → (seq.resolved i.castSucc).Adj x y := by
    intro i v_next
    let s : Setoid V := seq.part i.castSucc
    let Rprev : SimpleGraph V := seq.resolved i.castSucc
    let Rnext : SimpleGraph V := seq.resolved i.succ
    let B : Finset (Quotient s) :=
      (Finset.univ.filter fun u : V ↦ Rnext.edist v_next u ≤ (2 * r : ℕ)).image (Quotient.mk s)
    have hBset : (B : Set (Quotient s)) =
        (Quotient.mk s) '' {u : V | Rnext.edist v_next u ≤ (2 * r : ℕ)} := by
      ext q; simp [B]
    have hBcard : B.card ≤ w := by
      rw [← Set.ncard_coe_finset, hBset]
      exact hwidth i v_next
    let e : B ≃ Fin B.card := B.equivFin
    let encMask : (Fin w → Bool) ≃ Fin (2 ^ w) :=
      (Fintype.equivFin (Fin w → Bool)).trans (finCongr (by simp))
    let vec : V → (Fin w → Bool) := fun u a ↦
      if ha : a.1 < B.card then
        decide (∃ x : V, Quotient.mk s x = (e.symm ⟨a.1, ha⟩).1 ∧ ¬ Rprev.Adj x u ∧ G.Adj x u)
      else false
    let F : GraphFlip V (w + 2 ^ w) :=
      { part := fun u ↦
          if hu : Quotient.mk s u ∈ B then
            ⟨(e ⟨Quotient.mk s u, hu⟩).1, by
              have hlt := (e ⟨Quotient.mk s u, hu⟩).2; omega⟩
          else
            ⟨w + (encMask (vec u)).1, by have := (encMask (vec u)).2; omega⟩
        flip := fun p q ↦
          if hp : p.1 < B.card then
            if hq : q.1 < B.card then
              ∃ x y : V, Quotient.mk s x = (e.symm ⟨p.1, hp⟩).1 ∧
                Quotient.mk s y = (e.symm ⟨q.1, hq⟩).1 ∧
                x ≠ y ∧ ¬ Rprev.Adj x y ∧ G.Adj x y
            else if hqw : w ≤ q.1 then
              (encMask.symm ⟨q.1 - w, by omega⟩) ⟨p.1, by omega⟩ = true
            else False
          else if hq : q.1 < B.card then
            if hpw : w ≤ p.1 then
              (encMask.symm ⟨p.1 - w, by omega⟩) ⟨q.1, by omega⟩ = true
            else False
          else False
        flip_symm := by
          intro p q hpq
          by_cases hp : p.1 < B.card <;> by_cases hq : q.1 < B.card
          · simp only [hp, hq, ↓reduceDIte] at hpq ⊢
            obtain ⟨x, y, hx, hy, hne, hnr, hadj⟩ := hpq
            exact ⟨y, x, hy, hx, hne.symm, fun h ↦ hnr h.symm, hadj.symm⟩
          · simp only [hp, hq, ↓reduceDIte] at hpq ⊢
            exact hpq
          · simp only [hp, hq, ↓reduceDIte] at hpq ⊢
            exact hpq
          · simp only [hp, hq, ↓reduceDIte] at hpq ⊢ }
    refine ⟨F, fun x y hxdist hadj ↦ ?_⟩
    by_contra hnotR
    have hxB : Quotient.mk s x ∈ B :=
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxdist⟩, rfl⟩
    have hxy : x ≠ y := hadj.1
    have hiff : G.Adj x y ↔ ¬ F.flip (F.part x) (F.part y) := hadj.2
    have hpx_val : (F.part x).1 = (e ⟨Quotient.mk s x, hxB⟩).1 := by simp [F, hxB]
    have hpx_lt : (F.part x).1 < B.card := by rw [hpx_val]; exact (e ⟨Quotient.mk s x, hxB⟩).2
    have hex : (e.symm ⟨(F.part x).1, hpx_lt⟩).1 = Quotient.mk s x := by
      have hfin : (⟨(F.part x).1, hpx_lt⟩ : Fin B.card) = e ⟨Quotient.mk s x, hxB⟩ :=
        Fin.ext hpx_val
      rw [hfin, e.symm_apply_apply]
    have hflip_iff : F.flip (F.part x) (F.part y) ↔ G.Adj x y := by
      by_cases hyB : Quotient.mk s y ∈ B
      · have hpy_val : (F.part y).1 = (e ⟨Quotient.mk s y, hyB⟩).1 := by simp [F, hyB]
        have hpy_lt : (F.part y).1 < B.card := by rw [hpy_val]; exact (e ⟨Quotient.mk s y, hyB⟩).2
        have hey : (e.symm ⟨(F.part y).1, hpy_lt⟩).1 = Quotient.mk s y := by
          have hfin : (⟨(F.part y).1, hpy_lt⟩ : Fin B.card) = e ⟨Quotient.mk s y, hyB⟩ :=
            Fin.ext hpy_val
          rw [hfin, e.symm_apply_apply]
        have hfl : F.flip (F.part x) (F.part y) ↔
            ∃ x' y' : V, Quotient.mk s x' = (e.symm ⟨(F.part x).1, hpx_lt⟩).1 ∧
              Quotient.mk s y' = (e.symm ⟨(F.part y).1, hpy_lt⟩).1 ∧
              x' ≠ y' ∧ ¬ Rprev.Adj x' y' ∧ G.Adj x' y' := by
          simp only [F, hpx_lt, hpy_lt, ↓reduceDIte]
        rw [hfl, hex, hey]
        constructor
        · rintro ⟨x', y', hx', hy', hne', hnr', hadj'⟩
          exact (seq.unresolved_homogeneous i.castSucc x x' y y'
            (Quotient.exact hx'.symm) (Quotient.exact hy'.symm) hxy hne' hnotR hnr').mpr hadj'
        · intro hGxy
          exact ⟨x, y, rfl, rfl, hxy, hnotR, hGxy⟩
      · have hpy_val : (F.part y).1 = w + (encMask (vec y)).1 := by simp [F, hyB]
        have hpy_nlt : ¬ (F.part y).1 < B.card := by omega
        have hpy_ge : w ≤ (F.part y).1 := by omega
        have hfl : F.flip (F.part x) (F.part y) ↔
            (encMask.symm ⟨(F.part y).1 - w, by omega⟩) ⟨(F.part x).1, by omega⟩ = true := by
          simp only [F, hpx_lt, hpy_nlt, hpy_ge, ↓reduceDIte]
        have hsub_eq : (⟨(F.part y).1 - w, by omega⟩ : Fin (2 ^ w)) = encMask (vec y) :=
          Fin.ext (by simp [hpy_val])
        rw [hfl, hsub_eq, encMask.symm_apply_apply]
        simp only [vec, hpx_lt, ↓reduceDIte, decide_eq_true_eq, hex]
        constructor
        · rintro ⟨x', hx', hnr', hadj'⟩
          have hne' : x' ≠ y := fun h ↦ hyB (h ▸ hx' ▸ hxB)
          exact (seq.unresolved_homogeneous i.castSucc x x' y y
            (Quotient.exact hx'.symm) (s.refl y) hxy hne' hnotR hnr').mpr hadj'
        · intro hGxy
          exact ⟨x, rfl, hnotR, hGxy⟩
    exact iff_not_self (hiff.trans (not_congr hflip_iff))
  have hstage : ∀ (t : ℕ) (ht : t ≤ seq.steps) (v : V) (F : GraphFlip V (w + 2 ^ w)),
      (∀ u : V, (F.apply G).edist v u ≤ r →
        (seq.resolved ⟨t, Nat.lt_succ_of_le ht⟩).edist v u ≤ r) →
      CopWinsFlipGame G r (w + 2 ^ w) v F := by
    intro t
    induction t with
    | zero =>
      intro ht v F hdom
      refine CopWinsFlipGame.isolated v F fun u hadj ↦ ?_
      have hd : (F.apply G).edist v u ≤ r :=
        (edist_le_one_of_adj hadj).trans (by exact_mod_cast hr)
      have h0 : (seq.resolved 0).edist v u ≤ r := hdom u hd
      rw [seq.resolved_zero] at h0
      have huv : u = v := eq_of_isolated_of_edist_le (fun _ h ↦ h) h0
      exact hadj.ne huv.symm
    | succ t ih =>
      intro ht v F hdom
      let i : Fin seq.steps := ⟨t, ht⟩
      obtain ⟨F', hkill⟩ := hstepFlip i v
      refine CopWinsFlipGame.move v F F' fun v' hv' ↦ ih (Nat.le_of_lt ht) v' F' fun u hu ↦ ?_
      have hv'R : (seq.resolved i.succ).edist v v' ≤ (r : ℕ) := hdom v' hv'
      have hne_top : (F'.apply G).edist v' u ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top) hu
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      have hplen : p.length ≤ r := by
        have hle_enat : (p.length : ENat) ≤ (r : ENat) := hp.symm ▸ hu
        exact_mod_cast hle_enat
      have hRle : seq.resolved i.castSucc ≤ seq.resolved i.succ :=
        fun a b h ↦ seq.resolved_mono i a b h
      have hres := walk_edist_le_of_edge_in_resolved hRle hkill p r hv'R (by omega)
      exact hres.trans (by exact_mod_cast hplen)
  let bLast : Prop :=
    ∃ x y : V, x ≠ y ∧ ¬ (seq.resolved (Fin.last seq.steps)).Adj x y ∧ G.Adj x y
  let Flast : GraphFlip V (w + 2 ^ w) :=
    { part := fun _ ↦ ⟨0, hk⟩
      flip := fun _ _ ↦ bLast
      flip_symm := fun _ _ h ↦ h }
  have hFlast_le : Flast.apply G ≤ seq.resolved (Fin.last seq.steps) := by
    intro x y hadj
    by_contra hnotR
    have hiff : G.Adj x y ↔ ¬ bLast := hadj.2
    have hb_iff : bLast ↔ G.Adj x y := by
      constructor
      · rintro ⟨x', y', hne', hnr', hadj'⟩
        exact (seq.unresolved_homogeneous (Fin.last seq.steps) x x' y y'
          (seq.part_last x x') (seq.part_last y y') hadj.1 hne' hnotR hnr').mpr hadj'
      · intro hGxy
        exact ⟨x, y, hadj.1, hnotR, hGxy⟩
    exact iff_not_self (hiff.trans (not_congr hb_iff))
  refine ⟨hk, fun v ↦ CopWinsFlipGame.move v _ Flast fun v' _ ↦
    hstage seq.steps le_rfl v' Flast fun u hu ↦ ?_⟩
  exact (SimpleGraph.edist_anti hFlast_le).trans hu

/-- **Unconditional bounded merge-width implies bounded flip-width** (`main.tex:239`). -/
theorem hasBoundedFlipWidth_of_hasBoundedMergeWidth {𝒞 : GraphClass.{u}}
    (hmw : HasBoundedMergeWidth 𝒞) : HasBoundedFlipWidth 𝒞 := by
  intro r hr
  obtain ⟨w, hw⟩ := hmw (2 * r) (by omega)
  exact ⟨w + 2 ^ w, fun G hG ↦ hasRadiusFlipWidthLe_of_hasRadiusMergeWidthLe G hr (hw G hG)⟩

end FlipAndMergeLinear

/-! ### 5. Monadic-Dependence Conjecture and Corollary `cor:width` -/

section CorollaryWidth

/-- Almost-linear neighborhood complexity conjecture for monadically dependent graph classes
(unrefereed announcement `[monDep26]` in `main.tex:243`, subsequently posted as `arXiv:2607.10941`):
every monadically dependent graph class has neighborhood complexity `η_G(m) ≤ c(ε) * m^(1 + ε)`
for every `ε > 0`. -/
def MonadicallyDependentAlmostLinearConjecture : Prop :=
  ∀ 𝒞 : GraphClass.{u}, IsMonadicallyDependent 𝒞 →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      𝒞 G → HasPolyNeighborhoodComplexity G c (1 + ε)

/-- Characterization of `MonadicallyDependentAlmostLinearConjecture`. -/
theorem monadicallyDependentAlmostLinearConjecture_iff :
    MonadicallyDependentAlmostLinearConjecture.{u} ↔
      ∀ 𝒞 : GraphClass.{u}, IsMonadicallyDependent 𝒞 →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
          𝒞 G → HasPolyNeighborhoodComplexity G c (1 + ε) :=
  Iff.rfl

/-- **Corollary `cor:width` (bounded twin-width, unconditional)**:
for any graph class `𝒞` of bounded twin-width, every `n`-vertex graph (`n ≥ 2`) in `𝒞` admits a
biclique decomposition of size `O(n log² n)`. -/
theorem cor_width_twinWidth {𝒞 : GraphClass.{u}} {d : ℕ}
    (h𝒞 : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G → G.HasBoundedTwinWidth d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → 𝒞 G →
      ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := exists_bicliqueDecomp_of_hasBoundedTwinWidth.{u} d
  exact ⟨C, hCpos, fun G hn hG ↦ hC G hn (h𝒞 G hG)⟩

/-- **Corollary `cor:width` / Section 3.3 (bounded rank-width, unconditional)**:
for any graph class `𝒞` of bounded rank-width, every `n`-vertex graph (`n ≥ 2`) in `𝒞` admits a
biclique decomposition of size `O(n log² n)`. -/
theorem cor_width_rankWidth {𝒞 : GraphClass.{u}} {k : ℕ}
    (h𝒞 : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G → G.HasRankwidthLe k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → 𝒞 G →
      ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := exists_bicliqueDecomp_of_hasRankwidthLe.{u} k
  exact ⟨C, hCpos, fun G hn hG ↦ hC G hn (h𝒞 G hG)⟩

/-- **Corollary `cor:width` (bounded flip-width, unconditional)**:
for any graph class `𝒞` of bounded flip-width, every `n`-vertex graph (`n ≥ 2`) in `𝒞` admits a
biclique decomposition of size `O(n log² n)`. -/
theorem cor_width_flipWidth {𝒞 : GraphClass.{u}} (hfw : HasBoundedFlipWidth 𝒞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → 𝒞 G →
      ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  obtain ⟨k, hk⟩ := hfw 2 (by omega)
  have hcpos : (0 : ℝ) < ((k * 2 ^ k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨C, hCpos, hC⟩ := exists_bicliqueDecomp_of_linearNeighborhoodComplexity.{u} hcpos
  refine ⟨C, hCpos, fun G hn hG ↦ ?_⟩
  obtain ⟨ℬ, hB, _, hsz⟩ := hC G hn
    (hasLinearNeighborhoodComplexity_of_hasRadiusFlipWidthLe G (hk G hG))
  exact ⟨ℬ, hB, hsz⟩

/-- **Corollary `cor:width` (bounded merge-width, unconditional)**:
for any graph class `𝒞` of bounded merge-width, every `n`-vertex graph (`n ≥ 2`) in `𝒞` admits a
biclique decomposition of size `O(n log² n)`. -/
theorem cor_width_mergeWidth {𝒞 : GraphClass.{u}} (hmw : HasBoundedMergeWidth 𝒞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → 𝒞 G →
      ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 :=
  cor_width_flipWidth (hasBoundedFlipWidth_of_hasBoundedMergeWidth hmw)

/-- **Corollary `cor:width` (monadically dependent classes, conditional on `[monDep26]`)**:
for any monadically dependent graph class `𝒞` and every `ε > 0`, there exists `C > 0` such that
every `n`-vertex graph (`n ≥ 2`) in `𝒞` admits a biclique decomposition of size at most
`C * n ^ (1 + ε)` (i.e., `n ^ (1 + o(1))`). -/
theorem cor_width_monadicallyDependent
    (hMonDep : MonadicallyDependentAlmostLinearConjecture.{u})
    {𝒞 : GraphClass.{u}} (hmd : IsMonadicallyDependent 𝒞) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        2 ≤ Fintype.card V → 𝒞 G →
        ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
          (bicliqueCoverSize ℬ : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + ε) := by
  intro ε hε
  -- Apply `[monDep26]` at `δ := ε / 2`, where `2 - 1 / (1 + δ) = 1 + δ / (1 + δ) < 1 + ε / 2`,
  -- leaving `ε / 2` room to absorb the `log n` factor.
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hcpos, hc⟩ := hMonDep 𝒞 hmd δ hδ
  have hd : 1 < 1 + δ := by linarith
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_bicliqueDecomp_of_polyNeighborhoodComplexity.{u} hcpos hd
  -- Absorb `log n ≤ (2 / ε) * n ^ (ε / 2)`.
  have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ (2 / ε) * x ^ (ε / 2) := fun x hx ↦ by
    have hxpos : 0 < x := by linarith
    have hpow_pos : 0 < x ^ (ε / 2) := Real.rpow_pos_of_pos hxpos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hxpos] at h1
    have h2 : (ε / 2) * Real.log x ≤ x ^ (ε / 2) := by linarith
    have hε2 : 0 < ε / 2 := by positivity
    calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp
      _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine ⟨C₀ * (2 / ε), by positivity, fun {V} _ _ G hn hG ↦ ?_⟩
  obtain ⟨ℬ, hB, _, hsz⟩ := hC₀ G hn (hc G hG)
  refine ⟨ℬ, hB, ?_⟩
  have hx1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  set x : ℝ := (Fintype.card V : ℝ)
  have hxpos : 0 < x := by linarith
  have hexp : 2 - 1 / (1 + δ) + ε / 2 ≤ 1 + ε := by
    have h1 : 1 / (1 + δ) ≥ 1 - δ := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith
    dsimp only [δ] at h1 ⊢
    linarith
  calc (bicliqueCoverSize ℬ : ℝ)
      ≤ C₀ * x ^ (2 - 1 / (1 + δ)) * Real.log x := hsz
    _ ≤ C₀ * x ^ (2 - 1 / (1 + δ)) * ((2 / ε) * x ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hlog_le x hx1) (by positivity)
    _ = C₀ * (2 / ε) * (x ^ (2 - 1 / (1 + δ)) * x ^ (ε / 2)) := by ring
    _ = C₀ * (2 / ε) * x ^ (2 - 1 / (1 + δ) + ε / 2) := by rw [← Real.rpow_add hxpos]
    _ ≤ C₀ * (2 / ε) * x ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp) (by positivity)

end CorollaryWidth

end

end Papers.arxiv_2606_09785
