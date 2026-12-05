module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.Defs

/-!
# Weak Superbubbles in Directed Graphs

Formalization of Section 4 (`\label{s:superbubbles}`, `main.tex:501-681`) and the corresponding
Appendix A proofs (`main.tex:750-794`) of `arXiv:2605.13074`:
Gärtner et al.'s original definition of weak superbubbles (`def:superbubble-original`), the less
redundant definition (`def:superbubble-complex`), their equivalence (`lemequivalencelessredundant`),
the simplified path-based definition (`def:superbubble`), acyclicity (`lem:acyclicity`), component
equivalence (`lem:superbubble-component`), and full definition equivalence
(`thm:superbubble-definition-equivalence`).

## Main definitions

* `Papers.«arxiv-2605.13074».reachAvoiding`, `Papers.«arxiv-2605.13074».reachesAvoiding`:
  the sets `U_{uv}` and `U_{vu}^+` of Gärtner et al. (2019).
* `Papers.«arxiv-2605.13074».IsWeakSuperbubbleOriginalWith`,
  `Papers.«arxiv-2605.13074».IsWeakSuperbubbleOriginal`: original weak superbubble definition
  (`def:superbubble-original`, `main.tex:508-521`).
* `Papers.«arxiv-2605.13074».IsWeakSuperbubbleComplexWith`,
  `Papers.«arxiv-2605.13074».IsWeakSuperbubbleComplex`: less redundant weak superbubble
  definition (`def:superbubble-complex`, `main.tex:526-539`).
* `Papers.«arxiv-2605.13074».weakSuperbubbleComponent`,
  `Papers.«arxiv-2605.13074».IsWeakSuperbubbleSimplifiedLiteral`,
  `Papers.«arxiv-2605.13074».IsWeakSuperbubbleSimplified`: simplified weak superbubble definition
  (`def:superbubble`, `main.tex:553-565`), both literally and with the reachability repair.

## Main results

* `Papers.«arxiv-2605.13074».isWeakSuperbubbleOriginal_iff_complex`
  (`lemequivalencelessredundant`, `main.tex:543-548`): equivalence of `def:superbubble-original`
  and `def:superbubble-complex`, with component equality `U = U'`.
* `Papers.«arxiv-2605.13074».isAcyclic_induced_deleteArc` (`lem:acyclicity`, `main.tex:571-575`):
  for a weak superbubble `(u, v)` with component `U`, `G[U] \ (v, u)` is acyclic.
* `Papers.«arxiv-2605.13074».induced_deleteArc_eq_weakSuperbubbleComponent`
  (`lem:superbubble-component`, `main.tex:582-587`): `G[U] \ (v, u) = B`.
* `Papers.«arxiv-2605.13074».isWeakSuperbubbleComplex_iff_simplified`
  (`thm:superbubble-definition-equivalence`, `main.tex:611-617`): equivalence of
  `def:superbubble-complex` and repaired `def:superbubble`, with `G[U] \ (v, u) = B`.
* `Papers.«arxiv-2605.13074».weakSuperbubble_exit_unique`,
  `Papers.«arxiv-2605.13074».weakSuperbubble_entrance_unique`: every vertex is the entrance (resp.
  exit) of at most one weak superbubble.
* `Papers.«arxiv-2605.13074».not_weakSuperbubble_equiv_literal`: connected 2-vertex digraph
  counterexample showing literal `def:superbubble` without reachability fails equivalence with
  `def:superbubble-complex`.
* `Papers.«arxiv-2605.13074».weakSuperbubble_diamond_with_backArc_witness`: non-degenerate
  4-vertex diamond weak superbubble with back-arc `(3, 0)`.
-/

public section

namespace Papers.arxiv_2605_13074

section Definitions

variable {V : Type*}

/-- `U_{uv}`: nodes reachable from `u` in `G` via a simple directed path not passing through `v`
prior to its endpoint (`main.tex:511,532,756`). -/
@[expose] def reachAvoiding (G : Digraph V) (u v : V) : Set V :=
  { x : V | ∃ p : List V, G.IsDipath u x p ∧ v ∉ p.dropLast }

/-- `U_{vu}^+`: nodes that reach `v` in `G` via a simple directed path not passing through `u`
after its starting vertex (`main.tex:511,533,756`). -/
@[expose] def reachesAvoiding (G : Digraph V) (u v : V) : Set V :=
  { x : V | ∃ p : List V, G.IsDipath x v p ∧ u ∉ p.tail }

/-- Conditions (a)–(e) of Gärtner et al.'s original weak superbubble definition
(`def:superbubble-original`, `main.tex:508-518`) for `(u, v)` and vertex set `U`. -/
@[expose] def IsWeakSuperbubbleOriginalAE (G : Digraph V) (u v : V) (U : Set V) : Prop :=
  u ∈ U ∧ v ∈ U ∧ u ≠ v ∧
  U = reachAvoiding G u v ∧ U = reachesAvoiding G u v ∧
  (∀ x ∈ U, ∃ p, G.IsDipath u x p) ∧
  (∀ x ∈ U, ∃ p, G.IsDipath x v p) ∧
  (∀ x ∈ U, ∀ y ∉ U, ∀ p, G.IsDipath y x p → u ∈ p) ∧
  (∀ x ∈ U, ∀ y ∉ U, ∀ p, G.IsDipath x y p → v ∈ p) ∧
  (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∀ p, G.IsDipath y x p → v ∈ p ∧ u ∈ p)

/-- **Definition (`def:superbubble-original`, `main.tex:508-521`):** `(u, v)` is a weak superbubble
with weak superbubble component `U` by Gärtner et al.'s definition. -/
@[expose] def IsWeakSuperbubbleOriginalWith (G : Digraph V) (u v : V) (U : Set V) : Prop :=
  IsWeakSuperbubbleOriginalAE G u v U ∧
  ∀ v' ∈ U, v' ≠ u → v' ≠ v → ¬∃ U', IsWeakSuperbubbleOriginalAE G u v' U'

/-- Existential form of `def:superbubble-original`. -/
@[expose] def IsWeakSuperbubbleOriginal (G : Digraph V) (u v : V) : Prop :=
  ∃ U : Set V, IsWeakSuperbubbleOriginalWith G u v U

/-- Conditions (a)–(e) of the less redundant weak superbubble definition
(`def:superbubble-complex`, `main.tex:526-536`). -/
@[expose] def IsWeakSuperbubbleComplexAE (G : Digraph V) (u v : V) (U : Set V) : Prop :=
  u ∈ U ∧ v ∈ U ∧ u ≠ v ∧
  (∀ x ∈ U, x ∈ reachAvoiding G u v) ∧
  (∀ x ∈ U, x ∈ reachesAvoiding G u v) ∧
  (∀ x ∈ U, ∀ y ∉ U, ∀ p, G.IsDipath y x p → u ∈ p) ∧
  (∀ x ∈ U, ∀ y ∉ U, ∀ p, G.IsDipath x y p → v ∈ p) ∧
  (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∀ p, G.IsDipath y x p → v ∈ p ∧ u ∈ p)

/-- **Definition (`def:superbubble-complex`, `main.tex:526-539`):** `(u, v)` is a weak superbubble
with weak superbubble component `U` by the less redundant definition. -/
@[expose] def IsWeakSuperbubbleComplexWith (G : Digraph V) (u v : V) (U : Set V) : Prop :=
  IsWeakSuperbubbleComplexAE G u v U ∧
  ∀ v' ∈ U, v' ≠ u → v' ≠ v → ¬∃ U', IsWeakSuperbubbleComplexAE G u v' U'

/-- Existential form of `def:superbubble-complex`. -/
@[expose] def IsWeakSuperbubbleComplex (G : Digraph V) (u v : V) : Prop :=
  ∃ U : Set V, IsWeakSuperbubbleComplexWith G u v U

/-- The induced subgraph `G[U]` minus the single arc `(v, u)` (`main.tex:574,586`). -/
@[expose] def inducedDeleteArc (G : Digraph V) (U : Set V) (v u : V) : DigraphSubgraph G where
  verts := U
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ ¬(x = v ∧ y = u)
  adj_sub _ _ h := h.1
  left_mem _ _ h := h.2.1
  right_mem _ _ h := h.2.2.1

/-- The simplified weak superbubble component `B` of `(u, v)` (`def:superbubble`, `main.tex:556`):
consists of `u`, `v`, and all nodes and arcs on simple `u`–`v` directed paths. -/
@[expose] def weakSuperbubbleComponent (G : Digraph V) (u v : V) : DigraphSubgraph G where
  verts := { x : V | x = u ∨ x = v ∨ ∃ p, G.IsDipath u v p ∧ x ∈ p }
  Adj x y := G.Adj x y ∧ ∃ p, G.IsDipath u v p ∧ (x, y) ∈ p.zip p.tail
  adj_sub _ _ h := h.1
  left_mem x y h := by
    obtain ⟨_, p, hp, hxy⟩ := h
    exact Or.inr (Or.inr ⟨p, hp, (mem_of_mem_zip_tail hxy).1⟩)
  right_mem x y h := by
    obtain ⟨_, p, hp, hxy⟩ := h
    exact Or.inr (Or.inr ⟨p, hp, (mem_of_mem_zip_tail hxy).2⟩)

theorem weakSuperbubbleComponent_verts (G : Digraph V) (u v : V) :
    (weakSuperbubbleComponent G u v).verts =
      { x : V | x = u ∨ x = v ∨ ∃ p, G.IsDipath u v p ∧ x ∈ p } := rfl

theorem weakSuperbubbleComponent_adj (G : Digraph V) (u v x y : V) :
    (weakSuperbubbleComponent G u v).Adj x y ↔
      G.Adj x y ∧ ∃ p, G.IsDipath u v p ∧ (x, y) ∈ p.zip p.tail := Iff.rfl

/-- Condition (a) of `def:superbubble` (`main.tex:559`): every arc outside `B` is incident only to
nodes outside `B`, except that it may be incoming to `u` or outgoing from `v`. -/
@[expose] def IsWeakSuperbubbleSeparable (G : Digraph V) (u v : V) : Prop :=
  ∀ x y : V, G.Adj x y → ¬(weakSuperbubbleComponent G u v).Adj x y →
    (x ∈ (weakSuperbubbleComponent G u v).verts → x = v) ∧
    (y ∈ (weakSuperbubbleComponent G u v).verts → y = u)

/-- Condition (b) of `def:superbubble` (`main.tex:561`): `B` contains no proper directed cycle. -/
@[expose] def IsWeakSuperbubbleAcyclic (G : Digraph V) (u v : V) : Prop :=
  IsDigraphAcyclic (weakSuperbubbleComponent G u v).toDigraph

/-- Literal `def:superbubble` (`main.tex:553-565`) without requiring existence of a `u`–`v` path. -/
@[expose] def IsWeakSuperbubbleSimplifiedLiteral (G : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧
  IsWeakSuperbubbleSeparable G u v ∧
  IsWeakSuperbubbleAcyclic G u v ∧
  ∀ w ∈ (weakSuperbubbleComponent G u v).verts, w ≠ u → w ≠ v →
    ¬(IsWeakSuperbubbleSeparable G u w ∧ IsWeakSuperbubbleAcyclic G u w ∧
      IsWeakSuperbubbleSeparable G w v ∧ IsWeakSuperbubbleAcyclic G w v)

/-- Repaired conditions (a)–(b) of `def:superbubble` (adding existence of a `u`–`v` path). -/
@[expose] def IsWeakSuperbubbleSimplifiedAB (G : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧
  (∃ p, G.IsDipath u v p) ∧
  IsWeakSuperbubbleSeparable G u v ∧
  IsWeakSuperbubbleAcyclic G u v

/-- **Definition (`def:superbubble`, repaired, `main.tex:553-565`):** `(u, v)` is a weak
superbubble iff `u ≠ v`, `v` is reachable from `u`, and `B` is (a) separable, (b) acyclic, and
(c) minimal. -/
@[expose] def IsWeakSuperbubbleSimplified (G : Digraph V) (u v : V) : Prop :=
  IsWeakSuperbubbleSimplifiedAB G u v ∧
  ∀ w ∈ (weakSuperbubbleComponent G u v).verts, w ≠ u → w ≠ v →
    ¬(IsWeakSuperbubbleSimplifiedAB G u w ∧ IsWeakSuperbubbleSimplifiedAB G w v)

end Definitions

section Proofs

variable {V : Type*}

/-! ### Helper lemmas on `dropLast`, `tail`, and `reachAvoiding` / `reachesAvoiding` -/

private theorem not_mem_of_not_mem_dropLast {G : Digraph V} {p : List V} {s t v : V}
    (hp : IsDiwalk G s t p) (hv : v ∉ p.dropLast) (htv : t ≠ v) : v ∉ p := by
  have hne : p ≠ [] := by intro h; simp [h, isDiwalk_iff] at hp
  have hlast : p.getLast hne = t := by
    have h1 := hp.2.1
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  intro hmem
  rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton, hlast] at hmem
  rcases hmem with h1 | h2
  · exact hv h1
  · exact htv h2.symm

private theorem not_mem_of_not_mem_tail {G : Digraph V} {p : List V} {s t u : V}
    (hp : IsDiwalk G s t p) (hu : u ∉ p.tail) (hsu : s ≠ u) : u ∉ p := by
  cases p with
  | nil => simp [isDiwalk_iff] at hp
  | cons a r =>
    have has : a = s := Option.some.inj hp.1
    subst a
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact hsu rfl
    · exact hu hr

private theorem not_mem_dropLast_of_isDipath {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) : v ∉ p.dropLast := by
  have hne : p ≠ [] := by intro h; simp [h, Digraph.IsDipath] at hp
  have hlast : p.getLast hne = v := by
    have h1 := hp.2.2.1
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  have hnd := hp.1
  rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
  intro hv
  exact hnd.2.2 v hv v (by simp) rfl

private theorem not_mem_tail_of_isDipath {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) : u ∉ p.tail := by
  cases p with
  | nil => simp [Digraph.IsDipath] at hp
  | cons a r =>
    have hau : a = u := Option.some.inj hp.2.1
    subst a
    exact (List.nodup_cons.mp hp.1).1

private theorem mem_dropLast_of_mem_of_ne_last {G : Digraph V} {p : List V} {s t x : V}
    (hp : IsDiwalk G s t p) (hx : x ∈ p) (hxt : x ≠ t) : x ∈ p.dropLast := by
  have hne : p ≠ [] := by intro h; simp [h, isDiwalk_iff] at hp
  have hlast : p.getLast hne = t := by
    have h1 := hp.2.1
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton, hlast] at hx
  rcases hx with h1 | h2
  · exact h1
  · exact absurd h2 hxt

private theorem mem_tail_of_mem_of_ne_head {G : Digraph V} {p : List V} {s t x : V}
    (hp : IsDiwalk G s t p) (hx : x ∈ p) (hxs : x ≠ s) : x ∈ p.tail := by
  cases p with
  | nil => simp [isDiwalk_iff] at hp
  | cons a r =>
    have has : a = s := Option.some.inj hp.1
    subst a
    rcases List.mem_cons.mp hx with rfl | hr
    · exact absurd rfl hxs
    · exact hr

/-! ### Lemma `lemequivalencelessredundant` (`main.tex:543-548,750-770`) -/

/-- Conditions (a)–(e) of `def:superbubble-original` and `def:superbubble-complex` are equivalent
for every `(u, v)` and `U`. -/
theorem isWeakSuperbubbleOriginalAE_iff_complexAE (G : Digraph V) (u v : V) (U : Set V) :
    IsWeakSuperbubbleOriginalAE G u v U ↔ IsWeakSuperbubbleComplexAE G u v U := by
  constructor
  · rintro ⟨huU, hvU, hne, hU1, hU2, -, -, hc, hd, he⟩
    refine ⟨huU, hvU, hne, ?_, ?_, hc, hd, he⟩
    · intro x hx; rwa [← hU1]
    · intro x hx; rwa [← hU2]
  · rintro ⟨huU, hvU, hne, ha, hb, hc, hd, he⟩
    have hU1 : U = reachAvoiding G u v := by
      ext x
      constructor
      · exact ha x
      · rintro ⟨p, hp, hv⟩
        by_contra hxU
        have hv_in : v ∈ p := hd u huU x hxU p hp
        have hxv : x ≠ v := fun h => hxU (h ▸ hvU)
        exact hv (mem_dropLast_of_mem_of_ne_last (isDiwalk_of_isDipath hp) hv_in hxv.symm)
    have hU2 : U = reachesAvoiding G u v := by
      ext x
      constructor
      · exact hb x
      · rintro ⟨p, hp, hu⟩
        by_contra hxU
        have hu_in : u ∈ p := hc v hvU x hxU p hp
        have hxu : x ≠ u := fun h => hxU (h ▸ huU)
        exact hu (mem_tail_of_mem_of_ne_head (isDiwalk_of_isDipath hp) hu_in hxu.symm)
    refine ⟨huU, hvU, hne, hU1, hU2, ?_, ?_, hc, hd, he⟩
    · intro x hx; obtain ⟨p, hp, _⟩ := ha x hx; exact ⟨p, hp⟩
    · intro x hx; obtain ⟨p, hp, _⟩ := hb x hx; exact ⟨p, hp⟩

/-- **Lemma (`lemequivalencelessredundant`, `main.tex:543-548`):**
`(u, v)` is a weak superbubble with component `U` by `def:superbubble-original` iff by
`def:superbubble-complex`, and the component `U` is uniquely determined (`U = U'`). -/
theorem isWeakSuperbubbleOriginalWith_iff_complexWith (G : Digraph V) (u v : V) (U : Set V) :
    IsWeakSuperbubbleOriginalWith G u v U ↔ IsWeakSuperbubbleComplexWith G u v U := by
  simp only [IsWeakSuperbubbleOriginalWith, IsWeakSuperbubbleComplexWith,
    isWeakSuperbubbleOriginalAE_iff_complexAE]

theorem isWeakSuperbubbleOriginal_iff_complex (G : Digraph V) (u v : V) :
    (IsWeakSuperbubbleOriginal G u v ↔ IsWeakSuperbubbleComplex G u v) ∧
    ∀ U U' : Set V, IsWeakSuperbubbleOriginalWith G u v U →
      IsWeakSuperbubbleComplexWith G u v U' → U = U' := by
  refine ⟨⟨fun ⟨U, hU⟩ => ⟨U, (isWeakSuperbubbleOriginalWith_iff_complexWith G u v U).mp hU⟩,
    fun ⟨U, hU⟩ => ⟨U, (isWeakSuperbubbleOriginalWith_iff_complexWith G u v U).mpr hU⟩⟩, ?_⟩
  intro U U' hU hU'
  have hU'_orig := (isWeakSuperbubbleOriginalWith_iff_complexWith G u v U').mpr hU'
  exact hU.1.2.2.2.1.trans hU'_orig.1.2.2.2.1.symm

/-! ### Lemma `lem:acyclicity` (`main.tex:571-575,772-794`) -/

/-- Under `IsWeakSuperbubbleComplexAE G u v U`, every simple path from `u` avoiding `v` before its
end stays inside `U`, and symmetrically every simple path to `v` avoiding `u` after its start stays
inside `U`. -/
private theorem dipath_mem_U_of_avoid_v {G : Digraph V} {u v x : V} {U : Set V}
    (h : IsWeakSuperbubbleComplexAE G u v U) {p : List V}
    (hp : G.IsDipath u x p) (hv : v ∉ p.dropLast) : ∀ z ∈ p, z ∈ U := by
  intro z hz
  by_contra hzU
  obtain ⟨p₁, p₂, h1, -, hp_eq, -, -, -, -⟩ := split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hz
  have hp1 : G.IsDipath u z p₁ := isDipath_iff_nodup_isDiwalk.mpr ⟨by
    have hpre : p₁ <+: p := by rw [hp_eq]; exact List.prefix_append _ _
    exact hp.1.sublist hpre.sublist, h1⟩
  have hv1 : v ∈ p₁ := h.2.2.2.2.2.2.1 u h.1 z hzU p₁ hp1
  have hzv : z ≠ v := fun heq => hzU (heq ▸ h.2.1)
  have hvp1_dl : v ∈ p₁.dropLast := mem_dropLast_of_mem_of_ne_last h1 hv1 hzv.symm
  -- `p₁.dropLast` is a prefix of `p.dropLast` (since `p = p₁ ++ p₂.tail`)
  have hv_dl : v ∈ p.dropLast := by
    have hpre : p₁ <+: p := by rw [hp_eq]; exact List.prefix_append _ _
    have hdl : p₁.dropLast <+: p.dropLast := by
      rcases hpre with ⟨t, rfl⟩
      cases t with
      | nil => simp
      | cons b r =>
        have h1ne : p₁ ≠ [] := by intro he; simp [he, isDiwalk_iff] at h1
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b r)]
        exact (List.dropLast_prefix p₁).trans (List.prefix_append _ _)
    exact hdl.subset hvp1_dl
  exact hv hv_dl

private theorem dipath_mem_U_of_avoid_u {G : Digraph V} {u v x : V} {U : Set V}
    (h : IsWeakSuperbubbleComplexAE G u v U) {p : List V}
    (hp : G.IsDipath x v p) (hu : u ∉ p.tail) : ∀ z ∈ p, z ∈ U := by
  intro z hz
  by_contra hzU
  obtain ⟨p₁, p₂, h1, h2, hp_eq, -, -, -, -⟩ := split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hz
  have hp2_nd : p₂.Nodup := by
    cases p₂ with
    | nil => simp [isDiwalk_iff] at h2
    | cons a r =>
      have haz : a = z := Option.some.inj h2.1
      subst a
      simp only [List.tail_cons] at hp_eq
      have hnd := hp.1
      rw [hp_eq, List.nodup_append] at hnd
      have hz1 : z ∈ p₁ := last_mem_of_isDiwalk h1
      exact List.nodup_cons.mpr ⟨fun hzr => hnd.2.2 z hz1 z hzr rfl, hnd.2.1⟩
  have hp2 : G.IsDipath z v p₂ := isDipath_iff_nodup_isDiwalk.mpr ⟨hp2_nd, h2⟩
  have hu2 : u ∈ p₂ := h.2.2.2.2.2.1 v h.2.1 z hzU p₂ hp2
  have hzu : z ≠ u := fun heq => hzU (heq ▸ h.1)
  have hu_t2 : u ∈ p₂.tail := mem_tail_of_mem_of_ne_head h2 hu2 hzu.symm
  have hu_t : u ∈ p.tail := by
    rw [hp_eq]
    cases p₁ with
    | nil => simp [isDiwalk_iff] at h1
    | cons a r =>
      simp only [List.cons_append, List.tail_cons, List.mem_append]
      exact Or.inr hu_t2
  exact hu hu_t

/-- **Lemma (`lem:acyclicity`, `main.tex:571-575`):** Under conditions (a)–(e) of
`def:superbubble-complex` (in particular for any weak superbubble `(u, v)` with component `U`),
the graph `G[U] \ (v, u)` is acyclic. -/
theorem isAcyclic_induced_deleteArc_of_ae {G : Digraph V} {u v : V} {U : Set V}
    (h : IsWeakSuperbubbleComplexAE G u v U) :
    IsDigraphAcyclic (inducedDeleteArc G U v u).toDigraph := by
  intro w c ⟨hc_walk, hc_len⟩
  -- Pick any proper cycle in `H := (inducedDeleteArc G U v u).toDigraph`:
  classical
  let H := (inducedDeleteArc G U v u).toDigraph
  have hex : ∃ n : ℕ, ∃ (z : V) (cy : List V), IsProperDicycle H z cy ∧ cy.length = n :=
    ⟨c.length, w, c, ⟨hc_walk, hc_len⟩, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨z, cy, ⟨hcy_w, hcy_l⟩, hcy_len⟩ := Nat.find_spec hex
  cases cy with
  | nil => simp at hcy_l
  | cons a r =>
    have haz : a = z := Option.some.inj hcy_w.1
    subst a
    cases r with
    | nil => simp at hcy_l
    | cons b r' =>
      -- Every arc `(x, y)` on `z :: b :: r'` lies in `H`.
      have hall_arc : ∀ x y, (x, y) ∈ (z :: b :: r').zip (b :: r') →
          G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ ¬(x = v ∧ y = u) :=
        fun x y hxy => (Digraph.isChain_iff_forall_mem_zip_tail.mp hcy_w.2.2) (x, y) hxy
      -- Helper: for any arc `(x, y)` of `z :: b :: r'`, there is a `y`–`x` dipath in `H` using
      -- only vertices of `z :: b :: r'`!
      have hcycle_path : ∀ x y, (x, y) ∈ (z :: b :: r').zip (b :: r') →
          ∃ p : List V, G.IsDipath y x p ∧ ∀ t ∈ p, t ∈ z :: b :: r' := by
        intro x y hxy
        obtain ⟨i, hi, hxi, hyi⟩ := mem_zip_tail_iff_exists_getElem.mp hxy
        -- Walk from `i + 1` to end (`z`), then from start (`z`) to `i`!
        have hpre : IsDiwalk H z x ((z :: b :: r').take (i + 1)) := by
          refine ⟨?_, ?_, hcy_w.2.2.take (i + 1)⟩
          · simp
          · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega)]
            simp only [Nat.add_sub_cancel]
            rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]
            exact congrArg some hxi
        have hsuf : IsDiwalk H y z ((z :: b :: r').drop (i + 1)) := by
          refine ⟨?_, ?_, hcy_w.2.2.drop (i + 1)⟩
          · have hpos : 0 < ((z :: b :: r').drop (i + 1)).length := by
              rw [List.length_drop]; omega
            cases hd : (z :: b :: r').drop (i + 1) with
            | nil => rw [hd] at hpos; simp at hpos
            | cons d ds =>
              have h0 : ((z :: b :: r').drop (i + 1))[0]'hpos = d := by simp [hd]
              simp only [List.getElem_drop, Nat.add_zero] at h0
              simp [← h0, hyi]
          · have hne : (z :: b :: r').drop (i + 1) ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
            have h21 := hcy_w.2.1
            rw [← List.take_append_drop (i + 1) (z :: b :: r'),
              List.getLast?_append_of_ne_nil _ hne] at h21
            exact h21
        have hwalk_yx : IsDiwalk H y x
            ((z :: b :: r').drop (i + 1) ++ ((z :: b :: r').take (i + 1)).tail) :=
          isDiwalk_append_tail hsuf hpre
        have hwalk_G : IsDiwalk G y x
            ((z :: b :: r').drop (i + 1) ++ ((z :: b :: r').take (i + 1)).tail) :=
          isDiwalk_mono hwalk_yx fun a' b' hab' =>
            ((Digraph.isChain_iff_forall_mem_zip_tail.mp hwalk_yx.2.2) (a', b') hab').1
        obtain ⟨p, hp, hsub, _⟩ := exists_isDipath_of_isDiwalk hwalk_G
        refine ⟨p, hp, fun t ht => ?_⟩
        have ht' := hsub t ht
        rw [mem_append_tail_of_isDiwalk hsuf hpre] at ht'
        rcases ht' with h1 | h2
        · exact List.mem_of_mem_drop h1
        · exact List.mem_of_mem_take h2
      -- Case split on whether `u ∈ z :: b :: r'`, `v ∈ z :: b :: r'`, or neither!
      by_cases hu_in : u ∈ z :: b :: r'
      · -- Find the arc `(x, u)` on the cycle incoming to `u`:
        have hex_in_u : ∃ x, (x, u) ∈ (z :: b :: r').zip (b :: r') := by
          rcases List.mem_cons.mp hu_in with hu_eq | hu_tail
          · subst hu_eq
            have hlen2 : 2 ≤ (u :: b :: r').length := by simp
            refine ⟨(u :: b :: r')[(u :: b :: r').length - 2]'(by omega),
              mem_zip_tail_iff_exists_getElem.mpr ⟨(u :: b :: r').length - 2, by omega, rfl, ?_⟩⟩
            have hgl := hcy_w.2.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
            have hidx : (u :: b :: r').length - 2 + 1 = (u :: b :: r').length - 1 := by omega
            simpa [hidx] using Option.some.inj hgl
          · obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu_tail
            simp only [List.length_cons] at hk
            refine ⟨(z :: b :: r')[k]'(by simp; omega),
              mem_zip_tail_iff_exists_getElem.mpr ⟨k, by simp; omega, rfl, ?_⟩⟩
            simpa [List.getElem_cons_succ] using hku
        obtain ⟨x, hxu⟩ := hex_in_u
        have ⟨hx_adj, hxU, huU, hne_vu⟩ := hall_arc x u hxu
        have hxv : x ≠ v := fun hEq => hne_vu ⟨hEq, rfl⟩
        obtain ⟨p, hp, hv_dl⟩ := h.2.2.2.1 x hxU
        have hv_not_p : v ∉ p := not_mem_of_not_mem_dropLast (isDiwalk_of_isDipath hp) hv_dl hxv
        exact hv_not_p (h.2.2.2.2.2.2.2 x hxU u huU hx_adj p hp).1
      · by_cases hv_in : v ∈ z :: b :: r'
        · -- Find an arc `(v, y)` on the cycle outgoing from `v`!
          have hex_out_v : ∃ y, (v, y) ∈ (z :: b :: r').zip (b :: r') := by
            have hv_dl : v ∈ (z :: b :: r').dropLast := by
              -- Either `v = z` (at index 0 < len - 1), or `v` is in `b :: r'` (and if last = `z`,
              -- then `v = z` anyway!).
              by_cases hvz : v = z
              · subst hvz
                rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r')]
                exact List.mem_cons_self
              · exact mem_dropLast_of_mem_of_ne_last hcy_w hv_in hvz
            obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv_dl
            have hkl : k + 1 < (z :: b :: r').length := by
              rw [List.length_dropLast] at hk; omega
            refine ⟨(z :: b :: r')[k + 1]'hkl,
              mem_zip_tail_iff_exists_getElem.mpr ⟨k, hkl, ?_, rfl⟩⟩
            rw [List.getElem_dropLast] at hkv
            exact hkv
          obtain ⟨y, hvy⟩ := hex_out_v
          have ⟨hy_adj, hvU, hyU, hne_vu⟩ := hall_arc v y hvy
          have hyu : y ≠ u := fun hEq => hne_vu ⟨rfl, hEq⟩
          obtain ⟨p, hp, hu_t⟩ := h.2.2.2.2.1 y hyU
          have hu_not_p : u ∉ p := not_mem_of_not_mem_tail (isDiwalk_of_isDipath hp) hu_t hyu
          exact hu_not_p (h.2.2.2.2.2.2.2 v hvU y hyU hy_adj p hp).2
        · -- Neither `u` nor `v` lies on `z :: b :: r'`: use arc `(z, b)`!
          have hzb : (z, b) ∈ (z :: b :: r').zip (b :: r') := List.mem_cons_self
          have ⟨h_adj, hzU, hbU, _⟩ := hall_arc z b hzb
          obtain ⟨p, hp, hp_sub⟩ := hcycle_path z b hzb
          have hu_p := (h.2.2.2.2.2.2.2 z hzU b hbU h_adj p hp).2
          exact hu_in (hp_sub u hu_p)

/-- **Lemma (`lem:acyclicity`, `main.tex:571-575`):** For any weak superbubble `(u, v)` by
`def:superbubble-complex` with component `U`, `G[U] \ (v, u)` is acyclic. -/
theorem isAcyclic_induced_deleteArc {G : Digraph V} {u v : V} {U : Set V}
    (h : IsWeakSuperbubbleComplexWith G u v U) :
    IsDigraphAcyclic (inducedDeleteArc G U v u).toDigraph :=
  isAcyclic_induced_deleteArc_of_ae h.1

/-! ### Lemma `lem:superbubble-component` (`main.tex:582-609`) -/

/-- Helper: under `IsWeakSuperbubbleComplexAE G u v U`, `G[U] \ (v, u) = B` and a `u`–`v` dipath
exists. -/
theorem induced_deleteArc_eq_weakSuperbubbleComponent_of_ae {G : Digraph V} {u v : V} {U : Set V}
    (h : IsWeakSuperbubbleComplexAE G u v U) :
    inducedDeleteArc G U v u = weakSuperbubbleComponent G u v ∧ ∃ p, G.IsDipath u v p := by
  have hacyc := isAcyclic_induced_deleteArc_of_ae h
  let H := (inducedDeleteArc G U v u).toDigraph
  have hwalk_H_of_avoid_v : ∀ {x : V} {p : List V}, G.IsDipath u x p → v ∉ p.dropLast →
      IsDiwalk H u x p := by
    intro x p hp hv_dl
    have hmemU := dipath_mem_U_of_avoid_v h hp hv_dl
    refine isDiwalk_mono (isDiwalk_of_isDipath hp) fun a b hab => ?_
    have ⟨ha, hb⟩ := mem_of_mem_zip_tail hab
    refine ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) (a, b) hab,
      hmemU a ha, hmemU b hb, ?_⟩
    rintro ⟨ha_eq, hb_eq⟩
    subst a; subst b
    obtain ⟨i, hi, hvi, _⟩ := mem_zip_tail_iff_exists_getElem.mp hab
    have hv_in_dl : v ∈ p.dropLast := by
      rw [← hvi]
      have hlt : i < p.dropLast.length := by rw [List.length_dropLast]; omega
      rw [← List.getElem_dropLast (h := hlt)]
      exact List.getElem_mem hlt
    exact hv_dl hv_in_dl
  have hwalk_H_of_avoid_u : ∀ {x : V} {p : List V}, G.IsDipath x v p → u ∉ p.tail →
      IsDiwalk H x v p := by
    intro x p hp hu_t
    have hmemU := dipath_mem_U_of_avoid_u h hp hu_t
    refine isDiwalk_mono (isDiwalk_of_isDipath hp) fun a b hab => ?_
    have ⟨ha, hb⟩ := mem_of_mem_zip_tail hab
    refine ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) (a, b) hab,
      hmemU a ha, hmemU b hb, ?_⟩
    rintro ⟨ha_eq, hb_eq⟩
    subst a; subst b
    obtain ⟨i, hi, _, hui⟩ := mem_zip_tail_iff_exists_getElem.mp hab
    have hu_in_t : u ∈ p.tail := by
      cases p with
      | nil => simp at hi
      | cons c r =>
        simp only [List.tail_cons]
        rw [List.getElem_cons_succ] at hui
        rw [← hui]; exact List.getElem_mem _
    exact hu_t hu_in_t
  -- Every walk in `H` is automatically a simple `G`-dipath (since `H` is acyclic)!
  have hdipath_of_H : ∀ {s t : V} {w : List V}, IsDiwalk H s t w → G.IsDipath s t w := by
    intro s t w hw
    have hnd : w.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hlt : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      obtain ⟨a, b, ha, hb, hab, heq⟩ :
          ∃ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a < b ∧ w[a]'ha = w[b]'hb := by
        rcases hlt with h1 | h1
        · exact ⟨i.val, j.val, i.isLt, j.isLt, h1, hij⟩
        · exact ⟨j.val, i.val, j.isLt, i.isLt, h1, hij.symm⟩
      -- Sub-walk `w.drop a |>.take (b - a + 1)` is a proper cycle in `H`!
      let sub := (w.drop a).take (b - a + 1)
      have hlen_sub : sub.length = b - a + 1 := by simp [sub]; omega
      have hhead_sub : sub.head? = some (w[a]'ha) := by
        cases hsub : sub with
        | nil => rw [hsub] at hlen_sub; simp at hlen_sub
        | cons d ds =>
          have h0 : sub[0]'(by omega) = d := by simp [hsub]
          simp only [sub, List.getElem_take, List.getElem_drop, Nat.add_zero] at h0
          simp [← h0]
      have hlast_sub : sub.getLast? = some (w[a]'ha) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1
        simp only [sub, List.getElem_take, List.getElem_drop, hlen_sub, Nat.add_sub_cancel]
        simpa [Nat.add_sub_cancel' hab.le] using heq.symm
      exact hacyc (w[a]'ha) sub ⟨⟨hhead_sub, hlast_sub, (hw.2.2.drop a).take (b - a + 1)⟩, by omega⟩
    exact isDipath_iff_nodup_isDiwalk.mpr ⟨hnd,
      isDiwalk_mono hw fun x y hxy =>
        ((Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) (x, y) hxy).1⟩
  have hex_uv : ∃ p, G.IsDipath u v p := by
    obtain ⟨p, hp, _⟩ := h.2.2.2.1 v h.2.1
    exact ⟨p, hp⟩
  refine ⟨?_, hex_uv⟩
  ext x y
  · -- Vertices: `U = V(B)`
    constructor
    · intro hxU
      obtain ⟨p₁, hp₁, hv₁⟩ := h.2.2.2.1 x hxU
      obtain ⟨p₂, hp₂, hu₂⟩ := h.2.2.2.2.1 x hxU
      have hw := isDiwalk_append_tail (hwalk_H_of_avoid_v hp₁ hv₁) (hwalk_H_of_avoid_u hp₂ hu₂)
      refine Or.inr (Or.inr ⟨p₁ ++ p₂.tail, hdipath_of_H hw, ?_⟩)
      rw [mem_append_tail_of_isDiwalk (hwalk_H_of_avoid_v hp₁ hv₁) (hwalk_H_of_avoid_u hp₂ hu₂)]
      exact Or.inl (last_mem_of_isDiwalk (isDiwalk_of_isDipath hp₁))
    · rintro (rfl | rfl | ⟨p, hp, hxp⟩)
      · exact h.1
      · exact h.2.1
      · exact dipath_mem_U_of_avoid_v h hp (not_mem_dropLast_of_isDipath hp) x hxp
  · -- Arcs: `E(G[U] \ (v, u)) = E(B)`
    constructor
    · rintro ⟨hxy, hxU, hyU, hne_vu⟩
      obtain ⟨p₁, hp₁, hv₁⟩ := h.2.2.2.1 x hxU
      obtain ⟨p₂, hp₂, hu₂⟩ := h.2.2.2.2.1 y hyU
      have hstep : IsDiwalk H x y [x, y] :=
        ⟨rfl, rfl, List.isChain_cons_cons.mpr ⟨⟨hxy, hxU, hyU, hne_vu⟩, List.isChain_singleton y⟩⟩
      have hw1 := isDiwalk_append_tail (hwalk_H_of_avoid_v hp₁ hv₁) hstep
      have hw2 := isDiwalk_append_tail hw1 (hwalk_H_of_avoid_u hp₂ hu₂)
      refine ⟨hxy, p₁ ++ [x, y].tail ++ p₂.tail, hdipath_of_H hw2, ?_⟩
      rw [zip_tail_append_tail hw1.2.1 (hwalk_H_of_avoid_u hp₂ hu₂).1,
        zip_tail_append_tail (hwalk_H_of_avoid_v hp₁ hv₁).2.1 hstep.1]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · rintro ⟨hxy, p, hp, hmem⟩
      have hwH := hwalk_H_of_avoid_v hp (not_mem_dropLast_of_isDipath hp)
      exact (Digraph.isChain_iff_forall_mem_zip_tail.mp hwH.2.2) (x, y) hmem

/-- **Lemma (`lem:superbubble-component`, `main.tex:582-587`):** If `(u, v)` is a weak superbubble
by `def:superbubble-complex` with component `U`, then
`G[U] \ (v, u) = weakSuperbubbleComponent G u v`. -/
theorem induced_deleteArc_eq_weakSuperbubbleComponent {G : Digraph V} {u v : V} {U : Set V}
    (h : IsWeakSuperbubbleComplexWith G u v U) :
    inducedDeleteArc G U v u = weakSuperbubbleComponent G u v :=
  (induced_deleteArc_eq_weakSuperbubbleComponent_of_ae h.1).1

/-! ### Reverse-digraph duality and one-sided-to-two-sided minimality -/

theorem weakSuperbubbleComponent_reverse (G : Digraph V) (u v : V) :
    (weakSuperbubbleComponent (reverseDigraph G) v u).verts =
      (weakSuperbubbleComponent G u v).verts ∧
    ∀ x y, (weakSuperbubbleComponent (reverseDigraph G) v u).Adj x y ↔
      (weakSuperbubbleComponent G u v).Adj y x := by
  refine ⟨?_, ?_⟩
  · ext w
    simp only [weakSuperbubbleComponent, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | ⟨p, hp, hwp⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨p.reverse, by simpa using isDipath_reverse hp,
          List.mem_reverse.mpr hwp⟩)
    · rintro (rfl | rfl | ⟨p, hp, hwp⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨p.reverse, isDipath_reverse hp, List.mem_reverse.mpr hwp⟩)
  · intro x y
    simp only [weakSuperbubbleComponent, reverseDigraph_adj]
    constructor
    · rintro ⟨hxy, p, hp, hmem⟩
      refine ⟨hxy, p.reverse, by simpa using isDipath_reverse hp, ?_⟩
      obtain ⟨i, hi, hxi, hyi⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
      refine mem_zip_tail_iff_exists_getElem.mpr
        ⟨p.length - 1 - (i + 1), by simp; omega, ?_, ?_⟩
      · simp only [List.getElem_reverse]; convert hyi using 2; omega
      · simp only [List.getElem_reverse]; convert hxi using 2; omega
    · rintro ⟨hyx, p, hp, hmem⟩
      refine ⟨hyx, p.reverse, isDipath_reverse hp, ?_⟩
      obtain ⟨i, hi, hyi, hxi⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
      refine mem_zip_tail_iff_exists_getElem.mpr
        ⟨p.length - 1 - (i + 1), by simp; omega, ?_, ?_⟩
      · simp only [List.getElem_reverse]; convert hxi using 2; omega
      · simp only [List.getElem_reverse]; convert hyi using 2; omega

theorem isWeakSuperbubbleSimplifiedAB_reverse_iff (G : Digraph V) (u v : V) :
    IsWeakSuperbubbleSimplifiedAB (reverseDigraph G) v u ↔
      IsWeakSuperbubbleSimplifiedAB G u v := by
  have hcomp := weakSuperbubbleComponent_reverse G u v
  constructor
  · rintro ⟨hne, ⟨p, hp⟩, hsep, hacyc⟩
    refine ⟨hne.symm, ⟨p.reverse, by simpa using isDipath_reverse hp⟩, ?_, ?_⟩
    · intro x y hxy hnot
      have hnot' : ¬(weakSuperbubbleComponent (reverseDigraph G) v u).Adj y x :=
        fun h => hnot ((hcomp.2 y x).mp h)
      have ⟨hy, hx⟩ := hsep y x hxy hnot'
      exact ⟨fun hxB => hx (hcomp.1.symm ▸ hxB), fun hyB => hy (hcomp.1.symm ▸ hyB)⟩
    · intro w c ⟨hc_w, hc_l⟩
      refine hacyc w c.reverse ⟨?_, by simpa using hc_l⟩
      have hrev := isDiwalk_reverse hc_w
      exact isDiwalk_mono hrev fun a b hab =>
        (hcomp.2 a b).mpr ((Digraph.isChain_iff_forall_mem_zip_tail.mp hrev.2.2) (a, b) hab)
  · rintro ⟨hne, ⟨p, hp⟩, hsep, hacyc⟩
    refine ⟨hne.symm, ⟨p.reverse, isDipath_reverse hp⟩, ?_, ?_⟩
    · intro x y hxy hnot
      have hnot' : ¬(weakSuperbubbleComponent G u v).Adj y x :=
        fun h => hnot ((hcomp.2 x y).mpr h)
      have ⟨hy, hx⟩ := hsep y x hxy hnot'
      exact ⟨fun hxB => hx (hcomp.1 ▸ hxB), fun hyB => hy (hcomp.1 ▸ hyB)⟩
    · intro w c ⟨hc_w, hc_l⟩
      refine hacyc w c.reverse ⟨?_, by simpa using hc_l⟩
      have hrev := isDiwalk_reverse hc_w
      exact isDiwalk_mono hrev fun a b hab =>
        (hcomp.2 b a).mp ((Digraph.isChain_iff_forall_mem_zip_tail.mp hrev.2.2) (a, b) hab)

theorem isWeakSuperbubbleSimplified_reverse_iff (G : Digraph V) (u v : V) :
    IsWeakSuperbubbleSimplified (reverseDigraph G) v u ↔
      IsWeakSuperbubbleSimplified G u v := by
  have hcomp := weakSuperbubbleComponent_reverse G u v
  simp only [IsWeakSuperbubbleSimplified, isWeakSuperbubbleSimplifiedAB_reverse_iff, hcomp.1]
  constructor
  · intro ⟨hab, hmin⟩
    exact ⟨hab, fun w hw hwu hwv ⟨h1, h2⟩ => hmin w hw hwv hwu ⟨h2, h1⟩⟩
  · intro ⟨hab, hmin⟩
    exact ⟨hab, fun w hw hwv hwu ⟨h1, h2⟩ => hmin w hw hwu hwv ⟨h2, h1⟩⟩

/-- Every walk starting in `V(B)` and avoiding `v` before its last vertex stays inside `B`
(both vertices and arcs, provided `u` is not entered from `v`). -/
private theorem diwalk_mem_B_of_start_avoid_v {G : Digraph V} {u v s t : V}
    (hsep : IsWeakSuperbubbleSeparable G u v) {w : List V} (hw : IsDiwalk G s t w)
    (hs : s ∈ (weakSuperbubbleComponent G u v).verts) (hv : v ∉ w.dropLast) :
    (∀ z ∈ w, z ∈ (weakSuperbubbleComponent G u v).verts) ∧
    (∀ a b, (a, b) ∈ w.zip w.tail → (weakSuperbubbleComponent G u v).Adj a b) := by
  let B := weakSuperbubbleComponent G u v
  have hall_arc : ∀ a b, (a, b) ∈ w.zip w.tail → B.Adj a b := by
    intro a b hab
    suffices ∀ (k : ℕ) (hk : k + 1 < w.length),
        (w[k]'(by omega)) ∈ B.verts ∧ B.Adj (w[k]'(by omega)) (w[k + 1]'hk) by
      obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
      exact (this i hi).2
    intro k
    induction k with
    | zero =>
      intro hk
      have hw0 : w[0]'(by omega) = s := by
        cases w with
        | nil => simp at hk
        | cons c r => exact Option.some.inj hw.1
      have h0B : w[0]'(by omega) ∈ B.verts := hw0 ▸ hs
      have h0_ne_v : w[0]'(by omega) ≠ v := by
        intro heq
        have hlt : 0 < w.dropLast.length := by rw [List.length_dropLast]; omega
        have hmem : w[0]'(by omega) ∈ w.dropLast := by
          rw [← List.getElem_dropLast (h := hlt)]; exact List.getElem_mem hlt
        exact hv (heq ▸ hmem)
      have hadj : G.Adj (w[0]'(by omega)) (w[1]'hk) :=
        (Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) _
          (mem_zip_tail_iff_exists_getElem.mpr ⟨0, hk, rfl, rfl⟩)
      refine ⟨h0B, ?_⟩
      by_contra hnot
      exact h0_ne_v ((hsep _ _ hadj hnot).1 h0B)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hkB : w[k + 1]'(by omega) ∈ B.verts := B.right_mem hprev.2
      have hk_ne_v : w[k + 1]'(by omega) ≠ v := by
        intro heq
        have hlt : k + 1 < w.dropLast.length := by rw [List.length_dropLast]; omega
        have hmem : w[k + 1]'(by omega) ∈ w.dropLast := by
          rw [← List.getElem_dropLast (h := hlt)]; exact List.getElem_mem hlt
        exact hv (heq ▸ hmem)
      have hadj : G.Adj (w[k + 1]'(by omega)) (w[k + 2]'hk) :=
        (Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) _
          (mem_zip_tail_iff_exists_getElem.mpr ⟨k + 1, hk, rfl, rfl⟩)
      refine ⟨hkB, ?_⟩
      by_contra hnot
      exact hk_ne_v ((hsep _ _ hadj hnot).1 hkB)
  refine ⟨fun z hz => ?_, hall_arc⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  cases i with
  | zero =>
    have hw0 : w[0]'hi = s := by
      cases w with
      | nil => simp at hi
      | cons c r => exact Option.some.inj hw.1
    exact hw0 ▸ hs
  | succ i =>
    have hpair : (w[i]'(by omega), w[i + 1]'hi) ∈ w.zip w.tail :=
      mem_zip_tail_iff_exists_getElem.mpr ⟨i, hi, rfl, rfl⟩
    exact B.right_mem (hall_arc _ _ hpair)

/-- Dual: every walk ending in `V(B)` and avoiding `u` after its first vertex stays inside `B`. -/
private theorem diwalk_mem_B_of_end_avoid_u {G : Digraph V} {u v s t : V}
    (hsep : IsWeakSuperbubbleSeparable G u v) {w : List V} (hw : IsDiwalk G s t w)
    (ht : t ∈ (weakSuperbubbleComponent G u v).verts) (hu : u ∉ w.tail) :
    (∀ z ∈ w, z ∈ (weakSuperbubbleComponent G u v).verts) ∧
    (∀ a b, (a, b) ∈ w.zip w.tail → (weakSuperbubbleComponent G u v).Adj a b) := by
  have hcomp := weakSuperbubbleComponent_reverse G u v
  have hsep_rev : IsWeakSuperbubbleSeparable (reverseDigraph G) v u := by
    intro x y hxy hnot
    have hnot' : ¬(weakSuperbubbleComponent G u v).Adj y x :=
      fun h => hnot ((hcomp.2 x y).mpr h)
    have ⟨hy, hx⟩ := hsep y x hxy hnot'
    exact ⟨fun hxB => hx (hcomp.1 ▸ hxB), fun hyB => hy (hcomp.1 ▸ hyB)⟩
  have hu_dl : u ∉ w.reverse.dropLast := by
    rw [List.dropLast_reverse, List.mem_reverse]; exact hu
  have ⟨hv_rev, ha_rev⟩ := diwalk_mem_B_of_start_avoid_v hsep_rev (isDiwalk_reverse hw)
    (hcomp.1.symm ▸ ht) hu_dl
  refine ⟨fun z hz => hcomp.1 ▸ hv_rev z (List.mem_reverse.mpr hz), fun a b hab => ?_⟩
  obtain ⟨i, hi, hai, hbi⟩ := mem_zip_tail_iff_exists_getElem.mp hab
  have hrev_pair : (b, a) ∈ w.reverse.zip w.reverse.tail := by
    refine mem_zip_tail_iff_exists_getElem.mpr ⟨w.length - 1 - (i + 1), by simp; omega, ?_, ?_⟩
    · simp only [List.getElem_reverse]; convert hbi using 2; omega
    · simp only [List.getElem_reverse]; convert hai using 2; omega
  exact (hcomp.2 b a).mp (ha_rev b a hrev_pair)

/-- **One-sided-to-two-sided splitting lemma:** If `(u, v)` satisfies simplified
(a)+(b)+reachability and `w ∈ V(B) \ {u, v}` has `(u, w)` also satisfying simplified
(a)+(b)+reachability, then `(w, v)` automatically satisfies simplified (a)+(b)+reachability! -/
theorem isWeakSuperbubbleSimplifiedAB_right_of_left {G : Digraph V} {u v w : V}
    (huv : IsWeakSuperbubbleSimplifiedAB G u v)
    (hwB : w ∈ (weakSuperbubbleComponent G u v).verts) (hwu : w ≠ u) (hwv : w ≠ v)
    (huw : IsWeakSuperbubbleSimplifiedAB G u w) :
    IsWeakSuperbubbleSimplifiedAB G w v := by
  let B := weakSuperbubbleComponent G u v
  let B₁ := weakSuperbubbleComponent G u w
  let B₂ := weakSuperbubbleComponent G w v
  -- Take a `u`–`v` dipath `q` passing through `w`, split into `q₁` (`u ⇝ w`) and `q₂` (`w ⇝ v`).
  obtain ⟨q, hq, hwq⟩ : ∃ q, G.IsDipath u v q ∧ w ∈ q := by
    rcases hwB with rfl | rfl | h
    · exact absurd rfl hwu
    · exact absurd rfl hwv
    · exact h
  obtain ⟨q₁, q₂, hq₁, hq₂, hq_eq, -, -, hq₁_e, hq₂_e⟩ :=
    split_isDiwalk_at_mem (isDiwalk_of_isDipath hq) hwq
  have hq₂_nd : q₂.Nodup := by
    cases q₂ with
    | nil => simp [isDiwalk_iff] at hq₂
    | cons a r =>
      have haw : a = w := Option.some.inj hq₂.1
      subst a
      simp only [List.tail_cons] at hq_eq
      have hnd := hq.1
      rw [hq_eq, List.nodup_append] at hnd
      exact List.nodup_cons.mpr ⟨fun hr => hnd.2.2 w (last_mem_of_isDiwalk hq₁) w hr rfl, hnd.2.1⟩
  have hq₂_path : G.IsDipath w v q₂ := isDipath_iff_nodup_isDiwalk.mpr ⟨hq₂_nd, hq₂⟩
  have hq₁_B : IsDiwalk B.toDigraph u w q₁ :=
    isDiwalk_mono hq₁ fun a b hab =>
      ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) (a, b) (hq₁_e _ hab),
        q, hq, hq₁_e _ hab⟩
  have hq₂_B : IsDiwalk B.toDigraph w v q₂ :=
    isDiwalk_mono hq₂ fun a b hab =>
      ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) (a, b) (hq₂_e _ hab),
        q, hq, hq₂_e _ hab⟩
  -- Step A: `v ∉ B₁.verts`
  have hv_not_B1 : v ∉ B₁.verts := by
    intro hv1
    rcases hv1 with rfl | rfl | ⟨p, hp, hvp⟩
    · exact huv.1 rfl
    · exact hwv rfl
    · obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq, -, -, -, -⟩ :=
        split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hvp
      have hu_not_p2 : u ∉ p₂.tail := by
        cases p₂ with
        | nil => simp [isDiwalk_iff] at hp₂
        | cons a r =>
          simp only [List.tail_cons] at hp_eq ⊢
          have hnd := hp.1
          rw [hp_eq, List.nodup_append] at hnd
          intro hur
          exact hnd.2.2 u (head_mem_of_isDiwalk hp₁) u hur rfl
      have hp2_B : IsDiwalk B.toDigraph v w p₂ :=
        isDiwalk_mono hp₂ (diwalk_mem_B_of_end_avoid_u huv.2.2.1 hp₂ hwB hu_not_p2).2
      have hcyc := isDiwalk_append_tail hp2_B hq₂_B
      have hlen : 2 ≤ (p₂ ++ q₂.tail).length := by
        cases p₂ with
        | nil => simp [isDiwalk_iff] at hp₂
        | cons a r =>
          cases r with
          | nil =>
            have h1 := Option.some.inj hp₂.1
            have h2 := Option.some.inj (by simpa using hp₂.2.1)
            exact absurd (h1.symm.trans h2).symm hwv
          | cons _ _ =>
            rw [length_append_tail_of_isDiwalk hq₂_B]
            have hq2_pos : 1 ≤ q₂.length := by
              cases q₂ with
              | nil => simp [isDiwalk_iff] at hq₂
              | cons _ _ => simp
            simp only [List.length_cons]
            omega
      exact huv.2.2.2 v _ ⟨hcyc, hlen⟩
  -- Helper: `B₁ ⊆ B`
  have hB1_sub : (∀ z ∈ B₁.verts, z ∈ B.verts) ∧ ∀ a b, B₁.Adj a b → B.Adj a b := by
    have hp_in_B : ∀ {p : List V}, G.IsDipath u w p →
        (∀ z ∈ p, z ∈ B.verts) ∧ ∀ a b, (a, b) ∈ p.zip p.tail → B.Adj a b := by
      intro p hp
      have hv_not_p : v ∉ p.dropLast := fun h =>
        hv_not_B1 (Or.inr (Or.inr ⟨p, hp, List.dropLast_subset _ h⟩))
      exact diwalk_mem_B_of_start_avoid_v huv.2.2.1 (isDiwalk_of_isDipath hp) (Or.inl rfl) hv_not_p
    refine ⟨?_, ?_⟩
    · rintro z (rfl | rfl | ⟨p, hp, hzp⟩)
      · exact Or.inl rfl
      · exact hwB
      · exact (hp_in_B hp).1 z hzp
    · rintro a b ⟨_, p, hp, hab⟩
      exact (hp_in_B hp).2 a b hab
  -- Step B: every `u`–`v` dipath contains `w`
  have hw_on_all_uv : ∀ p, G.IsDipath u v p → w ∈ p := by
    intro p hp
    obtain ⟨a, b, hab, ha1, hb1⟩ :=
      exists_crossing_arc_out B₁.verts (isDiwalk_of_isDipath hp) (Or.inl rfl) hv_not_B1
    have hnot1 : ¬B₁.Adj a b := fun h => hb1 (B₁.right_mem h)
    have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) (a, b) hab
    have haw : a = w := (huw.2.2.1 a b hadj hnot1).1 ha1
    exact haw ▸ (mem_of_mem_zip_tail hab).1
  -- Step C: `u ∉ B₂.verts` and `B₂ ⊆ B`
  have hu_not_B2 : u ∉ B₂.verts := by
    intro hu2
    rcases hu2 with rfl | rfl | ⟨r, hr, hur⟩
    · exact hwu rfl
    · exact huv.1 rfl
    · obtain ⟨r₁, r₂, hr₁, -, hr_eq, -, -, -, -⟩ :=
        split_isDiwalk_at_mem (isDiwalk_of_isDipath hr) hur
      have hv_not_r1 : v ∉ r₁.dropLast := by
        have hpre : r₁ <+: r := by rw [hr_eq]; exact List.prefix_append _ _
        have hdl : r₁.dropLast <+: r.dropLast := by
          rcases hpre with ⟨t, ht⟩
          rw [← ht]
          cases t with
          | nil => simp
          | cons b s =>
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b s)]
            exact (List.dropLast_prefix r₁).trans (List.prefix_append _ _)
        intro hv1
        exact not_mem_dropLast_of_isDipath hr (hdl.subset hv1)
      have hr1_B : IsDiwalk B.toDigraph w u r₁ :=
        isDiwalk_mono hr₁ (diwalk_mem_B_of_start_avoid_v huv.2.2.1 hr₁ hwB hv_not_r1).2
      have hcyc := isDiwalk_append_tail hq₁_B hr1_B
      have hlen : 2 ≤ (q₁ ++ r₁.tail).length := by
        cases q₁ with
        | nil => simp [isDiwalk_iff] at hq₁
        | cons a s =>
          cases s with
          | nil =>
            have h1 := Option.some.inj hq₁.1
            have h2 := Option.some.inj (by simpa using hq₁.2.1)
            exact absurd (h1.symm.trans h2).symm hwu
          | cons _ _ =>
            rw [length_append_tail_of_isDiwalk hr1_B]
            have hr1_pos : 1 ≤ r₁.length := by
              cases r₁ with
              | nil => simp [isDiwalk_iff] at hr₁
              | cons _ _ => simp
            simp only [List.length_cons]
            omega
      exact huv.2.2.2 u _ ⟨hcyc, hlen⟩
  have hB2_sub : (∀ z ∈ B₂.verts, z ∈ B.verts) ∧ ∀ a b, B₂.Adj a b → B.Adj a b := by
    have hr_in_B : ∀ {r : List V}, G.IsDipath w v r →
        (∀ z ∈ r, z ∈ B.verts) ∧ ∀ a b, (a, b) ∈ r.zip r.tail → B.Adj a b := by
      intro r hr
      exact diwalk_mem_B_of_start_avoid_v huv.2.2.1 (isDiwalk_of_isDipath hr) hwB
        (not_mem_dropLast_of_isDipath hr)
    refine ⟨?_, ?_⟩
    · rintro z (rfl | rfl | ⟨r, hr, hzr⟩)
      · exact hwB
      · exact Or.inr (Or.inl rfl)
      · exact (hr_in_B hr).1 z hzr
    · rintro a b ⟨_, r, hr, hab⟩
      exact (hr_in_B hr).2 a b hab
  -- Step D: `B₁.verts ∩ B₂.verts ⊆ {w}`
  have hinter : ∀ z, z ∈ B₁.verts → z ∈ B₂.verts → z = w := by
    intro z hz1 hz2
    by_contra hzw
    have hzu : z ≠ u := fun h => hu_not_B2 (h ▸ hz2)
    have hzv : z ≠ v := fun h => hv_not_B1 (h ▸ hz1)
    obtain ⟨p, hp, hzp⟩ : ∃ p, G.IsDipath u w p ∧ z ∈ p := by
      rcases hz1 with rfl | rfl | h
      · exact absurd rfl hzu
      · exact absurd rfl hzw
      · exact h
    obtain ⟨r, hr, hzr⟩ : ∃ r, G.IsDipath w v r ∧ z ∈ r := by
      rcases hz2 with rfl | rfl | h
      · exact absurd rfl hzw
      · exact absurd rfl hzv
      · exact h
    obtain ⟨-, p₂, -, hp₂, -, -, -, -, hp₂_e⟩ :=
      split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hzp
    obtain ⟨r₁, -, hr₁, -, -, -, -, hr₁_e, -⟩ :=
      split_isDiwalk_at_mem (isDiwalk_of_isDipath hr) hzr
    have hp₂_B : IsDiwalk B.toDigraph z w p₂ :=
      isDiwalk_mono hp₂ fun a b hab =>
        hB1_sub.2 a b ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ (hp₂_e _ hab),
          p, hp, hp₂_e _ hab⟩
    have hr₁_B : IsDiwalk B.toDigraph w z r₁ :=
      isDiwalk_mono hr₁ fun a b hab =>
        hB2_sub.2 a b ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hr.2.2.2) _ (hr₁_e _ hab),
          r, hr, hr₁_e _ hab⟩
    have hcyc := isDiwalk_append_tail hr₁_B hp₂_B
    have hlen : 2 ≤ (r₁ ++ p₂.tail).length := by
      cases r₁ with
      | nil => simp [isDiwalk_iff] at hr₁
      | cons a s =>
        cases s with
        | nil =>
          have h1 := Option.some.inj hr₁.1
          have h2 := Option.some.inj (by simpa using hr₁.2.1)
          exact absurd (h1.symm.trans h2).symm hzw
        | cons _ _ =>
          rw [length_append_tail_of_isDiwalk hp₂_B]
          have hp2_pos : 1 ≤ p₂.length := by
            cases p₂ with
            | nil => simp [isDiwalk_iff] at hp₂
            | cons _ _ => simp
          simp only [List.length_cons]
          omega
    exact huv.2.2.2 w _ ⟨hcyc, hlen⟩
  -- Step E: assemble `IsWeakSuperbubbleSimplifiedAB G w v`!
  refine ⟨hwv, ⟨q₂, hq₂_path⟩, ?_, ?_⟩
  · -- Separability of `B₂`
    intro x y hxy hnot2
    have hsplit_arc : B.Adj x y → (x ∈ B₁.verts ∧ y ∈ B₁.verts ∧ x ≠ w) := by
      rintro ⟨_, p, hp, hab⟩
      have hwp := hw_on_all_uv p hp
      obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq, -, -, hp₁_e, hp₂_e⟩ :=
        split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hwp
      have hp₁_path : G.IsDipath u w p₁ := isDipath_iff_nodup_isDiwalk.mpr ⟨by
        have hpre : p₁ <+: p := by rw [hp_eq]; exact List.prefix_append _ _
        exact hp.1.sublist hpre.sublist, hp₁⟩
      have hp₂_path : G.IsDipath w v p₂ := isDipath_iff_nodup_isDiwalk.mpr ⟨by
        cases p₂ with
        | nil => simp [isDiwalk_iff] at hp₂
        | cons a s =>
          have haw : a = w := Option.some.inj hp₂.1
          subst a
          simp only [List.tail_cons] at hp_eq
          have hnd := hp.1
          rw [hp_eq, List.nodup_append] at hnd
          exact List.nodup_cons.mpr ⟨fun hs => hnd.2.2 w (last_mem_of_isDiwalk hp₁) w hs rfl,
            hnd.2.1⟩, hp₂⟩
      rw [hp_eq, zip_tail_append_tail hp₁.2.1 hp₂.1, List.mem_append] at hab
      rcases hab with hab1 | hab2
      · have ⟨hx1, hy1⟩ := mem_of_mem_zip_tail hab1
        have hxw : x ≠ w := by
          intro hEq
          subst x
          -- `w` is the last vertex of simple path `p₁`, so it has no outgoing arc in `p₁`.
          obtain ⟨i, hi, hxi, _⟩ := mem_zip_tail_iff_exists_getElem.mp hab1
          have hlast : p₁[p₁.length - 1]'(by omega) = w := by
            have hgl := hp₁.2.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
            exact Option.some.inj hgl
          have hinj := List.nodup_iff_injective_getElem.mp hp₁_path.1
          have hfin : (⟨i, by omega⟩ : Fin p₁.length) = ⟨p₁.length - 1, by omega⟩ :=
            hinj (hxi.trans hlast.symm)
          have : i = p₁.length - 1 := Fin.mk.inj hfin
          omega
        exact ⟨Or.inr (Or.inr ⟨p₁, hp₁_path, hx1⟩), Or.inr (Or.inr ⟨p₁, hp₁_path, hy1⟩), hxw⟩
      · exact absurd ⟨hxy, p₂, hp₂_path, hab2⟩ hnot2
    constructor
    · intro hx2
      by_contra hxv
      have hBxy : B.Adj x y := by
        by_contra hnotB
        exact hxv ((huv.2.2.1 x y hxy hnotB).1 (hB2_sub.1 x hx2))
      have ⟨hx1, _, hxw⟩ := hsplit_arc hBxy
      exact hxw (hinter x hx1 hx2)
    · intro hy2
      by_contra hyw
      have hyu : y ≠ u := fun h => hu_not_B2 (h ▸ hy2)
      have hBxy : B.Adj x y := by
        by_contra hnotB
        exact hyu ((huv.2.2.1 x y hxy hnotB).2 (hB2_sub.1 y hy2))
      have ⟨_, hy1, _⟩ := hsplit_arc hBxy
      exact hyw (hinter y hy1 hy2)
  · -- Acyclicity of `B₂` (inherited from `B`)
    intro z c ⟨hc_w, hc_l⟩
    exact huv.2.2.2 z c ⟨isDiwalk_mono hc_w fun a b hab =>
      hB2_sub.2 a b ((Digraph.isChain_iff_forall_mem_zip_tail.mp hc_w.2.2) (a, b) hab), hc_l⟩

/-- Reverse-dual splitting lemma: if `(u, v)` and `(w, v)` satisfy simplified (a)+(b)+reachability
with `w ∈ V(B) \ {u, v}`, then `(u, w)` automatically satisfies them as well. -/
theorem isWeakSuperbubbleSimplifiedAB_left_of_right {G : Digraph V} {u v w : V}
    (huv : IsWeakSuperbubbleSimplifiedAB G u v)
    (hwB : w ∈ (weakSuperbubbleComponent G u v).verts) (hwu : w ≠ u) (hwv : w ≠ v)
    (hwv_ab : IsWeakSuperbubbleSimplifiedAB G w v) :
    IsWeakSuperbubbleSimplifiedAB G u w := by
  have hcomp := weakSuperbubbleComponent_reverse G u v
  have huv_r := (isWeakSuperbubbleSimplifiedAB_reverse_iff G u v).mpr huv
  have hwv_r := (isWeakSuperbubbleSimplifiedAB_reverse_iff G w v).mpr hwv_ab
  have hwu_r := isWeakSuperbubbleSimplifiedAB_right_of_left huv_r (hcomp.1.symm ▸ hwB) hwv hwu hwv_r
  exact (isWeakSuperbubbleSimplifiedAB_reverse_iff G u w).mp hwu_r

/-! ### Theorem `thm:superbubble-definition-equivalence` (`main.tex:611-681`) -/

/-- Equivalence of conditions (a)–(e) of `def:superbubble-complex` (with component `U`) and
repaired simplified conditions (a)+(b)+reachability of `def:superbubble` (with `U = V(B)`). -/
theorem isWeakSuperbubbleComplexAE_iff_simplifiedAB (G : Digraph V) (u v : V) :
    (∃ U : Set V, IsWeakSuperbubbleComplexAE G u v U) ↔ IsWeakSuperbubbleSimplifiedAB G u v := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨hcomp, hex_uv⟩ := induced_deleteArc_eq_weakSuperbubbleComponent_of_ae hU
    have hV : U = (weakSuperbubbleComponent G u v).verts := congrArg DigraphSubgraph.verts hcomp
    have hsep : IsWeakSuperbubbleSeparable G u v := by
      intro x y hxy hnot
      rw [← hcomp] at hnot
      rw [← hV]
      refine ⟨fun hxU => ?_, fun hyU => ?_⟩
      · by_cases hyU : y ∈ U
        · by_contra hxv
          exact hnot ⟨hxy, hxU, hyU, fun ⟨h1, _⟩ => hxv h1⟩
        · have hstep : G.IsDipath x y [x, y] :=
            ⟨List.nodup_cons.mpr ⟨List.mem_singleton.not.mpr fun h => hyU (h ▸ hxU),
              List.nodup_singleton y⟩, rfl, rfl, by simp [hxy]⟩
          have hv_in := hU.2.2.2.2.2.2.1 x hxU y hyU [x, y] hstep
          rcases List.mem_cons.mp hv_in with rfl | hv2
          · rfl
          · rcases List.mem_singleton.mp hv2 with rfl
            exact absurd hU.2.1 hyU
      · by_cases hxU : x ∈ U
        · by_contra hyu
          exact hnot ⟨hxy, hxU, hyU, fun ⟨_, h2⟩ => hyu h2⟩
        · have hstep : G.IsDipath x y [x, y] :=
            ⟨List.nodup_cons.mpr ⟨List.mem_singleton.not.mpr fun h => hxU (h ▸ hyU),
              List.nodup_singleton y⟩, rfl, rfl, by simp [hxy]⟩
          have hu_in := hU.2.2.2.2.2.1 y hyU x hxU [x, y] hstep
          rcases List.mem_cons.mp hu_in with rfl | hu2
          · exact absurd hU.1 hxU
          · exact (List.mem_singleton.mp hu2).symm
    have hacyc : IsWeakSuperbubbleAcyclic G u v := by
      simpa only [IsWeakSuperbubbleAcyclic, ← hcomp] using isAcyclic_induced_deleteArc_of_ae hU
    exact ⟨hU.2.2.1, hex_uv, hsep, hacyc⟩
  · rintro ⟨hne, ⟨p₀, hp₀⟩, hsep, hacyc⟩
    let B := weakSuperbubbleComponent G u v
    refine ⟨B.verts, Or.inl rfl, Or.inr (Or.inl rfl), hne, ?_, ?_, ?_, ?_, ?_⟩
    · -- (a) every `x ∈ B.verts` is in `reachAvoiding G u v`
      rintro x (hx | hx | ⟨p, hp, hxp⟩)
      · subst x; exact ⟨[u], ⟨by simp, rfl, rfl, by simp⟩, by simp⟩
      · subst x; exact ⟨p₀, hp₀, not_mem_dropLast_of_isDipath hp₀⟩
      · obtain ⟨p₁, p₂, h1, -, hp_eq, -, -, -, -⟩ :=
          split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hxp
        have hp1 : G.IsDipath u x p₁ := isDipath_iff_nodup_isDiwalk.mpr ⟨by
          have hpre : p₁ <+: p := by rw [hp_eq]; exact List.prefix_append _ _
          exact hp.1.sublist hpre.sublist, h1⟩
        refine ⟨p₁, hp1, fun hv1 => not_mem_dropLast_of_isDipath hp ?_⟩
        have hpre : p₁ <+: p := by rw [hp_eq]; exact List.prefix_append _ _
        rcases hpre with ⟨t, ht⟩
        rw [← ht]
        cases t with
        | nil => simpa using hv1
        | cons b s =>
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b s)]
          exact List.mem_append_left _ (List.dropLast_subset _ hv1)
    · -- (b) every `x ∈ B.verts` is in `reachesAvoiding G u v`
      rintro x (hx | hx | ⟨p, hp, hxp⟩)
      · subst x; exact ⟨p₀, hp₀, not_mem_tail_of_isDipath hp₀⟩
      · subst x; exact ⟨[v], ⟨by simp, rfl, rfl, by simp⟩, by simp⟩
      · obtain ⟨p₁, p₂, h1, h2, hp_eq, -, -, -, -⟩ :=
          split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hxp
        have hp2 : G.IsDipath x v p₂ := isDipath_iff_nodup_isDiwalk.mpr ⟨by
          cases p₂ with
          | nil => simp [isDiwalk_iff] at h2
          | cons a r =>
            have hax : a = x := Option.some.inj h2.1
            subst a
            simp only [List.tail_cons] at hp_eq
            have hnd := hp.1
            rw [hp_eq, List.nodup_append] at hnd
            exact List.nodup_cons.mpr ⟨fun hr => hnd.2.2 x (last_mem_of_isDiwalk h1) x hr rfl,
              hnd.2.1⟩, h2⟩
        refine ⟨p₂, hp2, fun hu2 => not_mem_tail_of_isDipath hp ?_⟩
        rw [hp_eq]
        cases p₁ with
        | nil => simp [isDiwalk_iff] at h1
        | cons a r =>
          simp only [List.cons_append, List.tail_cons, List.mem_append]
          exact Or.inr hu2
    · -- (c) every path from `y ∉ B.verts` to `x ∈ B.verts` contains `u`
      intro x hxB y hyB p hp
      obtain ⟨a, b, hab, ha, hb⟩ :=
        exists_crossing_arc_in B.verts (isDiwalk_of_isDipath hp) hyB hxB
      have hnotB : ¬B.Adj a b := fun h => ha (B.left_mem h)
      have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) (a, b) hab
      have hbu : b = u := (hsep a b hadj hnotB).2 hb
      exact hbu ▸ (mem_of_mem_zip_tail hab).2
    · -- (d) every path from `x ∈ B.verts` to `y ∉ B.verts` contains `v`
      intro x hxB y hyB p hp
      obtain ⟨a, b, hab, ha, hb⟩ :=
        exists_crossing_arc_out B.verts (isDiwalk_of_isDipath hp) hxB hyB
      have hnotB : ¬B.Adj a b := fun h => hb (B.right_mem h)
      have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) (a, b) hab
      have hav : a = v := (hsep a b hadj hnotB).1 ha
      exact hav ▸ (mem_of_mem_zip_tail hab).1
    · -- (e) for any arc `(x, y)` with `x, y ∈ B.verts`, every `y`–`x` dipath contains `v` and `u`
      intro x hxB y hyB hxy p hp
      by_cases hvu : x = v ∧ y = u
      · exact ⟨hvu.1 ▸ last_mem_of_isDiwalk (isDiwalk_of_isDipath hp),
          hvu.2 ▸ head_mem_of_isDiwalk (isDiwalk_of_isDipath hp)⟩
      · have hBxy : B.Adj x y := by
          by_contra hnotB
          exact hvu ⟨(hsep x y hxy hnotB).1 hxB, (hsep x y hxy hnotB).2 hyB⟩
        constructor
        · by_contra hv_not_p
          have hp_B : IsDiwalk B.toDigraph y x p :=
            isDiwalk_mono (isDiwalk_of_isDipath hp)
              (diwalk_mem_B_of_start_avoid_v hsep (isDiwalk_of_isDipath hp) hyB
                (fun h => hv_not_p (List.dropLast_subset _ h))).2
          have hstep : IsDiwalk B.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hBxy]⟩
          have hcyc := isDiwalk_append_tail hstep hp_B
          have hlen : 2 ≤ ([x, y] ++ p.tail).length := by simp
          exact hacyc x _ ⟨hcyc, hlen⟩
        · by_contra hu_not_p
          have hp_B : IsDiwalk B.toDigraph y x p :=
            isDiwalk_mono (isDiwalk_of_isDipath hp)
              (diwalk_mem_B_of_end_avoid_u hsep (isDiwalk_of_isDipath hp) hxB
                (fun h => hu_not_p (List.mem_of_mem_tail h))).2
          have hstep : IsDiwalk B.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hBxy]⟩
          have hcyc := isDiwalk_append_tail hstep hp_B
          have hlen : 2 ≤ ([x, y] ++ p.tail).length := by simp
          exact hacyc x _ ⟨hcyc, hlen⟩

/-- **Theorem (`thm:superbubble-definition-equivalence`, `main.tex:611-617`):**
`(u, v)` is a weak superbubble by `def:superbubble-complex` iff by repaired `def:superbubble`,
and in that case `G[U] \ (v, u) = weakSuperbubbleComponent G u v`. -/
theorem isWeakSuperbubbleComplex_iff_simplified (G : Digraph V) (u v : V) :
    (IsWeakSuperbubbleComplex G u v ↔ IsWeakSuperbubbleSimplified G u v) ∧
    ∀ U : Set V, IsWeakSuperbubbleComplexWith G u v U →
      inducedDeleteArc G U v u = weakSuperbubbleComponent G u v := by
  refine ⟨⟨?_, ?_⟩, fun U hU => induced_deleteArc_eq_weakSuperbubbleComponent hU⟩
  · -- (⇒) Complex → Simplified
    rintro ⟨U, hU_ae, hU_min⟩
    have hab : IsWeakSuperbubbleSimplifiedAB G u v :=
      (isWeakSuperbubbleComplexAE_iff_simplifiedAB G u v).mp ⟨U, hU_ae⟩
    have hV : U = (weakSuperbubbleComponent G u v).verts :=
      congrArg DigraphSubgraph.verts (induced_deleteArc_eq_weakSuperbubbleComponent_of_ae hU_ae).1
    refine ⟨hab, fun w hw hwu hwv ⟨h1, _⟩ => ?_⟩
    exact hU_min w (hV ▸ hw) hwu hwv
      ((isWeakSuperbubbleComplexAE_iff_simplifiedAB G u w).mpr h1)
  · -- (⇐) Simplified → Complex
    rintro ⟨hab, hmin⟩
    obtain ⟨U, hU_ae⟩ := (isWeakSuperbubbleComplexAE_iff_simplifiedAB G u v).mpr hab
    have hV : U = (weakSuperbubbleComponent G u v).verts :=
      congrArg DigraphSubgraph.verts (induced_deleteArc_eq_weakSuperbubbleComponent_of_ae hU_ae).1
    refine ⟨U, hU_ae, fun w hw hwu hwv hex => ?_⟩
    have h1 : IsWeakSuperbubbleSimplifiedAB G u w :=
      (isWeakSuperbubbleComplexAE_iff_simplifiedAB G u w).mp hex
    have h2 : IsWeakSuperbubbleSimplifiedAB G w v :=
      isWeakSuperbubbleSimplifiedAB_right_of_left hab (hV ▸ hw) hwu hwv h1
    exact hmin w (hV ▸ hw) hwu hwv ⟨h1, h2⟩

/-! ### Entrance and exit uniqueness for weak superbubbles -/

/-- Every vertex `u` is the entrance of at most one weak superbubble `(u, v)`. -/
theorem weakSuperbubble_exit_unique {G : Digraph V} {u v₁ v₂ : V}
    (h1 : IsWeakSuperbubbleSimplified G u v₁) (h2 : IsWeakSuperbubbleSimplified G u v₂) :
    v₁ = v₂ := by
  by_contra hne
  by_cases hv2_in : v₂ ∈ (weakSuperbubbleComponent G u v₁).verts
  · have h21 :=
      isWeakSuperbubbleSimplifiedAB_right_of_left h1.1 hv2_in h2.1.1.symm (Ne.symm hne) h2.1
    exact h1.2 v₂ hv2_in h2.1.1.symm (Ne.symm hne) ⟨h2.1, h21⟩
  · obtain ⟨p₂, hp₂⟩ := h2.1.2.1
    obtain ⟨a, b, hab, ha1, hb1⟩ :=
      exists_crossing_arc_out (weakSuperbubbleComponent G u v₁).verts
        (isDiwalk_of_isDipath hp₂) (Or.inl rfl) hv2_in
    have hnot1 : ¬(weakSuperbubbleComponent G u v₁).Adj a b :=
      fun h => hb1 ((weakSuperbubbleComponent G u v₁).right_mem h)
    have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₂.2.2.2) (a, b) hab
    have hav1 : a = v₁ := (h1.1.2.2.1 a b hadj hnot1).1 ha1
    have hv1_in : v₁ ∈ (weakSuperbubbleComponent G u v₂).verts :=
      Or.inr (Or.inr ⟨p₂, hp₂, hav1 ▸ (mem_of_mem_zip_tail hab).1⟩)
    have h12 := isWeakSuperbubbleSimplifiedAB_right_of_left h2.1 hv1_in h1.1.1.symm hne h1.1
    exact h2.2 v₁ hv1_in h1.1.1.symm hne ⟨h1.1, h12⟩

/-- Symmetrically, every vertex `v` is the exit of at most one weak superbubble `(u, v)`. -/
theorem weakSuperbubble_entrance_unique {G : Digraph V} {u₁ u₂ v : V}
    (h1 : IsWeakSuperbubbleSimplified G u₁ v) (h2 : IsWeakSuperbubbleSimplified G u₂ v) :
    u₁ = u₂ :=
  weakSuperbubble_exit_unique
    ((isWeakSuperbubbleSimplified_reverse_iff G u₁ v).mpr h1)
    ((isWeakSuperbubbleSimplified_reverse_iff G u₂ v).mpr h2)

/-! ### Case-1 discrepancy counterexample & non-degenerate intended-domain witness -/

/-- Connected 2-vertex digraph on `Fin 2` with a single arc `(1, 0)`: demonstrates that literal
`def:superbubble` (without requiring a `u`–`v` path) admits `(0, 1)` even though `1` is not
reachable from `0`, falsifying `thm:superbubble-definition-equivalence`. -/
@[expose] def reverseArcCounterexampleDigraph : Digraph (Fin 2) where
  Adj x y := x = 1 ∧ y = 0

/-- **Counterexample to literal `thm:superbubble-definition-equivalence`
(`main.tex:553-565,611-617`):** In the connected 2-vertex digraph `({0, 1}, {(1, 0)})`, the pair
`(0, 1)` satisfies literal `def:superbubble`, yet fails `def:superbubble-complex` (and
`def:superbubble-original`), since `1` is not reachable from `0`. -/
theorem not_weakSuperbubble_equiv_literal :
    IsWeakSuperbubbleSimplifiedLiteral reverseArcCounterexampleDigraph 0 1 ∧
      ¬IsWeakSuperbubbleComplex reverseArcCounterexampleDigraph 0 1 := by
  let G := reverseArcCounterexampleDigraph
  have hno_path : ∀ p, ¬G.IsDipath 0 1 p := by
    intro p hp
    cases p with
    | nil => simp [Digraph.IsDipath] at hp
    | cons a r =>
      have ha : a = 0 := Option.some.inj hp.2.1
      subst a
      cases r with
      | nil =>
        have h01 : (0 : Fin 2) = 1 := Option.some.inj (by simpa using hp.2.2.1)
        exact absurd h01 (by decide)
      | cons b r' =>
        have hstep : G.Adj 0 b := (List.isChain_cons_cons.mp hp.2.2.2).1
        exact absurd hstep.1 (by decide)
  have hcomp_verts : (weakSuperbubbleComponent G 0 1).verts = {0, 1} := by
    ext w
    simp only [weakSuperbubbleComponent, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ⟨p, hp, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp (hno_path p)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hcomp_adj : ∀ x y, ¬(weakSuperbubbleComponent G 0 1).Adj x y := by
    rintro x y ⟨_, p, hp, _⟩
    exact hno_path p hp
  constructor
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · rintro x y ⟨rfl, rfl⟩ _
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro w c ⟨hc_w, hc_l⟩
      cases c with
      | nil => simp at hc_l
      | cons a r =>
        cases r with
        | nil => simp at hc_l
        | cons b r' =>
          exact hcomp_adj a b (List.isChain_cons_cons.mp hc_w.2.2).1
    · intro w hw h0 h1
      rw [hcomp_verts] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
  · intro hC
    have hAB := (isWeakSuperbubbleComplex_iff_simplified G 0 1).1.mp hC
    obtain ⟨p, hp⟩ := hAB.1.2.1
    exact hno_path p hp

/-- Non-degenerate 4-vertex diamond digraph on `Fin 4` with a back-arc `(3, 0)`:
arcs `(0, 1), (1, 3), (0, 2), (2, 3), (3, 0)`. -/
@[expose] def diamondBackArcDigraph : Digraph (Fin 4) where
  Adj x y :=
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 0)

/-- **Non-degenerate intended-domain witness:** `(0, 3)` is a genuine weak superbubble (with 2
internal vertices `{1, 2}`, 2 parallel paths, and back-arc `(3, 0)` making the ambient graph
strongly connected!) under all three definitions (`def:superbubble-original`,
`def:superbubble-complex`, and repaired `def:superbubble`). -/
theorem weakSuperbubble_diamond_with_backArc_witness :
    IsWeakSuperbubbleOriginal diamondBackArcDigraph 0 3 ∧
    IsWeakSuperbubbleComplex diamondBackArcDigraph 0 3 ∧
    IsWeakSuperbubbleSimplified diamondBackArcDigraph 0 3 := by
  let G := diamondBackArcDigraph
  have hp1 : G.IsDipath 0 3 [0, 1, 3] := ⟨by decide, rfl, rfl, by simp [G, diamondBackArcDigraph]⟩
  have hp2 : G.IsDipath 0 3 [0, 2, 3] := ⟨by decide, rfl, rfl, by simp [G, diamondBackArcDigraph]⟩
  have hcomp_in : ∀ x y,
      ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3)) →
      (weakSuperbubbleComponent G 0 3).Adj x y := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, _, hp1, by simp⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), _, hp1, by simp⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), _, hp2, by simp⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), _, hp2, by simp⟩
  have hno_back : ¬(weakSuperbubbleComponent G 0 3).Adj 3 0 := by
    rintro ⟨_, p, hp, hmem⟩
    obtain ⟨i, hi, h3, h0⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
    have hp0 : p[0]'(by omega) = 0 := by
      cases p with
      | nil => simp at hi
      | cons a r => exact Option.some.inj hp.2.1
    have hinj := List.nodup_iff_injective_getElem.mp hp.1
    have hfin : (⟨i + 1, hi⟩ : Fin p.length) = ⟨0, by omega⟩ := hinj (h0.trans hp0.symm)
    have : i + 1 = 0 := Fin.mk.inj hfin
    omega
  have hstep_lt : ∀ x y : Fin 4, (weakSuperbubbleComponent G 0 3).Adj x y → x.val < y.val := by
    intro x y hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · decide
    · decide
    · decide
    · exact absurd hxy hno_back
  have hS : IsWeakSuperbubbleSimplified G 0 3 := by
    refine ⟨⟨by decide, ⟨_, hp1⟩, ?_, ?_⟩, ?_⟩
    · -- Separability
      intro x y hxy hnot
      rcases hxy with h | h | h | h | ⟨rfl, rfl⟩
      · exact absurd (hcomp_in x y (Or.inl h)) hnot
      · exact absurd (hcomp_in x y (Or.inr (Or.inl h))) hnot
      · exact absurd (hcomp_in x y (Or.inr (Or.inr (Or.inl h)))) hnot
      · exact absurd (hcomp_in x y (Or.inr (Or.inr (Or.inr h)))) hnot
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · -- Acyclicity
      intro v c ⟨hc_w, hc_l⟩
      have hwalk_lt : ∀ (l : List (Fin 4)) (s t : Fin 4),
          IsDiwalk (weakSuperbubbleComponent G 0 3).toDigraph s t l → 2 ≤ l.length →
          s.val < t.val := by
        intro l
        induction l with
        | nil => intro _ _ h _; simp [isDiwalk_iff] at h
        | cons a r ih =>
          intro s t hw hl
          have ha : a = s := Option.some.inj hw.1
          subst a
          cases r with
          | nil => simp at hl
          | cons b r' =>
            have hst := hstep_lt s b (List.isChain_cons_cons.mp hw.2.2).1
            cases r' with
            | nil =>
              have hbt : b = t := Option.some.inj (by simpa using hw.2.1)
              exact hbt ▸ hst
            | cons d r'' =>
              exact lt_trans hst (ih b t ⟨rfl, by simpa using hw.2.1,
                (List.isChain_cons_cons.mp hw.2.2).2⟩ (by simp))
      exact Nat.lt_irrefl v.val (hwalk_lt c v v hc_w hc_l)
    · -- Minimality: any `w ∈ {1, 2}` pulls the opposite branch + back-arc `(3, 0)` into `B₁`!
      intro w _ h0 h3 ⟨h1, _⟩
      have hsep1 := h1.2.2.1
      have hpull : ∀ m : Fin 4, m ≠ w → G.Adj 0 m → G.Adj m 3 → False := by
        intro m hmw h0m hm3
        have h1in : (weakSuperbubbleComponent G 0 w).Adj 0 m := by
          by_contra hnot
          exact h0 ((hsep1 0 m h0m hnot).1 (Or.inl rfl)).symm
        have hm_in : m ∈ (weakSuperbubbleComponent G 0 w).verts :=
          (weakSuperbubbleComponent G 0 w).right_mem h1in
        have h2in : (weakSuperbubbleComponent G 0 w).Adj m 3 := by
          by_contra hnot
          exact hmw ((hsep1 m 3 hm3 hnot).1 hm_in)
        have h3_in : (3 : Fin 4) ∈ (weakSuperbubbleComponent G 0 w).verts :=
          (weakSuperbubbleComponent G 0 w).right_mem h2in
        have h3in : (weakSuperbubbleComponent G 0 w).Adj 3 0 := by
          by_contra hnot
          exact h3 ((hsep1 3 0 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hnot).1 h3_in).symm
        -- `(3, 0)` cannot lie on any simple `0`–`w` dipath!
        obtain ⟨_, p, hp, hmem⟩ := h3in
        obtain ⟨i, hi, _, h0i⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
        have hp0 : p[0]'(by omega) = 0 := by
          cases p with
          | nil => simp at hi
          | cons a r => exact Option.some.inj hp.2.1
        have hinj := List.nodup_iff_injective_getElem.mp hp.1
        have hfin : (⟨i + 1, hi⟩ : Fin p.length) = ⟨0, by omega⟩ := hinj (h0i.trans hp0.symm)
        have : i + 1 = 0 := Fin.mk.inj hfin
        omega
      match w with
      | ⟨0, _⟩ => exact h0 rfl
      | ⟨1, _⟩ =>
        exact hpull 2 (by simp [Fin.ext_iff]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | ⟨2, _⟩ =>
        exact hpull 1 (by simp [Fin.ext_iff]) (Or.inl ⟨rfl, rfl⟩)
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | ⟨3, _⟩ => exact h3 rfl
  have hC := (isWeakSuperbubbleComplex_iff_simplified G 0 3).1.mpr hS
  have hO := (isWeakSuperbubbleOriginal_iff_complex G 0 3).1.mpr hC
  exact ⟨hO, hC, hS⟩

end Proofs

end Papers.arxiv_2605_13074

