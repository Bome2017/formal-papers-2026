module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# r-Dynamic Colorings, Graph Squares, and Regular Degree Bounds

Foundational Lean 4 formalization (under standard Lean axioms) of $r$-dynamic vertex colorings,
the $r$-dynamic chromatic number $\chi_r^d(G)$, the interpolation hierarchy between $\chi(G)$ and
$\chi(G^2)$, regular-graph square equivalences, the claw-free cubic $r = 2$ identity, and the
general $r$-regular degree bounds $r + 1 \le \chi_r^d(G) = \chi(G^2) \le r^2 + 1$.

## Main declarations

- **Dynamic colorings (`IsDynamicColoring`)**: `IsDynamicColoring`, `isDynamicColoring_def`,
  `isDynamicColoring_iff`, `IsDynamicColoring.adj_ne`, `IsDynamicColoring.toColoring`,
  `IsDynamicColoring.comp_injective`, `IsDynamicColoring.mono_left`,
  `isDynamicColoring_comp_iso_iff`, `IsDynamicColoring.induce_of_neighborSet_subset`,
  `isDynamicColoring_iff_forall_connectedComponent`, `isDynamicColoring_iff_finset`,
  `isDynamicColoring_iff_ncard`.
- **$r$-dynamic chromatic number (`DynamicColorable`, `dynamicChromaticNumber`)**:
  `DynamicColorable`, `dynamicChromaticNumberENat`, `dynamicChromaticNumber`,
  `DynamicColorable.mono_right`, `DynamicColorable.mono_left`, `dynamicColorable_of_iso`,
  `dynamicColorable_congr`, `dynamicColorable_iff_forall_connectedComponent`,
  `dynamicChromaticNumberENat_le_of_dynamicColorable`, `dynamicChromaticNumberENat_le_card`,
  `dynamicChromaticNumberENat_ne_top`, `coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat`,
  `dynamicChromaticNumber_le_iff_dynamicColorable`,
  `le_dynamicChromaticNumber_iff_not_dynamicColorable`, `dynamicChromaticNumber_eq_iff`,
  `exists_isDynamicColoring_dynamicChromaticNumber`, `dynamicChromaticNumberENat_congr`,
  `dynamicChromaticNumber_congr`, `degree_min_add_one_le_of_isDynamicColoring`,
  `min_r_degree_add_one_le_dynamicChromaticNumber`.
- **Interpolation hierarchy & graph squares**: `isDynamicColoring_one_iff`,
  `dynamicColorable_one_iff`, `dynamicChromaticNumberENat_one`, `dynamicChromaticNumber_one`,
  `dynamicChromaticNumberENat_mono`, `dynamicChromaticNumber_mono`,
  `isDynamicColoring_of_square_adj_ne`, `dynamicChromaticNumberENat_le_square_chromaticNumber`,
  `isDynamicColoring_iff_square_coloring_of_forall_degree_le`,
  `dynamicChromaticNumberENat_eq_square_chromaticNumber_of_forall_degree_le`,
  `dynamicChromaticNumberENat_maxDegree_eq_square_chromaticNumber`,
  `dynamicChromaticNumber_maxDegree_eq_square_chromaticNumber`,
  `dynamicChromaticNumberENat_hierarchy`, `dynamicChromaticNumber_hierarchy`.
- **Regular square equivalence & claw-free cubic $r = 2$**:
  `IsRegularOfDegree.isDynamicColoring_iff_square`,
  `IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber`,
  `IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber`,
  `isDynamicColoring_two_iff_of_isClawFree_of_isRegularOfDegree_three`,
  `dynamicChromaticNumberENat_two_of_isClawFree_of_isRegularOfDegree_three`,
  `dynamicChromaticNumber_two_of_isClawFree_of_isRegularOfDegree_three`.
- **General $r$-regular bounds & witnesses**: `degree_square_le_of_forall_degree_le`,
  `maxDegree_square_le_of_forall_degree_le`, `square_chromaticNumber_le_of_forall_degree_le`,
  `IsRegularOfDegree.dynamicChromaticNumber_le`,
  `IsRegularOfDegree.add_one_le_dynamicChromaticNumber`,
  `IsRegularOfDegree.dynamicChromaticNumber_bounds`,
  `IsRegularOfDegree.dynamicChromaticNumber_three_bounds`, and concrete checks on
  `completeGraph (Fin 4)` and `pathGraph 3`.

## Source correspondence

Corresponds to `sections/intro.tex` and `sections/remarks.tex`:
- `sections/intro.tex` lines 8–15: `IsDynamicColoring`, `DynamicColorable`,
  `dynamicChromaticNumberENat`, `dynamicChromaticNumber`.
- `sections/intro.tex` lines 25–31: `dynamicChromaticNumberENat_one`,
  `dynamicChromaticNumberENat_mono`,
  `dynamicChromaticNumberENat_maxDegree_eq_square_chromaticNumber`,
  `dynamicChromaticNumberENat_hierarchy`, `dynamicChromaticNumber_hierarchy`.
- `sections/intro.tex` lines 32–35 & `sections/remarks.tex`
  lines 9–11: `IsRegularOfDegree.isDynamicColoring_iff_square`,
  `IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber`,
  `IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber`.
- `sections/intro.tex` lines 125–129:
  `isDynamicColoring_two_iff_of_isClawFree_of_isRegularOfDegree_three`,
  `dynamicChromaticNumberENat_two_of_isClawFree_of_isRegularOfDegree_three`,
  `dynamicChromaticNumber_two_of_isClawFree_of_isRegularOfDegree_three`.
- `sections/remarks.tex` lines 9–19: `degree_square_le_of_forall_degree_le`,
  `IsRegularOfDegree.dynamicChromaticNumber_le`,
  `IsRegularOfDegree.add_one_le_dynamicChromaticNumber`,
  `IsRegularOfDegree.dynamicChromaticNumber_bounds`,
  `IsRegularOfDegree.dynamicChromaticNumber_three_bounds`.

## Formalization Notes

In `sections/intro.tex` (`\label{eq:regular-square}`, lines 32–34), the sentence reads "if $G$ is
$d$-regular, then $\chi_r^d(G) = \chi(G^2)$", using $d$ for the regularity degree while keeping
$r$ as the dynamic parameter; `sections/abstract.tex` (line 7) and `sections/remarks.tex`
(lines 9–11) state the identity in the intended $r$-regular form $\chi_r^d(G) = \chi(G^2)$.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph

/-! ### 1. Dynamic Colorings -/

section IsDynamicColoring

variable {V W α β : Type*}

/-- An **$r$-dynamic coloring** of a simple graph `G` is a proper coloring `c : V → α` such that
every vertex `v` sees at least `min r (G.neighborSet v).encard` distinct colors in its
neighborhood. -/
def IsDynamicColoring (G : SimpleGraph V) (r : ℕ) (c : V → α) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
    ∀ v : V, min (r : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard

/-- Definitional expansion of `IsDynamicColoring`. -/
theorem isDynamicColoring_def (G : SimpleGraph V) (r : ℕ) (c : V → α) :
    IsDynamicColoring G r c =
      ((∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
        ∀ v : V, min (r : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard) :=
  rfl

/-- Logical characterization of `IsDynamicColoring`. -/
@[grind =]
lemma isDynamicColoring_iff (G : SimpleGraph V) (r : ℕ) (c : V → α) :
    IsDynamicColoring G r c ↔
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
        ∀ v : V, min (r : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard :=
  Iff.rfl

/-- Adjacent vertices receive distinct colors in any `r`-dynamic coloring. -/
lemma IsDynamicColoring.adj_ne {G : SimpleGraph V} {r : ℕ} {c : V → α}
    (hc : IsDynamicColoring G r c) {u v : V} (h : G.Adj u v) : c u ≠ c v :=
  hc.1 h

/-- Every `r`-dynamic coloring yields a proper coloring `G.Coloring α`. -/
def IsDynamicColoring.toColoring {G : SimpleGraph V} {r : ℕ} {c : V → α}
    (hc : IsDynamicColoring G r c) : G.Coloring α :=
  Coloring.mk c fun hadj ↦ hc.adj_ne hadj

/-- Definitional unfolding of `IsDynamicColoring.toColoring`. -/
theorem IsDynamicColoring.toColoring_def {G : SimpleGraph V} {r : ℕ} {c : V → α}
    (hc : IsDynamicColoring G r c) :
    hc.toColoring = Coloring.mk c fun hadj ↦ hc.adj_ne hadj :=
  rfl

@[simp, grind =]
lemma IsDynamicColoring.toColoring_apply {G : SimpleGraph V} {r : ℕ} {c : V → α}
    (hc : IsDynamicColoring G r c) (v : V) : hc.toColoring v = c v :=
  rfl

/-- An `r`-dynamic coloring with `Fin k` witnesses `G.Colorable k`. -/
lemma IsDynamicColoring.colorable {G : SimpleGraph V} {r k : ℕ} {c : V → Fin k}
    (hc : IsDynamicColoring G r c) : G.Colorable k :=
  ⟨hc.toColoring⟩

/-- Every injective map `c : V → α` is an `r`-dynamic coloring of `G` for any `r`. -/
lemma IsDynamicColoring.of_injective (G : SimpleGraph V) (r : ℕ) {c : V → α}
    (hinj : Function.Injective c) : IsDynamicColoring G r c :=
  ⟨fun _ _ h ↦ hinj.ne h.ne, fun v ↦ by
    rw [hinj.encard_image]
    exact min_le_right _ _⟩

/-- Post-composing an `r`-dynamic coloring with an injective map yields an `r`-dynamic
coloring. -/
lemma IsDynamicColoring.comp_injective {G : SimpleGraph V} {r : ℕ} {c : V → α}
    (hc : IsDynamicColoring G r c) {f : α → β} (hf : Function.Injective f) :
    IsDynamicColoring G r (f ∘ c) :=
  ⟨fun _ _ h ↦ hf.ne (hc.adj_ne h), fun v ↦ by
    rw [Set.image_comp, hf.encard_image]
    exact hc.2 v⟩

/-- Decreasing `r` preserves `r`-dynamic colorings. -/
lemma IsDynamicColoring.mono_left {G : SimpleGraph V} {r₁ r₂ : ℕ} {c : V → α}
    (h : r₁ ≤ r₂) (hc : IsDynamicColoring G r₂ c) : IsDynamicColoring G r₁ c :=
  ⟨hc.1, fun v ↦ (min_le_min_right _ (ENat.natCast_le_natCast.mpr h)).trans (hc.2 v)⟩

private lemma isDynamicColoring_comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} {c : W → α} (hc : IsDynamicColoring H r c) :
    IsDynamicColoring G r (c ∘ e) := by
  refine ⟨fun u v hadj ↦ hc.adj_ne (e.map_adj_iff.mpr hadj), fun v ↦ ?_⟩
  have hN : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    refine ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  have h1 : (G.neighborSet v).encard = (H.neighborSet (e v)).encard := by
    rw [← e.injective.encard_image, hN]
  have h2 : (c ∘ e) '' G.neighborSet v = c '' H.neighborSet (e v) := by
    rw [Set.image_comp, hN]
  rw [h1, h2]
  exact hc.2 (e v)

/-- Graph isomorphisms transport `r`-dynamic colorings. -/
theorem isDynamicColoring_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} {c : W → α} :
    IsDynamicColoring G r (c ∘ e) ↔ IsDynamicColoring H r c := by
  refine ⟨fun h ↦ ?_, isDynamicColoring_comp_iso e⟩
  have heq : (c ∘ e) ∘ e.symm = c := by
    ext w
    simp
  rw [← heq]
  exact isDynamicColoring_comp_iso e.symm h

/-- Restricting an `r`-dynamic coloring to a neighbor-closed vertex subset `S` gives an
`r`-dynamic coloring of `G.induce S`. -/
theorem IsDynamicColoring.induce_of_neighborSet_subset {G : SimpleGraph V} {r : ℕ}
    {c : V → α} (hc : IsDynamicColoring G r c) {S : Set V}
    (hS : ∀ v ∈ S, G.neighborSet v ⊆ S) :
    IsDynamicColoring (G.induce S) r (c ∘ Subtype.val) := by
  refine ⟨fun u v hadj ↦ hc.adj_ne hadj, fun v ↦ ?_⟩
  have hN : Subtype.val '' (G.induce S).neighborSet v = G.neighborSet v.1 := by
    ext w
    refine ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ hu, fun hw ↦ ⟨⟨w, hS v.1 v.2 hw⟩, hw, rfl⟩⟩
  have h1 : ((G.induce S).neighborSet v).encard = (G.neighborSet v.1).encard := by
    rw [← Subtype.val_injective.encard_image, hN]
  have h2 : (c ∘ Subtype.val) '' (G.induce S).neighborSet v = c '' G.neighborSet v.1 := by
    rw [Set.image_comp, hN]
  rw [h1, h2]
  exact hc.2 v.1

/-- A coloring of `G` is `r`-dynamic if and only if its restriction to each connected component
is `r`-dynamic. -/
theorem isDynamicColoring_iff_forall_connectedComponent {G : SimpleGraph V} {r : ℕ}
    {c : V → α} :
    IsDynamicColoring G r c ↔
      ∀ C : G.ConnectedComponent, IsDynamicColoring C.toSimpleGraph r (fun v ↦ c v.1) := by
  refine ⟨fun hc C ↦ hc.induce_of_neighborSet_subset fun v hv w hw ↦
      C.mem_supp_of_adj_mem_supp hv hw, fun hC ↦ ⟨fun u v hadj ↦ ?_, fun v ↦ ?_⟩⟩
  · let C := G.connectedComponentMk u
    have hu : u ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hadj
    exact (hC C).adj_ne (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj
  · let C := G.connectedComponentMk v
    have hv : v ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
    have hN : Subtype.val '' C.toSimpleGraph.neighborSet ⟨v, hv⟩ = G.neighborSet v := by
      ext w
      refine ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ hu,
        fun hw ↦ ⟨⟨w, C.mem_supp_of_adj_mem_supp hv hw⟩, hw, rfl⟩⟩
    have h1 : (C.toSimpleGraph.neighborSet ⟨v, hv⟩).encard = (G.neighborSet v).encard := by
      rw [← Subtype.val_injective.encard_image, hN]
    have h2 : (fun u : C ↦ c u.1) '' C.toSimpleGraph.neighborSet ⟨v, hv⟩ =
        c '' G.neighborSet v := by
      change (c ∘ Subtype.val) '' C.toSimpleGraph.neighborSet ⟨v, hv⟩ = c '' G.neighborSet v
      rw [Set.image_comp, hN]
    rw [← h1, ← h2]
    exact (hC C).2 ⟨v, hv⟩

private lemma natCast_min_enat (a b : ℕ) :
    ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) :=
  (Monotone.map_min fun _ _ h ↦ ENat.natCast_le_natCast.mpr h).symm

/-- Finite-neighborhood (`Finset`) characterization of `IsDynamicColoring`. -/
theorem isDynamicColoring_iff_finset {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq α]
    {r : ℕ} {c : V → α} :
    IsDynamicColoring G r c ↔
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
        ∀ v : V, min r (G.degree v) ≤ ((G.neighborFinset v).image c).card := by
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have him : (c '' G.neighborSet v) = (((G.neighborFinset v).image c : Finset α) : Set α) := by
    rw [Finset.coe_image, G.coe_neighborFinset v]
  rw [G.encard_neighborSet v, him, Set.encard_coe_eq_coe_finsetCard, ← natCast_min_enat,
    ENat.natCast_le_natCast]

/-- Locally finite `Set.ncard` characterization of `IsDynamicColoring`. -/
theorem isDynamicColoring_iff_ncard {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    {c : V → α} :
    IsDynamicColoring G r c ↔
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
        ∀ v : V, min r (G.degree v) ≤ (c '' G.neighborSet v).ncard := by
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hfin : (c '' G.neighborSet v).Finite := (Set.toFinite (G.neighborSet v)).image c
  rw [G.encard_neighborSet v, ← hfin.cast_ncard_eq, ← natCast_min_enat, ENat.natCast_le_natCast]

end IsDynamicColoring

/-! ### 2. Dynamic Colorability and the $r$-Dynamic Chromatic Number -/

section DynamicChromaticNumber

variable {V W : Type*}

/-- A graph `G` is **`(r, k)`-dynamic colorable** if it admits an `r`-dynamic coloring with `Fin k`
colors. -/
def DynamicColorable (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsDynamicColoring G r c

/-- Definitional expansion of `DynamicColorable`. -/
theorem dynamicColorable_def (G : SimpleGraph V) (r k : ℕ) :
    DynamicColorable G r k = ∃ c : V → Fin k, IsDynamicColoring G r c :=
  rfl

/-- Logical characterization of `DynamicColorable`. -/
@[grind =]
lemma dynamicColorable_iff (G : SimpleGraph V) (r k : ℕ) :
    DynamicColorable G r k ↔ ∃ c : V → Fin k, IsDynamicColoring G r c :=
  Iff.rfl

/-- Increasing the number of colors preserves `DynamicColorable`. -/
lemma DynamicColorable.mono_right {G : SimpleGraph V} {r k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hc : DynamicColorable G r k₁) : DynamicColorable G r k₂ :=
  let ⟨c, hc⟩ := hc; ⟨Fin.castLE h ∘ c, hc.comp_injective (Fin.castLE_injective h)⟩

/-- Decreasing `r` preserves `DynamicColorable`. -/
lemma DynamicColorable.mono_left {G : SimpleGraph V} {r₁ r₂ k : ℕ} (h : r₁ ≤ r₂)
    (hc : DynamicColorable G r₂ k) : DynamicColorable G r₁ k :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.mono_left h⟩

/-- Dynamic colorability implies ordinary colorability. -/
lemma DynamicColorable.colorable {G : SimpleGraph V} {r k : ℕ}
    (hc : DynamicColorable G r k) : G.Colorable k :=
  let ⟨_, hc⟩ := hc; hc.colorable

/-- Every graph on an empty vertex type is `(r, k)`-dynamic colorable. -/
lemma DynamicColorable.of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r k : ℕ) :
    DynamicColorable G r k :=
  ⟨isEmptyElim, fun u ↦ isEmptyElim u, fun v ↦ isEmptyElim v⟩

/-- `DynamicColorable G r 0` holds if and only if `V` is empty. -/
@[simp]
lemma dynamicColorable_zero_iff (G : SimpleGraph V) (r : ℕ) :
    DynamicColorable G r 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩, fun _ ↦ DynamicColorable.of_isEmpty G r 0⟩

/-- Graph isomorphisms preserve `DynamicColorable`. -/
lemma dynamicColorable_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r k : ℕ} (hc : DynamicColorable G r k) : DynamicColorable H r k :=
  let ⟨c, hc⟩ := hc
  ⟨c ∘ e.symm, (isDynamicColoring_comp_iso_iff e.symm).mpr hc⟩

/-- Graph isomorphisms induce an equivalence of `DynamicColorable`. -/
theorem dynamicColorable_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r k : ℕ) : DynamicColorable G r k ↔ DynamicColorable H r k :=
  ⟨dynamicColorable_of_iso e, dynamicColorable_of_iso e.symm⟩

/-- A graph `G` is `(r, k)`-dynamic colorable if and only if each of its connected components is
`(r, k)`-dynamic colorable. -/
theorem dynamicColorable_iff_forall_connectedComponent (G : SimpleGraph V) (r k : ℕ) :
    DynamicColorable G r k ↔
      ∀ C : G.ConnectedComponent, DynamicColorable C.toSimpleGraph r k := by
  classical
  refine ⟨fun ⟨c, hc⟩ C ↦
    ⟨fun v ↦ c v.1, isDynamicColoring_iff_forall_connectedComponent.mp hc C⟩, fun h ↦ ?_⟩
  let f : (C : G.ConnectedComponent) → C → Fin k := fun C ↦ (h C).choose
  have hf : ∀ C, IsDynamicColoring C.toSimpleGraph r (f C) := fun C ↦ (h C).choose_spec
  let c : V → Fin k := fun v ↦ f (G.connectedComponentMk v) ⟨v, rfl⟩
  refine ⟨c, isDynamicColoring_iff_forall_connectedComponent.mpr fun C ↦ ?_⟩
  have heq : (fun v : C ↦ c v.1) = f C := by
    funext ⟨v, hv⟩
    change f (G.connectedComponentMk v) ⟨v, rfl⟩ = f C ⟨v, hv⟩
    cases hv
    rfl
  rw [heq]
  exact hf C

/-- The extended-natural **$r$-dynamic chromatic number** $\chi_r^d(G) \in \mathbb{N}_\infty$. -/
noncomputable def dynamicChromaticNumberENat (G : SimpleGraph V) (r : ℕ) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (DynamicColorable G r), (n : ℕ∞)

/-- The natural-valued **$r$-dynamic chromatic number** $\chi_r^d(G) \in \mathbb{N}$, defined as
`(dynamicChromaticNumberENat G r).toNat`. -/
noncomputable def dynamicChromaticNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  (dynamicChromaticNumberENat G r).toNat

/-- Definitional expansion of `dynamicChromaticNumberENat`. -/
theorem dynamicChromaticNumberENat_def (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumberENat G r = ⨅ n ∈ Set.ofPred (DynamicColorable G r), (n : ℕ∞) :=
  rfl

/-- Definitional expansion of `dynamicChromaticNumber`. -/
theorem dynamicChromaticNumber_def (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumber G r = (dynamicChromaticNumberENat G r).toNat :=
  rfl

/-- Upper bound on `dynamicChromaticNumberENat` from an explicit `(r, k)`-dynamic colorability
witness. -/
lemma dynamicChromaticNumberENat_le_of_dynamicColorable {G : SimpleGraph V} {r k : ℕ}
    (hc : DynamicColorable G r k) : dynamicChromaticNumberENat G r ≤ k :=
  iInf₂_le k hc

/-- Exact characterization of `dynamicChromaticNumberENat G r ≤ k`. -/
theorem dynamicChromaticNumberENat_le_iff_dynamicColorable (G : SimpleGraph V) (r k : ℕ) :
    dynamicChromaticNumberENat G r ≤ (k : ℕ∞) ↔ DynamicColorable G r k := by
  refine ⟨fun hk ↦ ?_, dynamicChromaticNumberENat_le_of_dynamicColorable⟩
  let S : Set ℕ := {n | DynamicColorable G r n}
  have hne : S.Nonempty := by
    by_contra hempty
    have htop : dynamicChromaticNumberENat G r = ⊤ := by
      simp only [dynamicChromaticNumberENat_def, iInf_eq_top, Set.mem_ofPred_eq]
      intro n hn
      exact False.elim (hempty ⟨n, hn⟩)
    rw [htop] at hk
    exact ENat.natCast_ne_top k (top_le_iff.mp hk)
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have heq : dynamicChromaticNumberENat G r = ((sInf S : ℕ) : ℕ∞) := le_antisymm
    (dynamicChromaticNumberENat_le_of_dynamicColorable hmem)
    (by
      rw [dynamicChromaticNumberENat_def]
      exact le_iInf₂ fun n hn ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hn))
  rw [heq, ENat.natCast_le_natCast] at hk
  exact hmem.mono_right hk

/-- Lower-bound characterization for `dynamicChromaticNumberENat`. -/
theorem le_dynamicChromaticNumberENat_iff (G : SimpleGraph V) (r k : ℕ) :
    (k : ℕ∞) ≤ dynamicChromaticNumberENat G r ↔ ∀ m, DynamicColorable G r m → k ≤ m := by
  simp [dynamicChromaticNumberENat_def]

/-- For a finite graph on `Fintype V`, `dynamicChromaticNumberENat G r ≤ Fintype.card V`. -/
lemma dynamicChromaticNumberENat_le_card [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumberENat G r ≤ Fintype.card V :=
  dynamicChromaticNumberENat_le_of_dynamicColorable
    ⟨Fintype.equivFin V, IsDynamicColoring.of_injective G r (Fintype.equivFin V).injective⟩

/-- Every finite graph has finite `r`-dynamic chromatic number. -/
lemma dynamicChromaticNumberENat_ne_top [Finite V] (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumberENat G r ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (dynamicChromaticNumberENat_le_card G r)

/-- Casting `dynamicChromaticNumber G r` to `ℕ∞` recovers `dynamicChromaticNumberENat G r` on
finite graphs. -/
lemma coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat [Finite V]
    (G : SimpleGraph V) (r : ℕ) :
    (dynamicChromaticNumber G r : ℕ∞) = dynamicChromaticNumberENat G r :=
  ENat.natCast_toNat (dynamicChromaticNumberENat_ne_top G r)

/-- Characterization of `dynamicChromaticNumber G r ≤ k` for finite graphs. -/
theorem dynamicChromaticNumber_le_iff_dynamicColorable [Finite V] (G : SimpleGraph V)
    (r k : ℕ) : dynamicChromaticNumber G r ≤ k ↔ DynamicColorable G r k := by
  rw [← ENat.natCast_le_natCast, coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat,
    dynamicChromaticNumberENat_le_iff_dynamicColorable]

/-- Characterization of `k + 1 ≤ dynamicChromaticNumber G r` via non-colorability. -/
theorem le_dynamicChromaticNumber_iff_not_dynamicColorable [Finite V] (G : SimpleGraph V)
    (r k : ℕ) : k + 1 ≤ dynamicChromaticNumber G r ↔ ¬ DynamicColorable G r k := by
  rw [← not_lt, Nat.lt_succ_iff, dynamicChromaticNumber_le_iff_dynamicColorable]

/-- Strict inequality characterization `k < dynamicChromaticNumber G r`. -/
theorem lt_dynamicChromaticNumber_iff_not_dynamicColorable [Finite V] (G : SimpleGraph V)
    (r k : ℕ) : k < dynamicChromaticNumber G r ↔ ¬ DynamicColorable G r k :=
  le_dynamicChromaticNumber_iff_not_dynamicColorable G r k

/-- Exact characterization of `dynamicChromaticNumber G r = k + 1` for finite graphs. -/
theorem dynamicChromaticNumber_eq_iff [Finite V] (G : SimpleGraph V) (r k : ℕ) :
    dynamicChromaticNumber G r = k + 1 ↔
      DynamicColorable G r (k + 1) ∧ ¬ DynamicColorable G r k := by
  rw [le_antisymm_iff, and_comm, dynamicChromaticNumber_le_iff_dynamicColorable,
    le_dynamicChromaticNumber_iff_not_dynamicColorable, and_comm]

/-- `dynamicChromaticNumber G r = 0` holds if and only if `V` is empty. -/
@[simp]
theorem dynamicChromaticNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumber G r = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, dynamicChromaticNumber_le_iff_dynamicColorable, dynamicColorable_zero_iff]

/-- Every finite graph admits an optimal `r`-dynamic coloring with `dynamicChromaticNumber G r`
colors. -/
theorem exists_isDynamicColoring_dynamicChromaticNumber [Finite V] (G : SimpleGraph V)
    (r : ℕ) : ∃ c : V → Fin (dynamicChromaticNumber G r), IsDynamicColoring G r c :=
  (dynamicChromaticNumber_le_iff_dynamicColorable G r _).mp le_rfl

/-- For a finite graph on `Fintype V`, `dynamicChromaticNumber G r ≤ Fintype.card V`. -/
lemma dynamicChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumber G r ≤ Fintype.card V := by
  rw [← ENat.natCast_le_natCast, coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat]
  exact dynamicChromaticNumberENat_le_card G r

/-- Graph isomorphisms preserve `dynamicChromaticNumberENat`. -/
theorem dynamicChromaticNumberENat_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    dynamicChromaticNumberENat G r = dynamicChromaticNumberENat H r := by
  simp only [dynamicChromaticNumberENat_def]
  exact iInf_congr fun k ↦ iInf_congr_Prop (dynamicColorable_congr e r k) fun _ ↦ rfl

/-- Graph isomorphisms preserve `dynamicChromaticNumber`. -/
theorem dynamicChromaticNumber_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    dynamicChromaticNumber G r = dynamicChromaticNumber H r := by
  rw [dynamicChromaticNumber_def, dynamicChromaticNumber_def, dynamicChromaticNumberENat_congr e r]

/-- The ordinary chromatic number never exceeds `dynamicChromaticNumberENat G r`. -/
lemma chromaticNumber_le_dynamicChromaticNumberENat (G : SimpleGraph V) (r : ℕ) :
    G.chromaticNumber ≤ dynamicChromaticNumberENat G r := by
  rw [dynamicChromaticNumberENat_def]
  exact le_iInf₂ fun _ hc ↦ hc.colorable.chromaticNumber_le

/-- In any `r`-dynamic coloring of a locally finite graph with `Fin k`, a vertex `v` forces
`min r (G.degree v) + 1 ≤ k`. -/
theorem degree_min_add_one_le_of_isDynamicColoring {G : SimpleGraph V} [G.LocallyFinite]
    {r k : ℕ} {c : V → Fin k} (hc : IsDynamicColoring G r c) (v : V) :
    min r (G.degree v) + 1 ≤ k := by
  classical
  have hdyn := (isDynamicColoring_iff_finset.mp hc).2 v
  have hnot : c v ∉ (G.neighborFinset v).image c := by
    rintro hmem
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hmem
    exact hc.adj_ne ((G.mem_neighborFinset v w).mp hw) hcw.symm
  calc min r (G.degree v) + 1
      ≤ ((G.neighborFinset v).image c).card + 1 := Nat.add_le_add_right hdyn 1
    _ = (insert (c v) ((G.neighborFinset v).image c)).card :=
        (Finset.card_insert_of_notMem hnot).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

/-- Lower bound from a single vertex degree: `min r (G.degree v) + 1 ≤ dynamicChromaticNumber G r`
for every vertex `v` of a finite locally finite graph `G`. -/
theorem min_r_degree_add_one_le_dynamicChromaticNumber [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (r : ℕ) (v : V) :
    min r (G.degree v) + 1 ≤ dynamicChromaticNumber G r := by
  obtain ⟨_, hc⟩ := exists_isDynamicColoring_dynamicChromaticNumber G r
  exact degree_min_add_one_le_of_isDynamicColoring hc v

end DynamicChromaticNumber

/-! ### 3. Interpolation Hierarchy and Graph Squares -/

section HierarchyAndSquare

variable {V α : Type*}

/-- A `1`-dynamic coloring is precisely a proper coloring of `G`. -/
theorem isDynamicColoring_one_iff (G : SimpleGraph V) (c : V → α) :
    IsDynamicColoring G 1 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  refine ⟨fun hc ↦ hc.1, fun hprop ↦ ⟨hprop, fun v ↦ ?_⟩⟩
  rcases (G.neighborSet v).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · simp [hemp]
  · calc min (1 : ℕ∞) (G.neighborSet v).encard
        ≤ 1 := min_le_left _ _
      _ = ({c w} : Set α).encard := (Set.encard_singleton (c w)).symm
      _ ≤ (c '' G.neighborSet v).encard :=
          Set.encard_le_encard (Set.singleton_subset_iff.mpr ⟨w, hw, rfl⟩)

/-- `1`-dynamic colorability coincides with ordinary colorability. -/
theorem dynamicColorable_one_iff (G : SimpleGraph V) (k : ℕ) :
    DynamicColorable G 1 k ↔ G.Colorable k := by
  refine ⟨fun hc ↦ hc.colorable, fun ⟨C⟩ ↦ ⟨C, (isDynamicColoring_one_iff G C).mpr ?_⟩⟩
  intro u v hadj
  exact C.valid hadj

/-- $\chi_1^d(G) = \chi(G)$ in `ℕ∞` for every simple graph `G`. -/
@[simp]
theorem dynamicChromaticNumberENat_one (G : SimpleGraph V) :
    dynamicChromaticNumberENat G 1 = G.chromaticNumber := by
  simp only [dynamicChromaticNumberENat_def, SimpleGraph.chromaticNumber]
  exact iInf_congr fun k ↦ iInf_congr_Prop (dynamicColorable_one_iff G k) fun _ ↦ rfl

/-- $\chi_1^d(G) = \chi(G)$ in `ℕ` for every simple graph `G`. -/
@[simp]
theorem dynamicChromaticNumber_one (G : SimpleGraph V) :
    dynamicChromaticNumber G 1 = G.chromaticNumber.toNat := by
  rw [dynamicChromaticNumber_def, dynamicChromaticNumberENat_one]

/-- Coercion of `dynamicChromaticNumber G 1` to `ℕ∞` equals `G.chromaticNumber` for finite
graphs. -/
theorem coe_dynamicChromaticNumber_one [Finite V] (G : SimpleGraph V) :
    (dynamicChromaticNumber G 1 : ℕ∞) = G.chromaticNumber := by
  rw [coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat, dynamicChromaticNumberENat_one]

/-- Monotonicity of `dynamicChromaticNumberENat G r` in `r`. -/
theorem dynamicChromaticNumberENat_mono (G : SimpleGraph V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    dynamicChromaticNumberENat G r₁ ≤ dynamicChromaticNumberENat G r₂ := by
  rw [dynamicChromaticNumberENat_def]
  exact le_iInf₂ fun k hk ↦ dynamicChromaticNumberENat_le_of_dynamicColorable (hk.mono_left h)

/-- Monotonicity of `dynamicChromaticNumber G r` in `r` for finite graphs. -/
theorem dynamicChromaticNumber_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : dynamicChromaticNumber G r₁ ≤ dynamicChromaticNumber G r₂ := by
  rw [dynamicChromaticNumber_def, dynamicChromaticNumber_def]
  exact ENat.toNat_le_toNat (dynamicChromaticNumberENat_mono G h)
    (dynamicChromaticNumberENat_ne_top G r₂)

/-- Every proper coloring of `G.square` is an `r`-dynamic coloring of `G` for all `r : ℕ`. -/
theorem isDynamicColoring_of_square_adj_ne {G : SimpleGraph V} {r : ℕ} {c : V → α}
    (hc : ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v) : IsDynamicColoring G r c := by
  refine ⟨fun u v hadj ↦ hc (G.le_square hadj), fun v ↦ ?_⟩
  have hinj : Set.InjOn c (G.neighborSet v) := by
    intro x hx y hy hxy
    by_contra hne
    exact hc ((square_adj_iff G x y).mpr ⟨hne, Or.inr ⟨v, hx.symm, hy⟩⟩) hxy
  rw [hinj.encard_image]
  exact min_le_right _ _

/-- Every `k`-coloring of `G.square` yields an `(r, k)`-dynamic coloring of `G`. -/
theorem dynamicColorable_of_square_colorable {G : SimpleGraph V} {r k : ℕ}
    (hc : G.square.Colorable k) : DynamicColorable G r k :=
  let ⟨C⟩ := hc; ⟨C, isDynamicColoring_of_square_adj_ne fun _ _ h ↦ C.valid h⟩

/-- $\chi_r^d(G) \le \chi(G^2)$ in `ℕ∞` for every simple graph `G` and every `r : ℕ`. -/
theorem dynamicChromaticNumberENat_le_square_chromaticNumber (G : SimpleGraph V) (r : ℕ) :
    dynamicChromaticNumberENat G r ≤ G.square.chromaticNumber := by
  rw [SimpleGraph.chromaticNumber]
  exact le_iInf₂ fun _ hc ↦
    dynamicChromaticNumberENat_le_of_dynamicColorable (dynamicColorable_of_square_colorable hc)

/-- $\chi_r^d(G) \le \chi(G^2)$ in `ℕ` for every finite simple graph `G`. -/
theorem dynamicChromaticNumber_le_square_chromaticNumber [Finite V] (G : SimpleGraph V)
    (r : ℕ) : dynamicChromaticNumber G r ≤ G.square.chromaticNumber.toNat := by
  cases nonempty_fintype V
  exact ENat.toNat_le_toNat (dynamicChromaticNumberENat_le_square_chromaticNumber G r)
    (lt_of_le_of_lt G.square.chromaticNumber_le_card (ENat.natCast_lt_top _)).ne

/-- When every vertex has neighbor-set cardinality at most `r` in `ℕ∞`, `r`-dynamic colorings of
`G` coincide with proper colorings of `G.square`. -/
theorem isDynamicColoring_iff_square_coloring_of_forall_encard_le {G : SimpleGraph V} {r : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ (r : ℕ∞)) (c : V → α) :
    IsDynamicColoring G r c ↔ ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v := by
  refine ⟨fun hc u v hadj ↦ ?_, isDynamicColoring_of_square_adj_ne⟩
  rcases (square_adj_iff G u v).mp hadj with ⟨hne, h1 | ⟨w, huw, hwv⟩⟩
  · exact hc.adj_ne h1
  · have hfin : (G.neighborSet w).Finite := Set.finite_of_encard_le_coe (hdeg w)
    have hge := hc.2 w
    rw [min_eq_right (hdeg w)] at hge
    have heq : (c '' G.neighborSet w).encard = (G.neighborSet w).encard :=
      le_antisymm (Set.encard_image_le c (G.neighborSet w)) hge
    exact fun hcu ↦ hne ((hfin.injOn_of_encard_image_eq heq) huw.symm hwv hcu)

/-- When every vertex of a locally finite graph `G` has degree at most `r`, `r`-dynamic colorings
of `G` coincide with proper colorings of `G.square`. -/
theorem isDynamicColoring_iff_square_coloring_of_forall_degree_le {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) (c : V → α) :
    IsDynamicColoring G r c ↔ ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v :=
  isDynamicColoring_iff_square_coloring_of_forall_encard_le
    (fun v ↦ by simpa [G.encard_neighborSet v] using ENat.natCast_le_natCast.mpr (hdeg v)) c

/-- When every vertex of a locally finite graph `G` has degree at most `r`, `(r, k)`-dynamic
colorability coincides with `k`-colorability of `G.square`. -/
theorem dynamicColorable_iff_square_colorable_of_forall_degree_le {G : SimpleGraph V}
    [G.LocallyFinite] {r k : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) :
    DynamicColorable G r k ↔ G.square.Colorable k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun hadj ↦ ?_⟩, dynamicColorable_of_square_colorable⟩
  exact (isDynamicColoring_iff_square_coloring_of_forall_degree_le hdeg c).mp hc hadj

/-- When every vertex of a locally finite graph `G` has degree at most `r`,
`dynamicChromaticNumberENat G r = G.square.chromaticNumber`. -/
theorem dynamicChromaticNumberENat_eq_square_chromaticNumber_of_forall_degree_le
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) :
    dynamicChromaticNumberENat G r = G.square.chromaticNumber := by
  simp only [dynamicChromaticNumberENat_def, SimpleGraph.chromaticNumber]
  exact iInf_congr fun k ↦ iInf_congr_Prop
    (dynamicColorable_iff_square_colorable_of_forall_degree_le hdeg) fun _ ↦ rfl

/-- When every vertex of a locally finite graph `G` has degree at most `r`,
`dynamicChromaticNumber G r = G.square.chromaticNumber.toNat`. -/
theorem dynamicChromaticNumber_eq_square_chromaticNumber_of_forall_degree_le
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) :
    dynamicChromaticNumber G r = G.square.chromaticNumber.toNat := by
  rw [dynamicChromaticNumber_def,
    dynamicChromaticNumberENat_eq_square_chromaticNumber_of_forall_degree_le hdeg]

/-- For every finite graph `G` (including `G = ⊥` and empty `V`),
$\chi_{\Delta(G)}^d(G) = \chi(G^2)$ in `ℕ∞`. -/
theorem dynamicChromaticNumberENat_maxDegree_eq_square_chromaticNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    dynamicChromaticNumberENat G G.maxDegree = G.square.chromaticNumber :=
  dynamicChromaticNumberENat_eq_square_chromaticNumber_of_forall_degree_le G.degree_le_maxDegree

/-- For every finite graph `G`, $\chi_{\Delta(G)}^d(G) = \chi(G^2)$ in `ℕ`. -/
theorem dynamicChromaticNumber_maxDegree_eq_square_chromaticNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    dynamicChromaticNumber G G.maxDegree = G.square.chromaticNumber.toNat :=
  dynamicChromaticNumber_eq_square_chromaticNumber_of_forall_degree_le G.degree_le_maxDegree

/-- Full dynamic-coloring hierarchy in `ℕ∞` for any `1 ≤ r ≤ G.maxDegree`:
$\chi(G) = \chi_1^d(G) \le \chi_r^d(G) \le \chi_{\Delta(G)}^d(G) = \chi(G^2)$. -/
theorem dynamicChromaticNumberENat_hierarchy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr1 : 1 ≤ r) (hrmax : r ≤ G.maxDegree) :
    G.chromaticNumber = dynamicChromaticNumberENat G 1 ∧
      dynamicChromaticNumberENat G 1 ≤ dynamicChromaticNumberENat G r ∧
      dynamicChromaticNumberENat G r ≤ dynamicChromaticNumberENat G G.maxDegree ∧
      dynamicChromaticNumberENat G G.maxDegree = G.square.chromaticNumber :=
  ⟨(dynamicChromaticNumberENat_one G).symm,
    dynamicChromaticNumberENat_mono G hr1,
    dynamicChromaticNumberENat_mono G hrmax,
    dynamicChromaticNumberENat_maxDegree_eq_square_chromaticNumber G⟩

/-- Full dynamic-coloring hierarchy in `ℕ` for any `1 ≤ r ≤ G.maxDegree`. -/
theorem dynamicChromaticNumber_hierarchy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr1 : 1 ≤ r) (hrmax : r ≤ G.maxDegree) :
    G.chromaticNumber.toNat = dynamicChromaticNumber G 1 ∧
      dynamicChromaticNumber G 1 ≤ dynamicChromaticNumber G r ∧
      dynamicChromaticNumber G r ≤ dynamicChromaticNumber G G.maxDegree ∧
      dynamicChromaticNumber G G.maxDegree = G.square.chromaticNumber.toNat :=
  ⟨(dynamicChromaticNumber_one G).symm,
    dynamicChromaticNumber_mono G hr1,
    dynamicChromaticNumber_mono G hrmax,
    dynamicChromaticNumber_maxDegree_eq_square_chromaticNumber G⟩

end HierarchyAndSquare

/-! ### 4. Regular-Graph Square Equivalence -/

section RegularSquare

variable {V α : Type*}

/-- For an `r`-regular graph `G`, `r`-dynamic colorings of `G` are precisely proper colorings of
`G.square`. -/
theorem IsRegularOfDegree.isDynamicColoring_iff_square {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (c : V → α) :
    IsDynamicColoring G r c ↔ ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v :=
  isDynamicColoring_iff_square_coloring_of_forall_degree_le (fun v ↦ (hreg v).le) c

/-- For an `r`-regular graph `G`, `(r, k)`-dynamic colorability coincides with `k`-colorability of
`G.square`. -/
theorem IsRegularOfDegree.dynamicColorable_iff_square {G : SimpleGraph V} [G.LocallyFinite]
    {r k : ℕ} (hreg : G.IsRegularOfDegree r) :
    DynamicColorable G r k ↔ G.square.Colorable k :=
  dynamicColorable_iff_square_colorable_of_forall_degree_le fun v ↦ (hreg v).le

/-- For an `r`-regular graph `G`, $\chi_r^d(G) = \chi(G^2)$ in `ℕ∞`. -/
theorem IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    dynamicChromaticNumberENat G r = G.square.chromaticNumber :=
  dynamicChromaticNumberENat_eq_square_chromaticNumber_of_forall_degree_le fun v ↦ (hreg v).le

/-- For a locally finite `r`-regular graph `G`, $\chi_r^d(G) = \chi(G^2)$ in `ℕ`. -/
theorem IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    dynamicChromaticNumber G r = G.square.chromaticNumber.toNat :=
  dynamicChromaticNumber_eq_square_chromaticNumber_of_forall_degree_le fun v ↦ (hreg v).le

end RegularSquare

/-! ### 5. Claw-Free Cubic `r = 2` Identity -/

section ClawFreeCubic

variable {V α : Type*}

private lemma exists_adj_in_neighborSet {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) {v : V} (hdeg : 3 ≤ G.degree v) :
    ∃ x ∈ G.neighborSet v, ∃ y ∈ G.neighborSet v, G.Adj x y := by
  by_contra hno
  push Not at hno
  have hcard : 3 ≤ (G.neighborFinset v).card := by
    simpa [G.card_neighborFinset_eq_degree] using hdeg
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hcard
  have hsub : (t : Set V) ⊆ G.neighborSet v := by
    intro x hx
    exact (G.mem_neighborFinset v x).mp (ht hx)
  refine hcf v (t := t) hsub ⟨fun x hx y hy _ ↦ ?_, htcard⟩
  exact hno x (hsub hx) y (hsub hy)

/-- In a locally finite claw-free graph with no vertex of degree `2`, every proper coloring is
automatically `2`-dynamic. -/
theorem IsClawFree.isDynamicColoring_two_iff_of_degree_ne_two {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hne : ∀ v : V, G.degree v ≠ 2) (c : V → α) :
    IsDynamicColoring G 2 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  refine ⟨fun hc ↦ hc.1, fun hprop ↦ ⟨hprop, fun v ↦ ?_⟩⟩
  have hv := hne v
  by_cases hle : G.degree v ≤ 1
  · have hone := (isDynamicColoring_one_iff G c).mpr hprop |>.2 v
    rw [G.encard_neighborSet v] at hone ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simpa [h1] using hone
  · have hdeg3 : 3 ≤ G.degree v := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_in_neighborSet hcf hdeg3
    have hcxcy : c x ≠ c y := hprop hxy
    have hpair : ({c x, c y} : Set α) ⊆ c '' G.neighborSet v := by
      intro a ha
      rcases ha with rfl | rfl
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, rfl⟩
    calc min (2 : ℕ∞) (G.neighborSet v).encard
        ≤ 2 := min_le_left _ _
      _ = ({c x, c y} : Set α).encard := (Set.encard_pair hcxcy).symm
      _ ≤ (c '' G.neighborSet v).encard := Set.encard_le_encard hpair

/-- In a locally finite claw-free cubic graph, `2`-dynamic colorings are precisely proper
colorings. -/
theorem isDynamicColoring_two_iff_of_isClawFree_of_isRegularOfDegree_three
    {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (c : V → α) : IsDynamicColoring G 2 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v :=
  IsClawFree.isDynamicColoring_two_iff_of_degree_ne_two hcf (fun v ↦ by rw [hreg v]; decide) c

/-- In a locally finite claw-free cubic graph, `(2, k)`-dynamic colorability coincides with
`k`-colorability. -/
theorem dynamicColorable_two_iff_of_isClawFree_of_isRegularOfDegree_three
    {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (k : ℕ) : DynamicColorable G 2 k ↔ G.Colorable k := by
  refine ⟨fun hc ↦ hc.colorable, fun ⟨C⟩ ↦ ⟨C, ?_⟩⟩
  exact (isDynamicColoring_two_iff_of_isClawFree_of_isRegularOfDegree_three hcf hreg C).mpr
    fun _ _ h ↦ C.valid h

/-- In a locally finite claw-free cubic graph, $\chi_2^d(G) = \chi(G)$ in `ℕ∞`. -/
theorem dynamicChromaticNumberENat_two_of_isClawFree_of_isRegularOfDegree_three
    {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    dynamicChromaticNumberENat G 2 = G.chromaticNumber := by
  simp only [dynamicChromaticNumberENat_def, SimpleGraph.chromaticNumber]
  exact iInf_congr fun k ↦ iInf_congr_Prop
    (dynamicColorable_two_iff_of_isClawFree_of_isRegularOfDegree_three hcf hreg k) fun _ ↦ rfl

/-- In a locally finite claw-free cubic graph, $\chi_2^d(G) = \chi(G)$ in `ℕ`. -/
theorem dynamicChromaticNumber_two_of_isClawFree_of_isRegularOfDegree_three
    {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    dynamicChromaticNumber G 2 = G.chromaticNumber.toNat := by
  rw [dynamicChromaticNumber_def,
    dynamicChromaticNumberENat_two_of_isClawFree_of_isRegularOfDegree_three hcf hreg]

end ClawFreeCubic

/-! ### 6. General `r`-Regular Bounds -/

section RegularBounds

variable {V : Type*}

/-- If every vertex of `G` has degree at most `r`, then every vertex of `G.square` has degree at
most `r ^ 2` (since each neighbor `w` of `v` already uses edge `{w, v}` and contributes at most
`r - 1` distance-`2` neighbors). -/
theorem degree_square_le_of_forall_degree_le {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) (v : V) [Fintype (G.square.neighborSet v)] :
    G.square.degree v ≤ r ^ 2 := by
  classical
  let S : Finset V :=
    G.neighborFinset v ∪ (G.neighborFinset v).biUnion fun w ↦ (G.neighborFinset w).erase v
  have hsub : G.square.neighborFinset v ⊆ S := by
    intro u hu
    rcases (square_adj_iff G v u).mp ((G.square.mem_neighborFinset v u).mp hu) with
      ⟨hne, huv | ⟨w, hvw, hwu⟩⟩
    · exact Finset.mem_union_left _ ((G.mem_neighborFinset v u).mpr huv)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact (G.mem_neighborFinset v w).mpr hvw
      · exact Finset.mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset w u).mpr hwu⟩
  have hbi :
      ((G.neighborFinset v).biUnion fun w ↦ (G.neighborFinset w).erase v).card ≤
        G.degree v * (r - 1) := by
    calc ((G.neighborFinset v).biUnion fun w ↦ (G.neighborFinset w).erase v).card
        ≤ ∑ w ∈ G.neighborFinset v, ((G.neighborFinset w).erase v).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset v, (r - 1) := Finset.sum_le_sum fun w hw ↦ by
          have hvw : v ∈ G.neighborFinset w :=
            (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
          rw [Finset.card_erase_of_mem hvw, G.card_neighborFinset_eq_degree w]
          exact Nat.sub_le_sub_right (hdeg w) 1
      _ = G.degree v * (r - 1) := by simp [G.card_neighborFinset_eq_degree v]
  have hr : r + r * (r - 1) = r ^ 2 := by
    cases r with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      ring
  calc G.square.degree v
      = (G.square.neighborFinset v).card := (G.square.card_neighborFinset_eq_degree v).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ (G.neighborFinset v).card +
          ((G.neighborFinset v).biUnion fun w ↦ (G.neighborFinset w).erase v).card :=
        Finset.card_union_le _ _
    _ ≤ G.degree v + G.degree v * (r - 1) := by
        rw [G.card_neighborFinset_eq_degree v]
        exact Nat.add_le_add_left hbi _
    _ ≤ r + r * (r - 1) := Nat.add_le_add (hdeg v) (Nat.mul_le_mul_right _ (hdeg v))
    _ = r ^ 2 := hr

/-- Maximum degree bound for the square of a bounded-degree finite graph:
`G.square.maxDegree ≤ r ^ 2`. -/
theorem maxDegree_square_le_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) [DecidableRel G.square.Adj] :
    G.square.maxDegree ≤ r ^ 2 :=
  G.square.maxDegree_le_of_forall_degree_le (r ^ 2)
    (fun v ↦ degree_square_le_of_forall_degree_le hdeg v)

/-- Greedy coloring bound for the square of a bounded-degree finite graph via degeneracy:
$\chi(G^2) \le r^2 + 1$. -/
theorem square_chromaticNumber_le_of_forall_degree_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hdeg : ∀ v : V, G.degree v ≤ r) :
    G.square.chromaticNumber ≤ (r ^ 2 + 1 : ℕ) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hmax : G.square.maxDegree ≤ r ^ 2 := maxDegree_square_le_of_forall_degree_le hdeg
  have hdegSq : G.square.degeneracy ≤ r ^ 2 :=
    (SimpleGraph.degeneracy_le_maxDegree G.square).trans hmax
  calc G.square.chromaticNumber
      ≤ (G.square.degeneracy + 1 : ℕ) := by
        simpa [Nat.cast_add] using SimpleGraph.chromaticNumber_le_degeneracy_add_one G.square
    _ ≤ (r ^ 2 + 1 : ℕ) := ENat.natCast_le_natCast.mpr (Nat.add_le_add_right hdegSq 1)

/-- For any finite `r`-regular graph `G`, $\chi(G^2) \le r^2 + 1$ in `ℕ∞`. -/
theorem IsRegularOfDegree.square_chromaticNumber_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.square.chromaticNumber ≤ (r ^ 2 + 1 : ℕ) :=
  square_chromaticNumber_le_of_forall_degree_le fun v ↦ (hreg v).le

/-- For any finite `r`-regular graph `G`, $\chi_r^d(G) \le r^2 + 1$ in `ℕ`. -/
theorem IsRegularOfDegree.dynamicChromaticNumber_le [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    dynamicChromaticNumber G r ≤ r ^ 2 + 1 := by
  rw [← ENat.natCast_le_natCast, coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat,
    IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber hreg]
  exact IsRegularOfDegree.square_chromaticNumber_le hreg

/-- For any nonempty finite `r`-regular graph `G`, $r + 1 \le \chi_r^d(G)$. -/
theorem IsRegularOfDegree.add_one_le_dynamicChromaticNumber [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    r + 1 ≤ dynamicChromaticNumber G r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := min_r_degree_add_one_le_dynamicChromaticNumber G r v
  rwa [hreg v, min_self] at hv

/-- Double bound for nonempty finite `r`-regular graphs:
$r + 1 \le \chi_r^d(G) = \chi(G^2) \le r^2 + 1$. -/
theorem IsRegularOfDegree.dynamicChromaticNumber_bounds [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    r + 1 ≤ dynamicChromaticNumber G r ∧
      dynamicChromaticNumber G r = G.square.chromaticNumber.toNat ∧
      dynamicChromaticNumber G r ≤ r ^ 2 + 1 :=
  ⟨IsRegularOfDegree.add_one_le_dynamicChromaticNumber hreg,
    IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber hreg,
    IsRegularOfDegree.dynamicChromaticNumber_le hreg⟩

/-- Specialization to nonempty finite cubic graphs: $4 \le \chi_3^d(G) \le 10$. -/
theorem IsRegularOfDegree.dynamicChromaticNumber_three_bounds [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    4 ≤ dynamicChromaticNumber G 3 ∧ dynamicChromaticNumber G 3 ≤ 10 := by
  have hb := IsRegularOfDegree.dynamicChromaticNumber_bounds hreg
  exact ⟨hb.1, by simpa using hb.2.2⟩

end RegularBounds

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma completeGraph_fin_four_isClawFree : (completeGraph (Fin 4)).IsClawFree := by
  intro v t _ hnt
  have hle : t.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    by_contra fun hab ↦ hnt.1 ha hb hab hab
  rw [hnt.2] at hle
  omega

private lemma completeGraph_fin_four_isRegularOfDegree_three :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
  simpa [completeGraph] using (IsRegularOfDegree.top (V := Fin 4))

/-- Exact `3`-dynamic chromatic number of $K_4$: $\chi_3^d(K_4) = 4$. -/
theorem dynamicChromaticNumber_completeGraph_fin_four_three :
    dynamicChromaticNumber (completeGraph (Fin 4)) 3 = 4 := by
  have hsq : (completeGraph (Fin 4)).square = completeGraph (Fin 4) :=
    le_antisymm le_top (le_square _)
  rw [IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber
    completeGraph_fin_four_isRegularOfDegree_three, hsq, chromaticNumber_top]
  rfl

/-- Exact `2`-dynamic chromatic number of $K_4$: $\chi_2^d(K_4) = 4$. -/
theorem dynamicChromaticNumber_completeGraph_fin_four_two :
    dynamicChromaticNumber (completeGraph (Fin 4)) 2 = 4 := by
  rw [dynamicChromaticNumber_two_of_isClawFree_of_isRegularOfDegree_three
    completeGraph_fin_four_isClawFree completeGraph_fin_four_isRegularOfDegree_three,
    chromaticNumber_top]
  rfl

/-- Concrete non-vacuity check on $K_4$ (`completeGraph (Fin 4)`): claw-free, cubic, and
$\chi_3^d(K_4) = \chi_2^d(K_4) = 4$. -/
theorem completeGraph_fin_four_witness :
    (completeGraph (Fin 4)).IsClawFree ∧
      (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      dynamicChromaticNumber (completeGraph (Fin 4)) 3 = 4 ∧
      dynamicChromaticNumber (completeGraph (Fin 4)) 2 = 4 :=
  ⟨completeGraph_fin_four_isClawFree,
    completeGraph_fin_four_isRegularOfDegree_three,
    dynamicChromaticNumber_completeGraph_fin_four_three,
    dynamicChromaticNumber_completeGraph_fin_four_two⟩

/-- Separation witness on $P_3$ (`pathGraph 3`): `pathGraph 3` is `2`-colorable
(`dynamicChromaticNumber (pathGraph 3) 1 = 2`), whereas vertex `1` has degree `2` so any
`2`-dynamic coloring requires at least `3` colors (`dynamicChromaticNumber (pathGraph 3) 2 = 3`). -/
theorem dynamicChromaticNumber_pathGraph_three_separation :
    dynamicChromaticNumber (pathGraph 3) 1 = 2 ∧
      dynamicChromaticNumber (pathGraph 3) 2 = 3 := by
  refine ⟨?_, ?_⟩
  · rw [dynamicChromaticNumber_one, chromaticNumber_pathGraph 3 (by omega)]
    rfl
  · refine le_antisymm (dynamicChromaticNumber_le_card (pathGraph 3) 2) ?_
    have hN : (pathGraph 3).neighborFinset 1 = {0, 2} := by
      ext x
      fin_cases x <;> simp [pathGraph_adj]
    have hdeg : (pathGraph 3).degree 1 = 2 := by
      rw [← (pathGraph 3).card_neighborFinset_eq_degree, hN]
      decide
    simpa [hdeg] using min_r_degree_add_one_le_dynamicChromaticNumber (pathGraph 3) 2 1

/-- Direct `Finset`-verified `3`-dynamic coloring of $K_4$ (`completeGraph (Fin 4)`). -/
theorem isDynamicColoring_completeGraph_fin_four_id :
    IsDynamicColoring (completeGraph (Fin 4)) 3 id := by
  rw [isDynamicColoring_iff_finset]
  refine ⟨fun u v hadj ↦ hadj, fun v ↦ ?_⟩
  rw [completeGraph_fin_four_isRegularOfDegree_three v, min_self]
  fin_cases v <;> decide

end Witnesses

end Papers.arxiv_2610_09565
