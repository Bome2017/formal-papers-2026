module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Diego Delle Donne, Mariana
   Escalante, "Capacitated power dominating set problem: a solution approach based on forbidden
   propagation sets", arXiv:2605.18533, https://arxiv.org/abs/2605.18533v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2605_18533.Basic

/-!
# Forts, Zero-Injection Forts, and Fort Characterizations of CPDS

Formalization under standard Lean axioms of set neighborhoods, classical forts $\mathscr{F}(G)$,
the Bozeman et al. (2019) characterization of uncapacitated power dominating sets, zero-injection
forts $\mathscr{F}(G, V_P)$, the repaired fort-based characterization of $k$-capacitated power
dominating functions, and the connected $P_3$ counterexample showing the necessity of restricting
fort boundary conditions to $V_P$.

## Main declarations
1. **Set neighborhoods, classical forts, and Bozeman characterization**: `openSetNeighborhood`,
   `mem_openSetNeighborhood`, `disjoint_openSetNeighborhood_self`,
   `union_openSetNeighborhood_eq_setClosedNeighborSet`, `IsFort`, `isFort_iff_ncard`,
   `isFort_iff_isLeakyFort_zero`, `minimalForts`, `exists_mem_minimalForts_subset`,
   `isPowerDomSet_univ_iff_forall_minimalForts`,
   `isPowerDomSet_univ_iff_forall_minimalForts_sum`.
2. **Zero-injection forts and repaired CPDS characterization**: `HitsFort`,
   `hitsFort_iff_nonempty_inter`, `hitsFort_fullOfSet_iff`, `IsZIFort`, `isZIFort_iff_ncard`,
   `isZIFort_univ_iff`, `IsFort.isZIFort`, `minimalZIForts`, `minimalZIForts_univ`,
   `exists_mem_minimalZIForts_subset`, `isZIFort_compl_monitoredSet`,
   `not_hitsFort_compl_monitoredSet`, `hitsFort_of_monitoredSet_eq_univ_of_isZIFort`,
   `isKCapPowerDom_imp_hitsFort_of_isZIFort`, `isKCapPowerDom_imp_hitsFort_of_isFort`,
   `monitoredSet_eq_univ_iff_forall_minimalZIForts`, `isKCapPowerDom_iff_forall_minimalZIForts`,
   `isKCapPowerDom_iff_forall_minimalZIForts_mem`, `isKCapPowerDom_univ_iff_forall_minimalForts`,
   `isPowerDomSet_iff_forall_minimalZIForts`.
3. **Counterexample on connected $P_3$**: `pathGraph_three_connected`, `p3VP`, `p3CounterRho`,
   `minimalForts_pathGraph_three`, `isKCapacitated_p3CounterRho`,
   `forall_minimalForts_hitsFort_p3CounterRho`, `monitoredSet_p3CounterRho`,
   `not_isKCapPowerDom_p3CounterRho`, `not_literal_prop_fort_cpds_pathGraph_three`,
   `not_literal_prop_fort_cpds`, `cpdsNumber_pathGraph_three_p3VP_one`,
   `isKCapPowerDom_p3CounterRho_univ`, `cpdsNumber_pathGraph_three_univ_one`.

## Source correspondence
- `main.tex`, Section 5.3 (`\label{prop.fort.cpds}`,
  lines 1461–1515):
  - Lines 1467–1478: `openSetNeighborhood`, `IsFort`, `minimalForts`,
    `isPowerDomSet_univ_iff_forall_minimalForts`, `isPowerDomSet_univ_iff_forall_minimalForts_sum`.
  - Lines 1480–1514: `HitsFort`, `IsZIFort`, `minimalZIForts`,
    `isKCapPowerDom_iff_forall_minimalZIForts`, `isKCapPowerDom_univ_iff_forall_minimalForts`.

## Formalization Notes
- **Statement discrepancy in Proposition 6 (`\label{prop.fort.cpds}`, `main.tex` lines 1483–1513)**:
  the compiled statement quantifies over classical minimal forts $F \in \mathscr{F}(G)$ (requiring
  $|N(v) \cap F| \ge 2$ for every $v \in N(F)$) regardless of the zero-injection set $V_P$,
  omitting the zero-injection restriction $v \in V_P$ in the converse proof (line 1508).
  - On the connected graph `SimpleGraph.pathGraph 3` (`pathGraph_three_connected`) with nonempty
    `p3VP = {0, 2}` and capacity `k = 1`, `p3CounterRho` is `1`-capacitated and satisfies the
    hitting condition for the unique classical minimal fort `{0, 2}`, yet monitors only `{0, 1}`
    (`not_literal_prop_fort_cpds_pathGraph_three`, `not_literal_prop_fort_cpds`), and
    `cpdsNumber (SimpleGraph.pathGraph 3) p3VP 1 = 2`.
  - The repaired characterization (`isKCapPowerDom_iff_forall_minimalZIForts`) uses zero-injection
    forts `minimalZIForts G V_P` (requiring $|N(v) \cap F| \ge 2$ only for $v \in N(F) \cap V_P$),
    and the literal classical-fort statement holds unconditionally when `V_P = Set.univ`
    (`isKCapPowerDom_univ_iff_forall_minimalForts`).
-/

@[expose] public section

namespace Papers.arxiv_2605_18533

/-! ### 1. Set Neighborhoods, Classical Forts, and Bozeman Characterization -/

section ClassicalForts

variable {V W : Type*}

/-- The open neighborhood $N(F) = \bigl(\bigcup_{v \in F} N(v)\bigr) \setminus F$ of a vertex
subset `F` in `G`. -/
def openSetNeighborhood (G : SimpleGraph V) (F : Set V) : Set V :=
  (⋃ v ∈ F, G.neighborSet v) \ F

theorem openSetNeighborhood_def (G : SimpleGraph V) (F : Set V) :
    openSetNeighborhood G F = (⋃ v ∈ F, G.neighborSet v) \ F := rfl

@[simp, grind =]
theorem mem_openSetNeighborhood {G : SimpleGraph V} {F : Set V} {v : V} :
    v ∈ openSetNeighborhood G F ↔ (∃ w ∈ F, G.Adj v w) ∧ v ∉ F := by
  simp only [openSetNeighborhood, Set.mem_sdiff, Set.mem_iUnion, SimpleGraph.mem_neighborSet,
    exists_prop, SimpleGraph.adj_comm]

theorem mem_openSetNeighborhood_iff_nonempty {G : SimpleGraph V} {F : Set V} {v : V} :
    v ∈ openSetNeighborhood G F ↔ (G.neighborSet v ∩ F).Nonempty ∧ v ∉ F := by
  rw [mem_openSetNeighborhood]
  exact and_congr_left fun _ ↦ ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, h, hw⟩, fun ⟨w, h, hw⟩ ↦ ⟨w, hw, h⟩⟩

theorem openSetNeighborhood_eq_setNeighborSet_sdiff (G : SimpleGraph V) (F : Set V) :
    openSetNeighborhood G F = G.setNeighborSet F \ F := rfl

theorem disjoint_openSetNeighborhood_self (G : SimpleGraph V) (F : Set V) :
    Disjoint (openSetNeighborhood G F) F :=
  Set.disjoint_sdiff_left

@[simp]
theorem openSetNeighborhood_empty (G : SimpleGraph V) : openSetNeighborhood G ∅ = ∅ := by
  ext; simp

@[simp]
theorem openSetNeighborhood_univ (G : SimpleGraph V) :
    openSetNeighborhood G Set.univ = ∅ := by
  ext; simp

theorem union_openSetNeighborhood_eq_setClosedNeighborSet (G : SimpleGraph V) (F : Set V) :
    F ∪ openSetNeighborhood G F = G.setClosedNeighborSet F := by
  ext v
  simp only [Set.mem_union, mem_openSetNeighborhood, SimpleGraph.mem_setClosedNeighborSet,
    SimpleGraph.adj_comm]
  tauto

theorem openSetNeighborhood_subset_setClosedNeighborSet (G : SimpleGraph V) (F : Set V) :
    openSetNeighborhood G F ⊆ G.setClosedNeighborSet F := by
  rw [← union_openSetNeighborhood_eq_setClosedNeighborSet]; exact Set.subset_union_right

theorem iso_image_openSetNeighborhood {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set V) : e '' openSetNeighborhood G F = openSetNeighborhood H (e '' F) := by
  ext w'; obtain ⟨w, rfl⟩ := e.surjective w'
  simp only [e.injective.mem_set_image, mem_openSetNeighborhood]
  refine and_congr_left fun _ ↦ ⟨fun ⟨u, hu, hadj⟩ ↦ ⟨e u, ⟨u, hu, rfl⟩,
    e.map_adj_iff.mpr hadj⟩, fun ⟨u', ⟨u, hu, hu'⟩, hadj⟩ ↦
      ⟨u, hu, e.map_adj_iff.mp (hu' ▸ hadj)⟩⟩

/-- A nonempty vertex subset `F` is a fort of `G` if every vertex in its open neighborhood
$N(F)$ has at least two neighbors in `F` (with finite intersection `G.neighborSet v ∩ F`). -/
def IsFort (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Nonempty ∧
    ∀ v ∈ openSetNeighborhood G F,
      (G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard

theorem isFort_def (G : SimpleGraph V) (F : Set V) :
    IsFort G F =
      (F.Nonempty ∧
        ∀ v ∈ openSetNeighborhood G F,
          (G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard) := rfl

@[grind =]
theorem isFort_iff {G : SimpleGraph V} {F : Set V} :
    IsFort G F ↔
      F.Nonempty ∧
        ∀ v ∈ openSetNeighborhood G F,
          (G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard := .rfl

@[simp]
theorem isFort_iff_ncard [Finite V] {G : SimpleGraph V} {F : Set V} :
    IsFort G F ↔ F.Nonempty ∧ ∀ v ∈ openSetNeighborhood G F, 2 ≤ (G.neighborSet v ∩ F).ncard :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite _, h⟩⟩

theorem not_isFort_empty (G : SimpleGraph V) : ¬ IsFort G ∅ := fun h ↦ Set.not_nonempty_empty h.1

theorem isFort_univ [Nonempty V] (G : SimpleGraph V) : IsFort G Set.univ :=
  ⟨Set.univ_nonempty, fun v hv ↦ by simp at hv⟩

private lemma iso_neighbor_inter_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set V) (v : V) :
    ((H.neighborSet (e v) ∩ e '' F).Finite ∧ 2 ≤ (H.neighborSet (e v) ∩ e '' F).ncard) ↔
      ((G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard) := by
  have himg : e '' (G.neighborSet v ∩ F) = H.neighborSet (e v) ∩ e '' F := by
    ext y'; obtain ⟨y, rfl⟩ := e.surjective y'
    simp [e.injective.mem_set_image, e.map_adj_iff]
  rw [← himg, Set.finite_image_iff e.injective.injOn, Set.ncard_image_of_injective _ e.injective]

theorem iso_isFort_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (F : Set V) :
    IsFort H (e '' F) ↔ IsFort G F := by
  rw [isFort_iff, isFort_iff, Set.image_nonempty, ← iso_image_openSetNeighborhood e F]
  exact and_congr_right fun _ ↦
    ⟨fun h v hv ↦ (iso_neighbor_inter_iff e F v).mp (h (e v) ⟨v, hv, rfl⟩),
      fun h _ ⟨v, hv, hvw⟩ ↦ hvw ▸ (iso_neighbor_inter_iff e F v).mpr (h v hv)⟩

/-- On a finite graph, classical forts coincide with `0`-leaky forts. -/
theorem isFort_iff_isLeakyFort_zero [Finite V] {G : SimpleGraph V} {F : Set V} :
    IsFort G F ↔ PaperLib.SimpleGraph.IsLeakyFort G 0 F := by
  rw [isFort_iff_ncard, PaperLib.SimpleGraph.isLeakyFort_iff_ncard]
  refine and_congr_right fun _ ↦ ?_
  have hfin : ({v ∈ Fᶜ | (G.neighborSet v ∩ F).ncard = 1} : Set V).Finite := Set.toFinite _
  rw [Nat.le_zero, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h v ⟨hvF, h1⟩ ↦ ?_, fun h v hv ↦ ?_⟩
  · have hvN : v ∈ openSetNeighborhood G F := mem_openSetNeighborhood_iff_nonempty.mpr
      ⟨(Set.ncard_pos (Set.toFinite _)).mp (by omega), hvF⟩
    have := h v hvN; omega
  · obtain ⟨hne, hvF⟩ := mem_openSetNeighborhood_iff_nonempty.mp hv
    have hpos : 0 < (G.neighborSet v ∩ F).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    have hne1 : (G.neighborSet v ∩ F).ncard ≠ 1 := fun h1 ↦ h v ⟨hvF, h1⟩
    omega

/-- On a finite graph, `F` is a fort iff `Fᶜ` is a proper stalled zero forcing set. -/
theorem isFort_iff_isProperStalledZeroForcingSet_compl [Finite V] {G : SimpleGraph V}
    {F : Set V} : IsFort G F ↔ G.IsProperStalledZeroForcingSet Fᶜ :=
  isFort_iff_isLeakyFort_zero.trans
    PaperLib.SimpleGraph.isLeakyFort_zero_iff_isProperStalledZeroForcingSet_compl

/-- The family $\mathscr{F}(G)$ of all inclusion-minimal forts of `G`. -/
def minimalForts (G : SimpleGraph V) : Set (Set V) :=
  {F | IsFort G F ∧ ∀ F', F' ⊂ F → ¬ IsFort G F'}

theorem minimalForts_def (G : SimpleGraph V) :
    minimalForts G = {F | IsFort G F ∧ ∀ F', F' ⊂ F → ¬ IsFort G F'} := rfl

@[simp, grind =]
theorem mem_minimalForts {G : SimpleGraph V} {F : Set V} :
    F ∈ minimalForts G ↔ IsFort G F ∧ ∀ F', F' ⊂ F → ¬ IsFort G F' := .rfl

theorem iso_mem_minimalForts_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Set V} : e '' F ∈ minimalForts H ↔ F ∈ minimalForts G := by
  simp only [mem_minimalForts, iso_isFort_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h F' hss hF' ↦ h (e '' F') ?_ ?_,
    fun h F'' hss hF'' ↦ ?_⟩
  · exact ⟨Set.image_mono hss.subset, fun hsub ↦
      hss.not_subset fun x hx ↦ e.injective.mem_set_image.mp (hsub ⟨x, hx, rfl⟩)⟩
  · exact (iso_isFort_image_iff e F').mpr hF'
  · have hsub : e.symm '' F'' ⊂ F := by
      refine ⟨fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ e.injective.mem_set_image.mp ?_, fun hsub ↦
        hss.not_subset fun y hy ↦ ?_⟩
      · simpa only [e.apply_symm_apply] using hss.subset hy
      · obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨z, hz, hzx⟩ := hsub hx
        simpa [← hzx] using hz
    have hpre : F'' = e '' (e.symm '' F'') := by ext y; simp
    exact h (e.symm '' F'') hsub ((iso_isFort_image_iff e _).mp (hpre ▸ hF''))

end ClassicalForts

/-! ### 2. Zero-Injection Forts and Repaired CPDS Characterization -/

section ZeroInjectionForts

variable {V W : Type*}

/-- Fort-hitting predicate: `ρ` hits `F` if `ρ.dom` meets `F` or some `u ∈ N(F) ∩ ρ.dom`
allocates at least one channel into `F`. -/
def HitsFort {G : SimpleGraph V} (ρ : DomAssignment G) (F : Set V) : Prop :=
  (ρ.dom ∩ F).Nonempty ∨ ∃ u ∈ openSetNeighborhood G F ∩ ρ.dom, (ρ u ∩ F).Nonempty

theorem hitsFort_def {G : SimpleGraph V} (ρ : DomAssignment G) (F : Set V) :
    HitsFort ρ F =
      ((ρ.dom ∩ F).Nonempty ∨ ∃ u ∈ openSetNeighborhood G F ∩ ρ.dom, (ρ u ∩ F).Nonempty) := rfl

@[simp, grind =]
theorem hitsFort_iff {G : SimpleGraph V} {ρ : DomAssignment G} {F : Set V} :
    HitsFort ρ F ↔
      (ρ.dom ∩ F).Nonempty ∨ ∃ u ∈ openSetNeighborhood G F ∩ ρ.dom, (ρ u ∩ F).Nonempty := .rfl

/-- Equivalent set-intersection form of `HitsFort ρ F`: the initial `(DR)`-monitored set
`ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u` meets `F`. -/
theorem hitsFort_iff_nonempty_inter {G : SimpleGraph V} {ρ : DomAssignment G} {F : Set V} :
    HitsFort ρ F ↔ ((ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u) ∩ F).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro (⟨v, hv, hvF⟩ | ⟨u, ⟨_, hu⟩, v, hvu, hvF⟩)
    · exact ⟨v, Or.inl hv, hvF⟩
    · exact ⟨v, Or.inr (Set.mem_biUnion hu hvu), hvF⟩
  · rintro ⟨v, hv | hv, hvF⟩
    · exact Or.inl ⟨v, hv, hvF⟩
    · obtain ⟨u, hu, hvu⟩ := Set.mem_iUnion₂.mp hv
      by_cases huF : u ∈ F
      · exact Or.inl ⟨u, hu, huF⟩
      · refine Or.inr ⟨u, ⟨mem_openSetNeighborhood.mpr ⟨⟨v, hvF,
          ρ.apply_subset_neighborSet u hvu⟩, huF⟩, hu⟩, v, hvu, hvF⟩

theorem HitsFort.mono {G : SimpleGraph V} {ρ : DomAssignment G} {F₁ F₂ : Set V}
    (hsub : F₁ ⊆ F₂) (h : HitsFort ρ F₁) : HitsFort ρ F₂ := by
  rw [hitsFort_iff_nonempty_inter] at h ⊢
  obtain ⟨v, hv, hv₁⟩ := h
  exact ⟨v, hv, hsub hv₁⟩

/-- For an uncapacitated assignment `DomAssignment.fullOfSet G S`, `HitsFort` reduces to
`S ∩ G.setClosedNeighborSet F` being nonempty. -/
theorem hitsFort_fullOfSet_iff {G : SimpleGraph V} {S F : Set V} :
    HitsFort (DomAssignment.fullOfSet G S) F ↔ (S ∩ G.setClosedNeighborSet F).Nonempty := by
  rw [← union_openSetNeighborhood_eq_setClosedNeighborSet, hitsFort_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨v, hvS, hvF⟩ | ⟨u, ⟨huN, huS⟩, _⟩)
    · exact ⟨v, hvS, Or.inl hvF⟩
    · exact ⟨u, huS, Or.inr huN⟩
  · rintro ⟨v, hvS, hvF | hvN⟩
    · exact Or.inl ⟨v, hvS, hvF⟩
    · obtain ⟨w, hwF, hvw⟩ := (mem_openSetNeighborhood.mp hvN).1
      refine Or.inr ⟨v, ⟨hvN, hvS⟩, w, ?_, hwF⟩
      rw [DomAssignment.fullOfSet_apply_of_mem G hvS]; exact hvw

/-- A nonempty vertex subset `F` is a **zero-injection fort** (`V_P`-fort) of `(G, V_P)` if every
zero-injection vertex in its open neighborhood $N(F) \cap V_P$ has at least two neighbors in `F`
(with finite intersection `G.neighborSet v ∩ F`). -/
def IsZIFort (G : SimpleGraph V) (V_P F : Set V) : Prop :=
  F.Nonempty ∧
    ∀ v ∈ openSetNeighborhood G F ∩ V_P,
      (G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard

theorem isZIFort_def (G : SimpleGraph V) (V_P F : Set V) :
    IsZIFort G V_P F =
      (F.Nonempty ∧
        ∀ v ∈ openSetNeighborhood G F ∩ V_P,
          (G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard) := rfl

@[grind =]
theorem isZIFort_iff {G : SimpleGraph V} {V_P F : Set V} :
    IsZIFort G V_P F ↔
      F.Nonempty ∧
        ∀ v ∈ openSetNeighborhood G F ∩ V_P,
          (G.neighborSet v ∩ F).Finite ∧ 2 ≤ (G.neighborSet v ∩ F).ncard := .rfl

theorem isZIFort_iff_ncard [Finite V] {G : SimpleGraph V} {V_P F : Set V} :
    IsZIFort G V_P F ↔
      F.Nonempty ∧ ∀ v ∈ openSetNeighborhood G F ∩ V_P, 2 ≤ (G.neighborSet v ∩ F).ncard :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite _, h⟩⟩

@[simp]
theorem isZIFort_univ_iff {G : SimpleGraph V} {F : Set V} :
    IsZIFort G Set.univ F ↔ IsFort G F := by
  simp only [isZIFort_iff, isFort_iff, Set.inter_univ]

@[simp]
theorem isZIFort_empty_iff {G : SimpleGraph V} {F : Set V} :
    IsZIFort G ∅ F ↔ F.Nonempty := by
  simp [isZIFort_iff]

theorem IsFort.isZIFort {G : SimpleGraph V} {F : Set V} (hF : IsFort G F) (V_P : Set V) :
    IsZIFort G V_P F :=
  ⟨hF.1, fun v hv ↦ hF.2 v hv.1⟩

theorem IsZIFort.anti_vp {G : SimpleGraph V} {V_P₁ V_P₂ F : Set V} (hsub : V_P₁ ⊆ V_P₂)
    (hF : IsZIFort G V_P₂ F) : IsZIFort G V_P₁ F :=
  ⟨hF.1, fun v hv ↦ hF.2 v ⟨hv.1, hsub hv.2⟩⟩

theorem iso_isZIFort_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (V_P F : Set V) : IsZIFort H (e '' V_P) (e '' F) ↔ IsZIFort G V_P F := by
  rw [isZIFort_iff, isZIFort_iff, Set.image_nonempty, ← iso_image_openSetNeighborhood e F,
    ← Set.image_inter e.injective]
  exact and_congr_right fun _ ↦
    ⟨fun h v hv ↦ (iso_neighbor_inter_iff e F v).mp (h (e v) ⟨v, hv, rfl⟩),
      fun h _ ⟨v, hv, hvw⟩ ↦ hvw ▸ (iso_neighbor_inter_iff e F v).mpr (h v hv)⟩

/-- The family $\mathscr{F}(G, V_P)$ of all inclusion-minimal zero-injection forts of `(G, V_P)`.
-/
def minimalZIForts (G : SimpleGraph V) (V_P : Set V) : Set (Set V) :=
  {F | IsZIFort G V_P F ∧ ∀ F', F' ⊂ F → ¬ IsZIFort G V_P F'}

theorem minimalZIForts_def (G : SimpleGraph V) (V_P : Set V) :
    minimalZIForts G V_P = {F | IsZIFort G V_P F ∧ ∀ F', F' ⊂ F → ¬ IsZIFort G V_P F'} := rfl

@[simp, grind =]
theorem mem_minimalZIForts {G : SimpleGraph V} {V_P F : Set V} :
    F ∈ minimalZIForts G V_P ↔ IsZIFort G V_P F ∧ ∀ F', F' ⊂ F → ¬ IsZIFort G V_P F' := .rfl

@[simp]
theorem minimalZIForts_univ (G : SimpleGraph V) : minimalZIForts G Set.univ = minimalForts G := by
  ext F; simp

theorem mem_minimalZIForts_empty_iff {G : SimpleGraph V} {F : Set V} :
    F ∈ minimalZIForts G ∅ ↔ ∃ v : V, F = {v} := by
  simp only [mem_minimalZIForts, isZIFort_empty_iff]
  refine ⟨fun ⟨⟨v, hv⟩, hmin⟩ ↦ ⟨v, ?_⟩, ?_⟩
  · by_contra hne
    exact hmin {v} ⟨Set.singleton_subset_iff.mpr hv, fun hsub ↦
      hne (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hv))⟩ (Set.singleton_nonempty v)
  · rintro ⟨v, rfl⟩
    refine ⟨Set.singleton_nonempty v, fun F' ⟨hsub, hnsub⟩ ⟨w, hw⟩ ↦ ?_⟩
    obtain rfl : w = v := Set.mem_singleton_iff.mp (hsub hw)
    exact hnsub (Set.singleton_subset_iff.mpr hw)

/-- Every zero-injection fort on a finite graph contains an inclusion-minimal zero-injection fort.
-/
theorem exists_mem_minimalZIForts_subset [Finite V] {G : SimpleGraph V} {V_P F : Set V}
    (hF : IsZIFort G V_P F) : ∃ F' ∈ minimalZIForts G V_P, F' ⊆ F := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ F' ⊆ F, IsZIFort G V_P F' ∧ F'.ncard = n
  have hex : ∃ n, P n := ⟨F.ncard, F, Set.Subset.rfl, hF, rfl⟩
  obtain ⟨F', hF'sub, hF'zi, hF'card⟩ := Nat.find_spec hex
  refine ⟨F', ⟨hF'zi, fun F'' hss hF''zi ↦ ?_⟩, hF'sub⟩
  have hlt : F''.ncard < Nat.find hex :=
    hF'card ▸ Set.ncard_lt_ncard hss (Set.toFinite F')
  exact Nat.find_min hex hlt ⟨F'', hss.subset.trans hF'sub, hF''zi, rfl⟩

/-- Every classical fort on a finite graph contains an inclusion-minimal fort. -/
theorem exists_mem_minimalForts_subset [Finite V] {G : SimpleGraph V} {F : Set V}
    (hF : IsFort G F) : ∃ F' ∈ minimalForts G, F' ⊆ F := by
  simpa using exists_mem_minimalZIForts_subset (isZIFort_univ_iff.mpr hF)

/-- When `ρ` fails to monitor every vertex, the unmonitored set `(ρ.monitoredSet V_P)ᶜ` is a
zero-injection fort of `(G, V_P)`. -/
theorem isZIFort_compl_monitoredSet [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} (hne : ρ.monitoredSet V_P ≠ Set.univ) :
    IsZIFort G V_P (ρ.monitoredSet V_P)ᶜ := by
  rw [isZIFort_iff_ncard]
  refine ⟨Set.nonempty_compl.mpr hne, fun v ⟨hvN, hvP⟩ ↦ ?_⟩
  obtain ⟨⟨w, hwF, hvw⟩, hvF⟩ := mem_openSetNeighborhood.mp hvN
  have hvM : v ∈ ρ.monitoredSet V_P := not_not.mp hvF
  have hpos : 0 < (G.neighborSet v ∩ (ρ.monitoredSet V_P)ᶜ).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hvw, hwF⟩
  by_contra hlt
  have h1 : (G.neighborSet v ∩ (ρ.monitoredSet V_P)ᶜ).ncard = 1 := by omega
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
  have hu_mem : u ∈ G.neighborSet v ∩ (ρ.monitoredSet V_P)ᶜ := hu.symm ▸ Set.mem_singleton u
  have hrem : G.neighborSet v \ {u} ⊆ ρ.monitoredSet V_P := by
    intro z ⟨hzv, hzu⟩
    by_contra hzM
    have hz_mem : z ∈ G.neighborSet v ∩ (ρ.monitoredSet V_P)ᶜ := ⟨hzv, hzM⟩
    rw [hu, Set.mem_singleton_iff] at hz_mem
    exact hzu hz_mem
  exact hu_mem.2 (ρ.mem_monitoredSet_of_prop hvP hvM hu_mem.1 hrem)

/-- The unmonitored set `(ρ.monitoredSet V_P)ᶜ` is never hit by `ρ`. -/
theorem not_hitsFort_compl_monitoredSet {G : SimpleGraph V} (V_P : Set V)
    (ρ : DomAssignment G) : ¬ HitsFort ρ (ρ.monitoredSet V_P)ᶜ := by
  rw [hitsFort_iff_nonempty_inter]
  rintro ⟨v, hv | hv, hvF⟩
  · exact hvF (ρ.mem_monitoredSet_self hv)
  · obtain ⟨_, _, hvu⟩ := Set.mem_iUnion₂.mp hv
    exact hvF (ρ.mem_monitoredSet_of_mem_apply hvu)

/-- Forward direction for arbitrary (possibly infinite) graphs: if `ρ.monitoredSet V_P = Set.univ`,
then `ρ` hits every zero-injection fort `F` of `(G, V_P)`. -/
theorem hitsFort_of_monitoredSet_eq_univ_of_isZIFort {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} (hmon : ρ.monitoredSet V_P = Set.univ) {F : Set V}
    (hF : IsZIFort G V_P F) : HitsFort ρ F := by
  by_contra hnhit
  have hclosed : IsMonitoredClosed G V_P ρ Fᶜ := by
    refine ⟨fun u hu v hv ↦ ?_, fun u ⟨huP, huF⟩ v huv hrem ↦ ?_⟩
    · intro hvF
      exact hnhit (hitsFort_iff_nonempty_inter.mpr ⟨v,
        hv.elim (fun hvu ↦ Or.inr (Set.mem_biUnion hu hvu)) (fun hvu ↦ Or.inl (hvu ▸ hu)), hvF⟩)
    · by_contra hvFc
      have hvF : v ∈ F := not_not.mp hvFc
      have huN : u ∈ openSetNeighborhood G F := mem_openSetNeighborhood.mpr ⟨⟨v, hvF, huv⟩, huF⟩
      have hcard := (hF.2 u ⟨huN, huP⟩).2
      have hsub : G.neighborSet u ∩ F ⊆ {v} := fun w ⟨huw, hwF⟩ ↦ by
        by_contra hwv
        exact hrem ⟨huw, hwv⟩ hwF
      have hle : (G.neighborSet u ∩ F).ncard ≤ ({v} : Set V).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton v)
      rw [Set.ncard_singleton] at hle
      omega
  have hsub : ρ.monitoredSet V_P ⊆ Fᶜ := ρ.monitoredSet_le hclosed
  rw [hmon] at hsub
  obtain ⟨v, hv⟩ := hF.1
  exact hsub (Set.mem_univ v) hv

/-- Every `k`-capacitated power dominating function hits every zero-injection fort of `(G, V_P)`. -/
theorem isKCapPowerDom_imp_hitsFort_of_isZIFort {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) {F : Set V} (hF : IsZIFort G V_P F) :
    HitsFort ρ F :=
  hitsFort_of_monitoredSet_eq_univ_of_isZIFort hρ.2 hF

/-- Every `k`-capacitated power dominating function hits every classical fort of `G`. -/
theorem isKCapPowerDom_imp_hitsFort_of_isFort {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) {F : Set V} (hF : IsFort G F) :
    HitsFort ρ F :=
  isKCapPowerDom_imp_hitsFort_of_isZIFort hρ (hF.isZIFort V_P)

/-- On a finite graph, `ρ` monitors all vertices iff `ρ` hits every minimal zero-injection fort
of `(G, V_P)`. -/
theorem monitoredSet_eq_univ_iff_forall_minimalZIForts [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {ρ : DomAssignment G} :
    ρ.monitoredSet V_P = Set.univ ↔ ∀ F ∈ minimalZIForts G V_P, HitsFort ρ F := by
  refine ⟨fun hmon F hF ↦ hitsFort_of_monitoredSet_eq_univ_of_isZIFort hmon hF.1, fun hhit ↦ ?_⟩
  by_contra hne
  obtain ⟨F', hF'min, hF'sub⟩ :=
    exists_mem_minimalZIForts_subset (isZIFort_compl_monitoredSet hne)
  exact not_hitsFort_compl_monitoredSet V_P ρ ((hhit F' hF'min).mono hF'sub)

/-- **Repaired zero-injection fort characterization of CPDS**: on a finite graph, a
`k`-capacitated function `ρ` is a `k`-capacitated power dominating function of `(G, V_P)` if and
only if `ρ` hits every minimal zero-injection fort `F ∈ minimalZIForts G V_P`. -/
theorem isKCapPowerDom_iff_forall_minimalZIForts [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {ρ : DomAssignment G} (hcap : ρ.IsKCapacitated k) :
    ρ.IsKCapPowerDom V_P k ↔ ∀ F ∈ minimalZIForts G V_P, HitsFort ρ F := by
  rw [DomAssignment.isKCapPowerDom_iff, monitoredSet_eq_univ_iff_forall_minimalZIForts]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcap, h⟩⟩

/-- Expanded form of the repaired zero-injection fort characterization of CPDS. -/
theorem isKCapPowerDom_iff_forall_minimalZIForts_mem [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k : ℕ} {ρ : DomAssignment G} (hcap : ρ.IsKCapacitated k) :
    ρ.IsKCapPowerDom V_P k ↔
      ∀ F ∈ minimalZIForts G V_P,
        (ρ.dom ∩ F).Nonempty ∨ ∃ u ∈ openSetNeighborhood G F ∩ ρ.dom, (ρ u ∩ F).Nonempty :=
  isKCapPowerDom_iff_forall_minimalZIForts hcap

/-- Non-minimal zero-injection fort characterization of CPDS (for lazy-constraint separation). -/
theorem isKCapPowerDom_iff_forall_isZIFort [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {ρ : DomAssignment G} (hcap : ρ.IsKCapacitated k) :
    ρ.IsKCapPowerDom V_P k ↔ ∀ F : Set V, IsZIFort G V_P F → HitsFort ρ F :=
  ⟨fun hρ _ hF ↦ isKCapPowerDom_imp_hitsFort_of_isZIFort hρ hF,
    fun h ↦ (isKCapPowerDom_iff_forall_minimalZIForts hcap).mpr fun F hF ↦ h F hF.1⟩

/-- Specialization to all zero-injection vertices (`V_P = Set.univ`): a `k`-capacitated function
`ρ` is a `k`-capacitated power dominating function of `(G, Set.univ)` iff it hits every classical
minimal fort `F ∈ minimalForts G`. -/
theorem isKCapPowerDom_univ_iff_forall_minimalForts [Finite V] {G : SimpleGraph V} {k : ℕ}
    {ρ : DomAssignment G} (hcap : ρ.IsKCapacitated k) :
    ρ.IsKCapPowerDom Set.univ k ↔
      ∀ F ∈ minimalForts G,
        (ρ.dom ∩ F).Nonempty ∨ ∃ u ∈ openSetNeighborhood G F ∩ ρ.dom, (ρ u ∩ F).Nonempty := by
  rw [isKCapPowerDom_iff_forall_minimalZIForts_mem hcap, minimalZIForts_univ]

/-- Zero-injection fort characterization of uncapacitated power dominating sets for arbitrary
zero-injection vertex sets `V_P`. -/
theorem isPowerDomSet_iff_forall_minimalZIForts [Finite V] {G : SimpleGraph V} {V_P S : Set V} :
    IsPowerDomSet G V_P S ↔
      ∀ F ∈ minimalZIForts G V_P, (S ∩ G.setClosedNeighborSet F).Nonempty := by
  rw [isPowerDomSet_iff, monitoredSet_eq_univ_iff_forall_minimalZIForts]
  simp only [hitsFort_fullOfSet_iff]

/-- **Bozeman et al. (2019) characterization of classical uncapacitated power dominating sets**:
on a finite graph with `V_P = Set.univ`, `S` is a power dominating set iff `S` intersects the
closed neighborhood of every minimal fort of `G`. -/
theorem isPowerDomSet_univ_iff_forall_minimalForts [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsPowerDomSet G Set.univ S ↔ ∀ F ∈ minimalForts G, (S ∩ G.setClosedNeighborSet F).Nonempty := by
  rw [isPowerDomSet_iff_forall_minimalZIForts, minimalZIForts_univ]

private lemma nonempty_inter_iff_one_le_sum_binary [Finite V] {s : V → ℤ}
    (hs : ∀ v : V, s v = 0 ∨ s v = 1) (A : Set V) :
    ({v | s v = 1} ∩ A).Nonempty ↔ 1 ≤ ∑ v ∈ (Set.toFinite A).toFinset, s v := by
  classical
  let T := (Set.toFinite A).toFinset
  have hnonneg : ∀ v ∈ T, (0 : ℤ) ≤ s v := fun v _ ↦ by
    rcases hs v with h0 | h1 <;> omega
  refine ⟨fun ⟨v, hv1, hvA⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hvT : v ∈ T := (Set.Finite.mem_toFinset _).mpr hvA
    have h1 : s v = 1 := hv1
    exact h1 ▸ Finset.single_le_sum hnonneg hvT
  · by_contra hdisj
    have hzero : ∀ v ∈ T, s v = 0 := fun v hvT ↦ by
      have hvA : v ∈ A := (Set.Finite.mem_toFinset _).mp hvT
      rcases hs v with h0 | h1
      · exact h0
      · exact absurd ⟨v, h1, hvA⟩ hdisj
    have hsum0 : ∑ v ∈ T, s v = 0 := Finset.sum_eq_zero hzero
    change 1 ≤ ∑ v ∈ T, s v at hsum
    omega

/-- Hitting-set inequality characterization of uncapacitated power dominating sets in terms of
minimal zero-injection forts. -/
theorem isPowerDomSet_iff_forall_minimalZIForts_sum [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {s : V → ℤ} (hs : ∀ v : V, s v = 0 ∨ s v = 1) :
    IsPowerDomSet G V_P {v | s v = 1} ↔
      ∀ F ∈ minimalZIForts G V_P,
        1 ≤ ∑ v ∈ (Set.toFinite (G.setClosedNeighborSet F)).toFinset, s v := by
  rw [isPowerDomSet_iff_forall_minimalZIForts]
  exact forall₂_congr fun F _ ↦ nonempty_inter_iff_one_le_sum_binary hs _

/-- Hitting-set inequality form of Bozeman's characterization of uncapacitated power dominating sets
using minimal forts. -/
theorem isPowerDomSet_univ_iff_forall_minimalForts_sum [Finite V] {G : SimpleGraph V}
    {s : V → ℤ} (hs : ∀ v : V, s v = 0 ∨ s v = 1) :
    IsPowerDomSet G Set.univ {v | s v = 1} ↔
      ∀ F ∈ minimalForts G, 1 ≤ ∑ v ∈ (Set.toFinite (G.setClosedNeighborSet F)).toFinset, s v := by
  rw [isPowerDomSet_iff_forall_minimalZIForts_sum hs, minimalZIForts_univ]

/-- Variational formula for `pdsNumber G Set.univ` via minimal forts. -/
theorem pdsNumber_eq_sInf_minimalForts [Finite V] (G : SimpleGraph V) :
    pdsNumber G Set.univ = sInf (Set.ncard '' {S : Set V | S.Finite ∧
      ∀ F ∈ minimalForts G, (S ∩ G.setClosedNeighborSet F).Nonempty}) := by
  rw [pdsNumber_def]; congr 1; ext n
  exact exists_congr fun S ↦ and_congr_left fun _ ↦
    and_congr_right fun _ ↦ isPowerDomSet_univ_iff_forall_minimalForts

end ZeroInjectionForts

/-! ### 3. Counterexample on Connected $P_3$ and Optimal CPDS Evaluation -/

section CounterexampleP3

/-- The 3-vertex path graph `SimpleGraph.pathGraph 3` ($0 - 1 - 2$) is connected. -/
theorem pathGraph_three_connected : (SimpleGraph.pathGraph 3).Connected := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have h0 : ∀ v : Fin 3, (SimpleGraph.pathGraph 3).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Nonempty proper zero-injection vertex set $\{0, 2\}$ on `SimpleGraph.pathGraph 3`. -/
def p3VP : Set (Fin 3) := {0, 2}

@[simp]
theorem p3VP_nonempty : p3VP.Nonempty := ⟨0, Or.inl rfl⟩

/-- `1`-capacitated assignment on `SimpleGraph.pathGraph 3` with `dom = {1}` and
`neighbors 1 = {0}`. -/
def p3CounterRho : DomAssignment (SimpleGraph.pathGraph 3) where
  dom := {1}
  neighbors u := if u = 1 then {0} else ∅
  neighbors_subset_of_mem u hu v hv := by
    rcases Set.mem_singleton_iff.mp hu with rfl
    simp only [↓reduceIte, Set.mem_singleton_iff] at hv
    subst hv; simp [SimpleGraph.pathGraph_adj]
  neighbors_eq_empty_of_notMem u hu :=
    ite_eq_right_iff.mpr fun h ↦ (hu (Set.mem_singleton_iff.mpr h)).elim

@[simp]
theorem p3CounterRho_dom : p3CounterRho.dom = {1} := rfl

@[simp]
theorem p3CounterRho_apply (u : Fin 3) :
    p3CounterRho u = if u = 1 then {0} else ∅ := rfl

private lemma p3_adj_iff (u v : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]

private lemma isFort_pathGraph_three_pair :
    IsFort (SimpleGraph.pathGraph 3) ({0, 2} : Set (Fin 3)) := by
  rw [isFort_iff_ncard]
  refine ⟨⟨0, Or.inl rfl⟩, fun v hv ↦ ?_⟩
  have hv1 : v = 1 := by
    obtain ⟨_, hvmem⟩ := mem_openSetNeighborhood.mp hv
    fin_cases v <;> simp_all
  subst hv1
  have hset : (SimpleGraph.pathGraph 3).neighborSet 1 ∩ ({0, 2} : Set (Fin 3)) = {0, 2} := by
    ext w; fin_cases w <;> simp [p3_adj_iff]
  rw [hset, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]

private lemma absurd_fort_unique_nb {F : Set (Fin 3)}
    (hF : ∀ v ∈ openSetNeighborhood (SimpleGraph.pathGraph 3) F,
      2 ≤ ((SimpleGraph.pathGraph 3).neighborSet v ∩ F).ncard)
    {a b : Fin 3} (haF : a ∉ F) (hbF : b ∈ F) (hab : (SimpleGraph.pathGraph 3).Adj a b)
    (hsub : (SimpleGraph.pathGraph 3).neighborSet a ∩ F ⊆ {b}) : False := by
  have haN : a ∈ openSetNeighborhood (SimpleGraph.pathGraph 3) F :=
    mem_openSetNeighborhood.mpr ⟨⟨b, hbF, hab⟩, haF⟩
  have hle := (Set.ncard_le_ncard hsub (Set.finite_singleton b)).trans_eq (Set.ncard_singleton b)
  have := hF a haN; omega

private lemma pair_subset_of_isFort_pathGraph_three {F : Set (Fin 3)}
    (hF : IsFort (SimpleGraph.pathGraph 3) F) : ({0, 2} : Set (Fin 3)) ⊆ F := by
  rw [isFort_iff_ncard] at hF
  have h0 : (0 : Fin 3) ∈ F := by
    by_contra h0F
    by_cases h1F : (1 : Fin 3) ∈ F
    · exact absurd_fort_unique_nb hF.2 h0F h1F (by simp [p3_adj_iff])
        fun w ⟨haw, _⟩ ↦ by fin_cases w <;> simp_all [p3_adj_iff]
    · obtain ⟨w, hwF⟩ := hF.1
      have hw2 : w = 2 := by fin_cases w <;> simp_all
      subst hw2
      exact absurd_fort_unique_nb hF.2 h1F hwF (by simp [p3_adj_iff])
        fun w ⟨haw, hw⟩ ↦ by fin_cases w <;> simp_all [p3_adj_iff]
  have h2 : (2 : Fin 3) ∈ F := by
    by_contra h2F
    by_cases h1F : (1 : Fin 3) ∈ F
    · exact absurd_fort_unique_nb hF.2 h2F h1F (by simp [p3_adj_iff])
        fun w ⟨haw, _⟩ ↦ by fin_cases w <;> simp_all [p3_adj_iff]
    · exact absurd_fort_unique_nb hF.2 h1F h0 (by simp [p3_adj_iff])
        fun w ⟨haw, hw⟩ ↦ by fin_cases w <;> simp_all [p3_adj_iff]
  intro v hv; rcases hv with rfl | rfl <;> assumption

/-- The unique minimal classical fort of `SimpleGraph.pathGraph 3` is `{0, 2}`. -/
theorem minimalForts_pathGraph_three :
    minimalForts (SimpleGraph.pathGraph 3) = {({0, 2} : Set (Fin 3))} := by
  ext F; simp only [mem_minimalForts, Set.mem_singleton_iff]
  refine ⟨fun ⟨hF, hmin⟩ ↦ ?_, ?_⟩
  · have hsub : ({0, 2} : Set (Fin 3)) ⊆ F := pair_subset_of_isFort_pathGraph_three hF
    by_contra hne
    exact hmin {0, 2} ⟨hsub, fun hback ↦ hne (Set.Subset.antisymm hback hsub)⟩
      isFort_pathGraph_three_pair
  · rintro rfl
    refine ⟨isFort_pathGraph_three_pair, fun F' ⟨hsub, hnsub⟩ hF' ↦
      hnsub (pair_subset_of_isFort_pathGraph_three hF')⟩

/-- Positive witness: `p3CounterRho` is `1`-capacitated. -/
theorem isKCapacitated_p3CounterRho : p3CounterRho.IsKCapacitated 1 := by
  rw [DomAssignment.isKCapacitated_iff_ncard]
  intro u hu
  rw [p3CounterRho_dom, Set.mem_singleton_iff] at hu
  subst hu
  simp [Set.ncard_singleton]

/-- `p3CounterRho` satisfies the classical-fort hitting condition for every minimal fort of
`SimpleGraph.pathGraph 3`. -/
theorem forall_minimalForts_hitsFort_p3CounterRho :
    ∀ F ∈ minimalForts (SimpleGraph.pathGraph 3),
      (p3CounterRho.dom ∩ F).Nonempty ∨
        ∃ u ∈ openSetNeighborhood (SimpleGraph.pathGraph 3) F ∩ p3CounterRho.dom,
          (p3CounterRho u ∩ F).Nonempty := by
  rw [minimalForts_pathGraph_three]
  rintro F rfl
  refine Or.inr ⟨1, ⟨mem_openSetNeighborhood.mpr ⟨⟨0, Or.inl rfl,
    (p3_adj_iff 1 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, by decide⟩, rfl⟩,
    0, by simp [p3CounterRho]⟩

/-- The monitored set of `p3CounterRho` with respect to `p3VP = {0, 2}` is `{0, 1}`. -/
theorem monitoredSet_p3CounterRho : p3CounterRho.monitoredSet p3VP = {0, 1} := by
  refine Set.Subset.antisymm (p3CounterRho.monitoredSet_le ⟨?_, ?_⟩) ?_
  · intro u hu v hv
    rw [p3CounterRho_dom, Set.mem_singleton_iff] at hu; subst hu
    rcases hv with hv | hv
    · simp only [p3CounterRho_apply, ↓reduceIte, Set.mem_singleton_iff] at hv; exact Or.inl hv
    · exact Or.inr hv
  · intro u ⟨huP, hu01⟩ v huv hrem
    have hu0 : u = 0 := by
      rcases hu01 with rfl | rfl
      · rfl
      · simp [p3VP] at huP
    subst hu0
    fin_cases v
    · exact absurd huv (by decide)
    · exact Or.inr rfl
    · exact absurd huv (by simp [p3_adj_iff])
  · intro v hv; rcases hv with rfl | rfl
    · exact p3CounterRho.mem_monitoredSet_of_mem_apply (u := 1) (by simp [p3CounterRho])
    · exact p3CounterRho.mem_monitoredSet_self (by simp [p3CounterRho])

/-- `p3CounterRho` fails to be a `1`-capacitated power dominating function of
`(SimpleGraph.pathGraph 3, p3VP)`. -/
theorem not_isKCapPowerDom_p3CounterRho : ¬ p3CounterRho.IsKCapPowerDom p3VP 1 := by
  intro h; have h2 : (2 : Fin 3) ∈ p3CounterRho.monitoredSet p3VP := h.2 ▸ Set.mem_univ 2
  rw [monitoredSet_p3CounterRho] at h2; simp at h2

/-- Bundled counterexample witnessing the omitted zero-injection restriction on classical forts:
on the connected graph `SimpleGraph.pathGraph 3`, with nonempty `p3VP = {0, 2}` and positive
capacity `k = 1`, `p3CounterRho` is `1`-capacitated and satisfies the classical-fort hitting
condition for every `F ∈ minimalForts (SimpleGraph.pathGraph 3)`, yet is not a `1`-capacitated
power dominating function of `(SimpleGraph.pathGraph 3, p3VP)`. -/
theorem not_literal_prop_fort_cpds_pathGraph_three :
    (SimpleGraph.pathGraph 3).Connected ∧
    p3VP.Nonempty ∧
    0 < (1 : ℕ) ∧
    p3CounterRho.IsKCapacitated 1 ∧
    (∀ F ∈ minimalForts (SimpleGraph.pathGraph 3),
      (p3CounterRho.dom ∩ F).Nonempty ∨
        ∃ u ∈ openSetNeighborhood (SimpleGraph.pathGraph 3) F ∩ p3CounterRho.dom,
          (p3CounterRho u ∩ F).Nonempty) ∧
    ¬ p3CounterRho.IsKCapPowerDom p3VP 1 :=
  ⟨pathGraph_three_connected, p3VP_nonempty, Nat.zero_lt_one, isKCapacitated_p3CounterRho,
    forall_minimalForts_hitsFort_p3CounterRho, not_isKCapPowerDom_p3CounterRho⟩

/-- Universal refutation of the classical-fort characterization for general zero-injection sets
`V_P`, even under connectedness, `V_P.Nonempty`, and `0 < k`. -/
theorem not_literal_prop_fort_cpds :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
        (ρ : DomAssignment G),
        G.Connected → V_P.Nonempty → 0 < k → ρ.IsKCapacitated k →
          (∀ F ∈ minimalForts G, HitsFort ρ F) → ρ.IsKCapPowerDom V_P k) := by
  intro h
  exact not_isKCapPowerDom_p3CounterRho (h (Fin 3) (SimpleGraph.pathGraph 3) p3VP 1 p3CounterRho
    pathGraph_three_connected p3VP_nonempty Nat.zero_lt_one isKCapacitated_p3CounterRho
    forall_minimalForts_hitsFort_p3CounterRho)

private lemma isZIFort_p3VP_singleton {e : Fin 3} (he : e = 0 ∨ e = 2) :
    IsZIFort (SimpleGraph.pathGraph 3) p3VP ({e} : Set (Fin 3)) := by
  rw [isZIFort_iff_ncard]
  refine ⟨Set.singleton_nonempty e, fun v ⟨hvN, hvP⟩ ↦ ?_⟩
  obtain ⟨⟨w, hwe, hvw⟩, hve⟩ := mem_openSetNeighborhood.mp hvN
  rw [Set.mem_singleton_iff] at hwe; subst hwe
  rcases he with rfl | rfl <;> fin_cases v <;> simp_all [p3VP, p3_adj_iff]

/-- Sharpness witness: `{0}` is a `p3VP`-fort of `SimpleGraph.pathGraph 3` that is not a
classical fort (and is not hit by `p3CounterRho`). -/
theorem isZIFort_p3VP_singleton_zero :
    IsZIFort (SimpleGraph.pathGraph 3) p3VP ({0} : Set (Fin 3)) :=
  isZIFort_p3VP_singleton (Or.inl rfl)

/-- Sharpness witness: `{2}` is a `p3VP`-fort of `SimpleGraph.pathGraph 3`. -/
theorem isZIFort_p3VP_singleton_two :
    IsZIFort (SimpleGraph.pathGraph 3) p3VP ({2} : Set (Fin 3)) :=
  isZIFort_p3VP_singleton (Or.inr rfl)

theorem not_isFort_singleton_zero : ¬ IsFort (SimpleGraph.pathGraph 3) ({0} : Set (Fin 3)) :=
  fun h ↦ by have hsub := pair_subset_of_isFort_pathGraph_three h; simp at hsub

private lemma hit_endpoint_of_hitsFort {ρ : DomAssignment (SimpleGraph.pathGraph 3)}
    {e : Fin 3} (he : e = 0 ∨ e = 2) (hhit : HitsFort ρ ({e} : Set (Fin 3))) :
    e ∈ ρ.dom ∨ (1 ∈ ρ.dom ∧ e ∈ ρ 1) := by
  rw [hitsFort_iff_nonempty_inter] at hhit
  obtain ⟨v, hv | hv, hve⟩ := hhit
  · rw [Set.mem_singleton_iff] at hve; exact Or.inl (hve ▸ hv)
  · rw [Set.mem_singleton_iff] at hve; subst hve
    obtain ⟨u, hu, heu⟩ := Set.mem_iUnion₂.mp hv
    have hadj := ρ.apply_subset_neighborSet u heu
    have hu1 : u = 1 := by rcases he with rfl | rfl <;> fin_cases u <;> simp_all [p3_adj_iff]
    exact Or.inr ⟨hu1 ▸ hu, hu1 ▸ heu⟩

/-- Exact optimal CPDS value on `(SimpleGraph.pathGraph 3, p3VP)` at capacity `k = 1`:
`cpdsNumber (SimpleGraph.pathGraph 3) p3VP 1 = 2`. -/
theorem cpdsNumber_pathGraph_three_p3VP_one :
    cpdsNumber (SimpleGraph.pathGraph 3) p3VP 1 = 2 := by
  refine le_antisymm ?_ (le_cpdsNumber_iff.mpr fun ρ hρ ↦ ?_)
  · let ρ₂ := DomAssignment.emptyOfSet (SimpleGraph.pathGraph 3) p3VP
    have hcap : ρ₂.IsKCapacitated 1 := fun u _ ↦ ⟨Set.finite_empty, by simp [ρ₂]⟩
    have hmon : ρ₂.monitoredSet p3VP = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
      fin_cases v
      · exact ρ₂.mem_monitoredSet_self (Or.inl rfl)
      · refine ρ₂.mem_monitoredSet_of_prop (u := 0) (Or.inl rfl)
          (ρ₂.mem_monitoredSet_self (Or.inl rfl))
          ((p3_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)) fun w ⟨haw, hwne⟩ ↦ ?_
        fin_cases w <;> simp_all [p3_adj_iff]
      · exact ρ₂.mem_monitoredSet_self (Or.inr rfl)
    have hdom : ρ₂.dom.ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)
    exact (cpdsNumber_le_of_isKCapPowerDom ⟨hcap, hmon⟩).trans_eq hdom
  · have hc0 := hit_endpoint_of_hitsFort (Or.inl rfl)
      (isKCapPowerDom_imp_hitsFort_of_isZIFort hρ isZIFort_p3VP_singleton_zero)
    have hc2 := hit_endpoint_of_hitsFort (Or.inr rfl)
      (isKCapPowerDom_imp_hitsFort_of_isZIFort hρ isZIFort_p3VP_singleton_two)
    by_contra hlt
    have hle1 : ρ.dom.ncard ≤ 1 := by omega
    have huniq : ∀ a b : Fin 3, a ∈ ρ.dom → b ∈ ρ.dom → a = b := fun a b ha hb ↦ by
      by_contra hne
      have h2le : 2 ≤ ρ.dom.ncard := by
        simpa [Set.ncard_pair hne] using
          Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
            (Set.toFinite ρ.dom)
      omega
    rcases hc0 with h0 | ⟨h1, h01⟩ <;> rcases hc2 with h2 | ⟨h1', h21⟩
    · exact absurd (huniq 0 2 h0 h2) (by decide)
    · exact absurd (huniq 0 1 h0 h1') (by decide)
    · exact absurd (huniq 1 2 h1 h2) (by decide)
    · have hsub : ({0, 2} : Set (Fin 3)) ⊆ ρ 1 :=
        Set.insert_subset h01 (Set.singleton_subset_iff.mpr h21)
      have h2le : 2 ≤ (ρ 1).ncard := by
        simpa [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)] using
          Set.ncard_le_ncard hsub (Set.toFinite (ρ 1))
      have h1cap := (DomAssignment.isKCapacitated_iff_ncard.mp hρ.1) 1 h1
      omega

/-- Under all zero-injection vertices `V_P = Set.univ`, `p3CounterRho` is a `1`-capacitated
power dominating function of `SimpleGraph.pathGraph 3`. -/
theorem isKCapPowerDom_p3CounterRho_univ : p3CounterRho.IsKCapPowerDom Set.univ 1 := by
  refine (isKCapPowerDom_univ_iff_forall_minimalForts isKCapacitated_p3CounterRho).mpr ?_
  exact forall_minimalForts_hitsFort_p3CounterRho

/-- Under `V_P = Set.univ`, the optimal `1`-capacitated CPDS value on `SimpleGraph.pathGraph 3`
drops from `2` to `1`. -/
theorem cpdsNumber_pathGraph_three_univ_one :
    cpdsNumber (SimpleGraph.pathGraph 3) Set.univ 1 = 1 := by
  refine le_antisymm ?_ (le_cpdsNumber_iff.mpr fun ρ hρ ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_)
  · simpa [p3CounterRho, Set.ncard_singleton] using
      cpdsNumber_le_of_isKCapPowerDom isKCapPowerDom_p3CounterRho_univ
  · have hmon : ρ.monitoredSet Set.univ = ∅ :=
      DomAssignment.monitoredSet_empty_iff.mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)
    exact (show (0 : Fin 3) ∈ (∅ : Set (Fin 3)) by rw [← hmon, hρ.2]; trivial)

end CounterexampleP3

end Papers.arxiv_2605_18533
