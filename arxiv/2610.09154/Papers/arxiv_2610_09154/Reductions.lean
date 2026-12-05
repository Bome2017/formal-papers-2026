module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.RepresentativeSet

/-!
# Polynomial Reduction from List Coloring to the Double-Partition Coloring Problem

This module formalizes the List Coloring Problem (LCP), its specialization to the Vertex Coloring
Problem (VCP), and the bidirectional color-preserving reduction from LCP to the Double-Partition
Coloring Problem (DPCP) from `arXiv:2610.09154v1` under standard Lean axioms.

## Main declarations

- **List Coloring Problem & VCP specialization (`Papers.arxiv_2610_09154`)**:
  `IsListColoring`, `IsListColorable`, `lcpChromaticNumber`, `isListColoring_univ_iff`,
  `isListColorable_univ_nat_iff`, `lcpChromaticNumber_univ_nat`.
- **LCP-to-DPCP reduction (`Papers.arxiv_2610_09154`)**:
  `LCPVert`, `lcpVertPart`, `lcpColorPart`, `lcpGraph`, `lcpVertPartition`, `lcpColorPartition`,
  `lcpColorPartition_eq_range`, `isPartition_lcpVertPartition`, `isPartition_lcpColorPartition`,
  `isClique_lcpVertPart`, `lcpToDPCPColoring`,
  `IsListColoring.isDoublePartitionColoring_lcpToDPCPColoring`,
  `IsListColoring.usedColors_lcpToDPCPColoring`, `dpcpToLCPColoring`,
  `isListColoring_dpcpToLCPColoring`, `dpcpToLCPRangeEquiv`, `ncard_range_dpcpToLCPColoring`,
  `isListColorable_iff_isDoublePartitionColorable`,
  `lcpChromaticNumber_eq_doublePartitionChromaticNumber`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{sec.preliminaries}` (lines 385–400): `IsListColoring`, `IsListColorable`,
  `lcpChromaticNumber`, `isListColorable_univ_nat_iff`, `lcpChromaticNumber_univ_nat`.
- `\label{sec:definition:dpcp}` (lines 455–499): `lcpGraph`, `lcpVertPartition`,
  `lcpColorPartition`, `lcpToDPCPColoring`, `dpcpToLCPColoring`, `dpcpToLCPRangeEquiv`,
  `isListColorable_iff_isDoublePartitionColorable`,
  `lcpChromaticNumber_eq_doublePartitionChromaticNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. List Coloring Problem (LCP) and VCP Specialization -/

section ListColoring

variable {V C : Type*} {G : SimpleGraph V} {L : V → Set C}

/-- A total map `c : V → C` is a *list coloring* of `G` with respect to admissible color lists
`L : V → Set C` if adjacent vertices receive distinct colors and `c v ∈ L v` for all `v : V`. -/
def IsListColoring (G : SimpleGraph V) (L : V → Set C) (c : V → C) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧ ∀ v : V, c v ∈ L v

theorem isListColoring_def (G : SimpleGraph V) (L : V → Set C) (c : V → C) :
    IsListColoring G L c = ((∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧ ∀ v : V, c v ∈ L v) := rfl

@[grind =]
theorem isListColoring_iff {c : V → C} :
    IsListColoring G L c ↔ (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧ ∀ v : V, c v ∈ L v := Iff.rfl

/-- `(G, L)` is *`k`-list-colorable* if it admits a list coloring `c : V → C` whose image
`Set.range c` is finite of cardinality at most `k`. -/
def IsListColorable (G : SimpleGraph V) (L : V → Set C) (k : ℕ) : Prop :=
  ∃ c : V → C, IsListColoring G L c ∧ (Set.range c).Finite ∧ (Set.range c).ncard ≤ k

theorem isListColorable_def (G : SimpleGraph V) (L : V → Set C) (k : ℕ) :
    IsListColorable G L k =
      (∃ c : V → C, IsListColoring G L c ∧ (Set.range c).Finite ∧ (Set.range c).ncard ≤ k) := rfl

@[grind =]
theorem isListColorable_iff {k : ℕ} :
    IsListColorable G L k ↔
      ∃ c : V → C, IsListColoring G L c ∧ (Set.range c).Finite ∧ (Set.range c).ncard ≤ k :=
  Iff.rfl

/-- Monotonicity of `IsListColorable` in the color budget `k`. -/
theorem IsListColorable.mono {k m : ℕ} (hkm : k ≤ m) (hc : IsListColorable G L k) :
    IsListColorable G L m :=
  let ⟨c, hlc, hfin, hle⟩ := hc; ⟨c, hlc, hfin, hle.trans hkm⟩

/-- The *list-coloring chromatic number* `lcpChromaticNumber G L : ℕ∞` is the minimum number of
colors `k : ℕ` required by a list coloring of `(G, L)`, or `⊤` when infeasible. -/
noncomputable def lcpChromaticNumber (G : SimpleGraph V) (L : V → Set C) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (IsListColorable G L), (k : ℕ∞)

theorem lcpChromaticNumber_def (G : SimpleGraph V) (L : V → Set C) :
    lcpChromaticNumber G L = ⨅ k ∈ Set.ofPred (IsListColorable G L), (k : ℕ∞) := rfl

/-- Any `k`-list-colorable instance satisfies `lcpChromaticNumber G L ≤ k`. -/
theorem IsListColorable.lcpChromaticNumber_le {k : ℕ} (hc : IsListColorable G L k) :
    lcpChromaticNumber G L ≤ k := iInf₂_le k hc

/-- `lcpChromaticNumber G L ≤ k` holds if and only if `(G, L)` is `k`-list-colorable. -/
@[simp, grind =]
theorem lcpChromaticNumber_le_iff {k : ℕ} :
    lcpChromaticNumber G L ≤ k ↔ IsListColorable G L k := by
  refine ⟨fun h ↦ ?_, IsListColorable.lcpChromaticNumber_le⟩
  have hne : (Set.ofPred (IsListColorable G L)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : lcpChromaticNumber G L = ⊤ := by simp [lcpChromaticNumber, hemp]
    exact (ENat.natCast_lt_top k).not_ge (htop ▸ h)
  have hsInf : ((sInf (Set.ofPred (IsListColorable G L)) : ℕ) : ℕ∞) = lcpChromaticNumber G L :=
    ENat.natCast_sInf hne
  have hmem := Nat.sInf_mem hne
  rw [Set.mem_ofPred_eq] at hmem
  exact hmem.mono (Nat.cast_le.mp (hsInf.trans_le h))

/-- When every vertex admits the full palette `Set.univ`, list colorings coincide with proper total
vertex colorings of `G`. -/
@[simp, grind =]
theorem isListColoring_univ_iff {c : V → C} :
    IsListColoring G (fun _ : V ↦ (Set.univ : Set C)) c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  simp [IsListColoring]

/-- On unrestricted lists `L = fun _ ↦ Set.univ` over `ℕ`, `k`-list-colorability coincides with
classical vertex `k`-colorability `G.Colorable k`. -/
@[simp, grind =]
theorem isListColorable_univ_nat_iff {k : ℕ} :
    IsListColorable G (fun _ : V ↦ (Set.univ : Set ℕ)) k ↔ G.Colorable k := by
  refine ⟨?_, fun ⟨C⟩ ↦ ?_⟩
  · rintro ⟨c, hc, hfin, hle⟩
    have : Finite (Set.range c) := hfin.to_subtype
    let _ := Fintype.ofFinite (Set.range c)
    have hcard : Fintype.card (Set.range c) ≤ k := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let e := Fintype.equivFin (Set.range c)
    refine ⟨Coloring.mk (fun v ↦ Fin.castLE hcard (e ⟨c v, v, rfl⟩)) fun hadj heq ↦ ?_⟩
    exact hc.1 hadj (congrArg Subtype.val (e.injective (Fin.castLE_injective hcard heq)))
  · let c : V → ℕ := fun v ↦ (C v).val
    have hsub : Set.range c ⊆ Fin.val '' (Set.univ : Set (Fin k)) := by
      rintro _ ⟨v, rfl⟩; exact ⟨C v, trivial, rfl⟩
    have hfin_img : (Fin.val '' (Set.univ : Set (Fin k))).Finite := Set.finite_univ.image Fin.val
    refine ⟨c, ⟨fun _ _ hadj heq ↦ C.valid hadj (Fin.ext heq), fun _ ↦ trivial⟩,
      hfin_img.subset hsub, (Set.ncard_le_ncard hsub hfin_img).trans_eq ?_⟩
    rw [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On unrestricted lists `L = fun _ ↦ Set.univ` over `ℕ`, the LCP chromatic number recovers the
classical chromatic number `G.chromaticNumber`. -/
@[simp, grind =]
theorem lcpChromaticNumber_univ_nat (G : SimpleGraph V) :
    lcpChromaticNumber G (fun _ : V ↦ (Set.univ : Set ℕ)) = G.chromaticNumber := by
  rw [lcpChromaticNumber_def, chromaticNumber_eq_biInf]
  simp only [Set.mem_ofPred_eq, isListColorable_univ_nat_iff]

end ListColoring

/-! ### 2. LCP-to-DPCP Reduction -/

section LCPToDPCP

variable {V C α : Type*} {G : SimpleGraph V} {L : V → Set C}

/-- Vertex type `\tilde{V} = {(v, k) : v ∈ V, k ∈ L v}` of the DPCP graph associated with `(G, L)`.
-/
abbrev LCPVert (L : V → Set C) : Type _ := {x : V × C // x.2 ∈ L x.1}

/-- The fiber `P_v = {(v', k) ∈ LCPVert L | v' = v}` of admissible vertex-color pairs over `v`. -/
def lcpVertPart (L : V → Set C) (v : V) : Set (LCPVert L) := {x : LCPVert L | x.1.1 = v}

theorem lcpVertPart_def (L : V → Set C) (v : V) :
    lcpVertPart L v = {x : LCPVert L | x.1.1 = v} := rfl

@[simp, grind =]
theorem mem_lcpVertPart_iff {v : V} {x : LCPVert L} : x ∈ lcpVertPart L v ↔ x.1.1 = v := Iff.rfl

/-- The fiber `Q_k = {(v, k') ∈ LCPVert L | k' = k}` of admissible vertex-color pairs with color
`k`. -/
def lcpColorPart (L : V → Set C) (k : C) : Set (LCPVert L) := {x : LCPVert L | x.1.2 = k}

theorem lcpColorPart_def (L : V → Set C) (k : C) :
    lcpColorPart L k = {x : LCPVert L | x.1.2 = k} := rfl

@[simp, grind =]
theorem mem_lcpColorPart_iff {k : C} {x : LCPVert L} : x ∈ lcpColorPart L k ↔ x.1.2 = k := Iff.rfl

/-- The auxiliary graph `\tilde{G}` of an LCP instance `(G, L)` on `LCPVert L`, with `(v₁, k₁)` and
`(v₂, k₂)` adjacent if and only if `G.Adj v₁ v₂` or `k₁ ≠ k₂`. -/
def lcpGraph (G : SimpleGraph V) (L : V → Set C) : SimpleGraph (LCPVert L) where
  Adj x y := G.Adj x.1.1 y.1.1 ∨ x.1.2 ≠ y.1.2
  symm := ⟨fun _ _ h ↦ h.elim (fun hadj ↦ Or.inl hadj.symm) fun hne ↦ Or.inr hne.symm⟩
  loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x.1.1) fun hne ↦ hne rfl⟩

theorem lcpGraph_def (G : SimpleGraph V) (L : V → Set C) :
    (lcpGraph G L).Adj = fun x y : LCPVert L ↦ G.Adj x.1.1 y.1.1 ∨ x.1.2 ≠ y.1.2 := rfl

@[simp, grind =]
theorem lcpGraph_adj {x y : LCPVert L} :
    (lcpGraph G L).Adj x y ↔ G.Adj x.1.1 y.1.1 ∨ x.1.2 ≠ y.1.2 := Iff.rfl

/-- Every vertex fiber `lcpVertPart L v` induces a clique in `lcpGraph G L`. -/
theorem isClique_lcpVertPart (G : SimpleGraph V) (L : V → Set C) (v : V) :
    (lcpGraph G L).IsClique (lcpVertPart L v) :=
  fun _ hx _ hy hne ↦ Or.inr fun hcol ↦ hne (Subtype.ext (Prod.ext (hx.trans hy.symm) hcol))

/-- First partition `P = {P_v | v : V}` of `LCPVert L` indexed by vertices of `G`. -/
def lcpVertPartition (L : V → Set C) : Set (Set (LCPVert L)) := Set.range (lcpVertPart L)

theorem lcpVertPartition_def (L : V → Set C) :
    lcpVertPartition L = Set.range (lcpVertPart L) := rfl

@[simp, grind =]
theorem mem_lcpVertPartition_iff {p : Set (LCPVert L)} :
    p ∈ lcpVertPartition L ↔ ∃ v : V, p = lcpVertPart L v := by simp [lcpVertPartition, eq_comm]

/-- Second partition `Q` of `LCPVert L` consisting of the nonempty color fibers `lcpColorPart L k`.
-/
def lcpColorPartition (L : V → Set C) : Set (Set (LCPVert L)) :=
  {q : Set (LCPVert L) | q.Nonempty ∧ ∃ k : C, q = lcpColorPart L k}

theorem lcpColorPartition_def (L : V → Set C) :
    lcpColorPartition L = {q : Set (LCPVert L) | q.Nonempty ∧ ∃ k : C, q = lcpColorPart L k} :=
  rfl

@[simp, grind =]
theorem mem_lcpColorPartition_iff {q : Set (LCPVert L)} :
    q ∈ lcpColorPartition L ↔ q.Nonempty ∧ ∃ k : C, q = lcpColorPart L k := Iff.rfl

/-- When every color `k : C` appears in at least one list `L v`, `lcpColorPartition L` equals
`Set.range (lcpColorPart L)`. -/
theorem lcpColorPartition_eq_range (hC : ∀ k : C, ∃ v : V, k ∈ L v) :
    lcpColorPartition L = Set.range (lcpColorPart L) := by
  ext q; simp only [mem_lcpColorPartition_iff, Set.mem_range]
  refine ⟨fun ⟨_, k, hq⟩ ↦ ⟨k, hq.symm⟩, fun ⟨k, hq⟩ ↦ ?_⟩
  obtain ⟨v, hvk⟩ := hC k
  exact ⟨hq ▸ ⟨⟨(v, k), hvk⟩, rfl⟩, k, hq.symm⟩

/-- Whenever every vertex has a nonempty color list `L v`, `lcpVertPartition L` partitions
`LCPVert L`. -/
theorem isPartition_lcpVertPartition (hL : ∀ v : V, (L v).Nonempty) :
    Setoid.IsPartition (lcpVertPartition L) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun x ↦ ⟨lcpVertPart L x.1.1, ⟨⟨x.1.1, rfl⟩, rfl⟩, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hL v; exact Set.Nonempty.ne_empty ⟨⟨(v, k), hk⟩, rfl⟩ hv
  · rintro _ ⟨⟨v, rfl⟩, hx⟩; rw [mem_lcpVertPart_iff.mp hx]

/-- The family `lcpColorPartition L` of nonempty color fibers always partitions `LCPVert L`. -/
theorem isPartition_lcpColorPartition (L : V → Set C) :
    Setoid.IsPartition (lcpColorPartition L) := by
  refine ⟨fun h ↦ h.1.ne_empty rfl, fun x ↦ ?_⟩
  refine ⟨lcpColorPart L x.1.2, ⟨⟨⟨x, rfl⟩, x.1.2, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨_, k, rfl⟩, hx⟩; rw [mem_lcpColorPart_iff.mp hx]

/-- Forward LCP-to-DPCP coloring map: given `c : V → C`, assigns `some (c v)` to `(v, c v)` and
`none` to all other pairs in `LCPVert L`. -/
noncomputable def lcpToDPCPColoring (L : V → Set C) (c : V → C) : LCPVert L → Option C := by
  classical
  exact fun x ↦ if x.1.2 = c x.1.1 then some (c x.1.1) else none

@[simp, grind =]
theorem lcpToDPCPColoring_eq_some_iff {c : V → C} {x : LCPVert L} {a : C} :
    lcpToDPCPColoring L c x = some a ↔ x.1.2 = c x.1.1 ∧ c x.1.1 = a := by
  classical
  simp only [lcpToDPCPColoring]
  split_ifs with hx <;> simp [hx]

@[simp, grind =]
theorem lcpToDPCPColoring_isSome_iff {c : V → C} {x : LCPVert L} :
    (lcpToDPCPColoring L c x).isSome ↔ x.1.2 = c x.1.1 := by
  rw [Option.isSome_iff_exists]; simp

/-- Every list coloring `c` of `(G, L)` induces a double-partition coloring `lcpToDPCPColoring L c`
of `(lcpGraph G L, lcpVertPartition L, lcpColorPartition L)`. -/
theorem IsListColoring.isDoublePartitionColoring_lcpToDPCPColoring {c : V → C}
    (hc : IsListColoring G L c) :
    IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L)
      (lcpToDPCPColoring L c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hadj a hcx hcy
    rcases lcpToDPCPColoring_eq_some_iff.mp hcx with ⟨hx, rfl⟩
    rcases lcpToDPCPColoring_eq_some_iff.mp hcy with ⟨hy, hcy_eq⟩
    exact hadj.elim (fun hadjV ↦ hc.1 hadjV hcy_eq.symm)
      fun hneC ↦ hneC (hx.trans (hcy_eq.symm.trans hy.symm))
  · intro p hp
    obtain ⟨v, rfl⟩ := mem_lcpVertPartition_iff.mp hp
    refine ⟨⟨(v, c v), hc.2 v⟩, ⟨rfl, by simp⟩, ?_⟩
    rintro ⟨⟨v', k'⟩, hvk⟩ ⟨hv', hsome⟩
    change v' = v at hv'; subst hv'
    have hk' : k' = c v' := lcpToDPCPColoring_isSome_iff.mp hsome
    subst hk'; rfl
  · intro q hq x y hx hy a b hcx hcy
    obtain ⟨_, k, rfl⟩ := mem_lcpColorPartition_iff.mp hq
    rcases lcpToDPCPColoring_eq_some_iff.mp hcx with ⟨hkx, rfl⟩
    rcases lcpToDPCPColoring_eq_some_iff.mp hcy with ⟨hky, rfl⟩
    exact hkx.symm.trans (hx.trans (hy.symm.trans hky))

/-- The set of active colors used by `lcpToDPCPColoring L c` equals `Set.range c`. -/
theorem IsListColoring.usedColors_lcpToDPCPColoring {c : V → C} (hc : IsListColoring G L c) :
    usedColors (lcpToDPCPColoring L c) = Set.range c := by
  ext a
  simp only [mem_usedColors_iff, lcpToDPCPColoring_eq_some_iff, Set.mem_range]
  exact ⟨fun ⟨x, _, hca⟩ ↦ ⟨x.1.1, hca⟩, fun ⟨v, hv⟩ ↦ ⟨⟨(v, c v), hc.2 v⟩, rfl, hv⟩⟩

/-- Converse DPCP-to-LCP coloring map: from any double-partition coloring `c'` of
`(lcpGraph G L, lcpVertPartition L, lcpColorPartition L)`, assigns to each `v : V` the list color
`k_v ∈ L v` of the unique colored vertex `(v, k_v) ∈ lcpVertPart L v`. -/
noncomputable def dpcpToLCPColoring {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) c')
    (v : V) : C :=
  ((hc'.existsUnique_part ⟨v, rfl⟩).choose).1.2

private lemma dpcpToLCPRep_fst {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) c')
    (v : V) : ((hc'.existsUnique_part ⟨v, rfl⟩).choose).1.1 = v :=
  (hc'.existsUnique_part ⟨v, rfl⟩).choose_spec.1.1

private lemma dpcpToLCPRep_isSome {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) c')
    (v : V) : (c' (hc'.existsUnique_part ⟨v, rfl⟩).choose).isSome :=
  (hc'.existsUnique_part ⟨v, rfl⟩).choose_spec.1.2

private lemma dpcpToLCPRep_eq_of_isSome {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) c')
    {x : LCPVert L} (hx : (c' x).isSome) :
    x = (hc'.existsUnique_part ⟨x.1.1, rfl⟩).choose :=
  (hc'.existsUnique_part ⟨x.1.1, rfl⟩).unique ⟨rfl, hx⟩
    (hc'.existsUnique_part ⟨x.1.1, rfl⟩).choose_spec.1

private lemma dpcpToLCPRep_color_eq_iff {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) c')
    (u v : V) :
    c' (hc'.existsUnique_part ⟨u, rfl⟩).choose = c' (hc'.existsUnique_part ⟨v, rfl⟩).choose ↔
      dpcpToLCPColoring hc' u = dpcpToLCPColoring hc' v := by
  refine ⟨fun hcol ↦ ?_, fun hcol ↦ ?_⟩
  · by_contra hne
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (dpcpToLCPRep_isSome hc' u)
    exact hc'.isPartialProperColoring (Or.inr hne) a ha (hcol ▸ ha)
  · let k := dpcpToLCPColoring hc' u
    have hq : lcpColorPart L k ∈ lcpColorPartition L :=
      ⟨⟨(hc'.existsUnique_part ⟨u, rfl⟩).choose, rfl⟩, k, rfl⟩
    exact hc'.color_eq_of_mem_part hq rfl hcol.symm
      (dpcpToLCPRep_isSome hc' u) (dpcpToLCPRep_isSome hc' v)

/-- Every double-partition coloring `c'` of `(lcpGraph G L, lcpVertPartition L,
lcpColorPartition L)` induces a valid list coloring `dpcpToLCPColoring hc'` of `(G, L)`. -/
theorem isListColoring_dpcpToLCPColoring {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L)
      (lcpColorPartition L) c') :
    IsListColoring G L (dpcpToLCPColoring hc') := by
  refine ⟨fun u v hadj heq ↦ ?_, fun v ↦ ?_⟩
  · have hcol := (dpcpToLCPRep_color_eq_iff hc' u v).mpr heq
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (dpcpToLCPRep_isSome hc' u)
    have hadj' : (lcpGraph G L).Adj (hc'.existsUnique_part ⟨u, rfl⟩).choose
        (hc'.existsUnique_part ⟨v, rfl⟩).choose := by
      refine Or.inl ?_; rw [dpcpToLCPRep_fst hc' u, dpcpToLCPRep_fst hc' v]; exact hadj
    exact hc'.isPartialProperColoring hadj' a ha (hcol ▸ ha)
  · have hmem := ((hc'.existsUnique_part ⟨v, rfl⟩).choose).2
    rwa [dpcpToLCPRep_fst hc' v] at hmem

/-- Explicit bijection between the colors used by `dpcpToLCPColoring hc'` and `usedColors c'`. -/
noncomputable def dpcpToLCPRangeEquiv {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L)
      (lcpColorPartition L) c') :
    Set.range (dpcpToLCPColoring hc') ≃ usedColors c' where
  toFun k :=
    let r := (hc'.existsUnique_part ⟨k.2.choose, rfl⟩).choose
    ⟨(c' r).get (hc'.existsUnique_part ⟨k.2.choose, rfl⟩).choose_spec.1.2,
      r, (Option.some_get _).symm⟩
  invFun a :=
    let x := a.2.choose
    ⟨x.1.2, x.1.1, by
      have hx := dpcpToLCPRep_eq_of_isSome hc'
        (Option.isSome_iff_exists.mpr ⟨a.1, a.2.choose_spec⟩)
      exact congrArg (fun y : LCPVert L ↦ y.1.2) hx.symm⟩
  left_inv k := by
    apply Subtype.ext; dsimp only
    let v := k.2.choose
    let hs := (hc'.existsUnique_part ⟨v, rfl⟩).choose_spec.1.2
    set b : usedColors c' :=
      ⟨(c' (hc'.existsUnique_part ⟨v, rfl⟩).choose).get hs,
        (hc'.existsUnique_part ⟨v, rfl⟩).choose, (Option.some_get _).symm⟩
    let x := b.2.choose
    have hx_col : c' x = some b.1 := b.2.choose_spec
    have hx_rep := dpcpToLCPRep_eq_of_isSome hc' (Option.isSome_iff_exists.mpr ⟨b.1, hx_col⟩)
    have hcol_eq : c' (hc'.existsUnique_part ⟨x.1.1, rfl⟩).choose =
        c' (hc'.existsUnique_part ⟨v, rfl⟩).choose := by
      rw [← hx_rep, hx_col]; exact Option.some_get hs
    exact (congrArg (fun y : LCPVert L ↦ y.1.2) hx_rep).trans
      (((dpcpToLCPRep_color_eq_iff hc' x.1.1 v).mp hcol_eq).trans k.2.choose_spec)
  right_inv a := by
    apply Subtype.ext; dsimp only
    let x := a.2.choose
    have hx_col : c' x = some a.1 := a.2.choose_spec
    have hx_rep := dpcpToLCPRep_eq_of_isSome hc' (Option.isSome_iff_exists.mpr ⟨a.1, hx_col⟩)
    have hmem : x.1.2 ∈ Set.range (dpcpToLCPColoring hc') :=
      ⟨x.1.1, congrArg (fun y : LCPVert L ↦ y.1.2) hx_rep.symm⟩
    let v := hmem.choose
    have hv' : dpcpToLCPColoring hc' v = dpcpToLCPColoring hc' x.1.1 :=
      hmem.choose_spec.trans (congrArg (fun y : LCPVert L ↦ y.1.2) hx_rep)
    have hcol_eq : c' (hc'.existsUnique_part ⟨v, rfl⟩).choose = some a.1 :=
      ((dpcpToLCPRep_color_eq_iff hc' v x.1.1).mpr hv').trans (hx_rep ▸ hx_col)
    exact Option.some.inj ((Option.some_get (dpcpToLCPRep_isSome hc' v)).trans hcol_eq)

/-- The induced list coloring `dpcpToLCPColoring hc'` uses the exact same number of colors as `c'`.
-/
theorem ncard_range_dpcpToLCPColoring {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L)
      (lcpColorPartition L) c') :
    (Set.range (dpcpToLCPColoring hc')).ncard = (usedColors c').ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (dpcpToLCPRangeEquiv hc')

/-- Finiteness of `Set.range (dpcpToLCPColoring hc')` is equivalent to finiteness of
`usedColors c'`. -/
theorem finite_range_dpcpToLCPColoring_iff {c' : LCPVert L → Option α}
    (hc' : IsDoublePartitionColoring (lcpGraph G L) (lcpVertPartition L)
      (lcpColorPartition L) c') :
    (Set.range (dpcpToLCPColoring hc')).Finite ↔ (usedColors c').Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact (dpcpToLCPRangeEquiv hc').finite_iff

/-- `(G, L)` is `k`-list-colorable if and only if `(lcpGraph G L, lcpVertPartition L,
lcpColorPartition L)` is `k`-double-partition colorable. -/
theorem isListColorable_iff_isDoublePartitionColorable {k : ℕ} :
    IsListColorable G L k ↔
      IsDoublePartitionColorable (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, hfin, hle⟩
    have hdp := hc.isDoublePartitionColoring_lcpToDPCPColoring
    rw [← hc.usedColors_lcpToDPCPColoring] at hfin hle
    exact hdp.isDoublePartitionColorable_of_ncard_le hfin hle
  · rintro ⟨c', hc'⟩
    exact ⟨dpcpToLCPColoring hc', isListColoring_dpcpToLCPColoring hc',
      (finite_range_dpcpToLCPColoring_iff hc').mpr (Set.toFinite _),
      (ncard_range_dpcpToLCPColoring hc').trans_le
        ((ncard_usedColors_le_card c').trans_eq (Fintype.card_fin k))⟩

/-- The LCP chromatic number of `(G, L)` equals the double-partition chromatic number of
`(lcpGraph G L, lcpVertPartition L, lcpColorPartition L)`. -/
theorem lcpChromaticNumber_eq_doublePartitionChromaticNumber
    (G : SimpleGraph V) (L : V → Set C) :
    lcpChromaticNumber G L =
      doublePartitionChromaticNumber (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) := by
  rw [lcpChromaticNumber_def, doublePartitionChromaticNumber_def]
  simp only [Set.mem_ofPred_eq, isListColorable_iff_isDoublePartitionColorable]

end LCPToDPCP

end Papers.arxiv_2610_09154
