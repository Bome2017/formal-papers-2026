module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import Papers.arxiv_2608_17350.Seed
public import Papers.arxiv_2608_17350.Substitution

/-!
# Canonical Isomorphism Between the Seed Core and Selected-Edge Substitution

Constructs the explicit canonical graph isomorphism
`abSeedCoreGraph ≃g abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated`
(`abSeedCoreIsoSelectedEdgeSub`) identifying the `31`-vertex union core graph $H$ on
`Fin 31` (`abSeedCoreGraph`) with the general selected-edge substitution $X(B, Q)$ of
the `14`-vertex gadget onto the two-edge decorated rim matching $Q = \{01, 23\}$ of the pentagonal
bipyramid $B = C_5 * \overline{K_2}$. Composing the explicit vertex-block isomorphism
`abSeedCoreIsoOriented` onto the `(0, 1)`/`(2, 3)`-oriented substitution with
orientation invariance (`abSelectedEdgeSubOrientedIso`) directly transfers topological
planarity, edge count, and the selected-edge induced-forest transfer law from $X(B, Q)$ to $H$ and
hence to the triangulated `31`-vertex seed $T$ (`abSeedGraph`).

## Main declarations

* **Decorated edges and endpoint orientation**:
  `Papers.arxiv_2608_17350.abBipyramidEdge01`, `Papers.arxiv_2608_17350.abBipyramidEdge23`,
  `Papers.arxiv_2608_17350.abBipyramidEdge01_ne_abBipyramidEdge23`,
  `Papers.arxiv_2608_17350.abBipyramidDecorated_eq_or`,
  `Papers.arxiv_2608_17350.abBipyramidOrient`, `Papers.arxiv_2608_17350.sym2_abBipyramidOrient`.
* **Explicit oriented and unoriented substitution isomorphisms**:
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_def`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_abBaseMap`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_symm_inl`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_symm_inr_edge01`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_symm_inr_edge23`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_abCopy1Map_abInternalEmbed`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoOriented_abCopy2Map_abInternalEmbed`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoSelectedEdgeSub`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoSelectedEdgeSub_def`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoSelectedEdgeSub_abBaseMap`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoSelectedEdgeSub_symm_inl`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoSelectedEdgeSub_abCopy1Map_abInternalEmbed`,
  `Papers.arxiv_2608_17350.abSeedCoreIsoSelectedEdgeSub_abCopy2Map_abInternalEmbed`.
* **Direct transfer corollaries for $H$ and $T$**:
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abSeedCoreGraph`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abSeedCoreGraph_eq_abSelectedEdgeSub`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedCoreGraph_eq_abSelectedEdgeSub`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedCoreGraph_eq_transfer`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedGraph_le_of_abSelectedEdgeSub`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedGraph_eq_of_abSelectedEdgeSub`.

## Source correspondence

Corresponds to Section 4 (`\label{eq:H}`, line 600) and Section 5 (lines 625–636 and lines 729–739
of `\label{prop:seed}`) of Heejae Jung, *A 15/31 Counterexample Family to the Albertson--Berman
Conjecture*, `arXiv:2608.17350v1`:
* Section 4, $H = X(B, Q)$ and `\eqref{eq:H}` ↔ Section 5 explicit vertex indexing (`0..6`,
  `7..18`, `19..30`) — `abBipyramidOrient`, `abSeedCoreIsoOriented`,
  `abSeedCoreIsoSelectedEdgeSub`, `isTopologicallyPlanar_abSeedCoreGraph`,
  `ncard_edgeSet_abSeedCoreGraph_eq_abSelectedEdgeSub`,
  `inducedForestNum_abSeedCoreGraph_eq_abSelectedEdgeSub`,
  `inducedForestNum_abSeedCoreGraph_eq_transfer`.
* Section 5, deduction of $a(T) \le a(H) = 15$ from `\eqref{eq:H}` via
  $H \subseteq T$ — `inducedForestNum_abSeedGraph_le_of_abSelectedEdgeSub`,
  `inducedForestNum_abSeedGraph_eq_of_abSelectedEdgeSub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17350

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Decorated Rim Edges and Explicit Endpoint Orientation -/

/-- First decorated rim edge `s(0, 1)` of `abPentagonalBipyramid` as an element of the decorated
edge subtype `{e // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet}`. -/
@[expose]
def abBipyramidEdge01 :
    {e : Sym2 (Fin 7) // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet} :=
  ⟨s(0, 1), Or.inl rfl, abBipyramidDecorated_subset_edgeSet (Or.inl rfl)⟩

/-- Definitional expansion of `abBipyramidEdge01`. -/
theorem abBipyramidEdge01_def :
    abBipyramidEdge01 =
      ⟨s(0, 1), Or.inl rfl, abBipyramidDecorated_subset_edgeSet (Or.inl rfl)⟩ := rfl

@[simp, grind =]
theorem val_abBipyramidEdge01 : abBipyramidEdge01.1 = s(0, 1) := rfl

/-- Second decorated rim edge `s(2, 3)` of `abPentagonalBipyramid` as an element of the decorated
edge subtype `{e // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet}`. -/
@[expose]
def abBipyramidEdge23 :
    {e : Sym2 (Fin 7) // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet} :=
  ⟨s(2, 3), Or.inr rfl, abBipyramidDecorated_subset_edgeSet (Or.inr rfl)⟩

/-- Definitional expansion of `abBipyramidEdge23`. -/
theorem abBipyramidEdge23_def :
    abBipyramidEdge23 =
      ⟨s(2, 3), Or.inr rfl, abBipyramidDecorated_subset_edgeSet (Or.inr rfl)⟩ := rfl

@[simp, grind =]
theorem val_abBipyramidEdge23 : abBipyramidEdge23.1 = s(2, 3) := rfl

/-- The two decorated rim edges `abBipyramidEdge01` and `abBipyramidEdge23` are distinct. -/
theorem abBipyramidEdge01_ne_abBipyramidEdge23 : abBipyramidEdge01 ≠ abBipyramidEdge23 := by
  intro h
  have hv : s((0 : Fin 7), 1) = s(2, 3) := congrArg Subtype.val h
  exact absurd hv (by decide)

/-- Every decorated edge of `(abPentagonalBipyramid, abBipyramidDecorated)` is either
`abBipyramidEdge01` or `abBipyramidEdge23`. -/
theorem abBipyramidDecorated_eq_or
    (e : {e : Sym2 (Fin 7) // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet}) :
    e = abBipyramidEdge01 ∨ e = abBipyramidEdge23 := by
  rcases (mem_abBipyramidDecorated e.1).mp e.2.1 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- Explicit endpoint orientation on the two decorated rim edges of `abPentagonalBipyramid`,
mapping `s(0, 1)` to `(0, 1)` and `s(2, 3)` to `(2, 3)`. -/
@[expose]
def abBipyramidOrient
    (e : {e : Sym2 (Fin 7) // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet}) :
    Fin 7 × Fin 7 :=
  if e.1 = s(0, 1) then (0, 1) else (2, 3)

/-- Definitional expansion of `abBipyramidOrient`. -/
theorem abBipyramidOrient_def
    (e : {e : Sym2 (Fin 7) // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet}) :
    abBipyramidOrient e = if e.1 = s(0, 1) then (0, 1) else (2, 3) := rfl

@[simp, grind =]
theorem abBipyramidOrient_edge01 : abBipyramidOrient abBipyramidEdge01 = (0, 1) := rfl

@[simp, grind =]
theorem abBipyramidOrient_edge23 : abBipyramidOrient abBipyramidEdge23 = (2, 3) := rfl

/-- Endpoint compatibility of `abBipyramidOrient`: for each decorated edge `e`, the
unordered pair of `abBipyramidOrient e` recovers `e.1`. -/
@[simp, grind =]
theorem sym2_abBipyramidOrient
    (e : {e : Sym2 (Fin 7) // e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet}) :
    s((abBipyramidOrient e).1, (abBipyramidOrient e).2) = e.1 := by
  rcases abBipyramidDecorated_eq_or e with rfl | rfl <;> rfl

/-! ### 2. Explicit Isomorphism onto Oriented and Unoriented Substitution -/

private lemma fin14_eq_term_or_internal (z : Fin 14) :
    z = abTermG ∨ z = abTermH ∨ ∃ x : Fin 12, z = abInternalEmbed x := by
  by_cases hg : z = abTermG
  · exact Or.inl hg
  · by_cases hh : z = abTermH
    · exact Or.inr (Or.inl hh)
    · obtain ⟨x, rfl⟩ := mem_range_abInternalEmbed_of_ne hg hh
      exact Or.inr (Or.inr ⟨x, rfl⟩)

private lemma abCopy1Map_cases (z : Fin 14) :
    (z = abTermG ∧ abCopy1Map z = 0) ∨
      (z = abTermH ∧ abCopy1Map z = 1) ∨
      ∃ x : Fin 12, z = abInternalEmbed x ∧ abCopy1Map z = ⟨7 + x.val, by omega⟩ := by
  rcases fin14_eq_term_or_internal z with rfl | rfl | ⟨x, rfl⟩
  · exact Or.inl ⟨rfl, abCopy1Map_abTermG⟩
  · exact Or.inr (Or.inl ⟨rfl, abCopy1Map_abTermH⟩)
  · exact Or.inr (Or.inr ⟨x, rfl, abCopy1Map_abInternalEmbed x⟩)

private lemma abCopy2Map_cases (z : Fin 14) :
    (z = abTermG ∧ abCopy2Map z = 2) ∨
      (z = abTermH ∧ abCopy2Map z = 3) ∨
      ∃ x : Fin 12, z = abInternalEmbed x ∧ abCopy2Map z = ⟨19 + x.val, by omega⟩ := by
  rcases fin14_eq_term_or_internal z with rfl | rfl | ⟨x, rfl⟩
  · exact Or.inl ⟨rfl, abCopy2Map_abTermG⟩
  · exact Or.inr (Or.inl ⟨rfl, abCopy2Map_abTermH⟩)
  · exact Or.inr (Or.inr ⟨x, rfl, abCopy2Map_abInternalEmbed x⟩)

private lemma val_abCopy1Map_lt_nineteen (z : Fin 14) : (abCopy1Map z).val < 19 := by
  rcases abCopy1Map_cases z with ⟨_, hz⟩ | ⟨_, hz⟩ | ⟨x, _, hz⟩ <;> rw [hz]
  · decide
  · decide
  · dsimp only; omega

private lemma abCopy1Map_eq_of_val_lt_seven {z : Fin 14} (h : (abCopy1Map z).val < 7) :
    (z = abTermG ∧ abCopy1Map z = 0) ∨ (z = abTermH ∧ abCopy1Map z = 1) := by
  rcases abCopy1Map_cases z with h0 | h1 | ⟨x, _, hz⟩
  · exact Or.inl h0
  · exact Or.inr h1
  · rw [hz] at h; dsimp only at h; omega

private lemma not_seven_le_val_abCopy2Map_lt_nineteen (z : Fin 14) :
    ¬ (7 ≤ (abCopy2Map z).val ∧ (abCopy2Map z).val < 19) := by
  rcases abCopy2Map_cases z with ⟨_, hz⟩ | ⟨_, hz⟩ | ⟨x, _, hz⟩ <;> rw [hz]
  · decide
  · decide
  · dsimp only; omega

private lemma abCopy2Map_eq_of_val_lt_seven {z : Fin 14} (h : (abCopy2Map z).val < 7) :
    (z = abTermG ∧ abCopy2Map z = 2) ∨ (z = abTermH ∧ abCopy2Map z = 3) := by
  rcases abCopy2Map_cases z with h2 | h3 | ⟨x, _, hz⟩
  · exact Or.inl h2
  · exact Or.inr h3
  · rw [hz] at h; dsimp only at h; omega

private lemma not_adj_abSeedCoreGraph_copy1_copy2 (x y : Fin 12) :
    ¬ abSeedCoreGraph.Adj ⟨7 + x.val, by omega⟩ ⟨19 + y.val, by omega⟩ := by
  rw [abSeedCoreGraph_adj]
  rintro (⟨a, _, _, ha, _⟩ | ⟨_, b, _, _, hb⟩ | ⟨a, _, _, ha, _⟩)
  · have hv := congrArg Fin.val ha
    rw [val_abBaseMap] at hv
    dsimp only at hv; omega
  · have hlt := val_abCopy1Map_lt_nineteen b
    rw [hb] at hlt
    dsimp only at hlt; omega
  · refine not_seven_le_val_abCopy2Map_lt_nineteen a ?_
    rw [ha]; dsimp only; omega

private lemma abSeedCoreGraph_adj_base_copy1 (v : Fin 7) (x : Fin 12) :
    abSeedCoreGraph.Adj (abBaseMap v) ⟨7 + x.val, by omega⟩ ↔
      (v = 0 ∧ abGadget.Adj abTermG (abInternalEmbed x)) ∨
        (v = 1 ∧ abGadget.Adj abTermH (abInternalEmbed x)) := by
  rw [← abCopy1Map_abInternalEmbed x]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases abSeedCoreGraph_adj.mp h with ⟨_, b, _, _, hb⟩ | ⟨a, b, hadj, ha, hb⟩ | ⟨_, b, _, _, hb⟩
    · have hv := congrArg Fin.val hb
      rw [val_abBaseMap, abCopy1Map_abInternalEmbed] at hv
      dsimp only at hv; omega
    · obtain rfl : b = abInternalEmbed x := abCopy1Map.injective hb
      have halt : (abCopy1Map a).val < 7 := by rw [ha, val_abBaseMap]; exact v.isLt
      rcases abCopy1Map_eq_of_val_lt_seven halt with ⟨rfl, ha0⟩ | ⟨rfl, ha1⟩
      · have hv0 : v = 0 := Fin.ext (by
          have hv := congrArg Fin.val (ha0.symm.trans ha)
          rw [val_abBaseMap] at hv; exact hv.symm)
        exact Or.inl ⟨hv0, hadj⟩
      · have hv1 : v = 1 := Fin.ext (by
          have hv := congrArg Fin.val (ha1.symm.trans ha)
          rw [val_abBaseMap] at hv; exact hv.symm)
        exact Or.inr ⟨hv1, hadj⟩
    · exfalso
      refine not_seven_le_val_abCopy2Map_lt_nineteen b ?_
      rw [hb, abCopy1Map_abInternalEmbed]
      dsimp only; omega
  · rcases h with ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
    · have h0 : abBaseMap 0 = abCopy1Map abTermG := rfl
      rw [h0]
      exact abCopy1GraphEmbed.map_rel_iff.mpr hadj
    · have h1 : abBaseMap 1 = abCopy1Map abTermH := rfl
      rw [h1]
      exact abCopy1GraphEmbed.map_rel_iff.mpr hadj

private lemma abSeedCoreGraph_adj_base_copy2 (v : Fin 7) (x : Fin 12) :
    abSeedCoreGraph.Adj (abBaseMap v) ⟨19 + x.val, by omega⟩ ↔
      (v = 2 ∧ abGadget.Adj abTermG (abInternalEmbed x)) ∨
        (v = 3 ∧ abGadget.Adj abTermH (abInternalEmbed x)) := by
  rw [← abCopy2Map_abInternalEmbed x]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases abSeedCoreGraph_adj.mp h with ⟨_, b, _, _, hb⟩ | ⟨_, b, _, _, hb⟩ | ⟨a, b, hadj, ha, hb⟩
    · have hv := congrArg Fin.val hb
      rw [val_abBaseMap, abCopy2Map_abInternalEmbed] at hv
      dsimp only at hv; omega
    · have hlt := val_abCopy1Map_lt_nineteen b
      rw [hb, abCopy2Map_abInternalEmbed] at hlt
      dsimp only at hlt; omega
    · obtain rfl : b = abInternalEmbed x := abCopy2Map.injective hb
      have halt : (abCopy2Map a).val < 7 := by rw [ha, val_abBaseMap]; exact v.isLt
      rcases abCopy2Map_eq_of_val_lt_seven halt with ⟨rfl, ha2⟩ | ⟨rfl, ha3⟩
      · have hv2 : v = 2 := Fin.ext (by
          have hv := congrArg Fin.val (ha2.symm.trans ha)
          rw [val_abBaseMap] at hv; exact hv.symm)
        exact Or.inl ⟨hv2, hadj⟩
      · have hv3 : v = 3 := Fin.ext (by
          have hv := congrArg Fin.val (ha3.symm.trans ha)
          rw [val_abBaseMap] at hv; exact hv.symm)
        exact Or.inr ⟨hv3, hadj⟩
  · rcases h with ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
    · have h2 : abBaseMap 2 = abCopy2Map abTermG := rfl
      rw [h2]
      exact abCopy2GraphEmbed.map_rel_iff.mpr hadj
    · have h3 : abBaseMap 3 = abCopy2Map abTermH := rfl
      rw [h3]
      exact abCopy2GraphEmbed.map_rel_iff.mpr hadj

/-- Explicit graph isomorphism from `abSeedCoreGraph` onto the `(0, 1)`/`(2, 3)`-oriented
selected-edge substitution `abSelectedEdgeSubOriented`, mapping `0..6` to `Sum.inl (0..6)`,
`7 + x` to `Sum.inr (abBipyramidEdge01, x)`, and `19 + x` to `Sum.inr (abBipyramidEdge23, x)`. -/
@[expose]
def abSeedCoreIsoOriented :
    abSeedCoreGraph ≃g
      abSelectedEdgeSubOriented abPentagonalBipyramid abBipyramidDecorated abBipyramidOrient where
  toFun u :=
    if h7 : u.val < 7 then
      Sum.inl ⟨u.val, h7⟩
    else if h19 : u.val < 19 then
      Sum.inr (abBipyramidEdge01, ⟨u.val - 7, by omega⟩)
    else
      Sum.inr (abBipyramidEdge23, ⟨u.val - 19, by omega⟩)
  invFun
    | Sum.inl v => abBaseMap v
    | Sum.inr (e, x) =>
      if e.1 = s(0, 1) then ⟨7 + x.val, by omega⟩ else ⟨19 + x.val, by omega⟩
  left_inv u := by
    by_cases h7 : u.val < 7
    · simp only [h7, ↓reduceDIte]
      exact Fin.ext rfl
    · by_cases h19 : u.val < 19
      · simp only [h7, h19, ↓reduceDIte, val_abBipyramidEdge01, ↓reduceIte]
        exact Fin.ext (by dsimp only; omega)
      · have hne : abBipyramidEdge23.1 ≠ s(0, 1) := by decide
        simp only [h7, h19, ↓reduceDIte, hne, ↓reduceIte]
        exact Fin.ext (by dsimp only; omega)
  right_inv w := by
    rcases w with v | ⟨e, x⟩
    · simp only [val_abBaseMap, v.isLt, ↓reduceDIte, Fin.eta]
    · rcases abBipyramidDecorated_eq_or e with rfl | rfl
      · have hnot7 : ¬ (7 + x.val < 7) := by omega
        have hlt19 : 7 + x.val < 19 := by omega
        simp only [val_abBipyramidEdge01, ↓reduceIte, hnot7, hlt19, ↓reduceDIte]
        congr 2
        exact Fin.ext (by dsimp only; omega)
      · have hne : abBipyramidEdge23.1 ≠ s(0, 1) := by decide
        have hnot7 : ¬ (19 + x.val < 7) := by omega
        have hnot19 : ¬ (19 + x.val < 19) := by omega
        simp only [hne, ↓reduceIte, hnot7, hnot19, ↓reduceDIte]
        congr 2
        exact Fin.ext (by dsimp only; omega)
  map_rel_iff' {u v} := by
    let fwd : Fin 31 → AbSelectedEdgeSubVert abPentagonalBipyramid abBipyramidDecorated :=
      fun z ↦
        if h7 : z.val < 7 then
          Sum.inl ⟨z.val, h7⟩
        else if h19 : z.val < 19 then
          Sum.inr (abBipyramidEdge01, ⟨z.val - 7, by omega⟩)
        else
          Sum.inr (abBipyramidEdge23, ⟨z.val - 19, by omega⟩)
    let inv : AbSelectedEdgeSubVert abPentagonalBipyramid abBipyramidDecorated → Fin 31
      | Sum.inl a => abBaseMap a
      | Sum.inr (e, x) =>
        if e.1 = s(0, 1) then ⟨7 + x.val, by omega⟩ else ⟨19 + x.val, by omega⟩
    have hleft : ∀ z : Fin 31, inv (fwd z) = z := fun z ↦ by
      by_cases h7 : z.val < 7
      · simp only [fwd, inv, h7, ↓reduceDIte]
        exact Fin.ext rfl
      · by_cases h19 : z.val < 19
        · simp only [fwd, inv, h7, h19, ↓reduceDIte, val_abBipyramidEdge01, ↓reduceIte]
          exact Fin.ext (by dsimp only; omega)
        · have hne : abBipyramidEdge23.1 ≠ s(0, 1) := by decide
          simp only [fwd, inv, h7, h19, ↓reduceDIte, hne, ↓reduceIte]
          exact Fin.ext (by dsimp only; omega)
    have hinv : ∀ w₁ w₂ : AbSelectedEdgeSubVert abPentagonalBipyramid abBipyramidDecorated,
        (abSelectedEdgeSubOriented abPentagonalBipyramid abBipyramidDecorated
          abBipyramidOrient).Adj w₁ w₂ ↔
          abSeedCoreGraph.Adj (inv w₁) (inv w₂) := by
      have hcross : ∀ (a : Fin 7)
          (e : {e : Sym2 (Fin 7) //
            e ∈ abBipyramidDecorated ∧ e ∈ abPentagonalBipyramid.edgeSet})
          (x : Fin 12),
          (abSelectedEdgeSubOriented abPentagonalBipyramid abBipyramidDecorated
            abBipyramidOrient).Adj (Sum.inl a) (Sum.inr (e, x)) ↔
            abSeedCoreGraph.Adj (inv (Sum.inl a)) (inv (Sum.inr (e, x))) := by
        intro a e x
        rcases abBipyramidDecorated_eq_or e with rfl | rfl
        · rw [abSelectedEdgeSubOriented_adj_inl_inr, abBipyramidOrient_edge01]
          exact (abSeedCoreGraph_adj_base_copy1 a x).symm
        · have hne : abBipyramidEdge23.1 ≠ s(0, 1) := by decide
          rw [abSelectedEdgeSubOriented_adj_inl_inr, abBipyramidOrient_edge23]
          simp only [inv, hne, ↓reduceIte]
          exact (abSeedCoreGraph_adj_base_copy2 a x).symm
      intro w₁ w₂
      rcases w₁ with a | ⟨e₁, x₁⟩ <;> rcases w₂ with b | ⟨e₂, x₂⟩
      · exact abBaseGraphEmbed.map_rel_iff.symm
      · exact hcross a e₂ x₂
      · exact ((abSelectedEdgeSubOriented _ _ _).adj_comm _ _).trans
          ((hcross b e₁ x₁).trans (abSeedCoreGraph.adj_comm _ _))
      · rw [abSelectedEdgeSubOriented_adj_inr_inr]
        have hne23 : abBipyramidEdge23.1 ≠ s(0, 1) := by decide
        rcases abBipyramidDecorated_eq_or e₁ with rfl | rfl <;>
          rcases abBipyramidDecorated_eq_or e₂ with rfl | rfl
        · simp only [inv, val_abBipyramidEdge01, ↓reduceIte, true_and,
            ← abCopy1Map_abInternalEmbed x₁, ← abCopy1Map_abInternalEmbed x₂, abInternalGraph_adj]
          exact abCopy1GraphEmbed.map_rel_iff.symm
        · simp only [inv, val_abBipyramidEdge01, hne23, ↓reduceIte,
            abBipyramidEdge01_ne_abBipyramidEdge23, false_and, false_iff]
          exact not_adj_abSeedCoreGraph_copy1_copy2 x₁ x₂
        · simp only [inv, val_abBipyramidEdge01, hne23, ↓reduceIte,
            abBipyramidEdge01_ne_abBipyramidEdge23.symm, false_and, false_iff]
          exact fun h ↦ not_adj_abSeedCoreGraph_copy1_copy2 x₂ x₁ h.symm
        · simp only [inv, hne23, ↓reduceIte, true_and,
            ← abCopy2Map_abInternalEmbed x₁, ← abCopy2Map_abInternalEmbed x₂, abInternalGraph_adj]
          exact abCopy2GraphEmbed.map_rel_iff.symm
    change (abSelectedEdgeSubOriented _ _ _).Adj (fwd u) (fwd v) ↔ abSeedCoreGraph.Adj u v
    exact (hinv (fwd u) (fwd v)).trans (by rw [hleft u, hleft v])

/-- Definitional vertex action of `abSeedCoreIsoOriented`. -/
theorem abSeedCoreIsoOriented_def (u : Fin 31) :
    abSeedCoreIsoOriented u =
      if h7 : u.val < 7 then
        Sum.inl ⟨u.val, h7⟩
      else if h19 : u.val < 19 then
        Sum.inr (abBipyramidEdge01, ⟨u.val - 7, by omega⟩)
      else
        Sum.inr (abBipyramidEdge23, ⟨u.val - 19, by omega⟩) := rfl

@[simp, grind =]
theorem abSeedCoreIsoOriented_abBaseMap (v : Fin 7) :
    abSeedCoreIsoOriented (abBaseMap v) = Sum.inl v := by
  simp only [abSeedCoreIsoOriented_def, val_abBaseMap, v.isLt, ↓reduceDIte, Fin.eta]

@[simp, grind =]
theorem abSeedCoreIsoOriented_symm_inl (v : Fin 7) :
    abSeedCoreIsoOriented.symm (Sum.inl v) = abBaseMap v := rfl

@[simp, grind =]
theorem abSeedCoreIsoOriented_symm_inr_edge01 (x : Fin 12) :
    abSeedCoreIsoOriented.symm (Sum.inr (abBipyramidEdge01, x)) = ⟨7 + x.val, by omega⟩ := rfl

@[simp, grind =]
theorem abSeedCoreIsoOriented_symm_inr_edge23 (x : Fin 12) :
    abSeedCoreIsoOriented.symm (Sum.inr (abBipyramidEdge23, x)) = ⟨19 + x.val, by omega⟩ := by
  have hne : abBipyramidEdge23.1 ≠ s(0, 1) := by decide
  change (if abBipyramidEdge23.1 = s(0, 1) then (⟨7 + x.val, by omega⟩ : Fin 31)
    else ⟨19 + x.val, by omega⟩) = _
  simp only [hne, ↓reduceIte]

/-- Action of `abSeedCoreIsoOriented` on the internal vertices of the first gadget
copy along `abCopy1Map`. -/
theorem abSeedCoreIsoOriented_abCopy1Map_abInternalEmbed (x : Fin 12) :
    abSeedCoreIsoOriented (abCopy1Map (abInternalEmbed x)) =
      Sum.inr (abBipyramidEdge01, x) := by
  rw [abCopy1Map_abInternalEmbed, ← abSeedCoreIsoOriented_symm_inr_edge01,
    RelIso.apply_symm_apply]

/-- Action of `abSeedCoreIsoOriented` on the internal vertices of the second gadget
copy along `abCopy2Map`. -/
theorem abSeedCoreIsoOriented_abCopy2Map_abInternalEmbed (x : Fin 12) :
    abSeedCoreIsoOriented (abCopy2Map (abInternalEmbed x)) =
      Sum.inr (abBipyramidEdge23, x) := by
  rw [abCopy2Map_abInternalEmbed, ← abSeedCoreIsoOriented_symm_inr_edge23,
    RelIso.apply_symm_apply]

/-- Canonical graph isomorphism identifying the `31`-vertex substituted core graph
`abSeedCoreGraph` ($H$) with the general selected-edge substitution
`abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated` ($X(B, Q)$), obtained by composing
`abSeedCoreIsoOriented` with `abSelectedEdgeSubOrientedIso`. -/
@[expose]
noncomputable def abSeedCoreIsoSelectedEdgeSub :
    abSeedCoreGraph ≃g abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated :=
  abSeedCoreIsoOriented.trans
    (abSelectedEdgeSubOrientedIso abPentagonalBipyramid abBipyramidDecorated
      abBipyramidOrient sym2_abBipyramidOrient)

/-- Definitional expansion of `abSeedCoreIsoSelectedEdgeSub`. -/
theorem abSeedCoreIsoSelectedEdgeSub_def :
    abSeedCoreIsoSelectedEdgeSub =
      abSeedCoreIsoOriented.trans
        (abSelectedEdgeSubOrientedIso abPentagonalBipyramid abBipyramidDecorated
          abBipyramidOrient sym2_abBipyramidOrient) := rfl

@[simp, grind =]
theorem abSeedCoreIsoSelectedEdgeSub_abBaseMap (v : Fin 7) :
    abSeedCoreIsoSelectedEdgeSub (abBaseMap v) = Sum.inl v := by
  rw [abSeedCoreIsoSelectedEdgeSub_def, RelIso.trans_apply, abSeedCoreIsoOriented_abBaseMap,
    abSelectedEdgeSubOrientedIso_apply_inl]

@[simp, grind =]
theorem abSeedCoreIsoSelectedEdgeSub_symm_inl (v : Fin 7) :
    abSeedCoreIsoSelectedEdgeSub.symm (Sum.inl v) = abBaseMap v := rfl

/-- Action of `abSeedCoreIsoSelectedEdgeSub` on the internal vertices of Copy 1. -/
theorem abSeedCoreIsoSelectedEdgeSub_abCopy1Map_abInternalEmbed (x : Fin 12) :
    abSeedCoreIsoSelectedEdgeSub (abCopy1Map (abInternalEmbed x)) =
      Sum.inr (abBipyramidEdge01,
        if (0, 1) = Quot.out (s((0 : Fin 7), 1)) then x else abIcosahedralSwapIso x) := by
  rw [abSeedCoreIsoSelectedEdgeSub_def, RelIso.trans_apply,
    abSeedCoreIsoOriented_abCopy1Map_abInternalEmbed, abSelectedEdgeSubOrientedIso_apply_inr]
  rfl

/-- Action of `abSeedCoreIsoSelectedEdgeSub` on the internal vertices of Copy 2. -/
theorem abSeedCoreIsoSelectedEdgeSub_abCopy2Map_abInternalEmbed (x : Fin 12) :
    abSeedCoreIsoSelectedEdgeSub (abCopy2Map (abInternalEmbed x)) =
      Sum.inr (abBipyramidEdge23,
        if (2, 3) = Quot.out (s((2 : Fin 7), 3)) then x else abIcosahedralSwapIso x) := by
  rw [abSeedCoreIsoSelectedEdgeSub_def, RelIso.trans_apply,
    abSeedCoreIsoOriented_abCopy2Map_abInternalEmbed, abSelectedEdgeSubOrientedIso_apply_inr]
  rfl

/-! ### 3. Direct Planarity, Edge-Count, and Induced-Forest Transfer Corollaries -/

/-- The `31`-vertex substituted core graph `abSeedCoreGraph` is topologically planar, recovered
directly from general selected-edge planarity preservation via `abSeedCoreIsoSelectedEdgeSub`. -/
theorem isTopologicallyPlanar_abSeedCoreGraph : abSeedCoreGraph.IsTopologicallyPlanar :=
  abSeedCoreIsoSelectedEdgeSub.isTopologicallyPlanar_iff.mpr
    isTopologicallyPlanar_abSelectedEdgeSub_abPentagonalBipyramid

/-- Isomorphism transfer of edge cardinality between `abSeedCoreGraph` and
`abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated`. -/
theorem ncard_edgeSet_abSeedCoreGraph_eq_abSelectedEdgeSub :
    abSeedCoreGraph.edgeSet.ncard =
      (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).edgeSet.ncard := by
  have himg : Sym2.map abSeedCoreIsoSelectedEdgeSub '' abSeedCoreGraph.edgeSet =
      (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ u v =>
      exact (abSelectedEdgeSub _ _).mem_edgeSet.mpr
        (abSeedCoreIsoSelectedEdgeSub.map_rel_iff.mpr (abSeedCoreGraph.mem_edgeSet.mp he'))
    · intro he
      induction e using Sym2.ind with | _ w₁ w₂ =>
      refine ⟨s(abSeedCoreIsoSelectedEdgeSub.symm w₁, abSeedCoreIsoSelectedEdgeSub.symm w₂),
        abSeedCoreGraph.mem_edgeSet.mpr (abSeedCoreIsoSelectedEdgeSub.symm.map_rel_iff.mpr
          ((abSelectedEdgeSub _ _).mem_edgeSet.mp he)), ?_⟩
      change s(abSeedCoreIsoSelectedEdgeSub (abSeedCoreIsoSelectedEdgeSub.symm w₁),
        abSeedCoreIsoSelectedEdgeSub (abSeedCoreIsoSelectedEdgeSub.symm w₂)) = s(w₁, w₂)
      rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _
    (Sym2.map.injective abSeedCoreIsoSelectedEdgeSub.injective)]

/-- Isomorphism transfer of the induced-forest number between `abSeedCoreGraph` and
`abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated`. -/
theorem inducedForestNum_abSeedCoreGraph_eq_abSelectedEdgeSub :
    abSeedCoreGraph.inducedForestNum =
      (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).inducedForestNum :=
  Iso.inducedForestNum_eq abSeedCoreIsoSelectedEdgeSub

/-- Direct transfer of the selected-edge induced-forest formula $6|Q| + \beta(B, Q)$ onto
`abSeedCoreGraph`. -/
theorem inducedForestNum_abSeedCoreGraph_eq_transfer :
    abSeedCoreGraph.inducedForestNum =
      6 * abBipyramidDecorated.ncard +
        abPenalizedForestNum abPentagonalBipyramid abBipyramidDecorated :=
  (Iso.inducedForestNum_eq abSeedCoreIsoSelectedEdgeSub).trans
    (inducedForestNum_abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated_subset_edgeSet)

/-- Direct derivation of the upper bound `abSeedGraph.inducedForestNum ≤ 15` from the general
selected-edge transfer law (`inducedForestNum_abSelectedEdgeSub`) via
`abSeedCoreIsoSelectedEdgeSub.inducedForestNum_eq` and spanning-subgraph antimonotonicity
`inducedForestNum_anti abSeedCoreGraph_le_abSeedGraph`. -/
theorem inducedForestNum_abSeedGraph_le_of_abSelectedEdgeSub :
    abSeedGraph.inducedForestNum ≤ 15 :=
  calc abSeedGraph.inducedForestNum
      ≤ abSeedCoreGraph.inducedForestNum :=
        inducedForestNum_anti abSeedCoreGraph_le_abSeedGraph
    _ = (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).inducedForestNum :=
        Iso.inducedForestNum_eq abSeedCoreIsoSelectedEdgeSub
    _ = 6 * abBipyramidDecorated.ncard +
          abPenalizedForestNum abPentagonalBipyramid abBipyramidDecorated :=
        inducedForestNum_abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated_subset_edgeSet
    _ = 15 := by
        rw [ncard_abBipyramidDecorated, abPenalizedForestNum_abPentagonalBipyramid]

/-- Exact induced-forest number `abSeedGraph.inducedForestNum = 15` obtained by combining the
selected-edge transfer upper bound with the `15`-vertex induced-path witness `abSeedPathWitness`. -/
theorem inducedForestNum_abSeedGraph_eq_of_abSelectedEdgeSub :
    abSeedGraph.inducedForestNum = 15 :=
  le_antisymm inducedForestNum_abSeedGraph_le_of_abSelectedEdgeSub
    (card_abSeedPathWitness ▸ isInducedForest_abSeedPathWitness.card_le_inducedForestNum)

end Papers.arxiv_2608_17350
