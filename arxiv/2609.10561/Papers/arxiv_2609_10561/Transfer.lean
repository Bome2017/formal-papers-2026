module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, "Corrigendum
   to "On the Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs [J. Math. 2022, (2022)
   \#7783128]"", arXiv:2609.10561 (v1), https://arxiv.org/abs/2609.10561v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.TopologicalIndex.Ratio
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Transfer Lemma and $k$-Cyclic Graph Machinery

Formalization (under standard Lean axioms) of the foundational definitions, symmetric division deg
($\mathrm{SDD}$) weight lemmas, edge-transfer operation, and the edge-transfer lemma from Abeer M.
Albalahi and Akbar Ali, *Corrigendum to "On the Maximum Symmetric Division Deg Index of
$k$-Cyclic Graphs [J. Math. 2022, (2022) \#7783128]"* (`arXiv:2609.10561v1`).

## Main declarations

- `Papers.arxiv_2609_10561.IsKCyclic`: connected finite simple graphs with `|V| - 1 + k` edges,
  with bridges to `SimpleGraph.cyclomaticNumber`, `SimpleGraph.IsTree`, `IsUnicyclic`,
  `IsBicyclic`, and `IsTricyclic`.
- `Papers.arxiv_2609_10561.sddWeight_lt_sddWeight_of_le_lt` and difference identities for
  `SimpleGraph.sddWeight`.
- `Papers.arxiv_2609_10561.transferEdges`: graph obtained by deleting `s(w, x)` and adding
  `s(v, x)` for `x ∈ S`, with degree, edge-count, connectedness, and exact $\mathrm{SDD}$ difference
  theorems.
- `Papers.arxiv_2609_10561.sdd_sub_transferEdges_lt_zero`: the edge-transfer lemma.

## Source correspondence

Corresponds to `8bAug26_Corrigendum_Max_SDD.tex`
(`arXiv:2609.10561v1`):
- Lines 33–42: `IsKCyclic`, reusing `SimpleGraph.degree`, `SimpleGraph.neighborFinset`,
  `SimpleGraph.closedNeighborFinset`, `SimpleGraph.sddWeight`, and
  `SimpleGraph.symmetricDivisionDegIndex`.
- Lines 43–52 (cited Lemma 1 of Albalahi–Ali 2022): `sddWeight_sub_sddWeight_eq`,
  `sddWeight_lt_sddWeight_of_le_lt`.
- Lines 54–62: `sdd_sub_transferEdges_lt_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_10561

open SimpleGraph

/-! ### 1. $k$-Cyclic Graphs -/

section KCyclic

variable {V W : Type*} [Fintype V] [Fintype W]

/-- A finite simple graph `G` is **$k$-cyclic** if it is connected and has `|V| - 1 + k` edges
(written `|E(G)| + 1 = |V| + k` to avoid truncated subtraction). -/
def IsKCyclic (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V + k

/-- Definitional expansion of `IsKCyclic`. -/
theorem isKCyclic_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsKCyclic G k ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V + k := Iff.rfl

@[simp, grind =]
theorem isKCyclic_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    IsKCyclic G k ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V + k := Iff.rfl

/-- `IsKCyclic` is independent of the `DecidableRel` instance. -/
theorem isKCyclic_congr_decidable {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) (k : ℕ) :
    @IsKCyclic V _ G d₁ k ↔ @IsKCyclic V _ G d₂ k := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- `symmetricDivisionDegIndex` is independent of the `DecidableRel` instance. -/
theorem sdd_congr_decidable {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.symmetricDivisionDegIndex V _ G d₁ =
      @SimpleGraph.symmetricDivisionDegIndex V _ G d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- Graph isomorphisms preserve `IsKCyclic`. -/
theorem isKCyclic_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    IsKCyclic G k ↔ IsKCyclic H k := by
  simp only [isKCyclic_iff, e.connected_iff, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- A finite simple graph is `k`-cyclic iff it is connected with cyclomatic number `k`. -/
theorem isKCyclic_iff_connected_cyclomaticNumber (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : IsKCyclic G k ↔ G.Connected ∧ G.cyclomaticNumber = k := by
  constructor
  · rintro ⟨hc, hcard⟩
    refine ⟨hc, ?_⟩
    have hcyc := hc.cyclomaticNumber_add_card_verts
    omega
  · rintro ⟨hc, hcyc⟩
    refine ⟨hc, ?_⟩
    have hadd := hc.cyclomaticNumber_add_card_verts
    omega

/-- A finite simple graph is `0`-cyclic iff it is a tree. -/
theorem isKCyclic_zero_iff_isTree (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsKCyclic G 0 ↔ G.IsTree := by
  rw [isKCyclic_iff, add_zero, G.isTree_iff_connected_and_card]
  simp only [Nat.card_eq_fintype_card, G.card_edgeSet]

/-- A finite simple graph is `1`-cyclic iff it is unicyclic. -/
theorem isKCyclic_one_iff_isUnicyclic (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsKCyclic G 1 ↔ G.IsUnicyclic := by
  rw [isKCyclic_iff, isUnicyclic_iff]
  exact and_congr_right fun _ ↦ by omega

/-- A finite simple graph is `2`-cyclic iff it is bicyclic. -/
theorem isKCyclic_two_iff_isBicyclic (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsKCyclic G 2 ↔ G.IsBicyclic := by
  rw [isKCyclic_iff, isBicyclic_iff]
  exact and_congr_right fun _ ↦ by omega

/-- A finite simple graph is `3`-cyclic iff it is tricyclic. -/
theorem isKCyclic_three_iff_isTricyclic (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsKCyclic G 3 ↔ G.IsTricyclic := by
  rw [isKCyclic_iff, isTricyclic_iff]
  exact and_congr_right fun _ ↦ by omega

end KCyclic

/-! ### 2. SDD Weight Monotonicity and Algebraic Identities -/

section SddWeightHelpers

/-- Difference formula for `sddWeight` with fixed second argument. -/
theorem sddWeight_sub_sddWeight_eq {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sddWeight a c - sddWeight b c = (a - b) * (a * b - c ^ 2) / (a * b * c) := by
  rw [sddWeight_def, sddWeight_def]
  field_simp [ha, hb, hc]
  ring

/-- Strict monotonicity of `sddWeight · c` on `[c, ∞)`:
for `0 < c ≤ b < a`, `sddWeight b c < sddWeight a c`. -/
theorem sddWeight_lt_sddWeight_of_le_lt {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b < a) :
    sddWeight b c < sddWeight a c := by
  have hb : 0 < b := hc.trans_le hcb
  have ha : 0 < a := hb.trans hba
  rw [← sub_pos, sddWeight_sub_sddWeight_eq ha.ne' hb.ne' hc.ne']
  have h1 : 0 < a - b := sub_pos.mpr hba
  have h2 : 0 < a * b - c ^ 2 := by nlinarith
  have hden : 0 < a * b * c := by positivity
  exact div_pos (mul_pos h1 h2) hden

/-- Monotonicity of `sddWeight · c` on `[c, ∞)`: for `0 < c ≤ b ≤ a`,
`sddWeight b c ≤ sddWeight a c`. -/
theorem sddWeight_le_sddWeight_of_le_le {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    sddWeight b c ≤ sddWeight a c := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · exact le_rfl
  · exact (sddWeight_lt_sddWeight_of_le_lt hc hcb hlt).le

/-- Reverse strict monotonicity below `c`: for `0 < b < a < c`,
`sddWeight a c < sddWeight b c`. -/
theorem sddWeight_lt_sddWeight_of_lt_lt {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hac : a < c) :
    sddWeight a c < sddWeight b c := by
  have ha : 0 < a := hb.trans hba
  have hc : 0 < c := ha.trans hac
  rw [← sub_neg, sddWeight_sub_sddWeight_eq ha.ne' hb.ne' hc.ne']
  have h1 : 0 < a - b := sub_pos.mpr hba
  have h2 : a * b - c ^ 2 < 0 := by nlinarith
  have hden : 0 < a * b * c := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) hden

/-- Paired degree-shift identity used for common neighbors `y ∈ N_G(v) ∩ N_G(w)`. -/
theorem sddWeight_pair_sub_eq {a b c s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (has : a + s ≠ 0) (hbs : b - s ≠ 0) :
    sddWeight a c + sddWeight b c - sddWeight (a + s) c - sddWeight (b - s) c =
      -(s * c * (a + b) * (a - b + s)) / (a * b * (a + s) * (b - s)) := by
  rw [sddWeight_def, sddWeight_def, sddWeight_def, sddWeight_def]
  field_simp [ha, hb, hc, has, hbs]
  ring

/-- Paired degree-shift inequality: for `0 < s < b ≤ a` and `0 < c`, the four-term difference
is strictly negative. -/
theorem sddWeight_pair_sub_lt_zero {a b c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hsb : s < b)
    (hba : b ≤ a) :
    sddWeight a c + sddWeight b c - sddWeight (a + s) c - sddWeight (b - s) c < 0 := by
  have hb : 0 < b := hs.trans hsb
  have ha : 0 < a := hb.trans_le hba
  have has : 0 < a + s := add_pos ha hs
  have hbs : 0 < b - s := sub_pos.mpr hsb
  rw [sddWeight_pair_sub_eq ha.ne' hb.ne' hc.ne' has.ne' hbs.ne']
  have hnum : 0 < s * c * (a + b) * (a - b + s) := by
    have : 0 < a - b + s := by linarith
    positivity
  have hden : 0 < a * b * (a + s) * (b - s) := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Algebraic identity for the edge `vw` under transferring `q` neighbors from `w` to `v`. -/
theorem sddWeight_bridge_sub_eq {a p q : ℝ} (ha : a ≠ 0) (hp : p ≠ 0) (hpq : p + q ≠ 0)
    (haq : a + q ≠ 0) :
    sddWeight a (p + q) - sddWeight (a + q) p =
      -(q * (a + p + q) ^ 2 * (a - p)) / (p * a * (p + q) * (a + q)) := by
  rw [sddWeight_def, sddWeight_def]
  field_simp [ha, hp, hpq, haq]
  ring

/-- Strict negativity for the edge `vw` when `0 < p`, `0 < q`, and `p + q ≤ a`. -/
theorem sddWeight_bridge_sub_lt_zero {a p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpa : p + q ≤ a) :
    sddWeight a (p + q) - sddWeight (a + q) p < 0 := by
  have hpq : 0 < p + q := add_pos hp hq
  have ha : 0 < a := hpq.trans_le hpa
  have haq : 0 < a + q := add_pos ha hq
  rw [sddWeight_bridge_sub_eq ha.ne' hp.ne' hpq.ne' haq.ne']
  have hnum : 0 < q * (a + p + q) ^ 2 * (a - p) := by
    have : 0 < a - p := by linarith
    positivity
  have hden : 0 < p * a * (p + q) * (a + q) := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Difference representation `sddWeight b c - sddWeight a c = -(a - b) * (1 / c - c / (a * b))`.
-/
theorem sddWeight_sub_eq_inv_sub {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sddWeight b c - sddWeight a c = -(a - b) * (1 / c - c / (a * b)) := by
  rw [sddWeight_def, sddWeight_def]
  field_simp [ha, hb, hc]
  ring

/-- Monotonicity in the second argument for `sddWeight a c - sddWeight b c` when `0 < a < b`. -/
theorem sddWeight_sub_le_of_le_right {a b c₁ c₂ : ℝ} (ha : 0 < a) (hab : a < b)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    sddWeight a c₁ - sddWeight b c₁ ≤ sddWeight a c₂ - sddWeight b c₂ := by
  have hb : 0 < b := ha.trans hab
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  rw [← sub_nonneg]
  have hid : (sddWeight a c₂ - sddWeight b c₂) - (sddWeight a c₁ - sddWeight b c₁) =
      (b - a) * (c₂ - c₁) * (c₁ * c₂ + a * b) / (a * b * c₁ * c₂) := by
    rw [sddWeight_def, sddWeight_def, sddWeight_def, sddWeight_def]
    field_simp [ha.ne', hb.ne', hc₁.ne', hc₂.ne']
    ring
  rw [hid]
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have h2 : 0 ≤ c₂ - c₁ := sub_nonneg.mpr hc
  positivity

/-- Antitonicity in the second argument for `sddWeight a c - sddWeight 1 c` when `1 < a`. -/
theorem sddWeight_sub_one_le_of_le_right {a c₁ c₂ : ℝ} (ha : 1 < a)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    sddWeight a c₂ - sddWeight 1 c₂ ≤ sddWeight a c₁ - sddWeight 1 c₁ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  rw [← sub_nonneg]
  have hid : (sddWeight a c₁ - sddWeight 1 c₁) - (sddWeight a c₂ - sddWeight 1 c₂) =
      (a - 1) * (c₂ - c₁) * (c₁ * c₂ + a) / (a * c₁ * c₂) := by
    rw [sddWeight_def, sddWeight_def, sddWeight_def, sddWeight_def]
    field_simp [ha0.ne', hc₁.ne', hc₂.ne']
    ring
  rw [hid]
  have h1 : 0 ≤ a - 1 := sub_nonneg.mpr ha.le
  have h2 : 0 ≤ c₂ - c₁ := sub_nonneg.mpr hc
  positivity

/-- Algebraic negativity bound
`(m - 1) * (sddWeight m m - sddWeight (2 * m - 1) m) + (sddWeight m 2 - sddWeight 1 2) < 0`
for `2 ≤ m`. -/
theorem case_two_sdd_bound_lt_zero {m : ℝ} (hm : 2 ≤ m) :
    (m - 1) * (sddWeight m m - sddWeight (2 * m - 1) m) +
      (sddWeight m 2 - sddWeight 1 2) < 0 := by
  have hm0 : m ≠ 0 := by linarith
  have hm2 : 2 * m - 1 ≠ 0 := by linarith
  have hid : (m - 1) * (sddWeight m m - sddWeight (2 * m - 1) m) +
      (sddWeight m 2 - sddWeight 1 2) =
      -((m - 1) * (5 * m - 2)) / (2 * m * (2 * m - 1)) := by
    suffices hgen : ∀ t : ℝ, t = 2 * m - 1 → t ≠ 0 →
        (m - 1) * (sddWeight m m - sddWeight t m) + (sddWeight m 2 - sddWeight 1 2) =
          -((m - 1) * (5 * m - 2)) / (2 * m * t) from hgen _ rfl hm2
    intro t ht htnz
    rw [sddWeight_def, sddWeight_def, sddWeight_def, sddWeight_def]
    field_simp [hm0, htnz]
    rw [ht]
    ring
  rw [hid]
  have h1 : 0 < m - 1 := by linarith
  have h2 : 0 < 5 * m - 2 := by linarith
  have hden : 0 < 2 * m * (2 * m - 1) := by nlinarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos h1 h2)) hden

end SddWeightHelpers

/-! ### 3. Edge-Transfer Graph Operation (`transferEdges`) -/

section TransferEdges

variable {V : Type*} (G : SimpleGraph V) (v w : V) (S : Set V)

/-- Graph formed from `G` by deleting all edges `s(w, x)` for `x ∈ S` and adding all edges
`s(v, x)` for `x ∈ S`. -/
def transferEdges : SimpleGraph V :=
  (G.deleteEdges ((fun x ↦ s(w, x)) '' S)) ⊔ SimpleGraph.fromEdgeSet ((fun x ↦ s(v, x)) '' S)

/-- Definitional expansion of `transferEdges`. -/
theorem transferEdges_def :
    transferEdges G v w S =
      (G.deleteEdges ((fun x ↦ s(w, x)) '' S)) ⊔
        SimpleGraph.fromEdgeSet ((fun x ↦ s(v, x)) '' S) := rfl

/-- Adjacency characterization for `transferEdges G v w S`. -/
theorem transferEdges_adj_iff (a b : V) :
    (transferEdges G v w S).Adj a b ↔
      (G.Adj a b ∧ ¬ ((a = w ∧ b ∈ S) ∨ (b = w ∧ a ∈ S))) ∨
        (a ≠ b ∧ ((a = v ∧ b ∈ S) ∨ (b = v ∧ a ∈ S))) := by
  rw [transferEdges_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]
  have hmem : ∀ z, s(a, b) ∈ (fun x ↦ s(z, x)) '' S ↔ (a = z ∧ b ∈ S) ∨ (b = z ∧ a ∈ S) := by
    intro z
    constructor
    · rintro ⟨x, hx, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2 ▸ hx⟩
      · exact Or.inr ⟨h1.symm, h2 ▸ hx⟩
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · exact ⟨b, hx, rfl⟩
      · exact ⟨a, hx, Sym2.eq_swap⟩
  rw [hmem w, hmem v, and_comm (b := a ≠ b)]

/-- Computable decidability of adjacency in `transferEdges G v w S`. -/
instance instDecidableRelTransferEdgesAdj [DecidableEq V] [DecidableRel G.Adj]
    [DecidablePred (· ∈ S)] : DecidableRel (transferEdges G v w S).Adj :=
  fun a b ↦ decidable_of_iff' _ (transferEdges_adj_iff G v w S a b)

/-- Simplified adjacency characterization when `v ∉ S`. -/
theorem transferEdges_adj_of_notMem {G : SimpleGraph V} {v w : V} {S : Set V} (hvS : v ∉ S)
    (a b : V) :
    (transferEdges G v w S).Adj a b ↔
      (G.Adj a b ∧ ¬ ((a = w ∧ b ∈ S) ∨ (b = w ∧ a ∈ S))) ∨
        ((a = v ∧ b ∈ S) ∨ (b = v ∧ a ∈ S)) := by
  rw [transferEdges_adj_iff]
  refine or_congr_right ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨rfl, haS⟩ | ⟨rfl, haS⟩ <;> exact hvS haS

variable {G v w S}

private lemma mem_S_props {v w : V} {S : Set V}
    (hSw : S ⊆ G.neighborSet w) (hSv : Disjoint S (G.closedNeighborSet v))
    {x : V} (hx : x ∈ S) :
    x ≠ v ∧ ¬ G.Adj v x ∧ G.Adj w x ∧ x ≠ w := by
  have hnv : x ∉ G.closedNeighborSet v := Set.disjoint_left.mp hSv hx
  rw [mem_closedNeighborSet, not_or] at hnv
  have hwx : G.Adj w x := hSw hx
  exact ⟨hnv.1, hnv.2, hwx, hwx.ne.symm⟩

/-- Neighbor finset of `v` in `transferEdges G v w S`. -/
theorem neighborFinset_transferEdges_left [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hvw : v ≠ w) (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    (transferEdges G v w (S : Set V)).neighborFinset v = G.neighborFinset v ∪ S := by
  have hvS : v ∉ (S : Set V) := fun hv ↦
    Set.disjoint_left.mp hSv hv (self_mem_closedNeighborSet G v)
  ext y
  simp only [mem_neighborFinset, transferEdges_adj_of_notMem hvS, Finset.mem_union,
    Finset.mem_coe]
  constructor
  · rintro (⟨hvy, _⟩ | ⟨_, hy⟩ | ⟨_, hvS'⟩)
    · exact Or.inl hvy
    · exact Or.inr hy
    · exact absurd hvS' hvS
  · rintro (hvy | hy)
    · refine Or.inl ⟨hvy, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, hvS'⟩)
      · exact hvw h1
      · exact hvS hvS'
    · exact Or.inr (Or.inl ⟨trivial, hy⟩)

/-- Neighbor finset of `w` in `transferEdges G v w S`. -/
theorem neighborFinset_transferEdges_right [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hvw : v ≠ w) (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    (transferEdges G v w (S : Set V)).neighborFinset w = G.neighborFinset w \ S := by
  have hvS : v ∉ (S : Set V) := fun hv ↦
    Set.disjoint_left.mp hSv hv (self_mem_closedNeighborSet G v)
  have hwS : w ∉ (S : Set V) := fun hw ↦ G.loopless.irrefl w (hSw hw)
  ext y
  simp only [mem_neighborFinset, transferEdges_adj_of_notMem hvS, Finset.mem_sdiff,
    Finset.mem_coe]
  constructor
  · rintro (⟨hwy, hnot⟩ | ⟨heq, _⟩ | ⟨_, hwS'⟩)
    · exact ⟨hwy, fun hyS ↦ hnot (Or.inl ⟨trivial, hyS⟩)⟩
    · exact absurd heq.symm hvw
    · exact absurd hwS' hwS
  · rintro ⟨hwy, hyS⟩
    refine Or.inl ⟨hwy, ?_⟩
    rintro (⟨_, hy⟩ | ⟨hyw, _⟩)
    · exact hyS hy
    · exact hwy.ne hyw.symm

/-- Neighbor finset of `x ∉ {v, w}` in `transferEdges G v w S`. -/
theorem neighborFinset_transferEdges_of_ne [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj]
    {x : V} (hxv : x ≠ v) (hxw : x ≠ w) :
    (transferEdges G v w (S : Set V)).neighborFinset x =
      if x ∈ S then insert v ((G.neighborFinset x).erase w) else G.neighborFinset x := by
  have hvS : v ∉ (S : Set V) := fun hv ↦
    Set.disjoint_left.mp hSv hv (self_mem_closedNeighborSet G v)
  split_ifs with hxS
  · ext y
    simp only [mem_neighborFinset, transferEdges_adj_of_notMem hvS, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_coe]
    constructor
    · rintro (⟨hxy, hnot⟩ | ⟨rfl, _⟩ | ⟨hyv, _⟩)
      · exact Or.inr ⟨fun hyw ↦ hnot (Or.inr ⟨hyw, hxS⟩), hxy⟩
      · exact absurd rfl hxv
      · exact Or.inl hyv
    · rintro (rfl | ⟨hyw, hxy⟩)
      · exact Or.inr (Or.inr ⟨rfl, hxS⟩)
      · refine Or.inl ⟨hxy, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hxw h1
        · exact hyw h2
  · ext y
    simp only [mem_neighborFinset, transferEdges_adj_of_notMem hvS, Finset.mem_coe]
    constructor
    · rintro (⟨hxy, _⟩ | ⟨rfl, _⟩ | ⟨_, hxS'⟩)
      · exact hxy
      · exact absurd rfl hxv
      · exact absurd hxS' hxS
    · intro hxy
      refine Or.inl ⟨hxy, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, hxS'⟩)
      · exact hxw h1
      · exact hxS hxS'

/-- Degree of `v` in `transferEdges G v w S`. -/
theorem degree_transferEdges_left [Fintype V] [DecidableRel G.Adj]
    {S : Finset V} (hvw : v ≠ w) (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    (transferEdges G v w (S : Set V)).degree v = G.degree v + S.card := by
  classical
  have hnb := neighborFinset_transferEdges_left hvw hSv
  rw [← card_neighborFinset_eq_degree, hnb]
  have hdisj : Disjoint (G.neighborFinset v) S := by
    rw [Finset.disjoint_right]
    intro x hx hxN
    exact Set.disjoint_left.mp hSv (Finset.mem_coe.mpr hx)
      (neighborSet_subset_closedNeighborSet G v ((G.mem_neighborFinset v x).mp hxN))
  rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree]

/-- Degree of `w` in `transferEdges G v w S`. -/
theorem degree_transferEdges_right [Fintype V] [DecidableRel G.Adj]
    {S : Finset V} (hvw : v ≠ w) (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    (transferEdges G v w (S : Set V)).degree w = G.degree w - S.card := by
  classical
  have hnb := neighborFinset_transferEdges_right hvw hSw hSv
  rw [← card_neighborFinset_eq_degree, hnb]
  have hsub : S ⊆ G.neighborFinset w := fun x hx ↦
    (G.mem_neighborFinset w x).mpr (hSw (Finset.mem_coe.mpr hx))
  rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree]

/-- Every vertex `x ∉ {v, w}` preserves its degree in `transferEdges G v w S`. -/
theorem degree_transferEdges_of_ne [Fintype V] [DecidableRel G.Adj]
    {S : Finset V} (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj]
    {x : V} (hxv : x ≠ v) (hxw : x ≠ w) :
    (transferEdges G v w (S : Set V)).degree x = G.degree x := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_transferEdges_of_ne hSv hxv hxw]
  split_ifs with hxS
  · have hprops := mem_S_props hSw hSv (Finset.mem_coe.mpr hxS)
    have hvn : v ∉ (G.neighborFinset x).erase w := fun hv ↦
      hprops.2.1 ((G.mem_neighborFinset x v).mp (Finset.mem_erase.mp hv).2).symm
    have hwmem : w ∈ G.neighborFinset x := (G.mem_neighborFinset x w).mpr hprops.2.2.1.symm
    rw [Finset.card_insert_of_notMem hvn, Finset.card_erase_of_mem hwmem,
      card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree x := hprops.2.2.1.degree_pos_right
    omega
  · rw [card_neighborFinset_eq_degree]

/-- `transferEdges G v w S` preserves the total number of edges. -/
theorem card_edgeFinset_transferEdges [Fintype V] [DecidableRel G.Adj]
    {S : Finset V} (hvw : v ≠ w) (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    (transferEdges G v w (S : Set V)).edgeFinset.card = G.edgeFinset.card := by
  let G' := transferEdges G v w (S : Set V)
  have hd1 : ∑ x : V, G'.degree x = 2 * #G'.edgeFinset := G'.sum_degrees_eq_twice_card_edges
  have hd2 : ∑ x : V, G.degree x = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : V, G'.degree x = ∑ x : V, G.degree x := by
    classical
    have h1 : ∀ x : V, G'.degree x =
        if x = v then G.degree v + S.card
        else if x = w then G.degree w - S.card
        else G.degree x := fun x ↦ by
      split_ifs with h1 h2
      · subst h1; convert degree_transferEdges_left hvw hSv
      · subst h2; convert degree_transferEdges_right hvw hSw hSv
      · convert degree_transferEdges_of_ne hSw hSv h1 h2
    simp_rw [h1]
    have hsplit : ∀ f : V → ℕ,
        ∑ x : V, f x = f v + f w + ∑ x ∈ (Finset.univ.erase v).erase w, f x := fun f ↦ by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v),
        ← Finset.add_sum_erase (Finset.univ.erase v) f
          (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)]
      ring
    rw [hsplit, hsplit (fun x ↦ G.degree x)]
    simp only [↓reduceIte, hvw.symm]
    have hrest : ∑ x ∈ (Finset.univ.erase v).erase w,
        (if x = v then G.degree v + S.card
          else if x = w then G.degree w - S.card else G.degree x) =
        ∑ x ∈ (Finset.univ.erase v).erase w, G.degree x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxv, hxw]
    rw [hrest]
    have hsub : S.card ≤ G.degree w := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun x hx ↦
        (G.mem_neighborFinset w x).mpr (hSw (Finset.mem_coe.mpr hx))
    omega
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) (hd1.symm.trans (hsum.trans hd2))

/-- `transferEdges G v w S` preserves connectedness whenever `v` and `w` remain reachable in `G'`.
-/
theorem connected_transferEdges (hConn : G.Connected) (hvS : v ∉ S)
    (hreach : (transferEdges G v w S).Reachable v w) :
    (transferEdges G v w S).Connected := by
  let G' := transferEdges G v w S
  have : Nonempty V := hConn.nonempty
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p⟩ := hConn.preconnected a b
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy _ ih =>
    refine Reachable.trans ?_ ih
    by_cases hdel : (x = w ∧ y ∈ S) ∨ (y = w ∧ x ∈ S)
    · rcases hdel with ⟨rfl, hyS⟩ | ⟨rfl, hxS⟩
      · have hvy : G'.Adj v y :=
          (transferEdges_adj_of_notMem hvS v y).mpr (Or.inr (Or.inl ⟨rfl, hyS⟩))
        exact hreach.symm.trans hvy.reachable
      · have hvx : G'.Adj v x :=
          (transferEdges_adj_of_notMem hvS v x).mpr (Or.inr (Or.inl ⟨rfl, hxS⟩))
        exact hvx.reachable.symm.trans hreach
    · exact ((transferEdges_adj_of_notMem hvS x y).mpr (Or.inl ⟨hxy, hdel⟩)).reachable

/-- When `G.Adj v w`, `transferEdges G v w S` preserves `IsKCyclic k`. -/
theorem isKCyclic_transferEdges_of_adj [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hG : IsKCyclic G k) (hvw : G.Adj v w) {S : Finset V}
    (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    IsKCyclic (transferEdges G v w (S : Set V)) k := by
  have hvS : v ∉ (S : Set V) := fun hv ↦
    Set.disjoint_left.mp hSv hv (self_mem_closedNeighborSet G v)
  have hvw' : (transferEdges G v w (S : Set V)).Adj v w := by
    rw [transferEdges_adj_of_notMem hvS]
    refine Or.inl ⟨hvw, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, hvS'⟩)
    · exact hvw.ne h1
    · exact hvS hvS'
  refine ⟨connected_transferEdges hG.1 hvS hvw'.reachable, ?_⟩
  rw [card_edgeFinset_transferEdges hvw.ne hSw hSv, hG.2]

end TransferEdges

/-! ### 4. Exact $\mathrm{SDD}$ Difference Formula and Edge-Transfer Lemma -/

section TransferSdd

private lemma sym2_eq_left_iff {V : Type*} {a x y : V} : s(a, x) = s(a, y) ↔ x = y := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨-, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

private lemma sym2_ne_left_iff {V : Type*} {a x y : V} : s(a, x) ≠ s(a, y) ↔ x ≠ y :=
  not_congr sym2_eq_left_iff

private lemma disjoint_image_sym2_same {V : Type*} [DecidableEq V] (z : V)
    {A B : Finset V} (h : Disjoint A B) :
    Disjoint (A.image fun x ↦ s(z, x)) (B.image fun x ↦ s(z, x)) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  rcases Finset.mem_image.mp ha with ⟨a, haA, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b, hbB, heq⟩
  rw [sym2_eq_left_iff] at heq
  subst heq
  exact Finset.disjoint_left.mp h haA hbB

private lemma disjoint_image_sym2_diff {V : Type*} [DecidableEq V] {v w : V} (hvw : v ≠ w)
    {A B : Finset V} (hwA : w ∉ A) :
    Disjoint (A.image fun x ↦ s(v, x)) (B.image fun x ↦ s(w, x)) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  rcases Finset.mem_image.mp ha with ⟨a, haA, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b, hbB, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hvw h1.symm
  · subst h1
    exact hwA haA

private lemma notMem_image_sym2_left {V : Type*} [DecidableEq V] {v w : V} {A : Finset V}
    (hwA : w ∉ A) : s(v, w) ∉ A.image fun x ↦ s(v, x) := by
  rintro h
  rcases Finset.mem_image.mp h with ⟨a, haA, heq⟩
  rw [sym2_eq_left_iff] at heq
  exact hwA (heq ▸ haA)

private lemma notMem_image_sym2_right {V : Type*} [DecidableEq V] {v w : V} {B : Finset V}
    (hvB : v ∉ B) : s(v, w) ∉ B.image fun x ↦ s(w, x) := by
  rintro h
  rcases Finset.mem_image.mp h with ⟨b, hbB, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨_, h2⟩
  · subst h2; subst h1; exact hvB hbB
  · subst h2; exact hvB hbB

private lemma sum_image_sym2 {V : Type*} [DecidableEq V] (z : V) (A : Finset V) (f : V → V → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    ∑ e ∈ A.image (fun x ↦ s(z, x)), Sym2.lift ⟨f, hf⟩ e = ∑ x ∈ A, f z x := by
  rw [Finset.sum_image]
  · simp
  · intro x _ y _ h
    exact sym2_eq_left_iff.mp h

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_sdiff_pair {f : ℕ → ℕ → ℝ} (hf : ∀ x y, f x y = f y x)
    (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V} (hvw : v ≠ w) {S : Finset V}
    (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    G.edgeDegreeSum f hf - (transferEdges G v w (S : Set V)).edgeDegreeSum f hf =
      (if G.Adj v w then
        f (G.degree v) (G.degree w) -
          f ((transferEdges G v w (S : Set V)).degree v)
            ((transferEdges G v w (S : Set V)).degree w)
      else 0) +
      ∑ u ∈ G.neighborFinset v \ G.closedNeighborFinset w,
        (f (G.degree v) (G.degree u) -
          f ((transferEdges G v w (S : Set V)).degree v) (G.degree u)) +
      ∑ y ∈ G.neighborFinset v ∩ G.neighborFinset w,
        (f (G.degree v) (G.degree y) + f (G.degree w) (G.degree y) -
          f ((transferEdges G v w (S : Set V)).degree v) (G.degree y) -
          f ((transferEdges G v w (S : Set V)).degree w) (G.degree y)) +
      ∑ x ∈ S,
        (f (G.degree w) (G.degree x) -
          f ((transferEdges G v w (S : Set V)).degree v) (G.degree x)) +
      ∑ r ∈ (G.neighborFinset w \ G.closedNeighborFinset v) \ S,
        (f (G.degree w) (G.degree r) -
          f ((transferEdges G v w (S : Set V)).degree w) (G.degree r)) := by
  let G' := transferEdges G v w (S : Set V)
  change G.edgeDegreeSum f hf - G'.edgeDegreeSum f hf = _
  let gG : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ f (G.degree a) (G.degree b), fun _ _ ↦ hf _ _⟩
  let gG' : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ f (G'.degree a) (G'.degree b), fun _ _ ↦ hf _ _⟩
  have hdeg : ∀ x, x ≠ v → x ≠ w → G'.degree x = G.degree x :=
    fun x hxv hxw ↦ degree_transferEdges_of_ne hSw hSv hxv hxw
  let N1 := G.neighborFinset v \ G.closedNeighborFinset w
  let N2 := G.neighborFinset v ∩ G.neighborFinset w
  let R := (G.neighborFinset w \ G.closedNeighborFinset v) \ S
  let EvwG := G.edgeFinset.filter fun e ↦ v ∈ e ∨ w ∈ e
  let ErestG := G.edgeFinset.filter fun e ↦ ¬ (v ∈ e ∨ w ∈ e)
  let EvwG' := G'.edgeFinset.filter fun e ↦ v ∈ e ∨ w ∈ e
  let ErestG' := G'.edgeFinset.filter fun e ↦ ¬ (v ∈ e ∨ w ∈ e)
  have hvS : v ∉ (S : Set V) := fun hv ↦
    Set.disjoint_left.mp hSv hv (self_mem_closedNeighborSet G v)
  have hErest_eq : ErestG' = ErestG := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [ErestG', ErestG, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
        Sym2.mem_iff, not_or]
      constructor
      · rintro ⟨hadj, hna, hnb⟩
        have hav : a ≠ v := Ne.symm hna.1
        have haw : a ≠ w := Ne.symm hnb.1
        have hbv : b ≠ v := Ne.symm hna.2
        have hbw : b ≠ w := Ne.symm hnb.2
        rw [transferEdges_adj_of_notMem hvS] at hadj
        rcases hadj with ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨h, hna, hnb⟩
        · exact absurd rfl hav
        · exact absurd rfl hbv
      · rintro ⟨hadj, hna, hnb⟩
        have haw : a ≠ w := Ne.symm hnb.1
        have hbw : b ≠ w := Ne.symm hnb.2
        refine ⟨?_, hna, hnb⟩
        rw [transferEdges_adj_of_notMem hvS]
        refine Or.inl ⟨hadj, fun h ↦ ?_⟩
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact haw h1
        · exact hbw h1
  have hsum_rest : ∑ e ∈ ErestG', gG' e = ∑ e ∈ ErestG, gG e := by
    rw [hErest_eq]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
      have hna := (Finset.mem_filter.mp he).2
      simp only [Sym2.mem_iff, not_or] at hna
      change f (G'.degree a) (G'.degree b) = f (G.degree a) (G.degree b)
      rw [hdeg a (Ne.symm hna.1.1) (Ne.symm hna.2.1),
        hdeg b (Ne.symm hna.1.2) (Ne.symm hna.2.2)]
  have hsplitG : G.edgeDegreeSum f hf = ∑ e ∈ EvwG, gG e + ∑ e ∈ ErestG, gG e := by
    rw [edgeDegreeSum_def, edgeWeightSum_def]
    exact (Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e ↦ v ∈ e ∨ w ∈ e) gG).symm
  have hsplitG' : G'.edgeDegreeSum f hf = ∑ e ∈ EvwG', gG' e + ∑ e ∈ ErestG', gG' e := by
    rw [edgeDegreeSum_def, edgeWeightSum_def]
    exact (Finset.sum_filter_add_sum_filter_not G'.edgeFinset (fun e ↦ v ∈ e ∨ w ∈ e) gG').symm
  have hwN1 : w ∉ N1 := fun h ↦
    (Finset.mem_sdiff.mp h).2 (self_mem_closedNeighborFinset G w)
  have hwN2 : w ∉ N2 := fun h ↦
    G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp h).2)
  have hvN2 : v ∉ N2 := fun h ↦
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).1)
  have hvR : v ∉ R := fun h ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (self_mem_closedNeighborFinset G v)
  have hwR : w ∉ R := fun h ↦
    G.loopless.irrefl w
      ((G.mem_neighborFinset w w).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1)
  have hvS' : v ∉ S := fun h ↦ hvS (Finset.mem_coe.mpr h)
  have hwS' : w ∉ S := fun h ↦ G.loopless.irrefl w (hSw (Finset.mem_coe.mpr h))
  have hN1N2 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 ((mem_closedNeighborFinset G w x).mpr
      (Or.inr ((G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hx2).2)))
  have hSR : Disjoint S R := Finset.disjoint_right.mpr fun _ hr ↦ (Finset.mem_sdiff.mp hr).2
  have hN2S : Disjoint N2 S := by
    rw [Finset.disjoint_left]
    intro x hx2 hxS
    exact Set.disjoint_left.mp hSv (Finset.mem_coe.mpr hxS)
      ((mem_closedNeighborSet G v x).mpr
        (Or.inr ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx2).1)))
  have hN2R : Disjoint N2 R := by
    rw [Finset.disjoint_left]
    intro x hx2 hxR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 ((mem_closedNeighborFinset G v x).mpr
      (Or.inr ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx2).1)))
  have hN1S : Disjoint N1 S := by
    rw [Finset.disjoint_left]
    intro x hx1 hxS
    exact Set.disjoint_left.mp hSv (Finset.mem_coe.mpr hxS) ((mem_closedNeighborSet G v x).mpr
      (Or.inr ((G.mem_neighborFinset v x).mp (Finset.mem_sdiff.mp hx1).1)))
  let B0 : Finset (Sym2 V) := if G.Adj v w then {s(v, w)} else ∅
  let B1 := N1.image fun u ↦ s(v, u)
  let B2 := N2.image fun y ↦ s(v, y)
  let B3 := N2.image fun y ↦ s(w, y)
  let B4 := S.image fun x ↦ s(w, x)
  let B5 := R.image fun r ↦ s(w, r)
  let B4' := S.image fun x ↦ s(v, x)
  have hb0_disj : ∀ X : Finset (Sym2 V), s(v, w) ∉ X → Disjoint B0 X := fun X hX ↦ by
    dsimp only [B0]
    by_cases hvw' : G.Adj v w <;> simp [hvw', hX]
  have hEvwG_eq : EvwG = B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 := by
    ext e
    constructor
    · induction e using Sym2.ind with | _ a b =>
        simp only [EvwG, B0, B1, B2, B3, B4, B5, N1, N2, R, Finset.mem_filter, mem_edgeFinset,
          mem_edgeSet, Sym2.mem_iff, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_inter, mem_neighborFinset, mem_closedNeighborFinset]
        rintro ⟨hab, (rfl | rfl) | (rfl | rfl)⟩
        · by_cases hbw : b = w
          · subst hbw; left; left; left; left; left; simp [hab]
          · by_cases hwb : G.Adj w b
            · left; left; left; right; exact ⟨b, ⟨hab, hwb⟩, rfl⟩
            · left; left; left; left; right; refine ⟨b, ⟨hab, ?_⟩, rfl⟩
              rintro (rfl | h); exacts [hbw rfl, hwb h]
        · by_cases haw : a = w
          · subst haw; left; left; left; left; left; simp [hab.symm, Sym2.eq_swap]
          · by_cases hwa : G.Adj w a
            · left; left; left; right; exact ⟨a, ⟨hab.symm, hwa⟩, Sym2.eq_swap⟩
            · left; left; left; left; right; refine ⟨a, ⟨hab.symm, ?_⟩, Sym2.eq_swap⟩
              rintro (rfl | h); exacts [haw rfl, hwa h]
        · by_cases hbv : b = v
          · subst hbv; left; left; left; left; left; simp [hab.symm, Sym2.eq_swap]
          · by_cases hvb : G.Adj v b
            · left; left; right; exact ⟨b, ⟨hvb, hab⟩, rfl⟩
            · by_cases hbS : b ∈ S
              · left; right; exact ⟨b, hbS, rfl⟩
              · right; refine ⟨b, ⟨⟨hab, ?_⟩, hbS⟩, rfl⟩
                rintro (rfl | h); exacts [hbv rfl, hvb h]
        · by_cases hav : a = v
          · subst hav; left; left; left; left; left; simp [hab]
          · by_cases hva : G.Adj v a
            · left; left; right; exact ⟨a, ⟨hva, hab.symm⟩, Sym2.eq_swap⟩
            · by_cases haS : a ∈ S
              · left; right; exact ⟨a, haS, Sym2.eq_swap⟩
              · right; refine ⟨a, ⟨⟨hab.symm, ?_⟩, haS⟩, Sym2.eq_swap⟩
                rintro (rfl | h); exacts [hav rfl, hva h]
    · simp only [EvwG, B0, B1, B2, B3, B4, B5, N1, N2, R, Finset.mem_filter, mem_edgeFinset,
        Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter,
        mem_neighborFinset]
      rintro (((((h0 | ⟨u, ⟨hvu, _⟩, rfl⟩) | ⟨y, ⟨hvy, _⟩, rfl⟩) |
        ⟨y, ⟨_, hwy⟩, rfl⟩) | ⟨x, hxS, rfl⟩) | ⟨r, ⟨⟨hwr, _⟩, _⟩, rfl⟩)
      · split_ifs at h0 with hvw'
        · rw [Finset.mem_singleton] at h0; rw [h0]
          exact ⟨hvw', Or.inl (Sym2.mem_mk_left v w)⟩
        · simp at h0
      · exact ⟨hvu, Or.inl (Sym2.mem_mk_left v u)⟩
      · exact ⟨hvy, Or.inl (Sym2.mem_mk_left v y)⟩
      · exact ⟨hwy, Or.inr (Sym2.mem_mk_left w y)⟩
      · exact ⟨hSw (Finset.mem_coe.mpr hxS), Or.inr (Sym2.mem_mk_left w x)⟩
      · exact ⟨hwr, Or.inr (Sym2.mem_mk_left w r)⟩
  have hEvwG'_eq : EvwG' = B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4' ∪ B5 := by
    ext e
    constructor
    · induction e using Sym2.ind with | _ a b =>
        simp only [EvwG', B0, B1, B2, B3, B4', B5, N1, N2, R, Finset.mem_filter, mem_edgeFinset,
          mem_edgeSet, Sym2.mem_iff, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_inter, mem_neighborFinset, mem_closedNeighborFinset]
        dsimp only [G']
        rw [transferEdges_adj_of_notMem hvS]
        rintro ⟨(⟨hab, hnot⟩ | ⟨rfl, hbS⟩ | ⟨rfl, haS⟩), hvw_mem⟩
        · rcases hvw_mem with (rfl | rfl) | (rfl | rfl)
          · by_cases hbw : b = w
            · subst hbw; left; left; left; left; left; simp [hab]
            · by_cases hwb : G.Adj w b
              · left; left; left; right; exact ⟨b, ⟨hab, hwb⟩, rfl⟩
              · left; left; left; left; right; refine ⟨b, ⟨hab, ?_⟩, rfl⟩
                rintro (rfl | h); exacts [hbw rfl, hwb h]
          · by_cases haw : a = w
            · subst haw; left; left; left; left; left; simp [hab.symm, Sym2.eq_swap]
            · by_cases hwa : G.Adj w a
              · left; left; left; right; exact ⟨a, ⟨hab.symm, hwa⟩, Sym2.eq_swap⟩
              · left; left; left; left; right; refine ⟨a, ⟨hab.symm, ?_⟩, Sym2.eq_swap⟩
                rintro (rfl | h); exacts [haw rfl, hwa h]
          · by_cases hbv : b = v
            · subst hbv; left; left; left; left; left; simp [hab.symm, Sym2.eq_swap]
            · by_cases hvb : G.Adj v b
              · left; left; right; exact ⟨b, ⟨hvb, hab⟩, rfl⟩
              · have hbS : b ∉ S := fun h ↦ hnot (Or.inl ⟨rfl, h⟩)
                right; refine ⟨b, ⟨⟨hab, ?_⟩, hbS⟩, rfl⟩
                rintro (rfl | h); exacts [hbv rfl, hvb h]
          · by_cases hav : a = v
            · subst hav; left; left; left; left; left; simp [hab]
            · by_cases hva : G.Adj v a
              · left; left; right; exact ⟨a, ⟨hva, hab.symm⟩, Sym2.eq_swap⟩
              · have haS : a ∉ S := fun h ↦ hnot (Or.inr ⟨rfl, h⟩)
                right; refine ⟨a, ⟨⟨hab.symm, ?_⟩, haS⟩, Sym2.eq_swap⟩
                rintro (rfl | h); exacts [hav rfl, hva h]
        · left; right; exact ⟨b, hbS, rfl⟩
        · left; right; exact ⟨a, haS, Sym2.eq_swap⟩
    · simp only [EvwG', B0, B1, B2, B3, B4', B5, N1, N2, R, Finset.mem_filter, mem_edgeFinset,
        Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter,
        mem_neighborFinset, mem_closedNeighborFinset]
      rintro (((((h0 | ⟨u, ⟨hvu, hnu⟩, rfl⟩) | ⟨y, ⟨hvy, hwy⟩, rfl⟩) |
        ⟨y, ⟨hvy, hwy⟩, rfl⟩) | ⟨x, hxS, rfl⟩) | ⟨r, ⟨⟨hwr, hnr⟩, hrS⟩, rfl⟩)
      · split_ifs at h0 with hvw'
        · rw [Finset.mem_singleton] at h0; rw [h0]
          dsimp only [G']
          rw [mem_edgeSet, transferEdges_adj_of_notMem hvS]
          refine ⟨Or.inl ⟨hvw', ?_⟩, Or.inl (Sym2.mem_mk_left v w)⟩
          rintro (⟨h1, _⟩ | ⟨_, hvS1⟩)
          · exact hvw h1
          · exact hvS' hvS1
        · simp at h0
      · dsimp only [G']
        rw [mem_edgeSet, transferEdges_adj_of_notMem hvS]
        refine ⟨Or.inl ⟨hvu, ?_⟩, Or.inl (Sym2.mem_mk_left v u)⟩
        rintro (⟨h1, _⟩ | ⟨huw, _⟩)
        · exact hvw h1
        · exact hnu (Or.inl huw)
      · dsimp only [G']
        rw [mem_edgeSet, transferEdges_adj_of_notMem hvS]
        refine ⟨Or.inl ⟨hvy, ?_⟩, Or.inl (Sym2.mem_mk_left v y)⟩
        rintro (⟨h1, _⟩ | ⟨hyw, _⟩)
        · exact hvw h1
        · exact G.loopless.irrefl y (hyw ▸ hwy)
      · dsimp only [G']
        rw [mem_edgeSet, transferEdges_adj_of_notMem hvS]
        refine ⟨Or.inl ⟨hwy, ?_⟩, Or.inr (Sym2.mem_mk_left w y)⟩
        rintro (⟨_, hyS⟩ | ⟨hyw, _⟩)
        · exact Finset.disjoint_left.mp hN2S
            (Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset v y).mpr hvy, (G.mem_neighborFinset w y).mpr hwy⟩)
            hyS
        · exact G.loopless.irrefl y (hyw ▸ hwy)
      · dsimp only [G']
        rw [mem_edgeSet, transferEdges_adj_of_notMem hvS]
        exact ⟨Or.inr (Or.inl ⟨rfl, hxS⟩), Or.inl (Sym2.mem_mk_left v x)⟩
      · dsimp only [G']
        rw [mem_edgeSet, transferEdges_adj_of_notMem hvS]
        refine ⟨Or.inl ⟨hwr, ?_⟩, Or.inr (Sym2.mem_mk_left w r)⟩
        rintro (⟨_, hrS'⟩ | ⟨hrw, _⟩)
        · exact hrS hrS'
        · exact G.loopless.irrefl r (hrw ▸ hwr)
  have hsumG_vw : ∑ e ∈ EvwG, gG e =
      (if G.Adj v w then f (G.degree v) (G.degree w) else 0) +
      ∑ u ∈ N1, f (G.degree v) (G.degree u) +
      ∑ y ∈ N2, f (G.degree v) (G.degree y) +
      ∑ y ∈ N2, f (G.degree w) (G.degree y) +
      ∑ x ∈ S, f (G.degree w) (G.degree x) +
      ∑ r ∈ R, f (G.degree w) (G.degree r) := by
    have hd01 : Disjoint B0 B1 := hb0_disj B1 (notMem_image_sym2_left hwN1)
    have hd02 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_union_left.mpr
      ⟨hb0_disj B2 (notMem_image_sym2_left hwN2), disjoint_image_sym2_same v hN1N2⟩
    have hd03 : Disjoint (B0 ∪ B1 ∪ B2) B3 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨hb0_disj B3 (notMem_image_sym2_right hvN2), disjoint_image_sym2_diff hvw hwN1⟩,
        disjoint_image_sym2_diff hvw hwN2⟩
    have hd04 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3) B4 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hb0_disj B4 (notMem_image_sym2_right hvS'), disjoint_image_sym2_diff hvw hwN1⟩,
          disjoint_image_sym2_diff hvw hwN2⟩,
        disjoint_image_sym2_same w hN2S⟩
    have hd05 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4) B5 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hb0_disj B5 (notMem_image_sym2_right hvR), disjoint_image_sym2_diff hvw hwN1⟩,
            disjoint_image_sym2_diff hvw hwN2⟩,
          disjoint_image_sym2_same w hN2R⟩,
        disjoint_image_sym2_same w hSR⟩
    rw [hEvwG_eq, Finset.sum_union hd05, Finset.sum_union hd04, Finset.sum_union hd03,
      Finset.sum_union hd02, Finset.sum_union hd01]
    have hb0 : ∑ e ∈ B0, gG e = if G.Adj v w then f (G.degree v) (G.degree w) else 0 := by
      dsimp only [B0]
      by_cases hvw' : G.Adj v w <;> simp [hvw', gG]
    rw [hb0,
      sum_image_sym2 v N1 _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 v N2 _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 w N2 _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 w S _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 w R _ (fun _ _ ↦ hf _ _)]
  have hsumG'_vw : ∑ e ∈ EvwG', gG' e =
      (if G.Adj v w then f (G'.degree v) (G'.degree w) else 0) +
      ∑ u ∈ N1, f (G'.degree v) (G.degree u) +
      ∑ y ∈ N2, f (G'.degree v) (G.degree y) +
      ∑ y ∈ N2, f (G'.degree w) (G.degree y) +
      ∑ x ∈ S, f (G'.degree v) (G.degree x) +
      ∑ r ∈ R, f (G'.degree w) (G.degree r) := by
    have hd01 : Disjoint B0 B1 := hb0_disj B1 (notMem_image_sym2_left hwN1)
    have hd02 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_union_left.mpr
      ⟨hb0_disj B2 (notMem_image_sym2_left hwN2), disjoint_image_sym2_same v hN1N2⟩
    have hd03 : Disjoint (B0 ∪ B1 ∪ B2) B3 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨hb0_disj B3 (notMem_image_sym2_right hvN2), disjoint_image_sym2_diff hvw hwN1⟩,
        disjoint_image_sym2_diff hvw hwN2⟩
    have hd04' : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3) B4' := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hb0_disj B4' (notMem_image_sym2_left hwS'), disjoint_image_sym2_same v hN1S⟩,
          disjoint_image_sym2_same v hN2S⟩,
        (disjoint_image_sym2_diff hvw hwS').symm⟩
    have hd05' : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4') B5 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hb0_disj B5 (notMem_image_sym2_right hvR), disjoint_image_sym2_diff hvw hwN1⟩,
            disjoint_image_sym2_diff hvw hwN2⟩,
          disjoint_image_sym2_same w hN2R⟩,
        disjoint_image_sym2_diff hvw hwS'⟩
    rw [hEvwG'_eq, Finset.sum_union hd05', Finset.sum_union hd04', Finset.sum_union hd03,
      Finset.sum_union hd02, Finset.sum_union hd01]
    have hb0 : ∑ e ∈ B0, gG' e = if G.Adj v w then f (G'.degree v) (G'.degree w) else 0 := by
      dsimp only [B0]
      by_cases hvw' : G.Adj v w <;> simp [hvw', gG']
    have hcongr1 :
        ∑ u ∈ N1, f (G'.degree v) (G'.degree u) = ∑ u ∈ N1, f (G'.degree v) (G.degree u) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hun := (G.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp hu).1
        have huw : u ≠ w := fun h ↦
          (Finset.mem_sdiff.mp hu).2 (h ▸ self_mem_closedNeighborFinset G w)
        rw [hdeg u hun.ne.symm huw]
    have hcongr2 :
        ∑ y ∈ N2, f (G'.degree v) (G'.degree y) = ∑ y ∈ N2, f (G'.degree v) (G.degree y) :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hyv := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1
        have hyw := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy).2
        rw [hdeg y hyv.ne.symm hyw.ne.symm]
    have hcongr3 :
        ∑ y ∈ N2, f (G'.degree w) (G'.degree y) = ∑ y ∈ N2, f (G'.degree w) (G.degree y) :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hyv := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1
        have hyw := (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy).2
        rw [hdeg y hyv.ne.symm hyw.ne.symm]
    have hcongr4 : ∑ x ∈ S, f (G'.degree v) (G'.degree x) = ∑ x ∈ S, f (G'.degree v) (G.degree x) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hprops := mem_S_props hSw hSv (Finset.mem_coe.mpr hx)
        rw [hdeg x hprops.1 hprops.2.2.2]
    have hcongr5 : ∑ r ∈ R, f (G'.degree w) (G'.degree r) = ∑ r ∈ R, f (G'.degree w) (G.degree r) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hrn := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1
        have hwr := (G.mem_neighborFinset w r).mp hrn
        have hrv : r ≠ v := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2 (h ▸ self_mem_closedNeighborFinset G v)
        rw [hdeg r hrv hwr.ne.symm]
    rw [hb0,
      sum_image_sym2 v N1 _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 v N2 _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 w N2 _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 v S _ (fun _ _ ↦ hf _ _),
      sum_image_sym2 w R _ (fun _ _ ↦ hf _ _),
      hcongr1, hcongr2, hcongr3, hcongr4, hcongr5]
  rw [hsplitG, hsplitG', hsum_rest, add_sub_add_right_eq_sub, hsumG_vw, hsumG'_vw]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  split_ifs <;> ring

/-- Exact `symmetricDivisionDegIndex` difference formula under `transferEdges G v w S`. -/
theorem sdd_sub_transferEdges_eq (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V}
    (hvw : v ≠ w) {S : Finset V} (hSw : (S : Set V) ⊆ G.neighborSet w)
    (hSv : Disjoint (S : Set V) (G.closedNeighborSet v))
    [DecidableRel (transferEdges G v w (S : Set V)).Adj] :
    G.symmetricDivisionDegIndex -
        (transferEdges G v w (S : Set V)).symmetricDivisionDegIndex =
      (if G.Adj v w then
        sddWeight (G.degree v : ℝ) (G.degree w : ℝ) -
          sddWeight ((G.degree v + S.card : ℕ) : ℝ) ((G.degree w - S.card : ℕ) : ℝ)
      else 0) +
      ∑ u ∈ G.neighborFinset v \ G.closedNeighborFinset w,
        (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
          sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree u : ℝ)) +
      ∑ y ∈ G.neighborFinset v ∩ G.neighborFinset w,
        (sddWeight (G.degree v : ℝ) (G.degree y : ℝ) +
          sddWeight (G.degree w : ℝ) (G.degree y : ℝ) -
          sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree y : ℝ) -
          sddWeight ((G.degree w - S.card : ℕ) : ℝ) (G.degree y : ℝ)) +
      ∑ x ∈ S,
        (sddWeight (G.degree w : ℝ) (G.degree x : ℝ) -
          sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree x : ℝ)) +
      ∑ r ∈ (G.neighborFinset w \ G.closedNeighborFinset v) \ S,
        (sddWeight (G.degree w : ℝ) (G.degree r : ℝ) -
          sddWeight ((G.degree w - S.card : ℕ) : ℝ) (G.degree r : ℝ)) := by
  rw [symmetricDivisionDegIndex_def, symmetricDivisionDegIndex_def]
  have hdiff := sum_sdiff_pair (f := fun x y ↦ sddWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ sddWeight_comm _ _) G hvw hSw hSv
  rw [degree_transferEdges_left hvw hSv, degree_transferEdges_right hvw hSw hSv] at hdiff
  exact hdiff

/-- **Edge-transfer lemma**: if `v` has maximum degree in `G`, `vw ∈ E(G)`,
and `S = {x ∈ N_G(w) \ N_G[v] | d_x ≤ d_w}` is nonempty, then transferring the edges `wx`
(`x ∈ S`) to `vx` strictly increases the symmetric division deg index (`SDD(G) - SDD(G') < 0`). -/
theorem sdd_sub_transferEdges_lt_zero (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V}
    (hv : G.degree v = G.maxDegree) (hvw : G.Adj v w)
    (hne : ((G.neighborFinset w \ G.closedNeighborFinset v).filter
      fun x ↦ G.degree x ≤ G.degree w).Nonempty)
    [DecidableRel (transferEdges G v w
      (((G.neighborFinset w \ G.closedNeighborFinset v).filter
        fun x ↦ G.degree x ≤ G.degree w : Finset V) : Set V)).Adj] :
    G.symmetricDivisionDegIndex -
      (transferEdges G v w
        (((G.neighborFinset w \ G.closedNeighborFinset v).filter
          fun x ↦ G.degree x ≤ G.degree w : Finset V) : Set V)).symmetricDivisionDegIndex < 0 := by
  let S : Finset V := (G.neighborFinset w \ G.closedNeighborFinset v).filter
    fun x ↦ G.degree x ≤ G.degree w
  have hSw : (S : Set V) ⊆ G.neighborSet w := fun x hx ↦
    (G.mem_neighborFinset w x).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp hx)).1).1
  have hSv : Disjoint (S : Set V) (G.closedNeighborSet v) := by
    rw [Set.disjoint_left]
    intro x hx hxcl
    have hcl' : x ∈ G.closedNeighborFinset v := by simpa [coe_closedNeighborFinset] using hxcl
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2 hcl'
  have hs_pos : 0 < S.card := Finset.card_pos.mpr hne
  have hv_mem_w : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
  have hv_nmem_S : v ∉ S := fun h ↦
    Set.disjoint_left.mp hSv (Finset.mem_coe.mpr h) (self_mem_closedNeighborSet G v)
  have hS_sub : S ⊆ (G.neighborFinset w).erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxv ↦ hv_nmem_S (hxv ▸ hx),
      (G.mem_neighborFinset w x).mpr (hSw (Finset.mem_coe.mpr hx))⟩
  have hcard_lt : S.card < G.degree w := by
    have h1 : S.card ≤ ((G.neighborFinset w).erase v).card := Finset.card_le_card hS_sub
    rw [Finset.card_erase_of_mem hv_mem_w, card_neighborFinset_eq_degree] at h1
    have hpos_w : 0 < G.degree w := hvw.degree_pos_right
    omega
  let p : ℕ := G.degree w - S.card
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hcard_lt
  have hdw_eq : G.degree w = p + S.card := (Nat.sub_add_cancel hcard_lt.le).symm
  have hdw_le_dv : G.degree w ≤ G.degree v := hv ▸ G.degree_le_maxDegree w
  rw [sdd_sub_transferEdges_eq G hvw.ne hSw hSv]
  simp only [hvw, ↓reduceIte]
  have hterm0 : sddWeight (G.degree v : ℝ) (G.degree w : ℝ) -
      sddWeight ((G.degree v + S.card : ℕ) : ℝ) ((G.degree w - S.card : ℕ) : ℝ) < 0 := by
    change sddWeight (G.degree v : ℝ) (G.degree w : ℝ) -
      sddWeight ((G.degree v + S.card : ℕ) : ℝ) (p : ℝ) < 0
    rw [hdw_eq]
    push_cast
    exact sddWeight_bridge_sub_lt_zero (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hs_pos)
      (by exact_mod_cast hdw_eq ▸ hdw_le_dv)
  have hterm1 : ∑ u ∈ G.neighborFinset v \ G.closedNeighborFinset w,
      (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
        sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree u : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun u hu ↦ ?_
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp hu).1
    have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr huv.degree_pos_right
    have hdu_le : (G.degree u : ℝ) ≤ G.degree v := by
      exact_mod_cast hv ▸ G.degree_le_maxDegree u
    have hlt : (G.degree v : ℝ) < ((G.degree v + S.card : ℕ) : ℝ) := by
      push_cast; linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
    exact sub_nonpos.mpr (sddWeight_lt_sddWeight_of_le_lt hdu_pos hdu_le hlt).le
  have hterm2 : ∑ y ∈ G.neighborFinset v ∩ G.neighborFinset w,
      (sddWeight (G.degree v : ℝ) (G.degree y : ℝ) +
        sddWeight (G.degree w : ℝ) (G.degree y : ℝ) -
        sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree y : ℝ) -
        sddWeight ((G.degree w - S.card : ℕ) : ℝ) (G.degree y : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun y hy ↦ ?_
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1
    have hdy_pos : (0 : ℝ) < G.degree y := Nat.cast_pos.mpr hvy.degree_pos_right
    have hsc_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs_pos
    have hsc_lt : (S.card : ℝ) < G.degree w := Nat.cast_lt.mpr hcard_lt
    have hdw_le : (G.degree w : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdw_le_dv
    have hcast_add : ((G.degree v + S.card : ℕ) : ℝ) = (G.degree v : ℝ) + (S.card : ℝ) := by
      push_cast; rfl
    have hcast_sub : ((G.degree w - S.card : ℕ) : ℝ) = (G.degree w : ℝ) - (S.card : ℝ) := by
      rw [Nat.cast_sub hcard_lt.le]
    rw [hcast_add, hcast_sub]
    exact (sddWeight_pair_sub_lt_zero hdy_pos hsc_pos hsc_lt hdw_le).le
  have hterm3 : ∑ x ∈ S,
      (sddWeight (G.degree w : ℝ) (G.degree x : ℝ) -
        sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree x : ℝ)) < 0 := by
    refine Finset.sum_neg (fun x hx ↦ ?_) hne
    have hprops := mem_S_props hSw hSv (Finset.mem_coe.mpr hx)
    have hdx_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr hprops.2.2.1.degree_pos_right
    have hdx_le : (G.degree x : ℝ) ≤ G.degree w :=
      Nat.cast_le.mpr (Finset.mem_filter.mp hx).2
    have hlt : (G.degree w : ℝ) < ((G.degree v + S.card : ℕ) : ℝ) := by
      push_cast
      have : (G.degree w : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdw_le_dv
      linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
    exact sub_neg.mpr (sddWeight_lt_sddWeight_of_le_lt hdx_pos hdx_le hlt)
  have hterm4 : ∑ r ∈ (G.neighborFinset w \ G.closedNeighborFinset v) \ S,
      (sddWeight (G.degree w : ℝ) (G.degree r : ℝ) -
        sddWeight ((G.degree w - S.card : ℕ) : ℝ) (G.degree r : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun r hr ↦ ?_
    have hr_diff := (Finset.mem_sdiff.mp hr).1
    have hwr : G.Adj w r := (G.mem_neighborFinset w r).mp (Finset.mem_sdiff.mp hr_diff).1
    have hdr_gt : G.degree w < G.degree r := by
      by_contra hle
      push Not at hle
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hr_diff, hle⟩)
    have hdw'_pos : (0 : ℝ) < ((G.degree w - S.card : ℕ) : ℝ) := Nat.cast_pos.mpr hp_pos
    have hdw'_lt : ((G.degree w - S.card : ℕ) : ℝ) < G.degree w := by
      rw [Nat.cast_sub hcard_lt.le]
      linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
    have hdw_lt_dr : (G.degree w : ℝ) < G.degree r := Nat.cast_lt.mpr hdr_gt
    exact sub_nonpos.mpr (sddWeight_lt_sddWeight_of_lt_lt hdw'_pos hdw'_lt hdw_lt_dr).le
  linarith

end TransferSdd

end Papers.arxiv_2609_10561
