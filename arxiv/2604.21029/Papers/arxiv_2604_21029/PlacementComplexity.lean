module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Emil Korladinov, Antonin Novak,
   Zdeněk Hanzálek, Erik Sonntag, František Štěpánek, "Integrated packing, placement,
   scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case
   with a planar transport system", arXiv:2604.21029 (v1), https://arxiv.org/abs/2604.21029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21029.Basic
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of the Placement Problem on Line Layouts

Formalizes Section 5.1 (Proposition 1) of Korladinov, Novák, Hanzálek, Sonntag, and Štěpánek
(`arXiv:2604.21029v1`), proving unconditional $\mathrm{NP}$-hardness of the decision version of
the planar tile placement problem under standard Lean axioms, even when restricted to line layouts
with two interfaces.

## Main declarations

- **Decision problem & languages**: `PlacementDecisionInstance`,
  `PlacementDecisionInstance.IsWellFormed`, `PlacementDecisionInstance.layoutFinset`,
  `PlacementDecisionInstance.tilePacking`, `PlacementDecisionInstance.orderFinset`,
  `PlacementDecisionInstance.HasPlacementWithin`,
  `placementTotalCost_le_mul_iff_placementObj_le`, `hasPlacementWithin_iff_exists_placementObj_le`,
  `lineLayoutList`, `placementDecisionLanguage`, `linePlacementDecisionLanguage`,
  `placementNoWitness`.
- **Unary bit-string encoding**: `encodeUnaryNatList`, `encodeCoordList`,
  `encodeUnaryNatListList`, `encodePlacementDecision`, `encodePlacementDecision_injective`.
- **X3C reduction & sharp lower bounds**: `x3cPacking`, `exactThreeCoverToPlacement`,
  `exactThreeCoverToPlacementLiteralQ`, `x3c_line_route_length_ge`,
  `x3c_same_iface_impossible_of_two_le`, `exists_x3c_q_one_same_iface_optimal`,
  `x3c_literal_threshold_q_counterexample`.
- **Correctness & NP-hardness**: `exactThreeCoverToPlacement_mem_iff`,
  `exactThreeCoverToPlacement_mem_line_iff`, `computableInPolyTime_exactThreeCoverToPlacement`,
  `polyTimeManyOneReducible_exactThreeCover_placement`,
  `polyTimeManyOneReducible_exactThreeCover_linePlacement`, `isNPHard_placementDecision`,
  `isNPHard_linePlacementDecision`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2604.21029v1`): Section 5.1,
  Proposition 1 (lines 675–802).

## Formalization Notes

In `arXiv:2604.21029v1` Section 5.1 (lines 703–757), the X3C reduction places $q$ dispensing
tiles between two interfaces at $(1, 1)$ and $(1, q + 2)$, which gives a route of Manhattan length
$q + 1$ mover steps rather than $q$ steps (witnessed by `x3c_literal_threshold_q_counterexample`).
In addition, the assertion at line 755 that no optimal route starts and finishes at the same
interface holds for $q \ge 2$ (`x3c_same_iface_impossible_of_two_le`), whereas at $q = 1$ a
closed route of length $2 = q + 1$ also achieves the optimum
(`exists_x3c_q_one_same_iface_optimal`). With the exact threshold $q + 1$, the reduction is sound
for all X3C instances and proves Proposition 1 unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2604_21029

/-! ### Section 1: Concrete Placement Decision Problem and Languages -/

/-- A concrete decision instance of the planar tile placement problem: drug universe size
`numDrugs`, list of 2D lattice coordinates `layout`, unplaced dispensing tile contents `tiles`,
interface count `numInterfaces`, historical orders `orders`, and integer mean-cost threshold
`threshold`. -/
@[ext] structure PlacementDecisionInstance where
  /-- Number of drugs in the ground universe `Fin numDrugs`. -/
  numDrugs : ℕ
  /-- Distinct 2D lattice coordinates forming the planar layout. -/
  layout : List (ℕ × ℕ)
  /-- List of unplaced dispensing tiles, each given by its list of dispensed drug indices. -/
  tiles : List (List ℕ)
  /-- Number of interface tiles to be placed alongside the dispensing tiles. -/
  numInterfaces : ℕ
  /-- List of historical customer orders, each given by its list of required drug indices. -/
  orders : List (List ℕ)
  /-- Integer upper bound on the mean SHPPN mover-step cost across orders. -/
  threshold : ℕ
  deriving DecidableEq

namespace PlacementDecisionInstance

/-- Well-formedness of a `PlacementDecisionInstance`: no duplicate layout coordinates, exact
slot-count match `layout.length = tiles.length + numInterfaces`, at least one interface and one
order, and all drug indices strictly below `numDrugs`. -/
def IsWellFormed (inst : PlacementDecisionInstance) : Prop :=
  inst.layout.Nodup ∧
  inst.layout.length = inst.tiles.length + inst.numInterfaces ∧
  0 < inst.numInterfaces ∧
  0 < inst.orders.length ∧
  (∀ t ∈ inst.tiles, ∀ g ∈ t, g < inst.numDrugs) ∧
  (∀ p ∈ inst.orders, ∀ g ∈ p, g < inst.numDrugs)

/-- Definitional unfolding of `PlacementDecisionInstance.IsWellFormed`. -/
lemma isWellFormed_def (inst : PlacementDecisionInstance) :
    inst.IsWellFormed =
      (inst.layout.Nodup ∧
      inst.layout.length = inst.tiles.length + inst.numInterfaces ∧
      0 < inst.numInterfaces ∧
      0 < inst.orders.length ∧
      (∀ t ∈ inst.tiles, ∀ g ∈ t, g < inst.numDrugs) ∧
      (∀ p ∈ inst.orders, ∀ g ∈ p, g < inst.numDrugs)) := rfl

@[simp] lemma isWellFormed_iff {inst : PlacementDecisionInstance} :
    inst.IsWellFormed ↔
      inst.layout.Nodup ∧
      inst.layout.length = inst.tiles.length + inst.numInterfaces ∧
      0 < inst.numInterfaces ∧
      0 < inst.orders.length ∧
      (∀ t ∈ inst.tiles, ∀ g ∈ t, g < inst.numDrugs) ∧
      (∀ p ∈ inst.orders, ∀ g ∈ p, g < inst.numDrugs) := Iff.rfl

/-- Finite set of 2D lattice coordinates in the layout of `inst`. -/
def layoutFinset (inst : PlacementDecisionInstance) : Finset (ℕ × ℕ) :=
  inst.layout.toFinset

/-- Definitional unfolding of `PlacementDecisionInstance.layoutFinset`. -/
lemma layoutFinset_def (inst : PlacementDecisionInstance) :
    inst.layoutFinset = inst.layout.toFinset := rfl

@[simp] lemma mem_layoutFinset_iff {inst : PlacementDecisionInstance} {p : ℕ × ℕ} :
    p ∈ inst.layoutFinset ↔ p ∈ inst.layout := by
  simp [layoutFinset]

/-- Set of drugs in `Fin inst.numDrugs` dispensed by unplaced tile `j`. -/
def tilePacking (inst : PlacementDecisionInstance) (j : Fin inst.tiles.length) :
    Finset (Fin inst.numDrugs) :=
  Finset.univ.filter fun g : Fin inst.numDrugs ↦ g.1 ∈ inst.tiles[j.1]

/-- Definitional unfolding of `PlacementDecisionInstance.tilePacking`. -/
lemma tilePacking_def (inst : PlacementDecisionInstance) (j : Fin inst.tiles.length) :
    inst.tilePacking j =
      Finset.univ.filter fun g : Fin inst.numDrugs ↦ g.1 ∈ inst.tiles[j.1] := rfl

@[simp] lemma mem_tilePacking_iff {inst : PlacementDecisionInstance} {j : Fin inst.tiles.length}
    {g : Fin inst.numDrugs} : g ∈ inst.tilePacking j ↔ g.1 ∈ inst.tiles[j.1] := by
  simp [tilePacking]

/-- Set of drugs in `Fin inst.numDrugs` required by historical order `p`. -/
def orderFinset (inst : PlacementDecisionInstance) (p : Fin inst.orders.length) :
    Finset (Fin inst.numDrugs) :=
  Finset.univ.filter fun g : Fin inst.numDrugs ↦ g.1 ∈ inst.orders[p.1]

/-- Definitional unfolding of `PlacementDecisionInstance.orderFinset`. -/
lemma orderFinset_def (inst : PlacementDecisionInstance) (p : Fin inst.orders.length) :
    inst.orderFinset p =
      Finset.univ.filter fun g : Fin inst.numDrugs ↦ g.1 ∈ inst.orders[p.1] := rfl

@[simp] lemma mem_orderFinset_iff {inst : PlacementDecisionInstance} {p : Fin inst.orders.length}
    {g : Fin inst.numDrugs} : g ∈ inst.orderFinset p ↔ g.1 ∈ inst.orders[p.1] := by
  simp [orderFinset]

/-- Existence of a bijective placement making all historical orders feasible with total SHPPN cost
at most `B * inst.orders.length`. -/
def HasPlacementWithin (inst : PlacementDecisionInstance) (B : ℕ) : Prop :=
  ∃ φ : Placement inst.layoutFinset inst.tiles.length inst.numInterfaces,
    (∀ p : Fin inst.orders.length,
      OrderFeasible inst.tilePacking inst.numInterfaces (inst.orderFinset p)) ∧
    placementTotalCost inst.tilePacking φ inst.orderFinset ≤ B * inst.orders.length

/-- Definitional unfolding of `PlacementDecisionInstance.HasPlacementWithin`. -/
lemma hasPlacementWithin_def (inst : PlacementDecisionInstance) (B : ℕ) :
    inst.HasPlacementWithin B =
      (∃ φ : Placement inst.layoutFinset inst.tiles.length inst.numInterfaces,
        (∀ p : Fin inst.orders.length,
          OrderFeasible inst.tilePacking inst.numInterfaces (inst.orderFinset p)) ∧
        placementTotalCost inst.tilePacking φ inst.orderFinset ≤ B * inst.orders.length) := rfl

@[simp] lemma hasPlacementWithin_iff {inst : PlacementDecisionInstance} {B : ℕ} :
    inst.HasPlacementWithin B ↔
      ∃ φ : Placement inst.layoutFinset inst.tiles.length inst.numInterfaces,
        (∀ p : Fin inst.orders.length,
          OrderFeasible inst.tilePacking inst.numInterfaces (inst.orderFinset p)) ∧
        placementTotalCost inst.tilePacking φ inst.orderFinset ≤ B * inst.orders.length := Iff.rfl

end PlacementDecisionInstance

/-- For a nonempty order list, the integer total-cost threshold `≤ B * inst.orders.length` is
equivalent to the real mean-step objective bound `placementObj ≤ B`. -/
theorem placementTotalCost_le_mul_iff_placementObj_le
    (inst : PlacementDecisionInstance) (hpos : 0 < inst.orders.length)
    (φ : Placement inst.layoutFinset inst.tiles.length inst.numInterfaces) (B : ℕ) :
    placementTotalCost inst.tilePacking φ inst.orderFinset ≤ B * inst.orders.length ↔
      placementObj inst.tilePacking φ inst.orderFinset ≤ (B : ℝ) := by
  have : Nonempty (Fin inst.orders.length) := ⟨⟨0, hpos⟩⟩
  rw [placementObj_le_iff, Fintype.card_fin]
  exact_mod_cast Iff.rfl

/-- Characterization of `HasPlacementWithin` directly in terms of the real mean-step objective
`placementObj` whenever `0 < inst.orders.length`. -/
theorem hasPlacementWithin_iff_exists_placementObj_le
    (inst : PlacementDecisionInstance) (hpos : 0 < inst.orders.length) (B : ℕ) :
    inst.HasPlacementWithin B ↔
      ∃ φ : Placement inst.layoutFinset inst.tiles.length inst.numInterfaces,
        (∀ p : Fin inst.orders.length,
          OrderFeasible inst.tilePacking inst.numInterfaces (inst.orderFinset p)) ∧
        placementObj inst.tilePacking φ inst.orderFinset ≤ (B : ℝ) := by
  simp only [PlacementDecisionInstance.hasPlacementWithin_iff,
    placementTotalCost_le_mul_iff_placementObj_le inst hpos]

/-- Explicit coordinate list `[(1, 1), ..., (1, n)]` for a line layout of length `n`. -/
def lineLayoutList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun i ↦ (1, i + 1)

/-- Definitional unfolding of `lineLayoutList`. -/
lemma lineLayoutList_def (n : ℕ) :
    lineLayoutList n = (List.range n).map fun i ↦ (1, i + 1) := rfl

@[simp] lemma lineLayoutList_length (n : ℕ) : (lineLayoutList n).length = n := by
  simp [lineLayoutList]

/-- Coordinates in `lineLayoutList n` are pairwise distinct. -/
theorem lineLayoutList_nodup (n : ℕ) : (lineLayoutList n).Nodup := by
  rw [lineLayoutList_def]
  exact List.nodup_range.map fun a b h ↦ by
    have h2 := (Prod.mk.inj h).2
    omega

/-- The `Finset` of coordinates in `lineLayoutList n` equals `lineLayout n`. -/
@[simp] theorem lineLayoutList_toFinset (n : ℕ) : (lineLayoutList n).toFinset = lineLayout n := by
  ext p
  simp only [lineLayoutList, List.mem_toFinset, List.mem_map, List.mem_range, mem_lineLayout_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨hp1, hp2, hpn⟩
    exact ⟨p.2 - 1, by omega, Prod.ext hp1.symm (by omega)⟩

/-- General decision language of the planar tile placement problem. -/
def placementDecisionLanguage : Set PlacementDecisionInstance :=
  {inst | inst.IsWellFormed ∧ inst.HasPlacementWithin inst.threshold}

/-- Definitional unfolding of `placementDecisionLanguage`. -/
lemma placementDecisionLanguage_def :
    placementDecisionLanguage =
      {inst : PlacementDecisionInstance |
        inst.IsWellFormed ∧ inst.HasPlacementWithin inst.threshold} := rfl

@[simp] lemma mem_placementDecisionLanguage_iff {inst : PlacementDecisionInstance} :
    inst ∈ placementDecisionLanguage ↔
      inst.IsWellFormed ∧ inst.HasPlacementWithin inst.threshold := Iff.rfl

/-- Decision language of the tile placement problem restricted to line layouts with two
interfaces. -/
def linePlacementDecisionLanguage : Set PlacementDecisionInstance :=
  {inst | inst.IsWellFormed ∧ inst.layout = lineLayoutList inst.layout.length ∧
    inst.numInterfaces = 2 ∧ inst.HasPlacementWithin inst.threshold}

/-- Definitional unfolding of `linePlacementDecisionLanguage`. -/
lemma linePlacementDecisionLanguage_def :
    linePlacementDecisionLanguage =
      {inst : PlacementDecisionInstance |
        inst.IsWellFormed ∧ inst.layout = lineLayoutList inst.layout.length ∧
        inst.numInterfaces = 2 ∧ inst.HasPlacementWithin inst.threshold} := rfl

@[simp] lemma mem_linePlacementDecisionLanguage_iff {inst : PlacementDecisionInstance} :
    inst ∈ linePlacementDecisionLanguage ↔
      inst.IsWellFormed ∧ inst.layout = lineLayoutList inst.layout.length ∧
      inst.numInterfaces = 2 ∧ inst.HasPlacementWithin inst.threshold := Iff.rfl

/-- Inclusion of `linePlacementDecisionLanguage` in `placementDecisionLanguage`. -/
theorem linePlacementDecisionLanguage_subset :
    linePlacementDecisionLanguage ⊆ placementDecisionLanguage :=
  fun _ h ↦ ⟨h.1, h.2.2.2⟩

/-- Concrete well-formed negative instance on a 2-tile line layout with 2 interfaces and no
dispensing tiles (leaving the required drug `0` unservable). -/
def placementNoWitness : PlacementDecisionInstance :=
  ⟨1, [(1, 1), (1, 2)], [], 2, [[0]], 0⟩

/-- `placementNoWitness` is well-formed. -/
theorem placementNoWitness_isWellFormed : placementNoWitness.IsWellFormed := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht; cases ht
  · intro p hp g hg
    simp only [placementNoWitness, List.mem_singleton] at hp ⊢
    subst hp
    simp only [List.mem_singleton] at hg
    omega

/-- `placementNoWitness` lies on a line layout of length 2. -/
theorem placementNoWitness_layout_eq :
    placementNoWitness.layout = lineLayoutList placementNoWitness.layout.length := by
  decide

/-- `placementNoWitness` does not admit a feasible placement at any threshold. -/
theorem placementNoWitness_not_hasPlacementWithin (B : ℕ) :
    ¬ placementNoWitness.HasPlacementWithin B := by
  rintro ⟨_, hfeas, _⟩
  have h0 := (orderFeasible_iff.mp (hfeas ⟨0, by decide⟩)).2 ⟨0, Nat.zero_lt_one⟩ (by
    rw [PlacementDecisionInstance.mem_orderFinset_iff]
    simp [placementNoWitness])
  rcases h0 with ⟨j, _⟩
  exact Fin.elim0 j

/-- `placementNoWitness` is not in `placementDecisionLanguage`. -/
theorem placementNoWitness_not_mem : placementNoWitness ∉ placementDecisionLanguage :=
  fun h ↦ placementNoWitness_not_hasPlacementWithin 0 h.2

/-- `placementNoWitness` is not in `linePlacementDecisionLanguage`. -/
theorem placementNoWitness_not_mem_line : placementNoWitness ∉ linePlacementDecisionLanguage :=
  fun h ↦ placementNoWitness_not_mem (linePlacementDecisionLanguage_subset h)

/-! ### Section 2: Prefix-Free Unary Bit-String Encoding -/

/-- Prefix-free unary bit-string encoding of a list of natural numbers (length followed by
entries). -/
def encodeUnaryNatList (xs : List ℕ) : List Bool :=
  Computability.encodeUnaryNat xs.length ++ xs.flatMap Computability.encodeUnaryNat

/-- Definitional unfolding of `encodeUnaryNatList`. -/
lemma encodeUnaryNatList_def (xs : List ℕ) :
    encodeUnaryNatList xs =
      Computability.encodeUnaryNat xs.length ++ xs.flatMap Computability.encodeUnaryNat := rfl

/-- Prefix-free unary bit-string encoding of a list of 2D lattice coordinates (length followed by
pairs of unary-encoded coordinates). -/
def encodeCoordList (cs : List (ℕ × ℕ)) : List Bool :=
  Computability.encodeUnaryNat cs.length ++ cs.flatMap fun p ↦
    Computability.encodeUnaryNat p.1 ++ Computability.encodeUnaryNat p.2

/-- Definitional unfolding of `encodeCoordList`. -/
lemma encodeCoordList_def (cs : List (ℕ × ℕ)) :
    encodeCoordList cs =
      Computability.encodeUnaryNat cs.length ++ cs.flatMap fun p ↦
        Computability.encodeUnaryNat p.1 ++ Computability.encodeUnaryNat p.2 := rfl

/-- Prefix-free unary bit-string encoding of a list of lists of natural numbers (outer length
followed by length-prefixed inner lists). -/
def encodeUnaryNatListList (xss : List (List ℕ)) : List Bool :=
  Computability.encodeUnaryNat xss.length ++ xss.flatMap encodeUnaryNatList

/-- Definitional unfolding of `encodeUnaryNatListList`. -/
lemma encodeUnaryNatListList_def (xss : List (List ℕ)) :
    encodeUnaryNatListList xss =
      Computability.encodeUnaryNat xss.length ++ xss.flatMap encodeUnaryNatList := rfl

/-- Canonical prefix-free unary bit-string encoding of a `PlacementDecisionInstance`. -/
def encodePlacementDecision (inst : PlacementDecisionInstance) : List Bool :=
  Computability.encodeUnaryNat inst.numDrugs ++
  encodeCoordList inst.layout ++
  encodeUnaryNatListList inst.tiles ++
  Computability.encodeUnaryNat inst.numInterfaces ++
  encodeUnaryNatListList inst.orders ++
  Computability.encodeUnaryNat inst.threshold

/-- Definitional unfolding of `encodePlacementDecision`. -/
lemma encodePlacementDecision_def (inst : PlacementDecisionInstance) :
    encodePlacementDecision inst =
      Computability.encodeUnaryNat inst.numDrugs ++
      encodeCoordList inst.layout ++
      encodeUnaryNatListList inst.tiles ++
      Computability.encodeUnaryNat inst.numInterfaces ++
      encodeUnaryNatListList inst.orders ++
      Computability.encodeUnaryNat inst.threshold := rfl

private lemma encodeUnaryNat_append_inj {a b : ℕ} {r₁ r₂ : List Bool}
    (h : Computability.encodeUnaryNat a ++ r₁ = Computability.encodeUnaryNat b ++ r₂) :
    a = b ∧ r₁ = r₂ := by
  have hd := congrArg Computability.decodeUnaryNat h
  rw [Computability.decodeUnaryNat_encodeUnaryNat_append,
    Computability.decodeUnaryNat_encodeUnaryNat_append] at hd
  exact Prod.mk.inj (Option.some.inj hd)

private lemma flatMap_encodeUnaryNat_append_inj :
    ∀ {xs ys : List ℕ} {r₁ r₂ : List Bool},
      xs.length = ys.length →
      xs.flatMap Computability.encodeUnaryNat ++ r₁ =
        ys.flatMap Computability.encodeUnaryNat ++ r₂ →
      xs = ys ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, r₁, r₂, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases encodeUnaryNat_append_inj h with ⟨rfl, htail⟩
    have hlen' : xs.length = ys.length := by simpa using hlen
    rcases flatMap_encodeUnaryNat_append_inj hlen' htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma encodeUnaryNatList_append_inj {xs ys : List ℕ} {r₁ r₂ : List Bool}
    (h : encodeUnaryNatList xs ++ r₁ = encodeUnaryNatList ys ++ r₂) :
    xs = ys ∧ r₁ = r₂ := by
  simp only [encodeUnaryNatList_def, List.append_assoc] at h
  rcases encodeUnaryNat_append_inj h with ⟨hlen, htail⟩
  exact flatMap_encodeUnaryNat_append_inj hlen htail

private lemma flatMap_encodeCoord_append_inj :
    ∀ {cs₁ cs₂ : List (ℕ × ℕ)} {r₁ r₂ : List Bool},
      cs₁.length = cs₂.length →
      (cs₁.flatMap fun p ↦
          Computability.encodeUnaryNat p.1 ++ Computability.encodeUnaryNat p.2) ++ r₁ =
        (cs₂.flatMap fun p ↦
          Computability.encodeUnaryNat p.1 ++ Computability.encodeUnaryNat p.2) ++ r₂ →
      cs₁ = cs₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | ⟨a₁, b₁⟩ :: cs₁, ⟨a₂, b₂⟩ :: cs₂, r₁, r₂, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases encodeUnaryNat_append_inj h with ⟨rfl, h1⟩
    rcases encodeUnaryNat_append_inj h1 with ⟨rfl, h2⟩
    have hlen' : cs₁.length = cs₂.length := by simpa using hlen
    rcases flatMap_encodeCoord_append_inj hlen' h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma encodeCoordList_append_inj {cs₁ cs₂ : List (ℕ × ℕ)} {r₁ r₂ : List Bool}
    (h : encodeCoordList cs₁ ++ r₁ = encodeCoordList cs₂ ++ r₂) :
    cs₁ = cs₂ ∧ r₁ = r₂ := by
  simp only [encodeCoordList_def, List.append_assoc] at h
  rcases encodeUnaryNat_append_inj h with ⟨hlen, htail⟩
  exact flatMap_encodeCoord_append_inj hlen htail

private lemma flatMap_encodeUnaryNatList_append_inj :
    ∀ {xss₁ xss₂ : List (List ℕ)} {r₁ r₂ : List Bool},
      xss₁.length = xss₂.length →
      xss₁.flatMap encodeUnaryNatList ++ r₁ = xss₂.flatMap encodeUnaryNatList ++ r₂ →
      xss₁ = xss₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | xs₁ :: xss₁, xs₂ :: xss₂, r₁, r₂, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases encodeUnaryNatList_append_inj h with ⟨rfl, htail⟩
    have hlen' : xss₁.length = xss₂.length := by simpa using hlen
    rcases flatMap_encodeUnaryNatList_append_inj hlen' htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma encodeUnaryNatListList_append_inj {xss₁ xss₂ : List (List ℕ)} {r₁ r₂ : List Bool}
    (h : encodeUnaryNatListList xss₁ ++ r₁ = encodeUnaryNatListList xss₂ ++ r₂) :
    xss₁ = xss₂ ∧ r₁ = r₂ := by
  simp only [encodeUnaryNatListList_def, List.append_assoc] at h
  rcases encodeUnaryNat_append_inj h with ⟨hlen, htail⟩
  exact flatMap_encodeUnaryNatList_append_inj hlen htail

/-- `encodePlacementDecision` is injective on `PlacementDecisionInstance`. -/
theorem encodePlacementDecision_injective : Function.Injective encodePlacementDecision := by
  intro ⟨n₁, l₁, t₁, m₁, o₁, b₁⟩ ⟨n₂, l₂, t₂, m₂, o₂, b₂⟩ heq
  simp only [encodePlacementDecision_def, List.append_assoc] at heq
  rcases encodeUnaryNat_append_inj heq with ⟨rfl, heq1⟩
  rcases encodeCoordList_append_inj heq1 with ⟨rfl, heq2⟩
  rcases encodeUnaryNatListList_append_inj heq2 with ⟨rfl, heq3⟩
  rcases encodeUnaryNat_append_inj heq3 with ⟨rfl, heq4⟩
  rcases encodeUnaryNatListList_append_inj heq4 with ⟨rfl, heq5⟩
  have heq' : Computability.encodeUnaryNat b₁ ++ [] = Computability.encodeUnaryNat b₂ ++ [] := by
    simpa using heq5
  rcases encodeUnaryNat_append_inj heq' with ⟨rfl, _⟩
  rfl

/-! ### Section 3: X3C-to-Placement Reduction and Carrier Bridge -/

/-- Packing of unplaced dispensing tiles derived from an X3C instance `I`: tile `j` dispenses the
three drugs corresponding to triple `I.triples[j]`. -/
def x3cPacking (I : Computability.ExactThreeCoverInstance) (j : Fin I.triples.length) :
    Finset (Fin I.numElts) :=
  (I.triples[j.1]).toFinset I.numElts

/-- Definitional unfolding of `x3cPacking`. -/
lemma x3cPacking_def (I : Computability.ExactThreeCoverInstance) (j : Fin I.triples.length) :
    x3cPacking I j = (I.triples[j.1]).toFinset I.numElts := rfl

@[simp] lemma mem_x3cPacking_iff {I : Computability.ExactThreeCoverInstance}
    {j : Fin I.triples.length} {g : Fin I.numElts} :
    g ∈ x3cPacking I j ↔
      g.1 = (I.triples[j.1]).a₁ ∨ g.1 = (I.triples[j.1]).a₂ ∨ g.1 = (I.triples[j.1]).a₃ := by
  rw [x3cPacking_def, Computability.ExactThreeCoverTriple.mem_toFinset_iff]

/-- Every dispensing tile in a well-formed X3C packing contains exactly 3 drugs. -/
theorem card_x3cPacking {I : Computability.ExactThreeCoverInstance} (hI : I.IsWellFormed)
    (j : Fin I.triples.length) : (x3cPacking I j).card = 3 :=
  Computability.ExactThreeCoverTriple.card_toFinset_of_wellFormed
    (hI.2 (I.triples[j.1]) (List.getElem_mem j.2))

/-- Raw line-layout placement instance constructed from an X3C instance `I` and threshold `B`. -/
def x3cPlacementInstance (I : Computability.ExactThreeCoverInstance) (B : ℕ) :
    PlacementDecisionInstance where
  numDrugs := I.numElts
  layout := lineLayoutList (I.triples.length + 2)
  tiles := I.triples.map fun t ↦ [t.a₁, t.a₂, t.a₃]
  numInterfaces := 2
  orders := [List.range I.numElts]
  threshold := B

/-- Definitional unfolding of `x3cPlacementInstance`. -/
lemma x3cPlacementInstance_def (I : Computability.ExactThreeCoverInstance) (B : ℕ) :
    x3cPlacementInstance I B =
      ⟨I.numElts, lineLayoutList (I.triples.length + 2),
        I.triples.map fun t ↦ [t.a₁, t.a₂, t.a₃], 2, [List.range I.numElts], B⟩ := rfl

/-- Guarded X3C-to-Placement translation with configurable threshold `B`, returning
`placementNoWitness` for ill-formed X3C inputs. -/
def exactThreeCoverToPlacementWithThreshold (I : Computability.ExactThreeCoverInstance)
    (B : ℕ) : PlacementDecisionInstance :=
  if I.IsWellFormed then x3cPlacementInstance I B else placementNoWitness

/-- Definitional unfolding of `exactThreeCoverToPlacementWithThreshold`. -/
lemma exactThreeCoverToPlacementWithThreshold_def (I : Computability.ExactThreeCoverInstance)
    (B : ℕ) :
    exactThreeCoverToPlacementWithThreshold I B =
      if I.IsWellFormed then x3cPlacementInstance I B else placementNoWitness := rfl

/-- Evaluation of `exactThreeCoverToPlacementWithThreshold` on well-formed X3C instances. -/
lemma exactThreeCoverToPlacementWithThreshold_of_isWellFormed
    {I : Computability.ExactThreeCoverInstance} (hI : I.IsWellFormed) (B : ℕ) :
    exactThreeCoverToPlacementWithThreshold I B = x3cPlacementInstance I B := by
  rw [exactThreeCoverToPlacementWithThreshold_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hI).elim

/-- Evaluation of `exactThreeCoverToPlacementWithThreshold` on ill-formed X3C instances. -/
lemma exactThreeCoverToPlacementWithThreshold_of_not_isWellFormed
    {I : Computability.ExactThreeCoverInstance} (hI : ¬ I.IsWellFormed) (B : ℕ) :
    exactThreeCoverToPlacementWithThreshold I B = placementNoWitness := by
  rw [exactThreeCoverToPlacementWithThreshold_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hI h).elim

/-- Polynomial-time many-one reduction from X3C to `PlacementDecisionInstance` using the exact
line-layout mover-step threshold `I.numElts / 3 + 1`. -/
def exactThreeCoverToPlacement (I : Computability.ExactThreeCoverInstance) :
    PlacementDecisionInstance :=
  exactThreeCoverToPlacementWithThreshold I (I.numElts / 3 + 1)

/-- Definitional unfolding of `exactThreeCoverToPlacement`. -/
lemma exactThreeCoverToPlacement_def (I : Computability.ExactThreeCoverInstance) :
    exactThreeCoverToPlacement I =
      exactThreeCoverToPlacementWithThreshold I (I.numElts / 3 + 1) := rfl

/-- Literal threshold-`q` translation setting `threshold := I.numElts / 3` (used to exhibit the
sharp threshold discrepancy on positive X3C instances). -/
def exactThreeCoverToPlacementLiteralQ (I : Computability.ExactThreeCoverInstance) :
    PlacementDecisionInstance :=
  exactThreeCoverToPlacementWithThreshold I (I.numElts / 3)

/-- Definitional unfolding of `exactThreeCoverToPlacementLiteralQ`. -/
lemma exactThreeCoverToPlacementLiteralQ_def (I : Computability.ExactThreeCoverInstance) :
    exactThreeCoverToPlacementLiteralQ I =
      exactThreeCoverToPlacementWithThreshold I (I.numElts / 3) := rfl

/-- `x3cPlacementInstance I B` is well-formed whenever `I` is well-formed. -/
theorem x3cPlacementInstance_isWellFormed {I : Computability.ExactThreeCoverInstance}
    (hI : I.IsWellFormed) (B : ℕ) : (x3cPlacementInstance I B).IsWellFormed := by
  refine ⟨lineLayoutList_nodup _, ?_, Nat.zero_lt_two, Nat.zero_lt_one, ?_, ?_⟩
  · simp [x3cPlacementInstance]
  · intro t ht g hg
    simp only [x3cPlacementInstance, List.mem_map] at ht
    rcases ht with ⟨tr, htr, rfl⟩
    have hwf := hI.2 tr htr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hwf.a₁_lt
    · exact hwf.a₂_lt
    · exact hwf.a₃_lt
  · intro p hp g hg
    simp only [x3cPlacementInstance, List.mem_singleton] at hp
    subst hp
    exact List.mem_range.mp hg

/-- Every output of `exactThreeCoverToPlacementWithThreshold` has a line layout with
two interfaces. -/
theorem exactThreeCoverToPlacementWithThreshold_line_props
    (I : Computability.ExactThreeCoverInstance) (B : ℕ) :
    (exactThreeCoverToPlacementWithThreshold I B).layout =
        lineLayoutList (exactThreeCoverToPlacementWithThreshold I B).layout.length ∧
      (exactThreeCoverToPlacementWithThreshold I B).numInterfaces = 2 := by
  by_cases hI : I.IsWellFormed
  · rw [exactThreeCoverToPlacementWithThreshold_of_isWellFormed hI]
    simp [x3cPlacementInstance]
  · rw [exactThreeCoverToPlacementWithThreshold_of_not_isWellFormed hI]
    exact ⟨placementNoWitness_layout_eq, rfl⟩

private lemma exists_placement_shppnCost_congr {G : Type*} {H₁ H₂ : Finset (ℕ × ℕ)}
    {k₁ k₂ m B : ℕ} (hH : H₁ = H₂) (hk : k₁ = k₂)
    {D₁ : Fin k₁ → Finset G} {D₂ : Fin k₂ → Finset G}
    (hD : ∀ j : Fin k₁, D₁ j = D₂ (j.cast hk)) {S₁ S₂ : Finset G} (hS : S₁ = S₂) :
    (∃ φ : Placement H₁ k₁ m, OrderFeasible D₁ m S₁ ∧ shppnCost D₁ φ S₁ ≤ B) ↔
    (∃ φ : Placement H₂ k₂ m, OrderFeasible D₂ m S₂ ∧ shppnCost D₂ φ S₂ ≤ B) := by
  subst hH; subst hk; subst hS
  have hDeq : D₁ = D₂ := funext fun j ↦ hD j
  subst hDeq
  rfl

/-- Bridge characterizing `HasPlacementWithin` on `x3cPlacementInstance I B` directly in terms of
`Placement (lineLayout (I.triples.length + 2)) I.triples.length 2` and `x3cPacking I`. -/
theorem hasPlacementWithin_x3cPlacementInstance_iff
    (I : Computability.ExactThreeCoverInstance) (B : ℕ) :
    (x3cPlacementInstance I B).HasPlacementWithin B ↔
      ∃ φ : Placement (lineLayout (I.triples.length + 2)) I.triples.length 2,
        OrderFeasible (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts)) ∧
        shppnCost (x3cPacking I) φ (Finset.univ : Finset (Fin I.numElts)) ≤ B := by
  let inst := x3cPlacementInstance I B
  have hord : inst.orderFinset ⟨0, Nat.zero_lt_one⟩ = (Finset.univ : Finset (Fin I.numElts)) := by
    ext g
    rw [PlacementDecisionInstance.mem_orderFinset_iff]
    have hg : g.1 < I.numElts := g.2
    simp only [inst, x3cPlacementInstance, List.getElem_cons_zero, List.mem_range, hg, true_iff]
    exact Finset.mem_univ (⟨g.1, g.2⟩ : Fin I.numElts)
  have hStep1 : inst.HasPlacementWithin B ↔
      ∃ φ : Placement inst.layoutFinset inst.tiles.length 2,
        OrderFeasible inst.tilePacking 2 (inst.orderFinset ⟨0, Nat.zero_lt_one⟩) ∧
        shppnCost inst.tilePacking φ (inst.orderFinset ⟨0, Nat.zero_lt_one⟩) ≤ B := by
    rw [PlacementDecisionInstance.hasPlacementWithin_iff]
    refine exists_congr fun φ ↦ ?_
    have hcost : placementTotalCost inst.tilePacking φ inst.orderFinset =
        shppnCost inst.tilePacking φ (inst.orderFinset ⟨0, Nat.zero_lt_one⟩) := by
      rw [placementTotalCost_def]
      exact Fin.sum_univ_one _
    have hfeas : (∀ p : Fin inst.orders.length,
        OrderFeasible inst.tilePacking inst.numInterfaces (inst.orderFinset p)) ↔
        OrderFeasible inst.tilePacking 2 (inst.orderFinset ⟨0, Nat.zero_lt_one⟩) := by
      constructor
      · intro h; exact h ⟨0, Nat.zero_lt_one⟩
      · intro h p
        have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.2)
        rw [hp]; exact h
    rw [hcost, hfeas]
    simp [inst, x3cPlacementInstance]
  rw [hStep1]
  have hH : inst.layoutFinset = lineLayout (I.triples.length + 2) := by
    rw [PlacementDecisionInstance.layoutFinset_def]
    exact lineLayoutList_toFinset (I.triples.length + 2)
  have hk : inst.tiles.length = I.triples.length := List.length_map _
  refine exists_placement_shppnCost_congr hH hk (fun j ↦ ?_) hord
  ext g
  rw [PlacementDecisionInstance.mem_tilePacking_iff]
  change g.1 ∈ inst.tiles[j.1] ↔ (⟨g.1, g.2⟩ : Fin I.numElts) ∈ x3cPacking I (Fin.cast hk j)
  rw [mem_x3cPacking_iff]
  simp only [inst, x3cPlacementInstance, List.getElem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  rfl

/-! ### Section 4: Sharp Line-Layout Lower Bound and Erratum Counterexamples -/

private lemma exists_manhattanDist_ge_card_sub_one_of_same_row {X : Finset (ℕ × ℕ)}
    (hrow : ∀ p ∈ X, p.1 = 1) (hne : X.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ X, X.card - 1 ≤ manhattanDist x y := by
  let Y : Finset ℕ := X.image Prod.snd
  have hinj : Set.InjOn Prod.snd (X : Set (ℕ × ℕ)) := by
    intro p hp q hq h2
    exact Prod.ext ((hrow p hp).trans (hrow q hq).symm) h2
  have hcardY : Y.card = X.card := Finset.card_image_of_injOn hinj
  have hYne : Y.Nonempty := hne.image Prod.snd
  let lo := Y.min' hYne
  let hi := Y.max' hYne
  have hlo_mem : lo ∈ Y := Finset.min'_mem Y hYne
  have hhi_mem : hi ∈ Y := Finset.max'_mem Y hYne
  have hlo_le_hi : lo ≤ hi := Finset.le_max' Y lo hlo_mem
  have hsub : Y ⊆ Finset.Icc lo hi := fun z hz ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le Y z hz, Finset.le_max' Y z hz⟩
  have hle_icc : X.card ≤ hi + 1 - lo := by
    rw [← hcardY]
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
  rcases Finset.mem_image.mp hlo_mem with ⟨x, hx, hx2⟩
  rcases Finset.mem_image.mp hhi_mem with ⟨y, hy, hy2⟩
  refine ⟨x, hx, y, hy, ?_⟩
  have hdist : manhattanDist x y = hi - lo := by
    rw [manhattanDist_def, hrow x hx, hrow y hy, hx2, hy2]
    simp only [Nat.dist]
    omega
  omega

/-- On a line layout, any closed `SHPPNRoute` (starting and ending at the same interface) has
Manhattan length at least twice the number of distinct dispensing tiles it visits. -/
theorem line_shppnRoute_closed_length_ge {G : Type*} {N k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (φ : Placement (lineLayout N) k m) (r : SHPPNRoute D m S)
    (hclosed : r.startIface = r.endIface) :
    2 * r.tiles.toFinset.card ≤ r.length φ := by
  let a := ifaceCoord φ r.startIface
  let T := r.tiles.toFinset
  let X : Finset (ℕ × ℕ) := insert a (T.image (dispCoord φ))
  have ha_not : a ∉ T.image (dispCoord φ) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
    exact dispCoord_ne_ifaceCoord φ j r.startIface hj
  have hcardX : X.card = r.tiles.toFinset.card + 1 := by
    rw [Finset.card_insert_of_notMem ha_not,
      Finset.card_image_of_injective _ (dispCoord_injective φ)]
  have hrow : ∀ p ∈ X, p.1 = 1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact (mem_lineLayout_iff.mp (ifaceCoord_mem φ r.startIface)).1
    · rcases Finset.mem_image.mp hp' with ⟨j, _, rfl⟩
      exact (mem_lineLayout_iff.mp (dispCoord_mem φ j)).1
  rcases exists_manhattanDist_ge_card_sub_one_of_same_row hrow (Finset.insert_nonempty _ _) with
    ⟨x, hx, y, hy, hdist⟩
  have hmem_mid : ∀ z ∈ X, z ∈ a :: r.tiles.map (dispCoord φ) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
      exact List.mem_cons_of_mem a (List.mem_map.mpr ⟨j, List.mem_toFinset.mp hj, rfl⟩)
  have hlen : r.length φ = coordPathLength (a :: (r.tiles.map (dispCoord φ) ++ [a])) := by
    rw [SHPPNRoute.length_def, SHPPNRoute.coords_def, ← hclosed]
  rw [hlen]
  have h2 := two_mul_manhattanDist_le_closed_coordPathLength a (r.tiles.map (dispCoord φ))
    (hmem_mid x hx) (hmem_mid y hy)
  omega

/-- On a line layout, any open `SHPPNRoute` (starting and ending at distinct interfaces) has
Manhattan length at least `r.tiles.toFinset.card + 1`. -/
theorem line_shppnRoute_open_length_ge {G : Type*} {N k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (φ : Placement (lineLayout N) k m) (r : SHPPNRoute D m S)
    (hopen : r.startIface ≠ r.endIface) :
    r.tiles.toFinset.card + 1 ≤ r.length φ := by
  let a := ifaceCoord φ r.startIface
  let b := ifaceCoord φ r.endIface
  let T := r.tiles.toFinset
  let X : Finset (ℕ × ℕ) := insert a (insert b (T.image (dispCoord φ)))
  have hb_not : b ∉ T.image (dispCoord φ) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
    exact dispCoord_ne_ifaceCoord φ j r.endIface hj
  have ha_not : a ∉ insert b (T.image (dispCoord φ)) := by
    intro h
    rcases Finset.mem_insert.mp h with hab | h'
    · exact hopen (ifaceCoord_injective φ hab)
    · rcases Finset.mem_image.mp h' with ⟨j, _, hj⟩
      exact dispCoord_ne_ifaceCoord φ j r.startIface hj
  have hcardX : X.card = r.tiles.toFinset.card + 2 := by
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_image_of_injective _ (dispCoord_injective φ)]
  have hrow : ∀ p ∈ X, p.1 = 1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact (mem_lineLayout_iff.mp (ifaceCoord_mem φ r.startIface)).1
    · rcases Finset.mem_insert.mp hp' with rfl | hp''
      · exact (mem_lineLayout_iff.mp (ifaceCoord_mem φ r.endIface)).1
      · rcases Finset.mem_image.mp hp'' with ⟨j, _, rfl⟩
        exact (mem_lineLayout_iff.mp (dispCoord_mem φ j)).1
  rcases exists_manhattanDist_ge_card_sub_one_of_same_row hrow (Finset.insert_nonempty _ _) with
    ⟨x, hx, y, hy, hdist⟩
  have hmem_coords : ∀ z ∈ X, z ∈ r.coords φ := by
    intro z hz
    rw [SHPPNRoute.coords_def]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · exact List.mem_cons_of_mem a (List.mem_append_right _ List.mem_cons_self)
      · rcases Finset.mem_image.mp hz'' with ⟨j, hj, rfl⟩
        exact List.mem_cons_of_mem a
          (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_toFinset.mp hj, rfl⟩))
  have hle := manhattanDist_mem_mem_le_coordPathLength (hmem_coords x hx) (hmem_coords y hy)
  rw [SHPPNRoute.length_def]
  omega

/-- Any route covering all `3 * q` drugs of a well-formed X3C instance must visit at least `q`
distinct dispensing tiles. -/
theorem x3c_route_tiles_card_ge {I : Computability.ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {q : ℕ} (hq : I.numElts = 3 * q)
    (r : SHPPNRoute (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts))) :
    q ≤ r.tiles.toFinset.card := by
  let T := r.tiles.toFinset
  have hsub : (Finset.univ : Finset (Fin I.numElts)) ⊆ T.biUnion (x3cPacking I) := by
    intro g hg
    rcases r.covers g hg with ⟨j, hj, hgj⟩
    exact Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, hgj⟩
  have hcard : I.numElts ≤ ∑ j ∈ T, (x3cPacking I j).card := by
    calc I.numElts = (Finset.univ : Finset (Fin I.numElts)).card := by simp
      _ ≤ (T.biUnion (x3cPacking I)).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ T, (x3cPacking I j).card := Finset.card_biUnion_le
  have hsum : ∑ j ∈ T, (x3cPacking I j).card = r.tiles.toFinset.card * 3 := by
    rw [Finset.sum_congr rfl fun j _ ↦ card_x3cPacking hI j, Finset.sum_const, smul_eq_mul]
  omega

/-- Sharp lower bound on any line-layout route for a well-formed X3C instance with `3 * q` drugs
(`1 ≤ q`): every covering route has length at least `q + 1`, and every closed covering route
(starting and ending at the same interface) has length at least `2 * q`. -/
theorem x3c_line_route_length_ge {I : Computability.ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {q : ℕ} (hq : I.numElts = 3 * q) (hq1 : 1 ≤ q)
    (φ : Placement (lineLayout (I.triples.length + 2)) I.triples.length 2)
    (r : SHPPNRoute (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts))) :
    q + 1 ≤ r.length φ ∧ (r.startIface = r.endIface → 2 * q ≤ r.length φ) := by
  have hT := x3c_route_tiles_card_ge hI hq r
  by_cases hse : r.startIface = r.endIface
  · have hcl := line_shppnRoute_closed_length_ge φ r hse
    exact ⟨by omega, fun _ ↦ by omega⟩
  · have hop := line_shppnRoute_open_length_ge φ r hse
    exact ⟨by omega, fun h ↦ absurd h hse⟩

/-- For `2 ≤ q`, no covering route of length at most `q + 1` on a line layout can start and finish
at the same interface. -/
theorem x3c_same_iface_impossible_of_two_le {I : Computability.ExactThreeCoverInstance}
    (hI : I.IsWellFormed) {q : ℕ} (hq : I.numElts = 3 * q) (hq2 : 2 ≤ q)
    (φ : Placement (lineLayout (I.triples.length + 2)) I.triples.length 2)
    (r : SHPPNRoute (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts)))
    (hlen : r.length φ ≤ q + 1) : r.startIface ≠ r.endIface := by
  intro hse
  have h2q := (x3c_line_route_length_ge hI hq (by omega) φ r).2 hse
  omega

/-- At `q = 1`, there exists a placement on `lineLayout 3` and an optimal covering route of length
`q + 1 = 2` that starts and finishes at the same interface. -/
theorem exists_x3c_q_one_same_iface_optimal :
    ∃ (φ : Placement (lineLayout (Computability.yesWitnessExactThreeCover.triples.length + 2))
        Computability.yesWitnessExactThreeCover.triples.length 2)
      (r : SHPPNRoute (x3cPacking Computability.yesWitnessExactThreeCover) 2
        (Finset.univ : Finset (Fin Computability.yesWitnessExactThreeCover.numElts))),
      r.startIface = r.endIface ∧ r.length φ = 2 ∧
      shppnCost (x3cPacking Computability.yesWitnessExactThreeCover) φ
        (Finset.univ : Finset (Fin Computability.yesWitnessExactThreeCover.numElts)) = 2 := by
  let I := Computability.yesWitnessExactThreeCover
  have hIeq : I = ⟨3, [⟨0, 1, 2⟩]⟩ := rfl
  have hIlen : I.triples.length = 1 := rfl
  have hInum : I.numElts = 3 := rfl
  let f : Fin I.triples.length ⊕ Fin 2 → {p : ℕ × ℕ // p ∈ lineLayout (I.triples.length + 2)}
    | .inr ⟨0, _⟩ => ⟨(1, 1), by simp [hIlen]⟩
    | .inl ⟨0, _⟩ => ⟨(1, 2), by simp [hIlen]⟩
    | .inr ⟨1, _⟩ => ⟨(1, 3), by simp [hIlen]⟩
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp [hIlen]⟩
    intro x y hxy
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
    · have : x = 0 := by omega
      have : y = 0 := by omega
      subst_vars; rfl
    · have : x = 0 := by omega
      subst this
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp [f] at hxy
    · have : y = 0 := by omega
      subst this
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp [f] at hxy
    · rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
        rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp [f] at hxy ⊢
  let φ : Placement (lineLayout (I.triples.length + 2)) I.triples.length 2 :=
    Equiv.ofBijective f hbij
  let r : SHPPNRoute (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts)) :=
    { startIface := ⟨0, by decide⟩
      endIface := ⟨0, by decide⟩
      tiles := [⟨0, by decide⟩]
      covers := fun g _ ↦ ⟨⟨0, by decide⟩, List.mem_cons_self, by
        rw [mem_x3cPacking_iff]
        have hg : g.1 < 3 := hInum ▸ g.2
        have ht0 : (I.triples[0]'(by omega)) = ⟨0, 1, 2⟩ := rfl
        rw [ht0]
        dsimp only
        omega⟩ }
  have hrlen : r.length φ = 2 := by
    rw [SHPPNRoute.length_def, SHPPNRoute.coords_def]
    have hif : ifaceCoord φ ⟨0, by decide⟩ = (1, 1) := rfl
    have hdp : dispCoord φ ⟨0, by decide⟩ = (1, 2) := rfl
    dsimp only [r]
    rw [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hif, hdp]
    simp [manhattanDist_same_row, Nat.dist]
  have hI : I.IsWellFormed := Computability.yesWitnessExactThreeCover_isCanonical.1
  have hfeas : OrderFeasible (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts)) :=
    (orderFeasible_iff_nonempty_shppnRoute _ _).mpr ⟨r⟩
  have hcost : shppnCost (x3cPacking I) φ (Finset.univ : Finset (Fin I.numElts)) = 2 := by
    apply le_antisymm
    · exact (shppnCost_le r).trans hrlen.le
    · exact (le_shppnCost_iff hfeas).mpr fun r' ↦
        (x3c_line_route_length_ge hI (q := 1) rfl le_rfl φ r').1
  exact ⟨φ, r, rfl, hrlen, hcost⟩

/-- Every well-formed X3C instance with a nonempty ground universe fails the literal threshold-`q`
placement decision predicate, because every covering line-layout route requires at least `q + 1`
mover steps. -/
theorem x3c_literal_threshold_q_not_mem {I : Computability.ExactThreeCoverInstance}
    (hI : I.IsWellFormed) (hpos : 0 < I.numElts) :
    exactThreeCoverToPlacementLiteralQ I ∉ placementDecisionLanguage := by
  intro hmem
  rw [mem_placementDecisionLanguage_iff, exactThreeCoverToPlacementLiteralQ_def,
    exactThreeCoverToPlacementWithThreshold_of_isWellFormed hI] at hmem
  rcases (hasPlacementWithin_x3cPlacementInstance_iff I (I.numElts / 3)).mp hmem.2 with
    ⟨φ, hfeas, hcost⟩
  rcases (shppnCost_le_iff hfeas).mp hcost with ⟨r, hr⟩
  have hq : I.numElts = 3 * (I.numElts / 3) := (Nat.mul_div_cancel' hI.1).symm
  have hq1 : 1 ≤ I.numElts / 3 := by omega
  have hlb := (x3c_line_route_length_ge hI hq hq1 φ r).1
  omega

/-- Concrete counterexample showing that the literal threshold `q = I.numElts / 3` breaks the X3C
reduction: `yesWitnessExactThreeCover` is a positive X3C instance (`q = 1`), yet its threshold-`q`
placement translation is a negative placement instance. -/
theorem x3c_literal_threshold_q_counterexample :
    Computability.yesWitnessExactThreeCover ∈ Computability.exactThreeCoverLanguage ∧
    exactThreeCoverToPlacementLiteralQ Computability.yesWitnessExactThreeCover ∉
      placementDecisionLanguage :=
  ⟨Computability.canonicalExactThreeCoverLanguage_subset
      Computability.yesWitnessExactThreeCover_mem,
    x3c_literal_threshold_q_not_mem Computability.yesWitnessExactThreeCover_isCanonical.1
      (by decide)⟩

/-! ### Section 5: Reduction Correctness and Non-Vacuity -/

private lemma coordPathLength_line_range (n a : ℕ) :
    coordPathLength ((List.range (n + 1)).map fun i ↦ (1, a + i)) = n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    have hmap : ((List.range (n + 1)).map fun x ↦ (1, a + x.succ)) =
        ((List.range (n + 1)).map fun x ↦ (1, (a + 1) + x)) := by
      refine List.map_congr_left fun x _ ↦ ?_
      congr 1; omega
    rw [hmap]
    cases n with
    | zero =>
      simp [manhattanDist_same_row, Nat.dist]
    | succ m =>
      have hhead : ((List.range (m + 2)).map fun x ↦ (1, (a + 1) + x)) =
          (1, a + 1) :: ((List.range (m + 1)).map fun x ↦ (1, (a + 2) + x)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
        congr 1
        refine List.map_congr_left fun x _ ↦ ?_
        congr 1; omega
      rw [hhead, coordPathLength_cons_cons, ← hhead, ih (a + 1), manhattanDist_same_row]
      have hd : Nat.dist a (a + 1) = 1 := by simp [Nat.dist]
      omega

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {α : Type*} [DecidableEq α]
    (C : Finset (Finset α)) (heq : (C.biUnion id).card = ∑ S ∈ C, S.card) :
    (C : Set (Finset α)).PairwiseDisjoint id := by
  intro S₁ h₁ S₂ h₂ hne
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hS12 : ({S₁, S₂} : Finset (Finset α)) ⊆ C := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> assumption
  have hsum : ∑ S ∈ C, S.card = S₁.card + S₂.card + ∑ S ∈ C \ {S₁, S₂}, S.card := by
    calc ∑ S ∈ C, S.card
        = ∑ S ∈ {S₁, S₂} ∪ C \ {S₁, S₂}, S.card := by rw [Finset.union_sdiff_of_subset hS12]
      _ = ∑ S ∈ {S₁, S₂}, S.card + ∑ S ∈ C \ {S₁, S₂}, S.card :=
          Finset.sum_union Finset.disjoint_sdiff
      _ = S₁.card + S₂.card + ∑ S ∈ C \ {S₁, S₂}, S.card := by rw [Finset.sum_pair hne]
  have hcov : C.biUnion id ⊆ (S₁ ∪ S₂) ∪ (C \ {S₁, S₂}).biUnion id := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨S, hSC, hyS⟩
    by_cases hS : S = S₁ ∨ S = S₂
    · rcases hS with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyS)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyS)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, ?_, hyS⟩)
      exact Finset.mem_sdiff.mpr ⟨hSC, by simp [hS]⟩
  have hcard_le : (C.biUnion id).card ≤ (S₁ ∪ S₂).card + ∑ S ∈ C \ {S₁, S₂}, S.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hinter : 1 ≤ (S₁ ∩ S₂).card :=
    Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hunion := Finset.card_union_add_card_inter S₁ S₂
  omega

/-- Equivalence of `Fin (n)` with `{p // p ∈ lineLayout n}`. -/
private def lineLayoutEquiv (n : ℕ) : Fin n ≃ {p : ℕ × ℕ // p ∈ lineLayout n} where
  toFun i := ⟨(1, i.1 + 1), mem_lineLayout_iff.mpr ⟨rfl, by omega, by omega⟩⟩
  invFun p := ⟨p.1.2 - 1, by
    have hp := mem_lineLayout_iff.mp p.2
    omega⟩
  left_inv i := by ext; simp
  right_inv p := by
    ext
    · exact (mem_lineLayout_iff.mp p.2).1.symm
    · have hp := mem_lineLayout_iff.mp p.2
      dsimp only
      omega

/-- Exact soundness and completeness of the corrected X3C-to-Placement reduction into
`placementDecisionLanguage`. -/
theorem exactThreeCoverToPlacement_mem_iff (I : Computability.ExactThreeCoverInstance) :
    I ∈ Computability.exactThreeCoverLanguage ↔
      exactThreeCoverToPlacement I ∈ placementDecisionLanguage := by
  classical
  rw [Computability.mem_exactThreeCoverLanguage_iff, mem_placementDecisionLanguage_iff,
    exactThreeCoverToPlacement_def]
  by_cases hI : I.IsWellFormed
  · rw [exactThreeCoverToPlacementWithThreshold_of_isWellFormed hI,
      show (x3cPlacementInstance I (I.numElts / 3 + 1)).threshold = I.numElts / 3 + 1 from rfl]
    refine ⟨fun ⟨_, C, hC⟩ ↦ ⟨x3cPlacementInstance_isWellFormed hI _, ?_⟩, fun ⟨_, hP⟩ ↦ ⟨hI, ?_⟩⟩
    · rw [hasPlacementWithin_x3cPlacementInstance_iff]
      set k := I.triples.length
      set q := I.numElts / 3
      have hq3 : I.numElts = 3 * q := (Nat.mul_div_cancel' hI.1).symm
      have hCcard : C.card = q := by
        have h := hI.card_cover_mul_three hC
        omega
      have hpick_ex : ∀ S : {S // S ∈ C}, ∃ j : Fin k, x3cPacking I j = S.1 := by
        intro ⟨S, hSC⟩
        rcases Computability.ExactThreeCoverInstance.mem_collection_iff.mp (hC.1 hSC) with
          ⟨t, ht, rfl⟩
        rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, hidx⟩, rfl⟩
      let pick : {S // S ∈ C} → Fin k := fun S ↦ Classical.choose (hpick_ex S)
      have hpick_spec : ∀ S : {S // S ∈ C}, x3cPacking I (pick S) = S.1 :=
        fun S ↦ Classical.choose_spec (hpick_ex S)
      have hpick_inj : Function.Injective pick := by
        intro s₁ s₂ heq
        exact Subtype.ext (by rw [← hpick_spec s₁, ← hpick_spec s₂, heq])
      let A : Finset (Fin k) := Finset.univ.image pick
      have hAcard : A.card = q := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hCcard]
      have hqk : q ≤ k := by
        calc q = A.card := hAcard.symm
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ A
          _ = k := Fintype.card_fin k
      have hAccard : (Finset.univ \ A).card = k - q := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
          hAcard]
      let eA : {j : Fin k // j ∈ A} ≃ Fin q :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])
      let eAc : {j : Fin k // j ∉ A} ≃ Fin (k - q) :=
        Fintype.equivFinOfCardEq (by
          have hset : Fintype.card {j : Fin k // j ∉ A} = (Finset.univ \ A).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr ?_
            exact Equiv.subtypeEquivRight fun j ↦ by simp
          rw [hset, hAccard])
      let idxOf : Fin k ⊕ Fin 2 → Fin (k + 2)
        | .inr i => if i.1 = 0 then ⟨0, by omega⟩ else ⟨q + 1, by omega⟩
        | .inl j =>
          if hj : j ∈ A then ⟨(eA ⟨j, hj⟩).1 + 1, by omega⟩
          else ⟨q + 2 + (eAc ⟨j, hj⟩).1, by omega⟩
      have hidx_inj : Function.Injective idxOf := by
        intro x y hxy
        have hval := congrArg Fin.val hxy
        cases x with
        | inr ix =>
          cases y with
          | inr iy =>
            dsimp only [idxOf] at hval
            split_ifs at hval <;> dsimp only at hval <;> (congr 1; exact Fin.ext (by omega))
          | inl jy =>
            dsimp only [idxOf] at hval
            split_ifs at hval <;> dsimp only at hval <;> omega
        | inl jx =>
          cases y with
          | inr iy =>
            dsimp only [idxOf] at hval
            split_ifs at hval <;> dsimp only at hval <;> omega
          | inl jy =>
            dsimp only [idxOf] at hval
            split_ifs at hval with hxA hyA hyA <;> dsimp only at hval
            · have he : eA ⟨jx, hxA⟩ = eA ⟨jy, hyA⟩ := Fin.ext (by omega)
              exact congrArg Sum.inl (congrArg Subtype.val (eA.injective he))
            · omega
            · omega
            · have he : eAc ⟨jx, hxA⟩ = eAc ⟨jy, hyA⟩ := Fin.ext (by omega)
              exact congrArg Sum.inl (congrArg Subtype.val (eAc.injective he))
      let eSlot : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
        Equiv.ofBijective idxOf ((Fintype.bijective_iff_injective_and_card idxOf).mpr
          ⟨hidx_inj, by simp⟩)
      let φ : Placement (lineLayout (k + 2)) k 2 := eSlot.trans (lineLayoutEquiv (k + 2))
      let r : SHPPNRoute (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts)) :=
        { startIface := ⟨0, by decide⟩
          endIface := ⟨1, by decide⟩
          tiles := (List.finRange q).map fun t ↦ (eA.symm t).1
          covers := fun g _ ↦ by
            obtain ⟨S, ⟨hSC, hgS⟩, _⟩ := hC.2 g
            let j := pick ⟨S, hSC⟩
            have hjA : j ∈ A := Finset.mem_image.mpr ⟨⟨S, hSC⟩, Finset.mem_univ _, rfl⟩
            refine ⟨j, List.mem_map.mpr ⟨eA ⟨j, hjA⟩, List.mem_finRange _, by simp⟩, ?_⟩
            rw [hpick_spec ⟨S, hSC⟩]
            exact hgS }
      have hfeas : OrderFeasible (x3cPacking I) 2 (Finset.univ : Finset (Fin I.numElts)) :=
        (orderFeasible_iff_nonempty_shppnRoute _ _).mpr ⟨r⟩
      have hdisp_t : ∀ t : Fin q, dispCoord φ (eA.symm t).1 = (1, t.1 + 2) := by
        intro t
        rw [dispCoord_def]
        change (1, (idxOf (.inl (eA.symm t).1)).1 + 1) = (1, t.1 + 2)
        dsimp only [idxOf]
        have hm : (eA.symm t).1 ∈ A := (eA.symm t).2
        simp only [hm, ↓reduceDIte]
        have hsymm : eA ⟨(eA.symm t).1, hm⟩ = t := eA.apply_symm_apply t
        rw [hsymm]
      have hcoords : r.coords φ = (List.range (q + 2)).map fun i ↦ (1, 1 + i) := by
        rw [SHPPNRoute.coords_def]
        have h0 : ifaceCoord φ r.startIface = (1, 1) := by
          rw [ifaceCoord_def]
          change (1, (idxOf (.inr ⟨0, by decide⟩)).1 + 1) = (1, 1)
          simp [idxOf]
        have h1 : ifaceCoord φ r.endIface = (1, q + 2) := by
          rw [ifaceCoord_def]
          change (1, (idxOf (.inr ⟨1, by decide⟩)).1 + 1) = (1, q + 2)
          simp [idxOf]
        have hmid : r.tiles.map (dispCoord φ) = (List.range q).map fun i ↦ (1, 2 + i) := by
          dsimp only [r]
          rw [List.map_map, Function.comp_def]
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
          rw [hdisp_t]
          simp only [Fin.val_cast]
          congr 1; omega
        rw [h0, h1, hmid]
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero]
        congr 1
        rw [List.map_map, Function.comp_def, List.range_succ, List.map_append, List.map_cons,
          List.map_nil]
        congr 1
        · refine List.map_congr_left fun x _ ↦ ?_
          congr 1; omega
        · congr 1; congr 1; omega
      have hrlen : r.length φ = q + 1 := by
        rw [SHPPNRoute.length_def, hcoords]
        exact coordPathLength_line_range (q + 1) 1
      exact ⟨φ, hfeas, (shppnCost_le r).trans hrlen.le⟩
    · rw [hasPlacementWithin_x3cPlacementInstance_iff] at hP
      set q := I.numElts / 3
      have hq3 : I.numElts = 3 * q := (Nat.mul_div_cancel' hI.1).symm
      by_cases hq0 : q = 0
      · have hn0 : I.numElts = 0 := by omega
        refine ⟨∅, Finset.empty_subset _, fun x ↦ ?_⟩
        exact absurd x.2 (by omega)
      · have hq1 : 1 ≤ q := by omega
        rcases hP with ⟨φ, hfeas, hcost⟩
        rcases (shppnCost_le_iff hfeas).mp hcost with ⟨r, hr⟩
        let T := r.tiles.toFinset
        have hTge : q ≤ T.card := x3c_route_tiles_card_ge hI hq3 r
        have hTle : T.card ≤ q := by
          dsimp only [T]
          by_cases hse : r.startIface = r.endIface
          · have hcl := line_shppnRoute_closed_length_ge φ r hse
            omega
          · have hop := line_shppnRoute_open_length_ge φ r hse
            omega
        have hTcard : T.card = q := le_antisymm hTle hTge
        let C : Finset (Finset (Fin I.numElts)) := T.image (x3cPacking I)
        have hCsub : C ⊆ I.collection := by
          intro S hS
          rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
          exact Computability.ExactThreeCoverInstance.mem_collection_iff.mpr
            ⟨I.triples[j.1], List.getElem_mem j.2, rfl⟩
        have hCuniv : C.biUnion id = Finset.univ := by
          ext g
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          rcases r.covers g (Finset.mem_univ g) with ⟨j, hj, hgj⟩
          exact ⟨x3cPacking I j, Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr hj, rfl⟩, hgj⟩
        have hCsum : ∑ S ∈ C, S.card = C.card * 3 := by
          rw [Finset.sum_congr rfl fun S hS ↦ hI.card_eq_three (hCsub hS), Finset.sum_const,
            smul_eq_mul]
        have hCeq : (C.biUnion id).card = ∑ S ∈ C, S.card := by
          have hle1 : (C.biUnion id).card ≤ ∑ S ∈ C, S.card := Finset.card_biUnion_le
          have hle2 : C.card ≤ T.card := Finset.card_image_le
          have huniv_card : (C.biUnion id).card = 3 * q := by
            rw [hCuniv, Finset.card_univ, Fintype.card_fin, hq3]
          omega
        exact ⟨C, (Computability.ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion
          I C).mpr ⟨hCsub, pairwiseDisjoint_of_card_biUnion_eq_sum C hCeq, hCuniv⟩⟩
  · rw [exactThreeCoverToPlacementWithThreshold_of_not_isWellFormed hI]
    exact ⟨fun h ↦ absurd h.1 hI, fun h ↦ absurd h.2 (placementNoWitness_not_hasPlacementWithin 0)⟩

/-- Exact soundness and completeness of `exactThreeCoverToPlacement` into the line-layout language
`linePlacementDecisionLanguage`. -/
theorem exactThreeCoverToPlacement_mem_line_iff (I : Computability.ExactThreeCoverInstance) :
    I ∈ Computability.exactThreeCoverLanguage ↔
      exactThreeCoverToPlacement I ∈ linePlacementDecisionLanguage := by
  have hline := exactThreeCoverToPlacementWithThreshold_line_props I (I.numElts / 3 + 1)
  rw [exactThreeCoverToPlacement_mem_iff, mem_placementDecisionLanguage_iff,
    mem_linePlacementDecisionLanguage_iff, exactThreeCoverToPlacement_def]
  exact ⟨fun h ↦ ⟨h.1, hline.1, hline.2, h.2⟩, fun h ↦ ⟨h.1, h.2.2.2⟩⟩

/-- Non-vacuity: `linePlacementDecisionLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_linePlacementDecisionLanguage :
    ∃ inst₁ inst₂ : PlacementDecisionInstance,
      inst₁ ∈ linePlacementDecisionLanguage ∧ inst₂ ∉ linePlacementDecisionLanguage :=
  ⟨exactThreeCoverToPlacement Computability.yesWitnessExactThreeCover, placementNoWitness,
    (exactThreeCoverToPlacement_mem_line_iff _).mp
      (Computability.canonicalExactThreeCoverLanguage_subset
        Computability.yesWitnessExactThreeCover_mem),
    placementNoWitness_not_mem_line⟩

/-- Non-vacuity: `placementDecisionLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_placementDecisionLanguage :
    ∃ inst₁ inst₂ : PlacementDecisionInstance,
      inst₁ ∈ placementDecisionLanguage ∧ inst₂ ∉ placementDecisionLanguage := by
  rcases exists_mem_and_not_mem_linePlacementDecisionLanguage with ⟨i₁, i₂, h₁, _⟩
  exact ⟨i₁, placementNoWitness, linePlacementDecisionLanguage_subset h₁,
    placementNoWitness_not_mem⟩

/-! ### Section 6: Polynomial-Time Computability and Unconditional NP-Hardness -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pconst [Finite αΓ] (b : β) :
    Computability.ComputableInPolyTime ea eb (fun _ ↦ b) :=
  Computability.computableInPolyTime_const ea eb b
private lemma pnat [Finite αΓ] (n : ℕ) :
    Computability.ComputableInPolyTime ea Computability.unaryUnit (fun _ ↦ n) :=
  Computability.computableInPolyTime_const ea Computability.unaryUnit n
private lemma padd {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_add_unary
private lemma pdiv {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_div_unary
private lemma papp {f g : α → List Bool}
    (hf : Computability.ComputableInPolyTime ea id f)
    (hg : Computability.ComputableInPolyTime ea id g) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_list_append
end LocalCombinators

private lemma flatMap_eq_range_flatMap {α β : Type*} (xs : List α) (f : α → List β)
    (g : ℕ → List β) (hfg : ∀ (j : ℕ) (hj : j < xs.length), f (xs[j]'hj) = g j) :
    xs.flatMap f = (List.range xs.length).flatMap g := by
  induction xs generalizing g with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    congr 1
    · exact hfg 0 (Nat.zero_lt_succ _)
    · exact ih (fun j ↦ g (j + 1)) fun j hj ↦ hfg (j + 1) (Nat.succ_lt_succ hj)

private lemma encodePlacementDecision_x3c (I : Computability.ExactThreeCoverInstance) :
    encodePlacementDecision (x3cPlacementInstance I (I.numElts / 3 + 1)) =
      Computability.encodeUnaryNat I.numElts ++
      Computability.encodeUnaryNat (I.triples.length + 2) ++
      ((List.range (I.triples.length + 2)).flatMap fun i ↦
        Computability.encodeUnaryNat 1 ++ Computability.encodeUnaryNat (i + 1)) ++
      Computability.encodeUnaryNat I.triples.length ++
      ((List.range I.triples.length).flatMap fun j ↦
        Computability.encodeUnaryNat 3 ++
        Computability.encodeUnaryNat (Computability.tripleA1 I j) ++
        Computability.encodeUnaryNat (Computability.tripleA2 I j) ++
        Computability.encodeUnaryNat (Computability.tripleA3 I j)) ++
      Computability.encodeUnaryNat 2 ++
      Computability.encodeUnaryNat 1 ++
      Computability.encodeUnaryNat I.numElts ++
      ((List.range I.numElts).flatMap Computability.encodeUnaryNat) ++
      Computability.encodeUnaryNat (I.numElts / 3 + 1) := by
  rw [encodePlacementDecision_def, x3cPlacementInstance_def, encodeCoordList_def,
    encodeUnaryNatListList_def, encodeUnaryNatListList_def]
  simp only [lineLayoutList_length, List.length_map, List.length_cons, List.length_nil,
    Nat.zero_add, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeUnaryNatList_def,
    List.length_range, List.append_assoc]
  congr 1; congr 1
  rw [lineLayoutList_def, List.flatMap_map]
  congr 1; congr 1
  rw [List.flatMap_map]
  have htiles : (I.triples.flatMap fun t ↦ encodeUnaryNatList [t.a₁, t.a₂, t.a₃]) =
      (List.range I.triples.length).flatMap fun j ↦
        Computability.encodeUnaryNat 3 ++
          (Computability.encodeUnaryNat (Computability.tripleA1 I j) ++
            (Computability.encodeUnaryNat (Computability.tripleA2 I j) ++
              Computability.encodeUnaryNat (Computability.tripleA3 I j))) := by
    refine flatMap_eq_range_flatMap I.triples _ _ fun j hj ↦ ?_
    simp only [encodeUnaryNatList_def, List.length_cons, List.length_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Computability.tripleA1_of_lt hj,
      Computability.tripleA2_of_lt hj, Computability.tripleA3_of_lt hj]
  rw [htiles]

/-- `exactThreeCoverToPlacement` is computable in deterministic polynomial time under
`(Computability.encodeExactThreeCover, encodePlacementDecision)`. -/
theorem computableInPolyTime_exactThreeCoverToPlacement :
    Computability.ComputableInPolyTime Computability.encodeExactThreeCover
      encodePlacementDecision exactThreeCoverToPlacement := by
  have hn := Computability.computableInPolyTime_numElts_exactThreeCover
  have hk := Computability.computableInPolyTime_numTriples_exactThreeCover
  have hpsnd := Computability.computableInPolyTime_snd
    Computability.encodeExactThreeCover Computability.unaryUnit
  have henc := Computability.computableInPolyTime_encodeUnaryNat
  have hnumDrugs := hn.comp henc
  have hk2 := padd hk (pnat 2)
  have hlayLen := hk2.comp henc
  have hlayBody := hk2.build_flatMap_bool
    (papp (pconst (eb := id) (Computability.encodeUnaryNat 1))
      ((padd hpsnd (pnat 1)).comp henc))
  have htilesLen := hk.comp henc
  have htilesBody := hk.build_flatMap_bool
    (papp
      (papp
        (papp (pconst (eb := id) (Computability.encodeUnaryNat 3))
          (Computability.computableInPolyTime_tripleA1.comp henc))
        (Computability.computableInPolyTime_tripleA2.comp henc))
      (Computability.computableInPolyTime_tripleA3.comp henc))
  have hifaces := pconst (ea := Computability.encodeExactThreeCover) (eb := id)
    (Computability.encodeUnaryNat 2)
  have hordOuter := pconst (ea := Computability.encodeExactThreeCover) (eb := id)
    (Computability.encodeUnaryNat 1)
  have hordLen := hn.comp henc
  have hordBody := hn.build_flatMap_bool (hpsnd.comp henc)
  have hthresh := (padd (pdiv hn (pnat 3)) (pnat 1)).comp henc
  have hwfEnc :=
    papp (papp (papp (papp (papp (papp (papp (papp (papp hnumDrugs hlayLen) hlayBody) htilesLen)
      htilesBody) hifaces) hordOuter) hordLen) hordBody) hthresh
  have hnoEnc := pconst (ea := Computability.encodeExactThreeCover) (eb := id)
    (encodePlacementDecision placementNoWitness)
  refine (Computability.ComputableInPolyTime.ite
    Computability.computableInPolyTime_isWellFormed_exactThreeCover hwfEnc hnoEnc).of_encode_eq
    fun I ↦ ?_
  rw [exactThreeCoverToPlacement_def]
  by_cases hI : I.IsWellFormed
  · rw [exactThreeCoverToPlacementWithThreshold_of_isWellFormed hI, encodePlacementDecision_x3c]
    simp only [hI, decide_true, ↓reduceIte, Function.comp_apply, List.append_assoc]
  · rw [exactThreeCoverToPlacementWithThreshold_of_not_isWellFormed hI]
    simp only [hI, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Exact 3-Cover reduces in polynomial time to `placementDecisionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_placement :
    Computability.PolyTimeManyOneReducible Computability.encodeExactThreeCover
      encodePlacementDecision Computability.exactThreeCoverLanguage
      placementDecisionLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨exactThreeCoverToPlacement, computableInPolyTime_exactThreeCoverToPlacement,
      exactThreeCoverToPlacement_mem_iff⟩

/-- Exact 3-Cover reduces in polynomial time to `linePlacementDecisionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_linePlacement :
    Computability.PolyTimeManyOneReducible Computability.encodeExactThreeCover
      encodePlacementDecision Computability.exactThreeCoverLanguage
      linePlacementDecisionLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨exactThreeCoverToPlacement, computableInPolyTime_exactThreeCoverToPlacement,
      exactThreeCoverToPlacement_mem_line_iff⟩

/-- Unconditional $\mathrm{NP}$-hardness of the general planar tile placement decision problem. -/
theorem isNPHard_placementDecision :
    Computability.IsNPHard encodePlacementDecision placementDecisionLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_placement)

/-- Unconditional $\mathrm{NP}$-hardness of the planar tile placement decision problem restricted
to line layouts with two interfaces. -/
theorem isNPHard_linePlacementDecision :
    Computability.IsNPHard encodePlacementDecision linePlacementDecisionLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_linePlacement)

end Papers.arxiv_2604_21029
