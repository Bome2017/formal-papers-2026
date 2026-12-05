module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ProperColoring
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Equitable
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Synchronous CONGEST Model for `arXiv:2608.02920`

This module formalizes the graph-coloring frequency and balance notions from Section 1.1–1.2 of
Amit Nir and David Peleg, *"Diameter-Free Distributed Frequency Control for Graph Coloring in the
CONGEST Model"* (`arXiv:2608.02920`), together with a faithful synchronous randomized `CONGEST`
distributed protocol model with explicit injective bit-string message encodings.

## Main definitions

* `Papers.arxiv_2608_02920.colorFreq`: color class frequency `f(i) = |{v ∈ V | φ(v) = i}|`.
* `Papers.arxiv_2608_02920.idealFreq`, `Papers.arxiv_2608_02920.baseIdealFreq`: ideal
  frequencies `σ_χ = n / χ` and `σ = n / (Δ + 1)`.
* `Papers.arxiv_2608_02920.IsEquitableColoring`,
  `Papers.arxiv_2608_02920.IsAdditivelyBalanced`,
  `Papers.arxiv_2608_02920.IsRelativelyBalanced`,
  `Papers.arxiv_2608_02920.IsUpperBalanced`: exact, additive, relative, and upper balance
  notions from Section 1.1.
* `Papers.arxiv_2608_02920.IsProperPartialColoring`,
  `Papers.arxiv_2608_02920.partialColorFreq`,
  `Papers.arxiv_2608_02920.uncoloredSet`: partial colorings for Section 4 (`Slack_Greedy`).
* `Papers.arxiv_2608_02920.CongestRound`, `Papers.arxiv_2608_02920.CongestProtocol`:
  synchronous randomized `CONGEST` rounds and protocols with injective bit-string encodings.

## Main results

* `Papers.arxiv_2608_02920.card_verts_ge_two_of_maxDegree_pos`: standing assumption `Δ ≥ 1`
  implies `n ≥ 2`.
* `Papers.arxiv_2608_02920.isEquitableColoring_iff_equitableOn`: equivalence with
  Mathlib's `Set.EquitableOn` and the `{⌊n/χ⌋, ⌈n/χ⌉}` frequency characterization.
* `Papers.arxiv_2608_02920.encodeFin_injective`: injective `⌈lg χ⌉`-bit encoding of palette
  colors `Fin χ`.
-/

public section

namespace Papers.arxiv_2608_02920

open Finset SimpleGraph
open scoped BigOperators

/-! ### Base-2 Logarithm and Graph Degree Preliminaries -/

/-- Base-2 logarithm `lg x = log₂ x` (Section 1.2 of `arXiv:2608.02920`). -/
noncomputable def lg (x : ℝ) : ℝ :=
  Real.logb 2 x

/-- `lg x = Real.log x / Real.log 2`. -/
theorem lg_eq_log_div (x : ℝ) : lg x = Real.log x / Real.log 2 := by
  rw [lg, Real.logb]

/-- For `x ≥ 1`, `0 ≤ lg x`. -/
theorem lg_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ lg x :=
  Real.logb_nonneg (by norm_num) hx

/-- For `x > 1`, `0 < lg x`. -/
theorem lg_pos {x : ℝ} (hx : 1 < x) : 0 < lg x :=
  Real.logb_pos (by norm_num) hx

/-- For `n ≥ 2`, `1 ≤ lg n`. -/
theorem one_le_lg_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ lg (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lg_eq_log_div, one_le_div hlog2]
  exact Real.log_le_log (by norm_num) h2

/-- Under the standing assumption `Δ ≥ 1` (Section 1.2), a finite simple graph has `n ≥ 2`
vertices. -/
theorem card_verts_ge_two_of_maxDegree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) : 2 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
  omega

/-- Under `Δ ≥ 1`, `V` is nonempty. -/
theorem nonempty_of_maxDegree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) : Nonempty V := by
  have h2 := card_verts_ge_two_of_maxDegree_pos G hΔ
  exact Fintype.card_pos_iff.mp (by omega)

/-- The number of edges `m = |E|` of a finite simple graph `G` (Section 1.1). -/
def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

/-- Handshaking lemma in the paper's notation: `∑ v, deg(v) = 2 * m`. -/
theorem sum_degrees_eq_two_mul_edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∑ v : V, G.degree v = 2 * edgeCount G :=
  G.sum_degrees_eq_twice_card_edges

/-! ### Color Frequencies and Balance Notions (Section 1.1) -/

/-- Frequency `f(i) = |{v ∈ V | φ(v) = i}|` of color `i` under a `χ`-coloring `φ`
(Section 1.1). -/
def colorFreq {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Fin χ) (i : Fin χ) : ℕ :=
  (Finset.univ.filter fun v : V => φ v = i).card

/-- A color `i` is *used* if it has positive frequency `f(i) > 0` (Section 1.1). -/
def IsUsedColor {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Fin χ) (i : Fin χ) : Prop :=
  0 < colorFreq φ i

/-- Ideal frequency `σ_χ = n / χ` associated with a palette of size `χ` (Section 1.1). -/
noncomputable def idealFreq (n χ : ℕ) : ℝ :=
  (n : ℝ) / (χ : ℝ)

/-- Baseline ideal frequency `σ = n / (Δ + 1)` (Section 1.1). -/
noncomputable def baseIdealFreq (n Δ : ℕ) : ℝ :=
  (n : ℝ) / ((Δ + 1 : ℕ) : ℝ)

/-- Color frequencies sum to `n = |V|`. -/
theorem sum_colorFreq_eq_card {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Fin χ) :
    ∑ i : Fin χ, colorFreq φ i = Fintype.card V := by
  classical
  simp only [colorFreq]
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

/-- Every color frequency is at most `n = |V|`. -/
theorem colorFreq_le_card {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Fin χ) (i : Fin χ) :
    colorFreq φ i ≤ Fintype.card V := by
  simpa [colorFreq] using Finset.card_filter_le (s := (Finset.univ : Finset V)) (p := (φ · = i))

/-- Relabeling colors by a permutation `π` of `Fin χ` permutes frequencies accordingly. -/
theorem colorFreq_comp_perm {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Fin χ)
    (π : Equiv.Perm (Fin χ)) (i : Fin χ) :
    colorFreq (fun v => π (φ v)) i = colorFreq φ (π.symm i) := by
  simp only [colorFreq]
  congr 1
  ext v
  simp [← Equiv.eq_symm_apply]

/-- Ideal frequency is nonnegative. -/
theorem idealFreq_nonneg (n χ : ℕ) : 0 ≤ idealFreq n χ := by
  unfold idealFreq
  positivity

/-- Card-filter formula for `colorFreq`. -/
theorem colorFreq_eq_card_filter {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Fin χ) (i : Fin χ) :
    colorFreq φ i = (Finset.univ.filter fun v : V => φ v = i).card := by
  rw [colorFreq]

/-- Division formula for `idealFreq`. -/
theorem idealFreq_eq_div (n χ : ℕ) : idealFreq n χ = (n : ℝ) / (χ : ℝ) := by
  rw [idealFreq]

/-- Division formula for `baseIdealFreq`. -/
theorem baseIdealFreq_eq_div (n Δ : ℕ) : baseIdealFreq n Δ = (n : ℝ) / ((Δ + 1 : ℕ) : ℝ) := by
  rw [baseIdealFreq]

/-- Semantic characterization of `IsUsedColor`. -/
theorem isUsedColor_iff {V : Type*} [Fintype V] {χ : ℕ} {φ : V → Fin χ} {i : Fin χ} :
    IsUsedColor φ i ↔ 0 < colorFreq φ i :=
  Iff.rfl

/-- Ideal frequency is positive when `n ≥ 1` and `χ ≥ 1`. -/
theorem idealFreq_pos {n χ : ℕ} (hn : 0 < n) (hχ : 0 < χ) : 0 < idealFreq n χ := by
  unfold idealFreq
  positivity

/-- Baseline ideal frequency is nonnegative. -/
theorem baseIdealFreq_nonneg (n Δ : ℕ) : 0 ≤ baseIdealFreq n Δ := by
  unfold baseIdealFreq
  positivity

/-- A proper `χ`-coloring is *equitable* if the frequencies of any two palette colors differ by
at most one (Section 1.1). -/
def IsEquitableColoring {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    (φ : V → Fin χ) : Prop :=
  G.IsProperColoring φ ∧ ∀ i j : Fin χ, colorFreq φ i ≤ colorFreq φ j + 1

/-- Equivalence between `IsEquitableColoring` and Mathlib's `Set.EquitableOn` on `Set.univ`. -/
theorem isEquitableColoring_iff_equitableOn {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    (φ : V → Fin χ) :
    IsEquitableColoring G φ ↔
      G.IsProperColoring φ ∧ Set.EquitableOn (Set.univ : Set (Fin χ)) (colorFreq φ) := by
  simp [IsEquitableColoring, Set.EquitableOn]

/-- An equitable `χ`-coloring has every color frequency in `{n / χ, n / χ + 1}` (Section 1.1). -/
theorem IsEquitableColoring.freq_eq_div_or_div_add_one {V : Type*} [Fintype V] {χ : ℕ}
    {G : SimpleGraph V} {φ : V → Fin χ} (h : IsEquitableColoring G φ) (i : Fin χ) :
    colorFreq φ i = Fintype.card V / χ ∨ colorFreq φ i = Fintype.card V / χ + 1 := by
  have hχ : 0 < χ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hlo_sum : Fintype.card V ≤ χ * (colorFreq φ i + 1) - 1 := by
    have hsum : ∑ j : Fin χ, colorFreq φ j ≤
        colorFreq φ i + ∑ j ∈ Finset.univ.erase i, (colorFreq φ i + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => h.2 j i) _
    rw [sum_colorFreq_eq_card, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hmul : colorFreq φ i + (χ - 1) * (colorFreq φ i + 1) =
        χ * (colorFreq φ i + 1) - 1 := by
      cases χ with
      | zero => omega
      | succ k => simp [Nat.succ_mul]; omega
    omega
  have hhi_sum : χ * colorFreq φ i ≤ Fintype.card V + (χ - 1) := by
    have hsum : ∑ j : Fin χ, colorFreq φ i ≤
        colorFreq φ i + ∑ j ∈ Finset.univ.erase i, (colorFreq φ j + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => h.2 i j) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have htot : colorFreq φ i + ∑ j ∈ Finset.univ.erase i, colorFreq φ j = Fintype.card V := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), sum_colorFreq_eq_card]
    omega
  have hlo : Fintype.card V / χ ≤ colorFreq φ i := by
    by_contra hlt
    push Not at hlt
    have hmul : χ * (colorFreq φ i + 1) ≤ χ * (Fintype.card V / χ) :=
      Nat.mul_le_mul_left χ hlt
    have hdiv : χ * (Fintype.card V / χ) ≤ Fintype.card V := Nat.mul_div_le _ _
    have hpos : 1 ≤ χ * (colorFreq φ i + 1) := Nat.mul_pos hχ (Nat.succ_pos _)
    omega
  have hhi : colorFreq φ i ≤ Fintype.card V / χ + 1 := by
    by_contra hgt
    push Not at hgt
    have hmul : χ * (Fintype.card V / χ + 2) ≤ χ * colorFreq φ i :=
      Nat.mul_le_mul_left χ (by omega)
    have hdiv : Fintype.card V < χ * (Fintype.card V / χ + 1) := by
      have := Nat.lt_mul_div_succ (Fintype.card V) hχ
      linarith
    have hstep : χ * (Fintype.card V / χ + 2) = χ * (Fintype.card V / χ + 1) + χ := by ring
    omega
  omega

/-- For `B ≥ 0`, a proper `χ`-coloring is *`B`-additively balanced* if `|f(i) - σ_χ| ≤ B` for
every color `i ∈ [χ]` (Section 1.1). -/
def IsAdditivelyBalanced {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) (B : ℝ)
    (φ : V → Fin χ) : Prop :=
  G.IsProperColoring φ ∧
    ∀ i : Fin χ, |(colorFreq φ i : ℝ) - idealFreq (Fintype.card V) χ| ≤ B

/-- For `0 < η ≤ 1`, a proper `χ`-coloring is *`η`-relatively balanced* if
`(1 - η) σ_χ ≤ f(i) ≤ (1 + η) σ_χ` for every color `i ∈ [χ]` (Section 1.1). -/
def IsRelativelyBalanced {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) (η : ℝ)
    (φ : V → Fin χ) : Prop :=
  G.IsProperColoring φ ∧
    ∀ i : Fin χ,
      (1 - η) * idealFreq (Fintype.card V) χ ≤ (colorFreq φ i : ℝ) ∧
        (colorFreq φ i : ℝ) ≤ (1 + η) * idealFreq (Fintype.card V) χ

/-- A proper `χ`-coloring is *`F`-upper-balanced* if every used color has frequency at most `F`
(Section 1.1). -/
def IsUpperBalanced {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) (F : ℝ)
    (φ : V → Fin χ) : Prop :=
  G.IsProperColoring φ ∧ ∀ i : Fin χ, IsUsedColor φ i → (colorFreq φ i : ℝ) ≤ F

/-- Semantic characterization of `IsAdditivelyBalanced`. -/
theorem isAdditivelyBalanced_iff {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V} {B : ℝ}
    {φ : V → Fin χ} :
    IsAdditivelyBalanced G B φ ↔
      G.IsProperColoring φ ∧
        ∀ i : Fin χ, |(colorFreq φ i : ℝ) - idealFreq (Fintype.card V) χ| ≤ B :=
  Iff.rfl

/-- Semantic characterization of `IsRelativelyBalanced`. -/
theorem isRelativelyBalanced_iff {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V} {η : ℝ}
    {φ : V → Fin χ} :
    IsRelativelyBalanced G η φ ↔
      G.IsProperColoring φ ∧
        ∀ i : Fin χ,
          (1 - η) * idealFreq (Fintype.card V) χ ≤ (colorFreq φ i : ℝ) ∧
            (colorFreq φ i : ℝ) ≤ (1 + η) * idealFreq (Fintype.card V) χ :=
  Iff.rfl

/-- Semantic characterization of `IsUpperBalanced`. -/
theorem isUpperBalanced_iff {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V} {F : ℝ}
    {φ : V → Fin χ} :
    IsUpperBalanced G F φ ↔
      G.IsProperColoring φ ∧ ∀ i : Fin χ, IsUsedColor φ i → (colorFreq φ i : ℝ) ≤ F :=
  Iff.rfl

/-- Additive balance with bound `B` implies the explicit two-sided range
`max 0 (σ_χ - B) ≤ f(i) ≤ σ_χ + B`. -/
theorem IsAdditivelyBalanced.mem_range {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V}
    {B : ℝ} {φ : V → Fin χ} (h : IsAdditivelyBalanced G B φ) (i : Fin χ) :
    max 0 (idealFreq (Fintype.card V) χ - B) ≤ (colorFreq φ i : ℝ) ∧
      (colorFreq φ i : ℝ) ≤ idealFreq (Fintype.card V) χ + B := by
  have hi := abs_le.mp (h.2 i)
  refine ⟨max_le (Nat.cast_nonneg _) (by linarith), by linarith⟩

/-- Conversely, properness together with `max 0 (σ_χ - B) ≤ f(i) ≤ σ_χ + B` for all `i` implies
`B`-additive balance. -/
theorem isAdditivelyBalanced_of_range {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V}
    {B : ℝ} {φ : V → Fin χ} (hprop : G.IsProperColoring φ)
    (hrange : ∀ i : Fin χ,
      max 0 (idealFreq (Fintype.card V) χ - B) ≤ (colorFreq φ i : ℝ) ∧
        (colorFreq φ i : ℝ) ≤ idealFreq (Fintype.card V) χ + B) :
    IsAdditivelyBalanced G B φ := by
  refine ⟨hprop, fun i => abs_le.mpr ?_⟩
  obtain ⟨hlo, hhi⟩ := hrange i
  have hlo' : idealFreq (Fintype.card V) χ - B ≤ (colorFreq φ i : ℝ) :=
    (le_max_right _ _).trans hlo
  exact ⟨by linarith, by linarith⟩

/-- Relative balance is equivalent to additive balance with `B = η * σ_χ`. -/
theorem isRelativelyBalanced_iff_additivelyBalanced {V : Type*} [Fintype V] {χ : ℕ}
    {G : SimpleGraph V} {η : ℝ} {φ : V → Fin χ} :
    IsRelativelyBalanced G η φ ↔
      IsAdditivelyBalanced G (η * idealFreq (Fintype.card V) χ) φ := by
  simp only [IsRelativelyBalanced, IsAdditivelyBalanced, abs_le]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := h i
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := h i
    exact ⟨by linarith, by linarith⟩

/-! ### Partial Colorings (Section 4) -/

/-- A partial `χ`-coloring `φ : V → Option (Fin χ)` is *proper* if no two adjacent vertices receive
the same color. -/
def IsProperPartialColoring {V : Type*} {χ : ℕ} (G : SimpleGraph V)
    (φ : V → Option (Fin χ)) : Prop :=
  ∀ u v : V, G.Adj u v → ∀ c : Fin χ, φ u = some c → φ v ≠ some c

/-- The empty partial coloring is proper. -/
theorem isProperPartialColoring_none {V : Type*} {χ : ℕ} (G : SimpleGraph V) :
    IsProperPartialColoring G (fun _ : V => (none : Option (Fin χ))) := by
  intro _ _ _ _ h
  cases h

/-- Frequency of color `i` in a partial coloring `φ`. -/
def partialColorFreq {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Option (Fin χ)) (i : Fin χ) : ℕ :=
  (Finset.univ.filter fun v : V => φ v = some i).card

/-- The set `U` of uncolored vertices under a partial coloring `φ`. -/
def uncoloredSet {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Option (Fin χ)) : Finset V :=
  Finset.univ.filter fun v : V => φ v = none

/-- Semantic characterization of `IsProperPartialColoring`. -/
theorem isProperPartialColoring_iff {V : Type*} {χ : ℕ} {G : SimpleGraph V}
    {φ : V → Option (Fin χ)} :
    IsProperPartialColoring G φ ↔
      ∀ u v : V, G.Adj u v → ∀ c : Fin χ, φ u = some c → φ v ≠ some c :=
  Iff.rfl

/-- Card-filter formula for `partialColorFreq`. -/
theorem partialColorFreq_eq_card_filter {V : Type*} [Fintype V] {χ : ℕ}
    (φ : V → Option (Fin χ)) (i : Fin χ) :
    partialColorFreq φ i = (Finset.univ.filter fun v : V => φ v = some i).card := by
  rw [partialColorFreq]

/-- Membership characterization for `uncoloredSet`. -/
theorem mem_uncoloredSet {V : Type*} [Fintype V] {χ : ℕ} {φ : V → Option (Fin χ)} {v : V} :
    v ∈ uncoloredSet φ ↔ φ v = none := by
  simp [uncoloredSet]

/-- Every partial color frequency is at most `n = |V|`. -/
theorem partialColorFreq_le_card {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Option (Fin χ))
    (i : Fin χ) : partialColorFreq φ i ≤ Fintype.card V := by
  simpa [partialColorFreq] using
    Finset.card_filter_le (s := (Finset.univ : Finset V)) (p := (φ · = some i))

/-- Sum of all partial color frequencies plus the number of uncolored vertices equals `n`. -/
theorem sum_partialColorFreq_add_card_uncolored {V : Type*} [Fintype V] {χ : ℕ}
    (φ : V → Option (Fin χ)) :
    (∑ i : Fin χ, partialColorFreq φ i) + (uncoloredSet φ).card = Fintype.card V := by
  classical
  have hsum : ∑ i : Fin χ, partialColorFreq φ i =
      (Finset.univ.filter fun v : V => (φ v).isSome).card := by
    simp only [partialColorFreq]
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      cases hv : φ v <;> simp [hv]
    · intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hij (Option.some.inj (hvi.symm.trans hvj))
  rw [hsum, uncoloredSet]
  have hdisj : Disjoint (Finset.univ.filter fun v : V => (φ v).isSome)
      (Finset.univ.filter fun v : V => φ v = none) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h2] at h1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun v : V => (φ v).isSome) ∪
      (Finset.univ.filter fun v : V => φ v = none) = Finset.univ := by
    ext v
    cases hv : φ v <;> simp [hv]
  rw [hunion, Finset.card_univ]

/-- Extract a total `χ`-coloring from a partial coloring where every vertex is colored. -/
def partialToTotal {V : Type*} {χ : ℕ} (φ : V → Option (Fin χ))
    (hfull : ∀ v : V, (φ v).isSome) : V → Fin χ :=
  fun v => (φ v).get (hfull v)

/-- `partialToTotal` recovers the underlying partial coloring under `some`. -/
theorem some_partialToTotal {V : Type*} {χ : ℕ} (φ : V → Option (Fin χ))
    (hfull : ∀ v : V, (φ v).isSome) (v : V) :
    some (partialToTotal φ hfull v) = φ v :=
  Option.some_get (hfull v)

/-- A full proper partial coloring yields a proper total coloring. -/
theorem isProperColoring_partialToTotal {V : Type*} {χ : ℕ} {G : SimpleGraph V}
    {φ : V → Option (Fin χ)} (hprop : IsProperPartialColoring G φ)
    (hfull : ∀ v : V, (φ v).isSome) :
    G.IsProperColoring (partialToTotal φ hfull) := by
  rw [SimpleGraph.isProperColoring_iff]
  intro u v huv hEq
  have hu : φ u = some (partialToTotal φ hfull u) := (some_partialToTotal φ hfull u).symm
  have hv : φ v = some (partialToTotal φ hfull u) := by
    rw [hEq, some_partialToTotal]
  exact hprop u v huv _ hu hv

/-- Frequencies of `partialToTotal` match `partialColorFreq`. -/
theorem colorFreq_partialToTotal {V : Type*} [Fintype V] {χ : ℕ} (φ : V → Option (Fin χ))
    (hfull : ∀ v : V, (φ v).isSome) (i : Fin χ) :
    colorFreq (partialToTotal φ hfull) i = partialColorFreq φ i := by
  simp only [colorFreq, partialColorFreq]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [← some_partialToTotal φ hfull v, h]
  · intro h
    apply Option.some.inj
    rw [some_partialToTotal φ hfull v, h]

/-! ### Explicit Injective Bit-String Encodings for CONGEST Messages -/

/-- Canonical fixed-width binary encoding of `c : Fin χ` into `Nat.clog 2 χ` bits. -/
def encodeFin {χ : ℕ} (c : Fin χ) : List Bool :=
  List.ofFn fun i : Fin (Nat.clog 2 χ) => Nat.testBit c.val i.val

/-- The length of `encodeFin c` is `Nat.clog 2 χ`. -/
theorem length_encodeFin {χ : ℕ} (c : Fin χ) : (encodeFin c).length = Nat.clog 2 χ := by
  simp [encodeFin]

/-- `encodeFin` is injective on `Fin χ`. -/
theorem encodeFin_injective (χ : ℕ) : Function.Injective (@encodeFin χ) := by
  intro a b h
  have hlt : χ ≤ 2 ^ Nat.clog 2 χ := Nat.le_pow_clog (by decide) χ
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < Nat.clog 2 χ
  · have hget := congrArg (fun l : List Bool => l[k]?) h
    simp only [encodeFin, List.getElem?_ofFn, hk, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  · have ha : a.val < 2 ^ k :=
      lt_of_lt_of_le (lt_of_lt_of_le a.isLt hlt) (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : b.val < 2 ^ k :=
      lt_of_lt_of_le (lt_of_lt_of_le b.isLt hlt) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]

/-- Injective encoding of `Option (Fin χ)` using at most `Nat.clog 2 χ + 1` bits. -/
def encodeOptionFin {χ : ℕ} : Option (Fin χ) → List Bool
  | none => [false]
  | some c => true :: encodeFin c

/-- Bit-length bound for `encodeOptionFin`. -/
theorem length_encodeOptionFin_le {χ : ℕ} (o : Option (Fin χ)) :
    (encodeOptionFin o).length ≤ Nat.clog 2 χ + 1 := by
  cases o with
  | none => simp [encodeOptionFin]
  | some c => simp [encodeOptionFin, length_encodeFin]

/-- `encodeOptionFin` is injective. -/
theorem encodeOptionFin_injective (χ : ℕ) : Function.Injective (@encodeOptionFin χ) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encodeOptionFin] at h
  · simp [encodeOptionFin] at h
  · simp only [encodeOptionFin, List.cons.injEq, true_and] at h
    exact congrArg some (encodeFin_injective χ h)

/-- Injective encoding of `Option (Fin χ × Fin χ)` using at most `2 * Nat.clog 2 χ + 1` bits. -/
def encodeOptionFinPair {χ : ℕ} : Option (Fin χ × Fin χ) → List Bool
  | none => [false]
  | some (c₁, c₂) => true :: (encodeFin c₁ ++ encodeFin c₂)

/-- Bit-length bound for `encodeOptionFinPair`. -/
theorem length_encodeOptionFinPair_le {χ : ℕ} (o : Option (Fin χ × Fin χ)) :
    (encodeOptionFinPair o).length ≤ 2 * Nat.clog 2 χ + 1 := by
  cases o with
  | none => simp [encodeOptionFinPair]
  | some p =>
    simp only [encodeOptionFinPair, List.length_cons, List.length_append, length_encodeFin]
    omega

/-- `encodeOptionFinPair` is injective. -/
theorem encodeOptionFinPair_injective (χ : ℕ) : Function.Injective (@encodeOptionFinPair χ) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encodeOptionFinPair] at h
  · simp [encodeOptionFinPair] at h
  · rename_i p q
    simp only [encodeOptionFinPair, List.cons.injEq, true_and] at h
    have hlen : (encodeFin p.1).length = (encodeFin q.1).length := by
      simp [length_encodeFin]
    obtain ⟨h1, h2⟩ := List.append_inj h hlen
    exact congrArg some (Prod.ext (encodeFin_injective χ h1) (encodeFin_injective χ h2))

/-- Upper bound `Nat.clog 2 χ ≤ ⌈lg χ⌉₊ + 1` and linear logarithmic growth `Nat.clog 2 χ`
relative to `lg n`. -/
theorem nat_clog_two_le_logb_add_one {χ : ℕ} (hχ : 1 ≤ χ) :
    (Nat.clog 2 χ : ℝ) ≤ lg (χ : ℝ) + 1 := by
  by_cases h1 : χ = 1
  · subst h1
    simp [lg]
  · have h2 : 2 ≤ χ := by omega
    have hpos : 0 < Nat.clog 2 χ := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (Nat.clog 2 χ - 1) < χ := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 χ ≤ Nat.clog 2 χ - 1 := Nat.clog_le_of_le_pow hge
      omega
    have hreal : (2 : ℝ) ^ (Nat.clog 2 χ - 1 : ℕ) < (χ : ℝ) := by exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hreal
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    rw [lg]
    have hcast : ((Nat.clog 2 χ - 1 : ℕ) : ℝ) = (Nat.clog 2 χ : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-! ### Synchronous Randomized CONGEST Model (Section 1.2) -/

/-- One synchronous randomized round in the `CONGEST` model on a finite graph `G`.

Every vertex holds a local state in `State`, draws independent private randomness from `randDist`,
broadcasts a message in `Msg` (encoded injectively as a bit-string via `encode`) to all incident
neighbors, and computes its next local state deterministically from its own `(state, rand)` and
the messages received strictly from its neighbors `N(v)` (enforced by `update_local`). -/
structure CongestRound {V : Type*} (G : SimpleGraph V) (State Rand Msg : Type*) where
  /-- Independent per-vertex private randomness law given the vertex's local state. -/
  randDist : State → PMF Rand
  /-- Message transmitted over incident edges as a function of local state and private coin. -/
  send : State → Rand → Msg
  /-- Injective bit-string encoding of messages (enforces genuine bit complexity). -/
  encode : Msg → List Bool
  /-- Proof that `encode` is injective. -/
  encode_injective : Function.Injective encode
  /-- Local state update at vertex `v` from own state, own randomness, and received messages. -/
  update : V → State → Rand → (V → Msg) → State
  /-- Locality: `update v` depends only on messages sent by neighbors `u` with `G.Adj v u`. -/
  update_local : ∀ v s r m₁ m₂, (∀ u, G.Adj v u → m₁ u = m₂ u) →
    update v s r m₁ = update v s r m₂

/-- One-round synchronous execution of a `CongestRound` as a transition kernel on global state
configurations `V → State`. -/
noncomputable def CongestRound.step {V State Rand Msg : Type*} [Fintype V] [Finite Rand]
    {G : SimpleGraph V} (R : CongestRound G State Rand Msg) (st : V → State) : PMF (V → State) :=
  (Cslib.Probability.PMF.pi fun v => R.randDist (st v)).map fun r v =>
    R.update v (st v) (r v) (fun u => R.send (st u) (r u))

/-- Message bit-length bound for a single `CongestRound`: every possible sent message encodes to
at most `B` bits. -/
def CongestRound.HasMsgBitsLe {V State Rand Msg : Type*} {G : SimpleGraph V}
    (R : CongestRound G State Rand Msg) (B : ℕ) : Prop :=
  ∀ s r, (R.encode (R.send s r)).length ≤ B

/-- A synchronous randomized `CONGEST` protocol on `G` running for a predetermined number `rounds`
of rounds, followed by a purely local output map at each vertex. -/
structure CongestProtocol {V : Type*} (G : SimpleGraph V) (State Rand Msg Out : Type*) where
  /-- Number of synchronous communication rounds (predetermined, diameter-independent). -/
  rounds : ℕ
  /-- The round specification executed at round index `t < rounds`. -/
  round : Fin rounds → CongestRound G State Rand Msg
  /-- Local output map at each vertex after the final round. -/
  output : State → Out

/-- Execute the first `k` rounds of a `CongestProtocol` starting from global state `init`. -/
noncomputable def CongestProtocol.runPrefix {V State Rand Msg Out : Type*} [Fintype V]
    [Finite Rand] {G : SimpleGraph V} (P : CongestProtocol G State Rand Msg Out)
    (init : V → State) : ∀ k : ℕ, k ≤ P.rounds → PMF (V → State)
  | 0, _ => PMF.pure init
  | k + 1, hk =>
    (P.runPrefix init k (Nat.le_of_succ_le hk)).bind (P.round ⟨k, hk⟩).step

/-- Output distribution of a synchronous `CongestProtocol` started from `init`. -/
noncomputable def CongestProtocol.run {V State Rand Msg Out : Type*} [Fintype V] [Finite Rand]
    {G : SimpleGraph V} (P : CongestProtocol G State Rand Msg Out)
    (init : V → State) : PMF (V → Out) :=
  (P.runPrefix init P.rounds le_rfl).map fun st v => P.output (st v)

/-- Bandwidth bound: every round of `P` sends messages of at most `B` bits over every edge. -/
def CongestProtocol.HasBandwidthLe {V State Rand Msg Out : Type*} {G : SimpleGraph V}
    (P : CongestProtocol G State Rand Msg Out) (B : ℕ) : Prop :=
  ∀ t : Fin P.rounds, (P.round t).HasMsgBitsLe B

/-- Semantic characterization of `CongestRound.HasMsgBitsLe`. -/
theorem CongestRound.hasMsgBitsLe_iff {V State Rand Msg : Type*} {G : SimpleGraph V}
    {R : CongestRound G State Rand Msg} {B : ℕ} :
    R.HasMsgBitsLe B ↔ ∀ s r, (R.encode (R.send s r)).length ≤ B :=
  Iff.rfl

/-- Unfolding lemma for `CongestRound.step`. -/
theorem CongestRound.step_eq {V State Rand Msg : Type*} [Fintype V] [Finite Rand]
    {G : SimpleGraph V} (R : CongestRound G State Rand Msg) (st : V → State) :
    R.step st = (Cslib.Probability.PMF.pi fun v => R.randDist (st v)).map fun r v =>
      R.update v (st v) (r v) (fun u => R.send (st u) (r u)) := by
  rw [CongestRound.step]

/-- Semantic characterization of `CongestProtocol.HasBandwidthLe`. -/
theorem CongestProtocol.hasBandwidthLe_iff {V State Rand Msg Out : Type*} {G : SimpleGraph V}
    {P : CongestProtocol G State Rand Msg Out} {B : ℕ} :
    P.HasBandwidthLe B ↔ ∀ t : Fin P.rounds, (P.round t).HasMsgBitsLe B :=
  Iff.rfl

/-- Zero-round prefix of a `CongestProtocol` is the pure initial state. -/
theorem CongestProtocol.runPrefix_zero {V State Rand Msg Out : Type*} [Fintype V] [Finite Rand]
    {G : SimpleGraph V} (P : CongestProtocol G State Rand Msg Out) (init : V → State) :
    P.runPrefix init 0 (Nat.zero_le _) = PMF.pure init := by
  rw [CongestProtocol.runPrefix]

/-- Inductive step for `CongestProtocol.runPrefix`. -/
theorem CongestProtocol.runPrefix_succ {V State Rand Msg Out : Type*} [Fintype V] [Finite Rand]
    {G : SimpleGraph V} (P : CongestProtocol G State Rand Msg Out) (init : V → State)
    (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    P.runPrefix init (k + 1) hk =
      (P.runPrefix init k (Nat.le_of_succ_le hk)).bind (P.round ⟨k, hk⟩).step := by
  rw [CongestProtocol.runPrefix]

/-- Unfolding lemma for `CongestProtocol.run`. -/
theorem CongestProtocol.run_eq {V State Rand Msg Out : Type*} [Fintype V] [Finite Rand]
    {G : SimpleGraph V} (P : CongestProtocol G State Rand Msg Out) (init : V → State) :
    P.run init = (P.runPrefix init P.rounds le_rfl).map fun st v => P.output (st v) := by
  rw [CongestProtocol.run]

end Papers.arxiv_2608_02920
