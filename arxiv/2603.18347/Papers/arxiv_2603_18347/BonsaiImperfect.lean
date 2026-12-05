module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2603_18347.ExactCut

import Mathlib.Algebra.Order.Round
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bonsai with Imperfect Population Balance (Section 4.2) and Proposition `P:snow`

This module formalizes Section 4.2 (lines 324–429) of Clelland and Tapp (`arXiv:2603.18347`):

1. **Tolerance multiplier functions and valid cut triples** (`IsToleranceMultiplier`,
   `ImperfectCutTriple`, `IsValidImperfectCutTriple`, `validImperfectCutTriples`): orientation-free
   cut triples `(e, {(H₁, k₁), (H₂, k₂)})` satisfying `k₁ + k₂ = k` and `δᵢ ≤ φ(kᵢ) * ε`
   (Equation `define-delta`, lines 335–345).
2. **Simplification for `φ = 1` and `ε < 0.25`** (`eq_round_of_popDev_le`,
   `sum_eq_of_popDev_le_third`, `unique_imperfectCutTriple_of_phi_one`, line 400): for `φ = 1` and
   `ε < 1/4`, each cut edge admits at most one valid district count `kᵢ = ⌊pop(Hᵢ) / I⌉`, and
   `k₁ + k₂ = k` holds automatically from `popDev pop I U k ≤ ε`.
3. **"Most balanced" selection rule** (`tripleCountDiff`, `tripleMaxDev`, `IsMostBalancedTriple`,
   line 398): minimize `|k₁ - k₂|` and then `max(δ₁, δ₂)`.
4. **Algorithm 3 (`alg:imperfect-balance-3`)** (`ImperfectCutSelector`, `bonsaiImperfectProb`,
   `bonsaiImperfectTopProb`, `bonsaiImperfectTopProb_pos_isBalancedPlan`, lines 352–396).
5. **Binary splitting orders and Proposition `P:snow`** (`BinarySplittingTree`,
   `exists_binarySplittingTree_of_connectedPartition`, `bonsaiImperfectProb_pos_along_order`,
   `bonsaiImperfectTopProb_pos_of_isBalancedPlan`,
   `bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan`, lines 416–426): for `φ(n) = n` and any
   full-support selector, every valid balanced plan has strictly positive probability of being
   generated in any binary splitting order.

## Main definitions

* `Papers.arxiv_2603_18347.IsToleranceMultiplier`
* `Papers.arxiv_2603_18347.ImperfectCutTriple`,
  `Papers.arxiv_2603_18347.IsValidImperfectCutTriple`,
  `Papers.arxiv_2603_18347.validImperfectCutTriples`
* `Papers.arxiv_2603_18347.tripleCountDiff`, `Papers.arxiv_2603_18347.tripleMaxDev`,
  `Papers.arxiv_2603_18347.IsMostBalancedTriple`
* `Papers.arxiv_2603_18347.ImperfectCutSelector`,
  `Papers.arxiv_2603_18347.uniformImperfectCutSelector`
* `Papers.arxiv_2603_18347.bonsaiImperfectProb`,
  `Papers.arxiv_2603_18347.bonsaiImperfectTopProb`
* `Papers.arxiv_2603_18347.BinarySplittingTree`

## Main results

* `Papers.arxiv_2603_18347.unique_imperfectCutTriple_of_phi_one`
* `Papers.arxiv_2603_18347.bonsaiImperfectTopProb_pos_isBalancedPlan`
* `Papers.arxiv_2603_18347.exists_binarySplittingTree_of_connectedPartition`
* `Papers.arxiv_2603_18347.bonsaiImperfectProb_pos_along_order`
* `Papers.arxiv_2603_18347.bonsaiImperfectTopProb_pos_of_isBalancedPlan` (Proposition `P:snow`)
* `Papers.arxiv_2603_18347.bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan`
-/

public section

namespace Papers.arxiv_2603_18347

open scoped Graph

/-! ### Tolerance Multipliers and Valid Imperfect-Balance Cut Triples -/

section ImperfectCutTriples

variable {V : Type*}

/-- A *tolerance multiplier function* `φ : ℕ → ℝ` satisfies `1 ≤ φ(n) ≤ n` for all `n ≥ 1`,
interpolating between the strict choice `φ(n) = 1` and the loose choice `φ(n) = n`
(Section 4.2, line 344). -/
def IsToleranceMultiplier (φ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ φ n ∧ φ n ≤ (n : ℝ)

/-- The constant tolerance multiplier `φ(n) = 1` satisfies `IsToleranceMultiplier`. -/
theorem isToleranceMultiplier_one : IsToleranceMultiplier (fun _ ↦ (1 : ℝ)) := by
  intro n hn
  exact ⟨le_rfl, Nat.one_le_cast.mpr hn⟩

/-- The identity tolerance multiplier `φ(n) = n` satisfies `IsToleranceMultiplier`. -/
theorem isToleranceMultiplier_id : IsToleranceMultiplier (fun n ↦ (n : ℝ)) := by
  intro n hn
  exact ⟨Nat.one_le_cast.mpr hn, le_rfl⟩

/-- Any tolerance multiplier satisfies `φ(1) = 1`. -/
theorem IsToleranceMultiplier.apply_one {φ : ℕ → ℝ} (hφ : IsToleranceMultiplier φ) : φ 1 = 1 := by
  have ⟨h1, h2⟩ := hφ 1 le_rfl
  norm_num at h2
  linarith

/-- Any tolerance multiplier satisfies `1 ≤ φ(n) ≤ n` for all `n ≥ 1`. -/
theorem IsToleranceMultiplier.bounds {φ : ℕ → ℝ} (hφ : IsToleranceMultiplier φ) {n : ℕ}
    (hn : 1 ≤ n) : 1 ≤ φ n ∧ φ n ≤ (n : ℝ) := hφ n hn

/-- An orientation-free candidate cut triple on a tree `T` on `(U : Set V)`: a cut edge `edge`
together with the unordered two-element set `parts = {(H₁, k₁), (H₂, k₂)}` assigning district
counts `k₁, k₂` to the two resulting subgraphs `H₁, H₂` (Section 4.2, lines 328–345). -/
@[ext]
structure ImperfectCutTriple (V : Type*) (U : Finset V) where
  /-- The tree edge removed by the cut. -/
  edge : Sym2 (U : Set V)
  /-- The unordered pair `{(H₁, k₁), (H₂, k₂)}` of subgraphs and target district counts. -/
  parts : Finset (Finset V × ℕ)

/-- A triple `t` is a *valid imperfect-balance cut triple* of `(T, k)` with respect to `(pop, I, ε,
φ)` if `t.edge ∈ T.edgeSet`, removing `t.edge` partitions `U` into two distinct components
`{H₁, H₂}`, `t.parts = {(H₁, k₁), (H₂, k₂)}` with `k₁, k₂ ≥ 1`, `k₁ + k₂ = k`, and
`δᵢ = popDev pop I Hᵢ kᵢ ≤ φ(kᵢ) * ε` for `i ∈ {1, 2}` (Section 4.2, lines 335–342). -/
def IsValidImperfectCutTriple [DecidableEq V] (pop : V → ℝ) (I ε : ℝ) (φ : ℕ → ℝ)
    {U : Finset V} (T : SimpleGraph (U : Set V)) (k : ℕ)
    (t : ImperfectCutTriple V U) : Prop :=
  t.edge ∈ T.edgeSet ∧
  ∃ H₁ H₂ : Finset V, ∃ k₁ k₂ : ℕ,
    liftedComponentPartition T {t.edge} = {H₁, H₂} ∧
    H₁ ≠ H₂ ∧
    t.parts = {(H₁, k₁), (H₂, k₂)} ∧
    1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ = k ∧
    popDev pop I H₁ k₁ ≤ φ k₁ * ε ∧
    popDev pop I H₂ k₂ ≤ φ k₂ * ε

/-- Unfolding characterization of `IsValidImperfectCutTriple`. -/
theorem isValidImperfectCutTriple_iff [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    {U : Finset V} {T : SimpleGraph (U : Set V)} {k : ℕ} {t : ImperfectCutTriple V U} :
    IsValidImperfectCutTriple pop I ε φ T k t ↔
      t.edge ∈ T.edgeSet ∧
      ∃ H₁ H₂ : Finset V, ∃ k₁ k₂ : ℕ,
        liftedComponentPartition T {t.edge} = {H₁, H₂} ∧
        H₁ ≠ H₂ ∧
        t.parts = {(H₁, k₁), (H₂, k₂)} ∧
        1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ = k ∧
        popDev pop I H₁ k₁ ≤ φ k₁ * ε ∧
        popDev pop I H₂ k₂ ≤ φ k₂ * ε := by
  rfl

/-- The finite set of all valid imperfect-balance cut triples of `(T, k)`. -/
noncomputable def validImperfectCutTriples [DecidableEq V] (pop : V → ℝ) (I ε : ℝ) (φ : ℕ → ℝ)
    {U : Finset V} (T : SimpleGraph (U : Set V)) (k : ℕ) :
    Finset (ImperfectCutTriple V U) := by
  classical
  let cand (e : Sym2 (U : Set V)) : Finset (ImperfectCutTriple V U) :=
    let side := liftedComponentPartition T {e} ×ˢ Finset.Icc 1 k
    (side ×ˢ side).image fun p ↦ ⟨e, {p.1, p.2}⟩
  exact (T.edgeFinset.biUnion cand).filter (IsValidImperfectCutTriple pop I ε φ T k)

/-- Membership in `validImperfectCutTriples`. -/
@[simp]
theorem mem_validImperfectCutTriples [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    {U : Finset V} {T : SimpleGraph (U : Set V)} {k : ℕ} {t : ImperfectCutTriple V U} :
    t ∈ validImperfectCutTriples pop I ε φ T k ↔ IsValidImperfectCutTriple pop I ε φ T k t := by
  classical
  simp only [validImperfectCutTriples, Finset.mem_filter, Finset.mem_biUnion,
    SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨he, H₁, H₂, k₁, k₂, hpart, _, hparts, hk₁, hk₂, hsum, _, _⟩
  refine ⟨t.edge, he, ((H₁, k₁), (H₂, k₂)), ?_, ?_⟩
  · dsimp only
    refine ⟨⟨?_, hk₁, by omega⟩, ⟨?_, hk₂, by omega⟩⟩
    · rw [hpart]; simp
    · rw [hpart]; simp
  · exact ImperfectCutTriple.ext rfl hparts.symm

/-- The finite set of spanning trees of `G[U]` admitting at least one valid imperfect-balance
cut triple for `k` districts. -/
noncomputable def imperfectSplittableTrees [DecidableEq V] (G : SimpleGraph V) (pop : V → ℝ)
    (I ε : ℝ) (φ : ℕ → ℝ) (U : Finset V) (k : ℕ) : Finset (SimpleGraph (U : Set V)) := by
  classical
  exact (inducedSpanningTrees G U).filter fun T ↦
    (validImperfectCutTriples pop I ε φ T k).Nonempty

/-- Membership in `imperfectSplittableTrees`. -/
@[simp]
theorem mem_imperfectSplittableTrees [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ} {I ε : ℝ}
    {φ : ℕ → ℝ} {U : Finset V} {k : ℕ} {T : SimpleGraph (U : Set V)} :
    T ∈ imperfectSplittableTrees G pop I ε φ U k ↔
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T ∧
        (validImperfectCutTriples pop I ε φ T k).Nonempty := by
  classical
  simp only [imperfectSplittableTrees, Finset.mem_filter, mem_inducedSpanningTrees]

end ImperfectCutTriples

/-! ### Simplification for `φ = 1` and `ε < 0.25` (Section 4.2, Line 400) -/

section PhiOneSimplification

variable {V : Type*}

/-- Whenever `0 < I`, `ε < 1/2`, and `popDev pop I H m ≤ ε`, the district count `m` is uniquely
determined as `round (pop(H) / I)` (Section 4.2, line 400). -/
theorem eq_round_of_popDev_le {pop : V → ℝ} {I ε : ℝ} (hI : 0 < I) (hε : ε < 1 / 2)
    {H : Finset V} {m : ℕ} (hdev : popDev pop I H m ≤ ε) :
    (m : ℤ) = round (regionPop pop H / I) := by
  have habs : |regionPop pop H - (m : ℝ) * I| ≤ ε * I := (popDev_le_iff hI H m ε).mp hdev
  have hdiv : |regionPop pop H / I - (m : ℝ)| < 1 / 2 := by
    have hEq : regionPop pop H / I - (m : ℝ) = (regionPop pop H - (m : ℝ) * I) / I := by
      field_simp [hI.ne']
    rw [hEq, abs_div, abs_of_pos hI]
    calc
      |regionPop pop H - (m : ℝ) * I| / I ≤ (ε * I) / I :=
        div_le_div_of_nonneg_right habs hI.le
      _ = ε := mul_div_cancel_right₀ ε hI.ne'
      _ < 1 / 2 := hε
  rw [abs_lt] at hdiv
  symm
  rw [round_eq_iff, Set.mem_Ico]
  push_cast
  constructor <;> linarith

/-- Under `ε < 1/2`, at most one natural number `m` satisfies `popDev pop I H m ≤ ε`. -/
theorem unique_count_of_popDev_le {pop : V → ℝ} {I ε : ℝ} (hI : 0 < I) (hε : ε < 1 / 2)
    {H : Finset V} {m₁ m₂ : ℕ} (h₁ : popDev pop I H m₁ ≤ ε) (h₂ : popDev pop I H m₂ ≤ ε) :
    m₁ = m₂ := by
  have heq : (m₁ : ℤ) = (m₂ : ℤ) :=
    (eq_round_of_popDev_le hI hε h₁).trans (eq_round_of_popDev_le hI hε h₂).symm
  exact Int.ofNat.inj heq

/-- Under `ε < 1/3`, if `H₁, H₂` are disjoint with `popDev pop I (H₁ ∪ H₂) k ≤ ε` and
`popDev pop I Hᵢ kᵢ ≤ ε` for `i = 1, 2`, then `k₁ + k₂ = k` holds automatically. -/
theorem sum_eq_of_popDev_le_third [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} (hI : 0 < I)
    (hε : ε < 1 / 3) {H₁ H₂ : Finset V} (hdisj : Disjoint H₁ H₂) {k k₁ k₂ : ℕ}
    (hk : popDev pop I (H₁ ∪ H₂) k ≤ ε) (hk₁ : popDev pop I H₁ k₁ ≤ ε)
    (hk₂ : popDev pop I H₂ k₂ ≤ ε) : k₁ + k₂ = k := by
  have hU : |regionPop pop (H₁ ∪ H₂) - (k : ℝ) * I| ≤ ε * I := (popDev_le_iff hI _ _ _).mp hk
  have h1 : |regionPop pop H₁ - (k₁ : ℝ) * I| ≤ ε * I := (popDev_le_iff hI _ _ _).mp hk₁
  have h2 : |regionPop pop H₂ - (k₂ : ℝ) * I| ≤ ε * I := (popDev_le_iff hI _ _ _).mp hk₂
  have hpopAdd : regionPop pop (H₁ ∪ H₂) = regionPop pop H₁ + regionPop pop H₂ :=
    regionPop_union_of_disjoint pop hdisj
  have htri : |(((k₁ + k₂ : ℕ) : ℝ) - (k : ℝ)) * I| ≤ 3 * ε * I := by
    have hid : (((k₁ + k₂ : ℕ) : ℝ) - (k : ℝ)) * I =
        (regionPop pop (H₁ ∪ H₂) - (k : ℝ) * I) -
          (regionPop pop H₁ - (k₁ : ℝ) * I) -
          (regionPop pop H₂ - (k₂ : ℝ) * I) := by
      rw [hpopAdd, Nat.cast_add]; ring
    rw [hid]
    calc
      |(regionPop pop (H₁ ∪ H₂) - (k : ℝ) * I) - (regionPop pop H₁ - (k₁ : ℝ) * I) -
          (regionPop pop H₂ - (k₂ : ℝ) * I)|
        ≤ |(regionPop pop (H₁ ∪ H₂) - (k : ℝ) * I) - (regionPop pop H₁ - (k₁ : ℝ) * I)| +
            |regionPop pop H₂ - (k₂ : ℝ) * I| := abs_sub _ _
      _ ≤ (|regionPop pop (H₁ ∪ H₂) - (k : ℝ) * I| + |regionPop pop H₁ - (k₁ : ℝ) * I|) +
            |regionPop pop H₂ - (k₂ : ℝ) * I| := by
            linarith [abs_sub (regionPop pop (H₁ ∪ H₂) - (k : ℝ) * I)
              (regionPop pop H₁ - (k₁ : ℝ) * I)]
      _ ≤ (ε * I + ε * I) + ε * I := by linarith
      _ = 3 * ε * I := by ring
  rw [abs_mul, abs_of_pos hI] at htri
  have hlt1 : |((k₁ + k₂ : ℕ) : ℝ) - (k : ℝ)| < 1 := by
    have hle : |((k₁ + k₂ : ℕ) : ℝ) - (k : ℝ)| ≤ 3 * ε :=
      le_of_mul_le_mul_right htri hI
    linarith
  rw [Nat.cast_add] at hlt1
  have hltZ : |(k₁ + k₂ : ℤ) - (k : ℤ)| < 1 := by
    have : ((|(k₁ + k₂ : ℤ) - (k : ℤ)| : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast
      exact hlt1
    exact_mod_cast this
  rw [abs_lt] at hltZ
  omega

/-- **Simplification for `φ = 1` and `ε < 0.25` (Section 4.2, line 400)**: when `φ = 1` and
`ε < 1/4`:
1. Every cut edge `e` admits at most one valid imperfect-balance cut triple `(e, {(H₁, k₁),
   (H₂, k₂)})`.
2. For every valid triple `t` and every `(H, m) ∈ t.parts`, `m = round (pop(H) / I)`.
3. Whenever `popDev pop I U k ≤ ε`, `k = round (pop(U) / I)`, and for any `e ∈ T.edgeSet` whose
   deletion yields `{H₁, H₂}` (`H₁ ≠ H₂`), any `m₁, m₂ ≥ 1` with `popDev pop I Hᵢ mᵢ ≤ ε`
   automatically satisfy `m₁ + m₂ = k`, so `⟨e, {(H₁, m₁), (H₂, m₂)}⟩` is valid without needing to
   pass `k` explicitly. -/
theorem unique_imperfectCutTriple_of_phi_one [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} (hI : 0 < I)
    (hε : ε < 1 / 4) {U : Finset V} {T : SimpleGraph (U : Set V)} {k : ℕ} :
    (∀ t₁ t₂, IsValidImperfectCutTriple pop I ε (fun _ ↦ 1) T k t₁ →
        IsValidImperfectCutTriple pop I ε (fun _ ↦ 1) T k t₂ →
        t₁.edge = t₂.edge → t₁ = t₂) ∧
    (∀ t, IsValidImperfectCutTriple pop I ε (fun _ ↦ 1) T k t →
        ∀ p ∈ t.parts, (p.2 : ℤ) = round (regionPop pop p.1 / I)) ∧
    (popDev pop I U k ≤ ε →
        (k : ℤ) = round (regionPop pop U / I) ∧
        ∀ {e : Sym2 (U : Set V)} {H₁ H₂ : Finset V} {m₁ m₂ : ℕ},
          e ∈ T.edgeSet → liftedComponentPartition T {e} = {H₁, H₂} → H₁ ≠ H₂ →
          1 ≤ m₁ → 1 ≤ m₂ → popDev pop I H₁ m₁ ≤ ε → popDev pop I H₂ m₂ ≤ ε →
          IsValidImperfectCutTriple pop I ε (fun _ ↦ 1) T k ⟨e, {(H₁, m₁), (H₂, m₂)}⟩) := by
  have hhalf : ε < 1 / 2 := by linarith
  have hthird : ε < 1 / 3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht₂ hedge
    obtain ⟨_, H₁, H₂, k₁, k₂, hpart₁, hne₁, hparts₁, _, _, _, hd₁, hd₂⟩ := ht₁
    obtain ⟨_, H₁', H₂', k₁', k₂', hpart₂, _, hparts₂, _, _, _, hd₁', hd₂'⟩ := ht₂
    rw [one_mul] at hd₁ hd₂ hd₁' hd₂'
    have hsetEq : ({H₁, H₂} : Finset (Finset V)) = {H₁', H₂'} := by
      rw [← hpart₁, hedge, hpart₂]
    have hH₁mem : H₁ ∈ ({H₁', H₂'} : Finset (Finset V)) := hsetEq ▸ Finset.mem_insert_self H₁ {H₂}
    have hH₂mem : H₂ ∈ ({H₁', H₂'} : Finset (Finset V)) :=
      hsetEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH₁mem hH₂mem
    refine ImperfectCutTriple.ext hedge ?_
    rw [hparts₁, hparts₂]
    rcases hH₁mem with rfl | rfl
    · have hH₂eq : H₂ = H₂' := hH₂mem.resolve_left hne₁.symm
      subst hH₂eq
      have hk1 := unique_count_of_popDev_le hI hhalf hd₁ hd₁'
      have hk2 := unique_count_of_popDev_le hI hhalf hd₂ hd₂'
      rw [hk1, hk2]
    · have hH₂eq : H₂ = H₁' := hH₂mem.resolve_right hne₁.symm
      subst hH₂eq
      have hk1 := unique_count_of_popDev_le hI hhalf hd₁ hd₂'
      have hk2 := unique_count_of_popDev_le hI hhalf hd₂ hd₁'
      rw [hk1, hk2, Finset.pair_comm]
  · intro t ht p hp
    obtain ⟨_, H₁, H₂, k₁, k₂, _, _, hparts, _, _, _, hd₁, hd₂⟩ := ht
    rw [one_mul] at hd₁ hd₂
    rw [hparts] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact eq_round_of_popDev_le hI hhalf hd₁
    · exact eq_round_of_popDev_le hI hhalf hd₂
  · intro hUdev
    refine ⟨eq_round_of_popDev_le hI hhalf hUdev, ?_⟩
    intro e H₁ H₂ m₁ m₂ he hpart hne hm₁ hm₂ hd₁ hd₂
    have hconn := isConnectedPartition_liftedComponentPartition (G := ⊤)
      (fun _ _ hxy ↦ Subtype.coe_ne_coe.mpr hxy.ne) (T := T) {e}
    rw [hpart] at hconn
    have hdisj : Disjoint H₁ H₂ :=
      hconn.pairwiseDisjoint (by simp) (by simp) hne
    have hunion : H₁ ∪ H₂ = U := by
      have hbi := hconn.biUnion_eq
      rw [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, id_eq] at hbi
      exact hbi
    have hsum : m₁ + m₂ = k :=
      sum_eq_of_popDev_le_third hI hthird hdisj (hunion.symm ▸ hUdev) hd₁ hd₂
    exact ⟨he, H₁, H₂, m₁, m₂, hpart, hne, rfl, hm₁, hm₂, hsum,
      by rwa [one_mul], by rwa [one_mul]⟩

end PhiOneSimplification

/-! ### "Most Balanced" Selection Criterion (Section 4.2, Line 398) -/

section MostBalanced

variable {V : Type*}

/-- The count imbalance `|k₁ - k₂|` of a cut triple `t = (e, {(H₁, k₁), (H₂, k₂)})`, defined
orientation-freely via `(a - b) + (b - a)` on `ℕ`. -/
noncomputable def tripleCountDiff {U : Finset V} (t : ImperfectCutTriple V U) : ℕ :=
  t.parts.sup fun p ↦ t.parts.sup fun q ↦ (p.2 - q.2) + (q.2 - p.2)

/-- Evaluation of `tripleCountDiff` on a two-part triple. -/
theorem tripleCountDiff_pair [DecidableEq V] {U : Finset V} (e : Sym2 (U : Set V))
    (H₁ H₂ : Finset V) (k₁ k₂ : ℕ) :
    tripleCountDiff (⟨e, {(H₁, k₁), (H₂, k₂)}⟩ : ImperfectCutTriple V U) =
      (k₁ - k₂) + (k₂ - k₁) := by
  simp only [tripleCountDiff, Finset.sup_insert, Finset.sup_singleton, Nat.sub_self, add_zero]
  change max (max 0 ((k₁ - k₂) + (k₂ - k₁))) (max ((k₂ - k₁) + (k₁ - k₂)) 0) = _
  omega

/-- The maximum relative population deviation `max(δ₁, δ₂)` of a cut triple. -/
noncomputable def tripleMaxDev (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (t : ImperfectCutTriple V U) : ℝ :=
  if h : t.parts.Nonempty then t.parts.sup' h fun p ↦ popDev pop I p.1 p.2 else 0

/-- Evaluation of `tripleMaxDev` on a two-part triple. -/
theorem tripleMaxDev_pair [DecidableEq V] (pop : V → ℝ) (I : ℝ) {U : Finset V}
    (e : Sym2 (U : Set V)) (H₁ H₂ : Finset V) (k₁ k₂ : ℕ) :
    tripleMaxDev pop I (⟨e, {(H₁, k₁), (H₂, k₂)}⟩ : ImperfectCutTriple V U) =
      max (popDev pop I H₁ k₁) (popDev pop I H₂ k₂) := by
  have hne : ({(H₁, k₁), (H₂, k₂)} : Finset (Finset V × ℕ)).Nonempty := by simp
  rw [tripleMaxDev, dite_eq_left_of_eq_true (eq_true hne)]
  simp [Finset.sup'_insert, Finset.sup'_singleton]

/-- A valid cut triple `t` is *most balanced* (Section 4.2, line 398) if it lexicographically
minimizes `|k₁ - k₂|` (`tripleCountDiff`) and then `max(δ₁, δ₂)` (`tripleMaxDev`) among all valid
triples of `(T, k)`. -/
def IsMostBalancedTriple [DecidableEq V] (pop : V → ℝ) (I ε : ℝ) (φ : ℕ → ℝ)
    {U : Finset V} (T : SimpleGraph (U : Set V)) (k : ℕ)
    (t : ImperfectCutTriple V U) : Prop :=
  IsValidImperfectCutTriple pop I ε φ T k t ∧
  ∀ t', IsValidImperfectCutTriple pop I ε φ T k t' →
    tripleCountDiff t < tripleCountDiff t' ∨
      (tripleCountDiff t = tripleCountDiff t' ∧
        tripleMaxDev pop I t ≤ tripleMaxDev pop I t')

/-- Unfolding characterization of `IsMostBalancedTriple`. -/
theorem isMostBalancedTriple_iff [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    {U : Finset V} {T : SimpleGraph (U : Set V)} {k : ℕ} {t : ImperfectCutTriple V U} :
    IsMostBalancedTriple pop I ε φ T k t ↔
      IsValidImperfectCutTriple pop I ε φ T k t ∧
      ∀ t', IsValidImperfectCutTriple pop I ε φ T k t' →
        tripleCountDiff t < tripleCountDiff t' ∨
          (tripleCountDiff t = tripleCountDiff t' ∧
            tripleMaxDev pop I t ≤ tripleMaxDev pop I t') := by
  rfl

end MostBalanced

/-! ### Algorithm 3 (`alg:imperfect-balance-3`, Section 4.2, Lines 352–396) -/

section Algorithm3

variable {V : Type*}

/-- A (possibly randomized) selection strategy for choosing the "best" valid cut triple
`(e, {(H₁, k₁), (H₂, k₂)})` in Algorithm 3 (`alg:imperfect-balance-3`, line 388). -/
structure ImperfectCutSelector (V : Type*) [DecidableEq V] (pop : V → ℝ) (I ε : ℝ)
    (φ : ℕ → ℝ) where
  /-- Probability distribution over valid imperfect-balance cut triples of `(T, k)`. -/
  choose : ∀ (U : Finset V) (T : SimpleGraph (U : Set V)) (k : ℕ),
    (validImperfectCutTriples pop I ε φ T k).Nonempty → PMF (ImperfectCutTriple V U)
  /-- Only valid cut triples can be selected. -/
  support_subset : ∀ (U : Finset V) (T : SimpleGraph (U : Set V)) (k : ℕ)
    (hne : (validImperfectCutTriples pop I ε φ T k).Nonempty) (t : ImperfectCutTriple V U),
    t ∈ (choose U T k hne).support → t ∈ validImperfectCutTriples pop I ε φ T k

/-- A selector has *full support* (Proposition `P:snow`, line 417) if every valid cut triple has a
strictly positive probability of being chosen. -/
def ImperfectCutSelector.HasFullSupport [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    (sel : ImperfectCutSelector V pop I ε φ) : Prop :=
  ∀ (U : Finset V) (T : SimpleGraph (U : Set V)) (k : ℕ)
    (hne : (validImperfectCutTriples pop I ε φ T k).Nonempty)
    (t : ImperfectCutTriple V U),
    t ∈ validImperfectCutTriples pop I ε φ T k → t ∈ (sel.choose U T k hne).support

/-- Under `HasFullSupport`, every valid cut triple receives strictly positive real probability. -/
theorem ImperfectCutSelector.toReal_pos_of_mem [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    {sel : ImperfectCutSelector V pop I ε φ} (hfull : sel.HasFullSupport)
    {U : Finset V} {T : SimpleGraph (U : Set V)} {k : ℕ}
    (hne : (validImperfectCutTriples pop I ε φ T k).Nonempty)
    {t : ImperfectCutTriple V U} (ht : t ∈ validImperfectCutTriples pop I ε φ T k) :
    0 < (sel.choose U T k hne t).toReal := by
  have hsupp : t ∈ (sel.choose U T k hne).support := hfull U T k hne t ht
  have hne0 : sel.choose U T k hne t ≠ 0 := (PMF.mem_support_iff _ _).mp hsupp
  have hneTop : sel.choose U T k hne t ≠ ⊤ := PMF.apply_ne_top _ _
  exact ENNReal.toReal_pos hne0 hneTop

/-- Canonical full-support selector choosing uniformly among all valid imperfect-balance cut
triples. -/
noncomputable def uniformImperfectCutSelector [DecidableEq V] (pop : V → ℝ) (I ε : ℝ)
    (φ : ℕ → ℝ) : ImperfectCutSelector V pop I ε φ where
  choose U T k hne :=
    Cslib.Probability.PMF.uniformOfFinset (validImperfectCutTriples pop I ε φ T k) hne
  support_subset U T k hne t ht := by
    rwa [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at ht

/-- `uniformImperfectCutSelector` has full support. -/
theorem uniformImperfectCutSelector_hasFullSupport [DecidableEq V] (pop : V → ℝ) (I ε : ℝ)
    (φ : ℕ → ℝ) : (uniformImperfectCutSelector pop I ε φ).HasFullSupport := by
  intro U T k hne t ht
  change t ∈ (Cslib.Probability.PMF.uniformOfFinset
    (validImperfectCutTriples pop I ε φ T k) hne).support
  rwa [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]

/-- Recursive probability that Algorithm 3 (`alg:imperfect-balance-3`,
`GeneratePlan(U, T, k, ε, φ)`) outputs partition `P` of `U` (Section 4.2, lines 375–395). -/
noncomputable def bonsaiImperfectProb [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    (sel : ImperfectCutSelector V pop I ε φ) (G : SimpleGraph V) (U : Finset V)
    (T : SimpleGraph (U : Set V)) (k : ℕ) (P : Finset (Finset V)) : ℝ := by
  classical
  exact if k ≤ 1 then
    if k = 1 ∧ P = {U} then 1 else 0
  else if hne : (validImperfectCutTriples pop I ε φ T k).Nonempty then
    ∑ t ∈ validImperfectCutTriples pop I ε φ T k,
      (sel.choose U T k hne t).toReal *
        if ht : (∀ p ∈ t.parts, p.1 ⊆ U ∧ p.2 < k) ∧
            (∀ D ∈ P, D.Nonempty ∧ ∃ p ∈ t.parts, D ⊆ p.1) then
          ∏ p ∈ t.parts.attach,
            have : 2 * p.1.2 + (if (validImperfectCutTriples pop I ε φ
                (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2).Nonempty then 0 else 1) <
                2 * k + (if (validImperfectCutTriples pop I ε φ T k).Nonempty then 0 else 1) := by
              simp only [hne, ite_true]
              have hlt := (ht.1 p.1 p.2).2
              split_ifs <;> omega
            bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2
              (P.filter fun D ↦ D ⊆ p.1.1)
        else 0
  else if (imperfectSplittableTrees G pop I ε φ U k).card = 0 then
    0
  else
    (∑ T' ∈ (imperfectSplittableTrees G pop I ε φ U k).attach,
      have hne' : (validImperfectCutTriples pop I ε φ T'.1 k).Nonempty :=
        (mem_imperfectSplittableTrees.mp T'.2).2
      have : 2 * k + (if (validImperfectCutTriples pop I ε φ T'.1 k).Nonempty then 0 else 1) <
          2 * k + (if (validImperfectCutTriples pop I ε φ T k).Nonempty then 0 else 1) := by
        simp only [hne', hne, ite_true, ite_false]; omega
      bonsaiImperfectProb sel G U T'.1 k P) /
        ((imperfectSplittableTrees G pop I ε φ U k).card : ℝ)
termination_by 2 * k + (if (validImperfectCutTriples pop I ε φ T k).Nonempty then 0 else 1)

/-- Top-level probability that Algorithm 3 (`alg:imperfect-balance-3`, lines 368–371) outputs the
partition `P` of `G`: sample an initial uniform spanning tree `T` of `G` and call
`GeneratePlan(G, T, k, ε, φ)`. -/
noncomputable def bonsaiImperfectTopProb [Fintype V] [DecidableEq V] {pop : V → ℝ} {k : ℕ}
    {ε : ℝ} {φ : ℕ → ℝ} (sel : ImperfectCutSelector V pop (idealPop pop k) ε φ)
    (G : SimpleGraph V) (P : Finset (Finset V)) : ℝ :=
  if spanningTreeCount G = 0 then 0
  else
    (∑ T ∈ inducedSpanningTrees G Finset.univ,
      bonsaiImperfectProb sel G Finset.univ T k P) /
        (inducedSpanningTreeCount G Finset.univ : ℝ)

/-- Every recursive probability of Algorithm 3 is nonnegative. -/
theorem bonsaiImperfectProb_nonneg [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    (sel : ImperfectCutSelector V pop I ε φ) (G : SimpleGraph V) :
    ∀ (n : ℕ) (U : Finset V) (T : SimpleGraph (U : Set V)) (k : ℕ) (P : Finset (Finset V)),
      2 * k + (if (validImperfectCutTriples pop I ε φ T k).Nonempty then 0 else 1) = n →
      0 ≤ bonsaiImperfectProb sel G U T k P := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U T k P hn
    rw [bonsaiImperfectProb]
    by_cases hk : k ≤ 1
    · simp only [hk, ite_true]; split_ifs <;> norm_num
    · simp only [hk, ite_false]
      by_cases hne : (validImperfectCutTriples pop I ε φ T k).Nonempty
      · simp only [hne, dite_true]
        refine Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        split_ifs with ht
        · refine Finset.prod_nonneg fun p _ ↦ ?_
          have hlt : 2 * p.1.2 + (if (validImperfectCutTriples pop I ε φ
              (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2).Nonempty then 0 else 1) < n := by
            rw [← hn]; simp only [hne, ite_true]; have := (ht.1 p.1 p.2).2; split_ifs <;> omega
          exact ih _ hlt _ _ _ _ rfl
        · exact le_rfl
      · simp only [hne, dite_false]
        by_cases hzero : (imperfectSplittableTrees G pop I ε φ U k).card = 0
        · simp only [hzero, ite_true]; exact le_rfl
        · simp only [hzero, ite_false]
          refine div_nonneg (Finset.sum_nonneg fun T' _ ↦ ?_) (Nat.cast_nonneg _)
          have hne' := (mem_imperfectSplittableTrees.mp T'.2).2
          have hlt : 2 * k + (if (validImperfectCutTriples pop I ε φ T'.1 k).Nonempty
              then 0 else 1) < n := by
            rw [← hn]; simp only [hne', hne, ite_true, ite_false]; omega
          exact ih _ hlt _ _ _ _ rfl

/-- Convenience wrapper for nonnegativity of `bonsaiImperfectProb`. -/
theorem bonsaiImperfectProb_nonneg' [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    (sel : ImperfectCutSelector V pop I ε φ) (G : SimpleGraph V) (U : Finset V)
    (T : SimpleGraph (U : Set V)) (k : ℕ) (P : Finset (Finset V)) :
    0 ≤ bonsaiImperfectProb sel G U T k P :=
  bonsaiImperfectProb_nonneg sel G _ U T k P rfl

/-- Top-level probabilities of Algorithm 3 are nonnegative. -/
theorem bonsaiImperfectTopProb_nonneg [Fintype V] [DecidableEq V] {pop : V → ℝ} {k : ℕ}
    {ε : ℝ} {φ : ℕ → ℝ} (sel : ImperfectCutSelector V pop (idealPop pop k) ε φ)
    (G : SimpleGraph V) (P : Finset (Finset V)) :
    0 ≤ bonsaiImperfectTopProb sel G P := by
  rw [bonsaiImperfectTopProb]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun T _ ↦ bonsaiImperfectProb_nonneg' sel G _ T k P)
      (Nat.cast_nonneg _)

/-- Base case `k = 1` of `bonsaiImperfectProb`. -/
theorem bonsaiImperfectProb_one [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} {φ : ℕ → ℝ}
    (sel : ImperfectCutSelector V pop I ε φ) (G : SimpleGraph V) (U : Finset V)
    (T : SimpleGraph (U : Set V)) (P : Finset (Finset V)) :
    bonsaiImperfectProb sel G U T 1 P = if P = {U} then 1 else 0 := by
  rw [bonsaiImperfectProb]
  simp

private lemma bonsaiImperfectProb_pos_spec [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ}
    {I ε : ℝ} {φ : ℕ → ℝ} (hφ1 : φ 1 = 1) (sel : ImperfectCutSelector V pop I ε φ) :
    ∀ (n : ℕ) (U : Finset V) (T : SimpleGraph (U : Set V)) (k : ℕ) (P : Finset (Finset V)),
      2 * k + (if (validImperfectCutTriples pop I ε φ T k).Nonempty then 0 else 1) = n →
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T →
      0 < bonsaiImperfectProb sel G U T k P →
      IsConnectedPartition G U P ∧ P.card = k ∧
        (2 ≤ k → ∀ D ∈ P, popDev pop I D 1 ≤ ε) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U T k P hn hT hpos
    rw [bonsaiImperfectProb] at hpos
    by_cases hk : k ≤ 1
    · simp only [hk, ite_true] at hpos
      have hcond : k = 1 ∧ P = {U} := by
        by_contra h
        simp only [h, ite_false] at hpos
        exact lt_irrefl _ hpos
      rcases hcond with ⟨rfl, rfl⟩
      have hUconn : (G.induce (U : Set V)).Connected := hT.2.connected.mono hT.1
      exact ⟨isConnectedPartition_singleton hUconn, Finset.card_singleton U, fun h2 ↦ by omega⟩
    · simp only [hk, ite_false] at hpos
      by_cases hne : (validImperfectCutTriples pop I ε φ T k).Nonempty
      · simp only [hne, dite_true] at hpos
        have hex : ∃ t ∈ validImperfectCutTriples pop I ε φ T k,
            0 < (sel.choose U T k hne t).toReal *
              if ht : (∀ p ∈ t.parts, p.1 ⊆ U ∧ p.2 < k) ∧
                  (∀ D ∈ P, D.Nonempty ∧ ∃ p ∈ t.parts, D ⊆ p.1) then
                ∏ p ∈ t.parts.attach,
                  bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2
                    (P.filter fun D ↦ D ⊆ p.1.1)
              else 0 := by
          by_contra hall
          push Not at hall
          have hle : (∑ t ∈ validImperfectCutTriples pop I ε φ T k,
              (sel.choose U T k hne t).toReal *
                if ht : (∀ p ∈ t.parts, p.1 ⊆ U ∧ p.2 < k) ∧
                    (∀ D ∈ P, D.Nonempty ∧ ∃ p ∈ t.parts, D ⊆ p.1) then
                  ∏ p ∈ t.parts.attach,
                    bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2
                      (P.filter fun D ↦ D ⊆ p.1.1)
                else 0) ≤ 0 := Finset.sum_nonpos hall
          linarith
        obtain ⟨t, htMem, htPos⟩ := hex
        have hvalid := mem_validImperfectCutTriples.mp htMem
        obtain ⟨he, H₁, H₂, k₁, k₂, hpart, hneH, hparts, hk₁, hk₂, hksum, hd₁, hd₂⟩ := hvalid
        have hQconn : IsConnectedPartition G U {H₁, H₂} := by
          rw [← hpart]
          exact isConnectedPartition_liftedComponentPartition hT.1 {t.edge}
        have hcond : (∀ p ∈ t.parts, p.1 ⊆ U ∧ p.2 < k) ∧
            (∀ D ∈ P, D.Nonempty ∧ ∃ p ∈ t.parts, D ⊆ p.1) := by
          by_contra hnot
          rw [dite_eq_right_of_eq_false (eq_false hnot), mul_zero] at htPos
          exact lt_irrefl _ htPos
        rw [dite_eq_left_of_eq_true (eq_true hcond)] at htPos
        have hprodPos : 0 < ∏ p ∈ t.parts.attach,
            bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (hcond.1 p.1 p.2).1 T) p.1.2
              (P.filter fun D ↦ D ⊆ p.1.1) := by
          by_contra hle
          push Not at hle
          have hnn : 0 ≤ (sel.choose U T k hne t).toReal := ENNReal.toReal_nonneg
          linarith [mul_nonpos_of_nonneg_of_nonpos hnn hle]
        have hmem1 : (H₁, k₁) ∈ t.parts := by rw [hparts]; simp
        have hmem2 : (H₂, k₂) ∈ t.parts := by rw [hparts]; simp
        have hnePair : (H₁, k₁) ≠ (H₂, k₂) := fun h ↦ hneH (congrArg Prod.fst h)
        have hsub1 : H₁ ⊆ U := hQconn.subset_of_mem (by simp)
        have hsub2 : H₂ ⊆ U := hQconn.subset_of_mem (by simp)
        have hT1 : (G.induce (H₁ : Set V)).IsSpanningTree (restrictTreeToPart hsub1 T) :=
          isSpanningTree_restrictTreeToPart hT (by rw [hpart]; simp) hsub1
        have hT2 : (G.induce (H₂ : Set V)).IsSpanningTree (restrictTreeToPart hsub2 T) :=
          isSpanningTree_restrictTreeToPart hT (by rw [hpart]; simp) hsub2
        have hfactorPos : ∀ p : t.parts,
            0 < bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (hcond.1 p.1 p.2).1 T) p.1.2
              (P.filter fun D ↦ D ⊆ p.1.1) := by
          intro p
          by_contra hle
          have hzero : bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (hcond.1 p.1 p.2).1 T)
              p.1.2 (P.filter fun D ↦ D ⊆ p.1.1) = 0 :=
            le_antisymm (not_lt.mp hle) (bonsaiImperfectProb_nonneg' sel G _ _ _ _)
          have h0 := Finset.prod_eq_zero
            (f := fun q : t.parts ↦ bonsaiImperfectProb sel G q.1.1
              (restrictTreeToPart (hcond.1 q.1 q.2).1 T) q.1.2 (P.filter fun D ↦ D ⊆ q.1.1))
            (Finset.mem_attach t.parts p) hzero
          linarith
        have h1Pos := hfactorPos ⟨(H₁, k₁), hmem1⟩
        have h2Pos := hfactorPos ⟨(H₂, k₂), hmem2⟩
        have hlt1 : 2 * k₁ + (if (validImperfectCutTriples pop I ε φ
            (restrictTreeToPart hsub1 T) k₁).Nonempty then 0 else 1) < n := by
          rw [← hn]; simp only [hne, ite_true]; split_ifs <;> omega
        have hlt2 : 2 * k₂ + (if (validImperfectCutTriples pop I ε φ
            (restrictTreeToPart hsub2 T) k₂).Nonempty then 0 else 1) < n := by
          rw [← hn]; simp only [hne, ite_true]; split_ifs <;> omega
        obtain ⟨hP1conn, hP1card, hP1dev⟩ := ih _ hlt1 H₁ _ k₁ _ rfl hT1 h1Pos
        obtain ⟨hP2conn, hP2card, hP2dev⟩ := ih _ hlt2 H₂ _ k₂ _ rfl hT2 h2Pos
        have hdisjH : Disjoint H₁ H₂ := hQconn.pairwiseDisjoint (by simp) (by simp) hneH
        have hunionH : H₁ ∪ H₂ = U := by
          have hbi := hQconn.biUnion_eq
          rw [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, id_eq] at hbi
          exact hbi
        have hdisjP : Disjoint (P.filter fun D ↦ D ⊆ H₁) (P.filter fun D ↦ D ⊆ H₂) := by
          rw [Finset.disjoint_left]
          intro D hD1 hD2
          obtain ⟨hDP, hDH1⟩ := Finset.mem_filter.mp hD1
          obtain ⟨_, hDH2⟩ := Finset.mem_filter.mp hD2
          obtain ⟨v, hvD⟩ := (hcond.2 D hDP).1
          exact Finset.disjoint_left.mp hdisjH (hDH1 hvD) (hDH2 hvD)
        have hunionP : (P.filter fun D ↦ D ⊆ H₁) ∪ (P.filter fun D ↦ D ⊆ H₂) = P := by
          ext D
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hDP, _⟩ | ⟨hDP, _⟩) <;> exact hDP
          · intro hDP
            obtain ⟨_, p, hp, hDp⟩ := hcond.2 D hDP
            rw [hparts] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact Or.inl ⟨hDP, hDp⟩
            · exact Or.inr ⟨hDP, hDp⟩
        have hconnU : IsConnectedPartition G U P := by
          refine ⟨fun D hD ↦ (hcond.2 D hD).1, ?_, ?_, ?_⟩
          · intro A hA B hB hneAB
            rw [← hunionP, Finset.coe_union, Set.mem_union] at hA hB
            rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
            · exact hP1conn.pairwiseDisjoint hA1 hB1 hneAB
            · exact hdisjH.mono (Finset.mem_filter.mp hA1).2 (Finset.mem_filter.mp hB2).2
            · exact hdisjH.symm.mono (Finset.mem_filter.mp hA2).2 (Finset.mem_filter.mp hB1).2
            · exact hP2conn.pairwiseDisjoint hA2 hB2 hneAB
          · rw [← hunionP]
            ext v
            have h1 : (∃ D ∈ {D ∈ P | D ⊆ H₁}, v ∈ D) ↔ v ∈ H₁ := by
              simpa [Finset.mem_biUnion] using Finset.ext_iff.mp hP1conn.biUnion_eq v
            have h2 : (∃ D ∈ {D ∈ P | D ⊆ H₂}, v ∈ D) ↔ v ∈ H₂ := by
              simpa [Finset.mem_biUnion] using Finset.ext_iff.mp hP2conn.biUnion_eq v
            simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
            rw [← hunionH, Finset.mem_union, ← h1, ← h2]
            exact ⟨fun ⟨D, hD, hv⟩ ↦ hD.imp (fun h ↦ ⟨D, h, hv⟩) (fun h ↦ ⟨D, h, hv⟩),
              fun h ↦ h.elim (fun ⟨D, h, hv⟩ ↦ ⟨D, Or.inl h, hv⟩)
                (fun ⟨D, h, hv⟩ ↦ ⟨D, Or.inr h, hv⟩)⟩
          · intro D hD
            rw [← hunionP, Finset.mem_union] at hD
            rcases hD with hD1 | hD2
            · exact hP1conn.connected D hD1
            · exact hP2conn.connected D hD2
        have hcardU : P.card = k := by
          rw [← hunionP, Finset.card_union_of_disjoint hdisjP, hP1card, hP2card, hksum]
        refine ⟨hconnU, hcardU, fun _ D hDP ↦ ?_⟩
        rw [← hunionP, Finset.mem_union] at hDP
        rcases hDP with hD1 | hD2
        · by_cases hk1gt : 2 ≤ k₁
          · exact hP1dev hk1gt D hD1
          · have hk1eq : k₁ = 1 := by omega
            subst hk1eq
            rw [bonsaiImperfectProb_one] at h1Pos
            have hP1eq : P.filter (fun D ↦ D ⊆ H₁) = {H₁} := by
              by_contra hne1; simp only [hne1, ite_false] at h1Pos; exact lt_irrefl _ h1Pos
            rw [hP1eq, Finset.mem_singleton] at hD1
            subst hD1
            rwa [hφ1, one_mul] at hd₁
        · by_cases hk2gt : 2 ≤ k₂
          · exact hP2dev hk2gt D hD2
          · have hk2eq : k₂ = 1 := by omega
            subst hk2eq
            rw [bonsaiImperfectProb_one] at h2Pos
            have hP2eq : P.filter (fun D ↦ D ⊆ H₂) = {H₂} := by
              by_contra hne2; simp only [hne2, ite_false] at h2Pos; exact lt_irrefl _ h2Pos
            rw [hP2eq, Finset.mem_singleton] at hD2
            subst hD2
            rwa [hφ1, one_mul] at hd₂
      · simp only [hne, dite_false] at hpos
        by_cases hzero : (imperfectSplittableTrees G pop I ε φ U k).card = 0
        · simp only [hzero, ite_true] at hpos; exact False.elim (lt_irrefl _ hpos)
        · simp only [hzero, ite_false] at hpos
          have hsumPos : 0 < ∑ T' ∈ (imperfectSplittableTrees G pop I ε φ U k).attach,
              bonsaiImperfectProb sel G U T'.1 k P := by
            have hcardPos : (0 : ℝ) < ((imperfectSplittableTrees G pop I ε φ U k).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
            exact (div_pos_iff_of_pos_right hcardPos).mp hpos
          have hex : ∃ T' ∈ (imperfectSplittableTrees G pop I ε φ U k).attach,
              0 < bonsaiImperfectProb sel G U T'.1 k P := by
            by_contra hall
            push Not at hall
            linarith [Finset.sum_nonpos hall]
          obtain ⟨T', _, hT'pos⟩ := hex
          have hT'mem := mem_imperfectSplittableTrees.mp T'.2
          have hlt' : 2 * k + (if (validImperfectCutTriples pop I ε φ T'.1 k).Nonempty
              then 0 else 1) < n := by
            rw [← hn]; simp only [hT'mem.2, hne, ite_true, ite_false]; omega
          exact ih _ hlt' U T'.1 k P rfl hT'mem.1 hT'pos

/-- **Output Soundness of Algorithm 3 (`alg:imperfect-balance-3`, line 360)**: whenever `G` is
connected, node populations are positive, `k ≥ 1`, `0 ≤ ε`, and `φ` is a tolerance multiplier
(so `φ 1 = 1`), every partition `P` generated with positive probability by Algorithm 3 is a valid
balanced `k`-district plan. -/
theorem bonsaiImperfectTopProb_pos_isBalancedPlan [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} (hpop : ∀ v, 0 < pop v) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : ℕ → ℝ} (hφ : IsToleranceMultiplier φ)
    (sel : ImperfectCutSelector V pop (idealPop pop k) ε φ) {P : Finset (Finset V)}
    (hpos : 0 < bonsaiImperfectTopProb sel G P) :
    IsBalancedPlan G pop k ε P := by
  rw [bonsaiImperfectTopProb] at hpos
  by_cases hST : spanningTreeCount G = 0
  · simp only [hST, ite_true] at hpos; exact False.elim (lt_irrefl _ hpos)
  · simp only [hST, ite_false] at hpos
    have hGconn : G.Connected := by
      rw [spanningTreeCount_eq_card] at hST
      exact spanningTrees_nonempty_iff.mp (Finset.card_pos.mp (Nat.pos_of_ne_zero hST))
    have : Nonempty V := hGconn.nonempty
    have hI : 0 < idealPop pop k := idealPop_pos hpop hk
    have hUconn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
      rw [← liftToUniv_eq_induce]; exact (liftToUnivIso G).connected_iff.mp hGconn
    have hIndPos : (0 : ℝ) < (inducedSpanningTreeCount G Finset.univ : ℝ) :=
      Nat.cast_pos.mpr (inducedSpanningTreeCount_pos hUconn)
    have hsumPos : 0 < ∑ T ∈ inducedSpanningTrees G Finset.univ,
        bonsaiImperfectProb sel G Finset.univ T k P :=
      (div_pos_iff_of_pos_right hIndPos).mp hpos
    have hex : ∃ T ∈ inducedSpanningTrees G Finset.univ,
        0 < bonsaiImperfectProb sel G Finset.univ T k P := by
      by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
    obtain ⟨T, hT, hTpos⟩ := hex
    obtain ⟨hconn, hcard, hdev⟩ :=
      bonsaiImperfectProb_pos_spec hφ.apply_one sel _ Finset.univ T k P rfl
        (mem_inducedSpanningTrees.mp hT) hTpos
    refine ⟨hconn, hcard, fun D hD ↦ ?_⟩
    by_cases hk2 : 2 ≤ k
    · exact (popDev_le_iff hI D 1 ε).mp (hdev hk2 D hD) |> fun h ↦ by simpa using h
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [bonsaiImperfectProb_one] at hTpos
      have hPeq : P = {Finset.univ} := by
        by_contra hne; simp only [hne, ite_false] at hTpos; exact lt_irrefl _ hTpos
      rw [hPeq, Finset.mem_singleton] at hD
      subst hD
      have htot := mul_idealPop_eq_total pop (k := 1) (by omega)
      simp only [Nat.cast_one, one_mul] at htot
      rw [← htot, sub_self, abs_zero]
      exact mul_nonneg hε hI.le

end Algorithm3

/-! ### Binary Splitting Orders and Proposition `P:snow` (Section 4.2, Lines 416–426) -/

section PropositionSnow

variable {V : Type*}

/-- A binary splitting order of a district plan (Section 4.2, line 421): each leaf is a single
district `D`, and each internal node splits a connected multi-district `H = H₁ ∪ H₂` into two
disjoint nonempty connected sub-multi-districts. -/
inductive BinarySplittingTree (V : Type*) where
  /-- Base leaf corresponding to a single district `D`. -/
  | leaf (D : Finset V) : BinarySplittingTree V
  /-- Internal split combining two disjoint sub-orders. -/
  | split (left right : BinarySplittingTree V) : BinarySplittingTree V

/-- The set of leaf districts of a `BinarySplittingTree`. -/
def BinarySplittingTree.districts [DecidableEq V] : BinarySplittingTree V → Finset (Finset V)
  | .leaf D => {D}
  | .split L R => L.districts ∪ R.districts

/-- The union of all vertices appearing in a `BinarySplittingTree`. -/
def BinarySplittingTree.verts [DecidableEq V] : BinarySplittingTree V → Finset V
  | .leaf D => D
  | .split L R => L.verts ∪ R.verts

/-- A `BinarySplittingTree` is *valid* in `G` if every leaf is nonempty and connected, and every
internal split joins two vertex-disjoint valid subtrees whose union induces a connected subgraph
of `G`. -/
def BinarySplittingTree.IsValid [DecidableEq V] (G : SimpleGraph V) :
    BinarySplittingTree V → Prop
  | .leaf D => D.Nonempty ∧ (G.induce (D : Set V)).Connected
  | .split L R => L.IsValid G ∧ R.IsValid G ∧ Disjoint L.verts R.verts ∧
      (G.induce ((L.verts ∪ R.verts : Finset V) : Set V)).Connected

/-- Every valid `BinarySplittingTree` has nonempty vertex set. -/
theorem BinarySplittingTree.IsValid.verts_nonempty [DecidableEq V] {G : SimpleGraph V}
    {B : BinarySplittingTree V} (hB : B.IsValid G) : B.verts.Nonempty := by
  induction B with
  | leaf D => exact hB.1
  | split L R ihL _ => exact (ihL hB.1).mono Finset.subset_union_left

/-- The vertex set of any valid `BinarySplittingTree` is the `biUnion` of its leaf districts. -/
theorem BinarySplittingTree.IsValid.biUnion_districts [DecidableEq V] {G : SimpleGraph V}
    {B : BinarySplittingTree V} (hB : B.IsValid G) :
    B.districts.biUnion id = B.verts := by
  induction B with
  | leaf D => simp [BinarySplittingTree.districts, BinarySplittingTree.verts]
  | split L R ihL ihR =>
    dsimp only [BinarySplittingTree.districts, BinarySplittingTree.verts]
    rw [← ihL hB.1, ← ihR hB.2.1]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨D, hDL | hDR, hv⟩
      · exact Or.inl ⟨D, hDL, hv⟩
      · exact Or.inr ⟨D, hDR, hv⟩
    · rintro (⟨D, hDL, hv⟩ | ⟨D, hDR, hv⟩)
      · exact ⟨D, Or.inl hDL, hv⟩
      · exact ⟨D, Or.inr hDR, hv⟩

/-- The leaf districts of a valid `BinarySplittingTree` are nonempty and pairwise disjoint, and
form a connected partition of `B.verts`. -/
theorem BinarySplittingTree.IsValid.isConnectedPartition [DecidableEq V] {G : SimpleGraph V}
    {B : BinarySplittingTree V} (hB : B.IsValid G) :
    IsConnectedPartition G B.verts B.districts := by
  induction B with
  | leaf D =>
    exact isConnectedPartition_singleton hB.2
  | split L R ihL ihR =>
    have hL := ihL hB.1
    have hR := ihR hB.2.1
    refine ⟨?_, ?_, hB.biUnion_districts, ?_⟩
    · intro D hD
      rcases Finset.mem_union.mp hD with hDL | hDR
      · exact hL.nonempty D hDL
      · exact hR.nonempty D hDR
    · intro A hA B' hB' hne
      change A ∈ ((L.districts ∪ R.districts : Finset (Finset V)) : Set (Finset V)) at hA
      change B' ∈ ((L.districts ∪ R.districts : Finset (Finset V)) : Set (Finset V)) at hB'
      rw [Finset.coe_union, Set.mem_union] at hA hB'
      rcases hA with hAL | hAR <;> rcases hB' with hBL | hBR
      · exact hL.pairwiseDisjoint hAL hBL hne
      · exact hB.2.2.1.mono (hL.subset_of_mem hAL) (hR.subset_of_mem hBR)
      · exact hB.2.2.1.symm.mono (hR.subset_of_mem hAR) (hL.subset_of_mem hBL)
      · exact hR.pairwiseDisjoint hAR hBR hne
    · intro D hD
      rcases Finset.mem_union.mp hD with hDL | hDR
      · exact hL.connected D hDL
      · exact hR.connected D hDR

/-- The leaf districts of the left and right children of a valid split are disjoint. -/
theorem BinarySplittingTree.IsValid.disjoint_districts [DecidableEq V] {G : SimpleGraph V}
    {L R : BinarySplittingTree V} (h : (BinarySplittingTree.split L R).IsValid G) :
    Disjoint L.districts R.districts := by
  have hL := h.1.isConnectedPartition
  have hR := h.2.1.isConnectedPartition
  rw [Finset.disjoint_left]
  intro D hDL hDR
  obtain ⟨v, hv⟩ := hL.nonempty D hDL
  exact Finset.disjoint_left.mp h.2.2.1 (hL.subset_of_mem hDL hv) (hR.subset_of_mem hDR hv)

/-- Every valid `BinarySplittingTree` has at least one leaf district. -/
theorem BinarySplittingTree.IsValid.districts_nonempty [DecidableEq V] {G : SimpleGraph V}
    {B : BinarySplittingTree V} (hB : B.IsValid G) : B.districts.Nonempty := by
  induction B with
  | leaf D => exact Finset.singleton_nonempty D
  | split L R ihL _ => exact (ihL hB.1).mono Finset.subset_union_left

private lemma exists_binarySplittingTree_of_tree_cut [DecidableEq V] {G : SimpleGraph V} :
    ∀ (m : ℕ) (U : Finset V) (T : SimpleGraph (U : Set V)) (S : Finset (Sym2 (U : Set V))),
      S.card = m →
      SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T →
      (S : Set (Sym2 (U : Set V))) ⊆ T.edgeSet →
      ∃ B : BinarySplittingTree V,
        B.IsValid G ∧ B.verts = U ∧ B.districts = liftedComponentPartition T (S : Set _) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U T S hSm hT hST
    by_cases hS : S = ∅
    · subst hS
      have hconn := isConnectedPartition_liftedComponentPartition hT.1 (∅ : Set _)
      have hcard1 : (liftedComponentPartition T (∅ : Set _)).card = 1 := by
        have hc := card_liftedComponentPartition_eq_card_add_one hT.2
          (S := (∅ : Finset _)) (by simp)
        simpa using hc
      obtain ⟨D, hDeq⟩ := Finset.card_eq_one.mp hcard1
      have hDU : D = U := by
        have hbi := hconn.biUnion_eq
        rw [hDeq, Finset.singleton_biUnion, id_eq] at hbi
        exact hbi
      have hUconn : (G.induce (U : Set V)).Connected := hT.2.connected.mono hT.1
      have hUne : U.Nonempty := by obtain ⟨⟨v, hv⟩⟩ := hUconn.nonempty; exact ⟨v, hv⟩
      refine ⟨BinarySplittingTree.leaf U, ⟨hUne, hUconn⟩, rfl, ?_⟩
      simp [BinarySplittingTree.districts, hDeq, hDU]
    · obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have heT : e ∈ T.edgeSet := hST heS
      have hQconn : IsConnectedPartition G U (liftedComponentPartition T {e}) :=
        isConnectedPartition_liftedComponentPartition hT.1 {e}
      have hQcard : (liftedComponentPartition T {e}).card = 2 := by
        have hc := card_liftedComponentPartition_eq_card_add_one hT.2
          (S := {e}) (by simpa using heT)
        simpa using hc
      obtain ⟨U₁, U₂, hneU, hQeq⟩ := Finset.card_eq_two.mp hQcard
      have hU₁mem : U₁ ∈ liftedComponentPartition T {e} := by rw [hQeq]; simp
      have hU₂mem : U₂ ∈ liftedComponentPartition T {e} := by rw [hQeq]; simp
      have hsub1 : U₁ ⊆ U := hQconn.subset_of_mem hU₁mem
      have hsub2 : U₂ ⊆ U := hQconn.subset_of_mem hU₂mem
      have hdisjU : Disjoint U₁ U₂ := hQconn.pairwiseDisjoint hU₁mem hU₂mem hneU
      have hunionU : U₁ ∪ U₂ = U := by
        have hbi := hQconn.biUnion_eq
        rw [hQeq, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, id_eq] at hbi
        exact hbi
      set T₁ := restrictTreeToPart hsub1 T
      set T₂ := restrictTreeToPart hsub2 T
      have hT1 : SimpleGraph.IsSpanningTree (G.induce (U₁ : Set V)) T₁ :=
        isSpanningTree_restrictTreeToPart hT hU₁mem hsub1
      have hT2 : SimpleGraph.IsSpanningTree (G.induce (U₂ : Set V)) T₂ :=
        isSpanningTree_restrictTreeToPart hT hU₂mem hsub2
      -- Partition `S \ {e}` into cut edges inside `U₁` and cut edges inside `U₂`.
      let lift1 : Sym2 (U₁ : Set V) → Sym2 (U : Set V) :=
        Sym2.map fun x ↦ ⟨x.1, hsub1 x.2⟩
      let lift2 : Sym2 (U₂ : Set V) → Sym2 (U : Set V) :=
        Sym2.map fun x ↦ ⟨x.1, hsub2 x.2⟩
      have hlift1_inj : Function.Injective lift1 :=
        Sym2.map.injective fun _ _ h ↦ Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h)
      have hlift2_inj : Function.Injective lift2 :=
        Sym2.map.injective fun _ _ h ↦ Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h)
      let S₁ : Finset (Sym2 (U₁ : Set V)) := T₁.edgeFinset.filter fun f ↦ lift1 f ∈ S.erase e
      let S₂ : Finset (Sym2 (U₂ : Set V)) := T₂.edgeFinset.filter fun f ↦ lift2 f ∈ S.erase e
      have hS1sub : (S₁ : Set _) ⊆ T₁.edgeSet :=
        fun _ hf ↦ SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hf).1
      have hS2sub : (S₂ : Set _) ⊆ T₂.edgeSet :=
        fun _ hf ↦ SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hf).1
      have hS1card : S₁.card < m := by
        have himg : S₁.image lift1 ⊆ S.erase e := by
          intro x hx
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hf).2
        have hle := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ hlift1_inj, Finset.card_erase_of_mem heS] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
        omega
      have hS2card : S₂.card < m := by
        have himg : S₂.image lift2 ⊆ S.erase e := by
          intro x hx
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hf).2
        have hle := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ hlift2_inj, Finset.card_erase_of_mem heS] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
        omega
      obtain ⟨B₁, hB₁v, hB₁verts, hB₁dist⟩ := ih S₁.card hS1card U₁ T₁ S₁ rfl hT1 hS1sub
      obtain ⟨B₂, hB₂v, hB₂verts, hB₂dist⟩ := ih S₂.card hS2card U₂ T₂ S₂ rfl hT2 hS2sub
      -- Show `liftedComponentPartition T S` decomposes across `T₁` and `T₂`.
      have hpartEq : ∀ {W : Finset V} (hWU : W ⊆ U) (hWmem : W ∈ liftedComponentPartition T {e}),
          let TW := restrictTreeToPart hWU T
          let liftW : Sym2 (W : Set V) → Sym2 (U : Set V) := Sym2.map fun x ↦ ⟨x.1, hWU x.2⟩
          let SW : Finset (Sym2 (W : Set V)) := TW.edgeFinset.filter fun f ↦ liftW f ∈ S.erase e
          ∀ D : Finset V, D ∈ liftedComponentPartition TW (SW : Set _) ↔
            D ∈ liftedComponentPartition T (S : Set _) ∧ D ⊆ W := by
        intro W hWU hWmem TW liftW SW D
        have hreach : ∀ x y : (W : Set V),
            (TW.deleteEdges (SW : Set _)).Reachable x y ↔
              (T.deleteEdges (S : Set _)).Reachable ⟨x.1, hWU x.2⟩ ⟨y.1, hWU y.2⟩ := by
          intro x y
          constructor
          · rintro ⟨w⟩
            let f : TW.deleteEdges (SW : Set _) →g T.deleteEdges (S : Set _) :=
              { toFun := fun z ↦ ⟨z.1, hWU z.2⟩
                map_rel' := fun {a b} hab ↦ by
                  rw [SimpleGraph.deleteEdges_adj] at hab ⊢
                  have habT : T.Adj ⟨a.1, hWU a.2⟩ ⟨b.1, hWU b.2⟩ :=
                    (restrictTreeToPart_adj hWU T a b).mp hab.1
                  refine ⟨habT, fun hmemS ↦ hab.2 ?_⟩
                  have hne_e : s(⟨a.1, hWU a.2⟩, ⟨b.1, hWU b.2⟩) ≠ e := by
                    intro hEq
                    have hneC := not_mem_same_component_of_mem_deleteEdges hT.2 habT
                      (Set.mem_singleton_iff.mpr hEq)
                    obtain ⟨cW, hcW⟩ := mem_liftedComponentPartition.mp hWmem
                    have haC : (T.deleteEdges {e}).connectedComponentMk ⟨a.1, hWU a.2⟩ = cW := by
                      have haImg : a.1 ∈ (componentFinset (T.deleteEdges {e}) cW).image
                          Subtype.val := by rw [hcW]; exact a.2
                      obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp haImg
                      exact (Subtype.ext hzEq : z = ⟨a.1, hWU a.2⟩) ▸ mem_componentFinset.mp hz
                    have hbC : (T.deleteEdges {e}).connectedComponentMk ⟨b.1, hWU b.2⟩ = cW := by
                      have hbImg : b.1 ∈ (componentFinset (T.deleteEdges {e}) cW).image
                          Subtype.val := by rw [hcW]; exact b.2
                      obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hbImg
                      exact (Subtype.ext hzEq : z = ⟨b.1, hWU b.2⟩) ▸ mem_componentFinset.mp hz
                    exact hneC (haC.trans hbC.symm)
                  exact Finset.mem_filter.mpr
                    ⟨SimpleGraph.mem_edgeFinset.mpr hab.1, Finset.mem_erase.mpr ⟨hne_e, hmemS⟩⟩ }
            exact ⟨(w.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
          · rintro ⟨w⟩
            have hwW : ∀ z ∈ w.support, z.1 ∈ W := by
              intro z hz
              have hrS : (T.deleteEdges (S : Set _)).Reachable ⟨x.1, hWU x.2⟩ z :=
                (w.takeUntil z hz).reachable
              have hrE : (T.deleteEdges {e}).Reachable ⟨x.1, hWU x.2⟩ z :=
                hrS.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heS))
              obtain ⟨cW, hcW⟩ := mem_liftedComponentPartition.mp hWmem
              have hxImg : x.1 ∈ (componentFinset (T.deleteEdges {e}) cW).image Subtype.val := by
                rw [hcW]; exact x.2
              obtain ⟨x', hx', hxEq⟩ := Finset.mem_image.mp hxImg
              have hxC : (T.deleteEdges {e}).connectedComponentMk ⟨x.1, hWU x.2⟩ = cW :=
                (Subtype.ext hxEq : x' = ⟨x.1, hWU x.2⟩) ▸ mem_componentFinset.mp hx'
              rw [← hcW]
              exact Finset.mem_image.mpr
                ⟨z, mem_componentFinset.mpr
                  ((SimpleGraph.ConnectedComponent.sound hrE.symm).trans hxC), rfl⟩
            suffices ∀ {a b : (U : Set V)} (p : (T.deleteEdges (S : Set _)).Walk a b),
                (∀ z ∈ p.support, z.1 ∈ W) →
                ∀ ha hb, (TW.deleteEdges (SW : Set _)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ from
              this w hwW x.2 y.2
            intro a b p
            induction p with
            | @nil u => intro _ ha _; exact SimpleGraph.Reachable.refl (⟨u.1, ha⟩ : (W : Set V))
            | @cons u v z huv tail ihp =>
              intro hsup hu hz
              have hv : v.1 ∈ W := hsup v (by simp)
              have huvW : (TW.deleteEdges (SW : Set _)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
                rw [SimpleGraph.deleteEdges_adj] at huv ⊢
                refine ⟨(restrictTreeToPart_adj hWU T ⟨u.1, hu⟩ ⟨v.1, hv⟩).mpr huv.1,
                  fun hmem ↦ huv.2 (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).2).2⟩
              exact huvW.reachable.trans
                (ihp (fun t ht ↦ hsup t (by simp [ht])) hv hz)
        rw [mem_liftedComponentPartition, mem_liftedComponentPartition]
        constructor
        · rintro ⟨cW, rfl⟩
          obtain ⟨x, hx⟩ := componentFinset_nonempty (TW.deleteEdges (SW : Set _)) cW
          refine ⟨⟨(T.deleteEdges (S : Set _)).connectedComponentMk ⟨x.1, hWU x.2⟩, ?_⟩, ?_⟩
          · ext v
            simp only [Finset.mem_image, mem_componentFinset]
            constructor
            · rintro ⟨y, hy, rfl⟩
              have hrT : (T.deleteEdges (S : Set _)).Reachable ⟨x.1, hWU x.2⟩ y :=
                (SimpleGraph.ConnectedComponent.exact hy).symm
              have hrE : (T.deleteEdges {e}).Reachable ⟨x.1, hWU x.2⟩ y :=
                hrT.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heS))
              obtain ⟨c0, hc0⟩ := mem_liftedComponentPartition.mp hWmem
              have hxImg : x.1 ∈ (componentFinset (T.deleteEdges {e}) c0).image Subtype.val := by
                rw [hc0]; exact x.2
              obtain ⟨x', hx', hxEq⟩ := Finset.mem_image.mp hxImg
              have hxC : (T.deleteEdges {e}).connectedComponentMk ⟨x.1, hWU x.2⟩ = c0 :=
                (Subtype.ext hxEq : x' = ⟨x.1, hWU x.2⟩) ▸ mem_componentFinset.mp hx'
              have hyW : y.1 ∈ W := by
                rw [← hc0]
                exact Finset.mem_image.mpr
                  ⟨y, mem_componentFinset.mpr
                    ((SimpleGraph.ConnectedComponent.sound hrE.symm).trans hxC), rfl⟩
              have hrW := (hreach x ⟨y.1, hyW⟩).mpr hrT
              exact ⟨⟨y.1, hyW⟩,
                (SimpleGraph.ConnectedComponent.sound hrW.symm).trans (mem_componentFinset.mp hx),
                rfl⟩
            · rintro ⟨y, hy, rfl⟩
              have hrW : (TW.deleteEdges (SW : Set _)).Reachable x y :=
                SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hy.symm)
              have hrT := (hreach x y).mp hrW
              exact ⟨⟨y.1, hWU y.2⟩, SimpleGraph.ConnectedComponent.sound hrT.symm, rfl⟩
          · intro v hv
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
            exact y.2
        · rintro ⟨⟨cT, rfl⟩, hDW⟩
          obtain ⟨x, hx⟩ := componentFinset_nonempty (T.deleteEdges (S : Set _)) cT
          have hxW : x.1 ∈ W := hDW (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          refine ⟨(TW.deleteEdges (SW : Set _)).connectedComponentMk ⟨x.1, hxW⟩, ?_⟩
          ext v
          simp only [Finset.mem_image, mem_componentFinset]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hrW : (TW.deleteEdges (SW : Set _)).Reachable ⟨x.1, hxW⟩ y :=
              (SimpleGraph.ConnectedComponent.exact hy).symm
            have hrT := (hreach ⟨x.1, hxW⟩ y).mp hrW
            exact ⟨⟨y.1, hWU y.2⟩,
              (SimpleGraph.ConnectedComponent.sound hrT.symm).trans (mem_componentFinset.mp hx),
              rfl⟩
          · rintro ⟨y, hy, rfl⟩
            have hrT : (T.deleteEdges (S : Set _)).Reachable x y :=
              SimpleGraph.ConnectedComponent.exact ((mem_componentFinset.mp hx).trans hy.symm)
            have hyW : y.1 ∈ W := hDW (Finset.mem_image.mpr ⟨y, mem_componentFinset.mpr hy, rfl⟩)
            have hrW := (hreach ⟨x.1, hxW⟩ ⟨y.1, hyW⟩).mpr hrT
            exact ⟨⟨y.1, hyW⟩, SimpleGraph.ConnectedComponent.sound hrW.symm, rfl⟩
      have hUconn : (G.induce (U : Set V)).Connected := hT.2.connected.mono hT.1
      refine ⟨BinarySplittingTree.split B₁ B₂, ?_, ?_, ?_⟩
      · exact ⟨hB₁v, hB₂v, by rw [hB₁verts, hB₂verts]; exact hdisjU,
          by rw [hB₁verts, hB₂verts, hunionU]; exact hUconn⟩
      · simp [BinarySplittingTree.verts, hB₁verts, hB₂verts, hunionU]
      · simp only [BinarySplittingTree.districts, hB₁dist, hB₂dist]
        ext D
        rw [Finset.mem_union, hpartEq hsub1 hU₁mem D, hpartEq hsub2 hU₂mem D]
        constructor
        · rintro (⟨hDS, _⟩ | ⟨hDS, _⟩) <;> exact hDS
        · intro hDS
          have hPconn := isConnectedPartition_liftedComponentPartition hT.1 (S : Set _)
          obtain ⟨v, hvD⟩ := hPconn.nonempty D hDS
          have hvU : v ∈ U₁ ∪ U₂ := hunionU.symm ▸ hPconn.subset_of_mem hDS hvD
          obtain ⟨cS, hcS⟩ := mem_liftedComponentPartition.mp hDS
          have hsub_of_mem : ∀ {W : Finset V}, W ∈ liftedComponentPartition T {e} →
              v ∈ W → D ⊆ W := by
            intro W hWmem hvW w hwD
            obtain ⟨cW, hcW⟩ := mem_liftedComponentPartition.mp hWmem
            rw [← hcS] at hvD hwD
            obtain ⟨x, hx, hxEq⟩ := Finset.mem_image.mp hvD
            obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hwD
            have hrS : (T.deleteEdges (S : Set _)).Reachable x y :=
              SimpleGraph.ConnectedComponent.exact
                ((mem_componentFinset.mp hx).trans (mem_componentFinset.mp hy).symm)
            have hrE : (T.deleteEdges {e}).Reachable x y :=
              hrS.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr heS))
            rw [← hcW] at hvW ⊢
            obtain ⟨x', hx', hx'Eq⟩ := Finset.mem_image.mp hvW
            have hxEq' : x' = x := Subtype.ext (hx'Eq.trans hxEq.symm)
            exact Finset.mem_image.mpr ⟨y, mem_componentFinset.mpr
              ((SimpleGraph.ConnectedComponent.sound hrE.symm).trans
                (hxEq' ▸ mem_componentFinset.mp hx')), hyEq⟩
          rcases Finset.mem_union.mp hvU with hv1 | hv2
          · exact Or.inl ⟨hDS, hsub_of_mem hU₁mem hv1⟩
          · exact Or.inr ⟨hDS, hsub_of_mem hU₂mem hv2⟩

/-- **Existence of Binary Splitting Orders via Quotient Spanning Trees (Section 4.2, line 423)**:
for any connected partition `P` of a connected induced subgraph `G[U]`, removing the `|P| - 1`
edges of a spanning tree of the district-level quotient multigraph `G / P` yields a valid
`BinarySplittingTree` for `P`. -/
theorem exists_binarySplittingTree_of_connectedPartition [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {P : Finset (Finset V)}
    (hU : (G.induce (U : Set V)).Connected) (hP : IsConnectedPartition G U P) :
    ∃ B : BinarySplittingTree V, B.IsValid G ∧ B.verts = U ∧ B.districts = P := by
  classical
  obtain ⟨Q, hQ⟩ := (quotientMultigraph_connected hU hP).exists_isSpanningTree
  choose piece hpiece using fun D : P ↦ (hP.connected D.1 D.2).exists_isTree_le
  have hpieceSpan : ∀ D : P, SimpleGraph.IsSpanningTree (G.induce (D.1 : Set V)) (piece D) :=
    fun D ↦ ⟨(hpiece D).1, (hpiece D).2⟩
  set T := gluedTree hP Q piece
  have hTspan : SimpleGraph.IsSpanningTree (G.induce (U : Set V)) T :=
    isSpanningTree_gluedTree hP hQ hpieceSpan
  have hsubSet : liftedCutEdgeSet (U := U) Q ⊆ T.edgeSet :=
    liftedCutEdgeSet_subset_gluedTree hP hQ piece
  have hpart : liftedComponentPartition T (liftedCutEdgeSet Q) = P :=
    liftedComponentPartition_gluedTree hP hQ hpieceSpan
  let S : Finset (Sym2 (U : Set V)) := (liftedCutEdgeSet (U := U) Q).toFinset
  have hScoe : (S : Set (Sym2 (U : Set V))) = liftedCutEdgeSet (U := U) Q := Set.coe_toFinset _
  obtain ⟨B, hBv, hBverts, hBdist⟩ :=
    exists_binarySplittingTree_of_tree_cut S.card U T S rfl hTspan (hScoe ▸ hsubSet)
  exact ⟨B, hBv, hBverts, by rw [hBdist, hScoe, hpart]⟩

/-- Triangle-inequality deviation bound for `φ(n) = n` (Section 4.2, line 425): if `P` is a
pairwise-disjoint family of districts each within `ε * I` of `I`, then their union `H` has
`popDev pop I H |P| ≤ |P| * ε`. -/
theorem popDev_biUnion_le_card_mul [DecidableEq V] {pop : V → ℝ} {I ε : ℝ} (hI : 0 < I)
    {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id)
    (hbal : ∀ D ∈ S, |regionPop pop D - I| ≤ ε * I) :
    popDev pop I (S.biUnion id) S.card ≤ (S.card : ℝ) * ε := by
  rw [popDev_le_iff hI, regionPop_biUnion pop S id hdisj]
  have hsub : (∑ D ∈ S, regionPop pop (id D)) - (S.card : ℝ) * I =
      ∑ D ∈ S, (regionPop pop D - I) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsub]
  calc
    |∑ D ∈ S, (regionPop pop D - I)|
      ≤ ∑ D ∈ S, |regionPop pop D - I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _D ∈ S, (ε * I) := Finset.sum_le_sum fun D hD ↦ hbal D hD
    _ = (S.card : ℝ) * ε * I := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Given a connected 2-part partition `{H₁, H₂}` of `H₁ ∪ H₂` and spanning trees `T₁, T₂` of
`G[H₁]` and `G[H₂]`, gluing them along an edge of `G` between `H₁` and `H₂` produces a spanning
tree `T` of `G[H₁ ∪ H₂]` with a cut edge `e` whose removal recovers `{H₁, H₂}` and `(T₁, T₂)`. -/
private lemma exists_gluedTree_pair [DecidableEq V] {G : SimpleGraph V}
    {H₁ H₂ : Finset V} (h1 : H₁.Nonempty) (h2 : H₂.Nonempty) (hdisj : Disjoint H₁ H₂)
    (h12conn : (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)).Connected)
    {T₁ : SimpleGraph (H₁ : Set V)} (hT₁ : SimpleGraph.IsSpanningTree (G.induce (H₁ : Set V)) T₁)
    {T₂ : SimpleGraph (H₂ : Set V)} (hT₂ : SimpleGraph.IsSpanningTree (G.induce (H₂ : Set V)) T₂) :
    ∃ (T : SimpleGraph ((H₁ ∪ H₂ : Finset V) : Set V))
      (e : Sym2 ((H₁ ∪ H₂ : Finset V) : Set V)),
      SimpleGraph.IsSpanningTree (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)) T ∧
      e ∈ T.edgeSet ∧
      liftedComponentPartition T {e} = {H₁, H₂} ∧
      restrictTreeToPart Finset.subset_union_left T = T₁ ∧
      restrictTreeToPart Finset.subset_union_right T = T₂ := by
  classical
  have hne : H₁ ≠ H₂ := fun h ↦ by
    obtain ⟨v, hv⟩ := h1; exact Finset.disjoint_left.mp hdisj hv (h ▸ hv)
  have hpart : IsConnectedPartition G (H₁ ∪ H₂) {H₁, H₂} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact h1
      · rw [Finset.mem_singleton.mp hD]; exact h2
    · intro A hA B hB hneAB
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact False.elim (hneAB rfl)
      · exact hdisj
      · exact hdisj.symm
      · exact False.elim (hneAB rfl)
    · rw [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, id_eq]
    · intro D hD; rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hT₁.2.connected.mono hT₁.1
      · rw [Finset.mem_singleton.mp hD]; exact hT₂.2.connected.mono hT₂.1
  obtain ⟨Q, hQ⟩ := (quotientMultigraph_connected h12conn hpart).exists_isSpanningTree
  have hQverts : V(Q) = ({H₁, H₂} : Set (Finset V)) := by
    rw [hQ.vertexSet_eq, quotientMultigraph_vertexSet, Finset.coe_pair]
  have : Finite V(Q) := by rw [hQverts]; exact Finite.of_fintype _
  have hEQcard : E(Q).ncard = 1 := by
    have h := hQ.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hQ.vertexSet_eq, quotientMultigraph_vertexSet, Set.ncard_coe_finset,
      Finset.card_pair hne] at h
    omega
  obtain ⟨e₀, hEQ⟩ := Set.ncard_eq_one.mp hEQcard
  have he₀Q : e₀ ∈ E(Q) := hEQ ▸ Set.mem_singleton e₀
  obtain ⟨A, B, hlink⟩ := Q.exists_isLink_of_mem_edgeSet he₀Q
  obtain ⟨hAP, hBP, _, _, u, hu, v, hv, rfl⟩ :=
    quotientMultigraph_isLink_iff.mp (hlink.mono hQ.le)
  let e : Sym2 ((H₁ ∪ H₂ : Finset V) : Set V) :=
    s(⟨u, hpart.subset_of_mem hAP hu⟩, ⟨v, hpart.subset_of_mem hBP hv⟩)
  let castG : ∀ {X Y : Finset V}, X = Y → SimpleGraph (X : Set V) → SimpleGraph (Y : Set V) :=
    fun h T ↦ h ▸ T
  let piece : (D : ({H₁, H₂} : Finset (Finset V))) → SimpleGraph (D.1 : Set V) := fun D ↦
    if h : D.1 = H₁ then castG h.symm T₁
    else have h2eq : D.1 = H₂ := by
           have := D.2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
           exact this.resolve_left h
         castG h2eq.symm T₂
  have hpieceSpan : ∀ D : ({H₁, H₂} : Finset (Finset V)),
      SimpleGraph.IsSpanningTree (G.induce (D.1 : Set V)) (piece D) := by
    rintro ⟨D, hD⟩
    dsimp only [piece]
    split_ifs with h
    · subst h; exact hT₁
    · have h2eq : D = H₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD
        exact hD.resolve_left h
      subst h2eq; exact hT₂
  set T := gluedTree hpart Q piece
  have hTspan : SimpleGraph.IsSpanningTree (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)) T :=
    isSpanningTree_gluedTree hpart hQ hpieceSpan
  have hliftedEq : liftedCutEdgeSet (U := H₁ ∪ H₂) Q = {e} := by
    ext f
    rw [mem_liftedCutEdgeSet, hEQ, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro hmap
      exact Sym2.map.injective Subtype.val_injective hmap
    · rintro rfl; rfl
  have heT : e ∈ T.edgeSet := by
    have hsub := liftedCutEdgeSet_subset_gluedTree hpart hQ piece
    rw [hliftedEq] at hsub
    exact hsub (Set.mem_singleton e)
  have hTpart : liftedComponentPartition T {e} = {H₁, H₂} := by
    rw [← hliftedEq]
    exact liftedComponentPartition_gluedTree hpart hQ hpieceSpan
  have hR1 : restrictTreeToPart Finset.subset_union_left T = T₁ := by
    have hr := restrictTreeToPart_gluedTree hpart hQ (piece := piece) ⟨H₁, by simp⟩
    simpa [piece] using hr
  have hR2 : restrictTreeToPart Finset.subset_union_right T = T₂ := by
    have hr := restrictTreeToPart_gluedTree hpart hQ (piece := piece) ⟨H₂, by simp⟩
    simpa [piece, hne.symm] using hr
  exact ⟨T, e, hTspan, heT, hTpart, hR1, hR2⟩

/-- **Realizability Along Any Binary Splitting Order (Section 4.2, lines 419–426)**: for `φ(n) = n`
and any full-support selector `sel`, given any valid `BinarySplittingTree B` whose leaf districts
each satisfy `|pop(D) - I| ≤ ε * I`, there exists a spanning tree `T` of `G[B.verts]` such that
Algorithm 3 produces `B.districts` from `(B.verts, T, |B.districts|)` with strictly positive
probability. -/
theorem bonsaiImperfectProb_pos_along_order [DecidableEq V] {G : SimpleGraph V} {pop : V → ℝ}
    {I ε : ℝ} (hI : 0 < I) (sel : ImperfectCutSelector V pop I ε (fun n ↦ (n : ℝ)))
    (hfull : sel.HasFullSupport) {B : BinarySplittingTree V} (hB : B.IsValid G)
    (hbal : ∀ D ∈ B.districts, |regionPop pop D - I| ≤ ε * I) :
    ∃ T : SimpleGraph (B.verts : Set V),
      SimpleGraph.IsSpanningTree (G.induce (B.verts : Set V)) T ∧
      0 < bonsaiImperfectProb sel G B.verts T B.districts.card B.districts := by
  classical
  induction B with
  | leaf D =>
    obtain ⟨T, hle, hT⟩ := hB.2.exists_isTree_le
    refine ⟨T, ⟨hle, hT⟩, ?_⟩
    simp only [BinarySplittingTree.verts, BinarySplittingTree.districts, Finset.card_singleton,
      bonsaiImperfectProb_one, ite_true]
    norm_num
  | split L R ihL ihR =>
    have hLbal : ∀ D ∈ L.districts, |regionPop pop D - I| ≤ ε * I :=
      fun D hD ↦ hbal D (Finset.mem_union_left _ hD)
    have hRbal : ∀ D ∈ R.districts, |regionPop pop D - I| ≤ ε * I :=
      fun D hD ↦ hbal D (Finset.mem_union_right _ hD)
    obtain ⟨T_L, hTLspan, hTLpos⟩ := ihL hB.1 hLbal
    obtain ⟨T_R, hTRspan, hTRpos⟩ := ihR hB.2.1 hRbal
    obtain ⟨T, e, hTspan, heT, hpart, hRL, hRR⟩ := exists_gluedTree_pair
      hB.1.verts_nonempty hB.2.1.verts_nonempty hB.2.2.1 hB.2.2.2 hTLspan hTRspan
    set kL := L.districts.card
    set kR := R.districts.card
    set k := (BinarySplittingTree.split L R).districts.card
    have hkLpos : 1 ≤ kL := Finset.card_pos.mpr hB.1.districts_nonempty
    have hkRpos : 1 ≤ kR := Finset.card_pos.mpr hB.2.1.districts_nonempty
    have hksum : kL + kR = k := by
      simp only [k, kL, kR, BinarySplittingTree.districts]
      exact (Finset.card_union_of_disjoint hB.disjoint_districts).symm
    have hneVerts : L.verts ≠ R.verts := fun h ↦ by
      obtain ⟨v, hv⟩ := hB.1.verts_nonempty
      exact Finset.disjoint_left.mp hB.2.2.1 hv (h ▸ hv)
    have hdevL : popDev pop I L.verts kL ≤ (kL : ℝ) * ε := by
      rw [← hB.1.biUnion_districts]
      exact popDev_biUnion_le_card_mul hI hB.1.isConnectedPartition.pairwiseDisjoint hLbal
    have hdevR : popDev pop I R.verts kR ≤ (kR : ℝ) * ε := by
      rw [← hB.2.1.biUnion_districts]
      exact popDev_biUnion_le_card_mul hI hB.2.1.isConnectedPartition.pairwiseDisjoint hRbal
    let t₀ : ImperfectCutTriple V (L.verts ∪ R.verts) := ⟨e, {(L.verts, kL), (R.verts, kR)}⟩
    have ht₀valid : IsValidImperfectCutTriple pop I ε (fun n ↦ (n : ℝ)) T k t₀ :=
      ⟨heT, L.verts, R.verts, kL, kR, hpart, hneVerts, rfl, hkLpos, hkRpos, hksum, hdevL, hdevR⟩
    have ht₀mem : t₀ ∈ validImperfectCutTriples pop I ε (fun n ↦ (n : ℝ)) T k :=
      mem_validImperfectCutTriples.mpr ht₀valid
    have hneValid : (validImperfectCutTriples pop I ε (fun n ↦ (n : ℝ)) T k).Nonempty :=
      ⟨t₀, ht₀mem⟩
    refine ⟨T, hTspan, ?_⟩
    change 0 < bonsaiImperfectProb sel G (L.verts ∪ R.verts) T k (L.districts ∪ R.districts)
    rw [bonsaiImperfectProb]
    have hknot : ¬ k ≤ 1 := by omega
    simp only [hknot, ite_false, hneValid, dite_true]
    have hterm_nonneg : ∀ t ∈ validImperfectCutTriples pop I ε (fun n ↦ (n : ℝ)) T k,
        0 ≤ (sel.choose (L.verts ∪ R.verts) T k hneValid t).toReal *
          if ht : (∀ p ∈ t.parts, p.1 ⊆ L.verts ∪ R.verts ∧ p.2 < k) ∧
              (∀ D ∈ L.districts ∪ R.districts, D.Nonempty ∧ ∃ p ∈ t.parts, D ⊆ p.1) then
            ∏ p ∈ t.parts.attach,
              bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2
                ((L.districts ∪ R.districts).filter fun D ↦ D ⊆ p.1.1)
          else 0 := by
      intro t _
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      split_ifs
      · exact Finset.prod_nonneg fun p _ ↦ bonsaiImperfectProb_nonneg' sel G _ _ _ _
      · exact le_rfl
    have hcond₀ : (∀ p ∈ t₀.parts, p.1 ⊆ L.verts ∪ R.verts ∧ p.2 < k) ∧
        (∀ D ∈ L.districts ∪ R.districts, D.Nonempty ∧ ∃ p ∈ t₀.parts, D ⊆ p.1) := by
      constructor
      · intro p hp
        simp only [t₀, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨Finset.subset_union_left, by omega⟩
        · exact ⟨Finset.subset_union_right, by omega⟩
      · intro D hD
        rcases Finset.mem_union.mp hD with hDL | hDR
        · exact ⟨hB.1.isConnectedPartition.nonempty D hDL,
            (L.verts, kL), by simp [t₀], hB.1.isConnectedPartition.subset_of_mem hDL⟩
        · exact ⟨hB.2.1.isConnectedPartition.nonempty D hDR,
            (R.verts, kR), by simp [t₀], hB.2.1.isConnectedPartition.subset_of_mem hDR⟩
    have hfiltL : (L.districts ∪ R.districts).filter (fun D ↦ D ⊆ L.verts) = L.districts := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hDL | hDR, hDsub⟩
        · exact hDL
        · obtain ⟨v, hv⟩ := hB.2.1.isConnectedPartition.nonempty D hDR
          exact False.elim (Finset.disjoint_left.mp hB.2.2.1 (hDsub hv)
            (hB.2.1.isConnectedPartition.subset_of_mem hDR hv))
      · intro hDL
        exact ⟨Or.inl hDL, hB.1.isConnectedPartition.subset_of_mem hDL⟩
    have hfiltR : (L.districts ∪ R.districts).filter (fun D ↦ D ⊆ R.verts) = R.districts := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hDL | hDR, hDsub⟩
        · obtain ⟨v, hv⟩ := hB.1.isConnectedPartition.nonempty D hDL
          exact False.elim (Finset.disjoint_left.mp hB.2.2.1
            (hB.1.isConnectedPartition.subset_of_mem hDL hv) (hDsub hv))
        · exact hDR
      · intro hDR
        exact ⟨Or.inr hDR, hB.2.1.isConnectedPartition.subset_of_mem hDR⟩
    have ht₀pos :
        0 < (sel.choose (L.verts ∪ R.verts) T k hneValid t₀).toReal *
          if ht : (∀ p ∈ t₀.parts, p.1 ⊆ L.verts ∪ R.verts ∧ p.2 < k) ∧
              (∀ D ∈ L.districts ∪ R.districts, D.Nonempty ∧ ∃ p ∈ t₀.parts, D ⊆ p.1) then
            ∏ p ∈ t₀.parts.attach,
              bonsaiImperfectProb sel G p.1.1 (restrictTreeToPart (ht.1 p.1 p.2).1 T) p.1.2
                ((L.districts ∪ R.districts).filter fun D ↦ D ⊆ p.1.1)
          else 0 := by
      rw [dite_eq_left_of_eq_true (eq_true hcond₀)]
      refine mul_pos (ImperfectCutSelector.toReal_pos_of_mem hfull hneValid ht₀mem) ?_
      refine Finset.prod_pos fun p _ ↦ ?_
      have hp := p.2
      simp only [t₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases p with ⟨⟨H, m⟩, hp'⟩
      simp only at hp ⊢
      rcases hp with hEq | hEq
      · cases hEq
        rw [hfiltL, hRL]
        exact hTLpos
      · cases hEq
        rw [hfiltR, hRR]
        exact hTRpos
    exact lt_of_lt_of_le ht₀pos (Finset.single_le_sum hterm_nonneg ht₀mem)

/-- **Proposition `P:snow` (Section 4.2, lines 416–426)**: if `φ(n) = n` is the identity tolerance
multiplier and the selection rule `sel` has full support (every valid cut triple has strictly
positive chance of being selected), then every valid balanced `k`-district plan `P` (`k ≥ 1`, `G`
connected, positive node populations) has strictly positive probability of being generated by
Algorithm 3 (`alg:imperfect-balance-3`). -/
theorem bonsaiImperfectTopProb_pos_of_isBalancedPlan [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (sel : ImperfectCutSelector V pop (idealPop pop k) ε (fun n ↦ (n : ℝ)))
    (hfull : sel.HasFullSupport) {P : Finset (Finset V)} (hP : IsBalancedPlan G pop k ε P) :
    0 < bonsaiImperfectTopProb sel G P := by
  have : Nonempty V := hG.nonempty
  have hI : 0 < idealPop pop k := idealPop_pos hpop hk
  have hUconn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    rw [← liftToUniv_eq_induce]; exact (liftToUnivIso G).connected_iff.mp hG
  obtain ⟨B, hBv, hBverts, hBdist⟩ :=
    exists_binarySplittingTree_of_connectedPartition hUconn hP.toIsConnectedPartition
  obtain ⟨T, hTspan, hTpos⟩ := bonsaiImperfectProb_pos_along_order hI sel hfull hBv
    (fun D hD ↦ hP.balanced D (hBdist ▸ hD))
  rw [hBdist, hP.card_eq] at hTpos
  generalize B.verts = U at hBverts T hTspan hTpos
  subst hBverts
  have hSTpos : 0 < spanningTreeCount G := spanningTreeCount_pos hG
  have hIndPos : (0 : ℝ) < (inducedSpanningTreeCount G Finset.univ : ℝ) :=
    Nat.cast_pos.mpr (inducedSpanningTreeCount_pos hUconn)
  rw [bonsaiImperfectTopProb]
  simp only [hSTpos.ne', ite_false]
  refine div_pos ?_ hIndPos
  exact lt_of_lt_of_le hTpos
    (Finset.single_le_sum (fun T' _ ↦ bonsaiImperfectProb_nonneg' sel G _ T' k P)
      (mem_inducedSpanningTrees.mpr hTspan))

/-- **Proposition `P:snow` (Strict-Balance Form, Equation `E:popdev`)**: every strictly balanced
`k`-district plan also has strictly positive probability under Algorithm 3 with `φ(n) = n` and
any full-support selector. -/
theorem bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (sel : ImperfectCutSelector V pop (idealPop pop k) ε (fun n ↦ (n : ℝ)))
    (hfull : sel.HasFullSupport) {P : Finset (Finset V)} (hP : IsStrictBalancedPlan G pop k ε P) :
    0 < bonsaiImperfectTopProb sel G P :=
  bonsaiImperfectTopProb_pos_of_isBalancedPlan hG hpop hk sel hfull hP.toIsBalancedPlan

end PropositionSnow

end Papers.arxiv_2603_18347
