module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.ExpectedDrift

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Positivity

/-!
# Sequential Pair-Exposure Filtration for One-Step Weight Transitions

Formalizes the finite sample space `StepOutcome n`, one-step transition measure `oneStepPMF`,
sequential pair-exposure filtration `revealFiltration`, and exact fiber conditional-expectation
formula `condExp_fiber_formula` used in the proof of Lemma 3.6
from Section 3.1 of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good
Stabilizer Codes from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.StepOutcome`,
  `Papers.arxiv_2608_18536.oneStepPMF`,
  `Papers.arxiv_2608_18536.nextWeightFin`,
  `Papers.arxiv_2608_18536.nextWeightReal`: one-step random-matching probability space and
  output Hamming weight variable.
* `Papers.arxiv_2608_18536.revealPrefix`,
  `Papers.arxiv_2608_18536.revealFiltration`,
  `Papers.arxiv_2608_18536.permFiber`,
  `Papers.arxiv_2608_18536.revealedSlots`,
  `Papers.arxiv_2608_18536.revealedRecords`,
  `Papers.arxiv_2608_18536.revealedWeight`,
  `Papers.arxiv_2608_18536.unrevealedExpected`: pair-exposure prefix records and fiber sums.
* `Papers.arxiv_2608_18536.map_nextWeightFin_oneStepPMF`,
  `Papers.arxiv_2608_18536.integral_nextWeightReal`,
  `Papers.arxiv_2608_18536.condExp_end_ae_eq_nextWeightReal`,
  `Papers.arxiv_2608_18536.condExp_fiber_formula`: Doob martingale endpoints and exact
  fiber conditional expectation identity.

## Source correspondence

* `arxiv_ver.tex`, Section 3.1 (lines 781–795).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Sample Space, One-Step `PMF`, and Matching-Slot Coordinates -/

/-- Sample space of an ordered perfect matching $\sigma \in S_n$ together with two-bit kernel
outcomes on all $n / 2$ matched pairs. -/
abbrev StepOutcome (n : ℕ) : Type :=
  Equiv.Perm (Fin n) × (Fin (n / 2) → Bool × Bool)

/-- Discrete measurable space on `Equiv.Perm (Fin n)`, scoped to `Papers.arxiv_2608_18536`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Discrete measurability witness on `Equiv.Perm (Fin n)`, scoped to
`Papers.arxiv_2608_18536`. -/
scoped instance instDiscreteMeasurableSpacePermFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- Likelihood weight $\prod_k K(y_{\sigma(2k)} y_{\sigma(2k+1)}, q_k)$ of outcome `ω`. -/
noncomputable def oneStepPairWeight {n : ℕ}
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (y : Fin n → Bool) (ω : StepOutcome n) : ℝ :=
  ∏ k : Fin (n / 2), K (y (ω.1 (pairFirstIdx k)), y (ω.1 (pairSecondIdx k))) (ω.2 k)

/-- Nonnegativity of `oneStepPairWeight`. -/
lemma oneStepPairWeight_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (y : Fin n → Bool) (ω : StepOutcome n) :
    0 ≤ oneStepPairWeight K y ω :=
  Finset.prod_nonneg fun _ _ ↦ hK.nonneg _ _

/-- Joint probability mass function on `StepOutcome n` starting from weight `w₀`. -/
noncomputable def oneStepPMF {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) : PMF (StepOutcome n) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal
      ((n.factorial : ℝ)⁻¹ * oneStepPairWeight K (canonicalWeightString n w₀.1) ω))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
        mul_nonneg (by positivity) (oneStepPairWeight_nonneg hK _ ω)]
      have hq (σ : Equiv.Perm (Fin n)) :
          ∑ q : Fin (n / 2) → Bool × Bool,
            oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) = 1 := by
        simp_rw [oneStepPairWeight]; rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ ↦ hK.row_sum _
      have hsum : ∑ ω : StepOutcome n,
          (n.factorial : ℝ)⁻¹ * oneStepPairWeight K (canonicalWeightString n w₀.1) ω = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun σ _ ↦ by
          rw [← Finset.mul_sum, hq σ, mul_one], Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      rw [hsum, ENNReal.ofReal_one])

/-- Probability mass evaluation of `oneStepPMF`. -/
lemma oneStepPMF_apply {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (w₀ : Fin (n + 1)) (ω : StepOutcome n) :
    oneStepPMF hK w₀ ω = ENNReal.ofReal
      ((n.factorial : ℝ)⁻¹ * oneStepPairWeight K (canonicalWeightString n w₀.1) ω) :=
  PMF.ofFintype_apply _ _

/-- Real-valued probability mass of `oneStepPMF`. -/
lemma oneStepPMF_toReal {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (w₀ : Fin (n + 1)) (ω : StepOutcome n) :
    (oneStepPMF hK w₀ ω).toReal =
      (n.factorial : ℝ)⁻¹ * oneStepPairWeight K (canonicalWeightString n w₀.1) ω := by
  rw [oneStepPMF_apply, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (oneStepPairWeight_nonneg hK _ ω))]

/-- Support characterization for `oneStepPMF`. -/
lemma mem_support_oneStepPMF_iff {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (ω : StepOutcome n) :
    ω ∈ (oneStepPMF hK w₀).support ↔
      ∀ k : Fin (n / 2), 0 < K
        (canonicalWeightString n w₀.1 (ω.1 (pairFirstIdx k)),
         canonicalWeightString n w₀.1 (ω.1 (pairSecondIdx k))) (ω.2 k) := by
  rw [PMF.mem_support_iff, oneStepPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    mul_pos_iff_of_pos_left (by positivity), oneStepPairWeight]
  refine ⟨fun h k ↦ ?_, fun h ↦ Finset.prod_pos fun k _ ↦ h k⟩
  by_contra hle
  have h0 := le_antisymm (not_lt.mp hle) (hK.nonneg _ _)
  rw [Finset.prod_eq_zero (Finset.mem_univ k) h0] at h
  exact lt_irrefl 0 h

/-- Output Hamming weight of `ω : StepOutcome n` as a natural number. -/
def nextWeightNat {n : ℕ} (ω : StepOutcome n) : ℕ :=
  ∑ k : Fin (n / 2), twoBitWeight (ω.2 k)

/-- Unfolding lemma for `nextWeightNat`. -/
lemma nextWeightNat_def {n : ℕ} (ω : StepOutcome n) :
    nextWeightNat ω = ∑ k : Fin (n / 2), twoBitWeight (ω.2 k) := rfl

/-- Output Hamming weight of `ω : StepOutcome n` as an element of `Fin (n + 1)`. -/
def nextWeightFin {n : ℕ} (ω : StepOutcome n) : Fin (n + 1) :=
  ⟨nextWeightNat ω, Nat.lt_succ_of_le (by
    have h : nextWeightNat ω ≤ ∑ _k : Fin (n / 2), 2 :=
      Finset.sum_le_sum fun k _ ↦ by rcases ω.2 k with ⟨_ | _, _ | _⟩ <;> simp
    refine h.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)⟩

@[simp] lemma nextWeightFin_val {n : ℕ} (ω : StepOutcome n) :
    (nextWeightFin ω).1 = nextWeightNat ω := rfl

/-- Real-valued output Hamming weight `nextWeightReal ω = (nextWeightNat ω : ℝ)`. -/
noncomputable def nextWeightReal {n : ℕ} (ω : StepOutcome n) : ℝ :=
  (nextWeightNat ω : ℝ)

/-- Unfolding lemma for `nextWeightReal`. -/
lemma nextWeightReal_def {n : ℕ} (ω : StepOutcome n) :
    nextWeightReal ω = (nextWeightNat ω : ℝ) := rfl

/-- Active qubit vertex index in `Fin n` corresponding to `j : Fin w₀.1`. -/
def vertIdx {n : ℕ} (w₀ : Fin (n + 1)) (j : Fin w₀.1) : Fin n :=
  ⟨j.1, lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp w₀.2)⟩

@[simp] lemma vertIdx_val {n : ℕ} (w₀ : Fin (n + 1)) (j : Fin w₀.1) :
    (vertIdx w₀ j).1 = j.1 := rfl

/-- Slot pair `(k, isSecond)` occupied by vertex `v` under matching `σ`. -/
def slotOf {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    Fin (n / 2) × Bool :=
  let j := σ.symm v
  (⟨j.1 / 2, by obtain ⟨m, hm⟩ := hn; omega⟩, decide (j.1 % 2 = 1))

/-- Pair index `k : Fin (n / 2)` containing vertex `v` under matching `σ`. -/
def pairIndexAt {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    Fin (n / 2) := (slotOf hn σ v).1

/-- Ordered pair `(σ(2k), σ(2k+1))` containing vertex `v` under matching `σ`. -/
def orderedPairAt {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    Fin n × Fin n :=
  let k := pairIndexAt hn σ v; (σ (pairFirstIdx k), σ (pairSecondIdx k))

/-- Unfolding lemma for `orderedPairAt`. -/
lemma orderedPairAt_def {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    orderedPairAt hn σ v =
      (σ (pairFirstIdx (pairIndexAt hn σ v)), σ (pairSecondIdx (pairIndexAt hn σ v))) := rfl

/-- Partner vertex matched to `v` under matching `σ`. -/
def partnerAt {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  let s := slotOf hn σ v
  if s.2 then σ (pairFirstIdx s.1) else σ (pairSecondIdx s.1)

/-- Dichotomy expressing `orderedPairAt hn σ v` in terms of `v` and `partnerAt hn σ v`. -/
lemma orderedPairAt_cases {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    ((slotOf hn σ v).2 = false ∧ orderedPairAt hn σ v = (v, partnerAt hn σ v)) ∨
    ((slotOf hn σ v).2 = true ∧ orderedPairAt hn σ v = (partnerAt hn σ v, v)) := by
  dsimp [orderedPairAt, partnerAt, pairIndexAt, slotOf]
  by_cases hmod : (σ.symm v).1 % 2 = 1
  · right
    have hidx : pairSecondIdx ⟨(σ.symm v).1 / 2, by obtain ⟨m, hm⟩ := hn; omega⟩ = σ.symm v := by
      ext; simp only [pairSecondIdx_val]; omega
    simp only [hmod, decide_true, ↓reduceIte, true_and, hidx, Equiv.apply_symm_apply]
  · left
    have hidx : pairFirstIdx ⟨(σ.symm v).1 / 2, by obtain ⟨m, hm⟩ := hn; omega⟩ = σ.symm v := by
      ext; simp only [pairFirstIdx_val]; omega
    simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, true_and, hidx,
      Equiv.apply_symm_apply]

/-- Vertex `v` is one of the two coordinates of `orderedPairAt hn σ v`. -/
lemma mem_orderedPairAt {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    v = (orderedPairAt hn σ v).1 ∨ v = (orderedPairAt hn σ v).2 := by
  rcases orderedPairAt_cases hn σ v with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> [left; right] <;> rfl

/-- Vertex `partnerAt hn σ v` is one of the two coordinates of `orderedPairAt hn σ v`. -/
lemma mem_orderedPairAt_partnerAt {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) :
    partnerAt hn σ v = (orderedPairAt hn σ v).1 ∨
      partnerAt hn σ v = (orderedPairAt hn σ v).2 := by
  rcases orderedPairAt_cases hn σ v with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> [right; left] <;> rfl

/-- No vertex is matched to itself. -/
lemma partnerAt_ne {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    partnerAt hn σ v ≠ v := by
  have hne : (orderedPairAt hn σ v).1 ≠ (orderedPairAt hn σ v).2 :=
    σ.injective.ne (pairFirstIdx_ne_pairSecondIdx _)
  rcases orderedPairAt_cases hn σ v with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hne
  · exact hne.symm
  · exact hne

/-- Determining `pairIndexAt hn σ v` from either endpoint of pair `k`. -/
lemma pairIndexAt_eq_of_mem {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    {v : Fin n} {k : Fin (n / 2)}
    (hv : v = σ (pairFirstIdx k) ∨ v = σ (pairSecondIdx k)) :
    pairIndexAt hn σ v = k := by
  rcases hv with rfl | rfl
  · apply Fin.ext; dsimp [pairIndexAt, slotOf]
    rw [Equiv.symm_apply_apply]; simp only [pairFirstIdx_val]; omega
  · apply Fin.ext; dsimp [pairIndexAt, slotOf]
    rw [Equiv.symm_apply_apply]; simp only [pairSecondIdx_val]; omega

/-- Equivalence between equality of `pairIndexAt` and equality of `orderedPairAt`. -/
lemma pairIndexAt_eq_iff_orderedPairAt_eq {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    pairIndexAt hn σ u = pairIndexAt hn σ v ↔ orderedPairAt hn σ u = orderedPairAt hn σ v := by
  refine ⟨fun h ↦ by simp [orderedPairAt, h], fun h ↦ ?_⟩
  have hu : (orderedPairAt hn σ u).1 = (orderedPairAt hn σ v).1 := congrArg Prod.fst h
  dsimp [orderedPairAt] at hu
  have hv := congrArg Fin.val (σ.injective hu)
  simp only [pairFirstIdx_val] at hv
  exact Fin.ext (by omega)

/-! ### 2. Prefix Records, Fibers, and Fiber Sums -/

/-- Ordered pair and two-bit output revealed at vertex `v`. -/
def pairStepRecord {n : ℕ} (hn : Even n) (ω : StepOutcome n) (v : Fin n) :
    (Fin n × Fin n) × (Bool × Bool) :=
  (orderedPairAt hn ω.1 v, ω.2 (pairIndexAt hn ω.1 v))

/-- Unfolding lemma for `pairStepRecord`. -/
lemma pairStepRecord_def {n : ℕ} (hn : Even n) (ω : StepOutcome n) (v : Fin n) :
    pairStepRecord hn ω v = (orderedPairAt hn ω.1 v, ω.2 (pairIndexAt hn ω.1 v)) := rfl

/-- Prefix of revealed `(orderedPair, output)` records for the first `i` active vertices. -/
def revealPrefix {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (i : ℕ)
    (ω : StepOutcome n) :
    Fin w₀.1 → Option ((Fin n × Fin n) × (Bool × Bool)) :=
  fun j ↦ if j.1 < i then some (pairStepRecord hn ω (vertIdx w₀ j)) else none

/-- Evaluation lemma for `revealPrefix`. -/
lemma revealPrefix_apply {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (i : ℕ)
    (ω : StepOutcome n) (j : Fin w₀.1) :
    revealPrefix hn w₀ i ω j =
      if j.1 < i then some (pairStepRecord hn ω (vertIdx w₀ j)) else none := rfl

/-- Permutations matching `ω₀.1` on the ordered pairs of the first `t` active vertices. -/
def permFiber {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦
    ∀ j : Fin w₀.1, j.1 < t →
      orderedPairAt hn σ (vertIdx w₀ j) = orderedPairAt hn ω₀.1 (vertIdx w₀ j)

/-- Membership characterization of `permFiber`. -/
lemma mem_permFiber_iff {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ permFiber hn w₀ t ω₀ ↔
      ∀ j : Fin w₀.1, j.1 < t →
        orderedPairAt hn σ (vertIdx w₀ j) = orderedPairAt hn ω₀.1 (vertIdx w₀ j) := by
  simp [permFiber]

/-- Set of pair slots exposed by the first `t` active vertices under matching `σ`. -/
def revealedSlots {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) : Finset (Fin (n / 2)) :=
  (Finset.univ.filter fun j : Fin w₀.1 ↦ j.1 < t).image fun j ↦ pairIndexAt hn σ (vertIdx w₀ j)

/-- Membership characterization of `revealedSlots`. -/
lemma mem_revealedSlots_iff {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n / 2)) :
    k ∈ revealedSlots hn w₀ t σ ↔
      ∃ j : Fin w₀.1, j.1 < t ∧ pairIndexAt hn σ (vertIdx w₀ j) = k := by
  simp [revealedSlots]

/-- Set of distinct `(orderedPair, output)` records exposed by the first `t` active vertices. -/
def revealedRecords {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) : Finset ((Fin n × Fin n) × (Bool × Bool)) :=
  (Finset.univ.filter fun j : Fin w₀.1 ↦ j.1 < t).image fun j ↦ pairStepRecord hn ω₀ (vertIdx w₀ j)

/-- Membership characterization of `revealedRecords`. -/
lemma mem_revealedRecords_iff {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) (r : (Fin n × Fin n) × (Bool × Bool)) :
    r ∈ revealedRecords hn w₀ t ω₀ ↔
      ∃ j : Fin w₀.1, j.1 < t ∧ pairStepRecord hn ω₀ (vertIdx w₀ j) = r := by
  simp [revealedRecords]

/-- Sum of output weights contributed by the pairs exposed before time `t`. -/
noncomputable def revealedWeight {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) : ℝ :=
  ∑ r ∈ revealedRecords hn w₀ t ω₀, (twoBitWeight r.2 : ℝ)

/-- Unfolding lemma for `revealedWeight`. -/
lemma revealedWeight_def {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) :
    revealedWeight hn w₀ t ω₀ =
      ∑ r ∈ revealedRecords hn w₀ t ω₀, (twoBitWeight r.2 : ℝ) := rfl

private noncomputable def prefixProb {n : ℕ} (hn : Even n)
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) : ℝ :=
  ∏ r ∈ revealedRecords hn w₀ t ω₀,
    K (canonicalWeightString n w₀.1 r.1.1, canonicalWeightString n w₀.1 r.1.2) r.2

/-- Conditional expected output weight contributed by all unrevealed pairs under matching `σ`. -/
noncomputable def unrevealedExpected {n : ℕ} (hn : Even n)
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (w₀ : Fin (n + 1)) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k ∈ Finset.univ \ revealedSlots hn w₀ t σ,
    expectedTwoBitWeight K
      (canonicalWeightString n w₀.1 (σ (pairFirstIdx k)),
       canonicalWeightString n w₀.1 (σ (pairSecondIdx k)))

/-- Unfolding lemma for `unrevealedExpected`. -/
lemma unrevealedExpected_def {n : ℕ} (hn : Even n)
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (w₀ : Fin (n + 1)) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    unrevealedExpected hn K w₀ t σ =
      ∑ k ∈ Finset.univ \ revealedSlots hn w₀ t σ,
        expectedTwoBitWeight K
          (canonicalWeightString n w₀.1 (σ (pairFirstIdx k)),
           canonicalWeightString n w₀.1 (σ (pairSecondIdx k))) := rfl

private lemma image_revealedSlots_eq_revealedRecords {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1))
    (t : ℕ) (ω₀ : StepOutcome n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ permFiber hn w₀ t ω₀) (out : Fin (n / 2) → Bool × Bool)
    (hout : ∀ j : Fin w₀.1, j.1 < t →
      out (pairIndexAt hn σ (vertIdx w₀ j)) = ω₀.2 (pairIndexAt hn ω₀.1 (vertIdx w₀ j))) :
    (revealedSlots hn w₀ t σ).image
        (fun k ↦ ((σ (pairFirstIdx k), σ (pairSecondIdx k)), out k)) =
      revealedRecords hn w₀ t ω₀ := by
  have hσ' := (Finset.mem_filter.mp hσ).2
  ext ⟨⟨a, b⟩, o⟩
  simp only [Finset.mem_image, revealedSlots, revealedRecords, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, ⟨j, hj, rfl⟩, heq⟩
    have h1 := hσ' j hj; dsimp [orderedPairAt] at h1
    exact ⟨j, hj, by rwa [pairStepRecord, orderedPairAt, ← h1, ← hout j hj]⟩
  · rintro ⟨j, hj, heq⟩
    refine ⟨pairIndexAt hn σ (vertIdx w₀ j), ⟨j, hj, rfl⟩, ?_⟩
    have h1 := hσ' j hj; dsimp [orderedPairAt] at h1
    rwa [pairStepRecord, orderedPairAt, ← h1, ← hout j hj] at heq

private lemma injOn_pairRecord {n : ℕ} (σ : Equiv.Perm (Fin n))
    (out : Fin (n / 2) → Bool × Bool) (s : Finset (Fin (n / 2))) :
    Set.InjOn (fun k ↦ ((σ (pairFirstIdx k), σ (pairSecondIdx k)), out k)) s := by
  intro k₁ _ k₂ _ heq
  have h := congrArg Fin.val (σ.injective (congrArg (fun x ↦ x.1.1) heq))
  simp only [pairFirstIdx_val] at h
  exact Fin.ext (by omega)

private lemma sum_piSingleOn_prod {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (s : Finset ι) (f : ι → β) (g : ι → β → ℝ) :
    ∑ q ∈ Fintype.piFinset (fun i ↦ if i ∈ s then {f i} else Finset.univ), ∏ i, g i (q i) =
      (∏ i ∈ s, g i (f i)) * ∏ i ∈ Finset.univ \ s, ∑ b : β, g i b := by
  rw [← Finset.prod_univ_sum, ← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]

private lemma sum_piSingleOn_mul_eval {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (s : Finset ι) (f : ι → β) (g : ι → β → ℝ) (hsum : ∀ i, ∑ b : β, g i b = 1)
    (eval : β → ℝ) (k₀ : ι) (hk₀ : k₀ ∉ s) :
    ∑ q ∈ Fintype.piFinset (fun i ↦ if i ∈ s then {f i} else Finset.univ),
      (∏ i, g i (q i)) * eval (q k₀) =
      (∏ i ∈ s, g i (f i)) * ∑ b : β, eval b * g k₀ b := by
  have hprod : ∀ q : ι → β, (∏ i, g i (q i)) * eval (q k₀) =
      ∏ i, (if i = k₀ then eval (q i) else 1) * g i (q i) := fun q ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, mul_comm]
  rw [Finset.sum_congr rfl fun q _ ↦ hprod q,
    sum_piSingleOn_prod s f (fun i b ↦ (if i = k₀ then eval b else 1) * g i b)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by
      simp only [show i ≠ k₀ from fun h ↦ hk₀ (h ▸ hi), ↓reduceIte, one_mul]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₀⟩),
      Finset.prod_eq_one (fun i hi ↦ by
        simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, one_mul, hsum i]), mul_one]
    simp only [↓reduceIte]

/-! ### 3. Filtration, Law Pushforward, and Exact Fiber Conditional Expectation -/

section MeasureSection

/-- Pushforward of `oneStepPMF` under `nextWeightFin` equals the weight chain transition law. -/
theorem map_nextWeightFin_oneStepPMF {n : ℕ}
    (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) :
    (oneStepPMF hK w₀).toMeasure.map nextWeightFin = weightChainMarkovKernel hn hK w₀ := by
  refine Measure.ext_of_singleton fun ℓ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ℓ),
    weightChainMarkovKernel_apply_singleton,
    (oneStepPMF hK w₀).toMeasure_apply MeasurableSet.of_discrete]
  have hpre : (nextWeightFin ⁻¹' ({ℓ} : Set (Fin (n + 1)))) =
      ((Finset.univ.filter fun ω : StepOutcome n ↦ nextWeightFin ω = ℓ) : Finset _) := by
    ext ω; simp
  rw [hpre, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.sum_filter]
  simp_rw [oneStepPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
    mul_nonneg (by positivity) (oneStepPairWeight_nonneg hK _ ω)]
  congr 1
  have hsum :
      (∑ ω ∈ Finset.univ.filter (fun ω : StepOutcome n ↦ nextWeightFin ω = ℓ),
        (n.factorial : ℝ)⁻¹ * oneStepPairWeight K (canonicalWeightString n w₀.1) ω) =
      (∑ σ : Equiv.Perm (Fin n),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (n / 2) → Bool × Bool ↦
          ∑ k : Fin (n / 2), twoBitWeight (q k) = ℓ.1),
          oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q)) / (n.factorial : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [div_eq_mul_inv, mul_comm (n.factorial : ℝ)⁻¹]
    congr 1
  rw [hsum, weightChainKernel_def]
  simp only [Nat.lt_succ_iff.mp w₀.2, ↓reduceIte, stringChainKernel_def, ← Finset.sum_div]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.sum_bij (fun q _ ↦ (stringToPairsEquiv hn σ).symm q) ?_
    (fun _ _ _ _ h ↦ (stringToPairsEquiv hn σ).symm.injective h) ?_ ?_
  · intro q hq; rw [Finset.mem_filter] at hq ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← sum_twoBitWeight_pairs hn σ ((stringToPairsEquiv hn σ).symm q), ← hq.2]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa only [stringToPairsEquiv_apply] using
        congrArg twoBitWeight (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) k)
  · intro z hz; rw [Finset.mem_filter] at hz
    refine ⟨stringToPairsEquiv hn σ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (stringToPairsEquiv hn σ).symm_apply_apply z⟩
    simp only [stringToPairsEquiv_apply]
    rw [sum_twoBitWeight_pairs hn σ z, hz.2]
  · intro q _
    rw [oneStepPairWeight, stringChainCondProb_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hq := (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) k).symm
    simp only [stringToPairsEquiv_apply] at hq
    exact congrArg (K _) hq

/-- Expectation of `nextWeightReal` under `oneStepPMF` equals `oneStepExpectedWeight`. -/
theorem integral_nextWeightReal {n : ℕ}
    (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) :
    ∫ ω, nextWeightReal ω ∂(oneStepPMF hK w₀).toMeasure = oneStepExpectedWeight n K w₀.1 := by
  have hmap : ∫ ω, ((nextWeightFin ω).1 : ℝ) ∂(oneStepPMF hK w₀).toMeasure =
      ∫ ℓ : Fin (n + 1), (ℓ.1 : ℝ) ∂((oneStepPMF hK w₀).toMeasure.map nextWeightFin) := by
    symm
    exact integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable
  have hkern : weightChainMarkovKernel hn hK w₀ = (weightChainPMF hn hK w₀).toMeasure := by
    refine Measure.ext_of_singleton fun ℓ ↦ ?_
    rw [weightChainMarkovKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), weightChainPMF_apply]
  have hnext : nextWeightReal = fun ω : StepOutcome n ↦ ((nextWeightFin ω).1 : ℝ) := rfl
  rw [hnext, hmap, map_nextWeightFin_oneStepPMF hn hK w₀, hkern, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, weightChainPMF_apply,
    ENNReal.toReal_ofReal (weightChainKernel_nonneg hK _ _), mul_comm _ (_ : ℝ)]
  exact Fin.sum_univ_eq_sum_range (fun ℓ ↦ (ℓ : ℝ) * weightChainKernel n K w₀.1 ℓ) (n + 1)

/-- Sequential pair-exposure filtration $(\mathcal{F}_i)_{i \ge 0}$ generated by `revealPrefix`. -/
def revealFiltration {n : ℕ}
    (hn : Even n) (w₀ : Fin (n + 1)) :
    Filtration ℕ (inferInstance : MeasurableSpace (StepOutcome n)) where
  seq i := MeasurableSpace.comap (revealPrefix hn w₀ i) ⊤
  mono' i j hij := by
    dsimp only
    let proj : (Fin w₀.1 → Option ((Fin n × Fin n) × (Bool × Bool))) →
        (Fin w₀.1 → Option ((Fin n × Fin n) × (Bool × Bool))) :=
      fun f r ↦ if r.1 < i then f r else none
    have hcomp : revealPrefix hn w₀ i = proj ∘ revealPrefix hn w₀ j := by
      ext ω r; simp only [Function.comp_apply, revealPrefix, proj]
      split_ifs with h₁ h₂ <;> first | rfl | omega
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ _ _ := MeasurableSet.of_discrete

/-- At step `0`, the exposure filtration `revealFiltration` is the trivial `⊥` $\sigma$-algebra. -/
lemma revealFiltration_zero {n : ℕ}
    (hn : Even n) (w₀ : Fin (n + 1)) :
    revealFiltration hn w₀ 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro s ⟨t, _, rfl⟩
  have hconst : revealPrefix hn w₀ 0 = fun _ _ ↦ none := by ext ω j; simp [revealPrefix]
  rw [hconst]
  by_cases h : (fun _ : Fin w₀.1 ↦ (none : Option ((Fin n × Fin n) × (Bool × Bool)))) ∈ t
  · rw [show (fun _ : StepOutcome n ↦ fun _ : Fin w₀.1 ↦
        (none : Option ((Fin n × Fin n) × (Bool × Bool)))) ⁻¹' t = Set.univ from by ext; simp [h]]
    exact @MeasurableSet.univ (StepOutcome n) ⊥
  · rw [show (fun _ : StepOutcome n ↦ fun _ : Fin w₀.1 ↦
        (none : Option ((Fin n × Fin n) × (Bool × Bool)))) ⁻¹' t = ∅ from by ext; simp [h]]
    exact @MeasurableSet.empty (StepOutcome n) ⊥

/-- Fiber sets of `revealPrefix` at time `t` are `revealFiltration hn w₀ t`-measurable. -/
lemma measurableSet_revealFiltration_fiber {n : ℕ}
    (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ) (ω₀ : StepOutcome n) :
    MeasurableSet[revealFiltration hn w₀ t]
      ((Finset.univ.filter fun ω ↦ revealPrefix hn w₀ t ω = revealPrefix hn w₀ t ω₀) :
        Set (StepOutcome n)) :=
  ⟨{revealPrefix hn w₀ t ω₀}, trivial, by ext ω; simp⟩

/-- Any function strongly measurable with respect to `comap g ⊤` is constant on fibers of `g`. -/
lemma eq_of_stronglyMeasurable_comap {α β : Type*} {g : α → β} {f : α → ℝ}
    (hf : StronglyMeasurable[MeasurableSpace.comap g ⊤] f) {a b : α} (hab : g a = g b) :
    f a = f b := by
  rcases hf.measurable (measurableSet_singleton (f a)) with ⟨s, _, hs⟩
  have hb : b ∈ g ⁻¹' s := by
    have ha : a ∈ g ⁻¹' s := hs ▸ Set.mem_singleton (f a)
    simpa only [Set.mem_preimage, ← hab] using ha
  rw [hs] at hb; exact (Set.mem_singleton_iff.mp hb).symm

/-- Strongly measurable with respect to `revealFiltration hn w₀ t` implies constant on
`revealPrefix hn w₀ t` fibers. -/
lemma eq_of_stronglyMeasurable_revealFiltration {n : ℕ}
    (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ) {f : StepOutcome n → ℝ}
    (hf : StronglyMeasurable[revealFiltration hn w₀ t] f) {a b : StepOutcome n}
    (hab : revealPrefix hn w₀ t a = revealPrefix hn w₀ t b) : f a = f b :=
  eq_of_stronglyMeasurable_comap hf hab

/-- Any discrete `PMF` measure is almost surely supported on `p.support`. -/
lemma ae_mem_support_pmf {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) : ∀ᵐ a ∂p.toMeasure, a ∈ p.support := by
  rw [ae_iff, p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete]
  exact disjoint_compl_right

/-- Finite-set integral against a `PMF` measure on a finite discrete space. -/
lemma setIntegral_pmf {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (s : Finset α) (f : α → ℝ) :
    ∫ a in (s : Set α), f a ∂p.toMeasure = ∑ a ∈ s, (p a).toReal * f a := by
  rw [setIntegral_finset s (Integrable.of_finite.integrableOn)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Almost-everywhere endpoint identity $\mathbb{E}[W \mid \mathcal{F}_{w_0}] = W$. -/
theorem condExp_end_ae_eq_nextWeightReal {n : ℕ}
    (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) :
    (oneStepPMF hK w₀).toMeasure[nextWeightReal | revealFiltration hn w₀ w₀.1] =ᵐ[
      (oneStepPMF hK w₀).toMeasure] nextWeightReal := by
  let fromPref : (Fin w₀.1 → Option ((Fin n × Fin n) × (Bool × Bool))) → ℝ := fun r ↦
    ∑ x ∈ (Finset.univ : Finset (Fin w₀.1)).biUnion (fun j ↦ (r j).toFinset),
      (twoBitWeight x.2 : ℝ)
  let expW : StepOutcome n → ℝ := fun ω ↦ fromPref (revealPrefix hn w₀ w₀.1 ω)
  have hexp_meas : StronglyMeasurable[revealFiltration hn w₀ w₀.1] expW :=
    Measurable.stronglyMeasurable fun s _ ↦ ⟨fromPref ⁻¹' s, trivial, rfl⟩
  have hae : nextWeightReal =ᵐ[(oneStepPMF hK w₀).toMeasure] expW := by
    filter_upwards [ae_mem_support_pmf (oneStepPMF hK w₀)] with ω hω
    have hsupp := (mem_support_oneStepPMF_iff hK w₀ ω).mp hω
    have hbi : (Finset.univ : Finset (Fin w₀.1)).biUnion
        (fun j ↦ (revealPrefix hn w₀ w₀.1 ω j).toFinset) = revealedRecords hn w₀ w₀.1 ω := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, revealPrefix,
        Option.mem_toFinset, Option.mem_def, revealedRecords, Finset.mem_image, Finset.mem_filter]
      constructor <;> rintro ⟨j, hj⟩
      · exact ⟨j, j.2, by simpa only [j.2, ↓reduceIte, Option.some.injEq] using hj⟩
      · exact ⟨j, by simpa only [j.2, ↓reduceIte, Option.some.injEq] using hj.2⟩
    have hrec_img := image_revealedSlots_eq_revealedRecords hn w₀ w₀.1 ω
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩) ω.2 (fun _ _ ↦ rfl)
    have hexp_eq : expW ω = ∑ k ∈ revealedSlots hn w₀ w₀.1 ω.1, (twoBitWeight (ω.2 k) : ℝ) := by
      dsimp [expW, fromPref]
      rw [hbi, ← hrec_img, Finset.sum_image (injOn_pairRecord ω.1 ω.2 _)]
    rw [hexp_eq, nextWeightReal, nextWeightNat]; push_cast
    rw [← Finset.sum_sdiff (Finset.subset_univ (revealedSlots hn w₀ w₀.1 ω.1)), add_eq_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := (Finset.mem_sdiff.mp hk).2
    have hge1 : ¬(ω.1 (pairFirstIdx k)).1 < w₀.1 := fun hlt ↦ hk' (Finset.mem_image.mpr
      ⟨⟨_, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        pairIndexAt_eq_of_mem hn ω.1 (Or.inl rfl)⟩)
    have hge2 : ¬(ω.1 (pairSecondIdx k)).1 < w₀.1 := fun hlt ↦ hk' (Finset.mem_image.mpr
      ⟨⟨_, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        pairIndexAt_eq_of_mem hn ω.1 (Or.inr rfl)⟩)
    have h00 : (canonicalWeightString n w₀.1 (ω.1 (pairFirstIdx k)),
        canonicalWeightString n w₀.1 (ω.1 (pairSecondIdx k))) = (false, false) := by
      ext <;> simp [canonicalWeightString_def, hge1, hge2]
    have hpos := hsupp k; rw [h00] at hpos
    have hq : ω.2 k = (false, false) := by
      by_contra hne; rw [hK.zero_to_nonzero hne] at hpos; exact lt_irrefl 0 hpos
    simp [hq]
  refine (condExp_congr_ae hae).trans ?_
  rw [condExp_of_stronglyMeasurable ((revealFiltration hn w₀).le w₀.1) hexp_meas .of_finite]
  exact hae.symm

private noncomputable def fiberFixedOut {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) (σ : Equiv.Perm (Fin n)) (k : Fin (n / 2)) : Bool × Bool :=
  if hk : k ∈ revealedSlots hn w₀ t σ then
    ω₀.2 (pairIndexAt hn ω₀.1 (vertIdx w₀ (Finset.mem_image.mp hk).choose))
  else (false, false)

private lemma fiberFixedOut_eq {n : ℕ} (hn : Even n) (w₀ : Fin (n + 1)) (t : ℕ)
    (ω₀ : StepOutcome n) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ permFiber hn w₀ t ω₀)
    (j : Fin w₀.1) (hj : j.1 < t) :
    fiberFixedOut hn w₀ t ω₀ σ (pairIndexAt hn σ (vertIdx w₀ j)) =
      ω₀.2 (pairIndexAt hn ω₀.1 (vertIdx w₀ j)) := by
  have hk : pairIndexAt hn σ (vertIdx w₀ j) ∈ revealedSlots hn w₀ t σ :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  simp only [fiberFixedOut, hk, ↓reduceDIte]
  have hspec := (Finset.mem_image.mp hk).choose_spec
  have hσ' := (Finset.mem_filter.mp hσ).2
  have hj_eq : pairIndexAt hn ω₀.1 (vertIdx w₀ (Finset.mem_image.mp hk).choose) =
      pairIndexAt hn ω₀.1 (vertIdx w₀ j) := by
    rw [pairIndexAt_eq_iff_orderedPairAt_eq, ← hσ' _ (Finset.mem_filter.mp hspec.1).2,
      ← hσ' j hj, ← pairIndexAt_eq_iff_orderedPairAt_eq]
    exact hspec.2
  rw [hj_eq]

private lemma fiber_inner_sums {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (t : ℕ) (ω₀ : StepOutcome n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ permFiber hn w₀ t ω₀) :
    (∑ q ∈ Fintype.piFinset (fun k ↦ if k ∈ revealedSlots hn w₀ t σ
        then {fiberFixedOut hn w₀ t ω₀ σ k} else Finset.univ),
      oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) =
      prefixProb hn K w₀ t ω₀) ∧
    (∑ q ∈ Fintype.piFinset (fun k ↦ if k ∈ revealedSlots hn w₀ t σ
        then {fiberFixedOut hn w₀ t ω₀ σ k} else Finset.univ),
      oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * nextWeightReal (σ, q) =
      prefixProb hn K w₀ t ω₀ *
        (revealedWeight hn w₀ t ω₀ + unrevealedExpected hn K w₀ t σ)) := by
  let fixed := fiberFixedOut hn w₀ t ω₀ σ
  have hrec_img : (revealedSlots hn w₀ t σ).image
      (fun k ↦ ((σ (pairFirstIdx k), σ (pairSecondIdx k)), fixed k)) =
      revealedRecords hn w₀ t ω₀ :=
    image_revealedSlots_eq_revealedRecords hn w₀ t ω₀ hσ fixed (fiberFixedOut_eq hn w₀ t ω₀ hσ)
  have hrec_prod : ∏ k ∈ revealedSlots hn w₀ t σ,
      K (canonicalWeightString n w₀.1 (σ (pairFirstIdx k)),
         canonicalWeightString n w₀.1 (σ (pairSecondIdx k))) (fixed k) =
      prefixProb hn K w₀ t ω₀ := by
    rw [prefixProb, ← hrec_img, Finset.prod_image (injOn_pairRecord σ fixed _)]
  have hrec_sum : ∑ k ∈ revealedSlots hn w₀ t σ, (twoBitWeight (fixed k) : ℝ) =
      revealedWeight hn w₀ t ω₀ := by
    rw [revealedWeight, ← hrec_img, Finset.sum_image (injOn_pairRecord σ fixed _)]
  have hmass : ∑ q ∈ Fintype.piFinset
        (fun k ↦ if k ∈ revealedSlots hn w₀ t σ then {fixed k} else Finset.univ),
      oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) = prefixProb hn K w₀ t ω₀ := by
    simp_rw [oneStepPairWeight]
    rw [sum_piSingleOn_prod, hrec_prod, Finset.prod_eq_one (fun _ _ ↦ hK.row_sum _), mul_one]
  refine ⟨hmass, ?_⟩
  simp_rw [nextWeightReal, nextWeightNat]; push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_sum_compl (revealedSlots hn w₀ t σ)]
  have hL : ∑ k₀ ∈ revealedSlots hn w₀ t σ,
      ∑ q ∈ Fintype.piFinset
          (fun k ↦ if k ∈ revealedSlots hn w₀ t σ then {fixed k} else Finset.univ),
        oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * (twoBitWeight (q k₀) : ℝ) =
      prefixProb hn K w₀ t ω₀ * revealedWeight hn w₀ t ω₀ := by
    have ht : ∀ k₀ ∈ revealedSlots hn w₀ t σ,
        ∑ q ∈ Fintype.piFinset
            (fun k ↦ if k ∈ revealedSlots hn w₀ t σ then {fixed k} else Finset.univ),
          oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * (twoBitWeight (q k₀) : ℝ) =
        prefixProb hn K w₀ t ω₀ * (twoBitWeight (fixed k₀) : ℝ) := fun k₀ hk₀ ↦ by
      rw [Finset.sum_congr rfl fun q hq ↦ by
        have := (Fintype.mem_piFinset.mp hq) k₀
        simp only [hk₀, ↓reduceIte, Finset.mem_singleton] at this; rw [this],
        ← Finset.sum_mul, hmass]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, hrec_sum]
  have hR : ∑ k₀ ∈ (revealedSlots hn w₀ t σ)ᶜ,
      ∑ q ∈ Fintype.piFinset
          (fun k ↦ if k ∈ revealedSlots hn w₀ t σ then {fixed k} else Finset.univ),
        oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * (twoBitWeight (q k₀) : ℝ) =
      prefixProb hn K w₀ t ω₀ * unrevealedExpected hn K w₀ t σ := by
    have ht : ∀ k₀ ∈ (revealedSlots hn w₀ t σ)ᶜ,
        ∑ q ∈ Fintype.piFinset
            (fun k ↦ if k ∈ revealedSlots hn w₀ t σ then {fixed k} else Finset.univ),
          oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * (twoBitWeight (q k₀) : ℝ) =
        prefixProb hn K w₀ t ω₀ * expectedTwoBitWeight K
          (canonicalWeightString n w₀.1 (σ (pairFirstIdx k₀)),
           canonicalWeightString n w₀.1 (σ (pairSecondIdx k₀))) := fun k₀ hk₀ ↦ by
      simp_rw [oneStepPairWeight]
      rw [sum_piSingleOn_mul_eval (revealedSlots hn w₀ t σ) fixed
        (fun k b ↦ K (canonicalWeightString n w₀.1 (σ (pairFirstIdx k)),
          canonicalWeightString n w₀.1 (σ (pairSecondIdx k))) b)
        (fun _ ↦ hK.row_sum _) (fun b ↦ (twoBitWeight b : ℝ)) k₀ (Finset.mem_compl.mp hk₀),
        hrec_prod]
      rfl
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
    congr 1
  rw [hL, hR, ← mul_add]

/-- Exact fiber formula for the Doob conditional expectation $\mathbb{E}[W \mid \mathcal{F}_t]$
at any support outcome `ω₀`. -/
theorem condExp_fiber_formula {n : ℕ}
    (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (t : ℕ) {ω₀ : StepOutcome n}
    (hω₀ : ω₀ ∈ (oneStepPMF hK w₀).support) :
    (oneStepPMF hK w₀).toMeasure[nextWeightReal | revealFiltration hn w₀ t] ω₀ =
      revealedWeight hn w₀ t ω₀ +
        (∑ σ ∈ permFiber hn w₀ t ω₀, unrevealedExpected hn K w₀ t σ) /
          ((permFiber hn w₀ t ω₀).card : ℝ) := by
  let μ := (oneStepPMF hK w₀).toMeasure
  let fibFin : Finset (StepOutcome n) :=
    Finset.univ.filter fun ω ↦ revealPrefix hn w₀ t ω = revealPrefix hn w₀ t ω₀
  have hfib_meas : MeasurableSet[revealFiltration hn w₀ t] (fibFin : Set (StepOutcome n)) :=
    measurableSet_revealFiltration_fiber hn w₀ t ω₀
  have hce_int := setIntegral_condExp ((revealFiltration hn w₀).le t)
    (Integrable.of_finite : Integrable nextWeightReal μ) hfib_meas
  have hconst : ∫ ω in (fibFin : Set (StepOutcome n)),
      μ[nextWeightReal | revealFiltration hn w₀ t] ω ∂μ =
      μ.real (fibFin : Set (StepOutcome n)) *
        μ[nextWeightReal | revealFiltration hn w₀ t] ω₀ := by
    have heq : Set.EqOn (μ[nextWeightReal | revealFiltration hn w₀ t])
        (fun _ ↦ μ[nextWeightReal | revealFiltration hn w₀ t] ω₀) (fibFin : Set (StepOutcome n)) :=
      fun ω hω ↦ eq_of_stronglyMeasurable_revealFiltration hn w₀ t stronglyMeasurable_condExp
        (Finset.mem_filter.mp hω).2
    rw [setIntegral_congr_fun ((revealFiltration hn w₀).le t _ hfib_meas) heq,
      setIntegral_const, smul_eq_mul]
  have hq_mem : ∀ σ q, revealPrefix hn w₀ t (σ, q) = revealPrefix hn w₀ t ω₀ ↔
      σ ∈ permFiber hn w₀ t ω₀ ∧
      q ∈ Fintype.piFinset (fun k ↦ if k ∈ revealedSlots hn w₀ t σ
        then {fiberFixedOut hn w₀ t ω₀ σ k} else Finset.univ) := fun σ q ↦ by
    simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      revealPrefix, Fintype.mem_piFinset]
    constructor
    · intro h
      have hσ : ∀ j : Fin w₀.1, j.1 < t →
          orderedPairAt hn σ (vertIdx w₀ j) = orderedPairAt hn ω₀.1 (vertIdx w₀ j) := fun j hj ↦
        congrArg Prod.fst (by
          have hj' := h j; simp only [hj, ↓reduceIte, Option.some.injEq, pairStepRecord] at hj'
          exact hj')
      refine ⟨hσ, fun k ↦ ?_⟩
      split_ifs with hk
      · rw [Finset.mem_singleton]
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have hj' := (Finset.mem_filter.mp hj).2
        have hq' := congrArg Prod.snd (by
          have hj'' := h j; simp only [hj', ↓reduceIte, Option.some.injEq, pairStepRecord] at hj''
          exact hj'')
        exact hq'.trans (fiberFixedOut_eq hn w₀ t ω₀
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩) j hj').symm
      · exact Finset.mem_univ _
    · rintro ⟨hσ, hq⟩ j
      split_ifs with hj
      · have hk : pairIndexAt hn σ (vertIdx w₀ j) ∈ revealedSlots hn w₀ t σ :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
        have hqk := hq (pairIndexAt hn σ (vertIdx w₀ j))
        simp only [hk, ↓reduceIte, Finset.mem_singleton] at hqk
        simp only [Option.some.injEq, pairStepRecord]
        exact Prod.ext (hσ j hj)
          (hqk.trans (fiberFixedOut_eq hn w₀ t ω₀
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩) j hj))
      · rfl
  have hfib_sum (F : StepOutcome n → ℝ) :
      ∑ ω ∈ fibFin, (oneStepPMF hK w₀ ω).toReal * F ω =
      (n.factorial : ℝ)⁻¹ * ∑ σ ∈ permFiber hn w₀ t ω₀,
        ∑ q ∈ Fintype.piFinset (fun k ↦ if k ∈ revealedSlots hn w₀ t σ
          then {fiberFixedOut hn w₀ t ω₀ σ k} else Finset.univ),
          oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * F (σ, q) := by
    simp_rw [oneStepPMF_toReal]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hno : ∀ σ ∉ permFiber hn w₀ t ω₀, ∑ q : Fin (n / 2) → Bool × Bool,
        (if revealPrefix hn w₀ t (σ, q) = revealPrefix hn w₀ t ω₀ then (n.factorial : ℝ)⁻¹ *
          oneStepPairWeight K (canonicalWeightString n w₀.1) (σ, q) * F (σ, q) else 0) = 0 :=
      fun σ hσ ↦ Finset.sum_eq_zero fun q _ ↦ by
        simp [show revealPrefix hn w₀ t (σ, q) ≠ revealPrefix hn w₀ t ω₀ from
          fun hm ↦ hσ ((hq_mem σ q).mp hm).1]
    rw [← Finset.sum_filter_of_ne (p := fun σ ↦ σ ∈ permFiber hn w₀ t ω₀)
      (fun σ _ hne ↦ by by_contra hns; exact hne (hno σ hns))]
    simp_rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [← Finset.sum_filter (s := Finset.univ)]
    have hsub : Finset.univ.filter (fun q ↦ revealPrefix hn w₀ t (σ, q) = revealPrefix hn w₀ t ω₀) =
        Fintype.piFinset (fun k ↦ if k ∈ revealedSlots hn w₀ t σ
          then {fiberFixedOut hn w₀ t ω₀ σ k} else Finset.univ) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq_mem σ q, hσ]
    rw [hsub]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfib_mass : μ.real (fibFin : Set (StepOutcome n)) =
      (n.factorial : ℝ)⁻¹ * prefixProb hn K w₀ t ω₀ * ((permFiber hn w₀ t ω₀).card : ℝ) := by
    have h1 := setIntegral_const (μ := μ) (s := (fibFin : Set (StepOutcome n))) (1 : ℝ)
    rw [smul_eq_mul, mul_one, setIntegral_pmf] at h1
    rw [← h1, hfib_sum (fun _ ↦ (1 : ℝ)), Finset.sum_congr rfl fun σ hσ ↦ by
      simp_rw [mul_one]; exact (fiber_inner_sums hn hK w₀ t ω₀ hσ).1,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hfib_weight : ∫ ω in (fibFin : Set (StepOutcome n)), nextWeightReal ω ∂μ =
      (n.factorial : ℝ)⁻¹ * prefixProb hn K w₀ t ω₀ *
        (((permFiber hn w₀ t ω₀).card : ℝ) * revealedWeight hn w₀ t ω₀ +
          ∑ σ ∈ permFiber hn w₀ t ω₀, unrevealedExpected hn K w₀ t σ) := by
    rw [setIntegral_pmf, hfib_sum nextWeightReal,
      Finset.sum_congr rfl fun σ hσ ↦ (fiber_inner_sums hn hK w₀ t ω₀ hσ).2,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hpp_pos : 0 < prefixProb hn K w₀ t ω₀ := Finset.prod_pos fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact (mem_support_oneStepPMF_iff hK w₀ ω₀).mp hω₀ _
  have hcard_pos : 0 < ((permFiber hn w₀ t ω₀).card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨ω₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩⟩
  have hmass_ne : μ.real (fibFin : Set (StepOutcome n)) ≠ 0 := by
    rw [hfib_mass]
    have hfac : (0 : ℝ) < (n.factorial : ℝ)⁻¹ := by positivity
    positivity
  have heq : μ.real (fibFin : Set (StepOutcome n)) *
      μ[nextWeightReal | revealFiltration hn w₀ t] ω₀ =
      μ.real (fibFin : Set (StepOutcome n)) *
        (revealedWeight hn w₀ t ω₀ +
          (∑ σ ∈ permFiber hn w₀ t ω₀, unrevealedExpected hn K w₀ t σ) /
            ((permFiber hn w₀ t ω₀).card : ℝ)) := by
    rw [← hconst, hce_int, hfib_weight, hfib_mass]; field_simp [hcard_pos.ne']
  exact mul_left_cancel₀ hmass_ne heq

end MeasureSection

end Papers.arxiv_2608_18536
