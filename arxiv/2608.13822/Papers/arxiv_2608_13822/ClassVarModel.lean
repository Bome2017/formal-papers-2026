module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.ReducedModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Class-Variable Transformation, Hierarchical Binary Prior, and Fiber Reduction

Formalizes the binary outcome encoding, the class-variable involution `classVar_involutive`,
product-measure marginal identities, the hierarchical binary-outcome prior `bayesModelPMF`,
design ancillarity (`bayesModelPMF_map_classVar`), and the fiber-reduction identity
`experimentRisk_bre_opt` for `(BRE(1/2), Opt)` from Section 2
(`sec:reduction_to_simplified_model`) and the proof of `thm:minimax_risk_reduction` in
`arXiv:2608.13822`.

## Source correspondence

* `main.tex`:
  - Section 2 (`sec:reduction_to_simplified_model`), lines 137–160: `classVar_involutive`,
    `bayesModelPMF`, `bayesModelPMF_apply`, `bayesModelPMF_map_classVar`,
    `sate_eq_iteEstimand_of_mem_bayesModelPMF`.
  - Proof of `thm:minimax_risk_reduction`, lines 508–541: `experimentRisk_bre_opt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_13822

/-! ### Part 1: Binary Outcome Encoding, Class-Variable Involution, and Product Sums -/

/-- Converts a vector of Boolean pairs into `{0, 1}`-valued potential outcomes. -/
def boolPairToPotential {n : ℕ} (B : Fin n → Bool × Bool) : PotentialOutcomes n :=
  fun i ↦ (if (B i).1 then 1 else 0, if (B i).2 then 1 else 0)

/-- Definitional unfolding of `boolPairToPotential`. -/
lemma boolPairToPotential_def {n : ℕ} (B : Fin n → Bool × Bool) :
    boolPairToPotential B = fun i ↦ (if (B i).1 then 1 else 0, if (B i).2 then 1 else 0) := by
  ext i <;> simp only [boolPairToPotential]

/-- Pointwise evaluation of `boolPairToPotential`. -/
@[simp]
lemma boolPairToPotential_apply {n : ℕ} (B : Fin n → Bool × Bool) (i : Fin n) :
    boolPairToPotential B i = (if (B i).1 then 1 else 0, if (B i).2 then 1 else 0) := by
  simp only [boolPairToPotential]

/-- Every potential outcome table induced by `boolPairToPotential` is binary. -/
lemma isBinaryOutcomes_boolPairToPotential {n : ℕ} (B : Fin n → Bool × Bool) :
    IsBinaryOutcomes (boolPairToPotential B) :=
  (isBinaryOutcomes_iff _).mpr fun i ↦ by
    cases (B i).1 <;> cases (B i).2 <;> simp [boolPairToPotential_apply]

/-- Equivalence between `Fin n → Bool × Bool` and `{0, 1}`-valued potential outcomes. -/
def binaryOutcomesEquiv (n : ℕ) :
    (Fin n → Bool × Bool) ≃ {P : PotentialOutcomes n // IsBinaryOutcomes P} where
  toFun B := ⟨boolPairToPotential B, isBinaryOutcomes_boolPairToPotential B⟩
  invFun P i := (decide ((P.1 i).1 = 1), decide ((P.1 i).2 = 1))
  left_inv B := funext fun i ↦ Prod.ext
    (by cases h1 : (B i).1 <;> simp [boolPairToPotential_apply, h1])
    (by cases h2 : (B i).2 <;> simp [boolPairToPotential_apply, h2])
  right_inv P := Subtype.ext <| funext fun i ↦ by
    rcases (isBinaryOutcomes_iff _).mp P.2 i with ⟨h1 | h1, h2 | h2⟩ <;>
      exact Prod.ext
        (by simp [boolPairToPotential_apply, h1]) (by simp [boolPairToPotential_apply, h2])

/-- Underlying potential outcomes table of `binaryOutcomesEquiv n B`. -/
@[simp]
lemma binaryOutcomesEquiv_apply_val {n : ℕ} (B : Fin n → Bool × Bool) :
    (binaryOutcomesEquiv n B).1 = boolPairToPotential B := by
  simp only [binaryOutcomesEquiv, Equiv.coe_fn_mk]

/-- Scoped `Fintype` instance on binary potential outcomes via `binaryOutcomesEquiv`. -/
noncomputable scoped instance instFintypeBinaryOutcomes (n : ℕ) :
    Fintype {P : PotentialOutcomes n // IsBinaryOutcomes P} :=
  Fintype.ofEquiv _ (binaryOutcomesEquiv n)

/-- Scoped `Nonempty` instance on binary potential outcomes. -/
scoped instance instNonemptyBinaryOutcomes (n : ℕ) :
    Nonempty {P : PotentialOutcomes n // IsBinaryOutcomes P} :=
  ⟨⟨fun _ ↦ (0, 0), (isBinaryOutcomes_iff _).mpr fun _ ↦ by simp⟩⟩

/-- Number of `true` coordinates of a Boolean vector, valued in `Fin (n + 1)`. -/
def countTrue {n : ℕ} (s : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ s i = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Underlying natural-number value of `countTrue`. -/
lemma countTrue_val {n : ℕ} (s : Fin n → Bool) :
    (countTrue s).1 = (Finset.univ.filter fun i : Fin n ↦ s i = true).card := by
  simp only [countTrue]

/-- Embeds a Boolean vector `s : Fin n → Bool` into `Fin n → ℝ` via `0`/`1`. -/
def boolToReal {n : ℕ} (s : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if s i then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
lemma boolToReal_def {n : ℕ} (s : Fin n → Bool) :
    boolToReal s = fun i ↦ if s i then 1 else 0 := by
  ext i; simp only [boolToReal]

/-- Pointwise evaluation of `boolToReal`. -/
@[simp]
lemma boolToReal_apply {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    boolToReal s i = if s i then 1 else 0 := by
  simp only [boolToReal]

private lemma classVar_isBinary {n : ℕ} (a : Fin n → Bool) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, y i = 0 ∨ y i = 1) (i : Fin n) :
    classVar a y i = 0 ∨ classVar a y i = 1 := by
  rcases hy i with hi | hi <;> cases ha : a i <;> simp [classVar_apply, hi, ha]

/-- Observed outcomes of a binary potential outcome table lie in `{0, 1}`. -/
lemma observedOutcome_isBinary {n : ℕ} (a : Fin n → Bool) {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) (i : Fin n) :
    observedOutcome P a i = 0 ∨ observedOutcome P a i = 1 := by
  rcases (isBinaryOutcomes_iff _).mp hP i with ⟨h1, h2⟩
  cases ha : a i <;> simp [observedOutcome_apply, ha, h1, h2]

/-- Agreement between `classVarCount` and `countTrue` of the `classVar = 1` indicator. -/
lemma classVarCount_eq_countTrue {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    classVarCount a y = countTrue (fun i ↦ decide (classVar a y i = 1)) := by
  ext
  rw [classVarCount_def, countTrue_val]
  simp only [decide_eq_true_eq]

/-- Recovering `classVar a y` from `boolToReal` on binary vectors `y`. -/
lemma boolToReal_decide_classVar {n : ℕ} (a : Fin n → Bool) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, y i = 0 ∨ y i = 1) :
    boolToReal (fun i ↦ decide (classVar a y i = 1)) = classVar a y := by
  ext i
  rcases classVar_isBinary a hy i with h | h <;>
    · simp only [boolToReal_apply, h]; norm_num

/-- The class-variable transformation `y ↦ classVar a y` is an involution for every `a`. -/
@[simp]
theorem classVar_involutive {n : ℕ} (a : Fin n → Bool) (y : Fin n → ℝ) :
    classVar a (classVar a y) = y := by
  ext i; cases ha : a i <;> simp [classVar_apply, ha]

/-- Coordinate marginal identity for a product of normalized coordinate weights. -/
lemma prod_weighted_coord_marginal {n : ℕ} {α : Type*} [Fintype α]
    (w : Fin n → α → ℝ) (hw : ∀ i : Fin n, ∑ x : α, w i x = 1) (i : Fin n) (h : α → ℝ) :
    ∑ B : Fin n → α, (∏ j : Fin n, w j (B j)) * h (B i) = ∑ x : α, w i x * h x := by
  classical
  have h1 : ∀ B : Fin n → α, h (B i) = ∑ x : α, (if B i = x then (1 : ℝ) else 0) * h x :=
    fun B ↦ by simp
  simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ B : Fin n → α,
      (∏ j : Fin n, w j (B j)) * ((if B i = x then (1 : ℝ) else 0) * h x) =
        h x * ∏ j : Fin n,
          (if j = i then (if B j = x then w j (B j) else 0) else w j (B j)) := fun B ↦ by
    have hprod : (∏ j : Fin n, w j (B j)) * (if B i = x then (1 : ℝ) else 0) =
        ∏ j : Fin n, (if j = i then (if B j = x then w j (B j) else 0) else w j (B j)) := by
      by_cases hx : B i = x
      · simp only [hx, ↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte, hx]
        · simp only [hj, ↓reduceIte]
      · simp only [hx, ↓reduceIte, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])).symm
    rw [← mul_assoc, hprod, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun j b ↦ if j = i then (if b = x then w j b else 0) else w j b]
  have hprod_eq :
      (∏ j : Fin n, ∑ b : α,
        if j = i then (if b = x then w j b else 0) else w j b) = w i x := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji, hw j]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod_eq, mul_comm]

/-- Product-of-sums factorization over product spaces `Fin n → α`. -/
lemma prod_weighted_prod {n : ℕ} {α : Type*} [Fintype α]
    (w : Fin n → α → ℝ) (φ : Fin n → α → ℝ) :
    ∑ B : Fin n → α, (∏ j : Fin n, w j (B j)) * (∏ j : Fin n, φ j (B j)) =
      ∏ j : Fin n, ∑ x : α, w j x * φ j x := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j x ↦ w j x * φ j x).symm

/-! ### Part 2: Hierarchical Binary Prior `bayesModelPMF` and Design Ancillarity -/

/-- Case-splitting helper on `Fin 3`. -/
lemma finThree_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private def bayesStepPMF (δ : Fin 3) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun y : Bool × Bool ↦ match δ with
      | 0 => if y = (false, true) then 1 else 0
      | 1 => if y.1 = y.2 then (2 : ℝ≥0∞)⁻¹ else 0
      | 2 => if y = (true, false) then 1 else 0)
    (by
      fin_cases δ
      · simp
      · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num [← two_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      · simp)

private lemma sum_bayesModel_prod {n : ℕ} (Δ : Fin n → Fin 3) :
    ∑ B : Fin n → Bool × Bool, ∏ i : Fin n, bayesStepPMF (Δ i) (B i) = 1 := by
  rw [← Fintype.prod_sum fun (i : Fin n) (y : Bool × Bool) ↦ bayesStepPMF (Δ i) y]
  exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (PMF.tsum_coe _)

/-- Hierarchical binary-outcome prior `π(Δ)` generating `(Y_i(1), Y_i(0))` independently as
`(1, 0)` w.p. `1` if `Δ_i = 1`, `(0, 1)` w.p. `1` if `Δ_i = -1`, and `(0, 0)` or `(1, 1)` w.p.
`1/2` each if `Δ_i = 0`. -/
def bayesModelPMF {n : ℕ} (Δ : Fin n → Fin 3) :
    PMF {P : PotentialOutcomes n // IsBinaryOutcomes P} :=
  (PMF.ofFintype (fun B : Fin n → Bool × Bool ↦ ∏ i : Fin n, bayesStepPMF (Δ i) (B i))
    (sum_bayesModel_prod Δ)).map (binaryOutcomesEquiv n)

private lemma bayesModelPMF_eq_prod_step {n : ℕ} (Δ : Fin n → Fin 3)
    (P : {P : PotentialOutcomes n // IsBinaryOutcomes P}) :
    bayesModelPMF Δ P = ∏ i : Fin n, bayesStepPMF (Δ i) ((binaryOutcomesEquiv n).symm P i) := by
  dsimp only [bayesModelPMF]
  rw [PMF.map_apply]
  have heq : ∀ B : Fin n → Bool × Bool,
      (P = binaryOutcomesEquiv n B) ↔ (B = (binaryOutcomesEquiv n).symm P) :=
    fun B ↦ (Equiv.symm_apply_eq (binaryOutcomesEquiv n)).symm.trans eq_comm
  simp_rw [heq, tsum_ite_eq]
  rw [PMF.ofFintype_apply]

/-- Pointwise evaluation of `bayesModelPMF`. -/
theorem bayesModelPMF_apply {n : ℕ} (Δ : Fin n → Fin 3)
    (P : {P : PotentialOutcomes n // IsBinaryOutcomes P}) :
    bayesModelPMF Δ P = ∏ i : Fin n,
      match Δ i with
      | 0 => if P.1 i = (0, 1) then 1 else 0
      | 1 => if P.1 i = (0, 0) ∨ P.1 i = (1, 1) then (2 : ℝ≥0∞)⁻¹ else 0
      | 2 => if P.1 i = (1, 0) then 1 else 0 := by
  rw [bayesModelPMF_eq_prod_step]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases (isBinaryOutcomes_iff _).mp P.2 i with ⟨h1 | h1, h2 | h2⟩ <;>
    rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ <;>
    simp [bayesStepPMF, binaryOutcomesEquiv, Prod.ext_iff, h1, h2, hΔ]

/-- Single-coordinate class-variable map on `(Y_i(1), Y_i(0)) : Bool × Bool`. -/
def stepClassVar (ai : Bool) (y : Bool × Bool) : Bool :=
  if ai then y.1 else !y.2

/-- Pointwise evaluation of `stepClassVar`. -/
@[simp]
lemma stepClassVar_apply (ai : Bool) (y : Bool × Bool) :
    stepClassVar ai y = if ai then y.1 else !y.2 := by
  simp only [stepClassVar]

/-- Compatibility between `decide (classVar ... = 1)` and `stepClassVar`. -/
lemma decide_classVar_boolPair {n : ℕ} (a : Fin n → Bool)
    (B : Fin n → Bool × Bool) (i : Fin n) :
    decide (classVar a (observedOutcome (boolPairToPotential B) a) i = 1) =
      stepClassVar (a i) (B i) := by
  cases ha : a i <;> cases hb1 : (B i).1 <;> cases hb2 : (B i).2 <;>
    simp [classVar_apply, observedOutcome_apply, boolPairToPotential_apply,
      stepClassVar_apply, ha, hb1, hb2]

/-- Design-ancillarity identity: pushing forward `bayesModelPMF Δ` under the binary class-variable
map `P ↦ (i ↦ decide (classVar a (observedOutcome P.1 a) i = 1))` equals `iteObsPMF Δ` for every
treatment assignment `a`. -/
theorem bayesModelPMF_map_classVar {n : ℕ} (Δ : Fin n → Fin 3) (a : Fin n → Bool) :
    (bayesModelPMF Δ).map (fun P i ↦ decide (classVar a (observedOutcome P.1 a) i = 1)) =
      iteObsPMF Δ := by
  ext s
  rw [PMF.map_apply, tsum_fintype, iteObsPMF_apply]
  rw [Fintype.sum_equiv (binaryOutcomesEquiv n).symm _
    (fun B ↦ if s = (fun i ↦ stepClassVar (a i) (B i)) then
      ∏ i : Fin n, bayesStepPMF (Δ i) (B i) else 0)
    (fun P ↦ by
      have hmap : (fun i ↦ decide (classVar a (observedOutcome P.1 a) i = 1)) =
          fun i ↦ stepClassVar (a i) ((binaryOutcomesEquiv n).symm P i) := funext fun i ↦ by
        have hPeq : P.1 = boolPairToPotential ((binaryOutcomesEquiv n).symm P) :=
          congrArg Subtype.val ((binaryOutcomesEquiv n).apply_symm_apply P).symm
        rw [hPeq, decide_classVar_boolPair]
      rw [hmap, bayesModelPMF_eq_prod_step]
      split_ifs <;> rfl)]
  have hprod_ite : ∀ B : Fin n → Bool × Bool,
      (if s = (fun i ↦ stepClassVar (a i) (B i)) then
        ∏ i : Fin n, bayesStepPMF (Δ i) (B i) else 0) =
      ∏ i : Fin n, if stepClassVar (a i) (B i) = s i then bayesStepPMF (Δ i) (B i) else 0 := by
    intro B
    by_cases hs : s = fun i ↦ stepClassVar (a i) (B i)
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      have hne : ∃ i : Fin n, stepClassVar (a i) (B i) ≠ s i := by
        by_contra hall; push Not at hall; exact hs (funext fun i ↦ (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hne
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)).symm
  simp_rw [hprod_ite]
  rw [← Fintype.prod_sum fun (i : Fin n) (y : Bool × Bool) ↦
    if stepClassVar (a i) y = s i then bayesStepPMF (Δ i) y else 0]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ <;> cases a i <;> cases s i <;>
    simp only [hΔ, Fintype.sum_prod_type, Fintype.sum_bool, bayesStepPMF,
      stepClassVar_apply, PMF.ofFintype_apply, iteStepPMF_zero, iteStepPMF_one,
      iteStepPMF_two] <;>
    norm_num [← two_mul]

/-- Every potential outcome configuration in the support of `bayesModelPMF Δ` has SATE equal to
`iteEstimand Δ`. -/
theorem sate_eq_iteEstimand_of_mem_bayesModelPMF {n : ℕ} {Δ : Fin n → Fin 3}
    {P : {P : PotentialOutcomes n // IsBinaryOutcomes P}}
    (hP : P ∈ (bayesModelPMF Δ).support) :
    sate P.1 = iteEstimand Δ := by
  rw [PMF.mem_support_iff, bayesModelPMF_apply] at hP
  rw [sate_apply, iteEstimand_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfac : (match Δ i with
      | 0 => if P.1 i = (0, 1) then (1 : ℝ≥0∞) else 0
      | 1 => if P.1 i = (0, 0) ∨ P.1 i = (1, 1) then (2 : ℝ≥0∞)⁻¹ else 0
      | 2 => if P.1 i = (1, 0) then 1 else 0) ≠ 0 :=
    fun h0 ↦ hP (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
  · rw [hΔ] at hfac ⊢
    simp only [ite_ne_right_iff] at hfac
    rw [hfac.1]; norm_num
  · rw [hΔ] at hfac ⊢
    simp only [ite_ne_right_iff] at hfac
    rcases hfac.1 with h00 | h11
    · rw [h00]; norm_num
    · rw [h11]; norm_num
  · rw [hΔ] at hfac ⊢
    simp only [ite_ne_right_iff] at hfac
    rw [hfac.1]; norm_num

/-! ### Part 3: Fiber Reduction to the Binomial Model and Risk of `(BRE, Opt)` -/

/-- Projects an ITE vector `Δ : Fin n → Fin 3` to its `(p, q, r)` counts in `ReducedPoint n`. -/
def iteToReduced {n : ℕ} (Δ : Fin n → Fin 3) : ReducedPoint n where
  p := (Finset.univ.filter fun i : Fin n ↦ Δ i = 2).card
  q := (Finset.univ.filter fun i : Fin n ↦ Δ i = 0).card
  r := (Finset.univ.filter fun i : Fin n ↦ Δ i = 1).card
  sum_eq := by
    let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
    let Q := Finset.univ.filter fun i : Fin n ↦ Δ i = 0
    let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
    have huniv : Finset.univ = P ∪ Q ∪ R := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff,
        P, Q, R]
      rcases finThree_cases (Δ i) with h | h | h <;> simp [h]
    have hPQ : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h2 h0 ↦ by simp [h2] at h0
    have hPQR : Disjoint (P ∪ Q) R := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Q] at hi1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hi2
      rcases hi1 with h2 | h0 <;> simp [hi2] at *
    have hcard : P.card + Q.card + R.card = (Finset.univ : Finset (Fin n)).card := by
      conv_rhs => rw [huniv]
      rw [Finset.card_union_of_disjoint hPQR, Finset.card_union_of_disjoint hPQ]
    simpa [Finset.card_fin] using hcard

/-- First coordinate `p` of `iteToReduced Δ`. -/
lemma iteToReduced_p {n : ℕ} (Δ : Fin n → Fin 3) :
    (iteToReduced Δ).p = (Finset.univ.filter fun i : Fin n ↦ Δ i = 2).card := by
  simp only [iteToReduced]

/-- Second coordinate `q` of `iteToReduced Δ`. -/
lemma iteToReduced_q {n : ℕ} (Δ : Fin n → Fin 3) :
    (iteToReduced Δ).q = (Finset.univ.filter fun i : Fin n ↦ Δ i = 0).card := by
  simp only [iteToReduced]

/-- Third coordinate `r` of `iteToReduced Δ`. -/
lemma iteToReduced_r {n : ℕ} (Δ : Fin n → Fin 3) :
    (iteToReduced Δ).r = (Finset.univ.filter fun i : Fin n ↦ Δ i = 1).card := by
  simp only [iteToReduced]

/-- Surjectivity of `iteToReduced`. -/
lemma iteToReduced_surjective (n : ℕ) : Function.Surjective (@iteToReduced n) := by
  intro t
  let Δ : Fin n → Fin 3 := fun i ↦ if i.1 < t.p then 2 else if i.1 < t.p + t.q then 0 else 1
  have hp : (iteToReduced Δ).p = t.p := by
    rw [iteToReduced_p, ← Finset.card_range t.p]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ] at hi
      split_ifs at hi with h1 <;> [exact Finset.mem_range.mpr h1; simp at hi; simp at hi]
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨⟨j, by have := t.sum_eq; omega⟩, by simp [Δ, hj], rfl⟩
  have hq : (iteToReduced Δ).q = t.q := by
    rw [iteToReduced_q, ← Finset.card_range t.q]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - t.p) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ] at hi
      split_ifs at hi with h1 h2 <;>
        [simp at hi; exact Finset.mem_range.mpr (by omega); simp at hi]
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ] at hi₁ hi₂
      split_ifs at hi₁ with h1₁ <;> split_ifs at hi₂ with h1₂ <;> simp at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨⟨t.p + j, by have := t.sum_eq; omega⟩, ?_, Nat.add_sub_cancel_left t.p j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
  exact ⟨Δ, ReducedPoint.ext hp hq (by have := (iteToReduced Δ).sum_eq; have := t.sum_eq; omega)⟩

private lemma iteEstimand_eq_reducedEstimand {n : ℕ} (Δ : Fin n → Fin 3) :
    iteEstimand Δ = reducedEstimand (iteToReduced Δ) := by
  rw [iteEstimand_def, reducedEstimand_apply]
  congr 1
  let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
  let Q := Finset.univ.filter fun i : Fin n ↦ Δ i = 0
  let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
  have huniv : Finset.univ = P ∪ Q ∪ R := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff,
      P, Q, R]
    rcases finThree_cases (Δ i) with h | h | h <;> simp [h]
  have hPQ : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h2 h0 ↦ by simp [h2] at h0
  have hPQR : Disjoint (P ∪ Q) R := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Q, R] at hi1 hi2
    rcases hi1 with h2 | h0 <;> simp [hi2] at *
  have hsumP : ∑ i ∈ P, ((Δ i : ℤ) - 1 : ℝ) = (P.card : ℝ) := by
    simpa using Finset.sum_eq_card_nsmul (s := P) (f := fun i ↦ ((Δ i : ℤ) - 1 : ℝ))
      (b := (1 : ℝ)) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
  have hsumQ : ∑ i ∈ Q, ((Δ i : ℤ) - 1 : ℝ) = -(Q.card : ℝ) := by
    simpa using Finset.sum_eq_card_nsmul (s := Q) (f := fun i ↦ ((Δ i : ℤ) - 1 : ℝ))
      (b := (-1 : ℝ)) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp
  have hsumR : ∑ i ∈ R, ((Δ i : ℤ) - 1 : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp
  conv_lhs => rw [huniv, Finset.sum_union hPQR, Finset.sum_union hPQ, hsumP, hsumQ, hsumR]
  rw [iteToReduced_p, iteToReduced_q]; simp only [P, Q]; ring

private lemma sum_filter_countTrue_iteObsPMF {n : ℕ} (Δ : Fin n → Fin 3) (k : Fin (n + 1)) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool ↦ countTrue s = k), iteObsPMF Δ s =
      reducedObsPMF (iteToReduced Δ) k := by
  rw [reducedObsPMF_def, shiftedBinomialPMF_def, iteToReduced_p, iteToReduced_r]
  let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
  let Q := Finset.univ.filter fun i : Fin n ↦ Δ i = 0
  let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
  let p := P.card; let r := R.card
  let Fib := Finset.univ.filter fun s : Fin n → Bool ↦ countTrue s = k
  let Good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun s ↦ (∀ i ∈ P, s i = true) ∧ (∀ i ∈ Q, s i = false) ∧ countTrue s = k
  have hPR : Disjoint P R := Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by simp [h2] at h1
  have hQR : Disjoint Q R := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1
  have hcount : ∀ s : Fin n → Bool, (∀ i ∈ P, s i = true) → (∀ i ∈ Q, s i = false) →
      (countTrue s).1 = p + (R.filter fun i ↦ s i = true).card := fun s hP hQ ↦ by
    have hpart : Finset.univ.filter (fun i : Fin n ↦ s i = true) =
        P ∪ R.filter (fun i ↦ s i = true) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, R]
      refine ⟨fun hsi ↦ ?_, fun h ↦ h.elim
        (fun h2 ↦ hP i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)) (fun ⟨_, h⟩ ↦ h)⟩
      rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
      · exact absurd (hQ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)) (by simp [hsi])
      · exact Or.inr ⟨hΔ, hsi⟩
      · exact Or.inl hΔ
    have hdisj : Disjoint P (R.filter fun i ↦ s i = true) :=
      Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hPR
    rw [countTrue_val, hpart, Finset.card_union_of_disjoint hdisj]
  have hzero : ∀ s ∈ Fib, s ∉ Good → iteObsPMF Δ s = 0 := fun s hs hng ↦ by
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, hs, and_true, not_and] at hng
    rw [iteObsPMF_apply]
    by_cases hP : ∀ i ∈ P, s i = true
    · obtain ⟨i, hiQ, hsi⟩ := by have := hng hP; push Not at this; exact this
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [(Finset.mem_filter.mp hiQ).2, Bool.eq_true_of_not_eq_false hsi])
    · push Not at hP; obtain ⟨i, hiP, hsi⟩ := hP
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [(Finset.mem_filter.mp hiP).2, Bool.eq_false_of_not_eq_true hsi])
  have hval : ∀ s ∈ Good, iteObsPMF Δ s = ((2 : ℝ≥0∞) ^ r)⁻¹ := fun s hs ↦ by
    rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hQ, _⟩
    rw [iteObsPMF_apply]
    have hstep : ∀ i : Fin n,
        iteStepPMF (Δ i) (s i) = if Δ i = 1 then (2 : ℝ≥0∞)⁻¹ else 1 := fun i ↦ by
      rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
      · simp [hΔ, hQ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
      · simp [hΔ]
      · simp [hΔ, hP i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
    simp_rw [hstep, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact (ENNReal.inv_pow).symm
  have hsum : ∑ s ∈ Fib, iteObsPMF Δ s = (Good.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    have hsub : Good ⊆ Fib := fun s hs ↦ by
      simp only [Good, Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2.2
    rw [← Finset.sum_subset hsub hzero, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  change (Good.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ r)⁻¹ =
    if p ≤ k.1 ∧ k.1 ≤ p + r then ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k.1 - p) : ℝ≥0∞) else 0
  by_cases hcond : p ≤ k.1 ∧ k.1 ≤ p + r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_comm]; congr 1; norm_cast
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun s _ ↦ R.filter fun i ↦ s i = true) ?_ ?_ ?_
    · intro s hs; rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hQ, hk⟩
      have hkval := hcount s hP hQ
      have hkeq : (countTrue s).1 = k.1 := congrArg Fin.val hk
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rcases (Finset.mem_filter.mp hs₁).2 with ⟨hP₁, hQ₁, _⟩
      rcases (Finset.mem_filter.mp hs₂).2 with ⟨hP₂, hQ₂, _⟩
      ext i; rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
      · rw [hQ₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩),
          hQ₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
      · have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩
        have hiff : s₁ i = true ↔ s₂ i = true := by
          simpa [Finset.mem_filter, hiR] using Finset.ext_iff.mp heq i
        cases hs1i : s₁ i <;> cases hs2i : s₂ i <;> simp_all
      · rw [hP₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩),
          hP₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
    · intro T hT; obtain ⟨hTR, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let s : Fin n → Bool := fun i ↦ decide (i ∈ P ∪ T)
      refine ⟨s, ?_, by
        ext i; simp only [Finset.mem_filter, s, decide_eq_true_eq, Finset.mem_union]
        exact ⟨fun ⟨hiR, h⟩ ↦ h.elim (fun hiP ↦ absurd hiR (Finset.disjoint_left.mp hPR hiP)) id,
          fun hiT ↦ ⟨hTR hiT, Or.inr hiT⟩⟩⟩
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hiP ↦ by simp [s, hiP], fun i hiQ ↦ ?_, ?_⟩
      · have hiNP : i ∉ P := fun hiP ↦ by
          have h2 := (Finset.mem_filter.mp hiP).2
          have h0 := (Finset.mem_filter.mp hiQ).2; simp [h2] at h0
        have hiNT : i ∉ T := fun hiT ↦ Finset.disjoint_left.mp hQR hiQ (hTR hiT)
        simp [s, hiNP, hiNT]
      · ext; rw [countTrue_val]
        have hset : Finset.univ.filter (fun i : Fin n ↦ s i = true) = P ∪ T := by ext i; simp [s]
        rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hTR hPR),
          hTcard]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      show Good = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
        rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hQ, hk⟩
        have hkval := hcount s hP hQ
        have hle : (R.filter fun i ↦ s i = true).card ≤ r := Finset.card_filter_le _ _
        rw [congrArg Fin.val hk] at hkval; exact hcond ⟨by omega, by omega⟩]
    simp

/-- Risk identity relating `iteObsPMF` on `s ↦ f (countTrue s)` and `reducedRisk`. -/
lemma finiteQuadRisk_ite_comp_countTrue {n : ℕ} (f : Fin (n + 1) → ℝ) (Δ : Fin n → Fin 3) :
    ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n)
        (fun s ↦ f (countTrue s)) Δ =
      reducedRisk f (iteToReduced Δ) := by
  rw [ProbabilityTheory.finiteQuadRisk_apply, reducedRisk_apply, iteEstimand_eq_reducedEstimand,
    ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → Bool)) countTrue]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : ∑ s ∈ Finset.univ.filter (fun s ↦ countTrue s = k),
        (iteObsPMF Δ s).toReal * (f (countTrue s) - reducedEstimand (iteToReduced Δ)) ^ 2 =
      (∑ s ∈ Finset.univ.filter (fun s ↦ countTrue s = k), (iteObsPMF Δ s).toReal) *
        (f k - reducedEstimand (iteToReduced Δ)) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hfib, ← ENNReal.toReal_sum (fun s _ ↦ (iteObsPMF Δ).apply_ne_top s),
    sum_filter_countTrue_iteObsPMF Δ k]

/-- Maps potential outcomes to the intermediate parameter `Δ : Fin n → Fin 3`. -/
def binaryToIte {n : ℕ} (P : PotentialOutcomes n) : Fin n → Fin 3 :=
  fun i ↦ if P i = (1, 0) then 2 else if P i = (0, 1) then 0 else 1

/-- Definitional unfolding of `binaryToIte`. -/
lemma binaryToIte_def {n : ℕ} (P : PotentialOutcomes n) :
    binaryToIte P = fun i ↦ if P i = (1, 0) then 2 else if P i = (0, 1) then 0 else 1 := by
  ext i; simp only [binaryToIte]

/-- Pointwise evaluation of `binaryToIte`. -/
@[simp]
lemma binaryToIte_apply {n : ℕ} (P : PotentialOutcomes n) (i : Fin n) :
    binaryToIte P i = if P i = (1, 0) then 2 else if P i = (0, 1) then 0 else 1 := by
  simp only [binaryToIte]

/-- First coordinate count `p` of `iteToReduced (binaryToIte P)`. -/
lemma iteToReduced_binaryToIte_p {n : ℕ} (P : PotentialOutcomes n) :
    (iteToReduced (binaryToIte P)).p =
      (Finset.univ.filter fun i : Fin n ↦ P i = (1, 0)).card := by
  rw [iteToReduced_p]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryToIte_apply]
  by_cases h1 : P i = (1, 0) <;> by_cases h2 : P i = (0, 1) <;> simp [h1, h2]

/-- Second coordinate count `q` of `iteToReduced (binaryToIte P)`. -/
lemma iteToReduced_binaryToIte_q {n : ℕ} (P : PotentialOutcomes n) :
    (iteToReduced (binaryToIte P)).q =
      (Finset.univ.filter fun i : Fin n ↦ P i = (0, 1)).card := by
  rw [iteToReduced_q]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryToIte_apply]
  by_cases h1 : P i = (1, 0) <;> by_cases h2 : P i = (0, 1) <;> simp [h1, h2]

/-- Third coordinate count `r` of `iteToReduced (binaryToIte P)` on binary outcomes. -/
lemma iteToReduced_binaryToIte_r {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) :
    (iteToReduced (binaryToIte P)).r =
      (Finset.univ.filter fun i : Fin n ↦ P i = (0, 0) ∨ P i = (1, 1)).card := by
  rw [iteToReduced_r]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryToIte_apply]
  rcases (isBinaryOutcomes_iff _).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> simp [Prod.ext_iff, h1, h2]

private lemma breDesign_map_classVar {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) :
    (breDesign n).map (fun a i ↦ decide (classVar a (observedOutcome P a) i = 1)) =
      iteObsPMF (binaryToIte P) := by
  ext s
  rw [PMF.map_apply, tsum_fintype, iteObsPMF_apply]
  trans ∑ a : Fin n → Bool, ∏ i : Fin n,
      if decide (classVar a (observedOutcome P a) i = 1) = s i then (2 : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hs
    · rw [breDesign_apply]
      have hpow : ((2 : ℝ≥0∞) ^ n)⁻¹ = ∏ _i : Fin n, (2 : ℝ≥0∞)⁻¹ := by simp [ENNReal.inv_pow]
      rw [hpow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [congrFun hs i]
    · have hne : ∃ i : Fin n, decide (classVar a (observedOutcome P a) i = 1) ≠ s i := by
        by_contra hall; push Not at hall; exact hs (funext fun i ↦ (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hne
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)).symm
  · have hcoord : ∀ (a : Fin n → Bool) (i : Fin n),
        (if decide (classVar a (observedOutcome P a) i = 1) = s i then (2 : ℝ≥0∞)⁻¹ else 0) =
        if decide ((if a i then (P i).1 else 1 - (P i).2) = 1) = s i then
          (2 : ℝ≥0∞)⁻¹ else 0 := fun a i ↦ by
      cases ha : a i <;> simp [classVar_apply, observedOutcome_apply, ha]
    simp_rw [hcoord]
    rw [← Fintype.prod_sum fun (i : Fin n) (ai : Bool) ↦
      if decide ((if ai then (P i).1 else 1 - (P i).2) = 1) = s i then (2 : ℝ≥0∞)⁻¹ else 0]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hhalf : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rcases (isBinaryOutcomes_iff _).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;> cases s i <;>
      first
      | (simp [binaryToIte_apply, h1, h2, Prod.ext_iff]; done)
      | simp [binaryToIte_apply, h1, h2, Prod.ext_iff, hhalf]

private lemma sate_eq_iteEstimand_binaryToIte {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) :
    sate P = iteEstimand (binaryToIte P) := by
  rw [sate_apply, iteEstimand_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (isBinaryOutcomes_iff _).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;>
    simp [binaryToIte_apply, h1, h2, Prod.ext_iff]
  norm_num

/-- Exact risk identity for `(breDesign n, optEstimator f)`: on every binary potential outcome
table `P`, the risk equals the reduced-model risk `reducedRisk f s` at the corresponding count
parameter `s = (p, q, r)`. -/
theorem experimentRisk_bre_opt {n : ℕ} (f : Fin (n + 1) → ℝ) {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) (s : ReducedPoint n)
    (hp : s.p = (Finset.univ.filter fun i : Fin n ↦ P i = (1, 0)).card)
    (hq : s.q = (Finset.univ.filter fun i : Fin n ↦ P i = (0, 1)).card)
    (hr : s.r = (Finset.univ.filter fun i : Fin n ↦ P i = (0, 0) ∨ P i = (1, 1)).card) :
    experimentRisk (breDesign n) (optEstimator f) P = reducedRisk f s := by
  have hs : s = iteToReduced (binaryToIte P) := ReducedPoint.ext
    (hp.trans (iteToReduced_binaryToIte_p P).symm)
    (hq.trans (iteToReduced_binaryToIte_q P).symm)
    (hr.trans (iteToReduced_binaryToIte_r hP).symm)
  rw [hs, ← finiteQuadRisk_ite_comp_countTrue f (binaryToIte P),
    experimentRisk_def, ProbabilityTheory.finiteQuadRisk_apply,
    ← sate_eq_iteEstimand_binaryToIte hP]
  let φ : (Fin n → Bool) → Fin n → Bool :=
    fun a i ↦ decide (classVar a (observedOutcome P a) i = 1)
  have hopt : ∀ a : Fin n → Bool,
      optEstimator f a (observedOutcome P a) = f (countTrue (φ a)) := fun a ↦ by
    rw [optEstimator_apply, classVarCount_eq_countTrue]
  simp_rw [hopt]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → Bool)) φ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfib : ∑ a ∈ Finset.univ.filter (fun a ↦ φ a = σ),
        (breDesign n a).toReal * (f (countTrue (φ a)) - sate P) ^ 2 =
      (∑ a ∈ Finset.univ.filter (fun a ↦ φ a = σ), (breDesign n a).toReal) *
        (f (countTrue σ) - sate P) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  rw [hfib, ← ENNReal.toReal_sum (fun a _ ↦ (breDesign n).apply_ne_top a)]
  congr 2
  have hmap := congrFun (congrArg DFunLike.coe (breDesign_map_classVar hP)) σ
  rw [PMF.map_apply, tsum_fintype] at hmap
  rw [← hmap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rfl
  · rename_i h1 h2; exact False.elim (h2 h1.symm)
  · rename_i h1 h2; exact False.elim (h1 h2.symm)
  · rfl

end Papers.arxiv_2608_13822
