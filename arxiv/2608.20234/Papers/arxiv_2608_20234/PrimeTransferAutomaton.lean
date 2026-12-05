module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.Algorithms
public import Papers.arxiv_2608_20234.PrimeTransfer
public import Papers.arxiv_2608_20234.PrimeTransferTables
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# General Prime Transfer Automaton, Dimension Theorem, and Fast Fair Sampling

Formalization of Section 4 of `arXiv:2608.20234v2` (*Algorithms,
Complexity, and Entropy of the Bernard--Letac Fair-Sampling Construction* by Claude Gravel) for
arbitrary prime `p` and finite alphabet `I`, using standard Lean axioms: `thm:transfer`,
`thm:dimension`, `cor:kernel-eval`, `rem:truncation` (general `p`), and `cor:P1-binary`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_20234

/-! ### Automaton execution over base-`p` digit columns -/

/-- Base-`p` digit column `h_α(u) : I → Fin p` of `u : I →₀ ℕ` at position `α`. -/
def digitColFin {p : ℕ} [NeZero p] (α : ℕ) {I : Type*} (u : I →₀ ℕ) : I → Fin p :=
  fun i ↦ ⟨baseDigit p α (u i), by rw [baseDigit_def]; exact Nat.mod_lt _ (NeZero.pos p)⟩

/-- Definitional unfolding of `digitColFin`. -/
lemma digitColFin_def {p : ℕ} [NeZero p] (α : ℕ) {I : Type*} (u : I →₀ ℕ) :
    digitColFin α u = fun i ↦ (⟨baseDigit p α (u i), by
      rw [baseDigit_def]; exact Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) := by rfl

/-- Coordinate evaluation of `digitColFin`. -/
@[simp] lemma digitColFin_apply {p : ℕ} [NeZero p] (α : ℕ) {I : Type*} (u : I →₀ ℕ) (i : I) :
    (digitColFin (p := p) α u i : ℕ) = baseDigit p α (u i) := by rfl

/-- Zero vector produces the zero digit column. -/
@[simp] lemma digitColFin_zero {p : ℕ} [NeZero p] (α : ℕ) {I : Type*} :
    digitColFin (p := p) α (0 : I →₀ ℕ) = 0 := by ext i; simp [digitColFin_apply]

/-- Transition run of the prime transfer automaton from state `q` starting at position `α`. -/
def primeAutomatonRunSteps {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (v z : I →₀ ℕ) (α : ℕ) : ℕ → PrimeTransferState p I
  | 0 => q
  | d + 1 => primeAutomatonRunSteps
      (primeTransferDelta q (digitColFin α v) (digitColFin α z)) v z (α + 1) d

/-- Run of the prime transfer automaton from `.kappa` over `D` columns `α = 0, ..., D - 1`. -/
def primeAutomatonRun (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (D : ℕ) (v z : I →₀ ℕ) : PrimeTransferState p I := primeAutomatonRunSteps .kappa v z 0 D

/-- Definitional unfolding of `primeAutomatonRun`. -/
lemma primeAutomatonRun_def (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (D : ℕ) (v z : I →₀ ℕ) :
    primeAutomatonRun p D v z = primeAutomatonRunSteps .kappa v z 0 D := by rfl

/-- Output in `ZMod p` produced by running the prime transfer automaton from `.kappa`. -/
def primeAutomatonCompute (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (D : ℕ) (v z : I →₀ ℕ) : ZMod p := primeAutomatonOutput (primeAutomatonRun p D v z)

/-- Definitional unfolding of `primeAutomatonCompute`. -/
lemma primeAutomatonCompute_def (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (D : ℕ) (v z : I →₀ ℕ) :
    primeAutomatonCompute p D v z = primeAutomatonOutput (primeAutomatonRun p D v z) := by rfl

/-- Run of the prime transfer automaton from arbitrary initial state `q` over `D` columns. -/
def primeAutomatonRunFrom {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (D : ℕ) (v z : I →₀ ℕ) : PrimeTransferState p I :=
  primeAutomatonRunSteps q v z 0 D

/-- Definitional unfolding of `primeAutomatonRunFrom`. -/
lemma primeAutomatonRunFrom_def {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (D : ℕ) (v z : I →₀ ℕ) :
    primeAutomatonRunFrom q D v z = primeAutomatonRunSteps q v z 0 D := by rfl

/-- Output in `ZMod p` produced by running the prime transfer automaton from arbitrary `q`. -/
def primeAutomatonComputeFrom {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (D : ℕ) (v z : I →₀ ℕ) : ZMod p :=
  primeAutomatonOutput (primeAutomatonRunFrom q D v z)

/-- Definitional unfolding of `primeAutomatonComputeFrom`. -/
lemma primeAutomatonComputeFrom_def {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (D : ℕ) (v z : I →₀ ℕ) :
    primeAutomatonComputeFrom q D v z =
      primeAutomatonOutput (primeAutomatonRunFrom q D v z) := by rfl

private lemma digitColFin_succ {p : ℕ} [NeZero p] (α : ℕ) {I : Type*} (u : I →₀ ℕ) :
    digitColFin (p := p) (α + 1) u = digitColFin (p := p) α
      (u.mapRange (· / p) (Nat.zero_div _)) := by
  ext i; simp [digitColFin_apply, baseDigit_def, pow_succ', ← Nat.div_div_eq_div_mul]
private lemma p_nsmul_div_add_digitColFin {p : ℕ} [NeZero p] {I : Type*} [Fintype I]
    (u : I →₀ ℕ) : p • u.mapRange (· / p) (Nat.zero_div _) +
      colVec (digitColFin (p := p) 0 u) = u := by
  ext i; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply,
    colVec_apply, digitColFin_apply, baseDigit_def, pow_zero, Nat.div_one]
  exact Nat.div_add_mod (u i) p
private lemma mapRange_div_pow_succ (p : ℕ) {I : Type*} (u : I →₀ ℕ) (d : ℕ) :
    (u.mapRange (· / p) (Nat.zero_div _)).mapRange (· / p ^ d) (Nat.zero_div _) =
      u.mapRange (· / p ^ (d + 1)) (Nat.zero_div _) := by
  ext i; simp [pow_succ', Nat.div_div_eq_div_mul]
private lemma mapRange_div_pow_eq_zero {p D : ℕ} {I : Type*} {u : I →₀ ℕ}
    (hu : ∀ i, u i < p ^ D) : u.mapRange (· / p ^ D) (Nat.zero_div _) = 0 := by
  ext i; simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact Nat.div_eq_of_lt (hu i)
private lemma primeAutomatonRunSteps_shift {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (q : PrimeTransferState p I) (v z : I →₀ ℕ) (α : ℕ) : ∀ d : ℕ,
    primeAutomatonRunSteps q v z (α + 1) d = primeAutomatonRunSteps q
      (v.mapRange (· / p) (Nat.zero_div _)) (z.mapRange (· / p) (Nat.zero_div _)) α d
  | 0 => rfl
  | d + 1 => by
    simp only [primeAutomatonRunSteps,
      digitColFin_succ]; exact primeAutomatonRunSteps_shift _ _ _ _ d

/-- Run-invariant identity: evaluating after `D` columns recovers `evalPrimeState q v z`. -/
lemma evalPrimeState_invariant {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (v z : I →₀ ℕ) : ∀ D : ℕ, evalPrimeState
      (primeAutomatonRunSteps q v z 0 D) (v.mapRange (· / p ^ D) (Nat.zero_div _))
      (z.mapRange (· / p ^ D) (Nat.zero_div _)) = evalPrimeState q v z
  | 0 => by
    have h (u : I →₀ ℕ) : u.mapRange (· / p ^ 0) (Nat.zero_div _) = u := by ext i; simp
    rw [primeAutomatonRunSteps, h v, h z]
  | D + 1 => by
    rw [primeAutomatonRunSteps, primeAutomatonRunSteps_shift, ← mapRange_div_pow_succ p v D,
      ← mapRange_div_pow_succ p z D, evalPrimeState_invariant _ _ _ D]
    have hs := congrFun (congrFun (primeSectionOp_evalPrimeState q (digitColFin 0 v)
      (digitColFin 0 z)) (v.mapRange (· / p) (Nat.zero_div _)))
      (z.mapRange (· / p) (Nat.zero_div _))
    rw [primeSectionOp_def, p_nsmul_div_add_digitColFin v, p_nsmul_div_add_digitColFin z] at hs
    exact hs.symm

private lemma primeAutomatonCompute_eq_primeKernel {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] {D : ℕ} {v z : I →₀ ℕ} (hbound : ∀ i, v i < p ^ D ∧ z i < p ^ D) :
    primeAutomatonCompute p D v z = primeKernel p v z := by
  have hev := evalPrimeState_invariant (p := p) .kappa v z D
  rw [mapRange_div_pow_eq_zero (fun i ↦ (hbound i).1), mapRange_div_pow_eq_zero
    (fun i ↦ (hbound i).2), evalPrimeState_zero_zero, evalPrimeState_kappa] at hev
  simpa [primeAutomatonCompute_def, primeAutomatonRun_def] using hev

/-! ### General Transfer Theorem (`\label{thm:transfer}`, L964–971, L1158–1164) -/

private lemma zmod_one_ne_zero {p : ℕ} [Fact p.Prime] : (1 : ZMod p) ≠ 0 := fun h ↦
  (Fact.out : p.Prime).not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp (by simp [h]))
private lemma zmod_unit_val_bounds {p : ℕ} [Fact p.Prime] (c : (ZMod p)ˣ) :
    1 ≤ (c : ZMod p).val ∧ (c : ZMod p).val ≤ p - 1 := by
  refine ⟨ZMod.val_pos.mpr fun hz ↦ ?_, Nat.le_pred_of_lt (ZMod.val_lt _)⟩
  have h1 : ((c * c⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
  rw [Units.val_mul, hz, zero_mul] at h1; exact zmod_one_ne_zero h1.symm
private lemma out_kappa {p : ℕ} [Fact p.Prime] {I : Type*} :
    primeAutomatonOutput (.kappa : PrimeTransferState p I) = 0 := by
  rw [← evalPrimeState_zero_zero, evalPrimeState_kappa, primeKernel_zero_left]
private lemma out_zero {p : ℕ} [Fact p.Prime] {I : Type*} :
    primeAutomatonOutput (.zero : PrimeTransferState p I) = 0 := by
  rw [← evalPrimeState_zero_zero, evalPrimeState_zero]; rfl
private lemma out_carry {p : ℕ} [Fact p.Prime] {I : Type*} (i : I) :
    primeAutomatonOutput (.carry i : PrimeTransferState p I) = 0 := by
  classical
  rw [← evalPrimeState_zero_zero, evalPrimeState_carry, carryKernel_def]; split_ifs
  · exact primeKernel_of_not_le p fun h ↦ by
      have hi := h i
      simp only [Finsupp.add_apply, unitVec_apply, ↓reduceIte, Finsupp.coe_zero,
        Pi.zero_apply] at hi
      omega
  · rfl
private lemma out_deltaH {p : ℕ} [Fact p.Prime] {I : Type*} :
    primeAutomatonOutput (.deltaH : PrimeTransferState p I) = 0 := by
  classical
  have h0H : (0 : I →₀ ℕ) ∉ Hm I p := by
    rw [mem_Hm, multinomialCoeff_zero]; exact (Fact.out : p.Prime).not_dvd_one
  rw [← evalPrimeState_zero_zero, evalPrimeState_deltaH, certH_def]; simp [h0H]
private lemma out_delta {p : ℕ} [Fact p.Prime] {I : Type*} :
    primeAutomatonOutput (.delta : PrimeTransferState p I) = 1 := by
  classical
  rw [← evalPrimeState_zero_zero, evalPrimeState_delta, certUniv_def]; simp
private lemma out_deltaC {p : ℕ} [Fact p.Prime] {I : Type*} (c : (ZMod p)ˣ) :
    primeAutomatonOutput (.deltaC c : PrimeTransferState p I) = c.1 := by
  classical
  have h0C : (0 : I →₀ ℕ) ∈ ContSet I p := by
    rw [mem_ContSet, multinomialCoeff_zero]; exact (Fact.out : p.Prime).not_dvd_one
  rw [← evalPrimeState_zero_zero, evalPrimeState_deltaC, Pi.smul_apply, Pi.smul_apply, certC_def]
  simp [h0C]
private lemma pair_mem_Hm {p : ℕ} [Fact p.Prime] {I : Type*} [Finite I]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) : unitVec i₀ + (p - 1) • unitVec i₁ ∈ Hm I p := by
  classical
  let _ := Fintype.ofFinite I; have hp : p.Prime := Fact.out
  let d : I → Fin p := fun j ↦ if j = i₀ then ⟨1, hp.one_lt⟩
    else if j = i₁ then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ else 0
  have hd_col : colVec d = unitVec i₀ + (p - 1) • unitVec i₁ := by
    ext j; simp only [colVec_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      unitVec_apply, d]
    by_cases hj0 : j = i₀
    · simp [hj0, hne.symm]
    · by_cases hj1 : j = i₁
      · simp [hj1, hne, hne.symm]
      · simp [hj0, hj1, Ne.symm hj0, Ne.symm hj1]
  have hd_wt : monWeight (colVec d) = p := by
    rw [hd_col, monWeight_add, monWeight_unitVec, monWeight_nsmul, monWeight_unitVec, mul_one]
    have := hp.pos; omega
  simpa [hd_col] using (lem_digit (p := p) (0 : I →₀ ℕ) d).2.mpr (Or.inl hd_wt.ge)
private lemma pure_sub_one_mem_ContSet {p : ℕ} [Fact p.Prime] {I : Type*} [Finite I] (j : I) :
    (p - 1) • unitVec j ∈ ContSet I p := by
  classical
  let _ := Fintype.ofFinite I; have hp : p.Prime := Fact.out
  let d : I → Fin p := fun i ↦ if i = j then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ else 0
  have hd_col : colVec d = (p - 1) • unitVec j := by
    ext i; simp only [colVec_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply, d]
    by_cases hij : i = j <;> [simp [hij]; simp [hij, Ne.symm hij]]
  have h0C : (0 : I →₀ ℕ) ∈ ContSet I p := by
    rw [mem_ContSet, multinomialCoeff_zero]; exact hp.not_dvd_one
  simpa [hd_col] using (lem_digit (p := p) (0 : I →₀ ℕ) d).1.mpr
    ⟨by rw [hd_col, monWeight_nsmul, monWeight_unitVec, mul_one], h0C⟩
private lemma primeKernel_step_pair {p : ℕ} [Fact p.Prime] {I : Type*} [Finite I]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) :
    primeKernel p ((p - 1) • unitVec i₁) (unitVec i₀ + (p - 1) • unitVec i₁) = 1 := by
  classical
  let _ := Fintype.ofFinite I
  rw [primeKernel_step (pure_sub_one_mem_ContSet i₁) (pair_mem_Hm hne), Finset.sum_eq_single i₀]
  · rw [add_comm _ (unitVec i₀)]; exact primeKernel_self (pair_mem_Hm hne)
  · intro j _ hji; refine primeKernel_of_not_le p fun hle ↦ ?_; have hj := hle j
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply, ↓reduceIte,
      hji.symm, zero_add] at hj
    omega
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
private lemma carryKernel_pair_eq_zero {p : ℕ} {I : Type*} {i j k : I} (hki : k ≠ i) :
    carryKernel p k ((p - 1) • unitVec j) (unitVec i + (p - 1) • unitVec j) = 0 := by
  classical
  rw [carryKernel_def]; split_ifs
  · refine primeKernel_of_not_le p fun hle ↦ ?_; have hk := hle k
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply, ↓reduceIte,
      hki.symm, zero_add] at hk
    omega
  · rfl
private lemma carryKernel_pair_eq_one {p : ℕ} [Fact p.Prime] {I : Type*} [Finite I]
    {i j : I} (hij : i ≠ j) :
    carryKernel p i ((p - 1) • unitVec j) (unitVec i + (p - 1) • unitVec j) = 1 := by
  classical
  let _ := Fintype.ofFinite I; rw [carryKernel_def]; split_ifs with h
  · rw [add_comm _ (unitVec i)]; exact primeKernel_self (pair_mem_Hm hij)
  · exact absurd (pure_sub_one_mem_ContSet j) h
private lemma unitVec_add_nsmul_ne {p : ℕ} {I : Type*} {i₀ i₁ : I} :
    (p - 1) • unitVec i₁ ≠ unitVec i₀ + (p - 1) • unitVec i₁ := by
  classical
  intro h; have hi₀ := congrArg (fun f : I →₀ ℕ ↦ f i₀) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply, ↓reduceIte] at hi₀
  omega

/-- Distinctness of the `p + |I| + 3` states in `evalPrimeState` (`thm:transfer`, L1161). -/
theorem evalPrimeState_injective {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) : Function.Injective (evalPrimeState (p := p) (I := I)) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card I)
  have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let xH : I →₀ ℕ := unitVec i₀ + (p - 1) • unitVec i₁
  have hxH_mem : xH ∈ Hm I p := pair_mem_Hm hne
  have hxH_notC : xH ∉ ContSet I p := fun hC ↦
    (mem_ContSet I p xH).mp hC ((mem_Hm I p xH).mp hxH_mem)
  have hxH_k : evalPrimeState (.kappa : PrimeTransferState p I) xH xH = 1 := by
    rw [evalPrimeState_kappa]; exact primeKernel_self hxH_mem
  have hxH_z : evalPrimeState (.zero : PrimeTransferState p I) xH xH = 0 := by simp
  have hxH_H : evalPrimeState (.deltaH : PrimeTransferState p I) xH xH = 1 := by
    simp [certH_def, hxH_mem]
  have hxH_d : evalPrimeState (.delta : PrimeTransferState p I) xH xH = 1 := by
    simp [certUniv_def]
  have hxH_c (i : I) : evalPrimeState (.carry i : PrimeTransferState p I) xH xH = 0 := by
    simp [carryKernel_def, hxH_notC]
  have hxH_C (c : (ZMod p)ˣ) : evalPrimeState (.deltaC c : PrimeTransferState p I) xH xH = 0 := by
    simp [certC_def, hxH_notC]
  have hunit_ne : ∀ c : (ZMod p)ˣ, (c : ZMod p) ≠ 0 := fun c hc ↦ by
    have h1 : ((c * c⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
    rw [Units.val_mul, hc, zero_mul] at h1; exact zmod_one_ne_zero h1.symm
  have hkd : evalPrimeState (.kappa : PrimeTransferState p I) ≠ evalPrimeState .deltaH :=
    fun h ↦ by
      have hne_pt : (p - 1) • unitVec i₁ ≠ xH := unitVec_add_nsmul_ne
      have hp := congrFun (congrFun h ((p - 1) • unitVec i₁)) xH
      simp only [evalPrimeState_kappa, evalPrimeState_deltaH, certH_def, hne_pt, false_and,
        ↓reduceIte, xH, primeKernel_step_pair hne] at hp; exact zmod_one_ne_zero hp
  have hzc : ∀ i : I, evalPrimeState (.zero : PrimeTransferState p I) ≠
      evalPrimeState (.carry i) := fun i h ↦ by
    obtain ⟨j, hj⟩ := exists_ne i
    have hp := congrFun (congrFun h ((p - 1) • unitVec j)) (unitVec i + (p - 1) • unitVec j)
    rw [evalPrimeState_zero, evalPrimeState_carry, Pi.zero_apply, Pi.zero_apply,
      carryKernel_pair_eq_one hj.symm] at hp; exact zmod_one_ne_zero hp.symm
  intro q₁ q₂ heq
  have hout : primeAutomatonOutput q₁ = primeAutomatonOutput q₂ := by
    simpa [evalPrimeState_zero_zero] using congrFun (congrFun heq 0) 0
  have hxH := congrFun (congrFun heq xH) xH
  cases q₁ <;> cases q₂
  all_goals (try rfl); (repeat rw [hxH_k] at hxH); (repeat rw [hxH_z] at hxH)
  all_goals (repeat rw [hxH_H] at hxH); (repeat rw [hxH_d] at hxH); (repeat rw [hxH_c] at hxH)
  all_goals (repeat rw [hxH_C] at hxH); (repeat rw [out_kappa] at hout)
  all_goals (repeat rw [out_zero] at hout); (repeat rw [out_carry] at hout)
  all_goals (repeat rw [out_deltaH] at hout); (repeat rw [out_delta] at hout)
  all_goals (repeat rw [out_deltaC] at hout)
  all_goals (try exact absurd hxH zmod_one_ne_zero); (try exact absurd hxH.symm zmod_one_ne_zero)
  all_goals (try exact absurd hout zmod_one_ne_zero); (try exact absurd hout.symm zmod_one_ne_zero)
  all_goals (try exact absurd hout (hunit_ne _)); (try exact absurd hout.symm (hunit_ne _))
  all_goals (try exact congrArg PrimeTransferState.deltaC (Units.ext hout))
  all_goals (try exact absurd heq hkd); (try exact absurd heq.symm hkd)
  all_goals (try exact absurd heq (hzc _)); (try exact absurd heq.symm (hzc _))
  rename_i i i'; by_cases hii' : i = i'; · subst hii'; rfl
  · obtain ⟨j, hj⟩ := exists_ne i
    have hp := congrFun (congrFun heq ((p - 1) • unitVec j)) (unitVec i + (p - 1) • unitVec j)
    rw [evalPrimeState_carry, evalPrimeState_carry, carryKernel_pair_eq_one hj.symm,
      carryKernel_pair_eq_zero (Ne.symm hii')] at hp; exact absurd hp zmod_one_ne_zero

private lemma multinomialCoeff_unitVec_add_nsmul {I : Type*} [Finite I]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) (m : ℕ) :
    multinomialCoeff (unitVec i₀ + m • unitVec i₁) = m + 1 := by
  classical
  let _ := Fintype.ofFinite I; let x := unitVec i₀ + m • unitVec i₁
  have hwt : monWeight x = m + 1 := by
    simp only [x, monWeight_add, monWeight_unitVec, monWeight_nsmul, mul_one]; omega
  have hx0 : x i₀ = 1 := by simp [x, hne.symm]
  have hx1 : x i₁ = m := by simp [x, hne]
  have hprod : ∏ j ∈ x.support, Nat.factorial (x j) = Nat.factorial m := by
    rw [Finset.prod_subset (Finset.subset_univ _) (fun j _ hj ↦ by
        simp [Finsupp.notMem_support_iff.mp hj]),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have h1 : ∏ j ∈ (Finset.univ.erase i₀).erase i₁, Nat.factorial (x j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        simp [x, hj.1.symm, hj.2.1.symm]
    rw [hx0, hx1, h1, Nat.factorial_one, one_mul, mul_one]
  have hspec := multinomialCoeff_spec x
  rw [hprod, hwt, Nat.factorial_succ, mul_comm (m + 1)] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hspec
private lemma colVec_single_ne_zero {p : ℕ} [NeZero p] {I : Type*} [DecidableEq I] {i : I}
    (c : Fin p) (hc : c.1 ≠ 0) : (fun j : I ↦ if j = i then c else 0) ≠ 0 := fun h ↦
  hc (by simpa using congrArg (fun f : I → Fin p ↦ (f i : ℕ)) h)
private lemma monWeight_colVec_single {p : ℕ} [NeZero p] {I : Type*} [Fintype I] [DecidableEq I]
    {i : I} (c : Fin p) : monWeight (colVec (fun j : I ↦ if j = i then c else 0)) = c.1 := by
  rw [monWeight_colVec, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
private lemma monWeight_colVec_pair {p : ℕ} [NeZero p] {I : Type*} [Fintype I] [DecidableEq I]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) (c₀ c₁ : Fin p) : monWeight (colVec fun j : I ↦
      if j = i₀ then c₀ else if j = i₁ then c₁ else 0) = c₀.1 + c₁.1 := by
  rw [monWeight_colVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have hr : ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
      ((if j = i₀ then c₀ else if j = i₁ then c₁ else 0 : Fin p) : ℕ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_erase, Finset.mem_erase] at hj; simp [hj.2.1,
      hj.1]
  simp [hne.symm, hr]

/-- One-step reachability from `primeKernel p` (`thm:transfer`, L1159). -/
theorem thm_transfer_prime_reach {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) (q : PrimeTransferState p I) :
    ∃ a b : I → Fin p, primeSectionOp a b (primeKernel p) = evalPrimeState q := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card I)
  cases q with
  | kappa => exact ⟨0, 0, by rw [prop_table_i rfl rfl, evalPrimeState_kappa]⟩
  | zero =>
    let b : I → Fin p := fun j ↦ if j = i₀ then ⟨1, hp.one_lt⟩ else 0
    have hb_ne : b ≠ 0 := colVec_single_ne_zero ⟨1, hp.one_lt⟩ one_ne_zero
    have hb_wt : monWeight (colVec b) = 1 := monWeight_colVec_single ⟨1, hp.one_lt⟩
    exact ⟨0, b, by
      rw [prop_table_vi (fun h ↦ hb_ne h.2) (fun _ h ↦ hb_ne h.2) (fun h ↦ hb_ne h.1)
        (fun h ↦ by have := h.2.2.2.2; rw [hb_wt] at this; exact hp.one_lt.ne this)
        (fun h ↦ hb_ne h.1), evalPrimeState_zero]⟩
  | carry i =>
    let a : I → Fin p := fun j ↦ if j = i then ⟨1, hp.one_lt⟩ else 0
    have ha_col : colVec a = 1 • unitVec i := by
      ext j; simp only [colVec_apply, one_smul, unitVec_apply, a]
      by_cases hj : j = i <;> [simp [hj]; simp [hj, Ne.symm hj]]
    exact ⟨a, 0, by rw [prop_table_ii ((isPureDigitCol_def a i).mpr
      ⟨1, le_rfl, Nat.sub_pos_of_lt hp.one_lt, ha_col⟩) rfl, evalPrimeState_carry]⟩
  | deltaH =>
    let a : I → Fin p := fun j ↦ if j = i₀ then ⟨1, hp.one_lt⟩ else 0
    have ha_wt : monWeight (colVec a) ≤ p - 1 := by
      rw [monWeight_colVec_single]; exact Nat.le_pred_of_lt hp.one_lt
    exact ⟨a, a, by rw [prop_table_iii rfl (colVec_single_ne_zero ⟨1, hp.one_lt⟩ one_ne_zero)
      ha_wt, evalPrimeState_deltaH]⟩
  | delta =>
    let a : I → Fin p := fun j ↦ if j = i₀ then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
      else if j = i₁ then ⟨1, hp.one_lt⟩ else 0
    have ha_wt : p ≤ monWeight (colVec a) := by rw [monWeight_colVec_pair hne]; dsimp; omega
    exact ⟨a, a, by rw [prop_table_v rfl ha_wt, evalPrimeState_delta]⟩
  | deltaC c =>
    obtain ⟨hk1, hk2⟩ := zmod_unit_val_bounds c; set k : ℕ := (c : ZMod p).val
    let a : I → Fin p := fun j ↦ if j = i₁ then ⟨p - k, by omega⟩ else 0
    let b : I → Fin p := fun j ↦ if j = i₀ then ⟨1, hp.one_lt⟩
      else if j = i₁ then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ else 0
    have hab : a ≤ b := fun j ↦ by
      by_cases hj0 : j = i₀
      · simp [a, b, hj0, hne]
      · by_cases hj1 : j = i₁
        · simp [a, b, hj1, hne.symm, Fin.le_def]; omega
        · simp [a, b, hj0, hj1]
    have hne_ab : a ≠ b := fun h ↦ by
      have h0 := congrArg (fun f : I → Fin p ↦ (f i₀ : ℕ)) h; simp [a, b, hne] at h0
    have ha_ne : a ≠ 0 := colVec_single_ne_zero ⟨p - k, by omega⟩ (by dsimp; omega)
    have hwa : monWeight (colVec a) ≤ p - 1 := by rw [monWeight_colVec_single]; dsimp; omega
    have hwb : monWeight (colVec b) = p := by rw [monWeight_colVec_pair hne]; dsimp; omega
    have hsub : colVec b - colVec a = unitVec i₀ + (k - 1) • unitVec i₁ := by
      ext j; simp only [Finsupp.tsub_apply, colVec_apply, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, unitVec_apply, a, b]
      by_cases hj0 : j = i₀; · simp [hj0, hne, hne.symm]
      · by_cases hj1 : j = i₁ <;> [simp [hj1, hne, hne.symm];
          simp [hj0, hj1, Ne.symm hj0, Ne.symm hj1]]
        omega
    have hmult : (multinomialCoeff (colVec b - colVec a) : ZMod p) = c.1 := by
      rw [hsub, multinomialCoeff_unitVec_add_nsmul hne (k - 1), Nat.sub_add_cancel hk1]
      exact ZMod.natCast_zmod_val c.1
    exact ⟨a, b, by rw [prop_table_iv hab hne_ab ha_ne hwa hwb, hmult, evalPrimeState_deltaC]⟩

private lemma primeTransferDelta_kappa_zero_left {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (hcard : 2 ≤ Fintype.card I) (b : I → Fin p) :
    primeTransferDelta (.kappa : PrimeTransferState p I) 0 b =
      if b = 0 then .kappa else .zero := by
  apply evalPrimeState_injective hcard; rw [← primeSectionOp_evalPrimeState, evalPrimeState_kappa]
  by_cases hb : b = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), hb, prop_table_i rfl rfl, evalPrimeState_kappa]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), prop_table_vi (fun h ↦ hb h.2)
      (fun _ h ↦ hb h.2) (fun h ↦ h.2.1 rfl) (fun h ↦ h.2.2.1 rfl) (fun h ↦ hb h.1),
      evalPrimeState_zero]
private lemma primeTransferDelta_zero_state {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (hcard : 2 ≤ Fintype.card I) (a b : I → Fin p) :
    primeTransferDelta (.zero : PrimeTransferState p I) a b = .zero := by
  apply evalPrimeState_injective hcard
  rw [← primeSectionOp_evalPrimeState, evalPrimeState_zero, primeSectionOp_zero]
private lemma primeAutomatonRunSteps_zero_left {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (hcard : 2 ≤ Fintype.card I) :
    ∀ (d : ℕ) (q : PrimeTransferState p I) (z : I →₀ ℕ) (α : ℕ), (q = .kappa ∨ q = .zero) →
      primeAutomatonRunSteps q 0 z α d = .kappa ∨ primeAutomatonRunSteps q 0 z α d = .zero
  | 0, _, _, _, hq => hq
  | d + 1, q, z, α, hq => by
    rw [primeAutomatonRunSteps, digitColFin_zero]
    refine primeAutomatonRunSteps_zero_left hcard d _ z (α + 1) ?_
    rcases hq with rfl | rfl
    · rw [primeTransferDelta_kappa_zero_left hcard (digitColFin α z)]; split_ifs <;> simp
    · rw [primeTransferDelta_zero_state hcard]; right; rfl
private lemma primeAutomatonRunSteps_eq_foldl {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (v z : I →₀ ℕ) : ∀ (D α₀ : ℕ) (q : PrimeTransferState p I),
    (List.ofFn fun α : Fin D ↦ (digitColFin (α₀ + α.1) v, digitColFin (α₀ + α.1) z)).foldl
      (fun st col ↦ primeTransferDelta st col.1 col.2) q = primeAutomatonRunSteps q v z α₀ D
  | 0, _, q => by simp [primeAutomatonRunSteps]
  | D + 1, α₀, q => by
    rw [List.ofFn_succ, List.foldl_cons, primeAutomatonRunSteps]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using primeAutomatonRunSteps_eq_foldl v z D
      (α₀ + 1) (primeTransferDelta q (digitColFin α₀ v) (digitColFin α₀ z))
private lemma coord_lt_pow_succ_log_max {p : ℕ} (hp : p.Prime) {I : Type*} (v z : I →₀ ℕ) :
    let D := Nat.log p (max (v.support.sup v) (z.support.sup z)) + 1
    ∀ i, v i < p ^ D ∧ z i < p ^ D := fun i ↦ by
  have hlt := Nat.lt_pow_succ_log_self hp.one_lt (max (v.support.sup v) (z.support.sup z))
  constructor
  · by_cases hi : i ∈ v.support; · exact ((Finset.le_sup hi).trans (le_max_left _ _)).trans_lt hlt
    · rw [Finsupp.notMem_support_iff.mp hi]; exact pow_pos hp.pos _
  · by_cases hi : i ∈ z.support
    · exact ((Finset.le_sup hi).trans (le_max_right _ _)).trans_lt hlt
    · rw [Finsupp.notMem_support_iff.mp hi]; exact pow_pos hp.pos _

/-- General Prime Transfer Theorem (`\label{thm:transfer}`, L964–971, L1158–1164). -/
theorem thm_transfer_prime {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : 2 ≤ Fintype.card I) :
    (Fintype.card (PrimeTransferState p I) = p + Fintype.card I + 3 ∧
      Function.Injective (evalPrimeState (p := p) (I := I))) ∧
    (∀ q : PrimeTransferState p I, ∃ a b : I → Fin p,
      primeSectionOp a b (primeKernel p) = evalPrimeState q) ∧
    (∀ (q : PrimeTransferState p I) (a b : I → Fin p),
      primeSectionOp a b (evalPrimeState q) = evalPrimeState (primeTransferDelta q a b)) ∧
    (∀ (D : ℕ) (v z : I →₀ ℕ), (∀ i, v i < p ^ D ∧ z i < p ^ D) →
      primeAutomatonCompute p D v z = primeKernel p v z) ∧
    ((∀ q : PrimeTransferState p I, primeTransferDelta q 0 0 = q) ∧
      ∀ (D : ℕ) (z : I →₀ ℕ), primeAutomatonOutput (primeAutomatonRun p D 0 z) = 0) ∧
    (∀ q₁ q₂ : PrimeTransferState p I, q₁ ≠ q₂ →
      ∃ w : List ((I → Fin p) × (I → Fin p)),
        primeAutomatonOutput (w.foldl (fun q col ↦ primeTransferDelta q col.1 col.2) q₁) ≠
        primeAutomatonOutput (w.foldl (fun q col ↦ primeTransferDelta q col.1 col.2) q₂)) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨card_primeTransferState, evalPrimeState_injective hcard⟩,
    thm_transfer_prime_reach hcard, primeSectionOp_evalPrimeState,
    fun D v z hb ↦ primeAutomatonCompute_eq_primeKernel hb,
    ⟨primeTransferDelta_zero_zero, fun D z ↦ ?_⟩, fun q₁ q₂ hne ↦ ?_⟩
  · rw [primeAutomatonRun_def]; rcases primeAutomatonRunSteps_zero_left
      (p := p) hcard D .kappa z 0 (Or.inl rfl) with h | h <;> [rw [h, out_kappa]; rw [h, out_zero]]
  · have hfn : evalPrimeState q₁ ≠ evalPrimeState q₂ :=
      fun h ↦ hne (evalPrimeState_injective hcard h)
    have hex : ∃ v z : I →₀ ℕ, evalPrimeState q₁ v z ≠ evalPrimeState q₂ v z := by
      by_contra hnot; push Not at hnot; exact hfn (funext fun v ↦ funext fun z ↦ hnot v z)
    rcases hex with ⟨v, z, hvz⟩
    let D := Nat.log p (max (v.support.sup v) (z.support.sup z)) + 1
    have hb := coord_lt_pow_succ_log_max hp v z
    refine ⟨List.ofFn fun α : Fin D ↦ (digitColFin α.1 v, digitColFin α.1 z), ?_⟩
    have hw₁ := primeAutomatonRunSteps_eq_foldl v z D 0 q₁
    have hw₂ := primeAutomatonRunSteps_eq_foldl v z D 0 q₂; simp only [Nat.zero_add] at hw₁ hw₂
    have hev₁ := evalPrimeState_invariant q₁ v z D; have hev₂ := evalPrimeState_invariant q₂ v z D
    rw [mapRange_div_pow_eq_zero fun i ↦ (hb i).1, mapRange_div_pow_eq_zero fun i ↦ (hb i).2,
      evalPrimeState_zero_zero] at hev₁ hev₂; rw [hw₁, hw₂, hev₁, hev₂]; exact hvz

/-! ### Dimension Theorem (`\label{thm:dimension}`, L975–978, L1166–1172) -/

/-- The `ZMod p`-submodule spanned by the transfer automaton states `{evalPrimeState q}`. -/
noncomputable def transferSubmodule (p : ℕ) (I : Type*) :
    Submodule (ZMod p) ((I →₀ ℕ) → (I →₀ ℕ) → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (evalPrimeState (p := p) (I := I)))

/-- Definitional unfolding of `transferSubmodule`. -/
lemma transferSubmodule_def (p : ℕ) (I : Type*) : transferSubmodule p I =
    Submodule.span (ZMod p) (Set.range (evalPrimeState (p := p) (I := I))) := by rfl

private lemma foldl_primeSectionOp_evalPrimeState {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] : ∀ (w : List ((I → Fin p) × (I → Fin p))) (q : PrimeTransferState p I),
      w.foldl (fun acc col ↦ primeSectionOp col.1 col.2 acc) (evalPrimeState q) =
        evalPrimeState (w.foldl (fun acc col ↦ primeTransferDelta acc col.1 col.2) q)
  | [], _ => rfl
  | col :: ws, q => by
    simp only [List.foldl_cons, primeSectionOp_evalPrimeState q col.1 col.2]
    exact foldl_primeSectionOp_evalPrimeState ws (primeTransferDelta q col.1 col.2)

/-- `transferSubmodule p I` equals the `ZMod p`-span of iterated sections of `primeKernel p`. -/
theorem transferSubmodule_eq_span_iteratedSections {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) :
    transferSubmodule p I = Submodule.span (ZMod p) {K | ∃ w : List ((I → Fin p) × (I → Fin p)),
      K = w.foldl (fun acc col ↦ primeSectionOp col.1 col.2 acc) (primeKernel p)} := by
  classical
  have hset : Set.range (evalPrimeState (p := p) (I := I)) =
      {K | ∃ w : List ((I → Fin p) × (I → Fin p)),
        K = w.foldl (fun acc col ↦ primeSectionOp col.1 col.2 acc) (primeKernel p)} := by
    ext K; constructor
    · rintro ⟨q, rfl⟩; obtain ⟨a, b, hab⟩ := thm_transfer_prime_reach hcard q
      exact ⟨[(a, b)], by simp [hab]⟩
    · rintro ⟨w, rfl⟩; have h := foldl_primeSectionOp_evalPrimeState w .kappa
      rw [evalPrimeState_kappa] at h
      exact ⟨w.foldl (fun acc col ↦ primeTransferDelta acc col.1 col.2) .kappa, h.symm⟩
  rw [transferSubmodule_def, hset]

/-- Index type of the explicit basis `{κ} ∪ {D^i : i ≠ i₀} ∪ {Δ_H, Δ_𝒞}` (`thm:dimension`). -/
abbrev TransferBasisIdx (I : Type*) (i₀ : I) := Unit ⊕ {i : I // i ≠ i₀} ⊕ Unit ⊕ Unit

/-- Basis vector inside `transferSubmodule p I` indexed by `TransferBasisIdx I i₀`. -/
noncomputable def transferBasisVec {p : ℕ} {I : Type*} (i₀ : I) (idx : TransferBasisIdx I i₀) :
    transferSubmodule p I :=
  match idx with
  | Sum.inl () => ⟨primeKernel p, Submodule.subset_span ⟨.kappa, evalPrimeState_kappa⟩⟩
  | Sum.inr (Sum.inl i) =>
    ⟨carryKernel p i.1, Submodule.subset_span ⟨.carry i.1, evalPrimeState_carry i.1⟩⟩
  | Sum.inr (Sum.inr (Sum.inl ())) =>
    ⟨certH p, Submodule.subset_span ⟨.deltaH, evalPrimeState_deltaH⟩⟩
  | Sum.inr (Sum.inr (Sum.inr ())) => ⟨certC p, Submodule.subset_span ⟨.deltaC 1, by simp⟩⟩

private lemma transferBasisVec_linearIndependent {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) (i₀ : I) : LinearIndependent (ZMod p) (fun idx :
      TransferBasisIdx I i₀ ↦ (transferBasisVec (p := p) i₀ idx :
      (I →₀ ℕ) → (I →₀ ℕ) → ZMod p)) := by
  classical
  have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀; rw [Fintype.linearIndependent_iff]; intro g hg
  let α := g (Sum.inl ()); let β (i : {i : I // i ≠ i₀}) := g (Sum.inr (Sum.inl i))
  let γ := g (Sum.inr (Sum.inr (Sum.inl ()))); let δ := g (Sum.inr (Sum.inr (Sum.inr ())))
  have hsum : α • primeKernel p + (∑ i : {i : I // i ≠ i₀}, β i • carryKernel p i.1) +
      γ • certH p + δ • certC p = 0 := by
    simpa [α, β, γ, δ, transferBasisVec, Fintype.sum_sum_type, add_assoc] using hg
  have hδ : δ = 0 := by
    have hcC : certC p (0 : I →₀ ℕ) 0 = 1 := by
      simpa [out_deltaC] using
        evalPrimeState_zero_zero (.deltaC (1 : (ZMod p)ˣ) : PrimeTransferState p I)
    have hcH : certH p (0 : I →₀ ℕ) 0 = 0 := by
      simpa [out_deltaH] using evalPrimeState_zero_zero (.deltaH : PrimeTransferState p I)
    have hcarry : ∀ i : {i : I // i ≠ i₀}, carryKernel p i.1 (0 : I →₀ ℕ) 0 = 0 := fun i ↦ by
      simpa [out_carry] using evalPrimeState_zero_zero (.carry i.1 : PrimeTransferState p I)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
      primeKernel_zero_left, hcarry, hcH, hcC] using congrFun (congrFun hsum 0) 0
  let y₁ : I →₀ ℕ := (p - 1) • unitVec i₁; let z₀ : I →₀ ℕ := unitVec i₀ + (p - 1) • unitVec i₁
  have hα : α = 0 := by
    have hne_pt : y₁ ≠ z₀ := unitVec_add_nsmul_ne
    have hc : ∀ i : {i : I // i ≠ i₀}, carryKernel p i.1 y₁ z₀ = 0 :=
      fun i ↦ carryKernel_pair_eq_zero i.2
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, y₁, z₀,
      primeKernel_step_pair hi₁.symm, hc, certH_def, certC_def, hne_pt] using
        congrFun (congrFun hsum y₁) z₀
  have hγ : γ = 0 := by
    have hzH : z₀ ∈ Hm I p := pair_mem_Hm hi₁.symm
    have hz_notC : z₀ ∉ ContSet I p :=
      fun hC ↦ (mem_ContSet I p z₀).mp hC ((mem_Hm I p z₀).mp hzH)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, z₀, hα,
      carryKernel_def, certH_def, certC_def, hzH, hz_notC] using congrFun (congrFun hsum z₀) z₀
  have hβ : ∀ i : {i : I // i ≠ i₀}, β i = 0 := fun i ↦ by
    let y₀ : I →₀ ℕ := (p - 1) • unitVec i₀; let zᵢ : I →₀ ℕ := unitVec i.1 + (p - 1) • unitVec i₀
    have hne_pt : y₀ ≠ zᵢ := unitVec_add_nsmul_ne
    have hsum_single : (∑ j : {j : I // j ≠ i₀}, β j * carryKernel p j.1 y₀ zᵢ) = β i := by
      rw [Finset.sum_eq_single i]; · rw [carryKernel_pair_eq_one i.2, mul_one]
      · intro j _ hji; rw [carryKernel_pair_eq_zero (fun heq ↦ hji (Subtype.ext heq)), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, hα, hγ, hδ,
      certH_def, certC_def, hne_pt, hsum_single] using congrFun (congrFun hsum y₀) zᵢ
  rintro (⟨⟩ | ⟨i | ⟨⟨⟩ | ⟨⟩⟩⟩) <;> [exact hα; exact hβ i; exact hγ; exact hδ]
private lemma span_transferBasisVec_eq {p : ℕ} {I : Type*} [Finite I] (i₀ : I) :
    Submodule.span (ZMod p) (Set.range (fun idx : TransferBasisIdx I i₀ ↦
      (transferBasisVec (p := p) i₀ idx : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p))) =
      transferSubmodule p I := by
  classical
  let _ := Fintype.ofFinite I
  let S := Submodule.span (ZMod p) (Set.range (fun idx : TransferBasisIdx I i₀ ↦
    (transferBasisVec (p := p) i₀ idx : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p)))
  change S = transferSubmodule p I; refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨idx, rfl⟩
    exact (transferBasisVec (p := p) i₀ idx).2
  · rw [transferSubmodule_def, Submodule.span_le]; rintro _ ⟨q, rfl⟩
    have hk_mem : primeKernel p ∈ S := Submodule.subset_span ⟨Sum.inl (), rfl⟩
    have hH_mem : certH p ∈ S := Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl ())), rfl⟩
    have hC_mem : certC p ∈ S := Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr ())), rfl⟩
    have hcarry_ne : ∀ j : I, j ≠ i₀ → carryKernel p j ∈ S := fun j hj ↦
      Submodule.subset_span ⟨Sum.inr (Sum.inl ⟨j, hj⟩), rfl⟩
    cases q with
    | kappa => rw [evalPrimeState_kappa]; exact hk_mem
    | zero => rw [evalPrimeState_zero]; exact S.zero_mem
    | carry i =>
      rw [evalPrimeState_carry]; by_cases hi : i = i₀
      · subst hi; have hid := (lem_kernel_identities p (I := I)).2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hid
        have hcar : carryKernel p i = primeKernel p -
            ∑ j ∈ Finset.univ.erase i, carryKernel p j - certH p := by rw [hid]; abel
        rw [hcar]; exact S.sub_mem (S.sub_mem hk_mem (S.sum_mem fun j hj ↦
          hcarry_ne j (Finset.mem_erase.mp hj).1)) hH_mem
      · exact hcarry_ne i hi
    | deltaH => rw [evalPrimeState_deltaH]; exact hH_mem
    | delta => rw [evalPrimeState_delta, (lem_kernel_identities p (I := I)).1]
               exact S.add_mem hH_mem hC_mem
    | deltaC c => rw [evalPrimeState_deltaC]; exact S.smul_mem c.1 hC_mem

/-- Explicit `Module.Basis` for `transferSubmodule p I` (`thm:dimension`, L975–978). -/
noncomputable def transferBasis {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) (i₀ : I) :
    Module.Basis (TransferBasisIdx I i₀) (ZMod p) (transferSubmodule p I) := by
  have hli : LinearIndependent (ZMod p) (transferBasisVec (p := p) i₀) :=
    LinearIndependent.of_comp (transferSubmodule p I).subtype
      (transferBasisVec_linearIndependent hcard i₀)
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range (transferBasisVec (p := p) i₀)) := by
    have hmap : Submodule.map (transferSubmodule p I).subtype
        (Submodule.span (ZMod p) (Set.range (transferBasisVec (p := p) i₀))) =
        Submodule.map (transferSubmodule p I).subtype ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact span_transferBasisVec_eq i₀
    exact (Submodule.map_injective_of_injective (transferSubmodule p I).injective_subtype hmap).ge
  exact Module.Basis.mk hli hsp

private lemma card_transferBasisIdx {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : 2 ≤ Fintype.card I) (i₀ : I) :
    Fintype.card (TransferBasisIdx I i₀) = Fintype.card I + 2 := by
  have hne_card : Fintype.card {i : I // i ≠ i₀} = Fintype.card I - 1 := by
    have heq : {i : I // i ≠ i₀} ≃ ↥(Finset.univ.erase i₀) :=
      ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩,
       fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ]
  simp only [TransferBasisIdx, Fintype.card_sum, Fintype.card_unit, hne_card]; omega

/-- Dimension Theorem (`\label{thm:dimension}`, L975–978, L1166–1172): `finrank = |I| + 2`. -/
theorem thm_dimension {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) (i₀ : I) :
    LinearIndependent (ZMod p) (fun idx : TransferBasisIdx I i₀ ↦
      (transferBasisVec (p := p) i₀ idx : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p)) ∧
    Submodule.span (ZMod p) (Set.range (fun idx : TransferBasisIdx I i₀ ↦
      (transferBasisVec (p := p) i₀ idx : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p))) =
      transferSubmodule p I ∧
    Module.finrank (ZMod p) (transferSubmodule p I) = Fintype.card I + 2 := by
  let _ := Classical.decEq I; have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  refine ⟨transferBasisVec_linearIndependent hcard i₀, span_transferBasisVec_eq i₀, ?_⟩
  rw [Module.finrank_eq_card_basis (transferBasis hcard i₀), card_transferBasisIdx hcard i₀]

/-! ### Kernel evaluation, truncation exactness, and `O(|I| T log_p T)` fair assignment -/

/-- Base-`p` digit width `Nat.log p (max (v.support.sup v) (z.support.sup z)) + 1`. -/
def primeKernelDigitWidth (p : ℕ) {I : Type*} (v z : I →₀ ℕ) : ℕ :=
  Nat.log p (max (v.support.sup v) (z.support.sup z)) + 1

/-- Definitional unfolding of `primeKernelDigitWidth`. -/
lemma primeKernelDigitWidth_def (p : ℕ) {I : Type*} (v z : I →₀ ℕ) :
    primeKernelDigitWidth p v z =
      Nat.log p (max (v.support.sup v) (z.support.sup z)) + 1 := by rfl

/-- Single-pass automaton evaluation of `primeKernel p v z`. -/
def primeAutomatonEval (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (v z : I →₀ ℕ) : ZMod p := primeAutomatonCompute p (primeKernelDigitWidth p v z) v z

/-- Definitional unfolding of `primeAutomatonEval`. -/
lemma primeAutomatonEval_def (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (v z : I →₀ ℕ) : primeAutomatonEval p v z =
      primeAutomatonCompute p (primeKernelDigitWidth p v z) v z := by rfl

/-- Single-pass `O(log_p max(v_i, z_i))` evaluation (`\label{cor:kernel-eval}`, L1233–1236). -/
theorem cor_kernel_eval_prime {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (v z : I →₀ ℕ) :
    primeAutomatonEval p v z = primeKernel p v z ∧
      Fintype.card (PrimeTransferState p I) * Fintype.card ((I → Fin p) × (I → Fin p)) =
        (p + Fintype.card I + 3) * p ^ (2 * Fintype.card I) := by
  refine ⟨primeAutomatonCompute_eq_primeKernel (coord_lt_pow_succ_log_max Fact.out v z), ?_⟩
  rw [card_primeTransferState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← pow_add, ← two_mul]

private lemma wordCounts_take_succ_prime {I : Type*} (w : List I) {k : ℕ} (hk : k < w.length) :
    wordCounts (w.take (k + 1)) = wordCounts (w.take k) + unitVec w[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordCounts_append,
    wordCounts_cons, wordCounts_nil, add_zero]
private lemma isAvoidingPath_take_notMem_Hm {I : Type*} {E : Set (I →₀ ℕ)} {x : I →₀ ℕ}
    {w : List I} (hw : IsAvoidingPath E x w) {k : ℕ} (hk : k < w.length) :
    wordCounts (w.take k) ∉ E := by
  intro hkE; refine ((isAvoidingPath_def E x w).mp hw).2 k hk ⟨hkE, fun hxeq ↦ ?_⟩
  have hwt := congrArg monWeight hxeq; rw [monWeight_wordCounts, List.length_take_of_le hk.le,
    ← ((isAvoidingPath_def E x w).mp hw).1, monWeight_wordCounts] at hwt; omega
private lemma baseDigit_pow_sub_one {p : ℕ} (hp : 2 ≤ p) {D α : ℕ} (hα : α < D + 1) :
    baseDigit p α (p ^ (D + 1) - 1) = p - 1 := by
  have hp_pos : 0 < p := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hα)
  have ha : 0 < p ^ α := pow_pos hp_pos α; have hk_pos : 0 < p ^ k := pow_pos hp_pos k
  have h1 : p ^ (D + 1) = p ^ α * (p * p ^ k) := by
    rw [show D + 1 = α + (k + 1) by omega, pow_add, pow_succ']
  have h2 : p * (p ^ k - 1) + (p - 1) + 1 = p * p ^ k := by
    have : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    have : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel hk_pos; nlinarith
  have h3 : p ^ α * (p * (p ^ k - 1) + (p - 1)) + (p ^ α - 1) + 1 = p ^ (D + 1) := by
    have : p ^ α - 1 + 1 = p ^ α := Nat.sub_add_cancel ha; rw [h1]; nlinarith
  rw [baseDigit_def, show p ^ (D + 1) - 1 = p ^ α * (p * (p ^ k - 1) + (p - 1)) + (p ^ α - 1) by
    omega, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.sub_lt ha Nat.one_pos), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
private lemma eq_zero_of_forall_baseDigit_eq_zero {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, (∀ α, baseDigit p α n = 0) → n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h0 := h 0; simp only [baseDigit_def, pow_zero, Nat.div_one] at h0
    have hdiv := eq_zero_of_forall_baseDigit_eq_zero hp ((n + 1) / p) fun α ↦ by
      simpa [baseDigit_def, pow_succ', Nat.div_div_eq_div_mul] using h (α + 1)
    have hm := Nat.div_add_mod (n + 1) p
    rw [hdiv, h0, mul_zero, zero_add] at hm; exact absurd hm.symm (Nat.succ_ne_zero n)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by omega)
private lemma two_coords_sum_baseDigit_le {p : ℕ} {I : Type*} (x : I →₀ ℕ) (α : ℕ)
    {i j : I} (hij : i ≠ j) (hi : i ∈ x.support) (hj : j ∈ x.support) :
    baseDigit p α (x i) + baseDigit p α (x j) ≤ ∑ m ∈ x.support, baseDigit p α (x m) := by
  classical
  have he := Finset.add_sum_erase x.support (fun m ↦ baseDigit p α (x m)) hi
  have hle := Finset.single_le_sum (f := fun m ↦ baseDigit p α (x m)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hij.symm, hj⟩); omega
private lemma primeAutomatonRunSteps_zero_state {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (hcard : 2 ≤ Fintype.card I) (v z : I →₀ ℕ) (α : ℕ) :
    ∀ d : ℕ, primeAutomatonRunSteps (.zero : PrimeTransferState p I) v z α d = .zero
  | 0 => rfl
  | d + 1 => by rw [primeAutomatonRunSteps, primeTransferDelta_zero_state hcard,
      primeAutomatonRunSteps_zero_state hcard v z (α + 1) d]

/-- General-prime truncation exactness: `D + 1` columns suffice even at
the overflow boundary `v i = S i + 1 = p ^ (D + 1)`. -/
theorem rem_truncation_prime {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder I] {w : List I} (hw : IsAvoidingPath (Hm I p) (wordCounts w) w)
    {t : Fin w.length} {i : I} (hi : i < w[t.1]) :
    let S := wordCounts w; let D := Nat.log p (S.support.sup S)
    let v := wordCounts (w.take t.1) + unitVec i
    primeAutomatonCompute p (D + 1) v S = primeKernel p v S := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : 2 ≤ Fintype.card I := Fintype.one_lt_card_iff.mpr ⟨i, w[t.1], hi.ne⟩
  intro S D v
  have hS_lt : ∀ j, S j < p ^ (D + 1) := fun j ↦ by
    by_cases hj : j ∈ S.support
    · exact (Finset.le_sup hj).trans_lt (Nat.lt_pow_succ_log_self hp.one_lt _)
    · rw [Finsupp.notMem_support_iff.mp hj]; exact pow_pos hp.pos _
  have hu1 := wordCounts_take_succ_prime w t.isLt
  have hu_le_S : wordCounts (w.take t.1) ≤ S := fun j ↦ by
    have hwc : wordCounts (w.take (t.1 + 1)) j ≤ wordCounts w j := by
      conv_rhs => rw [← List.take_append_drop (t.1 + 1) w, wordCounts_append]
      exact Nat.le_add_right _ _
    rw [hu1] at hwc; simp only [Finsupp.add_apply] at hwc
    dsimp only [S]; omega
  by_cases hvi_lt : v i < p ^ (D + 1)
  · refine primeAutomatonCompute_eq_primeKernel fun j ↦ ⟨?_, hS_lt j⟩
    by_cases hji : j = i; · subst hji; exact hvi_lt
    · rw [show v j = wordCounts (w.take t.1) j by simp [v, unitVec_apply, Ne.symm hji]]
      exact (hu_le_S j).trans_lt (hS_lt j)
  · have hui : wordCounts (w.take t.1) i = p ^ (D + 1) - 1 := by
      have hvi_eq : v i = wordCounts (w.take t.1) i + 1 := by simp [v, unitVec_apply]
      have := hu_le_S i; have := hS_lt i; omega
    have huC_dig : ∀ α, ∑ j ∈ (wordCounts (w.take t.1)).support,
        baseDigit p α (wordCounts (w.take t.1) j) < p := (not_prime_dvd_multinomialCoeff_iff _).mp
      ((mem_Hm I p _).not.mp (isAvoidingPath_take_notMem_Hm hw t.isLt))
    have hp_pow : p ≤ p ^ (D + 1) := by simpa using Nat.pow_le_pow_right hp.pos (Nat.succ_pos D)
    have hui_supp : i ∈ (wordCounts (w.take t.1)).support := by
      rw [Finsupp.mem_support_iff, hui]; have := hp.two_le; omega
    have hu_other : ∀ j, j ≠ i → wordCounts (w.take t.1) j = 0 := fun j hji ↦ by
      refine eq_zero_of_forall_baseDigit_eq_zero hp.two_le _ fun α ↦ ?_
      rcases lt_or_ge α (D + 1) with hα | hα
      · by_cases hj_supp : j ∈ (wordCounts (w.take t.1)).support
        · have hpair := two_coords_sum_baseDigit_le (p := p) _ α hji.symm hui_supp hj_supp
          have hdig_i : baseDigit p α (wordCounts (w.take t.1) i) = p - 1 := by
            rw [hui]; exact baseDigit_pow_sub_one hp.two_le hα
          have := huC_dig α; omega
        · rw [Finsupp.notMem_support_iff.mp hj_supp, baseDigit_zero]
      · rw [baseDigit_def, Nat.div_eq_of_lt ((hu_le_S j).trans_lt
          ((hS_lt j).trans_le (Nat.pow_le_pow_right hp.pos hα))), Nat.zero_mod]
    have hwt_ne : w[t.1] ≠ i := hi.ne'
    have hu1_i : wordCounts (w.take (t.1 + 1)) i = p ^ (D + 1) - 1 := by
      simp [hu1, unitVec_apply, hwt_ne, hui]
    have hu1_w : wordCounts (w.take (t.1 + 1)) w[t.1] = 1 := by
      simp [hu1, unitVec_apply, hu_other w[t.1] hwt_ne]
    have hu1_H : wordCounts (w.take (t.1 + 1)) ∈ Hm I p := by
      rw [mem_Hm]; by_contra hndvd
      have hlt0 := (not_prime_dvd_multinomialCoeff_iff _).mp hndvd 0
      have hi1_supp : i ∈ (wordCounts (w.take (t.1 + 1))).support := by
        rw [Finsupp.mem_support_iff, hu1_i]; have := hp.two_le; omega
      have hwt_supp : w[t.1] ∈ (wordCounts (w.take (t.1 + 1))).support := by
        rw [Finsupp.mem_support_iff, hu1_w]; exact Nat.one_ne_zero
      have hpair := two_coords_sum_baseDigit_le (p := p) _ 0 hwt_ne.symm hi1_supp hwt_supp
      have hd_i : baseDigit p 0 (wordCounts (w.take (t.1 + 1)) i) = p - 1 := by
        rw [hu1_i]; exact baseDigit_pow_sub_one hp.two_le (Nat.succ_pos D)
      have hd_w : baseDigit p 0 (wordCounts (w.take (t.1 + 1)) w[t.1]) = 1 := by
        rw [hu1_w, baseDigit_def, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hp.one_lt]
      omega
    have ht_last : t.1 + 1 = w.length := by
      by_contra hne; exact isAvoidingPath_take_notMem_Hm hw (k := t.1 + 1) (by omega) hu1_H
    have hS_eq : S = wordCounts (w.take (t.1 + 1)) := by
      dsimp only [S]; rw [List.take_of_length_le ht_last.symm.le]
    have hnot_le : ¬ v ≤ S := fun hle ↦ by
      have hle_i := hle i; rw [hS_eq, hu1_i] at hle_i
      have hp_pos : 1 ≤ p ^ (D + 1) := Nat.one_le_pow _ _ hp.pos
      have hvi_eq : v i = p ^ (D + 1) := by simp [v, unitVec_apply, hui]; omega
      omega
    have hcol_v : digitColFin (p := p) 0 v = 0 := by
      ext j; simp only [digitColFin_apply, Pi.zero_apply, Fin.val_zero, baseDigit_def, pow_zero,
        Nat.div_one]
      by_cases hji : j = i
      · subst hji
        have hp_pos : 1 ≤ p ^ (D + 1) := Nat.one_le_pow _ _ hp.pos
        have hvi_eq : v j = p ^ (D + 1) := by simp [v, unitVec_apply, hui]; omega
        rw [hvi_eq, pow_succ, Nat.mul_mod_left]
      · simp [v, unitVec_apply, Ne.symm hji, hu_other j hji]
    have hcol_S_ne : digitColFin (p := p) 0 S ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun f : I → Fin p ↦ (f w[t.1] : ℕ)) h0
      simp only [digitColFin_apply, Pi.zero_apply, Fin.val_zero, hS_eq, hu1_w, baseDigit_def,
        pow_zero, Nat.div_one, Nat.mod_eq_of_lt hp.one_lt] at hval; exact one_ne_zero hval
    have hstep0 : primeTransferDelta (.kappa : PrimeTransferState p I) (digitColFin 0 v)
        (digitColFin 0 S) = .zero := by rw [hcol_v, primeTransferDelta_kappa_zero_left hcard,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcol_S_ne)]
    rw [primeAutomatonCompute_def, primeAutomatonRun_def, primeAutomatonRunSteps, hstep0,
      primeAutomatonRunSteps_zero_state hcard, out_zero, primeKernel_of_not_le p hnot_le]

private noncomputable def collectPrimeBranchesAux {I : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder I] : (I →₀ ℕ) × List (I →₀ ℕ) → List I → (I →₀ ℕ) × List (I →₀ ℕ)
  | st, [] => st
  | (s, B), a :: w => collectPrimeBranchesAux (s + unitVec a,
      B ++ ((Finset.univ.filter (· < a)).sort (· ≤ ·)).map (fun i ↦ s + unitVec i)) w

/-- Branch points `S_{t-1} + ε^i` (`i < w[t]`) collected along `w : List I`. -/
noncomputable def algPrimeBranchPoints {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    (w : List I) : List (I →₀ ℕ) := (collectPrimeBranchesAux (0, []) w).2

private lemma collectPrimeBranchesAux_fst {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    (s : I →₀ ℕ) (B : List (I →₀ ℕ)) : ∀ w : List I,
    (collectPrimeBranchesAux (s, B) w).1 = s + wordCounts w
  | [] => by simp [collectPrimeBranchesAux]
  | a :: w => by
    simp [collectPrimeBranchesAux, collectPrimeBranchesAux_fst, wordCounts_cons, add_assoc]
private lemma collectPrimeBranchesAux_length {I : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder I] (s : I →₀ ℕ) (B : List (I →₀ ℕ)) : ∀ w : List I,
    (collectPrimeBranchesAux (s, B) w).2.length ≤ B.length + (Fintype.card I - 1) * w.length
  | [] => by simp [collectPrimeBranchesAux]
  | a :: w => by
    have hstep : (((Finset.univ.filter (· < a)).sort (· ≤ ·)).map
        (fun i ↦ s + unitVec i)).length ≤ Fintype.card I - 1 := by
      rw [List.length_map, Finset.length_sort]
      exact (Finset.card_le_card fun i hi ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hi).2.ne, Finset.mem_univ i⟩).trans_eq
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ])
    have ih := collectPrimeBranchesAux_length (s + unitVec a)
      (B ++ ((Finset.univ.filter (· < a)).sort (· ≤ ·)).map (fun i ↦ s + unitVec i)) w
    dsimp only [collectPrimeBranchesAux] at *; rw [List.length_append] at ih
    rw [List.length_cons, Nat.mul_succ]; omega
private lemma sum_map_finset_sort {I M : Type*} [LinearOrder I] [AddCommMonoid M]
    (s : Finset I) (f : I → M) : ((s.sort (· ≤ ·)).map f).sum = ∑ i ∈ s, f i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
private lemma collectPrimeBranchesAux_sum {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder I] (f : (I →₀ ℕ) → ZMod p) (s : I →₀ ℕ) (B : List (I →₀ ℕ)) :
    ∀ w : List I, ((collectPrimeBranchesAux (s, B) w).2.map f).sum = (B.map f).sum +
      ∑ t : Fin w.length, ∑ i ∈ Finset.univ.filter (· < w[t.1]),
        f (s + wordCounts (w.take t.1) + unitVec i)
  | [] => by simp [collectPrimeBranchesAux]
  | a :: w => by
    change _ = _ + ∑ t : Fin (w.length + 1), _; rw [Fin.sum_univ_succ]
    simp only [collectPrimeBranchesAux, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.take_zero, wordCounts_nil, add_zero, List.take_succ_cons,
      wordCounts_cons]
    rw [collectPrimeBranchesAux_sum f (s + unitVec a) _ w, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, sum_map_finset_sort, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp [add_assoc]
private lemma collectPrimeBranchesAux_append {I : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder I] (st : (I →₀ ℕ) × List (I →₀ ℕ)) : ∀ u v : List I,
    collectPrimeBranchesAux st (u ++ v) = collectPrimeBranchesAux (collectPrimeBranchesAux st u) v
  | [], _ => rfl
  | _ :: u, v => by rcases st with ⟨s, B⟩; exact collectPrimeBranchesAux_append _ u v
private lemma collectPrimeBranchesAux_step {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]
    (ω : ℕ → I) (t : ℕ) : (collectPrimeBranchesAux (0, []) (prefixWord (t + 1) ω)).1 =
      (collectPrimeBranchesAux (0, []) (prefixWord t ω)).1 + unitVec (ω t) ∧
    (collectPrimeBranchesAux (0, []) (prefixWord (t + 1) ω)).2 =
      (let st := collectPrimeBranchesAux (0, []) (prefixWord t ω)
       st.2 ++ ((Finset.univ.filter (· < ω t)).sort (· ≤ ·)).map (fun i ↦ st.1 + unitVec i)) := by
  rw [show prefixWord (t + 1) ω = prefixWord t ω ++ [ω t] by
    rw [prefixWord_def, prefixWord_def, List.ofFn_succ', List.concat_eq_append]; rfl,
    collectPrimeBranchesAux_append]; exact ⟨rfl, rfl⟩
private noncomputable def algPrimeAutomatonEmit (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (s : I →₀ ℕ) (B : List (I →₀ ℕ)) : Fin p × ℕ :=
  let D := Nat.log p (s.support.sup s)
  (⟨((B.map fun v ↦ primeAutomatonCompute p (D + 1) v s).sum).val, ZMod.val_lt _⟩,
    B.length * (D + 1))

/-- Word-level runner of the general prime transfer automaton algorithm. -/
noncomputable def algPrimeAutomatonWordRun (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (w : List I) : Fin p × ℕ :=
  let res := collectPrimeBranchesAux (0, []) w; algPrimeAutomatonEmit p res.1 res.2

/-- Output residue in `Fin p` produced by `algPrimeAutomatonWordRun`. -/
noncomputable def algPrimeAutomatonWord (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (w : List I) : Fin p := (algPrimeAutomatonWordRun p w).1

/-- Number of automaton column transitions executed by `algPrimeAutomatonWordRun`. -/
noncomputable def algPrimeAutomatonWordSteps (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (w : List I) : ℕ := (algPrimeAutomatonWordRun p w).2

private lemma one_le_algKummer_iff_mem_Hm {p : ℕ} [Fact p.Prime] {I : Type*} (s : I →₀ ℕ) :
    1 ≤ algKummer p s ↔ s ∈ Hm I p := by
  have hp : p.Prime := Fact.out
  rw [algKummer_eq_padicValNat, mem_Hm, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]
  exact (hp.dvd_iff_one_le_factorization (multinomialCoeff_pos s).ne').symm
private noncomputable def algPrimeAutomatonFuelAux (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (ω : ℕ → I) :
    ℕ → ℕ → (I →₀ ℕ) → List (I →₀ ℕ) → Fin p × ℕ
  | 0, _, _, _ => (0, 0)
  | fuel + 1, t, s, B =>
    let B' := B ++ ((Finset.univ.filter (· < ω t)).sort (· ≤ ·)).map (fun i ↦ s + unitVec i)
    let s' := s + unitVec (ω t)
    if 1 ≤ algKummer p s' then
      let r := algPrimeAutomatonEmit p s' B'; (r.1, (t + 1) + r.2)
    else algPrimeAutomatonFuelAux p ω fuel (t + 1) s' B'

/-- Fuel-bounded runner of the prime transfer automaton on stream `ω`. -/
noncomputable def algPrimeAutomatonFuel (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (fuel : ℕ) (ω : ℕ → I) : Fin p × ℕ :=
  algPrimeAutomatonFuelAux p ω fuel 0 0 []

/-- Outcome in `Fin p` produced by the general prime transfer automaton algorithm. -/
noncomputable def algPrimeAutomatonOutcome (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (ω : ℕ → I) : Fin p := by
  classical exact if htop : hittingTime (Hm I p) ω = ⊤ then 0
    else (algPrimeAutomatonFuel p ((hittingTime (Hm I p) ω).untop htop) ω).1

/-- Definitional unfolding of `algPrimeAutomatonOutcome`. -/
lemma algPrimeAutomatonOutcome_def (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (ω : ℕ → I) : algPrimeAutomatonOutcome p ω = by
      classical exact if htop : hittingTime (Hm I p) ω = ⊤ then 0
        else (algPrimeAutomatonFuel p ((hittingTime (Hm I p) ω).untop htop) ω).1 := by rfl

private lemma algPrimeAutomatonWord_eq_residue {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] {w : List I}
    (hw : IsAvoidingPath (Hm I p) (wordCounts w) w) (hwH : wordCounts w ∈ Hm I p) :
    (algPrimeAutomatonWord p w).1 = avoidingRank (Hm I p) w % p := by
  let S := wordCounts w; let D := Nat.log p (S.support.sup S)
  have hsum : ((collectPrimeBranchesAux (0, []) w).2.map
      fun v ↦ primeAutomatonCompute p (D + 1) v S).sum = (avoidingRank (Hm I p) w : ZMod p) := by
    rw [collectPrimeBranchesAux_sum, List.map_nil, List.sum_nil, zero_add,
      eq_rank_kernel_prime w hwH]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    simpa [S, D] using rem_truncation_prime hw (Finset.mem_filter.mp hi).2
  have hval := congrArg ZMod.val hsum; rw [ZMod.val_natCast] at hval
  simpa [algPrimeAutomatonWord, algPrimeAutomatonWordRun, algPrimeAutomatonEmit,
    collectPrimeBranchesAux_fst, S, D] using hval
private lemma algPrimeAutomatonFuelAux_spec {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (ω : ℕ → I) {t : ℕ}
    (ht : hittingTime (Hm I p) ω = (t : WithTop ℕ)) (ht1 : 1 ≤ t) :
    ∀ (m fuel k : ℕ), k + m + 1 = t → m + 1 ≤ fuel →
      algPrimeAutomatonFuelAux p ω fuel k (collectPrimeBranchesAux (0, []) (prefixWord k ω)).1
          (collectPrimeBranchesAux (0, []) (prefixWord k ω)).2 =
        (algPrimeAutomatonWord p (prefixWord t ω),
          t + algPrimeAutomatonWordSteps p (prefixWord t ω))
  | m, fuel, k, hkm, hfuel => by
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    rw [show f + (m + 1) = (f + m) + 1 by omega, algPrimeAutomatonFuelAux.eq_2]; dsimp only
    obtain ⟨hs1, hs2⟩ := collectPrimeBranchesAux_step ω k
    dsimp only at hs1 hs2; rw [← hs1, ← hs2]
    have hspec := (hittingTime_eq_coe_iff (Hm I p) ω ht1).mp ht
    have hstop : 1 ≤ algKummer p (collectPrimeBranchesAux (0, []) (prefixWord (k + 1) ω)).1 ↔
        walkState (k + 1) ω ∈ Hm I p := by
      rw [one_le_algKummer_iff_mem_Hm, collectPrimeBranchesAux_fst, zero_add]
      rw [wordCounts_prefixWord]
    cases m with
    | zero =>
      rw [show k + 1 = t by omega] at hstop ⊢
      split_ifs with h <;> [rfl; exact absurd (hstop.mpr hspec.1) h]
    | succ m' =>
      split_ifs with h
      · exact absurd (hstop.mp h) (hspec.2 (k + 1) (by omega) (by omega))
      · exact algPrimeAutomatonFuelAux_spec ω ht ht1 m' (f + (m' + 1)) (k + 1) (by omega)
          (by omega)

/-- When `hittingTime (Hm I p) ω = t` and `t ≤ fuel`, `algPrimeAutomatonFuel` halts at `t`. -/
lemma algPrimeAutomatonFuel_eq_of_hittingTime_le {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] {ω : ℕ → I} {t fuel : ℕ}
    (ht : hittingTime (Hm I p) ω = (t : WithTop ℕ)) (ht1 : 1 ≤ t) (hfuel : t ≤ fuel) :
    algPrimeAutomatonFuel p fuel ω = (algPrimeAutomatonWord p (prefixWord t ω),
      t + algPrimeAutomatonWordSteps p (prefixWord t ω)) := by
  have hp0 : prefixWord 0 ω = [] := by rw [prefixWord_def]; simp
  simpa [algPrimeAutomatonFuel, hp0, collectPrimeBranchesAux] using
    algPrimeAutomatonFuelAux_spec ω ht ht1 (t - 1) fuel 0 (by omega) (by omega)

/-- Exact pathwise agreement between `algPrimeAutomatonOutcome p` and `residueOutcome p`. -/
theorem algPrimeAutomatonOutcome_eq_residueOutcome {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] [LinearOrder I] (ω : ℕ → I) :
    algPrimeAutomatonOutcome p ω = residueOutcome p (Fact.out : p.Prime).one_le ω := by
  classical
  ext; rw [algPrimeAutomatonOutcome_def, residueOutcome_def]
  by_cases htop : hittingTime (Hm I p) ω = ⊤; · simp [htop]
  simp only [htop, ↓reduceDIte]; set t := (hittingTime (Hm I p) ω).untop htop
  have ht_eq : hittingTime (Hm I p) ω = (t : WithTop ℕ) := (WithTop.coe_untop _ htop).symm
  have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htop) ▸ one_le_hittingTime _ ω)
  obtain ⟨_, _⟩ := avoidingPath_of_hittingTime_coe (Fact.out : p.Prime).two_le ht_eq ht1
  rw [algPrimeAutomatonFuel_eq_of_hittingTime_le ht_eq ht1 le_rfl]
  exact algPrimeAutomatonWord_eq_residue (by rwa [wordCounts_prefixWord])
    (by rwa [wordCounts_prefixWord])

/-- General prime transfer-automaton fair assignment (`\label{cor:P1-binary}`, L1240–1247). -/
theorem cor_P1_prime {p : ℕ} [Fact p.Prime] {I : Type*} [Countable I] [Fintype I] [DecidableEq I]
    [LinearOrder I] [MeasurableSpace I] [DiscreteMeasurableSpace I] :
    (∀ ω : ℕ → I, algPrimeAutomatonOutcome p ω = residueOutcome p (Fact.out : p.Prime).one_le ω) ∧
    (∀ j : Fin p, MeasurableSet[(isStoppingTime_hittingTime (I := I) (Hm I p)).measurableSpace]
      {ω | algPrimeAutomatonOutcome p ω = j}) ∧
    (∀ π : PMF I, IsNonDegenerate π → ∀ j : Fin p,
      sourceMeasure π {ω | algPrimeAutomatonOutcome p ω = j} = (p : ℝ≥0∞)⁻¹) ∧
    (∀ (ω : ℕ → I) {t : ℕ}, hittingTime (Hm I p) ω = (t : WithTop ℕ) → 1 ≤ t →
      (algPrimeAutomatonFuel p t ω).2 ≤ t + (Fintype.card I - 1) * t * (Nat.log p t + 1)) := by
  have hp : p.Prime := Fact.out; have hres := lem_residue (I := I) (m := p) hp.one_le
  have hsets : ∀ j : Fin p, {ω : ℕ → I | algPrimeAutomatonOutcome p ω = j} =
      {ω : ℕ → I | residueOutcome p hp.one_le ω = j} := fun j ↦
    Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, algPrimeAutomatonOutcome_eq_residueOutcome]
  refine ⟨algPrimeAutomatonOutcome_eq_residueOutcome, fun j ↦ (hsets j) ▸ hres.1 j,
    fun π hπ j ↦ (hsets j) ▸ hres.2 π hπ j, fun ω t ht ht1 ↦ ?_⟩
  rw [algPrimeAutomatonFuel_eq_of_hittingTime_le ht ht1 le_rfl]
  simp only [algPrimeAutomatonWordSteps, algPrimeAutomatonWordRun, algPrimeAutomatonEmit,
    collectPrimeBranchesAux_fst, zero_add, wordCounts_prefixWord]
  have hB : (collectPrimeBranchesAux (0, []) (prefixWord t ω)).2.length ≤
      (Fintype.card I - 1) * t := by
    simpa [length_prefixWord] using
      collectPrimeBranchesAux_length (0 : I →₀ ℕ) [] (prefixWord t ω)
  have hsup_le : (walkState t ω).support.sup (walkState t ω) ≤ t := Finset.sup_le fun i hi ↦ by
    calc walkState t ω i ≤ ∑ j ∈ (walkState t ω).support, walkState t ω j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      _ = monWeight (walkState t ω) := by rw [monWeight_def, Finsupp.sum]
      _ = t := monWeight_walkState t ω
  exact Nat.add_le_add_left (Nat.mul_le_mul hB
    (Nat.add_le_add_right (Nat.log_mono_right hsup_le) 1)) t

end Papers.arxiv_2608_20234
