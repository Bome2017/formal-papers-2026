module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.ExactHammingWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale One-Round Exact Hamming-Weight Subprotocol (`arXiv:2609.32007`, Section 3.1.1)

This module constructs and verifies under standard Lean axioms a
multi-scale block-partition one-round IPP checker for exact Hamming weight `HW_m(W)` achieving
verifier queries and communication `Õ(m / (ε m)^{2/3})` (`= Õ(1 / g^{4/3})` inside one-round
Sample-And-Verify), instantiating the one-round exact-HW subprotocol of Section 3.1.1
(`hamming_weight.tex:162-250`) and Theorem 3.4.

## Main definitions

* `numBlocks`, `blockLo`, `blockLen`: balanced length-`ℓ` block partition of `Fin m`.
* `numScales`, `isSmallScale`, `scaleBlocks`, `scaleSamples`, `oneRoundQueries`: dyadic discrepancy
  scales and sample/query schedules.
* `BlockTrial`, `OneRoundCoins`, `blockTrialPMF`, `oneRoundCoinsPMF`: one-round verifier coins.
* `oneRoundTrialPass`, `oneRoundAllPass`, `execBlockTrial`, `oneRoundCheckProg`: executable
  one-round multi-scale block-weight verification `OracleProg`.

## Main results

* `block_partition_props`: partition bounds and exact additivity of block Hamming weights.
* `oneRoundCheckProg_spec`: pure evaluation, worst-case query budget `oneRoundQueries`, and `0`
  samples.
* `oneRoundCheck_complete`: completeness `≥ 1 - δ_sub` on exact block weights.
* `oneRoundCheck_sound`: soundness `≤ δ_sub` whenever `|W - ‖y‖₁| > d` for any valid block weights.
* `oneRound_canonical_complexity`: explicit `Õ(1 / g^{4/3})` communication and query bounds across
  all `g ∈ (0, 1]` for the Theorem 3.4 parameter schedule.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-- Number of length-`ℓ` blocks partitioning `Fin m`: `⌈m / ℓ⌉ = (m + ℓ - 1) / ℓ`. -/
def numBlocks (m ℓ : ℕ) : ℕ :=
  (m + ℓ - 1) / ℓ

/-- Left endpoint `r * ℓ` of block `r : Fin (numBlocks m ℓ)`. -/
def blockLo (ℓ : ℕ) {m : ℕ} (r : Fin (numBlocks m ℓ)) : ℕ :=
  r.1 * ℓ

/-- Length `min m ((r + 1) * ℓ) - r * ℓ ∈ [1, ℓ]` of block `r : Fin (numBlocks m ℓ)`. -/
def blockLen (m ℓ : ℕ) (r : Fin (numBlocks m ℓ)) : ℕ :=
  min m ((r.1 + 1) * ℓ) - r.1 * ℓ

/-- Basic arithmetic properties of the block partition `(numBlocks m ℓ, blockLo, blockLen)`. -/
theorem block_partition_props {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    0 < numBlocks m ℓ ∧
      (∀ r : Fin (numBlocks m ℓ),
        0 < blockLen m ℓ r ∧ blockLen m ℓ r ≤ ℓ ∧
          blockLo ℓ r + blockLen m ℓ r ≤ m) ∧
      (∀ y : Fin m → Bool,
        ∑ r : Fin (numBlocks m ℓ), intervalHW y (blockLo ℓ r) (blockLen m ℓ r) =
          absHammingWeight y) := by
  have hk_pos : 0 < numBlocks m ℓ := Nat.div_pos (by omega) hℓ
  have hr_lt : ∀ r : Fin (numBlocks m ℓ), r.1 * ℓ < m := by
    intro r
    have hr2 : r.1 < (m + ℓ - 1) / ℓ := r.2
    have hdiv := Nat.div_mul_le_self (m + ℓ - 1) ℓ
    have hsucc : (r.1 + 1) * ℓ ≤ (m + ℓ - 1) / ℓ * ℓ :=
      Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt hr2)
    rw [Nat.add_mul, one_mul] at hsucc
    omega
  have hr_props : ∀ r : Fin (numBlocks m ℓ),
      0 < blockLen m ℓ r ∧ blockLen m ℓ r ≤ ℓ ∧ blockLo ℓ r + blockLen m ℓ r ≤ m := by
    intro r
    have hlt := hr_lt r
    dsimp only [blockLen, blockLo]
    have hmin : min m ((r.1 + 1) * ℓ) ≤ r.1 * ℓ + ℓ := by
      rw [Nat.add_mul, one_mul]; exact min_le_right _ _
    have hpos : r.1 * ℓ < min m ((r.1 + 1) * ℓ) :=
      lt_min hlt (by rw [Nat.add_mul, one_mul]; omega)
    refine ⟨by omega, by omega, by omega⟩
  refine ⟨hk_pos, hr_props, fun y ↦ ?_⟩
  simp_rw [intervalHW_eq_sum_nat, absHammingWeight_eq_sum_nat]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hcover : j.1 / ℓ < numBlocks m ℓ :=
    Nat.div_lt_of_lt_mul (by
      have hdiv := Nat.div_add_mod (m + ℓ - 1) ℓ
      have hmod := Nat.mod_lt (m + ℓ - 1) hℓ
      have hj := j.2
      dsimp only [numBlocks]; omega)
  let r₀ : Fin (numBlocks m ℓ) := ⟨j.1 / ℓ, hcover⟩
  rw [sum_eq_single r₀]
  · have hlo : blockLo ℓ r₀ ≤ j.1 := Nat.div_mul_le_self j.1 ℓ
    have hhi : j.1 < blockLo ℓ r₀ + blockLen m ℓ r₀ := by
      dsimp only [blockLo, blockLen, r₀]
      have h1 : j.1 < (j.1 / ℓ + 1) * ℓ := by
        rw [Nat.add_mul, one_mul]
        have hdiv := Nat.div_add_mod j.1 ℓ
        rw [mul_comm] at hdiv
        have hmod := Nat.mod_lt j.1 hℓ
        omega
      have h2 := j.2
      have h3 := Nat.div_mul_le_self j.1 ℓ
      omega
    simp [hlo, hhi]
  · intro r _ hr
    have hnot : ¬(blockLo ℓ r ≤ j.1 ∧ j.1 < blockLo ℓ r + blockLen m ℓ r) := by
      rintro ⟨a, b⟩
      apply hr
      dsimp only [blockLo, blockLen] at a b
      have h1 : r.1 * ℓ ≤ j.1 ∧ j.1 < (r.1 + 1) * ℓ := ⟨a, by omega⟩
      have hlo0 : (j.1 / ℓ) * ℓ ≤ j.1 := Nat.div_mul_le_self j.1 ℓ
      have hhi0 : j.1 < (j.1 / ℓ + 1) * ℓ := by
        rw [Nat.add_mul, one_mul]
        have hdiv := Nat.div_add_mod j.1 ℓ
        rw [mul_comm] at hdiv
        have hmod := Nat.mod_lt j.1 hℓ
        omega
      ext; dsimp [r₀]
      by_contra hval
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have : (r.1 + 1) * ℓ ≤ (j.1 / ℓ) * ℓ := Nat.mul_le_mul_right ℓ hlt; omega
      · have : (j.1 / ℓ + 1) * ℓ ≤ r.1 * ℓ := Nat.mul_le_mul_right ℓ hgt; omega
    by_cases hy : y j = true <;> simp [hnot, hy]
  · intro hm0; exact absurd (mem_univ r₀) hm0

/-- Number of dyadic discrepancy scales `Nat.log 2 ℓ + 1` covering `{1, ..., ℓ}`. -/
def numScales (ℓ : ℕ) : ℕ :=
  Nat.log 2 ℓ + 1

/-- Whether dyadic scale `a` is in the small-discrepancy regime `2 ^ (2 a) ≤ ℓ` (exact block read).
-/
def isSmallScale (ℓ : ℕ) (a : Fin (numScales ℓ)) : Bool :=
  decide (2 ^ (2 * a.1) ≤ ℓ)

/-- Number of i.i.d. uniform blocks tested at dyadic scale `a`. -/
noncomputable def scaleBlocks (m ℓ : ℕ) (d δ_sub : ℝ) (a : Fin (numScales ℓ)) : ℕ :=
  max 1 ⌈2 * Real.log (1 / δ_sub) * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) *
    (2 ^ (a.1 + 1) : ℝ) / d⌉₊

/-- Number of i.i.d. uniform within-block positions queried per block at a large scale `a`. -/
noncomputable def scaleSamples (m ℓ : ℕ) (d δ_sub : ℝ) (a : Fin (numScales ℓ)) : ℕ :=
  max 1 ⌈5 * Real.log (4 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d δ_sub a : ℝ) / δ_sub) *
    (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ)⌉₊

/-- Exact worst-case verifier query budget of the multi-scale block-partition checker. -/
noncomputable def oneRoundQueries (m ℓ : ℕ) (d δ_sub : ℝ) : ℕ :=
  ∑ a : Fin (numScales ℓ),
    scaleBlocks m ℓ d δ_sub a *
      (if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d δ_sub a)

/-- Randomness of a single block trial at scale `a`: a block index `r` together with `u_a` within-
block positions in `Fin (blockLen m ℓ r)`. -/
abbrev BlockTrial (m ℓ : ℕ) (d δ_sub : ℝ) (a : Fin (numScales ℓ)) : Type :=
  Σ r : Fin (numBlocks m ℓ), Fin (scaleSamples m ℓ d δ_sub a) → Fin (blockLen m ℓ r)

/-- Full verifier randomness for one execution of the multi-scale one-round checker. -/
abbrev OneRoundCoins (m ℓ : ℕ) (d δ_sub : ℝ) : Type :=
  ∀ a : Fin (numScales ℓ), Fin (scaleBlocks m ℓ d δ_sub a) → BlockTrial m ℓ d δ_sub a

/-- Distribution of a single block trial at scale `a`. -/
noncomputable def blockTrialPMF {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) (d δ_sub : ℝ)
    (a : Fin (numScales ℓ)) : PMF (BlockTrial m ℓ d δ_sub a) :=
  let hp := block_partition_props hm hℓ
  let _ : Nonempty (Fin (numBlocks m ℓ)) := ⟨⟨0, hp.1⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin (numBlocks m ℓ))).bind fun r ↦
    let _ : Nonempty (Fin (blockLen m ℓ r)) := ⟨⟨0, (hp.2.1 r).1⟩⟩
    (iidSamples (Cslib.Probability.PMF.uniformOfFintype (Fin (blockLen m ℓ r)))
      (scaleSamples m ℓ d δ_sub a)).map fun pts ↦ ⟨r, pts⟩

/-- Independent product of `PMF`s over a dependent `∀ i : Fin k, α i`. -/
private noncomputable def depPiFinPMF : ∀ {k : ℕ} {α : Fin k → Type},
    (∀ i : Fin k, PMF (α i)) → PMF (∀ i : Fin k, α i)
  | 0, _, _ => PMF.pure fun i ↦ i.elim0
  | _ + 1, _, fs =>
    (depPiFinPMF (fun j ↦ fs j.castSucc)).bind fun prev ↦
      (fs (Fin.last _)).map fun last i ↦ Fin.lastCases last prev i

private lemma fin_forall_castSucc {k : ℕ} {p : Fin (k + 1) → Prop} :
    (∀ i : Fin (k + 1), p i) ↔ (∀ j : Fin k, p j.castSucc) ∧ p (Fin.last k) :=
  ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last k)⟩,
   fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i⟩

private lemma iidSamples_prob_forall {α : Type*} (μ : PMF α) (k : ℕ) (P : α → Bool) :
    ((iidSamples μ k).toOuterMeasure {v : Fin k → α | ∀ i, P (v i) = true}).toReal =
      ((μ.toOuterMeasure {a | P a = true}).toReal) ^ k := by
  induction k with
  | zero =>
    rw [iidSamples_zero, PMF.toOuterMeasure_pure_apply, pow_zero]
    simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, ↓reduceIte, ENNReal.toReal_one]
  | succ k ih =>
    rw [iidSamples_succ, pow_succ, ← ih, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ h : Fin k → α,
        (μ.map (Fin.snoc h)).toOuterMeasure {v | ∀ i : Fin (k + 1), P (v i) = true} =
          if ∀ i : Fin k, P (h i) = true then μ.toOuterMeasure {a | P a = true} else 0 := by
      intro h
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hh : ∀ i : Fin k, P (h i) = true
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hh hn]
        congr 1; ext a
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, fin_forall_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨fun h' ↦ h'.2, fun ha ↦ ⟨hh, ha⟩⟩
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hh]
        have hemp : (Fin.snoc h ⁻¹' {v : Fin (k + 1) → α | ∀ i, P (v i) = true}) = ∅ := by
          ext a
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, fin_forall_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, Set.mem_empty_iff_false, iff_false]
          exact fun h' ↦ hh h'.1
        simp [hemp]
    classical
    simp_rw [hstep]
    have hfac : ∀ h : Fin k → α,
        iidSamples μ k h *
          (if ∀ i, P (h i) = true then μ.toOuterMeasure {a | P a = true} else 0) =
        Set.indicator {h | ∀ i, P (h i) = true} (iidSamples μ k) h *
          μ.toOuterMeasure {a | P a = true} := by
      intro h; by_cases hh : ∀ i, P (h i) = true <;> simp [hh]
    simp_rw [hfac]
    rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, ENNReal.toReal_mul]

private lemma depPiFinPMF_prob_forall :
    ∀ {k : ℕ} {α : Fin k → Type} (fs : ∀ i : Fin k, PMF (α i))
      (P : ∀ i : Fin k, α i → Bool),
      ((depPiFinPMF fs).toOuterMeasure {v | ∀ i : Fin k, P i (v i) = true}).toReal =
        ∏ i : Fin k, ((fs i).toOuterMeasure {a | P i a = true}).toReal
  | 0, α, _, P => by
    rw [depPiFinPMF, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, ↓reduceIte, ENNReal.toReal_one,
      univ_eq_empty, prod_empty]
  | k + 1, α, fs, P => by
    rw [depPiFinPMF, Fin.prod_univ_castSucc, ← depPiFinPMF_prob_forall (fun j ↦ fs j.castSucc)]
    rw [PMF.toOuterMeasure_bind_apply]
    let consFn : (∀ j : Fin k, α j.castSucc) → α (Fin.last k) → (∀ i : Fin (k + 1), α i) :=
      fun prev last i ↦ Fin.lastCases (motive := α) last prev i
    have hinner : ∀ prev : ∀ j : Fin k, α j.castSucc,
        ((fs (Fin.last k)).map (consFn prev)).toOuterMeasure
          {v | ∀ i : Fin (k + 1), P i (v i) = true} =
        if (∀ j : Fin k, P j.castSucc (prev j) = true) then
          (fs (Fin.last k)).toOuterMeasure {a | P (Fin.last k) a = true}
        else 0 := by
      intro prev
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hprev : ∀ j : Fin k, P j.castSucc (prev j) = true
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hprev hn]
        congr 1; ext a
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, fin_forall_castSucc, consFn,
          Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨fun h ↦ h.2, fun hlast ↦ ⟨hprev, hlast⟩⟩
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hprev]
        have hemp : (consFn prev ⁻¹' {v | ∀ i : Fin (k + 1), P i (v i) = true}) = ∅ := by
          ext a
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, fin_forall_castSucc, consFn,
            Fin.lastCases_castSucc, Set.mem_empty_iff_false, iff_false]
          exact fun hall ↦ hprev hall.1
        simp [hemp]
    classical
    change (∑' prev, depPiFinPMF (fun j ↦ fs j.castSucc) prev *
      ((fs (Fin.last k)).map (consFn prev)).toOuterMeasure
        {v | ∀ i : Fin (k + 1), P i (v i) = true}).toReal = _
    simp_rw [hinner]
    have hfactor : ∀ prev,
        depPiFinPMF (fun j ↦ fs j.castSucc) prev *
          (if ∀ j : Fin k, P j.castSucc (prev j) = true then
            (fs (Fin.last k)).toOuterMeasure {a | P (Fin.last k) a = true} else 0) =
        Set.indicator {prev | ∀ j : Fin k, P j.castSucc (prev j) = true}
          (depPiFinPMF (fun j ↦ fs j.castSucc)) prev *
          (fs (Fin.last k)).toOuterMeasure {a | P (Fin.last k) a = true} := by
      intro prev
      by_cases hp : ∀ j : Fin k, P j.castSucc (prev j) = true <;> simp [hp]
    simp_rw [hfactor]
    rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, ENNReal.toReal_mul]

/-- Full distribution of `OneRoundCoins m ℓ d δ_sub`. -/
noncomputable def oneRoundCoinsPMF {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) (d δ_sub : ℝ) :
    PMF (OneRoundCoins m ℓ d δ_sub) :=
  depPiFinPMF fun a ↦ iidSamples (blockTrialPMF hm hℓ d δ_sub a) (scaleBlocks m ℓ d δ_sub a)

/-- Deterministic verdict of a single block trial `(r, pts)` at scale `a` on string `y` and claimed
block weights `w : Fin (numBlocks m ℓ) → ℕ`. -/
noncomputable def oneRoundTrialPass {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (y : Fin m → Bool) (w : Fin (numBlocks m ℓ) → ℕ) (a : Fin (numScales ℓ))
    (tr : BlockTrial m ℓ d δ_sub a) : Bool :=
  let hp := (block_partition_props hm hℓ).2.1 tr.1
  let b := blockLen m ℓ tr.1
  let lo := blockLo ℓ tr.1
  if isSmallScale ℓ a then
    decide (w tr.1 = intervalHW y lo b)
  else
    let u := scaleSamples m ℓ d δ_sub a
    let emp := #(univ.filter fun i : Fin u ↦ y ⟨lo + (tr.2 i).1, by have := (tr.2 i).2; omega⟩)
    decide (2 * |(emp : ℤ) * (b : ℤ) - (w tr.1 : ℤ) * (u : ℤ)| ≤ (2 ^ a.1 : ℤ) * (u : ℤ))

/-- Deterministic verdict of the entire multi-scale block checker on `(y, w, coins)`. -/
noncomputable def oneRoundAllPass {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (y : Fin m → Bool) (w : Fin (numBlocks m ℓ) → ℕ) (coins : OneRoundCoins m ℓ d δ_sub) : Bool :=
  decide (∀ a : Fin (numScales ℓ), ∀ i : Fin (scaleBlocks m ℓ d δ_sub a),
    oneRoundTrialPass hm hℓ y w a (coins a i) = true)

/-- Executable `OracleProg (Fin m) Bool X Bool` executing one trial `(r, pts)` at scale `a`. -/
noncomputable def execBlockTrial {m ℓ : ℕ} {X : Type} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (w : Fin (numBlocks m ℓ) → ℕ) (a : Fin (numScales ℓ))
    (tr : BlockTrial m ℓ d δ_sub a) : OracleProg (Fin m) Bool X Bool :=
  let hp := (block_partition_props hm hℓ).2.1 tr.1
  let b := blockLen m ℓ tr.1
  let lo := blockLo ℓ tr.1
  if isSmallScale ℓ a then
    (OracleProg.queryVec (fun j : Fin b ↦ (⟨lo + j.1, by omega⟩ : Fin m))).andThen fun ans ↦
      let cnt := #(univ.filter fun j : Fin b ↦ ans j = true)
      .ret (decide (w tr.1 = cnt))
  else
    let u := scaleSamples m ℓ d δ_sub a
    (OracleProg.queryVec
      (fun i : Fin u ↦ (⟨lo + (tr.2 i).1, by have := (tr.2 i).2; omega⟩ : Fin m))).andThen
      fun ans ↦
        let emp := #(univ.filter fun i : Fin u ↦ ans i = true)
        .ret (decide (2 * |(emp : ℤ) * (b : ℤ) - (w tr.1 : ℤ) * (u : ℤ)| ≤
          (2 ^ a.1 : ℤ) * (u : ℤ)))

private lemma execBlockTrial_spec {m ℓ : ℕ} {X : Type} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (y : Fin m → Bool) (D : PMF X) (w : Fin (numBlocks m ℓ) → ℕ) (a : Fin (numScales ℓ))
    (tr : BlockTrial m ℓ d δ_sub a) :
    (execBlockTrial (X := X) hm hℓ w a tr).eval y D =
        PMF.pure (oneRoundTrialPass hm hℓ y w a tr) ∧
      (∀ rem (post : Bool → ℕ → Prop), (∀ r, rem ≤ r → post (oneRoundTrialPass hm hℓ y w a tr) r) →
        (execBlockTrial (X := X) hm hℓ w a tr).QueryBudget (fun _ ↦ true) y
          ((if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d δ_sub a) + rem) post) ∧
      (∀ s (post : Bool → ℕ → Prop), post (oneRoundTrialPass hm hℓ y w a tr) s →
        (execBlockTrial (X := X) hm hℓ w a tr).SampleBudget y s post) := by
  have hp := (block_partition_props hm hℓ).2.1 tr.1
  set b := blockLen m ℓ tr.1
  set lo := blockLo ℓ tr.1
  have hcnt : #(univ.filter fun j : Fin b ↦ y ⟨lo + j.1, by omega⟩ = true) =
      intervalHW y lo b :=
    (intervalHW_eq_card_shift hp.2.2 y).symm
  unfold execBlockTrial oneRoundTrialPass
  by_cases hs : isSmallScale ℓ a = true
  · simp only [hs, ↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind,
      OracleProg.eval_ret]
    refine ⟨by rw [hcnt], fun rem post hpost ↦ ?_, fun s post hpost ↦ ?_⟩
    · refine (OracleProg.queryBudget_andThen
        (k := fun ans : Fin b → Bool ↦
          OracleProg.ret (decide (w tr.1 = #(univ.filter fun j : Fin b ↦ ans j = true))))
        (post := fun v r ↦ v = decide (w tr.1 = intervalHW y lo b) ∧ rem ≤ r)
        (OracleProg.queryBudget_queryVec (fun _ ↦ true) y
          (fun j : Fin b ↦ (⟨lo + j.1, by omega⟩ : Fin m)) rem fun r hr ↦
            ⟨congrArg (fun c ↦ decide (w tr.1 = c)) hcnt, hr⟩)).mono
        (Nat.add_le_add_right hp.2.1 rem)
        (fun _ r r' ⟨hv, hr⟩ hrr' ↦ hv ▸ hpost r' (hr.trans hrr'))
    · refine OracleProg.sampleBudget_andThen
        (OracleProg.sampleBudget_queryVec y _ s ?_)
      simp only [OracleProg.sampleBudget_ret]
      rwa [hcnt]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, OracleProg.eval_andThen,
      OracleProg.eval_queryVec, PMF.pure_bind, OracleProg.eval_ret, true_and]
    refine ⟨fun rem post hpost ↦ ?_, fun s post hpost ↦ ?_⟩
    · exact OracleProg.queryBudget_andThen
        (OracleProg.queryBudget_queryVec (fun _ ↦ true) y _ rem fun r hr ↦ hpost r hr)
    · exact OracleProg.sampleBudget_andThen (OracleProg.sampleBudget_queryVec y _ s hpost)

/-- Conjoin `k` Boolean `OracleProg`s sequentially. -/
private def progAllFin {Q A X : Type} :
    ∀ {k : ℕ}, (Fin k → OracleProg Q A X Bool) → OracleProg Q A X Bool
  | 0, _ => .ret true
  | _ + 1, fs =>
    (progAllFin (fun j ↦ fs j.castSucc)).andThen fun b1 ↦
      (fs (Fin.last _)).andThen fun b2 ↦ .ret (b1 && b2)

private lemma progAllFin_spec {Q A X : Type} (orc : Q → A) (D : PMF X) :
    ∀ {k : ℕ} (fs : Fin k → OracleProg Q A X Bool) (bs : Fin k → Bool) (qs : Fin k → ℕ),
      (∀ i, (fs i).eval orc D = PMF.pure (bs i)) →
      (∀ i rem (post : Bool → ℕ → Prop), (∀ r, rem ≤ r → post (bs i) r) →
        (fs i).QueryBudget (fun _ ↦ true) orc (qs i + rem) post) →
      (∀ i s (post : Bool → ℕ → Prop), post (bs i) s → (fs i).SampleBudget orc s post) →
      (progAllFin fs).eval orc D = PMF.pure (decide (∀ i, bs i = true)) ∧
        (∀ rem (post : Bool → ℕ → Prop), (∀ r, rem ≤ r → post (decide (∀ i, bs i = true)) r) →
          (progAllFin fs).QueryBudget (fun _ ↦ true) orc ((∑ i, qs i) + rem) post) ∧
        (∀ s (post : Bool → ℕ → Prop), post (decide (∀ i, bs i = true)) s →
          (progAllFin fs).SampleBudget orc s post)
  | 0, _, _, _, _, _, _ => by
    simp only [progAllFin, OracleProg.eval_ret, IsEmpty.forall_iff, decide_true,
      univ_eq_empty, sum_empty, zero_add, OracleProg.queryBudget_ret, OracleProg.sampleBudget_ret,
      true_and]
    exact ⟨fun rem _ h ↦ h rem le_rfl, fun _ _ h ↦ h⟩
  | k + 1, fs, bs, qs, hev, hq, hs => by
    obtain ⟨ih_e, ih_q, ih_s⟩ := progAllFin_spec orc D (fun j ↦ fs j.castSucc)
      (fun j ↦ bs j.castSucc) (fun j ↦ qs j.castSucc)
      (fun j ↦ hev j.castSucc) (fun j ↦ hq j.castSucc) (fun j ↦ hs j.castSucc)
    have hdec : (decide (∀ j : Fin k, bs j.castSucc = true) && bs (Fin.last k)) =
        decide (∀ i : Fin (k + 1), bs i = true) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        fin_forall_castSucc]
    refine ⟨?_, fun rem post hpost ↦ ?_, fun s post hpost ↦ ?_⟩
    · simp [progAllFin, OracleProg.eval_andThen, ih_e, hev (Fin.last k), hdec]
    · rw [Fin.sum_univ_castSucc, add_assoc]
      refine OracleProg.queryBudget_andThen (ih_q (qs (Fin.last k) + rem) _ fun r hr ↦ ?_)
      refine (OracleProg.queryBudget_andThen
        (post := fun v r' ↦ v = decide (∀ i : Fin (k + 1), bs i = true) ∧ rem ≤ r')
        (hq (Fin.last k) rem
          (fun b2 r' ↦
            (OracleProg.ret (decide (∀ j : Fin k, bs j.castSucc = true) && b2)).QueryBudget
              (fun _ ↦ true) orc r'
              (fun v r'' ↦ v = decide (∀ i : Fin (k + 1), bs i = true) ∧ rem ≤ r''))
          fun r' hr' ↦ ⟨hdec, hr'⟩)).mono hr
        (fun _ r₁ r₂ ⟨hv, hr₁⟩ hr₁₂ ↦ hv ▸ hpost r₂ (hr₁.trans hr₁₂))
    · refine OracleProg.sampleBudget_andThen (ih_s s _ ?_)
      exact OracleProg.sampleBudget_andThen
        (hs (Fin.last k) s _ (by simpa [hdec] using hpost))

/-- Full executable multi-scale one-round block-weight verification `OracleProg`. -/
noncomputable def oneRoundCheckProg {m ℓ : ℕ} {X : Type} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (w : Fin (numBlocks m ℓ) → ℕ) (coins : OneRoundCoins m ℓ d δ_sub) :
    OracleProg (Fin m) Bool X Bool :=
  progAllFin fun a : Fin (numScales ℓ) ↦
    progAllFin fun i : Fin (scaleBlocks m ℓ d δ_sub a) ↦
      execBlockTrial hm hℓ w a (coins a i)

/-- Evaluation, worst-case query budget `oneRoundQueries m ℓ d δ_sub`, and zero sample budget for
`oneRoundCheckProg`. -/
theorem oneRoundCheckProg_spec {m ℓ : ℕ} {X : Type} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (y : Fin m → Bool) (D : PMF X) (w : Fin (numBlocks m ℓ) → ℕ)
    (coins : OneRoundCoins m ℓ d δ_sub) :
    (oneRoundCheckProg (X := X) hm hℓ w coins).eval y D =
        PMF.pure (oneRoundAllPass hm hℓ y w coins) ∧
      (oneRoundCheckProg (X := X) hm hℓ w coins).QueryBudget (fun _ ↦ true) y
        (oneRoundQueries m ℓ d δ_sub) (fun _ _ ↦ True) ∧
      (oneRoundCheckProg (X := X) hm hℓ w coins).SampleBudget y 0 (fun _ _ ↦ True) := by
  have hinner := fun a : Fin (numScales ℓ) ↦
    progAllFin_spec y D (fun i ↦ execBlockTrial (X := X) hm hℓ w a (coins a i))
      (fun i ↦ oneRoundTrialPass hm hℓ y w a (coins a i))
      (fun _ ↦ if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d δ_sub a)
      (fun i ↦ (execBlockTrial_spec hm hℓ y D w a (coins a i)).1)
      (fun i ↦ (execBlockTrial_spec hm hℓ y D w a (coins a i)).2.1)
      (fun i ↦ (execBlockTrial_spec hm hℓ y D w a (coins a i)).2.2)
  have houter := progAllFin_spec y D
    (fun a ↦ progAllFin fun i ↦ execBlockTrial (X := X) hm hℓ w a (coins a i))
    (fun a ↦ decide (∀ i, oneRoundTrialPass hm hℓ y w a (coins a i) = true))
    (fun a ↦ ∑ _i : Fin (scaleBlocks m ℓ d δ_sub a),
      if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d δ_sub a)
    (fun a ↦ (hinner a).1) (fun a ↦ (hinner a).2.1) (fun a ↦ (hinner a).2.2)
  have hdec : decide (∀ a : Fin (numScales ℓ),
      decide (∀ i, oneRoundTrialPass hm hℓ y w a (coins a i) = true) = true) =
      oneRoundAllPass hm hℓ y w coins := by
    simp [oneRoundAllPass]
  have hq_eq : (∑ a : Fin (numScales ℓ), ∑ _i : Fin (scaleBlocks m ℓ d δ_sub a),
      if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d δ_sub a) + 0 =
      oneRoundQueries m ℓ d δ_sub := by
    simp [oneRoundQueries]
  refine ⟨by rw [oneRoundCheckProg, houter.1, hdec], ?_, houter.2.2 0 _ trivial⟩
  rw [← hq_eq]
  exact houter.2.1 0 _ fun _ _ ↦ trivial

/-- Single-block Hoeffding failure bound at a large scale `a`: for any fixed block `r`, drawing
`u_a = scaleSamples m ℓ d δ_sub a` i.i.d. uniform positions in block `r` yields empirical mean
deviating by more than `2^a / (3 b)` from `w_r^* / b` with probability at most
`δ_sub / (2 * numScales ℓ * scaleBlocks m ℓ d δ_sub a)`. -/
private lemma block_hoeffding_tail {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (hδ0 : 0 < δ_sub) (y : Fin m → Bool) (a : Fin (numScales ℓ))
    (r : Fin (numBlocks m ℓ)) :
    let hp := (block_partition_props hm hℓ).2.1 r
    let b := blockLen m ℓ r
    let lo := blockLo ℓ r
    let _ : Nonempty (Fin b) := ⟨⟨0, hp.1⟩⟩
    let u := scaleSamples m ℓ d δ_sub a
    let unifB := Cslib.Probability.PMF.uniformOfFintype (Fin b)
    ((iidSamples unifB u).toOuterMeasure
      {pts : Fin u → Fin b |
        (2 ^ a.1 : ℝ) / (3 * (b : ℝ)) <
          |(#(univ.filter fun i : Fin u ↦ y ⟨lo + (pts i).1, by have := (pts i).2; omega⟩) : ℝ) /
              (u : ℝ) - (intervalHW y lo b : ℝ) / (b : ℝ)|}).toReal ≤
      δ_sub / (2 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d δ_sub a : ℝ)) := by
  intro hp b lo _ u unifB
  let f : Fin b → ℝ := fun j ↦ if y ⟨lo + j.1, by omega⟩ = true then 1 else 0
  have hf : ∀ j : Fin b, f j ∈ Set.Icc 0 1 := fun j ↦ by
    dsimp [f]; split_ifs <;> constructor <;> norm_num
  have hu_pos : 0 < u := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hp.1
  have hmean : ∑ j : Fin b, (unifB j).toReal * f j = (intervalHW y lo b : ℝ) / (b : ℝ) := by
    simp only [unifB, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div, ← sum_div, f, sum_boole]
    congr 1; norm_cast
    exact (intervalHW_eq_card_shift hp.2.2 y).symm
  have hemp_eq : ∀ pts : Fin u → Fin b,
      (#(univ.filter fun i : Fin u ↦ y ⟨lo + (pts i).1, by have := (pts i).2; omega⟩) : ℝ) =
        ∑ i : Fin u, f (pts i) := fun pts ↦ by simp [f, sum_boole]
  simp_rw [hemp_eq, ← hmean]
  refine (iidSamples_hoeffding_abs_gt unifB f hf hu_pos (by positivity)).trans ?_
  set L' : ℝ := (numScales ℓ : ℝ)
  set s_a : ℝ := (scaleBlocks m ℓ d δ_sub a : ℝ)
  have hL'_pos : 0 < L' := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsa_pos : 0 < s_a := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  have harg_pos : 0 < 4 * L' * s_a / δ_sub := by positivity
  have hu_ge : 5 * Real.log (4 * L' * s_a / δ_sub) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ) ≤
      (u : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hb_le : (b : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hp.2.1) 2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hpow_eq : ((2 ^ a.1 : ℝ)) ^ 2 = (2 ^ (2 * a.1) : ℝ) := by
    rw [← pow_mul, mul_comm]
  have hexp_bound : Real.log (4 * L' * s_a / δ_sub) ≤
      2 * (u : ℝ) * ((2 ^ a.1 : ℝ) / (3 * (b : ℝ))) ^ 2 := by
    have hlog_cases := le_or_gt (Real.log (4 * L' * s_a / δ_sub)) 0
    rcases hlog_cases with hle0 | hlog_pos
    · exact hle0.trans (by positivity)
    · have h1 : (2 ^ a.1 : ℝ) ^ 2 / (9 * (ℓ : ℝ) ^ 2) ≤
          ((2 ^ a.1 : ℝ) / (3 * (b : ℝ))) ^ 2 := by
        rw [div_pow, show (3 * (b : ℝ)) ^ 2 = 9 * (b : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc
        Real.log (4 * L' * s_a / δ_sub)
          ≤ (10 / 9 : ℝ) * Real.log (4 * L' * s_a / δ_sub) := by linarith
        _ = 2 * (5 * Real.log (4 * L' * s_a / δ_sub) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ)) *
              ((2 ^ a.1 : ℝ) ^ 2 / (9 * (ℓ : ℝ) ^ 2)) := by
            rw [hpow_eq]; field_simp; ring
        _ ≤ 2 * (u : ℝ) * ((2 ^ a.1 : ℝ) / (3 * (b : ℝ))) ^ 2 := by
            have hm1 := mul_le_mul_of_nonneg_left hu_ge (show (0 : ℝ) ≤ 2 by norm_num)
            exact mul_le_mul hm1 h1 (by positivity) (by positivity)
  calc
    2 * Real.exp (-2 * (u : ℝ) * ((2 ^ a.1 : ℝ) / (3 * (b : ℝ))) ^ 2)
      ≤ 2 * Real.exp (-Real.log (4 * L' * s_a / δ_sub)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = 2 * (δ_sub / (4 * L' * s_a)) := by
        rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
    _ = δ_sub / (2 * L' * s_a) := by field_simp; ring

private lemma bern_prod_ge {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1 ∧ 1 - p i ≤ q i ∧ 0 ≤ p i) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, q i := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    intro h
    rw [sum_insert hx, prod_insert hx]
    have hx' := h x (mem_insert_self x s)
    have hih := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    by_cases hpos : 0 ≤ 1 - p x
    · have h1 : (1 - p x) * (1 - ∑ i ∈ s, p i) ≤ q x * ∏ i ∈ s, q i := by
        by_cases hs0 : 0 ≤ 1 - ∑ i ∈ s, p i
        · exact mul_le_mul hx'.2.2.1 hih hs0 hx'.1
        · exact (mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)).trans
            (mul_nonneg hx'.1 (prod_nonneg fun i hi ↦ (h i (mem_insert_of_mem hi)).1))
      have hsum0 : 0 ≤ ∑ i ∈ s, p i := sum_nonneg fun i hi ↦ (h i (mem_insert_of_mem hi)).2.2.2
      nlinarith
    · have hsum0 : 0 ≤ ∑ i ∈ s, p i := sum_nonneg fun i hi ↦ (h i (mem_insert_of_mem hi)).2.2.2
      have hprod0 : 0 ≤ q x * ∏ i ∈ s, q i :=
        mul_nonneg hx'.1 (prod_nonneg fun i hi ↦ (h i (mem_insert_of_mem hi)).1)
      linarith

/-- **Completeness of the multi-scale one-round checker**: when the prover provides the true block
weights `w r = intervalHW y (blockLo ℓ r) (blockLen m ℓ r)`, the checker accepts with probability at
least `1 - δ_sub` (in fact `≥ 1 - δ_sub / 2`). -/
theorem oneRoundCheck_complete {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (hδ0 : 0 < δ_sub) (y : Fin m → Bool) (w : Fin (numBlocks m ℓ) → ℕ)
    (hw : ∀ r, w r = intervalHW y (blockLo ℓ r) (blockLen m ℓ r)) :
    1 - δ_sub ≤
      ((oneRoundCoinsPMF hm hℓ d δ_sub).toOuterMeasure
        {coins | oneRoundAllPass hm hℓ y w coins = true}).toReal := by
  -- Bound the single-trial pass probability from below by `1 - δ_sub / (2 L' s_a)`.
  have htrial : ∀ a : Fin (numScales ℓ),
      1 - δ_sub / (2 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d δ_sub a : ℝ)) ≤
        ((blockTrialPMF hm hℓ d δ_sub a).toOuterMeasure
          {tr | oneRoundTrialPass hm hℓ y w a tr = true}).toReal := by
    intro a
    rw [blockTrialPMF]
    refine pmf_bind_prob_ge _ _ _ fun r _ ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hs : isSmallScale ℓ a = true
    · have huniv : ((fun pts ↦ (⟨r, pts⟩ : BlockTrial m ℓ d δ_sub a)) ⁻¹'
          {tr | oneRoundTrialPass hm hℓ y w a tr = true}) = Set.univ := by
        ext pts; simp [oneRoundTrialPass, hs, hw r]
      rw [huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
      have : 0 ≤ δ_sub / (2 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d δ_sub a : ℝ)) := by positivity
      linarith
    · set b := blockLen m ℓ r
      set lo := blockLo ℓ r
      set u := scaleSamples m ℓ d δ_sub a
      have hp := (block_partition_props hm hℓ).2.1 r
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hp.1
      have hu_pos : (0 : ℝ) < (u : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
      let _ : Nonempty (Fin b) := ⟨⟨0, hp.1⟩⟩
      set S := (fun pts ↦ (⟨r, pts⟩ : BlockTrial m ℓ d δ_sub a)) ⁻¹'
        {tr | oneRoundTrialPass hm hℓ y w a tr = true}
      rw [show S = Sᶜᶜ from (compl_compl S).symm, pmf_prob_compl]
      have hfail_sub : Sᶜ ⊆
          {pts : Fin u → Fin b |
            (2 ^ a.1 : ℝ) / (3 * (b : ℝ)) <
              |(#(univ.filter fun i : Fin u ↦
                  y ⟨lo + (pts i).1, by have := (pts i).2; omega⟩) : ℝ) / (u : ℝ) -
                (intervalHW y lo b : ℝ) / (b : ℝ)|} := by
        intro pts hpts
        simp only [S, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, oneRoundTrialPass,
          hs, Bool.false_eq_true, ↓reduceIte, hw r, decide_eq_true_eq, not_le] at hpts
        rw [Set.mem_ofPred_eq]
        have hreal : ((2 ^ a.1 : ℝ) * (u : ℝ)) <
            2 * |(#(univ.filter fun i : Fin u ↦
                y ⟨lo + (pts i).1, by have := (pts i).2; omega⟩) : ℝ) * (b : ℝ) -
              (intervalHW y lo b : ℝ) * (u : ℝ)| := by exact_mod_cast hpts
        have hdiff : |(#(univ.filter fun i : Fin u ↦
              y ⟨lo + (pts i).1, by have := (pts i).2; omega⟩) : ℝ) / (u : ℝ) -
            (intervalHW y lo b : ℝ) / (b : ℝ)| =
            |(#(univ.filter fun i : Fin u ↦
              y ⟨lo + (pts i).1, by have := (pts i).2; omega⟩) : ℝ) * (b : ℝ) -
            (intervalHW y lo b : ℝ) * (u : ℝ)| / ((u : ℝ) * (b : ℝ)) := by
          rw [div_sub_div _ _ hu_pos.ne' hb_pos.ne', abs_div, abs_of_pos (mul_pos hu_pos hb_pos),
            mul_comm (u : ℝ) (intervalHW y lo b : ℝ)]
        rw [hdiff, lt_div_iff₀ (mul_pos hu_pos hb_pos)]
        have h2a_pos : (0 : ℝ) < (2 ^ a.1 : ℝ) * (u : ℝ) := by positivity
        have h23 : (2 ^ a.1 : ℝ) / (3 * (b : ℝ)) * ((u : ℝ) * (b : ℝ)) =
            (2 ^ a.1 : ℝ) * (u : ℝ) / 3 := by field_simp
        rw [h23]; linarith
      have htail := (pmf_prob_mono _ hfail_sub).trans
        (block_hoeffding_tail hm hℓ hδ0 y a r)
      linarith
  let Pscale : ∀ a : Fin (numScales ℓ),
      (Fin (scaleBlocks m ℓ d δ_sub a) → BlockTrial m ℓ d δ_sub a) → Bool :=
    fun a v ↦ decide (∀ i, oneRoundTrialPass hm hℓ y w a (v i) = true)
  have heq_set : {coins : OneRoundCoins m ℓ d δ_sub | oneRoundAllPass hm hℓ y w coins = true} =
      {coins | ∀ a, Pscale a (coins a) = true} := by
    ext coins; simp [oneRoundAllPass, Pscale]
  rw [heq_set, oneRoundCoinsPMF, depPiFinPMF_prob_forall _ Pscale]
  dsimp only [Pscale]
  have hscale : ∀ a : Fin (numScales ℓ),
      1 - δ_sub / (2 * (numScales ℓ : ℝ)) ≤
        (((iidSamples (blockTrialPMF hm hℓ d δ_sub a) (scaleBlocks m ℓ d δ_sub a)).toOuterMeasure
          {v | decide (∀ i, oneRoundTrialPass hm hℓ y w a (v i) = true) = true}).toReal) := by
    intro a
    simp only [decide_eq_true_eq]
    rw [iidSamples_prob_forall]
    have hpow_prod :
        ((blockTrialPMF hm hℓ d δ_sub a).toOuterMeasure
          {tr | oneRoundTrialPass hm hℓ y w a tr = true}).toReal ^ scaleBlocks m ℓ d δ_sub a =
        ∏ _i : Fin (scaleBlocks m ℓ d δ_sub a),
          ((blockTrialPMF hm hℓ d δ_sub a).toOuterMeasure
            {tr | oneRoundTrialPass hm hℓ y w a tr = true}).toReal := by
      rw [prod_const, card_fin]
    rw [hpow_prod]
    have hsum_eq : ∑ _i : Fin (scaleBlocks m ℓ d δ_sub a),
        δ_sub / (2 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d δ_sub a : ℝ)) =
        δ_sub / (2 * (numScales ℓ : ℝ)) := by
      rw [sum_const, card_fin, nsmul_eq_mul]
      have hsa : (scaleBlocks m ℓ d δ_sub a : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)).ne'
      have hL : (numScales ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne'
      field_simp
    rw [← hsum_eq]
    refine bern_prod_ge univ _ _ fun _ _ ↦ ⟨ENNReal.toReal_nonneg, ?_, htrial a, by positivity⟩
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))
      ENNReal.one_ne_top).mpr (pmf_outerMeasure_le_one _ _)
  have htot_sum : ∑ _a : Fin (numScales ℓ), δ_sub / (2 * (numScales ℓ : ℝ)) = δ_sub / 2 := by
    rw [sum_const, card_fin, nsmul_eq_mul]
    have hL : (numScales ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne'
    field_simp
  have hprod_lb := bern_prod_ge univ (fun _ : Fin (numScales ℓ) ↦ δ_sub / (2 * (numScales ℓ : ℝ)))
    (fun a ↦ ((iidSamples (blockTrialPMF hm hℓ d δ_sub a)
      (scaleBlocks m ℓ d δ_sub a)).toOuterMeasure
      {v | decide (∀ i, oneRoundTrialPass hm hℓ y w a (v i) = true) = true}).toReal)
    (fun a _ ↦ ⟨ENNReal.toReal_nonneg, by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))
        ENNReal.one_ne_top).mpr (pmf_outerMeasure_le_one _ _),
      hscale a, by positivity⟩)
  rw [htot_sum] at hprod_lb
  linarith

/-- **Soundness of the multi-scale one-round checker**: for any claimed total weight `W` and valid
block weights `w` (`∀ r, w r ≤ blockLen m ℓ r` and `∑ r, w r = W`), if `|W - ‖y‖₁| > d > 0` and
`δ_sub ∈ (0, 1)`, the checker accepts with probability at most `δ_sub`. -/
theorem oneRoundCheck_sound {m ℓ W : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) {d δ_sub : ℝ}
    (hd0 : 0 < d) (hδ0 : 0 < δ_sub) (hδ1 : δ_sub < 1)
    (y : Fin m → Bool) (w : Fin (numBlocks m ℓ) → ℕ)
    (hw_le : ∀ r, w r ≤ blockLen m ℓ r) (hw_sum : ∑ r, w r = W)
    (hfar : d < |(W : ℝ) - (absHammingWeight y : ℝ)|) :
    ((oneRoundCoinsPMF hm hℓ d δ_sub).toOuterMeasure
      {coins | oneRoundAllPass hm hℓ y w coins = true}).toReal ≤ δ_sub := by
  have hpart := block_partition_props hm hℓ
  let e : Fin (numBlocks m ℓ) → ℕ := fun r ↦
    ((w r : ℤ) - (intervalHW y (blockLo ℓ r) (blockLen m ℓ r) : ℤ)).natAbs
  have he_le : ∀ r, e r ≤ blockLen m ℓ r := fun r ↦ by
    have h1 := hw_le r
    have h2 := intervalHW_le y (blockLo ℓ r) (blockLen m ℓ r)
    dsimp [e]; omega
  have he_sum : d < (∑ r : Fin (numBlocks m ℓ), e r : ℝ) := by
    have htri : |(W : ℝ) - (absHammingWeight y : ℝ)| ≤ ∑ r, (e r : ℝ) := by
      rw [← hw_sum, ← hpart.2.2 y, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ le_of_eq ?_)
      have hcast : ((e r : ℕ) : ℝ) =
          |(w r : ℝ) - (intervalHW y (blockLo ℓ r) (blockLen m ℓ r) : ℝ)| := by
        have hz : ((e r : ℤ) : ℝ) =
            |(w r : ℝ) - (intervalHW y (blockLo ℓ r) (blockLen m ℓ r) : ℝ)| := by
          dsimp only [e]
          rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        exact_mod_cast hz
      exact hcast.symm
    exact lt_of_lt_of_le hfar (by simpa using htri)
  -- Dyadic pigeonhole over `a : Fin (numScales ℓ)`.
  let S : Fin (numScales ℓ) → Finset (Fin (numBlocks m ℓ)) := fun a ↦
    univ.filter fun r ↦ 2 ^ a.1 ≤ e r ∧ e r < 2 ^ (a.1 + 1)
  have hdyad : (∑ r, e r : ℝ) ≤ ∑ a : Fin (numScales ℓ), (#(S a) : ℝ) * (2 ^ (a.1 + 1) : ℝ) := by
    have hnat : ∑ r, e r ≤ ∑ a : Fin (numScales ℓ), #(S a) * 2 ^ (a.1 + 1) := by
      have hr_bound : ∀ r : Fin (numBlocks m ℓ),
          e r ≤ ∑ a : Fin (numScales ℓ), if r ∈ S a then 2 ^ (a.1 + 1) else 0 := by
        intro r
        by_cases he0 : e r = 0
        · simp [he0]
        · have he_ℓ : e r ≤ ℓ := (he_le r).trans (hpart.2.1 r).2.1
          let idx := Nat.log 2 (e r)
          have hidx_lt : idx < numScales ℓ :=
            Nat.lt_succ_of_le (Nat.log_mono_right he_ℓ)
          let aIdx : Fin (numScales ℓ) := ⟨idx, hidx_lt⟩
          have hmem : r ∈ S aIdx := mem_filter.mpr ⟨mem_univ r,
            Nat.pow_log_le_self 2 he0, Nat.lt_pow_succ_log_self Nat.one_lt_two (e r)⟩
          calc
            e r ≤ 2 ^ (idx + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two (e r)).le
            _ = (if r ∈ S aIdx then 2 ^ (aIdx.1 + 1) else 0) := by simp [aIdx, hmem]
            _ ≤ ∑ a : Fin (numScales ℓ), if r ∈ S a then 2 ^ (a.1 + 1) else 0 :=
                single_le_sum (f := fun a : Fin (numScales ℓ) ↦
                  if r ∈ S a then 2 ^ (a.1 + 1) else 0) (fun _ _ ↦ Nat.zero_le _)
                  (mem_univ aIdx)
      calc
        ∑ r, e r ≤ ∑ r, ∑ a : Fin (numScales ℓ), if r ∈ S a then 2 ^ (a.1 + 1) else 0 :=
          sum_le_sum fun r _ ↦ hr_bound r
        _ = ∑ a : Fin (numScales ℓ), #(S a) * 2 ^ (a.1 + 1) := by
          rw [sum_comm]; refine sum_congr rfl fun a _ ↦ by simp
    exact_mod_cast hnat
  have hex_scale : ∃ a : Fin (numScales ℓ),
      d / (numScales ℓ : ℝ) < (#(S a) : ℝ) * (2 ^ (a.1 + 1) : ℝ) := by
    by_contra hall
    push Not at hall
    have hle : ∑ a : Fin (numScales ℓ), (#(S a) : ℝ) * (2 ^ (a.1 + 1) : ℝ) ≤ d := by
      calc
        ∑ a : Fin (numScales ℓ), (#(S a) : ℝ) * (2 ^ (a.1 + 1) : ℝ)
          ≤ ∑ _a : Fin (numScales ℓ), d / (numScales ℓ : ℝ) := sum_le_sum fun a _ ↦ hall a
        _ = d := by
          rw [sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀]
          exact Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne'
    linarith
  obtain ⟨a₀, ha₀⟩ := hex_scale
  let k := numBlocks m ℓ
  let L' := numScales ℓ
  let s₀ := scaleBlocks m ℓ d δ_sub a₀
  let p₀ : ℝ := d / ((L' : ℝ) * (k : ℝ) * (2 ^ (a₀.1 + 1) : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hpart.1
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hp₀_lt : p₀ < (#(S a₀) : ℝ) / (k : ℝ) := by
    dsimp only [p₀]
    rw [div_lt_div_iff₀ (by positivity) hk_pos]
    rw [div_lt_iff₀ hL'_pos] at ha₀
    have hmul := mul_lt_mul_of_pos_right ha₀ hk_pos
    have hring : (#(S a₀) : ℝ) * ((L' : ℝ) * (k : ℝ) * (2 ^ (a₀.1 + 1) : ℝ)) =
        #(S a₀) * (2 ^ (a₀.1 + 1) : ℝ) * (L' : ℝ) * (k : ℝ) := by ring
    linarith
  -- Bound the single-trial pass probability at scale `a₀` by `1 - p₀ / 2`.
  have htrial_le : ((blockTrialPMF hm hℓ d δ_sub a₀).toOuterMeasure
      {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true}).toReal ≤ 1 - p₀ / 2 := by
    -- Whenever `r ∈ S a₀`, conditional pass probability is `≤ 1 / 2`.
    have hbad_block : ∀ r ∈ S a₀,
        let _ : Nonempty (Fin (blockLen m ℓ r)) := ⟨⟨0, (hpart.2.1 r).1⟩⟩
        (PMF.toOuterMeasure
          ((iidSamples (Cslib.Probability.PMF.uniformOfFintype (Fin (blockLen m ℓ r)))
            (scaleSamples m ℓ d δ_sub a₀)).map (fun pts ↦ (⟨r, pts⟩ : BlockTrial m ℓ d δ_sub a₀)))
          {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true}).toReal ≤ 1 / 2 := by
      intro r hr _
      have her : 2 ^ a₀.1 ≤ e r := (mem_filter.mp hr).2.1
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hs : isSmallScale ℓ a₀ = true
      · have hemp : ((fun pts ↦ (⟨r, pts⟩ : BlockTrial m ℓ d δ_sub a₀)) ⁻¹'
            {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true}) = ∅ := by
          ext pts
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, oneRoundTrialPass, hs, ↓reduceIte,
            decide_eq_true_eq, Set.mem_empty_iff_false, iff_false]
          intro heq
          have he0 : e r = 0 := by simp [e, heq]
          have : 1 ≤ 2 ^ a₀.1 := Nat.one_le_pow a₀.1 2 (by norm_num)
          omega
        simp [hemp]
      · have hpr := hpart.2.1 r
        set b := blockLen m ℓ r
        set lo := blockLo ℓ r
        set u := scaleSamples m ℓ d δ_sub a₀
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hpr.1
        have hu_pos : (0 : ℝ) < (u : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
        have hpass_sub : ((fun pts ↦ (⟨r, pts⟩ : BlockTrial m ℓ d δ_sub a₀)) ⁻¹'
            {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true}) ⊆
            {pts : Fin u → Fin b |
              (2 ^ a₀.1 : ℝ) / (3 * (b : ℝ)) <
                |(#(univ.filter fun i : Fin u ↦
                    y ⟨lo + (pts i).1, by have := (pts i).2; have := hpr.2.2; omega⟩) : ℝ) /
                      (u : ℝ) -
                  (intervalHW y lo b : ℝ) / (b : ℝ)|} := by
          intro pts hpts
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, oneRoundTrialPass, hs,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpts
          rw [Set.mem_ofPred_eq]
          set empNat : ℕ := #(univ.filter fun i : Fin u ↦
            y ⟨lo + (pts i).1, by have := (pts i).2; have := hpr.2.2; omega⟩)
          set emp : ℝ := (empNat : ℝ)
          set wr : ℝ := (w r : ℝ)
          set wt : ℝ := (intervalHW y lo b : ℝ)
          have hclose : 2 * |emp * (b : ℝ) - wr * (u : ℝ)| ≤ (2 ^ a₀.1 : ℝ) * (u : ℝ) := by
            have hz : ((2 * |(empNat : ℤ) * (b : ℤ) - (w r : ℤ) * (u : ℤ)| : ℤ) : ℝ) ≤
                (((2 ^ a₀.1 : ℤ) * (u : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hpts
            simpa only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
              Int.cast_pow, Int.cast_ofNat, emp, wr] using hz
          have hgap : (2 ^ a₀.1 : ℝ) ≤ |wr - wt| := by
            have hcast : ((e r : ℕ) : ℝ) = |wr - wt| := by
              have hz : ((e r : ℤ) : ℝ) = |wr - wt| := by
                dsimp only [e, wr, wt, lo, b]
                rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
                  Int.cast_natCast]
              exact_mod_cast hz
            rw [← hcast]; exact_mod_cast her
          have hclose_div : |emp / (u : ℝ) - wr / (b : ℝ)| ≤ (2 ^ a₀.1 : ℝ) / (2 * (b : ℝ)) := by
            rw [div_sub_div _ _ hu_pos.ne' hb_pos.ne', abs_div,
              abs_of_pos (mul_pos hu_pos hb_pos), mul_comm (u : ℝ) wr,
              div_le_div_iff₀ (mul_pos hu_pos hb_pos) (by positivity)]
            nlinarith
          have hgap_div : (2 ^ a₀.1 : ℝ) / (b : ℝ) ≤ |wr / (b : ℝ) - wt / (b : ℝ)| := by
            rw [← sub_div, abs_div, abs_of_pos hb_pos]
            exact div_le_div_of_nonneg_right hgap hb_pos.le
          have htri : |wr / (b : ℝ) - wt / (b : ℝ)| ≤
              |emp / (u : ℝ) - wr / (b : ℝ)| + |emp / (u : ℝ) - wt / (b : ℝ)| := by
            have heq : wr / (b : ℝ) - wt / (b : ℝ) =
                -(emp / (u : ℝ) - wr / (b : ℝ)) + (emp / (u : ℝ) - wt / (b : ℝ)) := by ring
            rw [heq]
            exact (abs_add_le _ _).trans (by rw [abs_neg])
          have hhalf : (2 ^ a₀.1 : ℝ) / (2 * (b : ℝ)) ≤ |emp / (u : ℝ) - wt / (b : ℝ)| := by
            have : (2 ^ a₀.1 : ℝ) / (b : ℝ) - (2 ^ a₀.1 : ℝ) / (2 * (b : ℝ)) =
                (2 ^ a₀.1 : ℝ) / (2 * (b : ℝ)) := by field_simp; ring
            linarith
          have hstrict : (2 ^ a₀.1 : ℝ) / (3 * (b : ℝ)) < (2 ^ a₀.1 : ℝ) / (2 * (b : ℝ)) := by
            have h2a : (0 : ℝ) < (2 ^ a₀.1 : ℝ) := by positivity
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact lt_of_lt_of_le hstrict hhalf
        refine (pmf_prob_mono _ hpass_sub).trans
          ((block_hoeffding_tail hm hℓ hδ0 y a₀ r).trans ?_)
        have hLs : 1 ≤ (L' : ℝ) * (s₀ : ℝ) := by
          have h1 : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log 2 ℓ)
          have h2 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast le_max_left 1 _
          nlinarith
        have hLs_pos : 0 < 2 * (L' : ℝ) * (s₀ : ℝ) := by linarith
        rw [div_le_div_iff₀ hLs_pos (by norm_num)]
        nlinarith
    -- Average over `r ~ uniformOfFintype (Fin k)`.
    let _ : Nonempty (Fin k) := ⟨⟨0, hpart.1⟩⟩
    rw [blockTrialPMF, PMF.toOuterMeasure_bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum fun r _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ r)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))]
    refine (sum_le_sum fun r (_ : r ∈ univ) ↦
      show (Cslib.Probability.PMF.uniformOfFintype (Fin k) r *
        (let _ : Nonempty (Fin (blockLen m ℓ r)) := ⟨⟨0, (hpart.2.1 r).1⟩⟩
         PMF.toOuterMeasure
           ((iidSamples (Cslib.Probability.PMF.uniformOfFintype (Fin (blockLen m ℓ r)))
             (scaleSamples m ℓ d δ_sub a₀)).map
             (fun pts ↦ (⟨r, pts⟩ : BlockTrial m ℓ d δ_sub a₀)))
           {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true})).toReal ≤
        (1 / (k : ℝ)) * (if r ∈ S a₀ then (1 / 2 : ℝ) else 1) from by
        rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hr : r ∈ S a₀
        · simp only [hr, ↓reduceIte]; exact hbad_block r hr
        · simp only [hr, ↓reduceIte]
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_le_toReal
            (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))
            ENNReal.one_ne_top).mpr (pmf_outerMeasure_le_one _ _)).trans ?_
    calc
      ∑ r : Fin k, (1 / (k : ℝ)) * (if r ∈ S a₀ then (1 / 2 : ℝ) else 1)
        = 1 - ((#(S a₀) : ℝ) / (k : ℝ)) / 2 := by
          rw [← mul_sum]
          have hite : ∀ r : Fin k, (if r ∈ S a₀ then (1 / 2 : ℝ) else 1) =
              1 - (1 / 2 : ℝ) * (if r ∈ S a₀ then 1 else 0) := fun r ↦ by split_ifs <;> norm_num
          simp_rw [hite, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
            sum_const, card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ 1 - p₀ / 2 := by linarith
  -- Project `oneRoundAllPass` onto scale `a₀` and take `s₀`-th power.
  let Pa₀ : ∀ a : Fin (numScales ℓ),
      (Fin (scaleBlocks m ℓ d δ_sub a) → BlockTrial m ℓ d δ_sub a) → Bool :=
    fun a v ↦ if a = a₀ then decide (∀ i, oneRoundTrialPass hm hℓ y w a (v i) = true) else true
  have hsub_a₀ : {coins : OneRoundCoins m ℓ d δ_sub | oneRoundAllPass hm hℓ y w coins = true} ⊆
      {coins | ∀ a : Fin (numScales ℓ), Pa₀ a (coins a) = true} := by
    intro coins hc
    simp only [Set.mem_ofPred_eq, oneRoundAllPass, decide_eq_true_eq, Pa₀] at hc ⊢
    intro a; split_ifs with ha <;> simp [hc a]
  refine (pmf_prob_mono _ hsub_a₀).trans ?_
  rw [oneRoundCoinsPMF, depPiFinPMF_prob_forall _ Pa₀]
  dsimp only [Pa₀]
  have hprod_eq : (∏ a : Fin L',
      ((iidSamples (blockTrialPMF hm hℓ d δ_sub a) (scaleBlocks m ℓ d δ_sub a)).toOuterMeasure
        {v | (if a = a₀ then decide (∀ i, oneRoundTrialPass hm hℓ y w a (v i) = true)
              else true) = true}).toReal) =
      ((blockTrialPMF hm hℓ d δ_sub a₀).toOuterMeasure
        {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true}).toReal ^ s₀ := by
    rw [prod_eq_single a₀]
    · simp only [↓reduceIte, decide_eq_true_eq]
      exact iidSamples_prob_forall (blockTrialPMF hm hℓ d δ_sub a₀) s₀
        (oneRoundTrialPass hm hℓ y w a₀)
    · intro a _ ha
      have huniv : {v : Fin (scaleBlocks m ℓ d δ_sub a) → BlockTrial m ℓ d δ_sub a |
          (if a = a₀ then decide (∀ i, oneRoundTrialPass hm hℓ y w a (v i) = true)
           else true) = true} = Set.univ := by ext v; simp [ha]
      rw [huniv, PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    · intro hm'; exact absurd (mem_univ a₀) hm'
  rw [hprod_eq]
  have hs₀_ge : 2 * Real.log (1 / δ_sub) / p₀ ≤ (s₀ : ℝ) := by
    have h1 : 2 * Real.log (1 / δ_sub) * (L' : ℝ) * (k : ℝ) * (2 ^ (a₀.1 + 1) : ℝ) / d ≤
        (s₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have heq : 2 * Real.log (1 / δ_sub) / p₀ =
        2 * Real.log (1 / δ_sub) * (L' : ℝ) * (k : ℝ) * (2 ^ (a₀.1 + 1) : ℝ) / d := by
      dsimp only [p₀]; field_simp
    rwa [heq]
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hexp_s₀ : Real.log (1 / δ_sub) ≤ (p₀ / 2) * (s₀ : ℝ) := by
    rw [div_le_iff₀ hp₀_pos] at hs₀_ge; linarith
  calc
    ((blockTrialPMF hm hℓ d δ_sub a₀).toOuterMeasure
        {tr | oneRoundTrialPass hm hℓ y w a₀ tr = true}).toReal ^ s₀
      ≤ (1 - p₀ / 2) ^ s₀ := pow_le_pow_left₀ ENNReal.toReal_nonneg htrial_le s₀
    _ ≤ Real.exp (-(p₀ / 2)) ^ s₀ := by
        have h1p0 : 0 ≤ 1 - p₀ / 2 :=
          le_trans ENNReal.toReal_nonneg htrial_le
        exact pow_le_pow_left₀ h1p0 (by linarith [Real.add_one_le_exp (-(p₀ / 2))]) s₀
    _ = Real.exp (-((p₀ / 2) * (s₀ : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / δ_sub)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ_sub := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]

private lemma log_two_and_clog_bounds :
    (0.65 : ℝ) ≤ Real.log 2 ∧
      (∀ {N : ℕ}, 1 ≤ N → (Nat.clog 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) + 1) ∧
      (∀ {N : ℕ}, 1 ≤ N → (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ)) ∧
      Real.log (1 / (1 / 6 : ℝ)) ≤ 2 := by
  have hl2 : (0.65 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-0.065 : ℝ)
    have h2 : (1 - 0.065 : ℝ) ^ (10 : ℕ) ≤ Real.exp (-0.65) := by
      have : Real.exp (-0.65) = Real.exp (-0.065) ^ (10 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
    have h3 : Real.exp 0.65 ≤ 2 := by
      have hprod : Real.exp 0.65 * Real.exp (-0.65) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hnum : (1 : ℝ) ≤ 2 * (1 - 0.065 : ℝ) ^ (10 : ℕ) := by norm_num
      nlinarith [Real.exp_pos (0.65 : ℝ)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h3
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith
  refine ⟨hl2, ?_, ?_, ?_⟩
  · intro N hN
    by_cases h1 : N = 1
    · subst h1; simp
    · let c := Nat.clog 2 N
      have hc_pos : 1 ≤ c := by
        by_contra hc0
        have hc_eq : c = 0 := by omega
        have hle2 : N ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two N
        rw [hc_eq, pow_zero] at hle2; omega
      have hpow : 2 ^ (c - 1) < N := by
        by_contra hle; push Not at hle
        have hc_le : c ≤ c - 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle
        omega
      have hlogN : ((c - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have hpr : ((2 : ℝ) ^ (c - 1)) ≤ (N : ℝ) := by exact_mod_cast hpow.le
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hpr
      have hc_sub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub hc_pos, Nat.cast_one]
      rw [hc_sub] at hlogN
      have : (c : ℝ) - 1 ≤ 2 * Real.log (N : ℝ) := by
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)]
      linarith
  · intro N hN
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    nlinarith [show (0 : ℝ) ≤ Nat.log 2 N from Nat.cast_nonneg _]
  · norm_num
    have h5 := Real.add_one_le_exp (1 / 5 : ℝ)
    have h6 : Real.exp 2 = Real.exp (1 / 5) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    rw [h6]
    exact le_trans (show (6 : ℝ) ≤ (6 / 5 : ℝ) ^ (10 : ℕ) by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 10)

private lemma oneRound_scale_term_ub {g d : ℝ} {m ℓ : ℕ}
    (hg0 : 0 < g) (hinv_ge1 : 1 ≤ 1 / g) (hd_pos : 0 < d) (hℓ_pos : 0 < ℓ)
    (hd_lb : 24 / g ≤ d) (hkℓ_ub : (numBlocks m ℓ : ℝ) * (ℓ : ℝ) ≤ 115 / g ^ 2)
    (hlog_pos : 0 < Real.log (2 / g)) (hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 / g))
    (hL'_ub : (numScales ℓ : ℝ) ≤ 12 * Real.log (2 / g))
    (hL'_7 : (numScales ℓ : ℝ) ≤ 7 * Real.log (2 / g))
    (hcore : (numBlocks m ℓ : ℝ) * (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) / d ≤
      22 * (1 / g) ^ ((4 : ℝ) / 3))
    (hsa_ub : ∀ a : Fin (numScales ℓ),
      (scaleBlocks m ℓ d (1 / 6) a : ℝ) ≤
        7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) * (2 ^ (a.1 + 1) : ℝ) / d)
    (a : Fin (numScales ℓ)) :
    (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
      ((if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d (1 / 6) a : ℕ) : ℝ) ≤
      250000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by
  by_cases hs : isSmallScale ℓ a = true
  · simp only [hs, ↓reduceIte]
    have h2a_sq : (2 ^ a.1 : ℝ) ^ 2 ≤ (ℓ : ℝ) := by
      simp only [isSmallScale, decide_eq_true_eq] at hs
      rw [← pow_mul, mul_comm]; exact_mod_cast hs
    have h2a_le : (2 ^ (a.1 + 1) : ℝ) ≤ 2 * Real.sqrt (ℓ : ℝ) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h2a_sq) (by norm_num)
    calc
      (scaleBlocks m ℓ d (1 / 6) a : ℝ) * (ℓ : ℝ)
        ≤ (7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) / d) *
            (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right ((hsa_ub a).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_le (by positivity))
              hd_pos.le)) (by positivity)
      _ = 14 * (numScales ℓ : ℝ) *
            ((numBlocks m ℓ : ℝ) * (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) / d) := by ring
      _ ≤ 14 * (7 * Real.log (2 / g)) * (22 * (1 / g) ^ ((4 : ℝ) / 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL'_7 (by norm_num)) hcore
            (by positivity) (by positivity)
      _ = 2156 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by ring
      _ ≤ 250000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by
          have : 2156 * Real.log (2 / g) ≤ 250000 * (Real.log (2 / g)) ^ 2 := by nlinarith
          nlinarith [show 0 ≤ (1 / g) ^ ((4 : ℝ) / 3) by positivity]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have h2a_gt : (ℓ : ℝ) < (2 ^ (2 * a.1) : ℝ) := by
      simp only [isSmallScale, decide_eq_true_eq, not_le] at hs; exact_mod_cast hs
    have h2a_sqrt : Real.sqrt (ℓ : ℝ) ≤ (2 ^ a.1 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul, mul_comm]; exact h2a_gt.le⟩
    have h2a_le_2ℓ : (2 ^ (a.1 + 1) : ℝ) ≤ 2 * (ℓ : ℝ) := by
      have ha_le : a.1 ≤ Nat.log 2 ℓ := Nat.lt_succ_iff.mp a.2
      have hpow : 2 ^ a.1 ≤ ℓ :=
        (Nat.pow_le_pow_right (by decide) ha_le).trans (Nat.pow_log_le_self 2 hℓ_pos.ne')
      have hpow_r : ((2 : ℝ) ^ a.1) ≤ (ℓ : ℝ) := by exact_mod_cast hpow
      rw [pow_succ]; linarith
    have hlog_arg : Real.log (4 * (numScales ℓ : ℝ) *
        (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6)) ≤ 20 * Real.log (2 / g) := by
      have h2g_ge2 : 2 ≤ 2 / g := by rw [div_eq_mul_one_div]; linarith
      have hL_g : (numScales ℓ : ℝ) ≤ 12 * (2 / g) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 2 / g by positivity); linarith
      have hsa_g : (scaleBlocks m ℓ d (1 / 6) a : ℝ) ≤ 202 * (2 / g) ^ (3 : ℕ) := by
        have hstep1 : (scaleBlocks m ℓ d (1 / 6) a : ℝ) ≤
            14 * (numScales ℓ : ℝ) * ((numBlocks m ℓ : ℝ) * (ℓ : ℝ)) / d := by
          refine (hsa_ub a).trans (div_le_div_of_nonneg_right ?_ hd_pos.le)
          have hLk0 : 0 ≤ (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) := by positivity
          nlinarith
        calc
          (scaleBlocks m ℓ d (1 / 6) a : ℝ)
            ≤ 14 * (numScales ℓ : ℝ) * ((numBlocks m ℓ : ℝ) * (ℓ : ℝ)) / d := hstep1
          _ ≤ 14 * (12 * (2 / g)) * (115 / g ^ 2) / (24 / g) :=
              div_le_div₀ (by positivity)
                (mul_le_mul (by linarith) hkℓ_ub (by positivity) (by positivity))
                (by positivity) hd_lb
          _ = (805 / 2 : ℝ) * (2 / g) ^ (2 : ℕ) := by field_simp; ring
          _ ≤ 202 * (2 / g) ^ (3 : ℕ) := by
              have hcube : (2 / g) ^ (3 : ℕ) = (2 / g) * (2 / g) ^ (2 : ℕ) := by ring
              have hsq0 : (0 : ℝ) ≤ (2 / g) ^ (2 : ℕ) := by positivity
              nlinarith
      have hprod : 4 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6) ≤
          (2 / g) ^ (20 : ℕ) := by
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hL_g (show (0 : ℝ) ≤ 4 by norm_num))
          hsa_g (by positivity) (by positivity)
        have hd1 : 4 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6) ≤
            58176 * (2 / g) ^ (4 : ℕ) := by
          have := div_le_div_of_nonneg_right hm1 (show (0 : ℝ) ≤ 1 / 6 by norm_num); linarith
        have h2 : (58176 : ℝ) ≤ (2 / g) ^ (16 : ℕ) :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2g_ge2 16)
        calc
          4 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6)
            ≤ (2 / g) ^ (16 : ℕ) * (2 / g) ^ (4 : ℕ) := by
              nlinarith [show 0 ≤ (2 / g) ^ (4 : ℕ) by positivity]
          _ = (2 / g) ^ (20 : ℕ) := by ring
      have harg_pos : 0 < 4 * (numScales ℓ : ℝ) * (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6) := by
        have hL1 : (0 : ℝ) < (numScales ℓ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hs1 : (0 : ℝ) < (scaleBlocks m ℓ d (1 / 6) a : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
        positivity
      exact (Real.log_le_log harg_pos hprod).trans (by rw [Real.log_pow]; norm_num)
    have hua_ub : (scaleSamples m ℓ d (1 / 6) a : ℝ) ≤
        100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ) + 1 := by
      let Y := 5 * Real.log (4 * (numScales ℓ : ℝ) *
        (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6)) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ)
      have hY0 : 0 ≤ Y := by
        have h1 : (1 : ℝ) ≤ 4 * (numScales ℓ : ℝ) *
            (scaleBlocks m ℓ d (1 / 6) a : ℝ) / (1 / 6) := by
          have : (1 : ℝ) ≤ (numScales ℓ : ℝ) := by exact_mod_cast Nat.succ_pos _
          have : (1 : ℝ) ≤ (scaleBlocks m ℓ d (1 / 6) a : ℝ) := by
            exact_mod_cast le_max_left 1 _
          nlinarith
        have := Real.log_nonneg h1; dsimp [Y]; positivity
      have hY_le : Y ≤ 100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      have hceilY : (⌈Y⌉₊ : ℝ) ≤ 100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ) + 1 :=
        by linarith [(Nat.ceil_lt_add_one hY0).le]
      change ((max 1 ⌈Y⌉₊ : ℕ) : ℝ) ≤ _
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith [show 0 ≤ 100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 /
        (2 ^ (2 * a.1) : ℝ) by positivity]) hceilY
    have hpow2 : (2 ^ (2 * a.1) : ℝ) = (2 ^ a.1 : ℝ) * (2 ^ a.1 : ℝ) := by
      rw [← sq, ← pow_mul, mul_comm]
    have hℓ_div : (ℓ : ℝ) / (2 ^ a.1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (ℓ : ℝ) = Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt (ℓ : ℝ) * (2 ^ a.1 : ℝ) :=
            mul_le_mul_of_nonneg_left h2a_sqrt (Real.sqrt_nonneg _)
    have hp1 : (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
        (100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ)) ≤
        215600 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by
      calc
        (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
            (100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ))
          ≤ (7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) * (2 ^ (a.1 + 1) : ℝ) / d) *
              (100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ)) :=
            mul_le_mul_of_nonneg_right (hsa_ub a) (by positivity)
        _ = 1400 * (numScales ℓ : ℝ) * Real.log (2 / g) *
              ((numBlocks m ℓ : ℝ) * (ℓ : ℝ) * ((ℓ : ℝ) / (2 ^ a.1 : ℝ)) / d) := by
            rw [pow_succ, hpow2]; field_simp; ring
        _ ≤ 1400 * (7 * Real.log (2 / g)) * Real.log (2 / g) *
              (22 * (1 / g) ^ ((4 : ℝ) / 3)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL'_7 (by norm_num))
                hlog_pos.le)
              ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_div (by positivity))
                hd_pos.le).trans hcore)
              (by positivity) (by positivity)
        _ = 215600 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by ring
    have hp2 : (scaleBlocks m ℓ d (1 / 6) a : ℝ) ≤
        2000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by
      have h1g_le43 : 1 / g ≤ (1 / g) ^ ((4 : ℝ) / 3) := by
        conv_lhs => rw [← Real.rpow_one (1 / g)]
        exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by norm_num)
      calc
        (scaleBlocks m ℓ d (1 / 6) a : ℝ)
          ≤ 14 * (numScales ℓ : ℝ) * ((numBlocks m ℓ : ℝ) * (ℓ : ℝ)) / d :=
            (hsa_ub a).trans (div_le_div_of_nonneg_right
              (by nlinarith [show 0 ≤ (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) by positivity])
              hd_pos.le)
        _ ≤ 14 * (12 * Real.log (2 / g)) * (115 / g ^ 2) / (24 / g) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (by linarith) hkℓ_ub (by positivity) (by positivity))
              (by positivity) hd_lb
        _ = 805 * (1 / g) * Real.log (2 / g) := by field_simp; ring
        _ ≤ 805 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1g_le43 (by norm_num))
              hlog_pos.le
        _ ≤ 2000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by
            have : 805 * Real.log (2 / g) ≤ 2000 * (Real.log (2 / g)) ^ 2 := by nlinarith
            nlinarith [show 0 ≤ (1 / g) ^ ((4 : ℝ) / 3) by positivity]
    calc
      (scaleBlocks m ℓ d (1 / 6) a : ℝ) * (scaleSamples m ℓ d (1 / 6) a : ℝ)
        ≤ (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
            (100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hua_ub (by positivity)
      _ = (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
            (100 * Real.log (2 / g) * (ℓ : ℝ) ^ 2 / (2 ^ (2 * a.1) : ℝ)) +
          (scaleBlocks m ℓ d (1 / 6) a : ℝ) := by ring
      _ ≤ 250000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 := by
          nlinarith [show 0 ≤ (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 by positivity]

private lemma oneRound_scaleBlocks_ub {d : ℝ} {m ℓ : ℕ}
    (hd_pos : 0 < d) (hkd : d ≤ 5 * (numBlocks m ℓ : ℝ))
    (hlog6 : Real.log (1 / (1 / 6 : ℝ)) ≤ 2) (a : Fin (numScales ℓ)) :
    (scaleBlocks m ℓ d (1 / 6) a : ℝ) ≤
      7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) * (2 ^ (a.1 + 1) : ℝ) / d := by
  let F : ℝ := (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) * (2 ^ (a.1 + 1) : ℝ)
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hbase : 1 ≤ 3 * F / d := by
    rw [one_le_div hd_pos]
    have hL1 : (1 : ℝ) ≤ (numScales ℓ : ℝ) := by exact_mod_cast Nat.succ_pos _
    have h2a : (2 : ℝ) ≤ (2 ^ (a.1 + 1) : ℝ) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ a.1 := one_le_pow₀ (by norm_num); linarith
    have hk0 : 0 ≤ (numBlocks m ℓ : ℝ) := Nat.cast_nonneg _
    have hLk : (numBlocks m ℓ : ℝ) ≤ (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) :=
      le_mul_of_one_le_left hk0 hL1
    dsimp [F]; nlinarith
  let X : ℝ := 2 * Real.log (1 / (1 / 6 : ℝ)) * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) *
    (2 ^ (a.1 + 1) : ℝ) / d
  have hXF : X = (2 * Real.log (1 / (1 / 6 : ℝ))) * F / d := by dsimp [X, F]; ring
  have hX0 : 0 ≤ X := by
    rw [hXF]
    have hlg0 : 0 ≤ Real.log (1 / (1 / 6 : ℝ)) := Real.log_nonneg (by norm_num)
    positivity
  have hX_le : X ≤ 4 * F / d := by
    rw [hXF]; refine div_le_div_of_nonneg_right ?_ hd_pos.le
    nlinarith [mul_le_mul_of_nonneg_right hlog6 hF0]
  have hceil : (⌈X⌉₊ : ℝ) ≤ 7 * F / d := by
    linarith [(Nat.ceil_lt_add_one hX0).le, show 4 * F / d + 3 * F / d = 7 * F / d by ring]
  change ((max 1 ⌈X⌉₊ : ℕ) : ℝ) ≤ 7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) *
    (2 ^ (a.1 + 1) : ℝ) / d
  rw [Nat.cast_max, Nat.cast_one, show 7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) *
    (2 ^ (a.1 + 1) : ℝ) / d = 7 * F / d by dsimp [F]; ring]
  exact max_le (hbase.trans (div_le_div_of_nonneg_right (by linarith) hd_pos.le)) hceil

private lemma oneRound_numScales_le_seven {g : ℝ} {ℓ : ℕ}
    (hg0 : 0 < g) (hinv_ge1 : 1 ≤ 1 / g) (hℓ_pos : 0 < ℓ)
    (hl2 : (0.65 : ℝ) ≤ Real.log (2 / g))
    (hℓ_10 : (ℓ : ℝ) ≤ 10 * (1 / g) ^ ((2 : ℝ) / 3)) :
    (numScales ℓ : ℝ) ≤ 7 * Real.log (2 / g) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 ℓ ≤ 10 * (1 / g) ^ ((2 : ℝ) / 3) :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hℓ_pos.ne') hℓ_10
  have h10 : 10 * (1 / g) ^ ((2 : ℝ) / 3) ≤ (2 / g) ^ (7 / 2 : ℝ) := by
    have h1 : (10 : ℝ) ≤ (2 : ℝ) ^ (7 / 2 : ℝ) := by
      have hsq : (10 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by norm_num) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    have h2 : (1 / g) ^ ((2 : ℝ) / 3) ≤ (1 / g) ^ (7 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by norm_num)
    calc
      10 * (1 / g) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (7 / 2 : ℝ) * (1 / g) ^ (7 / 2 : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 / g) ^ (7 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity), ← div_eq_mul_one_div]
  have hlog_ineq := Real.log_le_log (by positivity) (hpow.trans h10)
  rw [Real.log_pow, Real.log_rpow (by positivity)] at hlog_ineq
  dsimp only [numScales]; rw [Nat.cast_add, Nat.cast_one]
  have ha_nn : (0 : ℝ) ≤ (Nat.log 2 ℓ : ℝ) := Nat.cast_nonneg _
  have h1 : (0.65 : ℝ) * (Nat.log 2 ℓ : ℝ) ≤ (7 / 2) * Real.log (2 / g) := by
    have hl2_base : (0.65 : ℝ) ≤ Real.log 2 := log_two_and_clog_bounds.1
    nlinarith
  linarith

/-- Explicit `Õ(1 / g ^ (4 / 3))` upper bounds on block-weight communication and verifier queries
for the canonical Theorem 3.4 parameters `m = ⌈96 / g ^ 2⌉₊`, `d = (g / 4) * m`, `δ_sub = 1 / 6`,
and `ℓ = max 1 ⌈d ^ (2 / 3)⌉₊` across all `g ∈ (0, 1]`. -/
theorem oneRound_canonical_complexity {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    let m := ⌈96 / g ^ 2⌉₊
    let d := g / 4 * (m : ℝ)
    let ℓ := max 1 ⌈d ^ ((2 : ℝ) / 3)⌉₊
    (numBlocks m ℓ * Nat.clog 2 (ℓ + 1) : ℝ) ≤
        200 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) ∧
      (oneRoundQueries m ℓ d (1 / 6) : ℝ) ≤
        2000000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 3 := by
  intro m d ℓ
  have hinv_ge1 : 1 ≤ 1 / g := (one_le_div hg0).mpr hg1
  obtain ⟨hl2, hclog_le, hlog_nat_le, hlog6⟩ := log_two_and_clog_bounds
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log (2 / g) :=
    Real.log_le_log (by norm_num) (by rw [div_eq_mul_one_div]; linarith)
  have hlog_pos : 0 < Real.log (2 / g) := lt_of_lt_of_le (by linarith) hlog_ge
  -- Bounds on `m`, `d`, `ℓ`, `k`, `L'`.
  have hm_lb : 96 / g ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ub : (m : ℝ) ≤ 97 / g ^ 2 := by
    have h1 : (m : ℝ) ≤ 96 / g ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1g2 : 1 ≤ 1 / g ^ 2 := by
      rw [one_div, ← inv_pow, ← one_div]; nlinarith
    linarith [show 97 / g ^ 2 = 96 / g ^ 2 + 1 / g ^ 2 by ring]
  have hd_lb : 24 / g ≤ d := by
    dsimp [d]
    have : g / 4 * (96 / g ^ 2) = 24 / g := by field_simp; ring
    nlinarith
  have hd_ub : d ≤ 25 / g := by
    dsimp [d]
    have : g / 4 * (97 / g ^ 2) ≤ 25 / g := by
      rw [show g / 4 * (97 / g ^ 2) = (97 / 4) / g by field_simp]
      exact div_le_div_of_nonneg_right (by norm_num) hg0.le
    nlinarith
  have hd_ge24 : 24 ≤ d := by
    have h24 : 24 ≤ 24 / g := by rw [div_eq_mul_one_div]; linarith
    linarith
  have hd_pos : 0 < d := by linarith
  have hd23_ge1 : 1 ≤ d ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hℓ_lb : d ^ ((2 : ℝ) / 3) ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hℓ_ub : (ℓ : ℝ) ≤ 2 * d ^ ((2 : ℝ) / 3) := by
    have hceil_pos : 1 ≤ ⌈d ^ ((2 : ℝ) / 3)⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by positivity)).ne'
    have hmax : ℓ = ⌈d ^ ((2 : ℝ) / 3)⌉₊ := max_eq_right hceil_pos
    rw [hmax]
    linarith [(Nat.ceil_lt_add_one (show 0 ≤ d ^ ((2 : ℝ) / 3) by positivity)).le]
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hpow23 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ (3 : ℕ) ≤ b ^ (2 : ℕ) →
      a ≤ b ^ ((2 : ℝ) / 3) := fun ha hb h ↦ by
    have hr := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_mul hb] at hr
    norm_num at hr; exact hr
  have hpow23' : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ (2 : ℕ) ≤ b ^ (3 : ℕ) →
      a ^ ((2 : ℝ) / 3) ≤ b := fun ha hb h ↦ by
    have hr := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_mul hb] at hr
    norm_num at hr; exact hr
  have hd23_ub : d ^ ((2 : ℝ) / 3) ≤ 9 * (1 / g) ^ ((2 : ℝ) / 3) :=
    (Real.rpow_le_rpow hd_pos.le (by rwa [mul_one_div]) (by norm_num)).trans
      ((Real.mul_rpow (by norm_num) (by positivity)).trans_le
        (mul_le_mul_of_nonneg_right (hpow23' (by norm_num) (by norm_num) (by norm_num))
          (by positivity)))
  have hd23_lb : 8 * (1 / g) ^ ((2 : ℝ) / 3) ≤ d ^ ((2 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_right (hpow23 (b := 24) (by norm_num) (by norm_num) (by norm_num))
      (by positivity)).trans ((Real.mul_rpow (by norm_num) (by positivity)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) (by rwa [mul_one_div]) (by norm_num)))
  have hg_rpow_split : (1 / g) ^ (2 : ℕ) =
      (1 / g) ^ ((2 : ℝ) / 3) * (1 / g) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add (by positivity), show (2 : ℝ) / 3 + 4 / 3 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hg43_ge1 : 1 ≤ (1 / g) ^ ((4 : ℝ) / 3) := Real.one_le_rpow hinv_ge1 (by norm_num)
  have hg23_le_g2 : (1 / g) ^ ((2 : ℝ) / 3) ≤ (1 / g) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by norm_num)
  have hnb_mul : (numBlocks m ℓ : ℝ) * (ℓ : ℝ) ≤ (m : ℝ) + (ℓ : ℝ) := by
    have := Nat.div_mul_le_self (m + ℓ - 1) ℓ
    exact_mod_cast (show numBlocks m ℓ * ℓ ≤ m + ℓ by dsimp [numBlocks]; omega)
  have hk_ub : (numBlocks m ℓ : ℝ) ≤ 14 * (1 / g) ^ ((4 : ℝ) / 3) := by
    have hdiv : (numBlocks m ℓ : ℝ) ≤ (m : ℝ) / (ℓ : ℝ) + 1 := by
      have hr := (le_div_iff₀ (Nat.cast_pos.mpr hℓ_pos)).mpr hnb_mul
      rwa [add_div, div_self (Nat.cast_pos.mpr hℓ_pos).ne'] at hr
    have hm' : (m : ℝ) ≤ 97 * (1 / g) ^ (2 : ℕ) := by rwa [one_div, inv_pow, ← div_eq_mul_inv]
    have hmℓ : (m : ℝ) / (ℓ : ℝ) ≤ (97 / 8) * (1 / g) ^ ((4 : ℝ) / 3) :=
      (div_le_div₀ (by positivity) hm' (by positivity) (hd23_lb.trans hℓ_lb)).trans_eq
        (by rw [hg_rpow_split]; field_simp)
    linarith
  have hkℓ_ub : (numBlocks m ℓ : ℝ) * (ℓ : ℝ) ≤ 115 / g ^ 2 := by
    have hℓ_g2 : (ℓ : ℝ) ≤ 18 / g ^ 2 := by
      have h1 : (ℓ : ℝ) ≤ 18 * (1 / g) ^ (2 : ℕ) := by linarith
      rwa [one_div, inv_pow, ← div_eq_mul_inv] at h1
    linarith [show 97 / g ^ 2 + 18 / g ^ 2 = 115 / g ^ 2 by ring]
  have hℓ1_log : Real.log ((ℓ + 1 : ℕ) : ℝ) ≤ 5 * Real.log (2 / g) := by
    have h2g_ge2 : 2 ≤ 2 / g := by rw [div_eq_mul_one_div]; linarith
    have hℓ1_le : ((ℓ + 1 : ℕ) : ℝ) ≤ (2 / g) ^ (5 : ℕ) := by
      have h1 : ((ℓ + 1 : ℕ) : ℝ) ≤ 19 * (1 / g) := by
        have h23_le1 : (1 / g) ^ ((2 : ℝ) / 3) ≤ 1 / g := by
          conv_rhs => rw [← Real.rpow_one (1 / g)]
          exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by norm_num)
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith
      have h2 : (2 / g) ^ (5 : ℕ) = 32 * (1 / g) * (1 / g) ^ (4 : ℕ) := by ring
      have h3 : 1 ≤ (1 / g) ^ (4 : ℕ) := one_le_pow₀ hinv_ge1
      nlinarith
    calc
      Real.log ((ℓ + 1 : ℕ) : ℝ) ≤ Real.log ((2 / g) ^ (5 : ℕ)) :=
        Real.log_le_log (by positivity) hℓ1_le
      _ = 5 * Real.log (2 / g) := by rw [Real.log_pow]; norm_num
  have hclog_ℓ1 : (Nat.clog 2 (ℓ + 1) : ℝ) ≤ 12 * Real.log (2 / g) := by
    have h1 := hclog_le (show 1 ≤ ℓ + 1 by omega)
    linarith
  have hL'_ub : (numScales ℓ : ℝ) ≤ 12 * Real.log (2 / g) := by
    dsimp only [numScales]
    rw [Nat.cast_add, Nat.cast_one]
    have h1 := hlog_nat_le hℓ_pos
    have h2 : Real.log (ℓ : ℝ) ≤ Real.log ((ℓ + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hℓ_pos) (by exact_mod_cast Nat.le_succ ℓ)
    linarith
  refine ⟨?_, ?_⟩
  · -- Part 1: Block-weight communication `k * clog 2 (ℓ + 1) ≤ 200 * (1/g)^(4/3) * log(2/g)`.
    calc
      (numBlocks m ℓ : ℝ) * (Nat.clog 2 (ℓ + 1) : ℝ)
        ≤ (14 * (1 / g) ^ ((4 : ℝ) / 3)) * (12 * Real.log (2 / g)) :=
          mul_le_mul hk_ub hclog_ℓ1 (by positivity) (by positivity)
      _ = 168 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by ring
      _ ≤ 200 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by
          have : 0 ≤ (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by positivity
          linarith
  · -- Part 2: Verifier queries `oneRoundQueries m ℓ d (1/6) ≤ 2000000 * (1/g)^(4/3) * log(2/g)^3`.
    have hkd : d ≤ 5 * (numBlocks m ℓ : ℝ) := by
      have hkℓ_m : (m : ℝ) ≤ (numBlocks m ℓ : ℝ) * (ℓ : ℝ) := by
        have hnat : m ≤ numBlocks m ℓ * ℓ := by
          have hdiv := Nat.div_add_mod (m + ℓ - 1) ℓ
          rw [mul_comm] at hdiv
          have hmod := Nat.mod_lt (m + ℓ - 1) hℓ_pos
          change m ≤ (m + ℓ - 1) / ℓ * ℓ
          omega
        exact_mod_cast hnat
      have hdℓ : d * (ℓ : ℝ) ≤ 5 * (m : ℝ) := by
        have hg13 : g * (1 / g) ^ ((2 : ℝ) / 3) ≤ 1 := by
          have h1 : (1 / g) ^ ((2 : ℝ) / 3) ≤ 1 / g := by
            conv_rhs => rw [← Real.rpow_one (1 / g)]
            exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by norm_num)
          calc g * (1 / g) ^ ((2 : ℝ) / 3) ≤ g * (1 / g) := mul_le_mul_of_nonneg_left h1 hg0.le
            _ = 1 := mul_one_div_cancel hg0.ne'
        have hℓ18 : (ℓ : ℝ) ≤ 18 * (1 / g) ^ ((2 : ℝ) / 3) := by linarith
        calc
          d * (ℓ : ℝ) = (m : ℝ) / 4 * (g * (ℓ : ℝ)) := by dsimp [d]; ring
          _ ≤ (m : ℝ) / 4 * (g * (18 * (1 / g) ^ ((2 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ18 hg0.le) (by positivity)
          _ = (9 / 2 : ℝ) * (m : ℝ) * (g * (1 / g) ^ ((2 : ℝ) / 3)) := by ring
          _ ≤ (9 / 2 : ℝ) * (m : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hg13 (by positivity)
          _ ≤ 5 * (m : ℝ) := by linarith [show (0 : ℝ) ≤ m by positivity]
      have h5kℓ : d * (ℓ : ℝ) ≤ 5 * (numBlocks m ℓ : ℝ) * (ℓ : ℝ) := by linarith
      exact le_of_mul_le_mul_right h5kℓ (Nat.cast_pos.mpr hℓ_pos)
    have hsa_ub : ∀ a : Fin (numScales ℓ),
        (scaleBlocks m ℓ d (1 / 6) a : ℝ) ≤
          7 * (numScales ℓ : ℝ) * (numBlocks m ℓ : ℝ) * (2 ^ (a.1 + 1) : ℝ) / d :=
      oneRound_scaleBlocks_ub hd_pos hkd hlog6
    have hsqrt_ℓ : Real.sqrt (ℓ : ℝ) ≤ (9 / 2 : ℝ) * (1 / g) ^ ((1 : ℝ) / 3) := by
      have h18 : (ℓ : ℝ) ≤ 18 * (1 / g) ^ ((2 : ℝ) / 3) := by linarith
      have hsq : 18 * (1 / g) ^ ((2 : ℝ) / 3) ≤ ((9 / 2 : ℝ) * (1 / g) ^ ((1 : ℝ) / 3)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((1 / g) ^ _), ← Real.rpow_mul (by positivity)]
        have h23 : (0 : ℝ) ≤ (1 / g) ^ ((2 : ℝ) / 3) := by positivity
        have heq : ((1 : ℝ) / 3) * ((2 : ℕ) : ℝ) = (2 : ℝ) / 3 := by norm_num
        rw [heq]; linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h18.trans hsq⟩
    have hcore : (numBlocks m ℓ : ℝ) * (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) / d ≤
        22 * (1 / g) ^ ((4 : ℝ) / 3) := by
      have hsplit13 : (1 / g) ^ (2 : ℕ) * (1 / g) ^ ((1 : ℝ) / 3) =
          (1 / g) * (1 / g) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity),
          show ((2 : ℕ) : ℝ) + 1 / 3 = 1 + 4 / 3 by norm_num,
          Real.rpow_add (by positivity), Real.rpow_one]
      have hkℓ' : (numBlocks m ℓ : ℝ) * (ℓ : ℝ) ≤ 115 * (1 / g) ^ (2 : ℕ) := by
        rwa [one_div, inv_pow, ← div_eq_mul_inv]
      have hdlb' : 24 * (1 / g) ≤ d := by rwa [mul_one_div]
      calc
        (numBlocks m ℓ : ℝ) * (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) / d
          ≤ (115 * (1 / g) ^ (2 : ℕ)) * ((9 / 2 : ℝ) * (1 / g) ^ ((1 : ℝ) / 3)) /
              (24 * (1 / g)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hkℓ' hsqrt_ℓ (Real.sqrt_nonneg _) (by positivity))
              (by positivity) hdlb'
        _ = (115 * (9 / 2) / 24) * (1 / g) ^ ((4 : ℝ) / 3) := by
            rw [mul_mul_mul_comm, hsplit13]; field_simp
        _ ≤ 22 * (1 / g) ^ ((4 : ℝ) / 3) := by
            have : (0 : ℝ) ≤ (1 / g) ^ ((4 : ℝ) / 3) := by positivity
            linarith
    have hℓ_10 : (ℓ : ℝ) ≤ 10 * (1 / g) ^ ((2 : ℝ) / 3) := by
      have hceil_pos : 1 ≤ ⌈d ^ ((2 : ℝ) / 3)⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      rw [show ℓ = ⌈d ^ ((2 : ℝ) / 3)⌉₊ from max_eq_right hceil_pos]
      have hlt := (Nat.ceil_lt_add_one (show 0 ≤ d ^ ((2 : ℝ) / 3) by positivity)).le
      have h1 : 1 ≤ (1 / g) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hinv_ge1 (by norm_num)
      linarith
    have hL'_7 : (numScales ℓ : ℝ) ≤ 7 * Real.log (2 / g) :=
      oneRound_numScales_le_seven hg0 hinv_ge1 hℓ_pos (hl2.trans hlog_ge) hℓ_10
    have hterm_ub : ∀ a : Fin (numScales ℓ),
        (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
          ((if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d (1 / 6) a : ℕ) : ℝ) ≤
        250000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2 :=
      oneRound_scale_term_ub hg0 hinv_ge1 hd_pos hℓ_pos hd_lb hkℓ_ub hlog_pos (by linarith)
        hL'_ub hL'_7 hcore hsa_ub
    unfold oneRoundQueries
    rw [Nat.cast_sum]; simp_rw [Nat.cast_mul]
    have hsum_le : ∑ a : Fin (numScales ℓ),
        (scaleBlocks m ℓ d (1 / 6) a : ℝ) *
          ((if isSmallScale ℓ a then ℓ else scaleSamples m ℓ d (1 / 6) a : ℕ) : ℝ) ≤
        (numScales ℓ : ℝ) * (250000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2) :=
      (sum_le_sum fun a _ ↦ hterm_ub a).trans_eq (by rw [sum_const, card_fin, nsmul_eq_mul])
    refine hsum_le.trans ((mul_le_mul_of_nonneg_right hL'_7 (by positivity)).trans ?_)
    rw [show (7 * Real.log (2 / g)) *
      (250000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 2) =
      1750000 * ((1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 3) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Papers.arxiv_2609_32007
