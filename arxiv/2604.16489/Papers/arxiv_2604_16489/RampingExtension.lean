module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng
   Hao, "Generalizing Unit Commitment Problem Solving via SAT-based Decoupling",
   arXiv:2604.16489, https://arxiv.org/abs/2604.16489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2604_16489.ComparisonCNF
public import Papers.arxiv_2604_16489.DecoupledUC
public import Papers.arxiv_2604_16489.OptSearch
public import Papers.arxiv_2604_16489.Reduction
public import Papers.arxiv_2604_16489.UCModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2604_16489.FixedPoint

/-!
# Ramping Unit Commitment Pure CNF Extension and End-to-End Witness

This module formalizes the decoupled ramping-constrained Unit Commitment Problem variant of Zhao,
Huang, Fu, and Hao (`arXiv:2604.16489`, Section 2.2, `eq:UCR-1`–`eq:UCR-4`, `main.tex:227-248`,
and Section 4, `main.tex:384-395, 527`):

1. Appending `rampingExtensionCNF` over fresh auxiliary variables `RampingExtVar` to
   `classicalUCCNF` yields a sound and complete `SATOptReduction` (`rampingUCReduction`) via
   `variantExtensionReduction`, leaving both the base classical encoder and Algorithm 1
   (`linearSearchOpt`) completely unchanged.
2. Composing `rampingUCReduction` with `decoupled_solve_optimality` proves global optimality for
   Ramping UC under the exact same solver (`rampingUC_solved_by_algorithm1`).
3. A concrete 2-unit, 2-period half-integer (`m = 1`) witness (`decoupled_uc_nonvacuous_witness`)
   verifies joint non-vacuity of `FixedPointUCInstance`, `FixedPointRampingParams`,
   `classicalUC_solved_by_algorithm1`, and `rampingUC_solved_by_algorithm1`.

## Main definitions

- `Papers.arxiv_2604_16489.FixedPointRampingParams`: fixed-point discretization of ramping rates
  paired with a `FixedPointUCInstance`.
- `Papers.arxiv_2604_16489.RampingExtVar`, `rampingExtensionCNF`: pure CNF extension encoding
  `eq:UCR-1`–`eq:UCR-4` on top of `classicalUCCNF`.
- `Papers.arxiv_2604_16489.rampingUCReduction`: concrete `SATOptReduction` for Ramping UC
  assembled via `variantExtensionReduction`.

## Main results

- `Papers.arxiv_2604_16489.rampingExtension_sound`, `rampingExtension_complete`: exact soundness
  and completeness of `rampingExtensionCNF` over `classicalUCCNF`.
- `Papers.arxiv_2604_16489.rampingUC_solved_by_algorithm1`: end-to-end global optimality of the
  exact same Algorithm 1 (`linearSearchOpt`) on the ramping-extended CNF.
- `Papers.arxiv_2604_16489.decoupled_uc_nonvacuous_witness`: non-degenerate 2-unit, 2-period
  fractional fixed-point UC witness verifying joint satisfiability of the full decoupled pipeline.
-/

public section

namespace Papers.arxiv_2604_16489

open Cslib.Logic.PL

/-! ### Ramping Variant Pure CNF Extension (`eq:UCR-1`–`eq:UCR-4`, `main.tex:227-248`) -/

/-- Fixed-point ramping parameters paired with a `FixedPointUCInstance`. -/
structure FixedPointRampingParams {N T n m nObj : ℕ} (f : FixedPointUCInstance N T n m nObj) where
  /-- Underlying real-valued ramping parameters. -/
  ramp : RampingParams N
  /-- Integer-scaled upward ramping rates `R_i^{up} * 2^m`. -/
  rUpCode : Fin N → ℕ
  /-- Integer-scaled downward ramping rates `R_i^{down} * 2^m`. -/
  rDownCode : Fin N → ℕ
  /-- Exact match of `rUpCode` with `ramp`. -/
  rUp_eq : ∀ i, ramp.rUp i = (rUpCode i : ℝ) / (2 : ℝ) ^ m
  /-- Exact match of `rDownCode` with `ramp`. -/
  rDown_eq : ∀ i, ramp.rDown i = (rDownCode i : ℝ) / (2 : ℝ) ^ m
  /-- No-overflow bound for upward ramping RHS `P_i^{max} + R_i^{up}`. -/
  rUp_bound : ∀ i, f.pMaxCode i + rUpCode i < 2 ^ (n + m)
  /-- No-overflow bound for downward ramping RHS `P_i^{max} + R_i^{down}`. -/
  rDown_bound : ∀ i, f.pMaxCode i + rDownCode i < 2 ^ (n + m)

/-- Auxiliary variables introduced solely by the ramping-constraint extension (`eq:UCR-1`–`4`). -/
inductive RampingExtVar (N T n m : ℕ) where
  /-- Binary startup indicator `y_{i,t}`. -/
  | startup (i : Fin N) (t : Fin T)
  /-- Binary shutdown indicator `z_{i,t}`. -/
  | shutdown (i : Fin N) (t : Fin T)
  /-- Conditional upward ramp term `S_{i,k} R_i^{up}`. -/
  | upRateTerm (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Conditional startup power term `y_{i,k+1} P_i^{min}`. -/
  | upStartTerm (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Intermediate sum `P_{i,k} + S_{i,k} R_i^{up}`. -/
  | upMid (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Carry bits for `P_{i,k} + S_{i,k} R_i^{up}`. -/
  | upMidCarry (i : Fin N) (t : Fin T) (b : Fin (n + m + 1))
  /-- RHS sum `P_{i,k} + S_{i,k} R_i^{up} + y_{i,k+1} P_i^{min}`. -/
  | upRhs (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Carry bits for `upMid + upStartTerm`. -/
  | upRhsCarry (i : Fin N) (t : Fin T) (b : Fin (n + m + 1))
  /-- Comparison auxiliaries for `P_{i,k+1} ≤ upRhs`. -/
  | upComp (i : Fin N) (t : Fin T) (cv : CompVar (n + m))
  /-- Conditional downward ramp term `S_{i,k+1} R_i^{down}`. -/
  | dnRateTerm (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Conditional shutdown power term `z_{i,k+1} P_i^{min}`. -/
  | dnStopTerm (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Intermediate sum `P_{i,k+1} + S_{i,k+1} R_i^{down}`. -/
  | dnMid (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Carry bits for `P_{i,k+1} + S_{i,k+1} R_i^{down}`. -/
  | dnMidCarry (i : Fin N) (t : Fin T) (b : Fin (n + m + 1))
  /-- RHS sum `P_{i,k+1} + S_{i,k+1} R_i^{down} + z_{i,k+1} P_i^{min}`. -/
  | dnRhs (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Carry bits for `dnMid + dnStopTerm`. -/
  | dnRhsCarry (i : Fin N) (t : Fin T) (b : Fin (n + m + 1))
  /-- Comparison auxiliaries for `P_{i,k} ≤ dnRhs`. -/
  | dnComp (i : Fin N) (t : Fin T) (cv : CompVar (n + m))
  deriving DecidableEq

/-- Pure CNF extension encoding ramping constraints `eq:UCR-1`–`eq:UCR-4` (`main.tex:233-236`)
on top of `classicalUCCNF`, touching base variables only via `Sum.inl`. -/
def rampingExtensionCNF {N T n m nObj : ℕ} {f : FixedPointUCInstance N T n m nObj}
    (fr : FixedPointRampingParams f) :
    CNF (UCFullVar N T n m nObj ⊕ RampingExtVar N T n m) :=
  let L := n + m
  rampingIndicatorsCNF (fun i t => Sum.inl (.status i t))
    (fun i t => Sum.inr (.startup i t)) (fun i t => Sum.inr (.shutdown i t)) ++
  (List.finRange N).flatMap fun i =>
    (List.finRange T).flatMap fun t =>
      if ht : t.val + 1 < T then
        let tNext : Fin T := ⟨t.val + 1, ht⟩
        -- eq:UCR-3: P_{i,k+1} ≤ P_{i,k} + S_{i,k} R_i^{up} + y_{i,k+1} P_i^{min}
        muxConstZeroCNF (Sum.inl (.status i t)) (bitsOfNat L (fr.rUpCode i))
          (fun b => Sum.inr (.upRateTerm i t b)) ++
        muxConstZeroCNF (Sum.inr (.startup i tNext)) (bitsOfNat L (f.pMinCode i))
          (fun b => Sum.inr (.upStartTerm i t b)) ++
        addExactCNF (fun b => Sum.inl (.power i t b)) (fun b => Sum.inr (.upRateTerm i t b))
          (fun b => Sum.inr (.upMid i t b)) (fun b => Sum.inr (.upMidCarry i t b)) ++
        addExactCNF (fun b => Sum.inr (.upMid i t b)) (fun b => Sum.inr (.upStartTerm i t b))
          (fun b => Sum.inr (.upRhs i t b)) (fun b => Sum.inr (.upRhsCarry i t b)) ++
        compareLeCNFOn (fun b => Sum.inl (.power i tNext b)) (fun b => Sum.inr (.upRhs i t b))
          (fun b => Sum.inr (.upComp i t (.t b))) (fun b => Sum.inr (.upComp i t (.e b))) ++
        -- eq:UCR-4: P_{i,k} ≤ P_{i,k+1} + S_{i,k+1} R_i^{down} + z_{i,k+1} P_i^{min}
        muxConstZeroCNF (Sum.inl (.status i tNext)) (bitsOfNat L (fr.rDownCode i))
          (fun b => Sum.inr (.dnRateTerm i t b)) ++
        muxConstZeroCNF (Sum.inr (.shutdown i tNext)) (bitsOfNat L (f.pMinCode i))
          (fun b => Sum.inr (.dnStopTerm i t b)) ++
        addExactCNF (fun b => Sum.inl (.power i tNext b)) (fun b => Sum.inr (.dnRateTerm i t b))
          (fun b => Sum.inr (.dnMid i t b)) (fun b => Sum.inr (.dnMidCarry i t b)) ++
        addExactCNF (fun b => Sum.inr (.dnMid i t b)) (fun b => Sum.inr (.dnStopTerm i t b))
          (fun b => Sum.inr (.dnRhs i t b)) (fun b => Sum.inr (.dnRhsCarry i t b)) ++
        compareLeCNFOn (fun b => Sum.inl (.power i t b)) (fun b => Sum.inr (.dnRhs i t b))
          (fun b => Sum.inr (.dnComp i t (.t b))) (fun b => Sum.inr (.dnComp i t (.e b)))
      else []

private theorem rUpCode_lt {N T n m nObj : ℕ} {f : FixedPointUCInstance N T n m nObj}
    (fr : FixedPointRampingParams f) (i : Fin N) : fr.rUpCode i < 2 ^ (n + m) := by
  have := fr.rUp_bound i; omega

private theorem rDownCode_lt {N T n m nObj : ℕ} {f : FixedPointUCInstance N T n m nObj}
    (fr : FixedPointRampingParams f) (i : Fin N) : fr.rDownCode i < 2 ^ (n + m) := by
  have := fr.rDown_bound i; omega

/-- Soundness of `rampingExtensionCNF`: any assignment satisfying both `classicalUCCNF f` and
`rampingExtensionCNF fr` decodes to a ramping-feasible schedule. -/
theorem rampingExtension_sound {N T n m nObj : ℕ} {f : FixedPointUCInstance N T n m nObj}
    (fr : FixedPointRampingParams f)
    (τ : UCFullVar N T n m nObj ⊕ RampingExtVar N T n m → Bool)
    (hbase : (classicalUCCNF f).eval (τ ∘ Sum.inl) = true)
    (hext : (rampingExtensionCNF fr).eval τ = true) :
    ∃ ind, RampingUCFeasible f.inst fr.ramp
      (decodeFixedPointUC (τ ∘ Sum.inl)).toUCSchedule ind := by
  have hclass := (classicalUCCNF_sound f (τ ∘ Sum.inl) hbase).1
  unfold rampingExtensionCNF at hext
  rw [CNF.eval_append, Bool.and_eq_true] at hext
  let s := decodeFixedPointUC (τ ∘ Sum.inl)
  let ind : RampingIndicators N T :=
    ⟨fun i t => τ (Sum.inr (.startup i t)), fun i t => τ (Sum.inr (.shutdown i t))⟩
  have hind := (eval_rampingIndicatorsCNF_iff τ (fun i t => Sum.inl (.status i t))
    (fun i t => Sum.inr (.startup i t)) (fun i t => Sum.inr (.shutdown i t))
    s.toUCSchedule.power).mp hext.1
  refine ⟨ind, hclass, hind.1, hind.2, ?_, ?_⟩
  · intro i k hk
    have htr := (CNF.eval_flatMap_eq_true_iff _ _ _).mp
      ((CNF.eval_flatMap_eq_true_iff _ _ _).mp hext.2 i (List.mem_finRange _))
      ⟨k, Nat.lt_of_succ_lt hk⟩ (List.mem_finRange _)
    simp only [hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true] at htr
    rcases htr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hupR, hupS⟩, hupM⟩, hupRhs⟩, hupLe⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have h1 : fixedPointNat (fun b => τ (Sum.inr (.upRateTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
        if s.status i ⟨k, Nat.lt_of_succ_lt hk⟩ then fr.rUpCode i else 0 := by
      have hm := (eval_muxConstZeroCNF_iff τ _ _ _).mp hupR
      cases hs : s.status i ⟨k, Nat.lt_of_succ_lt hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change τ (Sum.inl (.status i ⟨k, Nat.lt_of_succ_lt hk⟩)) = false at hs
        rw [fixedPointNat_eq_zero_iff]; intro b; simpa [hs] using hm b
      · simp only [↓reduceIte]
        change τ (Sum.inl (.status i ⟨k, Nat.lt_of_succ_lt hk⟩)) = true at hs
        have hf : (fun b => τ (Sum.inr (.upRateTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
            bitsOfNat (n + m) (fr.rUpCode i) :=
          funext fun b => by simpa [hs] using hm b
        rw [hf, fixedPointNat_bitsOfNat (rUpCode_lt fr i)]
    have h2 : fixedPointNat (fun b => τ (Sum.inr (.upStartTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
        if ind.startup i ⟨k + 1, hk⟩ then f.pMinCode i else 0 := by
      have hm := (eval_muxConstZeroCNF_iff τ _ _ _).mp hupS
      cases hs : ind.startup i ⟨k + 1, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change τ (Sum.inr (.startup i ⟨k + 1, hk⟩)) = false at hs
        rw [fixedPointNat_eq_zero_iff]; intro b; simpa [hs] using hm b
      · simp only [↓reduceIte]
        change τ (Sum.inr (.startup i ⟨k + 1, hk⟩)) = true at hs
        have hf : (fun b => τ (Sum.inr (.upStartTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
            bitsOfNat (n + m) (f.pMinCode i) :=
          funext fun b => by simpa [hs] using hm b
        rw [hf, fixedPointNat_bitsOfNat (f.pMin_lt i)]
    have hmEq := fixedPointNat_of_eval_addExactCNF hupM
    have hrEq := fixedPointNat_of_eval_addExactCNF hupRhs
    have hleNat := ((eval_compareLeCNFOn_iff _ _ _ _ τ).mp hupLe).2
    rw [← hrEq, ← hmEq, h1, h2] at hleNat
    have hleR :
        (fixedPointNat (s.powerBits i ⟨k + 1, hk⟩) : ℝ) / (2 : ℝ) ^ m ≤
        ((fixedPointNat (s.powerBits i ⟨k, Nat.lt_of_succ_lt hk⟩) +
          (if s.status i ⟨k, Nat.lt_of_succ_lt hk⟩ then fr.rUpCode i else 0) +
          (if ind.startup i ⟨k + 1, hk⟩ then f.pMinCode i else 0) : ℕ) : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hleNat) (by positivity)
    simp only [FixedPointUCSchedule.toUCSchedule_status, FixedPointUCSchedule.toUCSchedule_power,
      fixedPointVal_eq_div, fr.rUp_eq i, f.pMin_eq i]
    push_cast at hleR
    rw [add_div, add_div] at hleR
    have hupTerm :
        ((if s.status i ⟨k, Nat.lt_of_succ_lt hk⟩ = true then (fr.rUpCode i : ℝ) else 0) /
          (2 : ℝ) ^ m) =
        boolVal (s.status i ⟨k, Nat.lt_of_succ_lt hk⟩) * ((fr.rUpCode i : ℝ) / (2 : ℝ) ^ m) := by
      cases s.status i ⟨k, Nat.lt_of_succ_lt hk⟩ <;> simp
    have hstTerm :
        ((if ind.startup i ⟨k + 1, hk⟩ = true then (f.pMinCode i : ℝ) else 0) / (2 : ℝ) ^ m) =
        boolVal (ind.startup i ⟨k + 1, hk⟩) * ((f.pMinCode i : ℝ) / (2 : ℝ) ^ m) := by
      cases ind.startup i ⟨k + 1, hk⟩ <;> simp
    rw [hupTerm, hstTerm] at hleR
    linarith
  · intro i k hk
    have htr := (CNF.eval_flatMap_eq_true_iff _ _ _).mp
      ((CNF.eval_flatMap_eq_true_iff _ _ _).mp hext.2 i (List.mem_finRange _))
      ⟨k, Nat.lt_of_succ_lt hk⟩ (List.mem_finRange _)
    simp only [hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true] at htr
    rcases htr with ⟨⟨⟨⟨⟨_, hdnR⟩, hdnS⟩, hdnM⟩, hdnRhs⟩, hdnLe⟩
    have h1 : fixedPointNat (fun b => τ (Sum.inr (.dnRateTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
        if s.status i ⟨k + 1, hk⟩ then fr.rDownCode i else 0 := by
      have hm := (eval_muxConstZeroCNF_iff τ _ _ _).mp hdnR
      cases hs : s.status i ⟨k + 1, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change τ (Sum.inl (.status i ⟨k + 1, hk⟩)) = false at hs
        rw [fixedPointNat_eq_zero_iff]; intro b; simpa [hs] using hm b
      · simp only [↓reduceIte]
        change τ (Sum.inl (.status i ⟨k + 1, hk⟩)) = true at hs
        have hf : (fun b => τ (Sum.inr (.dnRateTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
            bitsOfNat (n + m) (fr.rDownCode i) :=
          funext fun b => by simpa [hs] using hm b
        rw [hf, fixedPointNat_bitsOfNat (rDownCode_lt fr i)]
    have h2 : fixedPointNat (fun b => τ (Sum.inr (.dnStopTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
        if ind.shutdown i ⟨k + 1, hk⟩ then f.pMinCode i else 0 := by
      have hm := (eval_muxConstZeroCNF_iff τ _ _ _).mp hdnS
      cases hs : ind.shutdown i ⟨k + 1, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change τ (Sum.inr (.shutdown i ⟨k + 1, hk⟩)) = false at hs
        rw [fixedPointNat_eq_zero_iff]; intro b; simpa [hs] using hm b
      · simp only [↓reduceIte]
        change τ (Sum.inr (.shutdown i ⟨k + 1, hk⟩)) = true at hs
        have hf : (fun b => τ (Sum.inr (.dnStopTerm i ⟨k, Nat.lt_of_succ_lt hk⟩ b))) =
            bitsOfNat (n + m) (f.pMinCode i) :=
          funext fun b => by simpa [hs] using hm b
        rw [hf, fixedPointNat_bitsOfNat (f.pMin_lt i)]
    have hmEq := fixedPointNat_of_eval_addExactCNF hdnM
    have hrEq := fixedPointNat_of_eval_addExactCNF hdnRhs
    have hleNat := ((eval_compareLeCNFOn_iff _ _ _ _ τ).mp hdnLe).2
    rw [← hrEq, ← hmEq, h1, h2] at hleNat
    have hleR :
        (fixedPointNat (s.powerBits i ⟨k, Nat.lt_of_succ_lt hk⟩) : ℝ) / (2 : ℝ) ^ m ≤
        ((fixedPointNat (s.powerBits i ⟨k + 1, hk⟩) +
          (if s.status i ⟨k + 1, hk⟩ then fr.rDownCode i else 0) +
          (if ind.shutdown i ⟨k + 1, hk⟩ then f.pMinCode i else 0) : ℕ) : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hleNat) (by positivity)
    simp only [FixedPointUCSchedule.toUCSchedule_status, FixedPointUCSchedule.toUCSchedule_power,
      fixedPointVal_eq_div, fr.rDown_eq i, f.pMin_eq i]
    push_cast at hleR
    rw [add_div, add_div] at hleR
    have hdnTerm :
        ((if s.status i ⟨k + 1, hk⟩ = true then (fr.rDownCode i : ℝ) else 0) / (2 : ℝ) ^ m) =
        boolVal (s.status i ⟨k + 1, hk⟩) * ((fr.rDownCode i : ℝ) / (2 : ℝ) ^ m) := by
      cases s.status i ⟨k + 1, hk⟩ <;> simp
    have hstTerm :
        ((if ind.shutdown i ⟨k + 1, hk⟩ = true then (f.pMinCode i : ℝ) else 0) / (2 : ℝ) ^ m) =
        boolVal (ind.shutdown i ⟨k + 1, hk⟩) * ((f.pMinCode i : ℝ) / (2 : ℝ) ^ m) := by
      cases ind.shutdown i ⟨k + 1, hk⟩ <;> simp
    rw [hdnTerm, hstTerm] at hleR
    linarith

/-- Completeness of `rampingExtensionCNF`: any classical model whose decoded schedule is
ramping-feasible extends to a model of `rampingExtensionCNF fr` agreeing on all base variables. -/
theorem rampingExtension_complete {N T n m nObj : ℕ} {f : FixedPointUCInstance N T n m nObj}
    (fr : FixedPointRampingParams f) (σ : UCFullVar N T n m nObj → Bool)
    (_hbase : (classicalUCCNF f).eval σ = true)
    (hr : ∃ ind, RampingUCFeasible f.inst fr.ramp (decodeFixedPointUC σ).toUCSchedule ind) :
    ∃ τ : UCFullVar N T n m nObj ⊕ RampingExtVar N T n m → Bool,
      (∀ v, τ (Sum.inl v) = σ v) ∧ (rampingExtensionCNF fr).eval τ = true := by
  rcases hr with ⟨ind, hramp⟩
  let L := n + m
  let s := decodeFixedPointUC σ
  have hindUniq := (ramping_indicators_unique_iff s.toUCSchedule ind).mp
    ⟨hramp.indicatorEq, hramp.indicatorExcl⟩
  have hpLeMax : ∀ i t, fixedPointNat (s.powerBits i t) ≤ f.pMaxCode i := by
    intro i t
    have hhi := (hramp.classical.capacity i t).2
    simp only [FixedPointUCSchedule.toUCSchedule_status, FixedPointUCSchedule.toUCSchedule_power,
      fixedPointVal_eq_div, f.pMax_eq i] at hhi
    cases hs : s.status i t
    · change (decodeFixedPointUC σ).status i t = false at hs
      simp only [hs, boolVal_false, mul_zero] at hhi
      have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_iff₀ hm, zero_mul] at hhi
      have : fixedPointNat (s.powerBits i t) = 0 := by
        exact_mod_cast le_antisymm hhi (Nat.cast_nonneg _)
      omega
    · change (decodeFixedPointUC σ).status i t = true at hs
      simp only [hs, boolVal_true, mul_one] at hhi
      have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_div_iff_of_pos_right hm] at hhi
      exact_mod_cast hhi
  have hpZeroOff : ∀ i t, s.status i t = false → fixedPointNat (s.powerBits i t) = 0 := by
    intro i t hoff
    have h0 := power_eq_zero_of_status_false hramp.classical.capacity hoff
    exact (fixedPointNat_eq_zero_iff _).mpr ((fixedPointVal_eq_zero_iff n m _).mp h0)
  let yInd : Fin N → Fin T → Bool := (canonicalRampingIndicators s.toUCSchedule).startup
  let zInd : Fin N → Fin T → Bool := (canonicalRampingIndicators s.toUCSchedule).shutdown
  let upRateBits : Fin N → Fin T → Fin L → Bool :=
    fun i t b => s.status i t && bitsOfNat L (fr.rUpCode i) b
  let upStartBits : Fin N → Fin T → Fin L → Bool :=
    fun i t b =>
      (if ht : t.val + 1 < T then yInd i ⟨t.val + 1, ht⟩ else false) &&
        bitsOfNat L (f.pMinCode i) b
  let upMidBits : Fin N → Fin T → Fin L → Bool := fun i t =>
    bitsOfNat L (fixedPointNat (s.powerBits i t) + fixedPointNat (upRateBits i t))
  let upRhsBits : Fin N → Fin T → Fin L → Bool := fun i t =>
    bitsOfNat L (fixedPointNat (s.powerBits i t) + fixedPointNat (upRateBits i t) +
      fixedPointNat (upStartBits i t))
  let dnRateBits : Fin N → Fin T → Fin L → Bool := fun i t b =>
    (if ht : t.val + 1 < T then s.status i ⟨t.val + 1, ht⟩ else false) &&
      bitsOfNat L (fr.rDownCode i) b
  let dnStopBits : Fin N → Fin T → Fin L → Bool := fun i t b =>
    (if ht : t.val + 1 < T then zInd i ⟨t.val + 1, ht⟩ else false) &&
      bitsOfNat L (f.pMinCode i) b
  let dnMidBits : Fin N → Fin T → Fin L → Bool := fun i t =>
    if ht : t.val + 1 < T then
      bitsOfNat L (fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) +
        fixedPointNat (dnRateBits i t))
    else bitsOfNat L 0
  let dnRhsBits : Fin N → Fin T → Fin L → Bool := fun i t =>
    if ht : t.val + 1 < T then
      bitsOfNat L (fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) +
        fixedPointNat (dnRateBits i t) + fixedPointNat (dnStopBits i t))
    else bitsOfNat L 0
  let τ : UCFullVar N T n m nObj ⊕ RampingExtVar N T n m → Bool := fun
    | Sum.inl v => σ v
    | Sum.inr (.startup i t) => yInd i t
    | Sum.inr (.shutdown i t) => zInd i t
    | Sum.inr (.upRateTerm i t b) => upRateBits i t b
    | Sum.inr (.upStartTerm i t b) => upStartBits i t b
    | Sum.inr (.upMid i t b) => upMidBits i t b
    | Sum.inr (.upMidCarry i t b) =>
        rippleAdderCarries (s.powerBits i t) (upRateBits i t) false b
    | Sum.inr (.upRhs i t b) => upRhsBits i t b
    | Sum.inr (.upRhsCarry i t b) =>
        rippleAdderCarries (upMidBits i t) (upStartBits i t) false b
    | Sum.inr (.upComp i t (.x b)) =>
        if ht : t.val + 1 < T then s.powerBits i ⟨t.val + 1, ht⟩ b else false
    | Sum.inr (.upComp i t (.y b)) => upRhsBits i t b
    | Sum.inr (.upComp i t (.t b)) =>
        canonT (if ht : t.val + 1 < T then s.powerBits i ⟨t.val + 1, ht⟩ else fun _ => false)
          (upRhsBits i t) b
    | Sum.inr (.upComp i t (.e b)) =>
        canonE (if ht : t.val + 1 < T then s.powerBits i ⟨t.val + 1, ht⟩ else fun _ => false)
          (upRhsBits i t) b
    | Sum.inr (.dnRateTerm i t b) => dnRateBits i t b
    | Sum.inr (.dnStopTerm i t b) => dnStopBits i t b
    | Sum.inr (.dnMid i t b) => dnMidBits i t b
    | Sum.inr (.dnMidCarry i t b) =>
        if ht : t.val + 1 < T then
          rippleAdderCarries (s.powerBits i ⟨t.val + 1, ht⟩) (dnRateBits i t) false b
        else false
    | Sum.inr (.dnRhs i t b) => dnRhsBits i t b
    | Sum.inr (.dnRhsCarry i t b) =>
        rippleAdderCarries (dnMidBits i t) (dnStopBits i t) false b
    | Sum.inr (.dnComp i t (.x b)) => s.powerBits i t b
    | Sum.inr (.dnComp i t (.y b)) => dnRhsBits i t b
    | Sum.inr (.dnComp i t (.t b)) => canonT (s.powerBits i t) (dnRhsBits i t) b
    | Sum.inr (.dnComp i t (.e b)) => canonE (s.powerBits i t) (dnRhsBits i t) b
  refine ⟨τ, fun _ => rfl, ?_⟩
  unfold rampingExtensionCNF
  rw [CNF.eval_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · exact (eval_rampingIndicatorsCNF_iff τ _ _ _ s.toUCSchedule.power).mpr
      ((ramping_indicators_unique_iff _ _).mpr fun i k hk =>
        ⟨canonicalRampingIndicators_startup_succ _ i k hk,
          canonicalRampingIndicators_shutdown_succ _ i k hk⟩)
  · rw [CNF.eval_flatMap_eq_true_iff]
    intro i _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    by_cases ht : t.val + 1 < T
    · simp only [ht, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true]
      have hupR : fixedPointNat (upRateBits i t) =
          if s.status i t then fr.rUpCode i else 0 := by
        cases hs : s.status i t
        · simp [upRateBits, hs]
        · have hf : upRateBits i t = bitsOfNat L (fr.rUpCode i) :=
            funext fun b => by simp [upRateBits, hs]
          rw [hf, fixedPointNat_bitsOfNat (rUpCode_lt fr i)]; simp
      have hupS : fixedPointNat (upStartBits i t) =
          if yInd i ⟨t.val + 1, ht⟩ then f.pMinCode i else 0 := by
        cases hy : yInd i ⟨t.val + 1, ht⟩
        · simp [upStartBits, ht, hy]
        · have hf : upStartBits i t = bitsOfNat L (f.pMinCode i) :=
            funext fun b => by simp [upStartBits, ht, hy]
          rw [hf, fixedPointNat_bitsOfNat (f.pMin_lt i)]; simp
      have hupMidLt :
          fixedPointNat (s.powerBits i t) + fixedPointNat (upRateBits i t) < 2 ^ L := by
        rw [hupR]
        cases hs : s.status i t
        · rw [hpZeroOff i t hs]; simp
        · simp only [↓reduceIte]
          exact lt_of_le_of_lt (Nat.add_le_add_right (hpLeMax i t) _) (fr.rUp_bound i)
      have hupRhsLt :
          fixedPointNat (s.powerBits i t) + fixedPointNat (upRateBits i t) +
            fixedPointNat (upStartBits i t) < 2 ^ L := by
        rw [hupR, hupS]
        cases hs : s.status i t
        · rw [hpZeroOff i t hs]
          cases hy : yInd i ⟨t.val + 1, ht⟩
          · simp
          · simpa [L] using f.pMin_lt i
        · have hyf : yInd i ⟨t.val + 1, ht⟩ = false := by
            simp [yInd, hs]
          simp only [hyf, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact lt_of_le_of_lt (Nat.add_le_add_right (hpLeMax i t) _) (fr.rUp_bound i)
      have hdnR : fixedPointNat (dnRateBits i t) =
          if s.status i ⟨t.val + 1, ht⟩ then fr.rDownCode i else 0 := by
        cases hs : s.status i ⟨t.val + 1, ht⟩
        · simp [dnRateBits, ht, hs]
        · have hf : dnRateBits i t = bitsOfNat L (fr.rDownCode i) :=
            funext fun b => by simp [dnRateBits, ht, hs]
          rw [hf, fixedPointNat_bitsOfNat (rDownCode_lt fr i)]; simp
      have hdnS : fixedPointNat (dnStopBits i t) =
          if zInd i ⟨t.val + 1, ht⟩ then f.pMinCode i else 0 := by
        cases hz : zInd i ⟨t.val + 1, ht⟩
        · simp [dnStopBits, ht, hz]
        · have hf : dnStopBits i t = bitsOfNat L (f.pMinCode i) :=
            funext fun b => by simp [dnStopBits, ht, hz]
          rw [hf, fixedPointNat_bitsOfNat (f.pMin_lt i)]; simp
      have hdnMidLt :
          fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) + fixedPointNat (dnRateBits i t) <
            2 ^ L := by
        rw [hdnR]
        cases hs : s.status i ⟨t.val + 1, ht⟩
        · rw [hpZeroOff i ⟨t.val + 1, ht⟩ hs]; simp
        · simp only [↓reduceIte]
          exact lt_of_le_of_lt (Nat.add_le_add_right (hpLeMax i ⟨t.val + 1, ht⟩) _)
            (fr.rDown_bound i)
      have hdnRhsLt :
          fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) + fixedPointNat (dnRateBits i t) +
            fixedPointNat (dnStopBits i t) < 2 ^ L := by
        rw [hdnR, hdnS]
        cases hs : s.status i ⟨t.val + 1, ht⟩
        · rw [hpZeroOff i ⟨t.val + 1, ht⟩ hs]
          cases hz : zInd i ⟨t.val + 1, ht⟩
          · simp
          · simpa [L] using f.pMin_lt i
        · have hzf : zInd i ⟨t.val + 1, ht⟩ = false := by
            simp [zInd, hs]
          simp only [hzf, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact lt_of_le_of_lt (Nat.add_le_add_right (hpLeMax i ⟨t.val + 1, ht⟩) _)
            (fr.rDown_bound i)
      have hupIneq :
          fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) ≤
            fixedPointNat (s.powerBits i t) + fixedPointNat (upRateBits i t) +
              fixedPointNat (upStartBits i t) := by
        have hu := hramp.rampUp i t.val ht
        have hyEq : ind.startup i ⟨t.val + 1, ht⟩ = yInd i ⟨t.val + 1, ht⟩ :=
          (hindUniq i t.val ht).1.trans (canonicalRampingIndicators_startup_succ _ i t.val ht).symm
        rw [hyEq] at hu
        simp only [FixedPointUCSchedule.toUCSchedule_status,
          FixedPointUCSchedule.toUCSchedule_power, fixedPointVal_eq_div, fr.rUp_eq i,
          f.pMin_eq i] at hu
        change (fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) : ℝ) / (2 : ℝ) ^ m -
            (fixedPointNat (s.powerBits i t) : ℝ) / (2 : ℝ) ^ m ≤
          boolVal (s.status i t) * ((fr.rUpCode i : ℝ) / (2 : ℝ) ^ m) +
            boolVal (yInd i ⟨t.val + 1, ht⟩) * ((f.pMinCode i : ℝ) / (2 : ℝ) ^ m) at hu
        rw [hupR, hupS]
        have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hupTerm :
            boolVal (s.status i t) * ((fr.rUpCode i : ℝ) / (2 : ℝ) ^ m) =
            ((if s.status i t then fr.rUpCode i else 0 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          cases s.status i t <;> simp
        have hstTerm :
            boolVal (yInd i ⟨t.val + 1, ht⟩) * ((f.pMinCode i : ℝ) / (2 : ℝ) ^ m) =
            ((if yInd i ⟨t.val + 1, ht⟩ then f.pMinCode i else 0 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          cases yInd i ⟨t.val + 1, ht⟩ <;> simp
        rw [hupTerm, hstTerm] at hu
        have hleR :
            (fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) : ℝ) / (2 : ℝ) ^ m ≤
            ((fixedPointNat (s.powerBits i t) +
              (if s.status i t then fr.rUpCode i else 0) +
              (if yInd i ⟨t.val + 1, ht⟩ then f.pMinCode i else 0) : ℕ) : ℝ) /
              (2 : ℝ) ^ m := by
          rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
          linarith
        rw [div_le_div_iff_of_pos_right hm] at hleR
        exact_mod_cast hleR
      have hdnIneq :
          fixedPointNat (s.powerBits i t) ≤
            fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) + fixedPointNat (dnRateBits i t) +
              fixedPointNat (dnStopBits i t) := by
        have hd := hramp.rampDown i t.val ht
        have hzEq : ind.shutdown i ⟨t.val + 1, ht⟩ = zInd i ⟨t.val + 1, ht⟩ :=
          (hindUniq i t.val ht).2.trans (canonicalRampingIndicators_shutdown_succ _ i t.val ht).symm
        rw [hzEq] at hd
        simp only [FixedPointUCSchedule.toUCSchedule_status,
          FixedPointUCSchedule.toUCSchedule_power, fixedPointVal_eq_div, fr.rDown_eq i,
          f.pMin_eq i] at hd
        change (fixedPointNat (s.powerBits i t) : ℝ) / (2 : ℝ) ^ m -
            (fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) : ℝ) / (2 : ℝ) ^ m ≤
          boolVal (s.status i ⟨t.val + 1, ht⟩) * ((fr.rDownCode i : ℝ) / (2 : ℝ) ^ m) +
            boolVal (zInd i ⟨t.val + 1, ht⟩) * ((f.pMinCode i : ℝ) / (2 : ℝ) ^ m) at hd
        rw [hdnR, hdnS]
        have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hdnTerm :
            boolVal (s.status i ⟨t.val + 1, ht⟩) * ((fr.rDownCode i : ℝ) / (2 : ℝ) ^ m) =
            ((if s.status i ⟨t.val + 1, ht⟩ then fr.rDownCode i else 0 : ℕ) : ℝ) /
              (2 : ℝ) ^ m := by
          cases s.status i ⟨t.val + 1, ht⟩ <;> simp
        have hstTerm :
            boolVal (zInd i ⟨t.val + 1, ht⟩) * ((f.pMinCode i : ℝ) / (2 : ℝ) ^ m) =
            ((if zInd i ⟨t.val + 1, ht⟩ then f.pMinCode i else 0 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          cases zInd i ⟨t.val + 1, ht⟩ <;> simp
        rw [hdnTerm, hstTerm] at hd
        have hleR :
            (fixedPointNat (s.powerBits i t) : ℝ) / (2 : ℝ) ^ m ≤
            ((fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) +
              (if s.status i ⟨t.val + 1, ht⟩ then fr.rDownCode i else 0) +
              (if zInd i ⟨t.val + 1, ht⟩ then f.pMinCode i else 0) : ℕ) : ℝ) /
              (2 : ℝ) ^ m := by
          rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
          linarith
        rw [div_le_div_iff_of_pos_right hm] at hleR
        exact_mod_cast hleR
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact (eval_muxConstZeroCNF_iff τ _ _ _).mpr (fun _ => rfl)
      · exact (eval_muxConstZeroCNF_iff τ _ _ _).mpr fun b => by simp [τ, upStartBits, ht, L]
      · refine eval_addExactCNF_canon ?_ (fun _ => rfl)
        change fixedPointNat (s.powerBits i t) + fixedPointNat (upRateBits i t) =
          fixedPointNat (upMidBits i t)
        exact (fixedPointNat_bitsOfNat hupMidLt).symm
      · refine eval_addExactCNF_canon ?_ (fun _ => rfl)
        change fixedPointNat (upMidBits i t) + fixedPointNat (upStartBits i t) =
          fixedPointNat (upRhsBits i t)
        rw [fixedPointNat_bitsOfNat hupMidLt, fixedPointNat_bitsOfNat hupRhsLt]
      · rw [eval_compareLeCNFOn_iff]
        have hpf : (decodeFixedPointUC σ).powerBits i ⟨t.val + 1, ht⟩ =
            fun j => σ (.power i ⟨t.val + 1, ht⟩ j) :=
          funext fun j => decodeFixedPointUC_powerBits σ i ⟨t.val + 1, ht⟩ j
        refine ⟨fun b => by simp [τ, ht, s, hpf], ?_⟩
        change fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) ≤ fixedPointNat (upRhsBits i t)
        rwa [fixedPointNat_bitsOfNat hupRhsLt]
      · exact (eval_muxConstZeroCNF_iff τ _ _ _).mpr fun b => by
          simp [τ, dnRateBits, ht, s, L]
      · exact (eval_muxConstZeroCNF_iff τ _ _ _).mpr fun b => by simp [τ, dnStopBits, ht, L]
      · refine eval_addExactCNF_canon ?_ (fun b => by
          have hpf : (decodeFixedPointUC σ).powerBits i ⟨t.val + 1, ht⟩ =
              fun j => σ (.power i ⟨t.val + 1, ht⟩ j) :=
            funext fun j => decodeFixedPointUC_powerBits σ i ⟨t.val + 1, ht⟩ j
          simp [τ, ht, s, hpf])
        change fixedPointNat (s.powerBits i ⟨t.val + 1, ht⟩) +
            fixedPointNat (dnRateBits i t) = fixedPointNat (dnMidBits i t)
        simp only [dnMidBits, ht, ↓reduceDIte]
        exact (fixedPointNat_bitsOfNat hdnMidLt).symm
      · refine eval_addExactCNF_canon ?_ (fun _ => rfl)
        change fixedPointNat (dnMidBits i t) + fixedPointNat (dnStopBits i t) =
          fixedPointNat (dnRhsBits i t)
        simp only [dnMidBits, dnRhsBits, ht, ↓reduceDIte]
        rw [fixedPointNat_bitsOfNat hdnMidLt, fixedPointNat_bitsOfNat hdnRhsLt]
      · rw [eval_compareLeCNFOn_iff]
        refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
        change fixedPointNat (s.powerBits i t) ≤ fixedPointNat (dnRhsBits i t)
        simp only [dnRhsBits, ht, ↓reduceDIte]
        rwa [fixedPointNat_bitsOfNat hdnRhsLt]
    · simp [ht, CNF.eval_nil]

/-- **Concrete Ramping UC SAT Reduction**: obtained directly via `variantExtensionReduction` by
appending `rampingExtensionCNF` to `classicalUCReduction` with zero modification to the base
encoder or Algorithm 1. -/
@[expose] noncomputable def rampingUCReduction {N T n m nObj : ℕ}
    {f : FixedPointUCInstance N T n m nObj} (fr : FixedPointRampingParams f) :
    SATOptReduction (FixedPointUCSchedule N T n m) nObj (3 * m)
      (fun s => ∃ ind, RampingUCFeasible f.inst fr.ramp s.toUCSchedule ind)
      (fun s => standardObjective f.inst s.toUCSchedule) :=
  let hred := variantExtensionReduction
    (Extra := fun (s : FixedPointUCSchedule N T n m) =>
      ∃ ind, RampingUCFeasible f.inst fr.ramp s.toUCSchedule ind)
    (classicalUCReduction f) (RampingExtVar N T n m) (rampingExtensionCNF fr)
    (rampingExtension_sound fr) (rampingExtension_complete fr)
  { Var := hred.Var
    cnf := hred.cnf
    objBits := hred.objBits
    decode := hred.decode
    sound := fun σ hσ => ⟨(hred.sound σ hσ).1.2, (hred.sound σ hσ).2⟩
    complete := fun s hs => hred.complete s ⟨hs.choose_spec.classical, hs⟩ }

/-- **End-to-End Ramping UC Optimality via the Exact Same Algorithm 1**
(`main.tex:176-180, 227-248, 363, 527`):
appending `rampingExtensionCNF fr` to `classicalUCCNF f` and invoking the **exact same**
`linearSearchOpt` algorithm returns `none` iff no fixed-point schedule is ramping-feasible, and
otherwise returns a globally optimal fixed-point Ramping UC schedule minimizing
`standardObjective`. -/
theorem rampingUC_solved_by_algorithm1 {N T n m nObj : ℕ}
    {f : FixedPointUCInstance N T n m nObj} (fr : FixedPointRampingParams f)
    {solve : CNF (SearchVar (UCFullVar N T n m nObj ⊕ RampingExtVar N T n m) (nObj + 3 * m)) →
      Option (SearchVar (UCFullVar N T n m nObj ⊕ RampingExtVar N T n m) (nObj + 3 * m) → Bool)}
    (hsolve : IsSoundCompleteSolver solve) :
    (linearSearchOpt solve (fun b => Sum.inl (classicalUCObjBits b))
        ((classicalUCCNF f).relabel Sum.inl ++ rampingExtensionCNF fr) = none ↔
      ¬ ∃ s : FixedPointUCSchedule N T n m,
        ∃ ind, RampingUCFeasible f.inst fr.ramp s.toUCSchedule ind) ∧
    ((∃ s : FixedPointUCSchedule N T n m,
        ∃ ind, RampingUCFeasible f.inst fr.ramp s.toUCSchedule ind) →
      ∃ τ_opt : UCFullVar N T n m nObj ⊕ RampingExtVar N T n m → Bool,
        linearSearchOpt solve (fun b => Sum.inl (classicalUCObjBits b))
          ((classicalUCCNF f).relabel Sum.inl ++ rampingExtensionCNF fr) = some τ_opt ∧
        (∃ ind, RampingUCFeasible f.inst fr.ramp
          (decodeFixedPointUC (τ_opt ∘ Sum.inl)).toUCSchedule ind) ∧
        ∀ s : FixedPointUCSchedule N T n m,
          (∃ ind, RampingUCFeasible f.inst fr.ramp s.toUCSchedule ind) →
            standardObjective f.inst (decodeFixedPointUC (τ_opt ∘ Sum.inl)).toUCSchedule ≤
              standardObjective f.inst s.toUCSchedule) :=
  decoupled_solve_optimality (rampingUCReduction fr) hsolve

/-! ### Non-degenerate joint witness for the end-to-end decoupled UC framework -/

/-- Concrete 2-unit, 2-period fixed-point UC instance (`n = 3, m = 1`, `nObj = 6`) with
half-integer power grid (`2^{-1} = 0.5`), fractional quadratic fuel cost `c_1 = 1 / 2`,
distinct generators, cold/hot startup costs, minimum up/down times, and reserve factor
`E = 3 / 2`. -/
private noncomputable def sampleFixedPointUC : FixedPointUCInstance 2 2 3 1 6 where
  inst :=
    { unit := fun i =>
        if i = 0 then
          { a := 1, b := 1 / 2, c := 1, cCold := 3, cHot := 1, tCold := 1,
            pMin := 1, pMax := 3, hOn := 1, hOff := 1, initOn := 1, initOff := 0 }
        else
          { a := 1 / 2, b := 1, c := 1 / 2, cCold := 2, cHot := 1, tCold := 1,
            pMin := 1 / 2, pMax := 2, hOn := 1, hOff := 1, initOn := 0, initOff := 2 }
      load := fun t => if t = 0 then 2 else 3
      reserveFactor := 3 / 2 }
  widthLe := by decide
  pMinCode := fun i => if i = 0 then 2 else 1
  pMaxCode := fun i => if i = 0 then 6 else 4
  loadCode := fun t => if t = 0 then 4 else 6
  reserveCode := fun t => if t = 0 then 6 else 9
  aCode := fun i => if i = 0 then 8 else 4
  bCode := fun i => if i = 0 then 2 else 4
  cCode := fun i => if i = 0 then 2 else 1
  cColdCode := fun i => if i = 0 then 24 else 16
  cHotCode := fun _ => 8
  pMin_eq := fun i => by fin_cases i <;> norm_num
  pMax_eq := fun i => by fin_cases i <;> norm_num
  load_eq := fun t => by fin_cases t <;> norm_num
  reserve_eq := fun t => by fin_cases t <;> norm_num
  a_eq := fun i => by fin_cases i <;> norm_num
  b_eq := fun i => by fin_cases i <;> norm_num
  c_eq := fun i => by fin_cases i <;> norm_num
  cCold_eq := fun i => by fin_cases i <;> norm_num
  cHot_eq := fun i => by fin_cases i <;> norm_num
  pMin_lt := fun i => by fin_cases i <;> decide
  load_lt := fun t => by fin_cases t <;> decide
  reserve_lt := fun t => by fin_cases t <;> decide
  powerSum_lt := by simp [Fin.sum_univ_two]
  objSum_lt := by simp [Fin.sum_univ_two]
  bCode_lt := fun i => by fin_cases i <;> decide
  cCode_lt := fun i => by fin_cases i <;> decide
  pMaxSq_lt := fun i => by fin_cases i <;> decide

/-- Concrete ramping parameters for `sampleFixedPointUC` (`R_0^{up} = R_0^{down} = 1`,
`R_1^{up} = R_1^{down} = 1`). -/
private noncomputable def sampleFixedPointRamp : FixedPointRampingParams sampleFixedPointUC where
  ramp := { rUp := fun _ => 1, rDown := fun _ => 1 }
  rUpCode := fun _ => 2
  rDownCode := fun _ => 2
  rUp_eq := fun i => by fin_cases i <;> norm_num
  rDown_eq := fun i => by fin_cases i <;> norm_num
  rUp_bound := fun i => by fin_cases i <;> simp [sampleFixedPointUC]
  rDown_bound := fun i => by fin_cases i <;> simp [sampleFixedPointUC]

/-- Concrete feasible fixed-point ramping schedule for `sampleFixedPointUC`:
unit `0` runs at `2.0 → 2.5` (within ramp limit `1.0`), unit `1` starts up at `t = 1` at
`P_1^{min} = 0.5`. -/
private def sampleFixedPointSched : FixedPointUCSchedule 2 2 3 1 where
  status i t := if i = 0 then true else (t != 0)
  powerBits i t :=
    if i = 0 then
      if t = 0 then bitsOfNat 4 4 else bitsOfNat 4 5
    else
      if t = 0 then bitsOfNat 4 0 else bitsOfNat 4 1

/-- Joint non-vacuity witness for the end-to-end decoupled UC framework: there exists a concrete
non-degenerate 2-unit, 2-period fractional (`m = 1`) fixed-point UC instance with nontrivial
ramping limits and reserve factor `E > 1` for which both `classicalUC_solved_by_algorithm1` and
`rampingUC_solved_by_algorithm1` (with `exhaustiveSATSolver`) return globally optimal feasible
solutions. -/
theorem decoupled_uc_nonvacuous_witness :
    ∃ (f : FixedPointUCInstance 2 2 3 1 6) (fr : FixedPointRampingParams f)
      (σ_c : UCFullVar 2 2 3 1 6 → Bool)
      (τ_r : UCFullVar 2 2 3 1 6 ⊕ RampingExtVar 2 2 3 1 → Bool),
      1 < f.inst.reserveFactor ∧
      linearSearchOpt exhaustiveSATSolver classicalUCObjBits (classicalUCCNF f) = some σ_c ∧
      ClassicalUCFeasible f.inst (decodeFixedPointUC σ_c).toUCSchedule ∧
      linearSearchOpt exhaustiveSATSolver (fun b => Sum.inl (classicalUCObjBits b))
        ((classicalUCCNF f).relabel Sum.inl ++ rampingExtensionCNF fr) = some τ_r ∧
      (∃ ind, RampingUCFeasible f.inst fr.ramp
        (decodeFixedPointUC (τ_r ∘ Sum.inl)).toUCSchedule ind) ∧
      standardObjective f.inst (decodeFixedPointUC σ_c).toUCSchedule ≤
        standardObjective f.inst (decodeFixedPointUC (τ_r ∘ Sum.inl)).toUCSchedule := by
  have hschedClass :
      ClassicalUCFeasible sampleFixedPointUC.inst sampleFixedPointSched.toUCSchedule := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i t
      fin_cases i <;> fin_cases t <;>
        simp [sampleFixedPointUC, sampleFixedPointSched,
          fixedPointVal_eq_div, fixedPointNat_bitsOfNat] <;> norm_num
    · intro t
      fin_cases t <;>
        simp [Fin.sum_univ_two, sampleFixedPointUC, sampleFixedPointSched,
          fixedPointVal_eq_div, fixedPointNat_bitsOfNat] <;> norm_num
    · rw [minUpTimeConstraint_iff]
      intro i k hk hprev hnext
      have hk0 : k = 0 := by omega
      subst hk0
      fin_cases i <;> simp [sampleFixedPointSched] at hprev hnext
    · rw [minDownTimeConstraint_iff]
      intro i k hk hprev hnext
      have hk0 : k = 0 := by omega
      subst hk0
      fin_cases i
      · simp [sampleFixedPointSched] at hprev hnext
      · simp only [sampleFixedPointUC, sampleFixedPointSched]
        rw [offlineDuration_zero]
        simp
    · intro t
      fin_cases t <;>
        simp [Fin.sum_univ_two, sampleFixedPointUC, sampleFixedPointSched] <;> norm_num
  have hschedRamp :
      ∃ ind, RampingUCFeasible sampleFixedPointUC.inst sampleFixedPointRamp.ramp
        sampleFixedPointSched.toUCSchedule ind := by
    refine ⟨canonicalRampingIndicators sampleFixedPointSched.toUCSchedule, ?_⟩
    have hind := (ramping_indicators_unique_iff sampleFixedPointSched.toUCSchedule
      (canonicalRampingIndicators sampleFixedPointSched.toUCSchedule)).mpr
      (fun i k hk =>
        ⟨canonicalRampingIndicators_startup_succ _ i k hk,
          canonicalRampingIndicators_shutdown_succ _ i k hk⟩)
    refine ⟨hschedClass, hind.1, hind.2, ?_, ?_⟩
    · intro i k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [canonicalRampingIndicators_startup_succ]
      fin_cases i
      · simp [sampleFixedPointUC, sampleFixedPointRamp, sampleFixedPointSched,
          fixedPointVal_eq_div, fixedPointNat_bitsOfNat]
        norm_num
      · simp [sampleFixedPointUC, sampleFixedPointRamp, sampleFixedPointSched,
          fixedPointVal_eq_div, fixedPointNat_bitsOfNat]
    · intro i k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [canonicalRampingIndicators_shutdown_succ]
      fin_cases i
      · simp [sampleFixedPointUC, sampleFixedPointRamp, sampleFixedPointSched,
          fixedPointVal_eq_div, fixedPointNat_bitsOfNat]
        norm_num
      · simp [sampleFixedPointUC, sampleFixedPointRamp, sampleFixedPointSched,
          fixedPointVal_eq_div, fixedPointNat_bitsOfNat]
        norm_num
  obtain ⟨σ_c, hretC, hfeasC, hminC⟩ :=
    (classicalUC_solved_by_algorithm1 sampleFixedPointUC exhaustiveSATSolver_isSoundComplete).2
      ⟨sampleFixedPointSched, hschedClass⟩
  obtain ⟨τ_r, hretR, hfeasR, _⟩ :=
    (rampingUC_solved_by_algorithm1 sampleFixedPointRamp exhaustiveSATSolver_isSoundComplete).2
      ⟨sampleFixedPointSched, hschedRamp⟩
  refine ⟨sampleFixedPointUC, sampleFixedPointRamp, σ_c, τ_r, ?_, hretC, hfeasC, hretR, hfeasR,
    hminC _ hfeasR.choose_spec.classical⟩
  simp [sampleFixedPointUC]
  norm_num

end Papers.arxiv_2604_16489
