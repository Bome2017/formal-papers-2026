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
public import Papers.arxiv_2604_16489.FixedPoint
public import Papers.arxiv_2604_16489.OptSearch
public import Papers.arxiv_2604_16489.Reduction
public import Papers.arxiv_2604_16489.UCModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Classical Unit Commitment SAT Reduction

This module formalizes the concrete fixed-point Classical Unit Commitment Problem (UC) to SAT
reduction of Zhao, Huang, Fu, and Hao (`arXiv:2604.16489`, Figure 1, Sections 2.1, 3.2, 4.1, and
4.2, `main.tex:176-225, 363, 384-395, 438-453, 497-528`).

1. **Reusable assembly gadgets**: multi-literal conjunction equivalence (`andListIffCNF`),
   left zero-padding (`padBits`, `padBitsCNF`), and overflow-free vector summation (`sumVecCNF`).
2. **Concrete fixed-point Classical UC encoder (`classicalUCCNF`)**: constructs an explicit
   `Cslib.Logic.PL.CNF` formula encoding capacity (`eq:UC-2` via Formulas 22–24), load balance
   (`eq:UC-3`), minimum up/down times (`eq:UC-4`–`eq:UC-5`), spinning reserve (`eq:UC-6`), and the
   repaired startup/fuel objective `standardObjective` (`eq:UC-7`), proves exact soundness and
   completeness, packages it into `SATOptReduction`, and composes it with Algorithm 1
   (`linearSearchOpt`).

## Main definitions

- `Papers.arxiv_2604_16489.FixedPointUCInstance`, `FixedPointUCSchedule`: fixed-point
  discretizations of classical UC instances and schedules.
- `Papers.arxiv_2604_16489.UCFullVar`, `classicalUCCNF`, `classicalUCObjBits`,
  `decodeFixedPointUC`: complete CNF encoding of Classical UC (`eq:UC-2`–`eq:UC-7` + objective `O`).
- `Papers.arxiv_2604_16489.classicalUCReduction`: concrete `SATOptReduction` for Classical UC.

## Main results

- `Papers.arxiv_2604_16489.classicalUCCNF_sound`, `classicalUCCNF_complete`: exact soundness and
  completeness of `classicalUCCNF` with respect to `ClassicalUCFeasible` and `standardObjective`.
- `Papers.arxiv_2604_16489.classicalUC_solved_by_algorithm1`: end-to-end global optimality of
  Algorithm 1 (`linearSearchOpt`) on `classicalUCCNF`.
-/

public section

namespace Papers.arxiv_2604_16489

open Cslib.Logic.PL

/-! ### Reusable CNF helper gadgets for end-to-end UC assembly -/

/-- CNF enforcing `flag ↔ ⋀_{l ∈ lits} l`. -/
def andListIffCNF {V : Type*} (flag : V) (lits : List (Literal V)) : CNF V :=
  (lits.map fun l => [(flag, false), l]) ++ [(flag, true) :: lits.map Std.Sat.Literal.negate]

/-- Exact evaluation characterization of `andListIffCNF`. -/
theorem eval_andListIffCNF_iff {V : Type*} (σ : V → Bool) (flag : V) (lits : List (Literal V)) :
    (andListIffCNF flag lits).eval σ = true ↔
      (σ flag = true ↔ ∀ l ∈ lits, Literal.eval σ l = true) := by
  unfold andListIffCNF
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff, CNF.eval_cons, CNF.eval_nil,
    Bool.and_true, Clause.eval_cons, Bool.or_eq_true, Literal.eval_mk, beq_iff_eq]
  have h1 :
      (∀ l ∈ lits, Clause.eval σ [(flag, false), l] = true) ↔
        (σ flag = true → ∀ l ∈ lits, Literal.eval σ l = true) := by
    simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
    constructor
    · intro h hf l hl
      rcases h l hl with hfalse | hlTrue
      · rw [hf] at hfalse; cases hfalse
      · exact hlTrue
    · intro h l hl
      cases hf : σ flag
      · exact Or.inl rfl
      · exact Or.inr (h hf l hl)
  have h2 :
      Clause.eval σ (lits.map Std.Sat.Literal.negate) = true ↔
        ∃ l ∈ lits, Literal.eval σ l = false := by
    rw [Clause.eval_eq_true_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨m, ⟨l, hl, rfl⟩, hm⟩
      refine ⟨l, hl, ?_⟩
      have hneg := (Literal.eval_eq_true_iff σ l.negate).mpr hm
      rw [Literal.eval_negate] at hneg
      cases hv : Literal.eval σ l <;> simp_all
    · rintro ⟨l, hl, hlf⟩
      refine ⟨l.negate, ⟨l, hl, rfl⟩, ?_⟩
      rw [← Literal.eval_eq_true_iff, Literal.eval_negate, hlf]
      rfl
  rw [h1, h2]
  constructor
  · rintro ⟨himp, hback⟩
    refine ⟨himp, fun hall => ?_⟩
    rcases hback with htrue | ⟨l, hl, hlf⟩
    · exact htrue
    · rw [hall l hl] at hlf; cases hlf
  · intro hiff
    refine ⟨hiff.mp, ?_⟩
    by_cases hall : ∀ l ∈ lits, Literal.eval σ l = true
    · exact Or.inl (hiff.mpr hall)
    · push Not at hall
      rcases hall with ⟨l, hl, hne⟩
      exact Or.inr ⟨l, hl, Bool.eq_false_iff.mpr hne⟩

/-- Zero-padding an `L1`-bit MSB-first vector on the left to width `L2 ≥ L1`. -/
def padBits {L1 L2 : ℕ} (h : L1 ≤ L2) (p : Fin L1 → Bool) : Fin L2 → Bool :=
  fun i => if hi : L2 - L1 ≤ i.val then p ⟨i.val - (L2 - L1), by omega⟩ else false

/-- Left zero-padding preserves `fixedPointNat`. -/
theorem fixedPointNat_padBits {L1 L2 : ℕ} (h : L1 ≤ L2) (p : Fin L1 → Bool) :
    fixedPointNat (padBits h p) = fixedPointNat p := by
  induction L2 with
  | zero =>
    have h0 : L1 = 0 := by omega
    subst h0; simp [fixedPointNat_zero_len]
  | succ L2 ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · have hle : L1 ≤ L2 := Nat.lt_succ_iff.mp hlt
      rw [fixedPointNat_succ]
      have h0 : padBits h p 0 = false := by
        unfold padBits
        have hnot : ¬ (L2 + 1 - L1 ≤ 0) := by omega
        simp [hnot]
      have htail : (fun i : Fin L2 => padBits h p i.succ) = padBits hle p := by
        funext i
        unfold padBits
        simp only [Fin.val_succ]
        by_cases hc : L2 - L1 ≤ i.val
        · have hc1 : L2 + 1 - L1 ≤ i.val + 1 := by omega
          simp only [hc, hc1, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
        · have hc1 : ¬ (L2 + 1 - L1 ≤ i.val + 1) := by omega
          simp [hc, hc1]
      rw [h0, htail, ih hle]
      simp
    · congr 1
      funext i
      unfold padBits
      simp

/-- CNF enforcing `out = padBits h p` (zero-padding `p : Fin L1 → V` to `out : Fin L2 → V`). -/
def padBitsCNF {V : Type*} {L1 L2 : ℕ} (h : L1 ≤ L2) (p : Fin L1 → V) (out : Fin L2 → V) :
    CNF V :=
  (List.finRange L2).flatMap fun i =>
    if hi : L2 - L1 ≤ i.val then
      eqVarCNF (out i) (p ⟨i.val - (L2 - L1), by omega⟩)
    else [[(out i, false)]]

/-- Exact evaluation characterization of `padBitsCNF`. -/
theorem eval_padBitsCNF_iff {V : Type*} {L1 L2 : ℕ} (h : L1 ≤ L2) (σ : V → Bool)
    (p : Fin L1 → V) (out : Fin L2 → V) :
    (padBitsCNF h p out).eval σ = true ↔
      ∀ i : Fin L2, σ (out i) = padBits h (fun j => σ (p j)) i := by
  unfold padBitsCNF padBits
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left]
  refine forall_congr' fun i => ?_
  by_cases hi : L2 - L1 ≤ i.val
  · simp [hi, eval_eqVarCNF_iff]
  · simp [hi, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]

/-- Iterated overflow-free summation CNF for `k` `W`-bit vectors `terms`, accumulating partial sums
in `acc : Fin (k + 1) → Fin W → V` using carries `carries : Fin k → Fin (W + 1) → V`. -/
def sumVecCNF {V : Type*} {k W : ℕ} (terms : Fin k → Fin W → V)
    (acc : Fin (k + 1) → Fin W → V) (carries : Fin k → Fin (W + 1) → V) : CNF V :=
  eqZeroCNF (acc 0) ++
  (List.finRange k).flatMap fun j =>
    addExactCNF (acc j.castSucc) (terms j) (acc j.succ) (carries j)

/-- Prefix sum `∑_{j < r} f j` over `Fin k` for `r ≤ k`. -/
def finPrefixSum {k : ℕ} (f : Fin k → ℕ) : ∀ r : ℕ, r ≤ k → ℕ
  | 0, _ => 0
  | r + 1, hr => finPrefixSum f r (Nat.le_of_succ_le hr) + f ⟨r, hr⟩

private theorem finPrefixSum_eq_sum {k : ℕ} (f : Fin k → ℕ) :
    finPrefixSum f k le_rfl = ∑ j : Fin k, f j := by
  induction k with
  | zero => simp [finPrefixSum]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, finPrefixSum]
    congr 1
    have hpre : ∀ (r : ℕ) (hr : r ≤ k),
        finPrefixSum f r (le_trans hr (Nat.le_succ k)) =
          finPrefixSum (fun j : Fin k => f j.castSucc) r hr := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [finPrefixSum, finPrefixSum, ihr (Nat.le_of_succ_le hr)]
        rfl
    rw [hpre k le_rfl, ih (fun j : Fin k => f j.castSucc)]

private theorem finPrefixSum_le_total {k : ℕ} (f : Fin k → ℕ) (r : ℕ) (hr : r ≤ k) :
    finPrefixSum f r hr ≤ ∑ j : Fin k, f j := by
  rw [← finPrefixSum_eq_sum f]
  suffices ∀ (m : ℕ) (hm : m ≤ k), r ≤ m → finPrefixSum f r hr ≤ finPrefixSum f m hm from
    this k le_rfl hr
  intro m hm hrm
  induction m with
  | zero =>
    have : r = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hrm with hlt | rfl
    · have hprev := ih (Nat.le_of_succ_le hm) (Nat.lt_succ_iff.mp hlt)
      rw [finPrefixSum]
      omega
    · exact le_rfl

/-- Exact soundness of `sumVecCNF`: the final accumulator `acc k` equals `∑ j, terms j`. -/
theorem eval_sumVecCNF_sound {V : Type*} {k W : ℕ} {σ : V → Bool}
    {terms : Fin k → Fin W → V} {acc : Fin (k + 1) → Fin W → V}
    {carries : Fin k → Fin (W + 1) → V}
    (h : (sumVecCNF terms acc carries).eval σ = true) :
    fixedPointNat (fun b => σ (acc ⟨k, Nat.lt_succ_self k⟩ b)) =
      ∑ j : Fin k, fixedPointNat (fun b => σ (terms j b)) := by
  unfold sumVecCNF at h
  rw [CNF.eval_append, Bool.and_eq_true, eval_eqZeroCNF_iff, CNF.eval_flatMap_eq_true_iff] at h
  have hinv : ∀ (r : ℕ) (hr : r ≤ k),
      fixedPointNat (fun b => σ (acc ⟨r, Nat.lt_succ_of_le hr⟩ b)) =
        finPrefixSum (fun j => fixedPointNat (fun b => σ (terms j b))) r hr := by
    intro r hr
    induction r with
    | zero => exact h.1
    | succ r ih =>
      have hstep := fixedPointNat_of_eval_addExactCNF (h.2 ⟨r, hr⟩ (List.mem_finRange _))
      have hcast : (⟨r, hr⟩ : Fin k).castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ :=
        rfl
      have hsucc : (⟨r, hr⟩ : Fin k).succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      rw [hcast, hsucc] at hstep
      rw [← hstep, ih (Nat.le_of_succ_le hr), finPrefixSum]
  rw [hinv k le_rfl, finPrefixSum_eq_sum]

/-- Exact completeness of `sumVecCNF`: whenever `∑ j, terms j < 2 ^ W`, setting `acc` to prefix
sums and `carries` to `rippleAdderCarries` satisfies `sumVecCNF`. -/
theorem eval_sumVecCNF_canon {V : Type*} {k W : ℕ} {σ : V → Bool}
    {terms : Fin k → Fin W → V} {acc : Fin (k + 1) → Fin W → V}
    {carries : Fin k → Fin (W + 1) → V}
    (hbound : (∑ j : Fin k, fixedPointNat (fun b => σ (terms j b))) < 2 ^ W)
    (hacc : ∀ (r : Fin (k + 1)) (b : Fin W),
      σ (acc r b) = bitsOfNat W
        (finPrefixSum (fun j => fixedPointNat (fun i => σ (terms j i))) r.val
          (Nat.lt_succ_iff.mp r.isLt)) b)
    (hcar : ∀ (j : Fin k) (b : Fin (W + 1)),
      σ (carries j b) = rippleAdderCarries
        (fun i => σ (acc j.castSucc i)) (fun i => σ (terms j i)) false b) :
    (sumVecCNF terms acc carries).eval σ = true := by
  unfold sumVecCNF
  rw [CNF.eval_append, Bool.and_eq_true, eval_eqZeroCNF_iff, CNF.eval_flatMap_eq_true_iff]
  refine ⟨?_, fun j _ => ?_⟩
  · have h0 : (fun b => σ (acc 0 b)) = bitsOfNat W 0 := funext fun b => hacc 0 b
    rw [h0, fixedPointNat_bitsOfNat (Nat.two_pow_pos W)]
  · refine eval_addExactCNF_canon ?_ (hcar j)
    have hr1 : fixedPointNat (fun i => σ (acc j.castSucc i)) =
        finPrefixSum (fun m => fixedPointNat (fun i => σ (terms m i))) j.val
          (Nat.le_of_lt j.isLt) := by
      have hfun : (fun i => σ (acc j.castSucc i)) = bitsOfNat W
          (finPrefixSum (fun m => fixedPointNat (fun i => σ (terms m i))) j.val
            (Nat.le_of_lt j.isLt)) := funext fun b => hacc j.castSucc b
      rw [hfun, fixedPointNat_bitsOfNat
        (lt_of_le_of_lt (finPrefixSum_le_total _ j.val (Nat.le_of_lt j.isLt)) hbound)]
    have hr2 : fixedPointNat (fun i => σ (acc j.succ i)) =
        finPrefixSum (fun m => fixedPointNat (fun i => σ (terms m i))) (j.val + 1) j.isLt := by
      have hfun : (fun i => σ (acc j.succ i)) = bitsOfNat W
          (finPrefixSum (fun m => fixedPointNat (fun i => σ (terms m i))) (j.val + 1) j.isLt) :=
        funext fun b => hacc j.succ b
      rw [hfun, fixedPointNat_bitsOfNat
        (lt_of_le_of_lt (finPrefixSum_le_total _ (j.val + 1) j.isLt) hbound)]
    rw [hr1, hr2, finPrefixSum]

/-! ### Fixed-point UC discretization and concrete Classical UC CNF encoder -/

/-- A fixed-point discretization of an `N`-unit, `T`-period classical UC instance with `(n, m)`
power bits and `(nObj, 3 * m)` objective bits (`n ≤ nObj + 2 * m`). -/
structure FixedPointUCInstance (N T n m nObj : ℕ) where
  /-- Underlying real-valued classical UC instance. -/
  inst : UCInstance N T
  /-- Objective bit-width covers power bit-width (`n + m ≤ nObj + 3 * m`). -/
  widthLe : n ≤ nObj + 2 * m
  /-- Integer-scaled minimum output power codes `P_i^{min} * 2^m`. -/
  pMinCode : Fin N → ℕ
  /-- Integer-scaled maximum output power codes `P_i^{max} * 2^m`. -/
  pMaxCode : Fin N → ℕ
  /-- Integer-scaled load demand codes `R_t * 2^m`. -/
  loadCode : Fin T → ℕ
  /-- Integer-scaled spinning reserve codes `R_t E * 2^m`. -/
  reserveCode : Fin T → ℕ
  /-- Integer-scaled no-load cost codes `a_i * 2^{3m}`. -/
  aCode : Fin N → ℕ
  /-- Integer-scaled linear fuel cost codes `b_i * 2^{2m}`. -/
  bCode : Fin N → ℕ
  /-- Integer-scaled quadratic fuel cost codes `c_i * 2^m`. -/
  cCode : Fin N → ℕ
  /-- Integer-scaled cold-start cost codes `C_i^{cold} * 2^{3m}`. -/
  cColdCode : Fin N → ℕ
  /-- Integer-scaled hot-start cost codes `C_i^{hot} * 2^{3m}`. -/
  cHotCode : Fin N → ℕ
  /-- Exact match of `pMinCode` with `inst`. -/
  pMin_eq : ∀ i, (inst.unit i).pMin = (pMinCode i : ℝ) / (2 : ℝ) ^ m
  /-- Exact match of `pMaxCode` with `inst`. -/
  pMax_eq : ∀ i, (inst.unit i).pMax = (pMaxCode i : ℝ) / (2 : ℝ) ^ m
  /-- Exact match of `loadCode` with `inst`. -/
  load_eq : ∀ t, inst.load t = (loadCode t : ℝ) / (2 : ℝ) ^ m
  /-- Exact match of `reserveCode` with `inst`. -/
  reserve_eq : ∀ t, inst.load t * inst.reserveFactor = (reserveCode t : ℝ) / (2 : ℝ) ^ m
  /-- Exact match of `aCode` with `inst`. -/
  a_eq : ∀ i, (inst.unit i).a = (aCode i : ℝ) / (2 : ℝ) ^ (3 * m)
  /-- Exact match of `bCode` with `inst`. -/
  b_eq : ∀ i, (inst.unit i).b = (bCode i : ℝ) / (2 : ℝ) ^ (2 * m)
  /-- Exact match of `cCode` with `inst` (`m` fractional bits). -/
  c_eq : ∀ i, (inst.unit i).c = (cCode i : ℝ) / (2 : ℝ) ^ m
  /-- Exact match of `cColdCode` with `inst`. -/
  cCold_eq : ∀ i, (inst.unit i).cCold = (cColdCode i : ℝ) / (2 : ℝ) ^ (3 * m)
  /-- Exact match of `cHotCode` with `inst`. -/
  cHot_eq : ∀ i, (inst.unit i).cHot = (cHotCode i : ℝ) / (2 : ℝ) ^ (3 * m)
  /-- Bit-width adequacy for `pMinCode`. -/
  pMin_lt : ∀ i, pMinCode i < 2 ^ (n + m)
  /-- Bit-width adequacy for `loadCode`. -/
  load_lt : ∀ t, loadCode t < 2 ^ (n + m)
  /-- Bit-width adequacy for `reserveCode`. -/
  reserve_lt : ∀ t, reserveCode t < 2 ^ (n + m)
  /-- No-overflow power-sum bound across units (`∑_i P_i^{max} < 2^n`). -/
  powerSum_lt : (∑ i : Fin N, pMaxCode i) < 2 ^ (n + m)
  /-- No-overflow objective bound (`∑_{i,t} maxCellCost_i < 2^{nObj}`). -/
  objSum_lt :
    (∑ i : Fin N, T *
      (aCode i + bCode i * pMaxCode i + cCode i * (pMaxCode i * pMaxCode i) +
        max (cColdCode i) (cHotCode i))) < 2 ^ (nObj + 3 * m)
  /-- Cost coefficients individually fit in the objective bit-width. -/
  bCode_lt : ∀ i, bCode i < 2 ^ (nObj + 3 * m)
  /-- Quadratic coefficients individually fit in the objective bit-width. -/
  cCode_lt : ∀ i, cCode i < 2 ^ (nObj + 3 * m)
  /-- Squared maximum power individually fits in the objective bit-width. -/
  pMaxSq_lt : ∀ i, pMaxCode i * pMaxCode i < 2 ^ (nObj + 3 * m)

/-- A fixed-point schedule storing binary statuses `S_{i,t}` and `(n, m)`-bit power vectors
`P_{i,t}`. -/
@[ext] structure FixedPointUCSchedule (N T n m : ℕ) where
  /-- Binary commitment status `S_{i,t}`. -/
  status : Fin N → Fin T → Bool
  /-- `(n, m)`-bit fixed-point output power encoding `P_{i,t}`. -/
  powerBits : Fin N → Fin T → Fin (n + m) → Bool

/-- Real-valued UC schedule decoded from a `FixedPointUCSchedule`. -/
@[expose] noncomputable def FixedPointUCSchedule.toUCSchedule {N T n m : ℕ}
    (s : FixedPointUCSchedule N T n m) : UCSchedule N T where
  status := s.status
  power i t := fixedPointVal n m (s.powerBits i t)

/-- Status projection of `FixedPointUCSchedule.toUCSchedule`. -/
@[simp] theorem FixedPointUCSchedule.toUCSchedule_status {N T n m : ℕ}
    (s : FixedPointUCSchedule N T n m) (i : Fin N) (t : Fin T) :
    s.toUCSchedule.status i t = s.status i t := by rfl

/-- Power projection of `FixedPointUCSchedule.toUCSchedule`. -/
@[simp] theorem FixedPointUCSchedule.toUCSchedule_power {N T n m : ℕ}
    (s : FixedPointUCSchedule N T n m) (i : Fin N) (t : Fin T) :
    s.toUCSchedule.power i t = fixedPointVal n m (s.powerBits i t) := by rfl

/-- Variable universe of the full classical UC CNF encoder (`eq:UC-2`–`eq:UC-7` + objective `O`). -/
inductive UCFullVar (N T n m nObj : ℕ) where
  /-- Commitment variable `S_{i,t}`. -/
  | status (i : Fin N) (t : Fin T)
  /-- Power bit `b` of `P_{i,t}`. -/
  | power (i : Fin N) (t : Fin T) (b : Fin (n + m))
  /-- Capacity comparison auxiliaries for `(i, t)`. -/
  | capAux (i : Fin N) (t : Fin T) (isMax : Bool) (cv : CompVar (n + m))
  /-- Load-balance partial sum bits `acc_{t, i}` (`0 ≤ i ≤ N`). -/
  | loadAcc (t : Fin T) (i : Fin (N + 1)) (b : Fin (n + m))
  /-- Load-balance adder carries. -/
  | loadCarry (t : Fin T) (i : Fin N) (b : Fin (n + m + 1))
  /-- Spinning-reserve conditional capacity term `S_{i,t} P_i^{max}`. -/
  | resTerm (t : Fin T) (i : Fin N) (b : Fin (n + m))
  /-- Spinning-reserve partial sum bits. -/
  | resAcc (t : Fin T) (i : Fin (N + 1)) (b : Fin (n + m))
  /-- Spinning-reserve adder carries. -/
  | resCarry (t : Fin T) (i : Fin N) (b : Fin (n + m + 1))
  /-- Spinning-reserve comparison auxiliaries `R_t E ≤ ∑_i S_{i,t} P_i^{max}`. -/
  | resComp (t : Fin T) (cv : CompVar (n + m))
  /-- Zero-padded power vector `P_{i,t}` in `nObj + 3 * m` bits. -/
  | pPad (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Multiplier auxiliaries for `P_{i,t}^2`. -/
  | pSqMul (i : Fin N) (t : Fin T) (mv : MulVar (nObj + 3 * m))
  /-- Multiplier auxiliaries for `b_i * P_{i,t}`. -/
  | bMul (i : Fin N) (t : Fin T) (mv : MulVar (nObj + 3 * m))
  /-- Multiplier auxiliaries for `c_i * P_{i,t}^2`. -/
  | cMul (i : Fin N) (t : Fin T) (mv : MulVar (nObj + 3 * m))
  /-- No-load fixed cost term `a_i S_{i,t}`. -/
  | aTerm (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Cold-start threshold Boolean flag `X_{i,t-1}^{off} ≥ H_i^{off} + T_i^{cold}` (`eq:UC-7`). -/
  | coldFlag (i : Fin N) (t : Fin T)
  /-- Selected startup cost `C_{i,t} ∈ {C_i^{cold}, C_i^{hot}}`. -/
  | startCost (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Startup event flag `(1 - S_{i,t-1}) S_{i,t}` (`false` at `t = 0`). -/
  | startFlag (i : Fin N) (t : Fin T)
  /-- Effective startup cost term `C_{i,t} (1 - S_{i,t-1}) S_{i,t}`. -/
  | startTerm (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Partial cell cost `aTerm + bTerm`. -/
  | cellAB (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Carry bits for `aTerm + bTerm`. -/
  | cellABCarry (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m + 1))
  /-- Partial cell cost `aTerm + bTerm + cTerm`. -/
  | cellABC (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Carry bits for `cellAB + cTerm`. -/
  | cellABCCarry (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m + 1))
  /-- Total cell cost `aTerm + bTerm + cTerm + startTerm`. -/
  | cellTotal (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m))
  /-- Carry bits for `cellABC + startTerm`. -/
  | cellTotalCarry (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m + 1))
  /-- Per-unit time-sum accumulator `unitAcc i t`. -/
  | unitAcc (i : Fin N) (t : Fin (T + 1)) (b : Fin (nObj + 3 * m))
  /-- Per-unit time-sum carries. -/
  | unitCarry (i : Fin N) (t : Fin T) (b : Fin (nObj + 3 * m + 1))
  /-- Global objective accumulator across units (`objAcc N` is the objective vector `O`). -/
  | objAcc (i : Fin (N + 1)) (b : Fin (nObj + 3 * m))
  /-- Global objective summation carries. -/
  | objCarry (i : Fin N) (b : Fin (nObj + 3 * m + 1))
  deriving DecidableEq

/-- Cold-start threshold CNF (`eq:UC-7`, `main.tex:204-208`) for unit `i` at period `t`:
enforces `coldFlag i t = true ↔ hOff + tCold ≤ prevOff`. -/
def unitColdFlagCNF {N T n m nObj : ℕ} (f : FixedPointUCInstance N T n m nObj)
    (i : Fin N) (t : Fin T) : CNF (UCFullVar N T n m nObj) :=
  let u := f.inst.unit i
  let thresh := u.hOff + u.tCold
  match t with
  | ⟨0, _⟩ => [[(.coldFlag i t, decide (thresh ≤ u.initOff))]]
  | ⟨k + 1, hk⟩ =>
      if k + 1 < thresh ∧ u.initOff + (k + 1) < thresh then
        [[(.coldFlag i t, false)]]
      else
        let lits : List (Literal (UCFullVar N T n m nObj)) :=
          (List.finRange (min (k + 1) thresh)).map fun d =>
            (.status i ⟨k - d.val, by omega⟩, false)
        andListIffCNF (.coldFlag i t) lits

/-- Startup-event indicator CNF enforcing `startFlag i t = (!S_{i,t-1} ∧ S_{i,t})` over
transitions `t = 2, ..., T` (`t = k + 1`), and `false` at period `1` (`t = 0`), matching
`eq:UC-7`. -/
def unitStartFlagCNF {N T n m nObj : ℕ} (_f : FixedPointUCInstance N T n m nObj)
    (i : Fin N) (t : Fin T) : CNF (UCFullVar N T n m nObj) :=
  match t with
  | ⟨0, _⟩ => [[(.startFlag i t, false)]]
  | ⟨k + 1, hk⟩ =>
      andIffClauses (.startFlag i t) (.status i ⟨k, Nat.lt_of_succ_lt hk⟩, false)
        (.status i t, true)

/-- Complete CNF encoding of the classical Unit Commitment Problem (`eq:UC-2`–`eq:UC-7` and
`standardObjective`, `main.tex:198-209, 438-453, 497`). -/
def classicalUCCNF {N T n m nObj : ℕ} (f : FixedPointUCInstance N T n m nObj) :
    CNF (UCFullVar N T n m nObj) :=
  let L := n + m
  let LObj := nObj + 3 * m
  have hL : L ≤ LObj := by have := f.widthLe; omega
  -- 1. Capacity constraints eq:UC-2 via Formulas (22)-(24)
  let capClauses : CNF (UCFullVar N T n m nObj) :=
    (List.finRange N).flatMap fun i =>
      (List.finRange T).flatMap fun t =>
        (capacityConstraintCNF (bitsOfNat L (f.pMinCode i)) (bitsOfNat L (f.pMaxCode i))).relabel
          fun
            | .status => .status i t
            | .power b => .power i t b
            | .lowAux cv => .capAux i t false cv
            | .highAux cv => .capAux i t true cv
  -- 2. Load balance eq:UC-3: ∑_i P_{i,t} = R_t
  let loadClauses : CNF (UCFullVar N T n m nObj) :=
    (List.finRange T).flatMap fun t =>
      sumVecCNF (fun i b => .power i t b) (fun i b => .loadAcc t i b)
        (fun i b => .loadCarry t i b) ++
      fixBitsCNF (fun b => .loadAcc t ⟨N, Nat.lt_succ_self N⟩ b) (bitsOfNat L (f.loadCode t))
  -- 3. Minimum up/down times eq:UC-4 and eq:UC-5
  let tempClauses : CNF (UCFullVar N T n m nObj) :=
    minUpTimeCNF f.inst UCFullVar.status ++ minDownTimeCNF f.inst UCFullVar.status
  -- 4. Spinning reserve eq:UC-6: R_t E ≤ ∑_i S_{i,t} P_i^{max}
  let resClauses : CNF (UCFullVar N T n m nObj) :=
    (List.finRange T).flatMap fun t =>
      ((List.finRange N).flatMap fun i =>
        muxConstZeroCNF (.status i t) (bitsOfNat L (f.pMaxCode i)) (fun b => .resTerm t i b)) ++
      sumVecCNF (fun i b => .resTerm t i b) (fun i b => .resAcc t i b)
        (fun i b => .resCarry t i b) ++
      fixBitsCNF (fun b => .resComp t (.x b)) (bitsOfNat L (f.reserveCode t)) ++
      compareLeCNFOn (fun b => .resComp t (.x b))
        (fun b => .resAcc t ⟨N, Nat.lt_succ_self N⟩ b)
        (fun b => .resComp t (.t b)) (fun b => .resComp t (.e b))
  -- 5. Objective variable O encoding standardObjective (eq:UC-7 + fuel/startup costs)
  let objCellClauses : CNF (UCFullVar N T n m nObj) :=
    (List.finRange N).flatMap fun i =>
      ((List.finRange T).flatMap fun t =>
        padBitsCNF hL (fun b => .power i t b) (fun b => .pPad i t b) ++
        -- pSq = pPad * pPad
        eqBitsCNF (fun b => .pSqMul i t (.x b)) (fun b => .pPad i t b) ++
        eqBitsCNF (fun b => .pSqMul i t (.y b)) (fun b => .pPad i t b) ++
        (multiplierCNF LObj).relabel (fun mv => .pSqMul i t mv) ++
        -- bTerm = bCode_i * pPad
        fixBitsCNF (fun b => .bMul i t (.x b)) (bitsOfNat LObj (f.bCode i)) ++
        eqBitsCNF (fun b => .bMul i t (.y b)) (fun b => .pPad i t b) ++
        (multiplierCNF LObj).relabel (fun mv => .bMul i t mv) ++
        -- cTerm = cCode_i * pSq
        fixBitsCNF (fun b => .cMul i t (.x b)) (bitsOfNat LObj (f.cCode i)) ++
        eqBitsCNF (fun b => .cMul i t (.y b))
          (fun b => .pSqMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b)) ++
        (multiplierCNF LObj).relabel (fun mv => .cMul i t mv) ++
        -- aTerm = if S_{i,t} then aCode_i else 0
        muxConstZeroCNF (.status i t) (bitsOfNat LObj (f.aCode i)) (fun b => .aTerm i t b) ++
        -- startup cost term via eq:UC-7
        unitColdFlagCNF f i t ++
        muxConstTwoCNF (.coldFlag i t) (bitsOfNat LObj (f.cColdCode i))
          (bitsOfNat LObj (f.cHotCode i)) (fun b => .startCost i t b) ++
        unitStartFlagCNF f i t ++
        muxZeroCNF (.startFlag i t) (fun b => .startCost i t b) (fun b => .startTerm i t b) ++
        -- cellTotal = aTerm + bTerm + cTerm + startTerm
        addExactCNF (fun b => .aTerm i t b)
          (fun b => .bMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b))
          (fun b => .cellAB i t b) (fun b => .cellABCarry i t b) ++
        addExactCNF (fun b => .cellAB i t b)
          (fun b => .cMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b))
          (fun b => .cellABC i t b) (fun b => .cellABCCarry i t b) ++
        addExactCNF (fun b => .cellABC i t b) (fun b => .startTerm i t b)
          (fun b => .cellTotal i t b) (fun b => .cellTotalCarry i t b)) ++
      sumVecCNF (fun t b => .cellTotal i t b) (fun t b => .unitAcc i t b)
        (fun t b => .unitCarry i t b)
  let objTotalClauses : CNF (UCFullVar N T n m nObj) :=
    sumVecCNF (fun i b => .unitAcc i ⟨T, Nat.lt_succ_self T⟩ b)
      (fun i b => .objAcc i b) (fun i b => .objCarry i b)
  capClauses ++ loadClauses ++ tempClauses ++ resClauses ++ objCellClauses ++ objTotalClauses

/-- Objective bit vector `O` inside `UCFullVar`. -/
@[expose] def classicalUCObjBits {N T n m nObj : ℕ} :
    Fin (nObj + 3 * m) → UCFullVar N T n m nObj :=
  fun b => .objAcc ⟨N, Nat.lt_succ_self N⟩ b

/-- Schedule decoder extracting a `FixedPointUCSchedule` from an assignment to `UCFullVar`. -/
@[expose] def decodeFixedPointUC {N T n m nObj : ℕ} (σ : UCFullVar N T n m nObj → Bool) :
    FixedPointUCSchedule N T n m where
  status i t := σ (.status i t)
  powerBits i t b := σ (.power i t b)

/-- Status projection of `decodeFixedPointUC`. -/
@[simp] theorem decodeFixedPointUC_status {N T n m nObj : ℕ}
    (σ : UCFullVar N T n m nObj → Bool) (i : Fin N) (t : Fin T) :
    (decodeFixedPointUC σ).status i t = σ (.status i t) := by
  rfl

/-- Power-bit projection of `decodeFixedPointUC`. -/
@[simp] theorem decodeFixedPointUC_powerBits {N T n m nObj : ℕ}
    (σ : UCFullVar N T n m nObj → Bool) (i : Fin N) (t : Fin T) (b : Fin (n + m)) :
    (decodeFixedPointUC σ).powerBits i t b = σ (.power i t b) := by
  rfl

/-- Each individual unit's maximum-power code fits in `n + m` bits. -/
theorem pMaxCode_lt {N T n m nObj : ℕ} (f : FixedPointUCInstance N T n m nObj)
    (i : Fin N) : f.pMaxCode i < 2 ^ (n + m) := by
  have hle : f.pMaxCode i ≤ ∑ j : Fin N, f.pMaxCode j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact lt_of_le_of_lt hle f.powerSum_lt

/-- Pre-period offline duration used by the cold-start threshold `eq:UC-7` (`main.tex:204-208`). -/
private def prevOfflineDuration {N T : ℕ} (inst : UCInstance N T)
    (status : Fin N → Fin T → Bool) (i : Fin N) (t : Fin T) : ℕ :=
  match t with
  | ⟨0, _⟩ => (inst.unit i).initOff
  | ⟨k + 1, hk⟩ => offlineDuration (status i) (inst.unit i).initOff ⟨k, Nat.lt_of_succ_lt hk⟩

private theorem eval_unitColdFlagCNF_iff {N T n m nObj : ℕ}
    (f : FixedPointUCInstance N T n m nObj) (σ : UCFullVar N T n m nObj → Bool)
    (i : Fin N) (t : Fin T) :
    (unitColdFlagCNF f i t).eval σ = true ↔
      (σ (.coldFlag i t) = true ↔
        (f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
          prevOfflineDuration f.inst (fun j τ => σ (.status j τ)) i t) := by
  unfold unitColdFlagCNF prevOfflineDuration
  rcases t with ⟨tv, htv⟩
  cases tv with
  | zero =>
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
      Bool.and_true, Bool.or_false, beq_iff_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
  | succ k =>
    dsimp only
    rw [le_offlineDuration_iff]
    dsimp only
    by_cases hbad : k + 1 < (f.inst.unit i).hOff + (f.inst.unit i).tCold ∧
        (f.inst.unit i).initOff + (k + 1) < (f.inst.unit i).hOff + (f.inst.unit i).tCold
    · have hlt1 : k + 1 < (f.inst.unit i).hOff + (f.inst.unit i).tCold := hbad.1
      have hlt2 := hbad.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)]
      simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
        Bool.and_true, Bool.or_false, beq_iff_eq]
      constructor
      · intro hf
        constructor
        · intro ht; rw [hf] at ht; cases ht
        · rintro ⟨_, hinit⟩
          have := hinit hlt1
          omega
      · intro hiff
        cases hf : σ (.coldFlag i ⟨k + 1, htv⟩)
        · rfl
        · exfalso
          have h := hiff.mp hf
          have := h.2 hlt1
          omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)]
      rw [eval_andListIffCNF_iff]
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Literal.eval_mk, beq_iff_eq]
      have hwin :
          (∀ d : Fin (min (k + 1) ((f.inst.unit i).hOff + (f.inst.unit i).tCold)),
            σ (.status i ⟨k - d.val, by omega⟩) = false) ↔
          ((∀ d : ℕ, d < min (k + 1) ((f.inst.unit i).hOff + (f.inst.unit i).tCold) →
              σ (.status i ⟨k - d, by omega⟩) = false) ∧
            (k + 1 < (f.inst.unit i).hOff + (f.inst.unit i).tCold →
              (f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
                (f.inst.unit i).initOff + (k + 1))) := by
        constructor
        · intro hall
          exact ⟨fun d hd => hall ⟨d, hd⟩, fun hlt => by omega⟩
        · rintro ⟨hall, _⟩ d
          exact hall d.val d.isLt
      rw [hwin]

private def isStartupTransition {N T : ℕ} (status : Fin N → Fin T → Bool)
    (i : Fin N) (t : Fin T) : Bool :=
  match t with
  | ⟨0, _⟩ => false
  | ⟨k + 1, hk⟩ => !status i ⟨k, Nat.lt_of_succ_lt hk⟩ && status i ⟨k + 1, hk⟩

private theorem eval_unitStartFlagCNF_iff {N T n m nObj : ℕ}
    (f : FixedPointUCInstance N T n m nObj) (σ : UCFullVar N T n m nObj → Bool)
    (i : Fin N) (t : Fin T) :
    (unitStartFlagCNF f i t).eval σ = true ↔
      σ (.startFlag i t) = isStartupTransition (fun j τ => σ (.status j τ)) i t := by
  unfold unitStartFlagCNF isStartupTransition
  rcases t with ⟨tv, htv⟩
  cases tv with
  | zero =>
    simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  | succ k =>
    dsimp only
    rw [eval_andIffClauses_iff]
    simp only [Literal.eval_mk]
    cases σ (.status i ⟨k, Nat.lt_of_succ_lt htv⟩) <;>
      cases σ (.status i ⟨k + 1, htv⟩) <;> simp

private theorem cellCostNat_eq_real {N T n m nObj : ℕ}
    (f : FixedPointUCInstance N T n m nObj) (s : FixedPointUCSchedule N T n m)
    (i : Fin N) (t : Fin T) :
    let pNat := fixedPointNat (s.powerBits i t)
    let isCold :=
      decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
        prevOfflineDuration f.inst s.status i t)
    let isStart := isStartupTransition s.status i t
    let cellNat :=
      (if s.status i t then f.aCode i else 0) +
      f.bCode i * pNat +
      f.cCode i * (pNat * pNat) +
      (if isStart then (if isCold then f.cColdCode i else f.cHotCode i) else 0)
    ((cellNat : ℝ) / (2 : ℝ) ^ (3 * m)) =
      (f.inst.unit i).a * boolVal (s.toUCSchedule.status i t) +
      (f.inst.unit i).b * s.toUCSchedule.power i t +
      (f.inst.unit i).c * (s.toUCSchedule.power i t) ^ 2 +
      startupTerm f.inst s.toUCSchedule i t := by
  dsimp only
  have h3m_2m_m : (2 : ℝ) ^ (3 * m) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m := by
    rw [show 3 * m = 2 * m + m by omega, pow_add]
  have h3m_m_m_m : (2 : ℝ) ^ (3 * m) = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
    rw [show 3 * m = m + (m + m) by omega, pow_add, pow_add]
  have hpow : s.toUCSchedule.power i t = (fixedPointNat (s.powerBits i t) : ℝ) / (2 : ℝ) ^ m :=
    fixedPointVal_eq_div n m (s.powerBits i t)
  have hA :
      ((if s.status i t then f.aCode i else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (3 * m) =
        (f.inst.unit i).a * boolVal (s.toUCSchedule.status i t) := by
    rw [f.a_eq i]
    cases hs : s.status i t <;> simp [hs]
  have hB :
      ((f.bCode i * fixedPointNat (s.powerBits i t) : ℕ) : ℝ) / (2 : ℝ) ^ (3 * m) =
        (f.inst.unit i).b * s.toUCSchedule.power i t := by
    rw [f.b_eq i, hpow, Nat.cast_mul, h3m_2m_m, div_mul_div_comm]
  have hC :
      ((f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) : ℕ) : ℝ) /
          (2 : ℝ) ^ (3 * m) =
        (f.inst.unit i).c * (s.toUCSchedule.power i t) ^ 2 := by
    rw [f.c_eq i, hpow, Nat.cast_mul, Nat.cast_mul, h3m_m_m_m, sq, div_mul_div_comm,
      div_mul_div_comm]
  have hS :
      ((if isStartupTransition s.status i t = true then
          if decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
              prevOfflineDuration f.inst s.status i t) = true then
            f.cColdCode i
          else f.cHotCode i
        else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (3 * m) =
        startupTerm f.inst s.toUCSchedule i t := by
    rcases t with ⟨tv, htv⟩
    cases tv with
    | zero =>
      simp [isStartupTransition, startupTerm_zero]
    | succ k =>
      simp only [isStartupTransition, startupTerm_succ, startupCost_succ,
        FixedPointUCSchedule.toUCSchedule_status]
      have hprevOff :
          prevOfflineDuration f.inst s.status i ⟨k + 1, htv⟩ =
            offlineDuration (s.status i) (f.inst.unit i).initOff ⟨k, Nat.lt_of_succ_lt htv⟩ :=
        rfl
      have hst : s.toUCSchedule.status i = s.status i := rfl
      rw [hprevOff, hst]
      by_cases hp : s.status i ⟨k, Nat.lt_of_succ_lt htv⟩ = true
      · by_cases hs : s.status i ⟨k + 1, htv⟩ = true <;> simp [hp, hs]
      · have hpf : s.status i ⟨k, Nat.lt_of_succ_lt htv⟩ = false := Bool.eq_false_iff.mpr hp
        by_cases hs : s.status i ⟨k + 1, htv⟩ = true
        · simp only [hpf, hs, Bool.not_false, Bool.and_true, ↓reduceIte, boolVal_false, sub_zero,
            mul_one, boolVal_true, decide_eq_true_eq]
          split_ifs <;> simp [f.cCold_eq i, f.cHot_eq i]
        · have hsf : s.status i ⟨k + 1, htv⟩ = false := Bool.eq_false_iff.mpr hs
          simp [hpf, hsf]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, hA, hB, hC, hS]

/-- Soundness of `classicalUCCNF`: every satisfying assignment decodes to a classically feasible
schedule whose `standardObjective` equals the fixed-point value of `classicalUCObjBits`. -/
theorem classicalUCCNF_sound {N T n m nObj : ℕ} (f : FixedPointUCInstance N T n m nObj)
    (σ : UCFullVar N T n m nObj → Bool) (hsat : (classicalUCCNF f).eval σ = true) :
    ClassicalUCFeasible f.inst (decodeFixedPointUC σ).toUCSchedule ∧
    standardObjective f.inst (decodeFixedPointUC σ).toUCSchedule =
      fixedPointVal nObj (3 * m) (fun b => σ (classicalUCObjBits b)) := by
  unfold classicalUCCNF at hsat
  simp only [CNF.eval_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨⟨hcapC, hloadC⟩, htempC⟩, hresC⟩, hcellC⟩, htotC⟩
  let s := decodeFixedPointUC σ
  -- 1. Capacity eq:UC-2
  have hcap : CapacityConstraint f.inst s.toUCSchedule := by
    intro i t
    rw [CNF.eval_flatMap_eq_true_iff] at hcapC
    have hi := hcapC i (List.mem_finRange _)
    rw [CNF.eval_flatMap_eq_true_iff] at hi
    have hit := hi t (List.mem_finRange _)
    rw [CNF.eval_relabel] at hit
    have hsatCap := (satisfiable_capacityConstraintCNF_iff n m
      (bitsOfNat (n + m) (f.pMinCode i)) (bitsOfNat (n + m) (f.pMaxCode i))
      (σ (.status i t)) (fun b => σ (.power i t b))).mp
      ⟨_, rfl, fun _ => rfl, hit⟩
    have hpMin : fixedPointVal n m (bitsOfNat (n + m) (f.pMinCode i)) = (f.inst.unit i).pMin := by
      rw [fixedPointVal_eq_div, fixedPointNat_bitsOfNat (f.pMin_lt i), f.pMin_eq i]
    have hpMax : fixedPointVal n m (bitsOfNat (n + m) (f.pMaxCode i)) = (f.inst.unit i).pMax := by
      rw [fixedPointVal_eq_div, fixedPointNat_bitsOfNat (pMaxCode_lt f i), f.pMax_eq i]
    rw [hpMin, hpMax] at hsatCap
    exact hsatCap
  -- 2. Load balance eq:UC-3
  have hload : LoadBalanceConstraint f.inst s.toUCSchedule := by
    rw [loadBalanceConstraint_iff_sum_power hcap]
    intro t
    rw [CNF.eval_flatMap_eq_true_iff] at hloadC
    have ht := hloadC t (List.mem_finRange _)
    rw [CNF.eval_append, Bool.and_eq_true, eval_fixBitsCNF_iff] at ht
    have hsum := eval_sumVecCNF_sound ht.1
    have hfix : (fun b => σ (.loadAcc t ⟨N, Nat.lt_succ_self N⟩ b)) =
        bitsOfNat (n + m) (f.loadCode t) := funext ht.2
    rw [hfix, fixedPointNat_bitsOfNat (f.load_lt t)] at hsum
    change (∑ i : Fin N, fixedPointVal n m (fun b => σ (.power i t b))) = f.inst.load t
    simp_rw [fixedPointVal_eq_div]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← hsum, f.load_eq t]
  -- 3. Min up / down times eq:UC-4, eq:UC-5
  have hup : MinUpTimeConstraint f.inst s.toUCSchedule :=
    (eval_minUpTimeCNF_iff σ f.inst UCFullVar.status _).mp htempC.1
  have hdown : MinDownTimeConstraint f.inst s.toUCSchedule :=
    (eval_minDownTimeCNF_iff σ f.inst UCFullVar.status _).mp htempC.2
  -- 4. Spinning reserve eq:UC-6
  have hres : SpinningReserveConstraint f.inst s.toUCSchedule := by
    intro t
    rw [CNF.eval_flatMap_eq_true_iff] at hresC
    have ht := hresC t (List.mem_finRange _)
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_finRange, forall_true_left, eval_muxConstZeroCNF_iff, eval_fixBitsCNF_iff,
      eval_compareLeCNFOn_iff] at ht
    rcases ht with ⟨⟨⟨hmux, hsumC⟩, hfix⟩, ⟨_, hle⟩⟩
    have hsum := eval_sumVecCNF_sound hsumC
    have hfixEq : (fun b => σ (.resComp t (.x b))) = bitsOfNat (n + m) (f.reserveCode t) :=
      funext hfix
    rw [hfixEq, fixedPointNat_bitsOfNat (f.reserve_lt t), hsum] at hle
    have htermEq : ∀ i : Fin N,
        (fixedPointNat (fun b => σ (.resTerm t i b)) : ℝ) / (2 : ℝ) ^ m =
          boolVal (s.status i t) * (f.inst.unit i).pMax := by
      intro i
      rw [f.pMax_eq i]
      cases hs : s.status i t
      · change σ (.status i t) = false at hs
        have h0 : fixedPointNat (fun b => σ (.resTerm t i b)) = 0 := by
          rw [fixedPointNat_eq_zero_iff]
          intro b
          simpa [hs] using hmux i b
        simp [h0]
      · change σ (.status i t) = true at hs
        have hbits : (fun b => σ (.resTerm t i b)) = bitsOfNat (n + m) (f.pMaxCode i) := by
          funext b
          simpa [hs] using hmux i b
        rw [hbits, fixedPointNat_bitsOfNat (pMaxCode_lt f i)]
        simp
    rw [f.reserve_eq t]
    have hleR : ((f.reserveCode t : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
        ((∑ i : Fin N, fixedPointNat (fun b => σ (.resTerm t i b)) : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
    rw [Nat.cast_sum, Finset.sum_div] at hleR
    have hsumR :
        (∑ i : Fin N, (fixedPointNat (fun b => σ (.resTerm t i b)) : ℝ) / (2 : ℝ) ^ m) =
          ∑ i : Fin N, boolVal (s.status i t) * (f.inst.unit i).pMax :=
      Finset.sum_congr rfl fun i _ => htermEq i
    rwa [hsumR] at hleR
  -- 5. Objective value matches standardObjective
  have hobj :
      standardObjective f.inst s.toUCSchedule =
        fixedPointVal nObj (3 * m) (fun b => σ (classicalUCObjBits b)) := by
    have htot := eval_sumVecCNF_sound htotC
    rw [CNF.eval_flatMap_eq_true_iff] at hcellC
    have hunit : ∀ i : Fin N,
        fixedPointNat (fun b => σ (.unitAcc i ⟨T, Nat.lt_succ_self T⟩ b)) =
          ∑ t : Fin T,
            ((if s.status i t then f.aCode i else 0) +
              f.bCode i * fixedPointNat (s.powerBits i t) +
              f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) +
              (if isStartupTransition s.status i t = true then
                if decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
                    prevOfflineDuration f.inst s.status i t) = true then
                  f.cColdCode i
                else f.cHotCode i
              else 0)) := by
      intro i
      have hi := hcellC i (List.mem_finRange _)
      rw [CNF.eval_append, Bool.and_eq_true] at hi
      rw [eval_sumVecCNF_sound hi.2]
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hi.1 t (List.mem_finRange _)
      simp only [CNF.eval_append, Bool.and_eq_true] at ht
      rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpad, hsqx⟩, hsqy⟩, hsqMul⟩, hbx⟩, hby⟩, hbMul⟩,
        hcx⟩, hcy⟩, hcMul⟩, haTerm⟩, hcold⟩, hsc⟩, hsf⟩, hst⟩, hab⟩, habc⟩, hctot⟩
      have hpadNat :
          fixedPointNat (fun b => σ (.pPad i t b)) = fixedPointNat (s.powerBits i t) := by
        have hp := (eval_padBitsCNF_iff _ σ _ _).mp hpad
        have hfun : (fun b => σ (.pPad i t b)) =
            padBits (by have := f.widthLe; omega) (s.powerBits i t) := funext hp
        rw [hfun, fixedPointNat_padBits]
      have hsqNat :
          fixedPointNat (fun b => σ (.pSqMul i t (.acc ⟨nObj + 3 * m, Nat.lt_succ_self _⟩ b))) =
            fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t) := by
        rw [CNF.eval_relabel] at hsqMul
        have hm := eval_multiplierCNF_sound hsqMul
        simp only [Function.comp_apply] at hm
        rw [(eval_eqBitsCNF_iff σ _ _).mp hsqx, (eval_eqBitsCNF_iff σ _ _).mp hsqy, hpadNat] at hm
        exact hm
      have hbNat :
          fixedPointNat (fun b => σ (.bMul i t (.acc ⟨nObj + 3 * m, Nat.lt_succ_self _⟩ b))) =
            f.bCode i * fixedPointNat (s.powerBits i t) := by
        rw [CNF.eval_relabel] at hbMul
        have hm := eval_multiplierCNF_sound hbMul
        simp only [Function.comp_apply] at hm
        have hxf : (fun b => σ (.bMul i t (.x b))) = bitsOfNat (nObj + 3 * m) (f.bCode i) :=
          funext ((eval_fixBitsCNF_iff σ _ _).mp hbx)
        rw [hxf, fixedPointNat_bitsOfNat (f.bCode_lt i),
          (eval_eqBitsCNF_iff σ _ _).mp hby, hpadNat] at hm
        exact hm
      have hcNat :
          fixedPointNat (fun b => σ (.cMul i t (.acc ⟨nObj + 3 * m, Nat.lt_succ_self _⟩ b))) =
            f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) := by
        rw [CNF.eval_relabel] at hcMul
        have hm := eval_multiplierCNF_sound hcMul
        simp only [Function.comp_apply] at hm
        have hxf : (fun b => σ (.cMul i t (.x b))) = bitsOfNat (nObj + 3 * m) (f.cCode i) :=
          funext ((eval_fixBitsCNF_iff σ _ _).mp hcx)
        rw [hxf, fixedPointNat_bitsOfNat (f.cCode_lt i),
          (eval_eqBitsCNF_iff σ _ _).mp hcy, hsqNat] at hm
        exact hm
      have haBound : f.aCode i < 2 ^ (nObj + 3 * m) := by
        have hle : f.aCode i ≤
            T * (f.aCode i + f.bCode i * f.pMaxCode i +
              f.cCode i * (f.pMaxCode i * f.pMaxCode i) + max (f.cColdCode i) (f.cHotCode i)) := by
          have hT : 1 ≤ T := by have := t.isLt; omega
          have h1 : f.aCode i ≤ f.aCode i + f.bCode i * f.pMaxCode i +
              f.cCode i * (f.pMaxCode i * f.pMaxCode i) + max (f.cColdCode i) (f.cHotCode i) := by
            omega
          exact le_trans h1 (Nat.le_mul_of_pos_left _ hT)
        have hsumLe := Finset.single_le_sum (f := fun j : Fin N =>
            T * (f.aCode j + f.bCode j * f.pMaxCode j +
              f.cCode j * (f.pMaxCode j * f.pMaxCode j) + max (f.cColdCode j) (f.cHotCode j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact lt_of_le_of_lt (le_trans hle hsumLe) f.objSum_lt
      have hcoldBound : f.cColdCode i < 2 ^ (nObj + 3 * m) := by
        have hT : 1 ≤ T := by have := t.isLt; omega
        have h1 : f.cColdCode i ≤ f.aCode i + f.bCode i * f.pMaxCode i +
            f.cCode i * (f.pMaxCode i * f.pMaxCode i) + max (f.cColdCode i) (f.cHotCode i) := by
          have := le_max_left (f.cColdCode i) (f.cHotCode i); omega
        have hle := le_trans h1 (Nat.le_mul_of_pos_left _ hT)
        have hsumLe := Finset.single_le_sum (f := fun j : Fin N =>
            T * (f.aCode j + f.bCode j * f.pMaxCode j +
              f.cCode j * (f.pMaxCode j * f.pMaxCode j) + max (f.cColdCode j) (f.cHotCode j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact lt_of_le_of_lt (le_trans hle hsumLe) f.objSum_lt
      have hhotBound : f.cHotCode i < 2 ^ (nObj + 3 * m) := by
        have hT : 1 ≤ T := by have := t.isLt; omega
        have h1 : f.cHotCode i ≤ f.aCode i + f.bCode i * f.pMaxCode i +
            f.cCode i * (f.pMaxCode i * f.pMaxCode i) + max (f.cColdCode i) (f.cHotCode i) := by
          have := le_max_right (f.cColdCode i) (f.cHotCode i); omega
        have hle := le_trans h1 (Nat.le_mul_of_pos_left _ hT)
        have hsumLe := Finset.single_le_sum (f := fun j : Fin N =>
            T * (f.aCode j + f.bCode j * f.pMaxCode j +
              f.cCode j * (f.pMaxCode j * f.pMaxCode j) + max (f.cColdCode j) (f.cHotCode j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact lt_of_le_of_lt (le_trans hle hsumLe) f.objSum_lt
      have haNat : fixedPointNat (fun b => σ (.aTerm i t b)) =
          if s.status i t then f.aCode i else 0 := by
        have hmux := (eval_muxConstZeroCNF_iff σ _ _ _).mp haTerm
        cases hs : s.status i t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change σ (.status i t) = false at hs
          rw [fixedPointNat_eq_zero_iff]
          intro b; simpa [hs] using hmux b
        · simp only [↓reduceIte]
          change σ (.status i t) = true at hs
          have hfun : (fun b => σ (.aTerm i t b)) = bitsOfNat (nObj + 3 * m) (f.aCode i) :=
            funext fun b => by simpa [hs] using hmux b
          rw [hfun, fixedPointNat_bitsOfNat haBound]
      have hcoldEq : σ (.coldFlag i t) =
          decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
            prevOfflineDuration f.inst s.status i t) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        dsimp only [s, decodeFixedPointUC]
        exact (eval_unitColdFlagCNF_iff f σ i t).mp hcold
      have hscNat : fixedPointNat (fun b => σ (.startCost i t b)) =
          if σ (.coldFlag i t) then f.cColdCode i else f.cHotCode i := by
        have hmux := (eval_muxConstTwoCNF_iff σ _ _ _ _).mp hsc
        cases hcf : σ (.coldFlag i t)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfun : (fun b => σ (.startCost i t b)) = bitsOfNat (nObj + 3 * m) (f.cHotCode i) :=
            funext fun b => by simpa [hcf] using hmux b
          rw [hfun, fixedPointNat_bitsOfNat hhotBound]
        · simp only [↓reduceIte]
          have hfun : (fun b => σ (.startCost i t b)) = bitsOfNat (nObj + 3 * m) (f.cColdCode i) :=
            funext fun b => by simpa [hcf] using hmux b
          rw [hfun, fixedPointNat_bitsOfNat hcoldBound]
      have hstNat : fixedPointNat (fun b => σ (.startTerm i t b)) =
          if isStartupTransition s.status i t = true then
            if σ (.coldFlag i t) then f.cColdCode i else f.cHotCode i
          else 0 := by
        rw [fixedPointNat_of_eval_muxZeroCNF hst, (eval_unitStartFlagCNF_iff f σ i t).mp hsf,
          hscNat]
        rfl
      have htotCell := fixedPointNat_of_eval_addExactCNF hctot
      have habcCell := fixedPointNat_of_eval_addExactCNF habc
      have habCell := fixedPointNat_of_eval_addExactCNF hab
      rw [← htotCell, ← habcCell, ← habCell, haNat, hbNat, hcNat, hstNat, hcoldEq]
    rw [fixedPointVal_eq_div]
    change standardObjective f.inst s.toUCSchedule =
      (fixedPointNat (fun b => σ (.objAcc ⟨N, Nat.lt_succ_self N⟩ b)) : ℝ) / (2 : ℝ) ^ (3 * m)
    rw [htot]
    simp_rw [hunit]
    rw [Nat.cast_sum, Finset.sum_div, standardObjective_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => (cellCostNat_eq_real f s i t).symm
  exact ⟨⟨hcap, hload, hup, hdown, hres⟩, hobj⟩

/-- Completeness of `classicalUCCNF`: every classically feasible fixed-point schedule lifts to a
satisfying assignment of `classicalUCCNF`. -/
theorem classicalUCCNF_complete {N T n m nObj : ℕ} (f : FixedPointUCInstance N T n m nObj)
    (s : FixedPointUCSchedule N T n m)
    (hfeas : ClassicalUCFeasible f.inst s.toUCSchedule) :
    ∃ σ : UCFullVar N T n m nObj → Bool,
      (classicalUCCNF f).eval σ = true ∧ decodeFixedPointUC σ = s := by
  let L := n + m
  let LObj := nObj + 3 * m
  have hL : L ≤ LObj := by have := f.widthLe; omega
  have hpLeMax : ∀ i t, fixedPointNat (s.powerBits i t) ≤ f.pMaxCode i := by
    intro i t
    have hhi := (hfeas.capacity i t).2
    simp only [FixedPointUCSchedule.toUCSchedule, fixedPointVal_eq_div, f.pMax_eq i] at hhi
    cases hs : s.status i t
    · simp only [hs, boolVal_false, mul_zero] at hhi
      have h0 : (fixedPointNat (s.powerBits i t) : ℝ) ≤ 0 := by
        have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rwa [div_le_iff₀ hm, zero_mul] at hhi
      have : fixedPointNat (s.powerBits i t) = 0 := by
        exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      omega
    · simp only [hs, boolVal_true, mul_one] at hhi
      have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_div_iff_of_pos_right hm] at hhi
      exact_mod_cast hhi
  let pMaxBits : Fin N → Fin L → Bool := fun i => bitsOfNat L (f.pMaxCode i)
  let loadAccBits : Fin T → Fin (N + 1) → Fin L → Bool := fun t r =>
    bitsOfNat L (finPrefixSum (fun i => fixedPointNat (s.powerBits i t)) r.val
      (Nat.lt_succ_iff.mp r.isLt))
  let resTermBits : Fin T → Fin N → Fin L → Bool := fun t i b => s.status i t && pMaxBits i b
  let resAccBits : Fin T → Fin (N + 1) → Fin L → Bool := fun t r =>
    bitsOfNat L (finPrefixSum (fun i => fixedPointNat (resTermBits t i)) r.val
      (Nat.lt_succ_iff.mp r.isLt))
  let pPadBits : Fin N → Fin T → Fin LObj → Bool := fun i t => padBits hL (s.powerBits i t)
  have hpSqLt :
      ∀ i t, fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t) < 2 ^ LObj := by
    intro i t
    exact lt_of_le_of_lt (Nat.mul_le_mul (hpLeMax i t) (hpLeMax i t)) (f.pMaxSq_lt i)
  let pSqBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t))
  let cellNat : Fin N → Fin T → ℕ := fun i t =>
    (if s.status i t then f.aCode i else 0) +
    f.bCode i * fixedPointNat (s.powerBits i t) +
    f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) +
    (if isStartupTransition s.status i t = true then
      if decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
          prevOfflineDuration f.inst s.status i t) = true then f.cColdCode i else f.cHotCode i
    else 0)
  have hcellBound : ∀ i t,
      cellNat i t ≤
        f.aCode i + f.bCode i * f.pMaxCode i + f.cCode i * (f.pMaxCode i * f.pMaxCode i) +
          max (f.cColdCode i) (f.cHotCode i) := by
    intro i t
    dsimp only [cellNat]
    have h1 : (if s.status i t then f.aCode i else 0) ≤ f.aCode i := by split_ifs <;> omega
    have h2 : f.bCode i * fixedPointNat (s.powerBits i t) ≤ f.bCode i * f.pMaxCode i :=
      Nat.mul_le_mul_left _ (hpLeMax i t)
    have h3 : f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) ≤
        f.cCode i * (f.pMaxCode i * f.pMaxCode i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (hpLeMax i t) (hpLeMax i t))
    have h4 : (if isStartupTransition s.status i t = true then
          if decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
              prevOfflineDuration f.inst s.status i t) = true then
            f.cColdCode i
          else f.cHotCode i
        else 0) ≤ max (f.cColdCode i) (f.cHotCode i) := by
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact Nat.zero_le _
    omega
  have htotObjBound : (∑ i : Fin N, ∑ t : Fin T, cellNat i t) < 2 ^ LObj := by
    refine lt_of_le_of_lt ?_ f.objSum_lt
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (∑ t : Fin T, cellNat i t) ≤ ∑ _t : Fin T,
          (f.aCode i + f.bCode i * f.pMaxCode i +
            f.cCode i * (f.pMaxCode i * f.pMaxCode i) + max (f.cColdCode i) (f.cHotCode i)) :=
        Finset.sum_le_sum fun t _ => hcellBound i t
      _ = T * _ := by simp
  have hunitBound : ∀ i : Fin N, (∑ t : Fin T, cellNat i t) < 2 ^ LObj := fun i =>
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j : Fin N => ∑ t : Fin T, cellNat j t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) htotObjBound
  have hcellLt : ∀ i t, cellNat i t < 2 ^ LObj := fun i t =>
    lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
      (hunitBound i)
  -- Pick canonical capacity and multiplier models
  have hcapEx : ∀ i t, ∃ τ : CapVar L → Bool,
      τ .status = s.status i t ∧ (∀ b, τ (.power b) = s.powerBits i t b) ∧
      (capacityConstraintCNF (bitsOfNat L (f.pMinCode i))
        (bitsOfNat L (f.pMaxCode i))).eval τ = true := by
    intro i t
    rw [satisfiable_capacityConstraintCNF_iff n m]
    have hpMin : fixedPointVal n m (bitsOfNat L (f.pMinCode i)) = (f.inst.unit i).pMin := by
      rw [fixedPointVal_eq_div, fixedPointNat_bitsOfNat (f.pMin_lt i), f.pMin_eq i]
    have hpMax : fixedPointVal n m (bitsOfNat L (f.pMaxCode i)) = (f.inst.unit i).pMax := by
      rw [fixedPointVal_eq_div, fixedPointNat_bitsOfNat (pMaxCode_lt f i), f.pMax_eq i]
    rw [hpMin, hpMax]
    exact hfeas.capacity i t
  have hpSqEx : ∀ i t, ∃ τ : MulVar LObj → Bool,
      (∀ b, τ (.x b) = pPadBits i t b) ∧ (∀ b, τ (.y b) = pPadBits i t b) ∧
      (∀ b, τ (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b) = pSqBits i t b) ∧
      (multiplierCNF LObj).eval τ = true := by
    intro i t
    rw [satisfiable_multiplierCNF_iff, fixedPointNat_padBits,
      fixedPointNat_bitsOfNat (hpSqLt i t)]
  have hbEx : ∀ i t, ∃ τ : MulVar LObj → Bool,
      (∀ b, τ (.x b) = bitsOfNat LObj (f.bCode i) b) ∧ (∀ b, τ (.y b) = pPadBits i t b) ∧
      (∀ b, τ (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b) =
        bitsOfNat LObj (f.bCode i * fixedPointNat (s.powerBits i t)) b) ∧
      (multiplierCNF LObj).eval τ = true := by
    intro i t
    have hblt : f.bCode i * fixedPointNat (s.powerBits i t) < 2 ^ LObj :=
      lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
    rw [satisfiable_multiplierCNF_iff, fixedPointNat_bitsOfNat (f.bCode_lt i),
      fixedPointNat_padBits, fixedPointNat_bitsOfNat hblt]
  have hcEx : ∀ i t, ∃ τ : MulVar LObj → Bool,
      (∀ b, τ (.x b) = bitsOfNat LObj (f.cCode i) b) ∧ (∀ b, τ (.y b) = pSqBits i t b) ∧
      (∀ b, τ (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b) =
        bitsOfNat LObj
          (f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t))) b) ∧
      (multiplierCNF LObj).eval τ = true := by
    intro i t
    have hclt : f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) <
        2 ^ LObj := lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
    rw [satisfiable_multiplierCNF_iff, fixedPointNat_bitsOfNat (f.cCode_lt i),
      fixedPointNat_bitsOfNat (hpSqLt i t), fixedPointNat_bitsOfNat hclt]
  let aBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj (if s.status i t then f.aCode i else 0)
  let bBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj (f.bCode i * fixedPointNat (s.powerBits i t))
  let cBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj
      (f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)))
  let isCold : Fin N → Fin T → Bool := fun i t =>
    decide ((f.inst.unit i).hOff + (f.inst.unit i).tCold ≤
      prevOfflineDuration f.inst s.status i t)
  let isStart : Fin N → Fin T → Bool := fun i t =>
    isStartupTransition s.status i t
  let startCostBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => if isCold i t then bitsOfNat LObj (f.cColdCode i) else bitsOfNat LObj (f.cHotCode i)
  let startTermBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t b => isStart i t && startCostBits i t b
  let abBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj
      ((if s.status i t then f.aCode i else 0) + f.bCode i * fixedPointNat (s.powerBits i t))
  let abcBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj
      ((if s.status i t then f.aCode i else 0) + f.bCode i * fixedPointNat (s.powerBits i t) +
        f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)))
  let cellTotBits : Fin N → Fin T → Fin LObj → Bool :=
    fun i t => bitsOfNat LObj (cellNat i t)
  let unitAccBits : Fin N → Fin (T + 1) → Fin LObj → Bool :=
    fun i r => bitsOfNat LObj (finPrefixSum (cellNat i) r.val (Nat.lt_succ_iff.mp r.isLt))
  let objAccBits : Fin (N + 1) → Fin LObj → Bool :=
    fun r => bitsOfNat LObj
      (finPrefixSum (fun i => ∑ t : Fin T, cellNat i t) r.val (Nat.lt_succ_iff.mp r.isLt))
  classical
  let σ : UCFullVar N T n m nObj → Bool := fun
    | .status i t => s.status i t
    | .power i t b => s.powerBits i t b
    | .capAux i t false cv => (hcapEx i t).choose (.lowAux cv)
    | .capAux i t true cv => (hcapEx i t).choose (.highAux cv)
    | .loadAcc t i b => loadAccBits t i b
    | .loadCarry t i b => rippleAdderCarries (loadAccBits t i.castSucc) (s.powerBits i t) false b
    | .resTerm t i b => resTermBits t i b
    | .resAcc t i b => resAccBits t i b
    | .resCarry t i b => rippleAdderCarries (resAccBits t i.castSucc) (resTermBits t i) false b
    | .resComp t (.x b) => bitsOfNat L (f.reserveCode t) b
    | .resComp t (.y b) => resAccBits t ⟨N, Nat.lt_succ_self N⟩ b
    | .resComp t (.t b) =>
        canonT (bitsOfNat L (f.reserveCode t)) (resAccBits t ⟨N, Nat.lt_succ_self N⟩) b
    | .resComp t (.e b) =>
        canonE (bitsOfNat L (f.reserveCode t)) (resAccBits t ⟨N, Nat.lt_succ_self N⟩) b
    | .pPad i t b => pPadBits i t b
    | .pSqMul i t mv => (hpSqEx i t).choose mv
    | .bMul i t mv => (hbEx i t).choose mv
    | .cMul i t mv => (hcEx i t).choose mv
    | .aTerm i t b => s.status i t && bitsOfNat LObj (f.aCode i) b
    | .coldFlag i t => isCold i t
    | .startCost i t b => startCostBits i t b
    | .startFlag i t => isStart i t
    | .startTerm i t b => startTermBits i t b
    | .cellAB i t b => abBits i t b
    | .cellABCarry i t b => rippleAdderCarries (aBits i t) (bBits i t) false b
    | .cellABC i t b => abcBits i t b
    | .cellABCCarry i t b => rippleAdderCarries (abBits i t) (cBits i t) false b
    | .cellTotal i t b => cellTotBits i t b
    | .cellTotalCarry i t b => rippleAdderCarries (abcBits i t) (startTermBits i t) false b
    | .unitAcc i t b => unitAccBits i t b
    | .unitCarry i t b => rippleAdderCarries (unitAccBits i t.castSucc) (cellTotBits i t) false b
    | .objAcc i b => objAccBits i b
    | .objCarry i b =>
        rippleAdderCarries (objAccBits i.castSucc) (unitAccBits i ⟨T, Nat.lt_succ_self T⟩) false b
  refine ⟨σ, ?_, rfl⟩
  unfold classicalUCCNF
  simp only [CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩
  · -- 1. Capacity clauses
    rw [CNF.eval_flatMap_eq_true_iff]
    intro i _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    rw [CNF.eval_relabel]
    obtain ⟨hcs, hcp, hcsat⟩ := (hcapEx i t).choose_spec
    have heq : (σ ∘ fun
          | CapVar.status => UCFullVar.status i t
          | CapVar.power b => UCFullVar.power i t b
          | CapVar.lowAux cv => UCFullVar.capAux i t false cv
          | CapVar.highAux cv => UCFullVar.capAux i t true cv) =
        (hcapEx i t).choose := by
      funext x
      cases x with
      | status => exact hcs.symm
      | power b => exact (hcp b).symm
      | lowAux cv => rfl
      | highAux cv => rfl
    rw [heq]
    exact hcsat
  · -- 2. Load balance clauses
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    rw [CNF.eval_append, Bool.and_eq_true, eval_fixBitsCNF_iff]
    have hsumBound : (∑ i : Fin N, fixedPointNat (s.powerBits i t)) < 2 ^ L :=
      lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hpLeMax i t) f.powerSum_lt
    have hloadNat : (∑ i : Fin N, fixedPointNat (s.powerBits i t)) = f.loadCode t := by
      have hlb := (loadBalanceConstraint_iff_sum_power hfeas.capacity).mp hfeas.loadBalance t
      simp only [FixedPointUCSchedule.toUCSchedule, fixedPointVal_eq_div, f.load_eq t] at hlb
      rw [← Finset.sum_div, ← Nat.cast_sum] at hlb
      have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
      rw [div_left_inj₀ hm] at hlb
      exact_mod_cast hlb
    refine ⟨eval_sumVecCNF_canon hsumBound (fun _ _ => rfl) (fun _ _ => rfl), fun b => ?_⟩
    change loadAccBits t ⟨N, Nat.lt_succ_self N⟩ b = bitsOfNat L (f.loadCode t) b
    simp [loadAccBits, finPrefixSum_eq_sum, hloadNat]
  · -- 3a. Min up time
    exact (eval_minUpTimeCNF_iff σ f.inst UCFullVar.status s.toUCSchedule.power).mpr hfeas.minUpTime
  · -- 3b. Min down time
    exact (eval_minDownTimeCNF_iff σ f.inst UCFullVar.status s.toUCSchedule.power).mpr
      hfeas.minDownTime
  · -- 4. Spinning reserve
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_finRange, forall_true_left, eval_muxConstZeroCNF_iff, eval_fixBitsCNF_iff,
      eval_compareLeCNFOn_iff]
    have hresTermNat : ∀ i : Fin N,
        fixedPointNat (resTermBits t i) = if s.status i t then f.pMaxCode i else 0 := by
      intro i
      cases hs : s.status i t
      · simp [resTermBits, hs]
      · have : resTermBits t i = pMaxBits i := funext fun b => by simp [resTermBits, hs]
        rw [this, fixedPointNat_bitsOfNat (pMaxCode_lt f i)]
        simp
    have hresBound : (∑ i : Fin N, fixedPointNat (resTermBits t i)) < 2 ^ L := by
      refine lt_of_le_of_lt ?_ f.powerSum_lt
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hresTermNat i]
      split <;> omega
    have hresLe : f.reserveCode t ≤ ∑ i : Fin N, fixedPointNat (resTermBits t i) := by
      have hr := hfeas.spinningReserve t
      simp only [FixedPointUCSchedule.toUCSchedule, f.reserve_eq t, f.pMax_eq] at hr
      have hsumEq :
          (∑ i : Fin N, boolVal (s.status i t) * ((f.pMaxCode i : ℝ) / (2 : ℝ) ^ m)) =
            ((∑ i : Fin N, fixedPointNat (resTermBits t i) : ℕ) : ℝ) / (2 : ℝ) ^ m := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hresTermNat i]
        cases s.status i t <;> simp
      rw [hsumEq] at hr
      have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_div_iff_of_pos_right hm] at hr
      exact_mod_cast hr
    refine ⟨⟨⟨fun _ _ => rfl,
      eval_sumVecCNF_canon hresBound (fun _ _ => rfl) (fun _ _ => rfl)⟩,
      fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
    change fixedPointNat (bitsOfNat L (f.reserveCode t)) ≤
      fixedPointNat (resAccBits t ⟨N, Nat.lt_succ_self N⟩)
    rw [fixedPointNat_bitsOfNat (f.reserve_lt t)]
    simp only [resAccBits, finPrefixSum_eq_sum]
    rw [fixedPointNat_bitsOfNat hresBound]
    exact hresLe
  · -- 5a. Per-unit objective cells and time-sum
    rw [CNF.eval_flatMap_eq_true_iff]
    intro i _
    rw [CNF.eval_append, Bool.and_eq_true]
    have haEq : ∀ t, (fun b => σ (.aTerm i t b)) = aBits i t := by
      intro t; funext b
      cases hs : s.status i t
      · dsimp only [σ, aBits]
        rw [hs]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h0 : bitsOfNat LObj 0 b = false :=
          (fixedPointNat_eq_zero_iff (bitsOfNat LObj 0)).mp
            (fixedPointNat_bitsOfNat (Nat.two_pow_pos LObj)) b
        exact h0.symm
      · simp [σ, aBits, hs]
    refine ⟨?_, ?_⟩
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro t _
      simp only [CNF.eval_append, Bool.and_eq_true]
      obtain ⟨hsqx, hsqy, hsqp, hsqSat⟩ := (hpSqEx i t).choose_spec
      obtain ⟨hbx, hby, hbp, hbSat⟩ := (hbEx i t).choose_spec
      obtain ⟨hcx, hcy, hcp, hcSat⟩ := (hcEx i t).choose_spec
      have haLt : (if s.status i t then f.aCode i else 0) < 2 ^ LObj :=
        lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
      have hbLt : f.bCode i * fixedPointNat (s.powerBits i t) < 2 ^ LObj :=
        lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
      have hcLt : f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) <
          2 ^ LObj := lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
      have habLt :
          (if s.status i t then f.aCode i else 0) + f.bCode i * fixedPointNat (s.powerBits i t) <
            2 ^ LObj := lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
      have habcLt :
          (if s.status i t then f.aCode i else 0) + f.bCode i * fixedPointNat (s.powerBits i t) +
            f.cCode i * (fixedPointNat (s.powerBits i t) * fixedPointNat (s.powerBits i t)) <
            2 ^ LObj := lt_of_le_of_lt (by dsimp [cellNat]; omega) (hcellLt i t)
      have hscLt : (if isCold i t then f.cColdCode i else f.cHotCode i) < 2 ^ LObj := by
        have hT : 1 ≤ T := by have := t.isLt; omega
        have h1 : (if isCold i t then f.cColdCode i else f.cHotCode i) ≤
            max (f.cColdCode i) (f.cHotCode i) := by
          split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h2 : max (f.cColdCode i) (f.cHotCode i) ≤
            f.aCode i + f.bCode i * f.pMaxCode i +
              f.cCode i * (f.pMaxCode i * f.pMaxCode i) + max (f.cColdCode i) (f.cHotCode i) := by
          omega
        have h3 := le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_left _ hT)
        have h4 := Finset.single_le_sum (f := fun j : Fin N =>
            T * (f.aCode j + f.bCode j * f.pMaxCode j +
              f.cCode j * (f.pMaxCode j * f.pMaxCode j) + max (f.cColdCode j) (f.cHotCode j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact lt_of_le_of_lt (le_trans h3 h4) f.objSum_lt
      have hstNat : fixedPointNat (startTermBits i t) =
          if isStart i t then (if isCold i t then f.cColdCode i else f.cHotCode i) else 0 := by
        cases hst : isStart i t
        · simp [startTermBits, hst]
        · have hfun : startTermBits i t = startCostBits i t :=
            funext fun b => by simp [startTermBits, hst]
          rw [hfun]
          cases hc : isCold i t
          · simp only [startCostBits, hc, Bool.false_eq_true, ↓reduceIte]
            rw [fixedPointNat_bitsOfNat (by simpa [hc] using hscLt)]
          · simp only [startCostBits, hc, ↓reduceIte]
            rw [fixedPointNat_bitsOfNat (by simpa [hc] using hscLt)]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact (eval_padBitsCNF_iff hL σ _ _).mpr (fun _ => rfl)
      · exact (eval_eqBitsCNF_iff σ _ _).mpr (congrArg fixedPointNat (funext hsqx))
      · exact (eval_eqBitsCNF_iff σ _ _).mpr (congrArg fixedPointNat (funext hsqy))
      · rw [CNF.eval_relabel]; exact hsqSat
      · exact (eval_fixBitsCNF_iff σ _ _).mpr hbx
      · exact (eval_eqBitsCNF_iff σ _ _).mpr (congrArg fixedPointNat (funext hby))
      · rw [CNF.eval_relabel]; exact hbSat
      · exact (eval_fixBitsCNF_iff σ _ _).mpr hcx
      · exact (eval_eqBitsCNF_iff σ _ _).mpr
          (congrArg fixedPointNat (funext fun b => (hcy b).trans (hsqp b).symm))
      · rw [CNF.eval_relabel]; exact hcSat
      · exact (eval_muxConstZeroCNF_iff σ _ _ _).mpr (fun _ => rfl)
      · exact (eval_unitColdFlagCNF_iff f σ i t).mpr (by simp [σ, isCold])
      · exact (eval_muxConstTwoCNF_iff σ _ _ _ _).mpr fun b => by
          cases hc : isCold i t <;> simp [σ, startCostBits, hc, LObj]
      · exact (eval_unitStartFlagCNF_iff f σ i t).mpr rfl
      · exact (eval_muxZeroCNF_iff σ _ _ _).mpr (fun _ => rfl)
      · refine eval_addExactCNF_canon ?_ (fun b => ?_)
        · rw [haEq t, show (fun b => σ (.bMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b))) =
              bBits i t from funext hbp]
          change fixedPointNat (aBits i t) + fixedPointNat (bBits i t) = fixedPointNat (abBits i t)
          rw [fixedPointNat_bitsOfNat haLt, fixedPointNat_bitsOfNat hbLt,
            fixedPointNat_bitsOfNat habLt]
        · change rippleAdderCarries (aBits i t) (bBits i t) false b =
            rippleAdderCarries (fun j => σ (.aTerm i t j))
              (fun j => σ (.bMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ j))) false b
          rw [haEq t, show (fun j => σ (.bMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ j))) =
            bBits i t from funext hbp]
      · refine eval_addExactCNF_canon ?_ (fun b => ?_)
        · rw [show (fun b => σ (.cMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ b))) =
              cBits i t from funext hcp]
          change fixedPointNat (abBits i t) + fixedPointNat (cBits i t) =
            fixedPointNat (abcBits i t)
          rw [fixedPointNat_bitsOfNat habLt, fixedPointNat_bitsOfNat hcLt,
            fixedPointNat_bitsOfNat habcLt]
        · change rippleAdderCarries (abBits i t) (cBits i t) false b =
            rippleAdderCarries (abBits i t)
              (fun j => σ (.cMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ j))) false b
          rw [show (fun j => σ (.cMul i t (.acc ⟨LObj, Nat.lt_succ_self LObj⟩ j))) =
            cBits i t from funext hcp]
      · refine eval_addExactCNF_canon ?_ (fun _ => rfl)
        change fixedPointNat (abcBits i t) + fixedPointNat (startTermBits i t) =
          fixedPointNat (cellTotBits i t)
        rw [fixedPointNat_bitsOfNat habcLt, hstNat, fixedPointNat_bitsOfNat (hcellLt i t)]
    · have hcellEq : ∀ t, fixedPointNat (cellTotBits i t) = cellNat i t :=
        fun t => fixedPointNat_bitsOfNat (hcellLt i t)
      have hbound : (∑ t : Fin T, fixedPointNat (cellTotBits i t)) < 2 ^ LObj := by
        simpa [hcellEq] using hunitBound i
      refine eval_sumVecCNF_canon hbound (fun r b => ?_) (fun _ _ => rfl)
      change unitAccBits i r b = bitsOfNat LObj
        (finPrefixSum (fun t => fixedPointNat (cellTotBits i t)) r.val
          (Nat.lt_succ_iff.mp r.isLt)) b
      have hfeq : (fun t => fixedPointNat (cellTotBits i t)) = cellNat i := funext hcellEq
      rw [hfeq]
  · -- 5b. Total objective summation across units
    have hunitEq : ∀ i : Fin N,
        fixedPointNat (unitAccBits i ⟨T, Nat.lt_succ_self T⟩) = ∑ t : Fin T, cellNat i t := by
      intro i
      simp only [unitAccBits, finPrefixSum_eq_sum]
      exact fixedPointNat_bitsOfNat (hunitBound i)
    have hbound :
        (∑ i : Fin N, fixedPointNat (unitAccBits i ⟨T, Nat.lt_succ_self T⟩)) < 2 ^ LObj := by
      have hfeq : (fun i => fixedPointNat (unitAccBits i ⟨T, Nat.lt_succ_self T⟩)) =
          (fun i => ∑ t : Fin T, cellNat i t) := funext hunitEq
      rw [hfeq]
      exact htotObjBound
    refine eval_sumVecCNF_canon hbound (fun r b => ?_) (fun _ _ => rfl)
    change objAccBits r b = bitsOfNat LObj
      (finPrefixSum (fun i => fixedPointNat (unitAccBits i ⟨T, Nat.lt_succ_self T⟩)) r.val
        (Nat.lt_succ_iff.mp r.isLt)) b
    have hfeq : (fun i => fixedPointNat (unitAccBits i ⟨T, Nat.lt_succ_self T⟩)) =
        (fun i => ∑ t : Fin T, cellNat i t) := funext hunitEq
    rw [hfeq]

/-- **Concrete Classical UC SAT Reduction**: packages `classicalUCCNF` into `SATOptReduction` for
classical UC feasibility (`eq:UC-2`–`eq:UC-6`) and `standardObjective` (`eq:UC-7`). -/
@[expose] noncomputable def classicalUCReduction {N T n m nObj : ℕ}
    (f : FixedPointUCInstance N T n m nObj) :
    SATOptReduction (FixedPointUCSchedule N T n m) nObj (3 * m)
      (fun s => ClassicalUCFeasible f.inst s.toUCSchedule)
      (fun s => standardObjective f.inst s.toUCSchedule) where
  Var := UCFullVar N T n m nObj
  cnf := classicalUCCNF f
  objBits := classicalUCObjBits
  decode := decodeFixedPointUC
  sound := classicalUCCNF_sound f
  complete := classicalUCCNF_complete f

/-- **End-to-End Classical UC Optimality via Algorithm 1** (`main.tex:176-180, 363, 527`):
applying Algorithm 1 (`linearSearchOpt`) with any sound-and-complete SAT solver to
`classicalUCCNF f` returns `none` iff no fixed-point schedule is classically feasible, and
otherwise returns a globally optimal fixed-point Classical UC schedule minimizing
`standardObjective`. -/
theorem classicalUC_solved_by_algorithm1 {N T n m nObj : ℕ}
    (f : FixedPointUCInstance N T n m nObj)
    {solve : CNF (SearchVar (UCFullVar N T n m nObj) (nObj + 3 * m)) →
      Option (SearchVar (UCFullVar N T n m nObj) (nObj + 3 * m) → Bool)}
    (hsolve : IsSoundCompleteSolver solve) :
    (linearSearchOpt solve classicalUCObjBits (classicalUCCNF f) = none ↔
      ¬ ∃ s : FixedPointUCSchedule N T n m, ClassicalUCFeasible f.inst s.toUCSchedule) ∧
    ((∃ s : FixedPointUCSchedule N T n m, ClassicalUCFeasible f.inst s.toUCSchedule) →
      ∃ σ_opt : UCFullVar N T n m nObj → Bool,
        linearSearchOpt solve classicalUCObjBits (classicalUCCNF f) = some σ_opt ∧
        ClassicalUCFeasible f.inst (decodeFixedPointUC σ_opt).toUCSchedule ∧
        ∀ s : FixedPointUCSchedule N T n m, ClassicalUCFeasible f.inst s.toUCSchedule →
          standardObjective f.inst (decodeFixedPointUC σ_opt).toUCSchedule ≤
            standardObjective f.inst s.toUCSchedule) :=
  decoupled_solve_optimality (classicalUCReduction f) hsolve

end Papers.arxiv_2604_16489
