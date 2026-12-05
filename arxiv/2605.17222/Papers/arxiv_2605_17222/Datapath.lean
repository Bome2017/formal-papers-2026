module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
   and Hardware Accelerator", arXiv:2605.17222, https://arxiv.org/abs/2605.17222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17222.BSGS
public import Papers.arxiv_2605_17222.Complexity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Memory-Optimized Six-Phase HE-LT Datapath and Off-Chip / On-Chip Memory Analysis

This module formalizes Section IV (Tables II–III, lines 363–562) of Sajjad Akherati and
Xinmiao Zhang, *Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS
Homomorphic Encryption and Hardware Accelerator* (`arXiv:2605.17222`,
`main.tex`):

- Explicit 6-phase datapath pipeline (`sixPhaseEval`) partitioning Algorithm 2 into Phases 1–6
  and proof of exact functional equivalence to `thBsgsEval` (`sixPhase_eq_thBsgs`).
- Phase round counts (Phase 1 line 380, Phase 3 line 420) and exact work-item coverage bounds.
- Table III off-chip memory access and peak on-chip memory requirement formulas for all 6 phases
  in terms of limb counts (with `m₂` repaired in Phase 2 line 454, plus a compiling counterexample
  on Set-B documenting the literal `m₁` typo).
- Structural memory theorems:
  - Total off-chip switching-key traffic equals `2 β (n'₁ + n'₂ + n'₃ - 3) (L + 1 + α)` (each
    switching key is read from off-chip memory **exactly once** across all six phases).
  - Total off-chip LT-matrix traffic equals `n (L + 1 + α)` (each diagonal limb is read once).
  - Off-chip memory access is antitone in `m₂, m₃, m₅, m₆` (formally proving lines 420 & 542),
    while peak on-chip memory is monotone in the parallelism parameters (formalizing the
    on-chip vs. off-chip trade-off of lines 559–561).
-/

public section

namespace Papers.arxiv_2605_17222

/-! ### Six-Phase Partitioned Execution Equivalence (Section IV, lines 366–547) -/

/-- Six-phase partitioned execution of Algorithm 2 (Section IV, lines 366–547):
- Phase 1 (Lines 1–5): produces `(a_i, b_i)` for `0 ≤ i < n'₁`.
- Phase 2 (Lines 6–7): produces `d_i = Decompose(ModDown(b_i))` for `0 ≤ i < n'₁`.
- Phase 3 (Lines 8–11): produces `(a_{n'₁ j + i}, b_{n'₁ j + i})` for `0 ≤ i < n'₁, 0 ≤ j < n'₂`.
- Phase 4 (Lines 12–14): produces `(u_{0,k}, u_{1,k})` for `0 ≤ k < n'₃`.
- Phase 5 (Lines 15–18): accumulates `(c_0, c_1)` across `0 ≤ k < n'₃`.
- Phase 6 (Line 19): applies final `ModDown` to `(c_0, c_1)`. -/
public noncomputable def sixPhaseEval {N α L β : ℕ} (ctx : CKKSLTRingCtx N α L β)
    (n'₁ n'₂ n'₃ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)) :=
  let p1 := fun i ↦ ctx.thPhase1 ct' swkInner i
  let p2 := fun i ↦ if i = 0 then ctx.decomp ct'.c1
    else ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q (p1 i).c1)
  let p3 := fun i j ↦
    if j = 0 then p1 i
    else hoistedKeySwitch (ctx.phiPQ ((n'₁ * j : ℕ) : ℤ)) (p1 i).c0 (p2 i)
      ((swkMid j).hoist (ctx.phiPQ ((n'₁ * j : ℕ) : ℤ)))
  let p4 := fun k ↦
    Ciphertext.sum (Finset.range n'₂) fun j ↦
      Ciphertext.sum (Finset.range n'₁) fun i ↦
        (p3 i j).ptMul
          (ctx.liftPQ (ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i))))
  let p5 :=
    Ciphertext.sum (Finset.range n'₃) fun k ↦
      if k = 0 then p4 k
      else hoistedKeySwitch (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ)) (p4 k).c0
        (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q (p4 k).c1))
        ((swkOuter k).hoist (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ)))
  ⟨modDownPoly N ctx.hN ctx.P ctx.Q p5.c0, modDownPoly N ctx.hN ctx.P ctx.Q p5.c1⟩

/-- **Six-Phase Partition Equivalence Theorem** (Section IV, lines 366–547):
partitioning Algorithm 2 into Phases 1–6 produces the exact same output ciphertext
as Algorithm 2 (`thBsgsEval`). -/
theorem sixPhase_eq_thBsgs {N α L β : ℕ} (ctx : CKKSLTRingCtx N α L β)
    (n'₁ n'₂ n'₃ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    sixPhaseEval ctx n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f =
      ctx.thBsgsEval n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f := by
  unfold sixPhaseEval
  rw [ctx.thBsgsEval_eq, ctx.thBsgsPreModDown_eq]
  simp only [ctx.thPhase4_eq, ctx.thPhase3_eq, ctx.thPhase2Decomp_eq]

/-! ### Ceiling-Division Round Counts (Section IV, lines 380, 420) -/

/-- Exact integer ceiling division `⌈a / b⌉` for natural numbers (`b > 0`). -/
public def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `b * ⌈a / b⌉ ≥ a` whenever `b > 0` (scheduling rounds cover all `a` work items). -/
theorem mul_ceilDiv_ge {a b : ℕ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

/-- Phase 1 iteration count `⌈(L + 1 + α) / l₁⌉ * ⌈(n'₁ - 1) / m₁⌉` (Section IV, line 380,
with `n₁` repaired to `n'₁`). -/
public def phase1Rounds (n'₁ L α m₁ l₁ : ℕ) : ℕ :=
  ceilDiv (limbsPQ L α) l₁ * ceilDiv (n'₁ - 1) m₁

/-- Phase 3 iteration count `⌈n'₁ / m₄⌉ * ⌈(n'₂ - 1) / m₃⌉ * ⌈(L + 1 + α) / l₃⌉`
(Section IV, line 420). -/
public def phase3Rounds (n'₁ n'₂ L α m₃ m₄ l₃ : ℕ) : ℕ :=
  ceilDiv n'₁ m₄ * ceilDiv (n'₂ - 1) m₃ * ceilDiv (limbsPQ L α) l₃

/-- Phase 1 round coverage: processing `m₁ * l₁` key-limb items per round over `phase1Rounds`
rounds covers all `(n'₁ - 1) * (L + 1 + α)` key-limb pairs. -/
theorem phase1Rounds_covers {n'₁ L α m₁ l₁ : ℕ} (hm₁ : 0 < m₁) (hl₁ : 0 < l₁) :
    (n'₁ - 1) * limbsPQ L α ≤ m₁ * l₁ * phase1Rounds n'₁ L α m₁ l₁ := by
  unfold phase1Rounds
  have h1 := mul_ceilDiv_ge (a := limbsPQ L α) hl₁
  have h2 := mul_ceilDiv_ge (a := n'₁ - 1) hm₁
  calc (n'₁ - 1) * limbsPQ L α
      ≤ (m₁ * ceilDiv (n'₁ - 1) m₁) * (l₁ * ceilDiv (limbsPQ L α) l₁) :=
        Nat.mul_le_mul h2 h1
    _ = m₁ * l₁ * (ceilDiv (limbsPQ L α) l₁ * ceilDiv (n'₁ - 1) m₁) := by ring

/-- Phase 3 round coverage: processing `m₄ * m₃ * l₃` items per round over `phase3Rounds`
rounds covers all `n'₁ * (n'₂ - 1) * (L + 1 + α)` middle-loop limb evaluations. -/
theorem phase3Rounds_covers {n'₁ n'₂ L α m₃ m₄ l₃ : ℕ}
    (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) (hl₃ : 0 < l₃) :
    n'₁ * (n'₂ - 1) * limbsPQ L α ≤ m₄ * m₃ * l₃ * phase3Rounds n'₁ n'₂ L α m₃ m₄ l₃ := by
  unfold phase3Rounds
  have h1 := mul_ceilDiv_ge (a := n'₁) hm₄
  have h2 := mul_ceilDiv_ge (a := n'₂ - 1) hm₃
  have h3 := mul_ceilDiv_ge (a := limbsPQ L α) hl₃
  calc n'₁ * (n'₂ - 1) * limbsPQ L α
      ≤ (m₄ * ceilDiv n'₁ m₄) * (m₃ * ceilDiv (n'₂ - 1) m₃) *
          (l₃ * ceilDiv (limbsPQ L α) l₃) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = m₄ * m₃ * l₃ * (ceilDiv n'₁ m₄ * ceilDiv (n'₂ - 1) m₃ * ceilDiv (limbsPQ L α) l₃) := by
        ring

/-! ### Table II Parallelism Parameters and Table III Memory Formulas (lines 388–561) -/

/-- Parallelism configuration for the six-phase memory-optimized TH-BSGS datapath
(Table II, lines 388–418). -/
@[ext]
public structure DatapathParams where
  /-- Number of switching keys processed simultaneously in Phase 1 (`m₁`). -/
  m1 : ℚ
  /-- Number of ModDown/Decompose operations performed simultaneously in Phase 2 (`m₂`). -/
  m2 : ℚ
  /-- Number of switching keys processed simultaneously in Phase 3 (`m₃`). -/
  m3 : ℚ
  /-- Number of `(A_i, D_i)` pairs processed simultaneously in Phase 3 (`m₄`). -/
  m4 : ℚ
  /-- Number of ciphertexts partially accumulated at a time in Phase 4 (`m₅`). -/
  m5 : ℚ
  /-- Number of ModDown/Decompose operations and switching keys in Phase 5 (`m₆`). -/
  m6 : ℚ
  /-- Limb-level parallelism in Phase 1 (`l₁`). -/
  l1 : ℚ
  /-- Limb-level parallelism in Phase 2 (`l₂`). -/
  l2 : ℚ
  /-- Limb-level parallelism in Phase 3 (`l₃`). -/
  l3 : ℚ
  /-- Limb-level parallelism in Phase 4 (`l₄`). -/
  l4 : ℚ
  /-- Limb-level parallelism in Phase 5 (`l₅`). -/
  l5 : ℚ

/-- Algorithmic TH-BSGS parameters for Table III memory analysis (`n = n'₁ n'₂ n'₃`). -/
@[ext]
public structure THBSGSAlgParams where
  /-- Inner baby-step factor `n'₁ ≥ 1`. -/
  n1 : ℕ
  /-- Middle baby-step factor `n'₂ ≥ 1`. -/
  n2 : ℕ
  /-- Outer giant-step factor `n'₃ ≥ 1`. -/
  n3 : ℕ
  /-- Number of RNS moduli minus one (`L + 1` limbs in `Q`). -/
  L : ℕ
  /-- Number of auxiliary RNS moduli (`α` limbs in `P`). -/
  α : ℕ
  /-- Number of RNS decomposition groups `β`. -/
  β : ℕ

/-- The six phases of the memory-optimized TH-BSGS datapath (Table III). -/
public inductive DatapathPhase where
  | phase1
  | phase2
  | phase3
  | phase4
  | phase5
  | phase6
  deriving DecidableEq

/-- Off-chip memory access for (I)NTT twiddle factors in each phase (Table III col 2,
with Phase 2's `m₁` typo repaired to `m₂`). -/
public def offChipNTT (A : THBSGSAlgParams) (D : DatapathParams) : DatapathPhase → ℚ
  | .phase1 => 2 * (limbsPQ A.L A.α : ℚ)
  | .phase2 => ((A.n1 - 1 : ℕ) : ℚ) / D.m2 * (limbsPQ A.L A.α : ℚ)
  | .phase3 => 0
  | .phase4 => (limbsPQ A.L A.α : ℚ)
  | .phase5 => (A.n3 : ℚ) / D.m6 * (limbsPQ A.L A.α : ℚ)
  | .phase6 => (limbsPQ A.L A.α : ℚ)

/-- Off-chip memory access for the LT matrix `F̂` in each phase (Table III col 3). -/
public def offChipLTMatrix (A : THBSGSAlgParams) : DatapathPhase → ℚ
  | .phase4 => ((A.n1 * A.n2 * A.n3 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ)
  | _ => 0

/-- Off-chip memory access for switching keys in each phase (Table III col 4). -/
public def offChipSwk (A : THBSGSAlgParams) : DatapathPhase → ℚ
  | .phase1 => 2 * ((A.n1 - 1 : ℕ) : ℚ) * (A.β : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase3 => 2 * ((A.n2 - 1 : ℕ) : ℚ) * (A.β : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase5 => 2 * ((A.n3 - 1 : ℕ) : ℚ) * (A.β : ℚ) * (limbsPQ A.L A.α : ℚ)
  | _ => 0

/-- Off-chip polynomial read access in each phase (Table III col 5). -/
public def offChipPolyRead (A : THBSGSAlgParams) (D : DatapathParams) : DatapathPhase → ℚ
  | .phase1 => 2 * (limbsQ A.L : ℚ)
  | .phase2 => ((A.n1 - 1 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase3 => ((A.n2 - 1 : ℕ) : ℚ) / D.m3 * (A.n1 : ℚ) * ((A.β + 1 : ℕ) : ℚ) *
      (limbsPQ A.L A.α : ℚ)
  | .phase4 => 2 * (((A.n1 * A.n2 : ℕ) : ℚ) +
      (((A.n1 * A.n2 : ℕ) : ℚ) / D.m5 - 1) * (A.n3 : ℚ)) * (limbsPQ A.L A.α : ℚ)
  | .phase5 => 2 * ((A.n3 : ℚ) + (A.n3 : ℚ) / D.m6 - 1) * (limbsPQ A.L A.α : ℚ)
  | .phase6 => 2 * (limbsPQ A.L A.α : ℚ)

/-- Off-chip polynomial write access in each phase (Table III col 6). -/
public def offChipPolyWrite (A : THBSGSAlgParams) (D : DatapathParams) : DatapathPhase → ℚ
  | .phase1 => 2 * (A.n1 : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase2 => ((A.n1 - 1 : ℕ) : ℚ) * (A.β : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase3 => 2 * ((A.n1 * A.n2 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase4 => 2 * (((A.n1 * A.n2 : ℕ) : ℚ) / D.m5) * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ)
  | .phase5 => 2 * ((A.n3 : ℚ) / D.m6) * (limbsPQ A.L A.α : ℚ)
  | .phase6 => 2 * (limbsQ A.L : ℚ)

/-- Total off-chip memory access for a given phase (sum of the five Table III columns). -/
public def phaseOffChipTotal (A : THBSGSAlgParams) (D : DatapathParams) (p : DatapathPhase) : ℚ :=
  offChipNTT A D p + offChipLTMatrix A p + offChipSwk A p +
    offChipPolyRead A D p + offChipPolyWrite A D p

/-- Peak on-chip memory requirement (in limbs) for each phase (Table III col 7). -/
public def peakOnChip (A : THBSGSAlgParams) (D : DatapathParams) : DatapathPhase → ℚ
  | .phase1 => 2 * (limbsQ A.L : ℚ) + ((A.β + 4 : ℕ) : ℚ) * D.l1 +
      ((4 * A.β + 6 : ℕ) : ℚ) * D.m1 * D.l1
  | .phase2 => D.m2 * (2 * (limbsQ A.L : ℚ) + (A.α : ℚ) + 2 * (A.β : ℚ) * D.l2) + 2 * D.l2
  | .phase3 => 2 * D.l3 * (((A.β + 1 : ℕ) : ℚ) * D.m4 + 2 * (A.β : ℚ) * D.m3 +
      2 * D.m3 * D.m4)
  | .phase4 => 6 * D.m5 * D.l4 + 5 * D.l4
  | .phase5 => D.m6 * (limbsPQ A.L A.α : ℚ) +
      ((5 * A.β : ℚ) * D.m6 + 2 * D.m6 + 6) * D.l5 + 2 * D.l5
  | .phase6 => 2 * (limbsPQ A.L A.α : ℚ)

/-- Overall peak on-chip memory requirement: maximum over all six phases (Section IV, line 559). -/
public def overallPeakOnChip (A : THBSGSAlgParams) (D : DatapathParams) : ℚ :=
  max (peakOnChip A D .phase1)
    (max (peakOnChip A D .phase2)
      (max (peakOnChip A D .phase3)
        (max (peakOnChip A D .phase4)
          (max (peakOnChip A D .phase5) (peakOnChip A D .phase6)))))

/-! ### Structural Off-Chip Reuse & Trade-Off Theorems (Section IV) -/

/-- **Optimal Switching-Key Reuse Theorem** (Table III):
summing off-chip switching-key reads across all six phases gives exactly
`2 * β * (n'₁ + n'₂ + n'₃ - 3) * (L + 1 + α)` limbs — each of the `n'₁ + n'₂ + n'₃ - 3`
switching keys is fetched from off-chip memory **at most once** across the entire algorithm. -/
theorem total_swk_offchip_reads (A : THBSGSAlgParams) :
    offChipSwk A .phase1 + offChipSwk A .phase2 + offChipSwk A .phase3 +
      offChipSwk A .phase4 + offChipSwk A .phase5 + offChipSwk A .phase6 =
      2 * (thBsgsSwkLimbPairs A.n1 A.n2 A.n3 A.L A.α A.β : ℚ) := by
  unfold offChipSwk
  rw [thBsgsSwkLimbPairs_eq]
  push_cast
  ring

/-- **Single-Pass LT-Matrix Access Theorem** (Table III):
summing off-chip LT-matrix reads across all six phases gives exactly `n * (L + 1 + α)` limbs —
every plaintext diagonal limb is fetched from off-chip memory **exactly once**. -/
theorem total_lt_matrix_offchip_reads (A : THBSGSAlgParams) :
    offChipLTMatrix A .phase1 + offChipLTMatrix A .phase2 + offChipLTMatrix A .phase3 +
      offChipLTMatrix A .phase4 + offChipLTMatrix A .phase5 + offChipLTMatrix A .phase6 =
      ((A.n1 * A.n2 * A.n3 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ) := by
  unfold offChipLTMatrix
  ring

/-- **Phase 3 Off-Chip Memory Antitonicity in `m₃`** (Section IV, line 420):
increasing `m₃` (number of switching keys cached on-chip in Phase 3) monotonically reduces
Phase 3 off-chip memory traffic. -/
theorem phase3_offchip_antitone_m3 (A : THBSGSAlgParams) (D₁ D₂ : DatapathParams)
    (hm3_pos : 0 < D₁.m3) (hm3_le : D₁.m3 ≤ D₂.m3) :
    phaseOffChipTotal A D₂ .phase3 ≤ phaseOffChipTotal A D₁ .phase3 := by
  unfold phaseOffChipTotal offChipNTT offChipLTMatrix offChipSwk offChipPolyRead offChipPolyWrite
  have hm3_pos2 : 0 < D₂.m3 := lt_of_lt_of_le hm3_pos hm3_le
  have hinv : 1 / D₂.m3 ≤ 1 / D₁.m3 := one_div_le_one_div_of_le hm3_pos hm3_le
  have hnn : (0 : ℚ) ≤ ((A.n2 - 1 : ℕ) : ℚ) * (A.n1 : ℚ) * ((A.β + 1 : ℕ) : ℚ) *
      (limbsPQ A.L A.α : ℚ) := by positivity
  have hrew : ∀ m : ℚ,
      ((A.n2 - 1 : ℕ) : ℚ) / m * (A.n1 : ℚ) * ((A.β + 1 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ) =
      (1 / m) * (((A.n2 - 1 : ℕ) : ℚ) * (A.n1 : ℚ) * ((A.β + 1 : ℕ) : ℚ) *
        (limbsPQ A.L A.α : ℚ)) := fun m ↦ by ring
  rw [hrew D₂.m3, hrew D₁.m3]
  have hmul := mul_le_mul_of_nonneg_right hinv hnn
  linarith

/-- **Phase 4 Off-Chip Memory Antitonicity in `m₅`** (Section IV, line 542):
setting `m₅` to its maximum feasible value monotonically minimizes Phase 4 off-chip memory
traffic (reducing both reads and writes of intermediate ciphertexts `U_{0,k}, U_{1,k}`). -/
theorem phase4_offchip_antitone_m5 (A : THBSGSAlgParams) (D₁ D₂ : DatapathParams)
    (hm5_pos : 0 < D₁.m5) (hm5_le : D₁.m5 ≤ D₂.m5) :
    phaseOffChipTotal A D₂ .phase4 ≤ phaseOffChipTotal A D₁ .phase4 := by
  have hinv : 1 / D₂.m5 ≤ 1 / D₁.m5 := one_div_le_one_div_of_le hm5_pos hm5_le
  have hnn : (0 : ℚ) ≤ 4 * ((A.n1 * A.n2 : ℕ) : ℚ) * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ) := by
    positivity
  have hdiff : phaseOffChipTotal A D₁ .phase4 - phaseOffChipTotal A D₂ .phase4 =
      (1 / D₁.m5 - 1 / D₂.m5) *
        (4 * ((A.n1 * A.n2 : ℕ) : ℚ) * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ)) := by
    unfold phaseOffChipTotal offChipNTT offChipLTMatrix offChipSwk offChipPolyRead offChipPolyWrite
    ring
  have hnonneg : 0 ≤ (1 / D₁.m5 - 1 / D₂.m5) *
      (4 * ((A.n1 * A.n2 : ℕ) : ℚ) * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ)) :=
    mul_nonneg (sub_nonneg.mpr hinv) hnn
  linarith [hdiff]

/-- **Phase 5 Off-Chip Memory Antitonicity in `m₆`** (Table III):
increasing `m₆` monotonically reduces Phase 5 off-chip memory traffic. -/
theorem phase5_offchip_antitone_m6 (A : THBSGSAlgParams) (D₁ D₂ : DatapathParams)
    (hm6_pos : 0 < D₁.m6) (hm6_le : D₁.m6 ≤ D₂.m6) :
    phaseOffChipTotal A D₂ .phase5 ≤ phaseOffChipTotal A D₁ .phase5 := by
  have hinv : 1 / D₂.m6 ≤ 1 / D₁.m6 := one_div_le_one_div_of_le hm6_pos hm6_le
  have hnn : (0 : ℚ) ≤ 5 * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ) := by positivity
  have hdiff : phaseOffChipTotal A D₁ .phase5 - phaseOffChipTotal A D₂ .phase5 =
      (1 / D₁.m6 - 1 / D₂.m6) * (5 * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ)) := by
    unfold phaseOffChipTotal offChipNTT offChipLTMatrix offChipSwk offChipPolyRead offChipPolyWrite
    ring
  have hnonneg : 0 ≤ (1 / D₁.m6 - 1 / D₂.m6) * (5 * (A.n3 : ℚ) * (limbsPQ A.L A.α : ℚ)) :=
    mul_nonneg (sub_nonneg.mpr hinv) hnn
  linarith [hdiff]

/-- **Phase 2 Off-Chip Memory Antitonicity in `m₂`** (Table III, repaired `m₂`). -/
theorem phase2_offchip_antitone_m2 (A : THBSGSAlgParams) (D₁ D₂ : DatapathParams)
    (hm2_pos : 0 < D₁.m2) (hm2_le : D₁.m2 ≤ D₂.m2) :
    phaseOffChipTotal A D₂ .phase2 ≤ phaseOffChipTotal A D₁ .phase2 := by
  have hinv : 1 / D₂.m2 ≤ 1 / D₁.m2 := one_div_le_one_div_of_le hm2_pos hm2_le
  have hnn : (0 : ℚ) ≤ ((A.n1 - 1 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ) := by positivity
  have hdiff : phaseOffChipTotal A D₁ .phase2 - phaseOffChipTotal A D₂ .phase2 =
      (1 / D₁.m2 - 1 / D₂.m2) * (((A.n1 - 1 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ)) := by
    unfold phaseOffChipTotal offChipNTT offChipLTMatrix offChipSwk offChipPolyRead offChipPolyWrite
    ring
  have hnonneg : 0 ≤ (1 / D₁.m2 - 1 / D₂.m2) * (((A.n1 - 1 : ℕ) : ℚ) * (limbsPQ A.L A.α : ℚ)) :=
    mul_nonneg (sub_nonneg.mpr hinv) hnn
  linarith [hdiff]

/-- **Peak On-Chip Memory Monotonicity in Phase 4 (`m₅`)** (Table III):
increasing `m₅` linearly increases Phase 4 peak on-chip memory (quantifying the on-chip vs.
off-chip trade-off of lines 542 & 559). -/
theorem phase4_onchip_mono_m5 (A : THBSGSAlgParams) (D₁ D₂ : DatapathParams)
    (hl4 : 0 ≤ D₁.l4) (hl4_eq : D₁.l4 = D₂.l4) (hm5 : D₁.m5 ≤ D₂.m5) :
    peakOnChip A D₁ .phase4 ≤ peakOnChip A D₂ .phase4 := by
  unfold peakOnChip
  rw [hl4_eq] at hl4 ⊢
  nlinarith

/-- **Formalization Note Counterexample (Table III Phase 2 `(I)NTT` column, line 454)**:
Table III line 454 prints `((n'₁ - 1)/m₁)(L + 1 + α)` instead of `((n'₁ - 1)/m₂)(L + 1 + α)`.
On Set-B from Tables IV–V (`n'₁ = 16`, `L = 15`, `α = 8`, `m₁ = 4`, `m₂ = 1`), the literal
formula evaluates to `90` while the Phase-2 parallelism formula gives `360` (`90 ≠ 360`). -/
theorem phase2_table3_m1_m2_counterexample :
    let A : THBSGSAlgParams := ⟨16, 128, 8, 15, 8, 2⟩
    let D : DatapathParams := ⟨4, 1, 11, 1, 25, 4, 2, 12, 1, 1, 1⟩
    let literalPhase2NTT : ℚ := ((A.n1 - 1 : ℕ) : ℚ) / D.m1 * (limbsPQ A.L A.α : ℚ)
    literalPhase2NTT = 90 ∧ offChipNTT A D .phase2 = 360 ∧
      literalPhase2NTT ≠ offChipNTT A D .phase2 := by
  dsimp only
  unfold offChipNTT
  dsimp only
  rw [limbsPQ_eq]
  norm_num

end Papers.arxiv_2605_17222
