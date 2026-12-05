module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Soo Park, Hyunmin Choi, Hyoungshick
   Kim, Mun-Kyu Lee, "HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter
   Optimization for Statistical Computation", arXiv:2606.10477,
   https://arxiv.org/abs/2606.10477, DOI: https://doi.org/10.1145/3748522.3779981. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

/-!
# CKKS Ciphertext Level Model, Pre-BTS Coverage, and Chebyshev Depth

This module formalizes the CKKS ciphertext level budget, bootstrapping transition rules,
Pre-BTS vs. no-Pre-BTS mode coverage, arithmetic circuit depth accounting, and Chebyshev
polynomial multiplicative depth from Sections 2.1, 3, 4.2, 4.3, and 6 of Park, Choi, Kim,
and Lee, *HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter Optimization for
Statistical Computation* (`arXiv:2606.10477`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_10477.CKKSLevelConfig`: CKKS level-budget parameters
  `(ringDimLog, lBTS, lAfterBTS, lMax)`.
* `Papers.arxiv_2606_10477.lattigoConfig`, `Papers.arxiv_2606_10477.heaanFGbConfig`:
  the Lattigo and HEaaN FGb configurations from Section 2.1 (`main.tex:215-223`).
* `Papers.arxiv_2606_10477.profiledLevels`, `noPreBTSAllowed`, `preBTSAllowed`,
  `highOnlyLevels`, `lowOnlyLevels`, `dualModeLevels`: Algorithm 3 level partitioning
  (`main.tex:433-445, 475-478`).
* `Papers.arxiv_2606_10477.HECircuit`: leveled CKKS arithmetic circuit with coupled
  plaintext evaluation `HECircuit.eval`, multiplicative depth `HECircuit.mulDepth`, and
  ciphertext level tracking `HECircuit.levelAfter` (`main.tex:212-213`).
* `Papers.arxiv_2606_10477.chebDegree`, `Papers.arxiv_2606_10477.chebMulDepth`:
  Chebyshev degree `2 ^ dExp - 2` and binary-tree multiplicative depth
  `Nat.clog 2 (d + 1)` (`main.tex:318, 495, 499`).

## Main results

* `Papers.arxiv_2606_10477.profiledLevels_covered_iff`: exact characterization
  (`lBTS + 4 ≤ lAfterBTS`) of the coverage remark on `main.tex:478`.
* `Papers.arxiv_2606_10477.lattigo_mode_counts`,
  `Papers.arxiv_2606_10477.heaanFGb_mode_counts`: exact level-regime partitions for
  Lattigo (11 levels, 18 mode pairs) and HEaaN FGb (9 levels, 14 mode pairs)
  (`main.tex:510, 942`).
* `Papers.arxiv_2606_10477.chebMulDepth_chebDegree`: evaluating a Chebyshev polynomial of
  degree `2 ^ dExp - 2` (`dExp ≥ 2`) requires multiplicative depth `dExp` (`main.tex:499`).
-/

public section

namespace Papers.arxiv_2606_10477

/-- CKKS ciphertext level and ring-dimension parameters (`main.tex:212-224`). -/
@[ext]
structure CKKSLevelConfig where
  /-- Base-2 logarithm of the CKKS ring dimension `N = 2 ^ ringDimLog`. -/
  ringDimLog : ℕ
  /-- Minimum ciphertext level `l_{BTS}` required to invoke bootstrapping. -/
  lBTS : ℕ
  /-- Ciphertext level `l_{afterBTS}` immediately after bootstrapping. -/
  lAfterBTS : ℕ
  /-- Maximum ciphertext level `l_{max}`. -/
  lMax : ℕ
  deriving DecidableEq, Repr

/-- Ring dimension `N = 2 ^ ringDimLog` of a CKKS configuration (`main.tex:217, 223`). -/
def CKKSLevelConfig.ringDim (cfg : CKKSLevelConfig) : ℕ :=
  2 ^ cfg.ringDimLog

/-- Number of SIMD plaintext slots `N / 2` in a CKKS ciphertext (`main.tex:427, 616`). -/
def CKKSLevelConfig.slotCount (cfg : CKKSLevelConfig) : ℕ :=
  cfg.ringDim / 2

/-- Well-formedness conditions on a CKKS level configuration ensuring a nonempty profiled
level range `[l_{BTS} + 1, l_{max}]` and full mode coverage (`main.tex:407, 478`). -/
structure CKKSLevelConfig.WellFormed (cfg : CKKSLevelConfig) : Prop where
  /-- Ring dimension is at least `2` so `N / 2 ≥ 1`. -/
  one_le_ringDimLog : 1 ≤ cfg.ringDimLog
  /-- At least two profiled levels exist (`l_{BTS} + 2 ≤ l_{max}`). -/
  lBTS_add_two_le_lMax : cfg.lBTS + 2 ≤ cfg.lMax
  /-- Post-bootstrapping level does not exceed `l_{max}`. -/
  lAfterBTS_le_lMax : cfg.lAfterBTS ≤ cfg.lMax
  /-- Coverage condition ensuring every profiled level admits `c = 0` or `c = 1`. -/
  coverage : cfg.lBTS + 4 ≤ cfg.lAfterBTS

/-- Lattigo CKKS parameter profile from Section 2.1 (`main.tex:215-218`):
`N = 2^16`, `l_{BTS} = 0`, `l_{afterBTS} = 11`, `l_{max} = 11`. -/
@[expose] def lattigoConfig : CKKSLevelConfig where
  ringDimLog := 16
  lBTS := 0
  lAfterBTS := 11
  lMax := 11

/-- HEaaN FGb CKKS parameter profile from Section 2.1 (`main.tex:220-223`):
`N = 2^16`, `l_{BTS} = 3`, `l_{afterBTS} = 12`, `l_{max} = 12`. -/
@[expose] def heaanFGbConfig : CKKSLevelConfig where
  ringDimLog := 16
  lBTS := 3
  lAfterBTS := 12
  lMax := 12

/-- `lattigoConfig` satisfies all CKKS level well-formedness invariants. -/
theorem lattigoConfig_wellFormed : lattigoConfig.WellFormed where
  one_le_ringDimLog := by decide
  lBTS_add_two_le_lMax := by decide
  lAfterBTS_le_lMax := by decide
  coverage := by decide

/-- `heaanFGbConfig` satisfies all CKKS level well-formedness invariants. -/
theorem heaanFGbConfig_wellFormed : heaanFGbConfig.WellFormed where
  one_le_ringDimLog := by decide
  lBTS_add_two_le_lMax := by decide
  lAfterBTS_le_lMax := by decide
  coverage := by decide

/-- Lattigo provides `N / 2 = 32768` SIMD slots (`main.tex:616`). -/
theorem lattigoConfig_slotCount : lattigoConfig.slotCount = 32768 := by
  decide

/-- HEaaN FGb provides `N / 2 = 32768` SIMD slots (`main.tex:616`). -/
theorem heaanFGbConfig_slotCount : heaanFGbConfig.slotCount = 32768 := by
  decide

/-- Profiled input ciphertext levels `[l_{BTS} + 1, l_{max}]` (Algorithm 3 line 6,
`main.tex:338, 407, 433`). -/
def profiledLevels (cfg : CKKSLevelConfig) : Finset ℕ :=
  Finset.Icc (cfg.lBTS + 1) cfg.lMax

/-- Membership characterization for `profiledLevels`. -/
theorem mem_profiledLevels_iff {cfg : CKKSLevelConfig} {l : ℕ} :
    l ∈ profiledLevels cfg ↔ cfg.lBTS + 1 ≤ l ∧ l ≤ cfg.lMax := by
  simp [profiledLevels]

/-- Exact cardinality of the profiled level range (`main.tex:942`). -/
theorem card_profiledLevels {cfg : CKKSLevelConfig} (h : cfg.lBTS ≤ cfg.lMax) :
    (profiledLevels cfg).card = cfg.lMax - cfg.lBTS := by
  simp only [profiledLevels, Nat.card_Icc]
  omega

/-- No-Pre-BTS (`c = 0`) guard from Algorithm 3 line 9 (`main.tex:436, 476`):
`l ≥ l_{BTS} + 3`, ensuring the level remains `≥ l_{BTS}` after 1 level for scaling
and 2 levels for a single Newton iteration. -/
def noPreBTSAllowed (cfg : CKKSLevelConfig) (l : ℕ) : Prop :=
  cfg.lBTS + 3 ≤ l

/-- Decidability of `noPreBTSAllowed`. -/
instance instDecidableNoPreBTSAllowed (cfg : CKKSLevelConfig) (l : ℕ) :
    Decidable (noPreBTSAllowed cfg l) :=
  inferInstanceAs (Decidable (cfg.lBTS + 3 ≤ l))

/-- Characterization of the no-Pre-BTS (`c = 0`) level guard (`main.tex:436`). -/
theorem noPreBTSAllowed_iff (cfg : CKKSLevelConfig) (l : ℕ) :
    noPreBTSAllowed cfg l ↔ cfg.lBTS + 3 ≤ l := by
  rfl

/-- Pre-BTS (`c = 1`) guard from Algorithm 3 line 13 (`main.tex:440, 477`):
`l < l_{afterBTS} - 1`, ensuring that scaling into `[-1, 1]`, bootstrapping to
`l_{afterBTS}`, and scaling back (leaving level `l_{afterBTS} - 1`) strictly increases
the available ciphertext level. -/
def preBTSAllowed (cfg : CKKSLevelConfig) (l : ℕ) : Prop :=
  l < cfg.lAfterBTS - 1

/-- Decidability of `preBTSAllowed`. -/
instance instDecidablePreBTSAllowed (cfg : CKKSLevelConfig) (l : ℕ) :
    Decidable (preBTSAllowed cfg l) :=
  inferInstanceAs (Decidable (l < cfg.lAfterBTS - 1))

/-- Characterization of the Pre-BTS (`c = 1`) level guard (`main.tex:440`). -/
theorem preBTSAllowed_iff (cfg : CKKSLevelConfig) (l : ℕ) :
    preBTSAllowed cfg l ↔ l < cfg.lAfterBTS - 1 := by
  rfl

/-- Effective ciphertext level after Pre-BTS: scale into `[-1, 1]` (1 level), bootstrap
to `l_{afterBTS}`, and rescale back (1 level), yielding `l_{afterBTS} - 1`
(`main.tex:477`). -/
def preBTSResultLevel (cfg : CKKSLevelConfig) : ℕ :=
  cfg.lAfterBTS - 1

/-- Pre-BTS strictly increases ciphertext level if and only if `preBTSAllowed cfg l`
holds (`main.tex:477`). -/
theorem preBTSAllowed_iff_lt_resultLevel (cfg : CKKSLevelConfig) (l : ℕ) :
    preBTSAllowed cfg l ↔ l < preBTSResultLevel cfg := by
  rfl

/-- Consuming 1 level for scaling and 2 levels for one Newton iteration leaves level at
least `l_{BTS}` without underflow if and only if `noPreBTSAllowed cfg l` holds
(`main.tex:476`). -/
theorem noPreBTSAllowed_iff_level_after_first_iter (cfg : CKKSLevelConfig) (l : ℕ) :
    noPreBTSAllowed cfg l ↔ 3 ≤ l ∧ cfg.lBTS ≤ l - 3 := by
  simp only [noPreBTSAllowed]
  omega

/-- Exact characterization of the coverage remark on `main.tex:478`: under
`l_{BTS} + 2 ≤ l_{max}`, every profiled ciphertext level `l ∈ [l_{BTS} + 1, l_{max}]`
falls into at least one of the `c = 0` or `c = 1` branches of Algorithm 3 if and only if
`l_{BTS} + 4 ≤ l_{afterBTS}`. -/
theorem profiledLevels_covered_iff {cfg : CKKSLevelConfig}
    (hRange : cfg.lBTS + 2 ≤ cfg.lMax) :
    (∀ l ∈ profiledLevels cfg, noPreBTSAllowed cfg l ∨ preBTSAllowed cfg l) ↔
      cfg.lBTS + 4 ≤ cfg.lAfterBTS := by
  constructor
  · intro hCov
    have hmem : cfg.lBTS + 2 ∈ profiledLevels cfg := by
      rw [mem_profiledLevels_iff]
      omega
    rcases hCov (cfg.lBTS + 2) hmem with h0 | h1
    · simp only [noPreBTSAllowed] at h0
      omega
    · simp only [preBTSAllowed] at h1
      omega
  · intro hGap l hl
    rw [mem_profiledLevels_iff] at hl
    simp only [noPreBTSAllowed, preBTSAllowed]
    omega

/-- Profiled levels evaluated only with `c = 0` (`noPreBTSAllowed` and `¬ preBTSAllowed`). -/
def highOnlyLevels (cfg : CKKSLevelConfig) : Finset ℕ :=
  (profiledLevels cfg).filter fun l ↦ noPreBTSAllowed cfg l ∧ ¬ preBTSAllowed cfg l

/-- Profiled levels evaluated only with `c = 1` (`preBTSAllowed` and `¬ noPreBTSAllowed`). -/
def lowOnlyLevels (cfg : CKKSLevelConfig) : Finset ℕ :=
  (profiledLevels cfg).filter fun l ↦ ¬ noPreBTSAllowed cfg l ∧ preBTSAllowed cfg l

/-- Profiled levels where both `c = 0` and `c = 1` are evaluated (`main.tex:478`). -/
def dualModeLevels (cfg : CKKSLevelConfig) : Finset ℕ :=
  (profiledLevels cfg).filter fun l ↦ noPreBTSAllowed cfg l ∧ preBTSAllowed cfg l

/-- Characterization of high-only levels (`c = 0` only, `main.tex:510`). -/
theorem mem_highOnlyLevels_iff {cfg : CKKSLevelConfig} {l : ℕ} :
    l ∈ highOnlyLevels cfg ↔
      l ∈ profiledLevels cfg ∧ noPreBTSAllowed cfg l ∧ ¬ preBTSAllowed cfg l := by
  rw [highOnlyLevels, Finset.mem_filter]

/-- Characterization of low-only levels (`c = 1` only, `main.tex:510`). -/
theorem mem_lowOnlyLevels_iff {cfg : CKKSLevelConfig} {l : ℕ} :
    l ∈ lowOnlyLevels cfg ↔
      l ∈ profiledLevels cfg ∧ ¬ noPreBTSAllowed cfg l ∧ preBTSAllowed cfg l := by
  rw [lowOnlyLevels, Finset.mem_filter]

/-- Characterization of dual-mode levels where both `c = 0` and `c = 1` are evaluated. -/
theorem mem_dualModeLevels_iff {cfg : CKKSLevelConfig} {l : ℕ} :
    l ∈ dualModeLevels cfg ↔
      l ∈ profiledLevels cfg ∧ cfg.lBTS + 3 ≤ l ∧ l < cfg.lAfterBTS - 1 := by
  rw [dualModeLevels, Finset.mem_filter, noPreBTSAllowed_iff, preBTSAllowed_iff]

/-- Number of `(level, Pre-BTS indicator)` mode pairs evaluated by Algorithm 3 across all
profiled levels (`main.tex:433-445`). -/
def modePairCount (cfg : CKKSLevelConfig) : ℕ :=
  ∑ l ∈ profiledLevels cfg,
    ((if noPreBTSAllowed cfg l then 1 else 0) + (if preBTSAllowed cfg l then 1 else 0))

/-- Expansion of `modePairCount` as a sum over `profiledLevels`. -/
theorem modePairCount_eq_sum (cfg : CKKSLevelConfig) :
    modePairCount cfg = ∑ l ∈ profiledLevels cfg,
      ((if noPreBTSAllowed cfg l then 1 else 0) + (if preBTSAllowed cfg l then 1 else 0)) := by
  rfl

/-- Exact regime partition for Lattigo (`main.tex:510, 942`): 11 profiled levels,
high-only `{10, 11}`, low-only `{1, 2}`, 7 dual-mode levels `{3, ..., 9}`, and 18
`(l, c)` mode pairs in total. -/
theorem lattigo_mode_counts :
    (profiledLevels lattigoConfig).card = 11 ∧
      highOnlyLevels lattigoConfig = {10, 11} ∧
      lowOnlyLevels lattigoConfig = {1, 2} ∧
      (dualModeLevels lattigoConfig).card = 7 ∧
      modePairCount lattigoConfig = 18 := by
  decide

/-- Exact regime partition for HEaaN FGb (`main.tex:942`): 9 profiled levels,
high-only `{11, 12}`, low-only `{4, 5}`, 5 dual-mode levels `{6, ..., 10}`, and 14
`(l, c)` mode pairs in total. -/
theorem heaanFGb_mode_counts :
    (profiledLevels heaanFGbConfig).card = 9 ∧
      highOnlyLevels heaanFGbConfig = {11, 12} ∧
      lowOnlyLevels heaanFGbConfig = {4, 5} ∧
      (dualModeLevels heaanFGbConfig).card = 5 ∧
      modePairCount heaanFGbConfig = 14 := by
  decide

/-- Leveled CKKS arithmetic circuit over two input ciphertexts `(a, y)` (`main.tex:212-213`),
supporting plaintext/ciphertext addition, subtraction, and level-consuming multiplication. -/
inductive HECircuit where
  /-- Input ciphertext carrying the value `a` (e.g., `ct_x` or `ct`). -/
  | inputA : HECircuit
  /-- Input ciphertext carrying the current iterate `y` (e.g., `ct_{i-1}`). -/
  | inputY : HECircuit
  /-- Plaintext addition `Add_P(C, P)` (0 multiplicative depth). -/
  | addP : HECircuit → ℝ → HECircuit
  /-- Ciphertext addition `Add_C(C_1, C_2)` (0 multiplicative depth). -/
  | addC : HECircuit → HECircuit → HECircuit
  /-- Plaintext subtraction `Sub_P(C, P)` (0 multiplicative depth). -/
  | subP : HECircuit → ℝ → HECircuit
  /-- Ciphertext subtraction `Sub_C(C_1, C_2)` (0 multiplicative depth). -/
  | subC : HECircuit → HECircuit → HECircuit
  /-- Plaintext multiplication `Mul_P(C, P)` (consumes 1 ciphertext level). -/
  | mulP : HECircuit → ℝ → HECircuit
  /-- Ciphertext multiplication `Mul_C(C_1, C_2)` (consumes 1 ciphertext level). -/
  | mulC : HECircuit → HECircuit → HECircuit

/-- Exact plaintext evaluation semantics of an `HECircuit` on inputs `(a, y)`. -/
def HECircuit.eval : HECircuit → ℝ → ℝ → ℝ
  | .inputA, a, _ => a
  | .inputY, _, y => y
  | .addP e c, a, y => e.eval a y + c
  | .addC e₁ e₂, a, y => e₁.eval a y + e₂.eval a y
  | .subP e c, a, y => e.eval a y - c
  | .subC e₁ e₂, a, y => e₁.eval a y - e₂.eval a y
  | .mulP e c, a, y => e.eval a y * c
  | .mulC e₁ e₂, a, y => e₁.eval a y * e₂.eval a y

@[simp] theorem HECircuit.eval_inputA (a y : ℝ) : HECircuit.inputA.eval a y = a := by rfl
@[simp] theorem HECircuit.eval_inputY (a y : ℝ) : HECircuit.inputY.eval a y = y := by rfl
@[simp] theorem HECircuit.eval_addP (e : HECircuit) (c a y : ℝ) :
    (e.addP c).eval a y = e.eval a y + c := by rfl
@[simp] theorem HECircuit.eval_addC (e₁ e₂ : HECircuit) (a y : ℝ) :
    (e₁.addC e₂).eval a y = e₁.eval a y + e₂.eval a y := by rfl
@[simp] theorem HECircuit.eval_subP (e : HECircuit) (c a y : ℝ) :
    (e.subP c).eval a y = e.eval a y - c := by rfl
@[simp] theorem HECircuit.eval_subC (e₁ e₂ : HECircuit) (a y : ℝ) :
    (e₁.subC e₂).eval a y = e₁.eval a y - e₂.eval a y := by rfl
@[simp] theorem HECircuit.eval_mulP (e : HECircuit) (c a y : ℝ) :
    (e.mulP c).eval a y = e.eval a y * c := by rfl
@[simp] theorem HECircuit.eval_mulC (e₁ e₂ : HECircuit) (a y : ℝ) :
    (e₁.mulC e₂).eval a y = e₁.eval a y * e₂.eval a y := by rfl

/-- Multiplicative depth of an `HECircuit` (`main.tex:213`). -/
def HECircuit.mulDepth : HECircuit → ℕ
  | .inputA => 0
  | .inputY => 0
  | .addP e _ => e.mulDepth
  | .addC e₁ e₂ => max e₁.mulDepth e₂.mulDepth
  | .subP e _ => e.mulDepth
  | .subC e₁ e₂ => max e₁.mulDepth e₂.mulDepth
  | .mulP e _ => e.mulDepth + 1
  | .mulC e₁ e₂ => max e₁.mulDepth e₂.mulDepth + 1

@[simp] theorem HECircuit.mulDepth_inputA : HECircuit.inputA.mulDepth = 0 := by rfl
@[simp] theorem HECircuit.mulDepth_inputY : HECircuit.inputY.mulDepth = 0 := by rfl
@[simp] theorem HECircuit.mulDepth_addP (e : HECircuit) (c : ℝ) :
    (e.addP c).mulDepth = e.mulDepth := by rfl
@[simp] theorem HECircuit.mulDepth_addC (e₁ e₂ : HECircuit) :
    (e₁.addC e₂).mulDepth = max e₁.mulDepth e₂.mulDepth := by rfl
@[simp] theorem HECircuit.mulDepth_subP (e : HECircuit) (c : ℝ) :
    (e.subP c).mulDepth = e.mulDepth := by rfl
@[simp] theorem HECircuit.mulDepth_subC (e₁ e₂ : HECircuit) :
    (e₁.subC e₂).mulDepth = max e₁.mulDepth e₂.mulDepth := by rfl
@[simp] theorem HECircuit.mulDepth_mulP (e : HECircuit) (c : ℝ) :
    (e.mulP c).mulDepth = e.mulDepth + 1 := by rfl
@[simp] theorem HECircuit.mulDepth_mulC (e₁ e₂ : HECircuit) :
    (e₁.mulC e₂).mulDepth = max e₁.mulDepth e₂.mulDepth + 1 := by rfl

/-- Resulting ciphertext level of an `HECircuit` when `inputA` has level `lA` and `inputY`
has level `lY` (`main.tex:213`). -/
def HECircuit.levelAfter (lA lY : ℕ) : HECircuit → ℕ
  | .inputA => lA
  | .inputY => lY
  | .addP e _ => e.levelAfter lA lY
  | .addC e₁ e₂ => min (e₁.levelAfter lA lY) (e₂.levelAfter lA lY)
  | .subP e _ => e.levelAfter lA lY
  | .subC e₁ e₂ => min (e₁.levelAfter lA lY) (e₂.levelAfter lA lY)
  | .mulP e _ => e.levelAfter lA lY - 1
  | .mulC e₁ e₂ => min (e₁.levelAfter lA lY) (e₂.levelAfter lA lY) - 1

@[simp] theorem HECircuit.levelAfter_inputA (lA lY : ℕ) :
    HECircuit.inputA.levelAfter lA lY = lA := by rfl
@[simp] theorem HECircuit.levelAfter_inputY (lA lY : ℕ) :
    HECircuit.inputY.levelAfter lA lY = lY := by rfl
@[simp] theorem HECircuit.levelAfter_addP (lA lY : ℕ) (e : HECircuit) (c : ℝ) :
    (e.addP c).levelAfter lA lY = e.levelAfter lA lY := by rfl
@[simp] theorem HECircuit.levelAfter_addC (lA lY : ℕ) (e₁ e₂ : HECircuit) :
    (e₁.addC e₂).levelAfter lA lY = min (e₁.levelAfter lA lY) (e₂.levelAfter lA lY) := by rfl
@[simp] theorem HECircuit.levelAfter_subP (lA lY : ℕ) (e : HECircuit) (c : ℝ) :
    (e.subP c).levelAfter lA lY = e.levelAfter lA lY := by rfl
@[simp] theorem HECircuit.levelAfter_subC (lA lY : ℕ) (e₁ e₂ : HECircuit) :
    (e₁.subC e₂).levelAfter lA lY = min (e₁.levelAfter lA lY) (e₂.levelAfter lA lY) := by rfl
@[simp] theorem HECircuit.levelAfter_mulP (lA lY : ℕ) (e : HECircuit) (c : ℝ) :
    (e.mulP c).levelAfter lA lY = e.levelAfter lA lY - 1 := by rfl
@[simp] theorem HECircuit.levelAfter_mulC (lA lY : ℕ) (e₁ e₂ : HECircuit) :
    (e₁.mulC e₂).levelAfter lA lY = min (e₁.levelAfter lA lY) (e₂.levelAfter lA lY) - 1 := by rfl

/-- When both input ciphertexts start at the same level `l`, the remaining ciphertext level
after evaluating `e` equals `l - e.mulDepth`. -/
theorem HECircuit.levelAfter_self_eq_sub_mulDepth (l : ℕ) (e : HECircuit) :
    e.levelAfter l l = l - e.mulDepth := by
  induction e with
  | inputA => simp [levelAfter, mulDepth]
  | inputY => simp [levelAfter, mulDepth]
  | addP e _ ih => simp [levelAfter, mulDepth, ih]
  | addC e₁ e₂ ih₁ ih₂ =>
    simp only [levelAfter, mulDepth, ih₁, ih₂]
    omega
  | subP e _ ih => simp [levelAfter, mulDepth, ih]
  | subC e₁ e₂ ih₁ ih₂ =>
    simp only [levelAfter, mulDepth, ih₁, ih₂]
    omega
  | mulP e _ ih =>
    simp only [levelAfter, mulDepth, ih]
    omega
  | mulC e₁ e₂ ih₁ ih₂ =>
    simp only [levelAfter, mulDepth, ih₁, ih₂]
    omega

/-- Chebyshev polynomial degree `d = 2 ^ dExp - 2` searched in Algorithm 3 line 10
(`main.tex:296, 437, 495`). -/
def chebDegree (dExp : ℕ) : ℕ :=
  2 ^ dExp - 2

/-- Binary-tree (Paterson–Stockmeyer) multiplicative depth `⌈log₂(d + 1)⌉` required to
evaluate a Chebyshev polynomial of degree `d` (`main.tex:318, 499`). -/
def chebMulDepth (d : ℕ) : ℕ :=
  Nat.clog 2 (d + 1)

/-- Evaluating a Chebyshev polynomial of degree `2 ^ dExp - 2` (`dExp ≥ 2`) has exact
multiplicative depth `dExp` (`main.tex:499`). -/
theorem chebMulDepth_chebDegree {dExp : ℕ} (hd : 2 ≤ dExp) :
    chebMulDepth (chebDegree dExp) = dExp := by
  unfold chebMulDepth chebDegree
  have hpow : 4 ≤ 2 ^ dExp := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ dExp := Nat.pow_le_pow_right (by omega) hd
  have hsub : 2 ^ dExp - 2 + 1 = 2 ^ dExp - 1 := by omega
  rw [hsub]
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by omega)
  · have hlt : 2 ^ (dExp - 1) < 2 ^ dExp - 1 := by
      have hhalf : 2 ^ dExp = 2 * 2 ^ (dExp - 1) := by
        have h1 : dExp - 1 + 1 = dExp := by omega
        conv_lhs => rw [← h1, pow_succ']
      have hge2 : 2 ≤ 2 ^ (dExp - 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (dExp - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hgt : dExp - 1 < Nat.clog 2 (2 ^ dExp - 1) :=
      (Nat.lt_clog_iff_pow_lt (by omega)).2 hlt
    omega

/-- PP-STAT's fixed Chebyshev degree `2 ^ 9 - 2 = 510` requires multiplicative depth `9`
(`main.tex:318`). -/
theorem ppStat_cheb_depth :
    chebDegree 9 = 510 ∧ chebMulDepth (chebDegree 9) = 9 := by
  constructor
  · decide
  · exact chebMulDepth_chebDegree (by omega)

/-- At input ciphertext level `7`, PP-STAT's Chebyshev degree `2 ^ 9 - 2` exceeds the
available level budget, necessitating bootstrapping (`main.tex:499`). -/
theorem ppStat_level7_exceeds_budget :
    7 < chebMulDepth (chebDegree 9) := by
  rw [ppStat_cheb_depth.2]
  omega

end Papers.arxiv_2606_10477

end
