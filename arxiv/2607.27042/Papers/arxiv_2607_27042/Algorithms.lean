module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Torsten Hoefler, Dan Alistarh,
   "GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding", arXiv:2607.27042,
   https://arxiv.org/abs/2607.27042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27042.Defs

/-!
# Two-Sided Adaptive Rounding Algorithms (Algorithms 2–6)

This module defines all two-sided adaptive rounding algorithms from
*GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding* (`arXiv:2607.27042`) together with their
stage-by-stage state transition equations:

## Main definitions

* `MatrixRoundState`, `algDense`: Algorithm 2 (`alg:dense`), direct anti-diagonal dense rank-one
  updates.
* `ParallelState`, `algParallel`, `gptq2dOfBases`: Algorithm 3 (`alg:parallel`), GPTQ-2D with left
  feedback buffer `C = L E`.
* `algBlocked`, `algBlockedBlock`, `algBlockedNumBlocks`: Algorithm 4 (`alg:blocked`), Blocked
  GPTQ-2D with clipped in-block updates and post-block down/right flushes.
* `algNested`, `algNestedCol`: Algorithm 5 (`alg:nested`), sequential column-major nested sweep.
* `ImplicitState`, `algImplicit`: Algorithm 6 (`alg:implicit`), anti-diagonal implicit-`Y` sweep
  reconstructing `Y_{ij}` on demand from `C = L E`.
* `RightBufferState`, `algImplicitRight`: symmetric right-buffer mirror (`D = E U`, `app:implicit`).
-/

public section

namespace Papers.arxiv_2607_27042

open Matrix

/-! ### Algorithm 2: Direct Anti-Diagonal Dense Updates (`alg:dense`) -/

section AlgDense

/-- State shared by matrix-valued sweeps maintaining `Y`, `YAtRound`, `Z`, and `E`
(Algorithms 2 and 5). -/
@[ext]
structure MatrixRoundState (m n : ℕ) where
  /-- Current corrected matrix `Y`. -/
  Y : Matrix (Fin m) (Fin n) ℝ
  /-- Corrected value `Y_{ij}` at the moment entry `(i, j)` is rounded. -/
  YAtRound : Matrix (Fin m) (Fin n) ℝ
  /-- Rounded integer matrix `Z`. -/
  Z : Matrix (Fin m) (Fin n) ℤ
  /-- Local rounding error matrix `E`, zero on entries not yet rounded. -/
  E : Matrix (Fin m) (Fin n) ℝ

/-- Initial state for `MatrixRoundState`. -/
def MatrixRoundState.init {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : MatrixRoundState m n where
  Y := X
  YAtRound := 0
  Z := 0
  E := 0

/-- Initial corrected matrix equals `X`. -/
@[simp]
theorem MatrixRoundState.init_Y {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (MatrixRoundState.init X).Y = X := by rfl

/-- Initial rounding-time matrix is zero. -/
@[simp]
theorem MatrixRoundState.init_YAtRound {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (MatrixRoundState.init X).YAtRound = 0 := by rfl

/-- Initial rounded matrix is zero. -/
@[simp]
theorem MatrixRoundState.init_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (MatrixRoundState.init X).Z = 0 := by rfl

/-- Initial local error matrix is zero. -/
@[simp]
theorem MatrixRoundState.init_E {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (MatrixRoundState.init X).E = 0 := by rfl

/-- Single anti-diagonal stage `s` of Algorithm 2 (`alg:dense`, direct dense rank-one updates). -/
def algDenseStage {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (s : ℕ) : MatrixRoundState m n :=
  let Z' : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then rnd (st.Y i j) else st.Z i j
  let E' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if i.val + j.val = s then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j
  let YAt' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then st.Y i j else st.YAtRound i j
  let Y' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.Y p q + ∑ a ∈ antiDiag m n s, L p a.1 * E' a.1 a.2 * U a.2 q
  { Y := Y', YAtRound := YAt', Z := Z', E := E' }

/-- Entry of `Z` after one stage of `algDenseStage`. -/
theorem algDenseStage_Z {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algDenseStage L U rnd st s).Z i j =
      if i.val + j.val = s then rnd (st.Y i j) else st.Z i j := by rfl

/-- Entry of `E` after one stage of `algDenseStage`. -/
theorem algDenseStage_E {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algDenseStage L U rnd st s).E i j =
      if i.val + j.val = s then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j := by rfl

/-- Entry of `YAtRound` after one stage of `algDenseStage`. -/
theorem algDenseStage_YAtRound {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (st : MatrixRoundState m n)
    (s : ℕ) (i : Fin m) (j : Fin n) :
    (algDenseStage L U rnd st s).YAtRound i j =
      if i.val + j.val = s then st.Y i j else st.YAtRound i j := by rfl

/-- Entry of `Y` after one stage of `algDenseStage`. -/
theorem algDenseStage_Y {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (s : ℕ) (p : Fin m) (q : Fin n) :
    (algDenseStage L U rnd st s).Y p q =
      st.Y p q +
        ∑ a ∈ antiDiag m n s, L p a.1 * (algDenseStage L U rnd st s).E a.1 a.2 * U a.2 q := by
  rfl

/-- First `k` stages (`s = 0, ..., k - 1`) of Algorithm 2 (`alg:dense`). -/
def algDenseRun {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (k : ℕ) : MatrixRoundState m n :=
  (List.range k).foldl (algDenseStage L U rnd) (MatrixRoundState.init X)

/-- Zero stages of `algDenseRun` equals the initial state. -/
@[simp]
theorem algDenseRun_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algDenseRun X L U rnd 0 = MatrixRoundState.init X := by
  simp [algDenseRun]

/-- Recursive step of `algDenseRun`. -/
theorem algDenseRun_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (k : ℕ) :
    algDenseRun X L U rnd (k + 1) =
      algDenseStage L U rnd (algDenseRun X L U rnd k) k := by
  simp [algDenseRun, List.range_succ]

/-- Algorithm 2 (`alg:dense`): direct anti-diagonal dense rank-one updates across all
`m + n - 1` anti-diagonals. -/
def algDense {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) : MatrixRoundState m n :=
  algDenseRun X L U rnd (antiDiagDepth m n)

/-- `algDense` runs `antiDiagDepth m n` stages of `algDenseRun`. -/
theorem algDense_eq_run {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algDense X L U rnd = algDenseRun X L U rnd (antiDiagDepth m n) := by rfl

end AlgDense

/-! ### Algorithm 3: GPTQ-2D (`alg:parallel`) -/

section AlgParallel

/-- State of GPTQ-2D (Algorithm 3, `alg:parallel`) and Blocked GPTQ-2D (Algorithm 4,
`alg:blocked`), maintaining the corrected matrix `Y` and left feedback buffer `C = L E`. -/
@[ext]
structure ParallelState (m n : ℕ) where
  /-- Running corrected matrix `Y`. -/
  Y : Matrix (Fin m) (Fin n) ℝ
  /-- Left feedback buffer `C = L E`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Corrected value `Y_{ij}` at rounding time. -/
  YAtRound : Matrix (Fin m) (Fin n) ℝ
  /-- Rounded integer matrix `Z`. -/
  Z : Matrix (Fin m) (Fin n) ℤ
  /-- Local rounding error matrix `E`. -/
  E : Matrix (Fin m) (Fin n) ℝ

/-- Initial state for GPTQ-2D (`Y = X`, `C = 0`). -/
def ParallelState.init {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ParallelState m n where
  Y := X
  C := 0
  YAtRound := 0
  Z := 0
  E := 0

/-- Initial `Y` of `ParallelState` is `X`. -/
@[simp]
theorem ParallelState.init_Y {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (ParallelState.init X).Y = X := by rfl

/-- Initial `C` of `ParallelState` is zero. -/
@[simp]
theorem ParallelState.init_C {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (ParallelState.init X).C = 0 := by rfl

/-- Initial `YAtRound` of `ParallelState` is zero. -/
@[simp]
theorem ParallelState.init_YAtRound {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (ParallelState.init X).YAtRound = 0 := by rfl

/-- Initial `Z` of `ParallelState` is zero. -/
@[simp]
theorem ParallelState.init_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (ParallelState.init X).Z = 0 := by rfl

/-- Initial `E` of `ParallelState` is zero. -/
@[simp]
theorem ParallelState.init_E {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (ParallelState.init X).E = 0 := by rfl

/-- Single anti-diagonal stage `s` of Algorithm 3 (`alg:parallel`, GPTQ-2D):
Phase 1 rounds entries on `antiDiag m n s`, folds into `C`, and pushes down into `Y`;
Phase 2 pushes right from `C` into `Y` through `U`. -/
def algParallelStage {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ParallelState m n) (s : ℕ) : ParallelState m n :=
  let Z' : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then rnd (st.Y i j) else st.Z i j
  let E' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if i.val + j.val = s then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j
  let YAt' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then st.Y i j else st.YAtRound i j
  let C' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.C p q + ∑ a ∈ antiDiag m n s, if a.2 = q ∧ a.1 ≤ p then L p a.1 * E' a.1 a.2 else 0
  let Y₁ : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.Y p q + ∑ a ∈ antiDiag m n s, if a.2 = q ∧ a.1 < p then L p a.1 * E' a.1 a.2 else 0
  let Y' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      Y₁ p q + ∑ a ∈ antiDiag m n s, if a.1 = p ∧ a.2 < q then C' a.1 a.2 * U a.2 q else 0
  { Y := Y', C := C', YAtRound := YAt', Z := Z', E := E' }

/-- Entry of `Z` after one stage of `algParallelStage`. -/
theorem algParallelStage_Z {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ParallelState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algParallelStage L U rnd st s).Z i j =
      if i.val + j.val = s then rnd (st.Y i j) else st.Z i j := by rfl

/-- Entry of `E` after one stage of `algParallelStage`. -/
theorem algParallelStage_E {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ParallelState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algParallelStage L U rnd st s).E i j =
      if i.val + j.val = s then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j := by rfl

/-- Entry of `YAtRound` after one stage of `algParallelStage`. -/
theorem algParallelStage_YAtRound {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (st : ParallelState m n)
    (s : ℕ) (i : Fin m) (j : Fin n) :
    (algParallelStage L U rnd st s).YAtRound i j =
      if i.val + j.val = s then st.Y i j else st.YAtRound i j := by rfl

/-- Entry of `C` after one stage of `algParallelStage`. -/
theorem algParallelStage_C {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ParallelState m n) (s : ℕ) (p : Fin m) (q : Fin n) :
    (algParallelStage L U rnd st s).C p q =
      st.C p q +
        ∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 ≤ p then L p a.1 * (algParallelStage L U rnd st s).E a.1 a.2
          else 0 := by rfl

/-- Entry of `Y` after one stage of `algParallelStage`. -/
theorem algParallelStage_Y {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ParallelState m n) (s : ℕ) (p : Fin m) (q : Fin n) :
    (algParallelStage L U rnd st s).Y p q =
      st.Y p q +
        (∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 < p then L p a.1 * (algParallelStage L U rnd st s).E a.1 a.2 else 0) +
        (∑ a ∈ antiDiag m n s,
          if a.1 = p ∧ a.2 < q then (algParallelStage L U rnd st s).C a.1 a.2 * U a.2 q
          else 0) := by rfl

/-- First `k` stages (`s = 0, ..., k - 1`) of Algorithm 3 (`alg:parallel`). -/
def algParallelRun {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (k : ℕ) : ParallelState m n :=
  (List.range k).foldl (algParallelStage L U rnd) (ParallelState.init X)

/-- Zero stages of `algParallelRun` equals the initial state. -/
@[simp]
theorem algParallelRun_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algParallelRun X L U rnd 0 = ParallelState.init X := by
  simp [algParallelRun]

/-- Recursive step of `algParallelRun`. -/
theorem algParallelRun_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (k : ℕ) :
    algParallelRun X L U rnd (k + 1) =
      algParallelStage L U rnd (algParallelRun X L U rnd k) k := by
  simp [algParallelRun, List.range_succ]

/-- Algorithm 3 (`alg:parallel`, GPTQ-2D): cubic-time anti-diagonal sweep with buffer `C = L E`. -/
def algParallel {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) : ParallelState m n :=
  algParallelRun X L U rnd (antiDiagDepth m n)

/-- `algParallel` runs `antiDiagDepth m n` stages of `algParallelRun`. -/
theorem algParallel_eq_run {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algParallel X L U rnd = algParallelRun X L U rnd (antiDiagDepth m n) := by rfl

/-- End-to-end GPTQ-2D rounded integer matrix from nonsingular basis matrices `A` and `B`
(`alg:parallel`, lines 1–19). -/
noncomputable def gptq2dOfBases {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) (rnd : ℝ → ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  (algParallel X (rowFeedback hA) (colFeedback hB) rnd).Z

/-- Formula for `gptq2dOfBases`. -/
theorem gptq2dOfBases_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) (rnd : ℝ → ℤ) :
    gptq2dOfBases X hA hB rnd = (algParallel X (rowFeedback hA) (colFeedback hB) rnd).Z := by rfl

end AlgParallel

/-! ### Algorithm 4: Blocked GPTQ-2D (`alg:blocked`) -/

section AlgBlocked

/-- Single clipped in-block anti-diagonal stage `s` of Algorithm 4 (`alg:blocked`, lines 9–19),
clipping folds and pushes to entries `(p, q)` with `p + q ≤ s1`. -/
def algBlockedInnerStage {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (s1 : ℕ) (st : ParallelState m n) (s : ℕ) : ParallelState m n :=
  let Z' : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then rnd (st.Y i j) else st.Z i j
  let E' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if i.val + j.val = s then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j
  let YAt' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then st.Y i j else st.YAtRound i j
  let C' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.C p q +
        ∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 ≤ p ∧ p.val + q.val ≤ s1 then L p a.1 * E' a.1 a.2 else 0
  let Y₁ : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.Y p q +
        ∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 < p ∧ p.val + q.val ≤ s1 then L p a.1 * E' a.1 a.2 else 0
  let Y' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      Y₁ p q +
        ∑ a ∈ antiDiag m n s,
          if a.1 = p ∧ a.2 < q ∧ p.val + q.val ≤ s1 then C' a.1 a.2 * U a.2 q else 0
  { Y := Y', C := C', YAtRound := YAt', Z := Z', E := E' }

/-- Entry of `Z` after one `algBlockedInnerStage`. -/
theorem algBlockedInnerStage_Z {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (s1 : ℕ) (st : ParallelState m n)
    (s : ℕ) (i : Fin m) (j : Fin n) :
    (algBlockedInnerStage L U rnd s1 st s).Z i j =
      if i.val + j.val = s then rnd (st.Y i j) else st.Z i j := by rfl

/-- Entry of `E` after one `algBlockedInnerStage`. -/
theorem algBlockedInnerStage_E {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (s1 : ℕ) (st : ParallelState m n)
    (s : ℕ) (i : Fin m) (j : Fin n) :
    (algBlockedInnerStage L U rnd s1 st s).E i j =
      if i.val + j.val = s then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j := by rfl

/-- Entry of `YAtRound` after one `algBlockedInnerStage`. -/
theorem algBlockedInnerStage_YAtRound {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (s1 : ℕ) (st : ParallelState m n)
    (s : ℕ) (i : Fin m) (j : Fin n) :
    (algBlockedInnerStage L U rnd s1 st s).YAtRound i j =
      if i.val + j.val = s then st.Y i j else st.YAtRound i j := by rfl

/-- Entry of `C` after one `algBlockedInnerStage`. -/
theorem algBlockedInnerStage_C {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (s1 : ℕ) (st : ParallelState m n)
    (s : ℕ) (p : Fin m) (q : Fin n) :
    (algBlockedInnerStage L U rnd s1 st s).C p q =
      st.C p q +
        ∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 ≤ p ∧ p.val + q.val ≤ s1 then
            L p a.1 * (algBlockedInnerStage L U rnd s1 st s).E a.1 a.2
          else 0 := by rfl

/-- Entry of `Y` after one `algBlockedInnerStage`. -/
theorem algBlockedInnerStage_Y {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (s1 : ℕ) (st : ParallelState m n)
    (s : ℕ) (p : Fin m) (q : Fin n) :
    (algBlockedInnerStage L U rnd s1 st s).Y p q =
      st.Y p q +
        (∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 < p ∧ p.val + q.val ≤ s1 then
            L p a.1 * (algBlockedInnerStage L U rnd s1 st s).E a.1 a.2
          else 0) +
        (∑ a ∈ antiDiag m n s,
          if a.1 = p ∧ a.2 < q ∧ p.val + q.val ≤ s1 then
            (algBlockedInnerStage L U rnd s1 st s).C a.1 a.2 * U a.2 q
          else 0) := by rfl

/-- Post-block down flush and right flush of Algorithm 4 (`alg:blocked`, lines 21–29) for the
anti-diagonal block `[s0, s1]`, updating all trailing entries `p + q > s1`. -/
def algBlockedFlush {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (s0 s1 : ℕ) (st : ParallelState m n) : ParallelState m n :=
  let M : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      ∑ i : Fin m, if s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1 then L p i * st.E i q else 0
  let C' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦ if s1 < p.val + q.val then st.C p q + M p q else st.C p q
  let Y₁ : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦ if s1 < p.val + q.val then st.Y p q + M p q else st.Y p q
  let Y' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      if s1 < p.val + q.val then
        Y₁ p q +
          ∑ j : Fin n,
            if s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1 then C' p j * U j q else 0
      else Y₁ p q
  { Y := Y', C := C', YAtRound := st.YAtRound, Z := st.Z, E := st.E }

/-- `Z` is preserved by `algBlockedFlush`. -/
@[simp]
theorem algBlockedFlush_Z {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (s0 s1 : ℕ) (st : ParallelState m n) :
    (algBlockedFlush L U s0 s1 st).Z = st.Z := by rfl

/-- `E` is preserved by `algBlockedFlush`. -/
@[simp]
theorem algBlockedFlush_E {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (s0 s1 : ℕ) (st : ParallelState m n) :
    (algBlockedFlush L U s0 s1 st).E = st.E := by rfl

/-- `YAtRound` is preserved by `algBlockedFlush`. -/
@[simp]
theorem algBlockedFlush_YAtRound {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (s0 s1 : ℕ) (st : ParallelState m n) :
    (algBlockedFlush L U s0 s1 st).YAtRound = st.YAtRound := by rfl

/-- Entry of `C` after `algBlockedFlush`. -/
theorem algBlockedFlush_C {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (s0 s1 : ℕ) (st : ParallelState m n) (p : Fin m) (q : Fin n) :
    (algBlockedFlush L U s0 s1 st).C p q =
      if s1 < p.val + q.val then
        st.C p q +
          ∑ i : Fin m, if s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1 then L p i * st.E i q else 0
      else st.C p q := by rfl

/-- Entry of `Y` after `algBlockedFlush`. -/
theorem algBlockedFlush_Y {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (s0 s1 : ℕ) (st : ParallelState m n) (p : Fin m) (q : Fin n) :
    (algBlockedFlush L U s0 s1 st).Y p q =
      if s1 < p.val + q.val then
        (st.Y p q +
          ∑ i : Fin m,
            if s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1 then L p i * st.E i q else 0) +
          ∑ j : Fin n,
            if s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1 then
              (algBlockedFlush L U s0 s1 st).C p j * U j q
            else 0
      else st.Y p q := by
  simp only [algBlockedFlush, Matrix.of_apply]
  split_ifs <;> rfl

/-- Process one block `[s0, s1]` of consecutive anti-diagonals in Algorithm 4 (`alg:blocked`). -/
def algBlockedBlock {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (s0 s1 : ℕ) (st : ParallelState m n) : ParallelState m n :=
  let inner :=
    ((List.range (s1 + 1 - s0)).map (s0 + ·)).foldl (algBlockedInnerStage L U rnd s1) st
  algBlockedFlush L U s0 s1 inner

/-- Formula for `algBlockedBlock` as inner clipped stages followed by `algBlockedFlush`. -/
theorem algBlockedBlock_eq {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (s0 s1 : ℕ) (st : ParallelState m n) :
    algBlockedBlock L U rnd s0 s1 st =
      algBlockedFlush L U s0 s1
        (((List.range (s1 + 1 - s0)).map (s0 + ·)).foldl
          (algBlockedInnerStage L U rnd s1) st) := by rfl

/-- Number of anti-diagonal blocks of width `w` covering `m + n - 1` anti-diagonals. -/
def algBlockedNumBlocks (m n w : ℕ) : ℕ :=
  (antiDiagDepth m n + w - 1) / w

/-- Formula for `algBlockedNumBlocks`. -/
theorem algBlockedNumBlocks_eq (m n w : ℕ) :
    algBlockedNumBlocks m n w = (m + n - 1 + w - 1) / w := by
  rw [algBlockedNumBlocks, antiDiagDepth_eq]

/-- Run the first `k` blocks of Algorithm 4 (`alg:blocked`) with block width `w`. -/
def algBlockedRun {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (w k : ℕ) : ParallelState m n :=
  (List.range k).foldl
    (fun st b ↦
      let s0 := b * w
      let s1 := min (s0 + w - 1) (m + n - 2)
      algBlockedBlock L U rnd s0 s1 st)
    (ParallelState.init X)

/-- Zero blocks of `algBlockedRun` equals the initial state. -/
@[simp]
theorem algBlockedRun_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (w : ℕ) :
    algBlockedRun X L U rnd w 0 = ParallelState.init X := by
  simp [algBlockedRun]

/-- Recursive step of `algBlockedRun`. -/
theorem algBlockedRun_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (w k : ℕ) :
    algBlockedRun X L U rnd w (k + 1) =
      algBlockedBlock L U rnd (k * w) (min (k * w + w - 1) (m + n - 2))
        (algBlockedRun X L U rnd w k) := by
  simp [algBlockedRun, List.range_succ]

/-- Algorithm 4 (`alg:blocked`, Blocked GPTQ-2D) with block width `w`. -/
def algBlocked {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (w : ℕ) : ParallelState m n :=
  algBlockedRun X L U rnd w (algBlockedNumBlocks m n w)

/-- `algBlocked` runs `algBlockedNumBlocks m n w` blocks of `algBlockedRun`. -/
theorem algBlocked_eq_run {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (w : ℕ) :
    algBlocked X L U rnd w = algBlockedRun X L U rnd w (algBlockedNumBlocks m n w) := by rfl

end AlgBlocked

/-! ### Algorithm 5: Nested Column-Major Form (`alg:nested`) -/

section AlgNested

/-- Single column step `j` of Algorithm 5 (`alg:nested`, Nested column-major form): runs 1D
adaptive rounding on column `j` under `L` and propagates `(y - Y_{:, j}) U_{j, :}`
(`eq:nested-update`). -/
def algNestedCol {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (j : Fin n) : MatrixRoundState m n :=
  let res := alg1D (fun i ↦ st.Y i j) L rnd
  { Y := Matrix.of fun p q ↦ st.Y p q + (res.y p - st.Y p j) * U j q
    YAtRound := Matrix.of fun p q ↦ if q = j then res.yAtRound p else st.YAtRound p q
    Z := Matrix.of fun p q ↦ if q = j then res.z p else st.Z p q
    E := Matrix.of fun p q ↦ if q = j then res.e p else st.E p q }

/-- Entry of `Y` after one column step `algNestedCol`. -/
theorem algNestedCol_Y {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (j : Fin n) (p : Fin m) (q : Fin n) :
    (algNestedCol L U rnd st j).Y p q =
      st.Y p q + ((alg1D (fun i ↦ st.Y i j) L rnd).y p - st.Y p j) * U j q := by rfl

/-- Entry of `YAtRound` after one column step `algNestedCol`. -/
theorem algNestedCol_YAtRound {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (st : MatrixRoundState m n)
    (j : Fin n) (p : Fin m) (q : Fin n) :
    (algNestedCol L U rnd st j).YAtRound p q =
      if q = j then (alg1D (fun i ↦ st.Y i j) L rnd).yAtRound p else st.YAtRound p q := by rfl

/-- Entry of `Z` after one column step `algNestedCol`. -/
theorem algNestedCol_Z {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (j : Fin n) (p : Fin m) (q : Fin n) :
    (algNestedCol L U rnd st j).Z p q =
      if q = j then (alg1D (fun i ↦ st.Y i j) L rnd).z p else st.Z p q := by rfl

/-- Entry of `E` after one column step `algNestedCol`. -/
theorem algNestedCol_E {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : MatrixRoundState m n) (j : Fin n) (p : Fin m) (q : Fin n) :
    (algNestedCol L U rnd st j).E p q =
      if q = j then (alg1D (fun i ↦ st.Y i j) L rnd).e p else st.E p q := by rfl

/-- First `t` column steps of Algorithm 5 (`alg:nested`). -/
def algNestedPrefix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (t : ℕ) : MatrixRoundState m n :=
  ((List.finRange n).take t).foldl (algNestedCol L U rnd) (MatrixRoundState.init X)

/-- Zero column steps of `algNestedPrefix` equals the initial state. -/
@[simp]
theorem algNestedPrefix_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algNestedPrefix X L U rnd 0 = MatrixRoundState.init X := by
  simp [algNestedPrefix]

/-- Recursive step of `algNestedPrefix`. -/
theorem algNestedPrefix_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ)
    {t : ℕ} (ht : t < n) :
    algNestedPrefix X L U rnd (t + 1) =
      algNestedCol L U rnd (algNestedPrefix X L U rnd t) ⟨t, ht⟩ := by
  have hlen : t < (List.finRange n).length := by simp [ht]
  have hget : (List.finRange n)[t]? = some ⟨t, ht⟩ := by
    rw [List.getElem?_eq_getElem hlen]
    simp
  have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one, hget]
    rfl
  simp only [algNestedPrefix, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Algorithm 5 (`alg:nested`): sequential column-major nested adaptive rounding. -/
def algNested {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) : MatrixRoundState m n :=
  (List.finRange n).foldl (algNestedCol L U rnd) (MatrixRoundState.init X)

/-- Running all `n` columns of `algNestedPrefix` equals `algNested`. -/
theorem algNestedPrefix_full {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algNestedPrefix X L U rnd n = algNested X L U rnd := by
  have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  simp [algNestedPrefix, algNested, htake]

end AlgNested

/-! ### Algorithm 6: Implicit-`Y` Realizations (`alg:implicit`, `app:implicit`) -/

section AlgImplicit

/-- State of Algorithm 6 (`alg:implicit`), keeping only the left buffer `C = L E` and
reconstructing `Y_{ij} = X_{ij} + C_{i, 1:j} U_{1:j, j}` on demand. -/
@[ext]
structure ImplicitState (m n : ℕ) where
  /-- Left feedback buffer `C = L E`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Reconstructed corrected value `Y_{ij}` at rounding time. -/
  YAtRound : Matrix (Fin m) (Fin n) ℝ
  /-- Rounded integer matrix `Z`. -/
  Z : Matrix (Fin m) (Fin n) ℤ
  /-- Local rounding error matrix `E`. -/
  E : Matrix (Fin m) (Fin n) ℝ

/-- Initial state for Algorithm 6 (`C = 0`). -/
def ImplicitState.init (m n : ℕ) : ImplicitState m n where
  C := 0
  YAtRound := 0
  Z := 0
  E := 0

/-- Initial `C` of `ImplicitState` is zero. -/
@[simp]
theorem ImplicitState.init_C (m n : ℕ) : (ImplicitState.init m n).C = 0 := by rfl

/-- Initial `YAtRound` of `ImplicitState` is zero. -/
@[simp]
theorem ImplicitState.init_YAtRound (m n : ℕ) : (ImplicitState.init m n).YAtRound = 0 := by rfl

/-- Initial `Z` of `ImplicitState` is zero. -/
@[simp]
theorem ImplicitState.init_Z (m n : ℕ) : (ImplicitState.init m n).Z = 0 := by rfl

/-- Initial `E` of `ImplicitState` is zero. -/
@[simp]
theorem ImplicitState.init_E (m n : ℕ) : (ImplicitState.init m n).E = 0 := by rfl

/-- Single anti-diagonal stage `s` of Algorithm 6 (`alg:implicit`). -/
def algImplicitStage {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ImplicitState m n) (s : ℕ) : ImplicitState m n :=
  let yVal : Fin m → Fin n → ℝ := fun i j ↦
    X i j + ∑ q : Fin n, if q ≤ j then st.C i q * U q j else 0
  let YAt' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then yVal i j else st.YAtRound i j
  let Z' : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then rnd (yVal i j) else st.Z i j
  let E' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if i.val + j.val = s then (rnd (yVal i j) : ℝ) - yVal i j else st.E i j
  let C' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.C p q + ∑ a ∈ antiDiag m n s, if a.2 = q ∧ a.1 ≤ p then L p a.1 * E' a.1 a.2 else 0
  { C := C', YAtRound := YAt', Z := Z', E := E' }

/-- Entry of `YAtRound` after one stage of `algImplicitStage`. -/
theorem algImplicitStage_YAtRound {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ImplicitState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algImplicitStage X L U rnd st s).YAtRound i j =
      if i.val + j.val = s then
        X i j + ∑ q : Fin n, if q ≤ j then st.C i q * U q j else 0
      else st.YAtRound i j := by rfl

/-- Entry of `Z` after one stage of `algImplicitStage`. -/
theorem algImplicitStage_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ImplicitState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algImplicitStage X L U rnd st s).Z i j =
      if i.val + j.val = s then
        rnd (X i j + ∑ q : Fin n, if q ≤ j then st.C i q * U q j else 0)
      else st.Z i j := by rfl

/-- Entry of `E` after one stage of `algImplicitStage`. -/
theorem algImplicitStage_E {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ImplicitState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algImplicitStage X L U rnd st s).E i j =
      if i.val + j.val = s then
        (rnd (X i j + ∑ q : Fin n, if q ≤ j then st.C i q * U q j else 0) : ℝ) -
          (X i j + ∑ q : Fin n, if q ≤ j then st.C i q * U q j else 0)
      else st.E i j := by rfl

/-- Entry of `C` after one stage of `algImplicitStage`. -/
theorem algImplicitStage_C {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : ImplicitState m n) (s : ℕ) (p : Fin m) (q : Fin n) :
    (algImplicitStage X L U rnd st s).C p q =
      st.C p q +
        ∑ a ∈ antiDiag m n s,
          if a.2 = q ∧ a.1 ≤ p then L p a.1 * (algImplicitStage X L U rnd st s).E a.1 a.2
          else 0 := by rfl

/-- First `k` stages (`s = 0, ..., k - 1`) of Algorithm 6 (`alg:implicit`). -/
def algImplicitRun {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (k : ℕ) : ImplicitState m n :=
  (List.range k).foldl (algImplicitStage X L U rnd) (ImplicitState.init m n)

/-- Zero stages of `algImplicitRun` equals the initial state. -/
@[simp]
theorem algImplicitRun_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algImplicitRun X L U rnd 0 = ImplicitState.init m n := by
  simp [algImplicitRun]

/-- Recursive step of `algImplicitRun`. -/
theorem algImplicitRun_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (k : ℕ) :
    algImplicitRun X L U rnd (k + 1) =
      algImplicitStage X L U rnd (algImplicitRun X L U rnd k) k := by
  simp [algImplicitRun, List.range_succ]

/-- Algorithm 6 (`alg:implicit`): implicit-`Y` anti-diagonal sweep maintaining `C = L E`. -/
def algImplicit {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) : ImplicitState m n :=
  algImplicitRun X L U rnd (antiDiagDepth m n)

/-- `algImplicit` runs `antiDiagDepth m n` stages of `algImplicitRun`. -/
theorem algImplicit_eq_run {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algImplicit X L U rnd = algImplicitRun X L U rnd (antiDiagDepth m n) := by rfl

/-- State of the symmetric right-buffer implicit-`Y` realization maintaining `D = E U`
(`app:implicit`). -/
@[ext]
structure RightBufferState (m n : ℕ) where
  /-- Right feedback buffer `D = E U`. -/
  D : Matrix (Fin m) (Fin n) ℝ
  /-- Reconstructed corrected value `Y_{ij}` at rounding time. -/
  YAtRound : Matrix (Fin m) (Fin n) ℝ
  /-- Rounded integer matrix `Z`. -/
  Z : Matrix (Fin m) (Fin n) ℤ
  /-- Local rounding error matrix `E`. -/
  E : Matrix (Fin m) (Fin n) ℝ

/-- Initial state for the right-buffer implicit-`Y` realization (`D = 0`). -/
def RightBufferState.init (m n : ℕ) : RightBufferState m n where
  D := 0
  YAtRound := 0
  Z := 0
  E := 0

/-- Initial `D` of `RightBufferState` is zero. -/
@[simp]
theorem RightBufferState.init_D (m n : ℕ) : (RightBufferState.init m n).D = 0 := by rfl

/-- Initial `YAtRound` of `RightBufferState` is zero. -/
@[simp]
theorem RightBufferState.init_YAtRound (m n : ℕ) : (RightBufferState.init m n).YAtRound = 0 := by
  rfl

/-- Initial `Z` of `RightBufferState` is zero. -/
@[simp]
theorem RightBufferState.init_Z (m n : ℕ) : (RightBufferState.init m n).Z = 0 := by rfl

/-- Initial `E` of `RightBufferState` is zero. -/
@[simp]
theorem RightBufferState.init_E (m n : ℕ) : (RightBufferState.init m n).E = 0 := by rfl

/-- Single anti-diagonal stage `s` of the symmetric right-buffer implicit-`Y` algorithm
(`D = E U`). -/
def algImplicitRightStage {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : RightBufferState m n) (s : ℕ) : RightBufferState m n :=
  let yVal : Fin m → Fin n → ℝ := fun i j ↦
    X i j + ∑ p : Fin m, if p ≤ i then L i p * st.D p j else 0
  let YAt' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then yVal i j else st.YAtRound i j
  let Z' : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i.val + j.val = s then rnd (yVal i j) else st.Z i j
  let E' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if i.val + j.val = s then (rnd (yVal i j) : ℝ) - yVal i j else st.E i j
  let D' : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun p q ↦
      st.D p q + ∑ a ∈ antiDiag m n s, if a.1 = p ∧ a.2 ≤ q then E' a.1 a.2 * U a.2 q else 0
  { D := D', YAtRound := YAt', Z := Z', E := E' }

/-- Entry of `YAtRound` after one stage of `algImplicitRightStage`. -/
theorem algImplicitRightStage_YAtRound {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : RightBufferState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algImplicitRightStage X L U rnd st s).YAtRound i j =
      if i.val + j.val = s then
        X i j + ∑ p : Fin m, if p ≤ i then L i p * st.D p j else 0
      else st.YAtRound i j := by rfl

/-- Entry of `Z` after one stage of `algImplicitRightStage`. -/
theorem algImplicitRightStage_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : RightBufferState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algImplicitRightStage X L U rnd st s).Z i j =
      if i.val + j.val = s then
        rnd (X i j + ∑ p : Fin m, if p ≤ i then L i p * st.D p j else 0)
      else st.Z i j := by rfl

/-- Entry of `E` after one stage of `algImplicitRightStage`. -/
theorem algImplicitRightStage_E {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : RightBufferState m n) (s : ℕ) (i : Fin m) (j : Fin n) :
    (algImplicitRightStage X L U rnd st s).E i j =
      if i.val + j.val = s then
        (rnd (X i j + ∑ p : Fin m, if p ≤ i then L i p * st.D p j else 0) : ℝ) -
          (X i j + ∑ p : Fin m, if p ≤ i then L i p * st.D p j else 0)
      else st.E i j := by rfl

/-- Entry of `D` after one stage of `algImplicitRightStage`. -/
theorem algImplicitRightStage_D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (st : RightBufferState m n) (s : ℕ) (p : Fin m) (q : Fin n) :
    (algImplicitRightStage X L U rnd st s).D p q =
      st.D p q +
        ∑ a ∈ antiDiag m n s,
          if a.1 = p ∧ a.2 ≤ q then (algImplicitRightStage X L U rnd st s).E a.1 a.2 * U a.2 q
          else 0 := by rfl

/-- First `k` stages (`s = 0, ..., k - 1`) of the right-buffer implicit-`Y` algorithm. -/
def algImplicitRightRun {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) (k : ℕ) : RightBufferState m n :=
  (List.range k).foldl (algImplicitRightStage X L U rnd) (RightBufferState.init m n)

/-- Zero stages of `algImplicitRightRun` equals the initial state. -/
@[simp]
theorem algImplicitRightRun_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algImplicitRightRun X L U rnd 0 = RightBufferState.init m n := by
  simp [algImplicitRightRun]

/-- Recursive step of `algImplicitRightRun`. -/
theorem algImplicitRightRun_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) (k : ℕ) :
    algImplicitRightRun X L U rnd (k + 1) =
      algImplicitRightStage X L U rnd (algImplicitRightRun X L U rnd k) k := by
  simp [algImplicitRightRun, List.range_succ]

/-- Symmetric right-buffer implicit-`Y` anti-diagonal sweep maintaining `D = E U` (`app:implicit`).
-/
def algImplicitRight {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (rnd : ℝ → ℤ) : RightBufferState m n :=
  algImplicitRightRun X L U rnd (antiDiagDepth m n)

/-- `algImplicitRight` runs `antiDiagDepth m n` stages of `algImplicitRightRun`. -/
theorem algImplicitRight_eq_run {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    algImplicitRight X L U rnd = algImplicitRightRun X L U rnd (antiDiagDepth m n) := by rfl

end AlgImplicit

end Papers.arxiv_2607_27042
