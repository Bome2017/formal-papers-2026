module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.Codec
public import Papers.arxiv_2607_22524.SignMagnitude
public import Papers.arxiv_2607_22524.Bezout
public import Papers.arxiv_2607_22524.MatrixExec
public import Papers.arxiv_2607_22524.HermiteKernel
public import Papers.arxiv_2607_22524.SmithPass
public import Papers.arxiv_2607_22524.Smith

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Polynomial Closure Calculus, Appendix A.4 Degree Ledger, and Theorem 2.1

Formalizes the bivariate polynomial envelope calculus (`PolyEnvelope`), all 44 rows of the
Appendix A.4 degree ledger (`tab:degreeledger`), the transparent polynomial degree and coefficient
witnesses `d_c = 2,150,687` and `d_o = 98,990` (`eq:reduceddegrees`), and Theorem 2.1
(`machine_checked_endpoint`, `verifiedSmithPolynomialBitCost`) for Junye Ji, *Machine-Checked
Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form in Lean 4* (`arXiv:2607.22524`),
Sections 2.3, 8, and Appendix A.4.

## Main definitions

* `polyBase`: bivariate polynomial base `base(n, b) = n + b + 2`.
* `PolyEnvelope`: certified bivariate monomial upper bound `f n b ≤ polyBase n b ^ deg`.
* `execEnvelope`, `outputEnvelope`: closed envelopes for `closedExecBound` and
  `fun n b ↦ outputEncodingBound n (outputEntryWidth n b)`.
* `smithCostPolynomialDegree`, `smithCostPolynomialCoefficient`,
  `smithOutputPolynomialDegree`, `smithOutputPolynomialCoefficient`: explicit constants
  `d_c = 2,150,687`, `C_c = 2 ^ d_c`, `d_o = 98,990`, `C_o = 2 ^ d_o`.
* `VerifiedSmithExecution`, `verifiedSmithPolynomialBitCost`: bundled machine-checked endpoint
  returning the execution and all Theorem 2.1 certificates.

## Main results

* `smithCostPolynomialDegree_eq`, `smithOutputPolynomialDegree_eq`: definitional reduction
  witnesses `d_c = 2150687` and `d_o = 98990` (`rfl`).
* `machine_checked_endpoint`: Theorem 2.1 (`thm:main`, `eq:maincost`, `eq:mainoutput`).
* `witness_2x2`, `witness_3x3_zero_pivot`: concrete non-degenerate intended-domain witnesses.

## References

* Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
  in Lean 4*, `arXiv:2607.22524`, Sections 2.3, 8, and Appendix A.4.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Bivariate polynomial envelope calculus (Section 8, `eq:degrules`) -/

/-- Bivariate polynomial base `base(n, b) = n + b + 2` (Section 8). -/
@[expose] def polyBase (n b : ℕ) : ℕ :=
  n + b + 2

/-- A certified bivariate polynomial envelope `f n b ≤ (n + b + 2) ^ deg` (Section 8). -/
structure PolyEnvelope (f : ℕ → ℕ → ℕ) where
  /-- Transparent monomial degree. -/
  deg : ℕ
  /-- Uniform domination proof for all `(n, b)`. -/
  bound : ∀ n b, f n b ≤ polyBase n b ^ deg

/-- Constant envelope: `const a` receives degree `a` (`eq:degrules`). -/
@[expose] def PolyEnvelope.const (a : ℕ) : PolyEnvelope (fun _ _ ↦ a) where
  deg := a
  bound n b :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by unfold polyBase; omega) a)

/-- First projection `(n, b) ↦ n` has degree `1`. -/
@[expose] def PolyEnvelope.projN : PolyEnvelope (fun n _ ↦ n) where
  deg := 1
  bound n b := by unfold polyBase; rw [Nat.pow_one]; omega

/-- Second projection `(n, b) ↦ b` has degree `1`. -/
@[expose] def PolyEnvelope.projB : PolyEnvelope (fun _ b ↦ b) where
  deg := 1
  bound n b := by unfold polyBase; rw [Nat.pow_one]; omega

/-- Pointwise domination preserves envelope degree. -/
@[expose] def PolyEnvelope.of_le {f g : ℕ → ℕ → ℕ} (eg : PolyEnvelope g)
    (hle : ∀ n b, f n b ≤ g n b) : PolyEnvelope f where
  deg := eg.deg
  bound n b := le_trans (hle n b) (eg.bound n b)

/-- Addition rule: `deg (f + g) = max (deg f) (deg g) + 1` (`eq:degrules`). -/
@[expose] def PolyEnvelope.add {f g : ℕ → ℕ → ℕ}
    (ef : PolyEnvelope f) (eg : PolyEnvelope g) :
    PolyEnvelope (fun n b ↦ f n b + g n b) where
  deg := Nat.max ef.deg eg.deg + 1
  bound n b := by
    set B := polyBase n b
    have hB : 2 ≤ B := by unfold B polyBase; omega
    have hpos : 0 < B := by unfold B polyBase; omega
    have hf : f n b ≤ B ^ Nat.max ef.deg eg.deg :=
      le_trans (ef.bound n b) (Nat.pow_le_pow_right hpos (le_max_left _ _))
    have hg : g n b ≤ B ^ Nat.max ef.deg eg.deg :=
      le_trans (eg.bound n b) (Nat.pow_le_pow_right hpos (le_max_right _ _))
    calc f n b + g n b
        ≤ B ^ Nat.max ef.deg eg.deg + B ^ Nat.max ef.deg eg.deg := Nat.add_le_add hf hg
      _ = B ^ Nat.max ef.deg eg.deg * 2 := by rw [Nat.mul_two]
      _ ≤ B ^ Nat.max ef.deg eg.deg * B := Nat.mul_le_mul_left _ hB
      _ = B ^ (Nat.max ef.deg eg.deg + 1) := (Nat.pow_succ _ _).symm

/-- Multiplication rule: `deg (f * g) = deg f + deg g` (`eq:degrules`). -/
@[expose] def PolyEnvelope.mul {f g : ℕ → ℕ → ℕ}
    (ef : PolyEnvelope f) (eg : PolyEnvelope g) :
    PolyEnvelope (fun n b ↦ f n b * g n b) where
  deg := ef.deg + eg.deg
  bound n b := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (ef.bound n b) (eg.bound n b)

/-- Maximum rule: `deg (max f g) = max (deg f) (deg g)` (`eq:degrules`). -/
@[expose] def PolyEnvelope.max {f g : ℕ → ℕ → ℕ}
    (ef : PolyEnvelope f) (eg : PolyEnvelope g) :
    PolyEnvelope (fun n b ↦ Nat.max (f n b) (g n b)) where
  deg := Nat.max ef.deg eg.deg
  bound n b := by
    have hpos : 0 < polyBase n b := by unfold polyBase; omega
    exact max_le
      (le_trans (ef.bound n b) (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      (le_trans (eg.bound n b) (Nat.pow_le_pow_right hpos (le_max_right _ _)))

/-- Fixed power rule: `deg (f ^ a) = a * deg f` (`eq:degrules`). -/
@[expose] def PolyEnvelope.pow {f : ℕ → ℕ → ℕ} (ef : PolyEnvelope f) (a : ℕ) :
    PolyEnvelope (fun n b ↦ f n b ^ a) where
  deg := a * ef.deg
  bound n b := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (ef.bound n b) a

/-- Truncated subtraction rule: `deg (f - g) = deg f`. -/
@[expose] def PolyEnvelope.sub {f : ℕ → ℕ → ℕ} (ef : PolyEnvelope f) (g : ℕ → ℕ → ℕ) :
    PolyEnvelope (fun n b ↦ f n b - g n b) where
  deg := ef.deg
  bound n b := le_trans (Nat.sub_le _ _) (ef.bound n b)

/-- Binary bit-length rule: `deg (Nat.size ∘ f) = max (deg f) 1 + 1` (`eq:degrules`). -/
@[expose] def PolyEnvelope.size {f : ℕ → ℕ → ℕ} (ef : PolyEnvelope f) :
    PolyEnvelope (fun n b ↦ (f n b).size) where
  deg := Nat.max ef.deg 1 + 1
  bound n b := by
    have hpos : 0 < polyBase n b := by unfold polyBase; omega
    have hle : (f n b).size ≤ f n b := Nat.size_le.mpr Nat.lt_two_pow_self
    have h1 : f n b ≤ polyBase n b ^ ef.deg := ef.bound n b
    have h2 : ef.deg ≤ Nat.max ef.deg 1 + 1 := Nat.le_succ_of_le (le_max_left _ _)
    exact le_trans (le_trans hle h1) (Nat.pow_le_pow_right hpos h2)

/-- Substitution rule: `deg (h(f, g)) = (max (deg f) (deg g) + 2) * deg h` (`eq:degrules`). -/
@[expose] def PolyEnvelope.subst {h f g : ℕ → ℕ → ℕ}
    (eh : PolyEnvelope h) (ef : PolyEnvelope f) (eg : PolyEnvelope g) :
    PolyEnvelope (fun n b ↦ h (f n b) (g n b)) where
  deg := (Nat.max ef.deg eg.deg + 2) * eh.deg
  bound n b := by
    set B := polyBase n b
    set m := Nat.max ef.deg eg.deg
    have hB : 2 ≤ B := by unfold B polyBase; omega
    have hpos : 0 < B := by unfold B polyBase; omega
    have hf : f n b ≤ B ^ m :=
      le_trans (ef.bound n b) (Nat.pow_le_pow_right hpos (le_max_left _ _))
    have hg : g n b ≤ B ^ m :=
      le_trans (eg.bound n b) (Nat.pow_le_pow_right hpos (le_max_right _ _))
    have h2m : 2 ≤ 2 * B ^ m := by
      have hbm : 1 ≤ B ^ m := Nat.one_le_pow m B hpos
      omega
    have hbase : polyBase (f n b) (g n b) ≤ B ^ (m + 2) := by
      unfold polyBase
      have h4 : 4 ≤ B * B := Nat.mul_le_mul hB hB
      calc f n b + g n b + 2
          ≤ B ^ m + B ^ m + 2 * B ^ m := by omega
        _ = B ^ m * 4 := by omega
        _ ≤ B ^ m * (B * B) := Nat.mul_le_mul_left _ h4
        _ = B ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    calc h (f n b) (g n b)
        ≤ polyBase (f n b) (g n b) ^ eh.deg := eh.bound (f n b) (g n b)
      _ ≤ (B ^ (m + 2)) ^ eh.deg := Nat.pow_le_pow_left hbase eh.deg
      _ = B ^ ((m + 2) * eh.deg) := (Nat.pow_mul B (m + 2) eh.deg).symm

/-- Additive dimension recursion rule: `f 0 b ≤ base 0 b` and
`f (d + 1) b ≤ f d b + step (d + 1) b` yields degree `max (deg base) (deg step) + 2`
(Section 8). -/
@[expose] def PolyEnvelope.dimRec {f base step : ℕ → ℕ → ℕ}
    (eb : PolyEnvelope base) (es : PolyEnvelope step)
    (h0 : ∀ b, f 0 b ≤ base 0 b)
    (hs : ∀ d b, f (d + 1) b ≤ f d b + step (d + 1) b) :
    PolyEnvelope f where
  deg := Nat.max eb.deg es.deg + 2
  bound n b := by
    have hind : ∀ d, f d b ≤ base 0 b + d * polyBase d b ^ es.deg := by
      intro d
      induction d with
      | zero => simpa using h0 b
      | succ k ih =>
        have hstep : step (k + 1) b ≤ polyBase (k + 1) b ^ es.deg := es.bound (k + 1) b
        have hmono : polyBase k b ^ es.deg ≤ polyBase (k + 1) b ^ es.deg :=
          Nat.pow_le_pow_left (by unfold polyBase; omega) es.deg
        have hmul : k * polyBase k b ^ es.deg ≤ k * polyBase (k + 1) b ^ es.deg :=
          Nat.mul_le_mul_left k hmono
        have hsucc : (k + 1) * polyBase (k + 1) b ^ es.deg =
            k * polyBase (k + 1) b ^ es.deg + polyBase (k + 1) b ^ es.deg :=
          Nat.succ_mul k _
        have hk := hs k b
        omega
    set B := polyBase n b
    set m := Nat.max eb.deg es.deg
    have hB : 2 ≤ B := by unfold B polyBase; omega
    have hpos : 0 < B := by unfold B polyBase; omega
    have hb0 : base 0 b ≤ B ^ m := by
      have h1 : base 0 b ≤ polyBase 0 b ^ eb.deg := eb.bound 0 b
      have h2 : polyBase 0 b ^ eb.deg ≤ B ^ eb.deg :=
        Nat.pow_le_pow_left (by unfold B polyBase; omega) eb.deg
      have h3 : B ^ eb.deg ≤ B ^ m := Nat.pow_le_pow_right hpos (le_max_left _ _)
      exact le_trans (le_trans h1 h2) h3
    have hnB : n ≤ B := by unfold B polyBase; omega
    have hes : B ^ es.deg ≤ B ^ m := Nat.pow_le_pow_right hpos (le_max_right _ _)
    have hterm : n * B ^ es.deg ≤ B ^ (m + 1) := by
      calc n * B ^ es.deg
          ≤ B * B ^ m := Nat.mul_le_mul hnB hes
        _ = B ^ m * B := Nat.mul_comm _ _
        _ = B ^ (m + 1) := (Nat.pow_succ B m).symm
    have hbm1 : B ^ m ≤ B ^ (m + 1) := Nat.pow_le_pow_right hpos (Nat.le_succ m)
    calc f n b
        ≤ base 0 b + n * B ^ es.deg := hind n
      _ ≤ B ^ (m + 1) + B ^ (m + 1) := Nat.add_le_add (le_trans hb0 hbm1) hterm
      _ = B ^ (m + 1) * 2 := by rw [Nat.mul_two]
      _ ≤ B ^ (m + 1) * B := Nat.mul_le_mul_left _ hB
      _ = B ^ (m + 2) := (Nat.pow_succ B (m + 1)).symm

/-! ### Reusable structural envelope builders (Table `tab:degreeledger`, rows 1--6) -/

/-- Structural `addCost` envelope builder at arbitrary operand envelopes. -/
@[expose] def addCostAt {x y : ℕ → ℕ → ℕ} (ex : PolyEnvelope x) (ey : PolyEnvelope y) :
    PolyEnvelope (fun n b ↦ addCost (x n b) (y n b)) :=
  (PolyEnvelope.const 1).add
    ((PolyEnvelope.const 2).mul (((ex.add ey).add (PolyEnvelope.const 1)).pow 2))

/-- Structural `mulCost` envelope builder at arbitrary operand envelopes. -/
@[expose] def mulCostAt {x y : ℕ → ℕ → ℕ} (ex : PolyEnvelope x) (ey : PolyEnvelope y) :
    PolyEnvelope (fun n b ↦ mulCost (x n b) (y n b)) :=
  (PolyEnvelope.const 1).add
    (ey.mul ((PolyEnvelope.const 1).add
      ((((PolyEnvelope.const 2).mul ex).add ey).add (PolyEnvelope.const 2) |>.pow 2)))

/-- Structural `divCost` envelope builder at arbitrary operand envelopes. -/
@[expose] def divCostAt {x y : ℕ → ℕ → ℕ} (ex : PolyEnvelope x) (ey : PolyEnvelope y) :
    PolyEnvelope (fun n b ↦ divCost (x n b) (y n b)) :=
  ((((PolyEnvelope.const 8).add
      (ex.mul ((PolyEnvelope.const 3).add ((PolyEnvelope.const 2).mul ey)))).add
      ((PolyEnvelope.const 3).mul ex)).add
      ((PolyEnvelope.const 3).mul ey))

/-- Structural `dotTermBound` envelope builder at arbitrary dimension/width envelopes. -/
@[expose] def dotTermAt {dn l r : ℕ → ℕ → ℕ}
    (edn : PolyEnvelope dn) (el : PolyEnvelope l) (er : PolyEnvelope r) :
    PolyEnvelope (fun n b ↦ dotTermBound (dn n b) (l n b) (r n b)) :=
  (mulCostAt el er).add
    (addCostAt (el.add er) (edn.mul ((el.add er).add (PolyEnvelope.const 1))))

/-- Structural `matMulBound` envelope builder. -/
@[expose] def matMulAt {dn l r : ℕ → ℕ → ℕ}
    (edn : PolyEnvelope dn) (el : PolyEnvelope l) (er : PolyEnvelope r) :
    PolyEnvelope (fun n b ↦ matMulBound (dn n b) (l n b) (r n b)) :=
  (edn.pow 3).mul (dotTermAt edn el er)

/-- Structural `compBound` envelope builder. -/
@[expose] def compAt {dn l r : ℕ → ℕ → ℕ}
    (edn : PolyEnvelope dn) (el : PolyEnvelope l) (er : PolyEnvelope r) :
    PolyEnvelope (fun n b ↦ compBound (dn n b) (l n b) (r n b)) :=
  ((PolyEnvelope.const 2).mul (matMulAt edn el er)).add
    ((PolyEnvelope.const 2).mul (matMulAt edn er el))

/-- Structural `denseReplayBound` envelope builder. -/
@[expose] def denseReplayAt {dn s wb wf wi : ℕ → ℕ → ℕ}
    (edn : PolyEnvelope dn) (es : PolyEnvelope s)
    (ewb : PolyEnvelope wb) (ewf : PolyEnvelope wf) (ewi : PolyEnvelope wi) :
    PolyEnvelope (fun n b ↦ denseReplayBound (dn n b) (s n b) (wb n b) (wf n b) (wi n b)) :=
  let erho := (edn.size.add ewf).add ewi
  es.mul ((matMulAt edn erho ewb).add ((PolyEnvelope.const 2).mul (matMulAt edn erho erho)))

/-! ### Full 44-row degree ledger (Appendix A.4, Table `tab:degreeledger`) -/

/-- Row 1: `addCost` (degree `9`). -/
@[expose] def addCostEnvelope : PolyEnvelope addCost :=
  addCostAt PolyEnvelope.projN PolyEnvelope.projB

/-- Row 2: `mulCost` (degree `13`). -/
@[expose] def mulCostEnvelope : PolyEnvelope mulCost :=
  mulCostAt PolyEnvelope.projN PolyEnvelope.projB

/-- Row 3: `divCost` (degree `11`). -/
@[expose] def divCostEnvelope : PolyEnvelope divCost :=
  divCostAt PolyEnvelope.projN PolyEnvelope.projB

/-- Row 4: `dotTermBound n b b` (degree `16`). -/
@[expose] def dotTermEnvelope : PolyEnvelope (fun n b ↦ dotTermBound n b b) :=
  dotTermAt PolyEnvelope.projN PolyEnvelope.projB PolyEnvelope.projB

/-- Row 5: `matMulBound n b b` (degree `19`). -/
@[expose] def matMulEnvelope : PolyEnvelope (fun n b ↦ matMulBound n b b) :=
  matMulAt PolyEnvelope.projN PolyEnvelope.projB PolyEnvelope.projB

/-- Row 6: `compBound n b b` (degree `22`). -/
@[expose] def compEnvelope : PolyEnvelope (fun n b ↦ compBound n b b) :=
  compAt PolyEnvelope.projN PolyEnvelope.projB PolyEnvelope.projB

/-- Row 7: `detWidthBound` `D` (degree `5`). -/
@[expose] def detWidthEnvelope : PolyEnvelope detWidthBound :=
  (PolyEnvelope.projN.mul (PolyEnvelope.projN.size.add PolyEnvelope.projB)).add
    (PolyEnvelope.const 2)

/-- Row 8: `birdIterWidth n b n` `I` (degree `7`). -/
@[expose] def birdIterEnvelope : PolyEnvelope (fun n b ↦ birdIterWidth n b n) :=
  ((PolyEnvelope.projN.mul
      ((PolyEnvelope.projN.size.add PolyEnvelope.projB).add (PolyEnvelope.const 3))).add
      PolyEnvelope.projB).add (PolyEnvelope.const 2)

/-- Row 9: `birdEntryCost n b (birdIterWidth n b n)` `E_det` (degree `34`). -/
@[expose] def birdEntryEnvelope :
    PolyEnvelope (fun n b ↦ birdEntryCost n b (birdIterWidth n b n)) :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  let ec := birdIterEnvelope
  let eDelta := en.mul (ec.add (PolyEnvelope.const 1))
  let eTheta := en.mul ((ec.add eb).add (PolyEnvelope.const 1))
  (((((en.mul (addCostAt ec eDelta)).add (PolyEnvelope.const 1)).add
      (mulCostAt eDelta eb)).add
      (en.mul (dotTermAt en ec eb))).add
      (addCostAt (eDelta.add eb) eTheta)).add
      (mulCostAt (PolyEnvelope.const 1) eDelta)

/-- Row 10: `detExecBound` `Det` (degree `38`). -/
@[expose] def detExecEnvelope : PolyEnvelope detExecBound :=
  ((PolyEnvelope.projN.pow 3).mul birdEntryEnvelope).add
    (mulCostAt (PolyEnvelope.const 1) birdIterEnvelope)

/-- Row 11: `principalStageWidth` `P_stage` (degree `19`). -/
@[expose] def principalStageEnvelope : PolyEnvelope principalStageWidth :=
  let et := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  let em := ((et.add (PolyEnvelope.const 1)).mul
    ((et.add (PolyEnvelope.const 1)).add (eb.add (PolyEnvelope.const 1)))).add
    (PolyEnvelope.const 2)
  let eo := (eb.add (PolyEnvelope.const 1)).add em
  let ec := ((PolyEnvelope.const 2).mul (eo.add (PolyEnvelope.const 1))).add (PolyEnvelope.const 1)
  let er := ((PolyEnvelope.const 2).add ec).add eo
  let eh := ((eb.add (PolyEnvelope.const 1)).add em).add er
  let ei := (eh.add (PolyEnvelope.const 1)).add
    ((et.mul (er.add (PolyEnvelope.const 3))).add (PolyEnvelope.const 1))
  (ei.add (PolyEnvelope.const 1)).add (em.add (PolyEnvelope.const 1))

/-- Row 12: `principalStageBoundary` `g` (degree `7`). -/
@[expose] def principalBoundaryEnvelope : PolyEnvelope principalStageBoundary :=
  let et := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  ((((PolyEnvelope.const 2).mul eb).add ((PolyEnvelope.const 2).mul et)).add
    (((PolyEnvelope.const 2).mul et).mul (et.add eb))).add (PolyEnvelope.const 4)

/-- Row 13: `principalMatrixWidth` `P` (degree `172`). -/
@[expose] def principalMatrixEnvelope : PolyEnvelope principalMatrixWidth :=
  (PolyEnvelope.projB.add (PolyEnvelope.const 1)).add
    (principalStageEnvelope.subst PolyEnvelope.projN principalBoundaryEnvelope)

/-- Row 14: `principalMulWidth` `U_P` (degree `175`). -/
@[expose] def principalMulEnvelope : PolyEnvelope principalMulWidth :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  (((en.add principalMatrixEnvelope).add (en.mul (en.add eb))).add
    (PolyEnvelope.const 2)).of_le fun n b ↦ by
      cases n with
      | zero => simp [principalMulWidth_zero]
      | succ k =>
        rw [principalMulWidth_succ]
        have h1 : k * (k + b) ≤ (k + 1) * ((k + 1) + b) :=
          Nat.mul_le_mul (Nat.le_succ k) (by omega)
        omega

/-- Row 15: `principalInvWidth` `I_P` (degree `176`). -/
@[expose] def principalInvEnvelope : PolyEnvelope principalInvWidth :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  (((en.add eb).add (en.mul (en.add principalMatrixEnvelope))).add
    (PolyEnvelope.const 2)).of_le fun n b ↦ by
      cases n with
      | zero => simp [principalInvWidth_zero]
      | succ k =>
        rw [principalInvWidth_succ]
        have h1 : k * (k + principalMatrixWidth (k + 1) b) ≤
            (k + 1) * ((k + 1) + principalMatrixWidth (k + 1) b) :=
          Nat.mul_le_mul (Nat.le_succ k) (by omega)
        omega

/-- Row 16: `colMatrixWidth` `B_C` (degree `10`). -/
@[expose] def colMatrixEnvelope : PolyEnvelope colMatrixWidth :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  ((eb.add (en.mul ((en.size.add
      ((PolyEnvelope.const 2).mul (eb.add (PolyEnvelope.const 1)))).add
      (PolyEnvelope.const 6)))).add (PolyEnvelope.const 1)).of_le fun n b ↦ by
    cases n with
    | zero => simp [colMatrixWidth_zero]
    | succ k =>
      rw [colMatrixWidth_succ]
      have h1 : k * ((k + 1).size + 2 * (b + 1) + 6) ≤
          (k + 1) * ((k + 1).size + 2 * (b + 1) + 6) :=
        Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega

/-- Row 17: `colMulWidth` `U_C` (degree `16`). -/
@[expose] def colMulEnvelope : PolyEnvelope colMulWidth :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  ((en.size.add colMatrixEnvelope).add
    (detWidthEnvelope.subst (en.sub (fun _ _ ↦ 1)) eb)).of_le fun n b ↦ by
      cases n with
      | zero => simp [colMulWidth_zero]
      | succ k => rw [colMulWidth_succ]; simp

/-- Row 18: `colInvWidth` `I_C` (degree `61`). -/
@[expose] def colInvEnvelope : PolyEnvelope colInvWidth :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  ((en.size.add eb).add
    (detWidthEnvelope.subst (en.sub (fun _ _ ↦ 1)) colMatrixEnvelope)).of_le fun n b ↦ by
      cases n with
      | zero => simp [colInvWidth_zero]
      | succ k => rw [colInvWidth_succ]; simp

/-- Row 19: `xgcdBound` `X` (degree `39`). -/
@[expose] def xgcdEnvelope : PolyEnvelope (fun _ w ↦ xgcdBound w) :=
  let ew := PolyEnvelope.projB
  let ecX := (PolyEnvelope.const 2).mul (ew.add (PolyEnvelope.const 2))
  let erX := (ew.add ((PolyEnvelope.const 2).mul ecX)).add (PolyEnvelope.const 2)
  let eRX := ((((((PolyEnvelope.const 2).mul ew).add (PolyEnvelope.const 2)).add
    (divCostAt erX ew)).add
    (mulCostAt (erX.add (PolyEnvelope.const 1)) ew)).add
    (addCostAt erX ((erX.add (PolyEnvelope.const 1)).add ew)))
  let eEX := ((((PolyEnvelope.const 1).add (divCostAt ew ew)).add
    (mulCostAt (ew.add (PolyEnvelope.const 1)) ecX)).add
    (addCostAt ecX ((ew.add (PolyEnvelope.const 1)).add ecX)))
  (PolyEnvelope.const 3).add
    ((((PolyEnvelope.const 2).mul ew).add (PolyEnvelope.const 1)).mul (eEX.add eRX))

/-- Row 20: `scalarBound` `Scalar` (degree `42`). -/
@[expose] def scalarEnvelope : PolyEnvelope (fun _ w ↦ scalarBound w) :=
  let ew := PolyEnvelope.projB
  (((xgcdEnvelope.add (PolyEnvelope.const 1)).add
    ((PolyEnvelope.const 3).mul (divCostAt ew ew))).add (PolyEnvelope.const 1))

/-- Row 21: Principal dense replay (degree `551`). -/
@[expose] def principalDenseEnvelope :
    PolyEnvelope (fun n b ↦ denseReplayBound n (n ^ 3)
      (principalMatrixWidth n b) (principalMulWidth n b) (principalInvWidth n b)) :=
  denseReplayAt PolyEnvelope.projN (PolyEnvelope.projN.pow 3)
    principalMatrixEnvelope principalMulEnvelope principalInvEnvelope

/-- Row 22: `phnfBound` `PHNF` (degree `7,312`). -/
@[expose] def phnfEnvelope : PolyEnvelope phnfBound :=
  ((PolyEnvelope.projN.pow 3).mul
    (scalarEnvelope.subst PolyEnvelope.projN principalMatrixEnvelope)).add
    principalDenseEnvelope

/-- Row 23: `prepBound` `Prep` (degree `118`). -/
@[expose] def prepEnvelope : PolyEnvelope prepBound :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  let estep := en.mul ((detExecEnvelope.subst (en.sub (fun _ _ ↦ 1)) eb).add
    (PolyEnvelope.const 1))
  PolyEnvelope.dimRec (PolyEnvelope.const 0) estep
    (fun _ ↦ le_refl 0)
    (fun d b ↦ by
      rw [prepBound_succ]
      simp only [Nat.add_sub_cancel]
      omega)

/-- Row 24: `preparedBound` `Prepared` (degree `7,315`). -/
@[expose] def preparedEnvelope : PolyEnvelope preparedBound :=
  let en := PolyEnvelope.projN
  (((prepEnvelope.add phnfEnvelope).add
    (matMulAt en principalMulEnvelope (PolyEnvelope.const 1))).add
    (matMulAt en (PolyEnvelope.const 1) principalInvEnvelope))

/-- Row 25: `columnBound` `Column` (degree `205`). -/
@[expose] def columnEnvelope : PolyEnvelope columnBound :=
  let en := PolyEnvelope.projN
  (en.mul scalarEnvelope).add
    (denseReplayAt en en colMatrixEnvelope colMulEnvelope colInvEnvelope)

/-- Row 26a: `clearBound` `Clear` (degree `22`). -/
@[expose] def clearEnvelope : PolyEnvelope clearBound :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  ((en.sub (fun _ _ ↦ 1)).mul (divCostAt eb eb)).add
    (matMulAt en (eb.add (PolyEnvelope.const 1)) eb)

/-- Row 26b: `injectBound` `Inject` (degree `19`). -/
@[expose] def injectEnvelope : PolyEnvelope injectBound :=
  matMulAt PolyEnvelope.projN PolyEnvelope.projB (PolyEnvelope.const 1)

/-- Row 27: `passTransformRaw k (w + 1) w` `t₀` (degree `244`). -/
@[expose] def passTransformRawEnvelope :
    PolyEnvelope (fun k w ↦ passTransformRaw k (w + 1) w) :=
  let ek := PolyEnvelope.projN
  let ew := PolyEnvelope.projB
  let ek1 := ek.add (PolyEnvelope.const 1)
  let ew1 := ew.add (PolyEnvelope.const 1)
  let ebL := colMatrixEnvelope.subst ek1 ew1
  let eUC := colMulEnvelope.subst ek1 ew1
  let eIC := colInvEnvelope.subst ek1 ew1
  let ePM := (ek1.size.add ew).add (detWidthEnvelope.subst ek ebL)
  let ePI := (ek1.size.add ebL).add (detWidthEnvelope.subst ek ew)
  (eUC.max eIC).max (ePM.max ePI)

/-- Row 28: `passBound k (w + 1) w` `Pass` (degree `307,232`). -/
@[expose] def passEnvelope : PolyEnvelope (fun k w ↦ passBound k (w + 1) w) :=
  let ek := PolyEnvelope.projN
  let ew := PolyEnvelope.projB
  let ek1 := ek.add (PolyEnvelope.const 1)
  let ew1 := ew.add (PolyEnvelope.const 1)
  let ebL := colMatrixEnvelope.subst ek1 ew1
  let et := (PolyEnvelope.const 1).max passTransformRawEnvelope
  ((columnEnvelope.subst ek1 ew1).add (preparedEnvelope.subst ek1 ebL)).add
    (compAt ek1 et et)

/-- Row 29a: `stabFactorWidth` `F` (degree `244`). -/
@[expose] def stabFactorEnvelope : PolyEnvelope stabFactorWidth :=
  passTransformRawEnvelope.max (PolyEnvelope.projB.add (PolyEnvelope.const 1))

/-- Row 29b: `stabCompWidth` `W_comp` (degree `245`). -/
@[expose] def stabCompEnvelope : PolyEnvelope stabCompWidth :=
  (PolyEnvelope.projN.add (PolyEnvelope.const 1)).size.add stabFactorEnvelope

/-- Row 30: `stabTransformWidth` `R` (degree `740`). -/
@[expose] def stabTransformEnvelope : PolyEnvelope stabTransformWidth :=
  let ed := PolyEnvelope.projN
  let ew := PolyEnvelope.projB
  (((PolyEnvelope.const 3).mul ew).add (PolyEnvelope.const 2)).mul
    (stabCompEnvelope.subst (ed.sub (fun _ _ ↦ 1)) ew)

/-- Row 31: `stabExecWidth` `t_s` (degree `743`). -/
@[expose] def stabExecEnvelope : PolyEnvelope stabExecWidth :=
  PolyEnvelope.projN.size.add ((PolyEnvelope.const 2).mul stabTransformEnvelope)

/-- Row 32: `stabCompCost` `Comp_s` (degree `2,246`). -/
@[expose] def stabCompCostEnvelope : PolyEnvelope stabCompCost :=
  compAt PolyEnvelope.projN stabExecEnvelope stabExecEnvelope

/-- Row 33: `levelBound` `Level` (degree `307,236`). -/
@[expose] def levelEnvelope : PolyEnvelope levelBound :=
  let ed := PolyEnvelope.projN
  let ew := PolyEnvelope.projB
  let eSearch := (PolyEnvelope.const 2).add (divCostAt ew ew)
  let ePassAtPred : PolyEnvelope (fun d w ↦ passBound (d - 1) (w + 1) w) :=
    passEnvelope.of_le fun d _ ↦ passBound_mono (Nat.sub_le d 1) (le_refl _) (le_refl _)
  ((((((ed.sub (fun _ _ ↦ 1)).mul eSearch).add
      (((ed.sub (fun _ _ ↦ 1)).pow 2).mul eSearch)).add
      ePassAtPred).add
      clearEnvelope).add
      injectEnvelope).add
      ((PolyEnvelope.const 3).mul stabCompCostEnvelope)

/-- Row 34: `stabBound` `Stab` (degree `307,238`). -/
@[expose] def stabEnvelope : PolyEnvelope stabBound :=
  (PolyEnvelope.projB.add (PolyEnvelope.const 1)).mul levelEnvelope

/-- Row 35: `smithTransformWidth` `Tr` (degree `744`, step degree `742`). -/
@[expose] def smithTransformEnvelope : PolyEnvelope smithTransformWidth :=
  let estep := (PolyEnvelope.projN.size.add stabTransformEnvelope).add (PolyEnvelope.const 1)
  PolyEnvelope.dimRec (PolyEnvelope.const 0) estep
    (fun _ ↦ le_refl 0)
    (fun d w ↦ by
      rw [smithTransformWidth_succ]
      have hmax : max 1 (smithTransformWidth d w) ≤ smithTransformWidth d w + 1 := by omega
      omega)

/-- Row 36: `workWidth` `W` (degree `5`). -/
@[expose] def workWidthEnvelope : PolyEnvelope workWidth :=
  PolyEnvelope.projB.max detWidthEnvelope

/-- Row 37: `certWidthBound` `Cert` (degree `5,208`). -/
@[expose] def certWidthEnvelope : PolyEnvelope certWidthBound :=
  smithTransformEnvelope.subst PolyEnvelope.projN workWidthEnvelope

/-- Row 38: Outer certificate composition `Comp(d, R(d, w), max 1 (Tr(d - 1, w)))`
(degree `6,709`). -/
@[expose] def outerCompEnvelope :
    PolyEnvelope (fun d w ↦ compBound d (stabTransformWidth d w)
      (max 1 (smithTransformWidth (d - 1) w))) :=
  let ed := PolyEnvelope.projN
  let ew := PolyEnvelope.projB
  compAt ed stabTransformEnvelope
    ((PolyEnvelope.const 1).max (smithTransformEnvelope.subst (ed.sub (fun _ _ ↦ 1)) ew))

/-- Row 39: Smith recursion step `Stab(d, w) + OuterComp(d, w)` (degree `307,239`). -/
@[expose] def smithStepEnvelope :
    PolyEnvelope (fun d w ↦ stabBound d w +
      compBound d (stabTransformWidth d w) (max 1 (smithTransformWidth (d - 1) w))) :=
  stabEnvelope.add outerCompEnvelope

/-- Row 40: `smithWorkBound` `Smith` (degree `307,241`). -/
@[expose] def smithWorkEnvelope : PolyEnvelope smithWorkBound :=
  PolyEnvelope.dimRec (PolyEnvelope.const 0) smithStepEnvelope
    (fun _ ↦ le_refl 0)
    (fun d w ↦ by
      rw [smithWorkBound_succ]
      simp only [Nat.add_sub_cancel]
      omega)

/-- Row 41: Final execution cost envelope `closedExecBound` `Exec` (degree `2,150,687`). -/
@[expose] def execEnvelope : PolyEnvelope closedExecBound :=
  smithWorkEnvelope.subst PolyEnvelope.projN workWidthEnvelope

/-- Row 42: `matrixEncodingBound` `L_mat` (degree `11`). -/
@[expose] def matrixEncodingEnvelope : PolyEnvelope matrixEncodingBound :=
  let en := PolyEnvelope.projN
  let eb := PolyEnvelope.projB
  ((PolyEnvelope.const 2).mul
    ((((PolyEnvelope.const 2).mul en.size).add (PolyEnvelope.const 2)).add
      ((en.pow 2).mul ((PolyEnvelope.const 2).mul (eb.add (PolyEnvelope.const 2)))))).add
    (PolyEnvelope.const 2)

/-- Row 43: `outputEncodingBound` `L_out` (degree `19`). -/
@[expose] def outputEncodingEnvelope : PolyEnvelope outputEncodingBound :=
  ((PolyEnvelope.const 2).mul ((PolyEnvelope.const 5).mul matrixEncodingEnvelope)).add
    (PolyEnvelope.const 2)

/-- Row 44a: `outputEntryWidth` `b_out` (degree `5,208`). -/
@[expose] def outputEntryEnvelope : PolyEnvelope outputEntryWidth :=
  detWidthEnvelope.max certWidthEnvelope

/-- Row 44b: Final five-matrix output length envelope
`fun n b ↦ outputEncodingBound n (outputEntryWidth n b)` (degree `98,990`). -/
@[expose] def outputEnvelope :
    PolyEnvelope (fun n b ↦ outputEncodingBound n (outputEntryWidth n b)) :=
  outputEncodingEnvelope.subst PolyEnvelope.projN outputEntryEnvelope

/-! ### Explicit polynomial degree and coefficient witnesses (`eq:reduceddegrees`) -/

/-- Explicit polynomial degree `d_c = 2,150,687` for arithmetic bit cost (Section 2.3). -/
@[expose] def smithCostPolynomialDegree : ℕ :=
  execEnvelope.deg

/-- Explicit polynomial coefficient `C_c = 2 ^ d_c` for arithmetic bit cost (Section 2.3). -/
def smithCostPolynomialCoefficient : ℕ :=
  2 ^ smithCostPolynomialDegree

/-- Explicit polynomial degree `d_o = 98,990` for output binary encoding length (Section 2.3). -/
@[expose] def smithOutputPolynomialDegree : ℕ :=
  outputEnvelope.deg

/-- Explicit polynomial coefficient `C_o = 2 ^ d_o` for output binary encoding length
(Section 2.3). -/
def smithOutputPolynomialCoefficient : ℕ :=
  2 ^ smithOutputPolynomialDegree

/-- Definitional reduction witness `d_c = 2,150,687` (`eq:reduceddegrees`, `eq:costdegreecalc`). -/
theorem smithCostPolynomialDegree_eq : smithCostPolynomialDegree = 2150687 := rfl

/-- Definitional reduction witness `d_o = 98,990` (`eq:reduceddegrees`,
`eq:outputdegreecalc`). -/
theorem smithOutputPolynomialDegree_eq : smithOutputPolynomialDegree = 98990 := rfl

/-- Explicit power identity `C_c = 2 ^ d_c` (`main.tex:254`). -/
theorem smithCostPolynomialCoefficient_eq :
    smithCostPolynomialCoefficient = 2 ^ smithCostPolynomialDegree := by
  unfold smithCostPolynomialCoefficient
  exact Eq.refl _

/-- Explicit power identity `C_o = 2 ^ d_o` (`main.tex:256`). -/
theorem smithOutputPolynomialCoefficient_eq :
    smithOutputPolynomialCoefficient = 2 ^ smithOutputPolynomialDegree := by
  unfold smithOutputPolynomialCoefficient
  exact Eq.refl _

/-- Explicit numerical identity `C_c = 2 ^ 2150687` (`main.tex:280`). -/
theorem smithCostPolynomialCoefficient_val :
    smithCostPolynomialCoefficient = 2 ^ 2150687 := by
  rw [smithCostPolynomialCoefficient_eq, smithCostPolynomialDegree_eq]

/-- Explicit numerical identity `C_o = 2 ^ 98990` (`main.tex:280`). -/
theorem smithOutputPolynomialCoefficient_val :
    smithOutputPolynomialCoefficient = 2 ^ 98990 := by
  rw [smithOutputPolynomialCoefficient_eq, smithOutputPolynomialDegree_eq]

/-- Definitional reduction witnesses for the key intermediate degrees in Section 8 and
Table `tab:degreeledger`. -/
theorem key_ledger_degrees :
    smithTransformEnvelope.deg = 744 ∧
    workWidthEnvelope.deg = 5 ∧
    certWidthEnvelope.deg = 5208 ∧
    passEnvelope.deg = 307232 ∧
    stabEnvelope.deg = 307238 ∧
    outerCompEnvelope.deg = 6709 ∧
    smithWorkEnvelope.deg = 307241 ∧
    matrixEncodingEnvelope.deg = 11 ∧
    outputEncodingEnvelope.deg = 19 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Theorem 2.1: Machine-checked endpoint (`thm:main`) -/

/-- Univariate domination helper: `polyBase n (matrixBitLength A) ^ d ≤ 2 ^ d * (L + 1) ^ d`
where `L = (encodeMatrix ⟨n, A⟩).length` (Section 8, `main.tex:827-832`). -/
theorem polyBase_pow_le_encodeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    polyBase n (matrixBitLength A) ^ d ≤
      2 ^ d * ((encodeMatrix ⟨n, A⟩).length + 1) ^ d := by
  have h1 : polyBase n (matrixBitLength A) ≤ 2 * (matrixBinarySize ⟨n, A⟩ + 1) :=
    polyBase_le_two_mul_matrixBinarySize_succ A
  have h2 : matrixBinarySize ⟨n, A⟩ ≤ (encodeMatrix ⟨n, A⟩).length :=
    matrixBinarySize_le_encodeMatrix_length ⟨n, A⟩
  have h3 : polyBase n (matrixBitLength A) ≤ 2 * ((encodeMatrix ⟨n, A⟩).length + 1) := by omega
  calc polyBase n (matrixBitLength A) ^ d
      ≤ (2 * ((encodeMatrix ⟨n, A⟩).length + 1)) ^ d := Nat.pow_le_pow_left h3 d
    _ = 2 ^ d * ((encodeMatrix ⟨n, A⟩).length + 1) ^ d := Nat.mul_pow 2 _ d

/-- **Theorem 2.1 (Machine-checked endpoint, `thm:main`, `main.tex:259--271`)**:
For every `n : ℕ` and every `A : Matrix (Fin n) (Fin n) ℤ` with `A.det ≠ 0`, the instrumented
Kannan--Bachem execution `(d, tr) := kannanBachemExec A hA` returns `(S, U, U⁻¹, V, V⁻¹)`
satisfying `eq:forward`--`eq:vinv`, `IsSmithNormalForm S`, canonicality
`S = canonicalSmithMatrix A hA`, fixed-polynomial arithmetic bit cost (`eq:maincost`), and
fixed-polynomial output binary encoding length (`eq:mainoutput`). -/
theorem machine_checked_endpoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    let res := kannanBachemExec A hA
    let d := res.1
    let tr := res.2
    d.leftMul * A * d.rightMul = d.smith ∧
    d.leftInv * d.smith * d.rightInv = A ∧
    (d.leftInv * d.leftMul = 1 ∧ d.leftMul * d.leftInv = 1) ∧
    (d.rightInv * d.rightMul = 1 ∧ d.rightMul * d.rightInv = 1) ∧
    IsSmithNormalForm d.smith ∧
    d.smith = canonicalSmithMatrix A hA ∧
    traceCost tr ≤
      smithCostPolynomialCoefficient *
        ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithCostPolynomialDegree ∧
    (encodeOutput d.toPacked).length ≤
      smithOutputPolynomialCoefficient *
        ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithOutputPolynomialDegree := by
  have hfc := strong_functional_correctness A hA
  have hta := trace_alignment_and_closed_bounds A hA
  set b := matrixBitLength A
  have hcost : traceCost (kannanBachemExec A hA).2 ≤
      smithCostPolynomialCoefficient *
        ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithCostPolynomialDegree := by
    rw [smithCostPolynomialCoefficient_eq]
    calc traceCost (kannanBachemExec A hA).2
        ≤ closedExecBound n b := hta.2.2.1
      _ ≤ polyBase n b ^ smithCostPolynomialDegree := execEnvelope.bound n b
      _ ≤ 2 ^ smithCostPolynomialDegree *
            ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithCostPolynomialDegree :=
          polyBase_pow_le_encodeMatrix A smithCostPolynomialDegree
  have hout : (encodeOutput (kannanBachemExec A hA).1.toPacked).length ≤
      smithOutputPolynomialCoefficient *
        ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithOutputPolynomialDegree := by
    rw [smithOutputPolynomialCoefficient_eq]
    have hlen : (encodeOutput (kannanBachemExec A hA).1.toPacked).length ≤
        outputEncodingBound n (outputEntryWidth n b) :=
      encodeOutput_length_le (r := (kannanBachemExec A hA).1.toPacked)
        hta.2.2.2.1 hta.2.2.2.2.1 hta.2.2.2.2.2.1 hta.2.2.2.2.2.2.1 hta.2.2.2.2.2.2.2
    calc (encodeOutput (kannanBachemExec A hA).1.toPacked).length
        ≤ outputEncodingBound n (outputEntryWidth n b) := hlen
      _ ≤ polyBase n b ^ smithOutputPolynomialDegree := outputEnvelope.bound n b
      _ ≤ 2 ^ smithOutputPolynomialDegree *
            ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithOutputPolynomialDegree :=
          polyBase_pow_le_encodeMatrix A smithOutputPolynomialDegree
  exact ⟨hfc.2.1.forward, hfc.2.1.backward,
    ⟨hfc.2.1.left_inv_mul, hfc.2.1.left_mul_inv⟩,
    ⟨hfc.2.1.right_inv_mul, hfc.2.1.right_mul_inv⟩,
    hfc.2.2.1, hfc.2.2.2, hcost, hout⟩

/-- Bundled formal endpoint structure returning the execution `(data, trace)` together with all
Theorem 2.1 proofs (`main.tex:282`). -/
structure VerifiedSmithExecution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) where
  /-- Five-matrix output `(S, U, U⁻¹, V, V⁻¹)`. -/
  data : SmithData n
  /-- Flat arithmetic trace of the execution. -/
  trace : List ArithCharge
  /-- Alignment with the pure Kannan--Bachem computation. -/
  eq_pure : data = kannanBachemPure A hA
  /-- Alignment with the instrumented execution. -/
  eq_exec : (data, trace) = kannanBachemExec A hA
  /-- Two-sided unimodular equivalence certificate (`eq:forward`--`eq:vinv`). -/
  cert : IsTwoSidedCert A data
  /-- Output `S` is in normalized Smith normal form. -/
  is_snf : IsSmithNormalForm data.smith
  /-- Output `S` equals the canonical reference Smith matrix. -/
  eq_canonical : data.smith = canonicalSmithMatrix A hA
  /-- Fixed-polynomial arithmetic bit cost bound (`eq:maincost`). -/
  cost_bound : traceCost trace ≤
    smithCostPolynomialCoefficient *
      ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithCostPolynomialDegree
  /-- Fixed-polynomial five-matrix output encoding length bound (`eq:mainoutput`). -/
  output_bound : (encodeOutput data.toPacked).length ≤
    smithOutputPolynomialCoefficient *
      ((encodeMatrix ⟨n, A⟩).length + 1) ^ smithOutputPolynomialDegree

/-- Formal endpoint `verifiedSmithPolynomialBitCost` (`main.tex:282`), returning the execution
and every certificate summarized in Theorem 2.1. -/
def verifiedSmithPolynomialBitCost {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    VerifiedSmithExecution A hA :=
  let res := kannanBachemExec A hA
  let hend := machine_checked_endpoint A hA
  let hfc := strong_functional_correctness A hA
  { data := res.1
    trace := res.2
    eq_pure := hfc.1
    eq_exec := rfl
    cert := hfc.2.1
    is_snf := hend.2.2.2.2.1
    eq_canonical := hend.2.2.2.2.2.1
    cost_bound := hend.2.2.2.2.2.2.1
    output_bound := hend.2.2.2.2.2.2.2 }

/-! ### Concrete non-degenerate intended-domain witnesses -/

/-- Concrete `2 × 2` nonsingular matrix witness (`A = !![2, 4; 3, 3]`, `det A = -6 ≠ 0`)
demonstrating joint non-vacuity of `machine_checked_endpoint` and matrix codec round-trip. -/
theorem witness_2x2 :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 3, 3]
    ∃ hA : A.det ≠ 0,
      let res := kannanBachemExec A hA
      IsTwoSidedCert A res.1 ∧
      IsSmithNormalForm res.1.smith ∧
      res.1.smith = canonicalSmithMatrix A hA ∧
      traceCost res.2 ≤
        smithCostPolynomialCoefficient *
          ((encodeMatrix ⟨2, A⟩).length + 1) ^ smithCostPolynomialDegree ∧
      (encodeOutput res.1.toPacked).length ≤
        smithOutputPolynomialCoefficient *
          ((encodeMatrix ⟨2, A⟩).length + 1) ^ smithOutputPolynomialDegree ∧
      decodeMatrixPrefix (encodeMatrix ⟨2, A⟩) = some (⟨2, A⟩, []) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 3, 3]
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hend := machine_checked_endpoint A hA
  have hfc := strong_functional_correctness A hA
  exact ⟨hA, hfc.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2.1,
    hend.2.2.2.2.2.2.1, hend.2.2.2.2.2.2.2,
    by simpa using decodeMatrixPrefix_encodeMatrix_append ⟨2, A⟩ []⟩

/-- Concrete `3 × 3` nonsingular matrix witness with zero leading minor (`A 0 0 = 0`,
`det A = -30 ≠ 0`), exercising row preparation and full Kannan--Bachem reduction. -/
theorem witness_3x3_zero_pivot :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, 0; 3, 0, 0; 0, 0, 5]
    A 0 0 = 0 ∧
    ∃ hA : A.det ≠ 0,
      let res := kannanBachemExec A hA
      IsTwoSidedCert A res.1 ∧
      IsSmithNormalForm res.1.smith ∧
      res.1.smith = canonicalSmithMatrix A hA ∧
      traceCost res.2 ≤
        smithCostPolynomialCoefficient *
          ((encodeMatrix ⟨3, A⟩).length + 1) ^ smithCostPolynomialDegree := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, 0; 3, 0, 0; 0, 0, 5]
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [A]
  have hend := machine_checked_endpoint A hA
  have hfc := strong_functional_correctness A hA
  exact ⟨rfl, hA, hfc.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2.1, hend.2.2.2.2.2.2.1⟩

end Papers.arxiv_2607_22524

end
