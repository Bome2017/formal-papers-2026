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
public import Papers.arxiv_2607_22524.SignMagnitude
public import Papers.arxiv_2607_22524.Bezout
public import Papers.arxiv_2607_22524.MatrixExec
public import Papers.arxiv_2607_22524.HermiteKernel
public import Papers.arxiv_2607_22524.PrincipalHnf
public import Papers.arxiv_2607_22524.SmithPass

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pivot Stabilization, Outer Kannan--Bachem Recursion, and Core Correctness/Work Theorems

Formalizes pivot stabilization (`stabilizeFromPure`, `stabilizeFromExec`, `fullStabilizePure`,
`fullStabilizeExec`) using binary-size descent via Lemma 5.1 (`binary_size_bridge`), the outer
Kannan--Bachem Smith normal form recursion (`kannanBachemPure`, `kannanBachemExec`),
Proposition 4.1 (`strong_functional_correctness`), Proposition 6.1 (`trace_alignment`), and the
closed recursive work and output-entry-width bounds (`Exec`, `Cert`, `b_out`) for Junye Ji,
*Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form in Lean 4*
(`arXiv:2607.22524`), Sections 3.4--3.5, 4, 5, 6.2, and 7.3--7.4.

## Main definitions

* `PassContract`, `IsStablePivot`: entry contract and postcondition of pivot stabilization.
* `stabilizeFromPure`, `stabilizeFromExec`, `stabilizeFromPasses`: well-founded pivot
  stabilization loop and its pass counter.
* `fullStabilizePure`, `fullStabilizeExec`: full single-pivot stabilization (initial pass +
  stabilization loop + certificate composition).
* `liftMatrix`, `liftSmithData`: adjoining a stabilized pivot `p` onto a lower-right certificate.
* `kannanBachemPure`, `kannanBachemExec`: pure and instrumented executable Kannan--Bachem
  Smith normal form reduction.

## Main results

* `passes_stabilizeFrom_le`: stabilization executes at most `(A 0 0).natAbs.size` passes
  (Section 5).
* `stabilizeFromExec_spec`, `fullStabilizeExec_spec`: alignment, stability, certificate widths
  `≤ R(d, w)`, and trace cost `≤ Stab(d, w)`.
* `kannanBachemExec_spec`: alignment, two-sided certificate, `IsSmithNormalForm`, certificate
  widths `≤ Tr(d, w)`, and trace cost `≤ Smith(d, w)`.
* `strong_functional_correctness` (Proposition 4.1): functional correctness, certificate
  identities, `IsSmithNormalForm`, and canonicality `S = canonicalSmithMatrix A hA`.
* `kannanBachemExec_closed_bounds` (Proposition 6.1 & Section 7.4): trace alignment,
  `traceCost ≤ closedExecBound n b`, and all five output matrices bounded by `outputEntryWidth n b`.

## References

* Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
  in Lean 4*, `arXiv:2607.22524`, Sections 3.4--3.5, 4, 5, 6.2, 7.3--7.4.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Pass entry contract, stable-pivot postcondition, and binary-size descent -/

/-- Entry contract produced by a Smith pass (`sec:stabilize`): nonsingular matrix with strictly
positive normalized pivot `A 0 0` and cleared first row. -/
structure PassContract {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) : Prop where
  /-- Matrix is nonsingular. -/
  det_ne_zero : A.det ≠ 0
  /-- Pivot `A 0 0` is strictly positive (nonzero and normalized). -/
  pivot_pos : 0 < A 0 0
  /-- First row vanishes away from the pivot. -/
  row0_zero : ∀ j : Fin (k + 1), j ≠ 0 → A 0 j = 0

/-- Full stable-pivot postcondition (`sec:stabilize`): positive normalized pivot, cleared first
row and first column, and pivot dividing every lower-right entry. -/
structure IsStablePivot {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) : Prop where
  /-- Pivot `M 0 0` is strictly positive. -/
  pivot_pos : 0 < M 0 0
  /-- First row vanishes away from the pivot. -/
  row0_zero : ∀ j : Fin (k + 1), j ≠ 0 → M 0 j = 0
  /-- First column vanishes away from the pivot. -/
  col0_zero : ∀ i : Fin (k + 1), i ≠ 0 → M i 0 = 0
  /-- Pivot divides every entry of the lower-right block. -/
  pivot_dvd_lower : ∀ i j : Fin (k + 1), i ≠ 0 → j ≠ 0 → M 0 0 ∣ M i j

/-- Proper positive divisor descent (`eq:halving`--`eq:sizedescent`, Lemma 5.1):
if `0 < q`, `0 < p`, `q ∣ p`, `q ∣ e`, and `¬ p ∣ e`, then `2 * q.natAbs ≤ p.natAbs` and
`q.natAbs.size < p.natAbs.size`. -/
theorem proper_divisor_size_lt {p q e : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hqp : q ∣ p) (hqe : q ∣ e) (hndvd : ¬ p ∣ e) :
    2 * q.natAbs ≤ p.natAbs ∧ q.natAbs.size < p.natAbs.size := by
  obtain ⟨c, hc⟩ := hqp
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    have : q * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) hle
    omega
  have hc_ne_one : c ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hc
    exact hndvd (hc ▸ hqe)
  have hc_ge_two : 2 ≤ c.natAbs := by omega
  have hhalf : 2 * q.natAbs ≤ p.natAbs := by
    rw [hc, Int.natAbs_mul, mul_comm 2 q.natAbs]
    exact Nat.mul_le_mul_left q.natAbs hc_ge_two
  exact ⟨hhalf, binary_size_bridge (Int.natAbs_pos.mpr (ne_of_gt hq)) hhalf⟩

/-! ### Pivot stabilization loop (pure, instrumented, and pass counter) -/

private theorem passContract_of_smithPassPure {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hA : A.det ≠ 0) :
    let P := smithPassPure A hA
    IsTwoSidedCert A P ∧ PassContract P.smith ∧ ∀ i : Fin (k + 1), P.smith 0 0 ∣ A i 0 := by
  have hsp := smithPassExec_spec hA (le_refl (matrixBitLength A))
    (le_refl (integerBitLength A.det))
  dsimp only at hsp
  rw [smithPassExec_val A hA] at hsp
  exact ⟨hsp.1, ⟨hsp.1.det_ne_zero hA, hsp.2.1, hsp.2.2.1⟩, hsp.2.2.2.1⟩

private theorem clearFirstColumnPure_props {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hc : PassContract A)
    (hnone : searchBelowPivotPure A k (le_refl k) = none) :
    let C := clearFirstColumnPure A
    IsTwoSidedCert A C ∧
    C.smith 0 0 = A 0 0 ∧
    (∀ j : Fin (k + 1), j ≠ 0 → C.smith 0 j = 0) ∧
    (∀ i : Fin (k + 1), i ≠ 0 → C.smith i 0 = 0) ∧
    (∀ i j : Fin (k + 1), i ≠ 0 → j ≠ 0 → C.smith i j = A i j) := by
  have hsb := searchBelowPivotExec_spec (le_refl (matrixBitLength A)) k (le_refl k)
  have hdvd : ∀ i : Fin (k + 1), i ≠ 0 → A 0 0 ∣ A i 0 := by
    intro i hi
    exact hsb.2.2.1 (by rw [hsb.1, hnone]) i (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
      (Nat.le_of_lt_succ i.isLt)
  have hcl := clearFirstColumnExec_spec (le_refl (matrixBitLength A)) hc.row0_zero hdvd
  dsimp only at hcl
  rw [clearFirstColumnExec_val A] at hcl
  exact ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1⟩

private theorem injectWitnessPure_props {k : ℕ}
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hrow0 : ∀ j : Fin (k + 1), j ≠ 0 → C 0 j = 0)
    (hcol0 : ∀ i : Fin (k + 1), i ≠ 0 → C i 0 = 0)
    (col : Fin (k + 1)) (hcol : col ≠ 0) :
    let I := injectWitnessPure C col hcol
    IsTwoSidedCert C I ∧ I.smith 0 0 = C 0 0 ∧
    ∀ i : Fin (k + 1), i ≠ 0 → I.smith i 0 = C i col := by
  have hI := injectWitnessExec_spec (le_refl (matrixBitLength C)) hrow0 hcol0 col hcol
  dsimp only at hI
  rw [injectWitnessExec_val C col hcol] at hI
  exact ⟨hI.1, hI.2.1, hI.2.2.1⟩

/-- Pure pivot stabilization loop (`sec:stabilize`), terminating by well-founded recursion on
`(A 0 0).natAbs.size` via `proper_divisor_size_lt`. -/
def stabilizeFromPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hc : PassContract A) : SmithData (k + 1) :=
  match h1 : searchBelowPivotPure A k (le_refl k) with
  | some r =>
      let P := smithPassPure A hc.det_ne_zero
      have hP := passContract_of_smithPassPure A hc.det_ne_zero
      have hsb := searchBelowPivotExec_spec (le_refl (matrixBitLength A)) k (le_refl k)
      have hr_ndvd : ¬ A 0 0 ∣ A r 0 := (hsb.2.1 r (by rw [hsb.1, h1])).2
      have hdec : (P.smith 0 0).natAbs.size < (A 0 0).natAbs.size :=
        (proper_divisor_size_lt hc.pivot_pos hP.2.1.pivot_pos (hP.2.2 0) (hP.2.2 r) hr_ndvd).2
      certComposePure P (stabilizeFromPure P.smith hP.2.1)
  | none =>
      let C := clearFirstColumnPure A
      match h2 : searchLowerRightPure C.smith k (le_refl k) with
      | none => C
      | some (r, col) =>
          have hC := clearFirstColumnPure_props A hc h1
          have hslr := searchLowerRightExec_spec (le_refl (matrixBitLength C.smith)) k (le_refl k)
          have hrc := hslr.2.1 r col (by rw [hslr.1, h2])
          let I := injectWitnessPure C.smith col hrc.2.1
          have hI := injectWitnessPure_props C.smith hC.2.2.1 hC.2.2.2.1 col hrc.2.1
          have hI_det : I.smith.det ≠ 0 := hI.1.det_ne_zero (hC.1.det_ne_zero hc.det_ne_zero)
          let P := smithPassPure I.smith hI_det
          have hP := passContract_of_smithPassPure I.smith hI_det
          have hI00 : I.smith 0 0 = A 0 0 := hI.2.1.trans hC.2.1
          have hIr0 : I.smith r 0 = C.smith r col := hI.2.2 r hrc.1
          have hndvd : ¬ A 0 0 ∣ C.smith r col := hC.2.1 ▸ hrc.2.2
          have hdec : (P.smith 0 0).natAbs.size < (A 0 0).natAbs.size :=
            (proper_divisor_size_lt hc.pivot_pos hP.2.1.pivot_pos
              (hI00 ▸ hP.2.2 0) (hIr0 ▸ hP.2.2 r) hndvd).2
          certComposePure C (certComposePure I
            (certComposePure P (stabilizeFromPure P.smith hP.2.1)))
termination_by (A 0 0).natAbs.size

/-- Instrumented pivot stabilization loop returning `(SmithData (k + 1), trace)`
(`sec:stabilize`, Table `tab:stabledger`). -/
def stabilizeFromExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hc : PassContract A) : SmithData (k + 1) × List ArithCharge :=
  let sb := searchBelowPivotExec A k (le_refl k)
  match h1 : sb.1 with
  | some r =>
      let P := smithPassExec A hc.det_ne_zero
      have hP := smithPassExec_spec hc.det_ne_zero (le_refl (matrixBitLength A))
        (le_refl (integerBitLength A.det))
      have hsb := searchBelowPivotExec_spec (le_refl (matrixBitLength A)) k (le_refl k)
      have hcP : PassContract P.1.smith := ⟨hP.1.det_ne_zero hc.det_ne_zero, hP.2.1, hP.2.2.1⟩
      have hdec : (P.1.smith 0 0).natAbs.size < (A 0 0).natAbs.size :=
        (proper_divisor_size_lt hc.pivot_pos hcP.pivot_pos
          (hP.2.2.2.1 0) (hP.2.2.2.1 r) (hsb.2.1 r h1).2).2
      let S := stabilizeFromExec P.1.smith hcP
      let comp := certComposeExec P.1 S.1
      (comp.1, sb.2 ++ P.2 ++ S.2 ++ comp.2)
  | none =>
      let C := clearFirstColumnExec A
      let slr := searchLowerRightExec C.1.smith k (le_refl k)
      match h2 : slr.1 with
      | none =>
          (C.1, sb.2 ++ C.2 ++ slr.2)
      | some (r, col) =>
          have hsb := searchBelowPivotExec_spec (le_refl (matrixBitLength A)) k (le_refl k)
          have h1p : searchBelowPivotPure A k (le_refl k) = none := by rw [← hsb.1, h1]
          have hC := clearFirstColumnPure_props A hc h1p
          have hCeq : C.1 = clearFirstColumnPure A := clearFirstColumnExec_val A
          have hslr := searchLowerRightExec_spec (le_refl (matrixBitLength C.1.smith)) k (le_refl k)
          have hrc := hslr.2.1 r col h2
          let I := injectWitnessExec C.1.smith col hrc.2.1
          have hI := injectWitnessExec_spec (le_refl (matrixBitLength C.1.smith))
            (hCeq ▸ hC.2.2.1) (hCeq ▸ hC.2.2.2.1) col hrc.2.1
          have hI_det : I.1.smith.det ≠ 0 :=
            hI.1.det_ne_zero ((hCeq ▸ hC.1).det_ne_zero hc.det_ne_zero)
          let P := smithPassExec I.1.smith hI_det
          have hP := smithPassExec_spec hI_det (le_refl (matrixBitLength I.1.smith))
            (le_refl (integerBitLength I.1.smith.det))
          have hcP : PassContract P.1.smith := ⟨hP.1.det_ne_zero hI_det, hP.2.1, hP.2.2.1⟩
          have hI00 : I.1.smith 0 0 = A 0 0 := hI.2.1.trans (hCeq ▸ hC.2.1)
          have hIr0 : I.1.smith r 0 = C.1.smith r col := hI.2.2.1 r hrc.1
          have hndvd : ¬ A 0 0 ∣ C.1.smith r col := (hCeq ▸ hC.2.1) ▸ hrc.2.2
          have hdec : (P.1.smith 0 0).natAbs.size < (A 0 0).natAbs.size :=
            (proper_divisor_size_lt hc.pivot_pos hcP.pivot_pos
              (hI00 ▸ hP.2.2.2.1 0) (hIr0 ▸ hP.2.2.2.1 r) hndvd).2
          let S := stabilizeFromExec P.1.smith hcP
          let PS := certComposeExec P.1 S.1
          let IPS := certComposeExec I.1 PS.1
          let CIPS := certComposeExec C.1 IPS.1
          (CIPS.1, sb.2 ++ C.2 ++ slr.2 ++ I.2 ++ P.2 ++ S.2 ++ PS.2 ++ IPS.2 ++ CIPS.2)
termination_by (A 0 0).natAbs.size

/-- Number of Smith passes executed inside `stabilizeFromPure A hc` (Section 5). -/
def stabilizeFromPasses {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hc : PassContract A) : ℕ :=
  match h1 : searchBelowPivotPure A k (le_refl k) with
  | some r =>
      let P := smithPassPure A hc.det_ne_zero
      have hP := passContract_of_smithPassPure A hc.det_ne_zero
      have hsb := searchBelowPivotExec_spec (le_refl (matrixBitLength A)) k (le_refl k)
      have hdec : (P.smith 0 0).natAbs.size < (A 0 0).natAbs.size :=
        (proper_divisor_size_lt hc.pivot_pos hP.2.1.pivot_pos (hP.2.2 0) (hP.2.2 r)
          (hsb.2.1 r (by rw [hsb.1, h1])).2).2
      1 + stabilizeFromPasses P.smith hP.2.1
  | none =>
      let C := clearFirstColumnPure A
      match h2 : searchLowerRightPure C.smith k (le_refl k) with
      | none => 0
      | some (r, col) =>
          have hC := clearFirstColumnPure_props A hc h1
          have hslr := searchLowerRightExec_spec (le_refl (matrixBitLength C.smith)) k (le_refl k)
          have hrc := hslr.2.1 r col (by rw [hslr.1, h2])
          let I := injectWitnessPure C.smith col hrc.2.1
          have hI := injectWitnessPure_props C.smith hC.2.2.1 hC.2.2.2.1 col hrc.2.1
          have hI_det : I.smith.det ≠ 0 := hI.1.det_ne_zero (hC.1.det_ne_zero hc.det_ne_zero)
          let P := smithPassPure I.smith hI_det
          have hP := passContract_of_smithPassPure I.smith hI_det
          have hI00 : I.smith 0 0 = A 0 0 := hI.2.1.trans hC.2.1
          have hIr0 : I.smith r 0 = C.smith r col := hI.2.2 r hrc.1
          have hndvd : ¬ A 0 0 ∣ C.smith r col := hC.2.1 ▸ hrc.2.2
          have hdec : (P.smith 0 0).natAbs.size < (A 0 0).natAbs.size :=
            (proper_divisor_size_lt hc.pivot_pos hP.2.1.pivot_pos
              (hI00 ▸ hP.2.2 0) (hIr0 ▸ hP.2.2 r) hndvd).2
          1 + stabilizeFromPasses P.smith hP.2.1
termination_by (A 0 0).natAbs.size

/-- Section 5 pass-count theorem (`main.tex:460`):
`stabilizeFromPasses A hc ≤ (A 0 0).natAbs.size`. -/
theorem passes_stabilizeFrom_le {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hc : PassContract A) :
    stabilizeFromPasses A hc ≤ (A 0 0).natAbs.size := by
  suffices h : ∀ (m : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hcM : PassContract M),
      (M 0 0).natAbs.size = m → stabilizeFromPasses M hcM ≤ m from h _ A hc rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M hcM hm
    rw [stabilizeFromPasses]
    split
    · next r h1 =>
      dsimp only
      have hP := passContract_of_smithPassPure M hcM.det_ne_zero
      have hsb := searchBelowPivotExec_spec (le_refl (matrixBitLength M)) k (le_refl k)
      have hdec : ((smithPassPure M hcM.det_ne_zero).smith 0 0).natAbs.size < m := by
        rw [← hm]
        exact (proper_divisor_size_lt hcM.pivot_pos hP.2.1.pivot_pos (hP.2.2 0) (hP.2.2 r)
          (hsb.2.1 r (by rw [hsb.1, h1])).2).2
      have hrec := ih _ hdec _ hP.2.1 rfl
      omega
    · next h1 =>
      dsimp only
      split
      · exact Nat.zero_le m
      · next r col h2 =>
        have hC := clearFirstColumnPure_props M hcM h1
        have hslr := searchLowerRightExec_spec
          (le_refl (matrixBitLength (clearFirstColumnPure M).smith)) k (le_refl k)
        have hrc := hslr.2.1 r col (by rw [hslr.1, h2])
        let I := injectWitnessPure (clearFirstColumnPure M).smith col hrc.2.1
        have hI := injectWitnessPure_props (clearFirstColumnPure M).smith
          hC.2.2.1 hC.2.2.2.1 col hrc.2.1
        have hI_det : I.smith.det ≠ 0 := hI.1.det_ne_zero (hC.1.det_ne_zero hcM.det_ne_zero)
        have hP := passContract_of_smithPassPure I.smith hI_det
        have hI00 : I.smith 0 0 = M 0 0 := hI.2.1.trans hC.2.1
        have hIr0 : I.smith r 0 = (clearFirstColumnPure M).smith r col := hI.2.2 r hrc.1
        have hndvd : ¬ M 0 0 ∣ (clearFirstColumnPure M).smith r col := hC.2.1 ▸ hrc.2.2
        have hdec : ((smithPassPure I.smith hI_det).smith 0 0).natAbs.size < m := by
          rw [← hm]
          exact (proper_divisor_size_lt hcM.pivot_pos hP.2.1.pivot_pos
            (hI00 ▸ hP.2.2 0) (hIr0 ▸ hP.2.2 r) hndvd).2
        have hrec := ih _ hdec _ hP.2.1 rfl
        have hrec' :
            stabilizeFromPasses
              (smithPassPure (injectWitnessPure (clearFirstColumnPure M).smith col _).smith _).smith
              _ ≤ ((smithPassPure I.smith hI_det).smith 0 0).natAbs.size := hrec
        omega

/-- Width bound for composing two `SmithData` certificates of widths `≤ a` and `≤ b`. -/
private theorem certComposePure_width_symm {k a b : ℕ} {c₁ c₂ : SmithData (k + 1)}
    (hl1 : matrixBitLength c₁.leftMul ≤ a) (hli1 : matrixBitLength c₁.leftInv ≤ a)
    (hr1 : matrixBitLength c₁.rightMul ≤ a) (hri1 : matrixBitLength c₁.rightInv ≤ a)
    (hl2 : matrixBitLength c₂.leftMul ≤ b) (hli2 : matrixBitLength c₂.leftInv ≤ b)
    (hr2 : matrixBitLength c₂.rightMul ≤ b) (hri2 : matrixBitLength c₂.rightInv ≤ b) :
    let c := certComposePure c₁ c₂
    matrixBitLength c.leftMul ≤ (k + 1).size + a + b ∧
    matrixBitLength c.leftInv ≤ (k + 1).size + a + b ∧
    matrixBitLength c.rightMul ≤ (k + 1).size + a + b ∧
    matrixBitLength c.rightInv ≤ (k + 1).size + a + b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [certComposePure_leftMul]; have := matrixBitLength_mul_le hl2 hl1; omega
  · rw [certComposePure_leftInv]; exact matrixBitLength_mul_le hli1 hli2
  · rw [certComposePure_rightMul]; exact matrixBitLength_mul_le hr1 hr2
  · rw [certComposePure_rightInv]; have := matrixBitLength_mul_le hri2 hri1; omega

/-- Strong-induction specification of `stabilizeFromExec`: alignment with `stabilizeFromPure`,
two-sided certificate, `IsStablePivot`, matrix width `≤ w`, multiplier widths
`≤ (3 * m + 1) * W_comp(k, w)`, and trace cost `≤ m * Level(k + 1, w)` where
`m = (A 0 0).natAbs.size`. -/
theorem stabilizeFromExec_spec {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hc : PassContract A) (hA : matrixBitLength A ≤ w) (hdet : integerBitLength A.det ≤ w) :
    let res := stabilizeFromExec A hc
    let m := (A 0 0).natAbs.size
    res.1 = stabilizeFromPure A hc ∧
    IsTwoSidedCert A res.1 ∧
    IsStablePivot res.1.smith ∧
    matrixBitLength res.1.smith ≤ w ∧
    matrixBitLength res.1.leftMul ≤ (3 * m + 1) * stabCompWidth k w ∧
    matrixBitLength res.1.leftInv ≤ (3 * m + 1) * stabCompWidth k w ∧
    matrixBitLength res.1.rightMul ≤ (3 * m + 1) * stabCompWidth k w ∧
    matrixBitLength res.1.rightInv ≤ (3 * m + 1) * stabCompWidth k w ∧
    traceCost res.2 ≤ m * levelBound (k + 1) w := by
  suffices h : ∀ (m : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hcM : PassContract M),
      (M 0 0).natAbs.size = m → matrixBitLength M ≤ w → integerBitLength M.det ≤ w →
      let res := stabilizeFromExec M hcM
      res.1 = stabilizeFromPure M hcM ∧
      IsTwoSidedCert M res.1 ∧
      IsStablePivot res.1.smith ∧
      matrixBitLength res.1.smith ≤ w ∧
      matrixBitLength res.1.leftMul ≤ (3 * m + 1) * stabCompWidth k w ∧
      matrixBitLength res.1.leftInv ≤ (3 * m + 1) * stabCompWidth k w ∧
      matrixBitLength res.1.rightMul ≤ (3 * m + 1) * stabCompWidth k w ∧
      matrixBitLength res.1.rightInv ≤ (3 * m + 1) * stabCompWidth k w ∧
      traceCost res.2 ≤ m * levelBound (k + 1) w from h _ A hc rfl hA hdet
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M hcM hm hM hMdet
    have hm_pos : 1 ≤ m := by
      rw [← hm]
      have hpos : 0 < (M 0 0).natAbs := Int.natAbs_pos.mpr (ne_of_gt hcM.pivot_pos)
      exact Nat.pos_of_ne_zero fun h0 ↦ by
        have := Nat.size_eq_zero.mp h0; omega
    have hm_le_w : m ≤ w := by
      rw [← hm]
      exact le_trans (integerBitLength_entry_le_matrixBitLength M 0 0) hM
    set F := stabFactorWidth k w
    set Wc := stabCompWidth k w
    set R := stabTransformWidth (k + 1) w
    set ts := stabExecWidth (k + 1) w
    have hF_le_Wc : F ≤ Wc := stabFactorWidth_le_stabCompWidth k w
    have hR_le_ts : R ≤ ts := stabTransformWidth_le_stabExecWidth (k + 1) w
    have hR_eq : R = (3 * w + 2) * Wc := stabTransformWidth_succ k w
    have hF_le_ts : F ≤ ts := le_trans hF_le_Wc (le_trans (by
      rw [hR_eq]; exact Nat.le_mul_of_pos_left Wc (by omega)) hR_le_ts)
    have h1_le_F : 1 ≤ F :=
      le_trans (by omega) (le_max_right (passTransformRaw k (w + 1) w) (w + 1))
    have hsb := searchBelowPivotExec_spec hM k (le_refl k)
    rw [stabilizeFromExec]
    dsimp only
    split
    · next r h1 =>
      have h1p : searchBelowPivotPure M k (le_refl k) = some r := by rw [← hsb.1, h1]
      set P := smithPassExec M hcM.det_ne_zero
      have hP := smithPassExec_spec hcM.det_ne_zero hM hMdet
      have hP_val : P.1 = smithPassPure M hcM.det_ne_zero := smithPassExec_val M hcM.det_ne_zero
      have hcP : PassContract P.1.smith := ⟨hP.1.det_ne_zero hcM.det_ne_zero, hP.2.1, hP.2.2.1⟩
      have hP_det_bl : integerBitLength P.1.smith.det ≤ w := by
        change P.1.smith.det.natAbs.size ≤ w
        rw [hP.1.natAbs_det_eq]; exact hMdet
      have hm'_lt : (P.1.smith 0 0).natAbs.size < m := by
        rw [← hm]
        exact (proper_divisor_size_lt hcM.pivot_pos hcP.pivot_pos
          (hP.2.2.2.1 0) (hP.2.2.2.1 r) (hsb.2.1 r h1).2).2
      set m' := (P.1.smith 0 0).natAbs.size
      have hS := ih m' hm'_lt P.1.smith hcP rfl hP.2.2.2.2.1 hP_det_bl
      set S := stabilizeFromExec P.1.smith hcP
      set comp := certComposeExec P.1 S.1
      have hP_F : matrixBitLength P.1.leftMul ≤ F ∧ matrixBitLength P.1.leftInv ≤ F ∧
          matrixBitLength P.1.rightMul ≤ F ∧ matrixBitLength P.1.rightInv ≤ F := by
        have ht0 : passTransformRaw k w w ≤ F :=
          le_trans (passTransformRaw_mono (le_refl k) (Nat.le_succ w) (le_refl w))
            (le_max_left _ _)
        exact ⟨le_trans hP.2.2.2.2.2.1 ht0, le_trans hP.2.2.2.2.2.2.1 ht0,
          le_trans hP.2.2.2.2.2.2.2.1 ht0, le_trans hP.2.2.2.2.2.2.2.2.1 ht0⟩
      have hS_ts : (3 * m' + 1) * Wc ≤ ts := by
        have hle : (3 * m' + 1) * Wc ≤ R := by
          rw [hR_eq]; exact Nat.mul_le_mul_right Wc (by omega)
        exact le_trans hle hR_le_ts
      have hcomp_val : comp.1 = certComposePure P.1 S.1 := certComposeExec_val P.1 S.1
      have hcomp_w := certComposePure_width_symm hP_F.1 hP_F.2.1 hP_F.2.2.1 hP_F.2.2.2
        hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1
      have hstep_w : (k + 1).size + F + (3 * m' + 1) * Wc ≤ (3 * m + 1) * Wc := by
        have heq : (k + 1).size + F + (3 * m' + 1) * Wc = (3 * m' + 2) * Wc :=
          stabCompWidth_add_mul k w (3 * m' + 1)
        rw [heq]; exact Nat.mul_le_mul_right Wc (by omega)
      have hcomp_cost : traceCost comp.2 ≤ stabCompCost (k + 1) w :=
        certComposeExec_cost_le
          (le_trans hP_F.1 hF_le_ts) (le_trans hP_F.2.1 hF_le_ts)
          (le_trans hP_F.2.2.1 hF_le_ts) (le_trans hP_F.2.2.2 hF_le_ts)
          (le_trans hS.2.2.2.2.1 hS_ts) (le_trans hS.2.2.2.2.2.1 hS_ts)
          (le_trans hS.2.2.2.2.2.2.1 hS_ts) (le_trans hS.2.2.2.2.2.2.2.1 hS_ts)
      have halign_S : S.1 = stabilizeFromPure (smithPassPure M hcM.det_ne_zero).smith
          (passContract_of_smithPassPure M hcM.det_ne_zero).2.1 := by
        have h1s := hS.1
        have hsubst : ∀ (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
            (hX : PassContract X) (hY : PassContract Y),
            X = Y → stabilizeFromPure X hX = stabilizeFromPure Y hY := by
          intro X Y hX hY hXY; subst hXY; rfl
        exact h1s.trans (hsubst _ _ _ _ (congrArg SmithData.smith hP_val))
      have hpure_eq : stabilizeFromPure M hcM =
          certComposePure (smithPassPure M hcM.det_ne_zero)
            (stabilizeFromPure (smithPassPure M hcM.det_ne_zero).smith
              (passContract_of_smithPassPure M hcM.det_ne_zero).2.1) := by
        rw [stabilizeFromPure]; split
        · next r' h1' => rfl
        · next h1' => rw [h1p] at h1'; cases h1'
      change comp.1 = stabilizeFromPure M hcM ∧ IsTwoSidedCert M comp.1 ∧
        IsStablePivot comp.1.smith ∧ matrixBitLength comp.1.smith ≤ w ∧
        matrixBitLength comp.1.leftMul ≤ (3 * m + 1) * Wc ∧
        matrixBitLength comp.1.leftInv ≤ (3 * m + 1) * Wc ∧
        matrixBitLength comp.1.rightMul ≤ (3 * m + 1) * Wc ∧
        matrixBitLength comp.1.rightInv ≤ (3 * m + 1) * Wc ∧
        traceCost ((searchBelowPivotExec M k (le_refl k)).2 ++ P.2 ++ S.2 ++ comp.2) ≤
          m * levelBound (k + 1) w
      refine ⟨by rw [hpure_eq, hcomp_val, hP_val, halign_S],
        by rw [hcomp_val]; exact certComposePure_cert hP.1 hS.2.1,
        by rw [hcomp_val, certComposePure_smith]; exact hS.2.2.1,
        by rw [hcomp_val, certComposePure_smith]; exact hS.2.2.2.1,
        by rw [hcomp_val]; exact le_trans hcomp_w.1 hstep_w,
        by rw [hcomp_val]; exact le_trans hcomp_w.2.1 hstep_w,
        by rw [hcomp_val]; exact le_trans hcomp_w.2.2.1 hstep_w,
        by rw [hcomp_val]; exact le_trans hcomp_w.2.2.2 hstep_w,
        ?_⟩
      simp only [traceCost_append]
      have hc_sb : traceCost (searchBelowPivotExec M k (le_refl k)).2 ≤ k * searchBound w :=
        hsb.2.2.2
      have hc_P : traceCost P.2 ≤ passBound k (w + 1) w :=
        le_trans hP.2.2.2.2.2.2.2.2.2
          (passBound_mono (le_refl k) (Nat.le_succ w) (le_refl w))
      have hc_S : traceCost S.2 ≤ m' * levelBound (k + 1) w := hS.2.2.2.2.2.2.2.2
      have hlev : k * searchBound w + passBound k (w + 1) w + stabCompCost (k + 1) w ≤
          levelBound (k + 1) w := levelBound_ge_direct k w
      have hmul : (m' + 1) * levelBound (k + 1) w ≤ m * levelBound (k + 1) w :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hmul
      omega
    · next h1 =>
      have h1p : searchBelowPivotPure M k (le_refl k) = none := by rw [← hsb.1, h1]
      have hdvd_col0 : ∀ i : Fin (k + 1), i ≠ 0 → M 0 0 ∣ M i 0 := fun i hi ↦
        hsb.2.2.1 h1 i (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)) (Nat.le_of_lt_succ i.isLt)
      have hC := clearFirstColumnExec_spec hM hcM.row0_zero hdvd_col0
      set C := clearFirstColumnExec M
      have hC_val : C.1 = clearFirstColumnPure M := clearFirstColumnExec_val M
      have hslr := searchLowerRightExec_spec hC.2.2.2.2.2.1 k (le_refl k)
      split
      · next h2 =>
        have h2p : searchLowerRightPure (clearFirstColumnPure M).smith k (le_refl k) = none := by
          rw [← hC_val, ← hslr.1, h2]
        have hpure_eq : stabilizeFromPure M hcM = clearFirstColumnPure M := by
          rw [stabilizeFromPure]; split
          · next r' h1' => rw [h1p] at h1'; cases h1'
          · next h1' =>
            dsimp only; split
            · rfl
            · next r' c' h2' => rw [h2p] at h2'; cases h2'
        have hstab : IsStablePivot C.1.smith := by
          refine ⟨hC.2.1 ▸ hcM.pivot_pos, hC.2.2.1, hC.2.2.2.1, ?_⟩
          intro i j hi hj
          exact hslr.2.2.1 h2 i j (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
            (Nat.le_of_lt_succ i.isLt) (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
        have hw1_le : w + 1 ≤ (3 * m + 1) * Wc := by
          have h1 : w + 1 ≤ F := le_max_right _ _
          exact le_trans (le_trans h1 hF_le_Wc) (Nat.le_mul_of_pos_left Wc (by omega))
        change C.1 = stabilizeFromPure M hcM ∧ IsTwoSidedCert M C.1 ∧
          IsStablePivot C.1.smith ∧ matrixBitLength C.1.smith ≤ w ∧
          matrixBitLength C.1.leftMul ≤ (3 * m + 1) * Wc ∧
          matrixBitLength C.1.leftInv ≤ (3 * m + 1) * Wc ∧
          matrixBitLength C.1.rightMul ≤ (3 * m + 1) * Wc ∧
          matrixBitLength C.1.rightInv ≤ (3 * m + 1) * Wc ∧
          traceCost ((searchBelowPivotExec M k (le_refl k)).2 ++ C.2 ++
            (searchLowerRightExec C.1.smith k (le_refl k)).2) ≤ m * levelBound (k + 1) w
        refine ⟨by rw [hpure_eq, hC_val], hC.1, hstab, hC.2.2.2.2.2.1,
          le_trans hC.2.2.2.2.2.2.1 hw1_le,
          le_trans hC.2.2.2.2.2.2.2.1 hw1_le,
          le_trans hC.2.2.2.2.2.2.2.2.1 (le_trans (by omega) hw1_le),
          le_trans hC.2.2.2.2.2.2.2.2.2.1 (le_trans (by omega) hw1_le),
          ?_⟩
        simp only [traceCost_append]
        have hc_sb : traceCost (searchBelowPivotExec M k (le_refl k)).2 ≤ k * searchBound w :=
          hsb.2.2.2
        have hc_C : traceCost C.2 ≤ clearBound (k + 1) w := hC.2.2.2.2.2.2.2.2.2.2
        have hc_slr : traceCost (searchLowerRightExec C.1.smith k (le_refl k)).2 ≤
            k ^ 2 * searchBound w := by
          have := hslr.2.2.2
          rwa [← sq] at this
        have hlev : k * searchBound w + clearBound (k + 1) w + k ^ 2 * searchBound w ≤
            levelBound (k + 1) w := levelBound_ge_stable k w
        exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hm_pos)
      · next r col h2 =>
        have h2p : searchLowerRightPure (clearFirstColumnPure M).smith k (le_refl k) =
            some (r, col) := by
          rw [← hC_val, ← hslr.1, h2]
        have hrc := hslr.2.1 r col h2
        have hI := injectWitnessExec_spec hC.2.2.2.2.2.1 hC.2.2.1 hC.2.2.2.1 col hrc.2.1
        set I := injectWitnessExec C.1.smith col hrc.2.1
        have hI_val : I.1 = injectWitnessPure C.1.smith col hrc.2.1 :=
          injectWitnessExec_val C.1.smith col hrc.2.1
        have hI_det : I.1.smith.det ≠ 0 := hI.1.det_ne_zero (hC.1.det_ne_zero hcM.det_ne_zero)
        have hI_det_bl : integerBitLength I.1.smith.det ≤ w := by
          change I.1.smith.det.natAbs.size ≤ w
          rw [hI.1.natAbs_det_eq, hC.1.natAbs_det_eq]
          exact hMdet
        have hP := smithPassExec_spec hI_det hI.2.2.2.1 hI_det_bl
        set P := smithPassExec I.1.smith hI_det
        have hP_val : P.1 = smithPassPure I.1.smith hI_det := smithPassExec_val I.1.smith hI_det
        have hcP : PassContract P.1.smith := ⟨hP.1.det_ne_zero hI_det, hP.2.1, hP.2.2.1⟩
        have hP_det_bl : integerBitLength P.1.smith.det ≤ w := by
          change P.1.smith.det.natAbs.size ≤ w
          rw [hP.1.natAbs_det_eq]; exact hI_det_bl
        have hI00 : I.1.smith 0 0 = M 0 0 := hI.2.1.trans hC.2.1
        have hIr0 : I.1.smith r 0 = C.1.smith r col := hI.2.2.1 r hrc.1
        have hndvd : ¬ M 0 0 ∣ C.1.smith r col := hC.2.1 ▸ hrc.2.2
        have hm'_lt : (P.1.smith 0 0).natAbs.size < m := by
          rw [← hm]
          exact (proper_divisor_size_lt hcM.pivot_pos hcP.pivot_pos
            (hI00 ▸ hP.2.2.2.1 0) (hIr0 ▸ hP.2.2.2.1 r) hndvd).2
        set m' := (P.1.smith 0 0).natAbs.size
        have hS := ih m' hm'_lt P.1.smith hcP rfl hP.2.2.2.2.1 hP_det_bl
        set S := stabilizeFromExec P.1.smith hcP
        set PS := certComposeExec P.1 S.1
        set IPS := certComposeExec I.1 PS.1
        set CIPS := certComposeExec C.1 IPS.1
        have hPS_val : PS.1 = certComposePure P.1 S.1 := certComposeExec_val P.1 S.1
        have hIPS_val : IPS.1 = certComposePure I.1 PS.1 := certComposeExec_val I.1 PS.1
        have hCIPS_val : CIPS.1 = certComposePure C.1 IPS.1 := certComposeExec_val C.1 IPS.1
        -- Factor width bounds `≤ F`.
        have hP_F : matrixBitLength P.1.leftMul ≤ F ∧ matrixBitLength P.1.leftInv ≤ F ∧
            matrixBitLength P.1.rightMul ≤ F ∧ matrixBitLength P.1.rightInv ≤ F := by
          have ht0 : passTransformRaw k (w + 1) w ≤ F := le_max_left _ _
          exact ⟨le_trans hP.2.2.2.2.2.1 ht0, le_trans hP.2.2.2.2.2.2.1 ht0,
            le_trans hP.2.2.2.2.2.2.2.1 ht0, le_trans hP.2.2.2.2.2.2.2.2.1 ht0⟩
        have hI_F : matrixBitLength I.1.leftMul ≤ F ∧ matrixBitLength I.1.leftInv ≤ F ∧
            matrixBitLength I.1.rightMul ≤ F ∧ matrixBitLength I.1.rightInv ≤ F :=
          ⟨le_trans hI.2.2.2.2.1 h1_le_F, le_trans hI.2.2.2.2.2.1 h1_le_F,
            le_trans hI.2.2.2.2.2.2.1 h1_le_F, le_trans hI.2.2.2.2.2.2.2.1 h1_le_F⟩
        have hC_F : matrixBitLength C.1.leftMul ≤ F ∧ matrixBitLength C.1.leftInv ≤ F ∧
            matrixBitLength C.1.rightMul ≤ F ∧ matrixBitLength C.1.rightInv ≤ F := by
          have hw1 : w + 1 ≤ F := le_max_right _ _
          exact ⟨le_trans hC.2.2.2.2.2.2.1 hw1, le_trans hC.2.2.2.2.2.2.2.1 hw1,
            le_trans hC.2.2.2.2.2.2.2.2.1 h1_le_F, le_trans hC.2.2.2.2.2.2.2.2.2.1 h1_le_F⟩
        -- Right-to-left composition widths: `(3*m' + 1) → (3*m' + 2) → (3*m' + 3) → (3*m' + 4)`.
        have hPS_w := certComposePure_width_symm hP_F.1 hP_F.2.1 hP_F.2.2.1 hP_F.2.2.2
          hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1
        have hstep1 : (k + 1).size + F + (3 * m' + 1) * Wc = (3 * m' + 2) * Wc :=
          stabCompWidth_add_mul k w (3 * m' + 1)
        have hPS_w' : matrixBitLength PS.1.leftMul ≤ (3 * m' + 2) * Wc ∧
            matrixBitLength PS.1.leftInv ≤ (3 * m' + 2) * Wc ∧
            matrixBitLength PS.1.rightMul ≤ (3 * m' + 2) * Wc ∧
            matrixBitLength PS.1.rightInv ≤ (3 * m' + 2) * Wc := by
          rw [hPS_val, ← hstep1]; exact hPS_w
        have hIPS_w := certComposePure_width_symm hI_F.1 hI_F.2.1 hI_F.2.2.1 hI_F.2.2.2
          hPS_w'.1 hPS_w'.2.1 hPS_w'.2.2.1 hPS_w'.2.2.2
        have hstep2 : (k + 1).size + F + (3 * m' + 2) * Wc = (3 * m' + 3) * Wc :=
          stabCompWidth_add_mul k w (3 * m' + 2)
        have hIPS_w' : matrixBitLength IPS.1.leftMul ≤ (3 * m' + 3) * Wc ∧
            matrixBitLength IPS.1.leftInv ≤ (3 * m' + 3) * Wc ∧
            matrixBitLength IPS.1.rightMul ≤ (3 * m' + 3) * Wc ∧
            matrixBitLength IPS.1.rightInv ≤ (3 * m' + 3) * Wc := by
          rw [hIPS_val, ← hstep2]; exact hIPS_w
        have hCIPS_w := certComposePure_width_symm hC_F.1 hC_F.2.1 hC_F.2.2.1 hC_F.2.2.2
          hIPS_w'.1 hIPS_w'.2.1 hIPS_w'.2.2.1 hIPS_w'.2.2.2
        have hstep3 : (k + 1).size + F + (3 * m' + 3) * Wc ≤ (3 * m + 1) * Wc := by
          have heq : (k + 1).size + F + (3 * m' + 3) * Wc = (3 * m' + 4) * Wc :=
            stabCompWidth_add_mul k w (3 * m' + 3)
          rw [heq]; exact Nat.mul_le_mul_right Wc (by omega)
        -- Composition costs (each `≤ Comp_s(k + 1, w)`).
        have hS_ts : (3 * m' + 1) * Wc ≤ ts := le_trans (by
          rw [hR_eq]; exact Nat.mul_le_mul_right Wc (by omega)) hR_le_ts
        have hPS_ts : (3 * m' + 2) * Wc ≤ ts := le_trans (by
          rw [hR_eq]; exact Nat.mul_le_mul_right Wc (by omega)) hR_le_ts
        have hIPS_ts : (3 * m' + 3) * Wc ≤ ts := le_trans (by
          rw [hR_eq]; exact Nat.mul_le_mul_right Wc (by omega)) hR_le_ts
        have hc_PS : traceCost PS.2 ≤ stabCompCost (k + 1) w :=
          certComposeExec_cost_le
            (le_trans hP_F.1 hF_le_ts) (le_trans hP_F.2.1 hF_le_ts)
            (le_trans hP_F.2.2.1 hF_le_ts) (le_trans hP_F.2.2.2 hF_le_ts)
            (le_trans hS.2.2.2.2.1 hS_ts) (le_trans hS.2.2.2.2.2.1 hS_ts)
            (le_trans hS.2.2.2.2.2.2.1 hS_ts) (le_trans hS.2.2.2.2.2.2.2.1 hS_ts)
        have hc_IPS : traceCost IPS.2 ≤ stabCompCost (k + 1) w :=
          certComposeExec_cost_le
            (le_trans hI_F.1 hF_le_ts) (le_trans hI_F.2.1 hF_le_ts)
            (le_trans hI_F.2.2.1 hF_le_ts) (le_trans hI_F.2.2.2 hF_le_ts)
            (le_trans hPS_w'.1 hPS_ts) (le_trans hPS_w'.2.1 hPS_ts)
            (le_trans hPS_w'.2.2.1 hPS_ts) (le_trans hPS_w'.2.2.2 hPS_ts)
        have hc_CIPS : traceCost CIPS.2 ≤ stabCompCost (k + 1) w :=
          certComposeExec_cost_le
            (le_trans hC_F.1 hF_le_ts) (le_trans hC_F.2.1 hF_le_ts)
            (le_trans hC_F.2.2.1 hF_le_ts) (le_trans hC_F.2.2.2 hF_le_ts)
            (le_trans hIPS_w'.1 hIPS_ts) (le_trans hIPS_w'.2.1 hIPS_ts)
            (le_trans hIPS_w'.2.2.1 hIPS_ts) (le_trans hIPS_w'.2.2.2 hIPS_ts)
        -- Alignment of `CIPS.1` with pure nested composition.
        have halign_CIPS : CIPS.1 = stabilizeFromPure M hcM := by
          have hsubst_inj : ∀ (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
              (c : Fin (k + 1)) (hc : c ≠ 0),
              X = Y → injectWitnessPure X c hc = injectWitnessPure Y c hc := by
            intro X Y c hc hXY; subst hXY; rfl
          have hI_pure : I.1 = injectWitnessPure (clearFirstColumnPure M).smith col hrc.2.1 :=
            hI_val.trans (hsubst_inj _ _ col hrc.2.1 (congrArg SmithData.smith hC_val))
          have hsubst_pass : ∀ (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
              (hX : X.det ≠ 0) (hY : Y.det ≠ 0),
              X = Y → smithPassPure X hX = smithPassPure Y hY := by
            intro X Y hX hY hXY; subst hXY; rfl
          have hsubst_stab : ∀ (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
              (hX : PassContract X) (hY : PassContract Y),
              X = Y → stabilizeFromPure X hX = stabilizeFromPure Y hY := by
            intro X Y hX hY hXY; subst hXY; rfl
          rw [stabilizeFromPure]; split
          · next r' h1' => rw [h1p] at h1'; cases h1'
          · next h1' =>
            dsimp only; split
            · next h2' => rw [h2p] at h2'; cases h2'
            · next r' col' h2' =>
              have hpair : (r', col') = (r, col) := Option.some.inj (h2'.symm.trans h2p)
              have hr' : r' = r := congrArg Prod.fst hpair
              have hcol' : col' = col := congrArg Prod.snd hpair
              subst r'; subst col'
              have hIp_det :
                  (injectWitnessPure (clearFirstColumnPure M).smith col hrc.2.1).smith.det ≠ 0 := by
                rw [← hI_pure]; exact hI_det
              have hP_pure : P.1 = smithPassPure
                  (injectWitnessPure (clearFirstColumnPure M).smith col hrc.2.1).smith hIp_det :=
                hP_val.trans (hsubst_pass _ _ _ _ (congrArg SmithData.smith hI_pure))
              have hcPp : PassContract
                  (smithPassPure
                    (injectWitnessPure (clearFirstColumnPure M).smith col hrc.2.1).smith
                    hIp_det).smith := by
                rw [← hP_pure]; exact hcP
              have hS_pure : S.1 = stabilizeFromPure _ hcPp :=
                hS.1.trans (hsubst_stab _ _ _ _ (congrArg SmithData.smith hP_pure))
              rw [hCIPS_val, hIPS_val, hPS_val, hC_val, hI_pure, hP_pure, hS_pure]
        have hcert_CIPS : IsTwoSidedCert M CIPS.1 := by
          rw [hCIPS_val, hIPS_val, hPS_val]
          exact certComposePure_cert hC.1
            (certComposePure_cert hI.1 (certComposePure_cert hP.1 hS.2.1))
        change CIPS.1 = stabilizeFromPure M hcM ∧ IsTwoSidedCert M CIPS.1 ∧
          IsStablePivot CIPS.1.smith ∧ matrixBitLength CIPS.1.smith ≤ w ∧
          matrixBitLength CIPS.1.leftMul ≤ (3 * m + 1) * Wc ∧
          matrixBitLength CIPS.1.leftInv ≤ (3 * m + 1) * Wc ∧
          matrixBitLength CIPS.1.rightMul ≤ (3 * m + 1) * Wc ∧
          matrixBitLength CIPS.1.rightInv ≤ (3 * m + 1) * Wc ∧
          traceCost ((searchBelowPivotExec M k (le_refl k)).2 ++ C.2 ++
            (searchLowerRightExec C.1.smith k (le_refl k)).2 ++ I.2 ++ P.2 ++ S.2 ++
            PS.2 ++ IPS.2 ++ CIPS.2) ≤ m * levelBound (k + 1) w
        refine ⟨halign_CIPS, hcert_CIPS,
          by rw [hCIPS_val, hIPS_val, hPS_val, certComposePure_smith, certComposePure_smith,
            certComposePure_smith]; exact hS.2.2.1,
          by rw [hCIPS_val, hIPS_val, hPS_val, certComposePure_smith, certComposePure_smith,
            certComposePure_smith]; exact hS.2.2.2.1,
          by rw [hCIPS_val]; exact le_trans hCIPS_w.1 hstep3,
          by rw [hCIPS_val]; exact le_trans hCIPS_w.2.1 hstep3,
          by rw [hCIPS_val]; exact le_trans hCIPS_w.2.2.1 hstep3,
          by rw [hCIPS_val]; exact le_trans hCIPS_w.2.2.2 hstep3,
          ?_⟩
        simp only [traceCost_append]
        have hc_sb : traceCost (searchBelowPivotExec M k (le_refl k)).2 ≤ k * searchBound w :=
          hsb.2.2.2
        have hc_C : traceCost C.2 ≤ clearBound (k + 1) w := hC.2.2.2.2.2.2.2.2.2.2
        have hc_slr : traceCost (searchLowerRightExec C.1.smith k (le_refl k)).2 ≤
            k ^ 2 * searchBound w := by
          have := hslr.2.2.2
          rwa [← sq] at this
        have hc_I : traceCost I.2 ≤ injectBound (k + 1) w := hI.2.2.2.2.2.2.2.2
        have hc_P : traceCost P.2 ≤ passBound k (w + 1) w := hP.2.2.2.2.2.2.2.2.2
        have hc_S : traceCost S.2 ≤ m' * levelBound (k + 1) w := hS.2.2.2.2.2.2.2.2
        have hlev : k * searchBound w + clearBound (k + 1) w + k ^ 2 * searchBound w +
            injectBound (k + 1) w + passBound k (w + 1) w + 3 * stabCompCost (k + 1) w =
            levelBound (k + 1) w := levelBound_eq_inject k w
        have hmul : (m' + 1) * levelBound (k + 1) w ≤ m * levelBound (k + 1) w :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul
        omega

/-! ### Full single-pivot stabilization -/

/-- Pure full single-pivot stabilization: initial pass followed by `stabilizeFromPure`. -/
def fullStabilizePure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hA : A.det ≠ 0) :
    SmithData (k + 1) :=
  let P := smithPassPure A hA
  have hP := passContract_of_smithPassPure A hA
  certComposePure P (stabilizeFromPure P.smith hP.2.1)

/-- Instrumented full single-pivot stabilization: initial `smithPassExec`, `stabilizeFromExec`,
and `certComposeExec`. -/
def fullStabilizeExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hA : A.det ≠ 0) :
    SmithData (k + 1) × List ArithCharge :=
  let P := smithPassExec A hA
  have hP := smithPassExec_spec hA (le_refl (matrixBitLength A))
    (le_refl (integerBitLength A.det))
  have hcP : PassContract P.1.smith := ⟨hP.1.det_ne_zero hA, hP.2.1, hP.2.2.1⟩
  let S := stabilizeFromExec P.1.smith hcP
  let comp := certComposeExec P.1 S.1
  (comp.1, P.2 ++ S.2 ++ comp.2)

/-- Full specification of `fullStabilizeExec`: alignment, two-sided certificate,
`IsStablePivot`, matrix width `≤ w`, all four multipliers bounded by `R(k + 1, w)`,
and trace cost `≤ Stab(k + 1, w)` (`eq:stabbound`). -/
theorem fullStabilizeExec_spec {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : A.det ≠ 0) (hM : matrixBitLength A ≤ w) (hdet : integerBitLength A.det ≤ w) :
    let res := fullStabilizeExec A hA
    res.1 = fullStabilizePure A hA ∧
    IsTwoSidedCert A res.1 ∧
    IsStablePivot res.1.smith ∧
    matrixBitLength res.1.smith ≤ w ∧
    matrixBitLength res.1.leftMul ≤ stabTransformWidth (k + 1) w ∧
    matrixBitLength res.1.leftInv ≤ stabTransformWidth (k + 1) w ∧
    matrixBitLength res.1.rightMul ≤ stabTransformWidth (k + 1) w ∧
    matrixBitLength res.1.rightInv ≤ stabTransformWidth (k + 1) w ∧
    traceCost res.2 ≤ stabBound (k + 1) w := by
  have hP := smithPassExec_spec hA hM hdet
  set P := smithPassExec A hA
  have hP_val : P.1 = smithPassPure A hA := smithPassExec_val A hA
  have hcP : PassContract P.1.smith := ⟨hP.1.det_ne_zero hA, hP.2.1, hP.2.2.1⟩
  have hP_det_bl : integerBitLength P.1.smith.det ≤ w := by
    change P.1.smith.det.natAbs.size ≤ w
    rw [hP.1.natAbs_det_eq]; exact hdet
  have hS := stabilizeFromExec_spec hcP hP.2.2.2.2.1 hP_det_bl
  set S := stabilizeFromExec P.1.smith hcP
  set comp := certComposeExec P.1 S.1
  have hcomp_val : comp.1 = certComposePure P.1 S.1 := certComposeExec_val P.1 S.1
  set F := stabFactorWidth k w
  set Wc := stabCompWidth k w
  set R := stabTransformWidth (k + 1) w
  set ts := stabExecWidth (k + 1) w
  have hm0_le : (P.1.smith 0 0).natAbs.size ≤ w :=
    le_trans (integerBitLength_entry_le_matrixBitLength P.1.smith 0 0) hP.2.2.2.2.1
  have hP_F : matrixBitLength P.1.leftMul ≤ F ∧ matrixBitLength P.1.leftInv ≤ F ∧
      matrixBitLength P.1.rightMul ≤ F ∧ matrixBitLength P.1.rightInv ≤ F := by
    have ht0 : passTransformRaw k w w ≤ F :=
      le_trans (passTransformRaw_mono (le_refl k) (Nat.le_succ w) (le_refl w)) (le_max_left _ _)
    exact ⟨le_trans hP.2.2.2.2.2.1 ht0, le_trans hP.2.2.2.2.2.2.1 ht0,
      le_trans hP.2.2.2.2.2.2.2.1 ht0, le_trans hP.2.2.2.2.2.2.2.2.1 ht0⟩
  have hS_w : (3 * (P.1.smith 0 0).natAbs.size + 1) * Wc ≤ (3 * w + 1) * Wc :=
    Nat.mul_le_mul_right Wc (by omega)
  have hcomp_w := certComposePure_width_symm hP_F.1 hP_F.2.1 hP_F.2.2.1 hP_F.2.2.2
    (le_trans hS.2.2.2.2.1 hS_w) (le_trans hS.2.2.2.2.2.1 hS_w)
    (le_trans hS.2.2.2.2.2.2.1 hS_w) (le_trans hS.2.2.2.2.2.2.2.1 hS_w)
  have hR_eq : (k + 1).size + F + (3 * w + 1) * Wc = R := by
    dsimp only [R, F, Wc]
    rw [stabCompWidth_add_mul k w (3 * w + 1), stabTransformWidth_succ]
  have hF_le_ts : F ≤ ts := by
    have h1 : F ≤ Wc := stabFactorWidth_le_stabCompWidth k w
    have h2 : Wc ≤ R := by
      rw [show R = (3 * w + 2) * Wc from stabTransformWidth_succ k w]
      exact Nat.le_mul_of_pos_left Wc (by omega)
    have h3 : R ≤ ts := stabTransformWidth_le_stabExecWidth (k + 1) w
    exact le_trans (le_trans h1 h2) h3
  have hS_le_ts : (3 * w + 1) * Wc ≤ ts := by
    have h1 : (3 * w + 1) * Wc ≤ R := by
      rw [show R = (3 * w + 2) * Wc from stabTransformWidth_succ k w]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 (stabTransformWidth_le_stabExecWidth (k + 1) w)
  have hc_comp : traceCost comp.2 ≤ stabCompCost (k + 1) w :=
    certComposeExec_cost_le
      (le_trans hP_F.1 hF_le_ts) (le_trans hP_F.2.1 hF_le_ts)
      (le_trans hP_F.2.2.1 hF_le_ts) (le_trans hP_F.2.2.2 hF_le_ts)
      (le_trans (le_trans hS.2.2.2.2.1 hS_w) hS_le_ts)
      (le_trans (le_trans hS.2.2.2.2.2.1 hS_w) hS_le_ts)
      (le_trans (le_trans hS.2.2.2.2.2.2.1 hS_w) hS_le_ts)
      (le_trans (le_trans hS.2.2.2.2.2.2.2.1 hS_w) hS_le_ts)
  have halign_S : S.1 = stabilizeFromPure (smithPassPure A hA).smith
      (passContract_of_smithPassPure A hA).2.1 := by
    have hsubst : ∀ (X Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
        (hX : PassContract X) (hY : PassContract Y),
        X = Y → stabilizeFromPure X hX = stabilizeFromPure Y hY := by
      intro X Y hX hY hXY; subst hXY; rfl
    exact hS.1.trans (hsubst _ _ _ _ (congrArg SmithData.smith hP_val))
  refine ⟨by
      unfold fullStabilizeExec fullStabilizePure; dsimp only; rw [hcomp_val, hP_val, halign_S],
    by unfold fullStabilizeExec; dsimp only; rw [hcomp_val]; exact certComposePure_cert hP.1 hS.2.1,
    by unfold fullStabilizeExec; dsimp only; rw [hcomp_val, certComposePure_smith]; exact hS.2.2.1,
    by
      unfold fullStabilizeExec; dsimp only; rw [hcomp_val, certComposePure_smith]; exact hS.2.2.2.1,
    by unfold fullStabilizeExec; dsimp only; rw [hcomp_val, ← hR_eq]; exact hcomp_w.1,
    by unfold fullStabilizeExec; dsimp only; rw [hcomp_val, ← hR_eq]; exact hcomp_w.2.1,
    by unfold fullStabilizeExec; dsimp only; rw [hcomp_val, ← hR_eq]; exact hcomp_w.2.2.1,
    by unfold fullStabilizeExec; dsimp only; rw [hcomp_val, ← hR_eq]; exact hcomp_w.2.2.2,
    ?_⟩
  change traceCost (P.2 ++ S.2 ++ comp.2) ≤ stabBound (k + 1) w
  simp only [traceCost_append]
  have hc_P : traceCost P.2 ≤ passBound k (w + 1) w :=
    le_trans hP.2.2.2.2.2.2.2.2.2 (passBound_mono (le_refl k) (Nat.le_succ w) (le_refl w))
  have hc_S : traceCost S.2 ≤ w * levelBound (k + 1) w :=
    le_trans hS.2.2.2.2.2.2.2.2 (Nat.mul_le_mul_right _ hm0_le)
  have hlev : passBound k (w + 1) w + stabCompCost (k + 1) w ≤ levelBound (k + 1) w :=
    levelBound_ge_pass_comp k w
  have hstab_eq : w * levelBound (k + 1) w + levelBound (k + 1) w = stabBound (k + 1) w :=
    stabBound_eq_add_mul (k + 1) w
  omega

/-! ### Block lifting and outer Kannan--Bachem Smith recursion (Sections 3.5, 4, 7.4) -/

/-- Block-diagonal lift placing scalar `c` at `(0, 0)` and `M` on the lower-right `k × k` block. -/
def liftMatrix {k : ℕ} (c : ℤ) (M : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases c (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j)
      i

/-- Multiplication of block-lifted matrices multiplies the `(0, 0)` scalars and lower blocks. -/
theorem liftMatrix_mul {k : ℕ} (c₁ c₂ : ℤ) (M₁ M₂ : Matrix (Fin k) (Fin k) ℤ) :
    liftMatrix c₁ M₁ * liftMatrix c₂ M₂ = liftMatrix (c₁ * c₂) (M₁ * M₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftMatrix]
  · simp [liftMatrix]
  · simp [liftMatrix]
  · simp [liftMatrix, Matrix.mul_apply]

/-- `liftMatrix 1 1 = 1`. -/
theorem liftMatrix_one_one (k : ℕ) :
    liftMatrix (1 : ℤ) (1 : Matrix (Fin k) (Fin k) ℤ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftMatrix, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

/-- Entry width of `liftMatrix 1 M` is `≤ max 1 (matrixBitLength M)`. -/
theorem matrixBitLength_liftMatrix_one {k b : ℕ} {M : Matrix (Fin k) (Fin k) ℤ}
    (hM : matrixBitLength M ≤ b) :
    matrixBitLength (liftMatrix 1 M) ≤ max 1 b := by
  rw [matrixBitLength_le_iff]
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftMatrix]
  · simp [liftMatrix]
  · simp [liftMatrix]
  · simp only [liftMatrix, Matrix.of_apply, Fin.cases_succ]
    exact le_trans (le_trans (integerBitLength_entry_le_matrixBitLength M i' j') hM)
      (le_max_right 1 b)

/-- A stable-pivot matrix `M` equals `liftMatrix (M 0 0) (M.submatrix Fin.succ Fin.succ)`. -/
theorem eq_liftMatrix_of_isStablePivot {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : IsStablePivot M) :
    M = liftMatrix (M 0 0) (M.submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftMatrix]
  · simp [liftMatrix, hM.row0_zero j'.succ (Fin.succ_ne_zero j')]
  · simp [liftMatrix, hM.col0_zero i'.succ (Fin.succ_ne_zero i')]
  · simp [liftMatrix]

/-- Determinant of a stable-pivot matrix factors as `M.det = M 0 0 * (lower block).det`. -/
theorem det_of_isStablePivot {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : IsStablePivot M) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · simp [Fin.succAbove_zero]
  · intro j _ hj
    rw [hM.row0_zero j hj, mul_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Lift a lower-right `SmithData k` by adjoining stabilized pivot `p` at `(0, 0)`. -/
def liftSmithData {k : ℕ} (p : ℤ) (d : SmithData k) : SmithData (k + 1) where
  smith := liftMatrix p d.smith
  leftMul := liftMatrix 1 d.leftMul
  leftInv := liftMatrix 1 d.leftInv
  rightMul := liftMatrix 1 d.rightMul
  rightInv := liftMatrix 1 d.rightInv

/-- Lifting a valid certificate of the lower block yields a valid certificate of the stable
matrix. -/
theorem isTwoSidedCert_liftSmithData {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hM : IsStablePivot M) {d : SmithData k}
    (hd : IsTwoSidedCert (M.submatrix Fin.succ Fin.succ) d) :
    IsTwoSidedCert M (liftSmithData (M 0 0) d) := by
  refine IsTwoSidedCert.mk_of_forward ?_ ?_ ?_ ?_ ?_
  · dsimp only [liftSmithData]
    conv_lhs => rw [eq_liftMatrix_of_isStablePivot hM]
    rw [liftMatrix_mul, liftMatrix_mul, one_mul, mul_one, hd.forward]
  · dsimp only [liftSmithData]
    rw [liftMatrix_mul, one_mul, hd.left_inv_mul, liftMatrix_one_one]
  · dsimp only [liftSmithData]
    rw [liftMatrix_mul, one_mul, hd.left_mul_inv, liftMatrix_one_one]
  · dsimp only [liftSmithData]
    rw [liftMatrix_mul, one_mul, hd.right_inv_mul, liftMatrix_one_one]
  · dsimp only [liftSmithData]
    rw [liftMatrix_mul, one_mul, hd.right_mul_inv, liftMatrix_one_one]

/-- If `p` divides every entry of `B`, then `p` divides every entry of `U * B * V`. -/
private theorem dvd_mul_mul_of_dvd_entries {k : ℕ} {p : ℤ} {U B V : Matrix (Fin k) (Fin k) ℤ}
    (hB : ∀ i j : Fin k, p ∣ B i j) (i j : Fin k) :
    p ∣ (U * B * V) i j := by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun c _ ↦ dvd_mul_of_dvd_left ?_ _
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_right (hB r c) _

/-- Pure outer Kannan--Bachem Smith normal form recursion (Sections 3.5, 4). -/
def kannanBachemPure : {n : ℕ} → (A : Matrix (Fin n) (Fin n) ℤ) → A.det ≠ 0 → SmithData n
  | 0, A, _ => ⟨A, 1, 1, 1, 1⟩
  | k + 1, A, hA =>
      let stab := fullStabilizePure A hA
      have hstab := fullStabilizeExec_spec (w := max (matrixBitLength A) (integerBitLength A.det))
        hA (le_max_left _ _) (le_max_right _ _)
      have hstab_cert : IsTwoSidedCert A stab := by
        dsimp only [stab]; rw [← hstab.1]; exact hstab.2.1
      have hstab_piv : IsStablePivot stab.smith := by
        dsimp only [stab]; rw [← hstab.1]; exact hstab.2.2.1
      have hB_det : (stab.smith.submatrix Fin.succ Fin.succ).det ≠ 0 := by
        have hdet_eq := det_of_isStablePivot hstab_piv
        have hM_det := hstab_cert.det_ne_zero hA
        intro h0
        rw [h0, mul_zero] at hdet_eq
        exact hM_det hdet_eq
      let sub := kannanBachemPure (stab.smith.submatrix Fin.succ Fin.succ) hB_det
      certComposePure stab (liftSmithData (stab.smith 0 0) sub)

/-- Instrumented outer Kannan--Bachem Smith normal form recursion returning
`(SmithData n, trace)` (Sections 3.5, 6.2). -/
def kannanBachemExec : {n : ℕ} → (A : Matrix (Fin n) (Fin n) ℤ) → A.det ≠ 0 →
    SmithData n × List ArithCharge
  | 0, A, _ => (⟨A, 1, 1, 1, 1⟩, [])
  | k + 1, A, hA =>
      let stab := fullStabilizeExec A hA
      have hstab := fullStabilizeExec_spec (w := max (matrixBitLength A) (integerBitLength A.det))
        hA (le_max_left _ _) (le_max_right _ _)
      have hB_det : (stab.1.smith.submatrix Fin.succ Fin.succ).det ≠ 0 := by
        have hdet_eq := det_of_isStablePivot hstab.2.2.1
        have hM_det := hstab.2.1.det_ne_zero hA
        intro h0
        rw [h0, mul_zero] at hdet_eq
        exact hM_det hdet_eq
      let sub := kannanBachemExec (stab.1.smith.submatrix Fin.succ Fin.succ) hB_det
      let lifted := liftSmithData (stab.1.smith 0 0) sub.1
      let comp := certComposeExec stab.1 lifted
      (comp.1, stab.2 ++ sub.2 ++ comp.2)

/-- Complete inductive specification of `kannanBachemExec` at work width `w`:
alignment with `kannanBachemPure`, two-sided certificate, `IsSmithNormalForm`,
multiplier widths `≤ Tr(n, w)`, and trace cost `≤ Smith(n, w)`
(`eq:transformrec`--`eq:smithrec`). -/
theorem kannanBachemExec_spec : ∀ {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0),
    matrixBitLength A ≤ w → integerBitLength A.det ≤ w →
    let res := kannanBachemExec A hA
    res.1 = kannanBachemPure A hA ∧
    IsTwoSidedCert A res.1 ∧
    IsSmithNormalForm res.1.smith ∧
    matrixBitLength res.1.leftMul ≤ smithTransformWidth n w ∧
    matrixBitLength res.1.leftInv ≤ smithTransformWidth n w ∧
    matrixBitLength res.1.rightMul ≤ smithTransformWidth n w ∧
    matrixBitLength res.1.rightInv ≤ smithTransformWidth n w ∧
    traceCost res.2 ≤ smithWorkBound n w
  | 0, w, A, _, _, _ => by
    simp only [kannanBachemExec, kannanBachemPure, smithTransformWidth_zero, smithWorkBound_zero,
      traceCost_nil]
    refine ⟨trivial, IsTwoSidedCert.mk_of_forward (by simp) (by simp) (by simp) (by simp) (by simp),
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i,
      matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i,
      matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i,
      matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i,
      le_refl 0⟩
  | k + 1, w, A, hA, hM, hdet => by
    have hstab := fullStabilizeExec_spec hA hM hdet
    set stab := fullStabilizeExec A hA
    set B := stab.1.smith.submatrix Fin.succ Fin.succ
    have hB_det : B.det ≠ 0 := by
      have hdet_eq := det_of_isStablePivot hstab.2.2.1
      have hM_det := hstab.2.1.det_ne_zero hA
      intro h0; rw [h0, mul_zero] at hdet_eq; exact hM_det hdet_eq
    have hB_bl : matrixBitLength B ≤ w :=
      le_trans (matrixBitLength_submatrix_le stab.1.smith Fin.succ Fin.succ) hstab.2.2.2.1
    have hB_det_bl : integerBitLength B.det ≤ w := by
      have hdet_eq := det_of_isStablePivot hstab.2.2.1
      have hle : B.det.natAbs ≤ A.det.natAbs := by
        rw [← hstab.2.1.natAbs_det_eq, hdet_eq, Int.natAbs_mul]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hstab.2.2.1.pivot_pos))
      exact le_trans (Nat.size_le_size hle) hdet
    have hsub := kannanBachemExec_spec hB_det hB_bl hB_det_bl
    set sub := kannanBachemExec B hB_det
    set lifted := liftSmithData (stab.1.smith 0 0) sub.1
    set comp := certComposeExec stab.1 lifted
    have hcomp_val : comp.1 = certComposePure stab.1 lifted := certComposeExec_val stab.1 lifted
    have hlift_cert : IsTwoSidedCert stab.1.smith lifted :=
      isTwoSidedCert_liftSmithData hstab.2.2.1 hsub.2.1
    have hlift_snf : IsSmithNormalForm lifted.smith := by
      have hp_dvd_sub : ∀ i : Fin k, stab.1.smith 0 0 ∣ sub.1.smith i i := by
        intro i
        rw [← hsub.2.1.forward]
        exact dvd_mul_mul_of_dvd_entries
          (fun r c ↦ hstab.2.2.1.pivot_dvd_lower r.succ c.succ
            (Fin.succ_ne_zero r) (Fin.succ_ne_zero c)) i i
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro h; exact absurd rfl h
        · intro _; simp [lifted, liftSmithData, liftMatrix]
        · intro _; simp [lifted, liftSmithData, liftMatrix]
        · intro hne
          simp only [lifted, liftSmithData, liftMatrix, Matrix.of_apply, Fin.cases_succ]
          exact hsub.2.2.1.off_diag_zero fun h ↦ hne (congrArg Fin.succ h)
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp only [lifted, liftSmithData, liftMatrix, Matrix.of_apply, Fin.cases_zero]
          exact hstab.2.2.1.pivot_pos
        · simp only [lifted, liftSmithData, liftMatrix, Matrix.of_apply, Fin.cases_succ]
          exact hsub.2.2.1.diag_pos i'
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro _; exact dvd_refl _
        · intro _
          simp only [lifted, liftSmithData, liftMatrix, Matrix.of_apply, Fin.cases_zero,
            Fin.cases_succ]
          exact hp_dvd_sub j'
        · intro hle; exact absurd hle (by simp)
        · intro hle
          simp only [lifted, liftSmithData, liftMatrix, Matrix.of_apply, Fin.cases_succ]
          exact hsub.2.2.1.diag_dvd
            (Fin.le_def.mpr (by have := Fin.le_def.mp hle; simpa using this))
    have hlift_w :
        matrixBitLength lifted.leftMul ≤ max 1 (smithTransformWidth k w) ∧
        matrixBitLength lifted.leftInv ≤ max 1 (smithTransformWidth k w) ∧
        matrixBitLength lifted.rightMul ≤ max 1 (smithTransformWidth k w) ∧
        matrixBitLength lifted.rightInv ≤ max 1 (smithTransformWidth k w) :=
      ⟨matrixBitLength_liftMatrix_one hsub.2.2.2.1,
        matrixBitLength_liftMatrix_one hsub.2.2.2.2.1,
        matrixBitLength_liftMatrix_one hsub.2.2.2.2.2.1,
        matrixBitLength_liftMatrix_one hsub.2.2.2.2.2.2.1⟩
    have hcomp_w := certComposePure_width_symm
      hstab.2.2.2.2.1 hstab.2.2.2.2.2.1 hstab.2.2.2.2.2.2.1 hstab.2.2.2.2.2.2.2.1
      hlift_w.1 hlift_w.2.1 hlift_w.2.2.1 hlift_w.2.2.2
    have hcomp_cost : traceCost comp.2 ≤
        compBound (k + 1) (stabTransformWidth (k + 1) w) (max 1 (smithTransformWidth k w)) :=
      certComposeExec_cost_le
        hstab.2.2.2.2.1 hstab.2.2.2.2.2.1 hstab.2.2.2.2.2.2.1 hstab.2.2.2.2.2.2.2.1
        hlift_w.1 hlift_w.2.1 hlift_w.2.2.1 hlift_w.2.2.2
    have hBp_det : ((fullStabilizePure A hA).smith.submatrix Fin.succ Fin.succ).det ≠ 0 := by
      rw [← hstab.1]; exact hB_det
    have halign_sub : sub.1 = kannanBachemPure
        ((fullStabilizePure A hA).smith.submatrix Fin.succ Fin.succ) hBp_det := by
      have hsubst : ∀ (X Y : Matrix (Fin k) (Fin k) ℤ) (hX : X.det ≠ 0) (hY : Y.det ≠ 0),
          X = Y → kannanBachemPure X hX = kannanBachemPure Y hY := by
        intro X Y hX hY hXY; subst hXY; rfl
      exact hsub.1.trans (hsubst _ _ _ _ (congrArg (fun d ↦ d.smith.submatrix Fin.succ Fin.succ)
        hstab.1))
    change comp.1 = kannanBachemPure A hA ∧ IsTwoSidedCert A comp.1 ∧
      IsSmithNormalForm comp.1.smith ∧
      matrixBitLength comp.1.leftMul ≤ smithTransformWidth (k + 1) w ∧
      matrixBitLength comp.1.leftInv ≤ smithTransformWidth (k + 1) w ∧
      matrixBitLength comp.1.rightMul ≤ smithTransformWidth (k + 1) w ∧
      matrixBitLength comp.1.rightInv ≤ smithTransformWidth (k + 1) w ∧
      traceCost (stab.2 ++ sub.2 ++ comp.2) ≤ smithWorkBound (k + 1) w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold kannanBachemPure; dsimp only
      rw [hcomp_val]; dsimp only [lifted]; rw [hstab.1, halign_sub]
    · rw [hcomp_val]; exact certComposePure_cert hstab.2.1 hlift_cert
    · rw [hcomp_val, certComposePure_smith]; exact hlift_snf
    · rw [hcomp_val]; exact hcomp_w.1
    · rw [hcomp_val]; exact hcomp_w.2.1
    · rw [hcomp_val]; exact hcomp_w.2.2.1
    · rw [hcomp_val]; exact hcomp_w.2.2.2
    · simp only [traceCost_append, smithWorkBound_succ]
      have hc1 : traceCost stab.2 ≤ stabBound (k + 1) w := hstab.2.2.2.2.2.2.2.2
      have hc2 : traceCost sub.2 ≤ smithWorkBound k w := hsub.2.2.2.2.2.2.2
      omega

/-! ### Propositions 4.1 & 6.1 and closed execution/output bounds -/

/-- **Proposition 4.1 (Strong functional correctness, `main.tex:438--440`)**:
For every nonsingular square integer matrix `A`, the pure and instrumented Kannan--Bachem
reductions return the exact same five matrices `(S, U, U⁻¹, V, V⁻¹)`, satisfying
`eq:forward`--`eq:vinv` (`IsTwoSidedCert A d`), `IsSmithNormalForm S`, and canonicality
`S = canonicalSmithMatrix A hA`. -/
theorem strong_functional_correctness {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    let res := kannanBachemExec A hA
    res.1 = kannanBachemPure A hA ∧
    IsTwoSidedCert A res.1 ∧
    IsSmithNormalForm res.1.smith ∧
    res.1.smith = canonicalSmithMatrix A hA := by
  set w := workWidth n (matrixBitLength A)
  have hM : matrixBitLength A ≤ w := le_max_left _ _
  have hdet : integerBitLength A.det ≤ w :=
    le_trans (integerBitLength_det_le_detWidthBound (le_refl _)) (le_max_right _ _)
  have hspec := kannanBachemExec_spec hA hM hdet
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    eq_canonicalSmithMatrix_of_isSmithNormalForm hA hspec.2.1 hspec.2.2.1⟩

/-- **Proposition 6.1 (Trace alignment, `main.tex:550--552`)** combined with the Section 7.4
closed bounds (`eq:closedexec`, `eq:certbound`, `eq:outputentry`):
for every nonsingular `A`, execution value equals pure value, the reported cost is the fold
`traceCost (kannanBachemExec A hA).2`, the cost is bounded by `Exec(n, matrixBitLength A)`,
and every matrix of the five-matrix output has bit length `≤ outputEntryWidth n b`. -/
theorem trace_alignment_and_closed_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    let res := kannanBachemExec A hA
    let b := matrixBitLength A
    res.1 = kannanBachemPure A hA ∧
    traceCost res.2 = (res.2.map ArithCharge.cost).sum ∧
    traceCost res.2 ≤ closedExecBound n b ∧
    matrixBitLength res.1.smith ≤ outputEntryWidth n b ∧
    matrixBitLength res.1.leftMul ≤ outputEntryWidth n b ∧
    matrixBitLength res.1.leftInv ≤ outputEntryWidth n b ∧
    matrixBitLength res.1.rightMul ≤ outputEntryWidth n b ∧
    matrixBitLength res.1.rightInv ≤ outputEntryWidth n b := by
  set b := matrixBitLength A
  set w := workWidth n b
  have hM : matrixBitLength A ≤ w := le_max_left _ _
  have hdet : integerBitLength A.det ≤ w :=
    le_trans (integerBitLength_det_le_detWidthBound (le_refl b)) (le_max_right _ _)
  have hspec := kannanBachemExec_spec hA hM hdet
  have hsmith_bl : matrixBitLength (kannanBachemExec A hA).1.smith ≤ outputEntryWidth n b := by
    have h1 := matrixBitLength_le_of_isSmithNormalForm hspec.2.2.1
    have h2 : integerBitLength (kannanBachemExec A hA).1.smith.det = integerBitLength A.det := by
      change (kannanBachemExec A hA).1.smith.det.natAbs.size = A.det.natAbs.size
      rw [hspec.2.1.natAbs_det_eq]
    rw [h2] at h1
    exact le_trans (le_trans h1 (integerBitLength_det_le_detWidthBound (le_refl b)))
      (le_max_left _ _)
  have hcert_le : certWidthBound n b ≤ outputEntryWidth n b := le_max_right _ _
  exact ⟨hspec.1, traceCost_eq_sum _, hspec.2.2.2.2.2.2.2, hsmith_bl,
    le_trans hspec.2.2.2.1 hcert_le,
    le_trans hspec.2.2.2.2.1 hcert_le,
    le_trans hspec.2.2.2.2.2.1 hcert_le,
    le_trans hspec.2.2.2.2.2.2.1 hcert_le⟩

end Papers.arxiv_2607_22524
