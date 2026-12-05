module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockThomas
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_17186.Defs
public import Papers.arxiv_2605_17186.MatrixTelegraphEquiv
public import Papers.arxiv_2605_17186.MatrixTelegraphMultiplier
public import Papers.arxiv_2605_17186.Models

import Mathlib.Analysis.PSeries

/-!
# Block-Tridiagonal Stationary Recurrence and Forward-Iteration Instability

Formalizes the block-tridiagonal stationary equivalence (`sec:steady`, `app:steady_recurrence`),
Block-Thomas matrix-continued-fraction ratios, and forward-iteration instability
(`app:steady_instability`) from `arXiv:2605.17186`.
-/

public section

namespace Papers.arxiv_2605_17186

open Filter

/-! ### 4. Block-Tridiagonal Stationary Recurrence and Forward-Iteration Instability -/

section SteadyBlockThomasAndInstability

section BlockThomas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence between `Matrix.IsBlockTridiagSol` for `(telegraphSubDiag, telegraphDiag,
telegraphSupDiag)` and the stationary telegraph recurrence `telegraphMasterOp G P m = d m` on
`0..M` with absorbing boundary `P_{M + 1} = 0`. -/
theorem isBlockTridiagSol_telegraph_iff (G : TelegraphMatrices ι) (d P : ℕ → (ι → ℝ))
    (M : ℕ) :
    Matrix.IsBlockTridiagSol (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) d M P ↔
      (∀ m < M, telegraphMasterOp G P m = d m) ∧
        telegraphMasterOp G (fun k ↦ if k ≤ M then P k else 0) M = d M := by
  rw [Matrix.isBlockTridiagSol_iff]
  have hm_eq : ∀ m < M,
      (if 1 ≤ m then
        (telegraphSubDiag G m).mulVec (P (m - 1)) + (telegraphDiag G m).mulVec (P m) +
          (telegraphSupDiag G m).mulVec (P (m + 1))
      else (telegraphDiag G 0).mulVec (P 0) + (telegraphSupDiag G 0).mulVec (P 1)) =
        telegraphMasterOp G P m := fun m _ ↦ by
    rw [telegraphMasterOp_def]
    simp only [telegraphSubDiag_apply, telegraphDiag_apply, telegraphSupDiag_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rcases m with _ | m
    · simp
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, smul_sub, smul_smul,
        mul_comm G.mu]
      abel
  have hM_eq : (if M = 0 then (telegraphDiag G 0).mulVec (P 0)
      else (telegraphSubDiag G M).mulVec (P (M - 1)) + (telegraphDiag G M).mulVec (P M)) =
      telegraphMasterOp G (fun k ↦ if k ≤ M then P k else 0) M := by
    rw [telegraphMasterOp_def]
    simp only [telegraphSubDiag_apply, telegraphDiag_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rcases M with _ | M
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_rfl,
        Nat.le_add_left, Nat.add_sub_cancel, show ¬(M + 1 + 1 ≤ M + 1) by omega,
        show M ≤ M + 1 by omega, smul_zero, zero_sub, smul_neg, smul_smul, mul_comm G.mu]
      abel
  constructor
  · rintro ⟨h0, h0pos, hmid, hlast⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [← hm_eq m hm]
      rcases m with _ | m
      · exact h0pos hm
      · exact hmid (m + 1) (Nat.succ_pos m) hm
    · rw [← hM_eq]
      rcases M with _ | M
      · exact h0 rfl
      · exact hlast (Nat.succ_pos M)
  · rintro ⟨hlt, hM⟩
    refine ⟨fun h0 ↦ ?_, fun h0pos ↦ ?_, fun m hm1 hmM ↦ ?_, fun hpos ↦ ?_⟩
    · subst h0; rw [← hM_eq] at hM; simpa using hM
    · simpa [← hm_eq 0 h0pos] using hlt 0 h0pos
    · simpa [← hm_eq m hmM, hm1] using hlt m hmM
    · have hM0 : M ≠ 0 := hpos.ne'
      simpa [← hM_eq, hM0] using hM

/-- Homogeneous (`d = 0`) stationary telegraph equivalence with `Matrix.IsBlockTridiagSol`
(`eq:steady_recurrence`). -/
theorem isBlockTridiagSol_telegraph_zero_iff (G : TelegraphMatrices ι) (P : ℕ → (ι → ℝ))
    (M : ℕ) :
    Matrix.IsBlockTridiagSol (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) 0 M P ↔
      (∀ m < M, telegraphMasterOp G P m = 0) ∧
        telegraphMasterOp G (fun k ↦ if k ≤ M then P k else 0) M = 0 := by
  simpa using isBlockTridiagSol_telegraph_iff G 0 P M

/-- Initial Block-Thomas pivot `P_0 = A` for the stationary telegraph system. -/
@[grind =]
theorem telegraph_blockThomasPivot_zero (G : TelegraphMatrices ι) :
    Matrix.blockThomasPivot (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) 0 =
      G.matA := by
  simp [Matrix.blockThomasPivot_zero]

/-- Inductive Block-Thomas pivot `P_{m + 1} = B R_m + A - (m + 1) μ I`. -/
theorem telegraph_blockThomasPivot_succ (G : TelegraphMatrices ι) (m : ℕ) :
    Matrix.blockThomasPivot (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) (m + 1) =
      G.matB *
        Matrix.blockThomasR (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) m +
        G.matA - (((m + 1 : ℕ) : ℝ) * G.mu) • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.blockThomasPivot_succ, telegraphSubDiag_apply, telegraphDiag_apply]; abel

/-- Initial Block-Thomas multiplier `R_0 = -μ A⁻¹` (`eq:steady_thomas_R`). -/
theorem telegraph_blockThomasR_zero (G : TelegraphMatrices ι) :
    Matrix.blockThomasR (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) 0 =
      (-G.mu) • (G.matA)⁻¹ := by
  rw [Matrix.blockThomasR_def, telegraph_blockThomasPivot_zero, telegraphSupDiag_apply]
  simp [smul_neg]

/-- Inductive Block-Thomas multiplier `R_{m + 1} = -(m + 2) μ (B R_m + A - (m + 1) μ I)⁻¹`
(`eq:steady_thomas_R`). -/
theorem telegraph_blockThomasR_succ (G : TelegraphMatrices ι) (m : ℕ) :
    Matrix.blockThomasR (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) (m + 1) =
      (-(((m + 2 : ℕ) : ℝ) * G.mu)) •
        (G.matB *
          Matrix.blockThomasR (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) m +
          G.matA - (((m + 1 : ℕ) : ℝ) * G.mu) • (1 : Matrix ι ι ℝ))⁻¹ := by
  rw [Matrix.blockThomasR_def, telegraph_blockThomasPivot_succ, telegraphSupDiag_apply]
  have hm2 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
  rw [hm2]
  simp [smul_neg]

/-- **Homogeneous Block-Thomas boundary reduction (`eq:steady_thomas_R`, `app:steady_recurrence`)**:
under interior pivot invertibility `∀ m < M, IsUnit (blockThomasPivot ... m)` (allowing a singular
terminal pivot `M_M` at `m = M`), a sequence `P` solves the homogeneous stationary telegraph
recurrence on `0..M` with absorbing boundary `P_{M + 1} = 0` if and only if `M_M P_M = 0` and
`P_m = R_m P_{m + 1}` for every `m < M`. -/
theorem isBlockTridiagSol_telegraph_zero_iff_reduced (G : TelegraphMatrices ι)
    {M : ℕ} (hP : ∀ m < M, IsUnit (Matrix.blockThomasPivot
      (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) m)) (P : ℕ → (ι → ℝ)) :
    ((∀ m < M, telegraphMasterOp G P m = 0) ∧
        telegraphMasterOp G (fun k ↦ if k ≤ M then P k else 0) M = 0) ↔
      Matrix.mulVec (Matrix.blockThomasPivot
        (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) M) (P M) = 0 ∧
      ∀ m < M, P m = Matrix.mulVec (Matrix.blockThomasR
        (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) m) (P (m + 1)) := by
  rw [← isBlockTridiagSol_telegraph_zero_iff]
  exact Matrix.isBlockTridiagSol_zero_iff_reduced hP P

/-- Under invertible Block-Thomas pivots on `0..M`, the assembled telegraph block-tridiagonal
matrix is invertible and `d`-forced systems have unique truncated solutions given by
`Matrix.blockThomasSolve` (`app:steady_recurrence`). -/
theorem existsUnique_telegraph_blockTridiagSol (G : TelegraphMatrices ι) (d : ℕ → (ι → ℝ))
    {M : ℕ} (hP : ∀ m ≤ M, IsUnit (Matrix.blockThomasPivot
      (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) m)) :
    IsUnit (Matrix.blockTridiagMatrix
        (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) M) ∧
      (∃! P : ℕ → (ι → ℝ),
        ((∀ m < M, telegraphMasterOp G P m = d m) ∧
          telegraphMasterOp G (fun k ↦ if k ≤ M then P k else 0) M = d M) ∧
        ∀ m, M < m → P m = 0) ∧
      (∀ P, Matrix.IsBlockTridiagSol
          (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) 0 M P ↔
        Matrix.mulVec (Matrix.blockThomasPivot
          (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) M) (P M) = 0 ∧
        ∀ m < M, P m = Matrix.mulVec (Matrix.blockThomasR
          (telegraphSubDiag G) (telegraphDiag G) (telegraphSupDiag G) m) (P (m + 1))) := by
  refine ⟨Matrix.isUnit_blockTridiagMatrix_of_isUnit hP, ?_, ?_⟩
  · have hu := Matrix.existsUnique_isBlockTridiagSol_of_isUnit (B := telegraphSubDiag G)
      (A := telegraphDiag G) (C := telegraphSupDiag G) d hP
    simpa only [isBlockTridiagSol_telegraph_iff] using hu
  · intro P
    exact Matrix.isBlockTridiagSol_zero_iff_reduced (fun m hm ↦ hP m hm.le) P

end BlockThomas

section ForwardInstability

variable {ι : Type*} [Fintype ι]

/-- Naive forward iteration solving the steady-state three-term recurrence `L P = 0` from `P_0`
(`app:steady_instability`). -/
noncomputable def telegraphForwardRec (G : TelegraphMatrices ι) (P₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => P₀
  | 1 => (1 / G.mu) • (-G.matA.mulVec P₀)
  | m + 2 =>
      (1 / (((m + 2 : ℕ) : ℝ) * G.mu)) •
        ((((m + 1 : ℕ) : ℝ) * G.mu) • telegraphForwardRec G P₀ (m + 1) -
          G.matA.mulVec (telegraphForwardRec G P₀ (m + 1)) -
          G.matB.mulVec (telegraphForwardRec G P₀ m))

/-- Base step `m = 0` of `telegraphForwardRec`. -/
@[simp, grind =]
theorem telegraphForwardRec_zero (G : TelegraphMatrices ι) (P₀ : ι → ℝ) :
    telegraphForwardRec G P₀ 0 = P₀ := (rfl)

/-- First step `m = 1` of `telegraphForwardRec`. -/
@[simp, grind =]
theorem telegraphForwardRec_one (G : TelegraphMatrices ι) (P₀ : ι → ℝ) :
    telegraphForwardRec G P₀ 1 = (1 / G.mu) • (-G.matA.mulVec P₀) := (rfl)

/-- Inductive step `m + 2` of `telegraphForwardRec`. -/
theorem telegraphForwardRec_add_two (G : TelegraphMatrices ι) (P₀ : ι → ℝ) (m : ℕ) :
    telegraphForwardRec G P₀ (m + 2) =
      (1 / (((m + 2 : ℕ) : ℝ) * G.mu)) •
        ((((m + 1 : ℕ) : ℝ) * G.mu) • telegraphForwardRec G P₀ (m + 1) -
          G.matA.mulVec (telegraphForwardRec G P₀ (m + 1)) -
          G.matB.mulVec (telegraphForwardRec G P₀ m)) := (rfl)

/-- For `G.mu ≠ 0`, `telegraphForwardRec G P₀` satisfies `telegraphMasterOp G ... m = 0` for
every `m : ℕ`. -/
theorem telegraphMasterOp_telegraphForwardRec_eq_zero {G : TelegraphMatrices ι} (hmu : G.mu ≠ 0)
    (P₀ : ι → ℝ) (m : ℕ) :
    telegraphMasterOp G (telegraphForwardRec G P₀) m = 0 := by
  rw [telegraphMasterOp_def]
  rcases m with _ | m
  · simp only [Nat.cast_zero, zero_smul, sub_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero,
      Nat.zero_add, Nat.cast_one, telegraphForwardRec_zero, telegraphForwardRec_one,
      smul_neg, smul_smul]
    rw [one_mul, mul_one_div_cancel hmu, one_smul, add_neg_cancel]
  · ext i
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, telegraphForwardRec_add_two,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    push_cast; field_simp [hmu, hm2]; ring

/-- Additivity of `telegraphForwardRec` in the initial vector `P₀`. -/
theorem telegraphForwardRec_add (G : TelegraphMatrices ι) (P₀ Q₀ : ι → ℝ) (m : ℕ) :
    telegraphForwardRec G (P₀ + Q₀) m =
      telegraphForwardRec G P₀ m + telegraphForwardRec G Q₀ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [Matrix.mulVec_add, smul_add, add_comm]
    · rw [telegraphForwardRec_add_two, telegraphForwardRec_add_two, telegraphForwardRec_add_two,
        ih (m + 1) (by omega), ih m (by omega), Matrix.mulVec_add, Matrix.mulVec_add]
      module

/-- Scalar homogeneity of `telegraphForwardRec` in the initial vector `P₀`. -/
theorem telegraphForwardRec_smul (G : TelegraphMatrices ι) (c : ℝ) (P₀ : ι → ℝ) (m : ℕ) :
    telegraphForwardRec G (c • P₀) m = c • telegraphForwardRec G P₀ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp only [Nat.zero_add, telegraphForwardRec_one, Matrix.mulVec_smul, smul_neg,
        smul_smul, mul_comm]
    · rw [telegraphForwardRec_add_two, telegraphForwardRec_add_two, ih (m + 1) (by omega),
        ih m (by omega), Matrix.mulVec_smul, Matrix.mulVec_smul]
      module

/-- Rising-factorial amplitude sequence `c_{m + 1} = ((m + r)/(m + 1)) c_m`, `c_0 = 1`. -/
noncomputable def forwardEigenCoeff (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ((m : ℝ) + r) / ((m + 1 : ℕ) : ℝ) * forwardEigenCoeff r m

/-- Base step `m = 0` of `forwardEigenCoeff`. -/
@[simp, grind =]
theorem forwardEigenCoeff_zero (r : ℝ) : forwardEigenCoeff r 0 = 1 := (rfl)

/-- Inductive step `m + 1` of `forwardEigenCoeff`. -/
theorem forwardEigenCoeff_succ (r : ℝ) (m : ℕ) :
    forwardEigenCoeff r (m + 1) = ((m : ℝ) + r) / ((m + 1 : ℕ) : ℝ) * forwardEigenCoeff r m := (rfl)

/-- Exact forward-iteration trajectory along an eigenmode `v` of `-A / μ` (`A v = -μ r v`) in
`ker B`. -/
theorem telegraphForwardRec_eigenmode {G : TelegraphMatrices ι} {v : ι → ℝ} {r : ℝ}
    (hmu : G.mu ≠ 0) (hvA : G.matA.mulVec v = -(G.mu * r) • v) (hvB : G.matB.mulVec v = 0)
    (m : ℕ) : telegraphForwardRec G v m = forwardEigenCoeff r m • v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [telegraphForwardRec_one, forwardEigenCoeff_succ, forwardEigenCoeff_zero, mul_one,
        Nat.cast_zero, zero_add, Nat.cast_one, div_one, hvA, neg_smul, neg_neg, smul_smul]
      congr 1; field_simp [hmu]
    · simp only [telegraphForwardRec_add_two, ih (m + 1) (by omega), ih m (by omega),
        Matrix.mulVec_smul, hvA, hvB, smul_zero, sub_zero, smul_neg, neg_smul, sub_neg_eq_add,
        smul_smul, ← add_smul, forwardEigenCoeff_succ]
      congr 1
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
      push_cast; field_simp [hmu, hm2]; ring

/-- Linear growth lower bound `‖P_m‖ ≥ (m + 1) ‖v‖` when eigenvalue `r ≥ 2`. -/
theorem norm_telegraphForwardRec_eigenmode_ge {G : TelegraphMatrices ι} {v : ι → ℝ} {r : ℝ}
    (hmu : G.mu ≠ 0) (hr : 2 ≤ r) (hvA : G.matA.mulVec v = -(G.mu * r) • v)
    (hvB : G.matB.mulVec v = 0) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * ‖v‖ ≤ ‖telegraphForwardRec G v m‖ := by
  rw [telegraphForwardRec_eigenmode hmu hvA hvB m, norm_smul, Real.norm_eq_abs]
  have hge : ((m + 1 : ℕ) : ℝ) ≤ forwardEigenCoeff r m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [forwardEigenCoeff_succ]
      have h1 : (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) ≤
          ((m : ℝ) + r) / ((m + 1 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        push_cast; linarith
      calc ((m + 1 + 1 : ℕ) : ℝ)
          = ((((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            push_cast; field_simp [hm1]
        _ ≤ (((m : ℝ) + r) / ((m + 1 : ℕ) : ℝ)) * forwardEigenCoeff r m := by
            refine mul_le_mul h1 ih (Nat.cast_nonneg _) (by positivity)
  have hpos : 0 ≤ forwardEigenCoeff r m := (Nat.cast_nonneg (m + 1)).trans hge
  rw [abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right hge (norm_nonneg v)

/-- Unconditional divergence `‖P_m‖ → ∞` for any unstable eigenmode (`1 < r`, `v ≠ 0`) of `-A/μ`
in `ker B` (`app:steady_instability`). -/
theorem tendsto_norm_telegraphForwardRec_eigenmode {G : TelegraphMatrices ι} {v : ι → ℝ} {r : ℝ}
    (hmu : G.mu ≠ 0) (hr : 1 < r) (hv0 : v ≠ 0) (hvA : G.matA.mulVec v = -(G.mu * r) • v)
    (hvB : G.matB.mulVec v = 0) :
    Tendsto (fun m ↦ ‖telegraphForwardRec G v m‖) atTop atTop := by
  have hharm : ∀ m : ℕ, 1 + (r - 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
      forwardEigenCoeff r m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [forwardEigenCoeff_succ, Finset.sum_range_succ]
      have hH : 0 ≤ ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hfac : ((m : ℝ) + r) / ((m + 1 : ℕ) : ℝ) = 1 + (r - 1) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1.ne']; ring
      have hstep : 1 + (r - 1) * (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) +
            1 / ((m + 1 : ℕ) : ℝ)) ≤
          (1 + (r - 1) / ((m + 1 : ℕ) : ℝ)) *
            (1 + (r - 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        have hpos : 0 ≤ (r - 1) ^ 2 / ((m + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by positivity
        linarith [show (1 + (r - 1) / ((m + 1 : ℕ) : ℝ)) *
            (1 + (r - 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
          1 + (r - 1) * (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) +
            1 / ((m + 1 : ℕ) : ℝ)) +
          (r - 1) ^ 2 / ((m + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) by ring]
      rw [hfac]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have htend : Tendsto (fun m : ℕ ↦
      (1 + (r - 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) * ‖v‖) atTop atTop := by
    have hsum_cast : ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) := fun m ↦
      Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    have h1 : Tendsto (fun m : ℕ ↦
        1 + (r - 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) atTop atTop := by
      simp_rw [hsum_cast]
      exact tendsto_const_nhds.add_atTop
        (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (sub_pos.mpr hr))
    exact h1.atTop_mul_const (norm_pos_iff.mpr hv0)
  refine tendsto_atTop_mono (fun m ↦ ?_) htend
  rw [telegraphForwardRec_eigenmode hmu hvA hvB m, norm_smul, Real.norm_eq_abs]
  have hpos : 0 ≤ forwardEigenCoeff r m := (by positivity : (0 : ℝ) ≤ 1 + _).trans (hharm m)
  rw [abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (hharm m) (norm_nonneg v)

/-- Arbitrarily small initial perturbations `P₀ + ε v` diverge unconditionally under forward
iteration whenever `-A / μ` has an eigenmode `v` in `ker B` with eigenvalue `r > 1`. -/
theorem tendsto_norm_telegraphForwardRec_perturbation {G : TelegraphMatrices ι} (P₀ v : ι → ℝ)
    {eps r : ℝ} (hmu : G.mu ≠ 0) (heps : eps ≠ 0) (hr : 1 < r) (hv0 : v ≠ 0)
    (hvA : G.matA.mulVec v = -(G.mu * r) • v) (hvB : G.matB.mulVec v = 0) :
    Tendsto (fun m ↦ ‖telegraphForwardRec G (P₀ + eps • v) m - telegraphForwardRec G P₀ m‖)
      atTop atTop := by
  have heq : (fun m ↦ ‖telegraphForwardRec G (P₀ + eps • v) m - telegraphForwardRec G P₀ m‖) =
      fun m ↦ |eps| * ‖telegraphForwardRec G v m‖ := funext fun m ↦ by
    rw [telegraphForwardRec_add, telegraphForwardRec_smul, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs]
  rw [heq]
  exact (tendsto_norm_telegraphForwardRec_eigenmode hmu hr hv0 hvA hvB).const_mul_atTop
    (abs_pos.mpr heps)

/-- Concrete conservative Peccoud–Ycart witness (`0 < μ`) demonstrating unbounded forward-iteration
instability `‖P_m‖ ≥ (m + 1) ‖v‖ → ∞` for `v = ![1, -1]` (`r = 2 > 1`). -/
theorem conservative_telegraph_forward_instability_witness {mu : ℝ} (hmu : 0 < mu) :
    let G := peccoudYcartTelegraph mu mu 0 mu
    let v : Fin 2 → ℝ := ![1, -1]
    IsConservativeTelegraph G ∧
      (∀ m, ((m + 1 : ℕ) : ℝ) * ‖v‖ ≤ ‖telegraphForwardRec G v m‖) ∧
      Tendsto (fun m ↦ ‖telegraphForwardRec G v m‖) atTop atTop := by
  intro G v
  have hcons : IsConservativeTelegraph G :=
    isConservativeTelegraph_peccoudYcart hmu hmu.le hmu.le le_rfl
  have hv0 : v ≠ 0 := fun h ↦ by have := congrFun h 0; simp [v] at this
  have hGmu : G.mu = mu := peccoudYcartTelegraph_mu mu mu 0 mu
  have hvA : G.matA.mulVec v = -(G.mu * 2) • v := by
    ext i; fin_cases i <;> simp [G, v, Matrix.mulVec_apply_eq_sum] <;> ring
  have hvB : G.matB.mulVec v = 0 := by
    ext i; fin_cases i <;> simp [G, v, Matrix.mulVec_apply_eq_sum]
  exact ⟨hcons, norm_telegraphForwardRec_eigenmode_ge (hGmu ▸ hmu.ne') (by norm_num) hvA hvB,
    tendsto_norm_telegraphForwardRec_eigenmode (hGmu ▸ hmu.ne') (by norm_num) hv0 hvA hvB⟩

end ForwardInstability

end SteadyBlockThomasAndInstability

end Papers.arxiv_2605_17186

end
