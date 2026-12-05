module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel J. K. Chin, Maximilian Schiffer,
   "Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear
   Memory", arXiv:2609.33814 (v1), https://arxiv.org/abs/2609.33814. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33814.Defs

/-!
# Overrelaxed BDRS, Relation to BPRS, Dual O-BDRS, and Matched-Temperature Identities

This module formalizes the multiplicative step-correction factorization of primal--dual BDRS,
its relation to Bregman Peaceman--Rachford splitting (BPRS), the primal--dual Overrelaxed BDRS
(O-BDRS) iteration, the linear-memory Dual O-BDRS formulation as overrelaxed annealed Sinkhorn,
and the matched-temperature schedule identities under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33814.stepCorrection`,
  `Papers.arxiv_2609_33814.bdrsX_succ_eq_hadamard_stepCorrection`,
  `Papers.arxiv_2609_33814.bprsHalfState`, `Papers.arxiv_2609_33814.bprsSingleState`,
  `Papers.arxiv_2609_33814.bprsHalf_eq_bprsSingle`,
  `Papers.arxiv_2609_33814.bprsInterpUpdate`.
- `Papers.arxiv_2609_33814.obdrsState`, `Papers.arxiv_2609_33814.obdrs_one_eq_bdrs`,
  `Papers.arxiv_2609_33814.obdrsAlpha`, `Papers.arxiv_2609_33814.obdrsBeta`,
  `Papers.arxiv_2609_33814.obdrsX_succ_eq_diagonal_mul`.
- `Papers.arxiv_2609_33814.obdrsKernel`, `Papers.arxiv_2609_33814.obdrsExtrap`,
  `Papers.arxiv_2609_33814.geomOverrelax`, `Papers.arxiv_2609_33814.dualObdrsState`,
  `Papers.arxiv_2609_33814.dualObdrsPlan`, `Papers.arxiv_2609_33814.dualObdrs_eq_obdrs`,
  `Papers.arxiv_2609_33814.dualObdrs_eq_obdrs_of_mem_Ico`.
- `Papers.arxiv_2609_33814.matchedTemp_floor_mismatch`,
  `Papers.arxiv_2609_33814.matchedTerminalTemp_eq`,
  `Papers.arxiv_2609_33814.matchedTerminalTemp_kernel_eq`.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex` (§3.3, ,
  `\eqref{eq:o_bdrs_x}`, , `\eqref{eq:obdrs_sinkhorn_sweep}`,
  `\eqref{eq:obdrs_overrelaxation}`, `\eqref{eq:obdrs_dual_state}`).
- `appendices/app_a_bdrs_update.tex` (,
  `\eqref{eq:bprs_u_half}`--`\eqref{eq:bprs_x_free}`).
- `appendices/app_pure_dual_a_bdrs_proof.tex`
  (, `\eqref{eq:dual-o-bdrs-alpha}`--
  `\eqref{eq:dual-o-bdrs-x}`, `\eqref{eq:obdrs_row_substitution}`).
- `appendices/app_experiments.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Multiplicative correction factorization and relation to BPRS -/

section StepCorrection
/-- Elementwise multiplicative step-correction matrix `K ⊙ (u vᵀ)`. -/
def stepCorrection {ι κ : Type*} (K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : Matrix ι κ ℝ :=
  of fun i j ↦ K i j * (u i * v j)
theorem stepCorrection_def {ι κ : Type*} (K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    stepCorrection K u v = of fun i j ↦ K i j * (u i * v j) := by rfl
@[simp, grind =] theorem stepCorrection_apply {ι κ : Type*} (K : Matrix ι κ ℝ) (u : ι → ℝ)
    (v : κ → ℝ) (i : ι) (j : κ) : stepCorrection K u v i j = K i j * (u i * v j) := by rfl
theorem stepCorrection_eq_hadamard_vecMulVec {ι κ : Type*} (K : Matrix ι κ ℝ) (u : ι → ℝ)
    (v : κ → ℝ) : stepCorrection K u v = K ⊙ vecMulVec u v := by ext i j; simp [vecMulVec_apply]
theorem stepCorrection_pos {ι κ : Type*} {K : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hK : ∀ i j, 0 < K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (i : ι) (j : κ) :
    0 < stepCorrection K u v i j := mul_pos (hK i j) (mul_pos (hu i) (hv j))

/-- BDRS--BPRS interpolating primal update
`X ⊙ (K ⊙ u (vPrev)ᵀ)^{\odot (lam - 1)} ⊙ (K ⊙ u vᵀ)`. -/
def bprsInterpUpdate {ι κ : Type*} (X K : Matrix ι κ ℝ) (u : ι → ℝ) (vPrev v : κ → ℝ)
    (lam : ℝ) : Matrix ι κ ℝ :=
  X ⊙ hadamardRpow (stepCorrection K u vPrev) (lam - 1) ⊙ stepCorrection K u v
theorem bprsInterpUpdate_def {ι κ : Type*} (X K : Matrix ι κ ℝ) (u : ι → ℝ) (vPrev v : κ → ℝ)
    (lam : ℝ) : bprsInterpUpdate X K u vPrev v lam =
      X ⊙ hadamardRpow (stepCorrection K u vPrev) (lam - 1) ⊙ stepCorrection K u v := by rfl
@[simp, grind =] theorem bprsInterpUpdate_apply {ι κ : Type*} (X K : Matrix ι κ ℝ) (u : ι → ℝ)
    (vPrev v : κ → ℝ) (lam : ℝ) (i : ι) (j : κ) : bprsInterpUpdate X K u vPrev v lam i j =
      X i j * (K i j * (u i * vPrev j)) ^ (lam - 1) * (K i j * (u i * v j)) := by
  simp [bprsInterpUpdate_def]
/-- At `lam = 1`, `bprsInterpUpdate` equals the BDRS primal update `X ⊙ stepCorrection K u v`. -/
theorem bprsInterpUpdate_one {ι κ : Type*} (X K : Matrix ι κ ℝ) (u : ι → ℝ) (vPrev v : κ → ℝ) :
    bprsInterpUpdate X K u vPrev v 1 = X ⊙ stepCorrection K u v := by ext i j; simp
/-- At `lam = 2`, `bprsInterpUpdate` equals the single-step BPRS primal update. -/
theorem bprsInterpUpdate_two {ι κ : Type*} (X K : Matrix ι κ ℝ) (u : ι → ℝ) (vPrev v : κ → ℝ) :
    bprsInterpUpdate X K u vPrev v 2 =
      of fun i j ↦ (u i) ^ 2 * (X i j * (K i j) ^ 2) * (vPrev j * v j) := by
  ext i j; simp [show (2 : ℝ) - 1 = 1 by norm_num]; ring
/-- Replacing `vPrev` by `v` in `bprsInterpUpdate` gives the O-BDRS primal update. -/
theorem bprsInterpUpdate_same {ι κ : Type*} (X : Matrix ι κ ℝ) {K : Matrix ι κ ℝ} {u : ι → ℝ}
    {v : κ → ℝ} (hK : ∀ i j, 0 < K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (lam : ℝ) :
    bprsInterpUpdate X K u v v lam = X ⊙ hadamardRpow (stepCorrection K u v) lam := by
  ext i j; have hs : 0 < K i j * (u i * v j) := stepCorrection_pos hK hu hv i j
  simp only [bprsInterpUpdate_apply, hadamard_apply, hadamardRpow_apply, stepCorrection_apply,
    mul_assoc]
  rw [Real.rpow_sub hs, Real.rpow_one, div_mul_cancel₀ _ hs.ne']
end StepCorrection

section BPRS
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)

/-- Multiplicative step-correction factorization `X^{k+1} = X^k ⊙ (K ⊙ u^k (v^k)ᵀ)` of BDRS. -/
theorem bdrsX_succ_eq_hadamard_stepCorrection (k : ℕ) : bdrsX C r c η (k + 1) =
    bdrsX C r c η k ⊙ stepCorrection (gibbsKernel C η) (bdrsU C r c η k) (bdrsV C r c η k) := by
  ext i j; simp [bdrsX_succ_apply]; ring

/-- Half-step Bregman Peaceman--Rachford splitting (BPRS) state `(X^k, v^{k-1})` at step `k`. -/
def bprsHalfState : ℕ → Matrix ι κ ℝ × (κ → ℝ)
  | 0 => (of fun _ _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := bprsHalfState k
    let K := gibbsKernel C η
    let uk : ι → ℝ := fun i ↦ r i / ∑ j, (st.1 i j * K i j) * st.2 j
    let XMid : Matrix ι κ ℝ := of fun i j ↦ uk i * (st.1 i j * K i j) * st.2 j
    let vk : κ → ℝ := fun j ↦ c j / ∑ i, (XMid i j * K i j) * uk i
    (of fun i j ↦ uk i * (XMid i j * K i j) * vk j, vk)
@[simp, grind =] theorem bprsHalfState_zero :
    bprsHalfState C r c η 0 = (of fun _ _ ↦ 1, fun _ ↦ 1) := by rfl
/-- Primal matrix `X^k` of the half-step BPRS iteration. -/
def bprsHalfX (k : ℕ) : Matrix ι κ ℝ := (bprsHalfState C r c η k).1
theorem bprsHalfX_def (k : ℕ) : bprsHalfX C r c η k = (bprsHalfState C r c η k).1 := by rfl
@[simp, grind =] theorem bprsHalfX_zero : bprsHalfX C r c η 0 = of fun _ _ ↦ 1 := by rfl
/-- Previous column scaling vector `v^{k-1}` stored in half-step BPRS state `k`. -/
def bprsHalfVPrev (k : ℕ) : κ → ℝ := (bprsHalfState C r c η k).2
theorem bprsHalfVPrev_def (k : ℕ) :
    bprsHalfVPrev C r c η k = (bprsHalfState C r c η k).2 := by rfl
@[simp, grind =] theorem bprsHalfVPrev_zero : bprsHalfVPrev C r c η 0 = fun _ ↦ 1 := by rfl
/-- Row scaling update `u^k = r / ((X^k ⊙ K) v^{k-1})` of half-step BPRS. -/
def bprsHalfU (k : ℕ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, (bprsHalfX C r c η k i j * gibbsKernel C η i j) * bprsHalfVPrev C r c η k j
theorem bprsHalfU_def (k : ℕ) : bprsHalfU C r c η k = fun i ↦
    r i / ∑ j, (bprsHalfX C r c η k i j * gibbsKernel C η i j) *
      bprsHalfVPrev C r c η k j := by rfl
@[simp, grind =] theorem bprsHalfU_apply (k : ℕ) (i : ι) : bprsHalfU C r c η k i =
    r i / ∑ j, (bprsHalfX C r c η k i j * gibbsKernel C η i j) *
      bprsHalfVPrev C r c η k j := by rfl
/-- Intermediate half-step primal matrix `X^{k+1/2}` of half-step BPRS. -/
def bprsHalfXMid (k : ℕ) : Matrix ι κ ℝ := of fun i j ↦
  bprsHalfU C r c η k i * (bprsHalfX C r c η k i j * gibbsKernel C η i j) *
    bprsHalfVPrev C r c η k j
theorem bprsHalfXMid_def (k : ℕ) : bprsHalfXMid C r c η k = of fun i j ↦ bprsHalfU C r c η k i *
    (bprsHalfX C r c η k i j * gibbsKernel C η i j) * bprsHalfVPrev C r c η k j := by rfl
@[simp, grind =] theorem bprsHalfXMid_apply (k : ℕ) (i : ι) (j : κ) : bprsHalfXMid C r c η k i j =
    bprsHalfU C r c η k i * (bprsHalfX C r c η k i j * gibbsKernel C η i j) *
      bprsHalfVPrev C r c η k j := by rfl
/-- Column scaling update `v^k = c / ((X^{k+1/2} ⊙ K)ᵀ u^k)` of half-step BPRS. -/
def bprsHalfV (k : ℕ) : κ → ℝ :=
  fun j ↦ c j / ∑ i, (bprsHalfXMid C r c η k i j * gibbsKernel C η i j) * bprsHalfU C r c η k i
theorem bprsHalfV_def (k : ℕ) : bprsHalfV C r c η k = fun j ↦
    c j / ∑ i, (bprsHalfXMid C r c η k i j * gibbsKernel C η i j) *
      bprsHalfU C r c η k i := by rfl
@[simp, grind =] theorem bprsHalfV_apply (k : ℕ) (j : κ) : bprsHalfV C r c η k j =
    c j / ∑ i, (bprsHalfXMid C r c η k i j * gibbsKernel C η i j) *
      bprsHalfU C r c η k i := by rfl
theorem bprsHalfX_succ (k : ℕ) : bprsHalfX C r c η (k + 1) = of fun i j ↦
    bprsHalfU C r c η k i * (bprsHalfXMid C r c η k i j * gibbsKernel C η i j) *
      bprsHalfV C r c η k j := by rfl
@[simp, grind =] theorem bprsHalfVPrev_succ (k : ℕ) :
    bprsHalfVPrev C r c η (k + 1) = bprsHalfV C r c η k := by rfl
/-- Diagonal-matrix form of the half-step BPRS intermediate and full primal updates. -/
theorem bprsHalfX_succ_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (k : ℕ) :
    bprsHalfXMid C r c η k = diagonal (bprsHalfU C r c η k) *
      (bprsHalfX C r c η k ⊙ gibbsKernel C η) * diagonal (bprsHalfVPrev C r c η k) ∧
    bprsHalfX C r c η (k + 1) = diagonal (bprsHalfU C r c η k) *
      (bprsHalfXMid C r c η k ⊙ gibbsKernel C η) * diagonal (bprsHalfV C r c η k) := by
  constructor <;> (ext i j; simp [bprsHalfX_succ, diagonal_mul, mul_diagonal])

/-- Single-step BPRS state `(X^k, v^{k-1})` eliminating `X^{k+1/2}`. -/
def bprsSingleState : ℕ → Matrix ι κ ℝ × (κ → ℝ)
  | 0 => (of fun _ _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := bprsSingleState k
    let K := gibbsKernel C η
    let uk : ι → ℝ := fun i ↦ r i / ∑ j, (st.1 i j * K i j) * st.2 j
    let vk : κ → ℝ := fun j ↦ c j / (st.2 j * ∑ i, (st.1 i j * (K i j) ^ 2) * (uk i) ^ 2)
    (of fun i j ↦ (uk i) ^ 2 * (st.1 i j * (K i j) ^ 2) * (st.2 j * vk j), vk)
@[simp, grind =] theorem bprsSingleState_zero :
    bprsSingleState C r c η 0 = (of fun _ _ ↦ 1, fun _ ↦ 1) := by rfl
/-- Primal matrix `X^k` of the single-step BPRS iteration. -/
def bprsSingleX (k : ℕ) : Matrix ι κ ℝ := (bprsSingleState C r c η k).1
theorem bprsSingleX_def (k : ℕ) : bprsSingleX C r c η k = (bprsSingleState C r c η k).1 := by rfl
@[simp, grind =] theorem bprsSingleX_zero : bprsSingleX C r c η 0 = of fun _ _ ↦ 1 := by rfl
/-- Previous column scaling vector `v^{k-1}` stored in single-step BPRS state `k`. -/
def bprsSingleVPrev (k : ℕ) : κ → ℝ := (bprsSingleState C r c η k).2
theorem bprsSingleVPrev_def (k : ℕ) :
    bprsSingleVPrev C r c η k = (bprsSingleState C r c η k).2 := by rfl
@[simp, grind =] theorem bprsSingleVPrev_zero : bprsSingleVPrev C r c η 0 = fun _ ↦ 1 := by rfl
/-- Row scaling update `u^k = r / ((X^k ⊙ K) v^{k-1})` of single-step BPRS. -/
def bprsSingleU (k : ℕ) : ι → ℝ := fun i ↦
  r i / ∑ j, (bprsSingleX C r c η k i j * gibbsKernel C η i j) * bprsSingleVPrev C r c η k j
theorem bprsSingleU_def (k : ℕ) : bprsSingleU C r c η k = fun i ↦
    r i / ∑ j, (bprsSingleX C r c η k i j * gibbsKernel C η i j) *
      bprsSingleVPrev C r c η k j := by rfl
@[simp, grind =] theorem bprsSingleU_apply (k : ℕ) (i : ι) : bprsSingleU C r c η k i =
    r i / ∑ j, (bprsSingleX C r c η k i j * gibbsKernel C η i j) *
      bprsSingleVPrev C r c η k j := by rfl
/-- Column scaling update `v^k` of single-step BPRS. -/
def bprsSingleV (k : ℕ) : κ → ℝ := fun j ↦ c j / (bprsSingleVPrev C r c η k j *
  ∑ i, (bprsSingleX C r c η k i j * (gibbsKernel C η i j) ^ 2) * (bprsSingleU C r c η k i) ^ 2)
theorem bprsSingleV_def (k : ℕ) : bprsSingleV C r c η k = fun j ↦
    c j / (bprsSingleVPrev C r c η k j *
      ∑ i, (bprsSingleX C r c η k i j * (gibbsKernel C η i j) ^ 2) *
        (bprsSingleU C r c η k i) ^ 2) := by rfl
@[simp, grind =] theorem bprsSingleV_apply (k : ℕ) (j : κ) : bprsSingleV C r c η k j =
    c j / (bprsSingleVPrev C r c η k j *
      ∑ i, (bprsSingleX C r c η k i j * (gibbsKernel C η i j) ^ 2) *
        (bprsSingleU C r c η k i) ^ 2) := by rfl
theorem bprsSingleX_succ (k : ℕ) : bprsSingleX C r c η (k + 1) = of fun i j ↦
    (bprsSingleU C r c η k i) ^ 2 * (bprsSingleX C r c η k i j * (gibbsKernel C η i j) ^ 2) *
      (bprsSingleVPrev C r c η k j * bprsSingleV C r c η k j) := by rfl
@[simp, grind =] theorem bprsSingleVPrev_succ (k : ℕ) :
    bprsSingleVPrev C r c η (k + 1) = bprsSingleV C r c η k := by rfl
/-- Matrix-vector and diagonal-matrix form of the single-step BPRS equations. -/
theorem bprsSingle_eq_matrix_forms [DecidableEq ι] [DecidableEq κ] (k : ℕ) :
    bprsSingleU C r c η k =
      r / ((bprsSingleX C r c η k ⊙ gibbsKernel C η) *ᵥ bprsSingleVPrev C r c η k) ∧
    bprsSingleV C r c η k = c / (bprsSingleVPrev C r c η k *
      ((bprsSingleX C r c η k ⊙ hadamardPow (gibbsKernel C η) 2)ᵀ *ᵥ
        vecRpow (bprsSingleU C r c η k) 2)) ∧
    bprsSingleX C r c η (k + 1) = diagonal (vecRpow (bprsSingleU C r c η k) 2) *
      (bprsSingleX C r c η k ⊙ hadamardPow (gibbsKernel C η) 2) *
      diagonal (bprsSingleVPrev C r c η k * bprsSingleV C r c η k) :=
  ⟨by ext i; simp [mulVec_apply_eq_sum], by ext j; simp [mulVec_apply_eq_sum, Real.rpow_ofNat],
    by ext i j; simp [bprsSingleX_succ, diagonal_mul, mul_diagonal, Real.rpow_ofNat]⟩

/-- **Exact equivalence of half-step BPRS and single-step BPRS states.** -/
theorem bprsHalfState_eq_bprsSingleState (k : ℕ) :
    bprsHalfState C r c η k = bprsSingleState C r c η k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hX : bprsHalfX C r c η k = bprsSingleX C r c η k := congrArg Prod.fst ih
    have hvP : bprsHalfVPrev C r c η k = bprsSingleVPrev C r c η k := congrArg Prod.snd ih
    have hu : bprsHalfU C r c η k = bprsSingleU C r c η k := by ext i; simp [hX, hvP]
    have hv : bprsHalfV C r c η k = bprsSingleV C r c η k := by
      ext j; simp only [bprsHalfV_apply, bprsHalfXMid_apply, bprsSingleV_apply, hX, hvP, hu]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine Prod.ext ?_ hv; change bprsHalfX C r c η (k + 1) = bprsSingleX C r c η (k + 1)
    ext i j
    simp only [bprsHalfX_succ, bprsHalfXMid_apply, bprsSingleX_succ, of_apply, hX, hvP, hu, hv]
    ring

/-- **Componentwise equivalence of half-step BPRS and single-step BPRS iterates.** -/
theorem bprsHalf_eq_bprsSingle (k : ℕ) :
    bprsHalfX C r c η k = bprsSingleX C r c η k ∧
    bprsHalfVPrev C r c η k = bprsSingleVPrev C r c η k ∧
    bprsHalfU C r c η k = bprsSingleU C r c η k ∧
    bprsHalfV C r c η k = bprsSingleV C r c η k := by
  have hst := bprsHalfState_eq_bprsSingleState C r c η k
  have hX : bprsHalfX C r c η k = bprsSingleX C r c η k := congrArg Prod.fst hst
  have hvP : bprsHalfVPrev C r c η k = bprsSingleVPrev C r c η k := congrArg Prod.snd hst
  exact ⟨hX, hvP, by ext i; simp [hX, hvP],
    congrArg Prod.snd (bprsHalfState_eq_bprsSingleState C r c η (k + 1))⟩
end BPRS

/-! ### 2. Primal--dual Overrelaxed BDRS (O-BDRS) and unrolled primal factorization -/

section PrimalDualOBDRS
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam : ℝ)

/-- Primal--dual O-BDRS state `(X^k, v^{k-1})` with overrelaxation parameter `lam : ℝ`. -/
def obdrsState : ℕ → Matrix ι κ ℝ × (κ → ℝ)
  | 0 => (of fun _ _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := obdrsState k
    let K := gibbsKernel C η
    let uk : ι → ℝ := fun i ↦ r i / ∑ j, (st.1 i j * K i j) * st.2 j
    let vk : κ → ℝ := fun j ↦ c j / ∑ i, (st.1 i j * K i j) * uk i
    (st.1 ⊙ hadamardRpow (stepCorrection K uk vk) lam, vk)
@[simp, grind =] theorem obdrsState_zero :
    obdrsState C r c η lam 0 = (of fun _ _ ↦ 1, fun _ ↦ 1) := by rfl
/-- Primal matrix `X^k` at the start of O-BDRS iteration `k`. -/
def obdrsX (k : ℕ) : Matrix ι κ ℝ := (obdrsState C r c η lam k).1
theorem obdrsX_def (k : ℕ) : obdrsX C r c η lam k = (obdrsState C r c η lam k).1 := by rfl
@[simp, grind =] theorem obdrsX_zero : obdrsX C r c η lam 0 = of fun _ _ ↦ 1 := by rfl
/-- Previous column scaling vector `v^{k-1}` stored in O-BDRS state `k` (`v^{-1} = 1`). -/
def obdrsVPrev (k : ℕ) : κ → ℝ := (obdrsState C r c η lam k).2
theorem obdrsVPrev_def (k : ℕ) : obdrsVPrev C r c η lam k = (obdrsState C r c η lam k).2 := by rfl
@[simp, grind =] theorem obdrsVPrev_zero : obdrsVPrev C r c η lam 0 = fun _ ↦ 1 := by rfl
/-- Step-`k` row scaling vector `u^k = r / ((X^k ⊙ K) v^{k-1})` of primal--dual O-BDRS. -/
def obdrsU (k : ℕ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, (obdrsX C r c η lam k i j * gibbsKernel C η i j) * obdrsVPrev C r c η lam k j
theorem obdrsU_def (k : ℕ) : obdrsU C r c η lam k = fun i ↦
    r i / ∑ j, (obdrsX C r c η lam k i j * gibbsKernel C η i j) *
      obdrsVPrev C r c η lam k j := by rfl
@[simp, grind =] theorem obdrsU_apply (k : ℕ) (i : ι) : obdrsU C r c η lam k i =
    r i / ∑ j, (obdrsX C r c η lam k i j * gibbsKernel C η i j) *
      obdrsVPrev C r c η lam k j := by rfl
theorem obdrsU_eq_sinkhornUpdate (k : ℕ) : obdrsU C r c η lam k =
    (obdrsX C r c η lam k ⊙ gibbsKernel C η).sinkhornUpdate r (obdrsVPrev C r c η lam k) := by
  ext i; simp [sinkhornUpdate_apply, mulVec_apply_eq_sum]
/-- Step-`k` column scaling vector `v^k = c / ((X^k ⊙ K)ᵀ u^k)` of primal--dual O-BDRS. -/
def obdrsV (k : ℕ) : κ → ℝ :=
  fun j ↦ c j / ∑ i, (obdrsX C r c η lam k i j * gibbsKernel C η i j) * obdrsU C r c η lam k i
theorem obdrsV_def (k : ℕ) : obdrsV C r c η lam k = fun j ↦
    c j / ∑ i, (obdrsX C r c η lam k i j * gibbsKernel C η i j) * obdrsU C r c η lam k i := by rfl
@[simp, grind =] theorem obdrsV_apply (k : ℕ) (j : κ) : obdrsV C r c η lam k j =
    c j / ∑ i, (obdrsX C r c η lam k i j * gibbsKernel C η i j) * obdrsU C r c η lam k i := by rfl
theorem obdrsV_eq_sinkhornUpdate (k : ℕ) : obdrsV C r c η lam k =
    (obdrsX C r c η lam k ⊙ gibbsKernel C η)ᵀ.sinkhornUpdate c (obdrsU C r c η lam k) := by
  ext j; simp [sinkhornUpdate_apply, mulVec_apply_eq_sum]
theorem obdrsState_succ (k : ℕ) : obdrsState C r c η lam (k + 1) =
    (obdrsX C r c η lam k ⊙ hadamardRpow (stepCorrection (gibbsKernel C η) (obdrsU C r c η lam k)
      (obdrsV C r c η lam k)) lam, obdrsV C r c η lam k) := by rfl
theorem obdrsX_succ (k : ℕ) : obdrsX C r c η lam (k + 1) = obdrsX C r c η lam k ⊙
    hadamardRpow (stepCorrection (gibbsKernel C η) (obdrsU C r c η lam k)
      (obdrsV C r c η lam k)) lam := by rfl
theorem obdrsX_succ_apply (k : ℕ) (i : ι) (j : κ) : obdrsX C r c η lam (k + 1) i j =
    obdrsX C r c η lam k i j *
      (gibbsKernel C η i j * (obdrsU C r c η lam k i * obdrsV C r c η lam k j)) ^ lam := by
  simp [obdrsX_succ]
@[simp, grind =] theorem obdrsVPrev_succ (k : ℕ) :
    obdrsVPrev C r c η lam (k + 1) = obdrsV C r c η lam k := by rfl

/-- At `lam = 1`, the primal--dual O-BDRS state equals the standard BDRS state. -/
theorem obdrsState_one_eq_bdrsState (k : ℕ) : obdrsState C r c η 1 k = bdrsState C r c η k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hX : obdrsX C r c η 1 k = bdrsX C r c η k := by rw [obdrsX_def, bdrsX_def, ih]
    have hvP : obdrsVPrev C r c η 1 k = bdrsVPrev C r c η k := by
      rw [obdrsVPrev_def, bdrsVPrev_def, ih]
    have hu : obdrsU C r c η 1 k = bdrsU C r c η k := by
      rw [obdrsU_def, bdrsU_def]; simp only [hX, hvP]
    have hv : obdrsV C r c η 1 k = bdrsV C r c η k := by
      rw [obdrsV_def, bdrsV_def]; simp only [hX, hu]
    rw [obdrsState_succ, bdrsState_succ, hX, hu, hv, hadamardRpow_one,
      ← bdrsX_succ_eq_hadamard_stepCorrection, bdrsX_succ]

/-- At `lam = 1`, all primal and dual O-BDRS iterates reduce to standard BDRS. -/
theorem obdrs_one_eq_bdrs (k : ℕ) :
    obdrsX C r c η 1 k = bdrsX C r c η k ∧ obdrsVPrev C r c η 1 k = bdrsVPrev C r c η k ∧
    obdrsU C r c η 1 k = bdrsU C r c η k ∧ obdrsV C r c η 1 k = bdrsV C r c η k := by
  have hst := obdrsState_one_eq_bdrsState C r c η k
  have hX : obdrsX C r c η 1 k = bdrsX C r c η k := by rw [obdrsX_def, bdrsX_def, hst]
  have hvP : obdrsVPrev C r c η 1 k = bdrsVPrev C r c η k := by
    rw [obdrsVPrev_def, bdrsVPrev_def, hst]
  exact ⟨hX, hvP, by rw [obdrsU_def, bdrsU_def]; simp only [hX, hvP], by
    rw [← obdrsVPrev_succ, ← bdrsVPrev_succ, obdrsVPrev_def, bdrsVPrev_def,
      obdrsState_one_eq_bdrsState]⟩

/-- Cumulative `lam`-exponentiated row scaling `α^k = ∏_{t=0}^k (u^t)^{\odot lam}`. -/
def obdrsAlpha (k : ℕ) (i : ι) : ℝ := ∏ t ∈ Finset.range (k + 1), (obdrsU C r c η lam t i) ^ lam
theorem obdrsAlpha_def (k : ℕ) (i : ι) :
    obdrsAlpha C r c η lam k i = ∏ t ∈ Finset.range (k + 1), (obdrsU C r c η lam t i) ^ lam := by
  rfl
/-- Shifted cumulative `lam`-exponentiated row scaling `α^{k-1}`, with `α^{-1} = 1`. -/
def obdrsAlphaPrev (k : ℕ) (i : ι) : ℝ := ∏ t ∈ Finset.range k, (obdrsU C r c η lam t i) ^ lam
theorem obdrsAlphaPrev_def (k : ℕ) (i : ι) : obdrsAlphaPrev C r c η lam k i =
    ∏ t ∈ Finset.range k, (obdrsU C r c η lam t i) ^ lam := by rfl
@[simp, grind =] theorem obdrsAlphaPrev_zero : obdrsAlphaPrev C r c η lam 0 = fun _ ↦ 1 := by
  ext i; simp [obdrsAlphaPrev_def]
@[simp, grind =] theorem obdrsAlphaPrev_succ (k : ℕ) :
    obdrsAlphaPrev C r c η lam (k + 1) = obdrsAlpha C r c η lam k := by rfl
theorem obdrsAlpha_eq_obdrsAlphaPrev_mul (k : ℕ) (i : ι) : obdrsAlpha C r c η lam k i =
    obdrsAlphaPrev C r c η lam k i * (obdrsU C r c η lam k i) ^ lam := Finset.prod_range_succ _ k

/-- Cumulative `lam`-exponentiated column scaling `β^k = ∏_{t=0}^k (v^t)^{\odot lam}`. -/
def obdrsBeta (k : ℕ) (j : κ) : ℝ := ∏ t ∈ Finset.range (k + 1), (obdrsV C r c η lam t j) ^ lam
theorem obdrsBeta_def (k : ℕ) (j : κ) : obdrsBeta C r c η lam k j =
    ∏ t ∈ Finset.range (k + 1), (obdrsV C r c η lam t j) ^ lam := by rfl
/-- Shifted cumulative `lam`-exponentiated column scaling `β^{k-1}`, with `β^{-1} = 1`. -/
def obdrsBetaPrev (k : ℕ) (j : κ) : ℝ := ∏ t ∈ Finset.range k, (obdrsV C r c η lam t j) ^ lam
theorem obdrsBetaPrev_def (k : ℕ) (j : κ) : obdrsBetaPrev C r c η lam k j =
    ∏ t ∈ Finset.range k, (obdrsV C r c η lam t j) ^ lam := by rfl
@[simp, grind =] theorem obdrsBetaPrev_zero : obdrsBetaPrev C r c η lam 0 = fun _ ↦ 1 := by
  ext j; simp [obdrsBetaPrev_def]
@[simp, grind =] theorem obdrsBetaPrev_succ (k : ℕ) :
    obdrsBetaPrev C r c η lam (k + 1) = obdrsBeta C r c η lam k := by rfl
theorem obdrsBeta_eq_obdrsBetaPrev_mul (k : ℕ) (j : κ) : obdrsBeta C r c η lam k j =
    obdrsBetaPrev C r c η lam k j * (obdrsV C r c η lam k j) ^ lam := Finset.prod_range_succ _ k
/-- Twice-shifted cumulative `lam`-exponentiated column scaling `β^{k-2}`, with `β^{-2} = 1`. -/
def obdrsBetaPrev2 (k : ℕ) (j : κ) : ℝ :=
  ∏ t ∈ Finset.range (k - 1), (obdrsV C r c η lam t j) ^ lam
theorem obdrsBetaPrev2_def (k : ℕ) (j : κ) : obdrsBetaPrev2 C r c η lam k j =
    ∏ t ∈ Finset.range (k - 1), (obdrsV C r c η lam t j) ^ lam := by rfl
@[simp, grind =] theorem obdrsBetaPrev2_zero : obdrsBetaPrev2 C r c η lam 0 = fun _ ↦ 1 := by
  ext j; simp [obdrsBetaPrev2_def]
@[simp, grind =] theorem obdrsBetaPrev2_succ (k : ℕ) :
    obdrsBetaPrev2 C r c η lam (k + 1) = obdrsBetaPrev C r c η lam k := by rfl
theorem obdrsBetaPrev_eq_obdrsBetaPrev2_mul (k : ℕ) (j : κ) : obdrsBetaPrev C r c η lam k j =
    obdrsBetaPrev2 C r c η lam k j * (obdrsVPrev C r c η lam k j) ^ lam := by
  cases k with
  | zero => simp
  | succ k =>
    rw [obdrsBetaPrev_succ, obdrsBetaPrev2_succ, obdrsVPrev_succ, obdrsBeta_eq_obdrsBetaPrev_mul]
end PrimalDualOBDRS

section OBDRSPositivityAndFactorization
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
variable (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}

private theorem obdrsState_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) :
    (∀ i j, 0 < obdrsX C r c η lam k i j) ∧ (∀ j, 0 < obdrsVPrev C r c η lam k j) := by
  induction k with
  | zero => exact ⟨fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
  | succ k ih =>
    rcases ih with ⟨hX, hvP⟩
    have hu : ∀ i, 0 < obdrsU C r c η lam k i := fun i ↦ div_pos (hr i) (Finset.sum_pos
      (fun j _ ↦ mul_pos (mul_pos (hX i j) (gibbsKernel_pos C η i j)) (hvP j))
      Finset.univ_nonempty)
    have hv : ∀ j, 0 < obdrsV C r c η lam k j := fun j ↦ div_pos (hc j) (Finset.sum_pos
      (fun i _ ↦ mul_pos (mul_pos (hX i j) (gibbsKernel_pos C η i j)) (hu i))
      Finset.univ_nonempty)
    refine ⟨fun i j ↦ ?_, fun j ↦ by rw [obdrsVPrev_succ]; exact hv j⟩
    rw [obdrsX_succ_apply]
    exact mul_pos (hX i j)
      (Real.rpow_pos_of_pos (mul_pos (gibbsKernel_pos C η i j) (mul_pos (hu i) (hv j))) lam)

theorem obdrsX_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (i : ι) (j : κ) :
    0 < obdrsX C r c η lam k i j := (obdrsState_pos C hr hc η lam k).1 i j
theorem obdrsVPrev_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < obdrsVPrev C r c η lam k j := (obdrsState_pos C hr hc η lam k).2 j
theorem obdrsU_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (i : ι) :
    0 < obdrsU C r c η lam k i := div_pos (hr i) (Finset.sum_pos (fun j _ ↦
  mul_pos (mul_pos (obdrsX_pos C hr hc η lam k i j) (gibbsKernel_pos C η i j))
    (obdrsVPrev_pos C hr hc η lam k j)) Finset.univ_nonempty)
theorem obdrsV_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < obdrsV C r c η lam k j := div_pos (hc j) (Finset.sum_pos (fun i _ ↦
  mul_pos (mul_pos (obdrsX_pos C hr hc η lam k i j) (gibbsKernel_pos C η i j))
    (obdrsU_pos C hr hc η lam k i)) Finset.univ_nonempty)
theorem obdrsAlpha_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (i : ι) :
    0 < obdrsAlpha C r c η lam k i :=
  Finset.prod_pos fun t _ ↦ Real.rpow_pos_of_pos (obdrsU_pos C hr hc η lam t i) lam
theorem obdrsAlphaPrev_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (i : ι) :
    0 < obdrsAlphaPrev C r c η lam k i :=
  Finset.prod_pos fun t _ ↦ Real.rpow_pos_of_pos (obdrsU_pos C hr hc η lam t i) lam
theorem obdrsBeta_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < obdrsBeta C r c η lam k j :=
  Finset.prod_pos fun t _ ↦ Real.rpow_pos_of_pos (obdrsV_pos C hr hc η lam t j) lam
theorem obdrsBetaPrev_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < obdrsBetaPrev C r c η lam k j :=
  Finset.prod_pos fun t _ ↦ Real.rpow_pos_of_pos (obdrsV_pos C hr hc η lam t j) lam
theorem obdrsBetaPrev2_pos (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) (j : κ) :
    0 < obdrsBetaPrev2 C r c η lam k j :=
  Finset.prod_pos fun t _ ↦ Real.rpow_pos_of_pos (obdrsV_pos C hr hc η lam t j) lam

/-- **Unrolled O-BDRS primal factorization (index-shifted entrywise form).** -/
theorem obdrsX_eq_diag_hadamardRpow_diag (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ)
    (k : ℕ) (i : ι) (j : κ) : obdrsX C r c η lam k i j =
      obdrsAlphaPrev C r c η lam k i * hadamardRpow (gibbsKernel C η) (lam * (k : ℝ)) i j *
        obdrsBetaPrev C r c η lam k j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hK := gibbsKernel_pos C η i j
    have hu := obdrsU_pos C hr hc η lam k i
    have hv := obdrsV_pos C hr hc η lam k j
    rw [obdrsX_succ_apply, ih, Real.mul_rpow hK.le (mul_nonneg hu.le hv.le),
      Real.mul_rpow hu.le hv.le, obdrsAlphaPrev_succ, obdrsBetaPrev_succ,
      obdrsAlpha_eq_obdrsAlphaPrev_mul, obdrsBeta_eq_obdrsBetaPrev_mul]
    simp only [hadamardRpow_apply, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hK]
    ring

theorem obdrsX_succ_eq_diag_hadamardRpow_diag (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ)
    (k : ℕ) (i : ι) (j : κ) : obdrsX C r c η lam (k + 1) i j =
      obdrsAlpha C r c η lam k i * hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) i j *
        obdrsBeta C r c η lam k j := by
  simpa [obdrsAlphaPrev_succ, obdrsBetaPrev_succ, Nat.cast_add, Nat.cast_one] using
    obdrsX_eq_diag_hadamardRpow_diag C hr hc η lam (k + 1) i j

/-- **Unrolled O-BDRS primal factorization (diagonal-matrix form at `k + 1`).** -/
theorem obdrsX_succ_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) (η lam : ℝ) (k : ℕ) : obdrsX C r c η lam (k + 1) =
      diagonal (obdrsAlpha C r c η lam k) * hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) *
        diagonal (obdrsBeta C r c η lam k) := by
  ext i j; simp [obdrsX_succ_eq_diag_hadamardRpow_diag C hr hc, diagonal_mul, mul_diagonal]

/-- **Core matrix identity for O-BDRS projections.** -/
theorem obdrsX_hadamard_gibbsKernel_apply (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ)
    (k : ℕ) (i : ι) (j : κ) : (obdrsX C r c η lam k ⊙ gibbsKernel C η) i j =
      obdrsAlphaPrev C r c η lam k i * hadamardRpow (gibbsKernel C η) (lam * (k : ℝ) + 1) i j *
        obdrsBetaPrev C r c η lam k j := by
  have hK := gibbsKernel_pos C η i j
  rw [hadamard_apply, obdrsX_eq_diag_hadamardRpow_diag C hr hc, hadamardRpow_apply,
    hadamardRpow_apply, Real.rpow_add hK, Real.rpow_one]
  ring
end OBDRSPositivityAndFactorization

/-! ### 3. Standalone linear-memory Dual O-BDRS as overrelaxed annealed Sinkhorn -/

section DualOBDRSOperators
/-- Accelerated step-`k` kernel `K_k^{\mathrm{O}} := K^{\odot (lam * k + 1)}` of Dual O-BDRS. -/
def obdrsKernel {ι κ : Type*} (C : Matrix ι κ ℝ) (η lam : ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  hadamardRpow (gibbsKernel C η) (lam * (k : ℝ) + 1)
theorem obdrsKernel_def {ι κ : Type*} (C : Matrix ι κ ℝ) (η lam : ℝ) (k : ℕ) :
    obdrsKernel C η lam k = hadamardRpow (gibbsKernel C η) (lam * (k : ℝ) + 1) := by rfl
@[simp, grind =] theorem obdrsKernel_apply {ι κ : Type*} (C : Matrix ι κ ℝ) (η lam : ℝ) (k : ℕ)
    (i : ι) (j : κ) :
    obdrsKernel C η lam k i j = (gibbsKernel C η i j) ^ (lam * (k : ℝ) + 1) := by
  rw [obdrsKernel_def, hadamardRpow_apply]
theorem obdrsKernel_pos {ι κ : Type*} (C : Matrix ι κ ℝ) (η lam : ℝ) (k : ℕ) (i : ι) (j : κ) :
    0 < obdrsKernel C η lam k i j := by
  rw [obdrsKernel_apply]; exact Real.rpow_pos_of_pos (gibbsKernel_pos C η i j) _
theorem obdrsKernel_one {ι κ : Type*} (C : Matrix ι κ ℝ) (η : ℝ) (k : ℕ) :
    obdrsKernel C η 1 k = hadamardPow (gibbsKernel C η) (k + 1) := by
  rw [obdrsKernel_def, one_mul, ← Nat.cast_one, ← Nat.cast_add, hadamardRpow_natCast]

/-- Momentum extrapolation `β^{k-1} ⊙ (β^{k-1} / β^{k-2})^{\odot 1/lam}` of Dual O-BDRS. -/
def obdrsExtrap {κ : Type*} (lam : ℝ) (betaPrev betaPrev2 : κ → ℝ) : κ → ℝ :=
  fun j ↦ betaPrev j * (betaPrev j / betaPrev2 j) ^ (1 / lam)
theorem obdrsExtrap_def {κ : Type*} (lam : ℝ) (betaPrev betaPrev2 : κ → ℝ) :
    obdrsExtrap lam betaPrev betaPrev2 =
      fun j ↦ betaPrev j * (betaPrev j / betaPrev2 j) ^ (1 / lam) := by rfl
@[simp, grind =] theorem obdrsExtrap_apply {κ : Type*} (lam : ℝ) (betaPrev betaPrev2 : κ → ℝ)
    (j : κ) : obdrsExtrap lam betaPrev betaPrev2 j =
      betaPrev j * (betaPrev j / betaPrev2 j) ^ (1 / lam) := by rfl
theorem obdrsExtrap_pos {κ : Type*} (lam : ℝ) {betaPrev betaPrev2 : κ → ℝ}
    (h1 : ∀ j, 0 < betaPrev j) (h2 : ∀ j, 0 < betaPrev2 j) (j : κ) :
    0 < obdrsExtrap lam betaPrev betaPrev2 j :=
  mul_pos (h1 j) (Real.rpow_pos_of_pos (div_pos (h1 j) (h2 j)) _)
theorem obdrsExtrap_one {κ : Type*} (betaPrev betaPrev2 : κ → ℝ) (j : κ) :
    obdrsExtrap 1 betaPrev betaPrev2 j = (betaPrev j) ^ 2 / betaPrev2 j := by
  simp [sq, mul_div_assoc]

/-- Entrywise geometric overrelaxation `(prev)^{\odot (1 - lam)} ⊙ (target)^{\odot lam}`. -/
def geomOverrelax {α : Type*} (lam : ℝ) (prev target : α → ℝ) : α → ℝ :=
  fun x ↦ (prev x) ^ (1 - lam) * (target x) ^ lam
theorem geomOverrelax_def {α : Type*} (lam : ℝ) (prev target : α → ℝ) :
    geomOverrelax lam prev target = fun x ↦ (prev x) ^ (1 - lam) * (target x) ^ lam := by rfl
@[simp, grind =] theorem geomOverrelax_apply {α : Type*} (lam : ℝ) (prev target : α → ℝ) (x : α) :
    geomOverrelax lam prev target x = (prev x) ^ (1 - lam) * (target x) ^ lam := by rfl
theorem geomOverrelax_pos {α : Type*} (lam : ℝ) {prev target : α → ℝ}
    (hp : ∀ x, 0 < prev x) (ht : ∀ x, 0 < target x) (x : α) :
    0 < geomOverrelax lam prev target x :=
  mul_pos (Real.rpow_pos_of_pos (hp x) _) (Real.rpow_pos_of_pos (ht x) _)
@[simp] theorem geomOverrelax_one {α : Type*} (prev target : α → ℝ) :
    geomOverrelax 1 prev target = target := by ext x; simp

/-- **Row-substitution identity for geometric overrelaxation.** -/
theorem mul_geomOverrelax_div_rpow_inv {α : Type*} {lam : ℝ} {prev hat : α → ℝ} {i : α}
    (hp : 0 < prev i) (hh : 0 < hat i) (hlam : lam ≠ 0) :
    prev i * (geomOverrelax lam prev hat i / prev i) ^ (1 / lam) = hat i := by
  have hratio : geomOverrelax lam prev hat i / prev i = (hat i / prev i) ^ lam := by
    rw [geomOverrelax_apply, Real.rpow_sub hp, Real.rpow_one, Real.div_rpow hh.le hp.le]
    have := hp.ne'; have := (Real.rpow_pos_of_pos hp lam).ne'; field_simp
  rw [hratio, ← Real.rpow_mul (div_nonneg hh.le hp.le), mul_one_div_cancel hlam, Real.rpow_one,
    mul_div_cancel₀ _ hp.ne']
end DualOBDRSOperators

section DualOBDRSState
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam : ℝ)

/-- Standalone linear-memory Dual O-BDRS state `(α^{k-1}, β^{k-1}, β^{k-2})`. -/
def dualObdrsState : ℕ → (ι → ℝ) × (κ → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := dualObdrsState k
    let KOk := obdrsKernel C η lam k
    let betaTilde := obdrsExtrap lam st.2.1 st.2.2
    let alphaHat : ι → ℝ := fun i ↦ r i / ∑ j, KOk i j * betaTilde j
    let betaHat : κ → ℝ := fun j ↦ c j / ∑ i, KOk i j * alphaHat i
    (geomOverrelax lam st.1 alphaHat, geomOverrelax lam st.2.1 betaHat, st.2.1)
@[simp, grind =] theorem dualObdrsState_zero :
    dualObdrsState C r c η lam 0 = (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) := by rfl
/-- Stored row vector `α^{k-1}` in Dual O-BDRS state `k`. -/
def dualObdrsAlphaPrev (k : ℕ) : ι → ℝ := (dualObdrsState C r c η lam k).1
theorem dualObdrsAlphaPrev_def (k : ℕ) :
    dualObdrsAlphaPrev C r c η lam k = (dualObdrsState C r c η lam k).1 := by rfl
@[simp, grind =] theorem dualObdrsAlphaPrev_zero :
    dualObdrsAlphaPrev C r c η lam 0 = fun _ ↦ 1 := by rfl
/-- Stored column vector `β^{k-1}` in Dual O-BDRS state `k`. -/
def dualObdrsBetaPrev (k : ℕ) : κ → ℝ := (dualObdrsState C r c η lam k).2.1
theorem dualObdrsBetaPrev_def (k : ℕ) :
    dualObdrsBetaPrev C r c η lam k = (dualObdrsState C r c η lam k).2.1 := by rfl
@[simp, grind =] theorem dualObdrsBetaPrev_zero :
    dualObdrsBetaPrev C r c η lam 0 = fun _ ↦ 1 := by rfl
/-- Stored twice-shifted column vector `β^{k-2}` in Dual O-BDRS state `k`. -/
def dualObdrsBetaPrev2 (k : ℕ) : κ → ℝ := (dualObdrsState C r c η lam k).2.2
theorem dualObdrsBetaPrev2_def (k : ℕ) :
    dualObdrsBetaPrev2 C r c η lam k = (dualObdrsState C r c η lam k).2.2 := by rfl
@[simp, grind =] theorem dualObdrsBetaPrev2_zero :
    dualObdrsBetaPrev2 C r c η lam 0 = fun _ ↦ 1 := by rfl
/-- Extrapolated column vector `\widetilde{\beta}^{k-1}` at Dual O-BDRS step `k`. -/
def dualObdrsBetaTilde (k : ℕ) : κ → ℝ :=
  obdrsExtrap lam (dualObdrsBetaPrev C r c η lam k) (dualObdrsBetaPrev2 C r c η lam k)
theorem dualObdrsBetaTilde_def (k : ℕ) : dualObdrsBetaTilde C r c η lam k =
    obdrsExtrap lam (dualObdrsBetaPrev C r c η lam k) (dualObdrsBetaPrev2 C r c η lam k) := by rfl
@[simp, grind =] theorem dualObdrsBetaTilde_apply (k : ℕ) (j : κ) :
    dualObdrsBetaTilde C r c η lam k j =
      obdrsExtrap lam (dualObdrsBetaPrev C r c η lam k) (dualObdrsBetaPrev2 C r c η lam k) j := by
  rfl
/-- Annealed Sinkhorn row sweep `r / (K_k^{\mathrm{O}} \widetilde{\beta}^{k-1})` of Dual O-BDRS. -/
def dualObdrsAlphaHat (k : ℕ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, obdrsKernel C η lam k i j * dualObdrsBetaTilde C r c η lam k j
theorem dualObdrsAlphaHat_def (k : ℕ) : dualObdrsAlphaHat C r c η lam k =
    fun i ↦ r i / ∑ j, obdrsKernel C η lam k i j * dualObdrsBetaTilde C r c η lam k j := by rfl
@[simp, grind =] theorem dualObdrsAlphaHat_apply (k : ℕ) (i : ι) :
    dualObdrsAlphaHat C r c η lam k i =
      r i / ∑ j, obdrsKernel C η lam k i j * dualObdrsBetaTilde C r c η lam k j := by rfl
theorem dualObdrsAlphaHat_eq_sinkhornUpdate (k : ℕ) : dualObdrsAlphaHat C r c η lam k =
    (obdrsKernel C η lam k).sinkhornUpdate r (dualObdrsBetaTilde C r c η lam k) := by
  ext i; simp [sinkhornUpdate_apply, mulVec_apply_eq_sum]
/-- Annealed Sinkhorn column sweep `c / ((K_k^{\mathrm{O}})ᵀ \widehat{\alpha}^k)` of Dual O-BDRS.
-/
def dualObdrsBetaHat (k : ℕ) : κ → ℝ :=
  fun j ↦ c j / ∑ i, obdrsKernel C η lam k i j * dualObdrsAlphaHat C r c η lam k i
theorem dualObdrsBetaHat_def (k : ℕ) : dualObdrsBetaHat C r c η lam k =
    fun j ↦ c j / ∑ i, obdrsKernel C η lam k i j * dualObdrsAlphaHat C r c η lam k i := by rfl
@[simp, grind =] theorem dualObdrsBetaHat_apply (k : ℕ) (j : κ) :
    dualObdrsBetaHat C r c η lam k j =
      c j / ∑ i, obdrsKernel C η lam k i j * dualObdrsAlphaHat C r c η lam k i := by rfl
theorem dualObdrsBetaHat_eq_sinkhornUpdate (k : ℕ) : dualObdrsBetaHat C r c η lam k =
    (obdrsKernel C η lam k)ᵀ.sinkhornUpdate c (dualObdrsAlphaHat C r c η lam k) := by
  ext j; simp [sinkhornUpdate_apply, mulVec_apply_eq_sum]
/-- Geometrically overrelaxed row iterate `α^k` of Dual O-BDRS. -/
def dualObdrsAlpha (k : ℕ) : ι → ℝ :=
  geomOverrelax lam (dualObdrsAlphaPrev C r c η lam k) (dualObdrsAlphaHat C r c η lam k)
theorem dualObdrsAlpha_def (k : ℕ) : dualObdrsAlpha C r c η lam k =
    geomOverrelax lam (dualObdrsAlphaPrev C r c η lam k)
      (dualObdrsAlphaHat C r c η lam k) := by rfl
@[simp, grind =] theorem dualObdrsAlpha_apply (k : ℕ) (i : ι) : dualObdrsAlpha C r c η lam k i =
    geomOverrelax lam (dualObdrsAlphaPrev C r c η lam k) (dualObdrsAlphaHat C r c η lam k) i := by
  rfl
/-- Geometrically overrelaxed column iterate `β^k` of Dual O-BDRS. -/
def dualObdrsBeta (k : ℕ) : κ → ℝ :=
  geomOverrelax lam (dualObdrsBetaPrev C r c η lam k) (dualObdrsBetaHat C r c η lam k)
theorem dualObdrsBeta_def (k : ℕ) : dualObdrsBeta C r c η lam k =
    geomOverrelax lam (dualObdrsBetaPrev C r c η lam k) (dualObdrsBetaHat C r c η lam k) := by rfl
@[simp, grind =] theorem dualObdrsBeta_apply (k : ℕ) (j : κ) : dualObdrsBeta C r c η lam k j =
    geomOverrelax lam (dualObdrsBetaPrev C r c η lam k)
      (dualObdrsBetaHat C r c η lam k) j := by rfl
@[simp, grind =] theorem dualObdrsAlphaPrev_succ (k : ℕ) :
    dualObdrsAlphaPrev C r c η lam (k + 1) = dualObdrsAlpha C r c η lam k := by rfl
@[simp, grind =] theorem dualObdrsBetaPrev_succ (k : ℕ) :
    dualObdrsBetaPrev C r c η lam (k + 1) = dualObdrsBeta C r c η lam k := by rfl
@[simp, grind =] theorem dualObdrsBetaPrev2_succ (k : ℕ) :
    dualObdrsBetaPrev2 C r c η lam (k + 1) = dualObdrsBetaPrev C r c η lam k := by rfl
/-- Reconstructed step-`(k + 1)` transport matrix of Dual O-BDRS. -/
def dualObdrsPlan (k : ℕ) : Matrix ι κ ℝ := of fun i j ↦
  dualObdrsAlpha C r c η lam k i * hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) i j *
    dualObdrsBeta C r c η lam k j
theorem dualObdrsPlan_def (k : ℕ) : dualObdrsPlan C r c η lam k = of fun i j ↦
    dualObdrsAlpha C r c η lam k i * hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) i j *
      dualObdrsBeta C r c η lam k j := by rfl
@[simp, grind =] theorem dualObdrsPlan_apply (k : ℕ) (i : ι) (j : κ) :
    dualObdrsPlan C r c η lam k i j =
      dualObdrsAlpha C r c η lam k i * hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) i j *
        dualObdrsBeta C r c η lam k j := by rfl
/-- Diagonal-matrix form of `dualObdrsPlan`. -/
theorem dualObdrsPlan_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (k : ℕ) :
    dualObdrsPlan C r c η lam k = diagonal (dualObdrsAlpha C r c η lam k) *
      hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) *
      diagonal (dualObdrsBeta C r c η lam k) := by ext i j; simp [diagonal_mul, mul_diagonal]
end DualOBDRSState

section DualOBDRSEquivalence
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
variable (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {lam : ℝ}

private theorem mul_div_mul_rpow_eq {a num den : ℝ} (ha : 0 < a) (hnum : 0 < num) (hden : 0 < den)
    (p : ℝ) : a * (num / (a * den)) ^ p = a ^ (1 - p) * (num / den) ^ p := by
  rw [mul_comm a den, ← div_div, Real.div_rpow (div_pos hnum hden).le ha.le, Real.rpow_sub ha,
    Real.rpow_one]
  ring

/-- Step-multiplier isolation `v^{k-1} = (β^{k-1} / β^{k-2})^{\odot 1/lam}` for O-BDRS. -/
theorem obdrsVPrev_eq_rpow_div (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hlam : lam ≠ 0) (η : ℝ)
    (k : ℕ) (j : κ) : obdrsVPrev C r c η lam k j =
      (obdrsBetaPrev C r c η lam k j / obdrsBetaPrev2 C r c η lam k j) ^ (1 / lam) := by
  rw [obdrsBetaPrev_eq_obdrsBetaPrev2_mul,
    mul_div_cancel_left₀ _ (obdrsBetaPrev2_pos C hr hc η lam k j).ne',
    ← Real.rpow_mul (obdrsVPrev_pos C hr hc η lam k j).le, mul_one_div_cancel hlam, Real.rpow_one]

/-- Cumulative row update identity expressing `obdrsAlpha` via `obdrsExtrap` and `geomOverrelax`.
-/
theorem obdrsAlpha_eq_geomOverrelax (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hlam : lam ≠ 0)
    (η : ℝ) (k : ℕ) : obdrsAlpha C r c η lam k =
      geomOverrelax lam (obdrsAlphaPrev C r c η lam k)
        ((obdrsKernel C η lam k).sinkhornUpdate r
          (obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k))) := by
  ext i
  let bT := obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k)
  have hbT := obdrsExtrap_pos lam (obdrsBetaPrev_pos C hr hc η lam k)
    (obdrsBetaPrev2_pos C hr hc η lam k)
  have hden : 0 < ∑ j, obdrsKernel C η lam k i j * bT j := Finset.sum_pos
    (fun j _ ↦ mul_pos (obdrsKernel_pos C η lam k i j) (hbT j)) Finset.univ_nonempty
  have hsum : ∑ j, (obdrsX C r c η lam k i j * gibbsKernel C η i j) * obdrsVPrev C r c η lam k j =
      obdrsAlphaPrev C r c η lam k i * ∑ j, obdrsKernel C η lam k i j * bT j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcore := obdrsX_hadamard_gibbsKernel_apply C hr hc η lam k i j
    rw [hadamard_apply] at hcore; rw [hcore, obdrsVPrev_eq_rpow_div C hr hc hlam η k j]
    simp only [obdrsKernel_apply, hadamardRpow_apply, bT, obdrsExtrap_apply]; ring
  rw [obdrsAlpha_eq_obdrsAlphaPrev_mul, obdrsU_apply, hsum,
    mul_div_mul_rpow_eq (obdrsAlphaPrev_pos C hr hc η lam k i) (hr i) hden, geomOverrelax_apply,
    sinkhornUpdate_apply, mulVec_apply_eq_sum]

/-- Unreduced cumulative column update identity before applying row substitution. -/
theorem obdrsBeta_eq_unreduced (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hlam : lam ≠ 0) (η : ℝ)
    (k : ℕ) : obdrsBeta C r c η lam k =
      geomOverrelax lam (obdrsBetaPrev C r c η lam k)
        ((obdrsKernel C η lam k)ᵀ.sinkhornUpdate c (fun i ↦ obdrsAlphaPrev C r c η lam k i *
          (obdrsAlpha C r c η lam k i / obdrsAlphaPrev C r c η lam k i) ^ (1 / lam))) := by
  ext j
  let s : ι → ℝ := fun i ↦ obdrsAlphaPrev C r c η lam k i *
    (obdrsAlpha C r c η lam k i / obdrsAlphaPrev C r c η lam k i) ^ (1 / lam)
  have hu_eq : ∀ i, obdrsU C r c η lam k i =
      (obdrsAlpha C r c η lam k i / obdrsAlphaPrev C r c η lam k i) ^ (1 / lam) := fun i ↦ by
    rw [obdrsAlpha_eq_obdrsAlphaPrev_mul,
      mul_div_cancel_left₀ _ (obdrsAlphaPrev_pos C hr hc η lam k i).ne',
      ← Real.rpow_mul (obdrsU_pos C hr hc η lam k i).le, mul_one_div_cancel hlam, Real.rpow_one]
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by
    dsimp [s]; rw [← hu_eq i]
    exact mul_pos (obdrsAlphaPrev_pos C hr hc η lam k i) (obdrsU_pos C hr hc η lam k i)
  have hden : 0 < ∑ i, obdrsKernel C η lam k i j * s i := Finset.sum_pos
    (fun i _ ↦ mul_pos (obdrsKernel_pos C η lam k i j) (hs_pos i)) Finset.univ_nonempty
  have hsum : ∑ i, (obdrsX C r c η lam k i j * gibbsKernel C η i j) * obdrsU C r c η lam k i =
      obdrsBetaPrev C r c η lam k j * ∑ i, obdrsKernel C η lam k i j * s i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcore := obdrsX_hadamard_gibbsKernel_apply C hr hc η lam k i j
    rw [hadamard_apply] at hcore; rw [hcore, hu_eq i]
    simp only [obdrsKernel_apply, hadamardRpow_apply, s]; ring
  have htr : ((obdrsKernel C η lam k)ᵀ *ᵥ s) j = ∑ i, obdrsKernel C η lam k i j * s i := by
    simp [mulVec_apply_eq_sum]
  rw [obdrsBeta_eq_obdrsBetaPrev_mul, obdrsV_apply, hsum,
    mul_div_mul_rpow_eq (obdrsBetaPrev_pos C hr hc η lam k j) (hc j) hden, geomOverrelax_apply,
    sinkhornUpdate_apply]
  change _ = _ * (c j / ((obdrsKernel C η lam k)ᵀ *ᵥ s) j) ^ lam; rw [htr]

/-- Reduced cumulative column update identity expressing `obdrsBeta` via the Sinkhorn sweep. -/
theorem obdrsBeta_eq_geomOverrelax (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hlam : lam ≠ 0)
    (η : ℝ) (k : ℕ) : obdrsBeta C r c η lam k =
      geomOverrelax lam (obdrsBetaPrev C r c η lam k)
        ((obdrsKernel C η lam k)ᵀ.sinkhornUpdate c
          ((obdrsKernel C η lam k).sinkhornUpdate r
            (obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k)))) := by
  let bT := obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k)
  let aHat := (obdrsKernel C η lam k).sinkhornUpdate r bT
  have haHat_pos : ∀ i, 0 < aHat i := sinkhornUpdate_pos (obdrsKernel_pos C η lam k) hr
    (obdrsExtrap_pos lam (obdrsBetaPrev_pos C hr hc η lam k) (obdrsBetaPrev2_pos C hr hc η lam k))
  have hsub : (fun i ↦ obdrsAlphaPrev C r c η lam k i *
      (obdrsAlpha C r c η lam k i / obdrsAlphaPrev C r c η lam k i) ^ (1 / lam)) = aHat := by
    ext i; rw [obdrsAlpha_eq_geomOverrelax C hr hc hlam η k]
    exact mul_geomOverrelax_div_rpow_inv (obdrsAlphaPrev_pos C hr hc η lam k i) (haHat_pos i) hlam
  rw [obdrsBeta_eq_unreduced C hr hc hlam η k, hsub]

private theorem dualObdrsState_eq_obdrsCumul (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hlam : lam ≠ 0) (η : ℝ) (k : ℕ) : dualObdrsState C r c η lam k =
      (obdrsAlphaPrev C r c η lam k, obdrsBetaPrev C r c η lam k,
        obdrsBetaPrev2 C r c η lam k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have haP : dualObdrsAlphaPrev C r c η lam k = obdrsAlphaPrev C r c η lam k :=
      congrArg Prod.fst ih
    have hbP : dualObdrsBetaPrev C r c η lam k = obdrsBetaPrev C r c η lam k :=
      congrArg (Prod.fst ∘ Prod.snd) ih
    have hbP2 : dualObdrsBetaPrev2 C r c η lam k = obdrsBetaPrev2 C r c η lam k :=
      congrArg (Prod.snd ∘ Prod.snd) ih
    have haH : dualObdrsAlphaHat C r c η lam k = (obdrsKernel C η lam k).sinkhornUpdate r
        (obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k)) := by
      rw [dualObdrsAlphaHat_eq_sinkhornUpdate, dualObdrsBetaTilde_def, hbP, hbP2]
    have ha : dualObdrsAlpha C r c η lam k = obdrsAlpha C r c η lam k := by
      rw [dualObdrsAlpha_def, haP, haH, ← obdrsAlpha_eq_geomOverrelax C hr hc hlam η k]
    have hb : dualObdrsBeta C r c η lam k = obdrsBeta C r c η lam k := by
      rw [dualObdrsBeta_def, dualObdrsBetaHat_eq_sinkhornUpdate, hbP, haH,
        ← obdrsBeta_eq_geomOverrelax C hr hc hlam η k]
    exact Prod.ext ha (Prod.ext hb hbP)

/-- **Equivalence of linear-memory Dual O-BDRS and primal--dual O-BDRS as overrelaxed annealed
Sinkhorn.** -/
theorem dualObdrs_eq_obdrs [DecidableEq ι] [DecidableEq κ] (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) (hlam : lam ≠ 0) (η : ℝ) (k : ℕ) :
    let betaTilde := obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k)
    let alphaHat := r / (obdrsKernel C η lam k *ᵥ betaTilde)
    let betaHat := c / ((obdrsKernel C η lam k)ᵀ *ᵥ alphaHat)
    dualObdrsAlphaPrev C r c η lam k = obdrsAlphaPrev C r c η lam k ∧
    dualObdrsBetaPrev C r c η lam k = obdrsBetaPrev C r c η lam k ∧
    dualObdrsBetaPrev2 C r c η lam k = obdrsBetaPrev2 C r c η lam k ∧
    dualObdrsBetaTilde C r c η lam k = betaTilde ∧
    dualObdrsAlphaHat C r c η lam k = alphaHat ∧ dualObdrsBetaHat C r c η lam k = betaHat ∧
    dualObdrsAlpha C r c η lam k = obdrsAlpha C r c η lam k ∧
    dualObdrsBeta C r c η lam k = obdrsBeta C r c η lam k ∧
    dualObdrsPlan C r c η lam k = obdrsX C r c η lam (k + 1) ∧
    obdrsAlpha C r c η lam k = geomOverrelax lam (obdrsAlphaPrev C r c η lam k) alphaHat ∧
    obdrsBeta C r c η lam k = geomOverrelax lam (obdrsBetaPrev C r c η lam k) betaHat ∧
    obdrsX C r c η lam (k + 1) = diagonal (obdrsAlpha C r c η lam k) *
      hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) *
      diagonal (obdrsBeta C r c η lam k) := by
  intro betaTilde alphaHat betaHat
  have hst := dualObdrsState_eq_obdrsCumul C hr hc hlam η k
  have hst1 := dualObdrsState_eq_obdrsCumul C hr hc hlam η (k + 1)
  have haP : dualObdrsAlphaPrev C r c η lam k = obdrsAlphaPrev C r c η lam k :=
    congrArg Prod.fst hst
  have hbP : dualObdrsBetaPrev C r c η lam k = obdrsBetaPrev C r c η lam k :=
    congrArg (Prod.fst ∘ Prod.snd) hst
  have hbP2 : dualObdrsBetaPrev2 C r c η lam k = obdrsBetaPrev2 C r c η lam k :=
    congrArg (Prod.snd ∘ Prod.snd) hst
  have hbT : dualObdrsBetaTilde C r c η lam k = betaTilde := by
    rw [dualObdrsBetaTilde_def, hbP, hbP2]
  have haH : dualObdrsAlphaHat C r c η lam k = alphaHat := by
    rw [dualObdrsAlphaHat_eq_sinkhornUpdate, hbT, sinkhornUpdate_def]
  have hbH : dualObdrsBetaHat C r c η lam k = betaHat := by
    rw [dualObdrsBetaHat_eq_sinkhornUpdate, haH, sinkhornUpdate_def]
  have ha : dualObdrsAlpha C r c η lam k = obdrsAlpha C r c η lam k := congrArg Prod.fst hst1
  have hb : dualObdrsBeta C r c η lam k = obdrsBeta C r c η lam k :=
    congrArg (Prod.fst ∘ Prod.snd) hst1
  have hplan : dualObdrsPlan C r c η lam k = obdrsX C r c η lam (k + 1) := by
    ext i j; rw [dualObdrsPlan_apply, ha, hb, obdrsX_succ_eq_diag_hadamardRpow_diag C hr hc]
  refine ⟨haP, hbP, hbP2, hbT, haH, hbH, ha, hb, hplan, ?_, ?_,
    obdrsX_succ_eq_diagonal_mul C hr hc η lam k⟩
  · rw [← ha, dualObdrsAlpha_def, haP, haH]
  · rw [← hb, dualObdrsBeta_def, hbP, hbH]

/-- Specialization of `dualObdrs_eq_obdrs` to the overrelaxation interval `lam ∈ Set.Ico 1 2`. -/
theorem dualObdrs_eq_obdrs_of_mem_Ico [DecidableEq ι] [DecidableEq κ] (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) (hlam : lam ∈ Ico (1 : ℝ) 2) (η : ℝ) (k : ℕ) :
    let betaTilde := obdrsExtrap lam (obdrsBetaPrev C r c η lam k) (obdrsBetaPrev2 C r c η lam k)
    let alphaHat := r / (obdrsKernel C η lam k *ᵥ betaTilde)
    let betaHat := c / ((obdrsKernel C η lam k)ᵀ *ᵥ alphaHat)
    dualObdrsAlphaPrev C r c η lam k = obdrsAlphaPrev C r c η lam k ∧
    dualObdrsBetaPrev C r c η lam k = obdrsBetaPrev C r c η lam k ∧
    dualObdrsBetaPrev2 C r c η lam k = obdrsBetaPrev2 C r c η lam k ∧
    dualObdrsBetaTilde C r c η lam k = betaTilde ∧
    dualObdrsAlphaHat C r c η lam k = alphaHat ∧ dualObdrsBetaHat C r c η lam k = betaHat ∧
    dualObdrsAlpha C r c η lam k = obdrsAlpha C r c η lam k ∧
    dualObdrsBeta C r c η lam k = obdrsBeta C r c η lam k ∧
    dualObdrsPlan C r c η lam k = obdrsX C r c η lam (k + 1) ∧
    obdrsAlpha C r c η lam k = geomOverrelax lam (obdrsAlphaPrev C r c η lam k) alphaHat ∧
    obdrsBeta C r c η lam k = geomOverrelax lam (obdrsBetaPrev C r c η lam k) betaHat ∧
    obdrsX C r c η lam (k + 1) = diagonal (obdrsAlpha C r c η lam k) *
      hadamardRpow (gibbsKernel C η) (lam * ((k : ℝ) + 1)) *
      diagonal (obdrsBeta C r c η lam k) :=
  dualObdrs_eq_obdrs C hr hc (zero_lt_one.trans_le hlam.1).ne' η k
end DualOBDRSEquivalence

/-! ### 4. Matched-temperature schedule identities -/

section MatchedTemperature
/-- **Matched-temperature mismatch bound under common initial temperature.** -/
theorem matchedTemp_floor_mismatch {η lam : ℝ} (hη : 0 < η) (hlam : 1 ≤ lam) (k : ℕ) :
    let kO : ℕ := ⌊(k : ℝ) / lam⌋₊
    overrelaxedTemp η lam kO / invLinearTemp η k - 1 =
      ((k : ℝ) - lam * (kO : ℝ)) / (lam * (kO : ℝ) + 1) ∧
    0 ≤ (k : ℝ) - lam * (kO : ℝ) ∧ (k : ℝ) - lam * (kO : ℝ) < lam ∧
    (overrelaxedTemp η lam kO = invLinearTemp η k ↔ lam * (kO : ℝ) = (k : ℝ)) := by
  intro kO
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkO1 : (0 : ℝ) < lam * (kO : ℝ) + 1 := by positivity
  have hle : lam * (kO : ℝ) ≤ (k : ℝ) :=
    (le_div_iff₀' hlam0).1 (Nat.floor_le (by positivity))
  have hlt : (k : ℝ) - lam * (kO : ℝ) < lam := by
    have hmul : (k : ℝ) < lam * ((kO : ℝ) + 1) :=
      (div_lt_iff₀' hlam0).1 (Nat.lt_floor_add_one _)
    linarith
  have hrel : overrelaxedTemp η lam kO / invLinearTemp η k - 1 =
      ((k : ℝ) - lam * (kO : ℝ)) / (lam * (kO : ℝ) + 1) := by
    rw [overrelaxedTemp_def, invLinearTemp_def]
    have := hη.ne'; have := hk1.ne'; have := hkO1.ne'
    field_simp; ring
  refine ⟨hrel, sub_nonneg.2 hle, hlt, ?_⟩
  have hB : 0 < invLinearTemp η k := invLinearTemp_pos hη k
  rw [← div_eq_one_iff_eq hB.ne', ← sub_eq_zero, hrel, div_eq_zero_iff, or_iff_left hkO1.ne',
    sub_eq_zero, eq_comm]

/-- **Exact terminal temperature matching at a common iteration budget.** -/
theorem matchedTerminalTemp_eq (lam : ℝ) (T : ℕ) :
    let ηB : ℝ := ((T : ℝ) + 1) / (lam * (T : ℝ) + 1)
    invLinearTemp ηB T = overrelaxedTemp 1 lam T := by
  intro ηB
  have hT1 : ((T : ℝ) + 1) ≠ 0 := by positivity
  rw [invLinearTemp_def, overrelaxedTemp_def]; dsimp [ηB]; rw [div_right_comm, div_self hT1]

/-- **Terminal update-kernel agreement under matched initial temperature.** -/
theorem matchedTerminalTemp_kernel_eq {ι κ : Type*} (C : Matrix ι κ ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (T : ℕ) :
    let ηB : ℝ := ((T : ℝ) + 1) / (lam * (T : ℝ) + 1)
    0 < ηB ∧ invLinearTemp ηB T = overrelaxedTemp 1 lam T ∧
    hadamardPow (gibbsKernel C ηB) (T + 1) = obdrsKernel C 1 lam T := by
  intro ηB
  have hηB : 0 < ηB := by dsimp [ηB]; positivity
  have htemp : invLinearTemp ηB T = overrelaxedTemp 1 lam T := matchedTerminalTemp_eq lam T
  refine ⟨hηB, htemp, ?_⟩
  rw [gibbsKernel_hadamardPow_succ_eq_invLinearTemp C hηB T, htemp, obdrsKernel_def,
    gibbsKernel_hadamardRpow_overrelaxedTemp C zero_lt_one hlam T]
end MatchedTemperature

end Papers.arxiv_2609_33814
