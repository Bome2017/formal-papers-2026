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
# Dual BDRS, Annealed Sinkhorn with Momentum, and Debiased Annealed Sinkhorn

This module formalizes the pure dual formulation of Bregman Douglas--Rachford splitting (Dual
BDRS) in linear vector state, its exact iterate equivalence with primal--dual BDRS, its
characterization as inverse-linearly annealed Sinkhorn with unit inertial extrapolation in column
log-scaling, the controlled `2 × 2` kernel-and-momentum ablation family, and Debiased Annealed
Sinkhorn (DAS) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33814.bdrsA_eq_div_hadamardPow_mul_vPrev`,
  `Papers.arxiv_2609_33814.bdrsB_eq_div_hadamardPow_transpose`,
  `Papers.arxiv_2609_33814.bdrs_cumulative_dual_updates`,
  `Papers.arxiv_2609_33814.bdrsVPrev_eq_div`,
  `Papers.arxiv_2609_33814.bdrsBPrev_mul_bdrsVPrev_eq_sq_div`: cumulative dual updates and
  consecutive cumulative-scaling ratio identities for primal--dual BDRS.
- `Papers.arxiv_2609_33814.dualBdrsExtrap`, `Papers.arxiv_2609_33814.dualBdrsState`,
  `Papers.arxiv_2609_33814.dualBdrsBPrev`, `Papers.arxiv_2609_33814.dualBdrsBPrev2`,
  `Papers.arxiv_2609_33814.dualBdrsT`, `Papers.arxiv_2609_33814.dualBdrsA`,
  `Papers.arxiv_2609_33814.dualBdrsB`, `Papers.arxiv_2609_33814.dualBdrsPlan`,
  `Papers.arxiv_2609_33814.dualBdrs_eq_bdrs`: standalone Dual BDRS recurrence, positivity,
  effective-temperature Sinkhorn bridges, and exact iterate equivalence with primal--dual BDRS.
- `Papers.arxiv_2609_33814.annealedSinkhornVPrev`, `Papers.arxiv_2609_33814.annealedSinkhornU`,
  `Papers.arxiv_2609_33814.annealedSinkhornV`, `Papers.arxiv_2609_33814.annealedSinkhornPlan`,
  `Papers.arxiv_2609_33814.ablationRowUpdate`, `Papers.arxiv_2609_33814.ablationSinkhornState`,
  `Papers.arxiv_2609_33814.ablationSinkhornPlan`,
  `Papers.arxiv_2609_33814.ablationSinkhorn_false_false_eq`,
  `Papers.arxiv_2609_33814.ablationSinkhorn_true_true_eq`,
  `Papers.arxiv_2609_33814.log_dualBdrsExtrap_eq`, `Papers.arxiv_2609_33814.log_dualBdrsT_eq`,
  `Papers.arxiv_2609_33814.dualBdrs_is_annealedSinkhorn_with_momentum`: standard Annealed
  Sinkhorn, `2 × 2` ablation family, and unit inertial column log-scaling extrapolation.
- `Papers.arxiv_2609_33814.dasTheta`, `Papers.arxiv_2609_33814.dasTheta_invLinearTemp_one`,
  `Papers.arxiv_2609_33814.dasTheta_invLinearTemp_of_two_le`,
  `Papers.arxiv_2609_33814.dasRowUpdate`,
  `Papers.arxiv_2609_33814.dasRowUpdate_one_eq_annealed`,
  `Papers.arxiv_2609_33814.dasState`, `Papers.arxiv_2609_33814.dasPlan`: Debiased Annealed
  Sinkhorn exponent `\theta_k`, inverse-linear evaluation, and `k = 1` debiasing inactivity.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex` (§3.2, ):
  , `\eqref{eq:dual_bdrs}`, `\eqref{eq:dual_bdrs_u}`,
  `\eqref{eq:dual_bdrs_v}`, `\eqref{eq:dual_bdrs_x}`, ,
  `\eqref{eq:annealed_sinkhorn_to_bdrs}`.
- `appendices/app_pure_dual_state_proof.tex`:
  , `\eqref{eq:lem_cum_u}`, `\eqref{eq:lem_cum_v}`,
  `\eqref{eq:annealed_sinkhorn}`, `\eqref{eq:K_k}`, and Debiased Annealed Sinkhorn `\theta_k`.
- `appendices/app_experiments.tex`:
  .

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Cumulative dual updates for primal--dual BDRS -/

section CumulativeDualUpdates
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- **Cumulative row scaling update of BDRS (entrywise form).** Factoring `X^k ⊙ K` via the
non-recursive primal update scales the denominator sum by `a^{k-1}`, and multiplying `u^k` by
`a^{k-1}` yields `a^k = r / (K^{\odot (k + 1)} (b^{k-1} ⊙ v^{k-1}))`. -/
theorem bdrsA_eq_div_hadamardPow_mul_vPrev (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) :
    bdrsA C r c η k i = r i / ∑ j, hadamardPow (gibbsKernel C η) (k + 1) i j *
      (bdrsBPrev C r c η k j * bdrsVPrev C r c η k j) := by
  have haPrev : bdrsAPrev C r c η k i ≠ 0 := (bdrsAPrev_pos C hr hc η k i).ne'
  have hsum : ∑ j, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsVPrev C r c η k j =
      bdrsAPrev C r c η k i * ∑ j, hadamardPow (gibbsKernel C η) (k + 1) i j *
        (bdrsBPrev C r c η k j * bdrsVPrev C r c η k j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcore := bdrsX_hadamard_gibbsKernel_apply C r c η k i j
    rw [hadamard_apply] at hcore; rw [hcore]; ring
  rw [bdrsA_eq_bdrsAPrev_mul_bdrsU, bdrsU_apply, hsum, mul_div_assoc',
    mul_div_mul_left _ _ haPrev]

/-- `Matrix.sinkhornUpdate` form of the cumulative BDRS row scaling update. -/
theorem bdrsA_eq_sinkhornUpdate (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    bdrsA C r c η k = (hadamardPow (gibbsKernel C η) (k + 1)).sinkhornUpdate r
      (bdrsBPrev C r c η k * bdrsVPrev C r c η k) := by
  ext i
  simp [bdrsA_eq_div_hadamardPow_mul_vPrev C hr hc, sinkhornUpdate_apply, mulVec_apply_eq_sum]

/-- **Cumulative column scaling update of BDRS (entrywise form).** Factoring `X^k ⊙ K` scales the
denominator sum by `b^{k-1}`, and multiplying `v^k` by `b^{k-1}` yields
`b^k = c / ((K^{\odot (k + 1)})ᵀ a^k)`. -/
theorem bdrsB_eq_div_hadamardPow_transpose (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsB C r c η k j =
      c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * bdrsA C r c η k i := by
  have hbPrev : bdrsBPrev C r c η k j ≠ 0 := (bdrsBPrev_pos C hr hc η k j).ne'
  have hsum : ∑ i, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsU C r c η k i =
      bdrsBPrev C r c η k j * ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j *
        bdrsA C r c η k i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcore := bdrsX_hadamard_gibbsKernel_apply C r c η k i j
    rw [hadamard_apply] at hcore; rw [hcore, bdrsA_eq_bdrsAPrev_mul_bdrsU]; ring
  rw [bdrsB_eq_bdrsBPrev_mul_bdrsV, bdrsV_apply, hsum, mul_div_assoc',
    mul_div_mul_left _ _ hbPrev]

/-- `Matrix.sinkhornUpdate` form of the cumulative BDRS column scaling update. -/
theorem bdrsB_eq_sinkhornUpdate (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    bdrsB C r c η k =
      (hadamardPow (gibbsKernel C η) (k + 1))ᵀ.sinkhornUpdate c (bdrsA C r c η k) := by
  ext j
  simp [bdrsB_eq_div_hadamardPow_transpose C hr hc, sinkhornUpdate_apply, mulVec_apply_eq_sum]

/-- **Cumulative dual updates for BDRS.** For strictly positive marginals `r` and `c` on a
nonempty finite grid, `a^k = r / (K^{\odot (k + 1)} *ᵥ (b^{k-1} * v^{k-1}))` and
`b^k = c / ((K^{\odot (k + 1)})ᵀ *ᵥ a^k)`. -/
theorem bdrs_cumulative_dual_updates (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    bdrsA C r c η k =
      r / (hadamardPow (gibbsKernel C η) (k + 1) *ᵥ (bdrsBPrev C r c η k * bdrsVPrev C r c η k)) ∧
    bdrsB C r c η k = c / ((hadamardPow (gibbsKernel C η) (k + 1))ᵀ *ᵥ bdrsA C r c η k) := by
  rw [← sinkhornUpdate_def, ← sinkhornUpdate_def]
  exact ⟨bdrsA_eq_sinkhornUpdate C hr hc η k, bdrsB_eq_sinkhornUpdate C hr hc η k⟩

/-- **Step-to-cumulative column ratio identity** `v^{k-1} = b^{k-1} / b^{k-2}`. -/
theorem bdrsVPrev_eq_div (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsVPrev C r c η k j = bdrsBPrev C r c η k j / bdrsBPrev2 C r c η k j := by
  have hb2 : bdrsBPrev2 C r c η k j ≠ 0 := (bdrsBPrev2_pos C hr hc η k j).ne'
  rw [eq_div_iff hb2, mul_comm, ← bdrsBPrev_eq_bdrsBPrev2_mul_bdrsVPrev]

/-- **Extrapolated denominator target identity**
`b^{k-1} ⊙ v^{k-1} = (b^{k-1})^{\odot 2} / b^{k-2}`. -/
theorem bdrsBPrev_mul_bdrsVPrev_eq_sq_div (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsBPrev C r c η k j * bdrsVPrev C r c η k j =
      (bdrsBPrev C r c η k j) ^ 2 / bdrsBPrev2 C r c η k j := by
  rw [bdrsVPrev_eq_div C hr hc, mul_div_assoc', sq]

end CumulativeDualUpdates

/-! ### 2. Standalone Dual BDRS recurrence and iterate equivalence -/

section DualBDRS
variable {ι κ : Type*}

/-- **Inverse-linear cooling kernel identity.** For `0 < η`, `gibbsKernel C (invLinearTemp η k)`
equals `hadamardPow (gibbsKernel C η) (k + 1)`. -/
theorem gibbsKernel_invLinearTemp_eq_hadamardPow (C : Matrix ι κ ℝ) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    gibbsKernel C (invLinearTemp η k) = hadamardPow (gibbsKernel C η) (k + 1) :=
  (gibbsKernel_hadamardPow_succ_eq_invLinearTemp C hη k).symm

/-- Entrywise exponential form `K_k = \exp(-(k + 1) C / η)` at `invLinearTemp η k`. -/
theorem gibbsKernel_invLinearTemp_apply (C : Matrix ι κ ℝ) {η : ℝ} (hη : 0 < η) (k : ℕ)
    (i : ι) (j : κ) :
    gibbsKernel C (invLinearTemp η k) i j = Real.exp (-(((k : ℝ) + 1) * C i j) / η) := by
  rw [gibbsKernel_invLinearTemp_eq_hadamardPow C hη k, gibbsKernel_hadamardPow_apply, Nat.cast_add,
    Nat.cast_one]

/-- Second-order multiplicative column extrapolation
`\widetilde b^{k-1}_j = (b^{k-1}_j)^2 / b^{k-2}_j`. -/
def dualBdrsExtrap (bPrev bPrev2 : κ → ℝ) : κ → ℝ := fun j ↦ (bPrev j) ^ 2 / bPrev2 j
theorem dualBdrsExtrap_def (bPrev bPrev2 : κ → ℝ) :
    dualBdrsExtrap bPrev bPrev2 = fun j ↦ (bPrev j) ^ 2 / bPrev2 j := by rfl
@[simp, grind =] theorem dualBdrsExtrap_apply (bPrev bPrev2 : κ → ℝ) (j : κ) :
    dualBdrsExtrap bPrev bPrev2 j = (bPrev j) ^ 2 / bPrev2 j := by rfl
@[simp] theorem dualBdrsExtrap_ones :
    dualBdrsExtrap (fun _ : κ ↦ (1 : ℝ)) (fun _ ↦ 1) = fun _ ↦ 1 := by ext j; simp

/-- Entrywise strict positivity of `dualBdrsExtrap` for strictly positive inputs. -/
theorem dualBdrsExtrap_pos {bPrev bPrev2 : κ → ℝ} (hb1 : ∀ j, 0 < bPrev j)
    (hb2 : ∀ j, 0 < bPrev2 j) (j : κ) : 0 < dualBdrsExtrap bPrev bPrev2 j :=
  div_pos (sq_pos_of_pos (hb1 j)) (hb2 j)

/-- **Unit inertial extrapolation in column log-scaling.** For strictly positive scaling vectors
`bPrev` and `bPrev2`, `\log \widetilde b^{k-1} = \log b^{k-1} + (\log b^{k-1} - \log b^{k-2})`. -/
theorem log_dualBdrsExtrap_eq {bPrev bPrev2 : κ → ℝ} (hb1 : ∀ j, 0 < bPrev j)
    (hb2 : ∀ j, 0 < bPrev2 j) (j : κ) :
    Real.log (dualBdrsExtrap bPrev bPrev2 j) =
      Real.log (bPrev j) + (Real.log (bPrev j) - Real.log (bPrev2 j)) := by
  rw [dualBdrsExtrap_apply, Real.log_div (sq_pos_of_pos (hb1 j)).ne' (hb2 j).ne', Real.log_pow,
    Nat.cast_ofNat]; ring

variable [Fintype ι] [Fintype κ]

/-- Standalone linear-memory Dual BDRS vector state `(b^{k-1}, b^{k-2})` at iteration `k : ℕ`,
initialized at `b^{-1} = b^{-2} = 1` without storing any dense `ι × κ` primal matrix. -/
def dualBdrsState (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    ℕ → (κ → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := dualBdrsState C r c η k
    let t := dualBdrsExtrap st.1 st.2
    let KCurr := hadamardPow (gibbsKernel C η) (k + 1)
    let ak : ι → ℝ := fun i ↦ r i / ∑ j, KCurr i j * t j
    (fun j ↦ c j / ∑ i, KCurr i j * ak i, st.1)
@[simp, grind =] theorem dualBdrsState_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    dualBdrsState C r c η 0 = (fun _ ↦ 1, fun _ ↦ 1) := by rfl

/-- Previous cumulative column scaling vector `b^{k-1}` stored in Dual BDRS state `k`. -/
def dualBdrsBPrev (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  (dualBdrsState C r c η k).1
theorem dualBdrsBPrev_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsBPrev C r c η k = (dualBdrsState C r c η k).1 := by rfl
@[simp, grind =] theorem dualBdrsBPrev_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    dualBdrsBPrev C r c η 0 = fun _ ↦ 1 := by rfl

/-- Twice-shifted cumulative column scaling vector `b^{k-2}` stored in Dual BDRS state `k`. -/
def dualBdrsBPrev2 (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  (dualBdrsState C r c η k).2
theorem dualBdrsBPrev2_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsBPrev2 C r c η k = (dualBdrsState C r c η k).2 := by rfl
@[simp, grind =] theorem dualBdrsBPrev2_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    dualBdrsBPrev2 C r c η 0 = fun _ ↦ 1 := by rfl

/-- Extrapolated incoming column scaling `\widetilde b^{k-1}` at Dual BDRS step `k`. -/
def dualBdrsT (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  dualBdrsExtrap (dualBdrsBPrev C r c η k) (dualBdrsBPrev2 C r c η k)
theorem dualBdrsT_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsT C r c η k = dualBdrsExtrap (dualBdrsBPrev C r c η k) (dualBdrsBPrev2 C r c η k) := by
  rfl
@[simp, grind =] theorem dualBdrsT_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (j : κ) :
    dualBdrsT C r c η k j = (dualBdrsBPrev C r c η k j) ^ 2 / dualBdrsBPrev2 C r c η k j := by rfl
@[simp] theorem dualBdrsT_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    dualBdrsT C r c η 0 = fun _ ↦ 1 := by ext j; simp

/-- Standalone Dual BDRS row scaling vector `a^k = r / (K^{\odot (k + 1)} \widetilde b^{k-1})`. -/
def dualBdrsA (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsT C r c η k j
theorem dualBdrsA_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsA C r c η k =
      fun i ↦ r i / ∑ j, hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsT C r c η k j := by rfl
@[simp, grind =] theorem dualBdrsA_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) :
    dualBdrsA C r c η k i =
      r i / ∑ j, hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsT C r c η k j := by rfl
theorem dualBdrsA_eq_div_mulVec (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsA C r c η k = r / (hadamardPow (gibbsKernel C η) (k + 1) *ᵥ dualBdrsT C r c η k) := by
  ext i; simp [dualBdrsA_apply, mulVec_apply_eq_sum]
theorem dualBdrsA_eq_sinkhornUpdate (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsA C r c η k =
      (hadamardPow (gibbsKernel C η) (k + 1)).sinkhornUpdate r (dualBdrsT C r c η k) := by
  rw [sinkhornUpdate_def, dualBdrsA_eq_div_mulVec]

/-- Standalone Dual BDRS column scaling vector `b^k = c / ((K^{\odot (k + 1)})ᵀ a^k)`. -/
def dualBdrsB (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  fun j ↦ c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsA C r c η k i
theorem dualBdrsB_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsB C r c η k =
      fun j ↦ c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsA C r c η k i := by rfl
@[simp, grind =] theorem dualBdrsB_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (j : κ) :
    dualBdrsB C r c η k j =
      c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsA C r c η k i := by rfl
theorem dualBdrsB_eq_div_mulVec_transpose (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) :
    dualBdrsB C r c η k =
      c / ((hadamardPow (gibbsKernel C η) (k + 1))ᵀ *ᵥ dualBdrsA C r c η k) := by
  ext j; simp [dualBdrsB_apply, mulVec_apply_eq_sum]
theorem dualBdrsB_eq_sinkhornUpdate (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsB C r c η k =
      (hadamardPow (gibbsKernel C η) (k + 1))ᵀ.sinkhornUpdate c (dualBdrsA C r c η k) := by
  rw [sinkhornUpdate_def, dualBdrsB_eq_div_mulVec_transpose]
theorem dualBdrsState_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsState C r c η (k + 1) = (dualBdrsB C r c η k, dualBdrsBPrev C r c η k) := by rfl
@[simp, grind =] theorem dualBdrsBPrev_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) : dualBdrsBPrev C r c η (k + 1) = dualBdrsB C r c η k := by rfl
@[simp, grind =] theorem dualBdrsBPrev2_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) : dualBdrsBPrev2 C r c η (k + 1) = dualBdrsBPrev C r c η k := by rfl

/-- Reconstructed primal transport matrix
`X^{k+1}_{ij} = a^k_i * (K^{\odot (k + 1)})_{ij} * b^k_j` produced by Dual BDRS at step `k`. -/
def dualBdrsPlan (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  of fun i j ↦
    dualBdrsA C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j * dualBdrsB C r c η k j
theorem dualBdrsPlan_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsPlan C r c η k = of fun i j ↦
      dualBdrsA C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j *
        dualBdrsB C r c η k j := by rfl
@[simp, grind =] theorem dualBdrsPlan_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) (j : κ) :
    dualBdrsPlan C r c η k i j =
      dualBdrsA C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j *
        dualBdrsB C r c η k j := by rfl
theorem dualBdrsPlan_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (C : Matrix ι κ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    dualBdrsPlan C r c η k =
      diagonal (dualBdrsA C r c η k) * hadamardPow (gibbsKernel C η) (k + 1) *
        diagonal (dualBdrsB C r c η k) := by
  ext i j; simp [diagonal_mul, mul_diagonal]

/-- Cooled-temperature `Matrix.sinkhornUpdate` forms of `dualBdrsA` and `dualBdrsB` for `0 < η`. -/
theorem dualBdrsA_eq_sinkhornUpdate_invLinearTemp (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    dualBdrsA C r c η k =
      (gibbsKernel C (invLinearTemp η k)).sinkhornUpdate r (dualBdrsT C r c η k) := by
  rw [dualBdrsA_eq_sinkhornUpdate, gibbsKernel_invLinearTemp_eq_hadamardPow C hη k]
theorem dualBdrsB_eq_sinkhornUpdate_invLinearTemp (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    dualBdrsB C r c η k =
      (gibbsKernel C (invLinearTemp η k))ᵀ.sinkhornUpdate c (dualBdrsA C r c η k) := by
  rw [dualBdrsB_eq_sinkhornUpdate, gibbsKernel_invLinearTemp_eq_hadamardPow C hη k]

section DualBDRSPositivityAndEquivalence
variable [Nonempty ι] [Nonempty κ]

private theorem dualBdrsState_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    (∀ j, 0 < dualBdrsBPrev C r c η k j) ∧ (∀ j, 0 < dualBdrsBPrev2 C r c η k j) := by
  induction k with
  | zero => exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
  | succ k ih =>
    rcases ih with ⟨hb1, hb2⟩
    have ht : ∀ j, 0 < dualBdrsT C r c η k j := dualBdrsExtrap_pos hb1 hb2
    have ha : ∀ i, 0 < dualBdrsA C r c η k i := fun i ↦ by
      rw [dualBdrsA_eq_sinkhornUpdate]
      exact sinkhornUpdate_pos (hadamardPow_pos (gibbsKernel_pos C η) (k + 1)) hr ht i
    have hb : ∀ j, 0 < dualBdrsB C r c η k j := fun j ↦ by
      rw [dualBdrsB_eq_sinkhornUpdate]
      exact sinkhornUpdate_pos (fun j' i' ↦ hadamardPow_pos (gibbsKernel_pos C η) (k + 1) i' j')
        hc ha j
    exact ⟨by simpa using hb, by simpa using hb1⟩

/-- Strict positivity of the standalone Dual BDRS iterates for `r > 0` and `c > 0`. -/
theorem dualBdrsBPrev_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < dualBdrsBPrev C r c η k j := (dualBdrsState_pos C hr hc η k).1 j
theorem dualBdrsBPrev2_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < dualBdrsBPrev2 C r c η k j := (dualBdrsState_pos C hr hc η k).2 j
theorem dualBdrsT_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < dualBdrsT C r c η k j :=
  dualBdrsExtrap_pos (dualBdrsBPrev_pos C hr hc η k) (dualBdrsBPrev2_pos C hr hc η k) j
theorem dualBdrsA_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) :
    0 < dualBdrsA C r c η k i := by
  rw [dualBdrsA_eq_sinkhornUpdate]
  exact sinkhornUpdate_pos (hadamardPow_pos (gibbsKernel_pos C η) (k + 1)) hr
    (dualBdrsT_pos C hr hc η k) i
theorem dualBdrsB_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < dualBdrsB C r c η k j := by
  rw [dualBdrsB_eq_sinkhornUpdate]
  exact sinkhornUpdate_pos (fun j' i' ↦ hadamardPow_pos (gibbsKernel_pos C η) (k + 1) i' j') hc
    (dualBdrsA_pos C hr hc η k) j
theorem dualBdrsPlan_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) (j : κ) :
    0 < dualBdrsPlan C r c η k i j :=
  mul_pos (mul_pos (dualBdrsA_pos C hr hc η k i)
    (hadamardPow_pos (gibbsKernel_pos C η) (k + 1) i j)) (dualBdrsB_pos C hr hc η k j)

/-- **Unit inertial log-scaling identity along the Dual BDRS trajectory.** -/
theorem log_dualBdrsT_eq (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    Real.log (dualBdrsT C r c η k j) =
      Real.log (dualBdrsBPrev C r c η k j) +
        (Real.log (dualBdrsBPrev C r c η k j) - Real.log (dualBdrsBPrev2 C r c η k j)) :=
  log_dualBdrsExtrap_eq (dualBdrsBPrev_pos C hr hc η k) (dualBdrsBPrev2_pos C hr hc η k) j

private theorem dualBdrsState_eq_bdrs (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    dualBdrsBPrev C r c η k = bdrsBPrev C r c η k ∧
    dualBdrsBPrev2 C r c η k = bdrsBPrev2 C r c η k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hb1, hb2⟩
    have ht : dualBdrsT C r c η k = bdrsBPrev C r c η k * bdrsVPrev C r c η k := by
      ext j
      rw [dualBdrsT_apply, hb1, hb2, Pi.mul_apply, bdrsBPrev_mul_bdrsVPrev_eq_sq_div C hr hc]
    have ha : dualBdrsA C r c η k = bdrsA C r c η k := by
      rw [dualBdrsA_eq_sinkhornUpdate, ht, bdrsA_eq_sinkhornUpdate C hr hc]
    have hb : dualBdrsB C r c η k = bdrsB C r c η k := by
      rw [dualBdrsB_eq_sinkhornUpdate, ha, bdrsB_eq_sinkhornUpdate C hr hc]
    exact ⟨by simpa using hb, by simpa using hb1⟩

/-- **Dual Formulation of BDRS.** For strictly positive marginals `r` and `c` on a nonempty finite
grid and all `k : ℕ`, the standalone vector-state Dual BDRS recurrence reproduces the exact
cumulative dual scalings `a^k`, `b^k`, `b^{k-1}`, `b^{k-2}` and primal transport matrix `X^{k+1}`
of primal--dual BDRS without persisting `X^k`, `u^k`, or `v^k`. -/
theorem dualBdrs_eq_bdrs (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    dualBdrsBPrev C r c η k = bdrsBPrev C r c η k ∧
    dualBdrsBPrev2 C r c η k = bdrsBPrev2 C r c η k ∧
    dualBdrsA C r c η k = bdrsA C r c η k ∧
    dualBdrsB C r c η k = bdrsB C r c η k ∧
    dualBdrsPlan C r c η k = bdrsX C r c η (k + 1) := by
  obtain ⟨hb1, hb2⟩ := dualBdrsState_eq_bdrs C hr hc η k
  have hb : dualBdrsB C r c η k = bdrsB C r c η k := by
    simpa using (dualBdrsState_eq_bdrs C hr hc η (k + 1)).1
  have ht : dualBdrsT C r c η k = bdrsBPrev C r c η k * bdrsVPrev C r c η k := by
    ext j
    rw [dualBdrsT_apply, hb1, hb2, Pi.mul_apply, bdrsBPrev_mul_bdrsVPrev_eq_sq_div C hr hc]
  have ha : dualBdrsA C r c η k = bdrsA C r c η k := by
    rw [dualBdrsA_eq_sinkhornUpdate, ht, bdrsA_eq_sinkhornUpdate C hr hc]
  refine ⟨hb1, hb2, ha, hb, ?_⟩
  ext i j; rw [dualBdrsPlan_apply, ha, hb, bdrsX_succ_eq_diag_hadamardPow_diag]

end DualBDRSPositivityAndEquivalence
end DualBDRS

/-! ### 3. Annealed Sinkhorn, `2 × 2` kernel-momentum ablation, and log-momentum -/

section AnnealedSinkhornAndAblation
variable {ι κ : Type*} [Fintype κ]

/-- Controlled `2 × 2` row-update operator toggling kernel timing (`coolerKernel = false` for
`K^{\odot k}` vs. `true` for `K^{\odot (k + 1)}`) and column log-scaling momentum
(`useMomentum = false` for `b^{k-1}` vs. `true` for `\widetilde b^{k-1}`). -/
def ablationRowUpdate (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ)
    (coolerKernel useMomentum : Bool) (k : ℕ) (bPrev bPrev2 : κ → ℝ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, hadamardPow (gibbsKernel C η) (if coolerKernel then k + 1 else k) i j *
    (if useMomentum then dualBdrsExtrap bPrev bPrev2 j else bPrev j)
theorem ablationRowUpdate_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ)
    (coolerKernel useMomentum : Bool) (k : ℕ) (bPrev bPrev2 : κ → ℝ) :
    ablationRowUpdate C r η coolerKernel useMomentum k bPrev bPrev2 =
      fun i ↦ r i / ∑ j, hadamardPow (gibbsKernel C η) (if coolerKernel then k + 1 else k) i j *
        (if useMomentum then dualBdrsExtrap bPrev bPrev2 j else bPrev j) := by rfl
@[simp, grind =] theorem ablationRowUpdate_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ)
    (coolerKernel useMomentum : Bool) (k : ℕ) (bPrev bPrev2 : κ → ℝ) (i : ι) :
    ablationRowUpdate C r η coolerKernel useMomentum k bPrev bPrev2 i =
      r i / ∑ j, hadamardPow (gibbsKernel C η) (if coolerKernel then k + 1 else k) i j *
        (if useMomentum then dualBdrsExtrap bPrev bPrev2 j else bPrev j) := by rfl

variable [Fintype ι]

/-- Stored previous column scaling `v^{k-1}` of standard Annealed Sinkhorn under inverse-linear
cooling (`K^{\odot k}` in the row update and `K^{\odot (k + 1)}` in the column update), initialized
at `v^{-1} = 1`. -/
def annealedSinkhornVPrev (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) : ℕ → κ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 =>
    let vPrev := annealedSinkhornVPrev C r c η k
    let uk : ι → ℝ := fun i ↦ r i / ∑ j, hadamardPow (gibbsKernel C η) k i j * vPrev j
    fun j ↦ c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * uk i
@[simp, grind =] theorem annealedSinkhornVPrev_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) : annealedSinkhornVPrev C r c η 0 = fun _ ↦ 1 := by rfl

/-- Standard Annealed Sinkhorn row scaling `u^k = r / (K^{\odot k} v^{k-1})` at step `k`. -/
def annealedSinkhornU (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, hadamardPow (gibbsKernel C η) k i j * annealedSinkhornVPrev C r c η k j
theorem annealedSinkhornU_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    annealedSinkhornU C r c η k = fun i ↦
      r i / ∑ j, hadamardPow (gibbsKernel C η) k i j * annealedSinkhornVPrev C r c η k j := by rfl
@[simp, grind =] theorem annealedSinkhornU_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (k : ℕ) (i : ι) :
    annealedSinkhornU C r c η k i =
      r i / ∑ j, hadamardPow (gibbsKernel C η) k i j * annealedSinkhornVPrev C r c η k j := by rfl

/-- Standard Annealed Sinkhorn column scaling `v^k = c / ((K^{\odot (k + 1)})ᵀ u^k)` at step `k`. -/
def annealedSinkhornV (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  fun j ↦ c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * annealedSinkhornU C r c η k i
theorem annealedSinkhornV_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    annealedSinkhornV C r c η k = fun j ↦
      c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * annealedSinkhornU C r c η k i := by
  rfl
@[simp, grind =] theorem annealedSinkhornV_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (k : ℕ) (j : κ) :
    annealedSinkhornV C r c η k j =
      c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * annealedSinkhornU C r c η k i := by rfl
@[simp, grind =] theorem annealedSinkhornVPrev_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (k : ℕ) : annealedSinkhornVPrev C r c η (k + 1) = annealedSinkhornV C r c η k := by rfl

/-- Completed transport matrix `X^{k+1} = \mathrm{diag}(u^k) K^{\odot (k + 1)} \mathrm{diag}(v^k)`
of standard Annealed Sinkhorn at step `k`. -/
def annealedSinkhornPlan (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    Matrix ι κ ℝ :=
  of fun i j ↦ annealedSinkhornU C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j *
    annealedSinkhornV C r c η k j
theorem annealedSinkhornPlan_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    annealedSinkhornPlan C r c η k = of fun i j ↦
      annealedSinkhornU C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j *
        annealedSinkhornV C r c η k j := by rfl
@[simp, grind =] theorem annealedSinkhornPlan_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (k : ℕ) (i : ι) (j : κ) :
    annealedSinkhornPlan C r c η k i j =
      annealedSinkhornU C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j *
        annealedSinkhornV C r c η k j := by rfl

/-- Diagonal-matrix form of `annealedSinkhornPlan`. -/
theorem annealedSinkhornPlan_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (C : Matrix ι κ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    annealedSinkhornPlan C r c η k =
      diagonal (annealedSinkhornU C r c η k) * hadamardPow (gibbsKernel C η) (k + 1) *
        diagonal (annealedSinkhornV C r c η k) := by
  ext i j; simp [diagonal_mul, mul_diagonal]

/-- Vector state `(b^{k-1}, b^{k-2})` of the controlled `2 × 2` kernel-and-momentum ablation
family, sharing the column update, inverse-linear cooling schedule, initialization `(1, 1)`, and
plan reconstruction formula across all four variants. -/
def ablationSinkhornState (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (coolerKernel useMomentum : Bool) : ℕ → (κ → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := ablationSinkhornState C r c η coolerKernel useMomentum k
    let uk := ablationRowUpdate C r η coolerKernel useMomentum k st.1 st.2
    (fun j ↦ c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * uk i, st.1)
@[simp, grind =] theorem ablationSinkhornState_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (coolerKernel useMomentum : Bool) :
    ablationSinkhornState C r c η coolerKernel useMomentum 0 = (fun _ ↦ 1, fun _ ↦ 1) := by rfl

/-- Completed transport matrix `X^{k+1}` of the `2 × 2` ablation family at step `k`. -/
def ablationSinkhornPlan (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (coolerKernel useMomentum : Bool) (k : ℕ) : Matrix ι κ ℝ :=
  let st := ablationSinkhornState C r c η coolerKernel useMomentum k
  let uk := ablationRowUpdate C r η coolerKernel useMomentum k st.1 st.2
  let vk := (ablationSinkhornState C r c η coolerKernel useMomentum (k + 1)).1
  of fun i j ↦ uk i * hadamardPow (gibbsKernel C η) (k + 1) i j * vk j
theorem ablationSinkhornPlan_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (coolerKernel useMomentum : Bool) (k : ℕ) :
    ablationSinkhornPlan C r c η coolerKernel useMomentum k =
      let st := ablationSinkhornState C r c η coolerKernel useMomentum k
      let uk := ablationRowUpdate C r η coolerKernel useMomentum k st.1 st.2
      let vk := (ablationSinkhornState C r c η coolerKernel useMomentum (k + 1)).1
      of fun i j ↦ uk i * hadamardPow (gibbsKernel C η) (k + 1) i j * vk j := by rfl
@[simp, grind =] theorem ablationSinkhornPlan_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (coolerKernel useMomentum : Bool) (k : ℕ) (i : ι) (j : κ) :
    ablationSinkhornPlan C r c η coolerKernel useMomentum k i j =
      ablationRowUpdate C r η coolerKernel useMomentum k
        (ablationSinkhornState C r c η coolerKernel useMomentum k).1
        (ablationSinkhornState C r c η coolerKernel useMomentum k).2 i *
      hadamardPow (gibbsKernel C η) (k + 1) i j *
      (ablationSinkhornState C r c η coolerKernel useMomentum (k + 1)).1 j := by rfl

/-- At `(false, false)`, the `2 × 2` ablation family coincides with standard Annealed Sinkhorn. -/
theorem ablationSinkhorn_false_false_eq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) :
    (ablationSinkhornState C r c η false false k).1 = annealedSinkhornVPrev C r c η k ∧
    ablationRowUpdate C r η false false k (ablationSinkhornState C r c η false false k).1
        (ablationSinkhornState C r c η false false k).2 = annealedSinkhornU C r c η k ∧
    (ablationSinkhornState C r c η false false (k + 1)).1 = annealedSinkhornV C r c η k ∧
    ablationSinkhornPlan C r c η false false k = annealedSinkhornPlan C r c η k := by
  have hbPrev (n : ℕ) :
      (ablationSinkhornState C r c η false false n).1 = annealedSinkhornVPrev C r c η n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let st := ablationSinkhornState C r c η false false n
      have hu : ablationRowUpdate C r η false false n st.1 st.2 = annealedSinkhornU C r c η n := by
        ext i; simp [st, ih]
      ext j; change c j / ∑ i, hadamardPow (gibbsKernel C η) (n + 1) i j *
        ablationRowUpdate C r η false false n st.1 st.2 i = annealedSinkhornV C r c η n j
      simp only [annealedSinkhornV_apply, hu]
  have hu : ablationRowUpdate C r η false false k (ablationSinkhornState C r c η false false k).1
      (ablationSinkhornState C r c η false false k).2 = annealedSinkhornU C r c η k := by
    ext i; simp [hbPrev k]
  refine ⟨hbPrev k, hu, hbPrev (k + 1), ?_⟩
  ext i j
  rw [ablationSinkhornPlan_apply, annealedSinkhornPlan_apply, hu, hbPrev (k + 1),
    annealedSinkhornVPrev_succ]

/-- At `(true, true)`, the `2 × 2` ablation family coincides identically with Dual BDRS. -/
theorem ablationSinkhorn_true_true_eq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) :
    ablationSinkhornState C r c η true true k = dualBdrsState C r c η k ∧
    ablationRowUpdate C r η true true k (ablationSinkhornState C r c η true true k).1
        (ablationSinkhornState C r c η true true k).2 = dualBdrsA C r c η k ∧
    (ablationSinkhornState C r c η true true (k + 1)).1 = dualBdrsB C r c η k ∧
    ablationSinkhornPlan C r c η true true k = dualBdrsPlan C r c η k := by
  have hst (n : ℕ) : ablationSinkhornState C r c η true true n = dualBdrsState C r c η n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let st := ablationSinkhornState C r c η true true n
      have hu : ablationRowUpdate C r η true true n st.1 st.2 = dualBdrsA C r c η n := by
        ext i; simp [st, ih, dualBdrsBPrev_def, dualBdrsBPrev2_def]
      have hv : (ablationSinkhornState C r c η true true (n + 1)).1 = dualBdrsB C r c η n := by
        ext j; change c j / ∑ i, hadamardPow (gibbsKernel C η) (n + 1) i j *
          ablationRowUpdate C r η true true n st.1 st.2 i = dualBdrsB C r c η n j
        simp only [dualBdrsB_apply, hu]
      exact Prod.ext hv (congrArg Prod.fst ih)
  have hu : ablationRowUpdate C r η true true k (ablationSinkhornState C r c η true true k).1
      (ablationSinkhornState C r c η true true k).2 = dualBdrsA C r c η k := by
    ext i; simp [hst k, dualBdrsBPrev_def, dualBdrsBPrev2_def]
  have hv : (ablationSinkhornState C r c η true true (k + 1)).1 = dualBdrsB C r c η k :=
    congrArg Prod.fst (hst (k + 1))
  refine ⟨hst k, hu, hv, ?_⟩
  ext i j; rw [ablationSinkhornPlan_apply, dualBdrsPlan_apply, hu, hv]

/-- **Dual BDRS is Annealed Sinkhorn with momentum.** Relative to standard Annealed Sinkhorn
`(false, false)`, toggling both the cooler current kernel `K^{\odot (k + 1)}` and unit inertial
extrapolation in column log-scaling `(true, true)` yields Dual BDRS and exact BDRS iterates
`X^{k+1}`. -/
theorem dualBdrs_is_annealedSinkhorn_with_momentum [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    ablationSinkhornPlan C r c η false false k = annealedSinkhornPlan C r c η k ∧
    ablationSinkhornPlan C r c η true true k = bdrsX C r c η (k + 1) ∧
    (∀ j, Real.log (dualBdrsT C r c η k j) =
      Real.log (dualBdrsBPrev C r c η k j) +
        (Real.log (dualBdrsBPrev C r c η k j) - Real.log (dualBdrsBPrev2 C r c η k j))) :=
  ⟨(ablationSinkhorn_false_false_eq C r c η k).2.2.2,
   (ablationSinkhorn_true_true_eq C r c η k).2.2.2.trans (dualBdrs_eq_bdrs C hr hc η k).2.2.2.2,
   log_dualBdrsT_eq C hr hc η k⟩

end AnnealedSinkhornAndAblation

/-! ### 4. Debiased Annealed Sinkhorn (DAS) -/

section DebiasedAnnealedSinkhorn

private theorem toNat_max_sub_two_eq (k : ℕ) : Int.toNat (max ((k : ℤ) - 2) 0) = k - 2 := by omega

/-- Debiasing exponent `\theta_k = 1 - \eta_{k-1} / \eta_{(k - 2) \vee 0}` of Debiased Annealed
Sinkhorn for a temperature sequence `ηSeq : ℕ → ℝ`. -/
def dasTheta (ηSeq : ℕ → ℝ) (k : ℕ) : ℝ := 1 - ηSeq (k - 1) / ηSeq (k - 2)
theorem dasTheta_def (ηSeq : ℕ → ℝ) (k : ℕ) :
    dasTheta ηSeq k = 1 - ηSeq (k - 1) / ηSeq (k - 2) := by rfl

/-- Natural-number subtraction `k - 2` agrees with `Int.toNat (max ((k : ℤ) - 2) 0)`, giving the
explicit clamped-index form `1 - ηSeq (k - 1) / ηSeq (Int.toNat (max ((k : ℤ) - 2) 0))`. -/
theorem dasTheta_eq_toNat_max (ηSeq : ℕ → ℝ) (k : ℕ) :
    Int.toNat (max ((k : ℤ) - 2) 0) = k - 2 ∧
    dasTheta ηSeq k = 1 - ηSeq (k - 1) / ηSeq (Int.toNat (max ((k : ℤ) - 2) 0)) :=
  ⟨toNat_max_sub_two_eq k, by rw [dasTheta_def, toNat_max_sub_two_eq]⟩

/-- Under `invLinearTemp η` with `0 < η`, `dasTheta` vanishes at `k = 0` and `k = 1`. -/
theorem dasTheta_invLinearTemp_zero {η : ℝ} (hη : 0 < η) : dasTheta (invLinearTemp η) 0 = 0 := by
  rw [dasTheta_def]; exact sub_eq_zero.2 (div_self (invLinearTemp_pos hη 0).ne').symm
theorem dasTheta_invLinearTemp_one {η : ℝ} (hη : 0 < η) : dasTheta (invLinearTemp η) 1 = 0 := by
  rw [dasTheta_def]; exact sub_eq_zero.2 (div_self (invLinearTemp_pos hη 0).ne').symm

/-- **Inverse-harmonic evaluation of `dasTheta` under inverse-linear cooling.** For `0 < η` and
`2 ≤ k`, `dasTheta (invLinearTemp η) k = 1 / (k : ℝ)` (and piecewise `0` at `k = 1`). -/
theorem dasTheta_invLinearTemp_of_two_le {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 2 ≤ k) :
    dasTheta (invLinearTemp η) k = 1 / (k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := Nat.exists_eq_add_of_le' hk
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hη0 : η ≠ 0 := hη.ne'
  rw [dasTheta_def, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    invLinearTemp_def, invLinearTemp_def]
  push_cast; field_simp [hη0]; ring
theorem dasTheta_invLinearTemp_eq_ite {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    dasTheta (invLinearTemp η) k = if k = 1 then 0 else 1 / (k : ℝ) := by
  split_ifs with h1
  · subst h1; exact dasTheta_invLinearTemp_one hη
  · exact dasTheta_invLinearTemp_of_two_le hη (by omega)

variable {ι κ : Type*} [Fintype κ]

/-- Row-scaling update operator `((u^{k-1})^{\odot \theta_k} ⊙ r) / (K^{\odot k} v^{k-1})` of
Debiased Annealed Sinkhorn. -/
def dasRowUpdate (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ) (k : ℕ)
    (uPrev : ι → ℝ) (vPrev : κ → ℝ) : ι → ℝ :=
  fun i ↦ (vecRpow uPrev (dasTheta ηSeq k) i * r i) /
    ∑ j, hadamardPow (gibbsKernel C η) k i j * vPrev j
theorem dasRowUpdate_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ) (k : ℕ)
    (uPrev : ι → ℝ) (vPrev : κ → ℝ) :
    dasRowUpdate C r η ηSeq k uPrev vPrev =
      fun i ↦ (vecRpow uPrev (dasTheta ηSeq k) i * r i) /
        ∑ j, hadamardPow (gibbsKernel C η) k i j * vPrev j := by rfl
@[simp, grind =] theorem dasRowUpdate_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ)
    (k : ℕ) (uPrev : ι → ℝ) (vPrev : κ → ℝ) (i : ι) :
    dasRowUpdate C r η ηSeq k uPrev vPrev i =
      (vecRpow uPrev (dasTheta ηSeq k) i * r i) /
        ∑ j, hadamardPow (gibbsKernel C η) k i j * vPrev j := by rfl
theorem dasRowUpdate_eq_div_mulVec (C : Matrix ι κ ℝ) (r : ι → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ) (k : ℕ)
    (uPrev : ι → ℝ) (vPrev : κ → ℝ) :
    dasRowUpdate C r η ηSeq k uPrev vPrev =
      (vecRpow uPrev (dasTheta ηSeq k) * r) / (hadamardPow (gibbsKernel C η) k *ᵥ vPrev) := by
  ext i; simp [mulVec_apply_eq_sum]

/-- **Inactivity of the DAS debiasing correction at `k = 1`.** Under `invLinearTemp η` (`0 < η`),
`\theta_1 = 0`, so `dasRowUpdate` coincides with the standard Annealed Sinkhorn row update. -/
theorem dasRowUpdate_one_eq_annealed (C : Matrix ι κ ℝ) (r : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (uPrev : ι → ℝ) (vPrev bPrev2 : κ → ℝ) :
    dasRowUpdate C r η (invLinearTemp η) 1 uPrev vPrev =
      ablationRowUpdate C r η false false 1 vPrev bPrev2 := by
  ext i; simp [dasTheta_invLinearTemp_one hη]

variable [Fintype ι]

/-- Dual vector state `(u^{k-1}, v^{k-1})` of Debiased Annealed Sinkhorn initialized at `(1, 1)`. -/
def dasState (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ) :
    ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := dasState C r c η ηSeq k
    let uk := dasRowUpdate C r η ηSeq k st.1 st.2
    (uk, fun j ↦ c j / ∑ i, hadamardPow (gibbsKernel C η) (k + 1) i j * uk i)
@[simp, grind =] theorem dasState_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (ηSeq : ℕ → ℝ) : dasState C r c η ηSeq 0 = (fun _ ↦ 1, fun _ ↦ 1) := by rfl

/-- Completed transport matrix `X^{k+1} = \mathrm{diag}(u^k) K^{\odot (k + 1)} \mathrm{diag}(v^k)`
of Debiased Annealed Sinkhorn at step `k`. -/
def dasPlan (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ) (k : ℕ) :
    Matrix ι κ ℝ :=
  let next := dasState C r c η ηSeq (k + 1)
  of fun i j ↦ next.1 i * hadamardPow (gibbsKernel C η) (k + 1) i j * next.2 j
theorem dasPlan_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ηSeq : ℕ → ℝ) (k : ℕ) :
    dasPlan C r c η ηSeq k =
      let next := dasState C r c η ηSeq (k + 1)
      of fun i j ↦ next.1 i * hadamardPow (gibbsKernel C η) (k + 1) i j * next.2 j := by rfl
@[simp, grind =] theorem dasPlan_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (ηSeq : ℕ → ℝ) (k : ℕ) (i : ι) (j : κ) :
    dasPlan C r c η ηSeq k i j =
      (dasState C r c η ηSeq (k + 1)).1 i * hadamardPow (gibbsKernel C η) (k + 1) i j *
        (dasState C r c η ηSeq (k + 1)).2 j := by rfl

/-- At `k = 1` under `invLinearTemp η` (`0 < η`), the full Debiased Annealed Sinkhorn iterate
`(u^1, v^1, X^2)` agrees with standard Annealed Sinkhorn. -/
theorem das_one_eq_annealedSinkhorn (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {η : ℝ}
    (hη : 0 < η) :
    (dasState C r c η (invLinearTemp η) 2).1 = annealedSinkhornU C r c η 1 ∧
    (dasState C r c η (invLinearTemp η) 2).2 = annealedSinkhornV C r c η 1 ∧
    dasPlan C r c η (invLinearTemp η) 1 = annealedSinkhornPlan C r c η 1 := by
  have hu0 : (dasState C r c η (invLinearTemp η) 1).1 = annealedSinkhornU C r c η 0 := by
    ext i; simp [dasState, dasTheta_invLinearTemp_zero hη]
  have hv0 : (dasState C r c η (invLinearTemp η) 1).2 = annealedSinkhornVPrev C r c η 1 := by
    ext j; change c j / ∑ i, hadamardPow (gibbsKernel C η) 1 i j *
      (dasState C r c η (invLinearTemp η) 1).1 i = annealedSinkhornV C r c η 0 j
    simp only [annealedSinkhornV_apply, hu0]
  have hu1 : (dasState C r c η (invLinearTemp η) 2).1 = annealedSinkhornU C r c η 1 := by
    ext i; change dasRowUpdate C r η (invLinearTemp η) 1 (dasState C r c η (invLinearTemp η) 1).1
      (dasState C r c η (invLinearTemp η) 1).2 i = annealedSinkhornU C r c η 1 i
    simp [hv0, dasTheta_invLinearTemp_one hη]
  have hv1 : (dasState C r c η (invLinearTemp η) 2).2 = annealedSinkhornV C r c η 1 := by
    ext j; change c j / ∑ i, hadamardPow (gibbsKernel C η) 2 i j *
      (dasState C r c η (invLinearTemp η) 2).1 i = annealedSinkhornV C r c η 1 j
    simp only [annealedSinkhornV_apply, hu1]
  refine ⟨hu1, hv1, ?_⟩
  ext i j; rw [dasPlan_apply, annealedSinkhornPlan_apply, hu1, hv1]

end DebiasedAnnealedSinkhorn

end Papers.arxiv_2609_33814
