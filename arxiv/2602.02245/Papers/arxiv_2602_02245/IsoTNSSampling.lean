module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02245.IsoTNSDefs
public import Papers.arxiv_2602_02245.LinearAlgebra
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# Algorithms 3 and 4: 2D isoTNS Row Sampling, Full 2D Sampling, and Error Propagation

This module formalizes Section 3.1.1 (Algorithm 3: `alg:iso_row_sample`), Section 3.1.2
(Algorithm 4: `alg:iso_sample`), and Section 3.2 (truncation error propagation) of
`arXiv:2602.02245` (`main.tex`, lines 375–496 and 638–657):

- `RowMPS.qrShiftStep`: one left-to-right QR shift step (`eq:evaluate_A11`, `eq:A11_qr`,
  `eq:A21_bar`), producing a left-down isometric sampled site `U` and preserving right-canonical
  form and unit norm.
- `RowMPS.sampleRowPMF` and `RowMPS.sampledDownMPS`: Algorithm 3 (`alg:iso_row_sample`), proved
  to sample from the exact row marginal distribution `rowProb` and construct the exact normalized
  sampled row tensor network (`eq:2d_tns_Lsample`).
- `PEPSGrid.stackSamplePMF` and `PEPSGrid.isoSamplePMF`: Algorithm 4 (`alg:iso_sample`), proved
  to sample from the exact Born distribution `Cslib.Quantum.measure g.state hNorm` when MPO-MPS
  row contractions are exact.
- `PEPSGrid.stackState_sub_norm_sq`, `PEPSGrid.truncation_bornProb_l1_le`,
  `PEPSGrid.truncation_samplePMF_dist_le`, and `PEPSGrid.firstRow_marginal_exact_of_approx`:
  isometric propagation of MPO-MPS truncation error and exactness of the first-row marginal.
-/

open scoped BigOperators Matrix ComplexConjugate Cslib.Probability.PMF

public section

namespace Papers.arxiv_2602_02245

open DimVec

/-! ### Helper Lemmas -/

private theorem sum_leftDownIsometry_mulVec_norm_sq {b0 bL bR : ℕ}
    (U : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (hU : IsLeftDownIsometry U)
    (v : Fin bR → ℂ) :
    ∑ b₀ : Fin b0, ∑ l : Fin bL, ‖(U b₀ *ᵥ v) l‖ ^ 2 = ∑ r : Fin bR, ‖v r‖ ^ 2 := by
  have hre (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  simp_rw [hre]
  calc
    ∑ b₀ : Fin b0, ∑ l : Fin bL, (U b₀ *ᵥ v) l * star ((U b₀ *ᵥ v) l)
        = ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ r : Fin bR, ∑ r' : Fin bR,
            (v r * star (v r')) * (star (U b₀ l r') * U b₀ l r) := by
          refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [star_mul']
          ring
    _ = ∑ r : Fin bR, ∑ r' : Fin bR,
          (v r * star (v r')) * (∑ b₀ : Fin b0, ∑ l : Fin bL, star (U b₀ l r') * U b₀ l r) := by
          trans ∑ b₀ : Fin b0, ∑ r : Fin bR, ∑ r' : Fin bR,
              ∑ l : Fin bL, (v r * star (v r')) * (star (U b₀ l r') * U b₀ l r)
          · refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
            rw [Finset.mul_sum]
    _ = ∑ r : Fin bR, ∑ r' : Fin bR,
          (v r * star (v r')) * (if r' = r then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
          congr 1
          have h := congr_fun (congr_fun ((isLeftDownIsometry_iff U).mp hU) r') r
          simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply] using h
    _ = ∑ r : Fin bR, v r * star (v r) := by
          simp

private theorem rowProb_le_centerMarginal {d N b0 bL : ℕ} {bRest : DimVec N}
    (r : RowMPS d (.cons b0 bRest) bL) (hCanon : r.IsRightCanonical)
    (σ : Fin (N + 1) → Fin d) :
    r.rowProb σ ≤ r.centerMarginal (σ 0) := by
  rw [← r.firstMarginal_eq hCanon (σ 0)]
  have hσ : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hle := Finset.single_le_sum (f := fun σ' : Fin N → Fin d ↦ r.rowProb (Fin.cons (σ 0) σ'))
    (fun σ' _ ↦ r.rowProb_nonneg (Fin.cons (σ 0) σ')) (Finset.mem_univ (σ ∘ Fin.succ))
  simpa only [hσ] using hle

/-! ### Algorithm 3: Sampling a Single 2D isoTNS Row -/

namespace RowMPS

/-- First-site marginal distribution `PMF (Fin d)` of a unit-norm right-canonical `RowMPS`
(`eq:p11`, `eq:p21`, `alg:iso_row_sample`). -/
noncomputable def firstMarginalPMF {d N b0 bL : ℕ} {bRest : DimVec N}
    (r : RowMPS d (.cons b0 bRest) bL) (hCanon : r.IsRightCanonical) (hNorm : r.normSq = 1) :
    PMF (Fin d) :=
  PMF.ofFintype (fun σ₀ ↦ ENNReal.ofReal (r.centerMarginal σ₀)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ₀ _ ↦ r.centerMarginal_nonneg σ₀),
      ← r.normSq_eq_sum_centerMarginal hCanon, hNorm, ENNReal.ofReal_one]

/-- Exact mass of `firstMarginalPMF`. -/
theorem firstMarginalPMF_apply {d N b0 bL : ℕ} {bRest : DimVec N}
    (r : RowMPS d (.cons b0 bRest) bL) (hCanon : r.IsRightCanonical) (hNorm : r.normSq = 1)
    (σ₀ : Fin d) :
    r.firstMarginalPMF hCanon hNorm σ₀ = ENNReal.ofReal (r.centerMarginal σ₀) := by
  unfold firstMarginalPMF
  rfl

/-- Result of one left-to-right QR shift step in Algorithm 3 (`eq:evaluate_A11`, `eq:A11_qr`,
`eq:A21_bar`, lines 390–426). -/
structure RowQRStep {d N b0 b1 bL bR bR2 : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2) (s₀ : Fin d) where
  /-- Rank of the thin QR decomposition (`≤ min (bL * b0) bR`). -/
  rank : ℕ
  /-- Left-down isometric sampled site tensor `U : Fin b0 → Matrix (Fin bL) (Fin rank) ℂ`. -/
  U : Fin b0 → Matrix (Fin bL) (Fin rank) ℂ
  /-- Updated remaining row MPS with orthogonality center shifted right by one column. -/
  nextRow : RowMPS d (.cons b1 bRest) rank
  /-- `U` is left-down isometric (`∑ b₀, (U b₀)ᴴ * U b₀ = 1`). -/
  isLeftIso : IsLeftDownIsometry U
  /-- Exact preservation of evaluation up to the `1 / √p₀` conditioning factor. -/
  evalVec_eq : ∀ (σ' : Fin (N + 1) → Fin d) (b₀ : Fin b0) (bR' : BondIdx (.cons b1 bRest))
      (l : Fin bL),
      (U b₀ *ᵥ nextRow.evalVec σ' bR') l =
        ((1 / Real.sqrt ((RowMPS.cons head (.cons q1 tail)).centerMarginal s₀) : ℝ) : ℂ) *
          (RowMPS.cons head (.cons q1 tail)).evalVec (Fin.cons s₀ σ') (.cons b₀ bR') l
  /-- `nextRow` retains right-canonical form whenever `tail` is all-right-down-isometric. -/
  nextRow_isRightCanonical : tail.IsAllRightDownIsometric → nextRow.IsRightCanonical

/-- Execute one left-to-right QR shift step (`eq:A11_qr`, `eq:A21_bar`, Algorithm 3 lines 474–478)
after sampling spin `s₀`. -/
noncomputable def qrShiftStep {d N b0 b1 bL bR bR2 : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2) (s₀ : Fin d) :
    RowQRStep head q1 tail s₀ :=
  let c : ℂ := ((1 / Real.sqrt ((RowMPS.cons head (.cons q1 tail)).centerMarginal s₀) : ℝ) : ℂ)
  let M : Matrix (Fin bL × Fin b0) (Fin bR) ℂ :=
    Matrix.of fun p r ↦ c * head s₀ p.2 p.1 r
  let qr := thinQR M
  let U : Fin b0 → Matrix (Fin bL) (Fin qr.rank) ℂ :=
    fun b₀ ↦ Matrix.of fun l k ↦ qr.Q (l, b₀) k
  let nextHead : Fin d → Fin b1 → Matrix (Fin qr.rank) (Fin bR2) ℂ :=
    fun σ b₁ ↦ qr.R * q1 σ b₁
  { rank := qr.rank
    U := U
    nextRow := .cons nextHead tail
    isLeftIso := (isLeftDownIsometry_iff U).mpr <| by
      ext a c'
      have h := congr_fun (congr_fun qr.isometry a) c'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
      rw [Finset.sum_comm] at h
      simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
        Matrix.of_apply] using h
    evalVec_eq := fun σ' b₀ bR' l ↦ by
      match bR' with
      | .cons b₁ bRest' =>
        have hUR : U b₀ * qr.R = c • head s₀ b₀ := by
          ext i j
          have h := congr_fun (congr_fun qr.eq_mul (i, b₀)) j
          simpa only [Matrix.mul_apply, U, M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
            using h
        have h0 : (Fin.cons s₀ σ' : Fin (N + 2) → Fin d) 0 = s₀ := rfl
        have hcomp : ((Fin.cons s₀ σ' : Fin (N + 2) → Fin d) ∘ Fin.succ) = σ' := by
          funext i; simp
        have hnext : (RowMPS.cons nextHead tail).evalVec σ' (.cons b₁ bRest') =
            nextHead (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest' := by
          funext k
          exact evalVec_cons nextHead tail σ' b₁ bRest' k
        have hq1 : (RowMPS.cons q1 tail).evalVec σ' (.cons b₁ bRest') =
            q1 (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest' := by
          funext k
          exact evalVec_cons q1 tail σ' b₁ bRest' k
        calc
          (U b₀ *ᵥ (RowMPS.cons nextHead tail).evalVec σ' (.cons b₁ bRest')) l
              = ((U b₀ * qr.R) *ᵥ (q1 (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest')) l := by
                rw [hnext]
                simp only [nextHead, ← Matrix.mulVec_mulVec]
          _ = c * (head s₀ b₀ *ᵥ (q1 (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest')) l := by
                rw [hUR, Matrix.smul_mulVec]
                rfl
          _ = c * (RowMPS.cons head (.cons q1 tail)).evalVec (Fin.cons s₀ σ')
                (.cons b₀ (.cons b₁ bRest')) l := by
                rw [evalVec_cons, h0, hcomp, hq1]
    nextRow_isRightCanonical := fun hTail ↦ (isRightCanonical_cons nextHead tail).mpr hTail }

/-- Conditioning by `qrShiftStep` divides `rowProb` by the sampled first-site marginal `p₀`. -/
theorem qrShiftStep_rowProb {d N b0 b1 bL bR bR2 : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2) (s₀ : Fin d)
    (hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal s₀)
    (σ' : Fin (N + 1) → Fin d) :
    (qrShiftStep head q1 tail s₀).nextRow.rowProb σ' =
      (RowMPS.cons head (.cons q1 tail)).rowProb (Fin.cons s₀ σ') /
        (RowMPS.cons head (.cons q1 tail)).centerMarginal s₀ := by
  set step := qrShiftStep head q1 tail s₀
  set p₀ := (RowMPS.cons head (.cons q1 tail)).centerMarginal s₀
  have hsqrt_sq : (1 / Real.sqrt p₀) ^ 2 = 1 / p₀ := by
    rw [div_pow, one_pow, Real.sq_sqrt hp.le]
  calc
    step.nextRow.rowProb σ'
        = ∑ bR' : BondIdx (.cons b1 bRest), ∑ b₀ : Fin b0, ∑ l : Fin bL,
            ‖(step.U b₀ *ᵥ step.nextRow.evalVec σ' bR') l‖ ^ 2 := by
          rw [rowProb_eq]
          refine Finset.sum_congr rfl fun bR' _ ↦ ?_
          exact (sum_leftDownIsometry_mulVec_norm_sq step.U step.isLeftIso
            (step.nextRow.evalVec σ' bR')).symm
    _ = ∑ b₀ : Fin b0, ∑ bR' : BondIdx (.cons b1 bRest), ∑ l : Fin bL,
          (1 / p₀) * ‖(RowMPS.cons head (.cons q1 tail)).evalVec (Fin.cons s₀ σ')
            (.cons b₀ bR') l‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun bR' _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          rw [step.evalVec_eq σ' b₀ bR' l, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, hsqrt_sq]
    _ = (RowMPS.cons head (.cons q1 tail)).rowProb (Fin.cons s₀ σ') / p₀ := by
          rw [rowProb_eq, sum_bondIdx_cons, Finset.sum_div]
          refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun bR' _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- `qrShiftStep` preserves unit Frobenius norm of the remaining row (`normSq = 1`). -/
theorem qrShiftStep_normSq {d N b0 b1 bL bR bR2 : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2) (s₀ : Fin d)
    (hCanon : (RowMPS.cons head (.cons q1 tail)).IsRightCanonical)
    (hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal s₀) :
    (qrShiftStep head q1 tail s₀).nextRow.normSq = 1 := by
  rw [normSq_eq_sum_rowProb]
  simp_rw [qrShiftStep_rowProb head q1 tail s₀ hp]
  rw [← Finset.sum_div, (RowMPS.cons head (.cons q1 tail)).firstMarginal_eq hCanon s₀,
    div_self hp.ne']

/-- **Algorithm 3 (`alg:iso_row_sample`, lines 460–479)**: sample a row configuration
`σ : Fin (N + 1) → Fin d` left-to-right from a unit-norm right-canonical `RowMPS` by alternating
center-marginal sampling (`eq:p11`, `eq:p21`) and thin-QR shifts (`eq:A11_qr`, `eq:A21_bar`). -/
noncomputable def sampleRowPMF {d : ℕ} :
    ∀ {N b0 bL : ℕ} {bRest : DimVec N} (r : RowMPS d (.cons b0 bRest) bL),
      r.IsRightCanonical → r.normSq = 1 → PMF (Fin (N + 1) → Fin d)
  | 0, _, _, .nil, .cons head .nil, hCanon, hNorm =>
    ((RowMPS.cons head .nil).firstMarginalPMF hCanon hNorm).map (fun σ₀ _ ↦ σ₀)
  | _ + 1, _, _, .cons _ _, .cons head (.cons q1 tail), hCanon, hNorm =>
    have hTail : tail.IsAllRightDownIsometric :=
      ((isAllRightDownIsometric_cons q1 tail).mp ((isRightCanonical_cons _ _).mp hCanon)).2
    ((RowMPS.cons head (.cons q1 tail)).firstMarginalPMF hCanon hNorm).bind fun σ₀ ↦
      if hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal σ₀ then
        let step := qrShiftStep head q1 tail σ₀
        (step.nextRow.sampleRowPMF (step.nextRow_isRightCanonical hTail)
          (qrShiftStep_normSq head q1 tail σ₀ hCanon hp)).map (Fin.cons σ₀)
      else
        PMF.pure (Fin.cons σ₀ (fun _ ↦ σ₀))

/-- **Algorithm 3 output row tensor network (`eq:2d_tns_Lsample`, line 440)**: given a sampled row
configuration `σ`, return the normalized sampled `DownMPS` whose sites `0, …, N - 1` are the
left-down isometric `U` factors from the QR shifts and whose rightmost site is the normalized
residual center tensor `B_L^{s_L} / √p_L`. -/
noncomputable def sampledDownMPS {d : ℕ} :
    ∀ {N b0 bL : ℕ} {bRest : DimVec N},
      RowMPS d (.cons b0 bRest) bL → (Fin (N + 1) → Fin d) → DownMPS (.cons b0 bRest) bL
  | 0, _, _, .nil, .cons head .nil, σ =>
    let p₀ := (RowMPS.cons head .nil).centerMarginal (σ 0)
    if 0 < p₀ then
      .cons (fun b₀ ↦ ((1 / Real.sqrt p₀ : ℝ) : ℂ) • head (σ 0) b₀) .nil
    else
      .cons (fun _ ↦ 0) .nil
  | _ + 1, _, _, .cons _ _, .cons head (.cons q1 tail), σ =>
    let p₀ := (RowMPS.cons head (.cons q1 tail)).centerMarginal (σ 0)
    if 0 < p₀ then
      let step := qrShiftStep head q1 tail (σ 0)
      .cons step.U (step.nextRow.sampledDownMPS (σ ∘ Fin.succ))
    else
      .cons (fun _ ↦ 0) (DownMPS.zeroOf _)

/-- **Exactness of Algorithm 3 (`alg:iso_row_sample`)**: the row sampling PMF assigns exact
marginal probability `ENNReal.ofReal (r.rowProb σ)` to every row configuration `σ`. -/
theorem sampleRowPMF_apply {d : ℕ} :
    ∀ {N b0 bL : ℕ} {bRest : DimVec N} (r : RowMPS d (.cons b0 bRest) bL)
      (hCanon : r.IsRightCanonical) (hNorm : r.normSq = 1) (σ : Fin (N + 1) → Fin d),
      r.sampleRowPMF hCanon hNorm σ = ENNReal.ofReal (r.rowProb σ)
  | 0, b0, bL, .nil, .cons head .nil, hCanon, hNorm, σ => by
    simp only [sampleRowPMF, PMF.map_apply]
    rw [tsum_eq_single (σ 0)]
    · have heq : (fun _ : Fin 1 ↦ σ 0) = σ := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [ite_eq_left heq.symm, firstMarginalPMF_apply]
      congr 1
      have hmarg := (RowMPS.cons head .nil).firstMarginal_eq hCanon (σ 0)
      rw [Fintype.sum_unique] at hmarg
      have hcons : Fin.cons (σ 0) (default : Fin 0 → Fin d) = σ := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcons] at hmarg
      exact hmarg.symm
    · intro a ha
      have hne : σ ≠ fun _ : Fin 1 ↦ a := fun h ↦ ha (congr_fun h 0).symm
      rw [ite_eq_right hne]
  | N + 1, b0, bL, .cons b1 bRest, .cons head (.cons q1 tail), hCanon, hNorm, σ => by
    have hTail : tail.IsAllRightDownIsometric :=
      ((isAllRightDownIsometric_cons q1 tail).mp ((isRightCanonical_cons _ _).mp hCanon)).2
    simp only [sampleRowPMF, PMF.bind_apply]
    rw [tsum_eq_single (σ 0)]
    · rw [firstMarginalPMF_apply]
      by_cases hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal (σ 0)
      · rw [dite_eq_left hp, PMF.map_apply, tsum_eq_single (σ ∘ Fin.succ)]
        · have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
            funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          rw [ite_eq_left hcons.symm,
            sampleRowPMF_apply _ _ _ (σ ∘ Fin.succ),
            qrShiftStep_rowProb head q1 tail (σ 0) hp (σ ∘ Fin.succ), hcons,
            ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
        · intro σ' hσ'
          have hne : σ ≠ Fin.cons (σ 0) σ' := fun h ↦ hσ' <| by
            funext i; exact (congr_fun h i.succ).symm
          rw [ite_eq_right hne]
      · have h0 : (RowMPS.cons head (.cons q1 tail)).centerMarginal (σ 0) = 0 :=
          le_antisymm (not_lt.mp hp)
            ((RowMPS.cons head (.cons q1 tail)).centerMarginal_nonneg (σ 0))
        have hr0 : (RowMPS.cons head (.cons q1 tail)).rowProb σ = 0 :=
          le_antisymm ((rowProb_le_centerMarginal _ hCanon σ).trans h0.le)
            ((RowMPS.cons head (.cons q1 tail)).rowProb_nonneg σ)
        rw [dite_eq_right hp, h0, hr0, ENNReal.ofReal_zero, zero_mul]
    · intro a ha
      have hzero :
          (if hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal a then
              ((qrShiftStep head q1 tail a).nextRow.sampleRowPMF
                ((qrShiftStep head q1 tail a).nextRow_isRightCanonical hTail)
                (qrShiftStep_normSq head q1 tail a hCanon hp)).map (Fin.cons a)
            else PMF.pure (Fin.cons a (fun _ ↦ a))) σ = 0 := by
        split_ifs with hp
        · rw [PMF.map_apply, tsum_eq_zero_iff]
          intro σ'
          have hne : σ ≠ Fin.cons a σ' := fun h ↦ ha (congr_fun h 0).symm
          rw [ite_eq_right hne]
        · rw [PMF.pure_apply]
          have hne : σ ≠ Fin.cons a (fun _ ↦ a) := fun h ↦ ha (congr_fun h 0).symm
          rw [ite_eq_right hne]
      rw [hzero, mul_zero]

/-- **Exact evaluation of Algorithm 3's output `DownMPS` (`eq:2d_tns_Lsample`)**: whenever
`0 < r.rowProb σ`, the contracted tensor network `r.sampledDownMPS σ` equals `r.evalVec σ`
divided by `√(r.rowProb σ)`. -/
theorem sampledDownMPS_evalVec {d : ℕ} :
    ∀ {N b0 bL : ℕ} {bRest : DimVec N} (r : RowMPS d (.cons b0 bRest) bL),
      r.IsRightCanonical → ∀ (σ : Fin (N + 1) → Fin d), 0 < r.rowProb σ →
      ∀ (b : BondIdx (.cons b0 bRest)) (l : Fin bL),
      (r.sampledDownMPS σ).evalVec b l =
        ((1 / Real.sqrt (r.rowProb σ) : ℝ) : ℂ) * r.evalVec σ b l
  | 0, b0, bL, .nil, .cons head .nil, hCanon, σ, hpos, .cons b₀ .nil, l => by
    have hmarg : (RowMPS.cons head .nil).centerMarginal (σ 0) =
        (RowMPS.cons head .nil).rowProb σ := by
      have hm := (RowMPS.cons head .nil).firstMarginal_eq hCanon (σ 0)
      rw [Fintype.sum_unique] at hm
      have hcons : Fin.cons (σ 0) (default : Fin 0 → Fin d) = σ := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcons] at hm
      exact hm.symm
    have hp : 0 < (RowMPS.cons head .nil).centerMarginal (σ 0) := hmarg.symm ▸ hpos
    simp only [sampledDownMPS, ite_eq_left hp, DownMPS.evalVec_cons, evalVec_cons]
    rw [hmarg]
    have hnil : (DownMPS.nil).evalVec .nil = (RowMPS.nil : RowMPS d .nil 1).evalVec
        (σ ∘ Fin.succ) .nil := by
      funext k
      rw [DownMPS.evalVec_nil, evalVec_nil]
    rw [hnil, Matrix.smul_mulVec]
    rfl
  | N + 1, b0, bL, .cons b1 bRest, .cons head (.cons q1 tail), hCanon, σ, hpos,
      .cons b₀ bR', l => by
    have hTail : tail.IsAllRightDownIsometric :=
      ((isAllRightDownIsometric_cons q1 tail).mp ((isRightCanonical_cons _ _).mp hCanon)).2
    have hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal (σ 0) :=
      lt_of_lt_of_le hpos (rowProb_le_centerMarginal _ hCanon σ)
    have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hnext_prob :
        (qrShiftStep head q1 tail (σ 0)).nextRow.rowProb (σ ∘ Fin.succ) =
          (RowMPS.cons head (.cons q1 tail)).rowProb σ /
            (RowMPS.cons head (.cons q1 tail)).centerMarginal (σ 0) := by
      rw [qrShiftStep_rowProb head q1 tail (σ 0) hp (σ ∘ Fin.succ), hcons]
    have hnext_pos : 0 < (qrShiftStep head q1 tail (σ 0)).nextRow.rowProb (σ ∘ Fin.succ) := by
      rw [hnext_prob]; exact div_pos hpos hp
    have hih :
        ((qrShiftStep head q1 tail (σ 0)).nextRow.sampledDownMPS (σ ∘ Fin.succ)).evalVec bR' =
          ((1 / Real.sqrt ((qrShiftStep head q1 tail (σ 0)).nextRow.rowProb (σ ∘ Fin.succ)) : ℝ) :
            ℂ) • (qrShiftStep head q1 tail (σ 0)).nextRow.evalVec (σ ∘ Fin.succ) bR' := by
      funext k
      exact sampledDownMPS_evalVec (qrShiftStep head q1 tail (σ 0)).nextRow
        ((qrShiftStep head q1 tail (σ 0)).nextRow_isRightCanonical hTail)
        (σ ∘ Fin.succ) hnext_pos bR' k
    simp only [sampledDownMPS, ite_eq_left hp, DownMPS.evalVec_cons]
    rw [hih, Matrix.mulVec_smul]
    change ((1 / Real.sqrt ((qrShiftStep head q1 tail (σ 0)).nextRow.rowProb (σ ∘ Fin.succ)) : ℝ) :
        ℂ) * ((qrShiftStep head q1 tail (σ 0)).U b₀ *ᵥ
          (qrShiftStep head q1 tail (σ 0)).nextRow.evalVec (σ ∘ Fin.succ) bR') l = _
    rw [(qrShiftStep head q1 tail (σ 0)).evalVec_eq (σ ∘ Fin.succ) b₀ bR' l, hcons, ← mul_assoc,
      hnext_prob]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, ← Real.sqrt_mul (div_nonneg hpos.le hp.le),
      div_mul_cancel₀ _ hp.ne']

/-- For a closed (`bL = 1`) right-canonical `RowMPS`, the sampled `DownMPS` has unit Frobenius
norm whenever `0 < r.rowProb σ`. -/
theorem sampledDownMPS_normSq {d N b0 : ℕ} {bRest : DimVec N}
    (r : RowMPS d (.cons b0 bRest) 1) (hCanon : r.IsRightCanonical)
    (σ : Fin (N + 1) → Fin d) (hpos : 0 < r.rowProb σ) :
    ∑ b : BondIdx (.cons b0 bRest), ‖(r.sampledDownMPS σ).eval b‖ ^ 2 = 1 := by
  have hsqrt_sq : (1 / Real.sqrt (r.rowProb σ)) ^ 2 = 1 / r.rowProb σ := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  calc
    ∑ b : BondIdx (.cons b0 bRest), ‖(r.sampledDownMPS σ).eval b‖ ^ 2
        = ∑ b : BondIdx (.cons b0 bRest), (1 / r.rowProb σ) * ‖r.evalVec σ b 0‖ ^ 2 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [DownMPS.eval_eq, sampledDownMPS_evalVec r hCanon σ hpos b 0, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, hsqrt_sq]
    _ = (1 / r.rowProb σ) * r.rowProb σ := by
          rw [← Finset.mul_sum, rowProb_eq]
          simp
    _ = 1 := one_div_mul_cancel hpos.ne'

/-- Predicate asserting that every site strictly to the left of the rightmost column of a
`DownMPS` is left-down isometric (`eq:2d_tns_Lsample`). -/
def DownMPS.IsLeftCanonical : ∀ {N b0 bL : ℕ} {bRest : DimVec N},
    DownMPS (.cons b0 bRest) bL → Prop
  | 0, _, _, .nil, .cons _ .nil => True
  | _ + 1, _, _, .cons _ _, .cons site tail =>
    IsLeftDownIsometry site ∧ DownMPS.IsLeftCanonical tail

/-- Whenever `0 < r.rowProb σ`, the sampled row tensor network `r.sampledDownMPS σ` is in
left-canonical form (every site `0, …, N - 1` is left-down isometric). -/
theorem sampledDownMPS_isLeftCanonical {d : ℕ} :
    ∀ {N b0 bL : ℕ} {bRest : DimVec N} (r : RowMPS d (.cons b0 bRest) bL),
      r.IsRightCanonical → ∀ (σ : Fin (N + 1) → Fin d), 0 < r.rowProb σ →
      DownMPS.IsLeftCanonical (r.sampledDownMPS σ)
  | 0, _, _, .nil, .cons head .nil, _, σ, _ => by
    simp only [sampledDownMPS]
    split_ifs <;> trivial
  | N + 1, _, _, .cons _ _, .cons head (.cons q1 tail), hCanon, σ, hpos => by
    have hTail : tail.IsAllRightDownIsometric :=
      ((isAllRightDownIsometric_cons q1 tail).mp ((isRightCanonical_cons _ _).mp hCanon)).2
    have hp : 0 < (RowMPS.cons head (.cons q1 tail)).centerMarginal (σ 0) :=
      lt_of_lt_of_le hpos (rowProb_le_centerMarginal _ hCanon σ)
    have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hnext_pos : 0 < (qrShiftStep head q1 tail (σ 0)).nextRow.rowProb (σ ∘ Fin.succ) := by
      rw [qrShiftStep_rowProb head q1 tail (σ 0) hp (σ ∘ Fin.succ), hcons]
      exact div_pos hpos hp
    simp only [sampledDownMPS, ite_eq_left hp]
    exact ⟨(qrShiftStep head q1 tail (σ 0)).isLeftIso,
      sampledDownMPS_isLeftCanonical _
        ((qrShiftStep head q1 tail (σ 0)).nextRow_isRightCanonical hTail)
        (σ ∘ Fin.succ) hnext_pos⟩

end RowMPS

/-! ### Algorithm 4: Full 2D isoTNS Sampling and Truncation Error Analysis -/

namespace PEPSGrid

/-- Amplitude of a hybrid `(M + 1) × (N + 1)` 2D tensor network formed by a top `RowMPS`
contracted vertically with an `M`-row `PEPSGrid`. -/
def stackEval {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (σ : Fin (M + 1) → Fin (N + 1) → Fin d) : ℂ :=
  ∑ b : BondIdx vMid, topRow.eval (σ 0) b * rest.evalVec (σ ∘ Fin.succ) b

/-- Formula for `stackEval`. -/
theorem stackEval_eq {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (σ : Fin (M + 1) → Fin (N + 1) → Fin d) :
    stackEval topRow rest σ =
      ∑ b : BondIdx vMid, topRow.eval (σ 0) b * rest.evalVec (σ ∘ Fin.succ) b := by rfl

/-- Quantum state vector `|Ψ⟩ ∈ ℂ^{d^{(M+1)(N+1)}}` of a hybrid `topRow + rest` stack. -/
noncomputable def stackState {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid) :
    EuclideanSpace ℂ (Fin (M + 1) → Fin (N + 1) → Fin d) :=
  WithLp.toLp 2 (stackEval topRow rest)

/-- Born probability `|stackEval topRow rest σ|²` of a configuration `σ`. -/
noncomputable def stackBornProb {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (σ : Fin (M + 1) → Fin (N + 1) → Fin d) : ℝ :=
  ‖stackEval topRow rest σ‖ ^ 2

/-- Formula for `stackBornProb`. -/
theorem stackBornProb_eq {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (σ : Fin (M + 1) → Fin (N + 1) → Fin d) :
    stackBornProb topRow rest σ = ‖stackEval topRow rest σ‖ ^ 2 := by rfl

/-- `stackBornProb` is nonnegative. -/
theorem stackBornProb_nonneg {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (σ : Fin (M + 1) → Fin (N + 1) → Fin d) :
    0 ≤ stackBornProb topRow rest σ :=
  sq_nonneg _

/-- For a closed `(M + 1) × (N + 1)` PEPS, `g.eval` equals `stackEval` of its top row converted via
`RowMPS.ofTopRowMPO` stacked on its remaining rows. -/
theorem eval_eq_stackEval {M N d : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPO d (DimVec.ones (N + 1)) vMid 1)
    (rest : PEPSGrid d (N + 1) M vMid)
    (σ : Fin (M + 1) → Fin (N + 1) → Fin d) :
    (PEPSGrid.cons topRow rest).eval σ =
      stackEval (RowMPS.ofTopRowMPO topRow) rest σ := by
  rw [eval_eq, evalVec_cons]
  unfold stackEval
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RowMPS.eval_eq, RowMPS.ofTopRowMPO_evalVec, RowMPO.eval_eq]

/-- **Isometric contraction of remaining rows**: if `rest.IsAllUpLeftIsometric`, summing
`stackBornProb` over rows `1, …, M` recovers the exact first-row marginal `topRow.rowProb σ₀`. -/
theorem stackEval_firstRow_marginal {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (hIso : rest.IsAllUpLeftIsometric) (σ₀ : Fin (N + 1) → Fin d) :
    ∑ σ' : Fin M → Fin (N + 1) → Fin d,
        stackBornProb topRow rest (Fin.cons σ₀ σ') =
      topRow.rowProb σ₀ := by
  have hre (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [topRow.rowProb_eq]
  simp only [stackBornProb, stackEval, Complex.ofReal_sum, Fin.sum_univ_one]
  simp_rw [hre]
  calc
    ∑ σ' : Fin M → Fin (N + 1) → Fin d,
        (∑ b : BondIdx vMid,
          topRow.eval ((Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) 0) b *
            rest.evalVec ((Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) ∘ Fin.succ) b) *
        star (∑ b' : BondIdx vMid,
          topRow.eval ((Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) 0) b' *
            rest.evalVec ((Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) ∘ Fin.succ) b')
        = ∑ σ' : Fin M → Fin (N + 1) → Fin d, ∑ b : BondIdx vMid, ∑ b' : BondIdx vMid,
            (topRow.eval σ₀ b * star (topRow.eval σ₀ b')) *
              (rest.evalVec σ' b * star (rest.evalVec σ' b')) := by
          refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          have h0 : (Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) 0 = σ₀ := rfl
          have hcomp :
              ((Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) ∘ Fin.succ) = σ' := by
            funext i; simp
          rw [h0, hcomp, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [star_mul']
          ring
    _ = ∑ b : BondIdx vMid, ∑ b' : BondIdx vMid,
          (topRow.eval σ₀ b * star (topRow.eval σ₀ b')) *
            (∑ σ' : Fin M → Fin (N + 1) → Fin d,
              rest.evalVec σ' b * star (rest.evalVec σ' b')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ b : BondIdx vMid, topRow.evalVec σ₀ b 0 * star (topRow.evalVec σ₀ b 0) := by
          simp_rw [rest.sum_evalVec_mul_star hIso]
          simp [RowMPS.eval_eq]

/-- Squared Euclidean norm of `stackState topRow rest` equals `topRow.normSq` whenever
`rest.IsAllUpLeftIsometric`. -/
theorem stackState_norm_sq {d N M : ℕ} {vMid : DimVec (N + 1)}
    (topRow : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (hIso : rest.IsAllUpLeftIsometric) :
    ‖stackState topRow rest‖ ^ 2 = topRow.normSq := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit := Fintype.sum_equiv
    (Fin.consEquiv (fun _ : Fin (M + 1) ↦ Fin (N + 1) → Fin d)).symm
    (fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦ ‖stackState topRow rest σ‖ ^ 2)
    (fun p : (Fin (N + 1) → Fin d) × (Fin M → Fin (N + 1) → Fin d) ↦
      stackBornProb topRow rest (Fin.cons p.1 p.2))
    (fun σ ↦ by
      simp only [Fin.consEquiv_symm_apply, stackState, stackBornProb, WithLp.ofLp_toLp]
      congr 2)
  rw [hsplit, Fintype.sum_prod_type]
  simp_rw [stackEval_firstRow_marginal topRow rest hIso]
  rw [topRow.normSq_eq_sum_rowProb]

/-- **Algorithm 4 (`alg:iso_sample`, lines 482–495)** on a hybrid stack `topRow + rest`:
sample row `0` via Algorithm 3 (`RowMPS.sampleRowPMF`), contract the resulting `DownMPS` with
the next row MPO and right-canonicalize via `RowMPS.contractAndCanonicalize`, and recurse. -/
noncomputable def stackSamplePMF {d N : ℕ} :
    ∀ {M b0 : ℕ} {bRest : DimVec N}
      (topRow : RowMPS d (.cons b0 bRest) 1)
      (rest : PEPSGrid d (N + 1) M (.cons b0 bRest)),
      topRow.IsRightCanonical → topRow.normSq = 1 → rest.IsAllUpLeftIsometric →
      PMF (Fin (M + 1) → Fin (N + 1) → Fin d)
  | 0, _, _, topRow, .nil, hCanon, hNorm, _ =>
    (topRow.sampleRowPMF hCanon hNorm).map (fun σ₀ _ ↦ σ₀)
  | _ + 1, _, _, topRow, .cons (vMid := .cons _ _) nextRowMPO tailGrid, hCanon, hNorm, hIso =>
    have hRowIso : nextRowMPO.IsAllUpLeftIsometric :=
      ((isAllUpLeftIsometric_cons nextRowMPO tailGrid).mp hIso).1
    have hTailIso : tailGrid.IsAllUpLeftIsometric :=
      ((isAllUpLeftIsometric_cons nextRowMPO tailGrid).mp hIso).2
    (topRow.sampleRowPMF hCanon hNorm).bind fun σ₀ ↦
      if hp : 0 < topRow.rowProb σ₀ then
        let nextRow := RowMPS.contractAndCanonicalize (topRow.sampledDownMPS σ₀) nextRowMPO
        have hnextNorm : nextRow.normSq = 1 :=
          RowMPS.contractAndCanonicalize_normSq (topRow.sampledDownMPS σ₀) nextRowMPO hRowIso
            (topRow.sampledDownMPS_normSq hCanon σ₀ hp)
        (stackSamplePMF nextRow tailGrid
          (RowMPS.contractAndCanonicalize_isRightCanonical _ _) hnextNorm hTailIso).map
          (Fin.cons σ₀)
      else
        PMF.pure (Fin.cons σ₀ (fun _ ↦ σ₀))

/-- Exact mass of `stackSamplePMF`: equals `ENNReal.ofReal (stackBornProb topRow rest σ)` for
every 2D spin configuration `σ`. -/
theorem stackSamplePMF_apply {d N : ℕ} :
    ∀ {M b0 : ℕ} {bRest : DimVec N}
      (topRow : RowMPS d (.cons b0 bRest) 1)
      (rest : PEPSGrid d (N + 1) M (.cons b0 bRest))
      (hCanon : topRow.IsRightCanonical) (hNorm : topRow.normSq = 1)
      (hIso : rest.IsAllUpLeftIsometric)
      (σ : Fin (M + 1) → Fin (N + 1) → Fin d),
      stackSamplePMF topRow rest hCanon hNorm hIso σ =
        ENNReal.ofReal (stackBornProb topRow rest σ)
  | 0, _, _, topRow, .nil, hCanon, hNorm, _, σ => by
    simp only [stackSamplePMF, PMF.map_apply]
    rw [tsum_eq_single (σ 0)]
    · have heq : (fun _ : Fin 1 ↦ σ 0) = σ := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [ite_eq_left heq.symm, topRow.sampleRowPMF_apply hCanon hNorm (σ 0)]
      congr 1
      have hmarg := stackEval_firstRow_marginal topRow .nil isAllUpLeftIsometric_nil (σ 0)
      rw [Fintype.sum_unique] at hmarg
      have hcons : Fin.cons (σ 0) (default : Fin 0 → Fin (N + 1) → Fin d) = σ := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcons] at hmarg
      exact hmarg.symm
    · intro a ha
      have hne : σ ≠ fun _ : Fin 1 ↦ a := fun h ↦ ha (congr_fun h 0).symm
      rw [ite_eq_right hne]
  | M + 1, b0, bRest, topRow, .cons (vMid := .cons b0' bRest') nextRowMPO tailGrid,
      hCanon, hNorm, hIso, σ => by
    have hRowIso : nextRowMPO.IsAllUpLeftIsometric :=
      ((isAllUpLeftIsometric_cons nextRowMPO tailGrid).mp hIso).1
    have hTailIso : tailGrid.IsAllUpLeftIsometric :=
      ((isAllUpLeftIsometric_cons nextRowMPO tailGrid).mp hIso).2
    simp only [stackSamplePMF, PMF.bind_apply]
    rw [tsum_eq_single (σ 0)]
    · rw [topRow.sampleRowPMF_apply hCanon hNorm (σ 0)]
      by_cases hp : 0 < topRow.rowProb (σ 0)
      · rw [dite_eq_left hp, PMF.map_apply, tsum_eq_single (σ ∘ Fin.succ)]
        · have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
            funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          rw [ite_eq_left hcons.symm]
          set nextRow := RowMPS.contractAndCanonicalize (topRow.sampledDownMPS (σ 0)) nextRowMPO
          rw [stackSamplePMF_apply nextRow tailGrid _ _ hTailIso (σ ∘ Fin.succ)]
          have hprob_eq :
              stackBornProb nextRow tailGrid (σ ∘ Fin.succ) =
                stackBornProb topRow (.cons nextRowMPO tailGrid) σ / topRow.rowProb (σ 0) := by
            have heval :
                stackEval nextRow tailGrid (σ ∘ Fin.succ) =
                  ((1 / Real.sqrt (topRow.rowProb (σ 0)) : ℝ) : ℂ) *
                    stackEval topRow (.cons nextRowMPO tailGrid) σ := by
              unfold stackEval
              calc
                ∑ b : BondIdx (.cons b0' bRest'),
                    nextRow.eval ((σ ∘ Fin.succ) 0) b *
                      tailGrid.evalVec ((σ ∘ Fin.succ) ∘ Fin.succ) b
                    = ∑ b : BondIdx (.cons b0' bRest'),
                        (∑ m : BondIdx (.cons b0 bRest),
                          (topRow.sampledDownMPS (σ 0)).eval m *
                            nextRowMPO.eval ((σ ∘ Fin.succ) 0) m b) *
                          tailGrid.evalVec ((σ ∘ Fin.succ) ∘ Fin.succ) b := by
                      refine Finset.sum_congr rfl fun b _ ↦ ?_
                      rw [RowMPS.contractAndCanonicalize_eval]
                _ = ∑ m : BondIdx (.cons b0 bRest),
                      (topRow.sampledDownMPS (σ 0)).eval m *
                        (∑ b : BondIdx (.cons b0' bRest'),
                          nextRowMPO.eval ((σ ∘ Fin.succ) 0) m b *
                            tailGrid.evalVec ((σ ∘ Fin.succ) ∘ Fin.succ) b) := by
                      simp_rw [Finset.sum_mul]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun m _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun b _ ↦ by ring
                _ = ((1 / Real.sqrt (topRow.rowProb (σ 0)) : ℝ) : ℂ) *
                      ∑ m : BondIdx (.cons b0 bRest),
                        topRow.eval (σ 0) m *
                          (PEPSGrid.cons nextRowMPO tailGrid).evalVec (σ ∘ Fin.succ) m := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun m _ ↦ ?_
                      rw [DownMPS.eval_eq,
                        topRow.sampledDownMPS_evalVec hCanon (σ 0) hp m 0,
                        evalVec_cons, RowMPS.eval_eq, mul_assoc]
            have hsqrt_sq :
                (1 / Real.sqrt (topRow.rowProb (σ 0))) ^ 2 = 1 / topRow.rowProb (σ 0) := by
              rw [div_pow, one_pow, Real.sq_sqrt hp.le]
            unfold stackBornProb
            rw [heval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsqrt_sq]
            ring
          rw [hprob_eq, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
        · intro σ' hσ'
          have hne : σ ≠ Fin.cons (σ 0) σ' := fun h ↦ hσ' <| by
            funext i; exact (congr_fun h i.succ).symm
          rw [ite_eq_right hne]
      · have h0 : topRow.rowProb (σ 0) = 0 :=
          le_antisymm (not_lt.mp hp) (topRow.rowProb_nonneg (σ 0))
        have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
          funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        have hbp0 : stackBornProb topRow (.cons nextRowMPO tailGrid) σ = 0 := by
          have hmarg := stackEval_firstRow_marginal topRow (.cons nextRowMPO tailGrid) hIso (σ 0)
          rw [h0] at hmarg
          have hle := Finset.single_le_sum
            (f := fun σ' ↦ stackBornProb topRow (.cons nextRowMPO tailGrid) (Fin.cons (σ 0) σ'))
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (σ ∘ Fin.succ))
          rw [hmarg, hcons] at hle
          exact le_antisymm hle (sq_nonneg _)
        rw [dite_eq_right hp, h0, hbp0, ENNReal.ofReal_zero, zero_mul]
    · intro a ha
      have hzero :
          (if hp : 0 < topRow.rowProb a then
              (stackSamplePMF (RowMPS.contractAndCanonicalize (topRow.sampledDownMPS a) nextRowMPO)
                tailGrid (RowMPS.contractAndCanonicalize_isRightCanonical _ _)
                (RowMPS.contractAndCanonicalize_normSq (topRow.sampledDownMPS a) nextRowMPO hRowIso
                  (topRow.sampledDownMPS_normSq hCanon a hp)) hTailIso).map (Fin.cons a)
            else PMF.pure (Fin.cons a (fun _ ↦ a))) σ = 0 := by
        split_ifs with hp
        · rw [PMF.map_apply, tsum_eq_zero_iff]
          intro σ'
          have hne : σ ≠ Fin.cons a σ' := fun h ↦ ha (congr_fun h 0).symm
          rw [ite_eq_right hne]
        · rw [PMF.pure_apply]
          have hne : σ ≠ Fin.cons a (fun _ ↦ a) := fun h ↦ ha (congr_fun h 0).symm
          rw [ite_eq_right hne]
      rw [hzero, mul_zero]

/-- **Algorithm 4 exact sampling theorem for a hybrid stack**: `stackSamplePMF` equals the
canonical quantum measurement distribution `Cslib.Quantum.measure (stackState topRow rest)`. -/
theorem stackSamplePMF_eq_measure {d N M b0 : ℕ} {bRest : DimVec N}
    (topRow : RowMPS d (.cons b0 bRest) 1)
    (rest : PEPSGrid d (N + 1) M (.cons b0 bRest))
    (hCanon : topRow.IsRightCanonical) (hNorm : topRow.normSq = 1)
    (hIso : rest.IsAllUpLeftIsometric) :
    stackSamplePMF topRow rest hCanon hNorm hIso =
      Cslib.Quantum.measure (stackState topRow rest) (by
        have hsq := stackState_norm_sq topRow rest hIso
        rw [hNorm] at hsq
        nlinarith [norm_nonneg (stackState topRow rest)]) := by
  ext σ
  rw [stackSamplePMF_apply, Cslib.Quantum.measure_apply]
  congr 1

/-- **Algorithm 4 (`alg:iso_sample`, lines 482–495)** on a closed `(M + 1) × (N + 1)` 2D isoTNS
`g : PEPS (M + 1) (N + 1) d` with orthogonality center at `(0, 0)` and unit norm `‖g.state‖ = 1`. -/
noncomputable def isoSamplePMF {M N d : ℕ} :
    (g : PEPS (M + 1) (N + 1) d) → g.IsIsoTNS → ‖g.state‖ = 1 →
      PMF (Fin (M + 1) → Fin (N + 1) → Fin d)
  | .cons (.cons head tail0) rest, hIso, hNorm =>
    let g : PEPS (M + 1) (N + 1) d := PEPSGrid.cons (.cons head tail0) rest
    have hPair := (isIsoTNS_cons head tail0 rest).mp hIso
    let topRow := RowMPS.ofTopRowMPO (.cons head tail0)
    have hCanon : topRow.IsRightCanonical :=
      RowMPS.ofTopRowMPO_isRightCanonical head tail0 hPair.1
    have hTopNorm : topRow.normSq = 1 := by
      have hst : stackState topRow rest = g.state := by
        ext σ
        rw [state_apply g σ]
        exact (eval_eq_stackEval (.cons head tail0) rest σ).symm
      have hsq := stackState_norm_sq topRow rest hPair.2
      rw [hst] at hsq
      have hNorm' : ‖g.state‖ = 1 := hNorm
      rw [hNorm', one_pow] at hsq
      exact hsq.symm
    stackSamplePMF topRow rest hCanon hTopNorm hPair.2

/-- **2D isoTNS Perfect Sampling Theorem (Algorithm 4, Section 3.1.2)**:
when MPO-MPS row contractions are exact, Algorithm 4 samples from the exact quantum Born
distribution `Cslib.Quantum.measure g.state hNorm` of any unit-norm 2D isoTNS `g`. -/
theorem isoSamplePMF_eq_measure {M N d : ℕ} :
    ∀ (g : PEPS (M + 1) (N + 1) d) (hIso : g.IsIsoTNS) (hNorm : ‖g.state‖ = 1),
      g.isoSamplePMF hIso hNorm = Cslib.Quantum.measure g.state hNorm
  | .cons (.cons head tail0) rest, hIso, hNorm => by
    let g' : PEPS (M + 1) (N + 1) d := PEPSGrid.cons (.cons head tail0) rest
    change stackSamplePMF (RowMPS.ofTopRowMPO (.cons head tail0)) rest _ _ _ =
      Cslib.Quantum.measure g'.state hNorm
    rw [stackSamplePMF_eq_measure]
    congr 1
    ext σ
    rw [state_apply g' σ]
    exact (eval_eq_stackEval (.cons head tail0) rest σ).symm

/-! ### Section 3.2: Isometric Truncation Error Propagation and First-Row Exactness -/

/-- Squared Frobenius distance between two `RowMPS` rows sharing the same down-bond dimensions. -/
noncomputable def rowFrobDistSq {d N : ℕ} {vMid : DimVec (N + 1)}
    (r1 r2 : RowMPS d vMid 1) : ℝ :=
  ∑ σ₀ : Fin (N + 1) → Fin d, ∑ b : BondIdx vMid, ‖r1.eval σ₀ b - r2.eval σ₀ b‖ ^ 2

/-- **Isometric error preservation (Section 3.2, `main.tex`, lines 638–647)**:
because every tensor in the remaining rows `rest` is an up-left isometry, the Euclidean state
error `‖stackState r1 rest - stackState r2 rest‖²` induced by replacing an exact row `r1` with a
truncated approximation `r2` equals the row Frobenius error `rowFrobDistSq r1 r2` exactly. -/
theorem stackState_sub_norm_sq {d N M : ℕ} {vMid : DimVec (N + 1)}
    (r1 r2 : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (hIso : rest.IsAllUpLeftIsometric) :
    ‖stackState r1 rest - stackState r2 rest‖ ^ 2 = rowFrobDistSq r1 r2 := by
  have hre (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit := Fintype.sum_equiv
    (Fin.consEquiv (fun _ : Fin (M + 1) ↦ Fin (N + 1) → Fin d)).symm
    (fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦ ‖(stackState r1 rest - stackState r2 rest) σ‖ ^ 2)
    (fun p : (Fin (N + 1) → Fin d) × (Fin M → Fin (N + 1) → Fin d) ↦
      ‖stackEval r1 rest (Fin.cons p.1 p.2) - stackEval r2 rest (Fin.cons p.1 p.2)‖ ^ 2)
    (fun σ ↦ by
      simp only [Fin.consEquiv_symm_apply, PiLp.sub_apply, stackState]
      congr 2)
  rw [hsplit, Fintype.sum_prod_type]
  apply Complex.ofReal_injective
  simp only [rowFrobDistSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
  simp_rw [hre]
  calc
    ∑ σ' : Fin M → Fin (N + 1) → Fin d,
        (stackEval r1 rest (Fin.cons σ₀ σ') - stackEval r2 rest (Fin.cons σ₀ σ')) *
          star (stackEval r1 rest (Fin.cons σ₀ σ') - stackEval r2 rest (Fin.cons σ₀ σ'))
        = ∑ σ' : Fin M → Fin (N + 1) → Fin d, ∑ b : BondIdx vMid, ∑ b' : BondIdx vMid,
            ((r1.eval σ₀ b - r2.eval σ₀ b) * star (r1.eval σ₀ b' - r2.eval σ₀ b')) *
              (rest.evalVec σ' b * star (rest.evalVec σ' b')) := by
          refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          have h0 : (Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) 0 = σ₀ := rfl
          have hcomp :
              ((Fin.cons σ₀ σ' : Fin (M + 1) → Fin (N + 1) → Fin d) ∘ Fin.succ) = σ' := by
            funext i; simp
          have hdiff :
              stackEval r1 rest (Fin.cons σ₀ σ') - stackEval r2 rest (Fin.cons σ₀ σ') =
                ∑ b : BondIdx vMid, (r1.eval σ₀ b - r2.eval σ₀ b) * rest.evalVec σ' b := by
            simp only [stackEval, h0, hcomp, ← Finset.sum_sub_distrib, ← sub_mul]
          rw [hdiff, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [star_mul']
          ring
    _ = ∑ b : BondIdx vMid, ∑ b' : BondIdx vMid,
          ((r1.eval σ₀ b - r2.eval σ₀ b) * star (r1.eval σ₀ b' - r2.eval σ₀ b')) *
            (∑ σ' : Fin M → Fin (N + 1) → Fin d,
              rest.evalVec σ' b * star (rest.evalVec σ' b')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ b : BondIdx vMid,
          (r1.eval σ₀ b - r2.eval σ₀ b) * star (r1.eval σ₀ b - r2.eval σ₀ b) := by
          simp_rw [rest.sum_evalVec_mul_star hIso]
          simp

/-- **Section 3.2 `ℓ₁` Born-probability truncation bound (`main.tex`, lines 638–647)**:
if two unit-norm rows `r1, r2` satisfy `rowFrobDistSq r1 r2 ≤ ε ^ 2` (`0 ≤ ε`) and `rest` is
all-up-left-isometric, then the `ℓ₁` distance between the resulting 2D Born distributions is at
most `2 * ε`. -/
theorem truncation_bornProb_l1_le {d N M : ℕ} {vMid : DimVec (N + 1)}
    (r1 r2 : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (hIso : rest.IsAllUpLeftIsometric)
    (hNorm1 : r1.normSq = 1) (hNorm2 : r2.normSq = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : rowFrobDistSq r1 r2 ≤ ε ^ 2) :
    ∑ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
        |stackBornProb r1 rest σ - stackBornProb r2 rest σ| ≤ 2 * ε := by
  have h1 : ‖stackState r1 rest‖ = 1 := by
    have hsq := stackState_norm_sq r1 rest hIso
    rw [hNorm1] at hsq
    nlinarith [norm_nonneg (stackState r1 rest)]
  have h2 : ‖stackState r2 rest‖ = 1 := by
    have hsq := stackState_norm_sq r2 rest hIso
    rw [hNorm2] at hsq
    nlinarith [norm_nonneg (stackState r2 rest)]
  have hsub : ‖stackState r2 rest - stackState r1 rest‖ ≤ ε := by
    rw [norm_sub_rev]
    have hsq := stackState_sub_norm_sq r1 r2 rest hIso
    nlinarith [norm_nonneg (stackState r1 rest - stackState r2 rest)]
  have hbound :
      ∑ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
          |‖(stackState r2 rest).ofLp σ‖ ^ 2 - ‖(stackState r1 rest).ofLp σ‖ ^ 2| ≤
        2 * ‖stackState r2 rest - stackState r1 rest‖ :=
    bornProb_l1_sub_le_of_unit h1 h2
  have hle :
      ∑ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
          |stackBornProb r1 rest σ - stackBornProb r2 rest σ| ≤
        2 * ‖stackState r2 rest - stackState r1 rest‖ := by
    simpa only [stackBornProb, stackState, WithLp.ofLp_toLp, abs_sub_comm] using hbound
  linarith

/-- **Section 3.2 unnormalized `ℓ₁` Born-probability truncation bound (`main.tex`, lines 645–647)**:
if `r1` has unit norm and an unnormalized truncated row `r2` satisfies `rowFrobDistSq r1 r2 ≤ ε²`,
then `∑ σ, |stackBornProb r1 rest σ - stackBornProb r2 rest σ| ≤ ε * (2 + ε)`. -/
theorem truncation_unnormalized_bornProb_l1_le {d N M : ℕ} {vMid : DimVec (N + 1)}
    (r1 r2 : RowMPS d vMid 1) (rest : PEPSGrid d (N + 1) M vMid)
    (hIso : rest.IsAllUpLeftIsometric) (hNorm1 : r1.normSq = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : rowFrobDistSq r1 r2 ≤ ε ^ 2) :
    ∑ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
        |stackBornProb r1 rest σ - stackBornProb r2 rest σ| ≤ ε * (2 + ε) := by
  have h1 : ‖stackState r1 rest‖ = 1 := by
    have hsq := stackState_norm_sq r1 rest hIso
    rw [hNorm1] at hsq
    nlinarith [norm_nonneg (stackState r1 rest)]
  have hsub : ‖stackState r2 rest - stackState r1 rest‖ ≤ ε := by
    rw [norm_sub_rev]
    have hsq := stackState_sub_norm_sq r1 r2 rest hIso
    nlinarith [norm_nonneg (stackState r1 rest - stackState r2 rest)]
  simpa only [stackBornProb, stackState, WithLp.ofLp_toLp, abs_sub_comm] using
    bornProb_l1_sub_le_of_eps h1 hsub

/-- **Section 3.2 total-variation distance truncation bound**: under the hypotheses of
`truncation_bornProb_l1_le`, the statistical distance between the two Algorithm-4 sampling PMFs
is at most `ε`. -/
theorem truncation_samplePMF_dist_le {d N M b0 : ℕ} {bRest : DimVec N}
    (r1 r2 : RowMPS d (.cons b0 bRest) 1) (rest : PEPSGrid d (N + 1) M (.cons b0 bRest))
    (hCanon1 : r1.IsRightCanonical) (hCanon2 : r2.IsRightCanonical)
    (hNorm1 : r1.normSq = 1) (hNorm2 : r2.normSq = 1)
    (hIso : rest.IsAllUpLeftIsometric)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : rowFrobDistSq r1 r2 ≤ ε ^ 2) :
    dist (stackSamplePMF r1 rest hCanon1 hNorm1 hIso)
      (stackSamplePMF r2 rest hCanon2 hNorm2 hIso) ≤ ε := by
  rw [stackSamplePMF_eq_measure, stackSamplePMF_eq_measure]
  have hsub : ‖stackState r2 rest - stackState r1 rest‖ ≤ ε := by
    rw [norm_sub_rev]
    have hsq := stackState_sub_norm_sq r1 r2 rest hIso
    nlinarith [norm_nonneg (stackState r1 rest - stackState r2 rest)]
  exact (measure_dist_le_norm_sub (T := stackState r1 rest) (T' := stackState r2 rest)
    (by
      have hsq := stackState_norm_sq r1 rest hIso
      rw [hNorm1] at hsq
      nlinarith [norm_nonneg (stackState r1 rest)])
    (by
      have hsq := stackState_norm_sq r2 rest hIso
      rw [hNorm2] at hsq
      nlinarith [norm_nonneg (stackState r2 rest)])).trans hsub

/-- **Exactness of the first-row marginal under arbitrary downstream approximations
(Section 3.1.2 & Section 3.2, `main.tex`, lines 486, 639–640)**:
if a 2D sampler samples row `0` via Algorithm 3 on the exact top row of a unit-norm 2D isoTNS `g`
and then samples rows `1, …, M` from ANY conditional distribution `approxTail σ₀` (e.g., via
truncated MPO-MPS compression), the marginal probability of row `0` is identically exact. -/
theorem firstRow_marginal_exact_of_approx {M N d b0 bR : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin 1 → Fin b0 → Matrix (Fin 1) (Fin bR) ℂ)
    (tail0 : RowMPO d (DimVec.ones N) bRest bR)
    (rest : PEPSGrid d (N + 1) M (.cons b0 bRest))
    (hIso : (PEPSGrid.cons (.cons head tail0) rest : PEPS (M + 1) (N + 1) d).IsIsoTNS)
    (hNorm : ‖(PEPSGrid.cons (.cons head tail0) rest : PEPS (M + 1) (N + 1) d).state‖ = 1)
    (approxTail : (Fin (N + 1) → Fin d) → PMF (Fin M → Fin (N + 1) → Fin d))
    (σ₀ : Fin (N + 1) → Fin d) :
    let g : PEPS (M + 1) (N + 1) d := PEPSGrid.cons (.cons head tail0) rest
    let topRow := RowMPS.ofTopRowMPO (.cons head tail0)
    have hPair := (isIsoTNS_cons head tail0 rest).mp hIso
    have hCanon : topRow.IsRightCanonical :=
      RowMPS.ofTopRowMPO_isRightCanonical head tail0 hPair.1
    have hTopNorm : topRow.normSq = 1 := by
      have hst : stackState topRow rest = g.state := by
        ext σ; rw [state_apply g σ]; exact (eval_eq_stackEval (.cons head tail0) rest σ).symm
      have hsq := stackState_norm_sq topRow rest hPair.2
      rw [hst, hNorm, one_pow] at hsq
      exact hsq.symm
    let approxPMF : PMF (Fin (M + 1) → Fin (N + 1) → Fin d) :=
      (topRow.sampleRowPMF hCanon hTopNorm).bind fun r₀ ↦
        (approxTail r₀).map (Fin.cons (α := fun _ ↦ Fin (N + 1) → Fin d) r₀)
    (approxPMF.map (fun σ ↦ σ 0)) σ₀ =
      ENNReal.ofReal (∑ σ' : Fin M → Fin (N + 1) → Fin d, g.bornProb (Fin.cons σ₀ σ')) := by
  dsimp only
  let g : PEPS (M + 1) (N + 1) d := PEPSGrid.cons (.cons head tail0) rest
  have hPair := (isIsoTNS_cons head tail0 rest).mp hIso
  set topRow := RowMPS.ofTopRowMPO (.cons head tail0)
  have hCanon : topRow.IsRightCanonical :=
    RowMPS.ofTopRowMPO_isRightCanonical head tail0 hPair.1
  have hTopNorm : topRow.normSq = 1 := by
    have hst : stackState topRow rest = g.state := by
      ext σ; rw [state_apply g σ]; exact (eval_eq_stackEval (.cons head tail0) rest σ).symm
    have hsq := stackState_norm_sq topRow rest hPair.2
    rw [hst, hNorm, one_pow] at hsq
    exact hsq.symm
  have hmap :
      ((topRow.sampleRowPMF hCanon hTopNorm).bind fun r₀ ↦
          (approxTail r₀).map (Fin.cons (α := fun _ ↦ Fin (N + 1) → Fin d) r₀)).map (fun σ ↦ σ 0) =
        topRow.sampleRowPMF hCanon hTopNorm := by
    rw [PMF.map_bind]
    have hconst : ∀ r₀ : Fin (N + 1) → Fin d,
        ((approxTail r₀).map (Fin.cons (α := fun _ ↦ Fin (N + 1) → Fin d) r₀)).map (fun σ ↦ σ 0) =
          PMF.pure r₀ := by
      intro r₀
      rw [PMF.map_comp]
      have hfun : ((fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦ σ 0) ∘
          Fin.cons (α := fun _ ↦ Fin (N + 1) → Fin d) r₀) = fun _ ↦ r₀ := rfl
      rw [hfun]
      ext x
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hx : x = r₀
      · subst hx
        simp only [ite_true]
        exact (approxTail x).tsum_coe
      · simp [hx]
    simp_rw [hconst, PMF.bind_pure]
  rw [hmap, topRow.sampleRowPMF_apply hCanon hTopNorm σ₀]
  congr 1
  rw [← stackEval_firstRow_marginal topRow rest hPair.2 σ₀]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [bornProb_eq g]
  unfold stackBornProb
  exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (eval_eq_stackEval (.cons head tail0) rest _).symm

end PEPSGrid

end Papers.arxiv_2602_02245

end
