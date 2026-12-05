module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jokubas Petkevicius, "Spectral Collapse
   Under Geometric Alignment of Extreme Events", arXiv:2606.25810,
   https://arxiv.org/abs/2606.25810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25810.DeterministicCollapse
public import Papers.arxiv_2606_25810.StochasticCollapse
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Examples of Spectral Collapse Under Geometric Alignment

This module formalizes the worked examples and joint non-vacuity witnesses from Section 8 of
J. Petkevicius, *"Spectral Collapse Under Geometric Alignment of Extreme Events"*
(`arXiv:2606.25810v1`), proved under standard Lean axioms.

## Main declarations

- **Single dominant jump (Section 8.1)**:
  `jumpMatrix_single_eq`, `weightedAlignmentLoss_single_self`,
  `single_dominant_jump_collapse`, `single_dominant_jump_witness`.
- **Multiple collinear jumps (Section 8.2)**:
  `jumpMatrix_collinear_eq`, `weightedAlignmentLoss_collinear_self`,
  `multiple_collinear_jumps_collapse`, `multiple_collinear_jumps_witness`.
- **Approximately aligned jumps with dominant magnitude (Section 8.3)**:
  `weightedAlignmentLoss_approxAligned_eq`, `approx_aligned_jumps_spectral_concentration`,
  `approx_aligned_jumps_collapse`, `approx_aligned_jumps_witness`.
- **Stochastic Poisson jumps with aligned directions (Section 8.4)**:
  `posSemidef_trace_mul_self_le_trace_sq`,
  `tendstoInMeasure_trace_mul_self_div_sq_of_trace_div`,
  `poissonMeasure_lintegral_nat`, `poissonMeasure_lintegral_sub_sq`,
  `tendstoInMeasure_poisson_div_rate`, `one_sub_inner_sq_le_norm_sub_sq`,
  `poisson_aligned_jumps_collapse`, `poisson_aligned_jumps_collapse_witness`.

## Source correspondence

- Section 8.1 (Single Dominant Jump): `jumpMatrix_single_eq`, `weightedAlignmentLoss_single_self`,
  `single_dominant_jump_collapse`, and `single_dominant_jump_witness`.
- Section 8.2 (Multiple Collinear Jumps): `jumpMatrix_collinear_eq`,
  `weightedAlignmentLoss_collinear_self`, `multiple_collinear_jumps_collapse`, and
  `multiple_collinear_jumps_witness`.
- Section 8.3 (Approximately Aligned Jumps with Dominant Magnitude):
  `weightedAlignmentLoss_approxAligned_eq`, `approx_aligned_jumps_spectral_concentration`,
  `approx_aligned_jumps_collapse`, and `approx_aligned_jumps_witness`.
- Section 8.4 (Stochastic Example: Poisson Jumps with Aligned Directions):
  `posSemidef_trace_mul_self_le_trace_sq`,
  `tendstoInMeasure_trace_mul_self_div_sq_of_trace_div`, `poissonMeasure_lintegral_nat`,
  `poissonMeasure_lintegral_sub_sq`, `tendstoInMeasure_poisson_div_rate`,
  `one_sub_inner_sq_le_norm_sub_sq`, `poisson_aligned_jumps_collapse`, and
  `poisson_aligned_jumps_collapse_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25810

open scoped Matrix NNReal ENNReal Topology InnerProductSpace Matrix.Norms.L2Operator

private lemma leadingEigenvalue_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (hd : 0 < d) :
    leadingEigenvalue hA hd = leadingEigenvalue hB hd :=
  congrFun (LinearMap.IsSymmetric.eigenvalues_congr
    (congrArg Matrix.toEuclideanLin hAB)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace) _

private lemma inv_nat_add_tendsto_zero (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + k : ℝ)) Filter.atTop (𝓝 0) := by
  have hat : Filter.Tendsto (fun n : ℕ ↦ (n + k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (k : ℝ)))
  exact tendsto_const_nhds.div_atTop hat

private lemma single_zero_inner_single_one {d : ℕ} (hd : 1 < d) :
    @inner ℝ _ _
      (EuclideanSpace.single (⟨0, lt_trans Nat.zero_lt_one hd⟩ : Fin d) (1 : ℝ))
      (EuclideanSpace.single (⟨1, hd⟩ : Fin d) (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [dotProduct]

private lemma isLittleO_of_div_tendsto_zero {f g : ℕ → ℝ}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < g n)
    (hdiv : Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (𝓝 0)) :
    f =o[Filter.atTop] g := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 hdiv
  filter_upwards [hpos] with n hn h0
  exact absurd h0 hn.ne'

/-! ### 1. Single Dominant Jump -/

section SingleDominantJump

/-- For a single jump (`m = 1`), `jumpMatrix 1 θ v` reduces to the rank-1 outer product
`θ 0 • Matrix.vecMulVec (v 0).ofLp (v 0).ofLp`. -/
theorem jumpMatrix_single_eq {d : ℕ} (θ : Fin 1 → ℝ)
    (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    jumpMatrix 1 θ v = θ 0 • Matrix.vecMulVec (v 0).ofLp (v 0).ofLp := by
  rw [jumpMatrix_def, Fin.sum_univ_one]

/-- For a single unit jump vector (`m = 1`, `‖v 0‖ = 1`), the weighted alignment loss along `v 0`
vanishes identically. -/
theorem weightedAlignmentLoss_single_self {d : ℕ} (θ : Fin 1 → ℝ)
    {v : Fin 1 → EuclideanSpace ℝ (Fin d)} (hv : ‖v 0‖ = 1) :
    weightedAlignmentLoss 1 θ v (v 0) = 0 := by
  rw [weightedAlignmentLoss_def, Fin.sum_univ_one, real_inner_self_eq_norm_sq, hv]
  ring

/-- **Single Dominant Jump Collapse**: when `Q n = B n + θ n • vecMulVec (v n) (v n)` with `B n`
positive semidefinite, `‖v n‖ = 1`, `0 ≤ θ n`, eventually `0 < θ n`, `tr(B n) = o(θ n)`, and
`tr(B n ^ 2) = o(θ n ^ 2)`, both `leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace → 1`
and `effectiveRank (Q n) → 1`. -/
theorem single_dominant_jump_collapse
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {θ : ℕ → ℝ} (hθ : ∀ n, 0 ≤ θ n) (hpos : ∀ᶠ n in Filter.atTop, 0 < θ n)
    {v : ∀ n, EuclideanSpace ℝ (Fin (d n))} (hv : ∀ n, ‖v n‖ = 1)
    (htrace : (fun n ↦ (B n).trace) =o[Filter.atTop] θ)
    (hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop] (fun n ↦ θ n ^ 2)) :
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + θ n • Matrix.vecMulVec (v n).ofLp (v n).ofLp
    let hQ : ∀ n, (Q n).PosSemidef :=
      fun n ↦ (hB n).add ((by simpa only [star_trivial] using
        Matrix.posSemidef_vecMulVec_self_star (v n).ofLp :
        (Matrix.vecMulVec (v n).ofLp (v n).ofLp).PosSemidef).smul (hθ n))
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
      Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro Q hQ
  let m : ℕ → ℕ := fun _ ↦ 1
  let θ' : ∀ n, Fin (m n) → ℝ := fun n _ ↦ θ n
  let v' : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)) := fun n _ ↦ v n
  have hv' : ∀ n k, ‖v' n k‖ = 1 := fun n _ ↦ hv n
  have hθ' : ∀ n k, 0 ≤ θ' n k := fun n _ ↦ hθ n
  have hsum_eq : ∀ n, (∑ k : Fin (m n), θ' n k) = θ n := fun n ↦ by simp [m, θ']
  have hpos' : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ' n k := by
    simp_rw [hsum_eq]
    exact hpos
  have halign' : ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ' n) (v' n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ' n k) := by
    refine ⟨v, hv, ?_⟩
    have hzero : (fun n ↦ weightedAlignmentLoss (m n) (θ' n) (v' n) (v n)) = fun _ ↦ 0 := by
      ext n
      exact weightedAlignmentLoss_single_self (θ' n) (hv n)
    rw [hzero]
    exact Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Filter.Eventually.of_forall fun n ↦ by
        simpa only [norm_zero] using mul_nonneg hc.le (norm_nonneg (∑ k : Fin (m n), θ' n k))
  have hJtr_eq : ∀ n, (jumpMatrix (m n) (θ' n) (v' n)).trace = θ n := fun n ↦ by
    rw [trace_jumpMatrix (θ' n) (hv' n), hsum_eq n]
  have htrace' : (fun n ↦ (B n).trace) =o[Filter.atTop]
      (fun n ↦ (jumpMatrix (m n) (θ' n) (v' n)).trace) := by
    simp_rw [hJtr_eq]
    exact htrace
  have hJlead_eq : ∀ n,
      leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ' n) (v' n)) (hd n) = θ n := by
    intro n
    have hle : leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ' n) (v' n)) (hd n) ≤ θ n :=
      (leadingEigenvalue_le_trace (posSemidef_jumpMatrix (hθ' n) (v' n)) (hd n)).trans_eq
        (hJtr_eq n)
    have hge : θ n ≤ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ' n) (v' n)) (hd n) := by
      have h := leadingEigenvalue_jumpMatrix_ge_of_unit (θ' n) (hv' n) (hv n) (hd n)
      have hloss : weightedAlignmentLoss (m n) (θ' n) (v' n) (v n) = 0 :=
        weightedAlignmentLoss_single_self (θ' n) (hv n)
      linarith [hJtr_eq n]
    exact le_antisymm hle hge
  have hmoment' : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ' n) (v' n)) (hd n) ^ 2) := by
    simp_rw [hJlead_eq]
    exact hmoment
  obtain ⟨hcoll, herank⟩ :=
    spectral_collapse_under_aligned_jumps hd hB hv' hθ' hpos' halign' htrace' hmoment'
  have hQeq : ∀ n, Q n = B n + jumpMatrix (m n) (θ' n) (v' n) := fun n ↦
    congrArg (B n + ·) (jumpMatrix_single_eq (θ' n) (v' n)).symm
  refine ⟨hcoll.congr fun n ↦ ?_, herank.congr fun n ↦ ?_⟩
  · have hlead : leadingEigenvalue ((hB n).add (posSemidef_jumpMatrix (hθ' n) (v' n))).isHermitian
        (hd n) = leadingEigenvalue (hQ n).isHermitian (hd n) :=
      leadingEigenvalue_congr (hQeq n).symm _ _ (hd n)
    have htr : (B n + jumpMatrix (m n) (θ' n) (v' n)).trace = (Q n).trace :=
      congrArg Matrix.trace (hQeq n).symm
    rw [hlead, htr]
  · rw [hQeq n]

/-- Joint non-vacuity witness for `single_dominant_jump_collapse` with `d n = n + 2`,
`B n = 1`, `θ n = (n + 2 : ℝ) ^ 2`, and `v n = EuclideanSpace.single ⟨0, ...⟩ 1`. -/
theorem single_dominant_jump_witness :
    let d : ℕ → ℕ := fun n ↦ n + 2
    let hd : ∀ n, 0 < d n := fun n ↦ Nat.succ_pos (n + 1)
    let B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    let θ : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) ^ 2
    let v : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ EuclideanSpace.single ⟨0, hd n⟩ (1 : ℝ)
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + θ n • Matrix.vecMulVec (v n).ofLp (v n).ofLp
    (∀ n, (B n).PosSemidef) ∧
      (∀ n, 0 ≤ θ n) ∧
      (∀ᶠ n in Filter.atTop, 0 < θ n) ∧
      (∀ n, ‖v n‖ = 1) ∧
      ((fun n ↦ (B n).trace) =o[Filter.atTop] θ) ∧
      ((fun n ↦ (B n * B n).trace) =o[Filter.atTop] (fun n ↦ θ n ^ 2)) ∧
      ∃ hQ : ∀ n, (Q n).PosSemidef,
        Filter.Tendsto (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
          Filter.atTop (𝓝 1) ∧
        Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro d hd B θ v Q
  have hB : ∀ n, (B n).PosSemidef := fun n ↦ Matrix.PosSemidef.one
  have hθ : ∀ n, 0 ≤ θ n := fun n ↦ sq_nonneg _
  have hpos : ∀ᶠ n in Filter.atTop, 0 < θ n :=
    Filter.Eventually.of_forall fun n ↦ by positivity
  have hv : ∀ n, ‖v n‖ = 1 := fun n ↦ by simp [v]
  have hBtr : ∀ n, (B n).trace = (n + 2 : ℝ) := fun n ↦ by simp [B, d]
  have hBBtr : ∀ n, (B n * B n).trace = (n + 2 : ℝ) := fun n ↦ by simp [B, d]
  have hinv1 : Filter.Tendsto (fun n ↦ (B n).trace / θ n) Filter.atTop (𝓝 0) := by
    refine (inv_nat_add_tendsto_zero 2).congr fun n ↦ ?_
    rw [hBtr n]
    have hne : (n + 2 : ℝ) ≠ 0 := by positivity
    simp only [θ, Nat.cast_ofNat]
    field_simp [hne]
  have htrace : (fun n ↦ (B n).trace) =o[Filter.atTop] θ :=
    isLittleO_of_div_tendsto_zero hpos hinv1
  have hinv2 : Filter.Tendsto (fun n ↦ (B n * B n).trace / θ n ^ 2) Filter.atTop (𝓝 0) := by
    have hp : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n + 2 : ℝ)) ^ 3) Filter.atTop (𝓝 0) := by
      simpa using (inv_nat_add_tendsto_zero 2).pow 3
    refine hp.congr fun n ↦ ?_
    rw [hBBtr n]
    have hne : (n + 2 : ℝ) ≠ 0 := by positivity
    simp only [θ]
    field_simp [hne]
  have hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop] (fun n ↦ θ n ^ 2) :=
    isLittleO_of_div_tendsto_zero (hpos.mono fun _ hn ↦ sq_pos_of_pos hn) hinv2
  have hQ : ∀ n, (Q n).PosSemidef :=
    fun n ↦ (hB n).add ((by simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (v n).ofLp :
      (Matrix.vecMulVec (v n).ofLp (v n).ofLp).PosSemidef).smul (hθ n))
  obtain ⟨hcoll, herank⟩ := single_dominant_jump_collapse hd hB hθ hpos hv htrace hmoment
  exact ⟨hB, hθ, hpos, hv, htrace, hmoment, hQ, hcoll, herank⟩

end SingleDominantJump

/-! ### 2. Multiple Collinear Jumps -/

section MultipleCollinearJumps

/-- When all jump directions coincide (`∀ k, v k = w`), `jumpMatrix m θ v` simplifies to the
rank-1 outer product `(∑ k, θ k) • Matrix.vecMulVec w.ofLp w.ofLp`. -/
theorem jumpMatrix_collinear_eq {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k : Fin m, v k = w) :
    jumpMatrix m θ v = (∑ k : Fin m, θ k) • Matrix.vecMulVec w.ofLp w.ofLp := by
  rw [jumpMatrix_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hv k]

/-- When all jump directions coincide with a unit vector `w`, the weighted alignment loss along `w`
is identically `0`. -/
theorem weightedAlignmentLoss_collinear_self {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k : Fin m, v k = w) (hw : ‖w‖ = 1) :
    weightedAlignmentLoss m θ v w = 0 := by
  rw [weightedAlignmentLoss_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hv k, real_inner_self_eq_norm_sq, hw]
  ring

/-- **Multiple Collinear Jumps Collapse**: when all jump directions at step `n` coincide with a
unit vector `w n` (`‖w n‖ = 1`), `0 ≤ θ n k`, eventually `0 < ∑ k, θ n k`,
`tr(B n) = o(∑ k, θ n k)`, and `tr(B n ^ 2) = o((∑ k, θ n k) ^ 2)`, both
`leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace → 1` and `effectiveRank (Q n) → 1`. -/
theorem multiple_collinear_jumps_collapse
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ} (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    {w : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, v n k = w n) (hw : ∀ n, ‖w n‖ = 1)
    (htrace : (fun n ↦ (B n).trace) =o[Filter.atTop] (fun n ↦ ∑ k : Fin (m n), θ n k))
    (hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ (∑ k : Fin (m n), θ n k) ^ 2)) :
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + jumpMatrix (m n) (θ n) (v n)
    let hQ : ∀ n, (Q n).PosSemidef :=
      fun n ↦ (hB n).add (posSemidef_jumpMatrix (hθ n) (v n))
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
      Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro Q hQ
  let Θ : ℕ → ℝ := fun n ↦ ∑ k : Fin (m n), θ n k
  have hΘ : ∀ n, 0 ≤ Θ n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hθ n k
  obtain ⟨hcoll, herank⟩ := single_dominant_jump_collapse hd hB hΘ hpos hw htrace hmoment
  have hQeq : ∀ n, Q n = B n + Θ n • Matrix.vecMulVec (w n).ofLp (w n).ofLp := fun n ↦
    congrArg (B n + ·) (jumpMatrix_collinear_eq (m n) (θ n) (hv n))
  refine ⟨hcoll.congr fun n ↦ ?_, herank.congr fun n ↦ ?_⟩
  · have hlead : leadingEigenvalue
        ((hB n).add ((by simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (w n).ofLp :
          (Matrix.vecMulVec (w n).ofLp (w n).ofLp).PosSemidef).smul (hΘ n))).isHermitian
        (hd n) = leadingEigenvalue (hQ n).isHermitian (hd n) :=
      leadingEigenvalue_congr (hQeq n).symm _ _ (hd n)
    have htr : (B n + Θ n • Matrix.vecMulVec (w n).ofLp (w n).ofLp).trace = (Q n).trace :=
      congrArg Matrix.trace (hQeq n).symm
    rw [hlead, htr]
  · rw [hQeq n]

/-- Joint non-vacuity witness for `multiple_collinear_jumps_collapse` with `d n = n + 2`,
`m n = n + 2`, `θ n k = (n + 2 : ℝ)`, `w n = EuclideanSpace.single ⟨0, ...⟩ 1`, and `B n = 1`. -/
theorem multiple_collinear_jumps_witness :
    let d : ℕ → ℕ := fun n ↦ n + 2
    let hd : ∀ n, 0 < d n := fun n ↦ Nat.succ_pos (n + 1)
    let m : ℕ → ℕ := fun n ↦ n + 2
    let θ : ∀ n, Fin (m n) → ℝ := fun n _ ↦ (n + 2 : ℝ)
    let w : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ EuclideanSpace.single ⟨0, hd n⟩ (1 : ℝ)
    let v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)) := fun n _ ↦ w n
    let B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + jumpMatrix (m n) (θ n) (v n)
    (∀ n, (B n).PosSemidef) ∧
      (∀ n k, 0 ≤ θ n k) ∧
      (∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k) ∧
      (∀ n k, v n k = w n) ∧
      (∀ n, ‖w n‖ = 1) ∧
      ((fun n ↦ (B n).trace) =o[Filter.atTop] (fun n ↦ ∑ k : Fin (m n), θ n k)) ∧
      ((fun n ↦ (B n * B n).trace) =o[Filter.atTop]
        (fun n ↦ (∑ k : Fin (m n), θ n k) ^ 2)) ∧
      ∃ hQ : ∀ n, (Q n).PosSemidef,
        Filter.Tendsto (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
          Filter.atTop (𝓝 1) ∧
        Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro d hd m θ w v B Q
  have hB : ∀ n, (B n).PosSemidef := fun n ↦ Matrix.PosSemidef.one
  have hθ : ∀ n k, 0 ≤ θ n k := fun n _ ↦ by positivity
  have hsum_eq : ∀ n, (∑ k : Fin (m n), θ n k) = (n + 2 : ℝ) ^ 2 := fun n ↦ by
    simp [m, θ]
    ring
  have hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k :=
    Filter.Eventually.of_forall fun n ↦ by rw [hsum_eq n]; positivity
  have hv : ∀ n k, v n k = w n := fun _ _ ↦ rfl
  have hw : ∀ n, ‖w n‖ = 1 := fun n ↦ by simp [w]
  have hBtr : ∀ n, (B n).trace = (n + 2 : ℝ) := fun n ↦ by simp [B, d]
  have hBBtr : ∀ n, (B n * B n).trace = (n + 2 : ℝ) := fun n ↦ by simp [B, d]
  have hinv1 : Filter.Tendsto
      (fun n ↦ (B n).trace / ∑ k : Fin (m n), θ n k) Filter.atTop (𝓝 0) := by
    refine (inv_nat_add_tendsto_zero 2).congr fun n ↦ ?_
    rw [hBtr n, hsum_eq n]
    have hne : (n + 2 : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_ofNat]
    field_simp [hne]
  have htrace : (fun n ↦ (B n).trace) =o[Filter.atTop] (fun n ↦ ∑ k : Fin (m n), θ n k) :=
    isLittleO_of_div_tendsto_zero hpos hinv1
  have hinv2 : Filter.Tendsto
      (fun n ↦ (B n * B n).trace / (∑ k : Fin (m n), θ n k) ^ 2) Filter.atTop (𝓝 0) := by
    have hp : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n + 2 : ℝ)) ^ 3) Filter.atTop (𝓝 0) := by
      simpa using (inv_nat_add_tendsto_zero 2).pow 3
    refine hp.congr fun n ↦ ?_
    rw [hBBtr n, hsum_eq n]
    have hne : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ (∑ k : Fin (m n), θ n k) ^ 2) :=
    isLittleO_of_div_tendsto_zero (hpos.mono fun _ hn ↦ sq_pos_of_pos hn) hinv2
  have hQ : ∀ n, (Q n).PosSemidef := fun n ↦ (hB n).add (posSemidef_jumpMatrix (hθ n) (v n))
  obtain ⟨hcoll, herank⟩ :=
    multiple_collinear_jumps_collapse hd hB hθ hpos hv hw htrace hmoment
  exact ⟨hB, hθ, hpos, hv, hw, htrace, hmoment, hQ, hcoll, herank⟩

end MultipleCollinearJumps

/-! ### 3. Approximately Aligned Jumps with Dominant Magnitude -/

section ApproximatelyAlignedJumps

/-- For orthonormal vectors `e₀, e₁`, taking `m = r + 1`, `θ = Fin.cases 1 ε`, and
`v = Fin.cases e₀ (fun k ↦ Real.cos (φ k) • e₀ + Real.sin (φ k) • e₁)` yields unit jump
directions (`∀ k, ‖v k‖ = 1`) and exact alignment loss
`weightedAlignmentLoss (r + 1) θ v e₀ = ∑ k : Fin r, ε k * Real.sin (φ k) ^ 2`. -/
theorem weightedAlignmentLoss_approxAligned_eq {d : ℕ} (r : ℕ)
    {e₀ e₁ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (horth : @inner ℝ _ _ e₀ e₁ = 0) (ε φ : Fin r → ℝ) :
    let θ : Fin (r + 1) → ℝ := Fin.cases 1 ε
    let v : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
      Fin.cases e₀ (fun k ↦ Real.cos (φ k) • e₀ + Real.sin (φ k) • e₁)
    (∀ k : Fin (r + 1), ‖v k‖ = 1) ∧
      weightedAlignmentLoss (r + 1) θ v e₀ = ∑ k : Fin r, ε k * Real.sin (φ k) ^ 2 := by
  intro θ v
  have hv : ∀ k : Fin (r + 1), ‖v k‖ = 1 := by
    intro k
    induction k using Fin.cases with
    | zero => simpa [v] using he₀
    | succ j =>
      have hsq : ‖Real.cos (φ j) • e₀ + Real.sin (φ j) • e₁‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, horth]
        have htrig := Real.cos_sq_add_sin_sq (φ j)
        linarith
      have hsq' : ‖v j.succ‖ ^ 2 = 1 := by simpa [v] using hsq
      nlinarith [norm_nonneg (v j.succ)]
  have hloss : weightedAlignmentLoss (r + 1) θ v e₀ =
      ∑ k : Fin r, ε k * Real.sin (φ k) ^ 2 := by
    rw [weightedAlignmentLoss_def, Fin.sum_univ_succ]
    have h0 : θ 0 * (1 - @inner ℝ _ _ (v 0) e₀ ^ 2) = 0 := by
      simp only [θ, v, Fin.cases_zero, one_mul]
      rw [real_inner_self_eq_norm_sq, he₀]
      ring
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [θ, v, Fin.cases_succ]
    have hinner : @inner ℝ _ _ (Real.cos (φ j) • e₀ + Real.sin (φ j) • e₁) e₀ =
        Real.cos (φ j) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₀, real_inner_comm, horth]
      ring
    rw [hinner, ← Real.sin_sq]
  exact ⟨hv, hloss⟩

private lemma approx_aligned_jumps_setup
    {d : ℕ → ℕ} {e₀ e₁ : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    (he₀ : ∀ n, ‖e₀ n‖ = 1) (he₁ : ∀ n, ‖e₁ n‖ = 1)
    (horth : ∀ n, @inner ℝ _ _ (e₀ n) (e₁ n) = 0)
    (r : ℕ → ℕ) (ε φ : ∀ n, Fin (r n) → ℝ)
    (hε_nn : ∀ n k, 0 ≤ ε n k)
    (hε_tend : Filter.Tendsto (fun n ↦ ∑ k : Fin (r n), ε n k) Filter.atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ r n + 1
    let θ : ∀ n, Fin (m n) → ℝ := fun n ↦ Fin.cases 1 (ε n)
    let v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ Fin.cases (e₀ n) (fun k ↦ Real.cos (φ n k) • e₀ n + Real.sin (φ n k) • e₁ n)
    (∀ n k, ‖v n k‖ = 1) ∧
      (∀ n k, 0 ≤ θ n k) ∧
      (∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k) ∧
      (∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
        (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
          (fun n ↦ ∑ k : Fin (m n), θ n k)) ∧
      (∀ n, 0 < (jumpMatrix (m n) (θ n) (v n)).trace) ∧
      Filter.Tendsto (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace) Filter.atTop (𝓝 1) := by
  intro m θ v
  have hv : ∀ n k, ‖v n k‖ = 1 := fun n k ↦
    (weightedAlignmentLoss_approxAligned_eq (r n) (he₀ n) (he₁ n) (horth n) (ε n) (φ n)).1 k
  have hθ : ∀ n k, 0 ≤ θ n k := fun n k ↦ Fin.cases zero_le_one (hε_nn n) k
  have hsum_eq : ∀ n, (∑ k : Fin (m n), θ n k) = 1 + ∑ k : Fin (r n), ε n k := fun n ↦ by
    simp only [m, θ, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  have hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k :=
    Filter.Eventually.of_forall fun n ↦ by
      rw [hsum_eq n]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hε_nn n k]
  have hloss_eq : ∀ n, weightedAlignmentLoss (m n) (θ n) (v n) (e₀ n) =
      ∑ k : Fin (r n), ε n k * Real.sin (φ n k) ^ 2 := fun n ↦
    (weightedAlignmentLoss_approxAligned_eq (r n) (he₀ n) (he₁ n) (horth n) (ε n) (φ n)).2
  have hloss_tend : Filter.Tendsto
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (e₀ n)) Filter.atTop (𝓝 0) := by
    have hge : ∀ n, (0 : ℝ) ≤ weightedAlignmentLoss (m n) (θ n) (v n) (e₀ n) := fun n ↦ by
      rw [hloss_eq n]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hε_nn n k) (sq_nonneg _)
    have hle : ∀ n, weightedAlignmentLoss (m n) (θ n) (v n) (e₀ n) ≤
        ∑ k : Fin (r n), ε n k := fun n ↦ by
      rw [hloss_eq n]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (hε_nn n k) (Real.sin_sq_le_one (φ n k))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend hge hle
  have hsum_tend : Filter.Tendsto (fun n ↦ ∑ k : Fin (m n), θ n k) Filter.atTop (𝓝 1) := by
    simp_rw [hsum_eq]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hε_tend
  have hdiv : Filter.Tendsto
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (e₀ n) / ∑ k : Fin (m n), θ n k)
      Filter.atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using hloss_tend.div hsum_tend one_ne_zero
  have halign : ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ n k) :=
    ⟨e₀, he₀, isLittleO_of_div_tendsto_zero hpos hdiv⟩
  have hJtr_pos : ∀ n, 0 < (jumpMatrix (m n) (θ n) (v n)).trace := fun n ↦ by
    rw [trace_jumpMatrix (θ n) (hv n), hsum_eq n]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hε_nn n k]
  have hJtr_tend : Filter.Tendsto
      (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace) Filter.atTop (𝓝 1) := by
    simp_rw [trace_jumpMatrix (θ _) (hv _)]
    exact hsum_tend
  exact ⟨hv, hθ, hpos, halign, hJtr_pos, hJtr_tend⟩

/-- **Approximately Aligned Jumps Spectral Concentration**: when `0 ≤ ε n k` and
`∑ k : Fin (r n), ε n k → 0`, the jump matrix
`J n = jumpMatrix (r n + 1) (Fin.cases 1 (ε n)) v_n` satisfies
`leadingEigenvalue (hJ n) (hd n) / (J n).trace → 1`. -/
theorem approx_aligned_jumps_spectral_concentration
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {e₀ e₁ : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    (he₀ : ∀ n, ‖e₀ n‖ = 1) (he₁ : ∀ n, ‖e₁ n‖ = 1)
    (horth : ∀ n, @inner ℝ _ _ (e₀ n) (e₁ n) = 0)
    (r : ℕ → ℕ) (ε φ : ∀ n, Fin (r n) → ℝ)
    (hε_nn : ∀ n k, 0 ≤ ε n k)
    (hε_tend : Filter.Tendsto (fun n ↦ ∑ k : Fin (r n), ε n k) Filter.atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ r n + 1
    let θ : ∀ n, Fin (m n) → ℝ := fun n ↦ Fin.cases 1 (ε n)
    let v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ Fin.cases (e₀ n) (fun k ↦ Real.cos (φ n k) • e₀ n + Real.sin (φ n k) • e₁ n)
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1) := by
  obtain ⟨hv, hθ, hpos, halign, _, _⟩ :=
    approx_aligned_jumps_setup he₀ he₁ horth r ε φ hε_nn hε_tend
  exact geometric_alignment_implies_spectral_concentration hd hv hθ hpos halign

/-- For any positive-semidefinite real `d × d` matrix `B`, `(B * B).trace ≤ B.trace ^ 2`. -/
theorem posSemidef_trace_mul_self_le_trace_sq {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) :
    (B * B).trace ≤ B.trace ^ 2 := by
  calc (B * B).trace
      ≤ ‖B‖ * B.trace := hB.trace_sq_le_l2_opNorm_mul_trace
    _ ≤ B.trace * B.trace :=
        mul_le_mul_of_nonneg_right hB.l2_opNorm_le_trace hB.trace_nonneg
    _ = B.trace ^ 2 := (sq _).symm

/-- **Approximately Aligned Jumps Full Collapse**: adding positive-semidefinite backgrounds `B n`
with `(B n).trace → 0` to `approx_aligned_jumps_spectral_concentration` yields
`leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace → 1` and `effectiveRank (Q n) → 1`. -/
theorem approx_aligned_jumps_collapse
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    (hBtr : Filter.Tendsto (fun n ↦ (B n).trace) Filter.atTop (𝓝 0))
    {e₀ e₁ : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    (he₀ : ∀ n, ‖e₀ n‖ = 1) (he₁ : ∀ n, ‖e₁ n‖ = 1)
    (horth : ∀ n, @inner ℝ _ _ (e₀ n) (e₁ n) = 0)
    (r : ℕ → ℕ) (ε φ : ∀ n, Fin (r n) → ℝ)
    (hε_nn : ∀ n k, 0 ≤ ε n k)
    (hε_tend : Filter.Tendsto (fun n ↦ ∑ k : Fin (r n), ε n k) Filter.atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ r n + 1
    let θ : ∀ n, Fin (m n) → ℝ := fun n ↦ Fin.cases 1 (ε n)
    let v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ Fin.cases (e₀ n) (fun k ↦ Real.cos (φ n k) • e₀ n + Real.sin (φ n k) • e₁ n)
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + jumpMatrix (m n) (θ n) (v n)
    let hQ : ∀ n, (Q n).PosSemidef :=
      fun n ↦ (hB n).add (posSemidef_jumpMatrix (fun k ↦ Fin.cases zero_le_one (hε_nn n) k) (v n))
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
      Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro m θ v Q hQ
  obtain ⟨hv, hθ, hpos, halign, hJtr_pos, hJtr_tend⟩ :=
    approx_aligned_jumps_setup he₀ he₁ horth r ε φ hε_nn hε_tend
  have htrace : (fun n ↦ (B n).trace) =o[Filter.atTop]
      (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace) :=
    isLittleO_of_div_tendsto_zero (Filter.Eventually.of_forall hJtr_pos)
      (by simpa only [Pi.div_def, zero_div] using hBtr.div hJtr_tend one_ne_zero)
  have hconc := approx_aligned_jumps_spectral_concentration hd he₀ he₁ horth r ε φ hε_nn hε_tend
  have hJlead_tend : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n))
      Filter.atTop (𝓝 1) := by
    have hmul : Filter.Tendsto
        (fun n ↦ (leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
          (jumpMatrix (m n) (θ n) (v n)).trace) * (jumpMatrix (m n) (θ n) (v n)).trace)
        Filter.atTop (𝓝 1) := by
      simpa only [mul_one] using hconc.mul hJtr_tend
    exact hmul.congr fun n ↦ div_mul_cancel₀ _ (hJtr_pos n).ne'
  have hJlead_sq_tend : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) ^ 2)
      Filter.atTop (𝓝 1) := by
    simpa only [one_pow] using hJlead_tend.pow 2
  have hBB_tend : Filter.Tendsto (fun n ↦ (B n * B n).trace) Filter.atTop (𝓝 0) := by
    have hge : ∀ n, (0 : ℝ) ≤ (B n * B n).trace := fun n ↦ by
      have hsq : (B n * B n).PosSemidef := by
        simpa only [(hB n).isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self (B n)
      exact hsq.trace_nonneg
    have hle : ∀ n, (B n * B n).trace ≤ (B n).trace ^ 2 :=
      fun n ↦ posSemidef_trace_mul_self_le_trace_sq (hB n)
    have hsq_tend : Filter.Tendsto (fun n ↦ (B n).trace ^ 2) Filter.atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hBtr.pow 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend hge hle
  have hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) ^ 2) :=
    isLittleO_of_div_tendsto_zero
      ((hJlead_tend.eventually (Ioi_mem_nhds zero_lt_one)).mono fun _ hn ↦ sq_pos_of_pos hn)
      (by simpa only [Pi.div_def, zero_div] using hBB_tend.div hJlead_sq_tend one_ne_zero)
  exact spectral_collapse_under_aligned_jumps hd hB hv hθ hpos halign htrace hmoment

/-- Joint non-vacuity witness for `approx_aligned_jumps_collapse` with `d n = n + 2`,
`r n = n + 1`, `φ n k = 1 / (n + 1 : ℝ)`, `ε n k = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ))`, and
`B n = (1 / ((n + 1 : ℝ) * (n + 2 : ℝ))) • 1`. -/
theorem approx_aligned_jumps_witness :
    let d : ℕ → ℕ := fun n ↦ n + 2
    let hd : ∀ n, 0 < d n := fun n ↦ Nat.succ_pos (n + 1)
    let r : ℕ → ℕ := fun n ↦ n + 1
    let φ : ∀ n, Fin (r n) → ℝ := fun n _ ↦ 1 / (n + 1 : ℝ)
    let ε : ∀ n, Fin (r n) → ℝ := fun n _ ↦ 1 / ((n + 1 : ℝ) * (n + 2 : ℝ))
    let e₀ : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ EuclideanSpace.single ⟨0, hd n⟩ (1 : ℝ)
    let e₁ : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ EuclideanSpace.single ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩ (1 : ℝ)
    let B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ (1 / ((n + 1 : ℝ) * (n + 2 : ℝ))) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    let m : ℕ → ℕ := fun n ↦ r n + 1
    let θ : ∀ n, Fin (m n) → ℝ := fun n ↦ Fin.cases 1 (ε n)
    let v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)) :=
      fun n ↦ Fin.cases (e₀ n) (fun k ↦ Real.cos (φ n k) • e₀ n + Real.sin (φ n k) • e₁ n)
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + jumpMatrix (m n) (θ n) (v n)
    (∀ n, (B n).PosSemidef) ∧
      Filter.Tendsto (fun n ↦ (B n).trace) Filter.atTop (𝓝 0) ∧
      (∀ n, ‖e₀ n‖ = 1) ∧
      (∀ n, ‖e₁ n‖ = 1) ∧
      (∀ n, @inner ℝ _ _ (e₀ n) (e₁ n) = 0) ∧
      (∀ n k, 0 ≤ ε n k) ∧
      Filter.Tendsto (fun n ↦ ∑ k : Fin (r n), ε n k) Filter.atTop (𝓝 0) ∧
      ∃ hQ : ∀ n, (Q n).PosSemidef,
        Filter.Tendsto (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
          Filter.atTop (𝓝 1) ∧
        Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro d hd r φ ε e₀ e₁ B m θ v Q
  have hB : ∀ n, (B n).PosSemidef := fun n ↦
    Matrix.PosSemidef.one.smul (by positivity)
  have hBtr : Filter.Tendsto (fun n ↦ (B n).trace) Filter.atTop (𝓝 0) := by
    refine (inv_nat_add_tendsto_zero 1).congr fun n ↦ ?_
    simp only [B, d, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have he₀ : ∀ n, ‖e₀ n‖ = 1 := fun n ↦ by simp [e₀]
  have he₁ : ∀ n, ‖e₁ n‖ = 1 := fun n ↦ by simp [e₁]
  have horth : ∀ n, @inner ℝ _ _ (e₀ n) (e₁ n) = 0 :=
    fun n ↦ single_zero_inner_single_one (Nat.succ_lt_succ (Nat.succ_pos n))
  have hε_nn : ∀ n k, 0 ≤ ε n k := fun n _ ↦ by positivity
  have hε_tend : Filter.Tendsto (fun n ↦ ∑ k : Fin (r n), ε n k) Filter.atTop (𝓝 0) := by
    refine (inv_nat_add_tendsto_zero 2).congr fun n ↦ ?_
    simp only [r, ε, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hQ : ∀ n, (Q n).PosSemidef :=
    fun n ↦ (hB n).add (posSemidef_jumpMatrix (fun k ↦ Fin.cases zero_le_one (hε_nn n) k) (v n))
  obtain ⟨hcoll, herank⟩ :=
    approx_aligned_jumps_collapse hd hB hBtr he₀ he₁ horth r ε φ hε_nn hε_tend
  exact ⟨hB, hBtr, he₀, he₁, horth, hε_nn, hε_tend, hQ, hcoll, herank⟩

end ApproximatelyAlignedJumps

/-! ### 4. Stochastic Example: Poisson Jumps with Aligned Directions -/

section StochasticPoissonAlignedJumps

/-- If `(B n ω).PosSemidef` almost surely and `(B n ω).trace / a n → 0` in probability, then
`(B n ω * B n ω).trace / (a n ^ 2) → 0` in probability. -/
theorem tendstoInMeasure_trace_mul_self_div_sq_of_trace_div
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (hB : ∀ n, ∀ᵐ ω ∂P, (B n ω).PosSemidef)
    (a : ℕ → ℝ)
    (htrace : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / a n) Filter.atTop (fun _ ↦ (0 : ℝ))) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  have ht := (MeasureTheory.tendstoInMeasure_iff_dist.mp htrace) (Real.sqrt ε)
    (Real.sqrt_pos.mpr hε)
  let N0 : ℕ → Set Ω := fun n ↦ {ω | ¬ (B n ω).PosSemidef}
  have hN0 : ∀ n, P (N0 n) = 0 := fun n ↦ MeasureTheory.ae_iff.mp (hB n)
  have hle : ∀ n,
      P {ω | ε ≤ dist ((B n ω * B n ω).trace / (a n ^ 2)) 0} ≤
        P {ω | Real.sqrt ε ≤ dist ((B n ω).trace / a n) 0} := by
    intro n
    have hsub : {ω | ε ≤ dist ((B n ω * B n ω).trace / (a n ^ 2)) 0} ⊆
        N0 n ∪ {ω | Real.sqrt ε ≤ dist ((B n ω).trace / a n) 0} := by
      intro ω hω
      by_cases hpsd : (B n ω).PosSemidef
      · refine Or.inr ?_
        change ε ≤ dist ((B n ω * B n ω).trace / (a n ^ 2)) 0 at hω
        change Real.sqrt ε ≤ dist ((B n ω).trace / a n) 0
        rw [Real.dist_eq, sub_zero] at hω ⊢
        have hBB_nn : 0 ≤ (B n ω * B n ω).trace := by
          have hsq : (B n ω * B n ω).PosSemidef := by
            simpa only [hpsd.isHermitian.eq] using
              Matrix.posSemidef_conjTranspose_mul_self (B n ω)
          exact hsq.trace_nonneg
        have hdiv_nn : 0 ≤ (B n ω * B n ω).trace / (a n ^ 2) :=
          div_nonneg hBB_nn (sq_nonneg _)
        have hdiv_le : (B n ω * B n ω).trace / (a n ^ 2) ≤ ((B n ω).trace / a n) ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (posSemidef_trace_mul_self_le_trace_sq hpsd)
            (sq_nonneg _)
        rw [abs_of_nonneg hdiv_nn] at hω
        have hsq_le : ε ≤ |(B n ω).trace / a n| ^ 2 := by
          simpa only [sq_abs] using hω.trans hdiv_le
        calc Real.sqrt ε
            ≤ Real.sqrt (|(B n ω).trace / a n| ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = |(B n ω).trace / a n| := Real.sqrt_sq (abs_nonneg _)
      · exact Or.inl hpsd
    calc P {ω | ε ≤ dist ((B n ω * B n ω).trace / (a n ^ 2)) 0}
        ≤ P (N0 n ∪ {ω | Real.sqrt ε ≤ dist ((B n ω).trace / a n) 0}) :=
          MeasureTheory.measure_mono hsub
      _ ≤ P (N0 n) + P {ω | Real.sqrt ε ≤ dist ((B n ω).trace / a n) 0} :=
          MeasureTheory.measure_union_le _ _
      _ = P {ω | Real.sqrt ε ≤ dist ((B n ω).trace / a n) 0} := by
          rw [hN0 n, zero_add]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) hle

private lemma poisson_pmf_succ_mul (r : ℝ≥0) (k : ℕ) :
    (Real.exp (-r) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (k + 1 : ℝ) =
      (r : ℝ) * (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
  field_simp [hk]

private lemma poisson_pmf_add_two_mul (r : ℝ≥0) (k : ℕ) :
    (Real.exp (-r) * (r : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        ((k + 2 : ℝ) * (k + 1 : ℝ)) =
      (r : ℝ) ^ 2 * (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_add_one,
    Nat.cast_add_one, pow_add]
  field_simp [hk1, hk2]
  ring

private lemma hasSum_poisson_mul_nat (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ))
      (r : ℝ) := by
  have h0 := (ProbabilityTheory.hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h0
  have hshift : HasSum
      (fun k : ℕ ↦
        (Real.exp (-r) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (k + 1 : ℝ))
      (r : ℝ) :=
    h0.congr_fun fun k ↦ poisson_pmf_succ_mul r k
  have hadd := HasSum.zero_add
    (f := fun k : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ))
    (by simpa only [Nat.cast_add, Nat.cast_one] using hshift)
  simpa only [Nat.cast_zero, mul_zero, zero_add] using hadd

private lemma hasSum_poisson_mul_sub_sq (r : ℝ≥0) :
    HasSum
      (fun k : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) - (r : ℝ)) ^ 2)
      (r : ℝ) := by
  let p : ℕ → ℝ := fun k ↦ Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)
  have h0 : HasSum p 1 := ProbabilityTheory.hasSum_one_poissonMeasure r
  have h1 : HasSum (fun k : ℕ ↦ p k * (k : ℝ)) (r : ℝ) := hasSum_poisson_mul_nat r
  have h2 : HasSum (fun k : ℕ ↦ p k * ((k : ℝ) * ((k : ℝ) - 1))) ((r : ℝ) ^ 2) := by
    have h0' := h0.mul_left ((r : ℝ) ^ 2)
    rw [mul_one] at h0'
    have hshift : HasSum
        (fun k : ℕ ↦ p (k + 2) * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)))
        ((r : ℝ) ^ 2) := by
      refine h0'.congr_fun fun k ↦ ?_
      have hsub : ((k + 2 : ℕ) : ℝ) - 1 = (k + 1 : ℝ) := by push_cast; ring
      have hadd2 : ((k + 2 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
      rw [hsub, hadd2]
      exact poisson_pmf_add_two_mul r k
    have hadd : HasSum (fun k : ℕ ↦ p k * ((k : ℝ) * ((k : ℝ) - 1)))
        ((∑ i ∈ Finset.range 2, p i * ((i : ℝ) * ((i : ℝ) - 1))) + (r : ℝ) ^ 2) :=
      hshift.sum_range_add
    have hinit : ∑ i ∈ Finset.range 2, p i * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rwa [hinit, zero_add] at hadd
  have hcomb := (h2.add (h1.mul_left (1 - 2 * (r : ℝ)))).add (h0.mul_left ((r : ℝ) ^ 2))
  have hsum_val : (r : ℝ) ^ 2 + (1 - 2 * (r : ℝ)) * (r : ℝ) + (r : ℝ) ^ 2 * 1 = (r : ℝ) := by
    ring
  rw [hsum_val] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  dsimp only [p]
  ring

/-- The first moment of `ProbabilityTheory.poissonMeasure r` as a Lebesgue integral over `ℕ`
equals `(r : ℝ≥0∞)`. -/
theorem poissonMeasure_lintegral_nat (r : ℝ≥0) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ProbabilityTheory.poissonMeasure r = r := by
  rw [MeasureTheory.lintegral_countable']
  have hsum := hasSum_poisson_mul_nat r
  have hnn : ∀ k : ℕ,
      0 ≤ (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ) :=
    fun k ↦ by positivity
  have htsum : ∑' k : ℕ,
      (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ) = (r : ℝ) :=
    hsum.tsum_eq
  have hofReal := ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable
  rw [htsum, ENNReal.ofReal_coe_nnreal] at hofReal
  refine (tsum_congr fun k ↦ ?_).trans hofReal.symm
  rw [ProbabilityTheory.poissonMeasure_singleton r k, mul_comm, ← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The second central moment `∫⁻ k, ENNReal.ofReal (((k : ℝ) - (r : ℝ)) ^ 2)` with respect to
`ProbabilityTheory.poissonMeasure r` equals `(r : ℝ≥0∞)`. -/
theorem poissonMeasure_lintegral_sub_sq (r : ℝ≥0) :
    ∫⁻ k : ℕ, ENNReal.ofReal (((k : ℝ) - (r : ℝ)) ^ 2)
      ∂ProbabilityTheory.poissonMeasure r = r := by
  rw [MeasureTheory.lintegral_countable']
  have hsum := hasSum_poisson_mul_sub_sq r
  have hnn : ∀ k : ℕ,
      0 ≤ (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) - (r : ℝ)) ^ 2 :=
    fun k ↦ by positivity
  have htsum : ∑' k : ℕ,
      (Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) - (r : ℝ)) ^ 2 = (r : ℝ) :=
    hsum.tsum_eq
  have hofReal := ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable
  rw [htsum, ENNReal.ofReal_coe_nnreal] at hofReal
  refine (tsum_congr fun k ↦ ?_).trans hofReal.symm
  rw [ProbabilityTheory.poissonMeasure_singleton r k, mul_comm,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **Weak Law for Poisson Counts**: when `M n` has law `ProbabilityTheory.poissonMeasure (lam n)`
and `(lam n : ℝ) → ∞`, `(M n ω : ℝ) / (lam n : ℝ) → 1` in probability. -/
theorem tendstoInMeasure_poisson_div_rate
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (lam : ℕ → ℝ≥0)
    (hlam : Filter.Tendsto (fun n ↦ (lam n : ℝ)) Filter.atTop Filter.atTop)
    (M : ℕ → Ω → ℕ)
    (hM : ∀ n, ProbabilityTheory.HasLaw (M n) (ProbabilityTheory.poissonMeasure (lam n)) P) :
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (M n ω : ℝ) / (lam n : ℝ)) Filter.atTop (fun _ ↦ (1 : ℝ)) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  have hlam_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < (lam n : ℝ) := by
    filter_upwards [Filter.tendsto_atTop.mp hlam 1] with n hn
    linarith
  have hbound_tend : Filter.Tendsto
      (fun n ↦ ENNReal.ofReal (1 / (ε ^ 2 * (lam n : ℝ)))) Filter.atTop (𝓝 0) := by
    have hreal : Filter.Tendsto (fun n ↦ 1 / (ε ^ 2 * (lam n : ℝ))) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hε) hlam)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hlam_pos] with n hn
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (((M n ω : ℝ) - (lam n : ℝ)) ^ 2)
  have hg_meas : AEMeasurable g P :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun k : ℕ ↦
      ((k : ℝ) - (lam n : ℝ)) ^ 2)).measurable.comp_aemeasurable (hM n).aemeasurable
  let c : ℝ≥0∞ := ENNReal.ofReal ((ε * (lam n : ℝ)) ^ 2)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos hε hn))
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hset : {ω | ε ≤ dist ((M n ω : ℝ) / (lam n : ℝ)) 1} = {ω | c ≤ g ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, c, g]
    have hsub : |(M n ω : ℝ) / (lam n : ℝ) - 1| =
        |(M n ω : ℝ) - (lam n : ℝ)| / (lam n : ℝ) := by
      have h1 : (M n ω : ℝ) / (lam n : ℝ) - 1 = ((M n ω : ℝ) - (lam n : ℝ)) / (lam n : ℝ) := by
        field_simp [hn.ne']
      rw [h1, abs_div, abs_of_pos hn]
    rw [hsub, le_div_iff₀ hn]
    have hsq_iff : ε * (lam n : ℝ) ≤ |(M n ω : ℝ) - (lam n : ℝ)| ↔
        (ε * (lam n : ℝ)) ^ 2 ≤ ((M n ω : ℝ) - (lam n : ℝ)) ^ 2 := by
      nth_rw 1 [← abs_of_pos (mul_pos hε hn)]
      exact sq_le_sq.symm
    rw [hsq_iff, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ hg_meas c
  have hint_eq : ∫⁻ ω, g ω ∂P = (lam n : ℝ≥0∞) := by
    have hcomp : ∫⁻ ω, ENNReal.ofReal (((M n ω : ℝ) - (lam n : ℝ)) ^ 2) ∂P =
        ∫⁻ k : ℕ, ENNReal.ofReal (((k : ℝ) - (lam n : ℝ)) ^ 2)
          ∂ProbabilityTheory.poissonMeasure (lam n) :=
      (hM n).lintegral_comp (f := fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) - (lam n : ℝ)) ^ 2))
        (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun k : ℕ ↦
          ((k : ℝ) - (lam n : ℝ)) ^ 2)).measurable.aemeasurable
    exact hcomp.trans (poissonMeasure_lintegral_sub_sq (lam n))
  rw [hset]
  have hle_div : P {ω | c ≤ g ω} ≤ (lam n : ℝ≥0∞) / c := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_ne_top), mul_comm]
    exact hmarkov.trans_eq hint_eq
  refine hle_div.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos
    (sq_pos_of_pos (mul_pos hε hn))]
  congr 1
  field_simp [hn.ne']

/-- For any two unit vectors `v, u` in a real inner product space,
`1 - @inner ℝ _ _ v u ^ 2 ≤ ‖v - u‖ ^ 2`. -/
theorem one_sub_inner_sq_le_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v u : E} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    1 - @inner ℝ _ _ v u ^ 2 ≤ ‖v - u‖ ^ 2 := by
  have hsq : ‖v - u‖ ^ 2 = 2 - 2 * @inner ℝ _ _ v u := by
    rw [norm_sub_sq_real, hv, hu]
    ring
  nlinarith [sq_nonneg (1 - @inner ℝ _ _ v u)]

private lemma poisson_aligned_jumps_satisfy_stochastic_hypotheses
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (d : ℕ → ℕ)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (hB : ∀ n, ∀ᵐ ω ∂P, (B n ω).PosSemidef)
    (lam : ℕ → ℝ≥0)
    (hlam : Filter.Tendsto (fun n ↦ (lam n : ℝ)) Filter.atTop Filter.atTop)
    (M : ℕ → Ω → ℕ)
    (hM : ∀ n, ProbabilityTheory.HasLaw (M n) (ProbabilityTheory.poissonMeasure (lam n)) P)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hv_meas : ∀ n k, AEMeasurable (fun ω ↦ v n ω k) P)
    (hv_norm : ∀ n ω k, ‖v n ω k‖ = 1)
    (hindep : ∀ n k, ProbabilityTheory.IndepFun (M n) (fun ω ↦ v n ω k) P)
    (e : ∀ n, EuclideanSpace ℝ (Fin (d n))) (he : ∀ n, ‖e n‖ = 1)
    (c : ℕ → ℝ) (hc : Filter.Tendsto c Filter.atTop (𝓝 0))
    (hpert : ∀ n k, ∫ ω, ‖v n ω k - e n‖ ^ 2 ∂P ≤ c n)
    (htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / (lam n : ℝ)) Filter.atTop (fun _ ↦ (0 : ℝ))) :
    let θ : ℕ → Ω → ℕ → ℝ := fun _ _ _ ↦ 1
    (∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / (lam n : ℝ))
      Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ))
      Filter.atTop (fun _ ↦ (0 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
        θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) / (lam n : ℝ))
      Filter.atTop (fun _ ↦ (0 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω * B n ω).trace / ((lam n : ℝ) ^ 2))
      Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  intro θ
  have hreg : ∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1) := by
    intro n
    filter_upwards [hB n] with ω hBω
    exact ⟨hBω, fun k _ ↦ ⟨zero_le_one, hv_norm n ω k⟩⟩
  have htotal : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / (lam n : ℝ))
      Filter.atTop (fun _ ↦ (1 : ℝ)) := by
    have heq : (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / (lam n : ℝ)) =
        fun n ω ↦ (M n ω : ℝ) / (lam n : ℝ) := by
      ext n ω
      simp [θ]
    rw [heq]
    exact tendstoInMeasure_poisson_div_rate P lam hlam M hM
  have hmax : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ))
      Filter.atTop (fun _ ↦ (0 : ℝ)) := by
    rw [MeasureTheory.tendstoInMeasure_iff_dist]
    intro ε hε
    have hinv_lt : ∀ᶠ n in Filter.atTop, (1 : ℝ) / (lam n : ℝ) < ε :=
      (tendsto_const_nhds.div_atTop hlam) (Iio_mem_nhds hε)
    have hzero : ∀ᶠ n in Filter.atTop,
        P {ω | ε ≤ dist (maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ)) 0} = 0 := by
      filter_upwards [hinv_lt] with n hn
      have hempty : {ω | ε ≤ dist (maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ)) 0} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq,
          sub_zero]
        have hmax_nn : 0 ≤ maxJumpMagnitude (M n ω) (θ n ω) := by
          rw [maxJumpMagnitude_def]
          induction (Finset.range (M n ω)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.fold_insert ha]
            exact le_max_of_le_right ih
        have hmax_le : maxJumpMagnitude (M n ω) (θ n ω) ≤ 1 :=
          maxJumpMagnitude_le_of_forall_le zero_le_one fun _ _ ↦ le_rfl
        have hdiv_nn : 0 ≤ maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ) :=
          div_nonneg hmax_nn (lam n).2
        have hdiv_le : maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ) ≤ 1 / (lam n : ℝ) :=
          div_le_div_of_nonneg_right hmax_le (lam n).2
        rw [abs_of_nonneg hdiv_nn]
        exact hdiv_le.trans_lt hn
      rw [hempty, MeasureTheory.measure_empty]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  have hmomentB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω * B n ω).trace / ((lam n : ℝ) ^ 2))
      Filter.atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_trace_mul_self_div_sq_of_trace_div P d B hB (fun n ↦ (lam n : ℝ)) htraceB
  have halign_lim : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
        θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) / (lam n : ℝ))
      Filter.atTop (fun _ ↦ (0 : ℝ)) := by
    rw [MeasureTheory.tendstoInMeasure_iff_dist]
    intro ε hε
    have hlam_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < (lam n : ℝ) := by
      filter_upwards [Filter.tendsto_atTop.mp hlam 1] with n hn
      linarith
    have hbound_tend : Filter.Tendsto
        (fun n ↦ ENNReal.ofReal (c n / ε)) Filter.atTop (𝓝 0) := by
      have hc_div : Filter.Tendsto (fun n ↦ c n / ε) Filter.atTop (𝓝 0) := by
        simpa only [zero_div] using hc.div_const ε
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hc_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hlam_pos] with n hn
    let Y : ℕ → Ω → ℝ := fun k ω ↦ 1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2
    have hY_nn : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦ by
      have h1 : @inner ℝ _ _ (v n ω k) (e n) ≤ 1 := by
        simpa [hv_norm n ω k, he n] using real_inner_le_norm (v n ω k) (e n)
      have h2 : -(@inner ℝ _ _ (v n ω k) (e n)) ≤ 1 := by
        simpa [inner_neg_left, norm_neg, hv_norm n ω k, he n] using
          real_inner_le_norm (-v n ω k) (e n)
      change 0 ≤ 1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2
      nlinarith
    have hY_le_one : ∀ k ω, Y k ω ≤ 1 := fun k ω ↦ by
      change 1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2 ≤ 1
      linarith [sq_nonneg (@inner ℝ _ _ (v n ω k) (e n))]
    have hY_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (d n)) ↦
        1 - @inner ℝ _ _ x (e n) ^ 2) := by
      fun_prop
    have hY_meas : ∀ k, AEMeasurable (Y k) P := fun k ↦
      hY_cont.measurable.comp_aemeasurable (hv_meas n k)
    have hY_int : ∀ k, MeasureTheory.Integrable (Y k) P := fun k ↦
      MeasureTheory.Integrable.of_bound (hY_meas k).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn k ω)]
          exact hY_le_one k ω)
    have hdiff_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (d n)) ↦ ‖x - e n‖ ^ 2) := by
      fun_prop
    have hdiff_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ ‖v n ω k - e n‖ ^ 2) P := fun k ↦
      MeasureTheory.Integrable.of_bound
        (hdiff_cont.measurable.comp_aemeasurable (hv_meas n k)).aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun ω ↦ by
          have hnorm_le : ‖v n ω k - e n‖ ≤ 2 :=
            (norm_sub_le _ _).trans_eq (by rw [hv_norm n ω k, he n]; norm_num)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (v n ω k - e n)])
    have hEY_le : ∀ k, ∫ ω, Y k ω ∂P ≤ c n := fun k ↦ by
      have hmono : ∫ ω, Y k ω ∂P ≤ ∫ ω, ‖v n ω k - e n‖ ^ 2 ∂P :=
        MeasureTheory.integral_mono (hY_int k) (hdiff_int k)
          fun ω ↦ one_sub_inner_sq_le_norm_sub_sq (hv_norm n ω k) (he n)
      exact hmono.trans (hpert n k)
    let M' : Ω → ℕ := (hM n).aemeasurable.mk (M n)
    have hM'_meas : Measurable M' := (hM n).aemeasurable.measurable_mk
    have hM'_ae : M n =ᵐ[P] M' := (hM n).aemeasurable.ae_eq_mk
    let Y' : ℕ → Ω → ℝ := fun k ↦ (hY_meas k).mk (Y k)
    have hY'_meas : ∀ k, Measurable (Y' k) := fun k ↦ (hY_meas k).measurable_mk
    have hY'_ae : ∀ k, Y k =ᵐ[P] Y' k := fun k ↦ (hY_meas k).ae_eq_mk
    let ind : ℕ → Ω → ℝ≥0∞ :=
      fun k ↦ {ω | k < M' ω}.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hind_meas : ∀ k, Measurable (ind k) := fun k ↦
      measurable_const.indicator (hM'_meas measurableSet_Ioi)
    have hind_indep : ∀ k, ProbabilityTheory.IndepFun (ind k) (ENNReal.ofReal ∘ Y' k) P :=
      fun k ↦ by
        have hind1 : ProbabilityTheory.IndepFun M' (Y' k) P :=
          ((hindep n k).comp measurable_id hY_cont.measurable).congr hM'_ae (hY'_ae k)
        exact hind1.comp
          (measurable_const.indicator (measurableSet_Ioi : MeasurableSet {m : ℕ | k < m}))
          ENNReal.measurable_ofReal
    have hterm_le : ∀ k,
        ∫⁻ ω, ind k ω * ENNReal.ofReal (Y' k ω) ∂P ≤
          P {ω | k < M' ω} * ENNReal.ofReal (c n) := by
      intro k
      change ∫⁻ ω, (ind k * (ENNReal.ofReal ∘ Y' k)) ω ∂P ≤ _
      rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hind_meas k) (ENNReal.measurable_ofReal.comp (hY'_meas k)) (hind_indep k)]
      have hind_eq : ∫⁻ ω, ind k ω ∂P = P {ω | k < M' ω} :=
        MeasureTheory.lintegral_indicator_one (hM'_meas measurableSet_Ioi)
      have hY_lint : ∫⁻ ω, ENNReal.ofReal (Y' k ω) ∂P ≤ ENNReal.ofReal (c n) := by
        have hae_ofReal : (fun ω ↦ ENNReal.ofReal (Y k ω)) =ᵐ[P]
            (fun ω ↦ ENNReal.ofReal (Y' k ω)) :=
          (hY'_ae k).mono fun _ h ↦ congrArg ENNReal.ofReal h
        rw [← MeasureTheory.lintegral_congr_ae hae_ofReal]
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hY_int k)
          (Filter.Eventually.of_forall (hY_nn k))]
        exact ENNReal.ofReal_le_ofReal (hEY_le k)
      rw [hind_eq]
      exact mul_le_mul' le_rfl hY_lint
    let G : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, ind k ω * ENNReal.ofReal (Y' k ω)
    have hG_meas : Measurable G := by
      have hsup : G = fun ω ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, ind k ω * ENNReal.ofReal (Y' k ω) := by
        ext ω
        exact ENNReal.tsum_eq_iSup_nat
      rw [hsup]
      exact Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
        (hind_meas k).mul (ENNReal.measurable_ofReal.comp (hY'_meas k))
    let F : Ω → ℝ≥0∞ := fun ω ↦ G ω / (lam n : ℝ≥0∞)
    have hF_meas : Measurable F := hG_meas.div_const _
    have hitem_nn : ∀ ω k, 0 ≤ θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2) :=
      fun ω k ↦ by dsimp only [θ]; rw [one_mul]; exact hY_nn k ω
    have hF_ae : F =ᵐ[P]
        fun ω ↦ ENNReal.ofReal ((∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) / (lam n : ℝ)) := by
      filter_upwards [hM'_ae, MeasureTheory.ae_all_iff.mpr hY'_ae] with ω hMω hYω
      dsimp only [F, G]
      rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_coe_nnreal]
      congr 1
      have hfin : ∑ k ∈ Finset.range (M n ω),
          ENNReal.ofReal (θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) =
          ∑ k ∈ Finset.range (M' ω), ENNReal.ofReal (Y' k ω) := by
        rw [← hMω]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [θ, Y, ← hYω k]
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hitem_nn ω k), hfin]
      have htsum_eq : ∑' k : ℕ, ind k ω * ENNReal.ofReal (Y' k ω) =
          ∑ k ∈ Finset.range (M' ω), ind k ω * ENNReal.ofReal (Y' k ω) := by
        refine tsum_eq_sum fun k hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        have hnot : ω ∉ {ω' | k < M' ω'} := not_lt.mpr hk
        simp [ind, hnot]
      rw [htsum_eq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmem : ω ∈ {ω' | k < M' ω'} := Finset.mem_range.mp hk
      simp [ind, hmem]
    have hF_lint : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (c n) := by
      have htsum_eq : ∫⁻ ω, G ω ∂P =
          ∑' k : ℕ, ∫⁻ ω, ind k ω * ENNReal.ofReal (Y' k ω) ∂P :=
        MeasureTheory.lintegral_tsum fun k ↦
          ((hind_meas k).mul (ENNReal.measurable_ofReal.comp (hY'_meas k))).aemeasurable
      have hM_sum : ∑' k : ℕ, P {ω | k < M' ω} = (lam n : ℝ≥0∞) := by
        have h1 : ∑' k : ℕ, P {ω | k < M' ω} = ∑' k : ℕ, ∫⁻ ω, ind k ω ∂P :=
          tsum_congr fun k ↦
            (MeasureTheory.lintegral_indicator_one (hM'_meas measurableSet_Ioi)).symm
        have h2 : ∑' k : ℕ, ∫⁻ ω, ind k ω ∂P = ∫⁻ ω, ∑' k : ℕ, ind k ω ∂P :=
          (MeasureTheory.lintegral_tsum fun k ↦ (hind_meas k).aemeasurable).symm
        have h3 : (fun ω ↦ ∑' k : ℕ, ind k ω) = fun ω ↦ (M' ω : ℝ≥0∞) := by
          ext ω
          have hfin : ∑' k : ℕ, ind k ω = ∑ k ∈ Finset.range (M' ω), ind k ω := by
            refine tsum_eq_sum fun k hk ↦ ?_
            rw [Finset.mem_range, not_lt] at hk
            simp [ind, not_lt.mpr hk]
          rw [hfin]
          have hcongr : ∑ k ∈ Finset.range (M' ω), ind k ω =
              ∑ _k ∈ Finset.range (M' ω), (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [ind, Finset.mem_range.mp hk]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have h4 : ∫⁻ ω, (M' ω : ℝ≥0∞) ∂P = (lam n : ℝ≥0∞) := by
          have hae_cast : (fun ω ↦ (M n ω : ℝ≥0∞)) =ᵐ[P] (fun ω ↦ (M' ω : ℝ≥0∞)) :=
            hM'_ae.mono fun _ h ↦ congrArg Nat.cast h
          rw [← MeasureTheory.lintegral_congr_ae hae_cast]
          have hcomp : ∫⁻ ω, (M n ω : ℝ≥0∞) ∂P =
              ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ProbabilityTheory.poissonMeasure (lam n) :=
            (hM n).lintegral_comp
              (measurable_from_nat : Measurable (fun m : ℕ ↦ (m : ℝ≥0∞))).aemeasurable
          exact hcomp.trans (poissonMeasure_lintegral_nat (lam n))
        rw [h1, h2, h3, h4]
      have hnum_le : ∫⁻ ω, G ω ∂P ≤ (lam n : ℝ≥0∞) * ENNReal.ofReal (c n) := by
        rw [htsum_eq]
        calc ∑' k : ℕ, ∫⁻ ω, ind k ω * ENNReal.ofReal (Y' k ω) ∂P
            ≤ ∑' k : ℕ, P {ω | k < M' ω} * ENNReal.ofReal (c n) :=
              tsum_le_tsum hterm_le
          _ = (∑' k : ℕ, P {ω | k < M' ω}) * ENNReal.ofReal (c n) :=
              ENNReal.tsum_mul_right
          _ = (lam n : ℝ≥0∞) * ENNReal.ofReal (c n) := by rw [hM_sum]
      have hlam_ne0 : (lam n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hn.ne')
      have hlam_top : (lam n : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have hF_mul : ∫⁻ ω, F ω ∂P = (∫⁻ ω, G ω ∂P) * (lam n : ℝ≥0∞)⁻¹ := by
        simp_rw [F, div_eq_mul_inv]
        exact MeasureTheory.lintegral_mul_const _ hG_meas
      rw [hF_mul]
      calc (∫⁻ ω, G ω ∂P) * (lam n : ℝ≥0∞)⁻¹
          ≤ ((lam n : ℝ≥0∞) * ENNReal.ofReal (c n)) * (lam n : ℝ≥0∞)⁻¹ :=
            mul_le_mul' hnum_le le_rfl
        _ = ENNReal.ofReal (c n) * ((lam n : ℝ≥0∞) * (lam n : ℝ≥0∞)⁻¹) := by ring
        _ = ENNReal.ofReal (c n) := by
            rw [ENNReal.mul_inv_cancel hlam_ne0 hlam_top, mul_one]
    let E : Set Ω := {ω | ε ≤ dist ((∑ k ∈ Finset.range (M n ω),
      θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) / (lam n : ℝ)) 0}
    let E' : Set Ω := {ω | ENNReal.ofReal ε ≤ F ω}
    have hE_ae : (E : Set Ω) =ᵐ[P] (E' : Set Ω) := by
      filter_upwards [hF_ae] with ω hω
      dsimp only [E, E']
      simp only [Set.mem_ofPred_eq]
      rw [hω, Real.dist_eq, sub_zero]
      have hnn : 0 ≤ (∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) / (lam n : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun k _ ↦ hitem_nn ω k) hn.le
      rw [abs_of_nonneg hnn, ENNReal.ofReal_le_ofReal_iff hnn]
    have hmarkov :=
      MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := P) hF_meas.aemeasurable (ENNReal.ofReal ε)
    have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    rw [MeasureTheory.measure_congr hE_ae]
    have hle_div : P E' ≤ ENNReal.ofReal (c n) / ENNReal.ofReal ε := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hε_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hmarkov.trans hF_lint
    refine hle_div.trans_eq ?_
    exact (ENNReal.ofReal_div_of_pos hε).symm
  exact ⟨hreg, htotal, hmax, halign_lim, hmomentB⟩

/-- **Stochastic Spectral Collapse for Poisson Aligned Jumps**: on any probability space `(Ω, P)`
with `d : ℕ → ℕ` (`0 < d n`), `B n ω` a.e. positive semidefinite, Poisson jump counts `M n` with
rate `lam n → ∞`, independent unit jump directions `v n ω k` with `𝔼[‖v n ω k - e n‖ ^ 2] ≤ c n`
for unit vectors `e n` and `c n → 0`, and `(B n ω).trace / lam n → 0` in probability, taking
`θ n ω k = 1` and `Q n ω = B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)` yields convergence in
probability of `topEigenvalue (Q n ω) (hd n) / (Q n ω).trace → 1`,
`effectiveRank (Q n ω) → 1`, and `matrixSpectralWeight (Q n ω) (hd n) → 0`. -/
theorem poisson_aligned_jumps_collapse {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (hB : ∀ n, ∀ᵐ ω ∂P, (B n ω).PosSemidef)
    (lam : ℕ → ℝ≥0)
    (hlam : Filter.Tendsto (fun n ↦ (lam n : ℝ)) Filter.atTop Filter.atTop)
    (M : ℕ → Ω → ℕ)
    (hM : ∀ n, ProbabilityTheory.HasLaw (M n) (ProbabilityTheory.poissonMeasure (lam n)) P)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hv_meas : ∀ n k, AEMeasurable (fun ω ↦ v n ω k) P)
    (hv_norm : ∀ n ω k, ‖v n ω k‖ = 1)
    (hindep : ∀ n k, ProbabilityTheory.IndepFun (M n) (fun ω ↦ v n ω k) P)
    (e : ∀ n, EuclideanSpace ℝ (Fin (d n))) (he : ∀ n, ‖e n‖ = 1)
    (c : ℕ → ℝ) (hc : Filter.Tendsto c Filter.atTop (𝓝 0))
    (hpert : ∀ n k, ∫ ω, ‖v n ω k - e n‖ ^ 2 ∂P ≤ c n)
    (htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / (lam n : ℝ)) Filter.atTop (fun _ ↦ (0 : ℝ))) :
    let θ : ℕ → Ω → ℕ → ℝ := fun _ _ _ ↦ 1
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ topEigenvalue (Q n ω) (hd n) / (Q n ω).trace) Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ effectiveRank (Q n ω)) Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ matrixSpectralWeight (Q n ω) (hd n)) Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  intro θ Q
  obtain ⟨hreg, htotal, hmax, halign_lim, hmomentB⟩ :=
    poisson_aligned_jumps_satisfy_stochastic_hypotheses P d B hB lam hlam M hM
      v hv_meas hv_norm hindep e he c hc hpert htraceB
  have halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      MeasureTheory.TendstoInMeasure P
        (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / (lam n : ℝ))
        Filter.atTop (fun _ ↦ (0 : ℝ)) :=
    ⟨fun n _ ↦ e n, fun n _ ↦ he n, halign_lim⟩
  obtain ⟨hcoll, herank⟩ := stochastic_spectral_collapse_in_prob P d hd B M θ v hreg
    (fun n ↦ (lam n : ℝ)) hlam htotal hmax halign htraceB hmomentB
  have hweight := weight_collapse_in_prob P d hd B M θ v hreg
    (fun n ↦ (lam n : ℝ)) hlam htotal hmax halign htraceB hmomentB
  exact ⟨hcoll, herank, hweight⟩

/-- Joint non-vacuity witness constructing `Ω := (ℕ ⊕ (ℕ × ℕ)) → ℕ` and
`P := MeasureTheory.Measure.infinitePi μ` with `poissonMeasure ⟨(n + 1 : ℝ) ^ 2, ...⟩` on
`Sum.inl n` and `poissonMeasure 1` on `Sum.inr (n, k)` driving random signs on `v n ω k` with
`‖v n ω k - e₀ n‖ ^ 2 = 1 / (n + 1)` and `B n ω = ((n + 1 : ℝ) / (n + 2 : ℝ)) • 1`, jointly
satisfying every hypothesis of `poisson_aligned_jumps_collapse`,
`stochastic_spectral_collapse_in_prob`, and `weight_collapse_in_prob`. -/
theorem poisson_aligned_jumps_collapse_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P),
      let d : ℕ → ℕ := fun n ↦ n + 2
      let hd : ∀ n, 0 < d n := fun n ↦ Nat.succ_pos (n + 1)
      let B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
        fun n _ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ)) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
      let lam : ℕ → ℝ≥0 := fun n ↦ ⟨(n + 1 : ℝ) ^ 2, sq_nonneg _⟩
      ∃ (M : ℕ → Ω → ℕ) (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n))),
        let e : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
          fun n ↦ EuclideanSpace.single ⟨0, hd n⟩ (1 : ℝ)
        let c : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
        let θ : ℕ → Ω → ℕ → ℝ := fun _ _ _ ↦ 1
        let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
          fun n ω ↦ B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
        (∀ n, ∀ᵐ ω ∂P, (B n ω).PosSemidef) ∧
          Filter.Tendsto (fun n ↦ (lam n : ℝ)) Filter.atTop Filter.atTop ∧
          (∀ n, ProbabilityTheory.HasLaw (M n) (ProbabilityTheory.poissonMeasure (lam n)) P) ∧
          (∀ n k, AEMeasurable (fun ω ↦ v n ω k) P) ∧
          (∀ n ω k, ‖v n ω k‖ = 1) ∧
          (∀ n k, ProbabilityTheory.IndepFun (M n) (fun ω ↦ v n ω k) P) ∧
          (∀ n, ‖e n‖ = 1) ∧
          Filter.Tendsto c Filter.atTop (𝓝 0) ∧
          (∀ n k, ∫ ω, ‖v n ω k - e n‖ ^ 2 ∂P ≤ c n) ∧
          (∀ n, ∀ᵐ ω ∂P,
            (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / (lam n : ℝ))
            Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ maxJumpMagnitude (M n ω) (θ n ω) / (lam n : ℝ))
            Filter.atTop (fun _ ↦ (0 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
              θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (e n) ^ 2)) / (lam n : ℝ))
            Filter.atTop (fun _ ↦ (0 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ (B n ω).trace / (lam n : ℝ)) Filter.atTop (fun _ ↦ (0 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ (B n ω * B n ω).trace / ((lam n : ℝ) ^ 2))
            Filter.atTop (fun _ ↦ (0 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ topEigenvalue (Q n ω) (hd n) / (Q n ω).trace)
            Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ effectiveRank (Q n ω)) Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
          MeasureTheory.TendstoInMeasure P
            (fun n ω ↦ matrixSpectralWeight (Q n ω) (hd n)) Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  classical
  let lam : ℕ → ℝ≥0 := fun n ↦ ⟨(n + 1 : ℝ) ^ 2, sq_nonneg _⟩
  let μ : (ℕ ⊕ (ℕ × ℕ)) → MeasureTheory.Measure ℕ :=
    Sum.elim (fun n ↦ ProbabilityTheory.poissonMeasure (lam n))
      (fun _ ↦ ProbabilityTheory.poissonMeasure 1)
  have hμ_prob : ∀ i, MeasureTheory.IsProbabilityMeasure (μ i) := by
    intro i
    cases i with
    | inl n => dsimp [μ]; infer_instance
    | inr nk => dsimp [μ]; infer_instance
  let Ω := (ℕ ⊕ (ℕ × ℕ)) → ℕ
  let P : MeasureTheory.Measure Ω := MeasureTheory.Measure.infinitePi μ
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := inferInstance
  refine ⟨Ω, inferInstance, P, hP_prob, ?_⟩
  dsimp only
  let d : ℕ → ℕ := fun n ↦ n + 2
  let hd : ∀ n, 0 < d n := fun n ↦ Nat.succ_pos (n + 1)
  let B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
    fun n _ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ)) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
  let M : ℕ → Ω → ℕ := fun n ω ↦ ω (Sum.inl n)
  let e₀ : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
    fun n ↦ EuclideanSpace.single ⟨0, hd n⟩ (1 : ℝ)
  let e₁ : ∀ n, EuclideanSpace ℝ (Fin (d n)) :=
    fun n ↦ EuclideanSpace.single ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩ (1 : ℝ)
  let α : ℕ → ℝ := fun n ↦ 1 - 1 / (2 * (n + 1 : ℝ))
  let β : ℕ → ℝ := fun n ↦ Real.sqrt (1 - α n ^ 2)
  let sgn : ℕ → ℝ := fun m ↦ if Even m then 1 else -1
  let dir : ∀ n, ℕ → EuclideanSpace ℝ (Fin (d n)) :=
    fun n m ↦ α n • e₀ n + (sgn m * β n) • e₁ n
  let v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)) :=
    fun n ω k ↦ dir n (ω (Sum.inr (n, k)))
  let c : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have he₀ : ∀ n, ‖e₀ n‖ = 1 := fun n ↦ by simp [e₀]
  have he₁ : ∀ n, ‖e₁ n‖ = 1 := fun n ↦ by simp [e₁]
  have horth : ∀ n, @inner ℝ _ _ (e₀ n) (e₁ n) = 0 :=
    fun n ↦ single_zero_inner_single_one (Nat.succ_lt_succ (Nat.succ_pos n))
  have hαβ : ∀ n, α n ^ 2 + β n ^ 2 = 1 := by
    intro n
    have h1α : 0 ≤ 1 - α n ^ 2 := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hId : 1 - α n ^ 2 = (4 * (n + 1 : ℝ) - 1) / (4 * (n + 1 : ℝ) ^ 2) := by
        simp only [α]
        field_simp [hpos.ne']
        ring
      rw [hId]
      have hnum : (0 : ℝ) ≤ 4 * (n + 1 : ℝ) - 1 := by linarith
      exact div_nonneg hnum (by positivity)
    dsimp only [β]
    rw [Real.sq_sqrt h1α]
    ring
  have hsgn_sq : ∀ m, sgn m ^ 2 = 1 := by
    intro m
    dsimp [sgn]
    split_ifs <;> norm_num
  have hB : ∀ n, ∀ᵐ ω ∂P, (B n ω).PosSemidef := fun n ↦
    Filter.Eventually.of_forall fun _ ↦ Matrix.PosSemidef.one.smul (by positivity)
  have hlam : Filter.Tendsto (fun n ↦ (lam n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    change b ≤ (n + 1 : ℝ) ^ 2
    nlinarith
  have hM : ∀ n, ProbabilityTheory.HasLaw (M n) (ProbabilityTheory.poissonMeasure (lam n)) P :=
    fun n ↦ ⟨(measurable_pi_apply (Sum.inl n)).aemeasurable,
      MeasureTheory.Measure.infinitePi_map_eval μ (Sum.inl n)⟩
  have hv_meas : ∀ n k, AEMeasurable (fun ω ↦ v n ω k) P := fun n k ↦
    ((measurable_of_countable (dir n)).comp (measurable_pi_apply (Sum.inr (n, k)))).aemeasurable
  have hv_norm : ∀ n ω k, ‖v n ω k‖ = 1 := by
    intro n ω k
    have hsq : ‖v n ω k‖ ^ 2 = 1 := by
      dsimp [v, dir]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₀ n, he₁ n, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, horth n]
      have hmul_sq : (sgn (ω (Sum.inr (n, k))) * β n) ^ 2 = β n ^ 2 := by
        rw [mul_pow, hsgn_sq, one_mul]
      linarith [hαβ n]
    nlinarith [norm_nonneg (v n ω k)]
  have hindep : ∀ n k, ProbabilityTheory.IndepFun (M n) (fun ω ↦ v n ω k) P := by
    intro n k
    have hind_all := ProbabilityTheory.iIndepFun_infinitePi
      (P := μ) (X := fun _ (m : ℕ) ↦ m) (fun _ ↦ measurable_id)
    have hind_pair : ProbabilityTheory.IndepFun
        (fun ω : Ω ↦ ω (Sum.inl n)) (fun ω : Ω ↦ ω (Sum.inr (n, k))) P :=
      hind_all.indepFun Sum.inl_ne_inr
    exact hind_pair.comp measurable_id (measurable_of_countable (dir n))
  have hc : Filter.Tendsto c Filter.atTop (𝓝 0) := by
    simpa only [Nat.cast_one] using inv_nat_add_tendsto_zero 1
  have hpert : ∀ n k, ∫ ω, ‖v n ω k - e₀ n‖ ^ 2 ∂P ≤ c n := by
    intro n k
    have hconst : ∀ ω, ‖v n ω k - e₀ n‖ ^ 2 = c n := by
      intro ω
      have hvec : v n ω k - e₀ n =
          (α n - 1) • e₀ n + (sgn (ω (Sum.inr (n, k))) * β n) • e₁ n := by
        simp only [v, dir, α, sub_smul, one_smul]
        abel
      rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₀ n, he₁ n, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, horth n]
      have hmul_sq : (sgn (ω (Sum.inr (n, k))) * β n) ^ 2 = β n ^ 2 := by
        rw [mul_pow, hsgn_sq, one_mul]
      have h2α : (α n - 1) ^ 2 + β n ^ 2 = 2 * (1 - α n) := by
        linarith [hαβ n]
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have h2α_eq : 2 * (1 - α n) = c n := by
        simp only [α, c]
        field_simp [hpos.ne']
        ring
      linarith
    simp_rw [hconst, MeasureTheory.integral_const, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul, le_rfl]
  have htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / (lam n : ℝ)) Filter.atTop (fun _ ↦ (0 : ℝ)) := by
    have hdet : ∀ n ω, (B n ω).trace / (lam n : ℝ) = c n := by
      intro n ω
      have htr : (B n ω).trace = ((n + 1 : ℝ) / (n + 2 : ℝ)) * (n + 2 : ℝ) := by
        simp [B, d]
      have hlam_coe : (lam n : ℝ) = (n + 1 : ℝ) ^ 2 := rfl
      rw [htr, hlam_coe]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp only [c]
      field_simp [h1, h2]
    have hfun : (fun n ω ↦ (B n ω).trace / (lam n : ℝ)) = fun n _ ↦ c n := by
      ext n ω
      exact hdet n ω
    rw [hfun]
    exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun _ ↦ MeasureTheory.aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ ↦ hc)
  obtain ⟨hreg, htotal, hmax, halign_lim, hmomentB⟩ :=
    poisson_aligned_jumps_satisfy_stochastic_hypotheses P d B hB lam hlam M hM
      v hv_meas hv_norm hindep e₀ he₀ c hc hpert htraceB
  obtain ⟨hcoll, herank, hweight⟩ :=
    poisson_aligned_jumps_collapse P d hd B hB lam hlam M hM
      v hv_meas hv_norm hindep e₀ he₀ c hc hpert htraceB
  refine ⟨M, v, hB, hlam, hM, hv_meas, hv_norm, hindep, he₀, hc, hpert, hreg, htotal, hmax,
    halign_lim, htraceB, hmomentB, hcoll, herank, hweight⟩

end StochasticPoissonAlignedJumps

end Papers.arxiv_2606_25810
