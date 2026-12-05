module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Probability.TreeMeasure
public import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Weighted Residual Energy Trees

This module formalizes the weighted residual (WR) iteration, the finite-word WR energy tree,
the pathwise energy decomposition along infinite branches, the initial support subspace, and the
uniform leakage predicate on a complex Hilbert space `H`:

1. **Weighted residual map**: `Papers.arxiv_2601_00349.wrStep` defines
   `Φ_P(R) := R^{1/2} (I - P) R^{1/2}` and establishes its positivity, quadratic-form identity,
   one-step subtraction formula, and Loewner monotonicity `wrStep P R ≤ R`.
2. **Single-sequence WR iteration**: `Papers.arxiv_2601_00349.wrSeq` and
   `Papers.arxiv_2601_00349.wrSeqDiss` formalize the sequential iteration
   `R_{n+1} = Φ_{P_{n+1}}(R_n)`, its antitone decay, strong operator topology limit
   `Papers.arxiv_2601_00349.wrSeqLimit`, and the strongly convergent telescoping series
   `∑ D_n = R₀ - R_∞`.
3. **WR energy tree on finite words**: `Papers.arxiv_2601_00349.wrResidual`,
   `Papers.arxiv_2601_00349.wrDissipated`, and `Papers.arxiv_2601_00349.wrWordDissipated`
   index the residual and dissipated operators over `List (Fin m)`.
4. **Pathwise energy decomposition along infinite branches**:
   `Papers.arxiv_2601_00349.wrBranchResidual`, `Papers.arxiv_2601_00349.wrBranchDissipated`,
   `Papers.arxiv_2601_00349.wrLimit`, `Papers.arxiv_2601_00349.wrScalarDiss`, and
   `Papers.arxiv_2601_00349.thm_b_1_pathwise_energy_decomposition` establish Loewner monotonicity
   along prefixes and branches, unique strong operator limits `R_∞(ω)`, strong operator
   summability of dissipated pieces, and the scalar quadratic-form series identity.
5. **Initial support and leakage predicate**: `Papers.arxiv_2601_00349.wrInitialSupport`
   defines `H₀ := \overline{\mathrm{ran}}(R₀^{1/2})`, proves evolving supports remain in `H₀`,
   and `Papers.arxiv_2601_00349.HasLeakage` encodes the uniform lower bound `α I ≤ ∑ P_j` on
   `H₀` together with its fusion-frame squared-norm equivalence.

## Main declarations

* `Papers.arxiv_2601_00349.wrStep`, `Papers.arxiv_2601_00349.wrStep_def`,
  `Papers.arxiv_2601_00349.wrStep_zero`, `Papers.arxiv_2601_00349.re_inner_wrStep_eq_norm_sq`,
  `Papers.arxiv_2601_00349.wrStep_nonneg`, `Papers.arxiv_2601_00349.wrStep_sub`,
  `Papers.arxiv_2601_00349.wrStep_le`.
* `Papers.arxiv_2601_00349.wrSeq`, `Papers.arxiv_2601_00349.wrSeqDiss`,
  `Papers.arxiv_2601_00349.wrSeq_nonneg`, `Papers.arxiv_2601_00349.wrSeq_antitone`,
  `Papers.arxiv_2601_00349.wrSeq_le_init`, `Papers.arxiv_2601_00349.wrSeqDiss_nonneg`,
  `Papers.arxiv_2601_00349.wrSeq_sub_succ`, `Papers.arxiv_2601_00349.wrSeqLimit`,
  `Papers.arxiv_2601_00349.wrSeqLimit_nonneg`, `Papers.arxiv_2601_00349.wrSeqLimit_le_wrSeq`,
  `Papers.arxiv_2601_00349.tendsto_wrSeq_sot`, `Papers.arxiv_2601_00349.hasSum_wrSeqDiss_sot`.
* `Papers.arxiv_2601_00349.wrResidual`, `Papers.arxiv_2601_00349.wrDissipated`,
  `Papers.arxiv_2601_00349.wrWordDissipated`,
  `Papers.arxiv_2601_00349.wrResidual_sub_append_singleton`,
  `Papers.arxiv_2601_00349.re_inner_wrDissipated_eq_norm_sq`,
  `Papers.arxiv_2601_00349.wrResidual_nonneg`, `Papers.arxiv_2601_00349.wrDissipated_nonneg`,
  `Papers.arxiv_2601_00349.wrResidual_antitone_isPrefix`,
  `Papers.arxiv_2601_00349.wrResidual_le_init`.
* `Papers.arxiv_2601_00349.wrBranchResidual`, `Papers.arxiv_2601_00349.wrBranchDissipated`,
  `Papers.arxiv_2601_00349.wrLimit`, `Papers.arxiv_2601_00349.wrLimit_nonneg`,
  `Papers.arxiv_2601_00349.wrLimit_le_wrBranchResidual`,
  `Papers.arxiv_2601_00349.wrLimit_le_init`,
  `Papers.arxiv_2601_00349.tendsto_wrBranchResidual_sot`,
  `Papers.arxiv_2601_00349.existsUnique_wrLimit`,
  `Papers.arxiv_2601_00349.tendsto_norm_wrBranchResidual_sub_wrLimit`,
  `Papers.arxiv_2601_00349.antitone_re_inner_wrBranchResidual`,
  `Papers.arxiv_2601_00349.tendsto_re_inner_wrBranchResidual`,
  `Papers.arxiv_2601_00349.sum_wrBranchDissipated_eq_sub`,
  `Papers.arxiv_2601_00349.monotone_sum_wrBranchDissipated`,
  `Papers.arxiv_2601_00349.sum_wrBranchDissipated_le_init`,
  `Papers.arxiv_2601_00349.hasSum_wrBranchDissipated_sot`,
  `Papers.arxiv_2601_00349.tendsto_add_sum_wrBranchDissipated_sot`,
  `Papers.arxiv_2601_00349.wrScalarDiss`, `Papers.arxiv_2601_00349.wrScalarDiss_nonneg`,
  `Papers.arxiv_2601_00349.hasSum_wrScalarDiss`,
  `Papers.arxiv_2601_00349.tsum_wrScalarDiss`,
  `Papers.arxiv_2601_00349.thm_b_1_pathwise_energy_decomposition`.
* `Papers.arxiv_2601_00349.wrInitialSupport`,
  `Papers.arxiv_2601_00349.mem_wrInitialSupport_iff`,
  `Papers.arxiv_2601_00349.wrInitialSupport_eq_ker_orthogonal`,
  `Papers.arxiv_2601_00349.posSqrt_apply_mem_wrInitialSupport`,
  `Papers.arxiv_2601_00349.wrResidual_posSqrt_apply_mem_wrInitialSupport`,
  `Papers.arxiv_2601_00349.wrInitialSupport_ne_bot_of_ne_zero`,
  `Papers.arxiv_2601_00349.HasLeakage`, `Papers.arxiv_2601_00349.hasLeakage_iff`,
  `Papers.arxiv_2601_00349.hasLeakage_iff_sum_norm_sq`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`):
* : `wrStep`, `wrStep_def`, `wrStep_zero`,
  `re_inner_wrStep_eq_norm_sq`, `wrStep_nonneg`, `wrStep_sub`, `wrStep_le`.
* : `wrSeq`, `wrSeqDiss`, `wrSeq_nonneg`, `wrSeq_succ_le`,
  `wrSeq_antitone`, `wrSeq_le_init`, `wrSeqDiss_nonneg`, `wrSeq_sub_succ`, `wrSeqLimit`,
  `wrSeqLimit_nonneg`, `wrSeqLimit_le_wrSeq`, `tendsto_wrSeq_sot`, `hasSum_wrSeqDiss_sot`.
* : `wrResidual`, `wrDissipated`, `wrWordDissipated`,
  `wrResidual_sub_append_singleton`, `re_inner_wrDissipated_eq_norm_sq`, `wrResidual_nonneg`,
  `wrDissipated_nonneg`, `wrResidual_append_singleton_le`, `wrDissipated_le`,
  `wrResidual_antitone_isPrefix`, `wrResidual_le_init`, `wrBranchResidual`, `wrBranchDissipated`,
  `wrBranchResidual_sub_succ`, `wrBranchResidual_antitone`, `wrBranchResidual_nonneg`,
  `wrBranchResidual_le_init`, `wrLimit`, `wrLimit_nonneg`, `wrLimit_le_wrBranchResidual`,
  `wrLimit_le_init`, `tendsto_wrBranchResidual_sot`, `existsUnique_wrLimit`,
  `tendsto_norm_wrBranchResidual_sub_wrLimit`, `antitone_re_inner_wrBranchResidual`,
  `tendsto_re_inner_wrBranchResidual`, `sum_wrBranchDissipated_eq_sub`,
  `monotone_sum_wrBranchDissipated`, `sum_wrBranchDissipated_le_init`,
  `hasSum_wrBranchDissipated_sot`, `tendsto_add_sum_wrBranchDissipated_sot`, `wrScalarDiss`,
  `wrScalarDiss_nonneg`, `hasSum_wrScalarDiss`, `tsum_wrScalarDiss`,
  `thm_b_1_pathwise_energy_decomposition`.
*  (`\eqref{eq:c-1}`, `\eqref{eq:c-2}`): `wrInitialSupport`,
  `mem_wrInitialSupport_iff`, `posSqrt_apply_mem_wrInitialSupport`,
  `wrResidual_posSqrt_apply_mem_wrInitialSupport`, `wrInitialSupport_ne_bot_of_ne_zero`.
*  (, `\eqref{eq:5-1}`, `\eqref{eq:f-2}`): `HasLeakage`,
  `hasLeakage_def`, `hasLeakage_iff`, `hasLeakage_iff_sum_norm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open Filter Topology
open scoped InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Helpers

private lemma re_inner_starProjection_eq_norm_sq {Q : H →L[ℂ] H} (hQ : IsStarProjection Q)
    (x : H) : RCLike.re ⟪x, Q x⟫_ℂ = ‖Q x‖ ^ 2 := by
  have hsq : Q ∘L Q = Q := hQ.isIdempotentElem.eq
  have hadj : Q† = Q := hQ.isSelfAdjoint.adjoint_eq
  calc RCLike.re ⟪x, Q x⟫_ℂ
      = RCLike.re ⟪x, Q (Q x)⟫_ℂ := by rw [← ContinuousLinearMap.comp_apply, hsq]
    _ = RCLike.re ⟪(Q†) x, Q x⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left]
    _ = RCLike.re ⟪Q x, Q x⟫_ℂ := by rw [hadj]
    _ = ‖Q x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (Q x)).symm

private lemma re_inner_posSqrt_conj_eq_norm_sq {Q R : H →L[ℂ] H} (hQ : IsStarProjection Q)
    (x : H) : RCLike.re ⟪x, (R.posSqrt ∘L Q ∘L R.posSqrt) x⟫_ℂ = ‖Q (R.posSqrt x)‖ ^ 2 := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_posSqrt]
  exact re_inner_starProjection_eq_norm_sq hQ (R.posSqrt x)

private lemma nonneg_posSqrt_conj_starProjection {Q R : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    0 ≤ R.posSqrt ∘L Q ∘L R.posSqrt := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  simpa only [ContinuousLinearMap.adjoint_posSqrt] using
    (ContinuousLinearMap.IsPositive.of_isStarProjection hQ).conj_adjoint R.posSqrt

end Helpers

/-! ### 1. Weighted Residual Map -/

section WRStep

/-- The weighted residual map `Φ_P(R) := R^{1/2} (1 - P) R^{1/2}` associated with a projection `P`
and a bounded operator `R`. -/
noncomputable def wrStep (P R : H →L[ℂ] H) : H →L[ℂ] H :=
  R.posSqrt ∘L (1 - P) ∘L R.posSqrt

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrStep`. -/
theorem wrStep_def (P R : H →L[ℂ] H) :
    wrStep P R = R.posSqrt ∘L (1 - P) ∘L R.posSqrt := rfl

/-- Applying `wrStep P` to the zero operator gives `0`. -/
@[simp, grind =]
theorem wrStep_zero (P : H →L[ℂ] H) : wrStep P (0 : H →L[ℂ] H) = 0 := by
  simp [wrStep_def]

/-- Quadratic-form identity for `wrStep`: when `P` is a star projection,
`re ⟪x, wrStep P R x⟫ = ‖(1 - P) (R.posSqrt x)‖²`. -/
theorem re_inner_wrStep_eq_norm_sq {P R : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    RCLike.re ⟪x, wrStep P R x⟫_ℂ = ‖(1 - P) (R.posSqrt x)‖ ^ 2 :=
  re_inner_posSqrt_conj_eq_norm_sq hP.one_sub x

/-- For any star projection `P` and bounded operator `R`, `wrStep P R` is positive in the Loewner
order. -/
theorem wrStep_nonneg {P R : H →L[ℂ] H} (hP : IsStarProjection P) : 0 ≤ wrStep P R :=
  nonneg_posSqrt_conj_starProjection hP.one_sub

/-- One-step dissipation identity: for `0 ≤ R`, `R - wrStep P R = R^{1/2} P R^{1/2}`. -/
theorem wrStep_sub {P R : H →L[ℂ] H} (hR : 0 ≤ R) :
    R - wrStep P R = R.posSqrt ∘L P ∘L R.posSqrt := by
  rw [wrStep_def, ContinuousLinearMap.sub_comp,
    show (1 : H →L[ℂ] H) ∘L R.posSqrt = R.posSqrt from one_mul _,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.posSqrt_comp_posSqrt hR, sub_sub_cancel]

/-- Loewner monotonicity of the weighted residual map: if `P` is a star projection and `0 ≤ R`,
then `wrStep P R ≤ R`. -/
theorem wrStep_le {P R : H →L[ℂ] H} (hP : IsStarProjection P) (hR : 0 ≤ R) :
    wrStep P R ≤ R := by
  rw [← sub_nonneg, wrStep_sub hR]
  exact nonneg_posSqrt_conj_starProjection hP

end WRStep

/-! ### 2. Single-Sequence WR Iteration -/

section WRSeq

/-- Single-sequence WR residual iteration starting from `R₀` along `Pseq : ℕ → (H →L[ℂ] H)`,
given recursively by `wrSeq R₀ Pseq 0 = R₀` and `wrSeq R₀ Pseq (n + 1) = wrStep (Pseq n) ...`. -/
noncomputable def wrSeq (R₀ : H →L[ℂ] H) (Pseq : ℕ → (H →L[ℂ] H)) : ℕ → (H →L[ℂ] H)
  | 0 => R₀
  | n + 1 => wrStep (Pseq n) (wrSeq R₀ Pseq n)

/-- Step-`n` dissipated operator `(wrSeq R₀ Pseq n)^{1/2} Pseq n (wrSeq R₀ Pseq n)^{1/2}` along a
single sequence of projections. -/
noncomputable def wrSeqDiss (R₀ : H →L[ℂ] H) (Pseq : ℕ → (H →L[ℂ] H)) (n : ℕ) : H →L[ℂ] H :=
  (wrSeq R₀ Pseq n).posSqrt ∘L Pseq n ∘L (wrSeq R₀ Pseq n).posSqrt

@[simp, grind =]
theorem wrSeq_zero (R₀ : H →L[ℂ] H) (Pseq : ℕ → (H →L[ℂ] H)) :
    wrSeq R₀ Pseq 0 = R₀ := rfl

@[simp, grind =]
theorem wrSeq_succ (R₀ : H →L[ℂ] H) (Pseq : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    wrSeq R₀ Pseq (n + 1) = wrStep (Pseq n) (wrSeq R₀ Pseq n) := rfl

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrSeqDiss`. -/
theorem wrSeqDiss_def (R₀ : H →L[ℂ] H) (Pseq : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    wrSeqDiss R₀ Pseq n = (wrSeq R₀ Pseq n).posSqrt ∘L Pseq n ∘L (wrSeq R₀ Pseq n).posSqrt := rfl

/-- Every iterate `wrSeq R₀ Pseq n` is nonnegative when `0 ≤ R₀` and each `Pseq k` is a star
projection. -/
theorem wrSeq_nonneg {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (n : ℕ) : 0 ≤ wrSeq R₀ Pseq n := by
  cases n with
  | zero => exact hR₀
  | succ k => exact wrStep_nonneg (hP k)

/-- One-step Loewner decrease along `wrSeq`: `wrSeq R₀ Pseq (n + 1) ≤ wrSeq R₀ Pseq n`. -/
theorem wrSeq_succ_le {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (n : ℕ) :
    wrSeq R₀ Pseq (n + 1) ≤ wrSeq R₀ Pseq n :=
  wrStep_le (hP n) (wrSeq_nonneg hR₀ hP n)

/-- The sequence `wrSeq R₀ Pseq` is antitone in the Loewner order. -/
theorem wrSeq_antitone {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) : Antitone (wrSeq R₀ Pseq) :=
  antitone_nat_of_succ_le (wrSeq_succ_le hR₀ hP)

/-- Every iterate `wrSeq R₀ Pseq n` is bounded above by the initial operator `R₀`. -/
theorem wrSeq_le_init {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (n : ℕ) : wrSeq R₀ Pseq n ≤ R₀ :=
  wrSeq_antitone hR₀ hP (Nat.zero_le n)

/-- Every dissipated piece `wrSeqDiss R₀ Pseq n` is nonnegative in the Loewner order. -/
theorem wrSeqDiss_nonneg {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)}
    (hP : ∀ n, IsStarProjection (Pseq n)) (n : ℕ) : 0 ≤ wrSeqDiss R₀ Pseq n :=
  nonneg_posSqrt_conj_starProjection (hP n)

/-- One-step difference identity along `wrSeq`: `wrSeq R₀ Pseq n - wrSeq R₀ Pseq (n + 1)` equals
`wrSeqDiss R₀ Pseq n`. -/
theorem wrSeq_sub_succ {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (n : ℕ) :
    wrSeq R₀ Pseq n - wrSeq R₀ Pseq (n + 1) = wrSeqDiss R₀ Pseq n :=
  wrStep_sub (wrSeq_nonneg hR₀ hP n)

private lemma sum_wrSeqDiss_range_eq_sub {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ n, IsStarProjection (Pseq n)) (N : ℕ) :
    ∑ n ∈ Finset.range N, wrSeqDiss R₀ Pseq n = R₀ - wrSeq R₀ Pseq N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← wrSeq_sub_succ hR₀ hP N]
    abel

/-- The strong operator topology limit `R_∞` of the decreasing WR sequence `wrSeq R₀ Pseq`
(defaulting to `0` if no strong limit exists). -/
noncomputable def wrSeqLimit (R₀ : H →L[ℂ] H) (Pseq : ℕ → (H →L[ℂ] H)) : H →L[ℂ] H := by
  classical
  exact if h : ∃ L : H →L[ℂ] H, ∀ x, Tendsto (fun n ↦ wrSeq R₀ Pseq n x) atTop (𝓝 (L x)) then
    h.choose
  else 0

/-- Strong operator topology convergence of `wrSeq R₀ Pseq` to `wrSeqLimit R₀ Pseq`. -/
theorem tendsto_wrSeq_sot {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (x : H) :
    Tendsto (fun n ↦ wrSeq R₀ Pseq n x) atTop (𝓝 (wrSeqLimit R₀ Pseq x)) := by
  classical
  obtain ⟨L, -, hL, -, -⟩ := ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero _) (wrSeq_antitone hR₀ hP) (wrSeq_nonneg hR₀ hP)
  rw [wrSeqLimit]
  split_ifs with hex
  · exact hex.choose_spec x
  · exact absurd ⟨L, hL⟩ hex

/-- The limit operator `wrSeqLimit R₀ Pseq` is nonnegative in the Loewner order. -/
theorem wrSeqLimit_nonneg {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) : 0 ≤ wrSeqLimit R₀ Pseq := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_of_tendsto_pointwise
    (Eventually.of_forall fun n ↦ ContinuousLinearMap.nonneg_iff_isPositive.mp
      (wrSeq_nonneg hR₀ hP n))
    (tendsto_wrSeq_sot hR₀ hP)

/-- `wrSeqLimit R₀ Pseq` is bounded above by every iterate `wrSeq R₀ Pseq n`. -/
theorem wrSeqLimit_le_wrSeq {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (n : ℕ) :
    wrSeqLimit R₀ Pseq ≤ wrSeq R₀ Pseq n :=
  ContinuousLinearMap.le_of_tendsto_pointwise
    ((eventually_ge_atTop n).mono fun _ hk ↦ wrSeq_antitone hR₀ hP hk)
    (tendsto_wrSeq_sot hR₀ hP) (fun _ ↦ tendsto_const_nhds)

/-- **Global energy identity for single-sequence WR iteration**: for every `x : H`, the dissipated
series `∑ n, wrSeqDiss R₀ Pseq n x` is unconditionally summable to `(R₀ - wrSeqLimit R₀ Pseq) x`. -/
theorem hasSum_wrSeqDiss_sot {R₀ : H →L[ℂ] H} {Pseq : ℕ → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ n, IsStarProjection (Pseq n)) (x : H) :
    HasSum (fun n ↦ wrSeqDiss R₀ Pseq n x) ((R₀ - wrSeqLimit R₀ Pseq) x) := by
  have hR₀sa : IsSelfAdjoint R₀ := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀).isSelfAdjoint
  have hbdd : ∀ s : Finset ℕ, ∑ n ∈ s, wrSeqDiss R₀ Pseq n ≤ R₀ := fun s ↦ by
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    calc ∑ n ∈ s, wrSeqDiss R₀ Pseq n
        ≤ ∑ n ∈ Finset.range N, wrSeqDiss R₀ Pseq n :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun n _ _ ↦ wrSeqDiss_nonneg hP n
      _ = R₀ - wrSeq R₀ Pseq N := sum_wrSeqDiss_range_eq_sub hR₀ hP N
      _ ≤ R₀ := sub_le_self R₀ (wrSeq_nonneg hR₀ hP N)
  obtain ⟨S, -, -, hS⟩ := ContinuousLinearMap.exists_hasSum_of_nonneg_finset_sum_le
    hR₀sa (wrSeqDiss_nonneg hP) hbdd
  have htend1 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, wrSeqDiss R₀ Pseq n x) atTop (𝓝 (S x)) :=
    (hS x).tendsto_sum_nat
  have htend2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, wrSeqDiss R₀ Pseq n x) atTop
      (𝓝 ((R₀ - wrSeqLimit R₀ Pseq) x)) := by
    have hcongr : (fun N ↦ ∑ n ∈ Finset.range N, wrSeqDiss R₀ Pseq n x) =
        fun N ↦ R₀ x - wrSeq R₀ Pseq N x := by
      ext N
      rw [← sum_apply, sum_wrSeqDiss_range_eq_sub hR₀ hP N, sub_apply]
    rw [hcongr]
    exact tendsto_const_nhds.sub (tendsto_wrSeq_sot hR₀ hP x)
  have hSx : S x = (R₀ - wrSeqLimit R₀ Pseq) x := tendsto_nhds_unique htend1 htend2
  rw [← hSx]
  exact hS x

end WRSeq

/-! ### 3. WR Energy Tree on Finite Words -/

section WRTree

variable {m : ℕ}

/-- The residual operator `R_w` at finite word `w : List (Fin m)` obtained by iterating `wrStep`
along the letters of `w` from `R₀`. -/
noncomputable def wrResidual (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) : H →L[ℂ] H :=
  w.foldl (fun R j ↦ wrStep (P j) R) R₀

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrResidual`. -/
theorem wrResidual_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (w : List (Fin m)) :
    wrResidual R₀ P w = w.foldl (fun R j ↦ wrStep (P j) R) R₀ := rfl

@[simp, grind =]
theorem wrResidual_nil (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) :
    wrResidual R₀ P [] = R₀ := rfl

@[simp, grind =]
theorem wrResidual_append_singleton (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) (j : Fin m) :
    wrResidual R₀ P (w ++ [j]) = wrStep (P j) (wrResidual R₀ P w) := by
  simp [wrResidual_def]

/-- The edge dissipated operator `D_{wj} := R_w^{1/2} P_j R_w^{1/2}` leaving node `w` along
letter `j`. -/
noncomputable def wrDissipated (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) (j : Fin m) : H →L[ℂ] H :=
  (wrResidual R₀ P w).posSqrt ∘L P j ∘L (wrResidual R₀ P w).posSqrt

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrDissipated`. -/
theorem wrDissipated_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) (j : Fin m) :
    wrDissipated R₀ P w j =
      (wrResidual R₀ P w).posSqrt ∘L P j ∘L (wrResidual R₀ P w).posSqrt := rfl

/-- The dissipated operator `D_w` indexed directly by a word `w : List (Fin m)`, returning `0` on
the empty word and `wrDissipated R₀ P w.dropLast (w.getLast _)` on a nonempty word. -/
noncomputable def wrWordDissipated (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) : H →L[ℂ] H :=
  if hw : w = [] then 0 else wrDissipated R₀ P w.dropLast (w.getLast hw)

@[simp, grind =]
theorem wrWordDissipated_nil (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) :
    wrWordDissipated R₀ P [] = 0 := by
  simp [wrWordDissipated]

@[simp, grind =]
theorem wrWordDissipated_append_singleton (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) (j : Fin m) :
    wrWordDissipated R₀ P (w ++ [j]) = wrDissipated R₀ P w j := by
  rw [wrWordDissipated]
  split_ifs with h
  · exact absurd h (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil j []))
  · simp only [List.dropLast_concat, List.getLast_append_singleton]

/-- Every residual operator `wrResidual R₀ P w` is nonnegative in the Loewner order when `0 ≤ R₀`
and each `P j` is a star projection. -/
theorem wrResidual_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) : 0 ≤ wrResidual R₀ P w := by
  induction w using List.reverseRecOn with
  | nil => exact hR₀
  | append_singleton w j _ =>
    rw [wrResidual_append_singleton]
    exact wrStep_nonneg (hP j)

/-- Every word-indexed dissipated operator `wrWordDissipated R₀ P w` is nonnegative in the Loewner
order. -/
theorem wrWordDissipated_nonneg (R₀ : H →L[ℂ] H) {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) : 0 ≤ wrWordDissipated R₀ P w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j _ =>
    rw [wrWordDissipated_append_singleton]
    exact nonneg_posSqrt_conj_starProjection (hP j)

/-- One-step tree difference identity `R_w - R_{wj} = D_{wj}`. -/
theorem wrResidual_sub_append_singleton {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) (j : Fin m) :
    wrResidual R₀ P w - wrResidual R₀ P (w ++ [j]) = wrDissipated R₀ P w j := by
  rw [wrResidual_append_singleton, wrDissipated_def]
  exact wrStep_sub (wrResidual_nonneg hR₀ hP w)

/-- Quadratic-form identity for tree dissipation: when `P j` is a star projection,
`re ⟪x, wrDissipated R₀ P w j x⟫ = ‖P j ((wrResidual R₀ P w).posSqrt x)‖²`. -/
theorem re_inner_wrDissipated_eq_norm_sq {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {w : List (Fin m)} {j : Fin m} (hPj : IsStarProjection (P j)) (x : H) :
    RCLike.re ⟪x, wrDissipated R₀ P w j x⟫_ℂ = ‖P j ((wrResidual R₀ P w).posSqrt x)‖ ^ 2 :=
  re_inner_posSqrt_conj_eq_norm_sq hPj x

end WRTree

/-! ### 4. Pathwise Energy Decomposition -/

section PathwiseDecomposition

variable {m : ℕ}

/-- Every edge dissipated operator `wrDissipated R₀ P w j` is nonnegative in the Loewner order. -/
theorem wrDissipated_nonneg (R₀ : H →L[ℂ] H) {P : Fin m → (H →L[ℂ] H)} (w : List (Fin m))
    {j : Fin m} (hPj : IsStarProjection (P j)) : 0 ≤ wrDissipated R₀ P w j :=
  nonneg_posSqrt_conj_starProjection hPj

/-- Child residuals are bounded above by parent residuals: `R_{wj} ≤ R_w`. -/
theorem wrResidual_append_singleton_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) (j : Fin m) :
    wrResidual R₀ P (w ++ [j]) ≤ wrResidual R₀ P w := by
  rw [wrResidual_append_singleton]
  exact wrStep_le (hP j) (wrResidual_nonneg hR₀ hP w)

/-- Edge dissipation is bounded above by the node residual: `D_{wj} ≤ R_w`. -/
theorem wrDissipated_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) (j : Fin m) :
    wrDissipated R₀ P w j ≤ wrResidual R₀ P w := by
  rw [← wrResidual_sub_append_singleton hR₀ hP w j]
  exact sub_le_self _ (wrResidual_nonneg hR₀ hP (w ++ [j]))

/-- Prefix monotonicity on the WR tree: if `w₁ <+: w₂`, then `R_{w₂} ≤ R_{w₁}` in the Loewner
order. -/
theorem wrResidual_antitone_isPrefix {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) {w₁ w₂ : List (Fin m)}
    (h : w₁ <+: w₂) : wrResidual R₀ P w₂ ≤ wrResidual R₀ P w₁ := by
  rcases h with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t j ih =>
    rw [← List.append_assoc]
    exact (wrResidual_append_singleton_le hR₀ hP (w₁ ++ t) j).trans ih

/-- Every word residual is bounded above by the initial operator `R₀`. -/
theorem wrResidual_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) :
    wrResidual R₀ P w ≤ R₀ :=
  wrResidual_antitone_isPrefix hR₀ hP List.nil_prefix

/-- The level-`n` residual operator `R_n(ω) := R_{ω|_n}` along an infinite branch `ω`. -/
noncomputable def wrBranchResidual (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (n : ℕ) : H →L[ℂ] H :=
  wrResidual R₀ P (ProbabilityTheory.prefixList n ω)

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrBranchResidual`. -/
theorem wrBranchResidual_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (n : ℕ) :
    wrBranchResidual R₀ P ω n = wrResidual R₀ P (ProbabilityTheory.prefixList n ω) := rfl

/-- The step-`n` dissipated operator `D_n(ω)` along an infinite branch `ω`, equal to `0` at `n = 0`
and `D_{ω|_{k}, ω_k}` at `n = k + 1`. -/
noncomputable def wrBranchDissipated (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) : ℕ → (H →L[ℂ] H)
  | 0 => 0
  | k + 1 => wrDissipated R₀ P (ProbabilityTheory.prefixList k ω) (ω k)

@[simp, grind =]
theorem wrBranchResidual_zero (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (ω : ℕ → Fin m) :
    wrBranchResidual R₀ P ω 0 = R₀ := by
  simp [wrBranchResidual_def]

@[simp, grind =]
theorem wrBranchResidual_succ (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (n : ℕ) :
    wrBranchResidual R₀ P ω (n + 1) = wrStep (P (ω n)) (wrBranchResidual R₀ P ω n) := by
  simp [wrBranchResidual_def]

@[simp, grind =]
theorem wrBranchDissipated_zero (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (ω : ℕ → Fin m) :
    wrBranchDissipated R₀ P ω 0 = 0 := rfl

@[simp, grind =]
theorem wrBranchDissipated_succ (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (k : ℕ) :
    wrBranchDissipated R₀ P ω (k + 1) =
      wrDissipated R₀ P (ProbabilityTheory.prefixList k ω) (ω k) := rfl

/-- Identification of `wrBranchDissipated` at `k + 1` with `wrWordDissipated` on the
length-`k + 1` prefix. -/
theorem wrBranchDissipated_succ_eq_wrWordDissipated (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (k : ℕ) :
    wrBranchDissipated R₀ P ω (k + 1) =
      wrWordDissipated R₀ P (ProbabilityTheory.prefixList (k + 1) ω) := by
  rw [wrBranchDissipated_succ, ProbabilityTheory.prefixList_succ, wrWordDissipated_append_singleton]

private lemma wrBranchResidual_eq_wrSeq (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (n : ℕ) :
    wrBranchResidual R₀ P ω n = wrSeq R₀ (fun k ↦ P (ω k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrBranchResidual_succ, wrSeq_succ, ih]

private lemma wrBranchDissipated_succ_eq_wrSeqDiss (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (k : ℕ) :
    wrBranchDissipated R₀ P ω (k + 1) = wrSeqDiss R₀ (fun n ↦ P (ω n)) k := by
  rw [wrBranchDissipated_succ, wrDissipated_def, wrSeqDiss_def, ← wrBranchResidual_def,
    wrBranchResidual_eq_wrSeq]

/-- One-step difference along a branch: `R_n(ω) - R_{n+1}(ω) = D_{n+1}(ω)`. -/
theorem wrBranchResidual_sub_succ {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    wrBranchResidual R₀ P ω n - wrBranchResidual R₀ P ω (n + 1) =
      wrBranchDissipated R₀ P ω (n + 1) := by
  rw [wrBranchResidual_def, wrBranchResidual_def, ProbabilityTheory.prefixList_succ,
    wrBranchDissipated_succ]
  exact wrResidual_sub_append_singleton hR₀ hP _ (ω n)

/-- Along any branch `ω`, the residual sequence `n ↦ R_n(ω)` is antitone in the Loewner order. -/
theorem wrBranchResidual_antitone {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) :
    Antitone (wrBranchResidual R₀ P ω) := by
  intro a b hab
  simp_rw [wrBranchResidual_eq_wrSeq]
  exact wrSeq_antitone hR₀ (fun k ↦ hP (ω k)) hab

/-- Every branch residual `R_n(ω)` is nonnegative in the Loewner order. -/
theorem wrBranchResidual_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    0 ≤ wrBranchResidual R₀ P ω n :=
  wrResidual_nonneg hR₀ hP _

/-- Every branch residual `R_n(ω)` is bounded above by `R₀`. -/
theorem wrBranchResidual_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    wrBranchResidual R₀ P ω n ≤ R₀ :=
  wrResidual_le_init hR₀ hP _

/-- Every branch dissipated operator `D_k(ω)` is nonnegative in the Loewner order. -/
theorem wrBranchDissipated_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (k : ℕ) :
    0 ≤ wrBranchDissipated R₀ P ω k := by
  cases k with
  | zero => simp
  | succ k => exact wrDissipated_nonneg R₀ _ (hP (ω k))

/-- The boundary residual operator `R_∞(ω)` obtained as the strong operator topology limit of
`n ↦ R_n(ω)` along branch `ω`. -/
noncomputable def wrLimit (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (ω : ℕ → Fin m) :
    H →L[ℂ] H :=
  wrSeqLimit R₀ (fun k ↦ P (ω k))

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrLimit`. -/
theorem wrLimit_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (ω : ℕ → Fin m) :
    wrLimit R₀ P ω = wrSeqLimit R₀ (fun k ↦ P (ω k)) := rfl

/-- The boundary operator `R_∞(ω)` is nonnegative in the Loewner order. -/
theorem wrLimit_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) : 0 ≤ wrLimit R₀ P ω :=
  wrSeqLimit_nonneg hR₀ (fun k ↦ hP (ω k))

/-- The boundary operator `R_∞(ω)` satisfies `R_∞(ω) ≤ R_n(ω)` for every `n`. -/
theorem wrLimit_le_wrBranchResidual {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    wrLimit R₀ P ω ≤ wrBranchResidual R₀ P ω n := by
  rw [wrLimit_def, wrBranchResidual_eq_wrSeq]
  exact wrSeqLimit_le_wrSeq hR₀ (fun k ↦ hP (ω k)) n

/-- The boundary operator `R_∞(ω)` satisfies `R_∞(ω) ≤ R₀`. -/
theorem wrLimit_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) : wrLimit R₀ P ω ≤ R₀ := by
  simpa using wrLimit_le_wrBranchResidual hR₀ hP ω 0

/-- Strong operator topology convergence `R_n(ω) x → R_∞(ω) x` for every vector `x : H`. -/
theorem tendsto_wrBranchResidual_sot {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    Tendsto (fun n ↦ wrBranchResidual R₀ P ω n x) atTop (𝓝 (wrLimit R₀ P ω x)) := by
  simp_rw [wrBranchResidual_eq_wrSeq]
  exact tendsto_wrSeq_sot hR₀ (fun k ↦ hP (ω k)) x

/-- Existence and uniqueness of the positive strong operator limit `R_∞(ω)` along branch `ω`. -/
theorem existsUnique_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) :
    ∃! L : H →L[ℂ] H, 0 ≤ L ∧ ∀ x, Tendsto (fun n ↦ wrBranchResidual R₀ P ω n x) atTop (𝓝 (L x)) :=
  ⟨wrLimit R₀ P ω, ⟨wrLimit_nonneg hR₀ hP ω, tendsto_wrBranchResidual_sot hR₀ hP ω⟩,
    fun _ ⟨_, hL⟩ ↦ ContinuousLinearMap.ext fun x ↦
      tendsto_nhds_unique (hL x) (tendsto_wrBranchResidual_sot hR₀ hP ω x)⟩

/-- Norm convergence `‖R_n(ω) x - R_∞(ω) x‖ → 0` for every vector `x : H`. -/
theorem tendsto_norm_wrBranchResidual_sub_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    Tendsto (fun n ↦ ‖wrBranchResidual R₀ P ω n x - wrLimit R₀ P ω x‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_wrBranchResidual_sot hR₀ hP ω x)

/-- Along any branch `ω`, the scalar quadratic form `n ↦ re ⟪x, R_n(ω) x⟫` is decreasing. -/
theorem antitone_re_inner_wrBranchResidual {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    Antitone (fun n ↦ RCLike.re ⟪x, wrBranchResidual R₀ P ω n x⟫_ℂ) := by
  intro a b hab
  have hdiff : 0 ≤ wrBranchResidual R₀ P ω a - wrBranchResidual R₀ P ω b :=
    sub_nonneg.mpr (wrBranchResidual_antitone hR₀ hP ω hab)
  have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hdiff).re_inner_nonneg_right x
  simp only [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hre
  exact hre

/-- Along any branch `ω`, the scalar quadratic form `re ⟪x, R_n(ω) x⟫` converges to
`re ⟪x, R_∞(ω) x⟫`. -/
theorem tendsto_re_inner_wrBranchResidual {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    Tendsto (fun n ↦ RCLike.re ⟪x, wrBranchResidual R₀ P ω n x⟫_ℂ) atTop
      (𝓝 (RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ)) :=
  ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := x)).inner (tendsto_wrBranchResidual_sot hR₀ hP ω x))

/-- Finite telescoping identity along a branch: `∑ k ∈ Icc 1 n, D_k(ω) = R₀ - R_n(ω)`. -/
theorem sum_wrBranchDissipated_eq_sub {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k = R₀ - wrBranchResidual R₀ P ω n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, ← wrBranchResidual_sub_succ hR₀ hP ω n]
    abel

/-- Finite partial sums over `range (n + 1)` also telescope to `R₀ - R_n(ω)`. -/
theorem sum_wrBranchDissipated_range_succ_eq_sub {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), wrBranchDissipated R₀ P ω k = R₀ - wrBranchResidual R₀ P ω n := by
  have hshift : ∑ k ∈ Finset.range (n + 1), wrBranchDissipated R₀ P ω k =
      ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert hnot, add_comm]
  rw [hshift, sum_wrBranchDissipated_eq_sub hR₀ hP ω n]

/-- The partial sums `n ↦ ∑ k ∈ Icc 1 n, D_k(ω)` are increasing in the Loewner order. -/
theorem monotone_sum_wrBranchDissipated {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) :
    Monotone (fun n ↦ ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun k _ _ ↦ wrBranchDissipated_nonneg hP ω k

/-- Every finite partial sum `∑ k ∈ Icc 1 n, D_k(ω)` is bounded above by `R₀`. -/
theorem sum_wrBranchDissipated_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k ≤ R₀ := by
  rw [sum_wrBranchDissipated_eq_sub hR₀ hP ω n]
  exact sub_le_self R₀ (wrBranchResidual_nonneg hR₀ hP ω n)

/-- **Infinite-path energy decomposition**: for any branch `ω` and vector `x : H`, the dissipated
series `∑ k, D_k(ω) x` is strongly (and unconditionally) summable to `(R₀ - R_∞(ω)) x`. -/
theorem hasSum_wrBranchDissipated_sot {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    HasSum (fun k ↦ wrBranchDissipated R₀ P ω k x) ((R₀ - wrLimit R₀ P ω) x) := by
  have hseq : HasSum (fun k ↦ wrBranchDissipated R₀ P ω (k + 1) x) ((R₀ - wrLimit R₀ P ω) x) := by
    simp_rw [wrBranchDissipated_succ_eq_wrSeqDiss]
    exact hasSum_wrSeqDiss_sot hR₀ (fun n ↦ hP (ω n)) x
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, wrBranchDissipated_zero,
    zero_apply, sub_zero]
  exact hseq

/-- Strong operator topology convergence of `R_∞(ω) + ∑ k ∈ Icc 1 n, D_k(ω)` to `R₀`. -/
theorem tendsto_add_sum_wrBranchDissipated_sot {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    Tendsto (fun n ↦ (wrLimit R₀ P ω + ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k) x)
      atTop (𝓝 (R₀ x)) := by
  have hcongr : (fun n ↦ (wrLimit R₀ P ω + ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k) x) =
      fun n ↦ wrLimit R₀ P ω x + R₀ x - wrBranchResidual R₀ P ω n x := by
    ext n
    rw [add_apply, sum_wrBranchDissipated_eq_sub hR₀ hP ω n, sub_apply]
    abel
  rw [hcongr]
  have hlim : Tendsto (fun n ↦ wrLimit R₀ P ω x + R₀ x - wrBranchResidual R₀ P ω n x) atTop
      (𝓝 (wrLimit R₀ P ω x + R₀ x - wrLimit R₀ P ω x)) :=
    tendsto_const_nhds.sub (tendsto_wrBranchResidual_sot hR₀ hP ω x)
  simpa only [add_sub_cancel_left] using hlim

/-- Scalar step-`k` dissipated energy `d_k(ω, x) := re ⟪x, D_k(ω) x⟫` along branch `ω`. -/
noncomputable def wrScalarDiss (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (ω : ℕ → Fin m) (k : ℕ) : ℝ :=
  RCLike.re ⟪x, wrBranchDissipated R₀ P ω k x⟫_ℂ

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrScalarDiss`. -/
theorem wrScalarDiss_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H)
    (ω : ℕ → Fin m) (k : ℕ) :
    wrScalarDiss R₀ P x ω k = RCLike.re ⟪x, wrBranchDissipated R₀ P ω k x⟫_ℂ := rfl

@[simp, grind =]
theorem wrScalarDiss_zero (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (x : H) (ω : ℕ → Fin m) :
    wrScalarDiss R₀ P x ω 0 = 0 := by
  simp [wrScalarDiss_def]

/-- Every scalar dissipated quantity `wrScalarDiss R₀ P x ω k` is nonnegative. -/
theorem wrScalarDiss_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (x : H) (ω : ℕ → Fin m) (k : ℕ) :
    0 ≤ wrScalarDiss R₀ P x ω k :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (wrBranchDissipated_nonneg hP ω k)).re_inner_nonneg_right x

/-- Scalar energy decomposition along any branch:
`HasSum (d_k(ω, x)) (re ⟪x, R₀ x⟫ - re ⟪x, R_∞(ω) x⟫)`. -/
theorem hasSum_wrScalarDiss {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    HasSum (fun k ↦ wrScalarDiss R₀ P x ω k)
      (RCLike.re ⟪x, R₀ x⟫_ℂ - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) := by
  let L : H →L[ℝ] ℝ := (RCLike.reCLM (K := ℂ)).comp ((innerSL ℂ x).restrictScalars ℝ)
  have hsum := (hasSum_wrBranchDissipated_sot hR₀ hP ω x).map L L.continuous
  simpa only [L, wrScalarDiss_def, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_restrictScalars', Function.comp_def, innerSL_apply_apply,
    RCLike.reCLM_apply, sub_apply, inner_sub_right, map_sub] using hsum

/-- Summability of the scalar dissipated energy sequence `k ↦ d_k(ω, x)`. -/
theorem summable_wrScalarDiss {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    Summable (fun k ↦ wrScalarDiss R₀ P x ω k) :=
  (hasSum_wrScalarDiss hR₀ hP ω x).summable

/-- Scalar energy series identity `∑' k, d_k(ω, x) = re ⟪x, R₀ x⟫ - re ⟪x, R_∞(ω) x⟫`. -/
theorem tsum_wrScalarDiss {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀)
    (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (x : H) :
    ∑' k, wrScalarDiss R₀ P x ω k =
      RCLike.re ⟪x, R₀ x⟫_ℂ - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ :=
  (hasSum_wrScalarDiss hR₀ hP ω x).tsum_eq

/-- Bundled pathwise energy decomposition for the weighted residual energy tree: combines
tree and branch monotonicity, existence and uniqueness of strong operator limits `R_∞(ω)`,
strong operator summability of dissipated pieces, and the scalar energy series identity. -/
theorem thm_b_1_pathwise_energy_decomposition {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) :
    ((∀ (w : List (Fin m)) (j : Fin m),
        wrResidual R₀ P (w ++ [j]) ≤ wrResidual R₀ P w ∧
          wrDissipated R₀ P w j ≤ wrResidual R₀ P w) ∧
      (∀ {w₁ w₂ : List (Fin m)}, w₁ <+: w₂ → wrResidual R₀ P w₂ ≤ wrResidual R₀ P w₁) ∧
      (∀ ω : ℕ → Fin m, Antitone (wrBranchResidual R₀ P ω) ∧
        ∀ n, 0 ≤ wrBranchResidual R₀ P ω n ∧ wrBranchResidual R₀ P ω n ≤ R₀)) ∧
    ((∀ ω : ℕ → Fin m,
      (∃! L : H →L[ℂ] H, 0 ≤ L ∧
        ∀ x, Tendsto (fun n ↦ wrBranchResidual R₀ P ω n x) atTop (𝓝 (L x))) ∧
      (∀ x : H,
        Tendsto (fun n ↦ ‖wrBranchResidual R₀ P ω n x - wrLimit R₀ P ω x‖) atTop (𝓝 0) ∧
        Antitone (fun n ↦ RCLike.re ⟪x, wrBranchResidual R₀ P ω n x⟫_ℂ) ∧
        Tendsto (fun n ↦ RCLike.re ⟪x, wrBranchResidual R₀ P ω n x⟫_ℂ) atTop
          (𝓝 (RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ))))) ∧
    ((∀ ω : ℕ → Fin m,
      (∀ x : H,
        HasSum (fun k ↦ wrBranchDissipated R₀ P ω (k + 1) x) ((R₀ - wrLimit R₀ P ω) x)) ∧
      Monotone (fun n ↦ ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k) ∧
      ∀ n, 0 ≤ ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k ∧
        ∑ k ∈ Finset.Icc 1 n, wrBranchDissipated R₀ P ω k ≤ R₀)) ∧
    (∀ (ω : ℕ → Fin m) (x : H),
      (∀ k, 0 ≤ wrScalarDiss R₀ P x ω k) ∧
      HasSum (fun k ↦ wrScalarDiss R₀ P x ω (k + 1))
        (RCLike.re ⟪x, R₀ x⟫_ℂ - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) ∧
      ∑' k, wrScalarDiss R₀ P x ω (k + 1) =
        RCLike.re ⟪x, R₀ x⟫_ℂ - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) := by
  refine ⟨⟨fun w j ↦ ⟨wrResidual_append_singleton_le hR₀ hP w j, wrDissipated_le hR₀ hP w j⟩,
    fun h ↦ wrResidual_antitone_isPrefix hR₀ hP h,
    fun ω ↦ ⟨wrBranchResidual_antitone hR₀ hP ω,
      fun n ↦ ⟨wrBranchResidual_nonneg hR₀ hP ω n, wrBranchResidual_le_init hR₀ hP ω n⟩⟩⟩, ?_,
    ?_, ?_⟩
  · intro ω
    exact ⟨existsUnique_wrLimit hR₀ hP ω, fun x ↦
      ⟨tendsto_norm_wrBranchResidual_sub_wrLimit hR₀ hP ω x,
        antitone_re_inner_wrBranchResidual hR₀ hP ω x,
        tendsto_re_inner_wrBranchResidual hR₀ hP ω x⟩⟩
  · intro ω
    refine ⟨fun x ↦ ?_, monotone_sum_wrBranchDissipated hP ω,
      fun n ↦ ⟨Finset.sum_nonneg fun k _ ↦ wrBranchDissipated_nonneg hP ω k,
        sum_wrBranchDissipated_le_init hR₀ hP ω n⟩⟩
    simpa only [Finset.sum_range_one, wrBranchDissipated_zero, zero_apply, sub_zero] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_wrBranchDissipated_sot hR₀ hP ω x)
  · intro ω x
    have hsum1 : HasSum (fun k ↦ wrScalarDiss R₀ P x ω (k + 1))
        (RCLike.re ⟪x, R₀ x⟫_ℂ - RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ) := by
      simpa only [Finset.sum_range_one, wrScalarDiss_zero, sub_zero] using
        (hasSum_nat_add_iff' 1).mpr (hasSum_wrScalarDiss hR₀ hP ω x)
    exact ⟨fun k ↦ wrScalarDiss_nonneg hP x ω k, hsum1, hsum1.tsum_eq⟩

end PathwiseDecomposition

/-! ### 5. Initial Support and Leakage Predicate -/

section SupportAndLeakage

/-- The initial support subspace `H₀ := \overline{\mathrm{ran}}(R₀^{1/2})` of the WR flow. -/
noncomputable def wrInitialSupport (R₀ : H →L[ℂ] H) : Submodule ℂ H :=
  R₀.posSqrt.range.topologicalClosure

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrInitialSupport`. -/
theorem wrInitialSupport_def (R₀ : H →L[ℂ] H) :
    wrInitialSupport R₀ = R₀.posSqrt.range.topologicalClosure := rfl

/-- Membership in `wrInitialSupport R₀` is membership in `closure (Set.range R₀.posSqrt)`. -/
theorem mem_wrInitialSupport_iff {R₀ : H →L[ℂ] H} {v : H} :
    v ∈ wrInitialSupport R₀ ↔ v ∈ closure (Set.range R₀.posSqrt) := by
  simp only [wrInitialSupport_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe]

/-- For `0 ≤ R₀`, `wrInitialSupport R₀` coincides with the orthogonal complement of `R₀.ker`. -/
theorem wrInitialSupport_eq_ker_orthogonal {R₀ : H →L[ℂ] H} (hR₀ : 0 ≤ R₀) :
    wrInitialSupport R₀ = R₀.kerᗮ :=
  ContinuousLinearMap.topologicalClosure_range_posSqrt hR₀

/-- Every vector `R₀.posSqrt x` lies in the initial support `wrInitialSupport R₀`. -/
theorem posSqrt_apply_mem_wrInitialSupport (R₀ : H →L[ℂ] H) (x : H) :
    R₀.posSqrt x ∈ wrInitialSupport R₀ :=
  Submodule.le_topologicalClosure _ ⟨x, rfl⟩

/-- If `0 ≤ R ≤ R₀`, then `R.posSqrt x` lies in `wrInitialSupport R₀`. -/
theorem posSqrt_apply_mem_wrInitialSupport_of_le {R R₀ : H →L[ℂ] H} (hR : 0 ≤ R) (hle : R ≤ R₀)
    (x : H) : R.posSqrt x ∈ wrInitialSupport R₀ := by
  have hR₀ : 0 ≤ R₀ := hR.trans hle
  rw [wrInitialSupport_eq_ker_orthogonal hR₀]
  have hker : R₀.ker ≤ R.ker := by
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    have hre0 : RCLike.re ⟪R₀ y, y⟫_ℂ = 0 := by rw [hy, inner_zero_left, map_zero]
    have hle_re : RCLike.re ⟪R y, y⟫_ℂ ≤ RCLike.re ⟪R₀ y, y⟫_ℂ := by
      have hpos :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).re_inner_nonneg_left y
      simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg] at hpos
      exact hpos
    have hnonneg_re : 0 ≤ RCLike.re ⟪R y, y⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hR).re_inner_nonneg_left y
    have hnorm : ‖R.posSqrt y‖ ^ 2 = 0 := by
      rw [ContinuousLinearMap.norm_posSqrt_apply_sq hR]
      linarith
    have hsq0 : R.posSqrt y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hR y, hsq0, map_zero]
  have hsub : R.kerᗮ ≤ R₀.kerᗮ := Submodule.orthogonal_le hker
  rw [← ContinuousLinearMap.topologicalClosure_range_posSqrt hR] at hsub
  exact hsub (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)

/-- Every evolving vector `(wrResidual R₀ P w).posSqrt x` lies in `wrInitialSupport R₀`. -/
theorem wrResidual_posSqrt_apply_mem_wrInitialSupport {m : ℕ} {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (w : List (Fin m)) (x : H) :
    (wrResidual R₀ P w).posSqrt x ∈ wrInitialSupport R₀ :=
  posSqrt_apply_mem_wrInitialSupport_of_le (wrResidual_nonneg hR₀ hP w)
    (wrResidual_le_init hR₀ hP w) x

/-- If `0 ≤ R₀` and `R₀ ≠ 0`, then the initial support `wrInitialSupport R₀` is nontrivial. -/
theorem wrInitialSupport_ne_bot_of_ne_zero {R₀ : H →L[ℂ] H} (hR₀ : 0 ≤ R₀) (hne : R₀ ≠ 0) :
    wrInitialSupport R₀ ≠ ⊥ := by
  intro hbot
  apply hne
  ext x
  have hx : R₀.posSqrt x = 0 := by
    rw [← Submodule.mem_bot (R := ℂ), ← hbot]
    exact posSqrt_apply_mem_wrInitialSupport R₀ x
  rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hR₀ x, hx, map_zero, zero_apply]

/-- The **uniform leakage condition** with margin `α > 0`: on the initial support `H₀`, the sum
of the projections satisfies `∑ j, re ⟪v, P j v⟫ ≥ α ‖v‖²`. -/
def HasLeakage {m : ℕ} (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (α : ℝ) : Prop :=
  0 < α ∧ ∀ v ∈ wrInitialSupport R₀, α * ‖v‖ ^ 2 ≤ ∑ j, RCLike.re ⟪v, P j v⟫_ℂ

/-- Definitional unfolding of `Papers.arxiv_2601_00349.HasLeakage`. -/
theorem hasLeakage_def {m : ℕ} (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (α : ℝ) :
    HasLeakage R₀ P α =
      (0 < α ∧ ∀ v ∈ wrInitialSupport R₀, α * ‖v‖ ^ 2 ≤ ∑ j, RCLike.re ⟪v, P j v⟫_ℂ) := rfl

/-- Characterization of `HasLeakage R₀ P α`. -/
@[simp, grind =]
theorem hasLeakage_iff {m : ℕ} (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (α : ℝ) :
    HasLeakage R₀ P α ↔
      0 < α ∧ ∀ v ∈ wrInitialSupport R₀, α * ‖v‖ ^ 2 ≤ ∑ j, RCLike.re ⟪v, P j v⟫_ℂ :=
  Iff.rfl

/-- **Fusion-frame equivalence**: when every `P j` is a star projection, `HasLeakage R₀ P α` holds
if and only if `0 < α` and `α ‖v‖² ≤ ∑ j, ‖P j v‖² ≤ m ‖v‖²` for every `v ∈ wrInitialSupport R₀`. -/
theorem hasLeakage_iff_sum_norm_sq {m : ℕ} {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (α : ℝ) :
    HasLeakage R₀ P α ↔
      0 < α ∧ ∀ v ∈ wrInitialSupport R₀,
        α * ‖v‖ ^ 2 ≤ ∑ j, ‖P j v‖ ^ 2 ∧ ∑ j, ‖P j v‖ ^ 2 ≤ (m : ℝ) * ‖v‖ ^ 2 := by
  have hnorm_eq : ∀ v (j : Fin m), RCLike.re ⟪v, P j v⟫_ℂ = ‖P j v‖ ^ 2 :=
    fun v j ↦ re_inner_starProjection_eq_norm_sq (hP j) v
  have hupper : ∀ v : H, ∑ j, ‖P j v‖ ^ 2 ≤ (m : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    calc ∑ j : Fin m, ‖P j v‖ ^ 2
        ≤ ∑ _j : Fin m, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : ‖P j v‖ ≤ ‖v‖ := by
            have hnorm_le : ‖P j‖ ≤ 1 := (hP j).norm_le
            simpa only [one_mul] using (P j).le_of_opNorm_le hnorm_le v
          exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
      _ = (m : ℝ) * ‖v‖ ^ 2 := by simp
  rw [hasLeakage_iff]
  constructor
  · rintro ⟨hα, hlow⟩
    refine ⟨hα, fun v hv ↦ ⟨?_, hupper v⟩⟩
    simpa only [hnorm_eq v] using hlow v hv
  · rintro ⟨hα, hbounds⟩
    refine ⟨hα, fun v hv ↦ ?_⟩
    simpa only [hnorm_eq v] using (hbounds v hv).1

/-- When `0 ≤ R₀`, `R₀ ≠ 0`, and each `P j` is a star projection, any leakage margin `α` satisfies
`α ≤ m`. -/
theorem HasLeakage.le_natCast {m : ℕ} {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} {α : ℝ}
    (hR₀ : 0 ≤ R₀) (hne : R₀ ≠ 0) (hP : ∀ j, IsStarProjection (P j))
    (hL : HasLeakage R₀ P α) : α ≤ m := by
  have hne_bot : wrInitialSupport R₀ ≠ ⊥ := wrInitialSupport_ne_bot_of_ne_zero hR₀ hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hbounds := ((hasLeakage_iff_sum_norm_sq hP α).mp hL).2 v hv
  have hle : α * ‖v‖ ^ 2 ≤ (m : ℝ) * ‖v‖ ^ 2 := hbounds.1.trans hbounds.2
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  exact le_of_mul_le_mul_right hle hvpos

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: complementary coordinate star projections
satisfy `HasLeakage 1 P 1` with `P 0 ≠ 0`, `P 1 ≠ 0`, and exhaust the residual in two steps. -/
theorem exists_hasLeakage_witness :
    ∃ (P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      (∀ j, IsStarProjection (P j)) ∧ P 0 ≠ 0 ∧ P 1 ≠ 0 ∧
        HasLeakage (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P 1 ∧
        wrResidual (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P [0, 1] = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Fin.cons U.starProjection (Fin.cons Uᗮ.starProjection finZeroElim)
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have he₀_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
  have he₁_mem : e₁ ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hP0_ne : P 0 ≠ 0 := by
    intro h
    have h0 := congr($h e₀)
    have hp0 : U.starProjection e₀ = e₀ := U.starProjection_eq_self_iff.mpr he₀_mem
    have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
    simp only [P, Fin.cons_zero, hp0, zero_apply] at h0
    rw [h0, norm_zero] at he0_norm
    norm_num at he0_norm
  have hP1_ne : P 1 ≠ 0 := by
    intro h
    have h1 := congr($h e₁)
    have hp1 : Uᗮ.starProjection e₁ = e₁ := Uᗮ.starProjection_eq_self_iff.mpr he₁_mem
    have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
    simp only [P, Fin.cons_one, Fin.cons_zero, hp1, zero_apply] at h1
    rw [h1, norm_zero] at he1_norm
    norm_num at he1_norm
  have hsum_proj : P 0 + P 1 = 1 := by
    ext x
    simp [P]
  have hleak : HasLeakage (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P 1 := by
    rw [hasLeakage_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [Fin.sum_univ_two, one_mul, ← map_add, ← inner_add_right, ← add_apply,
      hsum_proj, one_apply_eq_self, inner_self_eq_norm_sq]
  have hres01 :
      wrResidual (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P [0, 1] = 0 := by
    have hstep0 : wrStep (P 0) 1 = P 1 := by
      rw [wrStep_def, ContinuousLinearMap.posSqrt_one]
      change 1 * (1 - P 0) * 1 = P 1
      rw [one_mul, mul_one]
      exact sub_eq_of_eq_add (by rw [← hsum_proj, add_comm])
    have hstep1 : wrStep (P 1) (P 1) = 0 := by
      rw [wrStep_def, ContinuousLinearMap.posSqrt_of_isStarProjection (hP 1)]
      change P 1 * (1 - P 1) * P 1 = 0
      rw [(hP 1).mul_one_sub_self, zero_mul]
    change wrResidual 1 P ([] ++ [0] ++ [1]) = 0
    rw [wrResidual_append_singleton, wrResidual_append_singleton, wrResidual_nil, hstep0, hstep1]
  exact ⟨P, hP, hP0_ne, hP1_ne, hleak, hres01⟩

end SupportAndLeakage

end Papers.arxiv_2601_00349
