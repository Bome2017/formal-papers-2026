module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14620.Truncation
public import Papers.arxiv_2610_14620.Algorithms
public import Papers.arxiv_2610_14620.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sparsified Power Method: Convergence Steps (Steps 1–3)

Formalizes the scaling invariance lemmas and Steps 1–3 of the convergence analysis of the
sparsified power method (`thm:main_thm`) from `arXiv:2610.14620`:

- **Scaling & Hermiticity**: `IsTopKTruncation.smul`, `IsTruncatedPowerStep.smul_real`,
  `IsTruncatedPowerSeq.smul_real`, `IsEigenSystem.isHermitian`.
- **Step 1**: `truncation_overlap_lower_bound` (`eq:normalized_truncation`, L875--962).
- **Step 2**: `sparsifiedPower_oneStep_progress` (`eq:spm_overlap_recursion`, L963--1028).
- **Step 3**: `two_mul_div_two_add_le_log_one_add`, `sparsifiedPower_reach_and_preserve`
  (`eq:spm_overlap_growth`, L1030--1059).

## Main declarations

- `IsTopKTruncation.smul`
- `IsTruncatedPowerStep.smul_real`
- `IsTruncatedPowerSeq.smul_real`
- `IsEigenSystem.isHermitian`
- `truncation_overlap_lower_bound`
- `sparsifiedPower_oneStep_progress`
- `two_mul_div_two_add_le_log_one_add`
- `sparsifiedPower_reach_and_preserve`

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 5 (`sec:analysis_sparsified_power`, L871--1059): scaling reduction, Step 1
    (`eq:simple_bound`, `eq:normalized_truncation`), Step 2 (`eq:spm_overlap_region`,
    `eq:spm_overlap_recursion`), Step 3 (`eq:spm_overlap_growth`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Scaling Invariance and Hermiticity from an Eigensystem -/

section ScalingAndHermitian

/-- Any scalar multiple preserves `IsTopKTruncation`. -/
theorem IsTopKTruncation.smul {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {m : ℕ} (c : 𝕜)
    {y z : EuclideanSpace 𝕜 ι} (hz : IsTopKTruncation m y z) :
    IsTopKTruncation m (c • y) (c • z) := by
  rw [isTopKTruncation_def] at hz ⊢
  rcases hz with ⟨S, hcard, hmax, hmem, hnot⟩
  refine ⟨S, hcard, ?_, ?_, ?_⟩
  · intro i hi j hj
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax i hi j hj) (norm_nonneg c)
  · intro i hi
    simp [hmem i hi]
  · intro i hi
    simp [hnot i hi]

/-- Scaling a matrix `A` by any nonzero real `c : ℝ` preserves `IsTruncatedPowerStep` up to signs
`(±1)`. -/
theorem IsTruncatedPowerStep.smul_real {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {m : ℕ} {x x' : EuclideanSpace 𝕜 ι}
    (hstep : IsTruncatedPowerStep A m x x') {c : ℝ} (hc : c ≠ 0) (s : ℝ) (hs : |s| = 1) :
    let s' : ℝ := if 0 < c then s else -s
    IsTruncatedPowerStep ((c : 𝕜) • A) m ((s : 𝕜) • x) ((s' : 𝕜) • x') := by
  intro s'
  rw [isTruncatedPowerStep_def] at hstep ⊢
  rcases hstep with ⟨z, hz, hx'⟩
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, abs_zero] at hs; norm_num at hs
  have hcs_ne : c * s ≠ 0 := mul_ne_zero hc hs_ne
  have habs_cs_pos : 0 < |c * s| := abs_pos.mpr hcs_ne
  have hlin : ((c : 𝕜) • A).toEuclideanLin ((s : 𝕜) • x) =
      ((c * s : ℝ) : 𝕜) • A.toEuclideanLin x := by
    rw [smul_toEuclideanLin, map_smul, smul_smul, ← RCLike.ofReal_mul]
  have hs'_eq : c * s / |c * s| = s' := by
    dsimp [s']
    rw [abs_mul, hs, mul_one]
    split_ifs with hpos
    · rw [abs_of_pos hpos, mul_comm c s, mul_div_cancel_right₀ s hpos.ne']
    · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
      rw [abs_of_neg hneg]
      field_simp [hneg.ne']
  refine ⟨((c * s : ℝ) : 𝕜) • z, ?_, ?_⟩
  · rw [hlin]
    exact hz.smul ((c * s : ℝ) : 𝕜)
  · by_cases hz0 : z = 0
    · simp [hx', hz0]
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have hznorm : ‖((c * s : ℝ) : 𝕜) • z‖ = |c * s| * ‖z‖ := by
        rw [norm_smul, RCLike.norm_ofReal]
      rw [hx', hznorm, smul_smul, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_inv,
        ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      congr 1
      apply congrArg (fun r : ℝ ↦ (r : 𝕜))
      rw [← hs'_eq]
      field_simp [habs_cs_pos.ne', hnz]

/-- Scaling a matrix `A` by any nonzero real `c : ℝ` maps any truncated power sequence `x` for `A`
to a truncated power sequence `x'` for `(c : 𝕜) • A` differing only by signs `(±1)^t`. -/
theorem IsTruncatedPowerSeq.smul_real {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {m : ℕ} {x₀ : EuclideanSpace 𝕜 ι} {x : ℕ → EuclideanSpace 𝕜 ι}
    (hx : IsTruncatedPowerSeq A m x₀ x) {c : ℝ} (hc : c ≠ 0) :
    let s : ℝ := if 0 < c then 1 else -1
    let x' : ℕ → EuclideanSpace 𝕜 ι := fun t ↦ ((s ^ t : ℝ) : 𝕜) • x t
    IsTruncatedPowerSeq ((c : 𝕜) • A) m x₀ x' ∧
      ∀ t : ℕ, ‖x' t‖ = ‖x t‖ ∧ vecNnz (x' t) = vecNnz (x t) ∧
        ∀ v : EuclideanSpace 𝕜 ι, ‖⟪v, x' t⟫_𝕜‖ = ‖⟪v, x t⟫_𝕜‖ := by
  intro s x'
  rw [isTruncatedPowerSeq_def] at hx ⊢
  have hs_abs : |s| = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hs_pow_abs : ∀ t : ℕ, |s ^ t| = 1 := fun t ↦ by rw [abs_pow, hs_abs, one_pow]
  have hs_pow_ne : ∀ t : ℕ, s ^ t ≠ 0 := fun t h0 ↦ by
    have := hs_pow_abs t
    rw [h0, abs_zero] at this
    norm_num at this
  refine ⟨⟨?_, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · dsimp [x']
    rw [pow_zero, RCLike.ofReal_one, one_smul, hx.1]
  · have hstep := IsTruncatedPowerStep.smul_real (hx.2 t) hc (s ^ t) (hs_pow_abs t)
    have hs_next : (if 0 < c then s ^ t else -(s ^ t)) = s ^ (t + 1) := by
      dsimp [s]
      split_ifs <;> simp [pow_succ]
    dsimp only [x']
    rwa [hs_next] at hstep
  · refine ⟨?_, ?_, fun v ↦ ?_⟩
    · dsimp [x']
      rw [norm_smul, RCLike.norm_ofReal, hs_pow_abs, one_mul]
    · dsimp [x']
      rw [vecNnz_def, vecNnz_def,
        vecSupport_smul_of_ne_zero (RCLike.ofReal_ne_zero.mpr (hs_pow_ne t))]
    · dsimp [x']
      rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, hs_pow_abs, one_mul]

/-- An orthonormal eigenbasis with real eigenvalues implies `A` is Hermitian. -/
theorem IsEigenSystem.isHermitian {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hsys : IsEigenSystem A (Fintype.card ι) lam v) : A.IsHermitian := by
  rw [isEigenSystem_def] at hsys
  refine Matrix.isSymmetric_toEuclideanLin_iff.mp fun x y ↦ ?_
  have h1 : ⟪A.toEuclideanLin x, y⟫_𝕜 =
      ∑ i : Fin (Fintype.card ι), (lam i : 𝕜) * ⟪x, v i⟫_𝕜 * ⟪v i, y⟫_𝕜 := by
    rw [toEuclideanLin_eq_sum_eigenvector A v lam hsys.1 x, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  have h2 : ⟪x, A.toEuclideanLin y⟫_𝕜 =
      ∑ i : Fin (Fintype.card ι), (lam i : 𝕜) * ⟪x, v i⟫_𝕜 * ⟪v i, y⟫_𝕜 := by
    rw [toEuclideanLin_eq_sum_eigenvector A v lam hsys.1 y, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
    ring
  exact h1.trans h2.symm

end ScalingAndHermitian

/-! ### 2. Step 1: Effect of Truncation (`eq:normalized_truncation`) -/

section Step1

private def coordMask {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (T : Finset ι) (x : EuclideanSpace 𝕜 ι) : EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 fun i : ι ↦ if i ∈ T then x.ofLp i else 0

private lemma coordMask_apply {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (T : Finset ι) (x : EuclideanSpace 𝕜 ι) (i : ι) :
    (coordMask T x).ofLp i = if i ∈ T then x.ofLp i else 0 :=
  rfl

private lemma coordMask_sub {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (T : Finset ι) (x y : EuclideanSpace 𝕜 ι) :
    coordMask T (x - y) = coordMask T x - coordMask T y := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [PiLp.sub_apply, coordMask_apply, coordMask_apply, coordMask_apply, PiLp.sub_apply]
  by_cases hi : i ∈ T <;> simp [hi]

private lemma norm_sq_coordMask {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (T : Finset ι) (x : EuclideanSpace 𝕜 ι) :
    ‖coordMask T x‖ ^ 2 = ∑ i ∈ T, ‖x.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl T]
  have hcompl : ∑ i ∈ Tᶜ, ‖(coordMask T x).ofLp i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [coordMask_apply, Finset.mem_compl.mp hi]
  rw [hcompl, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [coordMask_apply, hi]

private lemma norm_coordMask_le_of_subset {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {T₁ T₂ : Finset ι} (hT : T₁ ⊆ T₂) (x : EuclideanSpace 𝕜 ι) :
    ‖coordMask T₁ x‖ ≤ ‖coordMask T₂ x‖ := by
  have hsq : ‖coordMask T₁ x‖ ^ 2 ≤ ‖coordMask T₂ x‖ ^ 2 := by
    rw [norm_sq_coordMask, norm_sq_coordMask]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_coordMask_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (T : Finset ι) (x : EuclideanSpace 𝕜 ι) : ‖coordMask T x‖ ≤ ‖x‖ := by
  have hsq : ‖coordMask T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_coordMask, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma inner_coordMask_split {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (K : Finset ι) (x y : EuclideanSpace 𝕜 ι) :
    ⟪x, y⟫_𝕜 = ⟪coordMask Kᶜ x, coordMask Kᶜ y⟫_𝕜 + ⟪coordMask K x, coordMask K y⟫_𝕜 := by
  simp only [PiLp.inner_apply]
  rw [← Finset.sum_add_sum_compl K, add_comm]
  congr 1
  · rw [← Finset.sum_add_sum_compl Kᶜ]
    have hzero : ∑ i ∈ Kᶜᶜ, ⟪(coordMask Kᶜ x).ofLp i, (coordMask Kᶜ y).ofLp i⟫_𝕜 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [coordMask_apply, Finset.mem_compl.mp hi]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [coordMask_apply, hi]
  · rw [← Finset.sum_add_sum_compl K]
    have hzero : ∑ i ∈ Kᶜ, ⟪(coordMask K x).ofLp i, (coordMask K y).ofLp i⟫_𝕜 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [coordMask_apply, Finset.mem_compl.mp hi]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [coordMask_apply, hi]

private lemma norm_sq_coordMask_split {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (K : Finset ι) (x : EuclideanSpace 𝕜 ι) :
    ‖x‖ ^ 2 = ‖coordMask Kᶜ x‖ ^ 2 + ‖coordMask K x‖ ^ 2 := by
  rw [norm_sq_coordMask, norm_sq_coordMask, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl K,
    add_comm]

private lemma one_sub_overlap_sq_le_norm_sub_sq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {v₁ z : EuclideanSpace 𝕜 ι} (hv₁ : ‖v₁‖ = 1) (hz : z ≠ 0) (γ : 𝕜) :
    1 - ‖⟪v₁, (‖z‖ : 𝕜)⁻¹ • z⟫_𝕜‖ ^ 2 ≤ ‖v₁ - γ • z‖ ^ 2 := by
  let zHat : EuclideanSpace 𝕜 ι := (‖z‖ : 𝕜)⁻¹ • z
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hzHat_norm : ‖zHat‖ = 1 := by
    dsimp [zHat]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hz),
      inv_mul_cancel₀ hnz]
  let a : 𝕜 := ⟪zHat, v₁⟫_𝕜
  let u : EuclideanSpace 𝕜 ι := v₁ - a • zHat
  have hu_orth : ⟪u, zHat⟫_𝕜 = 0 := by
    dsimp [u, a]
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hzHat_norm]
    simp [inner_conj_symm]
  have h1 : ‖v₁‖ ^ 2 = ‖u‖ ^ 2 + ‖a • zHat‖ ^ 2 := by
    have hinner : ⟪u, a • zHat⟫_𝕜 = 0 := by rw [inner_smul_right, hu_orth, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (a • zHat) hinner
    have huv : u + a • zHat = v₁ := by simp [u]
    rw [huv] at hpyth
    linarith only [hpyth, sq ‖v₁‖, sq ‖u‖, sq ‖a • zHat‖]
  have ha_norm : ‖a • zHat‖ = ‖⟪v₁, zHat⟫_𝕜‖ := by
    dsimp [a]
    rw [norm_smul, hzHat_norm, mul_one, ← inner_conj_symm, RCLike.norm_conj]
  have hdiff : v₁ - γ • z = u + (a - γ * (‖z‖ : 𝕜)) • zHat := by
    have hgz : (γ * (‖z‖ : 𝕜)) • zHat = γ • z := by
      dsimp [zHat]
      have hne : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnz
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    dsimp [u]
    rw [sub_smul, hgz]
    abel
  have h2 : ‖v₁ - γ • z‖ ^ 2 = ‖u‖ ^ 2 + ‖(a - γ * (‖z‖ : 𝕜)) • zHat‖ ^ 2 := by
    have hinner : ⟪u, (a - γ * (‖z‖ : 𝕜)) • zHat⟫_𝕜 = 0 := by
      rw [inner_smul_right, hu_orth, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u
      ((a - γ * (‖z‖ : 𝕜)) • zHat) hinner
    rw [← hdiff] at hpyth
    linarith only [hpyth, sq ‖v₁ - γ • z‖, sq ‖u‖, sq ‖(a - γ * (‖z‖ : 𝕜)) • zHat‖]
  rw [hv₁, one_pow, ha_norm] at h1
  have hu_eq : ‖u‖ ^ 2 = 1 - ‖⟪v₁, zHat⟫_𝕜‖ ^ 2 := by linarith only [h1]
  rw [h2, hu_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma bestSparseApproxSq_smul_unit {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 ι) {φ : 𝕜} (hφ : ‖φ‖ = 1) (k : ℕ) :
    bestSparseApproxSq (φ • v) k = bestSparseApproxSq v k := by
  have hφ_ne : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ]; exact one_ne_zero)
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [bestSparseApproxSq_def]
    have hne : {r : ℝ | ∃ w : EuclideanSpace 𝕜 ι, vecNnz w ≤ k ∧ r = ‖v - w‖ ^ 2}.Nonempty :=
      ⟨‖v‖ ^ 2, 0, by simp⟩
    refine le_csInf hne ?_
    rintro r ⟨w, hw, rfl⟩
    have hle := bestSparseApproxSq_le_norm_sub_sq (v := φ • v) (w := φ • w) (k := k)
      ((vecNnz_smul_le φ w).trans hw)
    have hnorm : ‖φ • v - φ • w‖ = ‖v - w‖ := by
      rw [← smul_sub, norm_smul, hφ, one_mul]
    rwa [hnorm] at hle
  · conv_rhs => rw [bestSparseApproxSq_def]
    have hne :
        {r : ℝ | ∃ w : EuclideanSpace 𝕜 ι, vecNnz w ≤ k ∧ r = ‖φ • v - w‖ ^ 2}.Nonempty :=
      ⟨‖φ • v‖ ^ 2, 0, by simp⟩
    refine le_csInf hne ?_
    rintro r ⟨w, hw, rfl⟩
    have hle := bestSparseApproxSq_le_norm_sub_sq (v := v) (w := φ⁻¹ • w) (k := k)
      ((vecNnz_smul_le φ⁻¹ w).trans hw)
    have hnorm : ‖v - φ⁻¹ • w‖ = ‖φ • v - w‖ := by
      calc
        ‖v - φ⁻¹ • w‖ = 1 * ‖v - φ⁻¹ • w‖ := (one_mul _).symm
        _ = ‖φ‖ * ‖v - φ⁻¹ • w‖ := by rw [hφ]
        _ = ‖φ • (v - φ⁻¹ • w)‖ := (norm_smul _ _).symm
        _ = ‖φ • v - w‖ := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hφ_ne, one_smul]
    rwa [hnorm] at hle

private lemma step1_k_term_bound {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {v₁' y w : EuclideanSpace 𝕜 ι} {K S : Finset ι} {u η Δk2 : ℝ}
    (hu_nn : 0 ≤ u) (h1u_nn : 0 ≤ 1 - u ^ 2) (hΔ_nn : 0 ≤ Δk2)
    (hwK_eq : coordMask K w = coordMask (K \ S) y)
    (hvy_sq : ‖v₁' - (u : 𝕜) • y‖ ^ 2 = 1 - u ^ 2)
    (hsimple : ‖coordMask (K \ S) y‖ ≤ η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) :
    2 * u * RCLike.re ⟪coordMask K v₁', coordMask K w⟫_𝕜 - u ^ 2 * ‖coordMask K w‖ ^ 2 ≤
      (2 * η * u + 5 * η ^ 2 * u ^ 2) * (1 - u ^ 2) +
        ((1 / 3 : ℝ) * u ^ 2 + 2 * η ^ 2 * u ^ 4) * Δk2 := by
  have hKS_v : coordMask K v₁' = coordMask (K \ S) v₁' + coordMask (K ∩ S) v₁' := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [PiLp.add_apply, coordMask_apply, coordMask_apply, coordMask_apply]
    by_cases hiK : i ∈ K <;> by_cases hiS : i ∈ S <;>
      simp [hiK, hiS, Finset.mem_sdiff, Finset.mem_inter]
  have hinter_disj : ⟪coordMask (K ∩ S) v₁', coordMask (K \ S) y⟫_𝕜 = 0 := by
    simp only [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hiK : i ∈ K <;> by_cases hiS : i ∈ S <;>
      simp [coordMask_apply, hiK, hiS, Finset.mem_sdiff, Finset.mem_inter]
  have hsmul_mask : coordMask (K \ S) ((u : 𝕜) • y) = (u : 𝕜) • coordMask (K \ S) y := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [coordMask_apply, PiLp.smul_apply, PiLp.smul_apply, coordMask_apply]
    by_cases hi : i ∈ K \ S <;> simp [hi]
  have hinner_id :
      ⟪coordMask K v₁', coordMask K w⟫_𝕜 =
        ⟪coordMask (K \ S) (v₁' - (u : 𝕜) • y), coordMask (K \ S) y⟫_𝕜 +
          ((u * ‖coordMask (K \ S) y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hwK_eq, hKS_v, inner_add_left, hinter_disj, add_zero, coordMask_sub, hsmul_mask,
      inner_sub_left, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K]
    norm_cast
    ring
  have hrew :
      2 * u * RCLike.re ⟪coordMask K v₁', coordMask K w⟫_𝕜 -
        u ^ 2 * ‖coordMask K w‖ ^ 2 =
          2 * u * RCLike.re ⟪coordMask (K \ S) (v₁' - (u : 𝕜) • y), coordMask (K \ S) y⟫_𝕜 +
            u ^ 2 * ‖coordMask (K \ S) y‖ ^ 2 := by
    rw [hinner_id, hwK_eq, map_add, RCLike.ofReal_re]
    ring
  have hcs :
      RCLike.re ⟪coordMask (K \ S) (v₁' - (u : 𝕜) • y), coordMask (K \ S) y⟫_𝕜 ≤
        Real.sqrt (1 - u ^ 2) * ‖coordMask (K \ S) y‖ := by
    calc
      RCLike.re ⟪coordMask (K \ S) (v₁' - (u : 𝕜) • y), coordMask (K \ S) y⟫_𝕜
          ≤ ‖⟪coordMask (K \ S) (v₁' - (u : 𝕜) • y), coordMask (K \ S) y⟫_𝕜‖ :=
            RCLike.re_le_norm _
      _ ≤ ‖coordMask (K \ S) (v₁' - (u : 𝕜) • y)‖ * ‖coordMask (K \ S) y‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖v₁' - (u : 𝕜) • y‖ * ‖coordMask (K \ S) y‖ := by
            gcongr
            exact norm_coordMask_le (K \ S) _
      _ = Real.sqrt (1 - u ^ 2) * ‖coordMask (K \ S) y‖ := by
            rw [← hvy_sq, Real.sqrt_sq (norm_nonneg _)]
  have hstep1 :
      2 * u * RCLike.re ⟪coordMask K v₁', coordMask K w⟫_𝕜 -
        u ^ 2 * ‖coordMask K w‖ ^ 2 ≤
          2 * u * Real.sqrt (1 - u ^ 2) * ‖coordMask (K \ S) y‖ +
            u ^ 2 * ‖coordMask (K \ S) y‖ ^ 2 := by
    rw [hrew]
    have h1 : 2 * u * RCLike.re ⟪coordMask (K \ S) (v₁' - (u : 𝕜) • y),
          coordMask (K \ S) y⟫_𝕜 ≤
        2 * u * (Real.sqrt (1 - u ^ 2) * ‖coordMask (K \ S) y‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith only [h1]
  have hstep2 :
      2 * u * Real.sqrt (1 - u ^ 2) * ‖coordMask (K \ S) y‖ +
        u ^ 2 * ‖coordMask (K \ S) y‖ ^ 2 ≤
          2 * u * Real.sqrt (1 - u ^ 2) * (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) +
            u ^ 2 * (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) ^ 2 := by
    gcongr
  have h1u_sq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u_nn
  have hΔ_sq : Real.sqrt Δk2 ^ 2 = Δk2 := Real.sq_sqrt hΔ_nn
  have hcross1 :
      2 * η * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2 ≤
        3 * η ^ 2 * u ^ 2 * (1 - u ^ 2) + (1 / 3 : ℝ) * u ^ 2 * Δk2 := by
    have hsq : 0 ≤ (Real.sqrt 3 * η * Real.sqrt (1 - u ^ 2) - Real.sqrt Δk2 / Real.sqrt 3) ^ 2 :=
      sq_nonneg _
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have hcancel : (Real.sqrt 3 * η * Real.sqrt (1 - u ^ 2)) * (Real.sqrt Δk2 / Real.sqrt 3) =
        η * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2 := by
      field_simp [h3ne]
    have hmul : 2 * (Real.sqrt 3 * η * Real.sqrt (1 - u ^ 2)) *
        (Real.sqrt Δk2 / Real.sqrt 3) ≤
        (Real.sqrt 3 * η * Real.sqrt (1 - u ^ 2)) ^ 2 + (Real.sqrt Δk2 / Real.sqrt 3) ^ 2 := by
      linarith only [hsq]
    have hbase : 2 * η * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2 ≤
        3 * η ^ 2 * (1 - u ^ 2) + (1 / 3 : ℝ) * Δk2 := by
      calc
        2 * η * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2
            = 2 * (Real.sqrt 3 * η * Real.sqrt (1 - u ^ 2)) * (Real.sqrt Δk2 / Real.sqrt 3) := by
              linarith only [hcancel]
        _ ≤ (Real.sqrt 3 * η * Real.sqrt (1 - u ^ 2)) ^ 2 +
              (Real.sqrt Δk2 / Real.sqrt 3) ^ 2 := hmul
        _ = 3 * η ^ 2 * (1 - u ^ 2) + (1 / 3 : ℝ) * Δk2 := by
            rw [mul_pow, mul_pow, div_pow, h3, h1u_sq, hΔ_sq]
            ring
    calc
      2 * η * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2
          = u ^ 2 * (2 * η * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2) := by ring
      _ ≤ u ^ 2 * (3 * η ^ 2 * (1 - u ^ 2) + (1 / 3 : ℝ) * Δk2) :=
          mul_le_mul_of_nonneg_left hbase (sq_nonneg u)
      _ = 3 * η ^ 2 * u ^ 2 * (1 - u ^ 2) + (1 / 3 : ℝ) * u ^ 2 * Δk2 := by ring
  have hcross2 :
      (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2) ^ 2 ≤ 2 * (1 - u ^ 2) + 2 * u ^ 2 * Δk2 := by
    have hsq : 0 ≤ (Real.sqrt (1 - u ^ 2) - u * Real.sqrt Δk2) ^ 2 := sq_nonneg _
    nlinarith only [hsq, h1u_sq, hΔ_sq]
  have hexp1 :
      2 * u * Real.sqrt (1 - u ^ 2) * (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) =
        2 * η * u * (1 - u ^ 2) + 2 * η * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2 := by
    calc
      2 * u * Real.sqrt (1 - u ^ 2) * (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2))
          = 2 * η * u * Real.sqrt (1 - u ^ 2) ^ 2 +
              2 * η * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2 := by ring
      _ = 2 * η * u * (1 - u ^ 2) +
              2 * η * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.sqrt Δk2 := by rw [h1u_sq]
  have hexp2 :
      u ^ 2 * (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) ^ 2 ≤
        2 * η ^ 2 * u ^ 2 * (1 - u ^ 2) + 2 * η ^ 2 * u ^ 4 * Δk2 := by
    calc
      u ^ 2 * (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) ^ 2
          = η ^ 2 * u ^ 2 * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2) ^ 2 := by ring
      _ ≤ η ^ 2 * u ^ 2 * (2 * (1 - u ^ 2) + 2 * u ^ 2 * Δk2) :=
          mul_le_mul_of_nonneg_left hcross2 (by positivity)
      _ = 2 * η ^ 2 * u ^ 2 * (1 - u ^ 2) + 2 * η ^ 2 * u ^ 4 * Δk2 := by ring
  linarith only [hstep1, hstep2, hexp1, hexp2, hcross1]

/-- Step 1 of `thm:main_thm` (`eq:normalized_truncation`): lower bound on the squared overlap
`‖⟪v₁, z / ‖z‖⟫_𝕜‖^2` after `m`-sparse hard-thresholding truncation of a unit vector `y`. -/
theorem truncation_overlap_lower_bound {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {v₁ y z : EuclideanSpace 𝕜 ι} (hv₁ : ‖v₁‖ = 1) (hy : ‖y‖ = 1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : 6 * k ≤ m)
    (hz : IsTopKTruncation m y z) :
    let u := ‖⟪v₁, y⟫_𝕜‖
    let η := Real.sqrt ((k : ℝ) / m)
    let Δk2 := bestSparseApproxSq v₁ k
    z ≠ 0 ∧
      ‖⟪v₁, (‖z‖ : 𝕜)⁻¹ • z⟫_𝕜‖ ^ 2 ≥
        u ^ 2 - (2 * η * u + 5 * η ^ 2 * u ^ 2) * (1 - u ^ 2) - (5 / 3 : ℝ) * Δk2 := by
  classical
  intro u η Δk2
  have hz_ne : z ≠ 0 := hz.ne_zero_of_norm_eq_one hm hy
  refine ⟨hz_ne, ?_⟩
  have hu_nn : 0 ≤ u := norm_nonneg _
  have hu_le_one : u ≤ 1 := by
    calc
      u = ‖⟪v₁, y⟫_𝕜‖ := rfl
      _ ≤ ‖v₁‖ * ‖y‖ := norm_inner_le_norm v₁ y
      _ = 1 := by rw [hv₁, hy, mul_one]
  have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu_nn, hu_le_one]
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hΔ_nn : 0 ≤ Δk2 := bestSparseApproxSq_nonneg v₁ k
  by_cases hm_card : Fintype.card ι ≤ m
  · have hzy : z = y := hz.eq_self_of_card_le hm_card
    have hlhs : ‖⟪v₁, (‖z‖ : 𝕜)⁻¹ • z⟫_𝕜‖ ^ 2 = u ^ 2 := by
      rw [hzy, hy, RCLike.ofReal_one, inv_one, one_smul]
    rw [hlhs]
    have hrem : 0 ≤ (2 * η * u + 5 * η ^ 2 * u ^ 2) * (1 - u ^ 2) + (5 / 3 : ℝ) * Δk2 := by
      positivity
    linarith only [hrem]
  · have hm_lt : m < Fintype.card ι := Nat.lt_of_not_le hm_card
    have hkm_lt : k < m := by omega
    have hk_lt : k < Fintype.card ι := lt_trans hkm_lt hm_lt
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hη_sq : η ^ 2 = (k : ℝ) / m := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) hm_pos.le)
    have hη_le : η ^ 2 ≤ 1 / 6 := by
      rw [hη_sq, div_le_iff₀ hm_pos]
      have : (6 * k : ℝ) ≤ m := by exact_mod_cast hkm
      linarith only [this]
    let φ : 𝕜 := if ⟪v₁, y⟫_𝕜 = 0 then 1 else ((u : ℝ)⁻¹ : 𝕜) * ⟪v₁, y⟫_𝕜
    have hφ_norm : ‖φ‖ = 1 := by
      by_cases h0 : ⟪v₁, y⟫_𝕜 = 0
      · simp [φ, h0]
      · have hu_pos : 0 < u := norm_pos_iff.mpr h0
        simp only [φ, h0, ↓reduceIte, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos]
        exact inv_mul_cancel₀ hu_pos.ne'
    let v₁' : EuclideanSpace 𝕜 ι := φ • v₁
    have hv₁'_norm : ‖v₁'‖ = 1 := by
      dsimp [v₁']
      rw [norm_smul, hφ_norm, hv₁, mul_one]
    have hv₁'_inner_y : ⟪v₁', y⟫_𝕜 = (u : 𝕜) := by
      dsimp [v₁']
      by_cases h0 : ⟪v₁, y⟫_𝕜 = 0
      · have hu0 : u = 0 := by simp [u, h0]
        simp [φ, h0, hu0]
      · have hu_pos : 0 < u := norm_pos_iff.mpr h0
        rw [inner_smul_left]
        simp only [φ, h0, ↓reduceIte, map_mul, mul_assoc, RCLike.conj_mul]
        rw [map_inv₀, RCLike.conj_ofReal]
        change (u : 𝕜)⁻¹ * (u : 𝕜) ^ 2 = (u : 𝕜)
        rw [sq]
        exact inv_mul_cancel_left₀ ((RCLike.ofReal_ne_zero (K := 𝕜)).mpr hu_pos.ne') (u : 𝕜)
    have hv₁'_inner_z : ‖⟪v₁', (‖z‖ : 𝕜)⁻¹ • z⟫_𝕜‖ = ‖⟪v₁, (‖z‖ : 𝕜)⁻¹ • z⟫_𝕜‖ := by
      dsimp [v₁']
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, hφ_norm, one_mul]
    have hΔ_eq : bestSparseApproxSq v₁' k = Δk2 := bestSparseApproxSq_smul_unit v₁ hφ_norm k
    let truncK := topKTruncate k v₁'
    have htruncK : IsTopKTruncation k v₁' truncK := isTopKTruncation_topKTruncate k v₁'
    have hΔK_norm : ‖v₁' - truncK‖ ^ 2 = Δk2 := by
      rw [← hΔ_eq, bestSparseApproxSq_eq_norm_sub_sq_of_isTopKTruncation htruncK]
    rw [isTopKTruncation_def] at htruncK
    rcases htruncK with ⟨K, hK_card, -, hK_mem, hK_not⟩
    rw [min_eq_left hk_lt.le] at hK_card
    have hv₁'Kc_sq : ‖coordMask Kᶜ v₁'‖ ^ 2 = Δk2 := by
      rw [← hΔK_norm, norm_sq_coordMask, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl K]
      have hK_zero : ∑ i ∈ K, ‖(v₁' - truncK).ofLp i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hK_mem i hi]
      have hKc_eq : ∑ i ∈ Kᶜ, ‖(v₁' - truncK).ofLp i‖ ^ 2 = ∑ i ∈ Kᶜ, ‖v₁'.ofLp i‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [hK_not i (Finset.mem_compl.mp hi)]
      rw [hK_zero, zero_add, hKc_eq]
    rw [isTopKTruncation_def] at hz
    rcases hz with ⟨S, hS_card, hS_max, hS_mem, hS_not⟩
    rw [min_eq_left hm_lt.le] at hS_card
    have hvy_sq : ‖v₁' - (u : 𝕜) • y‖ ^ 2 = 1 - u ^ 2 := by
      have hsub := norm_sub_sq (𝕜 := 𝕜) v₁' ((u : 𝕜) • y)
      rw [hv₁'_norm, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hu_nn, hy, mul_one,
        inner_smul_right, hv₁'_inner_y, ← RCLike.ofReal_mul, RCLike.ofReal_re] at hsub
      linarith only [hsub]
    have hyv_sq : ‖y - (u : 𝕜) • v₁'‖ ^ 2 = 1 - u ^ 2 := by
      have hy_inner_v : ⟪y, v₁'⟫_𝕜 = (u : 𝕜) := by
        rw [← inner_conj_symm, hv₁'_inner_y, RCLike.conj_ofReal]
      have hsub := norm_sub_sq (𝕜 := 𝕜) y ((u : 𝕜) • v₁')
      rw [hy, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hu_nn, hv₁'_norm, mul_one,
        inner_smul_right, hy_inner_v, ← RCLike.ofReal_mul, RCLike.ofReal_re] at hsub
      linarith only [hsub]
    have hSK_pos : 0 < (S \ K).card := by
      have h1 : (S \ K).card + (S ∩ K).card = S.card := Finset.card_sdiff_add_card_inter S K
      have h2 : (S ∩ K).card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hcard_ratio : ((K \ S).card : ℝ) / (S \ K).card ≤ (k : ℝ) / m := by
      have h1 : (K \ S).card + (K ∩ S).card = k := hK_card ▸ Finset.card_sdiff_add_card_inter K S
      have h2 : (S \ K).card + (S ∩ K).card = m := hS_card ▸ Finset.card_sdiff_add_card_inter S K
      have hinter : (K ∩ S).card = (S ∩ K).card := by rw [Finset.inter_comm]
      have ha_le_b : (K \ S).card ≤ (S \ K).card := by omega
      have hle_nat : (K \ S).card * m ≤ k * (S \ K).card := by
        calc
          (K \ S).card * m = (K \ S).card * ((S \ K).card + (S ∩ K).card) := by rw [h2]
          _ = (K \ S).card * (S \ K).card + (K \ S).card * (S ∩ K).card := mul_add _ _ _
          _ ≤ (K \ S).card * (S \ K).card + (S \ K).card * (S ∩ K).card :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ ha_le_b) _
          _ = (S \ K).card * ((K \ S).card + (K ∩ S).card) := by rw [hinter]; ring
          _ = k * (S \ K).card := by rw [h1, mul_comm]
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hSK_pos) hm_pos]
      exact_mod_cast hle_nat
    have hyKS_sq : ‖coordMask (K \ S) y‖ ^ 2 ≤ η ^ 2 * ‖coordMask (S \ K) y‖ ^ 2 := by
      rw [norm_sq_coordMask, norm_sq_coordMask, hη_sq]
      have hdouble : ((S \ K).card : ℝ) * ∑ j ∈ K \ S, ‖y.ofLp j‖ ^ 2 ≤
          ((K \ S).card : ℝ) * ∑ i ∈ S \ K, ‖y.ofLp i‖ ^ 2 := by
        calc
          ((S \ K).card : ℝ) * ∑ j ∈ K \ S, ‖y.ofLp j‖ ^ 2
              = ∑ _i ∈ S \ K, ∑ j ∈ K \ S, ‖y.ofLp j‖ ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ S \ K, ∑ _j ∈ K \ S, ‖y.ofLp i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
                have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
                have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
                exact sq_le_sq' (by linarith [norm_nonneg (y.ofLp i), norm_nonneg (y.ofLp j)])
                  (hS_max i hiS j hjS)
          _ = ((K \ S).card : ℝ) * ∑ i ∈ S \ K, ‖y.ofLp i‖ ^ 2 := by
                simp_rw [Finset.sum_const, nsmul_eq_mul]
                rw [← Finset.mul_sum]
      have hSK_pos_r : (0 : ℝ) < (S \ K).card := Nat.cast_pos.mpr hSK_pos
      have hdiv : ∑ j ∈ K \ S, ‖y.ofLp j‖ ^ 2 ≤
          (((K \ S).card : ℝ) / (S \ K).card) * ∑ i ∈ S \ K, ‖y.ofLp i‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hSK_pos_r]
        linarith only [hdouble]
      exact hdiv.trans (mul_le_mul_of_nonneg_right hcard_ratio
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hySK_le : ‖coordMask (S \ K) y‖ ≤ Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2 := by
      have hdecomp : coordMask (S \ K) y =
          (u : 𝕜) • coordMask (S \ K) v₁' + coordMask (S \ K) (y - (u : 𝕜) • v₁') := by
        apply WithLp.ofLp_injective 2
        ext i
        rw [PiLp.add_apply, PiLp.smul_apply, coordMask_apply, coordMask_apply, coordMask_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases hi : i ∈ S \ K
        · simp [hi, v₁', RCLike.real_smul_eq_coe_mul]
        · simp [hi]
      calc
        ‖coordMask (S \ K) y‖
            ≤ ‖(u : 𝕜) • coordMask (S \ K) v₁'‖ +
                ‖coordMask (S \ K) (y - (u : 𝕜) • v₁')‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
        _ = u * ‖coordMask (S \ K) v₁'‖ + ‖coordMask (S \ K) (y - (u : 𝕜) • v₁')‖ := by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hu_nn]
        _ ≤ u * ‖coordMask Kᶜ v₁'‖ + ‖y - (u : 𝕜) • v₁'‖ := by
              have hsub_Kc : S \ K ⊆ Kᶜ := fun i hi ↦
                Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
              gcongr
              · exact norm_coordMask_le_of_subset hsub_Kc v₁'
              · exact norm_coordMask_le (S \ K) _
        _ = Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2 := by
              have h1 : ‖coordMask Kᶜ v₁'‖ = Real.sqrt Δk2 := by
                rw [← hv₁'Kc_sq, Real.sqrt_sq (norm_nonneg _)]
              have h2 : ‖y - (u : 𝕜) • v₁'‖ = Real.sqrt (1 - u ^ 2) := by
                rw [← hyv_sq, Real.sqrt_sq (norm_nonneg _)]
              rw [h1, h2, add_comm]
    have hsimple : ‖coordMask (K \ S) y‖ ≤ η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2) := by
      have hsq : ‖coordMask (K \ S) y‖ ^ 2 ≤
          (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) ^ 2 := by
        calc
          ‖coordMask (K \ S) y‖ ^ 2 ≤ η ^ 2 * ‖coordMask (S \ K) y‖ ^ 2 := hyKS_sq
          _ ≤ η ^ 2 * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2) ^ 2 := by gcongr
          _ = (η * (Real.sqrt (1 - u ^ 2) + u * Real.sqrt Δk2)) ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    let w : EuclideanSpace 𝕜 ι := y - z
    have hw_mask : w = coordMask Sᶜ y := by
      apply WithLp.ofLp_injective 2
      ext i
      rw [coordMask_apply]
      change (y - z).ofLp i = _
      rw [PiLp.sub_apply]
      by_cases hi : i ∈ S
      · simp [hi, hS_mem i hi]
      · simp [hi, hS_not i hi]
    have hyw_inner : ⟪y, w⟫_𝕜 = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
      have hzw : ⟪z, w⟫_𝕜 = 0 := by
        simp only [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp [w, hS_mem i hi]
        · simp [hS_not i hi]
      have hy_eq : y = z + w := by simp [w]
      conv_lhs => rw [hy_eq, inner_add_left, hzw, zero_add, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hmin_bound :
        1 - ‖⟪v₁', (‖z‖ : 𝕜)⁻¹ • z⟫_𝕜‖ ^ 2 ≤
          1 - u ^ 2 + 2 * u * RCLike.re ⟪v₁', w⟫_𝕜 - u ^ 2 * ‖w‖ ^ 2 := by
      have h1 := one_sub_overlap_sq_le_norm_sub_sq hv₁'_norm hz_ne (u : 𝕜)
      have hvz_eq : v₁' - (u : 𝕜) • z = (v₁' - (u : 𝕜) • y) + (u : 𝕜) • w := by
        simp [w, smul_sub]
      have hyw_smul : ⟪(u : 𝕜) • y, w⟫_𝕜 = ((u * ‖w‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_smul_left, RCLike.conj_ofReal, hyw_inner, ← RCLike.ofReal_mul]
      have hre_cross :
          RCLike.re ⟪v₁' - (u : 𝕜) • y, (u : 𝕜) • w⟫_𝕜 =
            u * RCLike.re ⟪v₁', w⟫_𝕜 - u ^ 2 * ‖w‖ ^ 2 := by
        rw [inner_smul_right, inner_sub_left, hyw_smul, mul_sub, map_sub,
          ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        ring
      have hnorm_rhs : ‖(v₁' - (u : 𝕜) • y) + (u : 𝕜) • w‖ ^ 2 =
          1 - u ^ 2 + 2 * u * RCLike.re ⟪v₁', w⟫_𝕜 - u ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := 𝕜), hvy_sq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hu_nn,
          hre_cross]
        ring
      rw [hvz_eq, hnorm_rhs] at h1
      exact h1
    have hKc_term :
        2 * u * RCLike.re ⟪coordMask Kᶜ v₁', coordMask Kᶜ w⟫_𝕜 -
          u ^ 2 * ‖coordMask Kᶜ w‖ ^ 2 ≤ Δk2 := by
      have hsq : 0 ≤ ‖coordMask Kᶜ v₁' - (u : 𝕜) • coordMask Kᶜ w‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq (𝕜 := 𝕜), hv₁'Kc_sq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hu_nn,
        inner_smul_right] at hsq
      have hre : RCLike.re ((u : 𝕜) * ⟪coordMask Kᶜ v₁', coordMask Kᶜ w⟫_𝕜) =
          u * RCLike.re ⟪coordMask Kᶜ v₁', coordMask Kᶜ w⟫_𝕜 := by
        rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
      rw [hre] at hsq
      linarith only [hsq]
    have hwK_eq : coordMask K w = coordMask (K \ S) y := by
      apply WithLp.ofLp_injective 2
      ext i
      rw [hw_mask, coordMask_apply, coordMask_apply, coordMask_apply]
      by_cases hiK : i ∈ K <;> by_cases hiS : i ∈ S <;>
        simp [hiK, hiS, Finset.mem_sdiff]
    have hK_term := step1_k_term_bound hu_nn h1u_nn hΔ_nn hwK_eq hvy_sq hsimple
    have hsplit_inner :
        2 * u * RCLike.re ⟪v₁', w⟫_𝕜 - u ^ 2 * ‖w‖ ^ 2 =
          (2 * u * RCLike.re ⟪coordMask Kᶜ v₁', coordMask Kᶜ w⟫_𝕜 -
            u ^ 2 * ‖coordMask Kᶜ w‖ ^ 2) +
          (2 * u * RCLike.re ⟪coordMask K v₁', coordMask K w⟫_𝕜 -
            u ^ 2 * ‖coordMask K w‖ ^ 2) := by
      rw [inner_coordMask_split K v₁' w, map_add, norm_sq_coordMask_split K w]
      ring
    have hcoeff_Δ : 1 + (1 / 3 : ℝ) * u ^ 2 + 2 * η ^ 2 * u ^ 4 ≤ 5 / 3 := by
      have hu2_le : u ^ 2 ≤ 1 := by nlinarith only [hu_nn, hu_le_one]
      have hu4_le : u ^ 4 ≤ 1 := by nlinarith only [hu2_le, sq_nonneg u]
      nlinarith only [hu2_le, hu4_le, hη_le]
    have hΔ_bound : (1 + (1 / 3 : ℝ) * u ^ 2 + 2 * η ^ 2 * u ^ 4) * Δk2 ≤ (5 / 3 : ℝ) * Δk2 :=
      mul_le_mul_of_nonneg_right hcoeff_Δ hΔ_nn
    rw [← hv₁'_inner_z]
    linarith only [hmin_bound, hsplit_inner, hKc_term, hK_term, hΔ_bound]

end Step1

/-! ### 3. Step 2: One-Step Progress (`eq:spm_overlap_recursion`) -/

section Step2

private lemma step2_algebraic_progress {ct r σ η g : ℝ}
    (hct_pos : 0 < ct) (hct_le : ct ≤ 1) (hr_pos : 0 < r) (hr_le : r ≤ 1)
    (hσ_nn : 0 ≤ σ) (hσ_le_r : σ ≤ r) (hg_pos : 0 < g) (hg_le_1σ : g ≤ 1 - σ)
    (hr2_eq : r ^ 2 = ct + σ ^ 2 * (1 - ct))
    (h2η_bd : 2 * η ≤ g * Real.sqrt ct) (h5η2_bd : 5 * η ^ 2 ≤ g ^ 2 * ct) :
    g * (ct * (1 - ct)) ≤
      ct / r ^ 2 - ct -
        (2 * η * (Real.sqrt ct / r) + 5 * η ^ 2 * (ct / r ^ 2)) *
          (σ ^ 2 * (1 - ct) / r ^ 2) := by
  have hsig_est : (1 - σ) * σ ^ 2 * ct / r ^ 2 ≤ σ - σ ^ 2 / r := by
    rcases eq_or_lt_of_le hσ_nn with rfl | hσ_pos
    · simp
    · have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
      have hid1 : (1 - σ ^ 2) * ct / r ^ 2 = 1 - σ ^ 2 / r ^ 2 := by
        field_simp [hr2_ne]
        linarith only [hr2_eq]
      have h2t : 1 - σ ^ 2 / r ^ 2 ≤ 2 * (1 - σ / r) := by
        have hle : σ / r ≤ 1 := (div_le_one hr_pos).mpr hσ_le_r
        have hsq : 0 ≤ (1 - σ / r) ^ 2 := sq_nonneg _
        nlinarith only [hsq, show σ ^ 2 / r ^ 2 = (σ / r) ^ 2 by ring]
      have h1σ_pos : 0 < 1 + σ := by linarith only [hσ_pos]
      have h2σ_le : 2 ≤ (1 + σ) / σ :=
        (le_div_iff₀ hσ_pos).mpr (by linarith only [hg_pos, hg_le_1σ])
      have h1sr_nn : 0 ≤ 1 - σ / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr hσ_le_r)
      have hcomb : (1 - σ ^ 2) * ct / r ^ 2 ≤ ((1 + σ) / σ) * (1 - σ / r) := by
        calc
          (1 - σ ^ 2) * ct / r ^ 2 = 1 - σ ^ 2 / r ^ 2 := hid1
          _ ≤ 2 * (1 - σ / r) := h2t
          _ ≤ ((1 + σ) / σ) * (1 - σ / r) := mul_le_mul_of_nonneg_right h2σ_le h1sr_nn
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ σ ^ 2 / (1 + σ))
      have hlhs_eq : σ ^ 2 / (1 + σ) * ((1 - σ ^ 2) * ct / r ^ 2) =
          (1 - σ) * σ ^ 2 * ct / r ^ 2 := by
        field_simp [h1σ_pos.ne', hr2_ne]
        ring
      have hrhs_eq : σ ^ 2 / (1 + σ) * (((1 + σ) / σ) * (1 - σ / r)) = σ - σ ^ 2 / r := by
        field_simp [h1σ_pos.ne', hσ_pos.ne', hr_pos.ne']
      linarith only [hmul, hlhs_eq, hrhs_eq]
  have hinner_factor :
      g ≤ 1 - σ ^ 2 - 2 * η * σ ^ 2 / (Real.sqrt ct * r) - 5 * η ^ 2 * σ ^ 2 / r ^ 2 := by
    have hterm1 : g * (1 + σ) ≤ 1 - σ ^ 2 := by
      have h1 : g * (1 + σ) ≤ (1 - σ) * (1 + σ) :=
        mul_le_mul_of_nonneg_right hg_le_1σ (by linarith only [hσ_nn])
      linarith only [h1]
    have hsqrt_pos : 0 < Real.sqrt ct := Real.sqrt_pos.mpr hct_pos
    have hterm2 : 2 * η * σ ^ 2 / (Real.sqrt ct * r) ≤ g * (σ ^ 2 / r) := by
      have hmul : 2 * η * σ ^ 2 ≤ (g * Real.sqrt ct) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right h2η_bd (sq_nonneg σ)
      have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hsqrt_pos hr_pos).le
      have hrhs : g * Real.sqrt ct * σ ^ 2 / (Real.sqrt ct * r) = g * (σ ^ 2 / r) := by
        field_simp [hsqrt_pos.ne', hr_pos.ne']
      linarith only [hdiv, hrhs]
    have hterm3 : 5 * η ^ 2 * σ ^ 2 / r ^ 2 ≤ g * ((1 - σ) * σ ^ 2 * ct / r ^ 2) := by
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have h1 : 5 * η ^ 2 * σ ^ 2 ≤ (g ^ 2 * ct) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right h5η2_bd (sq_nonneg σ)
      have h2 : g ^ 2 * ct * σ ^ 2 ≤ g * ((1 - σ) * σ ^ 2 * ct) := by
        calc
          g ^ 2 * ct * σ ^ 2 = g * (g * (ct * σ ^ 2)) := by ring
          _ ≤ g * ((1 - σ) * (ct * σ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hg_le_1σ (mul_nonneg hct_pos.le (sq_nonneg σ)))
                hg_pos.le
          _ = g * ((1 - σ) * σ ^ 2 * ct) := by ring
      have hdiv := div_le_div_of_nonneg_right (h1.trans h2) hr2_pos.le
      linarith only [hdiv, show g * ((1 - σ) * σ ^ 2 * ct) / r ^ 2 =
        g * ((1 - σ) * σ ^ 2 * ct / r ^ 2) by ring]
    have hmain : g * (1 + σ - σ ^ 2 / r - (1 - σ) * σ ^ 2 * ct / r ^ 2) ≤
        1 - σ ^ 2 - 2 * η * σ ^ 2 / (Real.sqrt ct * r) - 5 * η ^ 2 * σ ^ 2 / r ^ 2 := by
      linarith only [hterm1, hterm2, hterm3,
        show g * (1 + σ - σ ^ 2 / r - (1 - σ) * σ ^ 2 * ct / r ^ 2) =
          g * (1 + σ) - g * (σ ^ 2 / r) - g * ((1 - σ) * σ ^ 2 * ct / r ^ 2) by ring]
    have hge1 : 1 ≤ 1 + σ - σ ^ 2 / r - (1 - σ) * σ ^ 2 * ct / r ^ 2 := by
      linarith only [hsig_est]
    have hg_ge : g ≤ g * (1 + σ - σ ^ 2 / r - (1 - σ) * σ ^ 2 * ct / r ^ 2) :=
      le_mul_of_one_le_right hg_pos.le hge1
    exact hg_ge.trans hmain
  have hsqrt_pos : 0 < Real.sqrt ct := Real.sqrt_pos.mpr hct_pos
  have hsqrt_sq : Real.sqrt ct ^ 2 = ct := Real.sq_sqrt hct_pos.le
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
  have hsqrt_ne : Real.sqrt ct ≠ 0 := hsqrt_pos.ne'
  have hidA : ct / r ^ 2 - ct = (ct * (1 - ct) / r ^ 2) * (1 - σ ^ 2) := by
    field_simp [hr2_ne]
    nlinarith only [hr2_eq]
  have hidB : (2 * η * (Real.sqrt ct / r)) * (σ ^ 2 * (1 - ct) / r ^ 2) =
      (ct * (1 - ct) / r ^ 2) * (2 * η * σ ^ 2 / (Real.sqrt ct * r)) := by
    field_simp [hr_ne, hsqrt_ne]
    rw [hsqrt_sq]
    ring
  have hidC : (5 * η ^ 2 * (ct / r ^ 2)) * (σ ^ 2 * (1 - ct) / r ^ 2) =
      (ct * (1 - ct) / r ^ 2) * (5 * η ^ 2 * σ ^ 2 / r ^ 2) := by
    field_simp [hr2_ne]
  have hfactor_id :
      ct / r ^ 2 - ct -
          (2 * η * (Real.sqrt ct / r) + 5 * η ^ 2 * (ct / r ^ 2)) *
            (σ ^ 2 * (1 - ct) / r ^ 2) =
        (ct * (1 - ct) / r ^ 2) *
          (1 - σ ^ 2 - 2 * η * σ ^ 2 / (Real.sqrt ct * r) - 5 * η ^ 2 * σ ^ 2 / r ^ 2) := by
    linarith only [hidA, hidB, hidC,
      show (2 * η * (Real.sqrt ct / r) + 5 * η ^ 2 * (ct / r ^ 2)) *
          (σ ^ 2 * (1 - ct) / r ^ 2) =
        2 * η * (Real.sqrt ct / r) * (σ ^ 2 * (1 - ct) / r ^ 2) +
          5 * η ^ 2 * (ct / r ^ 2) * (σ ^ 2 * (1 - ct) / r ^ 2) by ring,
      show (ct * (1 - ct) / r ^ 2) *
          (1 - σ ^ 2 - 2 * η * σ ^ 2 / (Real.sqrt ct * r) - 5 * η ^ 2 * σ ^ 2 / r ^ 2) =
        (ct * (1 - ct) / r ^ 2) * (1 - σ ^ 2) -
          (ct * (1 - ct) / r ^ 2) * (2 * η * σ ^ 2 / (Real.sqrt ct * r)) -
          (ct * (1 - ct) / r ^ 2) * (5 * η ^ 2 * σ ^ 2 / r ^ 2) by ring]
  have h1ct_nn : 0 ≤ 1 - ct := sub_nonneg.mpr hct_le
  have hpre_nn : 0 ≤ ct * (1 - ct) / r ^ 2 :=
    div_nonneg (mul_nonneg hct_pos.le h1ct_nn) (sq_nonneg r)
  have h1 : g * (ct * (1 - ct) / r ^ 2) ≤
      (ct * (1 - ct) / r ^ 2) *
        (1 - σ ^ 2 - 2 * η * σ ^ 2 / (Real.sqrt ct * r) - 5 * η ^ 2 * σ ^ 2 / r ^ 2) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hinner_factor hpre_nn
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hr_le]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hmul_le : ct * (1 - ct) * r ^ 2 ≤ ct * (1 - ct) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2_le1 (mul_nonneg hct_pos.le h1ct_nn)
  have hdiv_ge : ct * (1 - ct) ≤ ct * (1 - ct) / r ^ 2 :=
    (le_div_iff₀ hr2_pos).mpr hmul_le
  have h2 : g * (ct * (1 - ct)) ≤ g * (ct * (1 - ct) / r ^ 2) :=
    mul_le_mul_of_nonneg_left hdiv_ge hg_pos.le
  linarith only [hfactor_id, h1, h2]

/-- Step 2 of `thm:main_thm` (`eq:spm_overlap_recursion`): one-step squared-overlap progress
for the normalized (`λ₁ = 1`) truncated power method inside the basin
`min |⟨v₁, x₀⟩|^2 (1 - ε/2) ≤ |⟨v₁, x_t⟩|^2`. -/
theorem sparsifiedPower_oneStep_progress {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hlam0 : lam ⟨0, by omega⟩ = 1) (hlam1 : |lam ⟨1, by omega⟩| < 1)
    {x₀ x_t x_next : EuclideanSpace 𝕜 ι} {ε : ℝ} {k m : ℕ}
    (hx₀ : ‖x₀‖ = 1) (hε : ε ∈ Set.Ioo 0 1)
    (hov : ε < ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2)
    (hk : 1 ≤ k)
    (hcomp : bestSparseApproxSq (v ⟨0, by omega⟩) k ≤ (1 - |lam ⟨1, by omega⟩|) * ε / 10)
    (hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) ≤ m)
    (hxt : ‖x_t‖ = 1)
    (hreg : min (‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) ≤ ‖⟪v ⟨0, by omega⟩, x_t⟫_𝕜‖ ^ 2)
    (hstep : IsTruncatedPowerStep A m x_t x_next) :
    ‖x_next‖ = 1 ∧
      ‖⟪v ⟨0, by omega⟩, x_next⟫_𝕜‖ ^ 2 ≥
        ‖⟪v ⟨0, by omega⟩, x_t⟫_𝕜‖ ^ 2 +
          (1 - |lam ⟨1, by omega⟩|) *
            (‖⟪v ⟨0, by omega⟩, x_t⟫_𝕜‖ ^ 2 * (1 - ‖⟪v ⟨0, by omega⟩, x_t⟫_𝕜‖ ^ 2) - ε / 6) := by
  rw [isEigenSystem_def] at hsys
  let i₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
  let c0 : ℝ := ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2
  let ct : ℝ := ‖⟪v i₀, x_t⟫_𝕜‖ ^ 2
  let g : ℝ := 1 - |lam i₁|
  have hg_pos : 0 < g := sub_pos.mpr hlam1
  have hc0_pos : 0 < c0 := lt_trans hε.1 hov
  have hc0_le : c0 ≤ 1 := by
    have hle : ‖⟪v i₀, x₀⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x₀⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x₀‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, hx₀, mul_one]
    dsimp [c0]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x₀⟫_𝕜]
  have hct_le : ct ≤ 1 := by
    have hle : ‖⟪v i₀, x_t⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x_t⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x_t‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, hxt, mul_one]
    dsimp [ct]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x_t⟫_𝕜]
  have hct_half : c0 / 2 ≤ ct := by
    have h1 : c0 / 2 ≤ c0 := by linarith only [hc0_pos]
    have h2 : c0 / 2 ≤ 1 - ε / 2 := by linarith only [hc0_le, hε.2]
    exact (le_min h1 h2).trans hreg
  have hct_pos : 0 < ct := lt_of_lt_of_le (by linarith only [hc0_pos]) hct_half
  have hinner_t_ne : ⟪v i₀, x_t⟫_𝕜 ≠ 0 := fun h0 ↦ by
    simp [ct, h0] at hct_pos
  have hg2c0_pos : 0 < g ^ 2 * c0 := mul_pos (sq_pos_of_pos hg_pos) hc0_pos
  have hg2c0_le : g ^ 2 * c0 ≤ 1 := by
    have hg_le : g ≤ 1 := by dsimp [g]; linarith only [abs_nonneg (lam i₁)]
    nlinarith only [hg_pos, hg_le, hc0_pos, hc0_le]
  have hm_ge_10k : 10 * k ≤ m := by
    have h1 : (10 * k : ℝ) ≤ m * (g ^ 2 * c0) := (div_le_iff₀ hg2c0_pos).mp hm
    have h2 : (m : ℝ) * (g ^ 2 * c0) ≤ m := by
      simpa using mul_le_mul_of_nonneg_left hg2c0_le (Nat.cast_nonneg m)
    have h3 : ((10 * k : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith only [h1, h2]
    exact_mod_cast h3
  have hm_ge_1 : 1 ≤ m := by omega
  have hkm : 6 * k ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge_1
  have hAx_inner : ⟪v i₀, A.toEuclideanLin x_t⟫_𝕜 = ⟪v i₀, x_t⟫_𝕜 := by
    rw [inner_toEuclideanLin_basis A v lam hsys.1 x_t i₀, hlam0, RCLike.ofReal_one, one_mul]
  have hAx_ne : A.toEuclideanLin x_t ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hAx_inner
    exact hinner_t_ne hAx_inner.symm
  let r : ℝ := ‖A.toEuclideanLin x_t‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hAx_ne
  let y_t : EuclideanSpace 𝕜 ι := (r : 𝕜)⁻¹ • A.toEuclideanLin x_t
  have hy_t_norm : ‖y_t‖ = 1 := by
    dsimp [y_t]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  obtain ⟨z, hz, hx_next⟩ := (isTruncatedPowerStep_iff_normed A m hAx_ne).mp hstep
  have hstep1 := truncation_overlap_lower_bound (v.norm_eq_one i₀) hy_t_norm hm_ge_1 hk hkm hz
  obtain ⟨hz_ne, htrunc_bd⟩ := hstep1
  have hx_next_norm : ‖x_next‖ = 1 := by
    rw [hx_next, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hz_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  refine ⟨hx_next_norm, ?_⟩
  have hparseval : 1 - ct = ∑ j ∈ Finset.univ.erase i₀, ‖⟪v j, x_t⟫_𝕜‖ ^ 2 := by
    have hsum : ‖x_t‖ ^ 2 = ∑ j : Fin (Fintype.card ι), ‖⟪v j, x_t⟫_𝕜‖ ^ 2 :=
      (v.sum_sq_norm_inner_right x_t).symm
    rw [hxt, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
    dsimp [ct]
    linarith only [hsum]
  have hr2_sum : r ^ 2 - ct = ∑ j ∈ Finset.univ.erase i₀, lam j ^ 2 * ‖⟪v j, x_t⟫_𝕜‖ ^ 2 := by
    have hsum := norm_sq_toEuclideanLin_eq_sum A v lam hsys.1 x_t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlam0, one_pow, one_mul] at hsum
    dsimp [r, ct]
    linarith only [hsum]
  have hr2_ge_ct : ct ≤ r ^ 2 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, lam j ^ 2 * ‖⟪v j, x_t⟫_𝕜‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [hr2_sum, hnn]
  have hr2_le : r ^ 2 - ct ≤ |lam i₁| ^ 2 * (1 - ct) := by
    rw [hr2_sum, hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hj_ge : i₁ ≤ j := Fin.le_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0))
    have hlam_j : |lam j| ≤ |lam i₁| := hsys.2 hj_ge
    have hlam_sq : lam j ^ 2 ≤ |lam i₁| ^ 2 := by
      rw [← sq_abs (lam j)]
      exact sq_le_sq' (by linarith only [abs_nonneg (lam j), abs_nonneg (lam i₁)]) hlam_j
    exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
  let σ : ℝ := if ct = 1 then 0 else Real.sqrt ((r ^ 2 - ct) / (1 - ct))
  have hσ_nn : 0 ≤ σ := by
    dsimp [σ]
    split_ifs
    · exact le_rfl
    · exact Real.sqrt_nonneg _
  have hσ_le : σ ≤ |lam i₁| := by
    dsimp [σ]
    split_ifs with h1
    · exact abs_nonneg _
    · have h1ct_pos : 0 < 1 - ct :=
        lt_of_le_of_ne (sub_nonneg.mpr hct_le) (sub_ne_zero.mpr (Ne.symm h1)).symm
      have hdiv : (r ^ 2 - ct) / (1 - ct) ≤ |lam i₁| ^ 2 :=
        (div_le_iff₀ h1ct_pos).mpr (by linarith only [hr2_le])
      calc
        Real.sqrt ((r ^ 2 - ct) / (1 - ct)) ≤ Real.sqrt (|lam i₁| ^ 2) :=
          Real.sqrt_le_sqrt hdiv
        _ = |lam i₁| := Real.sqrt_sq (abs_nonneg _)
  have hσ_lt : σ < 1 := lt_of_le_of_lt hσ_le hlam1
  have hr2_eq : r ^ 2 = ct + σ ^ 2 * (1 - ct) := by
    dsimp [σ]
    split_ifs with h1
    · rw [h1] at hr2_le hr2_ge_ct ⊢
      linarith only [hr2_le, hr2_ge_ct]
    · have h1ct_pos : 0 < 1 - ct :=
        lt_of_le_of_ne (sub_nonneg.mpr hct_le) (sub_ne_zero.mpr (Ne.symm h1)).symm
      have hdiv_nn : 0 ≤ (r ^ 2 - ct) / (1 - ct) :=
        div_nonneg (sub_nonneg.mpr hr2_ge_ct) h1ct_pos.le
      rw [Real.sq_sqrt hdiv_nn, div_mul_cancel₀ _ h1ct_pos.ne']
      ring
  have hσ2_le1 : σ ^ 2 ≤ 1 := by nlinarith only [hσ_nn, hσ_lt]
  have hr_le : r ≤ 1 := by
    have hr2_le1 : r ^ 2 ≤ 1 := by
      rw [hr2_eq]
      nlinarith only [hct_le, hσ2_le1]
    exact (sq_le_sq₀ hr_pos.le zero_le_one).mp (by simpa using hr2_le1)
  have hσ_le_r : σ ≤ r := by
    have hσ2_le : σ ^ 2 ≤ r ^ 2 := by
      rw [hr2_eq]
      nlinarith only [hct_pos, hσ2_le1]
    exact (sq_le_sq₀ hσ_nn hr_pos.le).mp hσ2_le
  let u : ℝ := ‖⟪v i₀, y_t⟫_𝕜‖
  have hu_eq : u = Real.sqrt ct / r := by
    dsimp [u, y_t]
    rw [inner_smul_right, hAx_inner, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hr_pos, inv_mul_eq_div]
    congr 1
    dsimp [ct]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  let η : ℝ := Real.sqrt ((k : ℝ) / m)
  have hη2_eq : η ^ 2 = (k : ℝ) / m := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) hm_pos.le)
  have hη2_bd : η ^ 2 ≤ g ^ 2 * ct / 5 := by
    have h1 : (k : ℝ) / m ≤ g ^ 2 * c0 / 10 := by
      have hdiv := (div_le_iff₀ hg2c0_pos).mp hm
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 10)]
      nlinarith only [hdiv]
    rw [hη2_eq]
    have h2 : g ^ 2 * c0 / 10 ≤ g ^ 2 * ct / 5 := by
      nlinarith only [hct_half, sq_nonneg g]
    exact h1.trans h2
  have h2η_bd : 2 * η ≤ g * Real.sqrt ct := by
    have hsq : (2 * η) ^ 2 ≤ (g * Real.sqrt ct) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hct_pos.le]
      nlinarith only [hη2_bd]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have h5η2_bd : 5 * η ^ 2 ≤ g ^ 2 * ct := by linarith only [hη2_bd]
  have hg_le_1σ : g ≤ 1 - σ := by dsimp [g]; linarith only [hσ_le]
  have hprog := step2_algebraic_progress hct_pos hct_le hr_pos hr_le hσ_nn hσ_le_r hg_pos
    hg_le_1σ hr2_eq h2η_bd h5η2_bd
  have hΔ_bd : (5 / 3 : ℝ) * bestSparseApproxSq (v i₀) k ≤ g * (ε / 6) := by
    dsimp [g] at hcomp ⊢
    linarith only [hcomp]
  have hx_next_eq : (‖z‖ : 𝕜)⁻¹ • z = x_next := hx_next.symm
  rw [hx_next_eq] at htrunc_bd
  change ‖⟪v i₀, x_next⟫_𝕜‖ ^ 2 ≥
    u ^ 2 - (2 * η * u + 5 * η ^ 2 * u ^ 2) * (1 - u ^ 2) - (5 / 3 : ℝ) *
      bestSparseApproxSq (v i₀) k at htrunc_bd
  have h1u2_eq : 1 - (Real.sqrt ct / r) ^ 2 = σ ^ 2 * (1 - ct) / r ^ 2 := by
    rw [div_pow, Real.sq_sqrt hct_pos.le]
    have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
    field_simp [hr2_ne]
    linarith only [hr2_eq]
  rw [hu_eq, div_pow, Real.sq_sqrt hct_pos.le] at htrunc_bd
  have htrunc_bd' : ‖⟪v i₀, x_next⟫_𝕜‖ ^ 2 ≥
      ct / r ^ 2 -
        (2 * η * (Real.sqrt ct / r) + 5 * η ^ 2 * (ct / r ^ 2)) *
          (σ ^ 2 * (1 - ct) / r ^ 2) -
        (5 / 3 : ℝ) * bestSparseApproxSq (v i₀) k := by
    have h1u2' : 1 - ct / r ^ 2 = σ ^ 2 * (1 - ct) / r ^ 2 := by
      have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
      field_simp [hr2_ne]
      linarith only [hr2_eq]
    rwa [h1u2'] at htrunc_bd
  dsimp [ct, g] at hprog hΔ_bd ⊢
  linarith only [htrunc_bd', hprog, hΔ_bd]

end Step2

/-! ### 4. Step 3: Reaching and Preserving the Target (`eq:spm_overlap_growth`) -/

section Step3

/-- Elementary logarithmic bound `2 * s / (2 + s) ≤ Real.log (1 + s)` for `s ≥ 0`. -/
theorem two_mul_div_two_add_le_log_one_add {s : ℝ} (hs : 0 ≤ s) :
    2 * s / (2 + s) ≤ Real.log (1 + s) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (2 + x)
  have hderiv : ∀ x ∈ Set.Icc 0 s, HasDerivAt f (x ^ 2 / ((1 + x) * (2 + x) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have h1x : 1 + x ≠ 0 := by linarith only [hx0]
    have h2x : 2 + x ≠ 0 := by linarith only [hx0]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      have hd_in : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      simpa [one_div] using hd_in.log h1x
    have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add 2
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t / (2 + t))
        ((2 * 1 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x :=
      hd_num.fun_div hd_den h2x
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1x, h2x]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := (interior_subset hx).1
        positivity
  have hle := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  dsimp [f] at hle
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at hle
  linarith only [hle]

private lemma step3_below_growth {ε g ct cnext : ℝ}
    (hε0 : 0 < ε) (hg_pos : 0 < g) (hct_lo : ε < ct) (hct_hi : ct < 1 - ε / 2)
    (hrec : cnext ≥ ct + g * (ct * (1 - ct) - ε / 6)) :
    cnext ≥ ct + (g / 2) * ct * (1 - ct) := by
  have hprod : ε / 3 ≤ ct * (1 - ct) := by
    rcases le_or_gt ct (2 / 3 : ℝ) with h23 | h23
    · have h2 : (1 / 3 : ℝ) ≤ 1 - ct := by linarith only [h23]
      nlinarith only [hε0, hct_lo, h2]
    · have h2 : ε / 2 < 1 - ct := by linarith only [hct_hi]
      nlinarith only [hε0, h23, h2]
  have hsub : (ct * (1 - ct)) / 2 ≤ ct * (1 - ct) - ε / 6 := by linarith only [hprod, hε0]
  have hmul := mul_le_mul_of_nonneg_left hsub hg_pos.le
  linarith only [hrec, hmul]

private lemma step3_above_preserve {ε g ct cnext : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hct_lo : 1 - ε / 2 ≤ ct) (hct_hi : ct ≤ 1)
    (hrec : cnext ≥ ct + g * (ct * (1 - ct) - ε / 6)) :
    1 - ε / 2 ≤ cnext := by
  let a : ℝ := 1 - ε / 2
  have ha_lt1 : a < 1 := by dsimp [a]; linarith only [hε0]
  have hdiff_factor :
      ct + g * (ct * (1 - ct) - ε / 6) - (a + g * (a * (1 - a) - ε / 6)) =
        (ct - a) * (1 + g * (1 - (ct + a))) := by ring
  have hfac_nn : 0 ≤ (ct - a) * (1 + g * (1 - (ct + a))) := by
    apply mul_nonneg (sub_nonneg.mpr hct_lo)
    have h1sa : -1 ≤ 1 - (ct + a) := by linarith only [hct_hi, ha_lt1]
    have hg1sa : -g ≤ g * (1 - (ct + a)) := by nlinarith only [hg_pos, h1sa]
    linarith only [hg_le, hg1sa]
  have hfa : a + g * (a * (1 - a) - ε / 6) = a + g * (ε * (4 - 3 * ε) / 12) := by
    dsimp [a]; ring
  have hfa_ge : a ≤ a + g * (ε * (4 - 3 * ε) / 12) := by
    have hpos : 0 < ε * (4 - 3 * ε) / 12 := by nlinarith only [hε0, hε1]
    linarith only [mul_pos hg_pos hpos]
  change a ≤ cnext
  linarith only [hrec, hdiff_factor, hfac_nn, hfa, hfa_ge]

/-- Step 3 of `thm:main_thm` (`eq:spm_overlap_growth`): for the normalized (`λ₁ = 1`) truncated
power sequence `(x_t)`, unit norm and the lower-basin bound `min |⟨v₁, x₀⟩|^2 (1 - ε/2)` hold at
every step `t`, squared overlap grows geometrically via `eq:spm_overlap_growth` while below
`1 - ε/2`, and once `1 - ε/2` is reached it is preserved forever. -/
theorem sparsifiedPower_reach_and_preserve {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {lam : Fin (Fintype.card ι) → ℝ}
    {v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)}
    (hn : 2 ≤ Fintype.card ι) (hsys : IsEigenSystem A (Fintype.card ι) lam v)
    (hlam0 : lam ⟨0, by omega⟩ = 1) (hlam1 : |lam ⟨1, by omega⟩| < 1)
    {x₀ : EuclideanSpace 𝕜 ι} {x : ℕ → EuclideanSpace 𝕜 ι} {ε : ℝ} {k m : ℕ}
    (hx₀ : ‖x₀‖ = 1)
    (hε : ε ∈ Set.Ioo 0 (‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2))
    (hk : 1 ≤ k)
    (hcomp : bestSparseApproxSq (v ⟨0, by omega⟩) k ≤ (1 - |lam ⟨1, by omega⟩|) * ε / 10)
    (hm : (10 * k : ℝ) / ((1 - |lam ⟨1, by omega⟩|) ^ 2 *
      ‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) ≤ m)
    (hx : IsTruncatedPowerSeq A m x₀ x) :
    ∀ t : ℕ,
      ‖x t‖ = 1 ∧
      min (‖⟪v ⟨0, by omega⟩, x₀⟫_𝕜‖ ^ 2) (1 - ε / 2) ≤ ‖⟪v ⟨0, by omega⟩, x t⟫_𝕜‖ ^ 2 ∧
      (‖⟪v ⟨0, by omega⟩, x t⟫_𝕜‖ ^ 2 < 1 - ε / 2 →
        ‖⟪v ⟨0, by omega⟩, x (t + 1)⟫_𝕜‖ ^ 2 ≥
          ‖⟪v ⟨0, by omega⟩, x t⟫_𝕜‖ ^ 2 +
            ((1 - |lam ⟨1, by omega⟩|) / 2) *
              ‖⟪v ⟨0, by omega⟩, x t⟫_𝕜‖ ^ 2 * (1 - ‖⟪v ⟨0, by omega⟩, x t⟫_𝕜‖ ^ 2)) ∧
      (1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x t⟫_𝕜‖ ^ 2 →
        1 - ε / 2 ≤ ‖⟪v ⟨0, by omega⟩, x (t + 1)⟫_𝕜‖ ^ 2) := by
  rw [isTruncatedPowerSeq_def] at hx
  let i₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
  let c0 : ℝ := ‖⟪v i₀, x₀⟫_𝕜‖ ^ 2
  let g : ℝ := 1 - |lam i₁|
  have hg_pos : 0 < g := sub_pos.mpr hlam1
  have hg_le : g ≤ 1 := by dsimp [g]; linarith only [abs_nonneg (lam i₁)]
  have hc0_le : c0 ≤ 1 := by
    have hle : ‖⟪v i₀, x₀⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x₀⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x₀‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, hx₀, mul_one]
    dsimp [c0]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x₀⟫_𝕜]
  have hε01 : ε ∈ Set.Ioo 0 1 := ⟨hε.1, lt_of_lt_of_le hε.2 hc0_le⟩
  have hov : ε < c0 := hε.2
  have hct_bound : ∀ t : ℕ, ‖x t‖ = 1 → ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 ≤ 1 := fun t hxt ↦ by
    have hle : ‖⟪v i₀, x t⟫_𝕜‖ ≤ 1 := by
      calc
        ‖⟪v i₀, x t⟫_𝕜‖ ≤ ‖v i₀‖ * ‖x t‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [v.norm_eq_one i₀, hxt, mul_one]
    nlinarith only [hle, norm_nonneg ⟪v i₀, x t⟫_𝕜]
  have hinv : ∀ t : ℕ, ‖x t‖ = 1 ∧ min c0 (1 - ε / 2) ≤ ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 := by
    intro t
    induction t with
    | zero =>
      rw [hx.1]
      exact ⟨hx₀, min_le_left _ _⟩
    | succ t ih =>
      have hstep := sparsifiedPower_oneStep_progress hn hsys hlam0 hlam1 hx₀ hε01 hov hk
        hcomp hm ih.1 ih.2 (hx.2 t)
      refine ⟨hstep.1, ?_⟩
      rcases lt_or_ge (‖⟪v i₀, x t⟫_𝕜‖ ^ 2) (1 - ε / 2) with hlt | hge
      · have hc0_le_ct : c0 ≤ ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 := by
          rcases le_total c0 (1 - ε / 2) with hmin | hmin
          · rw [min_eq_left hmin] at ih; exact ih.2
          · rw [min_eq_right hmin] at ih; linarith only [ih.2, hlt]
        have hgrow := step3_below_growth hε01.1 hg_pos (lt_of_lt_of_le hov hc0_le_ct) hlt hstep.2
        have hge_ct : ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 ≤ ‖⟪v i₀, x (t + 1)⟫_𝕜‖ ^ 2 := by
          have hct_le1 : ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 ≤ 1 := hct_bound t ih.1
          have hnn : 0 ≤ (g / 2) * ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 * (1 - ‖⟪v i₀, x t⟫_𝕜‖ ^ 2) := by
            have h1 : 0 ≤ ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 := sq_nonneg _
            have h2 : 0 ≤ 1 - ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 := sub_nonneg.mpr hct_le1
            positivity
          linarith only [hgrow, hnn]
        exact ih.2.trans hge_ct
      · have hpres := step3_above_preserve hε01.1 hε01.2 hg_pos hg_le hge
          (hct_bound t ih.1) hstep.2
        exact (min_le_right _ _).trans hpres
  intro t
  have iht := hinv t
  have hstep := sparsifiedPower_oneStep_progress hn hsys hlam0 hlam1 hx₀ hε01 hov hk
    hcomp hm iht.1 iht.2 (hx.2 t)
  refine ⟨iht.1, iht.2, fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hc0_le_ct : c0 ≤ ‖⟪v i₀, x t⟫_𝕜‖ ^ 2 := by
      rcases le_total c0 (1 - ε / 2) with hmin | hmin
      · rw [min_eq_left hmin] at iht; exact iht.2
      · rw [min_eq_right hmin] at iht; linarith only [iht.2, hlt]
    have hgrow := step3_below_growth hε01.1 hg_pos (lt_of_lt_of_le hov hc0_le_ct) hlt hstep.2
    dsimp [g] at hgrow
    linarith only [hgrow]
  · exact step3_above_preserve hε01.1 hε01.2 hg_pos hg_le hge (hct_bound t iht.1) hstep.2

end Step3

end Papers.arxiv_2610_14620
