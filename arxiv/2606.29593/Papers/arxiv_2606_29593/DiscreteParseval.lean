module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dereziński, Xiaoyu Dong, "How AI
   settled the complexity of the oldest SGD algorithm", arXiv:2606.29593 (v1),
   https://arxiv.org/abs/2606.29593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29593.MainResult

/-!
# Complex Loewner Order & Discrete Parseval Expansion

This module establishes Loewner order-embedding and Bochner-integral positivity properties for
complexified real matrices (`complexifyMatrix`), together with the polynomial expansion of
`complexInterpProd` in powers of `z` and the discrete Parseval identity over roots of unity.
-/

public section

open Filter Function MeasureTheory Metric Matrix ProbabilityTheory Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_29593

variable {n Ω : Type*}

/-! ### 1. Complex Loewner Order & Integral Positivity -/

private noncomputable def complexifyMatrixCLM [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := complexifyMatrix
      map_add' := complexifyMatrix_add
      map_smul' := fun r A ↦ by simp }

private noncomputable def reMatrixCLM [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.map Complex.re
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun (r : ℝ) A ↦ by ext i j; simp }

private noncomputable def conjTransposeCLE [Fintype n] :
    Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := Matrix.conjTranspose
      invFun := Matrix.conjTranspose
      left_inv := Matrix.conjTranspose_conjTranspose
      right_inv := Matrix.conjTranspose_conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun (r : ℝ) A ↦ by ext i j; simp }

private noncomputable def complexQuadFormCLM [Fintype n] (x : n → ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star x ⬝ᵥ (A *ᵥ x)
      map_add' := fun A B ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun (r : ℝ) A ↦ by
        simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }

section ComplexLoewner
open scoped ComplexOrder

/-- Complexification preserves Loewner nonnegativity: `0 ≤ M → 0 ≤ complexifyMatrix M`. -/
theorem complexifyMatrix_nonneg {M : Matrix n n ℝ} (hM : 0 ≤ M) :
    0 ≤ complexifyMatrix M := by
  rw [nonneg_iff_posSemidef] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian, complexifyMatrix_conjTranspose, ← conjTranspose_eq_transpose_of_trivial,
      hM.1.eq]
  · let u : n →₀ ℝ := x.mapRange Complex.re Complex.zero_re
    let v : n →₀ ℝ := x.mapRange Complex.im Complex.zero_im
    have hmap : ∀ (f : ℂ → ℝ) (hf0 : f 0 = 0),
        (((x.mapRange f hf0).sum fun i ui ↦
            (x.mapRange f hf0).sum fun j uj ↦ star ui * M i j * uj : ℝ) : ℂ) =
          x.sum fun i xi ↦ x.sum fun j xj ↦ ((f xi * M i j * f xj : ℝ) : ℂ) := by
      intro f hf0
      simp only [star_trivial]
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      have hinner : ∀ i xi, ((x.mapRange f hf0).sum fun j uj ↦ f xi * M i j * uj) =
          x.sum fun j xj ↦ f xi * M i j * f xj := fun i xi ↦ by
        rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      simp_rw [hinner]
      simp only [Finsupp.sum, Complex.ofReal_sum, Complex.ofReal_mul]
    have hsymm : ∀ i j, M j i = M i j := fun i j ↦
      congr_fun (congr_fun (conjTranspose_eq_transpose_of_trivial M ▸ hM.1.eq) i) j
    have him : (x.sum fun i xi ↦ x.sum fun j xj ↦
        ((xi.re * M i j * xj.im - xi.im * M i j * xj.re : ℝ) : ℂ) * Complex.I) = 0 := by
      simp_rw [Complex.ofReal_sub, sub_mul]
      simp only [Finsupp.sum, Finset.sum_sub_distrib, sub_eq_zero]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm i j]; congr 2; ring
    have hpt : ∀ (i j : n) (xi xj : ℂ), star xi * complexifyMatrix M i j * xj =
        (((xi.re * M i j * xj.re : ℝ) : ℂ) + ((xi.im * M i j * xj.im : ℝ) : ℂ)) +
        ((xi.re * M i j * xj.im - xi.im * M i j * xj.re : ℝ) : ℂ) * Complex.I :=
      fun i j xi xj ↦ by apply Complex.ext <;> simp [sub_eq_add_neg]
    simp_rw [hpt, Finsupp.sum_add, ← hmap Complex.re Complex.zero_re,
      ← hmap Complex.im Complex.zero_im, him, add_zero, ← Complex.ofReal_add,
      Complex.zero_le_real]
    exact add_nonneg (hM.2 u) (hM.2 v)

/-- Complexification reflects Loewner nonnegativity: `0 ≤ complexifyMatrix M → 0 ≤ M`. -/
theorem nonneg_of_complexifyMatrix_nonneg {M : Matrix n n ℝ}
    (hM : 0 ≤ complexifyMatrix M) : 0 ≤ M := by
  rw [nonneg_iff_posSemidef] at hM ⊢
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i j; simpa [complexifyMatrix_apply] using congr_fun (congr_fun hM.1.eq i) j
  · let x : n →₀ ℂ := u.mapRange Complex.ofReal Complex.ofReal_zero
    have h0 := hM.2 x
    have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * complexifyMatrix M i j * xj) =
        ((u.sum fun i ui ↦ u.sum fun j uj ↦ star ui * M i j * uj : ℝ) : ℂ) := by
      simp only [x, star_trivial, complexifyMatrix_apply]
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      have hinner : ∀ i ui, ((u.mapRange Complex.ofReal Complex.ofReal_zero).sum fun j xj ↦
          star (ui : ℂ) * (M i j : ℂ) * xj) =
          u.sum fun j uj ↦ star (ui : ℂ) * (M i j : ℂ) * (uj : ℂ) :=
        fun i ui ↦ Finsupp.sum_mapRange_index (fun _ ↦ by simp)
      simp_rw [hinner]
      simp only [Finsupp.sum, Complex.ofReal_sum, Complex.ofReal_mul, RCLike.star_def,
        Complex.conj_ofReal]
    rwa [heq, Complex.zero_le_real] at h0

/-- Complexification is an order embedding for the Loewner partial order:
`complexifyMatrix M ≤ complexifyMatrix N ↔ M ≤ N`. -/
theorem complexifyMatrix_le_iff {M N : Matrix n n ℝ} :
    complexifyMatrix M ≤ complexifyMatrix N ↔ M ≤ N := by
  rw [← sub_nonneg, ← complexifyMatrix_sub]
  exact ⟨fun h ↦ sub_nonneg.mp (nonneg_of_complexifyMatrix_nonneg h),
    fun h ↦ complexifyMatrix_nonneg (sub_nonneg.mpr h)⟩

/-- If `0 ≤ f ω` in `Matrix n n ℂ` for every `ω`, then `0 ≤ ∫ ω, f ω ∂μ`. -/
theorem integral_nonneg_of_forall_complex [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → Matrix n n ℂ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ ∫ ω, f ω ∂μ := by
  by_cases hint : Integrable f μ
  · rw [nonneg_iff_posSemidef]
    have hH : (∫ ω, f ω ∂μ).IsHermitian := by
      change conjTransposeCLE (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ
      rw [← conjTransposeCLE.integral_comp_comm f]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hf ω).posSemidef.isHermitian.eq)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    let g : Ω → ℂ := fun ω ↦ complexQuadFormCLM x (f ω)
    have hg_int : Integrable g μ := (complexQuadFormCLM x).integrable_comp hint
    have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ (hf ω).posSemidef.dotProduct_mulVec_nonneg x
    change 0 ≤ complexQuadFormCLM x (∫ ω, f ω ∂μ)
    rw [← (complexQuadFormCLM x).integral_comp_comm hint, RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · change 0 ≤ Complex.reCLM (∫ ω, g ω ∂μ)
      rw [← Complex.reCLM.integral_comp_comm hg_int]
      exact integral_nonneg fun ω ↦ (RCLike.nonneg_iff.mp (hg_nonneg ω)).1
    · change Complex.imCLM (∫ ω, g ω ∂μ) = 0
      rw [← Complex.imCLM.integral_comp_comm hg_int,
        show (fun ω ↦ Complex.imCLM (g ω)) = fun _ ↦ (0 : ℝ) from
          funext fun ω ↦ (RCLike.nonneg_iff.mp (hg_nonneg ω)).2, integral_zero]
  · rw [integral_undef hint]

end ComplexLoewner

/-- Bochner integration commutes with `complexifyMatrix`. -/
theorem integral_complexifyMatrix [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Matrix n n ℝ) :
    complexifyMatrix (∫ ω, f ω ∂μ) = ∫ ω, complexifyMatrix (f ω) ∂μ := by
  by_cases hint : Integrable f μ
  · exact (complexifyMatrixCLM.integral_comp_comm hint).symm
  · have hintC : ¬ Integrable (fun ω ↦ complexifyMatrix (f ω)) μ := fun hC ↦
      hint ((funext fun ω ↦ by ext i j; simp [reMatrixCLM] :
        (fun ω ↦ reMatrixCLM (complexifyMatrix (f ω))) = f) ▸ reMatrixCLM.integrable_comp hC)
    rw [integral_undef hint, integral_undef hintC, complexifyMatrix_zero]

/-- Bochner integrability is preserved by `complexifyMatrix`. -/
theorem integrable_complexifyMatrix [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix n n ℝ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ complexifyMatrix (f ω)) μ :=
  complexifyMatrixCLM.integrable_comp hf

/-! ### 2. Polynomial Expansion of `complexInterpProd` & Discrete Parseval -/

/-- Matrix polynomial coefficients in the expansion
`complexInterpProd B m z =
  ∑ r ∈ Finset.range (m + 1), z ^ r • complexifyMatrix (interpCoeff B m r)`. -/
def interpCoeff [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ) :
    ℕ → ℕ → Matrix n n ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => B m * interpCoeff B m 0
  | m + 1, r + 1 => B m * interpCoeff B m (r + 1) + (1 - B m) * interpCoeff B m r

@[simp] theorem interpCoeff_zero_zero [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ) :
    interpCoeff B 0 0 = 1 := by simp [interpCoeff]
theorem interpCoeff_zero_succ [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ) (r : ℕ) :
    interpCoeff B 0 (r + 1) = 0 := by simp [interpCoeff]
@[simp] theorem interpCoeff_succ_zero [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    interpCoeff B (m + 1) 0 = B m * interpCoeff B m 0 := by simp [interpCoeff]
@[simp] theorem interpCoeff_succ_succ [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ)
    (m r : ℕ) :
    interpCoeff B (m + 1) (r + 1) =
      B m * interpCoeff B m (r + 1) + (1 - B m) * interpCoeff B m r := by simp [interpCoeff]

@[simp]
theorem interpCoeff_of_lt [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ)
    {m r : ℕ} (h : m < r) : interpCoeff B m r = 0 := by
  induction m generalizing r with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp [interpCoeff_zero_succ]
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    rw [interpCoeff_succ_succ, ih (by omega), ih (by omega), mul_zero, mul_zero, add_zero]

/-- The degree-`0` coefficient of `complexInterpProd B m z` is `prefixProd B m`. -/
theorem interpCoeff_zero_right [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    interpCoeff B m 0 = prefixProd B m := by
  induction m with | zero => simp | succ m ih => simp [prefixProd_succ, ih]

/-- Recurrence for `firstOrderDiff B (m + 1) k` when `k < m`. -/
theorem firstOrderDiff_succ_of_lt [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ)
    {m k : ℕ} (hk : k < m) : firstOrderDiff B (m + 1) k = B m * firstOrderDiff B m k := by
  rw [firstOrderDiff_eq_mul B (Nat.lt_succ_of_lt hk), firstOrderDiff_eq_mul B hk,
    suffixProd_succ_of_le B hk]
  simp only [Nat.succ_eq_add_one, mul_assoc]

/-- Boundary formula `firstOrderDiff B (m + 1) m = (1 - B m) * prefixProd B m`. -/
theorem firstOrderDiff_succ_self [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ)
    (m : ℕ) : firstOrderDiff B (m + 1) m = (1 - B m) * prefixProd B m := by
  rw [firstOrderDiff_eq_mul B (Nat.lt_succ_self m), suffixProd_self, one_mul]

/-- The degree-`1` coefficient of `complexInterpProd B m z` is `∑ k < m, firstOrderDiff B m k`. -/
theorem interpCoeff_one_right [Fintype n] [DecidableEq n] (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    interpCoeff B m 1 = ∑ k ∈ Finset.range m, firstOrderDiff B m k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, firstOrderDiff_succ_self]
    have hsum : (∑ k ∈ Finset.range m, firstOrderDiff B (m + 1) k) =
        B m * ∑ k ∈ Finset.range m, firstOrderDiff B m k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ firstOrderDiff_succ_of_lt B (Finset.mem_range.mp hk)
    rw [hsum, ← ih, ← interpCoeff_zero_right B m]; simp

/-- Polynomial expansion of `complexInterpProd B m z` in powers of `z`. -/
theorem complexInterpProd_eq_sum_interpCoeff [Fintype n] [DecidableEq n]
    (B : ℕ → Matrix n n ℝ) (m : ℕ) (z : ℂ) :
    complexInterpProd B m z =
      ∑ r ∈ Finset.range (m + 1), z ^ r • complexifyMatrix (interpCoeff B m r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [complexInterpProd_succ, ih, complexInterpFactor_def]
    have hmul :
        (complexifyMatrix (B m) + z • (1 - complexifyMatrix (B m))) *
          ∑ r ∈ Finset.range (m + 1), z ^ r • complexifyMatrix (interpCoeff B m r) =
        (∑ r ∈ Finset.range (m + 1), z ^ r • complexifyMatrix (B m * interpCoeff B m r)) +
          ∑ r ∈ Finset.range (m + 1),
            z ^ (r + 1) • complexifyMatrix ((1 - B m) * interpCoeff B m r) := by
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun r _ ↦ by rw [mul_smul_comm, ← complexifyMatrix_mul])
        (Finset.sum_congr rfl fun r _ ↦ by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ', ← complexifyMatrix_one,
            ← complexifyMatrix_sub, ← complexifyMatrix_mul])
    rw [hmul, Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    have hmid :
        (∑ r ∈ Finset.range m, z ^ (r + 1) • complexifyMatrix (B m * interpCoeff B m (r + 1))) +
          (∑ r ∈ Finset.range m, z ^ (r + 1) • complexifyMatrix ((1 - B m) * interpCoeff B m r)) =
        ∑ r ∈ Finset.range m, z ^ (r + 1) • complexifyMatrix (interpCoeff B (m + 1) (r + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← smul_add, ← complexifyMatrix_add, interpCoeff_succ_succ]
    rw [interpCoeff_succ_zero, show interpCoeff B (m + 1) (m + 1) =
      (1 - B m) * interpCoeff B m m by simp, ← hmid]; abel

/-- Principal `N`-th root of unity `exp(2π i p / N)`. -/
noncomputable def rootOfUnity (N p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ))

theorem rootOfUnity_def (N p : ℕ) :
    rootOfUnity N p = Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ)) := by
  rw [rootOfUnity]

/-- Every `N`-th root of unity has complex norm `1`. -/
theorem norm_rootOfUnity (N p : ℕ) : ‖rootOfUnity N p‖ = 1 := by
  rw [rootOfUnity_def, show (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) / (N : ℂ)) =
    (((2 * Real.pi * (p : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) from by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem sum_rootOfUnity_pow_mul_conj_pow (m r s : ℕ) (hr : r < m + 1) (hs : s < m + 1) :
    ∑ p ∈ Finset.range (m + 1),
      rootOfUnity (m + 1) p ^ r * star (rootOfUnity (m + 1) p) ^ s =
    if r = s then ((m + 1 : ℕ) : ℂ) else 0 := by
  let N : ℕ := m + 1
  let θ : ℝ := 2 * Real.pi * ((r : ℝ) - (s : ℝ)) / (N : ℝ)
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hterm : ∀ p : ℕ, rootOfUnity N p ^ r * star (rootOfUnity N p) ^ s = w ^ p := by
    intro p
    have hconj : star (rootOfUnity N p) =
        Complex.exp (-(2 * Real.pi * Complex.I * (p : ℂ) / (N : ℂ))) := by
      rw [rootOfUnity_def, RCLike.star_def, ← Complex.exp_conj]
      congr 1
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) / (N : ℂ)) =
          Complex.I * (((2 * Real.pi * (p : ℝ) / (N : ℝ) : ℝ) : ℂ)) from by push_cast; ring,
        map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hconj, rootOfUnity_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; dsimp [w, θ]; push_cast; ring
  change ∑ p ∈ Finset.range N, rootOfUnity N p ^ r * star (rootOfUnity N p) ^ s =
    if r = s then (N : ℂ) else 0
  simp_rw [hterm]
  split_ifs with hrs
  · subst hrs; simp [w, θ]
  · have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hwN : w ^ N = 1 := by
      rw [← Complex.exp_nat_mul, show (N : ℂ) * ((θ : ℂ) * Complex.I) =
        (((r : ℤ) - (s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by
          dsimp [w, θ]; push_cast; field_simp [hNC], Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := by
      intro hw1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw1
      have him := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.re_ofNat,
        Complex.intCast_im, Complex.im_ofNat, zero_mul, sub_zero] at him
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul : (r : ℝ) - (s : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hN_ne).mp
        (mul_left_cancel₀ h2pi (by dsimp [θ] at him; linear_combination him))
      have hrN : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hr
      have hsN : (s : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hs
      have hk1 : k < 1 := Int.cast_lt.mp (by simpa using (by nlinarith : (k : ℝ) < 1))
      have hk2 : -1 < k := Int.cast_lt.mp (by simpa using (by nlinarith : (-1 : ℝ) < (k : ℝ)))
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero, Nat.cast_inj] at hmul
      exact hrs hmul
    rw [geom_sum_eq hw_ne N, hwN, sub_self, zero_div]

/-- Discrete Parseval identity over the `(m + 1)`-st roots of unity for `complexInterpProd`. -/
theorem sum_complexInterpProd_mul_conjTranspose_rootOfUnity [Fintype n] [DecidableEq n]
    (B : ℕ → Matrix n n ℝ) (m : ℕ) :
    ((1 / ((m + 1 : ℕ) : ℝ)) : ℂ) •
      ∑ p ∈ Finset.range (m + 1),
        complexInterpProd B m (rootOfUnity (m + 1) p) *
          (complexInterpProd B m (rootOfUnity (m + 1) p))ᴴ =
      complexifyMatrix
        (∑ r ∈ Finset.range (m + 1), interpCoeff B m r * (interpCoeff B m r)ᵀ) := by
  let C : ℕ → Matrix n n ℂ := fun r ↦ complexifyMatrix (interpCoeff B m r)
  have hterm : ∀ p : ℕ, complexInterpProd B m (rootOfUnity (m + 1) p) *
        (complexInterpProd B m (rootOfUnity (m + 1) p))ᴴ =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
        (rootOfUnity (m + 1) p ^ r * star (rootOfUnity (m + 1) p) ^ s) • (C r * (C s)ᴴ) := by
    intro p
    rw [complexInterpProd_eq_sum_interpCoeff B m (rootOfUnity (m + 1) p),
      conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ by
        rw [conjTranspose_smul, star_pow, smul_mul_assoc, mul_smul_comm, smul_smul])
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hdiag :
      (∑ r ∈ Finset.range (m + 1), ∑ p ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
        (rootOfUnity (m + 1) p ^ r * star (rootOfUnity (m + 1) p) ^ s) • (C r * (C s)ᴴ)) =
      ((m + 1 : ℕ) : ℂ) • ∑ r ∈ Finset.range (m + 1), C r * (C r)ᴴ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    have hr' := Finset.mem_range.mp hr
    have hinner :
        (∑ s ∈ Finset.range (m + 1),
          (∑ p ∈ Finset.range (m + 1),
            rootOfUnity (m + 1) p ^ r * star (rootOfUnity (m + 1) p) ^ s) • (C r * (C s)ᴴ)) =
        ∑ s ∈ Finset.range (m + 1),
          if s = r then ((m + 1 : ℕ) : ℂ) • (C r * (C r)ᴴ) else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [sum_rootOfUnity_pow_mul_conj_pow m r s hr' (Finset.mem_range.mp hs)]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [hinner, Finset.sum_ite_eq' (Finset.range (m + 1)) r
      (fun _ ↦ ((m + 1 : ℕ) : ℂ) • (C r * (C r)ᴴ)), ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  rw [hdiag, smul_smul]
  have hmulC : ((1 / ((m + 1 : ℕ) : ℝ)) : ℂ) * ((m + 1 : ℕ) : ℂ) = 1 := by
    exact_mod_cast (one_div_mul_cancel (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0))
  rw [hmulC, one_smul, complexifyMatrix_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [C]

/-- Pointwise Loewner upper bound on `W_{T+1} W_{T+1}ᵀ + S_{T+1} S_{T+1}ᵀ` by the average over
`(T + 2)`-nd roots of unity of `F_{T+1}(ζ_p) F_{T+1}(ζ_p)ᴴ`. -/
theorem prefixProd_sq_add_sum_firstOrderDiff_sq_le_avg_rootOfUnity [Fintype n] [DecidableEq n]
    (B : ℕ → Matrix n n ℝ) (T : ℕ) :
    complexifyMatrix
      (prefixProd B (T + 1) * (prefixProd B (T + 1))ᵀ +
        (∑ k ∈ Finset.range (T + 1), firstOrderDiff B (T + 1) k) *
          (∑ k ∈ Finset.range (T + 1), firstOrderDiff B (T + 1) k)ᵀ) ≤
      ((1 / ((T + 2 : ℕ) : ℝ)) : ℂ) •
        ∑ p ∈ Finset.range (T + 2),
          complexInterpProd B (T + 1) (rootOfUnity (T + 2) p) *
            (complexInterpProd B (T + 1) (rootOfUnity (T + 2) p))ᴴ := by
  rw [sum_complexInterpProd_mul_conjTranspose_rootOfUnity B (T + 1), complexifyMatrix_le_iff,
    ← interpCoeff_zero_right B (T + 1), ← interpCoeff_one_right B (T + 1)]
  let f : ℕ → Matrix n n ℝ := fun r ↦ interpCoeff B (T + 1) r * (interpCoeff B (T + 1) r)ᵀ
  have hsplit : (∑ r ∈ Finset.range (T + 2), f r) =
      (f 0 + f 1) + ∑ r ∈ Finset.range T, f (r + 2) := by
    rw [Finset.sum_range_succ' f (T + 1), Finset.sum_range_succ' (fun r ↦ f (r + 1)) T]; abel
  change f 0 + f 1 ≤ ∑ r ∈ Finset.range (T + 2), f r
  rw [hsplit]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun r _ ↦ (posSemidef_self_mul_conjTranspose _).nonneg)

end Papers.arxiv_2606_29593
