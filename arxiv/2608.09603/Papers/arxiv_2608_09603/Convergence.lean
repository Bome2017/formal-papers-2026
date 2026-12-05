module

public import Papers.arxiv_2608_09603.Defs
public import PaperLib.Analysis.Matrix.PencilSpectralRadius
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral

/-!
# Convergence Analysis of the Stationary BPT Iteration

This module formalizes the stationary convergence analysis (Section 2) of `arXiv:2608.09603v1`
(Mehdi Makhdomi, Davod Khojasteh Salkuyeh, and Morad Ahmadnasab, *"A block preconditioner with two
parameters for double saddle point systems in liquid crystal director modeling"*) under standard
Lean axioms. All declarations reside inside `namespace Papers.arxiv_2608_09603`.

## Main declarations

- `quadratic_roots_norm_lt_one_iff`, `polynomial_quadratic_roots_norm_lt_one_iff`: Young's complex
  root modulus criterion for real quadratic polynomials `y ^ 2 - q * y + p`.
- `bptEigPrimalSet`, `bptIterMatrix_mulVec_vec3_eq_smul_iff`, `bptIterMatrix_eigenvalue_ne_one`,
  `bptIterMatrix_eigenvector_primal_ne_zero`, `bptIterMatrix_eigenpair_elimination`,
  `bptIterMatrix_eigenvalue_quadratic_eq`: normalized real primal eigenvector set `\mathcal{D}` and
  block eigenpair elimination to a scalar quadratic equation.
- `bpt_young_first_cond_iff`, `bpt_young_second_cond_iff`, `bpt_min_young_bounds_eq`,
  `bpt_spectralRadius_lt_one_iff`, `bpt_convergence_iff`, `bptEigPrimalSet_cond_iff_posDef`,
  `bpt_convergence_iff_posDef`: exact stationary convergence equivalence on `\mathcal{D}` and
  positive-definite matrix criterion `(A + (2 α + 1 / (2 β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C).PosDef`.
- `horn_johnson_posSemidef_iff_spectralRadius_le_one`,
  `horn_johnson_posDef_iff_spectralRadius_lt_one`, `sub_posDef_iff_spectralRadius_inv_mul_lt_one`,
  `bpt_converges_of_sub_posDef`, `bpt_converges_of_spectralRadius_lt_one`: Horn–Johnson pencil
  spectral radius criteria and unconditional convergence for all `α, β > 0` whenever
  `(A - Cᵀ * D⁻¹ * C).PosDef` ↔ `ρ(A⁻¹ Cᵀ D⁻¹ C) < 1`.

## Source correspondence

- `arXiv:2608.09603v1` (Section 2):
  - Lemma 1: `quadratic_roots_norm_lt_one_iff`, `polynomial_quadratic_roots_norm_lt_one_iff`.
  - Theorem 1 (Eqs. (10)–(24)): `bptEigPrimalSet`, `bptEigPrimalSet_def`, `mem_bptEigPrimalSet_iff`,
    `bptIterMatrix_mulVec_vec3_eq_smul_iff`, `bptIterMatrix_map_ofReal_eigenvalue_ne_one`,
    `bptIterMatrix_eigenvalue_ne_one`, `bptIterMatrix_eigenvector_primal_ne_zero`,
    `bptIterMatrix_eigenpair_elimination`, `bptIterMatrix_eigenvalue_quadratic_eq`,
    `bpt_young_first_cond_iff`, `bpt_young_second_cond_iff`, `bpt_min_young_bounds_eq`,
    `bpt_spectralRadius_lt_one_iff`, `bpt_convergence_iff`, `bptEigPrimalSet_cond_iff_posDef`,
    `bpt_convergence_iff_posDef`.
  - Lemma 2: `horn_johnson_posSemidef_iff_spectralRadius_le_one`,
    `horn_johnson_posDef_iff_spectralRadius_lt_one`.
  - Remark 1: `posSemidef_transpose_mul_inv_mul_self`,
    `sub_posDef_iff_spectralRadius_inv_mul_lt_one`, `bpt_converges_of_sub_posDef`,
    `bpt_converges_of_spectralRadius_lt_one`.
-/
public section
namespace Papers.arxiv_2608_09603
open Matrix Filter

/-! ### 1. Young's Quadratic Root Criterion -/
private lemma complex_im_ne_zero_quadratic {p q : ℝ} {y : ℂ}
    (hy : y ^ 2 - (q : ℂ) * y + (p : ℂ) = 0) (him : y.im ≠ 0) : q = 2 * y.re ∧ ‖y‖ ^ 2 = p := by
  have hre := congr_arg Complex.re hy; have him_eq := congr_arg Complex.im hy
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, Complex.zero_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, add_zero, zero_mul, Complex.zero_im] at hre him_eq
  have hq : q = 2 * y.re := by
    rcases mul_eq_zero.mp (show y.im * (2 * y.re - q) = 0 by linarith) with h0 | h0
    · exact absurd h0 him
    · linarith
  refine ⟨hq, ?_⟩; rw [Complex.sq_norm, Complex.normSq_apply]; rw [hq] at hre
  linear_combination -hre

/-- Every complex root `y` of `y ^ 2 - q * y + p = 0` (`p, q : ℝ`) satisfies `‖y‖ < 1` iff
`|p| < 1` and `|q| < 1 + p`. -/
theorem quadratic_roots_norm_lt_one_iff (p q : ℝ) :
    (∀ y : ℂ, y ^ 2 - (q : ℂ) * y + (p : ℂ) = 0 → ‖y‖ < 1) ↔ |p| < 1 ∧ |q| < 1 + p := by
  rcases lt_or_ge (q ^ 2) (4 * p) with hdisc | hdisc
  · set s : ℝ := Real.sqrt (4 * p - q ^ 2); have hs_pos : 0 < 4 * p - q ^ 2 := sub_pos.mpr hdisc
    have hs_sq : s ^ 2 = 4 * p - q ^ 2 := Real.sq_sqrt hs_pos.le
    set y₀ : ℂ := ((q / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
    have hy₀_re : y₀.re = q / 2 := by simp [y₀]
    have hy₀_im : y₀.im = s / 2 := by simp [y₀]
    have hy₀ : y₀ ^ 2 - (q : ℂ) * y₀ + (p : ℂ) = 0 := Complex.ext
      (by simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, hy₀_re, hy₀_im, zero_mul, sub_zero, Complex.zero_re]
          linear_combination -hs_sq / 4)
      (by simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, hy₀_re, hy₀_im, zero_mul, add_zero, Complex.zero_im]; ring)
    refine ⟨fun hall ↦ ?_, fun ⟨hp, _⟩ y hy ↦ ?_⟩
    · have hy₀_norm : ‖y₀‖ ^ 2 = p := (complex_im_ne_zero_quadratic hy₀
        (by rw [hy₀_im]; exact div_ne_zero (Real.sqrt_pos.mpr hs_pos).ne' two_ne_zero)).2
      have hp_lt : p < 1 := by nlinarith [hall y₀ hy₀, norm_nonneg y₀]
      exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg q], hp_lt⟩,
        abs_lt.mpr ⟨by nlinarith [sq_nonneg (1 + p + q), sq_nonneg (1 - p)],
          by nlinarith [sq_nonneg (1 + p - q), sq_nonneg (1 - p)]⟩⟩
    · have him : y.im ≠ 0 := fun him0 ↦ by
        have hre := congr_arg Complex.re hy
        simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, him0, mul_zero, sub_zero, Complex.zero_re] at hre
        nlinarith [sq_nonneg (y.re - q / 2)]
      nlinarith [norm_nonneg y, (abs_lt.mp hp).2, (complex_im_ne_zero_quadratic hy him).2]
  · set s : ℝ := Real.sqrt (q ^ 2 - 4 * p); have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = q ^ 2 - 4 * p := Real.sq_sqrt (sub_nonneg.mpr hdisc)
    set r₁ : ℝ := (q + s) / 2; set r₂ : ℝ := (q - s) / 2
    have hfac : ∀ y : ℂ, y ^ 2 - (q : ℂ) * y + (p : ℂ) = (y - (r₁ : ℂ)) * (y - (r₂ : ℂ)) :=
      fun y ↦ by
        rw [← (by ring : r₁ + r₂ = q), ← (by dsimp [r₁, r₂]; nlinarith : r₁ * r₂ = p)]
        push_cast; ring
    have hiff : (∀ y : ℂ, y ^ 2 - (q : ℂ) * y + (p : ℂ) = 0 → ‖y‖ < 1) ↔ |r₁| < 1 ∧ |r₂| < 1 :=
      ⟨fun hall ↦ ⟨by simpa [Complex.norm_real, Real.norm_eq_abs] using hall r₁ (by simp [hfac]),
          by simpa [Complex.norm_real, Real.norm_eq_abs] using hall r₂ (by simp [hfac])⟩,
        fun ⟨hr₁, hr₂⟩ y hy ↦ by
          rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hy
          rcases hy with rfl | rfl <;> simpa [Complex.norm_real, Real.norm_eq_abs]⟩
    rw [hiff]; refine ⟨fun ⟨hr₁, hr₂⟩ ↦ ?_, fun ⟨hp, hq⟩ ↦ ?_⟩
    · rw [abs_lt] at hr₁ hr₂; have hp_eq : r₁ * r₂ = p := by dsimp [r₁, r₂]; nlinarith
      have hq_eq : r₁ + r₂ = q := by ring
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · nlinarith [mul_pos (by linarith : 0 < 1 + r₁) (by linarith : 0 < 1 - r₂),
          mul_pos (by linarith : 0 < 1 - r₁) (by linarith : 0 < 1 + r₂)]
      · nlinarith [mul_pos (by linarith : 0 < 1 - r₁) (by linarith : 0 < 1 - r₂),
          mul_pos (by linarith : 0 < 1 + r₁) (by linarith : 0 < 1 + r₂)]
      · nlinarith [mul_pos (by linarith : 0 < 1 + r₁) (by linarith : 0 < 1 + r₂)]
      · nlinarith [mul_pos (by linarith : 0 < 1 - r₁) (by linarith : 0 < 1 - r₂)]
    · rw [abs_lt] at hp hq
      have hs1 : s < 2 - q := by nlinarith [show s ^ 2 < (2 - q) ^ 2 by nlinarith]
      have hs2 : s < 2 + q := by nlinarith [show s ^ 2 < (2 + q) ^ 2 by nlinarith]
      exact ⟨abs_lt.mpr ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩,
        abs_lt.mpr ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩⟩

/-- Polynomial root-multiset formulation of Young's quadratic root criterion over `ℂ`. -/
theorem polynomial_quadratic_roots_norm_lt_one_iff (p q : ℝ) :
    (∀ y ∈ (Polynomial.X ^ 2 - Polynomial.C (q : ℂ) * Polynomial.X +
        Polynomial.C (p : ℂ)).roots, ‖y‖ < 1) ↔ |p| < 1 ∧ |q| < 1 + p := by
  set P := Polynomial.X ^ 2 - Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C (p : ℂ)
  have hP_ne : P ≠ 0 := fun h0 ↦ by simpa [P] using congr_arg (fun Q ↦ Q.coeff 2) h0
  rw [← quadratic_roots_norm_lt_one_iff]; refine forall_congr' fun y ↦ imp_congr_left ?_
  rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]; simp [P]

/-! ### 2. Eigenpair Reduction and Stationary Convergence Criterion -/

private lemma posSemidef_transpose_mul_self {n m : Type*} [Finite n] [Fintype m]
    (B : Matrix m n ℝ) : (Bᵀ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

/-- For SPD `D : Matrix p p ℝ` and any `C : Matrix p n ℝ`, `Cᵀ * D⁻¹ * C` is symmetric PSD. -/
theorem posSemidef_transpose_mul_inv_mul_self {n p : Type*} [Finite n] [Fintype p] [DecidableEq p]
    {D : Matrix p p ℝ} (hD : D.PosDef) (C : Matrix p n ℝ) :
    (Cᵀ * D⁻¹ * C).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.conjTranspose_mul_mul_same hD.inv.posSemidef C
private lemma abs_dotProduct_symm_le {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (v : n → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ max |hM.minEigenvalue| |hM.maxEigenvalue| * (v ⬝ᵥ v) := by
  have hv_nn : 0 ≤ v ⬝ᵥ v := by simpa [star_trivial] using dotProduct_self_star_nonneg v
  rw [abs_le]; refine ⟨?_, by
    nlinarith [hM.dotProduct_mulVec_le_maxEigenvalue_mul v,
      (le_abs_self hM.maxEigenvalue).trans (le_max_right |hM.minEigenvalue| |hM.maxEigenvalue|)]⟩
  have h1 : -max |hM.minEigenvalue| |hM.maxEigenvalue| ≤ hM.minEigenvalue := by
    linarith [le_max_left |hM.minEigenvalue| |hM.maxEigenvalue|, neg_abs_le hM.minEigenvalue]
  nlinarith [hM.minEigenvalue_mul_dotProduct_le v]
private lemma maxEigenvalue_sub_le {n : Type*} [Fintype n] [Nonempty n] {M₁ M₂ : Matrix n n ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) {δ : ℝ}
    (hbound : ∀ v : n → ℝ, |v ⬝ᵥ ((M₁ - M₂) *ᵥ v)| ≤ δ * (v ⬝ᵥ v)) :
    |h₁.maxEigenvalue - h₂.maxEigenvalue| ≤ δ := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have hle : h₁.maxEigenvalue ≤ h₂.maxEigenvalue + δ :=
      h₁.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ by
        have hb := (abs_le.mp (hbound v)).2; rw [sub_mulVec, dotProduct_sub] at hb
        linarith [h₂.dotProduct_mulVec_le_maxEigenvalue_mul v]
    linarith
  · have hle : h₂.maxEigenvalue ≤ h₁.maxEigenvalue + δ :=
      h₂.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ by
        have hb := (abs_le.mp (hbound v)).1; rw [sub_mulVec, dotProduct_sub] at hb
        linarith [h₁.dotProduct_mulVec_le_maxEigenvalue_mul v]
    linarith
private lemma rayleigh_to_quadratic {K : Type*} [Field K] {a b c α β μ : K} (hβ : β ≠ 0)
    (hμ1 : μ ≠ 1) (hden : a * β + α * β * b + b ≠ 0)
    (hdot : α * b - c = μ * a + α * μ * b + (μ ^ 2 / (β * (μ - 1))) * b) :
    α * β * b * (μ - 1) - β * c * (μ - 1) =
        β * a * μ * (μ - 1) + α * β * b * μ * (μ - 1) + b * μ ^ 2 ∧
      μ ^ 2 - ((a * β + 2 * α * β * b - β * c) / (a * β + α * β * b + b)) * μ +
        ((α * β * b - β * c) / (a * β + α * β * b + b)) = 0 := by
  have hμsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hcleared : α * β * b * (μ - 1) - β * c * (μ - 1) =
      β * a * μ * (μ - 1) + α * β * b * μ * (μ - 1) + b * μ ^ 2 := by
    linear_combination congr_arg (· * (β * (μ - 1))) hdot +
      (by field_simp [hβ, hμsub] : (μ ^ 2 / (β * (μ - 1))) * b * (β * (μ - 1)) = b * μ ^ 2)
  refine ⟨hcleared, ?_⟩; generalize hd : a * β + α * β * b + b = d at hden ⊢
  have hnum : μ ^ 2 * d - (a * β + 2 * α * β * b - β * c) * μ + (α * β * b - β * c) = 0 := by
    rw [← hd]; linear_combination -hcleared
  rw [show μ ^ 2 - ((a * β + 2 * α * β * b - β * c) / d) * μ + ((α * β * b - β * c) / d) =
    (μ ^ 2 * d - (a * β + 2 * α * β * b - β * c) * μ + (α * β * b - β * c)) / d by
    field_simp [hden], hnum, zero_div]
private lemma map_ofReal_mul {I J L : Type*} [Fintype J] (M : Matrix I J ℝ) (N : Matrix J L ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext; simp [Matrix.mul_apply]
private lemma map_ofReal_mulVec {I J : Type*} [Fintype J] (M : Matrix I J ℝ) (v : J → ℝ) :
    M.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) = Complex.ofReal ∘ (M *ᵥ v) := by
  ext; simp [Matrix.mulVec, dotProduct]
private lemma map_ofReal_bptQ {n m p : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    (bptQ A B C D α β).map Complex.ofReal = bptQ (A.map Complex.ofReal) (B.map Complex.ofReal)
      (C.map Complex.ofReal) (D.map Complex.ofReal) (α : ℂ) (β : ℂ) := by
  rw [bptQ_def, bptQ_def, fromBlocks3_map]; congr 1
  · ext; simp [← Matrix.transpose_map, ← map_ofReal_mul]
  · ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]
  · ext; simp
private lemma map_ofReal_bptL {n m p : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (α β : ℝ) :
    (bptL (p := p) B C α β).map Complex.ofReal =
      bptL (p := p) (B.map Complex.ofReal) (C.map Complex.ofReal) (α : ℂ) (β : ℂ) := by
  rw [bptL_def, bptL_def, fromBlocks3_map]; congr 1
  · ext; simp [← Matrix.transpose_map, ← map_ofReal_mul]
  · ext; simp
  · ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]

section Theorem1
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]

/-- Normalized primal real eigenvector set `\mathcal{D}` of `bptIterMatrix A B C D α β`. -/
def bptEigPrimalSet (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ)
    (α β : ℝ) : Set (n → ℝ) :=
  {x | x ⬝ᵥ x = 1 ∧ ∃ (y : m → ℝ) (z : p → ℝ) (μ : ℝ),
    bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z}
/-- Definitional unfolding of `bptEigPrimalSet`. -/
theorem bptEigPrimalSet_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ)
    (D : Matrix p p ℝ) (α β : ℝ) : bptEigPrimalSet A B C D α β = {x | x ⬝ᵥ x = 1 ∧
      ∃ (y : m → ℝ) (z : p → ℝ) (μ : ℝ),
        bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z} := by rfl
@[simp] theorem mem_bptEigPrimalSet_iff {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix p n ℝ}
    {D : Matrix p p ℝ} {α β : ℝ} {x : n → ℝ} : x ∈ bptEigPrimalSet A B C D α β ↔ x ⬝ᵥ x = 1 ∧
      ∃ (y : m → ℝ) (z : p → ℝ) (μ : ℝ),
        bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z := by rfl
private lemma bpt_field_eigenpair_iff {K : Type*} [Field K] {A : Matrix n n K} {B : Matrix m n K}
    {C : Matrix p n K} {D : Matrix p p K} {α β : K} (hQ : IsUnit (bptQ A B C D α β)) (μ : K)
    (x : n → K) (y : m → K) (z : p → K) :
    ((bptQ A B C D α β)⁻¹ * bptL B C α β) *ᵥ vec3 x y z = μ • vec3 x y z ↔
      α • (Bᵀ *ᵥ (B *ᵥ x)) - Cᵀ *ᵥ z = μ • (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y) ∧
        -(β • y) = μ • (B *ᵥ x - β • y) ∧ μ • (C *ᵥ x - D *ᵥ z) = 0 := by
  have hQ_det := (bptQ A B C D α β).isUnit_iff_isUnit_det.mp hQ
  have heq : ((bptQ A B C D α β)⁻¹ * bptL B C α β) *ᵥ vec3 x y z = μ • vec3 x y z ↔
      bptL B C α β *ᵥ vec3 x y z = μ • (bptQ A B C D α β *ᵥ vec3 x y z) :=
    ⟨fun h ↦ by
        have hmul := congr_arg (bptQ A B C D α β *ᵥ ·) h
        rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ_det, Matrix.one_mul,
          mulVec_smul] at hmul,
      fun h ↦ by
        have hmul := congr_arg ((bptQ A B C D α β)⁻¹ *ᵥ ·) h
        rwa [mulVec_smul, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hQ_det,
          one_mulVec] at hmul⟩
  rw [heq, bptL_mulVec_vec3, bptQ_mulVec_vec3, vec3_smul, vec3_ext_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm
private lemma bpt_field_elimination {K : Type*} [Field K] {A : Matrix n n K} {B : Matrix m n K}
    {C : Matrix p n K} {D : Matrix p p K} {α β : K} (hQ : IsUnit (bptQ A B C D α β)) (hD : IsUnit D)
    (hβ : β ≠ 0) {μ : K} {x : n → K} {y : m → K} {z : p → K} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (heig : ((bptQ A B C D α β)⁻¹ * bptL B C α β) *ᵥ vec3 x y z = μ • vec3 x y z) :
    y = (μ / (β * (μ - 1))) • (B *ᵥ x) ∧ z = D⁻¹ *ᵥ (C *ᵥ x) ∧
      α • ((Bᵀ * B) *ᵥ x) - (Cᵀ * D⁻¹ * C) *ᵥ x =
        μ • (A *ᵥ x) + (α * μ) • ((Bᵀ * B) *ᵥ x) + (μ ^ 2 / (β * (μ - 1))) • ((Bᵀ * B) *ᵥ x) := by
  obtain ⟨heq1, heq2, heq3⟩ := (bpt_field_eigenpair_iff hQ μ x y z).mp heig
  have hdenom : β * (μ - 1) ≠ 0 := mul_ne_zero hβ (sub_ne_zero.mpr hμ1)
  have hy : y = (μ / (β * (μ - 1))) • (B *ᵥ x) := by
    ext j; have hj := congr_fun heq2 j
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj ⊢
    rw [div_mul_eq_mul_div, ← (by linear_combination hj : (β * (μ - 1)) * y j = μ * (B *ᵥ x) j),
      mul_div_cancel_left₀ _ hdenom]
  have hCx : C *ᵥ x = D *ᵥ z := sub_eq_zero.mp ((smul_eq_zero.mp heq3).resolve_left hμ0)
  have hz : z = D⁻¹ *ᵥ (C *ᵥ x) := by
    rw [hCx, mulVec_mulVec, nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hD), one_mulVec]
  refine ⟨hy, hz, ?_⟩; rw [hy, hz, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec] at heq1
  ext i; have hi := congr_fun heq1 i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi
/-- Block-system characterization of an eigenpair of `bptIterMatrix A B C D α β`. -/
theorem bptIterMatrix_mulVec_vec3_eq_smul_iff {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (μ : ℝ) (x : n → ℝ) (y : m → ℝ) (z : p → ℝ) :
    bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z ↔
      α • (Bᵀ *ᵥ (B *ᵥ x)) - Cᵀ *ᵥ z = μ • (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y) ∧
        -(β • y) = μ • (B *ᵥ x - β • y) ∧ μ • (C *ᵥ x - D *ᵥ z) = 0 := by
  rw [bptIterMatrix_def]; exact bpt_field_eigenpair_iff (isUnit_bptQ hA hD B C hα hβ) μ x y z
/-- Under `A.PosDef`, `D.PosDef`, `B.HasFullRowRank`, and `α, β > 0`, `1` is never a complex
eigenvalue of `(bptIterMatrix A B C D α β).map Complex.ofReal`. -/
theorem bptIterMatrix_map_ofReal_eigenvalue_ne_one {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    {B : Matrix m n ℝ} (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {μ : ℂ} {u : (n ⊕ m) ⊕ p → ℂ} (hu : u ≠ 0)
    (heig : (bptIterMatrix A B C D α β).map Complex.ofReal *ᵥ u = μ • u) : μ ≠ 1 := by
  rintro rfl; have hQ := isUnit_bptQ hA hD B C hα hβ
  have hQC_det := ((bptQ A B C D α β).map Complex.ofReal).isUnit_iff_isUnit_det.mp
    (isUnit_map_ofReal_iff.mpr hQ)
  rw [bptIterMatrix_eq_splittingIterMatrix, ← splittingIterMatrix_map_ofReal hQ,
    splittingIterMatrix_def, one_smul] at heig
  have hLQ := congr_arg ((bptQ A B C D α β).map Complex.ofReal *ᵥ ·) heig
  rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hQC_det, Matrix.one_mul] at hLQ
  have hdsp : (dspMatrix A B C D).map Complex.ofReal *ᵥ u = 0 := by
    rw [show (dspMatrix A B C D).map Complex.ofReal = (bptQ A B C D α β).map Complex.ofReal -
      (bptL B C α β).map Complex.ofReal by rw [dspMatrix_eq_bptQ_sub_bptL A B C D α β]; ext; simp,
      sub_mulVec, hLQ, sub_self]
  have hdetC := ((dspMatrix A B C D).map Complex.ofReal).isUnit_iff_isUnit_det.mp
    (isUnit_map_ofReal_iff.mpr ((isUnit_dspMatrix_iff_hasFullRowRank hA hD B C).mpr hB))
  have h := congr_arg (((dspMatrix A B C D).map Complex.ofReal)⁻¹ *ᵥ ·) hdsp
  rw [mulVec_mulVec, nonsing_inv_mul _ hdetC, one_mulVec, mulVec_zero] at h; exact hu h
/-- Under `A.PosDef`, `D.PosDef`, `B.HasFullRowRank`, and `α, β > 0`, `1` is never a real
eigenvalue of `bptIterMatrix A B C D α β`. -/
theorem bptIterMatrix_eigenvalue_ne_one {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ}
    (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {μ : ℝ} {u : (n ⊕ m) ⊕ p → ℝ} (hu : u ≠ 0)
    (heig : bptIterMatrix A B C D α β *ᵥ u = μ • u) : μ ≠ 1 := fun hμ1 ↦
  bptIterMatrix_map_ofReal_eigenvalue_ne_one (μ := (μ : ℂ)) (u := Complex.ofReal ∘ u) C hA hD hB
    hα hβ (fun h0 ↦ hu (funext fun idx ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 idx)))
    (by rw [map_ofReal_mulVec, heig]; ext idx; simp) (by exact_mod_cast hμ1)
/-- Any nonzero real eigenvector `vec3 x y z` of `bptIterMatrix` with `μ ≠ 0` has `x ≠ 0`. -/
theorem bptIterMatrix_eigenvector_primal_ne_zero {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    {B : Matrix m n ℝ} (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {μ : ℝ} {x : n → ℝ} {y : m → ℝ} {z : p → ℝ}
    (hu : vec3 x y z ≠ 0) (hμ0 : μ ≠ 0)
    (heig : bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z) : x ≠ 0 := fun hx0 ↦ by
  have hμ1 := bptIterMatrix_eigenvalue_ne_one C hA hD hB hα hβ hu heig
  rw [bptIterMatrix_def] at heig
  obtain ⟨hy, hz, _⟩ :=
    bpt_field_elimination (isUnit_bptQ hA hD B C hα hβ) hD.isUnit hβ.ne' hμ0 hμ1 heig
  exact hu (by simp [hx0, hy, hz, vec3_zero])
/-- Elimination formulas for `y`, `z`, and the reduced primal equation when `μ ≠ 0, 1`. -/
theorem bptIterMatrix_eigenpair_elimination {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {μ : ℝ} {x : n → ℝ} {y : m → ℝ} {z : p → ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (heig : bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z) :
    y = (μ / (β * (μ - 1))) • (B *ᵥ x) ∧ z = D⁻¹ *ᵥ (C *ᵥ x) ∧
      α • ((Bᵀ * B) *ᵥ x) - (Cᵀ * D⁻¹ * C) *ᵥ x =
        μ • (A *ᵥ x) + (α * μ) • ((Bᵀ * B) *ᵥ x) + (μ ^ 2 / (β * (μ - 1))) • ((Bᵀ * B) *ᵥ x) := by
  rw [bptIterMatrix_def] at heig
  exact bpt_field_elimination (isUnit_bptQ hA hD B C hα hβ) hD.isUnit hβ.ne' hμ0 hμ1 heig
/-- Quadratic equation satisfied by any real eigenvalue `μ ≠ 0, 1` of `bptIterMatrix A B C D α β`
in terms of the primal quadratic forms `a`, `b`, and `c`. -/
theorem bptIterMatrix_eigenvalue_quadratic_eq {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {μ : ℝ} {x : n → ℝ} {y : m → ℝ} {z : p → ℝ} (hx : x ≠ 0) (hμ0 : μ ≠ 0)
    (hμ1 : μ ≠ 1) (heig : bptIterMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z) :
    let a := x ⬝ᵥ (A *ᵥ x); let b := x ⬝ᵥ ((Bᵀ * B) *ᵥ x); let c := x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x)
    0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      α * b - c = μ * a + α * μ * b + (μ ^ 2 / (β * (μ - 1))) * b ∧
      α * β * b * (μ - 1) - β * c * (μ - 1) =
        β * a * μ * (μ - 1) + α * β * b * μ * (μ - 1) + b * μ ^ 2 ∧
      μ ^ 2 - ((a * β + 2 * α * β * b - β * c) / (a * β + α * β * b + b)) * μ +
        ((α * β * b - β * c) / (a * β + α * β * b + b)) = 0 := by
  intro a b c; have ha : 0 < a := by simpa [a, star_trivial] using hA.dotProduct_mulVec_pos hx
  have hb : 0 ≤ b := by
    simpa [b, star_trivial] using (posSemidef_transpose_mul_self B).dotProduct_mulVec_nonneg x
  have hc : 0 ≤ c := by
    simpa [c, star_trivial] using
      (posSemidef_transpose_mul_inv_mul_self hD C).dotProduct_mulVec_nonneg x
  obtain ⟨_, _, hred⟩ := bptIterMatrix_eigenpair_elimination hA hD B C hα hβ hμ0 hμ1 heig
  have hdot := congr_arg (x ⬝ᵥ ·) hred
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  change α * b - c = μ * a + α * μ * b + (μ ^ 2 / (β * (μ - 1))) * b at hdot
  obtain ⟨hcleared, hquad⟩ :=
    rayleigh_to_quadratic hβ.ne' hμ1 (by positivity : 0 < a * β + α * β * b + b).ne' hdot
  exact ⟨ha, hb, hc, hdot, hcleared, hquad⟩
/-- First Young inequality reduction for `a, α, β > 0` and `b, c ≥ 0`. -/
theorem bpt_young_first_cond_iff {a b c α β : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hα : 0 < α) (hβ : 0 < β) :
    |(α * β * b - β * c) / (a * β + α * β * b + b)| < 1 ↔ c - a < ((2 * α * β + 1) / β) * b := by
  have hden : 0 < a * β + α * β * b + b := by positivity
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt, div_mul_eq_mul_div, lt_div_iff₀ hβ]
  exact ⟨fun ⟨hlo, _⟩ ↦ by linarith, fun hlt ↦ ⟨by linarith, by nlinarith [mul_nonneg hβ.le hc]⟩⟩
/-- Second Young inequality reduction for `a, b, α, β > 0` and `c : ℝ`. -/
theorem bpt_young_second_cond_iff {a b α β : ℝ} (c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    |(a * β + 2 * α * β * b - β * c) / (a * β + α * β * b + b)| <
        1 + (α * β * b - β * c) / (a * β + α * β * b + b) ↔
      c - a < ((4 * α * β + 1) / (2 * β)) * b := by
  have hden : 0 < a * β + α * β * b + b := by positivity
  rw [show 1 + (α * β * b - β * c) / (a * β + α * β * b + b) =
      (a * β + 2 * α * β * b + b - β * c) / (a * β + α * β * b + b) by field_simp [hden.ne']; ring,
    abs_div, abs_of_pos hden, div_lt_div_iff_of_pos_right hden, abs_lt, div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity : 0 < 2 * β)]
  exact ⟨fun ⟨hlo, _⟩ ↦ by linarith, fun hlt ↦ ⟨by linarith, by linarith⟩⟩
/-- Minimum of the two Young upper bounds equals `(2 * α + 1 / (2 * β)) * b` for `b ≥ 0, β > 0`. -/
theorem bpt_min_young_bounds_eq {b α β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) :
    min (((2 * α * β + 1) / β) * b) (((4 * α * β + 1) / (2 * β)) * b) =
      (2 * α + 1 / (2 * β)) * b := by
  rw [show ((4 * α * β + 1) / (2 * β)) * b = (2 * α + 1 / (2 * β)) * b by field_simp [hβ.ne']; ring,
    show ((2 * α * β + 1) / β) * b = (2 * α + 1 / β) * b by field_simp [hβ.ne'], min_eq_right]
  have hhalf : 1 / (2 * β) ≤ 1 / β := by rw [div_le_div_iff₀ (by positivity) hβ]; linarith
  exact mul_le_mul_of_nonneg_right (by linarith) hb
private lemma bpt_spectralRadius_lt_one_of_eigPrimalSet_cond {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    {B : Matrix m n ℝ} (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcond : ∀ x ∈ bptEigPrimalSet A B C D α β,
      x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) <
        (2 * α + 1 / (2 * β)) * (x ⬝ᵥ ((Bᵀ * B) *ᵥ x))) :
    spectralRadius ℂ ((bptIterMatrix A B C D α β).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]; intro μ w hw heig
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hμ1 := bptIterMatrix_map_ofReal_eigenvalue_ne_one C hA hD hB hα hβ hw heig
  by_cases him : μ.im ≠ 0
  · set x : n → ℂ := fun i ↦ w (Sum.inl (Sum.inl i))
    set y : m → ℂ := fun j ↦ w (Sum.inl (Sum.inr j)); set z : p → ℂ := fun k ↦ w (Sum.inr k)
    have hw_eq : vec3 x y z = w := vec3_surjective w; rw [← hw_eq] at heig hw
    have hQ := isUnit_bptQ hA hD B C hα hβ
    have hQC : IsUnit (bptQ (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
        (D.map Complex.ofReal) (α : ℂ) (β : ℂ)) := by
      rw [← map_ofReal_bptQ]; exact isUnit_map_ofReal_iff.mpr hQ
    have heigF : ((bptQ (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
        (D.map Complex.ofReal) (α : ℂ) (β : ℂ))⁻¹ *
        bptL (B.map Complex.ofReal) (C.map Complex.ofReal) (α : ℂ) (β : ℂ)) *ᵥ vec3 x y z =
        μ • vec3 x y z := by
      rwa [← map_ofReal_bptQ, ← map_ofReal_bptL, ← splittingIterMatrix_def,
        splittingIterMatrix_map_ofReal hQ, ← bptIterMatrix_eq_splittingIterMatrix]
    obtain ⟨hy, hz, hred⟩ := bpt_field_elimination hQC (isUnit_map_ofReal_iff.mpr hD.isUnit)
      (Complex.ofReal_ne_zero.mpr hβ.ne') hμ0 hμ1 heigF
    have hx_ne : x ≠ 0 := fun hx0 ↦ hw (by simp [hx0, hy, hz, vec3_zero])
    rw [show (B.map Complex.ofReal)ᵀ * B.map Complex.ofReal = (Bᵀ * B).map Complex.ofReal by
        rw [← Matrix.transpose_map, ← map_ofReal_mul],
      show (C.map Complex.ofReal)ᵀ * (D.map Complex.ofReal)⁻¹ * C.map Complex.ofReal =
        (Cᵀ * D⁻¹ * C).map Complex.ofReal by
        rw [inv_map_ofReal hD.isUnit, ← Matrix.transpose_map, ← map_ofReal_mul Cᵀ D⁻¹,
          ← map_ofReal_mul]] at hred
    have hBtB := posSemidef_transpose_mul_self B
    have hCtDC := posSemidef_transpose_mul_inv_mul_self hD C
    set a := complexQuadForm A x; set b := complexQuadForm (Bᵀ * B) x
    set c := complexQuadForm (Cᵀ * D⁻¹ * C) x
    have ha : 0 < a := hA.complexQuadForm_pos hx_ne
    have hb : 0 ≤ b := hBtB.complexQuadForm_nonneg x
    have hc : 0 ≤ c := hCtDC.complexQuadForm_nonneg x; have hdot := congr_arg (star x ⬝ᵥ ·) hred
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hA.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
      hBtB.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
      hCtDC.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal] at hdot
    change (α : ℂ) * (b : ℂ) - (c : ℂ) =
      μ * (a : ℂ) + ((α : ℂ) * μ) * (b : ℂ) + (μ ^ 2 / ((β : ℂ) * (μ - 1))) * (b : ℂ) at hdot
    have hden_pos : 0 < a * β + α * β * b + b := by positivity
    have hquadC :
        μ ^ 2 - (((a * β + 2 * α * β * b - β * c) / (a * β + α * β * b + b) : ℝ) : ℂ) * μ +
          (((α * β * b - β * c) / (a * β + α * β * b + b) : ℝ) : ℂ) = 0 := by
      push_cast; exact (rayleigh_to_quadratic (Complex.ofReal_ne_zero.mpr hβ.ne') hμ1
        (by exact_mod_cast hden_pos.ne') hdot).2
    nlinarith [norm_nonneg μ, (complex_im_ne_zero_quadratic hquadC him).2,
      (div_lt_one hden_pos).mpr (show α * β * b - β * c < a * β + α * β * b + b by nlinarith)]
  · push Not at him; set lam : ℝ := μ.re; have hμ_eq : μ = (lam : ℂ) := Complex.ext rfl him
    have hlam0 : lam ≠ 0 := fun h0 ↦ hμ0 (by simp [hμ_eq, h0])
    set u_re : (n ⊕ m) ⊕ p → ℝ := fun idx ↦ (w idx).re
    set u_im : (n ⊕ m) ⊕ p → ℝ := fun idx ↦ (w idx).im
    obtain ⟨u_r, hu_r_ne, heig_r⟩ :
        ∃ u_r : (n ⊕ m) ⊕ p → ℝ, u_r ≠ 0 ∧ bptIterMatrix A B C D α β *ᵥ u_r = lam • u_r := by
      by_cases hre0 : u_re = 0
      · refine ⟨u_im, fun him0 ↦ hw (funext fun idx ↦ Complex.ext
          (by simpa using congr_fun hre0 idx) (by simpa using congr_fun him0 idx)),
          funext fun i ↦ ?_⟩
        simpa [hμ_eq, Matrix.mulVec, dotProduct, u_im] using
          congr_arg Complex.im (congr_fun heig i)
      · refine ⟨u_re, hre0, funext fun i ↦ ?_⟩
        simpa [hμ_eq, Matrix.mulVec, dotProduct, u_re] using
          congr_arg Complex.re (congr_fun heig i)
    set xr : n → ℝ := fun i ↦ u_r (Sum.inl (Sum.inl i))
    set yr : m → ℝ := fun j ↦ u_r (Sum.inl (Sum.inr j)); set zr : p → ℝ := fun k ↦ u_r (Sum.inr k)
    have hur_eq : vec3 xr yr zr = u_r := vec3_surjective u_r; rw [← hur_eq] at hu_r_ne heig_r
    have hlam1 := bptIterMatrix_eigenvalue_ne_one C hA hD hB hα hβ hu_r_ne heig_r
    have hxr_ne := bptIterMatrix_eigenvector_primal_ne_zero C hA hD hB hα hβ hu_r_ne hlam0 heig_r
    have hxr_pos : 0 < xr ⬝ᵥ xr := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := xr)).mpr hxr_ne
    set r : ℝ := Real.sqrt (xr ⬝ᵥ xr); have hr_pos : 0 < r := Real.sqrt_pos.mpr hxr_pos
    set x' : n → ℝ := r⁻¹ • xr
    have hx'_norm : x' ⬝ᵥ x' = 1 := by
      simp only [x', dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : r * r = xr ⬝ᵥ xr := Real.mul_self_sqrt hxr_pos.le
      field_simp [hr_pos.ne']; linarith
    have heig' : bptIterMatrix A B C D α β *ᵥ vec3 x' (r⁻¹ • yr) (r⁻¹ • zr) =
        lam • vec3 x' (r⁻¹ • yr) (r⁻¹ • zr) := by rw [← vec3_smul, mulVec_smul, heig_r, smul_comm]
    have hx'_ne : x' ≠ 0 := fun h0 ↦ by simp [h0] at hx'_norm
    have hcond_x' := hcond x' ⟨hx'_norm, r⁻¹ • yr, r⁻¹ • zr, lam, heig'⟩
    obtain ⟨ha, hb, hc, hdot, _, hquad⟩ :=
      bptIterMatrix_eigenvalue_quadratic_eq hA hD B C hα hβ hx'_ne hlam0 hlam1 heig'
    set a := x' ⬝ᵥ (A *ᵥ x'); set b := x' ⬝ᵥ ((Bᵀ * B) *ᵥ x'); set c := x' ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x')
    rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · rw [← hb0] at hdot hcond_x'; simp only [mul_zero, zero_sub, add_zero] at hdot hcond_x'
      rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, eq_div_of_mul_eq ha.ne' (by linarith :
        lam * a = -c), abs_div, abs_neg, abs_of_nonneg hc, abs_of_pos ha, div_lt_one ha]; linarith
    · have hmin := bpt_min_young_bounds_eq (α := α) hb_pos.le hβ
      exact ((quadratic_roots_norm_lt_one_iff ((α * β * b - β * c) / (a * β + α * β * b + b))
        ((a * β + 2 * α * β * b - β * c) / (a * β + α * β * b + b))).mpr
        ⟨(bpt_young_first_cond_iff ha hb_pos.le hc hα hβ).mpr
            (lt_of_lt_of_le hcond_x' (hmin ▸ min_le_left _ _)),
          (bpt_young_second_cond_iff c ha hb_pos hα hβ).mpr
            (lt_of_lt_of_le hcond_x' (hmin ▸ min_le_right _ _))⟩)
        μ (by rw [hμ_eq]; exact_mod_cast hquad)
private lemma posDef_of_bpt_spectralRadius_lt_one {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hrho : spectralRadius ℂ ((bptIterMatrix A B C D α β).map Complex.ofReal) < 1) :
    (A + (2 * α + 1 / (2 * β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C).PosDef := by
  set γ : ℝ := 2 * α + 1 / (2 * β); have hA_symm := hA.isHermitian.isSymm
  have hBtB := posSemidef_transpose_mul_self B; have hBtB_symm := hBtB.isHermitian.isSymm
  have hCtDC := posSemidef_transpose_mul_inv_mul_self hD C
  have hCtDC_symm := hCtDC.isHermitian.isSymm
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr ((hA_symm.add (hBtB_symm.smul γ)).sub hCtDC_symm), fun x hx ↦ ?_⟩
  simp only [star_trivial]; by_contra hnotpos; push Not at hnotpos
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx; have : Nonempty n := ⟨i₀⟩
  set κ : ℝ → ℝ := fun s ↦ α * (s + 1) + s ^ 2 / (β * (s + 1))
  set H : ℝ → Matrix n n ℝ := fun s ↦ Cᵀ * D⁻¹ * C - s • A - κ s • (Bᵀ * B)
  have hH_symm : ∀ s : ℝ, (H s).IsSymm := fun s ↦
    (hCtDC_symm.sub (hA_symm.smul s)).sub (hBtB_symm.smul (κ s))
  set f : ℝ → ℝ := fun s ↦ (hH_symm s).maxEigenvalue
  have hf1_nonneg : 0 ≤ f 1 := by
    have hx_pos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
    have hxH1 : 0 ≤ x ⬝ᵥ (H 1 *ᵥ x) := by
      dsimp only [H]; rw [show κ 1 = γ by dsimp [κ, γ]; ring, one_smul, sub_mulVec, sub_mulVec,
        smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
        dotProduct_smul, smul_eq_mul] at hnotpos; linarith
    exact nonneg_of_mul_nonneg_left
      (hxH1.trans ((hH_symm 1).dotProduct_mulVec_le_maxEigenvalue_mul x)) hx_pos
  set lamMinA : ℝ := hA_symm.minEigenvalue; set lamMaxC : ℝ := hCtDC_symm.maxEigenvalue
  have hlamMinA_pos : 0 < lamMinA := by
    obtain ⟨u, hu1, hueig⟩ := hA_symm.exists_unit_eigenvector_minEigenvalue
    have hpos : 0 < u ⬝ᵥ (A *ᵥ u) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hu1)
    rwa [hueig, dotProduct_smul, smul_eq_mul, hu1, mul_one] at hpos
  set S : ℝ := max 1 ((|lamMaxC| + 1) / lamMinA); have h1S : 1 ≤ S := le_max_left _ _
  have hfS_neg : f S < 0 := by
    have hS1 : 0 < S + 1 := by linarith
    have hκS_pos : 0 < κ S := by dsimp only [κ]; positivity
    have hle : f S ≤ lamMaxC - S * lamMinA :=
      (hH_symm S).maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ by
        dsimp only [H]; rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub,
          dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hB_nn : 0 ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
          simpa [star_trivial] using hBtB.dotProduct_mulVec_nonneg v
        have hSA := mul_le_mul_of_nonneg_left (hA_symm.minEigenvalue_mul_dotProduct_le v)
          (by linarith : 0 ≤ S)
        linarith [hCtDC_symm.dotProduct_mulVec_le_maxEigenvalue_mul v, mul_nonneg hκS_pos.le hB_nn]
    linarith [le_abs_self lamMaxC,
      (div_le_iff₀ hlamMinA_pos).mp (le_max_right 1 ((|lamMaxC| + 1) / lamMinA))]
  have hcont_κ : ContinuousOn κ (Set.Icc 1 S) :=
    (continuous_const.mul (continuous_id.add continuous_const)).continuousOn.add
      ((continuous_id.pow 2).continuousOn.div
        (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
        fun _ hs ↦ mul_ne_zero hβ.ne' (by linarith [hs.1]))
  have hcont_f : ContinuousOn f (Set.Icc 1 S) := fun s₁ hs₁ ↦ by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    set CA := max |hA_symm.minEigenvalue| |hA_symm.maxEigenvalue|
    set CB := max |hBtB_symm.minEigenvalue| |hBtB_symm.maxEigenvalue|
    refine squeeze_zero (g := fun s₂ ↦ CA * ‖s₂ - s₁‖ + CB * ‖κ s₂ - κ s₁‖)
      (fun _ ↦ norm_nonneg _) (fun s₂ ↦ ?_) ?_
    · simp only [Real.norm_eq_abs]; refine maxEigenvalue_sub_le (hH_symm s₂) (hH_symm s₁) fun v ↦ ?_
      have hdiff : (H s₂ - H s₁) *ᵥ v =
          -(s₂ - s₁) • (A *ᵥ v) - (κ s₂ - κ s₁) • ((Bᵀ * B) *ᵥ v) := by
        dsimp only [H]; ext i
        simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiff, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have htri : |-(s₂ - s₁) * (v ⬝ᵥ (A *ᵥ v)) - (κ s₂ - κ s₁) * (v ⬝ᵥ ((Bᵀ * B) *ᵥ v))| ≤
          |s₂ - s₁| * |v ⬝ᵥ (A *ᵥ v)| + |κ s₂ - κ s₁| * |v ⬝ᵥ ((Bᵀ * B) *ᵥ v)| := by
        simpa [abs_mul, abs_sub_comm] using
          abs_sub (-(s₂ - s₁) * (v ⬝ᵥ (A *ᵥ v))) ((κ s₂ - κ s₁) * (v ⬝ᵥ ((Bᵀ * B) *ᵥ v)))
      linarith [mul_le_mul_of_nonneg_left (abs_dotProduct_symm_le hA_symm v) (abs_nonneg (s₂ - s₁)),
        mul_le_mul_of_nonneg_left (abs_dotProduct_symm_le hBtB_symm v) (abs_nonneg (κ s₂ - κ s₁))]
    · simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp
        (continuousWithinAt_id (x := s₁) (s := Set.Icc 1 S))).const_mul CA).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp (hcont_κ s₁ hs₁)).const_mul CB)
  obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ :=
    intermediate_value_Icc' h1S hcont_f ⟨hfS_neg.le, hf1_nonneg⟩
  obtain ⟨v, hv1, hv_eig⟩ := (hH_symm sStar).exists_unit_eigenvector_maxEigenvalue
  change H sStar *ᵥ v = f sStar • v at hv_eig; rw [hsStar_eq, zero_smul] at hv_eig
  set lamStar : ℝ := -sStar; have hs1 : 1 ≤ sStar := hsStar_mem.1
  have hlam_sub : lamStar - 1 ≠ 0 := by dsimp [lamStar]; linarith
  set yStar : m → ℝ := (lamStar / (β * (lamStar - 1))) • (B *ᵥ v)
  set zStar : p → ℝ := D⁻¹ *ᵥ (C *ᵥ v)
  have heig_star :
      bptIterMatrix A B C D α β *ᵥ vec3 v yStar zStar = lamStar • vec3 v yStar zStar := by
    rw [bptIterMatrix_mulVec_vec3_eq_smul_iff hA hD B C hα hβ]; refine ⟨?_, ?_, ?_⟩
    · have hHv : (Cᵀ * D⁻¹ * C) *ᵥ v - sStar • (A *ᵥ v) - κ sStar • ((Bᵀ * B) *ᵥ v) = 0 := by
        simpa [H, sub_mulVec, smul_mulVec] using hv_eig
      rw [show Cᵀ *ᵥ zStar = (Cᵀ * D⁻¹ * C) *ᵥ v by
          dsimp [zStar]; rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc],
        show Bᵀ *ᵥ yStar = (lamStar / (β * (lamStar - 1))) • ((Bᵀ * B) *ᵥ v) by
          dsimp [yStar]; rw [mulVec_smul, mulVec_mulVec], mulVec_mulVec]
      have hκ_id : -κ sStar = α * (lamStar - 1) + lamStar ^ 2 / (β * (lamStar - 1)) := by
        dsimp only [κ, lamStar]
        field_simp [hβ.ne', show sStar + 1 ≠ 0 by linarith, show -sStar - 1 ≠ 0 by linarith]; ring
      ext i; have hi := congr_fun hHv i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination -hi + congr_arg (· * ((Bᵀ * B) *ᵥ v) i) hκ_id
    · dsimp only [yStar]; ext j; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hβ.ne', hlam_sub]; ring
    · dsimp only [zStar]; rw [mulVec_mulVec, mul_nonsing_inv D
        (D.isUnit_iff_isUnit_det.mp hD.isUnit), one_mulVec, sub_self, smul_zero]
  set wStar : (n ⊕ m) ⊕ p → ℂ := Complex.ofReal ∘ vec3 v yStar zStar
  have hwStar_ne : wStar ≠ 0 := fun h0 ↦ (fun hv0 : v = 0 ↦ by simp [hv0] at hv1)
    (funext fun i ↦ by simpa [wStar, vec3_inl_inl] using congr_fun h0 (Sum.inl (Sum.inl i)))
  have hlt := (spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mp hrho) (lamStar : ℂ) wStar
    hwStar_ne (by dsimp only [wStar]; rw [map_ofReal_mulVec, heig_star]; ext
                  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul])
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp [lamStar]; linarith)] at hlt
  linarith [show -lamStar = sStar by dsimp [lamStar]; ring]
private lemma bptEigPrimalSet_cond_of_posDef {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    {B : Matrix m n ℝ} {C : Matrix p n ℝ} {α β : ℝ}
    (hPD : (A + (2 * α + 1 / (2 * β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C).PosDef) :
    ∀ x ∈ bptEigPrimalSet A B C D α β, x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) <
      (2 * α + 1 / (2 * β)) * (x ⬝ᵥ ((Bᵀ * B) *ᵥ x)) := fun x hx ↦ by
  have hpos : 0 < x ⬝ᵥ ((A + (2 * α + 1 / (2 * β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C) *ᵥ x) := by
    simpa [star_trivial] using hPD.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hx)
  rw [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hpos; linarith
/-- Spectral-radius form of the stationary BPT convergence criterion on `bptEigPrimalSet`. -/
theorem bpt_spectralRadius_lt_one_iff {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ}
    (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    spectralRadius ℂ ((bptIterMatrix A B C D α β).map Complex.ofReal) < 1 ↔
      ∀ x ∈ bptEigPrimalSet A B C D α β, x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) <
        (2 * α + 1 / (2 * β)) * (x ⬝ᵥ ((Bᵀ * B) *ᵥ x)) :=
  ⟨fun hrho ↦ bptEigPrimalSet_cond_of_posDef (posDef_of_bpt_spectralRadius_lt_one B C hA hD hα hβ
    hrho), bpt_spectralRadius_lt_one_of_eigPrimalSet_cond C hA hD hB hα hβ⟩
/-- Necessary and sufficient eigenvector convergence theorem for the stationary BPT iteration. -/
theorem bpt_convergence_iff {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ}
    (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ d u₀ : (n ⊕ m) ⊕ p → ℝ, Tendsto (fun k : ℕ ↦ (bptStep A B C D α β d)^[k] u₀)
        atTop (nhds ((dspMatrix A B C D)⁻¹ *ᵥ d))) ↔
      ∀ x ∈ bptEigPrimalSet A B C D α β, x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) <
        (2 * α + 1 / (2 * β)) * (x ⬝ᵥ ((Bᵀ * B) *ᵥ x)) := by
  rw [show bptStep A B C D α β = splittingStep (bptQ A B C D α β) (bptL B C α β) from
    funext₂ (bptStep_def A B C D α β)]
  have hconv := forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_bpt hA hD B C hα hβ) ((isUnit_dspMatrix_iff_hasFullRowRank hA hD B C).mpr hB)
  rw [← bptIterMatrix_eq_splittingIterMatrix] at hconv
  exact hconv.trans (bpt_spectralRadius_lt_one_iff C hA hD hB hα hβ)
/-- Primal eigenvector inequality holds iff `(A + γ • (Bᵀ * B) - Cᵀ * D⁻¹ * C).PosDef`. -/
theorem bptEigPrimalSet_cond_iff_posDef {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ}
    (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ x ∈ bptEigPrimalSet A B C D α β, x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x) - x ⬝ᵥ (A *ᵥ x) <
        (2 * α + 1 / (2 * β)) * (x ⬝ᵥ ((Bᵀ * B) *ᵥ x))) ↔
      (A + (2 * α + 1 / (2 * β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C).PosDef :=
  ⟨fun hcond ↦ posDef_of_bpt_spectralRadius_lt_one B C hA hD hα hβ
    ((bpt_spectralRadius_lt_one_iff C hA hD hB hα hβ).mpr hcond), bptEigPrimalSet_cond_of_posDef⟩
/-- Matrix positive-definiteness characterization of stationary BPT convergence. -/
theorem bpt_convergence_iff_posDef {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ}
    (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ d u₀ : (n ⊕ m) ⊕ p → ℝ, Tendsto (fun k : ℕ ↦ (bptStep A B C D α β d)^[k] u₀)
        atTop (nhds ((dspMatrix A B C D)⁻¹ *ᵥ d))) ↔
      (A + (2 * α + 1 / (2 * β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C).PosDef :=
  (bpt_convergence_iff C hA hD hB hα hβ).trans (bptEigPrimalSet_cond_iff_posDef C hA hD hB hα hβ)
/-- Unconditional BPT stationary convergence for all `α, β > 0` when `(A - Cᵀ * D⁻¹ * C).PosDef`. -/
theorem bpt_converges_of_sub_posDef {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ}
    {C : Matrix p n ℝ} (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    (hsub : (A - Cᵀ * D⁻¹ * C).PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (d u₀ : (n ⊕ m) ⊕ p → ℝ) : Tendsto (fun k : ℕ ↦ (bptStep A B C D α β d)^[k] u₀)
      atTop (nhds ((dspMatrix A B C D)⁻¹ *ᵥ d)) := by
  refine ((bpt_convergence_iff_posDef C hA hD hB hα hβ).mpr ?_) d u₀
  rw [show A + (2 * α + 1 / (2 * β)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C =
    (A - Cᵀ * D⁻¹ * C) + (2 * α + 1 / (2 * β)) • (Bᵀ * B) by abel]
  exact posDef_add_smul_transpose_mul_self hsub B (by positivity)
/-- Unconditional BPT stationary convergence for all `α, β > 0` when `ρ(A⁻¹ Cᵀ D⁻¹ C) < 1`. -/
theorem bpt_converges_of_spectralRadius_lt_one {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    {B : Matrix m n ℝ} {C : Matrix p n ℝ} (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    (hrho : spectralRadius ℂ ((A⁻¹ * (Cᵀ * D⁻¹ * C)).map Complex.ofReal) < 1) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (d u₀ : (n ⊕ m) ⊕ p → ℝ) :
    Tendsto (fun k : ℕ ↦ (bptStep A B C D α β d)^[k] u₀)
      atTop (nhds ((dspMatrix A B C D)⁻¹ *ᵥ d)) :=
  bpt_converges_of_sub_posDef hA hD hB ((hA.sub_posDef_iff_spectralRadius_map_ofReal_lt_one
    (posSemidef_transpose_mul_inv_mul_self hD C)).mpr hrho) hα hβ d u₀
end Theorem1
/-! ### 3. Horn–Johnson Pencil Spectral Radius Criterion -/
/-- For SPD `A` and symmetric PSD `B`, `(A - B).PosSemidef ↔ ρ(A⁻¹ B) ≤ 1`. -/
theorem horn_johnson_posSemidef_iff_spectralRadius_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosSemidef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) ≤ 1 :=
  hA.sub_posSemidef_iff_spectralRadius_map_ofReal_le_one hB
/-- For SPD `A` and symmetric PSD `B`, `(A - B).PosDef ↔ ρ(A⁻¹ B) < 1`. -/
theorem horn_johnson_posDef_iff_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosDef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1 :=
  hA.sub_posDef_iff_spectralRadius_map_ofReal_lt_one hB
/-- For SPD `A` and `D`, `(A - Cᵀ * D⁻¹ * C).PosDef ↔ ρ(A⁻¹ Cᵀ D⁻¹ C) < 1`. -/
theorem sub_posDef_iff_spectralRadius_inv_mul_lt_one {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (C : Matrix p n ℝ) : (A - Cᵀ * D⁻¹ * C).PosDef ↔
      spectralRadius ℂ ((A⁻¹ * (Cᵀ * D⁻¹ * C)).map Complex.ofReal) < 1 :=
  horn_johnson_posDef_iff_spectralRadius_lt_one hA (posSemidef_transpose_mul_inv_mul_self hD C)
end Papers.arxiv_2608_09603
