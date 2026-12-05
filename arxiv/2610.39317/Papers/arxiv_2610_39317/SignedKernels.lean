module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.Defs
public import TauCeti.Analysis.Matrix.Grothendieck
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Signed-Kernel Estimates and Trace Bounds

Signed-kernel cut-norm duality, operator norm bounds (`lem:operators`), the fourth-power trace
estimate via Grothendieck's inequality (`lem:fourthtrace`), and weighted three- and four-cycle
trace Cauchy–Schwarz bounds from Section 2.2 of Jun Yue's paper
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».grothendieckConst`, `Papers.«arxiv-2610.39317».grothendieckConst_def`,
  `Papers.«arxiv-2610.39317».one_le_grothendieckConst`,
  `Papers.«arxiv-2610.39317».grothendieckConst_pos`,
  `Papers.«arxiv-2610.39317».grothendieckConst_le_eight`:
  Exact real Grothendieck constant `K_G` (`1 ≤ K_G ≤ 8`).
* `Papers.«arxiv-2610.39317».tracePowFour`, `Papers.«arxiv-2610.39317».tracePowFour_def`,
  `Papers.«arxiv-2610.39317».tracePowFour_eq_integral_comp_sq`,
  `Papers.«arxiv-2610.39317».tracePowFour_nonneg`,
  `Papers.«arxiv-2610.39317».tracePowFour_eq_weightedHomDensity_cycleFour`: Fourth-power trace.
* `Papers.«arxiv-2610.39317».kernelCutNorm_le_kernelCutNormSigned`,
  `Papers.«arxiv-2610.39317».kernelCutNormSigned_le_four_mul_kernelCutNorm`,
  `Papers.«arxiv-2610.39317».abs_kernelTestIntegral_le_four_mul_kernelCutNorm`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_le_of_abs_le`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_nonneg`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_add_le`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_smul`: Cut-norm duality and seminorm laws.
* `Papers.«arxiv-2610.39317».kernelOp_kernelComp`,
  `Papers.«arxiv-2610.39317».integral_abs_kernelOp_le`,
  `Papers.«arxiv-2610.39317».abs_kernelOp_le_integral_abs`,
  `Papers.«arxiv-2610.39317».integral_abs_kernelOp_le_integral_abs`,
  `Papers.«arxiv-2610.39317».abs_kernelOp_le_iSup_abs`,
  `Papers.«arxiv-2610.39317».integral_kernelOp_sq_le`,
  `Papers.«arxiv-2610.39317».integral_abs_kernelOp_cube_le`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_kernelComp_le`,
  `Papers.«arxiv-2610.39317».lemma_operators`: Operator norm and composition bounds.
* `Papers.«arxiv-2610.39317».lemma_fourthtrace`: Superlinear fourth-power trace bound.
* `Papers.«arxiv-2610.39317».abs_trace_four_weighted_le`,
  `Papers.«arxiv-2610.39317».abs_trace_three_weighted_le`: Weighted 4-cycle and 3-cycle trace
  master inequalities.

## Source correspondence

Results in Section 2.2 (`lem:operators`, `lem:fourthtrace`, and the weighted trace estimates used in
`lem:patterns` and `lem:pawdiamond`) of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits Matrix
open scoped InnerProductSpace

/-- Set of valid constants `K ≥ 0` in the unit-ball real Grothendieck inequality across all finite
matrix and Euclidean dimensions. -/
def IsRealGrothendieckConst (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (m n d : ℕ) (a : Matrix (Fin m) (Fin n) ℝ) (C : ℝ),
    (∀ (s : Fin m → ℝ) (t : Fin n → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, a i j * s i * t j| ≤ C) →
    ∀ (u : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
      |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ K * C

/-- The real Grothendieck constant `K_G`, defined as the infimum of all `K ≥ 0` satisfying the
unit-ball real Grothendieck inequality. -/
noncomputable def grothendieckConst : ℝ :=
  sInf {K : ℝ | IsRealGrothendieckConst K}

theorem grothendieckConst_def :
    grothendieckConst = sInf {K : ℝ | IsRealGrothendieckConst K} := rfl

private lemma isRealGrothendieckConst_eight : IsRealGrothendieckConst 8 :=
  ⟨by norm_num, fun _ _ _ a _ h _ _ hu hv ↦ Matrix.abs_sum_sum_mul_inner_le_eight_mul a h hu hv⟩

private lemma bddBelow_isRealGrothendieckConst :
    BddBelow {K : ℝ | IsRealGrothendieckConst K} :=
  ⟨0, fun _ hK ↦ hK.1⟩

/-- The real Grothendieck constant is at most `8`. -/
theorem grothendieckConst_le_eight : grothendieckConst ≤ 8 :=
  csInf_le bddBelow_isRealGrothendieckConst isRealGrothendieckConst_eight

/-- The real Grothendieck constant is at least `1`. -/
theorem one_le_grothendieckConst : 1 ≤ grothendieckConst := by
  refine le_csInf ⟨8, isRealGrothendieckConst_eight⟩ fun K hK ↦ ?_
  let a : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let e₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
  have hsc : ∀ (s t : Fin 1 → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, a i j * s i * t j| ≤ 1 := fun s t hs ht ↦ by
    simp only [a, Fin.sum_univ_one, Matrix.of_apply, one_mul]
    exact (abs_mul (s 0) (t 0)).trans_le
      ((mul_le_mul (hs 0) (ht 0) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have he₀ : ∀ i, ‖e₀ i‖ ≤ 1 := fun _ ↦ by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; simp [e₀]
  have h1 := hK.2 1 1 1 a 1 hsc e₀ e₀ he₀ he₀
  simp only [a, e₀, Fin.sum_univ_one, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mul_one, abs_one] at h1
  exact h1

/-- The real Grothendieck constant is strictly positive. -/
theorem grothendieckConst_pos : 0 < grothendieckConst :=
  lt_of_lt_of_le one_pos one_le_grothendieckConst

private lemma abs_sum_sum_mul_inner_le_grothendieckConst {Ω : Type*} [Fintype Ω]
    (a : Matrix Ω Ω ℝ) {C : ℝ}
    (h : ∀ (s t : Ω → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, a i j * s i * t j| ≤ C)
    {u v : Ω → EuclideanSpace ℝ Ω} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ grothendieckConst * C := by
  have hC0 : 0 ≤ C := by
    simpa using (abs_nonneg _).trans (h (fun _ ↦ 0) (fun _ ↦ 0) (by simp) (by simp))
  let n := Fintype.card Ω
  let e : Fin n ≃ Ω := (Fintype.equivFin Ω).symm
  let a' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a (e i) (e j)
  let u' : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 fun k ↦ u (e i) (e k)
  let v' : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun k ↦ v (e j) (e k)
  have h' : ∀ (s t : Fin n → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, a' i j * s i * t j| ≤ C := fun s t hs ht ↦ by
    have hsum : (∑ i, ∑ j, a' i j * s i * t j) =
        ∑ x, ∑ y, a x y * s (e.symm x) * t (e.symm y) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.sum_comp]
      simp [a']
    rw [hsum]
    exact h _ _ (fun x ↦ hs (e.symm x)) (fun y ↦ ht (e.symm y))
  have hu' : ∀ i, ‖u' i‖ ≤ 1 := fun i ↦ by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have h1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr (hu (e i))
    rw [EuclideanSpace.real_norm_sq_eq, ← e.sum_comp] at h1
    exact h1
  have hv' : ∀ j, ‖v' j‖ ≤ 1 := fun j ↦ by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have h1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr (hv (e j))
    rw [EuclideanSpace.real_norm_sq_eq, ← e.sum_comp] at h1
    exact h1
  have heq : (∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ) = ∑ i, ∑ j, a' i j * ⟪u' i, v' j⟫_ℝ := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [a', Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    rw [← e.sum_comp]
  rw [heq]
  rcases eq_or_lt_of_le hC0 with rfl | hC_pos
  · have h0 := isRealGrothendieckConst_eight.2 n n n a' 0 h' u' v' hu' hv'
    simpa using h0
  · rw [← div_le_iff₀ hC_pos]
    refine le_csInf ⟨8, isRealGrothendieckConst_eight⟩ fun K hK ↦ ?_
    rw [div_le_iff₀ hC_pos]
    exact hK.2 n n n a' C h' u' v' hu' hv'

/-- Fourth-power trace `\mathrm{tr}(T_K^4) = \int K(x, y) K^3(y, x)\, d\mu(x) d\mu(y)` of a
real kernel `K`. -/
noncomputable def tracePowFour {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) : ℝ :=
  ∫ x, ∫ y, K x y * kernelComp μ (kernelComp μ K K) K y x ∂μ ∂μ

theorem tracePowFour_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → Ω → ℝ) :
    tracePowFour μ K = ∫ x, ∫ y, K x y * kernelComp μ (kernelComp μ K K) K y x ∂μ ∂μ :=
  rfl

section GeneralHelpers

private lemma bddAbove_range_of_le {ι : Sort*} {f : ι → ℝ} {C : ℝ} (h : ∀ i, f i ≤ C) :
    BddAbove (Set.range f) :=
  ⟨C, Set.forall_mem_range.2 h⟩

private lemma le_iSup_prop {α : Sort*} (p : α → Prop) (f : α → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ a, f a ≤ C) (a : α) (ha : p a) :
    f a ≤ ⨆ (x : α) (_ : p x), f x :=
  le_ciSup_of_le (bddAbove_range_of_le fun x ↦ Real.iSup_le (fun _ ↦ hb x) hC) a
    (le_ciSup (bddAbove_range_of_le fun _ ↦ hb a) ha)

private lemma le_iSup_const_prop {p : Prop} {x C : ℝ} (hx : x ≤ C) (hp : p) :
    x ≤ ⨆ (_ : p), x :=
  le_ciSup (bddAbove_range_of_le fun _ ↦ hx) hp

private lemma abs_indicator_one_le_one {α : Type*} (S : Set α) (x : α) :
    |S.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 :=
  (abs_mul a b).trans_le ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma sum_four_swap {α : Type*} [Fintype α] (f : α → α → α → α → ℝ) :
    ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d =
      ∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, f a b c d := by
  calc
    ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d
        = ∑ p : α × α, ∑ q : α × α, f p.1 p.2 q.1 q.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ q : α × α, ∑ p : α × α, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, f a b c d := by simp only [Fintype.sum_prod_type]

/-- The cut norm of any real kernel is nonnegative. -/
theorem kernelCutNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → Ω → ℝ) :
    0 ≤ kernelCutNorm μ K := by
  rw [kernelCutNorm_def]
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- To bound `kernelCutNorm μ K` above by `C`, it suffices to bound every rectangle integral. -/
theorem kernelCutNorm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : Ω → Ω → ℝ} {C : ℝ}
    (h : ∀ A B : Set Ω, |kernelRectIntegral μ K A B| ≤ C) :
    kernelCutNorm μ K ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h ∅ ∅)
  rw [kernelCutNorm_def]
  exact Real.iSup_le (fun A ↦ Real.iSup_le (fun _ ↦ Real.iSup_le (fun B ↦
    Real.iSup_le (fun _ ↦ h A B) hC) hC) hC) hC

/-- To bound `kernelCutNormSigned μ K` above by `C`, it suffices to bound every test integral
against `[-1, 1]`-valued functions. -/
theorem kernelCutNormSigned_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : Ω → Ω → ℝ}
    {C : ℝ} (h : ∀ u v : Ω → ℝ, (∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ y, v y ∈ Set.Icc (-1 : ℝ) 1) → |kernelTestIntegral μ K u v| ≤ C) :
    kernelCutNormSigned μ K ≤ C := by
  have hzero : ∀ x : Ω, (0 : Ω → ℝ) x ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ by norm_num
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0 0 hzero hzero)
  rw [kernelCutNormSigned_def]
  exact Real.iSup_le (fun u ↦ Real.iSup_le (fun _ ↦ Real.iSup_le (fun hu ↦
    Real.iSup_le (fun v ↦ Real.iSup_le (fun _ ↦ Real.iSup_le (fun hv ↦
      h u v hu hv) hC) hC) hC) hC) hC) hC

private noncomputable def weightedKernelMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) : Matrix Ω Ω ℝ :=
  Matrix.of fun x y ↦ Real.sqrt (μ.real {x}) * U x y * Real.sqrt (μ.real {y})

private lemma isHermitian_weightedKernelMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) :
    (weightedKernelMatrix μ U).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, weightedKernelMatrix, Matrix.of_apply, star_trivial]
  rw [hUsymm y x]; ring

end GeneralHelpers

section FiniteSumHelpers

private lemma exists_indicator_sum_ge_abs {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (u p : Ω → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Set Ω,
      |∑ x : Ω, μ.real {x} * u x * p x| ≤
        |∑ x : Ω, μ.real {x} * A.indicator (1 : Ω → ℝ) x * p x| := by
  classical
  let S : Set Ω := {x | 0 ≤ p x}
  let IA := ∑ x : Ω, μ.real {x} * S.indicator (1 : Ω → ℝ) x * p x
  let IB := ∑ x : Ω, μ.real {x} * Sᶜ.indicator (1 : Ω → ℝ) x * p x
  let IC := ∑ x : Ω, μ.real {x} * u x * p x
  have hIB_le : IB ≤ IC := Finset.sum_le_sum fun x _ ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_notMem (by simpa [S] using hx), mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg measureReal_nonneg (hu x).1) hx
    · rw [Set.indicator_of_mem (by simpa [S] using hx), Pi.one_apply, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonpos_right (hu x).2 (le_of_not_ge hx))
        measureReal_nonneg
  have hIC_le : IC ≤ IA := Finset.sum_le_sum fun x _ ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hu x).2 hx)
        measureReal_nonneg
    · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg measureReal_nonneg (hu x).1)
        (le_of_not_ge hx)
  have hIA0 : 0 ≤ IA := Finset.sum_nonneg fun x _ ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact mul_nonneg measureReal_nonneg hx
    · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
  have hIB0 : IB ≤ 0 := Finset.sum_nonpos fun x _ ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_notMem (by simpa [S] using hx), mul_zero, zero_mul]
    · rw [Set.indicator_of_mem (by simpa [S] using hx), Pi.one_apply, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (le_of_not_ge hx)
  rcases le_total (-IB) IA with h | h
  · exact ⟨S, by
      change |IC| ≤ |IA|; rw [abs_of_nonneg hIA0]; exact abs_le.2 ⟨by linarith, hIC_le⟩⟩
  · exact ⟨Sᶜ, by
      change |IC| ≤ |IB|; rw [abs_of_nonpos hIB0]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma sum_measureReal_singleton : ∑ x : Ω, μ.real {x} = 1 := by
  have h : ∫ _ : Ω, (1 : ℝ) ∂μ = ∑ x : Ω, μ.real {x} • (1 : ℝ) :=
    integral_fintype Integrable.of_finite
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm

private lemma integral_eq_sum (f : Ω → ℝ) : ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma integral_prod_eq_sum (F : Ω × Ω → ℝ) :
    ∫ p, F p ∂(μ.prod μ) = ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * F (x, y) := by
  rw [integral_prod _ Integrable.of_finite]; simp only [integral_eq_sum, Finset.mul_sum, mul_assoc]

private lemma kernelRectIntegral_eq_sum (K : Ω → Ω → ℝ) (A B : Set Ω) :
    kernelRectIntegral μ K A B =
      ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} *
        (A.indicator (1 : Ω → ℝ) x * B.indicator (1 : Ω → ℝ) y * K x y) := by
  rw [kernelRectIntegral_def,
    ← integral_indicator (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete),
    integral_prod_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, Set.mem_prod]

private lemma kernelTestIntegral_eq_sum (K : Ω → Ω → ℝ) (u v : Ω → ℝ) :
    kernelTestIntegral μ K u v =
      ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * u x * v y * K x y := by
  rw [kernelTestIntegral_def, integral_prod_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma kernelOp_eq_sum (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    kernelOp μ K f x = ∑ y : Ω, μ.real {y} * K x y * f y := by
  rw [kernelOp_def, integral_eq_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma kernelComp_eq_sum (K L : Ω → Ω → ℝ) (x y : Ω) :
    kernelComp μ K L x y = ∑ z : Ω, μ.real {z} * K x z * L z y := by
  rw [kernelComp_def, integral_eq_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma abs_kernelTestIntegral_le_sum_abs (K : Ω → Ω → ℝ) {u v : Ω → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    |kernelTestIntegral μ K u v| ≤ ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * |K x y| := by
  rw [kernelTestIntegral_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  have hnn : 0 ≤ μ.real {x} * μ.real {y} := mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnn]
  have h1 : μ.real {x} * μ.real {y} * |u x| * |v y| ≤ μ.real {x} * μ.real {y} :=
    (mul_le_of_le_one_right (mul_nonneg hnn (abs_nonneg _)) (hv y)).trans
      (mul_le_of_le_one_right hnn (hu x))
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

private lemma abs_kernelRectIntegral_le_sum_abs (K : Ω → Ω → ℝ) (A B : Set Ω) :
    |kernelRectIntegral μ K A B| ≤ ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * |K x y| := by
  have h := abs_kernelTestIntegral_le_sum_abs μ K (u := A.indicator 1) (v := B.indicator 1)
    (abs_indicator_one_le_one A) (abs_indicator_one_le_one B)
  rwa [show kernelTestIntegral μ K (A.indicator 1) (B.indicator 1) =
      kernelRectIntegral μ K A B by
    rw [kernelTestIntegral_eq_sum, kernelRectIntegral_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring] at h

private lemma tracePowFour_eq_sum (K : Ω → Ω → ℝ) :
    tracePowFour μ K =
      ∑ x₁ : Ω, ∑ x₂ : Ω, ∑ x₃ : Ω, ∑ x₄ : Ω,
        μ.real {x₁} * μ.real {x₂} * μ.real {x₃} * μ.real {x₄} *
          K x₁ x₂ * K x₂ x₃ * K x₃ x₄ * K x₄ x₁ := by
  rw [tracePowFour_def]
  simp only [integral_eq_sum, kernelComp_eq_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₄ _ ↦ by ring

private lemma weightedHomDensity_eq_sum {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (K : Ω → Ω → ℝ) (f : U → Ω → ℝ) :
    weightedHomDensity μ F K f =
      ∑ x : U → Ω, (∏ u : U, μ.real {x u}) *
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor K x e) * (∏ u : U, f u (x u)) := by
  rw [weightedHomDensity_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : (Measure.pi fun _ : U ↦ μ).real {x} = ∏ u : U, μ.real {x u} := by
    rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  rw [smul_eq_mul, hpi, mul_assoc]

private lemma mulVec_weightedKernelMatrix {U : Ω → Ω → ℝ} (f : Ω → ℝ) (x : Ω) :
    (weightedKernelMatrix μ U *ᵥ fun y ↦ Real.sqrt (μ.real {y}) * f y) x =
      Real.sqrt (μ.real {x}) * kernelOp μ U f x := by
  simp only [Matrix.mulVec, dotProduct, weightedKernelMatrix, Matrix.of_apply, kernelOp_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsq : Real.sqrt (μ.real {y}) * Real.sqrt (μ.real {y}) = μ.real {y} :=
    Real.mul_self_sqrt measureReal_nonneg
  calc
    Real.sqrt (μ.real {x}) * U x y * Real.sqrt (μ.real {y}) * (Real.sqrt (μ.real {y}) * f y)
        = Real.sqrt (μ.real {x}) * U x y *
            (Real.sqrt (μ.real {y}) * Real.sqrt (μ.real {y})) * f y := by ring
    _ = Real.sqrt (μ.real {x}) * (μ.real {y} * U x y * f y) := by rw [hsq]; ring

private lemma eigenvalues_sq_le_four_mul_kernelCutNorm_aux [DecidableEq Ω]
    (h1 : ∀ K f, (∫ x, |kernelOp μ K f x| ∂μ) ≤ 4 * kernelCutNorm μ K * ⨆ x, |f x|)
    (h2 : ∀ {U : Ω → Ω → ℝ}, (∀ x y, |U x y| ≤ 1) → ∀ f x, |kernelOp μ U f x| ≤ ∫ y, |f y| ∂μ)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) (i : Ω) :
    ((isHermitian_weightedKernelMatrix μ hUsymm).eigenvalues i) ^ 2 ≤ 4 * kernelCutNorm μ U := by
  let hA := isHermitian_weightedKernelMatrix μ hUsymm
  let A := weightedKernelMatrix μ U
  let w : Ω → ℝ := ⇑(hA.eigenvectorBasis i)
  let lam : ℝ := hA.eigenvalues i
  change lam ^ 2 ≤ 4 * kernelCutNorm μ U
  rcases eq_or_ne lam 0 with hlam0 | hlam_ne
  · rw [hlam0, sq, zero_mul]; exact mul_nonneg (by norm_num) (kernelCutNorm_nonneg μ U)
  have hmul : A *ᵥ w = lam • w := hA.mulVec_eigenvectorBasis i
  let h : Ω → ℝ := fun x ↦ if μ.real {x} = 0 then 0 else w x / Real.sqrt (μ.real {x})
  have hw_eq : ∀ x : Ω, w x = Real.sqrt (μ.real {x}) * h x := fun x ↦ by
    by_cases hx : μ.real {x} = 0
    · have hAx : (A *ᵥ w) x = 0 := by
        simp only [Matrix.mulVec, dotProduct, A, weightedKernelMatrix, Matrix.of_apply, hx,
          Real.sqrt_zero, zero_mul, Finset.sum_const_zero]
      have hlamw : lam * w x = 0 := by
        simpa [Pi.smul_apply, smul_eq_mul, hAx] using (congrFun hmul x).symm
      simp [hx, (mul_eq_zero.1 hlamw).resolve_left hlam_ne]
    · have hpos : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
      dsimp only [h]; simp [hx, mul_div_cancel₀ _ (Real.sqrt_pos.2 hpos).ne']
  have hAw : A *ᵥ w = fun y ↦ Real.sqrt (μ.real {y}) * kernelOp μ U h y := by
    ext x; rw [show w = fun y ↦ Real.sqrt (μ.real {y}) * h y from funext hw_eq]
    exact mulVec_weightedKernelMatrix μ h x
  have hAAw : ∀ x, (A *ᵥ (A *ᵥ w)) x =
      Real.sqrt (μ.real {x}) * kernelOp μ U (kernelOp μ U h) x := fun x ↦ by
    rw [hAw]; exact mulVec_weightedKernelMatrix μ (kernelOp μ U h) x
  have hAAw_eig : A *ᵥ (A *ᵥ w) = (lam ^ 2) • w := by
    rw [hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
  have hpt : ∀ x, lam ^ 2 * (μ.real {x} * h x) =
      μ.real {x} * kernelOp μ U (kernelOp μ U h) x := fun x ↦ by
    have hx1 : (A *ᵥ (A *ᵥ w)) x = lam ^ 2 * w x := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAAw_eig x
    rw [hAAw x, hw_eq x] at hx1
    have hx2 := congrArg (fun t ↦ Real.sqrt (μ.real {x}) * t) hx1
    have hsq : Real.sqrt (μ.real {x}) * Real.sqrt (μ.real {x}) = μ.real {x} :=
      Real.mul_self_sqrt measureReal_nonneg
    calc
      lam ^ 2 * (μ.real {x} * h x)
          = lam ^ 2 * (Real.sqrt (μ.real {x}) * Real.sqrt (μ.real {x}) * h x) := by rw [hsq]
      _ = Real.sqrt (μ.real {x}) * (lam ^ 2 * (Real.sqrt (μ.real {x}) * h x)) := by ring
      _ = Real.sqrt (μ.real {x}) *
            (Real.sqrt (μ.real {x}) * kernelOp μ U (kernelOp μ U h) x) := hx2.symm
      _ = Real.sqrt (μ.real {x}) * Real.sqrt (μ.real {x}) *
            kernelOp μ U (kernelOp μ U h) x := by ring
      _ = μ.real {x} * kernelOp μ U (kernelOp μ U h) x := by rw [hsq]
  have hsum_eq : lam ^ 2 * ∫ x, |h x| ∂μ = ∫ x, |kernelOp μ U (kernelOp μ U h) x| ∂μ := by
    simp only [integral_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have habs := congrArg abs (hpt x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam),
      abs_of_nonneg measureReal_nonneg] at habs
    simpa only [mul_assoc] using habs
  have hne0 : ∃ x₀ : Ω, w x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hA.eigenvectorBasis.orthonormal.ne_zero i (by ext x; exact hall x)
  obtain ⟨x₀, hx₀⟩ := hne0
  have hpos_h : 0 < ∫ x, |h x| ∂μ := by
    rw [integral_eq_sum]
    refine Finset.sum_pos' (fun x _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
      ⟨x₀, Finset.mem_univ _, ?_⟩
    have hsqx0 : Real.sqrt (μ.real {x₀}) ≠ 0 ∧ h x₀ ≠ 0 := by
      have hwx0 := hw_eq x₀; rw [hwx0] at hx₀; exact mul_ne_zero_iff.1 hx₀
    exact mul_pos (lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hsqx0.1 (by simp [← h0]))
      (abs_pos.2 hsqx0.2)
  have hsup_le : (⨆ x, |kernelOp μ U h x|) ≤ ∫ y, |h y| ∂μ :=
    Real.iSup_le (fun x ↦ h2 hUbdd h x) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hchain : lam ^ 2 * ∫ x, |h x| ∂μ ≤ 4 * kernelCutNorm μ U * ∫ y, |h y| ∂μ := by
    rw [hsum_eq]
    exact (h1 U (kernelOp μ U h)).trans
      (mul_le_mul_of_nonneg_left hsup_le (mul_nonneg (by norm_num) (kernelCutNorm_nonneg μ U)))
  exact le_of_mul_le_mul_right hchain hpos_h

private lemma sum_sq_weighted_two_step_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (htr : tracePowFour μ U = ∫ x, ∫ z, (kernelComp μ U U x z) ^ 2 ∂μ ∂μ)
    {g : Ω → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∑ x₁ : Ω, ∑ x₃ : Ω, μ.real {x₁} * μ.real {x₃} *
        (∑ x₂ : Ω, μ.real {x₂} * g x₂ * U x₁ x₂ * U x₂ x₃) ^ 2 ≤
      tracePowFour μ U := by
  have heq : ∑ x₁ : Ω, ∑ x₃ : Ω, μ.real {x₁} * μ.real {x₃} *
        (∑ x₂ : Ω, μ.real {x₂} * g x₂ * U x₁ x₂ * U x₂ x₃) ^ 2 =
      ∑ x₂ : Ω, ∑ x₂' : Ω, g x₂ * g x₂' *
        (μ.real {x₂} * μ.real {x₂'} * (kernelComp μ U U x₂ x₂') ^ 2) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [sum_four_swap]
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₂' _ ↦ ?_
    simp only [kernelComp_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [hUsymm x₁ x₂, hUsymm x₂' x₃]; ring
  rw [heq, htr]
  simp only [integral_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun x₂' _ ↦ ?_
  have hnn : 0 ≤ μ.real {x₂} * μ.real {x₂'} * (kernelComp μ U U x₂ x₂') ^ 2 := by positivity
  have hg_le : g x₂ * g x₂' ≤ 1 := (le_abs_self _).trans (abs_mul_le_one (hg x₂) (hg x₂'))
  exact ((mul_le_mul_of_nonneg_right hg_le hnn).trans_eq (one_mul _)).trans_eq (by ring)

end FiniteSumHelpers

section FiniteProbability

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Testing `kernelTestIntegral` against two set indicators recovers `kernelRectIntegral`. -/
@[simp]
theorem kernelTestIntegral_indicator_one (K : Ω → Ω → ℝ) (A B : Set Ω) :
    kernelTestIntegral μ K (A.indicator (1 : Ω → ℝ)) (B.indicator (1 : Ω → ℝ)) =
      kernelRectIntegral μ K A B := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelTestIntegral_eq_sum, kernelRectIntegral_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Every rectangle integral is bounded in absolute value by `kernelCutNorm`. -/
theorem abs_kernelRectIntegral_le_kernelCutNorm (K : Ω → Ω → ℝ) (A B : Set Ω) :
    |kernelRectIntegral μ K A B| ≤ kernelCutNorm μ K := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelCutNorm_def]
  set M := ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * |K x y|
  have hM0 : 0 ≤ M := by positivity
  have hC : ∀ S T : Set Ω, |kernelRectIntegral μ K S T| ≤ M := abs_kernelRectIntegral_le_sum_abs μ K
  refine (le_iSup_prop MeasurableSet (fun T ↦ |kernelRectIntegral μ K A T|)
    hM0 (fun T ↦ hC A T) B (MeasurableSet.of_discrete : MeasurableSet B)).trans ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun S ↦ Real.iSup_le (fun _ ↦
    Real.iSup_le (fun T ↦ Real.iSup_le (fun _ ↦ hC S T) hM0) hM0) hM0) A ?_
  exact le_iSup_const_prop (Real.iSup_le (fun T ↦ Real.iSup_le (fun _ ↦ hC A T) hM0) hM0)
    (MeasurableSet.of_discrete : MeasurableSet A)

/-- A pointwise bound `|K x y| ≤ C` on a finite probability space bounds `kernelCutNorm μ K` by
`C`. -/
theorem kernelCutNorm_le_of_abs_le {K : Ω → Ω → ℝ} {C : ℝ} (hK : ∀ x y, |K x y| ≤ C) :
    kernelCutNorm μ K ≤ C := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have hu : μ Set.univ = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.mpr h] at hu
  obtain ⟨x₀⟩ := hne
  have hC : 0 ≤ C := (abs_nonneg (K x₀ x₀)).trans (hK x₀ x₀)
  refine kernelCutNorm_le μ fun A B ↦ (abs_kernelRectIntegral_le_sum_abs μ K A B).trans ?_
  have h1 : (∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y}) = 1 := by
    simp only [← Finset.mul_sum, sum_measureReal_singleton, mul_one]
  calc
    ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * |K x y|
        ≤ ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * C :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hK x y) (mul_nonneg measureReal_nonneg measureReal_nonneg)
    _ = (∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y}) * C := by simp only [← Finset.sum_mul]
    _ = C := by rw [h1, one_mul]

/-- Triangle inequality for `kernelCutNorm`. -/
theorem kernelCutNorm_add_le (K L : Ω → Ω → ℝ) :
    kernelCutNorm μ (fun x y ↦ K x y + L x y) ≤ kernelCutNorm μ K + kernelCutNorm μ L := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  refine kernelCutNorm_le μ fun A B ↦ ?_
  have hadd : kernelRectIntegral μ (fun x y ↦ K x y + L x y) A B =
      kernelRectIntegral μ K A B + kernelRectIntegral μ L A B := by
    simp only [kernelRectIntegral_eq_sum, mul_add, Finset.sum_add_distrib]
  rw [hadd]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_kernelRectIntegral_le_kernelCutNorm μ K A B)
    (abs_kernelRectIntegral_le_kernelCutNorm μ L A B))

/-- Positive homogeneity of `kernelCutNorm` under scalar multiplication. -/
theorem kernelCutNorm_smul (c : ℝ) (K : Ω → Ω → ℝ) :
    kernelCutNorm μ (fun x y ↦ c * K x y) = |c| * kernelCutNorm μ K := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have hsmul : ∀ A B : Set Ω,
      kernelRectIntegral μ (fun x y ↦ c * K x y) A B = c * kernelRectIntegral μ K A B := by
    intro A B; simp only [kernelRectIntegral_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [kernelCutNorm_def, kernelCutNorm_def]
  simp only [hsmul, abs_mul, Real.mul_iSup_of_nonneg (abs_nonneg c)]

/-- Every signed test integral with `[-1, 1]`-valued weights is bounded by `kernelCutNormSigned`. -/
theorem abs_kernelTestIntegral_le_kernelCutNormSigned (K : Ω → Ω → ℝ) {u v : Ω → ℝ}
    (hu : ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) (hv : ∀ y, v y ∈ Set.Icc (-1 : ℝ) 1) :
    |kernelTestIntegral μ K u v| ≤ kernelCutNormSigned μ K := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelCutNormSigned_def]
  set M := ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * |K x y|
  have hM0 : 0 ≤ M := by positivity
  have hB : ∀ s t : Ω → ℝ, (∀ x, s x ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ y, t y ∈ Set.Icc (-1 : ℝ) 1) → |kernelTestIntegral μ K s t| ≤ M :=
    fun s t hs ht ↦ abs_kernelTestIntegral_le_sum_abs μ K (fun x ↦ abs_le.2 (hs x))
      (fun y ↦ abs_le.2 (ht y))
  have hinner : ∀ u' : Ω → ℝ, (∀ x, u' x ∈ Set.Icc (-1 : ℝ) 1) →
      |kernelTestIntegral μ K u' v| ≤
        ⨆ v', ⨆ (_ : Measurable v'), ⨆ (_ : ∀ y, v' y ∈ Set.Icc (-1 : ℝ) 1),
          |kernelTestIntegral μ K u' v'| := fun u' hu' ↦ by
    have hb : ∀ v', (⨆ (_ : Measurable v'), ⨆ (_ : ∀ y, v' y ∈ Set.Icc (-1 : ℝ) 1),
        |kernelTestIntegral μ K u' v'|) ≤ M := fun v' ↦
      Real.iSup_le (fun _ ↦ Real.iSup_le (fun hv' ↦ hB u' v' hu' hv') hM0) hM0
    refine le_ciSup_of_le (bddAbove_range_of_le hb) v ?_
    refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦
      Real.iSup_le (fun hv' ↦ hB u' v hu' hv') hM0) (Measurable.of_discrete : Measurable v) ?_
    exact le_ciSup (bddAbove_range_of_le fun hv' ↦ hB u' v hu' hv') hv
  refine (hinner u hu).trans ?_
  have hb0 : ∀ u', (⨆ (_ : Measurable u'), ⨆ (_ : ∀ x, u' x ∈ Set.Icc (-1 : ℝ) 1),
      ⨆ v', ⨆ (_ : Measurable v'), ⨆ (_ : ∀ y, v' y ∈ Set.Icc (-1 : ℝ) 1),
        |kernelTestIntegral μ K u' v'|) ≤ M := fun u' ↦
    Real.iSup_le (fun _ ↦ Real.iSup_le (fun hu' ↦
      Real.iSup_le (fun v' ↦ Real.iSup_le (fun _ ↦
        Real.iSup_le (fun hv' ↦ hB u' v' hu' hv') hM0) hM0) hM0) hM0) hM0
  refine (le_iSup_const_prop (Real.iSup_le (fun v' ↦ Real.iSup_le (fun _ ↦
    Real.iSup_le (fun hv' ↦ hB u v' hu hv') hM0) hM0) hM0) hu).trans ?_
  refine (le_iSup_const_prop (Real.iSup_le (fun hu' ↦ Real.iSup_le (fun v' ↦ Real.iSup_le (fun _ ↦
    Real.iSup_le (fun hv' ↦ hB u v' hu' hv') hM0) hM0) hM0) hM0)
    (Measurable.of_discrete : Measurable u)).trans ?_
  exact le_ciSup (bddAbove_range_of_le hb0) u

/-- The cut norm is at most the signed cut norm. -/
theorem kernelCutNorm_le_kernelCutNormSigned (K : Ω → Ω → ℝ) :
    kernelCutNorm μ K ≤ kernelCutNormSigned μ K := by
  refine kernelCutNorm_le μ fun A B ↦ ?_
  rw [← kernelTestIntegral_indicator_one]
  exact abs_kernelTestIntegral_le_kernelCutNormSigned μ K
    (fun x ↦ abs_le.1 (abs_indicator_one_le_one A x))
    (fun y ↦ abs_le.1 (abs_indicator_one_le_one B y))

private lemma abs_kernelTestIntegral_le_kernelCutNorm_of_mem_Icc_zero_one (K : Ω → Ω → ℝ)
    {u v : Ω → ℝ} (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ y, v y ∈ Set.Icc (0 : ℝ) 1) :
    |kernelTestIntegral μ K u v| ≤ kernelCutNorm μ K := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have h1 : ∀ w p : Ω → ℝ, kernelTestIntegral μ K w p =
      ∑ x : Ω, μ.real {x} * w x * ∑ y : Ω, μ.real {y} * p y * K x y := fun w p ↦ by
    rw [kernelTestIntegral_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  obtain ⟨A, hA⟩ := exists_indicator_sum_ge_abs μ u (fun x ↦ ∑ y : Ω, μ.real {y} * v y * K x y) hu
  have h2 : ∀ p : Ω → ℝ, kernelTestIntegral μ K (A.indicator (1 : Ω → ℝ)) p =
      ∑ y : Ω, μ.real {y} * p y * ∑ x : Ω, μ.real {x} * A.indicator 1 x * K x y := fun p ↦ by
    rw [kernelTestIntegral_eq_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  obtain ⟨B, hB⟩ := exists_indicator_sum_ge_abs μ v
    (fun y ↦ ∑ x : Ω, μ.real {x} * A.indicator (1 : Ω → ℝ) x * K x y) hv
  calc
    |kernelTestIntegral μ K u v|
        ≤ |kernelTestIntegral μ K (A.indicator 1) v| := by simpa only [h1] using hA
    _ ≤ |kernelTestIntegral μ K (A.indicator 1) (B.indicator 1)| := by simpa only [h2] using hB
    _ = |kernelRectIntegral μ K A B| := by rw [kernelTestIntegral_indicator_one]
    _ ≤ kernelCutNorm μ K := abs_kernelRectIntegral_le_kernelCutNorm μ K A B

/-- Any test integral with `[-1, 1]`-valued weights is bounded by `4 * kernelCutNorm μ K`. -/
theorem abs_kernelTestIntegral_le_four_mul_kernelCutNorm (K : Ω → Ω → ℝ) {f g : Ω → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |kernelTestIntegral μ K f g| ≤ 4 * kernelCutNorm μ K := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let fp : Ω → ℝ := fun x ↦ max (f x) 0
  let fn : Ω → ℝ := fun x ↦ max (-f x) 0
  let gp : Ω → ℝ := fun y ↦ max (g y) 0
  let gn : Ω → ℝ := fun y ↦ max (-g y) 0
  have hfp : ∀ x, fp x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_right _ _, max_le (abs_le.1 (hf x)).2 zero_le_one⟩
  have hfn : ∀ x, fn x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_right _ _, max_le (by linarith [(abs_le.1 (hf x)).1]) zero_le_one⟩
  have hgp : ∀ y, gp y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_max_right _ _, max_le (abs_le.1 (hg y)).2 zero_le_one⟩
  have hgn : ∀ y, gn y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_max_right _ _, max_le (by linarith [(abs_le.1 (hg y)).1]) zero_le_one⟩
  have hsplit : kernelTestIntegral μ K f g =
      kernelTestIntegral μ K fp gp - kernelTestIntegral μ K fp gn -
        kernelTestIntegral μ K fn gp + kernelTestIntegral μ K fn gn := by
    simp only [kernelTestIntegral_eq_sum]
    have hpt : ∀ x y : Ω, μ.real {x} * μ.real {y} * f x * g y * K x y =
        (μ.real {x} * μ.real {y} * fp x * gp y * K x y -
          μ.real {x} * μ.real {y} * fp x * gn y * K x y -
          μ.real {x} * μ.real {y} * fn x * gp y * K x y) +
          μ.real {x} * μ.real {y} * fn x * gn y * K x y := fun x y ↦ by
      have hf_eq : f x = fp x - fn x := by
        dsimp only [fp, fn]; rcases le_total 0 (f x) with hx | hx <;> simp [hx]
      have hg_eq : g y = gp y - gn y := by
        dsimp only [gp, gn]; rcases le_total 0 (g y) with hy | hy <;> simp [hy]
      rw [hf_eq, hg_eq]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have b1 := abs_kernelTestIntegral_le_kernelCutNorm_of_mem_Icc_zero_one μ K hfp hgp
  have b2 := abs_kernelTestIntegral_le_kernelCutNorm_of_mem_Icc_zero_one μ K hfp hgn
  have b3 := abs_kernelTestIntegral_le_kernelCutNorm_of_mem_Icc_zero_one μ K hfn hgp
  have b4 := abs_kernelTestIntegral_le_kernelCutNorm_of_mem_Icc_zero_one μ K hfn hgn
  have htri : |kernelTestIntegral μ K fp gp - kernelTestIntegral μ K fp gn -
        kernelTestIntegral μ K fn gp + kernelTestIntegral μ K fn gn| ≤
      |kernelTestIntegral μ K fp gp| + |kernelTestIntegral μ K fp gn| +
        |kernelTestIntegral μ K fn gp| + |kernelTestIntegral μ K fn gn| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  linarith

/-- The signed cut norm is at most `4` times the cut norm. -/
theorem kernelCutNormSigned_le_four_mul_kernelCutNorm (K : Ω → Ω → ℝ) :
    kernelCutNormSigned μ K ≤ 4 * kernelCutNorm μ K :=
  kernelCutNormSigned_le μ fun _ _ hu hv ↦
    abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ K
      (fun x ↦ abs_le.2 (hu x)) (fun y ↦ abs_le.2 (hv y))

section TracePowFour

/-- For a symmetric kernel `K`, `tracePowFour μ K = ∫ x, ∫ z, (kernelComp μ K K x z)^2 ∂μ ∂μ`. -/
theorem tracePowFour_eq_integral_comp_sq {K : Ω → Ω → ℝ} (hK : ∀ x y, K x y = K y x) :
    tracePowFour μ K = ∫ x, ∫ z, (kernelComp μ K K x z) ^ 2 ∂μ ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [tracePowFour_eq_sum]
  simp only [integral_eq_sum, kernelComp_eq_sum, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun x₄ _ ↦ ?_
  rw [hK x₁ x₄, hK x₄ x₃]; ring

/-- The fourth-power trace of a symmetric kernel is nonnegative. -/
theorem tracePowFour_nonneg {K : Ω → Ω → ℝ} (hK : ∀ x y, K x y = K y x) :
    0 ≤ tracePowFour μ K := by
  rw [tracePowFour_eq_integral_comp_sq μ hK]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private def finFourEquiv {α : Type*} : (Fin 4 → α) ≃ α × α × α × α where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

/-- For a symmetric kernel `K`, `tracePowFour μ K` equals the weighted `C_4` homomorphism
density with unit vertex weights. -/
theorem tracePowFour_eq_weightedHomDensity_cycleFour {K : Ω → Ω → ℝ}
    (hK : ∀ x y, K x y = K y x) :
    tracePowFour μ K = weightedHomDensity μ (SimpleGraph.cycleGraph 4) K (fun _ _ ↦ 1) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [tracePowFour_eq_sum, weightedHomDensity_eq_sum]
  have hedge : (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(0, 3), s(1, 2), s(2, 3)} := by
    decide
  rw [Fintype.sum_equiv finFourEquiv _ (fun p : Ω × Ω × Ω × Ω ↦
    μ.real {p.1} * μ.real {p.2.1} * μ.real {p.2.2.1} * μ.real {p.2.2.2} *
      K p.1 p.2.1 * K p.2.1 p.2.2.1 * K p.2.2.1 p.2.2.2 * K p.2.2.2 p.1)]
  · simp only [Fintype.sum_prod_type]
  · intro x
    rw [Fin.prod_univ_four, hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [kernelEdgeFactor_mk_of_symm hK, Finset.prod_const_one, mul_one, finFourEquiv,
      Equiv.coe_fn_mk]
    rw [hK (x 0) (x 3)]; ring

end TracePowFour

section OperatorBounds

/-- Operator composition matches kernel composition: `T_{KL} f = T_K (T_L f)`. -/
theorem kernelOp_kernelComp (K L : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    kernelOp μ (kernelComp μ K L) f x = kernelOp μ K (kernelOp μ L f) x := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  simp only [kernelOp_eq_sum, kernelComp_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- `L^∞ → L^1` bound: `‖T_K f‖_1 ≤ 4 ‖K‖_□ ‖f‖_∞`. -/
theorem integral_abs_kernelOp_le (K : Ω → Ω → ℝ) (f : Ω → ℝ) :
    (∫ x, |kernelOp μ K f x| ∂μ) ≤ 4 * kernelCutNorm μ K * ⨆ x, |f x| := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  set M : ℝ := ⨆ x, |f x|
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun x ↦ abs_nonneg (f x)
  rcases eq_or_lt_of_le hM0 with hM_eq | hM_pos
  · have hf0 : ∀ x, f x = 0 := fun x ↦ abs_nonpos_iff.1
      (hM_eq ▸ le_ciSup (Finite.bddAbove_range fun y ↦ |f y|) x)
    have h0 : ∀ x, kernelOp μ K f x = 0 := fun x ↦ by simp [kernelOp_eq_sum, hf0]
    simp [h0, ← hM_eq]
  · let g : Ω → ℝ := fun x ↦ if 0 ≤ kernelOp μ K f x then 1 else -1
    let f' : Ω → ℝ := fun y ↦ f y / M
    have hg : ∀ x, |g x| ≤ 1 := fun x ↦ by dsimp only [g]; split_ifs <;> norm_num
    have hf' : ∀ y, |f' y| ≤ 1 := fun y ↦ by
      dsimp only [f']; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
      exact le_ciSup (Finite.bddAbove_range fun z ↦ |f z|) y
    have heq : (∫ x, |kernelOp μ K f x| ∂μ) = M * kernelTestIntegral μ K g f' := by
      rw [integral_eq_sum, kernelTestIntegral_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have habs : |kernelOp μ K f x| = g x * kernelOp μ K f x := by
        dsimp only [g]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      rw [habs]; simp only [kernelOp_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [f']; have hMne : M ≠ 0 := hM_pos.ne'; field_simp
    rw [heq]
    have hbound := abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ K hg hf'
    exact ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound) hM_pos.le)).trans_eq
      (by ring)

/-- `L^1 → L^∞` bound: `‖T_U f‖_∞ ≤ ‖f‖_1` whenever `|U| ≤ 1`. -/
theorem abs_kernelOp_le_integral_abs {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    (f : Ω → ℝ) (x : Ω) :
    |kernelOp μ U f x| ≤ ∫ y, |f y| ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelOp_eq_sum, integral_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hUbdd x y) measureReal_nonneg) (abs_nonneg _)).trans_eq
    (by rw [mul_one])

/-- `L^1 → L^1` bound: `‖T_U f‖_1 ≤ ‖f‖_1` whenever `|U| ≤ 1`. -/
theorem integral_abs_kernelOp_le_integral_abs {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    (f : Ω → ℝ) :
    (∫ x, |kernelOp μ U f x| ∂μ) ≤ ∫ y, |f y| ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_eq_sum]
  calc
    ∑ x : Ω, μ.real {x} * |kernelOp μ U f x|
        ≤ ∑ x : Ω, μ.real {x} * (∫ y, |f y| ∂μ) :=
      Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (abs_kernelOp_le_integral_abs μ hUbdd f x) measureReal_nonneg
    _ = ∫ y, |f y| ∂μ := by rw [← Finset.sum_mul, sum_measureReal_singleton, one_mul]

/-- `L^∞ → L^∞` bound: `|T_U f(x)| ≤ ‖f‖_∞` whenever `|U| ≤ 1`. -/
theorem abs_kernelOp_le_iSup_abs {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    (f : Ω → ℝ) (x : Ω) :
    |kernelOp μ U f x| ≤ ⨆ y, |f y| := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  refine (abs_kernelOp_le_integral_abs μ hUbdd f x).trans ?_
  rw [integral_eq_sum]
  calc
    ∑ y : Ω, μ.real {y} * |f y|
        ≤ ∑ y : Ω, μ.real {y} * ⨆ z, |f z| :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range fun z ↦ |f z|) y)
          measureReal_nonneg
    _ = ⨆ z, |f z| := by rw [← Finset.sum_mul, sum_measureReal_singleton, one_mul]

/-- `L^2 → L^2` bound: `‖T_U f‖_2^2 ≤ 4 ‖U‖_□ ‖f‖_2^2` for symmetric `U` with `|U| ≤ 1`. -/
theorem integral_kernelOp_sq_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) (f : Ω → ℝ) :
    (∫ x, (kernelOp μ U f x) ^ 2 ∂μ) ≤ 4 * kernelCutNorm μ U * ∫ y, f y ^ 2 ∂μ := by
  classical
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let hA := isHermitian_weightedKernelMatrix μ hUsymm
  let A := weightedKernelMatrix μ U
  let v : EuclideanSpace ℝ Ω := WithLp.toLp 2 fun x ↦ Real.sqrt (μ.real {x}) * f x
  let wv : EuclideanSpace ℝ Ω := WithLp.toLp 2 (A *ᵥ v.ofLp)
  let b := hA.eigenvectorBasis
  have hwv_coord : ∀ i : Ω, b.repr wv i = hA.eigenvalues i * b.repr v i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, wv, v,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsym : ∑ x : Ω, A x y * b i x = hA.eigenvalues i * b i y := by
      have hm := congrFun (hA.mulVec_eigenvectorBasis i) y
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hm
      have he : A x y = A y x := by
        simpa [Matrix.conjTranspose_apply, star_trivial, A] using
          congrArg (fun M : Matrix Ω Ω ℝ ↦ M y x) hA.eq
      rw [he]
    calc
      ∑ x : Ω, A x y * (Real.sqrt (μ.real {y}) * f y) * b i x
          = (∑ x : Ω, A x y * b i x) * (Real.sqrt (μ.real {y}) * f y) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = hA.eigenvalues i * (Real.sqrt (μ.real {y}) * f y * b i y) := by rw [hsym]; ring
  have hwv_norm : ‖wv‖ ^ 2 = ∑ i : Ω, (hA.eigenvalues i) ^ 2 * (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map wv, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hwv_coord i, mul_pow]
  have hv_norm : ‖v‖ ^ 2 = ∑ i : Ω, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
  have hv_int : ‖v‖ ^ 2 = ∫ y, f y ^ 2 ∂μ := by
    rw [EuclideanSpace.real_norm_sq_eq, integral_eq_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [v, mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hwv_int : ‖wv‖ ^ 2 = ∫ x, (kernelOp μ U f x) ^ 2 ∂μ := by
    rw [EuclideanSpace.real_norm_sq_eq, integral_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hAx : (A *ᵥ v.ofLp) x = Real.sqrt (μ.real {x}) * kernelOp μ U f x :=
      mulVec_weightedKernelMatrix μ f x
    simp only [wv, hAx, mul_pow, Real.sq_sqrt measureReal_nonneg]
  rw [← hwv_int, ← hv_int, hwv_norm, hv_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (eigenvalues_sq_le_four_mul_kernelCutNorm_aux μ
      (fun K g ↦ integral_abs_kernelOp_le μ K g)
      (fun hB g x ↦ abs_kernelOp_le_integral_abs μ hB g x) hUsymm hUbdd i)
    (sq_nonneg _)

/-- Cubic `L^∞ → L^1` bound: `‖T_U^3 f‖_1 ≤ 16 ‖U‖_□^2 ‖f‖_∞` whenever `|U| ≤ 1`. -/
theorem integral_abs_kernelOp_cube_le {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    (f : Ω → ℝ) :
    (∫ x, |kernelOp μ (kernelComp μ U (kernelComp μ U U)) f x| ∂μ) ≤
      16 * (kernelCutNorm μ U) ^ 2 * ⨆ y, |f y| := by
  have hcomp : ∀ x, kernelOp μ (kernelComp μ U (kernelComp μ U U)) f x =
      kernelOp μ U (kernelOp μ U (kernelOp μ U f)) x := fun x ↦ by
    have h2 : kernelOp μ (kernelComp μ U U) f = kernelOp μ U (kernelOp μ U f) :=
      funext fun y ↦ kernelOp_kernelComp μ U U f y
    rw [kernelOp_kernelComp, h2]
  simp_rw [hcomp]
  have h2 : (⨆ x, |kernelOp μ U (kernelOp μ U f) x|) ≤ ∫ y, |kernelOp μ U f y| ∂μ :=
    Real.iSup_le (fun x ↦ abs_kernelOp_le_integral_abs μ hUbdd (kernelOp μ U f) x)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hd : 0 ≤ kernelCutNorm μ U := kernelCutNorm_nonneg μ U
  calc
    ∫ x, |kernelOp μ U (kernelOp μ U (kernelOp μ U f)) x| ∂μ
        ≤ 4 * kernelCutNorm μ U * ⨆ x, |kernelOp μ U (kernelOp μ U f) x| :=
      integral_abs_kernelOp_le μ U _
    _ ≤ 4 * kernelCutNorm μ U * ∫ y, |kernelOp μ U f y| ∂μ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 4 * kernelCutNorm μ U * (4 * kernelCutNorm μ U * ⨆ y, |f y|) :=
      mul_le_mul_of_nonneg_left (integral_abs_kernelOp_le μ U f) (by positivity)
    _ = 16 * (kernelCutNorm μ U) ^ 2 * ⨆ y, |f y| := by ring

/-- Right composition with a `[-1, 1]`-valued kernel increases cut norm by at most a factor of `4`,
without any symmetry assumption on `K`. -/
theorem kernelCutNorm_kernelComp_le (K : Ω → Ω → ℝ) {U : Ω → Ω → ℝ}
    (hUbdd : ∀ x y, |U x y| ≤ 1) :
    kernelCutNorm μ (kernelComp μ K U) ≤ 4 * kernelCutNorm μ K := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  refine kernelCutNorm_le μ fun A B ↦ ?_
  have heq : kernelRectIntegral μ (kernelComp μ K U) A B =
      kernelTestIntegral μ K (A.indicator (1 : Ω → ℝ))
        (kernelOp μ U (B.indicator (1 : Ω → ℝ))) := by
    rw [kernelRectIntegral_eq_sum, kernelTestIntegral_eq_sum]
    simp only [kernelComp_eq_sum, kernelOp_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [heq]
  refine abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ K
    (abs_indicator_one_le_one A) (fun z ↦ ?_)
  refine (abs_kernelOp_le_integral_abs μ hUbdd (B.indicator (1 : Ω → ℝ)) z).trans ?_
  rw [integral_eq_sum]
  calc
    ∑ y : Ω, μ.real {y} * |B.indicator (1 : Ω → ℝ) y|
        ≤ ∑ y : Ω, μ.real {y} * 1 :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (abs_indicator_one_le_one B y) measureReal_nonneg
    _ = 1 := by simp only [mul_one, sum_measureReal_singleton]

/-- Combined operator-norm and right-composition estimates for a bounded symmetric kernel `U`. -/
theorem lemma_operators (U : Ω → Ω → ℝ) (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) :
    (∀ f : Ω → ℝ, (∫ x, |kernelOp μ U f x| ∂μ) ≤ 4 * kernelCutNorm μ U * ⨆ x, |f x|) ∧
      (∀ f : Ω → ℝ, ∀ x, |kernelOp μ U f x| ≤ ∫ y, |f y| ∂μ) ∧
      (∀ f : Ω → ℝ, (∫ x, |kernelOp μ U f x| ∂μ) ≤ ∫ y, |f y| ∂μ) ∧
      (∀ f : Ω → ℝ, ∀ x, |kernelOp μ U f x| ≤ ⨆ y, |f y|) ∧
      (∀ f : Ω → ℝ,
        (∫ x, (kernelOp μ U f x) ^ 2 ∂μ) ≤ 4 * kernelCutNorm μ U * ∫ y, f y ^ 2 ∂μ) ∧
      (∀ f : Ω → ℝ,
        (∫ x, |kernelOp μ (kernelComp μ U (kernelComp μ U U)) f x| ∂μ) ≤
          16 * (kernelCutNorm μ U) ^ 2 * ⨆ y, |f y|) ∧
      (∀ K : Ω → Ω → ℝ, kernelCutNorm μ (kernelComp μ K U) ≤ 4 * kernelCutNorm μ K) :=
  ⟨fun f ↦ integral_abs_kernelOp_le μ U f,
    fun f x ↦ abs_kernelOp_le_integral_abs μ hUbdd f x,
    fun f ↦ integral_abs_kernelOp_le_integral_abs μ hUbdd f,
    fun f x ↦ abs_kernelOp_le_iSup_abs μ hUbdd f x,
    fun f ↦ integral_kernelOp_sq_le μ hUsymm hUbdd f,
    fun f ↦ integral_abs_kernelOp_cube_le μ hUbdd f,
    fun K ↦ kernelCutNorm_kernelComp_le μ K hUbdd⟩

end OperatorBounds

section FourthTrace

/-- Superlinear fourth-power trace bound via the real Grothendieck inequality:
`0 ≤ \mathrm{tr}(T_U^4) ≤ 8 K_G \|U\|_\square^{3/2}` for symmetric `U` with `|U| ≤ 1`. -/
theorem lemma_fourthtrace (U : Ω → Ω → ℝ) (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) :
    0 ≤ tracePowFour μ U ∧
      tracePowFour μ U ≤ 8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  have htr0 : 0 ≤ tracePowFour μ U := tracePowFour_nonneg μ hUsymm
  refine ⟨htr0, ?_⟩
  set d : ℝ := kernelCutNorm μ U
  have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ U
  rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
  · have htr_le : tracePowFour μ U ≤ 0 := by
      rw [tracePowFour_eq_integral_comp_sq μ hUsymm]
      simp only [integral_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun z _ ↦ ?_
      have heq : ∀ x, kernelComp μ U U x z = kernelOp μ U (fun w ↦ U z w) x := fun x ↦ by
        rw [kernelComp_eq_sum, kernelOp_eq_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [hUsymm z w]
      have hsq := integral_kernelOp_sq_le μ hUsymm hUbdd (fun w ↦ U z w)
      simp_rw [← heq] at hsq
      change (∫ x, kernelComp μ U U x z ^ 2 ∂μ) ≤ 4 * d * ∫ y, U z y ^ 2 ∂μ at hsq
      rw [← hd_eq, mul_zero, zero_mul, integral_eq_sum] at hsq
      have hfac : (∑ x : Ω, μ.real {x} * (μ.real {z} * kernelComp μ U U x z ^ 2)) =
          μ.real {z} * ∑ x : Ω, μ.real {x} * kernelComp μ U U x z ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hsq
    simpa [← hd_eq, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using htr_le
  · set ρ : ℝ := 2 * Real.sqrt d
    have hρ_pos : 0 < ρ := mul_pos two_pos (Real.sqrt_pos.2 hd_pos)
    have hρ_sq : ρ ^ 2 = 4 * d := by dsimp only [ρ]; rw [mul_pow, Real.sq_sqrt hd0]; norm_num
    let u : Ω → EuclideanSpace ℝ Ω :=
      fun x ↦ WithLp.toLp 2 fun z ↦ Real.sqrt (μ.real {z}) * U x z
    let v : Ω → EuclideanSpace ℝ Ω :=
      fun y ↦ WithLp.toLp 2 fun z ↦ ρ⁻¹ * Real.sqrt (μ.real {z}) * kernelOp μ U (fun w ↦ U y w) z
    have hu : ∀ x, ‖u x‖ ≤ 1 := fun x ↦ by
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simp only [u, mul_pow, Real.sq_sqrt measureReal_nonneg]
      calc
        ∑ z : Ω, μ.real {z} * U x z ^ 2 ≤ ∑ z : Ω, μ.real {z} * 1 :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            ((sq_le_one_iff_abs_le_one _).2 (hUbdd x z)) measureReal_nonneg
        _ = 1 := by simp only [mul_one, sum_measureReal_singleton]
    have hv : ∀ y, ‖v y‖ ≤ 1 := fun y ↦ by
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      have heq : ∑ z : Ω, (v y z) ^ 2 =
          ρ⁻¹ ^ 2 * ∫ z, (kernelOp μ U (fun w ↦ U y w) z) ^ 2 ∂μ := by
        simp only [v, integral_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hsq : Real.sqrt (μ.real {z}) ^ 2 = μ.real {z} := Real.sq_sqrt measureReal_nonneg
        rw [mul_pow, mul_pow, hsq]; ring
      have hsq_op := integral_kernelOp_sq_le μ hUsymm hUbdd (fun w ↦ U y w)
      have hU_l2 : (∫ w, U y w ^ 2 ∂μ) ≤ 1 := by
        rw [integral_eq_sum]
        calc
          ∑ w : Ω, μ.real {w} * U y w ^ 2 ≤ ∑ w : Ω, μ.real {w} * 1 :=
            Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
              ((sq_le_one_iff_abs_le_one _).2 (hUbdd y w)) measureReal_nonneg
          _ = 1 := by simp only [mul_one, sum_measureReal_singleton]
      rw [heq]
      calc
        ρ⁻¹ ^ 2 * ∫ z, (kernelOp μ U (fun w ↦ U y w) z) ^ 2 ∂μ
            ≤ ρ⁻¹ ^ 2 * (4 * d * ∫ w, U y w ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hsq_op (sq_nonneg _)
        _ ≤ ρ⁻¹ ^ 2 * (4 * d * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_l2 (by positivity)) (sq_nonneg _)
        _ = 1 := by rw [mul_one, ← hρ_sq, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow]
    have hinner : ∀ x y : Ω,
        ⟪u x, v y⟫_ℝ = ρ⁻¹ * kernelComp μ (kernelComp μ U U) U y x := fun x y ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, u, v, kernelOp_eq_sum, kernelComp_eq_sum,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
      have hsq : Real.sqrt (μ.real {c}) * Real.sqrt (μ.real {c}) = μ.real {c} :=
        Real.mul_self_sqrt measureReal_nonneg
      rw [hUsymm x c, hUsymm c d']
      calc
        ρ⁻¹ * Real.sqrt (μ.real {c}) * (μ.real {d'} * U d' c * U y d') *
            (Real.sqrt (μ.real {c}) * U c x)
            = ρ⁻¹ * (Real.sqrt (μ.real {c}) * Real.sqrt (μ.real {c})) *
                (μ.real {d'} * U y d' * U d' c * U c x) := by ring
        _ = ρ⁻¹ * (μ.real {c} * (μ.real {d'} * U y d' * U d' c) * U c x) := by rw [hsq]; ring
    let a : Matrix Ω Ω ℝ := Matrix.of fun x y ↦ μ.real {x} * μ.real {y} * U x y
    have hscalar : ∀ (s t : Ω → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
        |∑ i, ∑ j, a i j * s i * t j| ≤ 4 * d := fun s t hs ht ↦ by
      have hsum : ∑ i, ∑ j, a i j * s i * t j = kernelTestIntegral μ U s t := by
        rw [kernelTestIntegral_eq_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [a, Matrix.of_apply]; ring
      rw [hsum]; exact abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ U hs ht
    have hgrot := abs_sum_sum_mul_inner_le_grothendieckConst a hscalar hu hv
    have htr_sum : ∑ x, ∑ y, a x y * ⟪u x, v y⟫_ℝ = ρ⁻¹ * tracePowFour μ U := by
      rw [tracePowFour_def]; simp only [integral_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [hinner x y]; simp only [a, Matrix.of_apply]; ring
    rw [htr_sum, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hρ_pos.le) htr0)] at hgrot
    have hmul := mul_le_mul_of_nonneg_left hgrot hρ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at hmul
    have hrpow : d ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    calc
      tracePowFour μ U ≤ ρ * (grothendieckConst * (4 * d)) := hmul
      _ = 8 * grothendieckConst * (d * Real.sqrt d) := by dsimp only [ρ]; ring
      _ = 8 * grothendieckConst * d ^ (3 / 2 : ℝ) := by rw [hrpow]

end FourthTrace

section WeightedTrace

private lemma sum_sq_two_step_sqrt_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    {g : Ω → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    let _instΩ : Fintype Ω := Fintype.ofFinite Ω
    ∑ p : Ω × Ω, |Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) *
        ∑ z : Ω, μ.real {z} * g z * U p.1 z * U z p.2| ^ 2 ≤
      tracePowFour μ U := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  simp only [sq_abs, Fintype.sum_prod_type]
  have heq : ∑ x₁ : Ω, ∑ x₃ : Ω, (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₃}) *
        ∑ z : Ω, μ.real {z} * g z * U x₁ z * U z x₃) ^ 2 =
      ∑ x₁ : Ω, ∑ x₃ : Ω, μ.real {x₁} * μ.real {x₃} *
        (∑ z : Ω, μ.real {z} * g z * U x₁ z * U z x₃) ^ 2 :=
    Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ by
      rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
  rw [heq]
  exact sum_sq_weighted_two_step_le μ hUsymm (tracePowFour_eq_integral_comp_sq μ hUsymm) hg

/-- Weighted 4-cycle trace bound:
`|\int g_1 U g_2 U g_3 U g_4 U| ≤ tr(T_U^4)`. -/
theorem abs_trace_four_weighted_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    {g₁ g₂ g₃ g₄ : Ω → ℝ} (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (hg₃ : ∀ x, |g₃ x| ≤ 1) (hg₄ : ∀ x, |g₄ x| ≤ 1) :
    |∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄,
        g₁ x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₄ * g₄ x₄ * U x₄ x₁
        ∂μ ∂μ ∂μ ∂μ| ≤
      tracePowFour μ U := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let L : Ω × Ω → ℝ := fun p ↦ Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) *
    ∑ x₂ : Ω, μ.real {x₂} * g₂ x₂ * U p.1 x₂ * U x₂ p.2
  let R : Ω × Ω → ℝ := fun p ↦ Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) *
    ∑ x₄ : Ω, μ.real {x₄} * g₄ x₄ * U p.1 x₄ * U x₄ p.2
  have hsum : (∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄,
        g₁ x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₄ * g₄ x₄ * U x₄ x₁
        ∂μ ∂μ ∂μ ∂μ) =
      ∑ p : Ω × Ω, g₁ p.1 * g₃ p.2 * L p * R p := by
    simp only [integral_eq_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
    have hinner : ∀ x₂ : Ω,
        (∑ x₄ : Ω, μ.real {x₁} * (μ.real {x₂} * (μ.real {x₃} * (μ.real {x₄} *
          (g₁ x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₄ * g₄ x₄ * U x₄ x₁))))) =
        ∑ x₄ : Ω, g₁ x₁ * g₃ x₃ *
          (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₃}) *
            (μ.real {x₂} * g₂ x₂ * U x₁ x₂ * U x₂ x₃)) *
          (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₃}) *
            (μ.real {x₄} * g₄ x₄ * U x₁ x₄ * U x₄ x₃)) := fun x₂ ↦
      Finset.sum_congr rfl fun x₄ _ ↦ by
        have h1 : Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₁}) = μ.real {x₁} :=
          Real.mul_self_sqrt measureReal_nonneg
        have h3 : Real.sqrt (μ.real {x₃}) * Real.sqrt (μ.real {x₃}) = μ.real {x₃} :=
          Real.mul_self_sqrt measureReal_nonneg
        rw [hUsymm x₁ x₄, hUsymm x₄ x₃]
        calc
          μ.real {x₁} * (μ.real {x₂} * (μ.real {x₃} * (μ.real {x₄} *
              (g₁ x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₄ * g₄ x₄ * U x₄ x₁))))
              = g₁ x₁ * g₃ x₃ *
                  (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₁})) *
                  (Real.sqrt (μ.real {x₃}) * Real.sqrt (μ.real {x₃})) *
                  (μ.real {x₂} * g₂ x₂ * U x₁ x₂ * U x₂ x₃) *
                  (μ.real {x₄} * g₄ x₄ * U x₄ x₁ * U x₃ x₄) := by rw [h1, h3]; ring
          _ = _ := by ring
    simp_rw [hinner]; dsimp only [L, R]
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hsum]
  have habs_le : |∑ p : Ω × Ω, g₁ p.1 * g₃ p.2 * L p * R p| ≤ ∑ p : Ω × Ω, |L p| * |R p| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_mul]
    have hg13 : |g₁ p.1| * |g₃ p.2| ≤ 1 :=
      (mul_le_mul (hg₁ p.1) (hg₃ p.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg13 (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by rw [one_mul])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω))
    (fun p ↦ |L p|) (fun p ↦ |R p|)
  have htr0 : 0 ≤ tracePowFour μ U := tracePowFour_nonneg μ hUsymm
  have hsq_bound : (∑ p : Ω × Ω, |L p| * |R p|) ^ 2 ≤ (tracePowFour μ U) ^ 2 :=
    hcs.trans ((mul_le_mul (sum_sq_two_step_sqrt_le μ hUsymm hg₂)
      (sum_sq_two_step_sqrt_le μ hUsymm hg₄)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htr0).trans_eq (sq _).symm)
  exact habs_le.trans (le_of_pow_le_pow_left₀ (by norm_num) htr0 hsq_bound)

/-- Weighted 3-cycle trace bound:
`|\int h(x_1) U(x_1, x_2) g_2(x_2) U(x_2, x_3) g_3(x_3) U(x_3, x_1)| ≤ ‖h‖_2 \sqrt{tr(T_U^4)}`. -/
theorem abs_trace_three_weighted_le {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x)
    (hUbdd : ∀ x y, |U x y| ≤ 1) {h g₂ g₃ : Ω → ℝ} (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (hg₃ : ∀ x, |g₃ x| ≤ 1) :
    |∫ x₁, ∫ x₂, ∫ x₃, h x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₁ ∂μ ∂μ ∂μ| ≤
      Real.sqrt (∫ x, h x ^ 2 ∂μ) * Real.sqrt (tracePowFour μ U) := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  let P : Ω × Ω → ℝ := fun p ↦
    Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) * h p.1 * U p.1 p.2
  let Q : Ω × Ω → ℝ := fun p ↦
    Real.sqrt (μ.real {p.1}) * Real.sqrt (μ.real {p.2}) * g₂ p.2 *
      ∑ x₃ : Ω, μ.real {x₃} * g₃ x₃ * U p.1 x₃ * U x₃ p.2
  have hsum : (∫ x₁, ∫ x₂, ∫ x₃,
        h x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₁ ∂μ ∂μ ∂μ) =
      ∑ p : Ω × Ω, P p * Q p := by
    simp only [integral_eq_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp_rw [P, Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
    have h1 : Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₁}) = μ.real {x₁} :=
      Real.mul_self_sqrt measureReal_nonneg
    have h2 : Real.sqrt (μ.real {x₂}) * Real.sqrt (μ.real {x₂}) = μ.real {x₂} :=
      Real.mul_self_sqrt measureReal_nonneg
    rw [hUsymm x₁ x₃, hUsymm x₃ x₂]
    calc
      μ.real {x₁} * (μ.real {x₂} * (μ.real {x₃} *
          (h x₁ * U x₁ x₂ * g₂ x₂ * U x₂ x₃ * g₃ x₃ * U x₃ x₁)))
          = (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₁})) *
              (Real.sqrt (μ.real {x₂}) * Real.sqrt (μ.real {x₂})) *
              h x₁ * U x₁ x₂ * g₂ x₂ * (μ.real {x₃} * g₃ x₃ * U x₃ x₁ * U x₂ x₃) := by
          rw [h1, h2]; ring
      _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω)) P Q
  have hP_sq : ∑ p : Ω × Ω, P p ^ 2 ≤ ∫ x, h x ^ 2 ∂μ := by
    simp only [Fintype.sum_prod_type, P, integral_eq_sum]
    have hP_eq : ∑ x₁ : Ω, ∑ x₂ : Ω,
          (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₂}) * h x₁ * U x₁ x₂) ^ 2 =
        ∑ x₁ : Ω, ∑ x₂ : Ω, μ.real {x₁} * h x₁ ^ 2 * (μ.real {x₂} * U x₁ x₂ ^ 2) :=
      Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg,
          Real.sq_sqrt measureReal_nonneg]; ring
    rw [hP_eq]
    refine Finset.sum_le_sum fun x₁ _ ↦ ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg measureReal_nonneg (sq_nonneg _))).trans_eq
      (mul_one _)
    calc
      ∑ x₂ : Ω, μ.real {x₂} * U x₁ x₂ ^ 2 ≤ ∑ x₂ : Ω, μ.real {x₂} * 1 :=
        Finset.sum_le_sum fun x₂ _ ↦ mul_le_mul_of_nonneg_left
          ((sq_le_one_iff_abs_le_one _).2 (hUbdd x₁ x₂)) measureReal_nonneg
      _ = 1 := by simp only [mul_one, sum_measureReal_singleton]
  have hQ_sq : ∑ p : Ω × Ω, Q p ^ 2 ≤ tracePowFour μ U := by
    simp only [Fintype.sum_prod_type, Q]
    have hQ_le : ∑ x₁ : Ω, ∑ x₂ : Ω,
          (Real.sqrt (μ.real {x₁}) * Real.sqrt (μ.real {x₂}) * g₂ x₂ *
            ∑ x₃ : Ω, μ.real {x₃} * g₃ x₃ * U x₁ x₃ * U x₃ x₂) ^ 2 ≤
        ∑ x₁ : Ω, ∑ x₂ : Ω, μ.real {x₁} * μ.real {x₂} *
          (∑ x₃ : Ω, μ.real {x₃} * g₃ x₃ * U x₁ x₃ * U x₃ x₂) ^ 2 := by
      refine Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg,
        Real.sq_sqrt measureReal_nonneg]
      have hg2_sq : g₂ x₂ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hg₂ x₂)
      have hnn : 0 ≤ μ.real {x₁} * μ.real {x₂} *
          (∑ x₃ : Ω, μ.real {x₃} * g₃ x₃ * U x₁ x₃ * U x₃ x₂) ^ 2 := by positivity
      calc
        μ.real {x₁} * μ.real {x₂} * g₂ x₂ ^ 2 *
            (∑ x₃ : Ω, μ.real {x₃} * g₃ x₃ * U x₁ x₃ * U x₃ x₂) ^ 2
            = g₂ x₂ ^ 2 * (μ.real {x₁} * μ.real {x₂} *
                (∑ x₃ : Ω, μ.real {x₃} * g₃ x₃ * U x₁ x₃ * U x₃ x₂) ^ 2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hg2_sq hnn).trans_eq (one_mul _)
    exact hQ_le.trans (sum_sq_weighted_two_step_le μ hUsymm
      (tracePowFour_eq_integral_comp_sq μ hUsymm) hg₃)
  have hh0 : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (∑ p : Ω × Ω, P p * Q p) ^ 2 ≤ (∫ x, h x ^ 2 ∂μ) * tracePowFour μ U :=
    hcs.trans (mul_le_mul hP_sq hQ_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hh0)
  rw [hsum, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hh0]; exact Real.sqrt_le_sqrt hsq

end WeightedTrace

end FiniteProbability

end Papers.arxiv_2610_39317

end
