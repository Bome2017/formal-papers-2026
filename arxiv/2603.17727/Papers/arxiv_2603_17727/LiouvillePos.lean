module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.LiouvilleNeg
public import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# `SU(1,1)` Geometry, Hyperbolic Developing Maps, and `PSU(1,1)` Rigidity

This module develops the `SU(1,1)` Möbius geometry and uniqueness theory for the second half of
Fact 4.4 (`\label{Liouville}`, `\eqref{Eq:202507202003}`) of Akamine–Lee–Yang
(`arXiv:2603.17727v1`), proving that hyperbolic developing maps `g : ℂ → OnePoint ℂ` into
`ℂ̂ \ 𝕊¹` for a given conformal density `ρ` are unique on connected open domains up to Möbius
transformations in `SU(1,1)` and the unit-circle inversion `swapGL : w ↦ 1/w` interchanging the
two components `{|w| < 1}` and `{|w| > 1} ∪ {∞}`. Global existence and classification follow in
`LiouvillePosLocal` and `LiouvillePosGlobal`.

## Main declarations

* `IsSU11`, `su11GL`, `swapGL`: the indefinite unitary group `SU(1,1)` and unit-circle inversion
  in `GL(2, ℂ)`.
* `IsHyperbolicDevMap`: hyperbolic developing maps `g : ℂ → OnePoint ℂ` into `ℂ̂ \ 𝕊¹` with
  conformal density `ρ(z)`.
* `isHyperbolicDevMap_iff_meromorphicImmersion_and_formula`: equivalence with
  `\eqref{Eq:202507202003}`.
* `hyperbolicDevMap_dichotomy`: on a preconnected open domain, a hyperbolic developing map lands
  entirely in `{|w| < 1}` or entirely in `{|w| > 1} ∪ {∞}`.
* `psu11_rigidity_unitDisc`, `psu11_rigidity_onePoint`: `PSU(1,1)` (and `swapGL`) uniqueness of
  hyperbolic developing maps on connected open domains.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 4.2, Fact 4.4 (2) (`\label{Liouville}`, `\eqref{Eq:202507202003}`).
-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped ComplexConjugate Manifold MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. The Group `SU(1,1)` and Möbius Action on `ℂ̂ \ 𝕊¹` -/

section SU11Group

/-- A matrix `B ∈ GL(2, ℂ)` belongs to `SU(1,1)` when `det B = 1` and
`B = [[a, b], [star b, star a]]` (equivalently `B^* diag(1, -1) B = diag(1, -1)`). -/
@[expose] def IsSU11 (B : GL (Fin 2) ℂ) : Prop :=
  B.1.det = 1 ∧ B.1 0 1 = star (B.1 1 0) ∧ B.1 1 1 = star (B.1 0 0)

/-- Construct an `SU(1,1)` matrix `[[a, b], [star b, star a]]` from `‖a‖² - ‖b‖² = 1`. -/
@[expose] def su11GL (a b : ℂ) (hab : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![a, b], ![star b, star a]]) (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : ((‖a‖ ^ 2 : ℝ) : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
      rw [h1]; exact one_ne_zero)

lemma isSU11_su11GL (a b : ℂ) (hab : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1) : IsSU11 (su11GL a b hab) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [su11GL, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hab
  · simp [su11GL]
  · simp [su11GL]

lemma isSU11_one : IsSU11 (1 : GL (Fin 2) ℂ) := by
  refine ⟨by simp, by simp, by simp⟩

lemma isSU11_mul {A B : GL (Fin 2) ℂ} (hA : IsSU11 A) (hB : IsSU11 B) : IsSU11 (A * B) := by
  refine ⟨by simp [hA.1, hB.1], ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.2.1, hA.2.2, hB.2.1, hB.2.2,
      star_add, star_mul, star_star]
    ring
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.2.1, hA.2.2, hB.2.1, hB.2.2,
      star_add, star_mul, star_star]
    ring

lemma isSU11_inv {B : GL (Fin 2) ℂ} (hB : IsSU11 B) : IsSU11 B⁻¹ := by
  have hdet : B.1 0 0 * star (B.1 0 0) - B.1 1 0 * star (B.1 1 0) = 1 := by
    have hd := hB.1
    rw [Matrix.det_fin_two, hB.2.1, hB.2.2] at hd
    linear_combination hd
  let C := su11GL (star (B.1 0 0)) (-B.1 0 1) (by
    rw [norm_star, norm_neg, hB.2.1, norm_star]
    set b00 : ℂ := B.1 0 0
    set b10 : ℂ := B.1 1 0
    have h1 : (((‖b00‖ ^ 2 - ‖b10‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, ← Complex.mul_conj]
      exact hdet
    exact_mod_cast h1)
  have hBC : B * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, Units.val_one, C, su11GL,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, hB.2.1, hB.2.2,
        star_neg, star_star]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hinv_eq : B⁻¹ = C := inv_eq_of_mul_eq_one_right hBC
  rw [hinv_eq]
  exact isSU11_su11GL _ _ _

/-- The reflection matrix `[[0, 1], [1, 0]] ∈ GL(2, ℂ)` implementing `w ↦ 1/w`, which exchanges
the interior `{|w| < 1}` and exterior `{|w| > 1} ∪ {∞}` of the unit circle. -/
@[expose] def swapGL : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![0, 1], ![1, 0]]) (by rw [Matrix.det_fin_two]; simp)

lemma swapGL_smul_coe (z : ℂ) :
    swapGL • (z : OnePoint ℂ) = if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp only [OnePoint.smul_some_eq_ite, swapGL, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, one_mul,
    add_zero]
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, one_div]

lemma swapGL_smul_infty : swapGL • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [OnePoint.smul_infty_eq_ite, swapGL]

lemma swapGL_smul_swapGL (x : OnePoint ℂ) : swapGL • (swapGL • x) = x := by
  cases x with
  | infty => rw [swapGL_smul_infty, swapGL_smul_coe]; simp
  | coe z =>
    rw [swapGL_smul_coe]
    by_cases hz : z = 0
    · simp [hz, swapGL_smul_infty]
    · simp [hz, swapGL_smul_coe]

lemma su11MoveToZero_norm_sq {a : ℂ} (ha : ‖a‖ < 1) :
    ‖1 / (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)‖ ^ 2 -
      ‖-a / (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)‖ ^ 2 = 1 := by
  have hs_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hs_sq : Real.sqrt (1 - ‖a‖ ^ 2) ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt hs_pos.le
  rw [norm_div, norm_div, norm_one, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow, one_pow, hs_sq]
  field_simp [hs_pos.ne']

/-- Given `a ∈ ball 0 1` (`‖a‖ < 1`), construct `M ∈ SU(1,1)` whose Möbius action is
`w ↦ (w - a) / (1 - star a * w)`, mapping `a ↦ 0`. -/
@[expose] def su11MoveToZero {a : ℂ} (ha : ‖a‖ < 1) : GL (Fin 2) ℂ :=
  su11GL (1 / (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) (-a / (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ))
    (su11MoveToZero_norm_sq ha)

lemma isSU11_su11MoveToZero {a : ℂ} (ha : ‖a‖ < 1) : IsSU11 (su11MoveToZero ha) :=
  isSU11_su11GL _ _ _

lemma su11MoveToZero_smul_coe {a : ℂ} (ha : ‖a‖ < 1) (w : ℂ) (hw : ‖w‖ < 1) :
    su11MoveToZero ha • (w : OnePoint ℂ) =
      (((w - a) / (1 - star a * w) : ℂ) : OnePoint ℂ) := by
  have hs_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hs_ne : (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs_pos)
  have hden_ne : 1 - star a * w ≠ 0 := by
    intro h0
    have h1 : ‖star a * w‖ = 1 := by
      have : star a * w = 1 := by linear_combination -h0
      rw [this, norm_one]
    rw [norm_mul, norm_star] at h1
    nlinarith [norm_nonneg a, norm_nonneg w]
  simp only [OnePoint.smul_some_eq_ite, su11MoveToZero, su11GL,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_div₀, map_neg, map_one, Complex.conj_ofReal]
  have hden2 : -starRingEnd ℂ a / ↑√(1 - ‖a‖ ^ 2) * w + 1 / ↑√(1 - ‖a‖ ^ 2) ≠ 0 := by
    intro h0
    apply hden_ne
    have h1 := congrArg (fun x : ℂ ↦ x * (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) h0
    field_simp [hs_ne] at h1
    rw [Complex.star_def]
    linear_combination h1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hden2)]
  congr 1
  field_simp [hs_ne]
  ring

end SU11Group

/-! ### 2. Hyperbolic Developing Maps and Equivalence with `\eqref{Eq:202507202003}` -/

section HyperbolicDeveloping

/-- A meromorphic immersion `g : ℂ → OnePoint ℂ` on `U` is a *hyperbolic developing map* for
positive density `ρ : ℂ → ℝ` on `U` if `g(U) ⊆ ℂ̂ \ 𝕊¹` and `g` pulls back the constant-curvature
`-1` Poincaré metric `4 |dw|² / (1 - |w|²)²` to `ρ` at every point of `U`. -/
@[expose] def IsHyperbolicDevMap (ρ : ℂ → ℝ) (g : ℂ → OnePoint ℂ) (U : Set ℂ) : Prop :=
  IsMeromorphicImmersionOn g U ∧
  (∀ z ∈ U, g z ≠ ∞ → ‖OnePoint.affineChart (g z)‖ ≠ 1) ∧
  (∀ z ∈ U, g z ≠ ∞ →
    (4 / (1 - ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 2) *
      ‖deriv (OnePoint.affineChart ∘ g) z‖ ^ 2 = ρ z) ∧
  (∀ z ∈ U, g z = ∞ →
    4 * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2 = ρ z)

lemma IsHyperbolicDevMap.mono {ρ : ℂ → ℝ} {g : ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hg : IsHyperbolicDevMap ρ g U) (hVU : V ⊆ U) : IsHyperbolicDevMap ρ g V :=
  ⟨hg.1.mono hVU, fun z hz ↦ hg.2.1 z (hVU hz),
    fun z hz ↦ hg.2.2.1 z (hVU hz), fun z hz ↦ hg.2.2.2 z (hVU hz)⟩

/-- Equivalence between `IsHyperbolicDevMap ((4 / c) * Real.exp (2 * ω ·)) g U` and
`IsMeromorphicImmersionOn g U` together with the two-branch formula `\eqref{Eq:202507202003}`:
`e^{ω} = √c |g_z| / (1 - |g|²)` for `|g| < 1` or `e^{ω} = √c |g_z| / (|g|² - 1)` for `|g| > 1`. -/
theorem isHyperbolicDevMap_iff_meromorphicImmersion_and_formula {c : ℝ} (hc : 0 < c)
    {ω : ℂ → ℝ} {U : Set ℂ} (hUo : IsOpen U) (hω_cont : ContinuousOn ω U)
    {g : ℂ → OnePoint ℂ} :
    IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U ↔
      IsMeromorphicImmersionOn g U ∧
        (∀ z ∈ U, g z ≠ ∞ → ‖OnePoint.affineChart (g z)‖ ≠ 1) ∧
        ∀ z ∈ U, g z ≠ ∞ →
          (‖OnePoint.affineChart (g z)‖ < 1 ∧
            Real.exp (ω z) =
              Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
                (1 - ‖OnePoint.affineChart (g z)‖ ^ 2)) ∨
          (1 < ‖OnePoint.affineChart (g z)‖ ∧
            Real.exp (ω z) =
              Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
                (‖OnePoint.affineChart (g z)‖ ^ 2 - 1)) := by
  constructor
  · rintro ⟨hg, hne1, hfin, hinf⟩
    refine ⟨hg, hne1, fun z hz hne ↦ ?_⟩
    have h1 := hfin z hz hne
    have hnot1 := hne1 z hz hne
    rcases lt_or_gt_of_ne hnot1 with hlt | hgt
    · left; refine ⟨hlt, ?_⟩
      have hden_pos : 0 < 1 - ‖OnePoint.affineChart (g z)‖ ^ 2 := by
        nlinarith [norm_nonneg (OnePoint.affineChart (g z))]
      have hsq : (Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (1 - ‖OnePoint.affineChart (g z)‖ ^ 2)) ^ 2 = (Real.exp (ω z)) ^ 2 := by
        have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hexp_sq : (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [div_pow, mul_pow, hc_sq, hexp_sq]
        field_simp [hden_pos.ne'] at h1 ⊢; linarith
      have hrhs_nn : 0 ≤ Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (1 - ‖OnePoint.affineChart (g z)‖ ^ 2) := by positivity
      nlinarith [Real.exp_pos (ω z)]
    · right; refine ⟨hgt, ?_⟩
      have hden_pos : 0 < ‖OnePoint.affineChart (g z)‖ ^ 2 - 1 := by nlinarith
      have hsq : (Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (‖OnePoint.affineChart (g z)‖ ^ 2 - 1)) ^ 2 = (Real.exp (ω z)) ^ 2 := by
        have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hexp_sq : (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [div_pow, mul_pow, hc_sq, hexp_sq]
        have hsq_eq : (1 - ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 2 =
            (‖OnePoint.affineChart (g z)‖ ^ 2 - 1) ^ 2 := by ring
        rw [hsq_eq] at h1
        field_simp [hden_pos.ne'] at h1 ⊢; linarith
      have hrhs_nn : 0 ≤ Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (‖OnePoint.affineChart (g z)‖ ^ 2 - 1) := by positivity
      nlinarith [Real.exp_pos (ω z)]
  · rintro ⟨hg, hne1, hform⟩
    refine ⟨hg, hne1, fun z hz hne ↦ ?_, fun z hz heq ↦ ?_⟩
    · rcases hform z hz hne with ⟨hlt, hf⟩ | ⟨hgt, hf⟩
      · have hden_pos : 0 < 1 - ‖OnePoint.affineChart (g z)‖ ^ 2 := by
          nlinarith [norm_nonneg (OnePoint.affineChart (g z))]
        have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hf
        have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hexp_sq : (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [div_pow, mul_pow, hc_sq, hexp_sq] at hsq
        field_simp [hden_pos.ne'] at hsq ⊢; linarith
      · have hden_pos : 0 < ‖OnePoint.affineChart (g z)‖ ^ 2 - 1 := by nlinarith
        have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hf
        have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hexp_sq : (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [div_pow, mul_pow, hc_sq, hexp_sq] at hsq
        have hsq_eq : (1 - ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 2 =
            (‖OnePoint.affineChart (g z)‖ ^ 2 - 1) ^ 2 := by ring
        rw [hsq_eq]
        field_simp [hden_pos.ne'] at hsq ⊢; linarith
    · -- At `g z = ∞`, deduce `4 * ‖deriv (invChart ∘ g) z‖ ^ 2 = (4 / c) * Real.exp (2 * ω z)`
      -- by continuity from punctured neighborhoods.
      have hcont_g : ContinuousAt g z :=
        (hg.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
      have hev_near_inf : ∀ᶠ w in 𝓝 z, g w ∈ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
        hcont_g.eventually (isOpen_ne.mem_nhds (by rw [heq]; exact (OnePoint.coe_ne_infty 0).symm))
      let V : Set ℂ := U ∩ g ⁻¹' ({((0 : ℂ) : OnePoint ℂ)}ᶜ)
      have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun w hw ↦
        Filter.inter_mem (hUo.mem_nhds hw.1)
          ((hg.1.mdifferentiableAt (hUo.mem_nhds hw.1)).continuousAt.eventually
            (isOpen_ne.mem_nhds hw.2))
      have hinv_md_on : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart ∘ g) V := by
        intro w hw
        have hmdw := hg.1.mdifferentiableAt (hUo.mem_nhds hw.1)
        have hinv_mem := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ)
        rw [OnePoint.chartAt_infty] at hinv_mem
        have hinv := mdifferentiableAt_of_mem_maximalAtlas hinv_mem (by
          rw [OnePoint.invChart_source]; exact hw.2)
        exact (hinv.comp w hmdw).mdifferentiableWithinAt
      have hinv_diff_on : DifferentiableOn ℂ (OnePoint.invChart ∘ g) V :=
        fun w hw ↦ (mdifferentiableAt_iff_differentiableAt.mp
          (hinv_md_on.mdifferentiableAt (hVo.mem_nhds hw))).differentiableWithinAt
      have hinv_a : AnalyticAt ℂ (OnePoint.invChart ∘ g) z :=
        hinv_diff_on.analyticAt (hVo.mem_nhds
          ⟨hz, show g z ≠ ((0 : ℂ) : OnePoint ℂ) by rw [heq]; exact (OnePoint.coe_ne_infty 0).symm⟩)
      have hinv_der0 : deriv (OnePoint.invChart ∘ g) z ≠ 0 := hg.2.2 z hz heq
      have hord_ne_top : analyticOrderAt (OnePoint.invChart ∘ g) z ≠ ⊤ := by
        rw [ne_eq, analyticOrderAt_eq_top]
        exact fun h0 ↦ hinv_der0 (by
          have hd0 : deriv (OnePoint.invChart ∘ g) z = deriv (0 : ℂ → ℂ) z :=
            Filter.EventuallyEq.deriv_eq h0
          simpa using hd0)
      obtain ⟨q, hq_an, hq0, hdeq⟩ := hinv_a.analyticOrderAt_ne_top.mp hord_ne_top
      have hev_ne0 : ∀ᶠ w in 𝓝[≠] z, (OnePoint.invChart ∘ g) w ≠ 0 := by
        have hq_ne : ∀ᶠ w in 𝓝[≠] z, q w ≠ 0 :=
          nhdsWithin_le_nhds (hq_an.continuousAt.eventually_ne hq0)
        have hsub_ne : ∀ᶠ w in 𝓝[≠] z, w - z ≠ 0 :=
          eventually_nhdsWithin_of_forall fun _ hw ↦ sub_ne_zero.mpr hw
        filter_upwards [nhdsWithin_le_nhds hdeq, hq_ne, hsub_ne] with w hw hqw hwz
        rw [hw, smul_eq_mul]
        exact mul_ne_zero (pow_ne_zero _ hwz) hqw
      have hev_eq :
          (fun w ↦ (4 / (1 - ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2) *
            ‖deriv (OnePoint.invChart ∘ g) w‖ ^ 2) =ᶠ[𝓝[≠] z]
          fun w ↦ (4 / c) * Real.exp (2 * ω w) := by
        have hU_nhds : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hUo.mem_nhds hz)
        have hinf_nhds : {w | g w ≠ ((0 : ℂ) : OnePoint ℂ)} ∈ 𝓝[≠] z :=
          nhdsWithin_le_nhds hev_near_inf
        have hda : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (OnePoint.invChart ∘ g) w :=
          nhdsWithin_le_nhds
            ((AnalyticAt.eventually_analyticAt hinv_a).mono fun _ h ↦ h.differentiableAt)
        filter_upwards [hU_nhds, hinf_nhds, hev_ne0, hda] with w hwU hwg0 hinvw hdw
        have hw_ne_inf : g w ≠ ∞ := fun hwi ↦ hinvw (by simp [hwi])
        have haff_inv : OnePoint.affineChart (g w) = ((OnePoint.invChart ∘ g) w)⁻¹ := by
          cases hgw : g w with
          | infty => exact absurd hgw hw_ne_inf
          | coe ζ =>
            simp only [Function.comp_apply, hgw, OnePoint.affineChart_coe, OnePoint.invChart_coe ζ,
              inv_inv]
        have haff_ev : (OnePoint.affineChart ∘ g) =ᶠ[𝓝 w]
            fun y ↦ ((OnePoint.invChart ∘ g) y)⁻¹ := by
          have hg_cont_w : ContinuousAt g w :=
            (hg.1.mdifferentiableAt (hUo.mem_nhds hwU)).continuousAt
          have hne_inf_w : ∀ᶠ y in 𝓝 w, g y ≠ ∞ :=
            hg_cont_w.eventually (isOpen_ne.mem_nhds hw_ne_inf)
          have hne0_w : ∀ᶠ y in 𝓝 w, (OnePoint.invChart ∘ g) y ≠ 0 :=
            hdw.continuousAt.eventually (isOpen_ne.mem_nhds hinvw)
          filter_upwards [hne_inf_w, hne0_w] with y hyi hy0
          cases hgy : g y with
          | infty => exact absurd hgy hyi
          | coe ζ =>
            simp only [Function.comp_apply, hgy, OnePoint.affineChart_coe, OnePoint.invChart_coe ζ,
              inv_inv]
        have hder_aff : deriv (OnePoint.affineChart ∘ g) w =
            -deriv (OnePoint.invChart ∘ g) w / ((OnePoint.invChart ∘ g) w) ^ 2 := by
          rw [haff_ev.deriv_eq]
          exact (hdw.hasDerivAt.inv hinvw).deriv
        have hmet_w : (4 / (1 - ‖OnePoint.affineChart (g w)‖ ^ 2) ^ 2) *
            ‖deriv (OnePoint.affineChart ∘ g) w‖ ^ 2 = (4 / c) * Real.exp (2 * ω w) := by
          rcases hform w hwU hw_ne_inf with ⟨hlt, hf⟩ | ⟨hgt, hf⟩
          · have hden_pos : 0 < 1 - ‖OnePoint.affineChart (g w)‖ ^ 2 := by
              nlinarith [norm_nonneg (OnePoint.affineChart (g w))]
            have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hf
            have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
            have hexp_sq : (Real.exp (ω w)) ^ 2 = Real.exp (2 * ω w) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [div_pow, mul_pow, hc_sq, hexp_sq] at hsq
            field_simp [hden_pos.ne'] at hsq ⊢; linarith
          · have hden_pos : 0 < ‖OnePoint.affineChart (g w)‖ ^ 2 - 1 := by nlinarith
            have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hf
            have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
            have hexp_sq : (Real.exp (ω w)) ^ 2 = Real.exp (2 * ω w) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [div_pow, mul_pow, hc_sq, hexp_sq] at hsq
            have hsq_eq : (1 - ‖OnePoint.affineChart (g w)‖ ^ 2) ^ 2 =
                (‖OnePoint.affineChart (g w)‖ ^ 2 - 1) ^ 2 := by ring
            rw [hsq_eq]
            field_simp [hden_pos.ne'] at hsq ⊢; linarith
        rw [haff_inv, hder_aff, norm_inv, norm_div, norm_neg, norm_pow, div_pow, ← pow_mul]
          at hmet_w
        have hinv_norm_ne : ‖(OnePoint.invChart ∘ g) w‖ ≠ 0 := norm_ne_zero_iff.mpr hinvw
        have hinv_norm4_ne : ‖(OnePoint.invChart ∘ g) w‖ ^ 4 ≠ 0 := pow_ne_zero 4 hinv_norm_ne
        have hden_ne : (1 - (‖(OnePoint.invChart ∘ g) w‖⁻¹) ^ 2) ^ 2 ≠ 0 := by
          have hne1' : ‖(OnePoint.invChart ∘ g) w‖⁻¹ ≠ 1 := by
            have := hne1 w hwU hw_ne_inf
            rwa [haff_inv, norm_inv] at this
          intro h0
          have hsq0 : ‖(OnePoint.invChart ∘ g) w‖⁻¹ ^ 2 = 1 := by
            linarith [sq_eq_zero_iff.mp h0]
          rcases sq_eq_one_iff.mp hsq0 with h1 | h1
          · exact absurd h1 hne1'
          · linarith [inv_nonneg.mpr (norm_nonneg ((OnePoint.invChart ∘ g) w))]
        have hden1_ne : (1 - ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2 ≠ 0 := by
          have hne1' : ‖(OnePoint.invChart ∘ g) w‖ ≠ 1 := by
            have := hne1 w hwU hw_ne_inf
            rw [haff_inv, norm_inv] at this
            exact fun h1 ↦ this (by rw [h1, inv_one])
          intro h0
          have hsq0 : ‖(OnePoint.invChart ∘ g) w‖ ^ 2 = 1 := by
            linarith [sq_eq_zero_iff.mp h0]
          rcases sq_eq_one_iff.mp hsq0 with h1 | h1
          · exact absurd h1 hne1'
          · linarith [norm_nonneg ((OnePoint.invChart ∘ g) w)]
        field_simp [hinv_norm_ne, hden_ne, hden1_ne] at hmet_w ⊢
        apply mul_left_cancel₀ hinv_norm4_ne
        ring_nf at hmet_w ⊢
        linear_combination hmet_w
      have hlhs_cont :
          ContinuousWithinAt
            (fun w ↦ (4 / (1 - ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2) *
              ‖deriv (OnePoint.invChart ∘ g) w‖ ^ 2) {z}ᶜ z := by
        have hnum_cont : ContinuousAt (fun w ↦ ‖deriv (OnePoint.invChart ∘ g) w‖ ^ 2) z :=
          hinv_a.deriv.continuousAt.norm.pow 2
        have hden_cont : ContinuousAt (fun w ↦ (1 - ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2) z :=
          (continuousAt_const.sub (hinv_a.continuousAt.norm.pow 2)).pow 2
        have h0 : (OnePoint.invChart ∘ g) z = 0 := by simp [heq]
        have hden_ne : (1 - ‖(OnePoint.invChart ∘ g) z‖ ^ 2) ^ 2 ≠ 0 := by
          rw [h0]; norm_num
        exact ((continuousAt_const.div hden_cont hden_ne).mul hnum_cont).continuousWithinAt
      have hrhs_cont : ContinuousWithinAt (fun w ↦ (4 / c) * Real.exp (2 * ω w)) {z}ᶜ z := by
        have h1 : Continuous (fun x : ℝ ↦ (4 / c) * Real.exp (2 * x)) := by fun_prop
        exact (h1.continuousAt.comp (hω_cont.continuousAt (hUo.mem_nhds hz))).continuousWithinAt
      have hne_bot : NeBot (𝓝[{z}ᶜ] z) := (inferInstance : NeBot (𝓝[≠] z))
      have h0 : (OnePoint.invChart ∘ g) z = 0 := by simp [heq]
      have hlim := tendsto_nhds_unique (hlhs_cont.tendsto.congr' hev_eq) hrhs_cont.tendsto
      rw [h0] at hlim
      norm_num at hlim
      exact hlim

end HyperbolicDeveloping

/-! ### 3. Domain Dichotomy and `PSU(1,1)` Rigidity -/

section SU11Rigidity

/-- On a preconnected open domain `U ⊆ ℂ`, any hyperbolic developing map `g : ℂ → OnePoint ℂ`
takes values either entirely in the open unit disk `{|w| < 1}` or entirely in its exterior
`{|w| > 1} ∪ {∞}`. -/
theorem hyperbolicDevMap_dichotomy {ρ : ℂ → ℝ} {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hg : IsHyperbolicDevMap ρ g U) :
    (∀ z ∈ U, g z ≠ ∞ ∧ ‖OnePoint.affineChart (g z)‖ < 1) ∨
    (∀ z ∈ U, g z = ∞ ∨ 1 < ‖OnePoint.affineChart (g z)‖) := by
  let D_in : Set (OnePoint ℂ) := OnePoint.some '' ball (0 : ℂ) 1
  let D_out : Set (OnePoint ℂ) := (OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ
  have hDin_open : IsOpen D_in := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hDout_open : IsOpen D_out :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdisj : Disjoint (U ∩ g ⁻¹' D_in) (U ∩ g ⁻¹' D_out) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, w, hw, hgw⟩ ⟨_, hnout⟩
    apply hnout
    exact ⟨w, Metric.ball_subset_closedBall hw, hgw⟩
  have hcov : U ⊆ (U ∩ g ⁻¹' D_in) ∪ (U ∩ g ⁻¹' D_out) := by
    intro z hz
    cases hgz : g z with
    | infty =>
      right
      refine ⟨hz, ?_⟩
      rintro ⟨w, _, hw⟩
      exact OnePoint.coe_ne_infty w (hw.trans hgz)
    | coe w =>
      have hne1 : ‖w‖ ≠ 1 := by
        have := hg.2.1 z hz (by rw [hgz]; exact OnePoint.coe_ne_infty w)
        simpa [hgz, OnePoint.affineChart_coe] using this
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · left; exact ⟨hz, w, by simpa [Metric.mem_ball] using hlt, hgz.symm⟩
      · right
        refine ⟨hz, ?_⟩
        rintro ⟨w', hw', hww'⟩
        have heq : w' = w := OnePoint.coe_eq_coe.mp (hww'.trans hgz)
        subst heq
        simp only [Metric.mem_closedBall, dist_zero_right] at hw'
        linarith
  have hUin_open : IsOpen (U ∩ g ⁻¹' D_in) := isOpen_iff_mem_nhds.mpr fun z hz ↦
    Filter.inter_mem (hUo.mem_nhds hz.1)
      ((hg.1.1.mdifferentiableAt (hUo.mem_nhds hz.1)).continuousAt.eventually
        (hDin_open.mem_nhds hz.2))
  have hUout_open : IsOpen (U ∩ g ⁻¹' D_out) := isOpen_iff_mem_nhds.mpr fun z hz ↦
    Filter.inter_mem (hUo.mem_nhds hz.1)
      ((hg.1.1.mdifferentiableAt (hUo.mem_nhds hz.1)).continuousAt.eventually
        (hDout_open.mem_nhds hz.2))
  rcases hUc.subset_or_subset hUin_open hUout_open hdisj hcov with hin | hout
  · left
    intro z hz
    rcases (hin hz).2 with ⟨w, hw, hgw⟩
    rw [← hgw]
    refine ⟨OnePoint.coe_ne_infty w, ?_⟩
    simpa [OnePoint.affineChart_coe, Metric.mem_ball] using hw
  · right
    intro z hz
    cases hgz : g z with
    | infty => exact Or.inl rfl
    | coe w =>
      right
      have hnout := (hout hz).2
      simp only [D_out, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, Metric.mem_closedBall,
        dist_zero_right, not_exists, not_and] at hnout
      rw [OnePoint.affineChart_coe]
      by_contra hle
      push Not at hle
      exact hnout w hle hgz.symm

/-- Helper: `OnePoint.affineChart ∘ f` is `ℂ`-differentiable at `z ∈ U` whenever `f` is
`MDifferentiableOn` on open `U` and `f z ≠ ∞`. -/
private lemma differentiableAt_affineChart_comp {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {z : ℂ} (hz : z ∈ U)
    (hfz : f z ≠ ∞) :
    DifferentiableAt ℂ (OnePoint.affineChart ∘ f) z := by
  have hmd := hf.mdifferentiableAt (hUo.mem_nhds hz)
  have haff_mem := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)
  rw [OnePoint.chartAt_coe] at haff_mem
  have haff := mdifferentiableAt_of_mem_maximalAtlas haff_mem
    (by rw [OnePoint.affineChart_source]; exact hfz)
  exact mdifferentiableAt_iff_differentiableAt.mp (haff.comp z hmd)

/-- Construct a diagonal rotation `R ∈ SU(1,1)` acting on `ℂ` as `w ↦ c * w` when `‖c‖ = 1`. -/
lemma exists_su11_rotation {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ R : GL (Fin 2) ℂ, IsSU11 R ∧ ∀ w : ℂ, R • (w : OnePoint ℂ) = ((c * w : ℂ) : OnePoint ℂ) := by
  let θ : ℝ := Complex.arg c / 2
  let u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  refine ⟨su11GL u 0 (by simp [hu_norm]), isSU11_su11GL _ _ _, fun w ↦ ?_⟩
  have hsu_ne : star u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu_norm])
  have hu_star : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
    norm_num
  have hu_sq : u ^ 2 = c := by
    have h1 : u ^ 2 = Complex.exp ((Complex.arg c : ℂ) * I) := by
      dsimp only [u, θ]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h1]
    have hpol := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul] at hpol
    exact hpol
  simp only [OnePoint.smul_some_eq_ite, su11GL, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, zero_mul, add_zero,
    zero_add]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsu_ne)]
  congr 1
  calc u * w / star u = (u * w * u) / (star u * u) := by field_simp [hsu_ne]
    _ = u ^ 2 * w := by rw [mul_comm (star u) u, hu_star, div_one]; ring
    _ = c * w := by rw [hu_sq]

/-- Every `B ∈ SU(1,1)` maps `ball 0 1` into `ball 0 1` holomorphically and preserves the Poincaré
conformal metric `(4 / (1 - ‖w‖²)²) |dw|²`. -/
lemma isHyperbolicDevMap_smul_su11_unitDisc {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : IsHyperbolicDevMap ρ f U)
    (hf_in : ∀ z ∈ U, f z ≠ ∞ ∧ ‖OnePoint.affineChart (f z)‖ < 1)
    {B : GL (Fin 2) ℂ} (hB : IsSU11 B) :
    IsHyperbolicDevMap ρ (fun z ↦ B • f z) U ∧
      ∀ z ∈ U, B • f z ≠ ∞ ∧ ‖OnePoint.affineChart (B • f z)‖ < 1 := by
  let a : ℂ := B.1 0 0
  let b : ℂ := B.1 0 1
  have habC : a * star a - b * star b = 1 := by
    have hd : B.1.det = 1 := hB.1
    rw [Matrix.det_fin_two, hB.2.1, hB.2.2] at hd
    dsimp only [a, b]
    rw [hB.2.1, star_star]
    exact hd
  have hab : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 := by
    have h1 : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, ← Complex.mul_conj]
      exact habC
    exact_mod_cast h1
  have hden_ne : ∀ w : ℂ, ‖w‖ < 1 → star b * w + star a ≠ 0 := by
    intro w hw h0
    have h1 : star a = -star b * w := by linear_combination h0
    have h2 := congrArg norm h1
    rw [norm_star, norm_mul, norm_neg, norm_star] at h2
    have h3 : ‖a‖ ^ 2 = ‖b‖ ^ 2 * ‖w‖ ^ 2 := by rw [h2]; ring
    have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    have hb2 : ‖b‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖b‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hw2.le (sq_nonneg ‖b‖)
    linarith
  have hnum_lt_den : ∀ w : ℂ, ‖w‖ < 1 →
      ‖star b * w + star a‖ ^ 2 - ‖a * w + b‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
    intro w _
    have hC : ((‖star b * w + star a‖ ^ 2 - ‖a * w + b‖ ^ 2 : ℝ) : ℂ) =
        ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [Complex.star_def, map_add, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have habC' : a * (starRingEnd ℂ) a - b * (starRingEnd ℂ) b = 1 := habC
      linear_combination (1 - w * (starRingEnd ℂ) w) * habC'
    exact_mod_cast hC
  have hact : ∀ w : ℂ, ‖w‖ < 1 →
      B • (w : OnePoint ℂ) = (((a * w + b) / (star b * w + star a) : ℂ) : OnePoint ℂ) := by
    intro w hw
    simp only [OnePoint.smul_some_eq_ite]
    have hd : star b * w + star a ≠ 0 := hden_ne w hw
    have hd' : B.1 1 0 * w + B.1 1 1 ≠ 0 := by
      simpa only [a, b, hB.2.1, hB.2.2, star_star] using hd
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd')]
    congr 1; simp [a, b, hB.2.1, hB.2.2]
  have hB_in : ∀ z ∈ U, B • f z ≠ ∞ ∧ ‖OnePoint.affineChart (B • f z)‖ < 1 := by
    intro z hz
    obtain ⟨hne, hlt⟩ := hf_in z hz
    cases hfz : f z with
    | infty => exact absurd hfz hne
    | coe w =>
      rw [hfz, OnePoint.affineChart_coe] at hlt
      rw [hact w hlt, OnePoint.affineChart_coe]
      refine ⟨OnePoint.coe_ne_infty _, ?_⟩
      have hd_pos : 0 < ‖star b * w + star a‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hden_ne w hlt))
      have hdiff := hnum_lt_den w hlt
      have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      rw [norm_div]
      have hsq : (‖a * w + b‖ / ‖star b * w + star a‖) ^ 2 < 1 := by
        rw [div_pow, div_lt_one hd_pos]; linarith
      nlinarith [norm_nonneg (a * w + b), norm_nonneg (star b * w + star a)]
  have haff_holo : DifferentiableOn ℂ (OnePoint.affineChart ∘ fun z ↦ B • f z) U := by
    intro z hz
    obtain ⟨hne, hlt⟩ := hf_in z hz
    have hcont : ContinuousAt f z := (hf.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
    have had := differentiableAt_affineChart_comp hUo hf.1.1 hz hne
    have hev : (OnePoint.affineChart ∘ fun y ↦ B • f y) =ᶠ[𝓝 z]
        fun y ↦ (a * (OnePoint.affineChart ∘ f) y + b) /
          (star b * (OnePoint.affineChart ∘ f) y + star a) := by
      have hne_ev : ∀ᶠ y in 𝓝 z, f y ≠ ∞ := hcont.eventually (isOpen_ne.mem_nhds hne)
      have hlt_ev : ∀ᶠ y in 𝓝 z, ‖OnePoint.affineChart (f y)‖ < 1 :=
        had.continuousAt.norm.eventually (gt_mem_nhds hlt)
      filter_upwards [hne_ev, hlt_ev] with y hyi hylt
      cases hfy : f y with
      | infty => exact absurd hfy hyi
      | coe w =>
        rw [hfy, OnePoint.affineChart_coe] at hylt
        simp [Function.comp_apply, hfy, hact w hylt, OnePoint.affineChart_coe]
    have hquot : DifferentiableAt ℂ
        (fun y ↦ (a * (OnePoint.affineChart ∘ f) y + b) /
          (star b * (OnePoint.affineChart ∘ f) y + star a)) z :=
      ((had.const_mul a).add_const b).div ((had.const_mul (star b)).add_const (star a))
        (hden_ne _ (by simpa using hlt))
    exact (hquot.congr_of_eventuallyEq hev).differentiableWithinAt
  have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ B • f z) U := by
    intro z hz
    have hda : DifferentiableAt ℂ (OnePoint.affineChart ∘ fun y ↦ B • f y) z :=
      haff_holo.differentiableAt (hUo.mem_nhds hz)
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (w : OnePoint ℂ))
        ((OnePoint.affineChart ∘ fun u ↦ B • f u) z) :=
      (OnePoint.contMDiff_coe (𝕜 := ℂ)
        (x := (OnePoint.affineChart ∘ fun u ↦ B • f u) z)).mdifferentiableAt (by simp)
    have hev : (fun y ↦ B • f y) =ᶠ[𝓝 z]
        fun y ↦ (((OnePoint.affineChart ∘ fun u ↦ B • f u) y : ℂ) : OnePoint ℂ) := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      cases hBy : B • f y with
      | infty => exact absurd hBy (hB_in y hy).1
      | coe w => simp [Function.comp_apply, hBy, OnePoint.affineChart_coe]
    exact (hsymm.comp z (mdifferentiableAt_iff_differentiableAt.mpr hda)).congr_of_eventuallyEq
      hev |>.mdifferentiableWithinAt
  refine ⟨⟨⟨hmd, ?_, ?_⟩, fun z hz _ ↦ (hB_in z hz).2.ne,
      fun z hz _ ↦ ?_, fun z hz heq ↦ absurd heq (hB_in z hz).1⟩, hB_in⟩
  · intro z hz _
    obtain ⟨hnef, hltf⟩ := hf_in z hz
    have hcont : ContinuousAt f z := (hf.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
    have had := differentiableAt_affineChart_comp hUo hf.1.1 hz hnef
    have hev : (OnePoint.affineChart ∘ fun y ↦ B • f y) =ᶠ[𝓝 z]
        fun y ↦ (a * (OnePoint.affineChart ∘ f) y + b) /
          (star b * (OnePoint.affineChart ∘ f) y + star a) := by
      have hne_ev : ∀ᶠ y in 𝓝 z, f y ≠ ∞ := hcont.eventually (isOpen_ne.mem_nhds hnef)
      have hlt_ev : ∀ᶠ y in 𝓝 z, ‖OnePoint.affineChart (f y)‖ < 1 :=
        had.continuousAt.norm.eventually (gt_mem_nhds hltf)
      filter_upwards [hne_ev, hlt_ev] with y hyi hylt
      cases hfy : f y with
      | infty => exact absurd hfy hyi
      | coe w =>
        rw [hfy, OnePoint.affineChart_coe] at hylt
        simp [Function.comp_apply, hfy, hact w hylt, OnePoint.affineChart_coe]
    set h : ℂ → ℂ := OnePoint.affineChart ∘ f
    have hden0 : star b * h z + star a ≠ 0 := hden_ne _ (by simpa [h] using hltf)
    have hquot_der : deriv (fun y ↦ (a * h y + b) / (star b * h y + star a)) z =
        deriv h z / (star b * h z + star a) ^ 2 := by
      have hd1 := ((had.hasDerivAt.const_mul a).add_const b)
      have hd2 := ((had.hasDerivAt.const_mul (star b)).add_const (star a))
      have hdiv : deriv (fun y ↦ (a * h y + b) / (star b * h y + star a)) z =
          (a * deriv h z * (star b * h z + star a) -
            (a * h z + b) * (star b * deriv h z)) / (star b * h z + star a) ^ 2 :=
        (hd1.div hd2 hden0).deriv
      rw [hdiv]
      congr 1; linear_combination deriv h z * habC
    rw [hev.deriv_eq, hquot_der]
    exact div_ne_zero (hf.1.2.1 z hz hnef) (pow_ne_zero 2 hden0)
  · intro z hz heq; exact absurd heq (hB_in z hz).1
  · obtain ⟨hnef, hltf⟩ := hf_in z hz
    have hcont : ContinuousAt f z := (hf.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
    have had := differentiableAt_affineChart_comp hUo hf.1.1 hz hnef
    have hev : (OnePoint.affineChart ∘ fun y ↦ B • f y) =ᶠ[𝓝 z]
        fun y ↦ (a * (OnePoint.affineChart ∘ f) y + b) /
          (star b * (OnePoint.affineChart ∘ f) y + star a) := by
      have hne_ev : ∀ᶠ y in 𝓝 z, f y ≠ ∞ := hcont.eventually (isOpen_ne.mem_nhds hnef)
      have hlt_ev : ∀ᶠ y in 𝓝 z, ‖OnePoint.affineChart (f y)‖ < 1 :=
        had.continuousAt.norm.eventually (gt_mem_nhds hltf)
      filter_upwards [hne_ev, hlt_ev] with y hyi hylt
      cases hfy : f y with
      | infty => exact absurd hfy hyi
      | coe w =>
        rw [hfy, OnePoint.affineChart_coe] at hylt
        simp [Function.comp_apply, hfy, hact w hylt, OnePoint.affineChart_coe]
    set h : ℂ → ℂ := OnePoint.affineChart ∘ f
    have hden0 : star b * h z + star a ≠ 0 := hden_ne _ (by simpa [h] using hltf)
    have hquot_der : deriv (fun y ↦ (a * h y + b) / (star b * h y + star a)) z =
        deriv h z / (star b * h z + star a) ^ 2 := by
      have hd1 := ((had.hasDerivAt.const_mul a).add_const b)
      have hd2 := ((had.hasDerivAt.const_mul (star b)).add_const (star a))
      have hdiv : deriv (fun y ↦ (a * h y + b) / (star b * h y + star a)) z =
          (a * deriv h z * (star b * h z + star a) -
            (a * h z + b) * (star b * deriv h z)) / (star b * h z + star a) ^ 2 :=
        (hd1.div hd2 hden0).deriv
      rw [hdiv]
      congr 1; linear_combination deriv h z * habC
    have hval0 : OnePoint.affineChart (B • f z) = (a * h z + b) / (star b * h z + star a) :=
      hev.self_of_nhds
    have hder0 : deriv (OnePoint.affineChart ∘ fun y ↦ B • f y) z =
        deriv h z / (star b * h z + star a) ^ 2 := by
      rw [hev.deriv_eq, hquot_der]
    rw [hval0, hder0, norm_div, norm_div, norm_pow, div_pow, div_pow, ← pow_mul]
    have hhz : ‖h z‖ < 1 := hltf
    have hdiff := hnum_lt_den (h z) hhz
    have hd_pos : 0 < ‖star b * h z + star a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hden0)
    have hw_pos : 0 < 1 - ‖h z‖ ^ 2 := by nlinarith [norm_nonneg (h z)]
    have h1 : 1 - ‖a * h z + b‖ ^ 2 / ‖star b * h z + star a‖ ^ 2 =
        (1 - ‖h z‖ ^ 2) / ‖star b * h z + star a‖ ^ 2 := by
      rw [one_sub_div hd_pos.ne', div_eq_div_iff hd_pos.ne' hd_pos.ne', hdiff]
    rw [h1, div_pow]
    have hd4_ne : ‖star b * h z + star a‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hden0)
    have hw2_ne : (1 - ‖h z‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
    have hmet := hf.2.2.1 z hz hnef
    change (4 / (1 - ‖h z‖ ^ 2) ^ 2) * ‖deriv h z‖ ^ 2 = ρ z at hmet
    field_simp [hd4_ne, hw2_ne] at hmet ⊢
    rw [show (2 : ℕ) * 2 = 4 by norm_num, hmet]

/-- Inversion `swapGL : w ↦ 1/w` preserves `IsHyperbolicDevMap` and maps `{|w| > 1} ∪ {∞}` into
`{|w| < 1}`. -/
lemma isHyperbolicDevMap_smul_swapGL {ρ : ℂ → ℝ} {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : IsHyperbolicDevMap ρ g U) :
    IsHyperbolicDevMap ρ (fun z ↦ swapGL • g z) U := by
  have himm : IsMeromorphicImmersionOn (fun z ↦ swapGL • g z) U :=
    (riemannSphereSchwarzian_smul_gl hUo hg.1 swapGL).1
  refine ⟨himm, ?_, ?_, ?_⟩
  · intro z hz hne
    cases hgz : g z with
    | infty =>
      simp [hgz, swapGL_smul_infty, OnePoint.affineChart_coe]
    | coe w =>
      have hw0 : w ≠ 0 := fun h0 ↦ hne (by simp [hgz, h0, swapGL_smul_coe])
      have hne1 : ‖w‖ ≠ 1 := by
        simpa [hgz, OnePoint.affineChart_coe] using
          hg.2.1 z hz (by rw [hgz]; exact OnePoint.coe_ne_infty w)
      simp only [hgz, swapGL_smul_coe, hw0, ↓reduceIte, OnePoint.affineChart_coe, norm_inv]
      exact fun hinv1 ↦ hne1 (inv_eq_one.mp hinv1)
  · intro z hz hne
    cases hgz : g z with
    | infty =>
      have hev : (OnePoint.affineChart ∘ fun y ↦ swapGL • g y) =ᶠ[𝓝 z] OnePoint.invChart ∘ g := by
        have hca := (hg.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
        have hne0_z : g z ≠ ((0 : ℂ) : OnePoint ℂ) := by
          rw [hgz]; exact (OnePoint.coe_ne_infty 0).symm
        filter_upwards [hca.eventually (isOpen_ne.mem_nhds hne0_z)] with y hy0
        cases hgy : g y with
        | infty => simp [Function.comp_apply, hgy, swapGL_smul_infty, OnePoint.affineChart_coe,
            OnePoint.invChart_infty]
        | coe ζ =>
          have hζ0 : ζ ≠ 0 := fun h0 ↦ hy0 (by simp [hgy, h0])
          simp [Function.comp_apply, hgy, hζ0, swapGL_smul_coe, OnePoint.affineChart_coe,
            OnePoint.invChart_coe]
      rw [hev.deriv_eq]
      simp only [hgz, swapGL_smul_infty, OnePoint.affineChart_coe, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow, div_one]
      exact hg.2.2.2 z hz hgz
    | coe w =>
      have hw0 : w ≠ 0 := fun h0 ↦ hne (by simp [hgz, h0, swapGL_smul_coe])
      have hne1 : ‖w‖ ≠ 1 := by
        simpa [hgz, OnePoint.affineChart_coe] using
          hg.2.1 z hz (by rw [hgz]; exact OnePoint.coe_ne_infty w)
      have hev : (OnePoint.affineChart ∘ fun y ↦ swapGL • g y) =ᶠ[𝓝 z]
          fun y ↦ ((OnePoint.affineChart ∘ g) y)⁻¹ := by
        have hca := (hg.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
        have hnei_z : g z ≠ ∞ := by rw [hgz]; exact OnePoint.coe_ne_infty w
        have hne0_z : g z ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hgz, hw0]
        filter_upwards [hca.eventually (isOpen_ne.mem_nhds hnei_z),
          hca.eventually (isOpen_ne.mem_nhds hne0_z)] with y hyi hy0
        cases hgy : g y with
        | infty => exact absurd hgy hyi
        | coe ζ =>
          have hζ0 : ζ ≠ 0 := fun h0 ↦ hy0 (by simp [hgy, h0])
          simp [Function.comp_apply, hgy, hζ0, swapGL_smul_coe, OnePoint.affineChart_coe]
      have had := differentiableAt_affineChart_comp hUo hg.1.1 hz
        (by rw [hgz]; exact OnePoint.coe_ne_infty w)
      have hw0' : (OnePoint.affineChart ∘ g) z ≠ 0 := by
        simpa [Function.comp_apply, hgz, OnePoint.affineChart_coe] using hw0
      have hinv : deriv (fun y ↦ ((OnePoint.affineChart ∘ g) y)⁻¹) z =
          -deriv (OnePoint.affineChart ∘ g) z / (OnePoint.affineChart ∘ g) z ^ 2 :=
        (had.hasDerivAt.inv hw0').deriv
      rw [hev.deriv_eq, hinv]
      simp only [hgz, swapGL_smul_coe, hw0, ↓reduceIte, OnePoint.affineChart_coe,
        Function.comp_apply, norm_inv, norm_div, norm_neg, norm_pow, div_pow, ← pow_mul]
      have hmet := hg.2.2.1 z hz (by rw [hgz]; exact OnePoint.coe_ne_infty w)
      simp only [hgz, OnePoint.affineChart_coe] at hmet
      have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      have hw_norm4_ne : ‖w‖ ^ 4 ≠ 0 := pow_ne_zero 4 hw_norm_ne
      have hd1_ne : (1 - (‖w‖⁻¹) ^ 2) ^ 2 ≠ 0 := by
        have hinv1 : ‖w‖⁻¹ ≠ 1 := fun h1 ↦ hne1 (inv_eq_one.mp h1)
        intro h0
        have hsq0 : ‖w‖⁻¹ ^ 2 = 1 := by linarith [sq_eq_zero_iff.mp h0]
        rcases sq_eq_one_iff.mp hsq0 with h1 | h1
        · exact absurd h1 hinv1
        · linarith [inv_nonneg.mpr (norm_nonneg w)]
      have hd2_ne : (1 - ‖w‖ ^ 2) ^ 2 ≠ 0 := by
        intro h0
        have hsq0 : ‖w‖ ^ 2 = 1 := by linarith [sq_eq_zero_iff.mp h0]
        rcases sq_eq_one_iff.mp hsq0 with h1 | h1
        · exact absurd h1 hne1
        · linarith [norm_nonneg w]
      field_simp [hw_norm_ne, hd1_ne, hd2_ne] at hmet ⊢
      apply mul_left_cancel₀ hw_norm4_ne
      ring_nf at hmet ⊢
      calc ‖deriv (OnePoint.affineChart ∘ g) z‖ ^ 2 * ‖w‖ ^ 8 *
              (1 - ‖w‖ ^ 2 * 2 + ‖w‖ ^ 4)⁻¹ * 4
          = ‖w‖ ^ 8 * (‖deriv (OnePoint.affineChart ∘ g) z‖ ^ 2 *
              (1 - ‖w‖ ^ 2 * 2 + ‖w‖ ^ 4)⁻¹ * 4) := by ring
        _ = ‖w‖ ^ 8 * ρ z := by rw [hmet]
  · intro z hz heq
    cases hgz : g z with
    | infty => simp [hgz, swapGL_smul_infty] at heq
    | coe w =>
      have hw0 : w = 0 := by
        by_contra hne0; simp [hgz, hne0, swapGL_smul_coe] at heq
      have hev : (OnePoint.invChart ∘ fun y ↦ swapGL • g y) =ᶠ[𝓝 z] OnePoint.affineChart ∘ g := by
        have hca := (hg.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
        have hnei_z : g z ≠ ∞ := by rw [hgz]; exact OnePoint.coe_ne_infty w
        filter_upwards [hca.eventually (isOpen_ne.mem_nhds hnei_z)] with y hyi
        cases hgy : g y with
        | infty => exact absurd hgy hyi
        | coe ζ =>
          by_cases hζ0 : ζ = 0
          · simp [Function.comp_apply, hgy, hζ0, swapGL_smul_coe, OnePoint.invChart_infty,
              OnePoint.affineChart_coe]
          · simp [Function.comp_apply, hgy, hζ0, swapGL_smul_coe, OnePoint.invChart_coe,
              OnePoint.affineChart_coe]
      rw [hev.deriv_eq]
      have hmet := hg.2.2.1 z hz (by rw [hgz]; exact OnePoint.coe_ne_infty w)
      simpa [hgz, hw0, OnePoint.affineChart_coe] using hmet

/-- Local rigidity for holomorphic hyperbolic developing maps normalized at `z₀` by
`f z₀ = g z₀ = 0` and `f'(z₀) = g'(z₀) ≠ 0`. -/
private lemma psu11_rigidity_local {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (hf0 : f z₀ = 0) (hg0 : g z₀ = 0)
    (hd : deriv f z₀ = deriv g z₀) (hd0 : deriv g z₀ ≠ 0)
    (hmet : ∀ᶠ z in 𝓝 z₀,
      (4 / (1 - ‖f z‖ ^ 2) ^ 2) * ‖deriv f z‖ ^ 2 =
        (4 / (1 - ‖g z‖ ^ 2) ^ 2) * ‖deriv g z‖ ^ 2) :
    f =ᶠ[𝓝 z₀] g := by
  by_contra hne
  set d : ℂ → ℂ := fun z ↦ f z - g z
  have hd_an : AnalyticAt ℂ d z₀ := hf.sub hg
  have hord_ne_top : analyticOrderAt d z₀ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    exact hne (htop.mono fun z hz ↦ sub_eq_zero.mp hz)
  obtain ⟨q, hq_an, hq0, hdeq⟩ := hd_an.analyticOrderAt_ne_top.mp hord_ne_top
  set n : ℕ := analyticOrderNatAt d z₀
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with hn0 | hn1
    · have := hdeq.self_of_nhds
      simp [d, hf0, hg0, hn0] at this
      exact hq0 this.symm
    · have hder_d : deriv d z₀ = q z₀ := by
        have h1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) * q z) (1 * q z₀ + (z₀ - z₀) * deriv q z₀) z₀ :=
          ((hasDerivAt_id z₀).sub_const z₀).mul hq_an.differentiableAt.hasDerivAt
        have hdeq1 : d =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) * q z :=
          hdeq.mono fun z hz ↦ by simpa [hn1, smul_eq_mul] using hz
        rw [hdeq1.deriv_eq, h1.deriv]; simp
      have hder0 : deriv d z₀ = 0 := by
        have hsub : HasDerivAt d (deriv f z₀ - deriv g z₀) z₀ :=
          hf.differentiableAt.hasDerivAt.sub hg.differentiableAt.hasDerivAt
        rw [hsub.deriv, hd, sub_self]
      exact hq0 (hder_d.symm.trans hder0)
  set a : ℂ := deriv g z₀
  set c : ℂ := q z₀ / a
  have hc0 : c ≠ 0 := div_ne_zero hq0 hd0
  set m : ℕ := n - 1
  have hm_pos : 0 < m := by omega
  have hm_add : m + 1 = n := by omega
  set φ : ℝ := -Complex.arg c / (m : ℝ)
  set ζ : ℂ := Complex.exp ((φ : ℂ) * I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hcζ : c * ζ ^ m = (‖c‖ : ℂ) := by
    have hpow : ζ ^ m = Complex.exp ((-(Complex.arg c : ℂ)) * I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      simp only [φ]; push_cast; field_simp [hmC]
    rw [hpow]
    have hpolar := Complex.norm_mul_exp_arg_mul_I c
    calc c * Complex.exp (-(Complex.arg c : ℂ) * I)
        = (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * I) *
            Complex.exp (-(Complex.arg c : ℂ) * I) := by rw [hpolar]
      _ = (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * I + -(Complex.arg c : ℂ) * I) := by
          rw [mul_assoc, ← Complex.exp_add]
      _ = (‖c‖ : ℂ) := by simp
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * ζ
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have h0 : ContinuousAt γ 0 := by fun_prop
    simpa [γ] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hdg_cont : ContinuousAt (deriv g) z₀ := hg.deriv.continuousAt
  have hf_lt1 : ∀ᶠ z in 𝓝 z₀, ‖f z‖ < 1 :=
    hf.continuousAt.norm.eventually (gt_mem_nhds (by simp [hf0]))
  have hg_lt1 : ∀ᶠ z in 𝓝 z₀, ‖g z‖ < 1 :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (by simp [hg0]))
  have hRatio_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((deriv d (γ t) / deriv g (γ t)).re) / t ^ m ≤
        (|‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2| / (1 - ‖g (γ t)‖ ^ 2)) / t ^ m := by
    filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hmet,
      hγ_tend.eventually (hdg_cont.eventually_ne hd0),
      hγ_tend.eventually hf.eventually_analyticAt,
      hγ_tend.eventually hg.eventually_analyticAt,
      hγ_tend.eventually hf_lt1, hγ_tend.eventually hg_lt1] with t ht hmt hdg hft hgt hflt hglt
    have ht_pos : 0 < t := ht
    have htm_pos : 0 < t ^ m := pow_pos ht_pos m
    refine div_le_div_of_nonneg_right ?_ htm_pos.le
    have hf1_pos : 0 < 1 - ‖f (γ t)‖ ^ 2 := by nlinarith [norm_nonneg (f (γ t))]
    have hg1_pos : 0 < 1 - ‖g (γ t)‖ ^ 2 := by nlinarith [norm_nonneg (g (γ t))]
    have hsq_eq : (‖deriv f (γ t)‖ / (1 - ‖f (γ t)‖ ^ 2)) ^ 2 =
        (‖deriv g (γ t)‖ / (1 - ‖g (γ t)‖ ^ 2)) ^ 2 := by
      rw [div_pow, div_pow]
      calc ‖deriv f (γ t)‖ ^ 2 / (1 - ‖f (γ t)‖ ^ 2) ^ 2
          = (1 / 4) * ((4 / (1 - ‖f (γ t)‖ ^ 2) ^ 2) * ‖deriv f (γ t)‖ ^ 2) := by ring
        _ = (1 / 4) * ((4 / (1 - ‖g (γ t)‖ ^ 2) ^ 2) * ‖deriv g (γ t)‖ ^ 2) := by rw [hmt]
        _ = ‖deriv g (γ t)‖ ^ 2 / (1 - ‖g (γ t)‖ ^ 2) ^ 2 := by ring
    have hlin : ‖deriv f (γ t)‖ / (1 - ‖f (γ t)‖ ^ 2) =
        ‖deriv g (γ t)‖ / (1 - ‖g (γ t)‖ ^ 2) := by
      have h1 : 0 ≤ ‖deriv f (γ t)‖ / (1 - ‖f (γ t)‖ ^ 2) := by positivity
      have h2 : 0 ≤ ‖deriv g (γ t)‖ / (1 - ‖g (γ t)‖ ^ 2) := by positivity
      nlinarith [sq_nonneg (‖deriv f (γ t)‖ / (1 - ‖f (γ t)‖ ^ 2) -
        ‖deriv g (γ t)‖ / (1 - ‖g (γ t)‖ ^ 2))]
    have hdiv : ‖deriv f (γ t) / deriv g (γ t)‖ =
        (1 - ‖f (γ t)‖ ^ 2) / (1 - ‖g (γ t)‖ ^ 2) := by
      rw [norm_div]
      have hdg_pos : 0 < ‖deriv g (γ t)‖ := norm_pos_iff.mpr hdg
      rw [div_eq_div_iff hdg_pos.ne' hg1_pos.ne']
      have hlin' := (div_eq_div_iff hf1_pos.ne' hg1_pos.ne').mp hlin
      linarith
    have hsub_der : deriv d (γ t) = deriv f (γ t) - deriv g (γ t) :=
      (hft.differentiableAt.hasDerivAt.sub hgt.differentiableAt.hasDerivAt).deriv
    have hre_le : (deriv d (γ t) / deriv g (γ t)).re ≤ ‖deriv f (γ t) / deriv g (γ t)‖ - 1 := by
      have h1 : deriv f (γ t) / deriv g (γ t) = 1 + deriv d (γ t) / deriv g (γ t) := by
        rw [hsub_der]; field_simp [hdg]; ring
      have h2 : (deriv f (γ t) / deriv g (γ t)).re ≤ ‖deriv f (γ t) / deriv g (γ t)‖ :=
        Complex.re_le_norm _
      have h3 : (deriv f (γ t) / deriv g (γ t)).re = 1 + (deriv d (γ t) / deriv g (γ t)).re := by
        rw [h1, Complex.add_re, Complex.one_re]
      linarith
    have hrhs : ‖deriv f (γ t) / deriv g (γ t)‖ - 1 ≤
        |‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2| / (1 - ‖g (γ t)‖ ^ 2) := by
      rw [hdiv]
      have hsub_eq : (1 - ‖f (γ t)‖ ^ 2) / (1 - ‖g (γ t)‖ ^ 2) - 1 =
          (‖g (γ t)‖ ^ 2 - ‖f (γ t)‖ ^ 2) / (1 - ‖g (γ t)‖ ^ 2) := by
        field_simp [hg1_pos.ne']; ring
      rw [hsub_eq]
      refine div_le_div_of_nonneg_right ?_ hg1_pos.le
      calc ‖g (γ t)‖ ^ 2 - ‖f (γ t)‖ ^ 2
          ≤ |‖g (γ t)‖ ^ 2 - ‖f (γ t)‖ ^ 2| := le_abs_self _
        _ = |‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2| := abs_sub_comm _ _
    linarith [hre_le, hrhs]
  have hLHS : Tendsto (fun t : ℝ ↦ ((deriv d (γ t) / deriv g (γ t)).re) / t ^ m)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) * ‖c‖)) := by
    have hder_eq : ∀ᶠ z in 𝓝 z₀,
        deriv d z = (n : ℂ) * (z - z₀) ^ m * q z + (z - z₀) ^ n * deriv q z := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr hdeq, hq_an.eventually_analyticAt]
        with z hz hqz
      rw [hz.deriv_eq]
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ n) ((n : ℂ) * (z - z₀) ^ m) z := by
        have hp := ((hasDerivAt_id z).sub_const z₀).pow n
        have hfun : ((fun x : ℂ ↦ id x - z₀) ^ n) = fun w : ℂ ↦ (w - z₀) ^ n := rfl
        rw [hfun] at hp
        simpa [m] using hp
      have h2 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ n * q w)
          ((n : ℂ) * (z - z₀) ^ m * q z + (z - z₀) ^ n * deriv q z) z :=
        h1.mul hqz.differentiableAt.hasDerivAt
      have heq_f : (fun w : ℂ ↦ (w - z₀) ^ n • q w) = fun w ↦ (w - z₀) ^ n * q w :=
        funext fun _ ↦ smul_eq_mul _ _
      rw [heq_f, h2.deriv]
    have hC_lim : Tendsto (fun t : ℝ ↦ (deriv d (γ t) / deriv g (γ t)) / (t : ℂ) ^ m)
        (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℝ) * ‖c‖ : ℝ) : ℂ)) := by
      have hnum_lim : Tendsto (fun t : ℝ ↦
          ((n : ℂ) * ζ ^ m * q (γ t) + (t : ℂ) * ζ ^ n * deriv q (γ t)) / deriv g (γ t))
          (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℂ) * ζ ^ m * q z₀ + 0) / deriv g z₀)) := by
        have hq_t : Tendsto (fun t : ℝ ↦ q (γ t)) (𝓝[>] 0) (𝓝 (q z₀)) :=
          hq_an.continuousAt.tendsto.comp hγ_tend
        have hdq_t : Tendsto (fun t : ℝ ↦ deriv q (γ t)) (𝓝[>] 0) (𝓝 (deriv q z₀)) :=
          hq_an.deriv.continuousAt.tendsto.comp hγ_tend
        have hdg_t : Tendsto (fun t : ℝ ↦ deriv g (γ t)) (𝓝[>] 0) (𝓝 (deriv g z₀)) :=
          hdg_cont.tendsto.comp hγ_tend
        have ht_t : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        refine ((tendsto_const_nhds.mul hq_t).add ?_).div hdg_t hd0
        simpa using (ht_t.mul tendsto_const_nhds).mul hdq_t
      have hval : ((n : ℂ) * ζ ^ m * q z₀ + 0) / deriv g z₀ = (((n : ℝ) * ‖c‖ : ℝ) : ℂ) := by
        rw [add_zero, show ((n : ℂ) * ζ ^ m * q z₀) / deriv g z₀ =
          (n : ℂ) * (c * ζ ^ m) by simp only [c, a]; ring, hcζ]
        push_cast; ring
      rw [hval] at hnum_lim
      refine hnum_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hder_eq] with t ht hdt
      have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
      have hsub : γ t - z₀ = (t : ℂ) * ζ := by simp [γ]
      rw [hdt, hsub, mul_pow, mul_pow, ← hm_add, pow_succ]
      field_simp [ht_ne]; ring
    have hre := (Complex.continuous_re.tendsto _).comp hC_lim
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_apply]
    rw [show (t : ℂ) ^ m = ((t ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  have hRHS : Tendsto (fun t : ℝ ↦
      (|‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2| / (1 - ‖g (γ t)‖ ^ 2)) / t ^ m)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hd_lim : Tendsto (fun t : ℝ ↦ ‖d (γ t)‖ / t ^ m) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t * ‖q (γ t)‖) (𝓝[>] 0) (𝓝 (0 * ‖q z₀‖)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul
          ((continuous_norm.tendsto _).comp (hq_an.continuousAt.tendsto.comp hγ_tend))
      rw [zero_mul] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hdeq] with t ht hdt
      have ht_pos : 0 < t := ht
      have hsub : γ t - z₀ = (t : ℂ) * ζ := by simp [γ]
      rw [hdt, hsub, smul_eq_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, hζ_norm, mul_one, ← hm_add, pow_succ]
      have htm_ne : t ^ m ≠ 0 := (pow_pos ht_pos m).ne'
      field_simp [htm_ne]
    have hsum_lim : Tendsto (fun t : ℝ ↦ (‖f (γ t)‖ + ‖g (γ t)‖) / (1 - ‖g (γ t)‖ ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hf_t : Tendsto (fun t : ℝ ↦ ‖f (γ t)‖) (𝓝[>] 0) (𝓝 ‖f z₀‖) :=
        (continuous_norm.tendsto _).comp (hf.continuousAt.tendsto.comp hγ_tend)
      have hg_t : Tendsto (fun t : ℝ ↦ ‖g (γ t)‖) (𝓝[>] 0) (𝓝 ‖g z₀‖) :=
        (continuous_norm.tendsto _).comp (hg.continuousAt.tendsto.comp hγ_tend)
      have hden_ne : (1 : ℝ) - ‖g z₀‖ ^ 2 ≠ 0 := by simp [hg0]
      have hdiv : Tendsto (fun t : ℝ ↦ (‖f (γ t)‖ + ‖g (γ t)‖) / (1 - ‖g (γ t)‖ ^ 2))
          (𝓝[>] 0) (𝓝 ((‖f z₀‖ + ‖g z₀‖) / (1 - ‖g z₀‖ ^ 2))) :=
        Tendsto.div (hf_t.add hg_t) (tendsto_const_nhds.sub (hg_t.pow 2)) hden_ne
      simpa [hf0, hg0] using hdiv
    have hprod : Tendsto (fun t : ℝ ↦
        (‖d (γ t)‖ / t ^ m) * ((‖f (γ t)‖ + ‖g (γ t)‖) / (1 - ‖g (γ t)‖ ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by simpa using hd_lim.mul hsum_lim
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hg_lt1] with t ht hglt
    have ht_pos : 0 < t := ht
    have htm_pos : 0 < t ^ m := pow_pos ht_pos m
    have hden_pos : 0 < 1 - ‖g (γ t)‖ ^ 2 := by nlinarith [norm_nonneg (g (γ t))]
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos htm_pos, abs_of_pos hden_pos, abs_abs,
      show ‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2 = (‖f (γ t)‖ - ‖g (γ t)‖) * (‖f (γ t)‖ + ‖g (γ t)‖) by
        ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have htri : |‖f (γ t)‖ - ‖g (γ t)‖| ≤ ‖d (γ t)‖ := abs_norm_sub_norm_le (f (γ t)) (g (γ t))
    calc |‖f (γ t)‖ - ‖g (γ t)‖| * (‖f (γ t)‖ + ‖g (γ t)‖) / (1 - ‖g (γ t)‖ ^ 2) / t ^ m
        ≤ ‖d (γ t)‖ * (‖f (γ t)‖ + ‖g (γ t)‖) / (1 - ‖g (γ t)‖ ^ 2) / t ^ m := by gcongr
      _ = ‖d (γ t)‖ / t ^ m * ((‖f (γ t)‖ + ‖g (γ t)‖) / (1 - ‖g (γ t)‖ ^ 2)) := by ring
  have hle : (n : ℝ) * ‖c‖ ≤ 0 := le_of_tendsto_of_tendsto hLHS hRHS hRatio_ev
  have hpos : 0 < (n : ℝ) * ‖c‖ :=
    mul_pos (by exact_mod_cast (show 0 < n by omega)) (norm_pos_iff.mpr hc0)
  linarith

/-- Global `PSU(1,1)` rigidity on the unit disk: if `f, g : ℂ → OnePoint ℂ` are hyperbolic
developing maps for the same density `ρ` on a preconnected open set `U` and both map `U`
into `{|w| < 1}`, then `g z = B • f z` for some `B ∈ SU(1,1)`. -/
theorem psu11_rigidity_unitDisc {ρ : ℂ → ℝ} {f g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUne : U.Nonempty)
    (hf : IsHyperbolicDevMap ρ f U) (hg : IsHyperbolicDevMap ρ g U)
    (hf_in : ∀ z ∈ U, f z ≠ ∞ ∧ ‖OnePoint.affineChart (f z)‖ < 1)
    (hg_in : ∀ z ∈ U, g z ≠ ∞ ∧ ‖OnePoint.affineChart (g z)‖ < 1) :
    ∃ B : GL (Fin 2) ℂ, IsSU11 B ∧ ∀ z ∈ U, g z = B • f z := by
  obtain ⟨z₀, hz₀⟩ := hUne
  let U₁ : GL (Fin 2) ℂ := su11MoveToZero (hf_in z₀ hz₀).2
  let U₂ : GL (Fin 2) ℂ := su11MoveToZero (hg_in z₀ hz₀).2
  have hU₁ : IsSU11 U₁ := isSU11_su11MoveToZero _
  have hU₂ : IsSU11 U₂ := isSU11_su11MoveToZero _
  set f₁ : ℂ → OnePoint ℂ := fun z ↦ U₁ • f z
  set g₁ : ℂ → OnePoint ℂ := fun z ↦ U₂ • g z
  obtain ⟨hf₁, hf₁_in⟩ := isHyperbolicDevMap_smul_su11_unitDisc hUo hf hf_in hU₁
  obtain ⟨hg₁, hg₁_in⟩ := isHyperbolicDevMap_smul_su11_unitDisc hUo hg hg_in hU₂
  have hf₁_0 : f₁ z₀ = ((0 : ℂ) : OnePoint ℂ) := by
    cases hfz : f z₀ with
    | infty => exact absurd hfz (hf_in z₀ hz₀).1
    | coe w =>
      have hw : ‖w‖ < 1 := by simpa [hfz, OnePoint.affineChart_coe] using (hf_in z₀ hz₀).2
      simp only [f₁, hfz, U₁, su11MoveToZero_smul_coe hw w hw, OnePoint.affineChart_coe, sub_self,
        zero_div]
  have hg₁_0 : g₁ z₀ = ((0 : ℂ) : OnePoint ℂ) := by
    cases hgz : g z₀ with
    | infty => exact absurd hgz (hg_in z₀ hz₀).1
    | coe w =>
      have hw : ‖w‖ < 1 := by simpa [hgz, OnePoint.affineChart_coe] using (hg_in z₀ hz₀).2
      simp only [g₁, hgz, U₂, su11MoveToZero_smul_coe hw w hw, OnePoint.affineChart_coe, sub_self,
        zero_div]
  have hnorm_eq : ‖deriv (OnePoint.affineChart ∘ f₁) z₀‖ =
      ‖deriv (OnePoint.affineChart ∘ g₁) z₀‖ := by
    have h1 := hf₁.2.2.1 z₀ hz₀ (hf₁_in z₀ hz₀).1
    have h2 := hg₁.2.2.1 z₀ hz₀ (hg₁_in z₀ hz₀).1
    change (4 / (1 - ‖OnePoint.affineChart (f₁ z₀)‖ ^ 2) ^ 2) *
      ‖deriv (OnePoint.affineChart ∘ f₁) z₀‖ ^ 2 = ρ z₀ at h1
    change (4 / (1 - ‖OnePoint.affineChart (g₁ z₀)‖ ^ 2) ^ 2) *
      ‖deriv (OnePoint.affineChart ∘ g₁) z₀‖ ^ 2 = ρ z₀ at h2
    rw [hf₁_0, OnePoint.affineChart_coe] at h1
    rw [hg₁_0, OnePoint.affineChart_coe] at h2
    norm_num at h1 h2
    have hsq : ‖deriv (OnePoint.affineChart ∘ f₁) z₀‖ ^ 2 =
        ‖deriv (OnePoint.affineChart ∘ g₁) z₀‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (deriv (OnePoint.affineChart ∘ f₁) z₀),
      norm_nonneg (deriv (OnePoint.affineChart ∘ g₁) z₀),
      sq_nonneg (‖deriv (OnePoint.affineChart ∘ f₁) z₀‖ -
        ‖deriv (OnePoint.affineChart ∘ g₁) z₀‖)]
  have hdf₁_ne : deriv (OnePoint.affineChart ∘ f₁) z₀ ≠ 0 :=
    hf₁.1.2.1 z₀ hz₀ (hf₁_in z₀ hz₀).1
  have hdg₁_ne : deriv (OnePoint.affineChart ∘ g₁) z₀ ≠ 0 :=
    hg₁.1.2.1 z₀ hz₀ (hg₁_in z₀ hz₀).1
  set c : ℂ := deriv (OnePoint.affineChart ∘ g₁) z₀ / deriv (OnePoint.affineChart ∘ f₁) z₀
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hdg₁_ne)]
  obtain ⟨R, hR, hRact⟩ := exists_su11_rotation hc_norm
  set f₂ : ℂ → OnePoint ℂ := fun z ↦ R • f₁ z
  obtain ⟨hf₂, hf₂_in⟩ := isHyperbolicDevMap_smul_su11_unitDisc hUo hf₁ hf₁_in hR
  have hf₂_0 : f₂ z₀ = ((0 : ℂ) : OnePoint ℂ) := by
    change R • f₁ z₀ = _; rw [hf₁_0, hRact, mul_zero]
  have hf₂_aff_ev : (OnePoint.affineChart ∘ f₂) =ᶠ[𝓝 z₀]
      fun z ↦ c * (OnePoint.affineChart ∘ f₁) z := by
    filter_upwards [hUo.mem_nhds hz₀] with z hz
    cases hfz : f₁ z with
    | infty => exact absurd hfz (hf₁_in z hz).1
    | coe w => simp [Function.comp_apply, f₂, hfz, hRact, OnePoint.affineChart_coe]
  have hdf₂_eq : deriv (OnePoint.affineChart ∘ f₂) z₀ = deriv (OnePoint.affineChart ∘ g₁) z₀ := by
    have hd1 : DifferentiableAt ℂ (OnePoint.affineChart ∘ f₁) z₀ :=
      differentiableAt_affineChart_comp hUo hf₁.1.1 hz₀ (hf₁_in z₀ hz₀).1
    rw [hf₂_aff_ev.deriv_eq, (hd1.hasDerivAt.const_mul c).deriv]
    simp only [c]; field_simp [hdf₁_ne]
  have hf₂_diff : DifferentiableOn ℂ (OnePoint.affineChart ∘ f₂) U := fun z hz ↦
    (differentiableAt_affineChart_comp hUo hf₂.1.1 hz (hf₂_in z hz).1).differentiableWithinAt
  have hg₁_diff : DifferentiableOn ℂ (OnePoint.affineChart ∘ g₁) U := fun z hz ↦
    (differentiableAt_affineChart_comp hUo hg₁.1.1 hz (hg₁_in z hz).1).differentiableWithinAt
  have hmet_ev : ∀ᶠ z in 𝓝 z₀,
      (4 / (1 - ‖(OnePoint.affineChart ∘ f₂) z‖ ^ 2) ^ 2) *
        ‖deriv (OnePoint.affineChart ∘ f₂) z‖ ^ 2 =
      (4 / (1 - ‖(OnePoint.affineChart ∘ g₁) z‖ ^ 2) ^ 2) *
        ‖deriv (OnePoint.affineChart ∘ g₁) z‖ ^ 2 := by
    filter_upwards [hUo.mem_nhds hz₀] with z hz
    rw [Function.comp_apply, Function.comp_apply,
      hf₂.2.2.1 z hz (hf₂_in z hz).1, hg₁.2.2.1 z hz (hg₁_in z hz).1]
  have heq_aff_ev : (OnePoint.affineChart ∘ f₂) =ᶠ[𝓝 z₀] (OnePoint.affineChart ∘ g₁) :=
    psu11_rigidity_local (hf₂_diff.analyticAt (hUo.mem_nhds hz₀))
      (hg₁_diff.analyticAt (hUo.mem_nhds hz₀))
      (by simp [hf₂_0, OnePoint.affineChart_coe]) (by simp [hg₁_0, OnePoint.affineChart_coe])
      hdf₂_eq hdg₁_ne hmet_ev
  have heq_aff_on : EqOn (OnePoint.affineChart ∘ f₂) (OnePoint.affineChart ∘ g₁) U :=
    (hf₂_diff.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hg₁_diff.analyticOnNhd hUo) hUc hz₀ heq_aff_ev
  refine ⟨U₂⁻¹ * R * U₁, isSU11_mul (isSU11_mul (isSU11_inv hU₂) hR) hU₁, fun z hz ↦ ?_⟩
  have h1 : OnePoint.affineChart (f₂ z) = OnePoint.affineChart (g₁ z) := heq_aff_on hz
  have hfg_eq : f₂ z = g₁ z := by
    cases hf2z : f₂ z with
    | infty => exact absurd hf2z (hf₂_in z hz).1
    | coe w₁ =>
      cases hg1z : g₁ z with
      | infty => exact absurd hg1z (hg₁_in z hz).1
      | coe w₂ =>
        rw [hf2z, hg1z, OnePoint.affineChart_coe, OnePoint.affineChart_coe] at h1
        rw [h1]
  have h2 : U₂ • g z = (R * U₁) • f z := by simpa [f₂, f₁, g₁, mul_smul] using hfg_eq.symm
  calc g z = U₂⁻¹ • (U₂ • g z) := by rw [inv_smul_smul]
    _ = U₂⁻¹ • ((R * U₁) • f z) := by rw [h2]
    _ = (U₂⁻¹ * R * U₁) • f z := by simp [mul_smul, mul_assoc]

/-- Conjugating an `SU(1,1)` matrix by `swapGL` yields another `SU(1,1)` matrix. -/
lemma swapGL_conj_su11 {B : GL (Fin 2) ℂ} (hB : IsSU11 B) : IsSU11 (swapGL * B * swapGL) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.det_mul, swapGL,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hB.1]
    norm_num
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, swapGL,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, hB.2.1, hB.2.2, star_star, zero_mul, one_mul, mul_zero,
      mul_one, add_zero, zero_add]
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, swapGL,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, hB.2.1, hB.2.2, star_star, zero_mul, one_mul, mul_zero,
      mul_one, add_zero, zero_add]

/-- Global `PSU(1,1)` rigidity on `ℂ̂ \ 𝕊¹`: on a preconnected open set `U ⊆ ℂ`, any two hyperbolic
developing maps `g₁, g₂` for the same density `ρ` are related either by `g₂ = B • g₁`
(when they map into the same component of `ℂ̂ \ 𝕊¹`) or by `g₂ = (swapGL * B) • g₁` (when they
map into opposite components), for some `B ∈ SU(1,1)`. -/
theorem psu11_rigidity_onePoint {ρ : ℂ → ℝ} {g₁ g₂ : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUne : U.Nonempty)
    (hg₁ : IsHyperbolicDevMap ρ g₁ U) (hg₂ : IsHyperbolicDevMap ρ g₂ U) :
    (∃ B : GL (Fin 2) ℂ, IsSU11 B ∧ ∀ z ∈ U, g₂ z = B • g₁ z) ∨
    (∃ B : GL (Fin 2) ℂ, IsSU11 B ∧ ∀ z ∈ U, g₂ z = (swapGL * B) • g₁ z) := by
  have hswap_in : ∀ {g : ℂ → OnePoint ℂ},
      (∀ z ∈ U, g z = ∞ ∨ 1 < ‖OnePoint.affineChart (g z)‖) →
      ∀ z ∈ U, swapGL • g z ≠ ∞ ∧ ‖OnePoint.affineChart (swapGL • g z)‖ < 1 := by
    intro g hg_out z hz
    rcases hg_out z hz with heq | hgt
    · simp [heq, swapGL_smul_infty, OnePoint.affineChart_coe]
    · cases hgz : g z with
      | infty => simp [swapGL_smul_infty, OnePoint.affineChart_coe]
      | coe w =>
        rw [hgz, OnePoint.affineChart_coe] at hgt
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        simp only [swapGL_smul_coe, hw0, ↓reduceIte, OnePoint.affineChart_coe, norm_inv]
        exact ⟨OnePoint.coe_ne_infty _, inv_lt_one_of_one_lt₀ hgt⟩
  rcases hyperbolicDevMap_dichotomy hUo hUc hg₁ with h1_in | h1_out <;>
    rcases hyperbolicDevMap_dichotomy hUo hUc hg₂ with h2_in | h2_out
  · left
    exact psu11_rigidity_unitDisc hUo hUc hUne hg₁ hg₂ h1_in h2_in
  · right
    obtain ⟨B, hB, hact⟩ := psu11_rigidity_unitDisc hUo hUc hUne hg₁
      (isHyperbolicDevMap_smul_swapGL hUo hg₂) h1_in (hswap_in h2_out)
    refine ⟨B, hB, fun z hz ↦ ?_⟩
    calc g₂ z = swapGL • (swapGL • g₂ z) := (swapGL_smul_swapGL (g₂ z)).symm
      _ = swapGL • (B • g₁ z) := by rw [hact z hz]
      _ = (swapGL * B) • g₁ z := by simp [mul_smul]
  · right
    obtain ⟨B, hB, hact⟩ := psu11_rigidity_unitDisc hUo hUc hUne
      (isHyperbolicDevMap_smul_swapGL hUo hg₁) hg₂ (hswap_in h1_out) h2_in
    refine ⟨swapGL * B * swapGL, swapGL_conj_su11 hB, fun z hz ↦ ?_⟩
    calc g₂ z = B • (swapGL • g₁ z) := hact z hz
      _ = swapGL • (swapGL • (B • (swapGL • g₁ z))) := (swapGL_smul_swapGL _).symm
      _ = (swapGL * (swapGL * B * swapGL)) • g₁ z := by simp [mul_smul, mul_assoc]
  · left
    obtain ⟨B, hB, hact⟩ := psu11_rigidity_unitDisc hUo hUc hUne
      (isHyperbolicDevMap_smul_swapGL hUo hg₁) (isHyperbolicDevMap_smul_swapGL hUo hg₂)
      (hswap_in h1_out) (hswap_in h2_out)
    refine ⟨swapGL * B * swapGL, swapGL_conj_su11 hB, fun z hz ↦ ?_⟩
    calc g₂ z = swapGL • (swapGL • g₂ z) := (swapGL_smul_swapGL (g₂ z)).symm
      _ = swapGL • (B • (swapGL • g₁ z)) := by rw [hact z hz]
      _ = (swapGL * B * swapGL) • g₁ z := by simp [mul_smul, mul_assoc]

end SU11Rigidity

end Papers.arxiv_2603_17727
