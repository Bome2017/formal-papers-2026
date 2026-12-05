module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.SpecialFunctions.TripleBesselEvaluation
public import Papers.arxiv_2604_28114.FormalTwist
public import Papers.arxiv_2604_28114.LInfinityBV

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Gaussian Non-Vacuity, Smeared Plane-Wave Vertices, and Cylindrical BV Amplitudes

Formalization of the smeared plane-wave and cylindrical harmonic BV interaction vertices,
two-point factors, Hankel-Bessel duality, and non-vacuity witnesses for `arXiv:2604.28114v1`,
using standard Lean axioms:

1. **Gaussian non-vacuity and triple-product positivity** (`schwartzGaussian4`,
   `starProd_three_integral_eq`, `nonvacuity_bv_gaussian`).
2. **Smeared plane-wave cubic vertex** (`stdSintSmeared`, `\label{VerteksPl}`, `\label{VPlCyclic}`)
   and two-point function (`stdG2Smeared`, `\label{C2Pl}`).
3. **Cylindrical pairing** (`hankelTransform_neg_order_hankelTransform_eq`, `\label{2Bessel}`,
   `cylPairing_mode_factorization`, `\label{eq:cylpairing}`), triple-Bessel vertex `V_R`
   (`cylTripleBessel`, `cylVertexCoeff`, `\label{VertexCyl}`, `\label{Besself}`,
   `\label{VertexCylSymmetries}`), and `C₂` (`cylC2Factor`, `\label{C2Cyl}`).
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set Topology
open scoped Real InnerProductSpace SchwartzMap LineDeriv BigOperators FourierTransform

namespace Papers.arxiv_2604_28114

/-! ### 1. Gaussian non-vacuity and triple-product positivity -/

/-- Unit-width real Schwartz Gaussian `x ↦ exp(-‖x‖²)` on `Minkowski4`. -/
def schwartzGaussian4 : 𝓢(Minkowski4, ℂ) :=
  SchwartzMap.gaussian (V := Minkowski4) (b := (1 : ℂ)) (by norm_num)

@[simp] theorem schwartzGaussian4_apply (x : Minkowski4) :
    schwartzGaussian4 x = Complex.exp (-(‖x‖ ^ 2 : ℝ)) := by
  simp [schwartzGaussian4, SchwartzMap.gaussian_apply]

/-- Integrability of `x ↦ exp(-b * ‖x‖²)` on `Minkowski4` for `0 < b`. -/
theorem integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Minkowski4 ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  refine (SchwartzMap.gaussian (V := Minkowski4) (b := (b : ℂ))
    (by simpa using hb)).integrable.re.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [SchwartzMap.gaussian_apply,
    show -(b : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]; rfl

/-- Minkowski Fourier transform of the unit Gaussian `schwartzGaussian4`. -/
theorem minkFourierCLM_schwartzGaussian4 (k : Minkowski4) :
    minkFourierCLM schwartzGaussian4 k =
      ((Real.pi ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖k‖ ^ 2) : ℝ) : ℂ) := by
  rw [minkFourierCLM_def]
  change (FourierTransformInv.fourierInv (SchwartzMap.gaussian (V := Minkowski4)
    (b := (1 : ℂ)) (by norm_num))) ((2 * Real.pi)⁻¹ • minkMetricOp k) = _
  rw [SchwartzMap.fourierInv_gaussian, finrank_euclideanSpace_fin]
  have hnorm : ‖(2 * Real.pi)⁻¹ • minkMetricOp k‖ ^ 2 = ‖k‖ ^ 2 / (4 * Real.pi ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_minkMetricOp, mul_pow, inv_pow]; ring
  rw [show ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_one, div_one,
    show -((Real.pi : ℂ) ^ 2) * (‖(2 * Real.pi)⁻¹ • minkMetricOp k‖ : ℂ) ^ 2 =
      ((-(1 / 4 : ℝ) * ‖k‖ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_pow (‖_‖), hnorm]; push_cast; field_simp [Real.pi_ne_zero],
    ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- Strict positivity of the integral of a pointwise positive integrable real function. -/
theorem integral_re_pos_of_pos {f : Minkowski4 → ℝ}
    (hf_int : Integrable f) (hf_pos : ∀ x, 0 < f x) : 0 < ∫ x, f x :=
  (MeasureTheory.integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x).le) hf_int).mpr (by
    rw [show Function.support f = Set.univ from
      Set.eq_univ_iff_forall.mpr fun x ↦ (hf_pos x).ne']
    exact IsOpen.measure_pos volume isOpen_univ Set.univ_nonempty)

/-- Momentum-space formula for the triple star-product integral
`∫ (f ⋆ g) ⋆ h = (2π)⁻⁸ ∫ k₁ k₂ f̂(k₁) ĝ(k₂) ĥ(-(k₁ +_⋆ k₂))`. -/
theorem starProd_three_integral_eq (lam : ℝ) (f g h : 𝓢(Minkowski4, ℂ)) :
    ∫ x, starProd lam (starProd lam f g) h x = ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
      ∫ k₁, ∫ k₂, minkFourierCLM f k₁ * minkFourierCLM g k₂ *
        minkFourierCLM h (-(starAdd lam k₁ k₂)) := by
  let ψ₁ := minkFourierCLM f; let ψ₂ := minkFourierCLM g; let ψ₃ := minkFourierCLM h
  rw [← minkFourierCLM_apply_zero (starProd lam (starProd lam f g) h), minkFourierCLM_starProd,
    starFourierCLM_apply]
  simp_rw [starAddInv_zero_right, minkFourierCLM_starProd, starFourierCLM_apply]
  let c : ℂ := ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹
  have hF_int : Integrable (Function.uncurry fun r k₁ : Minkowski4 ↦
      ψ₁ k₁ * ψ₂ (starAddInv lam k₁ r) * ψ₃ (-r)) (volume.prod volume) := by
    have hcont : Continuous (fun z : Minkowski4 × Minkowski4 ↦
        ψ₁ z.1 * ψ₂ z.2 * ψ₃ (-(starAdd lam z.1 z.2))) :=
      ((ψ₁.continuous.comp continuous_fst).mul (ψ₂.continuous.comp continuous_snd)).mul
        (ψ₃.continuous.comp (continuous_starAdd_pair lam).neg)
    have hp := (((ψ₁.integrable (μ := volume)).norm.mul_prod (ψ₂.integrable (μ := volume)).norm
        ).mul_const (SchwartzMap.seminorm ℂ 0 0 ψ₃)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨k₁, k₂⟩ ↦ by
        dsimp only; rw [norm_mul, norm_mul]; gcongr; exact ψ₃.norm_le_seminorm ℂ _)
    have heq : (Function.uncurry fun r k₁ ↦ ψ₁ k₁ * ψ₂ (starAddInv lam k₁ r) * ψ₃ (-r)) ∘
        MeasurableEquiv.prodComm ∘ (starProdEquiv lam) = fun z : Minkowski4 × Minkowski4 ↦
          ψ₁ z.1 * ψ₂ z.2 * ψ₃ (-(starAdd lam z.1 z.2)) := by
      ext ⟨k₁, k₂⟩; dsimp only [Function.comp_apply]; rw [starProdEquiv_apply]
      change ψ₁ k₁ * ψ₂ (starAddInv lam k₁ (starAdd lam k₁ k₂)) * ψ₃ (-(starAdd lam k₁ k₂)) = _
      rw [starAddInv_starAdd]
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp (((measurePreserving_starProdEquiv
        lam).integrable_comp_emb (starProdEquiv lam).measurableEmbedding).mp (heq ▸ hp))
  have hswap : ∫ r, ∫ k₁, ψ₁ k₁ * ψ₂ (starAddInv lam k₁ r) * ψ₃ (-r) =
      ∫ k₁, ∫ k₂, ψ₁ k₁ * ψ₂ k₂ * ψ₃ (-(starAdd lam k₁ k₂)) := by
    rw [integral_integral_swap hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦ ?_)
    dsimp only; rw [← (measurePreserving_starAddEquiv lam k₁).integral_comp'
      (fun r ↦ ψ₁ k₁ * ψ₂ (starAddInv lam k₁ r) * ψ₃ (-r))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [show c * ∫ r, (c * ∫ k₁, ψ₁ k₁ * ψ₂ (starAddInv lam k₁ r)) * ψ₃ (-r) =
      c ^ 2 * ∫ r, ∫ k₁, ψ₁ k₁ * ψ₂ (starAddInv lam k₁ r) * ψ₃ (-r) by
    simp_rw [mul_assoc, ← integral_mul_const, ← mul_assoc, integral_const_mul]; ring, hswap,
    show c ^ 2 = ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ by
      dsimp [c]; rw [pow_two, ← mul_inv]; congr 1; push_cast; ring]

/-- Strict positivity of the double Gaussian star-triple integral. -/
theorem integral_double_exp_triple_ofReal_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (lam : ℝ) : ∃ r : ℝ, 0 < r ∧
      (∫ k₁ : Minkowski4, ∫ k₂ : Minkowski4,
        ((c * Real.exp (-a * ‖k₁‖ ^ 2) : ℝ) : ℂ) * ((c * Real.exp (-a * ‖k₂‖ ^ 2) : ℝ) : ℂ) *
        ((c * Real.exp (-a * ‖-(starAdd lam k₁ k₂)‖ ^ 2) : ℝ) : ℂ)) = (r : ℂ) := by
  let gR (k₁ k₂ : Minkowski4) : ℝ := (c * Real.exp (-a * ‖k₁‖ ^ 2)) *
    (c * Real.exp (-a * ‖k₂‖ ^ 2)) * (c * Real.exp (-a * ‖-(starAdd lam k₁ k₂)‖ ^ 2))
  have _ := continuous_starAdd_pair lam
  have hle1 : ∀ u : Minkowski4, Real.exp (-a * ‖u‖ ^ 2) ≤ 1 := fun u ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
  have hint_k₂ (k₁ : Minkowski4) : Integrable (gR k₁) :=
    ((integrable_exp_neg_mul_norm_sq ha).const_mul (c ^ 3)).mono'
      (by dsimp only [gR]; fun_prop : Continuous (gR k₁)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k₂ ↦ by
        dsimp only [gR]; rw [Real.norm_of_nonneg (by positivity)]
        have := hle1 k₁; have := hle1 (-(starAdd lam k₁ k₂))
        exact (show _ ≤ (c * 1) * (c * Real.exp (-a * ‖k₂‖ ^ 2)) * (c * 1) by gcongr).trans_eq
          (by ring))
  have hprod : Integrable (Function.uncurry gR) (volume.prod volume) :=
    ((Integrable.mul_prod ((integrable_exp_neg_mul_norm_sq ha).const_mul c)
        ((integrable_exp_neg_mul_norm_sq ha).const_mul c)).mul_const c).mono'
      (Continuous.aestronglyMeasurable <| by dsimp only [Function.uncurry, gR]; fun_prop)
      (Filter.Eventually.of_forall fun ⟨k₁, k₂⟩ ↦ by
        dsimp only [Function.uncurry, gR]; rw [Real.norm_of_nonneg (by positivity)]
        have := hle1 (-(starAdd lam k₁ k₂))
        exact (show _ ≤ (c * Real.exp (-a * ‖k₁‖ ^ 2)) *
          (c * Real.exp (-a * ‖k₂‖ ^ 2)) * (c * 1) by gcongr).trans_eq (by ring))
  refine ⟨∫ k₁, ∫ k₂, gR k₁ k₂, integral_re_pos_of_pos hprod.integral_prod_left fun k₁ ↦
    integral_re_pos_of_pos (hint_k₂ k₁) fun k₂ ↦ by dsimp [gR]; positivity, ?_⟩
  simp_rw [← Complex.ofReal_mul, ← Complex.ofRealCLM_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦
    Complex.ofRealCLM.integral_comp_comm (hint_k₂ k₁))]
  exact Complex.ofRealCLM.integral_comp_comm hprod.integral_prod_left

private lemma integral_gaussian_starTriple_pos (lam : ℝ) :
    0 < (∫ x, starProd lam (starProd lam schwartzGaussian4 schwartzGaussian4)
      schwartzGaussian4 x).re := by
  rw [starProd_three_integral_eq]; simp_rw [minkFourierCLM_schwartzGaussian4]
  obtain ⟨r, hr, heq⟩ := integral_double_exp_triple_ofReal_pos
    (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : 0 < Real.pi ^ 2) lam
  rw [heq, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

private lemma integrable_coord_sq_exp_half (μ : Fin 4) :
    Integrable (fun k : Minkowski4 ↦ k μ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2)) := by
  have ht : Function.HasTemperateGrowth (fun k : Minkowski4 ↦ ((k μ : ℂ) ^ 2)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) μ)).hasTemperateGrowth.pow 2
  refine (Complex.reCLM.integrable_comp (SchwartzMap.smulLeftCLM (E := Minkowski4) ℂ
      (fun k : Minkowski4 ↦ ((k μ : ℂ) ^ 2)) (SchwartzMap.gaussian (V := Minkowski4)
        (b := (1 / 2 : ℂ)) (by norm_num))).integrable).congr
    (Filter.Eventually.of_forall fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul, SchwartzMap.gaussian_apply,
        show ((k μ : ℂ) ^ 2) * Complex.exp (-((1 / 2 : ℂ)) * (‖k‖ : ℂ) ^ 2) =
          ((k μ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.reCLM_apply, Complex.ofReal_re])

private lemma integral_gaussian_kgOp_neg (m : ℝ) :
    (∫ x, schwartzGaussian4 x * kgOpCLM m schwartzGaussian4 x).re < 0 := by
  let g := kgOpCLM m schwartzGaussian4
  have hf : ∫ x, schwartzGaussian4 x * g x = ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ *
      ∫ k, minkFourierCLM schwartzGaussian4 k * minkFourierCLM g (-k) := by
    rw [← integral_starProd_eq_integral_mul 0, ← minkFourierCLM_apply_zero,
      minkFourierCLM_starProd, starFourierCLM_apply]; simp_rw [starAddInv_zero_right]
  have heq : (fun k : Minkowski4 ↦ minkFourierCLM schwartzGaussian4 k * minkFourierCLM g (-k)) =
      fun k ↦ ((Real.pi ^ 4 * ((minkSq k - m ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2)) : ℝ) : ℂ) := by
    ext k; simp only [g, minkFourierCLM_kgOpCLM, minkSq_neg, minkFourierCLM_schwartzGaussian4,
      norm_neg]
    have hadd : Real.exp (-(1 / 4 : ℝ) * ‖k‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖k‖ ^ 2) =
        Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    norm_cast; linear_combination Real.pi ^ 4 * (minkSq k - m ^ 2) * hadd
  have hint_23 : Integrable (fun k : Minkowski4 ↦
      (k 2 ^ 2 + k 3 ^ 2 + m ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2)) := by
    simp_rw [add_mul]
    exact ((integrable_coord_sq_exp_half 2).add (integrable_coord_sq_exp_half 3)).add
      ((integrable_exp_neg_mul_norm_sq (by norm_num)).const_mul _)
  have hd_fun (k : Minkowski4) : (minkSq k - m ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) =
      (k 0 ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) -
        k 1 ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2)) -
        (k 2 ^ 2 + k 3 ^ 2 + m ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) := by
    rw [minkSq_def]; ring
  have hreal : ∫ k, minkFourierCLM schwartzGaussian4 k * minkFourierCLM g (-k) =
      ((Real.pi ^ 4 * ∫ k : Minkowski4, (minkSq k - m ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) : ℝ) : ℂ) := by
    rw [heq]; simp_rw [← Complex.ofRealCLM_apply]
    rw [Complex.ofRealCLM.integral_comp_comm (((((integrable_coord_sq_exp_half 0).sub
        (integrable_coord_sq_exp_half 1)).sub hint_23).congr (Filter.Eventually.of_forall fun k ↦
          (hd_fun k).symm)).const_mul (Real.pi ^ 4)),
      Complex.ofRealCLM_apply, integral_const_mul]; rfl
  let s (k : Minkowski4) : Minkowski4 := WithLp.toLp 2 ![k 1, k 0, k 2, k 3]
  have hs : ∀ k, s (s k) = k := fun _ ↦ by ext i; fin_cases i <;> rfl
  let swap01 : Minkowski4 ≃ₗᵢ[ℝ] Minkowski4 :=
    { toFun := s, invFun := s, left_inv := hs, right_inv := hs,
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      norm_map' := fun k ↦ by
        change ‖s k‖ = ‖k‖; simp only [s, EuclideanSpace.norm_eq, Fin.sum_univ_four]; congr 1
        change ‖k 1‖ ^ 2 + ‖k 0‖ ^ 2 + ‖k 2‖ ^ 2 + ‖k 3‖ ^ 2 = _; ring }
  have h01 : (∫ k : Minkowski4, k 0 ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2)) =
      ∫ k : Minkowski4, k 1 ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) := by
    rw [← swap01.measurePreserving.integral_comp swap01.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]; rw [swap01.norm_map]; rfl
  have hpos_int : 0 < ∫ k : Minkowski4, (k 2 ^ 2 + k 3 ^ 2 + m ^ 2) *
      Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint_23).mpr
      (pos_iff_ne_zero.mpr (IsOpen.measure_pos volume (isOpen_ne.preimage <| by
        have hc := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
        exact (((hc 2).pow 2).add ((hc 3).pow 2) |>.add continuous_const).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))
        ⟨WithLp.toLp 2 ![0, 0, 1, 0], by simpa using (by positivity : (0 : ℝ) < (1 + m ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ‖WithLp.toLp 2 ![0, 0, (1 : ℝ), 0]‖ ^ 2)).ne'⟩).ne')
  have hint_01 : Integrable (fun k : Minkowski4 ↦ k 0 ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) -
      k 1 ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2)) :=
    (integrable_coord_sq_exp_half 0).sub (integrable_coord_sq_exp_half 1)
  have hneg_int : ∫ k : Minkowski4, (minkSq k - m ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖k‖ ^ 2) < 0 := by
    simp_rw [hd_fun]; rw [integral_sub hint_01 hint_23,
      integral_sub (integrable_coord_sq_exp_half 0) (integrable_coord_sq_exp_half 1), h01,
      sub_self, zero_sub]; exact neg_lt_zero.mpr hpos_int
  rw [hf, hreal, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hneg_int)

/-- Joint non-vacuity witness on `schwartzGaussian4`: for every `lam, m : ℝ` and `g > 0`, the
pairing, both brackets, the classical action, and the Maurer--Cartan EOM are all non-zero. -/
theorem nonvacuity_bv_gaussian (lam m : ℝ) {g : ℝ} (hg : 0 < g) :
    bvPairing lam (fieldEmbed schwartzGaussian4) (antifieldEmbed schwartzGaussian4) ≠ 0 ∧
    stdMu1 m schwartzGaussian4 ≠ 0 ∧
    stdMu2 lam g schwartzGaussian4 schwartzGaussian4 ≠ 0 ∧
    braidedMu2 lam g schwartzGaussian4 schwartzGaussian4 ≠ 0 ∧
    classicalActionBV lam m g schwartzGaussian4 ≠ 0 ∧
    stdMCEOM lam m g schwartzGaussian4 ≠ 0 := by
  have hkg := integral_gaussian_kgOp_neg m
  have htri := integral_gaussian_starTriple_pos lam
  have h3 : ∫ x, schwartzGaussian4 x * starProd lam schwartzGaussian4 schwartzGaussian4 x =
      ∫ x, starProd lam (starProd lam schwartzGaussian4 schwartzGaussian4) schwartzGaussian4 x := by
    rw [← integral_starProd_eq_integral_mul lam, starProd_assoc]
  have hpair :
      bvPairing lam (fieldEmbed schwartzGaussian4) (antifieldEmbed schwartzGaussian4) ≠ 0 := by
    intro h; rw [bvPairing_field_antifield_eq_mul] at h
    rw [show (fun x ↦ schwartzGaussian4 x * schwartzGaussian4 x) =
        fun x ↦ Complex.ofRealCLM (Real.exp (-2 * ‖x‖ ^ 2)) from funext fun x ↦ by
          rw [schwartzGaussian4_apply, ← Complex.exp_add, Complex.ofRealCLM_apply,
            show -((‖x‖ ^ 2 : ℝ) : ℂ) + -((‖x‖ ^ 2 : ℝ) : ℂ) = ((-2 * ‖x‖ ^ 2 : ℝ) : ℂ) by
              push_cast; ring, ← Complex.ofReal_exp],
      Complex.ofRealCLM.integral_comp_comm
        (integrable_exp_neg_mul_norm_sq (b := 2) (by norm_num))] at h
    exact (integral_re_pos_of_pos (integrable_exp_neg_mul_norm_sq (b := 2) (by norm_num))
      fun _ ↦ Real.exp_pos _).ne' (Complex.ofReal_eq_zero.mp h)
  have hbm : braidedMu2 lam g schwartzGaussian4 schwartzGaussian4 ≠ 0 := fun h ↦ by
    have h0 : (∫ x, schwartzGaussian4 x *
        braidedMu2 lam g schwartzGaussian4 schwartzGaussian4 x).re = 0 := by simp [h]
    simp_rw [braidedMu2_apply, mul_left_comm (schwartzGaussian4 _), integral_const_mul, h3] at h0
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
    exact (mul_pos hg htri).ne' h0
  have hsm : stdMu2 lam g schwartzGaussian4 schwartzGaussian4 ≠ 0 := by
    rw [show stdMu2 lam g schwartzGaussian4 schwartzGaussian4 =
        braidedMu2 lam g schwartzGaussian4 schwartzGaussian4 by
      rw [stdMu2_def, braidedMu2_def, ← two_smul ℂ (starProd lam _ _), smul_smul]
      congr 1; push_cast; ring]; exact hbm
  refine ⟨hpair, fun h ↦ ?_, hsm, hbm, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ∫ x, schwartzGaussian4 x * kgOpCLM m schwartzGaussian4 x = 0 := by
      simp [← stdMu1_apply m, h]
    rw [h0, Complex.zero_re] at hkg; exact lt_irrefl 0 hkg
  · have hre := congrArg Complex.re h
    rw [classicalActionBV_eq_sub, show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (g / 6 : ℂ) = ((g / 6 : ℝ) : ℂ) by push_cast; rfl] at hre
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hre; nlinarith
  · have h0 : (∫ x, schwartzGaussian4 x * stdMCEOM lam m g schwartzGaussian4 x).re = 0 := by
      simp [h]
    rw [stdMCEOM_eq_kgOp_sub] at h0
    simp_rw [sub_apply, smul_apply, smul_eq_mul, mul_sub, mul_left_comm (schwartzGaussian4 _)] at h0
    rw [integral_sub (integrable_schwartz_mul _ _) ((integrable_schwartz_mul _ _).const_mul _),
      integral_const_mul, h3, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h0; nlinarith

/-! ### 2. Smeared plane-wave vertex `\label{VerteksPl}`, `\label{VPlCyclic}`, and `G₂` -/

/-- Smeared plane-wave cubic BV interaction vertex `\label{VerteksPl}` (L252, L260):
`-(g / 6) (2π)⁻⁸ ∫_{k₁, k₂} ψ₁(k₁) ψ₂(k₂) ψ₃(-(k₁ +_⋆ k₂))`. -/
def stdSintSmeared (lam g : ℝ) (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  -(g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
    ∫ k₁, ∫ k₂, ψ₁ k₁ * ψ₂ k₂ * ψ₃ (-(starAdd lam k₁ k₂))

theorem stdSintSmeared_def (lam g : ℝ) (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdSintSmeared lam g ψ₁ ψ₂ ψ₃ = -(g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
      ∫ k₁, ∫ k₂, ψ₁ k₁ * ψ₂ k₂ * ψ₃ (-(starAdd lam k₁ k₂)) := by rfl

/-- Position-space identification of `stdSintSmeared` with `-(g/6) ∫ (ψ₁̌ ⋆ ψ₂̌) ⋆ ψ₃̌`. -/
theorem stdSintSmeared_eq_integral_starProd (lam g : ℝ) (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdSintSmeared lam g ψ₁ ψ₂ ψ₃ = -(g / 6 : ℂ) * ∫ x,
      starProd lam (starProd lam (minkFourierInvCLM ψ₁) (minkFourierInvCLM ψ₂))
        (minkFourierInvCLM ψ₃) x := by
  rw [stdSintSmeared_def, starProd_three_integral_eq, minkFourierCLM_minkFourierInvCLM,
    minkFourierCLM_minkFourierInvCLM, minkFourierCLM_minkFourierInvCLM, mul_assoc]

/-- Cyclic invariance of the smeared plane-wave vertex (`\label{VPlCyclic}` L274). -/
theorem stdSintSmeared_cyclic (lam g : ℝ) (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdSintSmeared lam g ψ₁ ψ₂ ψ₃ = stdSintSmeared lam g ψ₂ ψ₃ ψ₁ := by
  rw [stdSintSmeared_eq_integral_starProd, stdSintSmeared_eq_integral_starProd,
    integral_starProd_cyclic]

theorem stdSintSmeared_witness (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    stdSintSmeared lam g schwartzGaussian4 schwartzGaussian4 schwartzGaussian4 ≠ 0 := by
  rw [stdSintSmeared_def]
  simp_rw [show ∀ k : Minkowski4, schwartzGaussian4 k =
      ((1 * Real.exp (-(1 : ℝ) * ‖k‖ ^ 2) : ℝ) : ℂ) from fun k ↦ by
    rw [schwartzGaussian4_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp, one_mul, neg_one_mul]]
  obtain ⟨r, hr, heq⟩ := integral_double_exp_triple_ofReal_pos
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) lam
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr hg)
    (by norm_num))) (inv_ne_zero (pow_ne_zero 8 (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero two_ne_zero Real.pi_ne_zero))))) (Complex.ofReal_ne_zero.mpr hr.ne')

/-- Smeared tree-level two-point function `G̃₂` (`\label{C2Pl}` L314):
`i ℏ (2π)⁻⁴ ∫ p, ψ₁(p) ψ₂(-p) G̃(p)`. -/
def stdG2Smeared (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ) (ψ₁ ψ₂ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  Complex.I * hbar * ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ *
    ∫ p, ψ₁ p * ψ₂ (-p) * feynmanProp m eps heps p

theorem stdG2Smeared_def (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ) (ψ₁ ψ₂ : 𝓢(Minkowski4, ℂ)) :
    stdG2Smeared m eps heps hbar ψ₁ ψ₂ = Complex.I * hbar * ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ *
      ∫ p, ψ₁ p * ψ₂ (-p) * feynmanProp m eps heps p := by rfl

/-- Exchange symmetry `G̃₂(ψ₁, ψ₂) = G̃₂(ψ₂, ψ₁)` (`\label{C2Pl}`). -/
theorem stdG2Smeared_symm (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ : 𝓢(Minkowski4, ℂ)) :
    stdG2Smeared m eps heps hbar ψ₁ ψ₂ = stdG2Smeared m eps heps hbar ψ₂ ψ₁ := by
  rw [stdG2Smeared_def, stdG2Smeared_def, ← integral_neg_eq_self
    (fun p ↦ ψ₁ p * ψ₂ (-p) * feynmanProp m eps heps p)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [neg_neg, feynmanProp_neg]; ring

/-- Non-vanishing witness for `stdG2Smeared` on `schwartzGaussian4`. -/
theorem stdG2Smeared_ne_zero (m eps : ℝ) (heps : 0 < eps) {hbar : ℂ} (hhbar : hbar ≠ 0) :
    stdG2Smeared m eps heps hbar schwartzGaussian4 schwartzGaussian4 ≠ 0 := by
  rw [stdG2Smeared_def]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hhbar)
      (inv_ne_zero two_pi_four_ne)) fun h0 ↦ ?_
  have hbd (p : Minkowski4) : ‖feynmanProp m eps heps p‖ ≤ eps⁻¹ := by
    rw [feynmanProp_def, norm_inv]; refine inv_anti₀ heps ?_
    exact (show eps = |((minkSq p : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ)).im| by
      simp [← Complex.ofReal_pow, abs_of_pos heps]).le.trans (Complex.abs_im_le_norm _)
  have hsq (p : Minkowski4) : schwartzGaussian4 p * schwartzGaussian4 (-p) =
      ((Real.exp (-2 * ‖p‖ ^ 2) : ℝ) : ℂ) := by
    rw [schwartzGaussian4_apply, schwartzGaussian4_apply, norm_neg, ← Complex.exp_add,
      show -((‖p‖ ^ 2 : ℝ) : ℂ) + -((‖p‖ ^ 2 : ℝ) : ℂ) = ((-2 * ‖p‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp]
  have hint : Integrable (fun p : Minkowski4 ↦ schwartzGaussian4 p * schwartzGaussian4 (-p) *
      feynmanProp m eps heps p) :=
    ((integrable_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 2)).const_mul eps⁻¹).mono'
      (((schwartzGaussian4.continuous.mul (schwartzGaussian4.continuous.comp continuous_neg)).mul
        (continuous_feynmanProp m eps heps)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, hsq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd p) (Real.exp_pos _).le)
  have him_fun (p : Minkowski4) :
      Complex.imCLM (schwartzGaussian4 p * schwartzGaussian4 (-p) * feynmanProp m eps heps p) =
        Real.exp (-2 * ‖p‖ ^ 2) * (eps / ((minkSq p - m ^ 2) ^ 2 + eps ^ 2)) := by
    rw [Complex.imCLM_apply, hsq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, feynmanProp_def]; congr 1
    rw [show (minkSq p : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ) = ⟨minkSq p - m ^ 2, -eps⟩ by
      apply Complex.ext <;> simp [← Complex.ofReal_pow], Complex.inv_im, Complex.normSq_mk]; ring
  have hpos := integral_re_pos_of_pos
    ((Complex.imCLM.integrable_comp hint).congr (Filter.Eventually.of_forall him_fun))
    fun p ↦ by positivity
  rw [← integral_congr_ae (Filter.Eventually.of_forall him_fun),
    Complex.imCLM.integral_comp_comm hint, Complex.imCLM_apply, h0, Complex.zero_im] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. Cylindrical pairing, triple-Bessel vertex `V_R`, and `C₂` -/

/-- Hankel inversion bridge (`\label{2Bessel}`): `hankelTransform l (hankelTransform l g) r = g r`
for continuous `L¹` angular modes with `L¹` Fourier transform. -/
theorem hankelTransform_hankelTransform_eq {l : ℤ} {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * l * θ))
    (hW_cont : Continuous W) (hW_int : Integrable W volume)
    (hhat_int : Integrable (fourierPhys2D W) volume) {r : ℝ} (hr : 0 < r) :
    hankelTransform l (hankelTransform l g) r = g r := by
  have h𝓕_int : Integrable (𝓕 W) volume := by
    rw [show 𝓕 W = fun ξ ↦ fourierPhys2D W ((2 * Real.pi) • ξ) from
      funext (fourier_eq_fourierPhys2D W)]
    exact hhat_int.comp_smul (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hinv_eq : fourierPhysInv2D (fourierPhys2D W) (polarVec2D r 0) =
      𝓕⁻ (𝓕 W) (polarVec2D r 0) := by
    rw [fourierPhysInv2D_def, Real.fourierInv_eq']
    let F (u : EuclideanSpace ℝ (Fin 2)) : ℂ := Real.fourierChar ⟪u, polarVec2D r 0⟫_ℝ • 𝓕 W u
    rw [show (fun η : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * (⟪polarVec2D r 0, η⟫_ℝ : ℂ)) * fourierPhys2D W η) =
        fun η ↦ F ((2 * Real.pi)⁻¹ • η) from funext fun η ↦ by
          rw [fourierPhys2D_eq_fourier]; dsimp only [F]
          rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_smul_left,
            starRingEnd_apply, star_trivial, real_inner_comm]
          congr 1; push_cast; field_simp [Real.pi_ne_zero],
      Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity : 0 ≤ 2 * Real.pi),
      finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_pow, ← mul_assoc,
      show ((2 * (Real.pi : ℂ))⁻¹ ^ 2 * ((2 * Real.pi : ℝ) ^ 2 : ℂ)) = 1 by
        push_cast; field_simp [Real.pi_ne_zero], one_mul]
    simp only [F, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have hL := fourierPhysInv2D_fourierPhys2D_angularMode hW hW_int hhat_int r 0
  rw [hinv_eq, hW_cont.fourierInv_fourier_eq hW_int h𝓕_int, hW r hr 0] at hL; simpa using hL.symm

/-- Signed order-reflection Hankel orthogonality matching `\label{2Bessel}` (L346):
`∫ r dr J_{-l}(α₁ r) ∫ s ds J_l(α₂ s) g(s) = (-1)^l g(α₁)`. -/
theorem hankelTransform_neg_order_hankelTransform_eq {l : ℤ} {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * l * θ))
    (hW_cont : Continuous W) (hW_int : Integrable W volume)
    (hhat_int : Integrable (fourierPhys2D W) volume) {r : ℝ} (hr : 0 < r) :
    hankelTransform (-l) (hankelTransform l g) r = (-1 : ℂ) ^ l * g r := by
  rw [hankelTransform_neg_order, hankelTransform_hankelTransform_eq hW hW_cont hW_int hhat_int hr]

/-- Angular Fourier mode integral on `[0, 2π]`. -/
theorem integral_exp_angular_zero_two_pi (n : ℤ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((n : ℂ) * ψ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  have h := Complex.integral_exp_angular_besselJ_zero_two_pi n 0
  simp only [zero_mul, sub_zero] at h
  rw [h, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, ← Real.ofReal_besselJ_intCast, Real.besselJ_zero]
  by_cases hn : n = 0 <;> simp [hn]

/-- Angular orthogonality of cylindrical harmonics on `[0, 2π]` (`\label{eq:cylpairing}` L351). -/
theorem cylHarmonic_angular_orthogonality (k₁ k₂ : CylMomentum) {r : ℝ} (hr : 0 ≤ r) (t z : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      cylHarmonic k₁ (WithLp.toLp 2 ![t, r * Real.cos φ, r * Real.sin φ, z]) *
      cylHarmonicDual k₂ (WithLp.toLp 2 ![t, r * Real.cos φ, r * Real.sin φ, z]) =
      (if k₁.l = k₂.l then (2 * Real.pi : ℂ) else 0) *
        ((Real.besselJ k₁.l (k₁.α * r) : ℂ) * (Real.besselJ k₂.l (k₂.α * r) : ℂ)) *
        Complex.exp (-Complex.I * ((k₁.E - k₂.E : ℝ) : ℂ) * (t : ℂ) +
          Complex.I * ((k₁.kz - k₂.kz : ℝ) : ℂ) * (z : ℂ)) := by
  have hint (φ : ℝ) : cylHarmonic k₁ (WithLp.toLp 2 ![t, r * Real.cos φ, r * Real.sin φ, z]) *
      cylHarmonicDual k₂ (WithLp.toLp 2 ![t, r * Real.cos φ, r * Real.sin φ, z]) =
      ((Real.besselJ k₁.l (k₁.α * r) : ℂ) * (Real.besselJ k₂.l (k₂.α * r) : ℂ) *
        Complex.exp (-Complex.I * ((k₁.E - k₂.E : ℝ) : ℂ) * (t : ℂ) +
          Complex.I * ((k₁.kz - k₂.kz : ℝ) : ℂ) * (z : ℂ))) *
        Complex.exp (Complex.I * (((k₁.l - k₂.l : ℤ) : ℂ) * φ)) := by
    rw [cylHarmonic_polar k₁ hr φ t z, cylHarmonicDual_polar k₂ hr φ t z,
      show ∀ a b c d e f : ℂ, a * b * c * (d * e * f) = (a * d) * (c * f) * (b * e) by
        intros; ring, ← Complex.exp_add, ← Complex.exp_add,
      show -Complex.I * (k₁.E : ℂ) * t + Complex.I * (k₁.kz : ℂ) * z +
          (Complex.I * (k₂.E : ℂ) * t - Complex.I * (k₂.kz : ℂ) * z) =
        -Complex.I * ((k₁.E - k₂.E : ℝ) : ℂ) * t + Complex.I * ((k₁.kz - k₂.kz : ℝ) : ℂ) * z by
          push_cast; ring,
      show Complex.I * (k₁.l : ℂ) * φ + -Complex.I * (k₂.l : ℂ) * φ =
        Complex.I * (((k₁.l - k₂.l : ℤ) : ℂ) * φ) by push_cast; ring]
  simp_rw [hint, intervalIntegral.integral_const_mul, integral_exp_angular_zero_two_pi, sub_eq_zero]
  ring

private lemma norm_cylHarmonicDual_le_one (k : CylMomentum) (x : Minkowski4) :
    ‖cylHarmonicDual k x‖ ≤ 1 := by
  rw [cylHarmonicDual_eq_starRingEnd_cylHarmonic, Complex.norm_conj, cylHarmonic_def,
    norm_mul, norm_mul, Complex.norm_real]
  set r : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  have h2 : ‖(((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) / (r : ℂ)) ^ k.l‖ ≤ 1 := by
    rw [norm_zpow]; rcases eq_or_ne r 0 with hr0 | hr0
    · have := (Real.sqrt_eq_zero (by positivity)).mp hr0
      have hx : x 1 = 0 ∧ x 2 = 0 := ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 2)]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1)])⟩
      simp only [hr0, Complex.ofReal_zero, div_zero, norm_zero, hx.1, hx.2, mul_zero, add_zero]
      by_cases hl : k.l = 0 <;> simp [hl, zero_zpow]
    · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) hr0.symm
      have hsq : ‖(x 1 : ℂ) + Complex.I * (x 2 : ℂ)‖ ^ 2 = r ^ 2 := by
        rw [Complex.sq_norm, show ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) = ⟨x 1, x 2⟩ from
          Complex.ext (by simp) (by simp), Complex.normSq_mk, Real.sq_sqrt (by positivity)]; ring
      rw [norm_div, show ‖(x 1 : ℂ) + Complex.I * (x 2 : ℂ)‖ = r from by
        nlinarith [norm_nonneg ((x 1 : ℂ) + Complex.I * (x 2 : ℂ))], Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, div_self hrpos.ne', one_zpow]
  rw [show ‖Complex.exp (-Complex.I * (k.E : ℂ) * (x 0 : ℂ) +
      Complex.I * (k.kz : ℂ) * (x 3 : ℂ))‖ = 1 from by rw [Complex.norm_exp]; simp [Complex.mul_re],
    mul_one]
  simpa using mul_le_mul (Real.abs_besselJ_int_le_one k.l (k.α * r)) h2 (norm_nonneg _) zero_le_one

/-- Radial-angular pairing theorem (`\label{eq:cylpairing}` L353): pairing `c^{k₁}` with a
separated cylindrical mode `φ_t(t) * W(x, y) * φ_z(z)` of angular mode `l` projects onto `k₁.l = l`
with factor `2π * hankelTransform l g k₁.α` times the `t, z` Fourier transforms. -/
theorem cylPairing_mode_factorization (k₁ : CylMomentum) {l : ℤ} {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ} (φt φz : 𝓢(ℝ, ℂ))
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * l * θ))
    (hW_int : Integrable W volume) :
    ∫ x : Minkowski4, cylHarmonicDual k₁ x *
        (φt (x 0) * W (WithLp.toLp 2 ![x 1, x 2]) * φz (x 3)) =
      (if k₁.l = l then (2 * Real.pi : ℂ) else 0) *
        (∫ t : ℝ, Complex.exp (Complex.I * (k₁.E : ℂ) * (t : ℂ)) * φt t) *
        hankelTransform l g k₁.α *
        (∫ z : ℝ, Complex.exp (-Complex.I * (k₁.kz : ℂ) * (z : ℂ)) * φz z) := by
  let e_mid : ℝ × (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) × ℝ :=
    MeasurableEquiv.prodComm.trans ((MeasurableEquiv.toLp 2 _).prodCongr (.refl ℝ))
  let e4 : Minkowski4 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin 4 ↦ ℝ) 0).trans ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans e_mid)))
  have hme4 : MeasurePreserving e4 volume (volume.prod (volume.prod volume)) := by
    have hm : MeasurePreserving e_mid volume (volume.prod volume) := by
      rw [Measure.volume_eq_prod]
      exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.prod
        (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
    exact (((MeasurePreserving.id volume).prod (hm.comp (volume_preserving_piFinSuccAbove _ 2))
      ).comp (by rw [← Measure.volume_eq_prod]; exact volume_preserving_piFinSuccAbove _ 0)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))
  let Wdual (w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
    cylHarmonicDual k₁ (WithLp.toLp 2 ![0, w 0, w 1, 0])
  have hsep (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
      cylHarmonicDual k₁ (WithLp.toLp 2 ![t, w 0, w 1, z]) =
        Complex.exp (Complex.I * (k₁.E : ℂ) * (t : ℂ)) * Wdual w *
          Complex.exp (-Complex.I * (k₁.kz : ℂ) * (z : ℂ)) := by
    dsimp only [Wdual]; rw [cylHarmonicDual_eq_starRingEnd_cylHarmonic,
      cylHarmonicDual_eq_starRingEnd_cylHarmonic, cylHarmonic_def, cylHarmonic_def]
    have hidx (a b : ℝ) : (![a, w 0, w 1, b] : Fin 4 → ℝ) 0 = a ∧
        (![a, w 0, w 1, b] : Fin 4 → ℝ) 1 = w 0 ∧ (![a, w 0, w 1, b] : Fin 4 → ℝ) 2 = w 1 ∧
        (![a, w 0, w 1, b] : Fin 4 → ℝ) 3 = b := ⟨rfl, rfl, rfl, rfl⟩
    simp only [hidx, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one, map_mul,
      map_zpow₀, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
      map_neg, neg_neg, Complex.exp_add]; ring
  let Ft (t : ℝ) := Complex.exp (Complex.I * (k₁.E : ℂ) * (t : ℂ)) * φt t
  let Fw (w : EuclideanSpace ℝ (Fin 2)) := Wdual w * W w
  let Fz (z : ℝ) := Complex.exp (-Complex.I * (k₁.kz : ℂ) * (z : ℂ)) * φz z
  have hchange : (∫ x : Minkowski4, cylHarmonicDual k₁ x *
        (φt (x 0) * W (WithLp.toLp 2 ![x 1, x 2]) * φz (x 3))) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ, Ft p.1 * (Fw p.2.1 * Fz p.2.2) := by
    rw [← hme4.symm.integral_comp e4.symm.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨t, w, z⟩ ↦ ?_)
    dsimp only [Function.comp_apply, Ft, Fw, Fz]; let u := WithLp.toLp 2 ![t, w 0, w 1, z]
    rw [show e4.symm (t, w, z) = u from by
      rw [e4.symm_apply_eq]; exact Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;> rfl) rfl),
      hsep t w z, show u 0 = t from rfl, show u 3 = z from rfl,
      show WithLp.toLp 2 ![u 1, u 2] = w from by ext i; fin_cases i <;> rfl]; ring
  have hFw_int : Integrable Fw volume := hW_int.norm.mono'
    ((((contDiff_cylHarmonicDual k₁).continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> first | exact continuous_const |
        exact PiLp.continuous_apply 2 _ _))).aestronglyMeasurable).mul hW_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [Fw]; rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (norm_cylHarmonicDual_le_one k₁ _) (norm_nonneg _))
  have hW_int_eq : ∫ w, Fw w =
      (if k₁.l = l then (2 * Real.pi : ℂ) else 0) * hankelTransform l g k₁.α := by
    rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hFw_int]
    have hrad : ∀ r ∈ Ioi (0 : ℝ), r • (∫ θ in (0 : ℝ)..(2 * Real.pi), Fw (polarVec2D r θ)) =
        (if k₁.l = l then (2 * Real.pi : ℂ) else 0) *
          (g r * (Real.besselJ l (r * k₁.α) : ℂ) * (r : ℂ)) := fun r (hr : 0 < r) ↦ by
      have hint_θ (θ : ℝ) : Fw (polarVec2D r θ) = ((Real.besselJ k₁.l (k₁.α * r) : ℂ) * g r) *
          Complex.exp (Complex.I * (((l - k₁.l : ℤ) : ℂ) * θ)) := by
        dsimp only [Fw, Wdual]
        rw [show WithLp.toLp 2 ![0, (polarVec2D r θ) 0, (polarVec2D r θ) 1, 0] =
            WithLp.toLp 2 ![0, r * Real.cos θ, r * Real.sin θ, 0] from by
              ext i; fin_cases i <;> simp, cylHarmonicDual_polar k₁ hr.le θ 0 0, hW r hr θ,
          show Complex.exp (Complex.I * (k₁.E : ℂ) * ((0 : ℝ) : ℂ) -
            Complex.I * (k₁.kz : ℂ) * ((0 : ℝ) : ℂ)) = 1 by simp, mul_one]
        have hexp : Complex.exp (-Complex.I * (k₁.l : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (l : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (((l - k₁.l : ℤ) : ℂ) * θ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination ((Real.besselJ k₁.l (k₁.α * r) : ℂ) * g r) * hexp
      simp_rw [hint_θ, intervalIntegral.integral_const_mul, integral_exp_angular_zero_two_pi,
        Complex.real_smul]
      by_cases hl : k₁.l = l
      · subst hl; simp [mul_comm r k₁.α]; ring
      · simp [hl, sub_ne_zero.mpr (Ne.symm hl)]
    rw [setIntegral_congr_fun measurableSet_Ioi hrad, integral_const_mul, hankelTransform_def]
  let G (q : EuclideanSpace ℝ (Fin 2) × ℝ) := Fw q.1 * Fz q.2
  rw [hchange]; change (∫ p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ, Ft p.1 * G p.2) = _
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul, show ∫ q, G q = (∫ w, Fw w) *
      ∫ z, Fz z from by rw [Measure.volume_eq_prod]; exact MeasureTheory.integral_prod_mul Fw Fz,
    hW_int_eq]; ring

/-- Improper triple-Bessel integral `\label{Besself}` (L380). -/
def cylTripleBessel (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) : ℝ :=
  Real.tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃

theorem cylTripleBessel_def (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ = Real.tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃ := by rfl

theorem cylTripleBessel_swap₁₂ (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ = cylTripleBessel l₂ l₁ l₃ a₂ a₁ a₃ := by
  simp only [cylTripleBessel_def, Real.tripleBesselIntegral_def]; congr 1; ext R
  simp only [Real.tripleBesselPartial_def, Real.tripleBesselIntegrand_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem cylTripleBessel_swap₂₃ (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ = cylTripleBessel l₁ l₃ l₂ a₁ a₃ a₂ := by
  simp only [cylTripleBessel_def, Real.tripleBesselIntegral_def]; congr 1; ext R
  simp only [Real.tripleBesselPartial_def, Real.tripleBesselIntegrand_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem cylTripleBessel_cycle (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ = cylTripleBessel l₂ l₃ l₁ a₂ a₃ a₁ := by
  rw [cylTripleBessel_swap₁₂, cylTripleBessel_swap₂₃]

theorem cylTripleBessel_neg_third (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ)
    (hlim : ∃ L, Tendsto (Real.tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop (𝓝 L)) :
    cylTripleBessel l₁ l₂ (-l₃) a₁ a₂ a₃ =
      (-1 : ℝ) ^ l₃ * cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ := by
  simp only [cylTripleBessel_def, Real.tripleBesselIntegral_def]; obtain ⟨L, hL⟩ := hlim
  rw [show Real.tripleBesselPartial l₁ l₂ (-l₃) a₁ a₂ a₃ =
      fun R ↦ (-1 : ℝ) ^ l₃ * Real.tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R from funext fun R ↦ by
    simp only [Real.tripleBesselPartial_def, Real.tripleBesselIntegrand_apply,
      Real.besselJ_neg_int, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    (hL.const_mul ((-1 : ℝ) ^ l₃)).limUnder_eq, hL.limUnder_eq]

theorem cylTripleBessel_neg_third_of_nondegenerate (l₁ l₂ l₃ : ℤ) {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (h₁₂ : a₁ + a₂ ≠ a₃)
    (h₁₃ : a₁ + a₃ ≠ a₂) (h₂₃ : a₂ + a₃ ≠ a₁) :
    cylTripleBessel l₁ l₂ (-l₃) a₁ a₂ a₃ =
      (-1 : ℝ) ^ l₃ * cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ :=
  cylTripleBessel_neg_third l₁ l₂ l₃ a₁ a₂ a₃
    (Real.tendsto_tripleBesselPartial_of_nondegenerate l₁ l₂ l₃ ha₁ ha₂ ha₃ h₁₂ h₁₃ h₂₃)

/-- Braided cylindrical cubic vertex `V_R(k₁, k₂, k₃)` (`\label{VertexCyl}` L373–374). -/
def cylVertexCoeff (lam g : ℝ) (k₁ k₂ k₃ : CylMomentum) : ℂ :=
  if k₁.l + k₂.l + k₃.l = 0 then -(g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
    Complex.exp (Complex.I * (braidPhase3 lam k₁ k₂ k₃ : ℂ)) *
    (cylTripleBessel k₁.l k₂.l k₃.l k₁.α k₂.α k₃.α : ℂ) else 0

theorem cylVertexCoeff_def (lam g : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    cylVertexCoeff lam g k₁ k₂ k₃ = if k₁.l + k₂.l + k₃.l = 0 then
      -(g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        Complex.exp (Complex.I * (braidPhase3 lam k₁ k₂ k₃ : ℂ)) *
        (cylTripleBessel k₁.l k₂.l k₃.l k₁.α k₂.α k₃.α : ℂ) else 0 := by rfl

@[simp] theorem cylVertexCoeff_of_sum_zero (lam g : ℝ) {k₁ k₂ k₃ : CylMomentum}
    (hl : k₁.l + k₂.l + k₃.l = 0) :
    cylVertexCoeff lam g k₁ k₂ k₃ = -(g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      Complex.exp (Complex.I * (braidPhase3 lam k₁ k₂ k₃ : ℂ)) *
      (cylTripleBessel k₁.l k₂.l k₃.l k₁.α k₂.α k₃.α : ℂ) := by
  rw [cylVertexCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]

@[simp] theorem cylVertexCoeff_of_sum_ne_zero (lam g : ℝ) {k₁ k₂ k₃ : CylMomentum}
    (hl : k₁.l + k₂.l + k₃.l ≠ 0) : cylVertexCoeff lam g k₁ k₂ k₃ = 0 := by
  rw [cylVertexCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- Braided symmetry of `V_R` under `k₁ ↔ k₂` (`\label{VertexCylSymmetries}` L384). -/
theorem cylVertexCoeff_swap₁₂ (lam g : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    cylVertexCoeff lam g k₁ k₂ k₃ =
      Complex.exp (Complex.I * (twistPhase lam k₁ k₂ : ℂ)) * cylVertexCoeff lam g k₂ k₁ k₃ := by
  by_cases hl : k₁.l + k₂.l + k₃.l = 0
  · rw [cylVertexCoeff_of_sum_zero lam g hl, cylVertexCoeff_of_sum_zero lam g (by omega),
      braidPhase3_swap_left, cylTripleBessel_swap₁₂]
    push_cast; rw [mul_add, Complex.exp_add]; ring
  · rw [cylVertexCoeff_of_sum_ne_zero lam g hl, cylVertexCoeff_of_sum_ne_zero lam g (by omega),
      mul_zero]

/-- Braided symmetry of `V_R` under `k₂ ↔ k₃` (`\label{VertexCylSymmetries}` L384). -/
theorem cylVertexCoeff_swap₂₃ (lam g : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    cylVertexCoeff lam g k₁ k₂ k₃ =
      Complex.exp (Complex.I * (twistPhase lam k₂ k₃ : ℂ)) * cylVertexCoeff lam g k₁ k₃ k₂ := by
  by_cases hl : k₁.l + k₂.l + k₃.l = 0
  · rw [cylVertexCoeff_of_sum_zero lam g hl, cylVertexCoeff_of_sum_zero lam g (by omega),
      braidPhase3_swap_right, cylTripleBessel_swap₂₃]
    push_cast; rw [mul_add, Complex.exp_add]; ring
  · rw [cylVertexCoeff_of_sum_ne_zero lam g hl, cylVertexCoeff_of_sum_ne_zero lam g (by omega),
      mul_zero]

/-- Cyclic invariance of `V_R` under `kz` and `l` conservation
(`\label{VertexCylSymmetries}` L388). -/
theorem cylVertexCoeff_cyclic (lam g : ℝ) {k₁ k₂ k₃ : CylMomentum}
    (hkz : k₁.kz + k₂.kz + k₃.kz = 0) (hl : k₁.l + k₂.l + k₃.l = 0) :
    cylVertexCoeff lam g k₁ k₂ k₃ = cylVertexCoeff lam g k₂ k₃ k₁ := by
  rw [cylVertexCoeff_of_sum_zero lam g hl, cylVertexCoeff_of_sum_zero lam g (by omega),
    braidPhase3_cyclic_of_sum_zero lam hkz hl, cylTripleBessel_cycle]

/-- Non-vanishing witness for `cylVertexCoeff` via the equilateral `(1, 1, 1)` triple Bessel. -/
theorem cylVertexCoeff_ne_zero_witness (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    cylVertexCoeff lam g ⟨0, 1, 1, 0⟩ ⟨0, 1, 0, 0⟩ ⟨0, 1, -1, 0⟩ ≠ 0 := by
  rw [cylVertexCoeff_of_sum_zero lam g (by simp), show cylTripleBessel 1 0 (-1) 1 1 1 =
    -(1 / (Real.pi * Real.sqrt 3)) from Real.tripleBesselIntegral_equilateral_one_zero_neg_one]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
    (Complex.ofReal_ne_zero.mpr hg) (by norm_num))) (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)))) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr <| neg_ne_zero.mpr <| one_div_ne_zero <|
      mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')

/-- Cylindrical tree-level two-point factor `\label{C2Cyl}` (L402):
`i ℏ (2π)³ (-1)^{l₁} G̃(p₁)`. -/
def cylC2Factor (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ) (p₁ : CylMomentum) : ℂ :=
  Complex.I * hbar * ((2 * Real.pi : ℝ) ^ 3 : ℂ) * (-1 : ℂ) ^ p₁.l * cylFeynmanProp m eps heps p₁

theorem cylC2Factor_def (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ) (p₁ : CylMomentum) :
    cylC2Factor m eps heps hbar p₁ = Complex.I * hbar * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (-1 : ℂ) ^ p₁.l * cylFeynmanProp m eps heps p₁ := by rfl

@[simp] theorem cylC2Factor_negFlip (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ : CylMomentum) :
    cylC2Factor m eps heps hbar p₁.negFlip = cylC2Factor m eps heps hbar p₁ := by
  simp only [cylC2Factor_def, CylMomentum.negFlip_l, cylFeynmanProp_negFlip, zpow_neg]
  rw [show ((-1 : ℂ) ^ p₁.l)⁻¹ = (-1 : ℂ) ^ p₁.l from by
    rcases Int.even_or_odd p₁.l with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, zpow_mul]; norm_num
    · rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num]

/-- Symmetry of `cylC2Factor` under dual momentum conservation `p₁ + p₂ = 0`. -/
theorem cylC2Factor_symm_of_dual (m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p₁ p₂ : CylMomentum} (hE : p₁.E + p₂.E = 0) (hα : p₁.α = p₂.α)
    (hl : p₁.l + p₂.l = 0) (hkz : p₁.kz + p₂.kz = 0) :
    cylC2Factor m eps heps hbar p₁ = cylC2Factor m eps heps hbar p₂ := by
  have hp2 : p₂ = p₁.negFlip := by
    ext <;> simp only [CylMomentum.negFlip_E, CylMomentum.negFlip_α, CylMomentum.negFlip_l,
      CylMomentum.negFlip_kz] <;> linarith
  rw [hp2, cylC2Factor_negFlip]

theorem cylC2Factor_ne_zero (m eps : ℝ) (heps : 0 < eps) {hbar : ℂ} (hhbar : hbar ≠ 0)
    (p₁ : CylMomentum) : cylC2Factor m eps heps hbar p₁ ≠ 0 := by
  rw [cylC2Factor_def, cylFeynmanProp_def]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hhbar)
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
    (zpow_ne_zero _ (by norm_num))) (inv_ne_zero fun h ↦ ?_)
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, sub_self, zero_sub, Complex.zero_im,
    ← Complex.ofReal_pow] at him; linarith

end Papers.arxiv_2604_28114

end
