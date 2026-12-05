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

public import Papers.arxiv_2604_28114.CylindricalBV
public import Papers.arxiv_2604_28114.HPTContractions

/-!
# Standard Plane-Wave 3-Point Correlator & Noncommutative Ordering Symmetry

Formalization of the 3-point plane-wave correlator in Section 3.1 of `arXiv:2604.28114v1`
(`Standard Batalin--Vilkovisky quantization` of scalar $\phi^3$-theory on $\lambda$-Minkowski
space), using standard Lean axioms:

1. **Analytical weights & noncommutative norm identities**: `norm_feynmanProp_le`, `propDenomC`,
   separable noncommutativity weights (`wSinX`, `wCosY`, `wCosX`, `wSinY`), and the exact
   splitting `‖starAdd lam p₁ p₂‖² = symNormSq lam p₁ p₂ - antiArea lam p₁ p₂`.
2. **Standard 3-point correlation function (`\label{G3def}`, `\label{G3Tree}`,
   `\label{G3TreeTypicalResult}`)**: `stdG3OrdSmeared`, cyclic invariance
   `stdG3OrdSmeared_cyclic`, repaired `S₃`-symmetrized correlator `stdG3Smeared`
   (`= (1/6) ∑_{σ ∈ S₃}`), `λ = 0` reduction `stdG3Smeared_zero_param`, and **Erratum 3a**
   (`erratum_stdG3_missing_ordering_ne`) refuting the single-ordering formula in L428–429.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real SchwartzMap InnerProductSpace

namespace Papers.arxiv_2604_28114

/-! ### 1. Analytical weights and noncommutative momentum norm splitting -/

/-- Uniform `L^∞` bound `‖G̃(k)‖ ≤ ε⁻¹` for the Feynman propagator (`0 < ε`). -/
theorem norm_feynmanProp_le (m : ℝ) {eps : ℝ} (heps : 0 < eps) (k : Minkowski4) :
    ‖feynmanProp m eps heps k‖ ≤ eps⁻¹ := by
  rw [feynmanProp_def, norm_inv]
  refine inv_anti₀ heps ?_
  calc eps = |((minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ)).im| := by
        simp [← Complex.ofReal_pow, abs_of_pos heps]
    _ ≤ ‖(minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ)‖ := Complex.abs_im_le_norm _

/-- Complex Feynman propagator denominator `(minkSq k : ℂ) - m² - i ε`. -/
def propDenomC (m eps : ℝ) (k : Minkowski4) : ℂ :=
  (minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ)

theorem propDenomC_def (m eps : ℝ) (k : Minkowski4) :
    propDenomC m eps k = (minkSq k : ℂ) - (m : ℂ) ^ 2 - Complex.I * (eps : ℂ) := by rfl

theorem propDenomC_mul_feynmanProp (m : ℝ) {eps : ℝ} (heps : 0 < eps) (k : Minkowski4) :
    propDenomC m eps k * feynmanProp m eps heps k = 1 := by
  rw [propDenomC_def, feynmanProp_def]
  exact mul_inv_cancel₀ (feynmanProp_denom_ne_zero m eps heps k)

@[simp] theorem propDenomC_neg (m eps : ℝ) (k : Minkowski4) :
    propDenomC m eps (-k) = propDenomC m eps k := by
  simp only [propDenomC_def, minkSq_neg]

theorem hasTemperateGrowth_propDenomC (m eps : ℝ) :
    Function.HasTemperateGrowth (propDenomC m eps) := by
  have h1 : Function.HasTemperateGrowth (fun k : Minkowski4 ↦ (minkSq k : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hasTemperateGrowth_minkSq
  have h2 : Function.HasTemperateGrowth
      (fun _ : Minkowski4 ↦ (m : ℂ) ^ 2 + Complex.I * (eps : ℂ)) :=
    Function.HasTemperateGrowth.const _
  have heq : propDenomC m eps =
      (fun k : Minkowski4 ↦ (minkSq k : ℂ)) -
        fun _ : Minkowski4 ↦ (m : ℂ) ^ 2 + Complex.I * (eps : ℂ) := by
    funext k; simp only [propDenomC_def, Pi.sub_apply]; ring
  rw [heq]
  exact h1.sub h2

theorem hasTemperateGrowth_mul_ℂ {f g : Minkowski4 → ℂ}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun k ↦ f k * g k).HasTemperateGrowth :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinear_hasTemperateGrowth hf hg

theorem hasTemperateGrowth_mul_ℝ {f g : Minkowski4 → ℝ}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun k ↦ f k * g k).HasTemperateGrowth :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinear_hasTemperateGrowth hf hg

/-- Separable Schwartz weight `sin(λ/2 * k_z) * k_x`. -/
def wSinX (lam : ℝ) (k : Minkowski4) : ℂ :=
  ((Real.sin (lam / 2 * k 3) * k 1 : ℝ) : ℂ)

/-- Separable Schwartz weight `cos(λ/2 * k_z) * k_y`. -/
def wCosY (lam : ℝ) (k : Minkowski4) : ℂ :=
  ((Real.cos (lam / 2 * k 3) * k 2 : ℝ) : ℂ)

/-- Separable Schwartz weight `cos(λ/2 * k_z) * k_x`. -/
def wCosX (lam : ℝ) (k : Minkowski4) : ℂ :=
  ((Real.cos (lam / 2 * k 3) * k 1 : ℝ) : ℂ)

/-- Separable Schwartz weight `sin(λ/2 * k_z) * k_y`. -/
def wSinY (lam : ℝ) (k : Minkowski4) : ℂ :=
  ((Real.sin (lam / 2 * k 3) * k 2 : ℝ) : ℂ)

private lemma hasTemperateGrowth_sin_lam (lam : ℝ) :
    Function.HasTemperateGrowth (fun k : Minkowski4 ↦ Real.sin (lam / 2 * k 3)) :=
  Real.hasTemperateGrowth_sin.comp
    ((lam / 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasTemperateGrowth

private lemma hasTemperateGrowth_cos_lam (lam : ℝ) :
    Function.HasTemperateGrowth (fun k : Minkowski4 ↦ Real.cos (lam / 2 * k 3)) :=
  Real.hasTemperateGrowth_cos.comp
    ((lam / 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasTemperateGrowth

theorem hasTemperateGrowth_wSinX (lam : ℝ) : Function.HasTemperateGrowth (wSinX lam) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (hasTemperateGrowth_mul_ℝ (hasTemperateGrowth_sin_lam lam)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasTemperateGrowth)

theorem hasTemperateGrowth_wCosY (lam : ℝ) : Function.HasTemperateGrowth (wCosY lam) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (hasTemperateGrowth_mul_ℝ (hasTemperateGrowth_cos_lam lam)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasTemperateGrowth)

theorem hasTemperateGrowth_wCosX (lam : ℝ) : Function.HasTemperateGrowth (wCosX lam) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (hasTemperateGrowth_mul_ℝ (hasTemperateGrowth_cos_lam lam)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasTemperateGrowth)

theorem hasTemperateGrowth_wSinY (lam : ℝ) : Function.HasTemperateGrowth (wSinY lam) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (hasTemperateGrowth_mul_ℝ (hasTemperateGrowth_sin_lam lam)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasTemperateGrowth)

theorem witness_bracket_sum_eq (lam : ℝ) (p₁ p₂ : Minkowski4) :
    (wSinX lam p₁ * wCosY lam p₂ - wCosY lam p₁ * wSinX lam p₂) +
        (wCosX lam p₁ * wSinY lam p₂ - wSinY lam p₁ * wCosX lam p₂) =
      ((Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) : ℝ) : ℂ) := by
  simp only [wSinX, wCosY, wCosX, wSinY]
  have hs : Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) =
      Real.sin (lam / 2 * p₁ 3) * Real.cos (lam / 2 * p₂ 3) +
      Real.cos (lam / 2 * p₁ 3) * Real.sin (lam / 2 * p₂ 3) := by
    rw [mul_add, Real.sin_add]
  rw [hs]
  push_cast
  ring

/-- Exchange-symmetric part of the transverse Euclidean norm squared of `p₁ +_⋆ p₂`. -/
def symTransSq (lam : ℝ) (p₁ p₂ : Minkowski4) : ℝ :=
  p₁ 1 ^ 2 + p₁ 2 ^ 2 + p₂ 1 ^ 2 + p₂ 2 ^ 2 +
    2 * Real.cos (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2)

/-- Exchange-symmetric part of the 4D Euclidean norm squared `‖p₁ +_⋆ p₂‖²`. -/
def symNormSq (lam : ℝ) (p₁ p₂ : Minkowski4) : ℝ :=
  (p₁ 0 + p₂ 0) ^ 2 + (p₁ 3 + p₂ 3) ^ 2 + symTransSq lam p₁ p₂

/-- Antisymmetric noncommutative transverse area `2 sin(λ/2 * (p₁z + p₂z)) (p₁x p₂y - p₁y p₂x)`. -/
def antiArea (lam : ℝ) (p₁ p₂ : Minkowski4) : ℝ :=
  2 * Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1)

theorem symTransSq_comm (lam : ℝ) (p₁ p₂ : Minkowski4) :
    symTransSq lam p₂ p₁ = symTransSq lam p₁ p₂ := by
  simp only [symTransSq]; ring

theorem symNormSq_comm (lam : ℝ) (p₁ p₂ : Minkowski4) :
    symNormSq lam p₂ p₁ = symNormSq lam p₁ p₂ := by
  simp only [symNormSq, symTransSq]; ring

theorem antiArea_swap (lam : ℝ) (p₁ p₂ : Minkowski4) :
    antiArea lam p₂ p₁ = -antiArea lam p₁ p₂ := by
  simp only [antiArea]; ring

theorem starAdd_trans_norm_sq (lam : ℝ) (p₁ p₂ : Minkowski4) :
    (starAdd lam p₁ p₂) 1 ^ 2 + (starAdd lam p₁ p₂) 2 ^ 2 =
      symTransSq lam p₁ p₂ - antiArea lam p₁ p₂ := by
  simp only [starAdd_def, PiLp.add_apply, lambdaRot_apply_one, lambdaRot_apply_two,
    symTransSq, antiArea]
  set a := lam / 2 * p₂ 3
  set b := lam / 2 * (-p₁ 3)
  have h1 : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  have h2 : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
  have hcos : Real.cos (lam / 2 * (p₁ 3 + p₂ 3)) =
      Real.cos a * Real.cos b + Real.sin a * Real.sin b := by
    rw [show lam / 2 * (p₁ 3 + p₂ 3) = a - b by dsimp [a, b]; ring, Real.cos_sub]
  have hsin : Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) =
      Real.sin a * Real.cos b - Real.cos a * Real.sin b := by
    rw [show lam / 2 * (p₁ 3 + p₂ 3) = a - b by dsimp [a, b]; ring, Real.sin_sub]
  rw [hcos, hsin]
  linear_combination (p₁ 1 ^ 2 + p₁ 2 ^ 2) * h1 + (p₂ 1 ^ 2 + p₂ 2 ^ 2) * h2

theorem norm_sq_starAdd (lam : ℝ) (p₁ p₂ : Minkowski4) :
    ‖starAdd lam p₁ p₂‖ ^ 2 = symNormSq lam p₁ p₂ - antiArea lam p₁ p₂ := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have h12 := starAdd_trans_norm_sq lam p₁ p₂
  have h0 : starAdd lam p₁ p₂ 0 = p₁ 0 + p₂ 0 := starAdd_apply_zero lam p₁ p₂
  have h3 : starAdd lam p₁ p₂ 3 = p₁ 3 + p₂ 3 := starAdd_apply_three lam p₁ p₂
  change (starAdd lam p₁ p₂ 0) ^ 2 + (starAdd lam p₁ p₂ 1) ^ 2 +
      (starAdd lam p₁ p₂ 2) ^ 2 + (starAdd lam p₁ p₂ 3) ^ 2 = _
  rw [h0, h3, symNormSq]
  linarith

theorem norm_sq_starAdd_rev (lam : ℝ) (p₁ p₂ : Minkowski4) :
    ‖starAdd lam p₂ p₁‖ ^ 2 = symNormSq lam p₁ p₂ + antiArea lam p₁ p₂ := by
  rw [norm_sq_starAdd, symNormSq_comm, antiArea_swap, sub_neg_eq_add]

theorem norm_sq_starAdd_neg (lam : ℝ) (p₁ p₂ : Minkowski4) :
    ‖starAdd lam (-p₂) (-p₁)‖ ^ 2 = symNormSq lam p₁ p₂ - antiArea lam p₁ p₂ := by
  rw [← neg_starAdd_rev, norm_neg, norm_sq_starAdd]

theorem norm_sq_starAdd_neg_swap (lam : ℝ) (p₁ p₂ : Minkowski4) :
    ‖starAdd lam (-p₁) (-p₂)‖ ^ 2 = symNormSq lam p₁ p₂ + antiArea lam p₁ p₂ := by
  rw [← neg_starAdd_rev, norm_neg, norm_sq_starAdd_rev]

theorem symTransSq_sub_antiArea_eq_neg (lam : ℝ) (p₁ p₂ : Minkowski4) :
    (starAdd lam (-p₂) (-p₁)) 1 ^ 2 + (starAdd lam (-p₂) (-p₁)) 2 ^ 2 =
      symTransSq lam p₁ p₂ - antiArea lam p₁ p₂ := by
  have h1 : starAdd lam (-p₂) (-p₁) = -(starAdd lam p₁ p₂) := (neg_starAdd_rev lam p₁ p₂).symm
  rw [h1]
  simp only [PiLp.neg_apply, neg_sq]
  exact starAdd_trans_norm_sq lam p₁ p₂

theorem symTransSq_add_antiArea_eq_neg_swap (lam : ℝ) (p₁ p₂ : Minkowski4) :
    (starAdd lam (-p₁) (-p₂)) 1 ^ 2 + (starAdd lam (-p₁) (-p₂)) 2 ^ 2 =
      symTransSq lam p₁ p₂ + antiArea lam p₁ p₂ := by
  rw [symTransSq_sub_antiArea_eq_neg, symTransSq_comm, antiArea_swap, sub_neg_eq_add]

/-! ### 2. Standard 3-point correlation function (`\label{G3def}`, `\label{G3Tree}`,
`\label{G3TreeTypicalResult}`) & Erratum 3a -/

/-- Ordered smeared standard plane-wave tree-level 1PI 3-point correlator (`\label{G3Tree}` &
`\label{G3TreeTypicalResult}` L428–429):
`(i ℏ)² (-g / 6) (2π)⁻⁸ ∫_{p₁, p₂} ψ₁(p₁) ψ₂(p₂) ψ₃(-(p₁ +_⋆ p₂)) G̃(p₁) G̃(p₂) G̃(p₁ +_⋆ p₂)`. -/
def stdG3OrdSmeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
    ∫ p₁, ∫ p₂, ψ₁ p₁ * ψ₂ p₂ * ψ₃ (-(starAdd lam p₁ p₂)) *
      feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
      feynmanProp m eps heps (starAdd lam p₁ p₂)

/-- Unfolding identity for `stdG3OrdSmeared`. -/
theorem stdG3OrdSmeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdG3OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ =
      (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
        ∫ p₁, ∫ p₂, ψ₁ p₁ * ψ₂ p₂ * ψ₃ (-(starAdd lam p₁ p₂)) *
          feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
          feynmanProp m eps heps (starAdd lam p₁ p₂) := by rfl

private lemma integrable_stdG3Ord_integrand (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    Integrable (Function.uncurry fun p₁ p₂ : Minkowski4 ↦
      ψ₁ p₁ * ψ₂ p₂ * ψ₃ (-(starAdd lam p₁ p₂)) *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps (starAdd lam p₁ p₂)) (volume.prod volume) := by
  let S₃ : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ₃
  have hcont : Continuous (fun z : Minkowski4 × Minkowski4 ↦
      ψ₁ z.1 * ψ₂ z.2 * ψ₃ (-(starAdd lam z.1 z.2)) *
        feynmanProp m eps heps z.1 * feynmanProp m eps heps z.2 *
        feynmanProp m eps heps (starAdd lam z.1 z.2)) :=
    (((((ψ₁.continuous.comp continuous_fst).mul (ψ₂.continuous.comp continuous_snd)).mul
      (ψ₃.continuous.comp (continuous_starAdd_pair lam).neg)).mul
      ((continuous_feynmanProp m eps heps).comp continuous_fst)).mul
      ((continuous_feynmanProp m eps heps).comp continuous_snd)).mul
      ((continuous_feynmanProp m eps heps).comp (continuous_starAdd_pair lam))
  refine ((((ψ₁.integrable (μ := volume)).norm.mul_prod
      (ψ₂.integrable (μ := volume)).norm).const_mul (S₃ * eps⁻¹ ^ 3))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  have hb3 : ‖ψ₃ (-(starAdd lam p₁ p₂))‖ ≤ S₃ := ψ₃.norm_le_seminorm ℂ _
  have hg1 := norm_feynmanProp_le m heps p₁
  have hg2 := norm_feynmanProp_le m heps p₂
  have hg12 := norm_feynmanProp_le m heps (starAdd lam p₁ p₂)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖ψ₁ p₁‖ * ‖ψ₂ p₂‖ * ‖ψ₃ (-(starAdd lam p₁ p₂))‖ *
        ‖feynmanProp m eps heps p₁‖ * ‖feynmanProp m eps heps p₂‖ *
        ‖feynmanProp m eps heps (starAdd lam p₁ p₂)‖
      ≤ ‖ψ₁ p₁‖ * ‖ψ₂ p₂‖ * S₃ * eps⁻¹ * eps⁻¹ * eps⁻¹ := by gcongr
    _ = S₃ * eps⁻¹ ^ 3 * (‖ψ₁ p₁‖ * ‖ψ₂ p₂‖) := by ring

private lemma integrable_stdG3Ord_slice (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) (p₁ : Minkowski4) :
    Integrable (fun p₂ : Minkowski4 ↦
      ψ₁ p₁ * ψ₂ p₂ * ψ₃ (-(starAdd lam p₁ p₂)) *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps (starAdd lam p₁ p₂)) := by
  let S₃ : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ₃
  have hadd : Continuous (fun p₂ : Minkowski4 ↦ starAdd lam p₁ p₂) :=
    (continuous_starAdd_pair lam).comp (continuous_const.prodMk continuous_id)
  have hfp := continuous_feynmanProp m eps heps
  have hcont : Continuous (fun p₂ : Minkowski4 ↦
      ψ₁ p₁ * ψ₂ p₂ * ψ₃ (-(starAdd lam p₁ p₂)) *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps (starAdd lam p₁ p₂)) :=
    (((((continuous_const.mul ψ₂.continuous).mul (ψ₃.continuous.comp hadd.neg)).mul
      continuous_const).mul hfp).mul (hfp.comp hadd))
  refine ((ψ₂.integrable (μ := volume)).norm.const_mul
      (‖ψ₁ p₁‖ * S₃ * eps⁻¹ ^ 3)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p₂ ↦ ?_)
  have hb3 : ‖ψ₃ (-(starAdd lam p₁ p₂))‖ ≤ S₃ := ψ₃.norm_le_seminorm ℂ _
  have hg1 := norm_feynmanProp_le m heps p₁
  have hg2 := norm_feynmanProp_le m heps p₂
  have hg12 := norm_feynmanProp_le m heps (starAdd lam p₁ p₂)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖ψ₁ p₁‖ * ‖ψ₂ p₂‖ * ‖ψ₃ (-(starAdd lam p₁ p₂))‖ *
        ‖feynmanProp m eps heps p₁‖ * ‖feynmanProp m eps heps p₂‖ *
        ‖feynmanProp m eps heps (starAdd lam p₁ p₂)‖
      ≤ ‖ψ₁ p₁‖ * ‖ψ₂ p₂‖ * S₃ * eps⁻¹ * eps⁻¹ * eps⁻¹ := by gcongr
    _ = ‖ψ₁ p₁‖ * S₃ * eps⁻¹ ^ 3 * ‖ψ₂ p₂‖ := by ring

/-- Cyclicity of the ordered standard 3-point correlator (`\label{eq:delta-cyclic}` L269):
`stdG3OrdSmeared` satisfies `(ψ₁, ψ₂, ψ₃) ↦ (ψ₂, ψ₃, ψ₁)`. -/
theorem stdG3OrdSmeared_cyclic (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdG3OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ =
      stdG3OrdSmeared lam g m eps heps hbar ψ₂ ψ₃ ψ₁ := by
  rw [stdG3OrdSmeared_def, stdG3OrdSmeared_def]
  congr 1
  rw [integral_integral_swap (integrable_stdG3Ord_integrand lam m eps heps ψ₁ ψ₂ ψ₃)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p₂ ↦ ?_)
  dsimp only
  let negEquiv : Minkowski4 ≃ᵐ Minkowski4 :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
      measurable_toFun := measurable_neg, measurable_invFun := measurable_neg }
  have hmp1 : MeasurePreserving (starAddEquiv lam (-p₂)) volume volume :=
    measurePreserving_starAddEquiv lam (-p₂)
  have hmp2 : MeasurePreserving negEquiv volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp1.integral_comp' (fun p₃ ↦
      ψ₂ p₂ * ψ₃ p₃ * ψ₁ (-(starAdd lam p₂ p₃)) *
        feynmanProp m eps heps p₂ * feynmanProp m eps heps p₃ *
        feynmanProp m eps heps (starAdd lam p₂ p₃)),
    ← hmp2.integral_comp' (fun q ↦
      ψ₂ p₂ * ψ₃ (starAddEquiv lam (-p₂) q) *
        ψ₁ (-(starAdd lam p₂ (starAddEquiv lam (-p₂) q))) *
        feynmanProp m eps heps p₂ * feynmanProp m eps heps (starAddEquiv lam (-p₂) q) *
        feynmanProp m eps heps (starAdd lam p₂ (starAddEquiv lam (-p₂) q)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
  have hneg : ∀ x : Minkowski4, negEquiv x = -x := fun _ ↦ rfl
  simp only [starAddEquiv_apply, hneg]
  have hTp₁ : starAdd lam (-p₂) (-p₁) = -(starAdd lam p₁ p₂) := (neg_starAdd_rev lam p₁ p₂).symm
  have h1 : starAdd lam p₂ (starAdd lam (-p₂) (-p₁)) = -p₁ := by
    rw [← starAdd_assoc, (starAdd_eq_zero_iff lam p₂ (-p₂)).mpr (add_neg_cancel p₂), zero_starAdd]
  rw [h1, hTp₁, neg_neg, feynmanProp_neg, feynmanProp_neg]
  ring

/-- Repaired `S₃`-symmetrized standard plane-wave tree-level 1PI 3-point correlator obtained by
summing over all `6` HPT Wick contractions (`\label{G3Tree}` L423). -/
def stdG3Smeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  (2 : ℂ)⁻¹ * (stdG3OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ +
    stdG3OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃)

/-- Unfolding identity for `stdG3Smeared`. -/
theorem stdG3Smeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdG3Smeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ =
      (2 : ℂ)⁻¹ * (stdG3OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ +
        stdG3OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃) := by rfl

/-- Literal single-ordering 3-point correlator written in `\label{G3TreeTypicalResult}`
(L428–429), missing the `p₁ ↔ p₂` symmetrization. -/
def stdG3PaperSmeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  stdG3OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃

/-- Unfolding identity for `stdG3PaperSmeared`. -/
theorem stdG3PaperSmeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdG3PaperSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ =
      stdG3OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ := by rfl

/-- HPT `S₃` Wick-contraction average identity: averaging `stdG3OrdSmeared` over all `6`
permutations of `(ψ 0, ψ 1, ψ 2)` equals `stdG3Smeared`. -/
theorem stdG3Smeared_eq_hpt_average (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ : Fin 3 → 𝓢(Minkowski4, ℂ)) :
    (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3),
        stdG3OrdSmeared lam g m eps heps hbar (ψ (σ 0)) (ψ (σ 1)) (ψ (σ 2)) =
      stdG3Smeared lam g m eps heps hbar (ψ 0) (ψ 1) (ψ 2) := by
  let F := stdG3OrdSmeared lam g m eps heps hbar
  have hcyc : ∀ a b c, F a b c = F b c a := stdG3OrdSmeared_cyclic lam g m eps heps hbar
  have hcyc2 : ∀ a b c, F a b c = F c a b := fun a b c ↦ by rw [hcyc, hcyc]
  change (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), F (ψ (σ 0)) (ψ (σ 1)) (ψ (σ 2)) = _
  rw [sum_perm_fin3_apply]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.one_apply, Equiv.swap_apply_def]
  norm_num [Fin.ext_iff]
  rw [← hcyc (ψ 0) (ψ 1) (ψ 2), ← hcyc2 (ψ 0) (ψ 1) (ψ 2),
    ← hcyc (ψ 1) (ψ 0) (ψ 2), ← hcyc2 (ψ 1) (ψ 0) (ψ 2), stdG3Smeared_def]
  dsimp only [F]
  ring

/-- Full `S₃` permutation invariance of the repaired standard 3-point correlator `stdG3Smeared`. -/
theorem stdG3Smeared_perm (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ : Fin 3 → 𝓢(Minkowski4, ℂ)) (σ : Equiv.Perm (Fin 3)) :
    stdG3Smeared lam g m eps heps hbar (ψ (σ 0)) (ψ (σ 1)) (ψ (σ 2)) =
      stdG3Smeared lam g m eps heps hbar (ψ 0) (ψ 1) (ψ 2) := by
  change stdG3Smeared lam g m eps heps hbar ((ψ ∘ σ) 0) ((ψ ∘ σ) 1) ((ψ ∘ σ) 2) = _
  rw [← stdG3Smeared_eq_hpt_average lam g m eps heps hbar (ψ ∘ σ),
    ← stdG3Smeared_eq_hpt_average lam g m eps heps hbar ψ]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ)
    (fun τ ↦ stdG3OrdSmeared lam g m eps heps hbar (ψ (σ (τ 0))) (ψ (σ (τ 1))) (ψ (σ (τ 2))))
    (fun τ ↦ stdG3OrdSmeared lam g m eps heps hbar (ψ (τ 0)) (ψ (τ 1)) (ψ (τ 2)))
    (fun _ ↦ rfl)

/-- Commutative (`λ = 0`) limit: both orderings agree and `stdG3Smeared` reduces to
`stdG3OrdSmeared` (`= stdG3PaperSmeared`). -/
theorem stdG3Smeared_zero_param (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ)) :
    stdG3Smeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ =
      stdG3OrdSmeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ ∧
    stdG3Smeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ =
      stdG3PaperSmeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ := by
  have hswap : stdG3OrdSmeared 0 g m eps heps hbar ψ₂ ψ₁ ψ₃ =
      stdG3OrdSmeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ := by
    rw [stdG3OrdSmeared_def, stdG3OrdSmeared_def]
    congr 1
    rw [integral_integral_swap (integrable_stdG3Ord_integrand 0 m eps heps ψ₂ ψ₁ ψ₃)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun p₂ ↦ ?_))
    dsimp only
    rw [starAdd_zero_param, add_comm p₂ p₁, ← starAdd_zero_param p₁ p₂]
    ring
  rw [stdG3Smeared_def, hswap, stdG3PaperSmeared_def]
  exact ⟨by ring, by ring⟩

private lemma integrable_one_add_norm_exp :
    Integrable (fun p : Minkowski4 ↦ (1 + ‖p‖) * Real.exp (-‖p‖ ^ 2)) volume := by
  have hp1 : Integrable (fun p : Minkowski4 ↦ ‖p‖ * Real.exp (-‖p‖ ^ 2)) volume :=
    (schwartzGaussian4.integrable_pow_mul volume 1).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [pow_one, schwartzGaussian4_apply, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re])
  refine ((integrable_exp_neg_mul_norm_sq one_pos).add hp1).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private lemma norm_exp_triple_diff_le (lam : ℝ) (p₁ p₂ : Minkowski4) :
    |Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
        Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2)| ≤
      2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) := by
  have hle1 : ∀ u : Minkowski4, Real.exp (-‖u‖ ^ 2) ≤ 1 := fun u ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hexp_split : ∀ q : Minkowski4,
      Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖q‖ ^ 2) =
        Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) * Real.exp (-‖q‖ ^ 2) := fun q ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hexp_split, hexp_split, abs_le]
  have hp0 : 0 ≤ Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) := by positivity
  have hn1 : 0 ≤ Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) *
      Real.exp (-‖starAdd lam p₁ p₂‖ ^ 2) := by positivity
  have hn2 : 0 ≤ Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) *
      Real.exp (-‖starAdd lam p₂ p₁‖ ^ 2) := by positivity
  have hs1 := mul_le_of_le_one_right hp0 (hle1 (starAdd lam p₁ p₂))
  have hs2 := mul_le_of_le_one_right hp0 (hle1 (starAdd lam p₂ p₁))
  constructor <;> linarith

private lemma integrable_schwartz_prod_exp (lam : ℝ) (s₁ s₂ : 𝓢(Minkowski4, ℂ)) (sw : Bool) :
    Integrable (Function.uncurry fun p₁ p₂ : Minkowski4 ↦
      s₁ p₁ * s₂ p₂ * ((Real.exp
        (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) : ℝ) : ℂ))
      (volume.prod volume) := by
  have _ := continuous_starAdd_pair lam
  have hcont : Continuous (fun z : Minkowski4 × Minkowski4 ↦
      s₁ z.1 * s₂ z.2 * ((Real.exp
        (-‖(if sw then starAdd lam z.2 z.1 else starAdd lam z.1 z.2)‖ ^ 2) : ℝ) : ℂ)) := by
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [↓reduceIte]; fun_prop
  refine ((s₁.integrable (μ := volume)).norm.mul_prod
      (s₂.integrable (μ := volume)).norm).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  have hle : Real.exp (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (by positivity) hle

private lemma integrable_schwartz_prod_exp_slice (lam : ℝ) (s₁ s₂ : 𝓢(Minkowski4, ℂ))
    (sw : Bool) (p₁ : Minkowski4) :
    Integrable (fun p₂ : Minkowski4 ↦
      s₁ p₁ * s₂ p₂ * ((Real.exp
        (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) : ℝ) : ℂ)) := by
  have _ : Continuous (fun p₂ ↦ starAdd lam p₁ p₂) :=
    (continuous_starAdd_pair lam).comp (continuous_const.prodMk continuous_id)
  have _ : Continuous (fun p₂ ↦ starAdd lam p₂ p₁) :=
    (continuous_starAdd_pair lam).comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (fun p₂ : Minkowski4 ↦
      s₁ p₁ * s₂ p₂ * ((Real.exp
        (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) : ℝ) : ℂ)) := by
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [↓reduceIte]; fun_prop
  refine ((s₂.integrable (μ := volume)).norm.const_mul ‖s₁ p₁‖).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p₂ ↦ ?_)
  have hle : Real.exp (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (by positivity) hle

private lemma two_pair_schwartz_diff_g3_pos {lam : ℝ} (hlam : lam ≠ 0) :
    0 < (∫ p₁ : Minkowski4, ∫ p₂ : Minkowski4,
      ((Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1)) *
        (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
         Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2)))) := by
  let F : Minkowski4 × Minkowski4 → ℝ := fun ⟨p₁, p₂⟩ ↦
    Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) *
      (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
       Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2))
  have _ := continuous_starAdd_pair lam
  have hcont : Continuous F := by dsimp only [F]; fun_prop
  have hF_int : Integrable F (volume.prod volume) := by
    have hnorm1 := integrable_one_add_norm_exp
    refine ((hnorm1.const_mul 4).mul_prod hnorm1).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
    dsimp only [F]
    have hp11 : |p₁ 1| ≤ 1 + ‖p₁‖ :=
      (PiLp.norm_apply_le p₁ 1).trans (le_add_of_nonneg_left zero_le_one)
    have hp12 : |p₁ 2| ≤ 1 + ‖p₁‖ :=
      (PiLp.norm_apply_le p₁ 2).trans (le_add_of_nonneg_left zero_le_one)
    have hp21 : |p₂ 1| ≤ 1 + ‖p₂‖ :=
      (PiLp.norm_apply_le p₂ 1).trans (le_add_of_nonneg_left zero_le_one)
    have hp22 : |p₂ 2| ≤ 1 + ‖p₂‖ :=
      (PiLp.norm_apply_le p₂ 2).trans (le_add_of_nonneg_left zero_le_one)
    have hdet : |p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1| ≤ 2 * (1 + ‖p₁‖) * (1 + ‖p₂‖) := by
      calc |p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1| ≤ |p₁ 1 * p₂ 2| + |p₁ 2 * p₂ 1| := abs_sub _ _
        _ = |p₁ 1| * |p₂ 2| + |p₁ 2| * |p₂ 1| := by rw [abs_mul, abs_mul]
        _ ≤ (1 + ‖p₁‖) * (1 + ‖p₂‖) + (1 + ‖p₁‖) * (1 + ‖p₂‖) := by gcongr
        _ = 2 * (1 + ‖p₁‖) * (1 + ‖p₂‖) := by ring
    have hdiff := norm_exp_triple_diff_le lam p₁ p₂
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |Real.sin (lam / 2 * (p₁ 3 + p₂ 3))| * |p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1| *
          |Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
            Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2)|
        ≤ 1 * (2 * (1 + ‖p₁‖) * (1 + ‖p₂‖)) *
            (2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2)) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = 4 * ((1 + ‖p₁‖) * Real.exp (-‖p₁‖ ^ 2)) *
            ((1 + ‖p₂‖) * Real.exp (-‖p₂‖ ^ 2)) := by ring
  have hnonneg : ∀ z : Minkowski4 × Minkowski4, 0 ≤ F z := fun ⟨p₁, p₂⟩ ↦ by
    dsimp only [F]
    rw [norm_sq_starAdd, norm_sq_starAdd_rev]
    set A := antiArea lam p₁ p₂
    have hA : Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) = A / 2 := by
      dsimp [A, antiArea]; ring
    have hexp_diff : Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - (symNormSq lam p₁ p₂ - A)) -
        Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - (symNormSq lam p₁ p₂ + A)) =
        Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - symNormSq lam p₁ p₂) *
          (Real.exp A - Real.exp (-A)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
    rw [hA, hexp_diff]
    have hsinh : 0 ≤ A * (Real.exp A - Real.exp (-A)) := by
      rcases le_total 0 A with h0 | h0
      · exact mul_nonneg h0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
    calc (A / 2) * (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - symNormSq lam p₁ p₂) *
          (Real.exp A - Real.exp (-A)))
        = (1 / 2) * Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - symNormSq lam p₁ p₂) *
            (A * (Real.exp A - Real.exp (-A))) := by ring
      _ ≥ 0 := by positivity
  let w₁ : Minkowski4 := WithLp.toLp 2 ![0, 1, 0, Real.pi / lam]
  let w₂ : Minkowski4 := WithLp.toLp 2 ![0, 0, 1, 0]
  have hpos_pt : 0 < F (w₁, w₂) := by
    dsimp only [F]
    rw [norm_sq_starAdd, norm_sq_starAdd_rev]
    have hw11 : w₁ 1 = 1 := rfl
    have hw12 : w₁ 2 = 0 := rfl
    have hw13 : w₁ 3 = Real.pi / lam := rfl
    have hw21 : w₂ 1 = 0 := rfl
    have hw22 : w₂ 2 = 1 := rfl
    have hw23 : w₂ 3 = 0 := rfl
    have hwA : antiArea lam w₁ w₂ = 2 := by
      rw [antiArea, hw11, hw12, hw13, hw21, hw22, hw23]
      rw [show lam / 2 * (Real.pi / lam + 0) = Real.pi / 2 by field_simp [hlam]; ring]
      norm_num [Real.sin_pi_div_two]
    have hsin_eq : Real.sin (lam / 2 * (w₁ 3 + w₂ 3)) * (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) = 1 := by
      have : antiArea lam w₁ w₂ = 2 * (Real.sin (lam / 2 * (w₁ 3 + w₂ 3)) *
          (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1)) := by dsimp [antiArea]; ring
      linarith
    rw [hsin_eq, one_mul, hwA]
    have hexp_lt : Real.exp (-‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 - (symNormSq lam w₁ w₂ + 2)) <
        Real.exp (-‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 - (symNormSq lam w₁ w₂ - 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hprod_pos : 0 < ∫ z : Minkowski4 × Minkowski4, F z :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hF_int).mpr
      (pos_iff_ne_zero.mpr (IsOpen.measure_pos volume (isOpen_ne.preimage hcont)
        ⟨(w₁, w₂), hpos_pt.ne'⟩).ne')
  rwa [Measure.volume_eq_prod, integral_prod _ hF_int] at hprod_pos

private lemma stdG3_separable_difference_eq (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (h1 h2 : Minkowski4 → ℂ) (hh1 : h1.HasTemperateGrowth) (hh2 : h2.HasTemperateGrowth) :
    let u := SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * h1 k) schwartzGaussian4
    let v := SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * h2 k) schwartzGaussian4
    let φ₃ := SchwartzMap.smulLeftCLM ℂ (propDenomC m eps) schwartzGaussian4
    stdG3OrdSmeared lam g m eps heps hbar u v φ₃ -
        stdG3OrdSmeared lam g m eps heps hbar v u φ₃ =
      ((Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
        ∫ p₁ : Minkowski4, ∫ p₂ : Minkowski4,
          (h1 p₁ * h2 p₂ - h2 p₁ * h1 p₂) *
            (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
               Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ)) := by
  intro u v φ₃
  have htp := hasTemperateGrowth_propDenomC m eps
  have hI1 := integrable_stdG3Ord_integrand lam m eps heps u v φ₃
  have hI2 := integrable_stdG3Ord_integrand lam m eps heps v u φ₃
  let s₁ : 𝓢(Minkowski4, ℂ) := SchwartzMap.smulLeftCLM ℂ h1 schwartzGaussian4
  let s₂ : 𝓢(Minkowski4, ℂ) := SchwartzMap.smulLeftCLM ℂ h2 schwartzGaussian4
  have hsimp : ∀ (a b : 𝓢(Minkowski4, ℂ)) (ha hb : Minkowski4 → ℂ),
      ha.HasTemperateGrowth → hb.HasTemperateGrowth →
      a = SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * ha k) schwartzGaussian4 →
      b = SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * hb k) schwartzGaussian4 →
      ∀ p₁ p₂ : Minkowski4,
        a p₁ * b p₂ * φ₃ (-(starAdd lam p₁ p₂)) *
          feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
          feynmanProp m eps heps (starAdd lam p₁ p₂) =
        (ha p₁ * hb p₂) *
          (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) : ℝ) : ℂ)) := by
    intro a b ha hb hha hhb eqa eqb p₁ p₂
    rw [eqa, eqb, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_mul_ℂ htp hha),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_mul_ℂ htp hhb),
      SchwartzMap.smulLeftCLM_apply_apply htp]
    simp only [smul_eq_mul, schwartzGaussian4_apply]
    have hc1 := propDenomC_mul_feynmanProp m heps p₁
    have hc2 := propDenomC_mul_feynmanProp m heps p₂
    have hc3 : propDenomC m eps (-(starAdd lam p₁ p₂)) *
        feynmanProp m eps heps (starAdd lam p₁ p₂) = 1 := by
      rw [propDenomC_neg]; exact propDenomC_mul_feynmanProp m heps _
    have hexp : Complex.exp (-(‖p₁‖ ^ 2 : ℝ)) * Complex.exp (-(‖p₂‖ ^ 2 : ℝ)) *
        Complex.exp (-(‖-(starAdd lam p₁ p₂)‖ ^ 2 : ℝ)) =
        ((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) : ℝ) : ℂ) := by
      rw [norm_neg, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1; push_cast; ring
    calc (propDenomC m eps p₁ * ha p₁ * Complex.exp (-(‖p₁‖ ^ 2 : ℝ))) *
          (propDenomC m eps p₂ * hb p₂ * Complex.exp (-(‖p₂‖ ^ 2 : ℝ))) *
          (propDenomC m eps (-(starAdd lam p₁ p₂)) *
            Complex.exp (-(‖-(starAdd lam p₁ p₂)‖ ^ 2 : ℝ))) *
          feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
          feynmanProp m eps heps (starAdd lam p₁ p₂)
        = (ha p₁ * hb p₂) * (propDenomC m eps p₁ * feynmanProp m eps heps p₁) *
            (propDenomC m eps p₂ * feynmanProp m eps heps p₂) *
            (propDenomC m eps (-(starAdd lam p₁ p₂)) *
              feynmanProp m eps heps (starAdd lam p₁ p₂)) *
            (Complex.exp (-(‖p₁‖ ^ 2 : ℝ)) * Complex.exp (-(‖p₂‖ ^ 2 : ℝ)) *
              Complex.exp (-(‖-(starAdd lam p₁ p₂)‖ ^ 2 : ℝ))) := by ring
      _ = _ := by rw [hc1, hc2, hc3, hexp]; ring
  rw [stdG3OrdSmeared_def, stdG3OrdSmeared_def, ← mul_sub]
  have hI1L := hI1.integral_prod_left
  have hI2L := hI2.integral_prod_left
  dsimp only [Function.uncurry] at hI1L hI2L
  have hsub_int : (∫ p₁, ∫ p₂, u p₁ * v p₂ * φ₃ (-(starAdd lam p₁ p₂)) *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps (starAdd lam p₁ p₂)) -
      (∫ p₁, ∫ p₂, v p₁ * u p₂ * φ₃ (-(starAdd lam p₁ p₂)) *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps (starAdd lam p₁ p₂)) =
      ∫ p₁, ∫ p₂, (h1 p₁ * h2 p₂ - h2 p₁ * h1 p₂) *
        (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← integral_sub hI1L hI2L]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
    dsimp only
    rw [← integral_sub (integrable_stdG3Ord_slice lam m eps heps u v φ₃ p₁)
      (integrable_stdG3Ord_slice lam m eps heps v u φ₃ p₁)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₂ ↦ ?_)
    dsimp only
    rw [hsimp u v h1 h2 hh1 hh2 rfl rfl p₁ p₂, hsimp v u h2 h1 hh2 hh1 rfl rfl p₁ p₂]
    ring
  rw [hsub_int]
  let K : Minkowski4 → Minkowski4 → ℂ := fun p₁ p₂ ↦ h1 p₁ * h2 p₂ - h2 p₁ * h1 p₂
  let H : Minkowski4 → Minkowski4 → ℂ := fun p₁ p₂ ↦
    ((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) : ℝ) : ℂ)
  have hs_id : ∀ (sw : Bool) (p₁ p₂ : Minkowski4),
      (s₁ p₁ * s₂ p₂ * ((Real.exp
          (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) : ℝ) : ℂ)) -
        (s₂ p₁ * s₁ p₂ * ((Real.exp
          (-‖(if sw then starAdd lam p₂ p₁ else starAdd lam p₁ p₂)‖ ^ 2) : ℝ) : ℂ)) =
      K p₁ p₂ * (if sw then H p₂ p₁ else H p₁ p₂) := by
    intro sw p₁ p₂
    simp only [s₁, s₂, SchwartzMap.smulLeftCLM_apply_apply hh1,
      SchwartzMap.smulLeftCLM_apply_apply hh2, smul_eq_mul, schwartzGaussian4_apply, K, H]
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have he : Complex.exp (-(‖p₁‖ ^ 2 : ℝ)) * Complex.exp (-(‖p₂‖ ^ 2 : ℝ)) *
          ((Real.exp (-‖starAdd lam p₁ p₂‖ ^ 2) : ℝ) : ℂ) =
          ((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add,
          ← Real.exp_add]
        exact congrArg Complex.ofReal (congrArg Real.exp (by ring))
      linear_combination (h1 p₁ * h2 p₂ - h2 p₁ * h1 p₂) * he
    · simp only [↓reduceIte]
      have he : Complex.exp (-(‖p₁‖ ^ 2 : ℝ)) * Complex.exp (-(‖p₂‖ ^ 2 : ℝ)) *
          ((Real.exp (-‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ) =
          ((Real.exp (-‖p₂‖ ^ 2 - ‖p₁‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add,
          ← Real.exp_add]
        exact congrArg Complex.ofReal (congrArg Real.exp (by ring))
      linear_combination (h1 p₁ * h2 p₂ - h2 p₁ * h1 p₂) * he
  have hKH : Integrable (Function.uncurry fun p₁ p₂ ↦ K p₁ p₂ * H p₁ p₂) (volume.prod volume) := by
    refine ((integrable_schwartz_prod_exp lam s₁ s₂ false).sub
      (integrable_schwartz_prod_exp lam s₂ s₁ false)).congr
      (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
    dsimp only [Pi.sub_apply, Function.uncurry]
    exact hs_id false p₁ p₂
  have hKH_sw_int : Integrable (Function.uncurry fun p₁ p₂ ↦ K p₁ p₂ * H p₂ p₁)
      (volume.prod volume) := by
    refine ((integrable_schwartz_prod_exp lam s₁ s₂ true).sub
      (integrable_schwartz_prod_exp lam s₂ s₁ true)).congr
      (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
    dsimp only [Pi.sub_apply, Function.uncurry]
    exact hs_id true p₁ p₂
  have hKH_slice : ∀ p₁ : Minkowski4, Integrable (fun p₂ ↦ K p₁ p₂ * H p₁ p₂) := fun p₁ ↦
    ((integrable_schwartz_prod_exp_slice lam s₁ s₂ false p₁).sub
      (integrable_schwartz_prod_exp_slice lam s₂ s₁ false p₁)).congr
      (Filter.Eventually.of_forall fun p₂ ↦ hs_id false p₁ p₂)
  have hKH_sw_slice : ∀ p₁ : Minkowski4, Integrable (fun p₂ ↦ K p₁ p₂ * H p₂ p₁) := fun p₁ ↦
    ((integrable_schwartz_prod_exp_slice lam s₁ s₂ true p₁).sub
      (integrable_schwartz_prod_exp_slice lam s₂ s₁ true p₁)).congr
      (Filter.Eventually.of_forall fun p₂ ↦ hs_id true p₁ p₂)
  have hKH_swap : (∫ p₁, ∫ p₂, K p₁ p₂ * H p₁ p₂) = -∫ p₁, ∫ p₂, K p₁ p₂ * H p₂ p₁ := by
    rw [integral_integral_swap hKH]
    have heq : (fun p₂ ↦ ∫ p₁, K p₁ p₂ * H p₁ p₂) = fun p₂ ↦ -∫ p₁, K p₂ p₁ * H p₁ p₂ :=
      funext fun p₂ ↦ by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
        dsimp only [K]; ring
    rw [heq, integral_neg]
  have h2eq : (2 : ℂ) * (∫ p₁, ∫ p₂, K p₁ p₂ * H p₁ p₂) =
      ∫ p₁, ∫ p₂, K p₁ p₂ * (H p₁ p₂ - H p₂ p₁) := by
    have hadd : (∫ p₁, ∫ p₂, K p₁ p₂ * H p₁ p₂) + (∫ p₁, ∫ p₂, K p₁ p₂ * H p₁ p₂) =
        (∫ p₁, ∫ p₂, K p₁ p₂ * H p₁ p₂) - ∫ p₁, ∫ p₂, K p₁ p₂ * H p₂ p₁ := by
      linear_combination hKH_swap
    have hKL := hKH.integral_prod_left
    have hKL_sw := hKH_sw_int.integral_prod_left
    dsimp only [Function.uncurry] at hKL hKL_sw
    rw [two_mul, hadd, ← integral_sub hKL hKL_sw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
    dsimp only
    rw [← integral_sub (hKH_slice p₁) (hKH_sw_slice p₁)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₂ ↦ ?_)
    dsimp only; ring
  have hhalf : (∫ p₁, ∫ p₂, K p₁ p₂ * H p₁ p₂) =
      (2 : ℂ)⁻¹ * ∫ p₁, ∫ p₂, K p₁ p₂ * (H p₁ p₂ - H p₂ p₁) := by
    rw [← h2eq, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  rw [hhalf]; simp only [K, H, Complex.ofReal_sub]; ring

private lemma integrable_witness_diff (lam : ℝ) (a b : Minkowski4 → ℂ)
    (ha : ∀ p : Minkowski4, ‖a p‖ ≤ 1 + ‖p‖) (hb : ∀ p : Minkowski4, ‖b p‖ ≤ 1 + ‖p‖)
    (hcab : Continuous (fun p : Minkowski4 × Minkowski4 ↦ a p.1 * b p.2 - b p.1 * a p.2)) :
    Integrable (Function.uncurry fun p₁ p₂ : Minkowski4 ↦
      (a p₁ * b p₂ - b p₁ * a p₂) *
        (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
           Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ)))
      (volume.prod volume) := by
  have _ := continuous_starAdd_pair lam
  have hp1 := integrable_one_add_norm_exp
  refine ((hp1.const_mul 4).mul_prod hp1).mono'
    (hcab.mul (Complex.continuous_ofReal.comp <| by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  have hdiff : ‖(((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
        Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))‖ ≤
      2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact norm_exp_triple_diff_le lam p₁ p₂
  rw [norm_mul]
  calc ‖a p₁ * b p₂ - b p₁ * a p₂‖ * ‖_‖
      ≤ (‖a p₁‖ * ‖b p₂‖ + ‖b p₁‖ * ‖a p₂‖) *
          (2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2)) := by
        gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ ((1 + ‖p₁‖) * (1 + ‖p₂‖) + (1 + ‖p₁‖) * (1 + ‖p₂‖)) *
          (2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2)) := by
        gcongr <;> first | exact ha _ | exact hb _
    _ = 4 * ((1 + ‖p₁‖) * Real.exp (-‖p₁‖ ^ 2)) * ((1 + ‖p₂‖) * Real.exp (-‖p₂‖ ^ 2)) := by ring

private lemma integrable_witness_diff_slice (lam : ℝ) (a b : Minkowski4 → ℂ)
    (ha : ∀ p : Minkowski4, ‖a p‖ ≤ 1 + ‖p‖) (hb : ∀ p : Minkowski4, ‖b p‖ ≤ 1 + ‖p‖)
    (hca : Continuous a) (hcb : Continuous b) (p₁ : Minkowski4) :
    Integrable (fun p₂ : Minkowski4 ↦
      (a p₁ * b p₂ - b p₁ * a p₂) *
        (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
           Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))) := by
  have _ : Continuous (fun p₂ ↦ starAdd lam p₁ p₂) :=
    (continuous_starAdd_pair lam).comp (continuous_const.prodMk continuous_id)
  have _ : Continuous (fun p₂ ↦ starAdd lam p₂ p₁) :=
    (continuous_starAdd_pair lam).comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (fun p₂ : Minkowski4 ↦
      (a p₁ * b p₂ - b p₁ * a p₂) *
        (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
           Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))) := by
    have _ := hca; have _ := hcb; fun_prop
  refine (integrable_one_add_norm_exp.const_mul
      (4 * ((1 + ‖p₁‖) * Real.exp (-‖p₁‖ ^ 2)))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p₂ ↦ ?_)
  have hdiff : ‖(((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
        Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))‖ ≤
      2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact norm_exp_triple_diff_le lam p₁ p₂
  rw [norm_mul]
  calc ‖a p₁ * b p₂ - b p₁ * a p₂‖ * ‖_‖
      ≤ (‖a p₁‖ * ‖b p₂‖ + ‖b p₁‖ * ‖a p₂‖) *
          (2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2)) := by
        gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ ((1 + ‖p₁‖) * (1 + ‖p₂‖) + (1 + ‖p₁‖) * (1 + ‖p₂‖)) *
          (2 * Real.exp (-‖p₁‖ ^ 2) * Real.exp (-‖p₂‖ ^ 2)) := by
        gcongr <;> first | exact ha _ | exact hb _
    _ = 4 * ((1 + ‖p₁‖) * Real.exp (-‖p₁‖ ^ 2)) * ((1 + ‖p₂‖) * Real.exp (-‖p₂‖ ^ 2)) := by ring

/-- **Erratum 3a (`\label{G3TreeTypicalResult}` L428–429)**: for every `lam ≠ 0`, `g ≠ 0`, `m`,
`0 < eps`, and `hbar ≠ 0`, the literal single-ordering formula `stdG3PaperSmeared` fails `ψ₁ ↔ ψ₂`
exchange symmetry and disagrees with the full `S₃`-symmetrized correlator `stdG3Smeared`. -/
theorem erratum_stdG3_missing_ordering_ne {lam g m eps : ℝ} (hlam : lam ≠ 0) (hg : g ≠ 0)
    (heps : 0 < eps) {hbar : ℂ} (hhbar : hbar ≠ 0) :
    (∃ ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ),
      stdG3PaperSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ≠
        stdG3PaperSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃) ∧
    (∃ ψ₁ ψ₂ ψ₃ : 𝓢(Minkowski4, ℂ),
      stdG3Smeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ≠
        stdG3PaperSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃) := by
  let u₁ := SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * wSinX lam k) schwartzGaussian4
  let v₁ := SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * wCosY lam k) schwartzGaussian4
  let u₂ := SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * wCosX lam k) schwartzGaussian4
  let v₂ := SchwartzMap.smulLeftCLM ℂ (fun k ↦ propDenomC m eps k * wSinY lam k) schwartzGaussian4
  let φ₃ := SchwartzMap.smulLeftCLM ℂ (propDenomC m eps) schwartzGaussian4
  have hd1 := stdG3_separable_difference_eq lam g m eps heps hbar (wSinX lam) (wCosY lam)
    (hasTemperateGrowth_wSinX lam) (hasTemperateGrowth_wCosY lam)
  have hd2 := stdG3_separable_difference_eq lam g m eps heps hbar (wCosX lam) (wSinY lam)
    (hasTemperateGrowth_wCosX lam) (hasTemperateGrowth_wSinY lam)
  dsimp only at hd1 hd2
  have hsum_ne : (stdG3OrdSmeared lam g m eps heps hbar u₁ v₁ φ₃ -
      stdG3OrdSmeared lam g m eps heps hbar v₁ u₁ φ₃) +
      (stdG3OrdSmeared lam g m eps heps hbar u₂ v₂ φ₃ -
      stdG3OrdSmeared lam g m eps heps hbar v₂ u₂ φ₃) ≠ 0 := by
    have hwSinX : ∀ p : Minkowski4, ‖wSinX lam p‖ ≤ 1 + ‖p‖ := fun p ↦ by
      rw [wSinX, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        ((PiLp.norm_apply_le p 1).trans (le_add_of_nonneg_left zero_le_one))
    have hwCosY : ∀ p : Minkowski4, ‖wCosY lam p‖ ≤ 1 + ‖p‖ := fun p ↦ by
      rw [wCosY, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((PiLp.norm_apply_le p 2).trans (le_add_of_nonneg_left zero_le_one))
    have hwCosX : ∀ p : Minkowski4, ‖wCosX lam p‖ ≤ 1 + ‖p‖ := fun p ↦ by
      rw [wCosX, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((PiLp.norm_apply_le p 1).trans (le_add_of_nonneg_left zero_le_one))
    have hwSinY : ∀ p : Minkowski4, ‖wSinY lam p‖ ≤ 1 + ‖p‖ := fun p ↦ by
      rw [wSinY, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        ((PiLp.norm_apply_le p 2).trans (le_add_of_nonneg_left zero_le_one))
    have hcwSX : Continuous (wSinX lam) := (hasTemperateGrowth_wSinX lam).1.continuous
    have hcwCY : Continuous (wCosY lam) := (hasTemperateGrowth_wCosY lam).1.continuous
    have hcwCX : Continuous (wCosX lam) := (hasTemperateGrowth_wCosX lam).1.continuous
    have hcwSY : Continuous (wSinY lam) := (hasTemperateGrowth_wSinY lam).1.continuous
    have hint1 := integrable_witness_diff lam (wSinX lam) (wCosY lam) hwSinX hwCosY
      (((hcwSX.comp continuous_fst).mul (hcwCY.comp continuous_snd)).sub
        ((hcwCY.comp continuous_fst).mul (hcwSX.comp continuous_snd)))
    have hint2 := integrable_witness_diff lam (wCosX lam) (wSinY lam) hwCosX hwSinY
      (((hcwCX.comp continuous_fst).mul (hcwSY.comp continuous_snd)).sub
        ((hcwSY.comp continuous_fst).mul (hcwCX.comp continuous_snd)))
    have hint_real : Integrable (Function.uncurry fun p₁ p₂ : Minkowski4 ↦
        Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) *
          (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
           Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2)))
        (volume.prod volume) := by
      refine (Complex.reCLM.integrable_comp (hint1.add hint2)).congr
        (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ ?_)
      dsimp only [Function.comp_apply, Pi.add_apply, Function.uncurry]
      rw [← add_mul, witness_bracket_sum_eq, ← Complex.ofReal_mul, Complex.reCLM_apply,
        Complex.ofReal_re]
    have hreal_slice : ∀ p₁ : Minkowski4, Integrable (fun p₂ : Minkowski4 ↦
        Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) *
          (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
           Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2))) := fun p₁ ↦ by
      have hs1 := integrable_witness_diff_slice lam (wSinX lam) (wCosY lam)
        hwSinX hwCosY hcwSX hcwCY p₁
      have hs2 := integrable_witness_diff_slice lam (wCosX lam) (wSinY lam)
        hwCosX hwSinY hcwCX hcwSY p₁
      refine (Complex.reCLM.integrable_comp (hs1.add hs2)).congr
        (Filter.Eventually.of_forall fun p₂ ↦ ?_)
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [← add_mul, witness_bracket_sum_eq, ← Complex.ofReal_mul, Complex.reCLM_apply,
        Complex.ofReal_re]
    have hint1L := hint1.integral_prod_left
    have hint2L := hint2.integral_prod_left
    dsimp only [Function.uncurry] at hint1L hint2L
    rw [hd1, hd2, ← mul_add, ← integral_add hint1L hint2L]
    have hinner_add : (fun p₁ : Minkowski4 ↦
        (∫ p₂ : Minkowski4, (wSinX lam p₁ * wCosY lam p₂ - wCosY lam p₁ * wSinX lam p₂) *
          (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))) +
        (∫ p₂ : Minkowski4, (wCosX lam p₁ * wSinY lam p₂ - wSinY lam p₁ * wCosX lam p₂) *
          (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ)))) =
        fun p₁ : Minkowski4 ↦ ∫ p₂ : Minkowski4,
          ((wSinX lam p₁ * wCosY lam p₂ - wCosY lam p₁ * wSinX lam p₂) *
            (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
               Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ)) +
           (wCosX lam p₁ * wSinY lam p₂ - wSinY lam p₁ * wCosX lam p₂) *
            (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
               Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))) :=
      funext fun p₁ ↦ (integral_add
        (integrable_witness_diff_slice lam (wSinX lam) (wCosY lam) hwSinX hwCosY hcwSX hcwCY p₁)
        (integrable_witness_diff_slice lam (wCosX lam) (wSinY lam) hwCosX hwSinY hcwCX hcwSY p₁)
        ).symm
    have hcomb : (∫ p₁,
        (∫ p₂, (wSinX lam p₁ * wCosY lam p₂ - wCosY lam p₁ * wSinX lam p₂) *
          (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ))) +
        (∫ p₂, (wCosX lam p₁ * wSinY lam p₂ - wSinY lam p₁ * wCosX lam p₂) *
          (((Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2) : ℝ) : ℂ)))) =
        ((∫ p₁, ∫ p₂,
          Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) *
            (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2)) : ℝ) : ℂ) := by
      rw [hinner_add]
      simp_rw [← add_mul, witness_bracket_sum_eq, ← Complex.ofReal_mul, ← Complex.ofRealCLM_apply]
      have hslice : ∀ p₁ : Minkowski4, (∫ p₂ : Minkowski4,
          Complex.ofRealCLM (Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) *
            (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) *
            (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2)))) =
          Complex.ofRealCLM (∫ p₂ : Minkowski4, Real.sin (lam / 2 * (p₁ 3 + p₂ 3)) *
            (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) *
            (Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₁ p₂‖ ^ 2) -
             Real.exp (-‖p₁‖ ^ 2 - ‖p₂‖ ^ 2 - ‖starAdd lam p₂ p₁‖ ^ 2))) := fun p₁ ↦
        Complex.ofRealCLM.integral_comp_comm (hreal_slice p₁)
      simp_rw [hslice]
      have hint_realL := hint_real.integral_prod_left
      dsimp only [Function.uncurry] at hint_realL
      exact Complex.ofRealCLM.integral_comp_comm hint_realL
    rw [hcomb]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero hhbar))
      (neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num))))
      (inv_ne_zero (pow_ne_zero 8 (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero two_ne_zero Real.pi_ne_zero))))) (inv_ne_zero (by norm_num)))
      (Complex.ofReal_ne_zero.mpr (two_pair_schwartz_diff_g3_pos hlam).ne')
  have hwhich : stdG3PaperSmeared lam g m eps heps hbar u₁ v₁ φ₃ ≠
      stdG3PaperSmeared lam g m eps heps hbar v₁ u₁ φ₃ ∨
      stdG3PaperSmeared lam g m eps heps hbar u₂ v₂ φ₃ ≠
      stdG3PaperSmeared lam g m eps heps hbar v₂ u₂ φ₃ := by
    by_contra! h
    apply hsum_ne
    simp only [stdG3PaperSmeared_def] at h
    rw [h.1, h.2, sub_self, sub_self, add_zero]
  rcases hwhich with hneq | hneq
  · refine ⟨⟨u₁, v₁, φ₃, hneq⟩, ⟨u₁, v₁, φ₃, fun heq ↦ hneq ?_⟩⟩
    rw [stdG3Smeared_def, stdG3PaperSmeared_def] at heq
    simp only [stdG3PaperSmeared_def]
    linear_combination -2 * heq
  · refine ⟨⟨u₂, v₂, φ₃, hneq⟩, ⟨u₂, v₂, φ₃, fun heq ↦ hneq ?_⟩⟩
    rw [stdG3Smeared_def, stdG3PaperSmeared_def] at heq
    simp only [stdG3PaperSmeared_def]
    linear_combination -2 * heq

end Papers.arxiv_2604_28114

end
