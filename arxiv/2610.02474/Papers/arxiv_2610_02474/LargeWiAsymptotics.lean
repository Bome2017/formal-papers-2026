module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs
public import Papers.arxiv_2610_02474.BaseStateAndSpectrum
public import Papers.arxiv_2610_02474.ConstitutivePathways
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Large-Weissenberg Asymptotic Pathway Expansions and Critical-Layer Breakdown

Formalizes the large-$Wi$ asymptotic regime (`Wi → ∞`) of the linearized Oldroyd-B constitutive
pathways on the Poiseuille base state under standard Lean axioms, together with the
convective-matching / critical-layer breakdown for neutral modes.

## Source correspondence

Section 3.4.3 (`eq:large_Wi_response`--`eq:convective_response`), Section 3.6.3
(`eq:neutral_convective_response`--`eq:critical_layer_condition`), and Appendix B.6
(`eq:app_large_response`--`eq:app_large_total_shear`) of
`FLMguide.tex` (`arXiv:2610.02474v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open Asymptotics Filter Set

/-! ### 1. Asymptotic Helpers and Large-Wi Response-Factor Expansion -/

private lemma zpow_isBigO_zpow_largeWi {m n : ℤ} (hmn : m ≤ n) :
    (fun Wi : ℝ ↦ Wi ^ m) =O[atTop] (fun Wi : ℝ ↦ Wi ^ n) :=
  IsBigO.of_bound 1 <| by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with Wi (hWi : 1 ≤ Wi)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (zpow_nonneg (zero_le_one.trans hWi) _),
      abs_of_nonneg (zpow_nonneg (zero_le_one.trans hWi) _)]
    exact zpow_le_zpow_right₀ hWi hmn

private lemma complex_zpow_mul_isBigO_largeWi (n : ℤ) (c : ℂ) :
    (fun Wi : ℝ ↦ (Wi : ℂ) ^ n * c) =O[atTop] (fun Wi : ℝ ↦ Wi ^ n) :=
  IsBigO.of_bound ‖c‖ <| Eventually.of_forall fun Wi ↦ by
    rw [norm_mul, norm_zpow, Complex.norm_real, ← norm_zpow, mul_comm]

private lemma isBigO_mul_zpow_largeWi {f g : ℝ → ℂ} {m n : ℤ}
    (hf : f =O[atTop] (fun Wi : ℝ ↦ Wi ^ m)) (hg : g =O[atTop] (fun Wi : ℝ ↦ Wi ^ n)) :
    (fun Wi : ℝ ↦ f Wi * g Wi) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (m + n)) :=
  (hf.mul hg).congr' EventuallyEq.rfl <| by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Wi (hWi : 0 < Wi)
    exact (zpow_add₀ hWi.ne' m n).symm

private lemma isBigO_div_wi_largeWi {f : ℝ → ℂ} {n : ℤ}
    (hf : f =O[atTop] (fun Wi : ℝ ↦ Wi ^ (n + 1))) :
    (fun Wi : ℝ ↦ f Wi / (Wi : ℂ)) =O[atTop] (fun Wi : ℝ ↦ Wi ^ n) := by
  have hinv : (fun Wi : ℝ ↦ (Wi : ℂ)⁻¹) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-1 : ℤ)) := by
    simpa [zpow_neg_one] using complex_zpow_mul_isBigO_largeWi (-1) 1
  exact (isBigO_mul_zpow_largeWi hf hinv).congr' (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun Wi ↦ by simp [show n + 1 + -1 = n by omega])

private lemma isBigO_of_sub_zpow {f : ℝ → ℂ} {m n : ℤ} (hmn : m ≤ n) (c : ℂ)
    (hf : (fun Wi : ℝ ↦ f Wi - (Wi : ℂ) ^ n * c) =O[atTop] (fun Wi : ℝ ↦ Wi ^ m)) :
    f =O[atTop] (fun Wi : ℝ ↦ Wi ^ n) :=
  ((hf.trans (zpow_isBigO_zpow_largeWi hmn)).add
    (complex_zpow_mul_isBigO_largeWi n c)).congr_left fun Wi ↦ by ring

private lemma isBigO_wi_of_sub {f : ℝ → ℂ} (c : ℂ)
    (hf : (fun Wi : ℝ ↦ f Wi - (Wi : ℂ) * c) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    f =O[atTop] (fun Wi : ℝ ↦ Wi) :=
  (isBigO_of_sub_zpow (by norm_num : (0 : ℤ) ≤ 1) c (hf.congr'
    (Eventually.of_forall fun Wi ↦ by simp only [zpow_one])
    (Eventually.of_forall fun _ ↦ (zpow_zero _).symm))).congr_right fun Wi ↦ zpow_one Wi

private lemma isBigO_one_of_sub {f : ℝ → ℂ} (c : ℂ)
    (hf : (fun Wi : ℝ ↦ f Wi - c) =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹)) :
    f =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (isBigO_of_sub_zpow (by norm_num : (-1 : ℤ) ≤ 0) c (hf.congr'
    (Eventually.of_forall fun Wi ↦ by simp only [zpow_zero, one_mul])
    (Eventually.of_forall fun Wi ↦ (zpow_neg_one Wi).symm))).congr_right fun _ ↦ zpow_zero _

private lemma isBigO_inv_of_sub {f : ℝ → ℂ} (c : ℂ)
    (hf : (fun Wi : ℝ ↦ f Wi - c / (Wi : ℂ)) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-2 : ℤ))) :
    f =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) :=
  (isBigO_of_sub_zpow (by norm_num : (-2 : ℤ) ≤ -1) c (hf.congr_left fun Wi ↦ by
    simp only [zpow_neg_one, div_eq_mul_inv]; ring)).congr_right fun Wi ↦ zpow_neg_one Wi

private lemma responseFactor_eq_sum (Wi k : ℝ) (σ : ℂ) (y : ℝ) :
    σ + Complex.I * (k : ℂ) * (poiseuilleBaseVel y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ) =
      responseFactor Wi k σ poiseuilleBaseVel y := by
  simp [responseFactor_apply, convectiveRate_apply]

private lemma responseFactor_eq_mul_largeWi {Wi k : ℝ} {σ : ℂ} {y : ℝ}
    (hWi : Wi ≠ 0) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    responseFactor Wi k σ poiseuilleBaseVel y = convectiveRate k σ poiseuilleBaseVel y *
      (1 + ((Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y)⁻¹) := by
  rw [responseFactor_apply]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hWi, hSigma]

private lemma eventually_responseFactor_bounds_largeWi (k : ℝ) (σ : ℂ) (y : ℝ)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    ∀ᶠ Wi : ℝ in atTop, 0 < Wi ∧
      (1 / 2 : ℝ) ≤ ‖1 + ((Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y)⁻¹‖ ∧
      responseFactor Wi k σ poiseuilleBaseVel y ≠ 0 := by
  set S := convectiveRate k σ poiseuilleBaseVel y
  have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hSigma
  filter_upwards [Ioi_mem_atTop (2 / ‖S‖)] with Wi hWi
  have hWi0 : 0 < Wi := (by positivity : 0 < 2 / ‖S‖).trans hWi
  have hmul : ‖((Wi : ℂ) * S)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWi0,
      inv_eq_one_div, div_le_div_iff₀ (mul_pos hWi0 hSn) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [(div_lt_iff₀ hSn).mp hWi]
  have hhalf : (1 / 2 : ℝ) ≤ ‖1 + ((Wi : ℂ) * S)⁻¹‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + ((Wi : ℂ) * S)⁻¹‖ + ‖((Wi : ℂ) * S)⁻¹‖ := by
      rw [show (1 : ℝ) = ‖(1 + ((Wi : ℂ) * S)⁻¹) - ((Wi : ℂ) * S)⁻¹‖ by simp]
      exact norm_sub_le _ _
    linarith
  have h1ne : 1 + ((Wi : ℂ) * S)⁻¹ ≠ 0 := by rw [← norm_ne_zero_iff]; linarith
  exact ⟨hWi0, hhalf, by
    rw [responseFactor_eq_mul_largeWi hWi0.ne' hSigma]; exact mul_ne_zero hSigma h1ne⟩

/-- Three-term large-$Wi$ expansion of
$\Lambda^{-1} = \Sigma^{-1} - Wi^{-1}\Sigma^{-2} + Wi^{-2}\Sigma^{-3} + O(Wi^{-3})$. -/
theorem responseFactor_inv_largeWi_threeTerm {k : ℝ} {σ : ℂ} {y : ℝ}
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      ((convectiveRate k σ poiseuilleBaseVel y)⁻¹ -
        (Wi : ℂ)⁻¹ / convectiveRate k σ poiseuilleBaseVel y ^ 2 +
        (Wi : ℂ)⁻¹ ^ 2 / convectiveRate k σ poiseuilleBaseVel y ^ 3))
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-3 : ℤ)) := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  refine IsBigO.of_bound (2 / ‖S‖ ^ 4) ?_
  filter_upwards [eventually_responseFactor_bounds_largeWi k σ y hSigma] with Wi ⟨hWi0, hhalf, _⟩
  have hWiC : (Wi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWi0.ne'
  have h1ne : 1 + ((Wi : ℂ) * S)⁻¹ ≠ 0 := by rw [← norm_ne_zero_iff]; linarith
  have hdiff : (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (S⁻¹ - (Wi : ℂ)⁻¹ / S ^ 2 + (Wi : ℂ)⁻¹ ^ 2 / S ^ 3) =
      -((Wi : ℂ)⁻¹ ^ 3 / S ^ 4) / (1 + ((Wi : ℂ) * S)⁻¹) := by
    rw [eq_div_iff h1ne, responseFactor_eq_mul_largeWi hWi0.ne' hSigma, mul_inv, sub_mul,
      mul_assoc, inv_mul_cancel₀ h1ne, mul_one]
    dsimp only [S]
    field_simp [hWiC, hSigma]; ring
  change ‖_‖ ≤ (2 / ‖S‖ ^ 4) * ‖Wi ^ (-3 : ℤ)‖
  rw [hdiff, norm_div, norm_neg, norm_div, norm_pow, norm_inv, Complex.norm_real, norm_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hWi0, abs_of_nonneg (zpow_nonneg hWi0.le (-3)),
    show Wi⁻¹ ^ 3 = Wi ^ (-3 : ℤ) by rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg,
      zpow_natCast, inv_pow]]
  calc Wi ^ (-3 : ℤ) / ‖S‖ ^ 4 / ‖1 + ((Wi : ℂ) * S)⁻¹‖
      ≤ Wi ^ (-3 : ℤ) / ‖S‖ ^ 4 / (1 / 2) := by gcongr
    _ = 2 / ‖S‖ ^ 4 * Wi ^ (-3 : ℤ) := by ring

/-- Factored large-$Wi$ expansion of
$\Lambda^{-1} = \Sigma^{-1}[1 - (Wi\Sigma)^{-1} + (Wi\Sigma)^{-2} + O(Wi^{-3})]$. -/
theorem responseFactor_inv_largeWi_factored {k : ℝ} {σ : ℂ} {y : ℝ}
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (convectiveRate k σ poiseuilleBaseVel y)⁻¹ *
        (1 - ((Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y)⁻¹ +
          ((Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y)⁻¹ ^ 2))
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-3 : ℤ)) :=
  (responseFactor_inv_largeWi_threeTerm hSigma).congr_left fun Wi ↦ by rw [mul_inv]; ring

private lemma responseFactor_inv_largeWi_twoTerm {k : ℝ} {σ : ℂ} {y : ℝ}
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      ((convectiveRate k σ poiseuilleBaseVel y)⁻¹ -
        (Wi : ℂ)⁻¹ / convectiveRate k σ poiseuilleBaseVel y ^ 2))
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-2 : ℤ)) := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  have h1 : (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (S⁻¹ - (Wi : ℂ)⁻¹ / S ^ 2 + (Wi : ℂ)⁻¹ ^ 2 / S ^ 3))
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-2 : ℤ)) :=
    (responseFactor_inv_largeWi_threeTerm hSigma).trans
      (zpow_isBigO_zpow_largeWi (by norm_num : (-3 : ℤ) ≤ -2))
  have h2 : (fun Wi : ℝ ↦ (Wi : ℂ)⁻¹ ^ 2 / S ^ 3) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-2 : ℤ)) :=
    (complex_zpow_mul_isBigO_largeWi (-2) (S ^ 3)⁻¹).congr_left fun Wi ↦ by
      rw [div_eq_mul_inv, show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  exact (h1.add h2).congr_left fun Wi ↦ by ring

private lemma responseFactor_inv_largeWi_oneTerm {k : ℝ} {σ : ℂ} {y : ℝ}
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (convectiveRate k σ poiseuilleBaseVel y)⁻¹) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-1 : ℤ)) := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  have h1 : (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (S⁻¹ - (Wi : ℂ)⁻¹ / S ^ 2)) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-1 : ℤ)) :=
    (responseFactor_inv_largeWi_twoTerm hSigma).trans
      (zpow_isBigO_zpow_largeWi (by norm_num : (-2 : ℤ) ≤ -1))
  have h2 : (fun Wi : ℝ ↦ -((Wi : ℂ)⁻¹ / S ^ 2)) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-1 : ℤ)) :=
    (complex_zpow_mul_isBigO_largeWi (-1) (-(S ^ 2)⁻¹)).congr_left fun Wi ↦ by
      rw [zpow_neg_one]; ring
  exact (h1.add h2).congr_left fun Wi ↦ by ring

private lemma responseFactor_inv_largeWi_order {k : ℝ} {σ : ℂ} {y : ℝ}
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹)
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (0 : ℤ)) :=
  isBigO_of_sub_zpow (by norm_num : (-1 : ℤ) ≤ 0) (convectiveRate k σ poiseuilleBaseVel y)⁻¹
    ((responseFactor_inv_largeWi_oneTerm hSigma).congr_left fun Wi ↦ by simp)

private lemma baseAxx_eq_shear (Wi y : ℝ) :
    baseAxx Wi y = 1 + 2 * Wi ^ 2 * poiseuilleBaseShear y ^ 2 := by
  rw [baseAxx_apply, poiseuilleBaseShear_apply]; ring

private lemma baseAxy_eq_shear (Wi y : ℝ) : baseAxy Wi y = Wi * poiseuilleBaseShear y := by
  rw [baseAxy_apply, poiseuilleBaseShear_apply]; ring

private lemma deriv_baseAxx_eq_shear' (Wi y : ℝ) :
    deriv (baseAxx Wi) y = 4 * Wi ^ 2 * poiseuilleBaseShear y * deriv poiseuilleBaseShear y := by
  rw [deriv_baseAxx, poiseuilleBaseShear_apply, deriv_poiseuilleBaseShear]; ring

private lemma deriv_baseAxy_eq_shear' (Wi y : ℝ) :
    deriv (baseAxy Wi) y = Wi * deriv poiseuilleBaseShear y := by
  rw [deriv_baseAxy, deriv_poiseuilleBaseShear]; ring

/-! ### 2. Perturbation Conformation Expansions -/

section
variable {y₁ y₂ k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ} {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ}

/-- Large-$Wi$ expansion of $\hat{A}_{yy} = \frac{2 g i k}{\Sigma} Wi \hat{v} +
\left(\frac{2 D\hat{v}}{\Sigma} - \frac{2 g i k \hat{v}}{\Sigma^2}\right) + O(Wi^{-1})$. -/
theorem largeWi_AyyHat (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AyyHat Wi y -
      ((2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ)) /
          convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) * vHat y +
        (2 * deriv vHat y / convectiveRate k σ poiseuilleBaseVel y -
          2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ)) * vHat y /
            convectiveRate k σ poiseuilleBaseVel y ^ 2)))
      =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) := by
  let g : ℂ := (poiseuilleBaseShear y : ℂ); let dv : ℂ := deriv vHat y
  let ikv : ℂ := Complex.I * (k : ℂ) * vHat y
  have hlin : (fun Wi : ℝ ↦ (Wi : ℂ)) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (1 : ℤ)) := by
    simpa using complex_zpow_mul_isBigO_largeWi 1 1
  have h1 := (isBigO_mul_zpow_largeWi hlin
    (responseFactor_inv_largeWi_twoTerm hSigma)).const_mul_left (2 * g * ikv)
  have h2 := (responseFactor_inv_largeWi_oneTerm hSigma).const_mul_left (2 * dv)
  refine (h1.add h2).congr' ?_ (Eventually.of_forall fun Wi ↦ zpow_neg_one Wi)
  filter_upwards [hconf, eventually_responseFactor_bounds_largeWi k σ y hSigma] with
    Wi hc ⟨hWi0, _, hlam⟩
  rw [satisfiesLinearizedConformationOn_iff] at hc
  have hyy := (hc y hy).2.2
  rw [responseFactor_eq_sum, baseAxy_eq_shear, baseAyy_apply] at hyy
  have hAyy : AyyHat Wi y =
      (2 * ((Wi : ℂ) * g) * ikv + 2 * dv) * (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ := by
    dsimp only [g, dv, ikv]; push_cast at hyy ⊢
    rw [eq_mul_inv_iff_mul_eq₀ hlam, mul_comm]; simpa only [mul_one] using hyy
  rw [hAyy]; simp only [ikv]; field_simp [Complex.ofReal_ne_zero.mpr hWi0.ne']; ring

private lemma largeWi_AyyHat_twoTerm (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AyyHat Wi y -
      (2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ)) /
        convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) * vHat y)
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (0 : ℤ)) := by
  let S : ℂ := convectiveRate k σ poiseuilleBaseVel y
  have hr := ((largeWi_AyyHat hy hSigma hconf).congr_right fun Wi ↦ (zpow_neg_one Wi).symm).trans
    (zpow_isBigO_zpow_largeWi (by norm_num : (-1 : ℤ) ≤ 0))
  exact (hr.add (complex_zpow_mul_isBigO_largeWi 0 (2 * deriv vHat y / S -
    2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ)) * vHat y / S ^ 2))).congr_left
    fun Wi ↦ by simp only [zpow_zero, one_mul]; ring

/-- Large-$Wi$ expansion of $\hat{A}_{xy} = \frac{2 g^2 i k}{\Sigma} Wi^2 \hat{v} -
\frac{g'}{\Sigma} Wi \hat{v} + O(1)$, cancelling the $\pm 2 g^2 i k \hat{v} / \Sigma^2$ terms. -/
theorem largeWi_AxyHat (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AxyHat Wi y -
      ((2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
          convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) ^ 2 * vHat y -
        (((deriv poiseuilleBaseShear y : ℝ) : ℂ) /
          convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) * vHat y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let g : ℂ := (poiseuilleBaseShear y : ℂ); let g' : ℂ := ((deriv poiseuilleBaseShear y : ℝ) : ℂ)
  let S : ℂ := convectiveRate k σ poiseuilleBaseVel y; let du : ℂ := deriv uHat y
  let ikv : ℂ := Complex.I * (k : ℂ) * vHat y
  let Ryy : ℝ → ℂ :=
    fun Wi ↦ AyyHat Wi y - (2 * g * (Complex.I * (k : ℂ)) / S) * (Wi : ℂ) * vHat y
  have hSne : S ≠ 0 := hSigma
  have hlin : (fun Wi : ℝ ↦ (Wi : ℂ)) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (1 : ℤ)) := by
    simpa using complex_zpow_mul_isBigO_largeWi 1 1
  have hsq : (fun Wi : ℝ ↦ (Wi : ℂ) ^ 2) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (2 : ℤ)) := by
    simpa using complex_zpow_mul_isBigO_largeWi 2 1
  have hT1 := (isBigO_mul_zpow_largeWi hsq
    (responseFactor_inv_largeWi_twoTerm hSigma)).const_mul_left (2 * g ^ 2 * ikv)
  have hT2 := (isBigO_mul_zpow_largeWi hlin
    (responseFactor_inv_largeWi_oneTerm hSigma)).const_mul_left (2 * g ^ 2 * ikv / S - g' * vHat y)
  have hrem : (fun Wi : ℝ ↦ g * Ryy Wi + du + ikv) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (0 : ℤ)) :=
    (((largeWi_AyyHat_twoTerm hy hSigma hconf).const_mul_left g).add
      (complex_zpow_mul_isBigO_largeWi 0 (du + ikv))).congr_left fun Wi ↦ by
      simp only [Ryy, g, S, zpow_zero, one_mul]; ring
  have hT3 := isBigO_mul_zpow_largeWi hrem (responseFactor_inv_largeWi_order hSigma)
  refine ((hT1.add hT2).add (hT3.congr_right fun _ ↦ by simp)).congr' ?_
    (Eventually.of_forall fun _ ↦ zpow_zero _)
  filter_upwards [hconf, eventually_responseFactor_bounds_largeWi k σ y hSigma] with
    Wi hc ⟨hWi0, _, hlam⟩
  rw [satisfiesLinearizedConformationOn_iff] at hc
  have hxy := (hc y hy).2.1
  rw [responseFactor_eq_sum, deriv_poiseuilleBaseVel, baseAyy_apply, deriv_baseAxy_eq_shear',
    baseAxx_eq_shear] at hxy
  have hAxy : AxyHat Wi y = (2 * g ^ 2 * ikv * (Wi : ℂ) ^ 2 +
      (2 * g ^ 2 * ikv / S - g' * vHat y) * (Wi : ℂ) + (g * Ryy Wi + du + ikv)) *
      (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hlam, mul_comm, hxy]; simp only [Ryy, g, g', du, ikv]; push_cast
    ring
  rw [hAxy]; simp only [ikv]; field_simp [Complex.ofReal_ne_zero.mpr hWi0.ne', hSne]; ring

/-- Explicit Poiseuille shear-gradient form of `largeWi_AxyHat` using $g' = -2$:
$\hat{A}_{xy} = \frac{2 g^2 i k}{\Sigma} Wi^2 \hat{v} + \frac{2}{\Sigma} Wi \hat{v} + O(1)$. -/
theorem largeWi_AxyHat_explicit (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AxyHat Wi y -
      ((2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
          convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) ^ 2 * vHat y +
        ((2 : ℂ) / convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) * vHat y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h := largeWi_AxyHat hy hSigma hconf
  simp only [deriv_poiseuilleBaseShear, Complex.ofReal_neg, Complex.ofReal_ofNat] at h
  exact h.congr_left fun Wi ↦ by ring

private lemma largeWi_AxyHat_twoTerm (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AxyHat Wi y -
      (2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
        convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) ^ 2 * vHat y)
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (1 : ℤ)) := by
  let S : ℂ := convectiveRate k σ poiseuilleBaseVel y
  let g' : ℂ := ((deriv poiseuilleBaseShear y : ℝ) : ℂ)
  have h0 := ((largeWi_AxyHat hy hSigma hconf).congr_right fun Wi : ℝ ↦ (zpow_zero Wi).symm).trans
    (zpow_isBigO_zpow_largeWi (by norm_num : (0 : ℤ) ≤ 1))
  exact (h0.add (complex_zpow_mul_isBigO_largeWi 1 (-(g' / S * vHat y)))).congr_left
    fun Wi ↦ by simp only [zpow_one]; ring

/-! ### 3. Pathway Sources, Pathway Stresses, and Large-Wi Orderings -/

/-- Large-$Wi$ expansion of $N_1 = \frac{4 g^3 i k}{\Sigma} Wi^2 \hat{v} + O(Wi)$. -/
theorem largeWi_normalSource_zero (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AxyHat Wi) 0 y -
      (4 * (poiseuilleBaseShear y : ℂ) ^ 3 * (Complex.I * (k : ℂ)) /
        convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) ^ 2 * vHat y)
      =O[atTop] (fun Wi : ℝ ↦ Wi) :=
  ((largeWi_AxyHat_twoTerm hy hSigma hconf).const_mul_left
    (2 * (poiseuilleBaseShear y : ℂ))).congr'
    (Eventually.of_forall fun Wi ↦ by
      dsimp only; rw [normalSource_zero, deriv_poiseuilleBaseVel]; ring)
    (Eventually.of_forall fun Wi ↦ zpow_one Wi)
end

/-- Exact formula for $N_2 = 2 g Wi (D\hat{u} - i k \hat{v})$. -/
theorem largeWi_normalSource_one (Wi k y : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AxyHat 1 y =
      2 * (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) *
        (deriv uHat y - Complex.I * (k : ℂ) * vHat y) := by
  rw [normalSource_one, baseAxy_eq_shear]; push_cast; ring

/-- Large-$Wi$ expansion of $N_3 = -4 g^2 Wi^2 D\hat{v} + O(1)$. -/
theorem largeWi_normalSource_two (k y : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    (fun Wi : ℝ ↦ normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat AxyHat 2 y - (-4 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Wi : ℂ) ^ 2 * deriv vHat y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (complex_zpow_mul_isBigO_largeWi 0 (-4 * deriv vHat y)).congr'
    (Eventually.of_forall fun Wi ↦ by
      dsimp only; rw [normalSource_two, baseAxx_eq_shear, baseAyy_apply]
      simp only [zpow_zero, one_mul]; push_cast; ring)
    (Eventually.of_forall fun _ ↦ zpow_zero _)

/-- Exact formula for $N_4 = -4 g g' Wi^2 \hat{v}$. -/
theorem largeWi_normalSource_three (Wi k y : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AxyHat 3 y =
      -4 * (poiseuilleBaseShear y : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) *
        (Wi : ℂ) ^ 2 * vHat y := by
  rw [normalSource_three, deriv_baseAxx_eq_shear']; push_cast; ring

/-- Large-$Wi$ expansion of $S_1 = \frac{2 g^2 i k}{\Sigma} Wi \hat{v} + O(1)$. -/
theorem largeWi_shearSource_zero {y₁ y₂ k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ}
    {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ} (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AyyHat Wi) 0 y -
      (2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
        convectiveRate k σ poiseuilleBaseVel y) * (Wi : ℂ) * vHat y)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((largeWi_AyyHat_twoTerm hy hSigma hconf).const_mul_left (poiseuilleBaseShear y : ℂ)).congr'
    (Eventually.of_forall fun Wi ↦ by
      dsimp only; rw [shearSource_zero, deriv_poiseuilleBaseVel]; ring)
    (Eventually.of_forall fun _ ↦ zpow_zero _)

/-- Exact formula for $S_2 = D\hat{u}$. -/
theorem largeWi_shearSource_one (Wi k y : ℝ) (uHat vHat AyyHat : ℝ → ℂ) :
    shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 1 y =
      deriv uHat y := by
  rw [shearSource_one, baseAyy_apply, Complex.ofReal_one, one_mul]

/-- Exact formula for $S_3 = -Wi g' \hat{v}$. -/
theorem largeWi_shearSource_two (Wi k y : ℝ) (uHat vHat AyyHat : ℝ → ℂ) :
    shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 2 y =
      -(Wi : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y := by
  rw [shearSource_two, deriv_baseAxy_eq_shear']; push_cast; ring

/-- Exact formula for $S_4 = 2 g^2 i k Wi^2 \hat{v} + i k \hat{v}$. -/
theorem largeWi_shearSource_three (Wi k y : ℝ) (uHat vHat AyyHat : ℝ → ℂ) :
    shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 3 y =
      2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) * (Wi : ℂ) ^ 2 * vHat y +
        Complex.I * (k : ℂ) * vHat y := by
  rw [shearSource_three, baseAxx_eq_shear]; push_cast; ring

private lemma stress_step {β k y : ℝ} {σ : ℂ}
    (hS : convectiveRate k σ poiseuilleBaseVel y ≠ 0) {src : ℝ → ℂ} {a b d : ℤ} (c : ℂ)
    (hbd : b ≤ d) (had : a - 1 ≤ d)
    (hs : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) ^ (a + 1) * c) =O[atTop] (fun Wi : ℝ ↦ Wi ^ (b + 1))) :
    (fun Wi : ℝ ↦
      (((1 - β) / Wi : ℝ) : ℂ) * (src Wi / responseFactor Wi k σ poiseuilleBaseVel y) -
        ((1 - β : ℝ) : ℂ) * (Wi : ℂ) ^ a * (c / convectiveRate k σ poiseuilleBaseVel y))
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ d) := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  have hdiv : (fun Wi : ℝ ↦ src Wi / (Wi : ℂ) - (Wi : ℂ) ^ a * c)
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ b) := by
    refine (isBigO_div_wi_largeWi hs).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Wi (hWi : 0 < Wi)
    have hWiC : (Wi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWi.ne'
    rw [zpow_add₀ hWiC a 1, zpow_one]; field_simp [hWiC]
  have h1 := (isBigO_mul_zpow_largeWi hdiv (responseFactor_inv_largeWi_order hS)).trans
    (zpow_isBigO_zpow_largeWi (by omega : b + 0 ≤ d))
  have h2 := (isBigO_mul_zpow_largeWi (complex_zpow_mul_isBigO_largeWi a c)
    (responseFactor_inv_largeWi_oneTerm hS)).trans
    (zpow_isBigO_zpow_largeWi (by omega : a + -1 ≤ d))
  refine ((h1.add h2).const_mul_left ((1 - β : ℝ) : ℂ)).congr_left fun Wi ↦ ?_
  change ((1 - β : ℝ) : ℂ) * ((src Wi / (Wi : ℂ) - (Wi : ℂ) ^ a * c) *
      (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ +
      (Wi : ℂ) ^ a * c * ((responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ - S⁻¹)) = _
  rw [Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

private lemma stress_order_wi {β k y : ℝ} {σ : ℂ}
    (hS : convectiveRate k σ poiseuilleBaseVel y ≠ 0) {src : ℝ → ℂ} (c : ℂ)
    (hs : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) ^ 2 * c) =O[atTop] (fun Wi : ℝ ↦ Wi)) :
    (fun Wi : ℝ ↦ (((1 - β) / Wi : ℝ) : ℂ) * (src Wi / responseFactor Wi k σ poiseuilleBaseVel y) -
        ((1 - β : ℝ) : ℂ) * (Wi : ℂ) * (c / convectiveRate k σ poiseuilleBaseVel y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (stress_step (β := β) (src := src) (a := 1) (b := 0) (d := 0) hS c le_rfl le_rfl (hs.congr'
    (Eventually.of_forall fun Wi ↦ by
      dsimp only; rw [show (Wi : ℂ) ^ (1 + 1 : ℤ) = (Wi : ℂ) ^ 2 by norm_cast])
    (Eventually.of_forall fun Wi ↦ (zpow_one Wi).symm))).congr'
    (Eventually.of_forall fun Wi ↦ by dsimp only; simp only [zpow_one])
    (Eventually.of_forall fun _ ↦ zpow_zero _)

private lemma stress_order_one {β k y : ℝ} {σ : ℂ}
    (hS : convectiveRate k σ poiseuilleBaseVel y ≠ 0) {src : ℝ → ℂ} (c : ℂ)
    (hs : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) * c) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun Wi : ℝ ↦ (((1 - β) / Wi : ℝ) : ℂ) * (src Wi / responseFactor Wi k σ poiseuilleBaseVel y) -
        ((1 - β : ℝ) : ℂ) * (c / convectiveRate k σ poiseuilleBaseVel y))
      =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) :=
  (stress_step (β := β) (src := src) (a := 0) (b := -1) (d := -1) hS c le_rfl le_rfl (hs.congr'
    (Eventually.of_forall fun Wi ↦ by dsimp only; simp only [zero_add, zpow_one])
    (Eventually.of_forall fun Wi : ℝ ↦ (zpow_zero Wi).symm))).congr'
    (Eventually.of_forall fun Wi ↦ by dsimp only; simp only [zpow_zero, mul_one])
    (Eventually.of_forall fun Wi ↦ zpow_neg_one Wi)

/-- Large-$Wi$ expansion $\hat{\tau}_N^{(1)} =
(1 - \beta) Wi \frac{4 g^3 i k}{\Sigma^2} \hat{v} + O(1)$. -/
theorem largeWi_pathwayNormalStress_zero {y₁ y₂ β k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ}
    {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ} (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 0 y -
      ((1 - β : ℝ) : ℂ) * (Wi : ℂ) *
        (4 * (poiseuilleBaseShear y : ℂ) ^ 3 * (Complex.I * (k : ℂ)) * vHat y /
          convectiveRate k σ poiseuilleBaseVel y ^ 2))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let c := 4 * (poiseuilleBaseShear y : ℂ) ^ 3 * (Complex.I * (k : ℂ)) /
    convectiveRate k σ poiseuilleBaseVel y * vHat y
  exact (stress_order_wi (β := β) hSigma c ((largeWi_normalSource_zero hy hSigma hconf).congr_left
    fun Wi ↦ by simp only [c]; ring)).congr_left fun Wi ↦ by
    rw [pathwayNormalStress_apply]; simp only [c, sq]; ring

/-- Large-$Wi$ expansion $\hat{\tau}_N^{(2)} =
2(1 - \beta) \frac{g}{\Sigma} (D\hat{u} - i k \hat{v}) + O(Wi^{-1})$. -/
theorem largeWi_pathwayNormalStress_one (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AxyHat : ℝ → ℝ → ℂ) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 1 y -
      2 * ((1 - β : ℝ) : ℂ) * ((poiseuilleBaseShear y : ℂ) /
        convectiveRate k σ poiseuilleBaseVel y) *
        (deriv uHat y - Complex.I * (k : ℂ) * vHat y))
      =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) := by
  let c := 2 * (poiseuilleBaseShear y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y)
  let src : ℝ → ℂ := fun Wi ↦ normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
    (baseAyy Wi) uHat vHat (AxyHat Wi) 1 y
  have hs : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) * c) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_zero (E' := ℂ) (fun _ : ℝ ↦ (1 : ℝ)) atTop).congr_left fun Wi ↦
      (sub_eq_zero.mpr (by
        dsimp only [src]; rw [largeWi_normalSource_one]; simp only [c]; ring)).symm
  exact (stress_order_one (β := β) hSigma c hs).congr_left fun Wi ↦ by
    rw [pathwayNormalStress_apply]; simp only [src, c]; ring

/-- Large-$Wi$ expansion $\hat{\tau}_N^{(3)} =
-4(1 - \beta) Wi \frac{g^2}{\Sigma} D\hat{v} + O(1)$. -/
theorem largeWi_pathwayNormalStress_two (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AxyHat : ℝ → ℝ → ℂ) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 2 y -
      (-4 * ((1 - β : ℝ) : ℂ) * (Wi : ℂ) *
        ((poiseuilleBaseShear y : ℂ) ^ 2 / convectiveRate k σ poiseuilleBaseVel y) *
        deriv vHat y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let c := -4 * (poiseuilleBaseShear y : ℂ) ^ 2 * deriv vHat y
  have hs : (fun Wi : ℝ ↦ normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AxyHat Wi) 2 y - (Wi : ℂ) ^ 2 * c) =O[atTop] (fun Wi : ℝ ↦ Wi) :=
    ((complex_zpow_mul_isBigO_largeWi 0 (-4 * deriv vHat y)).trans
      (zpow_isBigO_zpow_largeWi (by norm_num : (0 : ℤ) ≤ 1))).congr'
      (Eventually.of_forall fun Wi ↦ by
        dsimp only; rw [normalSource_two, baseAxx_eq_shear, baseAyy_apply]
        simp only [c, zpow_zero, one_mul]; push_cast; ring)
      (Eventually.of_forall fun Wi ↦ zpow_one Wi)
  exact (stress_order_wi (β := β) hSigma c hs).congr_left fun Wi ↦ by
    rw [pathwayNormalStress_apply]; simp only [c]; ring

/-- Large-$Wi$ expansion $\hat{\tau}_N^{(4)} =
-4(1 - \beta) Wi \frac{g g'}{\Sigma} \hat{v} + O(1)$. -/
theorem largeWi_pathwayNormalStress_three (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AxyHat : ℝ → ℝ → ℂ) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 3 y -
      (-4 * ((1 - β : ℝ) : ℂ) * (Wi : ℂ) *
        ((poiseuilleBaseShear y : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) /
          convectiveRate k σ poiseuilleBaseVel y) * vHat y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let c := -4 * (poiseuilleBaseShear y : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y
  let src : ℝ → ℂ := fun Wi ↦ normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
    (baseAyy Wi) uHat vHat (AxyHat Wi) 3 y
  have hs : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) ^ 2 * c) =O[atTop] (fun Wi : ℝ ↦ Wi) :=
    (isBigO_zero (E' := ℂ) (fun Wi : ℝ ↦ Wi) atTop).congr_left fun Wi ↦
      (sub_eq_zero.mpr (by
        dsimp only [src]; rw [largeWi_normalSource_three]; simp only [c]; ring)).symm
  exact (stress_order_wi (β := β) hSigma c hs).congr_left fun Wi ↦ by
    rw [pathwayNormalStress_apply]; simp only [src, c]; ring

/-- Large-$Wi$ asymptotic ordering of the normal-stress pathways:
$\hat{\tau}_N^{(1)}, \hat{\tau}_N^{(3)}, \hat{\tau}_N^{(4)} = O(Wi)$ and
$\hat{\tau}_N^{(2)} = O(1)$. -/
theorem largeWi_normalStress_ordering {y₁ y₂ β k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ}
    {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ} (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 0 y) =O[atTop] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 2 y) =O[atTop] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 3 y) =O[atTop] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 1 y) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let g : ℂ := (poiseuilleBaseShear y : ℂ); let g' : ℂ := ((deriv poiseuilleBaseShear y : ℝ) : ℂ)
  let S : ℂ := convectiveRate k σ poiseuilleBaseVel y; let b : ℂ := ((1 - β : ℝ) : ℂ)
  exact ⟨isBigO_wi_of_sub (b * (4 * g ^ 3 * (Complex.I * (k : ℂ)) * vHat y / S ^ 2))
      ((largeWi_pathwayNormalStress_zero (β := β) hy hSigma hconf).congr_left fun Wi ↦ by
        simp only [b, g, S]; ring),
    isBigO_wi_of_sub (-4 * b * (g ^ 2 / S) * deriv vHat y)
      ((largeWi_pathwayNormalStress_two β k y σ uHat vHat AxyHat hSigma).congr_left fun Wi ↦ by
        simp only [b, g, S]; ring),
    isBigO_wi_of_sub (-4 * b * (g * g' / S) * vHat y)
      ((largeWi_pathwayNormalStress_three β k y σ uHat vHat AxyHat hSigma).congr_left fun Wi ↦ by
        simp only [b, g, g', S]; ring),
    isBigO_one_of_sub (2 * b * (g / S) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y))
      ((largeWi_pathwayNormalStress_one β k y σ uHat vHat AxyHat hSigma).congr_left fun Wi ↦ by
        simp only [b, g, S])⟩

/-- Large-$Wi$ expansion $\hat{\tau}_S^{(1)} =
2(1 - \beta) \frac{g^2 i k}{\Sigma^2} \hat{v} + O(Wi^{-1})$. -/
theorem largeWi_pathwayShearStress_zero {y₁ y₂ β k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ}
    {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ} (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 0 y -
      2 * ((1 - β : ℝ) : ℂ) *
        ((poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
          convectiveRate k σ poiseuilleBaseVel y ^ 2) * vHat y)
      =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) := by
  let c := 2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
    convectiveRate k σ poiseuilleBaseVel y * vHat y
  exact (stress_order_one (β := β) hSigma c ((largeWi_shearSource_zero hy hSigma hconf).congr_left
    fun Wi ↦ by simp only [c]; ring)).congr_left fun Wi ↦ by
    rw [pathwayShearStress_apply]; simp only [c, sq]; ring

/-- Large-$Wi$ expansion $\hat{\tau}_S^{(2)} =
(1 - \beta) \frac{D\hat{u}}{Wi\,\Sigma} + O(Wi^{-2})$. -/
theorem largeWi_pathwayShearStress_one (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AyyHat : ℝ → ℝ → ℂ) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 1 y -
      ((1 - β : ℝ) : ℂ) * (deriv uHat y /
        ((Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y)))
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-2 : ℤ)) := by
  have hs : (fun Wi : ℝ ↦ shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AyyHat Wi) 1 y - (Wi : ℂ) ^ (-1 + 1 : ℤ) * deriv uHat y)
      =O[atTop] (fun Wi : ℝ ↦ Wi ^ (-2 + 1 : ℤ)) :=
    (isBigO_zero _ _).congr_left fun Wi ↦ by
      rw [largeWi_shearSource_one]; simp only [neg_add_cancel, zpow_zero, one_mul, sub_self]
  exact (stress_step hSigma (deriv uHat y) le_rfl le_rfl hs).congr_left fun Wi ↦ by
    rw [pathwayShearStress_apply]; simp only [zpow_neg_one, div_eq_mul_inv, mul_inv]; ring

/-- Large-$Wi$ expansion $\hat{\tau}_S^{(3)} =
-(1 - \beta) \frac{g'}{\Sigma} \hat{v} + O(Wi^{-1})$. -/
theorem largeWi_pathwayShearStress_two (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AyyHat : ℝ → ℝ → ℂ) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 2 y -
      (-((1 - β : ℝ) : ℂ) * (((deriv poiseuilleBaseShear y : ℝ) : ℂ) /
        convectiveRate k σ poiseuilleBaseVel y) * vHat y))
      =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) := by
  let c := -((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y
  let src : ℝ → ℂ := fun Wi ↦ shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
    (baseAyy Wi) uHat vHat (AyyHat Wi) 2 y
  have hs : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) * c) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_zero (E' := ℂ) (fun _ : ℝ ↦ (1 : ℝ)) atTop).congr_left fun Wi ↦
      (sub_eq_zero.mpr (by
        dsimp only [src]; rw [largeWi_shearSource_two]; simp only [c]; ring)).symm
  exact (stress_order_one (β := β) hSigma c hs).congr_left fun Wi ↦ by
    rw [pathwayShearStress_apply]; simp only [src, c]; ring

/-- Large-$Wi$ expansion $\hat{\tau}_S^{(4)} =
2(1 - \beta) Wi \frac{g^2 i k}{\Sigma} \hat{v} + O(1)$. -/
theorem largeWi_pathwayShearStress_three (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AyyHat : ℝ → ℝ → ℂ) (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 3 y -
      2 * ((1 - β : ℝ) : ℂ) * (Wi : ℂ) *
        ((poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) /
          convectiveRate k σ poiseuilleBaseVel y) * vHat y)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let c := 2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) * vHat y
  have hs : (fun Wi : ℝ ↦ shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AyyHat Wi) 3 y - (Wi : ℂ) ^ 2 * c) =O[atTop] (fun Wi : ℝ ↦ Wi) :=
    ((complex_zpow_mul_isBigO_largeWi 0 (Complex.I * (k : ℂ) * vHat y)).trans
      (zpow_isBigO_zpow_largeWi (by norm_num : (0 : ℤ) ≤ 1))).congr'
      (Eventually.of_forall fun Wi ↦ by
        dsimp only; rw [largeWi_shearSource_three]; simp only [c, zpow_zero, one_mul]; ring)
      (Eventually.of_forall fun Wi ↦ zpow_one Wi)
  exact (stress_order_wi (β := β) hSigma c hs).congr_left fun Wi ↦ by
    rw [pathwayShearStress_apply]; simp only [c]; ring

/-- Large-$Wi$ asymptotic ordering of the shear-stress pathways:
$\hat{\tau}_S^{(4)} = O(Wi)$, $\hat{\tau}_S^{(1)}, \hat{\tau}_S^{(3)} = O(1)$, and
$\hat{\tau}_S^{(2)} = O(Wi^{-1})$. -/
theorem largeWi_shearStress_ordering {y₁ y₂ β k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ}
    {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ} (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 3 y) =O[atTop] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 0 y) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 2 y) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 1 y) =O[atTop] (fun Wi : ℝ ↦ Wi⁻¹) := by
  let g : ℂ := (poiseuilleBaseShear y : ℂ); let g' : ℂ := ((deriv poiseuilleBaseShear y : ℝ) : ℂ)
  let S : ℂ := convectiveRate k σ poiseuilleBaseVel y; let b : ℂ := ((1 - β : ℝ) : ℂ)
  exact ⟨isBigO_wi_of_sub (2 * b * (g ^ 2 * (Complex.I * (k : ℂ)) / S) * vHat y)
      ((largeWi_pathwayShearStress_three β k y σ uHat vHat AyyHat hSigma).congr_left fun Wi ↦ by
        simp only [b, g, S]; ring),
    isBigO_one_of_sub (2 * b * (g ^ 2 * (Complex.I * (k : ℂ)) / S ^ 2) * vHat y)
      ((largeWi_pathwayShearStress_zero (β := β) hy hSigma hconf).congr_left fun Wi ↦ by
        simp only [b, g, S]),
    isBigO_one_of_sub (-b * (g' / S) * vHat y)
      ((largeWi_pathwayShearStress_two β k y σ uHat vHat AyyHat hSigma).congr_left fun Wi ↦ by
        simp only [b, g', S]),
    isBigO_inv_of_sub (b * (deriv uHat y / S))
      ((largeWi_pathwayShearStress_one β k y σ uHat vHat AyyHat hSigma).congr_left fun Wi ↦ by
        simp only [b, S]; ring)⟩

/-! ### 4. Combined Total Polymer Stresses -/

section
variable {y₁ y₂ β k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ} {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ}

/-- Large-$Wi$ expansion of $\hat{\tau}_{p,xx} - \hat{\tau}_{p,yy} = (1 - \beta) Wi
\left(\frac{4 g^3 i k}{\Sigma^2}\hat{v} - \frac{4 g^2}{\Sigma} D\hat{v} -
\frac{4 g g'}{\Sigma} \hat{v}\right) + O(1)$. -/
theorem largeWi_totalNormalStress (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦
      (polymerStressComp β Wi (AxxHat Wi y) - polymerStressComp β Wi (AyyHat Wi y)) -
        ((1 - β : ℝ) : ℂ) * (Wi : ℂ) *
          (4 * (poiseuilleBaseShear y : ℂ) ^ 3 * (Complex.I * (k : ℂ)) * vHat y /
              convectiveRate k σ poiseuilleBaseVel y ^ 2 -
            4 * (poiseuilleBaseShear y : ℂ) ^ 2 * deriv vHat y /
              convectiveRate k σ poiseuilleBaseVel y -
            4 * (poiseuilleBaseShear y : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y /
              convectiveRate k σ poiseuilleBaseVel y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h0 := largeWi_pathwayNormalStress_zero (β := β) hy hSigma hconf
  have h1 := (largeWi_normalStress_ordering (β := β) hy hSigma hconf).2.2.2
  have h2 := largeWi_pathwayNormalStress_two β k y σ uHat vHat AxyHat hSigma
  have h3 := largeWi_pathwayNormalStress_three β k y σ uHat vHat AxyHat hSigma
  refine (((h0.add h1).add h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [hconf, eventually_responseFactor_bounds_largeWi k σ y hSigma] with
    Wi hc ⟨_, _, hlam⟩
  rw [pathwayNormalStress_sum hc hy hlam, Fin.sum_univ_four]; ring

/-- Large-$Wi$ expansion of $\hat{\tau}_{p,xy} =
2(1 - \beta) Wi \frac{g^2 i k}{\Sigma} \hat{v} + O(1)$. -/
theorem largeWi_totalShearStress (hy : y ∈ Icc y₁ y₂)
    (hSigma : convectiveRate k σ poiseuilleBaseVel y ≠ 0)
    (hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat
      (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦
      polymerStressComp β Wi (AxyHat Wi y) -
        2 * ((1 - β : ℝ) : ℂ) * (Wi : ℂ) *
          ((poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ)) * vHat y /
            convectiveRate k σ poiseuilleBaseVel y))
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hord := largeWi_shearStress_ordering (β := β) hy hSigma hconf
  have h1 : (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 1 y)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hord.2.2.2.congr_right fun Wi ↦ (zpow_neg_one Wi).symm).trans
      (zpow_isBigO_zpow_largeWi (by norm_num : (-1 : ℤ) ≤ 0))).congr_right
      fun Wi : ℝ ↦ zpow_zero Wi
  have h3 := largeWi_pathwayShearStress_three β k y σ uHat vHat AyyHat hSigma
  refine (((hord.2.1.add h1).add hord.2.2.1).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [hconf, eventually_responseFactor_bounds_largeWi k σ y hSigma] with
    Wi hc ⟨_, _, hlam⟩
  rw [pathwayShearStress_sum hc hy hlam, Fin.sum_univ_four]; ring
end

/-! ### 5. Convective-Matching and Critical-Layer Breakdown -/

/-- Neutral-mode convective rate $\Sigma(y) = i k (\bar{U}(y) - c)$ when $\sigma_r = 0$,
$k \neq 0$. -/
theorem convectiveRate_neutral_eq {k : ℝ} (hk : k ≠ 0) {σ : ℂ} (hre : σ.re = 0)
    (Ubar : ℝ → ℝ) (y : ℝ) :
    convectiveRate k σ Ubar y = Complex.I * (k : ℂ) * ((Ubar y - phaseSpeed k σ : ℝ) : ℂ) := by
  rw [convectiveRate_eq_phaseSpeed hk, hre, Complex.ofReal_zero, zero_add]

/-- At a neutral critical layer $\bar{U}(y_c) = c$, $\Sigma(y_c) = 0$ and
$\Lambda(y_c) = Wi^{-1}$. -/
theorem convectiveRate_at_neutral_criticalLayer {k : ℝ} (hk : k ≠ 0) {σ : ℂ} (hre : σ.re = 0)
    (Wi yc : ℝ) (hc : poiseuilleBaseVel yc = phaseSpeed k σ) :
    convectiveRate k σ poiseuilleBaseVel yc = 0 ∧
    responseFactor Wi k σ poiseuilleBaseVel yc = ((Wi⁻¹ : ℝ) : ℂ) := by
  have hS : convectiveRate k σ poiseuilleBaseVel yc = 0 := by
    rw [convectiveRate_neutral_eq hk hre, hc, sub_self, Complex.ofReal_zero, mul_zero]
  exact ⟨hS, by rw [responseFactor_apply, hS, zero_add]⟩

/-- At a neutral critical layer $\bar{U}(y_c) = c$, $\Lambda(y_c)^{-1} = Wi$. -/
theorem responseFactor_inv_at_neutral_criticalLayer {k : ℝ} (hk : k ≠ 0) {σ : ℂ}
    (hre : σ.re = 0) (Wi yc : ℝ) (hc : poiseuilleBaseVel yc = phaseSpeed k σ) :
    (responseFactor Wi k σ poiseuilleBaseVel yc)⁻¹ = (Wi : ℂ) := by
  rw [(convectiveRate_at_neutral_criticalLayer hk hre Wi yc hc).2, Complex.ofReal_inv, inv_inv]

/-- At a neutral critical layer $\bar{U}(y_c) = c$ with $Wi \neq 0$,
$\hat{\tau}_S^{(2)}(y_c) = (1 - \beta) D\hat{u}(y_c)$ stays $O(1)$ instead of $O(Wi^{-1})$. -/
theorem pathwayShearStress_one_at_neutral_criticalLayer {β Wi k yc : ℝ}
    (hWi : Wi ≠ 0) (hk : k ≠ 0) {σ : ℂ} (hre : σ.re = 0)
    (hc : poiseuilleBaseVel yc = phaseSpeed k σ) (uHat vHat AyyHat : ℝ → ℂ) :
    pathwayShearStress β Wi k σ poiseuilleBaseVel
        (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 1 yc =
      ((1 - β : ℝ) : ℂ) * deriv uHat yc := by
  rw [pathwayShearStress_apply, largeWi_shearSource_one,
    (convectiveRate_at_neutral_criticalLayer hk hre Wi yc hc).2]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hWi]

/-- On any solution to `SatisfiesLinearizedConformationOn` at a neutral critical layer with
$Wi \neq 0$, $\hat{A}_{yy}(y_c) = 2 Wi D\hat{v}(y_c) + 2 Wi^2 g(y_c) i k \hat{v}(y_c)$. -/
theorem AyyHat_at_neutral_criticalLayer {y₁ y₂ Wi k yc : ℝ} (hy : yc ∈ Icc y₁ y₂)
    (hWi : Wi ≠ 0) (hk : k ≠ 0) {σ : ℂ} (hre : σ.re = 0)
    (hc : poiseuilleBaseVel yc = phaseSpeed k σ) {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ
      poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AxxHat AxyHat AyyHat) :
    AyyHat yc = 2 * (Wi : ℂ) * deriv vHat yc +
      2 * (Wi : ℂ) ^ 2 * (poiseuilleBaseShear yc : ℂ) * (Complex.I * (k : ℂ) * vHat yc) := by
  rw [satisfiesLinearizedConformationOn_iff] at hconf
  have hyy := (hconf yc hy).2.2
  rw [responseFactor_eq_sum, (convectiveRate_at_neutral_criticalLayer hk hre Wi yc hc).2,
    baseAxy_eq_shear, baseAyy_apply] at hyy
  have hA := congr_arg (fun z ↦ (Wi : ℂ) * z) hyy
  push_cast at hA
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hWi), one_mul] at hA
  rw [hA]; ring

/-- A Poiseuille critical layer $y_c \in [0, 2]$ with $\bar{U}(y_c) = c$ exists iff
$c \in [0, 1]$. -/
theorem poiseuille_criticalLayer_exists_iff (c : ℝ) :
    (∃ yc ∈ Icc (0 : ℝ) 2, poiseuilleBaseVel yc = c) ↔ c ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨yc, hyc, rfl⟩; rw [poiseuilleBaseVel_apply]
    exact ⟨by nlinarith [hyc.1, hyc.2], by nlinarith [sq_nonneg (yc - 1)]⟩
  · rintro ⟨hc0, hc1⟩
    let s := Real.sqrt (1 - c)
    have hs1 : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    refine ⟨1 - s, ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - c)]⟩, ?_⟩
    rw [poiseuilleBaseVel_apply]
    calc (1 - s) * (2 - (1 - s)) = 1 - s ^ 2 := by ring
      _ = 1 - (1 - c) := by rw [Real.sq_sqrt (by linarith)]
      _ = c := by ring

/-! ### 6. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity of the large-$Wi$ asymptotic hypotheses and total stress expansions on
`[0, 2]` at $y = 1/2$, $\beta = 1/2$, $k = 1$, $\sigma = 0$. -/
theorem largeWi_asymptotics_witness :
    ∃ (uHat vHat : ℝ → ℂ) (AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ),
      uHat (1 / 2) ≠ 0 ∧ vHat (1 / 2) ≠ 0 ∧
      convectiveRate 1 0 poiseuilleBaseVel (1 / 2) ≠ 0 ∧
      IsDivergenceFreeModeOn 0 2 1 uHat vHat ∧
      (∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn 0 2 Wi 1 0
        poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
        uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) ∧
      ((fun Wi : ℝ ↦
        (polymerStressComp (1 / 2) Wi (AxxHat Wi (1 / 2)) -
          polymerStressComp (1 / 2) Wi (AyyHat Wi (1 / 2))) -
          ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (Wi : ℂ) *
            (4 * (poiseuilleBaseShear (1 / 2) : ℂ) ^ 3 * (Complex.I * ((1 : ℝ) : ℂ)) *
                vHat (1 / 2) / convectiveRate 1 0 poiseuilleBaseVel (1 / 2) ^ 2 -
              4 * (poiseuilleBaseShear (1 / 2) : ℂ) ^ 2 * deriv vHat (1 / 2) /
                convectiveRate 1 0 poiseuilleBaseVel (1 / 2) -
              4 * (poiseuilleBaseShear (1 / 2) : ℂ) *
                ((deriv poiseuilleBaseShear (1 / 2) : ℝ) : ℂ) * vHat (1 / 2) /
                convectiveRate 1 0 poiseuilleBaseVel (1 / 2)))
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
      ((fun Wi : ℝ ↦
        polymerStressComp (1 / 2) Wi (AxyHat Wi (1 / 2)) -
          2 * ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (Wi : ℂ) *
            ((poiseuilleBaseShear (1 / 2) : ℂ) ^ 2 * (Complex.I * ((1 : ℝ) : ℂ)) * vHat (1 / 2) /
              convectiveRate 1 0 poiseuilleBaseVel (1 / 2)))
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) *
        (4 * (poiseuilleBaseShear (1 / 2) : ℂ) ^ 3 * (Complex.I * ((1 : ℝ) : ℂ)) * vHat (1 / 2) /
            convectiveRate 1 0 poiseuilleBaseVel (1 / 2) ^ 2 -
          4 * (poiseuilleBaseShear (1 / 2) : ℂ) ^ 2 * deriv vHat (1 / 2) /
            convectiveRate 1 0 poiseuilleBaseVel (1 / 2) -
          4 * (poiseuilleBaseShear (1 / 2) : ℂ) * ((deriv poiseuilleBaseShear (1 / 2) : ℝ) : ℂ) *
            vHat (1 / 2) / convectiveRate 1 0 poiseuilleBaseVel (1 / 2)) ≠ 0 ∧
      2 * ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((poiseuilleBaseShear (1 / 2) : ℂ) ^ 2 * (Complex.I * ((1 : ℝ) : ℂ)) * vHat (1 / 2) /
          convectiveRate 1 0 poiseuilleBaseVel (1 / 2)) ≠ 0 := by
  let uHat : ℝ → ℂ := fun y ↦ (y : ℂ) + 1
  let vHat : ℝ → ℂ := fun y ↦ 1 - Complex.I * ((y : ℂ) ^ 2 / 2 + (y : ℂ))
  let lam : ℝ → ℝ → ℂ := fun Wi y ↦ responseFactor Wi 1 0 poiseuilleBaseVel y
  have hlam_ne : ∀ Wi : ℝ, 0 < Wi → ∀ y : ℝ, lam Wi y ≠ 0 := fun Wi hWi y h0 ↦ by
    have hre : (lam Wi y).re = 0 := by rw [h0, Complex.zero_re]
    simp only [lam, responseFactor_apply, convectiveRate_apply, Complex.add_re, zero_add,
      Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_self] at hre
    linarith [inv_pos.mpr hWi]
  let AyyHat : ℝ → ℝ → ℂ := fun Wi y ↦ (2 * (baseAxy Wi y : ℂ) * (Complex.I * (1 : ℝ) * vHat y) +
    2 * (baseAyy Wi y : ℂ) * deriv vHat y) / lam Wi y
  let AxyHat : ℝ → ℝ → ℂ := fun Wi y ↦ (((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AyyHat Wi y +
    (baseAyy Wi y : ℂ) * deriv uHat y - vHat y * ((deriv (baseAxy Wi) y : ℝ) : ℂ) +
    (baseAxx Wi y : ℂ) * (Complex.I * (1 : ℝ) * vHat y)) / lam Wi y
  let AxxHat : ℝ → ℝ → ℂ := fun Wi y ↦ (2 * ((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AxyHat Wi y +
    2 * (baseAxy Wi y : ℂ) * deriv uHat y - 2 * (baseAxx Wi y : ℂ) * deriv vHat y -
    vHat y * ((deriv (baseAxx Wi) y : ℝ) : ℂ)) / lam Wi y
  have hdv : ∀ y : ℝ, deriv vHat y = -Complex.I * ((y : ℂ) + 1) := fun y ↦ by
    have hid := (hasDerivAt_id y).ofReal_comp
    have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 / 2 + (s : ℂ))
        ((2 * (y : ℂ) ^ 1 * 1) / 2 + 1) y := ((hid.pow 2).div_const (2 : ℂ)).add hid
    convert ((hasDerivAt_const y (1 : ℂ)).sub (hsq.const_mul Complex.I)).deriv using 1; ring
  have hdiv : IsDivergenceFreeModeOn 0 2 1 uHat vHat := by
    rw [isDivergenceFreeModeOn_iff]; intro y _
    simp only [uHat, hdv y, Complex.ofReal_one, mul_one]; ring
  have hconf : ∀ᶠ Wi in atTop, SatisfiesLinearizedConformationOn 0 2 Wi 1 0 poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Wi (hWi : 0 < Wi)
    rw [satisfiesLinearizedConformationOn_iff]; intro y _; rw [responseFactor_eq_sum]
    exact ⟨mul_div_cancel₀ _ (hlam_ne Wi hWi y), mul_div_cancel₀ _ (hlam_ne Wi hWi y),
      mul_div_cancel₀ _ (hlam_ne Wi hWi y)⟩
  have hy_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have hS_val : convectiveRate 1 0 poiseuilleBaseVel (1 / 2) = Complex.I * (3 / 4 : ℂ) := by
    simp [convectiveRate_apply, poiseuilleBaseVel_apply]; ring
  have hS_ne : convectiveRate 1 0 poiseuilleBaseVel (1 / 2) ≠ 0 := by
    rw [hS_val]; intro h; have := congr_arg Complex.im h; norm_num at this
  have hv_val : vHat (1 / 2) = 1 - Complex.I * (5 / 8 : ℂ) := by simp [vHat]; ring
  have hdv_val : deriv vHat (1 / 2) = -Complex.I * (3 / 2 : ℂ) := by rw [hdv]; norm_num
  have hg_val : poiseuilleBaseShear (1 / 2) = 1 := by simp [poiseuilleBaseShear_apply]; norm_num
  refine ⟨uHat, vHat, AxxHat, AxyHat, AyyHat, by simp [uHat]; norm_num,
    by rw [hv_val]; intro h; have := congr_arg Complex.re h; norm_num at this,
    hS_ne, hdiv, hconf, largeWi_totalNormalStress hy_half hS_ne hconf,
    largeWi_totalShearStress hy_half hS_ne hconf, ?_, ?_⟩
  · rw [hS_val, hv_val, hdv_val, hg_val, deriv_poiseuilleBaseShear]
    intro h; have hre := congr_arg Complex.re h
    simp only [Complex.ofReal_one, one_pow, Complex.ofReal_neg, Complex.ofReal_ofNat] at hre
    rw [show (Complex.I * (3 / 4 : ℂ)) ^ 2 = -9 / 16 by
      rw [sq]; ring_nf; simp [Complex.I_sq]; ring] at hre
    norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hre
  · rw [hS_val, hv_val, hg_val]
    intro h; have hre := congr_arg Complex.re h
    norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hre

end Papers.arxiv_2610_02474
