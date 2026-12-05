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
public import Mathlib.Order.Filter.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Small-Weissenberg Asymptotic Pathway Expansions

Formalizes the small-$Wi$ asymptotic regime (`Wi → 0⁺`) of the linearized Oldroyd-B constitutive
pathways on Poiseuille flow (Section 3.4.3 `eq:small_Wi_response`--`eq:small_Wi_work` and
Appendix B.5 `eq:app_small_response`--`eq:app_small_total_stresses` of
`FLMguide.tex`, `arXiv:2610.02474v1`) under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open Asymptotics Filter Set

local notation "𝓝₀" => nhdsWithin (0 : ℝ) (Ioi 0)

/-! ### 1. Asymptotic Helpers and Response-Factor Expansion -/

private lemma pow_isBigO_pow (m n : ℕ) (hmn : m ≤ n) :
    (fun Wi : ℝ ↦ Wi ^ n) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ m) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with Wi hWi
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hWi.1.le _),
    abs_of_nonneg (pow_nonneg hWi.1.le _)]
  exact pow_le_pow_of_le_one hWi.1.le hWi.2.le hmn
private lemma pow_isBigO_id (n : ℕ) (hn : 1 ≤ n) :
    (fun Wi : ℝ ↦ Wi ^ n) =O[𝓝₀] (fun Wi ↦ Wi) :=
  (pow_isBigO_pow 1 n hn).congr_right fun _ ↦ pow_one _
private lemma pow_isBigO_one (n : ℕ) :
    (fun Wi : ℝ ↦ Wi ^ n) =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (pow_isBigO_pow 0 n (Nat.zero_le n)).congr_right fun _ ↦ pow_zero _
private lemma c_mul_pow_isBigO (n : ℕ) (c : ℂ) :
    (fun Wi : ℝ ↦ (Wi : ℂ) ^ n * c) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ n) :=
  IsBigO.of_bound ‖c‖ <| Eventually.of_forall fun Wi ↦ by
    rw [norm_mul, Complex.norm_pow, Complex.norm_real, ← norm_pow, mul_comm]
private lemma c_mul_id_isBigO (c : ℂ) :
    (fun Wi : ℝ ↦ (Wi : ℂ) * c) =O[𝓝₀] (fun Wi ↦ Wi) :=
  (c_mul_pow_isBigO 1 c).congr (fun _ ↦ by rw [pow_one]) (fun _ ↦ by rw [pow_one])
private lemma c_const_isBigO (c : ℂ) :
    (fun _ : ℝ ↦ c) =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (c_mul_pow_isBigO 0 c).congr (fun _ ↦ by rw [pow_zero, one_mul]) (fun _ ↦ by rw [pow_zero])
private lemma isBigO_mul_one {f g : ℝ → ℂ} {n : ℕ}
    (hf : f =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ n)) (hg : g =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun Wi : ℝ ↦ f Wi * g Wi) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ n) :=
  (hf.mul hg).congr_right fun _ ↦ mul_one _
private lemma isBigO_pow_mul_id {f g : ℝ → ℂ} {n : ℕ}
    (hf : f =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ n)) (hg : g =O[𝓝₀] (fun Wi : ℝ ↦ Wi)) :
    (fun Wi : ℝ ↦ f Wi * g Wi) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ (n + 1)) :=
  (hf.mul hg).congr_right fun Wi ↦ (pow_succ Wi n).symm
private lemma isBigO_div_wi {f : ℝ → ℂ} {n : ℕ} (hf : f =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ (n + 1))) :
    (fun Wi : ℝ ↦ f Wi / (Wi : ℂ)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ n) := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, self_mem_nhdsWithin] with Wi hWi (hpos : 0 < Wi)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hpos]
  simpa [Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg (pow_nonneg hpos.le _), pow_succ,
    mul_assoc] using hWi
private lemma isBigO_drop_linear (a b : ℂ) {f : ℝ → ℂ}
    (hf : (fun Wi : ℝ ↦ f Wi - (a + (Wi : ℂ) * b)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2)) :
    (fun Wi : ℝ ↦ f Wi - a) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) :=
  ((hf.trans (pow_isBigO_id 2 (by norm_num))).add (c_mul_id_isBigO b)).congr_left fun _ ↦ by ring
private lemma isBigO_of_sub_linear (b : ℂ) {f : ℝ → ℂ}
    (hf : (fun Wi : ℝ ↦ f Wi - (Wi : ℂ) * b) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2)) :
    f =O[𝓝₀] (fun Wi : ℝ ↦ Wi) :=
  ((hf.trans (pow_isBigO_id 2 (by norm_num))).add (c_mul_id_isBigO b)).congr_left fun _ ↦ by ring
private lemma isBigO_one_of_twoTerm (a b : ℂ) {f : ℝ → ℂ}
    (hf : (fun Wi : ℝ ↦ f Wi - (a + (Wi : ℂ) * b)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2)) :
    f =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (((hf.trans (pow_isBigO_one 2)).add (c_const_isBigO a)).add
    ((c_mul_id_isBigO b).trans ((pow_isBigO_one 1).congr_left fun _ ↦ pow_one _))).congr_left
    fun _ ↦ by ring
private lemma isBigO_drop_sq_linear (a b : ℂ) {f : ℝ → ℂ}
    (hf : (fun Wi : ℝ ↦ f Wi - ((Wi : ℂ) * a + (Wi : ℂ) ^ 2 * b)) =O[𝓝₀] (fun Wi ↦ Wi ^ 3)) :
    (fun Wi : ℝ ↦ f Wi - (Wi : ℂ) * a) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  ((hf.trans (pow_isBigO_pow 2 3 (by norm_num))).add (c_mul_pow_isBigO 2 b)).congr_left
    fun _ ↦ by ring
private lemma isBigO_sub_wi2_of_eq (f : ℝ → ℂ) (c : ℂ) (hf : ∀ Wi : ℝ, f Wi = (Wi : ℂ) * c) :
    (fun Wi : ℝ ↦ f Wi - (Wi : ℂ) * c) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (isBigO_zero (E' := ℂ) (fun Wi : ℝ ↦ Wi ^ 2) 𝓝₀).congr_left fun Wi ↦
    (sub_eq_zero.mpr (hf Wi)).symm
private lemma responseFactor_eq_div (Wi k : ℝ) (σ : ℂ) (y : ℝ) (hWi : (Wi : ℂ) ≠ 0) :
    responseFactor Wi k σ poiseuilleBaseVel y =
      (1 + (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y) / (Wi : ℂ) := by
  rw [responseFactor_apply]; push_cast; field_simp [hWi]; ring
private lemma eventually_responseFactor_bounds (k : ℝ) (σ : ℂ) (y : ℝ) :
    ∀ᶠ Wi in 𝓝₀, (0 : ℝ) < Wi ∧
      (1 / 2 : ℝ) ≤ ‖1 + (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y‖ ∧
      responseFactor Wi k σ poiseuilleBaseVel y ≠ 0 := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * (‖S‖ + 1)))] with Wi hWi
  have hWi0 : 0 < Wi := hWi.1; have hWiC : (Wi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWi0.ne'
  have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖S‖ + 1))).mp hWi.2
  have hmul : ‖(Wi : ℂ) * S‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWi0]; nlinarith [norm_nonneg S]
  have hhalf : (1 / 2 : ℝ) ≤ ‖1 + (Wi : ℂ) * S‖ := by
    have := norm_sub_le (1 + (Wi : ℂ) * S) ((Wi : ℂ) * S)
    simp only [add_sub_cancel_right, norm_one] at this; linarith
  exact ⟨hWi0, hhalf, (responseFactor_eq_div Wi k σ y hWiC) ▸
    div_ne_zero (by rw [← norm_ne_zero_iff]; linarith) hWiC⟩

/-- Three-term small-$Wi$ expansion
$\Lambda^{-1} = Wi - Wi^2 \Sigma + Wi^3 \Sigma^2 + O(Wi^4)$. -/
theorem responseFactor_inv_smallWi_threeTerm (k : ℝ) (σ : ℂ) (y : ℝ) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      ((Wi : ℂ) - (Wi : ℂ) ^ 2 * convectiveRate k σ poiseuilleBaseVel y + (Wi : ℂ) ^ 3 *
        convectiveRate k σ poiseuilleBaseVel y ^ 2)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 4) := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  refine IsBigO.of_bound (2 * ‖S‖ ^ 3) ?_
  filter_upwards [eventually_responseFactor_bounds k σ y] with Wi ⟨hWi0, hhalf, _⟩
  have h1ne : 1 + (Wi : ℂ) * S ≠ 0 := by rw [← norm_ne_zero_iff]; linarith
  have hdiff : (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ - ((Wi : ℂ) - (Wi : ℂ) ^ 2 * S +
      (Wi : ℂ) ^ 3 * S ^ 2) = -((Wi : ℂ) ^ 4 * S ^ 3) / (1 + (Wi : ℂ) * S) := by
    rw [responseFactor_eq_div Wi k σ y (Complex.ofReal_ne_zero.mpr hWi0.ne'), inv_div]
    change (Wi : ℂ) / (1 + (Wi : ℂ) * S) - _ = _; field_simp [h1ne]; ring
  change ‖_‖ ≤ 2 * ‖S‖ ^ 3 * ‖Wi ^ 4‖
  rw [hdiff, norm_div, norm_neg, norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hWi0, abs_of_nonneg (pow_nonneg hWi0.le 4)]
  calc Wi ^ 4 * ‖S‖ ^ 3 / ‖1 + (Wi : ℂ) * S‖ ≤ Wi ^ 4 * ‖S‖ ^ 3 / (1 / 2) := by gcongr
    _ = 2 * ‖S‖ ^ 3 * Wi ^ 4 := by ring

/-- Two-term small-$Wi$ asymptotic expansion $\Lambda^{-1} = Wi(1 - Wi \Sigma + O(Wi^2))$. -/
theorem responseFactor_inv_smallWi (k : ℝ) (σ : ℂ) (y : ℝ) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (Wi : ℂ) * (1 - (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  let S := convectiveRate k σ poiseuilleBaseVel y
  refine (((responseFactor_inv_smallWi_threeTerm k σ y).trans
    (pow_isBigO_pow 3 4 (by norm_num))).add (c_mul_pow_isBigO 3 (S ^ 2))).congr_left fun Wi ↦ by
    change _ = (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ - (Wi : ℂ) * (1 - (Wi : ℂ) * S); ring

private lemma responseFactor_inv_twoTerm (k : ℝ) (σ : ℂ) (y : ℝ) :
    (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ - (Wi : ℂ))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (((responseFactor_inv_smallWi k σ y).trans (pow_isBigO_pow 2 3 (by norm_num))).add
    (c_mul_pow_isBigO 2 (-convectiveRate k σ poiseuilleBaseVel y))).congr_left fun _ ↦ by ring
private lemma wi_responseFactor_inv_twoTerm (k : ℝ) (σ : ℂ) (y : ℝ) :
    (fun Wi : ℝ ↦ ((Wi : ℂ) * responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ -
      (1 - (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  refine (isBigO_div_wi (responseFactor_inv_smallWi k σ y)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Wi (hWi0 : 0 < Wi)
  rw [mul_inv]; field_simp [Complex.ofReal_ne_zero.mpr hWi0.ne']
private lemma wi_responseFactor_inv_oneTerm (k : ℝ) (σ : ℂ) (y : ℝ) :
    (fun Wi : ℝ ↦ ((Wi : ℂ) * responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ - 1)
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi) :=
  (((wi_responseFactor_inv_twoTerm k σ y).trans (pow_isBigO_id 2 (by norm_num))).add
    (c_mul_id_isBigO (-convectiveRate k σ poiseuilleBaseVel y))).congr_left fun _ ↦ by ring
private lemma wi_responseFactor_inv_order (k : ℝ) (σ : ℂ) (y : ℝ) :
    (fun Wi : ℝ ↦ ((Wi : ℂ) * responseFactor Wi k σ poiseuilleBaseVel y)⁻¹)
      =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (((wi_responseFactor_inv_oneTerm k σ y).trans
    ((pow_isBigO_one 1).congr_left fun _ ↦ pow_one _)).add (c_const_isBigO 1)).congr_left
    fun _ ↦ by ring

/-! ### 2. Base Conformation Gradients on Poiseuille Flow -/

/-- Base streamwise conformation $\bar{A}_{xx} = 1 + 2 Wi^2 g^2$. -/
theorem poiseuille_baseAxx_eq (Wi y : ℝ) :
    baseAxx Wi y = 1 + 2 * Wi ^ 2 * poiseuilleBaseShear y ^ 2 := by
  rw [baseAxx_apply, poiseuilleBaseShear_apply]; ring

/-- Base shear conformation $\bar{A}_{xy} = Wi g$. -/
theorem poiseuille_baseAxy_eq (Wi y : ℝ) : baseAxy Wi y = Wi * poiseuilleBaseShear y := by
  rw [baseAxy_apply, poiseuilleBaseShear_apply]; ring

/-- Base wall-normal conformation $\bar{A}_{yy} = 1$. -/
theorem poiseuille_baseAyy_eq (Wi y : ℝ) : baseAyy Wi y = 1 := baseAyy_apply Wi y

/-- Wall-normal derivative of the Poiseuille shear rate $g' = Dg = -2$. -/
theorem poiseuille_baseShear_deriv (y : ℝ) : deriv poiseuilleBaseShear y = -2 :=
  deriv_poiseuilleBaseShear y

/-- Wall-normal derivative $D\bar{A}_{xx} = 4 Wi^2 g g'$ on the Poiseuille base state. -/
theorem deriv_baseAxx_eq_shear (Wi y : ℝ) :
    deriv (baseAxx Wi) y = 4 * Wi ^ 2 * poiseuilleBaseShear y * deriv poiseuilleBaseShear y := by
  rw [deriv_baseAxx, poiseuilleBaseShear_apply, deriv_poiseuilleBaseShear]; ring

/-- Wall-normal derivative $D\bar{A}_{xy} = Wi g'$ on the Poiseuille base state. -/
theorem deriv_baseAxy_eq_shear (Wi y : ℝ) :
    deriv (baseAxy Wi) y = Wi * deriv poiseuilleBaseShear y := by
  rw [deriv_baseAxy, deriv_poiseuilleBaseShear]; ring

/-! ### 3. Perturbation Conformation Expansions -/

private lemma responseFactor_eq_sum (Wi k : ℝ) (σ : ℂ) (y : ℝ) :
    σ + Complex.I * (k : ℂ) * (poiseuilleBaseVel y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ) =
      responseFactor Wi k σ poiseuilleBaseVel y := by
  simp [responseFactor_apply, convectiveRate_apply]

private lemma smallWi_response_decomp {f R : ℝ → ℂ} {c0 c1 : ℂ} {k y : ℝ} {σ : ℂ}
    (hR : R =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2)) (heq : ∀ᶠ Wi in 𝓝₀,
      responseFactor Wi k σ poiseuilleBaseVel y * f Wi = c0 + (Wi : ℂ) * c1 + R Wi) :
    (fun Wi : ℝ ↦ f Wi - ((Wi : ℂ) * c0 + (Wi : ℂ) ^ 2 *
      (c1 - convectiveRate k σ poiseuilleBaseVel y * c0))) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  have hord : (fun Wi : ℝ ↦ (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹) =O[𝓝₀] (fun Wi ↦ Wi) :=
    (((responseFactor_inv_twoTerm k σ y).trans (pow_isBigO_id 2 (by norm_num))).add
      (c_mul_id_isBigO 1)).congr_left fun _ ↦ by ring
  have h3 : (fun Wi : ℝ ↦ ((Wi : ℂ) ^ 1 * 1) *
      ((responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ - (Wi : ℂ))) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) :=
    ((c_mul_pow_isBigO 1 1).mul (responseFactor_inv_twoTerm k σ y)).congr_right
      fun Wi ↦ (by ring : Wi ^ 1 * Wi ^ 2 = Wi ^ 3)
  refine (((isBigO_pow_mul_id hR hord).add
    ((responseFactor_inv_smallWi k σ y).const_mul_left c0)).add
    (h3.const_mul_left c1)).congr' ?_ EventuallyEq.rfl
  filter_upwards [heq, eventually_responseFactor_bounds k σ y] with Wi h ⟨_, _, hlam⟩
  rw [show f Wi = (c0 + (Wi : ℂ) * c1 + R Wi) * (responseFactor Wi k σ poiseuilleBaseVel y)⁻¹ from
    (eq_mul_inv_iff_mul_eq₀ hlam).mpr (by rw [mul_comm]; exact h)]
  simp only [pow_one, mul_one]; ring

private lemma pathwayStress_of_linearSource (src : ℝ → ℂ) {β k y : ℝ} {σ : ℂ} (c : ℂ)
    (hsrc : (fun Wi : ℝ ↦ src Wi - (Wi : ℂ) * c) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2)) :
    (fun Wi : ℝ ↦ (((1 - β) / Wi : ℝ) : ℂ) *
      (src Wi / responseFactor Wi k σ poiseuilleBaseVel y) -
      ((1 - β : ℝ) : ℂ) * ((Wi : ℂ) * c)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  have hid := ((c_mul_id_isBigO 1).mul (wi_responseFactor_inv_oneTerm k σ y)).congr
    (fun _ ↦ by rw [mul_one]) (fun Wi ↦ (sq Wi).symm)
  refine (((isBigO_mul_one hsrc (wi_responseFactor_inv_order k σ y)).add
    (hid.const_mul_left c)).const_mul_left ((1 - β : ℝ) : ℂ)).congr_left fun Wi ↦ ?_
  rw [Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma pathwayStress_of_evenSource (src : ℝ → ℂ) {β k y : ℝ} {σ : ℂ} (a b : ℂ)
    (hsrc : ∀ Wi : ℝ, src Wi = a + (Wi : ℂ) ^ 2 * b) :
    (fun Wi : ℝ ↦ (((1 - β) / Wi : ℝ) : ℂ) *
      (src Wi / responseFactor Wi k σ poiseuilleBaseVel y) - ((1 - β : ℝ) : ℂ) *
        (a - (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y * a)) =O[𝓝₀]
      (fun Wi : ℝ ↦ Wi ^ 2) := by
  have h1 := (wi_responseFactor_inv_twoTerm k σ y).const_mul_left a
  have h2 := isBigO_mul_one (c_mul_pow_isBigO 2 b) (wi_responseFactor_inv_order k σ y)
  refine ((h1.add h2).const_mul_left ((1 - β : ℝ) : ℂ)).congr_left fun Wi ↦ ?_
  rw [hsrc Wi, Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma complex_re_isBigO {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : f =O[𝓝₀] g) :
    (fun Wi : ℝ ↦ (f Wi).re) =O[𝓝₀] g :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun Wi ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (f Wi))).trans hf

private lemma complex_re_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]

section
variable {y₁ y₂ β k y : ℝ} {σ : ℂ} {uHat vHat : ℝ → ℂ} {AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ}

/-- Small-$Wi$ expansion $\hat{A}_{yy} = 2 Wi D\hat{v} + Wi^2 (2 g i k \hat{v} - 2 \Sigma D\hat{v})
+ O(Wi^3)$. -/
theorem smallWi_AyyHat (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AyyHat Wi y - (2 * (Wi : ℂ) * deriv vHat y + (Wi : ℂ) ^ 2 *
      (2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ) * vHat y) -
        2 * convectiveRate k σ poiseuilleBaseVel y * deriv vHat y)))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  refine (smallWi_response_decomp (k := k) (σ := σ) (y := y) (f := fun Wi ↦ AyyHat Wi y)
    (R := fun _ ↦ 0) (c0 := 2 * deriv vHat y)
    (c1 := 2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ) * vHat y))
    (isBigO_zero _ _) ?_).congr_left fun _ ↦ by ring
  filter_upwards [hconf] with Wi hc
  have hyy := ((satisfiesLinearizedConformationOn_iff ..).mp hc y hy).2.2
  rw [responseFactor_eq_sum, poiseuille_baseAxy_eq, poiseuille_baseAyy_eq] at hyy
  rw [hyy]; push_cast; ring

/-- Small-$Wi$ expansion $\hat{A}_{xy} = Wi \hat{\gamma} + Wi^2 (-\Sigma \hat{\gamma} +
2 g D\hat{v} - g' \hat{v}) + O(Wi^3)$. -/
theorem smallWi_AxyHat (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AxyHat Wi y - ((Wi : ℂ) * shearRate k uHat vHat y + (Wi : ℂ) ^ 2 *
      (-convectiveRate k σ poiseuilleBaseVel y * shearRate k uHat vHat y +
        2 * (poiseuilleBaseShear y : ℂ) * deriv vHat y -
        ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y))) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  let g : ℂ := (poiseuilleBaseShear y : ℂ); let g' : ℂ := ((deriv poiseuilleBaseShear y : ℝ) : ℂ)
  let ikv : ℂ := Complex.I * (k : ℂ) * vHat y
  let Rxy : ℝ → ℂ := fun Wi ↦
    g * (AyyHat Wi y - 2 * (Wi : ℂ) * deriv vHat y) + 2 * (Wi : ℂ) ^ 2 * g ^ 2 * ikv
  have hyy2 : (fun Wi : ℝ ↦ AyyHat Wi y - 2 * (Wi : ℂ) * deriv vHat y) =O[𝓝₀] (fun Wi ↦ Wi ^ 2) :=
    (isBigO_drop_sq_linear (2 * deriv vHat y)
      (2 * g * ikv - 2 * convectiveRate k σ poiseuilleBaseVel y * deriv vHat y)
      ((smallWi_AyyHat hy hconf).congr_left fun _ ↦ by ring)).congr_left fun _ ↦ by ring
  have hR : Rxy =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
    ((hyy2.const_mul_left g).add (c_mul_pow_isBigO 2 (2 * g ^ 2 * ikv))).congr_left
      fun _ ↦ by simp only [Rxy]; ring
  refine (smallWi_response_decomp (k := k) (σ := σ) (y := y) (f := fun Wi ↦ AxyHat Wi y)
    (R := Rxy) (c0 := shearRate k uHat vHat y) (c1 := 2 * g * deriv vHat y - g' * vHat y)
    hR ?_).congr_left fun _ ↦ by ring
  filter_upwards [hconf] with Wi hc
  have hxy := ((satisfiesLinearizedConformationOn_iff ..).mp hc y hy).2.1
  rw [responseFactor_eq_sum, deriv_poiseuilleBaseVel, poiseuille_baseAyy_eq,
    deriv_baseAxy_eq_shear, poiseuille_baseAxx_eq] at hxy
  rw [hxy]; simp only [Rxy, shearRate_apply, g, g', ikv]; push_cast; ring

/-- Explicit Poiseuille shear-gradient form of `smallWi_AxyHat` using $g' = -2$. -/
theorem smallWi_AxyHat_explicit (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AxyHat Wi y - ((Wi : ℂ) * shearRate k uHat vHat y + (Wi : ℂ) ^ 2 *
      (-convectiveRate k σ poiseuilleBaseVel y * shearRate k uHat vHat y +
        2 * (poiseuilleBaseShear y : ℂ) * deriv vHat y + 2 * vHat y)))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  have h := smallWi_AxyHat hy hconf
  simp only [deriv_poiseuilleBaseShear, Complex.ofReal_neg, Complex.ofReal_ofNat] at h
  exact h.congr_left fun _ ↦ by ring

/-- Small-$Wi$ expansion $\hat{A}_{xx} = -2 Wi D\hat{v} + Wi^2 (2 \Sigma D\hat{v} +
2 g \hat{\gamma} + 2 g D\hat{u}) + O(Wi^3)$. -/
theorem smallWi_AxxHat (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ AxxHat Wi y - (-2 * (Wi : ℂ) * deriv vHat y + (Wi : ℂ) ^ 2 *
      (2 * convectiveRate k σ poiseuilleBaseVel y * deriv vHat y +
        2 * (poiseuilleBaseShear y : ℂ) * shearRate k uHat vHat y +
        2 * (poiseuilleBaseShear y : ℂ) * deriv uHat y))) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  let g : ℂ := (poiseuilleBaseShear y : ℂ); let g' : ℂ := ((deriv poiseuilleBaseShear y : ℝ) : ℂ)
  let gam : ℂ := shearRate k uHat vHat y
  let Rxx : ℝ → ℂ := fun Wi ↦ 2 * g * (AxyHat Wi y - (Wi : ℂ) * gam) -
    (Wi : ℂ) ^ 2 * (4 * g ^ 2 * deriv vHat y + 4 * g * g' * vHat y)
  have hxy2 := isBigO_drop_sq_linear gam
    (-convectiveRate k σ poiseuilleBaseVel y * gam + 2 * g * deriv vHat y - g' * vHat y)
    (smallWi_AxyHat hy hconf)
  have hR : Rxx =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
    ((hxy2.const_mul_left (2 * g)).add (c_mul_pow_isBigO 2
      (-(4 * g ^ 2 * deriv vHat y + 4 * g * g' * vHat y)))).congr_left
      fun _ ↦ by simp only [Rxx]; ring
  refine (smallWi_response_decomp (k := k) (σ := σ) (y := y) (f := fun Wi ↦ AxxHat Wi y)
    (R := Rxx) (c0 := -2 * deriv vHat y) (c1 := 2 * g * gam + 2 * g * deriv uHat y)
    hR ?_).congr_left fun _ ↦ by ring
  filter_upwards [hconf] with Wi hc
  have hxx := ((satisfiesLinearizedConformationOn_iff ..).mp hc y hy).1
  rw [responseFactor_eq_sum, deriv_poiseuilleBaseVel, poiseuille_baseAxy_eq,
    poiseuille_baseAxx_eq, deriv_baseAxx_eq_shear] at hxx
  rw [hxx]; simp only [Rxx, gam, g, g']; push_cast; ring

/-! ### 4. Pathway Sources, Pathway Stresses, and Asymptotic Orderings -/

/-- Small-$Wi$ expansion of the first normal source $N_1 = 2 g Wi \hat{\gamma} + O(Wi^2)$. -/
theorem smallWi_normalSource_zero (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AxyHat Wi) 0 y - 2 * (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) *
        shearRate k uHat vHat y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  have hxy2 := isBigO_drop_sq_linear (shearRate k uHat vHat y)
    (-convectiveRate k σ poiseuilleBaseVel y * shearRate k uHat vHat y +
      2 * (poiseuilleBaseShear y : ℂ) * deriv vHat y -
      ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y) (smallWi_AxyHat hy hconf)
  refine (hxy2.const_mul_left (2 * (poiseuilleBaseShear y : ℂ))).congr_left fun Wi ↦ ?_
  rw [normalSource_zero, deriv_poiseuilleBaseVel]; ring

/-- Exact formula for the second normal source $N_2 = 2 g Wi (D\hat{u} - ik\hat{v})$. -/
theorem smallWi_normalSource_one (Wi k y : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AxyHat 1 y =
      2 * (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) *
        (deriv uHat y - Complex.I * (k : ℂ) * vHat y) := by
  rw [normalSource_one, poiseuille_baseAxy_eq]; push_cast; ring

/-- Exact formula for the third normal source $N_3 = -4 D\hat{v} - 4 Wi^2 g^2 D\hat{v}$. -/
theorem smallWi_normalSource_two (Wi k y : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AxyHat 2 y =
      -4 * deriv vHat y - 4 * (Wi : ℂ) ^ 2 * (poiseuilleBaseShear y : ℂ) ^ 2 * deriv vHat y := by
  rw [normalSource_two, poiseuille_baseAxx_eq, poiseuille_baseAyy_eq]; push_cast; ring

/-- Exact formula for the fourth normal source $N_4 = -4 Wi^2 g g' \hat{v}$. -/
theorem smallWi_normalSource_three (Wi k y : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    normalSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AxyHat 3 y =
      -4 * (Wi : ℂ) ^ 2 * (poiseuilleBaseShear y : ℂ) *
        ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y := by
  rw [normalSource_three, deriv_baseAxx_eq_shear]; push_cast; ring

/-- Small-$Wi$ expansion of the first shear source $S_1 = 2 g Wi D\hat{v} + O(Wi^2)$. -/
theorem smallWi_shearSource_zero (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi)
      uHat vHat (AyyHat Wi) 0 y - 2 * (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) * deriv vHat y)
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  have hyy2 : (fun Wi : ℝ ↦ AyyHat Wi y - 2 * (Wi : ℂ) * deriv vHat y) =O[𝓝₀] (fun Wi ↦ Wi ^ 2) :=
    (isBigO_drop_sq_linear (2 * deriv vHat y)
      (2 * (poiseuilleBaseShear y : ℂ) * (Complex.I * (k : ℂ) * vHat y) -
        2 * convectiveRate k σ poiseuilleBaseVel y * deriv vHat y)
      ((smallWi_AyyHat hy hconf).congr_left fun _ ↦ by ring)).congr_left fun _ ↦ by ring
  refine (hyy2.const_mul_left (poiseuilleBaseShear y : ℂ)).congr_left fun Wi ↦ ?_
  rw [shearSource_zero, deriv_poiseuilleBaseVel]; ring

/-- Exact formula for the second shear source $S_2 = D\hat{u}$. -/
theorem smallWi_shearSource_one (Wi k y : ℝ) (uHat vHat AyyHat : ℝ → ℂ) :
    shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 1 y =
      deriv uHat y := by
  rw [shearSource_one, poiseuille_baseAyy_eq, Complex.ofReal_one, one_mul]

/-- Exact formula for the third shear source $S_3 = -Wi g' \hat{v}$. -/
theorem smallWi_shearSource_two (Wi k y : ℝ) (uHat vHat AyyHat : ℝ → ℂ) :
    shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 2 y =
      -(Wi : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y := by
  rw [shearSource_two, deriv_baseAxy_eq_shear]; push_cast; ring

/-- Exact formula for $S_4 = i k \hat{v} + 2 Wi^2 g^2 i k \hat{v}$. -/
theorem smallWi_shearSource_three (Wi k y : ℝ) (uHat vHat AyyHat : ℝ → ℂ) :
    shearSource k poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat AyyHat 3 y =
      Complex.I * (k : ℂ) * vHat y +
        2 * (Wi : ℂ) ^ 2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ) * vHat y) := by
  rw [shearSource_three, poiseuille_baseAxx_eq]; push_cast; ring

/-- Small-$Wi$ expansion $\hat{\tau}_N^{(1)} = 2(1-\beta) g Wi \hat{\gamma} + O(Wi^2)$. -/
theorem smallWi_pathwayNormalStress_zero (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 0 y -
      2 * ((1 - β : ℝ) : ℂ) * (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) * shearRate k uHat vHat y)
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_linearSource (fun Wi ↦ normalSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 0 y)
    (2 * (poiseuilleBaseShear y : ℂ) * shearRate k uHat vHat y)
    ((smallWi_normalSource_zero hy hconf).congr_left fun _ ↦ by ring)).congr_left fun _ ↦ by
    rw [pathwayNormalStress_apply]; ring

/-- Small-$Wi$ expansion $\hat{\tau}_N^{(2)} = 2(1-\beta) g Wi (D\hat{u} - ik\hat{v}) +
O(Wi^2)$. -/
theorem smallWi_pathwayNormalStress_one (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AxyHat : ℝ → ℝ → ℂ) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 1 y - 2 * ((1 - β : ℝ) : ℂ) *
        (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_linearSource (fun Wi ↦ normalSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 1 y)
    (2 * (poiseuilleBaseShear y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y))
    (isBigO_sub_wi2_of_eq _ _ fun Wi ↦ by
      rw [smallWi_normalSource_one]; ring)).congr_left fun _ ↦ by
    rw [pathwayNormalStress_apply]; ring

/-- Small-$Wi$ expansion
$\hat{\tau}_N^{(3)} = (1-\beta)(-4 D\hat{v} + 4 Wi \Sigma D\hat{v}) + O(Wi^2)$. -/
theorem smallWi_pathwayNormalStress_two (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AxyHat : ℝ → ℝ → ℂ) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 2 y - ((1 - β : ℝ) : ℂ) * (-4 * deriv vHat y +
        4 * (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y * deriv vHat y))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_evenSource (fun Wi ↦ normalSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) 2 y) (-4 * deriv vHat y)
    (-4 * (poiseuilleBaseShear y : ℂ) ^ 2 * deriv vHat y)
    fun Wi ↦ by rw [smallWi_normalSource_two]; ring).congr_left fun _ ↦ by
    rw [pathwayNormalStress_apply]; ring

/-- Small-$Wi$ expansion $\hat{\tau}_N^{(4)} = -4(1-\beta) Wi^2 g g' \hat{v} + O(Wi^3)$. -/
theorem smallWi_pathwayNormalStress_three (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AxyHat : ℝ → ℝ → ℂ) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 3 y -
      (-4 * ((1 - β : ℝ) : ℂ) * (Wi : ℂ) ^ 2 * (poiseuilleBaseShear y : ℂ) *
        ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) := by
  have h1 := c_mul_pow_isBigO 2
    (-4 * (poiseuilleBaseShear y : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y)
  refine ((isBigO_pow_mul_id h1 (wi_responseFactor_inv_oneTerm k σ y)).const_mul_left
    ((1 - β : ℝ) : ℂ)).congr_left fun Wi ↦ ?_
  rw [pathwayNormalStress_apply, smallWi_normalSource_three, Complex.ofReal_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]; ring

/-- Small-$Wi$ ordering of the normal-stress pathways: $\hat{\tau}_N^{(3)} = O(1)$,
$\hat{\tau}_N^{(1)}, \hat{\tau}_N^{(2)} = O(Wi)$, and $\hat{\tau}_N^{(4)} = O(Wi^2)$. -/
theorem smallWi_normalStress_ordering (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 2 y) =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 0 y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 1 y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayNormalStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AxyHat Wi) 3 y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  let bC : ℂ := ((1 - β : ℝ) : ℂ)
  refine ⟨isBigO_one_of_twoTerm (bC * (-4 * deriv vHat y))
      (bC * (4 * convectiveRate k σ poiseuilleBaseVel y * deriv vHat y))
      ((smallWi_pathwayNormalStress_two β k y σ uHat vHat AxyHat).congr_left fun _ ↦ by ring),
    isBigO_of_sub_linear (2 * bC * (poiseuilleBaseShear y : ℂ) * shearRate k uHat vHat y)
      ((smallWi_pathwayNormalStress_zero (β := β) hy hconf).congr_left fun _ ↦ by ring),
    isBigO_of_sub_linear
      (2 * bC * (poiseuilleBaseShear y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y))
      ((smallWi_pathwayNormalStress_one β k y σ uHat vHat AxyHat).congr_left fun _ ↦ by ring),
    (((smallWi_pathwayNormalStress_three β k y σ uHat vHat AxyHat).trans
      (pow_isBigO_pow 2 3 (by norm_num))).add (c_mul_pow_isBigO 2 (-4 * bC *
      (poiseuilleBaseShear y : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y))).congr_left
      fun _ ↦ by ring⟩

/-- Small-$Wi$ expansion $\hat{\tau}_S^{(1)} = 2(1-\beta) g Wi D\hat{v} + O(Wi^2)$. -/
theorem smallWi_pathwayShearStress_zero (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 0 y -
      2 * ((1 - β : ℝ) : ℂ) * (poiseuilleBaseShear y : ℂ) * (Wi : ℂ) * deriv vHat y)
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_linearSource (fun Wi ↦ shearSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 0 y)
    (2 * (poiseuilleBaseShear y : ℂ) * deriv vHat y)
    ((smallWi_shearSource_zero hy hconf).congr_left fun _ ↦ by ring)).congr_left fun _ ↦ by
    rw [pathwayShearStress_apply]; ring

/-- Small-$Wi$ expansion $\hat{\tau}_S^{(2)} = (1-\beta)(D\hat{u} - Wi \Sigma D\hat{u}) +
O(Wi^2)$. -/
theorem smallWi_pathwayShearStress_one (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AyyHat : ℝ → ℝ → ℂ) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 1 y -
      ((1 - β : ℝ) : ℂ) * (deriv uHat y -
        (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y * deriv uHat y))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_evenSource (fun Wi ↦ shearSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 1 y) (deriv uHat y) 0
    fun Wi ↦ by rw [smallWi_shearSource_one]; ring).congr_left fun _ ↦ by
    rw [pathwayShearStress_apply]

/-- Small-$Wi$ expansion $\hat{\tau}_S^{(3)} = -(1-\beta) Wi g' \hat{v} + O(Wi^2)$. -/
theorem smallWi_pathwayShearStress_two (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AyyHat : ℝ → ℝ → ℂ) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 2 y -
      (-((1 - β : ℝ) : ℂ) * (Wi : ℂ) * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_linearSource (fun Wi ↦ shearSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 2 y)
    (-((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y)
    (isBigO_sub_wi2_of_eq _ _ fun Wi ↦ by
      rw [smallWi_shearSource_two]; ring)).congr_left fun _ ↦ by
    rw [pathwayShearStress_apply]; ring

/-- Small-$Wi$ expansion $\hat{\tau}_S^{(4)} = (1-\beta)(ik\hat{v} - Wi \Sigma ik\hat{v}) +
O(Wi^2)$. -/
theorem smallWi_pathwayShearStress_three (β k y : ℝ) (σ : ℂ) (uHat vHat : ℝ → ℂ)
    (AyyHat : ℝ → ℝ → ℂ) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 3 y -
      ((1 - β : ℝ) : ℂ) * (Complex.I * (k : ℂ) * vHat y -
        (Wi : ℂ) * convectiveRate k σ poiseuilleBaseVel y * (Complex.I * (k : ℂ) * vHat y)))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) :=
  (pathwayStress_of_evenSource (fun Wi ↦ shearSource k poiseuilleBaseVel (baseAxx Wi)
      (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) 3 y) (Complex.I * (k : ℂ) * vHat y)
    (2 * (poiseuilleBaseShear y : ℂ) ^ 2 * (Complex.I * (k : ℂ) * vHat y))
    fun Wi ↦ by rw [smallWi_shearSource_three]; ring).congr_left fun _ ↦ by
    rw [pathwayShearStress_apply]

/-- Small-$Wi$ ordering of the shear-stress pathways:
$\hat{\tau}_S^{(2)}, \hat{\tau}_S^{(4)} = O(1)$ and
$\hat{\tau}_S^{(1)}, \hat{\tau}_S^{(3)} = O(Wi)$. -/
theorem smallWi_shearStress_ordering (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 1 y) =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 3 y) =O[𝓝₀] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 0 y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) ∧
    (fun Wi : ℝ ↦ pathwayShearStress β Wi k σ poiseuilleBaseVel (baseAxx Wi) (baseAxy Wi)
      (baseAyy Wi) uHat vHat (AyyHat Wi) 2 y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) := by
  let bC : ℂ := ((1 - β : ℝ) : ℂ)
  refine ⟨isBigO_one_of_twoTerm (bC * deriv uHat y)
      (-bC * convectiveRate k σ poiseuilleBaseVel y * deriv uHat y)
      ((smallWi_pathwayShearStress_one β k y σ uHat vHat AyyHat).congr_left fun _ ↦ by ring),
    isBigO_one_of_twoTerm (bC * (Complex.I * (k : ℂ) * vHat y))
      (-bC * convectiveRate k σ poiseuilleBaseVel y * (Complex.I * (k : ℂ) * vHat y))
      ((smallWi_pathwayShearStress_three β k y σ uHat vHat AyyHat).congr_left fun _ ↦ by ring),
    isBigO_of_sub_linear (2 * bC * (poiseuilleBaseShear y : ℂ) * deriv vHat y)
      ((smallWi_pathwayShearStress_zero (β := β) hy hconf).congr_left fun _ ↦ by ring),
    isBigO_of_sub_linear (-bC * ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y)
      ((smallWi_pathwayShearStress_two β k y σ uHat vHat AyyHat).congr_left fun _ ↦ by ring)⟩

/-! ### 5. Combined Polymer Stresses and Newtonian-Limit Work Densities -/

/-- Small-$Wi$ expansion of the combined normal polymer stress difference. -/
theorem smallWi_totalNormalStress (hy : y ∈ Icc y₁ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ (polymerStressComp β Wi (AxxHat Wi y) - polymerStressComp β Wi (AyyHat Wi y)) -
      (4 * ((1 - β : ℝ) : ℂ) * (Complex.I * (k : ℂ) * uHat y) +
        4 * ((1 - β : ℝ) : ℂ) * (Wi : ℂ) * (-convectiveRate k σ poiseuilleBaseVel y *
          (Complex.I * (k : ℂ) * uHat y) + (poiseuilleBaseShear y : ℂ) * deriv uHat y)))
      =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  have hdv : deriv vHat y = -(Complex.I * (k : ℂ) * uHat y) :=
    eq_neg_of_add_eq_zero_right ((isDivergenceFreeModeOn_iff y₁ y₂ k uHat vHat).mp hdiv y hy)
  have hdiff : (fun Wi : ℝ ↦ (AxxHat Wi y - AyyHat Wi y) -
      ((Wi : ℂ) * (4 * (Complex.I * (k : ℂ) * uHat y)) + (Wi : ℂ) ^ 2 *
        (4 * (-convectiveRate k σ poiseuilleBaseVel y * (Complex.I * (k : ℂ) * uHat y) +
          (poiseuilleBaseShear y : ℂ) * deriv uHat y)))) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 3) :=
    ((smallWi_AxxHat hy hconf).sub (smallWi_AyyHat hy hconf)).congr_left fun _ ↦ by
      rw [hdv, shearRate_apply]; ring
  refine ((isBigO_div_wi hdiff).const_mul_left ((1 - β : ℝ) : ℂ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Wi (hWi0 : 0 < Wi)
  simp only [polymerStressComp_apply]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hWi0.ne']

/-- Leading-order normal polymer stress difference $4(1-\beta) i k \hat{u} + O(Wi)$. -/
theorem smallWi_totalNormalStress_leading (hy : y ∈ Icc y₁ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ (polymerStressComp β Wi (AxxHat Wi y) - polymerStressComp β Wi (AyyHat Wi y)) -
      4 * ((1 - β : ℝ) : ℂ) * (Complex.I * (k : ℂ) * uHat y)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) :=
  isBigO_drop_linear (4 * ((1 - β : ℝ) : ℂ) * (Complex.I * (k : ℂ) * uHat y))
    (4 * ((1 - β : ℝ) : ℂ) * (-convectiveRate k σ poiseuilleBaseVel y *
      (Complex.I * (k : ℂ) * uHat y) + (poiseuilleBaseShear y : ℂ) * deriv uHat y))
    ((smallWi_totalNormalStress (β := β) hy hdiv hconf).congr_left fun _ ↦ by ring)

/-- Small-$Wi$ expansion of the combined shear polymer stress $\hat{\tau}_{p,xy}$. -/
theorem smallWi_totalShearStress (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ polymerStressComp β Wi (AxyHat Wi y) -
      (((1 - β : ℝ) : ℂ) * shearRate k uHat vHat y +
        ((1 - β : ℝ) : ℂ) * (Wi : ℂ) * (-convectiveRate k σ poiseuilleBaseVel y *
          shearRate k uHat vHat y + 2 * (poiseuilleBaseShear y : ℂ) * deriv vHat y -
          ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y))) =O[𝓝₀] (fun Wi : ℝ ↦ Wi ^ 2) := by
  refine ((isBigO_div_wi (smallWi_AxyHat hy hconf)).const_mul_left
    ((1 - β : ℝ) : ℂ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Wi (hWi0 : 0 < Wi)
  simp only [polymerStressComp_apply]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hWi0.ne']

/-- Leading-order shear polymer stress $\hat{\tau}_{p,xy} = (1-\beta)\hat{\gamma} + O(Wi)$. -/
theorem smallWi_shearStress_leading (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ polymerStressComp β Wi (AxyHat Wi y) -
      ((1 - β : ℝ) : ℂ) * shearRate k uHat vHat y) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) :=
  isBigO_drop_linear (((1 - β : ℝ) : ℂ) * shearRate k uHat vHat y)
    (((1 - β : ℝ) : ℂ) * (-convectiveRate k σ poiseuilleBaseVel y * shearRate k uHat vHat y +
      2 * (poiseuilleBaseShear y : ℂ) * deriv vHat y -
      ((deriv poiseuilleBaseShear y : ℝ) : ℂ) * vHat y))
    ((smallWi_totalShearStress (β := β) hy hconf).congr_left fun _ ↦ by ring)

/-- Eventually as $Wi \to 0^+$, the four normal-pathway work densities sum to total normal work. -/
theorem smallWi_sum_normalWorkDensity_eventuallyEq (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ ∑ j : Fin 4, normalWorkDensity β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) j y) =ᶠ[𝓝₀]
      (fun Wi : ℝ ↦ (starRingEnd ℂ (effectiveDeformN k uHat y) * (polymerStressComp β Wi
        (AxxHat Wi y) - polymerStressComp β Wi (AyyHat Wi y))).re) := by
  filter_upwards [hconf, eventually_responseFactor_bounds k σ y] with Wi hc ⟨_, _, hlam⟩
  rw [pathwayNormalStress_sum hc hy hlam]
  simp only [normalWorkDensity_apply, Finset.mul_sum, Complex.re_sum]

/-- Eventually as $Wi \to 0^+$, the four shear-pathway work densities sum to total shear work. -/
theorem smallWi_sum_shearWorkDensity_eventuallyEq (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ ∑ j : Fin 4, shearWorkDensity β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) j y) =ᶠ[𝓝₀]
      (fun Wi : ℝ ↦ (starRingEnd ℂ (effectiveDeformS k uHat vHat y) *
        polymerStressComp β Wi (AxyHat Wi y)).re) := by
  filter_upwards [hconf, eventually_responseFactor_bounds k σ y] with Wi hc ⟨_, _, hlam⟩
  rw [pathwayShearStress_sum hc hy hlam]
  simp only [shearWorkDensity_apply, Finset.mul_sum, Complex.re_sum]

/-- Leading-order Newtonian normal work density $w_N = -4(1-\beta) k^2 |\hat{u}|^2 + O(Wi)$. -/
theorem smallWi_normalWorkDensity (hy : y ∈ Icc y₁ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ (starRingEnd ℂ (effectiveDeformN k uHat y) * (polymerStressComp β Wi
      (AxxHat Wi y) - polymerStressComp β Wi (AyyHat Wi y))).re -
      (-4 * (1 - β) * k ^ 2 * ‖uHat y‖ ^ 2)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) := by
  have hlead : (starRingEnd ℂ (effectiveDeformN k uHat y) *
      (4 * ((1 - β : ℝ) : ℂ) * (Complex.I * (k : ℂ) * uHat y))).re =
      -4 * (1 - β) * k ^ 2 * ‖uHat y‖ ^ 2 := by
    rw [star_effectiveDeformN_eq, show Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
      (4 * ((1 - β : ℝ) : ℂ) * (Complex.I * (k : ℂ) * uHat y)) =
      ((-4 * (1 - β) * k ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (uHat y) * uHat y) by
        push_cast; ring_nf; rw [Complex.I_sq]; ring,
      Complex.re_ofReal_mul, complex_re_conj_mul_self]
  exact (complex_re_isBigO ((smallWi_totalNormalStress_leading (β := β) hy hdiv
    hconf).const_mul_left (starRingEnd ℂ (effectiveDeformN k uHat y)))).congr_left fun _ ↦ by
    rw [mul_sub, Complex.sub_re, hlead]

/-- Leading-order normal-pathway work sum
$\sum_{j=1}^4 w_{Nj} = -4(1-\beta) k^2 |\hat{u}|^2 + O(Wi)$. -/
theorem smallWi_pathwayNormalWork_sum (hy : y ∈ Icc y₁ y₂)
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ (∑ j : Fin 4, normalWorkDensity β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) j y) -
      (-4 * (1 - β) * k ^ 2 * ‖uHat y‖ ^ 2)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) := by
  refine (smallWi_normalWorkDensity (β := β) hy hdiv hconf).congr' ?_ EventuallyEq.rfl
  filter_upwards [smallWi_sum_normalWorkDensity_eventuallyEq (β := β) hy hconf] with Wi hWi
  rw [hWi]

/-- Leading-order Newtonian shear work density $w_S = -(1-\beta) |\hat{\gamma}|^2 + O(Wi)$. -/
theorem smallWi_shearWorkDensity (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ (starRingEnd ℂ (effectiveDeformS k uHat vHat y) * polymerStressComp β Wi
      (AxyHat Wi y)).re - (-(1 - β) * ‖shearRate k uHat vHat y‖ ^ 2)) =O[𝓝₀] (fun Wi ↦ Wi) := by
  have hlead : (starRingEnd ℂ (effectiveDeformS k uHat vHat y) *
      (((1 - β : ℝ) : ℂ) * shearRate k uHat vHat y)).re =
      -(1 - β) * ‖shearRate k uHat vHat y‖ ^ 2 := by
    rw [star_effectiveDeformS_mul_re, show starRingEnd ℂ (shearRate k uHat vHat y) *
      (((1 - β : ℝ) : ℂ) * shearRate k uHat vHat y) = ((1 - β : ℝ) : ℂ) *
      (starRingEnd ℂ (shearRate k uHat vHat y) * shearRate k uHat vHat y) by ring,
      Complex.re_ofReal_mul, complex_re_conj_mul_self]; ring
  exact (complex_re_isBigO ((smallWi_shearStress_leading (β := β) hy hconf).const_mul_left
    (starRingEnd ℂ (effectiveDeformS k uHat vHat y)))).congr_left fun _ ↦ by
    rw [mul_sub, Complex.sub_re, hlead]

/-- Leading-order shear-pathway work sum
$\sum_{j=1}^4 w_{Sj} = -(1-\beta) |\hat{\gamma}|^2 + O(Wi)$. -/
theorem smallWi_pathwayShearWork_sum (hy : y ∈ Icc y₁ y₂)
    (hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) :
    (fun Wi : ℝ ↦ (∑ j : Fin 4, shearWorkDensity β Wi k σ poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) j y) -
      (-(1 - β) * ‖shearRate k uHat vHat y‖ ^ 2)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) := by
  refine (smallWi_shearWorkDensity (β := β) hy hconf).congr' ?_ EventuallyEq.rfl
  filter_upwards [smallWi_sum_shearWorkDensity_eventuallyEq (β := β) hy hconf] with Wi hWi
  rw [hWi]

end

/-! ### 6. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity of the small-$Wi$ asymptotic hypotheses and leading-order work statements on
`[0, 2]` for an explicit nonzero divergence-free mode. -/
theorem smallWi_asymptotics_witness :
    ∃ (uHat vHat : ℝ → ℂ) (AxxHat AxyHat AyyHat : ℝ → ℝ → ℂ),
      uHat 0 ≠ 0 ∧ vHat 0 ≠ 0 ∧ shearRate 1 uHat vHat 0 ≠ 0 ∧
      IsDivergenceFreeModeOn 0 2 1 uHat vHat ∧
      (∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn 0 2 Wi 1 0 poiseuilleBaseVel
        (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi)) ∧
      (fun Wi : ℝ ↦ (∑ j : Fin 4, normalWorkDensity (1 / 2) Wi 1 0 poiseuilleBaseVel
        (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxyHat Wi) j 0) -
        (-4 * (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ 2 * ‖uHat 0‖ ^ 2)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) ∧
      (fun Wi : ℝ ↦ (∑ j : Fin 4, shearWorkDensity (1 / 2) Wi 1 0 poiseuilleBaseVel
        (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AyyHat Wi) j 0) -
        (-(1 - (1 / 2 : ℝ)) * ‖shearRate 1 uHat vHat 0‖ ^ 2)) =O[𝓝₀] (fun Wi : ℝ ↦ Wi) ∧
      -4 * (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ 2 * ‖uHat 0‖ ^ 2 ≠ 0 ∧
      -(1 - (1 / 2 : ℝ)) * ‖shearRate 1 uHat vHat 0‖ ^ 2 ≠ 0 := by
  let uHat : ℝ → ℂ := fun y ↦ (y : ℂ) + 1
  let vHat : ℝ → ℂ := fun y ↦ 1 - Complex.I * ((y : ℂ) ^ 2 / 2 + (y : ℂ))
  let lam : ℝ → ℝ → ℂ := fun Wi y ↦ responseFactor Wi 1 0 poiseuilleBaseVel y
  let AyyHat : ℝ → ℝ → ℂ := fun Wi y ↦ (2 * (baseAxy Wi y : ℂ) * (Complex.I * (1 : ℝ) * vHat y) +
    2 * (baseAyy Wi y : ℂ) * deriv vHat y) / lam Wi y
  let AxyHat : ℝ → ℝ → ℂ := fun Wi y ↦ (((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AyyHat Wi y +
    (baseAyy Wi y : ℂ) * deriv uHat y - vHat y * ((deriv (baseAxy Wi) y : ℝ) : ℂ) +
    (baseAxx Wi y : ℂ) * (Complex.I * (1 : ℝ) * vHat y)) / lam Wi y
  let AxxHat : ℝ → ℝ → ℂ := fun Wi y ↦ (2 * ((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AxyHat Wi y +
    2 * (baseAxy Wi y : ℂ) * deriv uHat y - 2 * (baseAxx Wi y : ℂ) * deriv vHat y -
    vHat y * ((deriv (baseAxx Wi) y : ℝ) : ℂ)) / lam Wi y
  have hdu : ∀ y : ℝ, deriv uHat y = 1 := fun y ↦
    ((hasDerivAt_id y).ofReal_comp.add_const (1 : ℂ)).deriv
  have hdv : ∀ y : ℝ, deriv vHat y = -Complex.I * ((y : ℂ) + 1) := fun y ↦ by
    have hid := (hasDerivAt_id y).ofReal_comp
    have h : HasDerivAt vHat (-Complex.I * ((y : ℂ) + 1)) y := by
      convert ((((hid.pow 2).div_const (2 : ℂ)).add hid).const_mul Complex.I).const_sub 1 using 1
      · ext s; simp [vHat]
      · simp
    exact h.deriv
  have hdiv : IsDivergenceFreeModeOn 0 2 1 uHat vHat := (isDivergenceFreeModeOn_iff ..).mpr
    fun y _ ↦ by simp only [uHat, hdv y, Complex.ofReal_one, mul_one]; ring
  have hconf : ∀ᶠ Wi in 𝓝₀, SatisfiesLinearizedConformationOn 0 2 Wi 1 0 poiseuilleBaseVel
      (baseAxx Wi) (baseAxy Wi) (baseAyy Wi) uHat vHat (AxxHat Wi) (AxyHat Wi) (AyyHat Wi) := by
    filter_upwards [self_mem_nhdsWithin] with Wi (hWi : 0 < Wi)
    have hlam : ∀ y : ℝ, lam Wi y ≠ 0 := fun y h0 ↦ by
      have hre := congrArg Complex.re h0
      simp [lam, responseFactor_apply, convectiveRate_apply] at hre; linarith [inv_pos.mpr hWi]
    rw [satisfiesLinearizedConformationOn_iff]; intro y _
    rw [show (0 : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (poiseuilleBaseVel y : ℂ) +
      ((Wi⁻¹ : ℝ) : ℂ) = lam Wi y by simp [lam, responseFactor_apply, convectiveRate_apply]]
    exact ⟨mul_div_cancel₀ _ (hlam y), mul_div_cancel₀ _ (hlam y), mul_div_cancel₀ _ (hlam y)⟩
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hu0 : uHat 0 = 1 := by simp [uHat]
  have hgam0 : shearRate 1 uHat vHat 0 = 1 + Complex.I := by simp [shearRate_apply, hdu 0, vHat]
  have hnorm_gam0 : ‖shearRate 1 uHat vHat 0‖ ^ 2 = 2 := by
    rw [hgam0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  refine ⟨uHat, vHat, AxxHat, AxyHat, AyyHat, by rw [hu0]; exact one_ne_zero, by simp [vHat],
    fun h ↦ by rw [hgam0, Complex.ext_iff] at h; norm_num at h, hdiv, hconf,
    smallWi_pathwayNormalWork_sum hc0 hdiv hconf, smallWi_pathwayShearWork_sum hc0 hconf,
    by rw [hu0, norm_one]; norm_num, by rw [hnorm_gam0]; norm_num⟩

end Papers.arxiv_2610_02474
