module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30078.APPartition
public import Papers.arxiv_2608_30078.BinomialPoly
public import Papers.arxiv_2608_30078.BracketPolyDichotomy
public import Papers.arxiv_2608_30078.BracketPolyEquid
public import Papers.arxiv_2608_30078.Defs
public import Papers.arxiv_2608_30078.HeisenbergNilmanifolds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bracket Polynomial Major- and Minor-Arc Estimates: Lemmas 7.2 and 7.3

Major- and minor-arc exponential-sum estimates for general bracket polynomials
$P(n) - Q(n)\lfloor R(n)\rfloor$ in Section 7.3 of Khalid Younis,
*Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».norm_major_arc_g3_poly_asymp_le`: unified $G_3/\Gamma_3$
  major-arc equidistribution, AP-grid, and Riemann-sum assembly shared by Lemmas 7.2–7.4.
* `Papers.«arxiv-2608.30078».major_arc_asymp_bracket` and
  `Papers.«arxiv-2608.30078».major_minor_arc_bracket`: **Lemma 7.2** (`majorbracketlemma`),
  major-arc asymptotic and full dichotomy when $R, R^2 \notin \mathbb{Q}[n]$.
* `Papers.«arxiv-2608.30078».major_minor_arc_bracket_sq_rat_noncollinear`: **Lemma 7.3**
  (`majorbracketlemmaii`), major/minor-arc dichotomy when $R^2 \in \mathbb{Q}[n]$ and
  $P, Q, R$ are not all constant multiples of one another.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 7.3 (`\label{majorbracketlemma}`, lines 794–851): `major_arc_asymp_bracket`,
    `major_minor_arc_bracket`.
  - Section 7.3 (`\label{majorbracketlemmaii}`, lines 855–870):
    `major_minor_arc_bracket_sq_rat_noncollinear`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Private Power, Polynomial-Lipschitz, and `G₃` Assembly Helpers -/

private lemma exists_nat_rpow_gt {C α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1) ^ (1 / α))
  refine ⟨max N 1, le_max_right _ _, fun X hX ↦ ?_⟩
  have hXgt : (max C 1) ^ (1 / α) < (X : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
  have hrpow := Real.rpow_lt_rpow (by positivity) hXgt hα
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
  exact lt_of_le_of_lt (le_max_left _ _) hrpow

private lemma div_rpow_neg_div (B : ℝ) {X : ℕ} (hX : 1 ≤ X) (E : ℕ) (κ μ : ℝ) :
    (B / (X : ℝ) ^ (-κ / μ)) ^ E = B ^ E * (X : ℝ) ^ ((E : ℝ) * (κ / μ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [neg_div, div_eq_mul_inv, ← Real.rpow_neg hXpos.le, neg_neg, mul_pow,
    ← Real.rpow_natCast ((X : ℝ) ^ (κ / μ)) E, ← Real.rpow_mul hXpos.le, mul_comm (κ / μ) (E : ℝ)]

private lemma inv_le_rpow_neg_of_rpow_gt {C α : ℝ} {X : ℕ} (hX : 1 ≤ X)
    (hgt : C < (X : ℝ) ^ α) : C * (X : ℝ) ^ (-α) < 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rwa [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hXpos _)]

private lemma rpow_neg_div_lt_one_tenth {X : ℕ} {κ μ : ℝ} (hX1 : 1 ≤ X)
    (hgt : (10 : ℝ) < (X : ℝ) ^ (κ / μ)) : (X : ℝ) ^ (-κ / μ) < 1 / 10 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [neg_div, Real.rpow_neg hXpos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hXpos _) (by norm_num)]
  simpa using hgt

private lemma sqrt_rpow_neg_div {X : ℕ} (hX1 : 1 ≤ X) (κ μ : ℝ) :
    Real.sqrt ((X : ℝ) ^ (-κ / μ)) = (X : ℝ) ^ (-κ / (2 * μ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 1; ring

private lemma norm_sub_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  linarith only [norm_sub_le_norm_sub_add_norm_sub a b d, norm_sub_le_norm_sub_add_norm_sub b c d]

private lemma norm_avg_finset_sub_le {ι : Type*} (s : Finset ι) (hs : 1 ≤ s.card)
    (f g : ι → ℂ) {B : ℝ} (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ B) :
    ‖(s.card : ℂ)⁻¹ * ∑ i ∈ s, f i - (s.card : ℂ)⁻¹ * ∑ i ∈ s, g i‖ ≤ B := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := by positivity
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hfg)
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel_left₀ hpos.ne' _)

private lemma norm_avg_Icc_sub_le {N : ℕ} (hN : 1 ≤ N) (f g : ℕ → ℂ) {B : ℝ}
    (hfg : ∀ i ∈ Finset.Icc 1 N, ‖f i - g i‖ ≤ B) :
    ‖(N : ℂ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f i - (N : ℂ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, g i‖ ≤ B := by
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
    norm_avg_finset_sub_le (Finset.Icc 1 N) (by simp [hN]) f g hfg

private lemma norm_avg_range_sub_le {N : ℕ} (hN : 1 ≤ N) (f g : ℕ → ℂ) {B : ℝ}
    (hfg : ∀ i ∈ Finset.range N, ‖f i - g i‖ ≤ B) :
    ‖(N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, f i - (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, g i‖ ≤ B := by
  simpa only [Finset.card_range] using
    norm_avg_finset_sub_le (Finset.range N) (by simp [hN]) f g hfg

private lemma abs_floor_le_add_one (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 :=
  abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor x, neg_abs_le x],
    by linarith [Int.floor_le x, le_abs_self x]⟩

/-- Uniform polynomial sup-norm bound on `[0, X]` for `1 ≤ X`. -/
private lemma abs_poly_eval_le {A : Polynomial ℝ} {d : ℕ} {X : ℕ} (hd : A.natDegree ≤ d)
    (hX1 : 1 ≤ X) {v : ℝ} (hv0 : 0 ≤ v) (hvX : v ≤ (X : ℝ)) :
    |A.eval v| ≤ (∑ i ∈ Finset.range (d + 1), |A.coeff i|) * (X : ℝ) ^ d := by
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [abs_mul, abs_pow, abs_of_nonneg hv0]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hv0 hvX i).trans (pow_le_pow_right₀ hX1R hi_le)) (abs_nonneg _)

/-- Uniform polynomial Lipschitz bound on `[0, X]` for `1 ≤ X` and `1 ≤ d`. -/
private lemma abs_poly_eval_sub_le_lip {A : Polynomial ℝ} {d : ℕ} {X : ℕ} (hd : A.natDegree ≤ d)
    (hX1 : 1 ≤ X) {u v : ℝ} (hu0 : 0 ≤ u) (huX : u ≤ (X : ℝ))
    (hv0 : 0 ≤ v) (hvX : v ≤ (X : ℝ)) :
    |A.eval u - A.eval v| ≤
      (∑ i ∈ Finset.range (d + 1), (i : ℝ) * |A.coeff i|) * (X : ℝ) ^ (d - 1) * |u - v| := by
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_sub, abs_mul]
  cases i with
  | zero => simp
  | succ k =>
    have hpow : |u ^ (k + 1) - v ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ k * |u - v| := by
      have hgeom : u ^ (k + 1) - v ^ (k + 1) =
          (u - v) * ∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j) := by
        rw [mul_comm, ← geom_sum₂_mul u v (k + 1)]; simp
      rw [hgeom, abs_mul]
      have hsum : |∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j)| ≤
          ((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ Finset.range (k + 1), |u ^ j * v ^ (k - j)|
          _ ≤ ∑ _j ∈ Finset.range (k + 1), (X : ℝ) ^ k := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [abs_of_nonneg (by positivity)]
              calc u ^ j * v ^ (k - j)
                _ ≤ (X : ℝ) ^ j * (X : ℝ) ^ (k - j) :=
                    mul_le_mul (pow_le_pow_left₀ hu0 huX j) (pow_le_pow_left₀ hv0 hvX (k - j))
                      (by positivity) (by positivity)
                _ = (X : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hj_le]
          _ = ((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ k := by simp
      calc |u - v| * |∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j)|
        _ ≤ |u - v| * (((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = ((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ k * |u - v| := by ring
    have hXk : (X : ℝ) ^ k ≤ (X : ℝ) ^ (d - 1) := pow_le_pow_right₀ hX1R (by omega)
    calc |A.coeff (k + 1)| * |u ^ (k + 1) - v ^ (k + 1)|
      _ ≤ |A.coeff (k + 1)| * (((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ k * |u - v|) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ |A.coeff (k + 1)| * (((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ (d - 1) * |u - v|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hXk (by positivity)) (abs_nonneg _)) (abs_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * |A.coeff (k + 1)| * (X : ℝ) ^ (d - 1) * |u - v| := by ring

private lemma delta2_bracket_scale {U V X : ℕ} {μ' κ₁ κ₂ κ₃ : ℝ} (hX1 : 1 ≤ X) (hμ'1 : 1 ≤ μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) :
    let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
    let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
    let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
    let D : ℝ := δ₂ ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ))
    1 ≤ D ∧
    (3 / δ₁) ^ bracketExp1 U V ≤ (3 : ℝ) ^ bracketExp1 U V * D ∧
    (2 / δ₂) ^ bracketExp2 U V ≤ (2 : ℝ) ^ bracketExp2 U V * D ∧
    (3 / δ₁) ^ bracketExp1 U V * (2 / δ₂) ^ bracketExp2 U V ≤
      (3 : ℝ) ^ bracketExp1 U V * (2 : ℝ) ^ bracketExp2 U V * D ∧
    δ₃ ≤ Real.sqrt δ₃ ∧ (X : ℝ)⁻¹ ≤ Real.sqrt δ₃ := by
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, hκ₃4, _, h12, _, _, _⟩
  have hμ0 : 0 < μ' := by linarith
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hE1 : (1 : ℝ) ≤ (bracketExp1 U V : ℝ) := by exact_mod_cast one_le_bracketExp1 U V
  have hE2 : (1 : ℝ) ≤ (bracketExp2 U V : ℝ) := by exact_mod_cast one_le_bracketExp2 U V
  intro δ₁ δ₂ δ₃ D
  have hD_eq : D = (X : ℝ) ^ (((bracketExp2 U V : ℝ) + 1) * (κ₂ / μ')) := by
    dsimp only [D, δ₂]; rw [← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
  have he1_le : (bracketExp1 U V : ℝ) * (κ₁ / μ') ≤ κ₂ / μ' := by
    rw [show (bracketExp1 U V : ℝ) * (κ₁ / μ') = ((bracketExp1 U V : ℝ) * κ₁) / μ' by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hμ0.le
  have h3δ := div_rpow_neg_div 3 hX1 (bracketExp1 U V) κ₁ μ'
  have h2δ := div_rpow_neg_div 2 hX1 (bracketExp2 U V) κ₂ μ'
  have hX12_le_D : (X : ℝ) ^ ((bracketExp1 U V : ℝ) * (κ₁ / μ')) *
      (X : ℝ) ^ ((bracketExp2 U V : ℝ) * (κ₂ / μ')) ≤ D := by
    rw [← Real.rpow_add hXpos, hD_eq]; exact Real.rpow_le_rpow_of_exponent_le hX1R (by linarith)
  refine ⟨by rw [hD_eq]; exact Real.one_le_rpow hX1R (by positivity),
    by rw [h3δ, hD_eq]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1R (by nlinarith [div_pos hκ₂ hμ0])) (by positivity),
    by rw [h2δ, hD_eq]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1R (by nlinarith [div_pos hκ₂ hμ0])) (by positivity),
    ?_, ?_, ?_⟩
  · rw [h3δ, h2δ,
      show (3 : ℝ) ^ bracketExp1 U V * (X : ℝ) ^ ((bracketExp1 U V : ℝ) * (κ₁ / μ')) *
          ((2 : ℝ) ^ bracketExp2 U V * (X : ℝ) ^ ((bracketExp2 U V : ℝ) * (κ₂ / μ'))) =
        (3 : ℝ) ^ bracketExp1 U V * (2 : ℝ) ^ bracketExp2 U V *
          ((X : ℝ) ^ ((bracketExp1 U V : ℝ) * (κ₁ / μ')) *
            (X : ℝ) ^ ((bracketExp2 U V : ℝ) * (κ₂ / μ'))) by ring]
    exact mul_le_mul_of_nonneg_left hX12_le_D (by positivity)
  · have hδ31 : δ₃ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1R
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hs1 : Real.sqrt δ₃ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ31
    simpa [Real.mul_self_sqrt (by positivity : 0 ≤ δ₃)] using
      mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg δ₃)
  · rw [← Real.rpow_neg_one, sqrt_rpow_neg_div hX1 κ₃ μ']
    have : κ₃ / (2 * μ') ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact Real.rpow_le_rpow_of_exponent_le hX1R
      (by linarith [show -κ₃ / (2 * μ') = -(κ₃ / (2 * μ')) by ring])

/-- Dropping a small linear phase `x₀ * x` inside `∫ x in 0..1, e (g x + x₀ * x)`. -/
lemma norm_integral_e_add_lin_sub_le (g : ℝ → ℝ) (hg : Continuous g) (x₀ : ℝ) :
    ‖(∫ x in (0 : ℝ)..1, e (g x + x₀ * x)) - ∫ x in (0 : ℝ)..1, e (g x)‖ ≤
      2 * Real.pi * |x₀| := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ e (g x + x₀ * x)) volume 0 1 :=
    (continuous_e.comp (hg.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ e (g x)) volume 0 1 :=
    (continuous_e.comp hg).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub h1 h2]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * Real.pi * |x₀|) (f := fun x ↦ e (g x + x₀ * x) - e (g x)) fun x hx ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hx
    refine (norm_e_sub_e_le _ _).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hx.2) (by positivity)

/-- Threshold ensuring `δ₃ < 1/10`, `1 ≤ δ₃ X`, `⌈δ₃ X⌉ ≤ 2 δ₃ X`, and `q' L ≤ X` on major arcs. -/
lemma exists_ap_grid_bracket_threshold {U V : ℕ} {μ' κ₁ κ₂ κ₃ M_q : ℝ} (hμ'1 : 1 ≤ μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) (hMq : 1 ≤ M_q) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
      δ₃ < 1 / 10 ∧ 1 ≤ δ₃ * (X : ℝ) ∧
      ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ) ≤ 2 * δ₃ * (X : ℝ) ∧
      M_q * (3 / δ₁) ^ bracketExp1 U V * ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ) := by
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, hκ₃4, _, _, _, _, h123⟩
  have hμ0 : 0 < μ' := by linarith
  obtain ⟨X₁, _, hX₁⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₃ / μ')
  obtain ⟨X₂, _, hX₂⟩ := exists_nat_rpow_gt (C := 1)
    (by linarith [div_le_self hκ₃.le hμ'1] : 0 < 1 - κ₃ / μ')
  have hα3 : 0 < (κ₃ - (bracketExp1 U V : ℝ) * κ₁) / μ' := div_pos (by
    have hE1 : (1 : ℝ) ≤ (bracketExp1 U V : ℝ) := by exact_mod_cast one_le_bracketExp1 U V
    have hE2 : (1 : ℝ) ≤ (bracketExp2 U V : ℝ) := by exact_mod_cast one_le_bracketExp2 U V
    nlinarith) hμ0
  obtain ⟨X₃, _, hX₃⟩ := exists_nat_rpow_gt (C := 2 * M_q * (3 : ℝ) ^ bracketExp1 U V) hα3
  refine ⟨max X₁ (max X₂ X₃), by omega, fun X hX ↦ ?_⟩
  intro δ₁ δ₃
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ₃X : 1 ≤ δ₃ * (X : ℝ) := by
    have hgt := hX₂ X (by omega)
    have heq : δ₃ * (X : ℝ) = (X : ℝ) ^ (1 - κ₃ / μ') := by
      dsimp only [δ₃]; nth_rw 2 [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    linarith
  have hceil : ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ) ≤ 2 * δ₃ * (X : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ δ₃ * (X : ℝ))]
  refine ⟨rpow_neg_div_lt_one_tenth hX1 (hX₁ X (by omega)), hδ₃X, hceil, ?_⟩
  have hfac : 2 * M_q * (3 / δ₁) ^ bracketExp1 U V * δ₃ ≤ 1 := by
    have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX₃ X (by omega))
    have hcomb : (X : ℝ) ^ ((bracketExp1 U V : ℝ) * (κ₁ / μ')) * (X : ℝ) ^ (-κ₃ / μ') =
        (X : ℝ) ^ (-((κ₃ - (bracketExp1 U V : ℝ) * κ₁) / μ')) := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have heq : 2 * M_q * (3 / δ₁) ^ bracketExp1 U V * δ₃ =
        (2 * M_q * (3 : ℝ) ^ bracketExp1 U V) *
          (X : ℝ) ^ (-((κ₃ - (bracketExp1 U V : ℝ) * κ₁) / μ')) := by
      dsimp only [δ₁, δ₃]; rw [div_rpow_neg_div 3 hX1 (bracketExp1 U V) κ₁ μ', ← hcomb]; ring
    linarith
  calc M_q * (3 / δ₁) ^ bracketExp1 U V * ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ)
    _ ≤ M_q * (3 / δ₁) ^ bracketExp1 U V * (2 * δ₃ * (X : ℝ)) := by gcongr
    _ = (2 * M_q * (3 / δ₁) ^ bracketExp1 U V * δ₃) * (X : ℝ) := by ring
    _ ≤ 1 * (X : ℝ) := mul_le_mul_of_nonneg_right hfac hXpos.le
    _ = (X : ℝ) := one_mul _

/-- Threshold ensuring `C_g2 * δ₁ ^ (-2 E₁) * √δ₂ ≤ √δ₁` for the `G₂`-equidistributed branch. -/
lemma exists_g2_bracket_minor_le_sqrt_delta1 {U V : ℕ} {μ' κ₁ κ₂ κ₃ C_g2 : ℝ}
    (hμ'1 : 1 ≤ μ') (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      C_g2 * ((X : ℝ) ^ (-κ₁ / μ')) ^ (-2 * (bracketExp1 U V : ℝ)) *
          Real.sqrt ((X : ℝ) ^ (-κ₂ / μ')) ≤
        Real.sqrt ((X : ℝ) ^ (-κ₁ / μ')) := by
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, _, _, _, _, h12, _, _, _⟩
  have hμ0 : 0 < μ' := by linarith
  have hα : 0 < (κ₂ / 2 - (2 * (bracketExp1 U V : ℝ) + 1 / 2) * κ₁) / μ' :=
    div_pos (by linarith) hμ0
  obtain ⟨X₀, hX₀1, hX₀⟩ := exists_nat_rpow_gt (C := max C_g2 1) hα
  refine ⟨X₀, hX₀1, fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX₀ X hX)
  have hpow : ((X : ℝ) ^ (-κ₁ / μ')) ^ (-2 * (bracketExp1 U V : ℝ)) *
      Real.sqrt ((X : ℝ) ^ (-κ₂ / μ')) =
      (X : ℝ) ^ (-((κ₂ / 2 - (2 * (bracketExp1 U V : ℝ) + 1 / 2) * κ₁) / μ')) *
        Real.sqrt ((X : ℝ) ^ (-κ₁ / μ')) := by
    rw [← Real.rpow_mul hXpos.le, sqrt_rpow_neg_div hX1 κ₂ μ', sqrt_rpow_neg_div hX1 κ₁ μ',
      ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
  have hC : C_g2 * (X : ℝ) ^ (-((κ₂ / 2 - (2 * (bracketExp1 U V : ℝ) + 1 / 2) * κ₁) / μ')) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (le_max_left C_g2 1)
      (Real.rpow_pos_of_pos hXpos _).le).trans hlt.le
  rw [mul_assoc, hpow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)).trans_eq (one_mul _)

/-- Exact representative-replacement bound `E'` for polynomial `ε₃(n)` (`main.tex:836-844`). -/
private lemma norm_F1Heis_poly_eps_sub_le {PR QR R : Polynomial ℝ} {U V X : ℕ}
    {t x₁ z₁ M_Q M_R L_P L_Q L_R : ℝ} {n n_rep : ℤ} {g : TauCeti.HeisenbergGroup ℝ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hX1 : 1 ≤ X)
    (hgy : g.y = R.eval (n : ℝ))
    (hP_lip : |PR.eval (n : ℝ) - PR.eval (n_rep : ℝ)| ≤
      L_P * (X : ℝ) ^ (U - 1) * |(n : ℝ) - (n_rep : ℝ)|)
    (hQ_lip : |QR.eval (n : ℝ) - QR.eval (n_rep : ℝ)| ≤
      L_Q * (X : ℝ) ^ (U - 1) * |(n : ℝ) - (n_rep : ℝ)|)
    (hR_lip : |R.eval (n : ℝ) - R.eval (n_rep : ℝ)| ≤
      L_R * (X : ℝ) ^ (V - 1) * |(n : ℝ) - (n_rep : ℝ)|)
    (hQ_bd : |QR.eval (n_rep : ℝ)| ≤ M_Q * (X : ℝ) ^ U)
    (hR_bd : |R.eval (n : ℝ)| ≤ M_R * (X : ℝ) ^ V)
    (hMQ : 0 ≤ M_Q) (_hMR : 0 ≤ M_R) (hLP : 0 ≤ L_P) (hLQ : 0 ≤ L_Q) (_hLR : 0 ≤ L_R) :
    ‖F1Heis (⟨t * QR.eval (n : ℝ), 0,
        t * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * R.eval (n : ℝ))⟩ * g * ⟨x₁, 0, z₁⟩) -
      F1Heis (⟨t * QR.eval (n_rep : ℝ), 0,
        t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ))⟩ *
        g * ⟨x₁, 0, z₁⟩)‖ ≤
      2 * Real.pi * |t| * (L_P + L_Q * (M_R + 1) + M_Q * L_R) *
        (X : ℝ) ^ (U + V - 1) * |(n : ℝ) - (n_rep : ℝ)| := by
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [F1Heis_def, F1Heis_def]
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, mul_zero, add_zero, zero_add, hgy]
  refine (norm_e_sub_e_le _ _).trans ?_
  rw [show (t * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * R.eval (n : ℝ)) + g.z +
        t * QR.eval (n : ℝ) * R.eval (n : ℝ) + z₁ -
        (t * QR.eval (n : ℝ) + g.x + x₁) * (⌊R.eval (n : ℝ)⌋ : ℝ)) -
      (t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ)) + g.z +
        t * QR.eval (n_rep : ℝ) * R.eval (n : ℝ) + z₁ -
        (t * QR.eval (n_rep : ℝ) + g.x + x₁) * (⌊R.eval (n : ℝ)⌋ : ℝ)) =
      t * ((PR.eval (n : ℝ) - PR.eval (n_rep : ℝ)) -
        (QR.eval (n : ℝ) - QR.eval (n_rep : ℝ)) * (⌊R.eval (n : ℝ)⌋ : ℝ) -
        QR.eval (n_rep : ℝ) * (R.eval (n : ℝ) - R.eval (n_rep : ℝ))) by ring, abs_mul]
  have hfl : |(⌊R.eval (n : ℝ)⌋ : ℝ)| ≤ (M_R + 1) * (X : ℝ) ^ V := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ V := one_le_pow₀ hX1R
    exact (abs_floor_le_add_one _).trans (by nlinarith)
  have hU_le : (X : ℝ) ^ (U - 1) ≤ (X : ℝ) ^ (U + V - 1) := pow_le_pow_right₀ hX1R (by omega)
  have hUV1 : (X : ℝ) ^ (U - 1) * (X : ℝ) ^ V = (X : ℝ) ^ (U + V - 1) := by
    rw [← pow_add]; congr 1; omega
  have hUV2 : (X : ℝ) ^ U * (X : ℝ) ^ (V - 1) = (X : ℝ) ^ (U + V - 1) := by
    rw [← pow_add]; congr 1; omega
  have ht1 : |PR.eval (n : ℝ) - PR.eval (n_rep : ℝ)| ≤
      L_P * (X : ℝ) ^ (U + V - 1) * |(n : ℝ) - (n_rep : ℝ)| :=
    hP_lip.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le hLP) (abs_nonneg _))
  have ht2 : |(QR.eval (n : ℝ) - QR.eval (n_rep : ℝ)) * (⌊R.eval (n : ℝ)⌋ : ℝ)| ≤
      L_Q * (M_R + 1) * (X : ℝ) ^ (U + V - 1) * |(n : ℝ) - (n_rep : ℝ)| := by
    rw [abs_mul]
    exact (mul_le_mul hQ_lip hfl (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← hUV1]; ring)
  have ht3 : |QR.eval (n_rep : ℝ) * (R.eval (n : ℝ) - R.eval (n_rep : ℝ))| ≤
      M_Q * L_R * (X : ℝ) ^ (U + V - 1) * |(n : ℝ) - (n_rep : ℝ)| := by
    rw [abs_mul]
    exact (mul_le_mul hQ_bd hR_lip (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← hUV2]; ring)
  have hcomb : |(PR.eval (n : ℝ) - PR.eval (n_rep : ℝ)) -
      (QR.eval (n : ℝ) - QR.eval (n_rep : ℝ)) * (⌊R.eval (n : ℝ)⌋ : ℝ) -
      QR.eval (n_rep : ℝ) * (R.eval (n : ℝ) - R.eval (n_rep : ℝ))| ≤
      (L_P + L_Q * (M_R + 1) + M_Q * L_R) * (X : ℝ) ^ (U + V - 1) * |(n : ℝ) - (n_rep : ℝ)| := by
    have htri1 := abs_sub
      ((PR.eval (n : ℝ) - PR.eval (n_rep : ℝ)) -
        (QR.eval (n : ℝ) - QR.eval (n_rep : ℝ)) * (⌊R.eval (n : ℝ)⌋ : ℝ))
      (QR.eval (n_rep : ℝ) * (R.eval (n : ℝ) - R.eval (n_rep : ℝ)))
    have htri2 := abs_sub (PR.eval (n : ℝ) - PR.eval (n_rep : ℝ))
      ((QR.eval (n : ℝ) - QR.eval (n_rep : ℝ)) * (⌊R.eval (n : ℝ)⌋ : ℝ))
    linarith only [htri1, htri2, ht1, ht2, ht3]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (abs_nonneg t))
    (by positivity : 0 ≤ 2 * Real.pi)
  linarith only [hmul]

/-- Shared polynomial Riemann sum-to-integral step on `[0, X]`. -/
private lemma norm_poly_k_avg_sub_integral_le {PR QR R : Polynomial ℝ} {U V X q' L j : ℕ}
    {t M_E : ℝ} (_hU1 : 1 ≤ U) (_hV1 : 1 ≤ V) (hq' : 1 ≤ q') (hL : 1 ≤ L) (hq'L : q' * L ≤ X)
    (hj : j ∈ Finset.Icc 1 q') (hME : 0 ≤ M_E)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) (X : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) (X : ℝ),
      |(PR.eval u - QR.eval u * R.eval u) - (PR.eval v - QR.eval v * R.eval v)| ≤
        M_E * (X : ℝ) ^ (U + V - 1) * |u - v|) :
    let K : ℕ := X / (q' * L)
    ‖(K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
        e (t * (PR.eval ((k * L * q' + j : ℕ) : ℝ) -
          QR.eval ((k * L * q' + j : ℕ) : ℝ) * R.eval ((k * L * q' + j : ℕ) : ℝ))) -
      (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ),
        e (t * (PR.eval v - QR.eval v * R.eval v))‖ ≤
      2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * (q' : ℝ) +
      2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) +
      2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * ((q' * L : ℕ) : ℝ) := by
  intro K
  have hq'L_pos : 0 < q' * L := Nat.mul_pos (by omega) (by omega)
  have hK1 : 1 ≤ K := (Nat.le_div_iff_mul_le hq'L_pos).mpr (by simpa using hq'L)
  set H : ℝ := ((q' * L : ℕ) : ℝ)
  have hHpos : 0 < H := by dsimp only [H]; positivity
  have hKX_le : (K : ℝ) * H ≤ (X : ℝ) := by
    dsimp only [K, H]; exact_mod_cast Nat.div_mul_le_self X (q' * L)
  have hX_le : (X : ℝ) ≤ ((K : ℝ) + 1) * H := by
    have hltR : (X : ℝ) < (K : ℝ) * H + H := by
      dsimp only [H]; exact_mod_cast (by have := Nat.lt_div_mul_add hq'L_pos (a := X)
                                         dsimp only [K]; omega : X < K * (q' * L) + q' * L)
    linarith
  have he_lip (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (X : ℝ))
      (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) (X : ℝ)) :
      ‖e (t * (PR.eval u - QR.eval u * R.eval u)) -
        e (t * (PR.eval v - QR.eval v * R.eval v))‖ ≤
        (2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1)) * |u - v| := by
    refine (norm_e_sub_e_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlip u hu v hv) (abs_nonneg t))
      (by positivity : 0 ≤ 2 * Real.pi)
    linarith only [h1]
  have hshift := norm_avg_range_sub_le
    (B := 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * (q' : ℝ)) hK1
    (fun k ↦ e (t * (PR.eval ((k * L * q' + j : ℕ) : ℝ) -
      QR.eval ((k * L * q' + j : ℕ) : ℝ) * R.eval ((k * L * q' + j : ℕ) : ℝ))))
    (fun k ↦ e (t * (PR.eval ((k : ℝ) * H) - QR.eval ((k : ℝ) * H) * R.eval ((k : ℝ) * H))))
    fun k hk ↦ by
      have hgrid := ap_grid_mem_Icc (X := X) (q' := q') (L := L) (m := 1) hj hk
        (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)
      have hn_le : ((k * L * q' + j : ℕ) : ℝ) ≤ (X : ℝ) := by
        have h1 := hgrid.2.1.2; rw [hgrid.1] at h1
        exact_mod_cast (by simpa using h1 : ((k * L * q' + j : ℕ) : ℤ) ≤ (X : ℤ))
      have hkH_le : (k : ℝ) * H ≤ (X : ℝ) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) hHpos.le).trans
          hKX_le
      exact (he_lip _ ⟨by positivity, hn_le⟩ _ ⟨by positivity, hkH_le⟩).trans
        (mul_le_mul_of_nonneg_left hgrid.2.2.2.2 (by positivity))
  have hriem := norm_riemann_avg_sub_integral_le (K := K) hK1 (H := H) (X := (X : ℝ))
    (C_lip := 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1)) hHpos (by positivity) hKX_le hX_le
    (f := fun v ↦ e (t * (PR.eval v - QR.eval v * R.eval v)))
    (fun _ _ ↦ (norm_e _).le) he_lip
  simp only [Complex.ofReal_natCast] at hriem
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
    e (t * (PR.eval ((k : ℝ) * H) - QR.eval ((k : ℝ) * H) * R.eval ((k : ℝ) * H)))) _).trans
    (by linarith only [hshift, hriem])

/-- Unified major-arc `G₃` equidistribution, AP-grid, and Riemann-sum assembly for
Lemmas 7.2 and 7.4. -/
lemma norm_major_arc_g3_poly_asymp_le
    {PR QR R : Polynomial ℝ} {U V X q' : ℕ} {B Q F_p : ℤ}
    {t μ' κ₁ κ₂ κ₃ M_q C_Q C_B C_F C_t : ℝ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hX1 : 1 ≤ X) (hμ'1 : 1 ≤ μ')
    (hPdeg : PR.natDegree ≤ U) (hQdeg : QR.natDegree ≤ U) (hRdeg : R.natDegree ≤ V)
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃)
    (hMq : 1 ≤ M_q) (hCQ : 1 ≤ C_Q) (hCB : 0 ≤ C_B) (hCF : 0 ≤ C_F) (hCt : 0 < C_t)
    (hq'1 : 1 ≤ q') (hQ1 : (1 : ℤ) ≤ Q) (hBQ : Even (B * Q))
    (hq'B : (q' : ℝ) ≤ M_q * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V)
    (hQB : (Q : ℝ) ≤ C_Q * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V)
    (hBB : |(B : ℝ)| ≤ C_B * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V)
    (hFB : |(F_p : ℝ)| ≤ C_F * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V)
    (htB : |t| ≤ C_t * (2 / (X : ℝ) ^ (-κ₂ / μ')) ^ bracketExp2 U V / (X : ℝ) ^ (U + V))
    (hδ₃10 : (X : ℝ) ^ (-κ₃ / μ') < 1 / 10)
    (hδ₃X : 1 ≤ (X : ℝ) ^ (-κ₃ / μ') * (X : ℝ))
    (hceil_le : ((Nat.ceil ((X : ℝ) ^ (-κ₃ / μ') * (X : ℝ)) : ℕ) : ℝ) ≤
      2 * (X : ℝ) ^ (-κ₃ / μ') * (X : ℝ))
    (hq'L_bound : M_q * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V *
      ((Nat.ceil ((X : ℝ) ^ (-κ₃ / μ') * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ))
    (hEq3 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 1)
      ((X : ℝ) ^ (-κ₃ / μ')) X (g3TildeSeq Q R))
    (f : ℤ → ℂ) (hf : ∀ n : ℤ, ‖f n‖ ≤ 1)
    (charFactor : ℕ → ℂ) (hcf : ∀ j : ℕ, ‖charFactor j‖ ≤ 1)
    (x₁ z₁ : ℕ → ℝ) (hQx1 : ∀ j ∈ Finset.Icc 1 q', ∃ m : ℤ, (Q : ℝ) * x₁ j = (m : ℝ))
    (hf_eq : ∀ j ∈ Finset.Icc 1 q', ∀ r : ℕ,
      let n : ℕ := r * q' + j
      f (n : ℤ) =
        F1Heis (⟨t * QR.eval (n : ℝ), 0,
            t * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * R.eval (n : ℝ))⟩ *
          g3Map B Q F_p (g3TildeSeq Q R (n : ℤ)) * ⟨x₁ j, 0, z₁ j⟩))
    (hint_diff : ∀ j ∈ Finset.Icc 1 q', ∀ n_rep : ℕ, (n_rep : ℝ) ≤ (X : ℝ) →
      let M_Q : ℝ := ∑ i ∈ Finset.range (U + 1), |QR.coeff i|
      ‖(∫ u in (0 : ℝ)..1, F3Coord B Q F_p (t * QR.eval (n_rep : ℝ))
          (t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ)))
          (x₁ j) (z₁ j) (fun _ ↦ u)) -
        e (t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ))) *
          charFactor j‖ ≤
        2 * Real.pi * M_Q * C_t * (2 : ℝ) ^ bracketExp2 U V *
          ((X : ℝ) ^ (-κ₂ / μ')) ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) *
          Real.sqrt ((X : ℝ) ^ (-κ₃ / μ'))) :
    let M_Q : ℝ := ∑ i ∈ Finset.range (U + 1), |QR.coeff i|
    let M_R : ℝ := ∑ i ∈ Finset.range (V + 1), |R.coeff i|
    let L_P : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |PR.coeff i|
    let L_Q : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |QR.coeff i|
    let L_R : ℝ := ∑ i ∈ Finset.range (V + 1), (i : ℝ) * |R.coeff i|
    let M_E : ℝ := L_P + L_Q * (M_R + 1) + M_Q * L_R
    let B₁ : ℝ := (3 : ℝ) ^ bracketExp1 U V
    let B₂ : ℝ := (2 : ℝ) ^ bracketExp2 U V
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, f (n : ℤ) -
      ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charFactor j) *
        ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ),
          e (t * (PR.eval v - QR.eval v * R.eval v)))‖ ≤
      (10 * Real.pi * M_E * M_q * C_t * B₁ * B₂ +
        30 * ((C_Q + C_B + C_F) * B₁ + M_Q * C_Q * C_t * B₁ * B₂ + 1) +
        2 * Real.pi * M_Q * C_t * B₂ + 8 * M_q * B₁) *
        ((X : ℝ) ^ (-κ₂ / μ')) ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) *
        Real.sqrt ((X : ℝ) ^ (-κ₃ / μ')) := by
  intro M_Q M_R L_P L_Q L_R M_E B₁ B₂
  set δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
  set D : ℝ := ((X : ℝ) ^ (-κ₂ / μ')) ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ))
  set L : ℕ := Nat.ceil (δ₃ * (X : ℝ))
  set K : ℕ := X / (q' * L)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ₃0 : 0 < δ₃ := Real.rpow_pos_of_pos hXpos _
  have hQne : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hMQ : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMR : 0 ≤ M_R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLP : 0 ≤ L_P := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hLQ : 0 ≤ L_Q := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hLR : 0 ≤ L_R := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hME : 0 ≤ M_E := by dsimp only [M_E]; positivity
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.le_ceil (δ₃ * (X : ℝ)); rw [show Nat.ceil (δ₃ * (X : ℝ)) = 0 from h0] at this
    simp at this; linarith
  have hq'L_le : q' * L ≤ X := by
    have h1 : (q' : ℝ) * (L : ℝ) ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_right hq'B (by positivity)).trans hq'L_bound
    exact_mod_cast (by simpa [Nat.cast_mul] using h1 : ((q' * L : ℕ) : ℝ) ≤ (X : ℝ))
  have hK1 : 1 ≤ K :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (by simpa using hq'L_le)
  obtain ⟨h1D, h3D, _, h32D, hδ₃s, hXinv_s⟩ := delta2_bracket_scale hX1 hμ'1 hκ
  have hq'D : (q' : ℝ) ≤ M_q * B₁ * D :=
    (hq'B.trans (mul_le_mul_of_nonneg_left h3D (by positivity))).trans_eq (by ring)
  have hQD : (Q : ℝ) ≤ C_Q * B₁ * D :=
    (hQB.trans (mul_le_mul_of_nonneg_left h3D (by positivity))).trans_eq (by ring)
  have hBD : |(B : ℝ)| ≤ C_B * B₁ * D :=
    (hBB.trans (mul_le_mul_of_nonneg_left h3D hCB)).trans_eq (by ring)
  have hFD : |(F_p : ℝ)| ≤ C_F * B₁ * D :=
    (hFB.trans (mul_le_mul_of_nonneg_left h3D hCF)).trans_eq (by ring)
  have ht_mul_XUV (M_r r_val : ℝ) (hMr : 0 ≤ M_r) (hr0 : 0 ≤ r_val)
      (hrB : r_val ≤ M_r * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V) :
      |t| * r_val * (X : ℝ) ^ (U + V) ≤ M_r * C_t * B₁ * B₂ * D := by
    calc |t| * r_val * (X : ℝ) ^ (U + V)
      _ ≤ (C_t * (2 / (X : ℝ) ^ (-κ₂ / μ')) ^ bracketExp2 U V / (X : ℝ) ^ (U + V)) *
            (M_r * (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V) * (X : ℝ) ^ (U + V) :=
          mul_le_mul_of_nonneg_right (mul_le_mul htB hrB hr0 (by positivity)) (by positivity)
      _ = M_r * C_t * ((3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V *
            (2 / (X : ℝ) ^ (-κ₂ / μ')) ^ bracketExp2 U V) := by
          field_simp [(pow_pos hXpos (U + V)).ne']
      _ ≤ M_r * C_t * (B₁ * B₂ * D) := by gcongr
      _ = M_r * C_t * B₁ * B₂ * D := by ring
  have htq'X := ht_mul_XUV M_q (q' : ℝ) (by positivity) (by positivity) hq'B
  have htQX := ht_mul_XUV C_Q (Q : ℝ) (by positivity)
    (by exact_mod_cast (by omega : (0 : ℤ) ≤ Q)) hQB
  have hXpow_split : (X : ℝ) ^ (U + V - 1) * (X : ℝ) = (X : ℝ) ^ (U + V) := by
    rw [← pow_succ]; congr 1; omega
  have hXU_le : (X : ℝ) ^ U ≤ (X : ℝ) ^ (U + V) := pow_le_pow_right₀ hX1R (by omega)
  set C_eq : ℝ := (C_Q + C_B + C_F) * B₁ + M_Q * C_Q * C_t * B₁ * B₂ + 1
  set E_blk : ℝ := (4 * Real.pi * M_E * M_q * C_t * B₁ * B₂ +
    30 * C_eq + 2 * Real.pi * M_Q * C_t * B₂) * D * Real.sqrt δ₃
  have hblock (j : ℕ) (hj : j ∈ Finset.Icc 1 q') (k : ℕ) (hk : k ∈ Finset.range K) :
      ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) -
        e (t * (PR.eval ((k * L * q' + j : ℕ) : ℝ) -
          QR.eval ((k * L * q' + j : ℕ) : ℝ) * R.eval ((k * L * q' + j : ℕ) : ℝ))) *
          charFactor j‖ ≤ E_blk := by
    set n_rep : ℕ := k * L * q' + j
    set x₀ : ℝ := t * QR.eval (n_rep : ℝ)
    set z₀ : ℝ := t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ))
    let n₀ : ℤ := (n_rep : ℤ) - (q' : ℤ)
    have hrep_le : (n_rep : ℝ) ≤ (X : ℝ) := by
      have hg1 := ap_grid_mem_Icc (X := X) (q' := q') (L := L) (m := 1) hj hk
        (Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩)
      have h1 := hg1.2.1.2; rw [hg1.1] at h1
      exact_mod_cast (by simpa [n_rep] using h1 : (n_rep : ℤ) ≤ (X : ℤ))
    have hE' := norm_avg_Icc_sub_le hL1
      (fun m ↦ f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ))
      (fun m ↦ F3Coord B Q F_p x₀ z₀ (x₁ j) (z₁ j) (g3TildeSeq Q R (n₀ + (m : ℤ) * (q' : ℤ))))
      (B := 4 * Real.pi * M_E * M_q * C_t * B₁ * B₂ * D * Real.sqrt δ₃) fun m hm ↦ by
        have hg := ap_grid_mem_Icc (X := X) (q' := q') (L := L) (m := m) hj hk hm
        set n : ℕ := (k * L + (m - 1)) * q' + j
        have hn_eq : n₀ + (m : ℤ) * (q' : ℤ) = (n : ℤ) := hg.1
        have hn_le : (n : ℝ) ≤ (X : ℝ) := by
          have h1 := hg.2.1.2; rw [hn_eq] at h1; exact_mod_cast h1
        rw [hn_eq, hf_eq j hj (k * L + (m - 1)), F3Coord_def]
        have hbd := norm_F1Heis_poly_eps_sub_le (PR := PR) (QR := QR) (R := R) (U := U) (V := V)
          (X := X) (t := t) (x₁ := x₁ j) (z₁ := z₁ j) (M_Q := M_Q) (M_R := M_R)
          (L_P := L_P) (L_Q := L_Q) (L_R := L_R) (n := (n : ℤ)) (n_rep := (n_rep : ℤ))
          (g := g3Map B Q F_p (g3TildeSeq Q R (n : ℤ))) hU1 hV1 hX1
          (by simp [g3TildeSeq_def]; field_simp [hQne])
          (abs_poly_eval_sub_le_lip hPdeg hX1 (by positivity) (by simpa using hn_le)
            (by positivity) (by simpa using hrep_le))
          (abs_poly_eval_sub_le_lip hQdeg hX1 (by positivity) (by simpa using hn_le)
            (by positivity) (by simpa using hrep_le))
          (abs_poly_eval_sub_le_lip hRdeg hX1 (by positivity) (by simpa using hn_le)
            (by positivity) (by simpa using hrep_le))
          (abs_poly_eval_le hQdeg hX1 (by positivity) (by simpa using hrep_le))
          (abs_poly_eval_le hRdeg hX1 (by positivity) (by simpa using hn_le))
          hMQ hMR hLP hLQ hLR
        have hd2 : |(n : ℝ) - (n_rep : ℝ)| ≤ 2 * δ₃ * (X : ℝ) * (q' : ℝ) :=
          (by simpa [n, n_rep, Nat.cast_mul] using hg.2.2.2.1 : |(n : ℝ) - (n_rep : ℝ)| ≤
            (L : ℝ) * (q' : ℝ)).trans (mul_le_mul_of_nonneg_right hceil_le (by positivity))
        calc _ ≤ 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * |(n : ℝ) - (n_rep : ℝ)| := by
              simpa only [x₀, z₀, M_E, Int.cast_natCast] using hbd
          _ ≤ 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * (2 * δ₃ * (X : ℝ) * (q' : ℝ)) := by
              gcongr
          _ = 4 * Real.pi * M_E * (|t| * (q' : ℝ) * ((X : ℝ) ^ (U + V - 1) * (X : ℝ))) * δ₃ := by
              ring
          _ = 4 * Real.pi * M_E * (|t| * (q' : ℝ) * (X : ℝ) ^ (U + V)) * δ₃ := by rw [hXpow_split]
          _ ≤ 4 * Real.pi * M_E * (M_q * C_t * B₁ * B₂ * D) * Real.sqrt δ₃ := by gcongr
          _ = _ := by ring
    have hequid := equidG3_prog_approx (B := B) (Q := Q) (F_p := F_p) (x₀ := x₀) (z₀ := z₀)
      (x₁ := x₁ j) (z₁ := z₁ j) hQ1 hBQ (hQx1 j hj) hδ₃0 hδ₃10.le
      ((QuotientGroup.isCoordTotallyEquidistributed_iff _ _ _ _).mp hEq3
        n₀ q' L hq'1 hL1 (Nat.le_ceil _) fun m hm ↦ (ap_grid_mem_Icc hj hk hm).2.1)
    have hequid_bd :
        ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
            F3Coord B Q F_p x₀ z₀ (x₁ j) (z₁ j) (g3TildeSeq Q R (n₀ + (m : ℤ) * (q' : ℤ))) -
          ∫ u in (0 : ℝ)..1, F3Coord B Q F_p x₀ z₀ (x₁ j) (z₁ j) (fun _ ↦ u)‖ ≤
        30 * C_eq * D * Real.sqrt δ₃ := by
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ Q)
      have hx₀Q : |x₀| * (Q : ℝ) ≤ M_Q * C_Q * C_t * B₁ * B₂ * D := by
        calc |x₀| * (Q : ℝ) = |t| * |QR.eval (n_rep : ℝ)| * (Q : ℝ) := by
              dsimp only [x₀]; rw [abs_mul]
          _ ≤ |t| * (M_Q * (X : ℝ) ^ U) * (Q : ℝ) := by
              gcongr; exact abs_poly_eval_le hQdeg hX1 (by positivity) hrep_le
          _ = M_Q * (|t| * (Q : ℝ) * (X : ℝ) ^ U) := by ring
          _ ≤ M_Q * (|t| * (Q : ℝ) * (X : ℝ) ^ (U + V)) := by gcongr
          _ ≤ M_Q * (C_Q * C_t * B₁ * B₂ * D) := by gcongr
          _ = M_Q * C_Q * C_t * B₁ * B₂ * D := by ring
      have hcoef : (Q : ℝ) + |(B : ℝ)| + |(F_p : ℝ)| + |x₀| * (Q : ℝ) + 1 ≤ C_eq * D := by
        rw [show C_eq * D = C_Q * B₁ * D + C_B * B₁ * D + C_F * B₁ * D +
            M_Q * C_Q * C_t * B₁ * B₂ * D + D by dsimp only [C_eq]; ring]
        linarith only [hQD, hBD, hFD, hx₀Q, h1D]
      exact hequid.trans ((by gcongr : 30 * ((Q : ℝ) + |(B : ℝ)| + |(F_p : ℝ)| +
        |x₀| * (Q : ℝ) + 1) * Real.sqrt δ₃ ≤ 30 * (C_eq * D) * Real.sqrt δ₃).trans_eq (by ring))
    refine (norm_sub_le_three _ ((L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
      F3Coord B Q F_p x₀ z₀ (x₁ j) (z₁ j) (g3TildeSeq Q R (n₀ + (m : ℤ) * (q' : ℤ))))
      (∫ u in (0 : ℝ)..1, F3Coord B Q F_p x₀ z₀ (x₁ j) (z₁ j) (fun _ ↦ u)) _).trans ?_
    exact (add_le_add (add_le_add hE' hequid_bd) (hint_diff j hj n_rep hrep_le)).trans_eq
      (by dsimp only [E_blk]; ring)
  have hgrid := avg_Icc_eq_ap_grid_add_err hq'1 hL1 hq'L_le f hf
  have hgrid_bd : 2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) ≤ 4 * M_q * B₁ * D * Real.sqrt δ₃ := by
    calc 2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) = 2 * (q' : ℝ) * (L : ℝ) / (X : ℝ) := by push_cast; ring
      _ ≤ 2 * (q' : ℝ) * (2 * δ₃ * (X : ℝ)) / (X : ℝ) := by gcongr
      _ = 4 * (q' : ℝ) * δ₃ := by field_simp [hXpos.ne']; ring
      _ ≤ 4 * (M_q * B₁ * D) * Real.sqrt δ₃ := by gcongr
      _ = _ := by ring
  have hphase_lip (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (X : ℝ))
      (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) (X : ℝ)) :
      |(PR.eval u - QR.eval u * R.eval u) - (PR.eval v - QR.eval v * R.eval v)| ≤
        M_E * (X : ℝ) ^ (U + V - 1) * |u - v| := by
    have hU_le : (X : ℝ) ^ (U - 1) ≤ (X : ℝ) ^ (U + V - 1) := pow_le_pow_right₀ hX1R (by omega)
    have hUV1 : (X : ℝ) ^ (U - 1) * (X : ℝ) ^ V = (X : ℝ) ^ (U + V - 1) := by
      rw [← pow_add]; congr 1; omega
    have hUV2 : (X : ℝ) ^ U * (X : ℝ) ^ (V - 1) = (X : ℝ) ^ (U + V - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [show (PR.eval u - QR.eval u * R.eval u) - (PR.eval v - QR.eval v * R.eval v) =
        (PR.eval u - PR.eval v) - (QR.eval u - QR.eval v) * R.eval u -
          QR.eval v * (R.eval u - R.eval v) by ring]
    have ht1 : |PR.eval u - PR.eval v| ≤ L_P * (X : ℝ) ^ (U + V - 1) * |u - v| :=
      (abs_poly_eval_sub_le_lip hPdeg hX1 hu.1 hu.2 hv.1 hv.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le hLP) (abs_nonneg _))
    have ht2 : |(QR.eval u - QR.eval v) * R.eval u| ≤
        L_Q * (M_R + 1) * (X : ℝ) ^ (U + V - 1) * |u - v| := by
      rw [abs_mul]
      have hRu : |R.eval u| ≤ (M_R + 1) * (X : ℝ) ^ V :=
        (abs_poly_eval_le hRdeg hX1 hu.1 hu.2).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      exact (mul_le_mul (abs_poly_eval_sub_le_lip hQdeg hX1 hu.1 hu.2 hv.1 hv.2) hRu
        (abs_nonneg _) (by positivity)).trans_eq (by rw [← hUV1]; ring)
    have ht3 : |QR.eval v * (R.eval u - R.eval v)| ≤
        M_Q * L_R * (X : ℝ) ^ (U + V - 1) * |u - v| := by
      rw [abs_mul]
      exact (mul_le_mul (abs_poly_eval_le hQdeg hX1 hv.1 hv.2)
        (abs_poly_eval_sub_le_lip hRdeg hX1 hu.1 hu.2 hv.1 hv.2) (abs_nonneg _)
        (by positivity)).trans_eq (by rw [← hUV2]; ring)
    have htri1 := abs_sub ((PR.eval u - PR.eval v) - (QR.eval u - QR.eval v) * R.eval u)
      (QR.eval v * (R.eval u - R.eval v))
    have htri2 := abs_sub (PR.eval u - PR.eval v) ((QR.eval u - QR.eval v) * R.eval u)
    dsimp only [M_E]; linarith only [htri1, htri2, ht1, ht2, ht3]
  let I_osc : ℂ := (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (t * (PR.eval v - QR.eval v * R.eval v))
  have hriem_j (j : ℕ) (hj : j ∈ Finset.Icc 1 q') :
      ‖((K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
          e (t * (PR.eval ((k * L * q' + j : ℕ) : ℝ) -
            QR.eval ((k * L * q' + j : ℕ) : ℝ) * R.eval ((k * L * q' + j : ℕ) : ℝ))) *
            charFactor j) -
        I_osc * charFactor j‖ ≤
        (6 * Real.pi * M_E * M_q * C_t * B₁ * B₂ + 4 * M_q * B₁) * D * Real.sqrt δ₃ := by
    rw [← Finset.sum_mul, ← mul_assoc, ← sub_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hcf j)).trans ?_
    have hr := norm_poly_k_avg_sub_integral_le (PR := PR) (QR := QR) (R := R)
      (t := t) (M_E := M_E) hU1 hV1 hq'1 hL1 hq'L_le hj hME hphase_lip
    have ht1 : 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * (q' : ℝ) ≤
        2 * Real.pi * M_E * M_q * C_t * B₁ * B₂ * D * Real.sqrt δ₃ := by
      calc 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * (q' : ℝ)
        _ = 2 * Real.pi * M_E * (|t| * (q' : ℝ) * ((X : ℝ) ^ (U + V - 1) * (X : ℝ))) *
              (X : ℝ)⁻¹ := by field_simp [hXpos.ne']
        _ = 2 * Real.pi * M_E * (|t| * (q' : ℝ) * (X : ℝ) ^ (U + V)) * (X : ℝ)⁻¹ := by
            rw [hXpow_split]
        _ ≤ 2 * Real.pi * M_E * (M_q * C_t * B₁ * B₂ * D) * Real.sqrt δ₃ := by gcongr
        _ = _ := by ring
    have ht3 : 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * ((q' * L : ℕ) : ℝ) ≤
        4 * Real.pi * M_E * M_q * C_t * B₁ * B₂ * D * Real.sqrt δ₃ := by
      calc 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * ((q' * L : ℕ) : ℝ)
        _ = 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * ((q' : ℝ) * (L : ℝ)) := by
            push_cast; ring
        _ ≤ 2 * Real.pi * |t| * M_E * (X : ℝ) ^ (U + V - 1) * ((q' : ℝ) * (2 * δ₃ * (X : ℝ))) := by
            gcongr
        _ = 4 * Real.pi * M_E * (|t| * (q' : ℝ) * ((X : ℝ) ^ (U + V - 1) * (X : ℝ))) * δ₃ := by
            ring
        _ = 4 * Real.pi * M_E * (|t| * (q' : ℝ) * (X : ℝ) ^ (U + V)) * δ₃ := by rw [hXpow_split]
        _ ≤ 4 * Real.pi * M_E * (M_q * C_t * B₁ * B₂ * D) * Real.sqrt δ₃ := by gcongr
        _ = _ := by ring
    dsimp only [I_osc, K] at hr ⊢; linarith only [hr, ht1, hgrid_bd, ht3]
  have hstep_j :
      ‖(q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q',
          (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
            (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) -
        ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charFactor j) * I_osc‖ ≤
        E_blk + (6 * Real.pi * M_E * M_q * C_t * B₁ * B₂ + 4 * M_q * B₁) * D * Real.sqrt δ₃ := by
    rw [show ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charFactor j) * I_osc =
        (q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', I_osc * charFactor j by rw [← Finset.mul_sum]; ring]
    refine norm_avg_Icc_sub_le hq'1 _ _ fun j hj ↦ ?_
    have hk_avg := norm_avg_range_sub_le hK1 _ _ (hblock j hj)
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
      e (t * (PR.eval ((k * L * q' + j : ℕ) : ℝ) -
        QR.eval ((k * L * q' + j : ℕ) : ℝ) * R.eval ((k * L * q' + j : ℕ) : ℝ))) *
        charFactor j) _).trans (by linarith only [hk_avg, hriem_j j hj])
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q',
    (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
      (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ)) _).trans ?_
  have htri_sum := add_le_add (hgrid.trans hgrid_bd) hstep_j
  exact htri_sum.trans_eq (by dsimp only [E_blk]; ring)

/-- Repeated step shift for `HasIntClearingDen`: `(P(j + r * (h * q)) - P(j)) / q ∈ ℤ`. -/
lemma exists_int_sub_div_mul_step {h q : ℕ} {P : Polynomial ℚ}
    (hh : HasIntClearingDen h P) (hq : 1 ≤ q) (j : ℤ) (r : ℕ) :
    ∃ m : ℤ,
      ((P.map (algebraMap ℚ ℝ)).eval ((j + ((r * (h * q) : ℕ) : ℤ) : ℤ) : ℝ) -
        (P.map (algebraMap ℚ ℝ)).eval (j : ℝ)) / (q : ℝ) = (m : ℝ) := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨m₁, hm₁⟩ := ih
    obtain ⟨m₂, hm₂⟩ := exists_int_sub_div_of_hasIntClearingDen hh hq (j + ((r * (h * q) : ℕ) : ℤ))
    refine ⟨m₂ + m₁, ?_⟩
    have hstep : (((j + (((r + 1) * (h * q) : ℕ) : ℤ) : ℤ)) : ℝ) =
        (((j + ((r * (h * q) : ℕ) : ℤ) + ((h * q : ℕ) : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    rw [hstep, Int.cast_add m₂ m₁, ← hm₂, ← hm₁]
    ring

/-- Shared bound `2 π |t * QR(n_rep)| ≤ 2 π M_Q C_t B₂ D √δ₃` on a bracket major arc. -/
lemma two_pi_abs_t_mul_Q_rep_le {QR : Polynomial ℝ} {U V X n_rep : ℕ}
    {t μ' κ₁ κ₂ κ₃ C_t : ℝ} (hV1 : 1 ≤ V) (hX1 : 1 ≤ X) (hμ'1 : 1 ≤ μ')
    (hQdeg : QR.natDegree ≤ U) (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) (hCt : 0 < C_t)
    (hrep_le : (n_rep : ℝ) ≤ (X : ℝ))
    (htB : |t| ≤ C_t * (2 / (X : ℝ) ^ (-κ₂ / μ')) ^ bracketExp2 U V / (X : ℝ) ^ (U + V)) :
    2 * Real.pi * |t * QR.eval (n_rep : ℝ)| ≤
      2 * Real.pi * (∑ i ∈ Finset.range (U + 1), |QR.coeff i|) * C_t *
        (2 : ℝ) ^ bracketExp2 U V *
        ((X : ℝ) ^ (-κ₂ / μ')) ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) *
        Real.sqrt ((X : ℝ) ^ (-κ₃ / μ')) := by
  set M_Q : ℝ := ∑ i ∈ Finset.range (U + 1), |QR.coeff i|
  have hMQ : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  obtain ⟨_, _, h2D, _, _, hXinv_s⟩ := delta2_bracket_scale hX1 hμ'1 hκ
  have hXV : (X : ℝ) ≤ (X : ℝ) ^ V := by
    simpa only [pow_one] using pow_le_pow_right₀ hX1R hV1
  have hdiv_le : (X : ℝ) ^ U / (X : ℝ) ^ (U + V) ≤ (X : ℝ)⁻¹ := by
    rw [pow_add, div_mul_eq_div_div, div_self (pow_pos hXpos U).ne', one_div]
    exact inv_anti₀ hXpos hXV
  calc 2 * Real.pi * |t * QR.eval (n_rep : ℝ)|
    _ = 2 * Real.pi * (|t| * |QR.eval (n_rep : ℝ)|) := by rw [abs_mul]
    _ ≤ 2 * Real.pi * ((C_t * (2 / (X : ℝ) ^ (-κ₂ / μ')) ^ bracketExp2 U V /
          (X : ℝ) ^ (U + V)) * (M_Q * (X : ℝ) ^ U)) := by
        gcongr; exact abs_poly_eval_le hQdeg hX1 (by positivity) hrep_le
    _ = 2 * Real.pi * M_Q * C_t * (2 / (X : ℝ) ^ (-κ₂ / μ')) ^ bracketExp2 U V *
          ((X : ℝ) ^ U / (X : ℝ) ^ (U + V)) := by ring
    _ ≤ 2 * Real.pi * M_Q * C_t * ((2 : ℝ) ^ bracketExp2 U V *
          ((X : ℝ) ^ (-κ₂ / μ')) ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ))) *
          Real.sqrt ((X : ℝ) ^ (-κ₃ / μ')) := by
        have hstep : (X : ℝ) ^ U / (X : ℝ) ^ (U + V) ≤ Real.sqrt ((X : ℝ) ^ (-κ₃ / μ')) :=
          hdiv_le.trans hXinv_s
        gcongr
    _ = _ := by ring

/-- Periodic average equality when a function is both `T₁`-periodic and `T₂`-periodic. -/
lemma avg_range_eq_of_two_periods {T₁ T₂ : ℕ} (hT₁ : 1 ≤ T₁) (hT₂ : 1 ≤ T₂)
    {f : ℕ → ℂ} (h1 : ∀ n : ℕ, f (n + T₁) = f n) (h2 : ∀ n : ℕ, f (n + T₂) = f n) :
    (T₁ : ℂ)⁻¹ * ∑ j ∈ Finset.range T₁, f j = (T₂ : ℂ)⁻¹ * ∑ j ∈ Finset.range T₂, f j := by
  rw [← avg_range_mul_eq_of_periodic hT₁ hT₂ h1, mul_comm T₂ T₁,
    avg_range_mul_eq_of_periodic hT₂ hT₁ h2]

/-! ### Section 2: Lemmas 7.2 and 7.3 (`majorbracketlemma`, `majorbracketlemmaii`) -/

private lemma bracket_charAvg_periodic {P Q : Polynomial ℚ} {h q : ℕ} {a : ℤ}
    (hhP : HasIntClearingDen h P) (hhQ : HasIntClearingDen h Q) (hq : 1 ≤ q) (j : ℕ) :
    ((q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
        e ((a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) -
          (Q.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) * (m : ℝ)))) =
      ((q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
        e ((a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
          (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ)))) := by
  obtain ⟨mP, hmP⟩ := exists_int_sub_div_of_hasIntClearingDen hhP hq (j : ℤ)
  obtain ⟨mQ, hmQ⟩ := exists_int_sub_div_of_hasIntClearingDen hhQ hq (j : ℤ)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPdiff : (P.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) =
      (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mP : ℝ) * (q : ℝ) := by
    have := (div_eq_iff hq0).mp hmP; push_cast at this ⊢; linarith
  have hQdiff : (Q.map (algebraMap ℚ ℝ)).eval ((j + h * q : ℕ) : ℝ) =
      (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mQ : ℝ) * (q : ℝ) := by
    have := (div_eq_iff hq0).mp hmQ; push_cast at this ⊢; linarith
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hPdiff, hQdiff, show (a : ℝ) / (q : ℝ) *
      (((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mP : ℝ) * (q : ℝ)) -
        ((Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) + (mQ : ℝ) * (q : ℝ)) * (m : ℝ)) =
      (a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
        (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ)) +
      (((a * (mP - mQ * (m : ℤ)) : ℤ) : ℝ)) by push_cast; field_simp [hq0]; ring, e_add_int]

/-- Double modular character average appearing on major arcs of Lemmas 7.2 and 7.3 (`main.tex:802`).
Defined by $\mathbb{E}_{j \bmod hq} \mathbb{E}_{m \bmod q} e((a/q)(P(j) - Q(j) m))$. -/
noncomputable def bracketCharAvg (P Q : Polynomial ℚ) (a : ℤ) (q h : ℕ) : ℂ :=
  ((h * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (h * q),
    (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
      e ((a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
        (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ)))

/-- Unfolding lemma for `bracketCharAvg`. -/
lemma bracketCharAvg_def (P Q : Polynomial ℚ) (a : ℤ) (q h : ℕ) :
    bracketCharAvg P Q a q h =
      ((h * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (h * q),
        (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
          e ((a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
            (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ))) := by rfl

/-- Normalized oscillatory integral appearing on major arcs of Lemmas 7.2, 7.3, and 7.4:
$X^{-1} \int_0^X e(t P(v) - t Q(v) R(v))\,dv$. -/
noncomputable def bracketOscInt (P Q : Polynomial ℚ) (R : Polynomial ℝ) (t : ℝ) (X : ℕ) : ℂ :=
  (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ),
    e (t * (P.map (algebraMap ℚ ℝ)).eval v - t * (Q.map (algebraMap ℚ ℝ)).eval v * R.eval v)

/-- Unfolding lemma for `bracketOscInt`. -/
lemma bracketOscInt_def (P Q : Polynomial ℚ) (R : Polynomial ℝ) (t : ℝ) (X : ℕ) :
    bracketOscInt P Q R t X =
      (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ),
        e (t * (P.map (algebraMap ℚ ℝ)).eval v -
          t * (Q.map (algebraMap ℚ ℝ)).eval v * R.eval v) := by rfl

/-- **Lemma 7.2 (Major-arc asymptotic)** (`majorbracketlemma`, `main.tex:794-851`): for any
major-arc approximation $\theta = a/q + t$ with
$1 \le q \le C_q (3/\delta_1)^{\mathrm{bracketExp1}}$ and
$|t| \le C_t (2/\delta_2)^{\mathrm{bracketExp2}} X^{-(U+V)}$, the bracket polynomial average
equals `bracketCharAvg P Q a q h * bracketOscInt P Q R t X` up to
$O(\delta_2^{-(\mathrm{bracketExp2}+1)} \delta_3^{1/2})$, uniformly over all common clearing
denominators $h$ of $P$ and $Q$. -/
theorem major_arc_asymp_bracket
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ κ₃ C_q C_t : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hR0 : R.eval 0 = 0) (hQint : IsIntValuedPoly Q)
    (hR_not_rat : NotRatPoly R)
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) (hCq : 0 < C_q) (hCt : 0 < C_t) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (a : ℤ) (q : ℕ) (t : ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
        1 ≤ q → (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V →
        |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) →
        ∀ (h : ℕ), HasIntClearingDen h P → HasIntClearingDen h Q →
          ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              e (((a : ℝ) / (q : ℝ) + t) * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
            bracketCharAvg P Q a q h * bracketOscInt P Q R t X‖ ≤
            C * δ₂ ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  let PR := P.map (algebraMap ℚ ℝ)
  let QR := Q.map (algebraMap ℚ ℝ)
  have hPRdeg : PR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hPdeg
  have hQRdeg : QR.natDegree ≤ U := Polynomial.natDegree_map_le.trans hU.symm.le
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, _, hκ₃, _, _, _, _, h13, _⟩
  obtain ⟨hP_d, hhP_d⟩ := exists_hasIntClearingDen P
  obtain ⟨hQ_d, hhQ_d⟩ := exists_hasIntClearingDen Q
  set h₀ : ℕ := hP_d * hQ_d
  have hh₀1 : 1 ≤ h₀ := Nat.mul_pos ((hasIntClearingDen_iff _ _).mp hhP_d).1
    ((hasIntClearingDen_iff _ _).mp hhQ_d).1
  have hh₀P : HasIntClearingDen h₀ P := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhP_d).2 k
    exact ⟨m * (hQ_d : ℤ), by dsimp only [h₀]; push_cast; linear_combination (hQ_d : ℚ) * hm⟩⟩
  have hh₀Q : HasIntClearingDen h₀ Q := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhQ_d).2 k
    exact ⟨(hP_d : ℤ) * m, by dsimp only [h₀]; push_cast; linear_combination (hP_d : ℚ) * hm⟩⟩
  set C_Q : ℝ := max C_q 1
  have hCQ1 : 1 ≤ C_Q := le_max_right _ _
  have hCq_le : C_q ≤ C_Q := le_max_left _ _
  set M_q : ℝ := (h₀ : ℝ) * C_Q
  have hMq1 : 1 ≤ M_q := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh₀1) hCQ1
  obtain ⟨X_g3, _, hXg3⟩ :=
    totalequidG3_poly_of_small_q (U := U) hV hV1 hR0 hR_not_rat hμ'1 hμ'R hκ₁ hκ₃ h13 hCQ1
  obtain ⟨X_ap, _, hXap⟩ := exists_ap_grid_bracket_threshold hμ'1 hκ hMq1
  set M_Q : ℝ := ∑ i ∈ Finset.range (U + 1), |QR.coeff i|
  set M_R : ℝ := ∑ i ∈ Finset.range (V + 1), |R.coeff i|
  set L_P : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |PR.coeff i|
  set L_Q : ℝ := ∑ i ∈ Finset.range (U + 1), (i : ℝ) * |QR.coeff i|
  set L_R : ℝ := ∑ i ∈ Finset.range (V + 1), (i : ℝ) * |R.coeff i|
  set M_E : ℝ := L_P + L_Q * (M_R + 1) + M_Q * L_R
  set B₁ : ℝ := (3 : ℝ) ^ bracketExp1 U V
  set B₂ : ℝ := (2 : ℝ) ^ bracketExp2 U V
  have hMQ : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMR : 0 ≤ M_R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLP : 0 ≤ L_P := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hLQ : 0 ≤ L_Q := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hLR : 0 ≤ L_R := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hME : 0 ≤ M_E := by dsimp only [M_E]; positivity
  set C : ℝ := 10 * Real.pi * M_E * M_q * C_t * B₁ * B₂ +
    30 * ((C_Q + 0 + 0) * B₁ + M_Q * C_Q * C_t * B₁ * B₂ + 1) +
    2 * Real.pi * M_Q * C_t * B₂ + 8 * M_q * B₁
  refine ⟨C, by positivity, max X_g3 X_ap, by omega, fun X hX a q t ↦ ?_⟩
  intro δ₁ δ₂ δ₃ hq hqB htB h hhP hhQ
  have hX1 : 1 ≤ X := by omega
  have hqRpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqB' : (q : ℝ) ≤ C_Q * (3 / δ₁) ^ bracketExp1 U V :=
    hqB.trans (mul_le_mul_of_nonneg_right hCq_le (by positivity))
  obtain ⟨hδ₃10, hδ₃X, hceil_le, hq'L_bound⟩ := hXap X (by omega)
  set q' : ℕ := h₀ * q
  have hq'1 : 1 ≤ q' := Nat.mul_pos hh₀1 hq
  have hq'B : (q' : ℝ) ≤ M_q * (3 / δ₁) ^ bracketExp1 U V := by
    dsimp only [q', M_q]; push_cast
    exact (mul_le_mul_of_nonneg_left hqB' (by positivity)).trans_eq (by ring)
  let f : ℤ → ℂ := fun n ↦
    e (((a : ℝ) / (q : ℝ) + t) * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))
  let charAvg (j : ℕ) : ℂ :=
    (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
      e ((a : ℝ) / (q : ℝ) * (PR.eval (j : ℝ) - QR.eval (j : ℝ) * (m : ℝ)))
  have hasm := norm_major_arc_g3_poly_asymp_le (PR := PR) (QR := QR) (R := R) (U := U) (V := V)
    (X := X) (q' := q') (B := 0) (Q := (q : ℤ)) (F_p := 0) (t := t) (μ' := μ')
    (κ₁ := κ₁) (κ₂ := κ₂) (κ₃ := κ₃) (M_q := M_q) (C_Q := C_Q) (C_B := 0) (C_F := 0) (C_t := C_t)
    hU1 hV1 hX1 hμ'1 hPRdeg hQRdeg hV.symm.le hκ hMq1 hCQ1 le_rfl le_rfl hCt
    hq'1 (by omega) ⟨0, by ring⟩ hq'B (by simpa using hqB') (by simp) (by simp) htB
    hδ₃10 hδ₃X hceil_le hq'L_bound (hXg3 X (by omega) q hq hqB') f (fun _ ↦ (norm_e _).le)
    charAvg
    (fun j ↦ by
      dsimp only [charAvg]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp))
        (by positivity)).trans_eq (inv_mul_cancel₀ hqRpos.ne'))
    (fun j ↦ (a : ℝ) / (q : ℝ) * QR.eval (j : ℝ)) (fun j ↦ (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ))
    (fun j _ ↦ ⟨a * intValPoly Q hQint (j : ℤ), by
      rw [Int.cast_mul, intValPoly_cast_real hQint (j : ℤ)]
      dsimp only [QR]; push_cast; field_simp [hqRpos.ne']⟩)
    (fun j _ r_step ↦ by
      set n : ℕ := r_step * q' + j
      obtain ⟨mP, hmP⟩ := exists_int_sub_div_mul_step hh₀P hq (j : ℤ) r_step
      obtain ⟨mQ, hmQ⟩ := exists_int_sub_div_mul_step hh₀Q hq (j : ℤ) r_step
      have hn_eq : ((j : ℤ) + ((r_step * (h₀ * q) : ℕ) : ℤ) : ℤ) = (n : ℤ) := by
        dsimp only [n, q']; push_cast; ring
      rw [hn_eq] at hmP hmQ
      have hP_step : PR.eval (n : ℝ) - PR.eval (j : ℝ) = (mP : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hqRpos.ne').mp hmP; simpa only [PR, Int.cast_natCast] using this
      have hQ_step : QR.eval (n : ℝ) - QR.eval (j : ℝ) = (mQ : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hqRpos.ne').mp hmQ; simpa only [QR, Int.cast_natCast] using this
      have hfac : (⟨((a : ℝ) / (q : ℝ) + t) * QR.eval (n : ℝ), R.eval (n : ℝ),
            ((a : ℝ) / (q : ℝ) + t) * PR.eval (n : ℝ)⟩ : TauCeti.HeisenbergGroup ℝ) =
          (⟨t * QR.eval (n : ℝ), 0, t * (PR.eval (n : ℝ) - QR.eval (n : ℝ) * R.eval (n : ℝ))⟩ *
            g3Map 0 (q : ℤ) 0 (g3TildeSeq (q : ℤ) R (n : ℤ)) *
            ⟨(a : ℝ) / (q : ℝ) * QR.eval (j : ℝ), 0, (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ)⟩) *
            ⟨((a * mQ : ℤ) : ℝ), 0, ((a * mP : ℤ) : ℝ)⟩ := by
        ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.mul_z, g3Map_x, g3Map_y, g3Map_z, g3TildeSeq_def,
          Matrix.cons_val_zero, Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
        · push_cast; field_simp [hqRpos.ne']; linear_combination (a : ℝ) * hQ_step
        · push_cast; field_simp [hqRpos.ne']
        · push_cast; field_simp [hqRpos.ne']; linear_combination 2 * (a : ℝ) * hP_step
      have h1 : f (n : ℤ) = F1Heis ⟨((a : ℝ) / (q : ℝ) + t) * QR.eval (n : ℝ), R.eval (n : ℝ),
            ((a : ℝ) / (q : ℝ) + t) * PR.eval (n : ℝ)⟩ := by
        dsimp only [f]; rw [F1Heis_def]; congr 1; push_cast; ring
      dsimp only; rw [h1, hfac]
      exact F1Heis_mul_int _ (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr
        ⟨a * mQ, 0, a * mP, by ext <;> simp⟩))
    (fun j _ n_rep hrep_le ↦ by
      set x₀ : ℝ := t * QR.eval (n_rep : ℝ)
      set z₀ : ℝ := t * (PR.eval (n_rep : ℝ) - QR.eval (n_rep : ℝ) * R.eval (n_rep : ℝ))
      set x₁ : ℝ := (a : ℝ) / (q : ℝ) * QR.eval (j : ℝ)
      set z₁ : ℝ := (a : ℝ) / (q : ℝ) * PR.eval (j : ℝ)
      have hsplit : ∫ u in (0 : ℝ)..1, F3Coord 0 (q : ℤ) 0 x₀ z₀ x₁ z₁ (fun _ ↦ u) =
          (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
            ∫ x in (0 : ℝ)..1, e (z₀ + z₁ - x₁ * (m : ℝ) + x₀ * x) := by
        rw [show (fun u : ℝ ↦ F3Coord 0 (q : ℤ) 0 x₀ z₀ x₁ z₁ (fun _ ↦ u)) =
            fun u ↦ (fun (m : ℤ) (x : ℝ) ↦ e (z₀ + z₁ - x₁ * (m : ℝ) + x₀ * x))
              ⌊(q : ℝ) * u⌋ (Int.fract ((q : ℝ) * u)) by
          funext u; rw [F3Coord_eq]
          simp only [Int.cast_zero, zero_mul, zero_div, zero_add, add_zero, Int.cast_natCast,
            Int.fract]; congr 1; ring]
        exact integral_piecewise_floor_eq_avg hq
          (fun m x ↦ e (z₀ + z₁ - x₁ * (m : ℝ) + x₀ * x))
          fun m _ ↦ (continuous_e.comp (continuous_const.add
            (continuous_const.mul continuous_id))).continuousOn
      have hchar_eq : e z₀ * charAvg j =
          (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, ∫ _x in (0 : ℝ)..1, e (z₀ + z₁ - x₁ * (m : ℝ)) := by
        dsimp only [charAvg, x₁, z₁]; rw [mul_left_comm, Finset.mul_sum]
        refine congr_arg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
        simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        rw [← e_add]; congr 1; ring
      rw [hsplit, hchar_eq]
      exact (norm_avg_range_sub_le (B := 2 * Real.pi * |x₀|) hq _ _ fun m _ ↦
        norm_integral_e_add_lin_sub_le (fun _ ↦ z₀ + z₁ - x₁ * (m : ℝ)) continuous_const x₀).trans
        (two_pi_abs_t_mul_Q_rep_le hV1 hX1 hμ'1 hQRdeg hκ hCt hrep_le htB))
  have hh1 : 1 ≤ h := ((hasIntClearingDen_iff h P).mp hhP).1
  have hchar_eq : (q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charAvg j =
      ((h * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (h * q), charAvg j := by
    rw [sum_Icc_eq_sum_range_of_periodic hq'1 (bracket_charAvg_periodic hh₀P hh₀Q hq)]
    exact avg_range_eq_of_two_periods hq'1 (Nat.mul_pos hh1 hq)
      (bracket_charAvg_periodic hh₀P hh₀Q hq) (bracket_charAvg_periodic hhP hhQ hq)
  rw [hchar_eq] at hasm
  have hint_eq : (∫ v in (0 : ℝ)..(X : ℝ), e (t * (PR.eval v - QR.eval v * R.eval v))) =
      ∫ v in (0 : ℝ)..(X : ℝ), e (t * PR.eval v - t * QR.eval v * R.eval v) :=
    intervalIntegral.integral_congr fun v _ ↦ by congr 1; ring
  rw [hint_eq] at hasm
  rw [bracketCharAvg_def, bracketOscInt_def]
  simpa only [f, charAvg, PR, QR, Int.cast_natCast] using hasm

private def BracketMajorMinorConclusion
    (P Q : Polynomial ℚ) (R : Polynomial ℝ) (U V : ℕ) (μ' κ₁ κ₂ κ₃ : ℝ) : Prop :=
  ∃ C₁ C₂ C_q C_t : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_q ∧ 0 < C_t ∧
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
      ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
            (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
        C₁ * Real.sqrt δ₁ ∨
        ∃ (a : ℤ) (q : ℕ) (t : ℝ),
          1 ≤ q ∧ (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
          |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
          θ = (a : ℝ) / (q : ℝ) + t ∧
          ∀ (h : ℕ), HasIntClearingDen h P → HasIntClearingDen h Q →
            ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
                e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                  (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
              bracketCharAvg P Q a q h * bracketOscInt P Q R t X‖ ≤
              C₂ * δ₂ ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) * Real.sqrt δ₃

/-- Shared dichotomy assembly combining `G₁` equidistribution, doubled `G₂` equidistribution,
major-arc localization, and `major_arc_asymp_bracket` for Lemmas 7.2 and 7.3. -/
private lemma major_minor_arc_bracket_of_g2_loc
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ κ₃ : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hPint : IsIntValuedPoly P) (hQint : IsIntValuedPoly Q) (hR_not_rat : NotRatPoly R)
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃)
    (hg2_loc : ∃ C_q C_t : ℝ, 0 < C_q ∧ 0 < C_t ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (θ : ℝ) (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (T : Polynomial ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        1 ≤ k₁ → (k₁ : ℝ) ≤ 2 * (3 / δ₁) ^ bracketExp1 U V →
        |(k₂ : ℝ)| ≤ 2 * (3 / δ₁) ^ bracketExp1 U V →
        (∀ i ∈ Finset.Icc 1 (max U V),
          |t' i| ≤ 2 * (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i) →
        (∀ i ∈ Finset.Icc 1 (max U V),
          binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) →
        T.eval 0 = 0 → T.natDegree ≤ max U V →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff T i = t' i) →
        ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
          (g2TildeSeq (k₁ : ℤ) k₂ P R T (binomCoeff R U)
            (binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) →
        k₂ = 0 ∧ ∃ (a₀ : ℤ) (q₀ : ℕ) (t₀ : ℝ),
          1 ≤ q₀ ∧ (q₀ : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
          |t₀| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
          θ = (a₀ : ℝ) / (q₀ : ℝ) + t₀) :
    BracketMajorMinorConclusion P Q R U V μ' κ₁ κ₂ κ₃ := by
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, hκ₃4, h1, h12, _, _, h123⟩
  have hμ0 : 0 < μ' := by linarith
  have hE1 : (1 : ℝ) ≤ (bracketExp1 U V : ℝ) := by exact_mod_cast one_le_bracketExp1 U V
  have hE2 : (1 : ℝ) ≤ (bracketExp2 U V : ℝ) := by exact_mod_cast one_le_bracketExp2 U V
  have hκ₂4 : κ₂ < 1 / 4 := by nlinarith
  have hκ₁₂ : (bracketExp1 U V : ℝ) * κ₁ < κ₂ := by nlinarith
  obtain ⟨X_d1, _, hXd1⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₁ / μ')
  obtain ⟨X_g1, _, hXg1⟩ := exists_binom_approx_of_not_equidG1 hU hV hU1 hV1 hPdeg hQ0 hR0
    hR_not_rat hμ'1 hμ'R hκ₁ h1
  obtain ⟨C_g2, _, X_g2a, _, hXg2a⟩ := expSum_bracket_le_of_totalequidG2_even hU hV hU1 hV1 hPdeg
    hP0 hQ0 hR0 hPint hQint hμ'1 hκ₁ hκ₂ hκ₂4 hκ₁₂ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨C_q, C_t, hCq, hCt, X_g2b, _, hXg2b⟩ := hg2_loc
  obtain ⟨C₂, hC₂, X_ma, _, hXma⟩ := major_arc_asymp_bracket hU hV hU1 hV1 hPdeg hR0
    hQint hR_not_rat hμ'1 hμ'R hκ hCq hCt
  obtain ⟨X_m, _, hXm⟩ := exists_g2_bracket_minor_le_sqrt_delta1 (C_g2 := C_g2) hμ'1 hκ
  refine ⟨25, C₂, C_q, C_t, by norm_num, hC₂, hCq, hCt,
    max (max X_d1 X_g1) (max (max X_g2a X_g2b) (max X_ma X_m)), by omega, fun X hX θ ↦ ?_⟩
  intro δ₁ δ₂ δ₃
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  by_cases hEq1 : QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1TildeSeq θ P Q R)
  · exact Or.inl (expSum_bracket_le_of_equidG1 (Real.rpow_pos_of_pos hXpos _)
      (rpow_neg_div_lt_one_tenth hX1 (hXd1 X (by omega))).le hEq1)
  · obtain ⟨k₁, k₂, a, t', A, T, hk₁1, hk₁B, hk₂B, ht'B, hθb, hA0, hAd, hAi, hAb, hT0, hTd, hTb,
      hθQ⟩ := hXg1 X (by omega) θ hEq1
    have h2k₁1 : 1 ≤ 2 * k₁ := by omega
    have h2k₁B : ((2 * k₁ : ℕ) : ℝ) ≤ 2 * (3 / δ₁) ^ bracketExp1 U V := by push_cast; linarith
    have h2k₂B : |((2 * k₂ : ℤ) : ℝ)| ≤ 2 * (3 / δ₁) ^ bracketExp1 U V := by
      push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith
    have h2t'B : ∀ i ∈ Finset.Icc 1 (max U V),
        |t' i| ≤ 2 * (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i := fun i hi ↦
      (ht'B i hi).trans (div_le_div_of_nonneg_right
        (by dsimp only [δ₁]; have h3p : (0 : ℝ) ≤ (3 / (X : ℝ) ^ (-κ₁ / μ')) ^ bracketExp1 U V := by
              positivity
            linarith)
        (by positivity))
    have h2θb : ∀ i ∈ Finset.Icc 1 (max U V),
        binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
          (((2 * a i : ℤ) : ℝ) - ((2 * k₂ : ℤ) : ℝ) * binomCoeff R i) / ((2 * k₁ : ℕ) : ℝ) +
            t' i := fun i hi ↦ by
      rw [hθb i hi]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : k₁ ≠ 0)]
    by_cases hEq2 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2TildeSeq ((2 * k₁ : ℕ) : ℤ) (2 * k₂) P R T (binomCoeff R U)
          (binomCoeff (Q.map (algebraMap ℚ ℝ)) U))
    · left
      have hbd := hXg2a X (by omega) θ (2 * k₁) (2 * k₂) (fun i ↦ 2 * a i) t'
        (Polynomial.C 2 * A) T h2k₁1 ⟨(k₁ : ℤ) * (2 * k₂), by push_cast; ring⟩
        h2k₁B h2k₂B h2t'B h2θb
        (by simp [hA0]) ((Polynomial.natDegree_C_mul_le _ _).trans hAd)
        (fun n ↦ by obtain ⟨m, hm⟩ := hAi n; exact ⟨2 * m, by simp [hm]⟩)
        (fun i hi ↦ by rw [binomCoeff_C_mul, hAb i hi]; push_cast; rfl)
        hT0 hTd hTb
        (fun n ↦ by
          have hn := hθQ n; simp only [Polynomial.eval_mul, Polynomial.eval_C]
          push_cast; rw [show (2 : ℝ) * (k₂ : ℝ) / (2 * (k₁ : ℝ)) = (k₂ : ℝ) / (k₁ : ℝ) by
            field_simp [Nat.cast_ne_zero.mpr (by omega : k₁ ≠ 0)],
            show (2 : ℝ) * A.eval (n : ℝ) / (2 * (k₁ : ℝ)) = A.eval (n : ℝ) / (k₁ : ℝ) by
              field_simp [Nat.cast_ne_zero.mpr (by omega : k₁ ≠ 0)]]
          exact hn)
        hEq2
      have hcomp := hXm X (by omega)
      linarith [Real.sqrt_nonneg δ₁]
    · right
      obtain ⟨_, a₀, q₀, t₀, hq₀1, hq₀B, ht₀B, hθ₀⟩ :=
        hXg2b X (by omega) θ (2 * k₁) (2 * k₂) (fun i ↦ 2 * a i) t' T
          h2k₁1 h2k₁B h2k₂B h2t'B h2θb hT0 hTd hTb hEq2
      refine ⟨a₀, q₀, t₀, hq₀1, hq₀B, ht₀B, hθ₀, fun h hhP hhQ ↦ ?_⟩
      rw [hθ₀]; exact hXma X (by omega) a₀ q₀ t₀ hq₀1 hq₀B ht₀B h hhP hhQ

/-- **Lemma 7.2** (`majorbracketlemma`, `main.tex:794-851`): full major- and minor-arc dichotomy
for $\mathbb{E}_{n \in [X]} e(\theta(P(n) - Q(n)\lfloor R(n)\rfloor))$ when
$R, R^2 \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$. -/
theorem major_minor_arc_bracket
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ κ₃ : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hPint : IsIntValuedPoly P) (hQint : IsIntValuedPoly Q)
    (hR_not_rat : NotRatPoly R) (hR2_not_rat : NotRatPoly (R ^ 2))
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hμ'R2 : ∀ k : ℕ, TauCeti.irrationalityExponent ((R ^ 2).coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) :
    ∃ C₁ C₂ C_q C_t : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_q ∧ 0 < C_t ∧
      ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
        ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
              (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
          C₁ * Real.sqrt δ₁ ∨
          ∃ (a : ℤ) (q : ℕ) (t : ℝ),
            1 ≤ q ∧ (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
            |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
            θ = (a : ℝ) / (q : ℝ) + t ∧
            ∀ (h : ℕ), HasIntClearingDen h P → HasIntClearingDen h Q →
              ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
                  e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                    (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
                bracketCharAvg P Q a q h * bracketOscInt P Q R t X‖ ≤
                C₂ * δ₂ ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  exact major_minor_arc_bracket_of_g2_loc hU hV hU1 hV1 hPdeg hP0 hQ0 hR0 hPint hQint hR_not_rat
    hμ'1 hμ'R hκ (major_arcs_of_not_totalequidG2_sq_not_rat hU hV hU1 hV1 hPdeg hQ0 hR0 hQint
      hR_not_rat hR2_not_rat hμ'1 hμ'R hμ'R2 hκ (by norm_num : (1 : ℝ) ≤ 2))

/-- **Lemma 7.3** (`majorbracketlemmaii`, `main.tex:855-870`): full major- and minor-arc dichotomy
when $R^2 \in \mathbb{Q}[n]$ and $P, Q, R$ are not all constant multiples of one another. -/
theorem major_minor_arc_bracket_sq_rat_noncollinear
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ κ₃ : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hPint : IsIntValuedPoly P) (hQint : IsIntValuedPoly Q)
    (hR_not_rat : NotRatPoly R) (hR2_rat : IsRatPoly (R ^ 2))
    (hnoncol : ¬ ((∃ β : ℝ, R = Polynomial.C β * Q.map (algebraMap ℚ ℝ)) ∧
      (∃ β' : ℝ, P.map (algebraMap ℚ ℝ) = Polynomial.C β' * R)))
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) :
    ∃ C₁ C₂ C_q C_t : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_q ∧ 0 < C_t ∧
      ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
        ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
              (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
          C₁ * Real.sqrt δ₁ ∨
          ∃ (a : ℤ) (q : ℕ) (t : ℝ),
            1 ≤ q ∧ (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
            |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
            θ = (a : ℝ) / (q : ℝ) + t ∧
            ∀ (h : ℕ), HasIntClearingDen h P → HasIntClearingDen h Q →
              ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
                  e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                    (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
                bracketCharAvg P Q a q h * bracketOscInt P Q R t X‖ ≤
                C₂ * δ₂ ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  exact major_minor_arc_bracket_of_g2_loc hU hV hU1 hV1 hPdeg hP0 hQ0 hR0 hPint hQint hR_not_rat
    hμ'1 hμ'R hκ (major_arcs_of_not_totalequidG2_sq_rat_noncollinear hU hV hU1 hV1 hPdeg hP0 hQ0
      hR0 hQint hR_not_rat hR2_rat hnoncol hμ'1 hμ'R hκ (by norm_num : (1 : ℝ) ≤ 2))

end Papers.arxiv_2608_30078
