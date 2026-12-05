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
public import Papers.arxiv_2608_30078.Defs
public import Papers.arxiv_2608_30078.FresnelPositivity
public import Papers.arxiv_2608_30078.HeisenbergNilmanifolds
public import Papers.arxiv_2608_30078.QuadraticEquid
public import Papers.arxiv_2608_30078.VanDerCorput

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
# Quadratic Major Arcs, Positivity, and Difference-Avoidance: Lemmas 5.2, 5.3, 1.3, and Theorem 1.1

Major- and minor-arc exponential-sum estimates, major-arc Fresnel positivity, and the quantitative
density bound for integer sets avoiding $n \lfloor \beta n \rfloor$ in Sections 1 and 5 of
Khalid Younis, *Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».major_arc_asymp_quad` and
  `Papers.«arxiv-2608.30078».major_minor_arc_quad`: **Lemma 5.2** (`majorarcest`), major-arc
  asymptotic (with explicit exponent $\delta_2^{-(\mathrm{quadExp2}+1)} \delta_3^{1/2}$) and full
  major/minor-arc dichotomy when $\beta, \beta^2$ are irrational and non-Liouville.
* `Papers.«arxiv-2608.30078».major_arc_asymp_quad_sq_rat` and
  `Papers.«arxiv-2608.30078».major_minor_arc_quad_sq_rat`: **Lemma 5.3** (`majorarcrootestimate`),
  major-arc asymptotic and dichotomy when $\beta \notin \mathbb{Q}$ and $\beta^2 = c/d \in
  \mathbb{Q}$, with $X_0$ depending only on $\beta$ via minimal denominator reduction.
* `Papers.«arxiv-2608.30078».re_expSum_quad_ge_neg_pow_precise` and
  `Papers.«arxiv-2608.30078».re_expSum_quad_ge_neg_pow`: **Lemma 1.3** (`nonnegative`), uniform
  lower bound $\Re \sum_{1 \le n \le X} e(-\theta n \lfloor \beta n \rfloor) \ge -X^{1 - c'}$
  (and the $\mu$-explicit $X^{-c'/\mu}$ refinement).
* `Papers.«arxiv-2608.30078».card_avoids_bracket_quad_le`: **Theorem 1.1** (`mainthm1`),
  $|A| \le 2 N^{1 - c}$ for $A \subseteq \{1, \dots, N\}$ avoiding $n \lfloor \beta n \rfloor$.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 5 (`\label{majorarcest}`, lines 519–615): `major_arc_asymp_quad`,
    `major_minor_arc_quad`.
  - Section 5 (`\label{majorarcrootestimate}`, lines 618–658): `major_arc_asymp_quad_sq_rat`,
    `major_minor_arc_quad_sq_rat`.
  - Sections 1 & 5 (`\label{nonnegative}`, lines 111–113, 660–671):
    `re_expSum_quad_ge_neg_pow_precise`, `re_expSum_quad_ge_neg_pow`.
  - Section 1 (`\label{mainthm1}`, lines 70–72): `card_avoids_bracket_quad_le`.

## Formalization notes

* Line 571 of `main.tex` writes `$|\lfloor \beta n \rfloor + \beta n|$` after factoring
  $(n_{j,k} - n)$ from line 570, where the exact algebraic factor is
  $|\lfloor \beta n \rfloor + \beta n_{j,k}|$; both satisfy the same $O((|\beta| + 1) X)$ bound.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Private Power, Phase-Approximation, and AP-Grid Helpers -/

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

private lemma delta2_err_scale {X : ℕ} {μ κ₁ κ₂ κ₃ : ℝ} (hX1 : 1 ≤ X) (hμ1 : 1 ≤ μ)
    (hκ : IsQuadKappa κ₁ κ₂ κ₃) :
    let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
    let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
    let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
    let D : ℝ := δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ))
    1 ≤ D ∧ (3 / δ₁) ^ quadExp1 ≤ (3 : ℝ) ^ quadExp1 * D ∧
    (2 / δ₂) ^ quadExp2 ≤ (2 : ℝ) ^ quadExp2 * D ∧
    (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2 ≤ (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 * D ∧
    δ₃ ≤ Real.sqrt δ₃ ∧ (X : ℝ)⁻¹ ≤ Real.sqrt δ₃ := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, hκ₃4, _, h12, _, _, _⟩
  have hμ0 : 0 < μ := by linarith
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hE1 : (1 : ℝ) ≤ (quadExp1 : ℝ) := by exact_mod_cast one_le_quadExp1
  have hE2 : (1 : ℝ) ≤ (quadExp2 : ℝ) := by exact_mod_cast one_le_quadExp2
  intro δ₁ δ₂ δ₃ D
  have hD_eq : D = (X : ℝ) ^ (((quadExp2 : ℝ) + 1) * (κ₂ / μ)) := by
    dsimp only [D, δ₂]; rw [← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
  have he1_le : (quadExp1 : ℝ) * (κ₁ / μ) ≤ κ₂ / μ := by
    rw [show (quadExp1 : ℝ) * (κ₁ / μ) = ((quadExp1 : ℝ) * κ₁) / μ by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hμ0.le
  have h3δ := div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ
  have h2δ := div_rpow_neg_div 2 hX1 quadExp2 κ₂ μ
  have hX12_le_D : (X : ℝ) ^ ((quadExp1 : ℝ) * (κ₁ / μ)) *
      (X : ℝ) ^ ((quadExp2 : ℝ) * (κ₂ / μ)) ≤ D := by
    rw [← Real.rpow_add hXpos, hD_eq]; exact Real.rpow_le_rpow_of_exponent_le hX1R (by linarith)
  refine ⟨by rw [hD_eq]; exact Real.one_le_rpow hX1R (by positivity),
    by rw [h3δ, hD_eq]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1R (by nlinarith [div_pos hκ₂ hμ0])) (by positivity),
    by rw [h2δ, hD_eq]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1R (by nlinarith [div_pos hκ₂ hμ0])) (by positivity),
    ?_, ?_, ?_⟩
  · rw [h3δ, h2δ, show (3 : ℝ) ^ quadExp1 * (X : ℝ) ^ ((quadExp1 : ℝ) * (κ₁ / μ)) *
        ((2 : ℝ) ^ quadExp2 * (X : ℝ) ^ ((quadExp2 : ℝ) * (κ₂ / μ))) =
        (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 *
          ((X : ℝ) ^ ((quadExp1 : ℝ) * (κ₁ / μ)) * (X : ℝ) ^ ((quadExp2 : ℝ) * (κ₂ / μ))) by ring]
    exact mul_le_mul_of_nonneg_left hX12_le_D (by positivity)
  · have hδ31 : δ₃ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1R
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hs1 : Real.sqrt δ₃ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ31
    simpa [Real.mul_self_sqrt (by positivity : 0 ≤ δ₃)] using
      mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg δ₃)
  · rw [← Real.rpow_neg_one, sqrt_rpow_neg_div hX1 κ₃ μ]
    have : κ₃ / (2 * μ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact Real.rpow_le_rpow_of_exponent_le hX1R
      (by linarith [show -κ₃ / (2 * μ) = -(κ₃ / (2 * μ)) by ring])

private lemma abs_floor_le_add_one (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 :=
  abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor x, neg_abs_le x],
    by linarith [Int.floor_le x, le_abs_self x]⟩

/-- Representative-replacement bound `E'` (`main.tex:565-573`). -/
private lemma norm_F1Heis_eps_sub_le {β t x₁ z₁ : ℝ} {n n_rep : ℤ} {X : ℕ}
    {g : TauCeti.HeisenbergGroup ℝ} (hgy : g.y = β * (n : ℝ))
    (hn0 : (0 : ℝ) ≤ (n : ℝ)) (hnX : (n : ℝ) ≤ (X : ℝ))
    (hr0 : (0 : ℝ) ≤ (n_rep : ℝ)) (hrX : (n_rep : ℝ) ≤ (X : ℝ)) (hX1 : 1 ≤ X) :
    ‖F1Heis (⟨t * (n : ℝ), 0, -β * (n : ℝ) ^ 2 * t⟩ * g * ⟨x₁, 0, z₁⟩) -
      F1Heis (⟨t * (n_rep : ℝ), 0, -β * (n_rep : ℝ) ^ 2 * t⟩ * g * ⟨x₁, 0, z₁⟩)‖ ≤
      2 * Real.pi * |t| * |(n : ℝ) - (n_rep : ℝ)| * ((2 * |β| + 1) * (X : ℝ)) := by
  rw [F1Heis_def, F1Heis_def]
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, mul_zero, add_zero, zero_add, hgy]
  refine (norm_e_sub_e_le _ _).trans ?_
  rw [show (-β * (n : ℝ) ^ 2 * t + g.z + t * (n : ℝ) * (β * (n : ℝ)) + z₁ -
        (t * (n : ℝ) + g.x + x₁) * (⌊β * (n : ℝ)⌋ : ℝ)) -
      (-β * (n_rep : ℝ) ^ 2 * t + g.z + t * (n_rep : ℝ) * (β * (n : ℝ)) + z₁ -
        (t * (n_rep : ℝ) + g.x + x₁) * (⌊β * (n : ℝ)⌋ : ℝ)) =
      -(t * ((n : ℝ) - (n_rep : ℝ)) * ((⌊β * (n : ℝ)⌋ : ℝ) + β * (n_rep : ℝ))) by ring,
    abs_neg, abs_mul, abs_mul]
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hfl : |(⌊β * (n : ℝ)⌋ : ℝ)| ≤ |β| * (X : ℝ) + 1 :=
    (abs_floor_le_add_one _).trans (by rw [abs_mul, abs_of_nonneg hn0]; gcongr)
  have hnr : |β * (n_rep : ℝ)| ≤ |β| * (X : ℝ) := by
    rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hrX (abs_nonneg _)
  have hfac : |(⌊β * (n : ℝ)⌋ : ℝ) + β * (n_rep : ℝ)| ≤ (2 * |β| + 1) * (X : ℝ) :=
    (abs_add_le _ _).trans (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ |t| * |(n : ℝ) - (n_rep : ℝ)|))
    (by positivity : 0 ≤ 2 * Real.pi)]

/-- Dropping a small linear phase `x₀ * x` inside `∫ x in 0..1, e (g x + x₀ * x)`. -/
private lemma norm_integral_e_add_lin_sub_le (g : ℝ → ℝ) (hg : Continuous g) (x₀ : ℝ) :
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

/-- Shared Riemann sum-to-integral step (`main.tex:603-612`). -/
private lemma norm_quad_k_avg_sub_integral_le {X q' L j : ℕ} {β t : ℝ}
    (hq' : 1 ≤ q') (hL : 1 ≤ L) (hq'L : q' * L ≤ X) (hj : j ∈ Finset.Icc 1 q') :
    let K : ℕ := X / (q' * L)
    ‖(K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
        e (-β * ((k * L * q' + j : ℕ) : ℝ) ^ 2 * t) -
      (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t)‖ ≤
      4 * Real.pi * |β| * |t| * (q' : ℝ) * (X : ℝ) +
      2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) +
      4 * Real.pi * |β| * |t| * (X : ℝ) * ((q' * L : ℕ) : ℝ) := by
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
  have hshift := norm_avg_range_sub_le (B := 4 * Real.pi * |β| * |t| * (q' : ℝ) * (X : ℝ)) hK1
    (fun k ↦ e (-β * ((k * L * q' + j : ℕ) : ℝ) ^ 2 * t))
    (fun k ↦ e (-β * ((k : ℝ) * H) ^ 2 * t)) fun k hk ↦ by
      have hgrid := ap_grid_mem_Icc (X := X) (q' := q') (L := L) (m := 1) hj hk
        (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)
      have hn_le : ((k * L * q' + j : ℕ) : ℝ) ≤ (X : ℝ) := by
        have h1 := hgrid.2.1.2; rw [hgrid.1] at h1
        exact_mod_cast (by simpa using h1 : ((k * L * q' + j : ℕ) : ℤ) ≤ (X : ℤ))
      have hkH_le : (k : ℝ) * H ≤ (X : ℝ) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) hHpos.le).trans
          hKX_le
      refine (norm_e_sub_e_le _ _).trans ?_
      rw [show -β * ((k * L * q' + j : ℕ) : ℝ) ^ 2 * t - -β * ((k : ℝ) * H) ^ 2 * t =
          -(β * t * (((k * L * q' + j : ℕ) : ℝ) - (k : ℝ) * H) *
            (((k * L * q' + j : ℕ) : ℝ) + (k : ℝ) * H)) by ring,
        abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k * L * q' + j : ℕ) : ℝ) + (k : ℝ) * H)]
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left hgrid.2.2.2.2 (by positivity : 0 ≤ |β| * |t|))
        (by linarith : ((k * L * q' + j : ℕ) : ℝ) + (k : ℝ) * H ≤ 2 * (X : ℝ))
        (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Real.pi)]
  have hriem := norm_riemann_avg_sub_integral_le (K := K) hK1 (H := H) (X := (X : ℝ))
    (C_lip := 4 * Real.pi * |β| * |t| * (X : ℝ)) hHpos (by positivity) hKX_le hX_le
    (f := fun v ↦ e (-β * v ^ 2 * t)) (fun _ _ ↦ (norm_e _).le) fun u hu v hv ↦ by
      refine (norm_e_sub_e_le _ _).trans ?_
      rw [show -β * u ^ 2 * t - -β * v ^ 2 * t = -(β * t * (u + v) * (u - v)) by ring,
        abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.1, hv.1] : 0 ≤ u + v)]
      have h1 : |β| * |t| * (u + v) ≤ |β| * |t| * (2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hu.2, hv.2]) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg (u - v))) (by positivity : 0 ≤ 2 * Real.pi)]
  simp only [Complex.ofReal_natCast] at hriem
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
    e (-β * ((k : ℝ) * H) ^ 2 * t)) _).trans (by linarith only [hshift, hriem])

private lemma exists_ap_grid_threshold {μ κ₁ κ₂ κ₃ M_q : ℝ} (hμ1 : 1 ≤ μ)
    (hκ : IsQuadKappa κ₁ κ₂ κ₃) (hMq : 1 ≤ M_q) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
      δ₃ < 1 / 10 ∧ 1 ≤ δ₃ * (X : ℝ) ∧
      ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ) ≤ 2 * δ₃ * (X : ℝ) ∧
      M_q * (3 / δ₁) ^ quadExp1 * ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ) := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, hκ₃4, _, _, _, _, h123⟩
  have hμ0 : 0 < μ := by linarith
  obtain ⟨X₁, _, hX₁⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₃ / μ)
  obtain ⟨X₂, _, hX₂⟩ := exists_nat_rpow_gt (C := 1)
    (by linarith [div_le_self hκ₃.le hμ1] : 0 < 1 - κ₃ / μ)
  have hα3 : 0 < (κ₃ - (quadExp1 : ℝ) * κ₁) / μ := div_pos (by
    have hE1 : (1 : ℝ) ≤ (quadExp1 : ℝ) := by exact_mod_cast one_le_quadExp1
    have hE2 : (1 : ℝ) ≤ (quadExp2 : ℝ) := by exact_mod_cast one_le_quadExp2
    nlinarith) hμ0
  obtain ⟨X₃, _, hX₃⟩ := exists_nat_rpow_gt (C := 2 * M_q * (3 : ℝ) ^ quadExp1) hα3
  refine ⟨max X₁ (max X₂ X₃), by omega, fun X hX ↦ ?_⟩
  intro δ₁ δ₃
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ₃X : 1 ≤ δ₃ * (X : ℝ) := by
    have hgt := hX₂ X (by omega)
    have heq : δ₃ * (X : ℝ) = (X : ℝ) ^ (1 - κ₃ / μ) := by
      dsimp only [δ₃]; nth_rw 2 [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    linarith
  have hceil : ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ) ≤ 2 * δ₃ * (X : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ δ₃ * (X : ℝ))]
  refine ⟨rpow_neg_div_lt_one_tenth hX1 (hX₁ X (by omega)), hδ₃X, hceil, ?_⟩
  have hfac : 2 * M_q * (3 / δ₁) ^ quadExp1 * δ₃ ≤ 1 := by
    have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX₃ X (by omega))
    have hcomb : (X : ℝ) ^ ((quadExp1 : ℝ) * (κ₁ / μ)) * (X : ℝ) ^ (-κ₃ / μ) =
        (X : ℝ) ^ (-((κ₃ - (quadExp1 : ℝ) * κ₁) / μ)) := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have heq : 2 * M_q * (3 / δ₁) ^ quadExp1 * δ₃ =
        (2 * M_q * (3 : ℝ) ^ quadExp1) * (X : ℝ) ^ (-((κ₃ - (quadExp1 : ℝ) * κ₁) / μ)) := by
      dsimp only [δ₁, δ₃]; rw [div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ, ← hcomb]; ring
    linarith
  calc M_q * (3 / δ₁) ^ quadExp1 * ((Nat.ceil (δ₃ * (X : ℝ)) : ℕ) : ℝ)
    _ ≤ M_q * (3 / δ₁) ^ quadExp1 * (2 * δ₃ * (X : ℝ)) := by gcongr
    _ = (2 * M_q * (3 / δ₁) ^ quadExp1 * δ₃) * (X : ℝ) := by ring
    _ ≤ 1 * (X : ℝ) := mul_le_mul_of_nonneg_right hfac hXpos.le
    _ = (X : ℝ) := one_mul _

/-- Shared threshold ensuring the `G₂`-equidistributed minor-arc bound is at most `√δ₁`. -/
private lemma exists_g2_minor_arc_le_sqrt_delta1 {μ κ₁ κ₂ κ₃ : ℝ}
    (hμ1 : 1 ≤ μ) (hκ : IsQuadKappa κ₁ κ₂ κ₃) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      800 * ((3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1) ^ 2 * Real.sqrt ((X : ℝ) ^ (-κ₂ / μ)) ≤
        Real.sqrt ((X : ℝ) ^ (-κ₁ / μ)) := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, _, _, _, _, h12, _, _, _⟩
  have hμ0 : 0 < μ := by linarith
  have hα : 0 < (κ₂ / 2 - (2 * (quadExp1 : ℝ) + 1 / 2) * κ₁) / μ := div_pos (by linarith) hμ0
  obtain ⟨X₀, hX₀1, hX₀⟩ := exists_nat_rpow_gt (C := 800 * (3 : ℝ) ^ (2 * quadExp1)) hα
  refine ⟨X₀, hX₀1, fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hsq : ((3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1) ^ 2 =
      (3 : ℝ) ^ (2 * quadExp1) * (X : ℝ) ^ (2 * (quadExp1 : ℝ) * (κ₁ / μ)) := by
    rw [div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ, mul_pow, ← pow_mul, mul_comm quadExp1 2,
      ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hXpos.le]; push_cast; ring_nf
  have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX₀ X hX)
  have hpow : (X : ℝ) ^ (2 * (quadExp1 : ℝ) * (κ₁ / μ)) * (X : ℝ) ^ (-κ₂ / (2 * μ)) =
      (X : ℝ) ^ (-((κ₂ / 2 - (2 * (quadExp1 : ℝ) + 1 / 2) * κ₁) / μ)) *
        (X : ℝ) ^ (-κ₁ / (2 * μ)) := by
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
  rw [show 800 * ((3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1) ^ 2 * Real.sqrt ((X : ℝ) ^ (-κ₂ / μ)) =
      (800 * (3 : ℝ) ^ (2 * quadExp1) *
        (X : ℝ) ^ (-((κ₂ / 2 - (2 * (quadExp1 : ℝ) + 1 / 2) * κ₁) / μ))) *
      Real.sqrt ((X : ℝ) ^ (-κ₁ / μ)) by
    rw [hsq, sqrt_rpow_neg_div hX1 κ₂ μ, sqrt_rpow_neg_div hX1 κ₁ μ, mul_assoc, mul_assoc, hpow]
    ring]
  exact (mul_le_mul_of_nonneg_right hlt.le (Real.sqrt_nonneg _)).trans_eq (one_mul _)

/-- Shared bound `|t| * q_r * X² ≤ M_q * B₁ * B₂ / (2 |β|) * D` on a major arc. -/
private lemma abs_t_mul_q_mul_X_sq_le (M_q q_r : ℝ) {X : ℕ} {β t μ κ₁ κ₂ κ₃ : ℝ}
    (hX1 : 1 ≤ X) (hμ1 : 1 ≤ μ) (hκ : IsQuadKappa κ₁ κ₂ κ₃) (hβ_pos : 0 < |β|)
    (hMq : 0 ≤ M_q) (hq0 : 0 ≤ q_r)
    (hqB : q_r ≤ M_q * (3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1)
    (htB : |t| ≤ (2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2)) :
    |t| * q_r * (X : ℝ) ^ 2 ≤
      M_q * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 / (2 * |β|) *
        ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  obtain ⟨_, _, _, h32D, _, _⟩ := delta2_err_scale hX1 hμ1 hκ
  calc |t| * q_r * (X : ℝ) ^ 2
    _ ≤ ((2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2)) *
          (M_q * (3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1) * (X : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul htB hqB hq0 (by positivity)) (by positivity)
    _ = M_q * ((3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1 *
          (2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2) / (2 * |β|) := by
        field_simp [hβ_pos.ne', hXpos.ne']
    _ ≤ M_q * ((3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 *
          ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ))) / (2 * |β|) := by gcongr
    _ = _ := by ring

/-- Shared bound `2 π |t * n_rep| ≤ π / |β| * B₂ * D * √δ₃` for `0 ≤ n_rep ≤ X`. -/
private lemma two_pi_abs_t_mul_rep_le {X n_rep : ℕ} {β t μ κ₁ κ₂ κ₃ : ℝ}
    (hX1 : 1 ≤ X) (hμ1 : 1 ≤ μ) (hκ : IsQuadKappa κ₁ κ₂ κ₃) (hβ_pos : 0 < |β|)
    (hrep_le : (n_rep : ℝ) ≤ (X : ℝ))
    (htB : |t| ≤ (2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2)) :
    2 * Real.pi * |t * (n_rep : ℝ)| ≤
      Real.pi / |β| * (2 : ℝ) ^ quadExp2 *
        ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ)) *
        Real.sqrt ((X : ℝ) ^ (-κ₃ / μ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  obtain ⟨_, _, h2D, _, _, hXinv_s⟩ := delta2_err_scale hX1 hμ1 hκ
  calc 2 * Real.pi * |t * (n_rep : ℝ)|
    _ = 2 * Real.pi * (|t| * (n_rep : ℝ)) := by rw [abs_mul, Nat.abs_cast]
    _ ≤ 2 * Real.pi * (((2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2 /
          (2 * |β| * (X : ℝ) ^ 2)) * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htB hrep_le (by positivity) (by positivity))
          (by positivity)
    _ = Real.pi / |β| * (2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2 * (X : ℝ)⁻¹ := by
        field_simp [hβ_pos.ne', hXpos.ne']
    _ ≤ Real.pi / |β| * ((2 : ℝ) ^ quadExp2 *
          ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ))) *
          Real.sqrt ((X : ℝ) ^ (-κ₃ / μ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2D (by positivity)) hXinv_s
          (by positivity) (by positivity)
    _ = _ := by ring

/-- Unified major-arc `G₃` equidistribution, AP-grid, and Riemann-sum assembly for
Lemmas 5.2 and 5.3. -/
private lemma norm_major_arc_g3_asymp_le {X q' : ℕ} {B Q : ℤ} {β t μ κ₁ κ₂ κ₃ M_q C_Q C_B : ℝ}
    (hX1 : 1 ≤ X) (hμ1 : 1 ≤ μ) (hκ : IsQuadKappa κ₁ κ₂ κ₃) (hβ_pos : 0 < |β|)
    (hMq : 1 ≤ M_q) (hCQ : 1 ≤ C_Q) (hCB : 0 ≤ C_B) (hq'1 : 1 ≤ q') (hQ1 : (1 : ℤ) ≤ Q)
    (hBQ : Even (B * Q))
    (hq'B : (q' : ℝ) ≤ M_q * (3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1)
    (hQB : (Q : ℝ) ≤ C_Q * (3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1)
    (hBB : |(B : ℝ)| ≤ C_B * (3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1)
    (htB : |t| ≤ (2 / (X : ℝ) ^ (-κ₂ / μ)) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2))
    (hδ₃10 : (X : ℝ) ^ (-κ₃ / μ) < 1 / 10)
    (hδ₃X : 1 ≤ (X : ℝ) ^ (-κ₃ / μ) * (X : ℝ))
    (hceil_le : ((Nat.ceil ((X : ℝ) ^ (-κ₃ / μ) * (X : ℝ)) : ℕ) : ℝ) ≤
      2 * (X : ℝ) ^ (-κ₃ / μ) * (X : ℝ))
    (hq'L_bound : M_q * (3 / (X : ℝ) ^ (-κ₁ / μ)) ^ quadExp1 *
      ((Nat.ceil ((X : ℝ) ^ (-κ₃ / μ) * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ))
    (hEq3 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 1)
      ((X : ℝ) ^ (-κ₃ / μ)) X (g3Seq Q β))
    (f : ℤ → ℂ) (hf : ∀ n : ℤ, ‖f n‖ ≤ 1)
    (charFactor : ℕ → ℂ) (hcf : ∀ j : ℕ, ‖charFactor j‖ ≤ 1)
    (x₁ z₁ : ℕ → ℝ) (hQx1 : ∀ j ∈ Finset.Icc 1 q', ∃ m : ℤ, (Q : ℝ) * x₁ j = (m : ℝ))
    (hf_eq : ∀ j ∈ Finset.Icc 1 q', ∀ r : ℕ,
      f ((r * q' + j : ℕ) : ℤ) =
        F1Heis (⟨t * ((r * q' + j : ℕ) : ℝ), 0, -β * ((r * q' + j : ℕ) : ℝ) ^ 2 * t⟩ *
          g3Map B Q 0 (g3Seq Q β ((r * q' + j : ℕ) : ℤ)) * ⟨x₁ j, 0, z₁ j⟩))
    (hint_diff : ∀ j ∈ Finset.Icc 1 q', ∀ n_rep : ℕ, (n_rep : ℝ) ≤ (X : ℝ) →
      ‖(∫ u in (0 : ℝ)..1, F3Coord B Q 0 (t * (n_rep : ℝ))
          (-β * (n_rep : ℝ) ^ 2 * t) (x₁ j) (z₁ j) (fun _ ↦ u)) -
        e (-β * (n_rep : ℝ) ^ 2 * t) * charFactor j‖ ≤
        Real.pi / |β| * (2 : ℝ) ^ quadExp2 *
          ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ)) *
          Real.sqrt ((X : ℝ) ^ (-κ₃ / μ))) :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, f (n : ℤ) -
      ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charFactor j) *
        ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t))‖ ≤
      (2 * Real.pi * M_q * ((2 * |β| + 1) / |β|) * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 +
        30 * ((C_Q + C_B) * (3 : ℝ) ^ quadExp1 +
          C_Q * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 / (2 * |β|) + 1) +
        Real.pi / |β| * (2 : ℝ) ^ quadExp2 + 8 * M_q * (3 : ℝ) ^ quadExp1 +
        6 * Real.pi * M_q * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2) *
        ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ)) *
        Real.sqrt ((X : ℝ) ^ (-κ₃ / μ)) := by
  set δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
  set B₁ : ℝ := (3 : ℝ) ^ quadExp1
  set B₂ : ℝ := (2 : ℝ) ^ quadExp2
  set D : ℝ := ((X : ℝ) ^ (-κ₂ / μ)) ^ (-((quadExp2 + 1 : ℕ) : ℝ))
  set L : ℕ := Nat.ceil (δ₃ * (X : ℝ))
  set K : ℕ := X / (q' * L)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ₃0 : 0 < δ₃ := Real.rpow_pos_of_pos hXpos _
  have hQne : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.le_ceil (δ₃ * (X : ℝ)); rw [show Nat.ceil (δ₃ * (X : ℝ)) = 0 from h0] at this
    simp at this; linarith
  have hq'L_le : q' * L ≤ X := by
    have h1 : (q' : ℝ) * (L : ℝ) ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_right hq'B (by positivity)).trans hq'L_bound
    exact_mod_cast (by simpa [Nat.cast_mul] using h1 : ((q' * L : ℕ) : ℝ) ≤ (X : ℝ))
  have hK1 : 1 ≤ K :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (by simpa using hq'L_le)
  obtain ⟨h1D, h3D, _, _, hδ₃s, hXinv_s⟩ := delta2_err_scale hX1 hμ1 hκ
  have hq'D : (q' : ℝ) ≤ M_q * B₁ * D :=
    (hq'B.trans (mul_le_mul_of_nonneg_left h3D (by positivity))).trans_eq (by ring)
  have hQD : (Q : ℝ) ≤ C_Q * B₁ * D :=
    (hQB.trans (mul_le_mul_of_nonneg_left h3D (by positivity))).trans_eq (by ring)
  have hBD : |(B : ℝ)| ≤ C_B * B₁ * D :=
    (hBB.trans (mul_le_mul_of_nonneg_left h3D hCB)).trans_eq (by ring)
  have htq'X2 := abs_t_mul_q_mul_X_sq_le M_q (q' : ℝ) hX1 hμ1 hκ hβ_pos (by positivity)
    (by positivity) hq'B htB
  have htQX2 := abs_t_mul_q_mul_X_sq_le C_Q (Q : ℝ) hX1 hμ1 hκ hβ_pos (by positivity)
    (by exact_mod_cast (by omega : (0 : ℤ) ≤ Q)) hQB htB
  have hXsq : (X : ℝ) ≤ (X : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    simpa only [mul_one, sq] using mul_le_mul_of_nonneg_left h1 hXpos.le
  set C_eq : ℝ := (C_Q + C_B) * B₁ + C_Q * B₁ * B₂ / (2 * |β|) + 1
  set E_blk : ℝ := (2 * Real.pi * M_q * ((2 * |β| + 1) / |β|) * B₁ * B₂ +
    30 * C_eq + Real.pi / |β| * B₂) * D * Real.sqrt δ₃
  have hblock (j : ℕ) (hj : j ∈ Finset.Icc 1 q') (k : ℕ) (hk : k ∈ Finset.range K) :
      ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) -
        e (-β * ((k * L * q' + j : ℕ) : ℝ) ^ 2 * t) * charFactor j‖ ≤ E_blk := by
    set n_rep : ℕ := k * L * q' + j
    set x₀ : ℝ := t * (n_rep : ℝ)
    set z₀ : ℝ := -β * (n_rep : ℝ) ^ 2 * t
    let n₀ : ℤ := (n_rep : ℤ) - (q' : ℤ)
    have hrep_le : (n_rep : ℝ) ≤ (X : ℝ) := by
      have hg1 := ap_grid_mem_Icc (X := X) (q' := q') (L := L) (m := 1) hj hk
        (Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩)
      have h1 := hg1.2.1.2; rw [hg1.1] at h1
      exact_mod_cast (by simpa [n_rep] using h1 : (n_rep : ℤ) ≤ (X : ℤ))
    have hE' := norm_avg_Icc_sub_le hL1
      (fun m ↦ f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ))
      (fun m ↦ F3Coord B Q 0 x₀ z₀ (x₁ j) (z₁ j) (g3Seq Q β (n₀ + (m : ℤ) * (q' : ℤ))))
      (B := 2 * Real.pi * M_q * ((2 * |β| + 1) / |β|) * B₁ * B₂ * D * Real.sqrt δ₃) fun m hm ↦ by
        have hg := ap_grid_mem_Icc (X := X) (q' := q') (L := L) (m := m) hj hk hm
        set n : ℕ := (k * L + (m - 1)) * q' + j
        have hn_eq : n₀ + (m : ℤ) * (q' : ℤ) = (n : ℤ) := hg.1
        have hn_le : (n : ℝ) ≤ (X : ℝ) := by
          have h1 := hg.2.1.2; rw [hn_eq] at h1; exact_mod_cast h1
        rw [hn_eq, hf_eq j hj (k * L + (m - 1)), F3Coord_def]
        have hbd := norm_F1Heis_eps_sub_le (β := β) (t := t) (x₁ := x₁ j) (z₁ := z₁ j)
          (n := (n : ℤ)) (n_rep := (n_rep : ℤ)) (X := X) (g := g3Map B Q 0 (g3Seq Q β (n : ℤ)))
          (by simp [g3Seq_def]; field_simp [hQne])
          (by positivity) hn_le (by positivity) hrep_le hX1
        have hd2 : |(n : ℝ) - (n_rep : ℝ)| ≤ 2 * δ₃ * (X : ℝ) * (q' : ℝ) :=
          (by simpa [n, n_rep, Nat.cast_mul] using hg.2.2.2.1 : |(n : ℝ) - (n_rep : ℝ)| ≤
            (L : ℝ) * (q' : ℝ)).trans (mul_le_mul_of_nonneg_right hceil_le (by positivity))
        calc _ ≤ 2 * Real.pi * |t| * |(n : ℝ) - (n_rep : ℝ)| * ((2 * |β| + 1) * (X : ℝ)) := by
              simpa only [x₀, z₀, Int.cast_natCast] using hbd
          _ ≤ 2 * Real.pi * |t| * (2 * δ₃ * (X : ℝ) * (q' : ℝ)) * ((2 * |β| + 1) * (X : ℝ)) := by
              gcongr
          _ = 4 * Real.pi * (2 * |β| + 1) * (|t| * (q' : ℝ) * (X : ℝ) ^ 2) * δ₃ := by ring
          _ ≤ 4 * Real.pi * (2 * |β| + 1) * (M_q * B₁ * B₂ / (2 * |β|) * D) * Real.sqrt δ₃ := by
              gcongr
          _ = 2 * Real.pi * M_q * ((2 * |β| + 1) / |β|) * B₁ * B₂ * D * Real.sqrt δ₃ := by
              field_simp [hβ_pos.ne']; ring
    have hequid := equidG3_prog_approx (B := B) (Q := Q) (F_p := 0) (x₀ := x₀) (z₀ := z₀)
      (x₁ := x₁ j) (z₁ := z₁ j) hQ1 hBQ (hQx1 j hj) hδ₃0 hδ₃10.le
      ((QuotientGroup.isCoordTotallyEquidistributed_iff _ _ _ _).mp hEq3
        n₀ q' L hq'1 hL1 (Nat.le_ceil _) fun m hm ↦ (ap_grid_mem_Icc hj hk hm).2.1)
    have hequid_bd :
        ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
            F3Coord B Q 0 x₀ z₀ (x₁ j) (z₁ j) (g3Seq Q β (n₀ + (m : ℤ) * (q' : ℤ))) -
          ∫ u in (0 : ℝ)..1, F3Coord B Q 0 x₀ z₀ (x₁ j) (z₁ j) (fun _ ↦ u)‖ ≤
        30 * C_eq * D * Real.sqrt δ₃ := by
      simp only [Int.cast_zero, abs_zero, add_zero] at hequid
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ Q)
      have hx₀Q : |x₀| * (Q : ℝ) ≤ C_Q * B₁ * B₂ / (2 * |β|) * D := by
        calc |x₀| * (Q : ℝ) = |t| * (n_rep : ℝ) * (Q : ℝ) := by
              dsimp only [x₀]; rw [abs_mul, Nat.abs_cast]
          _ ≤ |t| * (X : ℝ) * (Q : ℝ) := by gcongr
          _ = |t| * (Q : ℝ) * (X : ℝ) := by ring
          _ ≤ |t| * (Q : ℝ) * (X : ℝ) ^ 2 := by gcongr
          _ ≤ C_Q * B₁ * B₂ / (2 * |β|) * D := htQX2
      have hcoef : (Q : ℝ) + |(B : ℝ)| + |x₀| * (Q : ℝ) + 1 ≤ C_eq * D := by
        rw [show C_eq * D = C_Q * B₁ * D + C_B * B₁ * D + C_Q * B₁ * B₂ / (2 * |β|) * D + D by
          dsimp only [C_eq]; ring]
        linarith only [hQD, hBD, hx₀Q, h1D]
      exact hequid.trans ((by gcongr : 30 * ((Q : ℝ) + |(B : ℝ)| + |x₀| * (Q : ℝ) + 1) *
        Real.sqrt δ₃ ≤ 30 * (C_eq * D) * Real.sqrt δ₃).trans_eq (by ring))
    refine (norm_sub_le_three _ ((L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
      F3Coord B Q 0 x₀ z₀ (x₁ j) (z₁ j) (g3Seq Q β (n₀ + (m : ℤ) * (q' : ℤ))))
      (∫ u in (0 : ℝ)..1, F3Coord B Q 0 x₀ z₀ (x₁ j) (z₁ j) (fun _ ↦ u)) _).trans ?_
    exact (add_le_add (add_le_add hE' hequid_bd) (hint_diff j hj n_rep hrep_le)).trans_eq
      (by dsimp only [E_blk]; ring)
  have hgrid := avg_Icc_eq_ap_grid_add_err hq'1 hL1 hq'L_le f hf
  have hgrid_bd : 2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) ≤ 4 * M_q * B₁ * D * Real.sqrt δ₃ := by
    calc 2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) = 2 * (q' : ℝ) * (L : ℝ) / (X : ℝ) := by push_cast; ring
      _ ≤ 2 * (q' : ℝ) * (2 * δ₃ * (X : ℝ)) / (X : ℝ) := by gcongr
      _ = 4 * (q' : ℝ) * δ₃ := by field_simp [hXpos.ne']; ring
      _ ≤ 4 * (M_q * B₁ * D) * Real.sqrt δ₃ := by gcongr
      _ = _ := by ring
  let I_osc : ℂ := (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t)
  have hriem_j (j : ℕ) (hj : j ∈ Finset.Icc 1 q') :
      ‖((K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
          e (-β * ((k * L * q' + j : ℕ) : ℝ) ^ 2 * t) * charFactor j) -
        I_osc * charFactor j‖ ≤
        (6 * Real.pi * M_q * B₁ * B₂ + 4 * M_q * B₁) * D * Real.sqrt δ₃ := by
    rw [← Finset.sum_mul, ← mul_assoc, ← sub_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hcf j)).trans ?_
    have hr := norm_quad_k_avg_sub_integral_le (β := β) (t := t) hq'1 hL1 hq'L_le hj
    have ht1 : 4 * Real.pi * |β| * |t| * (q' : ℝ) * (X : ℝ) ≤
        2 * Real.pi * M_q * B₁ * B₂ * D * Real.sqrt δ₃ := by
      calc 4 * Real.pi * |β| * |t| * (q' : ℝ) * (X : ℝ)
        _ = 4 * Real.pi * |β| * (|t| * (q' : ℝ) * (X : ℝ) ^ 2) * (X : ℝ)⁻¹ := by
            field_simp [hXpos.ne']
        _ ≤ 4 * Real.pi * |β| * (M_q * B₁ * B₂ / (2 * |β|) * D) * Real.sqrt δ₃ := by gcongr
        _ = _ := by field_simp [hβ_pos.ne']; ring
    have ht3 : 4 * Real.pi * |β| * |t| * (X : ℝ) * ((q' * L : ℕ) : ℝ) ≤
        4 * Real.pi * M_q * B₁ * B₂ * D * Real.sqrt δ₃ := by
      calc 4 * Real.pi * |β| * |t| * (X : ℝ) * ((q' * L : ℕ) : ℝ)
        _ = 4 * Real.pi * |β| * |t| * (X : ℝ) * ((q' : ℝ) * (L : ℝ)) := by push_cast; ring
        _ ≤ 4 * Real.pi * |β| * |t| * (X : ℝ) * ((q' : ℝ) * (2 * δ₃ * (X : ℝ))) := by gcongr
        _ = 8 * Real.pi * |β| * (|t| * (q' : ℝ) * (X : ℝ) ^ 2) * δ₃ := by ring
        _ ≤ 8 * Real.pi * |β| * (M_q * B₁ * B₂ / (2 * |β|) * D) * Real.sqrt δ₃ := by gcongr
        _ = _ := by field_simp [hβ_pos.ne']; ring
    dsimp only [I_osc, K] at hr ⊢; linarith only [hr, ht1, hgrid_bd, ht3]
  have hstep_j :
      ‖(q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q',
          (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
            (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) -
        ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charFactor j) * I_osc‖ ≤
        E_blk + (6 * Real.pi * M_q * B₁ * B₂ + 4 * M_q * B₁) * D * Real.sqrt δ₃ := by
    rw [show ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charFactor j) * I_osc =
        (q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', I_osc * charFactor j by rw [← Finset.mul_sum]; ring]
    refine norm_avg_Icc_sub_le hq'1 _ _ fun j hj ↦ ?_
    have hk_avg := norm_avg_range_sub_le hK1 _ _ (hblock j hj)
    exact (norm_sub_le_norm_sub_add_norm_sub _
      ((K : ℂ)⁻¹ * ∑ k ∈ Finset.range K, e (-β * ((k * L * q' + j : ℕ) : ℝ) ^ 2 * t) *
        charFactor j) _).trans (by linarith only [hk_avg, hriem_j j hj])
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q',
    (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
      (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ)) _).trans ?_
  have htri_sum := add_le_add (hgrid.trans hgrid_bd) hstep_j
  exact htri_sum.trans_eq (by dsimp only [E_blk]; ring)

/-! ### Section 2: Lemma 5.2 (`majorarcest`) — Major and Minor Arc Estimates -/

/-- Exact evaluation of the coprime double character average modulo `q`:
`q⁻¹ ∑_{j=1}^q q⁻¹ ∑_{m=0}^{q-1} e(-(a j m)/q) = q⁻¹` whenever `(a, q) = 1`. -/
private lemma avg_double_char_coprime {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) :
    (q : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q,
        (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ)) =
      (q : ℂ)⁻¹ := by
  have hinner (j : ℕ) :
      (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ)) =
        if (q : ℤ) ∣ -(a * (j : ℤ)) then 1 else 0 := by
    simp_rw [show ∀ m : ℕ, -((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) =
        (((-(a * (j : ℤ)) : ℤ) : ℝ) * (m : ℝ)) / (q : ℝ) from fun m ↦ by push_cast; ring]
    exact avg_e_mul_div_eq_ite hq (-(a * (j : ℤ)))
  have hdvd_iff (j : ℕ) : (q : ℤ) ∣ -(a * (j : ℤ)) ↔ q ∣ j := by
    rw [dvd_neg, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]; exact hcop.symm.dvd_mul_left
  simp_rw [hinner]
  rw [Finset.sum_eq_single q (fun j hj hne ↦ by
    have hjI := Finset.mem_Icc.mp hj
    have hndvd : ¬ q ∣ j := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
    simp [hdvd_iff, hndvd]) (fun hqmem ↦ absurd (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩) hqmem)]
  simp [hdvd_iff]

/-- **Lemma 5.2 (Major-arc asymptotic)** (`majorarcest`, `main.tex:520-615`): for any coprime
major-arc approximation $\theta = a/q + t$ with $1 \le q \le (3/\delta_1)^{\mathrm{quadExp1}}$
and $|t| \le (2/\delta_2)^{\mathrm{quadExp2}} / (2 |\beta| X^2)$, the bracket quadratic average
equals $q^{-1} X^{-1} \int_0^X e(-\beta v^2 t)\,dv$ up to
$O_\beta(\delta_2^{-(\mathrm{quadExp2}+1)} \delta_3^{1/2})$. -/
theorem major_arc_asymp_quad {β μ κ₁ κ₂ κ₃ : ℝ}
    (hβ : Irrational β) (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ : IsQuadKappa κ₁ κ₂ κ₃) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (a : ℤ) (q : ℕ) (t : ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
        let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
        1 ≤ q → Nat.Coprime a.natAbs q →
        (q : ℝ) ≤ (3 / δ₁) ^ quadExp1 →
        |t| ≤ (2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2) →
        ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (-((a : ℝ) / (q : ℝ) + t) * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) -
          (q : ℂ)⁻¹ * ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t))‖ ≤
          C * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, _, hκ₃, _, _, _, _, h13, _⟩
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ.ne_zero
  obtain ⟨X_g3, _, hXg3⟩ := totalequidG3_of_small_q hβ hμ1 hμ hκ₁ hκ₃ h13 le_rfl
  obtain ⟨X_ap, _, hXap⟩ := exists_ap_grid_threshold hμ1 hκ le_rfl
  set B₁ : ℝ := (3 : ℝ) ^ quadExp1
  set B₂ : ℝ := (2 : ℝ) ^ quadExp2
  set C : ℝ := 2 * Real.pi * 1 * ((2 * |β| + 1) / |β|) * B₁ * B₂ +
    30 * ((1 + 0) * B₁ + 1 * B₁ * B₂ / (2 * |β|) + 1) + Real.pi / |β| * B₂ +
    8 * 1 * B₁ + 6 * Real.pi * 1 * B₁ * B₂
  refine ⟨C, by positivity, max X_g3 X_ap, by omega, fun X hX a q t ↦ ?_⟩
  intro δ₁ δ₂ δ₃ hq hcop hqB htB
  have hX1 : 1 ≤ X := by omega
  have hqRpos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨hδ₃10, hδ₃X, hceil_le, hqL_bound⟩ := hXap X (by omega)
  let f : ℤ → ℂ := fun n ↦ e (-((a : ℝ) / (q : ℝ) + t) * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))
  let charAvg (j : ℕ) : ℂ :=
    (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ))
  have hasm := norm_major_arc_g3_asymp_le (B := 0) (Q := (q : ℤ)) (M_q := 1) (C_Q := 1) (C_B := 0)
    hX1 hμ1 hκ hβ_pos le_rfl le_rfl le_rfl hq (by omega) ⟨0, by ring⟩
    (by simpa using hqB) (by simpa using hqB) (by simp) htB hδ₃10 hδ₃X hceil_le hqL_bound
    (hXg3 X (by omega) q hq (by simpa using hqB)) f (fun _ ↦ (norm_e _).le) charAvg
    (fun j ↦ by
      dsimp only [charAvg]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp))
        (by positivity)).trans_eq (inv_mul_cancel₀ hqRpos.ne'))
    (fun j ↦ (a : ℝ) * (j : ℝ) / (q : ℝ)) (fun _ ↦ 0)
    (fun j _ ↦ ⟨a * (j : ℤ), by push_cast; field_simp [hqRpos.ne']⟩)
    (fun j _ r ↦ by
      set n : ℕ := r * q + j
      have hfac : (⟨((a : ℝ) / (q : ℝ) + t) * (n : ℝ), β * (n : ℝ), 0⟩ :
          TauCeti.HeisenbergGroup ℝ) =
          (⟨t * (n : ℝ), 0, -β * (n : ℝ) ^ 2 * t⟩ *
            g3Map 0 (q : ℤ) 0 (g3Seq (q : ℤ) β (n : ℤ)) *
            ⟨(a : ℝ) * (j : ℝ) / (q : ℝ), 0, 0⟩) * ⟨((a * (r : ℤ) : ℤ) : ℝ), 0, 0⟩ := by
        ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.mul_z, g3Map_x, g3Map_y, g3Map_z, g3Seq_def,
          Matrix.cons_val_zero, Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
        · dsimp only [n]; push_cast; field_simp [hqRpos.ne']; ring
        · push_cast; field_simp [hqRpos.ne']
        · push_cast; field_simp [hqRpos.ne']; ring
      have h1 : f (n : ℤ) = F1Heis ⟨((a : ℝ) / (q : ℝ) + t) * (n : ℝ), β * (n : ℝ), 0⟩ := by
        dsimp only [f]; rw [F1Heis_def]; congr 1; push_cast; ring
      rw [h1, hfac]
      exact F1Heis_mul_int _ (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr
        ⟨a * (r : ℤ), 0, 0, by ext <;> simp⟩))
    (fun j _ n_rep hrep_le ↦ by
      set x₀ : ℝ := t * (n_rep : ℝ)
      set z₀ : ℝ := -β * (n_rep : ℝ) ^ 2 * t
      set x₁ : ℝ := (a : ℝ) * (j : ℝ) / (q : ℝ)
      have hsplit : ∫ u in (0 : ℝ)..1, F3Coord 0 (q : ℤ) 0 x₀ z₀ x₁ 0 (fun _ ↦ u) =
          (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, ∫ x in (0 : ℝ)..1, e (z₀ - x₁ * (m : ℝ) + x₀ * x) := by
        rw [show (fun u : ℝ ↦ F3Coord 0 (q : ℤ) 0 x₀ z₀ x₁ 0 (fun _ ↦ u)) =
            fun u ↦ (fun (m : ℤ) (x : ℝ) ↦ e (z₀ - x₁ * (m : ℝ) + x₀ * x))
              ⌊(q : ℝ) * u⌋ (Int.fract ((q : ℝ) * u)) by
          funext u; rw [F3Coord_eq]
          simp only [Int.cast_zero, zero_mul, zero_div, zero_add, add_zero, Int.cast_natCast,
            Int.fract]; congr 1; ring]
        exact integral_piecewise_floor_eq_avg hq (fun m x ↦ e (z₀ - x₁ * (m : ℝ) + x₀ * x))
          fun m _ ↦ (continuous_e.comp (continuous_const.add
            (continuous_const.mul continuous_id))).continuousOn
      have hchar_eq : e z₀ * charAvg j =
          (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q, ∫ _x in (0 : ℝ)..1, e (z₀ - x₁ * (m : ℝ)) := by
        dsimp only [charAvg, x₁]; rw [mul_left_comm, Finset.mul_sum]
        refine congr_arg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
        simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        rw [← e_add]; congr 1; ring
      rw [hsplit, hchar_eq]
      exact (norm_avg_range_sub_le (B := 2 * Real.pi * |x₀|) hq _ _ fun m _ ↦
        norm_integral_e_add_lin_sub_le (fun _ ↦ z₀ - x₁ * (m : ℝ)) continuous_const x₀).trans
        (two_pi_abs_t_mul_rep_le hX1 hμ1 hκ hβ_pos hrep_le htB))
  rw [avg_double_char_coprime hq hcop] at hasm; simpa only [f, Int.cast_natCast] using hasm

/-- **Lemma 5.2** (`majorarcest`, `main.tex:519-524`): full major- and minor-arc dichotomy for
$\mathbb{E}_{n \in [X]} e(-\theta n \lfloor \beta n \rfloor)$ when $\beta$ and $\beta^2$ are
irrational and non-Liouville. -/
theorem major_minor_arc_quad {β μ κ₁ κ₂ κ₃ : ℝ}
    (hβ : Irrational β) (_ : IsNonLiouville β)
    (hβ2 : Irrational (β ^ 2)) (_ : IsNonLiouville (β ^ 2))
    (hμ1 : 1 ≤ μ)
    (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hμ2 : TauCeti.irrationalityExponent (β ^ 2) ≤ ENNReal.ofReal μ)
    (hκ : IsQuadKappa κ₁ κ₂ κ₃) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
      ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤ C₁ * Real.sqrt δ₁ ∨
        ∃ (a : ℤ) (q : ℕ) (t : ℝ),
          1 ≤ q ∧ Nat.Coprime a.natAbs q ∧
          (q : ℝ) ≤ (3 / δ₁) ^ quadExp1 ∧
          |t| ≤ (2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2) ∧
          θ = (a : ℝ) / (q : ℝ) + t ∧
          ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) -
            (q : ℂ)⁻¹ * ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t))‖ ≤
            C₂ * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, hκ₂, _, _, h1, h12, h2, _, _⟩
  have hμ0 : 0 < μ := by linarith
  obtain ⟨X_d1, _, hXd1⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₁ / μ)
  obtain ⟨X_g1, _, hXg1⟩ := exists_approx_of_not_equidG1 hβ hμ1 hμ hκ₁ h1
  obtain ⟨X_g2a, _, hXg2a⟩ := expSum_quad_le_of_totalequidG2 hβ hβ2 hμ1 hμ hμ2 hκ₁ hκ₂ h12 h2
  obtain ⟨X_g2b, _, hXg2b⟩ :=
    eq_zero_and_small_t_of_not_totalequidG2 hβ hβ2 hμ1 hμ hμ2 hκ₁ hκ₂ h2 le_rfl
  obtain ⟨C₂, hC₂, X_ma, _, hXma⟩ := major_arc_asymp_quad hβ hμ1 hμ hκ
  obtain ⟨X_m, _, hXm⟩ := exists_g2_minor_arc_le_sqrt_delta1 hμ1 hκ
  refine ⟨25, C₂, by norm_num, hC₂,
    max (max X_d1 X_g1) (max (max X_g2a X_g2b) (max X_ma X_m)), by omega, fun X hX θ ↦ ?_⟩
  intro δ₁ δ₂ δ₃
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  by_cases hEq1 : QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1Seq θ β)
  · exact Or.inl (expSum_quad_le_of_equidG1 (Real.rpow_pos_of_pos hXpos _)
      (rpow_neg_div_lt_one_tenth hX1 (hXd1 X (by omega))) hX1 hEq1)
  · obtain ⟨a, b, q, t, hq1, hqB, hbB, htB, hθ⟩ := hXg1 X (by omega) θ hEq1
    by_cases hEq2 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq b (q : ℤ) β t)
    · exact Or.inl (by
        have hbd := hXg2a X (by omega) θ t a b q hq1 hqB hbB htB hθ hEq2
        have hcomp := hXm X (by omega)
        linarith [Real.sqrt_nonneg δ₁])
    · right
      obtain ⟨hb0, ht_sm⟩ := hXg2b X (by omega) θ t a b q hq1 (by simpa using hqB)
        (by simpa using hbB) (by simpa using htB) hθ hEq2
      have hθ0 : θ = (a : ℝ) / (q : ℝ) + t := by simpa [hb0] using hθ
      set g : ℕ := Nat.gcd a.natAbs q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (by omega)
      set a' : ℤ := a / (g : ℤ)
      set q' : ℕ := q / g
      have hq'1 : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
      have hq'B : (q' : ℝ) ≤ (3 / δ₁) ^ quadExp1 :=
        (Nat.cast_le.mpr (Nat.div_le_self q g)).trans hqB
      have hcop : Nat.Coprime a'.natAbs q' := by
        rw [show a'.natAbs = a.natAbs / g from
          Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))]
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      have hrat_eq : (a' : ℝ) / (q' : ℝ) = (a : ℝ) / (q : ℝ) := by
        have haR : (a : ℝ) = (a' : ℝ) * (g : ℝ) := by
          exact_mod_cast (Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))).symm
        have hqR : (q : ℝ) = (q' : ℝ) * (g : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        rw [haR, hqR]
        field_simp [Nat.cast_ne_zero.mpr hg_pos.ne', Nat.cast_ne_zero.mpr (by omega : q' ≠ 0)]
      have hθ' : θ = (a' : ℝ) / (q' : ℝ) + t := by rw [hrat_eq]; exact hθ0
      refine ⟨a', q', t, hq'1, hcop, hq'B, ht_sm, hθ', ?_⟩
      rw [hθ']; exact hXma X (by omega) a' q' t hq'1 hcop hq'B ht_sm

/-! ### Section 3: Lemma 5.3 (`majorarcrootestimate`) — Estimates When $\beta^2 \in \mathbb{Q}$ -/

/-- Periodicity of the `j`-summand in Lemma 5.3 modulo `2 * d₀ * q` when `β ^ 2 = c₀ / d₀`. -/
private lemma sq_rat_charAvg_periodic {β : ℝ} {c₀ d₀ q : ℕ} {a b : ℤ}
    (hd₀ : 1 ≤ d₀) (hq : 1 ≤ q) (hβ2 : β ^ 2 = (c₀ : ℝ) / (d₀ : ℝ)) (j : ℕ) :
    (((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q),
        e (-((a : ℝ) * ((j + 2 * d₀ * q : ℕ) : ℝ) * (m : ℝ)) / (q : ℝ) -
          (b : ℝ) / (2 * (q : ℝ)) *
            (β ^ 2 * ((j + 2 * d₀ * q : ℕ) : ℝ) ^ 2 + (m : ℝ) ^ 2))) =
      (((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q),
        e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) -
          (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * (j : ℝ) ^ 2 + (m : ℝ) ^ 2))) := by
  have hd₀0 : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hshift :
      -((a : ℝ) * ((j + 2 * d₀ * q : ℕ) : ℝ) * (m : ℝ)) / (q : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * ((j + 2 * d₀ * q : ℕ) : ℝ) ^ 2 + (m : ℝ) ^ 2) =
      (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * (j : ℝ) ^ 2 + (m : ℝ) ^ 2)) +
      ((-(2 * a * (d₀ : ℤ) * (m : ℤ) +
          2 * b * (c₀ : ℤ) * ((j : ℤ) + (d₀ : ℤ) * (q : ℤ))) : ℤ) : ℝ) := by
    rw [hβ2]; push_cast; field_simp [hd₀0, hq0]; ring
  rw [hshift, e_add_int]

/-- **Lemma 5.3 (Major-arc asymptotic for $\beta^2 \in \mathbb{Q}$)**
(`majorarcrootestimate`, `main.tex:620-658`): when $\beta \notin \mathbb{Q}$ and $\beta^2 = c/d$,
the threshold $X_0$ and error constant $C$ depend only on $\beta$ (via the minimal denominator
$d_0 \mid d$), while the average over $j \pmod{2 d q}$ agrees with $j \pmod{2 d_0 q}$. -/
theorem major_arc_asymp_quad_sq_rat {β μ κ₁ κ₂ κ₃ : ℝ}
    (hβ : Irrational β) (hβ_sq : ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ β ^ 2 = (c : ℝ) / (d : ℝ))
    (hμ1 : 1 ≤ μ) (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ : IsQuadKappa κ₁ κ₂ κ₃) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (c d : ℕ), 1 ≤ c → 1 ≤ d → β ^ 2 = (c : ℝ) / (d : ℝ) →
      ∀ (a b : ℤ) (q : ℕ) (t : ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
        let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
        1 ≤ q → (q : ℝ) ≤ (3 / δ₁) ^ quadExp1 → |(b : ℝ)| ≤ (3 / δ₁) ^ quadExp1 →
        |t| ≤ (2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2) →
        ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (-(((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) -
          ((((2 * d * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * d * q),
              ((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q),
                e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) -
                  (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * (j : ℝ) ^ 2 + (m : ℝ) ^ 2))) *
            (∫ x in (0 : ℝ)..1, e ((b : ℝ) / (2 * (q : ℝ)) * x ^ 2)) *
            ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t)))‖ ≤
          C * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, _, hκ₃, _, _, _, _, h13, _⟩
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ.ne_zero
  obtain ⟨c_w, d_w, _, _, hβ_w⟩ := hβ_sq
  let r : ℚ := (c_w : ℚ) / (d_w : ℚ)
  have hr_eq : (r : ℝ) = β ^ 2 := by dsimp only [r]; rw [hβ_w]; push_cast; rfl
  have hr_pos : 0 < r :=
    Rat.cast_pos (K := ℝ).mp (by rw [hr_eq]; exact sq_pos_of_ne_zero hβ.ne_zero)
  set d₀ : ℕ := r.den
  set c₀ : ℕ := r.num.natAbs
  have hd₀1 : 1 ≤ d₀ := r.pos
  have hc₀_cast : (c₀ : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le
  have hβ2_min : β ^ 2 = (c₀ : ℝ) / (d₀ : ℝ) := by
    rw [← hr_eq, Rat.cast_def, ← hc₀_cast]; push_cast; rfl
  have hd₀Rpos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  obtain ⟨X_g3, _, hXg3⟩ :=
    totalequidG3_of_small_q hβ hμ1 hμ hκ₁ hκ₃ h13 (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨X_ap, _, hXap⟩ :=
    exists_ap_grid_threshold hμ1 hκ (by exact_mod_cast (by omega : 1 ≤ 2 * d₀) : (1 : ℝ) ≤ 2 * d₀)
  set B₁ : ℝ := (3 : ℝ) ^ quadExp1
  set B₂ : ℝ := (2 : ℝ) ^ quadExp2
  set C : ℝ := 2 * Real.pi * (2 * (d₀ : ℝ)) * ((2 * |β| + 1) / |β|) * B₁ * B₂ +
    30 * ((2 + 2) * B₁ + 2 * B₁ * B₂ / (2 * |β|) + 1) + Real.pi / |β| * B₂ +
    8 * (2 * (d₀ : ℝ)) * B₁ + 6 * Real.pi * (2 * (d₀ : ℝ)) * B₁ * B₂
  refine ⟨C, by positivity, max X_g3 X_ap, by omega, fun X hX c d hc hd hβ2 a b q t ↦ ?_⟩
  intro δ₁ δ₂ δ₃ hq hqB hbB htB
  have hX1 : 1 ≤ X := by omega
  have hqRpos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨hδ₃10, hδ₃X, hceil_le, hq'L_bound⟩ := hXap X (by omega)
  set q' : ℕ := 2 * d₀ * q
  have hq'1 : 1 ≤ q' := Nat.mul_pos (Nat.mul_pos (by omega) hd₀1) hq
  have hq'B : (q' : ℝ) ≤ (2 * (d₀ : ℝ)) * (3 / δ₁) ^ quadExp1 := by
    dsimp only [q']; push_cast; linarith [mul_le_mul_of_nonneg_left hqB (by positivity :
      (0 : ℝ) ≤ 2 * (d₀ : ℝ))]
  let f : ℤ → ℂ := fun n ↦
    e (-(((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))
  let I_fr : ℂ := ∫ x in (0 : ℝ)..1, e ((b : ℝ) / (2 * (q : ℝ)) * x ^ 2)
  let charAvg (j : ℕ) : ℂ :=
    ((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q),
      e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * (j : ℝ) ^ 2 + (m : ℝ) ^ 2))
  have hasm := norm_major_arc_g3_asymp_le (B := 2 * b) (Q := ((2 * q : ℕ) : ℤ))
    (M_q := 2 * (d₀ : ℝ)) (C_Q := 2) (C_B := 2) hX1 hμ1 hκ hβ_pos
    (by exact_mod_cast (by omega : 1 ≤ 2 * d₀)) (by norm_num) (by norm_num) hq'1 (by omega)
    ⟨b * ((2 * q : ℕ) : ℤ), by ring⟩ hq'B (by push_cast; linarith)
    (by push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith) htB hδ₃10 hδ₃X hceil_le hq'L_bound
    (hXg3 X (by omega) (2 * q) (by omega) (by push_cast; linarith)) f (fun _ ↦ (norm_e _).le)
    (fun j ↦ charAvg j * I_fr)
    (fun j ↦ by
      have hIfr : ‖I_fr‖ ≤ 1 := by
        simpa [I_fr] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := 1) (C := 1) (f := fun x ↦ e ((b : ℝ) / (2 * (q : ℝ)) * x ^ 2))
          (fun _ _ ↦ (norm_e _).le)
      have hch : ‖charAvg j‖ ≤ 1 := by
        dsimp only [charAvg]; rw [norm_mul, norm_inv, Complex.norm_natCast]
        have h2qpos : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by positivity
        exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp))
          (by positivity)).trans_eq (inv_mul_cancel₀ h2qpos.ne')
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hIfr).trans hch)
    (fun j ↦ (a : ℝ) * (j : ℝ) / (q : ℝ)) (fun j ↦ -(b : ℝ) * β ^ 2 * (j : ℝ) ^ 2 / (2 * (q : ℝ)))
    (fun j _ ↦ ⟨2 * a * (j : ℤ), by push_cast; field_simp [hqRpos.ne']⟩)
    (fun j _ r_step ↦ by
      set n : ℕ := r_step * q' + j
      let gx : ℤ := 2 * a * (d₀ : ℤ) * (r_step : ℤ)
      let gz : ℤ := -(b * (c₀ : ℤ) * (r_step : ℤ) *
        (2 * (j : ℤ) + 2 * (d₀ : ℤ) * (q : ℤ) * (r_step : ℤ)))
      have hfac : (⟨(((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * (n : ℝ), β * (n : ℝ), 0⟩ :
          TauCeti.HeisenbergGroup ℝ) =
          (⟨t * (n : ℝ), 0, -β * (n : ℝ) ^ 2 * t⟩ *
            g3Map (2 * b) ((2 * q : ℕ) : ℤ) 0 (g3Seq ((2 * q : ℕ) : ℤ) β (n : ℤ)) *
            ⟨(a : ℝ) * (j : ℝ) / (q : ℝ), 0, -(b : ℝ) * β ^ 2 * (j : ℝ) ^ 2 / (2 * (q : ℝ))⟩) *
            ⟨(gx : ℝ), 0, (gz : ℝ)⟩ := by
        ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.mul_z, g3Map_x, g3Map_y, g3Map_z, g3Seq_def,
          Matrix.cons_val_zero, Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
        · dsimp only [gx, n, q']; push_cast; field_simp [hqRpos.ne']; ring
        · push_cast; field_simp [hqRpos.ne']
        · dsimp only [gz, n, q']; push_cast
          simp only [div_pow, mul_pow, hβ2_min]; field_simp [hd₀Rpos.ne', hqRpos.ne']; ring
      have h1 : f (n : ℤ) =
          F1Heis ⟨(((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t) * (n : ℝ), β * (n : ℝ), 0⟩ := by
        dsimp only [f]; rw [F1Heis_def]; congr 1; push_cast; ring
      rw [h1, hfac]
      exact F1Heis_mul_int _ (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr
        ⟨gx, 0, gz, by ext <;> simp⟩))
    (fun j _ n_rep hrep_le ↦ by
      set x₀ : ℝ := t * (n_rep : ℝ)
      set z₀ : ℝ := -β * (n_rep : ℝ) ^ 2 * t
      set x₁ : ℝ := (a : ℝ) * (j : ℝ) / (q : ℝ)
      set z₁ : ℝ := -(b : ℝ) * β ^ 2 * (j : ℝ) ^ 2 / (2 * (q : ℝ))
      let phase_jm (m : ℤ) : ℝ := -((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) -
        (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * (j : ℝ) ^ 2 + (m : ℝ) ^ 2)
      have hsplit :
          ∫ u in (0 : ℝ)..1, F3Coord (2 * b) ((2 * q : ℕ) : ℤ) 0 x₀ z₀ x₁ z₁ (fun _ ↦ u) =
            ((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q), ∫ x in (0 : ℝ)..1,
              e (z₀ + phase_jm (m : ℤ) + (b : ℝ) / (2 * (q : ℝ)) * x ^ 2 + x₀ * x) := by
        rw [show (fun u : ℝ ↦ F3Coord (2 * b) ((2 * q : ℕ) : ℤ) 0 x₀ z₀ x₁ z₁ (fun _ ↦ u)) =
            fun u ↦ (fun (m : ℤ) (x : ℝ) ↦
              e (z₀ + phase_jm m + (b : ℝ) / (2 * (q : ℝ)) * x ^ 2 + x₀ * x))
                ⌊((2 * q : ℕ) : ℝ) * u⌋ (Int.fract (((2 * q : ℕ) : ℝ) * u)) by
          funext u; rw [F3Coord_eq]; congr 1
          dsimp only [phase_jm, x₁, z₁]; rw [Int.fract]; push_cast; field_simp [hqRpos.ne']; ring]
        exact integral_piecewise_floor_eq_avg (by omega : 1 ≤ 2 * q)
          (fun m x ↦ e (z₀ + phase_jm m + (b : ℝ) / (2 * (q : ℝ)) * x ^ 2 + x₀ * x))
          fun m _ ↦ (continuous_e.comp (((continuous_const.add
            (continuous_const.mul (continuous_pow 2))).add
              (continuous_const.mul continuous_id)))).continuousOn
      have hchar_eq : e z₀ * (charAvg j * I_fr) =
          ((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q),
            ∫ x in (0 : ℝ)..1, e (z₀ + phase_jm (m : ℤ) + (b : ℝ) / (2 * (q : ℝ)) * x ^ 2) := by
        dsimp only [charAvg, I_fr]
        rw [← mul_assoc, mul_left_comm (e z₀), mul_assoc (((2 * q : ℕ) : ℂ)⁻¹),
          Finset.mul_sum, Finset.sum_mul]
        refine congr_arg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by rw [← e_add, ← e_add]; congr 1
      rw [hsplit, hchar_eq]
      exact (norm_avg_range_sub_le (B := 2 * Real.pi * |x₀|) (by omega : 1 ≤ 2 * q) _ _
        fun m _ ↦ norm_integral_e_add_lin_sub_le
          (fun x ↦ z₀ + phase_jm (m : ℤ) + (b : ℝ) / (2 * (q : ℝ)) * x ^ 2)
          (continuous_const.add (continuous_const.mul (continuous_pow 2))) x₀).trans
        (two_pi_abs_t_mul_rep_le hX1 hμ1 hκ hβ_pos hrep_le htB))
  have hd₀_dvd_d : d₀ ∣ d := by
    have hrat : (c : ℚ) / (d : ℚ) = r :=
      Rat.cast_injective (α := ℝ) (by rw [hr_eq, hβ2]; push_cast; rfl)
    have hmulQ : (c : ℚ) * (d₀ : ℚ) = (c₀ : ℚ) * (d : ℚ) := by
      have h1 : (c : ℚ) = r * (d : ℚ) := (div_eq_iff (Nat.cast_ne_zero.mpr (by omega))).mp hrat
      have h2 : r * (d₀ : ℚ) = (c₀ : ℚ) := by
        dsimp only [d₀]; rw [Rat.mul_den_eq_num, ← hc₀_cast]; simp
      rw [h1, mul_right_comm, h2]
    have hmulN : c * d₀ = c₀ * d := by exact_mod_cast hmulQ
    exact r.reduced.symm.dvd_of_dvd_mul_left ⟨c, by dsimp only [c₀, d₀] at hmulN; linarith⟩
  have hchar_lift :
      (q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q', charAvg j * I_fr =
        (((2 * d * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * d * q), charAvg j) * I_fr := by
    obtain ⟨m_d, hm_d⟩ := hd₀_dvd_d
    have hm_d1 : 1 ≤ m_d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_d; omega
    have hper : ∀ j : ℕ, charAvg (j + q') = charAvg j := sq_rat_charAvg_periodic hd₀1 hq hβ2_min
    have hlift : ((2 * d * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * d * q), charAvg j =
        (q' : ℂ)⁻¹ * ∑ j ∈ Finset.range q', charAvg j := by
      rw [show 2 * d * q = m_d * q' by rw [hm_d]; dsimp only [q']; ring]
      exact avg_range_mul_eq_of_periodic hq'1 hm_d1 hper
    rw [hlift, ← sum_Icc_eq_sum_range_of_periodic hq'1 hper, ← Finset.sum_mul, mul_assoc]
  rw [hchar_lift] at hasm
  simpa only [f, charAvg, I_fr, Int.cast_natCast] using hasm

/-- **Lemma 5.3** (`majorarcrootestimate`, `main.tex:618-658`): full major- and minor-arc
dichotomy for $\mathbb{E}_{n \in [X]} e(-\theta n \lfloor \beta n \rfloor)$ when
$\beta \notin \mathbb{Q}$ and $\beta^2 \in \mathbb{Q}$, with $X_0, C_1, C_2$ depending only on
$\beta$ (independent of the representation $\beta^2 = c / d$). -/
theorem major_minor_arc_quad_sq_rat {β μ κ₁ κ₂ κ₃ : ℝ}
    (hβ : Irrational β) (hβ_sq : ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ β ^ 2 = (c : ℝ) / (d : ℝ))
    (hμ1 : 1 ≤ μ) (hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ)
    (hκ : IsQuadKappa κ₁ κ₂ κ₃) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
      ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤ C₁ * Real.sqrt δ₁ ∨
        ∃ (a b : ℤ) (q : ℕ) (t : ℝ),
          1 ≤ q ∧ (q : ℝ) ≤ (3 / δ₁) ^ quadExp1 ∧ |(b : ℝ)| ≤ (3 / δ₁) ^ quadExp1 ∧
          |t| ≤ (2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2) ∧
          θ = ((a : ℝ) + (b : ℝ) * β) / (q : ℝ) + t ∧
          ∀ (c d : ℕ), 1 ≤ c → 1 ≤ d → β ^ 2 = (c : ℝ) / (d : ℝ) →
            ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
                e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) -
              ((((2 * d * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * d * q),
                  ((2 * q : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 * q),
                    e (-((a : ℝ) * (j : ℝ) * (m : ℝ)) / (q : ℝ) -
                      (b : ℝ) / (2 * (q : ℝ)) * (β ^ 2 * (j : ℝ) ^ 2 + (m : ℝ) ^ 2))) *
                (∫ x in (0 : ℝ)..1, e ((b : ℝ) / (2 * (q : ℝ)) * x ^ 2)) *
                ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t)))‖ ≤
              C₂ * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ := by
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, hκ₂, _, _, h1, h12, h2, _, _⟩
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c_w, d_w, hc_w, hd_w, hβ_w⟩ := hβ_sq
  obtain ⟨X_d1, _, hXd1⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₁ / μ)
  obtain ⟨X_d2, _, hXd2⟩ := exists_nat_rpow_gt (C := 10) (by positivity : 0 < κ₂ / μ)
  obtain ⟨X_g1, _, hXg1⟩ := exists_approx_of_not_equidG1 hβ hμ1 hμ hκ₁ h1
  obtain ⟨X_g2b, _, hXg2b⟩ := small_t_of_not_totalequidG2_sq_rat
    hc_w hd_w hβ hβ_w hμ1 hμ hκ₁ hκ₂ h2 (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨C₂, hC₂, X_ma, _, hXma⟩ :=
    major_arc_asymp_quad_sq_rat hβ ⟨c_w, d_w, hc_w, hd_w, hβ_w⟩ hμ1 hμ hκ
  obtain ⟨X_m, _, hXm⟩ := exists_g2_minor_arc_le_sqrt_delta1 hμ1 hκ
  have hα_qL : 0 < (κ₂ - (quadExp1 : ℝ) * κ₁) / μ := div_pos (by
    have hE1 : (1 : ℝ) ≤ (quadExp1 : ℝ) := by exact_mod_cast one_le_quadExp1
    nlinarith) hμ0
  obtain ⟨X_qL1, _, hXqL1⟩ := exists_nat_rpow_gt (C := 4 * (3 : ℝ) ^ quadExp1) hα_qL
  have hα_qL2 : 0 < 1 - (quadExp1 : ℝ) * (κ₁ / μ) := by
    have : (quadExp1 : ℝ) * (κ₁ / μ) ≤ (quadExp1 : ℝ) * κ₁ := by
      rw [show (quadExp1 : ℝ) * (κ₁ / μ) = ((quadExp1 : ℝ) * κ₁) / μ by ring]
      exact div_le_self (by positivity) hμ1
    linarith
  obtain ⟨X_qL2, _, hXqL2⟩ := exists_nat_rpow_gt (C := 4 * (3 : ℝ) ^ quadExp1) hα_qL2
  refine ⟨25, C₂, by norm_num, hC₂,
    max (max (max X_d1 X_d2) (max X_g1 X_g2b)) (max (max X_ma X_m) (max X_qL1 X_qL2)),
    by omega, fun X hX θ ↦ ?_⟩
  intro δ₁ δ₂ δ₃
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  by_cases hEq1 : QuotientGroup.IsCoordEquidistributed heisStructConst δ₁ X (g1Seq θ β)
  · exact Or.inl (expSum_quad_le_of_equidG1 (Real.rpow_pos_of_pos hXpos _)
      (rpow_neg_div_lt_one_tenth hX1 (hXd1 X (by omega))) hX1 hEq1)
  · obtain ⟨a, b, q, t, hq1, hqB, hbB, htB, hθ⟩ := hXg1 X (by omega) θ hEq1
    have hθ2 : θ = (((2 * a : ℤ) : ℝ) + ((2 * b : ℤ) : ℝ) * β) / ((2 * q : ℕ) : ℝ) + t := by
      rw [hθ]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
    have h2qB : ((2 * q : ℕ) : ℝ) ≤ 2 * (3 / δ₁) ^ quadExp1 := by push_cast; linarith
    have h2bB : |((2 * b : ℤ) : ℝ)| ≤ 2 * (3 / δ₁) ^ quadExp1 := by
      push_cast; rw [abs_mul, abs_of_pos two_pos]; linarith
    have h2tB : |t| ≤ 2 * (3 / δ₁) ^ quadExp1 / (X : ℝ) :=
      htB.trans (div_le_div_of_nonneg_right (by linarith) hXpos.le)
    by_cases hEq2 : QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2Seq (2 * b) ((2 * q : ℕ) : ℤ) β t)
    · left
      have h3δ := div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ
      have h3δ1 : (1 : ℝ) ≤ (3 / δ₁) ^ quadExp1 := by
        rw [h3δ]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (Real.one_le_rpow (by exact_mod_cast hX1) (by positivity))
      have h2qL : ((2 * q : ℕ) : ℝ) * ((Nat.ceil (δ₂ * (X : ℝ)) : ℕ) : ℝ) ≤ (X : ℝ) := by
        have hp1 : 2 * (3 / δ₁) ^ quadExp1 * δ₂ ≤ 1 / 2 := by
          have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hXqL1 X (by omega))
          have heq : 4 * (3 / δ₁) ^ quadExp1 * δ₂ =
              4 * (3 : ℝ) ^ quadExp1 * (X : ℝ) ^ (-((κ₂ - (quadExp1 : ℝ) * κ₁) / μ)) := by
            dsimp only [δ₁, δ₂]
            rw [h3δ, mul_assoc (4 : ℝ), mul_assoc ((3 : ℝ) ^ quadExp1), ← Real.rpow_add hXpos,
              ← mul_assoc (4 : ℝ)]; congr 2; ring
          linarith
        have hp2 : 2 * (3 / δ₁) ^ quadExp1 ≤ (X : ℝ) / 2 := by
          have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hXqL2 X (by omega))
          have heq : 4 * (3 / δ₁) ^ quadExp1 / (X : ℝ) =
              4 * (3 : ℝ) ^ quadExp1 * (X : ℝ) ^ (-(1 - (quadExp1 : ℝ) * (κ₁ / μ))) := by
            dsimp only [δ₁]; rw [h3δ, div_eq_mul_inv, ← Real.rpow_neg_one,
              mul_assoc (4 : ℝ), mul_assoc ((3 : ℝ) ^ quadExp1), ← Real.rpow_add hXpos,
              ← mul_assoc (4 : ℝ)]; congr 2; ring
          linarith [(div_le_iff₀ hXpos).mp (by linarith : 4 * (3 / δ₁) ^ quadExp1 / (X : ℝ) ≤ 1)]
        calc ((2 * q : ℕ) : ℝ) * ((Nat.ceil (δ₂ * (X : ℝ)) : ℕ) : ℝ)
          _ ≤ (2 * (3 / δ₁) ^ quadExp1) * (δ₂ * (X : ℝ) + 1) :=
              mul_le_mul h2qB (Nat.ceil_lt_add_one (by positivity)).le
                (by positivity) (by positivity)
          _ = (2 * (3 / δ₁) ^ quadExp1 * δ₂) * (X : ℝ) + 2 * (3 / δ₁) ^ quadExp1 := by ring
          _ ≤ (1 / 2) * (X : ℝ) + (X : ℝ) / 2 :=
              add_le_add (mul_le_mul_of_nonneg_right hp1 hXpos.le) hp2
          _ = (X : ℝ) := by ring
      have hbd := expSum_quad_le_of_totalequidG2_even (q := 2 * q) (a := 2 * a) (b := 2 * b)
        (B₁ := 2 * (3 / δ₁) ^ quadExp1) (by omega) ⟨b * ((2 * q : ℕ) : ℤ), by ring⟩ hθ2
        (Real.rpow_pos_of_pos hXpos _) (rpow_neg_div_lt_one_tenth hX1 (hXd2 X (by omega)))
        hX1 h2qL (by linarith) h2qB h2bB h2tB hEq2
      have hbd' : ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))‖ ≤
          800 * ((3 / δ₁) ^ quadExp1) ^ 2 * Real.sqrt δ₂ := by convert hbd using 1; ring
      have hcomp := hXm X (by omega)
      linarith [Real.sqrt_nonneg δ₁]
    · right
      have ht_sm := hXg2b X (by omega) θ t (2 * a) (2 * b) (2 * q) (by omega) h2qB h2bB h2tB hθ2
        hEq2
      refine ⟨a, b, q, t, hq1, hqB, hbB, ht_sm, hθ, fun c d hc hd hβ2 ↦ ?_⟩
      rw [hθ]; exact hXma X (by omega) c d hc hd hβ2 a b q t hq1 hqB hbB ht_sm

/-! ### Section 4: Lemma 1.3 (`nonnegative`) — Uniform Lower Bound on the Real Part -/

/-- **Lemma 1.3 ($\mu$-explicit normalized form)** (`nonnegative`, `main.tex:660-671`): there is
an absolute constant $c' > 0$ such that whenever $\beta, \beta^2$ are irrational and non-Liouville
with irrationality exponents at most $\mu \ge 1$, for all sufficiently large $X$ and all
$\theta \in \mathbb{R}$,
$\Re\left(\frac{1}{X} \sum_{1 \le n \le X} e(-\theta n \lfloor \beta n \rfloor)\right)
\ge -X^{-c'/\mu}$. -/
theorem re_expSum_quad_ge_neg_pow_precise :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ (β μ : ℝ), Irrational β → IsNonLiouville β →
        Irrational (β ^ 2) → IsNonLiouville (β ^ 2) →
        1 ≤ μ → TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ →
        TauCeti.irrationalityExponent (β ^ 2) ≤ ENNReal.ofReal μ →
        ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
          -(X : ℝ) ^ (-c' / μ) ≤
            ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))).re := by
  obtain ⟨κ₁, κ₂, κ₃, hκ⟩ := exists_isQuadKappa
  rcases (isQuadKappa_iff _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, _, _, _, _, _, h123⟩
  refine ⟨κ₁ / 4, by positivity, fun β μ hβ hβ_nl hβ2 hβ2_nl hμ1 hμ hμ2 ↦ ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ.ne_zero
  obtain ⟨C₁, C₂, hC₁, hC₂, X_mm, _, hXmm⟩ :=
    major_minor_arc_quad hβ hβ_nl hβ2 hβ2_nl hμ1 hμ hμ2 hκ
  obtain ⟨X_min, _, hXmin⟩ := exists_nat_rpow_gt (C := C₁) (by positivity : 0 < κ₁ / (4 * μ))
  set α_maj : ℝ := (κ₃ / 2 - (quadExp1 : ℝ) * κ₁ - (2 * (quadExp2 : ℝ) + 1) * κ₂) / μ
  have hα_maj : 0 < α_maj := by
    have hE1 : (0 : ℝ) ≤ (quadExp1 : ℝ) * κ₁ := by positivity
    have hE2 : (0 : ℝ) ≤ (quadExp2 : ℝ) * κ₂ := by positivity
    have h123' : 4 * ((quadExp1 : ℝ) * κ₁) + 4 * κ₁ +
        4 * ((quadExp2 : ℝ) * κ₂) + 4 * κ₂ < κ₃ := by
      linarith only [h123, show (4 * (quadExp1 : ℝ) + 4) * κ₁ + (4 * (quadExp2 : ℝ) + 4) * κ₂ =
        4 * ((quadExp1 : ℝ) * κ₁) + 4 * κ₁ + 4 * ((quadExp2 : ℝ) * κ₂) + 4 * κ₂ by ring]
    exact div_pos (by linarith only [h123', hE1, hE2, hκ₁, hκ₂,
      show κ₃ / 2 - (quadExp1 : ℝ) * κ₁ - (2 * (quadExp2 : ℝ) + 1) * κ₂ =
        κ₃ / 2 - ((quadExp1 : ℝ) * κ₁) - 2 * ((quadExp2 : ℝ) * κ₂) - κ₂ by ring]) hμ0
  set C_maj : ℝ := 200 * (3 : ℝ) ^ quadExp1 * (2 : ℝ) ^ quadExp2 * C₂
  obtain ⟨X_maj, _, hXmaj⟩ := exists_nat_rpow_gt (C := C_maj) hα_maj
  refine ⟨max X_mm (max X_min X_maj), fun X hX θ ↦ ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ)
  set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ)
  set δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ)
  rcases hXmm X (by omega) θ with hminor | ⟨a, q, t, hq1, _, hqB, htB, _, hasymp⟩
  · have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hXmin X (by omega))
    have hbd : C₁ * Real.sqrt δ₁ ≤ (X : ℝ) ^ (-(κ₁ / 4) / μ) := by
      rw [show C₁ * Real.sqrt δ₁ =
          (C₁ * (X : ℝ) ^ (-(κ₁ / (4 * μ)))) * (X : ℝ) ^ (-(κ₁ / 4) / μ) by
        dsimp only [δ₁]; rw [sqrt_rpow_neg_div hX1 κ₁ μ, mul_assoc, ← Real.rpow_add hXpos]
        congr 2; ring]
      exact (mul_le_mul_of_nonneg_right hlt.le (by positivity)).trans_eq (one_mul _)
    have hre := (Complex.abs_re_le_norm _).trans (hminor.trans hbd)
    linarith [neg_abs_le ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
      e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))).re]
  · have hre_main :
        ((q : ℂ)⁻¹ * ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t))).re =
          (q : ℝ)⁻¹ * (((X : ℝ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e ((-β * t) * v ^ 2)).re) := by
      have hint : (∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t)) =
          ∫ v in (0 : ℝ)..(X : ℝ), e ((-β * t) * v ^ 2) :=
        intervalIntegral.integral_congr fun v _ ↦ by congr 1; ring
      rw [show ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
        show ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) by simp, hint]
    have h2δ1 : (1 : ℝ) ≤ (2 / δ₂) ^ quadExp2 := by
      rw [div_rpow_neg_div 2 hX1 quadExp2 κ₂ μ]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_rpow (by exact_mod_cast hX1) (by positivity))
    have hmax_le :
        max 1 ((|-β * t| ^ (1 / ((2 : ℕ) : ℝ))) * (X : ℝ)) ≤ (2 / δ₂) ^ quadExp2 := by
      refine max_le h2δ1 ?_
      have hsq_le : |-β * t| * (X : ℝ) ^ 2 ≤ (2 / δ₂) ^ quadExp2 := by
        rw [abs_mul, abs_neg]
        calc |β| * |t| * (X : ℝ) ^ 2
          _ ≤ |β| * ((2 / δ₂) ^ quadExp2 / (2 * |β| * (X : ℝ) ^ 2)) * (X : ℝ) ^ 2 := by gcongr
          _ = (2 / δ₂) ^ quadExp2 / 2 := by field_simp [hβ_pos.ne', hXpos.ne']
          _ ≤ (2 / δ₂) ^ quadExp2 := by linarith
      rw [show |-β * t| ^ (1 / ((2 : ℕ) : ℝ)) * (X : ℝ) =
          Real.sqrt (|-β * t| * (X : ℝ) ^ 2) by
        push_cast; rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hXpos.le]]
      exact (Real.sqrt_le_sqrt (hsq_le.trans (by nlinarith))).trans_eq
        (Real.sqrt_sq (by positivity))
    set A_inv : ℝ := 200 * (3 / δ₁) ^ quadExp1 * (2 / δ₂) ^ quadExp2
    have hApos : 0 < A_inv := by dsimp only [A_inv]; positivity
    have hmain_lb : A_inv⁻¹ ≤
        ((q : ℂ)⁻¹ * ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t))).re := by
      rw [hre_main]
      have h30 : (3 / δ₁) ^ quadExp1 ≠ 0 := by positivity
      have h20 : (2 / δ₂) ^ quadExp2 ≠ 0 := by positivity
      calc A_inv⁻¹ = ((3 / δ₁) ^ quadExp1)⁻¹ * ((1 / 200 : ℝ) / (2 / δ₂) ^ quadExp2) := by
            dsimp only [A_inv]; field_simp [h30, h20]
        _ ≤ (q : ℝ)⁻¹ * ((1 / 200 : ℝ) / max 1 ((|-β * t| ^ (1 / ((2 : ℕ) : ℝ))) * (X : ℝ))) :=
            mul_le_mul (inv_anti₀ (by positivity) hqB)
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmax_le)
              (by positivity) (by positivity)
        _ ≤ (q : ℝ)⁻¹ * ((X : ℝ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e ((-β * t) * v ^ 2)).re :=
            mul_le_mul_of_nonneg_left (re_avg_integral_e_pow_ge (d := 2) le_rfl (-β * t) hXpos)
              (by positivity)
    have herr_le : C₂ * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ ≤ A_inv⁻¹ := by
      have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hXmaj X (by omega))
      have hD : δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) =
          (X : ℝ) ^ (((quadExp2 : ℝ) + 1) * (κ₂ / μ)) := by
        dsimp only [δ₂]; rw [← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
      have hprod : A_inv * (C₂ * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃) ≤ 1 := by
        have hpow : (X : ℝ) ^ ((quadExp1 : ℝ) * (κ₁ / μ)) * (X : ℝ) ^ ((quadExp2 : ℝ) * (κ₂ / μ)) *
            (X : ℝ) ^ (((quadExp2 : ℝ) + 1) * (κ₂ / μ)) * (X : ℝ) ^ (-κ₃ / (2 * μ)) =
            (X : ℝ) ^ (-α_maj) := by
          dsimp only [α_maj]
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
        have heq : A_inv * (C₂ * δ₂ ^ (-((quadExp2 + 1 : ℕ) : ℝ)) * Real.sqrt δ₃) =
            C_maj * (X : ℝ) ^ (-α_maj) := by
          dsimp only [A_inv, C_maj]
          rw [div_rpow_neg_div 3 hX1 quadExp1 κ₁ μ, div_rpow_neg_div 2 hX1 quadExp2 κ₂ μ,
            hD, sqrt_rpow_neg_div hX1 κ₃ μ, ← hpow]; ring
        linarith
      exact (le_inv_mul_iff₀ hApos).mpr hprod |>.trans_eq (mul_one _)
    have hre_sub := (Complex.abs_re_le_norm _).trans hasymp
    rw [Complex.sub_re] at hre_sub
    have hneg_le : -(X : ℝ) ^ (-(κ₁ / 4) / μ) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith [neg_abs_le (((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
      e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))).re -
      ((q : ℂ)⁻¹ * ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (-β * v ^ 2 * t))).re)]

/-- **Lemma 1.3** (`nonnegative`, `main.tex:111-113`): whenever $\beta$ and $\beta^2$ are
irrational and non-Liouville, there exists $c' = c'(\beta) > 0$ such that for all sufficiently
large $X$ and all $\theta \in \mathbb{R}$,
$\Re \sum_{1 \le n \le X} e(-\theta n \lfloor \beta n \rfloor) \ge -X^{1 - c'}$. -/
theorem re_expSum_quad_ge_neg_pow {β : ℝ} (hβ : Irrational β) (hβ_nl : IsNonLiouville β)
    (hβ2 : Irrational (β ^ 2)) (hβ2_nl : IsNonLiouville (β ^ 2)) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤
        (∑ n ∈ Finset.Icc 1 X, e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ))).re := by
  obtain ⟨c₀, hc₀, hprec⟩ := re_expSum_quad_ge_neg_pow_precise
  set μ : ℝ := max 1 (max (TauCeti.irrationalityExponent β).toReal
    (TauCeti.irrationalityExponent (β ^ 2)).toReal)
  have hμ1 : 1 ≤ μ := le_max_left _ _
  have hμ : TauCeti.irrationalityExponent β ≤ ENNReal.ofReal μ := by
    rw [← ENNReal.ofReal_toReal ((isNonLiouville_iff_irrationalityExponent_ne_top β).mp hβ_nl)]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
  have hμ2 : TauCeti.irrationalityExponent (β ^ 2) ≤ ENNReal.ofReal μ := by
    rw [← ENNReal.ofReal_toReal ((isNonLiouville_iff_irrationalityExponent_ne_top _).mp hβ2_nl)]
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨X₀, hX₀⟩ := hprec β μ hβ hβ_nl hβ2 hβ2_nl hμ1 hμ hμ2
  refine ⟨c₀ / μ, by positivity, max X₀ 1, fun X hX θ ↦ ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hbd := hX₀ X (le_trans (le_max_left _ _) hX) θ
  rw [show ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd hXpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul] at hmul
  have hexp : (X : ℝ) * (X : ℝ) ^ (-c₀ / μ) = (X : ℝ) ^ (1 - c₀ / μ) := by
    nth_rw 1 [← Real.rpow_one (X : ℝ)]; rw [← Real.rpow_add hXpos]; congr 1; ring
  linarith

/-! ### Section 5: Theorem 1.1 (`mainthm1`) — Difference-Avoidance Density Bound -/

/-- **Theorem 1.1** (`mainthm1`, `main.tex:70-72`): if $\beta$ and $\beta^2$ are real, irrational,
and non-Liouville, then there exists $c = c(\beta) > 0$ such that every set
$A \subseteq \{1, \dots, N\}$ with no solutions to $a - a' = n \lfloor \beta n \rfloor$
($a, a' \in A$ distinct, $n \ge 1$) satisfies $|A| \le 2 N^{1 - c}$. -/
theorem card_avoids_bracket_quad_le {β : ℝ} (hβ : Irrational β) (hβ_nl : IsNonLiouville β)
    (hβ2 : Irrational (β ^ 2)) (hβ2_nl : IsNonLiouville (β ^ 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (N : ℤ) →
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, 1 ≤ n → a - a' ≠ (n : ℤ) * ⌊β * (n : ℝ)⌋) →
      (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ.ne_zero
  let h : ℕ → ℤ := fun n ↦ (n : ℤ) * ⌊β * (n : ℝ)⌋
  set Y : ℕ := Nat.ceil (2 / |β|) + 1
  have hβ_mul_gt : ∀ n : ℕ, Y < n → 2 < |β| * (n : ℝ) := fun n hn ↦ by
    have hnR : 2 / |β| < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / |β|) < n))
    have := mul_lt_mul_of_pos_left hnR hβ_pos; rwa [mul_div_cancel₀ _ hβ_pos.ne'] at this
  have hgrowth :
      ∃ d : ℕ, 1 ≤ d ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ Y₀ : ℕ,
        (∀ n > Y₀, h n ≠ 0 ∧ C₁ * (n : ℝ) ^ d ≤ |(h n : ℝ)| ∧ |(h n : ℝ)| ≤ C₂ * (n : ℝ) ^ d) ∧
        Set.InjOn h {n : ℕ | Y₀ < n} := by
    refine ⟨2, by omega, |β| / 2, 2 * |β|, by positivity, by positivity, Y, fun n hn ↦ ?_, ?_⟩
    · have hβn2 := hβ_mul_gt n hn
      have hfl_diff : |(⌊β * (n : ℝ)⌋ : ℝ) - β * (n : ℝ)| ≤ 1 := abs_le.mpr
        ⟨by linarith [Int.sub_one_lt_floor (β * (n : ℝ))], by linarith [Int.floor_le (β * (n : ℝ))]⟩
      have hfl_lo : |β| / 2 * (n : ℝ) ≤ |(⌊β * (n : ℝ)⌋ : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub (β * (n : ℝ)) (⌊β * (n : ℝ)⌋ : ℝ)
        rw [abs_sub_comm, abs_mul, Nat.abs_cast] at htri; linarith
      have hfl_hi : |(⌊β * (n : ℝ)⌋ : ℝ)| ≤ 2 * |β| * (n : ℝ) := by
        have h1 := abs_floor_le_add_one (β * (n : ℝ)); rw [abs_mul, Nat.abs_cast] at h1; linarith
      have hhn_eq : |(h n : ℝ)| = (n : ℝ) * |(⌊β * (n : ℝ)⌋ : ℝ)| := by
        dsimp only [h]; push_cast; rw [abs_mul, Nat.abs_cast]
      have hlo : |β| / 2 * (n : ℝ) ^ 2 ≤ |(h n : ℝ)| := by
        rw [hhn_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      refine ⟨fun h0 ↦ ?_, hlo, by rw [hhn_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
      have : |(h n : ℝ)| = 0 := by simp [h0]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith [show 0 < |β| / 2 * (n : ℝ) ^ 2 by positivity]
    · intro m hm n hn hmn
      have hstrict : ∀ a b : ℕ, Y < a → a < b → h a ≠ h b := fun a b ha hab ↦ by
        have hβa2 := hβ_mul_gt a ha
        have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
        have habZ : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
        rcases lt_or_gt_of_ne hβ.ne_zero with hβ_neg | hβ_gt
        · rw [abs_of_neg hβ_neg] at hβa2
          have hfl_le : ⌊β * (b : ℝ)⌋ ≤ ⌊β * (a : ℝ)⌋ := Int.floor_mono (by nlinarith)
          have hfl_neg : ⌊β * (a : ℝ)⌋ < 0 := by
            exact_mod_cast (by linarith [Int.floor_le (β * (a : ℝ))] : (⌊β * (a : ℝ)⌋ : ℝ) < 0)
          dsimp only [h]; intro heq; nlinarith
        · rw [abs_of_pos hβ_gt] at hβa2
          have hfl_le : ⌊β * (a : ℝ)⌋ ≤ ⌊β * (b : ℝ)⌋ := Int.floor_mono (by nlinarith)
          have hfl_pos : 0 < ⌊β * (a : ℝ)⌋ := by
            exact_mod_cast (by linarith [Int.sub_one_lt_floor (β * (a : ℝ))] :
              (0 : ℝ) < (⌊β * (a : ℝ)⌋ : ℝ))
          dsimp only [h]; intro heq; nlinarith
      rcases lt_trichotomy m n with hlt | heq | hgt
      · exact absurd hmn (hstrict m n hm hlt)
      · exact heq
      · exact absurd hmn.symm (hstrict n m hn hgt)
  have hexp : ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤ (∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ))).re := by
    obtain ⟨c', hc', X₀, hX₀⟩ := re_expSum_quad_ge_neg_pow hβ hβ_nl hβ2 hβ2_nl
    refine ⟨c', hc', X₀, fun X hX θ ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 X, e (-θ * (n : ℝ) * (⌊β * (n : ℝ)⌋ : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ by dsimp only [h]; push_cast; congr 1; ring
    rw [hsum]; exact hX₀ X hX θ
  obtain ⟨c, hc, hbound⟩ := card_le_two_mul_pow_of_re_expSum_lower_bound hgrowth hexp
  refine ⟨c, hc, fun N hN A hA havoid ↦ hbound N hN A hA fun a ha a' ha' hne n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [h] using sub_ne_zero.mpr hne
  · exact havoid a ha a' ha' hne n hn

end Papers.arxiv_2608_30078
