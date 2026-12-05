module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.IterativeCompression

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2608_18356.DiophantinePairs
import Papers.arxiv_2608_18356.TaylorBound

/-!
# General and Main Mean Value Theorems for Real-Exponent Exponential Sums

Formalizes the general mean value theorem (`\label{thm:general}`) and the main mean value theorem
(`\label{thm:main}`, together with the sharper secondary-term bounds for $\theta > 3$ and
$\theta > 4$, the $\kappa \ge c$ relaxation, and real-exponent interpolation) from Ataleshvara
Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*
(`arXiv:2608.18356`, `MeanValEstimates.tex`).

## Main declarations

- **General mean value theorems**: `Papers.«arxiv-2608.18356».meanValue_general`,
  `Papers.«arxiv-2608.18356».meanValue_general_of_ge`.
- **Main and sharper mean value theorems**: `Papers.«arxiv-2608.18356».meanValue_sharp_gt_three`,
  `Papers.«arxiv-2608.18356».meanValue_sharp_gt_three_of_ge`,
  `Papers.«arxiv-2608.18356».meanValue_sharp_gt_four`, `Papers.«arxiv-2608.18356».meanValue_main`,
  `Papers.«arxiv-2608.18356».meanValue_main_of_ge`,
  `Papers.«arxiv-2608.18356».meanValue_sharp_gt_three_full_of_ge`,
  `Papers.«arxiv-2608.18356».meanValue_main_full_of_ge`,
  `Papers.«arxiv-2608.18356».meanValue_main_real`,
  `Papers.«arxiv-2608.18356».sharp_three_add_two_le_nine_bound`.

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{thm:general}` (lines 118--121, 646--650): `Papers.«arxiv-2608.18356».meanValue_general`,
  `Papers.«arxiv-2608.18356».meanValue_general_of_ge`.
- `\label{thm:main}` and lines 95--104, 652--678:
  `Papers.«arxiv-2608.18356».meanValue_sharp_gt_three`,
  `Papers.«arxiv-2608.18356».meanValue_sharp_gt_four`, `Papers.«arxiv-2608.18356».meanValue_main`,
  `Papers.«arxiv-2608.18356».meanValue_main_of_ge`, `Papers.«arxiv-2608.18356».meanValue_main_real`.

## Formalization notes

None (all results hold for every real $\theta > 3$, generalizing the non-integer hypothesis in
`\label{thm:main}`).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Small-`X` absorption helpers -/

private lemma integral_Icc_realExpSum_trivial_le {θ X κ : ℝ} (hX : 1 ≤ X) (hκ : 0 ≤ κ) (r : ℕ) :
    ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
      2 * κ * (2 * X + 1) ^ (2 * r) := by
  have hcard : ((intFinsetIoc X (2 * X)).card : ℝ) ≤ 2 * X + 1 :=
    (card_intFinsetIoc_le (by linarith)).trans (by linarith)
  have hpt : ∀ α : ℝ, ‖realExpSum θ X α‖ ^ (2 * r) ≤ (2 * X + 1) ^ (2 * r) := fun α ↦
    pow_le_pow_left₀ (norm_nonneg _) ((norm_realExpSum_le θ X α).trans hcard) _
  have hint : IntegrableOn (fun α : ℝ ↦ ‖realExpSum θ X α‖ ^ (2 * r)) (Set.Icc (-κ) κ) :=
    ((continuous_realExpSum θ X).norm.pow _).continuousOn.integrableOn_compact isCompact_Icc
  calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
      ≤ ∫ _α in Set.Icc (-κ) κ, (2 * X + 1) ^ (2 * r) :=
        setIntegral_mono_on hint (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          measurableSet_Icc fun α _ ↦ hpt α
    _ = 2 * κ * (2 * X + 1) ^ (2 * r) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring

private lemma rpow_bound_on_one_to_X0 {e X₀ X : ℝ} (hX1 : 1 ≤ X) (hXX₀ : X ≤ X₀) :
    1 ≤ max 1 (X₀ ^ (-e)) * X ^ e := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le hX_pos hXX₀
  rcases le_or_gt 0 e with he | he
  · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ max 1 (X₀ ^ (-e)) * X ^ e :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow hX1 he) zero_le_one
            (le_trans zero_le_one (le_max_left _ _))
  · have hlo : X₀ ^ e ≤ X ^ e := Real.rpow_le_rpow_of_nonpos hX_pos hXX₀ he.le
    calc (1 : ℝ) = X₀ ^ (-e) * X₀ ^ e := by
          rw [← Real.rpow_add hX₀_pos, neg_add_cancel, Real.rpow_zero]
      _ ≤ max 1 (X₀ ^ (-e)) * X ^ e :=
          mul_le_mul (le_max_right _ _) hlo (Real.rpow_nonneg hX₀_pos.le _)
            (le_trans zero_le_one (le_max_left _ _))


/-! ### 2. General Mean Value Theorem (`\label{thm:general}`) -/

/-- **General Mean Value Theorem (`\label{thm:general}`)**: for any real `θ > 3`, integer
`3 ≤ n ≤ ⌊θ⌋` (written `(n : ℝ) ≤ θ`), sequence `(m k, k)` of admissible Diophantine pairs for
`3 ≤ k ≤ n` with `M_n = ∑_{k=3}^n m k`, integer `r` satisfying
`⌈θ * (1 - n⁻¹)⁻¹⌉₊ * (⌈θ * (1 - n⁻¹)⁻¹⌉₊ + 1) + 2 * M_n ≤ 2 * r`, and `ε > 0`, there exists
`C > 0` such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_general {θ : ℝ} (hθ : 3 < θ) {n : ℕ} (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ)
    (m : ℕ → ℕ) (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k)
    {r : ℕ}
    (hr : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
        2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
  let M_n : ℕ := ∑ k ∈ Finset.Icc 3 n, m k
  have hMn_le : M_n ≤ r := by
    have hk_nn : 0 ≤ (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) := by positivity
    have hR : (M_n : ℝ) ≤ (r : ℝ) := by dsimp [M_n] at *; linarith
    exact_mod_cast hR
  obtain ⟨C_comp, hC_comp_pos, hcomp⟩ :=
    meanValue_compress hθ hn3 hnθ m hadm hMn_le (half_pos hε)
  obtain ⟨C_tay, hC_tay_pos, X₀, hX₀_ge1, htay⟩ :=
    integral_mixedExpPoly_le_of_subinterval hθ one_pos (by omega : 2 ≤ n) hnθ
      (by omega : 1 ≤ n) le_rfl hr (half_pos hε)
  let e_fin : ℝ := 2 * (r : ℝ) - θ + ε
  let C_small : ℝ := 2 * (2 * X₀ + 1) ^ (2 * r) * max 1 (X₀ ^ (-e_fin))
  refine ⟨max C_small (C_comp * C_tay),
    lt_of_lt_of_le (mul_pos hC_comp_pos hC_tay_pos) (le_max_right _ _),
    fun X κ hX hκ ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  rcases le_or_gt X₀ X with hXX₀ | hX_lt
  · obtain ⟨q, _, haX, hab, hb2X, hlen, _, hcomp_bd⟩ := hcomp X κ hX hκ
    have htay_bd := htay X hXX₀ _ _ haX hab hb2X (by simpa using hlen)
    have hn_sub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have hexp_sum :
        (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
            ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) +
          (2 * (r : ℝ) / (n : ℝ) - 2 * (M_n : ℝ) / (n : ℝ) + ((n - 1 : ℝ) / 2) - θ + ε / 2) =
        2 * (r : ℝ) - θ + ε := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [hn_sub1]; field_simp [hn_ne]; ring
    calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
        ≤ C_comp * κ *
            X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
              ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) *
            (C_tay * X ^ (2 * (r : ℝ) / (n : ℝ) - 2 * (M_n : ℝ) / (n : ℝ) +
              ((n - 1 : ℝ) / 2) - θ + ε / 2)) :=
          hcomp_bd.trans (mul_le_mul_of_nonneg_left htay_bd (by positivity))
      _ = (C_comp * C_tay) * κ *
            (X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
                ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) *
              X ^ (2 * (r : ℝ) / (n : ℝ) - 2 * (M_n : ℝ) / (n : ℝ) +
                ((n - 1 : ℝ) / 2) - θ + ε / 2)) := by ring
      _ = (C_comp * C_tay) * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
          rw [← Real.rpow_add hX_pos, hexp_sum]
      _ ≤ max C_small (C_comp * C_tay) * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
          gcongr; exact le_max_right _ _
  · have htriv := integral_Icc_realExpSum_trivial_le (θ := θ) hX hκ_pos.le r
    have h2X_le : (2 * X + 1) ^ (2 * r) ≤ (2 * X₀ + 1) ^ (2 * r) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hrpow_lo := rpow_bound_on_one_to_X0 (e := e_fin) hX hX_lt.le
    calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
        ≤ 2 * κ * (2 * X₀ + 1) ^ (2 * r) :=
          htriv.trans (mul_le_mul_of_nonneg_left h2X_le (by positivity))
      _ = (2 * (2 * X₀ + 1) ^ (2 * r) * κ) * 1 := by ring
      _ ≤ (2 * (2 * X₀ + 1) ^ (2 * r) * κ) * (max 1 (X₀ ^ (-e_fin)) * X ^ e_fin) :=
          mul_le_mul_of_nonneg_left hrpow_lo (by positivity)
      _ = C_small * κ * X ^ (2 * (r : ℝ) - θ + ε) := by dsimp [C_small, e_fin]; ring
      _ ≤ max C_small (C_comp * C_tay) * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
          gcongr; exact le_max_left _ _

/-- Relaxation of `κ ≥ 1` in `Papers.«arxiv-2608.18356».meanValue_general` to `κ ≥ c` for any
fixed `c > 0`
(line 104 of the source). -/
theorem meanValue_general_of_ge {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {n : ℕ} (hn3 : 3 ≤ n)
    (hnθ : (n : ℝ) ≤ θ) (m : ℕ → ℕ)
    (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k) {r : ℕ}
    (hr : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
        2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
  obtain ⟨C₁, hC₁, hgen⟩ := meanValue_general hθ hn3 hnθ m hadm hr hε
  refine ⟨C₁ * max 1 c⁻¹, by positivity, fun X κ hX hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le hc hκ
  rcases le_or_gt 1 κ with hκ1 | hκ_lt1
  · calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
        ≤ C₁ * κ * X ^ (2 * (r : ℝ) - θ + ε) := hgen X κ hX hκ1
      _ ≤ (C₁ * max 1 c⁻¹) * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
          have : C₁ ≤ C₁ * max 1 c⁻¹ := le_mul_of_one_le_right hC₁.le (le_max_left _ _)
          gcongr
  · have hsub : Set.Icc (-κ) κ ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc (by linarith) hκ_lt1.le
    have hint1 : IntegrableOn (fun α : ℝ ↦ ‖realExpSum θ X α‖ ^ (2 * r)) (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_realExpSum θ X).norm.pow _).continuousOn.integrableOn_compact isCompact_Icc
    have hmono : ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSum θ X α‖ ^ (2 * r) :=
      setIntegral_mono_set hint1 (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
    have h1_le_cκ : (1 : ℝ) ≤ max 1 c⁻¹ * κ := calc
      (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ max 1 c⁻¹ * κ :=
          mul_le_mul (le_max_right _ _) hκ hc.le (le_trans zero_le_one (le_max_left _ _))
    calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
        ≤ C₁ * 1 * X ^ (2 * (r : ℝ) - θ + ε) := hmono.trans (hgen X 1 hX le_rfl)
      _ ≤ C₁ * (max 1 c⁻¹ * κ) * X ^ (2 * (r : ℝ) - θ + ε) := by
          have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
          gcongr
      _ = (C₁ * max 1 c⁻¹) * κ * X ^ (2 * (r : ℝ) - θ + ε) := by ring

/-! ### 3. Standard Diophantine pair choice and main mean value theorems (`\label{thm:main}`) -/

private def stdDiopairSeq (k : ℕ) : ℕ :=
  if k = 3 then 2 else k * (k - 1) / 2

private lemma isAdmissible_stdDiopairSeq {k : ℕ} (hk : 3 ≤ k) :
    IsAdmissibleDiophantinePair (stdDiopairSeq k) k := by
  dsimp [stdDiopairSeq]
  split_ifs with h3
  · subst h3; exact isAdmissibleDiophantinePair_two_three
  · exact isAdmissibleDiophantinePair_of_vinogradov hk le_rfl

private lemma two_mul_sum_stdDiopairSeq {n : ℕ} (hn3 : 3 ≤ n) :
    2 * ((∑ k ∈ Finset.Icc 3 n, stdDiopairSeq k : ℕ) : ℝ) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 3 - 4 := by
  induction n, hn3 using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 3 3 = {3} := rfl
    rw [hIcc, Finset.sum_singleton]
    simp [stdDiopairSeq]; norm_num
  | succ n hn3 ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, mul_add, ih]
    have hne : n + 1 ≠ 3 := by omega
    have hval : stdDiopairSeq (n + 1) = (n + 1) * n / 2 := by
      simp [stdDiopairSeq, hne]
    have heven : 2 * (((n + 1) * n / 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
      have hdiv : 2 ∣ (n + 1) * n := by
        rw [Nat.mul_comm]; exact Nat.even_mul_succ_self n |>.two_dvd
      have hnat : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' hdiv
      exact_mod_cast hnat
    rw [hval, heven]; push_cast; ring

private lemma threshold_le_cubic_formula {θ c : ℝ} (hθ : 3 < θ) (hc : 1 ≤ c)
    (hn_le : ⌊c * θ ^ (1 / 2 : ℝ)⌋₊ + 2 ≤ ⌊θ⌋₊) :
    let n : ℕ := ⌊c * θ ^ (1 / 2 : ℝ)⌋₊ + 2
    3 ≤ n ∧ (n : ℝ) ≤ θ ∧
      (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
          ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
          2 * ((∑ k ∈ Finset.Icc 3 n, stdDiopairSeq k : ℕ) : ℝ) ≤
        θ ^ 2 + (2 / c + c ^ 3 / 3) * θ ^ (3 / 2 : ℝ) +
          (2 * c ^ 2 + 3 + 1 / c ^ 2) * θ + (11 * c / 3 + 3 / c) * θ ^ (1 / 2 : ℝ) := by
  have hθ_pos : 0 < θ := by linarith
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hu_gt1 : 1 < u := by
    dsimp [u]; exact Real.one_lt_rpow (by linarith) (by norm_num)
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hu_cube : u ^ 3 = θ ^ (3 / 2 : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  set f : ℕ := ⌊c * u⌋₊
  let n : ℕ := f + 2
  have hf_le : (f : ℝ) ≤ c * u := Nat.floor_le (by positivity)
  have hcu_lt_f1 : c * u < (f : ℝ) + 1 := Nat.lt_floor_add_one (c * u)
  have hf1 : 1 ≤ f := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hn3 : 3 ≤ n := by dsimp [n]; omega
  have hn_real_le : (n : ℝ) ≤ θ :=
    (by exact_mod_cast hn_le : (n : ℝ) ≤ (⌊θ⌋₊ : ℝ)).trans (Nat.floor_le hθ_pos.le)
  have hn_cast : (n : ℝ) = (f : ℝ) + 2 := by dsimp [n]; push_cast; rfl
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn1_pos : 0 < (f : ℝ) + 1 := by positivity
  have hceil_le : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) ≤ θ + u / c + 1 := by
    have hval : θ * (1 - (n : ℝ)⁻¹)⁻¹ = θ + θ / ((f : ℝ) + 1) := by
      have h1mn : 1 - (n : ℝ)⁻¹ = ((f : ℝ) + 1) / (n : ℝ) := by
        rw [hn_cast]; field_simp [hn_pos.ne']; ring
      rw [h1mn, inv_div]; field_simp [hn1_pos.ne', hn_pos.ne']; rw [hn_cast]; ring
    have hdiv_le : θ / ((f : ℝ) + 1) ≤ u / c := by
      have h1 := div_le_div_of_nonneg_left hθ_pos.le (mul_pos hc_pos hu_pos) hcu_lt_f1.le
      refine h1.trans_eq ?_
      rw [← hu_sq]; field_simp [hc_pos.ne', hu_pos.ne']
    have hnn_arg : 0 ≤ θ * (1 - (n : ℝ)⁻¹)⁻¹ := by rw [hval]; positivity
    have hlt_ceil := Nat.ceil_lt_add_one hnn_arg
    linarith
  have hk_prod_le :
      (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
          ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) ≤
        (θ + u / c + 1) * (θ + u / c + 2) :=
    mul_le_mul hceil_le (by linarith) (by positivity) (by positivity)
  have h2M_le : 2 * ((∑ k ∈ Finset.Icc 3 n, stdDiopairSeq k : ℕ) : ℝ) ≤
      ((c * u + 1) * (c * u + 2) * (c * u + 3)) / 3 - 4 := by
    rw [two_mul_sum_stdDiopairSeq hn3, hn_cast]
    have hprod_le : ((f : ℝ) + 1) * ((f : ℝ) + 2) * ((f : ℝ) + 3) ≤
        (c * u + 1) * (c * u + 2) * (c * u + 3) := by
      have h12 : ((f : ℝ) + 1) * ((f : ℝ) + 2) ≤ (c * u + 1) * (c * u + 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      exact mul_le_mul h12 (by linarith) (by positivity) (by positivity)
    linarith
  refine ⟨hn3, hn_real_le, ?_⟩
  have hsum_le := add_le_add hk_prod_le h2M_le
  refine hsum_le.trans_eq ?_
  rw [← hu_cube, ← hu_sq]
  field_simp [hc_pos.ne']
  ring

private lemma floor_sqrt_add_two_le_floor {θ : ℝ} (hθ : 3 < θ) :
    ⌊1 * θ ^ (1 / 2 : ℝ)⌋₊ + 2 ≤ ⌊θ⌋₊ := by
  rw [one_mul]
  have hθ_pos : 0 < θ := by linarith
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  rcases lt_or_ge θ 4 with hθ4 | hθ4
  · have hu_lt2 : u < 2 := by nlinarith [hu_sq]
    have hf_le1 : ⌊u⌋₊ ≤ 1 := by
      by_contra hnot
      have h2 : (2 : ℝ) ≤ u := (by exact_mod_cast lt_of_not_ge hnot : (2 : ℝ) ≤ ⌊u⌋₊).trans
        (Nat.floor_le hu_pos.le)
      linarith
    have hfl_ge3 : 3 ≤ ⌊θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  · have hu_ge2 : 2 ≤ u := by nlinarith [hu_sq]
    have hu2_le : u + 2 ≤ θ := by nlinarith [hu_sq]
    have hfl_u : (⌊u⌋₊ + 2 : ℝ) ≤ θ := by
      linarith [Nat.floor_le hu_pos.le]
    exact Nat.le_floor (by exact_mod_cast hfl_u)

private lemma floor_two_fourth_sqrt_add_two_le_floor {θ : ℝ} (hθ : 4 < θ) :
    ⌊(2 : ℝ) ^ (1 / 4 : ℝ) * θ ^ (1 / 2 : ℝ)⌋₊ + 2 ≤ ⌊θ⌋₊ := by
  have hθ_pos : 0 < θ := by linarith
  set c : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hc4 : c ^ 4 = 2 := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  rcases lt_or_ge θ 5 with hθ5 | hθ5
  · have hcu4 : (c * u) ^ 4 < 50 := by
      calc (c * u) ^ 4 = c ^ 4 * (u ^ 2) ^ 2 := by ring
        _ = 2 * θ ^ 2 := by rw [hc4, hu_sq]
        _ < 50 := by nlinarith
    have hcu_lt3 : c * u < 3 := by
      by_contra hnot
      have hge3 : 3 ≤ c * u := le_of_not_gt hnot
      have h81 : (81 : ℝ) ≤ (c * u) ^ 4 := by
        calc (81 : ℝ) = 3 ^ 4 := by norm_num
          _ ≤ (c * u) ^ 4 := pow_le_pow_left₀ (by norm_num) hge3 4
      linarith
    have hf_le2 : ⌊c * u⌋₊ ≤ 2 := by
      by_contra hnot
      have h3 : (3 : ℝ) ≤ c * u := (by exact_mod_cast lt_of_not_ge hnot : (3 : ℝ) ≤ ⌊c * u⌋₊).trans
        (Nat.floor_le (by positivity))
      linarith
    have hfl_ge4 : 4 ≤ ⌊θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  · have hc_lt : c < 6 / 5 := by
      by_contra hnot
      have hge : 6 / 5 ≤ c := le_of_not_gt hnot
      have hp : (6 / 5 : ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      rw [hc4] at hp; norm_num at hp
    have hu_gt2 : 2 < u := by nlinarith [hu_sq]
    have hcu_add2_le : c * u + 2 ≤ θ := by
      have h1 : c * u + 2 ≤ (6 / 5 : ℝ) * u + 2 := by nlinarith
      have h2 : (6 / 5 : ℝ) * u + 2 ≤ u ^ 2 := by
        have : (u - 2) * (u - 1) ≥ 0 := by nlinarith
        nlinarith
      linarith [hu_sq]
    have hfl_le : (⌊c * u⌋₊ + 2 : ℝ) ≤ θ := by
      linarith [Nat.floor_le (by positivity : 0 ≤ c * u)]
    exact Nat.le_floor (by exact_mod_cast hfl_le)

/-- Relaxation of `κ ≥ 1` in `Papers.«arxiv-2608.18356».meanValue_sharp_gt_three` to `κ ≥ c`
for any fixed `c > 0`. -/
theorem meanValue_sharp_gt_three_of_ge {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (hr : θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ +
      (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
  obtain ⟨hn3, hnθ, hthresh⟩ :=
    threshold_le_cubic_formula hθ le_rfl (floor_sqrt_add_two_le_floor hθ)
  have hform :
      θ ^ 2 + (2 / (1 : ℝ) + (1 : ℝ) ^ 3 / 3) * θ ^ (3 / 2 : ℝ) +
        (2 * (1 : ℝ) ^ 2 + 3 + 1 / (1 : ℝ) ^ 2) * θ +
        (11 * (1 : ℝ) / 3 + 3 / (1 : ℝ)) * θ ^ (1 / 2 : ℝ) =
      θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ + (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) := by ring
  exact meanValue_general_of_ge hθ hc hn3 hnθ stdDiopairSeq
    (fun k hk ↦ isAdmissible_stdDiopairSeq (Finset.mem_Icc.mp hk).1)
    ((hthresh.trans_eq hform).trans hr) hε

/-- **Sharper Mean Value Bound for `θ > 3` (`c = 1`, lines 99--100, 673--675)**:
for any real `θ > 3`, integer `r` satisfying
`θ ^ 2 + (7 / 3) * θ ^ (3 / 2) + 6 * θ + (20 / 3) * θ ^ (1 / 2) ≤ 2 * r`, and `ε > 0`, there exists
`C > 0` such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_sharp_gt_three {θ : ℝ} (hθ : 3 < θ) {r : ℕ}
    (hr : θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ +
      (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_gt_three_of_ge hθ one_pos hr hε

/-- **Sharper Mean Value Bound for `θ > 4` (`c = 2 ^ (1 / 4)`, lines 101--102, 675--677)**:
for any real `θ > 4`, integer `r` satisfying
`θ ^ 2 + (2 ^ (11 / 4) / 3) * θ ^ (3 / 2) + (3 + 5 * √2 / 2) * θ +
  2 ^ (1 / 4) * (11 / 3 + 3 * √2 / 2) * θ ^ (1 / 2) ≤ 2 * r`, and `ε > 0`, there exists `C > 0`
such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_sharp_gt_four {θ : ℝ} (hθ : 4 < θ) {r : ℕ}
    (hr : θ ^ 2 + ((2 : ℝ) ^ (11 / 4 : ℝ) / 3) * θ ^ (3 / 2 : ℝ) +
      (3 + 5 * Real.sqrt 2 / 2) * θ +
      (2 : ℝ) ^ (1 / 4 : ℝ) * (11 / 3 + 3 * Real.sqrt 2 / 2) * θ ^ (1 / 2 : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) := by
  have hc_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
  obtain ⟨hn3, hnθ, hthresh⟩ := threshold_le_cubic_formula (by linarith : 3 < θ) hc_ge1
    (floor_two_fourth_sqrt_add_two_le_floor hθ)
  set c : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc2 : c ^ 2 = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hc3 : c ^ 3 = (2 : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hc_inv : 1 / c = c * Real.sqrt 2 / 2 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [hc_pos.ne']
    calc (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := hsq2.symm
      _ = c ^ 2 * Real.sqrt 2 := by rw [hc2]
  have hc_two_div : 2 / c = (2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [div_eq_iff hc_pos.ne']
    dsimp [c]; rw [← Real.rpow_add two_pos]; norm_num
  have hc_coef1 : 2 / c + c ^ 3 / 3 = (2 : ℝ) ^ (11 / 4 : ℝ) / 3 := by
    rw [hc_two_div, hc3]
    have h11 : (2 : ℝ) ^ (11 / 4 : ℝ) = 4 * (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]; norm_num
    rw [h11]; ring
  have hc_coef2 : 2 * c ^ 2 + 3 + 1 / c ^ 2 = 3 + 5 * Real.sqrt 2 / 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hinv2 : 1 / c ^ 2 = Real.sqrt 2 / 2 := by
      rw [hc2]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith
    rw [hinv2, hc2]; ring
  have hc_coef3 : 11 * c / 3 + 3 / c = c * (11 / 3 + 3 * Real.sqrt 2 / 2) := by
    have : 3 / c = 3 * (1 / c) := by ring
    rw [this, hc_inv]; ring
  have hform :
      θ ^ 2 + (2 / c + c ^ 3 / 3) * θ ^ (3 / 2 : ℝ) +
        (2 * c ^ 2 + 3 + 1 / c ^ 2) * θ + (11 * c / 3 + 3 / c) * θ ^ (1 / 2 : ℝ) =
      θ ^ 2 + ((2 : ℝ) ^ (11 / 4 : ℝ) / 3) * θ ^ (3 / 2 : ℝ) +
        (3 + 5 * Real.sqrt 2 / 2) * θ +
        c * (11 / 3 + 3 * Real.sqrt 2 / 2) * θ ^ (1 / 2 : ℝ) := by
    rw [hc_coef1, hc_coef2, hc_coef3]
  exact meanValue_general (by linarith) hn3 hnθ stdDiopairSeq
    (fun k hk ↦ isAdmissible_stdDiopairSeq (Finset.mem_Icc.mp hk).1)
    ((hthresh.trans_eq hform).trans hr) hε

/-- For every real `θ > 3`, the sharper `c = 1` threshold has strictly more than `2` slack below
`θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)`, giving `1 ≤ s - 2 * r` whenever `s > θ ^ 2 + 9 * θ ^ (3 / 2)`
and `r = (s - 1) / 2`. -/
theorem sharp_three_add_two_le_nine_bound {θ : ℝ} (hθ : 3 < θ) :
    θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ + (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) + 2 ≤
      θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) := by
  have hθ_pos : 0 < θ := by linarith
  set u : ℝ := θ ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hθ_pos _
  have hu_sq : u ^ 2 = θ := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hu_cube : u ^ 3 = θ ^ (3 / 2 : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]; norm_num
  have hu2_gt3 : 3 < u ^ 2 := by linarith
  have hu_gt : (173 / 100 : ℝ) < u := by
    by_contra hnot
    have hle : u ≤ 173 / 100 := le_of_not_gt hnot
    have hsq : u ^ 2 ≤ (173 / 100 : ℝ) ^ 2 := by nlinarith [hu_pos.le]
    norm_num at hsq
    linarith
  rw [← hu_cube, ← hu_sq]
  have hid : (20 / 3 : ℝ) * u ^ 3 - 6 * u ^ 2 - (20 / 3 : ℝ) * u - 2 =
      (u ^ 2 - 3) * ((20 / 3 : ℝ) * u - 6) + ((40 / 3 : ℝ) * u - 20) := by ring
  have hterm1 : 0 < (u ^ 2 - 3) * ((20 / 3 : ℝ) * u - 6) := by
    refine mul_pos (by linarith) (by linarith)
  have hterm2 : 0 < (40 / 3 : ℝ) * u - 20 := by linarith
  linarith

private lemma sharp_three_le_nine_bound {θ : ℝ} (hθ : 3 < θ) :
    θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ + (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) ≤
      θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) := by
  linarith [sharp_three_add_two_le_nine_bound hθ]

/-- **Main Mean Value Theorem (`\label{thm:main}`)**: for any real `θ > 3` (including integer and
non-integer exponents), integer `r` satisfying `θ ^ 2 + 9 * θ ^ (3 / 2) ≤ 2 * r`, and `ε > 0`,
there exists `C > 0` such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_main {θ : ℝ} (hθ : 3 < θ) {r : ℕ}
    (hr : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_gt_three hθ ((sharp_three_le_nine_bound hθ).trans hr) hε

/-- Relaxation of `κ ≥ 1` in `Papers.«arxiv-2608.18356».meanValue_main` to `κ ≥ c` for any fixed
`c > 0`
(line 104 of the source). -/
theorem meanValue_main_of_ge {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (hr : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C * κ * X ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_gt_three_of_ge hθ hc ((sharp_three_le_nine_bound hθ).trans hr) hε

/-- **Real-exponent interpolation of `\label{thm:main}` (line 104)**: for any real `θ > 3`, real
exponent `p` satisfying `θ ^ 2 + 9 * θ ^ (3 / 2) ≤ 2 * (⌊p⌋ : ℝ)`, and `ε > 0`, there exists
`C > 0` such that for all `X ≥ 1` and `κ ≥ 1`,
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2p}\,\mathrm{d}\alpha
  \le C \kappa X^{2p - \theta + \varepsilon}.$$ -/
theorem meanValue_main_real {θ p : ℝ} (hθ : 3 < θ)
    (hp : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ 2 * (⌊p⌋ : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * p) ≤
        C * κ * X ^ (2 * p - θ + ε) := by
  have hθ_pos : 0 < θ := by linarith
  have hfl_pos : 0 < (⌊p⌋ : ℝ) := by
    have : 0 < θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) := by positivity
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le hfl_pos (Int.floor_le p)
  set r₀ : ℕ := ⌊p⌋₊
  have hr₀_cast : (r₀ : ℝ) = (⌊p⌋ : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor hp_pos.le
  have hr₀_bound : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r₀ : ℝ) := by rwa [hr₀_cast]
  have hr₀_le_p : (r₀ : ℝ) ≤ p := Nat.floor_le hp_pos.le
  have hp_lt_r1 : p < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one p
  set r₁ : ℕ := r₀ + 1
  have hr₁_bound : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r₁ : ℝ) := by
    dsimp [r₁]; push_cast; linarith
  obtain ⟨C₀, hC₀_pos, hm₀⟩ := meanValue_main hθ hr₀_bound hε
  obtain ⟨C₁, hC₁_pos, hm₁⟩ := meanValue_main hθ hr₁_bound hε
  refine ⟨C₀ + C₁, add_pos hC₀_pos hC₁_pos, fun X κ hX hκ ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set t : ℝ := p - (r₀ : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hr₀_le_p
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hw_sum : (1 - t) + t = 1 := by ring
  have hpt : ∀ α : ℝ,
      ‖realExpSum θ X α‖ ^ (2 * p) ≤
        (1 - t) * (X ^ (2 * t) * ‖realExpSum θ X α‖ ^ (2 * r₀)) +
          t * (X ^ (2 * t - 2) * ‖realExpSum θ X α‖ ^ (2 * r₁)) := by
    intro α
    set z : ℝ := ‖realExpSum θ X α‖
    have hz_nn : 0 ≤ z := norm_nonneg _
    rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
    · rw [← hz0, Real.zero_rpow (by positivity)]
      exact add_nonneg (mul_nonneg ht1 (by positivity)) (mul_nonneg ht0 (by positivity))
    · set A : ℝ := X ^ (2 * t) * z ^ (2 * r₀)
      set B : ℝ := X ^ (2 * t - 2) * z ^ (2 * r₁)
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hamgm := Real.geom_mean_le_arith_mean2_weighted ht1 ht0 hA_pos.le hB_pos.le hw_sum
      have hgeom : A ^ (1 - t) * B ^ t = z ^ (2 * p) := by
        dsimp [A, B, r₁]
        rw [Real.mul_rpow (Real.rpow_nonneg hX_pos.le _) (pow_nonneg hz_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hX_pos.le _) (pow_nonneg hz_pos.le _),
          ← Real.rpow_natCast z (2 * r₀), ← Real.rpow_natCast z (2 * (r₀ + 1)),
          ← Real.rpow_mul hX_pos.le, ← Real.rpow_mul hz_pos.le,
          ← Real.rpow_mul hX_pos.le, ← Real.rpow_mul hz_pos.le]
        calc X ^ (2 * t * (1 - t)) * z ^ (((2 * r₀ : ℕ) : ℝ) * (1 - t)) *
              (X ^ ((2 * t - 2) * t) * z ^ (((2 * (r₀ + 1) : ℕ) : ℝ) * t))
            = (X ^ (2 * t * (1 - t)) * X ^ ((2 * t - 2) * t)) *
                (z ^ (((2 * r₀ : ℕ) : ℝ) * (1 - t)) * z ^ (((2 * (r₀ + 1) : ℕ) : ℝ) * t)) := by
              ring
          _ = X ^ (2 * t * (1 - t) + (2 * t - 2) * t) *
                z ^ (((2 * r₀ : ℕ) : ℝ) * (1 - t) + ((2 * (r₀ + 1) : ℕ) : ℝ) * t) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hz_pos]
          _ = z ^ (2 * p) := by
              have hx0 : 2 * t * (1 - t) + (2 * t - 2) * t = 0 := by ring
              have hz_exp : ((2 * r₀ : ℕ) : ℝ) * (1 - t) + ((2 * (r₀ + 1) : ℕ) : ℝ) * t =
                  2 * p := by dsimp [t]; push_cast; ring
              rw [hx0, Real.rpow_zero, one_mul, hz_exp]
      rwa [hgeom] at hamgm
  let Iα : Set ℝ := Set.Icc (-κ) κ
  have hi_p : IntegrableOn (fun α : ℝ ↦ ‖realExpSum θ X α‖ ^ (2 * p)) Iα :=
    (((continuous_realExpSum θ X).norm.rpow_const
      (fun _ ↦ Or.inr (by positivity)))).continuousOn.integrableOn_compact isCompact_Icc
  have hi_0 : IntegrableOn (fun α : ℝ ↦
      (1 - t) * (X ^ (2 * t) * ‖realExpSum θ X α‖ ^ (2 * r₀))) Iα :=
    ((((continuous_realExpSum θ X).norm.pow _).const_mul _).const_mul
      _).continuousOn.integrableOn_compact isCompact_Icc
  have hi_1 : IntegrableOn (fun α : ℝ ↦
      t * (X ^ (2 * t - 2) * ‖realExpSum θ X α‖ ^ (2 * r₁))) Iα :=
    ((((continuous_realExpSum θ X).norm.pow _).const_mul _).const_mul
      _).continuousOn.integrableOn_compact isCompact_Icc
  have hmono : ∫ α in Iα, ‖realExpSum θ X α‖ ^ (2 * p) ≤
      (1 - t) * X ^ (2 * t) * (∫ α in Iα, ‖realExpSum θ X α‖ ^ (2 * r₀)) +
        t * X ^ (2 * t - 2) * (∫ α in Iα, ‖realExpSum θ X α‖ ^ (2 * r₁)) := by
    have h1 := setIntegral_mono_on hi_p (hi_0.add hi_1) measurableSet_Icc fun α _ ↦ hpt α
    refine h1.trans_eq ?_
    rw [Pi.add_def, integral_add hi_0 hi_1, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    ring
  have hexp0 : X ^ (2 * t) * (C₀ * κ * X ^ (2 * (r₀ : ℝ) - θ + ε)) =
      C₀ * κ * X ^ (2 * p - θ + ε) := by
    calc X ^ (2 * t) * (C₀ * κ * X ^ (2 * (r₀ : ℝ) - θ + ε))
        = C₀ * κ * (X ^ (2 * t) * X ^ (2 * (r₀ : ℝ) - θ + ε)) := by ring
      _ = C₀ * κ * X ^ (2 * p - θ + ε) := by
          rw [← Real.rpow_add hX_pos]; congr 2; dsimp [t]; ring
  have hexp1 : X ^ (2 * t - 2) * (C₁ * κ * X ^ (2 * (r₁ : ℝ) - θ + ε)) =
      C₁ * κ * X ^ (2 * p - θ + ε) := by
    calc X ^ (2 * t - 2) * (C₁ * κ * X ^ (2 * (r₁ : ℝ) - θ + ε))
        = C₁ * κ * (X ^ (2 * t - 2) * X ^ (2 * (r₁ : ℝ) - θ + ε)) := by ring
      _ = C₁ * κ * X ^ (2 * p - θ + ε) := by
          rw [← Real.rpow_add hX_pos]; congr 2; dsimp [t, r₁]; push_cast; ring
  have hb0 := hm₀ X κ hX hκ
  have hb1 := hm₁ X κ hX hκ
  have ht_le1 : t ≤ 1 := by dsimp [t]; linarith
  have h1t_le1 : 1 - t ≤ 1 := by linarith
  calc ∫ α in Iα, ‖realExpSum θ X α‖ ^ (2 * p)
      ≤ (1 - t) * X ^ (2 * t) * (∫ α in Iα, ‖realExpSum θ X α‖ ^ (2 * r₀)) +
          t * X ^ (2 * t - 2) * (∫ α in Iα, ‖realExpSum θ X α‖ ^ (2 * r₁)) := hmono
    _ ≤ (1 - t) * X ^ (2 * t) * (C₀ * κ * X ^ (2 * (r₀ : ℝ) - θ + ε)) +
          t * X ^ (2 * t - 2) * (C₁ * κ * X ^ (2 * (r₁ : ℝ) - θ + ε)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hb0 (mul_nonneg ht1 (Real.rpow_nonneg hX_pos.le (2 * t))))
          (mul_le_mul_of_nonneg_left hb1 (mul_nonneg ht0 (Real.rpow_nonneg hX_pos.le (2 * t - 2))))
    _ = (1 - t) * (C₀ * κ * X ^ (2 * p - θ + ε)) +
          t * (C₁ * κ * X ^ (2 * p - θ + ε)) := by
        rw [mul_assoc (1 - t), hexp0, mul_assoc t, hexp1]
    _ ≤ 1 * (C₀ * κ * X ^ (2 * p - θ + ε)) +
          1 * (C₁ * κ * X ^ (2 * p - θ + ε)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right h1t_le1 (by positivity))
          (mul_le_mul_of_nonneg_right ht_le1 (by positivity))
    _ = (C₀ + C₁) * κ * X ^ (2 * p - θ + ε) := by ring

/-! ### 4. Sharp slack comparison and full-prefix dyadic mean value estimates -/

private lemma realExpSumOn_Ioc_zero_eq_add_dyadic {θ P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    ∀ m : ℕ, realExpSumOn θ (intFinsetIoc 0 P) α =
      (∑ x ∈ Finset.Icc 1 ⌊P / (2 : ℝ) ^ m⌋₊, stdExp (α * (x : ℝ) ^ θ)) +
        ∑ j ∈ Finset.range m, realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α
  | 0 => by
    rw [pow_zero, div_one, Finset.range_zero, Finset.sum_empty, add_zero,
      realExpSumOn_def, intFinsetIoc_eq_map_nat le_rfl, Finset.sum_map, Nat.floor_zero]
    have hIoc : Finset.Ioc 0 ⌊P⌋₊ = Finset.Icc 1 ⌊P⌋₊ := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
    refine Finset.sum_congr rfl fun x _ ↦ by simp
  | m + 1 => by
    rw [realExpSumOn_Ioc_zero_eq_add_dyadic hP α m, Finset.sum_range_succ,
      add_comm (∑ j ∈ Finset.range m, realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α), ← add_assoc]
    congr 1
    have hP_nn : 0 ≤ P / (2 : ℝ) ^ (m + 1) := div_nonneg hP (by positivity)
    rw [realExpSum_eq_sum_nat hP_nn,
      show 2 * (P / (2 : ℝ) ^ (m + 1)) = P / (2 : ℝ) ^ m by rw [pow_succ]; ring]
    have hle : ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ≤ ⌊P / (2 : ℝ) ^ m⌋₊ :=
      Nat.floor_mono (by rw [pow_succ, ← div_div]; exact div_le_self (by positivity) one_le_two)
    have hunion : Finset.Icc 1 ⌊P / (2 : ℝ) ^ m⌋₊ =
        Finset.Icc 1 ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ∪
          Finset.Ioc ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ⌊P / (2 : ℝ) ^ m⌋₊ := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊P / (2 : ℝ) ^ (m + 1)⌋₊)
        (Finset.Ioc ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ⌊P / (2 : ℝ) ^ m⌋₊) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]

private lemma dyadic_full_of_meanValue {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (h2r_gt_θ : θ < 2 * (r : ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hdyadic : ∃ C₀ > 0, ∀ X κ : ℝ, 1 ≤ X → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
        C₀ * κ * X ^ (2 * (r : ℝ) - θ + ε / 2)) :
    ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε) := by
  have hθ_pos : 0 < θ := by linarith
  have hr1 : 1 ≤ r := by
    have hgt1 : (1 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast hgt1.le
  have h2r1 : 1 ≤ 2 * r := by omega
  have h2r_ge1 : (1 : ℝ) ≤ (2 * r : ℕ) := by exact_mod_cast h2r1
  let δ : ℝ := ε / (4 * (r : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ := hdyadic
  let C_K : ℝ := (1 + (Real.log 2 * δ)⁻¹) ^ (2 * r)
  have hCK_pos : 0 < C_K := by positivity
  refine ⟨C_K * (2 + C₀), by positivity, fun P κ hP hκ ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hκ_pos : 0 < κ := lt_of_lt_of_le hc hκ
  classical
  have hex_K : ∃ K : ℕ, P < (2 : ℝ) ^ K := pow_unbounded_of_one_lt P one_lt_two
  let K : ℕ := Nat.find hex_K
  have hK_lt : P < (2 : ℝ) ^ K := Nat.find_spec hex_K
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, pow_zero] at hK_lt
    linarith
  let M : ℕ := K - 1
  have hKM : K = M + 1 := (Nat.sub_add_cancel hK1).symm
  have hM_le : (2 : ℝ) ^ M ≤ P := by
    have hnot : ¬ P < (2 : ℝ) ^ M := Nat.find_min hex_K (by omega : M < K)
    exact not_lt.mp hnot
  have hP_div_ge1 : 1 ≤ P / (2 : ℝ) ^ M :=
    (one_le_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)).mpr hM_le
  have hP_div_lt2 : P / (2 : ℝ) ^ M < 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M), ← pow_succ']
    rw [← hKM]; exact hK_lt
  have hfl_one : ⌊P / (2 : ℝ) ^ M⌋₊ = 1 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by simpa using hP_div_ge1, by push_cast; linarith⟩
  have hIcc_one : Finset.Icc 1 ⌊P / (2 : ℝ) ^ M⌋₊ = {1} := by
    rw [hfl_one]; exact Finset.Icc_self 1
  have hsplit_pt : ∀ α : ℝ,
      ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ≤
        1 + ∑ j ∈ Finset.range M, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ := fun α ↦ by
    rw [realExpSumOn_Ioc_zero_eq_add_dyadic hP_pos.le α M, hIcc_one, Finset.sum_singleton]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
    rw [norm_stdExp]
  let a : ℝ → Fin (M + 1) → ℝ := fun α i ↦
    Fin.cases 1 (fun j ↦ ‖realExpSum θ (P / (2 : ℝ) ^ (j.val + 1)) α‖) i
  have ha_nn : ∀ α (i : Fin (M + 1)), 0 ≤ a α i := fun α i ↦ by
    refine Fin.cases zero_le_one (fun j ↦ norm_nonneg _) i
  have hsum_a : ∀ α : ℝ, ∑ i : Fin (M + 1), a α i =
      1 + ∑ j ∈ Finset.range M, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ := fun α ↦ by
    rw [Fin.sum_univ_succ]
    congr 1
    simp only [a, Fin.cases_succ]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖) M
  have hsum_pow_a : ∀ α : ℝ, ∑ i : Fin (M + 1), a α i ^ (2 * r) =
      1 + ∑ j ∈ Finset.range M, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r) := fun α ↦ by
    rw [Fin.sum_univ_succ]
    congr 1
    · simp [a]
    · simp only [a, Fin.cases_succ]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r))
        M
  have hpt_pow : ∀ α : ℝ,
      ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        ((K : ℝ) ^ (2 * r - 1)) *
          (1 + ∑ j ∈ Finset.range M, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r)) := by
    intro α
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hsplit_pt α).trans_eq (hsum_a α).symm) (2 * r)
    have hrp := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
      (f := a α) h2r_ge1 fun i _ ↦ ha_nn α i
    simp only [Real.rpow_natCast, Finset.card_univ, Fintype.card_fin] at hrp
    have hsub : ((M + 1 : ℕ) : ℝ) ^ (((2 * r : ℕ) : ℝ) - 1) = (K : ℝ) ^ (2 * r - 1) := by
      rw [← hKM, show (((2 * r : ℕ) : ℝ) - 1) = ((2 * r - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub h2r1]; norm_num, Real.rpow_natCast]
    rw [hsub, hsum_pow_a] at hrp
    exact h1.trans hrp
  let Iα : Set ℝ := Set.Icc (-κ) κ
  have hi_lhs : IntegrableOn (fun α : ℝ ↦ ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r)) Iα :=
    ((continuous_realExpSumOn θ (intFinsetIoc 0 P)).norm.pow _).continuousOn.integrableOn_compact
      isCompact_Icc
  have hi_term : ∀ j ∈ Finset.range M,
      IntegrableOn (fun α : ℝ ↦ ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r)) Iα :=
    fun j _ ↦
      ((continuous_realExpSum θ (P / (2 : ℝ) ^ (j + 1))).norm.pow
        _).continuousOn.integrableOn_compact isCompact_Icc
  have hi_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) Iα :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hi_sum : IntegrableOn
      (fun α : ℝ ↦ 1 + ∑ j ∈ Finset.range M, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r))
      Iα :=
    hi_const.add (integrable_finsetSum (Finset.range M) fun j hj ↦ hi_term j hj)
  have hint_mono :
      ∫ α in Iα, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        ((K : ℝ) ^ (2 * r - 1)) *
          ((∫ _α in Iα, (1 : ℝ)) +
            ∑ j ∈ Finset.range M,
              ∫ α in Iα, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r)) := by
    have h1 := setIntegral_mono_on hi_lhs (hi_sum.const_mul ((K : ℝ) ^ (2 * r - 1)))
      measurableSet_Icc fun α _ ↦ hpt_pow α
    rw [integral_const_mul] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [integral_add hi_const (integrable_finsetSum (Finset.range M) fun j hj ↦ hi_term j hj),
      integral_finsetSum _ fun j hj ↦ hi_term j hj]
  have he_pos : 0 < 2 * (r : ℝ) - θ + ε / 2 := by linarith
  have hint_1 : ∫ _α in Iα, (1 : ℝ) ≤ 2 * κ * P ^ (2 * (r : ℝ) - θ + ε / 2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
    have hP_ge1 : 1 ≤ P ^ (2 * (r : ℝ) - θ + ε / 2) := Real.one_le_rpow hP he_pos.le
    nlinarith
  have hint_j : ∀ j ∈ Finset.range M,
      ∫ α in Iα, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r) ≤
        C₀ * κ * P ^ (2 * (r : ℝ) - θ + ε / 2) := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hj1_le_M : j + 1 ≤ M := hj_lt
    have hpow2_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ M :=
      pow_le_pow_right₀ one_le_two hj1_le_M
    have hXj_ge1 : 1 ≤ P / (2 : ℝ) ^ (j + 1) :=
      (one_le_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))).mpr (hpow2_le.trans hM_le)
    have hXj_le_P : P / (2 : ℝ) ^ (j + 1) ≤ P :=
      div_le_self hP_pos.le (one_le_pow₀ one_le_two)
    have hP_pow_le : (P / (2 : ℝ) ^ (j + 1)) ^ (2 * (r : ℝ) - θ + ε / 2) ≤
        P ^ (2 * (r : ℝ) - θ + ε / 2) :=
      Real.rpow_le_rpow (by linarith) hXj_le_P he_pos.le
    calc ∫ α in Iα, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r)
        ≤ C₀ * κ * (P / (2 : ℝ) ^ (j + 1)) ^ (2 * (r : ℝ) - θ + ε / 2) :=
          hbd₀ (P / (2 : ℝ) ^ (j + 1)) κ hXj_ge1 hκ
      _ ≤ C₀ * κ * P ^ (2 * (r : ℝ) - θ + ε / 2) := by gcongr
  have hsum_j :
      (∫ _α in Iα, (1 : ℝ)) +
          ∑ j ∈ Finset.range M, ∫ α in Iα, ‖realExpSum θ (P / (2 : ℝ) ^ (j + 1)) α‖ ^ (2 * r) ≤
        (K : ℝ) * (2 + C₀) * κ * P ^ (2 * (r : ℝ) - θ + ε / 2) := by
    have h1 := add_le_add hint_1 (Finset.sum_le_sum hint_j)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have hK_real : (K : ℝ) = (M : ℝ) + 1 := by rw [hKM]; push_cast; ring
    have hcoef : 2 + (M : ℝ) * C₀ ≤ (K : ℝ) * (2 + C₀) := by
      rw [hK_real]
      have : 0 ≤ (M : ℝ) * 2 + C₀ := by positivity
      linarith
    calc 2 * κ * P ^ (2 * (r : ℝ) - θ + ε / 2) +
          (M : ℝ) * (C₀ * κ * P ^ (2 * (r : ℝ) - θ + ε / 2))
        = (2 + (M : ℝ) * C₀) * (κ * P ^ (2 * (r : ℝ) - θ + ε / 2)) := by ring
      _ ≤ ((K : ℝ) * (2 + C₀)) * (κ * P ^ (2 * (r : ℝ) - θ + ε / 2)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (K : ℝ) * (2 + C₀) * κ * P ^ (2 * (r : ℝ) - θ + ε / 2) := by ring
  have hK_pow_bd : (K : ℝ) ≤ (1 + (Real.log 2 * δ)⁻¹) * P ^ δ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_pow : (M : ℝ) * Real.log 2 ≤ Real.log P := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hM_le
    have hexp_ge : δ * Real.log P ≤ P ^ δ := by
      have h1 := Real.add_one_le_exp (δ * Real.log P)
      have h2 : Real.exp (δ * Real.log P) = P ^ δ := by
        rw [Real.rpow_def_of_pos hP_pos, mul_comm]
      linarith
    have hM_le_log : (M : ℝ) ≤ (Real.log 2 * δ)⁻¹ * P ^ δ := by
      have hpos_ld : 0 < Real.log 2 * δ := mul_pos hlog2 hδ_pos
      calc (M : ℝ) = (Real.log 2 * δ)⁻¹ * (δ * ((M : ℝ) * Real.log 2)) := by
            field_simp [hpos_ld.ne']
        _ ≤ (Real.log 2 * δ)⁻¹ * (δ * Real.log P) := by
            gcongr
        _ ≤ (Real.log 2 * δ)⁻¹ * P ^ δ := by
            gcongr
    have h1_le_Pδ : 1 ≤ P ^ δ := Real.one_le_rpow hP hδ_pos.le
    have hK_real : (K : ℝ) = (M : ℝ) + 1 := by rw [hKM]; push_cast; ring
    rw [hK_real]
    calc (M : ℝ) + 1 ≤ (Real.log 2 * δ)⁻¹ * P ^ δ + 1 * P ^ δ := by linarith
      _ = (1 + (Real.log 2 * δ)⁻¹) * P ^ δ := by ring
  have hCK_bd : (K : ℝ) ^ (2 * r) ≤ C_K * P ^ (ε / 2) := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (K : ℝ)) hK_pow_bd (2 * r)
    rw [mul_pow, ← Real.rpow_natCast (P ^ δ) (2 * r), ← Real.rpow_mul hP_pos.le] at hpow
    have hexp_δ : δ * ((2 * r : ℕ) : ℝ) = ε / 2 := by
      dsimp only [δ]; push_cast
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      field_simp [hr_ne]; ring
    rwa [hexp_δ] at hpow
  calc ∫ α in Iα, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r)
      ≤ ((K : ℝ) ^ (2 * r - 1)) * ((K : ℝ) * (2 + C₀) * κ * P ^ (2 * (r : ℝ) - θ + ε / 2)) :=
        hint_mono.trans (mul_le_mul_of_nonneg_left hsum_j (by positivity))
    _ = ((K : ℝ) ^ (2 * r - 1) * (K : ℝ)) * ((2 + C₀) * κ * P ^ (2 * (r : ℝ) - θ + ε / 2)) := by
        ring
    _ = (K : ℝ) ^ (2 * r) * ((2 + C₀) * κ * P ^ (2 * (r : ℝ) - θ + ε / 2)) := by
        rw [← pow_succ, Nat.sub_add_cancel h2r1]
    _ ≤ (C_K * P ^ (ε / 2)) * ((2 + C₀) * κ * P ^ (2 * (r : ℝ) - θ + ε / 2)) := by gcongr
    _ = (C_K * (2 + C₀)) * κ * (P ^ (ε / 2) * P ^ (2 * (r : ℝ) - θ + ε / 2)) := by ring
    _ = (C_K * (2 + C₀)) * κ * P ^ (2 * (r : ℝ) - θ + ε) := by
        rw [← Real.rpow_add hP_pos, show ε / 2 + (2 * (r : ℝ) - θ + ε / 2) =
          2 * (r : ℝ) - θ + ε by ring]

/-- **Full-prefix general mean value bound**: for any real `θ > 3`, `c > 0`, integer
`3 ≤ n ≤ ⌊θ⌋`, sequence `(m k, k)` of admissible Diophantine pairs (`3 ≤ k ≤ n`) with
`M_n = ∑_{k=3}^n m k`, integer `r` with
`⌈θ * (1 - n⁻¹)⁻¹⌉₊ * (⌈θ * (1 - n⁻¹)⁻¹⌉₊ + 1) + 2 * M_n ≤ 2 * r`, and `ε > 0`,
there exists `C > 0` such that for all `P ≥ 1` and `κ ≥ c`,
$$\int_{-\kappa}^{\kappa} \left|\sum_{1 \le x \le P} e(\alpha x^\theta)\right|^{2r}\,
  \mathrm{d}\alpha \le C \kappa P^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_general_full_of_ge {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {n : ℕ} (hn3 : 3 ≤ n)
    (hnθ : (n : ℝ) ≤ θ) (m : ℕ → ℕ)
    (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k) {r : ℕ}
    (hr : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
        2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε) := by
  have hθ_pos : 0 < θ := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hinv_gt1 : 1 < (1 - (n : ℝ)⁻¹)⁻¹ :=
    (one_lt_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hn_gt1))).mpr
      (sub_lt_self 1 (inv_pos.mpr (by positivity)))
  have hθ_lt_ceil : θ < (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) := by
    have hmul : θ < θ * (1 - (n : ℝ)⁻¹)⁻¹ := lt_mul_of_one_lt_right hθ_pos hinv_gt1
    exact hmul.trans_le (Nat.le_ceil _)
  have h2r_gt_θ : θ < 2 * (r : ℝ) := by
    have h1 : θ < (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) := by nlinarith
    have h2 : 0 ≤ 2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) := by positivity
    linarith
  exact dyadic_full_of_meanValue hθ hc h2r_gt_θ hε
    (meanValue_general_of_ge hθ hc hn3 hnθ m hadm hr (half_pos hε))

/-- **Full-prefix sharper mean value bound**: for any real `θ > 3`, `c > 0`, integer `r` with
`θ ^ 2 + (7 / 3) * θ ^ (3 / 2) + 6 * θ + (20 / 3) * θ ^ (1 / 2) ≤ 2 * r`, and `ε > 0`,
there exists `C > 0` such that for all `P ≥ 1` and `κ ≥ c`,
$$\int_{-\kappa}^{\kappa} \left|\sum_{1 \le x \le P} e(\alpha x^\theta)\right|^{2r}\,
  \mathrm{d}\alpha \le C \kappa P^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_sharp_gt_three_full_of_ge {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (hr : θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ +
      (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε) := by
  have hθ_pos : 0 < θ := by linarith
  have h2r_gt_θ : θ < 2 * (r : ℝ) := by
    have h1 : 0 < (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ + (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) := by
      positivity
    have h2 : θ < θ ^ 2 := by nlinarith
    linarith
  exact dyadic_full_of_meanValue hθ hc h2r_gt_θ hε
    (meanValue_sharp_gt_three_of_ge hθ hc hr (half_pos hε))

/-- **Full-prefix main mean value bound**: for any real `θ > 3`, `c > 0`, integer `r` with
`θ ^ 2 + 9 * θ ^ (3 / 2) ≤ 2 * r`, and `ε > 0`, there exists `C > 0` such that for all `P ≥ 1`
and `κ ≥ c`,
$$\int_{-\kappa}^{\kappa} \left|\sum_{1 \le x \le P} e(\alpha x^\theta)\right|^{2r}\,
  \mathrm{d}\alpha \le C \kappa P^{2r - \theta + \varepsilon}.$$ -/
theorem meanValue_main_full_of_ge {θ c : ℝ} (hθ : 3 < θ) (hc : 0 < c) {r : ℕ}
    (hr : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ 2 * (r : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → c ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε) :=
  meanValue_sharp_gt_three_full_of_ge hθ hc ((sharp_three_le_nine_bound hθ).trans hr) hε

end Papers.arxiv_2608_18356
