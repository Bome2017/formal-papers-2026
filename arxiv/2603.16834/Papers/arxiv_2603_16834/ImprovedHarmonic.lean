module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr phenomenon for analytic and harmonic mappings on shifted disks",
   arXiv:2603.16834 (arXiv:2603.16834v1), https://arxiv.org/abs/2603.16834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_16834.Lemmas

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy

/-!
# Improved Bohr Inequalities for Harmonic Mappings on Shifted Disks

Complete formalization, counterexamples, and sharp upgrades under standard Lean axioms for the
improved harmonic Bohr inequalities on the shifted disks $\Omega_\gamma$ ($\gamma < 1$) from
Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr phenomenon for analytic and harmonic
mappings on shifted disks* (`arXiv:2603.16834v1` / `arXiv:2603.16834`), covering:

1. Area-weight constants (`paperHarmonicAreaConst`, `sharpHarmonicAreaConst`,
   `paperFullHarmonicAreaConst`, `sharpConstDilatationAreaConst`) and strict comparison APIs.
2. Improved harmonic Bohr inequalities with holomorphic subdisk/image area $S_\rho^\gamma(h)$
   up to $\rho_0 = 1/(2k+3)$, refutation of maximality of `paperHarmonicAreaConst k`, and
   sharpness of both $\rho_0$ and `sharpHarmonicAreaConst k` on `shiftedHarmonicExtremal`.
3. Sense-preserving improved harmonic Bohr inequalities ($108/25$ sharp vs $72/25$ paper) up to
   $\rho_0 = 1/5$, refutation of maximality of $72/25$, sharpness of $1/5$, and sharpness of
   $108/25$ via the coupled extremal family $a(\varepsilon) = 1 - \varepsilon$,
   $k(\varepsilon) = 1 - \varepsilon^2$.

## Main declarations

* `Papers.arxiv_2603_16834.paperHarmonicAreaConst`,
  `Papers.arxiv_2603_16834.sharpHarmonicAreaConst`,
  `Papers.arxiv_2603_16834.paperFullHarmonicAreaConst`,
  `Papers.arxiv_2603_16834.sharpConstDilatationAreaConst`.
* `Papers.arxiv_2603_16834.shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one`
  and its image-area / paper-weight / `HasSum` variants,
  `Papers.arxiv_2603_16834.paperHarmonicAreaConst_not_maximal`,
  `Papers.arxiv_2603_16834.exists_shiftedHarmonicExtremal_one_lt_improved_bohr_of_radius_gt`,
  `Papers.arxiv_2603_16834.exists_shiftedHarmonicExtremal_one_lt_of_gt_sharpHarmonicAreaConst`.
* `Papers.arxiv_2603_16834.shiftedMajorant_sensePreserving_add_108_div_25_subdiskArea_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_sensePreserving_add_72_div_25_subdiskArea_le_one`,
  `Papers.arxiv_2603_16834.seventy_two_div_25_not_maximal`,
  `Papers.arxiv_2603_16834.exists_sensePreserving_one_lt_of_radius_gt_one_fifth`,
  `Papers.arxiv_2603_16834.exists_sensePreserving_one_lt_of_gt_108_div_25`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex`:

* `\label{th2}` (lines 219–223, proof lines 316–372): Section 2 declarations on improved harmonic
  Bohr inequalities with $S_\rho^\gamma(h)$.
* Second unlabelled `\begin{cor}` in Section 2 (lines 225–229): Section 3 declarations on
  sense-preserving improved harmonic Bohr inequalities with $S_\rho^\gamma(h)$.

## Formalization Notes

* **Non-maximality of area weights in `\label{th2}` and its sense-preserving corollary (`v1`)**:
  In `\label{th2}` (lines 219–223) and the ensuing corollary (lines 225–229), the inequalities hold
  with $2(k+2)^2(k+1)^2/(2k+3)^2$ and $72/25$, respectively, and the radii $1/(2k+3)$ and $1/5$ are
  best possible. Using the two-regime Kayumov–Ponnusamy tail bound rather than Wiener's geometric
  series bound at $\rho_0 = 1/(2k+3)$ upgrades the universal constant to
  $2(k+1)(k+2)^3/(2k+3)^2$ (and $108/25$ in the sense-preserving limit $k \to 1^-$), which is
  strictly larger for all $k \ge 0$ and is best possible on `shiftedHarmonicExtremal`.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### 1. Area-Weight Constants and Strict Comparison APIs -/

section AreaWeightConstants

/-- Holomorphic-part subdisk area weight $2(k+2)^2(k+1)^2 / (2k+3)^2$ from the paper's improved
harmonic Bohr inequality. -/
noncomputable def paperHarmonicAreaConst (k : ℝ) : ℝ :=
  2 * (k + 2) ^ 2 * (k + 1) ^ 2 / (2 * k + 3) ^ 2

/-- Definitional formula for `paperHarmonicAreaConst`. -/
theorem paperHarmonicAreaConst_def (k : ℝ) :
    paperHarmonicAreaConst k = 2 * (k + 2) ^ 2 * (k + 1) ^ 2 / (2 * k + 3) ^ 2 := rfl

/-- Equivalent unfactored form $(2k+4)^2(2k+2)^2 / (8(2k+3)^2)$ of `paperHarmonicAreaConst`. -/
theorem paperHarmonicAreaConst_eq_eight_div (k : ℝ) :
    paperHarmonicAreaConst k = (2 * k + 4) ^ 2 * (2 * k + 2) ^ 2 / (8 * (2 * k + 3) ^ 2) := by
  rw [paperHarmonicAreaConst_def]
  rcases eq_or_ne ((2 * k + 3) ^ 2) 0 with h0 | hne
  · simp [h0]
  · rw [div_eq_div_iff hne (mul_ne_zero (by norm_num) hne)]
    ring

/-- At $k = 0$, `paperHarmonicAreaConst 0 = 8 / 9`. -/
theorem paperHarmonicAreaConst_zero : paperHarmonicAreaConst 0 = 8 / 9 := by
  norm_num [paperHarmonicAreaConst]

/-- At $k = 1$, `paperHarmonicAreaConst 1 = 72 / 25`. -/
theorem paperHarmonicAreaConst_one : paperHarmonicAreaConst 1 = 72 / 25 := by
  norm_num [paperHarmonicAreaConst]

/-- For $k \ge 0$, `paperHarmonicAreaConst k` is strictly positive. -/
theorem paperHarmonicAreaConst_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < paperHarmonicAreaConst k := by
  rw [paperHarmonicAreaConst_def]
  positivity

/-- For $k \ge 0$, `paperHarmonicAreaConst k` is nonnegative. -/
theorem paperHarmonicAreaConst_nonneg {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ paperHarmonicAreaConst k :=
  (paperHarmonicAreaConst_pos hk).le

/-- Sharp holomorphic-part subdisk area weight $2(k+1)(k+2)^3 / (2k+3)^2$ for the improved
harmonic Bohr inequality. -/
noncomputable def sharpHarmonicAreaConst (k : ℝ) : ℝ :=
  2 * (k + 1) * (k + 2) ^ 3 / (2 * k + 3) ^ 2

/-- Definitional formula for `sharpHarmonicAreaConst`. -/
theorem sharpHarmonicAreaConst_def (k : ℝ) :
    sharpHarmonicAreaConst k = 2 * (k + 1) * (k + 2) ^ 3 / (2 * k + 3) ^ 2 := rfl

/-- At $k = 0$, `sharpHarmonicAreaConst 0 = 16 / 9`, recovering the sharp Kayumov–Ponnusamy
holomorphic subdisk-area weight. -/
theorem sharpHarmonicAreaConst_zero : sharpHarmonicAreaConst 0 = 16 / 9 := by
  norm_num [sharpHarmonicAreaConst]

/-- At $k = 1$, `sharpHarmonicAreaConst 1 = 108 / 25`, giving the sharp sense-preserving
holomorphic subdisk-area weight. -/
theorem sharpHarmonicAreaConst_one : sharpHarmonicAreaConst 1 = 108 / 25 := by
  norm_num [sharpHarmonicAreaConst]

/-- For $k \ge 0$, `sharpHarmonicAreaConst k` is strictly positive. -/
theorem sharpHarmonicAreaConst_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < sharpHarmonicAreaConst k := by
  rw [sharpHarmonicAreaConst_def]
  positivity

/-- For $k \ge 0$, `sharpHarmonicAreaConst k` is nonnegative. -/
theorem sharpHarmonicAreaConst_nonneg {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ sharpHarmonicAreaConst k :=
  (sharpHarmonicAreaConst_pos hk).le

/-- Exact algebraic gap `sharpHarmonicAreaConst k - paperHarmonicAreaConst k =
2(k+1)(k+2)^2 / (2k+3)^2`. -/
theorem sharpHarmonicAreaConst_sub_paperHarmonicAreaConst (k : ℝ) :
    sharpHarmonicAreaConst k - paperHarmonicAreaConst k =
      2 * (k + 1) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 := by
  rw [sharpHarmonicAreaConst_def, paperHarmonicAreaConst_def, ← sub_div]
  congr 1
  ring

/-- For every $k \ge 0$, `paperHarmonicAreaConst k` is strictly smaller than
`sharpHarmonicAreaConst k`. -/
theorem paperHarmonicAreaConst_lt_sharpHarmonicAreaConst {k : ℝ} (hk : 0 ≤ k) :
    paperHarmonicAreaConst k < sharpHarmonicAreaConst k := by
  have hdiff : 0 < sharpHarmonicAreaConst k - paperHarmonicAreaConst k := by
    rw [sharpHarmonicAreaConst_sub_paperHarmonicAreaConst]
    positivity
  linarith

/-- Weak comparison `paperHarmonicAreaConst k ≤ sharpHarmonicAreaConst k` for $k \ge 0$. -/
theorem paperHarmonicAreaConst_le_sharpHarmonicAreaConst {k : ℝ} (hk : 0 ≤ k) :
    paperHarmonicAreaConst k ≤ sharpHarmonicAreaConst k :=
  (paperHarmonicAreaConst_lt_sharpHarmonicAreaConst hk).le

/-- Full-harmonic area weight $2(k+2)^2(k+1) / ((1-k)(2k+3)^2)$ stated in the paper's full-area
harmonic Bohr inequality. -/
noncomputable def paperFullHarmonicAreaConst (k : ℝ) : ℝ :=
  2 * (k + 2) ^ 2 * (k + 1) / ((1 - k) * (2 * k + 3) ^ 2)

/-- Definitional formula for `paperFullHarmonicAreaConst`. -/
theorem paperFullHarmonicAreaConst_def (k : ℝ) :
    paperFullHarmonicAreaConst k =
      2 * (k + 2) ^ 2 * (k + 1) / ((1 - k) * (2 * k + 3) ^ 2) := rfl

/-- At $k = 0$, `paperFullHarmonicAreaConst 0 = 8 / 9`. -/
theorem paperFullHarmonicAreaConst_zero : paperFullHarmonicAreaConst 0 = 8 / 9 := by
  norm_num [paperFullHarmonicAreaConst]

/-- For $k \in [0, 1)$, `paperFullHarmonicAreaConst k` is strictly positive. -/
theorem paperFullHarmonicAreaConst_pos {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    0 < paperFullHarmonicAreaConst k := by
  have h0 : 0 ≤ k := hk.1
  have h1 : 0 < 1 - k := sub_pos.mpr hk.2
  rw [paperFullHarmonicAreaConst_def]
  positivity

/-- For $k \in [0, 1)$, `paperFullHarmonicAreaConst k` is nonnegative. -/
theorem paperFullHarmonicAreaConst_nonneg {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ paperFullHarmonicAreaConst k :=
  (paperFullHarmonicAreaConst_pos hk).le

/-- Constant-dilatation cancellation `paperFullHarmonicAreaConst k * (1 - k ^ 2) =
paperHarmonicAreaConst k` for $k \ne 1$. -/
theorem paperFullHarmonicAreaConst_mul_one_sub_sq {k : ℝ} (hk : k ≠ 1) :
    paperFullHarmonicAreaConst k * (1 - k ^ 2) = paperHarmonicAreaConst k := by
  have h1mk : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  rw [paperFullHarmonicAreaConst_def, paperHarmonicAreaConst_def]
  rcases eq_or_ne (2 * k + 3) 0 with h0 | hne
  · simp [h0]
  · field_simp [h1mk, hne]
    ring

/-- Sharp constant-dilatation full-harmonic area weight $2(k+2)^3 / ((1-k)(2k+3)^2)$ for
harmonic mappings satisfying $|g'(z)| = k |h'(z)|$. -/
noncomputable def sharpConstDilatationAreaConst (k : ℝ) : ℝ :=
  2 * (k + 2) ^ 3 / ((1 - k) * (2 * k + 3) ^ 2)

/-- Definitional formula for `sharpConstDilatationAreaConst`. -/
theorem sharpConstDilatationAreaConst_def (k : ℝ) :
    sharpConstDilatationAreaConst k =
      2 * (k + 2) ^ 3 / ((1 - k) * (2 * k + 3) ^ 2) := rfl

/-- At $k = 0$, `sharpConstDilatationAreaConst 0 = 16 / 9`. -/
theorem sharpConstDilatationAreaConst_zero : sharpConstDilatationAreaConst 0 = 16 / 9 := by
  norm_num [sharpConstDilatationAreaConst]

/-- For $k \in [0, 1)$, `sharpConstDilatationAreaConst k` is strictly positive. -/
theorem sharpConstDilatationAreaConst_pos {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    0 < sharpConstDilatationAreaConst k := by
  have h0 : 0 ≤ k := hk.1
  have h1 : 0 < 1 - k := sub_pos.mpr hk.2
  rw [sharpConstDilatationAreaConst_def]
  positivity

/-- For $k \in [0, 1)$, `sharpConstDilatationAreaConst k` is nonnegative. -/
theorem sharpConstDilatationAreaConst_nonneg {k : ℝ} (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ sharpConstDilatationAreaConst k :=
  (sharpConstDilatationAreaConst_pos hk).le

/-- Constant-dilatation cancellation `sharpConstDilatationAreaConst k * (1 - k ^ 2) =
sharpHarmonicAreaConst k` for $k \ne 1$. -/
theorem sharpConstDilatationAreaConst_mul_one_sub_sq {k : ℝ} (hk : k ≠ 1) :
    sharpConstDilatationAreaConst k * (1 - k ^ 2) = sharpHarmonicAreaConst k := by
  have h1mk : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  rw [sharpConstDilatationAreaConst_def, sharpHarmonicAreaConst_def]
  rcases eq_or_ne (2 * k + 3) 0 with h0 | hne
  · simp [h0]
  · field_simp [h1mk, hne]
    ring

/-- Exact algebraic gap `sharpConstDilatationAreaConst k - paperFullHarmonicAreaConst k =
2(k+2)^2 / ((1-k)(2k+3)^2)`. -/
theorem sharpConstDilatationAreaConst_sub_paperFullHarmonicAreaConst (k : ℝ) :
    sharpConstDilatationAreaConst k - paperFullHarmonicAreaConst k =
      2 * (k + 2) ^ 2 / ((1 - k) * (2 * k + 3) ^ 2) := by
  rw [sharpConstDilatationAreaConst_def, paperFullHarmonicAreaConst_def, ← sub_div]
  congr 1
  ring

/-- For every $k \in [0, 1)$, `paperFullHarmonicAreaConst k` is strictly smaller than
`sharpConstDilatationAreaConst k`. -/
theorem paperFullHarmonicAreaConst_lt_sharpConstDilatationAreaConst {k : ℝ}
    (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    paperFullHarmonicAreaConst k < sharpConstDilatationAreaConst k := by
  have h0 : 0 ≤ k := hk.1
  have h1 : 0 < 1 - k := sub_pos.mpr hk.2
  have hdiff : 0 < sharpConstDilatationAreaConst k - paperFullHarmonicAreaConst k := by
    rw [sharpConstDilatationAreaConst_sub_paperFullHarmonicAreaConst]
    positivity
  linarith

/-- Weak comparison `paperFullHarmonicAreaConst k ≤ sharpConstDilatationAreaConst k` for
$k \in [0, 1)$. -/
theorem paperFullHarmonicAreaConst_le_sharpConstDilatationAreaConst {k : ℝ}
    (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    paperFullHarmonicAreaConst k ≤ sharpConstDilatationAreaConst k :=
  (paperFullHarmonicAreaConst_lt_sharpConstDilatationAreaConst hk).le

end AreaWeightConstants

/-! ### 2. Improved Harmonic Bohr Inequality with $S_\rho^\gamma(h)$ -/

section ImprovedHarmonicHolomorphicArea

private lemma one_div_two_mul_add_three_pos {k : ℝ} (hk : 0 ≤ k) :
    0 < 1 / (2 * k + 3) := by positivity

private lemma one_div_two_mul_add_three_le_third {k : ℝ} (hk : 0 ≤ k) :
    1 / (2 * k + 3) ≤ 1 / 3 :=
  div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)

private lemma one_div_two_mul_add_three_lt_one {k : ℝ} (hk : 0 ≤ k) :
    1 / (2 * k + 3) < 1 :=
  (one_div_two_mul_add_three_le_third hk).trans_lt (by norm_num)

private lemma summable_norm_shiftedTaylorCoeff_succ_mul_pow {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) :=
  (summable_nat_add_iff 1).mpr (summable_shiftedMajorant hγ hf hρ0 hρ1)

private lemma tsum_norm_shiftedTaylorCoeff_succ_mono {γ ρ₁ ρ₂ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ < 1) :
    (∑' n : ℕ, (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ₁ ^ (n + 1)) ≤
      ∑' n : ℕ, (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ₂ ^ (n + 1) :=
  (summable_norm_shiftedTaylorCoeff_succ_mul_pow hγ hf hρ₁ (hρ₁₂.trans_lt hρ₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ hρ₁₂ _) (by positivity))
    (summable_norm_shiftedTaylorCoeff_succ_mul_pow hγ hf (hρ₁.trans hρ₁₂) hρ₂)

private lemma shiftedMajorant_mono {γ ρ₁ ρ₂ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ < 1) :
    shiftedMajorant γ f ρ₁ ≤ shiftedMajorant γ f ρ₂ := by
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf,
    shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf]
  exact Complex.bohrMajorant_mono
    (hf.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ))
    hρ₁ hρ₁₂ hρ₂

private lemma shiftedSubdiskArea_holomorphic_mono {γ ρ₁ ρ₂ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    shiftedSubdiskArea γ h ρ₁ ≤ shiftedSubdiskArea γ h ρ₂ := by
  rw [shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh (hρ₁₂.trans hρ₂.le),
    shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh hρ₂.le]
  exact Complex.discSubdiskArea_mono
    (hh.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ))
    hρ₁₂ hρ₂

private lemma sharpHarmonicAreaConst_mul_shiftedSubdiskArea_div_pi_le {γ k : ℝ} (hγ : γ < 1)
    (hk : 0 ≤ k) {h : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) :
    sharpHarmonicAreaConst k *
        (shiftedSubdiskArea γ h (1 / (2 * k + 3)) / Real.pi) ≤
      (1 - ‖h (shiftedCenter γ)‖ ^ 2) ^ 2 * (k + 2) / (8 * (k + 1)) := by
  set ρ₀ : ℝ := 1 / (2 * k + 3)
  have hρ₀0 : 0 ≤ ρ₀ := (one_div_two_mul_add_three_pos hk).le
  have hρ₀1 : ρ₀ < 1 := one_div_two_mul_add_three_lt_one hk
  have hcomp : Complex.IsBoundedByOneOnDisc (h ∘ fromUnitDisk γ) :=
    (isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hh
  have harea := hcomp.discSubdiskArea_div_pi_le hρ₀0 hρ₀1
  have hcenter : (h ∘ fromUnitDisk γ) 0 = h (shiftedCenter γ) := by
    change h (fromUnitDisk γ 0) = h (shiftedCenter γ)
    rw [fromUnitDisk_zero_right]
  rw [← shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh.differentiableOn hρ₀1.le,
    hcenter] at harea
  have hden_eq : (1 - ρ₀ ^ 2) = 4 * (k + 1) * (k + 2) / (2 * k + 3) ^ 2 := by
    dsimp only [ρ₀]
    field_simp [show 2 * k + 3 ≠ 0 by linarith]
    ring
  have hratio : ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2 =
      (2 * k + 3) ^ 2 / (16 * (k + 1) ^ 2 * (k + 2) ^ 2) := by
    rw [hden_eq]
    dsimp only [ρ₀]
    have h1 : 2 * k + 3 ≠ 0 := by linarith
    have h2 : k + 1 ≠ 0 := by linarith
    have h3 : k + 2 ≠ 0 := by linarith
    field_simp [h1, h2, h3]
    ring
  have hbound : shiftedSubdiskArea γ h ρ₀ / Real.pi ≤
      (1 - ‖h (shiftedCenter γ)‖ ^ 2) ^ 2 * (2 * k + 3) ^ 2 /
        (16 * (k + 1) ^ 2 * (k + 2) ^ 2) := by
    refine harea.trans_eq ?_
    rw [mul_div_assoc, hratio]
    ring
  refine (mul_le_mul_of_nonneg_left hbound (sharpHarmonicAreaConst_nonneg hk)).trans_eq ?_
  rw [sharpHarmonicAreaConst_def]
  have h1 : 2 * k + 3 ≠ 0 := by linarith
  have h2 : k + 1 ≠ 0 := by linarith
  have h3 : k + 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- **Sharp improved harmonic Bohr inequality with holomorphic subdisk area $S_\rho^\gamma(h)$**:
for $\gamma < 1$, $k \ge 0$, $h \in \mathcal{B}(\Omega_\gamma)$, $g$ analytic on $\Omega_\gamma$
with $|g'(z)| \le k |h'(z)|$ on $\Omega_\gamma$, and $0 \le \rho \le 1 / (2k + 3)$,
$$M_h^\gamma(\rho) + \sum_{n=1}^\infty \frac{|b_n|}{(1 - \gamma)^n} \rho^n +
  \frac{2(k+1)(k+2)^3}{(2k+3)^2} \frac{S_\rho^\gamma(h)}{\pi} \le 1.$$ -/
theorem shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  set ρ₀ : ℝ := 1 / (2 * k + 3)
  have hρ₀_pos : 0 < ρ₀ := one_div_two_mul_add_three_pos hk
  have hρ₀_lt : ρ₀ < 1 := one_div_two_mul_add_three_lt_one hk
  have hmono1 : shiftedMajorant γ h ρ ≤ shiftedMajorant γ h ρ₀ :=
    shiftedMajorant_mono hγ hh.differentiableOn hρ0 hρk hρ₀_lt
  have hmono2 :
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤
        ∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ₀ ^ (n + 1) :=
    tsum_norm_shiftedTaylorCoeff_succ_mono hγ hg hρ0 hρk hρ₀_lt
  have hmono3 : sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ₀ / Real.pi) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (shiftedSubdiskArea_holomorphic_mono hγ hh.differentiableOn hρk hρ₀_lt) Real.pi_pos.le)
      (sharpHarmonicAreaConst_nonneg hk)
  have hmono_all : shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      shiftedMajorant γ h ρ₀ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ₀ ^ (n + 1)) +
        sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ₀ / Real.pi) := by
    linarith
  refine hmono_all.trans ?_
  rw [shiftedMajorant_eq_norm_center_add_tsum hγ hh.differentiableOn hρ₀_pos.le hρ₀_lt]
  set a : ℝ := ‖h (shiftedCenter γ)‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := hh.norm_le_one (shiftedCenter_mem_shiftedDisk hγ)
  have harea := sharpHarmonicAreaConst_mul_shiftedSubdiskArea_div_pi_le hγ hk hh
  rcases le_or_gt ρ₀ a with hρa | haρ
  · have hh_tail := tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_of_le_norm_center
      hγ hh hρ₀_pos.le hρ₀_lt hρa
    have hg_tail := tsum_norm_shiftedTaylorCoeff_succ_le_of_le_norm_center
      hγ hh hg hk hdil hρ₀_pos.le hρ₀_lt hρa
    have hden_pos : 0 < 2 * k + 3 - a := by linarith
    have h1_pos : 0 < k + 1 := by linarith
    have hmaj_eq : a + ρ₀ * (1 - a ^ 2) / (1 - ρ₀ * a) +
        k * ρ₀ * (1 - a ^ 2) / (1 - ρ₀ * a) =
        1 - (k + 2) * (1 - a) ^ 2 / (2 * k + 3 - a) := by
      dsimp only [ρ₀]
      have h1 : 2 * k + 3 ≠ 0 := by linarith
      have h2 : 1 - 1 / (2 * k + 3) * a ≠ 0 := by
        have hlt : 1 / (2 * k + 3) * a < 1 := by nlinarith [hρ₀_lt]
        linarith
      field_simp [h1, h2, hden_pos.ne']
      ring
    have hrem : (1 - a ^ 2) ^ 2 * (k + 2) / (8 * (k + 1)) -
        (k + 2) * (1 - a) ^ 2 / (2 * k + 3 - a) =
        -((k + 2) * (1 - a) ^ 2 * ((1 - a) * (2 * k * (3 + a) + 5 - a ^ 2)) /
          (8 * (k + 1) * (2 * k + 3 - a))) := by
      have hsub1 : (1 - a ^ 2) ^ 2 = (1 - a) ^ 2 * (1 + a) ^ 2 := by ring
      rw [hsub1, div_sub_div _ _ (by positivity) hden_pos.ne', ← neg_div]
      refine congrArg₂ (· / ·) (by ring) (by ring)
    have hpoly : 0 ≤ (1 - a) * (2 * k * (3 + a) + 5 - a ^ 2) := by
      have ha_sq : a ^ 2 ≤ 1 := by nlinarith
      have h2k : 0 ≤ 2 * k * (3 + a) := by positivity
      exact mul_nonneg (sub_nonneg.mpr ha1) (by linarith)
    have hnonneg : 0 ≤ (k + 2) * (1 - a) ^ 2 * ((1 - a) * (2 * k * (3 + a) + 5 - a ^ 2)) /
        (8 * (k + 1) * (2 * k + 3 - a)) := by
      positivity
    linarith
  · have hh_tail := tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_wiener
      hγ hh hρ₀_pos.le hρ₀_lt
    have hg_tail := tsum_norm_shiftedTaylorCoeff_succ_le_wiener
      hγ hh hg hk hdil hρ₀_pos.le hρ₀_lt
    have hden_eq : 1 - ρ₀ = 2 * (k + 1) / (2 * k + 3) := by
      dsimp only [ρ₀]
      field_simp [show 2 * k + 3 ≠ 0 by linarith]
      ring
    have hsum_tail : (1 - a ^ 2) * ρ₀ / (1 - ρ₀) + k * (1 - a ^ 2) * ρ₀ / (1 - ρ₀) =
        (1 - a ^ 2) / 2 := by
      rw [hden_eq]
      dsimp only [ρ₀]
      have h1 : 2 * k + 3 ≠ 0 := by linarith
      have h2 : k + 1 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    have hwt : (k + 2) / (8 * (k + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have harea_quarter : (1 - a ^ 2) ^ 2 * (k + 2) / (8 * (k + 1)) ≤ (1 - a ^ 2) ^ 2 / 4 := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hwt (sq_nonneg _)).trans_eq (by ring)
    have ha_third : a < 1 / 3 := haρ.trans_le (one_div_two_mul_add_three_le_third hk)
    have hquad : a - a ^ 2 ≤ 2 / 9 := by
      nlinarith [show 2 / 9 - (a - a ^ 2) = (1 / 3 - a) * (2 / 3 - a) by ring]
    have ha4 : a ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 ha_third.le 4
    have hid : a + (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 4 =
        3 / 4 + (a - a ^ 2) + a ^ 4 / 4 := by ring
    linarith

/-- Geometric Lebesgue image-area version of the sharp improved harmonic Bohr inequality with
$S_\rho^\gamma(h)$ on `0 ≤ ρ ≤ 1 / (2k + 3)`. -/
theorem shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_imageArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk)
  have himg := shiftedImageArea_holomorphic_le_shiftedSubdiskArea hγ hh.differentiableOn hρ1
  have harea_le : sharpHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi) ≤
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right himg Real.pi_pos.le)
      (sharpHarmonicAreaConst_nonneg hk)
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi)).trans
    (shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Paper's improved harmonic Bohr inequality with `paperHarmonicAreaConst k` and
`shiftedSubdiskArea γ h ρ`. -/
theorem shiftedMajorant_harmonic_add_paperHarmonicAreaConst_subdiskArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have hρ1 : ρ < 1 := hρk.trans_lt (one_div_two_mul_add_three_lt_one hk)
  have harea_nn : 0 ≤ shiftedSubdiskArea γ h ρ / Real.pi :=
    div_nonneg (shiftedSubdiskArea_holomorphic_nonneg hγ hh.differentiableOn hρ1.le)
      Real.pi_pos.le
  have hwt := mul_le_mul_of_nonneg_right (paperHarmonicAreaConst_le_sharpHarmonicAreaConst hk)
    harea_nn
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi)).trans
    (shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Paper's improved harmonic Bohr inequality with `paperHarmonicAreaConst k` and
`shiftedImageArea γ h ρ`. -/
theorem shiftedMajorant_harmonic_add_paperHarmonicAreaConst_imageArea_le_one {γ k ρ : ℝ}
    (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have harea_nn : 0 ≤ shiftedImageArea γ h ρ / Real.pi :=
    div_nonneg (shiftedImageArea_nonneg γ h ρ) Real.pi_pos.le
  have hwt := mul_le_mul_of_nonneg_right (paperHarmonicAreaConst_le_sharpHarmonicAreaConst hk)
    harea_nn
  exact (by linarith : _ ≤ shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      sharpHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi)).trans
    (shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_imageArea_le_one
      hγ hk hh hg hdil hρ0 hρk)

/-- Explicit `HasSum` sharp improved harmonic Bohr inequality with `shiftedSubdiskArea γ h ρ`. -/
theorem sharp_improved_harmonic_bohr_subdiskArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
    hγ hk.1 hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` sharp improved harmonic Bohr inequality with `shiftedImageArea γ h ρ`. -/
theorem sharp_improved_harmonic_bohr_imageArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        sharpHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_imageArea_le_one
    hγ hk.1 hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` paper improved harmonic Bohr inequality with `paperHarmonicAreaConst k` and
`shiftedSubdiskArea γ h ρ`. -/
theorem improved_harmonic_bohr_subdiskArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperHarmonicAreaConst k * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_harmonic_add_paperHarmonicAreaConst_subdiskArea_le_one
    hγ hk.1 hh hg_diff hdil hρ0 hρk

/-- Explicit `HasSum` paper improved harmonic Bohr inequality with `paperHarmonicAreaConst k` and
`shiftedImageArea γ h ρ`. -/
theorem improved_harmonic_bohr_imageArea_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_harmonic_add_paperHarmonicAreaConst_imageArea_le_one
    hγ hk.1 hh hg_diff hdil hρ0 hρk

/-- Refutation of maximality of `paperHarmonicAreaConst k`: for every $k \ge 0$, there is a
strictly larger constant $C$ (`sharpHarmonicAreaConst k`) for which the universal improved
harmonic Bohr inequality holds across all $\gamma < 1$ and all $h, g$ up to
$\rho = 1 / (2k + 3)$. -/
theorem paperHarmonicAreaConst_not_maximal {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ, paperHarmonicAreaConst k < C ∧
      ∀ {γ : ℝ}, γ < 1 → ∀ (h g : ℂ → ℂ),
        IsBoundedAnalyticOn (shiftedDisk γ) h →
        DifferentiableOn ℂ g (shiftedDisk γ) →
        (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖) →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / (2 * k + 3) →
          shiftedMajorant γ h ρ +
              (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
              C * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
            1 :=
  ⟨sharpHarmonicAreaConst k, paperHarmonicAreaConst_lt_sharpHarmonicAreaConst hk,
    fun hγ _ _ hh hg hdil _ hρ0 hρk ↦
      shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
        hγ hk hh hg hdil hρ0 hρk⟩

private lemma exists_shiftedHarmonicExtremal_with_holomorphicArea_gt_one {γ a k ρ lam : ℝ}
    (hγ : γ < 1) (ha_mem : a ∈ Set.Ioo (0 : ℝ) 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρ1 : ρ < 1)
    (hsub : 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
      (∑' n : ℕ,
        (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
          (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      lam * (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi)) :
    (let h := shiftedMoebiusExtremal γ a
    let g := shiftedHarmonicCoAnalytic γ a k
    let f := shiftedHarmonicExtremal γ a k
    IsBoundedAnalyticOn (shiftedDisk γ) h ∧
    InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
    Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
    Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
    Set.InjOn f (shiftedDisk γ) ∧
    (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
    (1 < shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      lam * (shiftedSubdiskArea γ h ρ / Real.pi)) ∧
    (1 < shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      lam * (shiftedImageArea γ h ρ / Real.pi))) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha_mem.1.le]; exact ha_mem.2
  have hh_bd := isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha_abs
  have himg_eq : shiftedImageArea γ (shiftedMoebiusExtremal γ a) ρ =
      shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ :=
    shiftedImageArea_holomorphic_eq_shiftedSubdiskArea_of_injOn hγ hh_bd.differentiableOn hρ1
      ((injOn_shiftedMoebiusExtremal hγ ha_abs).mono
        (shiftedSubdisk_subset_shiftedDisk hγ hρ1.le))
  exact ⟨hh_bd, harmonicOnNhd_shiftedHarmonicExtremal hγ ha_abs k,
    isSensePreservingOn_shiftedHarmonicExtremal hγ ha_abs hk,
    isQuasiregularHarmonicOn_shiftedHarmonicExtremal hγ ha_abs hk,
    injOn_shiftedHarmonicExtremal hγ ha_abs hk,
    fun z _ ↦ norm_deriv_shiftedHarmonicCoAnalytic_eq hk.1 γ a z, hsub, by rwa [himg_eq]⟩

private lemma exists_lt_one_near_one_of_continuousAt_one {P : ℝ → Prop} {G : ℝ → ℝ}
    (hG : ContinuousAt G 1) (hpos : 0 < G 1)
    (hP : ∀ a : ℝ, 0 < a → a < 1 → 0 < G a → P a) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, P a := by
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, ha2⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hG.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hpos))
  exact ⟨a, ⟨ha0, ha1⟩, hP a ha0 ha1 ha2⟩

private lemma tsum_succ_shiftedHarmonicCoAnalytic_eq_majorant {γ a k ρ : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hk : 0 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ,
        (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
          (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) =
      k * (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hg_diff := (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha_abs k).differentiableOn
  have hzero := shiftedMajorant_eq_norm_center_add_tsum hγ hg_diff hρ0 hρ1
  rw [shiftedHarmonicCoAnalytic_shiftedCenter hγ.ne, norm_zero, zero_add,
    shiftedMajorant_shiftedHarmonicCoAnalytic hγ ha hk hρ0 hρ1] at hzero
  exact hzero.symm

private lemma shiftedHarmonicExtremal_maj_sum_gt_one_of_radius_gt {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρk : 1 / (2 * k + 3) < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
        (∑' n : ℕ,
          (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
            (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) := by
  have hρ0 : 0 < ρ := (one_div_two_mul_add_three_pos hk.1).trans hρk
  have hmul : 1 < (2 * k + 3) * ρ := by
    have hlt := (one_div_lt (by linarith [hk.1]) hρ0).mp hρk
    calc
      1 = (1 / ρ) * ρ := (one_div_mul_cancel hρ0.ne').symm
      _ < (2 * k + 3) * ρ := mul_lt_mul_of_pos_right hlt hρ0
  let H : ℝ → ℝ := fun a ↦ ((1 + a) * (1 + k) * ρ - (1 - a * ρ)) / (1 - a * ρ)
  have hden1 : 1 - (1 : ℝ) * ρ ≠ 0 := by linarith
  have hH_cont : ContinuousAt H 1 :=
    (((((continuous_const.add continuous_id).mul continuous_const).mul continuous_const).sub
      (continuous_const.sub (continuous_id.mul continuous_const))).continuousAt).div
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt hden1
  have hH1 : 0 < H 1 := by
    dsimp only [H]
    refine div_pos ?_ (by linarith)
    linarith
  obtain ⟨a, ha_mem, hHa⟩ :=
    exists_lt_one_near_one_of_continuousAt_one hH_cont hH1 fun _ _ _ hHa ↦ hHa
  refine ⟨a, ha_mem, ?_⟩
  rw [shiftedMajorant_shiftedMoebiusExtremal hγ ⟨ha_mem.1.le, ha_mem.2⟩ hρ0.le hρ1,
    tsum_succ_shiftedHarmonicCoAnalytic_eq_majorant hγ ⟨ha_mem.1.le, ha_mem.2⟩ hk.1
      hρ0.le hρ1]
  have hden : 0 < 1 - a * ρ := by nlinarith [ha_mem.1, ha_mem.2, hρ0, hρ1]
  have hdiff : a + (1 - a ^ 2) * ρ / (1 - a * ρ) + k * (1 - a ^ 2) * ρ / (1 - a * ρ) - 1 =
      (1 - a) * H a := by
    dsimp only [H]
    field_simp [hden.ne']
    ring
  have hmul_pos := mul_pos (sub_pos.mpr ha_mem.2) hHa
  linarith

/-- Sharpness of the radius `1 / (2 * k + 3)` for the improved harmonic Bohr inequality on
`shiftedDisk γ`: for every $\gamma < 1$, $k \in [0, 1)$, and $\rho \in (1/(2k+3), 1)$, there is
an extremal univalent quasiregular harmonic mapping `shiftedHarmonicExtremal γ a k` whose majorant
sum (and hence its sum with `paperHarmonicAreaConst k` or `sharpHarmonicAreaConst k`, using either
`shiftedSubdiskArea` or `shiftedImageArea`) strictly exceeds $1$. -/
theorem exists_shiftedHarmonicExtremal_one_lt_improved_bohr_of_radius_gt {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρk : 1 / (2 * k + 3) < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      (let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      let f := shiftedHarmonicExtremal γ a k
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      1 < shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        paperHarmonicAreaConst k * (shiftedImageArea γ h ρ / Real.pi)) := by
  obtain ⟨a, ha_mem, hmaj⟩ :=
    shiftedHarmonicExtremal_maj_sum_gt_one_of_radius_gt hγ hk hρk hρ1
  have hsub_nn : 0 ≤ paperHarmonicAreaConst k *
      (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi) :=
    mul_nonneg (paperHarmonicAreaConst_nonneg hk.1)
      (div_nonneg (shiftedSubdiskArea_holomorphic_nonneg hγ
        (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ
          (by rw [abs_of_nonneg ha_mem.1.le]; exact ha_mem.2)).differentiableOn hρ1.le)
        Real.pi_pos.le)
  have hgt : 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
        (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      paperHarmonicAreaConst k *
        (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi) := by
    linarith
  have hw := exists_shiftedHarmonicExtremal_with_holomorphicArea_gt_one hγ ha_mem hk hρ1 hgt
  exact ⟨a, ha_mem, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2⟩

private lemma improved_harmonic_bohr_extremal_excess {γ a k lam : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hk : 0 ≤ k) :
    shiftedMajorant γ (shiftedMoebiusExtremal γ a) (1 / (2 * k + 3)) +
        (∑' n : ℕ,
          (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
            (1 - γ) ^ (n + 1)) * (1 / (2 * k + 3)) ^ (n + 1)) +
        lam * (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) (1 / (2 * k + 3)) / Real.pi) -
        1 =
      (1 - a) ^ 2 *
        (lam * (1 + a) ^ 2 * (2 * k + 3) ^ 2 / ((2 * k + 3) ^ 2 - a ^ 2) ^ 2 -
          (k + 2) / (2 * k + 3 - a)) := by
  set ρ₀ : ℝ := 1 / (2 * k + 3)
  have hρ₀0 : 0 ≤ ρ₀ := (one_div_two_mul_add_three_pos hk).le
  have hρ₀1 : ρ₀ < 1 := one_div_two_mul_add_three_lt_one hk
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [shiftedMajorant_shiftedMoebiusExtremal hγ ha hρ₀0 hρ₀1,
    tsum_succ_shiftedHarmonicCoAnalytic_eq_majorant hγ ha hk hρ₀0 hρ₀1,
    shiftedSubdiskArea_shiftedMoebiusExtremal_div_pi hγ ha_abs hρ₀0 hρ₀1]
  dsimp only [ρ₀]
  have h1 : 2 * k + 3 ≠ 0 := by linarith
  have h2 : 1 - a * (1 / (2 * k + 3)) ≠ 0 := by
    have hlt : a * (1 / (2 * k + 3)) < 1 := by nlinarith [ha.1, ha.2, hρ₀1]
    linarith
  have h3 : 1 - a ^ 2 * (1 / (2 * k + 3)) ^ 2 ≠ 0 := by
    have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
    have hρ2 : (1 / (2 * k + 3)) ^ 2 < 1 := by nlinarith [hρ₀0, hρ₀1]
    have hlt : a ^ 2 * (1 / (2 * k + 3)) ^ 2 < 1 := by
      nlinarith [sq_nonneg a, sq_nonneg (1 / (2 * k + 3))]
    linarith
  have h4 : (2 * k + 3) ^ 2 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  have h5 : 2 * k + 3 - a ≠ 0 := by linarith [ha.2]
  field_simp [h1, h2, h3, h4, h5]
  ring

/-- **Sharpness of `sharpHarmonicAreaConst k` at $\rho = 1 / (2k + 3)$**: for every $\gamma < 1$,
$k \in [0, 1)$, and $\lambda > \mathrm{sharpHarmonicAreaConst}\; k$, there exists
$a \in (0, 1)$ such that the univalent quasiregular harmonic mapping
`shiftedHarmonicExtremal γ a k` violates the improved harmonic Bohr inequality with weight $\lambda$
at $\rho = 1 / (2k + 3)$ (for both `shiftedSubdiskArea` and `shiftedImageArea`). -/
theorem exists_shiftedHarmonicExtremal_one_lt_of_gt_sharpHarmonicAreaConst {γ k lam : ℝ}
    (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1) (hlam : sharpHarmonicAreaConst k < lam) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      (let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      let f := shiftedHarmonicExtremal γ a k
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k) f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      (1 < shiftedMajorant γ h (1 / (2 * k + 3)) +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) *
          (1 / (2 * k + 3)) ^ (n + 1)) +
        lam * (shiftedSubdiskArea γ h (1 / (2 * k + 3)) / Real.pi)) ∧
      (1 < shiftedMajorant γ h (1 / (2 * k + 3)) +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) *
          (1 / (2 * k + 3)) ^ (n + 1)) +
        lam * (shiftedImageArea γ h (1 / (2 * k + 3)) / Real.pi))) := by
  let G : ℝ → ℝ := fun a ↦
    lam * (1 + a) ^ 2 * (2 * k + 3) ^ 2 / ((2 * k + 3) ^ 2 - a ^ 2) ^ 2 -
      (k + 2) / (2 * k + 3 - a)
  have hden1 : ((2 * k + 3) ^ 2 - (1 : ℝ) ^ 2) ^ 2 ≠ 0 := by
    have hk0 : 0 ≤ k := hk.1
    have hpos : (0 : ℝ) < (2 * k + 3) ^ 2 - 1 ^ 2 := by nlinarith
    exact (pow_ne_zero 2 hpos.ne')
  have hden2 : 2 * k + 3 - (1 : ℝ) ≠ 0 := by linarith [hk.1]
  have hG_cont : ContinuousAt G 1 := by
    refine (((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).mul
      continuous_const).continuousAt.div
      (((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousAt) hden1).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt hden2)
  have hG1 : 0 < G 1 := by
    have hid : G 1 =
        (lam - sharpHarmonicAreaConst k) * (2 * k + 3) ^ 2 /
          (4 * (k + 1) ^ 2 * (k + 2) ^ 2) := by
      dsimp only [G]
      rw [sharpHarmonicAreaConst_def]
      have h1 : 2 * k + 3 ≠ 0 := by linarith [hk.1]
      have h2 : k + 1 ≠ 0 := by linarith [hk.1]
      have h3 : k + 2 ≠ 0 := by linarith [hk.1]
      have hfac : (2 * k + 3) ^ 2 - (1 : ℝ) ^ 2 = 4 * (k + 1) * (k + 2) := by ring
      have h231 : 2 * k + 3 - 1 = 2 * (k + 1) := by ring
      rw [hfac, h231]
      field_simp [h1, h2, h3]
      ring
    rw [hid]
    have hdiff : 0 < lam - sharpHarmonicAreaConst k := sub_pos.mpr hlam
    have h0 : 0 ≤ k := hk.1
    positivity
  obtain ⟨a, ha_mem, hGa⟩ :=
    exists_lt_one_near_one_of_continuousAt_one hG_cont hG1 fun _ _ _ hGa ↦ hGa
  have hex := improved_harmonic_bohr_extremal_excess (lam := lam) hγ
    ⟨ha_mem.1.le, ha_mem.2⟩ hk.1
  have hprod : 0 < (1 - a) ^ 2 * G a := mul_pos (sq_pos_of_pos (sub_pos.mpr ha_mem.2)) hGa
  have hsub_gt : 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) (1 / (2 * k + 3)) +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
        (1 - γ) ^ (n + 1)) * (1 / (2 * k + 3)) ^ (n + 1)) +
      lam * (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) (1 / (2 * k + 3)) / Real.pi) := by
    dsimp only [G] at hprod
    linarith
  exact ⟨a, ha_mem, exists_shiftedHarmonicExtremal_with_holomorphicArea_gt_one
    hγ ha_mem hk (one_div_two_mul_add_three_lt_one hk.1) hsub_gt⟩

end ImprovedHarmonicHolomorphicArea

/-! ### 3. Sense-Preserving Improved Harmonic Bohr Inequality (`72 / 25` vs `108 / 25`) -/

section SensePreservingImprovedHarmonic

private lemma norm_deriv_le_of_isSensePreservingOn_add_conj {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) Ω) :
    ∀ z ∈ Ω, ‖deriv g z‖ ≤ 1 * ‖deriv h z‖ := by
  intro z hz
  have hlt := (Complex.isSensePreservingOn_add_conj_iff
    (fun w hw ↦ hh.differentiableAt (hΩ.mem_nhds hw))
    (fun w hw ↦ hg.differentiableAt (hΩ.mem_nhds hw))).mp hsense z hz
  rw [one_mul]
  exact hlt.le

/-- **Sharp sense-preserving improved harmonic Bohr inequality with constant $108 / 25$** and
`shiftedSubdiskArea γ h ρ`: for $\gamma < 1$, $h \in \mathcal{B}(\Omega_\gamma)$, $g$ analytic
on $\Omega_\gamma$ such that $f = h + \overline{g}$ is sense-preserving on $\Omega_\gamma$, and
$0 \le \rho \le 1 / 5$,
$$M_h^\gamma(\rho) + \sum_{n=1}^\infty \frac{|b_n|}{(1 - \gamma)^n} \rho^n +
  \frac{108}{25} \frac{S_\rho^\gamma(h)}{\pi} \le 1.$$ -/
theorem shiftedMajorant_sensePreserving_add_108_div_25_subdiskArea_le_one {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (108 / 25 : ℝ) * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have h1 := shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_subdiskArea_le_one
    hγ zero_le_one hh hg
    (norm_deriv_le_of_isSensePreservingOn_add_conj (isOpen_shiftedDisk γ) hh.differentiableOn hg
      hsense)
    hρ0 (by norm_num; exact hρ5)
  rwa [sharpHarmonicAreaConst_one] at h1

/-- **Sharp sense-preserving improved harmonic Bohr inequality with constant $108 / 25$** and
`shiftedImageArea γ h ρ`. -/
theorem shiftedMajorant_sensePreserving_add_108_div_25_imageArea_le_one {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (108 / 25 : ℝ) * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have h1 := shiftedMajorant_harmonic_add_sharpHarmonicAreaConst_imageArea_le_one
    hγ zero_le_one hh hg
    (norm_deriv_le_of_isSensePreservingOn_add_conj (isOpen_shiftedDisk γ) hh.differentiableOn hg
      hsense)
    hρ0 (by norm_num; exact hρ5)
  rwa [sharpHarmonicAreaConst_one] at h1

/-- Paper's sense-preserving improved harmonic Bohr inequality with constant $72 / 25$ and
`shiftedSubdiskArea γ h ρ` on `0 ≤ ρ ≤ 1 / 5`. -/
theorem shiftedMajorant_sensePreserving_add_72_div_25_subdiskArea_le_one {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (72 / 25 : ℝ) * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have h1 := shiftedMajorant_harmonic_add_paperHarmonicAreaConst_subdiskArea_le_one
    hγ zero_le_one hh hg
    (norm_deriv_le_of_isSensePreservingOn_add_conj (isOpen_shiftedDisk γ) hh.differentiableOn hg
      hsense)
    hρ0 (by norm_num; exact hρ5)
  rwa [paperHarmonicAreaConst_one] at h1

/-- Paper's sense-preserving improved harmonic Bohr inequality with constant $72 / 25$ and
`shiftedImageArea γ h ρ` on `0 ≤ ρ ≤ 1 / 5`. -/
theorem shiftedMajorant_sensePreserving_add_72_div_25_imageArea_le_one {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (72 / 25 : ℝ) * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have h1 := shiftedMajorant_harmonic_add_paperHarmonicAreaConst_imageArea_le_one
    hγ zero_le_one hh hg
    (norm_deriv_le_of_isSensePreservingOn_add_conj (isOpen_shiftedDisk γ) hh.differentiableOn hg
      hsense)
    hρ0 (by norm_num; exact hρ5)
  rwa [paperHarmonicAreaConst_one] at h1

/-- Explicit `HasSum` sharp sense-preserving improved harmonic Bohr inequality with $108 / 25$ and
`shiftedSubdiskArea γ h ρ`. -/
theorem sharp_sensePreserving_improved_bohr_subdiskArea_hasSum {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} {a b : ℕ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (108 / 25 : ℝ) * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_sensePreserving_add_108_div_25_subdiskArea_le_one
    hγ hh hg_diff hsense hρ0 hρ5

/-- Explicit `HasSum` sharp sense-preserving improved harmonic Bohr inequality with $108 / 25$ and
`shiftedImageArea γ h ρ`. -/
theorem sharp_sensePreserving_improved_bohr_imageArea_hasSum {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} {a b : ℕ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (108 / 25 : ℝ) * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_sensePreserving_add_108_div_25_imageArea_le_one
    hγ hh hg_diff hsense hρ0 hρ5

/-- Explicit `HasSum` paper sense-preserving improved harmonic Bohr inequality with $72 / 25$ and
`shiftedSubdiskArea γ h ρ`. -/
theorem sensePreserving_improved_bohr_subdiskArea_hasSum {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} {a b : ℕ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (72 / 25 : ℝ) * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_sensePreserving_add_72_div_25_subdiskArea_le_one
    hγ hh hg_diff hsense hρ0 hρ5

/-- Explicit `HasSum` paper sense-preserving improved harmonic Bohr inequality with $72 / 25$ and
`shiftedImageArea γ h ρ`. -/
theorem sensePreserving_improved_bohr_imageArea_hasSum {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} {a b : ℕ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (72 / 25 : ℝ) * (shiftedImageArea γ h ρ / Real.pi) ≤
      1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simp_rw [← ha, ← hb]
  exact shiftedMajorant_sensePreserving_add_72_div_25_imageArea_le_one
    hγ hh hg_diff hsense hρ0 hρ5

/-- Refutation of maximality of `72 / 25` in the sense-preserving improved harmonic Bohr inequality:
`72 / 25 < 108 / 25` and the inequality with `108 / 25` holds universally for all sense-preserving
harmonic mappings with $h \in \mathcal{B}(\Omega_\gamma)$. -/
theorem seventy_two_div_25_not_maximal :
    ∃ C : ℝ, (72 / 25 : ℝ) < C ∧
      ∀ {γ : ℝ}, γ < 1 → ∀ (h g : ℂ → ℂ),
        IsBoundedAnalyticOn (shiftedDisk γ) h →
        DifferentiableOn ℂ g (shiftedDisk γ) →
        Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 5 →
          shiftedMajorant γ h ρ +
              (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
              C * (shiftedSubdiskArea γ h ρ / Real.pi) ≤
            1 :=
  ⟨108 / 25, by norm_num, fun hγ _ _ hh hg hsense _ hρ0 hρ5 ↦
    shiftedMajorant_sensePreserving_add_108_div_25_subdiskArea_le_one
      hγ hh hg hsense hρ0 hρ5⟩

/-- Sharpness of the radius `1 / 5` for the sense-preserving improved harmonic Bohr inequality: for
every $\gamma < 1$ and $\rho \in (1 / 5, 1)$, there exists a sense-preserving univalent harmonic
mapping `shiftedHarmonicExtremal γ a k` violating the inequality at radius $\rho$ even with weight
`72 / 25` and `shiftedImageArea`. -/
theorem exists_sensePreserving_one_lt_of_radius_gt_one_fifth {γ ρ : ℝ} (hγ : γ < 1)
    (hρ5 : 1 / 5 < ρ) (hρ1 : ρ < 1) :
    ∃ a k : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ k ∈ Set.Ioo (0 : ℝ) 1 ∧
      (let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      let f := shiftedHarmonicExtremal γ a k
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      1 < shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
        (72 / 25 : ℝ) * (shiftedImageArea γ h ρ / Real.pi)) := by
  have hρ0 : 0 < ρ := (by norm_num : (0 : ℝ) < 1 / 5).trans hρ5
  have hk_lt : (1 - 3 * ρ) / (2 * ρ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  set k : ℝ := max (1 / 2) (((1 - 3 * ρ) / (2 * ρ) + 1) / 2)
  have hk0 : 0 < k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk1 : k < 1 := max_lt (by norm_num) (by linarith)
  have hk_gt : (1 - 3 * ρ) / (2 * ρ) < k :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hρk : 1 / (2 * k + 3) < ρ := by
    rw [one_div_lt (by linarith) hρ0]
    have hmul : 1 - 3 * ρ < k * (2 * ρ) := (div_lt_iff₀ (by linarith)).mp hk_gt
    calc
      1 / ρ = (1 - 3 * ρ) / ρ + 3 := by field_simp [hρ0.ne']; ring
      _ < (k * (2 * ρ)) / ρ + 3 := by
        linarith [div_lt_div_of_pos_right hmul hρ0]
      _ = 2 * k + 3 := by
        have hpos : ρ ≠ 0 := hρ0.ne'
        field_simp [hpos]
  obtain ⟨a, ha_mem, hmaj⟩ :=
    shiftedHarmonicExtremal_maj_sum_gt_one_of_radius_gt hγ ⟨hk0.le, hk1⟩ hρk hρ1
  have hsub_nn : 0 ≤ (72 / 25 : ℝ) *
      (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi) :=
    mul_nonneg (by norm_num)
      (div_nonneg (shiftedSubdiskArea_holomorphic_nonneg hγ
        (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ
          (by rw [abs_of_nonneg ha_mem.1.le]; exact ha_mem.2)).differentiableOn hρ1.le)
        Real.pi_pos.le)
  have hgt : 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
        (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) +
      (72 / 25 : ℝ) *
        (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi) := by
    linarith
  have hw := exists_shiftedHarmonicExtremal_with_holomorphicArea_gt_one hγ ha_mem ⟨hk0.le, hk1⟩
    hρ1 hgt
  exact ⟨a, k, ha_mem, ⟨hk0, hk1⟩, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩

/-- **Sharpness of `108 / 25` at $\rho = 1 / 5$** for sense-preserving harmonic mappings on
`shiftedDisk γ`: for every $\gamma < 1$ and $\lambda > 108 / 25$, evaluating on the coupled
extremal family `shiftedHarmonicExtremal γ (1 - ε) (1 - ε ^ 2)` for sufficiently small
$\varepsilon \in (0, 1)$ gives a sense-preserving univalent harmonic mapping whose area-weighted
Bohr sum at $\rho = 1 / 5$ strictly exceeds $1$ (for both `shiftedSubdiskArea` and
`shiftedImageArea`). -/
theorem exists_sensePreserving_one_lt_of_gt_108_div_25 {γ lam : ℝ} (hγ : γ < 1)
    (hlam : (108 / 25 : ℝ) < lam) :
    ∃ a k : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ k ∈ Set.Ioo (0 : ℝ) 1 ∧
      (let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      let f := shiftedHarmonicExtremal γ a k
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn f (shiftedDisk γ) ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (1 < shiftedMajorant γ h (1 / 5) +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) *
          (1 / 5 : ℝ) ^ (n + 1)) +
        lam * (shiftedSubdiskArea γ h (1 / 5) / Real.pi)) ∧
      (1 < shiftedMajorant γ h (1 / 5) +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) *
          (1 / 5 : ℝ) ^ (n + 1)) +
        lam * (shiftedImageArea γ h (1 / 5) / Real.pi))) := by
  let B : ℝ → ℝ := fun ε ↦
    lam * 25 * (2 - ε) ^ 2 / (25 - (1 - ε) ^ 2) ^ 2 - (3 + 2 * ε - ε ^ 2) / (4 + ε)
  have hB_cont : ContinuousAt B 0 := by
    refine (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousAt).div
      (((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).pow 2).continuousAt)
      (by norm_num)).sub
      (((continuous_const.add (continuous_const.mul continuous_id)).sub
        (continuous_id.pow 2)).continuousAt.div
        (continuous_const.add continuous_id).continuousAt (by norm_num))
  have hB0 : 0 < B 0 := by
    dsimp only [B]
    linarith
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot (0 : ℝ)
  obtain ⟨ε, ⟨hε0, hε1⟩, hBε⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one)
      ((hB_cont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hB0))
  set a : ℝ := 1 - ε
  set k : ℝ := 1 - ε ^ 2
  have ha0 : 0 < a := sub_pos.mpr hε1
  have ha1 : a < 1 := sub_lt_self 1 hε0
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_lt : ε ^ 2 < 1 := pow_lt_one₀ hε0.le hε1 two_ne_zero
  have hk0 : 0 < k := sub_pos.mpr hε2_lt
  have hk1 : k < 1 := sub_lt_self 1 hε2_pos
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  have hmaj_h := shiftedMajorant_shiftedMoebiusExtremal hγ ⟨ha0.le, ha1⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)
  have hmaj_g := tsum_succ_shiftedHarmonicCoAnalytic_eq_majorant hγ ⟨ha0.le, ha1⟩ hk0.le
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)
  have harea_h := shiftedSubdiskArea_shiftedMoebiusExtremal_div_pi hγ ha_abs
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)
  have hex : a + (1 - a ^ 2) * (1 / 5 : ℝ) / (1 - a * (1 / 5)) +
      k * (1 - a ^ 2) * (1 / 5 : ℝ) / (1 - a * (1 / 5)) +
      lam * ((1 / 5 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 5) ^ 2) ^ 2) - 1 =
      ε ^ 2 * B ε := by
    have h4 : 4 + ε ≠ 0 := by linarith
    have h25 : 25 - (1 - ε) ^ 2 ≠ 0 := by nlinarith
    have h5a : 1 - (1 - ε) * (1 / 5 : ℝ) ≠ 0 := by nlinarith
    have h25a : 1 - (1 - ε) ^ 2 * (1 / 5 : ℝ) ^ 2 ≠ 0 := by nlinarith
    have h1 : (1 - a ^ 2) * (1 / 5 : ℝ) / (1 - a * (1 / 5)) = ε * (2 - ε) / (4 + ε) := by
      dsimp only [a]
      rw [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring,
        show 1 - (1 - ε) * (1 / 5 : ℝ) = (4 + ε) / 5 by ring]
      field_simp [h4]
    have h2 : (1 / 5 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 5) ^ 2) ^ 2 =
        25 * ε ^ 2 * (2 - ε) ^ 2 / (25 - (1 - ε) ^ 2) ^ 2 := by
      dsimp only [a]
      rw [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring,
        show 1 - (1 - ε) ^ 2 * (1 / 5 : ℝ) ^ 2 = (25 - (1 - ε) ^ 2) / 25 by ring]
      field_simp [h25]
      ring
    have hgk : k * (1 - a ^ 2) * (1 / 5 : ℝ) / (1 - a * (1 / 5)) =
        k * ((1 - a ^ 2) * (1 / 5 : ℝ) / (1 - a * (1 / 5))) := by ring
    rw [hgk, h1, h2]
    dsimp only [a, k, B]
    field_simp [h4, h25]
    ring
  have hsub_gt : 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) (1 / 5) +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
        (1 - γ) ^ (n + 1)) * (1 / 5 : ℝ) ^ (n + 1)) +
      lam * (shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) (1 / 5) / Real.pi) := by
    rw [hmaj_h, hmaj_g, harea_h]
    linarith [mul_pos hε2_pos hBε]
  have hw := exists_shiftedHarmonicExtremal_with_holomorphicArea_gt_one hγ ⟨ha0, ha1⟩
    ⟨hk0.le, hk1⟩ (by norm_num : (1 / 5 : ℝ) < 1) hsub_gt
  exact ⟨a, k, ⟨ha0, ha1⟩, ⟨hk0, hk1⟩, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩

end SensePreservingImprovedHarmonic

end Papers.arxiv_2603_16834
