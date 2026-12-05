module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_05065.Defs
public import Papers.arxiv_2602_05065.GeneralTheory
public import Papers.arxiv_2602_05065.InitialSharpness
public import Papers.arxiv_2602_05065.VariationalTheory
public import Papers.arxiv_2602_05065.HessianSpectrum
public import Papers.arxiv_2602_05065.MinSharpnessAndSGD

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Power-Law Asymptotics, Erratum 6 Refutations, and Joint Non-Vacuity Witness

This module formalizes the power-law spectral scaling analysis in Appendix C.1 of Xu,
Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model*
(`arXiv:2602.05065v1`), together with the two Erratum 6 refutations and a joint intended-domain
non-vacuity witness linking all core results under standard Lean axioms.

## Main declarations

- `powerSum`, `powerSum_pos`, `powerSum_isTheta_one`, `powerSum_isTheta_rpow`,
  `powerSum_isTheta`: truncated harmonic power sums `∑_{i=1}^d i^{-p}` and exact `Θ`-scaling.
- `isTheta_rpow`, `isTheta_add_pos`: positive asymptotic equivalence combinators for real powers
  and sums.
- `sgdSharpnessFormula_powerLaw_eq`: exact evaluation of `sgdSharpnessFormula` on aligned
  power-law spectra `Seps = L diag(i^{-a}) Lᵀ`, `Sx = Rᵀ diag(i^{-b}) R`, `V = L diag(i^{-c}) R`.
- `kappaOne`, `kappaTwo`, `kappaTwoLiteral`, `cor5_repaired`: sharp repair of Corollary 4 (`cor5`)
  under off-threshold exponent hypotheses (`a, b, a/2+b/2+c, -a/2+b/2+c ≠ 1`).
- `cor5_literal_false_kappa2`, `cor5_literal_false_threshold`: Erratum 6 refutations of the
  literal `max(0, 1 - b)` typo in `κ₂` and the unstated threshold failure at `a = 1`.
- `joint_intended_domain_nonvacuous`: concrete `D = 3`, `dims ≡ 2` witness jointly realizing
  positive-definite covariances, SGD and minimal-sharpness optimal weight tuples, strict gap
  `T_min < T_SGD`, exact Hessian spectral maximum, and expected Gaussian initialization sharpness.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1), Appendix C.1:
  Corollary 4 (`cor5`, `main.tex:1128-1159`).

## Formalization Notes

- **Erratum 6(i)** (`cor5_literal_false_kappa2`): `main.tex:1152` writes
  `- ((D - 1) / D) max(0, 1 - b)` in `κ₂` instead of `- ((D - 1) / D) max(0, 1 - a)` from
  `(Tr Σ_ε)^{-(D-1)/D}`. For `D = 2`, `a = 1/2`, `b = 2`, `c = 2`, `T(θ) = Θ(d^{3/4})` while
  the printed formula predicts `Θ(d)`.
- **Erratum 6(ii)** (`cor5_literal_false_threshold`): at threshold `a = 1` (with `D = 2`,
  `b = 2`, `c = 2`), `Tr Σ_ε = ∑_{i=1}^d i⁻¹` diverges logarithmically rather than as `Θ(1)`,
  causing `T(θ) / d → 0` and refuting both `κ₂^{lit}` and the repaired `κ₂`.
-/

public section

namespace Papers.arxiv_2602_05065

open Asymptotics Filter Matrix MeasureTheory
open scoped MatrixOrder Topology

/-! ### Section 1: Power-law harmonic sums and `Θ`-asymptotics -/

/-- Truncated power-law harmonic sum `∑_{i=1}^d i^{-p}` indexed over `Fin d`. -/
noncomputable def powerSum (p : ℝ) (d : ℕ) : ℝ :=
  ∑ i : Fin d, ((i.val + 1 : ℝ)) ^ (-p)

lemma powerSum_def (p : ℝ) (d : ℕ) :
    powerSum p d = ∑ i : Fin d, ((i.val + 1 : ℝ)) ^ (-p) := by rfl

@[simp]
lemma powerSum_zero (p : ℝ) : powerSum p 0 = 0 := by
  simp [powerSum_def]

/-- Nonnegativity of `powerSum p d` for all `p : ℝ` and `d : ℕ`. -/
lemma powerSum_nonneg (p : ℝ) (d : ℕ) : 0 ≤ powerSum p d := by
  rw [powerSum_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _

/-- Positivity of `powerSum p d` for `1 ≤ d`. -/
theorem powerSum_pos {d : ℕ} (hd : 1 ≤ d) (p : ℝ) : 0 < powerSum p d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [powerSum_def]
  exact Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _) Finset.univ_nonempty

/-- For `p > 1`, `powerSum p d = Θ(1)` as `d → ∞`. -/
theorem powerSum_isTheta_one {p : ℝ} (hp : 1 < p) :
    powerSum p =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (-p)) := by
    have hs : Summable (fun n : ℕ ↦ (((n : ℝ)) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have hs1 : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)) ^ p)⁻¹) :=
      (summable_nat_add_iff 1).mpr hs
    refine hs1.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  set C : ℝ := ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-p)
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards with d
    have hle : powerSum p d ≤ C := by
      rw [powerSum_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) d]
      exact hsum.sum_le_tsum (Finset.range d) (fun n _ ↦ Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg (powerSum_nonneg p d), Real.norm_of_nonneg zero_le_one, mul_one]
    exact hle
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hge : 1 ≤ powerSum p d := by
      rw [powerSum_def]
      let i₀ : Fin d := ⟨0, hd⟩
      have hterm : ((i₀.val + 1 : ℝ)) ^ (-p) = 1 := by simp [i₀]
      calc
        (1 : ℝ) = ((i₀.val + 1 : ℝ)) ^ (-p) := hterm.symm
        _ ≤ ∑ i : Fin d, ((i.val + 1 : ℝ)) ^ (-p) :=
          Finset.single_le_sum (f := fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-p))
            (fun i _ ↦ Real.rpow_nonneg (by positivity) _) (Finset.mem_univ i₀)
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (powerSum_nonneg p d), one_mul]
    exact hge

private lemma powerSum_le_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) {d : ℕ} (hd : 1 ≤ d) :
    powerSum p d ≤ (d : ℝ) ^ (1 - p) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [powerSum_def]
  calc
    ∑ i : Fin d, ((i.val + 1 : ℝ)) ^ (-p)
      ≤ ∑ _i : Fin d, (d : ℝ) ^ (-p) := by
        refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        have hi : i.val + 1 ≤ d := i.isLt
        exact_mod_cast hi
    _ = (d : ℝ) * (d : ℝ) ^ (-p) := by simp
    _ = (d : ℝ) ^ (1 - p) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; ring_nf

private lemma powerSum_ge_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 - p) ≤ powerSum p d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rw [powerSum_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) d]
  have hsub : Finset.Ico (d / 2) d ⊆ Finset.range d := by
    intro k hk
    rw [Finset.mem_range]
    exact (Finset.mem_Ico.mp hk).2
  have hle_sum :
      ∑ k ∈ Finset.Ico (d / 2) d, ((k + 1 : ℝ)) ^ (-p) ≤
        ∑ k ∈ Finset.range d, ((k + 1 : ℝ)) ^ (-p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hterm : ∀ k ∈ Finset.Ico (d / 2) d, ((d : ℝ) / 2) ^ (-p) ≤ ((k + 1 : ℝ)) ^ (-p) := by
    intro k hk
    have hk_ge : d / 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hnat : d ≤ 2 * (k + 1) := by omega
    have hreal : (d : ℝ) / 2 ≤ (k + 1 : ℝ) := by
      have : (d : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    exact Real.rpow_le_rpow hd2_pos.le hreal (by linarith)
  have hcard : (d : ℝ) / 2 ≤ ((d - d / 2 : ℕ) : ℝ) := by
    have hnat : d ≤ 2 * (d - d / 2) := by omega
    have : (d : ℝ) ≤ 2 * ((d - d / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc
    (2 : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 - p)
      = ((d : ℝ) / 2) ^ (1 - p) := by
        rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by positivity), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        ring_nf
    _ = ((d : ℝ) / 2) * ((d : ℝ) / 2) ^ (-p) := by
        conv_lhs => rw [show 1 - p = 1 + -p by ring, Real.rpow_add hd2_pos, Real.rpow_one]
    _ ≤ ((d - d / 2 : ℕ) : ℝ) * ((d : ℝ) / 2) ^ (-p) := by
        exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hd2_pos.le _)
    _ = ∑ _k ∈ Finset.Ico (d / 2) d, ((d : ℝ) / 2) ^ (-p) := by
        simp [Nat.card_Ico]
    _ ≤ ∑ k ∈ Finset.Ico (d / 2) d, ((k + 1 : ℝ)) ^ (-p) := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range d, ((k + 1 : ℝ)) ^ (-p) := hle_sum

private lemma powerSum_ge_rpow_of_pos_lt_one {p : ℝ} (hp0 : 0 < p) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (1 - p) ≤ powerSum p d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [powerSum_def]
  calc
    (d : ℝ) ^ (1 - p) = (d : ℝ) * (d : ℝ) ^ (-p) := by
      conv_lhs => rw [show 1 - p = 1 + -p by ring, Real.rpow_add hd_pos, Real.rpow_one]
    _ = ∑ _i : Fin d, (d : ℝ) ^ (-p) := by simp
    _ ≤ ∑ i : Fin d, ((i.val + 1 : ℝ)) ^ (-p) := by
      refine Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have hi : i.val + 1 ≤ d := i.isLt
      exact_mod_cast hi

private lemma weighted_am_gm_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (1 - p) * ((k + 1 : ℝ)) ^ (-p) ≤ ((k + 1 : ℝ)) ^ (1 - p) - (k : ℝ) ^ (1 - p) := by
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - p) hp0.le
    (Nat.cast_nonneg k) hk1_pos.le (by ring)
  have hmul : ((k : ℝ) ^ (1 - p) * (k + 1 : ℝ) ^ p) * (k + 1 : ℝ) ^ (-p) ≤
      ((1 - p) * (k : ℝ) + p * (k + 1 : ℝ)) * (k + 1 : ℝ) ^ (-p) :=
    mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hk1_pos.le _)
  have hlhs : ((k : ℝ) ^ (1 - p) * (k + 1 : ℝ) ^ p) * (k + 1 : ℝ) ^ (-p) = (k : ℝ) ^ (1 - p) := by
    rw [mul_assoc, ← Real.rpow_add hk1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hrhs_lin : (1 - p) * (k : ℝ) + p * (k + 1 : ℝ) = (k + 1 : ℝ) - (1 - p) := by ring
  have hrhs : ((k + 1 : ℝ) - (1 - p)) * (k + 1 : ℝ) ^ (-p) =
      (k + 1 : ℝ) ^ (1 - p) - (1 - p) * (k + 1 : ℝ) ^ (-p) := by
    rw [sub_mul]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one (k + 1 : ℝ)]
    rw [← Real.rpow_add hk1_pos]; ring_nf
  rw [hlhs, hrhs_lin, hrhs] at hmul
  linarith

private lemma powerSum_le_rpow_of_pos_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) :
    powerSum p d ≤ (1 - p)⁻¹ * (d : ℝ) ^ (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  have hsum : (1 - p) * powerSum p d ≤ (d : ℝ) ^ (1 - p) := by
    rw [powerSum_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) d,
      Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range d, (1 - p) * ((k + 1 : ℝ)) ^ (-p)
        ≤ ∑ k ∈ Finset.range d, (((k + 1 : ℕ) : ℝ) ^ (1 - p) - (k : ℝ) ^ (1 - p)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa [Nat.cast_add, Nat.cast_one] using weighted_am_gm_step hp0 hp1 k
      _ = (d : ℝ) ^ (1 - p) - ((0 : ℕ) : ℝ) ^ (1 - p) :=
          Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - p)) d
      _ = (d : ℝ) ^ (1 - p) := by rw [Nat.cast_zero, Real.zero_rpow h1p.ne', sub_zero]
  calc
    powerSum p d = (1 - p)⁻¹ * ((1 - p) * powerSum p d) := by
      rw [← mul_assoc, inv_mul_cancel₀ h1p.ne', one_mul]
    _ ≤ (1 - p)⁻¹ * (d : ℝ) ^ (1 - p) := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- For `p < 1`, `powerSum p d = Θ(d^{1 - p})` as `d → ∞`. -/
theorem powerSum_isTheta_rpow {p : ℝ} (hp : p < 1) :
    powerSum p =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ (1 - p)) := by
  by_cases hp0 : p ≤ 0
  · refine ⟨?_, ?_⟩
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [Real.norm_of_nonneg (powerSum_nonneg p d),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _), one_mul]
      exact powerSum_le_rpow_of_nonpos hp0 hd
    · refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (1 - p)) ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with d hd
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _),
        Real.norm_of_nonneg (powerSum_nonneg p d)]
      have hge := powerSum_ge_rpow_of_nonpos hp0 hd
      have hmul := mul_le_mul_of_nonneg_left hge
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - p))
      have h2 : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; ring_nf; simp
      linarith [show (2 : ℝ) ^ (1 - p) * ((2 : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 - p)) =
          (d : ℝ) ^ (1 - p) by rw [← mul_assoc, h2, one_mul]]
  · push Not at hp0
    refine ⟨?_, ?_⟩
    · refine Asymptotics.IsBigO.of_bound (1 - p)⁻¹ ?_
      filter_upwards with d
      rw [Real.norm_of_nonneg (powerSum_nonneg p d),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
      exact powerSum_le_rpow_of_pos_lt_one hp0 hp d
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _),
        Real.norm_of_nonneg (powerSum_nonneg p d), one_mul]
      exact powerSum_ge_rpow_of_pos_lt_one hp0 hd

/-- Unified power-law asymptotic: for `p ≠ 1`, `powerSum p d = Θ(d^{max(0, 1 - p)})`. -/
theorem powerSum_isTheta {p : ℝ} (hp : p ≠ 1) :
    powerSum p =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ max 0 (1 - p)) := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hmax : max (0 : ℝ) (1 - p) = 1 - p := max_eq_right (by linarith)
    simpa only [hmax] using powerSum_isTheta_rpow hlt
  · have hmax : max (0 : ℝ) (1 - p) = 0 := max_eq_left (by linarith)
    simpa only [hmax, Real.rpow_zero] using powerSum_isTheta_one hgt

/-- `IsTheta` is preserved under raising positive functions to any real power `r : ℝ`. -/
theorem isTheta_rpow {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 < f x) (hg : ∀ᶠ x in l, 0 < g x)
    (h : f =Θ[l] g) (r : ℝ) :
    (fun x ↦ (f x) ^ r) =Θ[l] (fun x ↦ (g x) ^ r) := by
  obtain ⟨c₁, hc₁, hle₁⟩ := h.1.exists_pos
  obtain ⟨c₂, hc₂, hle₂⟩ := h.2.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hle₁ hle₂
  have hbounds : ∀ᶠ x in l, 0 < f x ∧ 0 < g x ∧ f x ≤ c₁ * g x ∧ g x ≤ c₂ * f x := by
    filter_upwards [hf, hg, hle₁, hle₂] with x hfx hgx h1 h2
    rw [Real.norm_of_nonneg hfx.le, Real.norm_of_nonneg hgx.le] at h1 h2
    exact ⟨hfx, hgx, h1, h2⟩
  by_cases hr : 0 ≤ r
  · refine ⟨Asymptotics.IsBigO.of_bound (c₁ ^ r) ?_, Asymptotics.IsBigO.of_bound (c₂ ^ r) ?_⟩
    · filter_upwards [hbounds] with x ⟨hfx, hgx, h1, _⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hgx.le _)]
      calc
        (f x) ^ r ≤ (c₁ * g x) ^ r := Real.rpow_le_rpow hfx.le h1 hr
        _ = c₁ ^ r * (g x) ^ r := Real.mul_rpow hc₁.le hgx.le
    · filter_upwards [hbounds] with x ⟨hfx, hgx, _, h2⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hgx.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hfx.le _)]
      calc
        (g x) ^ r ≤ (c₂ * f x) ^ r := Real.rpow_le_rpow hgx.le h2 hr
        _ = c₂ ^ r * (f x) ^ r := Real.mul_rpow hc₂.le hfx.le
  · push Not at hr
    refine ⟨Asymptotics.IsBigO.of_bound (c₂ ^ (-r)) ?_,
        Asymptotics.IsBigO.of_bound (c₁ ^ (-r)) ?_⟩
    · filter_upwards [hbounds] with x ⟨hfx, hgx, _, h2⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hgx.le _)]
      have hdiv : c₂⁻¹ * g x ≤ f x := by
        calc
          c₂⁻¹ * g x ≤ c₂⁻¹ * (c₂ * f x) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = f x := by rw [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul]
      calc
        (f x) ^ r ≤ (c₂⁻¹ * g x) ^ r := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv hr.le
        _ = (c₂⁻¹) ^ r * (g x) ^ r := Real.mul_rpow (by positivity) hgx.le
        _ = c₂ ^ (-r) * (g x) ^ r := by rw [Real.inv_rpow hc₂.le, Real.rpow_neg hc₂.le]
    · filter_upwards [hbounds] with x ⟨hfx, hgx, h1, _⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hgx.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hfx.le _)]
      have hdiv : c₁⁻¹ * f x ≤ g x := by
        calc
          c₁⁻¹ * f x ≤ c₁⁻¹ * (c₁ * g x) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = g x := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      calc
        (g x) ^ r ≤ (c₁⁻¹ * f x) ^ r := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv hr.le
        _ = (c₁⁻¹) ^ r * (f x) ^ r := Real.mul_rpow (by positivity) hfx.le
        _ = c₁ ^ (-r) * (f x) ^ r := by rw [Real.inv_rpow hc₁.le, Real.rpow_neg hc₁.le]

/-- `IsTheta` is preserved under adding two pairs of eventually positive functions. -/
theorem isTheta_add_pos {α : Type*} {l : Filter α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁ : ∀ᶠ x in l, 0 < f₁ x) (hf₂ : ∀ᶠ x in l, 0 < f₂ x)
    (hg₁ : ∀ᶠ x in l, 0 < g₁ x) (hg₂ : ∀ᶠ x in l, 0 < g₂ x)
    (h₁ : f₁ =Θ[l] g₁) (h₂ : f₂ =Θ[l] g₂) :
    (fun x ↦ f₁ x + f₂ x) =Θ[l] (fun x ↦ g₁ x + g₂ x) := by
  obtain ⟨c₁, hc₁, hle₁⟩ := h₁.1.exists_pos
  obtain ⟨d₁, hd₁, hge₁⟩ := h₁.2.exists_pos
  obtain ⟨c₂, hc₂, hle₂⟩ := h₂.1.exists_pos
  obtain ⟨d₂, hd₂, hge₂⟩ := h₂.2.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hle₁ hge₁ hle₂ hge₂
  refine ⟨Asymptotics.IsBigO.of_bound (max c₁ c₂) ?_,
      Asymptotics.IsBigO.of_bound (max d₁ d₂) ?_⟩
  · filter_upwards [hf₁, hf₂, hg₁, hg₂, hle₁, hle₂] with x hx1 hx2 hy1 hy2 hb1 hb2
    rw [Real.norm_of_nonneg hx1.le, Real.norm_of_nonneg hy1.le] at hb1
    rw [Real.norm_of_nonneg hx2.le, Real.norm_of_nonneg hy2.le] at hb2
    rw [Real.norm_of_nonneg (add_pos hx1 hx2).le, Real.norm_of_nonneg (add_pos hy1 hy2).le]
    calc
      f₁ x + f₂ x ≤ c₁ * g₁ x + c₂ * g₂ x := add_le_add hb1 hb2
      _ ≤ max c₁ c₂ * g₁ x + max c₁ c₂ * g₂ x :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hy1.le)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hy2.le)
      _ = max c₁ c₂ * (g₁ x + g₂ x) := by ring
  · filter_upwards [hf₁, hf₂, hg₁, hg₂, hge₁, hge₂] with x hx1 hx2 hy1 hy2 hb1 hb2
    rw [Real.norm_of_nonneg hy1.le, Real.norm_of_nonneg hx1.le] at hb1
    rw [Real.norm_of_nonneg hy2.le, Real.norm_of_nonneg hx2.le] at hb2
    rw [Real.norm_of_nonneg (add_pos hy1 hy2).le, Real.norm_of_nonneg (add_pos hx1 hx2).le]
    calc
      g₁ x + g₂ x ≤ d₁ * f₁ x + d₂ * f₂ x := add_le_add hb1 hb2
      _ ≤ max d₁ d₂ * f₁ x + max d₁ d₂ * f₂ x :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx1.le)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx2.le)
      _ = max d₁ d₂ * (f₁ x + f₂ x) := by ring

private lemma isTheta_congr' {α : Type*} {l : Filter α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (h : f₁ =Θ[l] g₁) (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) : f₂ =Θ[l] g₂ :=
  ⟨h.1.congr' hf hg, h.2.congr' hg hf⟩

/-! ### Section 2: Exact SGD sharpness formula on aligned power-law spectra -/

private lemma conj_diag_posSemidef_left {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (Q * Matrix.diagonal v * Qᵀ).PosSemidef := by
  have hfac : Q * Matrix.diagonal v * Qᵀ =
      (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i))) *
        (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hsq : Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (v i)) = Matrix.diagonal v := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hv i)
    calc
      Q * Matrix.diagonal v * Qᵀ
        = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (v i))) * Qᵀ := by rw [hsq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hfac]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))

private lemma sqrt_conj_diag_left {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) :
    CFC.sqrt (Q * Matrix.diagonal v * Qᵀ) =
      Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ := by
  rw [CFC.sqrt_eq_iff _ _ (conj_diag_posSemidef_left Q v hv).nonneg
    (conj_diag_posSemidef_left Q _ (fun i ↦ Real.sqrt_nonneg _)).nonneg]
  calc
    (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ) *
        (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ)
      = Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * (Qᵀ * Q) *
          Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (v i))) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal v * Qᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 3; funext i; exact Real.mul_self_sqrt (hv i)

private lemma inv_conj_diag_left {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (v : Fin d → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Q * Matrix.diagonal v * Qᵀ)⁻¹ = Q * Matrix.diagonal (fun i ↦ (v i)⁻¹) * Qᵀ := by
  apply Matrix.inv_eq_right_inv
  calc
    (Q * Matrix.diagonal v * Qᵀ) * (Q * Matrix.diagonal (fun i ↦ (v i)⁻¹) * Qᵀ)
      = Q * Matrix.diagonal v * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ (v i)⁻¹) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal v * Matrix.diagonal (fun i ↦ (v i)⁻¹)) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ v i * (v i)⁻¹) = fun _ ↦ (1 : ℝ) from
          funext fun i ↦ mul_inv_cancel₀ (hv i), Matrix.diagonal_one, Matrix.mul_one, hQQt]

/-- Exact evaluation of `sgdSharpnessFormula` for aligned power-law spectra
`Seps = L diag(i^{-a}) Lᵀ`, `Sx = Rᵀ diag(i^{-b}) R`, `V = L diag(i^{-c}) R`. -/
theorem sgdSharpnessFormula_powerLaw_eq (D d : ℕ) (_hd : 1 ≤ d) (a b c : ℝ)
    (L R : Matrix (Fin d) (Fin d) ℝ) (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    let Seps : Matrix (Fin d) (Fin d) ℝ :=
      L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a)) * Lᵀ
    let Sx : Matrix (Fin d) (Fin d) ℝ :=
      Rᵀ * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b)) * R
    let V : Matrix (Fin d) (Fin d) ℝ :=
      L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-c)) * R
    sgdSharpnessFormula D V Sx Seps =
      ((D : ℝ) - 1) * (powerSum (a / 2 + b / 2 + c) d) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (powerSum a d * powerSum b d) ^ ((1 : ℝ) / (D : ℝ)) *
          powerSum (-a / 2 + b / 2 + c) d +
        (d : ℝ) * (powerSum (a / 2 + b / 2 + c) d) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (powerSum b d ^ ((1 : ℝ) / (D : ℝ)) /
            powerSum a d ^ (((D : ℝ) - 1) / (D : ℝ))) := by
  intro Seps Sx V
  have hLLt : L * Lᵀ = 1 := mul_eq_one_comm.mp hL
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hRt : (Rᵀ)ᵀ * Rᵀ = 1 := by simpa using hRRt
  have hpow_sqrt : ∀ (r : ℝ) (i : Fin d),
      Real.sqrt (((i.val + 1 : ℝ)) ^ (-r)) = ((i.val + 1 : ℝ)) ^ (-r / 2) := fun r i ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hsqrt_Seps : CFC.sqrt Seps =
      L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a / 2)) * Lᵀ := by
    have hdiag : (fun i : Fin d ↦ Real.sqrt (((i.val + 1 : ℝ)) ^ (-a))) =
        fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a / 2) := funext fun i ↦ hpow_sqrt a i
    rw [sqrt_conj_diag_left L hL _ (fun i ↦ Real.rpow_nonneg (by positivity) _), hdiag]
  have hsqrt_Sx : CFC.sqrt Sx =
      Rᵀ * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b / 2)) * R := by
    simpa [Matrix.transpose_transpose, hpow_sqrt b] using
      sqrt_conj_diag_left Rᵀ hRt (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b))
        (fun i ↦ Real.rpow_nonneg (by positivity) _)
  have hinv_Seps : Seps⁻¹ =
      L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ a) * Lᵀ := by
    have hdiag : (fun i : Fin d ↦ (((i.val + 1 : ℝ)) ^ (-a))⁻¹) =
        fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ a := funext fun i ↦ by
      rw [Real.rpow_neg (by positivity), inv_inv]
    rw [inv_conj_diag_left L hL hLLt _ (fun i ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'),
      hdiag]
  have hV' : effectiveTeacher V Sx Seps =
      L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c))) * R := by
    rw [effectiveTeacher_def, hsqrt_Seps, hsqrt_Sx]
    have hdiag : (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a / 2) * ((i.val + 1 : ℝ)) ^ (-c) *
          ((i.val + 1 : ℝ)) ^ (-b / 2)) =
        fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c)) := funext fun i ↦ by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1; ring
    calc
      (L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a / 2)) * Lᵀ) *
          (L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-c)) * R) *
          (Rᵀ * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b / 2)) * R)
        = L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a / 2)) * (Lᵀ * L) *
            Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-c)) * (R * Rᵀ) *
            Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b / 2)) * R := by
          simp only [Matrix.mul_assoc]
      _ = L * (Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a / 2)) *
            Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-c)) *
            Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b / 2))) * R := by
          rw [hL, hRRt, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c))) * R := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, hdiag]
  have hnn : Matrix.nuclearNorm (effectiveTeacher V Sx Seps) =
      powerSum (a / 2 + b / 2 + c) d := by
    rw [nuclearNorm_of_svd_right hL hRRt (fun i ↦ Real.rpow_nonneg (by positivity) _) hV',
      powerSum_def]
  have htr_eps : Seps.trace = powerSum a d := by
    rw [show Seps = L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a)) * Lᵀ from rfl,
      Matrix.trace_mul_cycle, hL, Matrix.one_mul, Matrix.trace_diagonal, powerSum_def]
  have htr_x : Sx.trace = powerSum b d := by
    rw [show Sx = Rᵀ * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b)) * R from rfl,
      Matrix.trace_mul_cycle, hRRt, Matrix.one_mul, Matrix.trace_diagonal, powerSum_def]
  have hsqrt_V' : CFC.sqrt (effectiveTeacher V Sx Seps * (effectiveTeacher V Sx Seps)ᵀ) =
      L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c))) * Lᵀ :=
    sqrt_mul_transpose_of_svd hL hRRt (fun i ↦ Real.rpow_nonneg (by positivity) _) hV'
  have hq : (Seps⁻¹ * CFC.sqrt (effectiveTeacher V Sx Seps * (effectiveTeacher V Sx Seps)ᵀ)).trace =
      powerSum (-a / 2 + b / 2 + c) d := by
    rw [hinv_Seps, hsqrt_V']
    have hdiag : (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ a *
          ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c))) =
        fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(-a / 2 + b / 2 + c)) := funext fun i ↦ by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    have hprod :
        (L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ a) * Lᵀ) *
            (L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c))) *
              Lᵀ) =
          L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(-a / 2 + b / 2 + c))) *
            Lᵀ := by
      calc
        _ = L * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ a) * (Lᵀ * L) *
              Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c))) *
              Lᵀ := by simp only [Matrix.mul_assoc]
        _ = L * (Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ a) *
              Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(a / 2 + b / 2 + c)))) *
              Lᵀ := by rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal, hdiag]
    rw [hprod, Matrix.trace_mul_cycle, hL, Matrix.one_mul, Matrix.trace_diagonal, powerSum_def]
  rw [sgdSharpnessFormula_def]
  dsimp only
  rw [hnn, htr_eps, htr_x, hq]

/-! ### Section 3: Sharp repair of Corollary 4 and Erratum 6 refutations -/

/-- Leading exponent `κ₁` of the first term in the SGD sharpness power-law scaling. -/
noncomputable def kappaOne (D : ℕ) (a b c : ℝ) : ℝ :=
  ((D : ℝ) - 2) / (D : ℝ) * max 0 (1 - a / 2 - b / 2 - c) +
    (1 : ℝ) / (D : ℝ) * max 0 (1 - a) +
    (1 : ℝ) / (D : ℝ) * max 0 (1 - b) +
    max 0 (1 + a / 2 - b / 2 - c)

lemma kappaOne_def (D : ℕ) (a b c : ℝ) :
    kappaOne D a b c =
      ((D : ℝ) - 2) / (D : ℝ) * max 0 (1 - a / 2 - b / 2 - c) +
        (1 : ℝ) / (D : ℝ) * max 0 (1 - a) +
        (1 : ℝ) / (D : ℝ) * max 0 (1 - b) +
        max 0 (1 + a / 2 - b / 2 - c) := by rfl

/-- Repaired leading exponent `κ₂` of the second term in the SGD sharpness power-law scaling,
with `- ((D - 1) / D) max 0 (1 - a)` arising from `(Tr Σ_ε)^{-(D-1)/D}`. -/
noncomputable def kappaTwo (D : ℕ) (a b c : ℝ) : ℝ :=
  1 + 2 * ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - a / 2 - b / 2 - c) +
    (1 : ℝ) / (D : ℝ) * max 0 (1 - b) -
    ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - a)

lemma kappaTwo_def (D : ℕ) (a b c : ℝ) :
    kappaTwo D a b c =
      1 + 2 * ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - a / 2 - b / 2 - c) +
        (1 : ℝ) / (D : ℝ) * max 0 (1 - b) -
        ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - a) := by rfl

/-- Variant leading exponent `κ₂^{lit}` replacing `max 0 (1 - a)` by `max 0 (1 - b)`. -/
noncomputable def kappaTwoLiteral (D : ℕ) (a b c : ℝ) : ℝ :=
  1 + 2 * ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - a / 2 - b / 2 - c) +
    (1 : ℝ) / (D : ℝ) * max 0 (1 - b) -
    ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - b)

lemma kappaTwoLiteral_def (D : ℕ) (a b c : ℝ) :
    kappaTwoLiteral D a b c =
      1 + 2 * ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - a / 2 - b / 2 - c) +
        (1 : ℝ) / (D : ℝ) * max 0 (1 - b) -
        ((D : ℝ) - 1) / (D : ℝ) * max 0 (1 - b) := by rfl

/-- Under the off-threshold conditions `a ≠ 1`, `b ≠ 1`, `a / 2 + b / 2 + c ≠ 1`, and
`-a / 2 + b / 2 + c ≠ 1`, the SGD sharpness on aligned power-law spectra satisfies
`T(θ) = Θ((D - 1) d^{κ₁} + d^{κ₂})` with the repaired exponent `κ₂`. -/
theorem cor5_repaired {D : ℕ} (hD : 2 ≤ D) {a b c : ℝ}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (habc1 : a / 2 + b / 2 + c ≠ 1) (hneg1 : -a / 2 + b / 2 + c ≠ 1)
    (L R : ∀ d, Matrix (Fin d) (Fin d) ℝ)
    (hL : ∀ d, (L d)ᵀ * L d = 1) (hR : ∀ d, (R d)ᵀ * R d = 1) :
    let Seps : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      L d * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-a)) * (L d)ᵀ
    let Sx : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (R d)ᵀ * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-b)) * R d
    let V : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      L d * Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-c)) * R d
    (fun d ↦ sgdSharpnessFormula D (V d) (Sx d) (Seps d)) =Θ[Filter.atTop]
      (fun d : ℕ ↦ ((D : ℝ) - 1) * (d : ℝ) ^ kappaOne D a b c + (d : ℝ) ^ kappaTwo D a b c) := by
  intro Seps Sx V
  set e₁ := max 0 (1 - a / 2 - b / 2 - c)
  set e₂ := max 0 (1 - a)
  set e₃ := max 0 (1 - b)
  set e₄ := max 0 (1 + a / 2 - b / 2 - c)
  have hS : powerSum (a / 2 + b / 2 + c) =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ e₁) := by
    simpa [e₁, sub_sub] using powerSum_isTheta habc1
  have hEps : powerSum a =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ e₂) :=
    powerSum_isTheta ha1
  have hX : powerSum b =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ e₃) :=
    powerSum_isTheta hb1
  have hQ : powerSum (-a / 2 + b / 2 + c) =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ e₄) := by
    have hsub : 1 - (-a / 2 + b / 2 + c) = 1 + a / 2 - b / 2 - c := by ring
    simpa [e₄, hsub] using powerSum_isTheta hneg1
  have hd_pos : ∀ᶠ d : ℕ in Filter.atTop, (0 : ℝ) < (d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    exact Nat.cast_pos.mpr hd
  have hpow_pos : ∀ (p : ℝ), ∀ᶠ d : ℕ in Filter.atTop, 0 < powerSum p d := fun p ↦ by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    exact powerSum_pos hd p
  have hrpow_pos : ∀ (e : ℝ), ∀ᶠ d : ℕ in Filter.atTop, (0 : ℝ) < (d : ℝ) ^ e := fun e ↦ by
    filter_upwards [hd_pos] with d hd
    exact Real.rpow_pos_of_pos hd e
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hTerm1_lhs :
      (fun d : ℕ ↦ ((D : ℝ) - 1) * (powerSum (a / 2 + b / 2 + c) d) ^ (((D : ℝ) - 2) / (D : ℝ)) *
          (powerSum a d * powerSum b d) ^ ((1 : ℝ) / (D : ℝ)) *
          powerSum (-a / 2 + b / 2 + c) d) =Θ[Filter.atTop]
        (fun d : ℕ ↦ ((D : ℝ) - 1) * (d : ℝ) ^ kappaOne D a b c) := by
    have h1 := isTheta_rpow (hpow_pos _) (hrpow_pos e₁) hS (((D : ℝ) - 2) / (D : ℝ))
    have h23 := isTheta_rpow ((hpow_pos a).and (hpow_pos b) |>.mono fun _ h ↦ mul_pos h.1 h.2)
      ((hrpow_pos e₂).and (hrpow_pos e₃) |>.mono fun _ h ↦ mul_pos h.1 h.2)
      (hEps.mul hX) ((1 : ℝ) / (D : ℝ))
    have hprod := (((Asymptotics.isTheta_refl (fun _ : ℕ ↦ ((D : ℝ) - 1)) _).mul h1).mul
      h23).mul hQ
    refine isTheta_congr' hprod EventuallyEq.rfl ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [Real.mul_rpow (Real.rpow_nonneg hdp.le _) (Real.rpow_nonneg hdp.le _),
      ← Real.rpow_mul hdp.le, ← Real.rpow_mul hdp.le, ← Real.rpow_mul hdp.le,
      mul_assoc ((D : ℝ) - 1), ← mul_assoc ((d : ℝ) ^ _), ← Real.rpow_add hdp,
      ← Real.rpow_add hdp, mul_assoc ((D : ℝ) - 1), ← Real.rpow_add hdp]
    congr 2
    rw [kappaOne_def]
    dsimp only [e₁, e₂, e₃, e₄]
    ring
  have hTerm2_lhs :
      (fun d : ℕ ↦ (d : ℝ) * (powerSum (a / 2 + b / 2 + c) d) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (powerSum b d ^ ((1 : ℝ) / (D : ℝ)) /
            powerSum a d ^ (((D : ℝ) - 1) / (D : ℝ)))) =Θ[Filter.atTop]
        (fun d : ℕ ↦ (d : ℝ) ^ kappaTwo D a b c) := by
    have h1 := isTheta_rpow (hpow_pos _) (hrpow_pos e₁) hS (2 * ((D : ℝ) - 1) / (D : ℝ))
    have h3 := isTheta_rpow (hpow_pos b) (hrpow_pos e₃) hX ((1 : ℝ) / (D : ℝ))
    have h2 := isTheta_rpow (hpow_pos a) (hrpow_pos e₂) hEps (-(((D : ℝ) - 1) / (D : ℝ)))
    have h2' : (fun d : ℕ ↦ (powerSum a d ^ (((D : ℝ) - 1) / (D : ℝ)))⁻¹) =Θ[Filter.atTop]
        (fun d : ℕ ↦ ((d : ℝ) ^ e₂) ^ (-(((D : ℝ) - 1) / (D : ℝ)))) := by
      refine isTheta_congr' h2 ?_ EventuallyEq.rfl
      filter_upwards [hpow_pos a] with d hd
      exact Real.rpow_neg hd.le _
    have hd_id : (fun d : ℕ ↦ (d : ℝ)) =Θ[Filter.atTop] (fun d : ℕ ↦ (d : ℝ)) :=
      Asymptotics.isTheta_refl _ _
    have hprod := (hd_id.mul h1).mul (h3.mul h2')
    refine isTheta_congr' hprod ?_ ?_
    · filter_upwards with d
      simp only [← div_eq_mul_inv]
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_mul hdp.le, ← Real.rpow_mul hdp.le, ← Real.rpow_mul hdp.le,
        ← Real.rpow_add hdp, ← Real.rpow_add hdp, ← Real.rpow_add hdp]
      congr 1
      rw [kappaTwo_def]
      dsimp only [e₁, e₂, e₃]
      ring
  have hsum := isTheta_add_pos
    (by
      filter_upwards [hpow_pos (a / 2 + b / 2 + c), hpow_pos a, hpow_pos b,
        hpow_pos (-a / 2 + b / 2 + c)] with d h1 h2 h3 h4
      exact mul_pos (mul_pos (mul_pos hD1_pos (Real.rpow_pos_of_pos h1 _))
        (Real.rpow_pos_of_pos (mul_pos h2 h3) _)) h4)
    (by
      filter_upwards [hd_pos, hpow_pos (a / 2 + b / 2 + c), hpow_pos a, hpow_pos b]
        with d h0 h1 h2 h3
      exact mul_pos (mul_pos h0 (Real.rpow_pos_of_pos h1 _))
        (div_pos (Real.rpow_pos_of_pos h3 _) (Real.rpow_pos_of_pos h2 _)))
    (by filter_upwards [hrpow_pos (kappaOne D a b c)] with d h1; exact mul_pos hD1_pos h1)
    (hrpow_pos (kappaTwo D a b c))
    hTerm1_lhs hTerm2_lhs
  refine isTheta_congr' hsum ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  exact (sgdSharpnessFormula_powerLaw_eq D d hd a b c (L d) (R d) (hL d) (hR d)).symm

private lemma tendsto_rpow_div_self_zero {r : ℝ} (hr : r < 1) :
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ r / (d : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : (fun d : ℕ ↦ (d : ℝ) ^ r / (d : ℝ)) =ᶠ[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (r - 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_eq_mul_inv, show (d : ℝ)⁻¹ = (d : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hdp, sub_eq_add_neg]
  rw [Filter.tendsto_congr' h1]
  exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(r - 1))).comp
    tendsto_natCast_atTop_atTop |>.congr (fun d ↦ by simp)

private lemma not_isTheta_of_tendsto_zero {f g : ℕ → ℝ}
    (hg : ∀ᶠ d in Filter.atTop, g d ≠ 0)
    (htend : Filter.Tendsto (fun d ↦ f d / g d) Filter.atTop (nhds 0)) :
    ¬ (f =Θ[Filter.atTop] g) := by
  intro h
  obtain ⟨c, hc, hle⟩ := h.2.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hle
  have hpos_ratio : ∀ᶠ d in Filter.atTop, c⁻¹ ≤ ‖f d / g d‖ := by
    filter_upwards [hg, hle] with d hgd hbound
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hgd)]
    calc
      c⁻¹ * ‖g d‖ ≤ c⁻¹ * (c * ‖f d‖) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ‖f d‖ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hnorm_zero : Filter.Tendsto (fun d ↦ ‖f d / g d‖) Filter.atTop (nhds 0) := by
    simpa using htend.norm
  have hle0 : c⁻¹ ≤ 0 := ge_of_tendsto hnorm_zero hpos_ratio
  linarith [inv_pos.mpr hc]

/-- Counterexample showing that the literal exponent `κ₂^{lit}` containing
`- ((D - 1) / D) max(0, 1 - b)` fails for `D = 2`, `a = 1/2`, `b = 2`, `c = 2`, `L = R = I`,
where `T(θ) = Θ(d^{3/4})` while `(D - 1) d^{κ₁} + d^{κ₂^{lit}} = Θ(d)`. -/
theorem cor5_literal_false_kappa2 :
    let Seps : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(1 / 2 : ℝ))) *
        (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ
    let Sx : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(2 : ℝ))) *
        (1 : Matrix (Fin d) (Fin d) ℝ)
    let V : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(2 : ℝ))) *
        (1 : Matrix (Fin d) (Fin d) ℝ)
    ¬ ((fun d ↦ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d)) =Θ[Filter.atTop]
      (fun d : ℕ ↦ ((2 : ℝ) - 1) * (d : ℝ) ^ kappaOne 2 (1 / 2) 2 2 +
        (d : ℝ) ^ kappaTwoLiteral 2 (1 / 2) 2 2)) := by
  intro Seps Sx V htheta
  have hrep := cor5_repaired (D := 2) le_rfl (a := 1 / 2) (b := 2) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hk1 : kappaOne 2 (1 / 2) 2 2 = 1 / 4 := by
    rw [kappaOne_def]; norm_num
  have hk2 : kappaTwo 2 (1 / 2) 2 2 = 3 / 4 := by
    rw [kappaTwo_def]; norm_num
  have hk2_lit : kappaTwoLiteral 2 (1 / 2) 2 2 = 1 := by
    rw [kappaTwoLiteral_def]; norm_num
  have htrans : (fun d : ℕ ↦ ((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (3 / 4 : ℝ))
      =Θ[Filter.atTop]
      (fun d : ℕ ↦ ((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ)) := by
    have h1 := hrep.symm.trans htheta
    simpa only [hk1, hk2, hk2_lit, Nat.cast_ofNat] using h1
  have htend : Filter.Tendsto
      (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (3 / 4 : ℝ)) /
        (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ))) Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto
        (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (3 / 4 : ℝ)) / (d : ℝ))
        Filter.atTop (nhds 0) := by
      have hrewrite :
          (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (3 / 4 : ℝ)) /
            (d : ℝ)) =
          fun d : ℕ ↦ ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ)) + ((d : ℝ) ^ (3 / 4 : ℝ) / (d : ℝ)) := by
        funext d; ring
      rw [hrewrite, show (0 : ℝ) = 0 + 0 by ring]
      exact (tendsto_rpow_div_self_zero (by norm_num : (1 / 4 : ℝ) < 1)).add
        (tendsto_rpow_div_self_zero (by norm_num : (3 / 4 : ℝ) < 1))
    have hden : Filter.Tendsto
        (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ)) / (d : ℝ))
        Filter.atTop (nhds 1) := by
      have hrewrite :
          (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ)) /
            (d : ℝ)) =ᶠ[Filter.atTop]
          fun d : ℕ ↦ ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ)) + 1 := by
        filter_upwards [Filter.eventually_ge_atTop 1] with d hd
        have hdp : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
        rw [Real.rpow_one]; field_simp [hdp]; ring
      rw [Filter.tendsto_congr' hrewrite]
      simpa using (tendsto_rpow_div_self_zero (by norm_num : (1 / 4 : ℝ) < 1)).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hdiv : (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (3 / 4 : ℝ)) /
          (((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ))) =ᶠ[Filter.atTop]
        fun d : ℕ ↦
          ((((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (3 / 4 : ℝ)) / (d : ℝ)) /
          ((((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ)) / (d : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hdp : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      field_simp [hdp]
    rw [Filter.tendsto_congr' hdiv]
    have hq := hnum.div hden one_ne_zero
    rw [zero_div] at hq
    exact hq
  have hden_ne : ∀ᶠ d : ℕ in Filter.atTop,
      ((2 : ℝ) - 1) * (d : ℝ) ^ (1 / 4 : ℝ) + (d : ℝ) ^ (1 : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  exact not_isTheta_of_tendsto_zero hden_ne htend htrans

private lemma harmonic_tendsto_atTop :
    Filter.Tendsto (powerSum 1) Filter.atTop Filter.atTop := by
  have h : powerSum 1 = fun d : ℕ ↦ ∑ i ∈ Finset.range d, (1 : ℝ) / ((i : ℝ) + 1) := by
    funext d
    rw [powerSum_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 : ℝ))) d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_neg_one, one_div]
  rw [h]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Counterexample at the threshold `a = 1` (with `D = 2`, `b = 2`, `c = 2`, `L = R = I`):
`Tr Σ_ε = powerSum 1 d` grows logarithmically while the remaining power sums are `Θ(1)`.
Consequently `T(θ) / d → 0`, refuting both `κ₂^{lit}` and `κ₂` when `a = 1` is not excluded.
-/
theorem cor5_literal_false_threshold :
    let Seps : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(1 : ℝ))) *
        (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ
    let Sx : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(2 : ℝ))) *
        (1 : Matrix (Fin d) (Fin d) ℝ)
    let V : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i : Fin d ↦ ((i.val + 1 : ℝ)) ^ (-(2 : ℝ))) *
        (1 : Matrix (Fin d) (Fin d) ℝ)
    ¬ ((fun d ↦ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d)) =Θ[Filter.atTop]
      (fun d : ℕ ↦ ((2 : ℝ) - 1) * (d : ℝ) ^ kappaOne 2 1 2 2 +
        (d : ℝ) ^ kappaTwoLiteral 2 1 2 2)) ∧
    ¬ ((fun d ↦ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d)) =Θ[Filter.atTop]
      (fun d : ℕ ↦ ((2 : ℝ) - 1) * (d : ℝ) ^ kappaOne 2 1 2 2 +
        (d : ℝ) ^ kappaTwo 2 1 2 2)) := by
  intro Seps Sx V
  have hk1 : kappaOne 2 1 2 2 = 0 := by rw [kappaOne_def]; norm_num
  have hk2 : kappaTwo 2 1 2 2 = 1 := by rw [kappaTwo_def]; norm_num
  have hk2_lit : kappaTwoLiteral 2 1 2 2 = 1 := by rw [kappaTwoLiteral_def]; norm_num
  have hS_bd := (powerSum_isTheta_one (by norm_num : (1 : ℝ) < 1 / 2 + 2 / 2 + 2)).1
  have hX_bd := (powerSum_isTheta_one (by norm_num : (1 : ℝ) < 2)).1
  have hQ_bd := (powerSum_isTheta_one (by norm_num : (1 : ℝ) < -(1 : ℝ) / 2 + 2 / 2 + 2)).1
  obtain ⟨C_S, hC_S, hle_S⟩ := hS_bd.exists_pos
  obtain ⟨C_X, hC_X, hle_X⟩ := hX_bd.exists_pos
  obtain ⟨C_Q, hC_Q, hle_Q⟩ := hQ_bd.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hle_S hle_X hle_Q
  have hH_le_d : ∀ d : ℕ, powerSum 1 d ≤ (d : ℝ) := fun d ↦ by
    rw [powerSum_def]
    calc
      ∑ i : Fin d, ((i.val + 1 : ℝ)) ^ (-(1 : ℝ))
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
      _ = (d : ℝ) := by simp
  have h_div_zero : Filter.Tendsto
      (fun d : ℕ ↦ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) / (d : ℝ))
      Filter.atTop (nhds 0) := by
    have hupper : ∀ᶠ d : ℕ in Filter.atTop,
        0 ≤ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) / (d : ℝ) ∧
          sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) / (d : ℝ) ≤
            (C_X ^ (1 / 2 : ℝ) * C_Q) * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
              (C_S * C_X ^ (1 / 2 : ℝ)) * (powerSum 1 d) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hle_S, hle_X, hle_Q]
        with d hd hS_d hX_d hQ_d
      have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hS_pos : 0 < powerSum (1 / 2 + 2 / 2 + 2) d := powerSum_pos hd _
      have hX_pos : 0 < powerSum 2 d := powerSum_pos hd _
      have hQ_pos : 0 < powerSum (-1 / 2 + 2 / 2 + 2) d := powerSum_pos hd _
      have hH_pos : 0 < powerSum 1 d := powerSum_pos hd _
      rw [Real.norm_of_nonneg hS_pos.le, norm_one, mul_one] at hS_d
      rw [Real.norm_of_nonneg hX_pos.le, norm_one, mul_one] at hX_d
      rw [Real.norm_of_nonneg hQ_pos.le, norm_one, mul_one] at hQ_d
      have heq := sgdSharpnessFormula_powerLaw_eq 2 d hd 1 2 2 (1 : Matrix (Fin d) (Fin d) ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ) (by simp) (by simp)
      dsimp only at heq
      have hform : sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) =
          (powerSum 1 d * powerSum 2 d) ^ (1 / 2 : ℝ) * powerSum (-1 / 2 + 2 / 2 + 2) d +
            (d : ℝ) * powerSum (1 / 2 + 2 / 2 + 2) d *
              (powerSum 2 d ^ (1 / 2 : ℝ) / powerSum 1 d ^ (1 / 2 : ℝ)) := by
        rw [heq]
        norm_num
      have hnn : 0 ≤ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) / (d : ℝ) := by
        rw [hform]; positivity
      refine ⟨hnn, ?_⟩
      rw [hform, add_div]
      have hterm1 : (powerSum 1 d * powerSum 2 d) ^ (1 / 2 : ℝ) *
            powerSum (-1 / 2 + 2 / 2 + 2) d / (d : ℝ) ≤
          (C_X ^ (1 / 2 : ℝ) * C_Q) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hH_pos.le hX_pos.le]
        have hH1 : (powerSum 1 d) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hH_pos.le (hH_le_d d) (by norm_num)
        have hX1 : (powerSum 2 d) ^ (1 / 2 : ℝ) ≤ C_X ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hX_pos.le hX_d (by norm_num)
        have hnum : (powerSum 1 d) ^ (1 / 2 : ℝ) * (powerSum 2 d) ^ (1 / 2 : ℝ) *
            powerSum (-1 / 2 + 2 / 2 + 2) d ≤
            (d : ℝ) ^ (1 / 2 : ℝ) * C_X ^ (1 / 2 : ℝ) * C_Q :=
          mul_le_mul (mul_le_mul hH1 hX1 (Real.rpow_nonneg hX_pos.le _)
            (Real.rpow_nonneg hdp.le _)) hQ_d hQ_pos.le (by positivity)
        calc
          (powerSum 1 d) ^ (1 / 2 : ℝ) * (powerSum 2 d) ^ (1 / 2 : ℝ) *
              powerSum (-1 / 2 + 2 / 2 + 2) d / (d : ℝ)
            ≤ ((d : ℝ) ^ (1 / 2 : ℝ) * C_X ^ (1 / 2 : ℝ) * C_Q) / (d : ℝ) :=
              div_le_div_of_nonneg_right hnum hdp.le
          _ = (C_X ^ (1 / 2 : ℝ) * C_Q) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, show (d : ℝ)⁻¹ = (d : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
              calc
                (d : ℝ) ^ (1 / 2 : ℝ) * C_X ^ (1 / 2 : ℝ) * C_Q * (d : ℝ) ^ (-1 : ℝ)
                  = (C_X ^ (1 / 2 : ℝ) * C_Q) *
                      ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-1 : ℝ)) := by ring
                _ = (C_X ^ (1 / 2 : ℝ) * C_Q) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
                    rw [← Real.rpow_add hdp]; norm_num
      have hterm2 : (d : ℝ) * powerSum (1 / 2 + 2 / 2 + 2) d *
            (powerSum 2 d ^ (1 / 2 : ℝ) / powerSum 1 d ^ (1 / 2 : ℝ)) / (d : ℝ) ≤
          (C_S * C_X ^ (1 / 2 : ℝ)) * (powerSum 1 d) ^ (-(1 / 2 : ℝ)) := by
        have hcancel : (d : ℝ) * powerSum (1 / 2 + 2 / 2 + 2) d *
            (powerSum 2 d ^ (1 / 2 : ℝ) / powerSum 1 d ^ (1 / 2 : ℝ)) / (d : ℝ) =
            powerSum (1 / 2 + 2 / 2 + 2) d * powerSum 2 d ^ (1 / 2 : ℝ) *
              (powerSum 1 d) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_assoc (d : ℝ), mul_div_cancel_left₀ _ hdp.ne', Real.rpow_neg hH_pos.le]
          ring
        rw [hcancel]
        have hX1 : (powerSum 2 d) ^ (1 / 2 : ℝ) ≤ C_X ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hX_pos.le hX_d (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hS_d hX1 (Real.rpow_nonneg hX_pos.le _) hC_S.le)
          (Real.rpow_nonneg hH_pos.le _)
      exact add_le_add hterm1 hterm2
    have hlim1 : Filter.Tendsto (fun d : ℕ ↦ (C_X ^ (1 / 2 : ℝ) * C_Q) * (d : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (C_X ^ (1 / 2 : ℝ) * C_Q)
      simpa using ht
    have hlim2 : Filter.Tendsto
        (fun d : ℕ ↦ (C_S * C_X ^ (1 / 2 : ℝ)) * (powerSum 1 d) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        harmonic_tendsto_atTop).const_mul (C_S * C_X ^ (1 / 2 : ℝ))
      simpa using ht
    have hlim_sum : Filter.Tendsto
        (fun d : ℕ ↦ (C_X ^ (1 / 2 : ℝ) * C_Q) * (d : ℝ) ^ (-(1 / 2 : ℝ)) +
          (C_S * C_X ^ (1 / 2 : ℝ)) * (powerSum 1 d) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hlim1.add hlim2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
      (hupper.mono fun _ h ↦ h.1) (hupper.mono fun _ h ↦ h.2)
  have hcomp_ratio : Filter.Tendsto
      (fun d : ℕ ↦ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) /
        (((2 : ℝ) - 1) * (d : ℝ) ^ (0 : ℝ) + (d : ℝ) ^ (1 : ℝ)))
      Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto
        (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (0 : ℝ) + (d : ℝ) ^ (1 : ℝ)) / (d : ℝ))
        Filter.atTop (nhds 1) := by
      have hrew :
          (fun d : ℕ ↦ (((2 : ℝ) - 1) * (d : ℝ) ^ (0 : ℝ) + (d : ℝ) ^ (1 : ℝ)) / (d : ℝ)) =ᶠ[
            Filter.atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ + 1 := by
        filter_upwards [Filter.eventually_ge_atTop 1] with d hd
        have hdp : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
        rw [Real.rpow_zero, Real.rpow_one]; field_simp [hdp]; ring
      rw [Filter.tendsto_congr' hrew]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hdiv : (fun d : ℕ ↦ sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) /
          (((2 : ℝ) - 1) * (d : ℝ) ^ (0 : ℝ) + (d : ℝ) ^ (1 : ℝ))) =ᶠ[Filter.atTop]
        fun d : ℕ ↦ (sgdSharpnessFormula 2 (V d) (Sx d) (Seps d) / (d : ℝ)) /
          ((((2 : ℝ) - 1) * (d : ℝ) ^ (0 : ℝ) + (d : ℝ) ^ (1 : ℝ)) / (d : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hdp : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
      field_simp [hdp]
    rw [Filter.tendsto_congr' hdiv]
    have hq := h_div_zero.div hden one_ne_zero
    rw [zero_div] at hq
    exact hq
  have hden_ne : ∀ᶠ d : ℕ in Filter.atTop,
      ((2 : ℝ) - 1) * (d : ℝ) ^ (0 : ℝ) + (d : ℝ) ^ (1 : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  have hnot := not_isTheta_of_tendsto_zero hden_ne hcomp_ratio
  refine ⟨?_, ?_⟩
  · simpa only [hk1, hk2_lit] using hnot
  · simpa only [hk1, hk2] using hnot

/-! ### Section 4: Joint intended-domain non-vacuity witness -/

private lemma posDef_diagonal_iff_fin2 (v : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal v).PosDef :=
  Matrix.PosDef.diagonal hv

private lemma rpow_eight_neg_two_thirds : (8 : ℝ) ^ (-(2 : ℝ) / 3) = 1 / 4 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma rpow_eight_one_third : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma rpow_eight_four_thirds : (8 : ℝ) ^ (2 * ((3 : ℝ) - 1) / 3) = 16 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sup'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-- Joint intended-domain non-vacuity witness (`D = 3`, `dims ≡ 2`, `Sx = diag(1, 4)`,
`Seps = diag(1, 9)`, `V = diag(2, 1)`): simultaneously witnesses positive definiteness,
`sgdSolutionWeights` and `minSharpnessWeights` optimality, exact sharpness formulas, strict gap
`T_min < T_SGD`, exact Hessian maximal eigenvalue from `theorem_max_eig_sgd_exact`, and exact
Gaussian initial sharpness `120` from `prop_initial_sharpness_gaussian`. -/
theorem joint_intended_domain_nonvacuous :
    let dims : ℕ → ℕ := fun _ ↦ 2
    let hD : 2 ≤ 3 := by decide
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Seps : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 9]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let W_sgd : WeightTuple 3 dims :=
      sgdSolutionWeights hD Sx Seps 1 ![2, 6] 1 (fun _ ↦ 1)
    let W_min : WeightTuple 3 dims :=
      minSharpnessWeights hD Sx 1 ![2, 2] 1 (fun _ ↦ 1)
    Sx.PosDef ∧ Seps.PosDef ∧ (V * Sx * Vᵀ).PosDef ∧ effectiveTeacher V Sx Seps ≠ 0 ∧
      (networkMap W_sgd = V ∧
        ∀ W' : WeightTuple 3 dims, networkMap W' = V →
          linearNetFluctuation W_sgd Sx Seps ≤ linearNetFluctuation W' Sx Seps) ∧
      linearNetSharpness W_sgd Sx = sgdSharpnessFormula 3 V Sx Seps ∧
      (networkMap W_min = V ∧
        linearNetSharpness W_min Sx = minSharpnessFormula 3 V Sx) ∧
      minSharpnessFormula 3 V Sx < sgdSharpnessFormula 3 V Sx Seps ∧
      maxEigOn (linearNetHessian_posSemidef W_sgd Sx).isHermitian =
        (37 / 5 : ℝ) * (50 : ℝ) ^ ((1 : ℝ) / 3) ∧
      (∫ ω, linearNetSharpness (gaussianInitWeights ω) Sx
        ∂gaussianInitMeasure 3 dims (fun _ ↦ 1)) = 120 := by
  intro dims hD Sx Seps V W_sgd W_min
  have hlamX : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hlamEps : ∀ i : Fin 2, 0 < (![1, 9] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hσ_pos : ∀ i : Fin 2, 0 < (![2, 6] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hσhat_pos : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hSx_pos : Sx.PosDef := posDef_diagonal_iff_fin2 ![1, 4] hlamX
  have hSeps_pos : Seps.PosDef := posDef_diagonal_iff_fin2 ![1, 9] hlamEps
  have hVSxV : (V * Sx * Vᵀ).PosDef := by
    have heq : V * Sx * Vᵀ = Matrix.diagonal ![4, 4] := by
      simp only [V, Sx, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i <;> norm_num
    rw [heq]
    exact posDef_diagonal_iff_fin2 ![4, 4] fun i ↦ by fin_cases i <;> norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrtSx : CFC.sqrt Sx = Matrix.diagonal ![1, 2] := by
    have h := sqrt_conj_diag_left (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) ![1, 4]
      (fun i ↦ (hlamX i).le)
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    rw [show Sx = Matrix.diagonal ![1, 4] from rfl, h]
    congr 1; funext i; fin_cases i <;> simp [hsqrt4]
  have hsqrtSeps : CFC.sqrt Seps = Matrix.diagonal ![1, 3] := by
    have h := sqrt_conj_diag_left (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) ![1, 9]
      (fun i ↦ (hlamEps i).le)
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    rw [show Seps = Matrix.diagonal ![1, 9] from rfl, h]
    congr 1; funext i; fin_cases i <;> simp [hsqrt9]
  have hV_sqrtSx : V * CFC.sqrt Sx = 1 * Matrix.diagonal ![2, 2] * 1 := by
    rw [hsqrtSx, Matrix.one_mul, Matrix.mul_one]
    simp only [V, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num
  have hV'_eq : effectiveTeacher V Sx Seps = 1 * Matrix.diagonal ![2, 6] * 1 := by
    rw [effectiveTeacher_def, hsqrtSeps, hsqrtSx, Matrix.one_mul, Matrix.mul_one]
    simp only [V, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num
  have hV'_ne : effectiveTeacher V Sx Seps ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [hV'_eq] at h00
    simp at h00
  have hwidth : ∀ m, 1 ≤ m → m < 3 → (effectiveTeacher V Sx Seps).rank ≤ dims m := by
    intro m _ _
    exact (effectiveTeacher V Sx Seps).rank_le_height
  have hSx_tr : 0 < Sx.trace := by
    simp [Sx, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hSeps_tr : 0 < Seps.trace := by
    simp [Seps, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  obtain ⟨hnet_sgd, hfluc_sgd⟩ := lemma_deep_linear_achieved (dims := dims) hD hSx_pos hSeps_pos
    (L := 1) (R := 1) (σ := ![2, 6]) (U := fun _ ↦ 1)
    (by simp) (by simp) hσ_pos hV'_eq (fun _ _ _ ↦ by simp)
  have hmin_sgd : ∀ W' : WeightTuple 3 dims, networkMap W' = V →
      linearNetFluctuation W_sgd Sx Seps ≤ linearNetFluctuation W' Sx Seps := fun W' hW' ↦ by
    dsimp only [W_sgd]
    rw [hfluc_sgd]
    exact lemma_deep_linear_fluctuation_ge hD hSx_pos.posSemidef hSeps_pos.posSemidef
      hSx_tr hSeps_tr hW'
  have hsharp_sgd : linearNetSharpness W_sgd Sx = sgdSharpnessFormula 3 V Sx Seps :=
    theorem_main_sharpness hD hSx_pos hSeps_pos hV'_ne hwidth hnet_sgd hmin_sgd
  have hmin_ach : networkMap W_min = V ∧
      linearNetSharpness W_min Sx = minSharpnessFormula 3 V Sx :=
    lemma_min_sharpness_achieved (dims := dims) hD hSx_pos (by simp) (by simp) hσhat_pos hV_sqrtSx
      (fun _ _ _ ↦ by simp)
  have htrX : Sx.trace = 5 := by simp [Sx, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have htrEps : Seps.trace = 10 := by
    simp [Seps, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hmin_val : minSharpnessFormula 3 V Sx = 24 * (5 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [minSharpnessFormula_def, nuclearNorm_of_svd_right (by simp) (by simp)
      (fun i ↦ (hσhat_pos i).le) hV_sqrtSx, htrX]
    have hsum4 : ∑ i : Fin 2, (![2, 2] : Fin 2 → ℝ) i = 4 := by
      simp [Fin.sum_univ_two]; norm_num
    rw [hsum4]
    have h4pow : (4 : ℝ) ^ (2 * ((3 : ℝ) - 1) / 3) = 4 * (4 : ℝ) ^ ((1 : ℝ) / 3) := by
      have hexp : 2 * ((3 : ℝ) - 1) / 3 = 1 + 1 / 3 := by ring
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one]
    have h10 : ((2 : ℝ) * 5) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.mul_rpow (by norm_num) (by norm_num)
    have h8 : (4 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (4 : ℝ) * 2 = 8 by norm_num,
        rpow_eight_one_third]
    calc
      (3 : ℝ) * (4 : ℝ) ^ (2 * ((3 : ℝ) - 1) / 3) * ((2 : ℝ) * 5) ^ ((1 : ℝ) / 3)
        = (3 : ℝ) * (4 * (4 : ℝ) ^ ((1 : ℝ) / 3)) *
            ((2 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [h4pow, h10]
      _ = 12 * ((4 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * (5 : ℝ) ^ ((1 : ℝ) / 3) := by
          ring
      _ = 24 * (5 : ℝ) ^ ((1 : ℝ) / 3) := by rw [h8]; ring
  have hsgd_val : sgdSharpnessFormula 3 V Sx Seps = (208 / 15 : ℝ) * (50 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [sgdSharpnessFormula_def]
    dsimp only
    have hnn : Matrix.nuclearNorm (effectiveTeacher V Sx Seps) = 8 := by
      rw [nuclearNorm_of_svd_right (by simp) (by simp) (fun i ↦ (hσ_pos i).le) hV'_eq]
      simp [Fin.sum_univ_two]; norm_num
    have hsqrtV' : CFC.sqrt (effectiveTeacher V Sx Seps * (effectiveTeacher V Sx Seps)ᵀ) =
        Matrix.diagonal ![2, 6] := by
      have h := sqrt_mul_transpose_of_svd (L := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (R := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (σ := ![2, 6]) (by simp) (by simp)
        (fun i ↦ (hσ_pos i).le) hV'_eq
      simpa using h
    have hinvSeps : Seps⁻¹ = Matrix.diagonal ![1, 1 / 9] := by
      have h := inv_conj_diag_left (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) (by simp) ![1, 9]
        (fun i ↦ (hlamEps i).ne')
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
      rw [show Seps = Matrix.diagonal ![1, 9] from rfl, h]
      congr 1; funext i; fin_cases i <;> norm_num
    have hq :
        (Seps⁻¹ * CFC.sqrt (effectiveTeacher V Sx Seps * (effectiveTeacher V Sx Seps)ᵀ)).trace =
          8 / 3 := by
      rw [hinvSeps, hsqrtV', Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    have h50 : (5 : ℝ) ^ ((1 : ℝ) / 3) / (10 : ℝ) ^ (((3 : ℝ) - 1) / 3) =
        (50 : ℝ) ^ ((1 : ℝ) / 3) / 10 := by
      have h10_split : (10 : ℝ) ^ (((3 : ℝ) - 1) / 3) * (10 : ℝ) ^ ((1 : ℝ) / 3) = 10 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have h50_split : (5 : ℝ) ^ ((1 : ℝ) / 3) * (10 : ℝ) ^ ((1 : ℝ) / 3) =
          (50 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hpos1 : (0 : ℝ) < (10 : ℝ) ^ (((3 : ℝ) - 1) / 3) := Real.rpow_pos_of_pos (by norm_num) _
      rw [div_eq_div_iff hpos1.ne' (by norm_num)]
      calc
        (5 : ℝ) ^ ((1 : ℝ) / 3) * 10
          = (5 : ℝ) ^ ((1 : ℝ) / 3) * ((10 : ℝ) ^ (((3 : ℝ) - 1) / 3) *
              (10 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [h10_split]
        _ = ((5 : ℝ) ^ ((1 : ℝ) / 3) * (10 : ℝ) ^ ((1 : ℝ) / 3)) *
              (10 : ℝ) ^ (((3 : ℝ) - 1) / 3) := by ring
        _ = (50 : ℝ) ^ ((1 : ℝ) / 3) * (10 : ℝ) ^ (((3 : ℝ) - 1) / 3) := by rw [h50_split]
    rw [hnn, htrEps, htrX, hq]
    simp only [Nat.cast_ofNat]
    rw [show (((3 : ℝ) - 2) / 3) = (1 : ℝ) / 3 by ring, rpow_eight_one_third,
      rpow_eight_four_thirds, h50]
    norm_num; ring
  have hlt : minSharpnessFormula 3 V Sx < sgdSharpnessFormula 3 V Sx Seps := by
    rw [hmin_val, hsgd_val]
    have hnn1 : 0 ≤ 24 * (5 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hnn2 : 0 ≤ (208 / 15 : ℝ) * (50 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    rw [← pow_lt_pow_iff_left₀ hnn1 hnn2 (by norm_num : 3 ≠ 0)]
    have h5_cube : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h50_cube : ((50 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [mul_pow, mul_pow, h5_cube, h50_cube]
    norm_num
  have hmax_eig :
      maxEigOn (linearNetHessian_posSemidef W_sgd Sx).isHermitian =
        (37 / 5 : ℝ) * (50 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hspec := (theorem_max_eig_sgd_exact (dims := dims) hD V Sx Seps 1 1 ![1, 4] ![1, 9]
      ![2, 6] (fun _ ↦ 1) (by simp) (by simp) (by simp) (by simp) hlamX hlamEps hσ_pos
      (by simp [Sx]) (by simp [Seps]) (by rw [← effectiveTeacher_def]; exact hV'_eq)
      (fun _ _ _ ↦ by simp)).2
    change maxEigOn (linearNetHessian_posSemidef W_sgd Sx).isHermitian = _ at hspec
    rw [hspec]
    have hs : ∑ i : Fin 2, (![2, 6] : Fin 2 → ℝ) i = 8 := by simp [Fin.sum_univ_two]; norm_num
    have hmaxRatio : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 2 ↦ (![2, 6] : Fin 2 → ℝ) i / (![1, 9] : Fin 2 → ℝ) i) = 2 := by
      rw [sup'_fin2]
      norm_num
    have h10_mul : (2 : ℝ) * (10 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ ((1 : ℝ) / 3) =
        (50 : ℝ) ^ ((1 : ℝ) / 3) / 5 := by
      have h10_neg : (10 : ℝ) ^ (-(2 / 3 : ℝ)) = (10 : ℝ) ^ ((1 : ℝ) / 3) / 10 := by
        have hpos : (0 : ℝ) < 10 := by norm_num
        rw [eq_div_iff (by norm_num)]
        conv_lhs => arg 2; rw [← Real.rpow_one (10 : ℝ)]
        rw [← Real.rpow_add hpos]
        norm_num
      have hmul : (10 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ ((1 : ℝ) / 3) =
          (50 : ℝ) ^ ((1 : ℝ) / 3) / 10 := by
        rw [h10_neg, div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      rw [mul_assoc, hmul]
      ring
    have h5_mul : (2 : ℝ) * (10 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ (-(2 / 3 : ℝ)) =
        2 * ((50 : ℝ) ^ ((1 : ℝ) / 3) / 5) := by
      have h5_neg : (5 : ℝ) ^ (-(2 / 3 : ℝ)) = (5 : ℝ) ^ ((1 : ℝ) / 3) / 5 := by
        have hpos : (0 : ℝ) < 5 := by norm_num
        rw [eq_div_iff (by norm_num)]
        conv_lhs => arg 2; rw [← Real.rpow_one (5 : ℝ)]
        rw [← Real.rpow_add hpos]
        norm_num
      have hmul : (10 : ℝ) ^ ((1 : ℝ) / 3) * (5 : ℝ) ^ (-(2 / 3 : ℝ)) =
          (50 : ℝ) ^ ((1 : ℝ) / 3) / 5 := by
        rw [h5_neg, mul_div_assoc', ← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      rw [mul_assoc, hmul]
    rw [hs, hmaxRatio, htrEps, htrX, sup'_fin2]
    simp only [Nat.cast_ofNat]
    rw [rpow_eight_neg_two_thirds, show (((3 : ℝ) - 2) / 3) = (1 : ℝ) / 3 by ring,
      rpow_eight_one_third]
    norm_num
    rw [h10_mul, h5_mul]
    have hpos50 : (0 : ℝ) ≤ (50 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    have hcmp :
        ((1 / 4 * (50 : ℝ) ^ ((1 : ℝ) / 3) * 2 + (50 : ℝ) ^ ((1 : ℝ) / 3) / 5) * 2 +
          2 * ((50 : ℝ) ^ ((1 : ℝ) / 3) / 5) * 2) ≤
        ((1 / 4 * (50 : ℝ) ^ ((1 : ℝ) / 3) * 2 + (50 : ℝ) ^ ((1 : ℝ) / 3) / 5) * 6 +
          2 * ((50 : ℝ) ^ ((1 : ℝ) / 3) / 5) * 2 * 4) := by linarith
    rw [max_eq_right hcmp]
    ring
  have hgauss :
      (∫ ω, linearNetSharpness (gaussianInitWeights ω) Sx
        ∂gaussianInitMeasure 3 dims (fun _ ↦ 1)) = 120 := by
    rw [prop_initial_sharpness_gaussian 3 dims (fun _ ↦ 1) Sx, htrX]
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    have hprod : ∏ k ∈ Finset.Ico 1 3, (dims k : ℝ) = 4 := by
      rw [hico, Finset.prod_pair (by decide)]
      norm_num [dims]
    have hsum : ∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, ((1 : ℝ) ^ 2) = 3 := by
      simp
    rw [hprod, hsum]
    norm_num [dims]
  exact ⟨hSx_pos, hSeps_pos, hVSxV, hV'_ne, ⟨hnet_sgd, hmin_sgd⟩, hsharp_sgd, hmin_ach, hlt,
    hmax_eig, hgauss⟩

end Papers.arxiv_2602_05065

end
