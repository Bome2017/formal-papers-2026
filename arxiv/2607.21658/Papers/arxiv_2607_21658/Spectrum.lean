module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.ExactCount
public import Papers.arxiv_2607_21658.PhaseTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.Compact

/-!
# Directional Growth Spectrum and Localized Growth Rate of Lamplighter Groups

Establishes the directional growth spectrum `spectrum r β` for both ball fibers `N_{j_n}(n)` and
sphere fibers `S_{j_n}(n)` of the lamplighter group `L_F = F ≀ ℤ`,
documents the Case-1 boundary erratum at `|β| = 1` when `|j_n| = n + 1` (requiring `|j_n| ≤ n`
eventually when `|β| = 1`), derives the line-59 supremum identity
`log (Group.growthRate (stdGenFinset F)) = sSup (spectrum r '' [-1, 1])`, proves that
`L_F` has exponential word growth with rate `omega r = (1 + √(1 + 4r)) / 2` for both ball and
spherical growth, and proves exact localization of maximal-rate fibers at `±betaBar r`.

## Main declarations

* `Papers.arxiv_2607_21658.eventually_abs_le_of_tendsto_abs_lt_one`,
  `Papers.arxiv_2607_21658.abs_floor_mul_le`,
  `Papers.arxiv_2607_21658.tendsto_floor_mul_div`.
* `Papers.arxiv_2607_21658.tendsto_log_fiberCount_div`,
  `Papers.arxiv_2607_21658.tendsto_rpow_inv_fiberCount`,
  `Papers.arxiv_2607_21658.tendsto_log_sphereFiberCount_div`,
  `Papers.arxiv_2607_21658.tendsto_rpow_inv_sphereFiberCount`,
  `Papers.arxiv_2607_21658.hasDirectionalGrowthSpectrum_lamplighter`.
* `Papers.arxiv_2607_21658.fiberCount_add_one_eq_zero`,
  `Papers.arxiv_2607_21658.not_tendsto_rpow_inv_fiberCount_add_one`,
  `Papers.arxiv_2607_21658.not_tendsto_rpow_inv_sphereFiberCount_add_one`.
* `Papers.arxiv_2607_21658.growthRate_stdGenFinset`,
  `Papers.arxiv_2607_21658.log_growthRate_stdGenFinset_eq_sSup_spectrum`,
  `Papers.arxiv_2607_21658.tendsto_wordGrowth_rpow_inv_lamplighter`,
  `Papers.arxiv_2607_21658.tendsto_sphericalGrowth_rpow_inv_lamplighter`,
  `Papers.arxiv_2607_21658.hasExponentialGrowth_lamplighter`.
* `Papers.arxiv_2607_21658.tendsto_rpow_inv_fiberCount_eq_omega_iff_abs`,
  `Papers.arxiv_2607_21658.tendsto_rpow_inv_fiberCount_eq_omega_iff_of_tendsto`,
  `Papers.arxiv_2607_21658.tendsto_abs_div_betaBar_of_max_fiberCount`.

## Source correspondence

Corresponds to Section 1 (line 59, `\label{thm:spectrum}` lines 75–86) and Section 4 (proof of
`\label{thm:spectrum}` lines 278–286, `\label{cor:growth}` lines 320–327) of `arXiv:2607.21658v1`.

## Formalization Notes

At the boundary `|β| = 1`, Theorem `\label{thm:spectrum}` states that the limit holds for every
integer sequence `j_n / n → ±1`, whereas `j_n = ±(n + 1)` satisfies `j_n / n → ±1` while
`N_{±(n + 1)}(n) = 0` for all `n` (so `N_{j_n}(n)^{1/n} → 0 ≠ 1 = exp (I_r(±1))`). Repair: add
the hypothesis `∀ᶠ n in atTop, |j n| ≤ (n : ℤ)` for `β ∈ [-1, 1]` (automatic for `|β| < 1` and
for `j_n = ⌊β n⌋`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Boundary and Sequence Helpers -/

section SequenceHelpers

/-- Any sequence `j_n / n → β` with `|β| < 1` eventually satisfies `|j_n| ≤ n`. -/
theorem eventually_abs_le_of_tendsto_abs_lt_one {β : ℝ} (hβ : |β| < 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    ∀ᶠ n in atTop, |j n| ≤ (n : ℤ) := by
  have habs : Tendsto (fun n : ℕ ↦ |(j n : ℝ) / (n : ℝ)|) atTop (𝓝 |β|) :=
    (continuous_abs.tendsto β).comp hj
  filter_upwards [habs.eventually (Iio_mem_nhds hβ), eventually_ge_atTop 1] with n hlt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [abs_div, abs_of_pos hn_pos, div_lt_one hn_pos] at hlt
  exact_mod_cast hlt.le

/-- For `β ∈ [-1, 1]` and every `n : ℕ`, `|⌊β * n⌋| ≤ n`. -/
theorem abs_floor_mul_le {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    |⌊β * (n : ℝ)⌋| ≤ (n : ℤ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlow : ((-(n : ℤ) : ℤ) : ℝ) ≤ β * (n : ℝ) := by
    push_cast
    nlinarith [hβ.1]
  have hupp : β * (n : ℝ) ≤ (n : ℝ) := by nlinarith [hβ.2]
  have hle : ⌊β * (n : ℝ)⌋ ≤ (n : ℤ) :=
    Int.floor_le_iff.mpr (by rw [Int.cast_natCast]; linarith)
  exact abs_le.mpr ⟨Int.le_floor.mpr hlow, hle⟩

/-- For every `β : ℝ`, `⌊β * n⌋ / n → β` as `n → ∞`. -/
theorem tendsto_floor_mul_div (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊β * (n : ℝ)⌋ : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
  have hlow : Tendsto (fun n : ℕ ↦ β - (n : ℝ)⁻¹) atTop (𝓝 β) := by
    simpa using (tendsto_const_nhds (x := β)).sub tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hdiv := div_lt_div_of_pos_right (Int.sub_one_lt_floor (β * (n : ℝ))) hn_pos
    rw [sub_div, mul_div_cancel_right₀ _ hn_pos.ne', one_div] at hdiv
    exact hdiv.le
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hdiv := div_le_div_of_nonneg_right (Int.floor_le (β * (n : ℝ))) hn_pos.le
    rwa [mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv

end SequenceHelpers

/-! ### 2. Private Asymptotic and Variational Helpers -/

section PrivateHelpers

private lemma tendsto_log_add_one_div :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine (hlog.comp hshift).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp only [Function.comp_apply, pow_one, one_mul]
  ring_nf

private lemma tendsto_log_div_zero_of_le_poly {a : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (d : ℕ)
    (ha : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ C * ((n : ℝ) + 1) ^ d) :
    Tendsto (fun n : ℕ ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log C)).mul tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ (d : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (d : ℝ))).mul tendsto_log_add_one_div
  have hupp : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ) +
      (d : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [ha, eventually_ge_atTop 1] with n hn _
    exact div_nonneg (Real.log_nonneg hn.1) (Nat.cast_nonneg n)
  · filter_upwards [ha, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog := Real.log_le_log (zero_lt_one.trans_le hn.1) hn.2
    rw [Real.log_mul hC.ne' (pow_ne_zero d (by positivity : ((n : ℝ) + 1) ≠ 0)),
      Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    rwa [add_div, mul_div_assoc] at hdiv

private lemma tendsto_rpow_inv_one_of_le_poly {a : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (d : ℕ)
    (ha : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ C * ((n : ℝ) + 1) ^ d) :
    Tendsto (fun n : ℕ ↦ a n ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (a n) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_log_div_zero_of_le_poly hC d ha)
  refine hexp.congr' ?_
  filter_upwards [ha] with n hn
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn.1), div_eq_mul_inv]

private lemma rpow_inv_tendsto_of_log_div_tendsto {a : ℕ → ℕ} {L : ℝ}
    (ha : ∀ᶠ n in atTop, 1 ≤ a n)
    (hlog : Tendsto (fun n : ℕ ↦ Real.log (a n : ℝ) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp L)) := by
  refine ((Real.continuous_exp.tendsto L).comp hlog).congr' ?_
  filter_upwards [ha] with n hn
  have hpos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast hn
  rw [Function.comp_apply, Real.rpow_def_of_pos hpos, div_eq_mul_inv]

private lemma tendsto_natCast_add_div_self (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) / (n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + c * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_nhds_zero_nat)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

private lemma tendsto_self_div_natCast_add (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + c)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_add_div_self c).inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun n ↦ inv_div _ _

private lemma tendsto_natAbs_div_add {β : ℝ} {j : ℕ → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ ((j n).natAbs : ℝ) / ((n : ℝ) + c)) atTop (𝓝 |β|) := by
  have hmul := ((continuous_abs.tendsto β).comp hj).mul (tendsto_self_div_natCast_add c)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnc_pos : (0 : ℝ) < (n : ℝ) + c := by linarith
  rw [Function.comp_apply, abs_div, abs_of_pos hn_pos, Nat.cast_natAbs, Int.cast_abs]
  field_simp [hn_pos.ne', hnc_pos.ne']

private lemma fiberCount_eq_natAbs {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom j n =
      fiberCount (stdGenFinset F) cursorHom (j.natAbs : ℤ) n := by
  rcases le_total 0 j with hj | hj
  · rw [Int.natAbs_of_nonneg hj]
  · rw [Int.ofNat_natAbs_of_nonpos hj, fiberCount_neg_lamplighter]

private lemma sphereFiberCount_eq_natAbs {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    sphereFiberCount (stdGenFinset F) cursorHom j n =
      sphereFiberCount (stdGenFinset F) cursorHom (j.natAbs : ℤ) n := by
  rcases le_total 0 j with hj | hj
  · rw [Int.natAbs_of_nonneg hj]
  · rw [Int.ofNat_natAbs_of_nonpos hj, sphereFiberCount_neg_lamplighter]

private lemma spectrum_abs (r β : ℝ) : spectrum r |β| = spectrum r β := by
  rcases le_total 0 β with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, spectrum_neg]

private lemma optPoint_fst_pos {r b : ℝ} (hr : 0 < r) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 < (optPoint r b).1 := by
  by_cases hle : b ≤ betaStar r
  · rw [optPoint_of_le_betaStar hle]
    exact div_pos (by linarith [hb.1]) (by linarith [uCrit_pos hr])
  · rw [optPoint_of_betaStar_le hr (not_le.mp hle).le]
    exact (betaStar_pos hr).trans (not_le.mp hle)

private lemma optPoint_snd_pos {r b : ℝ} (hr : 0 < r) (hb : b ∈ Ico (0 : ℝ) 1) :
    0 < (optPoint r b).2 := by
  by_cases hle : b ≤ betaStar r
  · rw [optPoint_of_le_betaStar hle]
    exact div_pos (mul_pos (by linarith [hb.1]) (uCrit_pos hr)) (by linarith [uCrit_pos hr])
  · rw [optPoint_of_betaStar_le hr (not_le.mp hle).le]
    exact sub_pos.mpr hb.2

private lemma optPoint_snd_lt_fst {r b : ℝ} (hr : 0 < r) (hb : b ∈ Icc (0 : ℝ) 1) :
    (optPoint r b).2 < (optPoint r b).1 := by
  by_cases hle : b ≤ betaStar r
  · rw [optPoint_of_le_betaStar hle]
    have hu0 : 0 < uCrit r := uCrit_pos hr
    have hu1 : uCrit r < 1 := uCrit_lt_one hr
    refine div_lt_div_of_pos_right ?_ (by linarith)
    nlinarith [hb.1]
  · rw [optPoint_of_betaStar_le hr (not_le.mp hle).le]
    have hb_half : (1 : ℝ) / 2 < b := (half_lt_betaStar hr).trans (not_le.mp hle)
    dsimp only; linarith

private lemma optPoint_budget_eq {r b : ℝ} (hr : 0 < r) :
    (optPoint r b).2 + 2 * (optPoint r b).1 - b = 1 := by
  by_cases hle : b ≤ betaStar r
  · rw [optPoint_of_le_betaStar hle]
    have h2u : 2 + uCrit r ≠ 0 := by linarith [uCrit_pos hr]
    dsimp only; field_simp [h2u]; ring
  · rw [optPoint_of_betaStar_le hr (not_le.mp hle).le]
    dsimp only; ring

private lemma log_fiberCount_upper_tendsto {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) ∧
      ∀ᶠ n in atTop,
        Real.log (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ) ≤ U n := by
  let r : ℕ := Fintype.card F - 1
  have hr_nat : 1 ≤ r := one_le_card_sub_one (F := F)
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_nat
  let U : ℕ → ℝ := fun n ↦
    Real.log ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) / (n : ℝ) +
      ((n : ℝ) + 2) / (n : ℝ) * spectrum (r : ℝ) (((j n).natAbs : ℝ) / ((n : ℝ) + 2))
  refine ⟨U, ?_, ?_⟩
  · have hpoly : Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) / (n : ℝ))
        atTop (𝓝 0) := by
      refine tendsto_log_div_zero_of_le_poly (C := (r : ℝ) ^ 2) (by positivity) 3 ?_
      filter_upwards with n
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nat
      have hlo : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 := by
        simpa using mul_le_mul (one_le_pow₀ h1 (n := 3)) (one_le_pow₀ hr1 (n := 2))
          zero_le_one (by positivity)
      exact ⟨hlo, by rw [mul_comm]⟩
    have hspec :
        Tendsto (fun n : ℕ ↦ spectrum (r : ℝ) (((j n).natAbs : ℝ) / ((n : ℝ) + 2)))
          atTop (𝓝 (spectrum (r : ℝ) β)) := by
      rw [← spectrum_abs (r : ℝ) β]
      exact ((continuous_spectrum hr).tendsto |β|).comp (tendsto_natAbs_div_add (by norm_num) hj)
    simpa [U] using hpoly.add ((tendsto_natCast_add_div_self 2).mul hspec)
  · filter_upwards [hj_le, eventually_ge_atTop 1] with n hjn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpos_fc : (0 : ℝ) < (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) := by
      exact_mod_cast one_le_fiberCount_lamplighter (F := F) hjn
    have hbound := fiberCount_cast_le_exp_spectrum (F := F) (j n).natAbs n
    rw [← fiberCount_eq_natAbs (F := F) (j n) n] at hbound
    have hlog := Real.log_le_log hpos_fc hbound
    rw [Real.log_mul (by positivity : ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) ≠ 0)
      (Real.exp_pos _).ne', Real.log_exp] at hlog
    calc Real.log (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ)
        ≤ (Real.log ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) +
            (n + 2 : ℝ) * spectrum (r : ℝ) (((j n).natAbs : ℝ) / ((n : ℝ) + 2))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = U n := by dsimp only [U]; ring

private lemma log_sphereFiberCount_lower_tendsto {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) ∧
      ∀ᶠ n in atTop,
        L n ≤ Real.log (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ) := by
  let r : ℕ := Fintype.card F - 1
  have hr_nat : 1 ≤ r := one_le_card_sub_one (F := F)
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_nat
  rcases eq_or_lt_of_le (abs_le.mpr hβ) with hbd | hlt
  · have hspec0 : spectrum (r : ℝ) β = 0 := by
      rcases abs_eq zero_le_one |>.mp hbd with rfl | rfl
      · exact spectrum_one hr
      · exact spectrum_neg_one hr
    refine ⟨fun _ ↦ 0, by rw [hspec0]; exact tendsto_const_nhds, ?_⟩
    filter_upwards [hj_le, eventually_ge_atTop 3] with n hjn hn3
    exact div_nonneg (Real.log_nonneg (by
      exact_mod_cast one_le_sphereFiberCount_lamplighter hn3 hjn)) (Nat.cast_nonneg n)
  · have hb_ico : |β| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg β, hlt⟩
    have hb_icc : |β| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg β, hlt.le⟩
    let ℓOpt : ℝ := (optPoint (r : ℝ) |β|).1
    let uOpt : ℝ := (optPoint (r : ℝ) |β|).2
    have hℓ_pos : 0 < ℓOpt := optPoint_fst_pos hr hb_icc
    have hu_lt_ℓ : uOpt < ℓOpt := optPoint_snd_lt_fst hr hb_icc
    have hb_le_ℓ : |β| ≤ ℓOpt :=
      (mem_variationalPolytope_iff.mp (optPoint_mem_variationalPolytope hr hb_icc)).1
    have hbud_eq : uOpt + 2 * ℓOpt - |β| = 1 := optPoint_budget_eq hr
    let jAbs : ℕ → ℕ := fun n ↦ (j n).natAbs
    let ePlus : ℕ → ℕ := fun n ↦ ⌈ℓOpt * (n : ℝ)⌉₊ - jAbs n
    let L : ℕ → ℕ := fun n ↦ jAbs n + ePlus n
    let f : ℕ → ℕ := fun n ↦ forcedEndCount 0 (ePlus n)
    let M : ℕ → ℕ := fun n ↦ L n + 1 - f n
    let k₀ : ℕ → ℕ := fun n ↦ n + jAbs n - 2 * L n - f n
    have hjAbs_tend : Tendsto (fun n : ℕ ↦ (jAbs n : ℝ) / (n : ℝ)) atTop (𝓝 |β|) := by
      simpa [jAbs] using tendsto_natAbs_div_add (c := 0) le_rfl hj
    have hceil_tend : Tendsto (fun n : ℕ ↦ (⌈ℓOpt * (n : ℝ)⌉₊ : ℝ) / (n : ℝ)) atTop (𝓝 ℓOpt) := by
      have hupp : Tendsto (fun n : ℕ ↦ ℓOpt + (n : ℝ)⁻¹) atTop (𝓝 ℓOpt) := by
        simpa using (tendsto_const_nhds (x := ℓOpt)).add tendsto_inv_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        exact (le_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))).mpr (Nat.le_ceil _)
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hdiv := div_lt_div_of_pos_right
          (Nat.ceil_lt_add_one (mul_nonneg hℓ_pos.le hn_pos.le)) hn_pos
        rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne', one_div] at hdiv
        exact hdiv.le
    have hL_tend : Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 ℓOpt) := by
      have hmax := hjAbs_tend.max hceil_tend
      rw [max_eq_right hb_le_ℓ] at hmax
      refine hmax.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hL_nat : L n = max (jAbs n) ⌈ℓOpt * (n : ℝ)⌉₊ := by dsimp only [L, ePlus]; omega
      have hL_real : (L n : ℝ) = max (jAbs n : ℝ) (⌈ℓOpt * (n : ℝ)⌉₊ : ℝ) := by
        rw [hL_nat]; exact_mod_cast Monotone.map_max (fun _ _ h ↦ Nat.cast_le.mpr h)
      rw [hL_real, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        max_mul_of_nonneg _ _ (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hf_tend : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards with n
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by exact_mod_cast forcedEndCount_le_two 0 (ePlus n))
        (Nat.cast_nonneg n)
    have hM_tend : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 ℓOpt) := by
      have hlin := (hL_tend.add tendsto_inv_atTop_nhds_zero_nat).sub hf_tend
      rw [add_zero, sub_zero] at hlin
      refine hlin.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hf_le_L1 : f n ≤ L n + 1 := by
        have := forcedEndCount_le_add 0 (ePlus n); dsimp only [f, L]; omega
      have hM_cast : (M n : ℝ) = (L n : ℝ) + 1 - (f n : ℝ) := by
        dsimp only [M]; rw [Nat.cast_sub hf_le_L1, Nat.cast_add, Nat.cast_one]
      rw [hM_cast]; field_simp [hn0]
    have hbud_nat : ∀ᶠ n in atTop, 2 * L n + f n ≤ n + jAbs n := by
      have hbud_tend :
          Tendsto (fun n : ℕ ↦ (2 * (L n : ℝ) + (f n : ℝ) - (jAbs n : ℝ)) / (n : ℝ))
            atTop (𝓝 (1 - uOpt)) := by
        have ht := (((tendsto_const_nhds (x := (2 : ℝ))).mul hL_tend).add hf_tend).sub hjAbs_tend
        rw [show (2 * ℓOpt + 0 - |β| : ℝ) = 1 - uOpt by linarith] at ht
        refine ht.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      have hu_pos : 0 < uOpt := optPoint_snd_pos hr hb_ico
      filter_upwards [hbud_tend.eventually (Iio_mem_nhds (by linarith : 1 - uOpt < 1)),
        eventually_ge_atTop 1] with n hlt hn1
      rw [div_lt_one (by exact_mod_cast hn1)] at hlt
      exact_mod_cast (by linarith : (2 * L n + f n : ℝ) < (n + jAbs n : ℝ)).le
    have hk₀_tend : Tendsto (fun n : ℕ ↦ (k₀ n : ℝ) / (n : ℝ)) atTop (𝓝 uOpt) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add hjAbs_tend).sub
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hL_tend).add hf_tend)
      rw [show (1 + |β| - (2 * ℓOpt + 0) : ℝ) = uOpt by linarith] at ht
      refine ht.congr' ?_
      filter_upwards [hbud_nat, eventually_ge_atTop 1] with n hbn hn1
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have h1 : 2 * L n ≤ n + jAbs n := by omega
      have h2 : f n ≤ n + jAbs n - 2 * L n := by omega
      have hk_cast : (k₀ n : ℝ) = (n : ℝ) + (jAbs n : ℝ) - (2 * (L n : ℝ) + (f n : ℝ)) := by
        dsimp only [k₀]; rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
      rw [hk_cast]; field_simp [hn0]
    have hkM_nat : ∀ᶠ n in atTop, k₀ n ≤ M n := by
      filter_upwards [(hM_tend.sub hk₀_tend).eventually (Ioi_mem_nhds (sub_pos.mpr hu_lt_ℓ)),
        eventually_ge_atTop 1] with n hgt hn1
      have hlt_nat : (k₀ n : ℝ) < (M n : ℝ) :=
        (div_lt_div_iff_of_pos_right (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))).mp (by linarith)
      exact_mod_cast hlt_nat.le
    have hM_log_tend : Tendsto (fun n : ℕ ↦ Real.log ((M n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_log_div_zero_of_le_poly (C := ℓOpt + 2) (by positivity) 1 ?_
      filter_upwards [hM_tend.eventually (Iio_mem_nhds (by linarith : ℓOpt < ℓOpt + 1)),
        eventually_ge_atTop 1] with n hlt hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hM_le : (M n : ℝ) ≤ (ℓOpt + 1) * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hlt).le
      refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (M n)], ?_⟩
      rw [pow_one]; nlinarith
    let Low : ℕ → ℝ := fun n ↦
      ((M n : ℝ) / (n : ℝ)) * lampEntropy (r : ℝ) ((k₀ n : ℝ) / (M n : ℝ)) -
        Real.log ((M n : ℝ) + 1) / (n : ℝ)
    refine ⟨Low, ?_, ?_⟩
    · have hratio : Tendsto (fun n : ℕ ↦ (k₀ n : ℝ) / (M n : ℝ)) atTop (𝓝 (uOpt / ℓOpt)) := by
        refine (hk₀_tend.div hM_tend hℓ_pos.ne').congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        rw [Pi.div_apply]
        field_simp [hn0]
      have hent := ((continuous_lampEntropy (r : ℝ)).tendsto (uOpt / ℓOpt)).comp hratio
      have hmain := (hM_tend.mul hent).sub hM_log_tend
      have hval : ℓOpt * lampEntropy (r : ℝ) (uOpt / ℓOpt) - 0 = spectrum (r : ℝ) β := by
        rw [sub_zero, ← variationalFunctional_of_ne_zero hℓ_pos.ne']
        change variationalFunctional (r : ℝ) (optPoint (r : ℝ) |β|) = spectrum (r : ℝ) β
        rw [variationalFunctional_optPoint hr hb_icc, spectrum_abs]
      simpa [Low, hval] using hmain
    · filter_upwards [hbud_nat, hkM_nat, eventually_ge_atTop 1] with n hbn hkM hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hM_pos : 0 < M n := one_le_interiorSiteCount (jAbs n) 0 (ePlus n)
      have hbud_eq_nat : 2 * (jAbs n + 0 + ePlus n) + f n + k₀ n = n + jAbs n := by
        dsimp only [L, k₀] at hbn ⊢; omega
      have hsf_nat := le_sphereFiberCount_of_fiberTerm (F := F) (j := jAbs n) (eMinus := 0)
        (ePlus := ePlus n) (k := k₀ n) (n := n) hkM hbud_eq_nat
      have hchoose_le : ((M n).choose (k₀ n) : ℝ) * (r : ℝ) ^ (k₀ n) ≤
          (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) := by
        rw [sphereFiberCount_eq_natAbs]
        have hle : (r : ℝ) ^ f n * ((M n).choose (k₀ n) : ℝ) * (r : ℝ) ^ (k₀ n) ≤
            (sphereFiberCount (stdGenFinset F) cursorHom (jAbs n : ℤ) n : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hsf_nat
          dsimp only [r, jAbs, L, f, M] at h ⊢; push_cast at h; simpa [mul_assoc] using h
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ f n :=
          one_le_pow₀ (by exact_mod_cast hr_nat : (1 : ℝ) ≤ (r : ℝ))
        have hmul := le_mul_of_one_le_left
          (by positivity : 0 ≤ ((M n).choose (k₀ n) : ℝ) * (r : ℝ) ^ (k₀ n)) h1
        linarith
      have hexp_le := (exp_lampEntropy_div_le_choose_mul_pow hr_nat hM_pos hkM).trans hchoose_le
      have hlog := Real.log_le_log (by positivity) hexp_le
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
      calc Low n =
            ((M n : ℝ) * lampEntropy (r : ℝ) ((k₀ n : ℝ) / (M n : ℝ)) -
              Real.log ((M n : ℝ) + 1)) / (n : ℝ) := by dsimp only [Low]; ring
        _ ≤ Real.log (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog hn_pos.le

private lemma exists_spectral_gap_betaBar {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      ε / 2 ≤ dist x (betaBar r) → spectrum r x ≤ Real.log (omega r) - δ := by
  let K : Set ℝ := Icc (0 : ℝ) 1 \ Metric.ball (betaBar r) (ε / 2)
  by_cases hne : K.Nonempty
  · have hK_cpt : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_cpt.exists_isMaxOn hne (continuous_spectrum hr).continuousOn
    have hx₀_icc : x₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx₀K.1.1], hx₀K.1.2⟩
    have hx₀_ne : x₀ ≠ betaBar r := fun heq ↦
      hx₀K.2 (by rw [heq]; exact Metric.mem_ball_self (half_pos hε))
    have hx₀_ne_neg : x₀ ≠ -betaBar r := by linarith [betaBar_pos hr, hx₀K.1.1]
    have hlt : spectrum r x₀ < Real.log (omega r) := by
      refine lt_of_le_of_ne (spectrum_le_log_omega hr hx₀_icc) fun heq ↦ ?_
      rcases (spectrum_eq_log_omega_iff hr hx₀_icc).mp heq with h | h
      · exact hx₀_ne h
      · exact hx₀_ne_neg h
    refine ⟨Real.log (omega r) - spectrum r x₀, sub_pos.mpr hlt, fun x hx hdist ↦ ?_⟩
    have hle : spectrum r x ≤ spectrum r x₀ :=
      isMaxOn_iff.mp hx₀_max x ⟨hx, by simpa [Metric.mem_ball] using hdist⟩
    linarith
  · exact ⟨1, zero_lt_one, fun x hx hdist ↦
      False.elim (hne ⟨x, hx, by simpa [Metric.mem_ball] using hdist⟩)⟩

private lemma log_sphereFiberCount_div_le_fiberCount {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {j : ℕ → ℤ} (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    ∀ᶠ n in atTop,
      Real.log (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ) ≤
        Real.log (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ) := by
  filter_upwards [hj_le, eventually_ge_atTop 3] with n hjn hn3
  have h1 : 1 ≤ sphereFiberCount (stdGenFinset F) cursorHom (j n) n :=
    one_le_sphereFiberCount_lamplighter hn3 hjn
  have hs_le : (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ≤
      (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) := by
    exact_mod_cast sphereFiberCount_le_fiberCount (stdGenFinset F) cursorHom (j n) n
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast h1) hs_le)
    (Nat.cast_nonneg n)

end PrivateHelpers

/-! ### 3. Directional Growth Spectrum and Boundary Erratum -/

section SpectrumTheorems

/-- Repaired directional growth spectrum: for any `β ∈ [-1, 1]` and
integer sequence `j_n / n → β` with `|j_n| ≤ n` eventually, `log N_{j_n}(n) / n → I_r(β)`. -/
theorem tendsto_log_fiberCount_div {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    Tendsto (fun n : ℕ ↦
        Real.log (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ))
      atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) := by
  obtain ⟨U, hU_tend, hU_le⟩ := log_fiberCount_upper_tendsto (F := F) hj hj_le
  obtain ⟨L, hL_tend, hL_le⟩ := log_sphereFiberCount_lower_tendsto (F := F) hβ hj hj_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ hU_le
  filter_upwards [hL_le, log_sphereFiberCount_div_le_fiberCount (F := F) hj_le] with n hL hle
  exact hL.trans hle

/-- Repaired directional growth spectrum for sphere fibers:
`log S_{j_n}(n) / n → I_r(β)` when `j_n / n → β ∈ [-1, 1]` and `|j_n| ≤ n` eventually. -/
theorem tendsto_log_sphereFiberCount_div {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    Tendsto (fun n : ℕ ↦
        Real.log (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ))
      atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) := by
  obtain ⟨U, hU_tend, hU_le⟩ := log_fiberCount_upper_tendsto (F := F) hj hj_le
  obtain ⟨L, hL_tend, hL_le⟩ := log_sphereFiberCount_lower_tendsto (F := F) hβ hj hj_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend hL_le ?_
  filter_upwards [hU_le, log_sphereFiberCount_div_le_fiberCount (F := F) hj_le] with n hU hle
  exact hle.trans hU

/-- Exponential directional growth spectrum for ball fibers:
`N_{j_n}(n)^{1/n} → exp (I_r(β))` when `j_n / n → β ∈ [-1, 1]` and `|j_n| ≤ n` eventually. -/
theorem tendsto_rpow_inv_fiberCount {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    Tendsto (fun n : ℕ ↦ (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β))) :=
  rpow_inv_tendsto_of_log_div_tendsto
    (hj_le.mono fun _ hjn ↦ one_le_fiberCount_lamplighter (F := F) hjn)
    (tendsto_log_fiberCount_div (F := F) hβ hj hj_le)

/-- Exponential directional growth spectrum for sphere fibers:
`S_{j_n}(n)^{1/n} → exp (I_r(β))` when `j_n / n → β ∈ [-1, 1]` and `|j_n| ≤ n` eventually. -/
theorem tendsto_rpow_inv_sphereFiberCount {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ)) :
    Tendsto (fun n : ℕ ↦ (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β))) := by
  refine rpow_inv_tendsto_of_log_div_tendsto ?_
    (tendsto_log_sphereFiberCount_div (F := F) hβ hj hj_le)
  filter_upwards [hj_le, eventually_ge_atTop 3] with n hjn hn3
  exact one_le_sphereFiberCount_lamplighter hn3 hjn

/-- Unconditional logarithmic spectrum on `|β| < 1` for ball fibers. -/
theorem tendsto_log_fiberCount_div_of_abs_lt_one {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : |β| < 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦
        Real.log (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ))
      atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) :=
  tendsto_log_fiberCount_div (abs_le.mp hβ.le) hj (eventually_abs_le_of_tendsto_abs_lt_one hβ hj)

/-- Unconditional exponential spectrum on `|β| < 1` for ball fibers. -/
theorem tendsto_rpow_inv_fiberCount_of_abs_lt_one {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : |β| < 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β))) :=
  tendsto_rpow_inv_fiberCount (abs_le.mp hβ.le) hj (eventually_abs_le_of_tendsto_abs_lt_one hβ hj)

/-- Unconditional logarithmic spectrum on `|β| < 1` for sphere fibers. -/
theorem tendsto_log_sphereFiberCount_div_of_abs_lt_one {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {β : ℝ} (hβ : |β| < 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦
        Real.log (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) / (n : ℝ))
      atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) :=
  tendsto_log_sphereFiberCount_div (abs_le.mp hβ.le) hj
    (eventually_abs_le_of_tendsto_abs_lt_one hβ hj)

/-- Unconditional exponential spectrum on `|β| < 1` for sphere fibers. -/
theorem tendsto_rpow_inv_sphereFiberCount_of_abs_lt_one {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {β : ℝ} (hβ : |β| < 1) {j : ℕ → ℤ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ (sphereFiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β))) :=
  tendsto_rpow_inv_sphereFiberCount (abs_le.mp hβ.le) hj
    (eventually_abs_le_of_tendsto_abs_lt_one hβ hj)

/-- Logarithmic directional growth spectrum along the floor sequence `⌊β n⌋` for all
`β ∈ [-1, 1]`. -/
theorem tendsto_log_fiberCount_floor_div {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        Real.log (fiberCount (stdGenFinset F) cursorHom ⌊β * (n : ℝ)⌋ n : ℝ) / (n : ℝ))
      atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) :=
  tendsto_log_fiberCount_div hβ (tendsto_floor_mul_div β)
    (Filter.Eventually.of_forall (abs_floor_mul_le hβ))

/-- `(L_F, stdGenFinset F, cursorHom)` has directional growth spectrum
`spectrum (Fintype.card F - 1)`. -/
theorem hasDirectionalGrowthSpectrum_lamplighter {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    HasDirectionalGrowthSpectrum (stdGenFinset F) cursorHom
      (spectrum ((Fintype.card F - 1 : ℕ) : ℝ)) := by
  rw [hasDirectionalGrowthSpectrum_def]
  exact fun _ hβ ↦ tendsto_log_fiberCount_floor_div hβ

/-- Exponential directional growth spectrum along `⌊β n⌋` for ball fibers. -/
theorem tendsto_rpow_inv_fiberCount_floor {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        (fiberCount (stdGenFinset F) cursorHom ⌊β * (n : ℝ)⌋ n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β))) :=
  tendsto_rpow_inv_fiberCount hβ (tendsto_floor_mul_div β)
    (Filter.Eventually.of_forall (abs_floor_mul_le hβ))

/-- Logarithmic directional growth spectrum along `⌊β n⌋` for sphere fibers. -/
theorem tendsto_log_sphereFiberCount_floor_div {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        Real.log (sphereFiberCount (stdGenFinset F) cursorHom ⌊β * (n : ℝ)⌋ n : ℝ) / (n : ℝ))
      atTop (𝓝 (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β)) :=
  tendsto_log_sphereFiberCount_div hβ (tendsto_floor_mul_div β)
    (Filter.Eventually.of_forall (abs_floor_mul_le hβ))

/-- Exponential directional growth spectrum along `⌊β n⌋` for sphere fibers. -/
theorem tendsto_rpow_inv_sphereFiberCount_floor {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        (sphereFiberCount (stdGenFinset F) cursorHom ⌊β * (n : ℝ)⌋ n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) β))) :=
  tendsto_rpow_inv_sphereFiberCount hβ (tendsto_floor_mul_div β)
    (Filter.Eventually.of_forall (abs_floor_mul_le hβ))

/-- Case-1 erratum witness at `β = 1`: `N_{n + 1}(n) = 0` for all `n : ℕ`. -/
theorem fiberCount_add_one_eq_zero {F : Type*} [Group F] [Fintype F] (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom ((n : ℤ) + 1) n = 0 := by
  refine fiberCount_eq_zero_of_lt_abs
    (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) ?_
  have hnn : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
  rw [abs_of_nonneg hnn]
  omega

/-- Case-1 erratum witness at `β = -1`: `N_{-(n + 1)}(n) = 0` for all `n : ℕ`. -/
theorem fiberCount_neg_add_one_eq_zero {F : Type*} [Group F] [Fintype F] (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom (-((n : ℤ) + 1)) n = 0 := by
  rw [fiberCount_neg_lamplighter, fiberCount_add_one_eq_zero]

/-- Disproof of the unguarded `|β| = 1` exponential limit in `\label{thm:spectrum}` for
`j_n = n + 1`: `j_n / n → 1`, yet `N_{j_n}(n)^{1/n} = 0` does not tend to `exp(I_r(1)) = 1`. -/
theorem not_tendsto_rpow_inv_fiberCount_add_one {F : Type*} [Group F] [Fintype F] [Nontrivial F] :
    Tendsto (fun n : ℕ ↦ (((n : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦
          (fiberCount (stdGenFinset F) cursorHom ((n : ℤ) + 1) n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) 1))) := by
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  refine ⟨by simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using
      tendsto_natCast_add_div_self 1, fun h ↦ ?_⟩
  have hzero :
      Tendsto (fun n : ℕ ↦
          (fiberCount (stdGenFinset F) cursorHom ((n : ℤ) + 1) n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    rw [fiberCount_add_one_eq_zero, Nat.cast_zero, Real.zero_rpow hn0]
  have heq := tendsto_nhds_unique h hzero
  rw [spectrum_one hr, Real.exp_zero] at heq
  norm_num at heq

/-- Disproof of the unguarded `|β| = 1` exponential limit for sphere fibers with `j_n = n + 1`. -/
theorem not_tendsto_rpow_inv_sphereFiberCount_add_one {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    ¬ Tendsto (fun n : ℕ ↦
        (sphereFiberCount (stdGenFinset F) cursorHom ((n : ℤ) + 1) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) 1))) := by
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  intro h
  have hzero : Tendsto (fun n : ℕ ↦
      (sphereFiberCount (stdGenFinset F) cursorHom ((n : ℤ) + 1) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hle := sphereFiberCount_le_fiberCount (stdGenFinset F) cursorHom ((n : ℤ) + 1) n
    rw [fiberCount_add_one_eq_zero] at hle
    rw [Nat.le_zero.mp hle, Nat.cast_zero, Real.zero_rpow (inv_ne_zero (by positivity))]
  have heq := tendsto_nhds_unique h hzero
  rw [spectrum_one hr, Real.exp_zero] at heq; norm_num at heq

/-- Disproof of the unguarded `β = -1` exponential limit for ball fibers with `j_n = -(n + 1)`. -/
theorem not_tendsto_rpow_inv_fiberCount_neg_add_one {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    Tendsto (fun n : ℕ ↦ (-((n : ℤ) + 1) : ℝ) / (n : ℝ)) atTop (𝓝 (-1)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          (fiberCount (stdGenFinset F) cursorHom (-((n : ℤ) + 1)) n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) (-1)))) := by
  refine ⟨((tendsto_natCast_add_div_self 1).neg).congr fun n ↦ by push_cast; ring, fun h ↦ ?_⟩
  simp_rw [fiberCount_neg_lamplighter, spectrum_neg] at h
  exact (not_tendsto_rpow_inv_fiberCount_add_one (F := F)).2 h

/-- Disproof of the unguarded `β = -1` exponential limit for sphere fibers with
`j_n = -(n + 1)`. -/
theorem not_tendsto_rpow_inv_sphereFiberCount_neg_add_one {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    ¬ Tendsto (fun n : ℕ ↦
        (sphereFiberCount (stdGenFinset F) cursorHom (-((n : ℤ) + 1)) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) (-1)))) := by
  simp_rw [sphereFiberCount_neg_lamplighter, spectrum_neg]
  exact not_tendsto_rpow_inv_sphereFiberCount_add_one (F := F)

end SpectrumTheorems

/-! ### 4. Line-59 Remark, Growth Rate, and Localization -/

section GrowthAndLocalization

/-- Every directional ball fiber count is bounded above by the word-ball growth `V(n)`. -/
theorem fiberCount_le_wordGrowth {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom j n ≤ Group.wordGrowth (stdGenFinset F) n := by
  by_cases hj : |j| ≤ (n : ℤ)
  · rw [← sum_fiberCount_eq_wordGrowth (π := cursorHom (F := F))
      (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) n]
    exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (fiberCount (stdGenFinset F) cursorHom k n))
      (Finset.mem_Icc.mpr (abs_le.mp hj))
  · rw [fiberCount_eq_zero_of_lt_abs
      (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs)
      (not_le.mp hj)]
    exact Nat.zero_le _

/-- Every directional sphere fiber count is bounded above by the spherical growth `σ(n)`. -/
theorem sphereFiberCount_le_sphericalGrowth {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    sphereFiberCount (stdGenFinset F) cursorHom j n ≤
      Group.sphericalGrowth (stdGenFinset F) n := by
  by_cases hj : |j| ≤ (n : ℤ)
  · rw [← sum_sphereFiberCount_eq_sphericalGrowth (π := cursorHom (F := F))
      (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) n]
    exact Finset.single_le_sum
      (fun k _ ↦ Nat.zero_le (sphereFiberCount (stdGenFinset F) cursorHom k n))
      (Finset.mem_Icc.mpr (abs_le.mp hj))
  · have hle := sphereFiberCount_le_fiberCount (stdGenFinset F) cursorHom j n
    have h0 : fiberCount (stdGenFinset F) cursorHom j n = 0 := fiberCount_eq_zero_of_lt_abs
      (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs)
      (not_le.mp hj)
    omega

private lemma wordGrowth_lamplighter_cast_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    (n : ℕ) :
    (Group.wordGrowth (stdGenFinset F) n : ℝ) ≤
      ((2 * n + 1 : ℝ) * (n + 1 : ℝ) ^ 3 * ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 *
          omega ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2) *
        omega ((Fintype.card F - 1 : ℕ) : ℝ) ^ n := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  have hω_pos : 0 < omega (r : ℝ) := omega_pos hr
  have hsum : (Group.wordGrowth (stdGenFinset F) n : ℝ) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (fiberCount (stdGenFinset F) cursorHom j n : ℝ) := by
    rw [← sum_fiberCount_eq_wordGrowth (π := cursorHom (F := F))
      (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) n]
    push_cast; rfl
  rw [hsum]
  have hterm : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (fiberCount (stdGenFinset F) cursorHom j n : ℝ) ≤
        (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * Real.log (omega (r : ℝ))) := by
    intro j hj
    have hj_nat : j.natAbs ≤ n := by have := Finset.mem_Icc.mp hj; omega
    have hnn : (0 : ℝ) ≤ (j.natAbs : ℝ) / (n + 2 : ℝ) := by positivity
    have hβ : (j.natAbs : ℝ) / (n + 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨by linarith, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast (by omega : j.natAbs ≤ n + 2)
    have hfc := fiberCount_cast_le_exp_spectrum (F := F) j.natAbs n
    rw [← fiberCount_eq_natAbs (F := F) j n] at hfc
    have hexp :
        Real.exp ((n + 2 : ℝ) * spectrum (r : ℝ) ((j.natAbs : ℝ) / (n + 2 : ℝ))) ≤
          Real.exp ((n + 2 : ℝ) * Real.log (omega (r : ℝ))) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (spectrum_le_log_omega hr hβ) (by positivity))
    exact hfc.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hcard : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
  calc ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (fiberCount (stdGenFinset F) cursorHom j n : ℝ)
      ≤ ∑ _j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * Real.log (omega (r : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((2 * n + 1 : ℝ) * (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2) *
          omega (r : ℝ) ^ n := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, add_mul, Real.exp_add, Real.exp_nat_mul,
          Real.exp_log hω_pos,
          show (2 : ℝ) * Real.log (omega (r : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (omega (r : ℝ)) by
            norm_num,
          Real.exp_nat_mul, Real.exp_log hω_pos]
        push_cast; ring

/-- Exponential word-growth rate of `L_F = F ≀ ℤ` over `stdGenFinset F`:
`Group.growthRate (stdGenFinset F) = omega (Fintype.card F - 1)`. -/
theorem growthRate_stdGenFinset {F : Type*} [Group F] [Fintype F] [Nontrivial F] :
    Group.growthRate (stdGenFinset F) = omega ((Fintype.card F - 1 : ℕ) : ℝ) := by
  let r : ℕ := Fintype.card F - 1
  have hr_nat : 1 ≤ r := one_le_card_sub_one (F := F)
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_nat
  have hω_pos : 0 < omega (r : ℝ) := omega_pos hr
  have hω_ge1 : 1 ≤ omega (r : ℝ) := (one_lt_omega hr).le
  have hb_mem : betaBar (r : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [betaBar_pos hr], (betaBar_lt_one hr).le⟩
  have h_lower : omega (r : ℝ) ≤ Group.growthRate (stdGenFinset F) := by
    have hlow_tend : Tendsto (fun n : ℕ ↦
        (fiberCount (stdGenFinset F) cursorHom ⌊betaBar (r : ℝ) * (n : ℝ)⌋ n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (omega (r : ℝ))) := by
      have ht := tendsto_rpow_inv_fiberCount_floor (F := F) hb_mem
      rwa [spectrum_betaBar hr, Real.exp_log hω_pos] at ht
    refine le_of_tendsto_of_tendsto hlow_tend
      (Group.tendsto_wordGrowth_rpow_inv (stdGenFinset F)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast fiberCount_le_wordGrowth (F := F) ⌊betaBar (r : ℝ) * (n : ℝ)⌋ n)
      (inv_nonneg.mpr (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).le)
  have h_upper : Group.growthRate (stdGenFinset F) ≤ omega (r : ℝ) := by
    let P : ℕ → ℝ := fun n ↦
      (2 * n + 1 : ℝ) * (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2
    have hP_tend : Tendsto (fun n : ℕ ↦ P n ^ (n : ℝ)⁻¹ * omega (r : ℝ))
        atTop (𝓝 (omega (r : ℝ))) := by
      have h1 : Tendsto (fun n : ℕ ↦ P n ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
        refine tendsto_rpow_inv_one_of_le_poly (C := 2 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2)
          (by positivity) 4 (Filter.Eventually.of_forall fun n ↦ ?_)
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h12 : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) * (n + 1 : ℝ) ^ 3 := by
          have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (n := 3); nlinarith
        have h34 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 := by
          nlinarith [one_le_pow₀ (by exact_mod_cast hr_nat : (1 : ℝ) ≤ (r : ℝ)) (n := 2),
            one_le_pow₀ hω_ge1 (n := 2)]
        refine ⟨by dsimp only [P]; nlinarith, ?_⟩
        have h2le : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
        dsimp only [P]
        calc (2 * (n : ℝ) + 1) * (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2
            ≤ 2 * ((n : ℝ) + 1) * (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 := by gcongr
          _ = 2 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 4 := by ring
      simpa using h1.mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto
      (Group.tendsto_wordGrowth_rpow_inv (stdGenFinset F)) hP_tend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) (wordGrowth_lamplighter_cast_le (F := F) n)
      (inv_nonneg.mpr (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).le)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast hω_pos.le (by omega : n ≠ 0)] at hp
  exact le_antisymm h_upper h_lower

/-- Line-59 remark: `log (Group.growthRate (stdGenFinset F))` equals the supremum of `spectrum r`
over `[-1, 1]`. -/
theorem log_growthRate_stdGenFinset_eq_sSup_spectrum {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    Real.log (Group.growthRate (stdGenFinset F)) =
      sSup (spectrum ((Fintype.card F - 1 : ℕ) : ℝ) '' Icc (-1 : ℝ) 1) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  rw [growthRate_stdGenFinset]
  refine le_antisymm ?_ ?_
  · have hbdd : BddAbove (spectrum (r : ℝ) '' Icc (-1 : ℝ) 1) :=
      ⟨Real.log (omega (r : ℝ)), by rintro _ ⟨β, hβ, rfl⟩; exact spectrum_le_log_omega hr hβ⟩
    have hb_mem : betaBar (r : ℝ) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [betaBar_pos hr], (betaBar_lt_one hr).le⟩
    rw [← spectrum_betaBar hr]
    exact le_csSup hbdd ⟨betaBar (r : ℝ), hb_mem, rfl⟩
  · refine csSup_le ⟨spectrum (r : ℝ) 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact spectrum_le_log_omega hr hβ

/-- Word-ball growth limit: `V(n)^{1/n} → omega (Fintype.card F - 1)`. -/
theorem tendsto_wordGrowth_rpow_inv_lamplighter {F : Type*} [Group F] [Fintype F] [Nontrivial F] :
    Tendsto (fun n : ℕ ↦ (Group.wordGrowth (stdGenFinset F) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (omega ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  rw [← growthRate_stdGenFinset (F := F)]
  exact Group.tendsto_wordGrowth_rpow_inv (stdGenFinset F)

/-- Spherical word-growth limit: `σ(n)^{1/n} → omega (Fintype.card F - 1)`. -/
theorem tendsto_sphericalGrowth_rpow_inv_lamplighter {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] :
    Tendsto (fun n : ℕ ↦ (Group.sphericalGrowth (stdGenFinset F) n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (omega ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  have hb_mem : betaBar (r : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [betaBar_pos hr], (betaBar_lt_one hr).le⟩
  have hlow_tend : Tendsto (fun n : ℕ ↦
      (sphereFiberCount (stdGenFinset F) cursorHom ⌊betaBar (r : ℝ) * (n : ℝ)⌋ n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (omega (r : ℝ))) := by
    have ht := tendsto_rpow_inv_sphereFiberCount_floor (F := F) hb_mem
    rwa [spectrum_betaBar hr, Real.exp_log (omega_pos hr)] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend
    (tendsto_wordGrowth_rpow_inv_lamplighter (F := F)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by
        exact_mod_cast sphereFiberCount_le_sphericalGrowth (F := F) ⌊betaBar (r : ℝ) * (n : ℝ)⌋ n)
      (inv_nonneg.mpr (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).le)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Group.sphericalGrowth_le_wordGrowth (stdGenFinset F) n)
      (inv_nonneg.mpr (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).le)

/-- Every nontrivial finite-lamp lamplighter group `L_F = F ≀ ℤ` has exponential word growth. -/
theorem hasExponentialGrowth_lamplighter {F : Type*} [Group F] [Finite F] [Nontrivial F] :
    Group.HasExponentialGrowth (Lamplighter F) := by
  let _instF : Fintype F := Fintype.ofFinite F
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  exact Group.hasExponentialGrowth_iff_exists.mpr
    ⟨stdGenFinset F, closure_stdGenFinset_eq_top,
      (growthRate_stdGenFinset (F := F)).symm ▸ one_lt_omega hr⟩

/-- Localization of maximal growth rate: `N_{j_n}(n)^{1/n} → ω_r` if and
only if `|j_n| / n → β̄_r`. -/
theorem tendsto_rpow_inv_fiberCount_eq_omega_iff_abs {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {j : ℕ → ℤ} :
    Tendsto (fun n : ℕ ↦ (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (omega ((Fintype.card F - 1 : ℕ) : ℝ))) ↔
      Tendsto (fun n : ℕ ↦ |(j n : ℝ)| / (n : ℝ)) atTop
        (𝓝 (betaBar ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  let r : ℕ := Fintype.card F - 1
  have hr_nat : 1 ≤ r := one_le_card_sub_one (F := F)
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_nat
  have hω_pos : 0 < omega (r : ℝ) := omega_pos hr
  constructor
  · intro htend
    have hj_le : ∀ᶠ n in atTop, |j n| ≤ (n : ℤ) := by
      filter_upwards [htend.eventually (Ioi_mem_nhds (one_lt_omega hr)),
        eventually_ge_atTop 1] with n hgt1 hn1
      have hne0 : fiberCount (stdGenFinset F) cursorHom (j n) n ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, Real.zero_rpow (inv_ne_zero (by positivity))] at hgt1; linarith
      by_contra! hlt
      exact hne0 (fiberCount_eq_zero_of_lt_abs
        (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) hlt)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hgap_spec⟩ := exists_spectral_gap_betaBar hr hε
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) ^ (n : ℝ)⁻¹)
        atTop (𝓝 1) := by
      refine tendsto_rpow_inv_one_of_le_poly (C := (r : ℝ) ^ 2) (by positivity) 3
        (Filter.Eventually.of_forall fun n ↦ ⟨?_, by rw [mul_comm]⟩)
      have h11 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nat
      simpa using mul_le_mul (one_le_pow₀ h11 (n := 3)) (one_le_pow₀ hr1 (n := 2))
        zero_le_one (by positivity)
    have h2 := (Real.continuous_exp.tendsto _).comp
      (by simpa using (tendsto_natCast_add_div_self 2).mul_const (Real.log (omega (r : ℝ)) - δ))
    have hpoly_tend :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) ^ (n : ℝ)⁻¹ *
            Real.exp (((n + 2 : ℝ) / (n : ℝ)) * (Real.log (omega (r : ℝ)) - δ)))
          atTop (𝓝 (Real.exp (Real.log (omega (r : ℝ)) - δ))) := by simpa using h1.mul h2
    have hthresh : Real.exp (Real.log (omega (r : ℝ)) - δ) <
        Real.exp (Real.log (omega (r : ℝ)) - δ / 2) := Real.exp_lt_exp.mpr (by linarith)
    have hthresh2 : Real.exp (Real.log (omega (r : ℝ)) - δ / 2) < omega (r : ℝ) :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hω_pos)
    have hshift_tend : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        ((eventually_ge_atTop 1).mono fun n hn1 ↦ by
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left zero_le_two (by exact_mod_cast hn1) (by linarith))
    filter_upwards [hj_le, htend.eventually (Ioi_mem_nhds hthresh2),
      hpoly_tend.eventually (Iio_mem_nhds hthresh),
      hshift_tend.eventually (Iio_mem_nhds (half_pos hε)),
      eventually_ge_atTop 1] with n hjn hfc_gt hpoly_lt hshift_lt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnatAbs_le : (j n).natAbs ≤ n := by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact hjn
    have hdist_shift :
        dist (((j n).natAbs : ℝ) / (n : ℝ)) (((j n).natAbs : ℝ) / ((n : ℝ) + 2)) < ε / 2 := by
      rw [Real.dist_eq, show ((j n).natAbs : ℝ) / (n : ℝ) - ((j n).natAbs : ℝ) / ((n : ℝ) + 2) =
          (((j n).natAbs : ℝ) / (n : ℝ)) * (2 / ((n : ℝ) + 2)) by
        field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 2 ≠ 0)]; ring]
      have hle_one : ((j n).natAbs : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast hnatAbs_le)
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hle_one (by positivity)).trans_lt (by linarith)
    have hball_half : dist (((j n).natAbs : ℝ) / ((n : ℝ) + 2)) (betaBar (r : ℝ)) < ε / 2 := by
      by_contra! hfar
      have hx_icc : ((j n).natAbs : ℝ) / ((n : ℝ) + 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast (by omega : (j n).natAbs ≤ n + 2))⟩
      have hfc_le := fiberCount_cast_le_exp_spectrum (F := F) (j n).natAbs n
      rw [← fiberCount_eq_natAbs (F := F) (j n) n] at hfc_le
      have hexp_le :
          Real.exp ((n + 2 : ℝ) * spectrum (r : ℝ) (((j n).natAbs : ℝ) / (n + 2 : ℝ))) ≤
            Real.exp ((n + 2 : ℝ) * (Real.log (omega (r : ℝ)) - δ)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hgap_spec _ hx_icc hfar) (by positivity))
      have hpow_le : (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹ ≤
          ((n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2) ^ (n : ℝ)⁻¹ *
            Real.exp (((n + 2 : ℝ) / (n : ℝ)) * (Real.log (omega (r : ℝ)) - δ)) := by
        have hp := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (hfc_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
          (inv_nonneg.mpr hn_pos.le)
        rwa [Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
          show (n + 2 : ℝ) * (Real.log (omega (r : ℝ)) - δ) * (n : ℝ)⁻¹ =
            ((n + 2 : ℝ) / (n : ℝ)) * (Real.log (omega (r : ℝ)) - δ) by ring] at hp
      linarith
    have htri := dist_triangle (((j n).natAbs : ℝ) / (n : ℝ))
      (((j n).natAbs : ℝ) / ((n : ℝ) + 2)) (betaBar (r : ℝ))
    rw [show |(j n : ℝ)| / (n : ℝ) = ((j n).natAbs : ℝ) / (n : ℝ) by
      rw [Nat.cast_natAbs, Int.cast_abs]]
    linarith
  · intro habs
    have hjAbs : Tendsto (fun n : ℕ ↦ (((j n).natAbs : ℤ) : ℝ) / (n : ℝ))
        atTop (𝓝 (betaBar (r : ℝ))) :=
      habs.congr fun n ↦ by simp [Nat.cast_natAbs, Int.cast_abs]
    have hβ_lt : |betaBar (r : ℝ)| < 1 := by
      rw [abs_of_pos (betaBar_pos hr)]; exact betaBar_lt_one hr
    have ht := tendsto_rpow_inv_fiberCount_of_abs_lt_one (F := F) hβ_lt hjAbs
    rw [spectrum_betaBar hr, Real.exp_log hω_pos] at ht
    exact ht.congr fun n ↦ by rw [fiberCount_eq_natAbs (F := F) (j n) n]

/-- Dichotomy for directional convergence to `ω_r`: when `j_n / n → β`,
`N_{j_n}(n)^{1/n} → ω_r` if and only if `β = β̄_r` or `β = -β̄_r`. -/
theorem tendsto_rpow_inv_fiberCount_eq_omega_iff_of_tendsto {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {j : ℕ → ℤ} {β : ℝ}
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ (fiberCount (stdGenFinset F) cursorHom (j n) n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (omega ((Fintype.card F - 1 : ℕ) : ℝ))) ↔
      β = betaBar ((Fintype.card F - 1 : ℕ) : ℝ) ∨
        β = -betaBar ((Fintype.card F - 1 : ℕ) : ℝ) := by
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  have habs_tend : Tendsto (fun n : ℕ ↦ |(j n : ℝ)| / (n : ℝ)) atTop (𝓝 |β|) := by
    refine ((continuous_abs.tendsto β).comp hj).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [Function.comp_apply, abs_div, abs_of_pos (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))]
  rw [tendsto_rpow_inv_fiberCount_eq_omega_iff_abs]
  constructor
  · intro h
    exact (abs_eq (betaBar_pos hr).le).mp (tendsto_nhds_unique habs_tend h)
  · rintro (rfl | rfl)
    · rwa [abs_of_pos (betaBar_pos hr)] at habs_tend
    · rwa [abs_neg, abs_of_pos (betaBar_pos hr)] at habs_tend

/-- Any sequence `j_n` realizing the maximum directional fiber count in `B(n)` satisfies
`|j_n| / n → β̄_r`. -/
theorem tendsto_abs_div_betaBar_of_max_fiberCount {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {j : ℕ → ℤ}
    (hmax : ∀ᶠ n in atTop, ∀ k : ℤ,
      fiberCount (stdGenFinset F) cursorHom k n ≤
        fiberCount (stdGenFinset F) cursorHom (j n) n) :
    Tendsto (fun n : ℕ ↦ |(j n : ℝ)| / (n : ℝ)) atTop
      (𝓝 (betaBar ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  have hb_mem : betaBar (r : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [betaBar_pos hr], (betaBar_lt_one hr).le⟩
  have hlow_tend : Tendsto (fun n : ℕ ↦
      (fiberCount (stdGenFinset F) cursorHom ⌊betaBar (r : ℝ) * (n : ℝ)⌋ n : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (omega (r : ℝ))) := by
    have ht := tendsto_rpow_inv_fiberCount_floor (F := F) hb_mem
    rwa [spectrum_betaBar hr, Real.exp_log (omega_pos hr)] at ht
  refine (tendsto_rpow_inv_fiberCount_eq_omega_iff_abs (F := F)).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend
      (tendsto_wordGrowth_rpow_inv_lamplighter (F := F)) ?_ ?_)
  · filter_upwards [hmax, eventually_ge_atTop 1] with n hn_max hn1
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hn_max ⌊betaBar (r : ℝ) * (n : ℝ)⌋)
      (inv_nonneg.mpr (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).le)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast fiberCount_le_wordGrowth (F := F) (j n) n)
      (inv_nonneg.mpr (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).le)

end GrowthAndLocalization

end Papers.arxiv_2607_21658
