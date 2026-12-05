module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.ReflectedHalfLineDecomp
public import Papers.arxiv_2610_36790.ReflectedHalfLineAnalytic

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2610_36790.GeneratingFunctions
import TauCeti.Probability.GeneratingFunction

/-!
# Hyperbolic and Trigonometric Generating Functions for the Reflected Half-Line Walk

This module establishes the closed-form hyperbolic and trigonometric generating functions of the
level hitting times `T_n^+ = reflectedHitTime X n` and block waiting times `T_b^+ - T_a^+` for a
reflected once-reinforced random walk on `ℤ₊` with parameter `c > 0`, together with the closed-form
trigonometric half-line product `psiHalfLineClosedProd` and its uniform bound for `μ ∈ (0, π / 2)`.

## Main declarations

* `Papers.arxiv_2610_36790.psiHalfLineClosedProd`,
  `Papers.arxiv_2610_36790.psiHalfLineClosedProd_pos`,
  `Papers.arxiv_2610_36790.exists_psiHalfLineClosedProd_uniform_bound`:
  closed-form half-line trigonometric generating product and uniform bound for `0 < μ < π / 2`.
* `IsReflectedOnceReinforcedWalk.integrable_inv_cosh_pow_reflectedHitTime`,
  `IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime`,
  `IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime_eq_phi`:
  hyperbolic generating function of `T_n^+` for all `θ > 0`.
* `IsReflectedOnceReinforcedWalk.integrable_inv_cosh_pow_reflectedHitTime_sub`,
  `IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime_sub`,
  `IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime_sub_eq_phi`:
  block hyperbolic generating function of `T_b^+ - T_a^+` for `1 ≤ a ≤ b` and `θ > 0`.
* `IsReflectedOnceReinforcedWalk.integrable_inv_cos_pow_reflectedHitTime`,
  `IsReflectedOnceReinforcedWalk.integral_inv_cos_pow_reflectedHitTime`,
  `IsReflectedOnceReinforcedWalk.integral_inv_cos_pow_reflectedHitTime_eq_psi`:
  trigonometric generating function of `T_n^+` on the full symmetric interval
  `-(π / (2n)) < θ < π / (2n)` with `c * tan θ * tan (j θ) < 1` for all `1 ≤ j < n`.

## Source correspondence

* Section 2, Remark 2.3 (`\label{rem-2.3}`, Equations `\eqref{2.5}` and `\eqref{2.6}`,
  `LIL-ORRW-Hu-Song-Wang-10-27.tex:324-345`) of `arXiv:2610.36790v1`, proved under standard Lean
  axioms.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Closed-form half-line trigonometric product and uniform bound -/

section HalfLineTrigProd

/-- Closed-form trigonometric product `(cos θ)⁻¹ ^ n * ∏_{1 ≤ j < n} (1 - c tan θ tan (j θ))⁻¹`
associated with the half-line hitting-time generating function at level `n`. -/
noncomputable def psiHalfLineClosedProd (c : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (Real.cos θ)⁻¹ ^ n *
    ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ)))

theorem psiHalfLineClosedProd_def (c : ℝ) (n : ℕ) (θ : ℝ) :
    psiHalfLineClosedProd c n θ =
      (Real.cos θ)⁻¹ ^ n *
        ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ))) := by
  rfl

@[simp]
theorem psiHalfLineClosedProd_zero (c θ : ℝ) : psiHalfLineClosedProd c 0 θ = 1 := by
  simp [psiHalfLineClosedProd]

@[simp]
theorem psiHalfLineClosedProd_one (c θ : ℝ) :
    psiHalfLineClosedProd c 1 θ = (Real.cos θ)⁻¹ := by
  simp [psiHalfLineClosedProd]

/-- Positivity of `psiHalfLineClosedProd c n θ` on the admissible trigonometric regime
`0 < θ < min (π / (2n)) (π / 2)` with `c * tan θ * tan (j θ) < 1` for all `1 ≤ j < n`. -/
theorem psiHalfLineClosedProd_pos {c θ : ℝ} (_hc : 0 < c) {n : ℕ} (_hn : 1 ≤ n)
    (hθ0 : 0 < θ) (hθ_pi2 : θ < Real.pi / 2)
    (htan : ∀ j ∈ Finset.Ico 1 n, c * Real.tan θ * Real.tan ((j : ℝ) * θ) < 1) :
    0 < psiHalfLineClosedProd c n θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_pi2⟩
  rw [psiHalfLineClosedProd_def]
  refine mul_pos (pow_pos (inv_pos.mpr hcos) _) (Finset.prod_pos fun j hj ↦ ?_)
  exact div_pos one_pos (by linarith [htan j hj])

/-- Uniform upper bound for `psiHalfLineClosedProd c n (μ / n)` for `c > 0` and
`0 < μ < π / 2`, obtained by embedding even indices `2 * j` into `psiClosedProd c (2 * n) (μ / n)`.
-/
theorem exists_psiHalfLineClosedProd_uniform_bound {c μ : ℝ} (hc : 0 < c) (hμ0 : 0 < μ)
    (hμπ : μ < Real.pi / 2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ n ≥ n₀,
      0 < μ / (n : ℝ) ∧
      μ / (n : ℝ) < Real.pi / (2 * (n : ℝ)) ∧
      μ / (n : ℝ) < Real.pi / 2 ∧
      (∀ j ∈ Finset.Ico 1 n,
        c * Real.tan (μ / (n : ℝ)) * Real.tan ((j : ℝ) * (μ / (n : ℝ))) ≤ 1 / 2) ∧
      psiHalfLineClosedProd c n (μ / (n : ℝ)) ≤ C := by
  obtain ⟨k₀, hk₀2, C, hC_pos, hbound⟩ :=
    exists_psiClosedProd_uniform_bound hc (by linarith : 0 < 2 * μ) (by linarith : 2 * μ < Real.pi)
  refine ⟨max 1 k₀, le_max_left 1 k₀, C, hC_pos, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 k₀).trans hn
  have h2n_k0 : k₀ ≤ 2 * n := ((le_max_right 1 k₀).trans hn).trans (by omega)
  obtain ⟨hθ0, hθ_min, htan_end, hpsi_le⟩ := hbound (2 * n) h2n_k0
  have hθ_eq : 2 * μ / ((2 * n : ℕ) : ℝ) = μ / (n : ℝ) := by push_cast; ring
  rw [hθ_eq] at hθ0 hθ_min htan_end hpsi_le
  set θ : ℝ := μ / (n : ℝ)
  have hθ_pik : θ < Real.pi / (2 * (n : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (lt_min_iff.mp hθ_min).1
  have hθ_pi2 : θ < Real.pi / 2 := (lt_min_iff.mp hθ_min).2
  have hkm1_lt : ((2 * n - 1 : ℕ) : ℝ) * θ / 2 < Real.pi / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1 : ((2 * n - 1 : ℕ) : ℝ) * θ / 2 ≤ ((2 * n : ℕ) : ℝ) * θ / 2 := by
      gcongr; exact_mod_cast Nat.sub_le (2 * n) 1
    have h2 : ((2 * n : ℕ) : ℝ) * θ / 2 = μ := by
      dsimp only [θ]; push_cast; field_simp [hn_pos.ne']
    linarith
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_pi2⟩
  have htanθ_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ_pi2
  have h_even_bounds : ∀ i ∈ Finset.Ico 1 (2 * n),
      0 ≤ c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2) ∧
        c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2) ≤ 1 / 2 := by
    intro i hi
    have hik : i ≤ 2 * n - 1 := by have := (Finset.mem_Ico.mp hi).2; omega
    have hi_le : (i : ℝ) * θ / 2 ≤ ((2 * n - 1 : ℕ) : ℝ) * θ / 2 := by gcongr
    have h0_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hi_mem : (i : ℝ) * θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ (i : ℝ) * θ / 2 by positivity],
        hi_le.trans_lt hkm1_lt⟩
    have hk_mem : ((2 * n - 1 : ℕ) : ℝ) * θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) * θ / 2 by positivity],
        hkm1_lt⟩
    have htan_nn : 0 ≤ Real.tan ((i : ℝ) * θ / 2) := by
      simpa using Real.strictMonoOn_tan.monotoneOn h0_mem hi_mem (by positivity)
    have htan_le : Real.tan ((i : ℝ) * θ / 2) ≤ Real.tan (((2 * n - 1 : ℕ) : ℝ) * θ / 2) :=
      Real.strictMonoOn_tan.monotoneOn hi_mem hk_mem hi_le
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_left htan_le (by positivity)).trans htan_end
  have htan_j : ∀ j ∈ Finset.Ico 1 n,
      c * Real.tan θ * Real.tan ((j : ℝ) * θ) ≤ 1 / 2 := fun j hj ↦ by
    have hj_mem : 2 * j ∈ Finset.Ico 1 (2 * n) := by
      rw [Finset.mem_Ico] at hj ⊢; omega
    have heq : (j : ℝ) * θ = ((2 * j : ℕ) : ℝ) * θ / 2 := by push_cast; ring
    rw [heq]; exact (h_even_bounds (2 * j) hj_mem).2
  refine ⟨hθ0, hθ_pik, hθ_pi2, htan_j, ?_⟩
  have hinv_ge_one : 1 ≤ (Real.cos θ)⁻¹ := (one_le_inv₀ hcos_pos).mpr (Real.cos_le_one θ)
  have hpow_le : (Real.cos θ)⁻¹ ^ n ≤ (Real.cos θ)⁻¹ ^ (2 * n) :=
    pow_le_pow_right₀ hinv_ge_one (by omega)
  have hprod_nn : 0 ≤
      ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ))) :=
    Finset.prod_nonneg fun j hj ↦ div_nonneg zero_le_one (by linarith [htan_j j hj])
  have hprod_le :
      (∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ)))) ≤
        ∏ i ∈ Finset.Ico 1 (2 * n),
          (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) := by
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun _ _ h ↦ by dsimp only at h; omega
    have hsub : (Finset.Ico 1 n).image (fun j : ℕ ↦ 2 * j) ⊆ Finset.Ico 1 (2 * n) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj ⊢; omega
    have hge1 : ∀ i ∈ Finset.Ico 1 (2 * n),
        1 ≤ 1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)) := fun i hi ↦ by
      have hb := h_even_bounds i hi
      rw [one_le_div (by linarith)]; linarith
    have himg :
        ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ))) =
          ∏ i ∈ (Finset.Ico 1 n).image (fun j : ℕ ↦ 2 * j),
            (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) := by
      rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 3; push_cast; ring
    have hone_prod : ∀ s : Finset ℕ,
        (∀ i ∈ s, 1 ≤ 1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) →
        1 ≤ ∏ i ∈ s, (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha1 := hs a (Finset.mem_insert_self a s)
        have hs1 := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        nlinarith
    rw [himg, ← Finset.prod_sdiff hsub]
    exact le_mul_of_one_le_left (himg ▸ hprod_nn)
      (hone_prod _ fun i hi ↦ hge1 i (Finset.sdiff_subset hi))
  have hle_full : psiHalfLineClosedProd c n θ ≤ psiClosedProd c (2 * n) θ := by
    rw [psiHalfLineClosedProd_def, psiClosedProd_def]
    exact mul_le_mul hpow_le hprod_le hprod_nn (pow_nonneg (inv_pos.mpr hcos_pos).le _)
  exact hle_full.trans hpsi_le

end HalfLineTrigProd

/-! ### 2. Hyperbolic and trigonometric generating functions of `reflectedHitTime` -/

section ReflectedGeneratingFunctions

private lemma abs_inv_cosh_le_one_local (x : ℝ) : |(Real.cosh x)⁻¹| ≤ 1 := by
  have hdiff : Real.cosh x - 1 = (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
    rw [Real.cosh_eq]; field_simp [(Real.exp_pos x).ne']
    nlinarith [show Real.exp (-x) * Real.exp x = 1 by rw [← Real.exp_add]; simp]
  rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos x))]
  exact inv_le_one_of_one_le₀
    (by linarith [show 0 ≤ (Real.exp x - 1) ^ 2 / (2 * Real.exp x) by positivity])

private lemma integral_inv_cosh_pow_excursionRep_two_mul {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∫ ξ, (Real.cosh θ)⁻¹ ^ excursionRep (2 * j) ξ ∂(orrwExcursionMeasure c) =
      (Real.cosh θ)⁻¹ * (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))) := by
  have htau : Integrable (fun b ↦ (Real.cosh θ)⁻¹ ^ (1 + ssrwExitTime (2 * j) b)) ssrwMeasure :=
    TauCeti.Probability.integrable_pow_of_abs_le_one
      (measurable_const.add (measurable_ssrwExitTime (2 * j))).aemeasurable
      (abs_inv_cosh_le_one_local θ)
  have ht_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.tanh x := fun {x} hx ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]) (Real.cosh_pos x)
  have hz_lt : (c / (1 + c)) *
      (∫ b, (Real.cosh θ)⁻¹ ^ (1 + ssrwExitTime (2 * j) b) ∂ssrwMeasure) < 1 := by
    rw [integral_sech_one_add_ssrwExitTime_two_mul hj hθ, div_mul_eq_mul_div,
      div_lt_one (by linarith)]
    nlinarith [mul_pos (ht_pos hθ) (ht_pos (show 0 < (j : ℝ) * θ by positivity))]
  rw [integral_pow_excursionRep hc (inv_pos.mpr (Real.cosh_pos θ)) (2 * j) htau hz_lt,
    integral_sech_one_add_ssrwExitTime_two_mul hj hθ,
    show 1 + c - c * (1 - Real.tanh θ * Real.tanh ((j : ℝ) * θ)) =
      1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ) by ring, div_eq_mul_one_div]

/-- Integrability of `(1 / cosh θ) ^ reflectedHitTime X n ω` under `P`. -/
theorem IsReflectedOnceReinforcedWalk.integrable_inv_cosh_pow_reflectedHitTime {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) (n : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (1 / Real.cosh θ) ^ reflectedHitTime X n ω) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure; simp_rw [one_div]
  exact TauCeti.Probability.integrable_pow_of_abs_le_one
    (measurable_reflectedHitTime hX.measurable_walk n).aemeasurable (abs_inv_cosh_le_one_local θ)

/-- Hyperbolic generating function of `reflectedHitTime X n` for all `n : ℕ` and `θ > 0`. -/
theorem IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, (1 / Real.cosh θ) ^ reflectedHitTime X n ω ∂P =
      (1 / Real.cosh θ ^ n) *
        ∏ j ∈ Finset.Ico 1 n, (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases n with _ | n
  · rw [integral_congr_ae (hX.ae_reflectedHitTime_zero.mono fun _ h0 ↦ by rw [h0, pow_zero]),
      integral_const, smul_eq_mul, probReal_univ]; simp
  · have heq := ((hX.identDistrib_reflectedHitTime (Nat.succ_pos n)).comp
      (measurable_id.const_pow (Real.cosh θ)⁻¹)).integral_eq
    simp only [Function.comp_def, id_eq, one_div] at heq ⊢; rw [heq]
    simp_rw [pow_add, pow_one, integral_const_mul]
    have hpgf := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one
      ((iIndepFun_excursionRep c).precomp fun _ _ h ↦ by omega) (Finset.Ico 1 (n + 1))
      (fun j _ ↦ (measurable_excursionRep (2 * j)).aemeasurable) (abs_inv_cosh_le_one_local θ)
    simp only [TauCeti.Probability.pgf_def, Finset.sum_apply] at hpgf
    rw [hpgf, Finset.prod_congr rfl fun j hj ↦
        integral_inv_cosh_pow_excursionRep_two_mul hX.pos_param hθ (Finset.mem_Ico.mp hj).1,
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← mul_assoc]
    simp only [one_div, inv_pow, Nat.add_sub_cancel, ← mul_inv, mul_comm (Real.cosh θ ^ n) _,
      ← pow_succ']

/-- Hyperbolic generating function of `reflectedHitTime X n` written via `phiHalfLineClosedProd`.
-/
theorem IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime_eq_phi {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, (Real.cosh θ)⁻¹ ^ reflectedHitTime X n ω ∂P = phiHalfLineClosedProd c n θ := by
  simpa only [one_div, inv_pow, phiHalfLineClosedProd_def] using
    hX.integral_inv_cosh_pow_reflectedHitTime n hθ

/-- Integrability of `(cosh θ)⁻¹ ^ (reflectedHitTime X b ω - reflectedHitTime X a ω)` under
`P`. -/
theorem IsReflectedOnceReinforcedWalk.integrable_inv_cosh_pow_reflectedHitTime_sub {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) (a b : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (Real.cosh θ)⁻¹ ^ (reflectedHitTime X b ω - reflectedHitTime X a ω))
      P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact TauCeti.Probability.integrable_pow_of_abs_le_one
    ((measurable_reflectedHitTime hX.measurable_walk b).sub
      (measurable_reflectedHitTime hX.measurable_walk a)).aemeasurable
    (abs_inv_cosh_le_one_local θ)

/-- Closed-form hyperbolic block generating function of
`reflectedHitTime X b - reflectedHitTime X a` for `1 ≤ a ≤ b` and `θ > 0`. -/
theorem IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime_sub {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, (Real.cosh θ)⁻¹ ^ (reflectedHitTime X b ω - reflectedHitTime X a ω) ∂P =
      (Real.cosh θ)⁻¹ ^ (b - a) *
        ∏ j ∈ Finset.Ico a b, (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsum_shift : ∀ ω, ∑ j ∈ Finset.Ico a b, reflectedIncrement X j ω =
      ∑ r ∈ Finset.Ico (a - 1) (b - 1), reflectedIncrement X (r + 1) ω := fun ω ↦ by
    have h1 := Finset.sum_Ico_add' (fun r ↦ reflectedIncrement X r ω) (a - 1) (b - 1) 1
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (ha.trans hab)] at h1; exact h1.symm
  rw [integral_congr_ae (hX.ae_reflectedHitTime_sub_eq_sum.mono fun _ hω ↦ by rw [hω a b ha hab])]
  simp_rw [hsum_shift]
  have hpgf := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one
    hX.iIndepFun_reflectedIncrement_succ (Finset.Ico (a - 1) (b - 1))
    (fun r _ ↦ (measurable_reflectedIncrement hX.measurable_walk (r + 1)).aemeasurable)
    (abs_inv_cosh_le_one_local θ)
  simp only [TauCeti.Probability.pgf_def, Finset.sum_apply] at hpgf; rw [hpgf]
  have hshift := Finset.prod_Ico_add' (fun j : ℕ ↦
      (Real.cosh θ)⁻¹ * (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)))) (a - 1) (b - 1) 1
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (ha.trans hab)] at hshift
  rw [show ∏ r ∈ Finset.Ico (a - 1) (b - 1),
        ∫ ω, (Real.cosh θ)⁻¹ ^ reflectedIncrement X (r + 1) ω ∂P =
      ∏ r ∈ Finset.Ico (a - 1) (b - 1),
        ((Real.cosh θ)⁻¹ * (1 / (1 + c * Real.tanh θ * Real.tanh (((r + 1 : ℕ) : ℝ) * θ)))) from
    Finset.prod_congr rfl fun r _ ↦ by
      have heq := ((hX.identDistrib_reflectedIncrement (by omega : 1 ≤ r + 1)).comp
        (measurable_id.const_pow (Real.cosh θ)⁻¹)).integral_eq
      simp only [Function.comp_def, id_eq] at heq
      rw [heq, integral_inv_cosh_pow_excursionRep_two_mul hX.pos_param hθ (by omega)],
    hshift, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]

/-- Block hyperbolic generating function of `reflectedHitTime X b - reflectedHitTime X a`
written via `phiHalfLineBlockClosedProd`. -/
theorem IsReflectedOnceReinforcedWalk.integral_inv_cosh_pow_reflectedHitTime_sub_eq_phi {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, (Real.cosh θ)⁻¹ ^ (reflectedHitTime X b ω - reflectedHitTime X a ω) ∂P =
      phiHalfLineBlockClosedProd c a b θ := by
  simpa only [phiHalfLineBlockClosedProd_def] using
    hX.integral_inv_cosh_pow_reflectedHitTime_sub ha hab hθ

private lemma integrable_and_integral_pow_sum_Ico_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℕ} (hind : iIndepFun Y μ)
    (hmeas : ∀ j : ℕ, Measurable (Y j)) (a b : ℕ) (r : ℝ)
    (hint : ∀ j ∈ Finset.Ico a b, Integrable (fun ω ↦ r ^ Y j ω) μ) :
    Integrable (fun ω ↦ r ^ (∑ j ∈ Finset.Ico a b, Y j ω)) μ ∧
      ∫ ω, r ^ (∑ j ∈ Finset.Ico a b, Y j ω) ∂μ = ∏ j ∈ Finset.Ico a b, ∫ ω, r ^ Y j ω ∂μ := by
  classical
  refine ⟨?_, by simpa [TauCeti.Probability.pgf_def, Finset.sum_apply] using
    TauCeti.Probability.iIndepFun.pgf_sum hind (Finset.Ico a b) r hint⟩
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  suffices h : ∀ s : Finset ℕ, (∀ j ∈ s, Integrable (fun ω ↦ r ^ Y j ω) μ) →
      Integrable (fun ω ↦ ∏ j ∈ s, r ^ Y j ω) μ from h (Finset.Ico a b) hint
  intro s; induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert k s hk ih =>
    intro hs; simp_rw [Finset.prod_insert hk]
    have hst := (hind.comp (fun _ n ↦ r ^ n) fun _ ↦ measurable_id.const_pow r).indepFun_finset
      {k} s (Finset.disjoint_singleton_left.mpr hk) fun j ↦ (hmeas j).const_pow r
    have hind_ks : IndepFun (fun ω ↦ r ^ Y k ω) (fun ω ↦ ∏ j ∈ s, r ^ Y j ω) μ := by
      rw [show (fun ω ↦ r ^ Y k ω) = (fun f : ({k} : Finset ℕ) → ℝ ↦
            f ⟨k, Finset.mem_singleton_self k⟩) ∘ (fun ω (x : ({k} : Finset ℕ)) ↦ r ^ Y x.1 ω)
          from rfl,
        show (fun ω ↦ ∏ j ∈ s, r ^ Y j ω) = (fun f : s → ℝ ↦ ∏ x : s, f x) ∘
            (fun ω (x : s) ↦ r ^ Y x.1 ω)
          from funext fun ω ↦ (Finset.prod_coe_sort s fun j ↦ r ^ Y j ω).symm]
      exact hst.comp (measurable_pi_apply _)
        (Finset.measurable_prod Finset.univ fun (x : s) _ ↦ measurable_pi_apply x)
    exact hind_ks.integrable_mul
      (hs k (Finset.mem_insert_self k s)) (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

private lemma integrable_and_integral_inv_cos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_lo : -(Real.pi / (2 * (n : ℝ))) < θ) (hθ_hi : θ < Real.pi / (2 * (n : ℝ)))
    (htan : ∀ j ∈ Finset.Ico 1 n, c * Real.tan θ * Real.tan ((j : ℝ) * θ) < 1) :
    Integrable (fun ω ↦ (1 / Real.cos θ) ^ reflectedHitTime X n ω) P ∧
      ∫ ω, (1 / Real.cos θ) ^ reflectedHitTime X n ω ∂P =
        (1 / Real.cos θ ^ n) *
          ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpos_case : ∀ {φ : ℝ}, 0 < φ → φ < Real.pi / (2 * (n : ℝ)) →
      (∀ j ∈ Finset.Ico 1 n, c * Real.tan φ * Real.tan ((j : ℝ) * φ) < 1) →
      Integrable (fun ω ↦ (1 / Real.cos φ) ^ reflectedHitTime X n ω) P ∧
        ∫ ω, (1 / Real.cos φ) ^ reflectedHitTime X n ω ∂P = (1 / Real.cos φ ^ n) *
          ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan φ * Real.tan ((j : ℝ) * φ))) := by
    intro φ hφ0 hφ_hi htanφ
    have hφ_pi2 : φ < Real.pi / 2 := hφ_hi.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le
      (by positivity) (by exact_mod_cast (show 2 ≤ 2 * n by omega)))
    have hφ_min : φ < min (Real.pi / ((2 * n : ℕ) : ℝ)) (Real.pi / 2) :=
      lt_min_iff.mpr ⟨by simpa [Nat.cast_mul, Nat.cast_ofNat] using hφ_hi, hφ_pi2⟩
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ0], hφ_pi2⟩
    have htau_int : ∀ j ∈ Finset.Ico 1 n,
        Integrable (fun b ↦ (Real.cos φ)⁻¹ ^ (1 + ssrwExitTime (2 * j) b)) ssrwMeasure :=
      fun j hj ↦ integrable_sec_one_add_ssrwExitTime (k := 2 * n)
        (by have := (Finset.mem_Ico.mp hj).1; omega : 1 ≤ 2 * j)
        (by have := (Finset.mem_Ico.mp hj).2; omega) hφ0 hφ_min
    have hz_lt : ∀ j ∈ Finset.Ico 1 n, (c / (1 + c)) *
        (∫ b, (Real.cos φ)⁻¹ ^ (1 + ssrwExitTime (2 * j) b) ∂ssrwMeasure) < 1 := fun j hj ↦ by
      rw [integral_sec_one_add_ssrwExitTime_two_mul (k := 2 * n) (Finset.mem_Ico.mp hj).1
          (by have := (Finset.mem_Ico.mp hj).2; omega) hφ0 hφ_min,
        div_mul_eq_mul_div, div_lt_one (by linarith [hX.pos_param])]
      linarith [htanφ j hj]
    have hsum := integrable_and_integral_pow_sum_Ico_of_iIndepFun
      ((iIndepFun_excursionRep c).precomp fun _ _ h ↦ by omega)
      (fun j ↦ measurable_excursionRep (2 * j)) 1 n (1 / Real.cos φ) fun j hj ↦ by
        simp_rw [one_div]; exact integrable_pow_excursionRep hX.pos_param
          (inv_pos.mpr hcos_pos) (2 * j) (htau_int j hj) (hz_lt j hj)
    have hrep_int : Integrable
        (fun ξ ↦ (1 / Real.cos φ) ^ (1 + ∑ j ∈ Finset.Ico 1 n, excursionRep (2 * j) ξ))
        (orrwExcursionMeasure c) := by simp_rw [pow_add, pow_one]; exact hsum.1.const_mul _
    have hid :=
      (hX.identDistrib_reflectedHitTime hn).comp (measurable_id.const_pow (1 / Real.cos φ))
    refine ⟨hid.integrable_iff.mpr hrep_int, ?_⟩
    have heq_id := hid.integral_eq; simp only [Function.comp_def, id_eq] at heq_id
    rw [heq_id]; simp_rw [pow_add, pow_one, integral_const_mul]; rw [hsum.2]
    have hprod : ∏ j ∈ Finset.Ico 1 n,
        ∫ ξ, (1 / Real.cos φ) ^ excursionRep (2 * j) ξ ∂(orrwExcursionMeasure c) =
        ∏ j ∈ Finset.Ico 1 n,
          ((Real.cos φ)⁻¹ * (1 / (1 - c * Real.tan φ * Real.tan ((j : ℝ) * φ)))) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp_rw [one_div]
        rw [integral_pow_excursionRep hX.pos_param (inv_pos.mpr hcos_pos) (2 * j)
            (htau_int j hj) (hz_lt j hj),
          integral_sec_one_add_ssrwExitTime_two_mul (k := 2 * n) (Finset.mem_Ico.mp hj).1
            (by have := (Finset.mem_Ico.mp hj).2; omega) hφ0 hφ_min,
          show 1 + c - c * (1 + Real.tan φ * Real.tan ((j : ℝ) * φ)) =
            1 - c * Real.tan φ * Real.tan ((j : ℝ) * φ) by ring, div_eq_mul_one_div]
        simp only [one_div]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← mul_assoc]
    simp only [one_div, inv_pow, ← mul_inv, ← pow_succ', Nat.sub_add_cancel hn]
  rcases lt_trichotomy 0 θ with hθ_pos | rfl | hθ_neg
  · exact hpos_case hθ_pos hθ_hi htan
  · simp [probReal_univ]
  · simpa [Real.cos_neg, mul_neg, Real.tan_neg] using
      hpos_case (neg_pos.mpr hθ_neg) (neg_lt.mp hθ_lo) fun j hj ↦ by
        rw [mul_neg, Real.tan_neg, Real.tan_neg]; simpa [mul_neg, neg_mul, neg_neg] using htan j hj

/-- Integrability of `(1 / cos θ) ^ reflectedHitTime X n ω` under `P` on the full symmetric
interval `-(π / (2n)) < θ < π / (2n)` with `c * tan θ * tan (j θ) < 1` for all `1 ≤ j < n`. -/
theorem IsReflectedOnceReinforcedWalk.integrable_inv_cos_pow_reflectedHitTime {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_lo : -(Real.pi / (2 * (n : ℝ))) < θ) (hθ_hi : θ < Real.pi / (2 * (n : ℝ)))
    (htan : ∀ j ∈ Finset.Ico 1 n, c * Real.tan θ * Real.tan ((j : ℝ) * θ) < 1) :
    Integrable (fun ω ↦ (1 / Real.cos θ) ^ reflectedHitTime X n ω) P :=
  (integrable_and_integral_inv_cos hX hn hθ_lo hθ_hi htan).1

/-- Trigonometric generating function of `reflectedHitTime X n` on the full symmetric interval
`-(π / (2n)) < θ < π / (2n)` with `c * tan θ * tan (j θ) < 1` for all `1 ≤ j < n`. -/
theorem IsReflectedOnceReinforcedWalk.integral_inv_cos_pow_reflectedHitTime {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_lo : -(Real.pi / (2 * (n : ℝ))) < θ) (hθ_hi : θ < Real.pi / (2 * (n : ℝ)))
    (htan : ∀ j ∈ Finset.Ico 1 n, c * Real.tan θ * Real.tan ((j : ℝ) * θ) < 1) :
    ∫ ω, (1 / Real.cos θ) ^ reflectedHitTime X n ω ∂P =
      (1 / Real.cos θ ^ n) *
        ∏ j ∈ Finset.Ico 1 n, (1 / (1 - c * Real.tan θ * Real.tan ((j : ℝ) * θ))) :=
  (integrable_and_integral_inv_cos hX hn hθ_lo hθ_hi htan).2

/-- Trigonometric generating function of `reflectedHitTime X n` written via
`psiHalfLineClosedProd`. -/
theorem IsReflectedOnceReinforcedWalk.integral_inv_cos_pow_reflectedHitTime_eq_psi {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_lo : -(Real.pi / (2 * (n : ℝ))) < θ) (hθ_hi : θ < Real.pi / (2 * (n : ℝ)))
    (htan : ∀ j ∈ Finset.Ico 1 n, c * Real.tan θ * Real.tan ((j : ℝ) * θ) < 1) :
    ∫ ω, (Real.cos θ)⁻¹ ^ reflectedHitTime X n ω ∂P = psiHalfLineClosedProd c n θ := by
  simpa only [one_div, inv_pow, psiHalfLineClosedProd_def] using
    hX.integral_inv_cos_pow_reflectedHitTime hn hθ_lo hθ_hi htan

end ReflectedGeneratingFunctions

end Papers.arxiv_2610_36790
