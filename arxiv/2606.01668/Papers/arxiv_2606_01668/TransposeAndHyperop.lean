module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Bickford, "$\varrho$: The Self-Referential Fixed Point of the Complex Exponential",
arXiv:2606.01668v1 (2026-06-01), https://arxiv.org/abs/2606.01668v1.
Original paper copyright (c) 2026 Michael Bickford, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_01668.FixedPoint

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The $\varrho$-Transpose and the Hyperoperation Ladder

Formalization of Sections 5 and 6 of Michael Bickford, *$\varrho$: The Self-Referential Fixed Point
of the Complex Exponential* (`arXiv:2606.01668`, https://arxiv.org/abs/2606.01668).

## Main declarations

- **Section 5 — The $\varrho$-transpose**:
  `Papers.arxiv_2606_01668.transposeMap`, `Papers.arxiv_2606_01668.transposeMap_def`,
  `Papers.arxiv_2606_01668.transposeMap_apply`,
  `Papers.arxiv_2606_01668.log_varrho`, `Papers.arxiv_2606_01668.log_star_varrho`,
  `Papers.arxiv_2606_01668.cpow_varrho_eq_varrho_cpow_log`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_eq`,
  `Papers.arxiv_2606_01668.forall_mem_slitPlane_cpow_eq_iff_ne_zero_and_eq_log`,
  `Papers.arxiv_2606_01668.forall_mem_slitPlane_cpow_eq_iff`.
- **Section 5 — Multiplicativity, non-involutivity, fixed points, and spiral law**:
  `Papers.arxiv_2606_01668.transposeMap_varrho_mul`, `Papers.arxiv_2606_01668.varrho_cpow_log_mul`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_comp_eq_mul_branch`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_two_iter_ne_two`,
  `Papers.arxiv_2606_01668.not_involutive_transposeMap_varrho`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_exp_four_comp_ne`,
  `Papers.arxiv_2606_01668.one_sub_varrho_re_div_norm_sq_bounds`,
  `Papers.arxiv_2606_01668.abs_im_two_pi_mul_I_div_varrho_sub_one_lt_pi_iff`,
  `Papers.arxiv_2606_01668.exp_two_pi_mul_I_div_varrho_sub_one_mem_slitPlane`,
  `Papers.arxiv_2606_01668.cpow_varrho_eq_self_iff`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_eq_self_iff`,
  `Papers.arxiv_2606_01668.exp_two_pi_mul_I_div_varrho_sub_one_cpow_varrho_eq_self_iff`,
  `Papers.arxiv_2606_01668.cpow_varrho_k_two_counterexample`,
  `Papers.arxiv_2606_01668.varrho_cpow_eq_exp`, `Papers.arxiv_2606_01668.varrho_zpow_eq_exp`,
  `Papers.arxiv_2606_01668.norm_varrho_zpow`,
  `Papers.arxiv_2606_01668.arg_varrho_zpow_step`, `Papers.arxiv_2606_01668.cpow_varrho_pow_eq_exp`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_iterate`,
  `Papers.arxiv_2606_01668.arg_varrho_deg_bounds`.
- **Section 6 — The hyperoperation ladder**:
  `Papers.arxiv_2606_01668.hyperopNat`, `Papers.arxiv_2606_01668.hyperopNat_def`,
  `Papers.arxiv_2606_01668.hyperopNat_zero`,
  `Papers.arxiv_2606_01668.hyperopNat_one`, `Papers.arxiv_2606_01668.hyperopNat_two`,
  `Papers.arxiv_2606_01668.hyperopNat_three`,
  `Papers.arxiv_2606_01668.hyperopNat_succ_zero`, `Papers.arxiv_2606_01668.hyperopNat_succ_one`,
  `Papers.arxiv_2606_01668.hyperopNat_succ_succ`.
- **Section 6 — Diagonal rest states & infinite power tower**:
  `Papers.arxiv_2606_01668.add_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.nat_add_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.real_add_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.mul_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.real_rpow_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.lt_hyperopNat_of_two_le`,
  `Papers.arxiv_2606_01668.hyperopNat_diag_eq_self_iff`,
  `Papers.arxiv_2606_01668.varrho_cpow_sub_one_eq_exp`,
  `Papers.arxiv_2606_01668.varrho_cpow_sub_one_ne_one`,
  `Papers.arxiv_2606_01668.varrho_cpow_varrho_ne_varrho`,
  `Papers.arxiv_2606_01668.powerTower`, `Papers.arxiv_2606_01668.powerTower_def`,
  `Papers.arxiv_2606_01668.powerTower_zero`,
  `Papers.arxiv_2606_01668.powerTower_succ`, `Papers.arxiv_2606_01668.realPowerTower`,
  `Papers.arxiv_2606_01668.realPowerTower_def`,
  `Papers.arxiv_2606_01668.realPowerTower_zero`, `Papers.arxiv_2606_01668.realPowerTower_succ`,
  `Papers.arxiv_2606_01668.cpow_eq_self_of_tendsto_powerTower`,
  `Papers.arxiv_2606_01668.tendsto_powerTower_ne_zero`,
  `Papers.arxiv_2606_01668.exp_one_cpow_eq_self_iff`,
  `Papers.arxiv_2606_01668.exp_one_cpow_eq_self_in_strip_iff`,
  `Papers.arxiv_2606_01668.nat_lt_realPowerTower_exp_one`,
  `Papers.arxiv_2606_01668.tendsto_realPowerTower_exp_one_atTop`.

## Source correspondence

- Section 5 (`thm:transpose`, lines 173–198): `Papers.arxiv_2606_01668.transposeMap`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_eq`,
  `Papers.arxiv_2606_01668.cpow_varrho_eq_varrho_cpow_log`,
  `Papers.arxiv_2606_01668.forall_mem_slitPlane_cpow_eq_iff_ne_zero_and_eq_log`,
  `Papers.arxiv_2606_01668.forall_mem_slitPlane_cpow_eq_iff`.
- Section 5 (Properties & Figure 1, lines 200–219): `transposeMap_varrho_mul`,
  `Papers.arxiv_2606_01668.varrho_cpow_log_mul`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_comp_eq_mul_branch`,
  `Papers.arxiv_2606_01668.not_involutive_transposeMap_varrho`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_exp_four_comp_ne`,
  `Papers.arxiv_2606_01668.cpow_varrho_eq_self_iff`,
  `Papers.arxiv_2606_01668.cpow_varrho_k_two_counterexample`,
  `Papers.arxiv_2606_01668.varrho_cpow_eq_exp`, `Papers.arxiv_2606_01668.norm_varrho_zpow`,
  `Papers.arxiv_2606_01668.transposeMap_varrho_iterate`,
  `Papers.arxiv_2606_01668.arg_varrho_deg_bounds`.
- Section 6 (`thm:hyperop`, lines 221–249): `Papers.arxiv_2606_01668.hyperopNat`,
  `Papers.arxiv_2606_01668.add_self_eq_self_iff`, `Papers.arxiv_2606_01668.mul_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.real_rpow_self_eq_self_iff`,
  `Papers.arxiv_2606_01668.hyperopNat_diag_eq_self_iff`,
  `Papers.arxiv_2606_01668.varrho_cpow_varrho_ne_varrho`, `Papers.arxiv_2606_01668.powerTower`,
  `Papers.arxiv_2606_01668.realPowerTower`,
  `Papers.arxiv_2606_01668.cpow_eq_self_of_tendsto_powerTower`,
  `Papers.arxiv_2606_01668.exp_one_cpow_eq_self_in_strip_iff`,
  `Papers.arxiv_2606_01668.nat_lt_realPowerTower_exp_one`,
  `Papers.arxiv_2606_01668.tendsto_realPowerTower_exp_one_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01668

open Complex Set Filter
open scoped Topology

/-! ### Section 5: The $\varrho$-Transpose -/

private lemma varrho_ne_zero : varrho ≠ 0 := fun h ↦
  varrho_notMem_real (by simp [h])

private lemma star_varrho_ne_zero : star varrho ≠ 0 := fun h ↦
  varrho_notMem_real (by simpa using congrArg Complex.im h)

private lemma exp_star_varrho : exp (star varrho) = star varrho := by
  calc
    exp (star varrho) = star (exp varrho) := Complex.exp_conj varrho
    _ = star varrho := by rw [exp_varrho]

/-- Principal logarithm identity `Complex.log varrho = varrho`. -/
@[simp]
theorem log_varrho : log varrho = varrho := by
  conv_lhs => rw [← exp_varrho]
  exact log_exp (lt_trans (neg_lt_zero.mpr Real.pi_pos) varrho_im_pos) varrho_im_lt_pi.le

/-- Principal logarithm identity `Complex.log (star varrho) = star varrho`. -/
theorem log_star_varrho : log (star varrho) = star varrho := by
  conv_lhs => rw [← exp_star_varrho]
  have him_gt : -Real.pi < (star varrho).im := by
    simpa using neg_lt_neg varrho_im_lt_pi
  have him_le : (star varrho).im ≤ Real.pi := by
    have : (star varrho).im < 0 := by simpa using varrho_im_pos
    exact (this.trans Real.pi_pos).le
  exact log_exp him_gt him_le

/-- The $z$-transpose map $T_z(w) = w^z$ using the principal branch of the complex power. -/
noncomputable def transposeMap (z w : ℂ) : ℂ := w ^ z

/-- Definitional unfolding of `Complex.transposeMap`. -/
theorem transposeMap_def (z : ℂ) : transposeMap z = fun w ↦ w ^ z := rfl

/-- Evaluation of `Complex.transposeMap z` at `w`. -/
@[simp, grind =]
theorem transposeMap_apply (z w : ℂ) : transposeMap z w = w ^ z := rfl

/-- Transpose identity $w^\varrho = \varrho^{\log w}$ for all nonzero `w : ℂ`. -/
theorem cpow_varrho_eq_varrho_cpow_log {w : ℂ} (hw : w ≠ 0) :
    w ^ varrho = varrho ^ log w := by
  rw [cpow_def_of_ne_zero hw, cpow_def_of_ne_zero varrho_ne_zero, log_varrho, mul_comm]

/-- For every `w ∈ slitPlane`, `transposeMap varrho w = varrho ^ log w`. -/
theorem transposeMap_varrho_eq {w : ℂ} (hw : w ∈ slitPlane) :
    transposeMap varrho w = varrho ^ log w :=
  cpow_varrho_eq_varrho_cpow_log (slitPlane_ne_zero hw)

/-- The transpose identity holds for all `w ∈ slitPlane` if and only if `z ≠ 0` and
`z = Complex.log z`. -/
theorem forall_mem_slitPlane_cpow_eq_iff_ne_zero_and_eq_log {z : ℂ} :
    (∀ w ∈ slitPlane, w ^ z = z ^ log w) ↔ z ≠ 0 ∧ z = log z := by
  refine ⟨fun h ↦ ?_, fun ⟨hz, hlog⟩ w hw ↦ ?_⟩
  · have h2 : (2 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have hx_ne : z ≠ 0 := by
      intro hz0
      have eq2 := h 2 h2
      subst hz0
      have hlog2 : log (2 : ℂ) ≠ 0 := by
        rw [← ofNat_log, ofReal_ne_zero]
        exact (Real.log_pos (by norm_num)).ne'
      simp [hlog2] at eq2
    have hexp_t : ∀ t : ℝ, exp ((t : ℂ) * (z - log z)) = 1 := by
      intro t
      have ht_mem : ((Real.exp t : ℝ) : ℂ) ∈ slitPlane :=
        ofReal_mem_slitPlane.mpr (Real.exp_pos t)
      have hwt := h ((Real.exp t : ℝ) : ℂ) ht_mem
      have hlog_et : log ((Real.exp t : ℝ) : ℂ) = (t : ℂ) := by
        rw [← ofReal_log (Real.exp_pos t).le, Real.log_exp]
      have hw_ne : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by
        rw [ofReal_ne_zero]
        exact (Real.exp_pos t).ne'
      rw [cpow_def_of_ne_zero hw_ne, cpow_def_of_ne_zero hx_ne, hlog_et] at hwt
      rw [mul_sub, exp_sub, div_eq_one_iff_eq (exp_ne_zero _)]
      simpa [mul_comm] using hwt
    obtain ⟨m, hm⟩ := exp_eq_one_iff.mp (by simpa using hexp_t 1)
    have hm0 : m = 0 := by
      by_contra hm_ne
      have ht := hexp_t ((2 * (m : ℝ))⁻¹)
      have harg : (((2 * (m : ℝ))⁻¹ : ℝ) : ℂ) * (z - log z) = Real.pi * I := by
        rw [hm]
        have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
        push_cast
        field_simp [hm_c]
      rw [harg, exp_pi_mul_I] at ht
      norm_num at ht
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact ⟨hx_ne, hm⟩
  · have hw_ne : w ≠ 0 := slitPlane_ne_zero hw
    rw [cpow_def_of_ne_zero hw_ne, cpow_def_of_ne_zero hz]
    conv_lhs => rw [hlog]
    rw [mul_comm]

/-- Converse and equivalence for the transpose identity: `w ^ z = z ^ log w` holds for all
`w ∈ slitPlane` if and only if `z = varrho` or `z = star varrho`. -/
theorem forall_mem_slitPlane_cpow_eq_iff {z : ℂ} :
    (∀ w ∈ slitPlane, w ^ z = z ^ log w) ↔ z = varrho ∨ z = star varrho := by
  rw [forall_mem_slitPlane_cpow_eq_iff_ne_zero_and_eq_log]
  refine ⟨fun ⟨hz, hlog⟩ ↦ ?_, ?_⟩
  · have hexp : exp z = z := by
      conv_lhs => rw [hlog]
      exact exp_log hz
    have him_neg_pi : -Real.pi < z.im := by
      rw [hlog]
      exact neg_pi_lt_log_im z
    have him_le_pi : z.im ≤ Real.pi := by
      rw [hlog]
      exact log_im_le_pi z
    obtain ⟨n, rfl | rfl⟩ := exp_eq_self_iff_exists_varrhoBranch.mp hexp
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl varrho_def.symm
      · exfalso
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hgt : Real.pi < (varrhoBranch n).im := by
          nlinarith [varrhoBranch_im_gt n, Real.pi_pos]
        linarith
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr (congrArg star varrho_def.symm)
      · exfalso
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hlt : (star (varrhoBranch n)).im < -Real.pi := by
          have : (star (varrhoBranch n)).im = -(varrhoBranch n).im := rfl
          rw [this]
          nlinarith [varrhoBranch_im_gt n, Real.pi_pos]
        linarith
  · rintro (rfl | rfl)
    · exact ⟨varrho_ne_zero, log_varrho.symm⟩
    · exact ⟨star_varrho_ne_zero, log_star_varrho.symm⟩

/-! ### Section 5: Properties of the $\varrho$-Transpose -/

/-- Multiplicativity of $T_\varrho$ when `arg a + arg b ∈ Ioc (-Real.pi) Real.pi` (no branch cut
crossed). -/
theorem transposeMap_varrho_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (harg : arg a + arg b ∈ Ioc (-Real.pi) Real.pi) :
    transposeMap varrho (a * b) = transposeMap varrho a * transposeMap varrho b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [transposeMap_apply]
  rw [cpow_def_of_ne_zero hab, cpow_def_of_ne_zero ha, cpow_def_of_ne_zero hb,
    log_mul ha hb harg, add_mul, exp_add]

/-- Multiplicativity in the $\varrho^{\log}$ form when `arg a + arg b ∈ Ioc (-Real.pi) Real.pi`. -/
theorem varrho_cpow_log_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (harg : arg a + arg b ∈ Ioc (-Real.pi) Real.pi) :
    varrho ^ log (a * b) = varrho ^ log a * varrho ^ log b := by
  rw [log_mul ha hb harg, cpow_add _ _ varrho_ne_zero]

/-- Iterating $T_\varrho$ twice yields $z^{\varrho^2}$ up to an integer branch factor
`exp (2 * Real.pi * I * k * varrho)`. -/
theorem transposeMap_varrho_comp_eq_mul_branch (z : ℂ) :
    ∃ k : ℤ, transposeMap varrho (transposeMap varrho z) =
      z ^ (varrho ^ 2) * exp (2 * Real.pi * I * k * varrho) := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨0, ?_⟩
    have hsq_ne : varrho ^ 2 ≠ 0 := pow_ne_zero 2 varrho_ne_zero
    simp [transposeMap_apply, zero_cpow varrho_ne_zero, zero_cpow hsq_ne]
  · obtain ⟨k, hk⟩ := log_exp_exists (log z * varrho)
    refine ⟨k, ?_⟩
    have hpow_ne : z ^ varrho ≠ 0 := (cpow_ne_zero_iff.mpr (Or.inl hz))
    simp only [transposeMap_apply]
    rw [cpow_def_of_ne_zero hpow_ne, cpow_def_of_ne_zero hz, hk, cpow_def_of_ne_zero hz]
    rw [add_mul, exp_add]
    congr 1
    · rw [sq, mul_assoc]
    · ring_nf

/-- Concrete non-involution witness: `transposeMap varrho (transposeMap varrho 2) ≠ 2`. -/
theorem transposeMap_varrho_two_iter_ne_two :
    transposeMap varrho (transposeMap varrho 2) ≠ 2 := by
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hlog2_eq : log (2 : ℂ) = (Real.log 2 : ℂ) := ofNat_log.symm
  have hlog2_im_pos : 0 < (log 2 * varrho).im := by
    rw [hlog2_eq, im_ofReal_mul]
    exact mul_pos (Real.log_pos (by norm_num)) varrho_im_pos
  have hlog2_im_lt : (log 2 * varrho).im < Real.pi := by
    rw [hlog2_eq, im_ofReal_mul]
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 : Real.log 2 * varrho.im < 1 * (Real.pi / 2) :=
      mul_lt_mul hlog2_lt varrho_im_lt_pi_div_two.le varrho_im_pos zero_le_one
    linarith [Real.pi_pos]
  have hlog_pow : log ((2 : ℂ) ^ varrho) = log 2 * varrho := by
    rw [cpow_def_of_ne_zero h2_ne]
    exact log_exp (lt_trans (neg_lt_zero.mpr Real.pi_pos) hlog2_im_pos) hlog2_im_lt.le
  have hpow_ne : (2 : ℂ) ^ varrho ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h2_ne)
  have heq : transposeMap varrho (transposeMap varrho 2) = exp (Real.log 2 * varrho ^ 2) := by
    simp only [transposeMap_apply]
    rw [cpow_def_of_ne_zero hpow_ne, hlog_pow, hlog2_eq]
    ring_nf
  have hre_neg : (Real.log 2 * varrho ^ 2).re < 0 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq_re : (varrho ^ 2).re = varrho.re ^ 2 - varrho.im ^ 2 := by
      rw [sq, mul_re]
      ring
    have hsq_neg : (varrho ^ 2).re < 0 := by
      rw [hsq_re]
      nlinarith [varrho_re_pos, varrho_re_lt_d14, varrho_im_gt_d14]
    rw [re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hlog2_pos hsq_neg
  have hnorm_lt : ‖transposeMap varrho (transposeMap varrho 2)‖ < 1 := by
    rw [heq, norm_exp, Real.exp_lt_one_iff]
    exact hre_neg
  intro h
  have hnorm2 : ‖transposeMap varrho (transposeMap varrho 2)‖ = 2 := by
    rw [h]
    norm_num
  linarith

/-- $T_\varrho$ is not an involution on $\mathbb{C}$ (nor on `slitPlane`). -/
theorem not_involutive_transposeMap_varrho :
    ¬ Function.Involutive (transposeMap varrho) := by
  intro h
  exact transposeMap_varrho_two_iter_ne_two (h 2)

/-- Branch-cut discrepancy at `exp 4`: `T_ϱ (T_ϱ (exp 4)) ≠ (exp 4) ^ (ϱ ^ 2)`. -/
theorem transposeMap_varrho_exp_four_comp_ne :
    transposeMap varrho (transposeMap varrho (exp 4)) ≠ (exp 4) ^ (varrho ^ 2) := by
  have hexp4_ne : exp (4 : ℂ) ≠ 0 := exp_ne_zero 4
  have hlog4 : log (exp (4 : ℂ)) = 4 :=
    log_exp (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_pos.le)
  have hstep1 : transposeMap varrho (exp 4) = exp (4 * varrho) := by
    simp only [transposeMap_apply]
    rw [cpow_def_of_ne_zero hexp4_ne, hlog4]
  have him_lo : -Real.pi < (4 * varrho - 2 * Real.pi * I).im := by
    have him_eq : (4 * varrho - 2 * Real.pi * I).im = 4 * varrho.im - 2 * Real.pi := by
      simp
    rw [him_eq]
    linarith [varrho_im_gt_d14, Real.pi_gt_three, Real.pi_lt_four]
  have him_hi : (4 * varrho - 2 * Real.pi * I).im ≤ Real.pi := by
    have him_eq : (4 * varrho - 2 * Real.pi * I).im = 4 * varrho.im - 2 * Real.pi := by
      simp
    rw [him_eq]
    linarith [varrho_im_lt_d14, Real.pi_gt_three]
  have hlog_step1 : log (exp (4 * varrho)) = 4 * varrho - 2 * Real.pi * I := by
    have hexp_per : exp (4 * varrho) = exp (4 * varrho - 2 * Real.pi * I) := by
      rw [sub_eq_add_neg, exp_add]
      have : exp (-(2 * Real.pi * I)) = 1 := by
        rw [exp_neg, exp_two_pi_mul_I, inv_one]
      rw [this, mul_one]
    rw [hexp_per]
    exact log_exp him_lo him_hi
  have hcomp : transposeMap varrho (transposeMap varrho (exp 4)) =
      (exp 4) ^ (varrho ^ 2) * exp (-2 * Real.pi * I * varrho) := by
    rw [hstep1]
    simp only [transposeMap_apply]
    rw [cpow_def_of_ne_zero (exp_ne_zero _), hlog_step1, cpow_def_of_ne_zero hexp4_ne, hlog4]
    rw [sub_mul, exp_sub, div_eq_mul_inv, ← exp_neg]
    congr 1
    · rw [sq, mul_assoc]
    · congr 1
      ring
  intro heq
  rw [hcomp] at heq
  have hpow_ne : (exp 4) ^ (varrho ^ 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hexp4_ne)
  have hbr : exp (-2 * Real.pi * I * varrho) = 1 := by
    have := mul_left_cancel₀ hpow_ne (heq.trans (mul_one _).symm)
    exact this
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp hbr
  have hm' : -varrho = m := by
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    apply mul_left_cancel₀ h2pi
    calc
      2 * Real.pi * I * (-varrho) = -2 * Real.pi * I * varrho := by ring
      _ = m * (2 * Real.pi * I) := hm
      _ = 2 * Real.pi * I * m := by ring
  have him0 : varrho.im = 0 := by
    have := congrArg Complex.im hm'
    simpa using this
  exact varrho_notMem_real him0

private lemma varrho_sub_one_ne_zero : varrho - 1 ≠ 0 := by
  intro h
  have him : (varrho - 1).im = 0 := congrArg Complex.im h
  have him' : varrho.im = 0 := by simpa using him
  exact varrho_notMem_real him'

/-- Certified bounds `1 / 4 < (1 - varrho.re) / ‖varrho - 1‖ ^ 2 < 1 / 2`. -/
theorem one_sub_varrho_re_div_norm_sq_bounds :
    (1 / 4 : ℝ) < (1 - varrho.re) / ‖varrho - 1‖ ^ 2 ∧
      (1 - varrho.re) / ‖varrho - 1‖ ^ 2 < 1 / 2 := by
  have hnorm_sq : ‖varrho - 1‖ ^ 2 = (1 - varrho.re) ^ 2 + varrho.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  have hnum_lo : (0.68 : ℝ) < 1 - varrho.re := by linarith [varrho_re_lt_d14]
  have hnum_hi : 1 - varrho.re < (0.69 : ℝ) := by linarith [varrho_re_gt_d14]
  have hsq_lo : (2.23 : ℝ) < ‖varrho - 1‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [varrho_im_gt_d14]
  have hsq_hi : ‖varrho - 1‖ ^ 2 < (2.28 : ℝ) := by
    rw [hnorm_sq]
    nlinarith [varrho_im_pos, varrho_im_lt_d14, hnum_lo, hnum_hi]
  have hsq_pos : 0 < ‖varrho - 1‖ ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hsq_pos]
    linarith
  · rw [div_lt_div_iff₀ hsq_pos (by norm_num)]
    linarith

private lemma two_pi_mul_I_div_varrho_sub_one_im (k : ℤ) :
    (2 * Real.pi * I * k / (varrho - 1)).im =
      -2 * Real.pi * k * ((1 - varrho.re) / ‖varrho - 1‖ ^ 2) := by
  have hinv : (varrho - 1)⁻¹ = star (varrho - 1) * ((‖varrho - 1‖ ^ 2)⁻¹ : ℝ) := by
    rw [inv_def, normSq_eq_norm_sq]
    rfl
  have hnum : (2 * Real.pi * I * k * star (varrho - 1)).im =
      -2 * Real.pi * k * (1 - varrho.re) := by
    have hre : (star (varrho - 1)).re = varrho.re - 1 := by simp
    have him : (star (varrho - 1)).im = -varrho.im := by simp
    have h2pi_re : (2 * Real.pi * I * k).re = 0 := by simp
    have h2pi_im : (2 * Real.pi * I * k).im = 2 * Real.pi * k := by simp
    rw [mul_im, h2pi_re, h2pi_im, hre]
    ring
  rw [div_eq_mul_inv, hinv, ← mul_assoc, im_mul_ofReal, hnum]
  ring

private lemma abs_im_two_pi_mul_I_div_varrho_sub_one_eq (k : ℤ) :
    |(2 * Real.pi * I * k / (varrho - 1)).im| =
      2 * Real.pi * |(k : ℝ)| * ((1 - varrho.re) / ‖varrho - 1‖ ^ 2) := by
  have hratio_pos : 0 < (1 - varrho.re) / ‖varrho - 1‖ ^ 2 := by
    linarith [one_sub_varrho_re_div_norm_sq_bounds.1]
  rw [two_pi_mul_I_div_varrho_sub_one_im, abs_mul, abs_mul, abs_mul, abs_neg, abs_two,
    abs_of_pos Real.pi_pos, abs_of_pos hratio_pos]

private lemma pi_lt_abs_im_two_pi_mul_I_div_varrho_sub_one {k : ℤ}
    (hk : ¬ (k = -1 ∨ k = 0 ∨ k = 1)) :
    Real.pi < |(2 * Real.pi * I * k / (varrho - 1)).im| := by
  have hk_int : k ≤ -2 ∨ 2 ≤ k := by omega
  have hk_abs : (2 : ℝ) ≤ |(k : ℝ)| := by
    rcases hk_int with hk_neg | hk_pos
    · have hk_real : (k : ℝ) ≤ -2 := by exact_mod_cast hk_neg
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      rw [abs_of_nonneg (by linarith)]
      exact hk_real
  obtain ⟨hlo, _⟩ := one_sub_varrho_re_div_norm_sq_bounds
  rw [abs_im_two_pi_mul_I_div_varrho_sub_one_eq]
  have h2pi_k : 0 < 2 * Real.pi * |(k : ℝ)| := by positivity
  calc
    Real.pi = 2 * Real.pi * (2 : ℝ) * (1 / 4 : ℝ) := by ring
    _ ≤ 2 * Real.pi * |(k : ℝ)| * (1 / 4 : ℝ) := by gcongr
    _ < 2 * Real.pi * |(k : ℝ)| * ((1 - varrho.re) / ‖varrho - 1‖ ^ 2) :=
      mul_lt_mul_of_pos_left hlo h2pi_k

/-- The exponent `2 * π * I * k / (varrho - 1)` lies in the open principal strip
`|(·).im| < π` if and only if `k ∈ {-1, 0, 1}`. -/
theorem abs_im_two_pi_mul_I_div_varrho_sub_one_lt_pi_iff (k : ℤ) :
    |(2 * Real.pi * I * k / (varrho - 1)).im| < Real.pi ↔ k = -1 ∨ k = 0 ∨ k = 1 := by
  obtain ⟨_, hhi⟩ := one_sub_varrho_re_div_norm_sq_bounds
  constructor
  · intro hlt
    by_contra hk
    linarith [pi_lt_abs_im_two_pi_mul_I_div_varrho_sub_one hk]
  · rw [abs_im_two_pi_mul_I_div_varrho_sub_one_eq]
    rintro (rfl | rfl | rfl)
    · have hk1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
      rw [hk1]
      nlinarith [Real.pi_pos]
    · simp [Real.pi_pos]
    · have hk1 : |((1 : ℤ) : ℝ)| = 1 := by norm_num
      rw [hk1]
      nlinarith [Real.pi_pos]

/-- For `k ∈ {-1, 0, 1}`, the fixed point `exp (2 * π * I * k / (varrho - 1))` lies in
`Complex.slitPlane`. -/
theorem exp_two_pi_mul_I_div_varrho_sub_one_mem_slitPlane {k : ℤ}
    (hk : k = -1 ∨ k = 0 ∨ k = 1) :
    exp (2 * Real.pi * I * k / (varrho - 1)) ∈ slitPlane := by
  have him : |(2 * Real.pi * I * k / (varrho - 1)).im| < Real.pi :=
    (abs_im_two_pi_mul_I_div_varrho_sub_one_lt_pi_iff k).mpr hk
  have him_bounds := abs_lt.mp him
  rw [exp_mem_slitPlane, (toIocMod_eq_self Real.two_pi_pos).mpr ⟨him_bounds.1, by
    linarith [him_bounds.2]⟩]
  exact him_bounds.2.ne

/-- Exact fixed-point characterization for `w ^ varrho = w` on `w ≠ 0` (corrected form of
Section 5, `L205`): only `k ∈ {-1, 0, 1}` occur. -/
theorem cpow_varrho_eq_self_iff {w : ℂ} (hw : w ≠ 0) :
    w ^ varrho = w ↔ ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
      w = exp (2 * Real.pi * I * k / (varrho - 1)) := by
  constructor
  · intro hfix
    have hlog_exp : exp ((varrho - 1) * log w) = 1 := by
      have hpow : w ^ varrho = exp (log w * varrho) := cpow_def_of_ne_zero hw varrho
      have hw_exp : w = exp (log w) := (exp_log hw).symm
      rw [sub_mul, one_mul, exp_sub, div_eq_one_iff_eq (exp_ne_zero _)]
      rw [mul_comm, ← hpow, ← hw_exp]
      exact hfix
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp hlog_exp
    have hlog_eq : log w = 2 * Real.pi * I * k / (varrho - 1) := by
      rw [eq_div_iff varrho_sub_one_ne_zero, mul_comm _ (varrho - 1), hk]
      ring
    have hle_pi : |(2 * Real.pi * I * k / (varrho - 1)).im| ≤ Real.pi := by
      rw [← hlog_eq]
      exact abs_le.mpr ⟨(neg_pi_lt_log_im w).le, log_im_le_pi w⟩
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
      by_contra hnot
      linarith [pi_lt_abs_im_two_pi_mul_I_div_varrho_sub_one hnot]
    refine ⟨k, hk_cases, ?_⟩
    rw [← exp_log hw, hlog_eq]
  · rintro ⟨k, hk, rfl⟩
    have him := abs_lt.mp ((abs_im_two_pi_mul_I_div_varrho_sub_one_lt_pi_iff k).mpr hk)
    have hlog_eq : log (exp (2 * Real.pi * I * k / (varrho - 1))) =
        2 * Real.pi * I * k / (varrho - 1) := log_exp him.1 him.2.le
    rw [cpow_def_of_ne_zero (exp_ne_zero _), hlog_eq]
    have hexp_eq : 2 * Real.pi * I * k / (varrho - 1) * varrho =
        2 * Real.pi * I * k / (varrho - 1) + k * (2 * Real.pi * I) := by
      field_simp [varrho_sub_one_ne_zero]
      ring
    rw [hexp_eq, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Fixed points of `transposeMap varrho` on `slitPlane` are exactly
`exp (2 * π * I * k / (varrho - 1))` for `k ∈ {-1, 0, 1}`. -/
theorem transposeMap_varrho_eq_self_iff {w : ℂ} (hw : w ∈ slitPlane) :
    transposeMap varrho w = w ↔ ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
      w = exp (2 * Real.pi * I * k / (varrho - 1)) := by
  simpa [transposeMap_apply] using cpow_varrho_eq_self_iff (slitPlane_ne_zero hw)

/-- Among all points `w = exp (2 * π * I * k / (varrho - 1))` (`k : ℤ`), `w ^ varrho = w` holds
if and only if `k ∈ {-1, 0, 1}`. -/
theorem exp_two_pi_mul_I_div_varrho_sub_one_cpow_varrho_eq_self_iff (k : ℤ) :
    let w := exp (2 * Real.pi * I * k / (varrho - 1))
    w ^ varrho = w ↔ k = -1 ∨ k = 0 ∨ k = 1 := by
  intro w
  refine ⟨fun hfix ↦ ?_, fun hk ↦ (cpow_varrho_eq_self_iff (exp_ne_zero _)).mpr ⟨k, hk, rfl⟩⟩
  obtain ⟨m, hm⟩ := log_exp_exists (2 * Real.pi * I * k / (varrho - 1))
  have hlog_exp : exp ((varrho - 1) * log w) = 1 := by
    rw [sub_mul, one_mul, exp_sub, div_eq_one_iff_eq (exp_ne_zero _), mul_comm]
    rw [← cpow_def_of_ne_zero (exp_ne_zero _), hfix]
    exact (exp_log (exp_ne_zero _)).symm
  have hper : exp (m * (2 * Real.pi * I) * (varrho - 1)) = 1 := by
    have hmul_eq : (varrho - 1) * log w =
        k * (2 * Real.pi * I) + m * (2 * Real.pi * I) * (varrho - 1) := by
      dsimp [w]
      rw [hm, mul_add]
      congr 1
      · field_simp [varrho_sub_one_ne_zero]
      · ring
    rw [hmul_eq, exp_add, exp_int_mul_two_pi_mul_I, one_mul] at hlog_exp
    exact hlog_exp
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp hper
  have hm0 : m = 0 := by
    have hmul : (m : ℂ) * (varrho - 1) = n := by
      apply mul_right_cancel₀ two_pi_I_ne_zero
      calc
        (m : ℂ) * (varrho - 1) * (2 * Real.pi * I) = m * (2 * Real.pi * I) * (varrho - 1) := by
          ring
        _ = n * (2 * Real.pi * I) := hn
    have him0 : (m : ℝ) * varrho.im = 0 := by
      have := congrArg Complex.im hmul
      simpa using this
    rcases mul_eq_zero.mp him0 with hm_real | hvar_im
    · exact Int.cast_eq_zero.mp hm_real
    · exact absurd hvar_im varrho_notMem_real
  have hlog_w : log w = 2 * Real.pi * I * k / (varrho - 1) := by
    dsimp [w]
    rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]
  have hle_pi : |(2 * Real.pi * I * k / (varrho - 1)).im| ≤ Real.pi := by
    rw [← hlog_w]
    exact abs_le.mpr ⟨(neg_pi_lt_log_im w).le, log_im_le_pi w⟩
  by_contra hk
  linarith [pi_lt_abs_im_two_pi_mul_I_div_varrho_sub_one hk]

/-- Explicit erratum witness for Section 5 (`L205`): at `k = 2`,
`w₂ := exp (2 * π * I * 2 / (varrho - 1))` lies in `slitPlane` and satisfies `‖w₂ ^ varrho‖ < ‖w₂‖`
(hence `w₂ ^ varrho ≠ w₂`). -/
theorem cpow_varrho_k_two_counterexample :
    let w₂ := exp (2 * Real.pi * I * 2 / (varrho - 1))
    w₂ ∈ slitPlane ∧ ‖w₂ ^ varrho‖ < ‖w₂‖ ∧ w₂ ^ varrho ≠ w₂ := by
  intro w₂
  let u₂ : ℂ := 2 * Real.pi * I * 2 / (varrho - 1)
  have hu₂_def : w₂ = exp u₂ := rfl
  obtain ⟨hlo, hhi⟩ := one_sub_varrho_re_div_norm_sq_bounds
  have hu₂_im : u₂.im = -4 * Real.pi * ((1 - varrho.re) / ‖varrho - 1‖ ^ 2) := by
    have hu₂_eq : u₂ = 2 * Real.pi * I * ((2 : ℤ) : ℂ) / (varrho - 1) := by
      dsimp [u₂]
      norm_num
    rw [hu₂_eq, two_pi_mul_I_div_varrho_sub_one_im 2]
    push_cast
    ring
  have h2pi_im : (2 * Real.pi * I : ℂ).im = 2 * Real.pi := by simp
  have him_gt : 0 < (u₂ + 2 * Real.pi * I).im := by
    rw [add_im, h2pi_im, hu₂_im]
    nlinarith [Real.pi_pos]
  have him_lt : (u₂ + 2 * Real.pi * I).im < Real.pi := by
    rw [add_im, h2pi_im, hu₂_im]
    nlinarith [Real.pi_pos]
  have hw₂_eq : w₂ = exp (u₂ + 2 * Real.pi * I) := by
    rw [hu₂_def, exp_add, exp_two_pi_mul_I, mul_one]
  have hw₂_slit : w₂ ∈ slitPlane := by
    rw [hw₂_eq, exp_mem_slitPlane, (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by
      linarith⟩]
    exact him_lt.ne
  have hlog_w₂ : log w₂ = u₂ + 2 * Real.pi * I := by
    rw [hw₂_eq]
    exact log_exp (by linarith) him_lt.le
  have hpow_w₂ : w₂ ^ varrho = w₂ * exp (2 * Real.pi * I * varrho) := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hw₂_slit), hlog_w₂, hu₂_def]
    have hu_mul : u₂ * varrho = u₂ + (2 : ℤ) * (2 * Real.pi * I) := by
      dsimp [u₂]
      field_simp [varrho_sub_one_ne_zero]
      push_cast
      ring
    rw [add_mul, hu_mul, add_assoc, add_comm ((2 : ℤ) * (2 * Real.pi * I)), ← add_assoc,
      exp_add, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hnorm_lt : ‖w₂ ^ varrho‖ < ‖w₂‖ := by
    rw [hpow_w₂, norm_mul]
    have hre_neg : (2 * Real.pi * I * varrho).re < 0 := by
      have hre : (2 * Real.pi * I * varrho).re = -2 * Real.pi * varrho.im := by
        simp [mul_assoc]
      rw [hre]
      nlinarith [Real.pi_pos, varrho_im_pos]
    have hexp_lt : ‖exp (2 * Real.pi * I * varrho)‖ < 1 := by
      rw [norm_exp, Real.exp_lt_one_iff]
      exact hre_neg
    have hw₂_norm_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (slitPlane_ne_zero hw₂_slit)
    exact mul_lt_of_lt_one_right hw₂_norm_pos hexp_lt
  exact ⟨hw₂_slit, hnorm_lt, fun h ↦ hnorm_lt.ne (congrArg norm h)⟩

/-- Exponential representation on the logarithmic spiral: `varrho ^ t = exp (t * varrho)`. -/
theorem varrho_cpow_eq_exp (t : ℂ) : varrho ^ t = exp (t * varrho) := by
  rw [cpow_def_of_ne_zero varrho_ne_zero, log_varrho, mul_comm]

/-- Integer-power spiral law: `varrho ^ k = exp (k * varrho)`. -/
theorem varrho_zpow_eq_exp (k : ℤ) : varrho ^ k = exp (k * varrho) := by
  rw [← cpow_intCast, varrho_cpow_eq_exp]

/-- Modulus scaling along the spiral: `‖varrho ^ k‖ = ‖varrho‖ ^ k`. -/
theorem norm_varrho_zpow (k : ℤ) : ‖varrho ^ k‖ = ‖varrho‖ ^ k :=
  norm_zpow varrho k

/-- Angle rotation at each spiral step: `(arg (varrho ^ (k + 1)) : Real.Angle) = arg (varrho ^ k) +
arg varrho`. -/
theorem arg_varrho_zpow_step (k : ℤ) :
    (arg (varrho ^ (k + 1)) : Real.Angle) = (arg (varrho ^ k) : Real.Angle) + arg varrho := by
  rw [zpow_add₀ varrho_ne_zero, zpow_one,
    arg_mul_coe_angle (zpow_ne_zero k varrho_ne_zero) varrho_ne_zero]

/-- Iterated exponential formula `z ^ (varrho ^ k) = exp (varrho ^ k * log z)` for `z ≠ 0`. -/
theorem cpow_varrho_pow_eq_exp {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    z ^ (varrho ^ k) = exp (varrho ^ k * log z) := by
  rw [cpow_def_of_ne_zero hz, mul_comm]

/-- Iterated transpose formula `(transposeMap varrho)^[k] z = z ^ (varrho ^ k)` when no branch
cut is crossed along the orbit. -/
theorem transposeMap_varrho_iterate {z : ℂ} (hz : z ≠ 0) (k : ℕ)
    (hbranch : ∀ j < k, (varrho ^ j * log z).im ∈ Ioc (-Real.pi) Real.pi) :
    (transposeMap varrho)^[k] z = z ^ (varrho ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with rfl | k
    · simp [transposeMap_apply]
    · have ih' := ih fun j hj ↦ hbranch j (Nat.lt_succ_of_lt hj)
      have hj : (varrho ^ (k + 1) * log z).im ∈ Ioc (-Real.pi) Real.pi :=
        hbranch (k + 1) (Nat.lt_succ_self _)
      rw [Function.iterate_succ_apply', ih']
      simp only [transposeMap_apply]
      rw [cpow_varrho_pow_eq_exp hz (k + 1), cpow_def_of_ne_zero (exp_ne_zero _),
        log_exp hj.1 hj.2, cpow_varrho_pow_eq_exp hz (k + 2)]
      congr 1
      rw [pow_succ varrho (k + 1), pow_succ varrho k]
      ring

/-- Degree bounds on the rotation angle: `76 < arg varrho * 180 / π < 77`. -/
theorem arg_varrho_deg_bounds :
    76 < arg varrho * 180 / Real.pi ∧ arg varrho * 180 / Real.pi < 77 := by
  rw [arg_varrho_eq_im]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lo : (3.1415 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := lt_of_lt_of_le Real.pi_lt_d4 (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]
    nlinarith [varrho_im_gt_d14]
  · rw [div_lt_iff₀ hpi_pos]
    nlinarith [varrho_im_lt_d14]

/-! ### Section 6: The Hyperoperation Ladder -/

/-- Goodstein's hyperoperation sequence `H_n(a, b)` on `ℕ`:
`H_0(a, b) = b + 1`, `H_1(a, b) = a + b`, `H_2(a, b) = a * b`, `H_3(a, b) = a ^ b`, and for
`n ≥ 3`, `H_{n+1}(a, 0) = 1` and `H_{n+1}(a, b + 1) = H_n(a, H_{n+1}(a, b))`. -/
def hyperopNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b + 1
  | 1, a, b => a + b
  | 2, a, b => a * b
  | 3, a, b => a ^ b
  | n + 4, a, b => Nat.rec 1 (fun _ acc ↦ hyperopNat (n + 3) a acc) b

/-- Definitional unfolding of `Complex.hyperopNat`. -/
theorem hyperopNat_def (n a b : ℕ) :
    hyperopNat n a b =
      match n with
      | 0 => b + 1
      | 1 => a + b
      | 2 => a * b
      | 3 => a ^ b
      | m + 4 =>
        match b with
        | 0 => 1
        | b' + 1 => hyperopNat (m + 3) a (hyperopNat (m + 4) a b') := by
  rcases n with _ | _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · rfl
  · cases b <;> rfl

/-- Zeroth hyperoperation (succession): `H_0(a, b) = b + 1`. -/
@[simp, grind =]
theorem hyperopNat_zero (a b : ℕ) : hyperopNat 0 a b = b + 1 := rfl

/-- First hyperoperation (addition): `H_1(a, b) = a + b`. -/
@[simp, grind =]
theorem hyperopNat_one (a b : ℕ) : hyperopNat 1 a b = a + b := rfl

/-- Second hyperoperation (multiplication): `H_2(a, b) = a * b`. -/
@[simp, grind =]
theorem hyperopNat_two (a b : ℕ) : hyperopNat 2 a b = a * b := rfl

/-- Third hyperoperation (exponentiation): `H_3(a, b) = a ^ b`. -/
@[simp, grind =]
theorem hyperopNat_three (a b : ℕ) : hyperopNat 3 a b = a ^ b := rfl

/-- Empty-tower identity `H_{n+1}(a, 0) = 1` for `n ≥ 2`. -/
theorem hyperopNat_succ_zero {n : ℕ} (hn : 2 ≤ n) (a : ℕ) : hyperopNat (n + 1) a 0 = 1 := by
  rcases n with _ | _ | _ | m
  · omega
  · omega
  · simp
  · rfl

/-- Singleton-tower identity `H_{n+1}(a, 1) = a` for `n ≥ 3`. -/
theorem hyperopNat_succ_one {n : ℕ} (hn : 3 ≤ n) (a : ℕ) : hyperopNat (n + 1) a 1 = a := by
  induction n, hn using Nat.le_induction with
  | base => simp [hyperopNat]
  | succ m hm ih =>
    rcases m with _ | _ | _ | k
    · omega
    · omega
    · omega
    · change hyperopNat (k + 4) a (hyperopNat (k + 5) a 0) = a
      have h0 : hyperopNat (k + 5) a 0 = 1 := rfl
      rw [h0]
      exact ih

/-- Goodstein recurrence `H_{n+1}(a, b + 1) = H_n(a, H_{n+1}(a, b))` for all `n a b : ℕ`. -/
theorem hyperopNat_succ_succ (n a b : ℕ) :
    hyperopNat (n + 1) a (b + 1) = hyperopNat n a (hyperopNat (n + 1) a b) := by
  rcases n with _ | _ | _ | m
  · simp [add_assoc]
  · simp [mul_add, add_comm]
  · simp [pow_succ, mul_comm]
  · rfl

/-- Additive rest states on `ℂ`: `x + x = x ↔ x = 0`. -/
theorem add_self_eq_self_iff {x : ℂ} : x + x = x ↔ x = 0 :=
  ⟨fun h ↦ by simpa using congrArg (· - x) h, fun h ↦ by simp [h]⟩

/-- Additive rest states on `ℕ`: `x + x = x ↔ x = 0`. -/
theorem nat_add_self_eq_self_iff {x : ℕ} : x + x = x ↔ x = 0 := by omega

/-- Additive rest states on `ℝ`: `x + x = x ↔ x = 0`. -/
theorem real_add_self_eq_self_iff {x : ℝ} : x + x = x ↔ x = 0 :=
  ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

/-- Multiplicative rest states on `ℂ`: `x * x = x ↔ x = 0 ∨ x = 1`. -/
theorem mul_self_eq_self_iff {x : ℂ} : x * x = x ↔ x = 0 ∨ x = 1 := by
  have hfac : x * (x - 1) = 0 ↔ x * x = x := by
    rw [mul_sub, mul_one, sub_eq_zero]
  rw [← hfac, mul_eq_zero, sub_eq_zero]

/-- Exponential diagonal rest states on `ℝ_{> 0}`: `x ^ x = x ↔ x = 1`. -/
theorem real_rpow_self_eq_self_iff {x : ℝ} (hx : 0 < x) : x ^ x = x ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hlog : Real.log (x ^ x) = Real.log x := congrArg Real.log h
  rw [Real.log_rpow hx] at hlog
  have hmul : (x - 1) * Real.log x = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | hlog0
  · linarith
  · rcases Real.log_eq_zero.mp hlog0 with rfl | rfl | rfl
    · linarith
    · rfl
    · linarith

/-- Strict growth `b < hyperopNat n a b` whenever `3 ≤ n` and `2 ≤ a`. -/
theorem lt_hyperopNat_of_two_le {n a : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a) (b : ℕ) :
    b < hyperopNat n a b := by
  induction n, hn using Nat.le_induction generalizing b with
  | base =>
    rw [hyperopNat_three]
    exact Nat.lt_pow_self (by omega)
  | succ m hm ih =>
    induction b with
    | zero =>
      rw [hyperopNat_succ_zero (by omega)]
      omega
    | succ b ihb =>
      rw [hyperopNat_succ_succ]
      exact Nat.lt_of_le_of_lt ihb (ih (hyperopNat (m + 1) a b))

/-- Every diagonal rest state of `hyperopNat n` (`n ≥ 3`, `x ≥ 1`) is `x = 1`. -/
theorem hyperopNat_diag_eq_self_iff {n x : ℕ} (hn : 3 ≤ n) (hx : 1 ≤ x) :
    hyperopNat n x x = x ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hx1
    · rfl
    · exact absurd h (lt_hyperopNat_of_two_le hn hx1 x).ne'
  · rintro rfl
    rcases eq_or_lt_of_le hn with rfl | hn3
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hyperopNat_succ_one (by omega) 1

/-- Direct exponential form `varrho ^ (varrho - 1) = exp (varrho ^ 2 - varrho)`. -/
theorem varrho_cpow_sub_one_eq_exp : varrho ^ (varrho - 1) = exp (varrho ^ 2 - varrho) := by
  rw [cpow_def_of_ne_zero varrho_ne_zero, log_varrho]
  ring_nf

/-- `varrho ^ (varrho - 1) ≠ 1`. -/
theorem varrho_cpow_sub_one_ne_one : varrho ^ (varrho - 1) ≠ 1 := by
  rw [varrho_cpow_sub_one_eq_exp]
  have hre : (varrho ^ 2 - varrho).re < 0 := by
    have hre_eq : (varrho ^ 2 - varrho).re = varrho.re ^ 2 - varrho.im ^ 2 - varrho.re := by
      rw [sub_re, sq, mul_re]
      ring
    rw [hre_eq]
    nlinarith [varrho_re_pos, varrho_re_lt_d14, varrho_im_gt_d14]
  intro h
  have hnorm : ‖exp (varrho ^ 2 - varrho)‖ = 1 := by simp [h]
  rw [norm_exp, Real.exp_eq_one_iff] at hnorm
  linarith

/-- $\varrho$ is not a rest state of exponentiation: `varrho ^ varrho ≠ varrho`. -/
theorem varrho_cpow_varrho_ne_varrho : varrho ^ varrho ≠ varrho := by
  intro h
  have hmul : varrho ^ (varrho - 1) * varrho = varrho := by
    calc
      varrho ^ (varrho - 1) * varrho = varrho ^ (varrho - 1) * varrho ^ (1 : ℂ) := by
        rw [cpow_one]
      _ = varrho ^ ((varrho - 1) + 1) := (cpow_add _ _ varrho_ne_zero).symm
      _ = varrho ^ varrho := by ring_nf
      _ = varrho := h
  exact varrho_cpow_sub_one_ne_one (mul_right_cancel₀ varrho_ne_zero (hmul.trans (one_mul _).symm))

/-- Finite complex power-tower sequence `powerTower x k` with `powerTower x 0 = 1` and
`powerTower x (k + 1) = x ^ powerTower x k`. -/
noncomputable def powerTower (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => x ^ powerTower x k

/-- Definitional unfolding of `Complex.powerTower`. -/
theorem powerTower_def (x : ℂ) (k : ℕ) :
    powerTower x k = match k with | 0 => 1 | k' + 1 => x ^ powerTower x k' := by
  cases k <;> rfl

/-- Base case `powerTower x 0 = 1`. -/
@[simp, grind =]
theorem powerTower_zero (x : ℂ) : powerTower x 0 = 1 := rfl

/-- Inductive step `powerTower x (k + 1) = x ^ powerTower x k`. -/
@[simp, grind =]
theorem powerTower_succ (x : ℂ) (k : ℕ) : powerTower x (k + 1) = x ^ powerTower x k := rfl

/-- Finite real power-tower sequence `realPowerTower x k` with `realPowerTower x 0 = 1` and
`realPowerTower x (k + 1) = x ^ realPowerTower x k`. -/
noncomputable def realPowerTower (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => x ^ realPowerTower x k

/-- Definitional unfolding of `Complex.realPowerTower`. -/
theorem realPowerTower_def (x : ℝ) (k : ℕ) :
    realPowerTower x k = match k with | 0 => 1 | k' + 1 => x ^ realPowerTower x k' := by
  cases k <;> rfl

/-- Base case `realPowerTower x 0 = 1`. -/
@[simp, grind =]
theorem realPowerTower_zero (x : ℝ) : realPowerTower x 0 = 1 := rfl

/-- Inductive step `realPowerTower x (k + 1) = x ^ realPowerTower x k`. -/
@[simp, grind =]
theorem realPowerTower_succ (x : ℝ) (k : ℕ) :
    realPowerTower x (k + 1) = x ^ realPowerTower x k := rfl

/-- Limiting equation of a convergent complex power tower: if `x ∈ slitPlane` and
`powerTower x k → y`, then `x ^ y = y`. -/
theorem cpow_eq_self_of_tendsto_powerTower {x y : ℂ} (hx : x ∈ slitPlane)
    (hlim : Tendsto (powerTower x) atTop (𝓝 y)) : x ^ y = y := by
  have hshift : Tendsto (fun k ↦ powerTower x (k + 1)) atTop (𝓝 y) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hpow : Tendsto (fun k ↦ x ^ powerTower x k) atTop (𝓝 (x ^ y)) :=
    hlim.const_cpow (Or.inl (slitPlane_ne_zero hx))
  exact tendsto_nhds_unique hpow hshift

/-- Any limit of `powerTower x` for `x ∈ slitPlane` is nonzero. -/
theorem tendsto_powerTower_ne_zero {x y : ℂ} (hx : x ∈ slitPlane)
    (hlim : Tendsto (powerTower x) atTop (𝓝 y)) : y ≠ 0 := by
  rw [← cpow_eq_self_of_tendsto_powerTower hx hlim]
  exact cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hx))

/-- Equivalence `(Real.exp 1 : ℂ) ^ y = y ↔ exp y = y` for the base-$e$ power-tower fixed-point
equation. -/
theorem exp_one_cpow_eq_self_iff (y : ℂ) : (Real.exp 1 : ℂ) ^ y = y ↔ exp y = y := by
  have he_ne : (Real.exp 1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
  have hlog_e : log (Real.exp 1 : ℂ) = 1 := by
    rw [← ofReal_log (Real.exp_pos 1).le, Real.log_exp, ofReal_one]
  rw [cpow_def_of_ne_zero he_ne, hlog_e, one_mul]

/-- In the principal strip `0 < y.im < Real.pi`, `(Real.exp 1 : ℂ) ^ y = y ↔ y = varrho`. -/
theorem exp_one_cpow_eq_self_in_strip_iff {y : ℂ} (hlo : 0 < y.im) (hhi : y.im < Real.pi) :
    (Real.exp 1 : ℂ) ^ y = y ↔ y = varrho := by
  rw [exp_one_cpow_eq_self_iff]
  exact ⟨fun h ↦ varrho_eq_of_exp_eq h hlo hhi, fun h ↦ h ▸ exp_varrho⟩

/-- Strict linear lower bound `k < realPowerTower (Real.exp 1) k` for every `k : ℕ`. -/
theorem nat_lt_realPowerTower_exp_one (k : ℕ) :
    (k : ℝ) < realPowerTower (Real.exp 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [realPowerTower_succ, Real.exp_one_rpow, Nat.cast_succ]
    linarith [Real.add_one_le_exp (realPowerTower (Real.exp 1) k)]

/-- Divergence of the real base-$e$ power tower: `realPowerTower (Real.exp 1) k → ∞`. -/
theorem tendsto_realPowerTower_exp_one_atTop :
    Tendsto (realPowerTower (Real.exp 1)) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (nat_lt_realPowerTower_exp_one k).le) tendsto_natCast_atTop_atTop

end Papers.arxiv_2606_01668
