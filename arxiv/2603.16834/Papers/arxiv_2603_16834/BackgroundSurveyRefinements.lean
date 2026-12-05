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

public import Papers.arxiv_2603_16834.BackgroundSurvey

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy

/-!
# Surveyed Refined and Powered Bohr Inequalities on Shifted Disks (Section 1, Part II)

Counterexamples, sharpness theorems, and sharp repairs under standard Lean axioms for the
Ahamed–Allu–Halder powered-coefficient, quadratic-area, and constant-free refined Bohr inequalities
surveyed in Section 1 of Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr phenomenon for
analytic and harmonic mappings on shifted disks* (`arXiv:2603.16834v1` / `arXiv:2603.16834`):

1. **Powered-coefficient Bohr inequality on `shiftedDisk γ`**: explicit divergence counterexample
   at $\gamma = 3 / 4, m = 2$ (where $\tau = -13 / 512 < 0$) on the univalent map
   `originShiftedMoebius (3 / 4) (3 / 4)`, refutation of non-improvability of $\tau$ at
   $\gamma = 0, m = 2$, and the repaired inequality + radius sharpness in the positive-weight
   regime $m \ge 2$ and $\tau(\gamma, m) > 0$.
2. **Quadratic-area Bohr inequality on `shiftedDisk γ`**: explicit counterexample for every
   $\gamma \in [0, 1)$ at negative $\lambda$ on the univalent affine map `toUnitDisk γ`, repaired
   subdisk-area and image-area inequalities for $\lambda \ge 0$, and sharpness of $\rho_\gamma$ for
   all $\lambda \in \mathbb{R}$.
3. **Constant-free refined Bohr inequality**: universal strict bound ($< 1$, in fact $\le 43 / 48$)
   up to radius $1 / 2$ across $\mathcal{B}(\mathbb{D})$ (hence across $\mathcal{B}(\Omega_\gamma)$
   up to $1 / 2 > \rho_\gamma$), establishing the inequality on $[0, \rho_\gamma]$ and refuting the
   claim that $\rho_\gamma$ cannot be replaced by a larger radius.

## Main declarations

* `shiftedPoweredWeight`, `shiftedPoweredWeight_def`,
  `not_summable_shiftedPoweredWeight_originShiftedMoebius_three_quarters`,
  `shiftedPoweredWeight_zero_two_not_maximal`,
  `IsBoundedAnalyticOn.bohrMajorant_add_shiftedPoweredWeight_le_one_of_pos`,
  `bohrMajorant_add_shiftedPoweredWeight_hasSum_le_one_of_pos`,
  `exists_originShiftedMoebius_not_shiftedPoweredWeight_le_one`.
* `exists_neg_lam_one_lt_quadratic_area_bohr_toUnitDisk`,
  `IsBoundedAnalyticOn.bohrMajorant_add_quadratic_discSubdiskArea_le_one_of_nonneg`,
  `bohrMajorant_add_quadratic_area_shiftedDisk_hasSum_le_one`,
  `exists_originShiftedMoebius_one_lt_quadratic_area_bohr`.
* `tailMajorant_add_shiftedL2Tail_lt_one_of_le_half`,
  `tailMajorant_add_shiftedL2Tail_le_one_of_le_half`,
  `IsBoundedAnalyticOn.tailMajorant_add_shiftedL2Tail_le_one_shiftedDisk`,
  `tailMajorant_add_shiftedL2Tail_hasSum_le_one_of_le_half`,
  `shiftedDiskUnitBohrRadius_not_maximal_in_tail_refined_bohr`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex` (Section 1, lines 151–162):
* Theorem G (lines 151–154): `shiftedPoweredWeight`,
  `not_summable_shiftedPoweredWeight_originShiftedMoebius_three_quarters`,
  `shiftedPoweredWeight_zero_two_not_maximal`,
  `IsBoundedAnalyticOn.bohrMajorant_add_shiftedPoweredWeight_le_one_of_pos`,
  `bohrMajorant_add_shiftedPoweredWeight_hasSum_le_one_of_pos`,
  `exists_originShiftedMoebius_not_shiftedPoweredWeight_le_one`.
* Theorem H (lines 155–157): `exists_neg_lam_one_lt_quadratic_area_bohr_toUnitDisk`,
  `IsBoundedAnalyticOn.bohrMajorant_add_quadratic_discSubdiskArea_le_one_of_nonneg`,
  `bohrMajorant_add_quadratic_area_shiftedDisk_hasSum_le_one`,
  `exists_originShiftedMoebius_one_lt_quadratic_area_bohr`.
* Theorem J (lines 159–162): `tailMajorant_add_shiftedL2Tail_lt_one_of_le_half`,
  `tailMajorant_add_shiftedL2Tail_le_one_of_le_half`,
  `IsBoundedAnalyticOn.tailMajorant_add_shiftedL2Tail_le_one_shiftedDisk`,
  `tailMajorant_add_shiftedL2Tail_hasSum_le_one_of_le_half`,
  `shiftedDiskUnitBohrRadius_not_maximal_in_tail_refined_bohr`.

## Formalization Notes

Three surveyed Section 1 statements in `arXiv:2603.16834v1` require mathematical qualification
(see `README.md#formalization-notes` for full details):
* **Theorem G (lines 151–154)**: For $\gamma \in [0, 1)$ close to $1$ (e.g. $\gamma = 3 / 4, m = 2$,
  where $\tau = -13 / 512 < 0$), the stated series diverges at $\rho_\gamma$ on univalent maps in
  $\mathcal{B}(\Omega_\gamma)$, and $\tau$ is not maximal even when $\tau > 0$ ($\gamma = 0, m = 2$
  improves from $1 / 4$ to $1 / 2$); the inequality holds whenever $m \ge 2$ and $\tau > 0$.
* **Theorem H (lines 155–157)**: The real parameter $\lambda$ is unquantified (with an unused
  quantifier $m \in \mathbb{N} \setminus \{1\}$); negative $\lambda$ fails on `toUnitDisk γ` at
  $\rho_\gamma$, whereas the inequality holds universally for $0 \le \lambda$.
* **Theorem J (lines 159–162)**: Alongside an unused quantifier $N \in \mathbb{N}$, the
  constant-free refined inequality holds universally on $0 \le \rho \le 1 / 2$ for all
  $f \in \mathcal{B}(\mathbb{D})$, so $\rho_\gamma < 1 / 2$ is not the sharp radius threshold.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Powered-Coefficient Bohr Inequality on `shiftedDisk γ`: Disproof & Sharp Repair -/

section PoweredCoefficientBohr

/-- Powered-coefficient weight
$\tau(\gamma, m) = ((1 - \gamma)^m (3 + \gamma) - (1 - \gamma^2)) / (8 (m - 1))$ on
`shiftedDisk γ`. -/
noncomputable def shiftedPoweredWeight (γ : ℝ) (m : ℕ) : ℝ :=
  ((1 - γ) ^ m * (3 + γ) - (1 - γ ^ 2)) / (8 * ((m : ℝ) - 1))

/-- Definitional formula for `shiftedPoweredWeight`. -/
theorem shiftedPoweredWeight_def (γ : ℝ) (m : ℕ) :
    shiftedPoweredWeight γ m = ((1 - γ) ^ m * (3 + γ) - (1 - γ ^ 2)) / (8 * ((m : ℝ) - 1)) := rfl

/-- Explicit negative evaluation $\tau(3 / 4, 2) = -13 / 512 < 0$. -/
theorem shiftedPoweredWeight_three_quarters_two :
    shiftedPoweredWeight (3 / 4) 2 = -13 / 512 := by norm_num [shiftedPoweredWeight_def]

/-- Explicit positive evaluation $\tau(0, 2) = 1 / 4$ on the unit disk. -/
theorem shiftedPoweredWeight_zero_two : shiftedPoweredWeight 0 2 = 1 / 4 := by
  norm_num [shiftedPoweredWeight_def]

/-- Counterexample at $\gamma = 3 / 4 \in [0, 1)$ and $m = 2 \in \mathbb{N} \setminus \{1\}$:
`shiftedPoweredWeight (3 / 4) 2 = -13 / 512 < 0`, the series diverges on the univalent non-constant
map `originShiftedMoebius (3 / 4) (3 / 4)` at $\rho_{3 / 4}$, and replacing $\tau$ by $0 > \tau$
yields a convergent series bounded by $1$ across $\mathcal{B}(\Omega_{3 / 4})$. -/
theorem not_summable_shiftedPoweredWeight_originShiftedMoebius_three_quarters :
    let f : ℂ → ℂ := originShiftedMoebius (3 / 4) (3 / 4)
    let ρ : ℝ := shiftedDiskUnitBohrRadius (3 / 4)
    shiftedPoweredWeight (3 / 4) 2 < 0 ∧
    IsBoundedAnalyticOn (shiftedDisk (3 / 4)) f ∧ Set.InjOn f (shiftedDisk (3 / 4)) ∧
    (¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) (shiftedDisk (3 / 4))) ∧
    ¬ Summable (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero f (n + 1)‖ +
      shiftedPoweredWeight (3 / 4) 2 *
      (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 /
        (1 - (3 / 4 : ℝ)) ^ ((2 - 1) * (n + 1)))) * ρ ^ (n + 1)) ∧
    (∃ τ' : ℝ, shiftedPoweredWeight (3 / 4) 2 < τ' ∧
      ∀ g : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk (3 / 4)) g → ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
        Summable (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero g (n + 1)‖ + τ' *
          (‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 /
            (1 - (3 / 4 : ℝ)) ^ ((2 - 1) * (n + 1)))) * r ^ (n + 1)) ∧
        ‖g 0‖ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero g (n + 1)‖ + τ' *
          (‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 /
            (1 - (3 / 4 : ℝ)) ^ ((2 - 1) * (n + 1)))) * r ^ (n + 1) ≤ 1) := by
  intro f ρ
  have hγ : (3 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf : IsBoundedAnalyticOn (shiftedDisk (3 / 4)) f :=
    isBoundedAnalyticOn_originShiftedMoebius hγ hγ
  have hinj : Set.InjOn f (shiftedDisk (3 / 4)) := injOn_originShiftedMoebius hγ hγ
  have hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) (shiftedDisk (3 / 4)) := fun ⟨c, heq⟩ ↦ by
    have h0 := zero_mem_shiftedDisk hγ
    have hhalf := unitDisk_subset_shiftedDisk hγ
      (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ _)
    exact (by norm_num : (0 : ℂ) ≠ 1 / 2) (hinj h0 hhalf ((heq h0).trans (heq hhalf).symm))
  have hρ_val : ρ = 7 / 15 := by dsimp [ρ]; rw [shiftedDiskUnitBohrRadius_def]; norm_num
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero f (n + 1)‖ +
      shiftedPoweredWeight (3 / 4) 2 * (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 /
        (1 - (3 / 4 : ℝ)) ^ ((2 - 1) * (n + 1)))) * ρ ^ (n + 1)) := fun hs ↦ by
    have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
    have hs1 : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr
        (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf_unit (by rw [hρ_val]; norm_num))
    have hs_diff := hs.sub hs1
    have hterm : (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero f (n + 1)‖ +
        shiftedPoweredWeight (3 / 4) 2 * (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 /
          (1 - (3 / 4 : ℝ)) ^ ((2 - 1) * (n + 1)))) * ρ ^ (n + 1) -
        ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) =
        fun n : ℕ ↦ (-91 / 30720 : ℝ) * (48 / 35 : ℝ) ^ n := funext fun n ↦ by
      dsimp only [f]
      rw [norm_taylorCoeffAtZero_originShiftedMoebius_succ hγ hγ n,
        shiftedPoweredWeight_three_quarters_two, hρ_val, show (2 - 1) * (n + 1) = n + 1 by omega,
        show (1 - (3 / 4 : ℝ) ^ 2) / (1 + 3 / 4) = 1 / 4 by norm_num,
        show (3 / 4 + 3 / 4 : ℝ) / (1 + 3 / 4) = 6 / 7 by norm_num,
        show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
        mul_pow (1 / 4 : ℝ) ((6 / 7 : ℝ) ^ n) 2, ← pow_mul (6 / 7 : ℝ) n 2, mul_comm n 2,
        pow_mul (6 / 7 : ℝ) 2 n, pow_succ' (1 / 4 : ℝ) n, pow_succ' (7 / 15 : ℝ) n]
      have hpow_ne : (1 / 4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hexp : (-13 / 512 : ℝ) * ((1 / 4) ^ 2 * ((6 / 7 : ℝ) ^ 2) ^ n /
          ((1 / 4) * (1 / 4) ^ n)) * ((7 / 15) * (7 / 15) ^ n) =
          (-91 / 30720 : ℝ) * (48 / 35 : ℝ) ^ n := by
        have hp : ((6 / 7 : ℝ) ^ 2) ^ n / (1 / 4 : ℝ) ^ n * (7 / 15 : ℝ) ^ n =
            (48 / 35 : ℝ) ^ n := by
          rw [← div_pow, ← mul_pow]; congr 1; norm_num
        calc (-13 / 512 : ℝ) * ((1 / 4) ^ 2 * ((6 / 7 : ℝ) ^ 2) ^ n /
              ((1 / 4) * (1 / 4) ^ n)) * ((7 / 15) * (7 / 15) ^ n)
            = (-91 / 30720 : ℝ) *
                (((6 / 7 : ℝ) ^ 2) ^ n / (1 / 4 : ℝ) ^ n * (7 / 15 : ℝ) ^ n) := by
                field_simp [hpow_ne]; ring
          _ = (-91 / 30720 : ℝ) * (48 / 35 : ℝ) ^ n := by rw [hp]
      linarith
    rw [hterm] at hs_diff
    obtain ⟨N, hN⟩ := ((tendsto_order.mp (tendsto_norm_zero.comp hs_diff.tendsto_atTop_zero)).2
      (91 / 30720) (by norm_num)).exists_forall_of_atTop
    have hlt := hN N le_rfl
    dsimp only [Function.comp_apply] at hlt
    have hge : 91 / 30720 ≤ ‖(-91 / 30720 : ℝ) * (48 / 35 : ℝ) ^ N‖ := by
      rw [norm_mul, show ‖(-91 / 30720 : ℝ)‖ = 91 / 30720 by norm_num,
        Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
    linarith
  refine ⟨by rw [shiftedPoweredWeight_three_quarters_two]; norm_num, hf, hinj, hnc, hnot_sum,
    ⟨0, by rw [shiftedPoweredWeight_three_quarters_two]; norm_num, fun g hg r hr0 hr ↦ ?_⟩⟩
  have hg_unit := (hg.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr0]; linarith [hr, hρ_val]
  simp only [zero_mul, add_zero]
  refine ⟨(summable_nat_add_iff 1).mpr
    (Complex.summable_norm_taylorCoeffAtZero_mul_pow hg_unit hr_abs), ?_⟩
  rw [← Complex.bohrMajorant_eq_norm_zero_add_tsum hg_unit hr_abs]
  exact hg.bohrMajorant_le_one_shiftedDisk hγ hr0 hr

/-- Refutation of non-improvability of `shiftedPoweredWeight γ m` in the positive regime: at
$\gamma = 0, m = 2$, `shiftedPoweredWeight 0 2 = 1 / 4 > 0`, yet $1 / 2 > 1 / 4$ holds universally
on $\mathcal{B}(\Omega_0)$ up to $\rho_0 = 1 / 3$. -/
theorem shiftedPoweredWeight_zero_two_not_maximal :
    0 < shiftedPoweredWeight 0 2 ∧ shiftedPoweredWeight 0 2 < 1 / 2 ∧
      ∀ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk 0) f →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ shiftedDiskUnitBohrRadius 0 →
          Summable (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero f (n + 1)‖ + (1 / 2) *
            (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 /
              (1 - (0 : ℝ)) ^ ((2 - 1) * (n + 1)))) * ρ ^ (n + 1)) ∧
          ‖f 0‖ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero f (n + 1)‖ + (1 / 2) *
            (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 /
              (1 - (0 : ℝ)) ^ ((2 - 1) * (n + 1)))) * ρ ^ (n + 1) ≤ 1 := by
  refine ⟨by rw [shiftedPoweredWeight_zero_two]; norm_num,
    by rw [shiftedPoweredWeight_zero_two]; norm_num, fun f hf ρ hρ0 hρ ↦ ?_⟩
  rw [shiftedDisk_zero, isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc] at hf
  rw [shiftedDiskUnitBohrRadius_zero] at hρ; simp only [sub_zero, one_pow, div_one]
  have hs1 := (summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_mul_pow
    hf.differentiableOn (by rw [abs_of_nonneg hρ0]; linarith))
  have hs2 :=
    (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hρ0 (by linarith)).mul_left (1 / 2)
  exact ⟨(hs1.add hs2).congr fun n ↦ by ring, hf.norm_zero_add_tsum_add_half_sq_le_one hρ0 hρ⟩

/-- Repaired powered-coefficient Bohr inequality on `shiftedDisk γ` for $m \ge 2$ and
`0 < shiftedPoweredWeight γ m`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_shiftedPoweredWeight_le_one_of_pos {γ ρ : ℝ} {m : ℕ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hm : 2 ≤ m) (hτ : 0 < shiftedPoweredWeight γ m)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Summable (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero f (n + 1)‖ + shiftedPoweredWeight γ m *
      (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m /
        (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1)) ∧
    ‖f 0‖ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero f (n + 1)‖ + shiftedPoweredWeight γ m *
      (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m /
        (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1) ≤ 1 := by
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hden_m : 0 < 8 * ((m : ℝ) - 1) := by linarith
  have h1mg : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have h3pg : 0 < 3 + γ := by linarith [hγ.1]
  have hnum_pos : 0 < (1 - γ) ^ m * (3 + γ) - (1 - γ ^ 2) :=
    (div_pos_iff_of_pos_right hden_m).mp (by rwa [shiftedPoweredWeight_def] at hτ)
  have hpow_m : (1 - γ) ^ m = (1 - γ) * (1 - γ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  have hsub_pos : 0 < (1 - γ) ^ (m - 1) * (3 + γ) - (1 + γ) := by
    have hfac : (1 - γ) ^ m * (3 + γ) - (1 - γ ^ 2) =
        (1 - γ) * ((1 - γ) ^ (m - 1) * (3 + γ) - (1 + γ)) := by rw [hpow_m]; ring
    nlinarith
  set q₀ : ℝ := shiftedDiskUnitBohrRadius γ / (1 - γ) ^ (m - 1)
  have hpow_pos : 0 < (1 - γ) ^ (m - 1) := pow_pos h1mg (m - 1)
  have hq₀_pos : 0 < q₀ := div_pos (shiftedDiskUnitBohrRadius_pos hγ) hpow_pos
  have hq₀_lt : q₀ < 1 := by
    dsimp [q₀]; rw [shiftedDiskUnitBohrRadius_def, div_lt_one hpow_pos, div_lt_iff₀ h3pg]; linarith
  set q : ℝ := ρ / (1 - γ) ^ (m - 1)
  have hq0 : 0 ≤ q := div_nonneg hρ0 hpow_pos.le
  have hq_le : q ≤ q₀ := div_le_div_of_nonneg_right hρ hpow_pos.le
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hρ_lt1 : ρ < 1 := (hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)).trans (by norm_num)
  have hs1 : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf_unit (by rwa [abs_of_nonneg hρ0]))
  set a : ℝ := ‖f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _; have ha1 : a ≤ 1 := hf.norm_le_one (zero_mem_shiftedDisk hγ)
  have hdom2 : Summable fun n : ℕ ↦
      shiftedPoweredWeight γ m * (((1 - a ^ 2) / (1 + γ)) ^ m * q₀ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hq₀_pos.le hq₀_lt).mul_left
      (shiftedPoweredWeight γ m * ((1 - a ^ 2) / (1 + γ)) ^ m * q₀)).congr fun n ↦ by
        rw [pow_succ' q₀ n]; ring
  have hle_dom2 : ∀ n : ℕ, shiftedPoweredWeight γ m *
      (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m / (1 - γ) ^ ((m - 1) * (n + 1))) * ρ ^ (n + 1) ≤
      shiftedPoweredWeight γ m * (((1 - a ^ 2) / (1 + γ)) ^ m * q₀ ^ (n + 1)) := fun n ↦ by
    have ht : shiftedPoweredWeight γ m * (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m /
        (1 - γ) ^ ((m - 1) * (n + 1))) * ρ ^ (n + 1) =
        shiftedPoweredWeight γ m * (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m * q ^ (n + 1)) := by
      dsimp [q]; rw [pow_mul (1 - γ) (m - 1) (n + 1), div_pow]; ring
    rw [ht]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hf.norm_taylorCoeffAtZero_le_shiftedDisk hγ (by omega)) m)
      (pow_le_pow_left₀ hq0 hq_le (n + 1)) (pow_nonneg hq0 (n + 1))
      (pow_nonneg (div_nonneg (by nlinarith) h1pg.le) m)) hτ.le
  have hs2 := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_dom2 hdom2
  refine ⟨(hs1.add hs2).congr fun n ↦ by ring, ?_⟩
  rw [show (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero f (n + 1)‖ + shiftedPoweredWeight γ m *
        (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m /
          (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1)) =
      fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1) + shiftedPoweredWeight γ m *
        (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m /
          (1 - γ) ^ ((m - 1) * (n + 1))) * ρ ^ (n + 1) from funext fun n ↦ by ring,
    hs1.tsum_add hs2]
  have hmaj_le := hf.bohrMajorant_le_quad_shiftedDisk hγ hρ0 hρ
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hf_unit (by rwa [abs_of_nonneg hρ0])] at hmaj_le
  have htsum2_le : (∑' n : ℕ, shiftedPoweredWeight γ m *
      (‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ m / (1 - γ) ^ ((m - 1) * (n + 1))) *
      ρ ^ (n + 1)) ≤ (1 - a) ^ 2 / 2 := by
    refine (hs2.tsum_le_tsum hle_dom2 hdom2).trans ?_
    have hdom_eq : (∑' n : ℕ,
        shiftedPoweredWeight γ m * (((1 - a ^ 2) / (1 + γ)) ^ m * q₀ ^ (n + 1))) =
        shiftedPoweredWeight γ m * ((1 - a ^ 2) / (1 + γ)) ^ m * q₀ * (1 - q₀)⁻¹ := by
      rw [show (fun n : ℕ ↦
            shiftedPoweredWeight γ m * (((1 - a ^ 2) / (1 + γ)) ^ m * q₀ ^ (n + 1))) =
          fun n : ℕ ↦ (shiftedPoweredWeight γ m * ((1 - a ^ 2) / (1 + γ)) ^ m * q₀) * q₀ ^ n from
          funext fun n ↦ by rw [pow_succ' q₀ n]; ring,
        tsum_mul_left, tsum_geometric_of_lt_one hq₀_pos.le hq₀_lt]
    rw [hdom_eq]
    have hq₀_cancel : shiftedPoweredWeight γ m * q₀ * (1 - q₀)⁻¹ =
        (1 - γ ^ 2) / (8 * ((m : ℝ) - 1)) := by
      have h1mq₀ : 1 - q₀ ≠ 0 := (sub_pos.mpr hq₀_lt).ne'
      rw [← div_eq_mul_inv]
      apply mul_right_cancel₀ (mul_ne_zero h1mq₀ (mul_ne_zero h3pg.ne' hpow_pos.ne'))
      have hq_id : q₀ * (3 + γ) * (1 - γ) ^ (m - 1) = 1 + γ := by
        dsimp [q₀]; rw [shiftedDiskUnitBohrRadius_def]; field_simp [h3pg.ne', hpow_pos.ne']
      rw [shiftedPoweredWeight_def]
      calc ((1 - γ) ^ m * (3 + γ) - (1 - γ ^ 2)) / (8 * ((m : ℝ) - 1)) * q₀ / (1 - q₀) *
            ((1 - q₀) * ((3 + γ) * (1 - γ) ^ (m - 1)))
          = ((1 - γ) ^ m * (3 + γ) - (1 - γ ^ 2)) / (8 * ((m : ℝ) - 1)) * (1 + γ) := by
              rw [← hq_id]; field_simp [h1mq₀]
        _ = (1 - γ ^ 2) / (8 * ((m : ℝ) - 1)) * ((1 - γ) ^ (m - 1) * (3 + γ) - (1 + γ)) := by
              rw [hpow_m]; field_simp [hden_m.ne']; ring
        _ = (1 - γ ^ 2) / (8 * ((m : ℝ) - 1)) * ((1 - q₀) * ((3 + γ) * (1 - γ) ^ (m - 1))) := by
              congr 1; linarith [hq_id]
    have hrew_p : shiftedPoweredWeight γ m * ((1 - a ^ 2) / (1 + γ)) ^ m * q₀ * (1 - q₀)⁻¹ =
        ((1 - γ ^ 2) / (1 + γ) ^ m) * ((1 - a ^ 2) ^ m / (8 * ((m : ℝ) - 1))) := by
      calc shiftedPoweredWeight γ m * ((1 - a ^ 2) / (1 + γ)) ^ m * q₀ * (1 - q₀)⁻¹
          = (shiftedPoweredWeight γ m * q₀ * (1 - q₀)⁻¹) * ((1 - a ^ 2) / (1 + γ)) ^ m := by ring
        _ = ((1 - γ ^ 2) / (1 + γ) ^ m) * ((1 - a ^ 2) ^ m / (8 * ((m : ℝ) - 1))) := by
            rw [hq₀_cancel, div_pow]; ring
    rw [hrew_p]
    have hγ_fac : (1 - γ ^ 2) / (1 + γ) ^ m ≤ 1 := (div_le_one (pow_pos h1pg m)).mpr
      ((by nlinarith [hγ.1] : 1 - γ ^ 2 ≤ 1).trans (one_le_pow₀ (by linarith [hγ.1])))
    have ha_fac : (1 - a ^ 2) ^ m / (8 * ((m : ℝ) - 1)) ≤ (1 - a) ^ 2 / 2 := by
      rw [div_le_div_iff₀ hden_m (by norm_num)]
      have hp_eq : (1 - a ^ 2) ^ m = (1 - a ^ 2) ^ (m - 2) * ((1 - a) ^ 2 * (1 + a) ^ 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add (1 - a ^ 2) (m - 2) 2]
        ring
      rw [hp_eq]
      have hp1 : (1 - a ^ 2) ^ (m - 2) ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
      have hp12 : (1 - a ^ 2) ^ (m - 2) * ((1 - a) ^ 2 * (1 + a) ^ 2) ≤ (1 - a) ^ 2 * 4 :=
        (mul_le_mul hp1 (mul_le_mul_of_nonneg_left (by nlinarith : (1 + a) ^ 2 ≤ 4) (sq_nonneg _))
          (by positivity) zero_le_one).trans_eq (one_mul _)
      nlinarith [sq_nonneg (1 - a)]
    exact (mul_le_of_le_one_left (div_nonneg (pow_nonneg (by nlinarith) m) hden_m.le) hγ_fac).trans
      ha_fac
  dsimp [a] at hmaj_le ⊢
  linarith [show ‖f 0‖ + (1 - ‖f 0‖ ^ 2) / 2 + (1 - ‖f 0‖) ^ 2 / 2 = 1 by ring]

/-- `HasSum` Maclaurin form of the repaired powered-coefficient Bohr inequality on `shiftedDisk γ`.
-/
theorem bohrMajorant_add_shiftedPoweredWeight_hasSum_le_one_of_pos {γ ρ : ℝ} {m : ℕ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hm : 2 ≤ m) (hτ : 0 < shiftedPoweredWeight γ m)
    {f : ℂ → ℂ} {α : ℕ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Summable (fun n : ℕ ↦ (‖α (n + 1)‖ + shiftedPoweredWeight γ m *
      (‖α (n + 1)‖ ^ m / (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1)) ∧
    ‖α 0‖ + ∑' n : ℕ, (‖α (n + 1)‖ + shiftedPoweredWeight γ m *
      (‖α (n + 1)‖ ^ m / (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1) ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  have hα0 : ‖α 0‖ = ‖f 0‖ := by rw [← htc 0, Complex.taylorCoeffAtZero_zero]
  obtain ⟨hs, hle⟩ := hf.bohrMajorant_add_shiftedPoweredWeight_le_one_of_pos hγ hm hτ hρ0 hρ
  exact ⟨hs.congr fun n ↦ by rw [htc (n + 1)], by simpa only [htc, hα0] using hle⟩

/-- Sharpness of $\rho_\gamma$ in the repaired powered-coefficient Bohr inequality for $\tau > 0$.
-/
theorem exists_originShiftedMoebius_not_shiftedPoweredWeight_le_one {γ ρ : ℝ} {m : ℕ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < shiftedPoweredWeight γ m)
    (hρ_gt : shiftedDiskUnitBohrRadius γ < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsBoundedAnalyticOn (shiftedDisk γ) (originShiftedMoebius γ a) ∧
      ¬ (Summable (fun n : ℕ ↦ (‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1)‖ +
          shiftedPoweredWeight γ m *
            (‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1)‖ ^ m /
              (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1)) ∧
        ‖originShiftedMoebius γ a 0‖ + ∑' n : ℕ,
          (‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1)‖ +
            shiftedPoweredWeight γ m *
              (‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1)‖ ^ m /
                (1 - γ) ^ ((m - 1) * (n + 1)))) * ρ ^ (n + 1) ≤ 1) := by
  obtain ⟨a, ha, hf, hgt⟩ := exists_originShiftedMoebius_one_lt_bohrMajorant hγ hρ_gt hρ1
  refine ⟨a, ha, hf, fun ⟨hs, hle⟩ ↦ ?_⟩
  have hρ_pos : 0 < ρ := (shiftedDiskUnitBohrRadius_pos hγ).trans hρ_gt
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hf_unit (by rwa [abs_of_nonneg hρ_pos.le])] at hgt
  have hs1 := (summable_nat_add_iff 1).mpr
    (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf_unit (by rwa [abs_of_nonneg hρ_pos.le]))
  linarith [hs1.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hτ.le (div_nonneg (pow_nonneg (norm_nonneg _) m)
      (pow_nonneg (sub_pos.mpr hγ.2).le _)))) (pow_nonneg hρ_pos.le _)) hs]

end PoweredCoefficientBohr

/-! ### 2. Quadratic-Area Bohr Inequality on `shiftedDisk γ`: Disproof & Sharp Repair -/

section QuadraticAreaBohr

/-- Counterexample to the unconstrained quadratic-area Bohr statement for negative $\lambda$ on
`toUnitDisk γ` at $\rho_\gamma$ for both `Complex.discSubdiskArea` and `unitDiskImageArea`. -/
theorem exists_neg_lam_one_lt_quadratic_area_bohr_toUnitDisk {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    let f : ℂ → ℂ := toUnitDisk γ
    let ρ : ℝ := shiftedDiskUnitBohrRadius γ
    IsBoundedAnalyticOn (shiftedDisk γ) f ∧ Set.InjOn f (shiftedDisk γ) ∧
    (∃ lam : ℝ, lam < 0 ∧
      1 < Complex.bohrMajorant f ρ +
        (8 / 9 - 27 / 64 * lam) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) +
        lam * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ^ 2 ∧
      1 < Complex.bohrMajorant f ρ +
        (8 / 9 - 27 / 64 * lam) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) +
        lam * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ^ 2) := by
  intro f ρ
  have hf : IsBoundedAnalyticOn (shiftedDisk γ) f := isBoundedAnalyticOn_toUnitDisk hγ.2
  have hinj : Set.InjOn f (shiftedDisk γ) :=
    (shiftedAffineHomeomorph γ hγ.2.ne).symm.injective.injOn
  have h1mg : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hρ_pos : 0 < ρ := shiftedDiskUnitBohrRadius_pos hγ
  have hρ_half : ρ < 1 / 2 := shiftedDiskUnitBohrRadius_lt_half hγ
  set r : ℝ := ρ * (1 - γ)
  have hr_pos : 0 < r := mul_pos hρ_pos h1mg
  have hr_half : r < 1 / 2 :=
    (mul_le_of_le_one_right hρ_pos.le (by linarith [hγ.1])).trans_lt hρ_half
  have hr1 : r < 1 := hr_half.trans (by norm_num)
  have hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦
      (if n = 0 then (γ : ℂ) else if n = 1 then (1 - (γ : ℂ)) else 0) * z ^ n) (f z) :=
    fun z _ ↦ by
      refine (hasSum_nat_add_iff' 2).mp ?_
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      convert hasSum_zero using 1
      · ext n; simp
      · dsimp [f]; ring
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hf_sum).2
  have hf_unit := (differentiable_toUnitDisk γ).differentiableOn (s := Metric.ball (0 : ℂ) 1)
  have harea_val : Complex.discSubdiskArea f r / Real.pi = (1 - γ) ^ 2 * r ^ 2 := by
    have hnorm1 : ‖(1 : ℂ) - (γ : ℂ)‖ = 1 - γ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg h1mg.le]
    rw [Complex.discSubdiskArea_div_pi_eq_tsum_succ hf_unit hr_pos.le hr1,
      show (fun k : ℕ ↦ (k + 1 : ℝ) * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 *
          r ^ (2 * (k + 1))) =
        fun k : ℕ ↦ if k = 0 then (1 - γ) ^ 2 * r ^ 2 else 0 from funext fun k ↦ by
          rw [htc (k + 1)]; rcases k with _ | k <;> simp [hnorm1], tsum_ite_eq]
  have himg_eq : unitDiskImageArea f r = Complex.discSubdiskArea f r :=
    unitDiskImageArea_eq_discSubdiskArea_of_injOn hf_unit hr1
      (shiftedAffineHomeomorph γ hγ.2.ne).symm.injective.injOn
  set x : ℝ := Complex.discSubdiskArea f r / Real.pi
  have hx_pos : 0 < x := by rw [harea_val]; positivity
  have hx_lt : x < 27 / 64 := by
    rw [harea_val]
    have h1 : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ h1mg.le (by linarith [hγ.1])
    nlinarith [show r ^ 2 < 1 / 4 by nlinarith [hr_pos, hr_half]]
  have hfac_pos : 0 < x * (27 / 64 - x) := mul_pos hx_pos (by linarith)
  set lam : ℝ := -(2 / (x * (27 / 64 - x)))
  have hval_gt : 1 < Complex.bohrMajorant f ρ + (8 / 9 - 27 / 64 * lam) * x + lam * x ^ 2 := by
    have hid : (8 / 9 - 27 / 64 * lam) * x + lam * x ^ 2 =
        (8 / 9) * x - lam * (x * (27 / 64 - x)) := by ring
    have hcancel : -lam * (x * (27 / 64 - x)) = 2 := by
      dsimp [lam]; rw [neg_neg, div_mul_cancel₀ 2 hfac_pos.ne']
    linarith [Complex.bohrMajorant_nonneg f hρ_pos.le,
      mul_pos (by norm_num : (0 : ℝ) < 8 / 9) hx_pos]
  exact ⟨hf, hinj, ⟨lam, neg_neg_of_pos (div_pos two_pos hfac_pos), hval_gt, by rwa [himg_eq]⟩⟩

/-- Repaired quadratic-area Bohr inequality on `shiftedDisk γ` for $\lambda \ge 0$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_quadratic_discSubdiskArea_le_one_of_nonneg
    {γ ρ lam : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hlam : 0 ≤ lam) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ +
        (8 / 9 - 27 / 64 * lam) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) +
        lam * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ^ 2 ≤ 1 ∧
      Complex.bohrMajorant f ρ +
        (8 / 9 - 27 / 64 * lam) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) +
        lam * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ^ 2 ≤ 1 := by
  let F : ℂ → ℂ := f ∘ toShiftedDiskFromOrigin γ
  have hF : Complex.IsBoundedByOneOnDisc F :=
    isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin hγ hf
  have harea_le : Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi ≤ 9 / 64 := by
    have h1 := div_le_div_of_nonneg_right
      (discSubdiskArea_mul_one_sub_le_comp_toShiftedDiskFromOrigin_one_third hγ hf hρ0 hρ)
      Real.pi_pos.le
    have h2 : Complex.discSubdiskArea F (1 / 3) / Real.pi ≤ (1 - ‖F 0‖ ^ 2) ^ 2 * (9 / 64) :=
      (hF.discSubdiskArea_div_pi_le (r := 1 / 3) (by norm_num) (by norm_num)).trans_eq (by ring)
    have hF0 : (1 - ‖F 0‖ ^ 2) ^ 2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hF.norm_apply_zero_le_one))
        (by nlinarith [sq_nonneg ‖F 0‖])
    exact h1.trans (h2.trans (by linarith))
  have hr1 : ρ * (1 - γ) < 1 :=
    (mul_le_of_le_one_right hρ0 (by linarith [hγ.1])).trans_lt
      ((hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)).trans (by norm_num))
  have himg_le := div_le_div_of_nonneg_right (unitDiskImageArea_le_discSubdiskArea
    (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn hr1) Real.pi_pos.le
  have hbound : ∀ x : ℝ, 0 ≤ x → x ≤ 9 / 64 → Complex.bohrMajorant f ρ + (8 / 9) * x ≤ 1 →
      Complex.bohrMajorant f ρ + (8 / 9 - 27 / 64 * lam) * x + lam * x ^ 2 ≤ 1 :=
    fun x hx0 hx9 h89 ↦ by
      have hq : lam * x * (x - 27 / 64) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam hx0) (by linarith)
      linarith [show (8 / 9 - 27 / 64 * lam) * x + lam * x ^ 2 =
        (8 / 9) * x + lam * x * (x - 27 / 64) by ring]
  exact ⟨hbound _ (div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le) harea_le
      (hf.bohrMajorant_add_eight_div_nine_discSubdiskArea_le_one_shiftedDisk hγ hρ0 hρ),
    hbound _ (div_nonneg (unitDiskImageArea_nonneg _ _) Real.pi_pos.le) (himg_le.trans harea_le)
      (hf.bohrMajorant_add_eight_div_nine_unitDiskImageArea_le_one_shiftedDisk hγ hρ0 hρ)⟩

/-- `HasSum` Maclaurin form of the repaired quadratic-area Bohr inequality for $\lambda \ge 0$. -/
theorem bohrMajorant_add_quadratic_area_shiftedDisk_hasSum_le_one {γ ρ lam : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hlam : 0 ≤ lam) {f : ℂ → ℂ} {α : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) +
        (8 / 9 - 27 / 64 * lam) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) +
        lam * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ^ 2 ≤ 1 ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) +
        (8 / 9 - 27 / 64 * lam) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) +
        lam * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ^ 2 ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  obtain ⟨hs, _⟩ := bohrMajorant_shiftedDisk_hasSum_le_one hγ hf hsum hρ0 hρ
  obtain ⟨hd, hi⟩ := hf.bohrMajorant_add_quadratic_discSubdiskArea_le_one_of_nonneg hγ hlam hρ0 hρ
  exact ⟨hs, by simpa only [Complex.bohrMajorant_def, htc] using hd,
    by simpa only [Complex.bohrMajorant_def, htc] using hi⟩

/-- Sharpness of $\rho_\gamma$ in the quadratic-area Bohr inequality for all $\lambda$. -/
theorem exists_originShiftedMoebius_one_lt_quadratic_area_bohr {γ ρ lam : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hρ_gt : shiftedDiskUnitBohrRadius γ < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsBoundedAnalyticOn (shiftedDisk γ) (originShiftedMoebius γ a) ∧
      1 < Complex.bohrMajorant (originShiftedMoebius γ a) ρ + (8 / 9 - 27 / 64 * lam) *
        (Complex.discSubdiskArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) +
        lam * (Complex.discSubdiskArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) ^ 2 ∧
      1 < Complex.bohrMajorant (originShiftedMoebius γ a) ρ + (8 / 9 - 27 / 64 * lam) *
        (unitDiskImageArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) +
        lam * (unitDiskImageArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) ^ 2 := by
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have h3pg : 0 < 3 + γ := by linarith [hγ.1]
  have hρ_pos : 0 < ρ := (shiftedDiskUnitBohrRadius_pos hγ).trans hρ_gt
  set r : ℝ := ρ * (1 - γ)
  have hr0 : 0 ≤ r := mul_nonneg hρ_pos.le (sub_pos.mpr hγ.2).le
  have hr1 : r < 1 := (mul_le_of_le_one_right hρ_pos.le (by linarith [hγ.1])).trans_lt hρ1
  let A : ℝ → ℝ := fun a ↦
    (1 + a) ^ 2 * (1 + γ) ^ 2 * r ^ 2 / ((1 + γ) ^ 2 - (a + γ) ^ 2 * r ^ 2) ^ 2
  let G : ℝ → ℝ := fun a ↦ ((2 * a + 1 + γ) * ρ - (1 + γ)) / (1 + γ - (a + γ) * ρ) +
      (1 - a) * ((8 / 9 - 27 / 64 * lam) * A a + lam * (1 - a) ^ 2 * (A a) ^ 2)
  have hdenA1 : (1 + γ) ^ 2 * (1 - r ^ 2) ≠ 0 :=
    mul_ne_zero (sq_pos_of_pos h1pg).ne' (sub_pos.mpr (pow_lt_one₀ hr0 hr1 two_ne_zero)).ne'
  have hA_cont : ContinuousAt A 1 := by
    refine (((((continuous_const.add continuous_id).pow 2).mul continuous_const).mul
      continuous_const).continuousAt).div
      (((continuous_const.sub (((continuous_id.add continuous_const).pow 2).mul
        continuous_const)).pow 2).continuousAt) ?_
    change ((1 + γ) ^ 2 - (1 + γ) ^ 2 * r ^ 2) ^ 2 ≠ 0
    exact pow_ne_zero 2 fun h0 ↦ hdenA1 (by linear_combination h0)
  have hG_cont : ContinuousAt G 1 := by
    refine (((((continuous_const.mul continuous_id).add continuous_const).add continuous_const).mul
      continuous_const).sub continuous_const).continuousAt.div
      ((continuous_const.add continuous_const).sub
        ((continuous_id.add continuous_const).mul continuous_const)).continuousAt ?_ |>.add ?_
    · change 1 + γ - (1 + γ) * ρ ≠ 0
      linarith [mul_lt_of_lt_one_right h1pg hρ1]
    · exact (continuous_const.sub continuous_id).continuousAt.mul
        ((continuousAt_const.mul hA_cont).add
          ((continuousAt_const.mul ((continuous_const.sub continuous_id).pow 2).continuousAt).mul
            (hA_cont.pow 2)))
  have hG1_pos : 0 < G 1 := by
    have hmul : 1 + γ < ρ * (3 + γ) :=
      (div_lt_iff₀ h3pg).mp (by rwa [shiftedDiskUnitBohrRadius_def] at hρ_gt)
    dsimp [G]; rw [sub_self, zero_mul, add_zero]
    exact div_pos (by linarith) (by nlinarith [h1pg, hρ1])
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ha_mem, hGa⟩ := hne.nonempty_of_mem <| Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
    ((hG_cont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hG1_pos))
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha_mem.1.le, ha_mem.2⟩
  refine ⟨a, ha_mem, isBoundedAnalyticOn_originShiftedMoebius hγ ha_ico, ?_⟩
  have hmaj_eq := bohrMajorant_originShiftedMoebius hγ ha_ico hρ_pos.le hρ1
  have harea_eq := discSubdiskArea_originShiftedMoebius_div_pi hγ ha_ico hr0 hr1
  have himg_eq := unitDiskImageArea_originShiftedMoebius_div_pi hγ ha_ico hr0 hr1
  have harea_fac : (1 - a ^ 2) ^ 2 * (1 + γ) ^ 2 * r ^ 2 /
      ((1 + γ) ^ 2 - (a + γ) ^ 2 * r ^ 2) ^ 2 = (1 - a) ^ 2 * A a := by
    dsimp [A]; rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]; ring
  have hden_a : 0 < 1 + γ - (a + γ) * ρ := by
    linarith [mul_lt_mul'' (by linarith [ha_mem.2] : a + γ < 1 + γ) hρ1
      (by linarith [ha_mem.1, hγ.1]) (by linarith)]
  have hm_fac : a + (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) - 1 =
      (1 - a) * (((2 * a + 1 + γ) * ρ - (1 + γ)) / (1 + γ - (a + γ) * ρ)) := by
    apply mul_right_cancel₀ hden_a.ne'
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hden_a.ne', mul_div_assoc',
      div_mul_cancel₀ _ hden_a.ne']; ring
  have hgt_one : 1 < a + (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) +
      (8 / 9 - 27 / 64 * lam) * ((1 - a) ^ 2 * A a) + lam * ((1 - a) ^ 2 * A a) ^ 2 := by
    have hid : a + (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) +
        (8 / 9 - 27 / 64 * lam) * ((1 - a) ^ 2 * A a) + lam * ((1 - a) ^ 2 * A a) ^ 2 - 1 =
        (1 - a) * G a := by dsimp [G]; linear_combination hm_fac
    linarith [mul_pos (sub_pos.mpr ha_mem.2) hGa]
  exact ⟨by rwa [hmaj_eq, harea_eq, harea_fac], by rwa [hmaj_eq, himg_eq, harea_fac]⟩

end QuadraticAreaBohr

/-! ### 3. Constant-Free Refined Bohr Inequality: Universal $1 / 2$ Bound & Non-Maximality -/

section ConstantFreeRefinedBohr

/-- Universal constant-free refined Bohr inequality up to radius $1 / 2$ on $\mathbb{D}$. -/
theorem tailMajorant_add_shiftedL2Tail_lt_one_of_le_half {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1))) < 1 := by
  have hF : Complex.IsBoundedByOneOnDisc f :=
    isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mp hf
  have hmono1 : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) ≤
      ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * (1 / 2) ^ (n + 1) :=
    (((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_mul_pow
      hF.differentiableOn (by rw [abs_of_nonneg hρ0]; linarith))).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) (norm_nonneg _))
      ((summable_nat_add_iff 1).mpr
        (Complex.summable_norm_taylorCoeffAtZero_mul_pow hF.differentiableOn (by norm_num))))
  have hs_sq2 : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 :=
    (summable_nat_add_iff 2).mpr hF.summable_norm_taylorCoeffAtZero_sq
  have hs_l2_ρ : Summable fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hρ0 (by linarith))) hs_sq2
  have hs_l2_half : Summable fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * (n + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
      hs_sq2
  have hmono2 := hs_l2_ρ.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) (sq_nonneg _)) hs_l2_half
  set b₁ : ℝ := ‖Complex.taylorCoeffAtZero f 1‖
  have hw_le : 1 / (1 + b₁) + ρ / (1 - ρ) ≤ 1 / (1 + b₁) + 1 := by
    linarith [(div_le_one (by linarith : 0 < 1 - ρ)).mpr (by linarith : ρ ≤ 1 - ρ)]
  have hprod_mono := mul_le_mul hw_le hmono2 (tsum_nonneg fun _ ↦ by positivity) (by positivity)
  set S : ℝ := ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2
  have hS_le : S ≤ 1 - b₁ ^ 2 := by
    have h1 := hF.tsum_norm_taylorCoeffAtZero_succ_sq_le
    rw [((summable_nat_add_iff 1).mpr hF.summable_norm_taylorCoeffAtZero_sq).tsum_eq_zero_add] at h1
    change b₁ ^ 2 + S ≤ 1 - ‖f 0‖ ^ 2 at h1; nlinarith [sq_nonneg ‖f 0‖]
  have hs_lin_half : Summable fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero f (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow hF.differentiableOn (by norm_num))
  have hsplit_lin : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * (1 / 2 : ℝ) ^ (n + 1)) =
      b₁ / 2 + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ * (1 / 2 : ℝ) ^ (n + 2) := by
    rw [hs_lin_half.tsum_eq_zero_add]; change b₁ * (1 / 2 : ℝ) ^ 1 + _ = _; ring_nf
  have htail_cs : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ * (1 / 2 : ℝ) ^ (n + 2)) <
      1 / 3 := by
    have hrew : (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2) =
        fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n := funext fun n ↦ by
      rw [← pow_mul (1 / 2 : ℝ) (n + 2) 2, mul_comm (n + 2) 2, pow_mul (1 / 2 : ℝ) 2 (n + 2),
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, pow_add (1 / 4 : ℝ) n 2]; ring
    have hsb : Summable fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 :=
      hrew.symm ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16 : ℝ)
    have hcs := tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by positivity) hs_sq2 hsb
    have htsum_b : (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 2)) ^ 2) = 1 / 12 := by
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [htsum_b] at hcs
    have hs1 : Real.sqrt S ≤ 1 := by rw [Real.sqrt_le_one]; linarith [sq_nonneg b₁]
    have hs12 : Real.sqrt (1 / 12 : ℝ) < 1 / 3 := by
      rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    exact (hcs.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs1)).trans_lt hs12
  have hl2_quarter :
      (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * (n + 1))) ≤
        (1 / 4) * (1 - b₁ ^ 2) := by
    have h1 := hs_l2_half.tsum_le_tsum (fun n ↦ ?_) (hs_sq2.mul_left (1 / 4 : ℝ))
    · rw [tsum_mul_left] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hS_le (by norm_num))
    · rw [mul_comm (1 / 4 : ℝ), pow_mul (1 / 2 : ℝ) 2 (n + 1),
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, pow_succ' (1 / 4 : ℝ) n]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
        (sq_nonneg _)
  have h1pb : 0 < 1 + b₁ := by positivity
  have hterm2_le : (1 / (1 + b₁) + 1) *
      (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * (1 / 2) ^ (2 * (n + 1))) ≤
      (2 - b₁ - b₁ ^ 2) / 4 :=
    (mul_le_mul_of_nonneg_left hl2_quarter (by positivity)).trans_eq
      (by field_simp [h1pb.ne']; ring)
  linarith [show b₁ / 2 + 1 / 3 + (2 - b₁ - b₁ ^ 2) / 4 ≤ 43 / 48 by
    nlinarith [sq_nonneg (b₁ - 1 / 2)]]

/-- Non-strict universal bound ($\le 1$) up to radius $1 / 2$ on $\mathcal{B}(\mathbb{D})$. -/
theorem tailMajorant_add_shiftedL2Tail_le_one_of_le_half {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 :=
  (tailMajorant_add_shiftedL2Tail_lt_one_of_le_half hf hρ0 hρ).le

/-- Constant-free refined Bohr inequality on `shiftedDisk γ` up to $\rho_\gamma$. -/
theorem IsBoundedAnalyticOn.tailMajorant_add_shiftedL2Tail_le_one_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 :=
  tailMajorant_add_shiftedL2Tail_le_one_of_le_half (hf.mono (unitDisk_subset_shiftedDisk hγ)) hρ0
    (hρ.trans (shiftedDiskUnitBohrRadius_lt_half hγ).le)

/-- `HasSum` Maclaurin form of the constant-free refined Bohr inequality up to radius $1 / 2$. -/
theorem tailMajorant_add_shiftedL2Tail_hasSum_le_one_of_le_half {f : ℂ → ℂ} {α : ℕ → ℂ} {ρ : ℝ}
    (hf : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    Summable (fun n : ℕ ↦ ‖α (n + 1)‖ * ρ ^ (n + 1)) ∧
      Summable (fun n : ℕ ↦ ‖α (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1))) ∧
      (∑' n : ℕ, ‖α (n + 1)‖ * ρ ^ (n + 1)) +
        (1 / (1 + ‖α 1‖) + ρ / (1 - ρ)) *
          (∑' n : ℕ, ‖α (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  have hρ_abs : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; linarith
  have hs1 : Summable fun n : ℕ ↦ ‖α (n + 1)‖ * ρ ^ (n + 1) :=
    (((summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn hρ_abs)).congr
      fun n ↦ by rw [htc (n + 1)])
  have hF : Complex.IsBoundedByOneOnDisc f :=
    isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mp hf
  have hs2_f : Summable fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hρ0 (by linarith)))
      ((summable_nat_add_iff 2).mpr hF.summable_norm_taylorCoeffAtZero_sq)
  have hs2 : Summable fun n : ℕ ↦ ‖α (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1)) :=
    hs2_f.congr fun n ↦ by rw [htc (n + 2)]
  exact ⟨hs1, hs2, by simpa only [htc] using
    tailMajorant_add_shiftedL2Tail_le_one_of_le_half hf hρ0 hρ⟩

/-- Refutation of non-improvability of $\rho_\gamma$ in the constant-free refined inequality. -/
theorem shiftedDiskUnitBohrRadius_not_maximal_in_tail_refined_bohr {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    shiftedDiskUnitBohrRadius γ < 1 / 2 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) f → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 2 →
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + ρ / (1 - ρ)) *
            (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 2)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 :=
  ⟨shiftedDiskUnitBohrRadius_lt_half hγ, ⟨by norm_num, by norm_num⟩, fun _ hf _ hρ0 hρ ↦
    tailMajorant_add_shiftedL2Tail_le_one_of_le_half (hf.mono (unitDisk_subset_shiftedDisk hγ))
      hρ0 hρ⟩

end ConstantFreeRefinedBohr

end Papers.arxiv_2603_16834
