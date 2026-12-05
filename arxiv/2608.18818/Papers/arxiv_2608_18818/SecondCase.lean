module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.SecondCase.BlockSums
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic $k = 2$ Covering Loss and the Variational Lower Bound

This module completes the formalization of the $k = 2$ covering-excess analysis from
`Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex` under standard Lean
axioms:

1. **Parametric neighborhood lower bound (`excess_ge_cTilde_sub_eps_of_ratio_near`)**: for every
   $\lambda \in [0, 1]$ and $\varepsilon > 0$, sufficiently large finite fields $F$ and $k = 2$
   covering families $\mathcal{F}$ whose sunflower ratio $r / |F|$ lies near $\lambda$ satisfy
   $\frac{|\mathcal{F}| - |F|^2}{|F|} \ge \widetilde{\mathcal{C}}(\lambda) - \varepsilon$.
2. **Asymptotic covering loss (`asymptotic_excess_ge_cTilde`)**: along any sequence or filter of
   finite fields with $|F_n| \to \infty$ and $k = 2$ covering families satisfying
   $|\mathcal{F}_n| = q_n^2 + c q_n + o(q_n)$ and $r_n = \lambda q_n + o(q_n)$
   ($0 \le \lambda \le 1$), one has $c \ge \widetilde{\mathcal{C}}(\lambda)$.
3. **Main $k = 2$ variational lower bound (`minCoveringSize_two_sub_sq_div_eventually_ge`,
   `coveringMinCard_two_sub_sq_div_eventually_ge`, `c2Tilde_le_liminf_minCoveringSize_two`,
   `c2Tilde_gt_05278_and_liminf`)**: combining compactness of $[0, 1]$ on $r \le q$ with
   `card_ge_sq_add_of_q_add_one_le_sunflower` on $r \ge q + 1$ proves
   $$\liminf_{q \to \infty} \frac{C_2(q) - q^2}{q} \ge \widetilde{c}_2 > 0.5278$$
   as $q \to \infty$ through prime powers.

## Main declarations

* `Papers.arxiv_2608_18818.excess_ge_cTilde_sub_eps_of_ratio_near`: uniform neighborhood lower
  bound around any $\lambda \in [0, 1]$.
* `Papers.arxiv_2608_18818.asymptotic_excess_ge_cTilde`: asymptotic covering loss bound
  $c \ge \widetilde{\mathcal{C}}(\lambda)$.
* `Papers.arxiv_2608_18818.minCoveringSize_two_sub_sq_div_eventually_ge`,
  `Papers.arxiv_2608_18818.coveringMinCard_two_sub_sq_div_eventually_ge`,
  `Papers.arxiv_2608_18818.c2Tilde_le_liminf_minCoveringSize_two`,
  `Papers.arxiv_2608_18818.c2Tilde_gt_05278_and_liminf`: variational lower bound on $C_2(q)$.
* `Papers.arxiv_2608_18818.nonvacuity_second_case`: joint intended-domain non-vacuity witness.

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

* Section 1.3, Theorem 1.5:
  `minCoveringSize_two_sub_sq_div_eventually_ge`, `coveringMinCard_two_sub_sq_div_eventually_ge`,
  `c2Tilde_le_liminf_minCoveringSize_two`, `c2Tilde_gt_05278_and_liminf`.
* Section 6.3 (, ,
  , lines 1467–1561):
  `excess_ge_cTilde_sub_eps_of_ratio_near`, `asymptotic_excess_ge_cTilde`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

/-! ### Uniform neighborhood lower bound around $\lambda \in [0, 1]$ -/

section ParametricNeighborhoodBound

private lemma excess_ge_cTilde_sub_eps_at_one {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ Q₀ : ℕ, ∀ {F : Type*} [Field F] [Fintype F] {D : ℕ} {cF : Finset F[X]},
      Q₀ ≤ Fintype.card F →
      (∀ f ∈ cF, f ≠ 0) → (∀ f ∈ cF, f.natDegree ≤ D) →
      loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ) →
      |(maxCodimFourSunflower F D cF : ℝ) / (Fintype.card F : ℝ) - 1| < δ →
      cTilde 1 - ε ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  let δ : ℝ := min (1 / 4) (ε / 12)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let Q₀ : ℕ := Nat.ceil (8 / ε) + 4
  refine ⟨δ, hδ, Q₀, fun {F} _ _ {D cF} hQ hne hdeg hlt hnear ↦ ?_⟩
  rw [cTilde_one]
  let q := Fintype.card F
  let r := maxCodimFourSunflower F D cF
  have hq_pos : (0 : ℝ) < q := card_field_pos_real F
  by_cases hr_big : q + 1 ≤ r
  · have hge := card_ge_sq_add_of_q_add_one_le_sunflower hne hdeg hlt hr_big
    have hge_r : (q : ℝ) ^ 2 + (q : ℝ) ≤ (cF.card : ℝ) := by exact_mod_cast hge
    have h1 : (1 : ℝ) ≤ ((cF.card : ℝ) - (q : ℝ) ^ 2) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]; linarith
    linarith
  · push Not at hr_big
    have hr_le : r ≤ q := by omega
    have hcube := excess_ge_initial_cube_of_sunflower_le hne hdeg hlt hr_le
    have hceil_le : Nat.ceil (8 / ε) ≤ q := by dsimp [Q₀, q] at hQ ⊢; omega
    have hq_ge_ceil : (8 / ε : ℝ) ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    have hinv_le : 1 / (q : ℝ) ≤ ε / 8 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 8)]
      have := mul_le_mul_of_nonneg_left hq_ge_ceil hε.le
      have h8 : ε * (8 / ε) = 8 := by field_simp [hε.ne']
      linarith
    have hq4_nat : 4 ≤ q := by dsimp [Q₀, q] at hQ ⊢; omega
    have hq_ge4 : (4 : ℝ) ≤ q := by exact_mod_cast hq4_nat
    have hinv_le4 : 1 / (q : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    let u : ℝ := ((r : ℝ) - 1) / (q : ℝ)
    have hu_eq : u = (r : ℝ) / (q : ℝ) - 1 / (q : ℝ) := sub_div _ _ _
    have hnear_lo : 1 - δ < (r : ℝ) / (q : ℝ) := by linarith [(abs_lt.mp hnear).1]
    have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le12 : δ ≤ ε / 12 := min_le_right _ _
    have hu_nn : 0 ≤ u := by rw [hu_eq]; linarith
    have hu_le1 : u ≤ 1 := by
      dsimp [u]; rw [div_le_one hq_pos]
      have : (r : ℝ) ≤ q := by exact_mod_cast hr_le
      linarith
    have hcube_u : u ^ 3 = ((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 := div_pow _ _ 3
    have h1_sub_u3 : 1 - u ^ 3 ≤ 3 * (1 - u) := by
      have hid : 3 * (1 - u) - (1 - u ^ 3) = (1 - u) * (2 - u - u ^ 2) := by ring
      have h2u : 0 ≤ 2 - u - u ^ 2 := by nlinarith
      have h1u : 0 ≤ 1 - u := by linarith
      have hnn := mul_nonneg h1u h2u
      linarith
    have h1_sub_u : 1 - u ≤ δ + 1 / (q : ℝ) := by rw [hu_eq]; linarith
    linarith

private lemma excess_ge_cTilde_sub_eps_at_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ Q₀ : ℕ, ∀ {F : Type*} [Field F] [Fintype F] {D : ℕ} {cF : Finset F[X]},
      Q₀ ≤ Fintype.card F →
      (∀ f ∈ cF, f ≠ 0) → (∀ f ∈ cF, f.natDegree ≤ D) →
      loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ) →
      |(maxCodimFourSunflower F D cF : ℝ) / (Fintype.card F : ℝ) - 0| < δ →
      cTilde 0 - ε ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let M : ℕ := Nat.ceil (4 / ε') + 1
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM_ge : 4 / ε' ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let δ : ℝ := min (1 / 8) (ε' / (16 * ((M : ℝ) + 3)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let Q₀ : ℕ := Nat.ceil (16 * ((M : ℝ) + 3) / ε') + 4
  refine ⟨δ, hδ, Q₀, fun {F} _ _ {D cF} hQ hne hdeg hlt hnear ↦ ?_⟩
  rw [cTilde_zero]
  let q := Fintype.card F
  let r := maxCodimFourSunflower F D cF
  have hq_pos : (0 : ℝ) < q := card_field_pos_real F
  have hq_ge4 : 4 ≤ q := by dsimp [Q₀, q] at hQ ⊢; omega
  have hr_div_lt : (r : ℝ) / (q : ℝ) < δ := by
    have := (abs_lt.mp hnear).2; linarith
  have hδ_le18 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_leM : δ ≤ ε' / (16 * ((M : ℝ) + 3)) := min_le_right _ _
  have hr_lt_q : r < q := by
    have hlt_r : (r : ℝ) < (q : ℝ) := by
      have := (div_lt_iff₀ hq_pos).mp (hr_div_lt.trans_le (by linarith : δ ≤ 1))
      linarith
    exact_mod_cast hlt_r
  have hceil_le : Nat.ceil (16 * ((M : ℝ) + 3) / ε') ≤ q := by dsimp [Q₀, q] at hQ ⊢; omega
  have hq_ge_Q : 16 * ((M : ℝ) + 3) / ε' ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hinv_q : 1 / (q : ℝ) ≤ ε' / (16 * ((M : ℝ) + 3)) := by
    rw [div_le_div_iff₀ hq_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hq_ge_Q hε'.le
    have hid : ε' * (16 * ((M : ℝ) + 3) / ε') = 16 * ((M : ℝ) + 3) := by field_simp [hε'.ne']
    linarith
  have hinv_le16 : 1 / (q : ℝ) ≤ ε' / 16 := by
    have hden : 16 ≤ 16 * ((M : ℝ) + 3) := by linarith
    exact hinv_q.trans (div_le_div_of_nonneg_left hε'.le (by norm_num) hden)
  obtain ⟨_, hr1⟩ := three_le_of_covering_of_maxCodimFourSunflower_le hne hdeg hlt hr_lt_q.le
  rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_gt1
  · have h1 := excess_ge_one_sub_inv_of_sunflower_eq_one hne hdeg hlt hr_eq1.symm
    linarith
  have hr2 : 2 ≤ r := hr_gt1
  let k₀ : ℕ := max r (M * q)
  let k₁ : ℕ := (q ^ 2 - 1) / (r - 1)
  have hq2_ge16 : 16 ≤ q ^ 2 := by
    calc 16 = 4 ^ 2 := rfl
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge4 2
  have hk₁_le : 1 + k₁ * (r - 1) ≤ q ^ 2 := by
    have hmul := Nat.div_mul_le_self (q ^ 2 - 1) (r - 1)
    dsimp [k₁]; omega
  have hr_lt_δq : (r : ℝ) < δ * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hr_div_lt
  have hk₀_le_Mq : (k₀ : ℝ) ≤ ((M : ℝ) + 1) * (q : ℝ) := by
    dsimp [k₀]; rw [Nat.cast_max, max_le_iff]
    refine ⟨hr_lt_δq.le.trans (mul_le_mul_of_nonneg_right (by linarith) hq_pos.le), ?_⟩
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
  have hrm1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    linarith
  have hM1_δ : ((M : ℝ) + 2) * δ ≤ ε' / 16 := by
    have := mul_le_mul_of_nonneg_left hδ_leM (by linarith : (0 : ℝ) ≤ (M : ℝ) + 2)
    have hle_div : ((M : ℝ) + 2) * (ε' / (16 * ((M : ℝ) + 3))) ≤ ε' / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have hm_le : ((M : ℝ) + 2) * 16 ≤ 16 * ((M : ℝ) + 3) := by linarith
      exact mul_le_mul_of_nonneg_left hm_le hε'.le |>.trans_eq' (by ring) |>.trans_eq (by ring)
    linarith
  have hk₀₁ : k₀ ≤ k₁ := by
    dsimp [k₁]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r - 1)]
    have hprod_r : ((k₀ * (r - 1) : ℕ) : ℝ) ≤ ((q ^ 2 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
        Nat.cast_sub (by omega : 1 ≤ q ^ 2), Nat.cast_pow, Nat.cast_one]
      have hrm1_le : (r : ℝ) - 1 ≤ δ * (q : ℝ) := by linarith
      have h1 : (k₀ : ℝ) * ((r : ℝ) - 1) ≤ (((M : ℝ) + 1) * (q : ℝ)) * (δ * (q : ℝ)) :=
        mul_le_mul hk₀_le_Mq hrm1_le hrm1_nn (by positivity)
      have h2_eq : (((M : ℝ) + 1) * (q : ℝ)) * (δ * (q : ℝ)) =
          (((M : ℝ) + 1) * δ) * (q : ℝ) ^ 2 := by ring
      have h2 : (((M : ℝ) + 1) * δ) * (q : ℝ) ^ 2 ≤ (((M : ℝ) + 2) * δ) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ.le) (sq_nonneg _)
      have h3 : (((M : ℝ) + 2) * δ) * (q : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hq2_16 : (16 : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hq2_ge16
      linarith
    exact_mod_cast hprod_r
  have hblk := (excess_ge_block_sum_of_two_le_sunflower_lt hne hdeg hlt hr2 hr_lt_q
    (le_max_left r (M * q)) hk₀₁ hk₁_le).1
  have ha_ge : ∀ k ∈ Finset.Ico k₀ k₁, 1 - ε' / 4 ≤ aTilde ((k : ℝ) / (q : ℝ)) := by
    intro k hk
    have hk_ge_Mq : M * q ≤ k := (le_max_right r (M * q)).trans (Finset.mem_Ico.mp hk).1
    have hM_le_kq : (M : ℝ) ≤ (k : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast hk_ge_Mq
    have hkq_nn : 0 ≤ (k : ℝ) / (q : ℝ) := by positivity
    have hdiv := div_one_add_le_aTilde hkq_nn
    have h1_sub : 1 - 1 / (1 + (k : ℝ) / (q : ℝ)) =
        ((k : ℝ) / (q : ℝ)) / (1 + (k : ℝ) / (q : ℝ)) := by
      have hp : 1 + (k : ℝ) / (q : ℝ) ≠ 0 := by positivity
      field_simp [hp]; ring
    have hinv_M : 1 / (1 + (k : ℝ) / (q : ℝ)) ≤ ε' / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hkq_ge : 4 / ε' ≤ 1 + (k : ℝ) / (q : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left hkq_ge hε'.le
      have hid : ε' * (4 / ε') = 4 := by field_simp [hε'.ne']
      linarith
    linarith
  have hsum_ge : ((k₁ - k₀ : ℕ) : ℝ) * (1 - ε' / 4) ≤
      ∑ k ∈ Finset.Ico k₀ k₁, aTilde ((k : ℝ) / (q : ℝ)) := by
    calc ((k₁ - k₀ : ℕ) : ℝ) * (1 - ε' / 4)
      _ = ∑ _ ∈ Finset.Ico k₀ k₁, (1 - ε' / 4) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum ha_ge
  have hwt_ge : 1 - ε' / 4 ≤ ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * ((k₁ - k₀ : ℕ) : ℝ) := by
    have hk₁_gt : q ^ 2 - 1 < (k₁ + 1) * (r - 1) := by
      dsimp [k₁]; rw [mul_comm]
      exact Nat.lt_mul_div_succ (q ^ 2 - 1) (by omega : 0 < r - 1)
    have hk₁_ge_q2 : q ^ 2 ≤ (k₁ + 1) * (r - 1) := by omega
    have hk₁_r : (q : ℝ) ^ 2 ≤ ((k₁ : ℝ) + 1) * ((r : ℝ) - 1) := by
      have hc : ((q ^ 2 : ℕ) : ℝ) ≤ (((k₁ + 1) * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hk₁_ge_q2
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hc
      exact hc
    have hk₀_prod : ((k₀ : ℝ) + 1) * ((r : ℝ) - 1) ≤ (ε' / 4) * (q : ℝ) ^ 2 := by
      have hk01_le : (k₀ : ℝ) + 1 ≤ ((M : ℝ) + 2) * (q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        linarith
      have hrm1_le : (r : ℝ) - 1 ≤ δ * (q : ℝ) := by linarith
      have h1 := mul_le_mul hk01_le hrm1_le hrm1_nn (by positivity)
      have h2 : (((M : ℝ) + 2) * (q : ℝ)) * (δ * (q : ℝ)) =
          (((M : ℝ) + 2) * δ) * (q : ℝ) ^ 2 := by ring
      have h3 : (((M : ℝ) + 2) * δ) * (q : ℝ) ^ 2 ≤ (ε' / 4) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Nat.cast_sub hk₀₁]
    have hmul_eq : ((r : ℝ) - 1) / (q : ℝ) ^ 2 * ((k₁ : ℝ) - (k₀ : ℝ)) =
        (((k₁ : ℝ) + 1) * ((r : ℝ) - 1) - ((k₀ : ℝ) + 1) * ((r : ℝ) - 1)) / (q : ℝ) ^ 2 := by
      ring
    rw [hmul_eq, le_div_iff₀ (pow_pos hq_pos 2)]
    linarith
  have hprod_ge : (1 - ε' / 4) * (1 - ε' / 4) ≤
      ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * ∑ k ∈ Finset.Ico k₀ k₁, aTilde ((k : ℝ) / (q : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge
      (by positivity : 0 ≤ ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hwt_ge (by linarith : 0 ≤ 1 - ε' / 4)
    linarith [show ((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * (((k₁ - k₀ : ℕ) : ℝ) * (1 - ε' / 4)) =
      (((r - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 * ((k₁ - k₀ : ℕ) : ℝ)) * (1 - ε' / 4) by ring]
  have hcube_nn : 0 ≤ ((r : ℝ) - 1) ^ 3 / (q : ℝ) ^ 3 :=
    div_nonneg (pow_nonneg hrm1_nn 3) (by positivity)
  have hsq_exp : 1 - ε' / 2 ≤ (1 - ε' / 4) * (1 - ε' / 4) := by
    have : 0 ≤ (ε' / 4) ^ 2 := sq_nonneg _
    linarith [show (1 - ε' / 4) * (1 - ε' / 4) = 1 - ε' / 2 + (ε' / 4) ^ 2 by ring]
  linarith

private lemma exists_box_modulus_max_aTilde_bTilde {lam η ε₁ : ℝ}
    (_h0 : 0 < lam) (hη_pos : 0 < η) (hη_1lam : η ≤ (1 - lam) / 4) (hε₁_pos : 0 < ε₁) :
    ∃ δ₁ > (0 : ℝ), ∀ {l₁ x₁ l₂ x₂ : ℝ},
      l₁ ∈ Set.Icc (lam - η / 2) (lam + η / 2) → x₁ ∈ Set.Icc (lam + η) (1 / lam) →
      l₂ ∈ Set.Icc (lam - η / 2) (lam + η / 2) → x₂ ∈ Set.Icc (lam + η) (1 / lam) →
      |l₁ - l₂| < δ₁ → |x₁ - x₂| < δ₁ →
      max (aTilde x₁) (bTilde l₁ x₁) ≤ max (aTilde x₂) (bTilde l₂ x₂) + ε₁ := by
  let Kbox : Set (ℝ × ℝ) := Set.Icc (lam - η / 2) (lam + η / 2) ×ˢ Set.Icc (lam + η) (1 / lam)
  let G : ℝ × ℝ → ℝ := fun p ↦ max (aTilde p.2) (bTilde p.1 p.2)
  have hG_cont : ContinuousOn G Kbox := by
    have ha_cont : ContinuousOn (fun p : ℝ × ℝ ↦ aTilde p.2) Kbox :=
      continuousOn_aTilde.comp continuous_snd.continuousOn fun p hp ↦ by
        change 0 ≤ p.2; linarith [hp.2.1, _h0]
    have harg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1) / (1 - p.1)) Kbox :=
      (continuous_snd.sub continuous_fst).continuousOn.div
        (continuous_const.sub continuous_fst).continuousOn fun p hp ↦ by
          linarith [hp.1.2]
    have hθ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vartheta ((p.2 - p.1) / (1 - p.1))) Kbox :=
      continuousOn_vartheta.comp harg_cont fun p hp ↦ by
        change 0 ≤ (p.2 - p.1) / (1 - p.1)
        have hnum : 0 ≤ p.2 - p.1 := by linarith [hp.1.2, hp.2.1]
        have hden : 0 < 1 - p.1 := by linarith [hp.1.2]
        exact div_nonneg hnum hden.le
    have hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ bTilde p.1 p.2) Kbox := by
      have heq : (fun p : ℝ × ℝ ↦ bTilde p.1 p.2) =
          fun p : ℝ × ℝ ↦ p.1 + (p.2 - p.1) * (1 - p.1) * vartheta ((p.2 - p.1) / (1 - p.1)) := by
        ext p; exact bTilde_def p.1 p.2
      rw [heq]
      exact continuous_fst.continuousOn.add
        (((continuous_snd.sub continuous_fst).mul
          (continuous_const.sub continuous_fst)).continuousOn.mul hθ_cont)
    exact ha_cont.sup hb_cont
  have hG_ucont : UniformContinuousOn G Kbox :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hG_ucont ε₁ hε₁_pos
  refine ⟨δ₁, hδ₁_pos, fun {l₁ x₁ l₂ x₂} hl₁ hx₁ hl₂ hx₂ hdl hdx ↦ ?_⟩
  have hdist : dist (l₁, x₁) (l₂, x₂) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hdl, hdx⟩
  have hclose := Real.dist_eq _ _ ▸ hδ₁ (l₁, x₁) ⟨hl₁, hx₁⟩ (l₂, x₂) ⟨hl₂, hx₂⟩ hdist
  change G (l₁, x₁) ≤ G (l₂, x₂) + ε₁
  linarith [(abs_lt.mp hclose).2]

private lemma integral_max_aTilde_bTilde_le_riemann
    {lam L η ε₁ δ₁ qR lamR : ℝ} {k₀ k₁ : ℕ}
    (h0 : 0 < lam) (h1 : lam < 1) (hL : L = 1 / lam - lam)
    (hη_pos : 0 < η) (hε₁_pos : 0 < ε₁) (hq_pos : 0 < qR)
    (hmod : ∀ {l₁ x₁ l₂ x₂ : ℝ},
      l₁ ∈ Set.Icc (lam - η / 2) (lam + η / 2) → x₁ ∈ Set.Icc (lam + η) (1 / lam) →
      l₂ ∈ Set.Icc (lam - η / 2) (lam + η / 2) → x₂ ∈ Set.Icc (lam + η) (1 / lam) →
      |l₁ - l₂| < δ₁ → |x₁ - x₂| < δ₁ →
      max (aTilde x₁) (bTilde l₁ x₁) ≤ max (aTilde x₂) (bTilde l₂ x₂) + ε₁)
    (hlr_box : lamR ∈ Set.Icc (lam - η / 2) (lam + η / 2))
    (hlr_dist : |lam - lamR| < δ₁)
    (hinv_δ1 : 1 / qR < δ₁)
    (hk₀₁ : k₀ ≤ k₁)
    (hk₀_ge : (lam + η) * qR ≤ (k₀ : ℝ))
    (hk₀_lt : (k₀ : ℝ) ≤ (lam + η) * qR + 1)
    (hk₁_le : (k₁ : ℝ) ≤ (1 / lam - η) * qR)
    (hk₁_gt : (1 / lam - η) * qR - 1 ≤ (k₁ : ℝ)) :
    (∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)) ≤
      (1 / qR) * ∑ k ∈ Finset.Ico k₀ k₁,
        max (aTilde ((k : ℝ) / qR)) (bTilde lamR ((k : ℝ) / qR)) +
        (2 * η + 2 / qR + L * ε₁) := by
  have hx₀_ge : lam + η ≤ (k₀ : ℝ) / qR := (le_div_iff₀ hq_pos).mpr hk₀_ge
  have hx₁_le : (k₁ : ℝ) / qR ≤ 1 / lam - η := (div_le_iff₀ hq_pos).mpr hk₁_le
  have hx₀₁ : (k₀ : ℝ) / qR ≤ (k₁ : ℝ) / qR :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₀₁) hq_pos.le
  have hlam_x₀ : lam ≤ (k₀ : ℝ) / qR := by linarith
  have hx₁_inv : (k₁ : ℝ) / qR ≤ 1 / lam := by linarith
  have hg₀_cont : ContinuousOn (fun x ↦ max (aTilde x) (bTilde lam x)) (Set.Ici lam) :=
    (continuousOn_aTilde.mono (Set.Ici_subset_Ici.mpr h0.le)).sup (continuousOn_bTilde h1)
  have hg₀_le1 : ∀ x, lam ≤ x → max (aTilde x) (bTilde lam x) ≤ 1 := fun x hx ↦
    max_le (aTilde_le_one (h0.le.trans hx)) (bTilde_le_one h0.le h1 hx)
  have hint_sub : ∀ u v : ℝ, lam ≤ u → u ≤ v →
      IntervalIntegrable (fun x ↦ max (aTilde x) (bTilde lam x)) MeasureTheory.volume u v :=
    fun u v hu huv ↦
      (hg₀_cont.mono fun x (hx : x ∈ Set.Icc u v) ↦
        show lam ≤ x from hu.trans hx.1).intervalIntegrable_of_Icc huv
  have hsplit_int : (∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)) =
      ((∫ x in lam..((k₀ : ℝ) / qR), max (aTilde x) (bTilde lam x)) +
        ∫ x in ((k₀ : ℝ) / qR)..((k₁ : ℝ) / qR), max (aTilde x) (bTilde lam x)) +
      ∫ x in ((k₁ : ℝ) / qR)..(1 / lam), max (aTilde x) (bTilde lam x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint_sub lam ((k₀ : ℝ) / qR) le_rfl hlam_x₀)
      (hint_sub ((k₀ : ℝ) / qR) ((k₁ : ℝ) / qR) hlam_x₀ hx₀₁),
      intervalIntegral.integral_add_adjacent_intervals
        (hint_sub lam ((k₁ : ℝ) / qR) le_rfl (hlam_x₀.trans hx₀₁))
        (hint_sub ((k₁ : ℝ) / qR) (1 / lam) (hlam_x₀.trans hx₀₁) hx₁_inv)]
  have hleft_int :
      (∫ x in lam..((k₀ : ℝ) / qR), max (aTilde x) (bTilde lam x)) ≤ η + 1 / qR := by
    have hm := intervalIntegral.integral_mono_on hlam_x₀
      (hint_sub lam ((k₀ : ℝ) / qR) le_rfl hlam_x₀)
      intervalIntegrable_const fun x hx ↦ hg₀_le1 x hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
    have hx₀_lt : (k₀ : ℝ) / qR ≤ lam + η + 1 / qR := by
      rw [div_le_iff₀ hq_pos]
      have : (lam + η + 1 / qR) * qR = (lam + η) * qR + 1 := by field_simp [hq_pos.ne']
      linarith
    linarith
  have hright_int :
      (∫ x in ((k₁ : ℝ) / qR)..(1 / lam), max (aTilde x) (bTilde lam x)) ≤ η + 1 / qR := by
    have hm := intervalIntegral.integral_mono_on hx₁_inv
      (hint_sub ((k₁ : ℝ) / qR) (1 / lam) (hlam_x₀.trans hx₀₁) hx₁_inv)
      intervalIntegrable_const fun x hx ↦ hg₀_le1 x (hlam_x₀.trans (hx₀₁.trans hx.1))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
    have hx₁_gt : 1 / lam - η - 1 / qR ≤ (k₁ : ℝ) / qR := by
      rw [le_div_iff₀ hq_pos]
      have : (1 / lam - η - 1 / qR) * qR = (1 / lam - η) * qR - 1 := by field_simp [hq_pos.ne']
      linarith
    linarith
  have hmid_int :
      (∫ x in ((k₀ : ℝ) / qR)..((k₁ : ℝ) / qR), max (aTilde x) (bTilde lam x)) ≤
      (1 / qR) * ∑ k ∈ Finset.Ico k₀ k₁,
        max (aTilde ((k : ℝ) / qR)) (bTilde lamR ((k : ℝ) / qR)) + L * ε₁ := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ ↦ (k : ℝ) / qR) hk₀₁ fun k hk ↦ by
        have h1 : lam ≤ (k : ℝ) / qR := hlam_x₀.trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk.1) hq_pos.le)
        have h2 : (k : ℝ) / qR ≤ ((k + 1 : ℕ) : ℝ) / qR :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr k.le_succ) hq_pos.le
        exact hint_sub _ _ h1 h2
    rw [← hadj]
    have hpiece : ∀ k ∈ Finset.Ico k₀ k₁,
        (∫ x in ((k : ℝ) / qR)..(((k + 1 : ℕ) : ℝ) / qR), max (aTilde x) (bTilde lam x)) ≤
          (1 / qR) * (max (aTilde ((k : ℝ) / qR)) (bTilde lamR ((k : ℝ) / qR)) + ε₁) := by
      intro k hk
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
      have hlo_x : lam + η ≤ (k : ℝ) / qR :=
        hx₀_ge.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_lo) hq_pos.le)
      have hhi_x : ((k + 1 : ℕ) : ℝ) / qR ≤ 1 / lam - η :=
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_hi) hq_pos.le).trans hx₁_le
      have hstep_le : (k : ℝ) / qR ≤ ((k + 1 : ℕ) : ℝ) / qR :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr k.le_succ) hq_pos.le
      have hlen : ((k + 1 : ℕ) : ℝ) / qR - (k : ℝ) / qR = 1 / qR := by
        push_cast; field_simp [hq_pos.ne']; ring
      have hm := intervalIntegral.integral_mono_on hstep_le
        (hint_sub _ _ (by linarith) hstep_le)
        intervalIntegrable_const fun x hx ↦
          hmod ⟨by linarith, by linarith⟩ ⟨hlo_x.trans hx.1, hx.2.trans (by linarith)⟩
            hlr_box ⟨hlo_x, hstep_le.trans (by linarith)⟩ hlr_dist
            (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hm
      exact hm
    have hsum_le := Finset.sum_le_sum hpiece
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_add] at hsum_le
    have hk_diff : ((k₁ - k₀ : ℕ) : ℝ) / qR ≤ L := by
      rw [Nat.cast_sub hk₀₁, sub_div]
      linarith
    have hlen_L : (1 / qR) * (((k₁ - k₀ : ℕ) : ℝ) * ε₁) ≤ L * ε₁ := by
      rw [show (1 / qR) * (((k₁ - k₀ : ℕ) : ℝ) * ε₁) = (((k₁ - k₀ : ℕ) : ℝ) / qR) * ε₁ by ring]
      exact mul_le_mul_of_nonneg_right hk_diff hε₁_pos.le
    linarith
  linarith [show 2 / qR = 1 / qR + 1 / qR by ring]

private lemma cTilde_sub_le_block_sum_of_bounds
    {lam ε' L η ε₁ δ qR uR Rsum : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1)
    (hε' : 0 < ε') (hL_pos : 0 < L) (hη_pos : 0 < η) (hδ_pos : 0 < δ)
    (hη_ε : η ≤ ε' / 16) (hδ_48 : δ ≤ ε' / 48) (hδ_32L : δ ≤ ε' / (32 * (L + 1)))
    (hε₁_def : ε₁ = ε' / (16 * (L + 1)))
    (hinv_ε : 1 / qR ≤ ε' / 32)
    (hq_pos : 0 < qR)
    (huR_nn : 0 ≤ uR) (huR_le1 : uR ≤ 1)
    (hlam_sub_uR : lam - uR ≤ 2 * δ)
    (hRsum_nn : 0 ≤ Rsum) (hRsum_le_L : Rsum ≤ L)
    (hint_le : (∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)) ≤
      Rsum + (2 * η + 2 / qR + L * ε₁)) :
    lam ^ 3 + lam * (∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)) - ε' ≤
      uR ^ 3 - 2 / qR + uR * Rsum := by
  have hcube_diff : lam ^ 3 - uR ^ 3 ≤ 6 * δ := by
    by_cases hlu : lam ≤ uR
    · linarith [pow_le_pow_left₀ h0.le hlu 3]
    · have hid : lam ^ 3 - uR ^ 3 = (lam - uR) * (lam ^ 2 + lam * uR + uR ^ 2) := by ring
      have h1' : lam ^ 2 ≤ 1 := pow_le_one₀ h0.le h1.le
      have h2' : lam * uR ≤ 1 := (mul_le_mul h1.le huR_le1 huR_nn zero_le_one).trans_eq (one_mul 1)
      have h3' : uR ^ 2 ≤ 1 := pow_le_one₀ huR_nn huR_le1
      have hsq3 : lam ^ 2 + lam * uR + uR ^ 2 ≤ 3 := by linarith
      have hc_nn : 0 ≤ lam ^ 2 + lam * uR + uR ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg h0.le huR_nn)) (sq_nonneg _)
      have hm := mul_le_mul hlam_sub_uR hsq3 hc_nn (mul_nonneg zero_le_two hδ_pos.le)
      linarith
  have hmul_diff : lam * Rsum - uR * Rsum ≤ 2 * δ * L := by
    by_cases hlu : lam ≤ uR
    · have := mul_le_mul_of_nonneg_right hlu hRsum_nn
      linarith [mul_nonneg (mul_nonneg zero_le_two hδ_pos.le) hL_pos.le]
    · have hm := mul_le_mul hlam_sub_uR hRsum_le_L hRsum_nn (mul_nonneg zero_le_two hδ_pos.le)
      linarith
  have hint_tot : lam * (∫ x in lam..(1 / lam), max (aTilde x) (bTilde lam x)) ≤
      lam * Rsum + lam * (2 * η + 2 / qR + L * ε₁) := by
    have hm := mul_le_mul_of_nonneg_left hint_le h0.le
    linarith
  have hLε1 : L * ε₁ ≤ ε' / 16 := by
    rw [hε₁_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
    have hm := mul_le_mul_of_nonneg_left (by linarith : L * 16 ≤ 16 * (L + 1)) hε'.le
    linarith [show L * ε' * 16 = ε' * (L * 16) by ring]
  have hlam_err : lam * (2 * η + 2 / qR + L * ε₁) ≤ 2 * η + 2 / qR + L * ε₁ := by
    have hle0 : 0 ≤ L * ε₁ := by rw [hε₁_def]; positivity
    have hnn_e : 0 ≤ 2 * η + 2 / qR + L * ε₁ :=
      add_nonneg (add_nonneg (by positivity) (by positivity)) hle0
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1.le hnn_e
  have h2δL : 2 * δ * L ≤ ε' / 16 := by
    have hm := mul_le_mul_of_nonneg_right hδ_32L hL_pos.le
    have hle_d : ε' / (32 * (L + 1)) * L ≤ ε' / 32 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
      have hm2 := mul_le_mul_of_nonneg_left (by linarith : L * 32 ≤ 32 * (L + 1)) hε'.le
      linarith [show ε' * L * 32 = ε' * (L * 32) by ring]
    linarith
  have h2q_err : 2 / qR ≤ ε' / 16 := by
    linarith [show 2 / qR = 2 * (1 / qR) by ring]
  linarith

private lemma excess_ge_cTilde_sub_eps_of_mem_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ Q₀ : ℕ, ∀ {F : Type*} [Field F] [Fintype F] {D : ℕ} {cF : Finset F[X]},
      Q₀ ≤ Fintype.card F →
      (∀ f ∈ cF, f ≠ 0) → (∀ f ∈ cF, f.natDegree ≤ D) →
      loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ) →
      |(maxCodimFourSunflower F D cF : ℝ) / (Fintype.card F : ℝ) - lam| < δ →
      cTilde lam - ε ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let L : ℝ := 1 / lam - lam
  have hL_pos : 0 < L := by
    dsimp [L]; rw [sub_pos, lt_div_iff₀ h0]; nlinarith
  let η : ℝ := min (min (lam / 4) ((1 - lam) / 4)) (min (L / 4) (ε' / 16))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by linarith))
    (lt_min (by positivity) (by positivity))
  have hη_lam : η ≤ lam / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_1lam : η ≤ (1 - lam) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_L : η ≤ L / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_ε : η ≤ ε' / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let ε₁ : ℝ := ε' / (16 * (L + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hmod⟩ := exists_box_modulus_max_aTilde_bTilde h0 hη_pos hη_1lam hε₁_pos
  let δ : ℝ := min (min (η / 4) (δ₁ / 2))
    (min (η * lam ^ 2 / 4) (min (ε' / 48) (ε' / (32 * (L + 1)))))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ_η4 : δ ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_δ1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_prod : δ ≤ η * lam ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_48 : δ ≤ ε' / 48 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_32L : δ ≤ ε' / (32 * (L + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ_pos, Nat.ceil (16 / δ) + 4, fun {F} _ _ {D cF} hQ hne hdeg hlt hnear ↦ ?_⟩
  rw [cTilde_of_mem_Ioo h0 h1]
  have hceil_le : Nat.ceil (16 / δ) ≤ Fintype.card F := by omega
  have hq_pos : (0 : ℝ) < Fintype.card F := card_field_pos_real F
  set q := Fintype.card F
  set qR : ℝ := (q : ℝ)
  set r := maxCodimFourSunflower F D cF
  have h16δ_le : 16 / δ ≤ qR := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
  have hδq_ge16 : 16 ≤ δ * qR := by
    have := mul_le_mul_of_nonneg_left h16δ_le hδ_pos.le
    have hid : δ * (16 / δ) = 16 := by field_simp [hδ_pos.ne']
    linarith
  have hinv_δ : 1 / qR ≤ δ / 16 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have hinv_ε : 1 / qR ≤ ε' / 32 := by linarith
  have hr_gt_lo : (lam - δ) * qR < (r : ℝ) :=
    (lt_div_iff₀ hq_pos).mp (by linarith [(abs_lt.mp hnear).1])
  have hr_lt_hi : (r : ℝ) < (lam + δ) * qR := by
    have := (abs_lt.mp hnear).2
    rwa [sub_lt_iff_lt_add', div_lt_iff₀ hq_pos] at this
  have hr2 : 2 ≤ r := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : 4 * δ ≤ lam - δ) hq_pos.le
    have hr_gt2 : (2 : ℝ) < (r : ℝ) := by
      linarith [show (4 * δ) * qR = 4 * (δ * qR) by ring]
    exact_mod_cast hr_gt2.le
  have hr_lt_q : r < q := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : lam + δ ≤ 1) hq_pos.le
    exact Nat.cast_lt.mp (by linarith : (r : ℝ) < qR)
  let a : ℝ := lam + η
  let b : ℝ := 1 / lam - η
  have hab : a < b := by dsimp [a, b, L] at hη_L ⊢; linarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := lt_trans ha_pos hab
  let k₀ : ℕ := Nat.ceil (a * qR)
  let k₁ : ℕ := Nat.floor (b * qR)
  have hk₀_ge_aq : a * qR ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hk₀_lt_aq1 : (k₀ : ℝ) < a * qR + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk₁_le_bq : (k₁ : ℝ) ≤ b * qR := Nat.floor_le (by positivity)
  have hk₁_gt_bq1 : b * qR - 1 < (k₁ : ℝ) := Nat.sub_one_lt_floor _
  have hr_le_k₀ : r ≤ k₀ := by
    have hm := mul_le_mul_of_nonneg_right (by dsimp [a]; linarith : lam + δ ≤ a) hq_pos.le
    exact_mod_cast (by linarith : (r : ℝ) < (k₀ : ℝ)).le
  have hk₀₁ : k₀ ≤ k₁ := by
    have hba : L / 2 ≤ b - a := by dsimp [a, b, L] at hη_L ⊢; linarith
    have hmL := mul_le_mul_of_nonneg_right (by linarith : δ ≤ L / 16) hq_pos.le
    have h1_L : 8 ≤ L * qR := by linarith [show (L / 16) * qR = (L * qR) / 16 by ring]
    have hm := mul_le_mul_of_nonneg_right hba hq_pos.le
    have hle_r : (k₀ : ℝ) ≤ (k₁ : ℝ) := by
      linarith [show (L / 2) * qR = (L * qR) / 2 by ring,
        show (b - a) * qR = b * qR - a * qR by ring]
    exact_mod_cast hle_r
  have hk₁_q2 : 1 + k₁ * (r - 1) ≤ q ^ 2 := by
    have hprod_b : b * (lam + δ) ≤ 1 - lam * η / 2 := by
      dsimp [b]
      have h1_eq : (1 / lam - η) * (lam + δ) = 1 - lam * η + δ / lam - η * δ := by
        field_simp [h0.ne']; ring
      have h2_eq : δ / lam ≤ lam * η / 4 := by
        rw [div_le_iff₀ h0]
        linarith [show lam * η / 4 * lam = η * lam ^ 2 / 4 by ring]
      linarith [mul_nonneg hη_pos.le hδ_pos.le, mul_nonneg h0.le hη_pos.le]
    have hδ_lη : δ ≤ lam * η / 4 := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le h0.le) hη_pos.le
      exact hδ_prod.trans (by
        linarith [show η * (lam * lam) = η * lam ^ 2 by ring,
          show η * (lam * 1) = lam * η by ring])
    have hlamη_q : 4 ≤ (lam * η) * qR := by
      have hm := mul_le_mul_of_nonneg_right hδ_lη hq_pos.le
      linarith [show (lam * η / 4) * qR = ((lam * η) * qR) / 4 by ring]
    have hprod_r : ((1 + k₁ * (r - 1) : ℕ) : ℝ) ≤ ((q ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_one, Nat.cast_pow]
      change 1 + (k₁ : ℝ) * ((r : ℝ) - 1) ≤ qR ^ 2
      have hrm1_nn : 0 ≤ (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      have hm1 := mul_le_mul hk₁_le_bq (by linarith : (r : ℝ) - 1 ≤ (lam + δ) * qR)
        hrm1_nn (by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hprod_b (sq_nonneg qR)
      have h2_le : 2 ≤ (lam * η / 2) * qR := by
        linarith [show (lam * η / 2) * qR = ((lam * η) * qR) / 2 by ring]
      have hm4 := mul_le_mul_of_nonneg_right h2_le hq_pos.le
      have hq_ge1 : 1 ≤ qR := Nat.one_le_cast.mpr (by have := two_le_card_field F; omega)
      linarith [show (b * qR) * ((lam + δ) * qR) = (b * (lam + δ)) * qR ^ 2 by ring,
        show ((lam * η / 2) * qR) * qR = (lam * η / 2) * qR ^ 2 by ring,
        show (1 - lam * η / 2) * qR ^ 2 = qR ^ 2 - (lam * η / 2) * qR ^ 2 by ring]
    exact Nat.cast_le.mp hprod_r
  have hblk := (excess_ge_block_sum_of_two_le_sunflower_lt hne hdeg hlt hr2 hr_lt_q
    hr_le_k₀ hk₀₁ hk₁_q2).2
  have hint_le := integral_max_aTilde_bTilde_le_riemann (L := L) (ε₁ := ε₁)
    (lamR := (r : ℝ) / qR) h0 h1 rfl hη_pos hε₁_pos hq_pos hmod
    ⟨by linarith [(abs_lt.mp hnear).1], by linarith [(abs_lt.mp hnear).2]⟩
    (by rw [abs_sub_comm]; linarith)
    (by linarith)
    hk₀₁ hk₀_ge_aq hk₀_lt_aq1.le hk₁_le_bq hk₁_gt_bq1.le
  set Rsum : ℝ := (1 / qR) * ∑ k ∈ Finset.Ico k₀ k₁,
    max (aTilde ((k : ℝ) / qR)) (bTilde ((r : ℝ) / qR) ((k : ℝ) / qR))
  have hRsum_nn : 0 ≤ Rsum := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
    (aTilde_nonneg (by positivity)).trans (le_max_left _ _))
  have hRsum_le_L : Rsum ≤ L := by
    have hterm1 : ∀ k ∈ Finset.Ico k₀ k₁,
        max (aTilde ((k : ℝ) / qR)) (bTilde ((r : ℝ) / qR) ((k : ℝ) / qR)) ≤ 1 := by
      intro k hk
      have hk_ge_r : r ≤ k := hr_le_k₀.trans (Finset.mem_Ico.mp hk).1
      exact max_le (aTilde_le_one (by positivity))
        (bTilde_le_one (by positivity) ((div_lt_one hq_pos).mpr (Nat.cast_lt.mpr hr_lt_q))
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_ge_r) hq_pos.le))
    have hs1 : ∑ k ∈ Finset.Ico k₀ k₁,
        max (aTilde ((k : ℝ) / qR)) (bTilde ((r : ℝ) / qR) ((k : ℝ) / qR)) ≤
          ((k₁ - k₀ : ℕ) : ℝ) := by
      calc _ ≤ ∑ _ ∈ Finset.Ico k₀ k₁, (1 : ℝ) := Finset.sum_le_sum hterm1
        _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hmul1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 1 / qR)
    have hk_diff : (1 / qR) * ((k₁ - k₀ : ℕ) : ℝ) ≤ L := by
      rw [one_div_mul_eq_div, Nat.cast_sub hk₀₁, sub_div, le_iff_lt_or_eq]
      left
      have hba_le : b - a < L := by dsimp [a, b, L]; linarith
      have hx₀ : a ≤ (k₀ : ℝ) / qR := (le_div_iff₀ hq_pos).mpr hk₀_ge_aq
      have hx₁ : (k₁ : ℝ) / qR ≤ b := (div_le_iff₀ hq_pos).mpr hk₁_le_bq
      linarith
    exact hmul1.trans hk_diff
  have huR_nn : 0 ≤ ((r : ℝ) - 1) / qR := div_nonneg (by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    linarith) hq_pos.le
  have huR_le1 : ((r : ℝ) - 1) / qR ≤ 1 := by
    rw [div_le_one hq_pos]
    linarith [(Nat.cast_lt (α := ℝ)).mpr hr_lt_q]
  have hlam_sub_uR : lam - ((r : ℝ) - 1) / qR ≤ 2 * δ := by
    rw [sub_div]; linarith [(abs_lt.mp hnear).1]
  have hlow := cTilde_sub_le_block_sum_of_bounds h0 h1 hε' hL_pos hη_pos hδ_pos
    hη_ε hδ_48 hδ_32L rfl hinv_ε hq_pos huR_nn huR_le1 hlam_sub_uR hRsum_nn hRsum_le_L hint_le
  have hblk_rew : (((r : ℝ) - 1) / qR) ^ 3 - 2 / qR + (((r : ℝ) - 1) / qR) * Rsum ≤
      ((cF.card : ℝ) - qR ^ 2) / qR := by
    have hu3 : (((r : ℝ) - 1) / qR) ^ 3 = ((r : ℝ) - 1) ^ 3 / qR ^ 3 := div_pow _ _ 3
    have hur : (((r : ℝ) - 1) / qR) * Rsum =
        ((r - 1 : ℕ) : ℝ) / qR ^ 2 * ∑ k ∈ Finset.Ico k₀ k₁,
          max (aTilde ((k : ℝ) / qR)) (bTilde ((r : ℝ) / qR) ((k : ℝ) / qR)) := by
      dsimp [Rsum]
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      ring
    rw [hu3, hur]
    exact hblk
  linarith

/-- Uniform neighborhood lower bound around $\lambda \in [0, 1]$: for every $\varepsilon > 0$,
there exist $\delta > 0$ and $Q_0 \in \mathbb{N}$ such that every $k = 2$ covering family
$\mathcal{F} \subseteq F[X]_{\le D}$ of nonzero polynomials over a finite field $F$ with
$|F| \ge Q_0$ and $\bigl|\frac{r}{|F|} - \lambda\bigr| < \delta$ satisfies
$$\frac{|\mathcal{F}| - |F|^2}{|F|} \ge \widetilde{\mathcal{C}}(\lambda) - \varepsilon.$$ -/
theorem excess_ge_cTilde_sub_eps_of_ratio_near {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ Q₀ : ℕ, ∀ {F : Type*} [Field F] [Fintype F] {D : ℕ} {cF : Finset F[X]},
      Q₀ ≤ Fintype.card F →
      (∀ f ∈ cF, f ≠ 0) → (∀ f ∈ cF, f.natDegree ≤ D) →
      loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ) →
      |(maxCodimFourSunflower F D cF : ℝ) / (Fintype.card F : ℝ) - lam| < δ →
      cTilde lam - ε ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  rcases eq_or_lt_of_le hlam0 with rfl | h0
  · exact excess_ge_cTilde_sub_eps_at_zero hε
  · rcases eq_or_lt_of_le hlam1 with rfl | h1
    · exact excess_ge_cTilde_sub_eps_at_one hε
    · exact excess_ge_cTilde_sub_eps_of_mem_Ioo h0 h1 hε

end ParametricNeighborhoodBound

/-! ### Asymptotic covering loss (`c ≥ cTilde λ`) and variational lower bound (`liminf ≥ c2Tilde`)
-/

section MainTheorems

/-- Asymptotic covering loss for $k = 2$ covering families: along any nontrivial filter $l$ on an
index type $\iota$ with $|F_n| \to \infty$ and $k = 2$ covering families
$\mathcal{F}_n \subseteq F_n[X]_{\le D_n}$ satisfying
$\frac{|\mathcal{F}_n| - |F_n|^2}{|F_n|} \to c$ and $\frac{r_n}{|F_n|} \to \lambda \in [0, 1]$,
one has $c \ge \widetilde{\mathcal{C}}(\lambda)$. -/
theorem asymptotic_excess_ge_cTilde {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Type*} [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    {D : ι → ℕ} {cF : ∀ n, Finset (F n)[X]} {c lam : ℝ}
    (hq_top : Filter.Tendsto (fun n ↦ Fintype.card (F n)) l Filter.atTop)
    (hne : ∀ n, ∀ f ∈ cF n, f ≠ 0)
    (hdeg : ∀ n, ∀ f ∈ cF n, f.natDegree ≤ D n)
    (hlt : ∀ n, loneliness (F n) (cF n) < (Fintype.card (F n) : ℝ) ^ (-2 : ℤ))
    (hc : Filter.Tendsto
      (fun n ↦ (((cF n).card : ℝ) - (Fintype.card (F n) : ℝ) ^ 2) / (Fintype.card (F n) : ℝ))
      l (nhds c))
    (hlam : Filter.Tendsto
      (fun n ↦ (maxCodimFourSunflower (F n) (D n) (cF n) : ℝ) / (Fintype.card (F n) : ℝ))
      l (nhds lam))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    cTilde lam ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, Q₀, hbd⟩ := excess_ge_cTilde_sub_eps_of_ratio_near hlam0 hlam1 hε
  have hev_Q : ∀ᶠ n in l, Q₀ ≤ Fintype.card (F n) :=
    hq_top.eventually (Filter.eventually_ge_atTop Q₀)
  have hev_near : ∀ᶠ n in l,
      |(maxCodimFourSunflower (F n) (D n) (cF n) : ℝ) / (Fintype.card (F n) : ℝ) - lam| < δ := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hlam δ hδ
  have hev_ge : ∀ᶠ n in l,
      cTilde lam - ε ≤
        (((cF n).card : ℝ) - (Fintype.card (F n) : ℝ) ^ 2) / (Fintype.card (F n) : ℝ) :=
    (hev_Q.and hev_near).mono fun n ⟨hQn, hnn⟩ ↦ hbd hQn (hne n) (hdeg n) (hlt n) hnn
  have hle : cTilde lam - ε ≤ c := ge_of_tendsto hc hev_ge
  linarith

/-- Quantitative prime-power form of the $k = 2$ variational lower bound: for every
$\varepsilon > 0$, there exists $q_0 \in \mathbb{N}$ such that every prime power $q \ge q_0$
satisfies $\frac{C_2(q) - q^2}{q} \ge \widetilde{c}_2 - \varepsilon$. -/
theorem minCoveringSize_two_sub_sq_div_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ {q : ℕ}, IsPrimePow q → q₀ ≤ q →
      c2Tilde - ε ≤ ((minCoveringSize 2 q : ℝ) - (q : ℝ) ^ 2) / (q : ℝ) := by
  classical
  have hchoice : ∀ x : Set.Icc (0 : ℝ) 1, ∃ δ > (0 : ℝ), ∃ Q₀ : ℕ,
      ∀ {F : Type} [Field F] [Fintype F] {D : ℕ} {cF : Finset F[X]},
        Q₀ ≤ Fintype.card F →
        (∀ f ∈ cF, f ≠ 0) → (∀ f ∈ cF, f.natDegree ≤ D) →
        loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ) →
        |(maxCodimFourSunflower F D cF : ℝ) / (Fintype.card F : ℝ) - x.1| < δ →
        cTilde x.1 - ε ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) :=
    fun x ↦ excess_ge_cTilde_sub_eps_of_ratio_near.{0} x.2.1 x.2.2 hε
  let δfn : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ (hchoice x).choose
  let Qfn : Set.Icc (0 : ℝ) 1 → ℕ := fun x ↦ (hchoice x).choose_spec.2.choose
  have hδfn : ∀ x, 0 < δfn x := fun x ↦ (hchoice x).choose_spec.1
  have hQfn : ∀ (x : Set.Icc (0 : ℝ) 1) {F : Type} [Field F] [Fintype F] {D : ℕ}
      {cF : Finset F[X]},
      Qfn x ≤ Fintype.card F →
      (∀ f ∈ cF, f ≠ 0) → (∀ f ∈ cF, f.natDegree ≤ D) →
      loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ) →
      |(maxCodimFourSunflower F D cF : ℝ) / (Fintype.card F : ℝ) - x.1| < δfn x →
      cTilde x.1 - ε ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) :=
    fun x ↦ (hchoice x).choose_spec.2.choose_spec
  obtain ⟨pts, hcover⟩ := isCompact_Icc.elim_nhds_subcover'
    (fun x hx ↦ Metric.ball x (δfn ⟨x, hx⟩))
    (fun x hx ↦ Metric.ball_mem_nhds x (hδfn ⟨x, hx⟩))
  let q₀ : ℕ := pts.sup Qfn
  refine ⟨q₀, fun {q} hq hq₀ ↦ ?_⟩
  let p := hq.choose
  let e := hq.choose_spec.choose
  obtain ⟨hp, he, hpow⟩ := hq.choose_spec.choose_spec
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  have hcard : Fintype.card (GaloisField p e) = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e he.ne', hpow]
  rw [← hcard, ← coveringMinCard_eq_minCoveringSize (GaloisField p e) 2]
  obtain ⟨cF, hne, hlt, hcard_eq⟩ :=
    exists_finset_loneliness_lt_and_card_eq_coveringMinCard (GaloisField p e) 2
  let D : ℕ := cF.sup Polynomial.natDegree
  have hdeg : ∀ f ∈ cF, f.natDegree ≤ D :=
    fun f hf ↦ Finset.le_sup (f := Polynomial.natDegree) hf
  rw [← hcard_eq]
  let qF := Fintype.card (GaloisField p e)
  let r := maxCodimFourSunflower (GaloisField p e) D cF
  have hq_pos : (0 : ℝ) < qF := card_field_pos_real (GaloisField p e)
  have hq₀' : q₀ ≤ qF := hq₀.trans_eq hcard.symm
  by_cases hr_big : qF + 1 ≤ r
  · have hge := card_ge_sq_add_of_q_add_one_le_sunflower hne hdeg hlt hr_big
    have hge_r : (qF : ℝ) ^ 2 + (qF : ℝ) ≤ (cF.card : ℝ) := by exact_mod_cast hge
    have h1 : (1 : ℝ) ≤ ((cF.card : ℝ) - (qF : ℝ) ^ 2) / (qF : ℝ) := by
      rw [le_div_iff₀ hq_pos]; linarith
    have hc2_le1 : c2Tilde ≤ 1 := cTilde_one ▸ c2Tilde_le_cTilde zero_le_one le_rfl
    linarith
  · push Not at hr_big
    have hr_le : r ≤ qF := by omega
    let ratio : ℝ := (r : ℝ) / (qF : ℝ)
    have hratio_Icc : ratio ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hq_pos).mpr (by exact_mod_cast hr_le)⟩
    obtain ⟨pt, hpt_mem, hpt_ball⟩ := Set.mem_iUnion₂.mp (hcover hratio_Icc)
    simp only [Metric.mem_ball, Real.dist_eq] at hpt_ball
    have hQ_le : Qfn pt ≤ qF := (Finset.le_sup hpt_mem).trans hq₀'
    have hex := hQfn pt hQ_le hne hdeg hlt hpt_ball
    have hc2_le : c2Tilde ≤ cTilde pt.1 := c2Tilde_le_cTilde pt.2.1 pt.2.2
    linarith

/-- Uniform finite-field lower bound on $k = 2$ covering families: for every $\varepsilon > 0$,
there exists $q_0 \in \mathbb{N}$ such that every finite field $F$ with $|F| \ge q_0$ satisfies
$\frac{C_2(|F|) - |F|^2}{|F|} \ge \widetilde{c}_2 - \varepsilon$. -/
theorem coveringMinCard_two_sub_sq_div_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ {F : Type*} [Field F] [Fintype F],
      q₀ ≤ Fintype.card F →
      c2Tilde - ε ≤
        ((coveringMinCard F 2 : ℝ) - (Fintype.card F : ℝ) ^ 2) / (Fintype.card F : ℝ) := by
  obtain ⟨q₀, hbd⟩ := minCoveringSize_two_sub_sq_div_eventually_ge hε
  refine ⟨q₀, fun {F} _ _ hq₀ ↦ ?_⟩
  rw [coveringMinCard_eq_minCoveringSize]
  exact hbd (FiniteField.isPrimePow_card F) hq₀

/-- Variational lower bound on the normalized $k = 2$ covering excess: as $q \to \infty$ through
prime powers,
$$\liminf_{q \to \infty} \frac{C_2(q) - q^2}{q} \ge \widetilde{c}_2.$$ -/
theorem c2Tilde_le_liminf_minCoveringSize_two :
    c2Tilde ≤ Filter.liminf
      (fun q : ℕ ↦ ((minCoveringSize 2 q : ℝ) - (q : ℝ) ^ 2) / (q : ℝ))
      (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}) := by
  let l : Filter ℕ := Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}
  let u : ℕ → ℝ := fun q ↦ ((minCoveringSize 2 q : ℝ) - (q : ℝ) ^ 2) / (q : ℝ)
  have hl_ne : l.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
    refine ⟨2 ^ (N + 1), hN _ ((Nat.le_succ N).trans Nat.lt_two_pow_self.le), ?_⟩
    exact ⟨2, N + 1, Nat.prime_two.prime, Nat.succ_pos N, rfl⟩
  have hu_ge0 : ∀ᶠ q in l, 0 ≤ u q := by
    refine Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
    have hlow := (minCoveringSize_bounds (by decide : 1 ≤ 2) hq).1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    dsimp [u]
    refine div_nonneg ?_ hq_pos.le
    have hr : (q : ℝ) ^ 2 + 1 ≤ (minCoveringSize 2 q : ℝ) := by exact_mod_cast hlow
    linarith
  have hu_le2 : ∀ᶠ q in l, u q ≤ 2 := by
    refine Filter.eventually_inf_principal.mpr
      ((Filter.eventually_ge_atTop 1).mono fun q hq1 hq ↦ ?_)
    have hhigh := (minCoveringSize_bounds (by decide : 1 ≤ 2) hq).2
    rw [projectiveThreshold_succ, projectiveThreshold_succ, projectiveThreshold_zero, pow_one]
      at hhigh
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hq1_r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    dsimp [u]
    rw [div_le_iff₀ hq_pos]
    have hr : (minCoveringSize 2 q : ℝ) ≤ 1 + (q : ℝ) + (q : ℝ) ^ 2 := by exact_mod_cast hhigh
    linarith
  have hbdd : l.IsBoundedUnder (· ≥ ·) u := ⟨0, by simpa [Filter.eventually_map] using hu_ge0⟩
  have hcobdd : l.IsCoboundedUnder (· ≥ ·) u := ⟨2, fun c hc ↦ by
    have hc' : ∀ᶠ q in l, c ≤ u q := by simpa using hc
    obtain ⟨q, hcq, hq2⟩ := (hc'.and hu_le2).exists
    exact hcq.trans hq2⟩
  rw [Filter.le_liminf_iff hcobdd hbdd]
  intro y hy
  let ε : ℝ := (c2Tilde - y) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨q₀, hbd⟩ := minCoveringSize_two_sub_sq_div_eventually_ge hε
  refine Filter.eventually_inf_principal.mpr
    ((Filter.eventually_ge_atTop q₀).mono fun q hq₀ hq ↦ ?_)
  have hge := hbd hq hq₀
  dsimp [u, ε] at hge ⊢
  linarith

/-- Combined rigorous $k = 2$ variational lower bound: $\widetilde{c}_2 > 0.5278$ and
$\liminf_{q \to \infty} \frac{C_2(q) - q^2}{q} \ge \widetilde{c}_2$ over prime powers $q$. -/
theorem c2Tilde_gt_05278_and_liminf :
    (5278 : ℝ) / 10000 < c2Tilde ∧
    c2Tilde ≤ Filter.liminf
      (fun q : ℕ ↦ ((minCoveringSize 2 q : ℝ) - (q : ℝ) ^ 2) / (q : ℝ))
      (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}) :=
  ⟨c2Tilde_gt, c2Tilde_le_liminf_minCoveringSize_two⟩

/-- Concrete intended-domain non-vacuity witness: there exist $q_0 \in \mathbb{N}$ and arbitrarily
large prime powers $q \ge q_0$ satisfying $\frac{C_2(q) - q^2}{q} > 0.5278$. -/
theorem nonvacuity_second_case :
    ∃ q₀ : ℕ, ∃ q : ℕ, IsPrimePow q ∧ q₀ ≤ q ∧
      (5278 : ℝ) / 10000 < ((minCoveringSize 2 q : ℝ) - (q : ℝ) ^ 2) / (q : ℝ) := by
  let ε : ℝ := (c2Tilde - 5278 / 10000) / 2
  have hε : 0 < ε := by have := c2Tilde_gt; dsimp [ε]; linarith
  obtain ⟨q₀, hbd⟩ := minCoveringSize_two_sub_sq_div_eventually_ge hε
  let q : ℕ := 2 ^ (q₀ + 1)
  have hq_pp : IsPrimePow q := ⟨2, q₀ + 1, Nat.prime_two.prime, Nat.succ_pos q₀, rfl⟩
  have hq_ge : q₀ ≤ q := (Nat.le_succ q₀).trans Nat.lt_two_pow_self.le
  have hge := hbd hq_pp hq_ge
  refine ⟨q₀, q, hq_pp, hq_ge, ?_⟩
  have hc2 := c2Tilde_gt
  dsimp [ε] at hge
  linarith

end MainTheorems

end Papers.arxiv_2608_18818
