module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28837.ConductorBounds
public import Papers.arxiv_2610_28837.GapAnalysis

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Majorant Order Comparisons, Explicit Bounds, and Dominant Singleton Asymptotics

This module establishes the exact vanishing characterization and two-sided power-of-$q$ comparison
$\frac{1}{2d} q^{m - \beta_r} \le B_r \le 2 q^{m - \beta_r}$ for the uniform conductor bounds
$B_r$, proves that unsupported cycle patterns contribute zero to the cycle-partition expansion of
$C_c(n)$, derives both the explicit upper bound
$\mathcal{M}_n(q) \le m(n+1)n!(4g)^n q^{-\gamma}$ and the matching lower bound on the relative
error majorant $\mathcal{M}_n(q)$, concludes the uniform asymptotic order
$\mathcal{M}_n(q) \asymp_{m,d,n} q^{-\gamma}$, and proves the dominant conductor-one singleton
asymptotic formula $\frac{(q - 1) B_1^n}{n! \binom{N}{n}} = (g - 1)^n q^{1 - n/2}
(1 + O_{m,d,n}(q^{-1/2}))$ when $g > 1$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28837.conductorBound_eq_zero_iff_conductorExponent_eq_top`:
  exact equivalence $B_r = 0 \iff \beta_r = +\infty$.
- `Papers.arxiv_2610_28837.conductorBound_bounds`:
  uniform two-sided comparison $\frac{1}{2d} q^{m - \beta_r} \le B_r \le 2 q^{m - \beta_r}$.
- `Papers.arxiv_2610_28837.prod_conductorBound_eq_zero_of_not_supported`:
  vanishing of unsupported cycle-partition products.
- `Papers.arxiv_2610_28837.errorMajorant_le_explicit`,
  `Papers.arxiv_2610_28837.errorMajorant_ge_lower`,
  `Papers.arxiv_2610_28837.errorMajorant_asymp`:
  explicit upper and lower bounds and uniform order $\mathcal{M}_n(q) \asymp q^{-\gamma}$.
- `Papers.arxiv_2610_28837.conductor_one_singleton_asymp`:
  uniform dominant conductor-one singleton asymptotics for $g > 1$.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
- Section 7 (`\eqref{eq:Bcompare}`, supported patterns):
  `conductorBound_eq_zero_iff_conductorExponent_eq_top`, `conductorBound_bounds`,
  `prod_conductorBound_eq_zero_of_not_supported`.
- Proposition 5 (, `\eqref{eq:asympmajorant}`):
  `errorMajorant_ge_lower`, `errorMajorant_asymp`.
- Remark 6:
  `conductor_one_singleton_asymp`.
- Section 8 (Theorem 7 , `\eqref{eq:explicit}`):
  `errorMajorant_le_explicit`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open scoped Papers.arxiv_2610_28837

namespace Papers.arxiv_2610_28837

/-! ### 1. Vanishing characterization and two-sided comparison of $B_r$ -/

private lemma two_le_prime_pow_real {p f : ℕ} [hp : Fact p.Prime] (hf : 1 ≤ f) :
    (2 : ℝ) ≤ (p ^ f : ℝ) := by
  exact_mod_cast le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)

private lemma fullLayerSum_eq_mul_ceil {p m f d r : ℕ} (hd : 1 ≤ d) :
    fullLayerSum p m f d r = fullLayerSum p m f d (((r + d - 1) / d) * d) := by
  have hceil : (((r + d - 1) / d) * d + d - 1) / d = (r + d - 1) / d := by
    rw [show ((r + d - 1) / d) * d + d - 1 = (d - 1) + ((r + d - 1) / d) * d by omega,
      Nat.add_mul_div_right _ _ (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d),
      zero_add]
  rw [fullLayerSum_def, fullLayerSum_def, fullLayerSumNat_def, fullLayerSumNat_def, hceil]

/-- Exact vanishing criterion for the uniform conductor bound:
$B_r = 0$ if and only if $\beta_r = +\infty$. -/
theorem conductorBound_eq_zero_iff_conductorExponent_eq_top {p m f d r : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) :
    conductorBound p m f d r = 0 ↔ conductorExponent p m f d r = ⊤ := by
  rw [conductorExponent_eq_top_iff]
  by_cases hr0 : r = 0
  · subst hr0
    simp [(Nat.cast_pos.mpr (one_le_numPowerValues hm d) : (0 : ℝ) < _).ne']
  · rw [conductorBound_of_pos (Nat.pos_of_ne_zero hr0)]
    have hA_nn : 0 ≤ fullLayerSum p m f d r := by rw [fullLayerSum_def]; exact Nat.cast_nonneg _
    by_cases hdvd : d ∣ (r - 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
      have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith [two_le_prime_pow_real (p := p) hf]
      have hpos : 0 < fullLayerSum p m f d r +
          ((p ^ f : ℝ) ^ (m - r)) * fieldSubgroupBound p f d :=
        add_pos_of_nonneg_of_pos hA_nn (mul_pos (pow_pos hq_pos _) (fieldSubgroupBound_pos hd))
      simp [hpos.ne', hdvd]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim, add_zero, fullLayerSum_def,
        Nat.cast_eq_zero, fullLayerSumNat_def, mul_eq_zero]
      have hq_ge : 2 ≤ p ^ f := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
      have hdiv_pos : 0 < (p ^ f - 1) / subgroupIndex p f d :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (subgroupIndex_dvd_sub_one p f d))
          (subgroupIndex_pos hd)
      have hsum_iff :
          (∑ j ∈ Finset.Icc ((r + d - 1) / d) (maxLayerIndex m d),
            (p ^ f) ^ (m - j * d - 1) = 0) ↔ maxLayerIndex m d < (r + d - 1) / d := by
        rw [Finset.sum_eq_zero_iff]
        refine ⟨fun hall ↦ ?_, fun hlt j hj ↦ by rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; omega⟩
        by_contra hle; push Not at hle
        exact (pow_pos (by omega : 0 < p ^ f) _).ne' (hall _ (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩))
      simp [hr0, hdvd, hdiv_pos.ne', hsum_iff]

/-- Uniform two-sided comparison of every finite uniform conductor bound $B_r$ with
$q^{m - \beta_r}$: $\frac{1}{2d} q^{m - \beta_r} \le B_r \le 2 q^{m - \beta_r}$. -/
theorem conductorBound_bounds {p m f d r : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hrm : r ≤ m) {β : ℝ}
    (hβ : conductorExponent p m f d r = (β : WithTop ℝ)) :
    (1 / (2 * (d : ℝ))) * (p ^ f : ℝ) ^ ((m : ℝ) - β) ≤ conductorBound p m f d r ∧
      conductorBound p m f d r ≤ 2 * (p ^ f : ℝ) ^ ((m : ℝ) - β) := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := two_le_prime_pow_real hf
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hg_ge : (1 : ℝ) ≤ (subgroupIndex p f d : ℝ) := by
    exact_mod_cast subgroupIndex_pos (p := p) (f := f) (by omega : 1 ≤ d)
  have hg_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) := by linarith
  have hg_le : (subgroupIndex p f d : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast subgroupIndex_le (p := p) (f := f) (by omega : 1 ≤ d)
  have hA_nn : 0 ≤ fullLayerSum p m f d r := by rw [fullLayerSum_def]; exact Nat.cast_nonneg _
  rw [conductorExponent_def] at hβ
  split_ifs at hβ with hr0 hdvd hg haJ
  · have hβ0 : β = 0 := by simpa using (WithTop.coe_injective hβ).symm
    subst hr0; subst hβ0
    rw [conductorBound_zero, sub_zero, Real.rpow_natCast]
    refine ⟨?_, ?_⟩
    · calc
        (1 / (2 * (d : ℝ))) * (p ^ f : ℝ) ^ m = ((p ^ f : ℝ) ^ m) / (2 * (d : ℝ)) := by ring
        _ ≤ ((p ^ f : ℝ) ^ m) / (2 * (subgroupIndex p f d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ ≤ (numPowerValues p m f d : ℝ) := numPowerValues_ge hm hf hd hpd
    · calc
        (numPowerValues p m f d : ℝ) ≤ ((p ^ f : ℝ) ^ m) / (subgroupIndex p f d : ℝ) :=
          numPowerValues_le hm hf hd hpd
        _ ≤ (p ^ f : ℝ) ^ m := div_le_self (by positivity) hg_ge
        _ ≤ 2 * (p ^ f : ℝ) ^ m := by linarith [pow_nonneg hq_pos.le m]
  · have hrexp : (m : ℝ) - β = ((m - r : ℝ) + (1 : ℝ) / 2) := by
      rw [← WithTop.coe_injective hβ]; ring
    have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hrpow_eq : (p ^ f : ℝ) ^ ((m : ℝ) - β) =
        ((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ) := by
      rw [hrexp, Real.rpow_add hq_pos, ← Nat.cast_sub hrm, Real.rpow_natCast, Real.sqrt_eq_rpow]
    refine ⟨?_, by rw [hrexp]; exact conductorBound_le_rpow hm hf hd hrpos hrm⟩
    have hg2 : (2 : ℝ) ≤ (subgroupIndex p f d : ℝ) := by exact_mod_cast hg
    have hK_ge : (1 / (2 * (d : ℝ))) * Real.sqrt (p ^ f : ℝ) ≤ fieldSubgroupBound p f d := by
      have hhalf : (1 / (2 * (d : ℝ))) ≤
          ((subgroupIndex p f d : ℝ) - 1) / (subgroupIndex p f d : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hg_pos]; nlinarith
      calc
        (1 / (2 * (d : ℝ))) * Real.sqrt (p ^ f : ℝ)
            ≤ (((subgroupIndex p f d : ℝ) - 1) / (subgroupIndex p f d : ℝ)) *
                Real.sqrt (p ^ f : ℝ) := mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg _)
        _ ≤ fieldSubgroupBound p f d := by
          rw [fieldSubgroupBound_def, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hg_pos.le
    rw [conductorBound_of_pos hrpos, ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim, hrpow_eq]
    have hmul := mul_le_mul_of_nonneg_left hK_ge (pow_nonneg hq_pos.le (m - r))
    linarith [show (1 / (2 * (d : ℝ))) * (((p ^ f : ℝ) ^ (m - r)) * Real.sqrt (p ^ f : ℝ)) =
      ((p ^ f : ℝ) ^ (m - r)) * ((1 / (2 * (d : ℝ))) * Real.sqrt (p ^ f : ℝ)) by ring]
  · have hg1 : subgroupIndex p f d = 1 := by
      have := subgroupIndex_pos (p := p) (f := f) (by omega : 1 ≤ d); omega
    have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    rw [show (p ^ f : ℝ) ^ ((m : ℝ) - β) = (p ^ f : ℝ) ^ (m - r) by
      rw [← WithTop.coe_injective hβ, ← Nat.cast_sub hrm, Real.rpow_natCast]]
    refine ⟨?_, conductorBound_le_of_subgroupIndex_eq_one hm hf hd hrpos hg1⟩
    rw [conductorBound_of_pos hrpos, ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim,
      fieldSubgroupBound_of_subgroupIndex_eq_one hg1, mul_one]
    have h12d : (1 / (2 * (d : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hle : (1 / (2 * (d : ℝ))) * (p ^ f : ℝ) ^ (m - r) ≤ (p ^ f : ℝ) ^ (m - r) := by
      simpa using mul_le_mul_of_nonneg_right h12d (pow_nonneg hq_pos.le (m - r))
    linarith
  · let a := (r + d - 1) / d
    have had_lt : a * d < m := mul_lt_length_of_le_maxLayerIndex hm (by omega) haJ
    have hda_le : d * a ≤ m := by rw [mul_comm]; omega
    rw [show (p ^ f : ℝ) ^ ((m : ℝ) - β) = (p ^ f : ℝ) ^ (m - a * d) by
        rw [← WithTop.coe_injective hβ, ← Nat.cast_sub hda_le, Real.rpow_natCast, mul_comm d a],
      conductorBound_of_pos (Nat.pos_of_ne_zero hr0),
      ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim, add_zero]
    refine ⟨?_, ?_⟩
    · have hnat_ge : ((p ^ f - 1) / subgroupIndex p f d) * (p ^ f) ^ (m - a * d - 1) ≤
          fullLayerSumNat p m f d r := by
        rw [fullLayerSumNat_def]
        exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun j ↦ (p ^ f) ^ (m - j * d - 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, haJ⟩))
      have hcast_div : (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℝ) =
          ((p ^ f : ℝ) - 1) / (subgroupIndex p f d : ℝ) := by
        rw [Nat.cast_div (subgroupIndex_dvd_sub_one p f d) hg_pos.ne',
          Nat.cast_sub (by exact_mod_cast le_trans (by norm_num : (1 : ℝ) ≤ 2) hq_ge),
          Nat.cast_pow, Nat.cast_one]
      have hreal_ge : (((p ^ f : ℝ) - 1) / (subgroupIndex p f d : ℝ)) *
          (p ^ f : ℝ) ^ (m - a * d - 1) ≤ fullLayerSum p m f d r := by
        rw [fullLayerSum_def, ← hcast_div]; exact_mod_cast hnat_ge
      have hpow_split : (p ^ f : ℝ) ^ (m - a * d) =
          (p ^ f : ℝ) * (p ^ f : ℝ) ^ (m - a * d - 1) := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - a * d by omega)
        rw [ht, Nat.add_sub_cancel_left, add_comm 1 t, pow_succ']
      have hcoef : (1 / (2 * (d : ℝ))) * (p ^ f : ℝ) ≤
          ((p ^ f : ℝ) - 1) / (subgroupIndex p f d : ℝ) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hg_pos]; nlinarith
      calc
        (1 / (2 * (d : ℝ))) * (p ^ f : ℝ) ^ (m - a * d)
            = ((1 / (2 * (d : ℝ))) * (p ^ f : ℝ)) * (p ^ f : ℝ) ^ (m - a * d - 1) := by
          rw [hpow_split]; ring
        _ ≤ fullLayerSum p m f d r :=
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hq_pos.le _)).trans hreal_ge
    · calc
        fullLayerSum p m f d r = fullLayerSum p m f d (a * d) :=
          fullLayerSum_eq_mul_ceil (by omega)
        _ ≤ ((p ^ f : ℝ) ^ (m - a * d)) / (subgroupIndex p f d : ℝ) := fullLayerSum_le hm hf hd
        _ ≤ (p ^ f : ℝ) ^ (m - a * d) := div_le_self (pow_nonneg hq_pos.le _) hg_ge
        _ ≤ 2 * (p ^ f : ℝ) ^ (m - a * d) := by linarith [pow_nonneg hq_pos.le (m - a * d)]
  · exact (WithTop.top_ne_coe hβ).elim

/-! ### 2. Unsupported patterns and explicit two-sided majorant bounds -/

/-- Any unsupported conductor-partition pair `(c, k)` contributes zero to the cycle-partition
expansion of `conductorCycleCoeff p m f d c n`. -/
theorem prod_conductorBound_eq_zero_of_not_supported {p m f d c n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) {k : Fin n → ℕ}
    (hns : ¬ IsSupportedPattern p m f d c k) :
    ∏ j : Fin n, (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j /
      (((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ)) = 0 := by
  rw [isSupportedPattern_iff] at hns; push Not at hns
  obtain ⟨j, hkj, htop⟩ := hns
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [(conductorBound_eq_zero_iff_conductorExponent_eq_top hm hf hd).mpr htop,
    zero_pow (Nat.pos_iff_ne_zero.mp hkj), zero_div]

private lemma prod_filter_pos_pow {n : ℕ} (k : Fin n → ℕ) (f : Fin n → ℝ) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j), f j ^ k j = ∏ j : Fin n, f j ^ k j := by
  refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
  simp [hnot]

private lemma prod_factorial_le_factorial_sum {α : Type*} (s : Finset α) (k : α → ℕ) :
    ∏ j ∈ s, (k j).factorial ≤ (∑ j ∈ s, k j).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [← Nat.add_choose_mul_factorial_mul_factorial (k a) (∑ j ∈ s, k j), mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left _ _))

private lemma prod_conductorBound_bounds {p m f d c n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hcm : c ≤ m)
    {k : Fin n → ℕ} (hsupp : IsSupportedPattern p m f d c k) :
    let E := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j),
      (k j : ℝ) * ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)
    (1 / (2 * (d : ℝ))) ^ cycleCount k * (p ^ f : ℝ) ^ E ≤
      (∏ j : Fin n, (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j) ∧
    (∏ j : Fin n, (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j) ≤
      (2 : ℝ) ^ cycleCount k * (p ^ f : ℝ) ^ E := by
  intro E
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith [two_le_prime_pow_real (p := p) hf]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let S := Finset.univ.filter (fun j : Fin n ↦ 0 < k j)
  rw [← prod_filter_pos_pow k]
  have hconst_pow : ∀ a : ℝ, a ^ cycleCount k = ∏ j ∈ S, a ^ k j := fun a ↦ by
    rw [cycleCount_def, ← Finset.prod_pow_eq_pow_sum, prod_filter_pos_pow]
  rw [hconst_pow (1 / (2 * (d : ℝ))), hconst_pow 2, Real.rpow_sum_of_pos hq_pos,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hterm : ∀ j ∈ S,
      (1 / (2 * (d : ℝ))) ^ k j * (p ^ f : ℝ) ^ ((k j : ℝ) *
          ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)) ≤
        (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j ∧
      (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j ≤
        (2 : ℝ) ^ k j * (p ^ f : ℝ) ^ ((k j : ℝ) *
          ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)) := by
    intro j hj
    have hne := (isSupportedPattern_iff ..).mp hsupp j (Finset.mem_filter.mp hj).2
    cases hβ : conductorExponent p m f d (c - padicValNat p (j.1 + 1)) with
    | top => exact (hne hβ).elim
    | coe β =>
      rw [WithTop.untopD_coe]
      have hB := conductorBound_bounds hm hf hd hpd
        (by omega : c - padicValNat p (j.1 + 1) ≤ m) hβ
      have hrp : ((p ^ f : ℝ) ^ ((m : ℝ) - β)) ^ k j =
          (p ^ f : ℝ) ^ ((k j : ℝ) * ((m : ℝ) - β)) := by
        rw [← Real.rpow_natCast ((p ^ f : ℝ) ^ ((m : ℝ) - β)), ← Real.rpow_mul hq_pos.le,
          mul_comm ((m : ℝ) - β)]
      refine ⟨by rw [← hrp, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hB.1 (k j), by
        rw [← hrp, ← mul_pow]
        exact pow_le_pow_left₀ (conductorBound_nonneg (by omega)) hB.2 (k j)⟩
  refine ⟨by gcongr with j hj; exact (hterm j hj).1, ?_⟩
  gcongr with j hj
  · exact fun _ _ ↦ pow_nonneg (conductorBound_nonneg (by omega)) _
  · exact (hterm j hj).2

private lemma choose_numPowerValues_le {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    ((numPowerValues p m f d).choose n : ℝ) ≤ ((p ^ f : ℝ) ^ (m * n)) / (n.factorial : ℝ) := by
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith [two_le_prime_pow_real (p := p) hf]
  have hg_ge : (1 : ℝ) ≤ (subgroupIndex p f d : ℝ) := by
    exact_mod_cast subgroupIndex_pos (p := p) (f := f) (by omega : 1 ≤ d)
  have hdesc_le : (numPowerValues p m f d).choose n * n.factorial ≤
      (numPowerValues p m f d) ^ n := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact (Finset.prod_le_prod fun i _ ↦ Nat.sub_le _ i).trans (by
      rw [Finset.prod_const, Finset.card_range])
  have hN_le : (numPowerValues p m f d : ℝ) ≤ (p ^ f : ℝ) ^ m :=
    (numPowerValues_le hm hf hd hpd).trans (div_le_self (pow_nonneg hq_pos.le m) hg_ge)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  calc
    ((numPowerValues p m f d).choose n : ℝ) * (n.factorial : ℝ)
        ≤ (numPowerValues p m f d : ℝ) ^ n := by exact_mod_cast hdesc_le
    _ ≤ ((p ^ f : ℝ) ^ m) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le n
    _ = (p ^ f : ℝ) ^ (m * n) := (pow_mul _ m n).symm

/-- Explicit upper bound on the relative-error majorant:
$\mathcal{M}_n(q) \le m(n + 1) n! (4 g)^n q^{-\gamma}$ whenever $4 g n \le q^m$. -/
theorem errorMajorant_le_explicit {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hq : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m) :
    errorMajorant p m f d n ≤
      (m : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) * (4 * (subgroupIndex p f d : ℝ)) ^ n *
        (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := two_le_prime_pow_real hf
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hg_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) :=
    Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hch_ge := choose_numPowerValues_ge hm hf hd hpd hq
  have hch_lb_pos : (0 : ℝ) <
      ((p ^ f : ℝ) ^ (m * n)) / ((4 * (subgroupIndex p f d : ℝ)) ^ n * (n.factorial : ℝ)) :=
    div_pos (pow_pos hq_pos _) (mul_pos (pow_pos (by positivity) n) hfac_pos)
  have hterm_le : ∀ c ∈ Finset.Icc 1 m,
      (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n ≤
        ((n : ℝ) + 1) * ((p ^ f : ℝ) ^ (m * n) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n)) := by
    intro c hc
    rcases Finset.mem_Icc.mp hc with ⟨hc1, hcm⟩
    refine (mul_le_mul_of_nonneg_right
      (show ((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1)) ≤ (p ^ f : ℝ) ^ c by
        linarith [pow_nonneg hq_pos.le (c - 1)])
      (conductorCycleCoeff_nonneg (by omega))).trans ?_
    rw [conductorCycleCoeff_eq_sum_cyclePartitions, Finset.mul_sum,
      ← sum_cyclePartitions_two_pow n, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    by_cases hsupp : IsSupportedPattern p m f d c k
    · let E := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j),
        (k j : ℝ) * ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)
      have hdenom_pos : 0 < ∏ j : Fin n, (((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ)) :=
        Finset.prod_pos fun j _ ↦ mul_pos (pow_pos (by positivity) _)
          (Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hB_prod := (prod_conductorBound_bounds hm hf hd hpd hcm hsupp).2
      have hq_exp : (p ^ f : ℝ) ^ c * (p ^ f : ℝ) ^ E ≤
          (p ^ f : ℝ) ^ (m * n) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) := by
        rw [← Real.rpow_natCast (p ^ f : ℝ) c, ← Real.rpow_add hq_pos,
          ← Real.rpow_natCast (p ^ f : ℝ) (m * n), ← Real.rpow_add hq_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hid := exponent_eq_neg_patternGap (p := p) (m := m) (f := f) (d := d) (c := c) hk
        have hgap := minSupportedGap_le_patternGap (by omega) hn hc1 hcm hk hsupp
        linarith
      rw [Finset.prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
      calc
        (p ^ f : ℝ) ^ c *
            (∏ j : Fin n, (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j)
            ≤ (2 : ℝ) ^ cycleCount k * ((p ^ f : ℝ) ^ c * (p ^ f : ℝ) ^ E) := by
          linarith [mul_le_mul_of_nonneg_left hB_prod (pow_nonneg hq_pos.le c)]
        _ ≤ (2 : ℝ) ^ cycleCount k *
              ((p ^ f : ℝ) ^ (m * n) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n)) :=
          mul_le_mul_of_nonneg_left hq_exp (by positivity)
    · rw [prod_conductorBound_eq_zero_of_not_supported hm hf (by omega) hsupp, mul_zero]
      exact mul_nonneg (div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
        (mul_nonneg (pow_nonneg hq_pos.le _) (Real.rpow_nonneg hq_pos.le _))
  have hnum_le :
      (∑ c ∈ Finset.Icc 1 m,
        (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) ≤
        (m : ℝ) * ((n : ℝ) + 1) * ((p ^ f : ℝ) ^ (m * n) *
          (p ^ f : ℝ) ^ (-minSupportedGap p m f d n)) :=
    (Finset.sum_le_sum hterm_le).trans (by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc])
  have hnum_nn : 0 ≤ (∑ c ∈ Finset.Icc 1 m,
      (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_right₀ (by linarith) (Nat.sub_le c 1)))
      (conductorCycleCoeff_nonneg (by omega))
  rw [errorMajorant_def]
  calc
    (∑ c ∈ Finset.Icc 1 m,
        (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n) /
        ((numPowerValues p m f d).choose n : ℝ)
        ≤ ((m : ℝ) * ((n : ℝ) + 1) * ((p ^ f : ℝ) ^ (m * n) *
            (p ^ f : ℝ) ^ (-minSupportedGap p m f d n))) /
          (((p ^ f : ℝ) ^ (m * n)) /
            ((4 * (subgroupIndex p f d : ℝ)) ^ n * (n.factorial : ℝ))) :=
      (div_le_div_of_nonneg_left hnum_nn hch_lb_pos hch_ge).trans
        (div_le_div_of_nonneg_right hnum_le hch_lb_pos.le)
    _ = (m : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) * (4 * (subgroupIndex p f d : ℝ)) ^ n *
          (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) := by
      have hqmn_ne : ((p ^ f : ℝ) ^ (m * n)) ≠ 0 := pow_ne_zero _ hq_pos.ne'
      field_simp [hqmn_ne]

/-- Explicit lower bound on the relative-error majorant matching the minimum supported gap:
$\frac{1}{2 (2 d)^n n^n} q^{-\gamma} \le \mathcal{M}_n(q)$ whenever $4 g n \le q^m$. -/
theorem errorMajorant_ge_lower {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (hq : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m) :
    (1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) ≤
      errorMajorant p m f d n := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := two_le_prime_pow_real hf
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := by cases n with | zero => simp | succ _ => positivity
  have h2n := two_mul_le_numPowerValues hm hf hd hpd hq
  have hch_pos : (0 : ℝ) < ((numPowerValues p m f d).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨c, hc, k, hk, hsupp, hgap⟩ :=
    exists_patternGap_eq_minSupportedGap (p := p) (f := f) (n := n) hm (by omega : 1 ≤ d)
  rcases Finset.mem_Icc.mp hc with ⟨hc1, hcm⟩
  let E := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < k j),
    (k j : ℝ) * ((m : ℝ) - (conductorExponent p m f d (c - padicValNat p (j.1 + 1))).untopD 0)
  have hqc_ge : (1 / 2 : ℝ) * (p ^ f : ℝ) ^ c ≤ ((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1)) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc1
    rw [ht, Nat.add_sub_cancel_left, add_comm 1 t, pow_succ]; nlinarith [pow_nonneg hq_pos.le t]
  have hB_prod_ge : (1 / (2 * (d : ℝ))) ^ n * (p ^ f : ℝ) ^ E ≤
      ∏ j : Fin n, (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        (cycleCount_le_of_mem hk)) (Real.rpow_nonneg hq_pos.le _)).trans
      (prod_conductorBound_bounds hm hf hd hpd hcm hsupp).1
  have hdenom_le : (∏ j : Fin n, (((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ))) ≤
      (n : ℝ) ^ n * (n.factorial : ℝ) := by
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    · cases n with
      | zero => simp
      | succ n' =>
        calc
          (∏ j : Fin (n' + 1), (j.1 + 1 : ℝ) ^ k j)
              ≤ ∏ j : Fin (n' + 1), ((n' + 1 : ℕ) : ℝ) ^ k j := by
            gcongr with j _; exact_mod_cast j.2
          _ = ((n' + 1 : ℕ) : ℝ) ^ cycleCount k := by
            rw [Finset.prod_pow_eq_pow_sum, cycleCount_def]
          _ ≤ ((n' + 1 : ℕ) : ℝ) ^ (n' + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n') (cycleCount_le_of_mem hk)
    · exact_mod_cast (prod_factorial_le_factorial_sum Finset.univ k).trans
        (Nat.factorial_le (by simpa [cycleCount_def] using cycleCount_le_of_mem hk))
  have hC_ge : (∏ j : Fin n, (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k j) /
      ((n : ℝ) ^ n * (n.factorial : ℝ)) ≤ conductorCycleCoeff p m f d c n := by
    rw [conductorCycleCoeff_eq_sum_cyclePartitions]
    have hdenom_pos : 0 < ∏ j : Fin n, (((j.1 + 1 : ℝ) ^ k j) * ((k j).factorial : ℝ)) :=
      Finset.prod_pos fun j _ ↦ mul_pos (pow_pos (by positivity) _)
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    refine (div_le_div_of_nonneg_left
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (conductorBound_nonneg (by omega)) _)
      hdenom_pos hdenom_le).trans ?_
    rw [← Finset.prod_div_distrib]
    exact Finset.single_le_sum (f := fun k' ↦ ∏ j : Fin n,
        (conductorBound p m f d (c - padicValNat p (j.1 + 1))) ^ k' j /
          (((j.1 + 1 : ℝ) ^ k' j) * ((k' j).factorial : ℝ)))
      (fun k' _ ↦ Finset.prod_nonneg fun j _ ↦
        div_nonneg (pow_nonneg (conductorBound_nonneg (by omega)) _) (by positivity)) hk
  have hq_exp_eq : (p ^ f : ℝ) ^ c * (p ^ f : ℝ) ^ E =
      (p ^ f : ℝ) ^ (m * n) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) := by
    rw [← Real.rpow_natCast (p ^ f : ℝ) c, ← Real.rpow_add hq_pos,
      ← Real.rpow_natCast (p ^ f : ℝ) (m * n), ← Real.rpow_add hq_pos]
    congr 1; linarith [exponent_eq_neg_patternGap (p := p) (m := m) (f := f) (d := d) (c := c) hk]
  have hdiff_nn : 0 ≤ ((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1)) :=
    sub_nonneg.mpr (pow_le_pow_right₀ (by linarith) (Nat.sub_le c 1))
  have hterm_ge : (1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) *
      ((p ^ f : ℝ) ^ (m * n) / (n.factorial : ℝ)) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) ≤
      ∑ c' ∈ Finset.Icc 1 m,
        (((p ^ f : ℝ) ^ c') - ((p ^ f : ℝ) ^ (c' - 1))) * conductorCycleCoeff p m f d c' n := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun c' ↦ (((p ^ f : ℝ) ^ c') - ((p ^ f : ℝ) ^ (c' - 1))) *
        conductorCycleCoeff p m f d c' n)
      (fun c' _ ↦ mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by linarith) (Nat.sub_le c' 1)))
        (conductorCycleCoeff_nonneg (by omega))) hc)
    calc
      (1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) *
          ((p ^ f : ℝ) ^ (m * n) / (n.factorial : ℝ)) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n)
          = ((1 / 2 : ℝ) * (p ^ f : ℝ) ^ c) * (((1 / (2 * (d : ℝ))) ^ n * (p ^ f : ℝ) ^ E) /
              ((n : ℝ) ^ n * (n.factorial : ℝ))) := by
        rw [one_div_pow]
        have h1 : ((1 / 2 : ℝ) * (p ^ f : ℝ) ^ c) *
            (((1 / (2 * (d : ℝ)) ^ n) * (p ^ f : ℝ) ^ E) / ((n : ℝ) ^ n * (n.factorial : ℝ))) =
            (1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) *
              (((p ^ f : ℝ) ^ c * (p ^ f : ℝ) ^ E) / (n.factorial : ℝ)) := by ring
        rw [h1, hq_exp_eq]; ring
      _ ≤ (((p ^ f : ℝ) ^ c) - ((p ^ f : ℝ) ^ (c - 1))) * conductorCycleCoeff p m f d c n :=
        (mul_le_mul hqc_ge (div_le_div_of_nonneg_right hB_prod_ge (by positivity))
          (by positivity) hdiff_nn).trans (mul_le_mul_of_nonneg_left hC_ge hdiff_nn)
  rw [errorMajorant_def]
  have hlb_nn : 0 ≤ (1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) *
      ((p ^ f : ℝ) ^ (m * n) / (n.factorial : ℝ)) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (pow_nonneg hq_pos.le _) hfac_pos.le))
      (Real.rpow_nonneg hq_pos.le _)
  calc
    (1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n)
        = ((1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n)) *
            ((p ^ f : ℝ) ^ (m * n) / (n.factorial : ℝ)) *
            (p ^ f : ℝ) ^ (-minSupportedGap p m f d n)) /
          (((p ^ f : ℝ) ^ (m * n)) / (n.factorial : ℝ)) := by
      have hne : ((p ^ f : ℝ) ^ (m * n)) / (n.factorial : ℝ) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hq_pos.ne') hfac_pos.ne'
      field_simp [hne]
    _ ≤ (∑ c' ∈ Finset.Icc 1 m,
          (((p ^ f : ℝ) ^ c') - ((p ^ f : ℝ) ^ (c' - 1))) * conductorCycleCoeff p m f d c' n) /
          ((numPowerValues p m f d).choose n : ℝ) :=
      (div_le_div_of_nonneg_left hlb_nn hch_pos (choose_numPowerValues_le hm hf hd hpd)).trans
        (div_le_div_of_nonneg_right hterm_ge hch_pos.le)

/-- Uniform asymptotic order of the nonnegative relative-error majorant:
for fixed `m ≥ 1`, `d ≥ 2`, `n ≥ 1`, $\mathcal{M}_n(q) \asymp_{m, d, n} q^{-\gamma}$
uniformly over all admissible `p, f, g` for sufficiently large `q = p ^ f`. -/
theorem errorMajorant_asymp {m d n : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ Q₀ : ℕ,
      ∀ (p : ℕ) [Fact p.Prime] (f : ℕ), 1 ≤ f → ¬ p ∣ d → Q₀ ≤ p ^ f →
        c₁ * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) ≤ errorMajorant p m f d n ∧
          errorMajorant p m f d n ≤ c₂ * (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine ⟨1 / (2 * (2 * (d : ℝ)) ^ n * (n : ℝ) ^ n),
    (m : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) * (4 * (d : ℝ)) ^ n,
    by positivity, by positivity, 4 * d * n, ?_⟩
  intro p hp f hf hpd hQ
  have hq_ge : (1 : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast Nat.one_le_pow f p hp.out.pos
  have hg_le : (subgroupIndex p f d : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast subgroupIndex_le (p := p) (f := f) (by omega : 1 ≤ d)
  have hq_cond : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m := by
    calc
      4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ 4 * (d : ℝ) * (n : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from by positivity]
      _ = ((4 * d * n : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (p ^ f : ℝ) := by exact_mod_cast hQ
      _ ≤ (p ^ f : ℝ) ^ m := le_self_pow₀ hq_ge (by omega)
  refine ⟨errorMajorant_ge_lower hm hf hd hpd hq_cond,
    (errorMajorant_le_explicit hm hf hd hpd hn hq_cond).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity))
    (Real.rpow_nonneg (by linarith) _)

/-! ### 3. Dominant conductor-one singleton asymptotics -/

private lemma one_add_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n ≤ 1 + (n : ℝ) * (2 : ℝ) ^ n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc
      (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ _ k
      _ ≤ (1 + (k : ℝ) * (2 : ℝ) ^ k * x) * (1 + x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + ((k : ℝ) * (2 : ℝ) ^ k + 1 + (k : ℝ) * (2 : ℝ) ^ k * x) * x := by ring
      _ ≤ 1 + ((k : ℝ) * (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1)) * x := by
        have hkx : (k : ℝ) * (2 : ℝ) ^ k * x ≤ (k : ℝ) * (2 : ℝ) ^ k := by
          simpa using mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ (k : ℝ) * (2 : ℝ) ^ k)
        have hcoeff : (k : ℝ) * (2 : ℝ) ^ k + 1 + (k : ℝ) * (2 : ℝ) ^ k * x ≤
            (k : ℝ) * (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
        nlinarith
      _ = 1 + ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * x := by push_cast; ring

private lemma one_sub_mul_le_pow {ε : ℝ} (hε1 : ε ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      1 - ((k + 1 : ℕ) : ℝ) * ε ≤ (1 - (k : ℝ) * ε) * (1 - ε) := by
        push_cast; nlinarith [sq_nonneg ε, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      _ ≤ (1 - ε) ^ k * (1 - ε) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - ε) ^ (k + 1) := (pow_succ _ k).symm

private lemma fullLayerSum_one_le {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) :
    fullLayerSum p m f d 1 ≤
      (((p ^ f : ℝ) ^ (m - 1)) / (subgroupIndex p f d : ℝ)) * (p ^ f : ℝ)⁻¹ := by
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := two_le_prime_pow_real hf
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hg_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) :=
    Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  by_cases hmd : m ≤ d
  · rw [fullLayerSum_eq_zero_of_le_exp hm (by omega) hmd le_rfl]; positivity
  · have hA1 : fullLayerSum p m f d 1 = fullLayerSum p m f d d := by
      have h := fullLayerSum_eq_mul_ceil (p := p) (m := m) (f := f) (d := d) (r := 1) (by omega)
      rwa [Nat.add_sub_cancel_left, Nat.div_self (by omega), one_mul] at h
    have hpow_le : (p ^ f : ℝ) ^ (m - d) ≤ (p ^ f : ℝ) ^ (m - 1) * (p ^ f : ℝ)⁻¹ := by
      have hmul : (p ^ f : ℝ) ^ (m - d) * (p ^ f : ℝ) ≤ (p ^ f : ℝ) ^ (m - 1) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
      calc
        (p ^ f : ℝ) ^ (m - d) = ((p ^ f : ℝ) ^ (m - d) * (p ^ f : ℝ)) * (p ^ f : ℝ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one]
        _ ≤ (p ^ f : ℝ) ^ (m - 1) * (p ^ f : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hq_pos.le)
    calc
      fullLayerSum p m f d 1 = fullLayerSum p m f d d := hA1
      _ ≤ ((p ^ f : ℝ) ^ (m - d)) / (subgroupIndex p f d : ℝ) := fullLayerSum_le hm hf hd
      _ ≤ (((p ^ f : ℝ) ^ (m - 1)) * (p ^ f : ℝ)⁻¹) / (subgroupIndex p f d : ℝ) :=
        div_le_div_of_nonneg_right hpow_le hg_pos.le
      _ = (((p ^ f : ℝ) ^ (m - 1)) / (subgroupIndex p f d : ℝ)) * (p ^ f : ℝ)⁻¹ := by ring

private lemma singleton_u_bounds {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hg : 1 < subgroupIndex p f d) :
    let B₁lead := (((subgroupIndex p f d : ℝ) - 1) / (subgroupIndex p f d : ℝ)) *
      (p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)
    1 ≤ conductorBound p m f d 1 / B₁lead ∧
      conductorBound p m f d 1 / B₁lead ≤ 1 + 2 * (Real.sqrt (p ^ f : ℝ))⁻¹ := by
  intro B₁lead
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := two_le_prime_pow_real hf
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hg2 : (2 : ℝ) ≤ (subgroupIndex p f d : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) := by linarith
  have hg1_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (p ^ f : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hB₁lead_pos : 0 < B₁lead := by positivity
  have hB₁_eq : conductorBound p m f d 1 =
      fullLayerSum p m f d 1 + (p ^ f : ℝ) ^ (m - 1) / (subgroupIndex p f d : ℝ) + B₁lead := by
    rw [conductorBound_of_pos le_rfl, Nat.sub_self,
      ite_eq_left_iff.mpr fun h ↦ (h (dvd_zero d)).elim, fieldSubgroupBound_def]
    simp only [B₁lead]; field_simp [hg_pos.ne']; ring
  have hA_nn : 0 ≤ fullLayerSum p m f d 1 := by rw [fullLayerSum_def]; exact Nat.cast_nonneg _
  refine ⟨by
    rw [one_le_div hB₁lead_pos, hB₁_eq]
    have hnn : 0 ≤ (p ^ f : ℝ) ^ (m - 1) / (subgroupIndex p f d : ℝ) := by positivity
    linarith, ?_⟩
  have hinv : (((subgroupIndex p f d : ℝ) - 1) * Real.sqrt (p ^ f : ℝ))⁻¹ ≤
      (Real.sqrt (p ^ f : ℝ))⁻¹ := inv_anti₀ hsqrt_pos (by nlinarith)
  have hdiv : (p ^ f : ℝ) ^ (m - 1) / (subgroupIndex p f d : ℝ) / B₁lead =
      (((subgroupIndex p f d : ℝ) - 1) * Real.sqrt (p ^ f : ℝ))⁻¹ := by
    simp only [B₁lead]
    field_simp [hg_pos.ne', hg1_pos.ne', pow_ne_zero (m - 1) hq_pos.ne', hsqrt_pos.ne']
  have h2 : fullLayerSum p m f d 1 / B₁lead ≤ (Real.sqrt (p ^ f : ℝ))⁻¹ := by
    calc
      fullLayerSum p m f d 1 / B₁lead
          ≤ ((p ^ f : ℝ) ^ (m - 1) / (subgroupIndex p f d : ℝ) * (p ^ f : ℝ)⁻¹) / B₁lead :=
        div_le_div_of_nonneg_right (fullLayerSum_one_le hm hf hd) hB₁lead_pos.le
      _ = (((subgroupIndex p f d : ℝ) - 1) * Real.sqrt (p ^ f : ℝ))⁻¹ * (p ^ f : ℝ)⁻¹ := by
        rw [← div_mul_eq_mul_div, mul_comm, hdiv, mul_comm]
      _ ≤ (Real.sqrt (p ^ f : ℝ))⁻¹ * 1 :=
        mul_le_mul hinv ((inv_le_one₀ hq_pos).mpr (by linarith))
          (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt (p ^ f : ℝ))⁻¹ := mul_one _
  rw [hB₁_eq, add_div, add_div, div_self hB₁lead_pos.ne', hdiv]; linarith

private lemma singleton_v_bounds {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (h2n : 2 * n ≤ numPowerValues p m f d)
    (hε1 : (1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹ ≤ 1) :
    let M := (p ^ f : ℝ) ^ m / (subgroupIndex p f d : ℝ)
    let v := ((n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ)) / M ^ n
    1 - (n : ℝ) * ((1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹) ≤ v ∧ v ≤ 1 := by
  intro M v
  have hq_ge : (2 : ℝ) ≤ (p ^ f : ℝ) := two_le_prime_pow_real hf
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hg_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) :=
    Nat.cast_pos.mpr (subgroupIndex_pos (by omega))
  have hg_le : (subgroupIndex p f d : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast subgroupIndex_le (p := p) (f := f) (by omega : 1 ≤ d)
  have hM_pos : 0 < M := by positivity
  have hv_prod : v = ∏ i ∈ Finset.range n, (((numPowerValues p m f d - i : ℕ) : ℝ) / M) := by
    have hdesc : (n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ) =
        ∏ i ∈ Finset.range n, ((numPowerValues p m f d - i : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range] :
        n.factorial * (numPowerValues p m f d).choose n =
          ∏ i ∈ Finset.range n, (numPowerValues p m f d - i))
    rw [show v = ((n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ)) / M ^ n from rfl,
      hdesc, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  refine ⟨?_, ?_⟩
  · have hN_ge : M * (1 - (p ^ f : ℝ)⁻¹) ≤ (numPowerValues p m f d : ℝ) := by
      have := (abs_le.mp (abs_numPowerValues_sub_le hm hf hd hpd)).1
      simp only [M] at this ⊢; linarith
    have hqm_ge : (p ^ f : ℝ) ≤ (p ^ f : ℝ) ^ m := le_self_pow₀ (by linarith) (by omega)
    refine (one_sub_mul_le_pow hε1 n).trans ?_
    rw [show (1 - (1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹) ^ n =
        ∏ _ ∈ Finset.range n, (1 - (1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹) by
      rw [Finset.prod_const, Finset.card_range], hv_prod]
    gcongr with i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hi_le : (i : ℝ) / M ≤ (d : ℝ) * (n : ℝ) * (p ^ f : ℝ)⁻¹ := by
      have hgi : (i : ℝ) * (subgroupIndex p f d : ℝ) ≤ (d : ℝ) * (n : ℝ) := by
        nlinarith [show (i : ℝ) ≤ (n : ℝ) by exact_mod_cast hi_lt.le,
          show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]
      rw [show (i : ℝ) / M = ((i : ℝ) * (subgroupIndex p f d : ℝ)) / (p ^ f : ℝ) ^ m by
          simp only [M]; field_simp [hg_pos.ne'],
        show (d : ℝ) * (n : ℝ) * (p ^ f : ℝ)⁻¹ = ((d : ℝ) * (n : ℝ)) / (p ^ f : ℝ) by ring,
        div_le_div_iff₀ (pow_pos hq_pos m) hq_pos]
      exact (mul_le_mul_of_nonneg_right hgi hq_pos.le).trans
        (mul_le_mul_of_nonneg_left hqm_ge (by positivity))
    have hNdiv : 1 - (p ^ f : ℝ)⁻¹ ≤ (numPowerValues p m f d : ℝ) / M := by
      rw [le_div_iff₀ hM_pos]; linarith
    rw [Nat.cast_sub (by omega), sub_div]; linarith
  · rw [hv_prod]
    refine le_trans ?_ (Finset.prod_const_one (s := Finset.range n) (M := ℝ)).le
    gcongr with i _
    rw [div_le_one hM_pos]
    exact (show ((numPowerValues p m f d - i : ℕ) : ℝ) ≤ (numPowerValues p m f d : ℝ) by
      exact_mod_cast Nat.sub_le _ i).trans (numPowerValues_le hm hf hd hpd)

/-- Dominant conductor-one singleton asymptotics when $g > 1$: uniformly over $2 \le g \le d$ and
admissible $q = p^f \ge Q_0$,
$\frac{(q - 1) B_1^n}{n! \binom{N}{n}}
  = (g - 1)^n q^{1 - n / 2} \bigl(1 + O_{m, d, n}(q^{-1 / 2})\bigr)$. -/
theorem conductor_one_singleton_asymp (m d n : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℕ,
      ∀ (p : ℕ) [Fact p.Prime] (f : ℕ), 1 ≤ f → ¬ p ∣ d →
        1 < subgroupIndex p f d → Q₀ ≤ p ^ f →
        |(((p ^ f : ℝ) - 1) * (conductorBound p m f d 1) ^ n /
            ((n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ))) /
            (((subgroupIndex p f d : ℝ) - 1) ^ n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2)) - 1| ≤
          C * (p ^ f : ℝ) ^ (-(1 : ℝ) / 2) := by
  let C : ℝ := 2 * (1 + (n : ℝ) * (2 : ℝ) ^ (n + 1) + (n : ℝ) * (1 + (d : ℝ) * (n : ℝ)))
  let Q₀ : ℕ := 4 + 4 * d * n + 2 * (n + 1) * (1 + d * n)
  refine ⟨C, by positivity, Q₀, ?_⟩
  intro p hp f hf hpd hg hQ
  have hq_geQ : (Q₀ : ℝ) ≤ (p ^ f : ℝ) := by exact_mod_cast hQ
  have hq_ge4 : (4 : ℝ) ≤ (p ^ f : ℝ) :=
    le_trans (show (4 : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast (by omega : 4 ≤ Q₀)) hq_geQ
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := by linarith
  have hg2 : (2 : ℝ) ≤ (subgroupIndex p f d : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) := by linarith
  have hg1_pos : (0 : ℝ) < (subgroupIndex p f d : ℝ) - 1 := by linarith
  have hg_le : (subgroupIndex p f d : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast subgroupIndex_le (p := p) (f := f) (by omega : 1 ≤ d)
  have hsqrt_pos : 0 < Real.sqrt (p ^ f : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (p ^ f : ℝ) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num; linarith))
  set δ : ℝ := (p ^ f : ℝ) ^ (-(1 : ℝ) / 2)
  have hδ_eq : δ = (Real.sqrt (p ^ f : ℝ))⁻¹ := by
    rw [show δ = (p ^ f : ℝ) ^ (-((1 : ℝ) / 2)) by simp [δ, neg_div], Real.rpow_neg hq_pos.le,
      ← Real.sqrt_eq_rpow]
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact inv_pos.mpr hsqrt_pos
  have hδ_le_half : δ ≤ 1 / 2 := by rw [hδ_eq, one_div]; exact inv_anti₀ (by norm_num) hsqrt_ge2
  have hqinv_le_δ : (p ^ f : ℝ)⁻¹ ≤ δ := by
    rw [show (p ^ f : ℝ)⁻¹ = δ ^ 2 by rw [hδ_eq, inv_pow, Real.sq_sqrt hq_pos.le]]
    nlinarith [hδ_pos, hδ_le_half]
  have hq_cond : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m := by
    have h4dn : 4 * (d : ℝ) * (n : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : 4 * d * n ≤ Q₀)
    have h1 : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) := by
      nlinarith [hg_le, h4dn, hq_geQ, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    exact h1.trans (le_self_pow₀ (by linarith) (by omega))
  set B₁lead : ℝ := (((subgroupIndex p f d : ℝ) - 1) / (subgroupIndex p f d : ℝ)) *
    (p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)
  have hB₁lead_pos : 0 < B₁lead := by positivity
  set u : ℝ := conductorBound p m f d 1 / B₁lead
  have ⟨hu_ge1, hu_le'⟩ := singleton_u_bounds (p := p) (m := m) (f := f) (d := d) hm hf hd hg
  have hun_ge1 : 1 ≤ u ^ n := one_le_pow₀ hu_ge1
  have hun_le : u ^ n ≤ 1 + (n : ℝ) * (2 : ℝ) ^ (n + 1) * δ :=
    (pow_le_pow_left₀ (by linarith [hu_ge1]) (by rwa [hδ_eq] : u ≤ 1 + 2 * δ) n).trans
      ((one_add_pow_le (by linarith [hδ_pos]) (by linarith [hδ_le_half]) n).trans_eq
        (by rw [pow_succ]; ring))
  set M : ℝ := (p ^ f : ℝ) ^ m / (subgroupIndex p f d : ℝ)
  have hM_pos : 0 < M := by positivity
  set v : ℝ := ((n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ)) / M ^ n
  have hε1 : (1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹ ≤ 1 := by
    have hle : 2 * (1 + (d : ℝ) * (n : ℝ)) ≤ (Q₀ : ℝ) := by
      exact_mod_cast (show 2 * (1 + d * n) ≤ Q₀ by
        have := Nat.mul_le_mul_right (1 + d * n) (show 2 ≤ 2 * (n + 1) by omega); omega)
    rw [← div_eq_mul_inv, div_le_one hq_pos]; linarith [hle, hq_geQ]
  have hnε_half : (n : ℝ) * ((1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹) ≤ 1 / 2 := by
    have hle : 2 * (n : ℝ) * (1 + (d : ℝ) * (n : ℝ)) ≤ (Q₀ : ℝ) := by
      exact_mod_cast (show 2 * n * (1 + d * n) ≤ Q₀ by
        have := Nat.mul_le_mul_right (1 + d * n) (show 2 * n ≤ 2 * (n + 1) by omega); omega)
    rw [show (n : ℝ) * ((1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹) =
      ((n : ℝ) * (1 + (d : ℝ) * (n : ℝ))) / (p ^ f : ℝ) by ring, div_le_iff₀ hq_pos]
    linarith [hle, hq_geQ]
  have ⟨hv_ge, hv_le1⟩ := singleton_v_bounds hm hf hd hpd
    (two_mul_le_numPowerValues hm hf hd hpd hq_cond) hε1
  have hv_ge_half : (1 / 2 : ℝ) ≤ v := by linarith [hv_ge, hnε_half]
  have hv_pos : 0 < v := by linarith [hv_ge_half]
  have hpow_id : ((p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)) ^ n * (p ^ f : ℝ) =
      ((p ^ f : ℝ) ^ m) ^ n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) := by
    have h1 : (p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ) =
        (p ^ f : ℝ) ^ ((m : ℝ) - 1 + (1 : ℝ) / 2) := by
      rw [Real.rpow_add hq_pos, ← show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by
        rw [Nat.cast_sub hm, Nat.cast_one], Real.rpow_natCast, Real.sqrt_eq_rpow]
    calc
      ((p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)) ^ n * (p ^ f : ℝ)
          = (p ^ f : ℝ) ^ (((m : ℝ) - 1 + (1 : ℝ) / 2) * (n : ℝ)) * (p ^ f : ℝ) ^ (1 : ℝ) := by
        rw [h1, ← Real.rpow_natCast ((p ^ f : ℝ) ^ ((m : ℝ) - 1 + (1 : ℝ) / 2)) n,
          ← Real.rpow_mul hq_pos.le, Real.rpow_one]
      _ = (p ^ f : ℝ) ^ (((m * n : ℕ) : ℝ) + (1 - (n : ℝ) / 2)) := by
        rw [← Real.rpow_add hq_pos, Nat.cast_mul]; congr 1; ring
      _ = ((p ^ f : ℝ) ^ m) ^ n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) := by
        rw [Real.rpow_add hq_pos, Real.rpow_natCast, pow_mul]
  have hR_eq :
      (((p ^ f : ℝ) - 1) * (conductorBound p m f d 1) ^ n /
          ((n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ))) /
        (((subgroupIndex p f d : ℝ) - 1) ^ n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2)) =
      ((1 - (p ^ f : ℝ)⁻¹) * u ^ n) / v := by
    have hB1_pow : (conductorBound p m f d 1) ^ n =
        u ^ n * ((((subgroupIndex p f d : ℝ) - 1) ^ n / (subgroupIndex p f d : ℝ) ^ n) *
          ((p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)) ^ n) := by
      have hB1 : conductorBound p m f d 1 =
          u * ((((subgroupIndex p f d : ℝ) - 1) / (subgroupIndex p f d : ℝ)) *
            ((p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ))) := by
        rw [show conductorBound p m f d 1 = u * B₁lead from
          (div_mul_cancel₀ _ hB₁lead_pos.ne').symm]; simp only [B₁lead]; ring
      rw [hB1, mul_pow, mul_pow, div_pow ((subgroupIndex p f d : ℝ) - 1)]
    have hden : (n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ) =
        v * (((p ^ f : ℝ) ^ m) ^ n / (subgroupIndex p f d : ℝ) ^ n) := by
      rw [show (n.factorial : ℝ) * ((numPowerValues p m f d).choose n : ℝ) = v * M ^ n from
        (div_mul_cancel₀ _ (pow_ne_zero n hM_pos.ne')).symm, div_pow]
    rw [show (p ^ f : ℝ) - 1 = (1 - (p ^ f : ℝ)⁻¹) * (p ^ f : ℝ) by field_simp [hq_pos.ne'],
      hB1_pow, hden]
    have hnum_rew : ((1 - (p ^ f : ℝ)⁻¹) * (p ^ f : ℝ)) *
        (u ^ n * ((((subgroupIndex p f d : ℝ) - 1) ^ n / (subgroupIndex p f d : ℝ) ^ n) *
          ((p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)) ^ n)) =
        ((1 - (p ^ f : ℝ)⁻¹) * u ^ n) *
          (((subgroupIndex p f d : ℝ) - 1) ^ n / (subgroupIndex p f d : ℝ) ^ n) *
          (((p ^ f : ℝ) ^ (m - 1) * Real.sqrt (p ^ f : ℝ)) ^ n * (p ^ f : ℝ)) := by ring
    rw [hnum_rew, hpow_id]
    field_simp [hv_pos.ne', pow_ne_zero n hg_pos.ne', pow_ne_zero n (pow_ne_zero m hq_pos.ne'),
      pow_ne_zero n hg1_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
  rw [hR_eq, div_sub_one hv_pos.ne', abs_div, abs_of_pos hv_pos]
  have hdiff_abs : |(1 - (p ^ f : ℝ)⁻¹) * u ^ n - 1| ≤
      (1 + (n : ℝ) * (2 : ℝ) ^ (n + 1)) * δ := by
    rw [abs_le]
    have hlo : 1 - (p ^ f : ℝ)⁻¹ ≤ (1 - (p ^ f : ℝ)⁻¹) * u ^ n := by
      simpa using mul_le_mul_of_nonneg_left hun_ge1
        (show 0 ≤ 1 - (p ^ f : ℝ)⁻¹ by rw [sub_nonneg, inv_le_one₀ hq_pos]; linarith [hq_ge4])
    have hhi : (1 - (p ^ f : ℝ)⁻¹) * u ^ n ≤ u ^ n := by
      simpa using mul_le_mul_of_nonneg_right
        (show 1 - (p ^ f : ℝ)⁻¹ ≤ 1 by linarith [inv_pos.mpr hq_pos]) (by positivity : 0 ≤ u ^ n)
    have hnn : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (n + 1) * δ := by positivity
    constructor <;> linarith [hlo, hhi, hqinv_le_δ, hun_le, hnn, hδ_pos]
  have hv_abs : |1 - v| ≤ (n : ℝ) * (1 + (d : ℝ) * (n : ℝ)) * δ := by
    rw [abs_of_nonneg (by linarith [hv_le1])]
    exact (show 1 - v ≤ (n : ℝ) * (1 + (d : ℝ) * (n : ℝ)) * (p ^ f : ℝ)⁻¹ by
      linarith [hv_ge]).trans (mul_le_mul_of_nonneg_left hqinv_le_δ (by positivity))
  calc
    |(1 - (p ^ f : ℝ)⁻¹) * u ^ n - v| / v
        ≤ |(1 - (p ^ f : ℝ)⁻¹) * u ^ n - v| / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hv_ge_half
    _ = 2 * |((1 - (p ^ f : ℝ)⁻¹) * u ^ n - 1) + (1 - v)| := by ring_nf
    _ ≤ 2 * (|(1 - (p ^ f : ℝ)⁻¹) * u ^ n - 1| + |1 - v|) := by
      linarith [abs_add_le ((1 - (p ^ f : ℝ)⁻¹) * u ^ n - 1) (1 - v)]
    _ ≤ C * δ := by
      have hC_eq : C * δ = 2 * ((1 + (n : ℝ) * (2 : ℝ) ^ (n + 1)) * δ +
          (n : ℝ) * (1 + (d : ℝ) * (n : ℝ)) * δ) := by simp only [C]; ring
      linarith [hdiff_abs, hv_abs, hC_eq]

end Papers.arxiv_2610_28837

end
