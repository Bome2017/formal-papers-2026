module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure

import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2604_15042.CRTExpansion
import Papers.arxiv_2604_15042.MediumPrimeOne
import Papers.arxiv_2604_15042.SieveAsymptotics
import Papers.arxiv_2604_15042.SieveIntegral

/-!
# First-Moment Control at Shift $k = 1$ under the Sieve Measure

This module proves the uniform $O(1)$ upper bound (for each $A \ge 1$) on the expected number of
prime factors $\mathbb{E}[\Omega(\mathbf{n} \pm 1)]$ under `Papers.arxiv_2604_15042.sieveMeasure`,
required for the $k = 1$ Markov bound in Corollary `cor:826divisor` and the full divisor-function
union bound.

## Main declarations

- `Papers.arxiv_2604_15042.eventually_expected_cardFactors_one_le`: uniform $O_A(1)$ bound on
  $\mathbb{E}[\Omega(\mathbf{n} \pm 1)]$ under `sieveMeasure σ x A` for both signs `σ : Bool`.

## Source correspondence

- `main__1_.tex` (v3), Sections 1 and 5 (`cor:826divisor`, $k = 1$
  first-moment control): `Papers.arxiv_2604_15042.eventually_expected_cardFactors_one_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

private lemma sum_Icc_one_pow_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, t ^ j ≤ 2 * t := by
  have hmul : (1 - t) * ∑ j ∈ Finset.Icc 1 N, t ^ j = t - t ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 N, t ^ j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht0 _
  have hpow_nn : 0 ≤ t ^ (N + 1) := pow_nonneg ht0 _
  nlinarith

private lemma sum_inv_pow_Icc_two_le {p : ℝ} (hp : 2 ≤ p) (J₀ : ℕ) :
    ∑ j ∈ Finset.Icc 2 J₀, (p ^ (j - 1))⁻¹ ≤ 2 / p := by
  have hp_inv_le : p⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num) hp
  have hle_p : ∑ j ∈ Finset.Icc 2 J₀, (p ^ (j - 1))⁻¹ ≤
      ∑ m ∈ Finset.Icc 1 J₀, p⁻¹ ^ m := by
    have himg : Finset.Icc 2 J₀ ⊆ (Finset.Icc 1 J₀).image (· + 1) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    calc ∑ j ∈ Finset.Icc 2 J₀, (p ^ (j - 1))⁻¹
        ≤ ∑ j ∈ (Finset.Icc 1 J₀).image (· + 1), (p ^ (j - 1))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
      _ = ∑ m ∈ Finset.Icc 1 J₀, (p ^ m)⁻¹ := by
          rw [Finset.sum_image fun a _ b _ h ↦ by omega]
          simp
      _ = ∑ m ∈ Finset.Icc 1 J₀, p⁻¹ ^ m :=
          Finset.sum_congr rfl fun m _ ↦ (inv_pow p m).symm
  simpa [div_eq_mul_inv] using
    hle_p.trans (sum_Icc_one_pow_le_two_mul (by positivity) hp_inv_le J₀)

private lemma cardFactors_signedShift_one_le {x A : ℝ} (hx3 : 3 ≤ x)
    (hw2 : 2 ≤ wParam x) (hR1_le : RParam x A 1 ≤ x ^ (1 / 20 : ℝ))
    {σ : Bool} {n : ℕ} (hn : n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) (hW : modulusW x ∣ n) :
    (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 ⌊RParam x A 1⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
      (∑ p ∈ (Finset.Icc 1 ⌊x ^ (1 / 20 : ℝ)⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A 1 < (p : ℝ)),
        if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
      80 * (∑ p ∈ (Finset.Icc 1 ⌊x ^ (1 / 20 : ℝ)⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        ∑ j ∈ Finset.Icc 2 ⌊Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2⌋₊,
          if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
      40 := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hn_bounds := Finset.mem_Icc.mp hn
  have hnx : x ≤ (n : ℝ) := Nat.ceil_le.mp hn_bounds.1
  have hn2x : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).mp hn_bounds.2
  let m : ℕ := signedShift σ n 1
  have hm_pos : 0 < m := signedShift_pos (by exact_mod_cast (by linarith : (0 : ℝ) < n))
    (fun _ ↦ by exact_mod_cast (by linarith : (1 : ℝ) < n))
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_le_sq : (m : ℝ) ≤ x ^ 2 := by
    have h1 : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast signedShift_le_add σ n 1
    nlinarith
  have hm_gt_w : ∀ p ∈ m.primeFactors, wParam x < (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
    by_contra! hpw
    have hp4 : p ^ 4 ∣ modulusW x := prime_pow_four_dvd_modulusW_of_le hw0 hp_prime hpw
    have hpn : p ∣ n := (dvd_pow_self p (by norm_num)).trans (hp4.trans hW)
    have hp1 : p ∣ 1 := (dvd_signedShift_iff hpn (fun _ ↦ by
      exact_mod_cast (by linarith : (1 : ℝ) ≤ n))).mp hp_dvd
    exact hp_prime.not_dvd_one hp1
  let S₁ : Finset ℕ := (Finset.Icc 1 ⌊RParam x A 1⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  let S₂ : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 20 : ℝ)⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ RParam x A 1 < (p : ℝ))
  let S₁₂ : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 20 : ℝ)⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  let P₁ : Finset ℕ := m.primeFactors.filter (fun p ↦ (p : ℝ) ≤ RParam x A 1)
  let P₂ : Finset ℕ := m.primeFactors.filter
    (fun p ↦ RParam x A 1 < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (1 / 20 : ℝ))
  let P₁₂ : Finset ℕ := m.primeFactors.filter (fun p ↦ (p : ℝ) ≤ x ^ (1 / 20 : ℝ))
  let P₄ : Finset ℕ := m.primeFactors.filter (fun p ↦ x ^ (1 / 20 : ℝ) < (p : ℝ))
  have hP₁_sub : P₁ ⊆ S₁ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpm, hpR⟩
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpm).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le,
      (Nat.le_floor_iff (RParam_pos (by linarith) 1).le).mpr hpR⟩,
      hp_prime, hm_gt_w p hpm⟩
  have hP₂_sub : P₂ ⊆ S₂ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpm, hpR, hp20⟩
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpm).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le,
      (Nat.le_floor_iff (by positivity)).mpr hp20⟩, hp_prime, hpR⟩
  have hP₁₂_sub : P₁₂ ⊆ S₁₂ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpm, hp20⟩
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpm).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le,
      (Nat.le_floor_iff (by positivity)).mpr hp20⟩, hp_prime, hm_gt_w p hpm⟩
  have hsplit_nat :
      ArithmeticFunction.cardFactors m =
        (∑ p ∈ P₁, 1) + (∑ p ∈ P₂, 1) +
          (∑ p ∈ P₁₂, (m.factorization p - 1)) + ∑ p ∈ P₄, m.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
    have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
    rw [hsupp]
    have hsplit_top : m.primeFactors = P₁₂ ∪ P₄ := by
      ext p; simp only [P₁₂, P₄, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ by
        by_cases hp20 : (p : ℝ) ≤ x ^ (1 / 20 : ℝ) <;> [exact Or.inl ⟨h, hp20⟩;
          exact Or.inr ⟨h, lt_of_not_ge hp20⟩],
        fun h ↦ h.elim And.left And.left⟩
    have hdisj_top : Disjoint P₁₂ P₄ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hP₁₂_eq : P₁₂ = P₁ ∪ P₂ := by
      ext p
      simp only [P₁₂, P₁, P₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hpm, hp20⟩
        by_cases hpR : (p : ℝ) ≤ RParam x A 1
        · exact Or.inl ⟨hpm, hpR⟩
        · exact Or.inr ⟨hpm, lt_of_not_ge hpR, hp20⟩
      · rintro (⟨hpm, hpR⟩ | ⟨hpm, _, hp20⟩)
        · exact ⟨hpm, hpR.trans hR1_le⟩
        · exact ⟨hpm, hp20⟩
    have hdisj₁₂ : Disjoint P₁ P₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith [h2.1]
    rw [hsplit_top, Finset.sum_union hdisj_top]
    have hdecom : ∑ p ∈ P₁₂, m.factorization p =
        (∑ p ∈ P₁₂, 1) + ∑ p ∈ P₁₂, (m.factorization p - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hv1 : 1 ≤ m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          hm_ne (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
      omega
    rw [hdecom, hP₁₂_eq, Finset.sum_union hdisj₁₂]
  have h1_bd : (∑ p ∈ P₁, (1 : ℝ)) ≤ ∑ p ∈ S₁, if p ∣ m then (1 : ℝ) else 0 := by
    calc (∑ p ∈ P₁, (1 : ℝ))
        = ∑ p ∈ P₁, if p ∣ m then (1 : ℝ) else 0 := Finset.sum_congr rfl fun p hp ↦
            (ite_eq_left (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1).symm
      _ ≤ ∑ p ∈ S₁, if p ∣ m then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP₁_sub fun _ _ _ ↦ by split_ifs <;> positivity
  have h2_bd : (∑ p ∈ P₂, (1 : ℝ)) ≤ ∑ p ∈ S₂, if p ∣ m then (1 : ℝ) else 0 := by
    calc (∑ p ∈ P₂, (1 : ℝ))
        = ∑ p ∈ P₂, if p ∣ m then (1 : ℝ) else 0 := Finset.sum_congr rfl fun p hp ↦
            (ite_eq_left (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1).symm
      _ ≤ ∑ p ∈ S₂, if p ∣ m then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP₂_sub fun _ _ _ ↦ by split_ifs <;> positivity
  have h3_bd :
      (∑ p ∈ P₁₂, ((m.factorization p - 1 : ℕ) : ℝ)) ≤
        80 * ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 ⌊Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2⌋₊,
          if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m then (1 : ℝ) else 0 := by
    let J₀ : ℕ := ⌊Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2⌋₊
    have hpt3 : ∀ p ∈ P₁₂, ((m.factorization p - 1 : ℕ) : ℝ) ≤
        80 * ∑ j ∈ Finset.Icc 2 J₀,
          if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m then (1 : ℝ) else 0 := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpm, hp20⟩
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpm).1
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge2
      let v : ℕ := m.factorization p
      let j₀ : ℕ := ⌊Real.log (x ^ (1 / 10 : ℝ)) / Real.log p⌋₊
      have hj₀_ge2 : 2 ≤ j₀ := by
        rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (Real.one_le_rpow (by linarith)
          (by norm_num))) hlogp_pos.le), le_div_iff₀ hlogp_pos]
        have hsq : (p : ℝ) ^ 2 ≤ x ^ (1 / 10 : ℝ) := by
          calc (p : ℝ) ^ 2
              ≤ (x ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hp20 2
            _ = x ^ (1 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        have hlog_sq := Real.log_le_log (by positivity) hsq
        rwa [Real.log_pow, Nat.cast_ofNat] at hlog_sq
      have hj₀_le_J₀ : j₀ ≤ J₀ := Nat.floor_mono
        (div_le_div_of_nonneg_left (Real.log_nonneg (Real.one_le_rpow (by linarith) (by norm_num)))
          hlog2_pos hlog2_le)
      have hv_le_80 : (v : ℝ) ≤ 80 * ((j₀ - 1 : ℕ) : ℝ) := by
        have hpv_le_m : (p : ℝ) ^ v ≤ (m : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p)
        have hlog_pv : (v : ℝ) * Real.log p ≤ 2 * Real.log x := by
          have h := Real.log_le_log (by positivity) (hpv_le_m.trans hm_le_sq)
          rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
        have hlogx10 : 2 * Real.log x = 20 * Real.log (x ^ (1 / 10 : ℝ)) := by
          rw [Real.log_rpow hx0]; ring
        have hj₀_lt : Real.log (x ^ (1 / 10 : ℝ)) < ((j₀ : ℝ) + 1) * Real.log p := by
          rw [← div_lt_iff₀ hlogp_pos]
          exact Nat.lt_floor_add_one _
        have hj₀_real : ((j₀ : ℝ) + 1) ≤ 4 * ((j₀ - 1 : ℕ) : ℝ) := by
          have : 2 ≤ j₀ := hj₀_ge2
          rw [Nat.cast_sub (by omega : 1 ≤ j₀), Nat.cast_one]
          have : (2 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀_ge2
          linarith
        have hmul_80 :
            20 * ((j₀ : ℝ) + 1) * Real.log p ≤ 80 * ((j₀ - 1 : ℕ) : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (by linarith) hlogp_pos.le
        have hlt_tot : (v : ℝ) * Real.log p < 80 * ((j₀ - 1 : ℕ) : ℝ) * Real.log p := by
          linarith
        exact (lt_of_mul_lt_mul_right hlt_tot hlogp_pos.le).le
      let M₀ : ℕ := min v j₀
      have hM₀_ge1 : 1 ≤ M₀ := le_min (Nat.Prime.factorization_pos_of_dvd hp_prime hm_ne
        (Nat.mem_primeFactors.mp hpm).2.1) (by omega)
      have hv_le_M₀ : ((v - 1 : ℕ) : ℝ) ≤ 80 * ((M₀ - 1 : ℕ) : ℝ) := by
        dsimp only [M₀]
        by_cases hle : v ≤ j₀
        · rw [min_eq_left hle]
          linarith [Nat.cast_nonneg (α := ℝ) (v - 1)]
        · rw [min_eq_right (le_of_lt (not_le.mp hle))]
          have : ((v - 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.sub_le v 1
          exact this.trans hv_le_80
      have hsum_eq :
          ∑ j ∈ Finset.Icc 2 J₀,
            (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m then (1 : ℝ) else 0) =
          ((M₀ - 1 : ℕ) : ℝ) := by
        have hIcc_eq : (Finset.Icc 2 J₀).filter
            (fun j ↦ (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m) = Finset.Icc 2 M₀ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hj2, _⟩, hpj_le, hpj_dvd⟩
            have hjp_v : j ≤ v := (hp_prime.pow_dvd_iff_le_factorization hm_ne).mp hpj_dvd
            have hjp_j₀ : j ≤ j₀ := by
              rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (Real.one_le_rpow (by linarith)
                (by norm_num))) hlogp_pos.le), le_div_iff₀ hlogp_pos]
              have := Real.log_le_log (by positivity) hpj_le
              rwa [Real.log_pow] at this
            exact ⟨hj2, le_min hjp_v hjp_j₀⟩
          · rintro ⟨hj2, hjM₀⟩
            have hjp_v : j ≤ v := hjM₀.trans (min_le_left _ _)
            have hjp_j₀ : j ≤ j₀ := hjM₀.trans (min_le_right _ _)
            refine ⟨⟨hj2, hjp_j₀.trans hj₀_le_J₀⟩, ?_,
              (hp_prime.pow_dvd_iff_le_factorization hm_ne).mpr hjp_v⟩
            have hj_le_floor : (j : ℝ) * Real.log p ≤ Real.log (x ^ (1 / 10 : ℝ)) := by
              rw [← le_div_iff₀ hlogp_pos]
              exact (Nat.cast_le.mpr hjp_j₀).trans (Nat.floor_le (div_nonneg
                (Real.log_nonneg (Real.one_le_rpow (by linarith) (by norm_num))) hlogp_pos.le))
            rw [← Real.log_pow] at hj_le_floor
            exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hj_le_floor
        rw [← Finset.sum_filter, hIcc_eq, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        exact_mod_cast (by omega : M₀ + 1 - 2 = M₀ - 1)
      rw [hsum_eq]
      exact hv_le_M₀
    calc ∑ p ∈ P₁₂, ((m.factorization p - 1 : ℕ) : ℝ)
        ≤ ∑ p ∈ P₁₂, 80 * ∑ j ∈ Finset.Icc 2 J₀,
            if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hpt3
      _ ≤ ∑ p ∈ S₁₂, 80 * ∑ j ∈ Finset.Icc 2 J₀,
            if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP₁₂_sub fun _ _ _ ↦ by
            refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ ?_)
            split_ifs <;> positivity
      _ = 80 * ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
            if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ m then (1 : ℝ) else 0 :=
          (Finset.mul_sum _ _ _).symm
  have h4_bd : ((∑ p ∈ P₄, m.factorization p : ℕ) : ℝ) ≤ 40 := by
    have hprod_ge_pow : (x ^ (1 / 20 : ℝ)) ^ (∑ p ∈ P₄, m.factorization p) ≤ (m : ℝ) := by
      have h1 : (x ^ (1 / 20 : ℝ)) ^ (∑ p ∈ P₄, m.factorization p) =
          ∏ p ∈ P₄, (x ^ (1 / 20 : ℝ)) ^ m.factorization p := by
        rw [Finset.prod_pow_eq_pow_sum]
      have h2 : ∏ p ∈ P₄, (x ^ (1 / 20 : ℝ)) ^ m.factorization p ≤
          ∏ p ∈ P₄, (p : ℝ) ^ m.factorization p :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
          pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hp).2.le _
      have h3 : ∏ p ∈ P₄, p ^ m.factorization p ∣ m := by
        have hsub : P₄ ⊆ m.primeFactors := Finset.filter_subset _ _
        calc ∏ p ∈ P₄, p ^ m.factorization p
            ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
              Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p ^ m.factorization p) hsub
          _ = m := by
              rw [← Nat.support_factorization m]
              exact Nat.prod_factorization_pow_eq_self hm_ne
      have h3_real : (∏ p ∈ P₄, (p : ℝ) ^ m.factorization p) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hm_pos h3
      exact h1.trans_le (h2.trans h3_real)
    have hlog_40 : ((∑ p ∈ P₄, m.factorization p : ℕ) : ℝ) * ((1 / 20 : ℝ) * Real.log x) ≤
        2 * Real.log x := by
      have h := Real.log_le_log (by positivity) (hprod_ge_pow.trans hm_le_sq)
      rwa [Real.log_pow, Real.log_pow, Real.log_rpow hx0, Nat.cast_ofNat] at h
    have h40_mul : ((∑ p ∈ P₄, m.factorization p : ℕ) : ℝ) * Real.log x ≤ 40 * Real.log x := by
      linarith
    exact le_of_mul_le_mul_right h40_mul hL_pos
  have hcast :
      (ArithmeticFunction.cardFactors m : ℝ) =
        (∑ p ∈ P₁, (1 : ℝ)) + (∑ p ∈ P₂, (1 : ℝ)) +
          (∑ p ∈ P₁₂, ((m.factorization p - 1 : ℕ) : ℝ)) +
          ((∑ p ∈ P₄, m.factorization p : ℕ) : ℝ) := by
    rw [hsplit_nat]; push_cast; rfl
  linarith

/-- Uniform `O(1)` first-moment bound for `ArithmeticFunction.cardFactors (signedShift σ n 1)`
under `sieveMeasure σ x A` for both signs `σ : Bool` and every `A ≥ 1`. -/
theorem eventually_expected_cardFactors_one_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ σ : Bool,
      ∫ n, (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ)
        ∂(sieveMeasure σ x A) ≤ B₀ := by
  obtain ⟨C_one, hC_one, hm1_all⟩ := eventually_sum_sieveMainTerm_medium_one_le
  have hA0 : 0 ≤ A := by linarith
  have hm1 := hm1_all hA0
  have hw_log : ∀ᶠ x : ℝ in atTop,
      400 * Real.log 4 / (wParam x * Real.log (wParam x)) ≤ 1 ∧
      2 * (2 * C_one + 1) / wParam x ≤ 1 := by
    have htw : Tendsto wParam atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20) Real.tendsto_log_atTop
    have hww : Tendsto (fun x : ℝ ↦ wParam x * Real.log (wParam x)) atTop atTop :=
      htw.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp htw)
    have h1 : Tendsto (fun x : ℝ ↦
        400 * Real.log 4 / (wParam x * Real.log (wParam x))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hww
    have h2 : Tendsto (fun x : ℝ ↦ 2 * (2 * C_one + 1) / wParam x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htw
    exact (h1.eventually (Iic_mem_nhds zero_lt_one)).and (h2.eventually (Iic_mem_nhds zero_lt_one))
  have hx_err : ∀ᶠ x : ℝ in atTop,
      x ^ (1 / 100 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 ∧
      x ^ (1 / 20 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 ∧
      x ^ (1 / 20 : ℝ) * (Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1) *
        (8 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
    have ht1 : Tendsto (fun x : ℝ ↦ 4 * x ^ (-(29 / 100 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 29 / 100)).const_mul 4
    have ht2 : Tendsto (fun x : ℝ ↦ 4 * x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
    have ht3 : Tendsto (fun x : ℝ ↦
        x ^ (1 / 20 : ℝ) * (Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1) *
          (8 * x ^ (-(3 / 10 : ℝ)))) atTop (𝓝 0) := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound
        (by norm_num : (0 : ℝ) < 1)
      have h0 : Tendsto (fun x : ℝ ↦ (1 / (10 * Real.log 2) + 1) * 8 * x ^ (-(1 / 8 : ℝ)))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
        have hx0 : 0 < x := by linarith
        have hpos : 0 ≤ Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1 :=
          add_nonneg (div_nonneg (Real.log_nonneg (Real.one_le_rpow hx1 (by norm_num)))
            (Real.log_pos (by norm_num)).le) zero_le_one
        positivity
      · filter_upwards [hlo, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
          eventually_ge_atTop (1 : ℝ)] with x hx hL1 hx1
        have hx0 : 0 < x := by linarith
        have hL0 : 0 ≤ Real.log x := zero_le_one.trans hL1
        rw [Real.norm_eq_abs, abs_of_nonneg hL0, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), one_mul] at hx
        have hlog10 : Real.log (x ^ (1 / 10 : ℝ)) = (1 / 10 : ℝ) * Real.log x :=
          Real.log_rpow hx0 _
        have h1x8 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        have hlin : Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1 ≤
            (1 / (10 * Real.log 2) + 1) * x ^ (1 / 8 : ℝ) := by
          rw [hlog10]
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          calc ((1 / 10 : ℝ) * Real.log x) / Real.log 2 + 1
              = (1 / (10 * Real.log 2)) * Real.log x + 1 := by ring
            _ ≤ (1 / (10 * Real.log 2)) * x ^ (1 / 8 : ℝ) + 1 * x ^ (1 / 8 : ℝ) := by
                gcongr
                linarith
            _ = (1 / (10 * Real.log 2) + 1) * x ^ (1 / 8 : ℝ) := by ring
        calc x ^ (1 / 20 : ℝ) * (Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1) *
              (8 * x ^ (-(3 / 10 : ℝ)))
            ≤ x ^ (1 / 20 : ℝ) * ((1 / (10 * Real.log 2) + 1) * x ^ (1 / 8 : ℝ)) *
              (8 * x ^ (-(3 / 10 : ℝ))) := by gcongr
          _ = (1 / (10 * Real.log 2) + 1) * 8 *
                (x ^ (1 / 20 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (-(3 / 10 : ℝ))) := by ring
          _ = (1 / (10 * Real.log 2) + 1) * 8 * x ^ (-(1 / 8 : ℝ)) := by
                rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
                congr 2; norm_num
    have he1 : ∀ᶠ x : ℝ in atTop, x ^ (1 / 100 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
      filter_upwards [ht1.eventually (Iic_mem_nhds zero_lt_one),
        eventually_gt_atTop (0 : ℝ)] with x hx hx0
      calc x ^ (1 / 100 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ)))
          = 4 * (x ^ (1 / 100 : ℝ) * x ^ (-(3 / 10 : ℝ))) := by ring
        _ = 4 * x ^ (-(29 / 100 : ℝ)) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ 1 := hx
    have he2 : ∀ᶠ x : ℝ in atTop, x ^ (1 / 20 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
      filter_upwards [ht2.eventually (Iic_mem_nhds zero_lt_one),
        eventually_gt_atTop (0 : ℝ)] with x hx hx0
      calc x ^ (1 / 20 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ)))
          = 4 * (x ^ (1 / 20 : ℝ) * x ^ (-(3 / 10 : ℝ))) := by ring
        _ = 4 * x ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ 1 := hx
    exact he1.and (he2.and (ht3.eventually (Iic_mem_nhds zero_lt_one)))
  have hlogx_large : ∀ᶠ x : ℝ in atTop,
      Real.exp 1 < wParam x ∧ 30 * (A + 1) / ((1 / 100 : ℝ) * Real.log x) ≤ 1 := by
    have htw : Tendsto wParam atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20) Real.tendsto_log_atTop
    have h1 := htw.eventually (eventually_gt_atTop (Real.exp 1))
    have h2 : ∀ᶠ x : ℝ in atTop, 3000 * (A + 1) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3000 * (A + 1)))
    filter_upwards [h1, h2] with x hx1 hx2
    refine ⟨hx1, ?_⟩
    have hL_pos : 0 < Real.log x := by linarith
    rw [div_le_one (by positivity)]
    linarith
  have hlog5A_nn : 0 ≤ Real.log (5 * (A + 1)) := Real.log_nonneg (by linarith)
  refine ⟨2 * C_one + 1000 + 48 * (Real.log (5 * (A + 1)) + 1), by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_one_le_KParam,
    eventually_two_le_wParam, eventually_wParam_le_RParam hA0,
    eventually_sieveMainProd_ge hA0, eventually_sieveMass_asymp hA0,
    eventually_sieveSum_crt_approx hA0, hm1,
    eventually_sieveMeasure_squarefree_dvd_le hA0, eventually_sieveMeasure_primePow_cancel hA0,
    hw_log, hx_err, hlogx_large] with
    x hx3 hK1 hw2 hwR hprod_ge ⟨_, hmass⟩ hcrt hm1_x hsq_dvd hpp_cancel ⟨hw_tsum, hw_s1⟩
    ⟨he1, he2, he3⟩ ⟨hw_exp, hlog_30⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  have hwR1 : wParam x ≤ RParam x A 1 := hwR 1 le_rfl
  have hKPlus1 : ((1 : ℕ) : ℝ) ≤ KPlusParam x := by
    rw [KPlusParam_def, Nat.cast_one]
    exact Real.one_le_rpow hx1 (by norm_num)
  have hR1_eq : RParam x A 1 = x ^ (1 / (100 * (A + 1))) := by
    rw [RParam_of_le hK1]; simp
  have hR1_le : RParam x A 1 ≤ x ^ (1 / 20 : ℝ) := by
    rw [hR1_eq]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2R1 : 2 ≤ RParam x A 1 := by
    have hexp30 : (2 : ℝ) ≤ Real.exp (30 : ℝ) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact this.trans (Real.exp_le_exp.mpr (by norm_num))
    have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogR1 : 30 ≤ Real.log (RParam x A 1) := by
      rw [hR1_eq, Real.log_rpow hx0]
      by_contra! hlt
      have hdiv_lt : (1 / (100 * (A + 1)) : ℝ) * Real.log x =
          ((1 / 100 : ℝ) * Real.log x) / (A + 1) := by
        field_simp [(by linarith : A + 1 ≠ 0)]
      rw [hdiv_lt, div_lt_iff₀ (by positivity)] at hlt
      have : 1 < 30 * (A + 1) / ((1 / 100 : ℝ) * Real.log x) :=
        (one_lt_div (by positivity)).mpr hlt
      linarith
    calc (2 : ℝ) ≤ Real.exp 30 := hexp30
      _ ≤ Real.exp (Real.log (RParam x A 1)) := Real.exp_le_exp.mpr hlogR1
      _ = RParam x A 1 := Real.exp_log (RParam_pos (by linarith) 1)
  have hmp_pos : 0 < sieveMainProd x A := (Real.rpow_pos_of_pos hx0 _).trans_le hprod_ge
  let S₁ : Finset ℕ := (Finset.Icc 1 ⌊RParam x A 1⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  let S₂ : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 20 : ℝ)⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ RParam x A 1 < (p : ℝ))
  let S₁₂ : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 20 : ℝ)⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  let J₀ : ℕ := ⌊Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2⌋₊
  intro σ
  obtain ⟨_, hlo, _, hx38, hm_pos⟩ := hmass σ
  have hw_le_m : ∀ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      sieveWeight gevreyAutoconvBumpTilted σ x A n *
          (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ) ≤
        sieveWeight gevreyAutoconvBumpTilted σ x A n *
          ((∑ p ∈ S₁, if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
           (∑ p ∈ S₂, if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
           80 * (∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
             if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
           40) := fun n hn ↦ by
    by_cases hW : modulusW x ∣ n
    · exact mul_le_mul_of_nonneg_left
        (cardFactors_signedShift_one_le hx3 hw2 hR1_le hn hW) (sieveWeight_nonneg _ _ _ _ _)
    · rw [sieveWeight_eq_zero_of_not_dvd_modulusW hW, zero_mul, zero_mul]
  have hint_eq := integral_sieveMeasure hm_pos
    (fun n ↦ (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ))
  have hsum_split :
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          sieveWeight gevreyAutoconvBumpTilted σ x A n *
            ((∑ p ∈ S₁, if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
             (∑ p ∈ S₂, if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) +
             80 * (∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
               if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then
                 (1 : ℝ)
               else 0) + 40)) / sieveMass σ x A =
        (∑ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1}) +
        (∑ p ∈ S₂, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1}) +
        80 * (∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
          if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
            (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
          else 0) + 40 := by
    have hterm_dvd : ∀ d : ℕ,
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            sieveWeight gevreyAutoconvBumpTilted σ x A n *
              (if d ∣ signedShift σ n 1 then (1 : ℝ) else 0)) / sieveMass σ x A =
          (sieveMeasure σ x A).real {n : ℕ | d ∣ signedShift σ n 1} := fun d ↦ by
      rw [sieveMeasure_real_dvd_eq hm_pos, sieveSum_def]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp
    have hterm_ite : ∀ p j : ℕ,
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            sieveWeight gevreyAutoconvBumpTilted σ x A n *
              (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then
                (1 : ℝ)
              else 0)) / sieveMass σ x A =
          if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
            (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
          else 0 := fun p j ↦ by
      by_cases hpj : (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ)
      · rw [ite_eq_left hpj, ← hterm_dvd (p ^ j)]
        simp_rw [and_iff_right hpj]
      · rw [ite_eq_right hpj]
        have hz : ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            sieveWeight gevreyAutoconvBumpTilted σ x A n *
              (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then
                (1 : ℝ)
              else 0) =
            0 := Finset.sum_eq_zero fun n _ ↦ by
          rw [ite_eq_right (fun h ↦ hpj h.1), mul_zero]
        rw [hz, zero_div]
    simp only [mul_add, Finset.sum_add_distrib]
    have h40 : (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, sieveWeight gevreyAutoconvBumpTilted σ x A n * 40) /
        sieveMass σ x A = 40 := by
      rw [← Finset.sum_mul, ← sieveMass_eq_sum, mul_div_cancel_left₀ _ hm_pos.ne']
    have hS1 :
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            sieveWeight gevreyAutoconvBumpTilted σ x A n *
              ∑ p ∈ S₁, if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) / sieveMass σ x A =
          ∑ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ ↦ hterm_dvd p
    have hS2 :
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            sieveWeight gevreyAutoconvBumpTilted σ x A n *
              ∑ p ∈ S₂, if p ∣ signedShift σ n 1 then (1 : ℝ) else 0) / sieveMass σ x A =
          ∑ p ∈ S₂, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ ↦ hterm_dvd p
    have hS12 :
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
            sieveWeight gevreyAutoconvBumpTilted σ x A n *
              (80 * ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
                if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then
                  (1 : ℝ)
                else 0)) / sieveMass σ x A =
          80 * ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
            if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
              (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
            else 0 := by
      have hrewrite :
          (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
              sieveWeight gevreyAutoconvBumpTilted σ x A n *
                (80 * ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
                  if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then
                    (1 : ℝ)
                  else 0)) =
            80 * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
              sieveWeight gevreyAutoconvBumpTilted σ x A n *
                (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) ∧ p ^ j ∣ signedShift σ n 1 then
                  (1 : ℝ)
                else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrewrite, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ hterm_ite p j
    rw [add_div, add_div, add_div, h40, hS1, hS2, hS12]
  have hint_le :
      ∫ n, (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ) ∂(sieveMeasure σ x A) ≤
        (∑ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1}) +
        (∑ p ∈ S₂, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1}) +
        80 * (∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
          if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
            (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
          else 0) + 40 := by
    rw [hint_eq, ← hsum_split]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum hw_le_m) hm_pos.le
  have hbd_S1 : ∑ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} ≤
      2 * C_one + 1 := by
    have hpt : ∀ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} ≤
        2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A 1 p| / sieveMainProd x A) +
          4 * x ^ (-(3 / 10 : ℝ)) := fun p hp ↦ by
      have hp_p : p.Prime := (Finset.mem_filter.mp hp).2.1
      have hp_w : wParam x < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
      have hcop : Nat.Coprime p (primorialW x) :=
        (prime_coprime_primorialW_iff hw0 hp_p).mpr hp_w
      have hcrt_bd := sieveMeasure_real_dvd_le_of_crt hx38 hlo hmp_pos
        (hcrt σ 1 le_rfl hKPlus1 p hp_p.one_le hp_p.squarefree hcop) hx0
      have h35 : 4 * x ^ (-(35 / 100 : ℝ)) ≤ 4 * x ^ (-(3 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
      exact hcrt_bd.trans (add_le_add le_rfl h35)
    have hmain1 :
        ∑ p ∈ S₁, 2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A 1 p| / sieveMainProd x A) ≤
          2 * C_one := by
      calc ∑ p ∈ S₁, 2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A 1 p| / sieveMainProd x A)
          = (2 / sieveMainProd x A) *
              ∑ p ∈ S₁, |sieveMainTerm gevreyAutoconvBumpTilted x A 1 p| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 / sieveMainProd x A) * (C_one * sieveMainProd x A) :=
            mul_le_mul_of_nonneg_left hm1_x (by positivity)
        _ = 2 * C_one := by field_simp [hmp_pos.ne']
    have hS1_card : (S₁.card : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
      have h1 : S₁.card ≤ ⌊RParam x A 1⌋₊ :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
      have hxA_le : RParam x A 1 ≤ x ^ (1 / 100 : ℝ) := by
        rw [hR1_eq]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact (Nat.cast_le.mpr h1).trans
        ((Nat.floor_le (RParam_pos (by linarith) 1).le).trans hxA_le)
    have herr1 : ∑ _p ∈ S₁, (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hS1_card (by positivity)).trans he1
    exact (Finset.sum_le_sum hpt).trans
      ((Finset.sum_add_distrib).le.trans (add_le_add hmain1 herr1))
  have hS2_pt : ∀ p ∈ S₂,
      (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} ≤ 48 / (p : ℝ) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_p, hpR⟩
    have hp20 : (p : ℝ) ≤ x ^ (1 / 20 : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hpI).2
    have hpx5 : (p : ℝ) ≤ x ^ (1 / 5 : ℝ) :=
      hp20.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have hpw : wParam x < (p : ℝ) := hwR1.trans_lt hpR
    have hbd := hsq_dvd σ 1 p le_rfl hKPlus1 hp_p.one_le hp_p.squarefree
      (fun q hq ↦ by
        have hqp : q = p := by simpa [hp_p.primeFactors] using hq
        exact hqp ▸ hpw) hpx5
    rw [hp_p.primeFactors, Finset.card_singleton, pow_one] at hbd
    have h48 : (6 : ℝ) * (8 / (p : ℝ)) = 48 / (p : ℝ) := by ring
    linarith
  have hbd_S2 :
      ∑ p ∈ S₂, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} ≤
        48 * (Real.log (5 * (A + 1)) + 1) := by
    have hsum_inv : ∑ p ∈ S₂, (p : ℝ)⁻¹ ≤ Real.log (5 * (A + 1)) + 1 := by
      have hle := sum_inv_primes_Ioc_le (R := RParam x A 1) (T := x ^ (1 / 20 : ℝ)) h2R1 hR1_le
      have hlogR1 : Real.log (RParam x A 1) = (1 / (100 * (A + 1))) * Real.log x := by
        rw [hR1_eq, Real.log_rpow hx0]
      have hlog20 : Real.log (x ^ (1 / 20 : ℝ)) = (1 / 20 : ℝ) * Real.log x := Real.log_rpow hx0 _
      have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hratio : Real.log (x ^ (1 / 20 : ℝ)) / Real.log (RParam x A 1) = 5 * (A + 1) := by
        rw [hlogR1, hlog20]
        field_simp [hL_pos.ne', (by linarith : A + 1 ≠ 0)]; norm_num
      have h30_le : 30 / Real.log (RParam x A 1) ≤ 1 := by
        rw [hlogR1]
        have heq : 30 / ((1 / (100 * (A + 1))) * Real.log x) =
            30 * (A + 1) / ((1 / 100 : ℝ) * Real.log x) := by
          field_simp [hL_pos.ne', (by linarith : A + 1 ≠ 0)]
        rwa [heq]
      rw [hratio] at hle
      linarith
    calc ∑ p ∈ S₂, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1}
        ≤ ∑ p ∈ S₂, 48 / (p : ℝ) := Finset.sum_le_sum hS2_pt
      _ = 48 * ∑ p ∈ S₂, (p : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 48 * (Real.log (5 * (A + 1)) + 1) := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
  have hbd_S12 :
      ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
        (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
          (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
        else 0) ≤ 3 := by
    have hpt_pj : ∀ p ∈ S₁₂, ∀ j ∈ Finset.Icc 2 J₀,
        (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
          (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
        else 0) ≤
          (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) +
            8 * x ^ (-(3 / 10 : ℝ)) := fun p hp j hj ↦ by
      split_ifs with hpj
      · have hcancel := hpp_cancel σ 1 le_rfl hKPlus1 {p} (fun _ ↦ j)
          (fun q hq ↦ by
            rw [Finset.mem_singleton] at hq; subst hq
            exact ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2,
              (Finset.mem_Icc.mp hj).1⟩)
        simp only [Finset.prod_singleton, Nat.cast_pow] at hcancel
        have h_err : x ^ (-(3 / 10 : ℝ)) ≤ 8 * x ^ (-(3 / 10 : ℝ)) := by
          linarith [Real.rpow_pos_of_pos hx0 (-(3 / 10 : ℝ))]
        exact (abs_le.mp hcancel).2 |> fun h ↦ by linarith
      · positivity
    have hsum_pt :
        ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
          (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
            (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
          else 0) ≤
        (∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
          (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)) +
        ∑ _p ∈ S₁₂, ∑ _j ∈ Finset.Icc 2 J₀, 8 * x ^ (-(3 / 10 : ℝ)) := by
      have h1 : ∀ p ∈ S₁₂,
          ∑ j ∈ Finset.Icc 2 J₀,
            (if (p : ℝ) ^ j ≤ x ^ (1 / 10 : ℝ) then
              (sieveMeasure σ x A).real {n : ℕ | p ^ j ∣ signedShift σ n 1}
            else 0) ≤
          (∑ j ∈ Finset.Icc 2 J₀,
            (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)) +
            ∑ _j ∈ Finset.Icc 2 J₀, 8 * x ^ (-(3 / 10 : ℝ)) := fun p hp ↦
        (Finset.sum_le_sum fun j hj ↦ hpt_pj p hp j hj).trans_eq (Finset.sum_add_distrib)
      exact (Finset.sum_le_sum h1).trans_eq (Finset.sum_add_distrib)
    have hS12_eq : S₁₂ = S₁ ∪ S₂ := by
      ext p; simp only [S₁₂, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hp20⟩, hp_p, hpw⟩
        by_cases hpR : (p : ℝ) ≤ RParam x A 1
        · exact Or.inl ⟨⟨hp1, (Nat.le_floor_iff (RParam_pos (by linarith) 1).le).mpr hpR⟩,
            hp_p, hpw⟩
        · exact Or.inr ⟨⟨hp1, hp20⟩, hp_p, lt_of_not_ge hpR⟩
      · rintro (⟨⟨hp1, hpR⟩, hp_p, hpw⟩ | ⟨⟨hp1, hp20⟩, hp_p, hpR⟩)
        · have hpR_real : (p : ℝ) ≤ RParam x A 1 :=
            (Nat.le_floor_iff (RParam_pos (by linarith) 1).le).mp hpR
          exact ⟨⟨hp1, (Nat.le_floor_iff (by positivity)).mpr (hpR_real.trans hR1_le)⟩,
            hp_p, hpw⟩
        · exact ⟨⟨hp1, hp20⟩, hp_p, hwR1.trans_lt hpR⟩
    have hS1_pow :
        ∑ p ∈ S₁, ∑ j ∈ Finset.Icc 2 J₀,
            (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) ≤ 1 := by
      have hterm : ∀ p ∈ S₁,
          ∑ j ∈ Finset.Icc 2 J₀,
              (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) ≤
            (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} *
              (2 / wParam x) := fun p hp ↦ by
        have hpw : wParam x < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
        have h2p_nat : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
        have h2p : ∑ j ∈ Finset.Icc 2 J₀, ((p : ℝ) ^ (j - 1))⁻¹ ≤ 2 / wParam x :=
          (sum_inv_pow_Icc_two_le h2p_nat J₀).trans
            (div_le_div_of_nonneg_left (by norm_num) (by linarith) hpw.le)
        calc ∑ j ∈ Finset.Icc 2 J₀,
                (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)
            = (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} *
                ∑ j ∈ Finset.Icc 2 J₀, ((p : ℝ) ^ (j - 1))⁻¹ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ div_eq_mul_inv _ _
          _ ≤ (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} * (2 / wParam x) :=
              mul_le_mul_of_nonneg_left h2p MeasureTheory.measureReal_nonneg
      calc ∑ p ∈ S₁, ∑ j ∈ Finset.Icc 2 J₀,
              (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)
          ≤ ∑ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} * (2 / wParam x) :=
            Finset.sum_le_sum hterm
        _ = (∑ p ∈ S₁, (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1}) *
              (2 / wParam x) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * C_one + 1) * (2 / wParam x) :=
            mul_le_mul_of_nonneg_right hbd_S1 (by positivity)
        _ = 2 * (2 * C_one + 1) / wParam x := by ring
        _ ≤ 1 := hw_s1
    have hS2_pow :
        ∑ p ∈ S₂, ∑ j ∈ Finset.Icc 2 J₀,
            (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) ≤ 1 := by
      have hterm : ∀ p ∈ S₂,
          ∑ j ∈ Finset.Icc 2 J₀,
              (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) ≤
            96 * (1 / (p : ℝ) ^ 2) := fun p hp ↦ by
        have hpR : RParam x A 1 < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := h2R1.trans hpR.le
        have h2p : ∑ j ∈ Finset.Icc 2 J₀, ((p : ℝ) ^ (j - 1))⁻¹ ≤ 2 / (p : ℝ) :=
          sum_inv_pow_Icc_two_le hp2 J₀
        have hmu_le : (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} ≤ 48 / (p : ℝ) :=
          hS2_pt p hp
        calc ∑ j ∈ Finset.Icc 2 J₀,
                (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)
            = (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} *
                ∑ j ∈ Finset.Icc 2 J₀, ((p : ℝ) ^ (j - 1))⁻¹ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ div_eq_mul_inv _ _
          _ ≤ (48 / (p : ℝ)) * (2 / (p : ℝ)) :=
              mul_le_mul hmu_le h2p (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 96 * (1 / (p : ℝ) ^ 2) := by ring
      have htsum_sub :
          ∑ p ∈ S₂, (1 / (p : ℝ) ^ 2) ≤
            ∑' p : ℕ, (if p.Prime ∧ wParam x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
        have h1 : ∑ p ∈ S₂, (1 / (p : ℝ) ^ 2) =
            ∑ p ∈ S₂, (if p.Prime ∧ wParam x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
          Finset.sum_congr rfl fun p hp ↦ by
            have hp_p : p.Prime := (Finset.mem_filter.mp hp).2.1
            have hpR : RParam x A 1 < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
            have hpw : wParam x < (p : ℝ) := hwR1.trans_lt hpR
            exact (ite_eq_left ⟨hp_p, hpw⟩).symm
        rw [h1]
        exact (EulerProduct.summable_prime_gt_one_div_sq (wParam x)).sum_le_tsum S₂
          (fun _ _ ↦ by split_ifs <;> positivity)
      have htsum_bd := EulerProduct.tsum_prime_gt_one_div_sq_le hw_exp
      have h96_le : 96 * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) ≤ 1 := by
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have he1 : (1 : ℝ) < wParam x := by
          have : (1 : ℝ) < Real.exp 1 := by
            linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
          linarith
        have hwlog_pos : 0 < wParam x * Real.log (wParam x) :=
          mul_pos (by linarith) (Real.log_pos he1)
        calc 96 * (4 * Real.log 4 / (wParam x * Real.log (wParam x)))
            = 384 * Real.log 4 / (wParam x * Real.log (wParam x)) := by ring
          _ ≤ 400 * Real.log 4 / (wParam x * Real.log (wParam x)) := by gcongr; norm_num
          _ ≤ 1 := hw_tsum
      calc ∑ p ∈ S₂, ∑ j ∈ Finset.Icc 2 J₀,
              (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)
          ≤ ∑ p ∈ S₂, 96 * (1 / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = 96 * ∑ p ∈ S₂, (1 / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ 96 * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) :=
            mul_le_mul_of_nonneg_left (htsum_sub.trans htsum_bd) (by norm_num)
        _ ≤ 1 := h96_le
    have herr_pow :
        ∑ _p ∈ S₁₂, ∑ _j ∈ Finset.Icc 2 J₀, (8 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
      have hS12_card : (S₁₂.card : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
        have h1 : S₁₂.card ≤ ⌊x ^ (1 / 20 : ℝ)⌋₊ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have hJ_card :
          ((Finset.Icc 2 J₀).card : ℝ) ≤ Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1 := by
        have h1 : (Finset.Icc 2 J₀).card ≤ J₀ := by simp [Nat.card_Icc]
        have hJ_nonneg : 0 ≤ Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (Real.one_le_rpow hx1 (by norm_num)))
            (Real.log_pos (by norm_num)).le
        have h2 : (J₀ : ℝ) ≤ Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 := Nat.floor_le hJ_nonneg
        exact ((Nat.cast_le.mpr h1).trans h2).trans (le_add_of_nonneg_right zero_le_one)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
      calc (S₁₂.card : ℝ) * (((Finset.Icc 2 J₀).card : ℝ) * (8 * x ^ (-(3 / 10 : ℝ))))
          = ((S₁₂.card : ℝ) * ((Finset.Icc 2 J₀).card : ℝ)) *
              (8 * x ^ (-(3 / 10 : ℝ))) := by ring
        _ ≤ (x ^ (1 / 20 : ℝ) * (Real.log (x ^ (1 / 10 : ℝ)) / Real.log 2 + 1)) *
              (8 * x ^ (-(3 / 10 : ℝ))) := by gcongr
        _ ≤ 1 := he3
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have h1_le : (p : ℝ) ≤ RParam x A 1 :=
        (Nat.le_floor_iff (RParam_pos (by linarith) 1).le).mp
          (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have h2_gt : RParam x A 1 < (p : ℝ) := (Finset.mem_filter.mp h2).2.2
      linarith
    have hsplit12 :
        ∑ p ∈ S₁₂, ∑ j ∈ Finset.Icc 2 J₀,
            (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) =
          (∑ p ∈ S₁, ∑ j ∈ Finset.Icc 2 J₀,
              (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1)) +
          ∑ p ∈ S₂, ∑ j ∈ Finset.Icc 2 J₀,
              (sieveMeasure σ x A).real {n : ℕ | p ∣ signedShift σ n 1} / (p : ℝ) ^ (j - 1) := by
      rw [hS12_eq, Finset.sum_union hdisj]
    linarith
  linarith

end Papers.arxiv_2604_15042
