module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Papers.arxiv_2601_15877.Defs
public import Papers.arxiv_2601_15877.MonomialVisibility
public import Papers.arxiv_2601_15877.RootSpacing

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-!
# Asymptotic Density 1 and Chaubey--Pandey--Regavim Lower Bounds

Formalizes the main density-1 theorem and Chaubey--Pandey--Regavim lower bounds from
`main.tex` (`arXiv:2601.15877v1`), Section 3:
the repaired density-1 theorem for non-monomial polynomials `P ∈ ℕ[X]` with zero constant term
(Corollary 3.10, `main.tex:592–596`) and unconditional proofs of the Chaubey--Pandey--Regavim
Euler-product lower bounds `𝒞_{p,q}` and `𝒞_{p,q}^*` (Theorems 3.3 and 3.4,
`main.tex:347–370`).

## Main declarations

- `Papers.arxiv_2601_15877.hasPolyDensity_visibleSet_one`,
  `Papers.arxiv_2601_15877.polyDensity_visibleSet_eq_one`:
  repaired Corollary 3.10 proving `HasPolyDensity (visibleSet P) 1` and
  `polyDensity (visibleSet P) = 1` for every polynomial `P ∈ ℕ[X]` with zero constant term and at
  least two nonzero positive-degree coefficients.
- `Papers.arxiv_2601_15877.cprPrimeConst_le_polyDensity`,
  `Papers.arxiv_2601_15877.cprCoprimeConst_le_polyDensity`:
  unconditional lower bounds `𝒞_{p,q} ≤ polyDensity (quadraticVisibleSet p q)` (Theorem 3.3)
  and `𝒞_{p,q}^* ≤ polyDensity (quadraticVisibleSet p q)` (Theorem 3.4).

## Source correspondence

- `main.tex:592–596`: `hasPolyDensity_visibleSet_one`, `polyDensity_visibleSet_eq_one`
  (repaired Corollary 3.10).
- `main.tex:347–358`: `cprPrimeConst_le_polyDensity` (Theorem 3.3).
- `main.tex:360–370`: `cprCoprimeConst_le_polyDensity` (Theorem 3.4).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Filter Polynomial
open scoped Topology

private lemma card_Icc_filter_dvd {N d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 N).filter fun b ↦ d ∣ b).card = N / d := by
  have himg : (Finset.Icc 1 N).filter (fun b ↦ d ∣ b) =
      (Finset.Icc 1 (N / d)).image (· * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨⟨hx1, hxN⟩, ⟨q, hxq⟩⟩ ↦ ⟨q, ⟨by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [hxq] at hx1
      · omega, (Nat.le_div_iff_mul_le hd).mpr (by linarith [mul_comm d q])⟩,
      (mul_comm q d).trans hxq.symm⟩, ?_⟩
    rintro ⟨q, ⟨hq1, hqM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hq1 hd, (Nat.le_div_iff_mul_le hd).mp hqM⟩, dvd_mul_left d q⟩
  rw [himg, Finset.card_image_of_injective _ (mul_left_injective₀ hd.ne'),
    Nat.card_Icc, Nat.add_sub_cancel]

section NonMonomialDensityOne

private lemma scalar_linear_approx {k : ℕ} (hk2 : 2 ≤ k)
    {L' L c_k c_k1 e1 ea et a t : ℝ}
    (hL' : 1 ≤ L') (hLL : L' < L) (hck : 1 ≤ c_k) (hck1 : 0 ≤ c_k1)
    (he1_nonneg : 0 ≤ e1) (he1_ck : c_k ≤ e1 + 1) (he1_ck1 : c_k1 ≤ e1 + 1)
    (ht1 : 1 ≤ t) (hta : t < a) (heq : L' * ea = L * et)
    (ha_lead1 : c_k * a ^ k ≤ ea) (ha_lead2 : ea - c_k * a ^ k ≤ e1 * a ^ (k - 1))
    (ht_lead1 : c_k * t ^ k ≤ et) (ht_lead2 : et - c_k * t ^ k ≤ e1 * t ^ (k - 1))
    (ht_all : et ≤ e1 * t ^ k)
    (ha_two1 : c_k * a ^ k + c_k1 * a ^ (k - 1) ≤ ea)
    (ha_two2 : ea - (c_k * a ^ k + c_k1 * a ^ (k - 1)) ≤ e1 * a ^ (k - 2))
    (ht_two1 : c_k * t ^ k + c_k1 * t ^ (k - 1) ≤ et)
    (ht_two2 : et - (c_k * t ^ k + c_k1 * t ^ (k - 1)) ≤ e1 * t ^ (k - 2)) :
    |a - (L / L') ^ ((1 : ℝ) / (k : ℝ)) * t -
      (-(((L' * ((L / L') ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) - L) * c_k1) /
        (L' * c_k * (k : ℝ) * ((L / L') ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1))))| ≤
      6 * (k : ℝ) ^ 2 * (e1 + 1) ^ (3 * k + 1) * L ^ (3 * k + 1) / t := by
  have hL'_pos : 0 < L' := by linarith
  have hL_pos : 0 < L := by linarith
  have ht_pos : 0 < t := by linarith
  have ha_pos : 0 < a := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  obtain ⟨M_P, hMP⟩ : ∃ M_P : ℝ, M_P = e1 + 1 := ⟨_, rfl⟩
  rw [← hMP]
  have hMP_ge1 : 1 ≤ M_P := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hLMP_ge1 : 1 ≤ L * M_P := one_le_mul_of_one_le_of_one_le hL_ge1 hMP_ge1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (L / L') ^ ((1 : ℝ) / (k : ℝ)) := ⟨_, rfl⟩
  rw [← hα]
  have hLL_rat_ge1 : 1 ≤ L / L' := (one_le_div hL'_pos).mpr hLL.le
  have hα_ge1 : 1 ≤ α := hα ▸ Real.one_le_rpow hLL_rat_ge1 (by positivity)
  have hα_le_L : α ≤ L := by
    rw [hα]
    exact (Real.rpow_le_rpow_of_exponent_le hLL_rat_ge1
      ((div_le_one hk_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k)))).trans
      (by rw [Real.rpow_one]; exact div_le_self hL_pos.le hL')
  have hα_pow : α ^ k = L / L' := by
    rw [hα, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  have ha_le : a ≤ L * M_P * t := by
    have hpow_le : a ^ k ≤ (L * M_P * t) ^ k := by
      calc a ^ k ≤ c_k * a ^ k := le_mul_of_one_le_left (pow_nonneg ha_pos.le k) hck
        _ ≤ ea := ha_lead1
        _ ≤ L' * ea := le_mul_of_one_le_left (le_trans (by positivity) ha_lead1) hL'
        _ = L * et := heq
        _ ≤ L * (e1 * t ^ k) := mul_le_mul_of_nonneg_left ht_all hL_pos.le
        _ ≤ (L * M_P) * t ^ k := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht_pos.le k)) hL_pos.le
        _ ≤ (L * M_P) ^ k * t ^ k :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hLMP_ge1 (by omega)) (pow_nonneg ht_pos.le k)
        _ = (L * M_P * t) ^ k := (mul_pow _ _ _).symm
    exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hpow_le
  have hαt_le : α * t ≤ L * M_P * t :=
    (mul_le_mul_of_nonneg_right hα_le_L ht_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL_pos.le hMP_ge1) ht_pos.le)
  obtain ⟨M_x, hMx⟩ : ∃ M_x : ℝ, M_x = max a (α * t) := ⟨_, rfl⟩
  have hMx_le : M_x ≤ L * M_P * t := hMx ▸ max_le ha_le hαt_le
  have hMx_nonneg : 0 ≤ M_x := le_trans ha_pos.le (hMx ▸ le_max_left _ _)
  have hα_subst : L' * c_k * (α * t) ^ k = L * c_k * t ^ k := by
    rw [mul_pow, hα_pow]; field_simp [hL'_pos.ne']
  have happrox_diff : ∀ {u_a u_t : ℝ} {m : ℕ},
      u_a ≤ ea → ea - u_a ≤ e1 * a ^ m → u_t ≤ et → et - u_t ≤ e1 * t ^ m →
      |L' * u_a - L * u_t| ≤ L * M_P * (L * M_P * t) ^ m := by
    intro u_a u_t m hua1 hua2 hut1 hut2
    have hsplit : L' * u_a - L * u_t = L * (et - u_t) - L' * (ea - u_a) := by linarith
    have ht_b : 0 ≤ L * (et - u_t) ∧ L * (et - u_t) ≤ L * M_P * (L * M_P * t) ^ m :=
      ⟨mul_nonneg hL_pos.le (sub_nonneg.mpr hut1),
        (mul_le_mul_of_nonneg_left hut2 hL_pos.le).trans (by
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL_pos.le)
            (pow_le_pow_left₀ ht_pos.le (le_trans hta.le ha_le) _)
            (pow_nonneg ht_pos.le _) (by positivity))⟩
    have ha_b : 0 ≤ L' * (ea - u_a) ∧ L' * (ea - u_a) ≤ L * M_P * (L * M_P * t) ^ m :=
      ⟨mul_nonneg hL'_pos.le (sub_nonneg.mpr hua1),
        (mul_le_mul_of_nonneg_left hua2 hL'_pos.le).trans (by
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul hLL.le (by linarith) he1_nonneg hL_pos.le)
            (pow_le_pow_left₀ ha_pos.le ha_le _) (pow_nonneg ha_pos.le _) (by positivity))⟩
    rw [hsplit, abs_le]; exact ⟨by linarith, by linarith⟩
  have hlead_diff : |L' * c_k * (a ^ k - (α * t) ^ k)| ≤ L ^ k * M_P ^ k * t ^ (k - 1) := by
    have h1 := happrox_diff ha_lead1 ha_lead2 ht_lead1 ht_lead2
    have hpow_eq : L * M_P * (L * M_P * t) ^ (k - 1) = L ^ k * M_P ^ k * t ^ (k - 1) := by
      rw [mul_pow, mul_pow]
      have hk_sub : (k - 1) + 1 = k := by omega
      calc L * M_P * (L ^ (k - 1) * M_P ^ (k - 1) * t ^ (k - 1))
          = (L ^ (k - 1) * L) * (M_P ^ (k - 1) * M_P) * t ^ (k - 1) := by ring
        _ = L ^ k * M_P ^ k * t ^ (k - 1) := by rw [← pow_succ, ← pow_succ, hk_sub]
    have hrew : L' * c_k * (a ^ k - (α * t) ^ k) = L' * (c_k * a ^ k) - L * (c_k * t ^ k) := by
      rw [mul_sub, hα_subst]; ring
    rw [hrew]; exact h1.trans_eq hpow_eq
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = a - α * t := ⟨_, rfl⟩
  rw [← hδ]
  have hδ_bound : |δ| ≤ L ^ k * M_P ^ k := by
    have hgeom := geom_sum₂_mul a (α * t) k
    have hsum_ge : (k : ℝ) * t ^ (k - 1) ≤
        ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i) := by
      calc (k : ℝ) * t ^ (k - 1) = ∑ _i ∈ Finset.range k, t ^ (k - 1) := by simp
        _ ≤ ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_lt : i < k := Finset.mem_range.mp hi
            have hexp : i + (k - 1 - i) = k - 1 := by omega
            calc t ^ (k - 1) = t ^ i * t ^ (k - 1 - i) := by rw [← pow_add, hexp]
              _ ≤ a ^ i * (α * t) ^ (k - 1 - i) :=
                  mul_le_mul (pow_le_pow_left₀ ht_pos.le hta.le i)
                    (pow_le_pow_left₀ ht_pos.le (le_mul_of_one_le_left ht_pos.le hα_ge1) _)
                    (pow_nonneg ht_pos.le _) (pow_nonneg ha_pos.le i)
    have hfac_ge : t ^ (k - 1) ≤
        L' * c_k * ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i) :=
      (le_mul_of_one_le_left (pow_nonneg ht_pos.le _) hk_ge1_r).trans
        (hsum_ge.trans (le_mul_of_one_le_left (le_trans (by positivity) hsum_ge)
          (one_le_mul_of_one_le_of_one_le hL' hck)))
    have hprod_eq : L' * c_k * (a ^ k - (α * t) ^ k) =
        (L' * c_k * ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i)) * δ := by
      rw [← hgeom, hδ]; ring
    rw [hprod_eq, abs_mul, abs_of_nonneg (le_trans (pow_nonneg ht_pos.le _) hfac_ge)] at hlead_diff
    have hmul_le : |δ| * t ^ (k - 1) ≤ (L ^ k * M_P ^ k) * t ^ (k - 1) := by
      calc |δ| * t ^ (k - 1) = t ^ (k - 1) * |δ| := mul_comm _ _
        _ ≤ (L' * c_k * ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i)) * |δ| :=
            mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg _)
        _ ≤ (L ^ k * M_P ^ k) * t ^ (k - 1) := hlead_diff
    exact le_of_mul_le_mul_right hmul_le (pow_pos ht_pos _)
  have hL_3k : L ^ (3 * k + 1) = L ^ k * L ^ (2 * k) * L := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hMP_3k : M_P ^ (3 * k + 1) = M_P ^ k * M_P ^ (2 * k) * M_P := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have htwo_diff : |L' * (c_k * a ^ k + c_k1 * a ^ (k - 1)) -
      L * (c_k * t ^ k + c_k1 * t ^ (k - 1))| ≤
      M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) := by
    refine (happrox_diff ha_two1 ha_two2 ht_two1 ht_two2).trans ?_
    rw [mul_pow, mul_pow]
    have hL_sub : L * L ^ (k - 2) ≤ L ^ (3 * k + 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hL_ge1 (by omega)
    have hMP_sub : M_P * M_P ^ (k - 2) ≤ M_P ^ (3 * k + 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hMP_ge1 (by omega)
    calc L * M_P * (L ^ (k - 2) * M_P ^ (k - 2) * t ^ (k - 2))
        = (M_P * M_P ^ (k - 2)) * (L * L ^ (k - 2)) * t ^ (k - 2) := by ring
      _ ≤ M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hMP_sub hL_sub (by positivity) (by positivity))
            (pow_nonneg ht_pos.le _)
  have hprod_k2 : (L * M_P * t) ^ (k - 2) ≤ L ^ k * M_P ^ k * t ^ (k - 2) := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hL_ge1 (by omega)) (pow_le_pow_right₀ hMP_ge1 (by omega))
        (by positivity) (by positivity))
      (pow_nonneg ht_pos.le _)
  have hpow_err : ∀ i : ℕ, i < k →
      |a ^ i - (α * t) ^ i| * (α * t) ^ (k - 1 - i) ≤
        (k : ℝ) * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2) := by
    intro i hi_lt
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [pow_zero, sub_self, abs_zero, tsub_zero, zero_mul]; positivity
    · have hp_i := real_pow_sub_pow_abs_le ha_pos.le
        (mul_nonneg (le_trans zero_le_one hα_ge1) ht_pos.le) i
      rw [← hMx, ← hδ] at hp_i
      have hexp : (i - 1) + (k - 1 - i) = k - 2 := by omega
      have hprod_Mx : M_x ^ (i - 1) * (α * t) ^ (k - 1 - i) ≤
          L ^ k * M_P ^ k * t ^ (k - 2) := by
        calc M_x ^ (i - 1) * (α * t) ^ (k - 1 - i)
            ≤ (L * M_P * t) ^ (i - 1) * (L * M_P * t) ^ (k - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ hMx_nonneg hMx_le _)
                (pow_le_pow_left₀ (by positivity) hαt_le _) (by positivity) (by positivity)
          _ = (L * M_P * t) ^ (k - 2) := by rw [← pow_add, hexp]
          _ ≤ L ^ k * M_P ^ k * t ^ (k - 2) := hprod_k2
      calc |a ^ i - (α * t) ^ i| * (α * t) ^ (k - 1 - i)
          ≤ ((i : ℝ) * M_x ^ (i - 1) * |δ|) * (α * t) ^ (k - 1 - i) :=
            mul_le_mul_of_nonneg_right hp_i (pow_nonneg (by positivity) _)
        _ = (i : ℝ) * (M_x ^ (i - 1) * (α * t) ^ (k - 1 - i)) * |δ| := by ring
        _ ≤ (k : ℝ) * (L ^ k * M_P ^ k * t ^ (k - 2)) * (L ^ k * M_P ^ k) :=
            mul_le_mul (mul_le_mul (Nat.cast_le.mpr hi_lt.le) hprod_Mx
              (by positivity) (by positivity)) hδ_bound (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2) := by
            rw [two_mul, pow_add, pow_add]; ring
  obtain ⟨S_err, hS_err_def⟩ : ∃ S_err : ℝ,
      S_err = ∑ i ∈ Finset.range k, (a ^ i - (α * t) ^ i) * (α * t) ^ (k - 1 - i) := ⟨_, rfl⟩
  have hS_err : |S_err| ≤ (k : ℝ) ^ 2 * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2) := by
    rw [hS_err_def]
    calc _ ≤ ∑ i ∈ Finset.range k, |(a ^ i - (α * t) ^ i) * (α * t) ^ (k - 1 - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, (k : ℝ) * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2) :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [abs_mul, abs_of_nonneg
              (pow_nonneg (mul_nonneg (le_trans zero_le_one hα_ge1) ht_pos.le) (k - 1 - i))]
            exact hpow_err i (Finset.mem_range.mp hi)
      _ = (k : ℝ) ^ 2 * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hk1_err : |a ^ (k - 1) - (α * t) ^ (k - 1)| ≤
      (k : ℝ) * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2) := by
    have h := hpow_err (k - 1) (by omega)
    have hsub0 : k - 1 - (k - 1) = 0 := Nat.sub_self _
    rwa [hsub0, pow_zero, mul_one] at h
  obtain ⟨D_den, hD_def⟩ : ∃ D_den : ℝ, D_den = L' * c_k * (k : ℝ) * α ^ (k - 1) := ⟨_, rfl⟩
  have hD_ge1 : 1 ≤ D_den := by
    rw [hD_def]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL' hck) hk_ge1_r)
      (one_le_pow₀ hα_ge1)
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ, β₀ = -(((L' * α ^ (k - 1) - L) * c_k1) /
      (L' * c_k * (k : ℝ) * α ^ (k - 1))) := ⟨_, rfl⟩
  rw [← hβ₀]
  have hmain_id : D_den * t ^ (k - 1) * (δ - β₀) =
      (L' * (c_k * a ^ k + c_k1 * a ^ (k - 1)) - L * (c_k * t ^ k + c_k1 * t ^ (k - 1))) -
      L' * c_k * δ * S_err - L' * c_k1 * (a ^ (k - 1) - (α * t) ^ (k - 1)) := by
    have hgeom : a ^ k - (α * t) ^ k = δ * ((k : ℝ) * (α * t) ^ (k - 1) + S_err) := by
      have h1 := geom_sum₂_mul a (α * t) k
      have hsum_split : ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i) =
          (k : ℝ) * (α * t) ^ (k - 1) + S_err := by
        rw [hS_err_def]
        calc ∑ i ∈ Finset.range k, a ^ i * (α * t) ^ (k - 1 - i)
            = ∑ _i ∈ Finset.range k, (α * t) ^ (k - 1) +
                ∑ i ∈ Finset.range k, (a ^ i - (α * t) ^ i) * (α * t) ^ (k - 1 - i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi_lt : i < k := Finset.mem_range.mp hi
              have hexp : i + (k - 1 - i) = k - 1 := by omega
              have hpow_eq : (α * t) ^ (k - 1) = (α * t) ^ i * (α * t) ^ (k - 1 - i) := by
                rw [← pow_add, hexp]
              rw [hpow_eq]; ring
          _ = (k : ℝ) * (α * t) ^ (k - 1) +
                ∑ i ∈ Finset.range k, (a ^ i - (α * t) ^ i) * (α * t) ^ (k - 1 - i) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← h1, hsum_split, hδ]; ring
    have hβ_cancel : D_den * t ^ (k - 1) * β₀ = -((L' * α ^ (k - 1) - L) * c_k1 * t ^ (k - 1)) := by
      have hD_ne : D_den ≠ 0 := (zero_lt_one.trans_le hD_ge1).ne'
      rw [hD_def, hβ₀]; field_simp [hD_ne]
    have hsub_eq : L' * c_k * (a ^ k - (α * t) ^ k) = L' * c_k * a ^ k - L * c_k * t ^ k := by
      rw [mul_sub, hα_subst]
    calc D_den * t ^ (k - 1) * (δ - β₀)
        = D_den * t ^ (k - 1) * δ - D_den * t ^ (k - 1) * β₀ := by ring
      _ = L' * c_k * (δ * ((k : ℝ) * (α * t) ^ (k - 1))) +
            (L' * α ^ (k - 1) - L) * c_k1 * t ^ (k - 1) := by
          rw [hβ_cancel, hD_def, mul_pow]; ring
      _ = L' * c_k * (a ^ k - (α * t) ^ k) - L' * c_k * δ * S_err +
            (L' * α ^ (k - 1) - L) * c_k1 * t ^ (k - 1) := by rw [hgeom]; ring
      _ = (L' * (c_k * a ^ k + c_k1 * a ^ (k - 1)) - L * (c_k * t ^ k + c_k1 * t ^ (k - 1))) -
          L' * c_k * δ * S_err - L' * c_k1 * (a ^ (k - 1) - (α * t) ^ (k - 1)) := by
          rw [hsub_eq, mul_pow]; ring
  have hk_sq_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_ge1_r
  have hnum_abs : |D_den * t ^ (k - 1) * (δ - β₀)| ≤
      6 * (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) := by
    rw [hmain_id]
    have ht1_mul : M_P ^ (3 * k + 1) * L ^ (3 * k + 1) ≤
        (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) := by
      have := mul_le_mul_of_nonneg_right hk_sq_ge1
        (by positivity : 0 ≤ M_P ^ (3 * k + 1) * L ^ (3 * k + 1))
      linarith
    have ht1' : |L' * (c_k * a ^ k + c_k1 * a ^ (k - 1)) -
        L * (c_k * t ^ k + c_k1 * t ^ (k - 1))| ≤
        (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) :=
      htwo_diff.trans (mul_le_mul_of_nonneg_right ht1_mul (pow_nonneg ht_pos.le _))
    have ht2' : |L' * c_k * δ * S_err| ≤
        (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hL'_pos.le, abs_of_nonneg (by linarith)]
      calc L' * c_k * |δ| * |S_err|
          ≤ (L * M_P) * (L ^ k * M_P ^ k) *
              ((k : ℝ) ^ 2 * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hLL.le (by linarith) (by linarith) hL_pos.le)
              hδ_bound (abs_nonneg _) (by positivity)) hS_err (abs_nonneg _) (by positivity)
        _ = (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) := by
            rw [hL_3k, hMP_3k]; ring
    have ht3' : |L' * c_k1 * (a ^ (k - 1) - (α * t) ^ (k - 1))| ≤
        (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hL'_pos.le, abs_of_nonneg hck1]
      calc L' * c_k1 * |a ^ (k - 1) - (α * t) ^ (k - 1)|
          ≤ (L * M_P) * ((k : ℝ) * L ^ (2 * k) * M_P ^ (2 * k) * t ^ (k - 2)) :=
            mul_le_mul (mul_le_mul hLL.le (by linarith) hck1 hL_pos.le) hk1_err (abs_nonneg _)
              (by positivity)
        _ = (k : ℝ) * M_P ^ (2 * k + 1) * L ^ (2 * k + 1) * t ^ (k - 2) := by
            rw [pow_succ', pow_succ']; ring
        _ ≤ (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul (le_self_pow₀ hk_ge1_r (by omega))
                (pow_le_pow_right₀ hMP_ge1 (by omega)) (by positivity) (by positivity))
                (pow_le_pow_right₀ hL_ge1 (by omega)) (by positivity) (by positivity))
              (pow_nonneg ht_pos.le _)
    have htri :
        |(L' * (c_k * a ^ k + c_k1 * a ^ (k - 1)) - L * (c_k * t ^ k + c_k1 * t ^ (k - 1))) -
          L' * c_k * δ * S_err - L' * c_k1 * (a ^ (k - 1) - (α * t) ^ (k - 1))| ≤
        |L' * (c_k * a ^ k + c_k1 * a ^ (k - 1)) - L * (c_k * t ^ k + c_k1 * t ^ (k - 1))| +
          |L' * c_k * δ * S_err| + |L' * c_k1 * (a ^ (k - 1) - (α * t) ^ (k - 1))| :=
      (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    have hnn_t : 0 ≤ (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) := by
      positivity
    linarith
  have hden_ge : t ^ (k - 1) ≤ D_den * t ^ (k - 1) :=
    le_mul_of_one_le_left (pow_nonneg ht_pos.le _) hD_ge1
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (pow_nonneg ht_pos.le (k - 1))]
    at hnum_abs
  have hpow_t : t ^ (k - 1) = t ^ (k - 2) * t := by
    have hk_sub : (k - 2) + 1 = k - 1 := by omega
    calc t ^ (k - 1) = t ^ ((k - 2) + 1) := by rw [hk_sub]
      _ = t ^ (k - 2) * t := pow_succ t (k - 2)
  have hmul_t : t ^ (k - 2) * (t * |δ - β₀|) ≤
      t ^ (k - 2) * (6 * (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1)) := by
    have h1 : t ^ (k - 1) * |δ - β₀| ≤
        6 * (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) * L ^ (3 * k + 1) * t ^ (k - 2) :=
      le_trans (mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)) hnum_abs
    rw [hpow_t] at h1; linarith
  rw [le_div_iff₀ ht_pos, mul_comm]
  exact le_of_mul_le_mul_left hmul_t (pow_pos ht_pos _)

private lemma solution_linear_approx {P : ℕ[X]} (hP : IsNonMonomialZeroConst P)
    {L' L : ℕ} (hL' : 1 ≤ L') (hLL : L' < L) :
    ∃ β₀ : ℝ, ∀ {a t : ℕ}, 1 ≤ t → t < a → L' * P.eval a = L * P.eval t →
      |(a : ℝ) - ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (P.natDegree : ℝ)) * (t : ℝ) - β₀| ≤
        6 * (P.natDegree : ℝ) ^ 2 * (((P.eval 1 : ℕ) : ℝ) + 1) ^ (3 * P.natDegree + 1) *
          (L : ℝ) ^ (3 * P.natDegree + 1) / (t : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
  rw [← hk]
  rcases hP with ⟨_hc0, i₀, j₀, hi₀1, hij₀, _hci₀, hcj₀⟩
  have hP_ne : P ≠ 0 := by intro h0; simp [h0] at hcj₀
  have hk2 : 2 ≤ k := le_trans (by omega) (hk ▸ le_natDegree_of_ne_zero hcj₀)
  have hck_ne_nat : P.coeff k ≠ 0 := by
    have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
    rwa [← hk] at hlc
  have hck : (1 : ℝ) ≤ (P.coeff k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hck_ne_nat
  have hck_le : P.coeff k ≤ P.eval 1 := by
    have h1 := (eval_sub_leading_bound P le_rfl).1
    rw [← hk, one_pow, mul_one] at h1; exact h1
  have hck1_le : P.coeff (k - 1) ≤ P.eval 1 := by
    have h2 := (eval_sub_two_leading_bound P le_rfl (hk ▸ hk2)).1
    rw [← hk, one_pow, one_pow, mul_one, mul_one] at h2; omega
  let α : ℝ := ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
  let β₀ : ℝ := -((((L' : ℝ) * α ^ (k - 1) - (L : ℝ)) * (P.coeff (k - 1) : ℝ)) /
    ((L' : ℝ) * (P.coeff k : ℝ) * (k : ℝ) * α ^ (k - 1)))
  refine ⟨β₀, fun {a t} ht1 hta heqP ↦ ?_⟩
  have ha_l := eval_sub_leading_bound P (by omega : 1 ≤ a)
  have ht_l := eval_sub_leading_bound P ht1
  have ha_t := eval_sub_two_leading_bound P (by omega : 1 ≤ a) (hk ▸ hk2)
  have ht_t := eval_sub_two_leading_bound P ht1 (hk ▸ hk2)
  have ht_a := eval_le_mul_pow (P := P) ht1
  rw [← hk] at ha_l ht_l ha_t ht_t ht_a
  have cast_sub_le : ∀ {u v w : ℕ}, u ≤ v → v - u ≤ w → (v : ℝ) - (u : ℝ) ≤ (w : ℝ) := by
    intro u v w huv hle
    have hc : ((v - u : ℕ) : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub huv] at hc
  have heqP_r : (L' : ℝ) * ((P.eval a : ℕ) : ℝ) = (L : ℝ) * ((P.eval t : ℕ) : ℝ) := by
    exact_mod_cast heqP
  exact scalar_linear_approx hk2 (by exact_mod_cast hL') (Nat.cast_lt.mpr hLL) hck
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by have : (P.coeff k : ℝ) ≤ ((P.eval 1 : ℕ) : ℝ) := Nat.cast_le.mpr hck_le; linarith)
    (by have : (P.coeff (k - 1) : ℝ) ≤ ((P.eval 1 : ℕ) : ℝ) := Nat.cast_le.mpr hck1_le; linarith)
    (by exact_mod_cast ht1) (Nat.cast_lt.mpr hta) heqP_r
    (by exact_mod_cast ha_l.1) (by simpa using cast_sub_le ha_l.1 ha_l.2)
    (by exact_mod_cast ht_l.1) (by simpa using cast_sub_le ht_l.1 ht_l.2)
    (by exact_mod_cast ht_a)
    (by exact_mod_cast ha_t.1) (by simpa using cast_sub_le ha_t.1 ha_t.2)
    (by exact_mod_cast ht_t.1) (by simpa using cast_sub_le ht_t.1 ht_t.2)

private lemma nat_log2_add_one_le_mul_rpow {k N : ℕ} (hk2 : 2 ≤ k) (hN2 : 2 ≤ N) :
    ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let s : ℕ := Nat.log2 N / (2 * k)
  have hs_pow : s ^ (2 * k) ≤ N := by
    have hs_lt : s ≤ 2 ^ s := (Nat.lt_two_pow_self (n := s)).le
    calc s ^ (2 * k) ≤ (2 ^ s) ^ (2 * k) := Nat.pow_le_pow_left hs_lt _
      _ = 2 ^ (s * (2 * k)) := (pow_mul 2 s (2 * k)).symm
      _ ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)
      _ ≤ N := by rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
  have hs_rpow : (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
    have h1 : ((s : ℝ) ^ (2 * k)) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤
        (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs_pow) (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s), Nat.cast_mul, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity), Real.rpow_one] at h1
  have hone_rpow : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) :=
    Real.one_le_rpow hN_ge1 (by positivity)
  have hlog_nat : Nat.log2 N + 1 ≤ 2 * k * s + 2 * k := by
    have h1 : Nat.log2 N < s * (2 * k) + 2 * k := Nat.lt_div_mul_add (by omega)
    have hmul : 2 * k * s = s * (2 * k) := Nat.mul_comm _ _
    omega
  have hlog_real : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (s : ℝ) + 2 * (k : ℝ) := by
    exact_mod_cast hlog_nat
  have hmul_le : 2 * (k : ℝ) * (s : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hs_rpow (by positivity)
  have hk_le : 2 * (k : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) :=
    le_mul_of_one_le_right (by positivity) hone_rpow
  linarith

attribute [local instance 10] Classical.propDecidable in
private lemma badLarge_card_le {P : ℕ[X]} (hP_ne : P ≠ 0) {N S : ℕ} (hN2 : 2 ≤ N) (hS1 : 1 ≤ S)
    {ε : ℝ} (hε : 0 < ε) :
    (((gridBox N).filter fun z : ℕ × ℕ ↦ ∃ t : ℕ, 1 ≤ t ∧ t < z.1 ∧
        P.eval z.1 ∣ z.2 * P.eval t ∧ S < lcmStep P z.1 t).card : ℝ) ≤
      (N : ℝ) * (Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
        (N : ℝ) ^ ((P.natDegree : ℝ) * ε)) * ((N : ℝ) / ((S : ℝ) + 1)) := by
  have hfib : ((gridBox N).filter fun z : ℕ × ℕ ↦ ∃ t : ℕ, 1 ≤ t ∧ t < z.1 ∧
      P.eval z.1 ∣ z.2 * P.eval t ∧ S < lcmStep P z.1 t).card =
      ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter fun b ↦
        ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ P.eval a ∣ b * P.eval t ∧ S < lcmStep P a t).card := by
    rw [gridBox_def, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
  rw [hfib, Nat.cast_sum]
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hS_pos : (0 : ℝ) < (S : ℝ) + 1 := by positivity
  have hterm : ∀ a ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter fun b ↦
          ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ P.eval a ∣ b * P.eval t ∧ S < lcmStep P a t).card : ℝ) ≤
        (Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
          (N : ℝ) ^ ((P.natDegree : ℝ) * ε)) * ((N : ℝ) / ((S : ℝ) + 1)) := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haN⟩
    have hPa_pos : 0 < P.eval a := eval_pos_of_pos hP_ne ha1
    let D_a : Finset ℕ := (P.eval a).divisors.filter (S < ·)
    have hsub : ((Finset.Icc 1 N).filter fun b ↦
          ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ P.eval a ∣ b * P.eval t ∧ S < lcmStep P a t) ⊆
        D_a.biUnion fun d ↦ (Finset.Icc 1 N).filter (d ∣ ·) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, t, ht1, hta, hdvd, hgt⟩
      refine Finset.mem_biUnion.mpr ⟨lcmStep P a t,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨lcmStep_dvd_eval P a t, hPa_pos.ne'⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨hbIcc, ?_⟩⟩
      set g := Nat.gcd (P.eval a) (P.eval t)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hPa_pos
      have ha_eq : g * lcmStep P a t = P.eval a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have ht_eq : g * (P.eval t / g) = P.eval t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hdvd' : lcmStep P a t ∣ b * (P.eval t / g) := by
        refine (Nat.mul_dvd_mul_iff_left hg_pos).mp ?_
        calc g * lcmStep P a t = P.eval a := ha_eq
          _ ∣ b * P.eval t := hdvd
          _ = b * (g * (P.eval t / g)) := by rw [ht_eq]
          _ = g * (b * (P.eval t / g)) := by ring
      exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right hdvd'
    have hcard_nat : ((Finset.Icc 1 N).filter fun b ↦
          ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ P.eval a ∣ b * P.eval t ∧ S < lcmStep P a t).card ≤
        (P.eval a).divisors.card * (N / (S + 1)) := by
      calc _ ≤ (D_a.biUnion fun d ↦ (Finset.Icc 1 N).filter (d ∣ ·)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ d ∈ D_a, ((Finset.Icc 1 N).filter (d ∣ ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D_a, (N / (S + 1)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hdS : S < d := (Finset.mem_filter.mp hd).2
            rw [card_Icc_filter_dvd (by omega)]
            exact Nat.div_le_div_left (by omega) (by omega)
        _ = D_a.card * (N / (S + 1)) := by simp
        _ ≤ (P.eval a).divisors.card * (N / (S + 1)) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have hdiv_bound : ((P.eval a).divisors.card : ℝ) ≤
        Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
          (N : ℝ) ^ ((P.natDegree : ℝ) * ε) := by
      have hPa_le : ((P.eval a : ℕ) : ℝ) ≤ (((P.eval 1 : ℕ) : ℝ) + 1) * (N : ℝ) ^ P.natDegree := by
        exact_mod_cast (eval_le_mul_pow ha1).trans
          (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left haN _))
      calc ((P.eval a).divisors.card : ℝ)
          ≤ Nat.divisorRpowBoundConst ε * ((P.eval a : ℕ) : ℝ) ^ ε :=
            Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (P.eval a)
        _ ≤ Nat.divisorRpowBoundConst ε *
              ((((P.eval 1 : ℕ) : ℝ) + 1) * (N : ℝ) ^ P.natDegree) ^ ε := by
            gcongr; exact (Nat.divisorRpowBoundConst_pos hε).le
        _ = Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
              (N : ℝ) ^ ((P.natDegree : ℝ) * ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul hN_nonneg]; ring
    have hquot_le : ((N / (S + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((S : ℝ) + 1) := by
      rw [le_div_iff₀ hS_pos]; exact_mod_cast Nat.div_mul_le_self N (S + 1)
    calc (((Finset.Icc 1 N).filter fun b ↦
            ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ P.eval a ∣ b * P.eval t ∧ S < lcmStep P a t).card : ℝ)
        ≤ ((P.eval a).divisors.card : ℝ) * ((N / (S + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
            (N : ℝ) ^ ((P.natDegree : ℝ) * ε)) * ((N : ℝ) / ((S : ℝ) + 1)) :=
          mul_le_mul hdiv_bound hquot_le (Nat.cast_nonneg _) (by
            have := (Nat.divisorRpowBoundConst_pos hε).le; positivity)
  calc ∑ a ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter fun b ↦
          ∃ t : ℕ, 1 ≤ t ∧ t < a ∧ P.eval a ∣ b * P.eval t ∧ S < lcmStep P a t).card : ℝ)
      ≤ ∑ _a ∈ Finset.Icc 1 N, (Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
          (N : ℝ) ^ ((P.natDegree : ℝ) * ε)) * ((N : ℝ) / ((S : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * (Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε *
          (N : ℝ) ^ ((P.natDegree : ℝ) * ε)) * ((N : ℝ) / ((S : ℝ) + 1)) := by
        simp [Nat.card_Icc]; ring

private def hasPairSol (P : ℕ[X]) (N L' L t : ℕ) : Bool :=
  decide ((Finset.Icc 1 N).filter (fun a ↦ t < a ∧ L' * P.eval a = L * P.eval t)).Nonempty

private lemma hasPairSol_eq_true_iff {P : ℕ[X]} {N L' L t : ℕ} :
    hasPairSol P N L' L t = true ↔ ∃ a ∈ Finset.Icc 1 N, t < a ∧ L' * P.eval a = L * P.eval t := by
  simp [hasPairSol, Finset.filter_nonempty_iff]

private lemma dyadic_pair_sol_TB_card_le {P : ℕ[X]} (hP : IsNonMonomialZeroConst P)
    {L' L k : ℕ} (hk : k = P.natDegree) (hL' : 1 ≤ L') (hLL : L' < L)
    (β₀ : ℝ) (aOf : ℕ → ℕ) (T' : Finset ℕ)
    (haOf_spec : ∀ t ∈ T', 1 ≤ t ∧ t < aOf t ∧ L' * P.eval (aOf t) = L * P.eval t ∧
      |(aOf t : ℝ) - ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (t : ℝ) - β₀| <
        1 / (4 * (L : ℝ))) :
    (T'.filter fun t ↦ ∃ t' ∈ T', t' ≠ t ∧
      (L' : ℤ) * ((aOf t' : ℤ) - (aOf t : ℤ)) ^ k = (L : ℤ) * ((t' : ℤ) - (t : ℤ)) ^ k).card ≤
      k + 1 := by
  rcases hP with ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩
  have hk2 : 2 ≤ k := le_trans (by omega) (hk ▸ le_natDegree_of_ne_zero hcj₀)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLL_r : (L' : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hLL
  have hLL_rat_ge1 : 1 ≤ (L : ℝ) / (L' : ℝ) := (one_le_div hL'_pos).mpr hLL_r.le
  set α : ℝ := ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
  have hα_pow : α ^ k = (L : ℝ) / (L' : ℝ) := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  set T_B : Finset ℕ := T'.filter fun t ↦ ∃ t' ∈ T', t' ≠ t ∧
    (L' : ℤ) * ((aOf t' : ℤ) - (aOf t : ℤ)) ^ k = (L : ℤ) * ((t' : ℤ) - (t : ℤ)) ^ k
  rcases T_B.eq_empty_or_nonempty with hemp | ⟨t₀, ht₀B⟩
  · simp [hemp]
  · obtain ⟨ht₀', t₁, ht₁', ht₁_ne, heq_z⟩ := Finset.mem_filter.mp ht₀B
    have hmono : ∀ {u v : ℕ}, u ∈ T' → v ∈ T' → u < v → aOf u < aOf v := by
      intro u v hu' hv' huv
      by_contra hle
      have heval := eval_le_eval_of_le (P := P) (by omega : aOf v ≤ aOf u)
      have heval_lt := eval_lt_eval_of_lt (P := P) (hk ▸ by omega) huv
      have h0 := (haOf_spec u hu').2.2.1; have h1 := (haOf_spec v hv').2.2.1
      have hmul1 : L' * P.eval (aOf v) ≤ L' * P.eval (aOf u) := Nat.mul_le_mul_left L' heval
      have hmul2 : L * P.eval u < L * P.eval v :=
        Nat.mul_lt_mul_of_pos_left heval_lt (by omega : 0 < L)
      omega
    have hpair : ∃ u v : ℕ, u ∈ T' ∧ v ∈ T' ∧ u < v ∧
        L' * (aOf v - aOf u) ^ k = L * (v - u) ^ k := by
      rcases lt_or_gt_of_ne ht₁_ne.symm with hlt | hgt
      · have hta := hmono ht₀' ht₁' hlt
        have hcast : ((L' * (aOf t₁ - aOf t₀) ^ k : ℕ) : ℤ) =
            ((L * (t₁ - t₀) ^ k : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hta.le, Nat.cast_sub hlt.le]; exact heq_z
        exact ⟨t₀, t₁, ht₀', ht₁', hlt, by exact_mod_cast hcast⟩
      · have hta := hmono ht₁' ht₀' hgt
        have hmul_z : (-1 : ℤ) ^ k * ((L' : ℤ) * ((aOf t₁ : ℤ) - (aOf t₀ : ℤ)) ^ k) =
            (-1 : ℤ) ^ k * ((L : ℤ) * ((t₁ : ℤ) - (t₀ : ℤ)) ^ k) := congrArg _ heq_z
        have h1 : (-1 : ℤ) * ((aOf t₁ : ℤ) - (aOf t₀ : ℤ)) = (aOf t₀ : ℤ) - (aOf t₁ : ℤ) := by ring
        have h2 : (-1 : ℤ) * ((t₁ : ℤ) - (t₀ : ℤ)) = (t₀ : ℤ) - (t₁ : ℤ) := by ring
        have heq_swap : (L' : ℤ) * ((aOf t₀ : ℤ) - (aOf t₁ : ℤ)) ^ k =
            (L : ℤ) * ((t₀ : ℤ) - (t₁ : ℤ)) ^ k := by
          calc (L' : ℤ) * ((aOf t₀ : ℤ) - (aOf t₁ : ℤ)) ^ k
              = (L' : ℤ) * ((-1 : ℤ) * ((aOf t₁ : ℤ) - (aOf t₀ : ℤ))) ^ k := by rw [h1]
            _ = (-1 : ℤ) ^ k * ((L' : ℤ) * ((aOf t₁ : ℤ) - (aOf t₀ : ℤ)) ^ k) := by
                rw [mul_pow]; ring
            _ = (-1 : ℤ) ^ k * ((L : ℤ) * ((t₁ : ℤ) - (t₀ : ℤ)) ^ k) := hmul_z
            _ = (L : ℤ) * ((-1 : ℤ) * ((t₁ : ℤ) - (t₀ : ℤ))) ^ k := by rw [mul_pow]; ring
            _ = (L : ℤ) * ((t₀ : ℤ) - (t₁ : ℤ)) ^ k := by rw [h2]
        have hcast : ((L' * (aOf t₀ - aOf t₁) ^ k : ℕ) : ℤ) =
            ((L * (t₀ - t₁) ^ k : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hta.le, Nat.cast_sub hgt.le]; exact heq_swap
        exact ⟨t₁, t₀, ht₁', ht₀', hgt, by exact_mod_cast hcast⟩
    obtain ⟨u, v, hu', hv', huv, heq_uv⟩ := hpair
    have hauv := hmono hu' hv' huv
    set da := aOf v - aOf u; set dt := v - u; set g := Nat.gcd da dt
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right da (by omega)
    set p := da / g; set q := dt / g
    have hp_eq : g * p = da := Nat.mul_div_cancel' (Nat.gcd_dvd_left da dt)
    have hq_eq : g * q = dt := Nat.mul_div_cancel' (Nat.gcd_dvd_right da dt)
    have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
    have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right da dt)) hg_pos
    have heq_pq : L' * p ^ k = L * q ^ k := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos : 0 < g ^ k) ?_
      calc g ^ k * (L' * p ^ k) = L' * (g * p) ^ k := by rw [mul_pow]; ring
        _ = L' * da ^ k := by rw [hp_eq]
        _ = L * dt ^ k := heq_uv
        _ = L * (g * q) ^ k := by rw [hq_eq]
        _ = g ^ k * (L * q ^ k) := by rw [mul_pow]; ring
    have hqp : q < p := by
      by_contra hle; have hp_le_q : p ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
      have hqk_pos : 0 < q ^ k := Nat.pow_pos (by omega : 0 < q)
      have hmul1 : L' * p ^ k ≤ L' * q ^ k := Nat.mul_le_mul_left L' hp_le_q
      have hmul2 : L' * q ^ k < L * q ^ k := Nat.mul_lt_mul_of_pos_right hLL hqk_pos
      omega
    have hqdvd : q ^ k ∣ L' :=
      (Nat.Coprime.symm (hcop.pow k k)).dvd_of_dvd_mul_right ⟨L, by linarith⟩
    have hq_le_L : q ≤ L :=
      (Nat.le_self_pow (by omega) q).trans ((Nat.le_of_dvd (by omega) hqdvd).trans hLL.le)
    have hp_eq_qα : (p : ℝ) = (q : ℝ) * α := by
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_eq : ((p : ℝ) / (q : ℝ)) ^ k = α ^ k := by
        rw [hα_pow, div_pow, div_eq_div_iff (pow_ne_zero k hq_pos_r.ne') hL'_pos.ne']
        have hcast : (L' : ℝ) * (p : ℝ) ^ k = (L : ℝ) * (q : ℝ) ^ k := by exact_mod_cast heq_pq
        linarith
      exact ((div_eq_iff hq_pos_r.ne').mp
        ((pow_left_inj₀ (by positivity) (by positivity) (by omega)).mp hpow_eq)).trans
        (mul_comm _ _)
    let m₀ : ℤ := (q : ℤ) * (aOf t₀ : ℤ) - (p : ℤ) * (t₀ : ℤ)
    have hm_eq : ∀ t ∈ T_B, (q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ) = m₀ := by
      have hclose : ∀ t ∈ T',
          |(((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ) : ℤ) : ℝ) - (q : ℝ) * β₀| < 1 / 4 := by
        intro t ht
        have h1 : (((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ) : ℤ) : ℝ) - (q : ℝ) * β₀ =
            (q : ℝ) * ((aOf t : ℝ) - α * (t : ℝ) - β₀) := by push_cast; rw [hp_eq_qα]; ring
        rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        calc (q : ℝ) * |(aOf t : ℝ) - α * (t : ℝ) - β₀|
            < (q : ℝ) * (1 / (4 * (L : ℝ))) :=
              mul_lt_mul_of_pos_left (haOf_spec t ht).2.2.2 (Nat.cast_pos.mpr (by omega))
          _ ≤ (L : ℝ) * (1 / (4 * (L : ℝ))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_le_L) (by positivity)
          _ = 1 / 4 := by field_simp [hL_pos.ne']
      intro t htB
      have ht' : t ∈ T' := (Finset.mem_filter.mp htB).1
      have hdiff_lt : |((((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ)) - m₀ : ℤ) : ℝ)| < 1 := by
        have h0 := hclose t ht'; have h1 := hclose t₀ ht₀'
        have hsplit : ((((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ)) - m₀ : ℤ) : ℝ) =
            ((((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ) : ℤ) : ℝ) - (q : ℝ) * β₀) -
            ((((q : ℤ) * (aOf t₀ : ℤ) - (p : ℤ) * (t₀ : ℤ) : ℤ) : ℝ) - (q : ℝ) * β₀) := by
          dsimp [m₀]; push_cast; ring
        rw [hsplit]
        linarith [abs_sub ((((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ) : ℤ) : ℝ) - (q : ℝ) * β₀)
          ((((q : ℤ) * (aOf t₀ : ℤ) - (p : ℤ) * (t₀ : ℤ) : ℤ) : ℝ) - (q : ℝ) * β₀)]
      have habs_int : |((q : ℤ) * (aOf t : ℤ) - (p : ℤ) * (t : ℤ)) - m₀| < 1 := by
        exact_mod_cast hdiff_lt
      rcases abs_lt.mp habs_int with ⟨h_gt, h_lt⟩; omega
    rw [hk]
    refine linear_solution_card_le ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩ hL' hq1 hqp
      (hk ▸ heq_pq) m₀ T_B fun t htB ↦ ?_
    have ht' : t ∈ T' := (Finset.mem_filter.mp htB).1
    have hsp := haOf_spec t ht'
    exact ⟨aOf t, hsp.1, hsp.2.1, hsp.2.2.1, hm_eq t htB⟩

private lemma dyadic_pair_sol_TA_sep {P : ℕ[X]} {L' L k j : ℕ}
    (hk : k = P.natDegree) (hk2 : 2 ≤ k) (hL' : 1 ≤ L') (hLL : L' < L)
    {C_β : ℝ} (hCβ_ge1 : 1 ≤ C_β) (β₀ : ℝ) {a₁ a₂ t₁ t₂ : ℕ}
    (ht₁_2j : 2 ^ j ≤ t₁) (hlt : t₁ < t₂)
    (heq₁ : L' * P.eval a₁ = L * P.eval t₁) (heq₂ : L' * P.eval a₂ = L * P.eval t₂)
    (hne_z : (L' : ℤ) * ((a₂ : ℤ) - (a₁ : ℤ)) ^ k ≠ (L : ℤ) * ((t₂ : ℤ) - (t₁ : ℤ)) ^ k)
    (herr₁ : |(a₁ : ℝ) - ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (t₁ : ℝ) - β₀| ≤
      C_β * (L : ℝ) ^ (3 * k + 1) / (t₁ : ℝ))
    (herr₂ : |(a₂ : ℝ) - ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (t₂ : ℝ) - β₀| ≤
      C_β * (L : ℝ) ^ (3 * k + 1) / (t₂ : ℝ))
    (hsmall₁ : |(a₁ : ℝ) - ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (t₁ : ℝ) - β₀| <
      1 / (4 * (L : ℝ)))
    (hsmall₂ : |(a₂ : ℝ) - ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (t₂ : ℝ) - β₀| <
      1 / (4 * (L : ℝ))) :
    ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) /
        ((2 : ℝ) ^ (k + 1) * (k : ℝ) * C_β * (L : ℝ) ^ (4 * k + 2)) ≤
      ((t₂ - t₁ : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLL_r : (L' : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hLL
  have hLL_rat_ge1 : 1 ≤ (L : ℝ) / (L' : ℝ) := (one_le_div hL'_pos).mpr hLL_r.le
  set α : ℝ := ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
  have hα_le_L : α ≤ (L : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hLL_rat_ge1 ((div_le_one hk_pos).mpr hk_ge1_r)).trans
      (by rw [Real.rpow_one]; exact div_le_self hL_pos.le (by exact_mod_cast hL'))
  have hα_pow : α ^ k = (L : ℝ) / (L' : ℝ) := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  set C_gap : ℝ := (2 : ℝ) ^ (k + 1) * (k : ℝ) * C_β
  have hCgap_ge1 : 1 ≤ C_gap :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk_ge1_r) hCβ_ge1
  have hta : a₁ < a₂ := by
    by_contra hle
    have heval := eval_le_eval_of_le (P := P) (by omega : a₂ ≤ a₁)
    have heval_lt := eval_lt_eval_of_lt (P := P) (hk ▸ by omega) hlt
    have hmul1 : L' * P.eval a₂ ≤ L' * P.eval a₁ := Nat.mul_le_mul_left L' heval
    have hmul2 : L * P.eval t₁ < L * P.eval t₂ :=
      Nat.mul_lt_mul_of_pos_left heval_lt (by omega : 0 < L)
    omega
  set da := a₂ - a₁; set dt := t₂ - t₁
  have hne_nat : L' * da ^ k ≠ L * dt ^ k := by
    intro heq; apply hne_z
    have hcast : ((L' * da ^ k : ℕ) : ℤ) = ((L * dt ^ k : ℕ) : ℤ) := by exact_mod_cast heq
    dsimp [da, dt] at hcast
    push_cast [Nat.cast_sub hta.le, Nat.cast_sub hlt.le] at hcast; exact hcast
  have hgap1 : (1 : ℝ) ≤ |(L' : ℝ) * (da : ℝ) ^ k - (L : ℝ) * (dt : ℝ) ^ k| := by
    have hne_z' : ((L' * da ^ k : ℕ) : ℤ) - ((L * dt ^ k : ℕ) : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne_nat)
    have habs_z : (1 : ℤ) ≤ |((L' * da ^ k : ℕ) : ℤ) - ((L * dt ^ k : ℕ) : ℤ)| :=
      Int.one_le_abs hne_z'
    exact_mod_cast habs_z
  have hda_r : (da : ℝ) = (a₂ : ℝ) - (a₁ : ℝ) := Nat.cast_sub hta.le
  have hdt_r : (dt : ℝ) = (t₂ : ℝ) - (t₁ : ℝ) := Nat.cast_sub hlt.le
  have hdt_ge1 : (1 : ℝ) ≤ (dt : ℝ) := by exact_mod_cast (by omega : 1 ≤ dt)
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have ht₁_ge_2j : ((2 ^ j : ℕ) : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr ht₁_2j
  have ht₂_ge_2j : ((2 ^ j : ℕ) : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr (ht₁_2j.trans hlt.le)
  have hsplit_da : (da : ℝ) - α * (dt : ℝ) =
      ((a₂ : ℝ) - α * (t₂ : ℝ) - β₀) - ((a₁ : ℝ) - α * (t₁ : ℝ) - β₀) := by
    rw [hda_r, hdt_r]; ring
  have hlin_err : |(da : ℝ) - α * (dt : ℝ)| ≤
      2 * C_β * (L : ℝ) ^ (3 * k + 1) / ((2 ^ j : ℕ) : ℝ) := by
    have hb1 := herr₁.trans (div_le_div_of_nonneg_left (by positivity) h2j_pos ht₁_ge_2j)
    have hb2 := herr₂.trans (div_le_div_of_nonneg_left (by positivity) h2j_pos ht₂_ge_2j)
    have htwo : C_β * (L : ℝ) ^ (3 * k + 1) / ((2 ^ j : ℕ) : ℝ) +
        C_β * (L : ℝ) ^ (3 * k + 1) / ((2 ^ j : ℕ) : ℝ) =
        2 * C_β * (L : ℝ) ^ (3 * k + 1) / ((2 ^ j : ℕ) : ℝ) := by ring
    rw [hsplit_da]
    linarith [abs_sub ((a₂ : ℝ) - α * (t₂ : ℝ) - β₀) ((a₁ : ℝ) - α * (t₁ : ℝ) - β₀)]
  have hlin_small : |(da : ℝ) - α * (dt : ℝ)| ≤ 1 := by
    have hL4 : 1 / (4 * (L : ℝ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    rw [hsplit_da]
    linarith [abs_sub ((a₂ : ℝ) - α * (t₂ : ℝ) - β₀) ((a₁ : ℝ) - α * (t₁ : ℝ) - β₀)]
  have hLdt_ge1 : (1 : ℝ) ≤ (L : ℝ) * (dt : ℝ) :=
    one_le_mul_of_one_le_of_one_le hL_ge1 hdt_ge1
  have hαdt_le : α * (dt : ℝ) ≤ (L : ℝ) * (dt : ℝ) :=
    mul_le_mul_of_nonneg_right hα_le_L (by positivity)
  have hda_le : (da : ℝ) ≤ 2 * (L : ℝ) * (dt : ℝ) := by
    have h1 : (da : ℝ) ≤ α * (dt : ℝ) + 1 := by linarith [(abs_le.mp hlin_small).2]
    linarith
  have hmax_le : max (da : ℝ) (α * (dt : ℝ)) ≤ 2 * (L : ℝ) * (dt : ℝ) :=
    max_le hda_le (by linarith)
  have hpow_ub : |(L' : ℝ) * (da : ℝ) ^ k - (L : ℝ) * (dt : ℝ) ^ k| ≤
      C_gap * (L : ℝ) ^ (4 * k + 2) * (dt : ℝ) ^ k / ((2 ^ j : ℕ) : ℝ) := by
    have hsubst : (L' : ℝ) * (da : ℝ) ^ k - (L : ℝ) * (dt : ℝ) ^ k =
        (L' : ℝ) * ((da : ℝ) ^ k - (α * (dt : ℝ)) ^ k) := by
      rw [mul_pow, hα_pow]; field_simp [hL'_pos.ne']
    rw [hsubst, abs_mul, abs_of_nonneg hL'_pos.le]
    have hp_est := real_pow_sub_pow_abs_le (x := (da : ℝ)) (y := α * (dt : ℝ))
      (Nat.cast_nonneg da) (by positivity) k
    have hmax_pow : (max (da : ℝ) (α * (dt : ℝ))) ^ (k - 1) ≤
        (2 : ℝ) ^ k * (L : ℝ) ^ k * (dt : ℝ) ^ k := by
      calc (max (da : ℝ) (α * (dt : ℝ))) ^ (k - 1)
          ≤ (2 * (L : ℝ) * (dt : ℝ)) ^ (k - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (Nat.cast_nonneg da)) hmax_le _
        _ ≤ (2 * (L : ℝ) * (dt : ℝ)) ^ k :=
            pow_le_pow_right₀ (by linarith) (Nat.sub_le k 1)
        _ = (2 : ℝ) ^ k * (L : ℝ) ^ k * (dt : ℝ) ^ k := by rw [mul_pow, mul_pow]
    calc (L' : ℝ) * |(da : ℝ) ^ k - (α * (dt : ℝ)) ^ k|
        ≤ (L : ℝ) * ((k : ℝ) * ((2 : ℝ) ^ k * (L : ℝ) ^ k * (dt : ℝ) ^ k) *
            (2 * C_β * (L : ℝ) ^ (3 * k + 1) / ((2 ^ j : ℕ) : ℝ))) :=
          mul_le_mul hLL_r.le (hp_est.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hmax_pow hk_pos.le)
            hlin_err (abs_nonneg _) (by positivity)))
            (abs_nonneg _) hL_pos.le
      _ = C_gap * (L : ℝ) ^ (4 * k + 2) * (dt : ℝ) ^ k / ((2 ^ j : ℕ) : ℝ) := by
          dsimp [C_gap]
          have h2k : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ _ _
          have hLk : (L : ℝ) ^ (4 * k + 2) = (L : ℝ) * (L : ℝ) ^ k * (L : ℝ) ^ (3 * k + 1) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [h2k, hLk]; ring
  have h2j_le_prod : ((2 ^ j : ℕ) : ℝ) ≤ (C_gap * (L : ℝ) ^ (4 * k + 2)) * (dt : ℝ) ^ k := by
    have h1 := hgap1.trans hpow_ub; rw [le_div_iff₀ h2j_pos, one_mul] at h1; linarith
  have hrpow_dt : ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
      (C_gap * (L : ℝ) ^ (4 * k + 2)) * (dt : ℝ) := by
    have h1 := Real.rpow_le_rpow h2j_pos.le h2j_le_prod (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
    have hdt_k : ((dt : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = (dt : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg dt), mul_one_div_cancel hk_pos.ne',
        Real.rpow_one]
    rw [Real.mul_rpow (by positivity) (by positivity), hdt_k] at h1
    have hC_ge1 : 1 ≤ C_gap * (L : ℝ) ^ (4 * k + 2) :=
      one_le_mul_of_one_le_of_one_le hCgap_ge1 (one_le_pow₀ hL_ge1)
    have hC_rpow : (C_gap * (L : ℝ) ^ (4 * k + 2)) ^ ((1 : ℝ) / (k : ℝ)) ≤
        C_gap * (L : ℝ) ^ (4 * k + 2) :=
      (Real.rpow_le_rpow_of_exponent_le hC_ge1 ((div_le_one hk_pos).mpr hk_ge1_r)).trans
        (by rw [Real.rpow_one])
    exact h1.trans (mul_le_mul_of_nonneg_right hC_rpow (Nat.cast_nonneg dt))
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma dyadic_pair_sol_card_le {P : ℕ[X]} (hP : IsNonMonomialZeroConst P)
    {L' L N j : ℕ} (hL' : 1 ≤ L') (hLL : L' < L) (hN2 : 2 ≤ N) (hjN : 2 ^ j ≤ N) :
    (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
        1 ≤ t ∧ t ≤ N ∧ hasPairSol P N L' L t = true).card : ℝ) ≤
      (24 * (P.natDegree : ℝ) ^ 2 * (((P.eval 1 : ℕ) : ℝ) + 1) ^ (3 * P.natDegree + 1) +
        (P.natDegree : ℝ) + 4 +
        (2 : ℝ) ^ (P.natDegree + 2) * (P.natDegree : ℝ) *
          (6 * (P.natDegree : ℝ) ^ 2 * (((P.eval 1 : ℕ) : ℝ) + 1) ^ (3 * P.natDegree + 1))) *
        (L : ℝ) ^ (4 * P.natDegree + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (P.natDegree : ℝ)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
  rw [← hk]
  rcases hP with ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩
  have hk2 : 2 ≤ k := le_trans (by omega) (hk ▸ le_natDegree_of_ne_zero hcj₀)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set M_P : ℝ := ((P.eval 1 : ℕ) : ℝ) + 1
  have hMP_ge1 : 1 ≤ M_P := by dsimp [M_P]; linarith [Nat.cast_nonneg (α := ℝ) (P.eval 1)]
  set C_β : ℝ := 6 * (k : ℝ) ^ 2 * M_P ^ (3 * k + 1)
  have hCβ_ge1 : 1 ≤ C_β := by
    dsimp [C_β]
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_ge1_r
    have h2 : (1 : ℝ) ≤ M_P ^ (3 * k + 1) := one_le_pow₀ hMP_ge1
    nlinarith
  obtain ⟨β₀, hβ₀⟩ := solution_linear_approx ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩ hL' hLL
  rw [← hk] at hβ₀
  set α : ℝ := ((L : ℝ) / (L' : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
  set T_j : Finset ℕ := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
    1 ≤ t ∧ t ≤ N ∧ hasPairSol P N L' L t = true
  set M₀ : ℕ := ⌈4 * (L : ℝ) * C_β * (L : ℝ) ^ (3 * k + 1)⌉₊ + 1
  set T_small : Finset ℕ := T_j.filter (· < M₀)
  set T' : Finset ℕ := T_j.filter (fun t ↦ ¬ t < M₀)
  have hT_split : T_j.card = T_small.card + T'.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hT_small_le : (T_small.card : ℝ) ≤ 4 * C_β * (L : ℝ) ^ (3 * k + 2) + 2 := by
    have hsub : T_small ⊆ Finset.range M₀ := fun t ht ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    have hceil : (M₀ : ℝ) ≤ 4 * (L : ℝ) * C_β * (L : ℝ) ^ (3 * k + 1) + 2 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (L : ℝ) * C_β * (L : ℝ) ^ (3 * k + 1))
      dsimp [M₀]; push_cast; linarith
    have hpowL : (L : ℝ) * C_β * (L : ℝ) ^ (3 * k + 1) = C_β * (L : ℝ) ^ (3 * k + 2) := by
      rw [pow_succ']; ring
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by rw [Finset.card_range]; linarith)
  let aOf : ℕ → ℕ := fun t ↦
    if h : hasPairSol P N L' L t = true then Classical.choose (hasPairSol_eq_true_iff.mp h)
    else 0
  have haOf_spec : ∀ t ∈ T', 1 ≤ t ∧ t < aOf t ∧ L' * P.eval (aOf t) = L * P.eval t ∧
      |(aOf t : ℝ) - α * (t : ℝ) - β₀| < 1 / (4 * (L : ℝ)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htTj, htM⟩
    rcases Finset.mem_filter.mp htTj with ⟨_, ht1, _, hex_b⟩
    have hex := hasPairSol_eq_true_iff.mp hex_b
    have ha_mem := Classical.choose_spec hex
    have ha_eq : aOf t = Classical.choose hex := dite_eq_left hex_b
    rw [ha_eq]
    refine ⟨ht1, ha_mem.2.1, ha_mem.2.2, ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_gt : 4 * (L : ℝ) * C_β * (L : ℝ) ^ (3 * k + 1) < (t : ℝ) := by
      have hceil := Nat.le_ceil (4 * (L : ℝ) * C_β * (L : ℝ) ^ (3 * k + 1))
      have hM_le : (M₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : M₀ ≤ t)
      dsimp [M₀] at hM_le; push_cast at hM_le; linarith
    refine (hβ₀ ht1 ha_mem.2.1 ha_mem.2.2).trans_lt ?_
    rw [div_lt_div_iff₀ ht_pos (by positivity), one_mul]; linarith
  set predB : ℕ → Prop := fun t ↦ ∃ t' ∈ T', t' ≠ t ∧
    (L' : ℤ) * ((aOf t' : ℤ) - (aOf t : ℤ)) ^ k = (L : ℤ) * ((t' : ℤ) - (t : ℤ)) ^ k
  set T_B : Finset ℕ := T'.filter predB
  set T_A : Finset ℕ := T'.filter (fun t ↦ ¬ predB t)
  have hT'_split : T'.card = T_B.card + T_A.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hTB_le : T_B.card ≤ k + 1 :=
    dyadic_pair_sol_TB_card_le ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩ hk hL' hLL β₀ aOf T' haOf_spec
  set C_gap : ℝ := (2 : ℝ) ^ (k + 1) * (k : ℝ) * C_β
  have hCgap_ge1 : 1 ≤ C_gap :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk_ge1_r) hCβ_ge1
  have hTA_le : (T_A.card : ℝ) ≤
      2 * C_gap * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) + 1 := by
    have hTA_sub : T_A ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := fun t ht ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have h2j_pow_le : ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) ≤
        (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hjN)
        (sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_ge1_r))
    have hsep_real : ∀ t₁ ∈ T_A, ∀ t₂ ∈ T_A, t₁ < t₂ →
        ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (C_gap * (L : ℝ) ^ (4 * k + 2)) ≤
          ((t₂ - t₁ : ℕ) : ℝ) := by
      intro t₁ ht₁A t₂ ht₂A hlt
      have ht₁' : t₁ ∈ T' := (Finset.mem_filter.mp ht₁A).1
      have ht₂' : t₂ ∈ T' := (Finset.mem_filter.mp ht₂A).1
      have hne_z : (L' : ℤ) * ((aOf t₂ : ℤ) - (aOf t₁ : ℤ)) ^ k ≠
          (L : ℤ) * ((t₂ : ℤ) - (t₁ : ℤ)) ^ k := fun heq ↦
        (Finset.mem_filter.mp ht₁A).2 ⟨t₂, ht₂', hlt.ne', heq⟩
      have hsp₁ := haOf_spec t₁ ht₁'
      have hsp₂ := haOf_spec t₂ ht₂'
      exact dyadic_pair_sol_TA_sep hk hk2 hL' hLL hCβ_ge1 β₀
        (Finset.mem_Ico.mp (hTA_sub ht₁A)).1 hlt hsp₁.2.2.1 hsp₂.2.2.1 hne_z
        (hβ₀ hsp₁.1 hsp₁.2.1 hsp₁.2.2.1) (hβ₀ hsp₂.1 hsp₂.2.1 hsp₂.2.2.1)
        hsp₁.2.2.2 hsp₂.2.2.2
    set δ_j : ℕ := Nat.floor
      (((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (C_gap * (L : ℝ) ^ (4 * k + 2)))
    have h2j_split : ((2 ^ j : ℕ) : ℝ) =
        ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_add h2j_pos, sub_add_cancel, Real.rpow_one]
    rcases eq_or_ne δ_j 0 with hδ0 | hδ_ne0
    · have hnum_le : ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ C_gap * (L : ℝ) ^ (4 * k + 2) :=
        ((div_lt_one (by positivity)).mp (Nat.floor_eq_zero.mp hδ0)).le
      have hcard_2j : T_A.card ≤ 2 ^ j :=
        (Finset.card_le_card hTA_sub).trans (by rw [Nat.card_Ico, pow_succ']; omega)
      calc (T_A.card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hcard_2j
        _ = ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) *
              ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := h2j_split
        _ ≤ (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) * (C_gap * (L : ℝ) ^ (4 * k + 2)) :=
            mul_le_mul h2j_pow_le hnum_le (by positivity) (by positivity)
        _ ≤ 2 * C_gap * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) + 1 := by
            have : 0 ≤ C_gap * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by
              positivity
            linarith
    · have hδ1 : 1 ≤ δ_j := Nat.pos_of_ne_zero hδ_ne0
      have hδ_pos : (0 : ℝ) < (δ_j : ℝ) := Nat.cast_pos.mpr hδ1
      have hcard_sep := card_separated_Ico_le hδ1 T_A hTA_sub
        fun t₁ ht₁ t₂ ht₂ hlt ↦ Nat.floor_le_of_le (hsep_real t₁ ht₁ t₂ ht₂ hlt)
      have hsub_2j : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ']; omega
      rw [hsub_2j] at hcard_sep
      have hfl_lt : ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) /
          (C_gap * (L : ℝ) ^ (4 * k + 2)) ≤ 2 * (δ_j : ℝ) := by
        have := (Nat.lt_floor_add_one
          (((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (C_gap * (L : ℝ) ^ (4 * k + 2)))).le
        have h1_le_δ : (1 : ℝ) ≤ (δ_j : ℝ) := by exact_mod_cast hδ1
        dsimp [δ_j] at h1_le_δ ⊢; linarith
      have hinv_δ : 1 / (δ_j : ℝ) ≤
          2 * C_gap * (L : ℝ) ^ (4 * k + 2) / ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [div_le_div_iff₀ hδ_pos (by positivity)]
        have h1 := (div_le_iff₀ (by positivity)).mp hfl_lt; linarith
      calc (T_A.card : ℝ) ≤ ((2 ^ j / δ_j : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_sep
        _ ≤ ((2 ^ j : ℕ) : ℝ) / (δ_j : ℝ) + 1 := by
            gcongr; rw [le_div_iff₀ hδ_pos]; exact_mod_cast Nat.div_mul_le_self _ _
        _ = ((2 ^ j : ℕ) : ℝ) * (1 / (δ_j : ℝ)) + 1 := by ring
        _ ≤ ((2 ^ j : ℕ) : ℝ) * (2 * C_gap * (L : ℝ) ^ (4 * k + 2) /
              ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) + 1 := by gcongr
        _ = 2 * C_gap * (L : ℝ) ^ (4 * k + 2) *
              ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) + 1 := by
            have hnum : ((2 ^ j : ℕ) : ℝ) *
                (2 * C_gap * (L : ℝ) ^ (4 * k + 2) / ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =
                2 * C_gap * (L : ℝ) ^ (4 * k + 2) *
                  ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by
              have hne : ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≠ 0 :=
                ne_of_gt (Real.rpow_pos_of_pos h2j_pos _)
              calc ((2 ^ j : ℕ) : ℝ) *
                    (2 * C_gap * (L : ℝ) ^ (4 * k + 2) / ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
                  = (((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) *
                      ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) *
                    (2 * C_gap * (L : ℝ) ^ (4 * k + 2) /
                      ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by rw [← h2j_split]
                _ = 2 * C_gap * (L : ℝ) ^ (4 * k + 2) *
                      ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by
                    field_simp [hne]
            rw [hnum]
        _ ≤ 2 * C_gap * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) + 1 := by
            gcongr
  have hN_pow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow hN_ge1 (sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_ge1_r))
  have hL_pow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (4 * k + 2) := one_le_pow₀ hL_ge1
  have hL_3k2_le : (L : ℝ) ^ (3 * k + 2) ≤ (L : ℝ) ^ (4 * k + 2) :=
    pow_le_pow_right₀ hL_ge1 (by omega)
  have hcast_tot : (T_j.card : ℝ) = (T_small.card : ℝ) + (T_B.card : ℝ) + (T_A.card : ℝ) := by
    exact_mod_cast (by omega : T_j.card = T_small.card + T_B.card + T_A.card)
  rw [hcast_tot]
  have hTB_r : (T_B.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hTB_le
  have h4Cβ : 4 * C_β * (L : ℝ) ^ (3 * k + 2) ≤
      (4 * C_β) * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) :=
    (mul_le_mul_of_nonneg_left hL_3k2_le (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hN_pow_ge1)
  have hk4_le : (k : ℝ) + 4 ≤
      ((k : ℝ) + 4) * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) :=
    (le_mul_of_one_le_right (by positivity) hL_pow_ge1).trans
      (le_mul_of_one_le_right (by positivity) hN_pow_ge1)
  have hconst_eq : 4 * C_β + ((k : ℝ) + 4) + 2 * C_gap =
      24 * (k : ℝ) ^ 2 * M_P ^ (3 * k + 1) + (k : ℝ) + 4 +
        (2 : ℝ) ^ (k + 2) * (k : ℝ) * (6 * (k : ℝ) ^ 2 * M_P ^ (3 * k + 1)) := by
    dsimp [C_gap, C_β]; rw [pow_succ']; ring
  have hdist : (4 * C_β + ((k : ℝ) + 4) + 2 * C_gap) * (L : ℝ) ^ (4 * k + 2) *
      (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) =
      (4 * C_β) * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) +
      ((k : ℝ) + 4) * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) +
      2 * C_gap * (L : ℝ) ^ (4 * k + 2) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by ring
  rw [← hconst_eq, hdist]; linarith

attribute [local instance 10] Classical.propDecidable in
/-- Repaired Corollary 3.10 (`main.tex:592–596`): every non-monomial polynomial `P ∈ ℕ[X]` with
zero constant term has asymptotic visibility density `1`. -/
theorem hasPolyDensity_visibleSet_one {P : ℕ[X]} (hP : IsNonMonomialZeroConst P) :
    HasPolyDensity (visibleSet P) 1 := by
  rw [hasPolyDensity_def]
  obtain ⟨k, hk⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
  rcases hP with ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩
  have hP_ne : P ≠ 0 := by intro h0; simp [h0] at hcj₀
  have hk2 : 2 ≤ k := le_trans (by omega) (hk ▸ le_natDegree_of_ne_zero hcj₀)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let δ : ℝ := 1 / (4 * (k : ℝ) * (4 * (k : ℝ) + 4))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let ε : ℝ := δ / (2 * (k : ℝ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let C₁ : ℝ := Nat.divisorRpowBoundConst ε * (((P.eval 1 : ℕ) : ℝ) + 1) ^ ε
  let C_blk : ℝ := 24 * (k : ℝ) ^ 2 * (((P.eval 1 : ℕ) : ℝ) + 1) ^ (3 * k + 1) +
    (k : ℝ) + 4 + (2 : ℝ) ^ (k + 2) * (k : ℝ) *
      (6 * (k : ℝ) ^ 2 * (((P.eval 1 : ℕ) : ℝ) + 1) ^ (3 * k + 1))
  let C₂ : ℝ := 4 * (k : ℝ) * C_blk
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(polyCount (visibleSet P) N : ℝ) / (N : ℝ) ^ 2 - 1‖ ≤
        C₁ * (N : ℝ) ^ (-(δ / 2)) + C₂ * (N : ℝ) ^ (-(1 / (4 * (k : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    let S : ℕ := Nat.floor ((N : ℝ) ^ δ)
    have hS1 : 1 ≤ S := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hN_ge1 hδ_pos.le)
    have hS_le : (S : ℝ) ≤ (N : ℝ) ^ δ := Nat.floor_le (by positivity)
    have hN_lt_S1 : (N : ℝ) ^ δ < (S : ℝ) + 1 := Nat.lt_floor_add_one _
    let BadAll : Finset (ℕ × ℕ) := (gridBox N).filter fun z ↦ z ∉ visibleSet P
    let BadLarge : Finset (ℕ × ℕ) := (gridBox N).filter fun z : ℕ × ℕ ↦
      ∃ t : ℕ, 1 ≤ t ∧ t < z.1 ∧ P.eval z.1 ∣ z.2 * P.eval t ∧ S < lcmStep P z.1 t
    let IdxSmall : Finset ((q : ℕ × ℕ) × ℕ × (j : ℕ) × ℕ) :=
      ((Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter fun q ↦ q.1 < q.2).sigma fun q ↦
        ((Finset.Icc 1 N).filter (q.2 ∣ ·)) ×ˢ
          ((Finset.range (Nat.log2 N + 1)).sigma fun j ↦
            (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
              1 ≤ t ∧ t ≤ N ∧ hasPairSol P N q.1 q.2 t = true)
    let pickA : ℕ → ℕ → ℕ → ℕ := fun L' L t ↦
      if h : hasPairSol P N L' L t = true then Classical.choose (hasPairSol_eq_true_iff.mp h)
      else 0
    let BadSmall : Finset (ℕ × ℕ) := IdxSmall.image fun u ↦ (pickA u.1.1 u.1.2 u.2.2.2, u.2.1)
    have hcover : BadAll ⊆ BadLarge ∪ BadSmall := by
      intro ⟨a, b⟩ hz
      rcases Finset.mem_filter.mp hz with ⟨hz_box, hnvis⟩
      rcases mem_gridBox_iff.mp hz_box with ⟨ha1, haN, hb1, hbN⟩
      rw [mem_visibleSet_iff, isPolyVisible_iff_not_dvd hP_ne] at hnvis; push Not at hnvis
      obtain ⟨t, ht1, hta, hdvd⟩ := hnvis ha1 hb1
      set g := Nat.gcd (P.eval a) (P.eval t); set L := lcmStep P a t; set L' := P.eval t / g
      have hPa_pos : 0 < P.eval a := eval_pos_of_pos hP_ne ha1
      have hPt_pos : 0 < P.eval t := eval_pos_of_pos hP_ne ht1
      have hPt_lt : P.eval t < P.eval a := eval_lt_eval_of_lt (by omega) hta
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hPa_pos
      have ha_eq : g * L = P.eval a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have ht_eq : g * L' = P.eval t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hL_gt1 : 1 < L := one_lt_lcmStep hPt_pos hPt_lt
      have hL'_pos : 1 ≤ L' := Nat.div_pos (Nat.le_of_dvd hPt_pos (Nat.gcd_dvd_right _ _)) hg_pos
      have hLL' : L' < L := by
        by_contra hle; have hmul : g * L ≤ g * L' := Nat.mul_le_mul_left g (by omega); omega
      have heqP : L' * P.eval a = L * P.eval t := by
        calc L' * P.eval a = L' * (g * L) := by rw [ha_eq]
          _ = L * (g * L') := by ring
          _ = L * P.eval t := by rw [ht_eq]
      have hLdvd_b : L ∣ b := by
        have hdvd' : L ∣ b * L' := by
          refine (Nat.mul_dvd_mul_iff_left hg_pos).mp ?_
          calc g * L = P.eval a := ha_eq
            _ ∣ b * P.eval t := hdvd
            _ = b * (g * L') := by rw [ht_eq]
            _ = g * (b * L') := by ring
        exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right hdvd'
      rw [Finset.mem_union]
      by_cases hLS : S < L
      · exact Or.inl (Finset.mem_filter.mpr ⟨hz_box, t, ht1, hta, hdvd, hLS⟩)
      · right
        have hLS_le : L ≤ S := by omega
        let j := Nat.log2 t
        have hj_log : j = Nat.log 2 t := Nat.log2_eq_log_two
        have hN_log : Nat.log2 N = Nat.log 2 N := Nat.log2_eq_log_two
        have h2j_lt : 2 ^ j < 2 ^ (Nat.log2 N + 1) := by
          rw [hj_log, hN_log]
          exact (Nat.pow_log_le_self 2 (by omega : t ≠ 0)).trans_lt
            ((by omega : t ≤ N).trans_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) N))
        have hj_lt : j < Nat.log2 N + 1 :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2j_lt
        have ht_ico : t ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
          rw [hj_log]
          exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega : t ≠ 0),
            Nat.lt_pow_succ_log_self (by omega : 1 < 2) t⟩
        have hex_a : hasPairSol P N L' L t = true :=
          hasPairSol_eq_true_iff.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, haN⟩, hta, heqP⟩
        have hmem_idx : (⟨(L', L), (b, ⟨j, t⟩)⟩ : (q : ℕ × ℕ) × ℕ × (j : ℕ) × ℕ) ∈ IdxSmall :=
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hL'_pos, hLL'.le.trans hLS_le⟩,
              Finset.mem_Icc.mpr ⟨hL'_pos.trans hLL'.le, hLS_le⟩⟩,
            hLL'⟩, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hb1, hbN⟩, hLdvd_b⟩,
              Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hj_lt,
                Finset.mem_filter.mpr ⟨ht_ico, ht1, hta.le.trans haN, hex_a⟩⟩⟩⟩
        refine Finset.mem_image.mpr ⟨⟨(L', L), (b, ⟨j, t⟩)⟩, hmem_idx, Prod.ext ?_ rfl⟩
        have hspec := Classical.choose_spec (hasPairSol_eq_true_iff.mp hex_a)
        have hpick : pickA L' L t = Classical.choose (hasPairSol_eq_true_iff.mp hex_a) :=
          dite_eq_left hex_a
        rw [hpick]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := eval_lt_eval_of_lt (by omega : 0 < P.natDegree) hlt
          nlinarith [Nat.mul_lt_mul_of_pos_left this (by omega : 0 < L')]
        · have := eval_lt_eval_of_lt (by omega : 0 < P.natDegree) hgt
          nlinarith [Nat.mul_lt_mul_of_pos_left this (by omega : 0 < L')]
    have hBadLarge_r : (BadLarge.card : ℝ) / (N : ℝ) ^ 2 ≤ C₁ * (N : ℝ) ^ (-(δ / 2)) := by
      have h1 := badLarge_card_le hP_ne hN hS1 hε_pos; rw [← hk] at h1
      have hdiv_S : (N : ℝ) / ((S : ℝ) + 1) ≤ (N : ℝ) / (N : ℝ) ^ δ :=
        div_le_div_of_nonneg_left hNpos.le (by positivity) hN_lt_S1.le
      have h2 : (BadLarge.card : ℝ) ≤
          (N : ℝ) * (C₁ * (N : ℝ) ^ ((k : ℝ) * ε)) * ((N : ℝ) / (N : ℝ) ^ δ) :=
        h1.trans (mul_le_mul_of_nonneg_left hdiv_S (by
          have := (Nat.divisorRpowBoundConst_pos hε_pos).le; positivity))
      rw [div_le_iff₀ (sq_pos_of_pos hNpos)]; refine h2.trans_eq ?_
      have hpow_eq : (N : ℝ) ^ ((k : ℝ) * ε) * ((N : ℝ) ^ δ)⁻¹ = (N : ℝ) ^ (-(δ / 2)) := by
        rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
        congr 1; dsimp [ε]; field_simp [hk_pos.ne']; ring
      calc (N : ℝ) * (C₁ * (N : ℝ) ^ ((k : ℝ) * ε)) * ((N : ℝ) / (N : ℝ) ^ δ)
          = C₁ * (N : ℝ) ^ 2 * ((N : ℝ) ^ ((k : ℝ) * ε) * ((N : ℝ) ^ δ)⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = C₁ * (N : ℝ) ^ (-(δ / 2)) * (N : ℝ) ^ 2 := by rw [hpow_eq]; ring
    have hBadSmall_r : (BadSmall.card : ℝ) / (N : ℝ) ^ 2 ≤
        C₂ * (N : ℝ) ^ (-(1 / (4 * (k : ℝ)))) := by
      have hcard_idx : (IdxSmall.card : ℝ) ≤
          (S : ℝ) ^ 2 * (N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
            (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by
        dsimp [IdxSmall]; rw [Finset.card_sigma, Nat.cast_sum]
        have hpair_card : (((Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter fun q ↦ q.1 < q.2).card : ℝ) ≤
            (S : ℝ) ^ 2 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans
            (by rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq])
        have hinner : ∀ q ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter fun q ↦ q.1 < q.2,
            ((((Finset.Icc 1 N).filter (q.2 ∣ ·)) ×ˢ
              ((Finset.range (Nat.log2 N + 1)).sigma fun j ↦
                (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
                  1 ≤ t ∧ t ≤ N ∧ hasPairSol P N q.1 q.2 t = true)).card : ℝ) ≤
              (N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
                (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by
          rintro ⟨L', L⟩ hq
          rcases Finset.mem_filter.mp hq with ⟨hq_prod, hLL⟩
          rcases Finset.mem_product.mp hq_prod with ⟨hL'_mem, hL_mem⟩
          have hL' : 1 ≤ L' := (Finset.mem_Icc.mp hL'_mem).1
          have hLS : L ≤ S := (Finset.mem_Icc.mp hL_mem).2
          rw [Finset.card_product, Finset.card_sigma, Nat.cast_mul, Nat.cast_sum]
          have hb_le : (((Finset.Icc 1 N).filter (L ∣ ·)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans
              (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          have hsum_j : ∑ j ∈ Finset.range (Nat.log2 N + 1),
              (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
                1 ≤ t ∧ t ≤ N ∧ hasPairSol P N L' L t = true).card : ℝ) ≤
              ((Nat.log2 N + 1 : ℕ) : ℝ) *
                (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by
            refine (Finset.sum_le_card_nsmul (Finset.range (Nat.log2 N + 1)) _
              (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)))
              fun j hj ↦ ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
            have hj_le : 2 ^ j ≤ N :=
              (Nat.pow_le_pow_right (by omega)
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
                (Nat.log2_eq_log_two ▸ Nat.pow_log_le_self 2 (by omega : N ≠ 0))
            have hd := dyadic_pair_sol_card_le ⟨hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩
              hL' hLL hN hj_le
            rw [← hk] at hd; refine hd.trans ?_
            have hL_pow_S : (L : ℝ) ^ (4 * k + 2) ≤ (S : ℝ) ^ (4 * k + 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg L) (Nat.cast_le.mpr hLS) _
            gcongr
          calc (((Finset.Icc 1 N).filter (L ∣ ·)).card : ℝ) *
                ∑ j ∈ Finset.range (Nat.log2 N + 1),
                  (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
                    1 ≤ t ∧ t ≤ N ∧ hasPairSol P N L' L t = true).card : ℝ)
              ≤ (N : ℝ) * (((Nat.log2 N + 1 : ℕ) : ℝ) *
                  (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)))) :=
                mul_le_mul hb_le hsum_j
                  (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
            _ = (N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
                  (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by ring
        calc ∑ q ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter fun q ↦ q.1 < q.2,
              ((((Finset.Icc 1 N).filter (q.2 ∣ ·)) ×ˢ
                ((Finset.range (Nat.log2 N + 1)).sigma fun j ↦
                  (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun t ↦
                    1 ≤ t ∧ t ≤ N ∧ hasPairSol P N q.1 q.2 t = true)).card : ℝ)
            ≤ ∑ _q ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter fun q ↦ q.1 < q.2,
                (N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
                  (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) :=
              Finset.sum_le_sum hinner
          _ ≤ (S : ℝ) ^ 2 * ((N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
                (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hpair_card (by dsimp [C_blk]; positivity)
          _ = (S : ℝ) ^ 2 * (N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
                (C_blk * ((S : ℝ) ^ (4 * k + 2)) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by ring
      have hS_pow : (S : ℝ) ^ 2 * (S : ℝ) ^ (4 * k + 2) ≤ (N : ℝ) ^ ((4 * (k : ℝ) + 4) * δ) := by
        have hexp : δ * ((4 * k + 4 : ℕ) : ℝ) = (4 * (k : ℝ) + 4) * δ := by push_cast; ring
        calc (S : ℝ) ^ 2 * (S : ℝ) ^ (4 * k + 2)
            = (S : ℝ) ^ (4 * k + 4) := by rw [← pow_add]; congr 1; omega
          _ ≤ ((N : ℝ) ^ δ) ^ (4 * k + 4) := pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le _
          _ = (N : ℝ) ^ ((4 * (k : ℝ) + 4) * δ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, hexp]
      have hlog_b := nat_log2_add_one_le_mul_rpow hk2 hN
      have hcard_small : (BadSmall.card : ℝ) ≤ (IdxSmall.card : ℝ) :=
        Nat.cast_le.mpr Finset.card_image_le
      rw [div_le_iff₀ (sq_pos_of_pos hNpos)]
      calc (BadSmall.card : ℝ) ≤ (IdxSmall.card : ℝ) := hcard_small
        _ ≤ ((S : ℝ) ^ 2 * (S : ℝ) ^ (4 * k + 2)) * (N : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) *
              C_blk * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by linarith [hcard_idx]
        _ ≤ (N : ℝ) ^ ((4 * (k : ℝ) + 4) * δ) * (N : ℝ) *
              (4 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) *
              C_blk * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by
            have hCblk_nn : 0 ≤ C_blk := by dsimp [C_blk]; positivity
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_right hS_pow hNpos.le) hlog_b
                  (Nat.cast_nonneg _) (by positivity))
                hCblk_nn)
              le_rfl (by positivity) (by positivity)
        _ = C₂ * (N : ℝ) ^ (-(1 / (4 * (k : ℝ)))) * (N : ℝ) ^ 2 := by
            have hN_sq : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := by norm_cast
            have hN_one : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            have hprod_rpow : (N : ℝ) ^ ((4 * (k : ℝ) + 4) * δ) * (N : ℝ) *
                (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) =
                (N : ℝ) ^ (-(1 / (4 * (k : ℝ)))) * (N : ℝ) ^ 2 := by
              rw [hN_sq]; nth_rw 2 [hN_one]
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
                ← Real.rpow_add hNpos]
              congr 1; dsimp [δ]; field_simp [hk_pos.ne']; ring
            calc (N : ℝ) ^ ((4 * (k : ℝ) + 4) * δ) * (N : ℝ) *
                  (4 * (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) *
                  C_blk * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))
                = C₂ * ((N : ℝ) ^ ((4 * (k : ℝ) + 4) * δ) * (N : ℝ) *
                    (N : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) * (N : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by
                  dsimp [C₂]; ring
              _ = C₂ * (N : ℝ) ^ (-(1 / (4 * (k : ℝ)))) * (N : ℝ) ^ 2 := by rw [hprod_rpow]; ring
    have hsum_card : polyCount (visibleSet P) N + BadAll.card = N ^ 2 := by
      rw [polyCount_def, Finset.card_filter_add_card_filter_not,
        gridBox_def, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
    have hdiff_eq : (polyCount (visibleSet P) N : ℝ) / (N : ℝ) ^ 2 - 1 =
        -((BadAll.card : ℝ) / (N : ℝ) ^ 2) := by
      have hcast : (polyCount (visibleSet P) N : ℝ) + (BadAll.card : ℝ) = (N : ℝ) ^ 2 := by
        exact_mod_cast hsum_card
      field_simp [(sq_pos_of_pos hNpos).ne']; linarith
    have hBad_tot : (BadAll.card : ℝ) ≤ (BadLarge.card : ℝ) + (BadSmall.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Real.norm_eq_abs, hdiff_eq, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    calc (BadAll.card : ℝ) / (N : ℝ) ^ 2
        ≤ ((BadLarge.card : ℝ) + (BadSmall.card : ℝ)) / (N : ℝ) ^ 2 := by gcongr
      _ = (BadLarge.card : ℝ) / (N : ℝ) ^ 2 + (BadSmall.card : ℝ) / (N : ℝ) ^ 2 := add_div _ _ _
      _ ≤ C₁ * (N : ℝ) ^ (-(δ / 2)) + C₂ * (N : ℝ) ^ (-(1 / (4 * (k : ℝ)))) :=
          add_le_add hBadLarge_r hBadSmall_r
  have hlim1 : Tendsto (fun N : ℕ ↦ C₁ * (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop)
  have hlim2 : Tendsto (fun N : ℕ ↦ C₂ * (N : ℝ) ^ (-(1 / (4 * (k : ℝ))))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (4 * (k : ℝ)))).comp
        tendsto_natCast_atTop_atTop)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using hlim1.add hlim2))

/-- Asymptotic visibility density `polyDensity (visibleSet P) = 1` for every non-monomial
polynomial `P ∈ ℕ[X]` with zero constant term (Corollary 3.10). -/
theorem polyDensity_visibleSet_eq_one {P : ℕ[X]} (hP : IsNonMonomialZeroConst P) :
    polyDensity (visibleSet P) = 1 :=
  (hasPolyDensity_visibleSet_one hP).polyDensity_eq

end NonMonomialDensityOne

section ChaubeyPandeyRegavimBounds

/-- Chaubey--Pandey--Regavim Theorem 3.3 (`main.tex:347–358`): for all primes `p, q`, the quadratic
family `p x^2 + q x` has asymptotic visibility density `1 ≥ 𝒞_{p,q}`. -/
theorem cprPrimeConst_le_polyDensity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    HasPolyDensity (quadraticVisibleSet p q) 1 ∧
      cprPrimeConst p q ≤ polyDensity (quadraticVisibleSet p q) := by
  have hdens : HasPolyDensity (quadraticVisibleSet p q) 1 :=
    hasPolyDensity_visibleSet_one (isNonMonomialZeroConst_quadraticPoly hp.pos hq.pos)
  exact ⟨hdens, hdens.polyDensity_eq ▸ cprPrimeConst_le_one hp hq⟩

/-- Chaubey--Pandey--Regavim Theorem 3.4 (`main.tex:360–370`): for all coprime `p, q : ℕ` with
`0 < p` (including `(p, q) = (1, 0)` where `𝒞_{1,0}^* = 6 / π^2`), `𝒞_{p,q}^*` is a lower bound for
`polyDensity (quadraticVisibleSet p q)`. -/
theorem cprCoprimeConst_le_polyDensity {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) :
    cprCoprimeConst p q ≤ polyDensity (quadraticVisibleSet p q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hp1 : p = 1 := (Nat.coprime_zero_right (n := p)).mp hcop
    subst hp1
    obtain ⟨d, hd⟩ := hasPolyDensity_quadraticVisibleSet_one_zero
    have hle : 6 / Real.pi ^ 2 ≤ d := by
      refine le_of_tendsto_of_tendsto hasPolyDensity_visibleSet_X hd
        (Filter.Eventually.of_forall fun N ↦ ?_)
      dsimp only
      have hcnt := polyCount_mono visibleSet_X_subset_quadraticVisibleSet_one_zero N
      gcongr
    rw [cprCoprimeConst_one_zero, hd.polyDensity_eq]
    exact hle
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    have hdens : HasPolyDensity (quadraticVisibleSet p q) 1 :=
      hasPolyDensity_visibleSet_one (isNonMonomialZeroConst_quadraticPoly hp hq)
    rw [hdens.polyDensity_eq]
    exact cprCoprimeConst_le_one p q

end ChaubeyPandeyRegavimBounds

end Papers.arxiv_2601_15877
