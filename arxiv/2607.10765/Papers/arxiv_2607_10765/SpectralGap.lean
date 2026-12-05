module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.OperatorNorms

import PaperLib.LinearAlgebra.QuantumInformation.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finite
import Papers.arxiv_2607_10765.CorrelationDecay
import Papers.arxiv_2607_10765.HolderMoments
import Papers.arxiv_2607_10765.LehmannSpectrum
import Papers.arxiv_2607_10765.TrotterComparison
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Exponential Decay of Exact Correlations and Uniform Spectral Gap

This module formalizes the two main theorems of Chaithanya Rayudu and Jun Takahashi, *"Spectral
gap of Lee-Yang Hamiltonians"* (`arXiv:2607.10765v1`), proved under standard Lean axioms:

* `Papers.arxiv_2607_10765.norm_exactCorr_le_decay` (`thm:Z_decay`): for any Lee-Yang
  Hamiltonian `H`, uniform longitudinal field `h > 0`, inverse temperature `β > 0`, nonempty subset
  `S ⊆ [n]`, and `t ∈ [0, β]`, the exact connected two-point correlation function satisfies
  `‖f_S(t)‖ ≤ K * exp (-(h / 2) * min t (β - t))`.
* `Papers.arxiv_2607_10765.spectral_gap_ge`, `finrank_eigenspace_ground_eq_one`,
  `spectral_gap` (`thm:spectral_gap`): for any Lee-Yang Hamiltonian on `n > 0` qubits in a
  uniform field `h > 0`, the ground state of `H_h` is nondegenerate (`dim ker (H_h - E_0) = 1`) and
  satisfies the system-size-independent spectral gap bound `E_1 - E_0 ≥ h / 4`.
* `Papers.arxiv_2607_10765.nonVacuity_main_theorems`: concrete `n = 2` witness jointly
  satisfying `IsLeeYang`, `norm_exactCorr_le_decay`, and `spectral_gap`.

## Source correspondence

* `thm:Z_decay` (`main.tex:267-331`, `eq:Z_decay`): `norm_exactCorr_le_decay`.
* `thm:spectral_gap` (`main.tex:338-412`, `eq:spectral_gap`): `spectral_gap_ge`,
  `eigenvalues₀_eq_ground_iff`, `finrank_eigenspace_ground_eq_one`, `spectral_gap`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2607_10765

/-! ### Part 1: Exponential Decay of Exact Two-Point Correlations (`thm:Z_decay`) -/

section ExactCorrelationDecay

variable {n : ℕ}

private lemma constG_bounds (sys : TwoQubitSystem n) (h β : ℝ) :
    2 * constCT sys h β ≤ constG sys h β ∧
      2 * gammaBound sys h ≤ constG sys h β ∧
      2 * h ≤ constG sys h β ∧
      2 ≤ constG sys h β := by
  rw [constG_def]
  have h1 : constCT sys h β ≤ max (max (constCT sys h β) (gammaBound sys h)) (max h 1) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : gammaBound sys h ≤ max (max (constCT sys h β) (gammaBound sys h)) (max h 1) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : h ≤ max (max (constCT sys h β) (gammaBound sys h)) (max h 1) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : 1 ≤ max (max (constCT sys h β) (gammaBound sys h)) (max h 1) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma constK_ge_three (sys : TwoQubitSystem n) (hn : 0 < n)
    {h β : ℝ} (hh : 0 < h) :
    3 ≤ constK sys h β := by
  obtain ⟨_, _, h2hG, _⟩ := constG_bounds sys h β
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hC1 : 1 ≤ constCStar sys β := by
    rw [constCStar_def]
    exact le_trans hn1 (le_max_left _ _)
  have hprod : 512 * h ≤ 256 * constCStar sys β * constG sys h β := by
    calc
      512 * h = 256 * 1 * (2 * h) := by ring
      _ ≤ 256 * constCStar sys β * constG sys h β := by
            refine mul_le_mul ?_ h2hG (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hC1 (by positivity)
  have hdiv : 512 ≤ 256 * constCStar sys β * constG sys h β / h :=
    (le_div_iff₀ hh).mpr hprod
  rw [constK_def]
  linarith

private lemma three_quarters_le_exp_neg_quarter :
    (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  linarith

/-- **Theorem (`thm:Z_decay`)**: for any Lee-Yang Hamiltonian `sys`, nonempty subset
`S : Finset (Fin n)`, `h > 0`, `β > 0`, and `t ∈ [0, β]`,
`‖exactCorr sys h β S t‖ ≤ constK sys h β * Real.exp (-(h / 2) * min t (β - t))`. -/
theorem norm_exactCorr_le_decay {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) (hS : S.Nonempty) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β)
    {t : ℝ} (ht : t ∈ Set.Icc 0 β) :
    ‖exactCorr sys h β S t‖ ≤ constK sys h β * Real.exp (-(h / 2) * min t (β - t)) := by
  obtain ⟨i₀, _⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ i₀)
  obtain ⟨hCT_G, hΓ_G, hh_G, h2_G⟩ := constG_bounds sys h β
  let G : ℝ := constG sys h β
  let K : ℝ := constK sys h β
  let C_T : ℝ := constCT sys h β
  let C_star : ℝ := constCStar sys β
  let Γ : ℝ := gammaBound sys h
  let τ : ℝ := min t (β - t)
  have hG_pos : 0 < G := by dsimp only [G]; linarith
  have hK3 : 3 ≤ K := constK_ge_three sys hn hh
  have hτ0 : 0 ≤ τ := le_min ht.1 (sub_nonneg.mpr ht.2)
  have hτβ : 2 * τ ≤ β := by
    have h1 : τ ≤ t := min_le_left _ _
    have h2 : τ ≤ β - t := min_le_right _ _
    linarith
  have hW_nn : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
  have hΓ_nn : 0 ≤ Γ := gammaBound_nonneg hsys hh.le
  have hCT_nn : 0 ≤ C_T := by
    dsimp only [C_T]
    rw [constCT_def]
    positivity
  have hC_nn : 0 ≤ C_star := by
    dsimp only [C_star]
    rw [constCStar_def]
    exact le_trans (Nat.cast_nonneg n) (le_max_left _ _)
  by_cases hτ : τ < 1 / G
  · have hcorr2 : ‖exactCorr sys h β S t‖ ≤ 2 := norm_exactCorr_le sys hβ.le S ht
    have hhtau : h * τ ≤ 1 / 2 := by
      have h1 : h * τ ≤ h * (1 / G) := mul_le_mul_of_nonneg_left hτ.le hh.le
      have h2 : h * (1 / G) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hG_pos]
        linarith
      exact h1.trans h2
    have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-(h / 2) * τ) := by
      refine three_quarters_le_exp_neg_quarter.trans (Real.exp_le_exp.mpr ?_)
      linarith
    calc
      ‖exactCorr sys h β S t‖ ≤ 2 := hcorr2
      _ ≤ 3 * (3 / 4 : ℝ) := by norm_num
      _ ≤ K * Real.exp (-(h / 2) * τ) := mul_le_mul hK3 hexp_ge (by norm_num) (by linarith)
  · push Not at hτ
    have h2_le_βG : 2 ≤ β * G := by
      have h2G : 2 / G ≤ 2 * τ := by
        calc
          2 / G = 2 * (1 / G) := by ring
          _ ≤ 2 * τ := mul_le_mul_of_nonneg_left hτ (by norm_num)
      exact (div_le_iff₀ hG_pos).mp (h2G.trans hτβ)
    have hexp_ge1 : 1 ≤ Real.exp (h * τ / 2) := Real.one_le_exp (by positivity)
    have h2_le_target : 2 ≤ β * G * Real.exp (h * τ / 2) := by
      calc
        2 ≤ β * G := h2_le_βG
        _ = β * G * 1 := (mul_one _).symm
        _ ≤ β * G * Real.exp (h * τ / 2) :=
              mul_le_mul_of_nonneg_left hexp_ge1 (mul_nonneg hβ.le hG_pos.le)
    let M : ℕ := Nat.ceil (β * G * Real.exp (h * τ / 2))
    have hM_ge_real : β * G * Real.exp (h * τ / 2) ≤ (M : ℝ) := Nat.le_ceil _
    have hM2_real : (2 : ℝ) ≤ (M : ℝ) := h2_le_target.trans hM_ge_real
    have hM2 : 2 ≤ M := by exact_mod_cast hM2_real
    have hM_pos : 0 < M := by omega
    have hM_lt : (M : ℝ) < β * G * Real.exp (h * τ / 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hM_le_two : (M : ℝ) ≤ 2 * (β * G * Real.exp (h * τ / 2)) := by linarith
    let ε : ℝ := β / (M : ℝ)
    have hε_pos : 0 < ε := div_pos hβ (Nat.cast_pos.mpr hM_pos)
    have hMε : (M : ℝ) * ε = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hM_pos.ne')
    have hε_lower : 1 / (2 * G) * Real.exp (-h * τ / 2) ≤ ε := by
      have hmul : (1 / (2 * G) * Real.exp (-h * τ / 2)) * (M : ℝ) ≤ β := by
        have hexp_inv : Real.exp (-h * τ / 2) * Real.exp (h * τ / 2) = 1 := by
          rw [← Real.exp_add, show -h * τ / 2 + h * τ / 2 = 0 by ring, Real.exp_zero]
        calc
          (1 / (2 * G) * Real.exp (-h * τ / 2)) * (M : ℝ)
              ≤ (1 / (2 * G) * Real.exp (-h * τ / 2)) *
                  (2 * (β * G * Real.exp (h * τ / 2))) :=
                mul_le_mul_of_nonneg_left hM_le_two (by positivity)
          _ = β * (G / G) * (Real.exp (-h * τ / 2) * Real.exp (h * τ / 2)) := by ring
          _ = β := by rw [div_self hG_pos.ne', hexp_inv, mul_one, mul_one]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr hmul
    have hε_upper : ε ≤ 1 / G * Real.exp (-h * τ / 2) := by
      have hmul : β ≤ (1 / G * Real.exp (-h * τ / 2)) * (M : ℝ) := by
        have hexp_inv : Real.exp (-h * τ / 2) * Real.exp (h * τ / 2) = 1 := by
          rw [← Real.exp_add, show -h * τ / 2 + h * τ / 2 = 0 by ring, Real.exp_zero]
        calc
          β = β * (G / G) * (Real.exp (-h * τ / 2) * Real.exp (h * τ / 2)) := by
                rw [div_self hG_pos.ne', hexp_inv, mul_one, mul_one]
          _ = (1 / G * Real.exp (-h * τ / 2)) * (β * G * Real.exp (h * τ / 2)) := by ring
          _ ≤ (1 / G * Real.exp (-h * τ / 2)) * (M : ℝ) :=
                mul_le_mul_of_nonneg_left hM_ge_real (by positivity)
      exact (div_le_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr hmul
    have hε_le_invG : ε ≤ 1 / G := by
      have hexp1 : Real.exp (-h * τ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        ε ≤ 1 / G * Real.exp (-h * τ / 2) := hε_upper
        _ ≤ 1 / G * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = 1 / G := mul_one _
    have hεh_le : ε * h ≤ 1 / 2 := by
      calc
        ε * h ≤ (1 / G) * h := mul_le_mul_of_nonneg_right hε_le_invG hh.le
        _ = h / G := one_div_mul_eq_div _ _
        _ ≤ 1 / 2 := (div_le_iff₀ hG_pos).mpr (by linarith)
    have hεΓ_le : ε * Γ ≤ 1 / 2 := by
      calc
        ε * Γ ≤ (1 / G) * Γ := mul_le_mul_of_nonneg_right hε_le_invG hΓ_nn
        _ = Γ / G := one_div_mul_eq_div _ _
        _ ≤ 1 / 2 := (div_le_iff₀ hG_pos).mpr (by linarith)
    have hCTε_le : C_T * ε ≤ 1 / 2 := by
      calc
        C_T * ε ≤ C_T * (1 / G) := mul_le_mul_of_nonneg_left hε_le_invG hCT_nn
        _ = C_T / G := mul_one_div _ _
        _ ≤ 1 / 2 := (div_le_iff₀ hG_pos).mpr (by linarith)
    have hεt : ε ≤ t := hε_le_invG.trans (hτ.trans (min_le_left _ _))
    have hεβt : ε ≤ β - t := hε_le_invG.trans (hτ.trans (min_le_right _ _))
    let k : ℕ := Int.toNat ⌊t / ε + 1 / 2⌋
    have hk_floor_ge : (1 : ℤ) ≤ ⌊t / ε + 1 / 2⌋ := by
      refine Int.le_floor.mpr ?_
      have h1 : 1 ≤ t / ε := (one_le_div hε_pos).mpr hεt
      push_cast
      linarith
    have hk_int : (k : ℤ) = ⌊t / ε + 1 / 2⌋ :=
      Int.toNat_of_nonneg (le_trans (by decide : (0 : ℤ) ≤ 1) hk_floor_ge)
    have hk_real : (k : ℝ) = ((⌊t / ε + 1 / 2⌋ : ℤ) : ℝ) := by exact_mod_cast hk_int
    have hk1 : 1 ≤ k := by omega
    have hk_floor_lt : ⌊t / ε + 1 / 2⌋ < (M : ℤ) := by
      refine Int.floor_lt.mpr ?_
      have h_t_ub : t / ε ≤ (M : ℝ) - 1 := by
        rw [le_sub_iff_add_le, ← div_add_same hε_pos.ne']
        have hsum : t + ε ≤ β := by linarith
        calc
          (t + ε) / ε ≤ β / ε := div_le_div_of_nonneg_right hsum hε_pos.le
          _ = (M : ℝ) := by dsimp only [ε]; rw [div_div_cancel₀ hβ.ne']
      push_cast
      linarith
    have hkM : k ≤ M - 1 := by omega
    have hk_le_M : k ≤ M := by omega
    have hk_round : |t - (k : ℝ) * ε| ≤ ε / 2 := by
      have hfl1 : (k : ℝ) ≤ t / ε + 1 / 2 := by
        rw [hk_real]
        exact Int.floor_le _
      have hfl2 : t / ε + 1 / 2 < (k : ℝ) + 1 := by
        rw [hk_real]
        exact Int.lt_floor_add_one _
      have hdiv : |t / ε - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : t - (k : ℝ) * ε = (t / ε - (k : ℝ)) * ε := by
        field_simp [hε_pos.ne']
      rw [heq, abs_mul, abs_of_pos hε_pos]
      calc
        |t / ε - (k : ℝ)| * ε ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hdiv hε_pos.le
        _ = ε / 2 := by ring
    have hkε_mem : (k : ℝ) * ε ∈ Set.Icc (0 : ℝ) β := by
      refine ⟨mul_nonneg (Nat.cast_nonneg k) hε_pos.le, ?_⟩
      calc
        (k : ℝ) * ε ≤ (M : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le_M) hε_pos.le
        _ = β := hMε
    have hterm1 : ‖exactCorr sys h β S t - exactCorr sys h β S ((k : ℝ) * ε)‖ ≤
        Real.exp (-(h / 2) * τ) := by
      have hmvt := norm_exactCorr_sub_le hsys hh.le hβ.le S ht hkε_mem
      have h1 : 2 * Γ * |t - (k : ℝ) * ε| ≤ Γ * ε := by
        calc
          2 * Γ * |t - (k : ℝ) * ε| ≤ 2 * Γ * (ε / 2) :=
                mul_le_mul_of_nonneg_left hk_round (by positivity)
          _ = Γ * ε := by ring
      have h2 : Γ * ε ≤ (Γ / G) * Real.exp (-h * τ / 2) := by
        calc
          Γ * ε ≤ Γ * (1 / G * Real.exp (-h * τ / 2)) :=
                mul_le_mul_of_nonneg_left hε_upper hΓ_nn
          _ = (Γ / G) * Real.exp (-h * τ / 2) := by ring
      have hΓdiv : Γ / G ≤ 1 := (div_le_one hG_pos).mpr (by linarith)
      have h3 : (Γ / G) * Real.exp (-h * τ / 2) ≤ 1 * Real.exp (-h * τ / 2) :=
        mul_le_mul_of_nonneg_right hΓdiv (Real.exp_pos _).le
      refine hmvt.trans (h1.trans (h2.trans (h3.trans_eq ?_)))
      rw [one_mul, show -h * τ / 2 = -(h / 2) * τ by ring]
    have hterm2 : ‖exactCorr sys h β S ((k : ℝ) * ε) - trotterCorr sys S ε h M k‖ ≤
        Real.exp (-(h / 2) * τ) := by
      have hcmp := trotter_compare_le hsys S hh.le hβ.le hM2 hk1 hkM hεΓ_le
        (by linarith : C_T * ε ≤ 1)
      have h1 : C_T * ε ≤ (C_T / G) * Real.exp (-h * τ / 2) := by
        calc
          C_T * ε ≤ C_T * (1 / G * Real.exp (-h * τ / 2)) :=
                mul_le_mul_of_nonneg_left hε_upper hCT_nn
          _ = (C_T / G) * Real.exp (-h * τ / 2) := by ring
      have hCTdiv : C_T / G ≤ 1 := (div_le_one hG_pos).mpr (by linarith)
      have h2 : (C_T / G) * Real.exp (-h * τ / 2) ≤ 1 * Real.exp (-h * τ / 2) :=
        mul_le_mul_of_nonneg_right hCTdiv (Real.exp_pos _).le
      refine hcmp.trans (h1.trans (h2.trans_eq ?_))
      rw [one_mul, show -h * τ / 2 = -(h / 2) * τ by ring]
    have hterm3 : ‖trotterCorr sys S ε h M k‖ ≤
        (256 * C_star * G / h) * Real.exp (-(h / 2) * τ) := by
      have hfixed := norm_trotterCorr_div_le_exp hsys S hh hβ hk1 hkM (by linarith : ε * h ≤ 2)
      have hmin_ge : τ - ε / 2 ≤ min ((k : ℝ) * ε) (β - (k : ℝ) * ε) := by
        have hk_ge : τ - ε / 2 ≤ (k : ℝ) * ε := by
          have hkt : t - ε / 2 ≤ (k : ℝ) * ε := by
            have := (abs_le.mp hk_round).2
            linarith
          have hτt : τ ≤ t := min_le_left _ _
          linarith
        have hMk_ge : τ - ε / 2 ≤ β - (k : ℝ) * ε := by
          have hkt : (k : ℝ) * ε ≤ t + ε / 2 := by
            have := (abs_le.mp hk_round).1
            linarith
          have hτβt : τ ≤ β - t := min_le_right _ _
          linarith
        exact le_min hk_ge hMk_ge
      have hdk_ge : τ ≤ ε * ((min k (M - k) + 1 : ℕ) : ℝ) := by
        have hMk_eq : ((M - k : ℕ) : ℝ) * ε = β - (k : ℝ) * ε := by
          rw [Nat.cast_sub hk_le_M, sub_mul, hMε]
        have hmin_mul : min ((k : ℝ) * ε) (β - (k : ℝ) * ε) =
            ε * ((min k (M - k) : ℕ) : ℝ) := by
          rw [← hMk_eq]
          by_cases hkm : k ≤ M - k
          · have hkr : (k : ℝ) * ε ≤ ((M - k : ℕ) : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) hε_pos.le
            rw [Nat.min_eq_left hkm, min_eq_left hkr, mul_comm]
          · have hmk : M - k ≤ k := by omega
            have hmr : ((M - k : ℕ) : ℝ) * ε ≤ (k : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hε_pos.le
            rw [Nat.min_eq_right hmk, min_eq_right hmr, mul_comm]
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← hmin_mul]
        linarith
      have hexp_decay : Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ)) ≤
          Real.exp (-h * τ) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hdk_ge hh.le
        linarith
      have hinv_le : (ε * h)⁻¹ ≤ 2 * G / h * Real.exp (h * τ / 2) := by
        have hpos_den : 0 < 1 / (2 * G) * Real.exp (-h * τ / 2) := by positivity
        have hε_inv : ε⁻¹ ≤ 2 * G * Real.exp (h * τ / 2) := by
          have := inv_anti₀ hpos_den hε_lower
          rw [one_div, mul_inv, inv_inv, ← Real.exp_neg] at this
          simpa [show -(-(h * τ) / 2) = h * τ / 2 by ring] using this
        calc
          (ε * h)⁻¹ = ε⁻¹ * h⁻¹ := mul_inv ε h
          _ ≤ (2 * G * Real.exp (h * τ / 2)) * h⁻¹ :=
                mul_le_mul_of_nonneg_right hε_inv (inv_pos.mpr hh).le
          _ = 2 * G / h * Real.exp (h * τ / 2) := by ring
      have hcomb : 128 * C_star / (ε * h) * Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ)) ≤
          (256 * C_star * G / h) * Real.exp (-(h / 2) * τ) := by
        calc
          128 * C_star / (ε * h) * Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ))
              = (128 * C_star * (ε * h)⁻¹) *
                  Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (128 * C_star * (2 * G / h * Real.exp (h * τ / 2))) * Real.exp (-h * τ) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity))
                  hexp_decay (Real.exp_pos _).le (by positivity)
          _ = (256 * C_star * G / h) * (Real.exp (h * τ / 2) * Real.exp (-h * τ)) := by ring
          _ = (256 * C_star * G / h) * Real.exp (-(h / 2) * τ) := by
                rw [← Real.exp_add]
                congr 2
                ring
      exact hfixed.trans hcomb
    have htri : ‖exactCorr sys h β S t‖ ≤
        ‖exactCorr sys h β S t - exactCorr sys h β S ((k : ℝ) * ε)‖ +
          ‖exactCorr sys h β S ((k : ℝ) * ε) - trotterCorr sys S ε h M k‖ +
          ‖trotterCorr sys S ε h M k‖ := by
      have hid : exactCorr sys h β S t =
          (exactCorr sys h β S t - exactCorr sys h β S ((k : ℝ) * ε)) +
            (exactCorr sys h β S ((k : ℝ) * ε) - trotterCorr sys S ε h M k) +
            trotterCorr sys S ε h M k := by
        ring
      conv_lhs => rw [hid]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have hK_eq : (256 * C_star * G / h + 2) * Real.exp (-(h / 2) * τ) =
        K * Real.exp (-(h / 2) * τ) := by
      dsimp only [K, C_star, G]
      rw [constK_def]
    linarith

end ExactCorrelationDecay

/-! ### Part 2: Uniform Spectral Gap and Nondegeneracy (`thm:spectral_gap`) -/

section SpectralGap

variable {n : ℕ}

private lemma constK_le_quad {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h β : ℝ} (hh : 0 < h) (hβ1 : 1 ≤ β) :
    constK sys h β ≤
      (256 * max (n : ℝ) (6 * sys.bondWeight) *
          (2 * (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1)) / h +
        2) * β ^ 2 := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
  have hW : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
  have hΓ : 0 ≤ gammaBound sys h := gammaBound_nonneg hsys hh.le
  have hC_le : constCStar sys β ≤ max (n : ℝ) (6 * sys.bondWeight) * β := by
    rw [constCStar_def]
    refine max_le ?_ ?_
    · calc
        (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * β := mul_le_mul_of_nonneg_left hβ1 (Nat.cast_nonneg n)
        _ ≤ max (n : ℝ) (6 * sys.bondWeight) * β :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hβ_pos.le
    · calc
        6 * β * sys.bondWeight = (6 * sys.bondWeight) * β := by ring
        _ ≤ max (n : ℝ) (6 * sys.bondWeight) * β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hβ_pos.le
  have hCT_le : constCT sys h β ≤ 48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) * β := by
    rw [constCT_def]
    have hWβ : sys.bondWeight ≤ sys.bondWeight * β :=
      (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hβ1 hW)
    nlinarith
  have hG_le : constG sys h β ≤
      (2 * (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1)) * β := by
    rw [constG_def]
    have hmax1 : max (max (constCT sys h β) (gammaBound sys h)) (max h 1) ≤
        (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1) * β := by
      refine max_le (max_le (hCT_le.trans (mul_le_mul_of_nonneg_right
        (by linarith [hh.le, hΓ]) hβ_pos.le)) ?_) (max_le ?_ ?_)
      · calc
          gammaBound sys h ≤ (gammaBound sys h) * β :=
                (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hβ1 hΓ)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (gammaBound sys h)])
                hβ_pos.le
      · calc
          h ≤ h * β := (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hβ1 hh.le)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (gammaBound sys h)])
                hβ_pos.le
      · calc
          (1 : ℝ) ≤ 1 * β := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (gammaBound sys h)])
                hβ_pos.le
    linarith
  have hC_nn : 0 ≤ constCStar sys β := by
    rw [constCStar_def]
    exact le_trans (Nat.cast_nonneg n) (le_max_left _ _)
  have hG_nn : 0 ≤ constG sys h β := by
    rw [constG_def]
    exact mul_nonneg zero_le_two (le_trans zero_le_one (le_trans (le_max_right _ _)
      (le_max_right _ _)))
  have hprod : constCStar sys β * constG sys h β ≤
      (max (n : ℝ) (6 * sys.bondWeight) *
          (2 * (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1))) *
        β ^ 2 := by
    calc
      constCStar sys β * constG sys h β
          ≤ (max (n : ℝ) (6 * sys.bondWeight) * β) *
              ((2 * (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1)) *
                β) :=
            mul_le_mul hC_le hG_le hG_nn (mul_nonneg (le_trans (Nat.cast_nonneg n)
              (le_max_left _ _)) hβ_pos.le)
      _ = _ := by ring
  have h1_le_β2 : 1 ≤ β ^ 2 := by nlinarith
  rw [constK_def]
  calc
    256 * constCStar sys β * constG sys h β / h + 2
        = 256 * (constCStar sys β * constG sys h β) / h + 2 := by ring
    _ ≤ 256 * ((max (n : ℝ) (6 * sys.bondWeight) *
          (2 * (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1))) *
            β ^ 2) / h + 2 * β ^ 2 := by
          gcongr
          linarith
    _ = _ := by ring

private lemma tendsto_const_mul_sq_mul_exp_neg_atTop {C b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun β : ℝ ↦ C * β ^ 2 * Real.exp (-b * β)) Filter.atTop (𝓝 0) := by
  have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) b hb
  have hrew : (fun β : ℝ ↦ C * (β ^ (2 : ℝ) * Real.exp (-b * β))) =ᶠ[Filter.atTop]
      fun β : ℝ ↦ C * β ^ 2 * Real.exp (-b * β) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  simpa using (hpow.const_mul C).congr' hrew

/-- **Theorem (`thm:spectral_gap`, gap inequality)**: for any Lee-Yang Hamiltonian on `n > 0`
qubits in a uniform longitudinal field `h > 0`, the spectral gap between the two lowest eigenvalues
of `H_h` satisfies `E_1 - E_0 ≥ h / 4`. -/
theorem spectral_gap_ge {sys : TwoQubitSystem n} (hn : 0 < n) (hsys : sys.IsLeeYang)
    {h : ℝ} (hh : 0 < h) :
    let hH := isHermitian_fieldHamiltonian sys h
    let hc : 2 ≤ Fintype.card (Fin n → Bool) := by
      simpa [Fintype.card_bool] using Nat.succ_le_of_lt (Nat.one_lt_two_pow hn.ne')
    h / 4 ≤
      hH.eigenvalues₀ ⟨Fintype.card (Fin n → Bool) - 2, by omega⟩ -
        hH.eigenvalues₀ ⟨Fintype.card (Fin n → Bool) - 1, by omega⟩ := by
  intro hH hc
  let idx₀ : Fin (Fintype.card (Fin n → Bool)) :=
    ⟨Fintype.card (Fin n → Bool) - 1, by omega⟩
  let idx₁ : Fin (Fintype.card (Fin n → Bool)) :=
    ⟨Fintype.card (Fin n → Bool) - 2, by omega⟩
  let E₀ : ℝ := hH.eigenvalues₀ idx₀
  let E₁ : ℝ := hH.eigenvalues₀ idx₁
  change h / 4 ≤ E₁ - E₀
  by_contra! hlt
  let δ : ℝ := E₁ - E₀
  have hE01 : E₀ ≤ E₁ := hH.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp [idx₀, idx₁]; omega))
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hE01
  have hb : 0 < h / 4 - δ := sub_pos.mpr hlt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Bool)))
  let a : QuantumInformation.QubitSpace n := hH.eigenvectorBasis (e idx₀)
  let b : QuantumInformation.QubitSpace n := hH.eigenvectorBasis (e idx₁)
  have hidx_ne : idx₀ ≠ idx₁ := fun heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp [idx₀, idx₁] at hv
    omega
  have ha : ‖a‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e idx₀)
  have hb_norm : ‖b‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e idx₁)
  have hab : ⟪a, b⟫_ℂ = 0 := hH.eigenvectorBasis.orthonormal.2 (e.injective.ne hidx_ne)
  let A_quad : ℝ :=
    2 ^ n *
      (256 * max (n : ℝ) (6 * sys.bondWeight) *
          (2 * (48 * ((gammaBound sys h) ^ 2 + sys.bondWeight) + gammaBound sys h + h + 1)) / h +
        2)
  have hpair_bound : ∀ (S : Finset (Fin n)), S.Nonempty →
      ∀ (i j : Fin (Fintype.card (Fin n → Bool))),
      hH.eigenvalues₀ i ≤ E₀ + δ → hH.eigenvalues₀ j ≤ E₀ + δ →
      ∀ {β : ℝ}, 1 ≤ β →
      ‖⟪hH.eigenvectorBasis (e i),
          (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
            (hH.eigenvectorBasis (e j))⟫_ℂ‖ ^ 2 ≤
        A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β) := by
    intro S hS i j hi hj β hβ1
    have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
    have hterm := lehmann_eigenvalues₀_term_le sys h β S i j
    dsimp only at hterm
    have hw := lehmann_weight_ge sys h hβ_pos.le hi hj
    have hdecay := norm_exactCorr_le_decay hsys S hS hh hβ_pos
      (⟨by linarith, by linarith⟩ : β / 2 ∈ Set.Icc 0 β)
    have hre_le : (exactCorr sys h β S (β / 2)).re ≤ ‖exactCorr sys h β S (β / 2)‖ :=
      Complex.re_le_norm _
    have hmin_eq : min (β / 2) (β - β / 2) = β / 2 := by
      rw [show β - β / 2 = β / 2 by ring, min_self]
    rw [hmin_eq] at hdecay
    have hcombined : (2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ) *
        ‖⟪hH.eigenvectorBasis (e i),
            (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
              (hH.eigenvectorBasis (e j))⟫_ℂ‖ ^ 2 ≤
        constK sys h β * Real.exp (-(h / 2) * (β / 2)) := by
      calc
        (2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ) * _
            ≤ (Real.exp (-β * (hH.eigenvalues₀ i + hH.eigenvalues₀ j) / 2) /
                (partitionFn sys h β).re) * _ :=
              mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ ≤ (exactCorr sys h β S (β / 2)).re := hterm
        _ ≤ ‖exactCorr sys h β S (β / 2)‖ := hre_le
        _ ≤ constK sys h β * Real.exp (-(h / 2) * (β / 2)) := hdecay
    have hpos_wt : 0 < (2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ) := by positivity
    have hdiv_wt : ‖⟪hH.eigenvectorBasis (e i),
        (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
          (hH.eigenvectorBasis (e j))⟫_ℂ‖ ^ 2 ≤
        constK sys h β * Real.exp (-(h / 2) * (β / 2)) /
          ((2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ)) :=
      (le_div_iff₀ hpos_wt).mpr (by simpa [mul_comm] using hcombined)
    have hrew : constK sys h β * Real.exp (-(h / 2) * (β / 2)) /
          ((2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ)) =
        (2 : ℝ) ^ n * constK sys h β * Real.exp (-(h / 4 - δ) * β) := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
      have hexp : Real.exp (-(h / 2) * (β / 2)) * Real.exp (-(-β * δ)) =
          Real.exp (-(h / 4 - δ) * β) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        constK sys h β * Real.exp (-(h / 2) * (β / 2)) *
            ((2 : ℝ) ^ n * Real.exp (-(-β * δ)))
            = (2 : ℝ) ^ n * constK sys h β *
                (Real.exp (-(h / 2) * (β / 2)) * Real.exp (-(-β * δ))) := by ring
        _ = (2 : ℝ) ^ n * constK sys h β * Real.exp (-(h / 4 - δ) * β) := by rw [hexp]
    have hK_le := constK_le_quad hsys hh hβ1
    calc
      ‖⟪hH.eigenvectorBasis (e i),
          (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
            (hH.eigenvectorBasis (e j))⟫_ℂ‖ ^ 2
          ≤ (2 : ℝ) ^ n * constK sys h β * Real.exp (-(h / 4 - δ) * β) :=
            hdiv_wt.trans_eq hrew
      _ ≤ A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β) := by
            have hmul := mul_le_mul_of_nonneg_left hK_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
            have hmul' := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(h / 4 - δ) * β)).le
            exact hmul'.trans_eq (by dsimp [A_quad]; ring)
  have hoff : ∀ S : Finset (Fin n), S.Nonempty → ⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ = 0 := by
    intro S hS
    have htend := tendsto_const_mul_sq_mul_exp_neg_atTop (C := A_quad) hb
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ ‖⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ‖ ^ 2)
        Filter.atTop (𝓝 (‖⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ‖ ^ 2)) := tendsto_const_nhds
    have hle_ev : (fun _ : ℝ ↦ ‖⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ‖ ^ 2) ≤ᶠ[Filter.atTop]
        fun β : ℝ ↦ A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ1
      have hbnd := hpair_bound S hS idx₀ idx₁ (by dsimp [E₀]; linarith)
        (by dsimp [δ, E₀, E₁]; ring_nf; linarith) hβ1
      have hid_ab : ⟪a, (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
          b⟫_ℂ = ⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right, inner_smul_right, hab,
          mul_zero, sub_zero]
      change ‖⟪a, (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
          b⟫_ℂ‖ ^ 2 ≤ A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β) at hbnd
      rwa [← hid_ab]
    have hsq_le : ‖⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hconst htend hle_ev
    have hsq0 : ‖⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ‖ ^ 2 = 0 :=
      le_antisymm hsq_le (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hdiag : ∀ S : Finset (Fin n), S.Nonempty →
      ⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ = ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ := by
    intro S hS
    have hsqrt_tend : Filter.Tendsto
        (fun β : ℝ ↦ 2 * Real.sqrt (A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β)))
        Filter.atTop (𝓝 0) := by
      have ht := (tendsto_const_mul_sq_mul_exp_neg_atTop (C := A_quad) hb).sqrt.const_mul 2
      simpa using ht
    have hconst : Filter.Tendsto
        (fun _ : ℝ ↦ ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
            ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ‖)
        Filter.atTop
        (𝓝 ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ - ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ‖) :=
      tendsto_const_nhds
    have hle_ev :
        (fun _ : ℝ ↦ ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
            ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ‖) ≤ᶠ[Filter.atTop]
          fun β : ℝ ↦ 2 * Real.sqrt (A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ1
      have ha_bnd := hpair_bound S hS idx₀ idx₀ (by dsimp [E₀]; linarith)
        (by dsimp [E₀]; linarith) hβ1
      have hb_bnd := hpair_bound S hS idx₁ idx₁ (by dsimp [δ, E₀, E₁]; ring_nf; linarith)
        (by dsimp [δ, E₀, E₁]; ring_nf; linarith) hβ1
      have hid_aa : ⟪a, (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
          a⟫_ℂ = ⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
            exactExpectation sys h β (pauliZProd S) := by
        have haa : ⟪a, a⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, ha]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right, inner_smul_right, haa, mul_one]
      have hid_bb : ⟪b, (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
          b⟫_ℂ = ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ -
            exactExpectation sys h β (pauliZProd S) := by
        have hbb : ⟪b, b⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hb_norm]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right, inner_smul_right, hbb, mul_one]
      have ha_norm : ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
            exactExpectation sys h β (pauliZProd S)‖ ≤
          Real.sqrt (A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        change ‖⟪a, (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
            a⟫_ℂ‖ ^ 2 ≤ A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β) at ha_bnd
        rwa [← hid_aa]
      have hb_norm' : ‖⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ -
            exactExpectation sys h β (pauliZProd S)‖ ≤
          Real.sqrt (A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        change ‖⟪b, (pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1).toEuclideanLin
            b⟫_ℂ‖ ^ 2 ≤ A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β) at hb_bnd
        rwa [← hid_bb]
      calc
        ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ - ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ‖
            = ‖(⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
                  exactExpectation sys h β (pauliZProd S)) -
                (⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ -
                  exactExpectation sys h β (pauliZProd S))‖ := by ring_nf
        _ ≤ ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
                exactExpectation sys h β (pauliZProd S)‖ +
              ‖⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ -
                exactExpectation sys h β (pauliZProd S)‖ := norm_sub_le _ _
        _ ≤ 2 * Real.sqrt (A_quad * β ^ 2 * Real.exp (-(h / 4 - δ) * β)) := by linarith
    have hnorm_le : ‖⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ -
        ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hconst hsqrt_tend hle_ev
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _)))
  exact orthonormal_pair_contradiction_of_pauliZProd ha hb_norm hab hoff hdiag

/-- Strict ground-state gap separation `E_0 + h / 4 ≤ eigenvalues₀ k` for all non-ground indices
`k ≠ idx₀`. -/
theorem eigenvalues₀_eq_ground_iff {sys : TwoQubitSystem n} (hn : 0 < n) (hsys : sys.IsLeeYang)
    {h : ℝ} (hh : 0 < h) (k : Fin (Fintype.card (Fin n → Bool))) :
    let hH := isHermitian_fieldHamiltonian sys h
    let hc : 1 ≤ Fintype.card (Fin n → Bool) := by
      simpa [Fintype.card_bool] using Nat.one_le_two_pow
    let idx₀ : Fin (Fintype.card (Fin n → Bool)) :=
      ⟨Fintype.card (Fin n → Bool) - 1, by omega⟩
    hH.eigenvalues₀ k = hH.eigenvalues₀ idx₀ ↔ k = idx₀ := by
  intro hH hc idx₀
  constructor
  · intro heq
    by_contra hne
    have hc2 : 2 ≤ Fintype.card (Fin n → Bool) := by
      simpa [Fintype.card_bool] using Nat.succ_le_of_lt (Nat.one_lt_two_pow hn.ne')
    let idx₁ : Fin (Fintype.card (Fin n → Bool)) :=
      ⟨Fintype.card (Fin n → Bool) - 2, by omega⟩
    have hkle : k ≤ idx₁ := Fin.le_def.mpr (by
      have hkv : k.val ≠ Fintype.card (Fin n → Bool) - 1 := fun hv ↦ hne (Fin.ext hv)
      have hklt : k.val < Fintype.card (Fin n → Bool) := k.isLt
      dsimp [idx₁]
      omega)
    have hgap := spectral_gap_ge hn hsys hh
    dsimp only at hgap
    have hE1_le : hH.eigenvalues₀ idx₁ ≤ hH.eigenvalues₀ k := hH.eigenvalues₀_antitone hkle
    linarith
  · rintro rfl
    rfl

/-- Ground-state nondegeneracy (`dim ker (H_h - E_0) = 1`) for a Lee-Yang Hamiltonian on `n > 0`
qubits in a uniform longitudinal field `h > 0`. -/
theorem finrank_eigenspace_ground_eq_one {sys : TwoQubitSystem n} (hn : 0 < n)
    (hsys : sys.IsLeeYang) {h : ℝ} (hh : 0 < h) :
    let H := fieldHamiltonian sys h
    let hH := isHermitian_fieldHamiltonian sys h
    let hc : 1 ≤ Fintype.card (Fin n → Bool) := by
      simpa [Fintype.card_bool] using Nat.one_le_two_pow
    let E₀ := hH.eigenvalues₀ ⟨Fintype.card (Fin n → Bool) - 1, by omega⟩
    Module.finrank ℂ (Module.End.eigenspace H.toEuclideanLin (E₀ : ℂ)) = 1 := by
  intro H hH hc E₀
  let idx₀ : Fin (Fintype.card (Fin n → Bool)) :=
    ⟨Fintype.card (Fin n → Bool) - 1, by omega⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Bool)))
  let b := hH.eigenvectorBasis
  let v₀ : QuantumInformation.QubitSpace n := b (e idx₀)
  have hv₀_eig : H.toEuclideanLin v₀ = (E₀ : ℂ) • v₀ := by
    have h1 := hH.toEuclideanLin_eigenvectorBasis (e idx₀)
    have h2 : hH.eigenvalues (e idx₀) = E₀ := hH.eigenvalues_apply_equivOfCardEq idx₀
    rw [h2] at h1
    exact h1
  have hv₀_mem : v₀ ∈ Module.End.eigenspace H.toEuclideanLin (E₀ : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr hv₀_eig
  have hv₀_ne : (⟨v₀, hv₀_mem⟩ : Module.End.eigenspace H.toEuclideanLin (E₀ : ℂ)) ≠ 0 := by
    intro h0
    have hv0 : v₀ = 0 := congrArg Subtype.val h0
    have hnorm1 : ‖v₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e idx₀)
    rw [hv0, norm_zero] at hnorm1
    norm_num at hnorm1
  refine finrank_eq_one ⟨v₀, hv₀_mem⟩ hv₀_ne fun w ↦ ?_
  have hw_eig : H.toEuclideanLin w.1 = (E₀ : ℂ) • w.1 :=
    Module.End.mem_eigenspace_iff.mp w.2
  have hcoord : ∀ l : Fin n → Bool, l ≠ e idx₀ → ⟪b l, w.1⟫_ℂ = 0 := by
    intro l hl
    have hsymm : ⟪b l, H.toEuclideanLin w.1⟫_ℂ = ⟪H.toEuclideanLin (b l), w.1⟫_ℂ := by
      have hHeq : Hᴴ = H := hH.eq
      calc
        ⟪b l, H.toEuclideanLin w.1⟫_ℂ = ⟪(Hᴴ).toEuclideanLin (b l), w.1⟫_ℂ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ = ⟪H.toEuclideanLin (b l), w.1⟫_ℂ := by rw [hHeq]
    have hlhs : ⟪b l, H.toEuclideanLin w.1⟫_ℂ = (E₀ : ℂ) * ⟪b l, w.1⟫_ℂ := by
      rw [hw_eig, inner_smul_right]
    have hrhs : ⟪H.toEuclideanLin (b l), w.1⟫_ℂ = (hH.eigenvalues l : ℂ) * ⟪b l, w.1⟫_ℂ := by
      rw [show b l = hH.eigenvectorBasis l from rfl, hH.toEuclideanLin_eigenvectorBasis l,
        inner_smul_left]
      simp
    have hdiff : ((hH.eigenvalues l - E₀ : ℝ) : ℂ) * ⟪b l, w.1⟫_ℂ = 0 := by
      push_cast
      linear_combination hrhs.symm.trans (hsymm.symm.trans hlhs)
    have hne_eig : hH.eigenvalues l ≠ E₀ := by
      let k := e.symm l
      have hkl : hH.eigenvalues l = hH.eigenvalues₀ k := by
        have h := hH.eigenvalues_apply_equivOfCardEq k
        dsimp only [k] at h
        rwa [Equiv.apply_symm_apply] at h
      have hk_ne : k ≠ idx₀ := fun hk ↦ hl (by simpa [k] using congrArg e hk)
      rw [hkl]
      exact mt (eigenvalues₀_eq_ground_iff hn hsys hh k).mp hk_ne
    have hce_ne : ((hH.eigenvalues l - E₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne_eig)
    exact (mul_eq_zero.mp hdiff).resolve_left hce_ne
  have hrepr : w.1 = ⟪b (e idx₀), w.1⟫_ℂ • v₀ := by
    have hsum := (b.sum_repr' w.1).symm
    rw [Finset.sum_eq_single (e idx₀)] at hsum
    · exact hsum
    · intro l _ hl
      rw [hcoord l hl, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ (e idx₀)) hmem
  refine ⟨⟪b (e idx₀), w.1⟫_ℂ, ?_⟩
  ext1
  exact hrepr.symm

/-- **Theorem (`thm:spectral_gap`, combined)**: for any Lee-Yang Hamiltonian on `n > 0` qubits in a
uniform field `h > 0`, the ground state is nondegenerate (`E_0 < E_1` and `dim ker (H_h - E_0) = 1`)
and the spectral gap satisfies `E_1 - E_0 ≥ h / 4`. -/
theorem spectral_gap {sys : TwoQubitSystem n} (hn : 0 < n) (hsys : sys.IsLeeYang)
    {h : ℝ} (hh : 0 < h) :
    let H := fieldHamiltonian sys h
    let hH := isHermitian_fieldHamiltonian sys h
    let hc : 2 ≤ Fintype.card (Fin n → Bool) := by
      simpa [Fintype.card_bool] using Nat.succ_le_of_lt (Nat.one_lt_two_pow hn.ne')
    let E₀ := hH.eigenvalues₀ ⟨Fintype.card (Fin n → Bool) - 1, by omega⟩
    let E₁ := hH.eigenvalues₀ ⟨Fintype.card (Fin n → Bool) - 2, by omega⟩
    E₀ < E₁ ∧ h / 4 ≤ E₁ - E₀ ∧
      Module.finrank ℂ (Module.End.eigenspace H.toEuclideanLin (E₀ : ℂ)) = 1 := by
  intro H hH hc E₀ E₁
  have hgap := spectral_gap_ge hn hsys hh
  dsimp only at hgap
  have hlt : E₀ < E₁ := by linarith
  exact ⟨hlt, hgap, finrank_eigenspace_ground_eq_one hn hsys hh⟩

end SpectralGap

/-! ### Part 3: Concrete Two-Qubit Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate `2`-qubit Lee-Yang coupling with all five interaction parameters
nonzero (`wz = 5`, `wx = 2`, `wy = 1`, `wxy = 1`, `wyx = 1`). -/
def nonVacuityCoupling : TwoQubitCoupling where
  wz := 5
  wx := 2
  wy := 1
  wxy := 1
  wyx := 1

/-- Definitional unfolding of `nonVacuityCoupling`. -/
theorem nonVacuityCoupling_def :
    nonVacuityCoupling = { wz := 5, wx := 2, wy := 1, wxy := 1, wyx := 1 } := by
  rw [nonVacuityCoupling]

/-- Concrete `2`-qubit Lee-Yang system witnessing non-vacuity of `thm:Z_decay` and
`thm:spectral_gap`. -/
def nonVacuitySystem : TwoQubitSystem 2 where
  bonds := [{ site₁ := 0, site₂ := 1, ne := by decide, coupling := nonVacuityCoupling }]

/-- Definitional unfolding of `nonVacuitySystem`. -/
theorem nonVacuitySystem_def :
    nonVacuitySystem =
      { bonds :=
          [{ site₁ := 0, site₂ := 1, ne := by decide, coupling := nonVacuityCoupling }] } := by
  rw [nonVacuitySystem]

/-- `nonVacuityCoupling` satisfies the Lee-Yang inequality `eq:LY_condition`. -/
theorem isLeeYang_nonVacuityCoupling : Papers.arxiv_2607_10765.IsLeeYang nonVacuityCoupling := by
  rw [isLeeYang_iff, nonVacuityCoupling_def]
  dsimp only
  norm_num
  have h1 : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h2 : Real.sqrt 9 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith

/-- `nonVacuitySystem` satisfies `TwoQubitSystem.IsLeeYang`. -/
theorem isLeeYang_nonVacuitySystem : nonVacuitySystem.IsLeeYang := by
  rw [TwoQubitSystem.isLeeYang_iff, nonVacuitySystem_def]
  intro b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact isLeeYang_nonVacuityCoupling

/-- Joint non-vacuity theorem for `thm:Z_decay` and `thm:spectral_gap` on the concrete `2`-qubit
system `nonVacuitySystem` with field `h = 1`, `β = 2`, `S = {0}`, `t = 1`. -/
theorem nonVacuity_main_theorems :
    nonVacuitySystem.IsLeeYang ∧
      ‖exactCorr nonVacuitySystem 1 2 {0} 1‖ ≤
        constK nonVacuitySystem 1 2 * Real.exp (-(1 / 2 : ℝ) * min 1 (2 - 1)) ∧
      (let hH := isHermitian_fieldHamiltonian nonVacuitySystem 1
       let E₀ := hH.eigenvalues₀ ⟨Fintype.card (Fin 2 → Bool) - 1, by decide⟩
       let E₁ := hH.eigenvalues₀ ⟨Fintype.card (Fin 2 → Bool) - 2, by decide⟩
       E₀ < E₁ ∧ 1 / 4 ≤ E₁ - E₀ ∧
         Module.finrank ℂ
           (Module.End.eigenspace (fieldHamiltonian nonVacuitySystem 1).toEuclideanLin (E₀ : ℂ)) =
           1) := by
  have hly := isLeeYang_nonVacuitySystem
  have hdec := norm_exactCorr_le_decay hly {0} (Finset.singleton_nonempty 0)
    zero_lt_one (by norm_num : (0 : ℝ) < 2) (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 0 2)
  have hgap := spectral_gap (n := 2) zero_lt_two hly zero_lt_one
  exact ⟨hly, hdec, hgap⟩

end NonVacuity

end Papers.arxiv_2607_10765
