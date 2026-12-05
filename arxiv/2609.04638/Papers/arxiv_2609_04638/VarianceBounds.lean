module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.PeligradBounds
public import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.MeasureTheory.Function.Floor

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Refined Upper and Lower Variance Bounds (`arXiv:2609.04638`, Lemmas 3.1 & 3.2)

This module formalizes Lemma 3.1 and Lemma 3.2 of Muneya Matsui,
*"Can we further improve the central limit theorem for stationary $\rho$-mixing sequences $?$"*,
`arXiv:2609.04638` (`v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section VarianceUpperBound

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      ((hf a (Finset.mem_cons_self a s)).trans (hfg a (Finset.mem_cons_self a s)))

/-- Lemma 3.1 (`\label{lemm:upper:bound}` in `arXiv:2609.04638`):
Given $\varepsilon_1 \in (0, 1)$, $\overline{c}_1 > 0$ from Peligrad's Lemma 2.1, and a
non-increasing positive sequence $q : \mathbb{N} \to (0, \infty)$ with
$\sum_{i=1}^\infty q^{1/2}(2^i) < \infty$, define $\overline{\ell}(m) = q(m)\overline{h}^{-1}(m)$
and $2_\dagger^i = [2^i \overline{\ell}(2^i)]$. Then there exists $\widetilde{c}_1 > 0$ such that
for all $n \ge 1$,
$\sigma_n^2 \le \widetilde{c}_1 n \mathbb{E}[X_0^2]
\exp\bigl(\sum_{i=1}^{[\log_2 n]} \rho(2_\dagger^i)\bigr)$. -/
theorem lemm_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (hover : ∀ n : ℕ, 1 ≤ n → sigma X μ n ^ 2 ≤ (n : ℝ) * overlineH X μ c₁ ε₁ n)
    {q : ℕ → ℝ} (hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n)
    (hq_anti : AntitoneOn q {n : ℕ | 1 ≤ n})
    (hq_sqrt_sum : Summable (fun i : ℕ ↦ Real.sqrt (q (2 ^ (i + 1))))) :
    ∃ c₁' : ℝ, 0 < c₁' ∧ ∀ n : ℕ, 1 ≤ n →
      sigma X μ n ^ 2 ≤
        c₁' * (n : ℝ) * (∫ ω, X 0 ω ^ 2 ∂μ) *
          Real.exp (∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
            rhoCoeff X μ (twoDagger (overlineEll q (overlineH X μ c₁ ε₁)) i)) := by
  let hOver : ℕ → ℝ := overlineH X μ c₁ ε₁
  let ellOver : ℕ → ℝ := overlineEll q hOver
  have hhOver_pos : ∀ m : ℕ, 0 < hOver m := fun m ↦ overlineH_pos hX hc₁ m
  have hhOver_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → hOver m ≤ hOver n :=
    fun _ _ hm hmn ↦ overlineH_mono hX hc₁ hε₁1 hm hmn
  have hell_pos : ∀ m : ℕ, 1 ≤ m → 0 < ellOver m := fun m hm ↦
    mul_pos (hq_pos m hm) (inv_pos.mpr (hhOver_pos m))
  have hell_anti : AntitoneOn ellOver {m : ℕ | 1 ≤ m} := fun m hm n hn hmn ↦ by
    dsimp only [ellOver]; rw [overlineEll_def, overlineEll_def]
    exact mul_le_mul (hq_anti hm hn hmn) (inv_anti₀ (hhOver_pos m) (hhOver_mono m n hm hmn))
      (inv_nonneg.mpr (hhOver_pos n).le) (hq_pos m hm).le
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_ell : ℕ := max (Nat.ceil (ellOver 1)) 1
  have hK_pos : 1 ≤ K_ell := le_max_right _ _
  have hell1_le : ellOver 1 ≤ (K_ell : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left (Nat.ceil (ellOver 1)) 1)
  let M_K : ℕ := Nat.ceil ((1 - ε₁) * log2 (K_ell : ℝ)) + 2
  let C_K : ℝ := Real.exp ((M_K : ℝ) / (1 - ε₁))
  have hC_K_pos : 0 < C_K := Real.exp_pos _
  have hhOver_mul : ∀ m : ℕ, 1 ≤ m → hOver (m * K_ell) ≤ C_K * hOver m := by
    intro m hm
    dsimp only [hOver, C_K]; rw [overlineH_def, overlineH_def]
    set u : ℕ := intPart ((1 - ε₁) * log2 (m : ℝ))
    set v : ℕ := intPart ((1 - ε₁) * log2 ((m * K_ell : ℕ) : ℝ))
    have hv_le : v ≤ u + M_K := by
      have hlog_mul : log2 ((m * K_ell : ℕ) : ℝ) = log2 (m : ℝ) + log2 (K_ell : ℝ) := by
        rw [log2_def, log2_def, log2_def, Real.logb, Real.logb, Real.logb, Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)), add_div]
      have h1 : ((1 - ε₁) * log2 ((m * K_ell : ℕ) : ℝ)) < ((u + M_K : ℕ) : ℝ) := by
        have hfl_u : (1 - ε₁) * log2 (m : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
        have hceil_K := Nat.le_ceil ((1 - ε₁) * log2 (K_ell : ℝ))
        rw [hlog_mul]; dsimp only [M_K]; push_cast; nlinarith
      have hfl_v : (v : ℝ) ≤ (1 - ε₁) * log2 ((m * K_ell : ℕ) : ℝ) := by
        have h1mk : 1 ≤ m * K_ell := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have := log2_nonneg (Nat.one_le_cast.mpr h1mk); exact Nat.floor_le (by positivity)
      have h2 : v < u + M_K := by exact_mod_cast (hfl_v.trans_lt h1)
      omega
    have hsub : Finset.Icc 1 v ⊆ Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + M_K) := fun i hi ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega
    have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) (u + M_K)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_le : ∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i) ≤
        (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) + (M_K : ℝ) := by
      have htail : ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) ≤ (M_K : ℝ) := by
        have hle1 : ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) ≤
            ∑ _i ∈ Finset.Icc (u + 1) (u + M_K), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ rhoCoeff_le_one X μ (2 ^ i)
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hle1
        have : ((u + M_K + 1 - (u + 1) : ℕ) : ℝ) ≤ (M_K : ℝ) :=
          by exact_mod_cast (by omega : u + M_K + 1 - (u + 1) ≤ M_K)
        linarith
      calc
        ∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)
            ≤ ∑ i ∈ Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
        _ = ∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i) +
              ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) := Finset.sum_union hdisj
        _ ≤ (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) + (M_K : ℝ) := by linarith
    have hdiv_le : (∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)) / (1 - ε₁) ≤
        (M_K : ℝ) / (1 - ε₁) + (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁) := by
      rw [← add_div, add_comm (M_K : ℝ)]; exact div_le_div_of_nonneg_right hsum_le h1m₁.le
    calc
      c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) *
          Real.exp ((∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)) / (1 - ε₁))
          ≤ c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * Real.exp ((M_K : ℝ) / (1 - ε₁) +
              (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁)) := by
            have := hX.expect_sq_pos.le; gcongr
      _ = Real.exp ((M_K : ℝ) / (1 - ε₁)) * (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) *
            Real.exp ((∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁))) := by
            rw [Real.exp_add]; ring
  have hsigma_gap : ∀ m : ℕ, 1 ≤ m →
      sigma X μ (intPart ((m : ℝ) * ellOver m)) ≤
        Real.sqrt C_K * Real.sqrt (m : ℝ) * Real.sqrt (q m) := by
    intro m hm
    set p : ℕ := intPart ((m : ℝ) * ellOver m)
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · rw [hp0, sigma_zero]
      have := (hq_pos m hm).le; positivity
    · have hp_le_real : (p : ℝ) ≤ (m : ℝ) * ellOver m :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (hell_pos m hm).le)
      have hp_le_mK : p ≤ m * K_ell := by
        have h1 : (p : ℝ) ≤ ((m * K_ell : ℕ) : ℝ) := by
          push_cast
          exact hp_le_real.trans
            (mul_le_mul_of_nonneg_left ((hell_anti (by simp) hm hm).trans hell1_le)
              (Nat.cast_nonneg m))
        exact_mod_cast h1
      have hsq_le : sigma X μ p ^ 2 ≤
          (Real.sqrt C_K * Real.sqrt (m : ℝ) * Real.sqrt (q m)) ^ 2 := by
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have hover_p := hover p hp_pos
        have hh_le : hOver p ≤ C_K * hOver m :=
          (hhOver_mono p (m * K_ell) hp_pos hp_le_mK).trans (hhOver_mul m hm)
        calc
          sigma X μ p ^ 2 ≤ (p : ℝ) * hOver p := hover_p
          _ ≤ ((m : ℝ) * ellOver m) * (C_K * hOver m) := by
                have := (hhOver_pos p).le; have := (hell_pos m hm).le; gcongr
          _ = C_K * (m : ℝ) * (q m * ((hOver m)⁻¹ * hOver m)) := by
                dsimp only [ellOver]; rw [overlineEll_def]; ring
          _ = C_K * (m : ℝ) * q m := by
                rw [inv_mul_cancel₀ (hhOver_pos m).ne', mul_one]
          _ = (Real.sqrt C_K * Real.sqrt (m : ℝ) * Real.sqrt (q m)) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hC_K_pos.le,
                  Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (hq_pos m hm).le]
      have h1 := (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (by have := (hq_pos m hm).le; positivity))
      rwa [Real.sqrt_sq (sigma_nonneg X μ p)] at h1
  let w : ℕ → ℝ := fun i ↦ (1 + rhoCoeff X μ (twoDagger ellOver i)) ^ (1 / 2 : ℝ)
  have hw_ge1 : ∀ i : ℕ, 1 ≤ w i := fun i ↦ by
    dsimp only [w]
    refine Real.one_le_rpow ?_ (by positivity)
    have := rhoCoeff_nonneg X μ (twoDagger ellOver i); linarith
  let P_w : ℕ → ℕ → ℝ := fun k r ↦ ∏ i ∈ Finset.Ico k r, w i
  have hPw_ge1 : ∀ k r : ℕ, 1 ≤ P_w k r := fun k r ↦
    finset_one_le_prod (Finset.Ico k r) fun i _ ↦ hw_ge1 i
  let u : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma X μ (2 ^ j)
  have hu_step : ∀ j : ℕ, u (j + 1) ≤
      w j * u j + Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ j)) := by
    intro j
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hstep := sigma_two_mul_step hX (2 ^ j) (twoDagger ellOver j)
    have hgap := hsigma_gap (2 ^ j) h2j_pos
    change sigma X μ (2 * 2 ^ j) ≤
      Real.sqrt (2 * (1 + rhoCoeff X μ (twoDagger ellOver j))) * sigma X μ (2 ^ j) +
        2 * sigma X μ (twoDagger ellOver j) at hstep
    rw [← pow_succ'] at hstep
    have hsqrt_split : Real.sqrt (2 * (1 + rhoCoeff X μ (twoDagger ellOver j))) =
        Real.sqrt 2 * w j := by
      dsimp only [w]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (1 + _)]
    have h2j_cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hscale : (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) / 2)) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have hinv2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hinv2_two : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 = Real.sqrt 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_mul_eq_div,
        div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    have hcancel_j : (2 : ℝ) ^ (-((j : ℝ) / 2)) * Real.sqrt ((2 ^ j : ℕ) : ℝ) = 1 := by
      rw [h2j_cast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      have hexp : -((j : ℝ) / 2) + (j : ℝ) * (1 / 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [twoDagger_def] at hstep
    push_cast at hgap
    have h2g : 2 * sigma X μ (intPart ((2 : ℝ) ^ j * ellOver (2 ^ j))) ≤
        2 * (Real.sqrt C_K * Real.sqrt ((2 : ℝ) ^ j) * Real.sqrt (q (2 ^ j))) :=
      mul_le_mul_of_nonneg_left hgap (by norm_num)
    dsimp only [u]
    calc
      (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) / 2)) * sigma X μ (2 ^ (j + 1))
          ≤ (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) / 2)) *
              (Real.sqrt 2 * w j * sigma X μ (2 ^ j) +
                2 * (Real.sqrt C_K * Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt (q (2 ^ j)))) := by
            rw [← hsqrt_split, twoDagger_def]; push_cast
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2) * w j *
            ((2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma X μ (2 ^ j)) +
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) * Real.sqrt C_K *
            ((2 : ℝ) ^ (-((j : ℝ) / 2)) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) *
            Real.sqrt (q (2 ^ j)) := by
            rw [hscale]; ring
      _ = w j * ((2 : ℝ) ^ (-((j : ℝ) / 2)) * sigma X μ (2 ^ j)) +
            Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ j)) := by
            rw [hinv2, hinv2_two, hcancel_j]; ring
  have hu_rec : ∀ d : ℕ,
      u (1 + d) ≤ P_w 1 (1 + d) *
        (u 1 + Real.sqrt 2 * Real.sqrt C_K *
          ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) := by
    intro d
    induction d with
    | zero => simp [P_w]
    | succ d ihd =>
      have hs := hu_step (1 + d)
      have hPw_s : P_w 1 (1 + (d + 1)) = P_w 1 (1 + d) * w (1 + d) := by
        dsimp only [P_w]
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right 1 d)]
      have hsum_s : ∑ i ∈ Finset.Ico 1 (1 + (d + 1)), Real.sqrt (q (2 ^ i)) =
          (∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) +
            Real.sqrt (q (2 ^ (1 + d))) := by
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right 1 d)]
      have h1_le_Pw : 1 ≤ P_w 1 (1 + (d + 1)) := hPw_ge1 1 (1 + (d + 1))
      have hw_nn : 0 ≤ w (1 + d) := le_trans zero_le_one (hw_ge1 (1 + d))
      have h1 := mul_le_mul_of_nonneg_left ihd hw_nn
      have hq_nn : 0 ≤ Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ (1 + d))) := by positivity
      calc
        u (1 + (d + 1)) = u ((1 + d) + 1) := by ring_nf
        _ ≤ w (1 + d) * u (1 + d) + Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ (1 + d))) := hs
        _ ≤ w (1 + d) * (P_w 1 (1 + d) *
              (u 1 + Real.sqrt 2 * Real.sqrt C_K *
                ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i)))) +
              Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ (1 + d))) := by linarith
        _ = P_w 1 (1 + (d + 1)) *
              (u 1 + Real.sqrt 2 * Real.sqrt C_K *
                ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) +
              Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ (1 + d))) := by
              rw [hPw_s]; ring
        _ ≤ P_w 1 (1 + (d + 1)) *
              (u 1 + Real.sqrt 2 * Real.sqrt C_K *
                ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) +
              P_w 1 (1 + (d + 1)) *
                (Real.sqrt 2 * Real.sqrt C_K * Real.sqrt (q (2 ^ (1 + d)))) := by
              linarith [le_mul_of_one_le_left hq_nn h1_le_Pw]
        _ = P_w 1 (1 + (d + 1)) *
              (u 1 + Real.sqrt 2 * Real.sqrt C_K *
                ∑ i ∈ Finset.Ico 1 (1 + (d + 1)), Real.sqrt (q (2 ^ i))) := by
              rw [hsum_s]; ring
  have hu1_le : u 1 ≤ Real.sqrt 2 * sigma X μ 1 := by
    dsimp only [u]
    have hsig2 : sigma X μ 2 ≤ 2 * sigma X μ 1 := by
      have hadd := partialSumStd_add_le hX.measurable hX.stationary hX.memLp_two 1 1
      rw [sigma_def, sigma_def]; linarith
    have hinv2_two : (2 : ℝ) ^ (-((1 : ℕ) / 2 : ℝ)) * 2 = Real.sqrt 2 := by
      push_cast
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_mul_eq_div,
        div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    calc
      (2 : ℝ) ^ (-((1 : ℕ) / 2 : ℝ)) * sigma X μ 2
          ≤ ((2 : ℝ) ^ (-((1 : ℕ) / 2 : ℝ)) * 2) * sigma X μ 1 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsig2 (by positivity)
      _ = Real.sqrt 2 * sigma X μ 1 := by rw [hinv2_two]
  have hsum_q_le : ∀ r : ℕ,
      ∑ i ∈ Finset.Ico 1 r, Real.sqrt (q (2 ^ i)) ≤ ∑' j : ℕ, Real.sqrt (q (2 ^ (j + 1))) := by
    intro r
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
    · have hmap : ∑ i ∈ Finset.Ico 1 r, Real.sqrt (q (2 ^ i)) =
          ∑ j ∈ Finset.range (r - 1), Real.sqrt (q (2 ^ (j + 1))) :=
        Finset.sum_bij (fun i _ ↦ i - 1)
          (fun i hi ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hi; omega))
          (fun _ hi₁ _ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr
            ⟨by omega, by simp only [Finset.mem_range] at hj; omega⟩, by omega⟩)
          (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; congr 3; omega)
      rw [hmap]
      exact hq_sqrt_sum.sum_le_tsum (Finset.range (r - 1)) fun _ _ ↦ Real.sqrt_nonneg _
  let C_sq_q : ℝ := ∑' j : ℕ, Real.sqrt (q (2 ^ (j + 1)))
  have hC_sq_q_nn : 0 ≤ C_sq_q := tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
  let C_u : ℝ := Real.sqrt 2 + Real.sqrt 2 * Real.sqrt C_K * C_sq_q / sigma X μ 1
  have hC_u_pos : 0 < C_u := by have := hX.sigma_pos le_rfl; dsimp only [C_u]; positivity
  have hPw_exp : ∀ r : ℕ,
      P_w 1 r ≤ Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (r - 1),
        rhoCoeff X μ (twoDagger ellOver i)) := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [P_w]
    · have hIco_eq : Finset.Ico 1 r = Finset.Icc 1 (r - 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      dsimp only [P_w]; rw [hIco_eq]
      calc
        ∏ i ∈ Finset.Icc 1 (r - 1), w i
            ≤ ∏ i ∈ Finset.Icc 1 (r - 1),
                Real.exp ((1 / 2) * rhoCoeff X μ (twoDagger ellOver i)) :=
              finset_prod_le_prod (Finset.Icc 1 (r - 1))
                (fun i _ ↦ le_trans zero_le_one (hw_ge1 i)) fun i _ ↦ by
                have h1 : 1 + rhoCoeff X μ (twoDagger ellOver i) ≤
                    Real.exp (rhoCoeff X μ (twoDagger ellOver i)) :=
                  (Real.add_one_le_exp _).trans_eq' (add_comm _ _)
                exact (Real.rpow_le_rpow
                  (by have := rhoCoeff_nonneg X μ (twoDagger ellOver i); linarith)
                  h1 (by positivity)).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
        _ = Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (r - 1),
              rhoCoeff X μ (twoDagger ellOver i)) := by rw [← Real.exp_sum, Finset.mul_sum]
  have hdyad_sigma : ∀ j : ℕ,
      sigma X μ (2 ^ j) ≤ C_u * (2 : ℝ) ^ ((j : ℝ) / 2) *
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i)) *
        sigma X μ 1 := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero,
        Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, mul_zero,
        Real.exp_zero, mul_one]
      have h1_le_Cu : 1 ≤ C_u := by
        have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        have := hX.sigma_pos le_rfl; dsimp only [C_u]
        linarith [show 0 ≤ Real.sqrt 2 * Real.sqrt C_K * C_sq_q / sigma X μ 1 by positivity]
      exact le_mul_of_one_le_left (sigma_nonneg X μ 1) h1_le_Cu
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hj0)
      have hrec := hu_rec d
      have hsub_sum : ∑ i ∈ Finset.Icc 1 (1 + d - 1), rhoCoeff X μ (twoDagger ellOver i) ≤
          ∑ i ∈ Finset.Icc 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun _ _ _ ↦ rhoCoeff_nonneg X μ _
      have hPw_le : P_w 1 (1 + d) ≤
          Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d), rhoCoeff X μ (twoDagger ellOver i)) :=
        (hPw_exp (1 + d)).trans (Real.exp_le_exp.mpr (by linarith))
      have hbr_le : u 1 + Real.sqrt 2 * Real.sqrt C_K *
          ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i)) ≤ C_u * sigma X μ 1 := by
        have hsq := hsum_q_le (1 + d)
        have hsig1 := hX.sigma_pos le_rfl
        have h1 : u 1 + Real.sqrt 2 * Real.sqrt C_K *
            ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i)) ≤
            Real.sqrt 2 * sigma X μ 1 + Real.sqrt 2 * Real.sqrt C_K * C_sq_q := by
          gcongr
        refine h1.trans_eq ?_
        dsimp only [C_u]; field_simp [hsig1.ne']
      have hu_bound : u (1 + d) ≤
          C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d),
            rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1 := by
        have hnn1 : 0 ≤ P_w 1 (1 + d) := le_trans zero_le_one (hPw_ge1 1 (1 + d))
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i)) :=
          Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have hnn2 : 0 ≤ u 1 + Real.sqrt 2 * Real.sqrt C_K *
            ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i)) := by
          have := sigma_nonneg X μ (2 ^ 1); dsimp only [u]; positivity
        calc
          u (1 + d) ≤ P_w 1 (1 + d) * (u 1 + Real.sqrt 2 * Real.sqrt C_K *
                ∑ i ∈ Finset.Ico 1 (1 + d), Real.sqrt (q (2 ^ i))) := hrec
          _ ≤ Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d),
                rhoCoeff X μ (twoDagger ellOver i)) * (C_u * sigma X μ 1) := by gcongr
          _ = C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d),
                rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1 := by ring
      have hcancel : (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (-(((1 + d : ℕ) : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc
        sigma X μ (2 ^ (1 + d))
            = (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) * u (1 + d) := by
                dsimp only [u]; rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) *
              (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d),
                rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1) := by gcongr
        _ = C_u * (2 : ℝ) ^ (((1 + d : ℕ) : ℝ) / 2) *
              Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 (1 + d),
                rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1 := by ring
  -- Extend from 2 ^ j to general n ≥ 1
  let s2 : ℝ := Real.sqrt 2
  have hs2_gt1 : 1 < s2 := by
    dsimp only [s2]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  let C_geom : ℝ := s2 / (s2 - 1)
  have hC_geom_pos : 0 < C_geom := div_pos (by linarith) (by linarith)
  let c₁' : ℝ := (C_u * C_geom) ^ 2
  refine ⟨c₁', by positivity, fun n hn ↦ ?_⟩
  set r : ℕ := intPart (log2 (n : ℝ))
  have hbin := sigma_le_sum_dyadic hX r n (lt_two_pow_intPart_log2_succ hn)
  have hsum_s2 : ∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ ((j : ℝ) / 2) ≤
      C_geom * (2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hrew : ∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) / 2) = s2 ^ j := fun j ↦ by
      dsimp only [s2]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    simp_rw [hrew]
    rw [geom_sum_eq hs2_gt1.ne']
    have hden_pos : 0 < s2 - 1 := by linarith
    have hs2_r : s2 ^ (r + 1) = s2 * (2 : ℝ) ^ ((r : ℝ) / 2) := by
      rw [pow_succ', hrew]
    rw [hs2_r]
    have h1 : (s2 * (2 : ℝ) ^ ((r : ℝ) / 2) - 1) / (s2 - 1) ≤
        (s2 * (2 : ℝ) ^ ((r : ℝ) / 2)) / (s2 - 1) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    refine h1.trans_eq ?_
    rw [← hrew r]
    dsimp only [C_geom]; ring
  have h2r_le_n : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ Real.sqrt (n : ℝ) := by
    have h2r_nat : ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_pow_intPart_log2_le hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h2r_nat
    calc
      (2 : ℝ) ^ ((r : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ (r : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h2r_nat
  have hsig_n : sigma X μ n ≤
      C_u * C_geom * Real.sqrt (n : ℝ) *
        Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) *
        sigma X μ 1 := by
    have hpoint : ∀ j ∈ Finset.range (r + 1),
        sigma X μ (2 ^ j) ≤
          (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
            rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := hdyad_sigma j
      have hsub : ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i) ≤
          ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjr)
          fun _ _ _ ↦ rhoCoeff_nonneg X μ _
      have hexp_le : Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j,
          rhoCoeff X μ (twoDagger ellOver i)) ≤
          Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsig1_nn : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
      calc
        sigma X μ (2 ^ j) ≤ C_u * (2 : ℝ) ^ ((j : ℝ) / 2) *
              Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 j, rhoCoeff X μ (twoDagger ellOver i)) *
              sigma X μ 1 := hd
        _ ≤ C_u * (2 : ℝ) ^ ((j : ℝ) / 2) *
              Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) *
              sigma X μ 1 := by gcongr
        _ = (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
              rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
              ring
    have hnn_pref : 0 ≤ C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
        rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1 := by
      have := sigma_nonneg X μ 1; positivity
    calc
      sigma X μ n ≤ ∑ j ∈ Finset.range (r + 1), sigma X μ (2 ^ j) := hbin
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
              rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
            Finset.sum_le_sum hpoint
      _ = (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
            rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1) *
            ∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ ((j : ℝ) / 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_u * Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r,
            rhoCoeff X μ (twoDagger ellOver i)) * sigma X μ 1) *
            (C_geom * Real.sqrt (n : ℝ)) := by
            gcongr; exact hsum_s2.trans (mul_le_mul_of_nonneg_left h2r_le_n hC_geom_pos.le)
      _ = C_u * C_geom * Real.sqrt (n : ℝ) *
            Real.exp ((1 / 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) *
            sigma X μ 1 := by ring
  have hsq := pow_le_pow_left₀ (sigma_nonneg X μ n) hsig_n 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    ← hX.expect_sq_eq_sq_sigma_one, sq (Real.exp _), ← Real.exp_add]
  dsimp only [c₁', ellOver, hOver, r]
  rw [mul_right_comm _ (Real.exp _) (∫ ω, X 0 ω ^ 2 ∂μ)]
  congr 1
  · ring
  · congr 1; ring

end VarianceUpperBound

section VarianceLowerBound

/-- Slow variation of Peligrad's lower factor $x \mapsto \underline{h}(\lfloor x \rfloor)$
under `IbragimovCondition X μ`. -/
lemma underlineH_isSlowlyVarying {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁ : ε₁ < 1) (hε₂ : ε₂ < 1) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ underlineH X μ c₂ ε₁ ε₂ ⌊x⌋₊) := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isSlowlyVarying_iff]
  refine ⟨Eventually.of_forall fun x ↦ underlineH_pos X μ hc₂ ⌊x⌋₊, fun a ha ↦ ?_⟩
  let S_u : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (m : ℝ))), rhoCoeff X μ (2 ^ i)
  have hratio : ∀ x : ℝ,
      underlineH X μ c₂ ε₁ ε₂ ⌊a * x⌋₊ / underlineH X μ c₂ ε₁ ε₂ ⌊x⌋₊ =
        Real.exp (-((S_u ⌊a * x⌋₊ - S_u ⌊x⌋₊) / (1 - ε₂))) := by
    intro x
    rw [underlineH_def, underlineH_def]
    dsimp only [S_u]
    rw [mul_div_mul_left _ _ hc₂.ne', ← Real.exp_sub]
    congr 1; ring
  simp_rw [hratio]
  suffices hdiff : Tendsto (fun x : ℝ ↦ S_u ⌊a * x⌋₊ - S_u ⌊x⌋₊) atTop (𝓝 0) by
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-(t / (1 - ε₂))) := by fun_prop
    refine (hcont.tendsto 0).comp hdiff |>.trans_eq ?_; simp
  let M : ℕ := Nat.ceil ((1 - ε₁) * (|log2 a| + 1)) + 2
  have hM_pos : 0 < (M : ℝ) := by dsimp only [M]; positivity
  have hfl_diff : ∀ x : ℝ, max 2 (2 / a) ≤ x →
      (intPart ((1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ)) : ℤ) -
        (intPart ((1 - ε₁) * log2 (⌊x⌋₊ : ℝ)) : ℤ) ≤ (M : ℤ) ∧
      (intPart ((1 - ε₁) * log2 (⌊x⌋₊ : ℝ)) : ℤ) -
        (intPart ((1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ)) : ℤ) ≤ (M : ℤ) := by
    intro x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hax2 : 2 ≤ a * x := ((div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)).trans_eq
      (mul_comm x a)
    have hx_pos : 0 < x := by linarith
    have hax_pos : 0 < a * x := by linarith
    have hfl_x_gt : x / 2 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hfl_x_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hfl_ax_gt : (a * x) / 2 < (⌊a * x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (a * x)]
    have hfl_ax_le : (⌊a * x⌋₊ : ℝ) ≤ a * x := Nat.floor_le hax_pos.le
    have hlog_x_lo : log2 x - 1 ≤ log2 (⌊x⌋₊ : ℝ) := by
      have h1 := log2_mono (by positivity) hfl_x_gt.le
      simp only [log2_def, Real.logb] at h1 ⊢
      rw [Real.log_div hx_pos.ne' (by norm_num), sub_div, div_self hlog2_pos.ne'] at h1; linarith
    have hlog_x_hi : log2 (⌊x⌋₊ : ℝ) ≤ log2 x := log2_mono (by linarith) hfl_x_le
    have hlog_ax_lo : log2 a + log2 x - 1 ≤ log2 (⌊a * x⌋₊ : ℝ) := by
      have h1 := log2_mono (by positivity) hfl_ax_gt.le
      simp only [log2_def, Real.logb] at h1 ⊢
      rw [Real.log_div hax_pos.ne' (by norm_num), Real.log_mul ha.ne' hx_pos.ne',
        sub_div, add_div, div_self hlog2_pos.ne'] at h1; linarith
    have hlog_ax_hi : log2 (⌊a * x⌋₊ : ℝ) ≤ log2 a + log2 x := by
      have h1 := log2_mono (by linarith) hfl_ax_le
      simp only [log2_def, Real.logb] at h1 ⊢
      rw [Real.log_mul ha.ne' hx_pos.ne', add_div] at h1; linarith
    have habs_log : |log2 (⌊a * x⌋₊ : ℝ) - log2 (⌊x⌋₊ : ℝ)| ≤ |log2 a| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le (log2 a)], by linarith [le_abs_self (log2 a)]⟩
    have habs_prod : |(1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ) - (1 - ε₁) * log2 (⌊x⌋₊ : ℝ)| ≤
        (M : ℝ) - 1 := by
      have h1 : |(1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ) - (1 - ε₁) * log2 (⌊x⌋₊ : ℝ)| =
          (1 - ε₁) * |log2 (⌊a * x⌋₊ : ℝ) - log2 (⌊x⌋₊ : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos h1m₁]
      have hceil := Nat.le_ceil ((1 - ε₁) * (|log2 a| + 1))
      dsimp only [M]; push_cast; nlinarith
    have hnn_x : 0 ≤ (1 - ε₁) * log2 (⌊x⌋₊ : ℝ) := mul_nonneg h1m₁.le (log2_nonneg (by linarith))
    have hnn_ax : 0 ≤ (1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ) :=
      mul_nonneg h1m₁.le (log2_nonneg (by linarith))
    rw [abs_le] at habs_prod
    have hfl1 : (intPart ((1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ)) : ℝ) -
        (intPart ((1 - ε₁) * log2 (⌊x⌋₊ : ℝ)) : ℝ) < (M : ℝ) := by
      rw [intPart_def, intPart_def]
      linarith [Nat.floor_le hnn_ax, Nat.lt_floor_add_one ((1 - ε₁) * log2 (⌊x⌋₊ : ℝ))]
    have hfl2 : (intPart ((1 - ε₁) * log2 (⌊x⌋₊ : ℝ)) : ℝ) -
        (intPart ((1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ)) : ℝ) < (M : ℝ) := by
      rw [intPart_def, intPart_def]
      linarith [Nat.floor_le hnn_x, Nat.lt_floor_add_one ((1 - ε₁) * log2 (⌊a * x⌋₊ : ℝ))]
    exact ⟨by exact_mod_cast hfl1.le, by exact_mod_cast hfl2.le⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 (η / (2 * (M : ℝ))) (by positivity))
  let B_x : ℝ := (2 : ℝ) ^ (((I₀ + 2 : ℕ) : ℝ) / (1 - ε₁)) + 2
  let X₀ : ℝ := max (max 2 (2 / a)) (max B_x (B_x / a))
  refine ⟨X₀, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  obtain ⟨hd1, hd2⟩ := hfl_diff x ((le_max_left _ _).trans hx)
  have hidx_ge : ∀ y : ℝ, B_x ≤ y → I₀ ≤ intPart ((1 - ε₁) * log2 (⌊y⌋₊ : ℝ)) := by
    intro y hy
    have hy2 : 2 ≤ y := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (((I₀ + 2 : ℕ) : ℝ) / (1 - ε₁)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      dsimp only [B_x] at hy; linarith
    have hpow_le : (2 : ℝ) ^ (((I₀ + 2 : ℕ) : ℝ) / (1 - ε₁)) ≤ (⌊y⌋₊ : ℝ) := by
      dsimp only [B_x] at hy; linarith [Nat.lt_floor_add_one y]
    have hlog_ge : ((I₀ + 2 : ℕ) : ℝ) / (1 - ε₁) ≤ log2 (⌊y⌋₊ : ℝ) := by
      have h1 := Real.log_le_log (by positivity :
        (0 : ℝ) < (2 : ℝ) ^ (((I₀ + 2 : ℕ) : ℝ) / (1 - ε₁))) hpow_le
      rw [Real.log_rpow (by norm_num)] at h1
      rw [log2_def, Real.logb]; exact (le_div_iff₀ hlog2_pos).mpr h1
    have hprod_ge := (div_le_iff₀' h1m₁).mp hlog_ge
    have hlt : (I₀ : ℝ) < (intPart ((1 - ε₁) * log2 (⌊y⌋₊ : ℝ)) : ℝ) + 1 := by
      push_cast at hprod_ge; rw [intPart_def]
      linarith [Nat.lt_floor_add_one ((1 - ε₁) * log2 (⌊y⌋₊ : ℝ))]
    have hnat : I₀ < intPart ((1 - ε₁) * log2 (⌊y⌋₊ : ℝ)) + 1 := by exact_mod_cast hlt
    omega
  have hi_x := hidx_ge x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hi_ax := hidx_ge (a * x) (((div_le_iff₀ ha).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans hx)).trans_eq (mul_comm x a))
  let S_idx : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, rhoCoeff X μ (2 ^ i)
  have hdiff_bound : ∀ u v : ℕ, I₀ ≤ u → (v : ℤ) - (u : ℤ) ≤ (M : ℤ) →
      S_idx v - S_idx u ≤ (M : ℝ) * (η / (2 * (M : ℝ))) := by
    intro u v hu hvu
    rcases le_or_gt v u with hle | hlt
    · dsimp only [S_idx]
      have hsub : ∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i) ≤
          ∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle)
          (fun _ _ _ ↦ rhoCoeff_nonneg X μ _)
      exact (sub_nonpos.mpr hsub).trans (by positivity)
    · have hsplit : Finset.Icc 1 v = Finset.Icc 1 u ∪ Finset.Ioc u v := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Ioc u v) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      dsimp only [S_idx]; rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      have hle_ioc : ∑ k ∈ Finset.Ioc u v, rhoCoeff X μ (2 ^ k) ≤
          ∑ _k ∈ Finset.Ioc u v, (η / (2 * (M : ℝ))) :=
        Finset.sum_le_sum fun k hk ↦ (hI₀ (2 ^ k)
          ((hu.trans (le_of_lt (Finset.mem_Ioc.mp hk).1)).trans Nat.lt_two_pow_self.le)).le
      simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hle_ioc
      have hcard : ((v - u : ℕ) : ℝ) ≤ (M : ℝ) := by
        have : (v : ℤ) - (u : ℤ) ≤ (M : ℤ) := hvu
        exact_mod_cast (by omega : v - u ≤ M)
      exact hle_ioc.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hb1 : S_u ⌊a * x⌋₊ - S_u ⌊x⌋₊ ≤ (M : ℝ) * (η / (2 * (M : ℝ))) := hdiff_bound _ _ hi_x hd1
  have hb2 : S_u ⌊x⌋₊ - S_u ⌊a * x⌋₊ ≤ (M : ℝ) * (η / (2 * (M : ℝ))) := hdiff_bound _ _ hi_ax hd2
  have hM_cancel : (M : ℝ) * (η / (2 * (M : ℝ))) = η / 2 := by field_simp [hM_pos.ne']
  rw [hM_cancel] at hb1 hb2
  exact ⟨by linarith, by linarith⟩

/-- Lemma 3.2 (`\label{lem:lower:bound}` in `arXiv:2609.04638`):
Given $0 < \varepsilon_1 < \varepsilon_2 < 1$, $\overline{c}_1, \overline{c}_2 > 0$ from
Peligrad's Lemma 2.1, a non-increasing slowly varying sequence $q_0 : \mathbb{N} \to (0, \infty)$
with $\sum_{i=1}^\infty q_0^{1/2}(2^i) < \infty$, and $k_0 \in \mathbb{N}$ such that
$\rho(2_*^k) < 1$ for all $k \ge k_0$ where $\underline{\ell}(m) = \underline{h}^4(m) q_0(m)$
and $2_*^i = [2^i \underline{\ell}(2^i)]$, there exists $\widetilde{c}_2 > 0$ such that for all
$n \ge 2^{k_0}$,
$\sigma_n^2 \ge \widetilde{c}_2 n
\exp\bigl(\sum_{i=k_0}^{[\log_2 n]} \log(1 - \rho(2_*^i))\bigr)$. -/
theorem lem_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ c₂ ε₁ ε₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε₁0 : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂1 : ε₂ < 1)
    (hover : ∀ n : ℕ, 1 ≤ n → sigma X μ n ^ 2 ≤ (n : ℝ) * overlineH X μ c₁ ε₁ n)
    (hunder : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * underlineH X μ c₂ ε₁ ε₂ n ≤ sigma X μ n ^ 2)
    {q₀ : ℕ → ℝ} (hq₀_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₀ n)
    (hq₀_anti : AntitoneOn q₀ {n : ℕ | 1 ≤ n})
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    (hq₀_sqrt_sum : Summable (fun i : ℕ ↦ Real.sqrt (q₀ (2 ^ (i + 1)))))
    {k₀ : ℕ}
    (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k) < 1) :
    ∃ c₂' : ℝ, 0 < c₂' ∧ ∀ n : ℕ, 2 ^ k₀ ≤ n →
      c₂' * (n : ℝ) *
        Real.exp (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
          Real.log (1 - rhoCoeff X μ
            (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) i))) ≤
        sigma X μ n ^ 2 := by
  let hUnder : ℕ → ℝ := underlineH X μ c₂ ε₁ ε₂
  let ellUnder : ℕ → ℝ := underlineEll q₀ hUnder
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  -- Easy branch: if ∑ rho(2^i) < ∞, then underlineH is bounded below by a positive constant
  by_cases hsum_rho : Summable (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i))
  · let S_tot : ℝ := ∑' i : ℕ, rhoCoeff X μ (2 ^ i)
    have hS_nn : 0 ≤ S_tot := tsum_nonneg fun i ↦ rhoCoeff_nonneg X μ (2 ^ i)
    let c₂' : ℝ := c₂ * Real.exp (-(S_tot / (1 - ε₂)))
    refine ⟨c₂', by positivity, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (Nat.one_le_pow k₀ 2 (by norm_num)).trans hn
    have hlog_nonpos : ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ Real.log_nonpos ?_ ?_
      · linarith [hrho_lt1 i (Finset.mem_Icc.mp hi).1]
      · linarith [rhoCoeff_nonneg X μ (twoStar ellUnder i)]
    have hexp_le1 : Real.exp (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤ 1 :=
      Real.exp_le_one_iff.mpr hlog_nonpos
    have hsum_le_tot : (∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))),
        rhoCoeff X μ (2 ^ i)) ≤ S_tot :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun (i : ℕ) hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega))
        (fun _ _ _ ↦ rhoCoeff_nonneg X μ _)).trans
        (hsum_rho.sum_le_tsum (Finset.range (intPart ((1 - ε₁) * log2 (n : ℝ)) + 1))
          fun _ _ ↦ rhoCoeff_nonneg X μ _)
    have hc₂'_le : c₂' ≤ hUnder n := by
      dsimp only [c₂', hUnder]; rw [underlineH_def]
      have hdiv := div_le_div_of_nonneg_right hsum_le_tot h1m₂.le
      gcongr
    calc
      c₂' * (n : ℝ) *
          Real.exp (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
            Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
          ≤ c₂' * (n : ℝ) * 1 := by gcongr
      _ ≤ (n : ℝ) * hUnder n := by linarith [mul_le_mul_of_nonneg_left hc₂'_le (Nat.cast_nonneg n)]
      _ ≤ sigma X μ n ^ 2 := hunder n hn1
  -- Main branch: ∑ rho(2^i) = ∞
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ hUnder ⌊x⌋₊) :=
    underlineH_isSlowlyVarying hX hc₂ (hε₁₂.trans hε₂1) hε₂1
  have hell_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ ellUnder ⌊x⌋₊) := by
    have h4 : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ (hUnder ⌊x⌋₊) ^ 4) := by
      simpa [Real.rpow_natCast] using hu_sv.rpow_const 4
    simpa [ellUnder, underlineEll_def] using h4.mul hq₀_sv
  have hell_meas : Measurable (fun x : ℝ ↦ ellUnder ⌊x⌋₊) :=
    Measurable.comp (g := ellUnder) measurable_from_nat Nat.measurable_floor
  have h2i_top : Tendsto (fun i : ℕ ↦ ((2 ^ i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun i hi ↦ hi.trans Nat.lt_two_pow_self.le⟩)
  -- Slow variation implies 2^i * ellUnder(2^i) → ∞ and ellUnder(2^i) ≥ 2^{-ε₁ i} eventually
  have hstar_top : Tendsto (fun i : ℕ ↦ twoStar ellUnder i) atTop atTop := by
    have hdom := (hell_sv.tendsto_rpow_mul_atTop hell_meas zero_lt_one).comp h2i_top
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdom.eventually_ge_atTop ((b : ℝ) + 1))
    refine ⟨N, fun i hi ↦ ?_⟩
    have h1 := hN i hi; dsimp only [Function.comp_apply] at h1
    rw [Nat.floor_natCast, Real.rpow_one] at h1; push_cast at h1
    have h2 : (b : ℝ) < (twoStar ellUnder i : ℝ) := by
      rw [twoStar_def, intPart_def]
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ i * ellUnder (2 ^ i))]
    exact (by exact_mod_cast h2 : b < twoStar ellUnder i).le
  have hell_pow_top :
      Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (ε₁ * (i : ℝ)) * ellUnder (2 ^ i)) atTop atTop :=
    ((hell_sv.tendsto_rpow_mul_atTop hell_meas hε₁0).comp h2i_top).congr fun i ↦ by
      dsimp only [Function.comp_apply]
      rw [Nat.floor_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
  let β' : ℝ := (ε₂ - ε₁) / (1 - ε₁)
  have hβ'0 : 0 < β' := div_pos (by linarith) h1m₁
  have h1mβ' : 1 - β' = (1 - ε₂) / (1 - ε₁) := by dsimp only [β']; field_simp [h1m₁.ne']; ring
  have h1mβ'_pos : 0 < 1 - β' := by rw [h1mβ']; exact div_pos h1m₂ h1m₁
  have hβ'1 : β' < 1 := by linarith
  have hexp_x₀ : ∀ x : ℝ, 0 ≤ x → x ≤ β' → Real.exp (-x / (1 - β')) ≤ 1 - x := by
    intro x hx0 hxβ
    have hinv_le : (1 - x)⁻¹ ≤ 1 + x / (1 - β') := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hdiv_ge : x ≤ (x / (1 - β')) * (1 - x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mβ'_pos]
        exact mul_le_mul_of_nonneg_left (by linarith) hx0
      linarith [show (1 + x / (1 - β')) * (1 - x) = (1 - x) + (x / (1 - β')) * (1 - x) by ring]
    rw [neg_div, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by linarith)
      (hinv_le.trans ((Real.add_one_le_exp _).trans_eq' (add_comm _ _)))
  obtain ⟨K_β, hK_β⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 (min β' (1 / 2)) (by positivity))
  obtain ⟨N_star, hN_star⟩ := eventually_atTop.mp (hstar_top.eventually_ge_atTop (max K_β 1))
  obtain ⟨N_ell, hN_ell⟩ := eventually_atTop.mp (hell_pow_top.eventually_ge_atTop 1)
  let k₁ : ℕ := max (max k₀ (max N_star N_ell)) (Nat.ceil (1 / (1 - ε₁)) + 2)
  have hk₀_le_k₁ : k₀ ≤ k₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hk₁_fl : 1 ≤ intPart ((1 - ε₁) * (k₁ : ℝ)) := by
    have h1 : 1 ≤ (1 - ε₁) * (k₁ : ℝ) := (div_le_iff₀' h1m₁).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 2).trans (le_max_right _ _)))
    have h3 : 1 < intPart ((1 - ε₁) * (k₁ : ℝ)) + 1 :=
      by exact_mod_cast h1.trans_lt (Nat.lt_floor_add_one _)
    omega
  have hstar_ge_1 : ∀ j : ℕ, k₁ ≤ j → 1 ≤ twoStar ellUnder j := fun j hj ↦
    (le_max_right K_β 1).trans (hN_star j (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans hj)))
  have hrho_star_β : ∀ j : ℕ, k₁ ≤ j → rhoCoeff X μ (twoStar ellUnder j) ≤ β' := fun j hj ↦
    ((hK_β _ ((le_max_left K_β 1).trans (hN_star j (((le_max_left _ _).trans
      (le_max_right _ _)).trans ((le_max_left _ _).trans hj))))).le).trans (min_le_left _ _)
  have hstar_ge_dyad : ∀ j : ℕ, k₁ ≤ j →
      2 ^ intPart ((1 - ε₁) * (j : ℝ)) ≤ twoStar ellUnder j := by
    intro j hj
    have h1 := hN_ell j (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans hj))
    have hell_ge : (2 : ℝ) ^ (-(ε₁ * (j : ℝ))) ≤ ellUnder (2 ^ j) := by
      rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]; rwa [mul_comm]
    have hprod_ge : (2 : ℝ) ^ ((1 - ε₁) * (j : ℝ)) ≤ (2 : ℝ) ^ (j : ℝ) * ellUnder (2 ^ j) := by
      rw [show (1 - ε₁) * (j : ℝ) = (j : ℝ) + -(ε₁ * (j : ℝ)) by ring, Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left hell_ge (by positivity)
    have h2fl_le : ((2 ^ intPart ((1 - ε₁) * (j : ℝ)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((1 - ε₁) * (j : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have h2fl_lt : ((2 ^ intPart ((1 - ε₁) * (j : ℝ)) : ℕ) : ℝ) <
        (twoStar ellUnder j : ℝ) + 1 := by
      rw [Real.rpow_natCast] at hprod_ge; rw [intPart_def] at h2fl_le
      simp only [twoStar_def, intPart_def]
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ j * ellUnder (2 ^ j))]
    have hnat : 2 ^ intPart ((1 - ε₁) * (j : ℝ)) < twoStar ellUnder j + 1 :=
      by exact_mod_cast h2fl_lt
    omega
  -- Monotonicity of hUnder and ellUnder
  have hhUnder_pos : ∀ m : ℕ, 0 < hUnder m := fun m ↦ underlineH_pos X μ hc₂ m
  have hhUnder_anti : ∀ m n : ℕ, 1 ≤ m → m ≤ n → hUnder n ≤ hUnder m :=
    fun _ _ hm hmn ↦ underlineH_anti X μ hc₂ (hε₁₂.trans hε₂1) hε₂1 hm hmn
  have hell_pos : ∀ m : ℕ, 1 ≤ m → 0 < ellUnder m := fun m hm ↦ by
    dsimp only [ellUnder]; rw [underlineEll_def]
    exact mul_pos (pow_pos (hhUnder_pos m) 4) (hq₀_pos m hm)
  have hell_anti : AntitoneOn ellUnder {m : ℕ | 1 ≤ m} := by
    intro m hm n hn hmn
    dsimp only [ellUnder]; rw [underlineEll_def, underlineEll_def]
    exact mul_le_mul (pow_le_pow_left₀ (hhUnder_pos n).le (hhUnder_anti m n hm hmn) 4)
      (hq₀_anti hm hn hmn) (hq₀_pos n hn).le (pow_nonneg (hhUnder_pos m).le 4)
  -- Upper bound on sigma (twoStar ellUnder m) for m ≥ k₁
  let K_ell : ℕ := max (Nat.ceil (ellUnder 1)) 1
  have hK_pos : 1 ≤ K_ell := le_max_right _ _
  have hell1_le : ellUnder 1 ≤ (K_ell : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left (Nat.ceil (ellUnder 1)) 1)
  let M_K : ℕ := Nat.ceil ((1 - ε₁) * log2 (K_ell : ℝ)) + 2
  let C_K : ℝ := Real.exp ((M_K : ℝ) / (1 - ε₁))
  have hC_K_pos : 0 < C_K := Real.exp_pos _
  have hhOver_mul : ∀ m : ℕ, 1 ≤ m →
      overlineH X μ c₁ ε₁ (m * K_ell) ≤ C_K * overlineH X μ c₁ ε₁ m := by
    intro m hm
    dsimp only [C_K]; rw [overlineH_def, overlineH_def]
    set u : ℕ := intPart ((1 - ε₁) * log2 (m : ℝ))
    set v : ℕ := intPart ((1 - ε₁) * log2 ((m * K_ell : ℕ) : ℝ))
    have hv_le : v ≤ u + M_K := by
      have hlog_mul : log2 ((m * K_ell : ℕ) : ℝ) = log2 (m : ℝ) + log2 (K_ell : ℝ) := by
        rw [log2_def, log2_def, log2_def, Real.logb, Real.logb, Real.logb, Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)), add_div]
      have h1 : ((1 - ε₁) * log2 ((m * K_ell : ℕ) : ℝ)) < ((u + M_K : ℕ) : ℝ) := by
        have hfl_u : (1 - ε₁) * log2 (m : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
        have hceil_K := Nat.le_ceil ((1 - ε₁) * log2 (K_ell : ℝ))
        rw [hlog_mul]; dsimp only [M_K]; push_cast; nlinarith
      have hfl_v : (v : ℝ) ≤ (1 - ε₁) * log2 ((m * K_ell : ℕ) : ℝ) := by
        have h1mk : 1 ≤ m * K_ell := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have := log2_nonneg (Nat.one_le_cast.mpr h1mk); exact Nat.floor_le (by positivity)
      have h2 : v < u + M_K := by exact_mod_cast (hfl_v.trans_lt h1)
      omega
    have hsub : Finset.Icc 1 v ⊆ Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + M_K) := fun i hi ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega
    have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) (u + M_K)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_le : ∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i) ≤
        (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) + (M_K : ℝ) := by
      have htail : ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) ≤ (M_K : ℝ) := by
        have hle1 : ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) ≤
            ∑ _i ∈ Finset.Icc (u + 1) (u + M_K), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ rhoCoeff_le_one X μ (2 ^ i)
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hle1
        have : ((u + M_K + 1 - (u + 1) : ℕ) : ℝ) ≤ (M_K : ℝ) :=
          by exact_mod_cast (by omega : u + M_K + 1 - (u + 1) ≤ M_K)
        linarith
      calc
        ∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)
            ≤ ∑ i ∈ Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
        _ = ∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i) +
              ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) := Finset.sum_union hdisj
        _ ≤ (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) + (M_K : ℝ) := by linarith
    have hdiv_le : (∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)) / (1 - ε₁) ≤
        (M_K : ℝ) / (1 - ε₁) + (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁) := by
      rw [← add_div, add_comm (M_K : ℝ)]; exact div_le_div_of_nonneg_right hsum_le h1m₁.le
    calc
      c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) *
          Real.exp ((∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)) / (1 - ε₁))
          ≤ c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) *
              Real.exp ((M_K : ℝ) / (1 - ε₁) +
                (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁)) := by
            have := hX.expect_sq_pos.le; gcongr
      _ = Real.exp ((M_K : ℝ) / (1 - ε₁)) *
            (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) *
              Real.exp ((∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁))) := by
            rw [Real.exp_add]; ring
  have hsigma_star : ∀ m : ℕ, k₁ ≤ m →
      sigma X μ (twoStar ellUnder m) ≤
        Real.sqrt C_K * (2 : ℝ) ^ ((m : ℝ) / 2) *
          hUnder (2 ^ m) ^ 2 * Real.sqrt (q₀ (2 ^ m)) *
          Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ m)) := by
    intro m hm
    set p : ℕ := twoStar ellUnder m
    have hp1 : 1 ≤ p := hstar_ge_1 m hm
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2mr_nn : 0 ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_nonneg (by norm_num) _
    have h2mh_nn : 0 ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hp_le_real : (p : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) * ellUnder (2 ^ m) := by
      dsimp only [p]; rw [twoStar_def, intPart_def, ← Real.rpow_natCast]
      exact Nat.floor_le (mul_nonneg h2mr_nn (hell_pos (2 ^ m) h2m1).le)
    have hp_le_mK : p ≤ 2 ^ m * K_ell := by
      have h1 : (p : ℝ) ≤ ((2 ^ m * K_ell : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact hp_le_real.trans
          (mul_le_mul_of_nonneg_left ((hell_anti (le_rfl : 1 ≤ 1) h2m1 h2m1).trans hell1_le)
            (by positivity))
      exact_mod_cast h1
    have h2m_half : Real.sqrt ((2 : ℝ) ^ (m : ℝ)) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hsq_le : sigma X μ p ^ 2 ≤
        (Real.sqrt C_K * (2 : ℝ) ^ ((m : ℝ) / 2) *
          hUnder (2 ^ m) ^ 2 * Real.sqrt (q₀ (2 ^ m)) *
          Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ m))) ^ 2 := by
      have hh_le : overlineH X μ c₁ ε₁ p ≤ C_K * overlineH X μ c₁ ε₁ (2 ^ m) :=
        (overlineH_mono hX hc₁ (hε₁₂.trans hε₂1) hp1 hp_le_mK).trans (hhOver_mul (2 ^ m) h2m1)
      have hh_nn : 0 ≤ overlineH X μ c₁ ε₁ p := (overlineH_pos hX hc₁ p).le
      calc
        sigma X μ p ^ 2 ≤ (p : ℝ) * overlineH X μ c₁ ε₁ p := hover p hp1
        _ ≤ ((2 : ℝ) ^ (m : ℝ) * ellUnder (2 ^ m)) * (C_K * overlineH X μ c₁ ε₁ (2 ^ m)) := by
              have := (hell_pos (2 ^ m) h2m1).le; gcongr
        _ = C_K * (2 : ℝ) ^ (m : ℝ) * (hUnder (2 ^ m) ^ 2) ^ 2 *
              q₀ (2 ^ m) * overlineH X μ c₁ ε₁ (2 ^ m) := by
              dsimp only [ellUnder]; rw [underlineEll_def]; ring
        _ = (Real.sqrt C_K * (2 : ℝ) ^ ((m : ℝ) / 2) *
              hUnder (2 ^ m) ^ 2 * Real.sqrt (q₀ (2 ^ m)) *
              Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ m))) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC_K_pos.le,
                ← h2m_half, Real.sq_sqrt h2mr_nn,
                Real.sq_sqrt (hq₀_pos (2 ^ m) h2m1).le,
                Real.sq_sqrt (overlineH_pos hX hc₁ (2 ^ m)).le]
    have h1 := (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h2mh_nn)
        (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    rwa [Real.sqrt_sq (sigma_nonneg X μ p)] at h1
  -- Backward dyadic recurrence
  let w : ℕ → ℝ := fun j ↦ (1 - rhoCoeff X μ (twoStar ellUnder j)) ^ (-(1 / 2 : ℝ))
  have hw_ge1 : ∀ j : ℕ, k₀ ≤ j → 1 ≤ w j := fun j hj ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hrho_lt1 j hj])
      (by linarith [rhoCoeff_nonneg X μ (twoStar ellUnder j)]) (by norm_num)
  let P_w : ℕ → ℕ → ℝ := fun k r ↦ ∏ j ∈ Finset.Ico k r, w j
  have hPw_ge1 : ∀ k r : ℕ, k₀ ≤ k → 1 ≤ P_w k r := fun k r hk ↦
    finset_one_le_prod (Finset.Ico k r) fun j hj ↦ hw_ge1 j (hk.trans (Finset.mem_Ico.mp hj).1)
  have hback_rec : ∀ k d : ℕ, k₀ ≤ k →
      sigma X μ (2 ^ k) ≤
        (2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d) * sigma X μ (2 ^ (k + d)) +
        Real.sqrt 2 * ∑ i ∈ Finset.range d,
          (2 : ℝ) ^ (-((i : ℝ) / 2)) * P_w k (k + i + 1) *
            sigma X μ (twoStar ellUnder (k + i)) := by
    intro k d hk
    induction d with
    | zero => simp [P_w]
    | succ d ihd =>
      have hkd : k₀ ≤ k + d := hk.trans (Nat.le_add_right k d)
      have hstep := sigma_le_two_mul_step hX (m := 2 ^ (k + d)) (hrho_lt1 (k + d) hkd)
      change sigma X μ (2 ^ (k + d)) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * w (k + d) *
          (sigma X μ (2 * 2 ^ (k + d)) + 2 * sigma X μ (twoStar ellUnder (k + d))) at hstep
      rw [← pow_succ'] at hstep
      have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d) := by
        have := le_trans zero_le_one (hPw_ge1 k (k + d) hk); positivity
      have h1 := mul_le_mul_of_nonneg_left hstep hcoeff_nn
      have hPw_s : P_w k (k + d + 1) = P_w k (k + d) * w (k + d) := by
        dsimp only [P_w]; exact Finset.prod_Ico_succ_top (Nat.le_add_right k d) w
      have hlead : (2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * w (k + d) * sigma X μ (2 ^ (k + (d + 1)))) =
          (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * P_w k (k + (d + 1)) *
            sigma X μ (2 ^ (k + (d + 1))) := by
        have hpow_s : (2 : ℝ) ^ (-((d : ℝ) / 2)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        rw [← Nat.add_assoc, hPw_s, ← hpow_s]; ring
      have hlast : (2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * w (k + d) * (2 * sigma X μ (twoStar ellUnder (k + d)))) =
          Real.sqrt 2 * ((2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d + 1) *
            sigma X μ (twoStar ellUnder (k + d))) := by
        have hinv2_two : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 = Real.sqrt 2 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_mul_eq_div,
            div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
        rw [hPw_s, ← hinv2_two]; ring
      have h1' : (2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d) * sigma X μ (2 ^ (k + d)) ≤
          (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) * P_w k (k + (d + 1)) *
            sigma X μ (2 ^ (k + (d + 1))) +
            Real.sqrt 2 * ((2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k (k + d + 1) *
              sigma X μ (twoStar ellUnder (k + d))) := by
        rw [← hlead, ← hlast]; refine h1.trans_eq ?_; simp only [Nat.add_assoc]; ring
      rw [Finset.sum_range_succ, mul_add]; linarith
  -- Bound P_w k (k + i + 1) for k ≥ k₁
  let C_w : ℝ := Real.sqrt c₂ * Real.exp (1 / (2 * (1 - β')) + 1 / (2 * (1 - ε₂)))
  have hCw_pos : 0 < C_w := by positivity
  have hPw_bound : ∀ k i : ℕ, k₁ ≤ k →
      P_w k (k + i + 1) ≤ C_w * (hUnder (2 ^ (k + i))) ^ (-(1 / 2 : ℝ)) := by
    intro k i hk
    have hIco_eq : Finset.Ico k (k + i + 1) = Finset.Icc k (k + i) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    let f : ℕ → ℕ := fun j ↦ intPart ((1 - ε₁) * (j : ℝ))
    let M : ℕ := f (k + i)
    have hM_ge1 : 1 ≤ M := hk₁_fl.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk.trans (Nat.le_add_right k i))) h1m₁.le))
    have hmaps : ∀ j ∈ Finset.Icc k (k + i), f j ∈ Finset.Icc 1 M := by
      intro j hj; rw [Finset.mem_Icc] at hj ⊢
      refine ⟨hk₁_fl.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hk.trans hj.1)) h1m₁.le)),
        Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.2) h1m₁.le)⟩
    let c : ℕ → ℝ := fun s ↦
      (Nat.ceil ((s + 1 : ℝ) / (1 - ε₁)) : ℝ) - (Nat.ceil ((s : ℝ) / (1 - ε₁)) : ℝ)
    have hfib_card : ∀ s ∈ Finset.Icc 1 M,
        (((Finset.Icc k (k + i)).filter (fun j ↦ f j = s)).card : ℝ) ≤ c s := by
      intro s _
      let a := Nat.ceil ((s : ℝ) / (1 - ε₁))
      let b := Nat.ceil ((s + 1 : ℝ) / (1 - ε₁))
      have hab : a ≤ b := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) h1m₁.le)
      have hsub : (Finset.Icc k (k + i)).filter (fun j ↦ f j = s) ⊆ Finset.Ico a b := by
        intro j hj
        have hfj : f j = s := (Finset.mem_filter.mp hj).2
        dsimp only [f] at hfj; rw [intPart_def] at hfj
        have hge : (s : ℝ) ≤ (1 - ε₁) * (j : ℝ) := by rw [← hfj]; exact Nat.floor_le (by positivity)
        have hlt : (1 - ε₁) * (j : ℝ) < (s : ℝ) + 1 := by rw [← hfj]; exact Nat.lt_floor_add_one _
        rw [Finset.mem_Ico]
        refine ⟨Nat.ceil_le.mpr ((div_le_iff₀' h1m₁).mpr hge), ?_⟩
        by_contra hnot; rw [not_lt] at hnot
        have hb_le : (b : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnot
        have h1 : (s + 1 : ℝ) / (1 - ε₁) ≤ (j : ℝ) := (Nat.le_ceil _).trans hb_le
        have h2 : (s + 1 : ℝ) ≤ (1 - ε₁) * (j : ℝ) := (div_le_iff₀' h1m₁).mp h1
        linarith
      have hcard : ((Finset.Icc k (k + i)).filter (fun j ↦ f j = s)).card ≤ b - a :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
      have hcast : (((Finset.Icc k (k + i)).filter (fun j ↦ f j = s)).card : ℝ) ≤
          ((b - a : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      rwa [Nat.cast_sub hab] at hcast
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ s ∈ Finset.Icc 1 n, c s * rhoCoeff X μ (2 ^ s) =
          (Nat.ceil ((n + 1 : ℝ) / (1 - ε₁)) : ℝ) * rhoCoeff X μ (2 ^ n) -
            (Nat.ceil ((1 : ℝ) / (1 - ε₁)) : ℝ) * rhoCoeff X μ (2 ^ 1) +
            ∑ s ∈ Finset.Icc 1 (n - 1), (Nat.ceil ((s + 1 : ℝ) / (1 - ε₁)) : ℝ) *
              (rhoCoeff X μ (2 ^ s) - rhoCoeff X μ (2 ^ (s + 1))) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp [c]; ring
      | succ n _ ih =>
        have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 (n + 1 - 1) = insert n (Finset.Icc 1 (n - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        dsimp only [c]; rw [Nat.cast_add, Nat.cast_one]; ring
    have halg : ∀ n : ℕ, 1 ≤ n →
        ((n + 1 : ℝ) / (1 - ε₁) + 1) * rhoCoeff X μ (2 ^ n) +
          ∑ s ∈ Finset.Icc 1 (n - 1), ((s + 1 : ℝ) / (1 - ε₁) + 1) *
            (rhoCoeff X μ (2 ^ s) - rhoCoeff X μ (2 ^ (s + 1))) =
          (1 / (1 - ε₁)) * (rhoCoeff X μ (2 ^ 1) + ∑ s ∈ Finset.Icc 1 n, rhoCoeff X μ (2 ^ s)) +
            rhoCoeff X μ (2 ^ 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp; ring
      | succ n _ ih =>
        have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 (n + 1 - 1) = insert n (Finset.Icc 1 (n - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Nat.cast_add, Nat.cast_one]
        linear_combination ih
    have habel : ∑ j ∈ Finset.Icc k (k + i), rhoCoeff X μ (2 ^ f j) ≤
        (1 / (1 - ε₁)) * (1 + ∑ s ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ s)) + 1 := by
      have hfib_sum : ∑ j ∈ Finset.Icc k (k + i), rhoCoeff X μ (2 ^ f j) ≤
          ∑ s ∈ Finset.Icc 1 M, c s * rhoCoeff X μ (2 ^ s) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hconst : ∑ j ∈ (Finset.Icc k (k + i)).filter (fun j ↦ f j = s),
            rhoCoeff X μ (2 ^ f j) =
            (((Finset.Icc k (k + i)).filter (fun j ↦ f j = s)).card : ℝ) *
              rhoCoeff X μ (2 ^ s) := by
          rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hconst]; exact mul_le_mul_of_nonneg_right (hfib_card s hs) (rhoCoeff_nonneg X μ _)
      have hceil_M : (Nat.ceil ((M + 1 : ℝ) / (1 - ε₁)) : ℝ) * rhoCoeff X μ (2 ^ M) ≤
          ((M + 1 : ℝ) / (1 - ε₁) + 1) * rhoCoeff X μ (2 ^ M) :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (rhoCoeff_nonneg X μ _)
      have hceil_s : ∑ s ∈ Finset.Icc 1 (M - 1), (Nat.ceil ((s + 1 : ℝ) / (1 - ε₁)) : ℝ) *
          (rhoCoeff X μ (2 ^ s) - rhoCoeff X μ (2 ^ (s + 1))) ≤
          ∑ s ∈ Finset.Icc 1 (M - 1), ((s + 1 : ℝ) / (1 - ε₁) + 1) *
            (rhoCoeff X μ (2 ^ s) - rhoCoeff X μ (2 ^ (s + 1))) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
          (Nat.ceil_lt_add_one (by positivity)).le
          (sub_nonneg.mpr (rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))))
      have hdrop : 0 ≤ (Nat.ceil ((1 : ℝ) / (1 - ε₁)) : ℝ) * rhoCoeff X μ (2 ^ 1) :=
        mul_nonneg (Nat.cast_nonneg _) (rhoCoeff_nonneg X μ _)
      have hrho1 := rhoCoeff_le_one X μ (2 ^ 1)
      calc
        ∑ j ∈ Finset.Icc k (k + i), rhoCoeff X μ (2 ^ f j)
            ≤ ∑ s ∈ Finset.Icc 1 M, c s * rhoCoeff X μ (2 ^ s) := hfib_sum
        _ = (Nat.ceil ((M + 1 : ℝ) / (1 - ε₁)) : ℝ) * rhoCoeff X μ (2 ^ M) -
              (Nat.ceil ((1 : ℝ) / (1 - ε₁)) : ℝ) * rhoCoeff X μ (2 ^ 1) +
              ∑ s ∈ Finset.Icc 1 (M - 1), (Nat.ceil ((s + 1 : ℝ) / (1 - ε₁)) : ℝ) *
                (rhoCoeff X μ (2 ^ s) - rhoCoeff X μ (2 ^ (s + 1))) := htele M hM_ge1
        _ ≤ ((M + 1 : ℝ) / (1 - ε₁) + 1) * rhoCoeff X μ (2 ^ M) +
              ∑ s ∈ Finset.Icc 1 (M - 1), ((s + 1 : ℝ) / (1 - ε₁) + 1) *
                (rhoCoeff X μ (2 ^ s) - rhoCoeff X μ (2 ^ (s + 1))) := by linarith
        _ = (1 / (1 - ε₁)) * (rhoCoeff X μ (2 ^ 1) + ∑ s ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ s)) +
              rhoCoeff X μ (2 ^ 1) := halg M hM_ge1
        _ ≤ (1 / (1 - ε₁)) * (1 + ∑ s ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ s)) + 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hrho1
    have hterm : ∀ j ∈ Finset.Icc k (k + i),
        w j ≤ Real.exp (rhoCoeff X μ (2 ^ f j) / (2 * (1 - β'))) := by
      intro j hj
      have hj_k₁ : k₁ ≤ j := hk.trans (Finset.mem_Icc.mp hj).1
      have h1 := hexp_x₀ (rhoCoeff X μ (twoStar ellUnder j))
        (rhoCoeff_nonneg X μ _) (hrho_star_β j hj_k₁)
      have h2 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have h3 : rhoCoeff X μ (twoStar ellUnder j) ≤ rhoCoeff X μ (2 ^ f j) :=
        rhoCoeff_anti X μ (hstar_ge_dyad j hj_k₁)
      calc
        w j ≤ (Real.exp (-rhoCoeff X μ (twoStar ellUnder j) / (1 - β'))) ^ (-(1 / 2 : ℝ)) := h2
        _ = Real.exp (rhoCoeff X μ (twoStar ellUnder j) / (2 * (1 - β'))) := by
              rw [← Real.exp_mul]; congr 1; field_simp [h1mβ'_pos.ne']
        _ ≤ Real.exp (rhoCoeff X μ (2 ^ f j) / (2 * (1 - β'))) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h3 (by positivity))
    have hcoeff_eq : (1 / (2 * (1 - β'))) * (1 / (1 - ε₁)) = 1 / (2 * (1 - ε₂)) := by
      rw [h1mβ']; field_simp [h1m₁.ne', h1m₂.ne']
    have hhu_eq : C_w * (hUnder (2 ^ (k + i))) ^ (-(1 / 2 : ℝ)) =
        Real.exp ((1 / (2 * (1 - ε₂))) * (∑ s ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ s)) +
          (1 / (2 * (1 - β')) + 1 / (2 * (1 - ε₂)))) := by
      dsimp only [C_w, hUnder, M, f]; rw [underlineH_def]
      have hfl_eq : intPart ((1 - ε₁) * log2 (((2 ^ (k + i) : ℕ) : ℝ))) =
          intPart ((1 - ε₁) * ((k + i : ℕ) : ℝ)) := by
        congr 2; rw [log2_def, Real.logb]
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
      rw [hfl_eq, Real.mul_rpow hc₂.le (Real.exp_pos _).le, ← Real.exp_mul,
        Real.sqrt_eq_rpow, mul_assoc (c₂ ^ (1 / 2 : ℝ)), mul_left_comm (Real.exp _),
        ← mul_assoc, ← Real.rpow_add hc₂, show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring,
        Real.rpow_zero, one_mul, ← Real.exp_add]
      congr 1; field_simp [h1mβ'_pos.ne', h1m₂.ne']; ring
    rw [hhu_eq]; dsimp only [P_w]; rw [hIco_eq]
    calc
      ∏ j ∈ Finset.Icc k (k + i), w j
          ≤ ∏ j ∈ Finset.Icc k (k + i), Real.exp (rhoCoeff X μ (2 ^ f j) / (2 * (1 - β'))) :=
            finset_prod_le_prod (Finset.Icc k (k + i))
              (fun j hj ↦ le_trans zero_le_one
                (hw_ge1 j (hk₀_le_k₁.trans (hk.trans (Finset.mem_Icc.mp hj).1))))
              hterm
      _ = Real.exp ((∑ j ∈ Finset.Icc k (k + i), rhoCoeff X μ (2 ^ f j)) / (2 * (1 - β'))) := by
            rw [← Real.exp_sum, Finset.sum_div]
      _ ≤ Real.exp ((1 / (2 * (1 - β'))) *
            ((1 / (1 - ε₁)) * (1 + ∑ s ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ s)) + 1)) :=
            Real.exp_le_exp.mpr (by rw [one_div, div_eq_inv_mul]; gcongr)
      _ = Real.exp ((1 / (2 * (1 - ε₂))) * (∑ s ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ s)) +
            (1 / (2 * (1 - β')) + 1 / (2 * (1 - ε₂)))) := by
            congr 1; rw [mul_add, mul_one, ← mul_assoc, hcoeff_eq]; ring
  -- Decay factor γ_hu > 0 in hUnder(2^{k+i}) * sqrt(overlineH(2^{k+i}))
  let γ_hu : ℝ := 1 / (1 - ε₂) - 1 / (2 * (1 - ε₁))
  have hγ_pos : 0 < γ_hu := by
    dsimp only [γ_hu]; rw [sub_pos, one_div_lt_one_div (by positivity) h1m₂]; linarith
  let C_hu : ℝ := c₂ * Real.sqrt (c₁ * ∫ ω, X 0 ω ^ 2 ∂μ)
  have hChu_pos : 0 < C_hu := mul_pos hc₂ (Real.sqrt_pos.mpr (mul_pos hc₁ hX.expect_sq_pos))
  let S_dyad : ℕ → ℝ := fun m ↦
    ∑ s ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (m : ℝ))), rhoCoeff X μ (2 ^ s)
  have hS_dyad_mono : Monotone S_dyad := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) h1m₁.le)))
      fun _ _ _ ↦ rhoCoeff_nonneg X μ _
  have hhu_over_bound : ∀ m : ℕ,
      hUnder (2 ^ m) * Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ m)) ≤
        C_hu * Real.exp (-γ_hu * S_dyad m) := by
    intro m
    have hfl_eq : intPart ((1 - ε₁) * log2 (((2 ^ m : ℕ) : ℝ))) =
        intPart ((1 - ε₁) * (m : ℝ)) := by
      congr 2; rw [log2_def, Real.logb]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    dsimp only [hUnder, C_hu, S_dyad, γ_hu]
    rw [underlineH_def, overlineH_def, hfl_eq,
      Real.sqrt_mul (mul_nonneg hc₁.le hX.expect_sq_pos.le),
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← mul_assoc, mul_right_comm c₂,
      mul_assoc, ← Real.exp_add]
    refine le_of_eq ?_; congr 2; field_simp [h1m₁.ne', h1m₂.ne']; ring
  let C_q0 : ℝ := Real.sqrt (q₀ 1) + ∑' j : ℕ, Real.sqrt (q₀ (2 ^ (j + 1)))
  have hCq0_pos : 0 < C_q0 := by
    have := Real.sqrt_pos.mpr (hq₀_pos 1 le_rfl)
    have htsum_nn : 0 ≤ ∑' j : ℕ, Real.sqrt (q₀ (2 ^ (j + 1))) :=
      tsum_nonneg fun j ↦ Real.sqrt_nonneg _
    dsimp only [C_q0]; linarith
  have hq0_sum_le : ∀ k d : ℕ, ∑ i ∈ Finset.range d, Real.sqrt (q₀ (2 ^ (k + i))) ≤ C_q0 := by
    intro k d
    have hanti_r : ∀ i : ℕ, Real.sqrt (q₀ (2 ^ (k + i))) ≤ Real.sqrt (q₀ (2 ^ i)) := fun i ↦
      Real.sqrt_le_sqrt (hq₀_anti (Nat.one_le_pow _ 2 (by norm_num))
        (Nat.one_le_pow _ 2 (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left i k)))
    calc
      ∑ i ∈ Finset.range d, Real.sqrt (q₀ (2 ^ (k + i)))
          ≤ ∑ i ∈ Finset.range d, Real.sqrt (q₀ (2 ^ i)) := Finset.sum_le_sum fun i _ ↦ hanti_r i
      _ ≤ ∑ i ∈ Finset.range (d + 1), Real.sqrt (q₀ (2 ^ i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hx)))
              fun _ _ _ ↦ Real.sqrt_nonneg _
      _ = Real.sqrt (q₀ 1) + ∑ j ∈ Finset.range d, Real.sqrt (q₀ (2 ^ (j + 1))) := by
            rw [Finset.sum_range_succ', pow_zero]; ring
      _ ≤ C_q0 := by
            dsimp only [C_q0]; gcongr
            exact hq₀_sqrt_sum.sum_le_tsum (Finset.range d) fun _ _ ↦ Real.sqrt_nonneg _
  let c_decay : ℕ → ℝ := fun k ↦
    Real.sqrt 2 * C_w * Real.sqrt C_K * C_hu * C_q0 * Real.exp (-γ_hu * S_dyad k)
  have hsum_term_bound : ∀ k d : ℕ, k₁ ≤ k →
      Real.sqrt 2 * ∑ i ∈ Finset.range d,
        (2 : ℝ) ^ (-((i : ℝ) / 2)) * P_w k (k + i + 1) *
          sigma X μ (twoStar ellUnder (k + i)) ≤
        c_decay k * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k))) := by
    intro k d hk
    have hpoint : ∀ i ∈ Finset.range d,
        (2 : ℝ) ^ (-((i : ℝ) / 2)) * P_w k (k + i + 1) *
          sigma X μ (twoStar ellUnder (k + i)) ≤
        (C_w * Real.sqrt C_K * C_hu * Real.exp (-γ_hu * S_dyad k) *
          ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k)))) *
          Real.sqrt (q₀ (2 ^ (k + i))) := by
      intro i _
      have hki : k₁ ≤ k + i := hk.trans (Nat.le_add_right k i)
      have hP := hPw_bound k i hk
      have hS := hsigma_star (k + i) hki
      have hhu_pow : (hUnder (2 ^ (k + i))) ^ (-(1 / 2 : ℝ)) * (hUnder (2 ^ (k + i))) ^ 2 =
          Real.sqrt (hUnder (2 ^ (k + i))) * hUnder (2 ^ (k + i)) := by
        have hpos := hhUnder_pos (2 ^ (k + i))
        have hr : Real.sqrt (hUnder (2 ^ (k + i))) * hUnder (2 ^ (k + i)) =
            (hUnder (2 ^ (k + i))) ^ ((1 / 2 : ℝ) + 1) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_add hpos, Real.rpow_one]
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      have hhu_mono_k : Real.sqrt (hUnder (2 ^ (k + i))) ≤ Real.sqrt (hUnder (2 ^ k)) :=
        Real.sqrt_le_sqrt (hhUnder_anti (2 ^ k) (2 ^ (k + i))
          (Nat.one_le_pow _ 2 (by norm_num))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k i)))
      have hho := (hhu_over_bound (k + i)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (hS_dyad_mono (Nat.le_add_right k i))
            (by linarith : -γ_hu ≤ 0))) hChu_pos.le)
      have hpow_ki : (2 : ℝ) ^ (-((i : ℝ) / 2)) * (2 : ℝ) ^ (((k + i : ℕ) : ℝ) / 2) =
          (2 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      have hnn_P : 0 ≤ P_w k (k + i + 1) :=
        le_trans zero_le_one (hPw_ge1 k (k + i + 1) (hk₀_le_k₁.trans hk))
      have hnn_S : 0 ≤ sigma X μ (twoStar ellUnder (k + i)) := sigma_nonneg X μ _
      have hnn_hu : 0 ≤ hUnder (2 ^ (k + i)) := (hhUnder_pos _).le
      have hnn_q : 0 ≤ Real.sqrt (q₀ (2 ^ (k + i))) := Real.sqrt_nonneg _
      calc
        (2 : ℝ) ^ (-((i : ℝ) / 2)) * P_w k (k + i + 1) * sigma X μ (twoStar ellUnder (k + i))
            ≤ (2 : ℝ) ^ (-((i : ℝ) / 2)) * (C_w * (hUnder (2 ^ (k + i))) ^ (-(1 / 2 : ℝ))) *
                (Real.sqrt C_K * (2 : ℝ) ^ (((k + i : ℕ) : ℝ) / 2) *
                  hUnder (2 ^ (k + i)) ^ 2 * Real.sqrt (q₀ (2 ^ (k + i))) *
                  Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ (k + i)))) := by gcongr
        _ = C_w * Real.sqrt C_K * ((2 : ℝ) ^ (-((i : ℝ) / 2)) * (2 : ℝ) ^ (((k + i : ℕ) : ℝ) / 2)) *
              ((hUnder (2 ^ (k + i))) ^ (-(1 / 2 : ℝ)) * (hUnder (2 ^ (k + i))) ^ 2) *
              Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ (k + i))) *
                Real.sqrt (q₀ (2 ^ (k + i))) := by ring
        _ = C_w * Real.sqrt C_K * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ (k + i))) *
              (hUnder (2 ^ (k + i)) * Real.sqrt (overlineH X μ c₁ ε₁ (2 ^ (k + i)))) *
              Real.sqrt (q₀ (2 ^ (k + i))) := by rw [hpow_ki, hhu_pow]; ring
        _ ≤ C_w * Real.sqrt C_K * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k)) *
              (C_hu * Real.exp (-γ_hu * S_dyad k)) * Real.sqrt (q₀ (2 ^ (k + i))) := by
              have := Real.sqrt_nonneg (hUnder (2 ^ (k + i)))
              have := mul_nonneg hnn_hu (Real.sqrt_nonneg (overlineH X μ c₁ ε₁ (2 ^ (k + i))))
              gcongr
        _ = (C_w * Real.sqrt C_K * C_hu * Real.exp (-γ_hu * S_dyad k) *
              ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k)))) *
              Real.sqrt (q₀ (2 ^ (k + i))) := by ring
    have hnn_pref : 0 ≤ C_w * Real.sqrt C_K * C_hu * Real.exp (-γ_hu * S_dyad k) *
        ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k))) := by positivity
    calc
      Real.sqrt 2 * ∑ i ∈ Finset.range d,
          (2 : ℝ) ^ (-((i : ℝ) / 2)) * P_w k (k + i + 1) * sigma X μ (twoStar ellUnder (k + i))
          ≤ Real.sqrt 2 * ∑ i ∈ Finset.range d,
              (C_w * Real.sqrt C_K * C_hu * Real.exp (-γ_hu * S_dyad k) *
                ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k)))) *
                Real.sqrt (q₀ (2 ^ (k + i))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (C_w * Real.sqrt C_K * C_hu * Real.exp (-γ_hu * S_dyad k) *
            ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k)))) *
            ∑ i ∈ Finset.range d, Real.sqrt (q₀ (2 ^ (k + i))) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ Real.sqrt 2 * (C_w * Real.sqrt C_K * C_hu * Real.exp (-γ_hu * S_dyad k) *
            ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k)))) * C_q0 := by
            gcongr; exact hq0_sum_le k d
      _ = c_decay k * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k))) := by
            dsimp only [c_decay]; ring
  -- Since ∑ rho(2^i) = ∞, c_decay k → 0 as k → ∞
  have hS_top : Tendsto S_dyad atTop atTop := by
    have hsum_top : Tendsto (fun M : ℕ ↦ ∑ s ∈ Finset.range M, rhoCoeff X μ (2 ^ s))
        atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i ↦ rhoCoeff_nonneg X μ (2 ^ i)).mp hsum_rho
    have hfl_top : Tendsto (fun k : ℕ ↦ intPart ((1 - ε₁) * (k : ℝ))) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil (((b : ℝ) + 1) / (1 - ε₁)) + 2, fun k hk ↦ by
          have h1 : ((b : ℝ) + 1) / (1 - ε₁) ≤ (k : ℝ) := (Nat.le_ceil _).trans
            (by exact_mod_cast (by omega : Nat.ceil (((b : ℝ) + 1) / (1 - ε₁)) ≤ k))
          have h2 : (b : ℝ) + 1 ≤ (1 - ε₁) * (k : ℝ) := (div_le_iff₀' h1m₁).mp h1
          have h3 : (b : ℝ) < (intPart ((1 - ε₁) * (k : ℝ)) : ℝ) + 1 := by
            rw [intPart_def]; linarith [Nat.lt_floor_add_one ((1 - ε₁) * (k : ℝ))]
          have h4 : b < intPart ((1 - ε₁) * (k : ℝ)) + 1 := by exact_mod_cast h3
          omega⟩
    have hcomp := hsum_top.comp hfl_top
    rw [tendsto_atTop_atTop] at hcomp ⊢
    intro b
    obtain ⟨K, hK⟩ := hcomp (b + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 := hK k hk
    dsimp only [Function.comp_apply] at h1
    have hsplit : Finset.range (intPart ((1 - ε₁) * (k : ℝ))) ⊆
        insert 0 (Finset.Icc 1 (intPart ((1 - ε₁) * (k : ℝ)))) := by
      intro s hs; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hs ⊢; omega
    have h2 : ∑ s ∈ Finset.range (intPart ((1 - ε₁) * (k : ℝ))), rhoCoeff X μ (2 ^ s) ≤
        1 + S_dyad k := by
      calc
        ∑ s ∈ Finset.range (intPart ((1 - ε₁) * (k : ℝ))), rhoCoeff X μ (2 ^ s)
            ≤ ∑ s ∈ insert 0 (Finset.Icc 1 (intPart ((1 - ε₁) * (k : ℝ)))),
                rhoCoeff X μ (2 ^ s) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ rhoCoeff_nonneg X μ _
        _ ≤ rhoCoeff X μ (2 ^ 0) + S_dyad k := by
              rw [Finset.sum_insert (by simp)]
        _ ≤ 1 + S_dyad k := by linarith [rhoCoeff_le_one X μ (2 ^ 0)]
    linarith
  have hc_decay_0 : Tendsto c_decay atTop (𝓝 0) := by
    have hexp0 := Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds.neg_mul_atTop (by linarith : -γ_hu < 0) hS_top))
    simpa [c_decay] using hexp0.const_mul (Real.sqrt 2 * C_w * Real.sqrt C_K * C_hu * C_q0)
  obtain ⟨k₃_0, hk₃_0⟩ := eventually_atTop.mp
    ((tendsto_order.mp hc_decay_0).2 (1 / 2) (by norm_num))
  let k₃ : ℕ := max k₁ k₃_0
  have hk₁_le_k₃ : k₁ ≤ k₃ := le_max_left _ _
  have hc_decay_k₃ : c_decay k₃ ≤ 1 / 2 := (hk₃_0 k₃ (le_max_right _ _)).le
  -- Dyadic lower bound for all r ≥ k₃
  have hsig_k₃_lo :
      (2 : ℝ) ^ ((k₃ : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k₃)) ≤ sigma X μ (2 ^ k₃) := by
    have h2k₃_pos : 1 ≤ 2 ^ k₃ := Nat.one_le_pow k₃ 2 (by norm_num)
    have hu := hunder (2 ^ k₃) h2k₃_pos
    have hsq : ((2 : ℝ) ^ ((k₃ : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k₃))) ^ 2 ≤
        sigma X μ (2 ^ k₃) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hhUnder_pos _).le, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
        Real.rpow_natCast]
      exact_mod_cast hu
    have h1 := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (sigma_nonneg X μ (2 ^ k₃)))
    rwa [Real.sqrt_sq (by positivity)] at h1
  let B₃ : ℝ := (1 / 2) * ((2 : ℝ) ^ ((k₃ : ℝ) / 2) * Real.sqrt (hUnder (2 ^ k₃)))
  have hB₃_pos : 0 < B₃ := by have := hhUnder_pos (2 ^ k₃); dsimp only [B₃]; positivity
  have hdyad_lo : ∀ r : ℕ, k₃ ≤ r →
      B₃ ^ 2 * (2 : ℝ) ^ (-((k₃ : ℝ))) *
        (∏ j ∈ Finset.Icc k₀ (k₃ - 1), (1 - rhoCoeff X μ (twoStar ellUnder j))) *
        (2 : ℝ) ^ (r : ℝ) *
        Real.exp (∑ i ∈ Finset.Icc k₀ (r - 1),
          Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤
        sigma X μ (2 ^ r) ^ 2 := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hrec := hback_rec k₃ d (hk₀_le_k₁.trans hk₁_le_k₃)
    have hsum := (hsum_term_bound k₃ d hk₁_le_k₃).trans
      (mul_le_mul_of_nonneg_right hc_decay_k₃ (by positivity))
    have hB₃_le : B₃ ≤ (2 : ℝ) ^ (-((d : ℝ) / 2)) * P_w k₃ (k₃ + d) * sigma X μ (2 ^ (k₃ + d)) := by
      dsimp only [B₃]; linarith
    have hpow_d : ((2 : ℝ) ^ (-((d : ℝ) / 2))) ^ 2 = (2 : ℝ) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    let Q_d : ℝ := ∏ j ∈ Finset.Ico k₃ (k₃ + d), (1 - rhoCoeff X μ (twoStar ellUnder j))
    let Q_inv : ℝ := ∏ j ∈ Finset.Ico k₃ (k₃ + d), (1 - rhoCoeff X μ (twoStar ellUnder j))⁻¹
    have hPw_sq : P_w k₃ (k₃ + d) ^ 2 = Q_inv := by
      dsimp only [P_w, w, Q_inv]; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hpos : 0 < 1 - rhoCoeff X μ (twoStar ellUnder j) := by
        linarith [hrho_lt1 j (hk₀_le_k₁.trans (hk₁_le_k₃.trans (Finset.mem_Ico.mp hj).1))]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hsq : B₃ ^ 2 * Q_d ≤ (2 : ℝ) ^ (-(d : ℝ)) * sigma X μ (2 ^ (k₃ + d)) ^ 2 := by
      have h1 : B₃ ^ 2 ≤ (2 : ℝ) ^ (-(d : ℝ)) * Q_inv * sigma X μ (2 ^ (k₃ + d)) ^ 2 := by
        have h0 := pow_le_pow_left₀ hB₃_pos.le hB₃_le 2
        simp -zeta only [mul_pow, hpow_d, hPw_sq] at h0; exact h0
      have hinv : Q_inv * Q_d = 1 := by
        dsimp only [Q_inv, Q_d]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j hj ↦ inv_mul_cancel₀ (by
          linarith [hrho_lt1 j (hk₀_le_k₁.trans (hk₁_le_k₃.trans (Finset.mem_Ico.mp hj).1))])
      have hprod_nn : 0 ≤ Q_d := Finset.prod_nonneg fun j hj ↦ by
        linarith [hrho_lt1 j (hk₀_le_k₁.trans (hk₁_le_k₃.trans (Finset.mem_Ico.mp hj).1))]
      calc
        B₃ ^ 2 * Q_d ≤ ((2 : ℝ) ^ (-(d : ℝ)) * Q_inv * sigma X μ (2 ^ (k₃ + d)) ^ 2) * Q_d :=
              mul_le_mul_of_nonneg_right h1 hprod_nn
        _ = (2 : ℝ) ^ (-(d : ℝ)) * sigma X μ (2 ^ (k₃ + d)) ^ 2 * (Q_inv * Q_d) := by ring
        _ = (2 : ℝ) ^ (-(d : ℝ)) * sigma X μ (2 ^ (k₃ + d)) ^ 2 := by rw [hinv, mul_one]
    have hsplit_ico : (∏ j ∈ Finset.Icc k₀ (k₃ - 1), (1 - rhoCoeff X μ (twoStar ellUnder j))) *
        Q_d = ∏ j ∈ Finset.Icc k₀ (k₃ + d - 1), (1 - rhoCoeff X μ (twoStar ellUnder j)) := by
      have hk₀_le_k₃ : k₀ ≤ k₃ := hk₀_le_k₁.trans hk₁_le_k₃
      dsimp only [Q_d]
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega)]
      congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hexp_log : Real.exp (∑ i ∈ Finset.Icc k₀ (k₃ + d - 1),
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) =
        ∏ j ∈ Finset.Icc k₀ (k₃ + d - 1), (1 - rhoCoeff X μ (twoStar ellUnder j)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j hj ↦ Real.exp_log (by
        linarith [hrho_lt1 j (Finset.mem_Icc.mp hj).1])
    have hpow_kd : (2 : ℝ) ^ (-(k₃ : ℝ)) * (2 : ℝ) ^ (((k₃ + d : ℕ) : ℝ)) = (2 : ℝ) ^ (d : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have hcancel_d : (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    rw [hexp_log]
    let P₀ : ℝ := ∏ j ∈ Finset.Icc k₀ (k₃ - 1), (1 - rhoCoeff X μ (twoStar ellUnder j))
    have hprod0_nn : 0 ≤ P₀ :=
      Finset.prod_nonneg fun j hj ↦ by linarith [hrho_lt1 j (Finset.mem_Icc.mp hj).1]
    have hle1 : P₀ ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ by linarith [hrho_lt1 j (Finset.mem_Icc.mp hj).1])
        (fun j _ ↦ by linarith [rhoCoeff_nonneg X μ (twoStar ellUnder j)])
    calc
      (B₃ ^ 2 * (2 : ℝ) ^ (-(k₃ : ℝ)) * P₀) * (2 : ℝ) ^ ((k₃ + d : ℕ) : ℝ) *
          ∏ j ∈ Finset.Icc k₀ (k₃ + d - 1), (1 - rhoCoeff X μ (twoStar ellUnder j))
          = P₀ ^ 2 * ((2 : ℝ) ^ (-(k₃ : ℝ)) * (2 : ℝ) ^ ((k₃ + d : ℕ) : ℝ)) *
              (B₃ ^ 2 * ∏ j ∈ Finset.Ico k₃ (k₃ + d),
                (1 - rhoCoeff X μ (twoStar ellUnder j))) := by
            dsimp only [P₀]; rw [← hsplit_ico]; ring
      _ ≤ P₀ ^ 2 * (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (-(d : ℝ)) * sigma X μ (2 ^ (k₃ + d)) ^ 2) := by
            rw [hpow_kd]; have := sq_nonneg P₀; gcongr
      _ = P₀ ^ 2 * ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(d : ℝ))) * sigma X μ (2 ^ (k₃ + d)) ^ 2 := by
            ring
      _ ≤ sigma X μ (2 ^ (k₃ + d)) ^ 2 := by
            rw [hcancel_d, mul_one]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hprod0_nn hle1)
  -- Interpolate from 2^r to general n ≥ 2^{k₀}
  obtain ⟨N_mono, hN_mono⟩ := ibragimov_variance_almost_mono hX.measurable hX.stationary
    hX.memLp_two hX.isRhoMixing hX.variance_tendsto_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  let c_dyad : ℝ := B₃ ^ 2 * (2 : ℝ) ^ (-(k₃ : ℝ)) *
    ∏ j ∈ Finset.Icc k₀ (k₃ - 1), (1 - rhoCoeff X μ (twoStar ellUnder j))
  have hc_dyad_pos : 0 < c_dyad := by
    have hprod_pos : 0 < ∏ j ∈ Finset.Icc k₀ (k₃ - 1), (1 - rhoCoeff X μ (twoStar ellUnder j)) :=
      Finset.prod_pos fun j hj ↦ by linarith [hrho_lt1 j (Finset.mem_Icc.mp hj).1]
    dsimp only [c_dyad]; positivity
  let N_cut : ℕ := max (max (2 ^ k₀) (2 ^ k₃)) (2 * N_mono + 2)
  have hN_cut_ge : 2 ^ k₀ ≤ N_cut := (le_max_left _ _).trans (le_max_left _ _)
  let c_fin : ℝ := (Finset.Icc (2 ^ k₀) N_cut).inf'
    (Finset.nonempty_Icc.mpr hN_cut_ge) fun m ↦ sigma X μ m ^ 2 / (m : ℝ)
  have hc_fin_pos : 0 < c_fin := (Finset.lt_inf'_iff _).mpr fun m hm ↦ by
    have hm1 : 1 ≤ m := (Nat.one_le_pow k₀ 2 (by norm_num)).trans (Finset.mem_Icc.mp hm).1
    exact div_pos (sq_pos_of_pos (hX.sigma_pos hm1)) (Nat.cast_pos.mpr hm1)
  let c₂' : ℝ := min (c_dyad / 4) c_fin
  refine ⟨c₂', lt_min (by positivity) hc_fin_pos, fun n hn ↦ ?_⟩
  by_cases hn_le : n ≤ N_cut
  · have h1 : c₂' ≤ sigma X μ n ^ 2 / (n : ℝ) := (min_le_right _ _).trans
      (Finset.inf'_le (fun m ↦ sigma X μ m ^ 2 / (m : ℝ)) (Finset.mem_Icc.mpr ⟨hn, hn_le⟩))
    rw [le_div_iff₀ (Nat.cast_pos.mpr ((Nat.one_le_pow k₀ 2 (by norm_num)).trans hn))] at h1
    have hexp_le1 : Real.exp (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun i hi ↦ Real.log_nonpos
        (by linarith [hrho_lt1 i (Finset.mem_Icc.mp hi).1])
        (by linarith [rhoCoeff_nonneg X μ (twoStar ellUnder i)]))
    calc
      c₂' * (n : ℝ) * Real.exp (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
          Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
          ≤ c₂' * (n : ℝ) * 1 := by gcongr
      _ ≤ sigma X μ n ^ 2 := by linarith
  · rw [not_le] at hn_le
    set r : ℕ := intPart (log2 (n : ℝ))
    have hn1 : 1 ≤ n := (Nat.one_le_pow k₀ 2 (by norm_num)).trans hn
    have h2r_le : 2 ^ r ≤ n := two_pow_intPart_log2_le hn1
    have hn_lt : n < 2 ^ (r + 1) := lt_two_pow_intPart_log2_succ hn1
    have hr_ge_k₃ : k₃ ≤ r := by
      by_contra hlt; rw [not_le] at hlt
      have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt
      have hcut : 2 ^ k₃ ≤ N_cut := (le_max_right _ _).trans (le_max_left _ _)
      omega
    have h2r_ge_N : N_mono ≤ 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
      dsimp only [N_cut] at hn_le; omega
    have hmono := hN_mono (2 ^ r) n h2r_ge_N h2r_le
    rw [← sq_sigma, ← sq_sigma] at hmono
    have hdy := hdyad_lo r hr_ge_k₃
    have hexp_le : Real.exp (∑ i ∈ Finset.Icc k₀ r,
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤
        Real.exp (∑ i ∈ Finset.Icc k₀ (r - 1),
          Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := Real.exp_le_exp.mpr
      (Finset.sum_le_sum_of_subset_of_nonpos (Finset.Icc_subset_Icc_right (by omega))
        fun i hi _ ↦ Real.log_nonpos (by linarith [hrho_lt1 i (Finset.mem_Icc.mp hi).1])
          (by linarith [rhoCoeff_nonneg X μ (twoStar ellUnder i)]))
    have hn_le_2r : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (r : ℝ) := by
      have h1 : (n : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt.le
      rwa [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast] at h1
    have hc₂'_le : c₂' ≤ c_dyad / 4 := min_le_left _ _
    calc
      c₂' * (n : ℝ) * Real.exp (∑ i ∈ Finset.Icc k₀ r,
          Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
          ≤ (c_dyad / 4) * (2 * (2 : ℝ) ^ (r : ℝ)) * Real.exp (∑ i ∈ Finset.Icc k₀ (r - 1),
              Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
              have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; gcongr
      _ = (1 / 2) * (c_dyad * (2 : ℝ) ^ (r : ℝ) * Real.exp (∑ i ∈ Finset.Icc k₀ (r - 1),
            Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))) := by ring
      _ ≤ (1 / 2) * sigma X μ (2 ^ r) ^ 2 := by gcongr
      _ ≤ sigma X μ n ^ 2 := by linarith

end VarianceLowerBound

end Papers.arxiv_2609_04638
