module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Goldar, Zhen Qin, Zhihui Zhu,
   Zhe-Xuan Gong, Michael B. Wakin, "An Exponential Advantage for Adaptive Tomography of
   Structured States under Pauli Basis Measurements", arXiv:2604.26043,
   https://arxiv.org/abs/2604.26043. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26043.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_26043.AdaptiveUpper
import Papers.arxiv_2604_26043.NonAdaptiveLower
import Papers.arxiv_2604_26043.PrefixFamily

/-!
# Concrete Polynomial-versus-Exponential Separation (`arXiv:2604.26043`, Corollary 1)

This module instantiates Theorem 1 (`thm_adaptive_prefix`) and Theorem 2
(`thm_nonad_lb_full_small_alpha`) with the concrete parameter choice
$\alpha = \varepsilon / 4$, $\beta_k = \varepsilon / (4(n - 1))$ ($k = 1, \dots, n - 1$) from
Corollary 1 (`cor:adaptive_nonadaptive_separation`, `main.tex:257-292`, `843-887`, `1463-1494`) of
`arXiv:2604.26043`.

## Main definitions

* `sepAlpha`, `sepBeta`: the concrete coefficients $\alpha = \varepsilon / 4$ and
  $\beta_k = \varepsilon / (4(n - 1))$.

## Main results

* `cor_adaptive_nonadaptive_separation` (Corollary 1, `cor:adaptive_nonadaptive_separation`):
  with universal constants $C = 1152 > 0$ and $c = 1/16 > 0$, for every $n \ge 1$,
  $\varepsilon \in (0, 1)$, and $\eta \in (0, 1/4]$:
  - the family $\mathcal{F}_n(\alpha, \beta)$ is physical and lies at trace-distance scale
    $\Theta(\varepsilon)$ from the maximally mixed state ($\frac{\varepsilon}{8} \le
    \frac{1}{2}\|\rho_b - 2^{-n} I\|_1 \le \frac{\varepsilon}{4}$);
  - (i) there exists an adaptive protocol using at most $C n^3 \varepsilon^{-2} \log(n/\eta)$
    copies that succeeds (identifying $b^\star$ and outputting $\widehat\rho = \rho_{b^\star}$)
    with probability at least $1 - \eta$ for every state in the family;
  - (ii) every $(c\varepsilon, \eta)$-accurate non-adaptive protocol over the same family must
    use at least $c \cdot 3^{n-1} \varepsilon^{-2} \log(1/\eta)$ copies.
-/

public section

namespace Papers.arxiv_2604_26043

open Finset Cslib.Quantum
open scoped BigOperators

/-- Concrete final-depth coefficient $\alpha = \varepsilon / 4$ from Corollary 1. -/
noncomputable def sepAlpha (ε : ℝ) : ℝ := ε / 4

/-- Concrete intermediate-depth coefficients $\beta_k = \varepsilon / (4(n - 1))$ from Corollary 1.
(Vacuously empty when `n = 1`.) -/
noncomputable def sepBeta (n : ℕ) (ε : ℝ) : Fin (n - 1) → ℝ :=
  fun _ => ε / (4 * ((n - 1 : ℕ) : ℝ))

/-- Physicality of the concrete separation family for all $n \ge 1$ and $\varepsilon \in (0, 1)$.
-/
theorem sepFamily_physical {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPhysicalFamily (sepAlpha ε) (sepBeta n ε) := by
  apply lem_prefix_family_physicality hn
  have hsum_beta : ∑ k : Fin (n - 1), |sepBeta n ε k| ≤ ε / 4 := by
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : ∑ k : Fin (1 - 1), |sepBeta 1 ε k| = 0 := by simp
      linarith
    · have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm : ∀ k : Fin (n - 1), |sepBeta n ε k| = ε / (4 * ((n - 1 : ℕ) : ℝ)) := fun _ =>
        abs_of_pos (by unfold sepBeta; positivity)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hnm1.ne'
      have heq : ((n - 1 : ℕ) : ℝ) * (ε / (4 * ((n - 1 : ℕ) : ℝ))) = ε / 4 := by
        field_simp [hne]
      linarith
  have hα : |sepAlpha ε| = ε / 4 := abs_of_pos (by unfold sepAlpha; positivity)
  linarith

/-- **Corollary 1** (`cor:adaptive_nonadaptive_separation`, `main.tex:257-292`):
concrete polynomial-versus-exponential separation between adaptive and non-adaptive single-copy
product-Pauli tomography over the prefix/tree family $\mathcal{F}_n(\alpha, \beta)$ with
$\alpha = \varepsilon / 4$ and $\beta_k = \varepsilon / (4(n - 1))$. -/
theorem cor_adaptive_nonadaptive_separation :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n : ℕ} (_hn : 1 ≤ n) {ε η : ℝ},
        0 < ε → ε < 1 → 0 < η → η ≤ 1 / 4 →
        ∃ (hphys : IsPhysicalFamily (sepAlpha ε) (sepBeta n ε)),
          (∀ b : BasisString n,
            ε / 8 ≤ traceDistance (prefixState (sepAlpha ε) (sepBeta n ε) b) (maxMixedState n) ∧
            traceDistance (prefixState (sepAlpha ε) (sepBeta n ε) b) (maxMixedState n) ≤ ε / 4) ∧
          (∃ (M_ad : ℕ) (P_ad : AdaptiveProtocol n M_ad (QubitMatrix n)),
            (M_ad : ℝ) ≤ C * (n : ℝ) ^ 3 * ε⁻¹ ^ 2 * Real.log ((n : ℝ) / η) ∧
            P_ad.IsAccurate (sepAlpha ε) (sepBeta n ε) hphys 0 η ∧
            ∀ ε' : ℝ, 0 < ε' → P_ad.IsAccurate (sepAlpha ε) (sepBeta n ε) hphys ε' η) ∧
          (∀ (M_nonad : ℕ) (P_nonad : NonAdaptiveProtocol n M_nonad (QubitMatrix n)),
            P_nonad.IsAccurate (sepAlpha ε) (sepBeta n ε) hphys (c * ε) η →
            c * (3 : ℝ) ^ (n - 1) * ε⁻¹ ^ 2 * Real.log (1 / η) ≤ (M_nonad : ℝ)) := by
  refine ⟨1152, 1 / 16, by norm_num, by norm_num, ?_⟩
  intro n hn ε η hε0 hε1 hη0 hη4
  have hphys : IsPhysicalFamily (sepAlpha ε) (sepBeta n ε) := sepFamily_physical hn hε0 hε1
  have hsum_beta_le : ∑ k : Fin (n - 1), |sepBeta n ε k| ≤ ε / 4 := by
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : ∑ k : Fin (1 - 1), |sepBeta 1 ε k| = 0 := by simp
      linarith
    · have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm : ∀ k : Fin (n - 1), |sepBeta n ε k| = ε / (4 * ((n - 1 : ℕ) : ℝ)) := fun _ =>
        abs_of_pos (by unfold sepBeta; positivity)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hnm1.ne'
      have heq : ((n - 1 : ℕ) : ℝ) * (ε / (4 * ((n - 1 : ℕ) : ℝ))) = ε / 4 := by
        field_simp [hne]
      linarith
  have hα_abs : |sepAlpha ε| = ε / 4 := abs_of_pos (by unfold sepAlpha; positivity)
  have hα_ne : sepAlpha ε ≠ 0 := by unfold sepAlpha; positivity
  have hβ_ne : ∀ k : Fin (n - 1), sepBeta n ε k ≠ 0 := fun k => by
    have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)
    unfold sepBeta
    positivity
  refine ⟨hphys, ?_, ?_, ?_⟩
  · -- Trace-distance scale Θ(ε) from the maximally mixed state
    intro b
    have hbd := traceDistance_prefixState_maxMixed_bounds hn (sepAlpha ε) (sepBeta n ε) b
    rw [hα_abs] at hbd
    exact ⟨by linarith [hbd.1], by linarith [hbd.2, hsum_beta_le]⟩
  · -- (i) Adaptive upper bound: M_ad ≤ 1152 * n^3 * ε^{-2} * log(n / η)
    obtain ⟨M_ad, P_ad, hM_ad, hacc0, haccEps⟩ :=
      cor_adaptive_prefix_tomography hn hα_ne hβ_ne hphys hη0 (by linarith : η < 1)
    refine ⟨M_ad, P_ad, ?_, hacc0, haccEps⟩
    have hsum_inv_sq :
        (∑ k : Fin (n - 1), (sepBeta n ε k)⁻¹ ^ 2) + (sepAlpha ε)⁻¹ ^ 2 ≤
          16 * (n : ℝ) ^ 3 * ε⁻¹ ^ 2 := by
      have hα_inv : (sepAlpha ε)⁻¹ ^ 2 = 16 * ε⁻¹ ^ 2 := by
        unfold sepAlpha
        field_simp [hε0.ne']
        ring
      have hβ_sum :
          ∑ k : Fin (n - 1), (sepBeta n ε k)⁻¹ ^ 2 =
            16 * ((n - 1 : ℕ) : ℝ) ^ 3 * ε⁻¹ ^ 2 := by
        by_cases hn1 : n = 1
        · subst hn1
          simp
        · have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hterm : ∀ k : Fin (n - 1),
              (sepBeta n ε k)⁻¹ ^ 2 = 16 * ((n - 1 : ℕ) : ℝ) ^ 2 * ε⁻¹ ^ 2 := fun _ => by
            unfold sepBeta
            field_simp [hε0.ne', hnm1_ne]
            ring
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      rw [hα_inv, hβ_sum]
      have hcube : ((n - 1 : ℕ) : ℝ) ^ 3 + 1 ≤ (n : ℝ) ^ 3 := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        rw [hsub]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have h16 : (0 : ℝ) ≤ 16 * ε⁻¹ ^ 2 := by positivity
      nlinarith
    have hlog_cmp : Real.log (6 * (n : ℝ) / η) ≤ 3 * Real.log ((n : ℝ) / η) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h6_split : Real.log (6 * (n : ℝ) / η) = Real.log 6 + Real.log ((n : ℝ) / η) := by
        rw [show 6 * (n : ℝ) / η = 6 * ((n : ℝ) / η) by ring,
          Real.log_mul (by norm_num) (by positivity)]
      have hlog4_le : Real.log 4 ≤ Real.log ((n : ℝ) / η) := by
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ hη0]
        linarith
      have hlog6_le : Real.log 6 ≤ 2 * Real.log 4 := by
        rw [show (2 : ℝ) * Real.log 4 = Real.log (4 ^ 2) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hlog_nn : 0 ≤ Real.log (6 * (n : ℝ) / η) := by
      apply Real.log_nonneg
      rw [one_le_div hη0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsum_nn : 0 ≤ (∑ k : Fin (n - 1), (sepBeta n ε k)⁻¹ ^ 2) + (sepAlpha ε)⁻¹ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    calc
      (M_ad : ℝ)
          ≤ 24 * Real.log (6 * (n : ℝ) / η) *
              ((∑ k : Fin (n - 1), (sepBeta n ε k)⁻¹ ^ 2) + (sepAlpha ε)⁻¹ ^ 2) := hM_ad
      _ ≤ 24 * (3 * Real.log ((n : ℝ) / η)) * (16 * (n : ℝ) ^ 3 * ε⁻¹ ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_cmp (by norm_num : (0 : ℝ) ≤ 24)) hsum_nn
            have h2 := mul_le_mul_of_nonneg_left hsum_inv_sq
              (by
                have hlog_pos : 0 ≤ Real.log ((n : ℝ) / η) := by
                  apply Real.log_nonneg
                  rw [one_le_div hη0]
                  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  linarith
                positivity : 0 ≤ 24 * (3 * Real.log ((n : ℝ) / η)))
            exact h1.trans h2
      _ = 1152 * (n : ℝ) ^ 3 * ε⁻¹ ^ 2 * Real.log ((n : ℝ) / η) := by ring
  · -- (ii) Non-adaptive lower bound: M_nonad ≥ (1/16) * 3^{n-1} * ε^{-2} * log(1 / η)
    intro M_nonad P_nonad hacc
    have hacc' : P_nonad.IsAccurate (sepAlpha ε) (sepBeta n ε) hphys
        ((1 / 4 : ℝ) * |sepAlpha ε|) η := by
      have hEq : (1 / 4 : ℝ) * |sepAlpha ε| = (1 / 16 : ℝ) * ε := by
        rw [hα_abs]
        ring
      rwa [hEq]
    have hδsum : ∑ k : Fin (n - 1), |sepBeta n ε k| ≤ 1 - (3 / 4 : ℝ) := by linarith
    have hαδ : |sepAlpha ε| ≤ (3 / 4 : ℝ) / 2 := by
      rw [hα_abs]
      linarith
    have hlb := (thm_nonad_lb_full_small_alpha hn hη0 hη4 (by norm_num : (0 : ℝ) < 3 / 4)
      hα_ne hαδ hphys hδsum P_nonad hacc').2
    have hα_sq : (sepAlpha ε) ^ 2 = ε ^ 2 / 16 := by
      unfold sepAlpha
      ring
    rw [hα_sq] at hlb
    have hrew :
        (1 / 8 : ℝ) * (3 / 4 : ℝ) * ((3 : ℝ) ^ (n - 1) / (ε ^ 2 / 16)) * Real.log (1 / η) =
          (3 / 2 : ℝ) * (3 : ℝ) ^ (n - 1) * ε⁻¹ ^ 2 * Real.log (1 / η) := by
      rw [inv_pow]
      field_simp [hε0.ne']
      ring
    rw [hrew] at hlb
    have hlog_nn : 0 ≤ Real.log (1 / η) := by
      apply Real.log_nonneg
      rw [one_le_div hη0]
      linarith
    have hprod_nn : 0 ≤ (3 : ℝ) ^ (n - 1) * ε⁻¹ ^ 2 * Real.log (1 / η) := by positivity
    nlinarith

end Papers.arxiv_2604_26043
