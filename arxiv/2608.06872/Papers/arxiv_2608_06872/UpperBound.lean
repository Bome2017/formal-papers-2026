module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06872.MaximalLottery

import PaperLib.Probability.Concentration.KmtEmpiricalBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2608_06872.QuantileCoupling

/-!
# Sparse Approximate Maximal Lotteries and Dominating Sets (Theorem 5.1 & Theorem 1.1)

This module proves Theorem 5.1 (`\label{thm:apx-ml}`, Section 5, lines 381–384) and Theorem 1.1
(`\label{thm:ub}`, Section 1, lines 103–106) of Moses Charikar, Prasanna Ramakrishnan, and Kangning
Wang, *Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`), directly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **KMT relative overhead (`apxMlError`, `tendsto_apxMlError_nhds_zero`,
   `tendsto_apxMlError_nhdsGT_zero`)**:
   Bounding the KMT `O(log t / √t)` coupling term against the fourth-root tail `A₀ / t ^ (1/4)`
   for `t ≥ 1` yields an explicit universal `o(1)` overhead `apxMlError ε` with
   `lim_{ε → 0⁺} apxMlError ε = 0`.
2. **Theorem 5.1 (`thm_apx_ml`, `thm_apx_ml_eventually`)**:
   Combining maximal-lottery existence (`Election.exists_isMaximalLottery`) with voter-order
   quantile coupling (`voterMaxDeviation_bound`) and the exact expected one-sided Brownian bridge
   supremum `√(π / 8)` (`IsBrownianReal.integral_sSup_brownianBridge`) proves that every finite
   election with nonempty candidate and voter sets has an $\varepsilon$-approximate maximal lottery
   `D : Convexity.StdSimplex ℝ C` of support size at most `(1 + apxMlError ε) * (π / (8 * ε ^ 2))`.
3. **Theorem 1.1 (`thm_ub`, `thm_ub_eventually`)**:
   Taking `S = D.weights.support` via
   `exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery` produces a
   $(\tfrac{1}{2} - \varepsilon)$-dominating set of size at most
   `(1 + apxMlError ε) * (π / (8 * ε ^ 2))`.

## Main declarations

- `Papers.arxiv_2608_06872.apxMlError`,
  `Papers.arxiv_2608_06872.tendsto_apxMlError_nhds_zero`,
  `Papers.arxiv_2608_06872.tendsto_apxMlError_nhdsGT_zero`
- `Papers.arxiv_2608_06872.thm_apx_ml`,
  `Papers.arxiv_2608_06872.thm_apx_ml_eventually`,
  `Papers.arxiv_2608_06872.thm_ub`,
  `Papers.arxiv_2608_06872.thm_ub_eventually`

## Source correspondence

- `main.tex` (`arXiv:2608.06872v1`):
  - Section 1, Theorem 1.1 (`\label{thm:ub}`, lines 103–106): `thm_ub`, `thm_ub_eventually`.
  - Section 5, Theorem 5.1 (`\label{thm:apx-ml}`, lines 381–384):
    `thm_apx_ml`, `thm_apx_ml_eventually`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06872

open Filter ProbabilityTheory
open scoped Topology

universe u v

private noncomputable def kmtConstC : ℝ :=
  Classical.choose komlos_major_tusnady_empirical_bridge_integral_le

private lemma kmtConstC_pos : 0 < kmtConstC :=
  (Classical.choose_spec komlos_major_tusnady_empirical_bridge_integral_le).1

private noncomputable def kmtConstK : ℝ :=
  Classical.choose (Classical.choose_spec komlos_major_tusnady_empirical_bridge_integral_le).2

private lemma kmtConstK_pos : 0 < kmtConstK :=
  (Classical.choose_spec
    (Classical.choose_spec komlos_major_tusnady_empirical_bridge_integral_le).2).1

private noncomputable def kmtConstLam : ℝ :=
  Classical.choose
    (Classical.choose_spec
      (Classical.choose_spec komlos_major_tusnady_empirical_bridge_integral_le).2).2

private lemma kmtConstLam_pos : 0 < kmtConstLam :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec komlos_major_tusnady_empirical_bridge_integral_le).2).2).1

private noncomputable def kmtConstA0 : ℝ :=
  4 * kmtConstC + kmtConstK / kmtConstLam

private lemma kmtConstA0_pos : 0 < kmtConstA0 := by
  have hC := kmtConstC_pos
  have hK := kmtConstK_pos
  have hLam := kmtConstLam_pos
  dsimp [kmtConstA0]
  positivity

private noncomputable def apxMlBridgeMean : ℝ :=
  Real.sqrt (Real.pi / 8)

private lemma apxMlBridgeMean_pos : 0 < apxMlBridgeMean :=
  Real.sqrt_pos.mpr (div_pos Real.pi_pos (by norm_num))

private lemma apxMlBridgeMean_sq : apxMlBridgeMean ^ 2 = Real.pi / 8 :=
  Real.sq_sqrt (div_pos Real.pi_pos (by norm_num)).le

private noncomputable def apxMlDelta (ε : ℝ) : ℝ :=
  (kmtConstA0 / apxMlBridgeMean) * Real.sqrt (ε / apxMlBridgeMean)

private lemma apxMlDelta_pos {ε : ℝ} (hε : 0 < ε) : 0 < apxMlDelta ε := by
  have hA := kmtConstA0_pos
  have hB := apxMlBridgeMean_pos
  dsimp [apxMlDelta]
  positivity

/-- Explicit `o(1)` relative overhead function for the support-size upper bound
`(1 + apxMlError ε) * (π / (8 * ε ^ 2))` in Theorem 5.1 and Theorem 1.1. -/
def apxMlError (ε : ℝ) : ℝ :=
  2 * apxMlDelta ε + (apxMlDelta ε) ^ 2 + 8 * ε ^ 2 / Real.pi

private lemma apxMlError_eq (ε : ℝ) :
    apxMlError ε = 2 * apxMlDelta ε + (apxMlDelta ε) ^ 2 + 8 * ε ^ 2 / Real.pi :=
  rfl

/-- As $\varepsilon \to 0$, `apxMlError ε` tends to `0`. -/
theorem tendsto_apxMlError_nhds_zero : Tendsto apxMlError (𝓝 0) (𝓝 0) := by
  have hfun :
      apxMlError = fun ε ↦ 2 * apxMlDelta ε + (apxMlDelta ε) ^ 2 + 8 * ε ^ 2 / Real.pi :=
    funext apxMlError_eq
  have hcont : Continuous apxMlError := by
    rw [hfun]
    dsimp [apxMlDelta]
    fun_prop
  simpa [apxMlError_eq 0, apxMlDelta] using hcont.tendsto 0

/-- As $\varepsilon \to 0^+$, `apxMlError ε` tends to `0`. -/
theorem tendsto_apxMlError_nhdsGT_zero : Tendsto apxMlError (𝓝[>] 0) (𝓝 0) :=
  tendsto_apxMlError_nhds_zero.mono_left nhdsWithin_le_nhds

private lemma kmt_log_tail_le_fourth_root {t : ℕ} (ht : 1 ≤ t) :
    (kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam) / Real.sqrt (t : ℝ) ≤
      kmtConstA0 / Real.sqrt (Real.sqrt (t : ℝ)) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hsqrt1 : 1 ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht1
  let q : ℝ := Real.sqrt (Real.sqrt (t : ℝ))
  have hq1 : 1 ≤ q := by
    dsimp [q]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hsqrt1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q ^ 2 = Real.sqrt (t : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = (t : ℝ) := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (t : ℝ)) ^ 2 := by rw [hq2]
      _ = (t : ℝ) := Real.sq_sqrt (by positivity)
  have hlog_le : Real.log (t : ℝ) ≤ 4 * q := by
    rw [← hq4, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    push_cast
    linarith
  have hC := kmtConstC_pos
  have hK := kmtConstK_pos
  have hLam := kmtConstLam_pos
  have hnum : kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam ≤ kmtConstA0 * q := by
    have hK_le : kmtConstK / kmtConstLam ≤ (kmtConstK / kmtConstLam) * q :=
      le_mul_of_one_le_right (by positivity) hq1
    dsimp [kmtConstA0]
    nlinarith
  rw [← hq2, Real.sqrt_sq hq_pos.le, div_le_div_iff₀ (pow_pos hq_pos 2) hq_pos]
  calc (kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam) * q
      ≤ (kmtConstA0 * q) * q := mul_le_mul_of_nonneg_right hnum hq_pos.le
    _ = kmtConstA0 * q ^ 2 := by ring

/-- **Theorem 5.1 (`\label{thm:apx-ml}`, Section 5, lines 381–384 of `arXiv:2608.06872v1`)**:
In every finite election `E` with nonempty candidate and voter sets and for every $\varepsilon > 0$,
there exists a distribution `D : Convexity.StdSimplex ℝ C` with support size at most
`(1 + apxMlError ε) * (π / (8 * ε ^ 2))` (`(1 + o(1)) * π / (8 * ε ^ 2)`) such that
$\mathbb{E}_{b \sim D}[\tfrac{1}{n}|a \succ b|] \le \frac{1}{2} + \varepsilon$ for every candidate
`a : C`. -/
theorem thm_apx_ml :
    Tendsto apxMlError (𝓝[>] 0) (𝓝 0) ∧
      ∀ {C : Type u} {V : Type v} [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]
        (E : Election C V) {ε : ℝ}, 0 < ε →
        ∃ D : Convexity.StdSimplex ℝ C,
          (D.weights.support.card : ℝ) ≤ (1 + apxMlError ε) * (Real.pi / (8 * ε ^ 2)) ∧
            E.IsApproxMaximalLottery ε D := by
  refine ⟨tendsto_apxMlError_nhdsGT_zero, fun {C V} _ _ _ _ E {ε} hε ↦ ?_⟩
  obtain ⟨Dstar, hDstar⟩ := E.exists_isMaximalLottery
  have hspec := Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec komlos_major_tusnady_empirical_bridge_integral_le).2).2
  obtain ⟨Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, _, hkmt_int⟩ := hspec.2
  let u0 : ℝ := apxMlBridgeMean / ε
  have hB := apxMlBridgeMean_pos
  have hA := kmtConstA0_pos
  have hu0_pos : 0 < u0 := div_pos hB hε
  let δ : ℝ := apxMlDelta ε
  have hδ_pos : 0 < δ := apxMlDelta_pos hε
  let target : ℝ := (u0 * (1 + δ)) ^ 2
  have htarget_pos : 0 < target := by dsimp [target]; positivity
  let t : ℕ := Nat.ceil target
  have ht_pos : 0 < t := Nat.ceil_pos.mpr htarget_pos
  have ht_ge_one : 1 ≤ t := ht_pos
  have ht_ge_target : target ≤ (t : ℝ) := Nat.le_ceil target
  have hsqrt_t_ge : u0 * (1 + δ) ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_sq (by dsimp [u0]; positivity : 0 ≤ u0 * (1 + δ))]
    exact Real.sqrt_le_sqrt ht_ge_target
  have hu0_sq_le_t : u0 ^ 2 ≤ (t : ℝ) := by
    have h1 : u0 ≤ u0 * (1 + δ) := le_mul_of_one_le_right hu0_pos.le (by linarith)
    have h2 : u0 ^ 2 ≤ target := sq_le_sq' (by linarith) h1
    exact h2.trans ht_ge_target
  have hq_ge : Real.sqrt u0 ≤ Real.sqrt (Real.sqrt (t : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.sqrt_sq hu0_pos.le]
    exact Real.sqrt_le_sqrt hu0_sq_le_t
  have hA_div_eq : kmtConstA0 / Real.sqrt u0 = apxMlBridgeMean * δ := by
    have hu0_ne : u0 ≠ 0 := hu0_pos.ne'
    have hB_ne : apxMlBridgeMean ≠ 0 := hB.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    have hinv : (Real.sqrt u0)⁻¹ = Real.sqrt (ε / apxMlBridgeMean) := by
      rw [← Real.sqrt_inv]
      congr 1
      dsimp [u0]
      rw [inv_div]
    calc kmtConstA0 / Real.sqrt u0
        = kmtConstA0 * (Real.sqrt u0)⁻¹ := div_eq_mul_inv _ _
      _ = apxMlBridgeMean *
            ((kmtConstA0 / apxMlBridgeMean) * Real.sqrt (ε / apxMlBridgeMean)) := by
          rw [hinv]
          field_simp [hB_ne]
      _ = apxMlBridgeMean * δ := rfl
  have hkmt_tail_le :
      (kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam) / Real.sqrt (t : ℝ) ≤
        apxMlBridgeMean * δ := by
    refine (kmt_log_tail_le_fourth_root ht_ge_one).trans ?_
    refine (div_le_div_of_nonneg_left hA.le (Real.sqrt_pos.mpr hu0_pos) hq_ge).trans_eq hA_div_eq
  have herr_le :
      (apxMlBridgeMean +
          (kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam) / Real.sqrt (t : ℝ)) /
            Real.sqrt (t : ℝ) ≤ ε := by
    have hnum_le :
        apxMlBridgeMean +
            (kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam) / Real.sqrt (t : ℝ) ≤
          apxMlBridgeMean * (1 + δ) := by
      linarith
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht_pos)
    have h1 :
        (apxMlBridgeMean +
            (kmtConstC * Real.log (t : ℝ) + kmtConstK / kmtConstLam) / Real.sqrt (t : ℝ)) /
              Real.sqrt (t : ℝ) ≤
          (apxMlBridgeMean * (1 + δ)) / (u0 * (1 + δ)) := by
      refine (div_le_div_of_nonneg_right hnum_le hsqrt_pos.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_t_ge
    have h2 : (apxMlBridgeMean * (1 + δ)) / (u0 * (1 + δ)) = ε := by
      have h1δ : (1 + δ) ≠ 0 := by linarith
      have hB_ne : apxMlBridgeMean ≠ 0 := hB.ne'
      have hε_ne : ε ≠ 0 := hε.ne'
      dsimp [u0]
      field_simp [h1δ, hB_ne, hε_ne]
    exact h1.trans_eq h2
  obtain ⟨b₀, hb₀⟩ :=
    voterMaxDeviation_bound E Dstar hU_indep hU_law hW t ht_ge_one kmtConstC kmtConstK kmtConstLam
      (hkmt_int t ht_ge_one)
  let D : Convexity.StdSimplex ℝ C := empiricalSimplex t ht_pos b₀
  refine ⟨D, ?_, fun a ↦ ?_⟩
  · have ht_lt : (t : ℝ) < target + 1 := Nat.ceil_lt_add_one htarget_pos.le
    have hcard_le : (D.weights.support.card : ℝ) ≤ (t : ℝ) :=
      Nat.cast_le.mpr (empiricalSimplex_support_card_le t ht_pos b₀)
    have hu0_sq_eq : u0 ^ 2 = Real.pi / (8 * ε ^ 2) := by
      dsimp [u0]
      rw [div_pow, apxMlBridgeMean_sq]
      ring
    have htarget_eq :
        target + 1 = (1 + apxMlError ε) * (Real.pi / (8 * ε ^ 2)) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hε_ne : ε ≠ 0 := hε.ne'
      calc target + 1
          = u0 ^ 2 * (1 + δ) ^ 2 + 1 := by dsimp [target]; ring
        _ = (Real.pi / (8 * ε ^ 2)) * (1 + δ) ^ 2 + 1 := by rw [hu0_sq_eq]
        _ = (1 + (2 * δ + δ ^ 2 + 8 * ε ^ 2 / Real.pi)) * (Real.pi / (8 * ε ^ 2)) := by
            field_simp [hpi_ne, hε_ne]
            ring
        _ = (1 + apxMlError ε) * (Real.pi / (8 * ε ^ 2)) := rfl
    exact hcard_le.trans (ht_lt.le.trans_eq htarget_eq)
  · have hDstar_a : E.expectedVoteFraction Dstar a ≤ 1 / 2 :=
      (E.isMaximalLottery_iff Dstar).mp hDstar a
    have ha_dev := hb₀ a
    have hpi_mean : Real.sqrt (Real.pi / 8) = apxMlBridgeMean := rfl
    rw [hpi_mean] at ha_dev
    linarith

/-- Eventual `(1 + η) * π / (8 * ε ^ 2)` formulation of Theorem 5.1. -/
theorem thm_apx_ml_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {C : Type u} {V : Type v} [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]
        (E : Election C V),
        ∃ D : Convexity.StdSimplex ℝ C,
          (D.weights.support.card : ℝ) ≤ (1 + η) * (Real.pi / (8 * ε ^ 2)) ∧
            E.IsApproxMaximalLottery ε D := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, apxMlError ε < η :=
    tendsto_apxMlError_nhdsGT_zero.eventually (eventually_lt_nhds hη)
  filter_upwards [hev, self_mem_nhdsWithin] with ε herr hε C V _ _ _ _ E
  have hε_pos : 0 < ε := hε
  obtain ⟨D, hcard, hD⟩ := thm_apx_ml.2 E hε_pos
  have hpos : 0 ≤ Real.pi / (8 * ε ^ 2) := by positivity
  refine ⟨D, hcard.trans ?_, hD⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hpos

/-- **Theorem 1.1 (`\label{thm:ub}`, Section 1, lines 103–106 of `arXiv:2608.06872v1`)**:
For every $\varepsilon > 0$, every finite election `E` with nonempty voter set admits
a $(\tfrac{1}{2} - \varepsilon)$-dominating set `S : Finset C` of size at most
`(1 + apxMlError ε) * (π / (8 * ε ^ 2))`, where `lim_{ε → 0⁺} apxMlError ε = 0`. -/
theorem thm_ub :
    Tendsto apxMlError (𝓝[>] 0) (𝓝 0) ∧
      ∀ {C : Type u} {V : Type v} [Fintype C] [Fintype V] [Nonempty V]
        (E : Election C V) {ε : ℝ}, 0 < ε →
        ∃ S : Finset C,
          (S.card : ℝ) ≤ (1 + apxMlError ε) * (Real.pi / (8 * ε ^ 2)) ∧
            E.IsApproxDominatingSet ε S := by
  refine ⟨tendsto_apxMlError_nhdsGT_zero, ?_⟩
  intro C _ _ _ _ E ε hε
  rcases isEmpty_or_nonempty C with hC | hC
  · have hδ := apxMlDelta_pos hε
    have herr_nonneg : 0 ≤ apxMlError ε := by
      rw [apxMlError_eq]
      positivity
    have hpi_nonneg : 0 ≤ Real.pi / (8 * ε ^ 2) := by positivity
    refine ⟨∅, ?_, fun a ↦ False.elim (hC.false a)⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) hpi_nonneg
  · exact exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery (thm_apx_ml.2 E hε)

/-- Eventual `(1 + η) * π / (8 * ε ^ 2)` formulation of Theorem 1.1. -/
theorem thm_ub_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {C : Type u} {V : Type v} [Fintype C] [Fintype V] [Nonempty V]
        (E : Election C V),
        ∃ S : Finset C,
          (S.card : ℝ) ≤ (1 + η) * (Real.pi / (8 * ε ^ 2)) ∧
            E.IsApproxDominatingSet ε S := by
  filter_upwards [thm_apx_ml_eventually hη, self_mem_nhdsWithin] with ε hε hε_pos C _ _ _ _ E
  rcases isEmpty_or_nonempty C with hC | hC
  · have hε_gt : 0 < ε := hε_pos
    have hnonneg : 0 ≤ (1 + η) * (Real.pi / (8 * ε ^ 2)) := by positivity
    refine ⟨∅, ?_, fun a ↦ False.elim (hC.false a)⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact hnonneg
  · exact exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery (hε E)

end Papers.arxiv_2608_06872
