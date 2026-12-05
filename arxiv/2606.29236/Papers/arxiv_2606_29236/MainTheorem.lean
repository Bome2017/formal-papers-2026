module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29236.Interleaving
public import Papers.arxiv_2606_29236.RadiusOneAsymptotics

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Proof of the Main Theorem and Order-of-Magnitude Corollaries

This module combines the interleaved covering sequence code $\mathcal{P}_n$ (`Interleaving.lean`),
the radius-one asymptotic bounds (`RadiusOneAsymptotics.lean`), the concatenation bound
(`Defs.lean`, Lemma 3.3), and the Hamming-ball volume asymptotic (`Defs.lean`, `eq:ball-asymptotic`)
to prove the Main Theorem (`main_v8.tex:281-294`, proof at `main_v8.tex:1108-1162`) and its exact
$\Theta_{q, R}$ order-of-magnitude corollaries (`main_v8.tex:297-302`) of Hoang Ta and Van Khu Vu,
*Near-Optimal Covering Sequences* (`arXiv:2606.29236`).

## Main declarations

* `coveringSequenceMinLength_le_interleaved_asymptotic` (`eq:L-vs-P`).
* `productLength_upper_asymptotic` (`eq:P-final`).
* `main_theorem` (Main Theorem, both $q^n / n^R$ and $q^n / V_q(n, R)$ forms).
* `coveringSequenceMinLength_isTheta_volume`, `coveringSequenceMinLength_isTheta_pow_div`
  ($\mathcal{L}_q(n, R) = \Theta_{q, R}(q^n / V_q(n, R)) = \Theta_{q, R}(q^n / n^R)$).
-/

public section

namespace Papers.arxiv_2606_29236

open Asymptotics Filter Finset TauCeti

/-! ### Step 1: Comparing $\mathcal{L}_q(n, R)$ to $P$ (`eq:L-vs-P`) -/

section MainTheoremProof

private lemma tendsto_div_nat_floor_ratio (R : ℕ) (hR : 1 ≤ R) :
    Filter.Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / ((n / R : ℕ) : ℝ))
      Filter.atTop (nhds (R : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hdiv_tendsto : Filter.Tendsto (fun n : ℕ ↦ ((n / R : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((R : ℝ)⁻¹)) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ (R : ℝ)⁻¹ - (n : ℝ)⁻¹)
        Filter.atTop (nhds ((R : ℝ)⁻¹)) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub (R : ℝ)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrem : n < R * (n / R + 1) := by
        have h1 := Nat.div_add_mod n R
        have h2 := Nat.mod_lt n hR
        nlinarith
      have hrem_r : (n : ℝ) < (R : ℝ) * (((n / R : ℕ) : ℝ) + 1) := by exact_mod_cast hrem
      have hdiv_ge : (n : ℝ) / (R : ℝ) - 1 ≤ ((n / R : ℕ) : ℝ) := by
        have h3 : (n : ℝ) / (R : ℝ) < ((n / R : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ hR_pos).mpr (by linarith)
        linarith
      calc (R : ℝ)⁻¹ - (n : ℝ)⁻¹
          = ((n : ℝ) / (R : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne', hR_pos.ne']
        _ ≤ ((n / R : ℕ) : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hdiv_ge hn_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : (R : ℝ) * ((n / R : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n R
      rw [div_le_iff₀ hn_pos]
      calc ((n / R : ℕ) : ℝ) = (R : ℝ)⁻¹ * ((R : ℝ) * ((n / R : ℕ) : ℝ)) := by
            field_simp [hR_pos.ne']
        _ ≤ (R : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hR_pos.le)
  have hsub_tendsto : Filter.Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub (1 : ℝ)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn_pos.ne']
  have hquot := hsub_tendsto.div hdiv_tendsto (inv_ne_zero hR_pos.ne')
  rw [one_div, inv_inv] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop R] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hR hn)
  have hm_pos : (0 : ℝ) < ((n / R : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hn hR)
  simp only [Pi.div_apply]
  field_simp [hn_pos.ne', hm_pos.ne']

/-- Equation (`eq:L-vs-P`): for fixed `q ≥ 2` and `R ≥ 1`, as $n \to \infty$,
$\mathcal{L}_q(n, R) \le (2 R + o_{q, R}(1)) P$. -/
theorem coveringSequenceMinLength_le_interleaved_asymptotic (q R : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hR : 1 ≤ R) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, ∀ (hn : R * (q + 1) ≤ n),
        (coveringSequenceMinLength q n R : ℝ) ≤
          (2 * (R : ℝ) + ε n) * (productLength q R n hq hn : ℝ) := by
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := numComponents_interleavedCSC_asymptotic q R hq hR
  let ε : ℕ → ℝ := fun n ↦
    ((n - 1 : ℕ) : ℝ) / ((n / R : ℕ) : ℝ) * (1 + δ n) - (R : ℝ)
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hmul := (tendsto_div_nat_floor_ratio R hR).mul (hδ_lim.const_add 1)
    have hsub := hmul.sub_const (R : ℝ)
    simpa [ε] using hsub
  refine ⟨ε, hε_lim, ?_⟩
  filter_upwards [hδ_ev, Filter.eventually_ge_atTop (max (R * (q + 1)) 1)] with n hδn hn_ge hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  have hconcat_nat := coveringSequenceMinLength_le_of_isIndexedCSC (q := q) hn1
    (isIndexedCSC_interleavedCSC q R n hq hR hn)
  rw [totalCyclicLength_interleavedCSC q R n hq hR hn] at hconcat_nat
  have hconcat : (coveringSequenceMinLength q n R : ℝ) ≤
      (R : ℝ) * (productLength q R n hq hn : ℝ) +
        ((n - 1 : ℕ) : ℝ) * (numComponents (interleavedCSC q R n hq hR hn) : ℝ) := by
    exact_mod_cast hconcat_nat
  have hD := hδn hn
  have hmul_D : ((n - 1 : ℕ) : ℝ) * (numComponents (interleavedCSC q R n hq hR hn) : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * ((1 + δ n) *
        ((productLength q R n hq hn : ℝ) / ((n / R : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
  have heq :
      (R : ℝ) * (productLength q R n hq hn : ℝ) +
        ((n - 1 : ℕ) : ℝ) * ((1 + δ n) *
          ((productLength q R n hq hn : ℝ) / ((n / R : ℕ) : ℝ))) =
      (2 * (R : ℝ) + ε n) * (productLength q R n hq hn : ℝ) := by
    dsimp only [ε]
    ring
  linarith

/-! ### Step 2: Upper bound on $P = \prod_{i=0}^{R-1} Q(\mathcal{F}_{m_i})$ (`eq:P-final`) -/

private lemma tendsto_div_nat_div_R_atTop (R : ℕ) (hR : 1 ≤ R) :
    Filter.Tendsto (fun n : ℕ ↦ n / R) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨R * b, fun n hn ↦ ?_⟩
  exact (Nat.le_div_iff_mul_le hR).mpr (by linarith)

private lemma tendsto_n_div_residueSpan (R : ℕ) (hR : 1 ≤ R) (i : Fin R) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (residueSpan R n i : ℝ))
      Filter.atTop (nhds (R : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hinv_low : Filter.Tendsto (fun n : ℕ ↦ (R : ℝ)⁻¹ - (n : ℝ)⁻¹)
      Filter.atTop (nhds ((R : ℝ)⁻¹)) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub (R : ℝ)⁻¹
  have hinv_high : Filter.Tendsto (fun n : ℕ ↦ (R : ℝ)⁻¹ + (n : ℝ)⁻¹)
      Filter.atTop (nhds ((R : ℝ)⁻¹)) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_add (R : ℝ)⁻¹
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (residueSpan R n i : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((R : ℝ)⁻¹)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_low hinv_high ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hge1 : ((n / R : ℕ) : ℝ) ≤ (residueSpan R n i : ℝ) := by
        exact_mod_cast div_le_residueSpan R n i
      have hrem : (n : ℝ) < (R : ℝ) * (((n / R : ℕ) : ℝ) + 1) := by
        have h1 := Nat.div_add_mod n R
        have h2 := Nat.mod_lt n hR
        exact_mod_cast (show n < R * (n / R + 1) by nlinarith)
      have hdiv_ge : (n : ℝ) / (R : ℝ) - 1 ≤ (residueSpan R n i : ℝ) := by
        have h3 : (n : ℝ) / (R : ℝ) < ((n / R : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ hR_pos).mpr (by linarith)
        linarith
      calc (R : ℝ)⁻¹ - (n : ℝ)⁻¹
          = ((n : ℝ) / (R : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne', hR_pos.ne']
        _ ≤ (residueSpan R n i : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hdiv_ge hn_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle1 : (residueSpan R n i : ℝ) ≤ ((n / R : ℕ) : ℝ) + 1 := by
        exact_mod_cast residueSpan_le_div_add_one R n i
      have hle2 : (R : ℝ) * ((n / R : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n R
      have hle3 : ((n / R : ℕ) : ℝ) ≤ (n : ℝ) / (R : ℝ) := (le_div_iff₀ hR_pos).mpr (by linarith)
      calc (residueSpan R n i : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) / (R : ℝ) + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
        _ = (R : ℝ)⁻¹ + (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hR_pos.ne']
  have hinv := hratio.inv₀ (inv_ne_zero hR_pos.ne')
  rw [inv_inv] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [inv_div]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ s, f i n) Filter.atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Equation (`eq:P-final`): for fixed `q ≥ 2` and `R ≥ 1`, as $n \to \infty$,
$P \le (q^R R^R + o_{q, R}(1)) \cdot q^n / n^R$. -/
theorem productLength_upper_asymptotic (q R : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, ∀ (hn : R * (q + 1) ≤ n),
        (productLength q R n hq hn : ℝ) ≤
          ((q : ℝ) ^ R * (R : ℝ) ^ R + ε n) * ((q : ℝ) ^ n / (n : ℝ) ^ R) := by
  obtain ⟨δ, hδ_nonneg, hδ_lim, hδ_ev⟩ := exists_eps_totalCyclicLength_upper q hq
  rw [Filter.eventually_atTop] at hδ_ev
  obtain ⟨M₀, hM₀⟩ := hδ_ev
  let δbar : ℕ → ℝ := fun n ↦ max (δ (n / R)) (δ (n / R + 1))
  have hδbar_nonneg : ∀ n, 0 ≤ δbar n := fun n ↦ le_trans (hδ_nonneg _) (le_max_left _ _)
  have hδbar_lim : Filter.Tendsto δbar Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ δ (n / R)) Filter.atTop (nhds 0) :=
      hδ_lim.comp (tendsto_div_nat_div_R_atTop R hR)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ δ (n / R + 1)) Filter.atTop (nhds 0) :=
      hδ_lim.comp ((tendsto_add_atTop_nat 1).comp (tendsto_div_nat_div_R_atTop R hR))
    simpa [δbar] using h1.max h2
  let factor : ℕ → ℝ := fun n ↦
    ∏ i : Fin R, (((q : ℝ) + δbar n) * ((n : ℝ) / (residueSpan R n i : ℝ)))
  have hfactor_lim : Filter.Tendsto factor Filter.atTop (nhds ((q : ℝ) ^ R * (R : ℝ) ^ R)) := by
    have hprod : Filter.Tendsto factor Filter.atTop
        (nhds (∏ _i : Fin R, (((q : ℝ) + 0) * (R : ℝ)))) :=
      tendsto_prod_finset Finset.univ
        (fun i n ↦ ((q : ℝ) + δbar n) * ((n : ℝ) / (residueSpan R n i : ℝ)))
        (fun _ ↦ ((q : ℝ) + 0) * (R : ℝ))
        fun i _ ↦ (hδbar_lim.const_add (q : ℝ)).mul (tendsto_n_div_residueSpan R hR i)
    simpa [Finset.prod_const, Fintype.card_fin, mul_pow] using hprod
  let ε : ℕ → ℝ := fun n ↦ factor n - (q : ℝ) ^ R * (R : ℝ) ^ R
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    simpa [ε] using hfactor_lim.sub_const ((q : ℝ) ^ R * (R : ℝ) ^ R)
  refine ⟨ε, hε_lim, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (R * max M₀ (q + 1)) 1, fun n hn_ge hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_ge : max M₀ (q + 1) ≤ n / R :=
    (Nat.le_div_iff_mul_le hR).mpr (by
      have h1 : R * max M₀ (q + 1) ≤ n := (le_max_left _ _).trans hn_ge
      linarith)
  have hprod_le :
      (productLength q R n hq hn : ℝ) ≤
        ∏ i : Fin R, (((q : ℝ) + δbar n) * ((q : ℝ) ^ residueSpan R n i /
          (residueSpan R n i : ℝ))) := by
    rw [productLength_def, Nat.cast_prod]
    refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
    have hmi_ge_M0 : M₀ ≤ residueSpan R n i :=
      (le_max_left M₀ (q + 1)).trans (hm_ge.trans (div_le_residueSpan R n i))
    have hQi := hM₀ (residueSpan R n i) hmi_ge_M0 (residueSpan_ge hn i)
    have hδ_le : δ (residueSpan R n i) ≤ δbar n := by
      rw [residueSpan_def]
      split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
    have hfrac_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ residueSpan R n i / (residueSpan R n i : ℝ) := by
      positivity
    calc (totalCyclicLength (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i)) : ℝ)
        ≤ ((q : ℝ) + δ (residueSpan R n i)) *
            ((q : ℝ) ^ residueSpan R n i / (residueSpan R n i : ℝ)) := hQi
      _ ≤ ((q : ℝ) + δbar n) *
            ((q : ℝ) ^ residueSpan R n i / (residueSpan R n i : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hfrac_nonneg
  have hprod_eq :
      ∏ i : Fin R, (((q : ℝ) + δbar n) *
          ((q : ℝ) ^ residueSpan R n i / (residueSpan R n i : ℝ))) =
        factor n * ((q : ℝ) ^ n / (n : ℝ) ^ R) := by
    have hsum_q : ∏ i : Fin R, (q : ℝ) ^ residueSpan R n i = (q : ℝ) ^ n := by
      rw [Finset.prod_pow_eq_pow_sum, sum_residueSpan hR n]
    have hfactor_split :
        factor n = (∏ i : Fin R, ((q : ℝ) + δbar n)) *
          (∏ i : Fin R, ((n : ℝ) / (residueSpan R n i : ℝ))) := by
      dsimp only [factor]
      rw [Finset.prod_mul_distrib]
    have hprod_n : ∏ i : Fin R, ((n : ℝ) / (residueSpan R n i : ℝ)) =
        (n : ℝ) ^ R / (∏ i : Fin R, (residueSpan R n i : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlhs_split :
        ∏ i : Fin R, (((q : ℝ) + δbar n) *
            ((q : ℝ) ^ residueSpan R n i / (residueSpan R n i : ℝ))) =
          (∏ i : Fin R, ((q : ℝ) + δbar n)) *
            ((q : ℝ) ^ n / (∏ i : Fin R, (residueSpan R n i : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, hsum_q]
    rw [hlhs_split, hfactor_split, hprod_n]
    have hnR_ne : (n : ℝ) ^ R ≠ 0 := (pow_pos hn_pos R).ne'
    have hden_ne : (∏ i : Fin R, (residueSpan R n i : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      have hpos : 0 < residueSpan R n i := by have := residueSpan_ge hn i; omega
      exact (Nat.cast_pos.mpr hpos).ne'
    field_simp [hnR_ne, hden_ne]
  rw [hprod_eq] at hprod_le
  have hfac_eq : (q : ℝ) ^ R * (R : ℝ) ^ R + ε n = factor n := by dsimp only [ε]; ring
  rw [hfac_eq]
  exact hprod_le

/-! ### Step 3: The Main Theorem (`main_v8.tex:281-294`) and $\Theta_{q, R}$ corollaries -/

/-- **Main Theorem** (`main_v8.tex:281-294`): for fixed integers `q ≥ 2` and `R ≥ 1`, as
$n \to \infty$, the minimum length $\mathcal{L}_q(n, R)$ of a $q$-ary $(n, R)$-covering sequence
satisfies both
$$\mathcal{L}_q(n, R) \le \bigl(2 q^R R^{R+1} + o_{q, R}(1)\bigr) \frac{q^n}{n^R}$$
and
$$\mathcal{L}_q(n, R) \le \left(\frac{2 q^R (q - 1)^R R^{R+1}}{R!} + o_{q, R}(1)\right)
  \frac{q^n}{V_q(n, R)}.$$ -/
theorem main_theorem (q R : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (coveringSequenceMinLength q n R : ℝ) ≤
          (2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1) + ε n) * ((q : ℝ) ^ n / (n : ℝ) ^ R)) ∧
    (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (coveringSequenceMinLength q n R : ℝ) ≤
          (2 * (q : ℝ) ^ R * ((q : ℝ) - 1) ^ R * (R : ℝ) ^ (R + 1) / (Nat.factorial R : ℝ) +
            ε n) * ((q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ε₁, hε₁_lim, hε₁_ev⟩ := coveringSequenceMinLength_le_interleaved_asymptotic q R hq hR
  obtain ⟨ε₂, hε₂_lim, hε₂_ev⟩ := productLength_upper_asymptotic q R hq hR
  have hpart1 :
      ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ n in Filter.atTop,
          (coveringSequenceMinLength q n R : ℝ) ≤
            (2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1) + ε n) * ((q : ℝ) ^ n / (n : ℝ) ^ R) := by
    let ε : ℕ → ℝ := fun n ↦
      (2 * (R : ℝ) + ε₁ n) * ((q : ℝ) ^ R * (R : ℝ) ^ R + ε₂ n) -
        2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1)
    have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      have hmul := (hε₁_lim.const_add (2 * (R : ℝ))).mul
        (hε₂_lim.const_add ((q : ℝ) ^ R * (R : ℝ) ^ R))
      have hsub := hmul.sub_const (2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1))
      have hval : (2 * (R : ℝ) + 0) * ((q : ℝ) ^ R * (R : ℝ) ^ R + 0) -
          2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1) = 0 := by
        rw [pow_succ]; ring
      rwa [hval] at hsub
    refine ⟨ε, hε_lim, ?_⟩
    have hpos_ev : ∀ᶠ n in Filter.atTop, 0 ≤ 2 * (R : ℝ) + ε₁ n := by
      have hlt : (0 : ℝ) < 2 * (R : ℝ) + 0 := by
        have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        linarith
      filter_upwards [(hε₁_lim.const_add (2 * (R : ℝ))).eventually (Ioi_mem_nhds hlt)] with n hn
      exact hn.le
    filter_upwards [hε₁_ev, hε₂_ev, hpos_ev,
      Filter.eventually_ge_atTop (R * (q + 1))] with n h1 h2 hpos hn
    have hL := h1 hn
    have hP := h2 hn
    have hcomb := hL.trans (mul_le_mul_of_nonneg_left hP hpos)
    have hrew : (2 * (R : ℝ) + ε₁ n) *
        (((q : ℝ) ^ R * (R : ℝ) ^ R + ε₂ n) * ((q : ℝ) ^ n / (n : ℝ) ^ R)) =
        (2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1) + ε n) * ((q : ℝ) ^ n / (n : ℝ) ^ R) := by
      dsimp only [ε]; ring
    rwa [hrew] at hcomb
  refine ⟨hpart1, ?_⟩
  obtain ⟨ε, hε_lim, hε_ev⟩ := hpart1
  set c : ℝ := ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ)
  set C : ℝ := 2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1)
  have hvol_lim := tendsto_hammingBallVolume_div q R hq hR
  let ε' : ℕ → ℝ := fun n ↦
    (C + ε n) * ((TauCeti.hammingBallVolume q n R : ℝ) / (n : ℝ) ^ R) - C * c
  have hvol_nR_lim : Filter.Tendsto
      (fun n : ℕ ↦ (TauCeti.hammingBallVolume q n R : ℝ) / (n : ℝ) ^ R)
      Filter.atTop (nhds c) := by
    have hmul := hvol_lim.const_mul c
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1_ne : ((q : ℝ) - 1) ^ R ≠ 0 := (pow_pos (by linarith) R).ne'
    have hfac_ne : (Nat.factorial R : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos R)).ne'
    have hnR_ne : (n : ℝ) ^ R ≠ 0 := (pow_pos (Nat.cast_pos.mpr hn) R).ne'
    dsimp only [c]
    field_simp [hq1_ne, hfac_ne, hnR_ne]
  have hε'_lim : Filter.Tendsto ε' Filter.atTop (nhds 0) := by
    have hmul := (hε_lim.const_add C).mul hvol_nR_lim
    have hsub := hmul.sub_const (C * c)
    simpa [ε'] using hsub
  refine ⟨ε', hε'_lim, ?_⟩
  filter_upwards [hε_ev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume q n R : ℝ) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n R)
  have hnR_pos : (0 : ℝ) < (n : ℝ) ^ R := pow_pos (Nat.cast_pos.mpr hn1) R
  have hrew : (C + ε n) * ((q : ℝ) ^ n / (n : ℝ) ^ R) =
      (2 * (q : ℝ) ^ R * ((q : ℝ) - 1) ^ R * (R : ℝ) ^ (R + 1) / (Nat.factorial R : ℝ) +
        ε' n) * ((q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ)) := by
    have hCc : 2 * (q : ℝ) ^ R * ((q : ℝ) - 1) ^ R * (R : ℝ) ^ (R + 1) / (Nat.factorial R : ℝ) =
        C * c := by dsimp only [C, c]; ring
    rw [hCc]
    dsimp only [ε']
    field_simp [hvol_pos.ne', hnR_pos.ne']
    ring
  exact hn.trans_eq hrew

/-- Order-of-magnitude corollary (`main_v8.tex:299-301`): for fixed `q ≥ 2` and `R ≥ 1`,
$\mathcal{L}_q(n, R) = \Theta_{q, R}(q^n / V_q(n, R))$ as $n \to \infty$. -/
theorem coveringSequenceMinLength_isTheta_volume (q R : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    (fun n : ℕ ↦ (coveringSequenceMinLength q n R : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ε, hε_lim, hε_ev⟩ := (main_theorem q R hq hR).2
    set C : ℝ := 2 * (q : ℝ) ^ R * ((q : ℝ) - 1) ^ R * (R : ℝ) ^ (R + 1) / (Nat.factorial R : ℝ)
    refine Asymptotics.IsBigO.of_bound (C + 1) ?_
    have hε_lt : ∀ᶠ n in Filter.atTop, ε n < 1 :=
      hε_lim.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hε_ev, hε_lt] with n hn hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := (coveringSequenceMinLength q n R : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity)]
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ)) (by positivity),
      abs_of_nonneg (a := (coveringSequenceMinLength q n R : ℝ)) (Nat.cast_nonneg _), one_mul]
    exact sphere_covering_lower_bound (by omega)

/-- Order-of-magnitude corollary (`main_v8.tex:299-301`): for fixed `q ≥ 2` and `R ≥ 1`,
$\mathcal{L}_q(n, R) = \Theta_{q, R}(q^n / n^R)$ as $n \to \infty$. -/
theorem coveringSequenceMinLength_isTheta_pow_div (q R : ℕ) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    (fun n : ℕ ↦ (coveringSequenceMinLength q n R : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (q : ℝ) ^ n / (n : ℝ) ^ R) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ε, hε_lim, hε_ev⟩ := (main_theorem q R hq hR).1
    set C : ℝ := 2 * (q : ℝ) ^ R * (R : ℝ) ^ (R + 1)
    refine Asymptotics.IsBigO.of_bound (C + 1) ?_
    have hε_lt : ∀ᶠ n in Filter.atTop, ε n < 1 :=
      hε_lim.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hε_ev, hε_lt] with n hn hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := (coveringSequenceMinLength q n R : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity)]
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · set c : ℝ := ((q : ℝ) - 1) ^ R / (Nat.factorial R : ℝ)
    have hc_pos : 0 < c := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact div_pos (pow_pos (by linarith) R) (Nat.cast_pos.mpr (Nat.factorial_pos R))
    have hvol_lim := tendsto_hammingBallVolume_div q R hq hR
    have hvol_le : ∀ᶠ n in Filter.atTop,
        (TauCeti.hammingBallVolume q n R : ℝ) / (c * (n : ℝ) ^ R) < 2 :=
      hvol_lim.eventually (Iio_mem_nhds one_lt_two)
    refine Asymptotics.IsBigO.of_bound (2 * c) ?_
    filter_upwards [hvol_le, Filter.eventually_ge_atTop 1] with n hlt hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := (q : ℝ) ^ n / (n : ℝ) ^ R) (by positivity),
      abs_of_nonneg (a := (coveringSequenceMinLength q n R : ℝ)) (Nat.cast_nonneg _)]
    have hnR_pos : (0 : ℝ) < (n : ℝ) ^ R := pow_pos (Nat.cast_pos.mpr hn1) R
    have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume q n R : ℝ) :=
      Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n R)
    have hvol_ub : (TauCeti.hammingBallVolume q n R : ℝ) ≤ 2 * c * (n : ℝ) ^ R := by
      have := (div_lt_iff₀ (mul_pos hc_pos hnR_pos)).mp hlt
      linarith
    have hlb := sphere_covering_lower_bound (q := q) (n := n) (R := R) (by omega)
    have hstep : (q : ℝ) ^ n / (2 * c * (n : ℝ) ^ R) ≤
        (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hvol_pos hvol_ub
    have hstep2 : (q : ℝ) ^ n / (n : ℝ) ^ R ≤
        2 * c * ((q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ)) := by
      have heq : (q : ℝ) ^ n / (n : ℝ) ^ R =
          2 * c * ((q : ℝ) ^ n / (2 * c * (n : ℝ) ^ R)) := by
        field_simp [hc_pos.ne', hnR_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hstep (by positivity)
    exact hstep2.trans (mul_le_mul_of_nonneg_left hlb (by positivity))

end MainTheoremProof

end Papers.arxiv_2606_29236
