module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13011.LowerBound
import Papers.arxiv_2607_13011.Defs
import Papers.arxiv_2607_13011.HypergeometricBounds
import Papers.arxiv_2607_13011.UpperBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Hypergeometric.Moments

/-!
# Appendix A Source-Discrepancy Counterexamples

This module records two unconditional, `sorry`-free counterexamples (on standard Lean axioms)
documenting two repairable quantitative discrepancies in the literal statement of the Appendix A
Proposition (`main.tex:560-571`, `arXiv:2607.13011`):

1. `appendix_construction_prob_lt_exp_neg_half`: on the paper's exact planted-IS construction
   (`main.tex:574-580`) at the exact sample size `s = ⌊ρ^(2q-1) / (8 (q-1)!^2 ε^2)⌋₊`,
   Cantelli's inequality proves that the acceptance probability is `≤ 8 / 23 < e^(-1/2)`,
   refuting the literal `e^(-1/2)` threshold stated at `main.tex:568`.
2. `appendix_literal_counterexample_near_one`: without an upper bound on `ρ` away from `1`, for
   every asymptotic ratio `M > 0` there exist `(n, ρ, ε)` satisfying all three `≪` hypotheses of
   Appendix A (`main.tex:563-566`) by factor `M` at `q = 2` such that EVERY `ε`-far graph on
   `n` vertices fails even the `1 / 20` probability threshold at `s = ⌊ρ^3 / (8 ε^2)⌋₊`.

The sharp repaired lower bounds are proved in `Papers.arxiv_2607_13011.LowerBound`.

## Main results

- `Papers.arxiv_2607_13011.appendix_construction_prob_lt_exp_neg_half`
- `Papers.arxiv_2607_13011.appendix_literal_counterexample_near_one`
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2607_13011

/-! ### Part 3: Appendix A Source-Discrepancy Counterexamples (`main.tex:560-615`) -/

private theorem exp_neg_half_gt_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
  have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  linarith

/-- **Appendix A Counterexample 1 (probability threshold `e^(-1/2)` vs. Cantelli bound)**:
on the paper's exact construction `H = plantedIndepHypergraph (r + 1) A` (`main.tex:574-580`) with
`|A| ≤ (1 - 4 r! ε / ρ^(r + 1)) ρ n` and exact sample size
`s = ⌊ρ^(2r + 1) / (8 (r!)^2 ε^2)⌋₊` (`main.tex:569`), the probability that `H[S]` contains an
independent set of size `≥ ρ s` is ALWAYS strictly less than `e^(-1/2)` (in fact `≤ 8 / 23`),
refuting the literal `≥ e^(-1/2)` threshold stated at `main.tex:568`. -/
theorem appendix_construction_prob_lt_exp_neg_half {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hV : 0 < Fintype.card V)
    (A : Finset V)
    (hA_card : (A.card : ℝ) ≤
      (1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (Fintype.card V : ℝ))
    (hs_big : 16 ≤ ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2))
    (hs_le_n : ⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊ ≤ Fintype.card V)
    (hq_le_ρs : ((r + 1 : ℕ) : ℝ) ≤
      ρ * (⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊ : ℝ)) :
    let s := ⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊
    sampleAcceptProb (plantedIndepHypergraph (r + 1) A) s
        (fun S HS ↦ ∃ I : Finset V, I ⊆ S ∧ HS.IsStrongIndep I ∧ ρ * (s : ℝ) ≤ (I.card : ℝ)) <
      Real.exp (-1 / 2) := by
  classical
  set n := Fintype.card V
  set H := plantedIndepHypergraph (r + 1) A
  set sR : ℝ := ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)
  set s := ⌊sR⌋₊
  have hs_ge16 : 16 ≤ s := Nat.le_floor hs_big
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs_ge_frac : (15 / 16 : ℝ) * sR ≤ (s : ℝ) := by
    have h1 : sR - 1 < (s : ℝ) := Nat.sub_one_lt_floor sR
    linarith
  -- Any independent set I ⊆ S of size ≥ ρ s ≥ r + 1 must satisfy I ⊆ A, so |S ∩ A| ≥ ⌈ρ s⌉₊
  have hmono : sampleAcceptProb H s
        (fun S HS ↦ ∃ I : Finset V, I ⊆ S ∧ HS.IsStrongIndep I ∧ ρ * (s : ℝ) ≤ (I.card : ℝ)) ≤
      sampleAcceptProb H s (fun S _ ↦ ⌈ρ * (s : ℝ)⌉₊ ≤ (S ∩ A).card) := by
    apply sampleAcceptProb_mono
    intro S _ ⟨I, hIS, hIind, hIcard⟩
    have hI_H : H.IsStrongIndep I := by
      rw [UniformHypergraph.isStrongIndep_iff] at hIind ⊢
      intro e he heI
      exact hIind e (UniformHypergraph.mem_induce_edges_iff.mpr ⟨he, heI.trans hIS⟩) heI
    have hq_le_I : r + 1 ≤ I.card := by
      have : ((r + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) := hq_le_ρs.trans hIcard
      exact_mod_cast this
    have hIA : I ⊆ A := by
      rcases (isStrongIndep_plantedIndepHypergraph_iff (by omega : 1 ≤ r + 1)).mp hI_H with
        hlt | hsub
      · omega
      · exact hsub
    have hsubSA : I ⊆ S ∩ A := subset_inter hIS hIA
    have hle : ρ * (s : ℝ) ≤ ((S ∩ A).card : ℝ) :=
      hIcard.trans (by exact_mod_cast card_le_card hsubSA)
    exact Nat.ceil_le.mpr hle
  -- Bridge to hypergeometricMeasure n A.card s
  have hbridge : sampleAcceptProb H s (fun S _ ↦ ⌈ρ * (s : ℝ)⌉₊ ≤ (S ∩ A).card) =
      (hypergeometricMeasure n A.card s).real {k : ℕ | (⌈ρ * (s : ℝ)⌉₊ : ℝ) ≤ (k : ℝ)} := by
    rw [sampleAcceptProb_eq_card_div]
    simpa [n, card_univ, univ_inter] using
      card_filter_powersetCard_inter_ge_div (Finset.univ : Finset V) A s ⌈ρ * (s : ℝ)⌉₊
  have hA_le_n : A.card ≤ n := card_le_univ A
  let _ : IsProbabilityMeasure (hypergeometricMeasure n A.card s) :=
    isProbabilityMeasure_hypergeometricMeasure hA_le_n hs_le_n
  set μ : ℝ := (s : ℝ) * (A.card : ℝ) / (n : ℝ)
  set δ : ℝ := 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hμ_le : μ ≤ (1 - δ) * ρ * (s : ℝ) := by
    dsimp [μ]
    rw [div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_left hA_card hs_pos.le
    linarith [show (s : ℝ) * ((1 - δ) * ρ * (n : ℝ)) = (1 - δ) * ρ * (s : ℝ) * (n : ℝ) by ring]
  set a : ℝ := δ * ρ * (s : ℝ)
  have ha_pos : 0 < a := by positivity
  have hsub_ev : {k : ℕ | (⌈ρ * (s : ℝ)⌉₊ : ℝ) ≤ (k : ℝ)} ⊆ {k : ℕ | μ + a ≤ (k : ℝ)} := by
    intro k hk
    have hceil : ρ * (s : ℝ) ≤ (⌈ρ * (s : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hμa : μ + a ≤ ρ * (s : ℝ) := by dsimp [a]; linarith
    exact hμa.trans (hceil.trans hk)
  have hcant := hypergeometric_cantelli_upper hA_le_n hs_le_n ha_pos
  set v : ℝ := variance id ((hypergeometricMeasure n A.card s).map (Nat.cast : ℕ → ℝ))
  have hv_nn : 0 ≤ v := variance_nonneg id _
  have hv_le : v ≤ ρ * (s : ℝ) := by
    rw [show v = variance id _ from rfl,
      variance_id_map_cast_hypergeometricMeasure hA_le_n hs_le_n]
    have hp_le : (A.card : ℝ) / (n : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hn_pos]
      have hδ0 : 0 ≤ δ := by positivity
      have hρn : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
      nlinarith only [hA_card, hδ0, hρn]
    have h1mp_le : 1 - (A.card : ℝ) / (n : ℝ) ≤ 1 := by
      have : 0 ≤ (A.card : ℝ) / (n : ℝ) := by positivity
      linarith
    have h1mp_nn : 0 ≤ 1 - (A.card : ℝ) / (n : ℝ) := by
      have : (A.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hA_le_n)
      linarith
    have hcorr_le : ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
      have hn16 : 16 ≤ n := hs_ge16.trans hs_le_n
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        linarith
      rw [div_le_one hn1_pos]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      linarith
    have hprod1 : (s : ℝ) * ((A.card : ℝ) / (n : ℝ)) * (1 - (A.card : ℝ) / (n : ℝ)) ≤
        (s : ℝ) * ρ * 1 := by
      have h1 : (s : ℝ) * ((A.card : ℝ) / (n : ℝ)) ≤ (s : ℝ) * ρ :=
        mul_le_mul_of_nonneg_left hp_le hs_pos.le
      exact mul_le_mul h1 h1mp_le h1mp_nn (by positivity)
    calc
      (s : ℝ) * ((A.card : ℝ) / (n : ℝ)) * (1 - (A.card : ℝ) / (n : ℝ)) *
          (((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1))
          ≤ (s : ℝ) * ((A.card : ℝ) / (n : ℝ)) * (1 - (A.card : ℝ) / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hcorr_le (by positivity)
      _ ≤ (s : ℝ) * ρ * 1 * 1 := mul_le_mul_of_nonneg_right hprod1 (by norm_num)
      _ = ρ * (s : ℝ) := by ring
  have ha2_ge : (15 / 8 : ℝ) * (ρ * (s : ℝ)) ≤ a ^ 2 := by
    have h1 : a ^ 2 = (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * (s : ℝ) ^ 2 := by
      dsimp [a, δ]
      have hpow : (ρ ^ (r + 1)) ^ 2 = ρ ^ (2 * r) * ρ ^ 2 := by
        rw [← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega, pow_add]
      rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, hpow]
      have hρ2r : ρ ^ (2 * r) ≠ 0 := (pow_pos hρ0 (2 * r)).ne'
      field_simp [hρ0.ne', hρ2r]
      ring
    have h2 : (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * ((15 / 16 : ℝ) * sR) =
        (15 / 8 : ℝ) * ρ := by
      dsimp [sR]
      have hpow : ρ ^ (2 * r + 1) = ρ ^ (2 * r) * ρ := pow_succ ρ (2 * r)
      rw [hpow]
      have hρ2r : ρ ^ (2 * r) ≠ 0 := (pow_pos hρ0 (2 * r)).ne'
      have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hρ0.ne', hρ2r, hfac, hε0.ne']
    have h3 : (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * ((15 / 16 : ℝ) * sR) * (s : ℝ) ≤
        (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * (s : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_ge_frac (by positivity)) hs_pos.le
    rw [h2] at h3
    rw [h1]
    nlinarith only [h3]
  have hcant_le : v / (v + a ^ 2) ≤ 8 / 23 := by
    have hden : 0 < v + a ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith only [hv_nn, hv_le, ha2_ge]
  have hprob_le : sampleAcceptProb H s
        (fun S HS ↦ ∃ I : Finset V, I ⊆ S ∧ HS.IsStrongIndep I ∧ ρ * (s : ℝ) ≤ (I.card : ℝ)) ≤
      8 / 23 :=
    hmono.trans (hbridge.le.trans ((measureReal_mono hsub_ev).trans (hcant.trans hcant_le)))
  linarith [exp_neg_half_gt_half]

private theorem choose_sub_div_choose_le_exp {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (hN : 0 < N) :
    (((N - K).choose m : ℝ) / (N.choose m : ℝ)) ≤ Real.exp (-((K : ℝ) * (m : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hch_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  by_cases hm_gt : N - K < m
  · rw [Nat.choose_eq_zero_of_lt hm_gt, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  have hm_le : m ≤ N - K := le_of_not_gt hm_gt
  have hpow_bound : ((N - K).choose m : ℝ) / (N.choose m : ℝ) ≤
      (1 - (K : ℝ) / (N : ℝ)) ^ m := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hratio : ((N - K).choose m : ℝ) / (N.choose m : ℝ) =
        ((N - K).descFactorial m : ℝ) / (N.descFactorial m : ℝ) := by
      have h1 : ((N - K).descFactorial m : ℝ) =
          (m.factorial : ℝ) * ((N - K).choose m : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (N - K) m
      have h2 : (N.descFactorial m : ℝ) = (m.factorial : ℝ) * (N.choose m : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N m
      rw [h1, h2]
      field_simp [hfac_pos.ne', hch_pos.ne']
    rw [hratio, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    calc
      ∏ i ∈ Finset.range m, (((N - K - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))
          ≤ ∏ _i ∈ Finset.range m, (1 - (K : ℝ) / (N : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hNi : (0 : ℝ) < ((N - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - i by omega)
        have h1m : 1 - (K : ℝ) / (N : ℝ) = ((N - K : ℕ) : ℝ) / (N : ℝ) := by
          rw [Nat.cast_sub hK]; field_simp [hN_pos.ne']
        rw [h1m, div_le_div_iff₀ hNi hN_pos]
        have hnat : (N - K - i) * N ≤ (N - K) * (N - i) := by
          zify [hK, show i ≤ N by omega, show i ≤ N - K by omega]
          nlinarith
        exact_mod_cast hnat
      _ = (1 - (K : ℝ) / (N : ℝ)) ^ m := by rw [Finset.prod_const, Finset.card_range]
  have hexp_bound : (1 - (K : ℝ) / (N : ℝ)) ^ m ≤ Real.exp (-((K : ℝ) * (m : ℝ) / (N : ℝ))) := by
    have h1 : 1 - (K : ℝ) / (N : ℝ) ≤ Real.exp (-((K : ℝ) / (N : ℝ))) := by
      linarith [Real.add_one_le_exp (-((K : ℝ) / (N : ℝ)))]
    have hnn : 0 ≤ 1 - (K : ℝ) / (N : ℝ) := by
      have : (K : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hK)
      linarith
    have h2 : (1 - (K : ℝ) / (N : ℝ)) ^ m ≤ (Real.exp (-((K : ℝ) / (N : ℝ)))) ^ m :=
      pow_le_pow_left₀ hnn h1 m
    have h3 : (Real.exp (-((K : ℝ) / (N : ℝ)))) ^ m =
        Real.exp (-((K : ℝ) * (m : ℝ) / (N : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  exact hpow_bound.trans hexp_bound

/-- **Appendix A Counterexample 2 (missing upper bound on `ρ` away from `1`)**:
for ANY asymptotic ratio `M > 0`, there exist `(n, ρ, ε)` with `0 < ρ < 1` and `0 < ε` satisfying
all three `≪` hypotheses of Appendix A (`main.tex:563-566`) at `q = 2` by factor `M`:
- `M * ε ≤ ρ^2 / 4`,
- `M * (ρ^3 / ε^2) ≤ n`,
- `M * 4 ≤ ρ * n`,
such that for **every** `ε`-far 2-uniform hypergraph `H` on `Fin n`, at the paper's exact sample
size `s = ⌊ρ^3 / (8 ε^2)⌋₊`, the probability that `H[S]` contains an independent set of size
`≥ ρ s` is strictly less than `1 / 20` (and hence strictly less than `e^(-1/2)`). -/
theorem appendix_literal_counterexample_near_one {M : ℝ} (hM : 0 < M) :
    ∃ (n : ℕ) (ρ ε : ℝ),
      0 < n ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧
      M * ε ≤ ρ ^ 2 / 4 ∧
      M * (ρ ^ 3 / ε ^ 2) ≤ (n : ℝ) ∧
      M * 4 ≤ ρ * (n : ℝ) ∧
      let s := ⌊ρ ^ 3 / (8 * ε ^ 2)⌋₊
      s ≤ n ∧
      ∀ H : UniformHypergraph 2 (Fin n), IsFarFromRhoIndep H ρ ε →
        sampleAcceptProb H s
          (fun S HS ↦ ∃ I : Finset (Fin n),
            I ⊆ S ∧ HS.IsStrongIndep I ∧ ρ * (s : ℝ) ≤ (I.card : ℝ)) <
          1 / 20 := by
  classical
  set ε : ℝ := min (1 / (8 * M)) (1 / 1000)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεM : ε ≤ 1 / (8 * M) := min_le_left _ _
  have hε1000 : ε ≤ 1 / 1000 := min_le_right _ _
  set ρ : ℝ := 1 - ε ^ 3
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le : ε ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hε0.le hε1000 3
  have hρ_gt : (999 / 1000 : ℝ) < ρ := by dsimp [ρ]; norm_num at hε3_le; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  set s : ℕ := ⌊ρ ^ 3 / (8 * ε ^ 2)⌋₊
  have hρ3_gt : (9 / 10 : ℝ) < ρ ^ 3 := by
    have h1 : (999 / 1000 : ℝ) ^ 3 < ρ ^ 3 :=
      pow_lt_pow_left₀ hρ_gt (by norm_num) (by norm_num)
    norm_num at h1; linarith
  have hs_ge : 1 / (10 * ε ^ 2) ≤ (s : ℝ) := by
    have hfl : ρ ^ 3 / (8 * ε ^ 2) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
    have hε2_pos : 0 < ε ^ 2 := pow_pos hε0 2
    have hε2_le : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε0.le hε1000 2
    have hgap : (1 : ℝ) ≤ (1 / 80 : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ hε2_pos]; norm_num at hε2_le; linarith
    have hdiff : ρ ^ 3 / (8 * ε ^ 2) - 1 / (10 * ε ^ 2) ≥ (1 / 80 : ℝ) / ε ^ 2 := by
      have hrew : ρ ^ 3 / (8 * ε ^ 2) - 1 / (10 * ε ^ 2) = (10 * ρ ^ 3 - 8) / (80 * ε ^ 2) := by
        field_simp [hε2_pos.ne']; ring
      rw [hrew, ge_iff_le, div_le_div_iff₀ hε2_pos (by positivity)]
      nlinarith only [hρ3_gt, hε2_pos]
    linarith
  have hs_le : (s : ℝ) ≤ ρ ^ 3 / (8 * ε ^ 2) := Nat.floor_le (by positivity)
  set n : ℕ := max (⌈M * (ρ ^ 3 / ε ^ 2)⌉₊ + ⌈M * 4 / ρ⌉₊) (1000 * s + 100)
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hcond1 : M * ε ≤ ρ ^ 2 / 4 := by
    have h1 : M * ε ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hεM hM.le
      have halg : M * (1 / (8 * M)) = 1 / 8 := by field_simp [hM.ne']
      linarith
    have h2 : (999 / 1000 : ℝ) ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hρ_gt (by norm_num) (by norm_num)
    norm_num at h2; linarith
  have hcond2 : M * (ρ ^ 3 / ε ^ 2) ≤ (n : ℝ) := by
    have h1 : M * (ρ ^ 3 / ε ^ 2) ≤ (⌈M * (ρ ^ 3 / ε ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈M * (ρ ^ 3 / ε ^ 2)⌉₊ ≤ n :=
      (Nat.le_add_right _ _).trans (le_max_left _ _)
    exact h1.trans (by exact_mod_cast h2)
  have hcond3 : M * 4 ≤ ρ * (n : ℝ) := by
    have h1 : M * 4 / ρ ≤ (⌈M * 4 / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈M * 4 / ρ⌉₊ ≤ n := (Nat.le_add_left _ _).trans (le_max_left _ _)
    have h3 : M * 4 / ρ ≤ (n : ℝ) := h1.trans (by exact_mod_cast h2)
    linarith [(div_le_iff₀ hρ0).mp h3]
  have hs_le_n : s ≤ n := (show s ≤ 1000 * s + 100 by omega).trans (le_max_right _ _)
  refine ⟨n, ρ, ε, hn_pos_nat, hρ0, hρ1, hε0, hcond1, hcond2, hcond3, hs_le_n, ?_⟩
  intro H hfar
  -- Since (1 - ρ) * s < 1, any ρ s-independent set inside S (|S| = s) must equal S, so E(H[S]) = ∅
  have h1mρ_s : (1 - ρ) * (s : ℝ) < 1 := by
    have h1 : (1 - ρ) * (s : ℝ) ≤ ε ^ 3 * (ρ ^ 3 / (8 * ε ^ 2)) := by
      rw [show 1 - ρ = ε ^ 3 by dsimp [ρ]; ring]
      exact mul_le_mul_of_nonneg_left hs_le hε3_pos.le
    have h2 : ε ^ 3 * (ρ ^ 3 / (8 * ε ^ 2)) = ε * ρ ^ 3 / 8 := by
      field_simp [hε0.ne']
    have hρ3_lt1 : ρ ^ 3 < 1 := by
      have := pow_lt_pow_left₀ hρ1 hρ0.le (by norm_num : 3 ≠ 0)
      simpa using this
    nlinarith only [h1, h2, hε0, hε1000, hρ3_lt1]
  have hmono : sampleAcceptProb H s
        (fun S HS ↦ ∃ I : Finset (Fin n), I ⊆ S ∧ HS.IsStrongIndep I ∧ ρ * (s : ℝ) ≤ (I.card : ℝ)) ≤
      sampleAcceptProb H s (fun _ HS ↦ HS.edges = ∅) := by
    apply sampleAcceptProb_mono
    intro S hS ⟨I, hIS, hIind, hIcard⟩
    have hScard : S.card = s := (mem_powersetCard.mp hS).2
    have hI_gt : (s : ℝ) - 1 < (I.card : ℝ) := by linarith
    have hI_ge_s : s ≤ I.card := by
      by_contra hlt
      have : (I.card : ℝ) ≤ (s : ℝ) - 1 := by
        have hnat : I.card + 1 ≤ s := Nat.succ_le_of_lt (lt_of_not_ge hlt)
        have hr : (I.card : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    have hIeqS : I = S := eq_of_subset_of_card_le hIS (by omega)
    subst hIeqS
    rw [eq_empty_iff_forall_notMem]
    intro e he
    exact (UniformHypergraph.isStrongIndep_iff.mp hIind) e he
      (UniformHypergraph.mem_induce_edges_iff.mp he).2
  -- High-degree vertex set T = {v | (ε / 2) n ≤ H.degree v} satisfies |T| ≥ (3 / 2) ε n
  have hE_ge : ε * (n : ℝ) ^ 2 ≤ (H.edges.card : ℝ) := by
    have h := (isFarFromRhoIndep_iff_forall_induce.mp hfar) Finset.univ (by
      rw [card_univ, Fintype.card_fin]; nlinarith only [hρ1, hn_pos])
    simpa [UniformHypergraph.induce_univ, Fintype.card_fin] using h
  set T : Finset (Fin n) := Finset.univ.filter fun v ↦ (ε / 2) * (n : ℝ) ≤ (H.degree v : ℝ)
  have hT_ge : (3 / 2 : ℝ) * ε * (n : ℝ) ≤ (T.card : ℝ) := by
    have hhand := sum_degree_induce_eq_mul_card_edges H Finset.univ
    simp only [UniformHypergraph.induce_univ] at hhand
    have hhand_r : ∑ v : Fin n, (H.degree v : ℝ) = 2 * (H.edges.card : ℝ) := by exact_mod_cast hhand
    have hdeg_le_n : ∀ v : Fin n, (H.degree v : ℝ) ≤ (n : ℝ) := by
      intro v
      have h1 := degree_induce_le_choose H Finset.univ (mem_univ v)
      simp only [UniformHypergraph.induce_univ, card_univ, Fintype.card_fin,
        show 2 - 1 = 1 from rfl, Nat.choose_one_right] at h1
      exact_mod_cast h1.trans (Nat.sub_le n 1)
    have hsplit : ∑ v : Fin n, (H.degree v : ℝ) =
        ∑ v ∈ T, (H.degree v : ℝ) + ∑ v ∈ Finset.univ \ T, (H.degree v : ℝ) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ T)]
    have hpart1 : ∑ v ∈ T, (H.degree v : ℝ) ≤ (T.card : ℝ) * (n : ℝ) := by
      calc
        ∑ v ∈ T, (H.degree v : ℝ) ≤ ∑ _v ∈ T, (n : ℝ) := Finset.sum_le_sum fun v _ ↦ hdeg_le_n v
        _ = (T.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpart2 : ∑ v ∈ Finset.univ \ T, (H.degree v : ℝ) ≤ (n : ℝ) * ((ε / 2) * (n : ℝ)) := by
      calc
        ∑ v ∈ Finset.univ \ T, (H.degree v : ℝ)
            ≤ ∑ _v ∈ Finset.univ \ T, (ε / 2) * (n : ℝ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvnot : v ∉ T := (mem_sdiff.mp hv).2
          simp only [T, mem_filter, mem_univ, true_and, not_le] at hvnot
          exact hvnot.le
        _ = ((Finset.univ \ T).card : ℝ) * ((ε / 2) * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((ε / 2) * (n : ℝ)) := by
          have : ((Finset.univ \ T).card : ℝ) ≤ (n : ℝ) := by
            have h1 : (Finset.univ \ T).card ≤ (Finset.univ : Finset (Fin n)).card :=
              card_le_card sdiff_subset
            simpa using h1
          exact mul_le_mul_of_nonneg_right this (by positivity)
    have hmul : (3 / 2 : ℝ) * ε * (n : ℝ) * (n : ℝ) ≤ (T.card : ℝ) * (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hn_pos
  -- Two-stage split: s₁ = ⌈4 / ε⌉₊, s₂ = s - s₁
  set s₁ : ℕ := ⌈4 / ε⌉₊
  have hs₁_ge : 4 / ε ≤ (s₁ : ℝ) := Nat.le_ceil _
  have hs₁_le : (s₁ : ℝ) ≤ 5 / ε := by
    have h1 : (s₁ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h3 : 4 / ε + 1 / ε = 5 / ε := by ring
    linarith
  have hs₁_le_half : 2 * s₁ ≤ s := by
    have h1 : (2 * s₁ : ℝ) ≤ 10 / ε := by
      have : 2 * (5 / ε) = 10 / ε := by ring
      linarith
    have h2 : 10 / ε ≤ 1 / (10 * ε ^ 2) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      have hε2_pos : 0 < ε ^ 2 := pow_pos hε0 2
      nlinarith only [hε0, hε1000]
    have h3 : ((2 * s₁ : ℕ) : ℝ) ≤ (s : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hs₁_le_s : s₁ ≤ s := by omega
  set s₂ : ℕ := s - s₁
  have hs₂_ge : 1 / (20 * ε ^ 2) ≤ (s₂ : ℝ) := by
    have h1 : (s : ℝ) / 2 ≤ (s₂ : ℝ) := by
      have : s ≤ 2 * s₂ := by omega
      have hr : (s : ℝ) ≤ 2 * (s₂ : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (1 / (10 * ε ^ 2)) / 2 = 1 / (20 * ε ^ 2) := by ring
    linarith
  have hs₁_le_εn : (s₁ : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have h1000 : (1000 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
      have : 1000 * s ≤ n := (by omega : 1000 * s ≤ 1000 * s + 100).trans (le_max_right _ _)
      exact_mod_cast this
    have h2 : 100 / ε ≤ ε * (n : ℝ) := by
      have ha : 1000 * (1 / (10 * ε ^ 2)) ≤ (n : ℝ) := by linarith
      have hb := mul_le_mul_of_nonneg_left ha hε0.le
      have hrew : ε * (1000 * (1 / (10 * ε ^ 2))) = 100 / ε := by
        field_simp [hε0.ne']; ring
      linarith
    have h3 : (ε / 4) * (n : ℝ) = (ε * (n : ℝ)) / 4 := by ring
    have h4 : (100 / ε) / 4 = 25 / ε := by ring
    have h5 : 5 / ε ≤ 25 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
    linarith
  -- Double counting over pairs (S₁, S₂) with S = S₁ ∪ S₂
  set E₀ : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard s).filter fun S ↦ (H.induce S).edges = ∅
  have hdc_nat : E₀.card * s.choose s₁ ≤
      ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard s₁,
        (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
          (H.induce (S₁ ∪ S₂)).edges = ∅).card := by
    let pairs := E₀.biUnion fun S ↦ (S.powersetCard s₁).image fun S₁ ↦ (S₁, S \ S₁)
    let rhs_pairs := ((Finset.univ : Finset (Fin n)).powersetCard s₁).biUnion fun S₁ ↦
      (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
        (H.induce (S₁ ∪ S₂)).edges = ∅).image fun S₂ ↦ (S₁, S₂)
    have hsub_pairs : pairs ⊆ rhs_pairs := by
      intro p hp
      obtain ⟨S, hS, hpm⟩ := mem_biUnion.mp hp
      obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp hpm
      obtain ⟨hSpow, hSempty⟩ := mem_filter.mp hS
      obtain ⟨hS₁S, hS₁card⟩ := mem_powersetCard.mp hS₁
      have hScard : S.card = s := (mem_powersetCard.mp hSpow).2
      refine mem_biUnion.mpr ⟨S₁, mem_powersetCard.mpr ⟨subset_univ S₁, hS₁card⟩,
        mem_image.mpr ⟨S \ S₁, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩⟩
      · intro x hx; rw [mem_sdiff] at hx ⊢; exact ⟨mem_univ x, hx.2⟩
      · rw [card_sdiff_of_subset hS₁S, hScard, hS₁card]
      · rwa [union_sdiff_of_subset hS₁S]
    have hcard_lhs : pairs.card = E₀.card * s.choose s₁ := by
      rw [card_biUnion]
      · have hconst : ∀ S ∈ E₀, ((S.powersetCard s₁).image fun S₁ ↦ (S₁, S \ S₁)).card =
            s.choose s₁ := by
          intro S hS
          have hScard : S.card = s := (mem_powersetCard.mp (mem_filter.mp hS).1).2
          rw [card_image_of_injOn (fun a _ b _ h ↦ (Prod.mk.inj h).1), card_powersetCard, hScard]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      · intro S₁ _ S₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hp1
        obtain ⟨A₂, hA₂, heq⟩ := mem_image.mp hp2
        obtain ⟨hAeq, hsdeq⟩ := Prod.mk.inj heq
        have h1 : A₁ ⊆ S₁ := (mem_powersetCard.mp hA₁).1
        have h2 : A₂ ⊆ S₂ := (mem_powersetCard.mp hA₂).1
        have hSeq : S₁ = S₂ := by
          rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, hsdeq, hAeq]
        exact hne hSeq
    have hcard_rhs : rhs_pairs.card ≤ ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard s₁,
        (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
          (H.induce (S₁ ∪ S₂)).edges = ∅).card := by
      refine card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ card_image_le)
    rw [← hcard_lhs]
    exact (card_le_card hsub_pairs).trans hcard_rhs
  -- Split RHS sum over S₁ into (S₁ ∩ T = ∅) and (S₁ ∩ T).Nonempty
  set P1 := (Finset.univ : Finset (Fin n)).powersetCard s₁
  set P1_miss := P1.filter fun S₁ ↦ Disjoint S₁ T
  set P1_hit := P1.filter fun S₁ ↦ (S₁ ∩ T).Nonempty
  have hP1_part : P1 = P1_miss ∪ P1_hit := by
    ext S₁
    simp only [P1_miss, P1_hit, mem_union, mem_filter]
    constructor
    · intro h
      by_cases hne : (S₁ ∩ T).Nonempty
      · exact Or.inr ⟨h, hne⟩
      · exact Or.inl ⟨h, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hP1_disj : Disjoint P1_miss P1_hit := by
    rw [disjoint_left]
    intro S₁ h1 h2
    exact (mem_filter.mp h2).2.ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2)
  -- Bound Part A (S₁ disjoint from T)
  have hmiss_card : P1_miss.card ≤ (n - T.card).choose s₁ := by
    have hsub : P1_miss ⊆ (Finset.univ \ T).powersetCard s₁ := by
      intro S₁ hS₁
      obtain ⟨hpow, hdisj⟩ := mem_filter.mp hS₁
      obtain ⟨_, hcard⟩ := mem_powersetCard.mp hpow
      refine mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ x, ?_⟩, hcard⟩
      exact disjoint_left.mp hdisj hx
    have hc := card_le_card hsub
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin] at hc
    exact hc
  have hpartA : (∑ S₁ ∈ P1_miss,
      ((((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
        (H.induce (S₁ ∪ S₂)).edges = ∅).card : ℝ)) ≤
      ((n - T.card).choose s₁ : ℝ) * ((n - s₁).choose s₂ : ℝ) := by
    have hnat : ∑ S₁ ∈ P1_miss,
        (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
          (H.induce (S₁ ∪ S₂)).edges = ∅).card ≤
        (n - T.card).choose s₁ * (n - s₁).choose s₂ := by
      calc
        ∑ S₁ ∈ P1_miss, (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
            (H.induce (S₁ ∪ S₂)).edges = ∅).card
            ≤ ∑ _S₁ ∈ P1_miss, (n - s₁).choose s₂ := by
          refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
          have hS₁card : S₁.card = s₁ := (mem_powersetCard.mp (mem_filter.mp hS₁).1).2
          have h1 : (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
              (H.induce (S₁ ∪ S₂)).edges = ∅).card ≤ ((Finset.univ \ S₁).powersetCard s₂).card :=
            card_le_card (filter_subset _ _)
          rw [card_powersetCard, card_sdiff_of_subset (subset_univ S₁), card_univ,
            Fintype.card_fin, hS₁card] at h1
          exact h1
        _ = P1_miss.card * (n - s₁).choose s₂ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (n - T.card).choose s₁ * (n - s₁).choose s₂ := Nat.mul_le_mul_right _ hmiss_card
    exact_mod_cast hnat
  -- Bound Part B (S₁ hits T): every S₁ ∈ P1_hit has a vertex v ∈ S₁ ∩ T with ≥ (ε / 4) n
  -- neighbors outside S₁, so S₂ avoids all of them!
  have hhit_each : ∀ S₁ ∈ P1_hit,
      ((((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
        (H.induce (S₁ ∪ S₂)).edges = ∅).card : ℝ) ≤
      Real.exp (-12) * ((n - s₁).choose s₂ : ℝ) := by
    intro S₁ hS₁
    obtain ⟨hpow, hne⟩ := mem_filter.mp hS₁
    have hS₁card : S₁.card = s₁ := (mem_powersetCard.mp hpow).2
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvS₁, hvT⟩ := mem_inter.mp hv
    have hv_deg : (ε / 2) * (n : ℝ) ≤ (H.degree v : ℝ) := (mem_filter.mp hvT).2
    set Nv : Finset (Fin n) := (Finset.univ \ S₁).filter fun w ↦ ({v, w} : Finset (Fin n)) ∈ H.edges
    have hNv_ge : (ε / 4) * (n : ℝ) ≤ (Nv.card : ℝ) := by
      -- Map each incident edge e to its other vertex in S₁ ∪ Nv
      have hinc_le : H.degree v ≤ S₁.card + Nv.card := by
        rw [UniformHypergraph.degree_def]
        have hle_u : (H.incEdges v).card ≤ (S₁ ∪ Nv).card := by
          have hcard_eq : (H.incEdges v).card =
              ((H.incEdges v).attach.image fun ⟨e, he⟩ ↦ (e.erase v).min' (by
                obtain ⟨heH, hve⟩ := UniformHypergraph.mem_incEdges_iff.mp he
                exact Finset.card_pos.mp
                  (by rw [card_erase_of_mem hve, H.edge_card e heH]; omega))).card := by
            rw [card_image_of_injOn, card_attach]
            intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
            ext1
            obtain ⟨he₁H, hv₁⟩ := UniformHypergraph.mem_incEdges_iff.mp he₁
            obtain ⟨he₂H, hv₂⟩ := UniformHypergraph.mem_incEdges_iff.mp he₂
            have hc₁ : (e₁.erase v).card = 1 := by
              rw [card_erase_of_mem hv₁, H.edge_card e₁ he₁H]
            have hc₂ : (e₂.erase v).card = 1 := by
              rw [card_erase_of_mem hv₂, H.edge_card e₂ he₂H]
            have hne₁ : (e₁.erase v).Nonempty := Finset.card_pos.mp (by omega)
            have hne₂ : (e₂.erase v).Nonempty := Finset.card_pos.mp (by omega)
            have h1 : e₁.erase v = {(e₁.erase v).min' hne₁} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ hne₁))
                (by simp [hc₁])).symm
            have h2 : e₂.erase v = {(e₂.erase v).min' hne₂} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ hne₂))
                (by simp [hc₂])).symm
            dsimp only
            rw [← insert_erase hv₁, ← insert_erase hv₂, h1, h2]
            exact congrArg (fun x ↦ insert v ({x} : Finset (Fin n))) heq
          rw [hcard_eq]
          apply card_le_card
          intro u hu
          obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hu
          obtain ⟨heH, hve⟩ := UniformHypergraph.mem_incEdges_iff.mp he
          have hc : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, H.edge_card e heH]
          have hne_e : (e.erase v).Nonempty := Finset.card_pos.mp (by omega)
          set w := (e.erase v).min' hne_e
          have he_eq : e = {v, w} := by
            have h1 : e.erase v = {w} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ hne_e))
                (by simp [hc])).symm
            rw [← insert_erase hve, h1]
          by_cases hwS₁ : w ∈ S₁
          · exact mem_union_left _ hwS₁
          · exact mem_union_right _
              (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hwS₁⟩, he_eq ▸ heH⟩)
        exact hle_u.trans (card_union_le S₁ Nv)
      have hinc_r : (H.degree v : ℝ) ≤ (s₁ : ℝ) + (Nv.card : ℝ) := by
        rw [← hS₁card]; exact_mod_cast hinc_le
      linarith
    have hfilt_sub : ((Finset.univ \ S₁).powersetCard s₂).filter
          (fun S₂ ↦ (H.induce (S₁ ∪ S₂)).edges = ∅) ⊆
        ((Finset.univ \ S₁) \ Nv).powersetCard s₂ := by
      intro S₂ hS₂
      obtain ⟨hS₂pow, hS₂emp⟩ := mem_filter.mp hS₂
      obtain ⟨hS₂sub, hS₂card⟩ := mem_powersetCard.mp hS₂pow
      refine mem_powersetCard.mpr ⟨fun w hw ↦ mem_sdiff.mpr ⟨hS₂sub hw, fun hwNv ↦ ?_⟩, hS₂card⟩
      have hedge : ({v, w} : Finset (Fin n)) ∈ H.edges := (mem_filter.mp hwNv).2
      have hsubU : ({v, w} : Finset (Fin n)) ⊆ S₁ ∪ S₂ := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxw
        · exact mem_union_left _ hvS₁
        · exact mem_union_right _ (mem_singleton.mp hxw ▸ hw)
      have hin : ({v, w} : Finset (Fin n)) ∈ (H.induce (S₁ ∪ S₂)).edges :=
        UniformHypergraph.mem_induce_edges_iff.mpr ⟨hedge, hsubU⟩
      rw [hS₂emp] at hin
      exact notMem_empty _ hin
    have hNv_le : Nv.card ≤ n - s₁ := by
      have h1 : Nv.card ≤ (Finset.univ \ S₁).card := card_le_card (filter_subset _ _)
      rw [card_sdiff_of_subset (subset_univ S₁), card_univ, Fintype.card_fin, hS₁card] at h1
      exact h1
    have hcard_le : (((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
          (H.induce (S₁ ∪ S₂)).edges = ∅).card ≤ (n - s₁ - Nv.card).choose s₂ := by
      have hc := card_le_card hfilt_sub
      rw [card_powersetCard, card_sdiff_of_subset (filter_subset _ _),
        card_sdiff_of_subset (subset_univ S₁), card_univ, Fintype.card_fin, hS₁card] at hc
      exact hc
    have hch_pos : (0 : ℝ) < ((n - s₁).choose s₂ : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s₂ ≤ n - s₁)
    have hexp_step := choose_sub_div_choose_le_exp hNv_le
      (by omega : s₂ ≤ n - s₁) (by omega : 0 < n - s₁)
    have h12 : (12 : ℝ) ≤ (Nv.card : ℝ) * (s₂ : ℝ) / ((n - s₁ : ℕ) : ℝ) := by
      have hns₁_pos : (0 : ℝ) < ((n - s₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - s₁ by omega)
      have hns₁_le : ((n - s₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s₁
      have h1 : (ε / 4) * (n : ℝ) * (1 / (20 * ε ^ 2)) ≤ (Nv.card : ℝ) * (s₂ : ℝ) :=
        mul_le_mul hNv_ge hs₂_ge (by positivity) (Nat.cast_nonneg _)
      have h2 : (ε / 4) * (n : ℝ) * (1 / (20 * ε ^ 2)) = (1 / (80 * ε)) * (n : ℝ) := by
        field_simp [hε0.ne']; ring
      have h3 : (12 : ℝ) ≤ 1 / (80 * ε) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [le_div_iff₀ hns₁_pos]
      nlinarith only [h1, h2, h3, hns₁_le, hn_pos]
    have hexp_le : Real.exp (-((Nv.card : ℝ) * (s₂ : ℝ) / ((n - s₁ : ℕ) : ℝ))) ≤ Real.exp (-12) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdiv := (div_le_iff₀ hch_pos).mp (hexp_step.trans hexp_le)
    exact (Nat.cast_le.mpr hcard_le).trans hdiv
  have hpartB : (∑ S₁ ∈ P1_hit,
      ((((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
        (H.induce (S₁ ∪ S₂)).edges = ∅).card : ℝ)) ≤
      (n.choose s₁ : ℝ) * (Real.exp (-12) * ((n - s₁).choose s₂ : ℝ)) := by
    calc
      ∑ S₁ ∈ P1_hit, ((((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
          (H.induce (S₁ ∪ S₂)).edges = ∅).card : ℝ)
          ≤ ∑ _S₁ ∈ P1_hit, Real.exp (-12) * ((n - s₁).choose s₂ : ℝ) :=
        Finset.sum_le_sum hhit_each
      _ = (P1_hit.card : ℝ) * (Real.exp (-12) * ((n - s₁).choose s₂ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose s₁ : ℝ) * (Real.exp (-12) * ((n - s₁).choose s₂ : ℝ)) := by
        have hle : (P1_hit.card : ℝ) ≤ (n.choose s₁ : ℝ) := by
          have : P1_hit.card ≤ P1.card := card_le_card (filter_subset _ _)
          rw [card_powersetCard, card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hle (by positivity)
  -- Divide double counting by n.choose s * s.choose s₁ = n.choose s₁ * (n - s₁).choose s₂
  have hchoose_id : (n.choose s : ℝ) * (s.choose s₁ : ℝ) =
      (n.choose s₁ : ℝ) * ((n - s₁).choose s₂ : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) hs₁_le_s)
  have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le_n
  have hss1_pos : (0 : ℝ) < (s.choose s₁ : ℝ) := by exact_mod_cast Nat.choose_pos hs₁_le_s
  have hns1_pos : (0 : ℝ) < (n.choose s₁ : ℝ) := by
    exact_mod_cast Nat.choose_pos (hs₁_le_s.trans hs_le_n)
  have hns2_pos : (0 : ℝ) < ((n - s₁).choose s₂ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s₂ ≤ n - s₁)
  have hE₀_prob : sampleAcceptProb H s (fun _ HS ↦ HS.edges = ∅) ≤
      Real.exp (-6) + Real.exp (-12) := by
    rw [sampleAcceptProb_eq_card_div, Fintype.card_fin]
    have hdc_r : (E₀.card : ℝ) * (s.choose s₁ : ℝ) ≤
        ((n - T.card).choose s₁ : ℝ) * ((n - s₁).choose s₂ : ℝ) +
          (n.choose s₁ : ℝ) * (Real.exp (-12) * ((n - s₁).choose s₂ : ℝ)) := by
      have h1 : (E₀.card : ℝ) * (s.choose s₁ : ℝ) ≤
          ∑ S₁ ∈ P1, ((((Finset.univ \ S₁).powersetCard s₂).filter fun S₂ ↦
            (H.induce (S₁ ∪ S₂)).edges = ∅).card : ℝ) := by exact_mod_cast hdc_nat
      rw [hP1_part, Finset.sum_union hP1_disj] at h1
      linarith
    have hmiss_exp : ((n - T.card).choose s₁ : ℝ) / (n.choose s₁ : ℝ) ≤ Real.exp (-6) := by
      have hT_le_n : T.card ≤ n := by
        have := card_le_univ T; simpa using this
      have h1 := choose_sub_div_choose_le_exp hT_le_n (hs₁_le_s.trans hs_le_n) hn_pos_nat
      have h6 : (6 : ℝ) ≤ (T.card : ℝ) * (s₁ : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hm := mul_le_mul hT_ge hs₁_ge (by positivity) (Nat.cast_nonneg _)
        have hrew : (3 / 2 : ℝ) * ε * (n : ℝ) * (4 / ε) = 6 * (n : ℝ) := by
          field_simp [hε0.ne']; ring
        linarith
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hmiss_mul : ((n - T.card).choose s₁ : ℝ) ≤ Real.exp (-6) * (n.choose s₁ : ℝ) :=
      (div_le_iff₀ hns1_pos).mp hmiss_exp
    have hnum_le : (E₀.card : ℝ) * (s.choose s₁ : ℝ) ≤
        (Real.exp (-6) + Real.exp (-12)) * ((n.choose s : ℝ) * (s.choose s₁ : ℝ)) := by
      rw [hchoose_id]
      have hA_le : ((n - T.card).choose s₁ : ℝ) * ((n - s₁).choose s₂ : ℝ) ≤
          Real.exp (-6) * (n.choose s₁ : ℝ) * ((n - s₁).choose s₂ : ℝ) :=
        mul_le_mul_of_nonneg_right hmiss_mul hns2_pos.le
      linarith
    have hdiv1 : (E₀.card : ℝ) ≤ (Real.exp (-6) + Real.exp (-12)) * (n.choose s : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hss1_pos
    exact (div_le_iff₀ hns_pos).mpr hdiv1
  have he6 : Real.exp (-6) ≤ 1 / 64 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (64 : ℝ) ≤ Real.exp 6 := by
      have : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
        rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h1 6
      norm_num at this; exact this
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have he12 : Real.exp (-12) ≤ 1 / 64 :=
    (Real.exp_le_exp.mpr (by norm_num : (-12 : ℝ) ≤ -6)).trans he6
  linarith [hmono.trans hE₀_prob]


end Papers.arxiv_2607_13011
