module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.SymmetrizationBounds
public import PaperLib.SetTheory.Descriptive.VitaliSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regression Sample Complexity, Corrected Pseudo-Dimension Bound, and Counterexamples

Formalizes the regression branch of Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and
Brugiapaglia (`arXiv:2605.07097v1`):

1. **Covering-number Rademacher tail bound** (`rademacher_tail_of_hasPseudoDimLe`) for
   `[0, 1]`-valued parametric families of bounded pseudo-dimension `HasPseudoDimLe`.
2. **Definable regression sample complexity**: `compositeLossClass`, Theorem B.9
   (`definable_regression_generalized`), definable-map corollary
   (`definable_map_regression_sample_complexity`), and Theorem 3.2
   (`gnn_regression_sample_complexity`) for `𝔾`-neural networks.
3. **Repaired Lemma B.6 and three boundary/measurability counterexamples**: proves the corrected
   uniform deviation bound `countable_pseudoDim_generalization_bound`, and formalizes three
   counterexamples refuting literal `lem:Pd_2_Gen` (`d = 0`, unshifted `d = 1` on `[0, 1]`,
   and Vitali non-measurability).
4. **Remark B.7 (`Lipschitz Losses May Destroy Definability`)**: proves `linearScaleClass` has
   pseudo-dimension at most `2`, `sinLoss` is `[0, 1]`-valued and `1 / 2`-Lipschitz, and the
   sine-composed class has infinite pseudo-dimension `⊤` via base-4 shattering.

## Main declarations

- `regressionSampleConst`, `rademacher_tail_of_hasPseudoDimLe`
- `compositeLossClass`, `pairFinAppendHomeomorph`, `definable_regression_generalized`,
  `definable_map_regression_sample_complexity`, `gnn_regression_sample_complexity`
- `countable_pseudoDim_generalization_bound`, `pointIndicatorClass`, `clampFirstLoss`,
  `posSecondLoss`, `lem_Pd_2_Gen_counterexample_pdim_zero`,
  `lem_Pd_2_Gen_counterexample_pdim_one`, `lem_Pd_2_Gen_counterexample_nonmeasurable_slice_eq`,
  `lem_Pd_2_Gen_counterexample_nonmeasurable`
- `linearScaleClass`, `sinLoss`, `linearScaleClass_hasPseudoDimLe`,
  `linearScaleClass_pseudoDim_lt_top`, `sinLoss_mem_Icc`, `sinLoss_lipschitz`,
  `sinLoss_comp_linearScaleClass_pseudoDim_eq_top`, `linearScaleClassFin`,
  `linearScaleClassFin_pseudoDim_lt_top`, `sinLoss_compositeLossClass_pseudoDim_eq_top`

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{thrm:reg}` (`L551-580`): `gnn_regression_sample_complexity`.
  - `\label{eq:compositeclass}` (`L1720-1726`): `compositeLossClass`.
  - `\label{lem:Pd_2_Gen}` (`L1713-1818`): `countable_pseudoDim_generalization_bound` and
    counterexamples `lem_Pd_2_Gen_counterexample_pdim_zero`,
    `lem_Pd_2_Gen_counterexample_pdim_one`, `lem_Pd_2_Gen_counterexample_nonmeasurable`.
  - Remark B.7 (`L1834-1836`): `linearScaleClass`, `sinLoss`, `linearScaleClass_hasPseudoDimLe`,
    `sinLoss_lipschitz`, `sinLoss_comp_linearScaleClass_pseudoDim_eq_top`,
    `sinLoss_compositeLossClass_pseudoDim_eq_top`.
  - `\label{thrm:definability__2__generalizability___regression}` (`L1841-1886`):
    `definable_regression_generalized`.

## Formalization Notes

See `Papers/arxiv-2605.07097/README.md` (`## Formalization Notes`) for the boundary and
measurability refinements on literal Lemma B.6 (`\label{lem:Pd_2_Gen}`,
`00___arxiv.tex:1713-1818`), proved here in `lem_Pd_2_Gen_counterexample_pdim_zero`,
`lem_Pd_2_Gen_counterexample_pdim_one`, and `lem_Pd_2_Gen_counterexample_nonmeasurable`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open MeasureTheory Set Function
open Real (OMinimalStructure)
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Covering-Number Rademacher Tail Bound for `HasPseudoDimLe` Families -/

/-- Universal constant `C = 2000` in the finite-sample regression complexity bounds. -/
def regressionSampleConst : ℝ := 2000

lemma regressionSampleConst_def : regressionSampleConst = 2000 := by rfl

/-- Positivity of `regressionSampleConst`. -/
theorem regressionSampleConst_pos : 0 < regressionSampleConst := by
  rw [regressionSampleConst_def]; norm_num

/-- `regressionSampleConst` exceeds `1`. -/
theorem one_lt_regressionSampleConst : 1 < regressionSampleConst := by
  rw [regressionSampleConst_def]; norm_num

private lemma one_lt_log_of_three_le {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < Real.log ((K : ℝ) / ε) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlt : Real.exp 1 < (K : ℝ) / ε :=
    Real.exp_one_lt_three.trans ((lt_div_iff₀ hε0).mpr (by nlinarith))
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt

private lemma half_lt_log_of_two_le {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 / 2 : ℝ) < Real.log ((K : ℝ) / ε) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_three.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlt : Real.exp (1 / 2 : ℝ) < (K : ℝ) / ε :=
    hexp_half.trans ((lt_div_iff₀ hε0).mpr (by nlinarith))
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  simpa [Real.log_exp] using Real.log_le_log (by norm_num)
    (by nlinarith [Real.exp_one_gt_two] : (4 : ℝ) ≤ Real.exp 2)

private lemma log_4096_mul_exp_one_le_14 : Real.log (4096 * Real.exp 1) ≤ 14 := by
  have hpow := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide : 14 ≠ 0)
  have he14 : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : (4096 * Real.exp 1 : ℝ) < 2 ^ 14 := by norm_num; linarith [Real.exp_one_lt_three]
  simpa [Real.log_exp] using
    Real.log_le_log (by positivity) (by linarith : 4096 * Real.exp 1 ≤ Real.exp 14)

private lemma log_512_mul_exp_one_le_11 : Real.log (512 * Real.exp 1) ≤ 11 := by
  have hpow := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide : 11 ≠ 0)
  have he11 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : (512 * Real.exp 1 : ℝ) < 2 ^ 11 := by norm_num; linarith [Real.exp_one_lt_three]
  simpa [Real.log_exp] using
    Real.log_le_log (by positivity) (by linarith : 512 * Real.exp 1 ≤ Real.exp 11)

/-- **Covering-number Rademacher tail bound** for any `[0, 1]`-valued parametric family
`realParamFamilyUniv X g` with `HasPseudoDimLe (realParamFamilyUniv X g) d`. -/
theorem rademacher_tail_of_hasPseudoDimLe {p k d N : ℕ} {X : Set (Fin p → ℝ)} (hX : X.Nonempty)
    {g : (Fin (k + p) → ℝ) → ℝ} (hg01 : ∀ z ∈ jointDomain Set.univ X, g z ∈ Set.Icc (0 : ℝ) 1)
    (hpdim : ProbabilityTheory.HasPseudoDimLe (realParamFamilyUniv X g) d) (hN : 0 < N)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hSample : regressionSampleConst * ((max d 3 : ℕ) * (Real.log ((max d 3 : ℕ) / ε)) ^ 2 +
      Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ))
    (z z' : Fin N → Fin k → ℝ) :
    (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
      {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
        ((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ))|} ≤ δ / 2 := by
  let d' : ℕ := max d 1
  let K : ℕ := max d 3
  have hd'_pos : 1 ≤ d' := le_max_right d 1
  have hd'_le_K : d' ≤ K := max_le_max le_rfl (by omega)
  have hpdim' : ProbabilityTheory.HasPseudoDimLe (realParamFamilyUniv X g) d' :=
    hpdim.mono_dim (le_max_left d 1)
  have hlog_gt1 : 1 < Real.log ((K : ℝ) / ε) := one_lt_log_of_three_le (le_max_right d 3) hε0 hε1
  have hlog_sq_ge1 : 1 ≤ (Real.log ((K : ℝ) / ε)) ^ 2 := by nlinarith
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_lt1 : ε ^ 2 < 1 := by nlinarith
  have hN_ge_K : (K : ℝ) ≤ (N : ℝ) :=
    (show (K : ℝ) ≤ regressionSampleConst * ((K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 +
        Real.log (1 / δ)) / ε ^ 2 by
      rw [regressionSampleConst_def, le_div_iff₀ hε2_pos]; nlinarith).trans hSample
  have hd'_le_NN : d' ≤ N + N :=
    (hd'_le_K.trans (Nat.cast_le.mp hN_ge_K)).trans (Nat.le_add_right N N)
  let w : Fin (N + N) → Fin k → ℝ := Fin.append z z'
  let η : ℝ≥0 := ⟨ε / 16, by positivity⟩
  have hη_pos : 0 < (η : ℝ) := show 0 < ε / 16 by positivity
  have hη_le2 : (η : ℝ) ≤ 2 * 1 := show ε / 16 ≤ 2 * 1 by linarith
  have hbdd : ∀ f ∈ realParamFamilyUniv X g, ∀ a, |f a| ≤ (1 : ℝ) := by
    intro f hf a
    obtain ⟨θ, hθ, rfl⟩ := mem_realParamFamilyUniv_iff.mp hf
    have hm := hg01 (Fin.append a θ) (append_mem_jointDomain_iff.mpr ⟨trivial, hθ⟩)
    exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have hcov_ne : Metric.coveringNumber η (ProbabilityTheory.evalSet (realParamFamilyUniv X g) w) ≠
      ⊤ :=
    hpdim'.coveringNumber_evalSet_ne_top hbdd hη_pos w
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_enc⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne
  let t : Finset (Fin (N + N) → ℝ) := hC_fin.toFinset
  have ht_ne : t.Nonempty := by
    rcases hX with ⟨θ₀, hθ₀⟩
    have hne : (ProbabilityTheory.evalSet (realParamFamilyUniv X g) w).Nonempty :=
      ⟨_, _, mem_realParamFamilyUniv_iff.mpr ⟨θ₀, hθ₀, rfl⟩, rfl⟩
    exact Finset.coe_nonempty.mp (hC_fin.coe_toFinset.symm ▸ hC_cov.nonempty hne)
  have ht_card : t.card =
      (Metric.coveringNumber η (ProbabilityTheory.evalSet (realParamFamilyUniv X g) w)).toNat :=
    Nat.cast_injective <| by rw [← Set.encard_coe_eq_coe_finsetCard, hC_fin.coe_toFinset,
      hC_enc, ENat.natCast_toNat hcov_ne]
  have ht_cov : ∀ θ ∈ X, ∃ u ∈ t, ∀ j : Fin (N + N), |g (Fin.append (w j) θ) - u j| ≤ ε / 16 := by
    intro θ hθ
    obtain ⟨u, huC, hed⟩ := hC_cov ⟨_, mem_realParamFamilyUniv_iff.mpr ⟨θ, hθ, rfl⟩, rfl⟩
    have hdist : dist (fun j : Fin (N + N) ↦ g (Fin.append (w j) θ)) u ≤ (η : ℝ) := by
      simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using hed
    refine ⟨u, hC_fin.mem_toFinset.mpr huC, fun j ↦ ?_⟩
    change |g (Fin.append (w j) θ) - u j| ≤ (η : ℝ)
    rw [← Real.dist_eq]; exact (dist_pi_le_iff hη_pos.le).mp hdist j
  let ρ : Measure (Fin N → ℤˣ) := Measure.pi fun _ : Fin N ↦ radSignMeasure
  let bad : Set (Fin N → ℤˣ) := {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
    ((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ))|}
  let cell : (Fin (N + N) → ℝ) → Set (Fin N → ℤˣ) := fun u ↦ {σ | ε / 4 ≤ |(1 / (N : ℝ)) *
    ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (u (Fin.castAdd N i) - u (Fin.natAdd N i))|}
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbad_sub : bad ⊆ ⋃ u ∈ t, cell u := by
    intro σ ⟨θ, hθ, hlt⟩
    obtain ⟨u, hut, hu⟩ := ht_cov θ hθ
    refine Set.mem_iUnion₂.mpr ⟨u, hut, ?_⟩
    have hterm : ∀ i : Fin N,
        |((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ)) -
          ((σ i : ℤ) : ℝ) * (u (Fin.castAdd N i) - u (Fin.natAdd N i))| ≤ ε / 8 := fun i ↦ by
      have h1 : |g (Fin.append (z i) θ) - u (Fin.castAdd N i)| ≤ ε / 16 := by
        have h := hu (Fin.castAdd N i); dsimp only [w] at h; rwa [Fin.append_left] at h
      have h2 : |g (Fin.append (z' i) θ) - u (Fin.natAdd N i)| ≤ ε / 16 := by
        have h := hu (Fin.natAdd N i); dsimp only [w] at h; rwa [Fin.append_right] at h
      have hsign : |((σ i : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
      rw [← mul_sub, abs_mul, hsign, one_mul]
      calc |(g (Fin.append (z i) θ) - g (Fin.append (z' i) θ)) -
            (u (Fin.castAdd N i) - u (Fin.natAdd N i))|
          = |(g (Fin.append (z i) θ) - u (Fin.castAdd N i)) -
              (g (Fin.append (z' i) θ) - u (Fin.natAdd N i))| := by ring_nf
        _ ≤ |g (Fin.append (z i) θ) - u (Fin.castAdd N i)| +
            |g (Fin.append (z' i) θ) - u (Fin.natAdd N i)| := abs_sub _ _
        _ ≤ ε / 8 := by linarith
    have hdiff : |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
          (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ)) -
        (1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
          (u (Fin.castAdd N i) - u (Fin.natAdd N i))| ≤ ε / 8 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (one_div_nonneg.mpr hNR.le)]
      have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i)
      exact (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hNR.le)).trans_eq
        (by simp [Finset.card_univ, hNR.ne'])
    have htri := (abs_sub_abs_le_abs_sub
      ((1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
        (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ)))
      ((1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
        (u (Fin.castAdd N i) - u (Fin.natAdd N i)))).trans hdiff
    dsimp only [cell, Set.mem_ofPred_eq]; linarith
  have hcell_le : ∀ u ∈ t, ρ.real (cell u) ≤ 2 * Real.exp (-(N : ℝ) * ε ^ 2 / 32) := by
    intro u hut
    obtain ⟨_, hmem, rfl⟩ := hC_sub (hC_fin.mem_toFinset.mp hut)
    obtain ⟨θ, hθ, rfl⟩ := mem_realParamFamilyUniv_iff.mp hmem
    have hd_bdd : ∀ i : Fin N,
        |g (Fin.append (w (Fin.castAdd N i)) θ) - g (Fin.append (w (Fin.natAdd N i)) θ)| ≤ 1 :=
      fun i ↦ by
        have h1 := hg01 (Fin.append (w (Fin.castAdd N i)) θ)
          (append_mem_jointDomain_iff.mpr ⟨trivial, hθ⟩)
        have h2 := hg01 (Fin.append (w (Fin.natAdd N i)) θ)
          (append_mem_jointDomain_iff.mpr ⟨trivial, hθ⟩)
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    exact (rademacher_sum_hoeffding hN _ hd_bdd (by positivity : 0 ≤ ε / 4)).trans_eq (by ring_nf)
  have hunion : ρ.real bad ≤ 2 * (t.card : ℝ) * Real.exp (-(N : ℝ) * ε ^ 2 / 32) := by
    calc ρ.real bad
        ≤ ρ.real (⋃ u ∈ t, cell u) := measureReal_mono hbad_sub (measure_ne_top ρ _)
      _ ≤ ∑ u ∈ t, ρ.real (cell u) := measureReal_biUnion_finset_le t cell
      _ ≤ ∑ _u ∈ t, 2 * Real.exp (-(N : ℝ) * ε ^ 2 / 32) := Finset.sum_le_sum hcell_le
      _ = 2 * (t.card : ℝ) * Real.exp (-(N : ℝ) * ε ^ 2 / 32) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have ht_le_pow : (t.card : ℝ) ≤ (64 * Real.exp 1 * (N : ℝ) / (ε * (d' : ℝ))) ^ d' := by
    rw [ht_card]
    refine (hpdim'.coveringNumber_evalSet_le_exp_mul_div_pow hbdd hd'_pos hd'_le_NN
      hη_pos hη_le2 w).trans_eq ?_
    congr 1; rw [show ((N + N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring, show (η : ℝ) = ε / 16 by
      rfl]; ring
  have hd'_posR : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'_pos
  have ht_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht_ne.card_pos
  have hlog_card : Real.log (t.card : ℝ) ≤
      (N : ℝ) * ε ^ 2 / 64 + 17 * ((K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2) := by
    have h1 : Real.log (t.card : ℝ) ≤
        (d' : ℝ) * Real.log (64 * Real.exp 1 * (N : ℝ) / (ε * (d' : ℝ))) := by
      have hl := Real.log_le_log ht_pos ht_le_pow; rwa [Real.log_pow] at hl
    have hsplit : 64 * Real.exp 1 * (N : ℝ) / (ε * (d' : ℝ)) =
        ((N : ℝ) * ε ^ 2 / (64 * (d' : ℝ))) * (4096 * Real.exp 1 * (1 / ε) ^ 3) := by
      field_simp [hε0.ne', hd'_posR.ne']; norm_num
    have hlog_split : Real.log (64 * Real.exp 1 * (N : ℝ) / (ε * (d' : ℝ))) =
        Real.log ((N : ℝ) * ε ^ 2 / (64 * (d' : ℝ))) +
          Real.log (4096 * Real.exp 1) + 3 * Real.log (1 / ε) := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hlog_f1 : Real.log ((N : ℝ) * ε ^ 2 / (64 * (d' : ℝ))) ≤
        (N : ℝ) * ε ^ 2 / (64 * (d' : ℝ)) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog_f2 : Real.log (4096 * Real.exp 1) ≤ 14 * (Real.log ((K : ℝ) / ε)) ^ 2 := by
      linarith [log_4096_mul_exp_one_le_14, hlog_sq_ge1]
    have hlog_f3 : 3 * Real.log (1 / ε) ≤ 3 * (Real.log ((K : ℝ) / ε)) ^ 2 := by
      have hll := Real.log_le_log (by positivity : 0 < 1 / ε)
        (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K)) hε0.le)
      nlinarith
    have hd'_le_KR : (d' : ℝ) ≤ K := by exact_mod_cast hd'_le_K
    calc Real.log (t.card : ℝ)
        ≤ (d' : ℝ) * (Real.log ((N : ℝ) * ε ^ 2 / (64 * (d' : ℝ))) +
            Real.log (4096 * Real.exp 1) + 3 * Real.log (1 / ε)) := hlog_split ▸ h1
      _ ≤ (d' : ℝ) * ((N : ℝ) * ε ^ 2 / (64 * (d' : ℝ)) + 17 * (Real.log ((K : ℝ) / ε)) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hd'_posR.le
      _ = (N : ℝ) * ε ^ 2 / 64 + (d' : ℝ) * (17 * (Real.log ((K : ℝ) / ε)) ^ 2) := by
          field_simp [hd'_posR.ne']
      _ ≤ (N : ℝ) * ε ^ 2 / 64 + 17 * ((K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2) := by nlinarith
  have hSample_prod : (K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 + Real.log (1 / δ) ≤
      (N : ℝ) * ε ^ 2 / 2000 := by
    have h1 := (div_le_iff₀ hε2_pos).mp hSample; rw [regressionSampleConst_def] at h1; linarith
  have hlog4_le : Real.log 4 ≤ (K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 := by
    have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    exact log_four_le_two.trans (by nlinarith)
  have hlog_tot : Real.log (4 * (t.card : ℝ) * (1 / δ)) ≤ (N : ℝ) * ε ^ 2 / 32 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) ht_pos.ne']
    have hKK_nn : 0 ≤ (K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 := by positivity
    linarith
  have hexp_tot : 4 * (t.card : ℝ) * (1 / δ) ≤ Real.exp ((N : ℝ) * ε ^ 2 / 32) := by
    have h1 := Real.exp_le_exp.mpr hlog_tot; rwa [Real.exp_log (by positivity)] at h1
  have htail_le : 2 * (t.card : ℝ) * Real.exp (-(N : ℝ) * ε ^ 2 / 32) ≤ δ / 2 := by
    have hepos : 0 < Real.exp ((N : ℝ) * ε ^ 2 / 32) := Real.exp_pos _
    rw [show -(N : ℝ) * ε ^ 2 / 32 = -((N : ℝ) * ε ^ 2 / 32) by ring, Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_right hexp_tot
      (by positivity : 0 ≤ (δ / 2) * (Real.exp ((N : ℝ) * ε ^ 2 / 32))⁻¹)
    refine (le_trans (le_of_eq (by field_simp [hδ0.ne']; norm_num)) hmul).trans_eq ?_
    field_simp [hepos.ne']
  exact hunion.trans htail_le

/-! ### 2. Composite Loss Classes, Theorem B.9, and Theorem 3.2 -/

/-- Composite loss function class `ℱ_ℓ := {(x, y) ↦ ℓ(f(x), y) | f ∈ ℱ}`
(`\label{eq:compositeclass}`). -/
def compositeLossClass {n m : ℕ} (ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ)))
    (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) : Set ((Fin n → ℝ) × (Fin m → ℝ) → ℝ) :=
  (fun f p ↦ ℓ (f p.1) p.2) '' ℱ

lemma compositeLossClass_def {n m : ℕ} (ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ)))
    (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) :
    compositeLossClass ℱ ℓ = (fun f p ↦ ℓ (f p.1) p.2) '' ℱ := by rfl

/-- Membership characterization for `compositeLossClass`. -/
@[simp] theorem mem_compositeLossClass_iff {n m : ℕ} {ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ))}
    {ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ} {h : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} :
    h ∈ compositeLossClass ℱ ℓ ↔ ∃ f ∈ ℱ, (fun p ↦ ℓ (f p.1) p.2) = h := by rfl

/-- `compositeLossClass ℱ ℓ` is nonempty iff `ℱ` is nonempty. -/
theorem compositeLossClass_nonempty_iff {n m : ℕ} {ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ))}
    {ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ} :
    (compositeLossClass ℱ ℓ).Nonempty ↔ ℱ.Nonempty := Set.image_nonempty

/-- Countability of `ℱ` implies countability of `compositeLossClass ℱ ℓ`. -/
theorem countable_compositeLossClass {n m : ℕ} {ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ))}
    (hℱ : ℱ.Countable) (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) :
    (compositeLossClass ℱ ℓ).Countable := hℱ.image _

/-- Canonical homeomorphism `((Fin n → ℝ) × (Fin m → ℝ)) ≃ₜ (Fin (n + m) → ℝ)` given by
`Fin.append` and `(splitLeft, splitRight)`. -/
def pairFinAppendHomeomorph (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₜ (Fin (n + m) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun z := (OMinimalStructure.splitLeft z, OMinimalStructure.splitRight z)
  left_inv p := by ext i <;> simp
  right_inv z := OMinimalStructure.append_splitLeft_splitRight z
  continuous_toFun := by
    refine continuous_pi fun idx ↦ Fin.addCases ?_ ?_ idx
    · intro i; simp_rw [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
    · intro j; simp_rw [Fin.append_right]; exact (continuous_apply j).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i))
    (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j))

lemma pairFinAppendHomeomorph_def (n m : ℕ) :
    pairFinAppendHomeomorph n m =
      { toFun := fun p ↦ Fin.append p.1 p.2
        invFun := fun z ↦ (OMinimalStructure.splitLeft z, OMinimalStructure.splitRight z)
        left_inv := fun p ↦ by ext i <;> simp
        right_inv := fun z ↦ OMinimalStructure.append_splitLeft_splitRight z
        continuous_toFun := by
          refine continuous_pi fun idx ↦ Fin.addCases ?_ ?_ idx
          · intro i; simp_rw [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
          · intro j; simp_rw [Fin.append_right]; exact (continuous_apply j).comp continuous_snd
        continuous_invFun := Continuous.prodMk
          (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i))
          (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j)) } := by rfl

/-- Forward evaluation of `pairFinAppendHomeomorph`. -/
@[simp] theorem pairFinAppendHomeomorph_apply {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    pairFinAppendHomeomorph n m p = Fin.append p.1 p.2 := by rfl

/-- Inverse evaluation of `pairFinAppendHomeomorph`. -/
@[simp] theorem pairFinAppendHomeomorph_symm_apply {n m : ℕ} (z : Fin (n + m) → ℝ) :
    (pairFinAppendHomeomorph n m).symm z =
      (OMinimalStructure.splitLeft z, OMinimalStructure.splitRight z) := by rfl

private lemma sSup_abs_integral_sub_emp_le_one {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ι : Type*} (I : Set ι) (hIne : I.Nonempty)
    {h : ι → α → ℝ} (hm : ∀ θ ∈ I, Measurable (h θ)) (h01 : ∀ θ ∈ I, ∀ a, h θ a ∈ Set.Icc 0 1)
    {N : ℕ} (hN : 0 < N) (w : Fin N → α) :
    sSup {r : ℝ | ∃ θ ∈ I,
      r = |∫ a, h θ a ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, h θ (w i)|} ≤ 1 := by
  refine csSup_le (by rcases hIne with ⟨θ₀, hθ₀⟩; exact ⟨_, θ₀, hθ₀, rfl⟩) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hInt : Integrable (h θ) P := Integrable.of_bound (hm θ hθ).aestronglyMeasurable 1
    (ae_of_all P fun a ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(h01 θ hθ a).1], (h01 θ hθ a).2⟩)
  have hI0 : 0 ≤ ∫ a, h θ a ∂P := integral_nonneg fun a ↦ (h01 θ hθ a).1
  have hI1 : ∫ a, h θ a ∂P ≤ 1 := by
    simpa [integral_const, probReal_univ] using
      integral_mono hInt (integrable_const (1 : ℝ)) fun a ↦ (h01 θ hθ a).2
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE0 : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, h θ (w i) :=
    mul_nonneg (one_div_nonneg.mpr hNR.le) (Finset.sum_nonneg fun i _ ↦ (h01 θ hθ (w i)).1)
  have hE1 : (1 / (N : ℝ)) * ∑ i : Fin N, h θ (w i) ≤ 1 := by
    have hsum : ∑ i : Fin N, h θ (w i) ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (h01 θ hθ (w i)).2
    exact (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hNR.le)).trans_eq
      (by simp [Finset.card_univ, hNR.ne'])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem B.9 (Definability Implies Learning Is Possible — Regression Case)**: for any
`S`-definable nonempty parameter set `X ⊆ ℝ^p`, jointly `S`-definable map `f : ℝ^n × X → ℝ^m`,
and `[0, 1]`-valued `S`-definable loss `ℓ : ℝ^m × ℝ^m → [0, 1]`, there exists a constant `K > 0`
(with universal constant `C = regressionSampleConst`) giving high-probability uniform
generalization bounds for all Borel probability measures `P` and i.i.d. samples `Z`. -/
theorem definable_regression_generalized (S : OMinimalStructure) {m n p : ℕ}
    {X : Set (Fin p → ℝ)} (hXne : X.Nonempty) (hX : S.IsDefinable X)
    {f : (Fin (n + p) → ℝ) → (Fin m → ℝ)}
    (hf : S.IsDefinableMap (jointDomain Set.univ X) f)
    {ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hℓ : S.IsDefinableFun Set.univ (fun z : Fin (m + m) → ℝ ↦
      ℓ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)))
    (hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (P : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
      [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
      ∀ {Z : Fin N → Ω → (Fin n → ℝ) × (Fin m → ℝ)},
        (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
        ProbabilityTheory.iIndepFun Z μ →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
          (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ ∈ X,
          r = |∫ q, ℓ (f (Fin.append q.1 θ)) q.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Fin.append (Z i ω).1 θ)) (Z i ω).2|} ≤ ε} := by
  let g : (Fin ((n + m) + p) → ℝ) → ℝ := fun z ↦
    ℓ (f (Fin.append (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft z))
      (OMinimalStructure.splitRight z)))
      (OMinimalStructure.splitRight (OMinimalStructure.splitLeft z))
  let U : Set (Fin ((n + m) + p) → ℝ) := jointDomain Set.univ X
  have hU : S.IsDefinable U :=
    isDefinable_jointDomain (OMinimalStructure.IsDefinable.univ S (n + m)) hX
  have hsL : S.IsDefinableMap U OMinimalStructure.splitLeft := isDefinableMap_splitLeft S hU
  have hsR : S.IsDefinableMap U OMinimalStructure.splitRight := isDefinableMap_splitRight S hU
  have hf_in : S.IsDefinableMap U (fun z ↦
      Fin.append (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft z))
        (OMinimalStructure.splitRight z)) :=
    isDefinableMap_finAppend
      ((isDefinableMap_splitLeft S (OMinimalStructure.IsDefinable.univ S (n + m))).comp
        hsL (fun _ _ ↦ Set.mem_univ _))
      hsR
  have hMaps_f : Set.MapsTo (fun z ↦
      Fin.append (OMinimalStructure.splitLeft (OMinimalStructure.splitLeft z))
        (OMinimalStructure.splitRight z)) U (jointDomain Set.univ X) := fun z hz ↦
    append_mem_jointDomain_iff.mpr ⟨Set.mem_univ _, (mem_jointDomain_iff.mp hz).2⟩
  have hg : S.IsDefinableFun (jointDomain Set.univ X) g := by
    have hℓ_in := isDefinableMap_finAppend (hf.comp hf_in hMaps_f)
      ((isDefinableMap_splitRight S (OMinimalStructure.IsDefinable.univ S (n + m))).comp
        hsL (fun _ _ ↦ Set.mem_univ _))
    refine (hℓ.comp_map hℓ_in (fun _ _ ↦ Set.mem_univ _)).congr fun z _ ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
  have hg01 : ∀ z ∈ jointDomain Set.univ X, g z ∈ Set.Icc (0 : ℝ) 1 := fun z _ ↦ hℓ01 _ _
  obtain ⟨d, hpdim⟩ := exists_hasPseudoDimLe_realParamFamilyUniv hg
  let K_nat : ℕ := max d 3
  refine ⟨(K_nat : ℝ), by positivity, ?_⟩
  intro Ω _ μ _ P _ N hN Z hZm hZlaw hZind ε δ hε0 hδ0 hδ1 hSample
  have hg_slice : ∀ θ ∈ X, Measurable (fun a : Fin (n + m) → ℝ ↦ g (Fin.append a θ)) :=
    fun θ hθ ↦ measurable_slice_of_isDefinableFun hg hθ
  have hq_meas : ∀ θ ∈ X, Measurable (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦
      ℓ (f (Fin.append q.1 θ)) q.2) := fun θ hθ ↦ by
    have hEq : (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ ℓ (f (Fin.append q.1 θ)) q.2) =
        (fun a ↦ g (Fin.append a θ)) ∘ pairFinAppendHomeomorph n m := by
      ext q; simp [g, pairFinAppendHomeomorph_apply]
    rw [hEq]; exact (hg_slice θ hθ).comp (pairFinAppendHomeomorph n m).continuous.measurable
  by_cases hε1 : 1 ≤ ε
  · have hAll : ∀ ω : Ω, sSup {r : ℝ | ∃ θ ∈ X,
        r = |∫ q, ℓ (f (Fin.append q.1 θ)) q.2 ∂P -
          (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Fin.append (Z i ω).1 θ)) (Z i ω).2|} ≤ ε :=
      fun ω ↦ (sSup_abs_integral_sub_emp_le_one P X hXne hq_meas (fun θ _ _ ↦ hℓ01 _ _) hN
        (fun i ↦ Z i ω)).trans hε1
    rw [show {ω : Ω | sSup {r : ℝ | ∃ θ ∈ X,
        r = |∫ q, ℓ (f (Fin.append q.1 θ)) q.2 ∂P -
          (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Fin.append (Z i ω).1 θ)) (Z i ω).2|} ≤ ε} =
        Set.univ from Set.eq_univ_iff_forall.mpr hAll, probReal_univ]; linarith
  · push Not at hε1
    let e := pairFinAppendHomeomorph n m
    let P' : Measure (Fin (n + m) → ℝ) := P.map e
    have hP'_prob : IsProbabilityMeasure P' :=
      (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
    let Z' : Fin N → Ω → Fin (n + m) → ℝ := fun i ↦ e ∘ Z i
    have hZ'm : ∀ i, Measurable (Z' i) := fun i ↦ e.continuous.measurable.comp (hZm i)
    have hZ'law : ∀ i, ProbabilityTheory.HasLaw (Z' i) P' μ := fun i ↦
      ⟨(hZ'm i).aemeasurable, by
        rw [← AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
          (hZm i).aemeasurable, (hZlaw i).map_eq]⟩
    have hZ'ind : ProbabilityTheory.iIndepFun Z' μ :=
      hZind.comp (fun _ ↦ e) (fun _ ↦ e.continuous.measurable)
    have hlog_gt1 : 1 < Real.log ((K_nat : ℝ) / ε) :=
      one_lt_log_of_three_le (le_max_right d 3) hε0 hε1
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hNε : 2 ≤ (N : ℝ) * ε ^ 2 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hSample
      rw [regressionSampleConst_def] at h1
      have hK3 : (3 : ℝ) ≤ K_nat := by exact_mod_cast le_max_right d 3
      nlinarith
    have hSym := rademacher_tail_of_hasPseudoDimLe hXne hg01 hpdim hN hε0 hε1 hδ0 hδ1 hSample
    have hMain := definable_iid_symmetrization_ge P' hX hg hg01 hN hε0 hNε hZ'm hZ'law hZ'ind hSym
    rw [show 1 - 2 * (δ / 2) = 1 - δ by ring] at hMain
    have hInt_eq : ∀ θ ∈ X, ∫ a, g (Fin.append a θ) ∂P' =
        ∫ q, ℓ (f (Fin.append q.1 θ)) q.2 ∂P := fun θ hθ ↦ by
      dsimp only [P']
      rw [integral_map e.continuous.measurable.aemeasurable (hg_slice θ hθ).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all P fun q ↦ by simp [e, g, pairFinAppendHomeomorph_apply])
    have hSum_eq : ∀ (ω : Ω) (θ : Fin p → ℝ),
        ∑ i : Fin N, g (Fin.append (Z' i ω) θ) =
          ∑ i : Fin N, ℓ (f (Fin.append (Z i ω).1 θ)) (Z i ω).2 := fun ω θ ↦
      Finset.sum_congr rfl fun i _ ↦ by simp [Z', e, g, pairFinAppendHomeomorph_apply]
    refine hMain.trans (measureReal_mono fun ω hω ↦ ?_)
    dsimp only [Set.mem_ofPred_eq]
    refine csSup_le (by rcases hXne with ⟨θ₀, hθ₀⟩; exact ⟨_, θ₀, hθ₀, rfl⟩) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hInt_eq θ hθ, ← hSum_eq ω θ]
    exact hω θ hθ

/-- Convenience corollary of `definable_regression_generalized` for any jointly `S`-definable
map `f : (Fin n → ℝ) → (Fin P_dim → ℝ) → (Fin m → ℝ)` over `ℝ^{P_dim}`. -/
theorem definable_map_regression_sample_complexity (S : OMinimalStructure) {m n P_dim : ℕ}
    {f : (Fin n → ℝ) → (Fin P_dim → ℝ) → (Fin m → ℝ)}
    (hf : S.IsDefinableMap Set.univ (fun z : Fin (n + P_dim) → ℝ ↦
      f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)))
    {ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hℓ : S.IsDefinableFun Set.univ (fun z : Fin (m + m) → ℝ ↦
      ℓ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)))
    (hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (P : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
      [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
      ∀ {Z : Fin N → Ω → (Fin n → ℝ) × (Fin m → ℝ)},
        (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
        ProbabilityTheory.iIndepFun Z μ →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
          (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin P_dim → ℝ,
          r = |∫ q, ℓ (f q.1 θ) q.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Z i ω).1 θ) (Z i ω).2|} ≤ ε} := by
  let f' : (Fin (n + P_dim) → ℝ) → (Fin m → ℝ) := fun z ↦
    f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
  have hf' : S.IsDefinableMap (jointDomain Set.univ (Set.univ : Set (Fin P_dim → ℝ))) f' := by
    rwa [jointDomain_univ_univ]
  obtain ⟨K, hKpos, hBound⟩ := definable_regression_generalized S
    (Set.univ_nonempty : (Set.univ : Set (Fin P_dim → ℝ)).Nonempty)
    (OMinimalStructure.IsDefinable.univ S P_dim) hf' hℓ hℓ01
  refine ⟨K, hKpos, ?_⟩
  intro Ω _ μ _ P _ N hN Z hZm hZlaw hZind ε δ hε0 hδ0 hδ1 hSample
  refine (hBound P hN hZm hZlaw hZind hε0 hδ0 hδ1 hSample).trans_eq ?_
  congr 1; ext ω
  simp [f', OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]

/-- **Theorem 3.2 (Definability Implies Learning Is Possible — Regression Case)**: every
feedforward `𝔾`-neural network over a definable gate dictionary `DefinableGateDictionary S 𝔾`
admits finite regression sample complexity with universal constant `C = regressionSampleConst` and
`K > 0` depending only on `(S, f, ℓ)`. -/
theorem gnn_regression_sample_complexity {S : OMinimalStructure} {𝔾 : GateDictionary}
    (h𝔾 : DefinableGateDictionary S 𝔾) {m n P_dim : ℕ}
    {f : (Fin n → ℝ) → (Fin P_dim → ℝ) → (Fin m → ℝ)} (hf : IsGNeuralNetwork 𝔾 f)
    {ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hℓ : S.IsDefinableFun Set.univ (fun z : Fin (m + m) → ℝ ↦
      ℓ (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)))
    (hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (P : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
      [IsProbabilityMeasure P] {N : ℕ}, 0 < N →
      ∀ {Z : Fin N → Ω → (Fin n → ℝ) × (Fin m → ℝ)},
        (∀ i, Measurable (Z i)) → (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) →
        ProbabilityTheory.iIndepFun Z μ →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        regressionSampleConst * (K * (Real.log (K / ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤
          (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin P_dim → ℝ,
          r = |∫ q, ℓ (f q.1 θ) q.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Z i ω).1 θ) (Z i ω).2|} ≤ ε} :=
  definable_map_regression_sample_complexity S (isDefinableMap_of_isGNeuralNetwork h𝔾 hf) hℓ hℓ01

/-! ### 3. Repaired Lemma B.6 and Counterexamples to the Literal Lemma -/

private lemma sSup_compositeLossClass_eq_empiricalSupDiscrepancy {n m N : ℕ}
    (P : Measure ((Fin n → ℝ) × (Fin m → ℝ)))
    (ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ))) (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin N → (Fin n → ℝ) × (Fin m → ℝ)) :
    sSup {r : ℝ | ∃ f ∈ ℱ, r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (x i).1) (x i).2|} =
      ProbabilityTheory.empiricalSupDiscrepancy P (compositeLossClass ℱ ℓ) x := by
  rw [ProbabilityTheory.empiricalSupDiscrepancy_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_compositeLossClass_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun p ↦ ℓ (f p.1) p.2, ⟨f, hf, rfl⟩, ?_⟩
    rw [abs_sub_comm, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, one_div]
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, hf, ?_⟩
    rw [abs_sub_comm, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, one_div]

/-- **Repaired Lemma B.6 (Finite Pseudo-Dimension Implies Statistical Guarantees)**: adding
countability of `ℱ` (for Borel measurability of the supremum discrepancy) and clamping the
complexity parameter to `K = max (pseudoDim (compositeLossClass ℱ ℓ)).toNat 2` (so `K ≥ 2` and
`ln(K / ε) > 1/2` for `ε < 1`) yields the high-probability uniform generalization bound with
universal constant `regressionSampleConst = 2000`. -/
theorem countable_pseudoDim_generalization_bound {n m : ℕ}
    (ℱ : Set ((Fin n → ℝ) → (Fin m → ℝ))) (hℱne : ℱ.Nonempty) (hℱcount : ℱ.Countable)
    (hℱmeas : ∀ f ∈ ℱ, Measurable f) (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (hℓmeas : Measurable (Function.uncurry ℓ)) (hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ) < ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → (Fin n → ℝ) × (Fin m → ℝ)}
    (hZm : ∀ i, Measurable (Z i)) (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hSample : regressionSampleConst *
      (((max (ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat 2 : ℕ) : ℝ) *
        (Real.log (((max (ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat 2 : ℕ) : ℝ) /
          ε)) ^ 2 + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ)) :
    1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ f ∈ ℱ,
      r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Z i ω).1) (Z i ω).2|} ≤ ε} := by
  let 𝒢 := compositeLossClass ℱ ℓ
  have h𝒢count : 𝒢.Countable := countable_compositeLossClass hℱcount ℓ
  have h𝒢meas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact hℓmeas.comp (((hℱmeas f hf).comp measurable_fst).prodMk measurable_snd)
  by_cases hε1 : 1 ≤ ε
  · have hAll : ∀ ω : Ω, sSup {r : ℝ | ∃ f ∈ ℱ,
        r = |∫ p, ℓ (f p.1) p.2 ∂P -
          (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Z i ω).1) (Z i ω).2|} ≤ ε := fun ω ↦
      (sSup_abs_integral_sub_emp_le_one P ℱ hℱne (fun f hf ↦ h𝒢meas _ ⟨f, hf, rfl⟩)
        (fun _ _ _ ↦ hℓ01 _ _) hN (fun i ↦ Z i ω)).trans hε1
    rw [show {ω : Ω | sSup {r : ℝ | ∃ f ∈ ℱ, r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (Z i ω).1) (Z i ω).2|} ≤ ε} =
        Set.univ from Set.eq_univ_iff_forall.mpr hAll, probReal_univ]; linarith
  · push Not at hε1
    let d : ℕ := (ProbabilityTheory.pseudoDim 𝒢).toNat
    let K : ℕ := max d 2
    let d' : ℕ := max d 1
    have hd'_pos : 1 ≤ d' := le_max_right d 1
    have hd'_le_K : d' ≤ K := max_le_max le_rfl (by omega)
    have hpdim' : ProbabilityTheory.HasPseudoDimLe 𝒢 d' :=
      ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mp <| by
        rw [← ENat.natCast_toNat hfin.ne_top]; exact Nat.cast_le.mpr (le_max_left d 1)
    have hlog_gt : (1 / 2 : ℝ) < Real.log ((K : ℝ) / ε) :=
      half_lt_log_of_two_le (le_max_right d 2) hε0 hε1
    have hlog_sq_gt : (1 / 4 : ℝ) < (Real.log ((K : ℝ) / ε)) ^ 2 := by nlinarith
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hSample_prod : (K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 + Real.log (1 / δ) ≤
        (N : ℝ) * ε ^ 2 / 2000 := by
      have h1 := (div_le_iff₀ hε2_pos).mp hSample; rw [regressionSampleConst_def] at h1; linarith
    have hd'_le_N : d' ≤ N := by
      have hNε2 : (K : ℝ) ≤ (N : ℝ) * ε ^ 2 := by nlinarith
      have hε2_lt1 : ε ^ 2 < 1 := by nlinarith
      exact hd'_le_K.trans (Nat.cast_le.mp (hNε2.trans (mul_le_of_le_one_right
        (Nat.cast_nonneg N) hε2_lt1.le)))
    let α := (Fin n → ℝ) × (Fin m → ℝ)
    let embedUnit : α → α × Unit := fun p ↦ (p, ())
    have hembed : Measurable embedUnit := measurable_id.prodMk measurable_const
    let P' : Measure (α × Unit) := P.map embedUnit
    have hP'_prob : IsProbabilityMeasure P' :=
      (Measure.isProbabilityMeasure_map_iff hembed.aemeasurable).mpr inferInstance
    let loss : ℝ → Unit → ℝ := fun y _ ↦ y
    let η : ℝ≥0 := ⟨ε / 8, by positivity⟩
    have hη_pos : 0 < (η : ℝ) := show 0 < ε / 8 by positivity
    have hη_le2 : (η : ℝ) ≤ 2 * 1 := show ε / 8 ≤ 2 * 1 by linarith
    have hbdd : ∀ g ∈ 𝒢, ∀ p, |g p| ≤ (1 : ℝ) := by
      rintro g ⟨f, _, rfl⟩ p
      have h01 := hℓ01 (f p.1) p.2; exact abs_le.mpr ⟨by linarith [h01.1], h01.2⟩
    have hmeas_lc : ∀ g ∈ 𝒢, Measurable (fun q : α × Unit ↦ loss (g q.1) q.2) :=
      fun g hg ↦ (h𝒢meas g hg).comp measurable_fst
    have hloss_rng : ∀ g ∈ 𝒢, ∀ q : α × Unit, 0 ≤ loss (g q.1) q.2 ∧ loss (g q.1) q.2 ≤ 1 := by
      rintro g ⟨f, _, rfl⟩ q; exact hℓ01 (f q.1.1) q.1.2
    have hDev := hpdim'.measureReal_empiricalSupDiscrepancy_lossClass_ge_le P' h𝒢count hbdd
      hmeas_lc zero_le_one (fun _ _ _ ↦ by simp [loss]) zero_lt_one hloss_rng hd'_pos hd'_le_N
      hη_pos hη_le2 hδ0 hδ1
    have hd'_posR : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'_pos
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm2_arg : (d' : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) * 1 /
        ((η : ℝ) * (d' : ℝ))) / (N : ℝ) ≤ ε ^ 2 / 16 := by
      have hratio_eq : 2 * Real.exp 1 * (N : ℝ) * 1 / ((η : ℝ) * (d' : ℝ)) =
          ((N : ℝ) * ε ^ 2 / (32 * (d' : ℝ))) * (512 * Real.exp 1 * (1 / ε) ^ 3) := by
        have hη_eq : (η : ℝ) = ε / 8 := rfl
        rw [hη_eq]; field_simp [hε0.ne', hd'_posR.ne']; norm_num
      have hlog_eq : Real.log (2 * Real.exp 1 * (N : ℝ) * 1 / ((η : ℝ) * (d' : ℝ))) =
          Real.log ((N : ℝ) * ε ^ 2 / (32 * (d' : ℝ))) + Real.log (512 * Real.exp 1) +
            3 * Real.log (1 / ε) := by
        rw [hratio_eq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      have hlog1 : Real.log ((N : ℝ) * ε ^ 2 / (32 * (d' : ℝ))) ≤
          (N : ℝ) * ε ^ 2 / (32 * (d' : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hlog2 : Real.log (512 * Real.exp 1) ≤ 44 * (Real.log ((K : ℝ) / ε)) ^ 2 := by
        linarith [log_512_mul_exp_one_le_11, hlog_sq_gt]
      have hlog3 : 3 * Real.log (1 / ε) ≤ 12 * (Real.log ((K : ℝ) / ε)) ^ 2 := by
        have hll := Real.log_le_log (by positivity : 0 < 1 / ε)
          (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K))
            hε0.le)
        nlinarith
      have hd'_le_KR : (d' : ℝ) ≤ K := by exact_mod_cast hd'_le_K
      have hKK_nn : 0 ≤ (K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 := by positivity
      have hnum : (d' : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) * 1 / ((η : ℝ) * (d' : ℝ))) ≤
          (N : ℝ) * ε ^ 2 / 16 := by
        calc (d' : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) * 1 / ((η : ℝ) * (d' : ℝ)))
            = (d' : ℝ) * (Real.log ((N : ℝ) * ε ^ 2 / (32 * (d' : ℝ))) +
                Real.log (512 * Real.exp 1) + 3 * Real.log (1 / ε)) := by rw [hlog_eq]
          _ ≤ (d' : ℝ) * ((N : ℝ) * ε ^ 2 / (32 * (d' : ℝ)) + 56 * (Real.log ((K : ℝ) / ε)) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hd'_posR.le
          _ = (N : ℝ) * ε ^ 2 / 32 + (d' : ℝ) * (56 * (Real.log ((K : ℝ) / ε)) ^ 2) := by
              field_simp [hd'_posR.ne']
          _ ≤ (N : ℝ) * ε ^ 2 / 32 + (K : ℝ) * (56 * (Real.log ((K : ℝ) / ε)) ^ 2) := by gcongr
          _ ≤ (N : ℝ) * ε ^ 2 / 16 := by linarith
      exact (div_le_div_of_nonneg_right hnum hNR.le).trans_eq (by field_simp [hNR.ne'])
    have hsqrt2 : √((d' : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) * 1 /
        ((η : ℝ) * (d' : ℝ))) / (N : ℝ)) ≤ ε / 4 :=
      (Real.sqrt_le_sqrt hterm2_arg).trans_eq
        (by rw [show ε ^ 2 / 16 = (ε / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    have hterm3_arg : Real.log (1 / δ) / (2 * (N : ℝ)) ≤ ε ^ 2 / 64 := by
      have hKK_nn : 0 ≤ (K : ℝ) * (Real.log ((K : ℝ) / ε)) ^ 2 := by positivity
      have hlogδ_le : Real.log (1 / δ) ≤ (N : ℝ) * ε ^ 2 / 32 := by linarith
      exact (div_le_div_of_nonneg_right hlogδ_le (by positivity : 0 ≤ 2 * (N : ℝ))).trans_eq
        (by field_simp [hNR.ne']; norm_num)
    have hsqrt3 : √(Real.log (1 / δ) / (2 * (N : ℝ))) ≤ ε / 8 :=
      (Real.sqrt_le_sqrt hterm3_arg).trans_eq
        (by rw [show ε ^ 2 / 64 = (ε / 8) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    have hthresh_le : 2 * (1 * (η : ℝ) + 1 * √((d' : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) * 1 /
        ((η : ℝ) * (d' : ℝ))) / (N : ℝ))) + 1 * √(Real.log (1 / δ) / (2 * (N : ℝ))) ≤ ε := by
      linarith [show (η : ℝ) = ε / 8 from rfl]
    let liftN : (Fin N → α) → (Fin N → α × Unit) := fun x i ↦ embedUnit (x i)
    have hliftN_meas : Measurable liftN :=
      measurable_pi_iff.mpr fun i ↦ hembed.comp (measurable_pi_apply i)
    have hPi_eq : (Measure.pi fun _ : Fin N ↦ P).map liftN = Measure.pi fun _ : Fin N ↦ P' := by
      refine (Measure.pi_eq (μ := fun _ : Fin N ↦ P') fun s hs ↦ ?_).symm
      rw [Measure.map_apply hliftN_meas (MeasurableSet.univ_pi hs),
        show liftN ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ embedUnit ⁻¹' s i by
          ext x; simp [liftN],
        Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hembed (hs i)).symm
    have hInt_eq : ∀ g ∈ 𝒢, ∫ q, loss (g q.1) q.2 ∂P' = ∫ a, g a ∂P := fun g hg ↦ by
      dsimp only [P']
      change ∫ q, (g ∘ Prod.fst) q ∂(P.map embedUnit) = ∫ a, g a ∂P
      rw [integral_map hembed.aemeasurable ((h𝒢meas g hg).comp measurable_fst).aestronglyMeasurable]
      rfl
    have hDisc_eq : ∀ x : Fin N → α,
        ProbabilityTheory.empiricalSupDiscrepancy P' (ProbabilityTheory.lossClass loss 𝒢)
            (liftN x) =
          ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x := fun x ↦ by
      rw [ProbabilityTheory.empiricalSupDiscrepancy_def,
        ProbabilityTheory.empiricalSupDiscrepancy_def]
      congr 1; ext r
      simp only [Set.mem_image, ProbabilityTheory.mem_lossClass_iff]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, by rw [hInt_eq g hg]; rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨fun q ↦ loss (g q.1) q.2, ⟨g, hg, rfl⟩, by rw [hInt_eq g hg]; rfl⟩
    let badX : Set (Fin N → α) := {x | ε < ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x}
    let badZ : Set (Fin N → α × Unit) := {z | 2 * (1 * (η : ℝ) + 1 * √((d' : ℝ) *
      Real.log (2 * Real.exp 1 * (N : ℝ) * 1 / ((η : ℝ) * (d' : ℝ))) / (N : ℝ))) +
      1 * √(Real.log (1 / δ) / (2 * (N : ℝ))) ≤
        ProbabilityTheory.empiricalSupDiscrepancy P' (ProbabilityTheory.lossClass loss 𝒢) z}
    have hbadZ_meas : MeasurableSet badZ := measurableSet_le measurable_const
      (ProbabilityTheory.measurable_empiricalSupDiscrepancy P' (h𝒢count.image _)
        (by rintro _ ⟨g, hg, rfl⟩; exact hmeas_lc g hg))
    have hbadX_sub : badX ⊆ liftN ⁻¹' badZ := fun x hx ↦ by
      simp only [Set.mem_preimage, badZ, Set.mem_ofPred_eq, hDisc_eq x]
      exact hthresh_le.trans (le_of_lt hx)
    have hbadX_le : (Measure.pi fun _ : Fin N ↦ P).real badX ≤ δ := by
      calc (Measure.pi fun _ : Fin N ↦ P).real badX
          ≤ (Measure.pi fun _ : Fin N ↦ P).real (liftN ⁻¹' badZ) := measureReal_mono hbadX_sub
        _ = (Measure.pi fun _ : Fin N ↦ P').real badZ := by
            rw [← hPi_eq, measureReal_def, measureReal_def,
              Measure.map_apply hliftN_meas hbadZ_meas]
        _ ≤ δ := hDev
    let goodX : Set (Fin N → α) := {x | ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x ≤ ε}
    have hgoodX_meas : MeasurableSet goodX := measurableSet_le
      (ProbabilityTheory.measurable_empiricalSupDiscrepancy P h𝒢count h𝒢meas) measurable_const
    have hgoodX_ge : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real goodX := by
      have hc := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin N ↦ P) hgoodX_meas
      rw [show goodXᶜ = badX by ext x; simp [goodX, badX]] at hc; linarith
    refine iid_measureReal_event_ge hZm hZlaw hZind hgoodX_meas (S_ev := {x |
      sSup {r : ℝ | ∃ f ∈ ℱ, r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (x i).1) (x i).2|} ≤ ε}) ?_ hgoodX_ge
    intro x hx; dsimp only [Set.mem_ofPred_eq]
    rwa [sSup_compositeLossClass_eq_empiricalSupDiscrepancy P ℱ ℓ x]

/-- Point-indicator hypothesis class `{x ↦ (if x 0 = a then 1 else 0) | a ∈ A}` for
`lem:Pd_2_Gen` counterexamples. -/
def pointIndicatorClass (A : Set ℝ) : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
  (fun (a : ℝ) (x : Fin 1 → ℝ) (_ : Fin 1) ↦ if x 0 = a then (1 : ℝ) else 0) '' A

lemma pointIndicatorClass_def (A : Set ℝ) : pointIndicatorClass A =
    (fun (a : ℝ) (x : Fin 1 → ℝ) (_ : Fin 1) ↦ if x 0 = a then (1 : ℝ) else 0) '' A := by rfl

/-- Membership characterization for `pointIndicatorClass`. -/
@[simp] theorem mem_pointIndicatorClass_iff {A : Set ℝ} {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)} :
    f ∈ pointIndicatorClass A ↔
      ∃ a ∈ A, (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ if x 0 = a then (1 : ℝ) else 0) = f := by rfl

/-- Clamped first-coordinate loss `(y₁, y₂) ↦ max 0 (min 1 (y₁ 0))` taking values in `[0, 1]`. -/
def clampFirstLoss (y₁ _y₂ : Fin 1 → ℝ) : ℝ := max 0 (min 1 (y₁ 0))

lemma clampFirstLoss_def (y₁ y₂ : Fin 1 → ℝ) :
    clampFirstLoss y₁ y₂ = max 0 (min 1 (y₁ 0)) := by rfl

/-- Second-coordinate positivity indicator loss `(y₁, y₂) ↦ posIndicator (y₂ 0)`. -/
def posSecondLoss (_y₁ y₂ : Fin 1 → ℝ) : ℝ := posIndicator (y₂ 0)

lemma posSecondLoss_def (y₁ y₂ : Fin 1 → ℝ) :
    posSecondLoss y₁ y₂ = posIndicator (y₂ 0) := by rfl

private lemma measurable_pointIndicatorFun (a : ℝ) :
    Measurable (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ if x 0 = a then (1 : ℝ) else 0) :=
  measurable_pi_iff.mpr fun _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const

private lemma measurable_clampFirstLoss : Measurable (Function.uncurry clampFirstLoss) :=
  (continuous_const.max
    (continuous_const.min ((continuous_apply 0).comp continuous_fst))).measurable

private lemma clampFirstLoss_mem_Icc (y₁ y₂ : Fin 1 → ℝ) :
    clampFirstLoss y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private lemma hasPseudoDimLe_compositeLossClass_pointIndicatorClass (A : Set ℝ) :
    ProbabilityTheory.HasPseudoDimLe (compositeLossClass (pointIndicatorClass A) clampFirstLoss)
      1 := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  intro x y hshat
  have h0_nn : ∀ i : Fin 2, 0 ≤ y i := fun i ↦ by
    by_contra! hlt
    obtain ⟨_, ⟨_, ⟨a, _, rfl⟩, rfl⟩, hiff⟩ := hshat (fun _ ↦ false)
    have hval : 0 ≤ clampFirstLoss (fun _ ↦ if (x i).1 0 = a then (1 : ℝ) else 0) (x i).2 :=
      (clampFirstLoss_mem_Icc _ _).1
    have hnot : ¬ y i < clampFirstLoss (fun _ ↦ if (x i).1 0 = a then (1 : ℝ) else 0) (x i).2 :=
      mt (hiff i).mp (by decide)
    linarith
  obtain ⟨_, ⟨_, ⟨a, _, rfl⟩, rfl⟩, hiff_tt⟩ := hshat (fun _ ↦ true)
  have hmem0 : y 0 < clampFirstLoss (fun _ ↦ if (x 0).1 0 = a then (1 : ℝ) else 0) (x 0).2 :=
    (hiff_tt 0).mpr rfl
  have hmem1 : y 1 < clampFirstLoss (fun _ ↦ if (x 1).1 0 = a then (1 : ℝ) else 0) (x 1).2 :=
    (hiff_tt 1).mpr rfl
  have hx0 : (x 0).1 0 = a := by
    by_contra hne
    have h0 : clampFirstLoss (fun _ ↦ if (x 0).1 0 = a then (1 : ℝ) else 0) (x 0).2 = 0 := by
      simp [clampFirstLoss, hne]
    linarith [h0_nn 0]
  have hx1 : (x 1).1 0 = a := by
    by_contra hne
    have h0 : clampFirstLoss (fun _ ↦ if (x 1).1 0 = a then (1 : ℝ) else 0) (x 1).2 = 0 := by
      simp [clampFirstLoss, hne]
    linarith [h0_nn 1]
  have hxeq : (x 0).1 0 = (x 1).1 0 := hx0.trans hx1.symm
  rcases le_total (y 0) (y 1) with hy01 | hy10
  · obtain ⟨_, ⟨_, ⟨b, _, rfl⟩, rfl⟩, hiff_ft⟩ := hshat ![false, true]
    have h0 : ¬ y 0 < clampFirstLoss (fun _ ↦ if (x 0).1 0 = b then (1 : ℝ) else 0) (x 0).2 := by
      simpa using (hiff_ft 0).not
    have h1 : y 1 < clampFirstLoss (fun _ ↦ if (x 1).1 0 = b then (1 : ℝ) else 0) (x 1).2 :=
      (hiff_ft 1).mpr rfl
    rw [hxeq] at h0; dsimp [clampFirstLoss] at h0 h1; linarith
  · obtain ⟨_, ⟨_, ⟨b, _, rfl⟩, rfl⟩, hiff_tf⟩ := hshat ![true, false]
    have h0 : y 0 < clampFirstLoss (fun _ ↦ if (x 0).1 0 = b then (1 : ℝ) else 0) (x 0).2 :=
      (hiff_tf 0).mpr rfl
    have h1 : ¬ y 1 < clampFirstLoss (fun _ ↦ if (x 1).1 0 = b then (1 : ℝ) else 0) (x 1).2 := by
      simpa using (hiff_tf 1).not
    rw [hxeq] at h0; dsimp [clampFirstLoss] at h0 h1; linarith

private lemma integral_pointIndicator_map_volume (S : Set ℝ) (a : ℝ) :
    ∫ p, clampFirstLoss (fun _ ↦ if p.1 0 = a then (1 : ℝ) else 0) p.2
        ∂((volume.restrict S).map (fun t : ℝ ↦ ((fun _ : Fin 1 ↦ t), (fun _ : Fin 1 ↦ (0 : ℝ))))) =
      0 := by
  let φ₀ : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ t, fun _ ↦ 0)
  have hφ₀ : Measurable φ₀ :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_const
  have hfm : AEStronglyMeasurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      clampFirstLoss (fun _ ↦ if p.1 0 = a then (1 : ℝ) else 0) p.2) ((volume.restrict S).map φ₀) :=
    (measurable_clampFirstLoss.comp (((measurable_pointIndicatorFun a).comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable
  rw [integral_map hφ₀.aemeasurable hfm]
  have hae : (fun t : ℝ ↦ clampFirstLoss
      (fun _ ↦ if (φ₀ t).1 0 = a then (1 : ℝ) else 0) (φ₀ t).2) =ᵐ[volume.restrict S]
      (0 : ℝ → ℝ) := by
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne] with t ht
    dsimp only [φ₀]; simp [ht, clampFirstLoss]
  simp [integral_congr_ae hae]

private lemma pointIndicator_sSup_le_iff_notMem {A S : Set ℝ} (hAne : A.Nonempty) (t : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      (volume.restrict S).map (fun u : ℝ ↦ (fun _ ↦ u, fun _ ↦ 0))
    sSup {r : ℝ | ∃ f ∈ pointIndicatorClass A, r = |∫ p, clampFirstLoss (f p.1) p.2 ∂P -
      (1 / ((1 : ℕ) : ℝ)) * ∑ _i : Fin 1, clampFirstLoss (f (fun _ ↦ t)) (fun _ ↦ 0)|} ≤ ε ↔
      t ∉ A := by
  intro P
  have hInt0 : ∀ a : ℝ, ∫ p, clampFirstLoss (fun _ ↦ if p.1 0 = a then (1 : ℝ) else 0) p.2 ∂P = 0 :=
    fun a ↦ integral_pointIndicator_map_volume S a
  simp only [Nat.cast_one, div_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    one_mul]
  refine ⟨fun hle htA ↦ ?_, fun htA ↦ ?_⟩
  · have hmem1 : (1 : ℝ) ∈ {r : ℝ | ∃ f ∈ pointIndicatorClass A,
        r = |∫ p, clampFirstLoss (f p.1) p.2 ∂P - clampFirstLoss (f (fun _ ↦ t)) (fun _ ↦ 0)|} :=
      ⟨fun x _ ↦ if x 0 = t then 1 else 0, ⟨t, htA, rfl⟩, by rw [hInt0 t]; simp [clampFirstLoss]⟩
    have hbdd : BddAbove {r : ℝ | ∃ f ∈ pointIndicatorClass A,
        r = |∫ p, clampFirstLoss (f p.1) p.2 ∂P - clampFirstLoss (f (fun _ ↦ t)) (fun _ ↦ 0)|} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
      rw [hInt0 a]
      have h01 := clampFirstLoss_mem_Icc
        (fun _ ↦ if (fun _ : Fin 1 ↦ t) 0 = a then (1 : ℝ) else 0) (fun _ ↦ 0)
      exact abs_le.mpr ⟨by linarith [h01.2], by linarith [h01.1]⟩
    linarith [le_csSup hbdd hmem1]
  · have hzero : {r : ℝ | ∃ f ∈ pointIndicatorClass A,
        r = |∫ p, clampFirstLoss (f p.1) p.2 ∂P - clampFirstLoss (f (fun _ ↦ t)) (fun _ ↦ 0)|} =
        {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_pointIndicatorClass_iff]
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro ⟨_, ⟨a, haA, rfl⟩, rfl⟩
        have hne : t ≠ a := fun h ↦ htA (h ▸ haA)
        rw [hInt0 a]; simp [clampFirstLoss, hne]
      · rcases hAne with ⟨a, haA⟩
        have hne : t ≠ a := fun h ↦ htA (h ▸ haA)
        exact ⟨_, ⟨a, haA, rfl⟩, by rw [hInt0 a, hr]; simp [clampFirstLoss, hne]⟩
    rw [hzero, csSup_singleton]; exact hε0.le

/-- **Counterexample 1 (`Pdim = 0` collapse)**: for EVERY `c₁ > 1`, taking `ℱ = {0}`,
`ℓ = posSecondLoss`, `P = (1/2) δ_{(0, 0)} + (1/2) δ_{(0, 1)}`, `N = 1`, `ε = 1 / 4`, and
`δ = max (1 / 2) (Real.exp (-1 / (32 * c₁)))`, the literal `lem:Pd_2_Gen` sample-size condition
holds with `Pdim(ℱ_ℓ) = 0`, yet `{z | sup ≤ 1 / 4}` is empty and has probability `0 < 1 - δ`. -/
theorem lem_Pd_2_Gen_counterexample_pdim_zero {c₁ : ℝ} (hc₁ : 1 < c₁) :
    ∃ (ℱ : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))) (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ (∀ f ∈ ℱ, Measurable f) ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) ∧
      ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ) = 0 ∧
      ∃ (N : ℕ) (ε δ : ℝ), 0 < N ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
        c₁ * (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) *
          (Real.log (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) / ε)) ^ 2 +
          Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) ∧
        (Measure.pi fun _ : Fin N ↦ P).real {z | sSup {r : ℝ | ∃ f ∈ ℱ,
          r = |∫ p, ℓ (f p.1) p.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (z i).1) (z i).2|} ≤ ε} = 0 ∧
        (Measure.pi fun _ : Fin N ↦ P).real {z | sSup {r : ℝ | ∃ f ∈ ℱ,
          r = |∫ p, ℓ (f p.1) p.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (z i).1) (z i).2|} ≤ ε} < 1 - δ := by
  let f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let ℱ : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) := {f₀}
  let ℓ := posSecondLoss
  let p₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 0, fun _ ↦ 0)
  let p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
  let P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    (1 / 2 : ℝ≥0) • Measure.dirac p₀ + (1 / 2 : ℝ≥0) • Measure.dirac p₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ .univ,
      Measure.dirac_apply' _ .univ]
    simp only [Set.indicator_univ, Pi.one_apply]
    norm_num [ENNReal.coe_div]; exact ENNReal.inv_two_add_inv_two⟩
  have hℓm : Measurable (Function.uncurry ℓ) := by
    have hpos_eq : posIndicator = (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) :=
      funext fun t ↦ by rw [posIndicator_def, setIndicator_def]
    exact (hpos_eq ▸ measurable_one.indicator measurableSet_Ioi).comp
      ((measurable_pi_apply 0).comp measurable_snd)
  have hℓ01 : ∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 := fun _ y₂ ↦
    ⟨posIndicator_nonneg _, posIndicator_le_one _⟩
  have hpdim0 : ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ) = 0 := by
    rw [show compositeLossClass ℱ ℓ = {fun p ↦ ℓ (f₀ p.1) p.2} by simp [ℱ, compositeLossClass]]
    exact le_antisymm (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr
      (ProbabilityTheory.hasPseudoDimLe_singleton _ 0)) bot_le
  let ε : ℝ := 1 / 4
  let δ : ℝ := max (1 / 2 : ℝ) (Real.exp (-1 / (32 * c₁)))
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ_lt1 : δ < 1 := max_lt (by norm_num)
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have hInt : ∫ p, ℓ (f₀ p.1) p.2 ∂P = 1 / 2 := by
    have hsm : StronglyMeasurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ℓ (f₀ p.1) p.2) :=
      (hℓm.comp ((measurable_const (a := (0 : Fin 1 → ℝ))).prodMk
        measurable_snd)).stronglyMeasurable
    rw [show P = (1 / 2 : ℝ≥0) • Measure.dirac p₀ + (1 / 2 : ℝ≥0) • Measure.dirac p₁ from rfl,
      integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac' _ p₀ hsm, integral_dirac' _ p₁ hsm]
    · simp [ℓ, posSecondLoss, p₀, p₁, NNReal.smul_def, smul_eq_mul]
    · exact (integrable_dirac' hsm eNorm_lt_top).smul_measure (by simp)
    · exact (integrable_dirac' hsm eNorm_lt_top).smul_measure (by simp)
  have hSample : c₁ * (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) *
      (Real.log (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) / ε)) ^ 2 +
      Real.log (1 / δ)) / ε ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    rw [hpdim0]
    simp only [ENat.toNat_zero, Nat.cast_zero, zero_div, Real.log_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    have hlogδ : Real.log (1 / δ) ≤ 1 / (32 * c₁) := by
      have h1 : 1 / δ ≤ Real.exp (1 / (32 * c₁)) :=
        (one_div_le_one_div_of_le (Real.exp_pos _) (le_max_right _ _)).trans_eq
          (by rw [one_div, ← Real.exp_neg]; ring_nf)
      simpa [Real.log_exp] using Real.log_le_log (one_div_pos.mpr hδ0) h1
    calc c₁ * Real.log (1 / δ) / ε ^ 2
        ≤ c₁ * (1 / (32 * c₁)) / (1 / 4) ^ 2 := by gcongr
      _ = 1 / 2 := by field_simp [(by linarith : c₁ ≠ 0)]; norm_num
      _ ≤ ((1 : ℕ) : ℝ) := by norm_num
  have hEmpty : {z : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) | sSup {r : ℝ | ∃ f ∈ ℱ,
      r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, ℓ (f (z i).1) (z i).2|} ≤ ε} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, ℱ,
      Set.mem_singleton_iff, exists_eq_left, Nat.cast_one, div_one, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [show {r : ℝ | r = |∫ p, ℓ (f₀ p.1) p.2 ∂P - ℓ (f₀ (z 0).1) (z 0).2|} =
        {|∫ p, ℓ (f₀ p.1) p.2 ∂P - ℓ (f₀ (z 0).1) (z 0).2|} from rfl, csSup_singleton, hInt]
    rcases posIndicator_eq_one_or_zero ((z 0).2 0) with hpos | hpos <;>
      simp [ℓ, posSecondLoss, hpos, ε] <;> norm_num
  refine ⟨ℱ, ℓ, P, hP_prob, ?_, hℓm, hℓ01, hpdim0, 1, ε, δ, Nat.one_pos, by norm_num [ε], hδ0,
    hδ_lt1.le, hSample, by rw [hEmpty, measureReal_empty],
    by rw [hEmpty, measureReal_empty]; linarith⟩
  intro f hf; rw [Set.mem_singleton_iff.mp hf]; exact measurable_const

/-- **Counterexample 2 (Unshifted `Pdim = 1` on `[0, 1]`)**: for EVERY `c₁ > 1`, taking
`ℱ = pointIndicatorClass (Set.Icc 0 1)`, `ℓ = clampFirstLoss`, `P` pushed forward from Lebesgue
measure on `[0, 1]`, `N = 1`, and `ε = δ = Real.exp (-1 / (8 * c₁))`, we have `Pdim(ℱ_ℓ) = 1`
and the literal `lem:Pd_2_Gen` sample-size condition holds strictly, yet the uniform deviation
equals `1 > ε` for `P`-almost every single sample, giving probability `0 < 1 - δ`. -/
theorem lem_Pd_2_Gen_counterexample_pdim_one {c₁ : ℝ} (hc₁ : 1 < c₁) :
    ∃ (ℱ : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))) (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ (∀ f ∈ ℱ, Measurable f) ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) ∧
      ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ) = 1 ∧
      ∃ (N : ℕ) (ε δ : ℝ), 0 < N ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
        c₁ * (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) *
          (Real.log (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) / ε)) ^ 2 +
          Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) ∧
        (Measure.pi fun _ : Fin N ↦ P).real {z | sSup {r : ℝ | ∃ f ∈ ℱ,
          r = |∫ p, ℓ (f p.1) p.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (z i).1) (z i).2|} ≤ ε} = 0 ∧
        (Measure.pi fun _ : Fin N ↦ P).real {z | sSup {r : ℝ | ∃ f ∈ ℱ,
          r = |∫ p, ℓ (f p.1) p.2 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f (z i).1) (z i).2|} ≤ ε} < 1 - δ := by
  let ℱ := pointIndicatorClass (Set.Icc (0 : ℝ) 1)
  let ℓ := clampFirstLoss
  let φ₀ : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ t, fun _ ↦ 0)
  have hφ₀ : Measurable φ₀ :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_const
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := ν.map φ₀
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hφ₀.aemeasurable).mpr hν_prob
  have hpdim1 : ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ) = 1 := by
    refine le_antisymm (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr
      (hasPseudoDimLe_compositeLossClass_pointIndicatorClass (Set.Icc 0 1))) ?_
    refine ProbabilityTheory.le_pseudoDim_of_pseudoShatters
      (x := ![(fun _ ↦ (0 : ℝ), fun _ ↦ (0 : ℝ))]) (y := ![(1 / 2 : ℝ)]) fun γ ↦ ?_
    rcases hγ : γ 0 with _ | _
    · exact ⟨fun p ↦ ℓ (fun _ ↦ if p.1 0 = 1 then (1 : ℝ) else 0) p.2,
        ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩,
        fun i ↦ by fin_cases i; simp [ℓ, clampFirstLoss, hγ]⟩
    · exact ⟨fun p ↦ ℓ (fun _ ↦ if p.1 0 = 0 then (1 : ℝ) else 0) p.2,
        ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩,
        fun i ↦ by fin_cases i; simp [ℓ, clampFirstLoss, hγ]; norm_num⟩
  let ε : ℝ := Real.exp (-1 / (8 * c₁))
  let δ : ℝ := ε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε_lt1 : ε < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hSample : c₁ * (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) *
      (Real.log (((ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ)).toNat : ℝ) / ε)) ^ 2 +
      Real.log (1 / δ)) / ε ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    have hlog_eps : Real.log ((1 : ℝ) / ε) = 1 / (8 * c₁) := by
      simp only [ε, one_div, Real.log_inv, Real.log_exp]; ring
    have hlog_del : Real.log (1 / δ) = 1 / (8 * c₁) := hlog_eps
    rw [hpdim1]; simp only [ENat.toNat_one, Nat.cast_one, one_mul, hlog_eps, hlog_del]
    have hnum_le : c₁ * ((1 / (8 * c₁)) ^ 2 + 1 / (8 * c₁)) ≤ 1 / 4 := by
      have hsq : (1 / (8 * c₁)) ^ 2 ≤ 1 / (8 * c₁) := by
        have hlt : 1 / (8 * c₁) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith [div_nonneg zero_le_one (by positivity : 0 ≤ 8 * c₁)]
      calc c₁ * ((1 / (8 * c₁)) ^ 2 + 1 / (8 * c₁))
          ≤ c₁ * (1 / (8 * c₁) + 1 / (8 * c₁)) := by gcongr
        _ = 1 / 4 := by field_simp [(by linarith : c₁ ≠ 0)]; norm_num
    have hden_gt : (3 / 4 : ℝ) < ε ^ 2 := by
      rw [show ε ^ 2 = Real.exp (-1 / (4 * c₁)) by dsimp only [ε]; rw [← Real.exp_nat_mul]; ring_nf]
      have hlin := Real.add_one_le_exp (-1 / (4 * c₁))
      have h14 : 1 / (4 * c₁) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [show -1 / (4 * c₁) = -(1 / (4 * c₁)) by ring]
    exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_gt.le).trans (by norm_num)
  let π : Measure (Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) := Measure.pi fun _ : Fin 1 ↦ P
  let bad : Set (Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) := {z | sSup {r : ℝ | ∃ f ∈ ℱ,
    r = |∫ p, ℓ (f p.1) p.2 ∂P -
      (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, ℓ (f (z i).1) (z i).2|} ≤ ε}
  have hbad_sub : bad ⊆ {z | (z 0).1 0 ∉ Set.Icc (0 : ℝ) 1} := by
    intro z hz hmem
    have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hiff := (pointIndicator_sSup_le_iff_notMem hIcc_ne ((z 0).1 0) hε0 hε_lt1
      (S := Set.Icc (0 : ℝ) 1)).mp
    have hz01 : (fun _ : Fin 1 ↦ (z 0).1 0) = (z 0).1 := by ext i; fin_cases i; rfl
    dsimp only [bad, Set.mem_ofPred_eq] at hz
    have hz' : sSup {r : ℝ | ∃ f ∈ ℱ, r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / ((1 : ℕ) : ℝ)) * ∑ _i : Fin 1,
          ℓ (f (fun _ ↦ (z 0).1 0)) (fun _ ↦ 0)|} ≤ ε := by
      simpa only [ℓ, clampFirstLoss_def, Nat.cast_one, div_one, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, hz01] using hz
    exact hiff hz' hmem
  have hnull_coord : π {z | (z 0).1 0 ∉ Set.Icc (0 : ℝ) 1} = 0 := by
    let S_off : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {p | p.1 0 ∉ Set.Icc (0 : ℝ) 1}
    have hS_off_meas : MeasurableSet S_off :=
      (measurableSet_Icc.preimage ((measurable_pi_apply 0).comp measurable_fst)).compl
    have heval : π (Function.eval 0 ⁻¹' S_off) = P S_off := by
      rw [← (measurePreserving_eval (fun _ : Fin 1 ↦ P) 0).map_eq,
        Measure.map_apply (measurable_pi_apply 0) hS_off_meas]
    have hP_off : P S_off = 0 := by
      dsimp only [P]
      rw [Measure.map_apply hφ₀ hS_off_meas,
        show φ₀ ⁻¹' S_off = (Set.Icc (0 : ℝ) 1)ᶜ by ext t; simp [S_off, φ₀],
        Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
    simpa [S_off] using heval.trans hP_off
  have hπ_zero : π.real bad = 0 := by simp [measureReal_def, measure_mono_null hbad_sub hnull_coord]
  refine ⟨ℱ, ℓ, P, hP_prob, ?_, measurable_clampFirstLoss, clampFirstLoss_mem_Icc, hpdim1,
    1, ε, δ, Nat.one_pos, hε0, hε0, hε_lt1.le, hSample, hπ_zero, by rw [hπ_zero]; linarith⟩
  rintro _ ⟨a, _, rfl⟩; exact measurable_pointIndicatorFun a

/-- Concrete slice equality for the Vitali non-measurability counterexample: on `[0, 1)`, the
`N = 1` empirical-discrepancy good locus for `pointIndicatorClass Descriptive.vitaliSetIco`
intersects `[0, 1)` in `Set.Ico (0 : ℝ) 1 \ Descriptive.vitaliSetIco`, which is neither Borel
measurable nor Lebesgue null-measurable. -/
theorem lem_Pd_2_Gen_counterexample_nonmeasurable_slice_eq :
    let V : Set ℝ := Descriptive.vitaliSetIco
    let ℱ_V := pointIndicatorClass V
    let ℓ := clampFirstLoss
    let P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun t : ℝ ↦ (fun _ ↦ t, fun _ ↦ 0))
    ({t ∈ Set.Ico (0 : ℝ) 1 | sSup {r : ℝ | ∃ f ∈ ℱ_V,
      r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / ((1 : ℕ) : ℝ)) * ∑ _i : Fin 1, ℓ (f (fun _ ↦ t)) (fun _ ↦ 0)|} ≤ 1 / 2} =
      Set.Ico (0 : ℝ) 1 \ V) ∧
    ¬ MeasurableSet (Set.Ico (0 : ℝ) 1 \ V) ∧
    ¬ NullMeasurableSet (Set.Ico (0 : ℝ) 1 \ V) volume := by
  intro V ℱ_V ℓ P
  have hV_sub : V ⊆ Set.Ico (0 : ℝ) 1 := Descriptive.vitaliSetIco_subset_Ico
  have hV_ne : V.Nonempty := Descriptive.isVitaliSet_vitaliSetIco.nonempty
  have hSlice : {t ∈ Set.Ico (0 : ℝ) 1 | sSup {r : ℝ | ∃ f ∈ ℱ_V,
      r = |∫ p, ℓ (f p.1) p.2 ∂P -
        (1 / ((1 : ℕ) : ℝ)) * ∑ _i : Fin 1, ℓ (f (fun _ ↦ t)) (fun _ ↦ 0)|} ≤ 1 / 2} =
      Set.Ico (0 : ℝ) 1 \ V := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    exact and_congr_right fun _ ↦
      pointIndicator_sSup_le_iff_notMem hV_ne t (by norm_num) (by norm_num)
  have hnot_null : ¬ NullMeasurableSet (Set.Ico (0 : ℝ) 1 \ V) volume := by
    intro hnull
    have hV_eq : V = Set.Ico (0 : ℝ) 1 \ (Set.Ico (0 : ℝ) 1 \ V) := by
      ext x
      exact ⟨fun hx ↦ ⟨hV_sub hx, fun h ↦ h.2 hx⟩, fun ⟨_, h⟩ ↦ not_not.mp fun h2 ↦ h ⟨‹_›, h2⟩⟩
    have hV_null : NullMeasurableSet V volume := by
      rw [hV_eq]; exact measurableSet_Ico.nullMeasurableSet.diff hnull
    exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet hV_null
  exact ⟨hSlice, fun hm ↦ hnot_null hm.nullMeasurableSet, hnot_null⟩

/-- **Counterexample 3 (Vitali Non-Measurability)**: omitting countability of `ℱ` allows
`ℱ_V = pointIndicatorClass Descriptive.vitaliSetIco` (`Pdim((ℱ_V)_ℓ) ≤ 1 < ⊤`, every `f ∈ ℱ_V`
Borel measurable, `ℓ = clampFirstLoss`), for which the `N = 1` empirical-discrepancy event
`{z | sup ≤ 1 / 2}` is neither Borel `MeasurableSet` nor `NullMeasurableSet` under `P^1`. -/
theorem lem_Pd_2_Gen_counterexample_nonmeasurable :
    ∃ (ℱ : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))) (ℓ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))),
      IsProbabilityMeasure P ∧ (∀ f ∈ ℱ, Measurable f) ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ y₁ y₂, ℓ y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) ∧
      ProbabilityTheory.HasPseudoDimLe (compositeLossClass ℱ ℓ) 1 ∧
      ProbabilityTheory.pseudoDim (compositeLossClass ℱ ℓ) < ⊤ ∧
      ¬ MeasurableSet {z : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) | sSup {r : ℝ | ∃ f ∈ ℱ,
        r = |∫ p, ℓ (f p.1) p.2 ∂P -
          (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, ℓ (f (z i).1) (z i).2|} ≤ 1 / 2} ∧
      ¬ NullMeasurableSet {z : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) | sSup {r : ℝ | ∃ f ∈ ℱ,
        r = |∫ p, ℓ (f p.1) p.2 ∂P -
          (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, ℓ (f (z i).1) (z i).2|} ≤ 1 / 2}
        (Measure.pi fun _ : Fin 1 ↦ P) := by
  let V : Set ℝ := Descriptive.vitaliSetIco
  let ℱ_V := pointIndicatorClass V
  let ℓ := clampFirstLoss
  let φ₀ : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ t, fun _ ↦ 0)
  have hφ₀ : Measurable φ₀ :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_const
  let I : Set ℝ := Set.Ico (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict I
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  let P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := ν.map φ₀
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hφ₀.aemeasurable).mpr hν_prob
  have hpdim_le : ProbabilityTheory.HasPseudoDimLe (compositeLossClass ℱ_V ℓ) 1 :=
    hasPseudoDimLe_compositeLossClass_pointIndicatorClass V
  have hpdim_lt : ProbabilityTheory.pseudoDim (compositeLossClass ℱ_V ℓ) < ⊤ :=
    lt_of_le_of_lt (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr hpdim_le)
      (WithTop.coe_lt_top 1)
  let E : Set (Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ)) := {z | sSup {r : ℝ | ∃ f ∈ ℱ_V,
    r = |∫ p, ℓ (f p.1) p.2 ∂P -
      (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, ℓ (f (z i).1) (z i).2|} ≤ 1 / 2}
  let φ : ℝ → Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t _ ↦ φ₀ t
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ hφ₀
  have hPi_eq : (Measure.pi fun _ : Fin 1 ↦ P) = ν.map φ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs)]
    have hpre : φ ⁻¹' Set.univ.pi s = φ₀ ⁻¹' s 0 := by ext t; simp [φ, Fin.forall_fin_one]
    rw [hpre, Fin.prod_univ_one]
    exact (Measure.map_apply hφ₀ (hs 0)).symm
  have hV_sub : V ⊆ I := Descriptive.vitaliSetIco_subset_Ico
  have hV_ne : V.Nonempty := Descriptive.isVitaliSet_vitaliSetIco.nonempty
  have hpre_E : φ ⁻¹' E = Vᶜ := by
    ext t
    have hiff := pointIndicator_sSup_le_iff_notMem hV_ne t (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (S := I)
    simpa [Set.mem_preimage, E, φ, φ₀, clampFirstLoss, ℱ_V, ℓ, P, ν] using hiff
  have hE_not_null : ¬ NullMeasurableSet E (Measure.pi fun _ : Fin 1 ↦ P) := by
    intro hnull
    rw [hPi_eq] at hnull
    have hV_null_ν : NullMeasurableSet V ν :=
      (hpre_E ▸ hnull.preimage (hφ.quasiMeasurePreserving ν)).of_compl
    obtain ⟨t, htV, htm, htae⟩ := hV_null_ν.exists_measurable_subset_ae_eq
    have hdiff_ν : ν (V \ t) = 0 := by
      have hae : ∀ᵐ x ∂ν, x ∉ V \ t := by
        filter_upwards [htae] with x hx hmem; exact hmem.2 (hx.mpr hmem.1)
      rwa [ae_iff, show {a | ¬ a ∉ V \ t} = V \ t by ext a; simp] at hae
    have hdiff_vol : volume (V \ t) = 0 := by
      have h1 : volume ((V \ t) ∩ I) = ν (V \ t) :=
        (Measure.restrict_apply' measurableSet_Ico).symm
      rwa [Set.inter_eq_left.mpr (Set.sdiff_subset.trans hV_sub), hdiff_ν] at h1
    have hV_null_vol : NullMeasurableSet V volume := by
      rw [← Set.union_sdiff_cancel htV]
      exact htm.nullMeasurableSet.union (NullMeasurableSet.of_null hdiff_vol)
    exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet hV_null_vol
  refine ⟨ℱ_V, ℓ, P, inferInstance, ?_, measurable_clampFirstLoss, clampFirstLoss_mem_Icc,
    hpdim_le, hpdim_lt, fun hm ↦ hE_not_null hm.nullMeasurableSet, hE_not_null⟩
  rintro _ ⟨a, _, rfl⟩; exact measurable_pointIndicatorFun a

/-! ### 4. Remark B.7: Lipschitz Losses May Destroy Definability and Finite Pseudo-Dimension -/

/-- Bounded linear scaling hypothesis class `{x ↦ a * x | a ∈ [0, 2π]}` from Remark B.7. -/
def linearScaleClass : Set (ℝ → ℝ) :=
  {f | ∃ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f = fun x ↦ a * x}

lemma linearScaleClass_def :
    linearScaleClass = {f | ∃ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f = fun x ↦ a * x} := by rfl

/-- Membership characterization for `linearScaleClass`. -/
@[simp] theorem mem_linearScaleClass_iff {f : ℝ → ℝ} :
    f ∈ linearScaleClass ↔ ∃ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f = fun x ↦ a * x := by rfl

/-- The `1 / 2`-Lipschitz `[0, 1]`-valued sine loss `ℓ(y₁, y₂) = (sin y₁ + 1) / 2` from
Remark B.7. -/
def sinLoss (y₁ _y₂ : ℝ) : ℝ := (Real.sin y₁ + 1) / 2

lemma sinLoss_def (y₁ y₂ : ℝ) : sinLoss y₁ y₂ = (Real.sin y₁ + 1) / 2 := by rfl

/-- `linearScaleClass` has pseudo-dimension at most `2` (contained in `affineRealClass`). -/
theorem linearScaleClass_hasPseudoDimLe : ProbabilityTheory.HasPseudoDimLe linearScaleClass 2 := by
  refine ProbabilityTheory.hasPseudoDimLe_affineRealClass_two.mono_left ?_
  rintro f ⟨a, _, rfl⟩
  exact ProbabilityTheory.mem_affineRealClass_iff.mpr ⟨a, 0, by ext x; simp⟩

/-- `linearScaleClass` has finite pseudo-dimension (`pseudoDim linearScaleClass < ⊤`). -/
theorem linearScaleClass_pseudoDim_lt_top :
    ProbabilityTheory.pseudoDim linearScaleClass < ⊤ :=
  lt_of_le_of_lt (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr
    linearScaleClass_hasPseudoDimLe) (WithTop.coe_lt_top 2)

/-- `sinLoss` takes values in `[0, 1]`. -/
theorem sinLoss_mem_Icc (y₁ y₂ : ℝ) : sinLoss y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 := by
  have h := Real.sin_mem_Icc y₁
  exact ⟨by dsimp [sinLoss]; linarith [h.1], by dsimp [sinLoss]; linarith [h.2]⟩

/-- `sinLoss` is `1 / 2`-Lipschitz in its first argument (and hence on `ℝ × ℝ`). -/
theorem sinLoss_lipschitz (y₁ y₁' y₂ y₂' : ℝ) :
    |sinLoss y₁ y₂ - sinLoss y₁' y₂'| ≤ (1 / 2) * |y₁ - y₁'| := by
  rw [sinLoss_def, sinLoss_def, show (Real.sin y₁ + 1) / 2 - (Real.sin y₁' + 1) / 2 =
      (1 / 2) * (Real.sin y₁ - Real.sin y₁') by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le y₁ y₁') (by norm_num)

private lemma sum_three_quarters_inv_pow_four (n : ℕ) :
    ∑ j ∈ Finset.range n, (3 / 4 : ℝ) * ((4 : ℝ) ^ j)⁻¹ = 1 - ((4 : ℝ) ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)]; ring

private lemma base4_sin_shatter_aux (k : ℕ) (γ : Fin k → Bool) :
    ∃ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ i : Fin k, (1 / 2 : ℝ) < sinLoss (a * (4 : ℝ) ^ (i : ℕ)) 0 ↔ γ i = true := by
  let c : Fin k → ℝ := fun j ↦ if γ j = true then 1 / 4 else 3 / 4
  let S : ℝ := ∑ j : Fin k, c j * ((4 : ℝ) ^ (j : ℕ))⁻¹
  have hc_bounds : ∀ j : Fin k, 0 ≤ c j ∧ c j ≤ 3 / 4 := fun j ↦ by
    dsimp [c]; split_ifs <;> norm_num
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_bounds j).1 (by positivity)
  have hS_lt1 : S < 1 := by
    have hle1 : S ≤ ∑ j : Fin k, (3 / 4 : ℝ) * ((4 : ℝ) ^ (j : ℕ))⁻¹ :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc_bounds j).2 (by positivity)
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (3 / 4 : ℝ) * ((4 : ℝ) ^ j)⁻¹),
      sum_three_quarters_inv_pow_four] at hle1
    linarith [show (0 : ℝ) < ((4 : ℝ) ^ k)⁻¹ by positivity]
  let a : ℝ := 2 * Real.pi * S
  refine ⟨a, ⟨mul_nonneg (by positivity) hS_nn, by nlinarith [Real.pi_pos, hS_lt1]⟩, fun i ↦ ?_⟩
  let fterm : Fin k → ℝ := fun j ↦ c j * ((4 : ℝ) ^ (j : ℕ))⁻¹ * (4 : ℝ) ^ (i : ℕ)
  have hsplit : S * (4 : ℝ) ^ (i : ℕ) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (i : ℕ)), fterm j) + fterm i +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (i : ℕ) < (j : ℕ)), fterm j) := by
    have h1 : S * (4 : ℝ) ^ (i : ℕ) = ∑ j : Fin k, fterm j := by
      dsimp only [S, fterm]; rw [Finset.sum_mul]
    let B := Finset.univ.filter (fun j : Fin k ↦ ¬ (j : ℕ) < (i : ℕ))
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl _⟩
    have hB_eq : B.erase i = Finset.univ.filter (fun j : Fin k ↦ (i : ℕ) < (j : ℕ)) := by
      ext j; simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h).symm),
        fun hlt ↦ ⟨fun h ↦ by subst h; exact lt_irrefl _ hlt, hlt.le⟩⟩
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin k ↦ (j : ℕ) < (i : ℕ)),
      ← Finset.add_sum_erase B fterm hiB, hB_eq]; ring
  let M_int : Fin k → ℤ := fun j ↦ (if γ j = true then 1 else 3) * (4 : ℤ) ^ ((i : ℕ) - (j : ℕ) - 1)
  have hlt_int : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (i : ℕ)),
      fterm j = ((M_int j : ℤ) : ℝ) := fun j hj ↦ by
    have hji : (j : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hj).2
    have hpow : ((4 : ℝ) ^ (j : ℕ))⁻¹ * (4 : ℝ) ^ (i : ℕ) =
        4 * (4 : ℝ) ^ ((i : ℕ) - (j : ℕ) - 1) := by
      have hi_eq : (i : ℕ) = (j : ℕ) + (1 + ((i : ℕ) - (j : ℕ) - 1)) := by omega
      have h4j : (4 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
      conv_lhs => rw [hi_eq, pow_add, pow_add, pow_one, ← mul_assoc, inv_mul_cancel₀ h4j, one_mul]
    dsimp only [fterm, M_int, c]; rw [mul_assoc, hpow]; push_cast; split_ifs <;> ring
  let M : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (i : ℕ)), M_int j
  have hhead : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (i : ℕ)), fterm j = (M : ℝ) := by
    rw [Finset.sum_congr rfl hlt_int]; simp [M]
  have hmid : fterm i = c i := by
    dsimp only [fterm]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
  let T : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (i : ℕ) < (j : ℕ)), fterm j
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ by dsimp only [fterm]; positivity
  have hT_lt : T < 1 / 4 := by
    let φ : ℕ → Fin k := fun r ↦ ⟨min ((i : ℕ) + 1 + r) (k - 1), by omega⟩
    have hsub_rng : Finset.univ.filter (fun j : Fin k ↦ (i : ℕ) < (j : ℕ)) ⊆
        (Finset.range (k - 1 - (i : ℕ))).image φ := fun j hj ↦ by
      have hij : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr
        ⟨(j : ℕ) - (i : ℕ) - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp [φ]; omega)⟩
    have hT_le_img : T ≤ ∑ r ∈ Finset.range (k - 1 - (i : ℕ)),
        (1 / 4 : ℝ) * ((3 / 4 : ℝ) * ((4 : ℝ) ^ r)⁻¹) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ by
          dsimp only [fterm]; positivity).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ ↦ by dsimp only [fterm]; positivity).trans
          (Finset.sum_le_sum fun r hr ↦ by
            have hr_lt : r < k - 1 - (i : ℕ) := Finset.mem_range.mp hr
            have hφ_val : (φ r : ℕ) = (i : ℕ) + (r + 1) := by dsimp [φ]; omega
            dsimp only [fterm]
            have h4i : (4 : ℝ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [show c (φ r) * ((4 : ℝ) ^ (φ r : ℕ))⁻¹ * (4 : ℝ) ^ (i : ℕ) =
                c (φ r) * (1 / 4 : ℝ) * ((4 : ℝ) ^ r)⁻¹ by
              rw [hφ_val, pow_add, pow_succ, mul_inv, mul_inv]; field_simp [h4i]]
            nlinarith [(hc_bounds (φ r)).2, show (0 : ℝ) ≤ ((4 : ℝ) ^ r)⁻¹ by positivity]))
    rw [← Finset.mul_sum, sum_three_quarters_inv_pow_four] at hT_le_img
    linarith [show (0 : ℝ) < ((4 : ℝ) ^ (k - 1 - (i : ℕ)))⁻¹ by positivity]
  have harg : a * (4 : ℝ) ^ (i : ℕ) = 2 * Real.pi * (c i + T) + (M : ℝ) * (2 * Real.pi) := by
    dsimp only [a]; rw [mul_assoc, hsplit, hhead, hmid]; dsimp only [T]; ring
  rw [sinLoss_def, show Real.sin (a * (4 : ℝ) ^ (i : ℕ)) = Real.sin (2 * Real.pi * (c i + T)) by
    rw [harg, Real.sin_add_int_mul_two_pi]]
  rcases hγi : γ i with _ | _
  · have hc_val : c i = 3 / 4 := by simp [c, hγi]
    have hpos := Real.sin_pos_of_mem_Ioo
      (by rw [hc_val]; constructor <;> nlinarith [Real.pi_pos] :
        2 * Real.pi - 2 * Real.pi * (c i + T) ∈ Set.Ioo 0 Real.pi)
    rw [Real.sin_two_pi_sub] at hpos
    simp only [Bool.false_eq_true, iff_false, not_lt]; linarith
  · have hc_val : c i = 1 / 4 := by simp [c, hγi]
    have hpos := Real.sin_pos_of_mem_Ioo
      (by rw [hc_val]; constructor <;> nlinarith [Real.pi_pos] :
        2 * Real.pi * (c i + T) ∈ Set.Ioo 0 Real.pi)
    simp only [iff_true]; linarith

/-- **Remark B.7 (1D Lipschitz-loss blowup)**: composing `linearScaleClass` (`Pdim ≤ 2`) with the
`1 / 2`-Lipschitz bounded loss `sinLoss` yields infinite pseudo-dimension `⊤`. -/
theorem sinLoss_comp_linearScaleClass_pseudoDim_eq_top :
    ProbabilityTheory.pseudoDim
      {g : ℝ → ℝ | ∃ f ∈ linearScaleClass, g = fun x ↦ sinLoss (f x) 0} = ⊤ := by
  refine eq_top_iff.mpr ?_
  by_contra! hlt
  cases hpdim_eq : ProbabilityTheory.pseudoDim
      {g : ℝ → ℝ | ∃ f ∈ linearScaleClass, g = fun x ↦ sinLoss (f x) 0} with
  | top => exact absurd hpdim_eq hlt.ne
  | coe n =>
    have hshat : ProbabilityTheory.PseudoShatters
        {g : ℝ → ℝ | ∃ f ∈ linearScaleClass, g = fun x ↦ sinLoss (f x) 0}
        (fun i : Fin (n + 1) ↦ (4 : ℝ) ^ (i : ℕ)) (fun _ : Fin (n + 1) ↦ 1 / 2) := fun γ ↦ by
      obtain ⟨a, ha, hiff⟩ := base4_sin_shatter_aux (n + 1) γ
      exact ⟨fun x ↦ sinLoss (a * x) 0, ⟨fun x ↦ a * x, ⟨a, ha, rfl⟩, rfl⟩, hiff⟩
    have hle := ProbabilityTheory.le_pseudoDim_of_pseudoShatters hshat
    rw [hpdim_eq] at hle; exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) hle

/-- Vector-signature (`Fin 1 → ℝ → Fin 1 → ℝ`) counterpart of `linearScaleClass`. -/
def linearScaleClassFin : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
  {f | ∃ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f = fun x _ ↦ a * x 0}

lemma linearScaleClassFin_def :
    linearScaleClassFin = {f | ∃ a ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f = fun x _ ↦ a * x 0} :=
  by rfl

/-- The scalar projection of `linearScaleClassFin` has pseudo-dimension at most `2` (and `< ⊤`). -/
theorem linearScaleClassFin_pseudoDim_lt_top :
    ProbabilityTheory.pseudoDim ((fun f x ↦ f x 0) '' linearScaleClassFin) < ⊤ := by
  have hpdim : ProbabilityTheory.HasPseudoDimLe ((fun f x ↦ f x 0) '' linearScaleClassFin) 2 := by
    rw [ProbabilityTheory.hasPseudoDimLe_iff]
    intro x y hshat
    refine (ProbabilityTheory.hasPseudoDimLe_iff.mp linearScaleClass_hasPseudoDimLe)
      (fun i ↦ x i 0) y (fun γ ↦ ?_)
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hiff⟩ := hshat γ
    exact ⟨fun t ↦ a * t, ⟨a, ha, rfl⟩, hiff⟩
  exact lt_of_le_of_lt (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr hpdim)
    (WithTop.coe_lt_top 2)

/-- **Remark B.7 (`compositeLossClass` blowup)**: composing `linearScaleClassFin` with the
`1 / 2`-Lipschitz bounded loss `(y₁, y₂) ↦ sinLoss (y₁ 0) (y₂ 0)` produces a `compositeLossClass`
with infinite pseudo-dimension `⊤`. -/
theorem sinLoss_compositeLossClass_pseudoDim_eq_top :
    ProbabilityTheory.pseudoDim
      (compositeLossClass linearScaleClassFin (fun y₁ y₂ ↦ sinLoss (y₁ 0) (y₂ 0))) = ⊤ := by
  refine eq_top_iff.mpr ?_
  by_contra! hlt
  cases hpdim_eq : ProbabilityTheory.pseudoDim
      (compositeLossClass linearScaleClassFin (fun y₁ y₂ ↦ sinLoss (y₁ 0) (y₂ 0))) with
  | top => exact absurd hpdim_eq hlt.ne
  | coe n =>
    have hshat : ProbabilityTheory.PseudoShatters
        (compositeLossClass linearScaleClassFin (fun y₁ y₂ ↦ sinLoss (y₁ 0) (y₂ 0)))
        (fun i : Fin (n + 1) ↦ (fun _ ↦ (4 : ℝ) ^ (i : ℕ), fun _ ↦ 0))
        (fun _ : Fin (n + 1) ↦ 1 / 2) := fun γ ↦ by
      obtain ⟨a, ha, hiff⟩ := base4_sin_shatter_aux (n + 1) γ
      exact ⟨_, ⟨fun x _ ↦ a * x 0, ⟨a, ha, rfl⟩, rfl⟩, hiff⟩
    have hle := ProbabilityTheory.le_pseudoDim_of_pseudoShatters hshat
    rw [hpdim_eq] at hle; exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) hle

end Papers.arxiv_2605_07097
