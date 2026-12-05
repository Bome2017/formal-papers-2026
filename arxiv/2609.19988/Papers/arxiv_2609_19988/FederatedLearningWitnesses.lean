module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yaiza Bermudez, Samir M. Perlaza, and
Iñaki Esnaola, "Equivalence Between Nested Gibbs Measures and Log-Linear Combinations of Gibbs
Measures", arXiv:2609.19988 (v1), https://arxiv.org/abs/2609.19988v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_19988.FederatedLearning

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Real-Line Witnesses and Negative Checks for Section 4 (`arXiv:2609.19988v1`)

Concrete real-line intended-domain federated learning witness and negative exponent-domain checks
for Section 4 (`Applications in One-Shot Federated Learning`) of Bermudez, Perlaza, and Esnaola
(`arXiv:2609.19988v1`).

## Main declarations

- `Papers.arxiv_2609_19988.exists_federatedLearning_real_witness`: two-client quadratic-loss
  witness on $\mathbb{R}$ (`volume`) with $n = (2, 3)$, $n_0 = 5$, $\lambda_0 = 2$,
  $\lambda_k = 1 / n_k$, and $\alpha_k = 1 / (5 \cdot 2)$ matching the centralized Gibbs measure.
- `Papers.arxiv_2609_19988.not_isLogLinearCombinationFamily_neg_alpha_real`,
  `Papers.arxiv_2609_19988.not_isLogLinearCombinationFamily_neg_alpha_bool`: negative checks for
  negative exponents ($\alpha_0 = -1 < 0$) on zero-density sets.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

section RealLineWitnessAndNegativeChecks

private lemma neZero_volume_real : NeZero (volume : Measure ℝ) :=
  ⟨fun h ↦ by
    have h01 : (volume : Measure ℝ) (Set.Ioo 0 1) = 0 := by simp [h]
    simp at h01⟩

private lemma integrable_exp_neg_mul_sq_shift (a c x₀ : ℝ) (ha : 0 < a) :
    Integrable (fun θ : ℝ ↦ Real.exp (-(a * (θ - x₀) ^ 2 + c))) volume := by
  have heq : (fun θ : ℝ ↦ Real.exp (-(a * (θ - x₀) ^ 2 + c))) =
      fun θ : ℝ ↦ Real.exp (-c) * Real.exp (-(a * (θ - x₀) ^ 2)) := by
    ext θ; rw [← Real.exp_add]; congr 1; ring
  have hbase : Integrable (fun θ : ℝ ↦ Real.exp (-(a * (θ - x₀) ^ 2))) volume := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq ha).comp_sub_right x₀
  rw [heq]
  exact hbase.const_mul (Real.exp (-c))

private lemma integrable_sq_add_const_mul_exp_shift :
    Integrable (fun θ : ℝ ↦
      Real.exp (-(2⁻¹ * ((θ - 2) ^ 2 + 2))) • ((θ - 2) ^ 2 + 2)) volume := by
  have hdom : Integrable (fun θ : ℝ ↦ 6 * Real.exp (-(4⁻¹ * (θ - 2) ^ 2))) volume := by
    simpa only [neg_mul] using
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4⁻¹)).comp_sub_right 2).const_mul 6
  refine hdom.mono' (by fun_prop) (.of_forall fun θ ↦ ?_)
  set u : ℝ := 2⁻¹ * (θ - 2) ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hsq : (θ - 2) ^ 2 + 2 = 2 * u + 2 := by dsimp [u]; ring
  have hexp_split : Real.exp (-(2⁻¹ * ((θ - 2) ^ 2 + 2))) = Real.exp (-1) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp [u]; ring
  have hlin : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h1 : Real.exp (-u) * u ≤ 2 * Real.exp (-(u / 2)) := by
    have hs : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-(u / 2)) * (u / 2) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]; exact hlin
    nlinarith [Real.exp_pos (-(u / 2))]
  have h2 : Real.exp (-u) ≤ Real.exp (-(u / 2)) := by rw [Real.exp_le_exp]; linarith
  have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have he1_nonneg : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hexp_split, hsq]
  have hbound : Real.exp (-1) * Real.exp (-u) * (2 * u + 2) ≤ 6 * Real.exp (-(u / 2)) := by
    have h_inner : Real.exp (-u) * (2 * u + 2) ≤ 6 * Real.exp (-(u / 2)) := by linarith
    nlinarith [Real.exp_pos (-(u / 2))]
  refine hbound.trans_eq ?_; congr 2; dsimp [u]; ring

/-- Concrete non-degenerate intended-domain witness on `ℝ` (`volume`) for two clients with
$n = (2, 3)$, $n_0 = 5$, $\lambda_0 = 2$, $\lambda_k = 1 / n_k$, $\alpha_k = 1 / (5 \cdot 2)$,
squared-error loss $\ell((x, y), \theta) = (y - \theta x)^2$, and explicit local datasets
$\mathbf{z}_1 = ((1, 1), (1, 3))$ and $\mathbf{z}_2 = ((1, 0), (1, 2), (1, 4))$, verifying local
client Gibbs measures, server log-linear aggregation, centralized Gibbs equality, zero relative
entropy, and variational free-energy minimization. -/
theorem exists_federatedLearning_real_witness :
    ∃ (n : Fin 2 → ℕ) (α lam : Fin 2 → ℝ) (lam₀ : ℝ)
      (loss : (ℝ × ℝ) × ℝ → ℝ) (Q : Measure ℝ) (Qclient P : Fin 2 → Measure ℝ)
      (z : ∀ k : Fin 2, Fin (n k) → ℝ × ℝ),
      n = ![2, 3] ∧ ∑ k, n k = 5 ∧ lam₀ = 2 ∧
      (∀ k, lam k = 1 / (n k : ℝ)) ∧ (∀ k, α k = 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀)) ∧
      loss = (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2 - p.2 * p.1.1) ^ 2) ∧
      Q = volume ∧ Qclient = ![volume, volume] ∧
      (∀ θ : ℝ, ∑ i : Fin (n 0), loss (z 0 i, θ) = 2 * (θ - 2) ^ 2 + 2) ∧
      (∀ θ : ℝ, ∑ i : Fin (n 1), loss (z 1 i, θ) = 3 * (θ - 2) ^ 2 + 8) ∧
      (∀ k : Fin 2,
        IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k)) ∧
      IsLogLinearCombinationFamily α Qclient Q P
        (logLinearCombinationFamily α Qclient Q P) ∧
      logLinearCombinationFamily α Qclient Q P =
        gibbsMeasure Q lam₀⁻¹
          (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)) ∧
      InformationTheory.klDiv (logLinearCombinationFamily α Qclient Q P)
        (gibbsMeasure Q lam₀⁻¹
          (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) = 0 ∧
      IsGibbsMinimizer Q lam₀⁻¹
        (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
        (logLinearCombinationFamily α Qclient Q P) := by
  let n : Fin 2 → ℕ := ![2, 3]
  let lam₀ : ℝ := 2
  let lam : Fin 2 → ℝ := fun k ↦ 1 / (n k : ℝ)
  let α : Fin 2 → ℝ := fun _ ↦ 1 / (((∑ j, n j : ℕ) : ℝ) * lam₀)
  let loss : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ (p.1.2 - p.2 * p.1.1) ^ 2
  let Q : Measure ℝ := volume
  let Qclient : Fin 2 → Measure ℝ := ![volume, volume]
  let z : ∀ k : Fin 2, Fin (n k) → ℝ × ℝ := fun k ↦
    match k with
    | ⟨0, _⟩ => ![(1, 1), (1, 3)]
    | ⟨1, _⟩ => ![(1, 0), (1, 2), (1, 4)]
  have hn0 : n 0 = 2 := rfl
  have hn1 : n 1 = 3 := rfl
  have hne_vol : NeZero Q := neZero_volume_real
  have hne_client : ∀ k : Fin 2, NeZero (Qclient k) := by
    rw [Fin.forall_fin_two]; exact ⟨neZero_volume_real, neZero_volume_real⟩
  have hn_pos : ∀ k : Fin 2, 0 < n k := by rw [Fin.forall_fin_two]; exact ⟨by decide, by decide⟩
  have hn_sum : ∑ j : Fin 2, n j = 5 := by simp [n, Fin.sum_univ_two]
  have hlam_ne : ∀ k : Fin 2, lam k ≠ 0 := by rw [Fin.forall_fin_two]; simp [lam, n]
  have hα_ne : ∀ k : Fin 2, α k ≠ 0 := fun _ ↦ by simp [α, hn_sum, lam₀]
  have hsum0 : ∀ θ : ℝ, ∑ i : Fin (n 0), loss (z 0 i, θ) = 2 * (θ - 2) ^ 2 + 2 := fun θ ↦ by
    change ∑ i : Fin 2, loss ((![(1, 1), (1, 3)] : Fin 2 → ℝ × ℝ) i, θ) = _
    simp [loss, Fin.sum_univ_two]; ring
  have hsum1 : ∀ θ : ℝ, ∑ i : Fin (n 1), loss (z 1 i, θ) = 3 * (θ - 2) ^ 2 + 8 := fun θ ↦ by
    change ∑ i : Fin 3, loss ((![(1, 0), (1, 2), (1, 4)] : Fin 3 → ℝ × ℝ) i, θ) = _
    simp [loss, Fin.sum_univ_three]; ring
  have hemp0 : ∀ θ : ℝ, empiricalRisk (n 0) loss (z 0, θ) = (θ - 2) ^ 2 + 1 := fun θ ↦ by
    rw [empiricalRisk_apply, hsum0 θ, hn0]; norm_num; ring
  have hemp1 : ∀ θ : ℝ, empiricalRisk (n 1) loss (z 1, θ) = (θ - 2) ^ 2 + 8 / 3 := fun θ ↦ by
    rw [empiricalRisk_apply, hsum1 θ, hn1]; norm_num; ring
  have hemp_agg : ∀ θ : ℝ,
      empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ) = (θ - 2) ^ 2 + 2 := fun θ ↦ by
    rw [empiricalRisk_aggregateDataset hn_pos loss z θ, Fin.sum_univ_two, hemp0 θ, hemp1 θ, hn_sum,
      hn0, hn1]
    norm_num; ring
  have hZ_client : ∀ k : Fin 2,
      Integrable (fun θ ↦ Real.exp (-((lam k)⁻¹ * empiricalRisk (n k) loss (z k, θ))))
        (Qclient k) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have heq : (fun θ : ℝ ↦ Real.exp (-((lam 0)⁻¹ * empiricalRisk (n 0) loss (z 0, θ)))) =
          fun θ : ℝ ↦ Real.exp (-(2 * (θ - 2) ^ 2 + 2)) := by
        ext θ; rw [hemp0 θ]; simp only [lam, hn0, Nat.cast_ofNat, one_div, inv_inv]; congr 1; ring
      change Integrable _ volume; rw [heq]
      exact integrable_exp_neg_mul_sq_shift 2 2 2 (by norm_num)
    · have heq : (fun θ : ℝ ↦ Real.exp (-((lam 1)⁻¹ * empiricalRisk (n 1) loss (z 1, θ)))) =
          fun θ : ℝ ↦ Real.exp (-(3 * (θ - 2) ^ 2 + 8)) := by
        ext θ; rw [hemp1 θ]; simp only [lam, hn1, Nat.cast_ofNat, one_div, inv_inv]; congr 1; ring
      change Integrable _ volume; rw [heq]
      exact integrable_exp_neg_mul_sq_shift 3 8 2 (by norm_num)
  let P : Fin 2 → Measure ℝ := fun k ↦
    gibbsMeasure (Qclient k) (lam k)⁻¹ (fun θ ↦ empiricalRisk (n k) loss (z k, θ))
  have hP : ∀ k : Fin 2,
      IsGibbsProbMeasure (empiricalRisk (n k) loss) (Qclient k) (lam k) (z k) (P k) := by
    intro k; have : NeZero (Qclient k) := hne_client k
    exact isGibbsProbMeasure_gibbsMeasure (hlam_ne k) (hZ_client k)
  have hQQ : ∀ k : Fin 2, Q ≪ Qclient k := by
    rw [Fin.forall_fin_two]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  have hZ_cent : Integrable
      (fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))))
      Q := by
    have heq : (fun θ : ℝ ↦
        Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)))) =
        fun θ : ℝ ↦ Real.exp (-(2⁻¹ * (θ - 2) ^ 2 + 1)) := by
      ext θ; rw [hemp_agg θ]; simp only [lam₀]; congr 1; ring
    rw [heq]; exact integrable_exp_neg_mul_sq_shift 2⁻¹ 1 2 (by norm_num)
  have hratio : ∀ k, α k / lam k = (n k : ℝ) / (((∑ j, n j : ℕ) : ℝ) * lam₀) := fun k ↦ by
    dsimp only [α, lam]
    rw [one_div, one_div, div_inv_eq_mul]
    ring
  have hZ_fed : Integrable
      (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) Q := by
    have hobj : (fun θ ↦ Real.exp (-(1⁻¹ * federatedEffectiveObjective α lam n loss (z, θ)))) =
        fun θ ↦ Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) := by
      ext θ
      rw [inv_one, one_mul, federatedEffectiveObjective_eq_of_ratio hn_pos (by norm_num : 0 < lam₀)
        hratio loss z θ]
    rw [hobj]; exact hZ_cent
  have h_eq := logLinearCombinationFamily_eq_centralized hn_pos (by norm_num : 0 < lam₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hP hQQ
  have h_ll : IsLogLinearCombinationFamily α Qclient Q P
      (logLinearCombinationFamily α Qclient Q P) := by
    rw [logLinearCombinationFamily_gibbsProbMeasure α hP hQQ]
    exact isLogLinearCombinationFamily_gibbsMeasure hα_ne hP hQQ hZ_fed
  have h_kl := klDiv_logLinearCombinationFamily_centralized_eq_zero hn_pos
    (by norm_num : 0 < lam₀) (fun _ ↦ rfl) (fun _ ↦ rfl) hP hQQ
  have hHg : Integrable (fun θ ↦ empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))
      (logLinearCombinationFamily α Qclient Q P) := by
    rw [h_eq, integrable_gibbsMeasure_iff hZ_cent]
    have heq : (fun θ : ℝ ↦
        Real.exp (-(lam₀⁻¹ * empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ))) •
          empiricalRisk (∑ j, n j) loss (aggregateDataset z, θ)) =
        fun θ : ℝ ↦ Real.exp (-(2⁻¹ * ((θ - 2) ^ 2 + 2))) • ((θ - 2) ^ 2 + 2) := by
      ext θ; rw [hemp_agg θ]
    rw [heq]; exact integrable_sq_add_const_mul_exp_shift
  have h_min := isGibbsMinimizer_centralized hn_pos (by norm_num : 0 < lam₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hP hQQ hZ_cent hHg
  exact ⟨n, α, lam, lam₀, loss, Q, Qclient, P, z, rfl, hn_sum, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl,
    rfl, rfl, hsum0, hsum1, hP, h_ll, h_eq, h_kl, h_min⟩

/-- Negative check on `ℝ` for negative exponents ($\alpha_0 = -1 < 0$): when
$Q_0 = Q_1 = Q = \mathrm{volume}|_{[0, 2]}$, $P_0 = \mathrm{volume}|_{[0, 1]}$, and
$P_1 = \frac{1}{2}\mathrm{volume}|_{[0, 2]}$, `IsLogLinearCombinationFamily` fails and
`logLinearPartitionFamily` evaluates to $0$. -/
theorem not_isLogLinearCombinationFamily_neg_alpha_real (S : Measure ℝ) :
    let α : Fin 2 → ℝ := ![-1, 1]
    let Q₁ : Measure ℝ := volume.restrict (Set.Icc 0 2)
    let Qclient : Fin 2 → Measure ℝ := ![Q₁, Q₁]
    let P : Fin 2 → Measure ℝ :=
      ![volume.restrict (Set.Icc 0 1), (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc 0 2)]
    ¬ IsLogLinearCombinationFamily α Qclient Q₁ P S ∧
      logLinearPartitionFamily α Qclient Q₁ P = 0 := by
  intro α Q₁ Qclient P
  have hP0 : P 0 = volume.restrict (Set.Icc 0 1) := rfl
  have hQ0 : Qclient 0 = Q₁ := rfl
  have hα0 : α 0 = -1 := rfl
  have hpos_set : P 0 (Set.Ioo (1 : ℝ) 2) = 0 := by
    rw [hP0, Measure.restrict_apply measurableSet_Ioo]
    have hdisj : Set.Ioo (1 : ℝ) 2 ∩ Set.Icc 0 1 = ∅ := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 _ h2; linarith [h1.1, h2]
    simp [hdisj]
  have hQ₁_pos : Q₁ (Set.Ioo (1 : ℝ) 2) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc 0 2 := fun θ h ↦ ⟨by linarith [h.1], h.2.le⟩
    rw [Set.inter_eq_left.mpr hsub]
    simp
  have hnot_ac : ¬ Q₁ ≪ P 0 := fun h ↦ hQ₁_pos (h hpos_set)
  refine ⟨fun hS ↦
    hnot_ac (hS.ref_absolutelyContinuous_client_of_neg (k := 0) (by rw [hα0]; norm_num)), ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt.not_ge (logLinearPartitionFamily_nonneg _ _ _ _)
  · have hpos := ae_pos_rnDeriv_of_logLinearPartitionFamily_pos hgt 0 (by rw [hα0]; norm_num)
    have hPQ₁ : P 0 ≪ Qclient 0 := by
      rw [hP0, hQ0]
      exact (Measure.restrict_mono_set (volume : Measure ℝ)
        (Set.Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2))).absolutelyContinuous
    have : SigmaFinite (Qclient 0) := by rw [hQ0]; infer_instance
    have : IsProbabilityMeasure (P 0) := by
      rw [hP0]; exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simp⟩
    have hIoo_ae : ∀ᵐ θ ∂Q₁.restrict (Set.Ioo 1 2), (P 0).rnDeriv (Qclient 0) θ = 0 := by
      have h0 : (Qclient 0).withDensity ((P 0).rnDeriv (Qclient 0)) (Set.Ioo 1 2) = 0 := by
        rw [Measure.withDensity_rnDeriv_eq (P 0) (Qclient 0) hPQ₁, hpos_set]
      rw [withDensity_apply _ measurableSet_Ioo,
        lintegral_eq_zero_iff (Measure.measurable_rnDeriv (P 0) (Qclient 0))] at h0
      rw [hQ0] at h0
      exact h0
    have hfalse : ∀ᵐ θ ∂Q₁.restrict (Set.Ioo 1 2), False := by
      filter_upwards [hIoo_ae, ae_restrict_of_ae hpos] with θ h0 hpos_θ
      exact hpos_θ.ne' h0
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hQ₁_pos hfalse

/-- Negative check on `Bool` for negative exponents ($\alpha_0 = -1 < 0$): taking
`uBool = 2⁻¹ • (dirac false + dirac true)`, `P = ![Measure.dirac false, uBool]`, and
`Qclient = ![uBool, uBool]`, `IsLogLinearCombinationFamily` fails and
`logLinearCombinationFamily` evaluates to $0$. -/
theorem not_isLogLinearCombinationFamily_neg_alpha_bool (S : Measure Bool) :
    let uBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    let α : Fin 2 → ℝ := ![-1, 1]
    let Qclient : Fin 2 → Measure Bool := ![uBool, uBool]
    let P : Fin 2 → Measure Bool := ![Measure.dirac false, uBool]
    ¬ IsLogLinearCombinationFamily α Qclient uBool P S ∧
      logLinearCombinationFamily α Qclient uBool P = 0 := by
  intro uBool α Qclient P
  have hP0 : P 0 = Measure.dirac false := rfl
  have hQ0 : Qclient 0 = uBool := rfl
  have hα0 : α 0 = -1 := rfl
  have hu_true : uBool {true} ≠ 0 := by simp [uBool]
  have hp_true : P 0 {true} = 0 := by simp [P]
  have hnot_ac : ¬ uBool ≪ P 0 := fun h ↦ hu_true (h hp_true)
  have hu_prob : IsProbabilityMeasure uBool := by
    refine ⟨?_⟩
    simp only [uBool, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hnot_ae : ¬ ∀ᵐ θ ∂uBool, 0 < ((P 0).rnDeriv (Qclient 0) θ) := by
    intro hpos
    have hPQ₁ : P 0 ≪ Qclient 0 := by
      intro s hs
      simp only [hQ0, uBool, smul_apply, add_apply, smul_eq_mul,
        mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
      simpa [hP0] using hs.1
    have : SigmaFinite (Qclient 0) := by rw [hQ0]; infer_instance
    have : IsProbabilityMeasure (P 0) := by rw [hP0]; infer_instance
    have h0 : (Qclient 0).withDensity ((P 0).rnDeriv (Qclient 0)) {true} = 0 := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hPQ₁, hp_true]
    rw [withDensity_apply _ (measurableSet_singleton true),
      lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at h0
    have h0' : ∀ᵐ θ ∂uBool.restrict {true}, (P 0).rnDeriv (Qclient 0) θ = 0 := by
      rw [hQ0] at h0
      exact h0
    have hfalse : ∀ᵐ θ ∂uBool.restrict {true}, False := by
      filter_upwards [h0', ae_restrict_of_ae hpos] with θ h0_θ hpos_θ
      exact hpos_θ.ne' h0_θ
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hu_true hfalse
  exact ⟨fun hS ↦
    hnot_ac (hS.ref_absolutelyContinuous_client_of_neg (k := 0) (by rw [hα0]; norm_num)),
    logLinearCombinationFamily_of_not_ae_pos (k := 0) (by rw [hα0]; norm_num) hnot_ae⟩

end RealLineWitnessAndNegativeChecks

end Papers.arxiv_2609_19988
