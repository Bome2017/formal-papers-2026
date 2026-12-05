module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import Papers.arxiv_2610_15974.BlockBounds
public import Papers.arxiv_2610_15974.LipschitzCovering

/-!
# Lipschitz Covering Discretization and Single-Block Deviation Bounds

This module establishes the Lipschitz-parametrized separability and covering-number single-block
tail bounds, the $\|\cdot\|_\infty$ cube covering number bound, and the single-block Chebyshev
deviation inequalities for indicators, bounded functions, and integrable functions under
$\alpha$-mixing in `arXiv:2610.15974v1`:

1. **Lipschitz-parametrized classes and cube covering numbers**: separability and covering-number
   single-block tail bounds for Lipschitz-parametrized function classes over totally bounded
   pseudometric parameter sets, together with the $\|\cdot\|_\infty$ cube covering bound.
2. **Single-block deviation bounds**: sharp variance-and-mixing Chebyshev bounds for indicators of
   measurable sets and bounded functions, plus truncated-$M$ decomposition bounds for general
   $L^1$ functions and the $L^r$ tail moment estimate.

## Main declarations

- `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_lipschitz`,
  `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_lipschitz_univ`,
  `Papers.«arxiv-2610.15974».measureReal_blockSupDiscrepancy_ge_le_coveringNumber`,
  `Papers.«arxiv-2610.15974».measureReal_blockSupDiscrepancy_ge_le_coveringNumber_univ`,
  `Papers.«arxiv-2610.15974».measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const`,
  `Papers.«arxiv-2610.15974».measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const_univ`,
  `Papers.«arxiv-2610.15974».coveringNumber_pi_Icc_le`,
  `Papers.«arxiv-2610.15974».coveringNumber_pi_Icc_toNat_le`: Lipschitz covering bounds and
  $\ell^\infty$
  cube covering number estimates.
- `Papers.«arxiv-2610.15974».measureReal_centeredBlockMean_indicator_ge_le`,
  `Papers.«arxiv-2610.15974».measureReal_centeredBlockMean_indicator_ge_le_partialMixingSum`,
  `Papers.«arxiv-2610.15974».measureReal_centeredBlockMean_bounded_ge_le`,
  `Papers.«arxiv-2610.15974».measureReal_centeredBlockMean_trunc_ge_le`,
  `Papers.«arxiv-2610.15974».integral_posPart_abs_sub_le_rpow`: single-block deviation inequalities.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`):
- `\label{prop:Lipf}`, line 734: `satisfiesSeparabilityCond_of_lipschitz`,
  `satisfiesSeparabilityCond_of_lipschitz_univ`,
  `measureReal_blockSupDiscrepancy_ge_le_coveringNumber`,
  `measureReal_blockSupDiscrepancy_ge_le_coveringNumber_univ`,
  `measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const`,
  `measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const_univ`,
  `coveringNumber_pi_Icc_le`, `coveringNumber_pi_Icc_toNat_le`.
- `\label{lem:block}`, Remark 2.13 (line 698):
  `measureReal_centeredBlockMean_indicator_ge_le`,
  `measureReal_centeredBlockMean_indicator_ge_le_partialMixingSum`,
  `measureReal_centeredBlockMean_bounded_ge_le`,
  `measureReal_centeredBlockMean_trunc_ge_le`, `integral_posPart_abs_sub_le_rpow`.

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section SingleBlockBounds

private lemma variance_sum_block_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℕ}
    {W : ℕ → Ω → ℝ} (hW_Lp : ∀ j ∈ Finset.Icc 1 B, MemLp (W j) 2 μ)
    {γ0 : ℝ} {γ : ℕ → ℝ} (hγ_diag : ∀ j ∈ Finset.Icc 1 B, Var[W j; μ] ≤ γ0)
    (hγ_off : ∀ i ∈ Finset.Icc 1 B, ∀ j ∈ Finset.Icc 1 B, i < j →
      cov[W i, W j; μ] ≤ γ (j - i))
    (hγ_nn : ∀ k, 0 ≤ γ k) :
    Var[∑ j ∈ Finset.Icc 1 B, W j; μ] ≤
      (B : ℝ) * (γ0 + 2 * ∑ k ∈ Finset.Icc 1 B, γ k) := by
  have hind : ∀ n ≤ B, Var[∑ j ∈ Finset.Icc 1 n, W j; μ] ≤
      (n : ℝ) * (γ0 + 2 * ∑ k ∈ Finset.Icc 1 B, γ k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hnB : n + 1 ≤ B := hn
      have hIcc_succ : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      let Sn : Ω → ℝ := ∑ j ∈ Finset.Icc 1 n, W j
      have hSn_Lp : MemLp Sn 2 μ := memLp_finsetSum' (Finset.Icc 1 n) fun j hj ↦
        hW_Lp j (Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hnB) hj)
      have hWn1_Lp : MemLp (W (n + 1)) 2 μ :=
        hW_Lp (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, hnB⟩)
      rw [show (∑ j ∈ Finset.Icc 1 (n + 1), W j) = Sn + W (n + 1) by
          rw [hIcc_succ, Finset.sum_insert (by simp), add_comm], variance_add hSn_Lp hWn1_Lp]
      have hvar_n1 : Var[W (n + 1); μ] ≤ γ0 :=
        hγ_diag (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, hnB⟩)
      have hcov_Sn : cov[Sn, W (n + 1); μ] ≤ ∑ k ∈ Finset.Icc 1 B, γ k := by
        rw [show Sn = ∑ j ∈ Finset.Icc 1 n, W j from rfl,
          covariance_sum_left' (fun j hj ↦
            hW_Lp j (Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hnB) hj)) hWn1_Lp]
        calc
          ∑ j ∈ Finset.Icc 1 n, cov[W j, W (n + 1); μ]
            ≤ ∑ j ∈ Finset.Icc 1 n, γ (n + 1 - j) :=
              Finset.sum_le_sum fun j hj ↦
                hγ_off j (Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hnB) hj)
                  (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, hnB⟩)
                  (by rw [Finset.mem_Icc] at hj; omega)
          _ = ∑ k ∈ Finset.Icc 1 n, γ k := Finset.sum_nbij' (fun j ↦ n + 1 - j)
              (fun k ↦ n + 1 - k)
              (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
              (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
              (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
              (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)
          _ ≤ ∑ k ∈ Finset.Icc 1 B, γ k := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hnB)) fun k _ _ ↦ hγ_nn k
      have hih := ih (Nat.le_of_succ_le hnB)
      push_cast; linarith
  exact hind B le_rfl

private lemma centeredBlockMean_meas_ge_le_of_variance {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {B : ℕ} (hB : 1 ≤ B) {g : α → ℝ} (hg_meas : Measurable g)
    (l : ℕ) {η C : ℝ} (hη : 0 < η)
    (hLp : MemLp (fun ω ↦ g (X 0 ω)) 2 μ)
    (hvar : Var[∑ j ∈ Finset.Icc 1 B, (fun ω ↦ g (X (l * B + j) ω)); μ] ≤ C) :
    μ.real {ω | η ≤ |centeredBlockMean B X μ g l ω|} ≤ C / ((B : ℝ) ^ 2 * η ^ 2) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let S_B : Ω → ℝ := ∑ j ∈ Finset.Icc 1 B, (fun ω ↦ g (X (l * B + j) ω))
  have hSB_Lp : MemLp S_B 2 μ := memLp_finsetSum' (Finset.Icc 1 B) fun j _ ↦
    ((hX_id (l * B + j)).comp hg_meas).symm.memLp_snd hLp
  have hSB_mean : ∫ ω, S_B ω ∂μ = (B : ℝ) * ∫ ω, g (X 0 ω) ∂μ := by
    simp only [S_B, Finset.sum_apply]
    rw [integral_finsetSum (f := fun j ω ↦ g (X (l * B + j) ω)) _ fun j _ ↦
      ((((hX_id (l * B + j)).comp hg_meas).symm.memLp_snd hLp).integrable one_le_two)]
    have hterm : ∀ j ∈ Finset.Icc 1 B, ∫ ω, g (X (l * B + j) ω) ∂μ = ∫ ω, g (X 0 ω) ∂μ :=
      fun j _ ↦ ((hX_id (l * B + j)).comp hg_meas).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show B + 1 - 1 = B by omega]
  have hevent : {ω | η ≤ |centeredBlockMean B X μ g l ω|} =
      {ω | (B : ℝ) * η ≤ |S_B ω - ∫ ω', S_B ω' ∂μ|} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, centeredBlockMean_apply, hSB_mean]
    have hdiff : S_B ω - (B : ℝ) * ∫ ω', g (X 0 ω') ∂μ =
        (B : ℝ) * (((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, g (X (l * B + j) ω)) -
          ∫ ω', g (X 0 ω') ∂μ) := by
      simp only [S_B, Finset.sum_apply]; field_simp [hB_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos hB_pos]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hB_pos.le, fun h ↦ le_of_mul_le_mul_left h hB_pos⟩
  rw [hevent]
  have hcheb : μ.real {ω | (B : ℝ) * η ≤ |S_B ω - ∫ ω', S_B ω' ∂μ|} ≤
      Var[S_B; μ] / ((B : ℝ) * η) ^ 2 := by
    rw [measureReal_def]
    have hnn : 0 ≤ Var[S_B; μ] / ((B : ℝ) * η) ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hSB_Lp (mul_pos hB_pos hη))).trans_eq (ENNReal.toReal_ofReal hnn)
  refine hcheb.trans ?_
  rw [show ((B : ℝ) * η) ^ 2 = (B : ℝ) ^ 2 * η ^ 2 by ring]
  exact div_le_div_of_nonneg_right hvar (by positivity)

/-- **Single-block deviation bound (i)** for indicator functions of measurable sets:
`μ.real {ω | η ≤ |μ_l(1_S)|} ≤ (p(1 - p) + 2 ∑_{k=1}^B min(α^X(k), p(1 - p))) / (B η^2)`
where `p = μ.real (X 0 ⁻¹' S)`. -/
theorem measureReal_centeredBlockMean_indicator_ge_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {B : ℕ} (hB : 1 ≤ B) {S : Set α} (hS : MeasurableSet S)
    (l : ℕ) {η : ℝ} (hη : 0 < η) :
    let p : ℝ := μ.real (X 0 ⁻¹' S)
    μ.real {ω | η ≤ |centeredBlockMean B X μ (S.indicator (fun _ ↦ (1 : ℝ))) l ω|} ≤
      (p * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 B, min (natProcessAlphaMixing X μ k) (p * (1 - p))) /
        ((B : ℝ) * η ^ 2) := by
  intro p
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let g : α → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_one.indicator hS
  let W (j : ℕ) (ω : Ω) : ℝ := g (X (l * B + j) ω)
  have hW_ind (n : ℕ) : (fun ω ↦ g (X n ω)) = (X n ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
    classical
    ext ω; dsimp [g]; rw [Set.indicator_apply, Set.indicator_apply]; rfl
  have hW_Lp (j : ℕ) : MemLp (W j) 2 μ := MemLp.of_bound
    (hg_meas.comp (hX_meas _)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      dsimp [W, g]; by_cases h : X (l * B + j) ω ∈ S <;> simp [h])
  have hp_mem : ∀ n, μ.real (X n ⁻¹' S) = p := fun n ↦ by
    have hpre : μ (X n ⁻¹' S) = μ (X 0 ⁻¹' S) := (hX_id n).measure_mem_eq hS
    simp [p, measureReal_def, hpre]
  have hp1p : 0 ≤ p * (1 - p) := mul_nonneg measureReal_nonneg
    (sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans probReal_univ.le))
  have hvar_j : ∀ j, Var[W j; μ] = p * (1 - p) := fun j ↦ by
    have hE : MeasurableSet (X (l * B + j) ⁻¹' S) := hS.preimage (hX_meas _)
    have hmean : ∫ ω, W j ω ∂μ = p := by
      change ∫ ω, g (X (l * B + j) ω) ∂μ = p
      rw [hW_ind (l * B + j), integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
        hp_mem]
    have hpow : ∫ ω, (W j ^ 2) ω ∂μ = p := by
      have hsq_eq : (fun ω ↦ (W j ^ 2) ω) = W j := by
        ext ω; change (W j ω) ^ 2 = W j ω
        dsimp [W, g]; by_cases h : X (l * B + j) ω ∈ S <;> simp [h]
      rw [hsq_eq, hmean]
    rw [variance_eq_sub (hW_Lp j), hpow, hmean]; ring
  have hcov_pair : ∀ i j : ℕ, i < j →
      cov[W i, W j; μ] ≤ min (natProcessAlphaMixing X μ (j - i)) (p * (1 - p)) := by
    intro i j hij
    have hEi : MeasurableSet (X (l * B + i) ⁻¹' S) := hS.preimage (hX_meas _)
    have hEj : MeasurableSet (X (l * B + j) ⁻¹' S) := hS.preimage (hX_meas _)
    have hWi : W i = (X (l * B + i) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := hW_ind (l * B + i)
    have hWj : W j = (X (l * B + j) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := hW_ind (l * B + j)
    have hcov_eq : cov[W i, W j; μ] =
        μ.real ((X (l * B + i) ⁻¹' S) ∩ (X (l * B + j) ⁻¹' S)) - p * p := by
      rw [covariance_eq_sub (hW_Lp i) (hW_Lp j)]
      have hIi : ∫ ω, W i ω ∂μ = p := by
        rw [hWi, integral_indicator hEi, setIntegral_const, smul_eq_mul, mul_one, hp_mem]
      have hIj : ∫ ω, W j ω ∂μ = p := by
        rw [hWj, integral_indicator hEj, setIntegral_const, smul_eq_mul, mul_one, hp_mem]
      have hIij : ∫ ω, (W i * W j) ω ∂μ =
          μ.real ((X (l * B + i) ⁻¹' S) ∩ (X (l * B + j) ⁻¹' S)) := by
        have hmul : (W i * W j) =
            ((X (l * B + i) ⁻¹' S) ∩ (X (l * B + j) ⁻¹' S)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; change W i ω * W j ω = _; rw [hWi, hWj]
          by_cases h1 : ω ∈ X (l * B + i) ⁻¹' S <;> by_cases h2 : ω ∈ X (l * B + j) ⁻¹' S <;>
            simp [h1, h2]
        rw [hmul, integral_indicator (hEi.inter hEj), setIntegral_const, smul_eq_mul, mul_one]
      rw [hIij, hIi, hIj]
    refine le_min ?_ ?_
    · have hEi_past : MeasurableSet[natPastSigma X (l * B + i)] (X (l * B + i) ⁻¹' S) :=
        hS.preimage (measurable_natPastSigma_self X (l * B + i))
      have hEj_fut : MeasurableSet[natFutureSigma X (l * B + i + (j - i))]
          (X (l * B + j) ⁻¹' S) := by
        rw [show l * B + i + (j - i) = l * B + j by omega]
        exact hS.preimage (measurable_natFutureSigma_self X (l * B + j))
      have halpha : |cov[W i, W j; μ]| ≤ natProcessAlphaMixing X μ (j - i) := by
        rw [hcov_eq]
        have hpp : p * p = μ.real (X (l * B + i) ⁻¹' S) * μ.real (X (l * B + j) ⁻¹' S) := by
          rw [hp_mem (l * B + i), hp_mem (l * B + j)]
        rw [hpp]
        exact (le_alphaMixing hEi_past hEj_fut).trans
          (alphaMixing_natPastSigma_natFutureSigma_le X μ (l * B + i) (j - i))
      exact (le_abs_self _).trans halpha
    · rw [hcov_eq]
      have hle_p : μ.real ((X (l * B + i) ⁻¹' S) ∩ (X (l * B + j) ⁻¹' S)) ≤ p := by
        have hsub_le : μ.real ((X (l * B + i) ⁻¹' S) ∩ (X (l * B + j) ⁻¹' S)) ≤
            μ.real (X (l * B + i) ⁻¹' S) := measureReal_mono Set.inter_subset_left
        rwa [hp_mem (l * B + i)] at hsub_le
      linarith
  let γ (k : ℕ) : ℝ := min (natProcessAlphaMixing X μ k) (p * (1 - p))
  have hvar_sum : Var[∑ j ∈ Finset.Icc 1 B, (fun ω ↦ g (X (l * B + j) ω)); μ] ≤
      (B : ℝ) * (p * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 B, γ k) :=
    variance_sum_block_le (fun j _ ↦ hW_Lp j) (fun j _ ↦ (hvar_j j).le)
      (fun i _ j _ hij ↦ hcov_pair i j hij)
      (fun k ↦ le_min (natProcessAlphaMixing_nonneg X μ k) hp1p)
  have h0_Lp : MemLp (fun ω ↦ g (X 0 ω)) 2 μ := MemLp.of_bound
    (hg_meas.comp (hX_meas 0)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [g]; by_cases h : X 0 ω ∈ S <;> simp [h])
  refine (centeredBlockMean_meas_ge_le_of_variance hX_id hB hg_meas l hη h0_Lp hvar_sum).trans_eq ?_
  dsimp only [γ]; field_simp [hB_pos.ne', hη.ne']

/-- Coarse `1/4 + 2 * A_B` specialization of `measureReal_centeredBlockMean_indicator_ge_le`. -/
theorem measureReal_centeredBlockMean_indicator_ge_le_partialMixingSum
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {B : ℕ} (hB : 1 ≤ B) {S : Set α} (hS : MeasurableSet S)
    (l : ℕ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ |centeredBlockMean B X μ (S.indicator (fun _ ↦ (1 : ℝ))) l ω|} ≤
      ((1 / 4 : ℝ) + 2 * partialMixingSum X μ B) / ((B : ℝ) * η ^ 2) := by
  set p : ℝ := μ.real (X 0 ⁻¹' S)
  have hp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hsum_le : ∑ k ∈ Finset.Icc 1 B, min (natProcessAlphaMixing X μ k) (p * (1 - p)) ≤
      partialMixingSum X μ B := by
    rw [partialMixingSum_apply]
    exact Finset.sum_le_sum fun k _ ↦ min_le_left _ _
  refine (measureReal_centeredBlockMean_indicator_ge_le hX_meas hX_id hB hS l hη).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Single-block deviation bound (ii)** for bounded measurable functions `|g x| ≤ a`:
`μ.real {ω | η ≤ |μ_l(g)|} ≤ a^2 (1 + 8 A_B) / (B η^2)`. -/
theorem measureReal_centeredBlockMean_bounded_ge_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {B : ℕ} (hB : 1 ≤ B) {g : α → ℝ} (hg_meas : Measurable g)
    {a : ℝ} (ha : ∀ x, |g x| ≤ a)
    (l : ℕ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ |centeredBlockMean B X μ g l ω|} ≤
      a ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * η ^ 2) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let ω₀ : Ω := (MeasureTheory.nonempty_of_isProbabilityMeasure μ).some
  have ha0 : 0 ≤ a := (abs_nonneg (g (X 0 ω₀))).trans (ha (X 0 ω₀))
  let W (j : ℕ) (ω : Ω) : ℝ := g (X (l * B + j) ω)
  have hW_Lp (j : ℕ) : MemLp (W j) 2 μ := MemLp.of_bound
    (hg_meas.comp (hX_meas _)).aestronglyMeasurable a
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha _)
  have hvar_j : ∀ j, Var[W j; μ] ≤ a ^ 2 := fun j ↦ by
    have hsq : ∀ ω, (W j ω) ^ 2 ≤ a ^ 2 := fun ω ↦ by
      rw [← sq_abs (W j ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha _) 2
    calc
      Var[W j; μ] ≤ ∫ ω, (W j ω) ^ 2 ∂μ :=
        variance_le_expectation_sq (hW_Lp j).aestronglyMeasurable
      _ ≤ ∫ _, a ^ 2 ∂μ := integral_mono (hW_Lp j).integrable_sq (integrable_const _) hsq
      _ = a ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hcov_pair : ∀ i j : ℕ, i < j →
      cov[W i, W j; μ] ≤ 4 * a ^ 2 * natProcessAlphaMixing X μ (j - i) := fun i j hij ↦ by
    have hWi_sm : StronglyMeasurable[natPastSigma X (l * B + i)] (W i) :=
      (hg_meas.comp (measurable_natPastSigma_self X (l * B + i))).stronglyMeasurable
    have hWj_sm : StronglyMeasurable[natFutureSigma X (l * B + i + (j - i))] (W j) := by
      rw [show l * B + i + (j - i) = l * B + j by omega]
      exact (hg_meas.comp (measurable_natFutureSigma_self X (l * B + j))).stronglyMeasurable
    have hcov := abs_covariance_le_four_mul_alphaMixing (μ := μ)
      (natPastSigma_le hX_meas (l * B + i))
      (natFutureSigma_le hX_meas (l * B + i + (j - i)))
      hWi_sm hWj_sm (Eventually.of_forall fun ω ↦ ha _) (Eventually.of_forall fun ω ↦ ha _)
    have halpha := alphaMixing_natPastSigma_natFutureSigma_le X μ (l * B + i) (j - i)
    calc
      cov[W i, W j; μ] ≤ |cov[W i, W j; μ]| := le_abs_self _
      _ ≤ 4 * alphaMixing (natPastSigma X (l * B + i))
            (natFutureSigma X (l * B + i + (j - i))) μ * a * a := hcov
      _ ≤ 4 * natProcessAlphaMixing X μ (j - i) * a * a := by gcongr
      _ = 4 * a ^ 2 * natProcessAlphaMixing X μ (j - i) := by ring
  have hvar_sum : Var[∑ j ∈ Finset.Icc 1 B, (fun ω ↦ g (X (l * B + j) ω)); μ] ≤
      (B : ℝ) * (a ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 B, 4 * a ^ 2 * natProcessAlphaMixing X μ k) :=
    variance_sum_block_le (fun j _ ↦ hW_Lp j) (fun j _ ↦ hvar_j j)
      (fun i _ j _ hij ↦ hcov_pair i j hij)
      (fun k ↦ mul_nonneg (by positivity) (natProcessAlphaMixing_nonneg X μ k))
  have h0_Lp : MemLp (fun ω ↦ g (X 0 ω)) 2 μ := MemLp.of_bound
    (hg_meas.comp (hX_meas 0)).aestronglyMeasurable a
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha _)
  refine (centeredBlockMean_meas_ge_le_of_variance hX_id hB hg_meas l hη h0_Lp hvar_sum).trans_eq ?_
  rw [partialMixingSum_apply, ← Finset.mul_sum]
  field_simp [hB_pos.ne', hη.ne']; ring

/-- **Single-block deviation bound (iii)** for general $L^1$ functions via truncation at level
`M ≥ 0`:
`μ.real {ω | η ≤ |μ_l(g)|} ≤ 4 M^2 (1 + 8 A_B) / (B η^2) + 4 ∫ max 0 (|g(X_0)| - M) ∂μ / η`. -/
theorem measureReal_centeredBlockMean_trunc_ge_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {B : ℕ} (hB : 1 ≤ B) {g : α → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X 0 ω)) μ)
    {M : ℝ} (hM : 0 ≤ M) (l : ℕ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ |centeredBlockMean B X μ g l ω|} ≤
      4 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * η ^ 2) +
        4 * (∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ) / η := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let gM : α → ℝ := fun y ↦ max (-M) (min M (g y))
  let rM : α → ℝ := fun y ↦ g y - gM y
  have hgM_meas : Measurable gM := measurable_const.max (measurable_const.min hg_meas)
  have hrM_meas : Measurable rM := hg_meas.sub hgM_meas
  have hgM_bd : ∀ y, |gM y| ≤ M := fun y ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hrM_abs : ∀ y, |rM y| = max (0 : ℝ) (|g y| - M) := fun y ↦ by
    dsimp only [rM, gM]
    rcases le_total (g y) (-M) with h1 | h1
    · have hmax : max (-M) (min M (g y)) = -M := by
        rw [min_eq_right (by linarith)]; exact max_eq_left h1
      rw [hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    · rcases le_total (g y) M with h2 | h2
      · have hmax : max (-M) (min M (g y)) = g y := by
          rw [min_eq_right h2]; exact max_eq_right h1
        rw [hmax, sub_self, abs_zero, max_eq_left]
        exact sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩)
      · have hmax : max (-M) (min M (g y)) = M := by
          rw [min_eq_left h2]; exact max_eq_right (by linarith)
        rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          max_eq_right (by linarith)]
  have hgM_int : Integrable (fun ω ↦ gM (X 0 ω)) μ := Integrable.of_bound
    (hgM_meas.comp (hX_meas 0)).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hgM_bd _)
  have hrM_int : Integrable (fun ω ↦ rM (X 0 ω)) μ := hg_int.sub hgM_int
  have hincl : {ω | η ≤ |centeredBlockMean B X μ g l ω|} ⊆
      {ω | η / 2 ≤ |centeredBlockMean B X μ gM l ω|} ∪
        {ω | η / 2 ≤ |centeredBlockMean B X μ rM l ω|} := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hnot
    have hdecomp : centeredBlockMean B X μ g l ω =
        centeredBlockMean B X μ gM l ω + centeredBlockMean B X μ rM l ω := by
      have hfun : g = gM + rM := by ext y; simp [rM]
      conv_lhs => rw [hfun]
      exact centeredBlockMean_add hgM_int hrM_int l ω
    have htri : |centeredBlockMean B X μ g l ω| ≤
        |centeredBlockMean B X μ gM l ω| + |centeredBlockMean B X μ rM l ω| :=
      hdecomp ▸ abs_add_le _ _
    have hge : η ≤ |centeredBlockMean B X μ g l ω| := hω
    linarith [hnot.1, hnot.2, htri, hge]
  have h1 := measureReal_centeredBlockMean_bounded_ge_le hX_meas hX_id hB hgM_meas hgM_bd l
    (half_pos hη)
  have hrM_id_int : ∀ n, Integrable (fun ω ↦ rM (X n ω)) μ := fun n ↦
    ((hX_id n).comp hrM_meas).integrable_iff.mpr hrM_int
  have hmarkov_rM : μ.real {ω | η / 2 ≤ |centeredBlockMean B X μ rM l ω|} ≤
      4 * (∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ) / η := by
    let E : Set Ω := {ω | η / 2 ≤ |centeredBlockMean B X μ rM l ω|}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const <|
      continuous_abs.measurable.comp <|
        (measurable_centeredBlockMean_blockSigma hrM_meas).mono (blockSigma_le hX_meas) le_rfl
    have hcb_int : Integrable (fun ω ↦ centeredBlockMean B X μ rM l ω) μ :=
      ((integrable_finsetSum _ fun j _ ↦ hrM_id_int (l * B + j)).const_mul _).sub
        (integrable_const _)
    have hadd1 : Integrable (fun ω ↦ (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B,
        |rM (X (l * B + j) ω)|) μ :=
      (integrable_finsetSum _ fun j _ ↦ (hrM_id_int (l * B + j)).abs).const_mul _
    have hsum_abs_int :
        ∫ ω, (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, |rM (X (l * B + j) ω)| ∂μ =
          ∫ ω, |rM (X 0 ω)| ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hrM_id_int (l * B + j)).abs]
      have hterm : ∀ j ∈ Finset.Icc 1 B,
          ∫ ω, |rM (X (l * B + j) ω)| ∂μ = ∫ ω, |rM (X 0 ω)| ∂μ := fun j _ ↦
        ((hX_id (l * B + j)).comp (continuous_abs.measurable.comp hrM_meas)).integral_eq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show B + 1 - 1 = B by omega]
      field_simp [hB_pos.ne']
    have hmean_rM : ∫ ω, |centeredBlockMean B X μ rM l ω| ∂μ ≤
        2 * ∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ := by
      calc
        ∫ ω, |centeredBlockMean B X μ rM l ω| ∂μ
          ≤ ∫ ω, ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, |rM (X (l * B + j) ω)| +
              ∫ ω', |rM (X 0 ω')| ∂μ) ∂μ := by
            refine integral_mono hcb_int.abs (hadd1.add (integrable_const _)) fun ω ↦ ?_
            rw [centeredBlockMean_apply]
            have h1 : |(B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, rM (X (l * B + j) ω)| ≤
                (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, |rM (X (l * B + j) ω)| := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)⁻¹)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            have h2 : |∫ ω', rM (X 0 ω') ∂μ| ≤ ∫ ω', |rM (X 0 ω')| ∂μ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun ω' ↦ rM (X 0 ω'))
            exact (abs_sub _ _).trans (add_le_add h1 h2)
        _ = 2 * ∫ ω, |rM (X 0 ω)| ∂μ := by
            rw [integral_add hadd1 (integrable_const _), hsum_abs_int, integral_const,
              probReal_univ, one_smul]; ring
        _ = 2 * ∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ := by simp_rw [hrM_abs]
    have hE_le : (η / 2) * μ.real E ≤ ∫ ω, |centeredBlockMean B X μ rM l ω| ∂μ := by
      calc
        (η / 2) * μ.real E = ∫ ω, E.indicator (fun _ ↦ η / 2) ω ∂μ := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, |centeredBlockMean B X μ rM l ω| ∂μ := by
          refine integral_mono ((integrable_const _).indicator hE_meas) hcb_int.abs fun ω ↦ ?_
          by_cases hω : ω ∈ E
          · rw [Set.indicator_of_mem hω]; exact hω
          · simpa only [Set.indicator_of_notMem hω] using abs_nonneg _
    rw [le_div_iff₀ hη]; linarith [hE_le.trans hmean_rM]
  calc
    μ.real {ω | η ≤ |centeredBlockMean B X μ g l ω|}
      ≤ μ.real ({ω | η / 2 ≤ |centeredBlockMean B X μ gM l ω|} ∪
          {ω | η / 2 ≤ |centeredBlockMean B X μ rM l ω|}) := measureReal_mono hincl
    _ ≤ μ.real {ω | η / 2 ≤ |centeredBlockMean B X μ gM l ω|} +
          μ.real {ω | η / 2 ≤ |centeredBlockMean B X μ rM l ω|} := measureReal_union_le _ _
    _ ≤ M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * (η / 2) ^ 2) +
          4 * (∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ) / η := add_le_add h1 hmarkov_rM
    _ = 4 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * η ^ 2) +
          4 * (∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ) / η := by ring

/-- Tail moment bound for the truncation remainder: if `1 < r`, `0 < M`, `Measurable g`,
`Measurable (X 0)`, and `Integrable (fun ω ↦ |g (X 0 ω)| ^ r) μ`, then
`∫ ω, max 0 (|g (X 0 ω)| - M) ∂μ ≤ (∫ ω, |g (X 0 ω)| ^ r ∂μ) * M ^ (1 - r)`. -/
theorem integral_posPart_abs_sub_le_rpow
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX0 : Measurable (X 0))
    {g : α → ℝ} (hg : Measurable g)
    {r M : ℝ} (hr : 1 < r) (hM : 0 < M)
    (hmom : Integrable (fun ω ↦ |g (X 0 ω)| ^ r) μ) :
    ∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ ≤ (∫ ω, |g (X 0 ω)| ^ r ∂μ) * M ^ (1 - r) := by
  have hpt : ∀ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ≤ |g (X 0 ω)| ^ r * M ^ (1 - r) := fun ω ↦ by
    rcases le_or_gt |g (X 0 ω)| M with hle | hgt
    · rw [max_eq_left (sub_nonpos.mpr hle)]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (Real.rpow_nonneg hM.le _)
    · rw [max_eq_right (sub_pos.mpr hgt).le]
      have hx_pos : 0 < |g (X 0 ω)| := hM.trans hgt
      have hpow : M ^ (r - 1) ≤ |g (X 0 ω)| ^ (r - 1) :=
        Real.rpow_le_rpow hM.le hgt.le (by linarith)
      calc
        |g (X 0 ω)| - M ≤ |g (X 0 ω)| := sub_le_self _ hM.le
        _ = |g (X 0 ω)| * (M ^ (r - 1) * M ^ (1 - r)) := by
            rw [← Real.rpow_add hM, show (r - 1) + (1 - r) = 0 by ring, Real.rpow_zero, mul_one]
        _ ≤ |g (X 0 ω)| * (|g (X 0 ω)| ^ (r - 1) * M ^ (1 - r)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hM.le _)) hx_pos.le
        _ = (|g (X 0 ω)| ^ (1 : ℝ) * |g (X 0 ω)| ^ (r - 1)) * M ^ (1 - r) := by
            rw [Real.rpow_one]; ring
        _ = |g (X 0 ω)| ^ r * M ^ (1 - r) := by
            rw [← Real.rpow_add hx_pos, show (1 : ℝ) + (r - 1) = r by ring]
  have hint_lhs : Integrable (fun ω ↦ max (0 : ℝ) (|g (X 0 ω)| - M)) μ := by
    refine (hmom.mul_const (M ^ (1 - r))).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.max
        ((continuous_abs.measurable.comp (hg.comp hX0)).sub measurable_const)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_max_left _ _)]; exact hpt ω
  calc
    ∫ ω, max (0 : ℝ) (|g (X 0 ω)| - M) ∂μ
      ≤ ∫ ω, |g (X 0 ω)| ^ r * M ^ (1 - r) ∂μ :=
        integral_mono hint_lhs (hmom.mul_const _) hpt
    _ = (∫ ω, |g (X 0 ω)| ^ r ∂μ) * M ^ (1 - r) := integral_mul_const _ _

end SingleBlockBounds

end Papers.arxiv_2610_15974
