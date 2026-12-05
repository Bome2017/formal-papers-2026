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

public import Papers.arxiv_2610_15974.Regression

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Probability.Density

/-!
# Convergence Rates and Uniform Consistency for MoM Nadaraya–Watson Regression

Formalizes Corollary 3.3 (`cor:NW`) of `arXiv:2610.15974v1`: polynomial $O(n^{-a}\log^a n)$ and
sub-exponential $O(\kappa^{\sqrt{n}})$ uniform concentration rates under heavy-tailed
responses, as well as uniform consistency in outer probability as $h \to 0$ and $B, K \to \infty$.

## Main declarations

* `Papers.«arxiv-2610.15974».exists_blockSize_nwEps_le_one_eighth`
* `Papers.«arxiv-2610.15974».momNadarayaWatson_isBigO_poly`
* `Papers.«arxiv-2610.15974».momNadarayaWatson_isBigO_geom`
* `Papers.«arxiv-2610.15974».nwTarget_uniform_bias_bounds`
* `Papers.«arxiv-2610.15974».exists_seq_tendsto_momNadarayaWatson_uniform_prob`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 3
(`\label{cor:NW}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section RatesAndConsistency

private lemma integrable_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {r : ℝ} (hr : 1 < r) (hmom : Integrable (fun ω ↦ |f ω| ^ r) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hmom).mono' hf (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  rcases le_or_gt |f ω| 1 with hle | hgt
  · linarith [Real.rpow_nonneg (abs_nonneg (f ω)) r]
  · linarith [show |f ω| ≤ |f ω| ^ r by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hr.le]

/-- Block-size calibration under summable strong mixing and $L^r$ ($r > 1$) response moments:
for fixed `0 < h`, `0 < δ₁`, and `0 < δ₂`, there exist `η₁ > 0`, `M ≥ 0`, and `B₀ ≥ 1` such that
`nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M ≤ 1 / 8` and `nwEps2 B D h K_sup L_Ker Z μ δ₂ ≤ 1 / 8` for
all `B ≥ B₀`. -/
theorem exists_blockSize_nwEps_le_one_eighth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} [NeZero d] {D : Set (Fin d → ℝ)} (hD_comp : IsCompact D)
    {h K_sup L_Ker : ℝ} (hh : 0 < h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ} (hZ1 : Measurable (Z 1))
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing Z μ (k + 1)))
    {r : ℝ} (hr : 1 < r) (hmom : Integrable (fun ω ↦ |ψ (Z 1 ω).2| ^ r) μ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ η₁ > 0, ∃ M ≥ 0, ∃ B₀ ≥ 1, ∀ B ≥ B₀,
      nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M ≤ 1 / 8 ∧
        nwEps2 B D h K_sup L_Ker Z μ δ₂ ≤ 1 / 8 := by
  let _ := hD_comp
  have hK_pos : 0 < K_sup := hKer.sup_pos
  have hL_pos : 0 < L_Ker := hKer.lip_pos
  have hI₁_nn : 0 ≤ ∫ ω, |ψ (Z 1 ω).2| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  set η₁ : ℝ := h ^ (d + 1) * δ₁ / (64 * L_Ker * (1 + ∫ ω, |ψ (Z 1 ω).2| ∂μ))
  have hη₁_pos : 0 < η₁ := by positivity
  have hrem₁ : 4 * η₁ * L_Ker * (∫ ω, |ψ (Z 1 ω).2| ∂μ) / (h ^ (d + 1) * δ₁) ≤ 1 / 16 := by
    have heq : 4 * η₁ * L_Ker * (1 + ∫ ω, |ψ (Z 1 ω).2| ∂μ) / (h ^ (d + 1) * δ₁) = 1 / 16 := by
      dsimp only [η₁]; field_simp [hh.ne', hδ₁.ne', hL_pos.ne']; ring
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)).trans_eq heq
  set N₁ : ℝ := ((Metric.coveringNumber η₁.toNNReal D).toNat : ℝ)
  set c_env : ℝ := (h ^ d)⁻¹ * K_sup
  have hc_env_pos : 0 < c_env := by positivity
  have hmom_env : Integrable (fun ω ↦ |c_env * ψ (Z 1 ω).2| ^ r) μ := by
    have heq : (fun ω ↦ |c_env * ψ (Z 1 ω).2| ^ r) = fun ω ↦ c_env ^ r * |ψ (Z 1 ω).2| ^ r :=
      funext fun _ ↦ by
        rw [abs_mul, abs_of_pos hc_env_pos, Real.mul_rpow hc_env_pos.le (abs_nonneg _)]
    exact heq ▸ hmom.const_mul _
  set I_r : ℝ := ∫ ω, |c_env * ψ (Z 1 ω).2| ^ r ∂μ
  have hIr_nn : 0 ≤ I_r := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  set M : ℝ := max 1 (((256 * (N₁ + 1) * (I_r + 1)) / δ₁) ^ (1 / (r - 1)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail₁ : N₁ * (8 * (∫ ω, max (0 : ℝ) (c_env * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁) ≤ 1 / 32 := by
    let Z_shift : ℕ → Ω → (Fin d → ℝ) × ℝ := fun _ ↦ Z 1
    let g_env : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ c_env * ψ p.2
    have hrpow_bd := integral_posPart_abs_sub_le_rpow (X := Z_shift) hZ1
      (measurable_const.mul (hψ_meas.comp measurable_snd)) hr hM_pos hmom_env
    have hbase_pos : 0 < (256 * (N₁ + 1) * (I_r + 1)) / δ₁ := by positivity
    have hM_pow : (256 * (N₁ + 1) * (I_r + 1)) / δ₁ ≤ M ^ (r - 1) :=
      (by rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one] :
        (256 * (N₁ + 1) * (I_r + 1)) / δ₁ =
          (((256 * (N₁ + 1) * (I_r + 1)) / δ₁) ^ (1 / (r - 1))) ^ (r - 1)).trans_le
        (Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) (le_max_right _ _) (by linarith))
    have hM_inv : M ^ (1 - r) ≤ δ₁ / (256 * (N₁ + 1) * (I_r + 1)) := by
      rw [show (1 - r : ℝ) = -(r - 1) by ring, Real.rpow_neg hM_pos.le,
        inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hM_pos _) (by positivity), one_mul]
      linarith [(div_le_iff₀ hδ₁).mp hM_pow]
    have hlhs_eq : ∫ ω, max (0 : ℝ) (c_env * |ψ (Z 1 ω).2| - M) ∂μ =
        ∫ ω, max (0 : ℝ) (|g_env (Z_shift 0 ω)| - M) ∂μ :=
      integral_congr_ae <| ae_of_all _ fun ω ↦ by
        dsimp [g_env, Z_shift]; rw [abs_mul, abs_of_pos hc_env_pos]
    have hint_le := (hlhs_eq.trans_le hrpow_bd).trans (mul_le_mul_of_nonneg_left hM_inv hIr_nn)
    have hN1_nn : 0 ≤ N₁ := Nat.cast_nonneg (Metric.coveringNumber η₁.toNNReal D).toNat
    have hprod_le : N₁ * I_r ≤ (N₁ + 1) * (I_r + 1) := by nlinarith
    have hN1_ne : N₁ + 1 ≠ 0 := by positivity
    have hIr1_ne : I_r + 1 ≠ 0 := by positivity
    calc
      N₁ * (8 * (∫ ω, max (0 : ℝ) (c_env * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁)
        ≤ N₁ * (8 * (I_r * (δ₁ / (256 * (N₁ + 1) * (I_r + 1)))) / δ₁) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hint_le (by norm_num)) hδ₁.le) (by positivity)
      _ = (N₁ * I_r) / (32 * ((N₁ + 1) * (I_r + 1))) := by field_simp [hδ₁.ne']; ring
      _ ≤ ((N₁ + 1) * (I_r + 1)) / (32 * ((N₁ + 1) * (I_r + 1))) :=
          div_le_div_of_nonneg_right hprod_le (by positivity)
      _ = 1 / 32 := by field_simp [hN1_ne, hIr1_ne]
  set A_inf : ℝ := totalMixingSum Z μ
  have hA_nn : 0 ≤ A_inf := tsum_nonneg fun k ↦ natProcessAlphaMixing_nonneg Z μ (k + 1)
  set C₁_B : ℝ := N₁ * (16 * M ^ 2 * (1 + 8 * A_inf)) / δ₁ ^ 2
  set N₂ : ℝ := ((Metric.coveringNumber (δ₂ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ)
  set C₂_B : ℝ := N₂ * (4 * K_sup ^ 2 * (1 + 8 * A_inf)) / (h ^ (2 * d) * δ₂ ^ 2)
  let B₀ : ℕ := max 1 (max ⌈32 * C₁_B⌉₊ ⌈8 * C₂_B⌉₊)
  refine ⟨η₁, hη₁_pos, M, hM_pos.le, B₀, le_max_left 1 _, fun B hB ↦ ?_⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 _).trans hB)
  have hB_max : max ⌈32 * C₁_B⌉₊ ⌈8 * C₂_B⌉₊ ≤ B := (le_max_right 1 _).trans hB
  have hAB : partialMixingSum Z μ B ≤ A_inf := partialMixingSum_le_totalMixingSum hsum B
  constructor
  · have hB_C1 : 32 * C₁_B ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hB_max)
    have hvar₁ : N₁ * (16 * M ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * δ₁ ^ 2)) ≤
        1 / 32 := by
      refine (?_ : _ ≤ C₁_B / (B : ℝ)).trans ((div_le_iff₀ hB_pos).mpr (by linarith))
      dsimp only [C₁_B]
      refine (by gcongr : _ ≤ N₁ * (16 * M ^ 2 * (1 + 8 * A_inf) / ((B : ℝ) * δ₁ ^ 2))).trans_eq ?_
      field_simp [hB_pos.ne', hδ₁.ne']
    rw [nwEps1_apply, mul_add]
    change N₁ * _ + N₁ * (8 * (∫ ω, max (0 : ℝ) (c_env * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁) + _ ≤ 1 / 8
    linarith [hvar₁, htail₁, hrem₁]
  · have hB_C2 : 8 * C₂_B ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hB_max)
    rw [nwEps2_apply]
    refine (?_ : _ ≤ C₂_B / (B : ℝ)).trans ((div_le_iff₀ hB_pos).mpr (by linarith))
    dsimp only [C₂_B]
    refine (by gcongr : _ ≤ N₂ * (4 * K_sup ^ 2 * (1 + 8 * A_inf) /
        ((B : ℝ) * h ^ (2 * d) * δ₂ ^ 2))).trans_eq ?_
    field_simp [hB_pos.ne', hh.ne', hδ₂.ne']

/-- Simplified `2 * rioBound K q (1 / 4) (α^Z(q B))` deviation bound when `(n_o : ℝ) ≤ K / 8` and
both `nwEps1` and `nwEps2` are at most `1 / 8` (giving margins `Δ₁, Δ₂ ≥ 1 / 4`). -/
theorem measureReal_momNadarayaWatson_sub_gt_le_two_rioBound_quarter
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d K B n_o : ℕ} [NeZero d] [NeZero K] (hB : 1 ≤ B)
    {D : Set (Fin d → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {h K_sup L_Ker : ℝ} (hh : 0 < h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {Z Z_corr : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hψ_int : Integrable (fun ω ↦ ψ (Z 1 ω).2) μ)
    (hZ_meas : ∀ t, Measurable (Z t)) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    (hcorr : IsBlockCorruptedAtMost K B n_o Z Z_corr) (hno : (n_o : ℝ) ≤ (K : ℝ) / 8)
    {δ₁ δ₂ η₁ M : ℝ}
    (hb_pos : 0 < sInf (nwTargetDenom h Ker Z μ '' D))
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₂_lt : δ₂ < sInf (nwTargetDenom h Ker Z μ '' D))
    (hη₁ : 0 < η₁) (hM : 0 ≤ M)
    (hε₁ : nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M ≤ 1 / 8)
    (hε₂ : nwEps2 B D h K_sup L_Ker Z μ δ₂ ≤ 1 / 8)
    {q : ℕ} (hq1 : 1 < q) (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 4 : ℝ)) :
    let b_h : ℝ := sInf (nwTargetDenom h Ker Z μ '' D)
    let M_h : ℝ := sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D)
    μ.real {ω | ENNReal.ofReal ((δ₁ + M_h * δ₂) / (b_h - δ₂)) <
        ⨆ x ∈ D, ENNReal.ofReal
          |momNadarayaWatson K B h Ker ψ Z_corr x ω - nwSmoothedTarget h Ker ψ Z μ x|} ≤
      2 * rioBound K q (1 / 4) (natProcessAlphaMixing Z μ (q * B)) := by
  intro b_h M_h
  have hno_div : (n_o : ℝ) / (K : ℝ) ≤ 1 / 8 :=
    (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos K))).mpr (by linarith)
  set Δ₁ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M
  set Δ₂ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps2 B D h K_sup L_Ker Z μ δ₂
  have hΔ₁_q : (1 / 4 : ℝ) ≤ Δ₁ := by dsimp only [Δ₁]; linarith
  have hΔ₂_q : (1 / 4 : ℝ) ≤ Δ₂ := by dsimp only [Δ₂]; linarith
  have hmain : μ.real {ω | ENNReal.ofReal ((δ₁ + M_h * δ₂) / (b_h - δ₂)) <
        ⨆ x ∈ D, ENNReal.ofReal
          |momNadarayaWatson K B h Ker ψ Z_corr x ω - nwSmoothedTarget h Ker ψ Z μ x|} ≤
      rioBound K q Δ₁ (natProcessAlphaMixing Z μ (q * B)) +
        rioBound K q Δ₂ (natProcessAlphaMixing Z μ (q * B)) :=
    measureReal_momNadarayaWatson_sub_gt_le_rio hB hD_comp hD_ne hh hKer hψ_meas
      hψ_int hZ_meas hZ_id hcorr hb_pos hδ₁ hδ₂ hδ₂_lt hη₁ hM (by linarith) (by linarith) hq1
      (hqK.trans (mul_le_mul_of_nonneg_left (le_min hΔ₁_q hΔ₂_q) (by positivity)))
  have hα_nn := natProcessAlphaMixing_nonneg Z μ (q * B)
  linarith [rioBound_anti_left (K := K) (q := q) (by norm_num : (0 : ℝ) < 1 / 4) hΔ₁_q hα_nn,
    rioBound_anti_left (K := K) (q := q) (by norm_num : (0 : ℝ) < 1 / 4) hΔ₂_q hα_nn]

private lemma exists_deltas_for_tolerance {b_h M_h τ : ℝ}
    (hb : 0 < b_h) (hM : 0 ≤ M_h) (hτ : 0 < τ) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, δ₂ < b_h ∧ (δ₁ + M_h * δ₂) / (b_h - δ₂) ≤ τ := by
  set δ₂ : ℝ := min (b_h / 2) ((τ * b_h) / (4 * (M_h + 1)))
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hb) (by positivity)
  have hδ₂_lt : δ₂ < b_h := by linarith [min_le_left (b_h / 2) ((τ * b_h) / (4 * (M_h + 1)))]
  have hsub_ge : b_h / 2 ≤ b_h - δ₂ := by
    linarith [min_le_left (b_h / 2) ((τ * b_h) / (4 * (M_h + 1)))]
  have hMδ₂_le : M_h * δ₂ ≤ τ * b_h / 4 :=
    (mul_le_mul (by linarith : M_h ≤ M_h + 1) (min_le_right _ _) hδ₂_pos.le
      (by positivity)).trans_eq (by field_simp [show (M_h + 1) ≠ 0 by positivity])
  refine ⟨τ * b_h / 4, by positivity, δ₂, hδ₂_pos, hδ₂_lt, ?_⟩
  refine ((div_le_div_of_nonneg_right (add_le_add le_rfl hMδ₂_le) (sub_pos.mpr hδ₂_lt).le).trans
    (div_le_div_of_nonneg_left (by positivity) (half_pos hb) hsub_ge)).trans_eq ?_
  field_simp [hb.ne']; ring

/-- Polynomial $O((K B)^{-a} \log^a(K B))$ tail decay of the uniform error of the Median-of-Means
Nadaraya–Watson estimator around `nwSmoothedTarget` for fixed bandwidth `0 < h`, tolerance `0 < τ`,
and sufficiently large fixed block size `B ≥ B₀`, under polynomial strong mixing
`α^Z(k) = O(k ^ (-a))` (`1 < a`), $L^r$ response moments (`1 < r`), and at most `n_o K ≤ K / 8`
corrupted blocks. -/
theorem momNadarayaWatson_isBigO_poly
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} [NeZero d] {D : Set (Fin d → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {h K_sup L_Ker : ℝ} (hh : 0 < h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hZ_meas : ∀ t, Measurable (Z t)) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    {a r : ℝ} (ha : 1 < a) (hr : 1 < r)
    (hα : natProcessAlphaMixing Z μ =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-a))
    (hmom : Integrable (fun ω ↦ |ψ (Z 1 ω).2| ^ r) μ)
    (hb_pos : 0 < sInf (nwTargetDenom h Ker Z μ '' D)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B₀ ≥ 1, ∀ {B : ℕ}, B₀ ≤ B →
      ∀ {n_o : ℕ → ℕ} {Z_corr : ℕ → ℕ → Ω → (Fin d → ℝ) × ℝ},
        (∀ K, 1 ≤ K → IsBlockCorruptedAtMost K B (n_o K) Z (Z_corr K)) →
        (∀ K, 1 ≤ K → (n_o K : ℝ) ≤ (K : ℝ) / 8) →
        (fun K : ℕ ↦
          if hK : K = 0 then (0 : ℝ)
          else
            have : NeZero K := ⟨hK⟩
            μ.real {ω | ENNReal.ofReal τ <
              ⨆ x ∈ D, ENNReal.ofReal
                |momNadarayaWatson K B h Ker ψ (Z_corr K) x ω - nwSmoothedTarget h Ker ψ Z μ x|})
          =O[atTop]
        (fun K : ℕ ↦ ((K * B : ℕ) : ℝ) ^ (-a) * (Real.log ((K * B : ℕ) : ℝ)) ^ a) := by
  have hψ_int := integrable_of_integrable_abs_rpow
    (hψ_meas.comp (measurable_snd.comp (hZ_meas 1))).aestronglyMeasurable hr hmom
  have hsum := (summable_nat_add_iff 1).mpr (summable_natProcessAlphaMixing_of_isBigO_rpow ha hα)
  set b_h : ℝ := sInf (nwTargetDenom h Ker Z μ '' D)
  set M_h : ℝ := sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D)
  have hM_nn : 0 ≤ M_h := (abs_nonneg _).trans <| le_csSup
    (bddAbove_image_abs_nwSmoothedTarget hD_ne hh.le hKer.nonneg hKer.measurable hKer.le_sup
      (hZ_meas 1) hψ_int hb_pos) ⟨hD_ne.some, hD_ne.some_mem, rfl⟩
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hδ₂_lt, hτ_ge⟩ := exists_deltas_for_tolerance hb_pos hM_nn hτ
  obtain ⟨η₁, hη₁, M, hM, B₀, hB₀, hB_eps⟩ :=
    exists_blockSize_nwEps_le_one_eighth hD_comp hh hKer hψ_meas (hZ_meas 1) hsum hr hmom hδ₁ hδ₂
  refine ⟨B₀, hB₀, fun {B} hB {n_o Z_corr} hcorr hno ↦ ?_⟩
  have hB1 : 1 ≤ B := hB₀.trans hB; obtain ⟨hε₁, hε₂⟩ := hB_eps B hB
  have ha_pos : 0 < a := zero_lt_one.trans ha
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans
    ((rioBound_rioPolyLag_isBigO (Δ := 1 / 4) ha_pos hB1 (by norm_num) hα).const_mul_left 2)
  filter_upwards [eventually_rioPolyLag_admissible (Δ := 1 / 4) ha_pos hB1 (by norm_num),
    eventually_ge_atTop 1] with K ⟨hq1, hqK⟩ hK1
  have hK_ne : K ≠ 0 := by omega
  have : NeZero K := ⟨hK_ne⟩
  simp only [hK_ne, ↓reduceDIte, one_mul]
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (mul_nonneg zero_le_two
    (rioBound_nonneg (by norm_num) (natProcessAlphaMixing_nonneg Z μ _)))]
  exact (measureReal_mono fun _ hω ↦ (ENNReal.ofReal_le_ofReal hτ_ge).trans_lt hω).trans <|
    measureReal_momNadarayaWatson_sub_gt_le_two_rioBound_quarter hB1 hD_comp hD_ne hh hKer hψ_meas
      hψ_int hZ_meas hZ_id (hcorr K hK1) (hno K hK1) hb_pos hδ₁ hδ₂ hδ₂_lt hη₁ hM hε₁ hε₂ hq1 hqK

/-- Sub-exponential $O(\kappa^{\sqrt{K B}})$ tail decay of the uniform error of the Median-of-Means
Nadaraya–Watson estimator around `nwSmoothedTarget` for fixed bandwidth `0 < h`, tolerance `0 < τ`,
and sufficiently large fixed block size `B ≥ B₀`, under geometric strong mixing
`α^Z(k) = O(ρ ^ k)` (`ρ ∈ (0, 1)`), $L^r$ response moments (`1 < r`), and at most `n_o K ≤ K / 8`
corrupted blocks. -/
theorem momNadarayaWatson_isBigO_geom
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} [NeZero d] {D : Set (Fin d → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {h K_sup L_Ker : ℝ} (hh : 0 < h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hZ_meas : ∀ t, Measurable (Z t)) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    {ρ r : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 < r)
    (hα : natProcessAlphaMixing Z μ =O[atTop] fun k : ℕ ↦ ρ ^ k)
    (hmom : Integrable (fun ω ↦ |ψ (Z 1 ω).2| ^ r) μ)
    (hb_pos : 0 < sInf (nwTargetDenom h Ker Z μ '' D)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B₀ ≥ 1, ∀ {B : ℕ}, B₀ ≤ B →
      ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ {n_o : ℕ → ℕ} {Z_corr : ℕ → ℕ → Ω → (Fin d → ℝ) × ℝ},
          (∀ K, 1 ≤ K → IsBlockCorruptedAtMost K B (n_o K) Z (Z_corr K)) →
          (∀ K, 1 ≤ K → (n_o K : ℝ) ≤ (K : ℝ) / 8) →
          (fun K : ℕ ↦
            if hK : K = 0 then (0 : ℝ)
            else
              have : NeZero K := ⟨hK⟩
              μ.real {ω | ENNReal.ofReal τ <
                ⨆ x ∈ D, ENNReal.ofReal
                  |momNadarayaWatson K B h Ker ψ (Z_corr K) x ω -
                    nwSmoothedTarget h Ker ψ Z μ x|})
            =O[atTop]
          (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) := by
  have hψ_int := integrable_of_integrable_abs_rpow
    (hψ_meas.comp (measurable_snd.comp (hZ_meas 1))).aestronglyMeasurable hr hmom
  have hsum := (summable_nat_add_iff 1).mpr (summable_natProcessAlphaMixing_of_isBigO_geom hρ hα)
  set b_h : ℝ := sInf (nwTargetDenom h Ker Z μ '' D)
  set M_h : ℝ := sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D)
  have hM_nn : 0 ≤ M_h := (abs_nonneg _).trans <| le_csSup
    (bddAbove_image_abs_nwSmoothedTarget hD_ne hh.le hKer.nonneg hKer.measurable hKer.le_sup
      (hZ_meas 1) hψ_int hb_pos) ⟨hD_ne.some, hD_ne.some_mem, rfl⟩
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hδ₂_lt, hτ_ge⟩ := exists_deltas_for_tolerance hb_pos hM_nn hτ
  obtain ⟨η₁, hη₁, M, hM, B₀, hB₀, hB_eps⟩ :=
    exists_blockSize_nwEps_le_one_eighth hD_comp hh hKer hψ_meas (hZ_meas 1) hsum hr hmom hδ₁ hδ₂
  refine ⟨B₀, hB₀, fun {B} hB ↦ ?_⟩
  have hB1 : 1 ≤ B := hB₀.trans hB; obtain ⟨hε₁, hε₂⟩ := hB_eps B hB
  obtain ⟨κ, hκ, hbigO₀⟩ := rioBound_rioGeomLag_isBigO (Δ := 1 / 4) hB1 (by norm_num) hρ hα
  refine ⟨κ, hκ, fun {n_o Z_corr} hcorr hno ↦ ?_⟩
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hbigO₀.const_mul_left 2)
  filter_upwards [eventually_rioGeomLag_admissible (Δ := 1 / 4) hB1 (by norm_num),
    eventually_ge_atTop 1] with K ⟨hq1, hqK⟩ hK1
  have hK_ne : K ≠ 0 := by omega
  have : NeZero K := ⟨hK_ne⟩
  simp only [hK_ne, ↓reduceDIte, one_mul]
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (mul_nonneg zero_le_two
    (rioBound_nonneg (by norm_num) (natProcessAlphaMixing_nonneg Z μ _)))]
  exact (measureReal_mono fun _ hω ↦ (ENNReal.ofReal_le_ofReal hτ_ge).trans_lt hω).trans <|
    measureReal_momNadarayaWatson_sub_gt_le_two_rioBound_quarter hB1 hD_comp hD_ne hh hKer hψ_meas
      hψ_int hZ_meas hZ_id (hcorr K hK1) (hno K hK1) hb_pos hδ₁ hδ₂ hδ₂_lt hη₁ hM hε₁ hε₂ hq1 hqK

/-- Uniform lower bound on `b_h`, uniform upper bound on `M_h`, and uniform vanishing of the
smoothing bias `sSup ((fun x ↦ |m_h x - m x|) '' D)` as `h → 0⁺`, when `Ker` vanishes outside
`{‖u‖ ≤ 1}`, `D ⊆ interior D'`, `X_1` has a Lebesgue density bounded below by `c₀ > 0` on `D'`,
and the regression version `m` is bounded and uniformly continuous on `D'`. -/
theorem nwTarget_uniform_bias_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {D D' : Set (Fin d → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    (hDD' : D ⊆ interior D')
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    (hKer_supp : ∀ u, 1 < ‖u‖ → Ker u = 0)
    {ψ : ℝ → ℝ} {Z : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hZ1 : Measurable (Z 1)) (hψ_int : Integrable (fun ω ↦ ψ (Z 1 ω).2) μ)
    {p_X : (Fin d → ℝ) → ℝ} (hp_meas : AEMeasurable p_X volume) (hp_nn : ∀ u, 0 ≤ p_X u)
    (hlaw : μ.map (fun ω ↦ (Z 1 ω).1) = volume.withDensity (fun u ↦ ENNReal.ofReal (p_X u)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hp_low : ∀ u ∈ D', c₀ ≤ p_X u)
    {m : (Fin d → ℝ) → ℝ}
    (hm : IsRegressionVersion (fun ω ↦ (Z 1 ω).1) (fun ω ↦ ψ (Z 1 ω).2) μ m)
    (hm_uc : UniformContinuousOn m D') {C_m : ℝ} (hm_bd : ∀ u ∈ D', |m u| ≤ C_m) :
    (∃ h₀ > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      c₀ ≤ sInf (nwTargetDenom h Ker Z μ '' D) ∧
        sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D) ≤ C_m) ∧
      Filter.Tendsto
        (fun h : ℝ ↦ sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x - m x|) '' D))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨r₀, hr₀_pos, hthick⟩ := hD_comp.exists_thickening_subset_open isOpen_interior hDD'
  let h₀ : ℝ := r₀ / 2; have hh₀_pos : 0 < h₀ := half_pos hr₀_pos
  have hmem_D' : ∀ {x u : Fin d → ℝ} {h : ℝ}, x ∈ D → h ∈ Set.Ioc (0 : ℝ) h₀ →
      ‖u - x‖ ≤ h → u ∈ D' := fun hxD ⟨_, hh_le⟩ hnorm ↦ interior_subset <| hthick <|
    Metric.mem_thickening_iff.mpr
      ⟨_, hxD, by rw [dist_eq_norm]; exact hnorm.trans_lt (hh_le.trans_lt (half_lt_self hr₀_pos))⟩
  have hf_ge_c₀ : ∀ {h : ℝ}, h ∈ Set.Ioc (0 : ℝ) h₀ → ∀ x ∈ D,
      c₀ ≤ nwTargetDenom h Ker Z μ x := by
    intro h hh_mem x hxD; have hh_pos : 0 < h := hh_mem.1
    have hX₁ : Measurable (fun ω ↦ (Z 1 ω).1) := measurable_fst.comp hZ1
    have hg_meas : Measurable (fun u ↦ rescaledKernel Ker h (x - u)) :=
      (measurable_rescaledKernel hKer.measurable h).comp (measurable_const.sub measurable_id)
    have hmap_eq : nwTargetDenom h Ker Z μ x = ∫ u, Ker u * p_X (x - h • u) := by
      rw [nwTargetDenom_apply,
        ← integral_map hX₁.aemeasurable hg_meas.aestronglyMeasurable, hlaw,
        TauCeti.Probability.integral_withDensity_ofReal hp_meas (ae_of_all _ hp_nn),
        show (fun u ↦ p_X u • rescaledKernel Ker h (x - u)) =
          fun u ↦ rescaledKernel Ker h (x - u) * p_X u from funext fun _ ↦ mul_comm _ _,
        integral_rescaledKernel_sub_mul Ker p_X hh_pos x]
    rw [hmap_eq]
    have hp_int : Integrable p_X volume := by
      have : IsFiniteMeasure (μ.map (fun ω ↦ (Z 1 ω).1)) :=
        Measure.isFiniteMeasure_map μ (fun ω ↦ (Z 1 ω).1)
      exact TauCeti.Probability.integrable_of_eq_withDensity hlaw hp_meas (ae_of_all _ hp_nn)
    have hprod_int : Integrable (fun u ↦ Ker u * p_X (x - h • u)) volume := by
      refine ((hp_int.comp_sub_left x).comp_smul hh_pos.ne' |>.const_mul (max 0 K_sup)).mono'
        (hKer.measurable.aestronglyMeasurable.mul
          (hp_meas.comp_quasiMeasurePreserving
            ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.comp
              (Measure.quasiMeasurePreserving_smul volume hh_pos.ne'))).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKer.nonneg u), abs_of_nonneg (hp_nn _)]
      exact mul_le_mul_of_nonneg_right ((hKer.le_sup u).trans (le_max_right 0 K_sup)) (hp_nn _)
    have hpt_ge : ∀ u : Fin d → ℝ, c₀ * Ker u ≤ Ker u * p_X (x - h • u) := fun u ↦ by
      by_cases hu : ‖u‖ ≤ 1
      · have hnorm_sub : ‖(x - h • u) - x‖ ≤ h := by
          rw [show (x - h • u) - x = -(h • u) by abel, norm_neg, norm_smul,
            Real.norm_of_nonneg hh_pos.le]
          exact mul_le_of_le_one_right hh_pos.le hu
        have hc_le := hp_low _ (hmem_D' hxD hh_mem hnorm_sub)
        linarith [mul_le_mul_of_nonneg_left hc_le (hKer.nonneg u)]
      · rw [hKer_supp u (not_le.mp hu), mul_zero, zero_mul]
    calc
      c₀ = ∫ u, c₀ * Ker u := by rw [integral_const_mul, hKer.integral_eq_one, mul_one]
      _ ≤ ∫ u, Ker u * p_X (x - h • u) :=
          integral_mono (hKer.integrable.const_mul c₀) hprod_int hpt_ge
  have hCm_bound : ∀ {h : ℝ}, h ∈ Set.Ioc (0 : ℝ) h₀ → ∀ x ∈ D,
      |nwSmoothedTarget h Ker ψ Z μ x| ≤ C_m := by
    intro h hh_mem x hxD; have hh_pos : 0 < h := hh_mem.1
    have hf_pos : 0 < nwTargetDenom h Ker Z μ x := hc₀.trans_le (hf_ge_c₀ hh_mem x hxD)
    obtain ⟨hmw_int, hnum_eq⟩ := nwTargetNum_eq_integral_regression hh_pos.le hKer.nonneg
      hKer.measurable hKer.le_sup hZ1 hψ_int hm x
    let w (ω : Ω) : ℝ := rescaledKernel Ker h (x - (Z 1 ω).1)
    have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ rescaledKernel_nonneg hKer.nonneg hh_pos.le _
    have hw_int : Integrable w μ := Integrable.of_bound
      ((measurable_rescaledKernel hKer.measurable h).comp
        (measurable_const.sub (measurable_fst.comp hZ1))).aestronglyMeasurable
      ((h ^ d)⁻¹ * K_sup) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hw_nn ω)]; exact rescaledKernel_le hKer.le_sup hh_pos.le _)
    have hpt : ∀ ω, |m ((Z 1 ω).1) * w ω| ≤ C_m * w ω := fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (hw_nn ω)]
      by_cases hle : ‖(Z 1 ω).1 - x‖ ≤ h
      · exact mul_le_mul_of_nonneg_right (hm_bd _ (hmem_D' hxD hh_mem hle)) (hw_nn ω)
      · have hw0 : w ω = 0 := by
          dsimp only [w]; rw [rescaledKernel_apply, hKer_supp (h⁻¹ • (x - (Z 1 ω).1)), mul_zero]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), norm_sub_rev]
          exact (one_lt_inv_mul₀ hh_pos).mpr (not_le.mp hle)
        rw [hw0, mul_zero, mul_zero]
    rw [nwSmoothedTarget_apply, abs_div, abs_of_pos hf_pos, div_le_iff₀ hf_pos,
      hnum_eq, nwTargetDenom_apply]
    have hnorm := norm_integral_le_integral_norm (μ := μ) (fun ω ↦ m ((Z 1 ω).1) * w ω)
    simp only [Real.norm_eq_abs] at hnorm
    exact (hnorm.trans (integral_mono hmw_int.abs (hw_int.const_mul C_m) hpt)).trans_eq
      (integral_const_mul _ _)
  refine ⟨⟨h₀, hh₀_pos, fun h hh_mem ↦
    ⟨le_csInf (hD_ne.image _) (by rintro _ ⟨x, hxD, rfl⟩; exact hf_ge_c₀ hh_mem x hxD),
      csSup_le (hD_ne.image _) (by rintro _ ⟨x, hxD, rfl⟩; exact hCm_bound hh_mem x hxD)⟩⟩, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hm_uc
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := hm_uc (ε / 2) (half_pos hε)
  have hmem_nhds : Set.Iio (min h₀ (δ_uc / 2)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hh₀_pos (half_pos hδ_uc_pos)))
  filter_upwards [hmem_nhds, self_mem_nhdsWithin] with h hh_lt hh_pos
  have hh_Ioc : h ∈ Set.Ioc (0 : ℝ) h₀ := ⟨hh_pos, hh_lt.le.trans (min_le_left _ _)⟩
  have hh_δ : h < δ_uc := hh_lt.trans_le ((min_le_right _ _).trans (half_le_self hδ_uc_pos.le))
  have hbias_x : ∀ x ∈ D, |nwSmoothedTarget h Ker ψ Z μ x - m x| ≤ ε / 2 := fun x hxD ↦
    abs_nwSmoothedTarget_sub_le hKer_supp hKer.nonneg hKer.measurable hKer.le_sup hh_pos hZ1
      hψ_int (hc₀.trans_le (hf_ge_c₀ hh_Ioc x hxD)) hm fun u hu ↦
        (Real.dist_eq (m u) (m x) ▸ huc u (hmem_D' hxD hh_Ioc hu) x (interior_subset (hDD' hxD))
          (by rw [dist_eq_norm]; exact hu.trans_lt hh_δ)).le
  have hsup_nn : 0 ≤ sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x - m x|) '' D) :=
    (abs_nonneg _).trans <| le_csSup ⟨ε / 2, by rintro _ ⟨x, hxD, rfl⟩; exact hbias_x x hxD⟩
      ⟨hD_ne.some, hD_ne.some_mem, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact (csSup_le (hD_ne.image _) (by rintro _ ⟨x, hxD, rfl⟩; exact hbias_x x hxD)).trans_lt
    (half_lt_self hε)

/-- Uniform convergence in outer probability of the Median-of-Means Nadaraya–Watson estimator to
the true regression function `m` on `D` along deterministic schedules `h_seq → 0⁺` and
`B_seq, K_seq → ∞` uniformly over adversarial corruption sequences with `n_o n ≤ K_seq n / 8`. -/
theorem exists_seq_tendsto_momNadarayaWatson_uniform_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} [NeZero d] {D D' : Set (Fin d → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    (hDD' : D ⊆ interior D')
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker : ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    (hKer_supp : ∀ u, 1 < ‖u‖ → Ker u = 0)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {Z : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hZ_meas : ∀ t, Measurable (Z t)) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing Z μ (k + 1)))
    {r : ℝ} (hr : 1 < r) (hmom : Integrable (fun ω ↦ |ψ (Z 1 ω).2| ^ r) μ)
    {p_X : (Fin d → ℝ) → ℝ} (hp_meas : AEMeasurable p_X volume) (hp_nn : ∀ u, 0 ≤ p_X u)
    (hlaw : μ.map (fun ω ↦ (Z 1 ω).1) = volume.withDensity (fun u ↦ ENNReal.ofReal (p_X u)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hp_low : ∀ u ∈ D', c₀ ≤ p_X u)
    {m : (Fin d → ℝ) → ℝ}
    (hm : IsRegressionVersion (fun ω ↦ (Z 1 ω).1) (fun ω ↦ ψ (Z 1 ω).2) μ m)
    (hm_uc : UniformContinuousOn m D') {C_m : ℝ} (hm_bd : ∀ u ∈ D', |m u| ≤ C_m) :
    ∃ (h_seq : ℕ → ℝ) (B_seq K_seq : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K_seq n),
      (∀ n, 0 < h_seq n) ∧ Filter.Tendsto h_seq Filter.atTop (nhds 0) ∧
      (∀ n, 1 ≤ B_seq n) ∧ Filter.Tendsto B_seq Filter.atTop Filter.atTop ∧
      Filter.Tendsto K_seq Filter.atTop Filter.atTop ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ {n_o : ℕ → ℕ} {Z_corr : ℕ → ℕ → Ω → (Fin d → ℝ) × ℝ},
          (∀ n, IsBlockCorruptedAtMost (K_seq n) (B_seq n) (n_o n) Z (Z_corr n)) →
          (∀ n, (n_o n : ℝ) ≤ (K_seq n : ℝ) / 8) →
          Filter.Tendsto
            (fun n ↦
              have : NeZero (K_seq n) := ⟨by have := hK1 n; omega⟩
              μ.real {ω | ENNReal.ofReal ε <
                ⨆ x ∈ D, ENNReal.ofReal
                  |momNadarayaWatson (K_seq n) (B_seq n) (h_seq n) Ker ψ (Z_corr n) x ω - m x|})
            Filter.atTop (nhds 0) := by
  have hψ_int := integrable_of_integrable_abs_rpow
    (hψ_meas.comp (measurable_snd.comp (hZ_meas 1))).aestronglyMeasurable hr hmom
  obtain ⟨⟨h₀, hh₀_pos, htarget_unif⟩, hbias_tendsto⟩ :=
    nwTarget_uniform_bias_bounds hD_comp hD_ne hDD' hKer hKer_supp (hZ_meas 1) hψ_int
      hp_meas hp_nn hlaw hc₀ hp_low hm hm_uc hm_bd
  let h_seq : ℕ → ℝ := fun n ↦ h₀ / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h_seq n := fun _ ↦ div_pos hh₀_pos (by positivity)
  have hh_Ioc : ∀ n, h_seq n ∈ Set.Ioc (0 : ℝ) h₀ := fun n ↦
    ⟨hh_pos n, div_le_self hh₀_pos.le (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)⟩
  have hh_lim : Tendsto h_seq atTop (nhds 0) := by
    simpa [h_seq, div_eq_mul_inv, mul_comm] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h₀
  let τ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hτ_pos : ∀ n, 0 < τ_seq n := fun _ ↦ by dsimp [τ_seq]; positivity
  have hstep_n : ∀ n : ℕ, ∃ B_n ≥ n + 1,
      ∃ δ₁ > 0, ∃ δ₂ > 0, δ₂ < sInf (nwTargetDenom (h_seq n) Ker Z μ '' D) ∧
        (δ₁ + sSup ((fun x ↦ |nwSmoothedTarget (h_seq n) Ker ψ Z μ x|) '' D) * δ₂) /
            (sInf (nwTargetDenom (h_seq n) Ker Z μ '' D) - δ₂) ≤ τ_seq n ∧
        ∃ η₁ > 0, ∃ M ≥ 0,
          nwEps1 B_n D (h_seq n) K_sup L_Ker ψ Z μ δ₁ η₁ M ≤ 1 / 8 ∧
            nwEps2 B_n D (h_seq n) K_sup L_Ker Z μ δ₂ ≤ 1 / 8 := fun n ↦ by
    obtain ⟨hbh_ge, _⟩ := htarget_unif (h_seq n) (hh_Ioc n)
    have hbh_pos : 0 < sInf (nwTargetDenom (h_seq n) Ker Z μ '' D) := hc₀.trans_le hbh_ge
    have hMh_nn : 0 ≤ sSup ((fun x ↦ |nwSmoothedTarget (h_seq n) Ker ψ Z μ x|) '' D) :=
      (abs_nonneg _).trans <| le_csSup (bddAbove_image_abs_nwSmoothedTarget hD_ne (hh_pos n).le
        hKer.nonneg hKer.measurable hKer.le_sup (hZ_meas 1) hψ_int hbh_pos)
        ⟨hD_ne.some, hD_ne.some_mem, rfl⟩
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hδ₂_lt, htol⟩ :=
      exists_deltas_for_tolerance hbh_pos hMh_nn (hτ_pos n)
    obtain ⟨η₁, hη₁, M, hM, B₀, _, hBeps⟩ := exists_blockSize_nwEps_le_one_eighth hD_comp
      (hh_pos n) hKer hψ_meas (hZ_meas 1) hsum hr hmom hδ₁ hδ₂
    exact ⟨max (n + 1) B₀, le_max_left _ _, δ₁, hδ₁, δ₂, hδ₂, hδ₂_lt, htol, η₁, hη₁, M, hM,
      hBeps (max (n + 1) B₀) (le_max_right _ _)⟩
  choose B_seq hB_ge δ₁_seq hδ₁_pos δ₂_seq hδ₂_pos hδ₂_lt htol_le η₁_seq hη₁_pos
    M_seq hM_nn hε₁_le hε₂_le using hstep_n
  let q_seq : ℕ → ℕ := fun n ↦ n + 2
  let K_seq : ℕ → ℕ := fun n ↦ 28 * (n + 2) ^ 2
  have hB1 : ∀ n, 1 ≤ B_seq n := fun n ↦ (by omega : 1 ≤ n + 1).trans (hB_ge n)
  have hB_top : Tendsto B_seq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hB_ge n)) tendsto_id
  have hK1 : ∀ n, 1 ≤ K_seq n := fun n ↦ by dsimp [K_seq]; exact Nat.succ_le_of_lt (by positivity)
  have hK_top : Tendsto K_seq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [K_seq]; nlinarith) tendsto_id
  refine ⟨h_seq, B_seq, K_seq, hK1, hh_pos, hh_lim, hB1, hB_top, hK_top, ?_⟩
  intro ε hε n_o Z_corr hcorr hno
  have hKq_top : Tendsto (fun n ↦ (K_seq n : ℝ) / (q_seq n : ℝ)) atTop atTop := by
    rw [show (fun n : ℕ ↦ (K_seq n : ℝ) / (q_seq n : ℝ)) = fun n : ℕ ↦ 28 * ((n : ℝ) + 2) by
      ext n; dsimp [K_seq, q_seq]; have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hpos]]
    exact Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrio_zero : Tendsto (fun n ↦ 2 * rioBound (K_seq n) (q_seq n) (1 / 4)
      (natProcessAlphaMixing Z μ (q_seq n * B_seq n))) atTop (nhds 0) := by
    simpa using (tendsto_rioBound_atTop_zero (by norm_num : (0 : ℝ) < 1 / 4)
      (((summable_nat_add_iff 1).mp hsum).tendsto_atTop_zero) hKq_top
      (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left (B_seq n) (by dsimp [q_seq]; omega))
        hB_top)).const_mul 2
  have hbias_seq :=
    hbias_tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Eventually.of_forall hh_pos⟩)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrio_zero
  filter_upwards [hbias_seq.eventually (gt_mem_nhds (half_pos hε)),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with
    n hbias_lt hτ_lt
  have : NeZero (K_seq n) := ⟨by have := hK1 n; omega⟩
  obtain ⟨hbh_ge, hMh_le⟩ := htarget_unif (h_seq n) (hh_Ioc n)
  have hbh_pos : 0 < sInf (nwTargetDenom (h_seq n) Ker Z μ '' D) := hc₀.trans_le hbh_ge
  have hbias_x : ∀ x ∈ D, |nwSmoothedTarget (h_seq n) Ker ψ Z μ x - m x| ≤ ε / 2 := fun x hxD ↦ by
    have hbdd_b : BddAbove ((fun x ↦ |nwSmoothedTarget (h_seq n) Ker ψ Z μ x - m x|) '' D) := by
      refine ⟨C_m + C_m, ?_⟩; rintro _ ⟨y, hyD, rfl⟩
      have h1 : |nwSmoothedTarget (h_seq n) Ker ψ Z μ y| ≤ C_m :=
        (le_csSup (bddAbove_image_abs_nwSmoothedTarget hD_ne (hh_pos n).le hKer.nonneg
          hKer.measurable hKer.le_sup (hZ_meas 1) hψ_int hbh_pos) ⟨y, hyD, rfl⟩).trans hMh_le
      exact (abs_sub _ _).trans (add_le_add h1 (hm_bd y (interior_subset (hDD' hyD))))
    exact (le_csSup hbdd_b ⟨x, hxD, rfl⟩).trans hbias_lt.le
  have hincl : {ω | ENNReal.ofReal ε < ⨆ x ∈ D, ENNReal.ofReal
          |momNadarayaWatson (K_seq n) (B_seq n) (h_seq n) Ker ψ (Z_corr n) x ω - m x|} ⊆
      {ω | ENNReal.ofReal ((δ₁_seq n +
            sSup ((fun x ↦ |nwSmoothedTarget (h_seq n) Ker ψ Z μ x|) '' D) * δ₂_seq n) /
          (sInf (nwTargetDenom (h_seq n) Ker Z μ '' D) - δ₂_seq n)) <
        ⨆ x ∈ D, ENNReal.ofReal
          |momNadarayaWatson (K_seq n) (B_seq n) (h_seq n) Ker ψ (Z_corr n) x ω -
            nwSmoothedTarget (h_seq n) Ker ψ Z μ x|} := by
    intro ω hω; by_contra hnot; rw [Set.mem_ofPred_eq, not_lt] at hnot
    refine (iSup₂_le fun x hxD ↦ ENNReal.ofReal_le_ofReal ?_).not_gt hω
    have h1_real : |momNadarayaWatson (K_seq n) (B_seq n) (h_seq n) Ker ψ (Z_corr n) x ω -
        nwSmoothedTarget (h_seq n) Ker ψ Z μ x| ≤ τ_seq n :=
      (ENNReal.ofReal_le_ofReal_iff (hτ_pos n).le).mp
        ((le_iSup₂_of_le x hxD le_rfl).trans (hnot.trans (ENNReal.ofReal_le_ofReal (htol_le n))))
    linarith [abs_sub_le (momNadarayaWatson (K_seq n) (B_seq n) (h_seq n) Ker ψ (Z_corr n) x ω)
      (nwSmoothedTarget (h_seq n) Ker ψ Z μ x) (m x), h1_real, hbias_x x hxD, hτ_lt]
  exact (measureReal_mono hincl).trans <|
    measureReal_momNadarayaWatson_sub_gt_le_two_rioBound_quarter (hB1 n) hD_comp hD_ne
      (hh_pos n) hKer hψ_meas hψ_int hZ_meas hZ_id (hcorr n) (hno n) hbh_pos
      (hδ₁_pos n) (hδ₂_pos n) (hδ₂_lt n) (hη₁_pos n) (hM_nn n) (hε₁_le n) (hε₂_le n)
      (by dsimp [q_seq]; omega) (by dsimp [q_seq, K_seq]; push_cast; nlinarith)

end RatesAndConsistency

end Papers.arxiv_2610_15974
