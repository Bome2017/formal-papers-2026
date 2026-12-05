module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.Duplication
public import Papers.arxiv_2604_10771.DaugavetDuality

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Constant Subspaces of $L^1([0, 1])$ and $M([0, 1])$

Formalizes the partition operators, piecewise-constant copies $\\mathscr{V}$ (Definition 4.1),
subdivision compatibility with coordinate duplication, and density of $\\bigcup_{m > 0} Z_{N,m}$
in $L^1([0, 1])$ (Lemma 4.3, `\\label{lem:ZNm-dense}`) from Section 4 (`\\label{sec:transfer}`,
lines 507–605 of `main.tex`) of Kania and Lewicki
(`arXiv:2604.10771`).

## Main declarations

- `Papers.arxiv_2604_10771.partitionInterval`,
  `Papers.arxiv_2604_10771.partitionIndicatorLp`: equal-length partition $I_1, \\dots, I_N$ of
  `unitInterval` and normalized indicators $\nu_j = N \chi_{I_j}$.
- `Papers.arxiv_2604_10771.piecewiseEmbedLp`,
  `Papers.arxiv_2604_10771.piecewiseSubspaceLp`,
  `Papers.arxiv_2604_10771.piecewiseSubspaceLpEquiv`,
  `Papers.arxiv_2604_10771.avgProjLp`,
  `Papers.arxiv_2604_10771.measProjLp`: linear isometry
  $J_N : \ell_1^N(\mathbb{K}) \to Z_N$ and contractive projections $A_N, R_N$.
- `Papers.arxiv_2604_10771.piecewiseCopyLp`,
  `Papers.arxiv_2604_10771.piecewiseCopyMeas`,
  `Papers.arxiv_2604_10771.piecewiseCopyDual`: piecewise-constant copies $\mathscr{V}$
  (Definition 4.1).
- `Papers.arxiv_2604_10771.piecewiseEmbedLp_duplicationIsometry`,
  `Papers.arxiv_2604_10771.piecewiseCopyLp_duplicatedSubspace`,
  `Papers.arxiv_2604_10771.dense_iUnion_piecewiseSubspaceLp`: subdivision compatibility and Lemma
  4.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Filter Function MeasureTheory Module NormedSpace PaperLib Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Equal partition of `unitInterval` and normalized indicator functions -/

section Partition

/-- The `j`-th cell of the equal partition of `unitInterval` into `N` subintervals:
`[j/N, (j+1)/N)` for `j + 1 < N` and `[j/N, 1]` for `j + 1 = N`. -/
noncomputable def partitionInterval (N : ℕ) (j : Fin N) : Set unitInterval :=
  if j.1 + 1 < N then
    Subtype.val ⁻¹' Set.Ico ((j.1 : ℝ) / N) ((j.1 + 1 : ℝ) / N)
  else
    Subtype.val ⁻¹' Set.Icc ((j.1 : ℝ) / N) 1

/-- Definitional unfolding of `partitionInterval`. -/
theorem partitionInterval_def (N : ℕ) (j : Fin N) :
    partitionInterval N j =
      if j.1 + 1 < N then
        Subtype.val ⁻¹' Set.Ico ((j.1 : ℝ) / N) ((j.1 + 1 : ℝ) / N)
      else
        Subtype.val ⁻¹' Set.Icc ((j.1 : ℝ) / N) 1 :=
  (rfl)

/-- Every cell `partitionInterval N j` is Borel measurable in `unitInterval`. -/
theorem measurableSet_partitionInterval (N : ℕ) (j : Fin N) :
    MeasurableSet (partitionInterval N j) := by
  unfold partitionInterval; split_ifs
  · exact measurableSet_Ico.preimage continuous_subtype_val.measurable
  · exact measurableSet_Icc.preimage continuous_subtype_val.measurable

/-- Lower endpoint bound for points in `partitionInterval N j`. -/
theorem partitionInterval_lower_le {N : ℕ} {j : Fin N} {t : unitInterval}
    (ht : t ∈ partitionInterval N j) : (j.1 : ℝ) / N ≤ (t : ℝ) := by
  unfold partitionInterval at ht; split_ifs at ht <;> exact ht.1

/-- Upper endpoint bound for points in `partitionInterval N j`. -/
theorem partitionInterval_upper_le {N : ℕ} (hN : 0 < N) {j : Fin N} {t : unitInterval}
    (ht : t ∈ partitionInterval N j) : (t : ℝ) ≤ ((j.1 : ℝ) + 1) / N := by
  unfold partitionInterval at ht; split_ifs at ht with hlt
  · exact ht.2.le
  · have heq : ((j.1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : j.1 + 1 = N)
    push_cast at heq
    rw [heq, div_self (Nat.cast_ne_zero.mpr hN.ne')]; exact ht.2

/-- The half-open cell `[(j/N), (j+1)/N)` inside `unitInterval` is contained in
`partitionInterval N j`. -/
theorem Ico_subset_partitionInterval {N : ℕ} (hN : 0 < N) (j : Fin N) :
    Subtype.val ⁻¹' Set.Ico ((j.1 : ℝ) / N) (((j.1 : ℝ) + 1) / N) ⊆ partitionInterval N j := by
  intro t ht; unfold partitionInterval; split_ifs with hlt
  · exact ht
  · have heq : ((j.1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : j.1 + 1 = N)
    have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN.ne')
    push_cast at heq
    exact ⟨ht.1, ht.2.le.trans_eq (heq.symm ▸ hdiv)⟩

/-- The partition cells `partitionInterval N j` (`j : Fin N`) are pairwise disjoint. -/
theorem pairwise_disjoint_partitionInterval (N : ℕ) :
    Pairwise (Disjoint on partitionInterval N) := by
  have hlt_disj : ∀ {i j : Fin N}, i.1 < j.1 →
      Disjoint (partitionInterval N i) (partitionInterval N j) := by
    intro i j hij; rw [Set.disjoint_left]; intro t hti htj
    have hilt : i.1 + 1 < N := by omega
    have hti' : (t : ℝ) < ((i.1 : ℝ) + 1) / N := by
      unfold partitionInterval at hti; split_ifs at hti; exact hti.2
    have htj' := partitionInterval_lower_le htj
    have hle : ((i.1 : ℝ) + 1) / N ≤ (j.1 : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i.1 + 1 ≤ j.1)) (Nat.cast_nonneg N)
    linarith
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with h1 | h2 | h3
  · exact hlt_disj h1
  · exact absurd (Fin.ext h2) hij
  · exact (hlt_disj h3).symm

/-- The partition cells `partitionInterval N j` (`j : Fin N`) cover `unitInterval`. -/
theorem iUnion_partitionInterval {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, partitionInterval N j) = Set.univ := by
  ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases ht1 : (t : ℝ) = 1
  · let jlast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hjlast_not : ¬ (jlast.1 + 1 < N) := by dsimp [jlast]; omega
    refine ⟨jlast, ?_⟩; unfold partitionInterval; split_ifs
    have hle_last : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    rw [Set.mem_preimage, Set.mem_Icc, ht1]
    exact ⟨div_le_one_of_le₀ hle_last (Nat.cast_nonneg N), le_rfl⟩
  · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let k : ℕ := ⌊(t : ℝ) * (N : ℝ)⌋₊
    have hk_lt : k < N := (Nat.floor_lt (mul_nonneg t.2.1 hN_pos.le)).mpr (by nlinarith)
    refine ⟨⟨k, hk_lt⟩, Ico_subset_partitionInterval hN ⟨k, hk_lt⟩ ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ hN_pos]; exact Nat.floor_le (mul_nonneg t.2.1 hN_pos.le)
    · rw [lt_div_iff₀ hN_pos]; exact Nat.lt_floor_add_one _

private lemma image_val_preimage_of_subset {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) :
    Subtype.val '' (Subtype.val ⁻¹' S : Set unitInterval) = S := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hS hx, hx⟩⟩

private lemma image_val_partitionInterval {N : ℕ} (j : Fin N) :
    Subtype.val '' partitionInterval N j =
      if j.1 + 1 < N then Set.Ico ((j.1 : ℝ) / N) ((j.1 + 1 : ℝ) / N)
      else Set.Icc ((j.1 : ℝ) / N) 1 := by
  unfold partitionInterval; split_ifs with hlt
  · exact image_val_preimage_of_subset fun x hx ↦
      ⟨(div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hx.1,
        hx.2.le.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : j.1 + 1 ≤ N))
          (Nat.cast_nonneg _))⟩
  · exact image_val_preimage_of_subset fun x hx ↦
      ⟨(div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hx.1, hx.2⟩

/-- The Lebesgue measure of `partitionInterval N j` is `ENNReal.ofReal (1 / N)`. -/
theorem volume_partitionInterval {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (volume : Measure unitInterval) (partitionInterval N j) = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  change (Measure.comap (Subtype.val : unitInterval → ℝ) volume) (partitionInterval N j) = _
  rw [hemb.comap_apply, image_val_partitionInterval j]; split_ifs with hlt
  · rw [Real.volume_Ico]; congr 1; ring
  · rw [Real.volume_Icc]
    have heq : ((j.1 : ℝ) + 1) = (N : ℝ) := by exact_mod_cast (by omega : j.1 + 1 = N)
    congr 1; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]; linarith

/-- The real Lebesgue measure of `partitionInterval N j` is `1 / N`. -/
theorem volume_real_partitionInterval {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (volume : Measure unitInterval).real (partitionInterval N j) = 1 / (N : ℝ) := by
  rw [measureReal_def, volume_partitionInterval hN j, ENNReal.toReal_ofReal (by positivity)]

/-- Every point `t : unitInterval` lies in at least one cell `partitionInterval N j`. -/
theorem exists_mem_partitionInterval {N : ℕ} (hN : 0 < N) (t : unitInterval) :
    ∃ j : Fin N, t ∈ partitionInterval N j :=
  Set.mem_iUnion.mp ((iUnion_partitionInterval hN).symm ▸ Set.mem_univ t)

/-- Lebesgue measure of the preimage of `[p, q] ⊆ [0, 1]` in `unitInterval`. -/
theorem volume_preimage_Icc {p q : ℝ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1) :
    (volume : Measure unitInterval) (Subtype.val ⁻¹' Set.Icc p q) = ENNReal.ofReal (q - p) := by
  have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  change (Measure.comap (Subtype.val : unitInterval → ℝ) volume) (Subtype.val ⁻¹' Set.Icc p q) = _
  rw [hemb.comap_apply, image_val_preimage_of_subset (Set.Icc_subset_Icc hp0 hq1),
    Real.volume_Icc]

/-- Real Lebesgue measure of the preimage of `[p, q] ⊆ [0, 1]` in `unitInterval`. -/
private lemma volume_real_preimage_Icc {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (volume : Measure unitInterval).real (Subtype.val ⁻¹' Set.Icc p q) = q - p := by
  rw [measureReal_def, volume_preimage_Icc hp0 hq1, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)]

/-- Normalized indicator `ν_j = N • χ_{I_j}` in `Lp 𝕜 1 (volume : Measure unitInterval)`. -/
noncomputable def partitionIndicatorLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (j : Fin N) :
    Lp 𝕜 1 (volume : Measure unitInterval) :=
  indicatorConstLp 1 (measurableSet_partitionInterval N j) (measure_ne_top volume _) (N : 𝕜)

/-- Defining formula for `partitionIndicatorLp`. -/
theorem partitionIndicatorLp_def (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (j : Fin N) :
    partitionIndicatorLp 𝕜 N j =
      indicatorConstLp 1 (measurableSet_partitionInterval N j) (measure_ne_top volume _) (N : 𝕜) :=
  (rfl)

private lemma partitionIndicatorLp_coeFn (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (j : Fin N) :
    (partitionIndicatorLp 𝕜 N j : unitInterval → 𝕜) =ᵐ[volume]
      (partitionInterval N j).indicator (fun _ ↦ (N : 𝕜)) :=
  indicatorConstLp_coeFn

/-- Each normalized indicator `ν_j` has `L^1` norm `1`. -/
@[simp]
theorem norm_partitionIndicatorLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) (j : Fin N) :
    ‖partitionIndicatorLp 𝕜 N j‖ = 1 := by
  rw [partitionIndicatorLp_def, norm_indicatorConstLp (p := 1) one_ne_zero ENNReal.one_ne_top,
    volume_real_partitionInterval hN j, RCLike.norm_natCast]
  simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Integration of `ν_j` over `partitionInterval N i` yields the Kronecker delta `δ_{i,j}`. -/
theorem setIntegral_partitionIndicatorLp_partitionInterval (𝕜 : Type*) [RCLike 𝕜] (N : ℕ)
    (i j : Fin N) :
    ∫ t in partitionInterval N i, (partitionIndicatorLp 𝕜 N j : unitInterval → 𝕜) t ∂volume =
      if i = j then 1 else 0 := by
  have hN : 0 < N := Fin.pos i
  have hae : (fun t : unitInterval ↦ (partitionIndicatorLp 𝕜 N j : unitInterval → 𝕜) t)
      =ᵐ[volume.restrict (partitionInterval N i)]
        (partitionInterval N j).indicator (fun _ ↦ (N : 𝕜)) :=
    ae_restrict_of_ae (partitionIndicatorLp_coeFn 𝕜 N j)
  rw [integral_congr_ae hae, integral_indicator (measurableSet_partitionInterval N j),
    Measure.restrict_restrict (measurableSet_partitionInterval N j), setIntegral_const,
    RCLike.real_smul_eq_coe_mul]
  by_cases hij : i = j
  · subst hij
    rw [Set.inter_self, volume_real_partitionInterval hN i, one_div, RCLike.ofReal_inv,
      RCLike.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
    simp
  · rw [(pairwise_disjoint_partitionInterval N (Ne.symm hij)).inter_eq,
      measureReal_empty, RCLike.ofReal_zero, zero_mul]; simp [hij]

/-- The integral of `ν_j` over `unitInterval` equals `1`. -/
@[simp]
theorem integral_partitionIndicatorLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) (j : Fin N) :
    ∫ t : unitInterval, (partitionIndicatorLp 𝕜 N j : unitInterval → 𝕜) t ∂volume = 1 := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin N)), partitionInterval N i) = Set.univ := by
    simpa [Finset.mem_univ] using iUnion_partitionInterval hN
  rw [← setIntegral_univ, ← huniv,
    integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_partitionInterval N i)
      (fun i _ j' _ hij ↦ pairwise_disjoint_partitionInterval N hij)
      (fun i _ ↦ (L1.integrable_coeFn (partitionIndicatorLp 𝕜 N j)).integrableOn)]
  simp [setIntegral_partitionIndicatorLp_partitionInterval]

end Partition

/-! ### Linear isometry `J_N` and contractive projections `A_N`, `R_N` -/

section PiecewiseOperators

private lemma finsetSum_smul_partitionIndicatorLp_coeFn (𝕜 : Type*) [RCLike 𝕜] (N : ℕ)
    (a : Fin N → 𝕜) :
    ((∑ j : Fin N, a j • partitionIndicatorLp 𝕜 N j :
        Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) =ᵐ[volume]
      fun t : unitInterval ↦
        ∑ j : Fin N, (partitionInterval N j).indicator (fun _ ↦ a j * (N : 𝕜)) t := by
  have hsum_ae :
      ((∑ j : Fin N, a j • partitionIndicatorLp 𝕜 N j :
          Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) =ᵐ[volume]
        fun t : unitInterval ↦
          ∑ j : Fin N, ((a j • partitionIndicatorLp 𝕜 N j :
            Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) t := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero 𝕜 1 (volume : Measure unitInterval)] with t ht; exact ht
    | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      filter_upwards [Lp.coeFn_add (a b • partitionIndicatorLp 𝕜 N b)
        (∑ j ∈ s, a j • partitionIndicatorLp 𝕜 N j), ih] with t hadd hih
      rw [hadd, Pi.add_apply, hih]
  filter_upwards [hsum_ae,
    ae_all_iff.mpr fun j : Fin N ↦ Lp.coeFn_smul (a j) (partitionIndicatorLp 𝕜 N j),
    ae_all_iff.mpr (partitionIndicatorLp_coeFn 𝕜 N)] with t h1 h2 h3
  rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h2 j, Pi.smul_apply, h3 j]; by_cases ht : t ∈ partitionInterval N j <;> simp [ht, smul_eq_mul]

/-- The canonical linear isometric embedding `J_N : ℓ_1^N(𝕜) →ₗᵢ[𝕜] L^1([0, 1], 𝕜)` mapping
`x ↦ ∑ j : Fin N, x_j • ν_j`. -/
noncomputable def piecewiseEmbedLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    PiLp 1 (fun _ : Fin N ↦ 𝕜) →ₗᵢ[𝕜] Lp 𝕜 1 (volume : Measure unitInterval) where
  toFun x := ∑ j : Fin N, x.ofLp j • partitionIndicatorLp 𝕜 N j
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
  norm_map' x := by
    change ‖∑ j : Fin N, x.ofLp j • partitionIndicatorLp 𝕜 N j‖ = ‖x‖
    rw [L1.norm_eq_integral_norm, PiLp.norm_eq_of_L1]
    have hnorm_ae :
        (fun t : unitInterval ↦
          ‖((∑ j : Fin N, x.ofLp j • partitionIndicatorLp 𝕜 N j :
              Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) t‖) =ᵐ[volume]
          fun t : unitInterval ↦
            ∑ j : Fin N, (partitionInterval N j).indicator (fun _ ↦ ‖x.ofLp j‖ * (N : ℝ)) t := by
      filter_upwards [finsetSum_smul_partitionIndicatorLp_coeFn 𝕜 N x.ofLp] with t ht
      rw [ht]; obtain ⟨j₀, hj₀⟩ := exists_mem_partitionInterval hN t
      have huniq : ∀ j : Fin N, j ≠ j₀ → t ∉ partitionInterval N j := fun j hj htj ↦
        Set.disjoint_left.mp (pairwise_disjoint_partitionInterval N hj) htj hj₀
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [huniq j hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h),
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [huniq j hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [hj₀, norm_mul]
    rw [integral_congr_ae hnorm_ae, integral_finsetSum Finset.univ fun j _ ↦
      (integrable_const _).indicator (measurableSet_partitionInterval N j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator (measurableSet_partitionInterval N j), setIntegral_const,
      smul_eq_mul, volume_real_partitionInterval hN j]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]

/-- Defining formula for `piecewiseEmbedLp`. -/
theorem piecewiseEmbedLp_def (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
    piecewiseEmbedLp 𝕜 N hN x = ∑ j : Fin N, x.ofLp j • partitionIndicatorLp 𝕜 N j :=
  (rfl)

/-- The finite-dimensional subspace `Z_N = range(J_N) = span{ν_1, …, ν_N} ⊆ L^1([0, 1], 𝕜)`. -/
noncomputable def piecewiseSubspaceLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    Submodule 𝕜 (Lp 𝕜 1 (volume : Measure unitInterval)) :=
  LinearMap.range (piecewiseEmbedLp 𝕜 N hN).toLinearMap

/-- Membership characterization for `piecewiseSubspaceLp`. -/
theorem mem_piecewiseSubspaceLp_iff (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (f : Lp 𝕜 1 (volume : Measure unitInterval)) :
    f ∈ piecewiseSubspaceLp 𝕜 N hN ↔
      ∃ x : PiLp 1 (fun _ : Fin N ↦ 𝕜), piecewiseEmbedLp 𝕜 N hN x = f :=
  Iff.rfl

/-- Isometric equivalence `ℓ_1^N(𝕜) ≃ₗᵢ[𝕜] Z_N`. -/
noncomputable def piecewiseSubspaceLpEquiv (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    PiLp 1 (fun _ : Fin N ↦ 𝕜) ≃ₗᵢ[𝕜] piecewiseSubspaceLp 𝕜 N hN :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (piecewiseEmbedLp 𝕜 N hN).toLinearMap.rangeRestrict
      norm_map' := fun x ↦ (piecewiseEmbedLp 𝕜 N hN).norm_map x }
    (piecewiseEmbedLp 𝕜 N hN).toLinearMap.surjective_rangeRestrict

@[simp, grind =]
theorem coe_piecewiseSubspaceLpEquiv_apply (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
    ((piecewiseSubspaceLpEquiv 𝕜 N hN x : piecewiseSubspaceLp 𝕜 N hN) :
      Lp 𝕜 1 (volume : Measure unitInterval)) = piecewiseEmbedLp 𝕜 N hN x :=
  (rfl)

/-- `Module.finrank 𝕜 (piecewiseSubspaceLp 𝕜 N hN) = N`. -/
@[simp]
theorem finrank_piecewiseSubspaceLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    Module.finrank 𝕜 (piecewiseSubspaceLp 𝕜 N hN) = N := by
  rw [← (piecewiseSubspaceLpEquiv 𝕜 N hN).toLinearEquiv.finrank_eq,
    (WithLp.linearEquiv 1 𝕜 (Fin N → 𝕜)).finrank_eq, Module.finrank_fin_fun]

/-- The cell-averaging coordinate map `L^1([0, 1], \mathbb{K}) \to \ell_1^N(\mathbb{K})` sending `f`
to `(∫_{I_j} f(t) dt)_{j < N}`. -/
noncomputable def avgCoordsLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    Lp 𝕜 1 (volume : Measure unitInterval) →L[𝕜] PiLp 1 (fun _ : Fin N ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 1 fun j : Fin N ↦
        ∫ t in partitionInterval N j, (f : unitInterval → 𝕜) t ∂volume
      map_add' := fun f g ↦ by
        ext j
        change ∫ t in partitionInterval N j,
          ((f + g : Lp 𝕜 1 volume) : unitInterval → 𝕜) t ∂volume =
          (∫ t in partitionInterval N j, (f : unitInterval → 𝕜) t ∂volume) +
            (∫ t in partitionInterval N j, (g : unitInterval → 𝕜) t ∂volume)
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
        simp_rw [Pi.add_apply]
        exact integral_add (L1.integrable_coeFn f).integrableOn
          (L1.integrable_coeFn g).integrableOn
      map_smul' := fun c f ↦ by
        ext j
        change ∫ t in partitionInterval N j,
          ((c • f : Lp 𝕜 1 volume) : unitInterval → 𝕜) t ∂volume =
          c • ∫ t in partitionInterval N j, (f : unitInterval → 𝕜) t ∂volume
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
        simp_rw [Pi.smul_apply]
        exact integral_smul c (f : unitInterval → 𝕜) }
    1
    (fun f ↦ by
      rw [one_mul, PiLp.norm_eq_of_L1, L1.norm_eq_integral_norm]
      calc ∑ j : Fin N, ‖∫ t in partitionInterval N j, (f : unitInterval → 𝕜) t ∂volume‖
          ≤ ∑ j : Fin N, ∫ t in partitionInterval N j, ‖(f : unitInterval → 𝕜) t‖ ∂volume :=
            Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _
        _ = ∫ t in (⋃ j ∈ (Finset.univ : Finset (Fin N)), partitionInterval N j),
              ‖(f : unitInterval → 𝕜) t‖ ∂volume :=
            (integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_partitionInterval N j)
              (fun i _ j _ hij ↦ pairwise_disjoint_partitionInterval N hij)
              (fun _ _ ↦ (L1.integrable_coeFn f).norm.integrableOn)).symm
        _ = ∫ t : unitInterval, ‖(f : unitInterval → 𝕜) t‖ ∂volume := by
            simp only [Finset.mem_univ, Set.iUnion_true, iUnion_partitionInterval hN,
              setIntegral_univ])

/-- Coordinate evaluation of `avgCoordsLp`. -/
@[simp]
theorem avgCoordsLp_apply_ofLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (f : Lp 𝕜 1 (volume : Measure unitInterval)) (j : Fin N) :
    (avgCoordsLp 𝕜 N hN f).ofLp j =
      ∫ t in partitionInterval N j, (f : unitInterval → 𝕜) t ∂volume :=
  (rfl)

private lemma avgCoordsLp_piecewiseEmbedLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
    avgCoordsLp 𝕜 N hN (piecewiseEmbedLp 𝕜 N hN x) = x := by
  ext i
  change ∫ t in partitionInterval N i,
    ((∑ j : Fin N, x.ofLp j • partitionIndicatorLp 𝕜 N j :
      Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) t ∂volume = x.ofLp i
  have hae :
      ((∑ j : Fin N, x.ofLp j • partitionIndicatorLp 𝕜 N j :
          Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜)
        =ᵐ[volume.restrict (partitionInterval N i)]
          fun t : unitInterval ↦
            ∑ j : Fin N, x.ofLp j * (partitionIndicatorLp 𝕜 N j : unitInterval → 𝕜) t := by
    filter_upwards [ae_restrict_of_ae (finsetSum_smul_partitionIndicatorLp_coeFn 𝕜 N x.ofLp),
      ae_restrict_of_ae (ae_all_iff.mpr (partitionIndicatorLp_coeFn 𝕜 N))] with t h1 h2
    rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h2 j]; by_cases ht : t ∈ partitionInterval N j <;> simp [ht]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun j _ ↦
    (L1.integrable_coeFn (partitionIndicatorLp 𝕜 N j)).integrableOn.const_mul (x.ofLp j)]
  simp [integral_const_mul, setIntegral_partitionIndicatorLp_partitionInterval]

/-- The contractive conditional-expectation projection `A_N : L^1([0, 1], 𝕜) →L[𝕜] Z_N` given by
`A_N f = ∑ j, (∫_{I_j} f(t) dt) • ν_j`. -/
noncomputable def avgProjLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    Lp 𝕜 1 (volume : Measure unitInterval) →L[𝕜] piecewiseSubspaceLp 𝕜 N hN :=
  (piecewiseSubspaceLpEquiv 𝕜 N hN).toLinearIsometry.toContinuousLinearMap.comp
    (avgCoordsLp 𝕜 N hN)

/-- Factoring `avgProjLp` through `piecewiseEmbedLp ∘ avgCoordsLp`. -/
theorem coe_avgProjLp_eq_piecewiseEmbedLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (f : Lp 𝕜 1 (volume : Measure unitInterval)) :
    (avgProjLp 𝕜 N hN f : Lp 𝕜 1 (volume : Measure unitInterval)) =
      piecewiseEmbedLp 𝕜 N hN (avgCoordsLp 𝕜 N hN f) :=
  (rfl)

/-- Ambient evaluation of `avgProjLp`. -/
@[simp, grind =]
theorem coe_avgProjLp_apply (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (f : Lp 𝕜 1 (volume : Measure unitInterval)) :
    (avgProjLp 𝕜 N hN f : Lp 𝕜 1 (volume : Measure unitInterval)) =
      ∑ j : Fin N, (∫ t in partitionInterval N j, (f : unitInterval → 𝕜) t ∂volume) •
        partitionIndicatorLp 𝕜 N j :=
  (rfl)

/-- `avgProjLp` is norm-contractive: `‖A_N‖ ≤ 1`. -/
theorem norm_avgProjLp_le (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    ‖avgProjLp 𝕜 N hN‖ ≤ 1 := by
  rw [avgProjLp, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `avgProjLp` fixes every element of `piecewiseSubspaceLp 𝕜 N hN`. -/
@[simp]
theorem avgProjLp_apply_self (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (y : piecewiseSubspaceLp 𝕜 N hN) :
    avgProjLp 𝕜 N hN y = y := by
  obtain ⟨x, rfl⟩ := (piecewiseSubspaceLpEquiv 𝕜 N hN).surjective y
  apply Subtype.ext
  change piecewiseEmbedLp 𝕜 N hN (avgCoordsLp 𝕜 N hN (piecewiseEmbedLp 𝕜 N hN x)) =
    piecewiseEmbedLp 𝕜 N hN x
  rw [avgCoordsLp_piecewiseEmbedLp]

private noncomputable def measCoordsLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜 →L[𝕜]
      PiLp 1 (fun _ : Fin N ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ WithLp.toLp 1 fun j : Fin N ↦
        (μ : MeasureTheory.VectorMeasure unitInterval 𝕜) (partitionInterval N j)
      map_add' := fun μ ν ↦ by ext j; rfl
      map_smul' := fun c μ ↦ by ext j; rfl }
    1
    (fun μ ↦ by
      rw [one_mul, PiLp.norm_eq_of_L1, VectorMeasure.regularSubmodule.norm_def]
      set ν : MeasureTheory.VectorMeasure unitInterval 𝕜 :=
        (μ : MeasureTheory.VectorMeasure unitInterval 𝕜)
      have hterm : ∀ j : Fin N,
          ‖ν (partitionInterval N j)‖ ≤ ν.variation.real (partitionInterval N j) := fun j ↦ by
        have hle : ‖ν (partitionInterval N j)‖ₑ ≤ ν.variation (partitionInterval N j) := by
          simpa using ν.le_variation (measurableSet_partitionInterval N j)
            (P := {partitionInterval N j}) (fun _ h ↦ by rw [Finset.mem_singleton.mp h])
            (Finset.coe_singleton _ ▸ Set.pairwiseDisjoint_singleton _ _)
        rw [measureReal_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
        exact (ENNReal.toReal_le_toReal eNorm_ne_top (measure_ne_top ν.variation _)).mpr hle
      calc ∑ j : Fin N, ‖ν (partitionInterval N j)‖
          ≤ ∑ j : Fin N, ν.variation.real (partitionInterval N j) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ν.variation.real (⋃ j ∈ (Finset.univ : Finset (Fin N)), partitionInterval N j) :=
            (measureReal_biUnion_finset
              (fun i _ j _ hij ↦ pairwise_disjoint_partitionInterval N hij)
              (fun j _ ↦ measurableSet_partitionInterval N j)
              (fun j _ ↦ measure_ne_top ν.variation _)).symm
        _ = ν.variation.real Set.univ := by
            simp only [Finset.mem_univ, Set.iUnion_true, iUnion_partitionInterval hN])

/-- The contractive projection `R_N : M([0, 1]) →L[𝕜] Z_N` given by
`R_N μ = ∑ j, μ(I_j) • ν_j`. -/
noncomputable def measProjLp (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜 →L[𝕜]
      piecewiseSubspaceLp 𝕜 N hN :=
  (piecewiseSubspaceLpEquiv 𝕜 N hN).toLinearIsometry.toContinuousLinearMap.comp
    (measCoordsLp 𝕜 N hN)

/-- Ambient evaluation of `measProjLp`. -/
@[simp, grind =]
theorem coe_measProjLp_apply (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (μ : MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜) :
    (measProjLp 𝕜 N hN μ : Lp 𝕜 1 (volume : Measure unitInterval)) =
      ∑ j : Fin N, (μ : MeasureTheory.VectorMeasure unitInterval 𝕜) (partitionInterval N j) •
        partitionIndicatorLp 𝕜 N j :=
  (rfl)

/-- `measProjLp` is norm-contractive: `‖R_N‖ ≤ 1`. -/
theorem norm_measProjLp_le (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N) :
    ‖measProjLp 𝕜 N hN‖ ≤ 1 := by
  rw [measProjLp, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On absolutely continuous measures `Lp.toRegularSubmodule 𝕜 volume f`, `R_N` agrees with
`A_N f`. -/
@[simp]
theorem measProjLp_toRegularSubmodule (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (hN : 0 < N)
    (f : Lp 𝕜 1 (volume : Measure unitInterval)) :
    measProjLp 𝕜 N hN (MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval) f) =
      avgProjLp 𝕜 N hN f := by
  apply Subtype.ext
  rw [coe_measProjLp_apply, coe_avgProjLp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.Lp.toRegularSubmodule_apply_set f (measurableSet_partitionInterval N j)]

end PiecewiseOperators

/-! ### Definition 4.1: Piecewise-constant copy `\mathscr{V}` -/

section PiecewiseCopy

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def isometryRangeEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (J : E →ₗᵢ[𝕜] F) (W : Submodule 𝕜 E) : W ≃ₗᵢ[𝕜] W.map J.toLinearMap :=
  LinearIsometryEquiv.ofSurjective (J.submoduleMap W) fun ⟨_, v, hv, rfl⟩ ↦ ⟨⟨v, hv⟩, rfl⟩

/-- **Definition 4.1 (`L^1` copy):** the piecewise-constant copy `\mathscr{V} = J_N(V)` in
`Lp 𝕜 1 (volume : Measure unitInterval)`. -/
noncomputable def piecewiseCopyLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    Submodule 𝕜 (Lp 𝕜 1 (volume : Measure unitInterval)) :=
  V.map (piecewiseEmbedLp 𝕜 N hN).toLinearMap

/-- Canonical linear isometric equivalence `V ≃ₗᵢ[𝕜] piecewiseCopyLp hN V`. -/
noncomputable def piecewiseCopyLpEquiv {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    V ≃ₗᵢ[𝕜] piecewiseCopyLp hN V :=
  isometryRangeEquiv (piecewiseEmbedLp 𝕜 N hN) V

@[simp, grind =]
theorem coe_piecewiseCopyLpEquiv_apply {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (v : V) :
    ((piecewiseCopyLpEquiv hN V v : piecewiseCopyLp hN V) :
      Lp 𝕜 1 (volume : Measure unitInterval)) = piecewiseEmbedLp 𝕜 N hN v :=
  (rfl)

/-- `Module.finrank 𝕜 (piecewiseCopyLp hN V) = Module.finrank 𝕜 V`. -/
@[simp]
theorem finrank_piecewiseCopyLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    Module.finrank 𝕜 (piecewiseCopyLp hN V) = Module.finrank 𝕜 V :=
  (piecewiseCopyLpEquiv hN V).symm.toLinearEquiv.finrank_eq

/-- **Definition 4.1 (`M[0, 1]` copy):** the piecewise-constant copy `\mathscr{V}` inside
`MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜`. -/
noncomputable def piecewiseCopyMeas {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜) :=
  (piecewiseCopyLp hN V).map
    (MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)).toLinearMap

/-- Isometric equivalence `piecewiseCopyLp hN V ≃ₗᵢ[𝕜] piecewiseCopyMeas hN V`. -/
noncomputable def piecewiseCopyMeasFromLpEquiv {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    piecewiseCopyLp hN V ≃ₗᵢ[𝕜] piecewiseCopyMeas hN V :=
  isometryRangeEquiv
    (MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval))
    (piecewiseCopyLp hN V)

/-- Ambient evaluation of `piecewiseCopyMeasFromLpEquiv`. -/
@[simp, grind =]
theorem coe_piecewiseCopyMeasFromLpEquiv_apply {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (y : piecewiseCopyLp hN V) :
    ((piecewiseCopyMeasFromLpEquiv hN V y : piecewiseCopyMeas hN V) :
      MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜) =
      MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval) y :=
  (rfl)

/-- Canonical linear isometric equivalence `V ≃ₗᵢ[𝕜] piecewiseCopyMeas hN V`. -/
noncomputable def piecewiseCopyMeasEquiv {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    V ≃ₗᵢ[𝕜] piecewiseCopyMeas hN V :=
  (piecewiseCopyLpEquiv hN V).trans (piecewiseCopyMeasFromLpEquiv hN V)

/-- Ambient evaluation of `piecewiseCopyMeasEquiv`. -/
@[simp, grind =]
theorem coe_piecewiseCopyMeasEquiv_apply {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (v : V) :
    ((piecewiseCopyMeasEquiv hN V v : piecewiseCopyMeas hN V) :
      MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜) =
      MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)
        (piecewiseEmbedLp 𝕜 N hN v) :=
  (rfl)

/-- `Module.finrank 𝕜 (piecewiseCopyMeas hN V) = Module.finrank 𝕜 V`. -/
@[simp]
theorem finrank_piecewiseCopyMeas {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    Module.finrank 𝕜 (piecewiseCopyMeas hN V) = Module.finrank 𝕜 V :=
  (piecewiseCopyMeasEquiv hN V).symm.toLinearEquiv.finrank_eq

/-- **Definition 4.1 (`C[0, 1]^*` copy):** the piecewise-constant copy `\mathscr{V}` inside
`StrongDual 𝕜 C(unitInterval, 𝕜)`. -/
@[expose] noncomputable def piecewiseCopyDual {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜)) :=
  (piecewiseCopyMeas hN V).map
    (MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval
      𝕜).toLinearEquiv.toLinearMap

/-- Definitional unfolding of `piecewiseCopyDual`. -/
theorem piecewiseCopyDual_def {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    piecewiseCopyDual hN V =
      (piecewiseCopyMeas hN V).map
        (MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval
          𝕜).toLinearEquiv.toLinearMap :=
  (rfl)

/-- Canonical linear isometric equivalence `V ≃ₗᵢ[𝕜] piecewiseCopyDual hN V`. -/
noncomputable def piecewiseCopyDualEquiv {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    V ≃ₗᵢ[𝕜] piecewiseCopyDual hN V :=
  (piecewiseCopyMeasEquiv hN V).trans
    ((MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜).submoduleMap
      (piecewiseCopyMeas hN V))

/-- `Module.finrank 𝕜 (piecewiseCopyDual hN V) = Module.finrank 𝕜 V`. -/
@[simp]
theorem finrank_piecewiseCopyDual {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    Module.finrank 𝕜 (piecewiseCopyDual hN V) = Module.finrank 𝕜 V :=
  (piecewiseCopyDualEquiv hN V).symm.toLinearEquiv.finrank_eq

private lemma norm_isometry_comp_clm_comp_retract {X Y E F : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (P : Y →L[𝕜] E) (R : X →L[𝕜] Y) (J : Y →ₗᵢ[𝕜] X)
    (hR : ‖R‖ ≤ 1) (hRJ : ∀ y : Y, R (J y) = y) :
    ‖e.toLinearIsometry.toContinuousLinearMap.comp (P.comp R)‖ = ‖P‖ := by
  let Q := e.toLinearIsometry.toContinuousLinearMap.comp (P.comp R)
  refine le_antisymm ?_ ?_
  · refine Q.opNorm_le_bound (norm_nonneg P) fun x ↦ ?_
    change ‖e (P (R x))‖ ≤ ‖P‖ * ‖x‖
    rw [e.norm_map]
    calc ‖P (R x)‖ ≤ ‖P‖ * ‖R x‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (‖R‖ * ‖x‖) := by gcongr; exact R.le_opNorm x
      _ ≤ ‖P‖ * (1 * ‖x‖) := by gcongr
      _ = ‖P‖ * ‖x‖ := by rw [one_mul]
  · refine P.opNorm_le_bound (norm_nonneg Q) fun y ↦ ?_
    calc ‖P y‖ = ‖e (P (R (J y)))‖ := by rw [hRJ y, e.norm_map]
      _ = ‖Q (J y)‖ := rfl
      _ ≤ ‖Q‖ * ‖J y‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖y‖ := by rw [J.norm_map]

/-- The canonical projection `P_0 = J_N ∘ P_V ∘ J_N⁻¹ ∘ A_N : L^1([0, 1]) →L[𝕜] \mathscr{V}`
induced by `P_V : ℓ_1^N(𝕜) →L[𝕜] V`. -/
noncomputable def piecewiseCopyProjLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    Lp 𝕜 1 (volume : Measure unitInterval) →L[𝕜] piecewiseCopyLp hN V :=
  (piecewiseCopyLpEquiv hN V).toLinearIsometry.toContinuousLinearMap.comp
    (P_V.comp ((piecewiseSubspaceLpEquiv 𝕜 N hN).symm.toLinearIsometry.toContinuousLinearMap.comp
      (avgProjLp 𝕜 N hN)))

@[simp, grind =]
theorem coe_piecewiseCopyProjLp_apply {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V)
    (f : Lp 𝕜 1 (volume : Measure unitInterval)) :
    (piecewiseCopyProjLp hN V P_V f : Lp 𝕜 1 (volume : Measure unitInterval)) =
      piecewiseEmbedLp 𝕜 N hN
        (P_V ((piecewiseSubspaceLpEquiv 𝕜 N hN).symm (avgProjLp 𝕜 N hN f))) :=
  (rfl)

/-- `‖piecewiseCopyProjLp hN V P_V‖ = ‖P_V‖`. -/
@[simp]
theorem norm_piecewiseCopyProjLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    ‖piecewiseCopyProjLp hN V P_V‖ = ‖P_V‖ :=
  norm_isometry_comp_clm_comp_retract (piecewiseCopyLpEquiv hN V) P_V
    ((piecewiseSubspaceLpEquiv 𝕜 N hN).symm.toLinearIsometry.toContinuousLinearMap.comp
      (avgProjLp 𝕜 N hN))
    (piecewiseEmbedLp 𝕜 N hN)
    (by rw [LinearIsometry.norm_toContinuousLinearMap_comp]; exact norm_avgProjLp_le 𝕜 N hN)
    (fun y ↦ by
      change (piecewiseSubspaceLpEquiv 𝕜 N hN).symm
        (avgProjLp 𝕜 N hN (piecewiseEmbedLp 𝕜 N hN y)) = y
      rw [← coe_piecewiseSubspaceLpEquiv_apply, avgProjLp_apply_self,
        LinearIsometryEquiv.symm_apply_apply])

/-- If `P_V` is a retraction onto `V`, then `piecewiseCopyProjLp hN V P_V` is a retraction onto
`piecewiseCopyLp hN V`. -/
theorem piecewiseCopyProjLp_apply_self {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    {P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V} (hP_V : ∀ v : V, P_V v = v)
    (y : piecewiseCopyLp hN V) :
    piecewiseCopyProjLp hN V P_V y = y := by
  obtain ⟨v, rfl⟩ := (piecewiseCopyLpEquiv hN V).surjective y
  apply Subtype.ext
  have havg :
      avgProjLp 𝕜 N hN (piecewiseEmbedLp 𝕜 N hN (v : PiLp 1 (fun _ : Fin N ↦ 𝕜))) =
        piecewiseSubspaceLpEquiv 𝕜 N hN (v : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :=
    avgProjLp_apply_self 𝕜 N hN (piecewiseSubspaceLpEquiv 𝕜 N hN (v : PiLp 1 (fun _ : Fin N ↦ 𝕜)))
  rw [coe_piecewiseCopyProjLp_apply, coe_piecewiseCopyLpEquiv_apply, havg,
    LinearIsometryEquiv.symm_apply_apply, hP_V v]

/-- The canonical projection
`\widetilde{P}_0 = J_N ∘ P_V ∘ J_N⁻¹ ∘ R_N : M([0, 1]) →L[𝕜] \mathscr{V}`
induced by `P_V : ℓ_1^N(𝕜) →L[𝕜] V`. -/
noncomputable def piecewiseCopyProjMeas {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜 →L[𝕜] piecewiseCopyMeas hN V :=
  (piecewiseCopyMeasEquiv hN V).toLinearIsometry.toContinuousLinearMap.comp
    (P_V.comp ((piecewiseSubspaceLpEquiv 𝕜 N hN).symm.toLinearIsometry.toContinuousLinearMap.comp
      (measProjLp 𝕜 N hN)))

/-- `‖piecewiseCopyProjMeas hN V P_V‖ = ‖P_V‖`. -/
@[simp]
theorem norm_piecewiseCopyProjMeas {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    ‖piecewiseCopyProjMeas hN V P_V‖ = ‖P_V‖ :=
  norm_isometry_comp_clm_comp_retract (piecewiseCopyMeasEquiv hN V) P_V
    ((piecewiseSubspaceLpEquiv 𝕜 N hN).symm.toLinearIsometry.toContinuousLinearMap.comp
      (measProjLp 𝕜 N hN))
    ((MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)).comp
      (piecewiseEmbedLp 𝕜 N hN))
    (by rw [LinearIsometry.norm_toContinuousLinearMap_comp]; exact norm_measProjLp_le 𝕜 N hN)
    (fun y ↦ by
      change (piecewiseSubspaceLpEquiv 𝕜 N hN).symm
        (measProjLp 𝕜 N hN (MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)
          (piecewiseEmbedLp 𝕜 N hN y))) = y
      rw [measProjLp_toRegularSubmodule,
        ← coe_piecewiseSubspaceLpEquiv_apply, avgProjLp_apply_self,
        LinearIsometryEquiv.symm_apply_apply])

/-- If `P_V` is a retraction onto `V`, then `piecewiseCopyProjMeas hN V P_V` is a retraction onto
`piecewiseCopyMeas hN V`. -/
theorem piecewiseCopyProjMeas_apply_self {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    {P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V} (hP_V : ∀ v : V, P_V v = v)
    (μ : piecewiseCopyMeas hN V) :
    piecewiseCopyProjMeas hN V P_V μ = μ := by
  obtain ⟨v, rfl⟩ := (piecewiseCopyMeasEquiv hN V).surjective μ
  rw [piecewiseCopyProjMeas]
  change piecewiseCopyMeasEquiv hN V
    (P_V ((piecewiseSubspaceLpEquiv 𝕜 N hN).symm
      (measProjLp 𝕜 N hN (MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)
        (piecewiseEmbedLp 𝕜 N hN v))))) = _
  rw [measProjLp_toRegularSubmodule,
    ← coe_piecewiseSubspaceLpEquiv_apply, avgProjLp_apply_self,
    LinearIsometryEquiv.symm_apply_apply, hP_V v]

end PiecewiseCopy

/-! ### Refinement compatibility with coordinate duplication -/

section Refinement

private lemma blockIndex_lt {N m : ℕ} (j : Fin N) (r : Fin m) : j.1 * m + r.1 < N * m :=
  (Nat.add_lt_add_left r.2 (j.1 * m)).trans_le <| by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m j.2

private lemma blockDiv_eq {m : ℕ} (hm : 0 < m) (j : ℕ) {r : ℕ} (hr : r < m) :
    (j * m + r) / m = j := by
  rw [mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]

private lemma blockMod_eq {m : ℕ} (j : ℕ) {r : ℕ} (hr : r < m) : (j * m + r) % m = r := by
  rw [mul_comm j m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private def blockProdEquiv {N m : ℕ} (hm : 0 < m) : Fin N × Fin m ≃ Fin (N * m) where
  toFun p := ⟨p.1.1 * m + p.2.1, blockIndex_lt p.1 p.2⟩
  invFun k :=
    (⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩, ⟨k.1 % m, Nat.mod_lt k.1 hm⟩)
  left_inv := fun ⟨j, r⟩ ↦
    Prod.ext (Fin.ext (blockDiv_eq hm j.1 r.2)) (Fin.ext (blockMod_eq j.1 r.2))
  right_inv k := Fin.ext (by change (k.1 / m) * m + k.1 % m = k.1; rw [mul_comm, Nat.div_add_mod])

private lemma partitionInterval_sub_subset {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (j : Fin N) (r : Fin m) :
    partitionInterval (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ ⊆ partitionInterval N j := by
  intro t ht
  have hNM : 0 < N * m := mul_pos hN hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlow' : (j.1 : ℝ) / N ≤ (t : ℝ) := by
    have h1 : (j.1 : ℝ) * m ≤ (j.1 * m + r.1 : ℕ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 : (j.1 : ℝ) / N = ((j.1 : ℝ) * m) / ((N * m : ℕ) : ℝ) := by
      push_cast; field_simp [hN_pos.ne', hm_pos.ne']
    rw [h2]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (partitionInterval_lower_le ht)
  unfold partitionInterval; split_ifs with hlt
  · have hsub_lt : (j.1 * m + r.1) + 1 < N * m := by
      calc (j.1 * m + r.1) + 1 ≤ (j.1 + 1) * m := by nlinarith [r.2]
        _ < N * m := Nat.mul_lt_mul_of_pos_right hlt hm
    have hup_lt : (t : ℝ) < (((j.1 * m + r.1 : ℕ) : ℝ) + 1) / ((N * m : ℕ) : ℝ) := by
      unfold partitionInterval at ht; split_ifs at ht with h
      · exact ht.2
      · exact absurd hsub_lt h
    have h1 : ((j.1 * m + r.1 : ℕ) : ℝ) + 1 ≤ ((j.1 + 1) * m : ℕ) := by
      exact_mod_cast (by nlinarith [r.2] : j.1 * m + r.1 + 1 ≤ (j.1 + 1) * m)
    have h2 : (((j.1 + 1) * m : ℕ) : ℝ) / ((N * m : ℕ) : ℝ) = ((j.1 : ℝ) + 1) / N := by
      push_cast; field_simp [hN_pos.ne', hm_pos.ne']
    exact ⟨hlow', hup_lt.trans_le ((div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2)⟩
  · have heq : j.1 + 1 = N := by omega
    have h1 : ((j.1 * m + r.1 : ℕ) : ℝ) + 1 ≤ ((N * m : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith [r.2, heq] : j.1 * m + r.1 + 1 ≤ N * m)
    exact ⟨hlow', (partitionInterval_upper_le hNM ht).trans (div_le_one_of_le₀ h1 (by positivity))⟩

private lemma partitionInterval_eq_biUnion {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (j : Fin N) :
    partitionInterval N j =
      ⋃ r : Fin m, partitionInterval (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ := by
  refine le_antisymm ?_ (Set.iUnion_subset fun r ↦ partitionInterval_sub_subset hN hm j r)
  intro t ht; simp only [Set.mem_iUnion]
  have hNM : 0 < N * m := mul_pos hN hm
  have hNM_pos : (0 : ℝ) < ((N * m : ℕ) : ℝ) := Nat.cast_pos.mpr hNM
  by_cases ht1 : (t : ℝ) = 1
  · have hj_last : j.1 + 1 = N := by
      by_contra hne; unfold partitionInterval at ht; split_ifs at ht with hlt
      · have hle : ((j.1 + 1 : ℝ) / N) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (by omega : j.1 + 1 ≤ N)) (Nat.cast_nonneg N)
        linarith [ht.2, ht1]
      · exact hne (by omega)
    let rlast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    let klast : Fin (N * m) := ⟨j.1 * m + rlast.1, blockIndex_lt j rlast⟩
    have hlast_eq : klast.1 + 1 = N * m := by
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
      dsimp [klast, rlast]; nlinarith [hj_last, hsub]
    refine ⟨rlast, ?_⟩; change t ∈ partitionInterval (N * m) klast
    unfold partitionInterval; split_ifs with h
    · omega
    · refine ⟨?_, ht1.le⟩; rw [ht1]
      exact div_le_one_of_le₀ (by exact_mod_cast (by omega : klast.1 ≤ N * m)) hNM_pos.le
  · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    let c : ℕ := ⌊(t : ℝ) * ((N * m : ℕ) : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hc_ge : j.1 * m ≤ c := by
      refine Nat.le_floor ?_; push_cast
      have := (div_le_iff₀ hN_pos).mp (partitionInterval_lower_le ht); nlinarith
    have hc_lt : c < (j.1 + 1) * m := by
      refine (Nat.floor_lt (mul_nonneg t.2.1 hNM_pos.le)).mpr ?_; push_cast
      by_cases hlt : j.1 + 1 < N
      · unfold partitionInterval at ht; split_ifs at ht
        have := (lt_div_iff₀ hN_pos).mp ht.2; nlinarith
      · have heqR : ((j.1 : ℝ) + 1) = (N : ℝ) := by exact_mod_cast (by omega : j.1 + 1 = N)
        rw [heqR]
        simpa using mul_lt_mul_of_pos_right ht_lt1 (mul_pos hN_pos hm_pos)
    have hr_lt : c - j.1 * m < m := by
      have hdiff : c - j.1 * m < (j.1 + 1) * m - j.1 * m := Nat.sub_lt_sub_right hc_ge hc_lt
      rwa [add_mul, one_mul, add_comm, Nat.add_sub_cancel] at hdiff
    refine ⟨⟨c - j.1 * m, hr_lt⟩, Ico_subset_partitionInterval hNM _ ⟨?_, ?_⟩⟩
    · simp only [Nat.add_sub_of_le hc_ge]; rw [div_le_iff₀ hNM_pos]
      exact Nat.floor_le (mul_nonneg t.2.1 hNM_pos.le)
    · simp only [Nat.add_sub_of_le hc_ge]; rw [lt_div_iff₀ hNM_pos]; exact Nat.lt_floor_add_one _

private lemma blockSum_div_eq {M : Type*} [AddCommMonoid M] {N m : ℕ} (hm : 0 < m)
    (j : Fin N) (g : Fin (N * m) → M) :
    (∑ k : Fin (N * m), if k.1 / m = j.1 then g k else 0) =
      ∑ r : Fin m, g ⟨j.1 * m + r.1, blockIndex_lt j r⟩ := by
  rw [← (blockProdEquiv hm).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single j (fun i _ hij ↦ Finset.sum_eq_zero fun r _ ↦ by
      simp [blockProdEquiv, blockDiv_eq hm i.1 r.2, Fin.val_ne_of_ne hij])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [blockProdEquiv, blockDiv_eq hm j.1 r.2]

private lemma partitionIndicatorLp_eq_sum_subdivision (𝕜 : Type*) [RCLike 𝕜] {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (j : Fin N) :
    partitionIndicatorLp 𝕜 N j =
      ∑ r : Fin m, (m : 𝕜)⁻¹ •
        partitionIndicatorLp 𝕜 (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ := by
  rw [Lp.ext_iff]
  have hblock_ae :
      ((∑ r : Fin m, (m : 𝕜)⁻¹ •
          partitionIndicatorLp 𝕜 (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ :
            Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) =ᵐ[volume]
        fun t : unitInterval ↦
          ∑ r : Fin m,
            (partitionInterval (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩).indicator
              (fun _ ↦ (m : 𝕜)⁻¹ * ((N * m : ℕ) : 𝕜)) t := by
    filter_upwards [finsetSum_smul_partitionIndicatorLp_coeFn 𝕜 (N * m)
      (fun k : Fin (N * m) ↦ if k.1 / m = j.1 then (m : 𝕜)⁻¹ else 0)] with t h1
    have hsum_eq : (∑ k : Fin (N * m), (if k.1 / m = j.1 then (m : 𝕜)⁻¹ else 0) •
          partitionIndicatorLp 𝕜 (N * m) k) =
        ∑ r : Fin m, (m : 𝕜)⁻¹ •
          partitionIndicatorLp 𝕜 (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ := by
      simpa [ite_smul] using
        blockSum_div_eq hm j fun k ↦ (m : 𝕜)⁻¹ • partitionIndicatorLp 𝕜 (N * m) k
    have hite : ∀ k : Fin (N * m),
        (partitionInterval (N * m) k).indicator
            (fun _ ↦ (if k.1 / m = j.1 then (m : 𝕜)⁻¹ else 0) * ((N * m : ℕ) : 𝕜)) t =
          if k.1 / m = j.1 then
            (partitionInterval (N * m) k).indicator
              (fun _ ↦ (m : 𝕜)⁻¹ * ((N * m : ℕ) : 𝕜)) t
          else 0 := fun k ↦ by by_cases hk : k.1 / m = j.1 <;> simp [hk]
    rw [← hsum_eq, h1]
    simp only [hite]
    exact blockSum_div_eq hm j fun k ↦
      (partitionInterval (N * m) k).indicator (fun _ ↦ (m : 𝕜)⁻¹ * ((N * m : ℕ) : 𝕜)) t
  filter_upwards [partitionIndicatorLp_coeFn 𝕜 N j, hblock_ae] with t h1 h2
  rw [h1, h2]
  by_cases ht : t ∈ partitionInterval N j
  · simp only [ht, indicator_of_mem]
    obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp ((partitionInterval_eq_biUnion hN hm j) ▸ ht)
    have huniq : ∀ r : Fin m, r ≠ r₀ →
        t ∉ partitionInterval (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ := fun r hr htr ↦
      Set.disjoint_left.mp (pairwise_disjoint_partitionInterval (N * m) fun heq ↦
        hr (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) htr hr₀
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [huniq r hr])
      (fun h ↦ absurd (Finset.mem_univ r₀) h)]
    simp only [hr₀, indicator_of_mem, Nat.cast_mul]
    field_simp [(Nat.cast_ne_zero.mpr hm.ne' : (m : 𝕜) ≠ 0)]
  · simp only [ht, not_false_eq_true, indicator_of_notMem]; symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : t ∉ partitionInterval (N * m) ⟨j.1 * m + r.1, blockIndex_lt j r⟩ := fun htr ↦
      ht (partitionInterval_sub_subset hN hm j r htr)
    simp [hnot]

/-- Compatibility of `piecewiseEmbedLp` with `duplicationIsometry`: `J_{N,m} (D_m x) = J_N x`. -/
theorem piecewiseEmbedLp_duplicationIsometry (𝕜 : Type*) [RCLike 𝕜] {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
    piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) (duplicationIsometry 𝕜 N m hm x) =
      piecewiseEmbedLp 𝕜 N hN x := by
  rw [piecewiseEmbedLp_def, piecewiseEmbedLp_def, ← (blockProdEquiv hm).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partitionIndicatorLp_eq_sum_subdivision 𝕜 hN hm j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdiv : (⟨(j.1 * m + r.1) / m,
      (Nat.div_lt_iff_lt_mul hm).mpr (blockIndex_lt j r)⟩ : Fin N) = j :=
    Fin.ext (blockDiv_eq hm j.1 r.2)
  have hcoeff : (duplicationIsometry 𝕜 N m hm x).ofLp (blockProdEquiv hm (j, r)) =
      x.ofLp j * (m : 𝕜)⁻¹ := by
    dsimp [blockProdEquiv]; rw [duplicationIsometry_apply_ofLp, hdiv, mul_comm]
  rw [hcoeff, mul_smul]; rfl

/-- Under `J_{N,m}`, `duplicatedSubspace V m hm` embeds onto `piecewiseCopyLp hN V`. -/
theorem piecewiseCopyLp_duplicatedSubspace (𝕜 : Type*) [RCLike 𝕜] {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    piecewiseCopyLp (mul_pos hN hm) (duplicatedSubspace V m hm) = piecewiseCopyLp hN V := by
  ext f
  rw [piecewiseCopyLp, piecewiseCopyLp, Submodule.mem_map, Submodule.mem_map]
  change (∃ z ∈ duplicatedSubspace V m hm, piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z = f) ↔
    (∃ x ∈ V, piecewiseEmbedLp 𝕜 N hN x = f)
  exact ⟨fun ⟨z, hz, hzf⟩ ↦ let ⟨x, hxV, hxz⟩ := mem_duplicatedSubspace_iff.mp hz
      ⟨x, hxV, (piecewiseEmbedLp_duplicationIsometry 𝕜 hN hm x).symm.trans (hxz ▸ hzf)⟩,
    fun ⟨x, hxV, hxf⟩ ↦ ⟨duplicationIsometry 𝕜 N m hm x,
      mem_duplicatedSubspace_iff.mpr ⟨x, hxV, rfl⟩,
      (piecewiseEmbedLp_duplicationIsometry 𝕜 hN hm x).trans hxf⟩⟩

private lemma avgCoordsLp_piecewiseEmbedLp_subdivision (𝕜 : Type*) [RCLike 𝕜] {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :
    avgCoordsLp 𝕜 N hN (piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z) =
      duplicationRetraction 𝕜 N m hm z := by
  ext j
  rw [duplicationRetraction_apply_ofLp]
  change ∫ t in partitionInterval N j,
    ((∑ k : Fin (N * m), z.ofLp k • partitionIndicatorLp 𝕜 (N * m) k :
      Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) t ∂volume = _
  have hae :
      ((∑ k : Fin (N * m), z.ofLp k • partitionIndicatorLp 𝕜 (N * m) k :
          Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜)
        =ᵐ[volume.restrict (partitionInterval N j)]
          fun t : unitInterval ↦
            ∑ k : Fin (N * m),
              z.ofLp k * (partitionIndicatorLp 𝕜 (N * m) k : unitInterval → 𝕜) t := by
    filter_upwards
      [ae_restrict_of_ae (finsetSum_smul_partitionIndicatorLp_coeFn 𝕜 (N * m) z.ofLp),
       ae_restrict_of_ae (ae_all_iff.mpr (partitionIndicatorLp_coeFn 𝕜 (N * m)))] with t h1 h2
    rw [h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2 k]; by_cases ht : t ∈ partitionInterval (N * m) k <;> simp [ht]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun k _ ↦
    (L1.integrable_coeFn
      (partitionIndicatorLp 𝕜 (N * m) k)).integrableOn.const_mul (z.ofLp k)]
  rw [← (blockProdEquiv hm).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcell :
        (⋃ s ∈ (Finset.univ : Finset (Fin m)),
          partitionInterval (N * m) ⟨j.1 * m + s.1, blockIndex_lt j s⟩) =
        partitionInterval N j := by
      simpa [Finset.mem_univ] using (partitionInterval_eq_biUnion hN hm j).symm
    dsimp only
    rw [integral_const_mul, blockProdEquiv, Equiv.coe_fn_mk, ← hcell,
      integral_biUnion_finset Finset.univ
        (fun s _ ↦ measurableSet_partitionInterval (N * m) ⟨j.1 * m + s.1, blockIndex_lt j s⟩)
        (fun s₁ _ s₂ _ hs ↦ pairwise_disjoint_partitionInterval (N * m) fun heq ↦
          hs (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
        (fun s _ ↦ (L1.integrable_coeFn (partitionIndicatorLp 𝕜 (N * m) _)).integrableOn)]
    simp [setIntegral_partitionIndicatorLp_partitionInterval]
    simp only [← Fin.ext_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Nat.cast_one, mul_one]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul, blockProdEquiv, Equiv.coe_fn_mk]
    have hdisj : Disjoint (partitionInterval N j)
        (partitionInterval (N * m) ⟨i.1 * m + r.1, blockIndex_lt i r⟩) :=
      (pairwise_disjoint_partitionInterval N (Ne.symm hij)).mono_right
        (partitionInterval_sub_subset hN hm i r)
    have hae0 : (fun t : unitInterval ↦
        (partitionIndicatorLp 𝕜 (N * m) ⟨i.1 * m + r.1, blockIndex_lt i r⟩ :
          unitInterval → 𝕜) t) =ᵐ[volume.restrict (partitionInterval N j)] 0 := by
      filter_upwards [ae_restrict_of_ae (partitionIndicatorLp_coeFn 𝕜 (N * m)
        ⟨i.1 * m + r.1, blockIndex_lt i r⟩),
        ae_restrict_mem (measurableSet_partitionInterval N j)] with t ht htj
      rw [ht]; simp [Set.disjoint_left.mp hdisj htj]
    rw [integral_congr_ae hae0]; simp

/-- On `Z_{N,m}`, `A_N` corresponds via `J_{N,m}` to the block-averaging projection `B_m`. -/
theorem coe_avgProjLp_piecewiseEmbedLp (𝕜 : Type*) [RCLike 𝕜] {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :
    (avgProjLp 𝕜 N hN (piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z) :
      Lp 𝕜 1 (volume : Measure unitInterval)) =
      piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) (duplicationBlockAverage 𝕜 N m hm z) := by
  change piecewiseEmbedLp 𝕜 N hN
    (avgCoordsLp 𝕜 N hN (piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z)) = _
  rw [avgCoordsLp_piecewiseEmbedLp_subdivision 𝕜 hN hm z, duplicationBlockAverage_apply,
    piecewiseEmbedLp_duplicationIsometry 𝕜 hN hm]

/-- On `Z_{N,m}`, `P_0 = J_N P_V J_N⁻¹ A_N` corresponds via `J_{N,m}` to
`duplicatedProjection V m hm P_V`. -/
theorem coe_piecewiseCopyProjLp_piecewiseEmbedLp (𝕜 : Type*) [RCLike 𝕜] {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :
    (piecewiseCopyProjLp hN V P_V (piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z) :
      Lp 𝕜 1 (volume : Measure unitInterval)) =
      piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) (duplicatedProjection V m hm P_V z) := by
  rw [coe_piecewiseCopyProjLp_apply]
  have havg : avgProjLp 𝕜 N hN (piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z) =
      piecewiseSubspaceLpEquiv 𝕜 N hN (duplicationRetraction 𝕜 N m hm z) := by
    apply Subtype.ext
    rw [coe_piecewiseSubspaceLpEquiv_apply]
    change piecewiseEmbedLp 𝕜 N hN
      (avgCoordsLp 𝕜 N hN (piecewiseEmbedLp 𝕜 (N * m) (mul_pos hN hm) z)) = _
    rw [avgCoordsLp_piecewiseEmbedLp_subdivision 𝕜 hN hm z]
  rw [havg, LinearIsometryEquiv.symm_apply_apply, coe_duplicatedProjection_apply,
    piecewiseEmbedLp_duplicationIsometry 𝕜 hN hm]

end Refinement

/-! ### Lemma 4.3: Density of `\bigcup_{m > 0} Z_{N,m}` in `L^1([0, 1])` -/

section Density

/-- **Lemma 4.3:** for every `N > 0`, the union
`⋃ (m > 0), Z_{N,m}` is dense in `Lp 𝕜 1 (volume : Measure unitInterval)`. -/
theorem dense_iUnion_piecewiseSubspaceLp (𝕜 : Type*) [RCLike 𝕜] {N : ℕ} (hN : 0 < N) :
    Dense (⋃ (m : ℕ) (hm : 0 < m),
      (piecewiseSubspaceLp 𝕜 (N * m) (mul_pos hN hm) :
        Set (Lp 𝕜 1 (volume : Measure unitInterval)))) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hdense := ContinuousMap.toLp_denseRange (α := unitInterval) (p := 1) 𝕜
    (volume : Measure unitInterval) 𝕜 ENNReal.one_ne_top
  obtain ⟨_, ⟨h, rfl⟩, hfh⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ f) (ε / 2) (half_pos hε)
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((N : ℝ) * δ))
  let m : ℕ := n + 1
  have hm : 0 < m := Nat.succ_pos n
  let M : ℕ := N * m
  have hM : 0 < M := mul_pos hN hm
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinvM_lt : 1 / (M : ℝ) < δ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_gt : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
      have : (n : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      linarith
    have h1 : 1 < (m : ℝ) * ((N : ℝ) * δ) := (div_lt_iff₀ (mul_pos hN_pos hδ_pos)).mp hm_gt
    rw [div_lt_iff₀ hM_pos]; have hMR : (M : ℝ) = (N : ℝ) * (m : ℝ) := Nat.cast_mul N m; nlinarith
  let hLp : Lp 𝕜 1 (volume : Measure unitInterval) :=
    ContinuousMap.toLp 1 (volume : Measure unitInterval) 𝕜 h
  let gm : Lp 𝕜 1 (volume : Measure unitInterval) := (avgProjLp 𝕜 M hM hLp : Lp 𝕜 1 volume)
  refine ⟨gm, ?_, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, (avgProjLp 𝕜 M hM hLp).2⟩⟩⟩
  have hgm_dist : dist gm hLp < ε / 2 := by
    rw [dist_comm, dist_eq_norm, L1.norm_eq_integral_norm]
    have hgm_ae :
        (gm : unitInterval → 𝕜) =ᵐ[volume] fun t : unitInterval ↦
          ∑ k : Fin M, (partitionInterval M k).indicator
            (fun _ ↦ (∫ s in partitionInterval M k, h s ∂volume) * (M : 𝕜)) t := by
      filter_upwards [finsetSum_smul_partitionIndicatorLp_coeFn 𝕜 M
        (avgCoordsLp 𝕜 M hM hLp).ofLp] with t ht
      change ((avgProjLp 𝕜 M hM hLp : Lp 𝕜 1 volume) : unitInterval → 𝕜) t = _
      rw [coe_avgProjLp_apply]
      change ((∑ j : Fin M, (avgCoordsLp 𝕜 M hM hLp).ofLp j •
        partitionIndicatorLp 𝕜 M j : Lp 𝕜 1 volume) : unitInterval → 𝕜) t = _
      rw [ht]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases htk : t ∈ partitionInterval M k
      · simp only [htk, indicator_of_mem]; congr 1
        exact integral_congr_ae
          (ae_restrict_of_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := 𝕜) volume h))
      · simp [htk]
    have hpt_ae :
        (fun t : unitInterval ↦ ‖((hLp - gm : Lp 𝕜 1 volume) : unitInterval → 𝕜) t‖)
          ≤ᵐ[volume] fun _ : unitInterval ↦ (ε / 4 : ℝ) := by
      filter_upwards [Lp.coeFn_sub hLp gm,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := 𝕜) volume h, hgm_ae] with t hsub hh hgm
      rw [hsub, Pi.sub_apply, hh, hgm]
      obtain ⟨k₀, hk₀⟩ := exists_mem_partitionInterval hM t
      have huniq : ∀ k : Fin M, k ≠ k₀ → t ∉ partitionInterval M k := fun k hk htk ↦
        Set.disjoint_left.mp (pairwise_disjoint_partitionInterval M hk) htk hk₀
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [huniq k hk])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      simp only [hk₀, indicator_of_mem]
      have hht_eq : h t = (∫ _ in partitionInterval M k₀, h t ∂volume) * (M : 𝕜) := by
        rw [setIntegral_const, RCLike.real_smul_eq_coe_mul, volume_real_partitionInterval hM k₀]
        push_cast; field_simp [(Nat.cast_ne_zero.mpr hM.ne' : (M : 𝕜) ≠ 0)]
      have hdiff_eq : h t - (∫ s in partitionInterval M k₀, h s ∂volume) * (M : 𝕜) =
          (∫ s in partitionInterval M k₀, (h t - h s) ∂volume) * (M : 𝕜) := by
        have hint_sub : (∫ _ in partitionInterval M k₀, h t ∂volume) -
            (∫ s in partitionInterval M k₀, h s ∂volume) =
            ∫ s in partitionInterval M k₀, (h t - h s) ∂volume :=
          (integral_sub (integrableOn_const (hs := measure_ne_top volume _))
            (h.integrable volume).integrableOn).symm
        rw [← hint_sub, sub_mul, ← hht_eq]
      rw [hdiff_eq, norm_mul, RCLike.norm_natCast]
      have hint_le : ‖∫ s in partitionInterval M k₀, (h t - h s) ∂volume‖ ≤
          (1 / (M : ℝ)) * (ε / 4) := by
        calc ‖∫ s in partitionInterval M k₀, (h t - h s) ∂volume‖
            ≤ ∫ s in partitionInterval M k₀, ‖h t - h s‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in partitionInterval M k₀, (ε / 4 : ℝ) ∂volume := by
              refine setIntegral_mono_on
                ((integrableOn_const (hs := measure_ne_top volume _)).sub
                  (h.integrable volume).integrableOn).norm
                (integrableOn_const (hs := measure_ne_top volume _))
                (measurableSet_partitionInterval M k₀) fun s hsk ↦ ?_
              have hdist : dist t s < δ := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
                have hlt := partitionInterval_lower_le hk₀
                have hut := partitionInterval_upper_le hM hk₀
                have hls := partitionInterval_lower_le hsk
                have hus := partitionInterval_upper_le hM hsk
                have hstep : ((k₀.1 : ℝ) + 1) / (M : ℝ) - (k₀.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
                  ring
                constructor <;> linarith
              rw [← dist_eq_norm]; exact (hδ hdist).le
          _ = (1 / (M : ℝ)) * (ε / 4) := by
              rw [setIntegral_const, smul_eq_mul, volume_real_partitionInterval hM k₀]
      calc ‖∫ s in partitionInterval M k₀, (h t - h s) ∂volume‖ * (M : ℝ)
          ≤ ((1 / (M : ℝ)) * (ε / 4)) * (M : ℝ) := mul_le_mul_of_nonneg_right hint_le hM_pos.le
        _ = ε / 4 := by field_simp [hM_pos.ne']
    calc ∫ t : unitInterval, ‖((hLp - gm : Lp 𝕜 1 volume) : unitInterval → 𝕜) t‖
        ≤ ∫ _ : unitInterval, (ε / 4 : ℝ) :=
          integral_mono_ae ((L1.integrable_coeFn _).norm) (integrable_const _) hpt_ae
      _ = ε / 4 := by rw [integral_const, probReal_univ, one_smul]
      _ < ε / 2 := by linarith
  have hfh' : dist f hLp < ε / 2 := hfh
  have htri : dist gm f ≤ dist gm hLp + dist hLp f := dist_triangle gm hLp f
  rw [dist_comm hLp f] at htri
  simp only [Metric.mem_ball]
  linarith

end Density


end Papers.arxiv_2604_10771
