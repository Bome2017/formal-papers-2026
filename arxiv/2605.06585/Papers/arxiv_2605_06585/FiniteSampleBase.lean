module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BoundedWassersteinTail
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2605_06585.Core

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Lifted Ambient Dimension, Volumetric Covering, Pushforward Stability, and Pointwise Radius

Formalizes the finite-sample concentration building blocks for Ranjan, Park, and Stellato
(*Learning Distributionally Robust First-Order Methods for Convex Optimization*,
`arXiv:2605.06585v2`, Appendix B.1):

1. **Exact lifted dimension**: `liftedSpaceDim`, `four_le_liftedSpaceDim`,
   `three_le_liftedSpaceDim`, `finrank_symmFrobenius`, `finrank_liftedSpace`, and
   `three_le_finrank_liftedSpace` (`q = (K + 2)(K + 3) / 2 + (K + 1) ≥ 4 ≥ 3`).
2. **Volumetric covering bound**: `coveringNumber_le_volumetric` and `exists_finset_cover_card_le`
   bounding internal `δ`-nets of compact subsets `Θ ⊆ E_Θ` by `(2 * diam(Θ) / δ + 1) ^ dim(E_Θ)`.
3. **Pushforward `1`-Wasserstein stability**: `wassersteinEDist_map_le_of_norm_sub_le` and
   `wassersteinEDist_liftedEmpMeasure_le_of_norm_sub_le`.
4. **Single-parameter finite-sample radius and concentration**: `thetaRadius`, `thetaRadius_def`,
   `thetaRadius_of_ge`, `thetaRadius_of_lt`, `thetaRadius_pos`, `thetaRadius_anti_beta`,
   `measurableSet_droBall_event`, and `lem_theta_radius` (Appendix B.1, Lemma 5).

## Main declarations

- `liftedSpaceDim`, `liftedSpaceDim_def`, `four_le_liftedSpaceDim`, `three_le_liftedSpaceDim`,
  `finrank_symmFrobenius`, `finrank_liftedSpace`, `three_le_finrank_liftedSpace`.
- `coveringNumber_le_volumetric`, `exists_finset_cover_card_le`.
- `wassersteinEDist_map_le_of_norm_sub_le`, `wassersteinEDist_liftedEmpMeasure_le_of_norm_sub_le`.
- `thetaRadius`, `thetaRadius_def`, `thetaRadius_of_ge`, `thetaRadius_of_lt`, `thetaRadius_pos`,
  `thetaRadius_anti_beta`, `measurableSet_droBall_event`, `lem_theta_radius`.

## Source correspondence

- `arXiv:2605.06585v2`, Appendix B.1 Lemma 4 (`lem:theta-radius`,
  `eq:finite-sample-radius`) and Appendix B.1:
  `liftedSpaceDim`, `finrank_symmFrobenius`, `finrank_liftedSpace`, `three_le_finrank_liftedSpace`,
  `coveringNumber_le_volumetric`, `exists_finset_cover_card_le`,
  `wassersteinEDist_map_le_of_norm_sub_le`, `wassersteinEDist_liftedEmpMeasure_le_of_norm_sub_le`,
  `thetaRadius`, `thetaRadius_of_ge`, `thetaRadius_of_lt`, `thetaRadius_pos`,
  `thetaRadius_anti_beta`, `measurableSet_droBall_event`, `lem_theta_radius`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_06585

open Bornology Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Pointwise

/-! ### 1. Exact ambient dimension of `LiftedSpace K` -/

section LiftedDimension

/-- Ambient real vector-space dimension `q = (K + 2)(K + 3) / 2 + (K + 1)` of
`LiftedSpace K = SymmFrobenius (Fin (K + 2)) ×_2 EuclideanSpace ℝ (Fin (K + 1))`. -/
def liftedSpaceDim (K : ℕ) : ℕ :=
  (K + 2) * (K + 3) / 2 + (K + 1)

theorem liftedSpaceDim_def (K : ℕ) :
    liftedSpaceDim K = (K + 2) * (K + 3) / 2 + (K + 1) := by
  rw [liftedSpaceDim]

/-- For every horizon `K : ℕ`, `4 ≤ liftedSpaceDim K`. -/
theorem four_le_liftedSpaceDim (K : ℕ) : 4 ≤ liftedSpaceDim K := by
  rw [liftedSpaceDim_def]
  have hmul : 6 ≤ (K + 2) * (K + 3) := by nlinarith
  omega

/-- For every horizon `K : ℕ`, `3 ≤ liftedSpaceDim K`. -/
theorem three_le_liftedSpaceDim (K : ℕ) : 3 ≤ liftedSpaceDim K :=
  (by decide : 3 ≤ 4).trans (four_le_liftedSpaceDim K)

private def symmUpperTriEquiv (m : ℕ) :
    Matrix.SymmFrobenius (Fin m) ≃ₗ[ℝ] ({p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) :=
  let mkMat (f : {p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
  have hsymm : ∀ f, (mkMat f).IsSymm := fun f ↦ by
    ext i j
    simp only [mkMat, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
    · obtain rfl := le_antisymm hij hji; simp
    · simp [hij, hji]
    · simp [hij, hji]
    · exact False.elim (hji (le_of_not_ge hij))
  { toFun := fun X p ↦ X.toMatrix p.1.1 p.1.2
    map_add' := fun _ _ ↦ by ext p; simp
    map_smul' := fun _ _ ↦ by ext p; simp
    invFun := fun f ↦ Matrix.SymmFrobenius.ofIsSymm (mkMat f) (hsymm f)
    left_inv := fun X ↦ by
      ext i j
      simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, mkMat, Matrix.of_apply]
      split_ifs with h
      · rfl
      · exact X.toMatrix_apply_comm j i
    right_inv := fun f ↦ by
      ext ⟨⟨i, j⟩, hij⟩
      dsimp only
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      simp [mkMat, hij] }

private lemma card_upperTri_fin (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) / 2 := by
  let U : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hunion : U ∪ L = Finset.univ := by
    ext p
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : U ∩ L = Finset.univ.image (fun i : Fin m ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, rfl, le_antisymm h1 h2⟩,
      by rintro ⟨k, rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩⟩
  have hswap : U.image Prod.swap = L := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; exact hab, fun hji ↦ ⟨j, i, hji, rfl, rfl⟩⟩
  have hL_eq : L.card = U.card := by
    rw [← hswap, Finset.card_image_of_injective U Prod.swap_injective]
  have hinter_card : (U ∩ L).card = m := by
    rw [hinter, Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hunion_card : (U ∪ L).card = m * m := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter U L
  rw [hunion_card, hinter_card, hL_eq, show m * m + m = m * (m + 1) by ring] at hsum
  have hcard : Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = U.card := by
    simpa [U] using Fintype.card_subtype (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)
  omega

/-- The real vector-space dimension of `Matrix.SymmFrobenius (Fin m)` is `m * (m + 1) / 2`. -/
theorem finrank_symmFrobenius (m : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin m)) = m * (m + 1) / 2 := by
  rw [(symmUpperTriEquiv m).finrank_eq, Module.finrank_pi, card_upperTri_fin]

/-- Exact real dimension of `LiftedSpace K`:
`Module.finrank ℝ (LiftedSpace K) = (K + 2) * (K + 3) / 2 + (K + 1)`. -/
@[simp]
theorem finrank_liftedSpace (K : ℕ) :
    Module.finrank ℝ (LiftedSpace K) = liftedSpaceDim K := by
  let e := WithLp.linearEquiv 2 ℝ
    (Matrix.SymmFrobenius (Fin (K + 2)) × EuclideanSpace ℝ (Fin (K + 1)))
  rw [e.finrank_eq, Module.finrank_prod, finrank_symmFrobenius (K + 2),
    finrank_euclideanSpace_fin, liftedSpaceDim_def]

/-- For every `K : ℕ`, `LiftedSpace K` has real dimension at least `3` (entering the multiscale
`N ^ (-1 / q)` Wasserstein concentration regime). -/
theorem three_le_finrank_liftedSpace (K : ℕ) :
    3 ≤ Module.finrank ℝ (LiftedSpace K) := by
  rw [finrank_liftedSpace]
  exact three_le_liftedSpaceDim K

end LiftedDimension

/-! ### 2. Volumetric covering bound on compact parameter sets -/

section VolumetricCovering

private lemma volume_image_ball_pi {E_Θ : Type*} [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ]
    (e : E_Θ ≃L[ℝ] (Fin (Module.finrank ℝ E_Θ) → ℝ)) (x : E_Θ) {r : ℝ} (hr : 0 < r) :
    volume (e '' Metric.ball x r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E_Θ) * volume (e '' Metric.ball (0 : E_Θ) 1) := by
  have himg : e '' Metric.ball x r = (e x + ·) '' (r • (e '' Metric.ball (0 : E_Θ) 1)) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      refine ⟨r • e (r⁻¹ • (z - x)), ⟨e (r⁻¹ • (z - x)), ⟨r⁻¹ • (z - x), ?_, rfl⟩, rfl⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        exact (inv_mul_lt_iff₀ hr).2 (by simpa using hz)
      · dsimp only; rw [← map_smul, smul_inv_smul₀ hr.ne', map_sub]; abel
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x + r • u, ?_, by simp [map_add, map_smul]⟩
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le]
      nlinarith
  rw [himg, image_add_left, measure_preimage_add,
    MeasureTheory.Measure.addHaar_smul_of_nonneg volume hr.le, Module.finrank_fin_fun]

private lemma card_isSeparated_le_volumetric {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    {δ : ℝ} (hδ : 0 < δ) {F : Finset E_Θ} (hF_sub : (F : Set E_Θ) ⊆ Θ)
    (hF_sep : Metric.IsSeparated (ENNReal.ofReal δ) (F : Set E_Θ)) :
    (F.card : ℝ) ≤ (2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ := by
  have hd_nn : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  rcases F.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀F⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · let d := Module.finrank ℝ E_Θ
    rcases Nat.eq_zero_or_pos d with hd0 | _
    · have _ : Subsingleton E_Θ := (Module.finrank_eq_zero_iff_of_free (R := ℝ) (M := E_Θ)).mp hd0
      have hcard1 : F.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
      change (F.card : ℝ) ≤ (2 * Metric.diam Θ / δ + 1) ^ d; rw [hd0, pow_zero]
      exact_mod_cast hcard1
    · let V := Fin d → ℝ
      let e : E_Θ ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
      let U : Set V := e '' Metric.ball (0 : E_Θ) 1
      have hU_pos : 0 < volume U :=
        (e.toHomeomorph.isOpenMap _ Metric.isOpen_ball).measure_pos volume
          ⟨0, ⟨0, by simp [Metric.mem_ball], map_zero e⟩⟩
      have hU_lt : volume U < ⊤ :=
        ((e : E_Θ →L[ℝ] V).lipschitzWith.isBounded_image Metric.isBounded_ball).measure_lt_top
      have hhalf : 0 < δ / 2 := half_pos hδ
      have hR_pos : 0 < Metric.diam Θ + δ / 2 := by linarith
      have hdisj : (F : Set E_Θ).PairwiseDisjoint (fun x ↦ e '' Metric.ball x (δ / 2)) := by
        intro x hx y hy hxy
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨z, hzx, rfl⟩ ⟨w, hzw, heq⟩
        obtain rfl : z = w := e.injective heq.symm
        have hsep : ENNReal.ofReal δ < edist x y := hF_sep hx hy hxy
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (dist_pos.2 hxy)] at hsep
        rw [Metric.mem_ball, dist_comm] at hzx hzw
        linarith [dist_triangle_right x y z]
      have hmeas : ∀ x ∈ F, MeasurableSet (e '' Metric.ball x (δ / 2)) := fun x _ ↦
        (e.toHomeomorph.isOpenMap _ Metric.isOpen_ball).measurableSet
      have hsub_big : (⋃ x ∈ F, e '' Metric.ball x (δ / 2)) ⊆
          e '' Metric.ball θ₀ (Metric.diam Θ + δ / 2) := by
        rintro _ ht; simp only [Set.mem_iUnion] at ht; obtain ⟨x, hxF, z, hzx, rfl⟩ := ht
        refine Set.mem_image_of_mem e ?_; rw [Metric.mem_ball] at hzx ⊢
        have hx_diam := Metric.dist_le_diam_of_mem hΘ.isBounded (hF_sub hxF) (hF_sub hθ₀F)
        linarith [dist_triangle z x θ₀]
      have hvol_le : ∑ x ∈ F, volume (e '' Metric.ball x (δ / 2)) ≤
          volume (e '' Metric.ball θ₀ (Metric.diam Θ + δ / 2)) := by
        rw [← measure_biUnion_finset hdisj hmeas]; exact measure_mono hsub_big
      have hsum_eq : ∑ x ∈ F, volume (e '' Metric.ball x (δ / 2)) =
          ENNReal.ofReal ((F.card : ℝ) * (δ / 2) ^ d) * volume U := by
        simp_rw [fun x : E_Θ ↦ volume_image_ball_pi e x hhalf, Finset.sum_const, nsmul_eq_mul,
          ← mul_assoc]
        congr 1; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hsum_eq, volume_image_ball_pi e θ₀ hR_pos] at hvol_le
      have hofReal_le := (ENNReal.mul_le_mul_iff_left hU_pos.ne' hU_lt.ne).mp hvol_le
      have hreal_le : (F.card : ℝ) * (δ / 2) ^ d ≤ (Metric.diam Θ + δ / 2) ^ d := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hofReal_le
        rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
      have hdiv_eq : (Metric.diam Θ + δ / 2) / (δ / 2) = 2 * Metric.diam Θ / δ + 1 := by
        field_simp [hδ.ne']
      calc (F.card : ℝ) ≤ (Metric.diam Θ + δ / 2) ^ d / (δ / 2) ^ d :=
            (le_div_iff₀ (pow_pos hhalf d)).2 hreal_le
        _ = ((Metric.diam Θ + δ / 2) / (δ / 2)) ^ d := (div_pow _ _ d).symm
        _ = (2 * Metric.diam Θ / δ + 1) ^ d := by rw [hdiv_eq]

private lemma packingNumber_ne_top_of_isCompact {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    {δ : ℝ} (hδ : 0 < δ) :
    Metric.packingNumber ⟨δ, hδ.le⟩ Θ ≠ ⊤ := by
  let B : ℕ := ⌊(2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ⌋₊
  have hle : Metric.packingNumber ⟨δ, hδ.le⟩ Θ ≤ (B : ℕ∞) := by
    simp only [Metric.packingNumber, iSup_le_iff]; intro C hC_sub hC_sep
    have hC_sep' : Metric.IsSeparated (ENNReal.ofReal δ) C := by
      rw [ENNReal.ofReal_eq_coe_nnreal hδ.le]; exact hC_sep
    by_cases hC_fin : C.Finite
    · classical
      let F : Finset E_Θ := hC_fin.toFinset
      have hF_coe : (F : Set E_Θ) = C := hC_fin.coe_toFinset
      have hcard_nat : F.card ≤ B := Nat.le_floor <| by
        simpa [B] using card_isSeparated_le_volumetric hΘ hδ (hF_coe ▸ hC_sub) (hF_coe ▸ hC_sep')
      rw [← hF_coe, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard_nat
    · exfalso
      have hC_inf : C.Infinite := hC_fin
      obtain ⟨F, hFC, hF_card⟩ := hC_inf.exists_subset_card_eq (B + 1)
      have hcard_real :=
        card_isSeparated_le_volumetric hΘ hδ (hFC.trans hC_sub) (hC_sep'.subset hFC)
      have hlt : (2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ < (B : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hF_card, Nat.cast_add, Nat.cast_one] at hcard_real; linarith
  exact ne_of_lt (hle.trans_lt (ENat.natCast_lt_top B))

/-- **Volumetric internal covering number bound on compact sets.** For any compact subset
`Θ` of a finite-dimensional real normed space `E_Θ` and any radius `δ > 0`,
`Metric.coveringNumber ⟨δ, hδ.le⟩ Θ` is finite and its natural-number value is at most
`(2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ`. -/
theorem coveringNumber_le_volumetric {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    {δ : ℝ} (hδ : 0 < δ) :
    Metric.coveringNumber ⟨δ, hδ.le⟩ Θ ≠ ⊤ ∧
      ((Metric.coveringNumber ⟨δ, hδ.le⟩ Θ).toNat : ℝ) ≤
        (2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ := by
  let δnn : ℝ≥0 := ⟨δ, hδ.le⟩
  have hpack_top : Metric.packingNumber δnn Θ ≠ ⊤ := packingNumber_ne_top_of_isCompact hΘ hδ
  have hcov_le_pack := Metric.coveringNumber_le_packingNumber δnn Θ
  refine ⟨ne_of_lt (hcov_le_pack.trans_lt hpack_top.lt_top), ?_⟩
  let M : Set E_Θ := Metric.maximalSeparatedSet δnn Θ
  have hM_encard : M.encard = Metric.packingNumber δnn Θ :=
    Metric.encard_maximalSeparatedSet hpack_top
  have hM_fin : M.Finite := Set.encard_ne_top_iff.mp (hM_encard ▸ hpack_top)
  classical
  let F : Finset E_Θ := hM_fin.toFinset
  have hF_coe : (F : Set E_Θ) = M := hM_fin.coe_toFinset
  have hF_sep : Metric.IsSeparated (ENNReal.ofReal δ) (F : Set E_Θ) := by
    change Metric.IsSeparated (ENNReal.ofReal (δnn : ℝ)) (F : Set E_Θ)
    rw [ENNReal.ofReal_coe_nnreal, hF_coe]; exact Metric.isSeparated_maximalSeparatedSet
  have hF_card :=
    card_isSeparated_le_volumetric hΘ hδ (hF_coe ▸ Metric.maximalSeparatedSet_subset) hF_sep
  have htoNat_le : (Metric.coveringNumber δnn Θ).toNat ≤ F.card := by
    have henc : Metric.coveringNumber δnn Θ ≤ (F.card : ℕ∞) :=
      hcov_le_pack.trans_eq (by rw [← hM_encard, ← hF_coe, Set.encard_coe_eq_coe_finsetCard])
    exact (ENat.toNat_le_toNat henc (ENat.natCast_ne_top F.card)).trans_eq
      (ENat.toNat_natCast F.card)
  exact (Nat.cast_le.mpr htoNat_le).trans hF_card

/-- **Finite internal `δ`-net bound on compact parameter sets.** Every nonempty compact set
`Θ ⊆ E_Θ` in a finite-dimensional real normed space admits a nonempty finite subset
`C_δ ⊆ Θ` covering `Θ` within norm radius `δ > 0` and satisfying
`(C_δ.card : ℝ) ≤ (2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ`. -/
theorem exists_finset_cover_card_le {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_δ : Finset E_Θ,
      C_δ.Nonempty ∧
      (C_δ : Set E_Θ) ⊆ Θ ∧
      (∀ θ ∈ Θ, ∃ c ∈ C_δ, ‖θ - c‖ ≤ δ) ∧
      (C_δ.card : ℝ) ≤ (2 * Metric.diam Θ / δ + 1) ^ Module.finrank ℝ E_Θ := by
  let δnn : ℝ≥0 := ⟨δ, hδ.le⟩
  obtain ⟨hcov_top, hcov_bd⟩ := coveringNumber_le_volumetric hΘ hδ
  let S : Set E_Θ := Metric.minimalCover δnn Θ
  have hS_fin : S.Finite := Metric.finite_minimalCover
  have hS_cover : Metric.IsCover δnn Θ S := Metric.isCover_minimalCover hcov_top
  classical
  let C_δ : Finset E_Θ := hS_fin.toFinset
  have hC_coe : (C_δ : Set E_Θ) = S := hS_fin.coe_toFinset
  have hC_card : C_δ.card = (Metric.coveringNumber δnn Θ).toNat := by
    have henc : (C_δ.card : ℕ∞) = Metric.coveringNumber δnn Θ := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hC_coe, Metric.encard_minimalCover hcov_top]
    rw [← henc, ENat.toNat_natCast]
  refine ⟨C_δ, Finset.coe_nonempty.mp (hC_coe ▸ hS_cover.nonempty hΘ_ne),
    hC_coe ▸ Metric.minimalCover_subset, fun θ hθ ↦ ?_, hC_card ▸ hcov_bd⟩
  obtain ⟨c, hcS, hdist⟩ := hS_cover hθ
  refine ⟨c, by rwa [← Finset.mem_coe, hC_coe], ?_⟩
  change edist θ c ≤ (δnn : ℝ≥0∞) at hdist
  rw [edist_dist, dist_eq_norm] at hdist
  exact ENNReal.ofReal_le_coe.mp hdist

end VolumetricCovering

/-! ### 3. Pushforward `1`-Wasserstein stability -/

section PushforwardStability

/-- **Pushforward `1`-Wasserstein stability under almost-sure pointwise perturbation.** For any
probability measure `P_inst` on `Ω` with `P_inst Sᶜ = 0` and measurable maps `f₁, f₂ : Ω → E`
satisfying `‖f₁ z - f₂ z‖ ≤ M` on `S`, `W₁(P_inst.map f₁, P_inst.map f₂) ≤ ENNReal.ofReal M`. -/
theorem wassersteinEDist_map_le_of_norm_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P_inst : Measure Ω} [IsProbabilityMeasure P_inst] {S : Set Ω} (hS : P_inst Sᶜ = 0)
    {f₁ f₂ : Ω → E} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {M : ℝ}
    (hbound : ∀ z ∈ S, ‖f₁ z - f₂ z‖ ≤ M) :
    TauCeti.wassersteinEDist 1 (P_inst.map f₁) (P_inst.map f₂) ≤ ENNReal.ofReal M := by
  let π : Measure (E × E) := P_inst.map (fun z ↦ (f₁ z, f₂ z))
  have hπ : TauCeti.IsCoupling π (P_inst.map f₁) (P_inst.map f₂) :=
    ⟨Measure.fst_map_prodMk hf₁ hf₂, Measure.snd_map_prodMk hf₁ hf₂⟩
  have hae : ∀ᵐ z ∂P_inst, edist (f₁ z) (f₂ z) ≤ ENNReal.ofReal M := by
    filter_upwards [ae_iff.mpr hS] with z hz
    rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hbound z hz)
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  calc TauCeti.transportCost (fun q : E × E ↦ edist q.1 q.2) (P_inst.map f₁) (P_inst.map f₂)
      ≤ ∫⁻ q, edist q.1 q.2 ∂π := TauCeti.transportCost_le_lintegral hπ _
    _ = ∫⁻ z, edist (f₁ z) (f₂ z) ∂P_inst := lintegral_map measurable_edist (hf₁.prodMk hf₂)
    _ ≤ ∫⁻ _, ENNReal.ofReal M ∂P_inst := lintegral_mono_ae hae
    _ = ENNReal.ofReal M := by simp

/-- **Empirical `1`-Wasserstein stability under samplewise perturbation.** For any nonempty finite
sample `zHat : ι → Ω` and maps `f₁, f₂ : Ω → E` satisfying `∀ i, ‖f₁ (zHat i) - f₂ (zHat i)‖ ≤ M`,
`W₁(liftedEmpMeasure (f₁ ∘ zHat), liftedEmpMeasure (f₂ ∘ zHat)) ≤ ENNReal.ofReal M`. -/
theorem wassersteinEDist_liftedEmpMeasure_le_of_norm_sub_le {ι Ω E : Type*}
    [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (zHat : ι → Ω) (f₁ f₂ : Ω → E) {M : ℝ}
    (hbound : ∀ i, ‖f₁ (zHat i) - f₂ (zHat i)‖ ≤ M) :
    TauCeti.wassersteinEDist 1
      (liftedEmpMeasure fun i ↦ f₁ (zHat i))
      (liftedEmpMeasure fun i ↦ f₂ (zHat i)) ≤ ENNReal.ofReal M := by
  classical
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
  let W : ι → ι → ℝ := fun i j ↦ if i = j then w i else 0
  let x₁ : ι → E := fun i ↦ f₁ (zHat i)
  let x₂ : ι → E := fun i ↦ f₂ (zHat i)
  have hπ : TauCeti.IsCoupling (MeasureTheory.discreteCouplingMeasure x₁ x₂ W)
      (liftedEmpMeasure x₁) (liftedEmpMeasure x₂) := by
    rw [liftedEmpMeasure_def, liftedEmpMeasure_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure x₁ x₂
      (MeasureTheory.isDiscreteCoupling_diag hw.nonneg)
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  calc TauCeti.transportCost (fun q : E × E ↦ edist q.1 q.2)
        (liftedEmpMeasure x₁) (liftedEmpMeasure x₂)
      ≤ ∫⁻ q, edist q.1 q.2 ∂MeasureTheory.discreteCouplingMeasure x₁ x₂ W :=
        TauCeti.transportCost_le_lintegral hπ _
    _ = ∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x₁ i) (x₂ j) :=
        MeasureTheory.lintegral_discreteCouplingMeasure_of_measurable x₁ x₂ W measurable_edist
    _ = ∑ i, ENNReal.ofReal (w i) * edist (x₁ i) (x₂ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [W]
        · intro j _ hji; simp [W, hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
    _ ≤ ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal M := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ bot_le
        rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hbound i)
    _ = ENNReal.ofReal M := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i),
          hw.sum_eq_one, ENNReal.ofReal_one, one_mul]

end PushforwardStability

/-! ### 4. Single-parameter finite-sample radius and concentration -/

section ThetaRadius

/-- Fixed-`θ` two-regime finite-sample Wasserstein concentration radius on `LiftedSpace K`:
equals `(log(c₁ / β) / (c₂ * N)) ^ (((K + 2)(K + 3) / 2 + (K + 1))⁻¹)` for
`N ≥ log(c₁ / β) / c₂` and `(log(c₁ / β) / (c₂ * N)) ^ (a⁻¹)` for `N < log(c₁ / β) / c₂`. -/
noncomputable def thetaRadius (K : ℕ) (a c₁ c₂ : ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  MeasureTheory.fournierGuillinRadius (liftedSpaceDim K) a c₁ c₂ N β

theorem thetaRadius_def (K : ℕ) (a c₁ c₂ : ℝ) (N : ℕ) (β : ℝ) :
    thetaRadius K a c₁ c₂ N β =
      MeasureTheory.fournierGuillinRadius (liftedSpaceDim K) a c₁ c₂ N β := by rw [thetaRadius]

/-- Large-sample (`log(c₁ / β) / c₂ ≤ N`) branch of `thetaRadius`. -/
@[simp]
theorem thetaRadius_of_ge {K : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β : ℝ}
    (h : Real.log (c₁ / β) / c₂ ≤ (N : ℝ)) :
    thetaRadius K a c₁ c₂ N β =
      (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ ((liftedSpaceDim K : ℝ)⁻¹) := by
  rw [thetaRadius_def, MeasureTheory.fournierGuillinRadius_of_le h]

/-- Small-sample (`N < log(c₁ / β) / c₂`) branch of `thetaRadius`. -/
@[simp]
theorem thetaRadius_of_lt {K : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β : ℝ}
    (h : (N : ℝ) < Real.log (c₁ / β) / c₂) :
    thetaRadius K a c₁ c₂ N β = (Real.log (c₁ / β) / (c₂ * (N : ℝ))) ^ (a⁻¹) := by
  rw [thetaRadius_def, MeasureTheory.fournierGuillinRadius_of_gt h]

/-- Strict positivity of `thetaRadius` for `1 < c₁`, `0 < c₂`, `1 ≤ N`, and `β ∈ (0, 1)`. -/
theorem thetaRadius_pos {K : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hN : 1 ≤ N) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < thetaRadius K a c₁ c₂ N β :=
  MeasureTheory.fournierGuillinRadius_pos hc₁ hc₂ hN hβ

/-- Decreasing the failure probability `0 < β₁ ≤ β₂ < c₁` increases `thetaRadius`. -/
theorem thetaRadius_anti_beta {K : ℕ} {a c₁ c₂ : ℝ} {N : ℕ} {β₁ β₂ : ℝ}
    (ha : 0 < a) (hc₂ : 0 < c₂) (hN : 1 ≤ N)
    (hβ₁ : 0 < β₁) (hβ_le : β₁ ≤ β₂) (hβ₂ : β₂ < c₁) :
    thetaRadius K a c₁ c₂ N β₂ ≤ thetaRadius K a c₁ c₂ N β₁ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcN_pos : 0 < c₂ * (N : ℝ) := mul_pos hc₂ hN_pos
  have hq_pos : (0 : ℝ) < liftedSpaceDim K := by
    exact_mod_cast (by have := three_le_liftedSpaceDim K; omega : 0 < liftedSpaceDim K)
  have hdiv2_gt : 1 < c₁ / β₂ := (one_lt_div (hβ₁.trans_le hβ_le)).2 hβ₂
  have hdiv_le : c₁ / β₂ ≤ c₁ / β₁ :=
    div_le_div_of_nonneg_left (hβ₁.trans (hβ_le.trans_lt hβ₂)).le hβ₁ hβ_le
  have hlog_pos2 : 0 < Real.log (c₁ / β₂) := Real.log_pos hdiv2_gt
  have hlog_le : Real.log (c₁ / β₂) ≤ Real.log (c₁ / β₁) :=
    Real.log_le_log (zero_lt_one.trans hdiv2_gt) hdiv_le
  let u₂ : ℝ := Real.log (c₁ / β₂) / (c₂ * (N : ℝ))
  let u₁ : ℝ := Real.log (c₁ / β₁) / (c₂ * (N : ℝ))
  have hu₂_pos : 0 < u₂ := div_pos hlog_pos2 hcN_pos
  have hu_le : u₂ ≤ u₁ := div_le_div_of_nonneg_right hlog_le hcN_pos.le
  by_cases h1 : Real.log (c₁ / β₁) / c₂ ≤ (N : ℝ)
  · have h2 := (div_le_div_of_nonneg_right hlog_le hc₂.le).trans h1
    rw [thetaRadius_of_ge h2, thetaRadius_of_ge h1]
    exact Real.rpow_le_rpow hu₂_pos.le hu_le (inv_nonneg.2 hq_pos.le)
  · push Not at h1
    have hu₁_gt1 : 1 < u₁ := by
      dsimp [u₁]; rw [one_lt_div hcN_pos]; exact (lt_div_iff₀' hc₂).1 h1
    rw [thetaRadius_of_lt h1]
    by_cases h2 : Real.log (c₁ / β₂) / c₂ ≤ (N : ℝ)
    · rw [thetaRadius_of_ge h2]
      have hu₂_le1 : u₂ ≤ 1 := by
        dsimp [u₂]; rw [div_le_one hcN_pos]; exact (div_le_iff₀' hc₂).1 h2
      exact (Real.rpow_le_one hu₂_pos.le hu₂_le1 (inv_nonneg.2 hq_pos.le)).trans
        (Real.one_lt_rpow hu₁_gt1 (inv_pos.2 ha)).le
    · push Not at h2; rw [thetaRadius_of_lt h2]
      exact Real.rpow_le_rpow hu₂_pos.le hu_le (inv_nonneg.2 ha.le)

private lemma wassersteinEDist_liftedEmpMeasure_ne_top_of_closedBall {ι : Type*}
    [Fintype ι] [Nonempty ι] {K : ℕ} {R : ℝ} {μ : Measure (LiftedSpace K)}
    [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall 0 R)ᶜ = 0)
    (x : ι → LiftedSpace K) :
    TauCeti.wassersteinEDist 1 μ (liftedEmpMeasure x) ≠ ⊤ := by
  let R' : ℝ := max R (∑ i, ‖x i‖)
  have hμ' : μ (Metric.closedBall 0 R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall
      (le_max_left _ _))) hμ
  have hx' : ∀ i, x i ∈ Metric.closedBall 0 R' := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  rw [TauCeti.wassersteinEDist_comm measurable_edist, liftedEmpMeasure_def]
  exact ne_of_lt ((MeasureTheory.wassersteinEDist_emp_le_two_mul_of_mem_closedBall hμ' hx').trans_lt
    ENNReal.ofReal_lt_top)

private lemma lipschitzWith_wassersteinEDist_liftedEmpMeasure_toReal {ι : Type*}
    [Fintype ι] [Nonempty ι] {K : ℕ} {R : ℝ} {μ : Measure (LiftedSpace K)}
    [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) :
    LipschitzWith 1 (fun x : ι → LiftedSpace K ↦
      (TauCeti.wassersteinEDist 1 μ (liftedEmpMeasure x)).toReal) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hx_fin := wassersteinEDist_liftedEmpMeasure_ne_top_of_closedBall hμ x
  have hy_fin := wassersteinEDist_liftedEmpMeasure_ne_top_of_closedBall hμ y
  have hxy_le : TauCeti.wassersteinEDist 1 (liftedEmpMeasure x) (liftedEmpMeasure y) ≤
      ENNReal.ofReal ‖x - y‖ :=
    wassersteinEDist_liftedEmpMeasure_le_of_norm_sub_le id x y fun i ↦
      norm_le_pi_norm (x - y) i
  have hyx_le : TauCeti.wassersteinEDist 1 (liftedEmpMeasure y) (liftedEmpMeasure x) ≤
      ENNReal.ofReal ‖x - y‖ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hxy_le
  have _ := isProbabilityMeasure_liftedEmpMeasure x
  have _ := isProbabilityMeasure_liftedEmpMeasure y
  have htri : ∀ a b : ι → LiftedSpace K, IsProbabilityMeasure (liftedEmpMeasure b) →
      TauCeti.wassersteinEDist 1 μ (liftedEmpMeasure b) ≠ ⊤ →
      TauCeti.wassersteinEDist 1 (liftedEmpMeasure b) (liftedEmpMeasure a) ≤
        ENNReal.ofReal ‖x - y‖ →
      (TauCeti.wassersteinEDist 1 μ (liftedEmpMeasure a)).toReal ≤
        (TauCeti.wassersteinEDist 1 μ (liftedEmpMeasure b)).toReal + ‖x - y‖ :=
    fun a b _ hb_fin hba ↦ by
      have h := (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ
        (liftedEmpMeasure b) (liftedEmpMeasure a)).trans (add_le_add_right hba _)
      have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb_fin, ENNReal.ofReal_ne_top⟩) h
      rwa [ENNReal.toReal_add hb_fin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (norm_nonneg _)] at hm
  exact abs_le.mpr ⟨by linarith [htri y x inferInstance hx_fin hxy_le],
    by linarith [htri x y inferInstance hy_fin hyx_le]⟩

/-- **Measurability of the fixed-parameter Wasserstein ambiguity-ball event.** For any `N ≥ 1`,
`r ≥ 0`, probability measure `P_inst` supported on `Z` (`P_inst Zᶜ = 0`), measurable set
`Ξ ⊆ LiftedSpace K`, and measurable lifted map `A_θ : Ω → LiftedSpace K` mapping `Z` into
`Ξ ∩ Metric.closedBall 0 R`, the event `{zHat : Fin N → Ω | P_inst.map A_θ ∈ droBall Ξ ... r}`
is measurable on `Fin N → Ω`. -/
theorem measurableSet_droBall_event {Ω : Type*} [MeasurableSpace Ω]
    {P_inst : Measure Ω} [IsProbabilityMeasure P_inst] {Z : Set Ω} (hZ : P_inst Zᶜ = 0)
    {K N : ℕ} (hN : 1 ≤ N) {R : ℝ} {Ξ : Set (LiftedSpace K)}
    (hΞ : MeasurableSet Ξ) {A_θ : Ω → LiftedSpace K} (hA_meas : Measurable A_θ)
    (hA_supp : ∀ z ∈ Z, A_θ z ∈ Ξ ∩ Metric.closedBall 0 R) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet {zHat : Fin N → Ω |
      P_inst.map A_θ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ A_θ (zHat i)) r} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let μ : Measure (LiftedSpace K) := P_inst.map A_θ
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  have hμ_Ξ : μ Ξᶜ = 0 := by
    rw [Measure.map_apply hA_meas hΞ.compl]
    exact measure_mono_null (fun z hz ↦ not_imp_not.2 (fun hZz ↦ (hA_supp z hZz).1) hz) hZ
  have hμ_ball : μ (Metric.closedBall 0 R)ᶜ = 0 := by
    rw [Measure.map_apply hA_meas Metric.isClosed_closedBall.measurableSet.compl]
    exact measure_mono_null (fun z hz ↦ not_imp_not.2 (fun hZz ↦ (hA_supp z hZz).2) hz) hZ
  let Φ : (Fin N → Ω) → (Fin N → LiftedSpace K) := fun zHat i ↦ A_θ (zHat i)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hA_meas.comp (measurable_pi_apply i)
  let g : (Fin N → LiftedSpace K) → ℝ :=
    fun x ↦ (TauCeti.wassersteinEDist 1 μ (liftedEmpMeasure x)).toReal
  have hg_meas : Measurable g :=
    (lipschitzWith_wassersteinEDist_liftedEmpMeasure_toReal hμ_ball).continuous.measurable
  have heq : {zHat : Fin N → Ω |
      μ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ A_θ (zHat i)) r} = (g ∘ Φ) ⁻¹' Set.Iic r := by
    ext zHat
    simp only [Set.mem_ofPred_eq, mem_droBall_iff, hμ_prob, hμ_Ξ, true_and, Set.mem_preimage,
      Function.comp_apply, Set.mem_Iic, g, Φ]
    have hfin := wassersteinEDist_liftedEmpMeasure_ne_top_of_closedBall hμ_ball
      (fun i ↦ A_θ (zHat i))
    exact ⟨fun h ↦ by
        simpa [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h,
      fun h ↦ by simpa [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal h⟩
  exact heq ▸ measurableSet_Iic.preimage (hg_meas.comp hΦ_meas)

/-- **Fixed-parameter finite-sample ambiguity-ball coverage.** For any `N ≥ 1`, `a > 0`, `R ≥ 0`,
`β ∈ (0, 1)`, probability measure `P_inst` supported on `Z` (`P_inst Zᶜ = 0`), measurable set
`Ξ ⊆ LiftedSpace K`, and measurable lifted algorithm map `A_θ : Ω → LiftedSpace K` mapping `Z`
into `Ξ ∩ Metric.closedBall 0 R`, the pushforward distribution `P_inst.map A_θ` lies in the
`1`-Wasserstein ambiguity ball `droBall Ξ (liftedEmpMeasure (A_θ ∘ zHat)) (thetaRadius ...)` with
`P_inst^N`-probability at least `1 - β`. -/
theorem lem_theta_radius {Ω : Type*} [MeasurableSpace Ω] {P_inst : Measure Ω}
    [IsProbabilityMeasure P_inst] {Z : Set Ω} (hZ : P_inst Zᶜ = 0)
    {K N : ℕ} (hN : 1 ≤ N) {a R β : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {Ξ : Set (LiftedSpace K)} (hΞ : MeasurableSet Ξ)
    {A_θ : Ω → LiftedSpace K} (hA_meas : Measurable A_θ)
    (hA_supp : ∀ z ∈ Z, A_θ z ∈ Ξ ∩ Metric.closedBall 0 R) :
    let c₁ := MeasureTheory.fournierGuillinConstOne
    let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
    0 < thetaRadius K a c₁ c₂ N β ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → Ω |
          P_inst.map A_θ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ A_θ (zHat i))
            (thetaRadius K a c₁ c₂ N β)} ∧
      1 - β ≤
        (Measure.pi fun _ : Fin N ↦ P_inst).real {zHat : Fin N → Ω |
          P_inst.map A_θ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ A_θ (zHat i))
            (thetaRadius K a c₁ c₂ N β)} := by
  intro c₁ c₂
  have hc₁ : 1 < c₁ := MeasureTheory.one_lt_fournierGuillinConstOne
  have hc₂ : 0 < c₂ :=
    MeasureTheory.fournierGuillinConstTwo_pos (LiftedSpace K) (three_le_finrank_liftedSpace K) hR
  have hr_pos : 0 < thetaRadius K a c₁ c₂ N β := thetaRadius_pos hc₁ hc₂ hN hβ
  let μ : Measure (LiftedSpace K) := P_inst.map A_θ
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  have hμ_Ξ : μ Ξᶜ = 0 := by
    rw [Measure.map_apply hA_meas hΞ.compl]
    exact measure_mono_null (fun z hz ↦ not_imp_not.2 (fun hZz ↦ (hA_supp z hZz).1) hz) hZ
  have hμ_ball : μ (Metric.closedBall 0 R)ᶜ = 0 := by
    rw [Measure.map_apply hA_meas Metric.isClosed_closedBall.measurableSet.compl]
    exact measure_mono_null (fun z hz ↦ not_imp_not.2 (fun hZz ↦ (hA_supp z hZz).2) hz) hZ
  let P_N : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P_inst
  let X : Fin N → (Fin N → Ω) → LiftedSpace K := fun i zHat ↦ A_θ (zHat i)
  have hX_meas : ∀ i, AEMeasurable (X i) P_N := fun i ↦
    (hA_meas.comp (measurable_pi_apply i)).aemeasurable
  have hX_indep : iIndepFun X P_N :=
    (iIndepFun_pi fun _ : Fin N ↦ aemeasurable_id).comp (fun _ ↦ A_θ) (fun _ ↦ hA_meas)
  have hX_law : ∀ i, Measure.map (X i) P_N = μ := fun i ↦ by
    change Measure.map (A_θ ∘ Function.eval i) P_N = P_inst.map A_θ
    rw [← Measure.map_map hA_meas (measurable_pi_apply i),
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P_inst) i).map_eq]
  have htail := MeasureTheory.measureReal_wassersteinEDist_emp_le_fournierGuillinRadius_ge
    (three_le_finrank_liftedSpace K) hR ha hμ_ball hN hX_meas hX_indep hX_law hβ
  rw [finrank_liftedSpace K, ← thetaRadius_def] at htail
  have hevent_eq :
      {zHat : Fin N → Ω |
        TauCeti.wassersteinEDist 1 (MeasureTheory.uniformProbMeasure fun i ↦ X i zHat) μ ≤
          ENNReal.ofReal (thetaRadius K a c₁ c₂ N β)} =
      {zHat : Fin N → Ω |
        μ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ A_θ (zHat i)) (thetaRadius K a c₁ c₂ N β)} := by
    ext zHat
    simp only [Set.mem_ofPred_eq, mem_droBall_iff, hμ_prob, hμ_Ξ, true_and, liftedEmpMeasure_def,
      X]
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
  rw [hevent_eq] at htail
  have hmeas_le : ENNReal.ofReal (1 - β) ≤ P_N {zHat : Fin N → Ω |
      μ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ A_θ (zHat i)) (thetaRadius K a c₁ c₂ N β)} := by
    have h := ENNReal.ofReal_le_ofReal htail
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_N _)] at h
  exact ⟨hr_pos, hmeas_le, htail⟩

end ThetaRadius

end Papers.arxiv_2605_06585

end
