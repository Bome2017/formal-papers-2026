module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand

import PaperLib.Analysis.BoundedDeformation.Operations
import PaperLib.Analysis.BoundedVariation.TruncationLebesgue
import Papers.arxiv_2610_14321.MeasureHelpers
import Papers.arxiv_2610_14321.ScalarBVBridge
import Papers.arxiv_2610_14321.SmoothEulerLagrange
import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Dyadic Staircase Truncation and Scalar `BV_loc` Band Decomposition

This module constructs the finite dyadic-band piecewise-linear approximation of `t ↦ 1 / t` on
`[1, 2^m]` and its induced `BV_loc` band/tail decomposition `1 + ∑_{k=1}^m bandFn u k + tailFn u m`
for `u : ℝ² → ℝ¹` with `u x 0 ≥ 1`, establishing exact additivity of both the singular variation
measures `singularGradVar Ω` (`TauCeti.singularPart_variationMeasure_max_min_const_add_max_const`)
and the absolutely continuous gradients `acGrad Ω` for Theorem 3.1 of Bildhauer–Fuchs
(`arXiv:2610.14321`).

## Main declarations

* `Papers.«arxiv-2610.14321».dyadicLevel`, `dyadicWeight`, `bandVal`, `tailVal`,
  `bandMassSum`, `weightVal`: scalar dyadic staircase building blocks and bounds.
* `Papers.«arxiv-2610.14321».bandFn`, `tailFn`: `ℝ¹`-valued band and tail truncations.
* `Papers.«arxiv-2610.14321».singularGradVar_band_sum_add_tail`,
  `Papers.«arxiv-2610.14321».acGrad_eq_band_sum_add_tail`: exact additivity of singular total
  variation and absolutely continuous gradients across dyadic bands.

## Source correspondence

Read against `main.tex`: Section `3`, Theorem `3.1` (lines
180–198).
-/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section PrivateHelpers

private lemma coe_ae_to_restrict {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hcoe : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω, P x.1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), P x := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  have hmap : ∀ᵐ x ∂(MeasureTheory.volumeΩ Ω).map Subtype.val, ∀ hx : x ∈ Ω, P x := by
    rw [hincl.ae_map_iff]
    filter_upwards [hcoe] with x hx _
    exact hx
  rw [MeasureTheory.map_subtype_val_volumeΩ Ω, ae_restrict_iff' Ω.isOpen.measurableSet] at hmap
  filter_upwards [hmap] with x hx hmem
  exact hx hmem hmem

private lemma abs_matrix_entry_le_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin m) (k : Fin n) : |M j k| ≤ ‖M‖ := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j' : Fin n, |M i j'| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (M j k) ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, Real.rpow_two]
    refine le_trans ?_ (Real.sq_sqrt hnonneg).ge
    simp only [sq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  exact (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using hsq) (norm_nonneg M)).2

private lemma integrable_coe_volumeΩ {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IntegrableOn g Ω volume) :
    Integrable (fun x : Ω ↦ g x.1) (MeasureTheory.volumeΩ Ω) := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at hg
  exact hincl.integrable_map_iff.1 hg

private lemma integrable_finset_sum_vec {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} (s : Finset ι) (F : ι → α → E)
    (hF : ∀ i ∈ s, Integrable (F i) ν) :
    Integrable (∑ i ∈ s, F i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma matrixTranspose_add_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ₁ μ₂ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    (μ₁ + μ₂).matrixTranspose = μ₁.matrixTranspose + μ₂.matrixTranspose := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [VectorMeasure.matrixEntry_matrixTranspose, VectorMeasure.matrixEntry_add,
    VectorMeasure.matrixEntry_add, VectorMeasure.matrixEntry_matrixTranspose,
    VectorMeasure.matrixEntry_matrixTranspose]

private lemma matrixEntry_finsetSum {α : Type*} [MeasurableSpace α] {N n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (j : Fin N) (k : Fin n) :
    (∑ i ∈ s, f i).matrixEntry j k = ∑ i ∈ s, (f i).matrixEntry j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorMeasure.matrixEntry_add, ih]

private lemma withDensityᵥ_finsetSum {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) (s : Finset ι) (F : ι → α → E)
    (hF : ∀ i ∈ s, Integrable (F i) ν) :
    (∑ i ∈ s, ν.withDensityᵥ (F i)) = ν.withDensityᵥ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [withDensityᵥ_zero]
  | insert a s ha ih =>
      have hFa : Integrable (F a) ν := hF a (Finset.mem_insert_self a s)
      have hFs : Integrable (∑ i ∈ s, F i) ν :=
        integrable_finset_sum_vec s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        withDensityᵥ_add hFa hFs]

private lemma mutuallySingular_finsetSum_signed {α : Type*} [MeasurableSpace α]
    {ι : Type*} (t : Finset ι) (σ : ι → SignedMeasure α) (ν : Measure α)
    (hσ : ∀ i ∈ t, σ i ⟂ᵥ ν.toENNRealVectorMeasure) :
    (∑ i ∈ t, σ i) ⟂ᵥ ν.toENNRealVectorMeasure := by
  classical
  rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  have hsum : (∑ i ∈ t, (σ i).variation) ⟂ₘ ν := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        have ha_sing := hσ a (Finset.mem_insert_self a t)
        rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
          VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at ha_sing
        exact ha_sing.add_left (ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))
  exact hsum.mono (VectorMeasure.variation_finsetSum_le t σ) le_rfl

private lemma mutuallySingular_add_signed {α : Type*} [MeasurableSpace α]
    {σ₁ σ₂ : SignedMeasure α} {ν : Measure α}
    (h1 : σ₁ ⟂ᵥ ν.toENNRealVectorMeasure) (h2 : σ₂ ⟂ᵥ ν.toENNRealVectorMeasure) :
    (σ₁ + σ₂) ⟂ᵥ ν.toENNRealVectorMeasure := by
  rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h1 h2 ⊢
  exact (h1.add_left h2).mono VectorMeasure.variation_add_le le_rfl

end PrivateHelpers

public section

/-- Dyadic threshold `2 ^ k` used in the piecewise-linear truncation of `1 / t`. -/
def dyadicLevel (k : ℕ) : ℝ := (2 : ℝ) ^ k

/-- Weight `(2^{k - 1} * 2^k)⁻¹` on the `k`-th dyadic band `(2^{k-1}, 2^k]`. -/
def dyadicWeight (k : ℕ) : ℝ := (dyadicLevel (k - 1) * dyadicLevel k)⁻¹

/-- Definitional equality expanding `dyadicLevel`. -/
theorem dyadicLevel_def (k : ℕ) : dyadicLevel k = (2 : ℝ) ^ k := by
  unfold dyadicLevel; rfl

/-- Definitional equality expanding `dyadicWeight`. -/
theorem dyadicWeight_def (k : ℕ) :
    dyadicWeight k = (dyadicLevel (k - 1) * dyadicLevel k)⁻¹ := by
  unfold dyadicWeight; rfl

/-- Positivity of `dyadicLevel k`. -/
theorem dyadicLevel_pos (k : ℕ) : 0 < dyadicLevel k := by
  rw [dyadicLevel_def]; positivity

/-- `1 ≤ dyadicLevel k` for every `k : ℕ`. -/
theorem one_le_dyadicLevel (k : ℕ) : 1 ≤ dyadicLevel k := by
  rw [dyadicLevel_def]; exact one_le_pow₀ (by norm_num)

/-- Step identity `dyadicLevel (k + 1) = 2 * dyadicLevel k`. -/
theorem dyadicLevel_succ (k : ℕ) : dyadicLevel (k + 1) = 2 * dyadicLevel k := by
  simp [dyadicLevel_def, pow_succ']

/-- Monotonicity of `dyadicLevel`. -/
theorem dyadicLevel_mono : Monotone dyadicLevel := fun _ _ hab ↦ by
  rw [dyadicLevel_def, dyadicLevel_def]
  exact pow_le_pow_right₀ (by norm_num) hab

/-- Positivity of `dyadicWeight k`. -/
theorem dyadicWeight_pos (k : ℕ) : 0 < dyadicWeight k := by
  rw [dyadicWeight_def]
  exact inv_pos.2 (mul_pos (dyadicLevel_pos _) (dyadicLevel_pos _))

/-- `dyadicWeight k ≤ 1 / 2` for `1 ≤ k`. -/
theorem dyadicWeight_le_half {k : ℕ} (hk : 1 ≤ k) : dyadicWeight k ≤ 1 / 2 := by
  have hs0 : 1 ≤ dyadicLevel (k - 1) := one_le_dyadicLevel (k - 1)
  have hs1 : 2 ≤ dyadicLevel k := by
    have h1 : (2 : ℝ) ^ 1 ≤ dyadicLevel k := pow_le_pow_right₀ (by norm_num) hk
    simpa [dyadicLevel_def] using h1
  rw [dyadicWeight_def, inv_eq_one_div,
    div_le_div_iff₀ (mul_pos (dyadicLevel_pos _) (dyadicLevel_pos _)) (by norm_num)]
  nlinarith

/-- Telescoping band weight product `w_k * (s_k - s_{k-1}) = s_{k-1}⁻¹ - s_k⁻¹`. -/
theorem dyadicWeight_mul_diff (k : ℕ) :
    dyadicWeight k * (dyadicLevel k - dyadicLevel (k - 1)) =
      (dyadicLevel (k - 1))⁻¹ - (dyadicLevel k)⁻¹ := by
  have ha : dyadicLevel (k - 1) ≠ 0 := (dyadicLevel_pos _).ne'
  have hb : dyadicLevel k ≠ 0 := (dyadicLevel_pos _).ne'
  rw [dyadicWeight_def]
  field_simp

/-- Truncation of `t` onto the `k`-th dyadic band `[2^{k-1}, 2^k]`, shifted to start at `0`. -/
def bandVal (k : ℕ) (t : ℝ) : ℝ :=
  max (min t (dyadicLevel k)) (dyadicLevel (k - 1)) - dyadicLevel (k - 1)

/-- Tail truncation `(t - 2^m)_+` above `2^m`. -/
def tailVal (m : ℕ) (t : ℝ) : ℝ :=
  max t (dyadicLevel m) - dyadicLevel m

/-- Total mass `∑_{k=1}^m w_k (2^k - 2^{k-1}) = 1 - 2^{-m}` of the dyadic staircase. -/
def bandMassSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, dyadicWeight k * (dyadicLevel k - dyadicLevel (k - 1))

/-- Piecewise-linear approximation `Φ_m(t)` of `1 / t` on `[1, 2^m]`, vanishing for `t ≥ 2^m`. -/
def weightVal (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    dyadicWeight k * (dyadicLevel k - max (min t (dyadicLevel k)) (dyadicLevel (k - 1)))

/-- Definitional equality expanding `bandVal`. -/
theorem bandVal_def (k : ℕ) (t : ℝ) :
    bandVal k t = max (min t (dyadicLevel k)) (dyadicLevel (k - 1)) - dyadicLevel (k - 1) := by
  unfold bandVal; rfl

/-- Definitional equality expanding `tailVal`. -/
theorem tailVal_def (m : ℕ) (t : ℝ) :
    tailVal m t = max t (dyadicLevel m) - dyadicLevel m := by
  unfold tailVal; rfl

/-- Definitional equality expanding `bandMassSum`. -/
theorem bandMassSum_def (m : ℕ) :
    bandMassSum m =
      ∑ k ∈ Finset.Icc 1 m, dyadicWeight k * (dyadicLevel k - dyadicLevel (k - 1)) := by
  unfold bandMassSum; rfl

/-- Definitional equality expanding `weightVal`. -/
theorem weightVal_def (m : ℕ) (t : ℝ) :
    weightVal m t = ∑ k ∈ Finset.Icc 1 m,
      dyadicWeight k * (dyadicLevel k - max (min t (dyadicLevel k)) (dyadicLevel (k - 1))) := by
  unfold weightVal; rfl

/-- Closed form `bandMassSum m = 1 - (dyadicLevel m)⁻¹`. -/
theorem bandMassSum_eq (m : ℕ) :
    bandMassSum m = 1 - (dyadicLevel m)⁻¹ := by
  induction m with
  | zero => simp [bandMassSum_def, dyadicLevel_def]
  | succ m ih =>
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      simp only [bandMassSum_def] at ih ⊢
      rw [hsub, Finset.sum_insert hnot, ih, dyadicWeight_mul_diff (m + 1), Nat.add_sub_cancel]
      ring

/-- Nonnegativity of `bandVal k t`. -/
theorem bandVal_nonneg {k : ℕ} (t : ℝ) : 0 ≤ bandVal k t :=
  sub_nonneg.2 (le_max_right _ _)

/-- Upper bound `bandVal k t ≤ dyadicLevel k - dyadicLevel (k - 1)`. -/
theorem bandVal_le_diff {k : ℕ} (t : ℝ) :
    bandVal k t ≤ dyadicLevel k - dyadicLevel (k - 1) := by
  rw [bandVal_def]
  have hle : dyadicLevel (k - 1) ≤ dyadicLevel k := dyadicLevel_mono (Nat.sub_le k 1)
  linarith [max_le (min_le_right t (dyadicLevel k)) hle]

/-- Splitting `tailVal m t = bandVal (m + 1) t + tailVal (m + 1) t`. -/
theorem bandVal_add_tailVal_succ (m : ℕ) (t : ℝ) :
    bandVal (m + 1) t + tailVal (m + 1) t = tailVal m t := by
  have hm : dyadicLevel m ≤ dyadicLevel (m + 1) := dyadicLevel_mono (Nat.le_succ m)
  rw [bandVal_def, tailVal_def, tailVal_def, Nat.add_sub_cancel]
  rcases le_total t (dyadicLevel m) with h1 | h1
  · rw [min_eq_left (h1.trans hm), max_eq_right h1, max_eq_right (h1.trans hm)]
    ring
  · rcases le_total t (dyadicLevel (m + 1)) with h2 | h2
    · rw [min_eq_left h2, max_eq_left h1, max_eq_right h2]
      ring
    · rw [min_eq_right h2, max_eq_left hm, max_eq_left h2, max_eq_left h1]
      ring

/-- Telescoping decomposition `1 + ∑_{k=1}^m bandVal k t + tailVal m t = t` for `1 ≤ t`. -/
theorem sum_bandVal_add_tailVal (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 + (∑ k ∈ Finset.Icc 1 m, bandVal k t) + tailVal m t = t := by
  induction m with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero, tailVal_def,
        dyadicLevel_def, pow_zero]
      rw [max_eq_left ht]
      ring
  | succ m ih =>
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsub, Finset.sum_insert hnot]
      linarith [bandVal_add_tailVal_succ m t, ih]

/-- Difference form `weightVal m t = bandMassSum m - ∑ k ∈ Icc 1 m, w_k bandVal k t`. -/
theorem weightVal_eq_bandMassSum_sub (m : ℕ) (t : ℝ) :
    weightVal m t = bandMassSum m - ∑ k ∈ Finset.Icc 1 m, dyadicWeight k * bandVal k t := by
  rw [weightVal_def, bandMassSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bandVal_def]
  ring

/-- Nonnegativity of `weightVal m t`. -/
theorem weightVal_nonneg (m : ℕ) (t : ℝ) : 0 ≤ weightVal m t := by
  rw [weightVal_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (dyadicWeight_pos k).le (sub_nonneg.2 ?_)
  exact max_le (min_le_right _ _) (dyadicLevel_mono (Nat.sub_le k 1))

/-- Vanishing of `weightVal m t` for `dyadicLevel m ≤ t`. -/
theorem weightVal_eq_zero_of_le {m : ℕ} {t : ℝ} (ht : dyadicLevel m ≤ t) :
    weightVal m t = 0 := by
  rw [weightVal_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
  have hk_le : dyadicLevel k ≤ t := (dyadicLevel_mono hkm).trans ht
  have hk_step : dyadicLevel (k - 1) ≤ dyadicLevel k := dyadicLevel_mono (Nat.sub_le k 1)
  rw [min_eq_right hk_le, max_eq_left hk_step, sub_self, mul_zero]

private lemma sum_inv_diff_Icc {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∑ k ∈ Finset.Icc j m, ((dyadicLevel (k - 1))⁻¹ - (dyadicLevel k)⁻¹) =
      (dyadicLevel (j - 1))⁻¹ - (dyadicLevel m)⁻¹ := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · simp
      · have hsub : Finset.Icc j (m + 1) = insert (m + 1) (Finset.Icc j m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc j m := by simp
        rw [hsub, Finset.sum_insert hnot, ih (Nat.lt_succ_iff.1 hlt), Nat.add_sub_cancel]
        ring

/-- Upper bound `weightVal m t ≤ (dyadicLevel (j - 1))⁻¹` when `dyadicLevel (j - 1) < t`. -/
theorem weightVal_le_of_mem_band {m j : ℕ} (hj : j ∈ Finset.Icc 1 m) {t : ℝ}
    (ht_lo : dyadicLevel (j - 1) < t) :
    weightVal m t ≤ (dyadicLevel (j - 1))⁻¹ := by
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
  have hsplit : weightVal m t ≤
      ∑ k ∈ Finset.Icc j m, ((dyadicLevel (k - 1))⁻¹ - (dyadicLevel k)⁻¹) := by
    rw [weightVal_def, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun k ↦ j ≤ k)]
    have hlt_zero : ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ ¬ j ≤ k),
        dyadicWeight k * (dyadicLevel k - max (min t (dyadicLevel k)) (dyadicLevel (k - 1))) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, not_le] at hk
      have hkj : k ≤ j - 1 := Nat.le_sub_one_of_lt hk.2
      have hkt : dyadicLevel k < t := (dyadicLevel_mono hkj).trans_lt ht_lo
      have hstep : dyadicLevel (k - 1) ≤ dyadicLevel k := dyadicLevel_mono (Nat.sub_le k 1)
      rw [min_eq_right hkt.le, max_eq_left hstep, sub_self, mul_zero]
    rw [hlt_zero, add_zero]
    have hfilt_eq : (Finset.Icc 1 m).filter (fun k ↦ j ≤ k) = Finset.Icc j m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc dyadicWeight k * (dyadicLevel k - max (min t (dyadicLevel k)) (dyadicLevel (k - 1)))
        ≤ dyadicWeight k * (dyadicLevel k - dyadicLevel (k - 1)) := by
          gcongr
          · exact (dyadicWeight_pos k).le
          · exact le_max_right _ _
      _ = (dyadicLevel (k - 1))⁻¹ - (dyadicLevel k)⁻¹ := dyadicWeight_mul_diff k
  refine hsplit.trans ?_
  rw [sum_inv_diff_Icc hj1 hjm]
  linarith [inv_pos.2 (dyadicLevel_pos m)]

/-- Exact relation `(dyadicLevel (k - 1))⁻¹ = √2 * √(dyadicWeight k)` for `1 ≤ k`. -/
theorem inv_dyadicLevel_prev_eq_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (dyadicLevel (k - 1))⁻¹ = Real.sqrt 2 * Real.sqrt (dyadicWeight k) := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hs : dyadicLevel k = 2 * dyadicLevel (k - 1) := by
    conv_lhs => rw [← hk_eq, dyadicLevel_succ]
  have hpos : 0 < dyadicLevel (k - 1) := dyadicLevel_pos (k - 1)
  have hw : dyadicWeight k = (2 * (dyadicLevel (k - 1)) ^ 2)⁻¹ := by
    rw [dyadicWeight_def, hs]
    congr 1
    ring
  rw [hw, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    show (2 : ℝ) * (2 * (dyadicLevel (k - 1)) ^ 2)⁻¹ = ((dyadicLevel (k - 1))⁻¹) ^ 2 by
      field_simp]
  exact (Real.sqrt_sq (inv_pos.2 hpos).le).symm

/-- Existence of a dyadic band containing `t ∈ (1, 2^m]`. -/
theorem exists_band_of_gt_one_le {m : ℕ} {t : ℝ} (ht1 : 1 < t) (htm : t ≤ dyadicLevel m) :
    ∃ k ∈ Finset.Icc 1 m, dyadicLevel (k - 1) < t ∧ t ≤ dyadicLevel k := by
  induction m with
  | zero =>
      simp only [dyadicLevel_def, pow_zero] at htm
      linarith
  | succ m ih =>
      by_cases hle : t ≤ dyadicLevel m
      · obtain ⟨k, hk, h1, h2⟩ := ih hle
        exact ⟨k, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1,
          (Finset.mem_Icc.1 hk).2.trans (Nat.le_succ m)⟩, h1, h2⟩
      · refine ⟨m + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos m, le_rfl⟩, ?_, htm⟩
        rw [Nat.add_sub_cancel]
        exact lt_of_not_ge hle

/-- Disjointness of dyadic half-open intervals `(2^{k-1}, 2^k]`. -/
theorem band_disjoint_unique {k₁ k₂ : ℕ} {t : ℝ}
    (h1 : dyadicLevel (k₁ - 1) < t ∧ t ≤ dyadicLevel k₁)
    (h2 : dyadicLevel (k₂ - 1) < t ∧ t ≤ dyadicLevel k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : k₁ ≤ k₂ - 1 := Nat.le_sub_one_of_lt hlt
    exact absurd h2.1 (not_lt.2 (h1.2.trans (dyadicLevel_mono hle)))
  · have hle : k₂ ≤ k₁ - 1 := Nat.le_sub_one_of_lt hlt
    exact absurd h1.1 (not_lt.2 (h2.2.trans (dyadicLevel_mono hle)))

/-- The `k`-th dyadic band truncation of `u : ℝ² → ℝ¹`. -/
def bandFn (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ EuclideanSpace.single 0 (bandVal k (u x 0))

/-- The `m`-th dyadic tail truncation of `u : ℝ² → ℝ¹`. -/
def tailFn (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (m : ℕ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ EuclideanSpace.single 0 (tailVal m (u x 0))

/-- Definitional equality expanding `bandFn`. -/
theorem bandFn_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    bandFn u k x = EuclideanSpace.single 0 (bandVal k (u x 0)) := by
  unfold bandFn; rfl

/-- Definitional equality expanding `tailFn`. -/
theorem tailFn_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    tailFn u m x = EuclideanSpace.single 0 (tailVal m (u x 0)) := by
  unfold tailFn; rfl

/-- Closure of `MemBVLoc` under dyadic band truncation. -/
theorem memBVLoc_bandFn {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MemBVLoc u) (k : ℕ) : MemBVLoc (bandFn u k) := by
  intro Ω hΩ
  have hu₀ : TauCeti.MemBV volume Ω (fun y ↦ u y 0) :=
    (memBVVec_fin_one_iff_memBV Ω u).1 (hu Ω hΩ)
  have hmin := hu₀.min_const hΩ.measure_lt_top.ne (dyadicLevel k)
  have hband := hmin.max_const_sub_const (dyadicLevel_pos (k - 1)).le
  exact (memBVVec_fin_one_iff_memBV Ω (bandFn u k)).2
    ((TauCeti.memBV_congr_ae (ae_of_all _ fun y ↦ by simp [bandFn_def, bandVal_def])).1 hband)

/-- Closure of `MemBVLoc` under dyadic tail truncation. -/
theorem memBVLoc_tailFn {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MemBVLoc u) (m : ℕ) : MemBVLoc (tailFn u m) := by
  intro Ω hΩ
  have hu₀ : TauCeti.MemBV volume Ω (fun y ↦ u y 0) :=
    (memBVVec_fin_one_iff_memBV Ω u).1 (hu Ω hΩ)
  have htail := hu₀.max_const_sub_const (dyadicLevel_pos m).le
  exact (memBVVec_fin_one_iff_memBV Ω (tailFn u m)).2
    ((TauCeti.memBV_congr_ae (ae_of_all _ fun y ↦ by simp [tailFn_def, tailVal_def])).1 htail)

private lemma variation_matrix_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (μ : VectorMeasure Ω (Matrix (Fin 2) (Fin 1) ℝ)) :
    @VectorMeasure.variation _ _ _ _
      (@NormedAddCommGroup.toENormedAddCommMonoid _
        (@instNormedAddCommGroupMatrix 2 1)) _ μ =
      @VectorMeasure.variation _ _ _ _ Matrix.frobeniusENormedAddCommMonoid _ μ := by
  have hen : ∀ M : Matrix (Fin 2) (Fin 1) ℝ,
      @ENorm.eNorm _ (@NormedAddCommGroup.toENormedAddCommMonoid _
        (@instNormedAddCommGroupMatrix 2 1)).toENorm M =
      @ENorm.eNorm _ Matrix.frobeniusENormedAddCommMonoid.toENorm M := fun _ ↦ rfl
  refine le_antisymm ?_ ?_
  · refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_
    rw [hen]
    exact @VectorMeasure.eNorm_measure_le_variation _ _ _ _
      Matrix.frobeniusENormedAddCommMonoid _ μ E
  · refine @VectorMeasure.variation_le_of_forall_eNorm_le _ _ _ _
      Matrix.frobeniusENormedAddCommMonoid _ μ _ fun E _ ↦ ?_
    rw [← hen]
    exact VectorMeasure.eNorm_measure_le_variation μ E

/-- Exact additivity of singular total variation across dyadic bands and tail truncation. -/
theorem singularGradVar_band_sum_add_tail
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MemBVLoc u) (hu_ge : ∀ x, 1 ≤ u x 0) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, singularGradVar Ω (bandFn u k)) + singularGradVar Ω (tailFn u m) =
      singularGradVar Ω u := by
  have hu₀ : TauCeti.MemBV volume Ω (fun y ↦ u y 0) :=
    (memBVVec_fin_one_iff_memBV Ω u).1 (hu Ω hΩ)
  have hloc := hu₀.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
        TauCeti.totalVariationOn volume U (fun y ↦ u y 0) ≠ ⊤ :=
    fun _ _ hK ↦ ⟨Ω, hK, hu₀.totalVariationOn_lt_top.ne⟩
  let ν₀ : Measure Ω := MeasureTheory.volumeΩ Ω
  have hν₀_fin : ν₀ Set.univ < ⊤ := by
    have hmap : ν₀ (Subtype.val ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
        ((MeasureTheory.volumeΩ Ω).map Subtype.val) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Measure.map_apply measurable_subtype_coe Ω.isOpen.measurableSet).symm
    rw [Subtype.coe_preimage_self] at hmap
    rw [hmap, MeasureTheory.map_subtype_val_volumeΩ Ω, Measure.restrict_apply_self]
    exact hΩ.measure_lt_top
  have : IsFiniteMeasure ν₀ := ⟨hν₀_fin⟩
  have hsing_band : ∀ k : ℕ, singularGradVar Ω (bandFn u k) =
      (TauCeti.variationMeasure volume Ω
        (fun y ↦ max (min (u y 0) (dyadicLevel k)) (dyadicLevel (k - 1)))).singularPart ν₀ := by
    intro k
    have hsp := (singularPart_distributionalDeriv_fin_one (memBVLoc_bandFn hu k Ω hΩ)).1
    rw [← MeasureTheory.volumeΩ_def] at hsp
    rw [singularGradVar_def, singularGrad_def, gradMeasure_def, variation_matrix_eq, hsp]
    have heq : (fun y ↦ bandFn u k y 0) =
        fun y ↦ max (min (u y 0) (dyadicLevel k)) (dyadicLevel (k - 1)) -
          dyadicLevel (k - 1) := by
      ext y; simp [bandFn_def, bandVal_def]
    rw [heq, TauCeti.variationMeasure_sub_const]
  have hsing_tail : ∀ k : ℕ, singularGradVar Ω (tailFn u k) =
      (TauCeti.variationMeasure volume Ω
        (fun y ↦ max (u y 0) (dyadicLevel k))).singularPart ν₀ := by
    intro k
    have hsp := (singularPart_distributionalDeriv_fin_one (memBVLoc_tailFn hu k Ω hΩ)).1
    rw [← MeasureTheory.volumeΩ_def] at hsp
    rw [singularGradVar_def, singularGrad_def, gradMeasure_def, variation_matrix_eq, hsp]
    have heq : (fun y ↦ tailFn u k y 0) = fun y ↦ max (u y 0) (dyadicLevel k) - dyadicLevel k := by
      ext y; simp [tailFn_def, tailVal_def]
    rw [heq, TauCeti.variationMeasure_sub_const]
  induction m with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_add]
      have hsp := (singularPart_distributionalDeriv_fin_one (hu Ω hΩ)).1
      rw [← MeasureTheory.volumeΩ_def] at hsp
      rw [hsing_tail 0, singularGradVar_def, singularGrad_def, gradMeasure_def,
        variation_matrix_eq, hsp]
      have hmax : (fun y ↦ max (u y 0) (dyadicLevel 0)) = fun y ↦ u y 0 := by
        ext y; simp [dyadicLevel_def, max_eq_left (hu_ge y)]
      rw [hmax]
  | succ m ih =>
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsub, Finset.sum_insert hnot]
      have hstep : singularGradVar Ω (bandFn u (m + 1)) + singularGradVar Ω (tailFn u (m + 1)) =
          singularGradVar Ω (tailFn u m) := by
        rw [hsing_band (m + 1), hsing_tail (m + 1), hsing_tail m, Nat.add_sub_cancel]
        exact TauCeti.singularPart_variationMeasure_max_min_const_add_max_const hloc hfin ν₀
          (dyadicLevel_mono (Nat.le_succ m))
      calc (singularGradVar Ω (bandFn u (m + 1)) +
              ∑ k ∈ Finset.Icc 1 m, singularGradVar Ω (bandFn u k)) +
            singularGradVar Ω (tailFn u (m + 1))
          = ∑ k ∈ Finset.Icc 1 m, singularGradVar Ω (bandFn u k) +
              (singularGradVar Ω (bandFn u (m + 1)) + singularGradVar Ω (tailFn u (m + 1))) := by
              abel
        _ = ∑ k ∈ Finset.Icc 1 m, singularGradVar Ω (bandFn u k) +
              singularGradVar Ω (tailFn u m) := by rw [hstep]
        _ = singularGradVar Ω u := ih

/-- Pointwise identity `u = 1 + ∑_{k=1}^m bandFn u k + tailFn u m` when `1 ≤ u x 0`. -/
theorem u_eq_one_add_band_sum_add_tail
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu_ge : ∀ x, 1 ≤ u x 0) (m : ℕ) :
    u = (fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1) +
      (∑ k ∈ Finset.Icc 1 m, bandFn u k) + tailFn u m := by
  ext x i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp only [Pi.add_apply, PiLp.add_apply, Finset.sum_apply, WithLp.ofLp_sum, bandFn_def,
    tailFn_def, PiLp.single_apply, Fin.isValue, ↓reduceIte]
  exact (sum_bandVal_add_tailVal m (hu_ge x)).symm

/-- Exact additivity of `acGrad Ω` across dyadic bands and tail truncation. -/
theorem acGrad_eq_band_sum_add_tail
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MemBVLoc u) (hu_ge : ∀ x, 1 ≤ u x 0) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k)) + acGrad Ω (tailFn u m) =ᵐ[volume.restrict Ω]
      acGrad Ω u := by
  have ⟨_, hS_gm⟩ := hasDistributionalDeriv_finsetSum Ω (Finset.Icc 1 m) (bandFn u)
    (fun k _ ↦ memBVLoc_bandFn hu k Ω hΩ)
  have hS_bv : MeasureTheory.MemBVVec Ω (∑ k ∈ Finset.Icc 1 m, bandFn u k) :=
    (hasDistributionalDeriv_finsetSum Ω (Finset.Icc 1 m) (bandFn u)
      (fun k _ ↦ memBVLoc_bandFn hu k Ω hΩ)).1
  have htail_bv := memBVLoc_tailFn hu m Ω hΩ
  have hc_cd : ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := contDiff_const
  have hc_bv := (memBVLoc_of_contDiff hc_cd Ω hΩ)
  have hu_eq := u_eq_one_add_band_sum_add_tail hu_ge m
  have hc_gm : gradMeasure Ω (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    rw [gradMeasure_of_contDiff hc_cd hΩ]
    have hgm0 : (fun x : Ω ↦ gradMatrix (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x.1) = 0 := by
      ext x j k; simp [gradMatrix_apply]
    rw [hgm0]
    ext s hs; simp
  have hgm_u : gradMeasure Ω u =
      (∑ k ∈ Finset.Icc 1 m, gradMeasure Ω (bandFn u k)) + gradMeasure Ω (tailFn u m) := by
    have h1 := MeasureTheory.distributionalDeriv_add (hc_bv.add hS_bv) htail_bv
    have h2 := MeasureTheory.distributionalDeriv_add hc_bv hS_bv
    nth_rw 1 [hu_eq]
    rw [gradMeasure_def, h1, h2, matrixTranspose_add_eq, matrixTranspose_add_eq,
      ← gradMeasure_def, ← gradMeasure_def, ← gradMeasure_def, hc_gm, zero_add, hS_gm]
  have hsum_ac :
      (∑ k ∈ Finset.Icc 1 m, (MeasureTheory.volumeΩ Ω).withDensityᵥ
        (fun x : Ω ↦ acGrad Ω (bandFn u k) x.1)) +
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω (tailFn u m) x.1) =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
        (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1) + acGrad Ω (tailFn u m) x.1) := by
    rw [withDensityᵥ_finsetSum (MeasureTheory.volumeΩ Ω) (Finset.Icc 1 m) _
        (fun k _ ↦ integrable_coe_volumeΩ (integrableOn_acGrad Ω (bandFn u k))),
      ← withDensityᵥ_add (integrable_finset_sum_vec _ _ fun k _ ↦
        integrable_coe_volumeΩ (integrableOn_acGrad Ω (bandFn u k)))
        (integrable_coe_volumeΩ (integrableOn_acGrad Ω (tailFn u m)))]
    congr 1
    ext x j k; simp
  have hgm_decomp : gradMeasure Ω u =
      ((∑ k ∈ Finset.Icc 1 m, singularGrad Ω (bandFn u k)) + singularGrad Ω (tailFn u m)) +
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
          (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1) + acGrad Ω (tailFn u m) x.1) := by
    rw [hgm_u]
    simp_rw [gradMeasure_eq_add Ω]
    rw [Finset.sum_add_distrib, ← hsum_ac]
    abel
  have hF_int : Integrable (fun x : Ω ↦
      (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1) + acGrad Ω (tailFn u m) x.1)
      (MeasureTheory.volumeΩ Ω) := by
    have h1 := (integrable_finset_sum_vec (Finset.Icc 1 m)
      (fun k (x : Ω) ↦ acGrad Ω (bandFn u k) x.1) fun k _ ↦
        integrable_coe_volumeΩ (integrableOn_acGrad Ω (bandFn u k))).add
      (integrable_coe_volumeΩ (integrableOn_acGrad Ω (tailFn u m)))
    exact h1.congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply, Finset.sum_apply])
  have hcoe : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω,
      (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1) + acGrad Ω (tailFn u m) x.1 =
        acGrad Ω u x.1 := by
    have hentry : ∀ (j : Fin 2), ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω,
        (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1 j 0) +
          acGrad Ω (tailFn u m) x.1 j 0 = acGrad Ω u x.1 j 0 := by
      intro j
      have hj_int : Integrable (fun x : Ω ↦
          (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1 j 0) +
            acGrad Ω (tailFn u m) x.1 j 0) (MeasureTheory.volumeΩ Ω) := by
        refine hF_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((Finset.measurable_sum (Finset.Icc 1 m) fun k _ ↦
            ((measurable_acGrad Ω (bandFn u k)).comp
              measurable_subtype_coe).eval_matrix (i := j) (j := 0)).add
            (((measurable_acGrad Ω (tailFn u m)).comp
              measurable_subtype_coe).eval_matrix (i := j) (j := 0))).aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          have h1 := abs_matrix_entry_le_norm
            ((∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1) + acGrad Ω (tailFn u m) x.1) j 0
          simpa only [Matrix.add_apply, Matrix.sum_apply] using h1
      have hsing_entry :
          (((∑ k ∈ Finset.Icc 1 m, singularGrad Ω (bandFn u k)) +
            singularGrad Ω (tailFn u m)).matrixEntry j 0) ⟂ᵥ
            (MeasureTheory.volumeΩ Ω).toENNRealVectorMeasure := by
        rw [VectorMeasure.matrixEntry_add, matrixEntry_finsetSum]
        refine mutuallySingular_add_signed
          (mutuallySingular_finsetSum_signed (Finset.Icc 1 m)
            (fun k ↦ (singularGrad Ω (bandFn u k)).matrixEntry j 0) (MeasureTheory.volumeΩ Ω)
            fun k _ ↦ ?_) ?_
        · rw [matrixEntry_singularGrad]
          exact SignedMeasure.mutuallySingular_singularPart
            ((gradMeasure Ω (bandFn u k)).matrixEntry j 0) (MeasureTheory.volumeΩ Ω)
        · rw [matrixEntry_singularGrad]
          exact SignedMeasure.mutuallySingular_singularPart
            ((gradMeasure Ω (tailFn u m)).matrixEntry j 0) (MeasureTheory.volumeΩ Ω)
      have hsum_entry : (gradMeasure Ω u).matrixEntry j 0 =
          ((∑ k ∈ Finset.Icc 1 m, singularGrad Ω (bandFn u k)) +
            singularGrad Ω (tailFn u m)).matrixEntry j 0 +
            (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
              (∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x.1 j 0) +
                acGrad Ω (tailFn u m) x.1 j 0) := by
        rw [hgm_decomp, VectorMeasure.matrixEntry_add]
        congr 1
        refine (VectorMeasure.matrixEntry_withDensityᵥ hF_int j 0).trans ?_
        congr 1
        ext x; simp only [Matrix.add_apply, Matrix.sum_apply]
      filter_upwards [SignedMeasure.eq_rnDeriv _ _ hj_int hsing_entry hsum_entry] with x hx
      exact hx.trans (acGrad_coe_apply Ω u x j 0).symm
    filter_upwards [eventually_all.2 hentry] with x hx
    ext j k
    obtain rfl : k = 0 := Fin.eq_zero k
    simpa only [Matrix.add_apply, Matrix.sum_apply] using hx j
  refine coe_ae_to_restrict ?_
  filter_upwards [hcoe] with x hx
  simpa only [Pi.add_apply, Finset.sum_apply] using hx

end

end Papers.arxiv_2610_14321

end
