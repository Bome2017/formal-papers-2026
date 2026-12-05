module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_11369.CutoffPhi
public import Papers.arxiv_2610_11369.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Level-Set Derivative Vanishing, 1D Rigidity, and Coordinate Permutations

This module establishes three analytic ingredients for the dimension-reduction proof:

1. Level-set derivative vanishing: for any differentiable function `w` on
   `EuclideanSpace ℝ (Fin n)`, `∂_j w = 0` almost everywhere on `{x | w x = 0}`.
2. Pointwise vanishing of `∇(∂_n u)` everywhere once the weighted Hessian energy
   `(∑_i f_i''(∂_i u) (∂_i ∂_n u)^2) Φ(∂_n u)` vanishes identically.
3. Affine rigidity in dimension `n = 1` and invariance of ellipticity, solutions, asymptotic
   growth, and affine rigidity under coordinate permutations.

## Main declarations

* `Papers.«arxiv-2610.11369».ae_partialDeriv_eq_zero_of_eq_zero`: almost-everywhere vanishing of
  coordinate partial derivatives on zero level sets.
* `Papers.«arxiv-2610.11369».partialDeriv_last_gradient_eq_zero_of_energy_zero`: everywhere
  vanishing of `∇(∂_n u)` from zero weighted Hessian energy.
* `Papers.«arxiv-2610.11369».isAffine_of_dim_one`: 1D base case of affine rigidity.
* `Papers.«arxiv-2610.11369».permutePoint`,
  `Papers.«arxiv-2610.11369».norm_permutePoint`,
  `Papers.«arxiv-2610.11369».isAnisotropicElliptic_comp_perm`,
  `Papers.«arxiv-2610.11369».isEntireSeparableSolution_permute`,
  `Papers.«arxiv-2610.11369».hasGrowthAtInfty_permute`,
  `Papers.«arxiv-2610.11369».isAffineOnEuclidean_permute`,
  `Papers.«arxiv-2610.11369».pMin_comp_perm`,
  `Papers.«arxiv-2610.11369».exists_perm_monotone`: coordinate-permutation invariance and sorting.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:154-157`): coordinate permutation renumbering `(2.4)`
  (`exists_perm_monotone` and invariance lemmas).
* `arXiv:2610.11369` (`Giaquinta.tex:251-263`): level-set argument via Gilbarg–Trudinger
  Lemma 7.7 and continuity (`ae_partialDeriv_eq_zero_of_eq_zero`,
  `partialDeriv_last_gradient_eq_zero_of_energy_zero`).
* `arXiv:2610.11369` (`Giaquinta.tex:278-281`): 1D base step (`isAffine_of_dim_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

section LevelSetDerivative

private lemma exists_nhds_eq_of_eq_zero_of_deriv_ne_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {t : ℝ} (hgt : g t = 0) (hd : deriv g t ≠ 0) :
    ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → g s = 0 → s = t := by
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hg t).hasDerivAt.tendsto_slope_zero
    (|deriv g t| / 2) (half_pos (abs_pos.mpr hd))
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim
  refine ⟨δ, hδ_pos, fun s hs hgs ↦ ?_⟩
  by_contra hne
  have hne0 : s - t ≠ 0 := sub_ne_zero.mpr hne
  have hdist : dist (s - t) 0 < δ := by rwa [dist_zero_right, Real.norm_eq_abs]
  have hslope := hδ hne0 hdist
  have hzero : (s - t)⁻¹ • (g (t + (s - t)) - g t) = 0 := by
    rw [add_sub_cancel, hgs, hgt, sub_self, smul_zero]
  rw [hzero, dist_zero_left, Real.norm_eq_abs] at hslope
  linarith [abs_pos.mpr hd]

private def isolatedPoints (S : Set ℝ) : Set ℝ :=
  {t ∈ S | ∃ δ > 0, ∀ s ∈ S, |s - t| < δ → s = t}

private def isoRatPair (S : Set ℝ) (t : isolatedPoints S) : ℚ × ℚ :=
  let δ := Classical.choose t.2.2
  let hδ_pos : 0 < δ := (Classical.choose_spec t.2.2).1
  let q₁ := Classical.choose (exists_rat_btwn (sub_lt_self t.1 hδ_pos))
  let q₂ := Classical.choose (exists_rat_btwn (lt_add_of_pos_right t.1 hδ_pos))
  (q₁, q₂)

private lemma isoRatPair_spec (S : Set ℝ) (t : isolatedPoints S) :
    t.1 ∈ Set.Ioo ((isoRatPair S t).1 : ℝ) ((isoRatPair S t).2 : ℝ) ∧
      ∀ s ∈ S, s ∈ Set.Ioo ((isoRatPair S t).1 : ℝ) ((isoRatPair S t).2 : ℝ) → s = t.1 := by
  dsimp only [isoRatPair]
  set δ := Classical.choose t.2.2
  have hδ : 0 < δ ∧ ∀ s ∈ S, |s - t.1| < δ → s = t.1 := Classical.choose_spec t.2.2
  have hq₁ := Classical.choose_spec (exists_rat_btwn (sub_lt_self t.1 hδ.1))
  have hq₂ := Classical.choose_spec (exists_rat_btwn (lt_add_of_pos_right t.1 hδ.1))
  refine ⟨⟨hq₁.2, hq₂.1⟩, fun s hs hs_mem ↦ hδ.2 s hs ?_⟩
  rw [abs_lt]
  constructor <;> linarith [hq₁.1, hq₂.2, hs_mem.1, hs_mem.2]

private lemma isoRatPair_injective (S : Set ℝ) : Function.Injective (isoRatPair S) := by
  intro t₁ t₂ heq
  have h1 := (isoRatPair_spec S t₁).1
  rw [heq] at h1
  exact Subtype.ext ((isoRatPair_spec S t₂).2 t₁.1 t₁.2.1 h1)

private lemma volume_isolatedPoints_eq_zero (S : Set ℝ) :
    MeasureTheory.volume (isolatedPoints S) = 0 := by
  have hcnt : Countable (isolatedPoints S) := Function.Injective.countable (isoRatPair_injective S)
  exact (Set.countable_coe_iff.mp hcnt).measure_zero volume

private lemma ae_deriv_eq_zero_of_eq_zero_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), g t = 0 → deriv g t = 0 := by
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun t ht ↦ ?_)
    (volume_isolatedPoints_eq_zero {s : ℝ | g s = 0})
  simp only [Set.mem_ofPred_eq, not_imp] at ht
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_nhds_eq_of_eq_zero_of_deriv_ne_zero hg ht.1 ht.2
  exact ⟨ht.1, δ, hδ_pos, fun s hs hst ↦ hδ s hst hs⟩

private def splitCoordMeasurableEquiv (m : ℕ) (j : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)

private lemma volume_preserving_splitCoordMeasurableEquiv (m : ℕ) (j : Fin (m + 1)) :
    MeasurePreserving (splitCoordMeasurableEquiv m j) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))

private def insertCoord (m : ℕ) (j : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (j.insertNth t y)

private lemma splitCoordMeasurableEquiv_symm_apply (m : ℕ) (j : Fin (m + 1))
    (p : ℝ × (Fin m → ℝ)) :
    (splitCoordMeasurableEquiv m j).symm p = insertCoord m j p.2 p.1 := by
  ext i
  rfl

private lemma insertCoord_eq_add_smul (m : ℕ) (j : Fin (m + 1))
    (y : Fin m → ℝ) (t : ℝ) :
    insertCoord m j y t = insertCoord m j y 0 + t • EuclideanSpace.single j 1 := by
  ext i
  refine Fin.succAboveCases j ?_ (fun k ↦ ?_) i
  · simp [insertCoord]
  · simp [insertCoord, EuclideanSpace.single, Fin.succAbove_ne j k]

private lemma hasDerivAt_insertCoord (m : ℕ) (j : Fin (m + 1))
    (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (insertCoord m j y) (EuclideanSpace.single j 1) t := by
  have heq : insertCoord m j y = fun s ↦ insertCoord m j y 0 + s • EuclideanSpace.single j 1 :=
    funext (insertCoord_eq_add_smul m j y)
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j 1)).const_add
    (insertCoord m j y 0)

private lemma deriv_comp_insertCoord {m : ℕ} {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw : Differentiable ℝ w) (j : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    deriv (fun s ↦ w (insertCoord m j y s)) t =
      partialDeriv (m + 1) j w (insertCoord m j y t) := by
  have hd : HasDerivAt (fun s ↦ w (insertCoord m j y s))
      (fderiv ℝ w (insertCoord m j y t) (EuclideanSpace.single j 1)) t :=
    (hw (insertCoord m j y t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertCoord m j y t)
  rw [hd.deriv, partialDeriv_def]

/-- Level-set derivative vanishing: for any differentiable function
`w : EuclideanSpace ℝ (Fin n) → ℝ` and coordinate `j : Fin n`, `∂_j w(x) = 0` for almost every
`x` in the zero level set `{x | w x = 0}`. -/
theorem ae_partialDeriv_eq_zero_of_eq_zero {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : Differentiable ℝ w) (j : Fin n) :
    ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
      w x = 0 → partialDeriv n j w x = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let e := splitCoordMeasurableEquiv m j
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_splitCoordMeasurableEquiv m j
    have hE_meas : MeasurableSet
        {p : ℝ × (Fin m → ℝ) |
          ¬(w (insertCoord m j p.2 p.1) = 0 →
            partialDeriv (m + 1) j w (insertCoord m j p.2 p.1) = 0)} := by
      have hmeas_ins : Measurable fun p : ℝ × (Fin m → ℝ) ↦ insertCoord m j p.2 p.1 := by
        have heq : (fun p : ℝ × (Fin m → ℝ) ↦ insertCoord m j p.2 p.1) = e.symm :=
          funext fun p ↦ (splitCoordMeasurableEquiv_symm_apply m j p).symm
        rw [heq]
        exact e.symm.measurable
      have hm1 : Measurable fun p : ℝ × (Fin m → ℝ) ↦ w (insertCoord m j p.2 p.1) :=
        hw.continuous.measurable.comp hmeas_ins
      have hm2 : Measurable fun p : ℝ × (Fin m → ℝ) ↦
          partialDeriv (m + 1) j w (insertCoord m j p.2 p.1) :=
        ((measurable_fderiv_apply_const (𝕜 := ℝ) (f := w)
          (EuclideanSpace.single j 1)).comp hmeas_ins)
      have hE_eq :
          {p : ℝ × (Fin m → ℝ) |
            ¬(w (insertCoord m j p.2 p.1) = 0 →
              partialDeriv (m + 1) j w (insertCoord m j p.2 p.1) = 0)} =
          {p : ℝ × (Fin m → ℝ) | w (insertCoord m j p.2 p.1) = 0} ∩
          {p : ℝ × (Fin m → ℝ) |
            partialDeriv (m + 1) j w (insertCoord m j p.2 p.1) = 0}ᶜ := by
        ext p
        simp
      rw [hE_eq]
      exact (measurableSet_eq_fun hm1 measurable_const).inter
        (measurableSet_eq_fun hm2 measurable_const).compl
    have hnull_prod : volume {p : ℝ × (Fin m → ℝ) |
        ¬(w (insertCoord m j p.2 p.1) = 0 →
          partialDeriv (m + 1) j w (insertCoord m j p.2 p.1) = 0)} = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hE_meas,
        lintegral_eq_zero_iff (measurable_measure_prodMk_right hE_meas)]
      filter_upwards [Filter.Eventually.of_forall fun y : Fin m → ℝ ↦
        ae_deriv_eq_zero_of_eq_zero_real
          (hw.comp (fun t ↦ (hasDerivAt_insertCoord m j y t).differentiableAt))] with y hy
      rw [Pi.zero_apply]
      change volume {t : ℝ | ¬(w (insertCoord m j y t) = 0 →
        partialDeriv (m + 1) j w (insertCoord m j y t) = 0)} = 0
      rw [← ae_iff]
      filter_upwards [hy] with t ht
      intro hw0
      have hd0 := ht hw0
      rw [← deriv_comp_insertCoord hw j y t]
      exact hd0
    rw [ae_iff]
    have hpre : {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ¬(w x = 0 → partialDeriv (m + 1) j w x = 0)} =
        e ⁻¹' {p : ℝ × (Fin m → ℝ) |
          ¬(w (insertCoord m j p.2 p.1) = 0 →
            partialDeriv (m + 1) j w (insertCoord m j p.2 p.1) = 0)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hx : insertCoord m j (e x).2 (e x).1 = x := by
        rw [← splitCoordMeasurableEquiv_symm_apply, e.symm_apply_apply]
      rw [hx]
    rw [hpre, hmp.measure_preimage hE_meas.nullMeasurableSet]
    exact hnull_prod

end LevelSetDerivative

section PointwiseHessianVanishing

private lemma partialDeriv_comm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i (partialDeriv n j u) x = partialDeriv n j (partialDeriv n i u) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) x
  have h1 : partialDeriv n i (partialDeriv n j u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [partialDeriv_def]
    have heq : partialDeriv n j u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) :=
      funext (partialDeriv_def n j u)
    rw [heq, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have h2 : partialDeriv n j (partialDeriv n i u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [partialDeriv_def]
    have heq : partialDeriv n i u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) :=
      funext (partialDeriv_def n i u)
    rw [heq, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Pointwise vanishing of `∇(∂_n u)` everywhere on `ℝⁿ` deduced from the identically vanishing
weighted Hessian energy via level-set derivative vanishing and continuity of second derivatives. -/
theorem partialDeriv_last_gradient_eq_zero_of_energy_zero {n : ℕ} (hn : 1 ≤ n)
    {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    {m : ℕ} {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
        (partialDeriv n i (partialDeriv n ⟨n - 1, by omega⟩ u) x) ^ 2) *
        Φ (partialDeriv n ⟨n - 1, by omega⟩ u x) = 0) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∇ (partialDeriv n ⟨n - 1, by omega⟩ u) x = 0 := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  rw [isAnisotropicElliptic_iff] at hf
  have hcd1 : ∀ k : Fin n, ContDiff ℝ 1 (partialDeriv n k u) :=
    fun k ↦ contDiff_partialDeriv n k (m := 1) hu
  have hdiff1 : ∀ k : Fin n, Differentiable ℝ (partialDeriv n k u) :=
    fun k ↦ (hcd1 k).differentiable one_ne_zero
  have hae_coord : ∀ i : Fin n,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        partialDeriv n i (partialDeriv n lastIdx u) x = 0 := by
    intro i
    filter_upwards [ae_partialDeriv_eq_zero_of_eq_zero (hdiff1 lastIdx) i,
      ae_partialDeriv_eq_zero_of_eq_zero (hdiff1 i) lastIdx] with x hlast hi
    by_cases h_ulast : partialDeriv n lastIdx u x = 0
    · exact hlast h_ulast
    · have hΦ_pos : 0 < Φ (partialDeriv n lastIdx u x) := hΦ.pos_of_ne_zero h_ulast
      have hsum_zero : ∑ k : Fin n, deriv (deriv (f k)) (partialDeriv n k u x) *
          (partialDeriv n k (partialDeriv n lastIdx u) x) ^ 2 = 0 :=
        (mul_eq_zero.mp (hzero x)).resolve_right hΦ_pos.ne'
      have hterm_zero : deriv (deriv (f i)) (partialDeriv n i u x) *
          (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2 = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_zero
        · exact hsum_zero i (Finset.mem_univ i)
        · intro k _
          exact mul_nonneg ((hf k).second_deriv_nonneg _) (sq_nonneg _)
      by_cases h_ui : partialDeriv n i u x = 0
      · rw [partialDeriv_comm hu i lastIdx x]
        exact hi h_ui
      · have hf_pos : 0 < deriv (deriv (f i)) (partialDeriv n i u x) :=
          (hf i).second_deriv_pos_of_ne_zero h_ui
        have hsq_zero : (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2 = 0 :=
          (mul_eq_zero.mp hterm_zero).resolve_left hf_pos.ne'
        exact sq_eq_zero_iff.mp hsq_zero
  have hall_coord : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      partialDeriv n i (partialDeriv n lastIdx u) x = 0 := by
    intro i x
    have hcont : Continuous (partialDeriv n i (partialDeriv n lastIdx u)) :=
      (contDiff_partialDeriv n i (m := 0) (hcd1 lastIdx)).continuous
    have heq : partialDeriv n i (partialDeriv n lastIdx u) = fun _ ↦ (0 : ℝ) :=
      hcont.ae_eq_iff_eq volume continuous_const |>.mp (hae_coord i)
    exact congrFun heq x
  intro x
  change ∇ (partialDeriv n lastIdx u) x = 0
  simp only [gradient_eq_sum_partialDeriv, hall_coord, zero_smul, Finset.sum_const_zero]

end PointwiseHessianVanishing

section OneDimRigidity

private lemma IsAnisotropicElliptic1D.strictMono_deriv {p₀ lam₀ Lam₀ : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p₀ lam₀ Lam₀ g) : StrictMono (deriv g) := by
  have hg_cd2 : ContDiff ℝ 2 g := ((isAnisotropicElliptic1D_iff p₀ lam₀ Lam₀ g).mp hg).1
  have hcd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg_cd2).2.2
  have hmono_nonneg : StrictMonoOn (deriv g) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcd1.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    exact hg.second_deriv_pos_of_ne_zero (ne_of_gt ht)
  have hmono_nonpos : StrictMonoOn (deriv g) (Set.Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0) hcd1.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Iic] at ht
    exact hg.second_deriv_pos_of_ne_zero (ne_of_lt ht)
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact hmono_nonneg ha (ha.trans hab.le) hab
  · rcases le_total b 0 with hb | hb
    · exact hmono_nonpos (hab.le.trans hb) hb hab
    · rcases eq_or_lt_of_le ha with rfl | ha0
      · exact hmono_nonneg le_rfl hb hab
      · rcases eq_or_lt_of_le hb with rfl | hb0
        · exact hmono_nonpos ha le_rfl hab
        · exact (hmono_nonpos ha le_rfl ha0).trans (hmono_nonneg le_rfl hb hb0)

/-- One-dimensional base case: every entire `C²(ℝ)` solution of `(f_1'(γ'))' = 0` under
anisotropic ellipticity is affine. -/
theorem isAffine_of_dim_one {p lam Lam : Fin 1 → ℝ} {f : Fin 1 → ℝ → ℝ}
    (hf : IsAnisotropicElliptic 1 p lam Lam f)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : IsEntireSeparableSolution 1 f u) :
    IsAffineOnEuclidean 1 u := by
  rw [isAnisotropicElliptic_iff] at hf
  have hu_cd2 : ContDiff ℝ 2 u := ((isEntireSeparableSolution_iff 1 f u).mp hu).1
  have hf0_cd2 : ContDiff ℝ 2 (f 0) :=
    ((isAnisotropicElliptic1D_iff (p 0) (lam 0) (Lam 0) (f 0)).mp (hf 0)).1
  let γ : ℝ → ℝ := fun t ↦ u (EuclideanSpace.single 0 t)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s)
      (EuclideanSpace.single 0 1) t := by
    intro t
    have heq : (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s) =
        fun s ↦ s • EuclideanSpace.single (0 : Fin 1) 1 := by
      ext s i
      fin_cases i
      simp
    rw [heq]
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) 1)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (partialDeriv 1 0 u (EuclideanSpace.single 0 t)) t := by
    intro t
    rw [partialDeriv_def]
    exact (hu_cd2.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hderiv_γ : ∀ t : ℝ, deriv γ t = partialDeriv 1 0 u (EuclideanSpace.single 0 t) :=
    fun t ↦ (hγ_deriv t).deriv
  let ψ : ℝ → ℝ := fun t ↦ deriv (f 0) (deriv γ t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := by
    intro t
    have hd1 : HasDerivAt (deriv γ)
        (partialDeriv 1 0 (partialDeriv 1 0 u) (EuclideanSpace.single 0 t)) t := by
      have heq : deriv γ = fun s ↦ partialDeriv 1 0 u (EuclideanSpace.single 0 s) :=
        funext hderiv_γ
      rw [heq, partialDeriv_def]
      exact (differentiableAt_partialDeriv 1 0 hu_cd2).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hd2 : HasDerivAt (deriv (f 0))
        (deriv (deriv (f 0)) (partialDeriv 1 0 u (EuclideanSpace.single 0 t))) (deriv γ t) := by
      rw [hderiv_γ t]
      exact (hf0_cd2.differentiable_deriv_two _).hasDerivAt
    have hcomp := hd2.comp t hd1
    have hf_all : IsAnisotropicElliptic 1 p lam Lam f :=
      (isAnisotropicElliptic_iff 1 p lam Lam f).mpr hf
    have hsol := ((isEntireSeparableSolution_iff_second_deriv hf_all).mp hu).2
      (EuclideanSpace.single 0 t)
    simp only [Fintype.sum_unique, Fin.default_eq_zero] at hsol
    rw [hsol] at hcomp
    exact hcomp
  have hψ_const : ∀ t : ℝ, ψ t = ψ 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
  have hderiv_γ_const : ∀ t : ℝ, deriv γ t = deriv γ 0 :=
    fun t ↦ (hf 0).strictMono_deriv.injective (hψ_const t)
  have hlin_const : ∀ t : ℝ, γ t - deriv γ 0 * t = γ 0 := by
    intro t
    have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ γ r - deriv γ 0 * r) 0 s := by
      intro s
      have h1 := (hγ_deriv s).sub ((hasDerivAt_id s).const_mul (deriv γ 0))
      rw [← hderiv_γ s, hderiv_γ_const s, mul_one, sub_self] at h1
      exact h1
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    simpa using hc
  rw [isAffineOnEuclidean_iff]
  refine ⟨γ 0, fun _ ↦ deriv γ 0, fun x ↦ ?_⟩
  have hx : x = EuclideanSpace.single 0 (x 0) := by
    ext i
    fin_cases i
    simp
  have hγx : u x = γ (x 0) := by
    dsimp [γ]
    congr 1
  rw [hγx]
  simp only [Fintype.sum_unique, Fin.default_eq_zero]
  linarith [hlin_const (x 0)]

end OneDimRigidity

section CoordinatePermutations

/-- Coordinate permutation `(x_1, ..., x_n) ↦ (x_{σ(1)}, ..., x_{σ(n)})` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def permutePoint (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x (σ i))

theorem permutePoint_def (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    permutePoint n σ x = WithLp.toLp 2 (fun i ↦ x (σ i)) := rfl

@[simp]
theorem permutePoint_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permutePoint n σ x i = x (σ i) := rfl

@[simp]
theorem permutePoint_symm_permutePoint (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    permutePoint n σ.symm (permutePoint n σ x) = x := by
  ext i
  simp

@[simp]
theorem permutePoint_permutePoint_symm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    permutePoint n σ (permutePoint n σ.symm x) = x := by
  ext i
  simp

private def permuteLinearEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := permutePoint n σ
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  invFun := permutePoint n σ.symm
  left_inv := permutePoint_symm_permutePoint n σ
  right_inv := permutePoint_permutePoint_symm n σ

private def permuteContinuousLinearEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (permuteLinearEquiv n σ).toContinuousLinearEquiv

private lemma contDiff_permutePoint (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : WithTop ℕ∞) :
    ContDiff ℝ m (permutePoint n σ) :=
  (permuteContinuousLinearEquiv n σ : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n)).contDiff

private lemma permutePoint_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (a : ℝ) :
    permutePoint n σ (EuclideanSpace.single i a) = EuclideanSpace.single (σ.symm i) a := by
  ext j
  simp only [permutePoint_apply, EuclideanSpace.single]
  by_cases h : σ j = i
  · have h' : j = σ.symm i := σ.eq_symm_apply.mpr h
    simp [h']
  · have h' : j ≠ σ.symm i := fun h0 ↦ h (σ.eq_symm_apply.mp h0)
    simp [h, h']

private lemma partialDeriv_comp_permutePoint_uncond {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i (fun y ↦ w (permutePoint n σ y)) x =
      partialDeriv n (σ.symm i) w (permutePoint n σ x) := by
  rw [partialDeriv_def, partialDeriv_def]
  have heq : (fun y ↦ w (permutePoint n σ y)) =
      w ∘ (permuteContinuousLinearEquiv n σ : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n)) := rfl
  rw [heq, ContinuousLinearEquiv.comp_right_fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  change fderiv ℝ w (permutePoint n σ x) (permutePoint n σ (EuclideanSpace.single i 1)) = _
  rw [permutePoint_single]

/-- Euclidean norm is invariant under coordinate permutations. -/
theorem norm_permutePoint (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖permutePoint n σ x‖ = ‖x‖ := by
  have hsq : ‖permutePoint n σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, permutePoint_apply]
    exact Equiv.sum_comp σ (fun i ↦ x i ^ 2)
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Anisotropic ellipticity is preserved under coordinate permutations. -/
theorem isAnisotropicElliptic_comp_perm {n : ℕ} {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    (σ : Equiv.Perm (Fin n)) :
    IsAnisotropicElliptic n (p ∘ σ) (lam ∘ σ) (Lam ∘ σ) (f ∘ σ) := by
  rw [isAnisotropicElliptic_iff] at hf ⊢
  exact fun i ↦ hf (σ i)

/-- Entire solutions of the separated-variable divergence equation are preserved under coordinate
permutations. -/
theorem isEntireSeparableSolution_permute {n : ℕ} {f : Fin n → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (σ : Equiv.Perm (Fin n)) :
    IsEntireSeparableSolution n (f ∘ σ.symm) (fun x ↦ u (permutePoint n σ x)) := by
  rw [isEntireSeparableSolution_iff] at hu ⊢
  have hcd2 : ContDiff ℝ 2 (fun x ↦ u (permutePoint n σ x)) :=
    hu.1.comp (contDiff_permutePoint n σ 2)
  refine ⟨hcd2, fun x ↦ ?_⟩
  have hinner : ∀ i : Fin n,
      (fun y ↦ deriv ((f ∘ σ.symm) i) (partialDeriv n i (fun z ↦ u (permutePoint n σ z)) y)) =
        fun y ↦ deriv (f (σ.symm i))
          (partialDeriv n (σ.symm i) u (permutePoint n σ y)) := by
    intro i
    ext y
    simp only [Function.comp_apply, partialDeriv_comp_permutePoint_uncond u σ i y]
  have hterm : ∀ i : Fin n,
      partialDeriv n i
        (fun y ↦ deriv ((f ∘ σ.symm) i) (partialDeriv n i (fun z ↦ u (permutePoint n σ z)) y)) x =
        partialDeriv n (σ.symm i)
          (fun w ↦ deriv (f (σ.symm i)) (partialDeriv n (σ.symm i) u w))
          (permutePoint n σ x) := by
    intro i
    rw [hinner i]
    exact partialDeriv_comp_permutePoint_uncond
      (fun w ↦ deriv (f (σ.symm i)) (partialDeriv n (σ.symm i) u w)) σ i x
  simp_rw [hterm]
  rw [Equiv.sum_comp σ.symm
    (fun k ↦ partialDeriv n k (fun w ↦ deriv (f k) (partialDeriv n k u w)) (permutePoint n σ x))]
  exact hu.2 (permutePoint n σ x)

/-- Asymptotic growth at infinity is invariant under coordinate permutations. -/
theorem hasGrowthAtInfty_permute {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hu : HasGrowthAtInfty n u β) (σ : Equiv.Perm (Fin n)) :
    HasGrowthAtInfty n (fun x ↦ u (permutePoint n σ x)) β := by
  rw [hasGrowthAtInfty_iff, hasGrowthBound_cocompact_iff] at hu ⊢
  obtain ⟨R, hR, C, hC, hbd⟩ := hu
  refine ⟨R, hR, C, hC, fun x hx ↦ ?_⟩
  rw [← norm_permutePoint n σ x] at hx ⊢
  exact hbd (permutePoint n σ x) hx

/-- Affine rigidity on `EuclideanSpace ℝ (Fin n)` is invariant under coordinate permutations. -/
theorem isAffineOnEuclidean_permute {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAffineOnEuclidean n u) (σ : Equiv.Perm (Fin n)) :
    IsAffineOnEuclidean n (fun x ↦ u (permutePoint n σ x)) := by
  rw [isAffineOnEuclidean_iff] at hu ⊢
  obtain ⟨c₀, c, hc⟩ := hu
  refine ⟨c₀, fun i ↦ c (σ.symm i), fun x ↦ ?_⟩
  rw [hc (permutePoint n σ x)]
  simp only [permutePoint_apply]
  have hsum : ∑ i : Fin n, c i * x (σ i) = ∑ k : Fin n, c (σ.symm k) * x k := by
    simpa using Equiv.sum_comp σ (fun k : Fin n ↦ c (σ.symm k) * x k)
  rw [hsum]

/-- Minimum exponent `p_min` is invariant under coordinate permutations. -/
theorem pMin_comp_perm {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    pMin n hn (p ∘ σ) = pMin n hn p := by
  apply le_antisymm
  · rw [le_pMin_iff]
    intro i
    simpa using pMin_le n hn (p ∘ σ) (σ.symm i)
  · rw [le_pMin_iff]
    intro i
    exact pMin_le n hn p (σ i)

/-- Existence of a coordinate permutation sorting `p : Fin n → ℝ` into nondecreasing order. -/
theorem exists_perm_monotone {n : ℕ} (p : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (p ∘ σ) :=
  ⟨Tuple.sort p, Tuple.monotone_sort p⟩

end CoordinatePermutations

end Papers.arxiv_2610_11369

end
