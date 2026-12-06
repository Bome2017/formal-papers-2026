module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_28014.InvariantMeasure
public import Papers.arxiv_2606_28014.NaturalExtension

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measure-Preserving Natural Extensions and Ergodicity Equivalence

Formalization of the measure-theoretic natural extension and ergodicity properties for the
triangle map and accelerated Gauss map in Joe Fox and Thomas Garrity, *The Natural Extension for
the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal Symmetry from Young
Conjugation* (`arXiv:2606.28014v2`, `Garrity-Fox_Tree_Structure.tex`, Sections 2.1, 6.4, 10.2,
12.1–12.2), proved under standard Lean axioms.

## Main declarations

- **Non-triviality of invariant measures**: `triInvariantMeasure_univ_pos`,
  `triStdInvariantMeasure_univ_pos`, `fastInvariantMeasure_univ_pos`,
  `fastStdInvariantMeasure_univ_pos`.
- **Inverse Lebesgue preservation**: `measurePreserving_affineTriMapInv`,
  `measurePreserving_affineFastMapInv`.
- **Full-measure bi-infinite domains**: `volume_affinePartSpace_diff_biDomain_eq_zero`,
  `volume_affineSimplex_diff_baseTriFwdDomain_eq_zero`,
  `volume_affineNablaZero_diff_biDomain_eq_zero`,
  `volume_affineSimplex_diff_baseFastFwdDomain_eq_zero`.
- **Measure-preserving natural extensions and ergodicity**:
  `affineTriCylinderSigma_le`, `affineBaseTriCylinderSigma_le`,
  `affineFastCylinderSigma_le`, `affineBaseFastCylinderSigma_le`,
  `affine_isMeasurePreservingNaturalExtension`,
  `fast_affine_isMeasurePreservingNaturalExtension`, `fast_affine_ergodic_iff`.
-/

public section

namespace Papers.arxiv_2606_28014

open MeasureTheory
open scoped BigOperators ENNReal Pointwise Topology

/-! ## Non-Triviality of the Invariant Measures -/

section NonTriviality

private lemma withDensity_affineSimplex_univ_pos {m : ℕ} [NeZero m] {w : (Fin m → ℝ) → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_pos : ∀ t ∈ affineSimplex m, 0 < w t) :
    0 < ((volume.restrict (affineSimplex m)).withDensity w) Set.univ := by
  rw [pos_iff_ne_zero]; intro h0
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff hw_meas] at h0
  rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_affineSimplex.measurableSet] at h0
  obtain ⟨q, hq⟩ := nonempty_affinePartSpace m zero_lt_one
  have hsub : affineSimplex m ⊆ {t | ¬ (t ∈ affineSimplex m → w t = 0)} := fun t ht h ↦
    (hw_pos t ht).ne' (h ht)
  exact (isOpen_affineSimplex.measure_pos volume ⟨q.1, hq.1⟩).ne' (measure_mono_null hsub h0)

/-- The invariant measure `triInvariantMeasure m N` is non-trivial whenever $N > 0$. -/
theorem triInvariantMeasure_univ_pos (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    0 < triInvariantMeasure m N Set.univ := by
  rw [triInvariantMeasure_def]
  refine withDensity_affineSimplex_univ_pos ?_ fun t ht ↦ ENNReal.ofReal_pos.mpr ?_
  · rw [fiberVolumeTri_def]
    exact ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i)))
  · rw [fiberVolumeTri_apply]
    exact div_pos (pow_pos hN m)
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (Finset.prod_pos fun i _ ↦ affineSimplex_pos ht i))

/-- The standard Garrity–Lehmann invariant measure `triStdInvariantMeasure m` is non-trivial. -/
theorem triStdInvariantMeasure_univ_pos (m : ℕ) [NeZero m] :
    0 < triStdInvariantMeasure m Set.univ := by
  rw [triStdInvariantMeasure_def]
  refine withDensity_affineSimplex_univ_pos ?_ fun t ht ↦ ENNReal.ofReal_pos.mpr ?_
  · exact ENNReal.measurable_ofReal.comp
      (measurable_const.div (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i))
  · exact one_div_pos.mpr (Finset.prod_pos fun i _ ↦ affineSimplex_pos ht i)

/-- The invariant measure `fastInvariantMeasure m N` is non-trivial whenever $N > 0$. -/
theorem fastInvariantMeasure_univ_pos (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    0 < fastInvariantMeasure m N Set.univ := by
  rw [fastInvariantMeasure_def]
  refine withDensity_affineSimplex_univ_pos ?_ fun t ht ↦ ENNReal.ofReal_pos.mpr ?_
  · rw [fiberVolumeFast_def]
    refine ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ ?_)))
    split_ifs
    · exact measurable_const.add (measurable_pi_apply i)
    · exact measurable_pi_apply i
  · rw [fiberVolumeFast_apply]
    refine div_pos (pow_pos hN m)
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Finset.prod_pos fun i _ ↦ ?_))
    split_ifs
    · linarith [affineSimplex_pos ht i]
    · exact affineSimplex_pos ht i

/-- The standard Garrity–Lehmann invariant measure `fastStdInvariantMeasure m` is non-trivial. -/
theorem fastStdInvariantMeasure_univ_pos (m : ℕ) [NeZero m] :
    0 < fastStdInvariantMeasure m Set.univ := by
  rw [fastStdInvariantMeasure_def]
  refine withDensity_affineSimplex_univ_pos ?_ fun t ht ↦ ENNReal.ofReal_pos.mpr ?_
  · refine ENNReal.measurable_ofReal.comp
      (measurable_const.div (Finset.measurable_prod _ fun i _ ↦ ?_))
    split_ifs
    · exact measurable_const.add (measurable_pi_apply i)
    · exact measurable_pi_apply i
  · refine one_div_pos.mpr (Finset.prod_pos fun i _ ↦ ?_)
    split_ifs
    · linarith [affineSimplex_pos ht i]
    · exact affineSimplex_pos ht i

end NonTriviality

/-! ## Inverse Lebesgue Preservation -/

section InverseLebesguePreservation

private lemma measurable_affineStepZeroInv (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineStepZeroInv m N) := by
  have hfun : affineStepZeroInv m N = fun q ↦
      (fun i ↦ if i = 0 then 1 / (1 + q.1 (affineIdxLast m))
        else q.1 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ /
          (1 + q.1 (affineIdxLast m)),
        fun i ↦ if i = 0
          then (1 + q.1 (affineIdxLast m)) * (N - ∑ j, q.1 j * q.2 j - q.2 (affineIdxLast m))
          else (1 + q.1 (affineIdxLast m)) *
            q.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) :=
    funext fun q ↦ affineStepZeroInv_def m N q
  rw [hfun]
  have hden : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ 1 + q.1 (affineIdxLast m)) :=
    measurable_const.add ((measurable_pi_apply (affineIdxLast m)).comp measurable_fst)
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact measurable_const.div hden
    · simp only [hi, ↓reduceIte]
      exact ((measurable_pi_apply _).comp measurable_fst).div hden
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact hden.mul ((measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_fst).mul
          ((measurable_pi_apply j).comp measurable_snd))).sub
        ((measurable_pi_apply (affineIdxLast m)).comp measurable_snd))
    · simp only [hi, ↓reduceIte]
      exact hden.mul ((measurable_pi_apply _).comp measurable_snd)

private lemma measurable_affineStepOneInv (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineStepOneInv m N) := by
  have hfun : affineStepOneInv m N = fun q ↦
      (fun i ↦ q.1 i / (1 + q.1 (affineIdxLast m)),
        fun i ↦ if i = affineIdxLast m
          then (1 + q.1 (affineIdxLast m)) * (q.2 (affineIdxLast m) + ∑ j, q.1 j * q.2 j - N)
          else (1 + q.1 (affineIdxLast m)) * q.2 i) :=
    funext fun q ↦ affineStepOneInv_def m N q
  rw [hfun]
  have hden : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ 1 + q.1 (affineIdxLast m)) :=
    measurable_const.add ((measurable_pi_apply (affineIdxLast m)).comp measurable_fst)
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  · exact ((measurable_pi_apply i).comp measurable_fst).div hden
  · by_cases hi : i = affineIdxLast m
    · simp only [hi, ↓reduceIte]
      exact hden.mul ((((measurable_pi_apply (affineIdxLast m)).comp measurable_snd).add
        (Finset.measurable_sum _ fun j _ ↦
          ((measurable_pi_apply j).comp measurable_fst).mul
            ((measurable_pi_apply j).comp measurable_snd))).sub measurable_const)
    · simp only [hi, ↓reduceIte]
      exact hden.mul ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_affineTriMapInv (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineTriMapInv m N) := by
  have hopen : IsOpen {q : (Fin m → ℝ) × (Fin m → ℝ) |
      q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i} := by
    refine isOpen_lt ((continuous_apply (affineIdxLast m)).comp continuous_snd) ?_
    fun_prop
  rw [show affineTriMapInv m N = fun q ↦
      if q.2 (affineIdxLast m) < N - ∑ i, q.1 i * q.2 i
      then affineStepZeroInv m N q else affineStepOneInv m N q from
    funext (affineTriMapInv_def m N)]
  exact Measurable.ite hopen.measurableSet
    (measurable_affineStepZeroInv m N) (measurable_affineStepOneInv m N)

private lemma measurable_affineSection (m : ℕ) (N : ℝ) :
    Measurable (affineSection m N) := by
  have hfun : affineSection m N = fun q ↦
      (Fin.cons 1 q.1, Fin.cons (N - ∑ i, q.1 i * q.2 i) q.2) :=
    funext fun q ↦ affineSection_def m N q
  rw [hfun]
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact (measurable_pi_apply j).comp measurable_fst
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_fst).mul
          ((measurable_pi_apply j).comp measurable_snd))
    · exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_affineProj (m : ℕ) :
    Measurable (affineProj m) := by
  have hfun : affineProj m = fun p ↦
      (fun i ↦ p.1 i.succ / p.1 0, fun i ↦ p.1 0 * p.2 i.succ) :=
    funext fun p ↦ Prod.ext (affineProj_fst m p) (affineProj_snd m p)
  rw [hfun]
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  · exact ((measurable_pi_apply i.succ).comp measurable_fst).div
      ((measurable_pi_apply 0).comp measurable_fst)
  · exact ((measurable_pi_apply 0).comp measurable_fst).mul
      ((measurable_pi_apply i.succ).comp measurable_snd)

private lemma measurable_extTriStepZeroInv (m : ℕ) [NeZero m] :
    Measurable (extTriStepZeroInv m) := by
  have hfun : extTriStepZeroInv m = fun p ↦
      (Fin.cases (p.1 0 + p.1 (Fin.last m)) (fun j ↦ p.1 j.castSucc),
        Fin.cases (p.2 (Fin.last m))
          (fun j ↦ if j = 0 then p.2 0 - p.2 (Fin.last m) else p.2 j.castSucc)) :=
    funext fun p ↦ extTriStepZeroInv_def m p
  rw [hfun]
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cases_zero]
      exact ((measurable_pi_apply 0).comp measurable_fst).add
        ((measurable_pi_apply (Fin.last m)).comp measurable_fst)
    · simp only [Fin.cases_succ]
      exact (measurable_pi_apply j.castSucc).comp measurable_fst
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cases_zero]
      exact (measurable_pi_apply (Fin.last m)).comp measurable_snd
    · simp only [Fin.cases_succ]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        exact ((measurable_pi_apply 0).comp measurable_snd).sub
          ((measurable_pi_apply (Fin.last m)).comp measurable_snd)
      · simp only [hj, ↓reduceIte]
        exact (measurable_pi_apply j.castSucc).comp measurable_snd

private lemma measurable_extTriStepOneInv (m : ℕ) :
    Measurable (extTriStepOneInv m) := by
  have hfun : extTriStepOneInv m = fun p ↦
      (fun i ↦ if i = 0 then p.1 0 + p.1 (Fin.last m) else p.1 i,
        fun i ↦ if i = Fin.last m then p.2 (Fin.last m) - p.2 0 else p.2 i) :=
    funext fun p ↦ extTriStepOneInv_def m p
  rw [hfun]
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ((measurable_pi_apply 0).comp measurable_fst).add
        ((measurable_pi_apply (Fin.last m)).comp measurable_fst)
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i).comp measurable_fst
  · by_cases hi : i = Fin.last m
    · simp only [hi, ↓reduceIte]
      exact ((measurable_pi_apply (Fin.last m)).comp measurable_snd).sub
        ((measurable_pi_apply 0).comp measurable_snd)
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i).comp measurable_snd

private lemma measurable_affineFastInvIndex (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineFastInvIndex m N) := by
  have hsec := measurable_affineSection m N
  have hext : Measurable (extFastInvIndex m) := by
    have hfun : extFastInvIndex m = fun p ↦
        if 2 ≤ m then ⌊p.2 (affineIdxLast m).castSucc / p.2 (Fin.last m)⌋₊
        else ⌊p.2 0 / p.2 (Fin.last m)⌋₊ - 1 := funext fun p ↦ extFastInvIndex_def m p
    rw [hfun]
    by_cases hm : 2 ≤ m
    · simp only [hm, ↓reduceIte]
      have hdiv : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          p.2 (affineIdxLast m).castSucc / p.2 (Fin.last m)) :=
        ((measurable_pi_apply (affineIdxLast m).castSucc).comp measurable_snd).div
          ((measurable_pi_apply (Fin.last m)).comp measurable_snd)
      exact Nat.floor_mono.measurable.comp hdiv
    · simp only [hm, ↓reduceIte]
      have hdiv : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
          p.2 0 / p.2 (Fin.last m)) :=
        ((measurable_pi_apply 0).comp measurable_snd).div
          ((measurable_pi_apply (Fin.last m)).comp measurable_snd)
      exact (measurable_from_top (f := fun n : ℕ ↦ n - 1)).comp
        (Nat.floor_mono.measurable.comp hdiv)
  have hcomp : affineFastInvIndex m N = extFastInvIndex m ∘ affineSection m N :=
    funext fun q ↦ affineFastInvIndex_def m N q
  rw [hcomp]
  exact hext.comp hsec

private lemma measurable_affineFastMapInv (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineFastMapInv m N) := by
  have hstep : ∀ n : ℕ, Measurable (affineFastStepInv m N n) := fun n ↦ by
    have hfn : affineFastStepInv m N n =
        affineProj m ∘ (extTriStepOneInv m)^[n] ∘ extTriStepZeroInv m ∘ affineSection m N :=
      funext fun q ↦ by rw [affineFastStepInv_def, extFastStepInv_def]; rfl
    rw [hfn]
    exact (measurable_affineProj m).comp (((measurable_extTriStepOneInv m).iterate n).comp
      ((measurable_extTriStepZeroInv m).comp (measurable_affineSection m N)))
  have hpair : Measurable (fun p : ℕ × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
      affineFastStepInv m N p.1 p.2) := measurable_from_prod_countable_right hstep
  have heq : affineFastMapInv m N =
      (fun p : ℕ × ((Fin m → ℝ) × (Fin m → ℝ)) ↦ affineFastStepInv m N p.1 p.2) ∘
        fun q ↦ (affineFastInvIndex m N q, q) :=
    funext fun q ↦ by rw [Function.comp_apply, affineFastMapInv_def]
  rw [heq]
  exact hpair.comp ((measurable_affineFastInvIndex m N).prodMk measurable_id)

private lemma measurePreserving_inv_of_ae_left_inv {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f g : E → E} {A D : Set E}
    (hDsub : D ⊆ A) (hDnull : μ (A \ D) = 0)
    (hf : MeasurePreserving f (μ.restrict A) (μ.restrict A))
    (hg : Measurable g) (hgf : ∀ x ∈ D, g (f x) = x) :
    MeasurePreserving g (μ.restrict A) (μ.restrict A) := by
  refine ⟨hg, Measure.ext fun S hS ↦ ?_⟩
  have hS' : MeasurableSet (g ⁻¹' S) := hg hS
  have hvol_eq : ∀ B : Set E, μ (B ∩ A) = μ (B ∩ D) := fun B ↦ by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right B hDsub))
    calc
      μ (B ∩ A) ≤ μ ((B ∩ D) ∪ (A \ D)) := measure_mono fun x ⟨hB, hA⟩ ↦ by
        by_cases hx : x ∈ D
        · exact Or.inl ⟨hB, hx⟩
        · exact Or.inr ⟨hA, hx⟩
      _ ≤ μ (B ∩ D) + μ (A \ D) := measure_union_le _ _
      _ = μ (B ∩ D) := by rw [hDnull, add_zero]
  have hpre_eq : f ⁻¹' (g ⁻¹' S) ∩ D = S ∩ D := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨hx, hxD⟩ ↦ ⟨hgf x hxD ▸ hx, hxD⟩, fun ⟨hx, hxD⟩ ↦ ⟨by rwa [hgf x hxD], hxD⟩⟩
  rw [Measure.map_apply hg hS, ← hf.measure_preimage hS'.nullMeasurableSet,
    Measure.restrict_apply (hS'.preimage hf.measurable), Measure.restrict_apply hS,
    hvol_eq, hpre_eq, ← hvol_eq]

/-- The inverse extended affine triangle map $(\tilde{T}^A)^{-1}$ preserves Lebesgue measure on
$\tilde{\triangle}_m^A(N)$. -/
theorem measurePreserving_affineTriMapInv (m : ℕ) [NeZero m] (N : ℝ) :
    MeasurePreserving (affineTriMapInv m N)
      (volume.restrict (affinePartSpace m N)) (volume.restrict (affinePartSpace m N)) := by
  have hsub : affinePartSpace m N \ (affineTriZero m N ∪ affineTriOne m N) ⊆
      affineTriDiag m N := fun q ⟨hq, hnot⟩ ↦ by
    rw [← affineTriZero_union_affineTriOne_union_affineTriDiag (m := m) N] at hq
    exact hq.elim (fun h ↦ (hnot h).elim) id
  exact measurePreserving_inv_of_ae_left_inv
    (D := affineTriZero m N ∪ affineTriOne m N)
    (fun _ hq ↦ hq.elim (·.1) (·.1))
    (measure_mono_null hsub (volume_affineTriDiag_eq_zero m N))
    (measurePreserving_affineTriMap m N) (measurable_affineTriMapInv m N)
    (fun _ ↦ affineTriMapInv_affineTriMap)

/-- The inverse extended affine fast map $(\tilde{G}^A)^{-1}$ preserves Lebesgue measure on
$\tilde{\nabla}_0^A(N)$. -/
theorem measurePreserving_affineFastMapInv (m : ℕ) [NeZero m] (N : ℝ) :
    MeasurePreserving (affineFastMapInv m N)
      (volume.restrict (affineNablaZero m N)) (volume.restrict (affineNablaZero m N)) :=
  measurePreserving_inv_of_ae_left_inv
    (D := ⋃ n, affineFastDom m N n)
    (fun _ hq ↦ let ⟨_, hn⟩ := Set.mem_iUnion.mp hq; (mem_affineFastDom_iff.mp hn).1)
    (volume_affineNablaZero_diff_iUnion_fastDom_eq_zero m N)
    (measurePreserving_affineFastMap m N) (measurable_affineFastMapInv m N)
    (fun _ ↦ affineFastMapInv_affineFastMap)

end InverseLebesguePreservation

/-! ## Null Complements of Full-Measure Domains -/

section FullMeasureDomains

private lemma exists_iterate_mem_sdiff_of_not_forall {E : Type*} {f : E → E} {A U : Set E}
    (hmaps : ∀ x ∈ U, f x ∈ A) {x : E} (hxA : x ∈ A) (hnot : ¬ ∀ r : ℕ, f^[r] x ∈ U) :
    ∃ r : ℕ, f^[r] x ∈ A \ U := by
  classical
  have hex : ∃ r : ℕ, f^[r] x ∉ U := not_forall.mp hnot
  let r := Nat.find hex
  have hr : f^[r] x ∉ U := Nat.find_spec hex
  have hA : f^[r] x ∈ A := by
    have hlt : ∀ k ≤ r, f^[k] x ∈ A := by
      intro k hk
      induction k with
      | zero => simpa using hxA
      | succ k ih =>
          have hkU : f^[k] x ∈ U := Classical.not_not.mp (Nat.find_min hex (Nat.lt_of_succ_le hk))
          rw [Function.iterate_succ_apply']
          exact hmaps _ hkU
    exact hlt r le_rfl
  exact ⟨r, hA, hr⟩

private lemma volume_inter_simplex_eq_zero_of_withDensity_eq_zero {m : ℕ} [NeZero m]
    {w : (Fin m → ℝ) → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ t ∈ affineSimplex m, 0 < w t) {S : Set (Fin m → ℝ)} (hSm : MeasurableSet S)
    (hS : ((volume.restrict (affineSimplex m)).withDensity (fun t ↦ ENNReal.ofReal (w t))) S = 0) :
    volume (S ∩ affineSimplex m) = 0 := by
  rw [withDensity_apply _ hSm, Measure.restrict_restrict hSm] at hS
  have hae : (fun t ↦ ENNReal.ofReal (w t)) =ᵐ[volume.restrict (S ∩ affineSimplex m)] 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hw_meas)).mp hS
  rw [Filter.EventuallyEq, ae_restrict_iff' (hSm.inter isOpen_affineSimplex.measurableSet),
    ae_iff] at hae
  refine measure_mono_null (fun t ⟨htS, htA⟩ ↦ ?_) hae
  simp only [Set.mem_ofPred_eq, not_imp]
  exact ⟨⟨htS, htA⟩, (ENNReal.ofReal_pos.mpr (hw_pos t htA)).ne'⟩

private lemma volume_iUnion_preimage_null_of_mp {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → E} {A B : Set E}
    (hf : MeasurePreserving f (μ.restrict A) (μ.restrict A))
    (hBm : MeasurableSet B) (hB : μ B = 0) :
    μ (⋃ r : ℕ, f^[r] ⁻¹' B ∩ A) = 0 := by
  refine measure_iUnion_null fun r ↦ ?_
  have hpre := (hf.iterate r).measure_preimage hBm.nullMeasurableSet
  rw [Measure.restrict_apply (hBm.preimage (hf.measurable.iterate r)),
    Measure.restrict_apply hBm] at hpre
  exact hpre.trans (measure_mono_null Set.inter_subset_left hB)

/-- The two-sided affine triangle domain `affineTriBiDomain m N` has full Lebesgue measure in
$\tilde{\triangle}_m^A(N)$. -/
theorem volume_affinePartSpace_diff_biDomain_eq_zero (m : ℕ) [NeZero m] (N : ℝ) :
    volume (affinePartSpace m N \ affineTriBiDomain m N) = 0 := by
  let U₁ := affineTriZero m N ∪ affineTriOne m N
  let U₂ := affineNablaZero m N ∪ affineNablaOne m N
  let B₁ := affinePartSpace m N \ U₁
  let B₂ := affinePartSpace m N \ U₂
  have hsub : affinePartSpace m N \ affineTriBiDomain m N ⊆
      (⋃ r : ℕ, (affineTriMap m N)^[r] ⁻¹' B₁ ∩ affinePartSpace m N) ∪
      (⋃ l : ℕ, (affineTriMapInv m N)^[l] ⁻¹' B₂ ∩ affinePartSpace m N) := by
    intro q ⟨hqA, hnot⟩
    rw [mem_affineTriBiDomain_iff] at hnot
    by_cases h1 : ∀ r : ℕ, (affineTriMap m N)^[r] q ∈ U₁
    · have h2 : ¬ ∀ l : ℕ, (affineTriMapInv m N)^[l] q ∈ U₂ := fun h2 ↦ hnot ⟨hqA, h1, h2⟩
      obtain ⟨l, hl⟩ := exists_iterate_mem_sdiff_of_not_forall
        (fun x hx ↦ ((bijOn_affineTriMapInv N).mapsTo hx).elim (·.1) (·.1)) hqA h2
      exact Or.inr (Set.mem_iUnion.mpr ⟨l, hl, hqA⟩)
    · obtain ⟨r, hr⟩ := exists_iterate_mem_sdiff_of_not_forall
        (fun x hx ↦ ((bijOn_affineTriMap N).mapsTo hx).elim (·.1) (·.1)) hqA h1
      exact Or.inl (Set.mem_iUnion.mpr ⟨r, hr, hqA⟩)
  have hB₁m : MeasurableSet B₁ := (isOpen_affinePartSpace N).measurableSet.diff
    ((isOpen_affineTriZero N).measurableSet.union (isOpen_affineTriOne N).measurableSet)
  have hB₂m : MeasurableSet B₂ := (isOpen_affinePartSpace N).measurableSet.diff
    ((isOpen_affineNablaZero N).measurableSet.union (isOpen_affineNablaOne N).measurableSet)
  have hB₁ : volume B₁ = 0 := measure_mono_null (fun q ⟨hq, hnot⟩ ↦ by
    rw [← affineTriZero_union_affineTriOne_union_affineTriDiag (m := m) N] at hq
    exact hq.elim (fun h ↦ (hnot h).elim) id) (volume_affineTriDiag_eq_zero m N)
  have hB₂ : volume B₂ = 0 := measure_mono_null (fun q ⟨hq, hnot⟩ ↦ by
    rw [← affineNablaZero_union_affineNablaOne_union_affineNablaDiag (m := m) N] at hq
    exact hq.elim (fun h ↦ (hnot h).elim) id) (volume_affineNablaDiag_eq_zero m N)
  exact measure_mono_null hsub (measure_union_null
    (volume_iUnion_preimage_null_of_mp (measurePreserving_affineTriMap m N) hB₁m hB₁)
    (volume_iUnion_preimage_null_of_mp (measurePreserving_affineTriMapInv m N) hB₂m hB₂))

/-- The forward orbit domain `affineBaseTriFwdDomain m` has full Lebesgue measure in
$\triangle_m^A$. -/
theorem volume_affineSimplex_diff_baseTriFwdDomain_eq_zero (m : ℕ) [NeZero m] :
    volume (affineSimplex m \ affineBaseTriFwdDomain m) = 0 := by
  let U := affineSimplexZero m ∪ affineSimplexOne m
  have hsub : affineSimplex m \ affineBaseTriFwdDomain m ⊆
      ⋃ r : ℕ, (affineBaseTriMap m)^[r] ⁻¹' affineSimplexDiag m ∩ affineSimplex m := by
    intro t ⟨htA, hnot⟩
    rw [mem_affineBaseTriFwdDomain_iff] at hnot
    have h1 : ¬ ∀ r : ℕ, (affineBaseTriMap m)^[r] t ∈ U := fun h ↦ hnot ⟨htA, h⟩
    obtain ⟨r, hrA, hrU⟩ := exists_iterate_mem_sdiff_of_not_forall (fun x hx ↦ by
      dsimp only [U] at hx
      exact hx.elim
        (fun hz ↦ affineBaseTriMap_eq_affineBaseStepZero_of_mem hz ▸
          affineBaseStepZero_mem_affineSimplex hz)
        (fun ho ↦ affineBaseTriMap_eq_affineBaseStepOne_of_mem ho ▸
          affineBaseStepOne_mem_affineSimplex ho)) htA h1
    have hdiag : (affineBaseTriMap m)^[r] t ∈ affineSimplexDiag m := by
      dsimp only [U] at hrU
      rw [affineSimplexZero_union_affineSimplexOne] at hrU
      by_contra hd; exact hrU ⟨hrA, hd⟩
    exact Set.mem_iUnion.mpr ⟨r, hdiag, htA⟩
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  have hw_meas : Measurable (fun t : Fin m → ℝ ↦ 1 / ∏ i, t i) :=
    measurable_const.div (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i)
  have hdiag_m : MeasurableSet (affineSimplexDiag m) :=
    isOpen_affineSimplex.measurableSet.inter
      (isClosed_eq continuous_const
        ((continuous_apply 0).add (continuous_apply (affineIdxLast m)))).measurableSet
  have hdiag_std : triStdInvariantMeasure m (affineSimplexDiag m) = 0 := by
    rw [triStdInvariantMeasure_def, withDensity_apply _ hdiag_m]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply hdiag_m]
    exact measure_mono_null Set.inter_subset_left (volume_affineSimplexDiag_eq_zero m)
  have hpre' := ((measurePreserving_affineBaseTriMap_std m).iterate r).measure_preimage
    hdiag_m.nullMeasurableSet
  rw [hdiag_std, triStdInvariantMeasure_def] at hpre'
  exact volume_inter_simplex_eq_zero_of_withDensity_eq_zero hw_meas
    (fun t ht ↦ one_div_pos.mpr (Finset.prod_pos fun i _ ↦ affineSimplex_pos ht i))
    (hdiag_m.preimage ((measurable_affineBaseTriMap m).iterate r)) hpre'

/-- The two-sided affine fast domain `affineFastBiDomain m N` has full Lebesgue measure in
$\tilde{\nabla}_0^A(N)$. -/
theorem volume_affineNablaZero_diff_biDomain_eq_zero (m : ℕ) [NeZero m] (N : ℝ) :
    volume (affineNablaZero m N \ affineFastBiDomain m N) = 0 := by
  let U₁ := ⋃ n, affineFastDom m N n
  let U₂ := ⋃ n, affineFastImg m N n
  let B₁ := affineNablaZero m N \ U₁
  let B₂ := affineNablaZero m N \ U₂
  have hsub : affineNablaZero m N \ affineFastBiDomain m N ⊆
      (⋃ r : ℕ, (affineFastMap m N)^[r] ⁻¹' B₁ ∩ affineNablaZero m N) ∪
      (⋃ l : ℕ, (affineFastMapInv m N)^[l] ⁻¹' B₂ ∩ affineNablaZero m N) := by
    intro q ⟨hqA, hnot⟩
    rw [mem_affineFastBiDomain_iff] at hnot
    by_cases h1 : ∀ r : ℕ, (affineFastMap m N)^[r] q ∈ U₁
    · have h2 : ¬ ∀ l : ℕ, (affineFastMapInv m N)^[l] q ∈ U₂ := fun h2 ↦ hnot ⟨hqA, h1, h2⟩
      obtain ⟨l, hl⟩ := exists_iterate_mem_sdiff_of_not_forall (fun x hx ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact (mem_affineFastDom_iff.mp (affineFastMapInv_eq_stepInv_of_mem hn ▸
          affineFastStepInv_mem_affineFastDom hn)).1) hqA h2
      exact Or.inr (Set.mem_iUnion.mpr ⟨l, hl, hqA⟩)
    · obtain ⟨r, hr⟩ := exists_iterate_mem_sdiff_of_not_forall (fun x hx ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact affineFastImg_subset_affineNablaZero m N n
          (affineFastMap_eq_step_of_mem hn ▸ affineFastStep_mem_affineFastImg hn)) hqA h1
      exact Or.inl (Set.mem_iUnion.mpr ⟨r, hr, hqA⟩)
  have hB₁m : MeasurableSet B₁ := (isOpen_affineNablaZero N).measurableSet.diff
    (MeasurableSet.iUnion fun n ↦ (isOpen_affineFastDom N n).measurableSet)
  have hB₂m : MeasurableSet B₂ := (isOpen_affineNablaZero N).measurableSet.diff
    (MeasurableSet.iUnion fun n ↦ (isOpen_affineFastImg m N n).measurableSet)
  exact measure_mono_null hsub (measure_union_null
    (volume_iUnion_preimage_null_of_mp (measurePreserving_affineFastMap m N) hB₁m
      (volume_affineNablaZero_diff_iUnion_fastDom_eq_zero m N))
    (volume_iUnion_preimage_null_of_mp (measurePreserving_affineFastMapInv m N) hB₂m
      (volume_affineNablaZero_diff_iUnion_fastImg_eq_zero m N)))

/-- The forward orbit domain `affineBaseFastFwdDomain m` has full Lebesgue measure in
$\triangle_m^A$. -/
theorem volume_affineSimplex_diff_baseFastFwdDomain_eq_zero (m : ℕ) [NeZero m] :
    volume (affineSimplex m \ affineBaseFastFwdDomain m) = 0 := by
  let B := affineSimplex m \ ⋃ n, affineBaseFastDomain m n
  have hsub : affineSimplex m \ affineBaseFastFwdDomain m ⊆
      ⋃ r : ℕ, (affineBaseFastMap m)^[r] ⁻¹' B ∩ affineSimplex m := by
    intro t ⟨htA, hnot⟩
    rw [mem_affineBaseFastFwdDomain_iff] at hnot
    have h1 : ¬ ∀ r : ℕ, (affineBaseFastMap m)^[r] t ∈ ⋃ n, affineBaseFastDomain m n :=
      fun h ↦ hnot ⟨htA, h⟩
    obtain ⟨r, hr⟩ := exists_iterate_mem_sdiff_of_not_forall (fun x hx ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact affineBaseFastMap_eq_step_of_mem hn ▸ affineBaseFastStep_mem_affineSimplex hn) htA h1
    exact Set.mem_iUnion.mpr ⟨r, hr, htA⟩
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  have hw_meas : Measurable
      (fun t : Fin m → ℝ ↦ 1 / ∏ i, if i = affineIdxLast m then 1 + t i else t i) := by
    refine measurable_const.div (Finset.measurable_prod _ fun i _ ↦ ?_)
    split_ifs
    · exact measurable_const.add (measurable_pi_apply i)
    · exact measurable_pi_apply i
  have hBm : MeasurableSet B := isOpen_affineSimplex.measurableSet.diff
    (MeasurableSet.iUnion fun n ↦ (isOpen_affineBaseFastDomain n).measurableSet)
  have hB_std : fastStdInvariantMeasure m B = 0 := by
    rw [fastStdInvariantMeasure_def, withDensity_apply _ hBm]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply hBm]
    exact measure_mono_null Set.inter_subset_left
      (volume_affineSimplex_diff_iUnion_fastDomain_eq_zero m)
  have hpre := ((measurePreserving_affineBaseFastMap_std m).iterate r).measure_preimage
    hBm.nullMeasurableSet
  rw [hB_std, fastStdInvariantMeasure_def] at hpre
  refine volume_inter_simplex_eq_zero_of_withDensity_eq_zero hw_meas (fun t ht ↦ ?_)
    (hBm.preimage ((measurable_affineBaseFastMap m).iterate r)) hpre
  refine one_div_pos.mpr (Finset.prod_pos fun i _ ↦ ?_)
  split_ifs
  · linarith [affineSimplex_pos ht i]
  · exact affineSimplex_pos ht i

end FullMeasureDomains

/-! ## Measure-Preserving Natural Extensions and Ergodicity Equivalence -/

section MeasurePreservingNaturalExtensions

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 :=
  (em (b = 0)).imp_right fun h ↦ Fin.ext (by have := b.isLt; omega)

/-- The two-sided affine slow cylinder $\sigma$-algebra is contained in the Borel subtype
$\sigma$-algebra on `affineTriBiDomain m N`. -/
theorem affineTriCylinderSigma_le (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriCylinderSigma m N ≤ Subtype.instMeasurableSpace := by
  rw [affineTriCylinderSigma_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨⟨fwd, bwd⟩, rfl⟩
  refine measurable_subtype_coe ?_
  have heq : affineTriCylinder m N fwd bwd = affinePartSpace m N ∩
      (⋂ (r : ℕ) (hr : r < fwd.length),
        (affineTriMap m N)^[r] ⁻¹' affineTriBranch m N fwd[r]) ∩
      (⋂ (l : ℕ) (hl : l < bwd.length),
        (affineTriMapInv m N)^[l] ⁻¹' affineNablaBranch m N bwd[l]) := by
    ext q; simp [mem_affineTriCylinder_iff, and_assoc]
  rw [heq]
  refine ((isOpen_affinePartSpace N).measurableSet.inter (MeasurableSet.iInter fun r ↦
    MeasurableSet.iInter fun hr ↦ ?_)).inter
    (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun hl ↦ ?_)
  · refine ((measurable_affineTriMap m N).iterate r) ?_
    rcases fin_two_cases fwd[r] with h | h <;> simp [h, (isOpen_affineTriZero N).measurableSet,
      (isOpen_affineTriOne N).measurableSet]
  · refine ((measurable_affineTriMapInv m N).iterate l) ?_
    rcases fin_two_cases bwd[l] with h | h <;> simp [h, (isOpen_affineNablaZero N).measurableSet,
      (isOpen_affineNablaOne N).measurableSet]

/-- The affine base slow cylinder $\sigma$-algebra is contained in the Borel subtype
$\sigma$-algebra on `affineBaseTriFwdDomain m`. -/
theorem affineBaseTriCylinderSigma_le (m : ℕ) [NeZero m] :
    affineBaseTriCylinderSigma m ≤ Subtype.instMeasurableSpace := by
  rw [affineBaseTriCylinderSigma_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨fwd, rfl⟩
  refine measurable_subtype_coe ?_
  have heq : affineBaseTriCylinder m fwd = affineSimplex m ∩
      ⋂ (r : ℕ) (hr : r < fwd.length),
        (affineBaseTriMap m)^[r] ⁻¹'
          (if fwd[r] = 0 then affineSimplexZero m else affineSimplexOne m) := by
    ext t; simp [mem_affineBaseTriCylinder_iff]
  rw [heq]
  refine isOpen_affineSimplex.measurableSet.inter (MeasurableSet.iInter fun r ↦
    MeasurableSet.iInter fun hr ↦ ((measurable_affineBaseTriMap m).iterate r) ?_)
  split_ifs
  · exact isOpen_affineSimplexZero.measurableSet
  · exact isOpen_affineSimplexOne.measurableSet

/-- The two-sided affine fast cylinder $\sigma$-algebra is contained in the Borel subtype
$\sigma$-algebra on `affineFastBiDomain m N`. -/
theorem affineFastCylinderSigma_le (m : ℕ) [NeZero m] (N : ℝ) :
    affineFastCylinderSigma m N ≤ Subtype.instMeasurableSpace := by
  rw [affineFastCylinderSigma_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨⟨fwd, bwd⟩, rfl⟩
  refine measurable_subtype_coe ?_
  have heq : affineFastCylinder m N fwd bwd = affineNablaZero m N ∩
      (⋂ (r : ℕ) (hr : r < fwd.length),
        (affineFastMap m N)^[r] ⁻¹' affineFastDom m N fwd[r]) ∩
      (⋂ (l : ℕ) (hl : l < bwd.length),
        (affineFastMapInv m N)^[l] ⁻¹' affineFastImg m N bwd[l]) := by
    ext q; simp [mem_affineFastCylinder_iff, and_assoc]
  rw [heq]
  refine ((isOpen_affineNablaZero N).measurableSet.inter (MeasurableSet.iInter fun r ↦
    MeasurableSet.iInter fun hr ↦
      ((measurable_affineFastMap m N).iterate r) (isOpen_affineFastDom N _).measurableSet)).inter
    (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun hl ↦
      ((measurable_affineFastMapInv m N).iterate l) (isOpen_affineFastImg m N _).measurableSet)

/-- The affine base fast cylinder $\sigma$-algebra is contained in the Borel subtype
$\sigma$-algebra on `affineBaseFastFwdDomain m`. -/
theorem affineBaseFastCylinderSigma_le (m : ℕ) [NeZero m] :
    affineBaseFastCylinderSigma m ≤ Subtype.instMeasurableSpace := by
  rw [affineBaseFastCylinderSigma_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨fwd, rfl⟩
  refine measurable_subtype_coe ?_
  have heq : affineBaseFastCylinder m fwd = affineSimplex m ∩
      ⋂ (r : ℕ) (hr : r < fwd.length),
        (affineBaseFastMap m)^[r] ⁻¹' affineBaseFastDomain m fwd[r] := by
    ext t; simp [mem_affineBaseFastCylinder_iff]
  rw [heq]
  exact isOpen_affineSimplex.measurableSet.inter (MeasurableSet.iInter fun r ↦
    MeasurableSet.iInter fun hr ↦
      ((measurable_affineBaseFastMap m).iterate r) (isOpen_affineBaseFastDomain _).measurableSet)

private lemma measurePreserving_subtype_trim {A0 B0 : Type*}
    [MeasurableSpace A0] [MeasurableSpace B0]
    {U : Set A0} {V : Set B0} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    {mU : MeasurableSpace U} {mV : MeasurableSpace V}
    (hmU : mU ≤ Subtype.instMeasurableSpace) (hmV : mV ≤ Subtype.instMeasurableSpace)
    {μ0 : Measure A0} {ν0 : Measure B0} (hU_null : μ0 Uᶜ = 0)
    {φ : U → V} {Φ : A0 → B0}
    (hφ_meas : Measurable[mU, mV] φ) (hΦ_mp : MeasurePreserving Φ μ0 ν0)
    (hcomm : ∀ u : U, (φ u : B0) = Φ u.1) :
    @MeasurePreserving U V mU mV φ
      ((@Measure.comap U A0 Subtype.instMeasurableSpace _ Subtype.val μ0).trim hmU)
      ((@Measure.comap V B0 Subtype.instMeasurableSpace _ Subtype.val ν0).trim hmV) := by
  refine @MeasurePreserving.mk U V mU mV φ _ _ hφ_meas (@Measure.ext V mV _ _ fun E hE ↦ ?_)
  have hφE : MeasurableSet[mU] (φ ⁻¹' E) := hφ_meas hE
  have himg_eq : (Subtype.val : U → A0) '' (φ ⁻¹' E) =
      Φ ⁻¹' ((Subtype.val : V → B0) '' E) ∩ U := by
    ext a
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    refine ⟨?_, fun ⟨⟨v, hvE, hΦa⟩, haU⟩ ↦ ?_⟩
    · rintro ⟨u, huE, rfl⟩
      exact ⟨⟨φ u, huE, hcomm u⟩, u.2⟩
    · refine ⟨⟨a, haU⟩, ?_, rfl⟩
      have hEq : φ ⟨a, haU⟩ = v := Subtype.ext ((hcomm ⟨a, haU⟩).trans hΦa.symm)
      rwa [hEq]
  have hU_inter : μ0 (Φ ⁻¹' ((Subtype.val : V → B0) '' E) ∩ U) =
      μ0 (Φ ⁻¹' ((Subtype.val : V → B0) '' E)) := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc
      μ0 (Φ ⁻¹' ((Subtype.val : V → B0) '' E))
        ≤ μ0 ((Φ ⁻¹' ((Subtype.val : V → B0) '' E) ∩ U) ∪ Uᶜ) := measure_mono fun a ha ↦ by
          by_cases haU : a ∈ U
          · exact Or.inl ⟨ha, haU⟩
          · exact Or.inr haU
      _ ≤ μ0 (Φ ⁻¹' ((Subtype.val : V → B0) '' E) ∩ U) + μ0 Uᶜ := measure_union_le _ _
      _ = μ0 (Φ ⁻¹' ((Subtype.val : V → B0) '' E) ∩ U) := by rw [hU_null, add_zero]
  have hcomapU : @Measure.comap U A0 Subtype.instMeasurableSpace _ Subtype.val μ0 (φ ⁻¹' E) =
      μ0 ((Subtype.val : U → A0) '' (φ ⁻¹' E)) :=
    @Measure.comap_apply U A0 (φ ⁻¹' E) Subtype.instMeasurableSpace _ Subtype.val
      Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hUm).measurableSet_image.mpr hs)
      μ0 (hmU _ hφE)
  have hcomapV : @Measure.comap V B0 Subtype.instMeasurableSpace _ Subtype.val ν0 E =
      ν0 ((Subtype.val : V → B0) '' E) :=
    @Measure.comap_apply V B0 E Subtype.instMeasurableSpace _ Subtype.val
      Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hVm).measurableSet_image.mpr hs)
      ν0 (hmV _ hE)
  rw [@Measure.map_apply U V mU mV _ φ hφ_meas E hE,
    trim_measurableSet_eq hmU hφE, trim_measurableSet_eq hmV hE,
    hcomapU, hcomapV, himg_eq, hU_inter,
    ← hΦ_mp.measure_preimage
      ((MeasurableEmbedding.subtype_coe hVm).measurableSet_image.mpr (hmV E hE)).nullMeasurableSet]

private lemma measurableSet_affineTriBiDomain (m : ℕ) [NeZero m] (N : ℝ) :
    MeasurableSet (affineTriBiDomain m N) := by
  have heq : affineTriBiDomain m N = affinePartSpace m N ∩
      (⋂ r : ℕ, (affineTriMap m N)^[r] ⁻¹' (affineTriZero m N ∪ affineTriOne m N)) ∩
      (⋂ l : ℕ, (affineTriMapInv m N)^[l] ⁻¹' (affineNablaZero m N ∪ affineNablaOne m N)) := by
    ext q; simp [mem_affineTriBiDomain_iff, and_assoc]
  rw [heq]
  exact ((isOpen_affinePartSpace N).measurableSet.inter (MeasurableSet.iInter fun r ↦
    ((measurable_affineTriMap m N).iterate r)
      ((isOpen_affineTriZero N).measurableSet.union (isOpen_affineTriOne N).measurableSet))).inter
    (MeasurableSet.iInter fun l ↦ ((measurable_affineTriMapInv m N).iterate l)
      ((isOpen_affineNablaZero N).measurableSet.union (isOpen_affineNablaOne N).measurableSet))

private lemma measurableSet_affineBaseTriFwdDomain (m : ℕ) [NeZero m] :
    MeasurableSet (affineBaseTriFwdDomain m) := by
  have heq : affineBaseTriFwdDomain m = affineSimplex m ∩
      ⋂ r : ℕ, (affineBaseTriMap m)^[r] ⁻¹' (affineSimplexZero m ∪ affineSimplexOne m) := by
    ext t; simp [mem_affineBaseTriFwdDomain_iff]
  rw [heq]
  exact isOpen_affineSimplex.measurableSet.inter (MeasurableSet.iInter fun r ↦
    ((measurable_affineBaseTriMap m).iterate r)
      (isOpen_affineSimplexZero.measurableSet.union isOpen_affineSimplexOne.measurableSet))

private lemma measurableSet_affineFastBiDomain (m : ℕ) [NeZero m] (N : ℝ) :
    MeasurableSet (affineFastBiDomain m N) := by
  have heq : affineFastBiDomain m N = affineNablaZero m N ∩
      (⋂ r : ℕ, (affineFastMap m N)^[r] ⁻¹' ⋃ n, affineFastDom m N n) ∩
      (⋂ l : ℕ, (affineFastMapInv m N)^[l] ⁻¹' ⋃ n, affineFastImg m N n) := by
    ext q; simp [mem_affineFastBiDomain_iff, and_assoc]
  rw [heq]
  exact ((isOpen_affineNablaZero N).measurableSet.inter (MeasurableSet.iInter fun r ↦
    ((measurable_affineFastMap m N).iterate r)
      (MeasurableSet.iUnion fun n ↦ (isOpen_affineFastDom N n).measurableSet))).inter
    (MeasurableSet.iInter fun l ↦ ((measurable_affineFastMapInv m N).iterate l)
      (MeasurableSet.iUnion fun n ↦ (isOpen_affineFastImg m N n).measurableSet))

private lemma measurableSet_affineBaseFastFwdDomain (m : ℕ) [NeZero m] :
    MeasurableSet (affineBaseFastFwdDomain m) := by
  have heq : affineBaseFastFwdDomain m = affineSimplex m ∩
      ⋂ r : ℕ, (affineBaseFastMap m)^[r] ⁻¹' ⋃ n, affineBaseFastDomain m n := by
    ext t; simp [mem_affineBaseFastFwdDomain_iff]
  rw [heq]
  exact isOpen_affineSimplex.measurableSet.inter (MeasurableSet.iInter fun r ↦
    ((measurable_affineBaseFastMap m).iterate r)
      (MeasurableSet.iUnion fun n ↦ (isOpen_affineBaseFastDomain n).measurableSet))

/-- Unification of Section 6.4 and Section 12.1: the extended affine triangle map $\tilde{T}^A$
on `affineTriBiDomain m N` equipped with trimmed Lebesgue measure is a measure-preserving
natural extension of the base affine triangle map $T^A$ on `affineBaseTriFwdDomain m` equipped
with trimmed `triInvariantMeasure m N` ($N > 0$). -/
theorem affine_isMeasurePreservingNaturalExtension (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    MeasureTheory.IsMeasurePreservingNaturalExtension
      (((volume.restrict (affinePartSpace m N)).comap Subtype.val).trim
        (affineTriCylinderSigma_le m N))
      (((triInvariantMeasure m N).comap Subtype.val).trim
        (affineBaseTriCylinderSigma_le m))
      (affineTriBiDomainEquiv m N) (affineBaseTriDomainMap m) (affineTriBiDomainProj m N) := by
  have hne := affine_natural_extension m hN
  have hU_null : (volume.restrict (affinePartSpace m N)) (affineTriBiDomain m N)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_affineTriBiDomain m N).compl,
      ← Set.sdiff_eq_compl_inter]
    exact volume_affinePartSpace_diff_biDomain_eq_zero m N
  refine ⟨hne, ?_, ?_⟩
  · exact measurePreserving_subtype_trim (measurableSet_affineTriBiDomain m N)
      (measurableSet_affineTriBiDomain m N) (affineTriCylinderSigma_le m N)
      (affineTriCylinderSigma_le m N) hU_null hne.measurable_T
      (measurePreserving_affineTriMap m N) (fun q ↦ affineTriBiDomainEquiv_apply m N q)
  · exact measurePreserving_subtype_trim (measurableSet_affineTriBiDomain m N)
      (measurableSet_affineBaseTriFwdDomain m) (affineTriCylinderSigma_le m N)
      (affineBaseTriCylinderSigma_le m) hU_null hne.measurable_proj
      (measurePreserving_fst_affinePartSpace m hN) (fun q ↦ affineTriBiDomainProj_apply m N q)

/-- Unification of Section 10.2 and Section 12.2: the extended affine fast map $\tilde{G}^A$
on `affineFastBiDomain m N` equipped with trimmed Lebesgue measure is a measure-preserving
natural extension of the base accelerated Gauss map $G^A$ on `affineBaseFastFwdDomain m`
equipped with trimmed `fastInvariantMeasure m N` ($N > 0$). -/
theorem fast_affine_isMeasurePreservingNaturalExtension (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    MeasureTheory.IsMeasurePreservingNaturalExtension
      (((volume.restrict (affineNablaZero m N)).comap Subtype.val).trim
        (affineFastCylinderSigma_le m N))
      (((fastInvariantMeasure m N).comap Subtype.val).trim
        (affineBaseFastCylinderSigma_le m))
      (affineFastBiDomainEquiv m N) (affineBaseFastDomainMap m) (affineFastBiDomainProj m N) := by
  have hne := fast_affine_natural_extension m hN
  have hU_null : (volume.restrict (affineNablaZero m N)) (affineFastBiDomain m N)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_affineFastBiDomain m N).compl,
      ← Set.sdiff_eq_compl_inter]
    exact volume_affineNablaZero_diff_biDomain_eq_zero m N
  refine ⟨hne, ?_, ?_⟩
  · exact measurePreserving_subtype_trim (measurableSet_affineFastBiDomain m N)
      (measurableSet_affineFastBiDomain m N) (affineFastCylinderSigma_le m N)
      (affineFastCylinderSigma_le m N) hU_null hne.measurable_T
      (measurePreserving_affineFastMap m N) (fun q ↦ affineFastBiDomainEquiv_apply m N q)
  · exact measurePreserving_subtype_trim (measurableSet_affineFastBiDomain m N)
      (measurableSet_affineBaseFastFwdDomain m) (affineFastCylinderSigma_le m N)
      (affineBaseFastCylinderSigma_le m) hU_null hne.measurable_proj
      (measurePreserving_fst_affineNablaZero m hN) (fun q ↦ affineFastBiDomainProj_apply m N q)

private def orderedAffineCone (k : ℕ) (b : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {t | t 0 < b ∧ StrictAnti t ∧ 0 < t (Fin.last k)}

private lemma affineSimplex_succ_eq_orderedAffineCone (k : ℕ) :
    affineSimplex (k + 1) = orderedAffineCone k 1 := by
  have hlast : affineIdxLast (k + 1) = Fin.last k := Fin.ext (by simp)
  ext t
  simp only [mem_affineSimplex_iff, orderedAffineCone, Set.mem_ofPred_eq, hlast]

private lemma measurableSet_orderedAffineCone (k : ℕ) (b : ℝ) :
    MeasurableSet (orderedAffineCone k b) := by
  have heq : orderedAffineCone k b = {t : Fin (k + 1) → ℝ | t 0 < b} ∩
      (⋂ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2},
        {t : Fin (k + 1) → ℝ | t p.1.2 < t p.1.1}) ∩
      {t : Fin (k + 1) → ℝ | 0 < t (Fin.last k)} := by
    ext t
    simp only [orderedAffineCone, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall, StrictAnti]
    tauto
  rw [heq]
  exact (((isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_iInter_of_finite fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
      isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1))).inter
    (isOpen_lt continuous_const (continuous_apply (Fin.last k)))).measurableSet

private lemma lintegral_orderedAffineCone (k : ℕ) (b : ℝ) :
    ∫⁻ t in orderedAffineCone k b, ENNReal.ofReal (1 / ∏ j : Fin k, t j.castSucc) =
      ENNReal.ofReal b := by
  induction k with
  | zero =>
      have hset : orderedAffineCone 0 b = Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) b) := by
        ext t
        simp only [orderedAffineCone, Fin.last_zero, Set.mem_ofPred_eq, Set.mem_pi,
          Set.mem_univ, Set.mem_Ioo, forall_const]
        refine ⟨fun ⟨ht0, _, hpos⟩ i ↦ ?_, fun h ↦ ?_⟩
        · rw [Subsingleton.elim i 0]; exact ⟨hpos, ht0⟩
        · exact ⟨(h 0).2, (Subsingleton.strictAnti (α := Fin 1) t), (h 0).1⟩
      have hconst : (fun t : Fin 1 → ℝ ↦ ENNReal.ofReal (1 / ∏ j : Fin 0, t j.castSucc)) =
          fun _ ↦ 1 := by
        ext t; simp
      rw [hconst, setLIntegral_const, one_mul, hset, volume_pi, Measure.pi_pi]
      simp [Real.volume_Ioo]
  | succ k ih =>
      let e : (Fin (k + 2) → ℝ) ≃ᵐ ℝ × (Fin (k + 1) → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))
      have hmp : MeasurePreserving e.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm e
      have ht_last : ∀ p : ℝ × (Fin (k + 1) → ℝ), e.symm p (Fin.last (k + 1)) = p.1 := fun p ↦ by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        exact Fin.insertNth_apply_same (α := fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1)) p.1 p.2
      have ht_cast : ∀ (p : ℝ × (Fin (k + 1) → ℝ)) (j : Fin (k + 1)),
          e.symm p j.castSucc = p.2 j := fun p j ↦ by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        rw [← Fin.succAbove_last_apply j]
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 2) ↦ ℝ)
          (Fin.last (k + 1)) p.1 p.2 j
      have hmem : ∀ p : ℝ × (Fin (k + 1) → ℝ),
          p ∈ e.symm ⁻¹' orderedAffineCone (k + 1) b ↔
            p.2 ∈ orderedAffineCone k b ∧ p.1 ∈ Set.Ioo (0 : ℝ) (p.2 (Fin.last k)) := by
        intro ⟨x, y⟩
        have ht0 : e.symm (x, y) 0 = y 0 := by
          rw [← Fin.castSucc_zero, ht_cast]
        refine ⟨fun ⟨h0, hanti, hpos⟩ ↦ ?_, fun ⟨⟨hy0, hyanti, _⟩, hx0, hxy⟩ ↦ ?_⟩
        · have hx0 : 0 < x := by simpa [ht_last] using hpos
          have hxy : x < y (Fin.last k) := by
            simpa [ht_last, ht_cast] using hanti (Fin.castSucc_lt_last (Fin.last k))
          refine ⟨⟨by simpa [ht0] using h0, fun a c hac ↦ ?_, hx0.trans hxy⟩, hx0, hxy⟩
          rw [← ht_cast (x, y) a, ← ht_cast (x, y) c]
          exact hanti (Fin.castSucc_lt_castSucc_iff.mpr hac)
        · refine ⟨by simpa [ht0] using hy0, fun u v huv ↦ ?_, by simpa [ht_last] using hx0⟩
          by_cases hv : v = Fin.last (k + 1)
          · subst hv
            have hu : u.1 < k + 1 := Fin.lt_def.mp huv
            let a : Fin (k + 1) := ⟨u.1, hu⟩
            have hau : a.castSucc = u := Fin.ext rfl
            rw [ht_last, ← hau, ht_cast]
            exact hxy.trans_le (hyanti.antitone (Fin.le_last a))
          · have hv_lt : v.1 < k + 1 := by
              have hle : v.1 < k + 2 := v.isLt
              have hne : v.1 ≠ k + 1 := fun h ↦ hv (Fin.ext h)
              omega
            have hu_lt : u.1 < k + 1 := lt_trans (Fin.lt_def.mp huv) hv_lt
            let a : Fin (k + 1) := ⟨u.1, hu_lt⟩
            let c : Fin (k + 1) := ⟨v.1, hv_lt⟩
            have hac : a < c := huv
            have hau : a.castSucc = u := Fin.ext rfl
            have hcv : c.castSucc = v := Fin.ext rfl
            rw [← hau, ← hcv, ht_cast, ht_cast]
            exact hyanti hac
      let S : Set (ℝ × (Fin (k + 1) → ℝ)) := e.symm ⁻¹' orderedAffineCone (k + 1) b
      have hSm : MeasurableSet S :=
        e.symm.measurable (measurableSet_orderedAffineCone (k + 1) b)
      let g : ℝ × (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
        fun p ↦ ENNReal.ofReal (1 / ∏ j : Fin (k + 1), p.2 j)
      have hg_meas : Measurable g :=
        ENNReal.measurable_ofReal.comp (measurable_const.div
          (Finset.measurable_prod _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
      have hpull : ∫⁻ t in orderedAffineCone (k + 1) b,
            ENNReal.ofReal (1 / ∏ j : Fin (k + 1), t j.castSucc) =
          ∫⁻ p in S, g p := by
        rw [← hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
          (fun t ↦ ENNReal.ofReal (1 / ∏ j : Fin (k + 1), t j.castSucc))
          (orderedAffineCone (k + 1) b)]
        refine setLIntegral_congr_fun hSm fun p _ ↦ ?_
        simp only [g, ht_cast]
      have hprod : ∫⁻ p in S, g p =
          ∫⁻ y : Fin (k + 1) → ℝ, ∫⁻ x : ℝ, S.indicator g (x, y) := by
        rw [← lintegral_indicator hSm, Measure.volume_eq_prod]
        exact lintegral_prod_symm' (S.indicator g) (hg_meas.indicator hSm)
      have hinner : ∀ y : Fin (k + 1) → ℝ,
          (∫⁻ x : ℝ, S.indicator g (x, y)) =
            (orderedAffineCone k b).indicator
              (fun y ↦ ENNReal.ofReal (1 / ∏ j : Fin k, y j.castSucc)) y := by
        intro y
        by_cases hy : y ∈ orderedAffineCone k b
        · rw [Set.indicator_of_mem hy]
          have hind : (fun x : ℝ ↦ S.indicator g (x, y)) =
              (Set.Ioo (0 : ℝ) (y (Fin.last k))).indicator
                (fun _ ↦ ENNReal.ofReal (1 / ∏ j : Fin (k + 1), y j)) := by
            ext x
            by_cases hx : x ∈ Set.Ioo (0 : ℝ) (y (Fin.last k))
            · have hxy : (x, y) ∈ S := (hmem (x, y)).mpr ⟨hy, hx⟩
              rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hx]
            · have hxy : (x, y) ∉ S := fun h ↦ hx ((hmem (x, y)).mp h).2
              rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hx]
          rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            sub_zero, ← ENNReal.ofReal_mul (by
              refine div_nonneg zero_le_one (Finset.prod_nonneg fun j _ ↦ ?_)
              exact (lt_of_lt_of_le hy.2.2 (hy.2.1.antitone (Fin.le_last j))).le)]
          congr 1
          have hylast : y (Fin.last k) ≠ 0 := hy.2.2.ne'
          rw [Fin.prod_univ_castSucc]
          field_simp [hylast]
        · rw [Set.indicator_of_notMem hy]
          have hzero : (fun x : ℝ ↦ S.indicator g (x, y)) = fun _ ↦ 0 := by
            ext x
            have hxy : (x, y) ∉ S := fun h ↦ hy ((hmem (x, y)).mp h).1
            exact Set.indicator_of_notMem hxy g
          rw [hzero, lintegral_zero]
      rw [hpull, hprod]
      simp_rw [hinner]
      rw [lintegral_indicator (measurableSet_orderedAffineCone k b)]
      exact ih

/-- For any dimension $m \ge 1$ and $N > 0$, the invariant measure `fastInvariantMeasure m N` has
finite total mass bounded by $N^m / m!$. -/
private lemma fastInvariantMeasure_univ_lt_top (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    fastInvariantMeasure m N Set.univ < ⊤ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  subst hk
  rw [fastInvariantMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let c : ℝ := N ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hc : 0 ≤ c := by positivity
  have hle : ∫⁻ t in affineSimplex (k + 1), ENNReal.ofReal (fiberVolumeFast (k + 1) N t) ≤
      ∫⁻ t in affineSimplex (k + 1),
        ENNReal.ofReal c * ENNReal.ofReal (1 / ∏ j : Fin k, t j.castSucc) := by
    refine setLIntegral_mono' isOpen_affineSimplex.measurableSet fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlast : affineIdxLast (k + 1) = Fin.last k := Fin.ext (by simp)
    have hprod_eq :
        (∏ i : Fin (k + 1), if i = affineIdxLast (k + 1) then 1 + t i else t i) =
          (∏ j : Fin k, t j.castSucc) * (1 + t (Fin.last k)) := by
      rw [hlast, Fin.prod_univ_castSucc, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ ((Fin.castSucc_lt_last j).ne h).elim]
    have hprod_pos : 0 < ∏ j : Fin k, t j.castSucc :=
      Finset.prod_pos fun j _ ↦ affineSimplex_pos ht j.castSucc
    have hlast_ge : 1 ≤ 1 + t (Fin.last k) := by linarith [affineSimplex_pos ht (Fin.last k)]
    have hden_le : ((k + 1).factorial : ℝ) * ∏ j : Fin k, t j.castSucc ≤
        ((k + 1).factorial : ℝ) * ((∏ j : Fin k, t j.castSucc) * (1 + t (Fin.last k))) := by
      gcongr
      exact le_mul_of_one_le_right hprod_pos.le hlast_ge
    have hden_pos : 0 < ((k + 1).factorial : ℝ) * ∏ j : Fin k, t j.castSucc :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))) hprod_pos
    rw [fiberVolumeFast_apply, hprod_eq]
    calc
      N ^ (k + 1) /
          (((k + 1).factorial : ℝ) * ((∏ j : Fin k, t j.castSucc) * (1 + t (Fin.last k))))
        ≤ N ^ (k + 1) / (((k + 1).factorial : ℝ) * ∏ j : Fin k, t j.castSucc) :=
          div_le_div_of_nonneg_left (pow_nonneg hN.le (k + 1)) hden_pos hden_le
      _ = c * (1 / ∏ j : Fin k, t j.castSucc) := by simp only [c]; ring
  calc
    ∫⁻ t in affineSimplex (k + 1), ENNReal.ofReal (fiberVolumeFast (k + 1) N t)
      ≤ ∫⁻ t in affineSimplex (k + 1),
          ENNReal.ofReal c * ENNReal.ofReal (1 / ∏ j : Fin k, t j.castSucc) := hle
    _ = ENNReal.ofReal c *
          ∫⁻ t in orderedAffineCone k 1, ENNReal.ofReal (1 / ∏ j : Fin k, t j.castSucc) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          affineSimplex_succ_eq_orderedAffineCone]
    _ = ENNReal.ofReal c * ENNReal.ofReal 1 := by
        rw [lintegral_orderedAffineCone k 1]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For any dimension $m \ge 1$ ($N > 0$), the two-sided accelerated Gauss natural extension
$\tilde{G}^A$ on `affineFastBiDomain m N` is ergodic with respect to trimmed Lebesgue measure if
and only if the base accelerated Gauss map $G^A$ on `affineBaseFastFwdDomain m` is ergodic with
respect to trimmed `fastInvariantMeasure m N`. -/
theorem fast_affine_ergodic_iff (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    @Ergodic (affineFastBiDomain m N) (affineFastCylinderSigma m N)
      (affineFastBiDomainEquiv m N)
      (((volume.restrict (affineNablaZero m N)).comap Subtype.val).trim
        (affineFastCylinderSigma_le m N)) ↔
    @Ergodic (affineBaseFastFwdDomain m) (affineBaseFastCylinderSigma m)
      (affineBaseFastDomainMap m)
      (((fastInvariantMeasure m N).comap Subtype.val).trim
        (affineBaseFastCylinderSigma_le m)) := by
  have hne := fast_affine_isMeasurePreservingNaturalExtension m hN
  let μX := ((volume.restrict (affineNablaZero m N)).comap Subtype.val).trim
    (affineFastCylinderSigma_le m N)
  let μY := ((fastInvariantMeasure m N).comap Subtype.val).trim
    (affineBaseFastCylinderSigma_le m)
  have hfin : @IsFiniteMeasure (affineFastBiDomain m N) (affineFastCylinderSigma m N) μX := by
    refine @IsFiniteMeasure.mk (affineFastBiDomain m N) (affineFastCylinderSigma m N) μX ?_
    have huniv : μX Set.univ = μY Set.univ := by
      have hmap := @MeasurePreserving.map_eq _ _ (affineFastCylinderSigma m N)
        (affineBaseFastCylinderSigma m) _ _ _ hne.measurePreserving_proj
      dsimp only [μY]
      rw [← hmap, @Measure.map_apply _ _ (affineFastCylinderSigma m N)
        (affineBaseFastCylinderSigma m) _ (affineFastBiDomainProj m N) hne.measurable_proj
        Set.univ (@MeasurableSet.univ _ (affineBaseFastCylinderSigma m)), Set.preimage_univ]
    rw [huniv]
    have hEmb := MeasurableEmbedding.subtype_coe (measurableSet_affineBaseFastFwdDomain m)
    have hY_le : μY Set.univ ≤ fastInvariantMeasure m N Set.univ := by
      dsimp only [μY]
      rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (affineBaseFastCylinderSigma m)),
        @Measure.comap_apply (affineBaseFastFwdDomain m) (Fin m → ℝ) Set.univ
          Subtype.instMeasurableSpace _ Subtype.val Subtype.val_injective
          (fun _ hs ↦ hEmb.measurableSet_image.mpr hs) _ MeasurableSet.univ]
      exact measure_mono (Set.subset_univ _)
    exact lt_of_le_of_lt hY_le (fastInvariantMeasure_univ_lt_top m hN)
  have hS : Measurable[affineBaseFastCylinderSigma m, affineBaseFastCylinderSigma m]
      (affineBaseFastDomainMap m) := by
    rw [affineBaseFastCylinderSigma_def]
    refine @measurable_generateFrom _ _ (MeasurableSpace.generateFrom _) _ _ ?_
    rintro _ ⟨fwd, rfl⟩
    have heq : (affineBaseFastDomainMap m) ⁻¹' (Subtype.val ⁻¹' affineBaseFastCylinder m fwd) =
        ⋃ n : ℕ, Subtype.val ⁻¹' affineBaseFastCylinder m (n :: fwd) := by
      ext t
      simp only [Set.mem_preimage, affineBaseFastDomainMap_apply, mem_affineBaseFastCylinder_iff,
        Set.mem_iUnion]
      refine ⟨fun ⟨hmap, hrest⟩ ↦ ?_, fun ⟨n, htA, hcons⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((mem_affineBaseFastFwdDomain_iff.mp t.2).2 0)
        refine ⟨n, (mem_affineBaseFastFwdDomain_iff.mp t.2).1, fun r hr ↦ ?_⟩
        cases r with
        | zero => simpa using hn
        | succ r =>
            rw [Function.iterate_succ_apply, List.getElem_cons_succ]
            exact hrest r (Nat.lt_of_succ_lt_succ hr)
      · have hn : t.1 ∈ affineBaseFastDomain m n := by simpa using hcons 0 (Nat.zero_lt_succ _)
        refine ⟨affineBaseFastMap_eq_step_of_mem hn ▸ affineBaseFastStep_mem_affineSimplex hn,
          fun r hr ↦ ?_⟩
        have h := hcons (r + 1) (Nat.succ_lt_succ hr)
        rw [Function.iterate_succ_apply, List.getElem_cons_succ] at h
        exact h
    rw [heq]
    exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom _) _ _ fun n ↦
      MeasurableSpace.measurableSet_generateFrom ⟨n :: fwd, rfl⟩
  exact @MeasureTheory.IsMeasurePreservingNaturalExtension.ergodic_iff
    (affineFastBiDomain m N) (affineBaseFastFwdDomain m)
    (affineFastCylinderSigma m N) (affineBaseFastCylinderSigma m)
    μX μY (affineFastBiDomainEquiv m N) (affineBaseFastDomainMap m)
    (affineFastBiDomainProj m N) hfin hne hS

end MeasurePreservingNaturalExtensions

end Papers.arxiv_2606_28014
