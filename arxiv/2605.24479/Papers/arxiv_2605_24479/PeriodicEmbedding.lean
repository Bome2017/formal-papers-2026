/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Piecewise-$C^1$ Torus Embeddings into 1D Periodic Sobolev Spaces

Continuous periodic piecewise-$C^1$ embedding into `UnitAddTorus.PeriodicSobolev 1 S 1`, piecewise
fundamental theorem of calculus on finite subdivisions, and Fourier/Parseval identities for
the $L^2$ norm, inner product, Dirichlet energy, and spatial mean
(`\label{lem:continuous_embed_disc}`).

## Main declarations (in `Papers.«arxiv-2605.24479»`)

* `piecewise_ftc_of_subdivision`, `periodicCircleLift`, `periodicCircleToL2`,
  `torusCoeff_periodicCircleToL2_aux`, `memPeriodicSobolev_periodicCircleToL2`, `toPeriodicSobolev`,
  `norm_sq_toL2_toPeriodicSobolev`, `inner_toL2_toPeriodicSobolev`,
  `periodicGradEnergy_toPeriodicSobolev`, `periodicMean_toL2_toPeriodicSobolev`

## Source correspondence

* `Manuscript_0521.tex`:
  * `\label{lem:continuous_embed_disc}`: `piecewise_ftc_of_subdivision`, `periodicCircleLift`,
    `toPeriodicSobolev`, `norm_sq_toL2_toPeriodicSobolev`, `inner_toL2_toPeriodicSobolev`,
    `periodicGradEnergy_toPeriodicSobolev`, `periodicMean_toL2_toPeriodicSobolev`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2605_24479

/-! ### 1. 1D Periodic Sobolev $H^1_{\mathrm{per}}(0, S)$ Embedding of Piecewise-$C^1$ Functions -/

section PeriodicEmbedding

/-- Piecewise fundamental theorem of calculus on a finite monotone subdivision
`s : Fin (n + 1) → ℝ`: if `f` is continuous on `[s 0, s (Fin.last n)]`, `f'` is
interval-integrable on `[s 0, s (Fin.last n)]`, and on every nondegenerate cell
`(s i.castSucc, s i.succ)` `f` has derivative `f'`, then
`f b - f a = ∫ u in a..b, f' u` for all `a, b ∈ [s 0, s (Fin.last n)]`. -/
theorem piecewise_ftc_of_subdivision {n : ℕ} {s : Fin (n + 1) → ℝ} (hs : Monotone s)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (s 0) (s (Fin.last n))))
    (hf' : IntervalIntegrable f' MeasureTheory.volume (s 0) (s (Fin.last n)))
    (hcell : ∀ i : Fin n, ∀ t ∈ Set.Ioo (s i.castSucc) (s i.succ), HasDerivAt f (f' t) t) :
    ∀ a b, a ∈ Set.Icc (s 0) (s (Fin.last n)) → b ∈ Set.Icc (s 0) (s (Fin.last n)) →
      f b - f a = ∫ u in a..b, f' u := by
  classical
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      f (s ⟨k, Nat.lt_succ_of_le hk⟩) - f (s 0) =
        ∫ u in (s 0)..(s ⟨k, Nat.lt_succ_of_le hk⟩), f' u := by
    intro k hk; induction k with
    | zero => simp
    | succ m ih =>
      let i : Fin n := ⟨m, Nat.lt_of_succ_le hk⟩
      have hi_le : s i.castSucc ≤ s i.succ := hs (Fin.castSucc_le_succ i)
      have hcell_sub : Set.Icc (s i.castSucc) (s i.succ) ⊆ Set.Icc (s 0) (s (Fin.last n)) :=
        Set.Icc_subset_Icc (hs (Fin.zero_le i.castSucc)) (hs (Fin.le_last i.succ))
      have h0i_sub : Set.uIcc (s 0) (s i.castSucc) ⊆ Set.uIcc (s 0) (s (Fin.last n)) := by
        rw [Set.uIcc_of_le (hs (Fin.zero_le i.castSucc)),
          Set.uIcc_of_le (hs (Fin.zero_le (Fin.last n)))]
        exact Set.Icc_subset_Icc le_rfl (hs (Fin.le_last i.castSucc))
      have hil_sub : Set.uIcc (s i.castSucc) (s i.succ) ⊆ Set.uIcc (s 0) (s (Fin.last n)) := by
        rw [Set.uIcc_of_le hi_le, Set.uIcc_of_le (hs (Fin.zero_le (Fin.last n)))]; exact hcell_sub
      have hstep := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hi_le (hf.mono hcell_sub)
        (hcell i) (hf'.mono_set hil_sub)).symm
      have hjoin := intervalIntegral.integral_add_adjacent_intervals
        (hf'.mono_set h0i_sub) (hf'.mono_set hil_sub)
      have ih_m := ih (Nat.le_of_succ_le hk)
      change f (s i.castSucc) - f (s 0) = ∫ u in (s 0)..(s i.castSucc), f' u at ih_m
      change f (s i.succ) - f (s 0) = ∫ u in (s 0)..(s i.succ), f' u; linarith
  have hfrom0 : ∀ t ∈ Set.Icc (s 0) (s (Fin.last n)), f t - f (s 0) = ∫ u in (s 0)..t, f' u := by
    intro t ht
    let T := Finset.univ.filter fun j : Fin (n + 1) ↦ s j ≤ t
    have hT : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, ht.1⟩⟩
    let k : Fin (n + 1) := T.max' hT
    have hsk_le : s k ≤ t := (Finset.mem_filter.1 (T.max'_mem hT)).2
    have hpre_k := hprefix k.1 (Nat.lt_succ_iff.1 k.2)
    change f (s k) - f (s 0) = ∫ u in (s 0)..(s k), f' u at hpre_k
    rcases eq_or_lt_of_le hsk_le with hkt | hkt
    · rw [← hkt]; exact hpre_k
    · have hk_lt_n : k.1 < n := by
        by_contra hge
        have hkeq : k = Fin.last n := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 k.2)
          (not_lt.1 hge))
        linarith [ht.2, show s (Fin.last n) < t from hkeq ▸ hkt]
      let i : Fin n := ⟨k.1, hk_lt_n⟩
      have ht_le_succ : t ≤ s i.succ := by
        by_contra hgt; push Not at hgt
        have hle := T.le_max' i.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt.le⟩)
        change i.succ.1 ≤ k.1 at hle; simp [i] at hle
      have hkt_sub : Set.Icc (s k) t ⊆ Set.Icc (s 0) (s (Fin.last n)) :=
        Set.Icc_subset_Icc (hs (Fin.zero_le k)) ht.2
      have h0k_sub : Set.uIcc (s 0) (s k) ⊆ Set.uIcc (s 0) (s (Fin.last n)) := by
        rw [Set.uIcc_of_le (hs (Fin.zero_le k)), Set.uIcc_of_le (hs (Fin.zero_le (Fin.last n)))]
        exact Set.Icc_subset_Icc le_rfl (hs (Fin.le_last k))
      have hkt_uIcc : Set.uIcc (s k) t ⊆ Set.uIcc (s 0) (s (Fin.last n)) := by
        rw [Set.uIcc_of_le hsk_le, Set.uIcc_of_le (hs (Fin.zero_le (Fin.last n)))]; exact hkt_sub
      have hstep : f t - f (s k) = ∫ u in (s k)..t, f' u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsk_le (hf.mono hkt_sub)
          (fun u hu ↦ hcell i u ⟨(show i.castSucc = k from Fin.ext rfl).symm ▸ hu.1,
            lt_of_lt_of_le hu.2 ht_le_succ⟩) (hf'.mono_set hkt_uIcc)).symm
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hf'.mono_set h0k_sub) (hf'.mono_set hkt_uIcc)]
  intro a b ha hb
  have hsub_a : Set.uIcc (s 0) a ⊆ Set.uIcc (s 0) (s (Fin.last n)) := by
    rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le (hs (Fin.zero_le (Fin.last n)))]
    exact Set.Icc_subset_Icc le_rfl ha.2
  have hsub_ab : Set.uIcc a b ⊆ Set.uIcc (s 0) (s (Fin.last n)) := by
    rw [Set.uIcc_of_le (hs (Fin.zero_le (Fin.last n)))]; exact Set.uIcc_subset_Icc ha hb
  linarith [intervalIntegral.integral_add_adjacent_intervals (hf'.mono_set hsub_a)
    (hf'.mono_set hsub_ab), hfrom0 a ha, hfrom0 b hb]

/-- Lift a function `f : ℝ → ℝ` on `[0, S]` (`0 < S`) to `UnitAddTorus (Fin 1)` by rescaling
`t ↦ f (S * t)` from `[0, 1)` onto `AddCircle (1 : ℝ)`. -/
def periodicCircleLift (S : ℝ) (f : ℝ → ℝ) (z : UnitAddTorus (Fin 1)) : ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (S * t)) (z 0)

/-- Definitional unfolding of `periodicCircleLift`. -/
theorem periodicCircleLift_def (S : ℝ) (f : ℝ → ℝ) (z : UnitAddTorus (Fin 1)) :
    periodicCircleLift S f z = AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (S * t)) (z 0) := rfl

@[simp, grind =]
theorem periodicCircleLift_apply (S : ℝ) (f : ℝ → ℝ) (z : UnitAddTorus (Fin 1)) :
    periodicCircleLift S f z = AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f (S * t)) (z 0) := rfl

/-- Evaluation of `periodicCircleLift S f` at a coordinate `t ∈ [0, 1)`. -/
theorem periodicCircleLift_coe {S : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    periodicCircleLift S f (fun _ ↦ (t : UnitAddCircle)) = f (S * t) := by
  simp only [periodicCircleLift_def, AddCircle.liftIco_zero_coe_apply ht]

/-- Evaluation of `periodicCircleLift S f` at `(s / S : UnitAddCircle)` for `s ∈ [0, S)`. -/
theorem periodicCircleLift_div {S : ℝ} (hS : 0 < S) (f : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) S) :
    periodicCircleLift S f (fun _ ↦ ((s / S : ℝ) : UnitAddCircle)) = f s := by
  rw [periodicCircleLift_coe f ⟨div_nonneg hs.1 hS.le, (div_lt_one hS).2 hs.2⟩,
    mul_div_cancel₀ _ hS.ne']

/-- If `f` is continuous on `[0, S]` with `f 0 = f S`, then `periodicCircleLift S f` is
continuous on `UnitAddTorus (Fin 1)`. -/
theorem continuous_periodicCircleLift {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S) :
    Continuous (periodicCircleLift S f) := by
  have hcont_t : ContinuousOn (fun t : ℝ ↦ f (S * t)) (Set.Icc 0 1) :=
    hf.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦
      ⟨mul_nonneg hS.le ht.1, mul_le_of_le_one_right hS.le ht.2⟩
  exact (AddCircle.liftIco_zero_continuous (by simpa only [mul_zero, mul_one] using hper)
    hcont_t).comp (continuous_apply 0)

/-- `periodicCircleLift S f` is in `L²(periodicBoxMeasure 1 S)` when `f` is continuous and
periodic on `[0, S]`. -/
lemma memLp_periodicCircleLift {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S) :
    MemLp (periodicCircleLift S f) 2 (UnitAddTorus.periodicBoxMeasure 1 S) :=
  let hcont := continuous_periodicCircleLift hS hf hper
  let ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont.norm.continuousOn
  MemLp.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun x ↦ hC ⟨x, trivial, rfl⟩)

/-- Embed a continuous `S`-periodic function `f` on `[0, S]` (`f 0 = f S`) into
`Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 S)`. -/
def periodicCircleToL2 {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S) :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 S) :=
  (memLp_periodicCircleLift hS hf hper).toLp (periodicCircleLift S f)

/-- Definitional unfolding of `periodicCircleToL2`. -/
theorem periodicCircleToL2_def {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S) :
    periodicCircleToL2 hS hf hper =
      (memLp_periodicCircleLift hS hf hper).toLp (periodicCircleLift S f) := rfl

private lemma integral_unitAddTorus_fin1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin 1) → E) :
    ∫ z : UnitAddTorus (Fin 1), g z = ∫ t in (0 : ℝ)..1, g (fun _ ↦ (t : UnitAddCircle)) := by
  let φ := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have hmp_pi : MeasurePreserving φ (volume : Measure (UnitAddTorus (Fin 1)))
      AddCircle.haarAddCircle := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact MeasureTheory.measurePreserving_funUnique
      (AddCircle.haarAddCircle (T := (1 : ℝ))) (Fin 1)
  have hinv_eq : ∀ u : UnitAddCircle, φ.symm u = fun _ : Fin 1 ↦ u := fun _ ↦ rfl
  rw [← hmp_pi.symm.integral_comp' (g := g),
    show (∫ u : UnitAddCircle, g (φ.symm u) ∂AddCircle.haarAddCircle) =
      ∫ u : UnitAddCircle, g (φ.symm u) by
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))]; simp,
    ← UnitAddCircle.intervalIntegral_preimage 0]
  simp_rw [zero_add, hinv_eq]

/-- Integral of `periodicCircleLift S f` over `UnitAddTorus (Fin 1)` (with unit Haar measure) equals
`S⁻¹ * ∫ t in 0..S, f t`. -/
theorem integral_periodicCircleLift {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ} :
    ∫ z : UnitAddTorus (Fin 1), periodicCircleLift S f z = S⁻¹ * ∫ t in (0 : ℝ)..S, f t := by
  rw [integral_unitAddTorus_fin1,
    show (∫ t in (0 : ℝ)..1, periodicCircleLift S f (fun _ ↦ (t : UnitAddCircle))) =
      ∫ t in (0 : ℝ)..1, f (S * t) by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae MeasureTheory.volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
      filter_upwards [hne] with t ht_ne ht_mem
      exact periodicCircleLift_coe f ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩]
  simpa [mul_zero, mul_one, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_left (f := f) (a := 0) (b := 1) hS.ne'

theorem torusCoeff_periodicCircleToL2_aux {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S) (k : Fin 1 → ℤ) :
    ((UnitAddTorus.torusCosCoeff (periodicCircleToL2 hS hf hper) k : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff (periodicCircleToL2 hS hf hper) k : ℝ) : ℂ) * I =
      S⁻¹ * ∫ t in (0 : ℝ)..S,
        fourier (-k 0) (((t / S : ℝ) : UnitAddCircle)) * (f t : ℂ) := by
  have hae : (periodicCircleToL2 hS hf hper : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      periodicCircleLift S f := by
    rw [periodicCircleToL2_def]
    exact (UnitAddTorus.ae_periodicBoxMeasure_iff hS).1
      (memLp_periodicCircleLift hS hf hper).coeFn_toLp
  rw [UnitAddTorus.torusCosCoeff_congr_ae hae, UnitAddTorus.torusSinCoeff_congr_ae hae]
  have hf_int : Integrable (periodicCircleLift S f) volume :=
    (continuous_periodicCircleLift hS hf hper).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : Integrable (fun z : UnitAddTorus (Fin 1) ↦
      (UnitAddTorus.mFourier (-k) z).re * periodicCircleLift S f z) volume :=
    hf_int.bdd_mul
      (Complex.continuous_re.comp (UnitAddTorus.mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (Complex.abs_re_le_norm _).trans (UnitAddTorus.norm_mFourier_apply (-k) z).le)
  have h2 : Integrable (fun z : UnitAddTorus (Fin 1) ↦
      (UnitAddTorus.mFourier (-k) z).im * periodicCircleLift S f z) volume :=
    hf_int.bdd_mul
      (Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (Complex.abs_im_le_norm _).trans (UnitAddTorus.norm_mFourier_apply (-k) z).le)
  have hsum_int :
      ((UnitAddTorus.torusCosCoeff (periodicCircleLift S f) k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff (periodicCircleLift S f) k : ℝ) : ℂ) * I =
        ∫ z : UnitAddTorus (Fin 1),
          UnitAddTorus.mFourier (-k) z * (periodicCircleLift S f z : ℂ) := by
    rw [UnitAddTorus.torusCosCoeff_def, UnitAddTorus.torusSinCoeff_def]; simp only [smul_eq_mul]
    have hi1 := (Complex.ofRealCLM.integral_comp_comm h1).symm
    have hi2 := (Complex.ofRealCLM.integral_comp_comm h2).symm
    simp only [Complex.ofRealCLM_apply] at hi1 hi2
    have himul := (integral_mul_const (μ := volume) I (fun z : UnitAddTorus (Fin 1) ↦
      (((UnitAddTorus.mFourier (-k) z).im * periodicCircleLift S f z : ℝ) : ℂ))).symm
    have hadd := integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).mul_const I)
    simp only [Complex.ofRealCLM_apply] at hadd
    rw [hi1, hi2, himul, ← hadd]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im])
  rw [hsum_int, integral_unitAddTorus_fin1]
  have hcongr :
      ∫ t in (0 : ℝ)..1,
          UnitAddTorus.mFourier (-k) (fun _ ↦ (t : UnitAddCircle)) *
            (periodicCircleLift S f (fun _ ↦ (t : UnitAddCircle)) : ℂ) =
        ∫ t in (0 : ℝ)..1, fourier (-k 0) (t : UnitAddCircle) * (f (S * t) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae MeasureTheory.volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
    filter_upwards [hne] with t ht_ne ht_mem
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Pi.neg_apply]
    rw [periodicCircleLift_coe f ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩]
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ fourier (-k 0) ((u / S : ℝ) : UnitAddCircle) * (f u : ℂ))
    (a := 0) (b := 1) hS.ne'
  simp only [mul_zero, mul_one, real_smul, Complex.ofReal_inv] at hsub
  have heq_fn :
      (fun t : ℝ ↦ fourier (-k 0) (t : UnitAddCircle) * (f (S * t) : ℂ)) =
        fun t : ℝ ↦ fourier (-k 0) (((S * t) / S : ℝ) : UnitAddCircle) * (f (S * t) : ℂ) := by
    ext t; rw [mul_div_cancel_left₀ _ hS.ne']
  rw [heq_fn, hsub]; simp

private lemma integral_fourier_mul_ftc {S : ℝ} (hS : 0 < S) {f f' : ℝ → ℝ}
    (hper : f 0 = f S) (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u)
    (n : ℤ) :
    ∫ t in (0 : ℝ)..S, fourier (-n) ((t / S : ℝ) : UnitAddCircle) * (f' t : ℂ) =
      (2 * Real.pi * I * n / S) *
        ∫ t in (0 : ℝ)..S, fourier (-n) ((t / S : ℝ) : UnitAddCircle) * (f t : ℂ) := by
  let e : ℝ → ℂ := fun t ↦ fourier (-n) ((t / S : ℝ) : UnitAddCircle)
  let c : ℂ := 2 * Real.pi * I * n / S
  have he_eq : e = fun t : ℝ ↦ fourier (-n) (t : AddCircle S) := by
    ext t; simp only [e, fourier_coe_apply]; congr 1; push_cast
    have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
    field_simp [hS0]
  have he_deriv (t : ℝ) : HasDerivAt e (-c * e t) t := by
    rw [he_eq]; simpa [e, c, he_eq, neg_div] using hasDerivAt_fourier_neg S n t
  have hf'_c : IntervalIntegrable (fun t ↦ (f' t : ℂ)) MeasureTheory.volume 0 S :=
    ⟨Complex.ofRealCLM.integrable_comp hf'.1, Complex.ofRealCLM.integrable_comp hf'.2⟩
  have hF_deriv : ∀ᵐ t, t ∈ Set.uIoc 0 S →
      HasDerivAt (fun t : ℝ ↦ (f 0 : ℂ) + ∫ u in (0 : ℝ)..t, (f' u : ℂ)) (f' t : ℂ) t := by
    filter_upwards [hf'_c.ae_hasDerivAt_integral] with t ht hmem
    exact (ht (Set.uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc).const_add (f 0 : ℂ)
  have hF_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ (f 0 : ℂ) + ∫ u in (0 : ℝ)..t, (f' u : ℂ)) 0 S :=
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hf'_c.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc)
  have he_ac : AbsolutelyContinuousOnInterval e 0 S := by
    refine ContDiffOn.absolutelyContinuousOnInterval (ContDiff.contDiffOn (𝕜 := ℝ) (n := 1) ?_)
    rw [he_eq]; simp only [fourier_coe_apply]
    have hcoe : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  have hF_eq : ∀ t ∈ Set.Icc (0 : ℝ) S,
      (f 0 : ℂ) + ∫ u in (0 : ℝ)..t, (f' u : ℂ) = (f t : ℂ) := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 S := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hS.le]; exact Set.Icc_subset_Icc le_rfl ht.2
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm (hf'.mono_set hsub)
    change ∫ u in (0 : ℝ)..t, (f' u : ℂ) = ((∫ u in (0 : ℝ)..t, f' u : ℝ) : ℂ) at hcomm
    have hft := hftc 0 t ⟨le_rfl, hS.le⟩ ht
    rw [hcomm]; norm_cast; linarith
  have hibp := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hF_ac
    (Eventually.of_forall fun t _ ↦ he_deriv t) hF_deriv
  have heS : e S = e 0 := by
    rw [he_eq]
    have h : (S : AddCircle S) = ((0 : ℝ) : AddCircle S) := by simp
    dsimp only; rw [h]
  have hF0 : (f 0 : ℂ) + ∫ u in (0 : ℝ)..0, (f' u : ℂ) = (f 0 : ℂ) := by simp
  rw [hF0, hF_eq S ⟨hS.le, le_rfl⟩, heS, ← hper, sub_self] at hibp
  have h1 : ∫ t in (0 : ℝ)..S, e t * (f' t : ℂ) =
      -∫ t in (0 : ℝ)..S, (-c * e t) * ((f 0 : ℂ) + ∫ u in (0 : ℝ)..t, (f' u : ℂ)) := by
    rw [eq_sub_iff_add_eq] at hibp; exact eq_neg_of_add_eq_zero_left hibp
  have h2 : ∫ t in (0 : ℝ)..S, (-c * e t) * ((f 0 : ℂ) + ∫ u in (0 : ℝ)..t, (f' u : ℂ)) =
      (-c) * ∫ t in (0 : ℝ)..S, e t * (f t : ℂ) := by
    rw [show (∫ t in (0 : ℝ)..S, (-c * e t) * ((f 0 : ℂ) + ∫ u in (0 : ℝ)..t, (f' u : ℂ))) =
        ∫ t in (0 : ℝ)..S, (-c) * (e t * (f t : ℂ)) from
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hS.le] at ht; rw [hF_eq t ⟨ht.1.le, ht.2⟩]; ring),
      intervalIntegral.integral_const_mul]
  rw [h1, h2]; simp only [e, c]; ring

private lemma hasSum_periodicFreqSq_torusCoeff_sq {S : ℝ} (hS : 0 < S) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    HasSum (fun k : Fin 1 → ℤ ↦
        S * UnitAddTorus.periodicFreqSq S k *
          (UnitAddTorus.torusCosCoeff (periodicCircleToL2 hS hf hper) k ^ 2 +
            UnitAddTorus.torusSinCoeff (periodicCircleToL2 hS hf hper) k ^ 2))
      (∫ t in (0 : ℝ)..S, (f' t) ^ 2) := by
  let g : ℝ → ℂ := fun t ↦ (f' t : ℂ)
  have hg_memLp : MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc 0 S)) := by
    rw [memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf'.1.1)]
    have hnorm_sq : (fun t ↦ ‖g t‖ ^ 2) = fun t ↦ (f' t) ^ 2 := by ext t; simp [g]
    rw [hnorm_sq]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hS.le).1 hf'_sq
  have hS0 : S ≠ 0 := hS.ne'
  have hcoeff_norm (k : Fin 1 → ℤ) :
      ‖fourierCoeffOn hS g (k 0)‖ ^ 2 =
        UnitAddTorus.periodicFreqSq S k *
          (UnitAddTorus.torusCosCoeff (periodicCircleToL2 hS hf hper) k ^ 2 +
            UnitAddTorus.torusSinCoeff (periodicCircleToL2 hS hf hper) k ^ 2) := by
    have hcoeff_eq :
        fourierCoeffOn hS g (k 0) =
          (2 * Real.pi * I * (k 0 : ℂ) / S) *
            (((UnitAddTorus.torusCosCoeff (periodicCircleToL2 hS hf hper) k : ℝ) : ℂ) +
              ((UnitAddTorus.torusSinCoeff (periodicCircleToL2 hS hf hper) k : ℝ) : ℂ) * I) := by
      rw [fourierCoeffOn_eq_integral, sub_zero, real_smul, one_div]
      have hibp := integral_fourier_mul_ftc hS hper hf' hftc (k 0)
      have hcongr :
          ∫ x in (0 : ℝ)..S, fourier (-k 0) (x : AddCircle S) • g x =
            ∫ x in (0 : ℝ)..S, fourier (-k 0) ((x / S : ℝ) : UnitAddCircle) * (f' x : ℂ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ by
          simp only [smul_eq_mul, g, fourier_coe_apply]; congr 2; push_cast
          have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS0
          field_simp [hSc])
      rw [hcongr, hibp, torusCoeff_periodicCircleToL2_aux hS hf hper k]; push_cast; ring
    rw [hcoeff_eq, norm_mul, mul_pow]
    have hnorm1 : ‖(2 * Real.pi * I * (k 0 : ℂ) / S)‖ ^ 2 = UnitAddTorus.periodicFreqSq S k := by
      have hdiv : (2 * Real.pi * I * (k 0 : ℂ) / S) =
          ((2 * Real.pi * (k 0 : ℝ) / S : ℝ) : ℂ) * I := by push_cast; ring
      rw [hdiv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_one]
    have hnorm2 :
        ‖((UnitAddTorus.torusCosCoeff (periodicCircleToL2 hS hf hper) k : ℝ) : ℂ) +
            ((UnitAddTorus.torusSinCoeff (periodicCircleToL2 hS hf hper) k : ℝ) : ℂ) * I‖ ^ 2 =
          UnitAddTorus.torusCosCoeff (periodicCircleToL2 hS hf hper) k ^ 2 +
            UnitAddTorus.torusSinCoeff (periodicCircleToL2 hS hf hper) k ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hnorm1, hnorm2]
  have hnorm_sq : (fun t ↦ ‖g t‖ ^ 2) = fun t ↦ (f' t) ^ 2 := by ext t; simp [g]
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hparseval_fin :
      HasSum (fun k : Fin 1 → ℤ ↦ ‖fourierCoeffOn hS g (k 0)‖ ^ 2)
        (S⁻¹ * ∫ t in (0 : ℝ)..S, (f' t) ^ 2) := by
    change HasSum ((fun n : ℤ ↦ ‖fourierCoeffOn hS g n‖ ^ 2) ∘ e) _
    exact e.hasSum_iff.2
      (by simpa only [sub_zero, smul_eq_mul, hnorm_sq] using hasSum_sq_fourierCoeffOn hS hg_memLp)
  have hscaled := hparseval_fin.mul_left S
  rw [← mul_assoc, mul_inv_cancel₀ hS0, one_mul] at hscaled
  exact hscaled.congr_fun fun k ↦ by rw [hcoeff_norm k]; ring

/-- **Periodic $H^1_{\mathrm{per}}(0, S)$ membership**: any continuous `S`-periodic function `f`
with square-integrable FTC derivative `f'` on `[0, S]` belongs to
`UnitAddTorus.MemPeriodicSobolev S 1`. -/
theorem memPeriodicSobolev_periodicCircleToL2 {S : ℝ} (hS : 0 < S) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    UnitAddTorus.MemPeriodicSobolev S 1 (periodicCircleToL2 hS hf hper) := by
  rw [UnitAddTorus.memPeriodicSobolev_iff]
  have h0 := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure hS
    (periodicCircleToL2 hS hf hper)).summable.mul_left S⁻¹
  have h1 := (hasSum_periodicFreqSq_torusCoeff_sq hS hf hper hf' hf'_sq hftc).summable.mul_left S⁻¹
  refine (h0.add h1).congr fun k ↦ ?_
  have hS0 : S ≠ 0 := hS.ne'
  simp only [pow_one]; field_simp [hS0]

/-- Embed a continuous `S`-periodic function `f` on `[0, S]` with square-integrable FTC derivative
`f'` into `UnitAddTorus.PeriodicSobolev 1 S 1` (`H^1_per(0, S)`). -/
def toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    UnitAddTorus.PeriodicSobolev 1 S 1 :=
  ⟨periodicCircleToL2 hS.out hf hper,
    memPeriodicSobolev_periodicCircleToL2 hS.out hf hper hf' hf'_sq hftc⟩

/-- Underlying `L²` value of `toPeriodicSobolev` is `periodicCircleToL2`. -/
@[simp, grind =]
theorem val_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    (toPeriodicSobolev hf hper hf' hf'_sq hftc).val = periodicCircleToL2 hS.out hf hper := rfl

/-- Underlying `L²` function of `toPeriodicSobolev` is `periodicCircleToL2`. -/
theorem toL2_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    (toPeriodicSobolev hf hper hf' hf'_sq hftc).toL2 = periodicCircleToL2 hS.out hf hper := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]; rfl

/-- Almost-everywhere equality `(toPeriodicSobolev ...).toL2 =ᵐ periodicCircleLift S f` on
`UnitAddTorus (Fin 1)`. -/
theorem coeFn_toL2_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    ((toPeriodicSobolev hf hper hf' hf'_sq hftc).toL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      periodicCircleLift S f := by
  rw [toL2_toPeriodicSobolev, periodicCircleToL2_def]
  exact (UnitAddTorus.ae_periodicBoxMeasure_iff hS.out).1
    (memLp_periodicCircleLift hS.out hf hper).coeFn_toLp

/-- `L²([0, S])` inner product identity for `toPeriodicSobolev`:
`⟪u.toL2, v.toL2⟫_ℝ = ∫ t in 0..S, f t * g t`. -/
theorem inner_toL2_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)]
    {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hperf : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftcf : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u)
    (hg : ContinuousOn g (Set.Icc 0 S)) (hperg : g 0 = g S)
    (hg' : IntervalIntegrable g' MeasureTheory.volume 0 S)
    (hg'_sq : IntervalIntegrable (fun t ↦ (g' t) ^ 2) MeasureTheory.volume 0 S)
    (hftcg : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → g b - g a = ∫ u in a..b, g' u) :
    ⟪(toPeriodicSobolev hf hperf hf' hf'_sq hftcf).toL2,
        (toPeriodicSobolev hg hperg hg' hg'_sq hftcg).toL2⟫_ℝ =
      ∫ t in (0 : ℝ)..S, f t * g t := by
  rw [L2.inner_def, UnitAddTorus.integral_periodicBoxMeasure_real hS.out.le, pow_one]
  have hint_eq :
      ∫ x : UnitAddTorus (Fin 1),
          ⟪(toPeriodicSobolev hf hperf hf' hf'_sq hftcf).toL2 x,
            (toPeriodicSobolev hg hperg hg' hg'_sq hftcg).toL2 x⟫_ℝ =
        ∫ x : UnitAddTorus (Fin 1), periodicCircleLift S (fun t ↦ f t * g t) x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toL2_toPeriodicSobolev hf hperf hf' hf'_sq hftcf,
      coeFn_toL2_toPeriodicSobolev hg hperg hg' hg'_sq hftcg] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx]
    simp only [periodicCircleLift_def, mul_comm]; rfl
  rw [hint_eq, integral_periodicCircleLift hS.out, ← mul_assoc, mul_inv_cancel₀ hS.out.ne', one_mul]

/-- `L²([0, S])` squared norm identity for `toPeriodicSobolev`:
`‖u.toL2‖ ^ 2 = ∫ t in 0..S, (f t) ^ 2`. -/
theorem norm_sq_toL2_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    ‖(toPeriodicSobolev hf hper hf' hf'_sq hftc).toL2‖ ^ 2 = ∫ t in (0 : ℝ)..S, (f t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    inner_toL2_toPeriodicSobolev hf hper hf' hf'_sq hftc hf hper hf' hf'_sq hftc]
  simp_rw [sq]

/-- Dirichlet gradient energy identity for `toPeriodicSobolev`. -/
theorem periodicGradEnergy_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    UnitAddTorus.periodicGradEnergy 1 S (toPeriodicSobolev hf hper hf' hf'_sq hftc) =
      ∫ t in (0 : ℝ)..S, (f' t) ^ 2 := by
  have h1 := UnitAddTorus.hasSum_periodicGradEnergy (toPeriodicSobolev hf hper hf' hf'_sq hftc)
  simp only [show (toPeriodicSobolev hf hper hf' hf'_sq hftc).val =
    periodicCircleToL2 hS.out hf hper from rfl, pow_one] at h1
  exact h1.unique (hasSum_periodicFreqSq_torusCoeff_sq hS.out hf hper hf' hf'_sq hftc)

/-- Spatial mean identity for `toPeriodicSobolev`. -/
theorem periodicMean_toL2_toPeriodicSobolev {S : ℝ} [hS : Fact (0 < S)] {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 S)) (hper : f 0 = f S)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hf'_sq : IntervalIntegrable (fun t ↦ (f' t) ^ 2) MeasureTheory.volume 0 S)
    (hftc : ∀ a b, a ∈ Set.Icc (0 : ℝ) S → b ∈ Set.Icc (0 : ℝ) S → f b - f a = ∫ u in a..b, f' u) :
    UnitAddTorus.periodicMean (toPeriodicSobolev hf hper hf' hf'_sq hftc).toL2 =
      S⁻¹ * ∫ t in (0 : ℝ)..S, f t := by
  rw [UnitAddTorus.periodicMean_def, UnitAddTorus.torusCosCoeff_zero,
    integral_congr_ae (coeFn_toL2_toPeriodicSobolev hf hper hf' hf'_sq hftc),
    integral_periodicCircleLift hS.out]

end PeriodicEmbedding


end Papers.arxiv_2605_24479

end
