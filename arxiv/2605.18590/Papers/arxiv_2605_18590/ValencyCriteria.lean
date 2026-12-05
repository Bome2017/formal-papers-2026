module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Nunokawa, Janusz Sokół, "On
   starlikeness of $p$-valent analytic functions", arXiv:2605.18590,
   https://arxiv.org/abs/2605.18590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.18590/README.md.
-/

public import Papers.arxiv_2605_18590.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Argument.Principle

/-!
# Classical $p$-Valency Criteria: Ozaki, Nunokawa, and Starlikeness

This module proves the classical $p$-valency criteria invoked in the paper under standard Lean
axioms: Ozaki's condition (`ozaki_atMostPValentOn`, `ozaki_atMostPValent`, `ozaki_isPValent`) via
the Hermite–Genocchi formula; the Kaplan–Umezawa winding bound (`winding_le_of_tangent_angle_bound`)
and Nunokawa's 1987 Theorem 8 (`nunokawa_tsukuba_thm8`); $p$-valent starlikeness
(`isPValent_of_re_jST_pos`); and repaired Lemma 1.3 (`nunokawa_tsukuba_lemma1_repaired`).

## Main declarations

- `Papers.«arxiv-2605.18590».ozaki_atMostPValentOn`,
  `Papers.«arxiv-2605.18590».ozaki_atMostPValent`,
  `Papers.«arxiv-2605.18590».ozaki_isPValent`
- `Papers.«arxiv-2605.18590».winding_le_of_tangent_angle_bound`
- `Papers.«arxiv-2605.18590».nunokawa_tsukuba_thm8`
- `Papers.«arxiv-2605.18590».isPValent_of_re_jST_pos`
- `Papers.«arxiv-2605.18590».nunokawa_tsukuba_lemma1_repaired`

## Source correspondence

In `MN_JS96.tex` (`arXiv:2605.18590`):

- Section 1, Ozaki's condition: `ozaki_atMostPValentOn`, `ozaki_atMostPValent`, `ozaki_isPValent`.
- Section 1, Lemma `\label{l3}` (repaired from $p$ to $1$, matching Nunokawa 1987 Theorem 1):
  `nunokawa_tsukuba_lemma1_repaired`.
- Section 2, Nunokawa 1987 Theorem 8 and $p$-valent starlikeness: `nunokawa_tsukuba_thm8`,
  `isPValent_of_re_jST_pos`.

## Formalization notes

Lemma `\label{l3}` in `arXiv:2605.18590` prints $\mathrm{Re}\{p + z f^{(p+1)}/f^{(p)}\} > 0$
instead of $\mathrm{Re}\{1 + z f^{(p+1)}/f^{(p)}\} > 0$; `nunokawa_tsukuba_lemma1_repaired`
formalizes the corrected statement.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Nat

namespace Papers.arxiv_2605_18590

/-! ### 1. Ozaki's condition via Hermite–Genocchi divided differences -/

section Ozaki

private noncomputable def divDiff : ∀ n : ℕ, (ℂ → ℂ) → (Fin (n + 1) → ℂ) → ℂ
  | 0, f, z => f (z 0)
  | n + 1, f, z => divDiff n (fun w ↦ (f w - f (z 0)) / (w - z 0)) (fun i ↦ z i.succ)

private noncomputable def hgIntegral : ∀ n : ℕ, (ℂ → ℂ) → (Fin (n + 1) → ℂ) → ℂ
  | 0, g, z => g (z 0)
  | n + 1, g, z => ∫ u in (0 : ℝ)..1,
      ((u : ℂ) ^ n) * hgIntegral n g (fun i ↦ ((1 - u : ℝ) : ℂ) * z 0 + (u : ℂ) * z i.succ)

private lemma divDiff_congr : ∀ {n : ℕ} {f₁ f₂ : ℂ → ℂ} {z : Fin (n + 1) → ℂ},
    (∀ i, f₁ (z i) = f₂ (z i)) → divDiff n f₁ z = divDiff n f₂ z
  | 0, _, _, _, h => h 0
  | n + 1, _, _, _, h => by dsimp only [divDiff]; exact divDiff_congr fun i ↦ by rw [h i.succ, h 0]

private lemma divDiff_zero : ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), divDiff n (fun _ ↦ 0) z = 0
  | 0, _ => rfl
  | n + 1, z => by
      dsimp only [divDiff]; rw [divDiff_congr (f₂ := fun _ ↦ 0) (fun _ ↦ by simp)]
      exact divDiff_zero n _

private lemma divDiff_const_eq_zero {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} {z : Fin (n + 1) → ℂ}
    {w : ℂ} (hc : ∀ i, f (z i) = w) : divDiff n f z = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  dsimp only [divDiff]
  rw [divDiff_congr (f₂ := fun _ ↦ 0) (fun i ↦ by rw [hc i.succ, hc 0, sub_self, zero_div])]
  exact divDiff_zero m _

private lemma divDiff_const_mul : ∀ (n : ℕ) (c : ℂ) (g : ℂ → ℂ) (z : Fin (n + 1) → ℂ),
    divDiff n (fun w ↦ c * g w) z = c * divDiff n g z
  | 0, _, _, _ => rfl
  | n + 1, c, g, z => by
      dsimp only [divDiff]
      rw [divDiff_congr (f₂ := fun w ↦ c * ((g w - g (z 0)) / (w - z 0)))
        (fun i ↦ by rw [← mul_sub, mul_div_assoc])]
      exact divDiff_const_mul n c _ _

private lemma divDiff_comp_affine : ∀ (n : ℕ) (g : ℂ → ℂ) (a : ℂ) {b : ℂ} (_ : b ≠ 0)
    (y : Fin (n + 1) → ℂ),
    divDiff n (fun w ↦ g (a + b * w)) y = b ^ n * divDiff n g (fun i ↦ a + b * y i)
  | 0, _, _, _, _, _ => by simp [divDiff]
  | n + 1, g, a, b, hb, y => by
      dsimp only [divDiff]
      let g' : ℂ → ℂ := fun ζ ↦ (g ζ - g (a + b * y 0)) / (ζ - (a + b * y 0))
      rw [divDiff_congr (f₂ := fun w ↦ b * g' (a + b * w)) fun i ↦ by
        dsimp only [g']
        rw [show (a + b * y i.succ) - (a + b * y 0) = b * (y i.succ - y 0) by ring]
        by_cases h0 : y i.succ - y 0 = 0
        · simp [h0]
        · field_simp [hb, h0]]
      rw [divDiff_const_mul, divDiff_comp_affine n g' a hb, pow_succ', mul_assoc]

private lemma divDiff_intervalIntegral : ∀ (n : ℕ) (F : ℝ → ℂ → ℂ) (z : Fin (n + 1) → ℂ),
    (∀ i, IntervalIntegrable (fun u ↦ F u (z i)) volume 0 1) →
    divDiff n (fun w ↦ ∫ u in (0 : ℝ)..1, F u w) z = ∫ u in (0 : ℝ)..1, divDiff n (F u) z
  | 0, _, _, _ => rfl
  | n + 1, F, z, hF => by
      dsimp only [divDiff]
      rw [divDiff_congr (f₂ := fun w ↦ ∫ u in (0 : ℝ)..1, (F u w - F u (z 0)) / (w - z 0))
        fun i ↦ by rw [← intervalIntegral.integral_sub (hF i.succ) (hF 0),
          intervalIntegral.integral_div]]
      exact divDiff_intervalIntegral n (fun u w ↦ (F u w - F u (z 0)) / (w - z 0))
        (fun i ↦ z i.succ) (fun i ↦ ((hF i.succ).sub (hF 0)).div_const _)

private lemma convex_seg_mem {D : Set ℂ} (hD : Convex ℝ D) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ D) (hz₂ : z₂ ∈ D) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂ ∈ D := by
  simpa [Complex.real_smul] using hD hz₁ hz₂ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

private lemma hgIntegral_continuousOn_and_re_pos {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) {g : ℂ → ℂ} (hg_cont : ContinuousOn g D)
    (hg_re : ∀ ζ ∈ D, 0 < (g ζ).re) :
    ∀ n : ℕ, ContinuousOn (hgIntegral n g) { z : Fin (n + 1) → ℂ | ∀ i, z i ∈ D } ∧
      ∀ z : Fin (n + 1) → ℂ, (∀ i, z i ∈ D) → 0 < (hgIntegral n g z).re
  | 0 => ⟨hg_cont.comp (continuous_apply 0).continuousOn (fun _ hz ↦ hz 0),
      fun z hz ↦ hg_re (z 0) (hz 0)⟩
  | n + 1 => by
      obtain ⟨ih_cont, ih_re⟩ := hgIntegral_continuousOn_and_re_pos hD_open hD_conv hg_cont hg_re n
      let U : Set (Fin (n + 2) → ℂ) := { z | ∀ i, z i ∈ D }
      have hU_open : IsOpen U := by
        simpa [U, Set.pi] using
          isOpen_set_pi Set.finite_univ (fun _ : Fin (n + 2) ↦ fun _ ↦ hD_open)
      let seg : (Fin (n + 2) → ℂ) × ℝ → (Fin (n + 1) → ℂ) :=
        fun p i ↦ ((1 - p.2 : ℝ) : ℂ) * p.1 0 + (p.2 : ℂ) * p.1 i.succ
      have hseg_c : Continuous seg := continuous_pi fun i ↦
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
          ((continuous_apply 0).comp continuous_fst)).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul
            ((continuous_apply i.succ).comp continuous_fst))
      have hseg_m : MapsTo seg (U ×ˢ Set.Icc (0 : ℝ) 1) { w : Fin (n + 1) → ℂ | ∀ i, w i ∈ D } :=
        fun p hp i ↦ convex_seg_mem hD_conv (hp.1 0) (hp.1 i.succ) hp.2
      let F : (Fin (n + 2) → ℂ) → ℝ → ℂ := fun z u ↦ ((u : ℂ) ^ n) * hgIntegral n g (seg (z, u))
      have hF_unc : ContinuousOn (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((Complex.continuous_ofReal.comp continuous_snd).pow n).continuousOn.mul
          (ih_cont.comp hseg_c.continuousOn hseg_m)
      refine ⟨fun z₀ hz₀ ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
        let K := Metric.closedBall z₀ (δ / 2)
        have hF_K : ContinuousOn (Function.uncurry F) (K ×ˢ Set.Icc (0 : ℝ) 1) :=
          hF_unc.mono (Set.prod_mono
            ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball) Subset.rfl)
        obtain ⟨C, hC⟩ :=
          ((isCompact_closedBall z₀ (δ / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hF_K
        have hsub : Continuous (fun z : K ↦ ∫ u in (0 : ℝ)..1, F z.1 u) :=
          intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ max C 0)
            (fun z ↦ by
              rw [Set.uIoc_of_le zero_le_one]
              exact ((hF_K.comp (continuous_const.prodMk continuous_id).continuousOn
                (fun u hu ↦ ⟨z.2, hu⟩)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
                measurableSet_Ioc)
            (fun z ↦ Eventually.of_forall fun u hu ↦ by
              rw [Set.uIoc_of_le zero_le_one] at hu
              exact (hC (z.1, u) ⟨z.2, Set.Ioc_subset_Icc_self hu⟩).trans (le_max_left _ _))
            intervalIntegrable_const
            (Eventually.of_forall fun u hu ↦ by
              rw [Set.uIoc_of_le zero_le_one] at hu
              exact continuousOn_iff_continuous_domRestrict.mp
                (hF_K.comp (continuous_id.prodMk continuous_const).continuousOn
                  (fun w hw ↦ ⟨hw, Set.Ioc_subset_Icc_self hu⟩)))
        exact ((continuousOn_iff_continuous_domRestrict.mpr hsub).continuousAt
          (Metric.closedBall_mem_nhds z₀ (half_pos hδ))).continuousWithinAt
      · have hFz_int : IntervalIntegrable (F z) volume 0 1 :=
          (hF_unc.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun u hu ↦ ⟨hz, hu⟩)).intervalIntegrable_of_Icc zero_le_one
        have hre_eq : (hgIntegral (n + 1) g z).re =
            ∫ u in (0 : ℝ)..1, u ^ n * (hgIntegral n g (seg (z, u))).re := by
          change Complex.reCLM (∫ u in (0 : ℝ)..1, F z u) = _
          rw [← Complex.reCLM.intervalIntegral_comp_comm hFz_int]
          exact intervalIntegral.integral_congr fun u _ ↦ by simp [F, ← Complex.ofReal_pow]
        rw [hre_eq]
        exact intervalIntegral.integral_pos zero_lt_one
          ((continuous_pow n).continuousOn.mul (Complex.continuous_re.comp_continuousOn
            (ih_cont.comp (hseg_c.comp (continuous_const.prodMk continuous_id)).continuousOn
              (fun u hu ↦ hseg_m ⟨hz, hu⟩))))
          (fun u hu ↦ mul_nonneg (pow_nonneg hu.1.le n)
            (ih_re _ (hseg_m ⟨hz, Set.Ioc_subset_Icc_self hu⟩)).le)
          ⟨1, right_mem_Icc.mpr zero_le_one, by
            simpa using ih_re _ (hseg_m ⟨hz, right_mem_Icc.mpr zero_le_one⟩)⟩

private lemma divDiff_eq_hgIntegral : ∀ (n : ℕ) {D : Set ℂ} (_ : IsOpen D) (_ : Convex ℝ D)
    {f : ℂ → ℂ} (_ : DifferentiableOn ℂ f D) {z : Fin (n + 1) → ℂ}
    (_ : Function.Injective z) (_ : ∀ i, z i ∈ D),
    divDiff n f z = hgIntegral n (iteratedDeriv n f) z
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, D, hD_open, hD_conv, f, hf, z, hz_inj, hzD => by
      have hdf : DifferentiableOn ℂ (deriv f) D := hf.deriv hD_open
      have hseg_int : ∀ i : Fin (n + 1), IntervalIntegrable
          (fun u : ℝ ↦ deriv f (((1 - u : ℝ) : ℂ) * z 0 + (u : ℂ) * z i.succ)) volume 0 1 :=
        fun i ↦ (hdf.continuousOn.comp
          (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
            continuous_const).add
            ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).continuousOn
          (fun u hu ↦ convex_seg_mem hD_conv (hzD 0) (hzD i.succ) hu)).intervalIntegrable_of_Icc
          zero_le_one
      have hftc : ∀ i : Fin (n + 1), (f (z i.succ) - f (z 0)) / (z i.succ - z 0) =
          ∫ u in (0 : ℝ)..1, deriv f (((1 - u : ℝ) : ℂ) * z 0 + (u : ℂ) * z i.succ) := fun i ↦ by
        have hne : z i.succ - z 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero i (hz_inj h)
        let γ : ℝ → ℂ := fun u ↦ ((1 - u : ℝ) : ℂ) * z 0 + (u : ℂ) * z i.succ
        have hγ_d : ∀ u : ℝ, HasDerivAt γ (z i.succ - z 0) u := fun u ↦
          (((by simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).ofReal_comp :
              HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (-1 : ℂ) u).mul_const (z 0)).add
            ((by simpa using (hasDerivAt_id u).ofReal_comp :
              HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) u).mul_const (z i.succ))).congr_deriv
            (by ring)
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hu
            exact (hf.differentiableAt (hD_open.mem_nhds
              (convex_seg_mem hD_conv (hzD 0) (hzD i.succ) hu))).hasDerivAt.comp u (hγ_d u))
          ((hseg_int i).mul_const (z i.succ - z 0))
        rw [Function.comp_apply, Function.comp_apply, show γ 0 = z 0 by simp [γ],
          show γ 1 = z i.succ by simp [γ], intervalIntegral.integral_mul_const] at heq
        exact ((eq_div_iff hne).mpr heq).symm
      dsimp only [divDiff, hgIntegral]
      rw [divDiff_congr (f₂ := fun w ↦ ∫ u in (0 : ℝ)..1,
            deriv f (((1 - u : ℝ) : ℂ) * z 0 + (u : ℂ) * w)) hftc,
        divDiff_intervalIntegral n _ (fun i ↦ z i.succ) hseg_int,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
      rw [divDiff_comp_affine n (deriv f) (((1 - u : ℝ) : ℂ) * z 0) hu_ne,
        divDiff_eq_hgIntegral n hD_open hD_conv hdf
          (fun i j hij ↦ Fin.succ_injective _ (hz_inj (mul_left_cancel₀ hu_ne
            (add_left_cancel hij))))
          (fun i ↦ convex_seg_mem hD_conv (hzD 0) (hzD i.succ) (Set.Ioc_subset_Icc_self hu)),
        iteratedDeriv_succ']

private lemma encard_le_of_forall_finset_card_le {s : Set ℂ} {p : ℕ}
    (h : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ s → F.card ≤ p) : s.encard ≤ p := by
  by_cases hfin : s.Finite
  · rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h hfin.toFinset (by rw [hfin.coe_toFinset])
  · obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hfin (p + 1)
    exact absurd (h F hF_sub) (by omega)

/-- **Ozaki's condition** on an open convex domain: if `f` is holomorphic on an open convex domain
`D ⊆ ℂ` and `0 < (iteratedDeriv p f z).re` for all `z ∈ D` (`1 ≤ p`), then `f` is at most
`p`-valent on `D`. -/
theorem ozaki_atMostPValentOn {p : ℕ} (hp : 1 ≤ p) {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hre : ∀ z ∈ D, 0 < (iteratedDeriv p f z).re) :
    IsAtMostPValentOn p D f := by
  refine ⟨hf, fun w ↦ encard_le_of_forall_finset_card_le fun F hF_sub ↦ ?_⟩
  by_contra hgt
  obtain ⟨G, hG_sub, hG_card⟩ := Finset.exists_subset_card_eq (by omega : p + 1 ≤ F.card)
  let e : Fin (p + 1) ≃ G := (Fintype.equivFinOfCardEq (by simp [hG_card])).symm
  let z : Fin (p + 1) → ℂ := fun i ↦ (e i).1
  have hz_mem : ∀ i, z i ∈ D ∩ f ⁻¹' {w} := fun i ↦ hF_sub (hG_sub (e i).2)
  have hdiff_p : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) D := fun m ↦ by
    induction m with
    | zero => exact hf
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hD_open
  have hpos := (hgIntegral_continuousOn_and_re_pos hD_open hD_conv (hdiff_p p).continuousOn hre p).2
    z (fun i ↦ (hz_mem i).1)
  have hzero : divDiff p f z = 0 := divDiff_const_eq_zero hp (fun i ↦ (hz_mem i).2)
  rw [divDiff_eq_hgIntegral p hD_open hD_conv hf (fun i j hij ↦ e.injective (Subtype.ext hij))
    (fun i ↦ (hz_mem i).1)] at hzero
  rw [hzero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- **Ozaki's condition** on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem ozaki_atMostPValent {p : ℕ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (iteratedDeriv p f z).re) :
    IsAtMostPValent p f :=
  ozaki_atMostPValentOn hp isOpen_ball (convex_ball (0 : ℂ) 1) hf hre

/-- **Ozaki's condition** for `IsPNormalizedAnalytic p`: if `f ∈ IsPNormalizedAnalytic p` satisfies
`0 < (iteratedDeriv p f z).re` on `Metric.ball (0 : ℂ) 1`, then `f` is `p`-valent in the unit
disc. -/
theorem ozaki_isPValent {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (iteratedDeriv p f z).re) :
    IsPValent p f :=
  hf.isPValent_of_isAtMostPValent (ozaki_atMostPValent hf.one_le hf.differentiableOn hre)

end Ozaki

/-! ### 2. Kaplan–Umezawa winding bound and argument-principle lift -/

section WindingAndArgumentPrinciple

/-- **Kaplan–Umezawa winding number bound**: if a regular closed curve `γ` has smooth radial
argument `ψ` of winding number `m` and continuous tangent angle `Φ` of turning number `p` that
never decreases by `π` or more (`∀ t₁ < t₂, -π < Φ t₂ - Φ t₁`), then `m ≤ p`. -/
theorem winding_le_of_tangent_angle_bound {γ : ℝ → ℂ} {Φ ψ : ℝ → ℝ} {p m : ℤ}
    (hγ_diff : ∀ t, HasDerivAt γ (deriv γ t) t)
    (hγ_ne : ∀ t, γ t ≠ 0)
    (hγ'_ne : ∀ t, deriv γ t ≠ 0)
    (hψ_diff : Differentiable ℝ ψ)
    (hψ_arg : ∀ t, γ t = ((‖γ t‖ : ℝ) : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I))
    (hψ_per : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * (m : ℝ) * Real.pi)
    (hΦ_cont : Continuous Φ)
    (hΦ_arg : ∀ t, deriv γ t = ((‖deriv γ t‖ : ℝ) : ℂ) * Complex.exp ((Φ t : ℂ) * Complex.I))
    (hΦ_per : ∀ t, Φ (t + 2 * Real.pi) = Φ t + 2 * (p : ℝ) * Real.pi)
    (hΦ_bound : ∀ t₁ t₂, t₁ < t₂ → -Real.pi < Φ t₂ - Φ t₁) :
    m ≤ p := by
  have hψ_deriv_eq : ∀ t : ℝ, ‖γ t‖ * deriv ψ t = -‖deriv γ t‖ * Real.sin (ψ t - Φ t) := by
    intro t
    let E : ℝ → ℂ := fun s ↦ Complex.exp (-((ψ s : ℂ) * Complex.I))
    have hE_d : HasDerivAt E (E t * (-(((deriv ψ t : ℝ) : ℂ) * Complex.I))) t :=
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hψ_diff t).hasDerivAt).mul_const
        Complex.I).neg).cexp
    have him0 : HasDerivAt (fun s ↦ (γ s * E s).im) 0 t := by
      have h0 : (fun s ↦ (γ s * E s).im) = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
        dsimp [E]; rw [hψ_arg s, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
          mul_one, Complex.ofReal_im]
      rw [h0]; exact hasDerivAt_const t 0
    have him_eq : (deriv γ t * E t +
        γ t * (E t * (-(((deriv ψ t : ℝ) : ℂ) * Complex.I)))).im = 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hγ_diff t).mul hE_d)).unique him0
    have h1 : deriv γ t * E t =
        ((‖deriv γ t‖ : ℝ) : ℂ) * Complex.exp (((Φ t - ψ t : ℝ) : ℂ) * Complex.I) := by
      dsimp [E]; conv_lhs => rw [hΦ_arg t]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have h2 : γ t * (E t * (-(((deriv ψ t : ℝ) : ℂ) * Complex.I))) =
        -(((‖γ t‖ * deriv ψ t : ℝ) : ℂ) * Complex.I) := by
      dsimp [E]; conv_lhs => rw [hψ_arg t]
      rw [mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, one_mul]; push_cast; ring
    rw [h1, h2] at him_eq
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im] at him_eq
    rw [show Real.sin (Φ t - ψ t) = -Real.sin (ψ t - Φ t) by rw [← Real.sin_neg, neg_sub]]
      at him_eq
    linarith
  by_contra hlt; push Not at hlt
  have hmp_pos : (0 : ℝ) < ((m - p : ℤ) : ℝ) := by exact_mod_cast (sub_pos.mpr hlt)
  let D : ℝ → ℝ := fun t ↦ ψ t - Φ t
  have hD_cont : Continuous D := hψ_diff.continuous.sub hΦ_cont
  have hD_nat : ∀ n : ℕ, D (2 * (n : ℝ) * Real.pi) =
      D 0 + 2 * (n : ℝ) * ((m - p : ℤ) : ℝ) * Real.pi := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show 2 * ((n + 1 : ℕ) : ℝ) * Real.pi = 2 * (n : ℝ) * Real.pi + 2 * Real.pi by
          push_cast; ring]
        dsimp [D] at ih ⊢; rw [hψ_per, hΦ_per]; push_cast at ih ⊢; linarith
  let k : ℤ := ⌈D 0 / (2 * Real.pi)⌉
  have hk_ge : D 0 ≤ 2 * (k : ℝ) * Real.pi := by
    have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    linarith [(div_le_iff₀ h2pi).mp (Int.le_ceil (D 0 / (2 * Real.pi)))]
  have hstep_pos : 0 < 2 * ((m - p : ℤ) : ℝ) * Real.pi := by positivity [Real.pi_pos]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((2 * (k : ℝ) + 1) * Real.pi - D 0) /
    (2 * ((m - p : ℤ) : ℝ) * Real.pi))
  let T : ℝ := 2 * ((max N₀ 1 : ℕ) : ℝ) * Real.pi
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))
    positivity [Real.pi_pos]
  have hDT_gt : (2 * (k : ℝ) + 1) * Real.pi < D T := by
    have h1 := (div_lt_iff₀ hstep_pos).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1)))
    dsimp [T]; rw [hD_nat]; linarith
  let S₂ : Set ℝ := { t ∈ Set.Icc 0 T | (2 * (k : ℝ) + 1) * Real.pi ≤ D t }
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ :=
    (isClosed_Icc.inter (isClosed_le continuous_const hD_cont)).csInf_mem
      ⟨T, ⟨hT_pos.le, le_rfl⟩, hDT_gt.le⟩ hS₂_bdd
  have ht₂_pos : 0 < t₂ := by
    by_contra hle; have := ht₂_mem.2
    rw [le_antisymm (not_lt.mp hle) ht₂_mem.1.1] at this; linarith [Real.pi_pos]
  have hD_lt_Ico : ∀ t ∈ Set.Ico 0 t₂, D t < (2 * (k : ℝ) + 1) * Real.pi := fun t ht ↦ by
    by_contra hge
    exact (not_lt_of_ge (csInf_le hS₂_bdd ⟨⟨ht.1, ht.2.le.trans ht₂_mem.1.2⟩, not_lt.mp hge⟩)) ht.2
  have hDt₂_eq : D t₂ = (2 * (k : ℝ) + 1) * Real.pi := by
    refine le_antisymm ?_ ht₂_mem.2
    have : (𝓝[Set.Ico 0 t₂] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico ht₂_pos.ne]; exact right_mem_Icc.mpr ht₂_pos.le)
    exact le_of_tendsto hD_cont.continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hD_lt_Ico t ht).le)
  let S₁ : Set ℝ := { t ∈ Set.Icc 0 t₂ | D t ≤ 2 * (k : ℝ) * Real.pi }
  have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun _ ht ↦ ht.1.2⟩
  let t₁ : ℝ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ :=
    (isClosed_Icc.inter (isClosed_le hD_cont continuous_const)).csSup_mem
      ⟨0, ⟨le_rfl, ht₂_pos.le⟩, hk_ge⟩ hS₁_bdd
  have ht₁₂ : t₁ < t₂ := by
    by_contra hge; have := ht₁_mem.2
    rw [le_antisymm ht₁_mem.1.2 (not_lt.mp hge), hDt₂_eq] at this; linarith [Real.pi_pos]
  have hD_Ioo : ∀ t ∈ Set.Ioo t₁ t₂,
      2 * (k : ℝ) * Real.pi < D t ∧ D t < (2 * (k : ℝ) + 1) * Real.pi := fun t ht ↦
    ⟨by by_contra hle
        exact (not_lt_of_ge (le_csSup hS₁_bdd
          ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2.le⟩, not_lt.mp hle⟩)) ht.1,
      hD_lt_Ico t ⟨ht₁_mem.1.1.trans ht.1.le, ht.2⟩⟩
  have hDt₁_eq : D t₁ = 2 * (k : ℝ) * Real.pi := by
    refine le_antisymm ht₁_mem.2 ?_
    have : (𝓝[Set.Ioo t₁ t₂] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo ht₁₂.ne]; exact left_mem_Icc.mpr ht₁₂.le)
    exact ge_of_tendsto hD_cont.continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hD_Ioo t ht).1.le)
  have hψ_lt : ψ t₂ < ψ t₁ :=
    (strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) hψ_diff.continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; obtain ⟨hlo, hhi⟩ := hD_Ioo t ht
      have hsin : 0 < Real.sin (D t) := by
        rw [← Real.sin_sub_int_mul_two_pi (D t) k]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hprod : ‖γ t‖ * deriv ψ t < 0 := by
        rw [hψ_deriv_eq t]; nlinarith [norm_pos_iff.mpr (hγ'_ne t)]
      nlinarith [norm_pos_iff.mpr (hγ_ne t)])
      (left_mem_Icc.mpr ht₁₂.le) (right_mem_Icc.mpr ht₁₂.le) ht₁₂
  have h1 : ψ t₂ - Φ t₂ = (2 * (k : ℝ) + 1) * Real.pi := hDt₂_eq
  have h2 : ψ t₁ - Φ t₁ = 2 * (k : ℝ) * Real.pi := hDt₁_eq
  linarith [hΦ_bound t₁ t₂ ht₁₂]

private lemma finite_zeros_on_closedBall {g : ℂ → ℂ} {R : ℝ} (hR1 : R < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) :
    { z ∈ Metric.closedBall (0 : ℂ) R | g z = 0 }.Finite := by
  let Z : Set ℂ := { z ∈ Metric.closedBall (0 : ℂ) R | g z = 0 }
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hZ_closed : IsClosed Z :=
    (hg.continuousOn.mono (closedBall_subset_ball hR1)).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton
  refine ((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hZ_closed (fun _ hz ↦ hz.1)).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  rintro ⟨z, hz⟩
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hz.1
  rcases (hg_an z hz_ball).eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
  · obtain ⟨w, hw_ball, hgw⟩ := hg_ne
    exact absurd (hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected hz_ball hev0 hw_ball) hgw
  · rw [eventually_nhdsWithin_iff] at hevne
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.mp hevne
    have hopen : IsOpen ((Subtype.val : Z → ℂ) ⁻¹' U) := hU_open.preimage continuous_subtype_val
    have heq : ((Subtype.val : Z → ℂ) ⁻¹' U) = {⟨z, hz⟩} := by
      ext ⟨w, hw⟩; simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
      exact ⟨fun hwU ↦ by by_contra hne; exact hU_sub hwU hne hw.2, fun h ↦ h ▸ hzU⟩
    rwa [heq] at hopen

private lemma exists_radius_avoiding_zeros {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0)
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ z ∈ F, z ∈ Metric.ball (0 : ℂ) r) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r, g z ≠ 0) := by
  let m : ℝ := if hne : F.Nonempty then F.sup' hne (fun z ↦ ‖z‖) else 0
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]; split_ifs with hne
    · obtain ⟨z, hz⟩ := hne; exact (norm_nonneg z).trans (Finset.le_sup' (fun w ↦ ‖w‖) hz)
    · exact le_rfl
  have hm_lt1 : m < 1 := by
    dsimp [m]; split_ifs with hne
    · rw [Finset.sup'_lt_iff]; exact fun z hz ↦ mem_ball_zero_iff.mp (hF hz)
    · exact one_pos
  have hm_ge : ∀ z ∈ F, ‖z‖ ≤ m := fun z hz ↦ by
    dsimp [m]; split_ifs with hne
    · exact Finset.le_sup' (fun w ↦ ‖w‖) hz
    · exact absurd ⟨z, hz⟩ hne
  let R : ℝ := (m + 1) / 2
  have hmR : m < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  obtain ⟨r, hr_Ioo, hr_not⟩ :=
    ((Set.Ioo_infinite hmR).sdiff ((finite_zeros_on_closedBall hR1 hg hg_ne).image norm)).nonempty
  refine ⟨r, lt_of_le_of_lt hm_nonneg hr_Ioo.1, hr_Ioo.2.trans hR1,
    fun z hz ↦ mem_ball_zero_iff.mpr ((hm_ge z hz).trans_lt hr_Ioo.1), fun z hz hg0 ↦ ?_⟩
  exact hr_not ⟨z, ⟨mem_closedBall_zero_iff.mpr
    ((mem_sphere_zero_iff_norm.mp hz).le.trans hr_Ioo.2.le), hg0⟩, mem_sphere_zero_iff_norm.mp hz⟩

private lemma exists_smooth_arg_lift_of_sphere_ne_zero {g : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, g z ≠ 0) :
    ∃ (ψ : ℝ → ℝ) (N : ℕ), Differentiable ℝ ψ ∧
      (∀ t : ℝ, deriv ψ t = (deriv (fun s ↦ g (circleMap 0 r s)) t / g (circleMap 0 r t)).im) ∧
      (∀ t : ℝ, g (circleMap 0 r t) =
        ((‖g (circleMap 0 r t)‖ : ℝ) : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I)) ∧
      (∀ t : ℝ, ψ (t + 2 * Real.pi) = ψ t + 2 * (N : ℝ) * Real.pi) ∧
      (∀ F : Finset ℂ, (F : Set ℂ) ⊆ Metric.ball (0 : ℂ) r ∩ g ⁻¹' {0} → F.card ≤ N) ∧
      (circleIntegral (logDeriv g) 0 r = 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ)) := by
  have hg_not_zero : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 :=
    ⟨(r : ℂ), by rw [mem_ball_zero_iff]; simpa [abs_of_pos hr0] using hr1,
      hg_ne (r : ℂ) (by rw [mem_sphere_zero_iff_norm]; simp [abs_of_pos hr0])⟩
  have hZ_fin := finite_zeros_on_closedBall hr1 hg hg_not_zero
  let S : Finset ℂ := hZ_fin.toFinset
  have hS_ball : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) r := fun z hz ↦ by
    have hm := hZ_fin.mem_toFinset.mp hz
    exact mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hm.1)
      fun heq ↦ hg_ne z (mem_sphere_zero_iff_norm.mpr heq) hm.2)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hord_ne_top : ∀ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderAt g z ≠ ⊤ := fun z hz ht ↦ by
    obtain ⟨w, hw1, hgw⟩ := hg_not_zero
    exact hgw (hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected (closedBall_subset_ball hr1 hz)
      (analyticOrderAt_eq_top.mp ht) hw1)
  let N : ℕ := ∑ z ∈ S, analyticOrderNatAt g z
  have hAP : circleIntegral (logDeriv g) 0 r = 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) := by
    have h1 := TauCeti.Contour.argumentPrinciple hr0.le S (fun z ↦ (analyticOrderNatAt g z : ℤ))
      (fun z hz ↦ (hg_an z (closedBall_subset_ball hr1 hz)).meromorphicAt) hS_ball
      (fun z hz hne0 ↦ hZ_fin.mem_toFinset.mpr
        ⟨hz, Classical.byContradiction fun hgz ↦ hne0 <| by
          rw [(hg_an z (closedBall_subset_ball hr1 hz)).meromorphicOrderAt_eq,
            (hg_an z (closedBall_subset_ball hr1 hz)).analyticOrderAt_eq_zero.mpr hgz]; rfl⟩)
      (fun z hz ↦ by
        have hzc := ball_subset_closedBall (hS_ball hz)
        rw [(hg_an z (closedBall_subset_ball hr1 hzc)).meromorphicOrderAt_eq,
          ← Nat.cast_analyticOrderNatAt (hord_ne_top z hzc)]; rfl)
    simpa [N] using h1
  have hF_le : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ Metric.ball (0 : ℂ) r ∩ g ⁻¹' {0} → F.card ≤ N :=
    fun F hF ↦ (Finset.card_le_card fun z hz ↦
      hZ_fin.mem_toFinset.mpr ⟨ball_subset_closedBall (hF hz).1, (hF hz).2⟩).trans <| by
        rw [show S.card = ∑ _z ∈ S, (1 : ℕ) by simp]
        exact Finset.sum_le_sum fun z hz ↦ by
          have hm := hZ_fin.mem_toFinset.mp hz; by_contra hlt
          have hord0 : analyticOrderAt g z = 0 := by
            simpa [show analyticOrderNatAt g z = 0 by omega] using
              (Nat.cast_analyticOrderNatAt (hord_ne_top z hm.1)).symm
          exact ((hg_an z (closedBall_subset_ball hr1 hm.1)).analyticOrderAt_eq_zero.mp hord0) hm.2
  let γ : ℝ → ℂ := fun t ↦ g (circleMap 0 r t)
  have hcm_ball : ∀ t : ℝ, circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ↦ closedBall_subset_ball hr1 (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0.le t))
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t ↦ hg_ne _ (circleMap_mem_sphere 0 hr0.le t)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (deriv g (circleMap 0 r t) * deriv (circleMap 0 r) t) t :=
    fun t ↦ (hg.differentiableAt (isOpen_ball.mem_nhds (hcm_ball t))).hasDerivAt.comp t
      (by rw [deriv_circleMap]; exact hasDerivAt_circleMap 0 r t)
  let u : ℝ → ℂ := fun t ↦ deriv γ t / γ t
  have hu_eq : ∀ t : ℝ, u t = deriv (circleMap 0 r) t • logDeriv g (circleMap 0 r t) := fun t ↦ by
    dsimp [u, γ]; rw [(hγ_d t).deriv, logDeriv_apply]; ring
  have hu_cont : Continuous u := by
    rw [show u = fun t ↦ (deriv g (circleMap 0 r t) * (circleMap 0 r t * Complex.I)) / γ t from
      funext fun t ↦ by dsimp [u]; rw [(hγ_d t).deriv, deriv_circleMap]]
    exact (((hg.deriv isOpen_ball).continuousOn.comp_continuous (continuous_circleMap 0 r)
      hcm_ball).mul ((continuous_circleMap 0 r).mul continuous_const)).div
      (hg.continuousOn.comp_continuous (continuous_circleMap 0 r) hcm_ball) hγ_ne
  have hu_per : Function.Periodic u (2 * Real.pi) := fun t ↦ by
    rw [hu_eq, hu_eq, deriv_circleMap, deriv_circleMap, periodic_circleMap 0 r t]
  let L : ℝ → ℂ := fun t ↦ Complex.log (γ 0) + ∫ s in (0 : ℝ)..t, u s
  have hL_d : ∀ t : ℝ, HasDerivAt L (u t) t := fun t ↦ by
    simpa [L] using (intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt).const_add (Complex.log (γ 0))
  have hγ_exp : ∀ t : ℝ, γ t = Complex.exp (L t) := fun t ↦ by
    have hcd : ∀ s : ℝ, HasDerivAt (fun x ↦ γ x * Complex.exp (-L x)) 0 s := fun s ↦
      (((hγ_d s).congr_deriv (hγ_d s).deriv.symm).mul (hL_d s).neg.cexp).congr_deriv
        (by dsimp [u]; field_simp [hγ_ne s]; ring)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hcd s).differentiableAt)
      (fun s ↦ (hcd s).deriv) t 0
    have h0 : γ 0 * Complex.exp (-L 0) = 1 := by
      dsimp [L]; rw [intervalIntegral.integral_same, add_zero, Complex.exp_neg,
        Complex.exp_log (hγ_ne 0), mul_inv_cancel₀ (hγ_ne 0)]
    calc γ t = (γ t * Complex.exp (-L t)) * Complex.exp (L t) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (L t) := by rw [hc.trans h0, one_mul]
  let ψ : ℝ → ℝ := fun t ↦ (L t).im
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (u t).im t := fun t ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hL_d t)
  refine ⟨ψ, N, fun t ↦ (hψ_d t).differentiableAt, fun t ↦ (hψ_d t).deriv, fun t ↦ ?_,
    fun t ↦ ?_, hF_le, hAP⟩
  · change γ t = ((‖γ t‖ : ℝ) : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I)
    rw [hγ_exp t, Complex.norm_exp]; dsimp [ψ]
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · have hL_per : L (t + 2 * Real.pi) - L t = 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) := by
      have hsub : L (t + 2 * Real.pi) - L t = ∫ s in t..(t + 2 * Real.pi), u s := by
        dsimp [L]; rw [add_sub_add_left_eq_sub, sub_eq_iff_eq_add',
          intervalIntegral.integral_add_adjacent_intervals
            (hu_cont.intervalIntegrable 0 t) (hu_cont.intervalIntegrable t (t + 2 * Real.pi))]
      rw [hsub, hu_per.intervalIntegral_add_eq t 0, zero_add]
      exact (intervalIntegral.integral_congr fun s _ ↦ hu_eq s).trans hAP
    have him := congrArg Complex.im hL_per
    have hrhs : (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ)).im = 2 * (N : ℝ) * Real.pi := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) =
        ((2 * (N : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    dsimp [ψ]; rw [Complex.sub_im, hrhs] at him; linarith

end WindingAndArgumentPrinciple

/-! ### 3. Nunokawa 1987 Theorem 8 -/

section NunokawaThm8

/-- **Nunokawa's 1987 Theorem 8**: if `f ∈ IsPNormalizedAnalytic p` satisfies
`0 < (deriv f z / z ^ (p - 1)).re` for all `z ∈ Metric.ball 0 1 \ {0}`, then `f` is `p`-valent in
the open unit disc. -/
theorem nunokawa_tsukuba_thm8 {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (deriv f z / z ^ (p - 1)).re) :
    IsPValent p f := by
  have hp1 : 1 ≤ p := hf.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  let q : ℂ → ℂ := normDerivQuot p (p - 1) f
  obtain ⟨hq_diff, hq0, hq_fac, hq_div⟩ := hf.normDerivQuot_spec (Nat.sub_le p 1)
  have hfac_nat : (p ! : ℂ) = (p : ℂ) * ((p - 1)! : ℂ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : p ≠ 0)).symm
  have hne_pm1 : ((p - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hderiv_eq : ∀ z : ℂ, deriv f z = (p : ℂ) * z ^ (p - 1) * q z := fun z ↦ by
    have h1 := hq_fac z; rw [show p - (p - 1) = 1 by omega, iteratedDeriv_one] at h1
    rwa [(div_eq_iff hne_pm1).mpr hfac_nat] at h1
  have hq_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (q z).re := fun z hz ↦ by
    by_cases hz0 : z = 0
    · dsimp only [q]; rw [hz0, hq0, Complex.one_re]; exact one_pos
    · have h1 := hq_div z hz0; rw [show p - (p - 1) = 1 by omega, iteratedDeriv_one] at h1
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((p - 1)! : ℂ) / (p ! : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [hfac_nat, Complex.ofReal_inv, Complex.ofReal_natCast]; field_simp [hne_pm1, hpC]
      dsimp only [q]
      rw [h1, hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (inv_pos.mpr hp_pos) (hre z hz hz0)
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := fun z hz h0 ↦ by
    have := hq_re_pos z hz; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  refine hf.isPValent_of_isAtMostPValent ⟨hf.differentiableOn, fun w ↦
    encard_le_of_forall_finset_card_le fun F hF_sub ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦ f z - w
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hf.differentiableOn.sub (differentiableOn_const w)
  have hg_not_zero : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := by
    by_contra h0; push Not at h0
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have h1 : f =ᶠ[𝓝 ((1 / 2 : ℝ) : ℂ)] fun _ ↦ w := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 1, isOpen_ball.mem_nhds hhalf, fun z hz ↦ sub_eq_zero.mp (h0 z hz)⟩
    have hpos := hre _ hhalf (by norm_num)
    rw [h1.deriv_eq, deriv_const, zero_div, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨r, hr0, hr1, hF_ball, hg_sphere⟩ :=
    exists_radius_avoiding_zeros hg_diff hg_not_zero F (hF_sub.trans inter_subset_left)
  obtain ⟨ψ, N, hψ_diff, _, hψ_arg, hψ_per, hF_le, _⟩ :=
    exists_smooth_arg_lift_of_sphere_ne_zero hr0 hr1 hg_diff hg_sphere
  let γ : ℝ → ℂ := fun t ↦ g (circleMap 0 r t)
  have hcm_ball : ∀ t : ℝ, circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hγ_d : ∀ t : ℝ,
      HasDerivAt γ (deriv f (circleMap 0 r t) * (circleMap 0 r t * Complex.I)) t := fun t ↦
    ((hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hcm_ball t))).hasDerivAt.sub_const w).comp t
        (hasDerivAt_circleMap 0 r t)
  let Φ : ℝ → ℝ := fun t ↦ Real.pi / 2 + (p : ℝ) * t + Complex.arg (q (circleMap 0 r t))
  have hγ'_form : ∀ t : ℝ, deriv γ t =
      (((p : ℝ) * r ^ p * ‖q (circleMap 0 r t)‖ : ℝ) : ℂ) *
        Complex.exp ((Φ t : ℂ) * Complex.I) := fun t ↦ by
    rw [(hγ_d t).deriv, hderiv_eq (circleMap 0 r t)]
    have hpow : (circleMap 0 r t) ^ (p - 1) * circleMap 0 r t = (circleMap 0 r t) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    have hcm_pow : (circleMap 0 r t) ^ p =
        ((r ^ p : ℝ) : ℂ) * Complex.exp ((((p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have hadd : Complex.exp ((Φ t : ℂ) * Complex.I) =
        Complex.exp ((((p : ℝ) * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg (q (circleMap 0 r t)) : ℂ) * Complex.I) * Complex.I := by
      calc Complex.exp ((Φ t : ℂ) * Complex.I)
          = Complex.exp ((((p : ℝ) * t : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg (q (circleMap 0 r t)) : ℂ) * Complex.I) *
              Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [Φ]; push_cast; ring
        _ = _ := by rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    have h1 : (p : ℂ) * (circleMap 0 r t) ^ (p - 1) * q (circleMap 0 r t) *
        (circleMap 0 r t * Complex.I) =
        (p : ℂ) * (circleMap 0 r t) ^ p * q (circleMap 0 r t) * Complex.I := by
      rw [← hpow]; ring
    rw [h1, hcm_pow, hadd]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (q (circleMap 0 r t))]
    push_cast; ring
  have hγ'_norm : ∀ t : ℝ, ‖deriv γ t‖ = (p : ℝ) * r ^ p * ‖q (circleMap 0 r t)‖ := fun t ↦ by
    rw [hγ'_form t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity [norm_pos_iff.mpr (hq_ne _ (hcm_ball t))])]
  have hN_le_p : (N : ℤ) ≤ (p : ℤ) := winding_le_of_tangent_angle_bound
    (fun t ↦ (hγ_d t).congr_deriv (hγ_d t).deriv.symm)
    (fun t ↦ hg_sphere _ (circleMap_mem_sphere 0 hr0.le t))
    (fun t ↦ by rw [← norm_pos_iff, hγ'_norm t]
                exact mul_pos (mul_pos hp_pos (pow_pos hr0 p))
                  (norm_pos_iff.mpr (hq_ne _ (hcm_ball t))))
    hψ_diff hψ_arg (fun t ↦ by simpa using hψ_per t)
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_iff_continuousAt.mpr fun t ↦
        (Complex.continuousAt_arg (Or.inl (hq_re_pos _ (hcm_ball t)))).comp
          (f := fun s ↦ q (circleMap 0 r s))
          ((hq_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hcm_ball t))).comp
            (continuous_circleMap 0 r).continuousAt)))
    (fun t ↦ by rw [hγ'_norm t]; exact hγ'_form t)
    (fun t ↦ by dsimp [Φ]; rw [periodic_circleMap 0 r t]; push_cast; ring)
    (fun t₁ t₂ ht₁₂ ↦ by
      have h1 := abs_lt.mp
        (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hq_re_pos _ (hcm_ball t₁))))
      have h2 := abs_lt.mp
        (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hq_re_pos _ (hcm_ball t₂))))
      dsimp [Φ]; nlinarith [mul_pos hp_pos (sub_pos.mpr ht₁₂)])
  exact (hF_le F fun z hz ↦ ⟨hF_ball z hz, sub_eq_zero.mpr (hF_sub hz).2⟩).trans
    (Int.ofNat_le.mp hN_le_p)

end NunokawaThm8

/-! ### 4. Starlikeness implies $p$-valency -/

section StarlikePValency

private lemma sub_le_pi_of_sin_ne_zero {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hψ : Continuous ψ) (hsin : ∀ t ∈ Set.Ioo a b, Real.sin (ψ t) ≠ 0) :
    ψ b - ψ a ≤ Real.pi := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let k : ℤ := ⌊ψ t₀ / Real.pi⌋
  have hk_strict : (k : ℝ) * Real.pi < ψ t₀ :=
    lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)) fun heq ↦
      hsin t₀ ht₀ (by rw [← heq, Real.sin_int_mul_pi])
  have hk_lt : ψ t₀ < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
  have hit : ∀ {t : ℝ} (_ : t ∈ Set.Ioo a b) {v : ℝ} (_ : Real.sin v = 0),
      (ψ t ≤ v ∧ v ≤ ψ t₀) ∨ (ψ t₀ ≤ v ∧ v ≤ ψ t) → False := fun {t} ht {v} hv hbt ↦ by
    obtain ⟨s, hs, hψs⟩ : ∃ s ∈ Set.Ioo a b, ψ s = v := by
      rcases hbt with h | h <;> rcases le_total t t₀ with hle | hle
      · obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc hle hψ.continuousOn h
        exact ⟨s, ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩, hψs⟩
      · obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc' hle hψ.continuousOn h
        exact ⟨s, ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩, hψs⟩
      · obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc' hle hψ.continuousOn h
        exact ⟨s, ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩, hψs⟩
      · obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc hle hψ.continuousOn h
        exact ⟨s, ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩, hψs⟩
    exact hsin s hs (hψs.symm ▸ hv)
  have hband : ∀ t ∈ Set.Ioo a b, (k : ℝ) * Real.pi < ψ t ∧ ψ t < ((k : ℝ) + 1) * Real.pi :=
    fun t ht ↦
      ⟨by by_contra h; exact hit ht (Real.sin_int_mul_pi k) (Or.inl ⟨not_lt.mp h, hk_strict.le⟩),
       by by_contra h
          exact hit ht (by simpa [Int.cast_add, Int.cast_one] using Real.sin_int_mul_pi (k + 1))
            (Or.inr ⟨hk_lt.le, not_lt.mp h⟩)⟩
  have ha_ge : (k : ℝ) * Real.pi ≤ ψ a := by
    have : (𝓝[Set.Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le)
    exact ge_of_tendsto hψ.continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hband t ht).1.le)
  have hb_le : ψ b ≤ ((k : ℝ) + 1) * Real.pi := by
    have : (𝓝[Set.Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le)
    exact le_of_tendsto hψ.continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hband t ht).2.le)
  linarith

/-- **Starlikeness implies $p$-valency**: if `f ∈ IsPNormalizedAnalytic p` is nonvanishing on
`Metric.ball 0 1 \ {0}` and satisfies `0 < (jST f z).re` for all `z ∈ Metric.ball 0 1 \ {0}`, then
`f` is `p`-valent in the open unit disc. -/
theorem isPValent_of_re_jST_pos {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (jST f z).re) :
    IsPValent p f := by
  have hp1 : 1 ≤ p := hf.one_le
  refine hf.isPValent_of_isAtMostPValent ⟨hf.differentiableOn, fun w ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    exact (Set.encard_mono (b := {(0 : ℂ)}) fun z hz ↦ by
      by_contra hz0; exact hne z hz.1 hz0 hz.2).trans
      (by rw [Set.encard_singleton]; exact_mod_cast hp1)
  · refine encard_le_of_forall_finset_card_le fun F hF_sub ↦ ?_
    let g₁ : ℂ → ℂ := fun z ↦ f z / w
    let g₂ : ℂ → ℂ := fun z ↦ f z / w - 1
    have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball 0 1) := hf.differentiableOn.div_const w
    have hg₂_diff : DifferentiableOn ℂ g₂ (Metric.ball 0 1) :=
      hg₁_diff.sub (differentiableOn_const 1)
    obtain ⟨r, hr0, hr1, hF_ball, hg₂_sphere⟩ := exists_radius_avoiding_zeros hg₂_diff
      ⟨0, mem_ball_self one_pos, by simp [g₂, hf.map_zero]⟩ F (hF_sub.trans inter_subset_left)
    have hg₁_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, g₁ z ≠ 0 := fun z hz ↦
      div_ne_zero (hne z (closedBall_subset_ball hr1 (sphere_subset_closedBall hz)) fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hr0.ne hz) hw0
    obtain ⟨θ, N₁, hθ_diff, hθ_deriv, hθ_arg, hθ_per, _, hθ_ci⟩ :=
      exists_smooth_arg_lift_of_sphere_ne_zero hr0 hr1 hg₁_diff hg₁_sphere
    obtain ⟨ψ, N₂, hψ_diff, _, hψ_arg, hψ_per, hF_le, _⟩ :=
      exists_smooth_arg_lift_of_sphere_ne_zero hr0 hr1 hg₂_diff hg₂_sphere
    have hN₁_eq_p : N₁ = p := by
      have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball 0 1) := hg₁_diff.analyticOnNhd isOpen_ball
      have hord0 : meromorphicOrderAt g₁ 0 = ((p : ℤ) : WithTop ℤ) := by
        have h1 : analyticOrderAt g₁ 0 = (p : ℕ∞) := by
          rw [show g₁ = (fun _ ↦ w⁻¹) * f from funext fun z ↦ by simp [g₁, div_eq_inv_mul],
            analyticOrderAt_mul analyticAt_const
              (hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))),
            analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hw0), zero_add,
            hf.analyticOrderAt_zero]
        rw [(hg₁_an 0 (mem_ball_self one_pos)).meromorphicOrderAt_eq, h1]; rfl
      have hloc := TauCeti.Contour.argumentPrinciple_local hr0
        (fun z hz ↦ (hg₁_an z (closedBall_subset_ball hr1 hz)).meromorphicAt)
        (fun z hz hne0 ↦ by
          by_contra hz0; have hz1 := closedBall_subset_ball hr1 hz
          exact hne0 (by rw [(hg₁_an z hz1).meromorphicOrderAt_eq,
            (hg₁_an z hz1).analyticOrderAt_eq_zero.mpr (div_ne_zero (hne z hz1 hz0) hw0)]; rfl))
        hord0
      have hfac_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      simpa using mul_left_cancel₀ hfac_ne (hθ_ci.symm.trans hloc)
    have hθ_mono : StrictMono θ := strictMono_of_deriv_pos fun t ↦ by
      rw [hθ_deriv t]
      have hcm_s : circleMap 0 r t ∈ Metric.sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr0.le t
      have hcm_b : circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 :=
        closedBall_subset_ball hr1 (sphere_subset_closedBall hcm_s)
      have hcm_ne : circleMap 0 r t ≠ 0 := fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hcm_s; exact hr0.ne hcm_s
      have hhd : HasDerivAt (fun s ↦ g₁ (circleMap 0 r s))
          ((deriv f (circleMap 0 r t) / w) * (circleMap 0 r t * Complex.I)) t :=
        ((hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hcm_b)).hasDerivAt.div_const
          w).comp t (hasDerivAt_circleMap 0 r t)
      have hrat : ((deriv f (circleMap 0 r t) / w) * (circleMap 0 r t * Complex.I)) /
          g₁ (circleMap 0 r t) = jST f (circleMap 0 r t) * Complex.I := by
        dsimp [g₁]; rw [jST_def]; field_simp [hw0, hne _ hcm_b hcm_ne]
      rw [hhd.deriv, hrat, Complex.mul_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      exact hre _ hcm_b hcm_ne
    have hθ_per_p : ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * (p : ℝ) * Real.pi := fun t ↦ by
      rw [hθ_per t, hN₁_eq_p]
    have hθ_int : ∀ n : ℤ, θ (2 * (n : ℝ) * Real.pi) = θ 0 + 2 * (n : ℝ) * (p : ℝ) * Real.pi := by
      intro n; induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
          rw [show 2 * (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi =
            2 * ((n : ℤ) : ℝ) * Real.pi + 2 * Real.pi by push_cast; ring, hθ_per_p, ih]
          push_cast; ring
      | pred n ih =>
          have h1 := hθ_per_p (2 * ((-n - 1 : ℤ) : ℝ) * Real.pi)
          rw [show 2 * ((-n - 1 : ℤ) : ℝ) * Real.pi + 2 * Real.pi =
            2 * ((-n : ℤ) : ℝ) * Real.pi by push_cast; ring, ih] at h1
          push_cast at h1 ⊢; linarith
    have hθ_surj : Function.Surjective θ := fun y ↦ by
      have hstep : 0 < 2 * (p : ℝ) * Real.pi := by positivity [Real.pi_pos, hp1]
      obtain ⟨n₁, hn₁⟩ := exists_int_lt ((y - θ 0) / (2 * (p : ℝ) * Real.pi))
      obtain ⟨n₂, hn₂⟩ := exists_int_gt ((y - θ 0) / (2 * (p : ℝ) * Real.pi))
      have hle : 2 * (n₁ : ℝ) * Real.pi ≤ 2 * (n₂ : ℝ) * Real.pi := by
        have : (n₁ : ℝ) ≤ (n₂ : ℝ) := (hn₁.trans hn₂).le; nlinarith [Real.pi_pos]
      have hy₁ : θ (2 * (n₁ : ℝ) * Real.pi) ≤ y := by
        rw [hθ_int n₁]; linarith [(lt_div_iff₀ hstep).mp hn₁]
      have hy₂ : y ≤ θ (2 * (n₂ : ℝ) * Real.pi) := by
        rw [hθ_int n₂]; linarith [(div_lt_iff₀ hstep).mp hn₂]
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hθ_diff.continuous.continuousOn ⟨hy₁, hy₂⟩
      exact ⟨t, ht⟩
    choose τ hτ using fun j : ℕ ↦ hθ_surj ((j : ℝ) * Real.pi)
    have hτ_strict : ∀ j : ℕ, τ j < τ (j + 1) := fun j ↦ by
      by_contra hge
      have hmono := hθ_mono.monotone (not_lt.mp hge)
      rw [hτ (j + 1), hτ j] at hmono; push_cast at hmono; linarith [Real.pi_pos]
    have hτ_end : τ (2 * p) = τ 0 + 2 * Real.pi :=
      hθ_mono.injective (by rw [hτ (2 * p), hθ_per_p (τ 0), hτ 0]; push_cast; ring)
    have hsin_iff : ∀ t : ℝ, Real.sin (ψ t) ≠ 0 ↔ Real.sin (θ t) ≠ 0 := fun t ↦ by
      have him1 : (g₂ (circleMap 0 r t)).im = ‖g₂ (circleMap 0 r t)‖ * Real.sin (ψ t) := by
        conv_lhs => rw [hψ_arg t]
        simp [Complex.exp_ofReal_mul_I_im]
      have him2 : (g₂ (circleMap 0 r t)).im = ‖g₁ (circleMap 0 r t)‖ * Real.sin (θ t) := by
        rw [show (g₂ (circleMap 0 r t)).im = (g₁ (circleMap 0 r t)).im by simp [g₂, g₁]]
        conv_lhs => rw [hθ_arg t]
        simp [Complex.exp_ofReal_mul_I_im]
      have hp1' := (norm_pos_iff.mpr (hg₂_sphere _ (circleMap_mem_sphere 0 hr0.le t))).ne'
      have hp2' := (norm_pos_iff.mpr (hg₁_sphere _ (circleMap_mem_sphere 0 hr0.le t))).ne'
      have heq := him1.symm.trans him2
      exact ⟨fun h h0 ↦ by
          rw [h0, mul_zero] at heq; exact h ((mul_eq_zero.mp heq).resolve_left hp1'),
        fun h h0 ↦ by
          rw [h0, mul_zero] at heq; exact h ((mul_eq_zero.mp heq.symm).resolve_left hp2')⟩
    have hstep_le : ∀ j : ℕ, ψ (τ (j + 1)) - ψ (τ j) ≤ Real.pi := fun j ↦
      sub_le_pi_of_sin_ne_zero (hτ_strict j) hψ_diff.continuous fun t ht ↦ by
        rw [hsin_iff t]; intro hsin0
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
        have hlo : (j : ℝ) * Real.pi < (k : ℝ) * Real.pi := by rw [hk, ← hτ j]; exact hθ_mono ht.1
        have hhi : (k : ℝ) * Real.pi < ((j : ℤ) + 1 : ℝ) * Real.pi := by
          rw [hk]; have := hθ_mono ht.2; rw [hτ (j + 1)] at this; push_cast at this ⊢; exact this
        have hk1 : (j : ℤ) < k := by exact_mod_cast lt_of_mul_lt_mul_right hlo Real.pi_pos.le
        have hk2 : k < (j : ℤ) + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hhi Real.pi_pos.le
        omega
    have hsum_le : ψ (τ (2 * p)) - ψ (τ 0) ≤ (2 * p : ℝ) * Real.pi := by
      calc ψ (τ (2 * p)) - ψ (τ 0)
          = ∑ j ∈ Finset.range (2 * p), (ψ (τ (j + 1)) - ψ (τ j)) :=
            (Finset.sum_range_sub (fun j ↦ ψ (τ j)) (2 * p)).symm
        _ ≤ ∑ _j ∈ Finset.range (2 * p), Real.pi := Finset.sum_le_sum fun j _ ↦ hstep_le j
        _ = (2 * p : ℝ) * Real.pi := by simp
    rw [hτ_end, hψ_per (τ 0), add_sub_cancel_left] at hsum_le
    have hN₂_le_p : N₂ ≤ p := by
      exact_mod_cast (show (N₂ : ℝ) ≤ (p : ℝ) by nlinarith [Real.pi_pos])
    exact (hF_le F fun z hz ↦ ⟨hF_ball z hz, by
      simp only [mem_preimage, mem_singleton_iff, g₂]
      rw [(hF_sub hz).2, div_self hw0, sub_self]⟩).trans hN₂_le_p

end StarlikePValency

/-! ### 5. Repaired Lemma 1.3 (Nunokawa 1987 Theorem 1) -/

section NunokawaLemma1

private lemma exists_min_norm_re_eq_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hw_re : (h w).re ≤ 0) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
      (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (h z).re) ∧ (h z₀).re = 0 := by
  let S : Set ℂ := { z ∈ Metric.closedBall (0 : ℂ) ‖w‖ | (h z).re ≤ 0 }
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hS_closed : IsClosed S :=
    (Complex.continuous_re.comp_continuousOn
      (hh.continuousOn.mono (closedBall_subset_ball hw_lt))).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Iic
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) ‖w‖).of_isClosed_subset hS_closed (fun _ hz ↦ hz.1)
  obtain ⟨z₀, hz₀_S, hz₀_min⟩ := hS_comp.exists_isMinOn
    ⟨w, mem_closedBall_zero_iff.mpr le_rfl, hw_re⟩ continuous_norm.continuousOn
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hw_lt hz₀_S.1
  have hz₀_pos : 0 < ‖z₀‖ := by
    by_contra hle; have := hz₀_S.2
    rw [norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg z₀)), hh0, Complex.one_re] at this
    linarith
  have hpos_ball : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (h z).re := fun z hz ↦ by
    by_contra hle
    exact (not_lt_of_ge (hz₀_min ⟨mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hz).le.trans (mem_closedBall_zero_iff.mp hz₀_S.1)), not_lt.mp hle⟩))
      (mem_ball_zero_iff.mp hz)
  have hre_ge : 0 ≤ (h z₀).re := by
    have : (𝓝[Metric.ball (0 : ℂ) ‖z₀‖] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_ball (0 : ℂ) hz₀_pos.ne']; exact mem_closedBall_zero_iff.mpr le_rfl)
    exact ge_of_tendsto
      (Complex.continuous_re.continuousAt.comp
        (hh.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).continuousAt).continuousWithinAt
      (eventually_nhdsWithin_of_forall fun z hz ↦ (hpos_ball z hz).le)
  exact ⟨z₀, hz₀_ball, hpos_ball, le_antisymm hz₀_S.2 hre_ge⟩

private lemma re_z_mul_deriv_nonpos_of_re_pos_ball {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀_ne : z₀ ≠ 0)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (h z).re) (hre0 : (h z₀).re = 0) :
    (z₀ * deriv h z₀).re ≤ 0 := by
  let g_re : ℝ → ℝ := fun t ↦ (h ((t : ℂ) * z₀)).re
  have hg_d : HasDerivAt g_re (z₀ * deriv h z₀).re 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z₀) z₀ 1 := by
      simpa using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) (hasDerivAt_id 1)).mul_const z₀
    have h2 : HasDerivAt h (deriv h z₀) ((1 : ℂ) * z₀) := by
      rw [one_mul]; exact (hh.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    have h3 : HasDerivAt g_re (deriv h z₀ * z₀).re 1 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 (h2.comp 1 h1)
    rwa [mul_comm (deriv h z₀) z₀] at h3
  have hslope : Tendsto (fun t : ℝ ↦ (g_re t - g_re 1) / (t - 1)) (𝓝[<] (1 : ℝ))
      (𝓝 (z₀ * deriv h z₀).re) :=
    ((hasDerivAt_iff_tendsto_slope.mp hg_d).mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)).congr fun t ↦ by simp [slope_def_field]
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  have ht_norm : ‖(t : ℂ) * z₀‖ < ‖z₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; nlinarith [ht.2]
  rw [show g_re 1 = 0 by simpa [g_re] using hre0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos _ (mem_ball_zero_iff.mpr ht_norm)).le
    (sub_nonpos.mpr ht.2.le)

private lemma re_normDerivQuot_ratio_pos_step {p m : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) (hm1 : 1 ≤ m) (hmp : m ≤ p)
    (hne_prev : ∀ z ∈ Metric.ball (0 : ℂ) 1, normDerivQuot p (m - 1) f z ≠ 0)
    (hre_coeff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < ((m : ℂ) + z * deriv (normDerivQuot p (m - 1) f) z /
        normDerivQuot p (m - 1) f z).re) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, normDerivQuot p m f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (normDerivQuot p (m - 1) f z / normDerivQuot p m f z).re) := by
  let q₁ := normDerivQuot p m f
  let q₀ := normDerivQuot p (m - 1) f
  obtain ⟨hq₁_diff, hq₁0, _, _⟩ := hf.normDerivQuot_spec hmp
  obtain ⟨hq₀_diff, hq₀0, _, _⟩ := hf.normDerivQuot_spec (by omega : m - 1 ≤ p)
  let h : ℂ → ℂ := fun z ↦ q₁ z / q₀ z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := hq₁_diff.div hq₀_diff hne_prev
  have hh0 : h 0 = 1 := by dsimp only [h, q₁, q₀]; rw [hq₁0, hq₀0, div_one]
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((m : ℂ) + z * deriv q₀ z / q₀ z) * h z + z * deriv h z = (m : ℂ) := fun z hz ↦ by
    have hq₀z : q₀ z ≠ 0 := hne_prev z hz
    have hh_at : HasDerivAt h ((deriv q₁ z * q₀ z - q₁ z * deriv q₀ z) / q₀ z ^ 2) z :=
      (hq₁_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div
        (hq₀_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt hq₀z
    have hid := hf.normDerivQuot_succ_identity hm1 hmp z hz
    change (m : ℂ) * q₁ z + z * deriv q₁ z = (m : ℂ) * q₀ z at hid
    rw [hh_at.deriv]; dsimp only [h]; field_simp [hq₀z]; linear_combination q₀ z * hid
  have hh_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (h z).re := fun w hw ↦ by
    by_contra hle; push Not at hle
    obtain ⟨z₀, hz₀_ball, hpos_ball, hre_z₀⟩ := exists_min_norm_re_eq_zero hh_diff hh0 hw hle
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, hh0, Complex.one_re] at hre_z₀; norm_num at hre_z₀
    have hrel0 := hrel z₀ hz₀_ball
    by_cases hhz₀ : h z₀ = 0
    · rw [hhz₀, mul_zero, zero_add] at hrel0
      have hnp := re_z_mul_deriv_nonpos_of_re_pos_ball hh_diff hz₀_ball hz₀_ne hpos_ball hre_z₀
      rw [hrel0, Complex.natCast_re] at hnp
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1; linarith
    · obtain ⟨c, hc, _, _, _⟩ := Complex.nunokawa_lemma le_rfl hh_diff hh0
        (fun k hk1 hklt ↦ by omega) hz₀_ball hpos_ball hre_z₀ hhz₀
      have hdiv : ((m : ℂ) + z₀ * deriv q₀ z₀ / q₀ z₀) + (c : ℂ) * Complex.I = (m : ℂ) / h z₀ := by
        rw [← hc]; field_simp [hhz₀]; linear_combination hrel0
      have hre_eq := congrArg Complex.re hdiv
      have hrhs : ((m : ℂ) / h z₀).re = 0 := by
        rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
          sub_zero, Complex.inv_re, hre_z₀, zero_div, mul_zero]
      have hlhs : (((m : ℂ) + z₀ * deriv q₀ z₀ / q₀ z₀) + (c : ℂ) * Complex.I).re =
          ((m : ℂ) + z₀ * deriv q₀ z₀ / q₀ z₀).re := by simp
      rw [hlhs, hrhs] at hre_eq; linarith [hre_coeff z₀ hz₀_ball]
  have hq₁_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q₁ z ≠ 0 := fun z hz h0 ↦ by
    have := hh_re_pos z hz; simp [h, h0] at this
  refine ⟨hq₁_ne, fun z hz ↦ ?_⟩
  rw [show q₀ z / q₁ z = (h z)⁻¹ by dsimp [h]; rw [inv_div], Complex.inv_re]
  exact div_pos (hh_re_pos z hz)
    (Complex.normSq_pos.mpr (div_ne_zero (hq₁_ne z hz) (hne_prev z hz)))

/-- **Repaired Lemma 1.3** (Nunokawa 1987, Theorem 1): if `f ∈ IsPNormalizedAnalytic p` satisfies
`iteratedDeriv p f z ≠ 0` and `0 < (1 + z * iteratedDeriv (p + 1) f z / iteratedDeriv p f z).re`
for all `z ∈ Metric.ball 0 1`, then `f` is `p`-valent in the unit disc and for every `1 ≤ k < p`
and `z ∈ Metric.ball 0 1 \ {0}`, `iteratedDeriv k f z ≠ 0` and
`0 < (k + z * iteratedDeriv (k + 1) f z / iteratedDeriv k f z).re`. -/
theorem nunokawa_tsukuba_lemma1_repaired {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hne_p : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv p f z ≠ 0)
    (hre_p : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (1 + z * iteratedDeriv (p + 1) f z / iteratedDeriv p f z).re) :
    IsPValent p f ∧
      ∀ k, 1 ≤ k → k < p →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          iteratedDeriv k f z ≠ 0 ∧
            0 < ((k : ℂ) + z * iteratedDeriv (k + 1) f z / iteratedDeriv k f z).re := by
  have hp_fac : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hstep_all : ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, normDerivQuot p m f z ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          0 < (normDerivQuot p (m - 1) f z / normDerivQuot p m f z).re) := by
    intro m; induction m with
    | zero => intro hm1; omega
    | succ m ih =>
        intro _ hmp
        by_cases hm0 : m = 0
        · subst hm0
          obtain ⟨_, _, hfac0, _⟩ := hf.normDerivQuot_spec (Nat.zero_le p)
          have hq0_eq : ∀ z : ℂ, normDerivQuot p 0 f z = (p ! : ℂ)⁻¹ * iteratedDeriv p f z :=
            fun z ↦ by
              have h0 := hfac0 z; simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one,
                div_one, pow_zero, mul_one] at h0
              rw [h0, inv_mul_cancel_left₀ hp_fac]
          refine re_normDerivQuot_ratio_pos_step hf le_rfl hmp
            (fun z hz ↦ by rw [hq0_eq z]; exact mul_ne_zero (inv_ne_zero hp_fac) (hne_p z hz))
            (fun z hz ↦ ?_)
          have hd_eq : deriv (normDerivQuot p 0 f) z = (p ! : ℂ)⁻¹ * iteratedDeriv (p + 1) f z := by
            rw [show normDerivQuot p 0 f = fun w ↦ (p ! : ℂ)⁻¹ * iteratedDeriv p f w from
              funext hq0_eq, deriv_const_mul_field, ← iteratedDeriv_succ]
          have hrat : (1 : ℂ) + z * deriv (normDerivQuot p 0 f) z / normDerivQuot p 0 f z =
              1 + z * iteratedDeriv (p + 1) f z / iteratedDeriv p f z := by
            rw [hd_eq, hq0_eq z]; field_simp [hp_fac, hne_p z hz]
          rw [Nat.zero_add, Nat.cast_one, Nat.sub_self, hrat]; exact hre_p z hz
        · have hm1 : 1 ≤ m := by omega
          obtain ⟨hne_m, hre_m⟩ := ih hm1 (by omega)
          refine re_normDerivQuot_ratio_pos_step hf (by omega) hmp hne_m fun z hz ↦ ?_
          simp only [Nat.add_sub_cancel]
          have hid := hf.normDerivQuot_succ_identity hm1 (by omega) z hz
          have hrew : ((m + 1 : ℕ) : ℂ) +
              z * deriv (normDerivQuot p m f) z / normDerivQuot p m f z =
              1 + (m : ℂ) * (normDerivQuot p (m - 1) f z / normDerivQuot p m f z) := by
            field_simp [hne_m z hz]; push_cast; linear_combination hid
          rw [hrew, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, zero_mul, sub_zero]
          linarith [mul_pos (Nat.cast_pos.mpr hm1) (hre_m z hz)]
  have hiter_pos : ∀ k : ℕ, k < p → ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv k f z ≠ 0 ∧
        0 < (z * iteratedDeriv (k + 1) f z / iteratedDeriv k f z).re := fun k hk z hz hz0 ↦ by
    set m : ℕ := p - k
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hne_m, hre_m⟩ := hstep_all m hm1 (by omega : m ≤ p)
    obtain ⟨_, _, hfac_m, _⟩ := hf.normDerivQuot_spec (by omega : m ≤ p)
    obtain ⟨_, _, hfac_mm1, _⟩ := hf.normDerivQuot_spec (by omega : m - 1 ≤ p)
    have hfm := hfac_m z; rw [show p - m = k by omega] at hfm
    have hfmm1 := hfac_mm1 z; rw [show p - (m - 1) = k + 1 by omega] at hfmm1
    have hm_fac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmm1_fac : ((m - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
    refine ⟨by rw [hfm]; exact mul_ne_zero (mul_ne_zero (div_ne_zero hp_fac hm_fac)
      (pow_ne_zero m hz0)) (hne_m z hz), ?_⟩
    have hrat : z * iteratedDeriv (k + 1) f z / iteratedDeriv k f z =
        (m : ℂ) * (normDerivQuot p (m - 1) f z / normDerivQuot p m f z) := by
      have hm_rel : (m ! : ℂ) = (m : ℂ) * ((m - 1)! : ℂ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
      have hz_rel : z ^ m = z * z ^ (m - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm1]
      rw [hfm, hfmm1, hm_rel, hz_rel]
      field_simp [hp_fac, hmm1_fac, hz0, pow_ne_zero (m - 1) hz0, hne_m z hz]
    rw [hrat, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hm1) (hre_m z hz)
  refine ⟨isPValent_of_re_jST_pos hf
      (fun z hz hz0 ↦ by simpa using (hiter_pos 0 (by have := hf.one_le; omega) z hz hz0).1)
      (fun z hz hz0 ↦ by
        simpa [jST_def] using (hiter_pos 0 (by have := hf.one_le; omega) z hz hz0).2),
    fun k hk1 hkp z hz hz0 ↦ ?_⟩
  obtain ⟨hfk_ne, hfk_pos⟩ := hiter_pos k hkp z hz hz0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  exact ⟨hfk_ne, by rw [Complex.add_re, Complex.natCast_re]; linarith⟩

end NunokawaLemma1

end Papers.arxiv_2605_18590
