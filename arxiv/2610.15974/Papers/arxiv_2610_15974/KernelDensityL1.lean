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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_15974.KernelDensity

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# $L^1$ Stability and $L^1$ Consistency of Multi-Dimensional MoM-KDE

This module establishes the deterministic $L^1$ stability bounds and $L^1$ consistency in outer
probability of the mass-normalized Median-of-Means kernel density estimator
(`Papers.«arxiv-2610.15974».normalizedMomKDE`) under summable $\alpha$-mixing and adversarial block
contamination in `arXiv:2610.15974v1`:

1. **Deterministic $L^1$ bounds and mass-normalization stability**:
   majority-subset $L^1$ bound `Papers.«arxiv-2610.15974».integral_abs_momKDE_sub_le_sum`,
   uncorrupted-block
   specialization `Papers.«arxiv-2610.15974».integral_abs_momKDE_sub_le_sum_uncorrupted`, general
   mass-
   normalization inequality `Papers.«arxiv-2610.15974».integral_abs_div_integral_sub_le`, and
   specialization
   `Papers.«arxiv-2610.15974».integral_abs_normalizedMomKDE_sub_le`.
2. **Approximate-identity $L^1$ convergence, block variance, and $L^1$ consistency**:
   Bochner $L^1$ smoothing bound `Papers.«arxiv-2610.15974».integral_abs_kdeSmoothedDensity_sub_le`,
   $L^1$ approximate-identity convergence
   `Papers.«arxiv-2610.15974».tendsto_L1_kdeSmoothedDensity_sub_zero`,
   pointwise block variance bound `Papers.«arxiv-2610.15974».variance_kdeBlock_le`, explicit
   expected $L^1$
   block-variance bound `Papers.«arxiv-2610.15974».integral_L1_kdeBlock_sub_smoothed_le`, and outer-
   probability $L^1$ consistency
   `Papers.«arxiv-2610.15974».tendsto_measureReal_normalizedMomKDE_L1_zero`.

## Main declarations

- `Papers.«arxiv-2610.15974».integral_abs_momKDE_sub_le_sum`
- `Papers.«arxiv-2610.15974».integral_abs_momKDE_sub_le_sum_uncorrupted`
- `Papers.«arxiv-2610.15974».integral_abs_div_integral_sub_le`
- `Papers.«arxiv-2610.15974».integral_abs_normalizedMomKDE_sub_le`
- `Papers.«arxiv-2610.15974».integral_abs_kdeSmoothedDensity_sub_le`
- `Papers.«arxiv-2610.15974».tendsto_L1_kdeSmoothedDensity_sub_zero`
- `Papers.«arxiv-2610.15974».variance_kdeBlock_le`
- `Papers.«arxiv-2610.15974».integral_L1_kdeBlock_sub_smoothed_le`
- `Papers.«arxiv-2610.15974».tendsto_measureReal_normalizedMomKDE_L1_zero`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 4:
- `\label{prop:KDEL1}`: `integral_abs_momKDE_sub_le_sum`,
  `integral_abs_momKDE_sub_le_sum_uncorrupted`, `integral_abs_div_integral_sub_le`,
  `integral_abs_normalizedMomKDE_sub_le`, `integral_abs_kdeSmoothedDensity_sub_le`,
  `tendsto_L1_kdeSmoothedDensity_sub_zero`, `variance_kdeBlock_le`,
  `integral_L1_kdeBlock_sub_smoothed_le`, `tendsto_measureReal_normalizedMomKDE_L1_zero`.

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

/-! ### 1. Deterministic $L^1$ Bounds and Normalization Stability -/

section L1Stability

/-- Deterministic $L^1$ bound on `momKDE` from any strict-majority subset `S : Finset (Fin K)` of
uncorrupted blocks: if `(K : ℝ) / 2 < (S.card : ℝ)` and every `l ∈ S` is uncorrupted at `ω`, then
`momKDE K B h Ker X_corr · ω - f` is Lebesgue integrable and
`∫ x, |momKDE K B h Ker X_corr x ω - f x| ≤ ∑ l ∈ S, ∫ x, |kdeBlock B h Ker X l.1 x ω - f x|`. -/
theorem integral_abs_momKDE_sub_le_sum {Ω : Type*} {d : ℕ}
    {K : ℕ} [NeZero K] {B : ℕ} {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_int : Integrable Ker volume)
    {X X_corr : ℕ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hmom_meas : Measurable (fun x ↦ momKDE K B h Ker X_corr x ω))
    {f : (Fin d → ℝ) → ℝ} (hf_int : Integrable f volume)
    {S : Finset (Fin K)} (hcard : (K : ℝ) / 2 < (S.card : ℝ))
    (huncorr : ∀ l ∈ S, ∀ j ∈ Finset.Icc 1 B, X_corr (l.1 * B + j) ω = X (l.1 * B + j) ω) :
    Integrable (fun x ↦ momKDE K B h Ker X_corr x ω - f x) volume ∧
      ∫ x, |momKDE K B h Ker X_corr x ω - f x| ≤
        ∑ l ∈ S, ∫ x, |kdeBlock B h Ker X l.1 x ω - f x| := by
  have hpt : ∀ x : Fin d → ℝ,
      |momKDE K B h Ker X_corr x ω - f x| ≤
        ∑ l ∈ S, |kdeBlock B h Ker X l.1 x ω - f x| := fun x ↦ by
    have h1 := abs_sub_le_sum_of_isSampleMedian_of_half_lt_card
      (isSampleMedian_lowerSampleMedian (fun l : Fin K ↦ kdeBlock B h Ker X_corr l.1 x ω)) hcard
      (f x)
    rw [← momKDE_apply] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun l hl ↦ ?_)
    congr 2; rw [kdeBlock_apply, kdeBlock_apply]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [huncorr l hl j hj]
  have hblk_int : ∀ l ∈ S, Integrable (fun x ↦ |kdeBlock B h Ker X l.1 x ω - f x|) volume :=
    fun l _ ↦ ((integrable_kdeBlock B hh hKer_int X l.1 ω).sub hf_int).abs
  have hsum_int : Integrable (fun x ↦ ∑ l ∈ S, |kdeBlock B h Ker X l.1 x ω - f x|) volume :=
    integrable_finsetSum S hblk_int
  have hdiff_int : Integrable (fun x ↦ momKDE K B h Ker X_corr x ω - f x) volume :=
    hsum_int.mono' (hmom_meas.aestronglyMeasurable.sub hf_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hpt x)
  refine ⟨hdiff_int, ?_⟩
  exact (integral_mono hdiff_int.abs hsum_int hpt).trans_eq (integral_finsetSum S hblk_int)

/-- Specialization of `integral_abs_momKDE_sub_le_sum` under
`IsBlockCorruptedAtMost K B n_o X X_corr` and `2 * n_o < K` when `Ker` is continuous: the set of
uncorrupted blocks at `ω` automatically has cardinality `> K / 2`. -/
theorem integral_abs_momKDE_sub_le_sum_uncorrupted {Ω : Type*} {d : ℕ}
    {K B n_o : ℕ} [NeZero K] (hno : 2 * n_o < K) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_cont : Continuous Ker) (hKer_int : Integrable Ker volume)
    {X X_corr : ℕ → Ω → (Fin d → ℝ)} (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    {f : (Fin d → ℝ) → ℝ} (hf_int : Integrable f volume) (ω : Ω)
    {inst : DecidablePred fun l : Fin K ↦
      ∀ j ∈ Finset.Icc 1 B, X_corr (l.1 * B + j) ω = X (l.1 * B + j) ω} :
    let S := @Finset.filter (Fin K)
      (fun l : Fin K ↦ ∀ j ∈ Finset.Icc 1 B, X_corr (l.1 * B + j) ω = X (l.1 * B + j) ω)
      inst Finset.univ
    Integrable (fun x ↦ momKDE K B h Ker X_corr x ω - f x) volume ∧
      ∫ x, |momKDE K B h Ker X_corr x ω - f x| ≤
        ∑ l ∈ S, ∫ x, |kdeBlock B h Ker X l.1 x ω - f x| := by
  intro S
  exact integral_abs_momKDE_sub_le_sum hh hKer_int
    (continuous_momKDE K B h hKer_cont X_corr ω).measurable hf_int
    (half_lt_card_uncorrupted_of_isBlockCorruptedAtMost hcorr hno ω (inst := inst))
    fun l hl ↦ (@Finset.mem_filter (Fin K) _ inst _ _).mp hl |>.2

/-- General $L^1$ mass-normalization stability: if `g ≥ 0` and `f` are Lebesgue integrable with
`∫ x, f x = 1` and `∫ x, |g x - f x| < 1`, then `0 < ∫ x, g x` and
`∫ x, |g x / (∫ u, g u) - f x| ≤ 2 * ∫ x, |g x - f x|`. -/
theorem integral_abs_div_integral_sub_le {d : ℕ} {g f : (Fin d → ℝ) → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hlt : ∫ x, |g x - f x| < 1) :
    0 < ∫ x, g x ∧ ∫ x, |g x / (∫ u, g u) - f x| ≤ 2 * ∫ x, |g x - f x| := by
  set c : ℝ := ∫ u, g u
  have h1mc : |1 - c| ≤ ∫ x, |g x - f x| := by
    have heq : 1 - c = ∫ x, (f x - g x) := by rw [integral_sub hf_int hg_int, hf_one]
    rw [heq]
    calc
      |∫ x, (f x - g x)| ≤ ∫ x, |f x - g x| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f x - g x)
      _ = ∫ x, |g x - f x| := integral_congr_ae (ae_of_all _ fun x ↦ abs_sub_comm _ _)
  have hc_pos : 0 < c := by
    have hlt1 : |1 - c| < 1 := h1mc.trans_lt hlt
    linarith [(abs_lt.mp hlt1).2]
  refine ⟨hc_pos, ?_⟩
  have hpt : ∀ x, |g x / c - f x| ≤ |1 / c - 1| * g x + |g x - f x| := fun x ↦ by
    calc
      |g x / c - f x| = |(1 / c - 1) * g x + (g x - f x)| := by
        congr 1; field_simp [hc_pos.ne']; ring
      _ ≤ |(1 / c - 1) * g x| + |g x - f x| := abs_add_le _ _
      _ = |1 / c - 1| * g x + |g x - f x| := by rw [abs_mul, abs_of_nonneg (hg_nn x)]
  have hint_lhs : Integrable (fun x ↦ |g x / c - f x|) volume :=
    ((hg_int.div_const c).sub hf_int).abs
  have hint_rhs : Integrable (fun x ↦ |1 / c - 1| * g x + |g x - f x|) volume :=
    (hg_int.const_mul _).add (hg_int.sub hf_int).abs
  have hscale : |1 / c - 1| * c = |1 - c| := by
    have hrew : (1 / c - 1) * c = 1 - c := by field_simp [hc_pos.ne']
    calc |1 / c - 1| * c = |(1 / c - 1) * c| := by rw [abs_mul, abs_of_pos hc_pos]
      _ = |1 - c| := by rw [hrew]
  calc
    ∫ x, |g x / c - f x|
      ≤ ∫ x, (|1 / c - 1| * g x + |g x - f x|) := integral_mono hint_lhs hint_rhs hpt
    _ = |1 / c - 1| * c + ∫ x, |g x - f x| := by
        rw [integral_add (f := fun x ↦ |1 / c - 1| * g x) (g := fun x ↦ |g x - f x|)
            (hg_int.const_mul |1 / c - 1|) ((hg_int.sub hf_int).abs),
          integral_const_mul (f := g) |1 / c - 1|]
    _ = |1 - c| + ∫ x, |g x - f x| := by rw [hscale]
    _ ≤ 2 * ∫ x, |g x - f x| := by linarith

/-- Normalization $L^1$ stability for `normalizedMomKDE`: when `Ker ≥ 0`, `0 ≤ h`, `∫ f = 1`,
`momKDE K B h Ker X_corr · ω` is integrable, and `∫ x, |momKDE ... - f x| < 1`, we have
`0 < ∫ u, momKDE K B h Ker X_corr u ω` and
`∫ x, |normalizedMomKDE K B h Ker X_corr x ω - f x| ≤ 2 * ∫ x, |momKDE K B h Ker X_corr x ω - f x|`.
-/
theorem integral_abs_normalizedMomKDE_sub_le {Ω : Type*} {d : ℕ}
    {K : ℕ} [NeZero K] {B : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_nn : ∀ u, 0 ≤ Ker u)
    {X_corr : ℕ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hmom_int : Integrable (fun x ↦ momKDE K B h Ker X_corr x ω) volume)
    {f : (Fin d → ℝ) → ℝ} (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hlt : ∫ x, |momKDE K B h Ker X_corr x ω - f x| < 1) :
    0 < ∫ u, momKDE K B h Ker X_corr u ω ∧
      ∫ x, |normalizedMomKDE K B h Ker X_corr x ω - f x| ≤
        2 * ∫ x, |momKDE K B h Ker X_corr x ω - f x| := by
  simpa only [normalizedMomKDE_apply] using
    integral_abs_div_integral_sub_le (fun x ↦ momKDE_nonneg K hKer_nn hh X_corr x ω)
      hmom_int hf_int hf_one hlt

end L1Stability

/-! ### 2. Approximate-Identity Convergence, Block Variance, and $L^1$ Consistency -/

section L1Consistency

/-- Bochner $L^1$ convolution error bound for `kdeSmoothedDensity`: if `0 < h`, `Ker ≥ 0` is
measurable and integrable with `∫ Ker = 1`, and `f` is integrable, then `kdeSmoothedDensity h Ker f`
is integrable and
`∫ x, |kdeSmoothedDensity h Ker f x - f x| ≤ ∫ u, Ker u * ∫ x, |f (x - h • u) - f x|`. -/
theorem integral_abs_kdeSmoothedDensity_sub_le {d : ℕ} {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_meas : Measurable Ker) (hKer_nn : ∀ u, 0 ≤ Ker u)
    (hKer_int : Integrable Ker volume) (hKer_one : ∫ u, Ker u = 1)
    {f : (Fin d → ℝ) → ℝ} (hf_int : Integrable f volume) :
    Integrable (kdeSmoothedDensity h Ker f) volume ∧
      ∫ x, |kdeSmoothedDensity h Ker f x - f x| ≤
        ∫ u, Ker u * ∫ x, |f (x - h • u) - f x| := by
  let f₀ : (Fin d → ℝ) → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ volume := hf_int.congr hf₀_ae
  have hfh_eq : ∀ x, kdeSmoothedDensity h Ker f x = kdeSmoothedDensity h Ker f₀ x := fun x ↦ by
    rw [kdeSmoothedDensity_apply, kdeSmoothedDensity_apply]
    exact integral_congr_ae (hf₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  let G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦ Ker p.2 * (f₀ (p.1 - h • p.2) - f₀ p.1)
  have hG_meas : Measurable G :=
    (hKer_meas.comp measurable_snd).mul
      ((hf₀_meas.comp (measurable_fst.sub (measurable_snd.const_smul h))).sub
        (hf₀_meas.comp measurable_fst))
  have hshift_int : ∀ u, Integrable (fun x ↦ f₀ (x - h • u) - f₀ x) volume :=
    fun u ↦ (hf₀_int.comp_sub_right (h • u)).sub hf₀_int
  have hshift_bd : ∀ u, (∫ x, |f₀ (x - h • u) - f₀ x|) ≤ 2 * ∫ x, |f₀ x| := fun u ↦ by
    calc
      ∫ x, |f₀ (x - h • u) - f₀ x|
        ≤ ∫ x, (|f₀ (x - h • u)| + |f₀ x|) :=
          integral_mono (hshift_int u).abs ((hf₀_int.comp_sub_right (h • u)).abs.add hf₀_int.abs)
            fun x ↦ abs_sub _ _
      _ = (∫ x, |f₀ (x - h • u)|) + ∫ x, |f₀ x| :=
          integral_add (hf₀_int.comp_sub_right (h • u)).abs hf₀_int.abs
      _ = 2 * ∫ x, |f₀ x| := by
          rw [integral_sub_right_eq_self (fun x ↦ |f₀ x|) (h • u)]; ring
  have hG_prod_int : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ (hshift_int u).const_mul (Ker u), ?_⟩
    have hslice_meas : AEStronglyMeasurable (fun u ↦ ∫ x, ‖G (x, u)‖) volume :=
      hG_meas.norm.aestronglyMeasurable.prod_swap.integral_prod_right'
    refine (hKer_int.mul_const (2 * ∫ x, |f₀ x|)).mono' hslice_meas
      (Eventually.of_forall fun u ↦ ?_)
    have hslice_eq : (∫ x, ‖G (x, u)‖) = Ker u * ∫ x, |f₀ (x - h • u) - f₀ x| := by
      simp_rw [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKer_nn u)]
      exact integral_const_mul (Ker u) _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hslice_eq]
    exact mul_le_mul_of_nonneg_left (hshift_bd u) (hKer_nn u)
  have hae_diff : (fun x ↦ kdeSmoothedDensity h Ker f x - f x) =ᵐ[volume]
      fun x ↦ ∫ u, G (x, u) := by
    filter_upwards [hf₀_ae, hG_prod_int.prod_right_ae] with x hx hGu_int
    rw [hfh_eq x, hx, kdeSmoothedDensity_eq_integral_mul hh]
    have hconst_int : Integrable (fun u ↦ Ker u * f₀ x) volume := hKer_int.mul_const (f₀ x)
    have hshift_u_int : Integrable (fun u ↦ Ker u * f₀ (x - h • u)) volume := by
      have heq : (fun u ↦ Ker u * f₀ (x - h • u)) = fun u ↦ G (x, u) + Ker u * f₀ x :=
        funext fun u ↦ by dsimp [G]; ring
      rw [heq]; exact hGu_int.add hconst_int
    have hf₀x : f₀ x = ∫ u, Ker u * f₀ x := by rw [integral_mul_const, hKer_one, one_mul]
    calc
      (∫ u, Ker u * f₀ (x - h • u)) - f₀ x
        = (∫ u, Ker u * f₀ (x - h • u)) - ∫ u, Ker u * f₀ x := by rw [← hf₀x]
      _ = ∫ u, (Ker u * f₀ (x - h • u) - Ker u * f₀ x) :=
          (integral_sub hshift_u_int hconst_int).symm
      _ = ∫ u, G (x, u) := integral_congr_ae (ae_of_all _ fun u ↦ by dsimp [G]; ring)
  have hdiff_int : Integrable (fun x ↦ kdeSmoothedDensity h Ker f x - f x) volume :=
    hG_prod_int.integral_prod_left.congr hae_diff.symm
  have hfh_int : Integrable (kdeSmoothedDensity h Ker f) volume := by
    have heq : kdeSmoothedDensity h Ker f = fun x ↦ (kdeSmoothedDensity h Ker f x - f x) + f x :=
      funext fun x ↦ by ring
    rw [heq]; exact hdiff_int.add hf_int
  refine ⟨hfh_int, ?_⟩
  have hnorm_ae : (fun x ↦ |kdeSmoothedDensity h Ker f x - f x|) =ᵐ[volume]
      fun x ↦ |∫ u, G (x, u)| := hae_diff.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hinner_eq : ∀ u, (∫ x, |f₀ (x - h • u) - f₀ x|) = ∫ x, |f (x - h • u) - f x| := fun u ↦ by
    have hae_tr : (fun x ↦ f₀ (x - h • u)) =ᵐ[volume] fun x ↦ f (x - h • u) :=
      (measurePreserving_add_right volume (-(h • u))).quasiMeasurePreserving.ae_eq_comp
        hf₀_ae.symm
    exact integral_congr_ae ((hae_tr.sub hf₀_ae.symm).mono fun x hx ↦ by
      have hx' : f₀ (x - h • u) - f₀ x = f (x - h • u) - f x := hx
      exact congrArg abs hx')
  calc
    ∫ x, |kdeSmoothedDensity h Ker f x - f x|
      = ∫ x, |∫ u, G (x, u)| := integral_congr_ae hnorm_ae
    _ ≤ ∫ x, ∫ u, ‖G (x, u)‖ := integral_mono hG_prod_int.integral_prod_left.abs
        hG_prod_int.norm.integral_prod_left fun x ↦ by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ G (x, u))
    _ = ∫ u, ∫ x, ‖G (x, u)‖ := integral_integral_swap hG_prod_int.norm
    _ = ∫ u, Ker u * ∫ x, |f₀ (x - h • u) - f₀ x| := integral_congr_ae (ae_of_all _ fun u ↦ by
        simp_rw [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKer_nn u)]
        exact integral_const_mul (Ker u) _)
    _ = ∫ u, Ker u * ∫ x, |f (x - h • u) - f x| := by simp_rw [hinner_eq]

/-- Approximate-identity $L^1$ convergence of `kdeSmoothedDensity`: as `h → 0⁺`,
`∫ x, |kdeSmoothedDensity h Ker f x - f x| → 0` for any measurable nonnegative integrable kernel
`Ker` with `∫ Ker = 1` and any integrable `f : (Fin d → ℝ) → ℝ`. -/
theorem tendsto_L1_kdeSmoothedDensity_sub_zero {d : ℕ}
    {Ker : (Fin d → ℝ) → ℝ} (hKer_meas : Measurable Ker) (hKer_nn : ∀ u, 0 ≤ Ker u)
    (hKer_int : Integrable Ker volume) (hKer_one : ∫ u, Ker u = 1)
    {f : (Fin d → ℝ) → ℝ} (hf_int : Integrable f volume) :
    Tendsto (fun h : ℝ ↦ ∫ x, |kdeSmoothedDensity h Ker f x - f x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hf_Lp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf_int
  let ψ : (Fin d → ℝ) → ℝ := fun v ↦ ∫ x, |f (x + v) - f x|
  have hψ_eq : ∀ v, ψ v = (eLpNorm (fun x ↦ f (x + v) - f x) 1 volume).toReal := fun v ↦ by
    have hsm : AEStronglyMeasurable (fun x ↦ f (x + v) - f x) volume :=
      (hf_int.comp_add_right v).aestronglyMeasurable.sub hf_int.aestronglyMeasurable
    have hint_eq : (∫ x, |f (x + v) - f x|) = ∫ x, ‖f (x + v) - f x‖ := by
      simp_rw [Real.norm_eq_abs]
    rw [eLpNorm_one_eq_lintegral_eNorm hsm, ← integral_norm_eq_lintegral_eNorm hsm, ← hint_eq]
  have hψ_zero : Tendsto ψ (nhds 0) (nhds 0) := by
    have h1 := hf_Lp.tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top
    have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← hψ_eq] using h2
  have hψ_bd : ∀ v, ψ v ≤ 2 * ∫ x, |f x| := fun v ↦ by
    have hle := MeasureTheory.eLpNorm_comp_add_sub_le_two_mul (p := 1) hf_int.aestronglyMeasurable
      le_rfl v
    have hfin : 2 * eLpNorm f 1 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (hf_Lp.eLpNorm_lt_top.ne)
    have hto := ENNReal.toReal_mono hfin hle
    rw [← hψ_eq v, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hf_int.aestronglyMeasurable] at hto
    simpa only [Real.norm_eq_abs] using hto
  have hψ_cont_meas : ∀ h : ℝ, AEStronglyMeasurable (fun u ↦ Ker u * ψ (-(h • u))) volume :=
    fun h ↦ by
      have hcont_ψ : Continuous ψ := by
        have hsub_cont := hf_int.continuous_integral_norm_translate_sub 0
        have heq_ψ : ψ = (fun c ↦ ∫ z : Fin d → ℝ, ‖f (z - c) - f (z - 0)‖) ∘ Neg.neg :=
          funext fun v ↦ by simp only [ψ, Function.comp_apply, sub_neg_eq_add, sub_zero,
            Real.norm_eq_abs]
        rw [heq_ψ]
        exact hsub_cont.comp continuous_neg
      have hc_arg : Continuous (fun u : Fin d → ℝ ↦ -(h • u)) := by fun_prop
      exact hKer_meas.aestronglyMeasurable.mul (hcont_ψ.comp hc_arg).aestronglyMeasurable
  have hupper_zero : Tendsto (fun h : ℝ ↦ ∫ u, Ker u * ψ (-(h • u)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlim : Tendsto (fun h : ℝ ↦ ∫ u, Ker u * ψ (-(h • u)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u : Fin d → ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ Ker u * (2 * ∫ x, |f x|))
        (Eventually.of_forall hψ_cont_meas)
        (Eventually.of_forall fun h ↦ ae_of_all _ fun u ↦ ?_)
        (hKer_int.mul_const _)
        (ae_of_all _ fun u ↦ ?_)
      · rw [Real.norm_of_nonneg (mul_nonneg (hKer_nn u) (integral_nonneg fun _ ↦ abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hψ_bd _) (hKer_nn u)
      · have hsmul0 : Tendsto (fun h : ℝ ↦ -(h • u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hc : Continuous (fun h : ℝ ↦ -(h • u)) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.mul (hψ_zero.comp hsmul0)
    simpa using hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    hupper_zero
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine (integral_abs_kdeSmoothedDensity_sub_le hh hKer_meas hKer_nn hKer_int hKer_one
    hf_int).2.trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp [ψ]; simp_rw [sub_eq_add_neg]

/-- Pointwise single-block variance bound for `kdeBlock` under summable $\alpha$-mixing:
`Var[kdeBlock B h Ker X l x; μ] ≤ K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / (B * h ^ (2 * d))`. -/
theorem variance_kdeBlock_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {h K_sup : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_meas : Measurable Ker)
    (hKer_nn : ∀ u, 0 ≤ Ker u) (hKer_sup : ∀ u, Ker u ≤ K_sup)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing X μ (k + 1)))
    (l : ℕ) (x : Fin d → ℝ) :
    Var[kdeBlock B h Ker X l x; μ] ≤
      K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / ((B : ℝ) * h ^ (2 * d)) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hK_nn : 0 ≤ K_sup := (hKer_nn 0).trans (hKer_sup 0)
  let g : (Fin d → ℝ) → ℝ := fun y ↦ Ker (h⁻¹ • (x - y))
  have hg_meas : Measurable g :=
    hKer_meas.comp (by fun_prop : Continuous fun y : Fin d → ℝ ↦ h⁻¹ • (x - y)).measurable
  have hg_bd : ∀ y, |g y| ≤ K_sup := fun y ↦ by
    dsimp [g]; rw [abs_of_nonneg (hKer_nn _)]; exact hKer_sup _
  let W (j : ℕ) (ω : Ω) : ℝ := g (X (l * B + j) ω)
  have hW_Lp (j : ℕ) : MemLp (W j) 2 μ := MemLp.of_bound
    (hg_meas.comp (hX_meas _)).aestronglyMeasurable K_sup
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hg_bd _)
  have hind : ∀ n ≤ B, Var[∑ j ∈ Finset.Icc 1 n, W j; μ] ≤
      (n : ℝ) * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      let Sn : Ω → ℝ := ∑ j ∈ Finset.Icc 1 n, W j
      have hSn_Lp : MemLp Sn 2 μ := memLp_finsetSum' (Finset.Icc 1 n) fun j _ ↦ hW_Lp j
      rw [show (∑ j ∈ Finset.Icc 1 (n + 1), W j) = Sn + W (n + 1) by
        rw [hIcc, Finset.sum_insert (by simp), add_comm], variance_add hSn_Lp (hW_Lp (n + 1))]
      have hvar_W : Var[W (n + 1); μ] ≤ K_sup ^ 2 := by
        calc
          Var[W (n + 1); μ] ≤ ∫ ω, (W (n + 1) ω) ^ 2 ∂μ :=
            variance_le_expectation_sq (hW_Lp (n + 1)).aestronglyMeasurable
          _ ≤ ∫ _, K_sup ^ 2 ∂μ := integral_mono (hW_Lp (n + 1)).integrable_sq
              (integrable_const _) fun ω ↦ by
                rw [← sq_abs (W (n + 1) ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd _) 2
          _ = K_sup ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      have hcov_Sn : cov[Sn, W (n + 1); μ] ≤ 4 * K_sup ^ 2 * totalMixingSum X μ := by
        rw [show Sn = ∑ j ∈ Finset.Icc 1 n, W j from rfl,
          covariance_sum_left' (fun j _ ↦ hW_Lp j) (hW_Lp (n + 1))]
        have hpair : ∀ j ∈ Finset.Icc 1 n,
            cov[W j, W (n + 1); μ] ≤ 4 * K_sup ^ 2 * natProcessAlphaMixing X μ (n + 1 - j) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hsm1 : StronglyMeasurable[natPastSigma X (l * B + j)] (W j) :=
            (hg_meas.comp (measurable_natPastSigma_self X (l * B + j))).stronglyMeasurable
          have hsm2 : StronglyMeasurable[natFutureSigma X (l * B + j + (n + 1 - j))]
              (W (n + 1)) := by
            rw [show l * B + j + (n + 1 - j) = l * B + (n + 1) by omega]
            exact (hg_meas.comp (measurable_natFutureSigma_self X _)).stronglyMeasurable
          have hcov := abs_covariance_le_four_mul_alphaMixing (μ := μ)
            (natPastSigma_le hX_meas (l * B + j))
            (natFutureSigma_le hX_meas (l * B + j + (n + 1 - j)))
            hsm1 hsm2 (Eventually.of_forall fun _ ↦ hg_bd _) (Eventually.of_forall fun _ ↦ hg_bd _)
          have hα := alphaMixing_natPastSigma_natFutureSigma_le X μ (l * B + j) (n + 1 - j)
          calc
            cov[W j, W (n + 1); μ] ≤ |cov[W j, W (n + 1); μ]| := le_abs_self _
            _ ≤ 4 * alphaMixing (natPastSigma X (l * B + j))
                  (natFutureSigma X (l * B + j + (n + 1 - j))) μ * K_sup * K_sup := hcov
            _ ≤ 4 * natProcessAlphaMixing X μ (n + 1 - j) * K_sup * K_sup := by gcongr
            _ = 4 * K_sup ^ 2 * natProcessAlphaMixing X μ (n + 1 - j) := by ring
        calc
          ∑ j ∈ Finset.Icc 1 n, cov[W j, W (n + 1); μ]
            ≤ ∑ j ∈ Finset.Icc 1 n, 4 * K_sup ^ 2 * natProcessAlphaMixing X μ (n + 1 - j) :=
              Finset.sum_le_sum hpair
          _ = 4 * K_sup ^ 2 * ∑ k ∈ Finset.Icc 1 n, natProcessAlphaMixing X μ k := by
              rw [← Finset.mul_sum]; congr 1
              exact Finset.sum_nbij' (fun j ↦ n + 1 - j) (fun k ↦ n + 1 - k)
                (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
                (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
                (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
                (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)
          _ ≤ 4 * K_sup ^ 2 * totalMixingSum X μ :=
              mul_le_mul_of_nonneg_left (partialMixingSum_le_totalMixingSum hsum n) (by positivity)
      have hih := ih (Nat.le_of_succ_le hn)
      push_cast; linarith
  have hk_eq : kdeBlock B h Ker X l x =
      (((B : ℝ) * h ^ d)⁻¹) • ∑ j ∈ Finset.Icc 1 B, W j := by
    ext ω; simp [kdeBlock_apply, W, g, smul_eq_mul]
  rw [hk_eq, variance_smul]
  calc
    (((B : ℝ) * h ^ d)⁻¹) ^ 2 * Var[∑ j ∈ Finset.Icc 1 B, W j; μ]
      ≤ (((B : ℝ) * h ^ d)⁻¹) ^ 2 *
          ((B : ℝ) * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ)) :=
        mul_le_mul_of_nonneg_left (hind B le_rfl) (by positivity)
    _ = K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / ((B : ℝ) * h ^ (2 * d)) := by
        rw [two_mul d, pow_add]; field_simp [hB_pos.ne', hh.ne']

/-- Explicit expected $L^1$ block-to-smoothed error bound on `ℝ^d`: for `0 < R`, `1 ≤ B`, `0 < h`,
and summable $\alpha$-mixing,
`∫ ω, (∫ x, |kdeBlock B h Ker X l x ω - kdeSmoothedDensity h Ker f x|) ∂μ ≤`
`(2 * R) ^ d * (h ^ d)⁻¹ * K_sup * √((1 + 8 * totalMixingSum X μ) / B) +`
`2 * ∫ x in ({x | ∀ i, x i ∈ [-R, R]})ᶜ, kdeSmoothedDensity h Ker f x`. -/
theorem integral_L1_kdeBlock_sub_smoothed_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {h R K_sup : ℝ} (hh : 0 < h) (hR : 0 < R)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_meas : Measurable Ker) (hKer_nn : ∀ u, 0 ≤ Ker u)
    (hKer_int : Integrable Ker volume) (hKer_one : ∫ u, Ker u = 1)
    (hKer_sup : ∀ u, Ker u ≤ K_sup)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {f : (Fin d → ℝ) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing X μ (k + 1))) (l : ℕ) :
    ∫ ω, (∫ x, |kdeBlock B h Ker X l x ω - kdeSmoothedDensity h Ker f x|) ∂μ ≤
      (2 * R) ^ d * (h ^ d)⁻¹ * K_sup *
          Real.sqrt ((1 + 8 * totalMixingSum X μ) / (B : ℝ)) +
        2 * ∫ x in ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R})ᶜ,
          kdeSmoothedDensity h Ker f x := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hK_nn : 0 ≤ K_sup := (hKer_nn 0).trans (hKer_sup 0)
  let f_h : (Fin d → ℝ) → ℝ := kdeSmoothedDensity h Ker f
  have hfh_int : Integrable f_h volume :=
    (integral_abs_kdeSmoothedDensity_sub_le hh hKer_meas hKer_nn hKer_int hKer_one hf_int).1
  have hfh_nn : ∀ x, 0 ≤ f_h x := fun x ↦ integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (hKer_nn _)) (hf_nn y)
  have hmean_x : ∀ x, ∫ ω, kdeBlock B h Ker X l x ω ∂μ = f_h x :=
    integral_kdeBlock_eq_kdeSmoothedDensity hB hh hKer_meas hKer_nn hKer_sup hX_meas hX_id
      hf_nn hf_int.aestronglyMeasurable.aemeasurable hX_dens l
  let K_prod : Ω × (Fin d → ℝ) → ℝ := fun p ↦ kdeBlock B h Ker X l p.2 p.1
  have hK_prod_meas : Measurable K_prod := by
    change Measurable fun p : Ω × (Fin d → ℝ) ↦
      ((B : ℝ) * h ^ d)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Ker (h⁻¹ • (p.2 - X (l * B + j) p.1))
    exact measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦
      hKer_meas.comp ((measurable_snd.sub ((hX_meas (l * B + j)).comp measurable_fst)).const_smul
        h⁻¹)
  have hK_prod_int : Integrable K_prod (μ.prod volume) := by
    rw [integrable_prod_iff hK_prod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω ↦ integrable_kdeBlock B hh hKer_int X l ω, ?_⟩
    have h1 : ∀ ω, ∫ x, ‖K_prod (ω, x)‖ = 1 := fun ω ↦ by
      simp_rw [K_prod, Real.norm_eq_abs, abs_of_nonneg (kdeBlock_nonneg hKer_nn hh.le X l _ ω)]
      exact (integral_kdeBlock hB hh hKer_int X l ω).trans hKer_one
    simp_rw [h1]; exact integrable_const 1
  let D_prod : Ω × (Fin d → ℝ) → ℝ := fun p ↦ |K_prod p - f_h p.2|
  have hD_prod_int : Integrable D_prod (μ.prod volume) :=
    (hK_prod_int.sub (hfh_int.comp_snd μ)).abs
  have hswap : (∫ ω, (∫ x, D_prod (ω, x)) ∂μ) = ∫ x, (∫ ω, D_prod (ω, x) ∂μ) :=
    integral_integral_swap hD_prod_int
  let Q_R : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Icc (-R) R}
  have hQ_eq_pi : Q_R = Set.univ.pi (fun _ ↦ Set.Icc (-R) R) := by
    ext x; simp only [Q_R, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  have hQ_meas : MeasurableSet Q_R := by
    rw [hQ_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let g_L1 : (Fin d → ℝ) → ℝ := fun x ↦ ∫ ω, D_prod (ω, x) ∂μ
  have hg_L1_int : Integrable g_L1 volume := hD_prod_int.integral_prod_right
  have hsplit : (∫ x, g_L1 x) = (∫ x in Q_R, g_L1 x) + ∫ x in Q_Rᶜ, g_L1 x :=
    (integral_add_compl hQ_meas hg_L1_int).symm
  have htail_pt : ∀ x, g_L1 x ≤ 2 * f_h x := fun x ↦ by
    have hk_int : Integrable (kdeBlock B h Ker X l x) μ := by
      refine Integrable.of_bound
        (measurable_kdeBlock_sample B h hKer_meas hX_meas l x).aestronglyMeasurable
        (((B : ℝ) * h ^ d)⁻¹ * ((B : ℝ) * K_sup)) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (kdeBlock_nonneg hKer_nn hh.le X l x ω), kdeBlock_apply]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun _ _ ↦ hKer_sup _).trans_eq (by simp [show B + 1 - 1 = B by omega]))
        (by positivity)
    calc
      g_L1 x ≤ ∫ ω, (kdeBlock B h Ker X l x ω + f_h x) ∂μ :=
        integral_mono ((hk_int.sub (integrable_const (f_h x))).abs)
          (hk_int.add (integrable_const (f_h x)))
          fun ω ↦ (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (kdeBlock_nonneg hKer_nn hh.le X l x ω), abs_of_nonneg (hfh_nn x)])
      _ = 2 * f_h x := by
        rw [integral_add hk_int (integrable_const _), hmean_x x, integral_const, probReal_univ,
          one_smul]; ring
  have htail_bd : (∫ x in Q_Rᶜ, g_L1 x) ≤ 2 * ∫ x in Q_Rᶜ, f_h x :=
    (setIntegral_mono hg_L1_int.integrableOn (hfh_int.const_mul 2).integrableOn htail_pt).trans_eq
      (integral_const_mul 2 _)
  set c_var : ℝ := (h ^ d)⁻¹ * K_sup * Real.sqrt ((1 + 8 * totalMixingSum X μ) / (B : ℝ))
  have hc_var_nn : 0 ≤ c_var := by positivity
  have hcs_pt : ∀ x, g_L1 x ≤ c_var := fun x ↦ by
    let Z : Ω → ℝ := fun ω ↦ kdeBlock B h Ker X l x ω - f_h x
    have hk_Lp : MemLp (kdeBlock B h Ker X l x) 2 μ := by
      refine MemLp.of_bound
        (measurable_kdeBlock_sample B h hKer_meas hX_meas l x).aestronglyMeasurable
        (((B : ℝ) * h ^ d)⁻¹ * ((B : ℝ) * K_sup)) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (kdeBlock_nonneg hKer_nn hh.le X l x ω), kdeBlock_apply]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun _ _ ↦ hKer_sup _).trans_eq (by simp [show B + 1 - 1 = B by omega]))
        (by positivity)
    have hZ_Lp : MemLp Z 2 μ := hk_Lp.sub (memLp_const (f_h x))
    set m : ℝ := g_L1 x
    have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
    have hcs_sq : m ^ 2 ≤ Var[kdeBlock B h Ker X l x; μ] := by
      have hnonneg : 0 ≤ ∫ ω, (|Z ω| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (∫ ω, (|Z ω| - m) ^ 2 ∂μ) = (∫ ω, (Z ω) ^ 2 ∂μ) - m ^ 2 := by
        have hfun : (fun ω ↦ (|Z ω| - m) ^ 2) =
            fun ω ↦ ((Z ω) ^ 2 - 2 * m * |Z ω|) + m ^ 2 := funext fun ω ↦ by
          have : |Z ω| ^ 2 = (Z ω) ^ 2 := sq_abs (Z ω); linarith [sq (|Z ω| - m)]
        have hlin1 : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * m * |Z ω|) μ :=
          hZ_Lp.integrable_sq.sub (((hZ_Lp.integrable one_le_two).abs).const_mul (2 * m))
        rw [hfun, integral_add hlin1 (integrable_const (m ^ 2))]
        have hsub : (∫ ω, ((Z ω) ^ 2 - 2 * m * |Z ω|) ∂μ) =
            (∫ ω, (Z ω) ^ 2 ∂μ) - 2 * m * ∫ ω, |Z ω| ∂μ := by
          rw [integral_sub hZ_Lp.integrable_sq
              (((hZ_Lp.integrable one_le_two).abs).const_mul (2 * m)),
            integral_const_mul (2 * m) (fun ω ↦ |Z ω|)]
        rw [hsub, integral_const, probReal_univ, one_smul]
        change (∫ ω, (Z ω) ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ ω, (Z ω) ^ 2 ∂μ) - m ^ 2
        ring
      have hvar_eq : Var[kdeBlock B h Ker X l x; μ] = ∫ ω, (Z ω) ^ 2 ∂μ := by
        rw [variance_eq_integral hk_Lp.aemeasurable, hmean_x x]
      linarith
    have hvar_bd := variance_kdeBlock_le hB hh hKer_meas hKer_nn hKer_sup hX_meas hsum l x
    have hc_sq : c_var ^ 2 =
        K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / ((B : ℝ) * h ^ (2 * d)) := by
      have htot_nn : 0 ≤ totalMixingSum X μ := by
        rw [totalMixingSum_apply]
        exact tsum_nonneg fun k ↦ natProcessAlphaMixing_nonneg X μ (k + 1)
      dsimp only [c_var]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow, two_mul d, pow_add]
      field_simp [hB_pos.ne', hh.ne']
    have hm_le_sq : m ^ 2 ≤ c_var ^ 2 := hcs_sq.trans (hvar_bd.trans_eq hc_sq.symm)
    simpa only [Real.sqrt_sq hm_nn, Real.sqrt_sq hc_var_nn] using Real.sqrt_le_sqrt hm_le_sq
  have hQ_vol : volume.real Q_R = (2 * R) ^ d := by
    rw [measureReal_def, hQ_eq_pi, volume_pi_pi]
    simp only [Real.volume_Icc, show R - -R = 2 * R by ring, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R),
      ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 2 * R) d)]
  have hQ_fin : volume Q_R < ⊤ := by
    rw [hQ_eq_pi, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hcube_bd : (∫ x in Q_R, g_L1 x) ≤ (2 * R) ^ d * c_var := by
    have hconst_on : IntegrableOn (fun _ : Fin d → ℝ ↦ c_var) Q_R volume := by
      rw [IntegrableOn]; have : IsFiniteMeasure (volume.restrict Q_R) := ⟨by simp [hQ_fin]⟩
      exact integrable_const c_var
    calc
      ∫ x in Q_R, g_L1 x ≤ ∫ _x in Q_R, c_var :=
        setIntegral_mono hg_L1_int.integrableOn hconst_on hcs_pt
      _ = (2 * R) ^ d * c_var := by rw [setIntegral_const, hQ_vol, smul_eq_mul]
  change (∫ ω, (∫ x, D_prod (ω, x)) ∂μ) ≤ _
  rw [hswap, hsplit]
  exact (add_le_add hcube_bd htail_bd).trans_eq (by dsimp [c_var, f_h]; ring)

private lemma integrable_kdeBlock_prod {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℕ} (hB : 1 ≤ B) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_meas : Measurable Ker) (hKer_nn : ∀ u, 0 ≤ Ker u)
    (hKer_int : Integrable Ker volume) (hKer_one : ∫ u, Ker u = 1)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t)) (l : ℕ) :
    Integrable (fun p : Ω × (Fin d → ℝ) ↦ kdeBlock B h Ker X l p.2 p.1) (μ.prod volume) := by
  have hK_meas : Measurable (fun p : Ω × (Fin d → ℝ) ↦ kdeBlock B h Ker X l p.2 p.1) := by
    change Measurable fun p : Ω × (Fin d → ℝ) ↦
      ((B : ℝ) * h ^ d)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Ker (h⁻¹ • (p.2 - X (l * B + j) p.1))
    exact measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦
      hKer_meas.comp ((measurable_snd.sub ((hX_meas (l * B + j)).comp measurable_fst)).const_smul
        h⁻¹)
  rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ω ↦ integrable_kdeBlock B hh hKer_int X l ω, ?_⟩
  have h1 : ∀ ω, ∫ x, ‖kdeBlock B h Ker X l x ω‖ = 1 := fun ω ↦ by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (kdeBlock_nonneg hKer_nn hh.le X l _ ω)]
    exact (integral_kdeBlock hB hh hKer_int X l ω).trans hKer_one
  simp_rw [h1]; exact integrable_const 1

/-- $L^1$ consistency in outer probability of the mass-normalized Median-of-Means KDE under
summable $\alpha$-mixing and strictly fewer than `K / 2` corrupted blocks (`2 * n_o < K`): as
`h_seq m → 0⁺` and `B_seq m * (h_seq m) ^ (2 * d) → ∞`, for every `ε > 0`,
`μ.real {ω | ε ≤ ∫ x, |normalizedMomKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x|} → 0`. -/
theorem tendsto_measureReal_normalizedMomKDE_L1_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K n_o : ℕ} [NeZero K] (hno : 2 * n_o < K)
    {Ker : (Fin d → ℝ) → ℝ} {K_sup : ℝ}
    (hKer_cont : Continuous Ker) (hKer_nn : ∀ u, 0 ≤ Ker u)
    (hKer_int : Integrable Ker volume) (hKer_one : ∫ u, Ker u = 1)
    (hKer_sup : ∀ u, Ker u ≤ K_sup)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {f : (Fin d → ℝ) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing X μ (k + 1)))
    {h_seq : ℕ → ℝ} (hh_pos : ∀ m, 0 < h_seq m) (hh_zero : Tendsto h_seq atTop (nhds 0))
    {B_seq : ℕ → ℕ} (hBh : Tendsto (fun m ↦ (B_seq m : ℝ) * (h_seq m) ^ (2 * d)) atTop atTop)
    {X_corr : ℕ → ℕ → Ω → (Fin d → ℝ)}
    (hcorr : ∀ m, IsBlockCorruptedAtMost K (B_seq m) n_o X (X_corr m))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ μ.real
      {ω | ε ≤ ∫ x, |normalizedMomKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x|})
      atTop (nhds 0) := by
  have hf_one : ∫ x, f x = 1 :=
    integral_eq_one_of_map_eq_withDensity (hX_meas 0) hf_nn hf_int hX_dens
  have hh_nhdsWithin : Tendsto h_seq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_zero, Eventually.of_forall hh_pos⟩
  have hbias_zero :
      Tendsto (fun m ↦ ∫ x, |kdeSmoothedDensity (h_seq m) Ker f x - f x|) atTop (nhds 0) :=
    (tendsto_L1_kdeSmoothedDensity_sub_zero hKer_cont.measurable hKer_nn hKer_int hKer_one
      hf_int).comp hh_nhdsWithin
  have htot_nn : 0 ≤ totalMixingSum X μ := by
    rw [totalMixingSum_apply]
    exact tsum_nonneg fun k ↦ natProcessAlphaMixing_nonneg X μ (k + 1)
  have hK_nn : 0 ≤ K_sup := (hKer_nn 0).trans (hKer_sup 0)
  have htail_f_zero : Tendsto
      (fun k : ℕ ↦ ∫ x in ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)})ᶜ,
        f x) atTop (nhds 0) := by
    let Q (k : ℕ) : Set (Fin d → ℝ) :=
      {x | ∀ i, x i ∈ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)}
    have hQ_meas : ∀ k, MeasurableSet (Q k) := fun k ↦ by
      have heq : Q k = Set.univ.pi (fun _ ↦ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)) := by
        ext x; simp only [Q, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hind_eq : ∀ k, (∫ x in (Q k)ᶜ, f x) = ∫ x, (Q k)ᶜ.indicator f x :=
      fun k ↦ (integral_indicator (hQ_meas k).compl).symm
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop) f
      (Eventually.of_forall fun k ↦ hf_int.aestronglyMeasurable.indicator (hQ_meas k).compl)
      (Eventually.of_forall fun k ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ (Q k)ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hf_nn x)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact hf_nn x)
      hf_int
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
        have hxQ : x ∈ Q k := fun i ↦ abs_le.mp <|
          (norm_le_pi_norm x i).trans ((Nat.le_ceil ‖x‖).trans (by
            have : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith))
        exact (Set.indicator_of_notMem (not_not.mpr hxQ) f).symm)
    have hind_zero : Tendsto (fun k ↦ ∫ x in (Q k)ᶜ, f x) atTop (nhds 0) := by
      simpa only [hind_eq, integral_zero] using hlim
    exact hind_zero
  have hvar_zero : ∀ l : ℕ, Tendsto
      (fun m ↦ ∫ ω, (∫ x,
        |kdeBlock (B_seq m) (h_seq m) Ker X l x ω - kdeSmoothedDensity (h_seq m) Ker f x|) ∂μ)
      atTop (nhds 0) := fun l ↦ by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨k₀, hk₀⟩ := (htail_f_zero.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < η / 6))).exists_forall_of_atTop
    let R : ℝ := (k₀ : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    have htail_f_lt : 2 * ∫ x in ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R})ᶜ, f x < η / 3 := by
      have hk : ∫ x in ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-(k₀ + 1 : ℝ)) (k₀ + 1 : ℝ)})ᶜ,
          f x < η / 6 := hk₀ k₀ le_rfl
      have heq_R : ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R})ᶜ =
          ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-(k₀ + 1 : ℝ)) (k₀ + 1 : ℝ)})ᶜ := by
        dsimp [R]
      rw [heq_R]; linarith
    have h1_zero : Tendsto (fun m ↦ (2 * R) ^ d * K_sup *
        Real.sqrt ((1 + 8 * totalMixingSum X μ) / ((B_seq m : ℝ) * (h_seq m) ^ (2 * d))))
        atTop (nhds 0) := by
      have hdiv0 : Tendsto (fun m ↦ (1 + 8 * totalMixingSum X μ) /
          ((B_seq m : ℝ) * (h_seq m) ^ (2 * d))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hBh
      have hsq0 : Tendsto (fun m ↦ Real.sqrt ((1 + 8 * totalMixingSum X μ) /
          ((B_seq m : ℝ) * (h_seq m) ^ (2 * d)))) atTop (nhds 0) :=
        ((Real.continuous_sqrt.tendsto 0).comp hdiv0).trans_eq (by simp)
      simpa using tendsto_const_nhds.mul hsq0
    filter_upwards [hBh.eventually (eventually_gt_atTop 0),
      h1_zero.eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
      hbias_zero.eventually (gt_mem_nhds (by positivity : 0 < η / 6))] with m hBh_pos h1_lt hbias_lt
    have hB_ge1 : 1 ≤ B_seq m := by
      by_contra hB0
      have h0 : B_seq m = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul] at hBh_pos; exact lt_irrefl 0 hBh_pos
    have hB_pos : (0 : ℝ) < (B_seq m : ℝ) := Nat.cast_pos.mpr hB_ge1
    have hhd_pos : 0 < (h_seq m) ^ d := pow_pos (hh_pos m) d
    have hmain := integral_L1_kdeBlock_sub_smoothed_le hB_ge1 (hh_pos m) hR_pos
      hKer_cont.measurable hKer_nn hKer_int hKer_one hKer_sup hX_meas hX_id hf_nn hf_int hX_dens
      hsum l
    have halg : (2 * R) ^ d * ((h_seq m) ^ d)⁻¹ * K_sup *
        Real.sqrt ((1 + 8 * totalMixingSum X μ) / (B_seq m : ℝ)) =
        (2 * R) ^ d * K_sup * Real.sqrt ((1 + 8 * totalMixingSum X μ) /
          ((B_seq m : ℝ) * (h_seq m) ^ (2 * d))) := by
      have hinv : ((h_seq m) ^ d)⁻¹ = Real.sqrt (((h_seq m) ^ d)⁻¹ ^ 2) :=
        (Real.sqrt_sq (inv_nonneg.mpr hhd_pos.le)).symm
      rw [hinv, show (2 * R) ^ d * Real.sqrt (((h_seq m) ^ d)⁻¹ ^ 2) * K_sup *
          Real.sqrt ((1 + 8 * totalMixingSum X μ) / (B_seq m : ℝ)) =
          (2 * R) ^ d * K_sup * (Real.sqrt (((h_seq m) ^ d)⁻¹ ^ 2) *
            Real.sqrt ((1 + 8 * totalMixingSum X μ) / (B_seq m : ℝ))) by ring,
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 2; rw [two_mul d, pow_add]; field_simp [hB_pos.ne', (hh_pos m).ne']
    let Q_R : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Icc (-R) R}
    have hfh_int : Integrable (kdeSmoothedDensity (h_seq m) Ker f) volume :=
      (integral_abs_kdeSmoothedDensity_sub_le (hh_pos m) hKer_cont.measurable hKer_nn hKer_int
        hKer_one hf_int).1
    have htail_fh : ∫ x in Q_Rᶜ, kdeSmoothedDensity (h_seq m) Ker f x ≤
        (∫ x, |kdeSmoothedDensity (h_seq m) Ker f x - f x|) + ∫ x in Q_Rᶜ, f x := by
      have hpt : ∀ x, kdeSmoothedDensity (h_seq m) Ker f x ≤
          |kdeSmoothedDensity (h_seq m) Ker f x - f x| + f x := fun x ↦ by
        linarith [le_abs_self (kdeSmoothedDensity (h_seq m) Ker f x - f x)]
      calc
        ∫ x in Q_Rᶜ, kdeSmoothedDensity (h_seq m) Ker f x
          ≤ ∫ x in Q_Rᶜ, (|kdeSmoothedDensity (h_seq m) Ker f x - f x| + f x) :=
            setIntegral_mono hfh_int.integrableOn
              (((hfh_int.sub hf_int).abs).add hf_int).integrableOn hpt
        _ = (∫ x in Q_Rᶜ, |kdeSmoothedDensity (h_seq m) Ker f x - f x|) + ∫ x in Q_Rᶜ, f x :=
            integral_add ((hfh_int.sub hf_int).abs).integrableOn hf_int.integrableOn
        _ ≤ (∫ x, |kdeSmoothedDensity (h_seq m) Ker f x - f x|) + ∫ x in Q_Rᶜ, f x :=
            add_le_add_left (setIntegral_le_integral ((hfh_int.sub hf_int).abs)
              (ae_of_all _ fun _ ↦ abs_nonneg _)) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ abs_nonneg _)]
    rw [halg] at hmain
    linarith [hmain, h1_lt, htail_fh, hbias_lt, htail_f_lt]
  have hblk_f_zero : ∀ l : ℕ, Tendsto
      (fun m ↦ ∫ ω, (∫ x, |kdeBlock (B_seq m) (h_seq m) Ker X l x ω - f x|) ∂μ)
      atTop (nhds 0) := fun l ↦ by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ abs_nonneg _) ?_
      (((hvar_zero l).add hbias_zero).trans_eq (by rw [add_zero]))
    filter_upwards [hBh.eventually (eventually_gt_atTop 0)] with m hBh_pos
    have hB_ge1 : 1 ≤ B_seq m := by
      by_contra hB0; have h0 : B_seq m = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul] at hBh_pos; exact lt_irrefl 0 hBh_pos
    let f_h := kdeSmoothedDensity (h_seq m) Ker f
    have hfh_int : Integrable f_h volume :=
      (integral_abs_kdeSmoothedDensity_sub_le (hh_pos m) hKer_cont.measurable hKer_nn hKer_int
        hKer_one hf_int).1
    let K_prod : Ω × (Fin d → ℝ) → ℝ := fun p ↦ kdeBlock (B_seq m) (h_seq m) Ker X l p.2 p.1
    have hK_int : Integrable K_prod (μ.prod volume) :=
      integrable_kdeBlock_prod hB_ge1 (hh_pos m) hKer_cont.measurable hKer_nn hKer_int hKer_one
        hX_meas l
    have hint1 : Integrable (fun ω ↦ ∫ x, |K_prod (ω, x) - f x|) μ :=
      ((hK_int.sub (hf_int.comp_snd μ)).abs).integral_prod_left
    have hint2 : Integrable (fun ω ↦ ∫ x, |K_prod (ω, x) - f_h x|) μ :=
      ((hK_int.sub (hfh_int.comp_snd μ)).abs).integral_prod_left
    have hres : (∫ ω, (∫ x, |K_prod (ω, x) - f x|) ∂μ) ≤
        (∫ ω, (∫ x, |K_prod (ω, x) - f_h x|) ∂μ) + ∫ x, |f_h x - f x| := by
      calc
        ∫ ω, (∫ x, |K_prod (ω, x) - f x|) ∂μ
          ≤ ∫ ω, ((∫ x, |K_prod (ω, x) - f_h x|) + ∫ x, |f_h x - f x|) ∂μ := by
            refine integral_mono hint1 (hint2.add (integrable_const _)) fun ω ↦ ?_
            have hw_k : Integrable (fun x ↦ K_prod (ω, x)) volume :=
              integrable_kdeBlock (B_seq m) (hh_pos m) hKer_int X l ω
            have hpt_add : (∫ x, |K_prod (ω, x) - f x|) ≤
                ∫ x, (|K_prod (ω, x) - f_h x| + |f_h x - f x|) :=
              integral_mono (hw_k.sub hf_int).abs
                ((hw_k.sub hfh_int).abs.add (hfh_int.sub hf_int).abs)
                fun x ↦ by simpa [sub_add_sub_cancel] using
                  abs_add_le (K_prod (ω, x) - f_h x) (f_h x - f x)
            exact hpt_add.trans_eq
              (integral_add (hw_k.sub hfh_int).abs (hfh_int.sub hf_int).abs)
        _ = (∫ ω, (∫ x, |K_prod (ω, x) - f_h x|) ∂μ) + ∫ x, |f_h x - f x| := by
            rw [integral_add hint2 (integrable_const _), integral_const, probReal_univ, one_smul]
    exact hres
  let U (m : ℕ) (ω : Ω) : ℝ :=
    ∑ l : Fin K, ∫ x, |kdeBlock (B_seq m) (h_seq m) Ker X l.1 x ω - f x|
  let δ₀ : ℝ := min (1 / 2) (ε / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hε)
  let E (m : ℕ) : Set Ω := {ω | δ₀ ≤ U m ω}
  have hEU_zero : Tendsto (fun m ↦ (∫ ω, U m ω ∂μ) / δ₀) atTop (nhds 0) := by
    have hsum_zero : Tendsto (fun m ↦ ∑ l : Fin K,
        ∫ ω, (∫ x, |kdeBlock (B_seq m) (h_seq m) Ker X l.1 x ω - f x|) ∂μ) atTop (nhds 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin K))
        (fun l _ ↦ hblk_f_zero l.1)
    refine ((hsum_zero.div_const δ₀).congr' ?_).trans_eq (by simp)
    filter_upwards [hBh.eventually (eventually_gt_atTop 0)] with m hBh_pos
    have hB_ge1 : 1 ≤ B_seq m := by
      by_contra hB0; have h0 : B_seq m = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul] at hBh_pos; exact lt_irrefl 0 hBh_pos
    congr 1
    refine (integral_finsetSum Finset.univ fun l _ ↦ ?_).symm
    have hK_int := integrable_kdeBlock_prod (μ := μ) hB_ge1 (hh_pos m) hKer_cont.measurable
      hKer_nn hKer_int hKer_one hX_meas l.1
    exact ((hK_int.sub (hf_int.comp_snd μ)).abs).integral_prod_left
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hEU_zero
  filter_upwards [hBh.eventually (eventually_gt_atTop 0)] with m hBh_pos
  have hB_ge1 : 1 ≤ B_seq m := by
    by_contra hB0; have h0 : B_seq m = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at hBh_pos; exact lt_irrefl 0 hBh_pos
  have hincl : {ω | ε ≤ ∫ x,
      |normalizedMomKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x|} ⊆ E m := by
    classical
    intro ω hω; by_contra hnot
    have hU_lt : U m ω < δ₀ := not_le.mp hnot
    obtain ⟨hdiff_int, hmed_le⟩ := integral_abs_momKDE_sub_le_sum_uncorrupted hno (hh_pos m)
      hKer_cont hKer_int (hcorr m) hf_int ω (inst := Classical.decPred _)
    have hsub_univ : ∑ l ∈ Finset.univ.filter (fun l : Fin K ↦
        ∀ j ∈ Finset.Icc 1 (B_seq m), X_corr m (l.1 * B_seq m + j) ω = X (l.1 * B_seq m + j) ω),
        (∫ x, |kdeBlock (B_seq m) (h_seq m) Ker X l.1 x ω - f x|) ≤ U m ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    have hmom_lt1 : ∫ x, |momKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x| < 1 :=
      (hmed_le.trans hsub_univ).trans_lt (hU_lt.trans_le ((min_le_left _ _).trans (by norm_num)))
    have hmom_int :
        Integrable (fun x ↦ momKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω) volume := by
      have heq : (fun x ↦ momKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω) =
          fun x ↦ (momKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x) + f x :=
        funext fun _ ↦ by ring
      rw [heq]; exact hdiff_int.add hf_int
    have hnorm_le := (integral_abs_normalizedMomKDE_sub_le (hh_pos m).le hKer_nn hmom_int hf_int
      hf_one hmom_lt1).2
    have hlt_eps : 2 * U m ω < ε := by linarith [hU_lt.trans_le (min_le_right _ _)]
    have hge_eps : ε ≤ ∫ x, |normalizedMomKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x| := hω
    linarith [hmed_le.trans hsub_univ]
  have hU_int_meas : Integrable (U m) μ ∧ AEStronglyMeasurable (U m) μ := by
    have hterm_int : ∀ l : Fin K, Integrable
        (fun ω ↦ ∫ x, |kdeBlock (B_seq m) (h_seq m) Ker X l.1 x ω - f x|) μ := fun l ↦ by
      have hK_int := integrable_kdeBlock_prod (μ := μ) hB_ge1 (hh_pos m) hKer_cont.measurable
        hKer_nn hKer_int hKer_one hX_meas l.1
      exact ((hK_int.sub (hf_int.comp_snd μ)).abs).integral_prod_left
    have hUi : Integrable (U m) μ := integrable_finsetSum Finset.univ fun l _ ↦ hterm_int l
    exact ⟨hUi, hUi.aestronglyMeasurable⟩
  have hU_nn : ∀ ω, 0 ≤ U m ω := fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  let U₀ : Ω → ℝ := hU_int_meas.2.mk (U m)
  have hU₀_meas : Measurable U₀ := hU_int_meas.2.stronglyMeasurable_mk.measurable
  have hU_ae : U m =ᵐ[μ] U₀ := hU_int_meas.2.ae_eq_mk
  let E₀ : Set Ω := {ω | δ₀ ≤ max 0 (U₀ ω)}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_le measurable_const (measurable_const.max hU₀_meas)
  have hE_le : μ.real (E m) ≤ μ.real E₀ := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [hU_ae] with ω hω hmem
    change δ₀ ≤ max 0 (U₀ ω)
    exact le_max_of_le_right (hω ▸ hmem)
  have hmarkov : δ₀ * μ.real E₀ ≤ ∫ ω, U m ω ∂μ := by
    have hmax_ae : (fun ω ↦ max 0 (U₀ ω)) =ᵐ[μ] U m :=
      hU_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω, max_eq_right (hU_nn ω)]
    calc
      δ₀ * μ.real E₀ = ∫ ω, E₀.indicator (fun _ ↦ δ₀) ω ∂μ := by
        rw [integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, max 0 (U₀ ω) ∂μ := integral_mono ((integrable_const _).indicator hE₀_meas)
          (hU_int_meas.1.congr hmax_ae.symm) fun ω ↦ by
            by_cases h : ω ∈ E₀
            · rw [Set.indicator_of_mem h]; exact h
            · rw [Set.indicator_of_notMem h]; exact le_max_left 0 _
      _ = ∫ ω, U m ω ∂μ := integral_congr_ae hmax_ae
  calc
    μ.real {ω | ε ≤ ∫ x,
        |normalizedMomKDE K (B_seq m) (h_seq m) Ker (X_corr m) x ω - f x|}
      ≤ μ.real (E m) := measureReal_mono hincl
    _ ≤ μ.real E₀ := hE_le
    _ ≤ (∫ ω, U m ω ∂μ) / δ₀ := (le_div_iff₀ hδ₀_pos).mpr (by linarith)

end L1Consistency

end Papers.arxiv_2610_15974
