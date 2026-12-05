module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.FourPIComposition
public import Papers.arxiv_2605_16631.LyapunovStability
public import Papers.arxiv_2605_16631.ProjectionAndSOF
import Papers.arxiv_2605_16631.TransportPDE
import TauCeti.MeasureTheory.Function.Lp.Translation
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# DDE–PIE Forward Equivalence (`dde_to_pie_sol`)

Fundamental state map and forward equivalence from Delay Differential Equation (DDE) solutions
(Equation (1)) to Partial Integral Equation (PIE) solutions (Equation (5)) corresponding to the
forward direction of Lemma 3 in Braghini, Tognetti, and Peet
(`arXiv:2605.16631v1`). Converse reconstruction and exponential stability transfer reside in
`PIEConverse.lean`, and SOF stabilization (Theorem 11 and Corollary 12) resides in
`SOFStabilization.lean`.

## Main declarations

- `Papers.arxiv_2605_16631.ddeFundamentalState` and
  `Papers.arxiv_2605_16631.pieT_ddeFundamentalState`: fundamental state map
  $\mathbf{x}(t) = (x(t), \partial_s \phi_1(t, \cdot), \dots, \partial_s \phi_K(t, \cdot))$
  where $\phi_i(t, s) = x(t + s\tau_i)$ and $\partial_s \phi_i(t, s) = \tau_i \dot{x}(t + s\tau_i)$,
  satisfying $(\mathcal{T}\mathbf{x}(t))(s) = (x(t), x(t + s\tau_1), \dots, x(t + s\tau_K))$.
- `dde_to_pie_sol`: forward direction of Lemma 3, lifting every multi-delay DDE solution to a
  PIE solution.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{LemPIEDDE}` (Lemma 3, forward direction).

## Formalization Notes

- In Lemma 3, the paper writes
  $\mathbf{x}(t) = (x(t), \dot{x}(t + s\tau_1), \dots, \dot{x}(t + s\tau_K))$ in the forward
  direction and $\mathbf{x}(t) = (x(t), \partial_s \phi_1(t, s), \dots, \partial_s \phi_K(t, s))$
  in the converse direction; by the chain rule for $\phi_i(t, s) = x(t + s\tau_i)$, the exact
  spatial derivative matching $I_\tau = \mathrm{diag}(I_m \tau_1^{-1}, \dots, I_m \tau_K^{-1})$ in
  Equation (6) is $\partial_s \phi_i(t, s) = \tau_i \dot{x}(t + s\tau_i)$. Moreover, for $K > 1$,
  reconstructing a single DDE initial history $x_0 \in W^m[-\tau_K, 0]$ from $\mathbf{x}(0)$
  requires channel compatibility $\phi_i(0, r/\tau_i) = x_0(r)$ on $[-\tau_i, 0]$ for all
  $1 \le i \le K$. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial Topology

private lemma memLp_affine_unitMeasure {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {τ τ_max t T : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ τ_max) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hg : MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T))) :
    MemLp (fun s : ℝ => g (t + s * τ)) 2 unitMeasure := by
  let g₀ : ℝ → E := Set.indicator (Set.Icc (-τ_max) T) g
  have hg₀ : MemLp g₀ 2 MeasureTheory.volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hg
  let ψ : ℝ → ℝ := fun s => τ * s + t
  have hmeas_ψ : Measurable ψ := (measurable_const_mul τ).add_const t
  have hmap : Measure.map ψ MeasureTheory.volume =
      ENNReal.ofReal |τ|⁻¹ • MeasureTheory.volume := by
    have hcomp : ψ = (fun r : ℝ => r + t) ∘ (fun s : ℝ => τ * s) := by ext s; simp [ψ]
    rw [hcomp, ← Measure.map_map (measurable_add_const t) (measurable_const_mul τ),
      Real.map_volume_mul_left hτ_pos.ne',
      Measure.map_smul, (measurePreserving_add_right volume t).map_eq, abs_inv]
    exact (measurable_add_const t).aemeasurable
  have hqmp : QuasiMeasurePreserving ψ MeasureTheory.volume MeasureTheory.volume :=
    ⟨hmeas_ψ.aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  have haesm_vol : AEStronglyMeasurable (g₀ ∘ ψ) MeasureTheory.volume :=
    hg₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hcongr_ae : (fun s : ℝ => g (t + s * τ)) =ᵐ[unitMeasure] g₀ ∘ ψ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs1 : -1 ≤ s := hs.1
    have hs2 : s ≤ 0 := hs.2
    have h1 : -τ_max ≤ τ * s := by nlinarith [hs1, hs2, hτ_pos, hτ_le]
    have h2 : τ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ_pos.le hs2
    have hmem : ψ s ∈ Set.Icc (-τ_max) T :=
      ⟨by dsimp only [ψ]; linarith, by dsimp only [ψ]; linarith⟩
    dsimp only [Function.comp_apply, g₀]
    rw [Set.indicator_of_mem hmem]
    dsimp only [ψ]
    ring_nf
  have heLp_vol : eLpNorm (g₀ ∘ ψ) 2 MeasureTheory.volume < ⊤ := by
    have hg₀_map : AEStronglyMeasurable g₀ (Measure.map ψ MeasureTheory.volume) := by
      rw [hmap]
      exact hg₀.aestronglyMeasurable.smul_measure _
    rw [← eLpNorm_map_measure hg₀_map hqmp.aemeasurable, hmap,
      eLpNorm_smul_measure_of_ne_zero (by simp [hτ_pos.ne'])]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      hg₀.eLpNorm_lt_top
  rw [memLp_iff, eLpNorm_congr_ae hcongr_ae]
  exact lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) heLp_vol

private lemma memLp_ddeFundamentalState_bot {K m : ℕ}
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun s : ℝ => WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx
      τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) 2 unitMeasure := by
  have hcomp : ∀ idx : Fin (m * K),
      MemLp (fun s : ℝ =>
        let rk := finProdFinEquiv.symm idx
        τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) 2 unitMeasure := by
    intro idx
    let rk := finProdFinEquiv.symm idx
    have hm := memLp_affine_unitMeasure (hτ_pos rk.2) (hτ_le rk.2) ht le_rfl (hdx t ht)
    have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin m) => τ rk.2 * v.ofLp rk.1) :=
      continuous_const.mul
        ((continuous_apply rk.1).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous)
    refine (hm.norm.const_mul |τ rk.2|).mono'
      (hcoord.comp_aestronglyMeasurable hm.aestronglyMeasurable) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [rk]
    have hpi := PiLp.norm_apply_le (dx (t + s * τ (finProdFinEquiv.symm idx).2))
      (finProdFinEquiv.symm idx).1
    rw [Real.norm_eq_abs] at hpi
    exact mul_le_mul_of_nonneg_left hpi (abs_nonneg _)
  have hsum : (fun s : ℝ => WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx
      τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) =
      fun s : ℝ => ∑ idx : Fin (m * K),
        (let rk := finProdFinEquiv.symm idx; τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) •
          (WithLp.toLp 2 (Pi.single idx (1 : ℝ))) := by
    funext s; ext idx; simp [Pi.single_apply]
  rw [hsum]
  induction (Finset.univ : Finset (Fin (m * K))) using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hins : (fun s : ℝ => ∑ idx ∈ insert a S,
        (let rk := finProdFinEquiv.symm idx; τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) •
          (WithLp.toLp 2 (Pi.single idx (1 : ℝ)))) =
        fun s : ℝ =>
          ((let rk := finProdFinEquiv.symm a; τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) •
            (WithLp.toLp 2 (Pi.single a (1 : ℝ)))) +
          ∑ idx ∈ S,
            (let rk := finProdFinEquiv.symm idx; τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1) •
              (WithLp.toLp 2 (Pi.single idx (1 : ℝ))) := by
      funext s; exact Finset.sum_insert ha
    rw [hins]
    set e : EuclideanSpace ℝ (Fin (m * K)) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    refine MemLp.add ?_ ih
    refine ((hcomp a).norm.const_mul ‖e‖).mono'
      ((hcomp a).aestronglyMeasurable.smul_const e) ?_
    filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs, mul_comm]

public section

/-! ### DDE Fundamental State Map (Lemma 3) -/

/-- Fundamental PIE state $\mathbf{x}(t) = (x(t), \partial_s \phi_1(t, \cdot), \dots,
\partial_s \phi_K(t, \cdot)) \in \mathbb{R}L_2^{m, mK}[-1, 0]$ associated with a DDE
trajectory $x$ with derivative $dx$, where $\phi_i(t, s) = x(t + s\tau_i)$ and
$\partial_s \phi_i(t, s) = \tau_i \dot{x}(t + s\tau_i)$. -/
noncomputable def ddeFundamentalState {K m : ℕ}
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    (t : ℝ) (ht : 0 ≤ t) : RL2 m (m * K) :=
  mkRL2 (x t) ((memLp_ddeFundamentalState_bot τ τ_max hτ_pos hτ_le dx hdx ht).toLp _)

theorem ddeFundamentalState_fst {K m : ℕ}
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    (t : ℝ) (ht : 0 ≤ t) :
    (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.1 = x t := by
  unfold ddeFundamentalState
  exact mkRL2_fst _ _

theorem ddeFundamentalState_snd_ae {K m : ℕ}
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ s ∂unitMeasure,
      ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
      WithLp.toLp 2 fun idx : Fin (m * K) =>
        let rk := finProdFinEquiv.symm idx
        τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1 :=
  (memLp_ddeFundamentalState_bot τ τ_max hτ_pos hτ_le dx hdx ht).coeFn_toLp

/-- Action of the state-to-fundamental-state operator $\mathcal{T}$ on $\mathbf{x}(t)$:
$(\mathcal{T}\mathbf{x}(t))(s) = (x(t), x(t + s\tau_1), \dots, x(t + s\tau_K))$. -/
theorem pieT_ddeFundamentalState {K m : ℕ}
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    (hftc : ∀ a b : ℝ, -τ_max ≤ a → a ≤ b → ∫ r in a..b, dx r = x b - x a)
    (t : ℝ) (ht : 0 ≤ t) :
    (pieT K m (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht)).ofLp.1 = x t ∧
    ∀ᵐ s ∂unitMeasure,
      ((pieT K m (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht)).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
      WithLp.toLp 2 fun idx : Fin (m * K) =>
        let rk := finProdFinEquiv.symm idx
        (x (t + s * τ rk.2)).ofLp rk.1 := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [pieT_def, FourPIParams.toCLM_apply_fst, pieTParams_def]
    simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
      MeasureTheory.integral_zero, add_zero]
    change (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j *
      (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.1.ofLp j) = (x t).ofLp i
    rw [Finset.sum_eq_single i
      (fun j _ hji => by simp [Ne.symm hji])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp only [Matrix.one_apply_eq, one_mul, ddeFundamentalState_fst]
  · filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieTParams K m)
        (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht),
      ae_restrict_mem measurableSet_Icc] with s hs hsIcc
    change ((pieTParams K m).toCLM _).ofLp.2 s = _
    rw [hs]
    ext idx
    let rk := finProdFinEquiv.symm idx
    rw [pieTParams_def]
    have hQ2_pt : ∀ j : Fin m,
        Polynomial.eval s (if rk.1 = j then (1 : Polynomial ℝ) else 0) =
          if rk.1 = j then (1 : ℝ) else 0 := fun j => by
      split_ifs <;> simp
    have hR2_pt : ∀ idx₂ : Fin (m * K), ∀ θ : ℝ,
        evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ =
          if idx = idx₂ then (-1 : ℝ) else 0 := fun idx₂ θ => by
      split_ifs
      · change ((-1 : Polynomial (Polynomial ℝ)).eval (Polynomial.C s)).eval θ = -1
        simp
      · exact evalPoly2_zero s θ
    simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
      evalPoly2_zero, MeasureTheory.integral_zero, add_zero]
    have hQ2 : (∑ j : Fin m,
        Polynomial.eval s (if rk.1 = j then (1 : Polynomial ℝ) else 0) *
          (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.1.ofLp j) =
        (x t).ofLp rk.1 := by
      simp_rw [hQ2_pt, ddeFundamentalState_fst]
      rw [Finset.sum_eq_single rk.1]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ rk.1) hi
    have hR2 : (∑ idx₂ : Fin (m * K), ∫ θ in Set.Ioc s 0,
        evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ *
          ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂) =
        ∫ θ in Set.Ioc s 0,
          -(((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) := by
      have hterm : ∀ idx₂ : Fin (m * K), (∫ θ in Set.Ioc s 0,
          evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ *
            ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
              ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂) =
          ∫ θ in Set.Ioc s 0, (if idx = idx₂ then (-1 : ℝ) else 0) *
            ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
              ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂ := fun idx₂ =>
        integral_congr_ae (ae_of_all _ fun θ => by dsimp only; rw [hR2_pt idx₂ θ])
      simp_rw [hterm]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro idx₂ _ hne; simp [Ne.symm hne]
      · intro hi; exact absurd (Finset.mem_univ idx) hi
    have hae_bot := ddeFundamentalState_snd_ae τ τ_max hτ_pos hτ_le x dx hdx t ht
    have hR2_eq : (∫ θ in Set.Ioc s 0,
        -(((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx)) =
        -∫ θ in s..(0 : ℝ), τ rk.2 * (dx (t + θ * τ rk.2)).ofLp rk.1 := by
      rw [intervalIntegral.integral_of_le hsIcc.2, ← integral_neg]
      have hrest : MeasureTheory.volume.restrict (Set.Ioc s 0) =
          unitMeasure.restrict (Set.Ioc s 0) := by
        rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc_left hsIcc.1))).symm
      rw [hrest]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hae_bot] with θ hθ _
      rw [hθ]
    have hcov : (∫ θ in s..(0 : ℝ), τ rk.2 * (dx (t + θ * τ rk.2)).ofLp rk.1) =
        (x t).ofLp rk.1 - (x (t + s * τ rk.2)).ofLp rk.1 := by
      rw [intervalIntegral.integral_const_mul]
      have hshift : (∫ θ in s..(0 : ℝ), (dx (t + θ * τ rk.2)).ofLp rk.1) =
          ∫ θ in s..(0 : ℝ), (dx (τ rk.2 * θ + t)).ofLp rk.1 := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        ring_nf
      rw [hshift, intervalIntegral.integral_comp_mul_add (fun r => (dx r).ofLp rk.1)
        (hτ_pos rk.2).ne' t]
      have hs1 : -1 ≤ s := hsIcc.1
      have hs2 : s ≤ 0 := hsIcc.2
      have ha_le : -τ_max ≤ τ rk.2 * s + t := by nlinarith [hτ_pos rk.2, hτ_le rk.2, hs1, hs2]
      have hb_ge : τ rk.2 * s + t ≤ τ rk.2 * 0 + t := by nlinarith [hτ_pos rk.2, hs2]
      have hint_vec : (∫ r in (τ rk.2 * s + t)..(τ rk.2 * 0 + t), dx r) =
          x (τ rk.2 * 0 + t) - x (τ rk.2 * s + t) := hftc _ _ ha_le hb_ge
      have hcoord_int : (∫ r in (τ rk.2 * s + t)..(τ rk.2 * 0 + t), (dx r).ofLp rk.1) =
          (∫ r in (τ rk.2 * s + t)..(τ rk.2 * 0 + t), dx r).ofLp rk.1 := by
        let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj rk.1).comp
            (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
        have hcomm := proj.intervalIntegral_comp_comm (by
          have hm : Integrable dx (volume.restrict (Set.Icc (-τ_max) t)) :=
            (hdx t ht).integrable one_le_two
          have hsub : Set.uIcc (τ rk.2 * s + t) (τ rk.2 * 0 + t) ⊆ Set.Icc (-τ_max) t := by
            rw [Set.uIcc_of_le hb_ge]
            exact Set.Icc_subset_Icc ha_le (by linarith)
          exact (IntegrableOn.mono_set hm hsub).intervalIntegrable)
        simpa [proj] using hcomm
      rw [hcoord_int, hint_vec, smul_eq_mul]
      have hτne : τ rk.2 ≠ 0 := (hτ_pos rk.2).ne'
      have h0 : τ rk.2 * 0 + t = t := by ring
      have h1 : τ rk.2 * s + t = t + s * τ rk.2 := by ring
      rw [h0, h1, WithLp.ofLp_sub, Pi.sub_apply]
      field_simp [hτne]
    change (∑ j : Fin m,
        Polynomial.eval s (if rk.1 = j then (1 : Polynomial ℝ) else 0) *
          (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.1.ofLp j) +
      (∑ idx₂ : Fin (m * K), ∫ θ in Set.Ioc s 0,
        evalPoly2 (if idx = idx₂ then (-1 : Polynomial (Polynomial ℝ)) else 0) s θ *
          ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx₂) =
      (x (t + s * τ rk.2)).ofLp rk.1
    rw [hQ2, hR2, hR2_eq, hcov]
    ring

end

private lemma memLp_unscaled_bot {K m : ℕ}
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun s : ℝ => WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx
      (dx (t + s * τ rk.2)).ofLp rk.1) 2 unitMeasure := by
  have hcomp : ∀ idx : Fin (m * K),
      MemLp (fun s : ℝ =>
        let rk := finProdFinEquiv.symm idx
        (dx (t + s * τ rk.2)).ofLp rk.1) 2 unitMeasure := by
    intro idx
    let rk := finProdFinEquiv.symm idx
    have hm := memLp_affine_unitMeasure (hτ_pos rk.2) (hτ_le rk.2) ht le_rfl (hdx t ht)
    have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp rk.1) :=
      (continuous_apply rk.1).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
    refine hm.norm.mono' (hcoord.comp_aestronglyMeasurable hm.aestronglyMeasurable) ?_
    filter_upwards with s
    convert (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (dx (t + s * τ rk.2)) rk.1 :
      |(dx (t + s * τ rk.2)).ofLp rk.1| ≤ ‖dx (t + s * τ rk.2)‖) using 2
  have hsum : (fun s : ℝ => WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx
      (dx (t + s * τ rk.2)).ofLp rk.1) =
      fun s : ℝ => ∑ idx : Fin (m * K),
        (let rk := finProdFinEquiv.symm idx; (dx (t + s * τ rk.2)).ofLp rk.1) •
          (WithLp.toLp 2 (Pi.single idx (1 : ℝ))) := by
    funext s; ext idx; simp [Pi.single_apply]
  rw [hsum]
  induction (Finset.univ : Finset (Fin (m * K))) using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hins : (fun s : ℝ => ∑ idx ∈ insert a S,
        (let rk := finProdFinEquiv.symm idx; (dx (t + s * τ rk.2)).ofLp rk.1) •
          (WithLp.toLp 2 (Pi.single idx (1 : ℝ)))) =
        fun s : ℝ =>
          ((let rk := finProdFinEquiv.symm a; (dx (t + s * τ rk.2)).ofLp rk.1) •
            (WithLp.toLp 2 (Pi.single a (1 : ℝ)))) +
          ∑ idx ∈ S,
            (let rk := finProdFinEquiv.symm idx; (dx (t + s * τ rk.2)).ofLp rk.1) •
              (WithLp.toLp 2 (Pi.single idx (1 : ℝ))) := by
      funext s; exact Finset.sum_insert ha
    rw [hins]
    set e : EuclideanSpace ℝ (Fin (m * K)) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    refine MemLp.add ?_ ih
    refine ((hcomp a).norm.const_mul ‖e‖).mono'
      ((hcomp a).aestronglyMeasurable.smul_const e) ?_
    filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs, mul_comm]

private lemma ddesol_top_Q1_sum {K p m : ℕ} (M₀ : Matrix (Fin p) (Fin m) ℝ)
    (Mᵢ : Fin K → Matrix (Fin p) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    (hftc : ∀ a b : ℝ, -τ_max ≤ a → a ≤ b → ∫ r in a..b, dx r = x b - x a)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin p) :
    (∑ j : Fin m, (M₀ + ∑ k : Fin K, Mᵢ k) i j * (x t).ofLp j) +
      ∑ idx : Fin (m * K), ∫ θ,
        (-Mᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
          ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
            ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure =
      (Matrix.toEuclideanLin M₀ (x t)).ofLp i +
        ∑ k : Fin K, (Matrix.toEuclideanLin (Mᵢ k) (x (t - τ k))).ofLp i := by
  have hae := ddeFundamentalState_snd_ae τ τ_max hτ_pos hτ_le x dx hdx t ht
  have hint_idx : ∀ idx : Fin (m * K),
      (∫ θ, (-Mᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
        ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
      (-Mᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
        ((x t).ofLp (finProdFinEquiv.symm idx).1 -
          (x (t - τ (finProdFinEquiv.symm idx).2)).ofLp (finProdFinEquiv.symm idx).1) := by
    intro idx
    let rk := finProdFinEquiv.symm idx
    have hcongr : (∫ θ, (-Mᵢ rk.2 i rk.1) *
        ((ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht).ofLp.2 :
          ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
        ∫ θ, (-Mᵢ rk.2 i rk.1) * (τ rk.2 * (dx (t + θ * τ rk.2)).ofLp rk.1) ∂unitMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with θ hθ
      rw [hθ]
    rw [hcongr, integral_const_mul, unitMeasure_def, unitIntervalNeg_def,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul]
    have hshift : (∫ θ in (-1 : ℝ)..(0 : ℝ), (dx (t + θ * τ rk.2)).ofLp rk.1) =
        ∫ θ in (-1 : ℝ)..(0 : ℝ), (dx (τ rk.2 * θ + t)).ofLp rk.1 :=
      intervalIntegral.integral_congr fun θ _ => by ring_nf
    rw [hshift, intervalIntegral.integral_comp_mul_add (fun r => (dx r).ofLp rk.1)
      (hτ_pos rk.2).ne' t]
    have ha_le : -τ_max ≤ τ rk.2 * (-1) + t := by nlinarith [hτ_le rk.2, ht]
    have hb_ge : τ rk.2 * (-1) + t ≤ τ rk.2 * 0 + t := by nlinarith [hτ_pos rk.2]
    have hint_vec : (∫ r in (τ rk.2 * (-1) + t)..(τ rk.2 * 0 + t), dx r) =
        x (τ rk.2 * 0 + t) - x (τ rk.2 * (-1) + t) := hftc _ _ ha_le hb_ge
    have hcoord_int : (∫ r in (τ rk.2 * (-1) + t)..(τ rk.2 * 0 + t), (dx r).ofLp rk.1) =
        (∫ r in (τ rk.2 * (-1) + t)..(τ rk.2 * 0 + t), dx r).ofLp rk.1 := by
      let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj rk.1).comp
          (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
      have hcomm := proj.intervalIntegral_comp_comm (by
        have hm : Integrable dx (volume.restrict (Set.Icc (-τ_max) t)) :=
          (hdx t ht).integrable one_le_two
        have hsub : Set.uIcc (τ rk.2 * (-1) + t) (τ rk.2 * 0 + t) ⊆ Set.Icc (-τ_max) t := by
          rw [Set.uIcc_of_le hb_ge]
          exact Set.Icc_subset_Icc ha_le (by linarith)
        exact (IntegrableOn.mono_set hm hsub).intervalIntegrable)
      simpa [proj] using hcomm
    dsimp only [rk] at hcoord_int hint_vec ⊢
    rw [hcoord_int, hint_vec, smul_eq_mul]
    have hτne : τ (finProdFinEquiv.symm idx).2 ≠ 0 := (hτ_pos _).ne'
    have h0 : τ (finProdFinEquiv.symm idx).2 * 0 + t = t := by ring
    have h1 : τ (finProdFinEquiv.symm idx).2 * (-1) + t = t - τ (finProdFinEquiv.symm idx).2 := by
      ring
    rw [h0, h1, WithLp.ofLp_sub, Pi.sub_apply]
    field_simp [hτne]
  rw [Finset.sum_congr rfl fun idx _ => hint_idx idx]
  have hsplit : (∑ idx : Fin (m * K),
      (-Mᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
        ((x t).ofLp (finProdFinEquiv.symm idx).1 -
          (x (t - τ (finProdFinEquiv.symm idx).2)).ofLp (finProdFinEquiv.symm idx).1)) =
      ∑ k : Fin K, ∑ j : Fin m,
        (-Mᵢ k i j) * ((x t).ofLp j - (x (t - τ k)).ofLp j) := by
    refine Eq.trans (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m × Fin K =>
      (-Mᵢ p.2 i p.1) * ((x t).ofLp p.1 - (x (t - τ p.2)).ofLp p.1))) ?_
    exact Fintype.sum_prod_type_right _
  rw [hsplit]
  have h1 : (∑ j : Fin m, (M₀ + ∑ k : Fin K, Mᵢ k) i j * (x t).ofLp j) =
      (∑ j : Fin m, M₀ i j * (x t).ofLp j) +
        ∑ k : Fin K, ∑ j : Fin m, Mᵢ k i j * (x t).ofLp j := by
    simp only [Matrix.add_apply, Matrix.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : (∑ k : Fin K, ∑ j : Fin m,
      (-Mᵢ k i j) * ((x t).ofLp j - (x (t - τ k)).ofLp j)) =
      -(∑ k : Fin K, ∑ j : Fin m, Mᵢ k i j * (x t).ofLp j) +
        ∑ k : Fin K, ∑ j : Fin m, Mᵢ k i j * (x (t - τ k)).ofLp j := by
    simp only [neg_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [h1, h2]
  have hM0 : (Matrix.toEuclideanLin M₀ (x t)).ofLp i = ∑ j : Fin m, M₀ i j * (x t).ofLp j := rfl
  have hMi : ∀ k : Fin K, (Matrix.toEuclideanLin (Mᵢ k) (x (t - τ k))).ofLp i =
      ∑ j : Fin m, Mᵢ k i j * (x (t - τ k)).ofLp j := fun _ => rfl
  rw [hM0]
  simp_rw [hMi]
  ring

private lemma abs_integral_nonneg_eq_setIntegral_uIoc {f : ℝ → ℝ} (hf : ∀ v, 0 ≤ f v)
    (a b : ℝ) :
    |∫ v in a..b, f v| = ∫ v in Set.uIoc a b, f v := by
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab, intervalIntegral.integral_of_le hab,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun v _ => hf v)]
  · rw [Set.uIoc_of_ge hba, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hba, abs_neg,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun v _ => hf v)]

private lemma ddesol_bot_rhs_eq {K m n_u : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (hdx : ∀ T : ℝ, 0 ≤ T → MemLp dx 2 (MeasureTheory.volume.restrict (Set.Icc (-τ_max) T)))
    (u0 : EuclideanSpace ℝ (Fin n_u)) {t : ℝ} (ht : 0 ≤ t) :
    (pieA A Aᵢ τ (ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht) +
        pieB K B u0).ofLp.2 =
      (memLp_unscaled_bot τ τ_max hτ_pos hτ_le dx hdx ht).toLp
        (fun s => WithLp.toLp 2 fun idx : Fin (m * K) =>
          let rk := finProdFinEquiv.symm idx; (dx (t + s * τ rk.2)).ofLp rk.1) := by
  let x_t := ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hdx t ht
  let dψ_fun : ℝ → EuclideanSpace ℝ (Fin (m * K)) := fun s =>
    WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx; (dx (t + s * τ rk.2)).ofLp rk.1
  have hdψ : MemLp dψ_fun 2 unitMeasure :=
    memLp_unscaled_bot τ τ_max hτ_pos hτ_le dx hdx ht
  rw [Lp.ext_iff]
  have hsum : (pieA A Aᵢ τ x_t + pieB K B u0).ofLp.2 =
      (pieA A Aᵢ τ x_t).ofLp.2 + (pieB K B u0).ofLp.2 := rfl
  rw [hsum]
  filter_upwards [Lp.coeFn_add (pieA A Aᵢ τ x_t).ofLp.2 (pieB K B u0).ofLp.2,
    FourPIParams.toCLM_apply_snd_ae (pieAParams A Aᵢ τ) x_t,
    FourPIParams.toCLM_apply_snd_ae (pieBParams K B) _,
    ddeFundamentalState_snd_ae τ τ_max hτ_pos hτ_le x dx hdx t ht,
    hdψ.coeFn_toLp] with s hs_add hs_a hs_b hs_f hs_d
  simp only [pieA_def, pieB_def, ContinuousLinearMap.comp_apply] at hs_add ⊢
  rw [hs_add, Pi.add_apply, hs_a, hs_b, hs_d]
  ext idx
  simp only [pieAParams_def, pieBParams_def, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
    Finset.sum_const_zero, evalPoly2_zero, MeasureTheory.integral_zero, add_zero, zero_add,
    WithLp.ofLp_add, Pi.add_apply, dψ_fun]
  rw [Finset.sum_eq_single idx]
  · simp only [ite_true, Polynomial.eval_C]
    have hfs := congrArg (fun v : EuclideanSpace ℝ (Fin (m * K)) => v.ofLp idx) hs_f
    simp only [x_t] at hfs ⊢
    rw [hfs, ← mul_assoc, inv_mul_cancel₀ (hτ_pos (finProdFinEquiv.symm idx).2).ne', one_mul]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ idx) hi

private lemma ddesol_bot_hasDerivWithinAt {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (_hτ_max : 0 ≤ τ_max)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (y : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hsol : IsDDESol A Aᵢ B C Cᵢ τ τ_max x₀ dx₀ x dx u y)
    {t : ℝ} (ht : 0 ≤ t) :
    let x_pie := fun r =>
      if hr : 0 ≤ r then ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 r hr else 0
    HasDerivWithinAt (fun r => (pieT K m (x_pie r)).ofLp.2)
      ((pieA A Aᵢ τ (x_pie t) + pieB K B (u t)).ofLp.2) (Set.Ici 0) t := by
  intro x_pie
  let dψ_fun : ℝ → EuclideanSpace ℝ (Fin (m * K)) := fun s =>
    WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx; (dx (t + s * τ rk.2)).ofLp rk.1
  have hdψ : MemLp dψ_fun 2 unitMeasure :=
    memLp_unscaled_bot τ τ_max hτ_pos hτ_le dx hsol.2.2.1 ht
  let dψ : L2Vec (m * K) := hdψ.toLp dψ_fun
  have hdψ_eq : (pieA A Aᵢ τ (x_pie t) + pieB K B (u t)).ofLp.2 = dψ := by
    have hxt : x_pie t = ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht := by
      simp [x_pie, ht]
    rw [hxt]
    exact ddesol_bot_rhs_eq A Aᵢ B τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 (u t) ht
  rw [hdψ_eq, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set τ_inv_sum : ℝ := (∑ k : Fin K, (τ k)⁻¹) + 1
  have hτ_inv_pos : 0 < τ_inv_sum := by
    have hsum_nn : 0 ≤ ∑ k : Fin K, (τ k)⁻¹ :=
      Finset.sum_nonneg fun k _ => inv_nonneg.mpr (hτ_pos k).le
    linarith
  set η : ℝ := c ^ 2 / τ_inv_sum
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hc) hτ_inv_pos
  set η₀ : ℝ := Real.sqrt η
  have hη₀_pos : 0 < η₀ := Real.sqrt_pos.mpr hη_pos
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel (EuclideanSpace ℝ (Fin m))
  have _ : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  let g : ℝ → EuclideanSpace ℝ (Fin m) := Set.indicator (Set.Icc (-τ_max) (t + 1)) dx
  have hg_mem : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (hsol.2.2.1 (t + 1) (by linarith))
  let g₀ : ℝ → EuclideanSpace ℝ (Fin m) := hg_mem.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg_mem.aestronglyMeasurable.measurable_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg_mem.aestronglyMeasurable.ae_eq_mk
  have htend := hg_mem.tendsto_eLpNorm_comp_add_sub one_le_two (by norm_num)
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ),
      eLpNorm (fun u => g (u + v) - g u) 2 volume < ENNReal.ofReal η₀ :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη₀_pos))
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min 1 δ₁
  have hδ_pos : 0 < δ := lt_min zero_lt_one hδ₁
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {r} hr_dist hr_mem => ?_⟩)
  have hr : 0 ≤ r := hr_mem
  set h : ℝ := r - t
  have hh_lt : |h| < δ := by simpa [h, Real.dist_eq] using hr_dist
  have hh1 : |h| ≤ 1 := (hh_lt.trans_le (min_le_left _ _)).le
  have hh_δ₁ : |h| < δ₁ := hh_lt.trans_le (min_le_right _ _)
  have hxr : x_pie r = ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 r hr := by
    simp [x_pie, hr]
  have hxt : x_pie t = ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht := by
    simp [x_pie, ht]
  have hr_bot := (pieT_ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
    hsol.2.2.2.1 r hr).2
  have ht_bot := (pieT_ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
    hsol.2.2.2.1 t ht).2
  rw [← hxr] at hr_bot
  rw [← hxt] at ht_bot
  have hshift_eq : ∀ k : Fin K, ∀ᵐ s ∂unitMeasure, g (t + s * τ k) = g₀ (t + s * τ k) := by
    intro k
    let ψk : ℝ → ℝ := fun s => τ k * s + t
    have hmap : Measure.map ψk volume = ENNReal.ofReal |τ k|⁻¹ • volume := by
      have hcomp : ψk = (fun y : ℝ => y + t) ∘ (fun s : ℝ => τ k * s) := by ext s; simp [ψk]
      rw [hcomp, ← Measure.map_map (measurable_add_const t) (measurable_const_mul (τ k)),
        Real.map_volume_mul_left (hτ_pos k).ne',
        Measure.map_smul, (measurePreserving_add_right volume t).map_eq, abs_inv]
      exact (measurable_add_const t).aemeasurable
    have hqmp : QuasiMeasurePreserving ψk volume volume :=
      ⟨((measurable_const_mul (τ k)).add_const t).aemeasurable,
        by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    filter_upwards [ae_restrict_of_ae (hqmp.ae_eq_comp hg₀_ae)] with s hs
    simpa [ψk, add_comm, mul_comm] using hs
  have hshift_all : ∀ᵐ s ∂unitMeasure,
      ∀ k : Fin K, g (t + s * τ k) = g₀ (t + s * τ k) := by
    rw [ae_all_iff]
    exact hshift_eq
  let diffLp : L2Vec (m * K) := (pieT K m (x_pie r)).ofLp.2 - (pieT K m (x_pie t)).ofLp.2 - h • dψ
  let φ_diff : ℝ → EuclideanSpace ℝ (Fin (m * K)) := fun s =>
    WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx
      (x (r + s * τ rk.2)).ofLp rk.1 - (x (t + s * τ rk.2)).ofLp rk.1 -
        h * (dx (t + s * τ rk.2)).ofLp rk.1
  have hφ_ae : (diffLp : ℝ → EuclideanSpace ℝ (Fin (m * K))) =ᵐ[unitMeasure] φ_diff := by
    filter_upwards [Lp.coeFn_sub ((pieT K m (x_pie r)).ofLp.2 - (pieT K m (x_pie t)).ofLp.2)
        (h • dψ),
      Lp.coeFn_sub (pieT K m (x_pie r)).ofLp.2 (pieT K m (x_pie t)).ofLp.2,
      Lp.coeFn_smul h dψ, hr_bot, ht_bot, hdψ.coeFn_toLp] with s h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
    ext idx
    simp [φ_diff, dψ_fun]
  have hnorm_enorm : ‖diffLp‖ₑ ^ (2 : ℝ) =
      ∫⁻ s, ‖φ_diff s‖ₑ ^ (2 : ℝ) ∂unitMeasure := by
    have hnorm_eq : ‖diffLp‖ₑ = eLpNorm φ_diff 2 unitMeasure := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hφ_ae]
    have haesm : AEStronglyMeasurable φ_diff unitMeasure :=
      (Lp.aestronglyMeasurable diffLp).congr hφ_ae
    rw [hnorm_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hpt_bound : ∀ᵐ s ∂unitMeasure,
      ‖φ_diff s‖ₑ ^ (2 : ℝ) ≤ ∑ k : Fin K, ENNReal.ofReal |h| *
        ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hshift_all] with s hs hgs
    have hnorm_sq : ‖φ_diff s‖ ^ 2 = ∑ k : Fin K,
        ‖x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum1 : (∑ idx : Fin (m * K), ‖(φ_diff s).ofLp idx‖ ^ 2) =
          ∑ k : Fin K, ∑ j : Fin m,
            ‖(x (r + s * τ k)).ofLp j - (x (t + s * τ k)).ofLp j -
              h * (dx (t + s * τ k)).ofLp j‖ ^ 2 := by
        rw [← Equiv.sum_comp finProdFinEquiv
            (fun idx : Fin (m * K) => ‖(φ_diff s).ofLp idx‖ ^ 2),
          Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        simp [φ_diff]
      rw [hsum1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Real.norm_eq_abs]
    have hk_bound : ∀ k : Fin K,
        (‖x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k)‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal |h| *
          ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂volume := by
      intro k
      let a : ℝ := t + s * τ k
      have hs1 : -1 ≤ s := hs.1
      have hs2 : s ≤ 0 := hs.2
      have hsτ_ge : -τ_max ≤ s * τ k := by nlinarith [hs1, hs2, hτ_pos k, hτ_le k]
      have hsτ_le : s * τ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs2 (hτ_pos k).le
      have ha_mem : a ∈ Set.Icc (-τ_max) (t + 1) :=
        ⟨by dsimp only [a]; linarith [ht, hsτ_ge], by dsimp only [a]; linarith [hsτ_le]⟩
      have hav_mem : ∀ v ∈ Set.uIcc 0 h, a + v ∈ Set.Icc (-τ_max) (t + 1) := by
        intro v hv
        have hv_mem : t + v ∈ Set.uIcc t r := by
          rcases le_total 0 h with hh0 | hh0
          · rw [Set.uIcc_of_le hh0] at hv
            rw [Set.uIcc_of_le (by linarith : t ≤ r)]
            exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
          · rw [Set.uIcc_of_ge hh0] at hv
            rw [Set.uIcc_of_ge (by linarith : r ≤ t)]
            exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have htv_ge : 0 ≤ t + v := by
          rcases Set.mem_uIcc.mp hv_mem with h1 | h1 <;> linarith
        have htv_le : t + v ≤ t + 1 := by
          have hv_abs : |v| ≤ |h| := by
            rcases le_total 0 h with hh0 | hh0
            · rw [Set.uIcc_of_le hh0] at hv
              rw [abs_of_nonneg hv.1, abs_of_nonneg hh0]
              exact hv.2
            · rw [Set.uIcc_of_ge hh0] at hv
              rw [abs_of_nonpos hv.2, abs_of_nonpos hh0]
              linarith [hv.1]
          linarith [le_abs_self v, neg_le_abs v]
        refine ⟨by dsimp only [a]; linarith [htv_ge, hsτ_ge],
          by dsimp only [a]; linarith [htv_le, hsτ_le]⟩
      have hab_mem : a + h ∈ Set.Icc (-τ_max) (t + 1) := hav_mem h Set.right_mem_uIcc
      have hftc_k : x (r + s * τ k) - x (t + s * τ k) = ∫ u in a..(a + h), dx u := by
        have hsum_eq : r + s * τ k = a + h := by dsimp only [a, h]; ring
        rw [hsum_eq]
        rcases le_total 0 h with hh0 | hh0
        · exact (hsol.2.2.2.1 a (a + h) ha_mem.1 (by linarith)).symm
        · rw [intervalIntegral.integral_symm,
            hsol.2.2.2.1 (a + h) a hab_mem.1 (by linarith), neg_sub]
      have hdx_int : IntervalIntegrable (fun v => dx (a + v)) volume 0 h := by
        have : IsFiniteMeasure (volume.restrict (Set.uIcc 0 h)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
        have hg_shift : IntegrableOn (fun v => g (a + v)) (Set.uIcc 0 h) volume :=
          ((hg_mem.comp_measurePreserving (measurePreserving_add_left volume a)).mono_measure
            Measure.restrict_le_self).integrable one_le_two
        have hdx_on : IntegrableOn (fun v => dx (a + v)) (Set.uIcc 0 h) volume :=
          hg_shift.congr_fun
            (fun v hv => Set.indicator_of_mem (hav_mem v hv) dx)
            measurableSet_uIcc
        exact hdx_on.intervalIntegrable
      have hint_eq : x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k) =
          ∫ v in (0 : ℝ)..h, (dx (a + v) - dx a) := by
        rw [hftc_k]
        have hshift : (∫ u in a..(a + h), dx u) = ∫ v in (0 : ℝ)..h, dx (a + v) := by
          have h1 := (intervalIntegral.integral_comp_add_right dx a (a := 0) (b := h)).symm
          simp only [zero_add, add_comm a] at h1 ⊢
          exact h1
        have hconst : h • dx (t + s * τ k) = ∫ _ in (0 : ℝ)..h, dx a := by
          simp [a, intervalIntegral.integral_const]
        rw [hshift, hconst, intervalIntegral.integral_sub hdx_int intervalIntegrable_const]
      have hnorm_le : ‖x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k)‖ ≤
          ∫ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ := by
        rw [hint_eq]
        refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
        rw [abs_integral_nonneg_eq_setIntegral_uIoc (fun _ => norm_nonneg _)]
        refine le_of_eq (setIntegral_congr_ae measurableSet_uIoc ?_)
        have hmp : MeasurePreserving (fun v : ℝ => a + v) volume volume :=
          measurePreserving_add_left volume a
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hg₀_ae] with v hv hv_mem
        change g (a + v) = g₀ (a + v) at hv
        have hv_uicc : v ∈ Set.uIcc 0 h := Set.uIoc_subset_uIcc hv_mem
        have h1 : dx (a + v) = g (a + v) := by
          simp [g, Set.indicator_of_mem (hav_mem v hv_uicc)]
        have h2 : dx a = g₀ a := by
          rw [← hgs k]
          simp [g, Set.indicator_of_mem ha_mem, a]
        rw [h1, h2, hv]
      have hmeas_v : AEMeasurable (fun v => ‖g₀ (a + v) - g₀ a‖ₑ)
          (volume.restrict (Set.uIoc 0 h)) :=
        (((hg₀_meas.comp (measurable_const_add a)).sub measurable_const).eNorm).aemeasurable
      have hint_g0 : IntegrableOn (fun v => ‖g₀ (a + v) - g₀ a‖) (Set.uIoc 0 h) volume := by
        have hg₀_mem : MemLp g₀ 2 volume := hg_mem.ae_eq hg₀_ae
        have hshift_mem : MemLp (fun v => g₀ (a + v)) 2 volume := by
          have hmp := measurePreserving_add_left volume a
          exact hg₀_mem.comp_measurePreserving hmp
        have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 h)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
        have hsub_mem : MemLp (fun v => g₀ (a + v) - g₀ a) 2
            (volume.restrict (Set.uIoc 0 h)) :=
          (hshift_mem.mono_measure Measure.restrict_le_self).sub (memLp_const (g₀ a))
        exact (hsub_mem.integrable one_le_two).norm
      have hofReal : ENNReal.ofReal (∫ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖) =
          ∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_g0 (ae_of_all _ fun _ => norm_nonneg _)]
        refine lintegral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only
        rw [ofReal_norm]
      have hen_le : ‖x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k)‖ₑ ≤
          ∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ∂volume := by
        rw [← ofReal_norm, ← hofReal]
        exact ENNReal.ofReal_le_ofReal hnorm_le
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.uIoc 0 h))
        Real.HolderConjugate.two_two
        (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ENNReal)) _) hmeas_v
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
        MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter] at hcs
      have hvol : volume (Set.uIoc 0 h) = ENNReal.ofReal |h| := by
        rw [Real.volume_uIoc, sub_zero]
      rw [hvol] at hcs
      have hsq1 : (‖x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k)‖ₑ) ^ (2 : ℝ) ≤
          (∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ∂volume) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hen_le (by norm_num)
      have hsq2 : (∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ∂volume) ^ (2 : ℝ) ≤
          ((ENNReal.ofReal |h|) ^ ((1 : ℝ) / 2) *
            (∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ^ (2 : ℝ) ∂volume) ^
              ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hcs (by norm_num)
      have hmul_pow : ((ENNReal.ofReal |h|) ^ ((1 : ℝ) / 2) *
            (∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ^ (2 : ℝ) ∂volume) ^
              ((1 : ℝ) / 2)) ^ (2 : ℝ) =
          ENNReal.ofReal |h| *
            ∫⁻ v in Set.uIoc 0 h, ‖g₀ (a + v) - g₀ a‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
      exact hsq1.trans (hsq2.trans_eq hmul_pow)
    calc ‖φ_diff s‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖φ_diff s‖ ^ 2) := by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      _ = ∑ k : Fin K,
            (‖x (r + s * τ k) - x (t + s * τ k) - h • dx (t + s * τ k)‖ₑ) ^ (2 : ℝ) := by
          rw [hnorm_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      _ ≤ ∑ k : Fin K, ENNReal.ofReal |h| *
            ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)
              ∂volume := Finset.sum_le_sum fun k _ => hk_bound k
  have hmeas_F : ∀ k : Fin K, Measurable (fun p : ℝ × ℝ =>
      ‖g₀ (t + p.1 * τ k + p.2) - g₀ (t + p.1 * τ k)‖ₑ ^ (2 : ℝ)) := by
    intro k
    have h1 : Measurable (fun p : ℝ × ℝ => t + p.1 * τ k + p.2) :=
      ((measurable_const.add (measurable_fst.mul_const (τ k))).add measurable_snd)
    have h2 : Measurable (fun p : ℝ × ℝ => t + p.1 * τ k) :=
      measurable_const.add (measurable_fst.mul_const (τ k))
    exact (((hg₀_meas.comp h1).sub (hg₀_meas.comp h2)).eNorm).pow_const (2 : ℝ)
  have hinner_k : ∀ k : Fin K,
      (∫⁻ s, ∫⁻ v in Set.uIoc 0 h,
        ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂volume ∂unitMeasure) ≤
      ENNReal.ofReal (|h| * ((τ k)⁻¹ * η)) := by
    intro k
    have hswap := MeasureTheory.lintegral_lintegral_swap (μ := unitMeasure)
      (ν := volume.restrict (Set.uIoc 0 h))
      (f := fun s v => ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ))
      (hmeas_F k).aemeasurable
    rw [hswap]
    have hv_bound : ∀ v ∈ Set.uIoc 0 h,
        (∫⁻ s, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure) ≤
          ENNReal.ofReal ((τ k)⁻¹ * η) := by
      intro v hv
      have hv_abs : |v| < δ₁ := by
        have hv_le : |v| ≤ |h| := by
          rcases le_total 0 h with hh0 | hh0
          · rw [Set.uIoc_of_le hh0] at hv
            rw [abs_of_pos hv.1, abs_of_nonneg hh0]; exact hv.2
          · rw [Set.uIoc_of_ge hh0] at hv
            rw [abs_of_nonpos hv.2, abs_of_nonpos hh0]; linarith [hv.1]
        exact hv_le.trans_lt hh_δ₁
      have heLp_lt := hδ₁_ball (by simpa [Real.dist_eq] using hv_abs)
      let ψk : ℝ → ℝ := fun s => τ k * s + t
      have hmap : Measure.map ψk volume = ENNReal.ofReal (τ k)⁻¹ • volume := by
        have hcomp : ψk = (fun y : ℝ => y + t) ∘ (fun s : ℝ => τ k * s) := by ext s; simp [ψk]
        rw [hcomp, ← Measure.map_map (measurable_add_const t) (measurable_const_mul (τ k)),
          Real.map_volume_mul_left (hτ_pos k).ne',
          Measure.map_smul, (measurePreserving_add_right volume t).map_eq,
          abs_inv, abs_of_pos (hτ_pos k)]
        exact (measurable_add_const t).aemeasurable
      have hle_vol :
          (∫⁻ s, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure) ≤
          ∫⁻ s, ‖g₀ (ψk s + v) - g₀ (ψk s)‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [unitMeasure_def, unitIntervalNeg_def]
        refine (setLIntegral_le_lintegral (Set.Icc (-1 : ℝ) 0) _).trans_eq ?_
        refine lintegral_congr fun s => ?_
        dsimp only [ψk]; ring_nf
      have hcov : (∫⁻ s, ‖g₀ (ψk s + v) - g₀ (ψk s)‖ₑ ^ (2 : ℝ) ∂volume) =
          ENNReal.ofReal (τ k)⁻¹ * ∫⁻ u, ‖g₀ (u + v) - g₀ u‖ₑ ^ (2 : ℝ) ∂volume := by
        have hm_fn : Measurable (fun u : ℝ => ‖g₀ (u + v) - g₀ u‖ₑ ^ (2 : ℝ)) :=
          (((hg₀_meas.comp (measurable_add_const v)).sub hg₀_meas).eNorm).pow_const (2 : ℝ)
        rw [← lintegral_map hm_fn ((measurable_const_mul (τ k)).add_const t), hmap,
          lintegral_smul_measure, smul_eq_mul]
      have hg_sq : (∫⁻ u, ‖g₀ (u + v) - g₀ u‖ₑ ^ (2 : ℝ) ∂volume) =
          eLpNorm (fun u => g (u + v) - g u) 2 volume ^ (2 : ℝ) := by
        have hae_sub : (fun u => g (u + v) - g u) =ᵐ[volume] fun u => g₀ (u + v) - g₀ u :=
          ((measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hg₀_ae).sub
            hg₀_ae
        have haesm_sub : AEStronglyMeasurable (fun u => g₀ (u + v) - g₀ u) volume :=
          ((hg₀_meas.comp (measurable_add_const v)).sub hg₀_meas).aestronglyMeasurable
        rw [eLpNorm_congr_ae hae_sub,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm_sub]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul]
        norm_num
      have hbound_eta : eLpNorm (fun u => g (u + v) - g u) 2 volume ^ (2 : ℝ) ≤
          ENNReal.ofReal η := by
        have h1 : eLpNorm (fun u => g (u + v) - g u) 2 volume ^ (2 : ℝ) ≤
            (ENNReal.ofReal η₀) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow heLp_lt.le (by norm_num)
        refine h1.trans_eq ?_
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hη₀_pos.le 2]
        have hsq_eta : η₀ ^ 2 = η := Real.sq_sqrt hη_pos.le
        rw [hsq_eta]
      refine hle_vol.trans (hcov ▸ hg_sq ▸ ?_)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hτ_pos k).le)]
      exact mul_le_mul_of_nonneg_left hbound_eta zero_le
    calc (∫⁻ v in Set.uIoc 0 h,
            ∫⁻ s, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure ∂volume)
        ≤ ∫⁻ _ in Set.uIoc 0 h, ENNReal.ofReal ((τ k)⁻¹ * η) ∂volume :=
          setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun v hv => hv_bound v hv)
      _ = ENNReal.ofReal |h| * ENNReal.ofReal ((τ k)⁻¹ * η) := by
          rw [setLIntegral_const, Real.volume_uIoc, sub_zero, mul_comm]
      _ = ENNReal.ofReal (|h| * ((τ k)⁻¹ * η)) :=
          (ENNReal.ofReal_mul (abs_nonneg h)).symm
  have hsum_enorm : ‖diffLp‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((c * |h|) ^ 2) := by
    have hlint_sum : (∫⁻ s, (∑ k : Fin K, ENNReal.ofReal |h| *
            ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)
              ∂volume) ∂unitMeasure) =
        ∑ k : Fin K, ENNReal.ofReal |h| *
          ∫⁻ s, ∫⁻ v in Set.uIoc 0 h,
            ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂volume ∂unitMeasure := by
      have hadd : (∫⁻ s, (∑ k : Fin K, ENNReal.ofReal |h| *
            ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)
              ∂volume) ∂unitMeasure) =
          ∑ k : Fin K, ∫⁻ s, ENNReal.ofReal |h| *
            ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)
              ∂volume ∂unitMeasure := by
        induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (Measurable.const_mul (hmeas_F a).lintegral_prod_right' _), ih]
      rw [hadd]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_const_mul _ ((hmeas_F k).lintegral_prod_right')]
    calc ‖diffLp‖ₑ ^ (2 : ℝ)
        = ∫⁻ s, ‖φ_diff s‖ₑ ^ (2 : ℝ) ∂unitMeasure := hnorm_enorm
      _ ≤ ∫⁻ s, (∑ k : Fin K, ENNReal.ofReal |h| *
            ∫⁻ v in Set.uIoc 0 h, ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)
              ∂volume) ∂unitMeasure := lintegral_mono_ae hpt_bound
      _ = ∑ k : Fin K, ENNReal.ofReal |h| *
            ∫⁻ s, ∫⁻ v in Set.uIoc 0 h,
              ‖g₀ (t + s * τ k + v) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂volume ∂unitMeasure :=
          hlint_sum
      _ ≤ ∑ k : Fin K, ENNReal.ofReal |h| * ENNReal.ofReal (|h| * ((τ k)⁻¹ * η)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hinner_k k) zero_le
      _ = ENNReal.ofReal (|h| ^ 2 * (∑ k : Fin K, (τ k)⁻¹) * η) := by
          have hterm : ∀ k : Fin K,
              ENNReal.ofReal |h| * ENNReal.ofReal (|h| * ((τ k)⁻¹ * η)) =
                ENNReal.ofReal (|h| ^ 2 * (τ k)⁻¹ * η) := fun k => by
            rw [← ENNReal.ofReal_mul (abs_nonneg h)]
            congr 1; ring
          simp_rw [hterm]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hτ_pos k).le)) hη_pos.le)]
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ENNReal.ofReal ((c * |h|) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_sum : (∑ k : Fin K, (τ k)⁻¹) * η ≤ c ^ 2 := by
            dsimp only [η]
            rw [mul_div_assoc', div_le_iff₀ hτ_inv_pos]
            nlinarith [sq_nonneg c]
          calc |h| ^ 2 * (∑ k : Fin K, (τ k)⁻¹) * η
              = |h| ^ 2 * ((∑ k : Fin K, (τ k)⁻¹) * η) := by ring
            _ ≤ |h| ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left hle_sum (sq_nonneg _)
            _ = (c * |h|) ^ 2 := by ring
  have hsq_real : ‖diffLp‖ ^ 2 ≤ (c * |h|) ^ 2 := by
    have hlhs : ‖diffLp‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖diffLp‖ ^ 2) := by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [hlhs] at hsum_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsum_enorm
  have hreal_le : ‖diffLp‖ ≤ c * |h| :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (abs_nonneg h))).mp hsq_real
  simpa [diffLp, h, Real.norm_eq_abs] using hreal_le

private lemma ddesol_bot_continuousOn {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (_hτ_max : 0 ≤ τ_max)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (y : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hsol : IsDDESol A Aᵢ B C Cᵢ τ τ_max x₀ dx₀ x dx u y) :
    let x_pie := fun r =>
      if hr : 0 ≤ r then ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 r hr else 0
    ContinuousOn (fun r => (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)).ofLp.2) (Set.Ici 0) := by
  intro x_pie t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht0 : 0 ≤ t := ht
  set τ_inv_sum : ℝ := (∑ k : Fin K, (τ k)⁻¹) + 1
  have hτ_inv_pos : 0 < τ_inv_sum := by
    have hsum_nn : 0 ≤ ∑ k : Fin K, (τ k)⁻¹ :=
      Finset.sum_nonneg fun k _ => inv_nonneg.mpr (hτ_pos k).le
    linarith
  set η : ℝ := (ε / 2) ^ 2 / τ_inv_sum
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos (half_pos hε)) hτ_inv_pos
  set η₀ : ℝ := Real.sqrt η
  have hη₀_pos : 0 < η₀ := Real.sqrt_pos.mpr hη_pos
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel (EuclideanSpace ℝ (Fin m))
  have _ : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  let g : ℝ → EuclideanSpace ℝ (Fin m) := Set.indicator (Set.Icc (-τ_max) (t + 1)) dx
  have hg_mem : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (hsol.2.2.1 (t + 1) (by linarith))
  let g₀ : ℝ → EuclideanSpace ℝ (Fin m) := hg_mem.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg_mem.aestronglyMeasurable.measurable_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg_mem.aestronglyMeasurable.ae_eq_mk
  have htend := hg_mem.tendsto_eLpNorm_comp_add_sub one_le_two (by norm_num)
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ),
      eLpNorm (fun u => g (u + v) - g u) 2 volume < ENNReal.ofReal η₀ :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη₀_pos))
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun {r} hr_mem hr_dist => ?_⟩
  have hr : 0 ≤ r := hr_mem
  set h : ℝ := r - t
  have hh_lt : |h| < min 1 δ₁ := by simpa [h, Real.dist_eq] using hr_dist
  have hh1 : |h| ≤ 1 := (hh_lt.trans_le (min_le_left _ _)).le
  have hh_δ₁ : |h| < δ₁ := hh_lt.trans_le (min_le_right _ _)
  have hxr : x_pie r = ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 r hr := by
    simp [x_pie, hr]
  have hxt : x_pie t = ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht0 := by
    simp [x_pie, ht0]
  let dψ_fun : ℝ → ℝ → EuclideanSpace ℝ (Fin (m * K)) := fun q s =>
    WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx; (dx (q + s * τ rk.2)).ofLp rk.1
  have hr_mem_bot := memLp_unscaled_bot τ τ_max hτ_pos hτ_le dx hsol.2.2.1 hr
  have ht_mem_bot := memLp_unscaled_bot τ τ_max hτ_pos hτ_le dx hsol.2.2.1 ht0
  have hr_rhs : (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)).ofLp.2 = hr_mem_bot.toLp (dψ_fun r) := by
    rw [hxr]
    exact ddesol_bot_rhs_eq A Aᵢ B τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 (u r) hr
  have ht_rhs : (pieA A Aᵢ τ (x_pie t) + pieB K B (u t)).ofLp.2 = ht_mem_bot.toLp (dψ_fun t) := by
    rw [hxt]
    exact ddesol_bot_rhs_eq A Aᵢ B τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 (u t) ht0
  let diffLp : L2Vec (m * K) :=
    (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)).ofLp.2 -
      (pieA A Aᵢ τ (x_pie t) + pieB K B (u t)).ofLp.2
  let φ_diff : ℝ → EuclideanSpace ℝ (Fin (m * K)) := fun s =>
    WithLp.toLp 2 fun idx : Fin (m * K) =>
      let rk := finProdFinEquiv.symm idx
      (dx (r + s * τ rk.2)).ofLp rk.1 - (dx (t + s * τ rk.2)).ofLp rk.1
  have hφ_ae : (diffLp : ℝ → EuclideanSpace ℝ (Fin (m * K))) =ᵐ[unitMeasure] φ_diff := by
    have hdiff_eq : diffLp = hr_mem_bot.toLp (dψ_fun r) - ht_mem_bot.toLp (dψ_fun t) := by
      dsimp only [diffLp]
      rw [hr_rhs, ht_rhs]
    rw [hdiff_eq]
    filter_upwards [Lp.coeFn_sub (hr_mem_bot.toLp (dψ_fun r)) (ht_mem_bot.toLp (dψ_fun t)),
      hr_mem_bot.coeFn_toLp, ht_mem_bot.coeFn_toLp] with s hs_sub hs_r hs_t
    rw [hs_sub, Pi.sub_apply, hs_r, hs_t]
    ext idx
    simp [φ_diff]
  have hnorm_enorm : ‖diffLp‖ₑ ^ (2 : ℝ) =
      ∫⁻ s, ‖φ_diff s‖ₑ ^ (2 : ℝ) ∂unitMeasure := by
    have hnorm_eq : ‖diffLp‖ₑ = eLpNorm φ_diff 2 unitMeasure := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hφ_ae]
    have haesm : AEStronglyMeasurable φ_diff unitMeasure :=
      (Lp.aestronglyMeasurable diffLp).congr hφ_ae
    rw [hnorm_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hshift_eq_at : ∀ (q : ℝ) (k : Fin K),
      ∀ᵐ s ∂unitMeasure, g (q + s * τ k) = g₀ (q + s * τ k) := by
    intro q k
    let ψk : ℝ → ℝ := fun s => τ k * s + q
    have hmap : Measure.map ψk volume = ENNReal.ofReal |τ k|⁻¹ • volume := by
      have hcomp : ψk = (fun y : ℝ => y + q) ∘ (fun s : ℝ => τ k * s) := by ext s; simp [ψk]
      rw [hcomp, ← Measure.map_map (measurable_add_const q) (measurable_const_mul (τ k)),
        Real.map_volume_mul_left (hτ_pos k).ne',
        Measure.map_smul, (measurePreserving_add_right volume q).map_eq, abs_inv]
      exact (measurable_add_const q).aemeasurable
    have hqmp : QuasiMeasurePreserving ψk volume volume :=
      ⟨((measurable_const_mul (τ k)).add_const q).aemeasurable,
        by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    filter_upwards [ae_restrict_of_ae (hqmp.ae_eq_comp hg₀_ae)] with s hs
    simpa [ψk, add_comm, mul_comm] using hs
  have hshift_all : ∀ᵐ s ∂unitMeasure,
      ∀ k : Fin K, g (t + s * τ k) = g₀ (t + s * τ k) ∧ g (r + s * τ k) = g₀ (r + s * τ k) := by
    rw [ae_all_iff]
    exact fun k => (hshift_eq_at t k).and (hshift_eq_at r k)
  have hpt_ae : ∀ᵐ s ∂unitMeasure,
      ‖φ_diff s‖ₑ ^ (2 : ℝ) = ∑ k : Fin K,
        ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hshift_all] with s hs hgs
    have hnorm_sq : ‖φ_diff s‖ ^ 2 =
        ∑ k : Fin K, ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum1 : (∑ idx : Fin (m * K), ‖(φ_diff s).ofLp idx‖ ^ 2) =
          ∑ k : Fin K, ∑ j : Fin m,
            ‖(dx (r + s * τ k)).ofLp j - (dx (t + s * τ k)).ofLp j‖ ^ 2 := by
        rw [← Equiv.sum_comp finProdFinEquiv
            (fun idx : Fin (m * K) => ‖(φ_diff s).ofLp idx‖ ^ 2),
          Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        simp [φ_diff]
      rw [hsum1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsτ_ge : -τ_max ≤ s * τ k := by nlinarith [hs.1, hs.2, hτ_pos k, hτ_le k]
      have hsτ_le : s * τ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.2 (hτ_pos k).le
      have h_abs := abs_le.mp hh1
      have ht_mem : t + s * τ k ∈ Set.Icc (-τ_max) (t + 1) :=
        ⟨by linarith [ht0, hsτ_ge], by linarith [hsτ_le]⟩
      have hr_mem' : r + s * τ k ∈ Set.Icc (-τ_max) (t + 1) :=
        ⟨by linarith [hr, hsτ_ge], by dsimp only [h] at h_abs; linarith [h_abs.2, hsτ_le]⟩
      have hdx_t : dx (t + s * τ k) = g₀ (t + s * τ k) := by
        rw [← (hgs k).1]
        simp [g, Set.indicator_of_mem ht_mem]
      have hdx_r : dx (r + s * τ k) = g₀ (t + s * τ k + h) := by
        have hr_eq : r + s * τ k = t + s * τ k + h := by dsimp only [h]; ring
        rw [← hr_eq, ← (hgs k).2]
        simp [g, Set.indicator_of_mem hr_mem']
      rw [hdx_r, hdx_t, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Real.norm_eq_abs]
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, hnorm_sq,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  have hk_bound : ∀ k : Fin K,
      (∫⁻ s, ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure) ≤
      ENNReal.ofReal ((τ k)⁻¹ * η) := by
    intro k
    have heLp_lt := hδ₁_ball (by simpa [Real.dist_eq] using hh_δ₁)
    let ψk : ℝ → ℝ := fun s => τ k * s + t
    have hmap : Measure.map ψk volume = ENNReal.ofReal (τ k)⁻¹ • volume := by
      have hcomp : ψk = (fun y : ℝ => y + t) ∘ (fun s : ℝ => τ k * s) := by ext s; simp [ψk]
      rw [hcomp, ← Measure.map_map (measurable_add_const t) (measurable_const_mul (τ k)),
        Real.map_volume_mul_left (hτ_pos k).ne',
        Measure.map_smul, (measurePreserving_add_right volume t).map_eq,
        abs_inv, abs_of_pos (hτ_pos k)]
      exact (measurable_add_const t).aemeasurable
    have hle_vol :
        (∫⁻ s, ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure) ≤
        ∫⁻ s, ‖g₀ (ψk s + h) - g₀ (ψk s)‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [unitMeasure_def, unitIntervalNeg_def]
      refine (setLIntegral_le_lintegral (Set.Icc (-1 : ℝ) 0) _).trans_eq ?_
      refine lintegral_congr fun s => ?_
      dsimp only [ψk]; ring_nf
    have hcov : (∫⁻ s, ‖g₀ (ψk s + h) - g₀ (ψk s)‖ₑ ^ (2 : ℝ) ∂volume) =
        ENNReal.ofReal (τ k)⁻¹ * ∫⁻ u, ‖g₀ (u + h) - g₀ u‖ₑ ^ (2 : ℝ) ∂volume := by
      have hm_fn : Measurable (fun u : ℝ => ‖g₀ (u + h) - g₀ u‖ₑ ^ (2 : ℝ)) :=
        (((hg₀_meas.comp (measurable_add_const h)).sub hg₀_meas).eNorm).pow_const (2 : ℝ)
      rw [← lintegral_map hm_fn ((measurable_const_mul (τ k)).add_const t), hmap,
        lintegral_smul_measure, smul_eq_mul]
    have hg_sq : (∫⁻ u, ‖g₀ (u + h) - g₀ u‖ₑ ^ (2 : ℝ) ∂volume) =
        eLpNorm (fun u => g (u + h) - g u) 2 volume ^ (2 : ℝ) := by
      have hae_sub : (fun u => g (u + h) - g u) =ᵐ[volume] fun u => g₀ (u + h) - g₀ u :=
        ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hg₀_ae).sub
          hg₀_ae
      have haesm_sub : AEStronglyMeasurable (fun u => g₀ (u + h) - g₀ u) volume :=
        ((hg₀_meas.comp (measurable_add_const h)).sub hg₀_meas).aestronglyMeasurable
      rw [eLpNorm_congr_ae hae_sub,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm_sub]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul]
      norm_num
    have hbound_eta : eLpNorm (fun u => g (u + h) - g u) 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal η := by
      have h1 : eLpNorm (fun u => g (u + h) - g u) 2 volume ^ (2 : ℝ) ≤
          (ENNReal.ofReal η₀) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow heLp_lt.le (by norm_num)
      refine h1.trans_eq ?_
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hη₀_pos.le 2]
      have hsq_eta : η₀ ^ 2 = η := Real.sq_sqrt hη_pos.le
      rw [hsq_eta]
    refine hle_vol.trans (hcov ▸ hg_sq ▸ ?_)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hτ_pos k).le)]
    exact mul_le_mul_of_nonneg_left hbound_eta zero_le
  have hmeas_k : ∀ k : Fin K, Measurable (fun s : ℝ =>
      ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)) := fun k =>
    (((hg₀_meas.comp ((measurable_const.add (measurable_id.mul_const (τ k))).add_const h)).sub
      (hg₀_meas.comp (measurable_const.add (measurable_id.mul_const (τ k))))).eNorm).pow_const
      (2 : ℝ)
  have hlint_sum : (∫⁻ s, (∑ k : Fin K,
        ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)) ∂unitMeasure) =
      ∑ k : Fin K, ∫⁻ s, ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure := by
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hmeas_k a), ih]
  have hsum_enorm : ‖diffLp‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
    calc ‖diffLp‖ₑ ^ (2 : ℝ)
        = ∫⁻ s, ‖φ_diff s‖ₑ ^ (2 : ℝ) ∂unitMeasure := hnorm_enorm
      _ = ∫⁻ s, (∑ k : Fin K,
            ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ)) ∂unitMeasure :=
          lintegral_congr_ae hpt_ae
      _ = ∑ k : Fin K,
            ∫⁻ s, ‖g₀ (t + s * τ k + h) - g₀ (t + s * τ k)‖ₑ ^ (2 : ℝ) ∂unitMeasure := hlint_sum
      _ ≤ ∑ k : Fin K, ENNReal.ofReal ((τ k)⁻¹ * η) :=
          Finset.sum_le_sum fun k _ => hk_bound k
      _ = ENNReal.ofReal ((∑ k : Fin K, (τ k)⁻¹) * η) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
            mul_nonneg (inv_nonneg.mpr (hτ_pos k).le) hη_pos.le)]
          congr 1
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [η]
          rw [mul_div_assoc', div_le_iff₀ hτ_inv_pos]
          nlinarith [sq_nonneg (ε / 2)]
  have hsq_real : ‖diffLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hlhs : ‖diffLp‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖diffLp‖ ^ 2) := by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [hlhs] at hsum_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsum_enorm
  have hreal_le : ‖diffLp‖ ≤ ε / 2 :=
    (sq_le_sq₀ (norm_nonneg _) (half_pos hε).le).mp hsq_real
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hreal_le (half_lt_self hε)

public section

/-- Forward direction of the DDE–PIE equivalence (Lemma 3):
every solution $(x, y)$ of the multi-delay DDE (Equation (1)) with locally square-integrable
input $u \in L_{2,\mathrm{loc}}[0, \infty)$ lifts via
$\mathbf{x}(t) = (x(t), \tau_1 \dot{x}(t + \cdot\,\tau_1), \dots,
\tau_K \dot{x}(t + \cdot\,\tau_K))$ to a solution $(\mathbf{x}, y)$ of the PIE (Equation (5)).
-/
theorem dde_to_pie_sol {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_max : 0 ≤ τ_max)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (_hu : ∀ T_end : ℝ, 0 ≤ T_end → MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc 0 T_end)))
    (y : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hsol : IsDDESol A Aᵢ B C Cᵢ τ τ_max x₀ dx₀ x dx u y) :
    let x_pie := fun t =>
      if ht : 0 ≤ t then ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht else 0
    IsPIESol (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ) x_pie u y ∧
      (∀ t : ℝ, 0 ≤ t →
        ((x_pie t).ofLp.1 = x t ∧
          ∀ᵐ s ∂unitMeasure, ((x_pie t).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
            WithLp.toLp 2 fun idx : Fin (m * K) =>
              let rk := finProdFinEquiv.symm idx
              τ rk.2 * (dx (t + s * τ rk.2)).ofLp rk.1)) := by
  intro x_pie
  have hxt_eq : ∀ (t : ℝ) (ht : 0 ≤ t), x_pie t =
      ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht := by
    intro t ht; simp [x_pie, ht]
  have htop_eq : ∀ r : ℝ, 0 ≤ r →
      (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)).ofLp.1 = dx r := by
    intro r hr
    ext i
    have hsum_top : (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)).ofLp.1.ofLp i =
        (pieA A Aᵢ τ (x_pie r)).ofLp.1.ofLp i + (pieB K B (u r)).ofLp.1.ofLp i := rfl
    rw [hsum_top, hxt_eq r hr, pieA_def, pieB_def, ContinuousLinearMap.comp_apply,
      FourPIParams.toCLM_apply_fst, FourPIParams.toCLM_apply_fst,
      pieAParams_def, pieBParams_def]
    simp only [LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_apply, mkRL2_fst,
      ddeFundamentalState_fst, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
      MeasureTheory.integral_zero, Finset.sum_const_zero, add_zero, Polynomial.eval_C]
    have hQ1 := ddesol_top_Q1_sum A Aᵢ τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
      hsol.2.2.2.1 hr i
    rw [hQ1, hsol.2.2.2.2.1 r hr]
    have hB : (Matrix.toEuclideanLin B (u r)).ofLp i =
        ∑ j : Fin n_u, B i j * (u r).ofLp j := rfl
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply]
    rw [hB]
  have hbot_cont : ContinuousOn
      (fun r => (pieA A Aᵢ τ (x_pie r) + pieB K B (u r)).ofLp.2) (Set.Ici 0) :=
    ddesol_bot_continuousOn A Aᵢ B C Cᵢ τ τ_max hτ_max hτ_pos hτ_le x₀ dx₀ x dx u y hsol
  let g_pie : ℝ → RL2 m (m * K) := fun r => pieA A Aᵢ τ (x_pie r) + pieB K B (u r)
  have hg_mem : ∀ T_end : ℝ, 0 ≤ T_end →
      MemLp g_pie 2 (MeasureTheory.volume.restrict (Set.Icc 0 T_end)) := by
    intro T_end hTend
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 T_end)
    have : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have htop_mem : MemLp (fun r => (g_pie r).ofLp.1) 2 μ := by
      have hdx_sub : MemLp dx 2 μ :=
        (hsol.2.2.1 T_end hTend).mono_measure
          (Measure.restrict_mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hτ_max)) le_rfl)
      have hae : dx =ᵐ[μ] fun r => (g_pie r).ofLp.1 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact (htop_eq r hr.1).symm
      exact hdx_sub.ae_eq hae
    have hbot_cont_icc : ContinuousOn (fun r => (g_pie r).ofLp.2) (Set.Icc 0 T_end) :=
      hbot_cont.mono Set.Icc_subset_Ici_self
    have hbot_mem : MemLp (fun r => (g_pie r).ofLp.2) 2 μ := by
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hbot_cont_icc
      refine MemLp.of_bound (hbot_cont_icc.aestronglyMeasurable measurableSet_Icc) C₀ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hC₀ r hr
    have haesm : AEStronglyMeasurable g_pie μ :=
      (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m))
        (L2Vec (m * K))).comp_aestronglyMeasurable
        (htop_mem.aestronglyMeasurable.prodMk hbot_mem.aestronglyMeasurable)
    refine (htop_mem.norm.add hbot_mem.norm).mono' haesm (ae_of_all _ fun r => ?_)
    have hsq : ‖g_pie r‖ ^ 2 ≤ (‖(g_pie r).ofLp.1‖ + ‖(g_pie r).ofLp.2‖) ^ 2 := by
      rw [norm_rl2_sq]
      nlinarith [norm_nonneg (g_pie r).ofLp.1, norm_nonneg (g_pie r).ofLp.2]
    have hle : ‖g_pie r‖ ≤ ‖(g_pie r).ofLp.1‖ + ‖(g_pie r).ofLp.2‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact hle
  refine ⟨⟨hg_mem, ?_, ?_⟩, ?_⟩
  · intro a b ha hab
    have hb : 0 ≤ b := le_trans ha hab
    have hg_int : IntervalIntegrable g_pie volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact ((hg_mem b hb).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha))
          le_rfl)
    refine rl2_ext ?_ ?_
    · let fstCLM : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (L2Vec (m * K))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
            (L2Vec (m * K))).toContinuousLinearMap
      have hcomm := fstCLM.intervalIntegral_comp_comm hg_int
      change (∫ r in a..b, (g_pie r).ofLp.1) = (∫ r in a..b, g_pie r).ofLp.1 at hcomm
      have hcongr : (∫ r in a..b, (g_pie r).ofLp.1) = ∫ r in a..b, dx r := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hab] at hr
        exact htop_eq r (le_trans ha hr.1)
      have hftc_dx := hsol.2.2.2.1 a b (le_trans (neg_nonpos.mpr hτ_max) ha) hab
      have hTa : (pieT K m (x_pie a)).ofLp.1 = x a := by
        rw [hxt_eq a ha]
        exact (pieT_ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
          hsol.2.2.2.1 a ha).1
      have hTb : (pieT K m (x_pie b)).ofLp.1 = x b := by
        rw [hxt_eq b hb]
        exact (pieT_ddeFundamentalState τ τ_max hτ_pos hτ_le x dx hsol.2.2.1
          hsol.2.2.2.1 b hb).1
      rw [← hcomm, hcongr, hftc_dx, WithLp.ofLp_sub, Prod.fst_sub, hTb, hTa]
    · let sndCLM : RL2 m (m * K) →L[ℝ] L2Vec (m * K) :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (L2Vec (m * K))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
            (L2Vec (m * K))).toContinuousLinearMap
      have hcomm := sndCLM.intervalIntegral_comp_comm hg_int
      change (∫ r in a..b, (g_pie r).ofLp.2) = (∫ r in a..b, g_pie r).ofLp.2 at hcomm
      have hcont_T : ContinuousOn (fun r => (pieT K m (x_pie r)).ofLp.2) (Set.Icc a b) := by
        intro r hr
        exact (ddesol_bot_hasDerivWithinAt A Aᵢ B C Cᵢ τ τ_max hτ_max hτ_pos hτ_le
          x₀ dx₀ x dx u y hsol (le_trans ha hr.1)).continuousWithinAt.mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))
      have hderiv_right : ∀ r ∈ Set.Ioo a b,
          HasDerivWithinAt (fun q => (pieT K m (x_pie q)).ofLp.2) ((g_pie r).ofLp.2)
            (Set.Ioi r) r := by
        intro r hr
        have hr0 : 0 ≤ r := le_trans ha hr.1.le
        exact (ddesol_bot_hasDerivWithinAt A Aᵢ B C Cᵢ τ τ_max hτ_max hτ_pos hτ_le
          x₀ dx₀ x dx u y hsol hr0).mono (Set.Ioi_subset_Ici hr0)
      have hbot_int : IntervalIntegrable (fun r => (g_pie r).ofLp.2) volume a b :=
        (hbot_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr
          ha))).intervalIntegrable_of_Icc hab
      have hftc_bot := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        hab hcont_T hderiv_right hbot_int
      rw [← hcomm, hftc_bot]
      rfl
  · intro t ht
    ext i
    rw [hxt_eq t ht, pieC_def]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_symm_apply,
      FourPIParams.toCLM_apply_fst, pieCParams_def, Polynomial.eval_C,
      ddeFundamentalState_fst]
    rw [ddesol_top_Q1_sum C Cᵢ τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 hsol.2.2.2.1 ht i,
      hsol.2.2.2.2.2 t ht]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply]
  · intro t ht
    rw [hxt_eq t ht]
    exact ⟨rfl, ddeFundamentalState_snd_ae τ τ_max hτ_pos hτ_le x dx hsol.2.2.1 t ht⟩

end

end Papers.arxiv_2605_16631
