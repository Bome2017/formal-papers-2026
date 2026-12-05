module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.SveUniqueness
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.StochasticInterval

/-!
# Moment and Increment Regularity Bounds for Continuous SVEs

This module proves local `C^0([0, T]; L^p(Ω))` boundedness and `C^{α_T}([0, T]; L^p(Ω))`
increment regularity for every continuous stochastic Volterra process (`IsContinuousSVE`):
1. `IsContinuousSVE.eC0LpNorm_lt_top`: every `IsContinuousSVE` solution with `X₀ ∈ L^p(Ω)`
   (`p ≥ 2`), Lipschitz coefficients `b, σ`, and kernels satisfying `HasNonConvKernelDiagBounds`
   has `eC0LpNorm P X p T < ∞`, proved via stopping-time localization and `volterra_slab_bound`.
2. `IsContinuousSVE.holderLpNorm_lt_top`: every `IsContinuousSVE` solution under
   `HasNonConvKernelBounds` satisfies `eHolderLpNorm P X p (α T) T < ∞` and the explicit
   four-term `L^p(Ω)` increment bound in terms of `b̄_T, σ̄_T, η_T, B_p, T`.

## Main declarations

* `Papers.«arxiv-2609.17472».IsContinuousSVE.eC0LpNorm_lt_top`
* `Papers.«arxiv-2609.17472».IsContinuousSVE.holderLpNorm_lt_top`

## Source correspondence

Formalizes the increment and moment estimates from Proposition 3.3 (`\label{prop:X_ct_holder_Lp}`,
`\label{eq:SVE_increment_decomposition}`, `\label{eq:decompose_Yts_in_4}`) of Noé Corneille,
Kristin Kirchner, and Pietro Pezzoli Frigerio, *Convergence in Hölder norms for Markovian
approximations of stochastic Volterra equations* (`arXiv:2609.17472v1`), Subsection 3.1.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

private abbrev MatL2SB (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)

private def matToL2SB {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2SB m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j

private lemma continuous_matToL2SB {m d : ℕ} : Continuous (@matToL2SB m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))

private lemma continuous_l2ToMatSB {m d : ℕ} :
    Continuous (fun X : MatL2SB m d ↦ Matrix.of fun i j ↦ X i j) :=
  continuous_matrix fun i j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma eLpNorm_matToL2SB_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2SB (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2SB (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMatSB.comp_aestronglyMeasurable,
      continuous_matToL2SB.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm']; rfl

private lemma le_hittingAfter_Ici_sb {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {c : ℝ} {u : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s ↦ f s ω)) (hu : 0 < u)
    (hle : (u : WithTop ℝ≥0) ≤ hittingAfter f (Set.Ici c) 0 ω) : f u ω ≤ c := by
  let seq (n : ℕ) : ℝ≥0 := ((n + 1 : ℝ≥0) / (n + 2 : ℝ≥0)) * u
  have hlt (n : ℕ) : seq n < u := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show (n + 1 : ℝ≥0) / (n + 2 : ℝ≥0) < 1 by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (n + 1)) hu
  have htend : Tendsto seq atTop (𝓝 u) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (u : ℝ)) atTop
        (𝓝 ((1 - 0) * (u : ℝ))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (u : ℝ)
    simpa only [sub_zero, one_mul] using h1.congr fun n ↦ by
      simp only [seq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, NNReal.coe_ofNat]; field_simp; ring
  exact le_of_tendsto (hc.continuousAt.tendsto.comp htend) (.of_forall fun n ↦
    le_of_lt (not_le.mp (notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (hlt n)).trans_le hle)
      zero_le)))

private lemma volterra_slab_uniform_bound {T η_T α_T C₀ C₁ C₂ : ℝ} (hT : 0 < T) (hη : 0 < η_T)
    (hα : α_T ∈ Set.Ioc 0 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK₁m : Measurable (Function.uncurry K₁))
    (hK₂m : Measurable (Function.uncurry K₂))
    (hslice : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      MemLpSlicePair (K₁ t) (K₂ t) s t (η_T * (t - s) ^ α_T)) :
    ∃ M ≥ 0, ∀ (g : ℝ → ℝ) (B₀ : ℝ), (∀ u, 0 ≤ g u) → (∀ t ∈ Set.Icc 0 T, g t ≤ B₀) →
      (∀ t ∈ Set.Icc 0 T, g t ≤ C₀ + C₁ * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        C₂ * Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2)) →
      ∀ t ∈ Set.Icc 0 T, g t ≤ M := by
  obtain ⟨δ, hδ, hslab⟩ := volterra_slab_bound hT hη hα hC₁ hC₂ hK₁m hK₂m hslice
  let KT : ℝ := (C₁ + C₂) * (η_T * T ^ α_T)
  have hKT : 0 ≤ KT := by dsimp [KT]; positivity
  let W : ℝ := 2 * KT + 1
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  let a (k : ℕ) : ℝ := min T (k * δ)
  let m := ⌈T / δ⌉₊
  have ha_top : a m = T := min_eq_left ((div_le_iff₀ hδ).1 (Nat.le_ceil _))
  refine ⟨2 * C₀ * W ^ m, by positivity, fun g B₀ hg0 hg_bdd hg_ineq t ht ↦ ?_⟩
  have hind (k : ℕ) : ∀ r ∈ Set.Icc 0 (a k), g r ≤ 2 * C₀ * W ^ k := by
    induction k with
    | zero =>
      intro r hr
      have hr0 : r = 0 := le_antisymm (hr.2.trans (by simp [a, hT.le])) hr.1
      subst hr0
      have h0 : g 0 ≤ C₀ := by
        simpa only [Set.Ioo_self, setIntegral_empty, mul_zero, Real.sqrt_zero, add_zero] using
          hg_ineq 0 ⟨le_rfl, hT.le⟩
      linarith
    | succ k ih =>
      let I : Set ℝ := Set.Icc (a k) (a (k + 1))
      let M₁ : ℝ := 2 * C₀ * W ^ k
      have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
      have ha_le : a k ≤ a (k + 1) := min_le_min_left T
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ.le)
      let s₀ : ℝ := a k
      have hs₀0 : 0 ≤ s₀ := le_min hT.le (by positivity)
      have hs₀_gap : a (k + 1) - s₀ ≤ δ := by
        by_cases hkT : (k : ℝ) * δ ≤ T
        · have hk1 : a (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          dsimp [s₀, a]; rw [min_eq_right hkT]; push_cast at hk1; linarith
        · have hleT : T ≤ ((k + 1 : ℕ) : ℝ) * δ :=
            (le_of_not_ge hkT).trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_succ k) hδ.le)
          dsimp [s₀, a]; rw [min_eq_left (le_of_not_ge hkT), min_eq_left hleT, sub_self]
          exact hδ.le
      let M₂ : ℝ := sSup (g '' I)
      have hI_ne : (g '' I).Nonempty := ⟨g (a k), a k, ⟨le_rfl, ha_le⟩, rfl⟩
      have hI_bdd : BddAbove (g '' I) := ⟨B₀, by
        rintro _ ⟨r, hr, rfl⟩
        exact hg_bdd r ⟨hs₀0.trans hr.1, hr.2.trans (min_le_left _ _)⟩⟩
      have hM₂ : 0 ≤ M₂ := (hg0 (a k)).trans (le_csSup hI_bdd ⟨a k, ⟨le_rfl, ha_le⟩, rfl⟩)
      have hM₂_le_on (r : ℝ) (hr : r ∈ I) : g r ≤ C₀ + KT * M₁ + (1 / 2) * M₂ := by
        have hr0 : 0 ≤ r := hs₀0.trans hr.1
        have hrT : r ≤ T := hr.2.trans (min_le_left _ _)
        refine (hg_ineq r ⟨hr0, hrT⟩).trans ?_
        have hsl := hslab hs₀0 hr.1 hrT (by linarith [hr.2, hs₀_gap]) g hM₁ hM₂
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
            ⟨hg0 u, ih u ⟨hu.1.le, hu.2.le⟩⟩)
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
            ⟨hg0 u, le_csSup hI_bdd ⟨u, ⟨hu.1.le, hu.2.le.trans hr.2⟩, rfl⟩⟩)
        dsimp only [KT]; linarith
      have hM₂_eq : M₂ ≤ 2 * (C₀ + KT * M₁) := by
        have hsup : M₂ ≤ C₀ + KT * M₁ + (1 / 2) * M₂ := csSup_le hI_ne (by
          rintro _ ⟨r, hr, rfl⟩; exact hM₂_le_on r hr)
        linarith
      have hM₂_W : M₂ ≤ 2 * C₀ * W ^ (k + 1) := by
        have hW_pow : 1 ≤ W ^ k := one_le_pow₀ hW1
        have hC0_le : 2 * C₀ ≤ M₁ := by
          dsimp [M₁]; exact le_mul_of_one_le_right (by positivity) hW_pow
        have hstep : 2 * (C₀ + KT * M₁) ≤ (2 * KT + 1) * M₁ := by linarith
        exact hM₂_eq.trans (hstep.trans_eq (by dsimp [M₁, W]; rw [pow_succ']; ring))
      intro r hr
      rcases le_total r (a k) with hrk | hrk
      · exact (ih r ⟨hr.1, hrk⟩).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hW1 (Nat.le_succ k)) (by positivity))
      · exact (le_csSup hI_bdd ⟨r, ⟨hrk, hr.2⟩, rfl⟩).trans hM₂_W
  exact hind m t (ha_top.symm ▸ ht)

/-- Every `IsContinuousSVE` solution with `X₀ ∈ L^p(Ω)` (`p ≥ 2`), Lipschitz coefficients `b, σ`,
and kernels satisfying `HasNonConvKernelDiagBounds` is locally `C^0([0, T]; L^p(Ω))`-bounded. -/
theorem IsContinuousSVE.eC0LpNorm_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X)
    {T : ℝ} (hT : 0 < T) :
    eC0LpNorm P X p T < ⊤ := by
  classical
  have := hW.isProbabilityMeasure
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  rcases isContinuousSVE_iff.mp hX with ⟨_, _, _, _, _, hX_ad, hXc, hX_eq⟩
  have hX_sp := hX.isStronglyPredictable
  rcases hdiag.2.2 T hT with ⟨hη, hα, hslice⟩
  have hX_ct (ω : Ω) : Continuous (fun r ↦ ‖X r ω‖) := (hXc ω).norm
  have hX_na : Adapted ℱ (fun r ω ↦ ‖X r ω‖) := fun r ↦
    continuous_norm.measurable.comp (hX_ad r)
  let C₀ : ℝ := (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
    ‖b 0‖ * (η T * T ^ α T) + Real.sqrt (sveBdgConst p) * ‖σ 0‖ * (η T * T ^ α T)
  have hC₀ : 0 ≤ C₀ := by
    have : 0 ≤ η T * T ^ α T := mul_nonneg hη.le (Real.rpow_nonneg hT.le _)
    dsimp [C₀]; positivity
  obtain ⟨M, hM, hM_unif⟩ := volterra_slab_uniform_bound hT hη hα hC₀ hLip.pos.le
    (mul_nonneg hLip.pos.le (Real.sqrt_nonneg _)) hdiag.1.1 hdiag.2.1.1 hslice
  have hWK_unif (K : ℕ) (r : ℝ≥0) (hr : (r : ℝ) ≤ T) :
      let τ := hittingAfter (fun r ω' ↦ ‖X r ω'‖) (Set.Ici ((K : ℝ) + 1)) 0
      let WK : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
        fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then X u ω else 0
      eLpNorm (WK r) (ENNReal.ofReal p) P ≤ ENNReal.ofReal M := by
    let τ := hittingAfter (fun r ω' ↦ ‖X r ω'‖) (Set.Ici ((K : ℝ) + 1)) 0
    have hτ : IsStoppingTime ℱ τ :=
      hX_na.isStoppingTime_hittingAfter_of_isClosed hX_ct isClosed_Ici 0
    let WK (u : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
      if (u : WithTop ℝ≥0) ≤ τ ω then X u ω else 0
    have hWK_sp : IsStronglyPredictable ℱ WK :=
      MeasureTheory.IsStronglyPredictable.ite_le hX_sp hτ
    have hWK0 : ∀ᵐ ω ∂P, ‖WK 0 ω‖ ≤ ‖X₀ ω‖ := by
      filter_upwards [hX_eq 0,
        localVolterraStochIntegral_zero_ae_eq hW hWc K₂ (fun u ω' ↦ σ (X u ω'))] with ω hx hs
      dsimp only [Pi.zero_apply] at hs
      have hx0 : X 0 ω = X₀ ω := by rw [hx, sveDriftIntegral_zero, hs, add_zero, add_zero]
      dsimp only [WK]; split_ifs
      · rw [hx0]
      · rw [norm_zero]; exact norm_nonneg _
    have hWK_bd' (u : ℝ≥0) (ω : Ω) (hu0 : 0 < u) : ‖WK u ω‖ ≤ (K : ℝ) + 1 := by
      dsimp only [WK]; split_ifs with hle
      · exact le_hittingAfter_Ici_sb (hX_ct ω) hu0 hle
      · rw [norm_zero]; positivity
    have hWKu_mem (u : ℝ≥0) : MemLp (WK u) (ENNReal.ofReal p) P := by
      by_cases hu0 : 0 < u
      · exact memLp_iff.2 (((eLpNorm_le_of_ae_bound
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive u)
          (.of_forall fun ω ↦ hWK_bd' u ω hu0)).trans_eq (by
            rw [measure_univ, ENNReal.one_rpow, one_mul])).trans_lt ENNReal.ofReal_lt_top)
      · obtain rfl : u = 0 := not_lt.1 hu0 |> le_zero_iff.1
        exact hX₀_lp.mono
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive 0) hWK0
    have hWK0_le : (eLpNorm (WK 0) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm X₀ (ENNReal.ofReal p) P).toReal := by
      have he : eLpNorm (WK 0) (ENNReal.ofReal p) P ≤
          eLpNorm (fun ω ↦ ‖X₀ ω‖) (ENNReal.ofReal p) P :=
        eLpNorm_mono_ae_real
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive 0) hWK0
      rw [eLpNorm_norm _ hX₀_lp.aestronglyMeasurable] at he
      exact ENNReal.toReal_mono hX₀_lp.eLpNorm_ne_top he
    let B₀ : ℝ := max ((K : ℝ) + 1) (eLpNorm X₀ (ENNReal.ofReal p) P).toReal
    let g (t : ℝ) : ℝ := (eLpNorm (WK t.toNNReal) (ENNReal.ofReal p) P).toReal
    have hg_bd (t : ℝ) (_ : t ∈ Set.Icc 0 T) : g t ≤ B₀ := by
      by_cases ht0 : 0 < t.toNNReal
      · have he : eLpNorm (WK t.toNNReal) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((K : ℝ) + 1) :=
          (eLpNorm_le_of_ae_bound
            (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive _)
            (.of_forall fun ω ↦ hWK_bd' t.toNNReal ω ht0)).trans (by simp)
        exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
          (ENNReal.toReal_ofReal (by positivity))).trans (le_max_left _ _)
      · obtain ht0' : t.toNNReal = 0 := not_lt.1 ht0 |> le_zero_iff.1
        dsimp [g]; rw [ht0']; exact hWK0_le.trans (le_max_right _ _)
    have hg_ineq (t : ℝ) (ht : t ∈ Set.Icc 0 T) : g t ≤
        C₀ + L * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        (L * Real.sqrt (sveBdgConst p)) *
          Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · dsimp [g]; rw [Real.toNNReal_zero]
        have he : C₀ + L * (∫ u in Set.Ioo (0 : ℝ) 0, |K₁ 0 u| * g u) +
            L * Real.sqrt (sveBdgConst p) *
              Real.sqrt (∫ u in Set.Ioo (0 : ℝ) 0, |K₂ 0 u| ^ 2 * g u ^ 2) = C₀ := by
          simp
        rw [he]; exact hWK0_le.trans (by
          dsimp [C₀]; linarith [mul_nonneg (norm_nonneg (b 0)) (mul_nonneg hη.le
            (Real.rpow_nonneg hT.le (α T))),
            mul_nonneg (mul_nonneg (Real.sqrt_nonneg (sveBdgConst p)) (norm_nonneg (σ 0)))
              (mul_nonneg hη.le (Real.rpow_nonneg hT.le (α T)))])
      let s : ℝ≥0 := t.toNNReal
      have hs_coe : (s : ℝ) = t := Real.coe_toNNReal t ht.1
      have hsT : (s : ℝ) ≤ T := hs_coe ▸ ht.2
      have hK₁s : MemLp (K₁ (s : ℝ)) 1 (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
        (hslice 0 s le_rfl s.coe_nonneg hsT).1.1
      have hK₂s : MemLp (K₂ (s : ℝ)) 2 (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
        (hslice 0 s le_rfl s.coe_nonneg hsT).2.1
      let Db (u : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
        if (u : WithTop ℝ≥0) ≤ τ ω then b (X u ω) else 0
      have hDb_sp : IsStronglyPredictable ℱ Db :=
        MeasureTheory.IsStronglyPredictable.ite_le
          (hLip.continuous_drift.comp_stronglyMeasurable hX_sp) hτ
      have hDb_le (u : ℝ≥0) (ω : Ω) : ‖Db u ω‖ ≤ ‖b 0‖ + L * ‖WK u ω‖ := by
        dsimp only [Db, WK]; split_ifs
        · exact hLip.norm_drift_le _
        · rw [norm_zero, mul_zero, add_zero]; exact norm_nonneg _
      have hDb_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Db u) (ENNReal.ofReal p) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
        refine (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦
          ?_)).trans_lt (ENNReal.ofReal_lt_top (r := ‖b 0‖ + L * B₀))
        have he : eLpNorm (Db u) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (‖b 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal) := by
          have hc : eLpNorm (fun _ : Ω ↦ ‖b 0‖) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ‖b 0‖ := by
            rw [eLpNorm_const' ‖b 0‖ (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
              measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (norm_nonneg _)]
          have hl : eLpNorm (fun ω ↦ L * ‖WK u ω‖) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal L * eLpNorm (WK u) (ENNReal.ofReal p) P := by
            change eLpNorm (L • fun ω ↦ ‖WK u ω‖) _ _ ≤ _
            exact (eLpNorm_const_smul_le' (c := L)).trans_eq (by
              rw [Real.eNorm_eq_ofReal hLip.pos.le]
              exact congrArg _ (eLpNorm_norm _
                (aestronglyMeasurable_eval_of_isStronglyProgressive
                  hWK_sp.isStronglyProgressive u)))
          refine (eLpNorm_mono_ae_real (g := (fun _ : Ω ↦ ‖b 0‖) + fun ω ↦ L * ‖WK u ω‖)
            (aestronglyMeasurable_eval_of_isStronglyProgressive hDb_sp.isStronglyProgressive u)
            (.of_forall fun ω ↦ hDb_le u ω)).trans ((eLpNorm_add_le
              (ENNReal.one_le_ofReal.2 hp1)).trans ((add_le_add hc hl).trans_eq (by
              rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg),
                ENNReal.ofReal_mul hLip.pos.le,
                ENNReal.ofReal_toReal (hWKu_mem u).eLpNorm_ne_top])))
        refine he.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ?_ hLip.pos.le)))
        by_cases hu0 : 0 < u
        · have heu : eLpNorm (WK u) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((K : ℝ) + 1) :=
            (eLpNorm_le_of_ae_bound
              (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive u)
              (.of_forall fun ω ↦ hWK_bd' u ω hu0)).trans_eq (by
                rw [measure_univ, ENNReal.one_rpow, one_mul])
          exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top heu).trans_eq
            (ENNReal.toReal_ofReal (by positivity))).trans (le_max_left _ _)
        · obtain rfl : u = 0 := not_lt.1 hu0 |> le_zero_iff.1
          exact hWK0_le.trans (le_max_right _ _)
      let zeroMat : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ := fun _ _ ↦ 0
      have hσX_sp : IsStronglyPredictable ℱ (fun u ω ↦ σ (X u ω)) :=
        hLip.continuous_diffusion.comp_stronglyMeasurable hX_sp
      have h0_sp : IsStronglyPredictable ℱ zeroMat := stronglyMeasurable_const
      have hloc_res := localVolterra_ite_le_sub_eq hW hWc hdiag.2.1.1 hK₂s hτ
        hσX_sp (fun ω ↦ hLip.continuous_diffusion.comp (hXc ω))
        h0_sp (fun _ ↦ continuous_const)
        (M := ‖σ 0‖ + L * ((K : ℝ) + 1))
        (add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le (by positivity)))
        fun u ω hu0 hle ↦ by
          rw [sub_zero]
          exact (hLip.norm_diffusion_le _).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (le_hittingAfter_Ici_sb (hX_ct ω) hu0 hle)
              hLip.pos.le))
      let Δσ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ := fun u ω ↦
        if (u : WithTop ℝ≥0) ≤ τ ω then σ (X u ω) - 0 else 0
      rcases hloc_res with ⟨hΔσ_sp, _, hloc_diff⟩
      have hΔσ_le_wk (u : ℝ≥0) (ω : Ω) : ‖Δσ u ω‖ ≤ ‖σ 0‖ + L * ‖WK u ω‖ := by
        dsimp only [Δσ, WK]; split_ifs
        · rw [sub_zero]; exact hLip.norm_diffusion_le _
        · rw [norm_zero]; exact add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le (norm_nonneg _))
      have hΔσ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Δσ u) (ENNReal.ofReal p) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
        refine (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦
          ?_)).trans_lt (ENNReal.ofReal_lt_top (r := ‖σ 0‖ + L * B₀))
        have hB₀_nn : 0 ≤ B₀ := le_trans (by positivity) (le_max_left _ _)
        have h_pos_wk : 0 ≤ ‖σ 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal :=
          add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg)
        have he : eLpNorm (Δσ u) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (‖σ 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal) := by
          have hc : eLpNorm (fun _ : Ω ↦ ‖σ 0‖) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ‖σ 0‖ := by
            rw [eLpNorm_const' ‖σ 0‖ (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
              measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (norm_nonneg _)]
          have hl : eLpNorm (fun ω ↦ L * ‖WK u ω‖) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal L * eLpNorm (WK u) (ENNReal.ofReal p) P := by
            change eLpNorm (L • fun ω ↦ ‖WK u ω‖) _ _ ≤ _
            exact (eLpNorm_const_smul_le' (c := L)).trans_eq (by
              rw [Real.eNorm_eq_ofReal hLip.pos.le]
              exact congrArg _ (eLpNorm_norm _
                (aestronglyMeasurable_eval_of_isStronglyProgressive
                  hWK_sp.isStronglyProgressive u)))
          rw [← eLpNorm_matToL2SB_comp]
          refine (eLpNorm_mono_ae_real (g := (fun _ : Ω ↦ ‖σ 0‖) + fun ω ↦ L * ‖WK u ω‖)
            (continuous_matToL2SB.comp_aestronglyMeasurable
              (aestronglyMeasurable_eval_of_isStronglyProgressive hΔσ_sp.isStronglyProgressive u))
            (.of_forall fun ω ↦ hΔσ_le_wk u ω)).trans ((eLpNorm_add_le
              (ENNReal.one_le_ofReal.2 hp1)).trans ((add_le_add hc hl).trans_eq (by
              rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg),
                ENNReal.ofReal_mul hLip.pos.le,
                ENNReal.ofReal_toReal (hWKu_mem u).eLpNorm_ne_top])))
        refine he.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ?_ hLip.pos.le)))
        by_cases hu0 : 0 < u
        · have heu : eLpNorm (WK u) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((K : ℝ) + 1) :=
            (eLpNorm_le_of_ae_bound
              (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive u)
              (.of_forall fun ω ↦ hWK_bd' u ω hu0)).trans_eq (by
                rw [measure_univ, ENNReal.one_rpow, one_mul])
          exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top heu).trans_eq
            (ENNReal.toReal_ofReal (by positivity))).trans (le_max_left _ _)
        · obtain rfl : u = 0 := not_lt.1 hu0 |> le_zero_iff.1
          exact hWK0_le.trans (le_max_right _ _)
      rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := Db)
        le_rfl s.coe_nonneg hsT hp1 hdiag.1.1.of_uncurry_left hK₁s
        hDb_sp.isStronglyProgressive hDb_ess with ⟨_, hDb_mem, hDb_bd⟩
      rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl s.coe_nonneg hsT hp
        hdiag.2.1.1.of_uncurry_left hK₂s hΔσ_sp.isStronglyProgressive hΔσ_ess
        with ⟨_, hΔσ_mem, hΔσ_bd_sl⟩
      have hloc_zero : localVolterraStochIntegral hW K₂ zeroMat s =ᵐ[P] 0 := by
        have h0_prog : IsStronglyProgressive ℱ zeroMat := h0_sp.isStronglyProgressive
        have h0_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (zeroMat u) (ENNReal.ofReal p) P)
            (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
          have hz : ∀ u, eLpNorm (zeroMat u) (ENNReal.ofReal p) P = 0 := fun u ↦ by
            rw [← eLpNorm_matToL2SB_comp]
            simpa only [show (fun ω : Ω ↦ matToL2SB (zeroMat u ω)) = 0 from by
              ext ω i j; simp [zeroMat, matToL2SB]] using eLpNorm_zero
          simp_rw [hz]
          exact (essSup_le_of_ae_le 0 (.of_forall fun _ ↦ le_rfl)).trans_lt
            (WithTop.coe_lt_top 0)
        obtain ⟨h0_int, h0_mem, h0_bd⟩ := norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl
          s.coe_nonneg hsT hp hdiag.2.1.1.of_uncurry_left hK₂s h0_prog h0_ess
        refine (localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc h0_int).trans ?_
        have hz : ∀ u, (eLpNorm (zeroMat u) (ENNReal.ofReal p) P).toReal = 0 := fun u ↦ by
          rw [← eLpNorm_matToL2SB_comp]
          have hez : eLpNorm (fun ω : Ω ↦ matToL2SB (zeroMat u ω)) (ENNReal.ofReal p) P = 0 := by
            simpa only [show (fun ω : Ω ↦ matToL2SB (zeroMat u ω)) = 0 from by
              ext ω i j; simp [zeroMat, matToL2SB]] using eLpNorm_zero
          rw [hez, ENNReal.toReal_zero]
        simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          integral_zero, Real.sqrt_zero] at h0_bd
        have h0_real : (eLpNorm (volterraStochIntegralOn hW K₂ zeroMat 0 (s : ℝ))
            (ENNReal.ofReal p) P).toReal = 0 :=
          le_antisymm h0_bd ENNReal.toReal_nonneg
        have h0_en : eLpNorm (volterraStochIntegralOn hW K₂ zeroMat 0 (s : ℝ))
            (ENNReal.ofReal p) P = 0 := by
          rw [← ENNReal.ofReal_toReal h0_mem.eLpNorm_ne_top, h0_real, ENNReal.ofReal_zero]
        simpa [volterraStochIntegral_def] using
          (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 h0_en
      let U (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
        X₀ ω + (∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω) +
          volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ) ω
      have hWK_norm_le : ∀ᵐ ω ∂P, ‖WK s ω‖ ≤ ‖U ω‖ := by
        filter_upwards [hX_eq s, hloc_diff, hloc_zero] with ω hx hloc h0
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
        · have hdrift_eq : sveDriftIntegral K₁ b X s ω =
              ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω := by
            rw [sveDriftIntegral_apply]
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            have hut : (u.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
              (WithTop.coe_le_coe.2 ((Real.toNNReal_le_toNNReal hu.2.le).trans_eq
                (Real.toNNReal_coe))).trans hle
            dsimp only [Db]; rw [ite_eq_left hut]
          have hstoch_eq : localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω =
              volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ) ω := by
            have hs0 : localVolterraStochIntegral hW K₂ zeroMat s ω = 0 := h0
            have hl := hloc hle
            rw [hs0, sub_zero] at hl
            exact hl
          have heq : WK s ω = U ω := by
            dsimp only [WK, U]; rw [ite_eq_left hle, hx, hdrift_eq, hstoch_eq]
          rw [heq]
        · dsimp only [WK]; rw [ite_eq_right hle, norm_zero]; exact norm_nonneg _
      have hU_mem : MemLp U (ENNReal.ofReal p) P := (hX₀_lp.add hDb_mem).add hΔσ_mem
      have hWK_le_U : (eLpNorm (WK s) (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm U (ENNReal.ofReal p) P).toReal :=
        ENNReal.toReal_mono hU_mem.eLpNorm_ne_top (eLpNorm_mono_ae
          (aestronglyMeasurable_eval_of_isStronglyProgressive hWK_sp.isStronglyProgressive s)
          hWK_norm_le)
      have hU_tri : (eLpNorm U (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
          (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
            (ENNReal.ofReal p) P).toReal +
          (eLpNorm (volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ))
            (ENNReal.ofReal p) P).toReal := by
        have h12 := hX₀_lp.add hDb_mem
        have ha : (eLpNorm U (ENNReal.ofReal p) P).toReal ≤
            (eLpNorm (X₀ + fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
              (ENNReal.ofReal p) P).toReal +
            (eLpNorm (volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ))
              (ENNReal.ofReal p) P).toReal := by
          rw [← ENNReal.toReal_add h12.eLpNorm_ne_top hΔσ_mem.eLpNorm_ne_top]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12.eLpNorm_ne_top,
            hΔσ_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
        have hb : (eLpNorm (X₀ + fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
              (ENNReal.ofReal p) P).toReal ≤
            (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
            (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
              (ENNReal.ofReal p) P).toReal := by
          rw [← ENNReal.toReal_add hX₀_lp.eLpNorm_ne_top hDb_mem.eLpNorm_ne_top]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX₀_lp.eLpNorm_ne_top,
            hDb_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
        linarith
      have hDb_lp_le (u : ℝ≥0) : (eLpNorm (Db u) (ENNReal.ofReal p) P).toReal ≤
          ‖b 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal := by
        have hc : eLpNorm (fun _ : Ω ↦ ‖b 0‖) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ‖b 0‖ := by
          rw [eLpNorm_const' ‖b 0‖ (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
            measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (norm_nonneg _)]
        have hl : eLpNorm (fun ω ↦ L * ‖WK u ω‖) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal L * eLpNorm (WK u) (ENNReal.ofReal p) P := by
          change eLpNorm (L • fun ω ↦ ‖WK u ω‖) _ _ ≤ _
          exact (eLpNorm_const_smul_le' (c := L)).trans_eq (by
            rw [Real.eNorm_eq_ofReal hLip.pos.le]
            exact congrArg _ (eLpNorm_norm _
              (aestronglyMeasurable_eval_of_isStronglyProgressive
                hWK_sp.isStronglyProgressive u)))
        have hnn_b : 0 ≤ ‖b 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal :=
          add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg)
        have he : eLpNorm (Db u) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (‖b 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal) :=
          (eLpNorm_mono_ae_real (g := (fun _ : Ω ↦ ‖b 0‖) + fun ω ↦ L * ‖WK u ω‖)
            (aestronglyMeasurable_eval_of_isStronglyProgressive hDb_sp.isStronglyProgressive u)
            (.of_forall fun ω ↦ hDb_le u ω)).trans ((eLpNorm_add_le
              (ENNReal.one_le_ofReal.2 hp1)).trans ((add_le_add hc hl).trans_eq (by
              rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg),
                ENNReal.ofReal_mul hLip.pos.le,
                ENNReal.ofReal_toReal (hWKu_mem u).eLpNorm_ne_top])))
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hnn_b)
      have hΔσ_lp_le (u : ℝ≥0) : (eLpNorm (Δσ u) (ENNReal.ofReal p) P).toReal ≤
          ‖σ 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal := by
        have hc : eLpNorm (fun _ : Ω ↦ ‖σ 0‖) (ENNReal.ofReal p) P ≤ ENNReal.ofReal ‖σ 0‖ := by
          rw [eLpNorm_const' ‖σ 0‖ (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
            measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (norm_nonneg _)]
        have hl : eLpNorm (fun ω ↦ L * ‖WK u ω‖) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal L * eLpNorm (WK u) (ENNReal.ofReal p) P := by
          change eLpNorm (L • fun ω ↦ ‖WK u ω‖) _ _ ≤ _
          exact (eLpNorm_const_smul_le' (c := L)).trans_eq (by
            rw [Real.eNorm_eq_ofReal hLip.pos.le]
            exact congrArg _ (eLpNorm_norm _
              (aestronglyMeasurable_eval_of_isStronglyProgressive
                hWK_sp.isStronglyProgressive u)))
        have hnn_s : 0 ≤ ‖σ 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal :=
          add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg)
        have he : eLpNorm (Δσ u) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (‖σ 0‖ + L * (eLpNorm (WK u) (ENNReal.ofReal p) P).toReal) := by
          rw [← eLpNorm_matToL2SB_comp]
          exact (eLpNorm_mono_ae_real (g := (fun _ : Ω ↦ ‖σ 0‖) + fun ω ↦ L * ‖WK u ω‖)
            (continuous_matToL2SB.comp_aestronglyMeasurable
              (aestronglyMeasurable_eval_of_isStronglyProgressive hΔσ_sp.isStronglyProgressive u))
            (.of_forall fun ω ↦ hΔσ_le_wk u ω)).trans ((eLpNorm_add_le
              (ENNReal.one_le_ofReal.2 hp1)).trans ((add_le_add hc hl).trans_eq (by
              rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hLip.pos.le ENNReal.toReal_nonneg),
                ENNReal.ofReal_mul hLip.pos.le,
                ENNReal.ofReal_toReal (hWKu_mem u).eLpNorm_ne_top])))
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hnn_s)
      have hgm : Measurable g := ((measurable_eLpNorm_of_isStronglyProgressive
        hWK_sp.isStronglyProgressive _).comp measurable_real_toNNReal).ennreal_toReal
      have hK1_int : IntegrableOn (fun u ↦ |K₁ (s : ℝ) u|) (Set.Ioo 0 (s : ℝ)) volume :=
        (memLp_one_iff_integrable.1 hK₁s).norm
      have hK1_eq : ∫ u in Set.Ioo 0 (s : ℝ), |K₁ (s : ℝ) u| =
          (eLpNorm (K₁ (s : ℝ)) 1 (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hK₁s.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
            hK1_int.aestronglyMeasurable]
        congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
      have hK1_le : ∫ u in Set.Ioo 0 (s : ℝ), |K₁ (s : ℝ) u| ≤ η T * T ^ α T := by
        rw [hK1_eq]
        exact (hslice 0 s le_rfl s.coe_nonneg hsT).1.2.trans (mul_le_mul_of_nonneg_left
          (by rw [sub_zero]; exact Real.rpow_le_rpow s.coe_nonneg hsT hα.1.le) hη.le)
      have hK2_sq_int : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2) (Set.Ioo 0 (s : ℝ)) volume := by
        simp_rw [sq_abs]; exact hK₂s.integrable_sq
      have hK2_eq : ∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 =
          (eLpNorm (K₂ (s : ℝ)) 2 (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal ^ 2 := by
        have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hK₂s.aestronglyMeasurable
        rw [ENNReal.toReal_ofNat] at hle
        rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hK2_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
        congr 2; ext u
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two]
      have hK2_le : Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2) ≤ η T * T ^ α T := by
        rw [hK2_eq, Real.sqrt_sq ENNReal.toReal_nonneg]
        exact (hslice 0 s le_rfl s.coe_nonneg hsT).2.2.trans (mul_le_mul_of_nonneg_left
          (by rw [sub_zero]; exact Real.rpow_le_rpow s.coe_nonneg hsT hα.1.le) hη.le)
      have hg_int1 : IntegrableOn (fun u ↦ |K₁ (s : ℝ) u| * g u) (Set.Ioo 0 (s : ℝ)) volume :=
        (hK1_int.mul_const B₀).mono'
          (hK1_int.aestronglyMeasurable.mul hgm.aestronglyMeasurable.restrict)
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
            exact mul_le_mul_of_nonneg_left (hg_bd u ⟨hu.1.le, hu.2.le.trans hsT⟩) (abs_nonneg _))
      have hg_int2 : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2 * g u ^ 2)
          (Set.Ioo 0 (s : ℝ)) volume :=
        (hK2_sq_int.mul_const (B₀ ^ 2)).mono'
          (hK2_sq_int.aestronglyMeasurable.mul (hgm.pow_const 2).aestronglyMeasurable.restrict)
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ENNReal.toReal_nonneg (hg_bd u ⟨hu.1.le, hu.2.le.trans hsT⟩) 2)
              (sq_nonneg _))
      have hI1 : (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), K₁ (s : ℝ) u • Db u.toNNReal ω)
          (ENNReal.ofReal p) P).toReal ≤
          ‖b 0‖ * (η T * T ^ α T) + L * ∫ u in Set.Ioo 0 (s : ℝ), |K₁ (s : ℝ) u| * g u := by
        refine hDb_bd.trans ?_
        have hL_int1 : IntegrableOn (fun u ↦ |K₁ (s : ℝ) u| * (L * g u))
            (Set.Ioo 0 (s : ℝ)) volume :=
          (hg_int1.const_mul L).congr (.of_forall fun u ↦ by ring)
        have hsum_int : IntegrableOn (fun u ↦ |K₁ (s : ℝ) u| * ‖b 0‖ + |K₁ (s : ℝ) u| * (L * g u))
            (Set.Ioo 0 (s : ℝ)) volume := (hK1_int.mul_const ‖b 0‖).add hL_int1
        have hDb_int : IntegrableOn
            (fun u ↦ |K₁ (s : ℝ) u| * (eLpNorm (Db u.toNNReal) (ENNReal.ofReal p) P).toReal)
            (Set.Ioo 0 (s : ℝ)) volume :=
          hsum_int.mono' (hK1_int.aestronglyMeasurable.mul
            (((measurable_eLpNorm_of_isStronglyProgressive hDb_sp.isStronglyProgressive _).comp
              measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
            ((ae_restrict_mem measurableSet_Ioo).mono fun u _ ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_left (hDb_lp_le u.toNNReal) (abs_nonneg _)).trans_eq
                (by ring))
        refine (setIntegral_mono_on hDb_int hsum_int measurableSet_Ioo fun u _ ↦
          (mul_le_mul_of_nonneg_left (hDb_lp_le u.toNNReal) (abs_nonneg _)).trans_eq
            (by ring)).trans ?_
        rw [integral_add (hK1_int.mul_const ‖b 0‖) hL_int1, integral_mul_const,
          show (∫ u in Set.Ioo 0 (s : ℝ), |K₁ (s : ℝ) u| * (L * g u)) =
            L * ∫ u in Set.Ioo 0 (s : ℝ), |K₁ (s : ℝ) u| * g u by
            rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              ring]
        exact add_le_add (mul_le_mul_of_nonneg_right hK1_le (norm_nonneg _) |>.trans_eq (by ring))
          le_rfl
      have hI2 : (eLpNorm (volterraStochIntegralOn hW K₂ Δσ 0 (s : ℝ))
          (ENNReal.ofReal p) P).toReal ≤
          Real.sqrt (sveBdgConst p) * ‖σ 0‖ * (η T * T ^ α T) +
          (L * Real.sqrt (sveBdgConst p)) *
            Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 * g u ^ 2) := by
        refine hΔσ_bd_sl.trans ?_
        have hmΔ := measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P)
          hΔσ_sp.isStronglyProgressive (ENNReal.ofReal p)
        have hsub_int : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2 * ‖σ 0‖ ^ 2)
            (Set.Ioo 0 (s : ℝ)) volume := hK2_sq_int.mul_const (‖σ 0‖ ^ 2)
        have hsub_int2 : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2 * (L * g u) ^ 2)
            (Set.Ioo 0 (s : ℝ)) volume :=
          (hg_int2.const_mul (L ^ 2)).congr (.of_forall fun u ↦ by ring)
        have hsum_int : IntegrableOn
            (fun u ↦ 2 * (|K₂ (s : ℝ) u| ^ 2 * ‖σ 0‖ ^ 2) +
              2 * (|K₂ (s : ℝ) u| ^ 2 * (L * g u) ^ 2)) (Set.Ioo 0 (s : ℝ)) volume :=
          (hsub_int.const_mul 2).add (hsub_int2.const_mul 2)
        have hsqrt_mink : Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ),
            |K₂ (s : ℝ) u| ^ 2 * (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) ≤
            ‖σ 0‖ * Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2) +
            L * Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 * g u ^ 2) := by
          have hA : IntegrableOn (fun u ↦ |K₂ (s : ℝ) u| ^ 2 *
              (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
              (Set.Ioo 0 (s : ℝ)) volume :=
            hsum_int.mono' (hK2_sq_int.aestronglyMeasurable.mul
              (((hmΔ.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
                ).aestronglyMeasurable.restrict))
              ((ae_restrict_mem measurableSet_Ioo).mono fun u _ ↦ by
                rw [Real.norm_of_nonneg (by positivity)]
                have hpt := pow_le_pow_left₀ ENNReal.toReal_nonneg (hΔσ_lp_le u.toNNReal) 2
                have h2ab : (‖σ 0‖ + L * g u) ^ 2 ≤ 2 * ‖σ 0‖ ^ 2 + 2 * (L * g u) ^ 2 := by
                  nlinarith [sq_nonneg (‖σ 0‖ - L * g u)]
                exact (mul_le_mul_of_nonneg_left (hpt.trans h2ab) (sq_nonneg _)).trans_eq
                  (by dsimp [g]; ring))
          have hK2_aem : AEStronglyMeasurable (fun u ↦ |K₂ (s : ℝ) u|)
              (volume.restrict (Set.Ioo 0 (s : ℝ))) := hK₂s.aestronglyMeasurable.norm
          have hp2 : eLpNorm (fun u ↦ |K₂ (s : ℝ) u| *
              (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal) 2
              (volume.restrict (Set.Ioo 0 (s : ℝ))) ≤
              eLpNorm (fun u ↦ |K₂ (s : ℝ) u| * ‖σ 0‖) 2 (volume.restrict (Set.Ioo 0 (s : ℝ))) +
              eLpNorm (fun u ↦ |K₂ (s : ℝ) u| * (L * g u)) 2
                (volume.restrict (Set.Ioo 0 (s : ℝ))) := by
            refine (eLpNorm_mono_ae_real (g := (fun u ↦ |K₂ (s : ℝ) u| * ‖σ 0‖) +
                fun u ↦ |K₂ (s : ℝ) u| * (L * g u)) ?_ (.of_forall fun u ↦ ?_)).trans
                (eLpNorm_add_le one_le_two)
            · exact hK2_aem.mul
                (((hmΔ.comp measurable_real_toNNReal).ennreal_toReal).aestronglyMeasurable.restrict)
            · rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_left (hΔσ_lp_le u.toNNReal) (abs_nonneg _)).trans_eq
                (by dsimp [g]; ring)
          have hsq_eq {F : ℝ → ℝ}
              (hFm : AEStronglyMeasurable F (volume.restrict (Set.Ioo 0 (s : ℝ))))
              (hFi : IntegrableOn (fun u ↦ F u ^ 2) (Set.Ioo 0 (s : ℝ)) volume) :
              (eLpNorm F 2 (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal =
                Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), F u ^ 2) := by
            have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hFm
            rw [ENNReal.toReal_ofNat] at h
            rw [h, ← ENNReal.toReal_rpow (x := ∫⁻ a in Set.Ioo 0 (s : ℝ), ‖F a‖ₑ ^ (2 : ℝ)),
              ← Real.sqrt_eq_rpow]
            congr 1
            rw [← ENNReal.toReal_ofReal
                (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
              ofReal_integral_eq_lintegral_ofReal hFi (.of_forall fun _ ↦ sq_nonneg _)]
            congr 2; ext u
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
              Real.rpow_two, sq_abs]
          have hB_m : AEStronglyMeasurable (fun u ↦ |K₂ (s : ℝ) u| * ‖σ 0‖)
              (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
            hK2_aem.mul continuous_const.aestronglyMeasurable
          have hC_m : AEStronglyMeasurable (fun u ↦ |K₂ (s : ℝ) u| * (L * g u))
              (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
            hK2_aem.mul ((measurable_const.mul hgm).aestronglyMeasurable.restrict)
          have hB_mem : MemLp (fun u ↦ |K₂ (s : ℝ) u| * ‖σ 0‖) 2
              (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
            (memLp_two_iff_integrable_sq hB_m).2
              (hsub_int.congr (.of_forall fun u ↦ (mul_pow _ _ 2).symm))
          have hC_mem : MemLp (fun u ↦ |K₂ (s : ℝ) u| * (L * g u)) 2
              (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
            (memLp_two_iff_integrable_sq hC_m).2
              (hsub_int2.congr (.of_forall fun u ↦ (mul_pow _ _ 2).symm))
          have hp_real := ENNReal.toReal_mono (ENNReal.add_ne_top.2
            ⟨hB_mem.eLpNorm_ne_top, hC_mem.eLpNorm_ne_top⟩) hp2
          have hA_m : AEStronglyMeasurable (fun u ↦ |K₂ (s : ℝ) u| *
              (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal)
              (volume.restrict (Set.Ioo 0 (s : ℝ))) :=
            hK2_aem.mul
              (((hmΔ.comp measurable_real_toNNReal).ennreal_toReal).aestronglyMeasurable.restrict)
          have hp_eqA : (eLpNorm (fun u ↦ |K₂ (s : ℝ) u| *
              (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal) 2
              (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal =
              Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ),
                |K₂ (s : ℝ) u| ^ 2 * (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) :=
            (hsq_eq hA_m (hA.congr (.of_forall fun u ↦ (mul_pow _ _ 2).symm))).trans
              (congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioo fun u _ ↦
                mul_pow _ _ 2))
          rw [hp_eqA, ENNReal.toReal_add hB_mem.eLpNorm_ne_top hC_mem.eLpNorm_ne_top,
            hsq_eq hB_m (hsub_int.congr (.of_forall fun u ↦ (mul_pow _ _ 2).symm)),
            hsq_eq hC_m (hsub_int2.congr (.of_forall fun u ↦ (mul_pow _ _ 2).symm))] at hp_real
          have hm1 : Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ),
              |K₂ (s : ℝ) u| ^ 2 * (eLpNorm (Δσ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) ≤
              Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 * ‖σ 0‖ ^ 2) +
                Real.sqrt (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 * (L * g u) ^ 2) := by
            simpa only [mul_pow, sq_abs] using hp_real
          refine hm1.trans_eq ?_
          rw [integral_mul_const, mul_comm _ (‖σ 0‖ ^ 2), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (norm_nonneg _), show (∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 *
              (L * g u) ^ 2) = L ^ 2 * ∫ u in Set.Ioo 0 (s : ℝ), |K₂ (s : ℝ) u| ^ 2 * g u ^ 2 from
              by rw [← integral_const_mul]
                 exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
            Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hLip.pos.le]
        have hstep := mul_le_mul_of_nonneg_left hsqrt_mink (Real.sqrt_nonneg (sveBdgConst p))
        rw [mul_add] at hstep
        exact hstep.trans (add_le_add (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hK2_le (by positivity))
          (by rw [← mul_assoc, mul_comm (Real.sqrt (sveBdgConst p)) L]))
      calc g t = (eLpNorm (WK s) (ENNReal.ofReal p) P).toReal := by dsimp [g, s]
        _ ≤ (eLpNorm U (ENNReal.ofReal p) P).toReal := hWK_le_U
        _ ≤ C₀ + L * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
              (L * Real.sqrt (sveBdgConst p)) *
                Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) := by
          rw [← hs_coe]; dsimp only [C₀]; linarith [hU_tri, hI1, hI2]
    have hg_res := hM_unif g B₀ (fun _ ↦ ENNReal.toReal_nonneg) hg_bd hg_ineq (r : ℝ)
      ⟨r.coe_nonneg, hr⟩
    dsimp only [g] at hg_res; rw [Real.toNNReal_coe] at hg_res
    dsimp only
    rw [← ENNReal.ofReal_toReal (hWKu_mem r).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hg_res
  refine (eC0LpNorm_le_and_c0LpNorm_le hM fun r hr ↦ ?_).1.trans_lt ENNReal.ofReal_lt_top
  have hrT : (r : ℝ) ≤ T := (NNReal.coe_le_coe.2 hr).trans_eq (Real.coe_toNNReal T hT.le)
  have hX_ae : ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦
      if (r : WithTop ℝ≥0) ≤ hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω
      then X r ω else 0) atTop (𝓝 (X r ω)) := by
    refine .of_forall fun ω ↦ ?_
    obtain ⟨K₀, hK₀⟩ := (Continuous.eventually_lt_hittingAfter_compl
      (X := fun t ω' ↦ ‖X t ω'‖) (ω := ω) (hX_ct ω)
      (U := fun K : ℕ ↦ Set.Iio ((K : ℝ) + 1)) (fun _ ↦ isOpen_Iio)
      (fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (by gcongr)) (fun t ↦ by
        obtain ⟨K, hK⟩ := exists_nat_gt ‖X t ω‖
        exact ⟨K, by change ‖X t ω‖ < (K : ℝ) + 1; linarith⟩) r).exists
    have hle0 : (r : WithTop ℝ≥0) ≤
        hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K₀ : ℝ) + 1)) 0 ω := by
      rw [← Set.compl_Iio]; exact hK₀.le
    have hev : ∀ K ≥ K₀, (r : WithTop ℝ≥0) ≤
        hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω := fun K hK ↦ by
      have hsub : hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K₀ : ℝ) + 1)) 0 ω ≤
          hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω :=
        hittingAfter_anti (fun t ω' ↦ ‖X t ω'‖) (0 : ℝ≥0)
          (Set.Ici_subset_Ici.2 (add_le_add_left (Nat.cast_le.2 hK) 1)) ω
      exact hle0.trans hsub
    exact tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ite_eq_left (hev K hK)
  have hWK_m (K : ℕ) : AEStronglyMeasurable (fun ω ↦
      if (r : WithTop ℝ≥0) ≤ hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω
      then X r ω else 0) P := by
    have hτ : IsStoppingTime ℱ (hittingAfter (fun t ω' ↦ ‖X t ω'‖) (Set.Ici ((K : ℝ) + 1)) 0) :=
      hX_na.isStoppingTime_hittingAfter_of_isClosed hX_ct isClosed_Ici 0
    have hsp := MeasureTheory.IsStronglyPredictable.ite_le hX_sp hτ
    exact aestronglyMeasurable_eval_of_isStronglyProgressive hsp.isStronglyProgressive r
  have he_le : eLpNorm (X r) (ENNReal.ofReal p) P ≤ ENNReal.ofReal M :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun K ↦ hWK_unif K r hrT) hWK_m
      (aestronglyMeasurable_eval_of_isStronglyProgressive hX_sp.isStronglyProgressive r) hX_ae
  exact ⟨memLp_iff.2 (he_le.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le).trans_eq (ENNReal.toReal_ofReal hM)⟩

/-- Every `IsContinuousSVE` solution with `X₀ ∈ L^p(Ω)` (`p ≥ 2`), Lipschitz coefficients `b, σ`,
and kernels satisfying `HasNonConvKernelBounds` satisfies `eHolderLpNorm P X p (α T) T < ⊤` with
an explicit upper bound on `holderLpNorm P X p (α T) T`. -/
theorem IsContinuousSVE.holderLpNorm_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X)
    {T : ℝ} (hT : 0 < T) :
    eHolderLpNorm P X p (α T) T < ⊤ ∧
      holderLpNorm P X p (α T) T ≤ c0LpNorm P X p T +
        2 * η T * Real.sqrt (2 * sveCoeffBoundDrift P b L X p T ^ 2 +
          2 * sveBdgConst p * sveCoeffBoundDiffusion P σ L X p T ^ 2) := by
  have := hW.isProbabilityMeasure
  have hp1 : 1 ≤ p := by linarith
  have hc0_fin : eC0LpNorm P X p T < ⊤ :=
    hX.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip hK.1 hT
  have hX_sp := hX.isStronglyPredictable
  rcases isContinuousSVE_iff.mp hX with ⟨_, _, _, _, _, _, _, hX_eq⟩
  rcases hK.1.2.2 T hT with ⟨hη, hα, hdiag⟩
  have hinc_K := hK.2 T hT
  have hess_X : essSup (fun u : ℝ≥0 ↦ eLpNorm (X u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      eLpNorm_le_eC0LpNorm hu.2)).trans_lt hc0_fin
  have hb_prog : IsStronglyProgressive ℱ (fun u ω ↦ b (X u ω)) := fun S ↦
    hLip.continuous_drift.comp_stronglyMeasurable (hX_sp.isStronglyProgressive S)
  have hσ_prog : IsStronglyProgressive ℱ (fun u ω ↦ σ (X u ω)) := fun S ↦
    hLip.continuous_diffusion.comp_stronglyMeasurable (hX_sp.isStronglyProgressive S)
  let bBar := sveCoeffBoundDrift P b L X p T
  let σBar := sveCoeffBoundDiffusion P σ L X p T
  have hbBar_nn : 0 ≤ bBar := sveCoeffBoundDrift_nonneg hLip.pos.le
  have hσBar_nn : 0 ≤ σBar := sveCoeffBoundDiffusion_nonneg hLip.pos.le
  have hb_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (X u ω)) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤ ENNReal.ofReal bBar :=
    hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hess_X
  have hσ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (X u ω)) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤ ENNReal.ofReal σBar :=
    hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hess_X
  let M₁ : ℝ := 2 * η T * Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2)
  have hM₁ : 0 ≤ M₁ := by positivity
  refine eHolderLpNorm_lt_top_and_holderLpNorm_le (c0LpNorm_nonneg P X p T) hM₁
    (fun r hr ↦ ⟨(eLpNorm_le_eC0LpNorm hr).trans_lt hc0_fin,
      toReal_eLpNorm_le_c0LpNorm hc0_fin hr⟩) fun s t hst htT ↦ ?_
  have hs_nn : 0 ≤ (s : ℝ) := s.coe_nonneg
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hst.le
  have htT' : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 htT).trans_eq (Real.coe_toNNReal T hT.le)
  have hsT' : (s : ℝ) ≤ T := hst'.trans htT'
  rcases hdiag 0 t le_rfl t.coe_nonneg htT' with ⟨⟨hK1_0t_m, _⟩, ⟨hK2_0t_m, _⟩⟩
  rcases hdiag s t hs_nn hst' htT' with ⟨⟨hK1_st_m, hK1_st_b⟩, ⟨hK2_st_m, hK2_st_b⟩⟩
  rcases hdiag 0 s le_rfl s.coe_nonneg hsT' with ⟨⟨hK1_0s_m, _⟩, ⟨hK2_0s_m, _⟩⟩
  rcases hinc_K s t hs_nn hst' htT' with ⟨⟨hK1_inc_m, hK1_inc_b⟩, ⟨hK2_inc_m, hK2_inc_b⟩⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (X u ω))
    le_rfl t.coe_nonneg htT' hp1 hK.1.1.1.of_uncurry_left hK1_0t_m hb_prog
    (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨hb_int_0t, _, _⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (X u ω))
    le_rfl s.coe_nonneg hsT' hp1 hK.1.1.1.of_uncurry_left hK1_0s_m hb_prog
    (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨hb_int_0s, _, _⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (X u ω))
    hs_nn hst' htT' hp1 hK.1.1.1.of_uncurry_left hK1_st_m hb_prog
    (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hb_mem_st, hb_bd_st⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := fun _ u ↦ K₁ t u - K₁ s u)
    (V := fun u ω ↦ b (X u ω)) le_rfl s.coe_nonneg hsT' hp1
    (hK.1.1.1.of_uncurry_left.sub hK.1.1.1.of_uncurry_left) hK1_inc_m hb_prog
    (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hb_mem_inc, hb_bd_inc⟩
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT' hp
    hK.1.2.1.1.of_uncurry_left hK2_0t_m hσ_prog (hσ_ess.trans_lt ENNReal.ofReal_lt_top)
    with ⟨hσ_int_0t, _, _⟩
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl s.coe_nonneg hsT' hp
    hK.1.2.1.1.of_uncurry_left hK2_0s_m hσ_prog (hσ_ess.trans_lt ENNReal.ofReal_lt_top)
    with ⟨hσ_int_0s, _, _⟩
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc hs_nn hst' htT' hp
    hK.1.2.1.1.of_uncurry_left hK2_st_m hσ_prog (hσ_ess.trans_lt ENNReal.ofReal_lt_top)
    with ⟨_, hσ_mem_st, hσ_bd_st⟩
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl s.coe_nonneg hsT' hp
    (K := fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
    (hK.1.2.1.1.of_uncurry_left.sub hK.1.2.1.1.of_uncurry_left) hK2_inc_m hσ_prog
    (hσ_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hσ_mem_inc, hσ_bd_inc⟩
  have hloc_t : localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t =ᵐ[P]
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t :=
    localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc hσ_int_0t
  have hloc_s : localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s =ᵐ[P]
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s :=
    localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc hσ_int_0s
  have hstoch_sub := volterraStochIntegral_sub_ae_eq hW hWc hst.le hσ_int_0s hσ_int_0t
  have hX_sub : X t - X s =ᵐ[P]
      (fun ω ↦ ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω)) +
      (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (X u.toNNReal ω)) +
      volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) (s : ℝ) (t : ℝ) +
      volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
        (fun u ω' ↦ σ (X u ω')) 0 (s : ℝ) := by
    filter_upwards [hX_eq t, hX_eq s, hloc_t, hloc_s, hstoch_sub, hb_int_0t, hb_int_0s]
      with ω ht hs hlt hls hss hbt hbs
    have hdrift_split : sveDriftIntegral K₁ b X t ω - sveDriftIntegral K₁ b X s ω =
        (∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω)) +
        ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (X u.toNNReal ω) := by
      rw [sveDriftIntegral_apply, sveDriftIntegral_apply]
      have h0t_eq : (∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω)) =
          (∫ u in Set.Ioo 0 (s : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω)) +
          ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le t.coe_nonneg,
          ← intervalIntegral.integral_of_le s.coe_nonneg,
          ← intervalIntegral.integral_of_le hst']
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le s.coe_nonneg).2
            (hbt.mono_set (Set.Ioo_subset_Ioo_right hst')))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst').2
            (hbt.mono_set (Set.Ioo_subset_Ioo_left hs_nn)))).symm
      rw [h0t_eq, add_comm (∫ u in Set.Ioo 0 (s : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω)),
        add_sub_assoc]
      congr 1
      rw [← integral_sub (hbt.mono_set (Set.Ioo_subset_Ioo_right hst')) hbs]
      exact integral_congr_ae (.of_forall fun u ↦ (sub_smul _ _ _).symm)
    change X t ω - X s ω = _
    rw [ht, hs, hlt, hls]
    have hstoch_eq : volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω -
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω =
        volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) (s : ℝ) (t : ℝ) ω +
        volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
          (fun u ω' ↦ σ (X u ω')) 0 (s : ℝ) ω := hss
    have hcancel : (X₀ ω + sveDriftIntegral K₁ b X t ω +
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω) -
        (X₀ ω + sveDriftIntegral K₁ b X s ω +
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω) =
        (sveDriftIntegral K₁ b X t ω - sveDriftIntegral K₁ b X s ω) +
        (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω -
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) s ω) := by abel
    rw [hcancel, hdrift_split, hstoch_eq]
    dsimp only [Pi.add_apply]; abel
  have h_tri : (eLpNorm (X t - X s) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω))
        (ENNReal.ofReal p) P).toReal +
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ),
        (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (X u.toNNReal ω))
        (ENNReal.ofReal p) P).toReal +
      (eLpNorm (volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) (s : ℝ) (t : ℝ))
        (ENNReal.ofReal p) P).toReal +
      (eLpNorm (volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
        (fun u ω' ↦ σ (X u ω')) 0 (s : ℝ)) (ENNReal.ofReal p) P).toReal := by
    rw [eLpNorm_congr_ae hX_sub]
    have hp_e : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp1
    let g1 : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
      ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (X u.toNNReal ω)
    let g2 : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
      ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (X u.toNNReal ω)
    let g3 : Ω → EuclideanSpace ℝ (Fin m) :=
      volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) (s : ℝ) (t : ℝ)
    let g4 : Ω → EuclideanSpace ℝ (Fin m) :=
      volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
        (fun u ω' ↦ σ (X u ω')) 0 (s : ℝ)
    have m1 : MemLp (g1 + g2) (ENNReal.ofReal p) P := hb_mem_st.add hb_mem_inc
    have m2 : MemLp (g1 + g2 + g3) (ENNReal.ofReal p) P := m1.add hσ_mem_st
    have t1 : (eLpNorm (g1 + g2 + g3 + g4) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm (g1 + g2 + g3) (ENNReal.ofReal p) P).toReal +
        (eLpNorm g4 (ENNReal.ofReal p) P).toReal := by
      rw [← ENNReal.toReal_add m2.eLpNorm_ne_top hσ_mem_inc.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m2.eLpNorm_ne_top,
        hσ_mem_inc.eLpNorm_ne_top⟩) (eLpNorm_add_le hp_e)
    have t2 : (eLpNorm (g1 + g2 + g3) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm (g1 + g2) (ENNReal.ofReal p) P).toReal +
        (eLpNorm g3 (ENNReal.ofReal p) P).toReal := by
      rw [← ENNReal.toReal_add m1.eLpNorm_ne_top hσ_mem_st.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m1.eLpNorm_ne_top,
        hσ_mem_st.eLpNorm_ne_top⟩) (eLpNorm_add_le hp_e)
    have t3 : (eLpNorm (g1 + g2) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm g1 (ENNReal.ofReal p) P).toReal + (eLpNorm g2 (ENNReal.ofReal p) P).toReal := by
      rw [← ENNReal.toReal_add hb_mem_st.eLpNorm_ne_top hb_mem_inc.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb_mem_st.eLpNorm_ne_top,
        hb_mem_inc.eLpNorm_ne_top⟩) (eLpNorm_add_le hp_e)
    dsimp only [g1, g2, g3, g4] at t1 t2 t3
    linarith
  have hFb_m := measurable_eLpNorm_of_isStronglyProgressive (P := P) hb_prog (ENNReal.ofReal p)
  have hFσ_m :=
    measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hσ_prog (ENNReal.ofReal p)
  have hFb_le : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T),
      (eLpNorm (fun ω ↦ b (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ bBar := by
    have hre := essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hFb_m
    refine ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦
      eLpNorm (fun ω ↦ b (X r.toNNReal ω)) (ENNReal.ofReal p) P)
      (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_
    rw [eNorm_eq_self, hre] at hu
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.trans hb_ess)).trans_eq
      (ENNReal.toReal_ofReal hbBar_nn)
  have hFσ_le : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T),
      (eLpNorm (fun ω ↦ σ (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ σBar := by
    have hre := essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hFσ_m
    refine ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦
      eLpNorm (fun ω ↦ σ (X r.toNNReal ω)) (ENNReal.ofReal p) P)
      (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_
    rw [eNorm_eq_self, hre] at hu
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.trans hσ_ess)).trans_eq
      (ENNReal.toReal_ofReal hσBar_nn)
  have h_l1_bd {f : ℝ → ℝ} {a b' B : ℝ} (ha : 0 ≤ a) (_ : a ≤ b') (hbT : b' ≤ T)
      (hfm : MemLp f 1 (volume.restrict (Set.Ioo a b')))
      (hfb : (eLpNorm f 1 (volume.restrict (Set.Ioo a b'))).toReal ≤ B) :
      ∫ u in Set.Ioo a b',
          |f u| * (eLpNorm (fun ω ↦ b (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal
        ≤ bBar * B := by
    have hfa := (memLp_one_iff_integrable.1 hfm).norm
    have hsub : Set.Ioo a b' ⊆ Set.Icc 0 T :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbT)
    have hint : IntegrableOn (fun u ↦ |f u| *
        (eLpNorm (fun ω ↦ b (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal)
        (Set.Ioo a b') volume :=
      (hfa.mul_const bBar).mono' (hfa.aestronglyMeasurable.mul
        ((hFb_m.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
        ((ae_restrict_of_ae_restrict_of_subset hsub hFb_le).mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    have h1 : ∫ u in Set.Ioo a b', |f u| *
        (eLpNorm (fun ω ↦ b (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤
        ∫ u in Set.Ioo a b', |f u| * bBar :=
      integral_mono_ae hint (hfa.mul_const bBar)
        ((ae_restrict_of_ae_restrict_of_subset hsub hFb_le).mono fun u hu ↦
          mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    rw [integral_mul_const, mul_comm _ bBar] at h1
    have hfn : ∫ u in Set.Ioo a b', |f u| =
        (eLpNorm f 1 (volume.restrict (Set.Ioo a b'))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hfm.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
          hfa.aestronglyMeasurable]
      congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
    rw [hfn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hfb hbBar_nn)
  have h_l2_bd {f : ℝ → ℝ} {a b' B : ℝ} (ha : 0 ≤ a) (_ : a ≤ b') (hbT : b' ≤ T)
      (hfm : MemLp f 2 (volume.restrict (Set.Ioo a b')))
      (hfb : (eLpNorm f 2 (volume.restrict (Set.Ioo a b'))).toReal ≤ B) :
      Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo a b', |f u| ^ 2 *
        (eLpNorm (fun ω ↦ σ (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
        Real.sqrt (sveBdgConst p) * σBar * B := by
    have hfs : IntegrableOn (fun u ↦ |f u| ^ 2) (Set.Ioo a b') volume := by
      simp_rw [sq_abs]; exact hfm.integrable_sq
    have hsub : Set.Ioo a b' ⊆ Set.Icc 0 T :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbT)
    have hint : IntegrableOn (fun u ↦ |f u| ^ 2 *
        (eLpNorm (fun ω ↦ σ (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2)
        (Set.Ioo a b') volume :=
      (hfs.mul_const (σBar ^ 2)).mono' (hfs.aestronglyMeasurable.mul
        (((hFσ_m.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
          ).aestronglyMeasurable.restrict))
        ((ae_restrict_of_ae_restrict_of_subset hsub hFσ_le).mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2)
            (sq_nonneg _))
    have h1 : ∫ u in Set.Ioo a b', |f u| ^ 2 *
        (eLpNorm (fun ω ↦ σ (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        ∫ u in Set.Ioo a b', |f u| ^ 2 * σBar ^ 2 :=
      integral_mono_ae hint (hfs.mul_const (σBar ^ 2))
        ((ae_restrict_of_ae_restrict_of_subset hsub hFσ_le).mono fun u hu ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2) (sq_nonneg _))
    rw [integral_mul_const, mul_comm _ (σBar ^ 2)] at h1
    have hfn : ∫ u in Set.Ioo a b', |f u| ^ 2 =
        (eLpNorm f 2 (volume.restrict (Set.Ioo a b'))).toReal ^ 2 := by
      have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hfm.aestronglyMeasurable
      rw [ENNReal.toReal_ofNat] at hle
      rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hfs (.of_forall fun _ ↦ sq_nonneg _)]
      congr 2; ext u
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two]
    rw [hfn] at h1
    have hsq : Real.sqrt (∫ u in Set.Ioo a b', |f u| ^ 2 *
        (eLpNorm (fun ω ↦ σ (X u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
        σBar * B := (Real.sqrt_le_sqrt h1).trans (by
      rw [Real.sqrt_mul (sq_nonneg σBar), Real.sqrt_sq hσBar_nn, Real.sqrt_sq ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left hfb hσBar_nn)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hI1 := hb_bd_st.trans (h_l1_bd hs_nn hst' htT' hK1_st_m hK1_st_b)
  have hI2 := hb_bd_inc.trans (h_l1_bd le_rfl s.coe_nonneg hsT' hK1_inc_m hK1_inc_b)
  have hI3 := hσ_bd_st.trans (h_l2_bd hs_nn hst' htT' hK2_st_m hK2_st_b)
  have hI4 := hσ_bd_inc.trans (h_l2_bd le_rfl s.coe_nonneg hsT' hK2_inc_m hK2_inc_b)
  let R : ℝ := η T * ((t : ℝ) - (s : ℝ)) ^ α T
  have hsum4 : bBar * R + bBar * R + Real.sqrt (sveBdgConst p) * σBar * R +
      Real.sqrt (sveBdgConst p) * σBar * R ≤
      2 * η T * Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2) *
        ((t : ℝ) - (s : ℝ)) ^ α T := by
    have hcs : bBar + Real.sqrt (sveBdgConst p) * σBar ≤
        Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2) := by
      have hsq : (bBar + Real.sqrt (sveBdgConst p) * σBar) ^ 2 ≤
          2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2 := by
        have hbdg_eq : (Real.sqrt (sveBdgConst p)) ^ 2 = sveBdgConst p :=
          Real.sq_sqrt (sveBdgConst_pos p).le
        nlinarith [sq_nonneg (bBar - Real.sqrt (sveBdgConst p) * σBar), hbdg_eq]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc bBar * R + bBar * R + Real.sqrt (sveBdgConst p) * σBar * R +
          Real.sqrt (sveBdgConst p) * σBar * R
        = 2 * (bBar + Real.sqrt (sveBdgConst p) * σBar) * R := by ring
      _ ≤ 2 * Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2) * R := by gcongr
      _ = 2 * η T * Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2) *
          ((t : ℝ) - (s : ℝ)) ^ α T := by dsimp [R]; ring
  linarith [h_tri, hI1, hI2, hI3, hI4, hsum4]

end Papers.arxiv_2609_17472

end
