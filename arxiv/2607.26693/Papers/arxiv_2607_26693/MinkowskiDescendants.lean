module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh K Jha, Akhil U Nair, Prasant
   Samantray, Sashideep Gutti, "Generation and purification of excited spacetimes using
   Schwarzian derivative", arXiv:2607.26693 (v1), https://arxiv.org/abs/2607.26693. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26693.VirasoroAndBogoliubov
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Minkowski Causal Monotonicity, Möbius Vacuum, and Descendant Spacetimes

This module formalizes Minkowski causal monotonicity, vacuum-preserving Möbius transformations
(`c₁ = c₂ = 0`), and all six Minkowski-vacuum descendant spacetimes (`HSRM`, `HSLM`, `RR1`,
`LR1`, `FM`, `PM`), together with Rindler causal disconnection and spatial reflection symmetry.
-/

public section

open Bundle Filter Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_26693

/-! ### 1. Minkowski Causal Monotonicity and Conformal Wedge Causality -/

private lemma minkowski_futureCausalCurveOn_mono {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsFutureCausalCurveOn
      TauCeti.Manifold.minkowskiTimeOrientation2 γ a b) :
    (γ a).2 < (γ b).2 ∧
      ((γ a).2 - (γ a).1 ≤ (γ b).2 - (γ b).1 ∧ (γ a).2 + (γ a).1 ≤ (γ b).2 + (γ b).1) := by
  refine hγ.induction_on (P := fun u v ↦ (γ u).2 < (γ v).2 ∧
      ((γ u).2 - (γ u).1 ≤ (γ v).2 - (γ v).1 ∧ (γ u).2 + (γ u).1 ≤ (γ v).2 + (γ v).1))
    ?_ (fun _ _ _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩)
  intro u v huv hsm hvel
  have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.mp hsm
  have hdiff : DifferentiableOn ℝ γ (Icc u v) := hcd.differentiableOn (by simp)
  have hslope : ∀ t ∈ Ioo u v, 0 < (deriv γ t).2 ∧
      0 ≤ (deriv γ t).2 - (deriv γ t).1 ∧ 0 ≤ (deriv γ t).2 + (deriv γ t).1 := fun t ht ↦ by
    have h := hvel t (Ioo_subset_Icc_self ht)
    rw [TauCeti.Manifold.isFutureCausalVector_iff,
      TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h
    have h1 : (deriv γ t).1 * (deriv γ t).1 - (deriv γ t).2 * (deriv γ t).2 ≤ 0 := by
      have h1' := h.1
      change TauCeti.Manifold.minkowskiMetric2 (γ t) (deriv γ t) (deriv γ t) ≤ 0 at h1'
      rw [TauCeti.Manifold.minkowskiMetric2_apply] at h1'
      exact h1'
    have h2 : -(deriv γ t).2 < 0 := by
      have h' := h.2
      change TauCeti.Manifold.minkowskiMetric2 (γ t)
        (TauCeti.Manifold.minkowskiTimeOrientation2 (γ t)) (deriv γ t) < 0 at h'
      rw [TauCeti.Manifold.minkowskiMetric2_apply,
        TauCeti.Manifold.minkowskiTimeOrientation2_apply] at h'
      simp only [zero_mul, one_mul, zero_sub] at h'
      exact h'
    have hw2 : 0 < (deriv γ t).2 := by linarith
    have hprod : 0 ≤ ((deriv γ t).2 - (deriv γ t).1) * ((deriv γ t).2 + (deriv γ t).1) := by
      nlinarith
    exact ⟨hw2, by by_contra hlt; push Not at hlt; nlinarith,
      by by_contra hlt; push Not at hlt; nlinarith⟩
  have hd (t : ℝ) (ht : t ∈ interior (Icc u v)) : DifferentiableAt ℝ γ t := by
    rw [interior_Icc] at ht
    exact (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hd1 (t : ℝ) (hdt : DifferentiableAt ℝ γ t) :
      HasDerivAt (fun x ↦ (γ x).1) (deriv γ t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
  have hd2 (t : ℝ) (hdt : DifferentiableAt ℝ γ t) :
      HasDerivAt (fun x ↦ (γ x).2) (deriv γ t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
  have hT := strictMonoOn_of_deriv_pos (convex_Icc u v) hcd.snd.continuousOn fun t ht ↦ by
    have hdt := hd t ht; rw [interior_Icc] at ht; rw [(hd2 t hdt).deriv]; exact (hslope t ht).1
  have hU := monotoneOn_of_deriv_nonneg (convex_Icc u v) (hcd.snd.sub hcd.fst).continuousOn
    ((hdiff.snd.sub hdiff.fst).mono interior_subset) fun t ht ↦ by
      have hdt := hd t ht; rw [interior_Icc] at ht
      have hsub : HasDerivAt (fun x ↦ (γ x).2 - (γ x).1) ((deriv γ t).2 - (deriv γ t).1) t :=
        (hd2 t hdt).sub (hd1 t hdt)
      rw [hsub.deriv]; exact (hslope t ht).2.1
  have hV := monotoneOn_of_deriv_nonneg (convex_Icc u v) (hcd.snd.add hcd.fst).continuousOn
    ((hdiff.snd.add hdiff.fst).mono interior_subset) fun t ht ↦ by
      have hdt := hd t ht; rw [interior_Icc] at ht
      have hadd : HasDerivAt (fun x ↦ (γ x).2 + (γ x).1) ((deriv γ t).2 + (deriv γ t).1) t :=
        (hd2 t hdt).add (hd1 t hdt)
      rw [hadd.deriv]; exact (hslope t ht).2.2
  exact ⟨hT (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv,
    hU (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le,
    hV (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le⟩

/-- Along any future-pointing causal curve in `2D` Minkowski space, `T_M` strictly increases. -/
theorem time_lt_of_isFutureCausalCurveOn_minkowski {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsFutureCausalCurveOn
      TauCeti.Manifold.minkowskiTimeOrientation2 γ a b) :
    (γ a).2 < (γ b).2 :=
  (minkowski_futureCausalCurveOn_mono hγ).1

/-- `2D` Minkowski space `(ℝ × ℝ, minkowskiMetric2, minkowskiTimeOrientation2)` is causal. -/
theorem isCausalSpacetime_minkowskiTimeOrientation2 :
    TauCeti.Manifold.IsCausalSpacetime TauCeti.Manifold.minkowskiTimeOrientation2 := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ hab
  exact (time_lt_of_isFutureCausalCurveOn_minkowski hγ).ne (congrArg Prod.snd hab)

/-- Monotonicity of both Minkowski null coordinates `U_M = T_M - X_M` and `V_M = T_M + X_M` along
the Minkowski causal relation `CausalLe minkowskiTimeOrientation2 p q`. -/
theorem causalLe_minkowskiTimeOrientation2_mono {p q : ℝ × ℝ}
    (h : TauCeti.Manifold.CausalLe TauCeti.Manifold.minkowskiTimeOrientation2 p q) :
    p.2 - p.1 ≤ q.2 - q.1 ∧ p.2 + p.1 ≤ q.2 + q.1 := by
  rw [TauCeti.Manifold.causalLe_iff] at h
  rcases h with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact (minkowski_futureCausalCurveOn_mono hγ).2

private lemma strictMono_conformal_time {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V)
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ)}
    {τ : TauCeti.Manifold.TimeOrientation g} (l : ℝ × ℝ → ℝ × ℝ)
    (hl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hl_eq : ∀ p : ℝ × ℝ, l p = hl p) {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsFutureCausalCurveOn τ γ a b)
    (hpos : ∀ (p : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), g p (τ p) w < 0 →
      0 < deriv (fun s ↦ (Φ_U s : ℝ)) (l p).1 * (hl (w : ℝ × ℝ)).1 +
        deriv (fun s ↦ (Φ_V s : ℝ)) (l p).2 * (hl (w : ℝ × ℝ)).2) :
    (Φ_U (l (γ a)).1 : ℝ) + (Φ_V (l (γ a)).2 : ℝ) <
      (Φ_U (l (γ b)).1 : ℝ) + (Φ_V (l (γ b)).2 : ℝ) := by
  let fU : ℝ → ℝ := fun s ↦ (Φ_U s : ℝ)
  let fV : ℝ → ℝ := fun s ↦ (Φ_V s : ℝ)
  have hfU : Differentiable ℝ fU :=
    (contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp Φ_U.contMDiff)).differentiable (by simp)
  have hfV : Differentiable ℝ fV :=
    (contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp Φ_V.contMDiff)).differentiable (by simp)
  refine hγ.induction_on (P := fun u v ↦ fU (l (γ u)).1 + fV (l (γ u)).2 <
      fU (l (γ v)).1 + fV (l (γ v)).2) ?_ (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  intro u v huv hsm hvel
  have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.mp hsm
  have hdiff : DifferentiableOn ℝ γ (Icc u v) := hcd.differentiableOn (by simp)
  have hcont : ContinuousOn (fun s ↦ fU (l (γ s)).1 + fV (l (γ s)).2) (Icc u v) :=
    ((hfU.continuous.continuousOn.comp (hl.continuous.comp_continuousOn hcd.continuousOn).fst
      (mapsTo_univ _ _)).add
      (hfV.continuous.continuousOn.comp (hl.continuous.comp_continuousOn hcd.continuousOn).snd
        (mapsTo_univ _ _))).congr fun s _ ↦ by
          simp only [Pi.add_apply, Function.comp_apply, hl_eq]
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hcont fun t ht ↦ by
    have ht' := ht; rw [interior_Icc] at ht'
    have hdt : DifferentiableAt ℝ γ t :=
      (hdiff t (Ioo_subset_Icc_self ht')).differentiableAt (Icc_mem_nhds ht'.1 ht'.2)
    have hvel_t := hvel t (Ioo_subset_Icc_self ht')
    rw [TauCeti.Manifold.isFutureCausalVector_iff,
      TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
      derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)] at hvel_t
    have hlγ : HasDerivAt (fun s ↦ l (γ s)) (hl (deriv γ t)) t := by
      simpa only [Function.comp_def, ← hl_eq] using hl.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ (l (γ s)).1) (hl (deriv γ t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hlγ
    have hd2 : HasDerivAt (fun s ↦ (l (γ s)).2) (hl (deriv γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hlγ
    have hfU1 : HasDerivAt (fun s ↦ fU (l (γ s)).1) (deriv fU (l (γ t)).1 * (hl (deriv γ t)).1) t :=
      (hfU _).hasDerivAt.comp t hd1
    have hfV2 : HasDerivAt (fun s ↦ fV (l (γ s)).2) (deriv fV (l (γ t)).2 * (hl (deriv γ t)).2) t :=
      (hfV _).hasDerivAt.comp t hd2
    rw [(hfU1.fun_add hfV2).deriv]
    exact hpos (γ t) (deriv γ t) hvel_t.2
  exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

/-- Every conformal wedge `(ℝ × ℝ, conformalWedgeMetricUV Φ_U Φ_V, conformalWedgeTimeOrientationUV
Φ_U Φ_V)` in null coordinates `(u, v)` is a causal spacetime. -/
theorem isCausalSpacetime_conformalWedgeUV {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.IsCausalSpacetime (conformalWedgeTimeOrientationUV Φ_U Φ_V) := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ hab
  exact (strictMono_conformal_time Φ_U Φ_V id (ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (fun _ ↦ rfl) hγ fun p w hw ↦ by
      rw [conformalWedgeMetricUV_timeOrientation_apply] at hw
      change 0 < deriv (fun s ↦ (Φ_U s : ℝ)) p.1 * (w : ℝ × ℝ).1 +
        deriv (fun s ↦ (Φ_V s : ℝ)) p.2 * (w : ℝ × ℝ).2
      linarith).ne (by simp [hab])

/-- Every conformal wedge `(ℝ × ℝ, conformalWedgeMetricTX Φ_U Φ_V, conformalWedgeTimeOrientationTX
Φ_U Φ_V)` in `(t, x)` coordinates is a causal spacetime. -/
theorem isCausalSpacetime_conformalWedgeTX {I_U I_V : Opens ℝ}
    (Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U) (Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V) :
    TauCeti.Manifold.IsCausalSpacetime (conformalWedgeTimeOrientationTX Φ_U Φ_V) := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ hab
  let hl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (strictMono_conformal_time Φ_U Φ_V (fun p ↦ (p.1 - p.2, p.1 + p.2)) hl
    (fun _ ↦ rfl) hγ fun p w hw ↦ by
      rw [conformalWedgeMetricTX_timeOrientation_apply] at hw
      change 0 < deriv (fun s ↦ (Φ_U s : ℝ)) (p.1 - p.2) * ((w : ℝ × ℝ).1 - (w : ℝ × ℝ).2) +
        deriv (fun s ↦ (Φ_V s : ℝ)) (p.1 + p.2) * ((w : ℝ × ℝ).1 + (w : ℝ × ℝ).2)
      linarith).ne
    (by simp [hab])

/-! ### 2. Vacuum-Preserving Möbius Transformations (`c₁ = c₂ = 0`, `Sec. III`, `Eq. (4.1.0.1)`) -/

/-- Any regular point of a Möbius map `u ↦ (a u + b) / (c u + d)` has zero anomalous
stress-energy expectation value (`c₁ = 0`). -/
theorem stressTensorTransform_vacuum_moebius {a b c d ℏ u : ℝ} (hden : c * u + d ≠ 0) :
    stressTensorTransform (fun _ ↦ 0) (fun y ↦ (a * y + b) / (c * y + d))
      (centralCharge ℏ) u = 0 := by
  rw [stressTensorTransform_vacuum, Dynamics.schwarzian_moebius hden, mul_zero]

/-- Chiral Möbius vacuum preservation (`c₁ = c₂ = 0`, `Eq. (4.1.0.1)`). -/
theorem vacuumPreserving_moebius_sectors {I_U I_V : Set ℝ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ ℏ : ℝ}
    (hden₁ : ∀ u ∈ I_U, c₁ * u + d₁ ≠ 0) (hden₂ : ∀ v ∈ I_V, c₂ * v + d₂ ≠ 0) :
    (∀ u ∈ I_U, stressTensorTransform (fun _ ↦ 0) (fun y ↦ (a₁ * y + b₁) / (c₁ * y + d₁))
        (centralCharge ℏ) u = 0) ∧
      (∀ v ∈ I_V, stressTensorTransform (fun _ ↦ 0) (fun y ↦ (a₂ * y + b₂) / (c₂ * y + d₂))
        (centralCharge ℏ) v = 0) :=
  ⟨fun _ hu ↦ stressTensorTransform_vacuum_moebius (hden₁ _ hu),
   fun _ hv ↦ stressTensorTransform_vacuum_moebius (hden₂ _ hv)⟩

/-- On `(0, ∞)`, any nondegenerate Möbius map with `c, d > 0` is `C³`, noncritical, and
preserves the vacuum stress-energy tensor (`c₁ = 0`). -/
theorem vacuumPreserving_moebius_Ioi {a b c d ℏ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdet : a * d - b * c ≠ 0) :
    let U : ℝ → ℝ := fun y ↦ (a * y + b) / (c * y + d)
    (∀ u ∈ openIntervalIoi 0, ContDiffAt ℝ 3 U u ∧ deriv U u ≠ 0) ∧
      ∀ u ∈ openIntervalIoi 0, stressTensorTransform (fun _ ↦ 0) U (centralCharge ℏ) u = 0 := by
  intro U
  have hden : ∀ u ∈ openIntervalIoi 0, c * u + d ≠ 0 := fun u hu ↦ by
    have hu' : 0 < u := by simpa using hu
    positivity
  exact ⟨fun u hu ↦ ⟨Dynamics.contDiffAt_three_moebius (hden u hu),
      Dynamics.deriv_moebius_ne_zero hdet (hden u hu)⟩,
    fun u hu ↦ stressTensorTransform_vacuum_moebius (hden u hu)⟩

/-! ### 3. Shared 1D Exponential Null Maps (`ha : 0 < a`) -/

/-- Negative-exponential `1D` null map `x ↦ -a⁻¹ exp (-a x)` onto `(-∞, 0)`. -/
def negExpNullMap (a : ℝ) (ha : 0 < a) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIio 0 :=
  negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)

theorem negExpNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ negExpNullMap a ha = fun x ↦ -a⁻¹ * Real.exp (-a * x) :=
  negExpIioDiffeomorph_def (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)

@[simp] theorem coe_negExpNullMap_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (negExpNullMap a ha x : ℝ) = -a⁻¹ * Real.exp (-a * x) :=
  coe_negExpIioDiffeomorph_apply (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha) x

theorem deriv_coe_negExpNullMap (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) x = Real.exp (-a * x) := by
  change deriv (fun s ↦ (negExpIioDiffeomorph (-a) a⁻¹
    (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha) s : ℝ)) x = Real.exp (-a * x)
  rw [deriv_coe_negExpIioDiffeomorph]; field_simp [ha.ne']

/-- Schwarzian and vacuum flux of `negExpNullMap`. -/
theorem schwarzian_and_stress_negExpNullMap (a ℏ : ℝ) (ha : 0 < a) (x : ℝ) :
    Dynamics.schwarzian (fun s ↦ (negExpNullMap a ha s : ℝ)) x = -(a ^ 2) / 2 ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ))
        (centralCharge ℏ) x = ℏ * a ^ 2 / (48 * Real.pi) := by
  have hS : Dynamics.schwarzian (fun s ↦ (negExpNullMap a ha s : ℝ)) x = -(a ^ 2) / 2 := by
    have heq : (fun s ↦ (negExpNullMap a ha s : ℝ)) =
        fun s ↦ (-a⁻¹ * Real.exp (-a * s) + 0) / (0 * Real.exp (-a * s) + 1) := by ext s; simp
    rw [heq, Dynamics.schwarzian_moebius_exp_mul (neg_ne_zero.mpr ha.ne')
      (by simp [ha.ne']) (by norm_num)]
    ring
  exact ⟨hS, unruhFlux_eq _ hS⟩

/-- Positive-exponential `1D` null map `x ↦ a⁻¹ exp (a x)` onto `(0, ∞)`. -/
def posExpNullMap (a : ℝ) (ha : 0 < a) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoi 0 :=
  expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)

theorem posExpNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ posExpNullMap a ha = fun x ↦ a⁻¹ * Real.exp (a * x) :=
  expIoiDiffeomorph_def a a⁻¹ ha.ne' (inv_pos.mpr ha)

@[simp] theorem coe_posExpNullMap_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (posExpNullMap a ha x : ℝ) = a⁻¹ * Real.exp (a * x) :=
  coe_expIoiDiffeomorph_apply a a⁻¹ ha.ne' (inv_pos.mpr ha) x

theorem deriv_coe_posExpNullMap (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) x = Real.exp (a * x) := by
  change deriv (fun s ↦ (expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha) s : ℝ)) x =
    Real.exp (a * x)
  rw [deriv_coe_expIoiDiffeomorph]; field_simp [ha.ne']

/-- Schwarzian and vacuum flux of `posExpNullMap`. -/
theorem schwarzian_and_stress_posExpNullMap (a ℏ : ℝ) (ha : 0 < a) (x : ℝ) :
    Dynamics.schwarzian (fun s ↦ (posExpNullMap a ha s : ℝ)) x = -(a ^ 2) / 2 ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ))
        (centralCharge ℏ) x = ℏ * a ^ 2 / (48 * Real.pi) := by
  have hS : Dynamics.schwarzian (fun s ↦ (posExpNullMap a ha s : ℝ)) x = -(a ^ 2) / 2 := by
    have heq : (fun s ↦ (posExpNullMap a ha s : ℝ)) =
        fun s ↦ (a⁻¹ * Real.exp (a * s) + 0) / (0 * Real.exp (a * s) + 1) := by ext s; simp
    rw [heq, Dynamics.schwarzian_moebius_exp_mul ha.ne' (by simp [ha.ne']) (by norm_num)]
  exact ⟨hS, unruhFlux_eq _ hS⟩

/-- Schwarzian and vacuum flux of the identity null map `idUnivDiffeomorph`. -/
theorem schwarzian_and_stress_idUniv (ℏ x : ℝ) :
    Dynamics.schwarzian (fun s ↦ (idUnivDiffeomorph s : ℝ)) x = 0 ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ))
        (centralCharge ℏ) x = 0 := by
  have hS : Dynamics.schwarzian (fun s ↦ (idUnivDiffeomorph s : ℝ)) x = 0 := by
    rw [show (fun s ↦ (idUnivDiffeomorph s : ℝ)) = id from funext coe_idUnivDiffeomorph_apply,
      Dynamics.schwarzian_id]
  exact ⟨hS, by rw [stressTensorTransform_vacuum, hS, mul_zero]⟩

/-! ### 4. Half-Sided Right Movers (`HSRM`, `Fig_1`, `Eqs. (5.1.0.3)–(5.1.0.14)`) -/

/-- Minkowski wedge `T_M - X_M < 0` of the half-sided right-movers spacetime (`Fig_1`). -/
@[expose] def hsrmWedge : Opens (ℝ × ℝ) := minkowskiWedgeOpens (openIntervalIio 0) ⊤

theorem hsrmWedge_def : hsrmWedge = minkowskiWedgeOpens (openIntervalIio 0) ⊤ := by rfl

@[simp] theorem mem_hsrmWedge_iff {p : ℝ × ℝ} : p ∈ hsrmWedge ↔ p.2 - p.1 < 0 := by
  rw [hsrmWedge_def, mem_minkowskiWedgeOpens]; simp

/-- Null diffeomorphism `(u₁, v₁) ↦ (-a⁻¹ e^{-a u₁}, v₁)` onto `hsrmWedge`. -/
def hsrmDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ hsrmWedge :=
  conformalWedgeDiffeomorphUV (negExpNullMap a ha) idUnivDiffeomorph

theorem hsrmDiffeomorphUV_def (a : ℝ) (ha : 0 < a) : hsrmDiffeomorphUV a ha =
    conformalWedgeDiffeomorphUV (negExpNullMap a ha) idUnivDiffeomorph := by rfl

@[simp] theorem coe_hsrmDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (hsrmDiffeomorphUV a ha p : ℝ × ℝ) =
      ((p.2 - (-a⁻¹ * Real.exp (-a * p.1))) / 2,
       (p.2 + (-a⁻¹ * Real.exp (-a * p.1))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negExpNullMap a ha) idUnivDiffeomorph p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negExpNullMap_apply, coe_idUnivDiffeomorph_apply]

/-- Coordinate diffeomorphism `(t₁, x₁) ↦ (X_M, T_M)` onto `hsrmWedge`. -/
def hsrmDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ hsrmWedge :=
  conformalWedgeDiffeomorphTX (negExpNullMap a ha) idUnivDiffeomorph

theorem hsrmDiffeomorphTX_def (a : ℝ) (ha : 0 < a) : hsrmDiffeomorphTX a ha =
    conformalWedgeDiffeomorphTX (negExpNullMap a ha) idUnivDiffeomorph := by rfl

@[simp] theorem coe_hsrmDiffeomorphTX_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (hsrmDiffeomorphTX a ha p : ℝ × ℝ) =
      (((p.1 + p.2) - (-a⁻¹ * Real.exp (-a * (p.1 - p.2)))) / 2,
       ((p.1 + p.2) + (-a⁻¹ * Real.exp (-a * (p.1 - p.2)))) / 2) := by
  change (conformalWedgeDiffeomorphTX (negExpNullMap a ha) idUnivDiffeomorph p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphTX_apply, coe_negExpNullMap_apply, coe_idUnivDiffeomorph_apply]

/-- `HSRM` metrics `ds² = -e^{-a u₁} du₁ dv₁ = -e^{-a(t₁ - x₁)}(dt₁² - dx₁²)`
(`Eqs. (5.1.0.3)–(5.1.0.4)`). -/
theorem hsrm_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negExpNullMap a ha) idUnivDiffeomorph p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (-a * p.1) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negExpNullMap a ha) idUnivDiffeomorph p w₁ w₂ =
        Real.exp (-a * (p.1 - p.2)) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negExpNullMap, deriv_coe_idUnivDiffeomorph, mul_one]
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negExpNullMap, deriv_coe_idUnivDiffeomorph, mul_one]

/-- `HSRM` is Lorentzian `(1, 1)`, causal, with vacuum fluxes `T_{u₁u₁} = ℏ a²/(48π)`,
`T_{v₁v₁} = 0` (`Eqs. (5.1.0.11)–(5.1.0.14)`). -/
theorem hsrm_spacetime_and_stress (a ℏ u₁ v₁ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negExpNullMap a ha) idUnivDiffeomorph) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negExpNullMap a ha) idUnivDiffeomorph) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negExpNullMap a ha) idUnivDiffeomorph) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negExpNullMap a ha) idUnivDiffeomorph) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₁ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ)) (centralCharge ℏ)
        v₁ = 0 :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_negExpNullMap a ℏ ha u₁).2, (schwarzian_and_stress_idUniv ℏ v₁).2⟩

/-! ### 5. Half-Sided Left Movers (`HSLM`, `Fig_2`, `Eqs. (5.1.0.15)–(5.1.0.20)`) -/

/-- Minkowski wedge `T_M + X_M > 0` of the half-sided left-movers spacetime (`Fig_2`). -/
@[expose] def hslmWedge : Opens (ℝ × ℝ) := minkowskiWedgeOpens ⊤ (openIntervalIoi 0)

theorem hslmWedge_def : hslmWedge = minkowskiWedgeOpens ⊤ (openIntervalIoi 0) := by rfl

@[simp] theorem mem_hslmWedge_iff {p : ℝ × ℝ} : p ∈ hslmWedge ↔ 0 < p.2 + p.1 := by
  rw [hslmWedge_def, mem_minkowskiWedgeOpens]; simp

/-- Null diffeomorphism `(u₁, v₁) ↦ (u₁, a⁻¹ e^{a v₁})` onto `hslmWedge`. -/
def hslmDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ hslmWedge :=
  conformalWedgeDiffeomorphUV idUnivDiffeomorph (posExpNullMap a ha)

theorem hslmDiffeomorphUV_def (a : ℝ) (ha : 0 < a) : hslmDiffeomorphUV a ha =
    conformalWedgeDiffeomorphUV idUnivDiffeomorph (posExpNullMap a ha) := by rfl

@[simp] theorem coe_hslmDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (hslmDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * p.2) - p.1) / 2, (a⁻¹ * Real.exp (a * p.2) + p.1) / 2) := by
  change (conformalWedgeDiffeomorphUV idUnivDiffeomorph (posExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_posExpNullMap_apply, coe_idUnivDiffeomorph_apply]

/-- Coordinate diffeomorphism `(t₁, x₁) ↦ (X_M, T_M)` onto `hslmWedge`. -/
def hslmDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ hslmWedge :=
  conformalWedgeDiffeomorphTX idUnivDiffeomorph (posExpNullMap a ha)

theorem hslmDiffeomorphTX_def (a : ℝ) (ha : 0 < a) : hslmDiffeomorphTX a ha =
    conformalWedgeDiffeomorphTX idUnivDiffeomorph (posExpNullMap a ha) := by rfl

@[simp] theorem coe_hslmDiffeomorphTX_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (hslmDiffeomorphTX a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * (p.1 + p.2)) - (p.1 - p.2)) / 2,
       (a⁻¹ * Real.exp (a * (p.1 + p.2)) + (p.1 - p.2)) / 2) := by
  change (conformalWedgeDiffeomorphTX idUnivDiffeomorph (posExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphTX_apply, coe_posExpNullMap_apply, coe_idUnivDiffeomorph_apply]

/-- `HSLM` metrics `ds² = -e^{a v₁} du₁ dv₁ = -e^{a(t₁ + x₁)}(dt₁² - dx₁²)`
(`Eqs. (5.1.0.15)–(5.1.0.16)`). -/
theorem hslm_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV idUnivDiffeomorph (posExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (a * p.2) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX idUnivDiffeomorph (posExpNullMap a ha) p w₁ w₂ =
        Real.exp (a * (p.1 + p.2)) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_idUnivDiffeomorph, deriv_coe_posExpNullMap, one_mul]
  · rw [conformalWedgeMetricTX_apply, deriv_coe_idUnivDiffeomorph, deriv_coe_posExpNullMap, one_mul]

/-- `HSLM` is Lorentzian `(1, 1)`, causal, with vacuum fluxes `T_{u₁u₁} = 0`,
`T_{v₁v₁} = ℏ a²/(48π)` (`Eqs. (5.1.0.19)–(5.1.0.20)`). -/
theorem hslm_spacetime_and_stress (a ℏ u₁ v₁ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV idUnivDiffeomorph (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV idUnivDiffeomorph (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX idUnivDiffeomorph (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX idUnivDiffeomorph (posExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ)) (centralCharge ℏ)
        u₁ = 0 ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₁ = ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_idUniv ℏ u₁).2, (schwarzian_and_stress_posExpNullMap a ℏ ha v₁).2⟩

/-! ### 6. Right Rindler Spacetime (`RR1`, `Sec. II`, `Fig_3`, `Eqs. (2.1.0.1)–(2.1.0.11)`) -/

/-- Right Rindler Minkowski wedge `T_M - X_M < 0 ∧ T_M + X_M > 0` (`|T_M| < X_M`, `Fig_3`). -/
@[expose] def rightRindlerWedge : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIoi 0)

theorem rightRindlerWedge_def :
    rightRindlerWedge = minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIoi 0) := by rfl

@[simp] theorem mem_rightRindlerWedge_iff {p : ℝ × ℝ} :
    p ∈ rightRindlerWedge ↔ p.2 - p.1 < 0 ∧ 0 < p.2 + p.1 := by
  rw [rightRindlerWedge_def, mem_minkowskiWedgeOpens]; simp

theorem mem_rightRindlerWedge_abs_iff {p : ℝ × ℝ} : p ∈ rightRindlerWedge ↔ |p.2| < p.1 := by
  rw [mem_rightRindlerWedge_iff, abs_lt]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

/-- Null diffeomorphism `(u₁, v₁) ↦ (-a⁻¹ e^{-a u₁}, a⁻¹ e^{a v₁})` onto `rightRindlerWedge`. -/
def rightRindlerDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rightRindlerWedge :=
  conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posExpNullMap a ha)

theorem rightRindlerDiffeomorphUV_def (a : ℝ) (ha : 0 < a) : rightRindlerDiffeomorphUV a ha =
    conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posExpNullMap a ha) := by rfl

@[simp] theorem coe_rightRindlerDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rightRindlerDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * p.2) - (-a⁻¹ * Real.exp (-a * p.1))) / 2,
       (a⁻¹ * Real.exp (a * p.2) + (-a⁻¹ * Real.exp (-a * p.1))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negExpNullMap_apply, coe_posExpNullMap_apply]

/-- Rindler-1 diffeomorphism `(t₁, x₁) ↦ (X_M, T_M)` onto `rightRindlerWedge`. -/
def rightRindlerDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rightRindlerWedge :=
  conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posExpNullMap a ha)

theorem rightRindlerDiffeomorphTX_def (a : ℝ) (ha : 0 < a) : rightRindlerDiffeomorphTX a ha =
    conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posExpNullMap a ha) := by rfl

/-- Hyperbolic formulas `X_M = (e^{a x₁}/a) cosh(a t₁)` and `T_M = (e^{a x₁}/a) sinh(a t₁)`
(`Eq. (2.1.0.1)` and repaired `Eq. (2.1.0.2)`, where the source prints `a₁ t₁`). -/
@[simp] theorem coe_rightRindlerDiffeomorphTX_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rightRindlerDiffeomorphTX a ha p : ℝ × ℝ) =
      (Real.exp (a * p.2) / a * Real.cosh (a * p.1),
       Real.exp (a * p.2) / a * Real.sinh (a * p.1)) := by
  change (conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphTX_apply, coe_posExpNullMap_apply, coe_negExpNullMap_apply,
    Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (a * (p.1 + p.2)) = Real.exp (a * p.2) * Real.exp (a * p.1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-a * (p.1 - p.2)) = Real.exp (a * p.2) * Real.exp (-(a * p.1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, div_eq_mul_inv]; ext <;> dsimp only <;> ring

private lemma conformalWedge_exp_metrics_apply {I_U I_V : Opens ℝ}
    {Φ_U : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_U} {Φ_V : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I_V} {sU sV : ℝ}
    (hU : ∀ x, deriv (fun s ↦ (Φ_U s : ℝ)) x = Real.exp (sU * x))
    (hV : ∀ x, deriv (fun s ↦ (Φ_V s : ℝ)) x = Real.exp (sV * x))
    (p : ℝ × ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    {eUV eTX : ℝ} (heUV : sU * p.1 + sV * p.2 = eUV)
    (heTX : sU * (p.1 - p.2) + sV * (p.1 + p.2) = eTX) :
    conformalWedgeMetricUV Φ_U Φ_V p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp eUV *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX Φ_U Φ_V p w₁ w₂ =
        Real.exp eTX *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, hU, hV, ← Real.exp_add, heUV]
  · rw [conformalWedgeMetricTX_apply, hU, hV, ← Real.exp_add, heTX]

/-- `RR1` metrics `ds² = -e^{a(v₁ - u₁)} du₁ dv₁ = -e^{2 a x₁}(dt₁² - dx₁²)`
(`Eqs. (2.1.0.5)`, `(5.1.0.22)–(5.1.0.23)`). -/
theorem rightRindler_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negExpNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (a * (p.2 - p.1)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negExpNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        Real.exp (2 * a * p.2) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) :=
  conformalWedge_exp_metrics_apply (deriv_coe_negExpNullMap a ha)
    (deriv_coe_posExpNullMap a ha) p w₁ w₂ (by ring) (by ring)

/-- `RR1` is Lorentzian `(1, 1)`, causal, and has vacuum fluxes `ℏ a² / (48π)` in both sectors
(`Eqs. (2.1.0.10)–(2.1.0.11)`, `(5.1.0.25)`). -/
theorem rightRindler_spacetime_and_stress (a ℏ u₁ v₁ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negExpNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negExpNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negExpNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negExpNullMap a ha) (posExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₁ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₁ = ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_negExpNullMap a ℏ ha u₁).2,
   (schwarzian_and_stress_posExpNullMap a ℏ ha v₁).2⟩

/-! ### 7. Left Rindler Spacetime, Disconnection, and Reflection (`LR1`, `Fig_4`) -/

/-- Left Rindler Minkowski wedge `T_M - X_M > 0 ∧ T_M + X_M < 0` (`X_M < -|T_M|`, `Fig_4`). -/
@[expose] def leftRindlerWedge : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIoi 0) (openIntervalIio 0)

theorem leftRindlerWedge_def :
    leftRindlerWedge = minkowskiWedgeOpens (openIntervalIoi 0) (openIntervalIio 0) := by rfl

@[simp] theorem mem_leftRindlerWedge_iff {p : ℝ × ℝ} :
    p ∈ leftRindlerWedge ↔ 0 < p.2 - p.1 ∧ p.2 + p.1 < 0 := by
  rw [leftRindlerWedge_def, mem_minkowskiWedgeOpens]; simp

theorem mem_leftRindlerWedge_abs_iff {p : ℝ × ℝ} : p ∈ leftRindlerWedge ↔ p.1 < -|p.2| := by
  rw [mem_leftRindlerWedge_iff, lt_neg, abs_lt]
  constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

/-- Null diffeomorphism `(u₁, v₁) ↦ (a⁻¹ e^{a u₁}, -a⁻¹ e^{-a v₁})` onto `leftRindlerWedge`. -/
def leftRindlerDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ leftRindlerWedge :=
  conformalWedgeDiffeomorphUV (posExpNullMap a ha) (negExpNullMap a ha)

theorem leftRindlerDiffeomorphUV_def (a : ℝ) (ha : 0 < a) : leftRindlerDiffeomorphUV a ha =
    conformalWedgeDiffeomorphUV (posExpNullMap a ha) (negExpNullMap a ha) := by rfl

@[simp] theorem coe_leftRindlerDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (leftRindlerDiffeomorphUV a ha p : ℝ × ℝ) =
      ((-a⁻¹ * Real.exp (-a * p.2) - a⁻¹ * Real.exp (a * p.1)) / 2,
       (-a⁻¹ * Real.exp (-a * p.2) + a⁻¹ * Real.exp (a * p.1)) / 2) := by
  change (conformalWedgeDiffeomorphUV (posExpNullMap a ha) (negExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_posExpNullMap_apply, coe_negExpNullMap_apply]

/-- Left Rindler diffeomorphism `(t₁, x₁) ↦ (X_M, T_M)` onto `leftRindlerWedge`. -/
def leftRindlerDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ leftRindlerWedge :=
  conformalWedgeDiffeomorphTX (posExpNullMap a ha) (negExpNullMap a ha)

theorem leftRindlerDiffeomorphTX_def (a : ℝ) (ha : 0 < a) : leftRindlerDiffeomorphTX a ha =
    conformalWedgeDiffeomorphTX (posExpNullMap a ha) (negExpNullMap a ha) := by rfl

/-- Hyperbolic coordinates `X_M = -(e^{-a x₁}/a) cosh(a t₁)` and `T_M = (e^{-a x₁}/a) sinh(a t₁)`
of `LR1`. -/
@[simp] theorem coe_leftRindlerDiffeomorphTX_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (leftRindlerDiffeomorphTX a ha p : ℝ × ℝ) =
      (-(Real.exp (-a * p.2) / a * Real.cosh (a * p.1)),
       Real.exp (-a * p.2) / a * Real.sinh (a * p.1)) := by
  change (conformalWedgeDiffeomorphTX (posExpNullMap a ha) (negExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphTX_apply, coe_negExpNullMap_apply, coe_posExpNullMap_apply,
    Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (-a * (p.1 + p.2)) = Real.exp (-a * p.2) * Real.exp (-(a * p.1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (a * (p.1 - p.2)) = Real.exp (-a * p.2) * Real.exp (a * p.1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, div_eq_mul_inv]; ext <;> dsimp only <;> ring

/-- `LR1` metrics `ds² = -e^{a(u₁ - v₁)} du₁ dv₁ = -e^{-2 a x₁}(dt₁² - dx₁²)`
(`Eqs. (5.1.0.28)–(5.1.0.29)`). -/
theorem leftRindler_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (posExpNullMap a ha) (negExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (a * (p.1 - p.2)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (posExpNullMap a ha) (negExpNullMap a ha) p w₁ w₂ =
        Real.exp (-2 * a * p.2) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) :=
  conformalWedge_exp_metrics_apply (deriv_coe_posExpNullMap a ha)
    (deriv_coe_negExpNullMap a ha) p w₁ w₂ (by ring) (by ring)

/-- `LR1` is Lorentzian `(1, 1)`, causal, and has vacuum fluxes `ℏ a² / (48π)` in both sectors
(`Eq. (5.1.0.31)`). -/
theorem leftRindler_spacetime_and_stress (a ℏ u₁ v₁ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (posExpNullMap a ha) (negExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (posExpNullMap a ha) (negExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (posExpNullMap a ha) (negExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (posExpNullMap a ha) (negExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₁ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₁ = ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_posExpNullMap a ℏ ha u₁).2,
   (schwarzian_and_stress_negExpNullMap a ℏ ha v₁).2⟩

/-- The right and left Rindler wedges are disjoint in `2D` Minkowski space. -/
theorem disjoint_rightRindlerWedge_leftRindlerWedge :
    Disjoint (rightRindlerWedge : Set (ℝ × ℝ)) (leftRindlerWedge : Set (ℝ × ℝ)) := by
  rw [Set.disjoint_left]; intro p hpR hpL
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff] at hpR
  rw [SetLike.mem_coe, mem_leftRindlerWedge_iff] at hpL
  linarith

/-- Causal disconnection between `rightRindlerWedge` and `leftRindlerWedge`. -/
theorem causal_disconnection_right_left_rindler :
    ∀ p ∈ rightRindlerWedge, ∀ q ∈ leftRindlerWedge,
      ¬ TauCeti.Manifold.CausalLe TauCeti.Manifold.minkowskiTimeOrientation2 p q ∧
        ¬ TauCeti.Manifold.CausalLe TauCeti.Manifold.minkowskiTimeOrientation2 q p := by
  intro p hp q hq
  rw [mem_rightRindlerWedge_iff] at hp; rw [mem_leftRindlerWedge_iff] at hq
  exact ⟨fun hpq ↦ by linarith [(causalLe_minkowskiTimeOrientation2_mono hpq).2],
    fun hqp ↦ by linarith [(causalLe_minkowskiTimeOrientation2_mono hqp).1]⟩

private def spatialReflection2Equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (-p.1, p.2); invFun p := (-p.1, p.2)
  map_add' _ _ := Prod.ext (neg_add _ _) rfl
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

private def txSpatialReflectionEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2); invFun p := (p.1, -p.2)
  map_add' _ _ := Prod.ext rfl (neg_add _ _)
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

/-- Spatial reflection `(X_M, T_M) ↦ (-X_M, T_M)` on `2D` Minkowski space. -/
def spatialReflection2 : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  spatialReflection2Equiv.toDiffeomorph

theorem spatialReflection2_def : ⇑spatialReflection2 = fun p : ℝ × ℝ ↦ (-p.1, p.2) := by rfl

@[simp] theorem spatialReflection2_apply (p : ℝ × ℝ) :
    spatialReflection2 p = (-p.1, p.2) := by rfl

/-- Coordinate reflection `(t₁, x₁) ↦ (t₁, -x₁)` intertwining `RR1` and `LR1`. -/
def txSpatialReflection : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  txSpatialReflectionEquiv.toDiffeomorph

theorem txSpatialReflection_def : ⇑txSpatialReflection = fun p : ℝ × ℝ ↦ (p.1, -p.2) := by rfl

@[simp] theorem txSpatialReflection_apply (p : ℝ × ℝ) :
    txSpatialReflection p = (p.1, -p.2) := by rfl

private lemma mfderiv_cle_apply (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) e.toDiffeomorph p w : ℝ × ℝ) =
      e (NormedSpace.fromTangentSpace p w) := by
  change mvfderiv 𝓘(ℝ, ℝ × ℝ) (⇑e.toDiffeomorph) p w = e (NormedSpace.fromTangentSpace p w)
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  have hf : fderiv ℝ (⇑e.toDiffeomorph) p = (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    change fderiv ℝ (⇑(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) p = _
    exact (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.fderiv
  rw [hf]; rfl

/-- `spatialReflection2` is a time-orientation-preserving Minkowski isometry mapping `RR1` onto
`LR1` via `(t₁, x₁) ↦ (t₁, -x₁)`. -/
theorem spatialReflection2_right_left_rindler_isometry (a : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.minkowskiMetric2.pullbackDiffeomorph spatialReflection2 =
        TauCeti.Manifold.minkowskiMetric2 ∧
      (∀ p : ℝ × ℝ,
        (TauCeti.Manifold.minkowskiTimeOrientation2.pullbackDiffeomorph spatialReflection2 p :
          ℝ × ℝ) = (TauCeti.Manifold.minkowskiTimeOrientation2 p : ℝ × ℝ)) ∧
      (∀ p : ℝ × ℝ, spatialReflection2 p ∈ leftRindlerWedge ↔ p ∈ rightRindlerWedge) ∧
      (∀ p : ℝ × ℝ, spatialReflection2 (rightRindlerDiffeomorphTX a ha p : ℝ × ℝ) =
        (leftRindlerDiffeomorphTX a ha (txSpatialReflection p) : ℝ × ℝ)) ∧
      (conformalWedgeMetricTX (negExpNullMap a ha) (posExpNullMap a ha)).pullbackDiffeomorph
          txSpatialReflection =
        conformalWedgeMetricTX (posExpNullMap a ha) (negExpNullMap a ha) := by
  refine ⟨?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · ext p w₁ w₂
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
      TauCeti.Manifold.minkowskiMetric2_apply, TauCeti.Manifold.minkowskiMetric2_apply]
    rw [show (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) spatialReflection2 p w₁ : ℝ × ℝ) =
        (-(w₁ : ℝ × ℝ).1, (w₁ : ℝ × ℝ).2) from mfderiv_cle_apply spatialReflection2Equiv p w₁,
      show (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) spatialReflection2 p w₂ : ℝ × ℝ) =
        (-(w₂ : ℝ × ℝ).1, (w₂ : ℝ × ℝ).2) from mfderiv_cle_apply spatialReflection2Equiv p w₂]
    dsimp only; ring
  · have h := TauCeti.Manifold.mfderiv_pullbackDiffeomorph_timeOrientation
      TauCeti.Manifold.minkowskiTimeOrientation2 spatialReflection2 p
    have h' := congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (spatialReflection2 p) ↦ (v : ℝ × ℝ)) h
    rw [show (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) spatialReflection2 p _ : ℝ × ℝ) = _ from
        mfderiv_cle_apply spatialReflection2Equiv p _,
      TauCeti.Manifold.minkowskiTimeOrientation2_apply] at h'
    change (-((TauCeti.Manifold.minkowskiTimeOrientation2.pullbackDiffeomorph
        spatialReflection2 p : ℝ × ℝ).1),
      (TauCeti.Manifold.minkowskiTimeOrientation2.pullbackDiffeomorph
        spatialReflection2 p : ℝ × ℝ).2) = (0, 1) at h'
    rw [TauCeti.Manifold.minkowskiTimeOrientation2_apply]
    exact Prod.ext (by linarith [congrArg Prod.fst h']) (by linarith [congrArg Prod.snd h'])
  · rw [mem_leftRindlerWedge_iff, mem_rightRindlerWedge_iff, spatialReflection2_apply]
    dsimp only; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  · simp [spatialReflection2_apply, txSpatialReflection_apply]
  · ext p w₁ w₂
    have hw₁ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txSpatialReflection p w₁ : ℝ × ℝ) =
        ((w₁ : ℝ × ℝ).1, -(w₁ : ℝ × ℝ).2) := mfderiv_cle_apply txSpatialReflectionEquiv p w₁
    have hw₂ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) txSpatialReflection p w₂ : ℝ × ℝ) =
        ((w₂ : ℝ × ℝ).1, -(w₂ : ℝ × ℝ).2) := mfderiv_cle_apply txSpatialReflectionEquiv p w₂
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
      (rightRindler_metrics_apply a ha _ _ _).2, (leftRindler_metrics_apply a ha _ _ _).2,
      hw₁, hw₂, txSpatialReflection_apply]
    dsimp only; rw [show 2 * a * -p.2 = -2 * a * p.2 by ring]; ring

/-! ### 8. Future Milne Universe (`FM`, `Fig_5`, `Eqs. (5.1.0.33)–(5.1.0.41)`) -/

/-- Future Milne wedge `T_M - X_M > 0 ∧ T_M + X_M > 0` (`|X_M| < T_M`, `Fig_5`). -/
@[expose] def futureMilneWedge : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIoi 0) (openIntervalIoi 0)

theorem futureMilneWedge_def :
    futureMilneWedge = minkowskiWedgeOpens (openIntervalIoi 0) (openIntervalIoi 0) := by rfl

@[simp] theorem mem_futureMilneWedge_iff {p : ℝ × ℝ} :
    p ∈ futureMilneWedge ↔ 0 < p.2 - p.1 ∧ 0 < p.2 + p.1 := by
  rw [futureMilneWedge_def, mem_minkowskiWedgeOpens]; simp

theorem mem_futureMilneWedge_abs_iff {p : ℝ × ℝ} : p ∈ futureMilneWedge ↔ |p.1| < p.2 := by
  rw [mem_futureMilneWedge_iff, abs_lt]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

/-- Null diffeomorphism `(u₁, v₁) ↦ (a⁻¹ e^{a u₁}, a⁻¹ e^{a v₁})` onto `futureMilneWedge`. -/
def futureMilneDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ futureMilneWedge :=
  conformalWedgeDiffeomorphUV (posExpNullMap a ha) (posExpNullMap a ha)

theorem futureMilneDiffeomorphUV_def (a : ℝ) (ha : 0 < a) : futureMilneDiffeomorphUV a ha =
    conformalWedgeDiffeomorphUV (posExpNullMap a ha) (posExpNullMap a ha) := by rfl

@[simp] theorem coe_futureMilneDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (futureMilneDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * p.2) - a⁻¹ * Real.exp (a * p.1)) / 2,
       (a⁻¹ * Real.exp (a * p.2) + a⁻¹ * Real.exp (a * p.1)) / 2) := by
  change (conformalWedgeDiffeomorphUV (posExpNullMap a ha) (posExpNullMap a ha) p : ℝ × ℝ) = _
  simp only [coe_conformalWedgeDiffeomorphUV_apply, coe_posExpNullMap_apply]

/-- Coordinate diffeomorphism `(t₁, x₁) ↦ (X_M, T_M)` onto `futureMilneWedge`. -/
def futureMilneDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ futureMilneWedge :=
  conformalWedgeDiffeomorphTX (posExpNullMap a ha) (posExpNullMap a ha)

theorem futureMilneDiffeomorphTX_def (a : ℝ) (ha : 0 < a) : futureMilneDiffeomorphTX a ha =
    conformalWedgeDiffeomorphTX (posExpNullMap a ha) (posExpNullMap a ha) := by rfl

@[simp] theorem coe_futureMilneDiffeomorphTX_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (futureMilneDiffeomorphTX a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * (p.1 + p.2)) - a⁻¹ * Real.exp (a * (p.1 - p.2))) / 2,
       (a⁻¹ * Real.exp (a * (p.1 + p.2)) + a⁻¹ * Real.exp (a * (p.1 - p.2))) / 2) := by
  change (conformalWedgeDiffeomorphTX (posExpNullMap a ha) (posExpNullMap a ha) p : ℝ × ℝ) = _
  simp only [coe_conformalWedgeDiffeomorphTX_apply, coe_posExpNullMap_apply]

/-- `FM` metrics `ds² = -e^{a(u₁ + v₁)} du₁ dv₁ = e^{2 a t₁}(-dt₁² + dx₁²)`
(`Eqs. (5.1.0.33)–(5.1.0.35)`). -/
theorem futureMilne_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (posExpNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (a * (p.1 + p.2)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (posExpNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        Real.exp (2 * a * p.1) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) :=
  conformalWedge_exp_metrics_apply (deriv_coe_posExpNullMap a ha)
    (deriv_coe_posExpNullMap a ha) p w₁ w₂ (by ring) (by ring)

/-- `FM` is Lorentzian `(1, 1)`, causal, and has vacuum fluxes `ℏ a² / (48π)` in both sectors
(`Eq. (5.1.0.41)`). -/
theorem futureMilne_spacetime_and_stress (a ℏ u₁ v₁ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (posExpNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (posExpNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (posExpNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (posExpNullMap a ha) (posExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₁ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₁ = ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_posExpNullMap a ℏ ha u₁).2,
   (schwarzian_and_stress_posExpNullMap a ℏ ha v₁).2⟩

/-! ### 9. Past Milne Universe (`PM`, `Fig_6`, `Eqs. (5.1.0.42)–(5.1.0.47)`) -/

/-- Past Milne wedge `T_M - X_M < 0 ∧ T_M + X_M < 0` (`T_M < -|X_M|`, `Fig_6`). -/
@[expose] def pastMilneWedge : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIio 0)

theorem pastMilneWedge_def :
    pastMilneWedge = minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIio 0) := by rfl

@[simp] theorem mem_pastMilneWedge_iff {p : ℝ × ℝ} :
    p ∈ pastMilneWedge ↔ p.2 - p.1 < 0 ∧ p.2 + p.1 < 0 := by
  rw [pastMilneWedge_def, mem_minkowskiWedgeOpens]; simp

theorem mem_pastMilneWedge_abs_iff {p : ℝ × ℝ} : p ∈ pastMilneWedge ↔ p.2 < -|p.1| := by
  rw [mem_pastMilneWedge_iff, lt_neg, abs_lt]
  constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

/-- Null diffeomorphism `(u₁, v₁) ↦ (-a⁻¹ e^{-a u₁}, -a⁻¹ e^{-a v₁})` onto `pastMilneWedge`. -/
def pastMilneDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ pastMilneWedge :=
  conformalWedgeDiffeomorphUV (negExpNullMap a ha) (negExpNullMap a ha)

theorem pastMilneDiffeomorphUV_def (a : ℝ) (ha : 0 < a) : pastMilneDiffeomorphUV a ha =
    conformalWedgeDiffeomorphUV (negExpNullMap a ha) (negExpNullMap a ha) := by rfl

@[simp] theorem coe_pastMilneDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (pastMilneDiffeomorphUV a ha p : ℝ × ℝ) =
      (((-a⁻¹ * Real.exp (-a * p.2)) - (-a⁻¹ * Real.exp (-a * p.1))) / 2,
       ((-a⁻¹ * Real.exp (-a * p.2)) + (-a⁻¹ * Real.exp (-a * p.1))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negExpNullMap a ha) (negExpNullMap a ha) p : ℝ × ℝ) = _
  simp only [coe_conformalWedgeDiffeomorphUV_apply, coe_negExpNullMap_apply]

/-- Coordinate diffeomorphism `(t₁, x₁) ↦ (X_M, T_M)` onto `pastMilneWedge`. -/
def pastMilneDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ pastMilneWedge :=
  conformalWedgeDiffeomorphTX (negExpNullMap a ha) (negExpNullMap a ha)

theorem pastMilneDiffeomorphTX_def (a : ℝ) (ha : 0 < a) : pastMilneDiffeomorphTX a ha =
    conformalWedgeDiffeomorphTX (negExpNullMap a ha) (negExpNullMap a ha) := by rfl

@[simp] theorem coe_pastMilneDiffeomorphTX_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (pastMilneDiffeomorphTX a ha p : ℝ × ℝ) =
      (((-a⁻¹ * Real.exp (-a * (p.1 + p.2))) - (-a⁻¹ * Real.exp (-a * (p.1 - p.2)))) / 2,
       ((-a⁻¹ * Real.exp (-a * (p.1 + p.2))) + (-a⁻¹ * Real.exp (-a * (p.1 - p.2)))) / 2) := by
  change (conformalWedgeDiffeomorphTX (negExpNullMap a ha) (negExpNullMap a ha) p : ℝ × ℝ) = _
  simp only [coe_conformalWedgeDiffeomorphTX_apply, coe_negExpNullMap_apply]

/-- `PM` metrics `ds² = -e^{-a(u₁ + v₁)} du₁ dv₁ = e^{-2 a t₁}(-dt₁² + dx₁²)`
(`Eqs. (5.1.0.42)–(5.1.0.43)`). -/
theorem pastMilne_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negExpNullMap a ha) (negExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (-a * (p.1 + p.2)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negExpNullMap a ha) (negExpNullMap a ha) p w₁ w₂ =
        Real.exp (-2 * a * p.1) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) :=
  conformalWedge_exp_metrics_apply (deriv_coe_negExpNullMap a ha)
    (deriv_coe_negExpNullMap a ha) p w₁ w₂ (by ring) (by ring)

/-- `PM` is Lorentzian `(1, 1)`, causal, and has vacuum fluxes `ℏ a² / (48π)` in both sectors
(`Eq. (5.1.0.47)`). -/
theorem pastMilne_spacetime_and_stress (a ℏ u₁ v₁ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negExpNullMap a ha) (negExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negExpNullMap a ha) (negExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negExpNullMap a ha) (negExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negExpNullMap a ha) (negExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₁ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₁ = ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_negExpNullMap a ℏ ha u₁).2,
   (schwarzian_and_stress_negExpNullMap a ℏ ha v₁).2⟩

end Papers.arxiv_2607_26693

end
