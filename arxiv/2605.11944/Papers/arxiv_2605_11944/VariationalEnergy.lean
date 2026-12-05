module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_11944.TiltingOperators

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Score-Free Quadratic Tilting Energy and Gauge Uniqueness

This module formalizes in Lean with standard axioms Proposition `prop:energy_wellposed` (existence
of globally Lipschitz minimizers, Pythagorean decomposition, uniqueness modulo constant gauge
`(a + c, b - c)`, and identification of Schrödinger potential time-derivatives) from
`arXiv:2605.11944` (Section 4.2 and Appendix D). Block coordinate descent convergence and
weighted conditional flow matching / covariance updates live in
`Papers.«arxiv-2605.11944».WeightedFlowMatching`.

## Main declarations

- `Papers.«arxiv-2605.11944».tiltingEnergy`,
  `Papers.«arxiv-2605.11944».weakTiltingEnergy`,
  `Papers.«arxiv-2605.11944».tiltingEnergy_eq_weakTiltingEnergy`.
- `Papers.«arxiv-2605.11944».canonicalRateA`,
  `Papers.«arxiv-2605.11944».canonicalRateB`,
  `Papers.«arxiv-2605.11944».canonicalRate_solves_normal_eq`,
  `Papers.«arxiv-2605.11944».canonicalRate_lipschitz_of_c1`.
- `Papers.«arxiv-2605.11944».weakTiltingEnergy_sub_eq_sq`,
  `Papers.«arxiv-2605.11944».weakTiltingEnergy_minimal_iff_gauge`,
  `Papers.«arxiv-2605.11944».tiltingEnergy_minimal_lipschitz_iff_gauge`,
  `Papers.«arxiv-2605.11944».potential_rates_eq_canonicalRate_add_gauge`.

## Source correspondence

- `main.tex`: Section 4.2 (`\eqref{eq:schrod-form-path}`,
  `\eqref{eq:def-a-b-path}`, `\eqref{eq:energy-ab}`, `\label{prop:energy_wellposed}`),
  Appendix D (optimality conditions, existence and uniqueness modulo constant gauge `(a + c,
  b - c)`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private lemma fstOnE {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ f z.1) (Ω.carrier ×ˢ Ω.carrier) :=
  hf.comp continuousOn_fst fun _ hz ↦ hz.1
private lemma sndOnE {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ f z.2) (Ω.carrier ×ˢ Ω.carrier) :=
  hf.comp continuousOn_snd fun _ hz ↦ hz.2
private lemma intOnProdE {d : ℕ} (Ω : CompactStateSpace d) {F : Euclid d × Euclid d → ℝ}
    (hF : ContinuousOn F (Ω.carrier ×ˢ Ω.carrier)) :
    IntegrableOn F (Ω.carrier ×ˢ Ω.carrier) volume :=
  hF.integrableOn_compact (Ω.isCompact.prod Ω.isCompact)

/-- Nearest-point metric projection onto `Ω.carrier`. -/
def projCarrier {d : ℕ} (Ω : CompactStateSpace d) (x : Euclid d) : Ω.carrier :=
  let h := exists_norm_eq_iInf_of_complete_convex Ω.nonempty Ω.isCompact.isComplete Ω.convex x
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma projCarrier_eq_self {d : ℕ} (Ω : CompactStateSpace d) {x : Euclid d}
    (hx : x ∈ Ω.carrier) : (projCarrier Ω x : Euclid d) = x := by
  have hspec := (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex Ω.nonempty Ω.isCompact.isComplete Ω.convex x)).2
  have hle : (⨅ w : Ω.carrier, ‖x - w‖) ≤ 0 := by
    have : Nonempty Ω.carrier := Ω.nonempty.to_subtype
    exact (ciInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨x, hx⟩).trans_eq (by simp)
  have h0 : ‖x - (projCarrier Ω x : Euclid d)‖ = 0 :=
    le_antisymm (hspec.trans_le hle) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Lipschitz constant `1` for the metric projection `projCarrier Ω`. -/
lemma lipschitzWith_projCarrier {d : ℕ} (Ω : CompactStateSpace d) :
    LipschitzWith 1 (fun x ↦ (projCarrier Ω x : Euclid d)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  let v₁ : Euclid d := projCarrier Ω x₁; let v₂ : Euclid d := projCarrier Ω x₂
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero Ω.convex (projCarrier Ω x₁).2).mp
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex Ω.nonempty
      Ω.isCompact.isComplete Ω.convex x₁)).2 v₂ (projCarrier Ω x₂).2
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero Ω.convex (projCarrier Ω x₂).2).mp
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex Ω.nonempty
      Ω.isCompact.isComplete Ω.convex x₂)).2 v₁ (projCarrier Ω x₁).2
  have hid : ‖v₁ - v₂‖ ^ 2 = ⟪x₁ - x₂, v₁ - v₂⟫_ℝ + ⟪x₁ - v₁, v₂ - v₁⟫_ℝ +
      ⟪x₂ - v₂, v₁ - v₂⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪x₁ - v₁, v₂ - v₁⟫_ℝ = -⟪x₁ - v₁, v₁ - v₂⟫_ℝ by rw [← inner_neg_right, neg_sub],
      show ⟪x₁ - x₂, v₁ - v₂⟫_ℝ + -⟪x₁ - v₁, v₁ - v₂⟫_ℝ + ⟪x₂ - v₂, v₁ - v₂⟫_ℝ =
        (⟪x₁ - x₂, v₁ - v₂⟫_ℝ - ⟪x₁ - v₁, v₁ - v₂⟫_ℝ) + ⟪x₂ - v₂, v₁ - v₂⟫_ℝ by ring,
      ← inner_sub_left, ← inner_add_left]
    exact congrArg (⟪·, v₁ - v₂⟫_ℝ) (by abel)
  have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖x₁ - x₂‖ * ‖v₁ - v₂‖ := by
    have hle : ‖v₁ - v₂‖ ^ 2 ≤ ⟪x₁ - x₂, v₁ - v₂⟫_ℝ := by linarith
    rw [sq] at hle; exact hle.trans (real_inner_le_norm _ _)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rcases eq_or_lt_of_le (norm_nonneg (v₁ - v₂)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right hsq hpos

section TiltingEnergy
variable {d : ℕ} {Ω : CompactStateSpace d} (C : PositiveCouplingOn Ω)

/-- Score-free quadratic tilting energy
`J(a, b) = ∫_{Ω×Ω} (a(x) + b(y))² π(x, y) - 2 ∫_Ω ⟪∇a, u⟫ μ - 2 ∫_Ω ⟪∇b, v⟫ ν`. -/
def tiltingEnergy (u v : Euclid d → Euclid d) (a b : Euclid d → ℝ) : ℝ :=
  (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2) ^ 2 * C.π z) -
    2 * (∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * C.μ x) -
    2 * ∫ y in Ω.carrier, ⟪gradient b y, v y⟫_ℝ * C.ν y
/-- Unfolding identity for `tiltingEnergy`. -/
theorem tiltingEnergy_def (u v : Euclid d → Euclid d) (a b : Euclid d → ℝ) :
    tiltingEnergy C u v a b =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2) ^ 2 * C.π z) -
        2 * (∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * C.μ x) -
        2 * ∫ y in Ω.carrier, ⟪gradient b y, v y⟫_ℝ * C.ν y := rfl

/-- Weak form of the quadratic tilting energy
`J_weak(a, b) = ∫_{Ω×Ω} (a(x) + b(y))² π(x, y) - 2 ∫_Ω a ζ μ - 2 ∫_Ω b η ν`. -/
def weakTiltingEnergy (ζ η a b : Euclid d → ℝ) : ℝ :=
  (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2) ^ 2 * C.π z) -
    2 * (∫ x in Ω.carrier, a x * ζ x * C.μ x) -
    2 * ∫ y in Ω.carrier, b y * η y * C.ν y
/-- Unfolding identity for `weakTiltingEnergy`. -/
theorem weakTiltingEnergy_def (ζ η a b : Euclid d → ℝ) :
    weakTiltingEnergy C ζ η a b =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2) ^ 2 * C.π z) -
        2 * (∫ x in Ω.carrier, a x * ζ x * C.μ x) -
        2 * ∫ y in Ω.carrier, b y * η y * C.ν y := rfl

/-- **Equivalence of `tiltingEnergy` and `weakTiltingEnergy`** for globally Lipschitz `(a, b)` via
zero-flux Lipschitz integration by parts. -/
theorem tiltingEnergy_eq_weakTiltingEnergy {u v : Euclid d → Euclid d} {a b : Euclid d → ℝ}
    {Ka Kb : ℝ≥0} (hμ : ContDiff ℝ 1 C.μ) (hν : ContDiff ℝ 1 C.ν)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_tan : ∀ x ∈ frontier Ω.carrier,
      u x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    (hv_tan : ∀ y ∈ frontier Ω.carrier,
      v y ∈ tangentConeAt ℝ≥0 Ω.carrier y ∧ -v y ∈ tangentConeAt ℝ≥0 Ω.carrier y)
    (ha : LipschitzWith Ka a) (hb : LipschitzWith Kb b) :
    tiltingEnergy C u v a b =
      weakTiltingEnergy C (continuityRate C.μ u) (continuityRate C.ν v) a b := by
  have ha_eq : ∫ x in Ω.carrier, a x * continuityRate C.μ u x * C.μ x =
      ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * C.μ x := by
    have hcongr : ∫ x in Ω.carrier, a x * continuityRate C.μ u x * C.μ x =
        ∫ x in Ω.carrier, a x * (-divergence (fun z ↦ C.μ z • u z) x) :=
      setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        rw [continuityRate_def]; field_simp [(C.μ_pos x hx).ne']
    exact hcongr.trans (integration_by_parts_lipschitz Ω hμ hu hu_tan ha)
  have hb_eq : ∫ y in Ω.carrier, b y * continuityRate C.ν v y * C.ν y =
      ∫ y in Ω.carrier, ⟪gradient b y, v y⟫_ℝ * C.ν y := by
    have hcongr : ∫ y in Ω.carrier, b y * continuityRate C.ν v y * C.ν y =
        ∫ y in Ω.carrier, b y * (-divergence (fun z ↦ C.ν z • v z) y) :=
      setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
        rw [continuityRate_def]; field_simp [(C.ν_pos y hy).ne']
    exact hcongr.trans (integration_by_parts_lipschitz Ω hν hv hv_tan hb)
  rw [tiltingEnergy, weakTiltingEnergy, ha_eq, hb_eq]

/-- Deflated Banach contraction map on `C(Ω.carrier, ℝ)` for the centered normal equations. -/
def deflatedStep (ζ η : Euclid d → ℝ) : C(Ω.carrier, ℝ) → C(Ω.carrier, ℝ) :=
  let hdoeb := exists_doeblin_const C
  let α := Classical.choose hdoeb
  let g0 : Euclid d → ℝ := fun y ↦ η y - tiltingOpS C ζ y
  let g_cent : Euclid d → ℝ := fun y ↦ g0 y - ∫ z in Ω.carrier, g0 z * C.ν z
  fun f ↦
    let f_ext : Euclid d → ℝ := fun y ↦ f (projCarrier Ω y)
    let k0 : Euclid d → ℝ := fun x ↦ tiltingOpT C f_ext x - α * ∫ z in Ω.carrier, f_ext z * C.ν z
    have hc_f : ContinuousOn f_ext Ω.carrier :=
      (f.continuous.comp (continuous_induced_rng.mpr
        (lipschitzWith_projCarrier Ω).continuous)).continuousOn
    have hc_k0 : ContinuousOn k0 Ω.carrier :=
      (continuousOn_tiltingOpT C hc_f).sub continuousOn_const
    let raw : Euclid d → ℝ :=
      let _ := Classical.propDecidable
      fun y ↦ (if ContinuousOn ζ Ω.carrier ∧ ContinuousOn η Ω.carrier then g_cent y else 0) +
        tiltingOpS C k0 y
    have hc_raw : ContinuousOn raw Ω.carrier := by
      classical
      have hc_g : ContinuousOn (fun y ↦
          let _ := Classical.propDecidable
          if ContinuousOn ζ Ω.carrier ∧ ContinuousOn η Ω.carrier then g_cent y else 0)
          Ω.carrier := by
        split_ifs with h
        · exact (h.2.sub (continuousOn_tiltingOpS C h.1)).sub continuousOn_const
        · exact continuousOn_const
      exact hc_g.add (continuousOn_tiltingOpS C hc_k0)
    ⟨fun y : Ω.carrier ↦ raw y, hc_raw.comp_continuous continuous_subtype_val fun y ↦ y.2⟩

private lemma deflatedStep_apply (ζ η : Euclid d → ℝ) (f : C(Ω.carrier, ℝ)) (y : Ω.carrier) :
    deflatedStep C ζ η f y =
      let _ := Classical.propDecidable
      let α := Classical.choose (exists_doeblin_const C)
      let g0 : Euclid d → ℝ := fun z ↦ η z - tiltingOpS C ζ z
      let g_cent : Euclid d → ℝ := fun z ↦ g0 z - ∫ w in Ω.carrier, g0 w * C.ν w
      (if ContinuousOn ζ Ω.carrier ∧ ContinuousOn η Ω.carrier then g_cent y else 0) +
        tiltingOpS C (fun x ↦ tiltingOpT C (fun z ↦ f (projCarrier Ω z)) x -
          α * ∫ z in Ω.carrier, f (projCarrier Ω z) * C.ν z) y := rfl

/-- Contraction bound for `deflatedStep` under the Doeblin minorization constant `α ∈ (0, 1]`. -/
lemma contractingWith_deflatedStep (ζ η : Euclid d → ℝ) :
    let α := Classical.choose (exists_doeblin_const C)
    let hα := (Classical.choose_spec (exists_doeblin_const C)).1
    let : CompactSpace Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
    ContractingWith ⟨1 - α, sub_nonneg.mpr hα.2⟩ (deflatedStep C ζ η) := by
  intro α hα
  have hmin := (Classical.choose_spec (exists_doeblin_const C)).2.1
  let : CompactSpace Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
  let : Nonempty Ω.carrier := Ω.nonempty.to_subtype
  refine ⟨by change 1 - α < 1; linarith [hα.1], LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
  refine (ContinuousMap.dist_le (mul_nonneg (sub_nonneg.mpr hα.2) dist_nonneg)).mpr fun y ↦ ?_
  let d_ext : Euclid d → ℝ := fun z ↦ f₁ (projCarrier Ω z) - f₂ (projCarrier Ω z)
  have hproj_sub : Continuous (projCarrier Ω) :=
    continuous_induced_rng.mpr (lipschitzWith_projCarrier Ω).continuous
  have hd_cont : Continuous d_ext := (f₁.continuous.sub f₂.continuous).comp hproj_sub
  have hd_le : ∀ z, |d_ext z| ≤ dist f₁ f₂ := fun z ↦ by
    change dist (f₁ (projCarrier Ω z)) (f₂ (projCarrier Ω z)) ≤ dist f₁ f₂
    exact ContinuousMap.dist_apply_le_dist (projCarrier Ω z)
  let dk : Euclid d → ℝ := fun x ↦ tiltingOpT C d_ext x - α * ∫ z in Ω.carrier, d_ext z * C.ν z
  have hdk_cont : ContinuousOn dk Ω.carrier :=
    (continuousOn_tiltingOpT C hd_cont.continuousOn).sub continuousOn_const
  have hdk_le : ∀ x ∈ Ω.carrier, |dk x| ≤ (1 - α) * dist f₁ f₂ := fun x hx ↦
    abs_deflated_tiltingOpT_le C (fun u hu v hv ↦ (hmin u hu v hv).1)
      (hd_cont.continuousOn.aestronglyMeasurable Ω.measurableSet)
      (fun z _ ↦ hd_le z) hx
  have hsub_s : (deflatedStep C ζ η f₁ y - deflatedStep C ζ η f₂ y) = tiltingOpS C dk y := by
    have hint1_f (f : C(Ω.carrier, ℝ)) (x : Euclid d) (hx : x ∈ Ω.carrier) :
        IntegrableOn (fun z ↦ f (projCarrier Ω z) * condYGivenX C x z) Ω.carrier volume :=
      (((f.continuous.comp hproj_sub).continuousOn).mul
        (continuousOn_condYGivenX_snd C hx)).integrableOn_compact Ω.isCompact
    have hint2_f (f : C(Ω.carrier, ℝ)) :
        IntegrableOn (fun z ↦ f (projCarrier Ω z) * C.ν z) Ω.carrier volume :=
      (((f.continuous.comp hproj_sub).continuousOn).mul C.ν_cont).integrableOn_compact Ω.isCompact
    have hdk_eq : ∀ x ∈ Ω.carrier, dk x * condXGivenY C x y =
        (tiltingOpT C (fun z ↦ f₁ (projCarrier Ω z)) x -
          α * ∫ z in Ω.carrier, f₁ (projCarrier Ω z) * C.ν z) * condXGivenY C x y -
        (tiltingOpT C (fun z ↦ f₂ (projCarrier Ω z)) x -
          α * ∫ z in Ω.carrier, f₂ (projCarrier Ω z) * C.ν z) * condXGivenY C x y := fun x hx ↦ by
      have ht : tiltingOpT C d_ext x = tiltingOpT C (fun z ↦ f₁ (projCarrier Ω z)) x -
          tiltingOpT C (fun z ↦ f₂ (projCarrier Ω z)) x := by
        simp_rw [tiltingOpT_def]
        rw [← integral_sub (hint1_f f₁ x hx) (hint1_f f₂ x hx)]
        exact setIntegral_congr_fun Ω.measurableSet fun z _ ↦ by dsimp [d_ext]; ring
      have hn : ∫ z in Ω.carrier, d_ext z * C.ν z =
          (∫ z in Ω.carrier, f₁ (projCarrier Ω z) * C.ν z) -
            ∫ z in Ω.carrier, f₂ (projCarrier Ω z) * C.ν z := by
        rw [← integral_sub (hint2_f f₁) (hint2_f f₂)]
        exact setIntegral_congr_fun Ω.measurableSet fun z _ ↦ by dsimp [d_ext]; ring
      dsimp only [dk]; rw [ht, hn]; ring
    have hs_int (f : C(Ω.carrier, ℝ)) : IntegrableOn
        (fun x ↦ (tiltingOpT C (fun z ↦ f (projCarrier Ω z)) x -
          α * ∫ z in Ω.carrier, f (projCarrier Ω z) * C.ν z) * condXGivenY C x y)
        Ω.carrier volume :=
      ((((continuousOn_tiltingOpT C (f.continuous.comp hproj_sub).continuousOn).sub
        continuousOn_const).mul (continuousOn_condYGivenX_snd C.symm y.2)).integrableOn_compact
        Ω.isCompact)
    rw [deflatedStep_apply, deflatedStep_apply, add_sub_add_left_eq_sub]
    simp_rw [tiltingOpS_def]
    rw [← integral_sub (hs_int f₁) (hs_int f₂)]
    exact setIntegral_congr_fun Ω.measurableSet fun x hx ↦ (hdk_eq x hx).symm
  rw [Real.dist_eq, hsub_s, tiltingOpS_def]
  calc |∫ x in Ω.carrier, dk x * condXGivenY C x y|
      ≤ ∫ x in Ω.carrier, |dk x * condXGivenY C x y| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ω.carrier, ((1 - α) * dist f₁ f₂) * condXGivenY C x y :=
        setIntegral_mono_on
          ((hdk_cont.mul (continuousOn_condYGivenX_snd C.symm y.2)).integrableOn_compact
            Ω.isCompact).abs
          (((continuousOn_condYGivenX_snd C.symm y.2).integrableOn_compact Ω.isCompact).const_mul _)
          Ω.measurableSet fun x hx ↦ by
            rw [abs_mul, abs_of_pos (condXGivenY_pos C hx y.2)]
            exact mul_le_mul_of_nonneg_right (hdk_le x hx) (condXGivenY_pos C hx y.2).le
    _ = ((1 - α) * dist f₁ f₂) := by
        rw [integral_const_mul, integral_condXGivenY_eq_one C y.2, mul_one]

/-- Canonical `ν`-centered tilting rate `b` solving `a + T b = ζ, b + S a = η` on `Ω.carrier`. -/
def canonicalRateB (ζ η : Euclid d → ℝ) (y : Euclid d) : ℝ :=
  let : CompactSpace Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
  let : Nonempty Ω.carrier := Ω.nonempty.to_subtype
  ContractingWith.fixedPoint (deflatedStep C ζ η) (contractingWith_deflatedStep C ζ η)
    (projCarrier Ω y)
/-- Unfolding identity for `canonicalRateB`. -/
theorem canonicalRateB_def (ζ η : Euclid d → ℝ) (y : Euclid d) :
    canonicalRateB C ζ η y =
      let : CompactSpace Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
      let : Nonempty Ω.carrier := Ω.nonempty.to_subtype
      ContractingWith.fixedPoint (deflatedStep C ζ η) (contractingWith_deflatedStep C ζ η)
        (projCarrier Ω y) := rfl

/-- Canonical tilting rate `a` paired with the `ν`-centered `canonicalRateB C ζ η`. -/
def canonicalRateA (ζ η : Euclid d → ℝ) (x : Euclid d) : ℝ :=
  ζ (projCarrier Ω x) - tiltingOpT C (canonicalRateB C ζ η) (projCarrier Ω x)
/-- Unfolding identity for `canonicalRateA`. -/
theorem canonicalRateA_def (ζ η : Euclid d → ℝ) (x : Euclid d) :
    canonicalRateA C ζ η x =
      ζ (projCarrier Ω x) - tiltingOpT C (canonicalRateB C ζ η) (projCarrier Ω x) := rfl

/-- Continuity of `canonicalRateB` on `Euclid d`. -/
theorem continuous_canonicalRateB (ζ η : Euclid d → ℝ) : Continuous (canonicalRateB C ζ η) := by
  let : CompactSpace Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
  let : Nonempty Ω.carrier := Ω.nonempty.to_subtype
  exact (ContractingWith.fixedPoint (deflatedStep C ζ η)
    (contractingWith_deflatedStep C ζ η)).continuous.comp
    (continuous_induced_rng.mpr (lipschitzWith_projCarrier Ω).continuous)

/-- Continuity of `canonicalRateA` on `Euclid d` for continuous `ζ` on `Ω.carrier`. -/
theorem continuous_canonicalRateA {ζ η : Euclid d → ℝ} (hζ : ContinuousOn ζ Ω.carrier) :
    Continuous (canonicalRateA C ζ η) := by
  have hproj_cont : Continuous (fun x ↦ (projCarrier Ω x : Euclid d)) :=
    (lipschitzWith_projCarrier Ω).continuous
  exact (hζ.comp_continuous hproj_cont fun x ↦ (projCarrier Ω x).2).sub
    ((continuousOn_tiltingOpT C (continuous_canonicalRateB C ζ η).continuousOn).comp_continuous
      hproj_cont fun x ↦ (projCarrier Ω x).2)

/-- **Existence of centered continuous normal-equation solution**: under marginal rate
compatibility `∫ ζ μ = ∫ η ν`, `(canonicalRateA C ζ η, canonicalRateB C ζ η)` solves
`a + T b = ζ` and `b + S a = η` on `Ω.carrier` with `∫ b ν = 0`. -/
theorem canonicalRate_solves_normal_eq {ζ η : Euclid d → ℝ}
    (hζ : ContinuousOn ζ Ω.carrier) (hη : ContinuousOn η Ω.carrier)
    (hcompat : ∫ x in Ω.carrier, ζ x * C.μ x = ∫ y in Ω.carrier, η y * C.ν y) :
    (∫ y in Ω.carrier, canonicalRateB C ζ η y * C.ν y = 0) ∧
      (∀ x ∈ Ω.carrier,
        canonicalRateA C ζ η x + tiltingOpT C (canonicalRateB C ζ η) x = ζ x) ∧
      (∀ y ∈ Ω.carrier,
        canonicalRateB C ζ η y + tiltingOpS C (canonicalRateA C ζ η) y = η y) := by
  have : CompactSpace Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
  have : Nonempty Ω.carrier := Ω.nonempty.to_subtype
  have hfp := ContractingWith.fixedPoint_isFixedPt (f := deflatedStep C ζ η)
    (contractingWith_deflatedStep C ζ η)
  set α := Classical.choose (exists_doeblin_const C)
  have hα_pos : 0 < α := (Classical.choose_spec (exists_doeblin_const C)).1.1
  set b0 := canonicalRateB C ζ η
  have hb0_cont : ContinuousOn b0 Ω.carrier := (continuous_canonicalRateB C ζ η).continuousOn
  obtain ⟨Mb, hMb⟩ := Ω.isCompact.exists_bound_of_continuousOn hb0_cont
  have hb0_bdd : ∀ y ∈ Ω.carrier, |b0 y| ≤ Mb := fun y hy ↦ by
    rw [← Real.norm_eq_abs]; exact hMb y hy
  obtain ⟨Mζ, hMζ⟩ := Ω.isCompact.exists_bound_of_continuousOn hζ
  have hg_int_zero : ∫ y in Ω.carrier, (η y - tiltingOpS C ζ y) * C.ν y = 0 := by
    have h1 : IntegrableOn (fun y ↦ η y * C.ν y) Ω.carrier volume :=
      (hη.mul C.ν_cont).integrableOn_compact Ω.isCompact
    have h2 : IntegrableOn (fun y ↦ tiltingOpS C ζ y * C.ν y) Ω.carrier volume :=
      ((continuousOn_tiltingOpS C hζ).mul C.ν_cont).integrableOn_compact Ω.isCompact
    rw [show (fun y ↦ (η y - tiltingOpS C ζ y) * C.ν y) =
      fun y ↦ η y * C.ν y - tiltingOpS C ζ y * C.ν y by ext y; ring, integral_sub h1 h2,
      integral_tiltingOpS_mul_ν C (hζ.aestronglyMeasurable Ω.measurableSet)
        (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hMζ x hx), hcompat, sub_self]
  let k0 : Euclid d → ℝ := fun x ↦ tiltingOpT C b0 x - α * ∫ z in Ω.carrier, b0 z * C.ν z
  have hk0_cont : ContinuousOn k0 Ω.carrier := (continuousOn_tiltingOpT C hb0_cont).sub
    continuousOn_const
  obtain ⟨Mk, hMk⟩ := Ω.isCompact.exists_bound_of_continuousOn hk0_cont
  have hb0_eq : ∀ y ∈ Ω.carrier, b0 y = (η y - tiltingOpS C ζ y) + tiltingOpS C k0 y := by
    intro y hy
    have hval := congrArg (fun f : C(Ω.carrier, ℝ) ↦ f ⟨y, hy⟩) hfp.symm
    have hp : projCarrier Ω y = ⟨y, hy⟩ := Subtype.ext (projCarrier_eq_self Ω hy)
    dsimp only [b0, canonicalRateB]; rw [hp, hval, deflatedStep_apply]
    dsimp only
    classical
    split_ifs with h
    · rw [hg_int_zero, sub_zero]; congr 1
    · exact False.elim (h ⟨hζ, hη⟩)
  have hcent : ∫ y in Ω.carrier, b0 y * C.ν y = 0 := by
    have h1 : ∫ y in Ω.carrier, b0 y * C.ν y =
        (∫ y in Ω.carrier, (η y - tiltingOpS C ζ y) * C.ν y) +
          ∫ y in Ω.carrier, tiltingOpS C k0 y * C.ν y := by
      have hi1 : IntegrableOn (fun y ↦ (η y - tiltingOpS C ζ y) * C.ν y) Ω.carrier volume :=
        ((hη.sub (continuousOn_tiltingOpS C hζ)).mul C.ν_cont).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun y ↦ tiltingOpS C k0 y * C.ν y) Ω.carrier volume :=
        ((continuousOn_tiltingOpS C hk0_cont).mul C.ν_cont).integrableOn_compact Ω.isCompact
      have hadd := integral_add hi1 hi2
      change (∫ y in Ω.carrier, ((η y - tiltingOpS C ζ y) * C.ν y + tiltingOpS C k0 y * C.ν y)) =
          (∫ y in Ω.carrier, (η y - tiltingOpS C ζ y) * C.ν y) +
          (∫ y in Ω.carrier, tiltingOpS C k0 y * C.ν y) at hadd
      rw [← hadd]
      exact setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by rw [hb0_eq y hy, add_mul]
    have h2 : ∫ y in Ω.carrier, tiltingOpS C k0 y * C.ν y =
        (1 - α) * ∫ y in Ω.carrier, b0 y * C.ν y := by
      rw [integral_tiltingOpS_mul_ν C (hk0_cont.aestronglyMeasurable Ω.measurableSet)
        (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hMk x hx)]
      have ht1 : IntegrableOn (fun x ↦ tiltingOpT C b0 x * C.μ x) Ω.carrier volume :=
        ((continuousOn_tiltingOpT C hb0_cont).mul C.μ_cont).integrableOn_compact Ω.isCompact
      have ht2 : IntegrableOn (fun x ↦ (α * ∫ z in Ω.carrier, b0 z * C.ν z) * C.μ x)
          Ω.carrier volume := C.integrable_μ.const_mul _
      rw [show (fun x ↦ k0 x * C.μ x) = fun x ↦ tiltingOpT C b0 x * C.μ x -
        (α * ∫ z in Ω.carrier, b0 z * C.ν z) * C.μ x by ext x; dsimp [k0]; ring,
        integral_sub ht1 ht2,
        integral_tiltingOpT_mul_μ C (hb0_cont.aestronglyMeasurable Ω.measurableSet) hb0_bdd,
        integral_const_mul, C.μ_mass_one, mul_one]; ring
    rw [hg_int_zero, zero_add, h2] at h1
    have hmul0 : α * ∫ y in Ω.carrier, b0 y * C.ν y = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hα_pos.ne'
  refine ⟨hcent, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [canonicalRateA]; rw [projCarrier_eq_self Ω hx]; ring
  · have hk0_eq : ∀ x, k0 x = tiltingOpT C b0 x := fun x ↦ by
      dsimp only [k0]; rw [hcent, mul_zero, sub_zero]
    have ha_on : ∀ x ∈ Ω.carrier, canonicalRateA C ζ η x = ζ x - tiltingOpT C b0 x := fun x hx ↦ by
      dsimp only [canonicalRateA]; rw [projCarrier_eq_self Ω hx]
    have hsa : tiltingOpS C (canonicalRateA C ζ η) y = tiltingOpS C ζ y - tiltingOpS C k0 y := by
      have hi1 : IntegrableOn (fun x ↦ ζ x * condXGivenY C x y) Ω.carrier volume :=
        (hζ.mul (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun x ↦ k0 x * condXGivenY C x y) Ω.carrier volume :=
        (hk0_cont.mul (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
      have hsub := integral_sub hi1 hi2
      change (∫ x in Ω.carrier, (ζ x * condXGivenY C x y - k0 x * condXGivenY C x y)) =
          (∫ x in Ω.carrier, ζ x * condXGivenY C x y) -
          (∫ x in Ω.carrier, k0 x * condXGivenY C x y) at hsub
      rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def, ← hsub]
      exact setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by rw [ha_on x hx, hk0_eq x, sub_mul]
    rw [hb0_eq y hy, hsa]; ring

/-- **Lipschitz regularity of `tiltingOpT`** on `Ω.carrier` when `C.π` and `C.μ` are `C¹`. -/
theorem lipschitzOnWith_tiltingOpT_of_c1 {b : Euclid d → ℝ} {M : ℝ}
    (hπ : ContDiff ℝ 1 C.π) (hμ : ContDiff ℝ 1 C.μ)
    (hb_meas : AEStronglyMeasurable b Ω.vol) (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K (tiltingOpT C b) Ω.carrier := by
  obtain ⟨Dπ, hDπ⟩ := (Ω.isCompact.prod Ω.isCompact).exists_bound_of_continuousOn
    (hπ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Dμ, hDμ⟩ := Ω.isCompact.exists_bound_of_continuousOn
    (hμ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Mπ, hMπ⟩ := (Ω.isCompact.prod Ω.isCompact).exists_bound_of_continuousOn C.π_cont
  obtain ⟨Mμ, hMμ⟩ := Ω.isCompact.exists_bound_of_continuousOn C.μ_cont
  obtain ⟨x₀, hx₀, hmin_μ⟩ := Ω.isCompact.exists_isMinOn Ω.nonempty C.μ_cont
  set mμ := C.μ x₀
  have hmμ_pos : 0 < mμ := C.μ_pos x₀ hx₀
  have hLπ : LipschitzOnWith (Real.toNNReal (max Dπ 0)) C.π (Ω.carrier ×ˢ Ω.carrier) :=
    (Ω.convex.prod Ω.convex).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z _ ↦ (hπ.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right Dπ 0)]
        exact (hDπ z hz).trans (le_max_left Dπ 0))
  have hLμ : LipschitzOnWith (Real.toNNReal (max Dμ 0)) C.μ Ω.carrier :=
    Ω.convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ ↦ (hμ.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right Dμ 0)]
        exact (hDμ x hx).trans (le_max_left Dμ 0))
  set Lc : ℝ := (max Dπ 0 * max Mμ 0 + max Mπ 0 * max Dμ 0) / (mμ * mμ)
  have hLc_nn : 0 ≤ Lc := by positivity
  set K_real : ℝ := max M 0 * Lc * Ω.vol.real Set.univ
  refine ⟨Real.toNNReal K_real, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hT_sub : tiltingOpT C b x₁ - tiltingOpT C b x₂ =
      ∫ y in Ω.carrier, (b y * condYGivenX C x₁ y - b y * condYGivenX C x₂ y) := by
    have hi1 := integrable_mul_contOn hb_meas hb_bdd (continuousOn_condYGivenX_snd C hx₁)
    have hi2 := integrable_mul_contOn hb_meas hb_bdd (continuousOn_condYGivenX_snd C hx₂)
    exact (integral_sub hi1 hi2).symm.trans (setIntegral_congr_fun Ω.measurableSet fun y _ ↦ rfl)
  rw [Real.coe_toNNReal K_real (by positivity), Real.dist_eq, hT_sub]
  have hcond_lip : ∀ y ∈ Ω.carrier,
      |condYGivenX C x₁ y - condYGivenX C x₂ y| ≤ Lc * dist x₁ x₂ := fun y hy ↦ by
    have hμ₁ : mμ ≤ C.μ x₁ := isMinOn_iff.mp hmin_μ x₁ hx₁
    have hμ₂ : mμ ≤ C.μ x₂ := isMinOn_iff.mp hmin_μ x₂ hx₂
    have hμ₁_pos : 0 < C.μ x₁ := lt_of_lt_of_le hmμ_pos hμ₁
    have hμ₂_pos : 0 < C.μ x₂ := lt_of_lt_of_le hmμ_pos hμ₂
    have hπ_d : |C.π (x₁, y) - C.π (x₂, y)| ≤ max Dπ 0 * dist x₁ x₂ := by
      have h := hLπ.dist_le_mul (x₁, y) ⟨hx₁, hy⟩ (x₂, y) ⟨hx₂, hy⟩
      rw [Real.coe_toNNReal _ (le_max_right Dπ 0), Real.dist_eq] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right Dπ 0))
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    have hμ_d : |C.μ x₂ - C.μ x₁| ≤ max Dμ 0 * dist x₁ x₂ := by
      have h := hLμ.dist_le_mul x₁ hx₁ x₂ hx₂
      rwa [Real.coe_toNNReal _ (le_max_right Dμ 0), Real.dist_eq, abs_sub_comm] at h
    have hπ_b : |C.π (x₂, y)| ≤ max Mπ 0 := by
      have h := hMπ (x₂, y) ⟨hx₂, hy⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left Mπ 0)
    have hμ₂_b : C.μ x₂ ≤ max Mμ 0 := by
      have h := hMμ x₂ hx₂; rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left Mμ 0))
    have hquot : condYGivenX C x₁ y - condYGivenX C x₂ y =
        ((C.π (x₁, y) - C.π (x₂, y)) * C.μ x₂ + C.π (x₂, y) * (C.μ x₂ - C.μ x₁)) /
          (C.μ x₁ * C.μ x₂) := by
      rw [condYGivenX_def, condYGivenX_def, div_sub_div _ _ hμ₁_pos.ne' hμ₂_pos.ne']
      congr 1; ring
    rw [hquot, abs_div, abs_of_pos (mul_pos hμ₁_pos hμ₂_pos)]
    have hnum_le : |(C.π (x₁, y) - C.π (x₂, y)) * C.μ x₂ + C.π (x₂, y) * (C.μ x₂ - C.μ x₁)| ≤
        (max Dπ 0 * max Mμ 0 + max Mπ 0 * max Dμ 0) * dist x₁ x₂ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hμ₂_pos]
      have ht1 : |C.π (x₁, y) - C.π (x₂, y)| * C.μ x₂ ≤ (max Dπ 0 * dist x₁ x₂) * max Mμ 0 :=
        mul_le_mul hπ_d hμ₂_b hμ₂_pos.le (mul_nonneg (le_max_right Dπ 0) dist_nonneg)
      have ht2 : |C.π (x₂, y)| * |C.μ x₂ - C.μ x₁| ≤ max Mπ 0 * (max Dμ 0 * dist x₁ x₂) :=
        mul_le_mul hπ_b hμ_d (abs_nonneg _) (le_max_right Mπ 0)
      linarith
    calc |(C.π (x₁, y) - C.π (x₂, y)) * C.μ x₂ + C.π (x₂, y) * (C.μ x₂ - C.μ x₁)| /
          (C.μ x₁ * C.μ x₂)
        ≤ |(C.π (x₁, y) - C.π (x₂, y)) * C.μ x₂ + C.π (x₂, y) * (C.μ x₂ - C.μ x₁)| /
            (mμ * mμ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hmμ_pos hmμ_pos)
            (mul_le_mul hμ₁ hμ₂ hmμ_pos.le hμ₁_pos.le)
      _ ≤ ((max Dπ 0 * max Mμ 0 + max Mπ 0 * max Dμ 0) * dist x₁ x₂) / (mμ * mμ) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hmμ_pos hmμ_pos).le
      _ = Lc * dist x₁ x₂ := by dsimp only [Lc]; ring
  have hint_diff : IntegrableOn (fun y ↦ b y * condYGivenX C x₁ y - b y * condYGivenX C x₂ y)
      Ω.carrier volume :=
    (integrable_mul_contOn hb_meas hb_bdd (continuousOn_condYGivenX_snd C hx₁)).sub
      (integrable_mul_contOn hb_meas hb_bdd (continuousOn_condYGivenX_snd C hx₂))
  calc |∫ y in Ω.carrier, (b y * condYGivenX C x₁ y - b y * condYGivenX C x₂ y)|
      ≤ ∫ y in Ω.carrier, |b y * condYGivenX C x₁ y - b y * condYGivenX C x₂ y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _y in Ω.carrier, max M 0 * Lc * dist x₁ x₂ := by
        refine setIntegral_mono_on hint_diff.abs (integrableOn_const Ω.volume_lt_top.ne)
          Ω.measurableSet fun y hy ↦ ?_
        rw [show b y * condYGivenX C x₁ y - b y * condYGivenX C x₂ y =
          b y * (condYGivenX C x₁ y - condYGivenX C x₂ y) by ring, abs_mul, mul_assoc]
        exact mul_le_mul ((hb_bdd y hy).trans (le_max_left M 0)) (hcond_lip y hy) (abs_nonneg _)
          (le_max_right M 0)
    _ = K_real * dist x₁ x₂ := by
        have hvol : volume.real Ω.carrier = Ω.vol.real Set.univ := by
          change volume.real Ω.carrier = (volume.restrict Ω.carrier).real Set.univ
          rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
        rw [setIntegral_const, smul_eq_mul, hvol]; dsimp [K_real]; ring

/-- **Lipschitz regularity of `tiltingOpS`** on `Ω.carrier` when `C.π` and `C.ν` are `C¹`. -/
theorem lipschitzOnWith_tiltingOpS_of_c1 {a : Euclid d → ℝ} {M : ℝ}
    (hπ : ContDiff ℝ 1 C.π) (hν : ContDiff ℝ 1 C.ν)
    (ha_meas : AEStronglyMeasurable a Ω.vol) (ha_bdd : ∀ x ∈ Ω.carrier, |a x| ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K (tiltingOpS C a) Ω.carrier :=
  lipschitzOnWith_tiltingOpT_of_c1 C.symm (hπ.comp (contDiff_snd.prodMk contDiff_fst))
    hν ha_meas ha_bdd

/-- **Global Lipschitz regularity of `canonicalRateA` and `canonicalRateB`** when `C.π, C.μ, C.ν`
are `C¹` and `ζ, η` are Lipschitz on `Ω.carrier`. -/
theorem canonicalRate_lipschitz_of_c1 {ζ η : Euclid d → ℝ} {Kζ Kη : ℝ≥0}
    (hπ : ContDiff ℝ 1 C.π) (hμ : ContDiff ℝ 1 C.μ) (hν : ContDiff ℝ 1 C.ν)
    (hζ_lip : LipschitzOnWith Kζ ζ Ω.carrier) (hη_lip : LipschitzOnWith Kη η Ω.carrier)
    (hcompat : ∫ x in Ω.carrier, ζ x * C.μ x = ∫ y in Ω.carrier, η y * C.ν y) :
    (∃ Ka : ℝ≥0, LipschitzWith Ka (canonicalRateA C ζ η)) ∧
      (∃ Kb : ℝ≥0, LipschitzWith Kb (canonicalRateB C ζ η)) := by
  have hζ_cont : ContinuousOn ζ Ω.carrier := hζ_lip.continuousOn
  have hη_cont : ContinuousOn η Ω.carrier := hη_lip.continuousOn
  obtain ⟨-, heqA, heqB⟩ := canonicalRate_solves_normal_eq C hζ_cont hη_cont hcompat
  have ha_cont : ContinuousOn (canonicalRateA C ζ η) Ω.carrier :=
    (continuous_canonicalRateA C (η := η) hζ_cont).continuousOn
  have hb_cont : ContinuousOn (canonicalRateB C ζ η) Ω.carrier :=
    (continuous_canonicalRateB C ζ η).continuousOn
  obtain ⟨Ma, hMa⟩ := Ω.isCompact.exists_bound_of_continuousOn ha_cont
  obtain ⟨Mb, hMb⟩ := Ω.isCompact.exists_bound_of_continuousOn hb_cont
  obtain ⟨KT, hKT⟩ := lipschitzOnWith_tiltingOpT_of_c1 C hπ hμ
    (hb_cont.aestronglyMeasurable Ω.measurableSet) fun y hy ↦ by
      rw [← Real.norm_eq_abs]; exact hMb y hy
  obtain ⟨KS, hKS⟩ := lipschitzOnWith_tiltingOpS_of_c1 C hπ hν
    (ha_cont.aestronglyMeasurable Ω.measurableSet) fun x hx ↦ by
      rw [← Real.norm_eq_abs]; exact hMa x hx
  have ha_on : LipschitzOnWith (Kζ + KT) (canonicalRateA C ζ η) Ω.carrier := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have h := (hζ_lip.sub hKT).dist_le_mul x₁ hx₁ x₂ hx₂
    rwa [eq_sub_of_add_eq (heqA x₁ hx₁), eq_sub_of_add_eq (heqA x₂ hx₂)]
  have hb_on : LipschitzOnWith (Kη + KS) (canonicalRateB C ζ η) Ω.carrier := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have h := (hη_lip.sub hKS).dist_le_mul y₁ hy₁ y₂ hy₂
    rwa [eq_sub_of_add_eq (heqB y₁ hy₁), eq_sub_of_add_eq (heqB y₂ hy₂)]
  refine ⟨⟨Kζ + KT, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩,
    ⟨Kη + KS, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩⟩
  · have hpx₁ : projCarrier Ω (projCarrier Ω x₁ : Euclid d) = projCarrier Ω x₁ :=
      Subtype.ext (projCarrier_eq_self Ω (projCarrier Ω x₁).2)
    have hpx₂ : projCarrier Ω (projCarrier Ω x₂ : Euclid d) = projCarrier Ω x₂ :=
      Subtype.ext (projCarrier_eq_self Ω (projCarrier Ω x₂).2)
    have hcomp1 : canonicalRateA C ζ η x₁ = canonicalRateA C ζ η (projCarrier Ω x₁) := by
      rw [canonicalRateA_def, canonicalRateA_def, hpx₁]
    have hcomp2 : canonicalRateA C ζ η x₂ = canonicalRateA C ζ η (projCarrier Ω x₂) := by
      rw [canonicalRateA_def, canonicalRateA_def, hpx₂]
    rw [hcomp1, hcomp2]
    exact (ha_on.dist_le_mul _ (projCarrier Ω x₁).2 _ (projCarrier Ω x₂).2).trans
      (mul_le_mul_of_nonneg_left (by simpa using (lipschitzWith_projCarrier Ω).dist_le_mul x₁ x₂)
        (by positivity))
  · have hpy₁ : projCarrier Ω (projCarrier Ω y₁ : Euclid d) = projCarrier Ω y₁ :=
      Subtype.ext (projCarrier_eq_self Ω (projCarrier Ω y₁).2)
    have hpy₂ : projCarrier Ω (projCarrier Ω y₂ : Euclid d) = projCarrier Ω y₂ :=
      Subtype.ext (projCarrier_eq_self Ω (projCarrier Ω y₂).2)
    have hcomp1 : canonicalRateB C ζ η y₁ = canonicalRateB C ζ η (projCarrier Ω y₁) := by
      rw [canonicalRateB_def, canonicalRateB_def, hpy₁]
    have hcomp2 : canonicalRateB C ζ η y₂ = canonicalRateB C ζ η (projCarrier Ω y₂) := by
      rw [canonicalRateB_def, canonicalRateB_def, hpy₂]
    rw [hcomp1, hcomp2]
    exact (hb_on.dist_le_mul _ (projCarrier Ω y₁).2 _ (projCarrier Ω y₂).2).trans
      (mul_le_mul_of_nonneg_left (by simpa using (lipschitzWith_projCarrier Ω).dist_le_mul y₁ y₂)
        (by positivity))

/-- **Pythagorean decomposition of `weakTiltingEnergy`**: if `(a_star, b_star)` solves the
normal equations `a_star + T b_star = ζ` and `b_star + S a_star = η` on `Ω.carrier`, then for all
continuous `(a, b)` on `Ω.carrier`, `J_weak(a, b) - J_weak(a_star, b_star)` equals
`∫_{Ω×Ω} ((a(x) - a_star(x)) + (b(y) - b_star(y)))² π(x, y)`. -/
theorem weakTiltingEnergy_sub_eq_sq {ζ η a_star b_star a b : Euclid d → ℝ}
    (ha_star : ContinuousOn a_star Ω.carrier) (hb_star : ContinuousOn b_star Ω.carrier)
    (ha : ContinuousOn a Ω.carrier) (hb : ContinuousOn b Ω.carrier)
    (hζ : ContinuousOn ζ Ω.carrier) (hη : ContinuousOn η Ω.carrier)
    (hnormA : ∀ x ∈ Ω.carrier, a_star x + tiltingOpT C b_star x = ζ x)
    (hnormB : ∀ y ∈ Ω.carrier, b_star y + tiltingOpS C a_star y = η y) :
    weakTiltingEnergy C ζ η a b - weakTiltingEnergy C ζ η a_star b_star =
      ∫ z in Ω.carrier ×ˢ Ω.carrier, ((a z.1 - a_star z.1) + (b z.2 - b_star z.2)) ^ 2 * C.π z := by
  set da : Euclid d → ℝ := fun x ↦ a x - a_star x
  set db : Euclid d → ℝ := fun y ↦ b y - b_star y
  have hda : ContinuousOn da Ω.carrier := ha.sub ha_star
  have hdb : ContinuousOn db Ω.carrier := hb.sub hb_star
  have hd_prod :
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z =
        (∫ x in Ω.carrier, da x * ζ x * C.μ x) + ∫ y in Ω.carrier, db y * η y * C.ν y := by
    have ha1 := intOnProdE Ω (((fstOnE Ω ha_star).mul (fstOnE Ω hda)).mul C.π_cont)
    have ha2 := intOnProdE Ω (((sndOnE Ω hb_star).mul (fstOnE Ω hda)).mul C.π_cont)
    have hb1 := intOnProdE Ω (((fstOnE Ω ha_star).mul (sndOnE Ω hdb)).mul C.π_cont)
    have hb2 := intOnProdE Ω (((sndOnE Ω hb_star).mul (sndOnE Ω hdb)).mul C.π_cont)
    have hsplit : (fun z : Euclid d × Euclid d ↦
          (a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z) =
        fun z ↦ (da z.1 * a_star z.1 * C.π z + da z.1 * b_star z.2 * C.π z) +
          (a_star z.1 * db z.2 * C.π z + b_star z.2 * db z.2 * C.π z) := by
      ext z; ring
    have he1 : ∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * a_star z.1 * C.π z =
        ∫ x in Ω.carrier, da x * a_star x * C.μ x := by
      have hd := (integral_tiltingOp_duality_continuousOn C (hda.mul ha_star)
        (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ (1 : ℝ)) Ω.carrier)).1
      have hlhs : ∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * a_star z.1 * C.π z =
          ∫ z in Ω.carrier ×ˢ Ω.carrier, (da * a_star) z.1 * (1 : ℝ) * C.π z :=
        setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
          simp only [Pi.mul_apply]; ring
      have hrhs : ∫ x in Ω.carrier, (da * a_star) x * tiltingOpT C (fun _ ↦ 1) x * C.μ x =
          ∫ x in Ω.carrier, da x * a_star x * C.μ x :=
        setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
          rw [tiltingOpT_const C 1 hx, mul_one]; rfl
      exact hlhs.trans (hd.symm.trans hrhs)
    have he2 : ∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * b_star z.2 * C.π z =
        ∫ x in Ω.carrier, da x * tiltingOpT C b_star x * C.μ x :=
      (integral_tiltingOp_duality_continuousOn C hda hb_star).1.symm
    have he3 : ∫ z in Ω.carrier ×ˢ Ω.carrier, a_star z.1 * db z.2 * C.π z =
        ∫ y in Ω.carrier, tiltingOpS C a_star y * db y * C.ν y :=
      (integral_tiltingOp_duality_continuousOn C ha_star hdb).2
    have he4 : ∫ z in Ω.carrier ×ˢ Ω.carrier, b_star z.2 * db z.2 * C.π z =
        ∫ y in Ω.carrier, db y * b_star y * C.ν y := by
      have hd := (integral_tiltingOp_duality_continuousOn C
        (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ (1 : ℝ)) Ω.carrier)
        (hb_star.mul hdb)).2
      have hlhs : ∫ z in Ω.carrier ×ˢ Ω.carrier, b_star z.2 * db z.2 * C.π z =
          ∫ z in Ω.carrier ×ˢ Ω.carrier, (1 : ℝ) * (b_star * db) z.2 * C.π z :=
        setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
          simp only [Pi.mul_apply]; ring
      have hrhs : ∫ y in Ω.carrier, tiltingOpS C (fun _ ↦ 1) y * (b_star * db) y * C.ν y =
          ∫ y in Ω.carrier, db y * b_star y * C.ν y :=
        setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
          rw [tiltingOpS_const C 1 hy, one_mul]; simp only [Pi.mul_apply]; ring
      exact hlhs.trans (hd.trans hrhs)
    have hit1 : IntegrableOn (fun x ↦ da x * a_star x * C.μ x) Ω.carrier volume :=
      ((hda.mul ha_star).mul C.μ_cont).integrableOn_compact Ω.isCompact
    have hit2 : IntegrableOn (fun x ↦ da x * tiltingOpT C b_star x * C.μ x) Ω.carrier volume :=
      ((hda.mul (continuousOn_tiltingOpT C hb_star)).mul C.μ_cont).integrableOn_compact Ω.isCompact
    have hit3 : IntegrableOn (fun y ↦ tiltingOpS C a_star y * db y * C.ν y) Ω.carrier volume :=
      (((continuousOn_tiltingOpS C ha_star).mul hdb).mul C.ν_cont).integrableOn_compact Ω.isCompact
    have hit4 : IntegrableOn (fun y ↦ db y * b_star y * C.ν y) Ω.carrier volume :=
      ((hdb.mul hb_star).mul C.ν_cont).integrableOn_compact Ω.isCompact
    have hm_fst : ∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * a_star z.1 * C.π z +
        da z.1 * b_star z.2 * C.π z = ∫ x in Ω.carrier, da x * ζ x * C.μ x := by
      have hsub1 : IntegrableOn (fun z : Euclid d × Euclid d ↦ da z.1 * a_star z.1 * C.π z)
          (Ω.carrier ×ˢ Ω.carrier) volume :=
        intOnProdE Ω (((fstOnE Ω hda).mul (fstOnE Ω ha_star)).mul C.π_cont)
      have hsub2 : IntegrableOn (fun z : Euclid d × Euclid d ↦ da z.1 * b_star z.2 * C.π z)
          (Ω.carrier ×ˢ Ω.carrier) volume :=
        intOnProdE Ω (((fstOnE Ω hda).mul (sndOnE Ω hb_star)).mul C.π_cont)
      have hsum_eq := integral_add hsub1 hsub2
      change (∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * a_star z.1 * C.π z +
          da z.1 * b_star z.2 * C.π z) =
          (∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * a_star z.1 * C.π z) +
          (∫ z in Ω.carrier ×ˢ Ω.carrier, da z.1 * b_star z.2 * C.π z) at hsum_eq
      have hsum_rhs := integral_add hit1 hit2
      change (∫ x in Ω.carrier, da x * a_star x * C.μ x +
          da x * tiltingOpT C b_star x * C.μ x) =
          (∫ x in Ω.carrier, da x * a_star x * C.μ x) +
          (∫ x in Ω.carrier, da x * tiltingOpT C b_star x * C.μ x) at hsum_rhs
      rw [hsum_eq, he1, he2, ← hsum_rhs]
      exact setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        rw [← hnormA x hx]; ring
    have hm_snd : ∫ z in Ω.carrier ×ˢ Ω.carrier, a_star z.1 * db z.2 * C.π z +
        b_star z.2 * db z.2 * C.π z = ∫ y in Ω.carrier, db y * η y * C.ν y := by
      have hsub1 : IntegrableOn (fun z : Euclid d × Euclid d ↦ a_star z.1 * db z.2 * C.π z)
          (Ω.carrier ×ˢ Ω.carrier) volume :=
        intOnProdE Ω (((fstOnE Ω ha_star).mul (sndOnE Ω hdb)).mul C.π_cont)
      have hsub2 : IntegrableOn (fun z : Euclid d × Euclid d ↦ b_star z.2 * db z.2 * C.π z)
          (Ω.carrier ×ˢ Ω.carrier) volume :=
        intOnProdE Ω (((sndOnE Ω hb_star).mul (sndOnE Ω hdb)).mul C.π_cont)
      have hsum_eq := integral_add hsub1 hsub2
      change (∫ z in Ω.carrier ×ˢ Ω.carrier, a_star z.1 * db z.2 * C.π z +
          b_star z.2 * db z.2 * C.π z) =
          (∫ z in Ω.carrier ×ˢ Ω.carrier, a_star z.1 * db z.2 * C.π z) +
          (∫ z in Ω.carrier ×ˢ Ω.carrier, b_star z.2 * db z.2 * C.π z) at hsum_eq
      have hsum_rhs := integral_add hit3 hit4
      change (∫ y in Ω.carrier, tiltingOpS C a_star y * db y * C.ν y + db y * b_star y * C.ν y) =
          (∫ y in Ω.carrier, tiltingOpS C a_star y * db y * C.ν y) +
          (∫ y in Ω.carrier, db y * b_star y * C.ν y) at hsum_rhs
      rw [hsum_eq, he3, he4, ← hsum_rhs]
      exact setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
        rw [← hnormB y hy]; ring
    have hsum1 : IntegrableOn (fun z : Euclid d × Euclid d ↦
        da z.1 * a_star z.1 * C.π z + da z.1 * b_star z.2 * C.π z)
        (Ω.carrier ×ˢ Ω.carrier) volume :=
      (intOnProdE Ω (((fstOnE Ω hda).mul (fstOnE Ω ha_star)).mul C.π_cont)).add
        (intOnProdE Ω (((fstOnE Ω hda).mul (sndOnE Ω hb_star)).mul C.π_cont))
    have hsum2 : IntegrableOn (fun z : Euclid d × Euclid d ↦
        a_star z.1 * db z.2 * C.π z + b_star z.2 * db z.2 * C.π z)
        (Ω.carrier ×ˢ Ω.carrier) volume :=
      (intOnProdE Ω (((fstOnE Ω ha_star).mul (sndOnE Ω hdb)).mul C.π_cont)).add
        (intOnProdE Ω (((sndOnE Ω hb_star).mul (sndOnE Ω hdb)).mul C.π_cont))
    have hadd := integral_add hsum1 hsum2
    change (∫ z in Ω.carrier ×ˢ Ω.carrier,
        (da z.1 * a_star z.1 * C.π z + da z.1 * b_star z.2 * C.π z) +
          (a_star z.1 * db z.2 * C.π z + b_star z.2 * db z.2 * C.π z)) =
        (∫ z in Ω.carrier ×ˢ Ω.carrier,
          da z.1 * a_star z.1 * C.π z + da z.1 * b_star z.2 * C.π z) +
        (∫ z in Ω.carrier ×ˢ Ω.carrier,
          a_star z.1 * db z.2 * C.π z + b_star z.2 * db z.2 * C.π z) at hadd
    have hcongr_prod : ∫ z in Ω.carrier ×ˢ Ω.carrier,
        (a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z =
        ∫ z in Ω.carrier ×ˢ Ω.carrier,
          (da z.1 * a_star z.1 * C.π z + da z.1 * b_star z.2 * C.π z) +
          (a_star z.1 * db z.2 * C.π z + b_star z.2 * db z.2 * C.π z) :=
      setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
        exact congrFun hsplit z
    rw [hcongr_prod, hadd, hm_fst, hm_snd]
  have h1 : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a_star z.1 + b_star z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdE Ω ((((fstOnE Ω ha_star).add (sndOnE Ω hb_star)).pow 2).mul C.π_cont)
  have h2 : IntegrableOn (fun z : Euclid d × Euclid d ↦ (da z.1 + db z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdE Ω ((((fstOnE Ω hda).add (sndOnE Ω hdb)).pow 2).mul C.π_cont)
  have h3 : IntegrableOn (fun z : Euclid d × Euclid d ↦
      2 * ((a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z))
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdE Ω ((continuousOn_const : ContinuousOn
        (fun _ : Euclid d × Euclid d ↦ (2 : ℝ)) _).mul
      ((((fstOnE Ω ha_star).add (sndOnE Ω hb_star)).mul
        ((fstOnE Ω hda).add (sndOnE Ω hdb))).mul C.π_cont))
  have hquad : ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2) ^ 2 * C.π z =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a_star z.1 + b_star z.2) ^ 2 * C.π z) +
        (∫ z in Ω.carrier ×ˢ Ω.carrier, (da z.1 + db z.2) ^ 2 * C.π z) +
        2 * ((∫ x in Ω.carrier, da x * ζ x * C.μ x) + ∫ y in Ω.carrier, db y * η y * C.ν y) := by
    have hf : (fun z : Euclid d × Euclid d ↦ (a z.1 + b z.2) ^ 2 * C.π z) =
        fun z ↦ ((a_star z.1 + b_star z.2) ^ 2 * C.π z + (da z.1 + db z.2) ^ 2 * C.π z) +
          2 * ((a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z) := by
      ext z; simp only [da, db]; ring
    have heq_int : ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2) ^ 2 * C.π z =
        ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a_star z.1 + b_star z.2) ^ 2 * C.π z + (da z.1 + db z.2) ^ 2 * C.π z) +
            2 * ((a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z) :=
      setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ congrFun hf z
    have hadd1 := integral_add (h1.add h2) h3
    change (∫ z in Ω.carrier ×ˢ Ω.carrier,
        ((a_star z.1 + b_star z.2) ^ 2 * C.π z + (da z.1 + db z.2) ^ 2 * C.π z) +
          2 * ((a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z)) =
        (∫ z in Ω.carrier ×ˢ Ω.carrier,
          (a_star z.1 + b_star z.2) ^ 2 * C.π z + (da z.1 + db z.2) ^ 2 * C.π z) +
        (∫ z in Ω.carrier ×ˢ Ω.carrier,
          2 * ((a_star z.1 + b_star z.2) * (da z.1 + db z.2) * C.π z)) at hadd1
    have hadd2 := integral_add h1 h2
    change (∫ z in Ω.carrier ×ˢ Ω.carrier,
        (a_star z.1 + b_star z.2) ^ 2 * C.π z + (da z.1 + db z.2) ^ 2 * C.π z) =
        (∫ z in Ω.carrier ×ˢ Ω.carrier, (a_star z.1 + b_star z.2) ^ 2 * C.π z) +
        (∫ z in Ω.carrier ×ˢ Ω.carrier, (da z.1 + db z.2) ^ 2 * C.π z) at hadd2
    rw [heq_int, hadd1, hadd2, integral_const_mul, hd_prod]
  have hlinA : (∫ x in Ω.carrier, a x * ζ x * C.μ x) -
      ∫ x in Ω.carrier, a_star x * ζ x * C.μ x = ∫ x in Ω.carrier, da x * ζ x * C.μ x := by
    have ha1 : IntegrableOn (fun x ↦ a x * ζ x * C.μ x) Ω.carrier volume :=
      ((ha.mul hζ).mul C.μ_cont).integrableOn_compact Ω.isCompact
    have ha2 : IntegrableOn (fun x ↦ a_star x * ζ x * C.μ x) Ω.carrier volume :=
      ((ha_star.mul hζ).mul C.μ_cont).integrableOn_compact Ω.isCompact
    have hsub := integral_sub ha1 ha2
    change (∫ x in Ω.carrier, (a x * ζ x * C.μ x - a_star x * ζ x * C.μ x)) =
        (∫ x in Ω.carrier, a x * ζ x * C.μ x) -
        (∫ x in Ω.carrier, a_star x * ζ x * C.μ x) at hsub
    rw [← hsub]
    exact setIntegral_congr_fun Ω.measurableSet fun x _ ↦ by dsimp only [da]; ring
  have hlinB : (∫ y in Ω.carrier, b y * η y * C.ν y) -
      ∫ y in Ω.carrier, b_star y * η y * C.ν y = ∫ y in Ω.carrier, db y * η y * C.ν y := by
    have hb1' : IntegrableOn (fun y ↦ b y * η y * C.ν y) Ω.carrier volume :=
      ((hb.mul hη).mul C.ν_cont).integrableOn_compact Ω.isCompact
    have hb2' : IntegrableOn (fun y ↦ b_star y * η y * C.ν y) Ω.carrier volume :=
      ((hb_star.mul hη).mul C.ν_cont).integrableOn_compact Ω.isCompact
    have hsub := integral_sub hb1' hb2'
    change (∫ y in Ω.carrier, (b y * η y * C.ν y - b_star y * η y * C.ν y)) =
        (∫ y in Ω.carrier, b y * η y * C.ν y) -
        (∫ y in Ω.carrier, b_star y * η y * C.ν y) at hsub
    rw [← hsub]
    exact setIntegral_congr_fun Ω.measurableSet fun y _ ↦ by dsimp only [db]; ring
  rw [weakTiltingEnergy, weakTiltingEnergy]; linarith

private lemma eqOn_zero_prod_of_setIntegral_nonpos {d : ℕ} {Ω : CompactStateSpace d}
    {g : Euclid d × Euclid d → ℝ} (hg_cont : ContinuousOn g (Ω.carrier ×ˢ Ω.carrier))
    (hg_nn : ∀ z ∈ Ω.carrier ×ˢ Ω.carrier, 0 ≤ g z)
    (hint : ∫ z in Ω.carrier ×ˢ Ω.carrier, g z ≤ 0) :
    ∀ z ∈ Ω.carrier ×ˢ Ω.carrier, g z = 0 := by
  intro z₀ hz₀; by_contra hne
  have hpos : 0 < g z₀ := lt_of_le_of_ne (hg_nn z₀ hz₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont z₀ hz₀) (g z₀ / 2)
    (half_pos hpos)
  have hzcl : z₀ ∈ closure (interior (Ω.carrier ×ˢ Ω.carrier)) := by
    rw [(Ω.convex.prod Ω.convex).closure_interior_eq_closure_of_nonempty_interior
      (by rw [interior_prod_eq]; exact Ω.interior_nonempty.prod Ω.interior_nonempty)]
    exact subset_closure hz₀
  obtain ⟨y₁, hy₁_int, hy₁_dist⟩ := Metric.mem_closure_iff.mp hzcl δ hδ
  set U : Set (Euclid d × Euclid d) := Metric.ball z₀ δ ∩ interior (Ω.carrier ×ˢ Ω.carrier)
  have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_interior
  have hU_ne : U.Nonempty := ⟨y₁, by simpa [dist_comm] using hy₁_dist, hy₁_int⟩
  have hU_sub : U ⊆ Ω.carrier ×ˢ Ω.carrier := inter_subset_right.trans interior_subset
  have hμU_fin : volume U < ⊤ :=
    (measure_mono hU_sub).trans_lt (Ω.isCompact.prod Ω.isCompact).measure_lt_top
  have hreal_pos : 0 < volume.real U :=
    ENNReal.toReal_pos (IsOpen.measure_pos volume hU_open hU_ne).ne' hμU_fin.ne
  have hint_g : IntegrableOn g (Ω.carrier ×ˢ Ω.carrier) volume :=
    hg_cont.integrableOn_compact (Ω.isCompact.prod Ω.isCompact)
  have h1 : (g z₀ / 2) * volume.real U ≤ ∫ z in U, g z := by
    rw [show (g z₀ / 2) * volume.real U = ∫ _ in U, (g z₀ / 2) by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const hμU_fin.ne) (hint_g.mono_set hU_sub)
      hU_open.measurableSet fun z hz ↦ by
        have hd := hball (hU_sub hz) hz.1; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have h2 : ∫ z in U, g z ≤ ∫ z in Ω.carrier ×ˢ Ω.carrier, g z :=
    setIntegral_mono_set hint_g
      (ae_restrict_of_forall_mem (Ω.measurableSet.prod Ω.measurableSet) hg_nn)
      (Eventually.of_forall hU_sub)
  linarith [mul_pos (half_pos hpos) hreal_pos]

/-- **Gauge uniqueness of `weakTiltingEnergy` minimizers and normal-equation solutions**: on a
domain `Ω` with connected-product strictly positive coupling `C`, under marginal compatibility
`∫ ζ μ = ∫ η ν`, the following are equivalent for continuous `(a, b)` on `Ω.carrier`:
1. `(a, b)` minimizes `weakTiltingEnergy C ζ η` over all continuous pairs `(a', b')` on `Ω.carrier`;
2. `(a, b)` solves the normal equations `a + T b = ζ` and `b + S a = η` on `Ω.carrier`;
3. there exists a constant gauge `c : ℝ` such that `a = canonicalRateA C ζ η + c` and
   `b = canonicalRateB C ζ η - c` on `Ω.carrier`. -/
theorem weakTiltingEnergy_minimal_iff_gauge {ζ η a b : Euclid d → ℝ}
    (hζ : ContinuousOn ζ Ω.carrier) (hη : ContinuousOn η Ω.carrier)
    (hcompat : ∫ x in Ω.carrier, ζ x * C.μ x = ∫ y in Ω.carrier, η y * C.ν y)
    (ha : ContinuousOn a Ω.carrier) (hb : ContinuousOn b Ω.carrier) :
    ((∀ a' b' : Euclid d → ℝ, ContinuousOn a' Ω.carrier → ContinuousOn b' Ω.carrier →
        weakTiltingEnergy C ζ η a b ≤ weakTiltingEnergy C ζ η a' b') ↔
      (∀ x ∈ Ω.carrier, a x + tiltingOpT C b x = ζ x) ∧
        (∀ y ∈ Ω.carrier, b y + tiltingOpS C a y = η y)) ∧
    (((∀ x ∈ Ω.carrier, a x + tiltingOpT C b x = ζ x) ∧
        (∀ y ∈ Ω.carrier, b y + tiltingOpS C a y = η y)) ↔
      ∃ c : ℝ, (∀ x ∈ Ω.carrier, a x = canonicalRateA C ζ η x + c) ∧
        (∀ y ∈ Ω.carrier, b y = canonicalRateB C ζ η y - c)) := by
  obtain ⟨-, hnormA0, hnormB0⟩ := canonicalRate_solves_normal_eq C hζ hη hcompat
  have ha0 : ContinuousOn (canonicalRateA C ζ η) Ω.carrier :=
    (continuous_canonicalRateA C (η := η) hζ).continuousOn
  have hb0 : ContinuousOn (canonicalRateB C ζ η) Ω.carrier :=
    (continuous_canonicalRateB C ζ η).continuousOn
  have h12 : (∀ a' b' : Euclid d → ℝ, ContinuousOn a' Ω.carrier → ContinuousOn b' Ω.carrier →
        weakTiltingEnergy C ζ η a b ≤ weakTiltingEnergy C ζ η a' b') ↔
      (∀ x ∈ Ω.carrier, a x + tiltingOpT C b x = ζ x) ∧
        (∀ y ∈ Ω.carrier, b y + tiltingOpS C a y = η y) := by
    constructor
    · intro hmin
      have hle := hmin (canonicalRateA C ζ η) (canonicalRateB C ζ η) ha0 hb0
      have hsq := weakTiltingEnergy_sub_eq_sq C ha0 hb0 ha hb hζ hη hnormA0 hnormB0
      have hnonpos : ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a z.1 - canonicalRateA C ζ η z.1) + (b z.2 - canonicalRateB C ζ η z.2)) ^ 2 *
            C.π z ≤ 0 := by linarith
      have hzero := eqOn_zero_prod_of_setIntegral_nonpos
        ((((fstOnE Ω (ha.sub ha0)).add (sndOnE Ω (hb.sub hb0))).pow 2).mul C.π_cont)
        (fun z hz ↦ mul_nonneg (sq_nonneg _) (C.π_pos z.1 hz.1 z.2 hz.2).le) hnonpos
      have hsum0 : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier,
          (a x - canonicalRateA C ζ η x) + (b y - canonicalRateB C ζ η y) = 0 := fun x hx y hy ↦
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero (x, y) ⟨hx, hy⟩)).resolve_right
          (C.π_pos x hx y hy).ne')
      obtain ⟨y₀, hy₀⟩ := Ω.nonempty
      set c := canonicalRateB C ζ η y₀ - b y₀
      have hga : ∀ x ∈ Ω.carrier, a x = canonicalRateA C ζ η x + c := fun x hx ↦ by
        have := hsum0 x hx y₀ hy₀; dsimp only [c]; linarith
      have hgb : ∀ y ∈ Ω.carrier, b y = canonicalRateB C ζ η y - c := fun y hy ↦ by
        obtain ⟨x₀, hx₀⟩ := Ω.nonempty
        have h1 := hsum0 x₀ hx₀ y hy; have h2 := hsum0 x₀ hx₀ y₀ hy₀; dsimp only [c]; linarith
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hT : tiltingOpT C b x = tiltingOpT C (canonicalRateB C ζ η) x - c := by
          have hi1 : IntegrableOn (fun y ↦ canonicalRateB C ζ η y * condYGivenX C x y)
              Ω.carrier volume :=
            (hb0.mul (continuousOn_condYGivenX_snd C hx)).integrableOn_compact Ω.isCompact
          have hi2 : IntegrableOn (fun y ↦ c * condYGivenX C x y) Ω.carrier volume :=
            ((continuousOn_condYGivenX_snd C hx).integrableOn_compact Ω.isCompact).const_mul c
          have hsub := integral_sub hi1 hi2
          change (∫ y in Ω.carrier,
              (canonicalRateB C ζ η y * condYGivenX C x y - c * condYGivenX C x y)) =
              (∫ y in Ω.carrier, canonicalRateB C ζ η y * condYGivenX C x y) -
              (∫ y in Ω.carrier, c * condYGivenX C x y) at hsub
          rw [tiltingOpT_def, tiltingOpT_def,
            setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by rw [hgb y hy, sub_mul],
            hsub, integral_const_mul, integral_condYGivenX_eq_one C hx, mul_one]
        rw [hga x hx, hT]; linarith [hnormA0 x hx]
      · have hS : tiltingOpS C a y = tiltingOpS C (canonicalRateA C ζ η) y + c := by
          have hi1 : IntegrableOn (fun x ↦ canonicalRateA C ζ η x * condXGivenY C x y)
              Ω.carrier volume :=
            (ha0.mul (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
          have hi2 : IntegrableOn (fun x ↦ c * condXGivenY C x y) Ω.carrier volume :=
            ((continuousOn_condYGivenX_snd C.symm hy).integrableOn_compact
              Ω.isCompact).const_mul c
          have hadd := integral_add hi1 hi2
          change (∫ x in Ω.carrier,
              (canonicalRateA C ζ η x * condXGivenY C x y + c * condXGivenY C x y)) =
              (∫ x in Ω.carrier, canonicalRateA C ζ η x * condXGivenY C x y) +
              (∫ x in Ω.carrier, c * condXGivenY C x y) at hadd
          rw [tiltingOpS_def, tiltingOpS_def,
            setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by rw [hga x hx, add_mul],
            hadd, integral_const_mul, integral_condXGivenY_eq_one C hy, mul_one]
        rw [hgb y hy, hS]; linarith [hnormB0 y hy]
    · rintro ⟨hA, hB⟩ a' b' ha' hb'
      have hsq := weakTiltingEnergy_sub_eq_sq C ha hb ha' hb' hζ hη hA hB
      have hnn : 0 ≤ ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a' z.1 - a z.1) + (b' z.2 - b z.2)) ^ 2 * C.π z :=
        setIntegral_nonneg (μ := volume) (Ω.measurableSet.prod Ω.measurableSet) fun z hz ↦
          mul_nonneg (sq_nonneg _) (C.π_pos z.1 hz.1 z.2 hz.2).le
      linarith
  have h23 : ((∀ x ∈ Ω.carrier, a x + tiltingOpT C b x = ζ x) ∧
        (∀ y ∈ Ω.carrier, b y + tiltingOpS C a y = η y)) ↔
      ∃ c : ℝ, (∀ x ∈ Ω.carrier, a x = canonicalRateA C ζ η x + c) ∧
        (∀ y ∈ Ω.carrier, b y = canonicalRateB C ζ η y - c) := by
    constructor
    · intro ⟨hA, hB⟩
      have hmin : ∀ a' b' : Euclid d → ℝ, ContinuousOn a' Ω.carrier → ContinuousOn b' Ω.carrier →
          weakTiltingEnergy C ζ η a b ≤ weakTiltingEnergy C ζ η a' b' := h12.mpr ⟨hA, hB⟩
      have hle := hmin (canonicalRateA C ζ η) (canonicalRateB C ζ η) ha0 hb0
      have hsq := weakTiltingEnergy_sub_eq_sq C ha0 hb0 ha hb hζ hη hnormA0 hnormB0
      have hnonpos : ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a z.1 - canonicalRateA C ζ η z.1) + (b z.2 - canonicalRateB C ζ η z.2)) ^ 2 *
            C.π z ≤ 0 := by linarith
      have hzero := eqOn_zero_prod_of_setIntegral_nonpos
        ((((fstOnE Ω (ha.sub ha0)).add (sndOnE Ω (hb.sub hb0))).pow 2).mul C.π_cont)
        (fun z hz ↦ mul_nonneg (sq_nonneg _) (C.π_pos z.1 hz.1 z.2 hz.2).le) hnonpos
      obtain ⟨y₀, hy₀⟩ := Ω.nonempty
      refine ⟨canonicalRateB C ζ η y₀ - b y₀, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have h0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero (x, y₀) ⟨hx, hy₀⟩)).resolve_right
          (C.π_pos x hx y₀ hy₀).ne')
        change (a x - canonicalRateA C ζ η x) + (b y₀ - canonicalRateB C ζ η y₀) = 0 at h0
        linarith
      · obtain ⟨x₀, hx₀⟩ := Ω.nonempty
        have h1 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero (x₀, y) ⟨hx₀, hy⟩)).resolve_right
          (C.π_pos x₀ hx₀ y hy).ne')
        have h2 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero (x₀, y₀) ⟨hx₀, hy₀⟩)).resolve_right
          (C.π_pos x₀ hx₀ y₀ hy₀).ne')
        change (a x₀ - canonicalRateA C ζ η x₀) + (b y - canonicalRateB C ζ η y) = 0 at h1
        change (a x₀ - canonicalRateA C ζ η x₀) + (b y₀ - canonicalRateB C ζ η y₀) = 0 at h2
        linarith
    · rintro ⟨c, hga, hgb⟩
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hT : tiltingOpT C b x = tiltingOpT C (canonicalRateB C ζ η) x - c := by
          have hi1 : IntegrableOn (fun y ↦ canonicalRateB C ζ η y * condYGivenX C x y)
              Ω.carrier volume :=
            (hb0.mul (continuousOn_condYGivenX_snd C hx)).integrableOn_compact Ω.isCompact
          have hi2 : IntegrableOn (fun y ↦ c * condYGivenX C x y) Ω.carrier volume :=
            ((continuousOn_condYGivenX_snd C hx).integrableOn_compact Ω.isCompact).const_mul c
          have hsub := integral_sub hi1 hi2
          change (∫ y in Ω.carrier,
              (canonicalRateB C ζ η y * condYGivenX C x y - c * condYGivenX C x y)) =
              (∫ y in Ω.carrier, canonicalRateB C ζ η y * condYGivenX C x y) -
              (∫ y in Ω.carrier, c * condYGivenX C x y) at hsub
          rw [tiltingOpT_def, tiltingOpT_def,
            setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by rw [hgb y hy, sub_mul],
            hsub, integral_const_mul, integral_condYGivenX_eq_one C hx, mul_one]
        rw [hga x hx, hT]; linarith [hnormA0 x hx]
      · have hS : tiltingOpS C a y = tiltingOpS C (canonicalRateA C ζ η) y + c := by
          have hi1 : IntegrableOn (fun x ↦ canonicalRateA C ζ η x * condXGivenY C x y)
              Ω.carrier volume :=
            (ha0.mul (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
          have hi2 : IntegrableOn (fun x ↦ c * condXGivenY C x y) Ω.carrier volume :=
            ((continuousOn_condYGivenX_snd C.symm hy).integrableOn_compact
              Ω.isCompact).const_mul c
          have hadd := integral_add hi1 hi2
          change (∫ x in Ω.carrier,
              (canonicalRateA C ζ η x * condXGivenY C x y + c * condXGivenY C x y)) =
              (∫ x in Ω.carrier, canonicalRateA C ζ η x * condXGivenY C x y) +
              (∫ x in Ω.carrier, c * condXGivenY C x y) at hadd
          rw [tiltingOpS_def, tiltingOpS_def,
            setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by rw [hga x hx, add_mul],
            hadd, integral_const_mul, integral_condXGivenY_eq_one C hy, mul_one]
        rw [hgb y hy, hS]; linarith [hnormB0 y hy]
  exact ⟨h12, h23⟩

/-- **Well-posedness of the score-free quadratic tilting energy**: when `C.π, C.μ, C.ν` are
`C¹`, `u, v` are `C¹` and Bouligand-tangent on `frontier Ω.carrier`, and `C.μ, C.ν` have Lipschitz
continuity rates `ζ = continuityRate C.μ u`, `η = continuityRate C.ν v`, the score-free energy
`tiltingEnergy C u v` admits a globally Lipschitz minimizer
`(canonicalRateA C ζ η, canonicalRateB C ζ η)`, and a Lipschitz pair `(a, b)` minimizes
`tiltingEnergy C u v` over all Lipschitz pairs if and only if `(a, b)` equals
`(canonicalRateA C ζ η + c, canonicalRateB C ζ η - c)` on `Ω.carrier` for some constant `c : ℝ`.
-/
theorem tiltingEnergy_minimal_lipschitz_iff_gauge {u v : Euclid d → Euclid d}
    {Kζ Kη : ℝ≥0} (hπ : ContDiff ℝ 1 C.π) (hμ : ContDiff ℝ 1 C.μ) (hν : ContDiff ℝ 1 C.ν)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_tan : ∀ x ∈ frontier Ω.carrier,
      u x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    (hv_tan : ∀ y ∈ frontier Ω.carrier,
      v y ∈ tangentConeAt ℝ≥0 Ω.carrier y ∧ -v y ∈ tangentConeAt ℝ≥0 Ω.carrier y)
    (hζ_lip : LipschitzOnWith Kζ (continuityRate C.μ u) Ω.carrier)
    (hη_lip : LipschitzOnWith Kη (continuityRate C.ν v) Ω.carrier) :
    let ζ := continuityRate C.μ u
    let η := continuityRate C.ν v
    (∃ Ka Kb : ℝ≥0, LipschitzWith Ka (canonicalRateA C ζ η) ∧
        LipschitzWith Kb (canonicalRateB C ζ η)) ∧
    ∀ {a b : Euclid d → ℝ} {Ka Kb : ℝ≥0},
      LipschitzWith Ka a → LipschitzWith Kb b →
      ((∀ (a' b' : Euclid d → ℝ) (Ka' Kb' : ℝ≥0),
          LipschitzWith Ka' a' → LipschitzWith Kb' b' →
          tiltingEnergy C u v a b ≤ tiltingEnergy C u v a' b') ↔
        ∃ c : ℝ, (∀ x ∈ Ω.carrier, a x = canonicalRateA C ζ η x + c) ∧
          (∀ y ∈ Ω.carrier, b y = canonicalRateB C ζ η y - c)) := by
  intro ζ η
  have hcompat : ∫ x in Ω.carrier, ζ x * C.μ x = ∫ y in Ω.carrier, η y * C.ν y := by
    have ha1 := integration_by_parts_c1 Ω hμ hu hu_tan (contDiff_const (c := (1 : ℝ)))
    have hb1 := integration_by_parts_c1 Ω hν hv hv_tan (contDiff_const (c := (1 : ℝ)))
    simp only [gradient_fun_const', inner_zero_left, zero_mul, integral_zero] at ha1 hb1
    have hlhs : ∫ x in Ω.carrier, ζ x * C.μ x =
        ∫ x in Ω.carrier, (1 : ℝ) * (-divergence (fun z ↦ C.μ z • u z) x) :=
      setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        dsimp only [ζ]; rw [continuityRate_def, one_mul]; field_simp [(C.μ_pos x hx).ne']
    have hrhs : ∫ y in Ω.carrier, η y * C.ν y =
        ∫ y in Ω.carrier, (1 : ℝ) * (-divergence (fun z ↦ C.ν z • v z) y) :=
      setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
        dsimp only [η]; rw [continuityRate_def, one_mul]; field_simp [(C.ν_pos y hy).ne']
    rw [hlhs, hrhs, ha1, hb1]
  obtain ⟨⟨Ka0, hKa0⟩, ⟨Kb0, hKb0⟩⟩ :=
    canonicalRate_lipschitz_of_c1 C hπ hμ hν hζ_lip hη_lip hcompat
  refine ⟨⟨Ka0, Kb0, hKa0, hKb0⟩, fun {a b Ka Kb} ha hb ↦ ?_⟩
  have hζ_cont : ContinuousOn ζ Ω.carrier := hζ_lip.continuousOn
  have hη_cont : ContinuousOn η Ω.carrier := hη_lip.continuousOn
  have heq_iff := weakTiltingEnergy_minimal_iff_gauge C hζ_cont hη_cont hcompat
    ha.continuous.continuousOn hb.continuous.continuousOn
  have hfull : (∀ (a' b' : Euclid d → ℝ) (Ka' Kb' : ℝ≥0),
        LipschitzWith Ka' a' → LipschitzWith Kb' b' →
        tiltingEnergy C u v a b ≤ tiltingEnergy C u v a' b') ↔
      (∀ (a' b' : Euclid d → ℝ), ContinuousOn a' Ω.carrier → ContinuousOn b' Ω.carrier →
        weakTiltingEnergy C ζ η a b ≤ weakTiltingEnergy C ζ η a' b') := by
    constructor
    · intro hmin a' b' ha' hb'
      have hmin_can := hmin (canonicalRateA C ζ η) (canonicalRateB C ζ η) Ka0 Kb0 hKa0 hKb0
      rw [tiltingEnergy_eq_weakTiltingEnergy C hμ hν hu hv hu_tan hv_tan ha hb,
        tiltingEnergy_eq_weakTiltingEnergy C hμ hν hu hv hu_tan hv_tan hKa0 hKb0] at hmin_can
      have hcan_min := (weakTiltingEnergy_minimal_iff_gauge C hζ_cont hη_cont hcompat
        (continuous_canonicalRateA C (η := η) hζ_cont).continuousOn
        (continuous_canonicalRateB C ζ η).continuousOn).1.mpr
        ⟨(canonicalRate_solves_normal_eq C hζ_cont hη_cont hcompat).2.1,
          (canonicalRate_solves_normal_eq C hζ_cont hη_cont hcompat).2.2⟩
      exact hmin_can.trans (hcan_min a' b' ha' hb')
    · intro hmin a' b' Ka' Kb' ha' hb'
      rw [tiltingEnergy_eq_weakTiltingEnergy C hμ hν hu hv hu_tan hv_tan ha hb,
        tiltingEnergy_eq_weakTiltingEnergy C hμ hν hu hv hu_tan hv_tan ha' hb']
      exact hmin a' b' ha'.continuous.continuousOn hb'.continuous.continuousOn
  exact hfull.trans (heq_iff.1.trans heq_iff.2)

/-- **Identification of time-derivatives of Schrödinger potentials with canonical tilting rates**:
if `π_t(x, y) = π_0(x, y) exp(φ_t(x) + ψ_t(y))` has marginals `(μ_t, ν_t)` solving the continuity
equations `∂_t μ_t + ∇·(μ_t u_t) = 0` and `∂_t ν_t + ∇·(ν_t v_t) = 0` at `t₀ ∈ (0, 1)`, and
`φ, ψ` are `C¹` in time with spatially continuous `φ(t), ψ(t), ∂_t φ(t), ∂_t ψ(t)` near `t₀`,
then `(a0, b0) = (∂_t φ(t₀), ∂_t ψ(t₀))` solves the normal equations and coincides modulo
constant gauge `(c, -c)` with `(canonicalRateA, canonicalRateB)`. -/
theorem potential_rates_eq_canonicalRate_add_gauge {t₀ : ℝ}
    {π0 : Euclid d × Euclid d → ℝ} {φ ψ dtφ dtψ μ ν : ℝ → Euclid d → ℝ}
    {u v : Euclid d → Euclid d}
    (hπ_form : ∀ t x y, t ∈ Set.Icc (0 : ℝ) 1 → x ∈ Ω.carrier → y ∈ Ω.carrier →
      (t = t₀ → π0 (x, y) * Real.exp (φ t x + ψ t y) = C.π (x, y)) ∧
      (∫ y' in Ω.carrier, π0 (x, y') * Real.exp (φ t x + ψ t y') = μ t x) ∧
      (∫ x' in Ω.carrier, π0 (x', y) * Real.exp (φ t x' + ψ t y) = ν t y))
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hπ0_cont : ContinuousOn π0 (Ω.carrier ×ˢ Ω.carrier))
    (hφψ_cont : ∃ δ > 0,
      ContinuousOn (fun p : ℝ × Euclid d ↦ φ p.1 p.2) (Metric.ball t₀ δ ×ˢ Ω.carrier) ∧
      ContinuousOn (fun p : ℝ × Euclid d ↦ ψ p.1 p.2) (Metric.ball t₀ δ ×ˢ Ω.carrier) ∧
      ContinuousOn (fun p : ℝ × Euclid d ↦ dtφ p.1 p.2) (Metric.ball t₀ δ ×ˢ Ω.carrier) ∧
      ContinuousOn (fun p : ℝ × Euclid d ↦ dtψ p.1 p.2) (Metric.ball t₀ δ ×ˢ Ω.carrier) ∧
      (∀ t ∈ Metric.ball t₀ δ, ∀ x ∈ Ω.carrier, HasDerivAt (fun s ↦ φ s x) (dtφ t x) t) ∧
      (∀ t ∈ Metric.ball t₀ δ, ∀ y ∈ Ω.carrier, HasDerivAt (fun s ↦ ψ s y) (dtψ t y) t))
    (hμ_deriv : ∀ x ∈ Ω.carrier,
      HasDerivAt (fun t ↦ μ t x) (-divergence (fun z ↦ C.μ z • u z) x) t₀)
    (hν_deriv : ∀ y ∈ Ω.carrier,
      HasDerivAt (fun t ↦ ν t y) (-divergence (fun z ↦ C.ν z • v z) y) t₀)
    (hμ_c1 : ContDiff ℝ 1 C.μ) (hν_c1 : ContDiff ℝ 1 C.ν)
    (hu_c1 : ContDiff ℝ 1 u) (hv_c1 : ContDiff ℝ 1 v)
    (hu_tan : ∀ x ∈ frontier Ω.carrier,
      u x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    (hv_tan : ∀ y ∈ frontier Ω.carrier,
      v y ∈ tangentConeAt ℝ≥0 Ω.carrier y ∧ -v y ∈ tangentConeAt ℝ≥0 Ω.carrier y) :
    let ζ := continuityRate C.μ u
    let η := continuityRate C.ν v
    let a0 := dtφ t₀
    let b0 := dtψ t₀
    (∀ x ∈ Ω.carrier, a0 x + tiltingOpT C b0 x = ζ x) ∧
    (∀ y ∈ Ω.carrier, b0 y + tiltingOpS C a0 y = η y) ∧
    ∃ c : ℝ, (∀ x ∈ Ω.carrier, a0 x = canonicalRateA C ζ η x + c) ∧
      (∀ y ∈ Ω.carrier, b0 y = canonicalRateB C ζ η y - c) := by
  intro ζ η a0 b0
  obtain ⟨δ, hδ_pos, hφ_c, hψ_c, hdtφ_c, hdtψ_c, hφ_d, hψ_d⟩ := hφψ_cont
  set r : ℝ := min (δ / 2) (min t₀ (1 - t₀))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  have hr_half : Metric.closedBall t₀ r ⊆ Metric.ball t₀ δ :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
  have hr_icc : Metric.closedBall t₀ r ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have h1 := ht.trans (min_le_right _ _)
    exact ⟨by linarith [(abs_le.mp h1).1, min_le_left t₀ (1 - t₀)],
      by linarith [(abs_le.mp h1).2, min_le_right t₀ (1 - t₀)]⟩
  have hr_compact : IsCompact (Metric.closedBall t₀ r) := isCompact_closedBall t₀ r
  have hpi_cont : ContinuousOn (fun p : ℝ × Euclid d × Euclid d ↦
      π0 p.2 * Real.exp (φ p.1 p.2.1 + ψ p.1 p.2.2))
      (Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) := by
    have h1 : ContinuousOn (fun p : ℝ × Euclid d × Euclid d ↦ φ p.1 p.2.1)
        (Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) :=
      hφ_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) ↦
          ⟨hr_half hp.1, hp.2.1⟩)
    have h2 : ContinuousOn (fun p : ℝ × Euclid d × Euclid d ↦ ψ p.1 p.2.2)
        (Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) :=
      hψ_c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) ↦
          ⟨hr_half hp.1, hp.2.2⟩)
    exact (hπ0_cont.comp continuousOn_snd
        (fun p (hp : p ∈ Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) ↦ hp.2)).mul
      (Real.continuous_exp.comp_continuousOn (h1.add h2))
  have hpi'_cont : ContinuousOn (fun p : ℝ × Euclid d × Euclid d ↦
      (dtφ p.1 p.2.1 + dtψ p.1 p.2.2) * (π0 p.2 * Real.exp (φ p.1 p.2.1 + ψ p.1 p.2.2)))
      (Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) := by
    have h1 : ContinuousOn (fun p : ℝ × Euclid d × Euclid d ↦ dtφ p.1 p.2.1)
        (Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) :=
      hdtφ_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) ↦
          ⟨hr_half hp.1, hp.2.1⟩)
    have h2 : ContinuousOn (fun p : ℝ × Euclid d × Euclid d ↦ dtψ p.1 p.2.2)
        (Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) :=
      hdtψ_c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Metric.closedBall t₀ r ×ˢ (Ω.carrier ×ˢ Ω.carrier)) ↦
          ⟨hr_half hp.1, hp.2.2⟩)
    exact (h1.add h2).mul hpi_cont
  obtain ⟨B₀, hB₀⟩ := (hr_compact.prod (Ω.isCompact.prod Ω.isCompact)).exists_bound_of_continuousOn
    hpi'_cont
  set B := max B₀ 0
  have hnormA : ∀ x ∈ Ω.carrier, a0 x + tiltingOpT C b0 x = ζ x := by
    intro x hx
    have hF_c : ∀ t ∈ Metric.ball t₀ r, ContinuousOn
        (fun y ↦ π0 (x, y) * Real.exp (φ t x + ψ t y)) Ω.carrier := fun t ht ↦
      hpi_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun _ hy ↦ ⟨Metric.ball_subset_closedBall ht, hx, hy⟩
    have hF'_c : ContinuousOn (fun y ↦ (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)))
        Ω.carrier :=
      hpi'_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun _ hy ↦ ⟨Metric.mem_closedBall_self hr_pos.le, hx, hy⟩
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Ω.vol) (x₀ := t₀)
      (s := Metric.ball t₀ r)
      (F := fun t y ↦ π0 (x, y) * Real.exp (φ t x + ψ t y))
      (F' := fun t y ↦ (dtφ t x + dtψ t y) * (π0 (x, y) * Real.exp (φ t x + ψ t y)))
      (bound := fun _ ↦ B) (Metric.ball_mem_nhds t₀ hr_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr_pos) fun t ht ↦
        (hF_c t ht).aestronglyMeasurable Ω.measurableSet)
      ((hF_c t₀ (Metric.mem_ball_self hr_pos)).integrableOn_compact Ω.isCompact)
      (hF'_c.aestronglyMeasurable Ω.measurableSet)
      (ae_restrict_of_forall_mem Ω.measurableSet fun y hy t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (hB₀ (t, (x, y)) ⟨Metric.ball_subset_closedBall ht, hx, hy⟩).trans (le_max_left _ _))
      (integrable_const B)
      (ae_restrict_of_forall_mem Ω.measurableSet fun y hy t ht ↦ by
        have ht_δ : t ∈ Metric.ball t₀ δ := hr_half (Metric.ball_subset_closedBall ht)
        have hsum : HasDerivAt (fun s ↦ φ s x + ψ s y) (dtφ t x + dtψ t y) t :=
          (hφ_d t ht_δ x hx).add (hψ_d t ht_δ y hy)
        have hexp := hsum.exp.const_mul (π0 (x, y))
        refine hexp.congr_deriv ?_; ring)).2
    have heq_μ : (fun t ↦ ∫ y in Ω.carrier, π0 (x, y) * Real.exp (φ t x + ψ t y)) =ᶠ[𝓝 t₀]
        fun t ↦ μ t x :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr_pos) fun t ht ↦
        (hπ_form t x (Classical.choose Ω.nonempty) (hr_icc (Metric.ball_subset_closedBall ht)) hx
          (Classical.choose_spec Ω.nonempty)).2.1
    change HasDerivAt (fun t ↦ ∫ y in Ω.carrier, π0 (x, y) * Real.exp (φ t x + ψ t y))
      (∫ y in Ω.carrier, (dtφ t₀ x + dtψ t₀ y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)))
      t₀ at hpar
    have hd_μ := hpar.congr_of_eventuallyEq (heq_μ.mono fun _ h ↦ h.symm)
    have heq_deriv : ∫ y in Ω.carrier,
        (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)) =
        -divergence (fun z ↦ C.μ z • u z) x :=
      hd_μ.unique (hμ_deriv x hx)
    have hsplit : ∫ y in Ω.carrier, (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)) =
        a0 x * C.μ x + tiltingOpT C b0 x * C.μ x := by
      have hc_eq : ∫ y in Ω.carrier, (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)) =
          ∫ y in Ω.carrier, (a0 x * C.π (x, y) + b0 y * C.π (x, y)) :=
        setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
          rw [(hπ_form t₀ x y (hr_icc (Metric.mem_closedBall_self hr_pos.le)) hx hy).1 rfl]; ring
      have hb0_cont' : ContinuousOn b0 Ω.carrier :=
        hdtψ_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨Metric.mem_ball_self hδ_pos, hy⟩
      have hi1 : IntegrableOn (fun y ↦ a0 x * C.π (x, y)) Ω.carrier volume :=
        (continuousOn_const.mul (C.π_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩)).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun y ↦ b0 y * C.π (x, y)) Ω.carrier volume :=
        (hb0_cont'.mul (C.π_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩)).integrableOn_compact Ω.isCompact
      rw [hc_eq, integral_add hi1 hi2, integral_const_mul, C.marginal_fst x hx, tiltingOpT_def,
        ← integral_mul_const]
      congr 1
      exact setIntegral_congr_fun Ω.measurableSet fun y _ ↦ by
        rw [condYGivenX_def]; field_simp [(C.μ_pos x hx).ne']
    rw [hsplit] at heq_deriv
    have hmul : (a0 x + tiltingOpT C b0 x) * C.μ x = -divergence (fun z ↦ C.μ z • u z) x := by
      linarith
    dsimp only [ζ]; rw [continuityRate_def]
    exact eq_div_of_mul_eq (C.μ_pos x hx).ne' hmul
  have hnormB : ∀ y ∈ Ω.carrier, b0 y + tiltingOpS C a0 y = η y := by
    intro y hy
    have hF_c : ∀ t ∈ Metric.ball t₀ r, ContinuousOn
        (fun x ↦ π0 (x, y) * Real.exp (φ t x + ψ t y)) Ω.carrier := fun t ht ↦
      hpi_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun _ hx ↦ ⟨Metric.ball_subset_closedBall ht, hx, hy⟩
    have hF'_c : ContinuousOn (fun x ↦ (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)))
        Ω.carrier :=
      hpi'_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun _ hx ↦ ⟨Metric.mem_closedBall_self hr_pos.le, hx, hy⟩
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Ω.vol) (x₀ := t₀)
      (s := Metric.ball t₀ r)
      (F := fun t x ↦ π0 (x, y) * Real.exp (φ t x + ψ t y))
      (F' := fun t x ↦ (dtφ t x + dtψ t y) * (π0 (x, y) * Real.exp (φ t x + ψ t y)))
      (bound := fun _ ↦ B) (Metric.ball_mem_nhds t₀ hr_pos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr_pos) fun t ht ↦
        (hF_c t ht).aestronglyMeasurable Ω.measurableSet)
      ((hF_c t₀ (Metric.mem_ball_self hr_pos)).integrableOn_compact Ω.isCompact)
      (hF'_c.aestronglyMeasurable Ω.measurableSet)
      (ae_restrict_of_forall_mem Ω.measurableSet fun x hx t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (hB₀ (t, (x, y)) ⟨Metric.ball_subset_closedBall ht, hx, hy⟩).trans (le_max_left _ _))
      (integrable_const B)
      (ae_restrict_of_forall_mem Ω.measurableSet fun x hx t ht ↦ by
        have ht_δ : t ∈ Metric.ball t₀ δ := hr_half (Metric.ball_subset_closedBall ht)
        have hsum : HasDerivAt (fun s ↦ φ s x + ψ s y) (dtφ t x + dtψ t y) t :=
          (hφ_d t ht_δ x hx).add (hψ_d t ht_δ y hy)
        have hexp := hsum.exp.const_mul (π0 (x, y))
        refine hexp.congr_deriv ?_; ring)).2
    have heq_ν : (fun t ↦ ∫ x in Ω.carrier, π0 (x, y) * Real.exp (φ t x + ψ t y)) =ᶠ[𝓝 t₀]
        fun t ↦ ν t y :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr_pos) fun t ht ↦
        (hπ_form t (Classical.choose Ω.nonempty) y (hr_icc (Metric.ball_subset_closedBall ht))
          (Classical.choose_spec Ω.nonempty) hy).2.2
    change HasDerivAt (fun t ↦ ∫ x in Ω.carrier, π0 (x, y) * Real.exp (φ t x + ψ t y))
      (∫ x in Ω.carrier, (dtφ t₀ x + dtψ t₀ y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)))
      t₀ at hpar
    have hd_ν := hpar.congr_of_eventuallyEq (heq_ν.mono fun _ h ↦ h.symm)
    have heq_deriv : ∫ x in Ω.carrier,
        (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)) =
        -divergence (fun z ↦ C.ν z • v z) y :=
      hd_ν.unique (hν_deriv y hy)
    have hsplit : ∫ x in Ω.carrier, (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)) =
        tiltingOpS C a0 y * C.ν y + b0 y * C.ν y := by
      have hc_eq : ∫ x in Ω.carrier, (a0 x + b0 y) * (π0 (x, y) * Real.exp (φ t₀ x + ψ t₀ y)) =
          ∫ x in Ω.carrier, (a0 x * C.π (x, y) + b0 y * C.π (x, y)) :=
        setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
          rw [(hπ_form t₀ x y (hr_icc (Metric.mem_closedBall_self hr_pos.le)) hx hy).1 rfl]; ring
      have ha0_cont' : ContinuousOn a0 Ω.carrier :=
        hdtφ_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx ↦ ⟨Metric.mem_ball_self hδ_pos, hx⟩
      have hi1 : IntegrableOn (fun x ↦ a0 x * C.π (x, y)) Ω.carrier volume :=
        (ha0_cont'.mul (C.π_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩)).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun x ↦ b0 y * C.π (x, y)) Ω.carrier volume :=
        (continuousOn_const.mul (C.π_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩)).integrableOn_compact Ω.isCompact
      rw [hc_eq, integral_add hi1 hi2, integral_const_mul, C.marginal_snd y hy, tiltingOpS_def,
        ← integral_mul_const]
      congr 1
      exact setIntegral_congr_fun Ω.measurableSet fun x _ ↦ by
        rw [condXGivenY_def]; field_simp [(C.ν_pos y hy).ne']
    rw [hsplit] at heq_deriv
    have hmul : (b0 y + tiltingOpS C a0 y) * C.ν y = -divergence (fun z ↦ C.ν z • v z) y := by
      linarith
    dsimp only [η]; rw [continuityRate_def]
    exact eq_div_of_mul_eq (C.ν_pos y hy).ne' hmul
  have hcompat : ∫ x in Ω.carrier, ζ x * C.μ x = ∫ y in Ω.carrier, η y * C.ν y := by
    have ha1 := integration_by_parts_c1 Ω hμ_c1 hu_c1 hu_tan (contDiff_const (c := (1 : ℝ)))
    have hb1 := integration_by_parts_c1 Ω hν_c1 hv_c1 hv_tan (contDiff_const (c := (1 : ℝ)))
    simp only [gradient_fun_const', inner_zero_left, zero_mul, integral_zero] at ha1 hb1
    have hlhs : ∫ x in Ω.carrier, ζ x * C.μ x =
        ∫ x in Ω.carrier, (1 : ℝ) * (-divergence (fun z ↦ C.μ z • u z) x) :=
      setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        dsimp only [ζ]; rw [continuityRate_def, one_mul]; field_simp [(C.μ_pos x hx).ne']
    have hrhs : ∫ y in Ω.carrier, η y * C.ν y =
        ∫ y in Ω.carrier, (1 : ℝ) * (-divergence (fun z ↦ C.ν z • v z) y) :=
      setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
        dsimp only [η]; rw [continuityRate_def, one_mul]; field_simp [(C.ν_pos y hy).ne']
    rw [hlhs, hrhs, ha1, hb1]
  have ha0_cont' : ContinuousOn a0 Ω.carrier :=
    hdtφ_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨Metric.mem_ball_self hδ_pos, hx⟩
  have hb0_cont' : ContinuousOn b0 Ω.carrier :=
    hdtψ_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨Metric.mem_ball_self hδ_pos, hy⟩
  have hζ_cont : ContinuousOn ζ Ω.carrier :=
    ((continuous_divergence_of_c1 (hμ_c1.smul hu_c1)).neg.continuousOn).div C.μ_cont
      fun x hx ↦ (C.μ_pos x hx).ne'
  have hη_cont : ContinuousOn η Ω.carrier :=
    ((continuous_divergence_of_c1 (hν_c1.smul hv_c1)).neg.continuousOn).div C.ν_cont
      fun y hy ↦ (C.ν_pos y hy).ne'
  exact ⟨hnormA, hnormB,
    (weakTiltingEnergy_minimal_iff_gauge C hζ_cont hη_cont hcompat ha0_cont' hb0_cont').2.mp
      ⟨hnormA, hnormB⟩⟩

end TiltingEnergy
end Papers.arxiv_2605_11944
