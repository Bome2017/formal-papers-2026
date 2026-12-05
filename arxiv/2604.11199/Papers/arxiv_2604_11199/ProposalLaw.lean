module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Greaves, "Extended One-Liners for the
   Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One", arXiv:2604.11199
   (v1), https://arxiv.org/abs/2604.11199v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11199.MixtureWeight
public import TauCeti.Probability.Distributions.Beta.PDF
public import TauCeti.Probability.Distributions.Beta.Quantile
public import TauCeti.Probability.Distributions.Beta.Uniform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jöhnk's Proposal Distribution, Joint $(P, S)$ Density, and Marginal Density $f_P(p)$

This module formalizes the distributional analysis of Jöhnk's proposal ratio
$P = \frac{U_1^{1/a}}{U_1^{1/a} + U_2^{1/(1-a)}}$ and sum $S = U_1^{1/a} + U_2^{1/(1-a)}$ from
Section 2 (`algorithm.tex`, lines 94–117) of Dylan Greaves, *Extended One-Liners for the Beta,
Gamma, and Dirichlet Distributions with Shape Parameters Below One* (`arXiv:2604.11199v1`):

1. **Power laws of $X = U_1^{1/a}$ and $Y = U_2^{1/(1-a)}$ (`algorithm.tex`, lines 94–99)**:
   - Pushing `uniformMeasure 0 1` forward by $u \mapsto u^{1/a}$ yields `betaMeasure a 1` with
     density $a x^{a - 1}$ on $(0, 1)$ (`map_rpow_inv_uniformMeasure`, `betaPDFReal_one_right`).
2. **Joint density of $(P, S)$ via the Jacobian $s$ (`algorithm.tex`, lines 100–112)**:
   - Coordinate change `ratioSumMap : (x, y) ↦ (x / (x + y), x + y)` and inverse
     `invRatioSumMap : (p, s) ↦ (p s, (1 - p) s)` with Jacobian determinant $s$
     (`det_fderivInvRatioSumMap`, `map_invRatioSumMap_withDensity`).
   - Support domain $D_{P, S} = \{ (p, s) \mid 0 < p < 1 \land 0 < s < \frac{1}{\max(p, 1 - p)} \}$
     (`jointPSSupport`) and joint density
     $f_{P, S}(p, s) = a(1 - a) p^{a - 1}(1 - p)^{-a} \mathbf{1}_{D_{P, S}}(p, s)$
     (`jointPSPDFReal`, `jointPSPDF`).
   - Exact Jacobian identity
     $s \cdot f_X(p s) f_Y((1 - p) s) = f_{P, S}(p, s)$ on $(0, 1) \times (0, \infty)$
     (`jointPS_jacobian_density_eq`) and pushforward law of $(P, S)$ under independent
     $U_1, U_2 \sim \mathrm{Unif}(0, 1)$ (`map_ratioSumMap_prod_betaMeasure_one`,
     `map_jointPS_prod_uniformMeasure`).
3. **Marginal density $f_P(p)$ (`algorithm.tex`, Equation `(3)` / `\label{eq:fp-marginal}`)**:
   - Integrating $f_{P, S}(p, s)$ over $0 < s < \frac{1}{\max(p, 1 - p)}$ yields
     $f_P(p) = a(1 - a) \frac{p^{a - 1}(1 - p)^{-a}}{\max(p, 1 - p)}$ on $(0, 1)$
     (`proposalPDFReal`, `proposalPDF`, `proposalMeasure`, `lintegral_jointPSPDF_snd`,
     `map_johnkRatio_prod_uniformMeasure`, `isProbabilityMeasure_proposalMeasure`,
     `integral_proposalPDFReal_eq_one`, `intervalIntegral_proposalPDFReal_zero_one`).

## Source correspondence

- `algorithm.tex`:
  - Lines 94–112: `map_rpow_inv_uniformMeasure`, `ratioSumMap`, `invRatioSumMap`,
    `jointPSSupport`, `jointPSPDFReal`, `jointPSPDF`, `jointPS_jacobian_density_eq`,
    `map_ratioSumMap_prod_betaMeasure_one`, `map_jointPS_prod_uniformMeasure`.
  - Lines 112–117 (`\label{eq:fp-marginal}`, Equation `(3)`): `proposalPDFReal`, `proposalPDF`,
    `proposalMeasure`, `lintegral_jointPSPDF_snd`, `map_johnkRatio_prod_uniformMeasure`,
    `isProbabilityMeasure_proposalMeasure`, `integral_proposalPDFReal_eq_one`,
    `intervalIntegral_proposalPDFReal_zero_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11199

/-! ### 1. Power Transformations of Uniform Variables -/

/-- For $a > 0$, pushing `uniformMeasure 0 1` forward by $u \mapsto u^{1/a}$ produces
`betaMeasure a 1` (`introduction.tex` line 43 and `algorithm.tex` lines 96–98). -/
theorem map_rpow_inv_uniformMeasure {a : ℝ} (ha : 0 < a) :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ u ^ (1 / a)) = betaMeasure a 1 := by
  rw [← betaMeasure_one_one, betaMeasure_map_rpow_one_right one_pos (one_div_pos.mpr ha),
    one_div_one_div]

/-- For $0 < a < 1$, pushing `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` forward by
$(u_1, u_2) \mapsto (u_1^{1/a}, u_2^{1/(1-a)})$ yields
`(betaMeasure a 1).prod (betaMeasure (1 - a) 1)`. -/
theorem map_prod_rpow_inv_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun u : ℝ × ℝ ↦ (u.1 ^ (1 / a), u.2 ^ (1 / (1 - a)))) =
      (betaMeasure a 1).prod (betaMeasure (1 - a) 1) := by
  change ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
      (Prod.map (fun u : ℝ ↦ u ^ (1 / a)) (fun u : ℝ ↦ u ^ (1 / (1 - a)))) =
    (betaMeasure a 1).prod (betaMeasure (1 - a) 1)
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_rpow_inv_uniformMeasure ha0, map_rpow_inv_uniformMeasure (sub_pos.mpr ha1)]

/-- On $(0, 1)$, the $\mathrm{Beta}(a, 1)$ real density simplifies to $a x^{a - 1}$ for $a > 0$. -/
theorem betaPDFReal_one_right {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    betaPDFReal a 1 x = a * x ^ (a - 1) := by
  rw [betaPDFReal, ite_eq_left ⟨hx0, hx1⟩, ProbabilityTheory.beta_one_right ha, one_div_one_div,
    sub_self, Real.rpow_zero, mul_one]

/-! ### 2. Ratio-and-Sum Coordinate Change and Joint $(P, S)$ Density -/

/-- The positive quadrant $(0, \infty) \times (0, \infty)$. -/
def ratioSumSource : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- The target domain $(0, 1) \times (0, \infty)$ for the $(P, S)$ coordinate change. -/
def ratioSumTarget : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0

/-- The ratio-and-sum coordinate transformation $(x, y) \mapsto (x / (x + y), x + y)$
(`algorithm.tex`, lines 100–103). -/
def ratioSumMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (z.1 + z.2), z.1 + z.2)

/-- The inverse coordinate transformation $(p, s) \mapsto (p s, (1 - p) s)$
(`algorithm.tex`, line 104). -/
def invRatioSumMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * z.2, (1 - z.1) * z.2)

/-- Measurability of `ratioSumMap`. -/
@[fun_prop]
theorem measurable_ratioSumMap : Measurable ratioSumMap := by
  unfold ratioSumMap; fun_prop

/-- Measurability of `invRatioSumMap`. -/
@[fun_prop]
theorem measurable_invRatioSumMap : Measurable invRatioSumMap := by
  unfold invRatioSumMap; fun_prop

/-- `invRatioSumMap` maps `ratioSumTarget` into `ratioSumSource`. -/
theorem invRatioSumMap_mem_source {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    invRatioSumMap z ∈ ratioSumSource :=
  ⟨mul_pos hz.1.1 hz.2, mul_pos (sub_pos.mpr hz.1.2) hz.2⟩

/-- `ratioSumMap` maps `ratioSumSource` into `ratioSumTarget`. -/
theorem ratioSumMap_mem_target {z : ℝ × ℝ} (hz : z ∈ ratioSumSource) :
    ratioSumMap z ∈ ratioSumTarget := by
  have hz1 : 0 < z.1 := hz.1
  have hz2 : 0 < z.2 := hz.2
  have hsum : 0 < z.1 + z.2 := add_pos hz1 hz2
  exact ⟨⟨div_pos hz1 hsum, (div_lt_one hsum).mpr (by linarith)⟩, hsum⟩

/-- `ratioSumMap` is a left inverse to `invRatioSumMap` on `ratioSumTarget`. -/
theorem ratioSumMap_invRatioSumMap {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    ratioSumMap (invRatioSumMap z) = z := by
  rcases z with ⟨p, s⟩
  have hs : s ≠ 0 := hz.2.ne'
  apply Prod.ext
  · dsimp [ratioSumMap, invRatioSumMap]; field_simp; ring
  · dsimp [ratioSumMap, invRatioSumMap]; ring

/-- `invRatioSumMap` is a left inverse to `ratioSumMap` on `ratioSumSource`. -/
theorem invRatioSumMap_ratioSumMap {z : ℝ × ℝ} (hz : z ∈ ratioSumSource) :
    invRatioSumMap (ratioSumMap z) = z := by
  rcases z with ⟨x, y⟩
  have hsum : x + y ≠ 0 := (add_pos hz.1 hz.2).ne'
  apply Prod.ext
  · dsimp [ratioSumMap, invRatioSumMap]; field_simp
  · dsimp [ratioSumMap, invRatioSumMap]; field_simp; ring

/-- `invRatioSumMap` maps `ratioSumTarget` bijectively onto `ratioSumSource`. -/
theorem invRatioSumMap_image_target :
    invRatioSumMap '' ratioSumTarget = ratioSumSource := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact invRatioSumMap_mem_source hz
  · intro z hz; exact ⟨ratioSumMap z, ratioSumMap_mem_target hz, invRatioSumMap_ratioSumMap hz⟩

/-- `invRatioSumMap` is injective on `ratioSumTarget`. -/
theorem invRatioSumMap_injOn : InjOn invRatioSumMap ratioSumTarget := by
  intro z hz w hw hzw
  rw [← ratioSumMap_invRatioSumMap hz, ← ratioSumMap_invRatioSumMap hw, hzw]

/-- The Fréchet derivative of `invRatioSumMap` at $z = (p, s)$. -/
def fderivInvRatioSumMap (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![z.2, z.1; -z.2, 1 - z.1]).toContinuousLinearMap

/-- `invRatioSumMap` has Fréchet derivative `fderivInvRatioSumMap z` at $z$. -/
theorem hasFDerivAt_invRatioSumMap (z : ℝ × ℝ) :
    HasFDerivAt invRatioSumMap (fderivInvRatioSumMap z) z := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hone : HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) z :=
    hasFDerivAt_const (𝕜 := ℝ) 1 z
  unfold fderivInvRatioSumMap invRatioSumMap
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜 := ℝ) (hfst.mul hsnd) ((hone.sub hfst).mul hsnd) using 2
  all_goals try simp only [Pi.sub_apply]
  all_goals module

/-- The Jacobian determinant of `invRatioSumMap : (p, s) ↦ (p s, (1 - p) s)` is $s$
(`algorithm.tex`, line 104). -/
theorem det_fderivInvRatioSumMap (z : ℝ × ℝ) :
    (fderivInvRatioSumMap z).det = z.2 := by
  unfold fderivInvRatioSumMap
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Pushing Lebesgue measure on `ratioSumTarget` weighted by the Jacobian $s$ forward by
`invRatioSumMap` yields Lebesgue measure on `ratioSumSource`. -/
theorem map_invRatioSumMap_withDensity :
    Measure.map invRatioSumMap
        ((volume.restrict ratioSumTarget).withDensity fun z ↦ ENNReal.ofReal z.2) =
      volume.restrict ratioSumSource := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have heq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal z.2) =ᵐ[volume.restrict ratioSumTarget]
      fun z ↦ ENNReal.ofReal |(fderivInvRatioSumMap z).det| := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with z hz
    rw [det_fderivInvRatioSumMap, abs_of_pos hz.2]
  rw [withDensity_congr_ae heq, ← invRatioSumMap_image_target]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    (measurableSet_Ioo.prod measurableSet_Ioi).nullMeasurableSet
    (fun z _ ↦ (hasFDerivAt_invRatioSumMap z).hasFDerivWithinAt) invRatioSumMap_injOn

/-- The support region $D_{P, S} = \{ (p, s) \in \mathbb{R}^2 \mid 0 < p < 1 \land
0 < s < \frac{1}{\max(p, 1 - p)} \}$ of $(P, S)$ (`algorithm.tex`, line 112). -/
def jointPSSupport : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 / max z.1 (1 - z.1)}

/-- Measurability of `jointPSSupport`. -/
theorem measurableSet_jointPSSupport : MeasurableSet jointPSSupport := by
  unfold jointPSSupport
  have h1 : MeasurableSet {z : ℝ × ℝ | (0 : ℝ) < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {z : ℝ × ℝ | z.1 < (1 : ℝ)} :=
    measurableSet_lt measurable_fst measurable_const
  have h3 : MeasurableSet {z : ℝ × ℝ | (0 : ℝ) < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h4 : MeasurableSet {z : ℝ × ℝ | z.2 < (1 : ℝ) / max z.1 (1 - z.1)} :=
    measurableSet_lt measurable_snd
      (measurable_const.div (measurable_fst.max (measurable_const.sub measurable_fst)))
  exact h1.inter (h2.inter (h3.inter h4))

/-- Every point of `jointPSSupport` lies in `ratioSumTarget = (0, 1) × (0, ∞)`. -/
theorem jointPSSupport_subset_ratioSumTarget :
    jointPSSupport ⊆ ratioSumTarget := by
  rintro ⟨p, s⟩ ⟨hp0, hp1, hs0, -⟩
  exact ⟨⟨hp0, hp1⟩, hs0⟩

/-- For $z = (p, s) \in (0, 1) \times (0, \infty)$, `invRatioSumMap (p, s) = (p s, (1 - p) s)`
lands in $(0, 1) \times (0, 1)$ if and only if $(p, s) \in \mathrm{jointPSSupport}$
(`algorithm.tex`, lines 104–112). -/
theorem invRatioSumMap_mem_Ioo_prod_Ioo_iff {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    invRatioSumMap z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔ z ∈ jointPSSupport := by
  rcases z with ⟨p, s⟩
  have hp0 : 0 < p := hz.1.1
  have hp1 : p < 1 := hz.1.2
  have hs0 : 0 < s := hz.2
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmax : 0 < max p (1 - p) := max_self_one_sub_pos hp0
  simp only [invRatioSumMap, mem_prod, mem_Ioo, jointPSSupport, mem_ofPred_eq,
    mul_pos hp0 hs0, mul_pos h1p hs0, hp0, hp1, hs0, true_and]
  rw [lt_div_iff₀ hmax, mul_max_of_nonneg _ _ hs0.le, max_lt_iff, mul_comm s p,
    mul_comm s (1 - p)]

/-- The joint real density $f_{P, S}(p, s) = a(1 - a) p^{a - 1}(1 - p)^{-a}$ on `jointPSSupport`
(`algorithm.tex`, lines 107–112). -/
def jointPSPDFReal (a p s : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 ∧ 0 < s ∧ s < 1 / max p (1 - p) then
    a * (1 - a) * p ^ (a - 1) * (1 - p) ^ (-a)
  else
    0

/-- The `ℝ≥0∞`-valued joint density of $(P, S)$. -/
def jointPSPDF (a : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (jointPSPDFReal a z.1 z.2)

/-- Nonnegativity of `jointPSPDFReal a p s` for $0 < a < 1$. -/
theorem jointPSPDFReal_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p s : ℝ) :
    0 ≤ jointPSPDFReal a p s := by
  unfold jointPSPDFReal
  split_ifs with h
  · rcases h with ⟨hp0, hp1, -, -⟩
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  · exact le_rfl

/-- Measurability of `jointPSPDFReal a` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_jointPSPDFReal (a : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ jointPSPDFReal a z.1 z.2) := by
  unfold jointPSPDFReal
  exact Measurable.ite measurableSet_jointPSSupport (by fun_prop) measurable_const

/-- Measurability of `jointPSPDF a` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_jointPSPDF (a : ℝ) :
    Measurable (jointPSPDF a) :=
  (measurable_jointPSPDFReal a).ennreal_ofReal

/-- **Jacobian density identity for $(P, S)$ (`algorithm.tex`, lines 106–111)**:
For $0 < a < 1$ and $z = (p, s) \in (0, 1) \times (0, \infty)$,
$s \cdot f_X(p s) f_Y((1 - p) s) = f_{P, S}(p, s)$. -/
theorem jointPS_jacobian_density_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    z.2 * (betaPDFReal a 1 (invRatioSumMap z).1 * betaPDFReal (1 - a) 1 (invRatioSumMap z).2) =
      jointPSPDFReal a z.1 z.2 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  by_cases hmem : z ∈ jointPSSupport
  · have hbg : invRatioSumMap z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
      (invRatioSumMap_mem_Ioo_prod_Ioo_iff hz).mpr hmem
    rcases z with ⟨p, s⟩
    rcases hz with ⟨⟨hp0, hp1⟩, hs0⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hcond : 0 < p ∧ p < 1 ∧ 0 < s ∧ s < 1 / max p (1 - p) := hmem
    rw [betaPDFReal_one_right ha0 hbg.1.1 hbg.1.2,
      betaPDFReal_one_right h1a hbg.2.1 hbg.2.2,
      jointPSPDFReal, ite_eq_left hcond]
    dsimp [invRatioSumMap]
    rw [show 1 - a - 1 = -a by ring, Real.mul_rpow hp0.le hs0.le,
      Real.mul_rpow h1p.le hs0.le]
    have hs_cancel : s * s ^ (a - 1) * s ^ (-a) = 1 := by
      calc s * s ^ (a - 1) * s ^ (-a)
          = s ^ (1 : ℝ) * s ^ (a - 1) * s ^ (-a) := by rw [Real.rpow_one]
        _ = s ^ ((1 : ℝ) + (a - 1) + (-a)) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
        _ = s ^ (0 : ℝ) := by ring_nf
        _ = 1 := Real.rpow_zero s
    calc s * (a * (p ^ (a - 1) * s ^ (a - 1)) * ((1 - a) * ((1 - p) ^ (-a) * s ^ (-a))))
        = a * (1 - a) * p ^ (a - 1) * (1 - p) ^ (-a) * (s * s ^ (a - 1) * s ^ (-a)) := by ring
      _ = a * (1 - a) * p ^ (a - 1) * (1 - p) ^ (-a) := by rw [hs_cancel, mul_one]
  · have hbg : invRatioSumMap z ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
      fun h ↦ hmem ((invRatioSumMap_mem_Ioo_prod_Ioo_iff hz).mp h)
    have hcond : ¬ (0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 / max z.1 (1 - z.1)) := hmem
    rw [jointPSPDFReal, ite_eq_right hcond]
    simp only [mem_prod, mem_Ioo, not_and_or] at hbg
    rcases hbg with (h1 | h1) | (h2 | h2)
    · rw [betaPDFReal, ite_eq_right (fun h ↦ h1 h.1), zero_mul, mul_zero]
    · rw [betaPDFReal, ite_eq_right (fun h ↦ h1 h.2), zero_mul, mul_zero]
    · nth_rw 2 [betaPDFReal]; rw [ite_eq_right (fun h ↦ h2 h.1), mul_zero, mul_zero]
    · nth_rw 2 [betaPDFReal]; rw [ite_eq_right (fun h ↦ h2 h.2), mul_zero, mul_zero]

private theorem jointPS_jacobian_density_ennreal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {z : ℝ × ℝ} (hz : z ∈ ratioSumTarget) :
    ENNReal.ofReal z.2 *
        (betaPDF a 1 (invRatioSumMap z).1 * betaPDF (1 - a) 1 (invRatioSumMap z).2) =
      jointPSPDF a z := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  simp only [betaPDF, jointPSPDF]
  rw [← ENNReal.ofReal_mul (betaPDFReal_nonneg ha0 one_pos _),
    ← ENNReal.ofReal_mul hz.2.le,
    jointPS_jacobian_density_eq ha0 ha1 hz]

private theorem ae_mem_ratioSumTarget_jointPS (a : ℝ) :
    ∀ᵐ z ∂volume.withDensity (jointPSPDF a), z ∈ ratioSumTarget := by
  rw [ae_withDensity_iff (measurable_jointPSPDF a)]
  refine ae_of_all _ fun z hne ↦ ?_
  apply jointPSSupport_subset_ratioSumTarget
  by_contra hnot
  have hcond : ¬ (0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 / max z.1 (1 - z.1)) := hnot
  apply hne
  rw [jointPSPDF, jointPSPDFReal, ite_eq_right hcond, ENNReal.ofReal_zero]

private theorem ae_mem_ratioSumSource_prod_betaMeasure_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ᵐ z ∂(betaMeasure a 1).prod (betaMeasure (1 - a) 1), z ∈ ratioSumSource := by
  have _ := isProbabilityMeasureBeta ha0 one_pos
  have _ := isProbabilityMeasureBeta (sub_pos.mpr ha1) one_pos
  unfold ratioSumSource
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
  filter_upwards [ae_mem_Ioo_betaMeasure a 1] with x hx
  filter_upwards [ae_mem_Ioo_betaMeasure (1 - a) 1] with y hy
  exact ⟨hx.1, hy.1⟩

/-- Pushing `volume.withDensity (jointPSPDF a)` forward by the inverse coordinate map
`invRatioSumMap : (p, s) ↦ (p s, (1 - p) s)` yields
`(betaMeasure a 1).prod (betaMeasure (1 - a) 1)`. -/
theorem map_invRatioSumMap_jointPS {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (volume.withDensity (jointPSPDF a)).map invRatioSumMap =
      (betaMeasure a 1).prod (betaMeasure (1 - a) 1) := by
  let betaProdPDF : ℝ × ℝ → ℝ≥0∞ := fun z ↦ betaPDF a 1 z.1 * betaPDF (1 - a) 1 z.2
  have hmeas_prod : Measurable betaProdPDF :=
    ((TauCeti.Probability.measurable_betaPDF a 1).comp measurable_fst).mul
      ((TauCeti.Probability.measurable_betaPDF (1 - a) 1).comp measurable_snd)
  have hprod_eq : (betaMeasure a 1).prod (betaMeasure (1 - a) 1) =
      volume.withDensity betaProdPDF := by
    rw [betaMeasure, betaMeasure,
      prod_withDensity (TauCeti.Probability.measurable_betaPDF a 1)
        (TauCeti.Probability.measurable_betaPDF (1 - a) 1),
      ← Measure.volume_eq_prod]
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_ratioSumTarget_jointPS a),
    ← Measure.restrict_eq_self_of_ae_mem (ae_mem_ratioSumSource_prod_betaMeasure_one ha0 ha1),
    hprod_eq]
  unfold ratioSumTarget ratioSumSource
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Ioi),
    restrict_withDensity (measurableSet_Ioi.prod measurableSet_Ioi)]
  ext q hq
  rw [Measure.map_apply measurable_invRatioSumMap hq,
    withDensity_apply _ (measurable_invRatioSumMap hq), withDensity_apply _ hq,
    ← lintegral_indicator (measurable_invRatioSumMap hq), ← lintegral_indicator hq]
  calc ∫⁻ z in ratioSumTarget, (invRatioSumMap ⁻¹' q).indicator (jointPSPDF a) z
      = ∫⁻ z in ratioSumTarget,
          ENNReal.ofReal z.2 * (q.indicator betaProdPDF) (invRatioSumMap z) := by
        refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi) fun z hz ↦ ?_
        by_cases hzq : invRatioSumMap z ∈ q
        · have hzq' : z ∈ invRatioSumMap ⁻¹' q := hzq
          rw [indicator_of_mem hzq', indicator_of_mem hzq]
          exact (jointPS_jacobian_density_ennreal ha0 ha1 hz).symm
        · have hzq' : z ∉ invRatioSumMap ⁻¹' q := hzq
          rw [indicator_of_notMem hzq', indicator_of_notMem hzq, mul_zero]
    _ = ∫⁻ z, q.indicator betaProdPDF z ∂Measure.map invRatioSumMap
          ((volume.restrict ratioSumTarget).withDensity fun z ↦ ENNReal.ofReal z.2) := by
        have hf := hmeas_prod.indicator hq
        have hcomp : Measurable (fun z ↦ q.indicator betaProdPDF (invRatioSumMap z)) :=
          hf.comp measurable_invRatioSumMap
        rw [lintegral_map hf measurable_invRatioSumMap,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hcomp]
        rfl
    _ = ∫⁻ z in ratioSumSource, q.indicator betaProdPDF z := by
        rw [map_invRatioSumMap_withDensity]

/-- Pushing `(betaMeasure a 1).prod (betaMeasure (1 - a) 1)` forward by
`ratioSumMap : (x, y) ↦ (x / (x + y), x + y)` produces `volume.withDensity (jointPSPDF a)`
(`algorithm.tex`, lines 104–112). -/
theorem map_ratioSumMap_prod_betaMeasure_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((betaMeasure a 1).prod (betaMeasure (1 - a) 1)).map ratioSumMap =
      volume.withDensity (jointPSPDF a) := by
  rw [← map_invRatioSumMap_jointPS ha0 ha1,
    Measure.map_map measurable_ratioSumMap measurable_invRatioSumMap]
  calc Measure.map (ratioSumMap ∘ invRatioSumMap) (volume.withDensity (jointPSPDF a))
      = Measure.map id (volume.withDensity (jointPSPDF a)) := by
        apply Measure.map_congr
        filter_upwards [ae_mem_ratioSumTarget_jointPS a] with z hz
        exact ratioSumMap_invRatioSumMap hz
    _ = volume.withDensity (jointPSPDF a) := Measure.map_id

/-- **Joint distribution of $(P, S)$ under independent standard uniform inputs
(`algorithm.tex`, lines 94–112)**:
For $0 < a < 1$, pushing `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` forward by
$(u_1, u_2) \mapsto \left(P(u_1, u_2), u_1^{1/a} + u_2^{1/(1-a)}\right)$ yields
`volume.withDensity (jointPSPDF a)`. -/
theorem map_jointPS_prod_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun u : ℝ × ℝ ↦ (johnkRatio a u.1 u.2, u.1 ^ (1 / a) + u.2 ^ (1 / (1 - a)))) =
      volume.withDensity (jointPSPDF a) := by
  have hcomp : (fun u : ℝ × ℝ ↦ (johnkRatio a u.1 u.2, u.1 ^ (1 / a) + u.2 ^ (1 / (1 - a)))) =
      ratioSumMap ∘ (fun u : ℝ × ℝ ↦ (u.1 ^ (1 / a), u.2 ^ (1 / (1 - a)))) := rfl
  rw [hcomp, ← Measure.map_map measurable_ratioSumMap (by fun_prop),
    map_prod_rpow_inv_uniformMeasure ha0 ha1, map_ratioSumMap_prod_betaMeasure_one ha0 ha1]

/-! ### 3. Marginal Density $f_P(p)$ of Jöhnk's Proposal Ratio -/

/-- The marginal real density
$f_P(p) = a(1 - a) \frac{p^{a - 1}(1 - p)^{-a}}{\max(p, 1 - p)}$ for $0 < p < 1$, and $0$ otherwise
(`algorithm.tex`, Equation `(3)` / `\label{eq:fp-marginal}`). -/
def proposalPDFReal (a p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then
    a * (1 - a) * (p ^ (a - 1) * (1 - p) ^ (-a) / max p (1 - p))
  else
    0

/-- Definitional expansion of `proposalPDFReal a p`. -/
theorem proposalPDFReal_def (a p : ℝ) :
    proposalPDFReal a p =
      if 0 < p ∧ p < 1 then
        a * (1 - a) * (p ^ (a - 1) * (1 - p) ^ (-a) / max p (1 - p))
      else
        0 :=
  rfl

/-- The `ℝ≥0∞`-valued marginal density of $P$. -/
def proposalPDF (a p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (proposalPDFReal a p)

/-- Definitional expansion of `proposalPDF a p`. -/
theorem proposalPDF_def (a p : ℝ) :
    proposalPDF a p = ENNReal.ofReal (proposalPDFReal a p) :=
  rfl

/-- The proposal distribution on $\mathbb{R}$ with density `proposalPDF a`. -/
def proposalMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity (proposalPDF a)

/-- Definitional expansion of `proposalMeasure a`. -/
theorem proposalMeasure_def (a : ℝ) :
    proposalMeasure a = volume.withDensity (proposalPDF a) :=
  rfl

/-- Nonnegativity of `proposalPDFReal a p` for $0 < a < 1$. -/
theorem proposalPDFReal_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : ℝ) :
    0 ≤ proposalPDFReal a p := by
  unfold proposalPDFReal
  split_ifs with h
  · rcases h with ⟨hp0, hp1⟩
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hmax : 0 < max p (1 - p) := max_self_one_sub_pos hp0
    positivity
  · exact le_rfl

/-- Strict positivity of `proposalPDFReal a p` for $0 < a < 1$ and $0 < p < 1$. -/
theorem proposalPDFReal_pos {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < proposalPDFReal a p := by
  rw [proposalPDFReal, ite_eq_left ⟨hp0, hp1⟩]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmax : 0 < max p (1 - p) := max_self_one_sub_pos hp0
  positivity

/-- Measurability of `proposalPDFReal a`. -/
@[fun_prop]
theorem measurable_proposalPDFReal (a : ℝ) :
    Measurable (proposalPDFReal a) := by
  unfold proposalPDFReal
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- Measurability of `proposalPDF a`. -/
@[fun_prop]
theorem measurable_proposalPDF (a : ℝ) :
    Measurable (proposalPDF a) :=
  (measurable_proposalPDFReal a).ennreal_ofReal

/-- Almost every point under `proposalMeasure a` lies in $(0, 1)$. -/
theorem ae_mem_Ioo_proposalMeasure (a : ℝ) :
    ∀ᵐ p ∂proposalMeasure a, p ∈ Ioo (0 : ℝ) 1 := by
  unfold proposalMeasure
  rw [ae_withDensity_iff (measurable_proposalPDF a)]
  refine ae_of_all _ fun p hne ↦ ?_
  by_contra hnot
  have hcond : ¬ (0 < p ∧ p < 1) := hnot
  apply hne
  simp [proposalPDF, proposalPDFReal, ite_eq_right hcond]

/-- **Marginalization of $S$ from the joint density $f_{P, S}(p, s)$ (`algorithm.tex`,
lines 112–116)**:
For every $p \in \mathbb{R}$ and $0 < a < 1$, integrating `jointPSPDF a (p, s)` with respect to $s$
yields `proposalPDF a p`. -/
theorem lintegral_jointPSPDF_snd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : ℝ) :
    (∫⁻ s : ℝ, jointPSPDF a (p, s)) = proposalPDF a p := by
  by_cases hp : 0 < p ∧ p < 1
  · rcases hp with ⟨hp0, hp1⟩
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hmax : 0 < max p (1 - p) := max_self_one_sub_pos hp0
    let c : ℝ := a * (1 - a) * p ^ (a - 1) * (1 - p) ^ (-a)
    have hc_pos : 0 ≤ c := by positivity
    have hslice : (fun s : ℝ ↦ jointPSPDF a (p, s)) =
        (Ioo 0 (1 / max p (1 - p))).indicator (fun _ ↦ ENNReal.ofReal c) := by
      ext s
      by_cases hs : s ∈ Ioo 0 (1 / max p (1 - p))
      · have hcond : 0 < p ∧ p < 1 ∧ 0 < s ∧ s < 1 / max p (1 - p) := ⟨hp0, hp1, hs.1, hs.2⟩
        rw [indicator_of_mem hs, jointPSPDF, jointPSPDFReal, ite_eq_left hcond]
      · have hcond : ¬ (0 < p ∧ p < 1 ∧ 0 < s ∧ s < 1 / max p (1 - p)) :=
          fun h ↦ hs ⟨h.2.2.1, h.2.2.2⟩
        rw [indicator_of_notMem hs, jointPSPDF, jointPSPDFReal, ite_eq_right hcond,
          ENNReal.ofReal_zero]
    rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      sub_zero, ← ENNReal.ofReal_mul hc_pos, proposalPDF, proposalPDFReal,
      ite_eq_left ⟨hp0, hp1⟩]
    congr 1
    ring
  · have hslice : (fun s : ℝ ↦ jointPSPDF a (p, s)) = fun _ ↦ (0 : ℝ≥0∞) := by
      ext s
      have hcond : ¬ (0 < p ∧ p < 1 ∧ 0 < s ∧ s < 1 / max p (1 - p)) := fun h ↦ hp ⟨h.1, h.2.1⟩
      rw [jointPSPDF, jointPSPDFReal, ite_eq_right hcond, ENNReal.ofReal_zero]
    rw [hslice, lintegral_const, zero_mul, proposalPDF, proposalPDFReal, ite_eq_right hp,
      ENNReal.ofReal_zero]

/-- **Marginal law of Jöhnk's ratio $P = \frac{U_1^{1/a}}{U_1^{1/a} + U_2^{1/(1-a)}}$
(`algorithm.tex`, Equation `(3)` / `\label{eq:fp-marginal}`)**:
For $0 < a < 1$, pushing `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` forward by
`johnkRatio a` yields `proposalMeasure a`. -/
theorem map_johnkRatio_prod_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun u : ℝ × ℝ ↦ johnkRatio a u.1 u.2) =
      proposalMeasure a := by
  have hfst : (fun u : ℝ × ℝ ↦ johnkRatio a u.1 u.2) =
      Prod.fst ∘ (fun u : ℝ × ℝ ↦ (johnkRatio a u.1 u.2, u.1 ^ (1 / a) + u.2 ^ (1 / (1 - a)))) :=
    rfl
  rw [hfst, ← Measure.map_map measurable_fst (by fun_prop),
    map_jointPS_prod_uniformMeasure ha0 ha1]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    proposalMeasure, withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    Measure.volume_eq_prod]
  have hmeas_ind : Measurable ((Prod.fst ⁻¹' s).indicator (jointPSPDF a)) :=
    (measurable_jointPSPDF a).indicator (measurable_fst hs)
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  by_cases hps : p ∈ s
  · have hslice : (fun y : ℝ ↦ (Prod.fst ⁻¹' s).indicator (jointPSPDF a) (p, y)) =
        fun y ↦ jointPSPDF a (p, y) := by
      ext y
      have hmem : (p, y) ∈ Prod.fst ⁻¹' s := hps
      exact indicator_of_mem hmem (jointPSPDF a)
    rw [hslice, lintegral_jointPSPDF_snd ha0 ha1 p, indicator_of_mem hps]
  · have hslice : (fun y : ℝ ↦ (Prod.fst ⁻¹' s).indicator (jointPSPDF a) (p, y)) =
        fun _ ↦ (0 : ℝ≥0∞) := by
      ext y
      have hnot : (p, y) ∉ Prod.fst ⁻¹' s := hps
      exact indicator_of_notMem hnot (jointPSPDF a)
    rw [hslice, lintegral_const, zero_mul, indicator_of_notMem hps]

/-- For $0 < a < 1$, `proposalMeasure a` is a probability measure. -/
theorem isProbabilityMeasure_proposalMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsProbabilityMeasure (proposalMeasure a) := by
  rw [← map_johnkRatio_prod_uniformMeasure ha0 ha1]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_johnkRatio a).aemeasurable).mpr
    inferInstance

/-- For $0 < a < 1$, `proposalPDF a` integrates to `1` over $\mathbb{R}$. -/
@[simp]
theorem lintegral_proposalPDF_eq_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫⁻ p : ℝ, proposalPDF a p) = 1 := by
  have hprob := (isProbabilityMeasure_proposalMeasure ha0 ha1).measure_univ
  simpa [proposalMeasure] using hprob

/-- For $0 < a < 1$, `proposalPDFReal a` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_proposalPDFReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Integrable (proposalPDFReal a) volume := by
  refine ⟨(measurable_proposalPDFReal a).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (proposalPDFReal_nonneg ha0 ha1))]
  change (∫⁻ p : ℝ, proposalPDF a p) < ⊤
  rw [lintegral_proposalPDF_eq_one ha0 ha1]
  exact ENNReal.one_lt_top

/-- For $0 < a < 1$, `proposalPDFReal a` integrates to `1` (`algorithm.tex`, line 158). -/
@[simp]
theorem integral_proposalPDFReal_eq_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ p : ℝ, proposalPDFReal a p) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (proposalPDFReal_nonneg ha0 ha1))
    (measurable_proposalPDFReal a).aestronglyMeasurable]
  change (∫⁻ p : ℝ, proposalPDF a p).toReal = 1
  rw [lintegral_proposalPDF_eq_one ha0 ha1, ENNReal.toReal_one]

/-- Interval integral form of `integral_proposalPDFReal_eq_one` on `0..1`
(`algorithm.tex`, lines 157–158). -/
@[simp]
theorem intervalIntegral_proposalPDFReal_zero_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ p in (0 : ℝ)..1, proposalPDFReal a p) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcompl : ∀ p ∉ Ioo (0 : ℝ) 1, proposalPDFReal a p = 0 := by
    intro p hp
    have hcond : ¬ (0 < p ∧ p < 1) := hp
    simp [proposalPDFReal, ite_eq_right hcond]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact integral_proposalPDFReal_eq_one ha0 ha1

end Papers.arxiv_2604_11199
