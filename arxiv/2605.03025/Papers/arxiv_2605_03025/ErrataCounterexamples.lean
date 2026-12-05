module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03025.AxialMetricFamily
public import Papers.arxiv_2605_03025.AxialMetricVariation
public import Papers.arxiv_2605_03025.AxialPerturbations
public import Papers.arxiv_2605_03025.DadhichWormhole
public import Papers.arxiv_2605_03025.FluidMasterEquations
public import Papers.arxiv_2605_03025.NearThroatAsymptotics
public import Papers.arxiv_2605_03025.PerturbativeLove
public import Papers.arxiv_2605_03025.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_03025.WormholeCurvature

/-!
# Counterexamples and Repaired Statements for Source Notes (`arXiv:2605.03025v2`)

Constructs Lean-verified counterexamples on genuine canonical carriers (`wormholeMetric`,
`dadhichMetric`, `axialMetricFamily`, `fluidTensorFamilyCase1/2`, `diffOpO`, `exactSolution1/2`)
for each of the 6 discrepancies identified in `main.tex`
(`arXiv:2605.03025v2`), paired with the repaired statements:

1. **Sec. 2 (`\label{sec-2}`, `main.tex:93`)** (`b(r) / r → 0` as `r → 0` vs. `r → ∞`):
   `erratum1_shape_limit`.
2. **Sec. 3 (`\label{G-r-Phi}`, `main.tex:139–144`)** (`δG_{rφ}` missing `1/2` factor on
   `R h_{rφ}` and scalar curvature `R` misprint): `erratum3_deltaG_13_half_factor`.
3. **Sec. 3 (`main.tex:157`)** (`δT_{rθ} = p_t h_{rφ}` index misprint):
   `erratum4_deltaT_12_vs_13`.
4. **Sec. 4 (`\label{sec-4}`, `main.tex:278–283`)** (`c₁` inside `log` in Case 2 `h₀₁` and
   `O(r⁻¹)` source truncation): `erratum5_case2_c1_inside_log`.
5. **App. A (`\label{source-near-thraor-1}`, `main.tex:404`)** (near-throat approximated source
   `S[r]`): `erratum6_near_throat_source`.
6. **App. A (`\label{app-A}`, `main.tex:418–419`)** (`1/r²` tidal Love term in the exact
   unapproximated ODE): `erratum7_exact_love_nonvanishing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Asymptotics Bundle CovariantDerivative Filter Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### Erratum 1: `b(r) / r → 0` as `r → 0` vs. `r → ∞` (`\label{sec-2}`, `main.tex:93`) -/

/-- Counterexample for `Sec. 2`, `main.tex:93` (`arXiv:2605.03025v2`): on the
Dadhich wormhole (`M = 1, p = 1/2`, shape function `b(r) = 2`), all traversable wormhole axioms
`IsWormholeSpacetime` hold with `b(r) / r → 0` as `r → ∞`, while `b(r) / r → +∞` (so no finite
limit exists) as `r → 0+`. -/
theorem erratum1_shape_limit :
    IsWormholeSpacetime 2 (dadhichF 1 (1 / 2)) (dadhichPhi 1 (1 / 2)) (fun _ ↦ 2) ∧
      Tendsto (fun r : ℝ ↦ (2 : ℝ) / r) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ (2 : ℝ) / r) (𝓝[>] 0) atTop ∧
      ¬ ∃ L : ℝ, Tendsto (fun r : ℝ ↦ (2 : ℝ) / r) (𝓝[>] 0) (𝓝 L) := by
  have hws :
      IsWormholeSpacetime 2 (dadhichF 1 (1 / 2)) (dadhichPhi 1 (1 / 2)) (fun _ ↦ 2) := by
    simpa using isWormholeSpacetime_dadhich (M := 1) (p := 1 / 2) one_pos (by norm_num)
  have htop : Tendsto (fun r : ℝ ↦ (2 : ℝ) / r) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine ⟨hws, hws.asymp_shape, htop, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL htop

/-! ### Erratum 3: Missing `1/2` Factor in `δG_{rφ}` (`\label{G-r-Phi}`, `main.tex:139–144`) -/

/-- Counterexample for `Sec. 3`, `main.tex:139–144` (`arXiv:2605.03025v2`): on
the non-scalar-flat regular background `f(r) = 1, g(r) = 2` (`r > 1`, scalar curvature
`R^{(0)}(2) = -1/2 ≠ 0`), along a smooth `axialMetricFamily` for `l = 2, ω = 0, h₀ = 0, h₁ = 1` at
`r = 2, θ = π/4`, the exact intrinsic first variation `d/ds|_{s=0} G_{rφ}(g_s)` is
`(1 / 2) S₂(π / 4)` (`δR_{rφ} - (1/2) R h_{rφ}`), whereas the un-halved formula in
`\label{G-r-Phi}` (`δR_{rφ} - R h_{rφ}`) gives `(3 / 4) S₂(π / 4) ≠ (1 / 2) S₂(π / 4)`. -/
theorem erratum3_deltaG_13_half_factor :
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 2
    let U : Opens E4 := dadhichExterior (1 / 2)
    let u : E4 → ℝ := fun _ ↦ 0
    let v : E4 → ℝ := staticAxialMode 2 (fun _ ↦ 1)
    let hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f (z 1) := fun _ _ ↦ contDiffAt_const
    let hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g (z 1) := fun _ _ ↦ contDiffAt_const
    let hu : ∀ z ∈ U, ContDiffAt ℝ ∞ u z := fun _ _ ↦ contDiffAt_const
    let hv : ∀ z ∈ U, ContDiffAt ℝ ∞ v z :=
      fun _ _ ↦ contDiffAt_staticAxialMode contDiffAt_const
    have hreg : IsRegularMetricDomain f g U := by
      rw [isRegularMetricDomain_iff]
      intro z hz
      rw [mem_dadhichExterior_iff] at hz
      have hr0 : z 1 ≠ 0 := by linarith [hz.1]
      have hsin : Real.sin (z 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne'
      exact ⟨hr0, hsin, one_ne_zero, two_ne_zero⟩
    let x : U := ⟨mkPt 0 2 (Real.pi / 4) 0, by
      rw [mem_dadhichExterior_iff, mkPt_apply_one, mkPt_apply_two]
      exact ⟨by norm_num, by positivity, by linarith [Real.pi_pos]⟩⟩
    ∃ (V : Opens E4) (hVU : V ≤ U) (hxV : x.1 ∈ V) (δ : ℝ) (hδ : 0 < δ)
      (hnd : ∀ z ∈ V, ∀ η, |η| ≤ δ / 2 →
        -(f (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / g (z 1)) +
          η ^ 2 * (z 1) ^ 2 * (f (z 1) * v z ^ 2 - u z ^ 2 / g (z 1)) ≠ 0),
      let hfV : ∀ z ∈ V, ContDiffAt ℝ ∞ f (z 1) := fun z hz ↦ hf z (hVU hz)
      let hgV : ∀ z ∈ V, ContDiffAt ℝ ∞ g (z 1) := fun z hz ↦ hg z (hVU hz)
      let huV : ∀ z ∈ V, ContDiffAt ℝ ∞ u z := fun z hz ↦ hu z (hVU hz)
      let hvV : ∀ z ∈ V, ContDiffAt ℝ ∞ v z := fun z hz ↦ hv z (hVU hz)
      have hregV : IsRegularMetricDomain f g V := by
        rw [isRegularMetricDomain_iff]
        intro z hz; exact (isRegularMetricDomain_iff _ _ _).mp hreg z (hVU hz)
      let fam := axialMetricFamily V f g u v δ hδ hfV hgV huV hvV hregV hnd
      let xV : V := ⟨x.1, hxV⟩
      let B := (trivializationAt E4 (TangentSpace I4 : V → Type _) xV).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ xV)
      let R0 := metricScalarCurvature (wormholeMetric V f g hfV hgV hregV) xV
      R0 = -(1 / 2) ∧
        HasDerivAt (fun s ↦ einsteinTensor (fam.metric s) xV (B 1) (B 3))
          (1 / 2 * axialAngularFactor 2 (Real.pi / 4)) 0 ∧
        axialDeltaR13 f g u v xV.1 - R0 * v xV.1 = 3 / 4 * axialAngularFactor 2 (Real.pi / 4) ∧
        1 / 2 * axialAngularFactor 2 (Real.pi / 4) ≠ axialDeltaR13 f g u v xV.1 - R0 * v xV.1 := by
  intro f g U u v hf hg hu hv hreg x
  obtain ⟨V, hVU, hxV, δ, hδ, hnd⟩ :=
    exists_axialMetricFamily_nhds U f g u v hf hg hu hv hreg x
  refine ⟨V, hVU, hxV, δ, hδ, hnd, ?_⟩
  intro hfV hgV huV hvV hregV fam xV B R0
  have hx1 : (xV : E4) 1 = 2 := mkPt_apply_one _ _ _ _
  have hx2 : (xV : E4) 2 = Real.pi / 4 := mkPt_apply_two _ _ _ _
  have hR0 : R0 = -(1 / 2) := by
    dsimp [R0]
    rw [scalarCurvature_wormholeMetric, hx1]
    simp [f, g]; norm_num
  have hS_ne : axialAngularFactor 2 (Real.pi / 4) ≠ 0 := axialAngularFactor_two_pi_div_four_ne_zero
  have hR13 : axialDeltaR13 f g u v xV.1 = 1 / 4 * axialAngularFactor 2 (Real.pi / 4) := by
    have hmode := congrArg Complex.re
      (axialDeltaR13C_mode V f g (fun _ ↦ 0) (fun _ ↦ 1) 2 0 (fun _ _ ↦ contDiffAt_const)
        (fun _ _ ↦ contDiffAt_const) hregV xV)
    have hre : (axialDeltaR13C f g (modePert 2 0 (fun _ ↦ 0)) (modePert 2 0 (fun _ ↦ 1)) xV.1).re =
        axialDeltaR13 f g u v xV.1 := by
      rw [axialDeltaR13C_def]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      have hfu : (fun z ↦ (modePert 2 0 (fun _ ↦ 0) z).re) = u := by
        funext z; simp [u, modePert_def]
      have hfv : (fun z ↦ (modePert 2 0 (fun _ ↦ 1) z).re) = v := by
        funext z; simp [v, staticAxialMode_def, modePert_def]
      rw [hfu, hfv]
    rw [hre] at hmode
    have hrhs_eq :
        Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * ((xV.1 0 : ℝ) : ℂ))) / 2 *
            (axialAngularFactor 2 (xV.1 2) : ℂ) *
            (-(((0 : ℝ) : ℂ) ^ 2 / (f (xV.1 1) : ℂ)) * ((1 : ℝ) : ℂ) +
              Complex.I * ((0 : ℝ) : ℂ) / (f (xV.1 1) : ℂ) *
                ((xV.1 1 : ℂ) ^ 2 * ((deriv (fun s : ℝ ↦ (0 : ℝ) / s ^ 2) (xV.1 1) : ℝ) : ℂ)) -
              ((1 : ℝ) : ℂ) *
                ((deriv g (xV.1 1) / xV.1 1 + g (xV.1 1) / (xV.1 1 ^ 2 * f (xV.1 1)) *
                  (2 * f (xV.1 1) + xV.1 1 * deriv f (xV.1 1)) : ℝ) : ℂ) +
              ((1 : ℝ) : ℂ) * ((((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) + 1)) / (xV.1 1 : ℂ) ^ 2)) =
          ((1 / 4 * axialAngularFactor 2 (Real.pi / 4) : ℝ) : ℂ) := by
      have hf' : deriv f (xV.1 1) = 0 := by simp [f]
      have hg' : deriv g (xV.1 1) = 0 := by simp [g]
      have h0' : deriv (fun s : ℝ ↦ (0 : ℝ) / s ^ 2) (xV.1 1) = 0 := by simp
      rw [hf', hg', h0', hx1, hx2]
      simp only [f, g, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
      push_cast
      ring
    exact hmode.trans ((congrArg Complex.re hrhs_eq).trans (Complex.ofReal_re _))
  have hG : HasDerivAt (fun s ↦ einsteinTensor (fam.metric s) xV (B 1) (B 3))
      (axialDeltaR13 f g u v xV.1 - 2⁻¹ * R0 * v xV.1) 0 := by
    have h := hasDerivAt_einsteinTensor_axial V f g u v δ hδ hfV hgV huV hvV hregV hnd xV
      (Eventually.of_forall fun _ ↦ by simp [u])
      (staticAxialMode_phi_deriv_zero contDiffAt_const) 1 3
    simp only [Fin.isValue, Fin.reduceEq, false_and, or_self, ↓reduceIte,
      and_self, true_or] at h
    exact h
  have hv_val : v xV.1 = axialAngularFactor 2 (Real.pi / 4) := by
    simp [v, staticAxialMode_def, hx2]
  have hfalse : axialDeltaR13 f g u v xV.1 - R0 * v xV.1 =
      3 / 4 * axialAngularFactor 2 (Real.pi / 4) := by
    rw [hR13, hR0, hv_val]; ring
  refine ⟨hR0, hG.congr_deriv (by rw [hR13, hR0, hv_val]; ring), hfalse, ?_⟩
  rw [hfalse]
  intro heq
  apply hS_ne
  linarith

/-! ### Erratum 4: Index Misprint `δT_{rθ} = p_t h_{rφ}` (`Sec. 3`, `main.tex:157`) -/

/-- Counterexample for `Sec. 3`, `main.tex:157` (`arXiv:2605.03025v2`): on `dadhichMetric 1 (1 / 2)`
with `l = 2`, `h₀ = 0`, `h₁ = 1` at `x₀ = (0, 4, π/4, 0)`, the actual `(r, θ)` (`(1, 2)`) variation
of `T_{μν}` (in both Case 1 and Case 2) is identically `0`, whereas `p_t h_{rφ} ≠ 0` — which instead
matches the `(r, φ)` (`(1, 3)`) variation `δT_{rφ}`. -/
theorem erratum4_deltaT_12_vs_13 :
    let M : ℝ := 1
    let p : ℝ := 1 / 2
    let v : E4 → ℝ := staticAxialMode 2 (fun _ ↦ 1)
    let x : dadhichExterior M := ⟨mkPt 0 4 (Real.pi / 4) 0, by
      rw [mem_dadhichExterior_iff, mkPt_apply_one, mkPt_apply_two]
      exact ⟨by norm_num, by positivity, by linarith [Real.pi_pos]⟩⟩
    let B := (trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _) x).basisAt
      e4Basis (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun ε ↦ fluidTensorFamilyCase1 (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) (fun _ ↦ 0) v (fun _ ↦ 0) 1 ε x
        (B 1) (B 2)) 0 0 ∧
      HasDerivAt (fun ε ↦ fluidTensorFamilyCase2 (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) (fun _ ↦ 0) v 1 ε x (B 1) (B 2)) 0 0 ∧
      HasDerivAt (fun ε ↦ fluidTensorFamilyCase1 (dadhichExterior M) (dadhichF M p) (dadhichG M)
        (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) (fun _ ↦ 0) v (fun _ ↦ 0) 1 ε x
        (B 1) (B 3)) (dadhichPt M p 4 * v x.1) 0 ∧
      dadhichPt M p 4 * v x.1 ≠ 0 := by
  intro M p v x B
  have hx1 : (x : E4) 1 = 4 := mkPt_apply_one _ _ _ _
  have hx2 : (x : E4) 2 = Real.pi / 4 := mkPt_apply_two _ _ _ _
  have hf_pos : 0 < dadhichF M p (x.1 1) :=
    dadhichF_pos one_pos (by norm_num) (mem_dadhichExterior_iff.mp x.2).1
  have h12_c1 := hasDerivAt_fluidTensorFamilyCase1 (dadhichExterior M) (dadhichF M p)
    (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) (fun _ ↦ 0) v (fun _ ↦ 0) 1 x
    hf_pos 1 2
  have h12_c2 := hasDerivAt_fluidTensorFamilyCase2 (dadhichExterior M) (dadhichF M p)
    (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) (fun _ ↦ 0) v 1 x 1 2
  have h13_c1 := hasDerivAt_fluidTensorFamilyCase1 (dadhichExterior M) (dadhichF M p)
    (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) (fun _ ↦ 0) v (fun _ ↦ 0) 1 x
    hf_pos 1 3
  simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte,
    and_self, true_or] at h12_c1 h12_c2 h13_c1
  have hpt_pos : 0 < dadhichPt M p 4 := by
    rw [dadhichPt_def]
    positivity
  have hv_ne : v x.1 ≠ 0 := by
    simpa [v, staticAxialMode_def, hx2] using axialAngularFactor_two_pi_div_four_ne_zero
  refine ⟨h12_c1, h12_c2, ?_, mul_ne_zero hpt_pos.ne' hv_ne⟩
  simpa [hx1] using h13_c1

/-! ### Erratum 5: Placement of `c₁` in Case 2 `h₀₁` (`\label{sec-4}`, `main.tex:278–283`) -/

/-- Counterexample for `Sec. 4`, `main.tex:278–283` (`arXiv:2605.03025v2`):
placing the growing constant `c₁` inside `Real.log (1 - 2 M / r)` fails to solve
`diffOpO M 2 h r = sourceSTildeApprox1 A M r` even at `A = 0, M = 1, c₁ = 1, c₂ = 0, r = 4`
(`5 ≠ 0`), whereas repaired `h01Case2Order1` solves `O[h₀₁] = sourceSTildeApprox1` and
`h01Case2Order3` solves `O[h₀₁] = sourceSTildeApprox3`. -/
theorem erratum5_case2_c1_inside_log :
    let hLit : ℝ → ℝ := fun r ↦ r ^ 3 * (1 - 2 / r) * Real.log (1 - 2 / r)
    diffOpO 1 2 hLit 4 = 5 ∧
      sourceSTildeApprox1 0 1 4 = 0 ∧
      diffOpO 1 2 hLit 4 ≠ sourceSTildeApprox1 0 1 4 ∧
      (∀ A c1 c2 r, 2 < r →
        diffOpO 1 2 (h01Case2Order1 A 1 c1 c2) r = sourceSTildeApprox1 A 1 r ∧
        diffOpO 1 2 (h01Case2Order3 A 1 c1 c2) r = sourceSTildeApprox3 A 1 r) := by
  intro hLit
  have hdif : HasDerivAt (fun t ↦ homH0 t ^ 2 * deriv (fun s ↦ Real.log (1 - 2 / s)) t) 320 4 := by
    have hev : (fun t ↦ homH0 t ^ 2 * deriv (fun s ↦ Real.log (1 - 2 / s)) t) =ᶠ[𝓝 4]
        fun t ↦ 2 * t ^ 4 - 4 * t ^ 3 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4)] with t ht
      have ht' : 2 < t := Set.mem_Ioi.mp ht
      have ht0 : t ≠ 0 := by linarith
      have ht2 : t - 2 ≠ 0 := by linarith
      have hd_t : HasDerivAt (fun s : ℝ ↦ Real.log (1 - 2 / s)) (2 / (t * (t - 2))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 / s) (2 / t ^ 2) t := by
          have hi := (hasDerivAt_inv ht0).const_mul 2
          have hc := (hasDerivAt_const t (1 : ℝ)).fun_sub hi
          exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            simp [div_eq_mul_inv])).congr_deriv (by ring)
        refine (h1.log (sub_pos.mpr ((div_lt_one (by linarith)).mpr ht')).ne').congr_deriv ?_
        field_simp [ht0, ht2]
      rw [hd_t.deriv, homH0_def]
      field_simp [ht0, ht2]; ring
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 4 - 4 * t ^ 3) 320 4 := by
      have hp := ((hasDerivAt_pow 4 (4 : ℝ)).const_mul 2).fun_sub
        ((hasDerivAt_pow 3 (4 : ℝ)).const_mul 4)
      exact hp.congr_deriv (by norm_num)
    exact hpoly.congr_of_eventuallyEq hev
  have hdiff_eq : diffOpO 1 2 hLit 4 = 5 := by
    have hev_lit : hLit =ᶠ[𝓝 4] fun t ↦ homH0 t * Real.log (1 - 2 / t) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4)] with t ht
      have ht' : 2 < t := Set.mem_Ioi.mp ht
      have ht0 : t ≠ 0 := by linarith
      dsimp [hLit]; rw [homH0_def]; field_simp [ht0]
    have hu_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 - 2 / t)) 4 := by
      have hi : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 - 2 / t) 4 :=
        contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id (by norm_num))
      exact hi.log (by norm_num)
    rw [diffOpO_two_eq_diffOpONear, diffOpONear_def, hev_lit.eq_of_nhds,
      hev_lit.deriv.deriv_eq, ← diffOpONear_def,
      diffOpONear_homH0_mul (by norm_num : (2 : ℝ) < 4) hu_cd, hdif.deriv]
    norm_num
  have hs0 : sourceSTildeApprox1 0 1 4 = 0 := by simp [sourceSTildeApprox1_def]
  refine ⟨hdiff_eq, hs0, ?_, fun A c1 c2 r hr ↦ ?_⟩
  · rw [hdiff_eq, hs0]; norm_num
  · have hr' : 2 * (1 : ℝ) < r := by linarith
    exact ⟨diffOpO_h01Case2Order1 A 1 c1 c2 one_pos hr',
      diffOpO_h01Case2Order3 A 1 c1 c2 one_pos hr'⟩

/-! ### Erratum 6: Near-Throat Approximated Source (`\label{source-near-thraor-1}`,
  `main.tex:404`) -/

/-- Counterexample for `App. A`, `main.tex:404`
(`arXiv:2605.03025v2`): at `A = 1, M = 1, r = 6`, `sourceSNearPaper` equals `31 / 108` and strictly
underestimates both the exact source `sourceS` and its Taylor truncation `sourceSApprox`. -/
theorem erratum6_near_throat_source :
    sourceSNearPaper 1 1 6 = 31 / 108 ∧
      sourceSNearPaper 1 1 6 < sourceS 1 (h00Mode 1 1) (deriv (h00Mode 1 1)) 6 ∧
      sourceSNearPaper 1 1 6 < sourceSApprox 1 1 6 := by
  have hs6 : sourceS 1 (h00Mode 1 1) (deriv (h00Mode 1 1)) 6 = (1 / 3) / Real.sqrt (2 / 3) := by
    rw [sourceS_h00Mode 1 1 (by norm_num)]; norm_num
  have hsn : sourceSNearPaper 1 1 6 = 31 / 108 := by rw [sourceSNearPaper_def]; norm_num
  have hsa : sourceSApprox 1 1 6 = 179 / 432 := by rw [sourceSApprox_def]; norm_num
  have hsqrt_lt : Real.sqrt (2 / 3 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hs6_gt : (1 / 3 : ℝ) < (1 / 3) / Real.sqrt (2 / 3) := by
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by nlinarith)
  refine ⟨hsn, ?_, ?_⟩
  · rw [hs6, hsn]; linarith
  · rw [hsn, hsa]; norm_num

/-! ### Erratum 7: Non-Vanishing Exact Unapproximated Love Number (`\label{app-A}`,
`main.tex:418–419`) -/

/-- Counterexample for `App. A`, `main.tex:418–419` (`arXiv:2605.03025v2`): for
the exact unapproximated `l = 2` ODE `O[h₀₁] = S[r]` (and `O[h₀₁] = S̃[r]`),
1. Throat regularity in proper radial distance forces zero `homH1` flux (`C = 0`).
2. The unique throat-regular exact solutions have strictly positive `1/x²` Love coefficients
   `exactLove1 > 1` and `exactLove2 > 1/2`.
3. Even allowing arbitrary `(c₁, c₂)`, no linear combination
   `c₁ homH0 + c₂ homH1 + homH0 exactOuterF` cancels the asymptotic `(ln x) / x²` term to
   `o((ln x) / x²)` (`a_{-2} / x²` expansion fails). -/
theorem erratum7_exact_love_nonvanishing (A M c1 : ℝ) (hM : 0 < M) :
    (∀ r, 2 * M < r →
      diffOpO M 2 (exactSolution1 A M c1) r = sourceS M (h00Mode A M) (deriv (h00Mode A M)) r ∧
      diffOpO M 2 (exactSolution2 A M c1) r =
        sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r) ∧
      (∀ u C, (∀ x : ℝ, 2 < x →
        HasDerivAt u ((exactInnerG1 (Real.sqrt (1 - 2 / x)) + C) / homH0 x ^ 2) x) →
        (Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 0) ↔ C = 0)) ∧
      (∀ u C, (∀ x : ℝ, 2 < x →
        HasDerivAt u ((exactInnerG2 (Real.sqrt (1 - 2 / x)) + C) / homH0 x ^ 2) x) →
        (Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 0) ↔ C = 0)) ∧
      1 < exactLove1 ∧ 1 / 2 < exactLove2 ∧
      (∀ c1' c2' a3 a2 a1 a0 am1 am2,
        ¬ ((fun x ↦ c1' * homH0 x + c2' * homH1 x + homH0 x * exactOuterF exactInnerG1 x -
            (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2)) =o[atTop]
          (fun x ↦ Real.log x / x ^ 2)) ∧
        ¬ ((fun x ↦ c1' * homH0 x + c2' * homH1 x + homH0 x * exactOuterF exactInnerG2 x -
            (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2)) =o[atTop]
          (fun x ↦ Real.log x / x ^ 2))) := by
  refine ⟨fun r hr ↦ ?_,
    fun u C hu ↦ (tendsto_throat_regular_iff_flux_zero_exactInnerG1 hu).2.2,
    fun u C hu ↦ (tendsto_throat_regular_iff_flux_zero_exactInnerG2 hu).2.2,
    one_lt_exactLove1, one_half_lt_exactLove2,
    fun c1' c2' a3 a2 a1 a0 am1 am2 ↦
      ⟨no_laurent_cancel_exactSolution1 c1' c2' a3 a2 a1 a0 am1 am2,
        no_laurent_cancel_exactSolution2 c1' c2' a3 a2 a1 a0 am1 am2⟩⟩
  have hr0 : 0 < r := by linarith
  rw [diffOpO_two_eq_diffOpONear, diffOpO_two_eq_diffOpONear]
  exact ⟨(diffOpONear_exactSolution1 hM hr).trans (sourceS_h00Mode A M hr0).symm,
    (diffOpONear_exactSolution2 hM hr).trans (sourceSTilde_h00Mode A M hr0).symm⟩

end Papers.arxiv_2605_03025
