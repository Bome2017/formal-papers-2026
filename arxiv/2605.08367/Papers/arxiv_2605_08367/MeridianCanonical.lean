module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.FundamentalTheorem
public import Papers.arxiv_2605_08367.MeridianExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Parameters, Section 6 Errata, and Joint Satisfiability on the Parabolic Meridian Surface

This module completes the formalization of Section 6 (lines 829–867) of Miroslav Maksimović and
Velichka Milousheva, *"Canonical parameters on marginally trapped surfaces in the Minkowski
4-space"* (`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.MeridianExamples` and `Papers.arxiv_2605_08367.FundamentalTheorem`:

1. Exact partial derivatives of the geometric invariants $\nu, \lambda, \mu$ and exact closed forms
   for $\phi_1, \phi_2, \phi_3, \phi_4$, `canonAlpha`, `canonBeta`, `canonPhi`, and `canonPsi` on
   `exPrincipalSurface` over `exDomain`.
2. Repaired canonical principal parameter theorem
   (`isCanonicalPrincipalParamOn_exPrincipalSurface`): on every open convex rectangle
   $I \times J \subseteq \mathrm{exDomain}$ containing $q_0$, the principal parameters
   $(\bar u, \bar v)$ of `exPrincipalSurface` are already canonical principal parameters for
   $c_1 = c_2 = -\ln(\sqrt{2}(e^{\bar u_0 - \bar v_0} - 1))$.
3. Formal counterexamples refuting all four displayed formulas for $\phi_1$–$\phi_4$ (lines 830–832,
   `paper_phi_formulas_false`) and the claimed $\bar v$-independence of `\eqref{E:Eq-phi-psi-bar}`
   (line 842, `paper_varphi_bar_depends_on_vbar`).
4. Non-vacuity / joint satisfiability of Theorem 4.1 (`fundamentalTheorem_canonicalParameters`) on
   the non-flat, non-constant-curvature parabolic meridian surface `exPrincipalSurface`
   (`fundamentalTheorem_intended_domain_witness`).

## Main declarations

- `Papers.arxiv_2605_08367.phi1_exPrincipalSurface`..`phi4_exPrincipalSurface`
- `Papers.arxiv_2605_08367.canonAlpha_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.canonBeta_exPrincipalSurface`
- `Papers.arxiv_2605_08367.canonPhi_exPrincipalSurface`,
  `Papers.arxiv_2605_08367.canonPsi_exPrincipalSurface`
- `Papers.arxiv_2605_08367.isCanonicalPrincipalParamOn_exPrincipalSurface`
- `Papers.arxiv_2605_08367.paper_phi_formulas_false`
- `Papers.arxiv_2605_08367.paperVarphiBar`,
  `Papers.arxiv_2605_08367.paper_varphi_bar_depends_on_vbar`
- `Papers.arxiv_2605_08367.fundamentalTheorem_intended_domain_witness`

## Source correspondence

- `canpmts.tex`, Section 6 (lines 829–867):
  - Functions $\phi_1$–$\phi_4$ and canonical integrands (lines 829–837):
    `phi1_exPrincipalSurface`–`phi4_exPrincipalSurface`, `canonAlpha_exPrincipalSurface`,
    `canonBeta_exPrincipalSurface`
  - Functions $\varphi, \psi$ and canonical principal parameters (lines 838–865):
    `canonPhi_exPrincipalSurface`, `canonPsi_exPrincipalSurface`,
    `isCanonicalPrincipalParamOn_exPrincipalSurface`

## Formalization Notes

- Lines 830–832: the paper asserts $\phi_1 = \phi_3 = 0$,
  $\phi_2 = -1/(2(e^{\bar u - \bar v} + 1))$, and
  $\phi_4 = (e^{\bar u - \bar v} + 3)/(2(e^{2(\bar u - \bar v)} - 1))$, omitting the $\lambda$- and
  $\mu$-derivative contributions; all four formulas are refuted at $(1, 0)$ in
  `paper_phi_formulas_false`.
- Lines 839–865 (`\eqref{E:Eq-phi-psi-bar}`): because of the erroneous $\phi_i$ formulas, the
  displayed expression for $\varphi(\bar u)$ actually depends on $\bar v$ (refuted in
  `paper_varphi_bar_depends_on_vbar`); with the exact $\phi_1$–$\phi_4$, $(\bar u, \bar v)$ are
  already canonical principal parameters (`isCanonicalPrincipalParamOn_exPrincipalSurface`).
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section CanonicalParametersAndErrata

private lemma hasDerivAt_exp_sub_u (u v : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (x - v)) (Real.exp (u - v)) u ∧
    HasDerivAt (fun x ↦ Real.exp (x - v) - 1) (Real.exp (u - v)) u := by
  have hw : HasDerivAt (fun x ↦ Real.exp (x - v)) (Real.exp (u - v)) u := by
    simpa using ((hasDerivAt_id u).sub_const v).exp
  exact ⟨hw, hw.sub_const 1⟩

private lemma hasDerivAt_exp_sub_v (u v : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (u - y)) (-Real.exp (u - v)) v ∧
    HasDerivAt (fun y ↦ Real.exp (u - y) - 1) (-Real.exp (u - v)) v := by
  have hw : HasDerivAt (fun y ↦ Real.exp (u - y)) (-Real.exp (u - v)) v := by
    simpa using ((hasDerivAt_id v).const_sub u).exp
  exact ⟨hw, hw.sub_const 1⟩

private lemma exDomain_exp_bounds {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    let w := Real.exp (q.1 - q.2)
    1 < w ∧ 0 < w - 1 ∧ 0 < w + 1 ∧ 0 < 3 * w - 1 ∧ 0 < w ^ 2 - 1 ∧
    4 * (0 : ℝ) ^ 2 + 4 * (w / (w - 1)) ^ 2 - 1 = (3 * w - 1) * (w + 1) / (w - 1) ^ 2 := by
  have hw_gt : 1 < Real.exp (q.1 - q.2) :=
    Real.one_lt_exp_iff.mpr (sub_pos.mpr (mem_exDomain_iff.mp hq))
  have hu_pos : 0 < Real.exp (q.1 - q.2) - 1 := by linarith
  refine ⟨hw_gt, hu_pos, by linarith, by linarith, by nlinarith, ?_⟩
  field_simp [hu_pos.ne']; ring

private lemma exPrincipalSurface_partial_invariants {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    let w := Real.exp (q.1 - q.2)
    partialU (geomNu exPrincipalSurface) q = 0 ∧
    partialV (geomNu exPrincipalSurface) q = 0 ∧
    partialU (geomLambda exPrincipalSurface) q = -(w / (w - 1) ^ 2) ∧
    partialV (geomLambda exPrincipalSurface) q = w / (w - 1) ^ 2 ∧
    partialU (geomMu exPrincipalSurface) q = -(3 * w / (2 * (w - 1) ^ 4)) ∧
    partialV (geomMu exPrincipalSurface) q = 3 * w / (2 * (w - 1) ^ 4) := by
  have hu_pos := (exDomain_exp_bounds hq).2.1
  have hnu_eq : geomNu exPrincipalSurface =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_exDomain.mem_nhds hq] with p hp using geomNu_exPrincipalSurface hp
  have hlam_eq : geomLambda exPrincipalSurface =ᶠ[𝓝 q]
      fun p ↦ Real.exp (p.1 - p.2) / (Real.exp (p.1 - p.2) - 1) := by
    filter_upwards [isOpen_exDomain.mem_nhds hq] with p hp using geomLambda_exPrincipalSurface hp
  have hmu_eq : geomMu exPrincipalSurface =ᶠ[𝓝 q]
      fun p ↦ 1 / (2 * (Real.exp (p.1 - p.2) - 1) ^ 3) := by
    filter_upwards [isOpen_exDomain.mem_nhds hq] with p hp using geomMu_exPrincipalSurface hp
  rcases hasDerivAt_exp_sub_u q.1 q.2 with ⟨hwU, huU⟩
  rcases hasDerivAt_exp_sub_v q.1 q.2 with ⟨hwV, huV⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EventuallyEq.partialU_eq hnu_eq, partialU_const]
  · rw [EventuallyEq.partialV_eq hnu_eq, partialV_const]
  · rw [EventuallyEq.partialU_eq hlam_eq, partialU_def]
    exact (hwU.div huU hu_pos.ne').deriv.trans (by field_simp [hu_pos.ne']; ring)
  · rw [EventuallyEq.partialV_eq hlam_eq, partialV_def]
    exact (hwV.div huV hu_pos.ne').deriv.trans (by field_simp [hu_pos.ne']; ring)
  · rw [EventuallyEq.partialU_eq hmu_eq, partialU_def]
    exact ((hasDerivAt_const q.1 (1 : ℝ)).div ((huU.pow 3).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hu_pos.ne'))).deriv.trans
      (by simp only [Pi.pow_apply]; field_simp [hu_pos.ne']; ring)
  · rw [EventuallyEq.partialV_eq hmu_eq, partialV_def]
    exact ((hasDerivAt_const q.2 (1 : ℝ)).div ((huV.pow 3).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hu_pos.ne'))).deriv.trans
      (by simp only [Pi.pow_apply]; field_simp [hu_pos.ne']; ring)

/-- Exact value of $\phi_1$ on `exPrincipalSurface` over `exDomain`. -/
theorem phi1_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    phi1 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) q =
      -(Real.exp (q.1 - q.2) * (Real.exp (q.1 - q.2) + 3)) /
        (2 * (Real.exp (q.1 - q.2) ^ 2 - 1)) := by
  rcases exDomain_exp_bounds hq with ⟨_, hu_pos, hw1_pos, h3w_pos, hsq_pos, hden⟩
  have hS := isPrincipalParamOn_exPrincipalSurface.isSpacelikeSurfaceOn
  have hM := isPrincipalParamOn_exPrincipalSurface.isMarginallyTrappedOn
  have hnu := geomNu_exPrincipalSurface hq
  have hlam := geomLambda_exPrincipalSurface hq
  have hmu := geomMu_exPrincipalSurface hq
  rcases exPrincipalSurface_partial_invariants hq with ⟨_, hnuV, _, hlamV, _, hmuV⟩
  have hquad : partialV (fun p ↦ geomLambda exPrincipalSurface p ^ 2 +
      geomNu exPrincipalSurface p ^ 2 - geomNu exPrincipalSurface p) q =
      2 * Real.exp (q.1 - q.2) ^ 2 / (Real.exp (q.1 - q.2) - 1) ^ 3 := by
    have hd := (((hasDerivAt_partialV_of_contDiffOn
        hM.contDiffOn_geomLambda hS.isOpen hq).pow 2).add
      ((hasDerivAt_partialV_of_contDiffOn
        hM.contDiffOn_geomNu hS.isOpen hq).pow 2)).sub
      (hasDerivAt_partialV_of_contDiffOn hM.contDiffOn_geomNu hS.isOpen hq)
    have hEq := HasDerivAt.partialV_eq
      (f := fun p ↦ geomLambda exPrincipalSurface p ^ 2 +
        geomNu exPrincipalSurface p ^ 2 - geomNu exPrincipalSurface p) hd
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hnu, hlam, hnuV, hlamV] at hEq
    rw [hEq]; field_simp [hu_pos.ne']; ring
  rw [phi1_def, hquad, hnu, hlam, hmu, hmuV, hden,
    div_eq_div_iff (by positivity) (by positivity)]
  field_simp [hu_pos.ne']; ring

/-- Exact value of $\phi_2$ on `exPrincipalSurface` over `exDomain`. -/
theorem phi2_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    phi2 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) q =
      -(Real.exp (q.1 - q.2) / (2 * (Real.exp (q.1 - q.2) + 1))) := by
  rcases exDomain_exp_bounds hq with ⟨_, hu_pos, hw1_pos, h3w_pos, _, hden⟩
  rcases exPrincipalSurface_partial_invariants hq with ⟨hnuU, _, hlamU, _, hmuU, _⟩
  rw [phi2_def, geomNu_exPrincipalSurface hq, geomLambda_exPrincipalSurface hq,
    geomMu_exPrincipalSurface hq, hnuU, hlamU, hmuU, hden,
    div_eq_iff (by positivity)]
  field_simp [hu_pos.ne', hw1_pos.ne']; ring

/-- Exact value of $\phi_3$ on `exPrincipalSurface` over `exDomain`. -/
theorem phi3_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    phi3 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) q =
      Real.exp (q.1 - q.2) / (2 * (Real.exp (q.1 - q.2) + 1)) := by
  rcases exDomain_exp_bounds hq with ⟨_, hu_pos, hw1_pos, h3w_pos, _, hden⟩
  rcases exPrincipalSurface_partial_invariants hq with ⟨_, hnuV, _, hlamV, _, hmuV⟩
  rw [phi3_def, geomNu_exPrincipalSurface hq, geomLambda_exPrincipalSurface hq,
    geomMu_exPrincipalSurface hq, hnuV, hlamV, hmuV, hden,
    div_eq_div_iff (by positivity) (by positivity)]
  field_simp [hu_pos.ne']; ring

/-- Exact value of $\phi_4$ on `exPrincipalSurface` over `exDomain`. -/
theorem phi4_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    phi4 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) q =
      Real.exp (q.1 - q.2) * (Real.exp (q.1 - q.2) + 3) /
        (2 * (Real.exp (q.1 - q.2) ^ 2 - 1)) := by
  rcases exDomain_exp_bounds hq with ⟨_, hu_pos, hw1_pos, h3w_pos, hsq_pos, hden⟩
  have hS := isPrincipalParamOn_exPrincipalSurface.isSpacelikeSurfaceOn
  have hM := isPrincipalParamOn_exPrincipalSurface.isMarginallyTrappedOn
  have hnu := geomNu_exPrincipalSurface hq
  have hlam := geomLambda_exPrincipalSurface hq
  have hmu := geomMu_exPrincipalSurface hq
  rcases exPrincipalSurface_partial_invariants hq with ⟨hnuU, _, hlamU, _, hmuU, _⟩
  have hquad : partialU (fun p ↦ geomLambda exPrincipalSurface p ^ 2 +
      geomNu exPrincipalSurface p ^ 2 + geomNu exPrincipalSurface p) q =
      -(2 * Real.exp (q.1 - q.2) ^ 2 / (Real.exp (q.1 - q.2) - 1) ^ 3) := by
    have hd := (((hasDerivAt_partialU_of_contDiffOn
        hM.contDiffOn_geomLambda hS.isOpen hq).pow 2).add
      ((hasDerivAt_partialU_of_contDiffOn
        hM.contDiffOn_geomNu hS.isOpen hq).pow 2)).add
      (hasDerivAt_partialU_of_contDiffOn hM.contDiffOn_geomNu hS.isOpen hq)
    have hEq := HasDerivAt.partialU_eq
      (f := fun p ↦ geomLambda exPrincipalSurface p ^ 2 +
        geomNu exPrincipalSurface p ^ 2 + geomNu exPrincipalSurface p) hd
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hnu, hlam, hnuU, hlamU] at hEq
    rw [hEq]; field_simp [hu_pos.ne']; ring
  rw [phi4_def, hquad, hnu, hlam, hmu, hmuU, hden,
    div_eq_div_iff (by positivity) (by positivity)]
  field_simp [hu_pos.ne']; ring

/-- Exact first canonical integrand $\alpha = -e^{\bar u - \bar v} / (e^{\bar u - \bar v} - 1)$
on `exPrincipalSurface` over `exDomain`. -/
theorem canonAlpha_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    canonAlpha exPrincipalSurface q =
      -(Real.exp (q.1 - q.2) / (Real.exp (q.1 - q.2) - 1)) := by
  rcases exDomain_exp_bounds hq with ⟨_, hu_pos, hw1_pos, _, hsq_pos, _⟩
  rcases firstFund_exPrincipalSurface hq with ⟨hE, _, hG⟩
  rw [canonAlpha_def, hE, hG,
    div_self (Real.sqrt_pos.mpr
      (by positivity : (0 : ℝ) < 2 * (Real.exp (q.1 - q.2) - 1) ^ 2)).ne',
    mul_one, phi1_exPrincipalSurface hq, phi2_exPrincipalSurface hq]
  field_simp [hu_pos.ne', hw1_pos.ne', hsq_pos.ne']; ring

/-- Exact second canonical integrand $\beta = e^{\bar u - \bar v} / (e^{\bar u - \bar v} - 1)$
on `exPrincipalSurface` over `exDomain`. -/
theorem canonBeta_exPrincipalSurface {q : ℝ × ℝ} (hq : q ∈ exDomain) :
    canonBeta exPrincipalSurface q =
      Real.exp (q.1 - q.2) / (Real.exp (q.1 - q.2) - 1) := by
  rcases exDomain_exp_bounds hq with ⟨_, hu_pos, hw1_pos, _, hsq_pos, _⟩
  rcases firstFund_exPrincipalSurface hq with ⟨hE, _, hG⟩
  rw [canonBeta_def, hE, hG,
    div_self (Real.sqrt_pos.mpr
      (by positivity : (0 : ℝ) < 2 * (Real.exp (q.1 - q.2) - 1) ^ 2)).ne',
    mul_one, phi3_exPrincipalSurface hq, phi4_exPrincipalSurface hq]
  field_simp [hu_pos.ne', hw1_pos.ne', hsq_pos.ne']; ring

private lemma integral_canonAlpha_exPrincipalSurface {I J : Set ℝ} (hJ_conv : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ exDomain) {u v₀ v : ℝ} (hu : u ∈ I) (hv₀ : v₀ ∈ J) (hv : v ∈ J) :
    ∫ t in v₀..v, canonAlpha exPrincipalSurface (u, t) =
      Real.log (Real.exp (u - v) - 1) - Real.log (Real.exp (u - v₀) - 1) := by
  have hseg : Set.uIcc v₀ v ⊆ J := hJ_conv.ordConnected.uIcc_subset hv₀ hv
  have hderiv : ∀ t ∈ Set.uIcc v₀ v,
      HasDerivAt (fun r ↦ Real.log (Real.exp (u - r) - 1))
        (canonAlpha exPrincipalSurface (u, t)) t := by
    intro t ht
    have hpt : (u, t) ∈ exDomain := hsub ⟨hu, hseg ht⟩
    have hu_pos := (exDomain_exp_bounds hpt).2.1
    have h1 := (hasDerivAt_exp_sub_v u t).2
    rw [canonAlpha_exPrincipalSurface hpt]; dsimp only
    rw [← neg_div]
    exact h1.log hu_pos.ne'
  have hcont : ContinuousOn (fun t ↦ canonAlpha exPrincipalSurface (u, t)) (Set.uIcc v₀ v) :=
    (contDiffOn_canonAlpha isPrincipalParamOn_exPrincipalSurface
      isGeneralTypeOn_exPrincipalSurface).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ hsub ⟨hu, hseg ht⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma integral_canonBeta_exPrincipalSurface {I J : Set ℝ} (hI_conv : Convex ℝ I)
    (hsub : I ×ˢ J ⊆ exDomain) {u₀ u v : ℝ} (hu₀ : u₀ ∈ I) (hu : u ∈ I) (hv : v ∈ J) :
    ∫ s in u₀..u, canonBeta exPrincipalSurface (s, v) =
      Real.log (Real.exp (u - v) - 1) - Real.log (Real.exp (u₀ - v) - 1) := by
  have hseg : Set.uIcc u₀ u ⊆ I := hI_conv.ordConnected.uIcc_subset hu₀ hu
  have hderiv : ∀ s ∈ Set.uIcc u₀ u,
      HasDerivAt (fun r ↦ Real.log (Real.exp (r - v) - 1))
        (canonBeta exPrincipalSurface (s, v)) s := by
    intro s hs
    have hpt : (s, v) ∈ exDomain := hsub ⟨hseg hs, hv⟩
    have hu_pos := (exDomain_exp_bounds hpt).2.1
    have h1 := (hasDerivAt_exp_sub_u s v).2
    rw [canonBeta_exPrincipalSurface hpt]; dsimp only
    exact h1.log hu_pos.ne'
  have hcont : ContinuousOn (fun s ↦ canonBeta exPrincipalSurface (s, v)) (Set.uIcc u₀ u) :=
    (contDiffOn_canonBeta isPrincipalParamOn_exPrincipalSurface
      isGeneralTypeOn_exPrincipalSurface).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ hsub ⟨hseg hs, hv⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Exact constant value of `canonPhi` for `exPrincipalSurface` on any convex rectangle
$I \times J \subseteq \mathrm{exDomain}$. -/
theorem canonPhi_exPrincipalSurface {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ exDomain) {q₀ q : ℝ × ℝ} (hq₀ : q₀ ∈ I ×ˢ J) (hq : q ∈ I ×ˢ J) (c₁ : ℝ) :
    canonPhi exPrincipalSurface q₀ c₁ q =
      Real.sqrt 2 * (Real.exp (q₀.1 - q₀.2) - 1) * Real.exp c₁ := by
  have hu_pos := (exDomain_exp_bounds (hsub hq)).2.1
  have hu₀_pos := (exDomain_exp_bounds (hsub hq₀)).2.1
  rw [canonPhi_def, (firstFund_exPrincipalSurface (hsub hq)).1,
    integral_canonAlpha_exPrincipalSurface hJ_conv hsub hq.1 hq₀.2 hq.2,
    integral_canonBeta_exPrincipalSurface hI_conv hsub hq₀.1 hq.1 hq₀.2,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hu_pos.le]
  have harg : -(Real.log (Real.exp (q.1 - q.2) - 1) - Real.log (Real.exp (q.1 - q₀.2) - 1)) -
      (Real.log (Real.exp (q.1 - q₀.2) - 1) - Real.log (Real.exp (q₀.1 - q₀.2) - 1)) + c₁ =
      (-Real.log (Real.exp (q.1 - q.2) - 1) + Real.log (Real.exp (q₀.1 - q₀.2) - 1)) + c₁ := by
    ring
  rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hu_pos, Real.exp_log hu₀_pos]
  field_simp [hu_pos.ne']

/-- Exact constant value of `canonPsi` for `exPrincipalSurface` on any convex rectangle
$I \times J \subseteq \mathrm{exDomain}$. -/
theorem canonPsi_exPrincipalSurface {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ exDomain) {q₀ q : ℝ × ℝ} (hq₀ : q₀ ∈ I ×ˢ J) (hq : q ∈ I ×ˢ J) (c₂ : ℝ) :
    canonPsi exPrincipalSurface q₀ c₂ q =
      Real.sqrt 2 * (Real.exp (q₀.1 - q₀.2) - 1) * Real.exp c₂ := by
  have hu_pos := (exDomain_exp_bounds (hsub hq)).2.1
  have hu₀_pos := (exDomain_exp_bounds (hsub hq₀)).2.1
  rw [canonPsi_def, (firstFund_exPrincipalSurface (hsub hq)).2.2,
    integral_canonBeta_exPrincipalSurface hI_conv hsub hq₀.1 hq.1 hq.2,
    integral_canonAlpha_exPrincipalSurface hJ_conv hsub hq₀.1 hq₀.2 hq.2,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hu_pos.le]
  have harg : -(Real.log (Real.exp (q.1 - q.2) - 1) - Real.log (Real.exp (q₀.1 - q.2) - 1)) -
      (Real.log (Real.exp (q₀.1 - q.2) - 1) - Real.log (Real.exp (q₀.1 - q₀.2) - 1)) + c₂ =
      (-Real.log (Real.exp (q.1 - q.2) - 1) + Real.log (Real.exp (q₀.1 - q₀.2) - 1)) + c₂ := by
    ring
  rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hu_pos, Real.exp_log hu₀_pos]
  field_simp [hu_pos.ne']

/-- Repaired canonical principal parameter theorem for Section 6: on any open convex rectangle
$I \times J \subseteq \mathrm{exDomain}$ containing $q_0$, the principal parameters
$(\bar u, \bar v)$ of `exPrincipalSurface` are already canonical principal parameters for
$c_1 = c_2 = -\ln(\sqrt{2}(e^{\bar u_0 - \bar v_0} - 1))$. -/
theorem isCanonicalPrincipalParamOn_exPrincipalSurface {I J : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ exDomain) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ I ×ˢ J) :
    let c₀ := -Real.log (Real.sqrt 2 * (Real.exp (q₀.1 - q₀.2) - 1))
    IsCanonicalPrincipalParamOn exPrincipalSurface (I ×ˢ J) q₀ c₀ c₀ := by
  have hu₀_pos := (exDomain_exp_bounds (hsub hq₀)).2.1
  have hscale_pos : 0 < Real.sqrt 2 * (Real.exp (q₀.1 - q₀.2) - 1) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) hu₀_pos
  have hp := isPrincipalParamOn_exPrincipalSurface.mono (hI_open.prod hJ_open) hsub
  rw [isCanonicalPrincipalParamOn_iff]
  refine ⟨hp, ?_, hq₀, fun q hq ↦ ?_⟩
  · rw [isGeneralTypeOn_iff]
    exact ⟨hp.isMarginallyTrappedOn,
      fun q hq ↦ (isGeneralTypeOn_iff.mp isGeneralTypeOn_exPrincipalSurface).2 q (hsub hq)⟩
  · rw [canonPhi_exPrincipalSurface hI_conv hJ_conv hsub hq₀ hq,
      canonPsi_exPrincipalSurface hI_conv hJ_conv hsub hq₀ hq,
      Real.exp_neg, Real.exp_log hscale_pos, mul_inv_cancel₀ hscale_pos.ne']
    exact ⟨rfl, rfl⟩

/-- Counterexample at $q = (1, 0) \in \mathrm{exDomain}$ refuting all four displayed formulas for
$\phi_1, \phi_2, \phi_3, \phi_4$ in Section 6 (lines 830–832). -/
theorem paper_phi_formulas_false :
    ((1 : ℝ), (0 : ℝ)) ∈ exDomain ∧
    phi1 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) (1, 0) ≠ 0 ∧
    phi3 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) (1, 0) ≠ 0 ∧
    phi2 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) (1, 0) ≠ -(1 / (2 * (Real.exp 1 + 1))) ∧
    phi4 (geomNu exPrincipalSurface) (geomLambda exPrincipalSurface)
      (geomMu exPrincipalSurface) (1, 0) ≠ (Real.exp 1 + 3) / (2 * (Real.exp 2 - 1)) := by
  have hq : ((1 : ℝ), (0 : ℝ)) ∈ exDomain := by simp [exDomain_def]
  have he_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_pos : 0 < Real.exp 1 + 1 := by linarith
  have he3_pos : 0 < Real.exp 1 + 3 := by linarith
  have hsq_pos : 0 < Real.exp 1 ^ 2 - 1 := by nlinarith
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · rw [phi1_exPrincipalSurface hq, sub_zero]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos he_pos he3_pos)) (by positivity)).ne
  · rw [phi3_exPrincipalSurface hq, sub_zero]
    exact (div_pos he_pos (by positivity)).ne'
  · rw [phi2_exPrincipalSurface hq, sub_zero]
    intro h
    have hden : 2 * (Real.exp 1 + 1) ≠ 0 := by positivity
    have h1 := congr_arg (· * (2 * (Real.exp 1 + 1))) h
    field_simp [hden] at h1; linarith
  · rw [phi4_exPrincipalSurface hq, sub_zero, he2]
    intro h
    have hden : 2 * (Real.exp 1 ^ 2 - 1) ≠ 0 := by positivity
    have h1 := congr_arg (· * (2 * (Real.exp 1 ^ 2 - 1))) h
    field_simp [hden] at h1; nlinarith

/-- The paper's displayed formula `\eqref{E:Eq-phi-psi-bar}` (line 842) for $\varphi(\bar u)$ as a
function of $(\bar u, \bar v)$ with parameter $\bar v_0$. -/
noncomputable def paperVarphiBar (v₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt 2 * (Real.exp (q.1 - q.2) - 1) *
    (Real.sqrt (Real.exp (q.1 - q.2) + 1) / (Real.exp (2 * q.1) - Real.exp (2 * v₀))) *
    Real.exp ((1 / 2 : ℝ) * (3 * q.1 + q.2))

/-- Definitional unfolding of `paperVarphiBar`. -/
theorem paperVarphiBar_def (v₀ : ℝ) (q : ℝ × ℝ) :
    paperVarphiBar v₀ q =
      Real.sqrt 2 * (Real.exp (q.1 - q.2) - 1) *
        (Real.sqrt (Real.exp (q.1 - q.2) + 1) / (Real.exp (2 * q.1) - Real.exp (2 * v₀))) *
        Real.exp ((1 / 2 : ℝ) * (3 * q.1 + q.2)) := by rfl

/-- Counterexample refuting the paper's claimed $\bar v$-independence of `\eqref{E:Eq-phi-psi-bar}`
(line 842): for $\bar v_0 = 0$ and $\bar u = 2$, the displayed formula takes strictly different
values at $(2, 0)$ and $(2, 1)$ in `exDomain`. -/
theorem paper_varphi_bar_depends_on_vbar :
    ((2 : ℝ), (0 : ℝ)) ∈ exDomain ∧
    ((2 : ℝ), (1 : ℝ)) ∈ exDomain ∧
    paperVarphiBar 0 (2, 0) ≠ paperVarphiBar 0 (2, 1) := by
  refine ⟨by norm_num [exDomain_def], by norm_num [exDomain_def], ?_⟩
  intro heq
  rw [paperVarphiBar_def, paperVarphiBar_def] at heq
  rw [show (2 : ℝ) - 0 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at heq
  set e := Real.exp 1
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < e := Real.exp_pos 1
  have h4 : Real.exp (2 * (2 : ℝ)) - Real.exp (2 * (0 : ℝ)) = e ^ 4 - 1 := by
    have h1 : Real.exp (2 * (2 : ℝ)) = e ^ 4 := by
      rw [show (2 * (2 : ℝ)) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add,
        Real.exp_add]; ring
    rw [h1, mul_zero, Real.exp_zero]
  have he2 : Real.exp 2 = e ^ 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
  have hexp0 : Real.exp ((1 / 2 : ℝ) * (3 * 2 + 0)) = e ^ 3 := by
    rw [show (1 / 2 : ℝ) * (3 * (2 : ℝ) + 0) = 1 + 1 + 1 by norm_num, Real.exp_add,
      Real.exp_add]; ring
  have hexp1 : Real.exp ((1 / 2 : ℝ) * (3 * 2 + 1)) = e ^ 3 * Real.sqrt e := by
    rw [show (1 / 2 : ℝ) * (3 * (2 : ℝ) + 1) = (1 + 1 + 1) + (1 / 2 : ℝ) by norm_num,
      Real.exp_add, Real.exp_add, Real.exp_add]
    have hsq : Real.exp (1 / 2 : ℝ) = Real.sqrt e := by
      apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
      rw [sq, ← Real.exp_add, Real.sq_sqrt he_pos.le]; norm_num; rfl
    rw [hsq]; ring
  rw [h4, he2, hexp0, hexp1] at heq
  have h4_pos : 0 < e ^ 4 - 1 := by
    have he2_gt : 1 < e ^ 2 := by nlinarith
    nlinarith
  have hfac_ne : Real.sqrt 2 * (1 / (e ^ 4 - 1)) * e ^ 3 ≠ 0 := by positivity
  have hsimp : (e ^ 2 - 1) * Real.sqrt (e ^ 2 + 1) =
      (e - 1) * Real.sqrt (e + 1) * Real.sqrt e := by
    apply mul_left_cancel₀ hfac_ne; linear_combination heq
  have hsq_eq := congr_arg (· ^ 2) hsimp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt he_pos.le] at hsq_eq
  have hdiff : (e ^ 2 - 1) ^ 2 * (e ^ 2 + 1) - (e - 1) ^ 2 * (e + 1) * e =
      (e - 1) ^ 2 * (e ^ 4 + 2 * e ^ 3 + e ^ 2 + e + 1) := by ring
  have hpos : 0 < (e - 1) ^ 2 * (e ^ 4 + 2 * e ^ 3 + e ^ 2 + e + 1) := by
    have : 0 < e - 1 := by linarith
    positivity
  linarith

end CanonicalParametersAndErrata

section JointSatisfiabilityWitness

/-- Intended-domain joint-satisfiability witness for Theorem 4.1
(`fundamentalTheorem_canonicalParameters`): on the open convex rectangle
`Set.Ioo 1 2 ×ˢ Set.Ioo (-1) 1 ⊆ exDomain` with basepoint `(3 / 2, 0)`, the non-flat,
non-constant-curvature parabolic meridian surface `exPrincipalSurface` furnishes smooth functions
$(\nu, \lambda, \mu, \Phi, \Psi)$ satisfying all hypotheses of
`fundamentalTheorem_canonicalParameters` jointly, with strictly positive non-constant Gauss
curvature $K = 2\lambda\mu$. -/
theorem fundamentalTheorem_intended_domain_witness :
    let I : Set ℝ := Set.Ioo 1 2
    let J : Set ℝ := Set.Ioo (-1) 1
    let p₀ : ℝ × ℝ := (3 / 2, 0)
    let c₀ : ℝ := -Real.log (Real.sqrt 2 * (Real.exp (3 / 2) - 1))
    let ν := geomNu exPrincipalSurface
    let lam := geomLambda exPrincipalSurface
    let μ := geomMu exPrincipalSurface
    let Φ := fun q ↦ Real.sqrt (firstFundE exPrincipalSurface q)
    let Ψ := fun q ↦ Real.sqrt (firstFundG exPrincipalSurface q)
    IsOpen I ∧ IsOpen J ∧ p₀ ∈ I ×ˢ J ∧
    ContDiffOn ℝ ∞ ν (I ×ˢ J) ∧ ContDiffOn ℝ ∞ lam (I ×ˢ J) ∧
    ContDiffOn ℝ ∞ μ (I ×ˢ J) ∧ ContDiffOn ℝ ∞ Φ (I ×ˢ J) ∧
    ContDiffOn ℝ ∞ Ψ (I ×ˢ J) ∧
    (∀ p ∈ I ×ˢ J, μ p ≠ 0) ∧
    (∀ p ∈ I ×ˢ J, 4 * ν p ^ 2 + 4 * lam p ^ 2 - 1 ≠ 0) ∧
    SatisfiesCanonCauchyOn ν lam μ Φ Ψ I J p₀ c₀ c₀ ∧
    SatisfiesCanonCompatOn ν lam μ Φ Ψ (I ×ˢ J) ∧
    gaussCurvature exPrincipalSurface p₀ ≠ 0 := by
  set I : Set ℝ := Set.Ioo 1 2
  set J : Set ℝ := Set.Ioo (-1) 1
  set p₀ : ℝ × ℝ := (3 / 2, 0)
  set c₀ : ℝ := -Real.log (Real.sqrt 2 * (Real.exp (3 / 2) - 1))
  have hI_open : IsOpen I := isOpen_Ioo
  have hJ_open : IsOpen J := isOpen_Ioo
  have hI_conv : Convex ℝ I := convex_Ioo 1 2
  have hJ_conv : Convex ℝ J := convex_Ioo (-1) 1
  have hsub : I ×ˢ J ⊆ exDomain := fun q hq ↦ by
    rw [mem_exDomain_iff]; linarith [hq.1.1, hq.2.2]
  have hp₀ : p₀ ∈ I ×ˢ J := by constructor <;> norm_num [I, J, p₀]
  have hcan : IsCanonicalPrincipalParamOn exPrincipalSurface (I ×ˢ J) p₀ c₀ c₀ := by
    have h :=
      isCanonicalPrincipalParamOn_exPrincipalSurface hI_open hI_conv hJ_open hJ_conv hsub hp₀
    simpa only [p₀, c₀, sub_zero] using h
  have hpp := isPrincipalParamOn_exPrincipalSurface.mono (hI_open.prod hJ_open) hsub
  have hM := hpp.isMarginallyTrappedOn
  have hS := hpp.isSpacelikeSurfaceOn
  have hΦ_eq : ∀ q ∈ exDomain,
      Real.sqrt (firstFundE exPrincipalSurface q) = Real.sqrt 2 * (Real.exp (q.1 - q.2) - 1) := by
    intro q hq
    have hu_pos := (exDomain_exp_bounds hq).2.1
    rw [(firstFund_exPrincipalSurface hq).1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hu_pos.le]
  have hΨ_eq : ∀ q ∈ exDomain,
      Real.sqrt (firstFundG exPrincipalSurface q) = Real.sqrt 2 * (Real.exp (q.1 - q.2) - 1) := by
    intro q hq
    have hu_pos := (exDomain_exp_bounds hq).2.1
    rw [(firstFund_exPrincipalSurface hq).2.2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hu_pos.le]
  have hΦ_ev : ∀ q ∈ exDomain,
      (fun p ↦ Real.sqrt (firstFundE exPrincipalSurface p)) =ᶠ[𝓝 q]
        fun p ↦ Real.sqrt 2 * (Real.exp (p.1 - p.2) - 1) := fun q hq ↦ by
    filter_upwards [isOpen_exDomain.mem_nhds hq] with p hp using hΦ_eq p hp
  have hΨ_ev : ∀ q ∈ exDomain,
      (fun p ↦ Real.sqrt (firstFundG exPrincipalSurface p)) =ᶠ[𝓝 q]
        fun p ↦ Real.sqrt 2 * (Real.exp (p.1 - p.2) - 1) := fun q hq ↦ by
    filter_upwards [isOpen_exDomain.mem_nhds hq] with p hp using hΨ_eq p hp
  have hcompat : SatisfiesCanonCompatOn (geomNu exPrincipalSurface)
      (geomLambda exPrincipalSurface) (geomMu exPrincipalSurface)
      (fun q ↦ Real.sqrt (firstFundE exPrincipalSurface q))
      (fun q ↦ Real.sqrt (firstFundG exPrincipalSurface q)) (I ×ˢ J) := by
    rw [satisfiesCanonCompatOn_iff]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have hqD : q ∈ exDomain := hsub hq
      have hu_pos := (exDomain_exp_bounds hqD).2.1
      have hV_ev : (fun p ↦ partialV (fun r ↦ Real.sqrt (firstFundE exPrincipalSurface r)) p /
          Real.sqrt (firstFundG exPrincipalSurface p)) =ᶠ[𝓝 q]
          fun p ↦ -(Real.exp (p.1 - p.2) / (Real.exp (p.1 - p.2) - 1)) := by
        filter_upwards [isOpen_exDomain.mem_nhds hqD] with p hp
        have hup := (exDomain_exp_bounds hp).2.1
        rw [EventuallyEq.partialV_eq (hΦ_ev p hp), hΨ_eq p hp, partialV_def,
          ((hasDerivAt_exp_sub_v p.1 p.2).2.const_mul (Real.sqrt 2)).deriv]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hs2, hup.ne']
      have hU_ev : (fun p ↦ partialU (fun r ↦ Real.sqrt (firstFundG exPrincipalSurface r)) p /
          Real.sqrt (firstFundE exPrincipalSurface p)) =ᶠ[𝓝 q]
          fun p ↦ Real.exp (p.1 - p.2) / (Real.exp (p.1 - p.2) - 1) := by
        filter_upwards [isOpen_exDomain.mem_nhds hqD] with p hp
        have hup := (exDomain_exp_bounds hp).2.1
        rw [EventuallyEq.partialU_eq (hΨ_ev p hp), hΦ_eq p hp, partialU_def,
          ((hasDerivAt_exp_sub_u p.1 p.2).2.const_mul (Real.sqrt 2)).deriv]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hs2, hup.ne']
      rcases hasDerivAt_exp_sub_v q.1 q.2 with ⟨hwV, huV⟩
      rcases hasDerivAt_exp_sub_u q.1 q.2 with ⟨hwU, huU⟩
      have hdV : partialV
          (fun p ↦ partialV (fun r ↦ Real.sqrt (firstFundE exPrincipalSurface r)) p /
            Real.sqrt (firstFundG exPrincipalSurface p)) q =
          -(Real.exp (q.1 - q.2) / (Real.exp (q.1 - q.2) - 1) ^ 2) := by
        rw [EventuallyEq.partialV_eq hV_ev, partialV_def]
        exact (hwV.div huV hu_pos.ne').neg.deriv.trans (by field_simp [hu_pos.ne']; ring)
      have hdU : partialU
          (fun p ↦ partialU (fun r ↦ Real.sqrt (firstFundG exPrincipalSurface r)) p /
            Real.sqrt (firstFundE exPrincipalSurface p)) q =
          -(Real.exp (q.1 - q.2) / (Real.exp (q.1 - q.2) - 1) ^ 2) := by
        rw [EventuallyEq.partialU_eq hU_ev, partialU_def]
        exact (hwU.div huU hu_pos.ne').deriv.trans (by field_simp [hu_pos.ne']; ring)
      rw [geomLambda_exPrincipalSurface hqD, geomMu_exPrincipalSurface hqD,
        hΦ_eq q hqD, hΨ_eq q hqD, hdV, hdU]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hu_pos.ne', hs2_ne]
      rw [hs2]; ring
    · have hqD : q ∈ exDomain := hsub hq
      have hlog_ev : (fun p ↦ Real.log (|Real.sqrt (firstFundG exPrincipalSurface p)| /
          |Real.sqrt (firstFundE exPrincipalSurface p)|)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_exDomain.mem_nhds hqD] with p hp
        have hup := (exDomain_exp_bounds hp).2.1
        have hpos : 0 < Real.sqrt 2 * (Real.exp (p.1 - p.2) - 1) :=
          mul_pos (Real.sqrt_pos.mpr two_pos) hup
        rw [hΦ_eq p hp, hΨ_eq p hp, abs_of_pos hpos, div_self hpos.ne', Real.log_one]
      have hU0 : partialU (fun p ↦ Real.log (|Real.sqrt (firstFundG exPrincipalSurface p)| /
          |Real.sqrt (firstFundE exPrincipalSurface p)|)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hlog_ev.eventuallyEq_nhds] with p hp
        rw [EventuallyEq.partialU_eq hp, partialU_const]
      rw [geomNu_exPrincipalSurface hqD, EventuallyEq.partialV_eq hU0, partialV_const]
      ring
  have hgen_IJ : IsGeneralTypeOn exPrincipalSurface (I ×ˢ J) := by
    rw [isGeneralTypeOn_iff]
    exact ⟨hpp.isMarginallyTrappedOn,
      fun q hq ↦ (isGeneralTypeOn_iff.mp isGeneralTypeOn_exPrincipalSurface).2 q (hsub hq)⟩
  refine ⟨hI_open, hJ_open, hp₀, hM.contDiffOn_geomNu, hM.contDiffOn_geomLambda,
    hM.contDiffOn_geomMu, hS.contDiffOn_sqrt_firstFundE, hS.contDiffOn_sqrt_firstFundG,
    fun p hp ↦ hpp.geomMu_ne_zero hp, hpp.isGeneralTypeOn_iff_four_mul.mp hgen_IJ,
    satisfiesCanonCauchyOn_of_isCanonicalPrincipalParamOn hI_conv hJ_conv hcan, hcompat, ?_⟩
  have hp₀D : p₀ ∈ exDomain := hsub hp₀
  rw [isPrincipalParamOn_exPrincipalSurface.gaussCurvature_eq hp₀D,
    geomLambda_exPrincipalSurface hp₀D, geomMu_exPrincipalSurface hp₀D]
  have hu₀_pos := (exDomain_exp_bounds hp₀D).2.1
  have hw₀_pos : 0 < Real.exp (p₀.1 - p₀.2) := Real.exp_pos _
  positivity

end JointSatisfiabilityWitness

end Papers.arxiv_2605_08367
