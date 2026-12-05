module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28224.HalfPlaneHardy
public import Papers.arxiv_2610_28224.NecessaryConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Right Half-Plane Hardy Space `H_2(ℂ_+)` Specializations

Formalization of the continuous-time `H_2(ℂ_+)` optimality theorems from Section 3.2,
Section 4 (`thm:specialCases`), and Appendix A.1–A.2 (`app:equivMLc`, `app:specialCases`) of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`):

- **Hilbert-space difference-quotient criterion** (`differentiableAt_of_tendsto_inner_slope`):
  complex differentiability of a complete Hilbert-valued map from convergence of its inner-product
  difference quotients.
- **Right half-plane `H_2(ℂ_+)`**:
  - `HalfPlaneHardy.contDiffOn_kernelSliceExt`,
    `HalfPlaneHardy.wirtingerDeriv_kernelSliceExt_eq_zero`,
    `HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv`,
    `HalfPlaneHardy.laplace_conjWirtingerSlice_one` (`(D_{\bar λ} ζ_w)(s) = -(s + conj w)⁻¹ ^ 2`);
  - `halfPlaneHardy_mlc` (`thm:MLc`): Meier–Luenberger necessary conditions;
  - `halfPlaneHardy_prod_of_mem_span` and `halfPlaneHardy_orthoCondH2` (`thm:orthoCondH2`);
  - `halfPlaneHardy_equiv_mlc_ortho` (`app:equivMLc`) and `halfPlaneHardy_specialCases_equiv`
    (`thm:specialCases`).
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section SlopeCriterion

/-- A complete complex inner-product-space valued map `g : ℂ → H` whose inner-product difference
quotients `⟪p.1⁻¹ • (g (u + p.1) - g u), p.2⁻¹ • (g (u + p.2) - g u)⟫_ℂ` converge as
`(p.1, p.2) → (0, 0)` in `𝓝[≠] 0 ×ˢ 𝓝[≠] 0` is complex-differentiable at `u`. -/
theorem differentiableAt_of_tendsto_inner_slope {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (g : ℂ → H) (u L : ℂ)
    (hlim : Tendsto
      (fun p : ℂ × ℂ ↦ ⟪p.1⁻¹ • (g (u + p.1) - g u), p.2⁻¹ • (g (u + p.2) - g u)⟫_ℂ)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L)) :
    DifferentiableAt ℂ g u := by
  let S : ℂ → H := fun h ↦ h⁻¹ • (g (u + h) - g u)
  let F : Filter (ℂ × ℂ) := 𝓝[≠] 0 ×ˢ 𝓝[≠] 0
  have h11 : Tendsto (fun p : ℂ × ℂ ↦ (p.1, p.1)) F F := tendsto_fst.prodMk tendsto_fst
  have h12 : Tendsto (fun p : ℂ × ℂ ↦ (p.1, p.2)) F F := tendsto_id
  have h21 : Tendsto (fun p : ℂ × ℂ ↦ (p.2, p.1)) F F := tendsto_snd.prodMk tendsto_fst
  have h22 : Tendsto (fun p : ℂ × ℂ ↦ (p.2, p.2)) F F := tendsto_snd.prodMk tendsto_snd
  have hl11 : Tendsto (fun p : ℂ × ℂ ↦ ⟪S p.1, S p.1⟫_ℂ) F (𝓝 L) := hlim.comp h11
  have hl12 : Tendsto (fun p : ℂ × ℂ ↦ ⟪S p.1, S p.2⟫_ℂ) F (𝓝 L) := hlim.comp h12
  have hl21 : Tendsto (fun p : ℂ × ℂ ↦ ⟪S p.2, S p.1⟫_ℂ) F (𝓝 L) := hlim.comp h21
  have hl22 : Tendsto (fun p : ℂ × ℂ ↦ ⟪S p.2, S p.2⟫_ℂ) F (𝓝 L) := hlim.comp h22
  have hcomb : Tendsto (fun p : ℂ × ℂ ↦
      (⟪S p.1, S p.1⟫_ℂ - ⟪S p.1, S p.2⟫_ℂ - ⟪S p.2, S p.1⟫_ℂ + ⟪S p.2, S p.2⟫_ℂ).re)
      F (𝓝 (L - L - L + L).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (((hl11.sub hl12).sub hl21).add hl22)
  have hnorm_sq : Tendsto (fun p : ℂ × ℂ ↦ ‖S p.1 - S p.2‖ ^ 2) F (𝓝 0) := by
    have h0 : (L - L - L + L).re = 0 := by simp
    rw [h0] at hcomb
    refine hcomb.congr fun p ↦ ?_
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_sub_left,
      inner_sub_right, inner_sub_right]
    congr 1
    ring
  have hdist : Tendsto (fun p : ℂ × ℂ ↦ dist (S p.1) (S p.2)) F (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have hneBot : (𝓝[≠] (0 : ℂ)).NeBot := by
    convert NormedField.nhdsWithin_isUnit_neBot (α := ℂ) using 2
    ext x
    simp
  have hcauchy : Cauchy ((𝓝[≠] (0 : ℂ)).map S) := by
    rw [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    exact hdist.eventually (Iio_mem_nhds hε)
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr hv).differentiableAt

end SlopeCriterion

section HalfPlaneSpecializations

namespace HalfPlaneHardy

private lemma add_star_ne_zero {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Complex.openRightHalfPlane)
    (hw₂ : w₂ ∈ Complex.openRightHalfPlane) : w₁ + star w₂ ≠ 0 := by
  intro h0
  have hr := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
  linarith [Complex.mem_openRightHalfPlane_iff.mp hw₁, Complex.mem_openRightHalfPlane_iff.mp hw₂]

private lemma star_add_ne_zero {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Complex.openRightHalfPlane)
    (hw₂ : w₂ ∈ Complex.openRightHalfPlane) : star w₁ + w₂ ≠ 0 := by
  rw [add_comm]
  exact add_star_ne_zero hw₂ hw₁

private lemma laplace_finsetSum {ι : Type*} (S : Finset ι)
    (f : ι → HalfPlaneHardy) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    (∑ j ∈ S, f j).laplace s = ∑ j ∈ S, (f j).laplace s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HalfPlaneHardy.laplace_add _ _ hs, ih]

/-- The Cauchy kernel slice map `z ↦ ζ_z` is `ℝ`-smooth (`C^∞`) on `ℂ_+`. -/
theorem contDiffOn_kernelSliceExt :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (kernelSliceExt HalfPlaneHardy Complex.openRightHalfPlane) Complex.openRightHalfPlane := by
  let ψ : ℂ → HalfPlaneHardy :=
    fun u ↦ kernelSliceExt HalfPlaneHardy Complex.openRightHalfPlane (star u)
  have hψ_diff : DifferentiableOn ℂ ψ Complex.openRightHalfPlane := by
    intro u hu
    let a : ℂ := star u + u
    have ha0 : a ≠ 0 := star_add_ne_zero hu hu
    have hL : Tendsto (fun p : ℂ × ℂ ↦
        (2 * a + star p.1 + p.2) / (a * (a + p.2) * (a + star p.1 + p.2) * (a + star p.1)))
        (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 ((2 * a) / a ^ 4)) := by
      have hcont : ContinuousAt (fun p : ℂ × ℂ ↦
          (2 * a + star p.1 + p.2) / (a * (a + p.2) * (a + star p.1 + p.2) * (a + star p.1)))
          (0, 0) := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simp [ha0]
      have hlim : Tendsto (fun p : ℂ × ℂ ↦
          (2 * a + star p.1 + p.2) / (a * (a + p.2) * (a + star p.1 + p.2) * (a + star p.1)))
          (𝓝 (0, 0)) (𝓝 ((2 * a) / a ^ 4)) := by
        convert hcont.tendsto using 2
        simp only [star_zero, add_zero]
        ring
      have hle : (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) ≤ 𝓝 (0, 0) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
      exact hlim.mono_left hle
    have hSlope : Tendsto
        (fun p : ℂ × ℂ ↦ ⟪p.1⁻¹ • (ψ (u + p.1) - ψ u), p.2⁻¹ • (ψ (u + p.2) - ψ u)⟫_ℂ)
        (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 ((2 * a) / a ^ 4)) := by
      have hnh : ∀ᶠ p : ℂ × ℂ in 𝓝[≠] 0 ×ˢ 𝓝[≠] 0,
          p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            u + p.1 ∈ Complex.openRightHalfPlane ∧ u + p.2 ∈ Complex.openRightHalfPlane := by
        have hnh1 : ∀ᶠ x : ℂ in 𝓝[≠] 0, x ≠ 0 ∧ u + x ∈ Complex.openRightHalfPlane := by
          refine Filter.Eventually.and self_mem_nhdsWithin ?_
          have hc : ContinuousAt (fun x : ℂ ↦ u + x) 0 := continuousAt_const.add continuousAt_id
          exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Complex.isOpen_openRightHalfPlane.mem_nhds (by simpa using hu))
        exact (hnh1.prod_inl _).and (hnh1.prod_inr _) |>.mono fun p ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦
          ⟨h1a, h2a, h1b, h2b⟩
      refine hL.congr' (hnh.mono fun p ⟨hp1, hp2, hup1, hup2⟩ ↦ ?_)
      have hker : ∀ {w₁ w₂ : ℂ}, w₁ ∈ Complex.openRightHalfPlane →
          w₂ ∈ Complex.openRightHalfPlane → ⟪ψ w₁, ψ w₂⟫_ℂ = (star w₁ + w₂)⁻¹ := by
        intro w₁ w₂ hw₁ hw₂
        have hw₁s : star w₁ ∈ Complex.openRightHalfPlane := by
          simpa [Complex.mem_openRightHalfPlane_iff] using hw₁
        have hw₂s : star w₂ ∈ Complex.openRightHalfPlane := by
          simpa [Complex.mem_openRightHalfPlane_iff] using hw₂
        dsimp only [ψ]
        rw [kernelSliceExt_apply_mem hw₁s, kernelSliceExt_apply_mem hw₂s,
          RKHS.inner_scalarKer_left, scalarKer_halfPlaneHardy_apply, star_star]
      dsimp only
      rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        hker hup1 hup2, hker hup1 hu, hker hu hup2, hker hu hu]
      have h1 : a + p.2 ≠ 0 := by simpa [a, add_assoc] using star_add_ne_zero hu hup2
      have h2 : a + star p.1 + p.2 ≠ 0 := by
        have hs : star u + star p.1 + (u + p.2) = a + star p.1 + p.2 := by dsimp [a]; ring
        rw [← hs, ← star_add]
        exact star_add_ne_zero hup1 hup2
      have h3 : a + star p.1 ≠ 0 := by
        have hs : star u + star p.1 + u = a + star p.1 := by dsimp [a]; ring
        rw [← hs, ← star_add]
        exact star_add_ne_zero hup1 hu
      have hp1s : star p.1 ≠ 0 := fun h ↦ hp1 (star_injective (by simpa using h))
      have hlhs1 : star (u + p.1) + (u + p.2) = a + star p.1 + p.2 := by
        dsimp [a]
        rw [map_add]
        ring
      have hlhs2 : star (u + p.1) + u = a + star p.1 := by
        dsimp [a]
        rw [map_add]
        ring
      have hlhs3 : star u + (u + p.2) = a + p.2 := by dsimp [a]; ring
      have hlhs4 : star u + u = a := rfl
      rw [hlhs1, hlhs2, hlhs3, hlhs4, map_inv₀, ← Complex.star_def]
      field_simp [hp1s, hp2, ha0, h1, h2, h3]
      ring
    exact
      (differentiableAt_of_tendsto_inner_slope ψ u ((2 * a) / a ^ 4) hSlope).differentiableWithinAt
  have hψ_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) ψ Complex.openRightHalfPlane :=
    (hψ_diff.contDiffOn Complex.isOpen_openRightHalfPlane).restrict_scalars ℝ
  have heq : kernelSliceExt HalfPlaneHardy Complex.openRightHalfPlane =
      fun z ↦ ψ (Complex.conjCLE z) := funext fun z ↦ by
    dsimp only [ψ]
    rw [Complex.conjCLE_apply, ← Complex.star_def, star_star]
  rw [heq]
  exact hψ_cd.comp Complex.conjCLE.contDiff.contDiffOn fun z hz ↦ by
    simpa [Complex.mem_openRightHalfPlane_iff] using hz

/-- The Cauchy kernel slice map on `ℂ_+` is antiholomorphic:
`wirtingerDeriv (kernelSliceExt HalfPlaneHardy openRightHalfPlane) z 1 = 0`. -/
theorem wirtingerDeriv_kernelSliceExt_eq_zero :
    ∀ z ∈ Complex.openRightHalfPlane,
      TauCeti.wirtingerDeriv (kernelSliceExt HalfPlaneHardy Complex.openRightHalfPlane) z 1 = 0 :=
  wirtingerDeriv_kernelSliceExt_eq_zero_of_differentiableOn Complex.isOpen_openRightHalfPlane
    fun G ↦ (G.differentiableOn_laplace).congr fun _ hz ↦ evalExt_apply_mem G hz

/-- On `ℂ_+`, the first Wirtinger derivative `iteratedWirtingerDeriv ... G 1 w` equals the complex
derivative `deriv G.laplace w`. -/
theorem iteratedWirtingerDeriv_one_eq_deriv (G : HalfPlaneHardy)
    {w : ℂ} (hw : w ∈ Complex.openRightHalfPlane) :
    iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane G 1 w = deriv G.laplace w := by
  rw [iteratedWirtingerDeriv_succ, show iteratedWirtingerDeriv HalfPlaneHardy
    Complex.openRightHalfPlane G 0 = evalExt HalfPlaneHardy Complex.openRightHalfPlane G from rfl]
  have hev : evalExt HalfPlaneHardy Complex.openRightHalfPlane G =ᶠ[𝓝 w] G.laplace :=
    Filter.eventually_of_mem (Complex.isOpen_openRightHalfPlane.mem_nhds hw) fun z hz ↦
      evalExt_apply_mem G hz
  have hdiff : DifferentiableAt ℂ G.laplace w :=
    (G.differentiableOn_laplace w hw).differentiableAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds hw)
  rw [hev.wirtingerDeriv_eq, hdiff.wirtingerDeriv_eq_fderiv, hdiff.hasDerivAt.hasFDerivAt.fderiv]
  simp

/-- Explicit Laplace transform of the first conjugate Wirtinger Cauchy kernel slice:
`(D_{\bar λ} ζ_w)(s) = -(s + conj w)⁻¹ ^ 2` (`app:equivMLc`). -/
theorem laplace_conjWirtingerSlice_one (w s : ↥Complex.openRightHalfPlane) :
    (conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane 1 w.1).laplace s.1 =
      -(s.1 + star w.1)⁻¹ ^ 2 := by
  have hcd1 : DifferentiableAt ℝ (kernelSliceExt HalfPlaneHardy Complex.openRightHalfPlane) w.1 :=
    (contDiffOn_kernelSliceExt.contDiffAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds w.2)).differentiableAt (by simp)
  have hinner :
      ⟪conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane 1 w.1, cauchyKer s⟫_ℂ =
        -(w.1 + star s.1)⁻¹ ^ 2 := by
    rw [inner_conjWirtingerSlice_eq Complex.isOpen_openRightHalfPlane w.2 hcd1 (cauchyKer s),
      iteratedWirtingerDeriv_one_eq_deriv (cauchyKer s) w.2]
    have hev : (cauchyKer s).laplace =ᶠ[𝓝 w.1] fun z : ℂ ↦ (z + star s.1)⁻¹ :=
      Filter.eventually_of_mem (Complex.isOpen_openRightHalfPlane.mem_nhds w.2) fun z hz ↦
        laplace_cauchyKer s hz
    have hder : HasDerivAt (fun z : ℂ ↦ (z + star s.1)⁻¹)
        (-(1 + 0) / (w.1 + star s.1) ^ 2) w.1 :=
      ((hasDerivAt_id w.1).fun_add (hasDerivAt_const w.1 (star s.1))).fun_inv
        (add_star_ne_zero w.2 s.2)
    rw [hev.deriv_eq, hder.deriv, add_zero, neg_div, one_div, inv_pow]
  rw [← inner_cauchyKer s, ← inner_conj_symm, hinner]
  change starRingEnd ℂ (-(w.1 + star s.1)⁻¹ ^ 2) = _
  simp only [map_neg, map_pow, map_inv₀, map_add, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.star_def, add_comm]

end HalfPlaneHardy

/-- Meier–Luenberger necessary optimality conditions in `H_2(ℂ_+)` (`thm:MLc`). -/
theorem halfPlaneHardy_mlc {r : ℕ} (G Gr : HalfPlaneHardy)
    {lam : Fin r → ↥Complex.openRightHalfPlane} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hGr : Gr = ∑ j : Fin r, γ j • cauchyKer (lam j))
    (hmin : IsLocalMinOn (morError G)
      (genModelSpace HalfPlaneHardy Complex.openRightHalfPlane r) Gr)
    (j : Fin r) :
    Gr.laplace (lam j).1 = G.laplace (lam j).1 ∧
      deriv Gr.laplace (lam j).1 = deriv G.laplace (lam j).1 := by
  have hGr' : Gr = ∑ l : Fin r, γ l • RKHS.scalarKer HalfPlaneHardy (lam l) := by
    rw [hGr]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [scalarKer_halfPlaneHardy_eq]
  by_cases hγ : ∀ l : Fin r, γ l ≠ 0
  · have hGr1 : Gr = ∑ l : Fin r, ∑ i ∈ Finset.range 1,
        (fun a _ ↦ γ a) l i •
          conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane i (lam l).1 := by
      rw [hGr']
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam l).2]
    have hmin1 : IsLocalMinOn (morError G)
        (genModelSpaceDiff HalfPlaneHardy Complex.openRightHalfPlane r 1) Gr := by
      rwa [← genModelSpace_eq_genModelSpaceDiff_one]
    have hmlc := mlcRKHS_full (m := 1) (r := r) (k := r) Complex.isOpen_openRightHalfPlane
      (HalfPlaneHardy.contDiffOn_kernelSliceExt.of_le le_top)
      HalfPlaneHardy.wirtingerDeriv_kernelSliceExt_eq_zero G Gr hlam
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by simp) (fun l ↦ by simpa using hγ l) hGr1 hmin1 j
    have h0 := hmlc 0 (Nat.zero_le 1)
    have h1 := hmlc 1 le_rfl
    rw [iteratedWirtingerDeriv_zero, iteratedWirtingerDeriv_zero,
      evalExt_apply_mem G (lam j).2, evalExt_apply_mem Gr (lam j).2] at h0
    rw [HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv G (lam j).2,
      HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv Gr (lam j).2] at h1
    exact ⟨h0.symm, h1.symm⟩
  · push Not at hγ
    rcases hγ with ⟨j₀, hj₀⟩
    have hEq := localMin_eq_of_coeff_zero G Gr hlam hGr' hmin hj₀
    rw [hEq]
    exact ⟨rfl, rfl⟩

private lemma cauchyKer_prod_mem {r : ℕ} {lam : Fin r → ↥Complex.openRightHalfPlane}
    (hlam : Function.Injective lam) (i j : Fin r) :
    ∃ P ∈ modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) ⊔
        derivModelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1),
      ∀ s ∈ Complex.openRightHalfPlane,
        P.laplace s = (cauchyKer (lam i)).laplace s * (cauchyKer (lam j)).laplace s := by
  by_cases hij : i = j
  · subst hij
    refine ⟨-conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane 1 (lam i).1,
      Submodule.mem_sup_right
        (Submodule.neg_mem _ (Submodule.subset_span ⟨i, 0, zero_lt_one, rfl⟩)),
      fun s hs ↦ ?_⟩
    rw [HalfPlaneHardy.laplace_neg, HalfPlaneHardy.laplace_conjWirtingerSlice_one (lam i) ⟨s, hs⟩,
      laplace_cauchyKer (lam i) hs]
    ring
  · have hne : star (lam j).1 - star (lam i).1 ≠ 0 := fun h ↦
      hij (hlam (Subtype.ext (star_injective (sub_eq_zero.mp h).symm)))
    let α : ℂ := (star (lam j).1 - star (lam i).1)⁻¹
    refine ⟨α • (cauchyKer (lam i) - cauchyKer (lam j)), Submodule.mem_sup_left ?_, fun s hs ↦ ?_⟩
    · refine Submodule.smul_mem _ α (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨i, 0, zero_lt_one, by
          rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam i).2,
            scalarKer_halfPlaneHardy_eq]⟩
      · exact Submodule.subset_span ⟨j, 0, zero_lt_one, by
          rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2,
            scalarKer_halfPlaneHardy_eq]⟩
    · rw [HalfPlaneHardy.laplace_smul, HalfPlaneHardy.laplace_sub _ _ hs,
        laplace_cauchyKer (lam i) hs, laplace_cauchyKer (lam j) hs]
      have hdi : s + star (lam i).1 ≠ 0 :=
        HalfPlaneHardy.add_star_ne_zero hs (lam i).2
      have hdj : s + star (lam j).1 ≠ 0 :=
        HalfPlaneHardy.add_star_ne_zero hs (lam j).2
      dsimp only [α]
      field_simp [hne, hdi, hdj]
      ring

/-- Every pointwise product `H₁ · H₂` of elements in `span {ζ_{lam j}}` is represented in
`H_2(ℂ_+)` inside `V_r ⊔ D V_r`. -/
theorem halfPlaneHardy_prod_of_mem_span {r : ℕ} {lam : Fin r → ↥Complex.openRightHalfPlane}
    (hlam : Function.Injective lam) {H₁ H₂ : HalfPlaneHardy}
    (hH₁ : H₁ ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j)))
    (hH₂ : H₂ ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j))) :
    ∃ P ∈ modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) ⊔
        derivModelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1),
      ∀ s ∈ Complex.openRightHalfPlane, P.laplace s = H₁.laplace s * H₂.laplace s := by
  let S := modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) ⊔
    derivModelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1)
  induction hH₁ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    induction hH₂ using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      exact cauchyKer_prod_mem hlam i j
    | zero =>
      exact ⟨0, S.zero_mem, fun s _ ↦ by simp⟩
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨Pu, hPu, hPuev⟩
      rcases ihv with ⟨Pv, hPv, hPvev⟩
      refine ⟨Pu + Pv, S.add_mem hPu hPv, fun s hs ↦ ?_⟩
      rw [HalfPlaneHardy.laplace_add _ _ hs, HalfPlaneHardy.laplace_add _ _ hs, hPuev s hs,
        hPvev s hs]
      ring
    | smul c u _ ihu =>
      rcases ihu with ⟨Pu, hPu, hPuev⟩
      refine ⟨c • Pu, S.smul_mem c hPu, fun s hs ↦ ?_⟩
      rw [HalfPlaneHardy.laplace_smul, HalfPlaneHardy.laplace_smul, hPuev s hs]
      ring
  | zero =>
    exact ⟨0, S.zero_mem, fun s _ ↦ by simp⟩
  | add u v _ _ ihu ihv =>
    rcases ihu with ⟨Pu, hPu, hPuev⟩
    rcases ihv with ⟨Pv, hPv, hPvev⟩
    refine ⟨Pu + Pv, S.add_mem hPu hPv, fun s hs ↦ ?_⟩
    rw [HalfPlaneHardy.laplace_add _ _ hs, HalfPlaneHardy.laplace_add _ _ hs, hPuev s hs,
      hPvev s hs]
    ring
  | smul c u _ ihu =>
    rcases ihu with ⟨Pu, hPu, hPuev⟩
    refine ⟨c • Pu, S.smul_mem c hPu, fun s hs ↦ ?_⟩
    rw [HalfPlaneHardy.laplace_smul, HalfPlaneHardy.laplace_smul, hPuev s hs]
    ring

/-- Gugercin–Antoulas–Beattie orthogonality conditions in `H_2(ℂ_+)` (`thm:orthoCondH2`). -/
theorem halfPlaneHardy_orthoCondH2 {r : ℕ} (G Gr : HalfPlaneHardy)
    {lam : Fin r → ↥Complex.openRightHalfPlane} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hGr : Gr = ∑ j : Fin r, γ j • cauchyKer (lam j))
    (hmin : IsLocalMinOn (morError G)
      (genModelSpace HalfPlaneHardy Complex.openRightHalfPlane r) Gr) :
    ∀ H₁ ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j)),
      ∀ H₂ ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j)),
      ∀ P : HalfPlaneHardy,
        (∀ s ∈ Complex.openRightHalfPlane, P.laplace s = Gr.laplace s * H₁.laplace s) →
        ⟪G - Gr, P + H₂⟫_ℂ = 0 := by
  have hGr_mem : Gr ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j)) := by
    rw [hGr]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro H₁ hH₁ H₂ hH₂ P hP
  by_cases hγ : ∀ j : Fin r, γ j ≠ 0
  · obtain ⟨P', hP'_mem, hP'_ev⟩ := halfPlaneHardy_prod_of_mem_span hlam hGr_mem hH₁
    have hPP' : P = P' := RKHS.ext fun s ↦ by
      change P.laplace s.1 = P'.laplace s.1
      rw [hP s.1 s.2, hP'_ev s.1 s.2]
    rw [hPP']
    rcases Submodule.mem_sup.mp hP'_mem with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    have hH₂' :
        H₂ ∈ modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) := by
      refine Submodule.span_mono ?_ hH₂
      rintro _ ⟨j, rfl⟩
      exact ⟨j, 0, zero_lt_one, by
        rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2,
          scalarKer_halfPlaneHardy_eq]⟩
    have hGr' : Gr = ∑ j : Fin r, ∑ i ∈ Finset.range 1,
        (fun l _ ↦ γ l) j i •
          conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane i (lam j).1 := by
      rw [hGr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2,
        scalarKer_halfPlaneHardy_eq]
    have hmin1 : IsLocalMinOn (morError G)
        (genModelSpaceDiff HalfPlaneHardy Complex.openRightHalfPlane r 1) Gr := by
      rwa [← genModelSpace_eq_genModelSpaceDiff_one]
    have hortho := orthocond_full (m := 1) (r := r) (k := r) Complex.isOpen_openRightHalfPlane
      (HalfPlaneHardy.contDiffOn_kernelSliceExt.of_le le_top)
      HalfPlaneHardy.wirtingerDeriv_kernelSliceExt_eq_zero G Gr hlam
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by simp) (fun j ↦ by simpa using hγ j) hGr' hmin1
    rw [show A₁ + A₂ + H₂ = (A₁ + H₂) + A₂ from by abel]
    exact hortho (A₁ + H₂) (Submodule.add_mem _ hA₁ hH₂') A₂ hA₂
  · push Not at hγ
    rcases hγ with ⟨j₀, hj₀⟩
    have hGr_ker : Gr = ∑ j : Fin r, γ j • RKHS.scalarKer HalfPlaneHardy (lam j) := by
      rw [hGr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [scalarKer_halfPlaneHardy_eq]
    rw [localMin_eq_of_coeff_zero G Gr hlam hGr_ker hmin hj₀, sub_self, inner_zero_left]

/-- RKHS proof of the equivalence between Meier–Luenberger interpolation (`thm:MLc`) and
Gugercin–Antoulas–Beattie orthogonality (`thm:orthoCondH2`) in `H_2(ℂ_+)` (`app:equivMLc`). -/
theorem halfPlaneHardy_equiv_mlc_ortho {r : ℕ} (G Gr : HalfPlaneHardy)
    {lam : Fin r → ↥Complex.openRightHalfPlane} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hγ : ∀ j : Fin r, γ j ≠ 0)
    (hGr : Gr = ∑ j : Fin r, γ j • cauchyKer (lam j)) :
    (∀ H₁ ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j)),
        ∀ H₂ ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j)),
        ∀ P : HalfPlaneHardy,
          (∀ s ∈ Complex.openRightHalfPlane, P.laplace s = Gr.laplace s * H₁.laplace s) →
          ⟪G - Gr, P + H₂⟫_ℂ = 0) ↔
      (∀ j : Fin r, Gr.laplace (lam j).1 = G.laplace (lam j).1 ∧
        deriv Gr.laplace (lam j).1 = deriv G.laplace (lam j).1) := by
  let V := Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j))
  have hGr_mem : Gr ∈ V := by
    rw [hGr]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hval_eq : ∀ j : Fin r,
      ⟪G - Gr, cauchyKer (lam j)⟫_ℂ = 0 ↔
        Gr.laplace (lam j).1 = G.laplace (lam j).1 := fun j ↦ by
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero, inner_cauchyKer, inner_cauchyKer, eq_comm]
  have hcd1 : ∀ j : Fin r,
      DifferentiableAt ℝ (kernelSliceExt HalfPlaneHardy Complex.openRightHalfPlane) (lam j).1 :=
    fun j ↦ (HalfPlaneHardy.contDiffOn_kernelSliceExt.contDiffAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds (lam j).2)).differentiableAt (by simp)
  have hder_eq : ∀ j : Fin r,
      ⟪G - Gr, conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane 1 (lam j).1⟫_ℂ = 0 ↔
        deriv Gr.laplace (lam j).1 = deriv G.laplace (lam j).1 := fun j ↦ by
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero,
      inner_conjWirtingerSlice_eq Complex.isOpen_openRightHalfPlane (lam j).2 (hcd1 j),
      inner_conjWirtingerSlice_eq Complex.isOpen_openRightHalfPlane (lam j).2 (hcd1 j),
      HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv G (lam j).2,
      HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv Gr (lam j).2, eq_comm]
  constructor
  · intro hgab
    have hv : ∀ j : Fin r, ⟪G - Gr, cauchyKer (lam j)⟫_ℂ = 0 := fun j ↦ by
      simpa using hgab 0 V.zero_mem (cauchyKer (lam j)) (Submodule.subset_span ⟨j, rfl⟩) 0
        fun s _ ↦ by simp
    have hV_perp : ∀ H₃ ∈ V, ⟪G - Gr, H₃⟫_ℂ = 0 := by
      intro H₃ hH₃
      have hle : V ≤ LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hv j
      exact hle hH₃
    intro j
    refine ⟨(hval_eq j).mp (hv j), (hder_eq j).mp ?_⟩
    have hpair : ∀ i : Fin r, ∃ Hi ∈ V, i ≠ j → ∀ s ∈ Complex.openRightHalfPlane,
        Hi.laplace s = γ i * ((cauchyKer (lam i)).laplace s * (cauchyKer (lam j)).laplace s) := by
      intro i
      by_cases hij : i = j
      · exact ⟨0, V.zero_mem, fun h ↦ absurd hij h⟩
      · have hne : star (lam j).1 - star (lam i).1 ≠ 0 := fun h ↦
          hij (hlam (Subtype.ext (star_injective (sub_eq_zero.mp h).symm)))
        let α : ℂ := γ i * (star (lam j).1 - star (lam i).1)⁻¹
        refine ⟨α • (cauchyKer (lam i) - cauchyKer (lam j)),
          V.smul_mem α (V.sub_mem (Submodule.subset_span ⟨i, rfl⟩)
            (Submodule.subset_span ⟨j, rfl⟩)), fun _ s hs ↦ ?_⟩
        rw [HalfPlaneHardy.laplace_smul, HalfPlaneHardy.laplace_sub _ _ hs,
          laplace_cauchyKer (lam i) hs, laplace_cauchyKer (lam j) hs]
        have hdi := HalfPlaneHardy.add_star_ne_zero hs (lam i).2
        have hdj := HalfPlaneHardy.add_star_ne_zero hs (lam j).2
        dsimp only [α]
        field_simp [hne, hdi, hdj]
        ring
    choose Hi hHi_mem hHi_ev using hpair
    let H₃ : HalfPlaneHardy := ∑ i ∈ Finset.univ.erase j, Hi i
    have hH₃_mem : H₃ ∈ V := Submodule.sum_mem _ fun i _ ↦ hHi_mem i
    let P : HalfPlaneHardy :=
      (-γ j) • conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane 1 (lam j).1 + H₃
    have hP_ev : ∀ s ∈ Complex.openRightHalfPlane,
        P.laplace s = Gr.laplace s * (cauchyKer (lam j)).laplace s := by
      intro s hs
      have hGr_ev : Gr.laplace s = ∑ i : Fin r, γ i * (cauchyKer (lam i)).laplace s := by
        rw [hGr, HalfPlaneHardy.laplace_finsetSum _ _ hs]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [HalfPlaneHardy.laplace_smul]
      have hH₃_ev : H₃.laplace s = ∑ i ∈ Finset.univ.erase j,
          γ i * (cauchyKer (lam i)).laplace s * (cauchyKer (lam j)).laplace s := by
        dsimp only [H₃]
        rw [HalfPlaneHardy.laplace_finsetSum _ _ hs]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hHi_ev i (Finset.mem_erase.mp hi).1 s hs, mul_assoc]
      dsimp only [P]
      rw [HalfPlaneHardy.laplace_add _ _ hs, HalfPlaneHardy.laplace_smul,
        HalfPlaneHardy.laplace_conjWirtingerSlice_one (lam j) ⟨s, hs⟩, hH₃_ev, hGr_ev,
        Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hjj : (γ j * (cauchyKer (lam j)).laplace s) * (cauchyKer (lam j)).laplace s =
          γ j * (s + star (lam j).1)⁻¹ ^ 2 := by
        rw [laplace_cauchyKer (lam j) hs]
        ring
      rw [hjj]
      ring
    have h0 := hgab (cauchyKer (lam j)) (Submodule.subset_span ⟨j, rfl⟩) 0 V.zero_mem P hP_ev
    rw [add_zero] at h0
    dsimp only [P] at h0
    rw [inner_add_right, inner_smul_right, hV_perp H₃ hH₃_mem, add_zero, mul_eq_zero] at h0
    exact h0.resolve_left (neg_ne_zero.mpr (hγ j))
  · intro hmlc H₁ hH₁ H₂ hH₂ P hP
    obtain ⟨P', hP'_mem, hP'_ev⟩ := halfPlaneHardy_prod_of_mem_span hlam hGr_mem hH₁
    have hPP' : P = P' := RKHS.ext fun s ↦ by
      change P.laplace s.1 = P'.laplace s.1
      rw [hP s.1 s.2, hP'_ev s.1 s.2]
    rw [hPP']
    have h1 : modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [modelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ⟪G - Gr,
        conjWirtingerSlice HalfPlaneHardy Complex.openRightHalfPlane 0 (lam j).1⟫_ℂ = 0
      rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2, scalarKer_halfPlaneHardy_eq]
      exact (hval_eq j).mpr (hmlc j).1
    have h2 :
        derivModelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) ≤
          LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [derivModelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact (hder_eq j).mpr (hmlc j).2
    have hH₂' : H₂ ∈
        modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) := by
      refine Submodule.span_mono ?_ hH₂
      rintro _ ⟨j, rfl⟩
      exact ⟨j, 0, zero_lt_one, by
        rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2,
          scalarKer_halfPlaneHardy_eq]⟩
    have hmem : P' + H₂ ∈
        modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) ⊔
          derivModelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1) :=
      Submodule.add_mem _ hP'_mem (Submodule.mem_sup_left hH₂')
    exact (sup_le h1 h2) hmem

/-- Equivalence of all four necessary optimality formulations in `H_2(ℂ_+)` (`thm:specialCases`,
`app:specialCases`): general RKHS orthogonality (`thm:orthocond`), RKHS Hermite interpolation
(`thm:MLcRKHS`), GAB orthogonality (`thm:orthoCondH2`), and Meier–Luenberger interpolation
(`thm:MLc`). -/
theorem halfPlaneHardy_specialCases_equiv {r : ℕ} (G Gr : HalfPlaneHardy)
    {lam : Fin r → ↥Complex.openRightHalfPlane} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hγ : ∀ j : Fin r, γ j ≠ 0)
    (hGr : Gr = ∑ j : Fin r, γ j • cauchyKer (lam j)) :
    let V := modelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1)
    let DV := derivModelSubspaceDiff HalfPlaneHardy Complex.openRightHalfPlane lam (fun _ ↦ 1)
    let Vr := Submodule.span ℂ (Set.range fun j : Fin r ↦ cauchyKer (lam j))
    (∀ H₁ ∈ V, ∀ H₂ ∈ DV, ⟪G - Gr, H₁ + H₂⟫_ℂ = 0) ↔
      (∀ j : Fin r, ∀ i ≤ 1,
        iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane G i (lam j).1 =
          iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane Gr i (lam j).1) ∧
      (∀ H₁ ∈ Vr, ∀ H₂ ∈ Vr, ∀ P : HalfPlaneHardy,
        (∀ s ∈ Complex.openRightHalfPlane, P.laplace s = Gr.laplace s * H₁.laplace s) →
        ⟪G - Gr, P + H₂⟫_ℂ = 0) ∧
      (∀ j : Fin r, Gr.laplace (lam j).1 = G.laplace (lam j).1 ∧
        deriv Gr.laplace (lam j).1 = deriv G.laplace (lam j).1) := by
  intro V DV Vr
  have h12 : (∀ H₁ ∈ V, ∀ H₂ ∈ DV, ⟪G - Gr, H₁ + H₂⟫_ℂ = 0) ↔
      (∀ j : Fin r, ∀ i ≤ 1,
        iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane G i (lam j).1 =
          iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane Gr i (lam j).1) :=
    equiv_ortho_mlc_full (m := 1) Complex.isOpen_openRightHalfPlane
      (HalfPlaneHardy.contDiffOn_kernelSliceExt.of_le le_top) G Gr (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have h24 : (∀ j : Fin r, ∀ i ≤ 1,
        iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane G i (lam j).1 =
          iteratedWirtingerDeriv HalfPlaneHardy Complex.openRightHalfPlane Gr i (lam j).1) ↔
      (∀ j : Fin r, Gr.laplace (lam j).1 = G.laplace (lam j).1 ∧
        deriv Gr.laplace (lam j).1 = deriv G.laplace (lam j).1) := by
    constructor
    · intro h j
      have h0 := h j 0 (Nat.zero_le 1)
      have h1 := h j 1 le_rfl
      rw [iteratedWirtingerDeriv_zero, iteratedWirtingerDeriv_zero,
        evalExt_apply_mem G (lam j).2, evalExt_apply_mem Gr (lam j).2] at h0
      rw [HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv G (lam j).2,
        HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv Gr (lam j).2] at h1
      exact ⟨h0.symm, h1.symm⟩
    · intro h j i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · rw [iteratedWirtingerDeriv_zero, iteratedWirtingerDeriv_zero,
          evalExt_apply_mem G (lam j).2, evalExt_apply_mem Gr (lam j).2]
        exact (h j).1.symm
      · rw [HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv G (lam j).2,
          HalfPlaneHardy.iteratedWirtingerDeriv_one_eq_deriv Gr (lam j).2]
        exact (h j).2.symm
  have h34 := halfPlaneHardy_equiv_mlc_ortho G Gr hlam hγ hGr
  constructor
  · intro hortho
    have hmlc := h12.mp hortho
    have h4 := h24.mp hmlc
    exact ⟨hmlc, h34.mpr h4, h4⟩
  · rintro ⟨hmlc, _, _⟩
    exact h12.mpr hmlc

end HalfPlaneSpecializations

end Papers.arxiv_2610_28224
