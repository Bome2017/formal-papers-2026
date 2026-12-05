module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2610_21231.VariationalSubadditivity
public import Papers.arxiv_2610_21231.VariationalLogSubadditivity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Variational Divergence-Subadditivity Criteria and Parametric Constructions

Formalization of Theorems 3–4, the general
non-monotone $u$ criterion, the parametric integral construction $f_\gamma$, and errata
counterexamples for *On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`),
proved completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.isDivergenceSubadditive_of_TClass_Ici`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_of_TClassNeg_Ico`:
  general criteria on $[0, \infty)$ and $[0, r)$ for arbitrary positive concave $u$ without
  requiring monotonicity of $u$ (Remark L441–443).
* `Papers.arxiv_2610_21231.isDivergenceSubadditive_concave_of_TClass`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_concave_of_TClass_Ici`:
  Theorem 3 for concave transforms $G(x) = \int_0^x u(t)^{-1}\,dt$.
* `Papers.arxiv_2610_21231.isDivergenceSubadditive_convex_of_TClassNeg`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_convex_of_TClassNeg_Ico`:
  Theorem 4 for convex transforms $G(x) = \int_0^x u(t)^{-1}\,dt$.
* `Papers.arxiv_2610_21231.variationalParamF`,
  `Papers.arxiv_2610_21231.variationalParamF_spec`,
  `Papers.arxiv_2610_21231.convexOn_variationalParamF`:
  parametric integral generator construction (Remark L405–415).
* `Papers.arxiv_2610_21231.theorem3_counterexample_infinite_fDivMax`,
  `Papers.arxiv_2610_21231.theorem4_counterexample_not_surjective`,
  `Papers.arxiv_2610_21231.theorem4_counterexample_domain_exceeded`:
  witnesses for omitted finiteness and range/domain hypotheses in Theorems 3 and 4.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{th:concave:G}` (Theorem 3), `\label{th:convex:G}` (Theorem 4), parametric construction
  remark (L405–415), and non-monotone $u$ remark (L441–443).

## Formalization Notes

* In Theorem 3, when $\mathsf{D_m}(f) = +\infty$, the upper threshold on
  $\gamma$ is degenerate and $(G, f)$ can fail divergence-subadditivity even with
  $x^2 f''(x) \in \mathcal{T}_1$, as witnessed by `theorem3_counterexample_infinite_fDivMax`.
* In Theorem 4, the bounded-interval range condition
  $\lim_{x \to \nu^-} G(x) = +\infty$ and strict domain bound $\mathsf{D_m}(f) < \nu$ are
  required, as witnessed by `theorem4_counterexample_not_surjective` and
  `theorem4_counterexample_domain_exceeded`.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

section GeneralCriteria

private lemma halfOpenDomain_top_eq :
    {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Set.Ici 0 := by
  ext x; simp

private lemma openDomain_top_eq :
    {x : ℝ | 0 < x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Set.Ioi 0 := by
  ext x; simp

private lemma halfOpenDomain_ofReal_eq {r : ℝ} (hr : 0 < r) :
    {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ENNReal.ofReal r} = Set.Ico 0 r := by
  ext x
  simp [ENNReal.ofReal_lt_ofReal_iff hr]

private lemma openDomain_ofReal_eq {r : ℝ} (hr : 0 < r) :
    {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ENNReal.ofReal r} = Set.Ioo 0 r := by
  ext x
  simp [ENNReal.ofReal_lt_ofReal_iff hr]

private lemma strictMonoOn_integralInvTransform_Ici {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u) (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    StrictMonoOn (integralInvTransform u) (Set.Ici 0) := by
  simpa only [halfOpenDomain_top_eq] using
    integralInvTransform_strictMonoOn (ν := ⊤) (openDomain_top_eq.symm ▸ hu_conc)
      (fun t ht _ ↦ hu_pos t ht) (fun x hx ↦ hu_int x hx.1)

private lemma strictMonoOn_integralInvTransform_Ico {r : ℝ} (hr : 0 < r) {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u) (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    StrictMonoOn (integralInvTransform u) (Set.Ico 0 r) := by
  simpa only [halfOpenDomain_ofReal_eq hr] using
    integralInvTransform_strictMonoOn (ν := ENNReal.ofReal r)
      ((openDomain_ofReal_eq hr).symm ▸ hu_conc)
      (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩)
      (fun x hx ↦ hu_int x (halfOpenDomain_ofReal_eq hr ▸ hx))

/-- General positive-$\mathcal{T}_\gamma$ divergence-subadditivity criterion on $[0, \infty)$
without monotonicity assumptions on `u` (Remark L441–443). -/
theorem isDivergenceSubadditive_of_TClass_Ici {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hDm_pos : 0 < InformationTheory.fDivMax f)
    (hDm_top : InformationTheory.fDivMax f ≠ ⊤)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma γ)
    (hγ_le : let G := integralInvTransform u
      let m := (InformationTheory.fDivMax f).toReal
      let GInv := Function.invFunOn G (Set.Ici 0)
      γ ≤ (GInv (2 * G m) - 2 * m) / m ^ 2) :
    IsDivergenceSubadditive.{u} (integralInvTransform u) f := by
  let G := integralInvTransform u
  let m := (InformationTheory.fDivMax f).toReal
  let GInv := Function.invFunOn G (Set.Ici 0)
  have hm_pos : 0 < m := ENNReal.toReal_pos hDm_pos.ne' hDm_top
  have hsm : StrictMonoOn G (Set.Ici 0) :=
    strictMonoOn_integralInvTransform_Ici hu_conc hu_pos hu_int
  have himg : G '' Set.Ici 0 = Set.Ici 0 :=
    image_integralInvTransform_Ici_eq hu_conc hu_pos hu_int
  have hG0 : G 0 = 0 := integralInvTransform_zero u
  have hAdm : IsAdmissiblePair G f := by
    refine (isAdmissiblePair_iff G f).mpr ⟨hf_cvx, hf1, hG0, ?_, ?_⟩
    · exact hsm.monotoneOn.mono fun _ hx ↦ (mem_fDivDomain_iff.mp hx).1
    · intro x hx
      have hx0 : 0 ≤ x := (mem_fDivDomain_iff.mp hx).1
      simpa [hG0] using hsm.monotoneOn (by simp) hx0 hx0
  refine (isDivergenceSubadditive_iff G f).mpr ⟨hAdm, ?_⟩
  intro α β _ _ _ _ _ _ qY rY qZ rZ hqY hqZ
  simp only [variationalGFDiv_def]
  set a := (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal
  set b := (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal
  set c := (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have ha_le : a ≤ m := ENNReal.toReal_mono hDm_top
    (InformationTheory.fDiv_le_fDivMax hf_ioi hf1 (pmf_absolutelyContinuous_of_zero hqY))
  have hb_le : b ≤ m := ENNReal.toReal_mono hDm_top
    (InformationTheory.fDiv_le_fDivMax hf_ioi hf1 (pmf_absolutelyContinuous_of_zero hqZ))
  have ha_mem : a ∈ Set.Icc 0 m := ⟨ENNReal.toReal_nonneg, ha_le⟩
  have hb_mem : b ∈ Set.Icc 0 m := ⟨ENNReal.toReal_nonneg, hb_le⟩
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hprod := fDiv_prod_le_quad_add hγ_pos hf_cvx hf1 hf_c2 hg_mem qY rY qZ rZ hqY hqZ
  have hquad : a + b + γ * a * b ≤ a + b + (GInv (2 * G m) - 2 * m) / m ^ 2 * (a * b) := by
    have hab : 0 ≤ a * b := mul_nonneg ha_mem.1 hb_mem.1
    nlinarith [mul_le_mul_of_nonneg_right hγ_le hab]
  have hconc : ∀ k ∈ Set.Icc 0 m, ConcaveOn ℝ (Set.Icc 0 m) (fun x ↦ GInv (G x + G k)) :=
    fun k hk ↦ (concaveOn_inv_add_integralInvTransform_Ici hu_conc hu_pos hu_int hk.1).subset
      Set.Icc_subset_Ici_self (convex_Icc 0 m)
  have hinv_bd := inv_add_ge_quad hm_pos Set.Icc_subset_Ici_self hsm.injOn hG0 hconc ha_mem hb_mem
  have hGa : 0 ≤ G a := by simpa [hG0] using hsm.monotoneOn (by simp) ha_mem.1 ha_mem.1
  have hGb : 0 ≤ G b := by simpa [hG0] using hsm.monotoneOn (by simp) hb_mem.1 hb_mem.1
  have hsum_img : G a + G b ∈ G '' Set.Ici 0 := by
    rw [himg]
    exact add_nonneg hGa hGb
  have hc_le : c ≤ GInv (G a + G b) := by dsimp only [GInv, G, m] at *; linarith
  have hGc := hsm.monotoneOn hc0 (Function.invFunOn_mem hsum_img) hc_le
  rwa [Function.invFunOn_eq hsum_img] at hGc

/-- General negative-$\mathcal{T}_\gamma^-$ divergence-subadditivity criterion on $[0, r)$
(`0 < r`) without monotonicity assumptions on `u` (Remark L441–443). -/
theorem isDivergenceSubadditive_of_TClassNeg_Ico {r : ℝ} (hr : 0 < r) {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u)
    (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (htend : Tendsto (integralInvTransform u) (𝓝[<] r) atTop)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hDm_pos : 0 < InformationTheory.fDivMax f)
    (hDm_lt : InformationTheory.fDivMax f < ENNReal.ofReal r)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg γ)
    (hγ_ge : let G := integralInvTransform u
      let m := (InformationTheory.fDivMax f).toReal
      let GInv := Function.invFunOn G (Set.Ico 0 r)
      (2 * m - GInv (2 * G m)) / m ^ 2 ≤ γ) :
    IsDivergenceSubadditive.{u} (integralInvTransform u) f := by
  let G := integralInvTransform u
  let m := (InformationTheory.fDivMax f).toReal
  let GInv := Function.invFunOn G (Set.Ico 0 r)
  have hDm_top : InformationTheory.fDivMax f ≠ ⊤ := hDm_lt.ne_top
  have hm_pos : 0 < m := ENNReal.toReal_pos hDm_pos.ne' hDm_top
  have hm_lt_r : m < r := by
    dsimp only [m]
    rw [← ENNReal.ofReal_toReal hDm_top] at hDm_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hDm_lt
  have hIcc_sub : Set.Icc 0 m ⊆ Set.Ico 0 r := Set.Icc_subset_Ico_right hm_lt_r
  have hdom_sub : fDivDomain f ⊆ Set.Ico 0 r := by
    intro x hx
    rw [mem_fDivDomain_iff] at hx
    exact ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff hr).mp (hx.2.trans hDm_lt)⟩
  have hsm : StrictMonoOn G (Set.Ico 0 r) :=
    strictMonoOn_integralInvTransform_Ico hr hu_conc hu_pos hu_int
  have himg : G '' Set.Ico 0 r = Set.Ici 0 :=
    (image_integralInvTransform_Ico_eq_Ici_iff hr hu_conc hu_pos hu_int).mpr htend
  have hG0 : G 0 = 0 := integralInvTransform_zero u
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 r := ⟨le_rfl, hr⟩
  have hAdm : IsAdmissiblePair G f := by
    refine (isAdmissiblePair_iff G f).mpr ⟨hf_cvx, hf1, hG0, hsm.monotoneOn.mono hdom_sub, ?_⟩
    intro x hx
    simpa [hG0] using hsm.monotoneOn h0_mem (hdom_sub hx) (mem_fDivDomain_iff.mp hx).1
  refine (isDivergenceSubadditive_iff G f).mpr ⟨hAdm, ?_⟩
  intro α β _ _ _ _ _ _ qY rY qZ rZ hqY hqZ
  simp only [variationalGFDiv_def]
  set a := (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal
  set b := (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal
  set c := (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hprod_ac : ∀ p : α × β, (rY.prod rZ) p = 0 → (qY.prod qZ) p = 0 := by
    rintro ⟨y, z⟩ hp
    simp only [PMF.prod_apply, mul_eq_zero] at hp ⊢
    exact hp.elim (fun hy ↦ Or.inl (hqY y hy)) (fun hz ↦ Or.inr (hqZ z hz))
  have ha_le : a ≤ m := ENNReal.toReal_mono hDm_top
    (InformationTheory.fDiv_le_fDivMax hf_ioi hf1 (pmf_absolutelyContinuous_of_zero hqY))
  have hb_le : b ≤ m := ENNReal.toReal_mono hDm_top
    (InformationTheory.fDiv_le_fDivMax hf_ioi hf1 (pmf_absolutelyContinuous_of_zero hqZ))
  have hc_le_m : c ≤ m := ENNReal.toReal_mono hDm_top
    (InformationTheory.fDiv_le_fDivMax hf_ioi hf1 (pmf_absolutelyContinuous_of_zero hprod_ac))
  have ha_mem : a ∈ Set.Icc 0 m := ⟨ENNReal.toReal_nonneg, ha_le⟩
  have hb_mem : b ∈ Set.Icc 0 m := ⟨ENNReal.toReal_nonneg, hb_le⟩
  have hc_mem : c ∈ Set.Ico 0 r := hIcc_sub ⟨ENNReal.toReal_nonneg, hc_le_m⟩
  have hprod := fDiv_prod_le_quad_sub hγ_pos hf_cvx hf1 hf_c2 hg_mem qY rY qZ rZ hqY hqZ
  have hquad : a + b - γ * a * b ≤ a + b + (GInv (2 * G m) - 2 * m) / m ^ 2 * (a * b) := by
    have hab : 0 ≤ a * b := mul_nonneg ha_mem.1 hb_mem.1
    have hcoeff : -γ ≤ (GInv (2 * G m) - 2 * m) / m ^ 2 := by
      have h' : (GInv (2 * G m) - 2 * m) / m ^ 2 = -((2 * m - GInv (2 * G m)) / m ^ 2) := by
        ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hab]
  have hconc : ∀ k ∈ Set.Icc 0 m, ConcaveOn ℝ (Set.Icc 0 m) (fun x ↦ GInv (G x + G k)) :=
    fun k hk ↦ (concaveOn_inv_add_integralInvTransform_Ico_of_tendsto hr hu_conc hu_pos hu_int
      htend (hIcc_sub hk)).2.subset hIcc_sub (convex_Icc 0 m)
  have hinv_bd := inv_add_ge_quad hm_pos hIcc_sub hsm.injOn hG0 hconc ha_mem hb_mem
  have hGa : 0 ≤ G a := by simpa [hG0] using hsm.monotoneOn h0_mem (hIcc_sub ha_mem) ha_mem.1
  have hGb : 0 ≤ G b := by simpa [hG0] using hsm.monotoneOn h0_mem (hIcc_sub hb_mem) hb_mem.1
  have hsum_img : G a + G b ∈ G '' Set.Ico 0 r := by
    rw [himg]
    exact add_nonneg hGa hGb
  have hc_le : c ≤ GInv (G a + G b) := by dsimp only [GInv, G, m] at *; linarith
  have hGc := hsm.monotoneOn hc_mem (Function.invFunOn_mem hsum_img) hc_le
  rwa [Function.invFunOn_eq hsum_img] at hGc

end GeneralCriteria

section Theorems3And4

/-- Nonnegativity of `(G⁻¹(2 G m) - 2 m) / m^2` for concave `G = integralInvTransform u`. -/
theorem inv_two_mul_sub_two_mul_div_sq_nonneg {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_mono : MonotoneOn u (Set.Ioi 0))
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    {m : ℝ} (hm : 0 ≤ m) :
    let G := integralInvTransform u
    let GInv := Function.invFunOn G (Set.Ici 0)
    0 ≤ (GInv (2 * G m) - 2 * m) / m ^ 2 := by
  intro G GInv
  have hG_conc : ConcaveOn ℝ (Set.Ici 0) G :=
    concaveOn_integralInvTransform_of_monotoneOn hu_conc hu_mono hu_pos hu_int
  have hsm : StrictMonoOn G (Set.Ici 0) :=
    strictMonoOn_integralInvTransform_Ici hu_conc hu_pos hu_int
  have himg : G '' Set.Ici 0 = Set.Ici 0 :=
    image_integralInvTransform_Ici_eq hu_conc hu_pos hu_int
  have hG0 : G 0 = 0 := integralInvTransform_zero u
  have hGm : 0 ≤ G m := by simpa [hG0] using hsm.monotoneOn (by simp) hm hm
  have h2Gm_img : 2 * G m ∈ G '' Set.Ici 0 := by
    rw [himg]
    exact mul_nonneg zero_le_two hGm
  have h2m_le : G (2 * m) ≤ G (GInv (2 * G m)) := by
    rw [Function.invFunOn_eq h2Gm_img]
    exact concave_two_mul_le hG_conc hG0 hm
  have h2m_le_inv : 2 * m ≤ GInv (2 * G m) := by
    by_contra hnot
    exact not_lt_of_ge h2m_le
      (hsm (Function.invFunOn_mem h2Gm_img) (mul_nonneg zero_le_two hm) (not_le.mp hnot))
  exact div_nonneg (sub_nonneg.mpr h2m_le_inv) (sq_nonneg m)

/-- **Theorem 3**: if `u` is positive, nondecreasing, and concave on
`(0, ∞)` with interval-integrable reciprocal on `[0, ∞)`, `f` is `C^4` on `(0, ∞)` and convex on
`[0, ∞)` with `f 1 = 0` and `0 < fDivMax f < ⊤`, and `x ^ 2 * f''(x) ∈ TClassGamma γ` for
`0 < γ ≤ (G⁻¹(2 G(D_m(f))) - 2 D_m(f)) / D_m(f)^2`, then `G = integralInvTransform u` is concave
on `[0, ∞)` and `(G, f)` is divergence-subadditive. -/
theorem isDivergenceSubadditive_concave_of_TClass {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_mono : MonotoneOn u (Set.Ioi 0))
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0)
    (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hDm_pos : 0 < InformationTheory.fDivMax f)
    (hDm_top : InformationTheory.fDivMax f ≠ ⊤)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma γ)
    (hγ_le : let G := integralInvTransform u
      let m := (InformationTheory.fDivMax f).toReal
      let GInv := Function.invFunOn G (Set.Ici 0)
      γ ≤ (GInv (2 * G m) - 2 * m) / m ^ 2) :
    ConcaveOn ℝ (Set.Ici 0) (integralInvTransform u) ∧
      IsDivergenceSubadditive.{u} (integralInvTransform u) f :=
  ⟨concaveOn_integralInvTransform_of_monotoneOn hu_conc hu_mono hu_pos hu_int,
    isDivergenceSubadditive_of_TClass_Ici hu_conc hu_pos hu_int hf_cvx hf1
      (hf_c4.of_le (by norm_num)) hDm_pos hDm_top hγ_pos hg_mem hγ_le⟩

/-- **Theorem 3 (`\label{th:concave:G}`, `[0, ∞)` form)**: variant assuming concavity,
monotonicity, and positivity of `u` on all of `[0, ∞)`, deriving interval integrability
automatically. -/
theorem isDivergenceSubadditive_concave_of_TClass_Ici {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) u)
    (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_pos : ∀ t ≥ 0, 0 < u t)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0)
    (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hDm_pos : 0 < InformationTheory.fDivMax f)
    (hDm_top : InformationTheory.fDivMax f ≠ ⊤)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma γ)
    (hγ_le : let G := integralInvTransform u
      let m := (InformationTheory.fDivMax f).toReal
      let GInv := Function.invFunOn G (Set.Ici 0)
      γ ≤ (GInv (2 * G m) - 2 * m) / m ^ 2) :
    ConcaveOn ℝ (Set.Ici 0) (integralInvTransform u) ∧
      IsDivergenceSubadditive.{u} (integralInvTransform u) f :=
  isDivergenceSubadditive_concave_of_TClass
    (hu_conc.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0))
    (hu_mono.mono (Set.Ioi_subset_Ici le_rfl))
    (fun t ht ↦ hu_pos t ht.le)
    (intervalIntegrable_inv_of_concaveOn_pos_Ici hu_conc hu_pos)
    hf_cvx hf1 hf_c4 hDm_pos hDm_top hγ_pos hg_mem hγ_le

/-- Doubling inequality `2 * G x ≤ G (2 * x)` on `[0, r)` for a convex function `G` on `[0, r)`
with `G 0 = 0` whenever `0 ≤ x` and `2 * x < r`. -/
theorem convex_two_mul_ge_Ico {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Set.Ico 0 r) G) (hG0 : G 0 = 0)
    {x : ℝ} (hx0 : 0 ≤ x) (h2x : 2 * x < r) : 2 * G x ≤ G (2 * x) := by
  have hcomb := hG.2 (by simp [hr] : (0 : ℝ) ∈ Set.Ico 0 r) ⟨by linarith, h2x⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, hG0] at hcomb
  rw [show (1 / 2 : ℝ) * (2 * x) = x by ring] at hcomb
  linarith

/-- Nonnegativity of `(2 * m - G⁻¹(2 G m)) / m^2` for convex `G = integralInvTransform u` on
`[0, r)`. -/
theorem two_mul_sub_inv_two_mul_div_sq_nonneg {r : ℝ} (hr : 0 < r) {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u)
    (hu_anti : AntitoneOn u (Set.Ioo 0 r))
    (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (htend : Tendsto (integralInvTransform u) (𝓝[<] r) atTop)
    {m : ℝ} (hm : m ∈ Set.Ico 0 r) :
    let G := integralInvTransform u
    let GInv := Function.invFunOn G (Set.Ico 0 r)
    0 ≤ (2 * m - GInv (2 * G m)) / m ^ 2 := by
  intro G GInv
  have hG_cvx : ConvexOn ℝ (Set.Ico 0 r) G :=
    convexOn_integralInvTransform_of_antitoneOn hr hu_conc hu_anti hu_pos hu_int
  have hsm : StrictMonoOn G (Set.Ico 0 r) :=
    strictMonoOn_integralInvTransform_Ico hr hu_conc hu_pos hu_int
  have himg : G '' Set.Ico 0 r = Set.Ici 0 :=
    (image_integralInvTransform_Ico_eq_Ici_iff hr hu_conc hu_pos hu_int).mpr htend
  have hG0 : G 0 = 0 := integralInvTransform_zero u
  have hGm : 0 ≤ G m := by simpa [hG0] using hsm.monotoneOn ⟨le_rfl, hr⟩ hm hm.1
  have h2Gm_img : 2 * G m ∈ G '' Set.Ico 0 r := by
    rw [himg]
    exact mul_nonneg zero_le_two hGm
  have hinv_le_2m : GInv (2 * G m) ≤ 2 * m := by
    by_cases h2m : 2 * m < r
    · have hle : G (GInv (2 * G m)) ≤ G (2 * m) := by
        rw [Function.invFunOn_eq h2Gm_img]
        exact convex_two_mul_ge_Ico hr hG_cvx hG0 hm.1 h2m
      by_contra hnot
      exact not_lt_of_ge hle
        (hsm ⟨mul_nonneg zero_le_two hm.1, h2m⟩ (Function.invFunOn_mem h2Gm_img) (not_le.mp hnot))
    · have hlt_r : GInv (2 * G m) < r := (Function.invFunOn_mem h2Gm_img).2
      linarith [not_lt.mp h2m]
  exact div_nonneg (sub_nonneg.mpr hinv_le_2m) (sq_nonneg m)

/-- **Theorem 4**: if `u` is positive, nonincreasing, and concave on
`(0, r)` (`0 < r`) with interval-integrable reciprocal on `[0, r)` and
`Tendsto (integralInvTransform u) (𝓝[<] r) atTop`, `f` is `C^4` on `(0, ∞)` and convex on
`[0, ∞)` with `f 1 = 0` and `0 < fDivMax f < ENNReal.ofReal r`, and
`x ^ 2 * f''(x) ∈ TClassGammaNeg γ` for `0 < γ` and
`(2 D_m(f) - G⁻¹(2 G(D_m(f)))) / D_m(f)^2 ≤ γ`, then `G = integralInvTransform u` is convex on
`[0, r)` and `(G, f)` is divergence-subadditive. -/
theorem isDivergenceSubadditive_convex_of_TClassNeg {r : ℝ} (hr : 0 < r) {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u)
    (hu_anti : AntitoneOn u (Set.Ioo 0 r))
    (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (htend : Tendsto (integralInvTransform u) (𝓝[<] r) atTop)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0)
    (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hDm_pos : 0 < InformationTheory.fDivMax f)
    (hDm_lt : InformationTheory.fDivMax f < ENNReal.ofReal r)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg γ)
    (hγ_ge : let G := integralInvTransform u
      let m := (InformationTheory.fDivMax f).toReal
      let GInv := Function.invFunOn G (Set.Ico 0 r)
      (2 * m - GInv (2 * G m)) / m ^ 2 ≤ γ) :
    ConvexOn ℝ (Set.Ico 0 r) (integralInvTransform u) ∧
      IsDivergenceSubadditive.{u} (integralInvTransform u) f :=
  ⟨convexOn_integralInvTransform_of_antitoneOn hr hu_conc hu_anti hu_pos hu_int,
    isDivergenceSubadditive_of_TClassNeg_Ico hr hu_conc hu_pos hu_int htend hf_cvx hf1
      (hf_c4.of_le (by norm_num)) hDm_pos hDm_lt hγ_pos hg_mem hγ_ge⟩

/-- **Theorem 4 (`\label{th:convex:G}`, `[0, r)` form)**: variant assuming concavity,
antitonicity, and positivity of `u` on `[0, r)`, deriving interval integrability automatically. -/
theorem isDivergenceSubadditive_convex_of_TClassNeg_Ico {r : ℝ} (hr : 0 < r) {u f : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ico 0 r) u)
    (hu_anti : AntitoneOn u (Set.Ico 0 r))
    (hu_pos : ∀ t ∈ Set.Ico 0 r, 0 < u t)
    (htend : Tendsto (integralInvTransform u) (𝓝[<] r) atTop)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0)
    (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hDm_pos : 0 < InformationTheory.fDivMax f)
    (hDm_lt : InformationTheory.fDivMax f < ENNReal.ofReal r)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg γ)
    (hγ_ge : let G := integralInvTransform u
      let m := (InformationTheory.fDivMax f).toReal
      let GInv := Function.invFunOn G (Set.Ico 0 r)
      (2 * m - GInv (2 * G m)) / m ^ 2 ≤ γ) :
    ConvexOn ℝ (Set.Ico 0 r) (integralInvTransform u) ∧
      IsDivergenceSubadditive.{u} (integralInvTransform u) f :=
  isDivergenceSubadditive_convex_of_TClassNeg hr
    (hu_conc.subset Set.Ioo_subset_Ico_self (convex_Ioo 0 r))
    (hu_anti.mono Set.Ioo_subset_Ico_self)
    (fun t ht ↦ hu_pos t (Set.Ioo_subset_Ico_self ht))
    (intervalIntegrable_inv_of_concaveOn_pos_Ico hr hu_conc hu_pos)
    htend hf_cvx hf1 hf_c4 hDm_pos hDm_lt hγ_pos hg_mem hγ_ge

end Theorems3And4

section ParametricConstruction

/-- Parametric integral generator construction (Remark L405–415):
`f(x) = aTilde * (x - 1) + ∫ t in 1..x, (x - t) * ℓ t / t ^ 2`. -/
noncomputable def variationalParamF (aTilde : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  aTilde * (x - 1) + ∫ t in (1 : ℝ)..x, (x - t) * ℓ t / t ^ 2

/-- Function-level definitional unfolding of `variationalParamF`. -/
theorem variationalParamF_def (aTilde : ℝ) (ℓ : ℝ → ℝ) :
    variationalParamF aTilde ℓ =
      fun x ↦ aTilde * (x - 1) + ∫ t in (1 : ℝ)..x, (x - t) * ℓ t / t ^ 2 := by rfl

/-- Pointwise evaluation of `variationalParamF`. -/
@[simp]
theorem variationalParamF_apply (aTilde : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) :
    variationalParamF aTilde ℓ x =
      aTilde * (x - 1) + ∫ t in (1 : ℝ)..x, (x - t) * ℓ t / t ^ 2 := by rfl

/-- Normalization `variationalParamF aTilde ℓ 1 = 0`. -/
theorem variationalParamF_one (aTilde : ℝ) (ℓ : ℝ → ℝ) :
    variationalParamF aTilde ℓ 1 = 0 := by
  simp [variationalParamF_apply]

private lemma intervalIntegrable_div_pow {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Set.Ioi 0))
    {k : ℕ} {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ ↦ ℓ t / t ^ k) volume 1 x := by
  have hsub : Set.uIcc 1 x ⊆ Set.Ioi 0 := by
    intro t ht
    rcases le_total 1 x with h1x | hx1
    · rw [Set.uIcc_of_le h1x] at ht
      exact zero_lt_one.trans_le ht.1
    · rw [Set.uIcc_of_ge hx1] at ht
      exact hx.trans_le ht.1
  have hcont : ContinuousOn (fun t : ℝ ↦ ℓ t / t ^ k) (Set.Ioi 0) :=
    hℓ.div (continuousOn_id.pow k) fun t ht ↦ pow_ne_zero k (Set.mem_Ioi.mp ht).ne'
  exact (hcont.mono hsub).intervalIntegrable

/-- First derivative of `variationalParamF aTilde ℓ` at every `x > 0`. -/
theorem hasDerivAt_variationalParamF {aTilde : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (variationalParamF aTilde ℓ)
      (aTilde + ∫ t in (1 : ℝ)..x, ℓ t / t ^ 2) x := by
  let I₁ : ℝ → ℝ := fun s ↦ ∫ t in (1 : ℝ)..s, ℓ t / t ^ 2
  let I₂ : ℝ → ℝ := fun s ↦ ∫ t in (1 : ℝ)..s, ℓ t / t
  have hEq : Set.EqOn (variationalParamF aTilde ℓ)
      (fun s ↦ aTilde * (s - 1) + (s * I₁ s - I₂ s)) (Set.Ioi 0) := by
    intro s hs
    have hi₁ := intervalIntegrable_div_pow hℓ (k := 2) hs
    have hi₂ : IntervalIntegrable (fun t : ℝ ↦ ℓ t / t) volume 1 s := by
      simpa using intervalIntegrable_div_pow hℓ (k := 1) hs
    have hcon : ∫ t in (1 : ℝ)..s, (s - t) * ℓ t / t ^ 2 =
        ∫ t in (1 : ℝ)..s, s * (ℓ t / t ^ 2) - ℓ t / t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_pos : 0 < t := by
        rcases le_total 1 s with h1s | hs1
        · rw [Set.uIcc_of_le h1s] at ht; exact zero_lt_one.trans_le ht.1
        · rw [Set.uIcc_of_ge hs1] at ht; exact hs.trans_le ht.1
      field_simp [ht_pos.ne']
    rw [variationalParamF_apply, hcon,
      intervalIntegral.integral_sub (hi₁.const_mul s) hi₂, intervalIntegral.integral_const_mul]
  have hI₁ : HasDerivAt I₁ (ℓ x / x ^ 2) x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ ℓ t / t ^ 2) (Set.Ioi 0) :=
      hℓ.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
    exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_div_pow hℓ (k := 2) hx)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have hI₂ : HasDerivAt I₂ (ℓ x / x) x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ ℓ t / t) (Set.Ioi 0) :=
      hℓ.div continuousOn_id fun t ht ↦ (Set.mem_Ioi.mp ht).ne'
    have hi₂ : IntervalIntegrable (fun t : ℝ ↦ ℓ t / t) volume 1 x := by
      simpa using intervalIntegrable_div_pow hℓ (k := 1) hx
    exact intervalIntegral.integral_hasDerivAt_right hi₂
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have hlin : HasDerivAt (fun s : ℝ ↦ aTilde * (s - 1)) aTilde x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul aTilde
  have hcomb := hlin.add (((hasDerivAt_id x).mul hI₁).sub hI₂)
  have hev : (fun s ↦ aTilde * (s - 1) + (s * I₁ s - I₂ s)) =ᶠ[𝓝 x]
      variationalParamF aTilde ℓ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hs ↦ (hEq hs).symm
  refine (hcomb.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp only [I₁, id]
  field_simp [hx.ne']
  ring

/-- Verification of the parametric construction `variationalParamF` (Remark L405–415):
for any `ℓ` continuous on `(0, ∞)`, `f(1) = 0` and `x^2 f''(x) = ℓ(x)` for all `x > 0`. -/
theorem variationalParamF_spec {aTilde : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Set.Ioi 0)) :
    variationalParamF aTilde ℓ 1 = 0 ∧
      ∀ x > 0, x ^ 2 * deriv (deriv (variationalParamF aTilde ℓ)) x = ℓ x := by
  refine ⟨variationalParamF_one aTilde ℓ, fun x hx ↦ ?_⟩
  have hev : deriv (variationalParamF aTilde ℓ) =ᶠ[𝓝 x]
      fun s ↦ aTilde + ∫ t in (1 : ℝ)..s, ℓ t / t ^ 2 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun s hs ↦
      (hasDerivAt_variationalParamF hℓ hs).deriv
  have hcont : ContinuousOn (fun t : ℝ ↦ ℓ t / t ^ 2) (Set.Ioi 0) :=
    hℓ.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
  have hI₁ : HasDerivAt (fun s ↦ aTilde + ∫ t in (1 : ℝ)..s, ℓ t / t ^ 2) (ℓ x / x ^ 2) x :=
    (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_div_pow hℓ (k := 2) hx)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))).const_add aTilde
  rw [hev.deriv_eq, hI₁.deriv]
  field_simp [hx.ne']

/-- Convexity on `(0, ∞)` of `variationalParamF aTilde ℓ` whenever `ℓ` is continuous and
nonnegative on `(0, ∞)`. -/
theorem convexOn_variationalParamF {aTilde : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Set.Ioi 0)) (hℓ_nn : ∀ x > 0, 0 ≤ ℓ x) :
    ConvexOn ℝ (Set.Ioi 0) (variationalParamF aTilde ℓ) := by
  have hdiff : DifferentiableOn ℝ (variationalParamF aTilde ℓ) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_variationalParamF hℓ hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (variationalParamF aTilde ℓ)) (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_variationalParamF hℓ hx).deriv, (hasDerivAt_variationalParamF hℓ hy).deriv]
    have hsplit : (∫ t in (1 : ℝ)..y, ℓ t / t ^ 2) - (∫ t in (1 : ℝ)..x, ℓ t / t ^ 2) =
        ∫ t in x..y, ℓ t / t ^ 2 := by
      have hi1x := intervalIntegrable_div_pow hℓ (k := 2) hx
      have hi1y := intervalIntegrable_div_pow hℓ (k := 2) hy
      have hixy := hi1x.symm.trans hi1y
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1x hixy]
    have hnn : 0 ≤ ∫ t in x..y, ℓ t / t ^ 2 := by
      refine intervalIntegral.integral_nonneg hxy fun t ht ↦ ?_
      exact div_nonneg (hℓ_nn t (Set.mem_Ioi.mp hx |>.trans_le ht.1)) (sq_nonneg t)
    linarith
  exact hmono.convexOn_of_deriv (convex_Ioi 0) hdiff.continuousOn
    (by simpa [interior_Ioi] using hdiff)

end ParametricConstruction

section ErrataCounterexamples

private lemma sqrt_contDiffOn_Ioi (n : WithTop ℕ∞) :
    ContDiffOn ℝ n Real.sqrt (Set.Ioi 0) := by
  have hpow : ContDiffOn ℝ n (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (Set.Ioi 0) :=
    fun _ hx ↦ (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
  exact hpow.congr fun x _ ↦ Real.sqrt_eq_rpow x

private lemma hasDerivAt_const_mul_rpow {c p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ p) (c * p * x ^ (p - 1)) x := by
  simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl hx) (p := p)).const_mul c

private lemma integralInvTransform_two_sqrt_add_one {x : ℝ} (hx : 0 ≤ x) :
    integralInvTransform (fun t ↦ 2 * Real.sqrt (t + 1)) x = Real.sqrt (x + 1) - 1 := by
  rw [integralInvTransform_apply]
  have hd : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ Real.sqrt (s + 1) - 1) (2 * Real.sqrt (t + 1))⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have hpos_lt : 0 < t + 1 := by linarith [ht.1]
    have hd1 := ((Real.hasDerivAt_rpow_const (Or.inl hpos_lt.ne') (p := (1 : ℝ) / 2)).comp t
      ((hasDerivAt_id t).add_const 1)).sub_const 1
    refine (hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [Real.sqrt_eq_rpow])).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos_lt.le,
      ← Real.sqrt_eq_rpow, mul_inv, one_div, mul_one]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (2 * Real.sqrt (t + 1))⁻¹) volume 0 x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (2 * Real.sqrt (t + 1))⁻¹) (Set.Ici 0) :=
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).continuousOn.inv₀
        fun t ht ↦ by
          have ht1 : 0 < t + 1 := by linarith [Set.mem_Ici.mp ht]
          exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht1)).ne'
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact Set.Icc_subset_Ici_self
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private noncomputable def boolPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    norm_num)

private lemma fDiv_pure_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : ℝ → ℝ) (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf0 : ContinuousWithinAt f (Set.Ici 0) 0)
    (a₀ : α) (r : PMF α) (hr_ne : ∀ a : α, r a ≠ 0) :
    (∀ a : α, r a = 0 → PMF.pure a₀ a = 0) ∧
      (InformationTheory.fDiv f (PMF.pure a₀).toMeasure r.toMeasure).toReal =
        (1 - (r a₀).toReal) * f 0 + (r a₀).toReal * f ((r a₀).toReal⁻¹) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hac : ∀ a : α, r a = 0 → PMF.pure a₀ a = 0 := fun a ha ↦ absurd ha (hr_ne a)
  refine ⟨hac, ?_⟩
  rw [fDiv_PMF_eq_ofReal_sum_atZero hf_cvx hf1 (PMF.pure a₀) r hac]
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hfAt0 : (InformationTheory.fDivAtZero f).toReal = f 0 := by
    have h0 : InformationTheory.fDivAtZero f = (f 0 : EReal) :=
      tendsto_nhds_unique (InformationTheory.tendsto_fDivAtZero hf_ioi)
        ((continuous_coe_real_ereal.tendsto _).comp
          (hf0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)))
    simp [h0]
  rw [hfAt0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
  have ha₀_term : (if r a₀ = 0 then 0 else if PMF.pure a₀ a₀ = 0 then (r a₀).toReal * f 0
      else (r a₀).toReal * f ((PMF.pure a₀ a₀).toReal / (r a₀).toReal)) =
      (r a₀).toReal * f ((r a₀).toReal⁻¹) := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hr_ne a₀)]; simp
  have herase_term : (∑ a ∈ Finset.univ.erase a₀,
      if r a = 0 then 0 else if PMF.pure a₀ a = 0 then (r a).toReal * f 0
      else (r a).toReal * f ((PMF.pure a₀ a).toReal / (r a).toReal)) =
      (∑ a ∈ Finset.univ.erase a₀, (r a).toReal) * f 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hr_ne a)]; simp [hne]
  have hsum_erase : ∑ a ∈ Finset.univ.erase a₀, (r a).toReal = 1 - (r a₀).toReal := by
    have htot := r.sum_toReal_eq_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)] at htot
    linarith
  rw [ha₀_term, herase_term, hsum_erase, add_comm]

/-- **Theorem 3 Erratum Counterexample**: omitting `D_m(f) < ∞` breaks Theorem 3.
For `u(t) = 2 √(t + 1)` (`G(x) = √(x + 1) - 1`) and `f(x) = x^(3/2) - (3/2)(x - 1) - 1`, `u` is
positive, increasing, and concave on `[0, ∞)` with interval-integrable reciprocal; `f` is `C^4`
on `(0, ∞)` and convex on `[0, ∞)` with `f 1 = 0` and `x^2 f''(x) ∈ TClassGamma 1`; yet
`fDivMax f = ⊤` and `(G, f)` is not divergence-subadditive. -/
theorem theorem3_counterexample_infinite_fDivMax :
    let u : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (t + 1)
    let G : ℝ → ℝ := fun x ↦ Real.sqrt (x + 1) - 1
    let f : ℝ → ℝ := fun x ↦ x ^ ((3 : ℝ) / 2) - (3 / 2) * (x - 1) - 1
    ConcaveOn ℝ (Set.Ici 0) u ∧ MonotoneOn u (Set.Ici 0) ∧ (∀ t ≥ 0, 0 < u t) ∧
      (∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) ∧
      Set.EqOn (integralInvTransform u) G (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ ContDiffOn ℝ 4 f (Set.Ioi 0) ∧
      (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma 1 ∧
      InformationTheory.fDivMax f = ⊤ ∧
      ¬ IsDivergenceSubadditive.{0} (integralInvTransform u) f ∧
      ¬ IsDivergenceSubadditive.{0} G f := by
  intro u G f
  have hu_conc : ConcaveOn ℝ (Set.Ici 0) u := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx1 : x + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
    have hy1 : y + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])
    have hsq := Real.strictConcaveOn_sqrt.concaveOn.2 hx1 hy1 ha hb hab
    simp only [smul_eq_mul, u] at hsq ⊢
    rw [show a * x + b * y + 1 = a * (x + 1) + b * (y + 1) by nth_rw 1 [← hab]; ring]
    nlinarith
  have hu_mono : MonotoneOn u (Set.Ici 0) :=
    fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
  have hu_pos : ∀ t ≥ 0, 0 < u t :=
    fun t ht ↦ mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
    intro x hx
    have hcont : ContinuousOn (fun t : ℝ ↦ (u t)⁻¹) (Set.Ici 0) :=
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).continuousOn.inv₀
        fun t ht ↦ (hu_pos t (Set.mem_Ici.mp ht)).ne'
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact Set.Icc_subset_Ici_self
  have hG_eq : Set.EqOn (integralInvTransform u) G (Set.Ici 0) :=
    fun _ hx ↦ integralInvTransform_two_sqrt_add_one hx
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) f := by
    have h1 := convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have h2 : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ -(3 / 2 : ℝ) * (x - 1) - 1) :=
      ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
    exact (h1.add h2).congr fun _ _ ↦ by dsimp [f]; ring
  have hf1 : f 1 = 0 := by norm_num [f]
  have hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0) := by
    have hpow : ContDiffOn ℝ 4 (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) (Set.Ioi 0) :=
      fun _ hx ↦ (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
    have haff : ContDiffOn ℝ 4 (fun x : ℝ ↦ (3 / 2 : ℝ) * (x - 1) + 1) (Set.Ioi 0) :=
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).add contDiffOn_const
    exact (hpow.sub haff).congr fun _ _ ↦ by dsimp [f]; ring
  have hf_deriv1 : Set.EqOn (deriv f) (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) - 3 / 2)
      (Set.Ioi 0) := by
    intro x hx
    have h1 := hasDerivAt_const_mul_rpow (c := 1) (p := (3 : ℝ) / 2) (Set.mem_Ioi.mp hx).ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * (t - 1) + 1) (3 / 2 : ℝ) x := by
      simpa using (((hasDerivAt_id x).sub_const 1).const_mul (3 / 2 : ℝ)).add_const 1
    have hd : HasDerivAt f (1 * (3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1) - 3 / 2) x :=
      (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by dsimp [f]; ring)
    rw [hd.deriv, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, one_mul]
  have hf_deriv2 : Set.EqOn (deriv (deriv f)) (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) := by
    intro x hx
    have hev : deriv f =ᶠ[𝓝 x] (fun t : ℝ ↦ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 / 2) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hf_deriv1
    rw [hev.deriv_eq, (hasDerivAt_const_mul_rpow (Set.mem_Ioi.mp hx).ne'
      (c := 3 / 2) (p := 1 / 2) |>.sub_const (3 / 2 : ℝ)).deriv,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  have hg_eq : Set.EqOn (fun x ↦ x ^ 2 * deriv (deriv f) x)
      (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ ((3 : ℝ) / 2)) (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [hf_deriv2 hx, mul_left_comm, ← Real.rpow_natCast x 2, ← Real.rpow_add (Set.mem_Ioi.mp hx)]
    norm_num
  have hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma 1 := by
    refine mem_tClassGamma_iff.mpr ⟨?_, ?_, ?_⟩
    · refine (contDiffOn_const.mul fun _ hx ↦
        (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hx).ne').contDiffWithinAt).congr hg_eq
    · intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · have hgx := hg_eq hx_pos; dsimp only at hgx; rw [hgx]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _)
    · intro x hx α hα
      have hg_d1 : Set.EqOn (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t))
          (fun t : ℝ ↦ (9 / 8 : ℝ) * t ^ (1 / 2 : ℝ)) (Set.Ioi 0) := by
        intro t ht
        have hev : (fun s ↦ s ^ 2 * deriv (deriv f) s) =ᶠ[𝓝 t]
            (fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ ((3 : ℝ) / 2)) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hg_eq
        rw [hev.deriv_eq, (hasDerivAt_const_mul_rpow (Set.mem_Ioi.mp ht).ne'
          (c := 3 / 4) (p := 3 / 2)).deriv, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
        ring
      have hg_d2 : deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x =
          (9 / 16 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
        have hev : deriv (fun t ↦ t ^ 2 * deriv (deriv f) t) =ᶠ[𝓝 x]
            (fun t : ℝ ↦ (9 / 8 : ℝ) * t ^ (1 / 2 : ℝ)) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hg_d1
        rw [hev.deriv_eq, (hasDerivAt_const_mul_rpow hx.ne' (c := 9 / 8) (p := 1 / 2)).deriv,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        ring
      have hga := hg_eq hα; have hgxα := hg_eq (div_pos hx hα)
      dsimp only at hga hgxα
      rw [hg_d2, hga, hgxα, one_mul]
      have hLHS : x ^ 2 * ((9 / 16 : ℝ) * x ^ (-(1 / 2 : ℝ))) =
          (9 / 16 : ℝ) * x ^ ((3 : ℝ) / 2) := by
        rw [mul_left_comm, ← Real.rpow_natCast x 2, ← Real.rpow_add hx]; norm_num
      have hRHS : (3 / 4 : ℝ) * α ^ ((3 : ℝ) / 2) * ((3 / 4 : ℝ) * (x / α) ^ ((3 : ℝ) / 2)) =
          (9 / 16 : ℝ) * x ^ ((3 : ℝ) / 2) := by
        rw [Real.div_rpow hx.le hα.le]
        have hα_ne : α ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
        field_simp [hα_ne]; ring
      linarith
  have hDm_top : InformationTheory.fDivMax f = ⊤ := by
    have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
      hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
    refine InformationTheory.fDivMax_eq_top_of_tendsto hf_ioi hf1 ?_
    have hEq_top : (fun t : ℝ ↦ f t / t) =ᶠ[atTop]
        fun t : ℝ ↦ t ^ (1 / 2 : ℝ) - 3 / 2 + (1 / 2 : ℝ) * t⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpow : t ^ ((3 : ℝ) / 2) / t = t ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_sub ht]; norm_num
      have hpow2 : t ^ ((3 : ℝ) / 2) = t ^ (1 / 2 : ℝ) * t := by
        rw [← hpow, div_mul_cancel₀ _ ht.ne']
      dsimp only [f]; field_simp [ht.ne']; linarith
    refine Filter.Tendsto.congr' hEq_top.symm ?_
    have hp1 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hinv : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simpa [sub_eq_add_neg, add_assoc] using
      hp1.atTop_add ((tendsto_const_nhds (x := -(3 / 2 : ℝ))).add hinv)
  have hnot_G : ¬ IsDivergenceSubadditive.{0} G f := by
    intro hsub
    let q : PMF Bool := PMF.pure true
    let r : PMF Bool := boolPMF (p := (1 / 10000 : ℝ)) (by norm_num) (by norm_num)
    have hr_ne : ∀ b : Bool, r b ≠ 0 := fun b ↦ by cases b <;> simp [r, boolPMF]; norm_num
    have hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0 :=
      (by fun_prop : Continuous f).continuousWithinAt
    obtain ⟨hac, ha_val⟩ := fDiv_pure_eq f hf_cvx hf1 hf_cont0 true r hr_ne
    have hf0 : f 0 = 1 / 2 := by
      simp [f, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]; norm_num
    have hr_t_real : (r true).toReal = 1 / 10000 := by simp [r, boolPMF]
    have hfp : f (10000 : ℝ) = 985000 + 1 / 2 := by
      have hpow : (10000 : ℝ) ^ ((3 : ℝ) / 2) = 1000000 := by
        rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      dsimp only [f]; rw [hpow]; norm_num
    have ha_99 : (InformationTheory.fDiv f q.toMeasure r.toMeasure).toReal = 99 := by
      rw [ha_val, hr_t_real, hf0, show (1 / 10000 : ℝ)⁻¹ = 10000 by norm_num, hfp]; norm_num
    have hq_prod : q.prod q = PMF.pure (true, true) := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [q, PMF.prod_apply]
    have hr_prod_ne : ∀ z : Bool × Bool, (r.prod r) z ≠ 0 := by
      rintro ⟨b₁, b₂⟩
      simp only [PMF.prod_apply, ne_eq, mul_eq_zero, not_or]
      exact ⟨hr_ne b₁, hr_ne b₂⟩
    obtain ⟨_, hc_val⟩ := fDiv_pure_eq f hf_cvx hf1 hf_cont0 (true, true) (r.prod r) hr_prod_ne
    have hr2_t_real : ((r.prod r) (true, true)).toReal = 1 / 100000000 := by
      rw [PMF.prod_apply, ENNReal.toReal_mul, hr_t_real]; norm_num
    have hfp2 : f (100000000 : ℝ) = 1000000000000 - (3 / 2) * 99999999 - 1 := by
      have hpow : (100000000 : ℝ) ^ ((3 : ℝ) / 2) = 1000000000000 := by
        rw [show (100000000 : ℝ) = (10000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      dsimp only [f]; rw [hpow]; norm_num
    have hc_9999 : (InformationTheory.fDiv f (q.prod q).toMeasure (r.prod r).toMeasure).toReal =
        9999 := by
      rw [hq_prod, hc_val, hr2_t_real, hf0,
        show (1 / 100000000 : ℝ)⁻¹ = 100000000 by norm_num, hfp2]
      norm_num
    have hineq := hsub.le q r q r hac hac
    simp only [variationalGFDiv_def, ha_99, hc_9999] at hineq
    have hG99 : G 99 = 9 := by
      dsimp only [G]
      rw [show (99 : ℝ) + 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hG9999 : G 9999 = 99 := by
      dsimp only [G]
      rw [show (9999 : ℝ) + 1 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hG99, hG9999] at hineq
    linarith
  refine ⟨hu_conc, hu_mono, hu_pos, hu_int, hG_eq, hf_cvx, hf1, hf_c4, hg_mem, hDm_top, ?_,
    hnot_G⟩
  intro hsub_G
  have hG0 : G 0 = 0 := by norm_num [G]
  have hG_mono : MonotoneOn G (fDivDomain f) :=
    fun _ _ _ _ hxy ↦ sub_le_sub_right (Real.sqrt_le_sqrt (by linarith)) 1
  have hG_nn : ∀ x ∈ fDivDomain f, 0 ≤ G x := fun x hx ↦ by
    have hx0 : 0 ≤ x := (mem_fDivDomain_iff.mp hx).1
    have h1 : (1 : ℝ) ≤ Real.sqrt (x + 1) := by
      simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ x + 1)
    dsimp [G]
    linarith
  refine hnot_G ((isDivergenceSubadditive_iff G f).mpr
    ⟨(isAdmissiblePair_iff G f).mpr ⟨hf_cvx, hf1, hG0, hG_mono, hG_nn⟩, ?_⟩)
  intro α β _ _ _ _ _ _ qY rY qZ rZ hqY hqZ
  have hle := hsub_G.le qY rY qZ rZ hqY hqZ
  simp only [variationalGFDiv_def] at hle ⊢
  rwa [hG_eq (Set.mem_Ici.mpr ENNReal.toReal_nonneg),
    hG_eq (Set.mem_Ici.mpr ENNReal.toReal_nonneg),
    hG_eq (Set.mem_Ici.mpr ENNReal.toReal_nonneg)] at hle

/-- **Theorem 4 Erratum Counterexample (Part 1, range surjectivity)**: on `[0, 1)`, `u(t) = 2 - t`
is positive, decreasing, and concave, yet `G = integralInvTransform u` maps `[0, 1)` onto
`[0, log 2) ≠ [0, ∞)`, and `2 * G (3 / 4) ∉ G '' Set.Ico 0 1`. -/
theorem theorem4_counterexample_not_surjective :
    let u : ℝ → ℝ := fun t ↦ 2 - t
    ConcaveOn ℝ (Set.Ico 0 1) u ∧ AntitoneOn u (Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < u t) ∧
      integralInvTransform u '' Set.Ico 0 1 = Set.Ico 0 (Real.log 2) ∧
      2 * integralInvTransform u (3 / 4) ∉ integralInvTransform u '' Set.Ico 0 1 := by
  intro u
  have hu_conc : ConcaveOn ℝ (Set.Ico 0 1) u :=
    ⟨convex_Ico 0 1, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [u, smul_eq_mul]; nlinarith⟩
  have hu_anti : AntitoneOn u (Set.Ico 0 1) := fun _ _ _ _ hxy ↦ by dsimp [u]; linarith
  have hu_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < u t := fun t ht ↦ by dsimp [u]; linarith [ht.2]
  have hG_eval : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      integralInvTransform u x = Real.log (2 / (2 - x)) := by
    intro x hx
    rw [integralInvTransform_apply]
    have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s : ℝ ↦ -Real.log (2 - s)) (u t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      have hpos : 2 - t ≠ 0 := by linarith [ht.2, hx.2]
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 2
      refine (h1.log hpos).neg.congr_deriv ?_
      dsimp [u]; ring
    have hint : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Set.Ico 0 1) :=
        ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ by linarith [ht.2]
      refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
      rw [Set.uIcc_of_le hx.1] at ht
      exact ⟨ht.1, ht.2.trans_lt hx.2⟩
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [hi, sub_zero, Real.log_div (by norm_num) (by linarith [hx.2])]; ring
  have himg : integralInvTransform u '' Set.Ico 0 1 = Set.Ico 0 (Real.log 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hG_eval x hx]
      have h2x_pos : 0 < 2 - x := by linarith [hx.2]
      exact ⟨Real.log_nonneg ((one_le_div h2x_pos).mpr (by linarith [hx.1])),
        Real.log_lt_log (div_pos zero_lt_two h2x_pos)
          ((div_lt_iff₀ h2x_pos).mpr (by linarith [hx.2]))⟩
    · intro hy
      let x : ℝ := 2 - 2 * Real.exp (-y)
      have hx0 : 0 ≤ x := by dsimp [x]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1)]
      have hx1 : x < 1 := by
        have hexp : 1 / 2 < Real.exp (-y) := by
          rw [← Real.log_lt_iff_lt_exp (by norm_num), Real.log_div one_ne_zero two_ne_zero,
            Real.log_one, zero_sub]
          linarith [hy.2]
        dsimp [x]; linarith
      refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
      rw [hG_eval x ⟨hx0, hx1⟩]
      have heq : 2 / (2 - x) = Real.exp y := by
        dsimp [x]
        rw [show 2 - (2 - 2 * Real.exp (-y)) = 2 * Real.exp (-y) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos y).ne']
      rw [heq, Real.log_exp]
  refine ⟨hu_conc, hu_anti, hu_pos, himg, ?_⟩
  rw [himg, Set.mem_Ico, not_and_or, not_lt]
  right
  rw [hG_eval (3 / 4) (by norm_num),
    ← Real.log_rpow (by norm_num : (0 : ℝ) < 2 / (2 - 3 / 4)), Real.rpow_two]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- **Theorem 4 Erratum Counterexample (Part 2, `D_m(f) < ν` requirement)**:
for `u(t) = 1 - t^2` on `[0, 1)` (`Tendsto G (𝓝[<] 1) atTop`) and `f(x) = 2 (√x - 1)^2`,
`f` is `C^4` on `(0, ∞)` and convex on `[0, ∞)` with `f 1 = 0` and
`x^2 f''(x) ∈ TClassGammaNeg (1 / 4)`, yet `fDivMax f = 4 > 1`, and no extension `GExt` of
`integralInvTransform u` from `[0, 1)` can form an admissible pair `(GExt, f)`. -/
theorem theorem4_counterexample_domain_exceeded :
    let u : ℝ → ℝ := fun t ↦ 1 - t ^ 2
    let f : ℝ → ℝ := fun x ↦ 2 * (Real.sqrt x - 1) ^ 2
    ConcaveOn ℝ (Set.Ico 0 1) u ∧ AntitoneOn u (Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < u t) ∧
      Tendsto (integralInvTransform u) (𝓝[<] 1) atTop ∧
      ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ ContDiffOn ℝ 4 f (Set.Ioi 0) ∧
      (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg (1 / 4) ∧
      InformationTheory.fDivMax f = 4 ∧
      ∀ GExt : ℝ → ℝ, Set.EqOn GExt (integralInvTransform u) (Set.Ico 0 1) →
        ¬ IsAdmissiblePair GExt f := by
  intro u f
  have hu_conc : ConcaveOn ℝ (Set.Ico 0 1) u := by
    refine ⟨convex_Ico 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [u, smul_eq_mul]
    have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
          a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hdiff
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    nlinarith
  have hu_anti : AntitoneOn u (Set.Ico 0 1) :=
    fun _ hx _ hy _ ↦ by dsimp [u]; nlinarith [hx.1, hy.1]
  have hu_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < u t :=
    fun t ht ↦ by dsimp [u]; nlinarith [ht.1, ht.2]
  have hG_eval : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      integralInvTransform u x = (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by
    intro x hx
    rw [integralInvTransform_apply]
    have hd : ∀ t ∈ Set.uIcc 0 x,
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s))) (u t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2, hx.2]
      have hu_ne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx.2]
      have hdiv : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add 1
        have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        refine (h1.div h2 h1mt.ne').congr_deriv ?_
        field_simp [h1mt.ne']; ring
      refine ((hdiv.log (div_pos h1pt h1mt).ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      dsimp [u]
      field_simp [h1pt.ne', h1mt.ne', hu_ne]; ring
    have hint : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2)⁻¹) (Set.Ico 0 1) :=
        ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.pow 2))
          fun t ht ↦ by nlinarith [ht.1, ht.2]
      refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
      rw [Set.uIcc_of_le hx.1] at ht
      exact ⟨ht.1, ht.2.trans_lt hx.2⟩
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have htend : Tendsto (integralInvTransform u) (𝓝[<] 1) atTop := by
    have hev : integralInvTransform u =ᶠ[𝓝[<] 1]
        fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) * (1 - x)⁻¹) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      rw [hG_eval x ⟨hx.1.le, hx.2⟩]; simp only [div_eq_mul_inv]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hnum : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[<] 1) (𝓝 2) :=
      ((continuousAt_id.const_add 1).tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by norm_num)
    have hden : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuousAt_const.sub continuousAt_id).tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq (by norm_num))
        (eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx)
    have hquot : Tendsto (fun x : ℝ ↦ (1 + x) * (1 - x)⁻¹) (𝓝[<] 1) atTop :=
      hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden)
    exact (Real.tendsto_log_atTop.comp hquot).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hf_eq : Set.EqOn f (fun x : ℝ ↦ 2 * x - 4 * Real.sqrt x + 2) (Set.Ici 0) := by
    intro x hx
    dsimp [f]
    have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
    linarith [show 2 * (Real.sqrt x - 1) ^ 2 =
      2 * (Real.sqrt x) ^ 2 - 4 * Real.sqrt x + 2 by ring]
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) f := by
    have hneg_sqrt : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (-4 : ℝ) * Real.sqrt x) :=
      ((Real.strictConcaveOn_sqrt.concaveOn.neg).smul (by norm_num : (0 : ℝ) ≤ 4)).congr
        fun _ _ ↦ by simp [smul_eq_mul]
    have haff : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ 2 * x + 2) :=
      ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
    refine (haff.add hneg_sqrt).congr fun x hx ↦ ?_
    rw [hf_eq hx]; simp only [Pi.add_apply]; ring
  have hf1 : f 1 = 0 := by norm_num [f]
  have hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0) :=
    contDiffOn_const.mul (((sqrt_contDiffOn_Ioi 4).sub contDiffOn_const).pow 2)
  have hf_deriv1 : Set.EqOn (deriv f) (fun x : ℝ ↦ 2 - 2 * x ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] (fun t : ℝ ↦ 2 * t - 4 * t ^ (1 / 2 : ℝ) + 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [hf_eq (Set.mem_Ioi.mp ht).le]; dsimp only; rw [Real.sqrt_eq_rpow]
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ (1 / 2 : ℝ))
        (4 * (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
      hasDerivAt_const_mul_rpow (Set.mem_Ioi.mp hx).ne'
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - 4 * t ^ (1 / 2 : ℝ) + 2)
        (2 - 4 * (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x := by
      simpa using (h1.sub h2).add_const 2
    rw [hd.deriv, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring
  have hf_deriv2 : Set.EqOn (deriv (deriv f)) (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Set.Ioi 0) := by
    intro x hx
    have hev : deriv f =ᶠ[𝓝 x] (fun t : ℝ ↦ 2 - 2 * t ^ (-(1 / 2 : ℝ))) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hf_deriv1
    rw [hev.deriv_eq, ((hasDerivAt_const_mul_rpow (Set.mem_Ioi.mp hx).ne'
      (c := 2) (p := -(1 / 2 : ℝ))).const_sub 2).deriv,
      show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hg_eq : Set.EqOn (fun x ↦ x ^ 2 * deriv (deriv f) x) Real.sqrt (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [hf_deriv2 hx, ← Real.rpow_natCast x 2, ← Real.rpow_add (Set.mem_Ioi.mp hx),
      Real.sqrt_eq_rpow]
    norm_num
  have hg_mem : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg (1 / 4) := by
    refine mem_tClassGammaNeg_iff.mpr ⟨(sqrt_contDiffOn_Ioi 2).congr hg_eq, ?_, ?_⟩
    · intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · have hgx := hg_eq hx_pos; dsimp only at hgx; rw [hgx]; exact Real.sqrt_nonneg x
    · intro x hx α hα
      have hg_d1 : Set.EqOn (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t))
          (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
        intro t ht
        have hev : (fun s ↦ s ^ 2 * deriv (deriv f) s) =ᶠ[𝓝 t]
            (fun s : ℝ ↦ 1 * s ^ (1 / 2 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
          have hgs := hg_eq hs; dsimp only at hgs; rw [hgs, Real.sqrt_eq_rpow, one_mul]
        rw [hev.deriv_eq, (hasDerivAt_const_mul_rpow (Set.mem_Ioi.mp ht).ne'
          (c := 1) (p := 1 / 2)).deriv, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, one_mul]
      have hg_d2 : deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x =
          -(1 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
        have hev : deriv (fun t ↦ t ^ 2 * deriv (deriv f) t) =ᶠ[𝓝 x]
            (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hg_d1
        rw [hev.deriv_eq, (hasDerivAt_const_mul_rpow hx.ne' (c := 1 / 2)
          (p := -(1 / 2 : ℝ))).deriv, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      have hga := hg_eq hα; have hgxα := hg_eq (div_pos hx hα)
      dsimp only at hga hgxα
      rw [hg_d2, hga, hgxα]
      have hLHS : x ^ 2 * (-(1 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ))) = -(1 / 4 : ℝ) * Real.sqrt x := by
        rw [mul_left_comm, ← Real.rpow_natCast x 2, ← Real.rpow_add hx, Real.sqrt_eq_rpow]
        norm_num
      have hRHS : (1 / 4 : ℝ) * Real.sqrt α * Real.sqrt (x / α) = (1 / 4 : ℝ) * Real.sqrt x := by
        rw [mul_assoc, ← Real.sqrt_mul hα.le, mul_div_cancel₀ _ hα.ne']
      linarith
  have hDm_eq : InformationTheory.fDivMax f = 4 := by
    have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
      hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
    have ht0 : Tendsto f (𝓝[>] 0) (𝓝 2) :=
      (((by fun_prop : Continuous f).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by norm_num [f])
    have hL : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 2) := by
      have hEq_top : (fun t : ℝ ↦ f t / t) =ᶠ[atTop]
          fun t : ℝ ↦ 2 - 4 * t ^ (-(1 / 2 : ℝ)) + 2 * t⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hf_eq ht.le]; dsimp only; rw [Real.sqrt_eq_rpow]
        have hpow : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_sub ht]; norm_num
        have hpow2 : t ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) * t := by
          rw [← hpow, div_mul_cancel₀ _ ht.ne']
        field_simp [ht.ne']; linarith
      refine Filter.Tendsto.congr' hEq_top.symm ?_
      have hrp : Tendsto (fun t : ℝ ↦ 4 * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4
      have hinv : Tendsto (fun t : ℝ ↦ 2 * t⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
      simpa using (tendsto_const_nhds.sub hrp).add hinv
    rw [InformationTheory.fDivMax_eq_of_tendsto hf_ioi hf1 ht0 hL]; norm_num
  refine ⟨hu_conc, hu_anti, hu_pos, htend, hf_cvx, hf1, hf_c4, hg_mem, hDm_eq, ?_⟩
  intro GExt hExt hAdm
  have h1_mem : (1 : ℝ) ∈ fDivDomain f := by rw [mem_fDivDomain_iff, hDm_eq]; norm_num
  have hlarge := (Filter.tendsto_atTop.mp htend (GExt 1 + 1)).and
    (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
  obtain ⟨x, ⟨hx_ge, hx_pos⟩, hx_lt⟩ := (hlarge.and self_mem_nhdsWithin).exists
  have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨(Set.mem_Ioi.mp hx_pos).le, hx_lt⟩
  have hx_dom : x ∈ fDivDomain f := by
    rw [mem_fDivDomain_iff, hDm_eq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ⟨hx_ico.1, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [hx_ico.2])⟩
  have hle : GExt x ≤ GExt 1 := hAdm.monotoneOn hx_dom h1_mem hx_ico.2.le
  rw [hExt hx_ico] at hle
  linarith [hx_ge]

end ErrataCounterexamples

end Papers.arxiv_2610_21231
