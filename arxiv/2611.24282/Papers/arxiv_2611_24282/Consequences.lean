module

/- Source paper attribution (adapted work):
Author: Abhishek Pandey
Title: A complete classification of isometries of quasihyperbolic domains
Source: arXiv:2611.24282 (v1), https://arxiv.org/abs/2611.24282v1
Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
License: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Provided as-is without warranties (CC BY 4.0 Sec. 5); no author endorsement is implied.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2611_24282.Classification
public import Papers.arxiv_2611_24282.HigherDim

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Consequences of the Quasihyperbolic Isometry Classification

This module formalizes the geometric and rigidity consequences (`cor:consequences`, `cor:inradius`,
`cor:connectivity`, `cor:c1`, `cor:inradius-all-dimensions`, `cor:similar-domains`,
`cor:self-rigidity`, and the exceptional families remark) of
`arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`).

## Main declarations

- `Arxiv261124282.exists_similarity_image_eq_of_isQuasihyperbolicIsometry`: quasihyperbolically
  isometric proper planar domains are Euclidean similar (`cor:similar-domains`).
- `Arxiv261124282.similarity_of_inradius_lt_top`, `Arxiv261124282.similarity_of_isBounded`:
  planar finite-inradius and bounded-domain similarity rigidity (`cor:inradius`).
- `Arxiv261124282.similarity_of_inradius_lt_top_all_dim`: finite-inradius similarity rigidity in
  every dimension $\ge 2$ (`cor:inradius-all-dimensions`).
- `Arxiv261124282.isSimplyConnected_spiralDomain`,
  `Arxiv261124282.similarity_of_not_isSimplyConnected_ne_compl_singleton`: simple connectivity
  of spiral sectors and multiply-connected similarity rigidity (`cor:connectivity`).
- `Arxiv261124282.IsC1PlanarDomain`, `Arxiv261124282.IsHalfPlane`,
  `Arxiv261124282.similarity_of_isC1PlanarDomain_not_halfPlane`: similarity rigidity for
  planar $C^1$ domains other than half-planes (`cor:c1`).
- `Arxiv261124282.hasSimilarityRigidity_iff_isSelfSimilarRigid`,
  `Arxiv261124282.hasMobiusRigidity_iff_isSelfMobiusRigid`: equivalence between rigidity and
  self-rigidity (`cor:self-rigidity`).
- `Arxiv261124282.exceptionalSimilarityDomains`, `Arxiv261124282.exceptionalMobiusDomains`,
  `Arxiv261124282.isSelfSimilarRigid_iff_notMem_exceptionalSimilarityDomains`,
  `Arxiv261124282.isSelfMobiusRigid_iff_notMem_exceptionalMobiusDomains`: exact exceptional
  families characterizing failure of similarity and Möbius rigidity.

## Source correspondence

Read against `arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `\label{cor:inradius}`: `Arxiv261124282.similarity_of_inradius_lt_top`,
  `Arxiv261124282.similarity_of_isBounded`.
- `\label{cor:connectivity}`: `Arxiv261124282.isSimplyConnected_spiralDomain`,
  `Arxiv261124282.similarity_of_not_isSimplyConnected_ne_compl_singleton`.
- `\label{cor:c1}`: `Arxiv261124282.IsC1PlanarDomain`, `Arxiv261124282.IsHalfPlane`,
  `Arxiv261124282.similarity_of_isC1PlanarDomain_not_halfPlane`.
- `\label{cor:inradius-all-dimensions}`: `Arxiv261124282.similarity_of_inradius_lt_top_all_dim`.
- `\label{cor:similar-domains}`:
  `Arxiv261124282.exists_similarity_image_eq_of_isQuasihyperbolicIsometry`.
- `\label{cor:self-rigidity}`: `Arxiv261124282.hasSimilarityRigidity_iff_isSelfSimilarRigid`,
  `Arxiv261124282.hasMobiusRigidity_iff_isSelfMobiusRigid`.

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

/-! ### 1. Similarity, conjugation, and Möbius helper lemmas -/

section Helpers

private lemma isEuclideanSimilarity_star : IsEuclideanSimilarity (star : ℂ → ℂ) :=
  isEuclideanSimilarity_complex_iff.mpr ⟨1, 0, one_ne_zero, Or.inr fun z ↦ by simp⟩

private lemma IsEuclideanSimilarity.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : E → E} (h₂ : IsEuclideanSimilarity S₂) (h₁ : IsEuclideanSimilarity S₁) :
    IsEuclideanSimilarity (S₂ ∘ S₁) := by
  obtain ⟨c₁, Q₁, b₁, hc₁, hS₁⟩ := h₁
  obtain ⟨c₂, Q₂, b₂, hc₂, hS₂⟩ := h₂
  refine ⟨c₂ * c₁, Q₁.trans Q₂, b₂ + c₂ • Q₂ b₁, mul_pos hc₂ hc₁, fun x ↦ ?_⟩
  simp only [Function.comp_apply, hS₁, hS₂, map_add, map_smul, LinearIsometryEquiv.trans_apply,
    smul_add, smul_smul, add_assoc]

private lemma IsEuclideanSimilarity.exists_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → E} (hS : IsEuclideanSimilarity S) :
    ∃ T : E → E, IsEuclideanSimilarity T ∧ (∀ x, T (S x) = x) ∧ (∀ x, S (T x) = x) := by
  obtain ⟨c, Q, b, hc, hSeq⟩ := hS
  let T : E → E := fun y ↦ -(c⁻¹ • Q.symm b) + c⁻¹ • Q.symm y
  have hT : IsEuclideanSimilarity T :=
    ⟨c⁻¹, Q.symm, -(c⁻¹ • Q.symm b), inv_pos.mpr hc, fun _ ↦ rfl⟩
  refine ⟨T, hT, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [T, hSeq, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply,
      smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    abel
  · simp only [T, hSeq, map_add, map_neg, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    abel

private lemma IsEuclideanSimilarity.comp_isMobiusMapOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S g : E → E} {Ω : Set E} (hS : IsEuclideanSimilarity S)
    (hg : IsMobiusMapOn g Ω) :
    IsMobiusMapOn (S ∘ g) Ω := by
  rcases hg with ⟨T, hT, hgT⟩ | ⟨p, b, c, Q, hp, hc, hinv⟩
  · exact Or.inl ⟨S ∘ T, hS.comp hT, fun x hx ↦ by simp [hgT x hx]⟩
  · obtain ⟨c', Q', b', hc', hS'⟩ := hS
    refine Or.inr ⟨p, b' + c' • Q' b, c' * c, Q.trans Q', hp, mul_pos hc' hc, fun x hx ↦ ?_⟩
    simp only [Function.comp_apply, hinv x hx, hS', map_add, map_smul,
      LinearIsometryEquiv.trans_apply, smul_add, smul_smul, add_assoc]

private lemma isEuclideanSimilarityOn_of_similarity_or_comp_star {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hconj : g = f ∨ g = star ∘ f) (hsim : IsPlanarSimilarityCase g Ω) :
    IsEuclideanSimilarityOn f Ω := by
  obtain ⟨a, b, ha, hg⟩ := hsim
  rcases hconj with rfl | rfl
  · exact ⟨fun z ↦ a * z + b, isEuclideanSimilarity_complex_iff.mpr ⟨a, b, ha, Or.inl fun _ ↦ rfl⟩,
      hg⟩
  · refine ⟨fun z ↦ star a * star z + star b,
      isEuclideanSimilarity_complex_iff.mpr
        ⟨star a, star b, star_ne_zero.mpr ha, Or.inr fun _ ↦ rfl⟩,
      fun z hz ↦ ?_⟩
    have hgz := congrArg star (hg z hz)
    simp only [star_add, star_mul] at hgz
    change f z = star a * star z + star b
    simpa [mul_comm] using hgz

private lemma isEuclideanSimilarityOn_comp_star_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsEuclideanSimilarityOn (star ∘ f) Ω ↔ IsEuclideanSimilarityOn f Ω := by
  constructor
  · rintro ⟨S, hS, hfg⟩
    refine ⟨star ∘ S, isEuclideanSimilarity_star.comp hS, fun z hz ↦ ?_⟩
    simpa using congrArg star (hfg z hz)
  · rintro ⟨S, hS, hfg⟩
    exact ⟨star ∘ S, isEuclideanSimilarity_star.comp hS, fun z hz ↦ by simp [hfg z hz]⟩

/-- Postcomposing a planar map with complex conjugation preserves `IsMobiusMapOn`. -/
lemma isMobiusMapOn_comp_star_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsMobiusMapOn (star ∘ f) Ω ↔ IsMobiusMapOn f Ω := by
  have hfwd : ∀ (h : ℂ → ℂ), IsMobiusMapOn h Ω → IsMobiusMapOn (star ∘ h) Ω := by
    intro h hh
    rw [isMobiusMapOn_complex_iff] at hh ⊢
    rcases hh with ⟨a, b, c, d, hdet, hhol⟩ | ⟨a, b, c, d, hdet, hanti⟩
    · refine Or.inr ⟨star a, star b, star c, star d, ?_, fun z hz ↦ ?_⟩
      · have heq : star a * star d - star b * star c = star (a * d - b * c) := by
          simp only [star_sub, star_mul]; ring
        exact heq ▸ star_ne_zero.mpr hdet
      · have hcd : star c * star z + star d = star (c * z + d) := by
          simp only [star_add, star_mul]; ring
        refine ⟨hcd ▸ star_ne_zero.mpr (hhol z hz).1, ?_⟩
        simp only [Function.comp_apply, (hhol z hz).2, map_div₀, map_add, map_mul,
          Complex.star_def]
    · refine Or.inl ⟨star a, star b, star c, star d, ?_, fun z hz ↦ ?_⟩
      · have heq : star a * star d - star b * star c = star (a * d - b * c) := by
          simp only [star_sub, star_mul]; ring
        exact heq ▸ star_ne_zero.mpr hdet
      · have hcd : star c * z + star d = star (c * star z + d) := by
          simp only [star_add, star_mul, star_star]; ring
        refine ⟨hcd ▸ star_ne_zero.mpr (hanti z hz).1, ?_⟩
        simp only [Function.comp_apply, (hanti z hz).2, map_div₀, map_add, map_mul,
          Complex.star_def, starRingEnd_self_apply]
  refine ⟨fun h ↦ ?_, hfwd f⟩
  have h2 := hfwd (star ∘ f) h
  have hcomp : star ∘ (star ∘ f) = f := by ext z; simp
  rwa [hcomp] at h2

private lemma not_eqOn_conj_affine_of_deriv_ne_zero {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {g : ℂ → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hd : DifferentiableAt ℂ g z₀) (hdne : deriv g z₀ ≠ 0)
    {a b : ℂ} : ¬ Ω.EqOn g (fun z ↦ a * star z + b) := by
  intro heq
  have hev : g =ᶠ[𝓝 z₀] fun z ↦ a * star z + b := by
    filter_upwards [hΩo.mem_nhds hz₀] with z hz; exact heq hz
  let h : ℂ → ℂ := fun w ↦ a * w + b
  have hh_diff : DifferentiableAt ℂ h (star z₀) :=
    (differentiableAt_id.const_mul a).add_const b
  have hconj : (star : ℂ → ℂ) = Complex.conjCLE := by
    ext w; exact (Complex.conjCLE_apply w).symm
  have hfd_g : fderiv ℝ g z₀ = (fderiv ℝ h (star z₀)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [hev.fderiv_eq]
    exact ((hh_diff.restrictScalars ℝ).hasFDerivAt.comp z₀
      (by rw [hconj]; exact Complex.conjCLE.hasFDerivAt)).fderiv
  have hCR_g : fderiv ℝ g z₀ Complex.I = Complex.I * fderiv ℝ g z₀ 1 := by
    simpa [smul_eq_mul] using
      (_root_.differentiableAt_complex_iff_differentiableAt_real.mp hd).2
  have hCR_h : fderiv ℝ h (star z₀) Complex.I = Complex.I * fderiv ℝ h (star z₀) 1 := by
    simpa [smul_eq_mul] using
      (_root_.differentiableAt_complex_iff_differentiableAt_real.mp hh_diff).2
  have hantiCR_g : fderiv ℝ g z₀ Complex.I = -Complex.I * fderiv ℝ g z₀ 1 := by
    rw [hfd_g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I,
      map_one, map_neg, hCR_h]
    ring
  have hfd1_zero : fderiv ℝ g z₀ 1 = 0 := by
    rw [hCR_g] at hantiCR_g
    have h2I : (2 : ℂ) * Complex.I * fderiv ℝ g z₀ 1 = 0 :=
      calc (2 : ℂ) * Complex.I * fderiv ℝ g z₀ 1
          = Complex.I * fderiv ℝ g z₀ 1 - (-Complex.I * fderiv ℝ g z₀ 1) := by ring
        _ = 0 := sub_eq_zero.mpr hantiCR_g
    exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hcr := _root_.differentiableAt_complex_iff_differentiableAt_real.mp hd
  exact hdne ((_root_.complexOfReal_deriv hcr.1 hcr.2).trans hfd1_zero)

private lemma isOpen_vadd_spiralDomain (p : ℂ) (σ θ α : ℝ) :
    IsOpen ((p + ·) '' spiralDomain σ θ α) := by
  have heq : (p + ·) '' spiralDomain σ θ α = (fun z ↦ z - p) ⁻¹' spiralDomain σ θ α := by
    ext z
    exact ⟨fun ⟨u, hu, h⟩ ↦ by simpa [← h] using hu,
      fun hz ↦ ⟨z - p, hz, add_sub_cancel p z⟩⟩
  rw [heq]
  exact (isOpen_spiralDomain σ θ α).preimage (continuous_id.sub continuous_const)

private lemma frontier_compl_singleton (p : ℂ) : p ∈ frontier ({p}ᶜ : Set ℂ) := by
  refine ⟨?_, by rw [(isClosed_singleton.isOpen_compl).interior_eq]; simp⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨p + ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
  · simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have h0 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    linarith [Complex.ofReal_eq_zero.mp h0]
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith

private lemma zero_mem_frontier_spiralDomain {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    (0 : ℂ) ∈ frontier (spiralDomain σ θ α) := by
  rw [frontier_spiralDomain hα hα2]
  exact Or.inl (Or.inl rfl)

private lemma add_mem_frontier_vadd_spiralDomain (p : ℂ) {σ θ α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) :
    p ∈ frontier ((p + ·) '' spiralDomain σ θ α) := by
  change p ∈ frontier (Homeomorph.addLeft p '' spiralDomain σ θ α)
  rw [← (Homeomorph.addLeft p).image_frontier]
  exact ⟨0, zero_mem_frontier_spiralDomain hα hα2, by simp⟩

private lemma spiralSector_self_isQuasihyperbolicIsometry (p : ℂ) {σ θ α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) :
    IsQuasihyperbolicIsometry ((p + ·) '' spiralDomain σ θ α) ((p + ·) '' spiralDomain σ θ α)
      (fun z ↦ p + star (spiralPower σ θ α (z - p))) := by
  let Ω₀ : Set ℂ := (p + ·) '' spiralDomain σ θ α
  have hdom : (fun x ↦ -p + x) ⁻¹' spiralDomain σ θ α = Ω₀ := by
    ext z; simp only [Ω₀, mem_preimage, mem_image]
    exact ⟨fun hz ↦ ⟨-p + z, hz, by ring⟩, fun ⟨u, hu, h⟩ ↦ by simpa [← h] using hu⟩
  have hbase : IsQuasihyperbolicIsometry Ω₀ (domainConj (spiralDomain σ θ α))
      (fun z ↦ spiralPower σ θ α (z - p)) := by
    simpa [hdom] using
      isQuasihyperbolicIsometry_spiralPower one_ne_zero 0 p hα hα2 (σ := σ) (θ := θ)
  have hS_img : (fun a ↦ (starRingEnd ℂ) a + p) '' domainConj (spiralDomain σ θ α) = Ω₀ := by
    ext z; simp only [Ω₀, mem_image, mem_domainConj]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨star w, hw, by rw [← h, Complex.star_def]; ring⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨star u, by simpa using hu, by simp [← h]; ring⟩⟩
  have hS_iso : IsQuasihyperbolicIsometry (domainConj (spiralDomain σ θ α)) Ω₀
      (fun w ↦ (starRingEnd ℂ) w + p) := by
    simpa [hS_img] using isQuasihyperbolicIsometry_conj_affine_complex one_ne_zero
      (domainConj (spiralDomain σ θ α)) (b := p)
  exact (hS_iso.comp hbase).congr fun z _ ↦ by simp [add_comm]

end Helpers

/-! ### 2. Similar domains (`cor:similar-domains`) and finite-inradius rigidity (`cor:inradius`) -/

section SimilarDomainsAndInradius

/-- **Similarity of quasihyperbolically isometric domains (`cor:similar-domains`)**:
if $\Omega, \Omega' \subsetneq \mathbb{C}$ are proper planar domains and
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ is a surjective quasihyperbolic isometry,
then there exists a (possibly orientation-reversing) Euclidean similarity $S : \mathbb{C} \to
\mathbb{C}$ with $S(\Omega) = \Omega'$. -/
theorem exists_similarity_image_eq_of_isQuasihyperbolicIsometry {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f) :
    ∃ S : ℂ → ℂ, IsEuclideanSimilarity S ∧ S '' Ω = Ω' := by
  obtain ⟨g, hconj, -, hcase⟩ :=
    planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
  have hg_sim : ∃ S₁ : ℂ → ℂ, IsEuclideanSimilarity S₁ ∧ S₁ '' Ω = g '' Ω := by
    rcases hcase with ⟨⟨a, b, ha, hsim⟩, -, -⟩ | ⟨-, ⟨p, -, A, B, hA, hdom, hrec⟩, -⟩ |
        ⟨-, -, ⟨p, -, A, B, σ, θ, α, hA, _, hα, hα2, rfl, hsp⟩⟩
    · refine ⟨fun z ↦ a * z + b,
        isEuclideanSimilarity_complex_iff.mpr ⟨a, b, ha, Or.inl fun _ ↦ rfl⟩, ?_⟩
      exact (Set.EqOn.image_eq hsim).symm
    · rcases hdom with rfl | ⟨θ, α, hα, hα2, rfl⟩
      · have hbase := isQuasihyperbolicIsometry_inv_compl_singleton hA B p
        have himg_g : g '' ({p}ᶜ : Set ℂ) = ({B}ᶜ : Set ℂ) := by
          rw [Set.EqOn.image_eq hrec, hbase.1.image_eq]
        refine ⟨fun z ↦ z + (B - p),
          isEuclideanSimilarity_complex_iff.mpr ⟨1, B - p, one_ne_zero, Or.inl fun z ↦ by ring⟩,
          ?_⟩
        rw [himg_g]
        ext w
        simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun ⟨z, hz, h⟩ hw ↦ hz (by linear_combination h + hw),
          fun hw ↦ ⟨w - (B - p), fun h ↦ hw (by linear_combination h), by ring⟩⟩
      · have hbase := isQuasihyperbolicIsometry_reciprocal_sector hA B p hα hα2 (θ := θ)
        refine ⟨fun z ↦ A * star z + (B - A * star p),
          isEuclideanSimilarity_complex_iff.mpr ⟨A, B - A * star p, hA, Or.inr fun _ ↦ rfl⟩,
          ?_⟩
        rw [Set.EqOn.image_eq hrec, hbase.1.image_eq]
        ext w; simp only [mem_image, mem_domainConj]
        exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨star u, by simpa using hu,
          by simp [star_add]; ring⟩,
          by rintro ⟨v, hv, rfl⟩; exact ⟨p + star v, ⟨star v, hv, rfl⟩, by simp [star_add]; ring⟩⟩
    · have hbase := isQuasihyperbolicIsometry_spiralPower hA B p hα hα2 (σ := σ) (θ := θ)
      refine ⟨fun z ↦ A * star z + (B - A * star p),
        isEuclideanSimilarity_complex_iff.mpr ⟨A, B - A * star p, hA, Or.inr fun _ ↦ rfl⟩, ?_⟩
      rw [Set.EqOn.image_eq hsp, hbase.1.image_eq]
      ext w; simp only [mem_image, mem_domainConj]
      exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨star u, by simpa using hu,
        by simp [star_add]; ring⟩,
        by rintro ⟨v, hv, rfl⟩; exact ⟨p + star v, ⟨star v, hv, rfl⟩, by simp [star_add]; ring⟩⟩
  obtain ⟨S₁, hS₁, hS₁_eq⟩ := hg_sim
  rcases hconj with rfl | rfl
  · exact ⟨S₁, hS₁, hS₁_eq.trans hiso.1.image_eq⟩
  · refine ⟨star ∘ S₁, isEuclideanSimilarity_star.comp hS₁, ?_⟩
    calc (star ∘ S₁) '' Ω = star '' (S₁ '' Ω) := Set.image_comp star S₁ Ω
      _ = star '' ((star ∘ f) '' Ω) := by rw [hS₁_eq]
      _ = (star ∘ (star ∘ f)) '' Ω := (Set.image_comp star (star ∘ f) Ω).symm
      _ = f '' Ω := by
          have hcomp : star ∘ (star ∘ f) = f := by ext z; simp
          rw [hcomp]
      _ = Ω' := hiso.1.image_eq

private lemma inradius_image_eq_top_of_isEuclideanSimilarity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → E} (hS : IsEuclideanSimilarity S) {Ω : Set E}
    (hΩ : Metric.inradius Ω = ⊤) :
    Metric.inradius (S '' Ω) = ⊤ := by
  obtain ⟨c, Q, b, hc, hSeq⟩ := hS
  have himg : S '' Ω = (b + ·) '' (c • (Q '' Ω)) := by
    ext z
    simp only [mem_image, Set.mem_smul_set, hSeq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c • Q x, ⟨Q x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, Metric.inradius_add_left, Metric.inradius_smul₀ hc.ne', Metric.inradius_linearIsometry,
    abs_of_pos hc, hΩ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

/-- Every punctured plane $\mathbb{C} \setminus \{p\}$ has infinite inradius. -/
theorem inradius_compl_singleton (p : ℂ) : Metric.inradius ({p}ᶜ : Set ℂ) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
  let r : ℝ := M.toReal + 1
  have hr : 0 < r := by linarith [ENNReal.toReal_nonneg (a := M)]
  have hmem : p + (r : ℂ) ∈ ({p}ᶜ : Set ℂ) := by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have h0 : (r : ℂ) = 0 := by linear_combination h
    exact hr.ne' (Complex.ofReal_eq_zero.mp h0)
  have hbd : Metric.boundaryDist ({p}ᶜ : Set ℂ) (p + (r : ℂ)) = r := by
    rw [Metric.boundaryDist_compl_singleton, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hle : ENNReal.ofReal r ≤ Metric.inradius ({p}ᶜ : Set ℂ) := by
    rw [← hbd]
    exact Metric.boundaryDist_le_inradius hmem
  have hM_lt : M < ENNReal.ofReal r := by
    nth_rw 1 [← ENNReal.ofReal_toReal hM.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
  exact hM_lt.le.trans hle

private lemma spiralFlow_zero_image_spiralDomain (σ θ α t : ℝ) :
    spiralFlow 0 σ t '' spiralDomain σ θ α = spiralDomain σ θ α := by
  let a : ℂ := Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ))
  have hstrip : (fun w ↦ (1 + Complex.I * (σ : ℂ)) * (t : ℂ) + w) '' spiralStrip σ θ α =
      spiralStrip σ θ α := by
    ext w; simp only [mem_image, mem_spiralStrip]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [add_im, mul_im, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_self, add_zero, one_im, one_mul, zero_add, sub_zero] at hu ⊢
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · intro hw
      refine ⟨w - (1 + Complex.I * (σ : ℂ)) * (t : ℂ), ?_, add_sub_cancel _ _⟩
      simp only [sub_im, mul_im, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_self, add_zero, add_im, one_im, one_mul, zero_add, sub_re,
        sub_zero] at hw ⊢
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hflow_eq : spiralFlow 0 σ t = fun z ↦ a * z := by ext z; simp [spiralFlow_def, a]
  rw [hflow_eq]
  calc (fun z ↦ a * z) '' (Complex.exp '' spiralStrip σ θ α)
      = (fun w ↦ Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ) + w)) '' spiralStrip σ θ α := by
        rw [Set.image_image]
        exact Set.image_congr fun w _ ↦ by dsimp only [a]; rw [← Complex.exp_add]
    _ = Complex.exp '' ((fun w ↦ (1 + Complex.I * (σ : ℂ)) * (t : ℂ) + w) '' spiralStrip σ θ α) :=
        (Set.image_image _ _ _).symm
    _ = spiralDomain σ θ α := by rw [hstrip, spiralDomain_def]

/-- Every spiral sector $D_{\sigma,\theta,\alpha}$ with $\alpha > 0$ has infinite inradius. -/
theorem inradius_spiralDomain {σ θ α : ℝ} (hα : 0 < α) :
    Metric.inradius (spiralDomain σ θ α) = ⊤ := by
  obtain ⟨z₀, hz₀⟩ := (isConnected_spiralDomain hα (σ := σ) (θ := θ)).nonempty
  have hδ₀ : 0 < Metric.boundaryDist (spiralDomain σ θ α) z₀ :=
    Metric.boundaryDist_pos_of_isOpen (isOpen_spiralDomain σ θ α)
      (spiralDomain_compl_nonempty σ θ α) hz₀
  have hbd : ∀ t : ℝ, Metric.boundaryDist (spiralDomain σ θ α) (spiralFlow 0 σ t z₀) =
      Real.exp t * Metric.boundaryDist (spiralDomain σ θ α) z₀ := fun t ↦ by
    let b : ℂ := Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ))
    have hb_norm : ‖b‖ = Real.exp t := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hb_pos : 0 < ‖b‖ := hb_norm ▸ Real.exp_pos t
    let u : Circle := ⟨b / ‖b‖, by simp [Submonoid.unitSphere, hb_pos.ne']⟩
    have hmul_eq : ∀ z : ℂ, b * z = ‖b‖ • rotation u z := fun z ↦ by
      rw [rotation_apply, Complex.real_smul]
      change b * z = (‖b‖ : ℂ) * ((b / ‖b‖) * z); field_simp [hb_pos.ne']
    have himg : spiralDomain σ θ α = ‖b‖ • (rotation u '' spiralDomain σ θ α) := by
      calc spiralDomain σ θ α
          = spiralFlow 0 σ t '' spiralDomain σ θ α :=
            (spiralFlow_zero_image_spiralDomain σ θ α t).symm
        _ = (fun z ↦ ‖b‖ • rotation u z) '' spiralDomain σ θ α :=
            Set.image_congr fun z _ ↦ by simpa [spiralFlow_def, b] using hmul_eq z
        _ = ‖b‖ • (rotation u '' spiralDomain σ θ α) := by rw [← image_smul, Set.image_image]
    have hflow_z₀ : spiralFlow 0 σ t z₀ = ‖b‖ • rotation u z₀ := by
      simpa [spiralFlow_def, b] using hmul_eq z₀
    calc Metric.boundaryDist (spiralDomain σ θ α) (spiralFlow 0 σ t z₀)
        = Metric.boundaryDist (‖b‖ • (rotation u '' spiralDomain σ θ α))
            (‖b‖ • rotation u z₀) := by rw [← himg, hflow_z₀]
      _ = |‖b‖| * Metric.boundaryDist (rotation u '' spiralDomain σ θ α) (rotation u z₀) :=
          Metric.boundaryDist_smul₀ hb_pos.ne' _ _
      _ = Real.exp t * Metric.boundaryDist (spiralDomain σ θ α) z₀ := by
          rw [abs_of_pos hb_pos, hb_norm, Metric.boundaryDist_linearIsometry]
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
  let r : ℝ := (M.toReal + 1) / Metric.boundaryDist (spiralDomain σ θ α) z₀
  have hr : 0 < r := div_pos (by linarith [ENNReal.toReal_nonneg (a := M)]) hδ₀
  have hmem : spiralFlow 0 σ (Real.log r) z₀ ∈ spiralDomain σ θ α := by
    rw [← spiralFlow_zero_image_spiralDomain σ θ α (Real.log r)]; exact ⟨z₀, hz₀, rfl⟩
  have hle : ENNReal.ofReal (M.toReal + 1) ≤ Metric.inradius (spiralDomain σ θ α) := by
    have h1 := Metric.boundaryDist_le_inradius hmem
    rw [hbd (Real.log r), Real.exp_log hr] at h1
    simpa [r, div_mul_cancel₀ _ hδ₀.ne'] using h1
  have hM_lt : M < ENNReal.ofReal (M.toReal + 1) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hM.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := M)])).mpr
      (by linarith)
  exact hM_lt.le.trans hle

/-- Every shifted spiral sector $p + D_{\sigma,\theta,\alpha}$ ($\alpha > 0$) has infinite
inradius. -/
theorem inradius_vadd_spiralDomain (p : ℂ) {σ θ α : ℝ} (hα : 0 < α) :
    Metric.inradius ((p + ·) '' spiralDomain σ θ α) = ⊤ := by
  rw [Metric.inradius_add_left, inradius_spiralDomain hα]

/-- **Planar finite-inradius rigidity (`cor:inradius`)**: if $\Omega, \Omega' \subsetneq
\mathbb{C}$ are proper domains with $\min(R_\Omega, R_{\Omega'}) < \infty$, then every
surjective quasihyperbolic isometry $f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ is the
restriction of a Euclidean similarity. -/
theorem similarity_of_inradius_lt_top {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f)
    (hfin : min (Metric.inradius Ω) (Metric.inradius Ω') < ⊤) :
    IsEuclideanSimilarityOn f Ω := by
  obtain ⟨g, hconj, -, hcase⟩ :=
    planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
  have hbot : ∀ (hRΩ : Metric.inradius Ω = ⊤), False := fun hRΩ ↦ by
    obtain ⟨S, hS, hS_eq⟩ :=
      exists_similarity_image_eq_of_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
    have hRΩ' : Metric.inradius Ω' = ⊤ :=
      hS_eq ▸ inradius_image_eq_top_of_isEuclideanSimilarity hS hRΩ
    rw [hRΩ, hRΩ', min_self] at hfin
    exact lt_irrefl ⊤ hfin
  rcases hcase with ⟨hsim, -, -⟩ | ⟨-, ⟨p, -, _, _, _, hdom, -⟩, -⟩ |
      ⟨-, -, ⟨p, -, _, _, σ, θ, α, _, _, hα, _, rfl, -⟩⟩
  · exact isEuclideanSimilarityOn_of_similarity_or_comp_star hconj hsim
  · exfalso
    apply hbot
    rcases hdom with rfl | ⟨θ, α, hα, _, rfl⟩
    · exact inradius_compl_singleton p
    · exact inradius_vadd_spiralDomain p hα
  · exact absurd (inradius_vadd_spiralDomain p hα) hbot

/-- **Bounded-domain rigidity (`cor:inradius`)**: if at least one of the proper planar domains
$\Omega, \Omega' \subsetneq \mathbb{C}$ is bounded, then every surjective quasihyperbolic
isometry $f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ is the restriction of a Euclidean
similarity. -/
theorem similarity_of_isBounded {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f)
    (hb : Bornology.IsBounded Ω ∨ Bornology.IsBounded Ω') :
    IsEuclideanSimilarityOn f Ω := by
  refine similarity_of_inradius_lt_top hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso ?_
  rcases hb with hbΩ | hbΩ'
  · exact lt_of_le_of_lt (min_le_left _ _) (Metric.inradius_lt_top_of_isBounded hΩne hbΩ)
  · exact lt_of_le_of_lt (min_le_right _ _) (Metric.inradius_lt_top_of_isBounded hΩ'ne hbΩ')

/-- **Finite-inradius similarity rigidity in all dimensions $\ge 2$
(`cor:inradius-all-dimensions`)**: let $E$ be a finite-dimensional real inner product space with
$\dim_{\mathbb{R}} E \ge 2$, and let $\Omega, \Omega' \subsetneq E$ be proper domains with
$\min(R_\Omega, R_{\Omega'}) < \infty$. Then every surjective quasihyperbolic isometry
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ is the restriction of a Euclidean similarity. -/
theorem similarity_of_inradius_lt_top_all_dim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hiso : IsQuasihyperbolicIsometry Ω Ω' f)
    (hfin : min (Metric.inradius Ω) (Metric.inradius Ω') < ⊤) :
    IsEuclideanSimilarityOn f Ω := by
  by_cases hdim3 : 3 ≤ Module.finrank ℝ E
  · obtain ⟨c, Q, b, hc, hf_eq⟩ := higher_dim_similarity_of_inradius_lt_top hdim3 hΩo hΩc hΩne
      hΩ'o hΩ'c hΩ'ne hiso.1.mapsTo hiso.1.surjOn hiso.2 hfin
    exact ⟨fun x ↦ b + c • Q x, ⟨c, Q, b, hc, fun _ ↦ rfl⟩, hf_eq⟩
  · have hdim2 : Module.finrank ℝ E = 2 := by omega
    let L : ℂ ≃ₗᵢ[ℝ] E :=
      Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim2))
    let U : Set ℂ := L.symm '' Ω
    let U' : Set ℂ := L.symm '' Ω'
    let f' : ℂ → ℂ := L.symm ∘ f ∘ L
    have hU_eq : U = L ⁻¹' Ω := by
      ext z; exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx, fun hz ↦ ⟨L z, hz, by simp⟩⟩
    have hU'_eq : U' = L ⁻¹' Ω' := by
      ext z; exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx, fun hz ↦ ⟨L z, hz, by simp⟩⟩
    have hf'_bij : Set.BijOn f' U U' := by
      refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
      · rw [hU_eq] at hz
        rw [hU'_eq, mem_preimage]
        simpa [f'] using hiso.1.mapsTo hz
      · rw [hU_eq] at hz₁ hz₂
        exact L.injective (hiso.1.injOn hz₁ hz₂ (L.symm.injective heq))
      · rw [hU'_eq] at hw
        obtain ⟨x, hx, hfx⟩ := hiso.1.surjOn hw
        exact ⟨L.symm x, by simpa [hU_eq] using hx, by simp [f', hfx]⟩
    have hf'_iso : IsQuasihyperbolicIsometry U U' f' := by
      refine ⟨hf'_bij, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      rw [hU_eq, mem_preimage] at hz₁ hz₂
      calc Metric.quasihyperbolicDist U' (f' z₁) (f' z₂)
          = Metric.quasihyperbolicDist Ω' (f (L z₁)) (f (L z₂)) :=
            Metric.quasihyperbolicDist_linearIsometry L.symm Ω' _ _
        _ = Metric.quasihyperbolicDist Ω (L z₁) (L z₂) := hiso.2 _ hz₁ _ hz₂
        _ = Metric.quasihyperbolicDist U z₁ z₂ :=
            (Metric.quasihyperbolicDist_linearIsometry L.symm Ω _ _).symm.trans (by simp [U])
    have hUo : IsOpen U := by rw [hU_eq]; exact hΩo.preimage L.continuous
    have hU'o : IsOpen U' := by rw [hU'_eq]; exact hΩ'o.preimage L.continuous
    obtain ⟨S, ⟨c, Q, b, hc, hSeq⟩, hf'S⟩ := similarity_of_inradius_lt_top
      hUo (hΩc.image L.symm L.symm.continuous.continuousOn)
      (by obtain ⟨w, hw⟩ := hΩne; exact ⟨L.symm w, by simpa [hU_eq] using hw⟩)
      hU'o (hΩ'c.image L.symm L.symm.continuous.continuousOn)
      (by obtain ⟨w, hw⟩ := hΩ'ne; exact ⟨L.symm w, by simpa [hU'_eq] using hw⟩) hf'_iso
      (by simpa [U, U', Metric.inradius_linearIsometry] using hfin)
    refine ⟨L ∘ S ∘ L.symm, ⟨c, L.symm.trans (Q.trans L), L b, hc, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
    · simp only [Function.comp_apply, hSeq, map_add, map_smul, LinearIsometryEquiv.trans_apply]
    · simpa [f'] using congrArg L (hf'S (L.symm x) (by simpa [hU_eq] using hx))

end SimilarDomainsAndInradius

/-! ### 3. Connectivity consequence (`cor:connectivity`) -/

section Connectivity

/-- Every spiral sector $D_{\sigma,\theta,\alpha}$ with $0 < \alpha \le 2\pi$ is simply
connected. -/
theorem isSimplyConnected_spiralDomain {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    IsSimplyConnected (spiralDomain σ θ α) := by
  have hsc_strip : IsSimplyConnected (spiralStrip σ θ α) :=
    Convex.isSimplyConnected (convex_spiralStrip σ θ α) (nonempty_spiralStrip hα)
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    (isOpen_spiralStrip σ θ α) hsc_strip Complex.differentiable_exp.differentiableOn
    (injOn_exp_spiralStrip hα hα2)

/-- Every shifted spiral sector $p + D_{\sigma,\theta,\alpha}$ with $0 < \alpha \le 2\pi$ is
simply connected. -/
theorem isSimplyConnected_vadd_spiralDomain (p : ℂ) {σ θ α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) :
    IsSimplyConnected ((p + ·) '' spiralDomain σ θ α) :=
  (Homeomorph.addLeft p).isSimplyConnected_image.mpr (isSimplyConnected_spiralDomain hα hα2)

/-- **Multiply-connected similarity rigidity (`cor:connectivity`)**: if $\Omega \subsetneq
\mathbb{C}$ is a multiply connected domain other than a punctured plane $\mathbb{C} \setminus
\{p\}$, then every surjective quasihyperbolic isometry $f : (\Omega, k_\Omega) \to
(\Omega', k_{\Omega'})$ is the restriction of a Euclidean similarity. -/
theorem similarity_of_not_isSimplyConnected_ne_compl_singleton {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    (hnot_sc : ¬ IsSimplyConnected Ω) (hne_compl : ∀ p : ℂ, Ω ≠ ({p}ᶜ : Set ℂ))
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f) :
    IsEuclideanSimilarityOn f Ω := by
  obtain ⟨g, hconj, -, hcase⟩ :=
    planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
  rcases hcase with ⟨hsim, -, -⟩ | ⟨-, ⟨p, -, _, _, _, hdom, -⟩, -⟩ |
      ⟨-, -, ⟨p, -, _, _, σ, θ, α, _, _, hα, hα2, rfl, -⟩⟩
  · exact isEuclideanSimilarityOn_of_similarity_or_comp_star hconj hsim
  · exfalso
    rcases hdom with rfl | ⟨θ, α, hα, hα2, rfl⟩
    · exact hne_compl p rfl
    · exact hnot_sc (isSimplyConnected_vadd_spiralDomain p hα hα2)
  · exact absurd (isSimplyConnected_vadd_spiralDomain p hα hα2) hnot_sc

end Connectivity

/-! ### 4. Planar $C^1$ domains and half-planes (`cor:c1`) -/

section C1Domains

/-- A planar set $\Omega \subseteq \mathbb{C}$ is a **$C^1$ domain** if its boundary
$\partial \Omega$ is locally the graph of a $C^1$ function after a Euclidean change of
coordinates (`cor:c1`). -/
def IsC1PlanarDomain (Ω : Set ℂ) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (Q : ℂ ≃ₗᵢ[ℝ] ℂ) (r h : ℝ) (φ : ℝ → ℝ),
    0 < r ∧ 0 < h ∧ ContDiffOn ℝ 1 φ (Ioo (-r) r) ∧ φ 0 = 0 ∧
    (∀ x ∈ Ioo (-r) r, |φ x| < h) ∧
    ∀ z : ℂ, (Q (z - p)).re ∈ Ioo (-r) r → (Q (z - p)).im ∈ Ioo (-h) h →
      (z ∈ Ω ↔ φ (Q (z - p)).re < (Q (z - p)).im)

/-- Definitional unfolding of `IsC1PlanarDomain`. -/
lemma isC1PlanarDomain_def (Ω : Set ℂ) :
    IsC1PlanarDomain Ω ↔
      ∀ p ∈ frontier Ω, ∃ (Q : ℂ ≃ₗᵢ[ℝ] ℂ) (r h : ℝ) (φ : ℝ → ℝ),
        0 < r ∧ 0 < h ∧ ContDiffOn ℝ 1 φ (Ioo (-r) r) ∧ φ 0 = 0 ∧
        (∀ x ∈ Ioo (-r) r, |φ x| < h) ∧
        ∀ z : ℂ, (Q (z - p)).re ∈ Ioo (-r) r → (Q (z - p)).im ∈ Ioo (-h) h →
          (z ∈ Ω ↔ φ (Q (z - p)).re < (Q (z - p)).im) :=
  Iff.rfl

/-- An open half-plane in $\mathbb{C}$: $\Omega = \{z \in \mathbb{C} : c < \langle v, z \rangle\}$
for some $v \in \mathbb{C} \setminus \{0\}$ and $c \in \mathbb{R}$. -/
def IsHalfPlane (Ω : Set ℂ) : Prop :=
  ∃ (v : ℂ) (c : ℝ), v ≠ 0 ∧ Ω = {z : ℂ | c < ⟪v, z⟫}

/-- Definitional unfolding of `IsHalfPlane`. -/
lemma isHalfPlane_def (Ω : Set ℂ) :
    IsHalfPlane Ω ↔ ∃ (v : ℂ) (c : ℝ), v ≠ 0 ∧ Ω = {z : ℂ | c < ⟪v, z⟫} :=
  Iff.rfl

/-- Equivalence of `IsHalfPlane` with `{z : ℂ | c < (a * z).re}` ($a \neq 0$). -/
theorem isHalfPlane_iff_re_mul (Ω : Set ℂ) :
    IsHalfPlane Ω ↔ ∃ (a : ℂ) (c : ℝ), a ≠ 0 ∧ Ω = {z : ℂ | c < (a * z).re} := by
  constructor
  · rintro ⟨v, c, hv, rfl⟩
    refine ⟨star v, c, star_ne_zero.mpr hv, ?_⟩
    ext z
    simp [Complex.inner, Complex.mul_re, mul_comm]
  · rintro ⟨a, c, ha, rfl⟩
    refine ⟨star a, c, star_ne_zero.mpr ha, ?_⟩
    ext z
    simp [Complex.inner, Complex.mul_re, mul_comm]

/-- Every open half-plane is a $C^1$ planar domain. -/
theorem isC1PlanarDomain_halfPlane {Ω : Set ℂ} (hΩ : IsHalfPlane Ω) : IsC1PlanarDomain Ω := by
  obtain ⟨v, c, hv, rfl⟩ := hΩ
  have hcont : Continuous (fun z : ℂ ↦ ⟪v, z⟫) := Continuous.inner continuous_const continuous_id
  have hopen : IsOpen {z : ℂ | c < ⟪v, z⟫} := isOpen_lt continuous_const hcont
  intro p hp
  have hp_cl : c ≤ ⟪v, p⟫ := by
    have hp1 := Metric.mem_closure_iff.mp hp.1
    by_contra! hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ((c - ⟪v, p⟫) / 2)
      (by linarith)
    obtain ⟨z, hz_mem, hz_dist⟩ := hp1 δ hδ
    have hz_in : |⟪v, z⟫ - ⟪v, p⟫| < (c - ⟪v, p⟫) / 2 := by
      simpa [Real.dist_eq] using hball (by simpa [dist_comm] using hz_dist)
    have : ⟪v, z⟫ < c := by linarith [(abs_lt.mp hz_in).2]
    exact this.not_ge hz_mem.le
  have hp_not : ¬ c < ⟪v, p⟫ := by
    have hnot := hp.2
    rwa [hopen.interior_eq] at hnot
  have hpc : ⟪v, p⟫ = c := le_antisymm (not_lt.mp hp_not) hp_cl
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : ℂ := (‖v‖⁻¹ : ℝ) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  let ζ : Circle := ⟨Complex.I * star u, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_mul, Complex.norm_I, one_mul, norm_star, hu_norm])⟩
  refine ⟨rotation ζ, 1, 1, fun _ ↦ 0, zero_lt_one, zero_lt_one, contDiffOn_const, rfl,
    fun _ _ ↦ by norm_num, fun z _ _ ↦ ?_⟩
  have him_eq : (rotation ζ (z - p)).im = ‖v‖⁻¹ * ⟪v, z - p⟫ := by
    rw [rotation_apply]
    change (Complex.I * star u * (z - p)).im = ‖v‖⁻¹ * ⟪v, z - p⟫
    have hmul : (Complex.I * (star u * (z - p))).im = (star u * (z - p)).re := by
      simp [Complex.mul_im]
    rw [mul_assoc, hmul]
    simp only [u, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
      mul_assoc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.inner, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  change c < ⟪v, z⟫ ↔ 0 < (rotation ζ (z - p)).im
  rw [him_eq, inner_sub_right, hpc]
  constructor
  · intro hz
    exact mul_pos (inv_pos.mpr hnv) (sub_pos.mpr hz)
  · intro hz
    have hpos : 0 < ⟪v, z⟫ - c := (mul_pos_iff_of_pos_left (inv_pos.mpr hnv)).mp hz
    linarith

/-- Every shifted sector $p + D_{0,\theta,\pi}$ of opening angle $\pi$ is an open half-plane. -/
theorem isHalfPlane_spiralDomain_zero_pi (p : ℂ) (θ : ℝ) :
    IsHalfPlane ((p + ·) '' spiralDomain 0 θ Real.pi) := by
  let a : ℂ := -Complex.I * Complex.exp (-Complex.I * (θ : ℂ))
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)
  refine (isHalfPlane_iff_re_mul _).mpr ⟨a, (a * p).re, ha, ?_⟩
  have hD : spiralDomain 0 θ Real.pi = {u : ℂ | 0 < (a * u).re} := by
    ext u
    have hau : (a * u).re = (u * Complex.exp (-Complex.I * (θ : ℂ))).im := by
      dsimp only [a]
      rw [show -Complex.I * Complex.exp (-Complex.I * (θ : ℂ)) * u =
          -Complex.I * (u * Complex.exp (-Complex.I * (θ : ℂ))) by ring]
      simp [Complex.mul_re]
    change u ∈ spiralDomain 0 θ Real.pi ↔ 0 < (a * u).re
    rw [hau, mem_spiralDomain]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [mem_spiralStrip, zero_mul, sub_zero] at hw
      have hexp : Complex.exp w * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp ((w.re : ℂ)) * Complex.exp (((w.im - θ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        nth_rw 1 [← Complex.re_add_im w]
        simp only [Complex.ofReal_sub]
        ring
      rw [hexp, ← Complex.ofReal_exp]
      have him : ((Real.exp w.re : ℂ) *
          Complex.exp (((w.im - θ : ℝ) : ℂ) * Complex.I)).im =
          Real.exp w.re * Real.sin (w.im - θ) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero]
      rw [him]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1])
        (by linarith [hw.2]))
    · intro him_pos
      let ζ : ℂ := u * Complex.exp (-Complex.I * (θ : ℂ))
      change 0 < ζ.im at him_pos
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at him_pos
      have hu0 : u ≠ 0 := fun h0 ↦ hζ0 (by simp [ζ, h0])
      have harg_pos : 0 < Complex.arg ζ := lt_of_le_of_ne
        (Complex.arg_nonneg_iff.mpr him_pos.le)
        (fun h0 ↦ him_pos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
      have harg_lt : Complex.arg ζ < Real.pi := by
        refine lt_of_le_of_ne (Complex.arg_le_pi ζ) fun hpi ↦ ?_
        have him0 := (Complex.arg_eq_pi_iff.mp hpi).2
        linarith
      let s : ℝ := Real.log ‖u‖
      let t : ℝ := θ + Complex.arg ζ
      refine ⟨(s : ℂ) + Complex.I * (t : ℂ), ?_, ?_⟩
      · simp only [mem_spiralStrip, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, one_mul, zero_add]
        exact ⟨by linarith, by linarith⟩
      · have hnorm_ζ : ‖ζ‖ = ‖u‖ := by
          have hre : (-Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
          rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
        have hpolar :
            Complex.exp ((s : ℂ)) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
          rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hu0), ← hnorm_ζ,
            mul_comm Complex.I]
          exact Complex.norm_mul_exp_arg_mul_I ζ
        calc Complex.exp ((s : ℂ) + Complex.I * (t : ℂ))
            = Complex.exp ((s : ℂ)) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) *
                Complex.exp (Complex.I * (θ : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              simp only [t, Complex.ofReal_add]
              ring
          _ = u * Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
              rw [hpolar]
          _ = u := by
              rw [mul_assoc, ← Complex.exp_add,
                show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring,
                Complex.exp_zero, mul_one]
  ext z
  simp only [mem_image]
  change (∃ u ∈ spiralDomain 0 θ Real.pi, p + u = z) ↔ (a * p).re < (a * z).re
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hD] at hu
    change 0 < (a * u).re at hu
    simpa [mul_add] using hu
  · intro hz
    refine ⟨z - p, ?_, add_sub_cancel p z⟩
    rw [hD]
    change 0 < (a * (z - p)).re
    rw [mul_sub, Complex.sub_re]
    linarith

/-- A punctured plane $\mathbb{C} \setminus \{p\}$ is not a $C^1$ planar domain. -/
theorem not_isC1PlanarDomain_compl_singleton (p : ℂ) :
    ¬ IsC1PlanarDomain ({p}ᶜ : Set ℂ) := by
  intro hc1
  obtain ⟨Q, r, h, φ, hr, hh, -, hφ0, -, hequiv⟩ := hc1 p (frontier_compl_singleton p)
  let c : ℝ := min (h / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hh) zero_lt_one
  have hc_lt : c < h := (min_le_left _ _).trans_lt (half_lt_self hh)
  let w : ℂ := -((c : ℂ) * Complex.I)
  let z : ℂ := p + Q.symm w
  have hQre : (Q (z - p)).re = 0 := by simp [z, w, Complex.mul_re]
  have hQim : (Q (z - p)).im = -c := by simp [z, w, Complex.mul_im]
  have hz_mem : z ∈ ({p}ᶜ : Set ℂ) := by
    simp only [mem_compl_iff, mem_singleton_iff, z]
    intro hzp
    have hw0 : Q.symm w = 0 := by linear_combination hzp
    have hw0' : w = 0 := Q.symm.map_eq_zero_iff.mp hw0
    have him0 : w.im = 0 := by rw [hw0']; simp
    simp only [w, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him0
    linarith
  have hlt := (hequiv z (by rw [hQre]; exact ⟨by linarith, hr⟩)
    (by rw [hQim]; exact ⟨by linarith, by linarith⟩)).mp hz_mem
  rw [hQre, hQim, hφ0] at hlt
  linarith

private lemma exists_spiral_angle_neg_pi_div_two {σ : ℝ} (hσ : σ ≠ 0) (B M : ℝ) :
    ∃ (s : ℝ) (k : ℤ), s < M ∧ B + σ * s = -(Real.pi / 2) + 2 * Real.pi * k := by
  let C : ℝ := (σ * M + B + Real.pi / 2) / (2 * Real.pi)
  let k : ℤ := if 0 < σ then Int.floor C - 1 else Int.ceil C + 1
  let s : ℝ := (-(Real.pi / 2) + 2 * Real.pi * k - B) / σ
  refine ⟨s, k, ?_, by dsimp only [s]; field_simp [hσ]; ring⟩
  dsimp only [s, k]
  split_ifs with hpos
  · have hk_lt : ((Int.floor C - 1 : ℤ) : ℝ) < C := by
      push_cast; linarith [Int.floor_le C]
    have hk_mul : ((Int.floor C - 1 : ℤ) : ℝ) * (2 * Real.pi) < σ * M + B + Real.pi / 2 := by
      have h1 := mul_lt_mul_of_pos_right hk_lt (by positivity : 0 < 2 * Real.pi)
      simpa [C, div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] using h1
    rw [div_lt_iff₀ hpos]
    linarith
  · have hneg : σ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hσ
    have hk_gt : C < ((Int.ceil C + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil C]
    have hk_mul : σ * M + B + Real.pi / 2 < ((Int.ceil C + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 := mul_lt_mul_of_pos_right hk_gt (by positivity : 0 < 2 * Real.pi)
      simpa [C, div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] using h1
    rw [div_lt_iff_of_neg hneg]
    linarith

/-- A genuine logarithmic spiral sector $p + D_{\sigma,\theta,\alpha}$ ($\sigma \neq 0$,
$0 < \alpha \le 2\pi$) is not a $C^1$ planar domain. -/
theorem not_isC1PlanarDomain_spiralDomain_of_ne_zero (p : ℂ) {σ θ α : ℝ} (hσ : σ ≠ 0)
    (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    ¬ IsC1PlanarDomain ((p + ·) '' spiralDomain σ θ α) := by
  intro hc1
  obtain ⟨Q, r, h, φ, hr, hh, -, hφ0, -, hequiv⟩ :=
    hc1 p (add_mem_frontier_vadd_spiralDomain p hα hα2)
  have hcircle_neg_I : ∀ (x : ℝ) (k : ℤ), x = -(Real.pi / 2) + 2 * Real.pi * k →
      Complex.exp ((x : ℂ) * Complex.I) = -Complex.I := by
    intro x k hx
    rw [hx]
    push_cast
    rw [add_mul, Complex.exp_add,
      show (2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
        ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_mul, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I]
    simp
  have hray : ∃ s : ℝ, Real.exp s < h ∧
      Q (Complex.exp (((1 + Complex.I * (σ : ℂ)) : ℂ) * (s : ℂ) +
        Complex.I * ((θ + α / 2 : ℝ) : ℂ))) = -((Real.exp s : ℝ) : ℂ) * Complex.I := by
    obtain ⟨u, hQ | hQ⟩ := linear_isometry_complex Q
    · obtain ⟨ψ, hψ⟩ := Circle.exp_surjective u
      obtain ⟨s, k, hs_lt, hangle⟩ :=
        exists_spiral_angle_neg_pi_div_two hσ (ψ + θ + α / 2) (Real.log h)
      refine ⟨s, (Real.exp_lt_exp.mpr hs_lt).trans_eq (Real.exp_log hh), ?_⟩
      rw [hQ, rotation_apply, ← hψ, Circle.coe_exp, ← Complex.exp_add]
      have hexp_eq : ((ψ : ℝ) : ℂ) * Complex.I +
          (((1 + Complex.I * (σ : ℂ)) : ℂ) * (s : ℂ) + Complex.I * ((θ + α / 2 : ℝ) : ℂ)) =
          (s : ℂ) + ((ψ + (θ + α / 2) + σ * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp_eq, Complex.exp_add, Complex.ofReal_exp,
        hcircle_neg_I _ k (by linarith [hangle])]
      ring
    · obtain ⟨ψ, hψ⟩ := Circle.exp_surjective u
      obtain ⟨s, k, hs_lt, hangle⟩ :=
        exists_spiral_angle_neg_pi_div_two (neg_ne_zero.mpr hσ) (ψ - θ - α / 2) (Real.log h)
      refine ⟨s, (Real.exp_lt_exp.mpr hs_lt).trans_eq (Real.exp_log hh), ?_⟩
      rw [hQ, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply, ← hψ,
        Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_add]
      have hexp_eq : ((ψ : ℝ) : ℂ) * Complex.I +
          (starRingEnd ℂ) (((1 + Complex.I * (σ : ℂ)) : ℂ) * (s : ℂ) +
            Complex.I * ((θ + α / 2 : ℝ) : ℂ)) =
          (s : ℂ) + ((ψ - θ - α / 2 + (-σ) * s : ℝ) : ℂ) * Complex.I := by
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one]
        push_cast; ring
      rw [hexp_eq, Complex.exp_add, Complex.ofReal_exp, hcircle_neg_I _ k hangle]
      ring
  obtain ⟨s, hs_lt, hQs⟩ := hray
  let u : ℂ := Complex.exp (((1 + Complex.I * (σ : ℂ)) : ℂ) * (s : ℂ) +
    Complex.I * ((θ + α / 2 : ℝ) : ℂ))
  have hu_mem : u ∈ spiralDomain σ θ α := by
    refine ⟨((1 + Complex.I * (σ : ℂ)) : ℂ) * (s : ℂ) + Complex.I * ((θ + α / 2 : ℝ) : ℂ),
      ?_, rfl⟩
    simp only [mem_spiralStrip, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, one_mul,
      zero_add, Complex.add_im, Complex.mul_im, Complex.one_im, add_zero]
    constructor <;> linarith
  have hz_mem : p + u ∈ (p + ·) '' spiralDomain σ θ α := ⟨u, hu_mem, rfl⟩
  have hQre : (Q (p + u - p)).re = 0 := by
    rw [add_sub_cancel_left, hQs]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.neg_im, Complex.ofReal_im, Complex.I_im, neg_zero]
    ring
  have hQim : (Q (p + u - p)).im = -Real.exp s := by
    rw [add_sub_cancel_left, hQs]
    simp only [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.neg_im, Complex.ofReal_im, Complex.I_re, neg_zero, mul_zero]
    ring
  have hlt := (hequiv (p + u) (by rw [hQre]; exact ⟨by linarith, hr⟩)
    (by rw [hQim]; exact ⟨by linarith, by linarith [Real.exp_pos s]⟩)).mp hz_mem
  rw [hQre, hQim, hφ0] at hlt
  linarith [Real.exp_pos s]

private lemma smul_mem_spiralDomain_zero_iff {θ α t : ℝ} (ht : 0 < t) {z : ℂ} :
    (t : ℝ) • z ∈ spiralDomain 0 θ α ↔ z ∈ spiralDomain 0 θ α := by
  have hscale : ∀ {s : ℝ}, 0 < s → ∀ {w : ℂ}, w ∈ spiralDomain 0 θ α →
      s • w ∈ spiralDomain 0 θ α := by
    rintro s hs _ ⟨u, hu, rfl⟩
    refine ⟨(Real.log s : ℂ) + u, ?_, ?_⟩
    · simp only [mem_spiralStrip, zero_mul, sub_zero, Complex.add_im, Complex.ofReal_im,
        zero_add] at hu ⊢
      exact hu
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs, Complex.real_smul]
  refine ⟨fun h ↦ ?_, hscale ht⟩
  have h' := hscale (inv_pos.mpr ht) h
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h'
  exact h'

private lemma circle_exp_mem_spiralDomain_zero_iff {θ α t : ℝ} :
    (Circle.exp t : ℂ) ∈ spiralDomain 0 θ α ↔
      ∃ k : ℤ, t + 2 * Real.pi * k ∈ Ioo θ (θ + α) := by
  constructor
  · rintro ⟨w, hw, hw_eq⟩
    have hnorm : Real.exp w.re = 1 := by
      simpa [Complex.norm_exp, Circle.norm_coe] using congrArg norm hw_eq
    have hw_re : w.re = 0 := Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    have hexp_eq : Complex.exp (Complex.I * (w.im : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
      have hw' : w = Complex.I * (w.im : ℂ) := by
        nth_rw 1 [← Complex.re_add_im w, hw_re]
        simp [mul_comm]
      rw [← hw', hw_eq, Circle.coe_exp, mul_comm Complex.I]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him : w.im = t + 2 * Real.pi * k := by
      have h0 : w.im = t + (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im] using congrArg Complex.im hk
      linarith
    simp only [mem_spiralStrip, zero_mul, sub_zero] at hw
    exact ⟨k, him ▸ hw⟩
  · rintro ⟨k, hk⟩
    refine ⟨Complex.I * ((t + 2 * Real.pi * k : ℝ) : ℂ), ?_, ?_⟩
    · simpa [mem_spiralStrip] using hk
    · rw [Circle.coe_exp, show (t : ℂ) * Complex.I = Complex.I * (t : ℂ) by ring]
      push_cast
      rw [mul_add, Complex.exp_add,
        show Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
          ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cos_neg_of_pi_div_two_lt_of_lt {x : ℝ} (h₁ : Real.pi / 2 < x)
    (h₂ : x < 3 * Real.pi / 2) : Real.cos x < 0 := by
  have hcos : Real.cos (x - Real.pi) = -Real.cos x := by
    rw [← Real.cos_neg (x - Real.pi), neg_sub, Real.cos_pi_sub]
  have hpos : 0 < Real.cos (x - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith

private lemma exists_small_pos_mul_sub_lt {φ : ℝ → ℝ} {m : ℝ} (hφ_deriv : HasDerivAt φ m 0)
    (hφ0 : φ 0 = 0) {a b B : ℝ} (hB : 0 < B) (hlt : m * a < b) :
    ∃ t : ℝ, 0 < t ∧ t < B ∧ φ (t * a) < t * b := by
  let g₁ : ℝ → ℝ := fun t ↦ φ (t * a) - t * b
  have hg₁_deriv : HasDerivAt g₁ (m * a - b) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ t * a) a (0 : ℝ) := by
      simpa [id_def] using (hasDerivAt_id (0 : ℝ)).mul_const a
    have hline2 : HasDerivAt (fun t : ℝ ↦ t * b) b (0 : ℝ) := by
      simpa [id_def] using (hasDerivAt_id (0 : ℝ)).mul_const b
    exact (hφ_deriv.comp_of_eq (0 : ℝ) hline (by simp)).sub hline2
  have htend : Tendsto (fun t : ℝ ↦ g₁ t / t) (𝓝[>] 0) (𝓝 (m * a - b)) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hg₁_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    refine hslope.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope, g₁, hφ0, div_eq_inv_mul]
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₁ t / t < 0 :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < B :=
    continuous_id.continuousWithinAt.eventually (gt_mem_nhds hB)
  obtain ⟨t, ht_neg, ht_lt, ht_pos⟩ :=
    (hev_neg.and (hev_small.and self_mem_nhdsWithin)).exists
  change 0 < t at ht_pos
  rw [div_lt_iff₀ ht_pos, zero_mul] at ht_neg
  exact ⟨t, ht_pos, ht_lt, by dsimp only [g₁] at ht_neg; linarith⟩

/-- An ordinary Euclidean sector $p + D_{0,\theta,\alpha}$ ($0 < \alpha \le 2\pi$) with $\alpha \ne
\pi$ is not a $C^1$ planar domain. -/
theorem not_isC1PlanarDomain_spiralDomain_zero (p : ℂ) {θ α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) (hne : α ≠ Real.pi) :
    ¬ IsC1PlanarDomain ((p + ·) '' spiralDomain 0 θ α) := by
  intro hc1
  obtain ⟨Q, r, h, φ, hr, hh, hcd, hφ0, -, hequiv⟩ :=
    hc1 p (add_mem_frontier_vadd_spiralDomain p hα hα2)
  have hφ_deriv : HasDerivAt φ (deriv φ 0) 0 :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, hr⟩)).hasDerivAt
  let m : ℝ := deriv φ 0
  let a : ℂ := Q.symm ⟨-m, 1⟩
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im (Q.symm.map_eq_zero_iff.mp h0)
    simp at him
  let u : ℂ := (‖a‖⁻¹ : ℝ) • a
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  have hinner_eq : ∀ w : ℂ, ⟪u, w⟫ = ‖a‖⁻¹ * ((Q w).im - m * (Q w).re) := fun w ↦ by
    have hQ : ⟪a, w⟫ = ⟪(⟨-m, 1⟩ : ℂ), Q w⟫ := by simpa [a] using (Q.inner_map_map a w).symm
    rw [inner_smul_left, RCLike.conj_to_real, hQ]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hbox : ∀ (t : ℝ) (w : ℂ), 0 < t → t < min r h → ‖w‖ = 1 →
      (Q (t • w)).re ∈ Ioo (-r) r ∧ (Q (t • w)).im ∈ Ioo (-h) h ∧
        (Q (t • w)).re = t * (Q w).re ∧ (Q (t • w)).im = t * (Q w).im := by
    intro t w ht_pos ht_lt hw
    have hQw_norm : ‖Q w‖ = 1 := by simpa using Q.norm_map w ▸ hw
    have hre : (Q (t • w)).re = t * (Q w).re := by
      rw [Q.map_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (Q (t • w)).im = t * (Q w).im := by
      rw [Q.map_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre_bd : |(Q (t • w)).re| < r := by
      rw [hre, abs_mul, abs_of_pos ht_pos]
      exact (mul_le_of_le_one_right ht_pos.le
        ((Complex.abs_re_le_norm (Q w)).trans_eq hQw_norm)).trans_lt
        (ht_lt.trans_le (min_le_left _ _))
    have him_bd : |(Q (t • w)).im| < h := by
      rw [him, abs_mul, abs_of_pos ht_pos]
      exact (mul_le_of_le_one_right ht_pos.le
        ((Complex.abs_im_le_norm (Q w)).trans_eq hQw_norm)).trans_lt
        (ht_lt.trans_le (min_le_right _ _))
    exact ⟨abs_lt.mp hre_bd, abs_lt.mp him_bd, hre, him⟩
  have hmem_pos : ∀ w : ℂ, ‖w‖ = 1 → 0 < ⟪u, w⟫ → w ∈ spiralDomain 0 θ α := by
    intro w hw hpos
    have hdiff_pos : m * (Q w).re < (Q w).im := by
      rw [hinner_eq] at hpos
      have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr ha0))).mp hpos
      linarith
    obtain ⟨t, ht_pos, ht_lt, hφ_lt⟩ :=
      exists_small_pos_mul_sub_lt hφ_deriv hφ0 (lt_min hr hh) hdiff_pos
    obtain ⟨hre, him, hQre, hQim⟩ := hbox t w ht_pos ht_lt hw
    have hz_mem : p + t • w ∈ (p + ·) '' spiralDomain 0 θ α := by
      refine (hequiv (p + t • w) (by simpa [add_sub_cancel_left] using hre)
        (by simpa [add_sub_cancel_left] using him)).mpr ?_
      rw [add_sub_cancel_left, hQre, hQim]; exact hφ_lt
    obtain ⟨v, hv, hv_eq⟩ := hz_mem
    have htw : t • w = v := by linear_combination -hv_eq
    exact (smul_mem_spiralDomain_zero_iff ht_pos).mp (htw ▸ hv)
  have hnot_neg : ∀ w : ℂ, ‖w‖ = 1 → ⟪u, w⟫ < 0 → w ∉ spiralDomain 0 θ α := by
    intro w hw hneg hw_mem
    have hdiff_neg : (-m) * (Q w).re < -(Q w).im := by
      rw [hinner_eq] at hneg
      have hinv_pos : 0 < ‖a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr ha0)
      nlinarith
    obtain ⟨t, ht_pos, ht_lt, hφ_lt⟩ :=
      exists_small_pos_mul_sub_lt (by simpa using hφ_deriv.neg) (by simp [hφ0])
        (lt_min hr hh) hdiff_neg
    obtain ⟨hre, him, hQre, hQim⟩ := hbox t w ht_pos ht_lt hw
    have htw_mem : p + t • w ∈ (p + ·) '' spiralDomain 0 θ α :=
      ⟨t • w, (smul_mem_spiralDomain_zero_iff ht_pos).mpr hw_mem, rfl⟩
    have hlt := (hequiv (p + t • w) (by simpa [add_sub_cancel_left] using hre)
      (by simpa [add_sub_cancel_left] using him)).mp htw_mem
    rw [add_sub_cancel_left, hQre, hQim] at hlt
    rw [Pi.neg_apply] at hφ_lt
    linarith
  let u_c : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  obtain ⟨ψ, hψ⟩ := Circle.exp_surjective u_c
  have hinner_cos : ∀ t : ℝ, ⟪u, (Circle.exp t : ℂ)⟫ = Real.cos (t - ψ) := fun t ↦ by
    have hu_eq : u = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
      calc u = (u_c : ℂ) := rfl
        _ = (Circle.exp ψ : ℂ) := by rw [hψ]
        _ = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := Circle.coe_exp ψ
    rw [hu_eq, Circle.coe_exp]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
    ring
  rcases lt_or_gt_of_ne hne with hα_lt | hα_gt
  · let k : ℤ := Int.floor ((ψ - (θ + α)) / (2 * Real.pi))
    let a₀ : ℝ := θ + α + 2 * Real.pi * k
    have ha₀_le : a₀ ≤ ψ := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
        (Int.floor_le ((ψ - (θ + α)) / (2 * Real.pi)))
      dsimp only [a₀]; linarith
    have hψ_lt : ψ < a₀ + 2 * Real.pi := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
        (Int.lt_floor_add_one ((ψ - (θ + α)) / (2 * Real.pi)))
      dsimp only [a₀]; linarith
    have hbad_Icc : ∀ (m : ℤ) (t : ℝ), t ∈ Icc (θ + α + 2 * Real.pi * m)
        (θ + 2 * Real.pi + 2 * Real.pi * m) → (Circle.exp t : ℂ) ∉ spiralDomain 0 θ α := by
      intro m t ht hmem
      obtain ⟨j, hj⟩ := circle_exp_mem_spiralDomain_zero_iff.mp hmem
      have h1 : α + 2 * Real.pi * (m + j : ℤ) < α := by push_cast; linarith [ht.1, hj.2]
      have h2 : (0 : ℝ) < 2 * Real.pi + 2 * Real.pi * (m + j : ℤ) := by
        push_cast; linarith [ht.2, hj.1]
      have hmj_lt : m + j < 0 := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : ((m + j : ℤ) : ℝ) < 0)
      have hmj_gt : -1 < m + j := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < ((m + j : ℤ) : ℝ))
      omega
    by_cases hψ1 : ψ ≤ a₀ + (2 * Real.pi - α)
    · exact hbad_Icc k ψ ⟨ha₀_le, by dsimp only [a₀] at hψ1 ⊢; linarith⟩
        (hmem_pos (Circle.exp ψ) (Circle.norm_coe _) (by rw [hinner_cos]; simp))
    · by_cases hψ2 : ψ ≤ a₀ + (2 * Real.pi - α / 2)
      · let t : ℝ := a₀ + (2 * Real.pi - α)
        have hcos : 0 < Real.cos (t - ψ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        exact hbad_Icc k t ⟨by dsimp only [t, a₀]; linarith, by dsimp only [t, a₀]; linarith⟩
          (hmem_pos (Circle.exp t) (Circle.norm_coe _) (by rw [hinner_cos]; exact hcos))
      · let t : ℝ := a₀ + 2 * Real.pi
        have hcos : 0 < Real.cos (t - ψ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        exact hbad_Icc (k + 1) t ⟨by dsimp only [t, a₀]; push_cast; linarith,
          by dsimp only [t, a₀]; push_cast; linarith⟩
          (hmem_pos (Circle.exp t) (Circle.norm_coe _) (by rw [hinner_cos]; exact hcos))
  · let x₀ : ℝ := ψ + Real.pi / 2
    let m₀ : ℤ := Int.ceil ((θ - x₀) / (2 * Real.pi))
    have hm₀_ge : θ ≤ x₀ + 2 * Real.pi * m₀ := by
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
        (Int.le_ceil ((θ - x₀) / (2 * Real.pi)))
      linarith
    have hm₀_lt : x₀ + 2 * Real.pi * m₀ < θ + 2 * Real.pi := by
      have hmul := mul_lt_mul_of_pos_right
        (Int.ceil_lt_add_one ((θ - x₀) / (2 * Real.pi))) (by positivity : 0 < 2 * Real.pi)
      rw [add_mul, div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), one_mul] at hmul
      linarith
    by_cases hcase : x₀ + 2 * Real.pi * m₀ < θ + α
    · let t : ℝ := min (x₀ + 2 * Real.pi * m₀ + Real.pi / 2)
        ((x₀ + 2 * Real.pi * m₀ + (θ + α)) / 2)
      have ht_Ioo : t ∈ Ioo θ (θ + α) := ⟨lt_min (by linarith [Real.pi_pos]) (by linarith),
        (min_le_right _ _).trans_lt (by linarith)⟩
      have hangle : t - ψ - 2 * Real.pi * m₀ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
        have h1 : x₀ + 2 * Real.pi * m₀ < t := lt_min (by linarith [Real.pi_pos]) (by linarith)
        have h2 : t ≤ x₀ + 2 * Real.pi * m₀ + Real.pi / 2 := min_le_left _ _
        dsimp only [x₀] at h1 h2; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hcos_neg : Real.cos (t - ψ) < 0 := by
        rw [show Real.cos (t - ψ) = Real.cos (t - ψ - 2 * Real.pi * m₀) by
          rw [← Real.cos_add_int_mul_two_pi (t - ψ - 2 * Real.pi * m₀) m₀]; ring_nf]
        exact cos_neg_of_pi_div_two_lt_of_lt hangle.1 hangle.2
      exact hnot_neg (Circle.exp t) (Circle.norm_coe _) (by rw [hinner_cos]; exact hcos_neg)
        (circle_exp_mem_spiralDomain_zero_iff.mpr ⟨0, by simpa using ht_Ioo⟩)
    · let t : ℝ := x₀ + 2 * Real.pi * m₀ - Real.pi - (α - Real.pi) / 2
      have hge : θ + α ≤ x₀ + 2 * Real.pi * m₀ := not_lt.mp hcase
      have ht_Ioo : t ∈ Ioo θ (θ + α) := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      have hangle : t - ψ - 2 * Real.pi * (m₀ - 1 : ℤ) ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
        dsimp only [t, x₀]; push_cast; exact ⟨by linarith, by linarith⟩
      have hcos_neg : Real.cos (t - ψ) < 0 := by
        rw [show Real.cos (t - ψ) = Real.cos (t - ψ - 2 * Real.pi * (m₀ - 1 : ℤ)) by
          rw [← Real.cos_add_int_mul_two_pi (t - ψ - 2 * Real.pi * (m₀ - 1 : ℤ)) (m₀ - 1)]
          ring_nf]
        exact cos_neg_of_pi_div_two_lt_of_lt hangle.1 hangle.2
      exact hnot_neg (Circle.exp t) (Circle.norm_coe _) (by rw [hinner_cos]; exact hcos_neg)
        (circle_exp_mem_spiralDomain_zero_iff.mpr ⟨0, by simpa using ht_Ioo⟩)

/-- **$C^1$ domain similarity rigidity (`cor:c1`)**: if $\Omega \subsetneq \mathbb{C}$ is a
$C^1$ planar domain other than an open half-plane, then every surjective quasihyperbolic isometry
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ is the restriction of a Euclidean
similarity. -/
theorem similarity_of_isC1PlanarDomain_not_halfPlane {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    (hc1 : IsC1PlanarDomain Ω) (hnot_hp : ¬ IsHalfPlane Ω)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f) :
    IsEuclideanSimilarityOn f Ω := by
  obtain ⟨g, hconj, -, hcase⟩ :=
    planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
  rcases hcase with ⟨hsim, -, -⟩ | ⟨-, ⟨p, -, _, _, _, hdom, -⟩, -⟩ |
      ⟨-, -, ⟨p, -, _, _, σ, θ, α, _, hσ, hα, hα2, rfl, -⟩⟩
  · exact isEuclideanSimilarityOn_of_similarity_or_comp_star hconj hsim
  · exfalso
    rcases hdom with rfl | ⟨θ, α, hα, hα2, rfl⟩
    · exact not_isC1PlanarDomain_compl_singleton p hc1
    · by_cases hpi : α = Real.pi
      · subst hpi
        exact hnot_hp (isHalfPlane_spiralDomain_zero_pi p θ)
      · exact not_isC1PlanarDomain_spiralDomain_zero p hα hα2 hpi hc1
  · exact absurd hc1 (not_isC1PlanarDomain_spiralDomain_of_ne_zero p hσ hα hα2)

end C1Domains

/-! ### 5. Self-rigidity and exceptional domain families (`cor:self-rigidity`) -/

section SelfRigidityAndExceptional

private lemma exists_selfIsometry_pullback {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f) :
    ∃ S T : ℂ → ℂ, IsEuclideanSimilarity S ∧ IsEuclideanSimilarity T ∧
      (∀ z, S (T z) = z) ∧ IsQuasihyperbolicIsometry Ω Ω (T ∘ f) := by
  obtain ⟨S, hS, hS_eq⟩ :=
    exists_similarity_image_eq_of_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
  obtain ⟨T, hT, hTS, hST⟩ := hS.exists_inv
  have hT_img : T '' Ω' = Ω := by
    calc T '' Ω' = T '' (S '' Ω) := by rw [hS_eq]
      _ = (T ∘ S) '' Ω := (Set.image_comp T S Ω).symm
      _ = id '' Ω := by rw [show T ∘ S = id from funext hTS]
      _ = Ω := Set.image_id Ω
  have hT_iso : IsQuasihyperbolicIsometry Ω' Ω T := by
    simpa [hT_img] using isQuasihyperbolicIsometry_of_similarity hT Ω'
  exact ⟨S, T, hS, hT, hST, hT_iso.comp hiso⟩

/-- **Self-similar rigidity equivalence (`cor:self-rigidity`)**: a proper planar domain
$\Omega \subsetneq \mathbb{C}$ has similarity rigidity if and only if it is self-similar
rigid. -/
theorem hasSimilarityRigidity_iff_isSelfSimilarRigid {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) :
    HasSimilarityRigidity Ω ↔ IsSelfSimilarRigid Ω := by
  constructor
  · intro hrig f hiso
    have himg : f '' Ω = Ω := hiso.1.image_eq
    exact hrig f (by rw [himg]; exact hΩo) (by rw [himg]; exact hΩc)
      (by rw [himg]; exact hΩne) (by rw [himg]; exact hiso)
  · intro hself f hΩ'o hΩ'c hΩ'ne hiso
    obtain ⟨S, T, hS, -, hST, hself_iso⟩ :=
      exists_selfIsometry_pullback hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
    obtain ⟨U, hU, hTU⟩ := hself (T ∘ f) hself_iso
    exact ⟨S ∘ U, hS.comp hU, fun z hz ↦ by simpa [hST] using congrArg S (hTU z hz)⟩

/-- **Self-Möbius rigidity equivalence (`cor:self-rigidity`)**: a proper planar domain
$\Omega \subsetneq \mathbb{C}$ has Möbius rigidity if and only if it is self-Möbius rigid. -/
theorem hasMobiusRigidity_iff_isSelfMobiusRigid {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) :
    HasMobiusRigidity Ω ↔ IsSelfMobiusRigid Ω := by
  constructor
  · intro hrig f hiso
    have himg : f '' Ω = Ω := hiso.1.image_eq
    exact hrig f (by rw [himg]; exact hΩo) (by rw [himg]; exact hΩc)
      (by rw [himg]; exact hΩne) (by rw [himg]; exact hiso)
  · intro hself f hΩ'o hΩ'c hΩ'ne hiso
    obtain ⟨S, T, hS, -, hST, hself_iso⟩ :=
      exists_selfIsometry_pullback hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
    rcases hS.comp_isMobiusMapOn (hself (T ∘ f) hself_iso) with
        ⟨U, hU, hEq⟩ | ⟨p, b, c, Q, hp, hc, hinv⟩
    · exact Or.inl ⟨U, hU, fun z hz ↦ by simpa [hST] using hEq z hz⟩
    · exact Or.inr ⟨p, b, c, Q, hp, hc, fun z hz ↦ by simpa [hST] using hinv z hz⟩

/-- The exceptional family $\mathcal{E}$ of proper planar domains failing similarity rigidity
(punctured planes and shifted spiral sectors). -/
def exceptionalSimilarityDomains : Set (Set ℂ) :=
  {Ω : Set ℂ | (∃ p : ℂ, Ω = ({p}ᶜ : Set ℂ)) ∨
    ∃ (p : ℂ) (σ θ α : ℝ), 0 < α ∧ α ≤ 2 * Real.pi ∧
      Ω = (p + ·) '' spiralDomain σ θ α}

/-- Definitional unfolding of `exceptionalSimilarityDomains`. -/
lemma exceptionalSimilarityDomains_def :
    exceptionalSimilarityDomains =
      {Ω : Set ℂ | (∃ p : ℂ, Ω = ({p}ᶜ : Set ℂ)) ∨
        ∃ (p : ℂ) (σ θ α : ℝ), 0 < α ∧ α ≤ 2 * Real.pi ∧
          Ω = (p + ·) '' spiralDomain σ θ α} :=
  rfl

/-- The exceptional family $\mathcal{N}$ of proper planar domains failing Möbius rigidity
(shifted genuine logarithmic spiral sectors with $\sigma \ne 0$). -/
def exceptionalMobiusDomains : Set (Set ℂ) :=
  {Ω : Set ℂ | ∃ (p : ℂ) (σ θ α : ℝ), σ ≠ 0 ∧ 0 < α ∧ α ≤ 2 * Real.pi ∧
    Ω = (p + ·) '' spiralDomain σ θ α}

/-- Definitional unfolding of `exceptionalMobiusDomains`. -/
lemma exceptionalMobiusDomains_def :
    exceptionalMobiusDomains =
      {Ω : Set ℂ | ∃ (p : ℂ) (σ θ α : ℝ), σ ≠ 0 ∧ 0 < α ∧ α ≤ 2 * Real.pi ∧
        Ω = (p + ·) '' spiralDomain σ θ α} :=
  rfl

/-- A proper planar domain $\Omega \subsetneq \mathbb{C}$ has similarity rigidity if and only if
$\Omega \notin \mathcal{E}$. -/
theorem hasSimilarityRigidity_iff_notMem_exceptionalSimilarityDomains {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) :
    HasSimilarityRigidity Ω ↔ Ω ∉ exceptionalSimilarityDomains := by
  constructor
  · intro hrig hmem
    rw [hasSimilarityRigidity_iff_isSelfSimilarRigid hΩo hΩc hΩne] at hrig
    rcases hmem with ⟨p, rfl⟩ | ⟨p, σ, θ, α, hα, hα2, rfl⟩
    · let f : ℂ → ℂ := fun z ↦ p + 1 / (z - p)
      have hiso : IsQuasihyperbolicIsometry ({p}ᶜ : Set ℂ) ({p}ᶜ : Set ℂ) f :=
        isQuasihyperbolicIsometry_inv_compl_singleton one_ne_zero p p
      obtain ⟨S, hS, hfS⟩ := hrig f hiso
      obtain ⟨a, b, ha, h_aff | h_conj⟩ := isEuclideanSimilarity_complex_iff.mp hS
      · have hsim_case : IsPlanarSimilarityCase f ({p}ᶜ : Set ℂ) :=
          ⟨a, b, ha, fun z hz ↦ (hfS z hz).trans (h_aff z)⟩
        have hrec_case : IsPlanarReciprocalCase f ({p}ᶜ : Set ℂ) :=
          ⟨p, frontier_compl_singleton p, 1, p, one_ne_zero, Or.inl rfl, fun _ _ ↦ rfl⟩
        exact not_similarity_and_reciprocal isClosed_singleton.isOpen_compl ⟨p + 1, by simp⟩
          ⟨hsim_case, hrec_case⟩
      · have hz1 : p + 1 ∈ ({p}ᶜ : Set ℂ) := by simp
        have hz2 : p + 2 ∈ ({p}ᶜ : Set ℂ) := by simp
        have hzI : p + Complex.I ∈ ({p}ᶜ : Set ℂ) := by simp [Complex.I_ne_zero]
        have h1 : p + 1 = a * star (p + 1) + b := by simpa [f] using (hfS _ hz1).trans (h_conj _)
        have h2 : p + 1 / 2 = a * star (p + 2) + b := by
          simpa [f] using (hfS _ hz2).trans (h_conj _)
        have hI : p - Complex.I = a * star (p + Complex.I) + b := by
          have := (hfS _ hzI).trans (h_conj _)
          simpa [f, div_I, sub_eq_add_neg] using this
        have ha_val : a = -(1 / 2 : ℂ) := by
          have hsub : -(1 / 2 : ℂ) = a * (star (p + 2) - star (p + 1)) := by
            linear_combination h2 - h1
          have hdiff : star (p + 2) - star (p + 1) = 1 := by simp [star_add]; ring
          rw [hdiff, mul_one] at hsub
          exact hsub.symm
        have hsub2 : (-1 - Complex.I : ℂ) = a * (star (p + Complex.I) - star (p + 1)) := by
          linear_combination hI - h1
        have hdiff2 : star (p + Complex.I) - star (p + 1) = -1 - Complex.I := by
          simp [star_add]; ring
        rw [ha_val, hdiff2] at hsub2
        have him := congrArg Complex.im hsub2
        simp at him
        norm_num at him
    · let Ω₀ : Set ℂ := (p + ·) '' spiralDomain σ θ α
      let f : ℂ → ℂ := fun z ↦ p + star (spiralPower σ θ α (z - p))
      have hiso : IsQuasihyperbolicIsometry Ω₀ Ω₀ f :=
        spiralSector_self_isQuasihyperbolicIsometry p hα hα2
      have hsim_star : IsEuclideanSimilarityOn (star ∘ f) Ω₀ :=
        isEuclideanSimilarityOn_comp_star_iff.mpr (hrig f hiso)
      let g : ℂ → ℂ := star ∘ f
      have hg_eq : ∀ z ∈ Ω₀, g z = star p + spiralPower σ θ α (z - p) := fun z _ ↦ by
        simp [g, f]
      obtain ⟨u₀, hu₀⟩ := (isConnected_spiralDomain hα (σ := σ) (θ := θ)).nonempty
      have hz₀ : p + u₀ ∈ Ω₀ := ⟨u₀, hu₀, rfl⟩
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hu₀)
      have hg_deriv : HasDerivAt g (spiralParam σ * spiralPower σ θ α u₀ / u₀) (p + u₀) := by
        have hpow := (hasDerivAt_spiralPower hα hα2 hu₀).comp_of_eq (p + u₀)
          ((hasDerivAt_id (p + u₀)).sub_const p) (by simp)
        have hcomp : HasDerivAt (fun z ↦ star p + spiralPower σ θ α (z - p))
            (spiralParam σ * spiralPower σ θ α u₀ / u₀) (p + u₀) := by
          simpa using hpow.const_add (star p)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_vadd_spiralDomain p σ θ α).mem_nhds hz₀] with z hz
        exact hg_eq z hz
      have hg_deriv_ne : deriv g (p + u₀) ≠ 0 := by
        rw [hg_deriv.deriv]
        exact div_ne_zero (mul_ne_zero (spiralParam_ne_zero σ) (Complex.exp_ne_zero _)) hu₀_ne
      obtain ⟨S, hS, hgS⟩ := hsim_star
      obtain ⟨a, b, ha, h_aff | h_conj⟩ := isEuclideanSimilarity_complex_iff.mp hS
      · have haff_eq : ∀ z ∈ Ω₀, g z = a * z + b := fun z hz ↦ (hgS z hz).trans (h_aff z)
        by_cases hσ0 : σ = 0
        · subst hσ0
          have hrec : IsPlanarReciprocalCase g Ω₀ := by
            refine ⟨p, add_mem_frontier_vadd_spiralDomain p hα hα2, 1, star p, one_ne_zero,
              Or.inr ⟨θ, α, hα, hα2, rfl⟩, fun z hz ↦ ?_⟩
            obtain ⟨u, hu, rfl⟩ := hz
            rw [hg_eq (p + u) ⟨u, hu, rfl⟩, add_sub_cancel_left, spiralPower_def,
              spiralParam_zero, neg_one_mul, Complex.exp_neg, exp_spiralLog hu, one_div]
          exact not_similarity_and_reciprocal (isOpen_vadd_spiralDomain p 0 θ α) ⟨p + u₀, hz₀⟩
            ⟨⟨a, b, ha, haff_eq⟩, hrec⟩
        · have hsp : IsPlanarSpiralSectorCase g Ω₀ :=
            ⟨p, add_mem_frontier_vadd_spiralDomain p hα hα2, 1, star p, σ, θ, α, one_ne_zero, hσ0,
              hα, hα2, rfl, fun z hz ↦ by simpa using hg_eq z hz⟩
          exact not_similarity_and_spiralSector (isOpen_vadd_spiralDomain p σ θ α) ⟨p + u₀, hz₀⟩
            ⟨⟨a, b, ha, haff_eq⟩, hsp⟩
      · exact not_eqOn_conj_affine_of_deriv_ne_zero (isOpen_vadd_spiralDomain p σ θ α) hz₀
          hg_deriv.differentiableAt hg_deriv_ne fun z hz ↦ (hgS z hz).trans (h_conj z)
  · intro hnot f hΩ'o hΩ'c hΩ'ne hiso
    obtain ⟨g, hconj, -, hcase⟩ :=
      planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
    rcases hcase with ⟨hsim, -, -⟩ | ⟨-, ⟨p, -, _, _, _, hdom, -⟩, -⟩ |
        ⟨-, -, ⟨p, -, _, _, σ, θ, α, _, _, hα, hα2, rfl, -⟩⟩
    · exact isEuclideanSimilarityOn_of_similarity_or_comp_star hconj hsim
    · exfalso
      apply hnot
      rcases hdom with rfl | ⟨θ, α, hα, hα2, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, 0, θ, α, hα, hα2, rfl⟩
    · exact absurd (Or.inr ⟨p, σ, θ, α, hα, hα2, rfl⟩) hnot

/-- A proper planar domain $\Omega \subsetneq \mathbb{C}$ is self-similar rigid if and only if
$\Omega \notin \mathcal{E}$. -/
theorem isSelfSimilarRigid_iff_notMem_exceptionalSimilarityDomains {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) :
    IsSelfSimilarRigid Ω ↔ Ω ∉ exceptionalSimilarityDomains :=
  (hasSimilarityRigidity_iff_isSelfSimilarRigid hΩo hΩc hΩne).symm.trans
    (hasSimilarityRigidity_iff_notMem_exceptionalSimilarityDomains hΩo hΩc hΩne)

/-- A proper planar domain $\Omega \subsetneq \mathbb{C}$ has Möbius rigidity if and only if
$\Omega \notin \mathcal{N}$. -/
theorem hasMobiusRigidity_iff_notMem_exceptionalMobiusDomains {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) :
    HasMobiusRigidity Ω ↔ Ω ∉ exceptionalMobiusDomains := by
  constructor
  · intro hrig hmem
    rw [hasMobiusRigidity_iff_isSelfMobiusRigid hΩo hΩc hΩne] at hrig
    rcases hmem with ⟨p, σ, θ, α, hσ, hα, hα2, rfl⟩
    let Ω₀ : Set ℂ := (p + ·) '' spiralDomain σ θ α
    let f : ℂ → ℂ := fun z ↦ p + star (spiralPower σ θ α (z - p))
    have hiso : IsQuasihyperbolicIsometry Ω₀ Ω₀ f :=
      spiralSector_self_isQuasihyperbolicIsometry p hα hα2
    have hmob_star : IsMobiusMapOn (star ∘ f) Ω₀ :=
      isMobiusMapOn_comp_star_iff.mpr (hrig f hiso)
    have hcomp_eq : star ∘ f = fun z ↦ star p + 1 * spiralPower σ θ α (z - p) := by
      ext z; simp [f]
    rw [hcomp_eq] at hmob_star
    exact not_isMobiusMapOn_spiralPower one_ne_zero (star p) p hσ hα hα2 hmob_star
  · intro hnot f hΩ'o hΩ'c hΩ'ne hiso
    obtain ⟨g, hconj, -, hcase⟩ :=
      planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
    rcases hcase with ⟨hsim, -, -⟩ | ⟨-, ⟨p, hp, A, B, hA, _, hrec⟩, -⟩ |
        ⟨-, -, ⟨p, -, _, _, σ, θ, α, _, hσ, hα, hα2, rfl, -⟩⟩
    · exact Or.inl (isEuclideanSimilarityOn_of_similarity_or_comp_star hconj hsim)
    · have hp_not : p ∉ Ω := by have h := hp.2; rwa [hΩo.interior_eq] at h
      have hmob_g : IsMobiusMapOn g Ω := by
        rw [isMobiusMapOn_complex_iff]
        refine Or.inl ⟨B, A - B * p, 1, -p, ?_, fun z hz ↦ ?_⟩
        · have heq : B * (-p) - (A - B * p) * 1 = -A := by ring
          exact heq ▸ neg_ne_zero.mpr hA
        · have hzp : 1 * z + (-p) ≠ 0 := by
            rw [one_mul, ← sub_eq_add_neg]
            exact sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz)
          refine ⟨hzp, ?_⟩
          rw [hrec z hz, one_mul, ← sub_eq_add_neg]
          have hzp' : z - p ≠ 0 := by simpa [sub_eq_add_neg] using hzp
          field_simp [hzp']
          ring
      rcases hconj with rfl | rfl
      · exact hmob_g
      · exact isMobiusMapOn_comp_star_iff.mp hmob_g
    · exact absurd ⟨p, σ, θ, α, hσ, hα, hα2, rfl⟩ hnot

/-- A proper planar domain $\Omega \subsetneq \mathbb{C}$ is self-Möbius rigid if and only if
$\Omega \notin \mathcal{N}$. -/
theorem isSelfMobiusRigid_iff_notMem_exceptionalMobiusDomains {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) :
    IsSelfMobiusRigid Ω ↔ Ω ∉ exceptionalMobiusDomains :=
  (hasMobiusRigidity_iff_isSelfMobiusRigid hΩo hΩc hΩne).symm.trans
    (hasMobiusRigidity_iff_notMem_exceptionalMobiusDomains hΩo hΩc hΩne)

end SelfRigidityAndExceptional

end

end Arxiv261124282
