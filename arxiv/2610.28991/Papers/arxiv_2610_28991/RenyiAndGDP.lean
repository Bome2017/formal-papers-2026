module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tue Do, Daniel Alabi, "Diffusion
   Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs",
   arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import Papers.arxiv_2610_28991.Sensitivity
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Rényi DP, zCDP, and Gaussian DP Curve for Gaussian Mechanisms

This module formalizes the Rényi differential privacy (RDP), zero-concentrated differential
privacy (zCDP), and Gaussian differential privacy (GDP) characterizations of Section 4
(`\label{sec:renyi-dp}`, Theorem `\label{thm:rdp}`, Eqs. `\label{eq:rdpdef}`,
`\label{eq:rdpcurve}`) of *Diffusion Sensitivity Geometry and Strong Duality for Optimal
Privacy-Utility Tradeoffs* (`arXiv:2610.28991v1`), under standard Lean axioms:

1. **Worst-case Mahalanobis sensitivity `rhoStar`**:
   - Definition `rhoStar` of $\rho_*(S) = \sup_{s \in \mathcal{S}} s^{\mathsf{T}} S^{-1} s$,
     nonnegativity `rhoStar_nonneg`, hull invariance `rhoStar_closed_hull_eq`, and two-record
     reduction `rhoStar_addRemoveSensitivitySet_eq_twoPointShift`.
2. **Exact Gaussian RDP and zCDP curve (`\label{thm:rdp}`, `\label{eq:rdpcurve}`)**:
   - Single-order RDP `isRenyiDP_gaussianMechanism_iff` and `isLeast_isRenyiDP_gaussianMechanism`.
   - Multi-order RDP `forall_isRenyiDP_gaussianMechanism_iff` over nonempty collections of orders.
   - Exact zCDP `isZCDP_gaussianMechanism_iff` and `isLeast_isZCDP_gaussianMechanism`.
3. **Exact univariate & multivariate Gaussian trade-off and GDP**:
   - Closed form of `gaussianTradeOff` (`gaussianTradeOff_zero`, `gaussianTradeOff_one`,
     `gaussianTradeOff_eq_cdf`) via the 1D Neyman–Pearson optimality inequality.
   - Multivariate equal-covariance trade-off `tradeOff_multivariateGaussian_same_cov`, exact GDP
     equivalence `isGDP_gaussianMechanism_iff`, and `isLeast_isGDP_gaussianMechanism`.
4. **Ideal diffusion denoiser instantiations**:
   - Add/remove, two-point, replacement, and uniform-over-query instantiations for
     `idealDenoiserMechanism`.

## Main declarations

* `Papers.«arxiv-2610.28991».rhoStar`, `Papers.«arxiv-2610.28991».rhoStar_nonneg`,
  `Papers.«arxiv-2610.28991».rhoStar_closed_hull_eq`,
  `Papers.«arxiv-2610.28991».rhoStar_addRemoveSensitivitySet_eq_twoPointShift`.
* `Papers.«arxiv-2610.28991».isRenyiDP_gaussianMechanism_of_subset`,
  `Papers.«arxiv-2610.28991».isRenyiDP_gaussianMechanism_iff`,
  `Papers.«arxiv-2610.28991».isLeast_isRenyiDP_gaussianMechanism`,
  `Papers.«arxiv-2610.28991».forall_isRenyiDP_gaussianMechanism_iff`,
  `Papers.«arxiv-2610.28991».isZCDP_gaussianMechanism_iff`,
  `Papers.«arxiv-2610.28991».isLeast_isZCDP_gaussianMechanism`.
* `Papers.«arxiv-2610.28991».gaussianTradeOff_zero`,
  `Papers.«arxiv-2610.28991».gaussianTradeOff_one`,
  `Papers.«arxiv-2610.28991».gaussianTradeOff_eq_cdf`,
  `Papers.«arxiv-2610.28991».tradeOff_multivariateGaussian_same_cov`,
  `Papers.«arxiv-2610.28991».isGDP_gaussianMechanism_iff`,
  `Papers.«arxiv-2610.28991».isLeast_isGDP_gaussianMechanism`.
* `Papers.«arxiv-2610.28991».isRenyiDP_idealDenoiserMechanism_addRemove_iff`,
  `Papers.«arxiv-2610.28991».isZCDP_idealDenoiserMechanism_addRemove_iff`,
  `Papers.«arxiv-2610.28991».isGDP_idealDenoiserMechanism_addRemove_iff`,
  `Papers.«arxiv-2610.28991».isRenyiDP_idealDenoiserMechanism_replacement_iff`,
  `Papers.«arxiv-2610.28991».forall_query_isRenyiDP_idealDenoiserMechanism_addRemove_iff`.

## Source correspondence

* Section 4 (`\label{sec:renyi-dp}`, `\label{thm:rdp}`, `\label{eq:rdpcurve}`):
  `rhoStar`, `isRenyiDP_gaussianMechanism_iff`, `forall_isRenyiDP_gaussianMechanism_iff`,
  `isZCDP_gaussianMechanism_iff`, `tradeOff_multivariateGaussian_same_cov`,
  `isGDP_gaussianMechanism_iff`, and `idealDenoiserMechanism` instantiations.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2610_28991

/-! ### 1. Worst-case Mahalanobis sensitivity `rhoStar` and hull invariance -/

section RhoStar

variable {d : ℕ}

/-- Worst-case Mahalanobis sensitivity $\rho_*(S) = \sup_{s \in \mathcal{S}}
s^{\mathsf{T}} S^{-1} s$ for covariance matrix `S` and sensitivity set `𝒮`. -/
noncomputable def rhoStar (S : Matrix (Fin d) (Fin d) ℝ)
    (𝒮 : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮)

/-- Definitional unfolding of `rhoStar`. -/
lemma rhoStar_def (S : Matrix (Fin d) (Fin d) ℝ)
    (𝒮 : Set (EuclideanSpace ℝ (Fin d))) :
    rhoStar S 𝒮 = sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮) := (rfl)

@[simp, grind =]
lemma rhoStar_empty (S : Matrix (Fin d) (Fin d) ℝ) :
    rhoStar S (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [rhoStar_def]

private lemma inner_toEuclideanLin_nonneg' {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪v, B.toEuclideanLin v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin (p := 2) (q := 2) B v,
    dotProduct_comm]
  simpa [Matrix.toLin'_apply] using hB.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_inv_neg_sub {S : Matrix (Fin d) (Fin d) ℝ}
    (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪b - a, S⁻¹.toEuclideanLin (b - a)⟫ = ⟪a - b, S⁻¹.toEuclideanLin (a - b)⟫ := by
  rw [show b - a = -(a - b) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- For any positive semidefinite covariance `S`, `0 ≤ rhoStar S 𝒮`. -/
lemma rhoStar_nonneg {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (𝒮 : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ rhoStar S 𝒮 := by
  rw [rhoStar_def]
  exact Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact inner_toEuclideanLin_nonneg' hS.inv s)

/-- Invariance of `rhoStar S` under replacing `𝒮₁` by any set `𝒮₂` with the same closed
symmetric convex hull. -/
theorem rhoStar_closed_hull_eq {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {𝒮₁ 𝒮₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ (𝒮₁ ∪ -𝒮₁)) = closure (convexHull ℝ (𝒮₂ ∪ -𝒮₂))) :
    rhoStar S 𝒮₁ = rhoStar S 𝒮₂ := by
  rw [rhoStar_def, rhoStar_def]
  exact sSup_mahalanobis_eq_of_closure_convexHull_symm_eq hS.inv hclosed

private lemma neg_mem_closure_convexHull_symm {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ closure (convexHull ℝ (𝒮 ∪ -𝒮))) :
    -s ∈ closure (convexHull ℝ (𝒮 ∪ -𝒮)) := by
  have hpre : closure (convexHull ℝ (𝒮 ∪ -𝒮)) ⊆
      Neg.neg ⁻¹' closure (convexHull ℝ (𝒮 ∪ -𝒮)) := by
    refine (isClosed_closure.preimage continuous_neg).closure_subset_iff.mpr fun x hx ↦ ?_
    refine subset_closure ?_
    change -x ∈ convexHull ℝ (𝒮 ∪ -𝒮)
    rw [← Set.mem_neg, ← convexHull_neg,
      show -(𝒮 ∪ -𝒮) = 𝒮 ∪ -𝒮 by ext y; simp [Set.union_comm]]
    exact hx
  exact hpre hs

/-- Mutual containment in closed symmetric convex hulls implies equality of closed symmetric
convex hulls. -/
lemma closure_convexHull_symm_eq_of_subset {𝒮₁ 𝒮₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁₂ : 𝒮₁ ⊆ closure (convexHull ℝ (𝒮₂ ∪ -𝒮₂)))
    (h₂₁ : 𝒮₂ ⊆ closure (convexHull ℝ (𝒮₁ ∪ -𝒮₁))) :
    closure (convexHull ℝ (𝒮₁ ∪ -𝒮₁)) = closure (convexHull ℝ (𝒮₂ ∪ -𝒮₂)) := by
  refine le_antisymm ?_ ?_
  · refine isClosed_closure.closure_subset_iff.mpr
      (convexHull_min ?_ (convex_convexHull ℝ _).closure)
    rintro s (hs | hs)
    · exact h₁₂ hs
    · simpa using neg_mem_closure_convexHull_symm (h₁₂ (Set.mem_neg.mp hs))
  · refine isClosed_closure.closure_subset_iff.mpr
      (convexHull_min ?_ (convex_convexHull ℝ _).closure)
    rintro s (hs | hs)
    · exact h₂₁ hs
    · simpa using neg_mem_closure_convexHull_symm (h₂₁ (Set.mem_neg.mp hs))

private lemma image_mahalanobis_union_neg (B : Matrix (Fin d) (Fin d) ℝ)
    (𝒮 : Set (EuclideanSpace ℝ (Fin d))) :
    (fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' (𝒮 ∪ -𝒮) =
      (fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' 𝒮 := by
  ext y
  simp only [Set.mem_image, Set.mem_union, Set.mem_neg]
  exact ⟨by rintro ⟨v, hv | hv, rfl⟩; exacts [⟨v, hv, rfl⟩, ⟨-v, hv, by simp⟩],
    by rintro ⟨v, hv, rfl⟩; exact ⟨v, Or.inl hv, rfl⟩⟩

private lemma bddAbove_mahalanobis_closure_convexHull_symm {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' 𝒮)) :
    BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' closure (convexHull ℝ (𝒮 ∪ -𝒮))) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ ⟪s, B.toEuclideanLin s⟫
  have hq_cont : Continuous q :=
    continuous_id.inner B.toEuclideanLin.toContinuousLinearMap.continuous
  have hbdd_conv : BddAbove (q '' convexHull ℝ (𝒮 ∪ -𝒮)) :=
    ((convexOn_inner_toEuclideanLin hB).subset (Set.subset_univ _)
      (convex_convexHull ℝ _)).bddAbove_convexHull (subset_convexHull ℝ _)
      (by rwa [image_mahalanobis_union_neg])
  rcases hbdd_conv with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact
    ((isClosed_Iic.preimage hq_cont).closure_subset_iff.mpr fun a ha ↦ hM ⟨a, ha, rfl⟩) hs⟩

/-- Transfer of `BddAbove` for Mahalanobis quadratic forms across sets with equal closed
symmetric convex hulls. -/
lemma bddAbove_mahalanobis_of_closure_convexHull_symm_eq {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) {𝒮₁ 𝒮₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ (𝒮₁ ∪ -𝒮₁)) = closure (convexHull ℝ (𝒮₂ ∪ -𝒮₂)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' 𝒮₂)) :
    BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' 𝒮₁) := by
  have hbdd_cl := bddAbove_mahalanobis_closure_convexHull_symm hB hbdd
  rw [← hclosed] at hbdd_cl
  exact hbdd_cl.mono (Set.image_mono
    (Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _ |>.trans subset_closure)))

private lemma mahalanobis_le_rhoStar_of_mem_closure_convexHull_symm
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ closure (convexHull ℝ (𝒮 ∪ -𝒮))) :
    ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ rhoStar S 𝒮 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, S⁻¹.toEuclideanLin v⟫
  have hq_cont : Continuous q :=
    continuous_id.inner S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  have heq : sSup (q '' closure (convexHull ℝ (𝒮 ∪ -𝒮))) = rhoStar S 𝒮 := by
    rw [rhoStar_def, sSup_image_closure_of_continuous _ hq_cont, sSup_image_convexHull _
      ((convexOn_inner_toEuclideanLin hS.inv).subset (Set.subset_univ _)
        (convex_convexHull ℝ _)), image_mahalanobis_union_neg]
  rw [← heq]
  exact le_csSup (bddAbove_mahalanobis_closure_convexHull_symm hS.inv hbdd) ⟨s, hs, rfl⟩

/-- Any element `s ∈ 𝒮` satisfies `⟪s, S⁻¹ s⟫ ≤ rhoStar S 𝒮` when the Mahalanobis set is
bounded above. -/
lemma inner_inv_le_rhoStar {S : Matrix (Fin d) (Fin d) ℝ}
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : BddAbove ((fun v ↦ ⟪v, S⁻¹.toEuclideanLin v⟫) '' 𝒮))
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ 𝒮) :
    ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ rhoStar S 𝒮 := by
  rw [rhoStar_def]
  exact le_csSup hbdd ⟨s, hs, rfl⟩

/-- Equivalence of `rhoStar S` on `addRemoveSensitivitySet σ g K` and on two-record shifts
`twoPointShift σ g x y` (`x, y ∈ K`). -/
theorem rhoStar_addRemoveSensitivitySet_eq_twoPointShift (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d)))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    rhoStar S (addRemoveSensitivitySet σ g K) =
      rhoStar S {t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y} := by
  rw [rhoStar_def, rhoStar_def, sSup_mahalanobis_addRemoveSensitivitySet_eq σ g K hS]
  congr 1; ext val
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨twoPointShift σ g x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩,
    by rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩⟩

/-- Replacement Mahalanobis sensitivity is at most four times add/remove Mahalanobis sensitivity.
-/
theorem rhoStar_replacementSensitivitySet_le (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' addRemoveSensitivitySet σ g K)) :
    rhoStar S (replacementSensitivitySet σ g K) ≤
      4 * rhoStar S (addRemoveSensitivitySet σ g K) := by
  rw [rhoStar_def]
  rcases (replacementSensitivitySet σ g K).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    exact mul_nonneg (by norm_num) (rhoStar_nonneg hS _)
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact replacementSensitivitySet_mahalanobis_le σ g K hS
      (fun v hv ↦ inner_inv_le_rhoStar hbdd hv) s hs

end RhoStar

/-! ### 2. Exact Gaussian mechanism RDP curve and zCDP (`\label{thm:rdp}`, `\label{eq:rdpcurve}`)
-/

section GaussianRDPAndZCDP

variable {d : ℕ} {𝒟 : Type*}

/-- Soundness direction of the Gaussian mechanism RDP curve: if every neighboring mean difference
`μ D - μ D'` lies in the closed symmetric convex hull of `𝒮`, then any budget
`ε ≥ (α / 2) * rhoStar S 𝒮` (`α > 0`) implies `(α, ε)`-RDP. -/
theorem isRenyiDP_gaussianMechanism_of_subset (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮₀ 𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hdiff : ∀ D D', adj D D' → ∃ s ∈ 𝒮₀, μ D - μ D' = s)
    (hsub : 𝒮₀ ⊆ closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {α ε : ℝ} (hα : 0 < α) (hε : (α / 2) * rhoStar S 𝒮 ≤ ε) :
    IsRenyiDP (fun D ↦ multivariateGaussian (μ D) S) adj α ε := by
  rw [isRenyiDP_iff]
  intro D D' hadj
  obtain ⟨s, hs₀, hs_eq⟩ := hdiff D D' hadj
  have hquad_neg : ⟪μ D' - μ D, S⁻¹.toEuclideanLin (μ D' - μ D)⟫ =
      ⟪s, S⁻¹.toEuclideanLin s⟫ := by rw [inner_inv_neg_sub, hs_eq]
  rw [renyiDiv_multivariateGaussian_same_cov (μ D) (μ D') hS hα, hquad_neg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs_le := mahalanobis_le_rhoStar_of_mem_closure_convexHull_symm hS.posSemidef hbdd (hsub hs₀)
  calc
    α * ⟪s, S⁻¹.toEuclideanLin s⟫ / 2 = (α / 2) * ⟪s, S⁻¹.toEuclideanLin s⟫ := by ring
    _ ≤ (α / 2) * rhoStar S 𝒮 := mul_le_mul_of_nonneg_left hs_le (by positivity)
    _ ≤ ε := hε

/-- **Exact Gaussian mechanism RDP curve (`\label{thm:rdp}`, `\label{eq:rdpcurve}`)**: when `𝒮`
has the same closed symmetric convex hull as `{μ D - μ D' | adj D D'}` and bounded Mahalanobis
supremum, `(α, ε)`-RDP (`α > 0`, `0 ≤ ε`) holds if and only if `(α / 2) * rhoStar S 𝒮 ≤ ε`. -/
theorem isRenyiDP_gaussianMechanism_iff (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (fun D ↦ multivariateGaussian (μ D) S) adj α ε ↔
      (α / 2) * rhoStar S 𝒮 ≤ ε := by
  let 𝒮_diff : Set (EuclideanSpace ℝ (Fin d)) := {s | ∃ D D', adj D D' ∧ s = μ D - μ D'}
  have hrho_eq : rhoStar S 𝒮 = rhoStar S 𝒮_diff :=
    rhoStar_closed_hull_eq hS.posSemidef hclosed.symm
  constructor
  · intro hRDP
    rw [hrho_eq, rhoStar_def]
    have hmul : (α / 2) * sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮_diff) ≤ ε ↔
        sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮_diff) ≤ 2 * ε / α := by
      rw [le_div_iff₀ hα]; constructor <;> intro h <;> linarith
    rw [hmul]
    rcases 𝒮_diff.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.image_empty, Real.sSup_empty]; positivity
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨s, ⟨D, D', hadj, rfl⟩, rfl⟩
      have hdiv := hRDP D D' hadj
      rw [renyiDiv_multivariateGaussian_same_cov (μ D) (μ D') hS hα, inner_inv_neg_sub] at hdiv
      have hreal := (ENNReal.ofReal_le_ofReal_iff hε).mp hdiv
      rw [le_div_iff₀ hα]; linarith
  · intro hle
    refine isRenyiDP_gaussianMechanism_of_subset μ adj hS
      (𝒮₀ := 𝒮_diff) (fun D D' hadj ↦ ⟨μ D - μ D', ⟨D, D', hadj, rfl⟩, rfl⟩) ?_ hbdd hα hle
    rw [← hclosed]
    exact Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _ |>.trans subset_closure)

/-- Minimum valid RDP parameter at order `α > 0`: `(α / 2) * rhoStar S 𝒮`. -/
theorem isLeast_isRenyiDP_gaussianMechanism (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {α : ℝ} (hα : 0 < α) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ IsRenyiDP (fun D ↦ multivariateGaussian (μ D) S) adj α ε}
      ((α / 2) * rhoStar S 𝒮) := by
  have hnn : 0 ≤ (α / 2) * rhoStar S 𝒮 :=
    mul_nonneg (by positivity) (rhoStar_nonneg hS.posSemidef 𝒮)
  refine ⟨⟨hnn, (isRenyiDP_gaussianMechanism_iff μ adj hS hclosed hbdd hα hnn).mpr le_rfl⟩, ?_⟩
  rintro ε ⟨hε0, hRDP⟩
  exact (isRenyiDP_gaussianMechanism_iff μ adj hS hclosed hbdd hα hε0).mp hRDP

/-- Multi-order RDP equivalence (`\label{thm:rdp}`): satisfying a family of `(α, ε_α α)`-RDP
budgets over a nonempty collection `𝒜` of positive orders is equivalent to
`rhoStar S 𝒮 ≤ sInf ((fun α ↦ 2 * ε_α α / α) '' 𝒜)`. -/
theorem forall_isRenyiDP_gaussianMechanism_iff (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {𝒜 : Set ℝ} (h𝒜ne : 𝒜.Nonempty) (h𝒜pos : ∀ α ∈ 𝒜, 0 < α)
    {ε_α : ℝ → ℝ} (hε : ∀ α ∈ 𝒜, 0 ≤ ε_α α) :
    (∀ α ∈ 𝒜, IsRenyiDP (fun D ↦ multivariateGaussian (μ D) S) adj α (ε_α α)) ↔
      rhoStar S 𝒮 ≤ sInf ((fun α ↦ 2 * ε_α α / α) '' 𝒜) := by
  have hbdd_below : BddBelow ((fun α ↦ 2 * ε_α α / α) '' 𝒜) :=
    ⟨0, by rintro _ ⟨α, hα, rfl⟩
           exact div_nonneg (mul_nonneg (by norm_num) (hε α hα)) (h𝒜pos α hα).le⟩
  rw [le_csInf_iff hbdd_below (h𝒜ne.image _)]
  constructor
  · rintro hAll _ ⟨α, hα, rfl⟩
    have hle := (isRenyiDP_gaussianMechanism_iff μ adj hS hclosed hbdd
      (h𝒜pos α hα) (hε α hα)).mp (hAll α hα)
    rw [le_div_iff₀ (h𝒜pos α hα)]; linarith
  · intro hAll α hα
    rw [isRenyiDP_gaussianMechanism_iff μ adj hS hclosed hbdd (h𝒜pos α hα) (hε α hα)]
    have hle := hAll (2 * ε_α α / α) ⟨α, hα, rfl⟩
    rw [le_div_iff₀ (h𝒜pos α hα)] at hle; linarith

/-- **Exact Gaussian zCDP characterization (`\label{thm:rdp}`)**: for `0 ≤ ρ`, `ρ`-zCDP holds
if and only if `rhoStar S 𝒮 / 2 ≤ ρ`. -/
theorem isZCDP_gaussianMechanism_iff (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsZCDP (fun D ↦ multivariateGaussian (μ D) S) adj ρ ↔ rhoStar S 𝒮 / 2 ≤ ρ := by
  rw [isZCDP_iff]
  constructor
  · intro hz
    have h2 := (isRenyiDP_gaussianMechanism_iff μ adj hS hclosed hbdd
      zero_lt_two (mul_nonneg hρ zero_le_two)).mp (hz 2 one_lt_two)
    linarith
  · intro hle α hα
    have hα0 : 0 < α := zero_lt_one.trans hα
    rw [isRenyiDP_gaussianMechanism_iff μ adj hS hclosed hbdd hα0 (mul_nonneg hρ hα0.le)]
    nlinarith

/-- Smallest valid zCDP parameter (`\label{thm:rdp}`): `rhoStar S 𝒮 / 2`. -/
theorem isLeast_isZCDP_gaussianMechanism (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮)) :
    IsLeast {ρ : ℝ | 0 ≤ ρ ∧ IsZCDP (fun D ↦ multivariateGaussian (μ D) S) adj ρ}
      (rhoStar S 𝒮 / 2) := by
  have hnn : 0 ≤ rhoStar S 𝒮 / 2 := div_nonneg (rhoStar_nonneg hS.posSemidef 𝒮) (by norm_num)
  refine ⟨⟨hnn, (isZCDP_gaussianMechanism_iff μ adj hS hclosed hbdd hnn).mpr le_rfl⟩, ?_⟩
  rintro ρ ⟨hρ0, hz⟩
  exact (isZCDP_gaussianMechanism_iff μ adj hS hclosed hbdd hρ0).mp hz

end GaussianRDPAndZCDP

/-! ### 3. Exact Gaussian trade-off and Gaussian DP (`\label{thm:rdp}`) -/

section GaussianTradeOffAndGDP

variable {d : ℕ} {𝒟 : Type*}

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφm : Measurable φ)
    (hφb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) : Integrable φ μ :=
  Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ by
    rw [Real.norm_of_nonneg (hφb x).1]; exact (hφb x).2)

private lemma integral_le_one_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφm : Measurable φ)
    (hφb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, φ x ∂μ ≤ 1 := by
  calc ∫ x, φ x ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (integrable_of_mem_Icc μ hφm hφb) (integrable_const 1) fun x ↦ (hφb x).2
    _ = 1 := by simp

private lemma tradeOff_bddBelow {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure Q] (α : ℝ) :
    BddBelow {t : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x, φ x ∂P) ≤ α ∧ t = 1 - ∫ x, φ x ∂Q} :=
  ⟨0, by rintro _ ⟨φ, hφm, hφb, _, rfl⟩; linarith [integral_le_one_of_mem_Icc Q hφm hφb]⟩

private lemma tradeOff_nonempty {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) {α : ℝ} (hα : 0 ≤ α) :
    {t : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x, φ x ∂P) ≤ α ∧ t = 1 - ∫ x, φ x ∂Q}.Nonempty :=
  ⟨1, fun _ ↦ 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hα, by simp⟩

/-- Self trade-off of any probability measure at level `α ∈ [0, 1]` equals `1 - α`. -/
theorem tradeOff_self_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    tradeOff P P α = 1 - α := by
  rw [tradeOff_def]
  refine le_antisymm (csInf_le (tradeOff_bddBelow P P α)
    ⟨fun _ ↦ α, measurable_const, fun _ ↦ hα, by simp, by simp⟩) ?_
  refine le_csInf (tradeOff_nonempty P P hα.1) ?_
  rintro _ ⟨φ, _, _, hle, rfl⟩
  linarith

/-- Level-`0` trade-off when `Q ≪ P` equals `1`. -/
theorem tradeOff_zero_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    tradeOff P Q 0 = 1 := by
  rw [tradeOff_def]
  refine le_antisymm (csInf_le (tradeOff_bddBelow P Q 0)
    ⟨fun _ ↦ 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩) ?_
  refine le_csInf (tradeOff_nonempty P Q le_rfl) ?_
  rintro _ ⟨φ, hφm, hφb, hle, rfl⟩
  have hnn : 0 ≤ᵐ[P] φ := ae_of_all P fun x ↦ (hφb x).1
  have h0 : ∫ x, φ x ∂P = 0 := le_antisymm hle (integral_nonneg_of_ae hnn)
  have haeQ : φ =ᵐ[Q] 0 := hQP.ae_eq ((integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_of_mem_Icc P hφm hφb)).mp h0)
  have hQ0 : ∫ x, φ x ∂Q = 0 := by
    rw [integral_congr_ae haeQ]
    simp
  rw [hQ0, sub_zero]

/-- Level-`1` trade-off between any two probability measures equals `0`. -/
theorem tradeOff_one {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tradeOff P Q 1 = 0 := by
  rw [tradeOff_def]
  refine le_antisymm (csInf_le (tradeOff_bddBelow P Q 1)
    ⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp, by simp⟩) ?_
  refine le_csInf (tradeOff_nonempty P Q zero_le_one) ?_
  rintro _ ⟨φ, hφm, hφb, _, rfl⟩
  linarith [integral_le_one_of_mem_Icc Q hφm hφb]

/-- Data-processing inequality for `tradeOff`: any measurable post-processing `f` cannot decrease
Type II error (`tradeOff P Q α ≤ tradeOff (P.map f) (Q.map f) α`). -/
theorem tradeOff_map_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P Q : Measure Ω₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω₁ → Ω₂} (hf : Measurable f) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff P Q α ≤ tradeOff (P.map f) (Q.map f) α := by
  rw [tradeOff_def, tradeOff_def]
  refine csInf_le_csInf (tradeOff_bddBelow P Q α) (tradeOff_nonempty (P.map f) (Q.map f) hα) ?_
  rintro t ⟨ψ, hψm, hψb, hψ_le, rfl⟩
  refine ⟨ψ ∘ f, hψm.comp hf, fun x ↦ hψb (f x), ?_, ?_⟩
  · have hm := integral_map hf.aemeasurable
      (integrable_of_mem_Icc (P.map f) hψm hψb).aestronglyMeasurable
    simpa [Function.comp_def, hm] using hψ_le
  · have hm := integral_map hf.aemeasurable
      (integrable_of_mem_Icc (Q.map f) hψm hψb).aestronglyMeasurable
    simp only [Function.comp_def]
    rw [hm]

/-- Invariance of `tradeOff` under measurable equivalences. -/
theorem tradeOff_map_measurableEquiv {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P Q : Measure Ω₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (e : Ω₁ ≃ᵐ Ω₂) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff (P.map e) (Q.map e) α = tradeOff P Q α := by
  refine le_antisymm ?_ (tradeOff_map_le P Q e.measurable hα)
  have h1 := tradeOff_map_le (P.map e) (Q.map e) e.symm.measurable hα
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using h1

/-- Exact value of `gaussianTradeOff μ 0`: `1`. -/
@[simp, grind =]
theorem gaussianTradeOff_zero (μ : ℝ) : gaussianTradeOff μ 0 = 1 := by
  rw [gaussianTradeOff_def]
  exact tradeOff_zero_of_ac ((gaussianReal_absolutelyContinuous μ one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero))

/-- Exact value of `gaussianTradeOff μ 1`: `0`. -/
@[simp, grind =]
theorem gaussianTradeOff_one (μ : ℝ) : gaussianTradeOff μ 1 = 0 := by
  rw [gaussianTradeOff_def]
  exact tradeOff_one (gaussianReal 0 1) (gaussianReal μ 1)

private lemma neymanPearson_withDensity_le {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {P Q : Measure Ω} {p q : Ω → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p μ₀)
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μ₀)
    (hP : P = μ₀.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hQ : Q = μ₀.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    {φ₀ φ : Ω → ℝ} (hφ₀m : Measurable φ₀) (hφ₀b : ∀ x, φ₀ x ∈ Set.Icc 0 1)
    (hφm : Measurable φ) (hφb : ∀ x, φ x ∈ Set.Icc 0 1) {k : ℝ}
    (hpt : ∀ x, 0 ≤ (φ₀ x - φ x) * (q x - k * p x)) :
    ∫ x, φ x ∂Q - k * ∫ x, φ x ∂P ≤ ∫ x, φ₀ x ∂Q - k * ∫ x, φ₀ x ∂P := by
  have hint : ∀ ψ f, Measurable ψ → (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) → Measurable f →
      (∀ x, 0 ≤ f x) → Integrable f μ₀ → Integrable (fun x ↦ ψ x * f x) μ₀ :=
    fun ψ f hψm hψb hfm hfnn hfint ↦ hfint.mono' (hψm.mul hfm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hψb x).1, Real.norm_of_nonneg (hfnn x)]
        exact mul_le_of_le_one_left (hfnn x) (hψb x).2)
  have hwd : ∀ ψ f M, Measurable ψ → Measurable f → (∀ x, 0 ≤ f x) →
      M = μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x)) →
      ∫ x, ψ x * f x ∂μ₀ = ∫ x, ψ x ∂M := fun ψ f M _ hfm hfnn hM ↦ by
    let fd : Ω → ℝ≥0 := fun x ↦ ⟨f x, hfnn x⟩
    have hM' : M = μ₀.withDensity (fun x ↦ (fd x : ℝ≥0∞)) := by
      rw [hM]; congr 1; ext x
      change ENNReal.ofReal (fd x : ℝ) = (fd x : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hM', integral_withDensity_eq_integral_smul hfm.subtype_mk]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ψ x * (fd x : ℝ) = (fd x : ℝ) • ψ x; rw [smul_eq_mul, mul_comm]
  have h1 := hint φ₀ q hφ₀m hφ₀b hq_meas hq_nn hq_int
  have h2 := hint φ q hφm hφb hq_meas hq_nn hq_int
  have h3 := (hint φ₀ p hφ₀m hφ₀b hp_meas hp_nn hp_int).const_mul k
  have h4 := (hint φ p hφm hφb hp_meas hp_nn hp_int).const_mul k
  have hsplit : (fun x ↦ (φ₀ x - φ x) * (q x - k * p x)) =
      fun x ↦ (φ₀ x * q x - φ x * q x) - (k * (φ₀ x * p x) - k * (φ x * p x)) := by
    ext x; ring
  have hdiff : 0 ≤ ∫ x, (φ₀ x - φ x) * (q x - k * p x) ∂μ₀ := integral_nonneg hpt
  have hsub0 := integral_sub (h1.sub h2) (h3.sub h4)
  have hsub1 := integral_sub h1 h2
  have hsub2 := integral_sub h3 h4
  rw [hsplit] at hdiff
  change 0 ≤ ∫ x, ((fun y ↦ φ₀ y * q y) - (fun y ↦ φ y * q y)) x -
    ((fun y ↦ k * (φ₀ y * p y)) - (fun y ↦ k * (φ y * p y))) x ∂μ₀ at hdiff
  rw [hsub0] at hdiff
  change 0 ≤ (∫ x, (fun y ↦ φ₀ y * q y) x - (fun y ↦ φ y * q y) x ∂μ₀) -
    ∫ x, (fun y ↦ k * (φ₀ y * p y)) x - (fun y ↦ k * (φ y * p y)) x ∂μ₀ at hdiff
  rw [hsub1, hsub2, integral_const_mul, integral_const_mul,
    hwd φ₀ q Q hφ₀m hq_meas hq_nn hQ, hwd φ q Q hφm hq_meas hq_nn hQ,
    hwd φ₀ p P hφ₀m hp_meas hp_nn hP, hwd φ p P hφm hp_meas hp_nn hP] at hdiff
  linarith

private lemma gaussianTradeOff_threshold_eval (μ α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c := √2 * Real.erfInv (1 - 2 * α)
    let φ₀ : ℝ → ℝ := Set.indicator (Set.Ioi c) (fun _ ↦ 1)
    (∫ x, φ₀ x ∂gaussianReal 0 1) = α ∧
    1 - (∫ x, φ₀ x ∂gaussianReal μ 1) =
      cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * α) - μ) := by
  intro c φ₀
  have h12α : 1 - 2 * α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hP0 : (∫ x, φ₀ x ∂gaussianReal 0 1) = α := by
    rw [show φ₀ = (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero c, zero_sub, NNReal.coe_one,
      Real.sqrt_one, div_one, cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one]
    have hdiv : c / √2 = Real.erfInv (1 - 2 * α) := by dsimp [c]; field_simp
    rw [hdiv, Real.erf_erfInv h12α]; ring
  have hQ0 : 1 - (∫ x, φ₀ x ∂gaussianReal μ 1) = cdf (gaussianReal 0 1) (c - μ) := by
    rw [show φ₀ = (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_Ioi_gaussianReal_eq_cdf μ one_ne_zero c, NNReal.coe_one, Real.sqrt_one,
      div_one, ← cdf_gaussianReal_zero_one_neg]
    ring_nf
  exact ⟨hP0, hQ0⟩

private lemma gaussianReal_eq_withDensity_real (m : ℝ) :
    gaussianReal m 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal m 1 x)) := by
  rw [gaussianReal_of_var_ne_zero m one_ne_zero]; rfl

private lemma multivariateGaussian_one_eq_withDensity_real (m : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal m 1 y)) := by
  simpa [multivariateGaussianPDF_def] using
    multivariateGaussian_eq_withDensity Matrix.PosDef.one m

private lemma integrable_multivariateGaussianPDFReal_one (m : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ multivariateGaussianPDFReal m 1 y) volume :=
  integrable_of_eq_withDensity (multivariateGaussian_one_eq_withDensity_real m)
    (measurable_multivariateGaussianPDFReal m 1).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m 1))

/-- **Exact 1D Gaussian trade-off formula (`\label{thm:rdp}`)**: for `0 ≤ μ` and `α ∈ (0, 1)`,
`gaussianTradeOff μ α = cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * α) - μ)`. -/
theorem gaussianTradeOff_eq_cdf {μ α : ℝ} (hμ : 0 ≤ μ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianTradeOff μ α = cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * α) - μ) := by
  let c : ℝ := √2 * Real.erfInv (1 - 2 * α)
  let φ₀ : ℝ → ℝ := Set.indicator (Set.Ioi c) (fun _ ↦ 1)
  have hφ₀m : Measurable φ₀ := measurable_const.indicator measurableSet_Ioi
  have hφ₀b : ∀ x, φ₀ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ Set.Ioi c <;> simp [φ₀, hx]
  obtain ⟨hP0, hQ0⟩ := gaussianTradeOff_threshold_eval μ α hα
  rw [gaussianTradeOff_def, tradeOff_def]
  refine le_antisymm (csInf_le (tradeOff_bddBelow (gaussianReal 0 1) (gaussianReal μ 1) α)
    ⟨φ₀, hφ₀m, hφ₀b, hP0.le, hQ0.symm⟩) ?_
  refine le_csInf (tradeOff_nonempty (gaussianReal 0 1) (gaussianReal μ 1) hα.1.le) ?_
  rintro _ ⟨φ, hφm, hφb, hP_le, rfl⟩
  let k : ℝ := Real.exp (μ * c - μ ^ 2 / 2)
  have hnp := neymanPearson_withDensity_le (measurable_gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (integrable_gaussianPDFReal 0 1)
    (measurable_gaussianPDFReal μ 1) (gaussianPDFReal_nonneg μ 1) (integrable_gaussianPDFReal μ 1)
    (gaussianReal_eq_withDensity_real 0) (gaussianReal_eq_withDensity_real μ)
    hφ₀m hφ₀b hφm hφb (k := k) fun x ↦ by
      have hrat : gaussianPDFReal μ 1 x - k * gaussianPDFReal 0 1 x =
          k * gaussianPDFReal 0 1 x * (Real.exp (μ * (x - c)) - 1) := by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        have hexp : Real.exp (-(x - μ) ^ 2 / 2) =
            k * Real.exp (-x ^ 2 / 2) * Real.exp (μ * (x - c)) := by
          dsimp [k]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hrat]
      have hkp : 0 < k * gaussianPDFReal 0 1 x :=
        mul_pos (Real.exp_pos _) (gaussianPDFReal_pos 0 1 x one_ne_zero)
      by_cases hx : c < x
      · exact mul_nonneg (by simp [φ₀, hx]; linarith [(hφb x).2])
          (mul_nonneg hkp.le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hμ (sub_pos.mpr hx).le))))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by simp [φ₀, show ¬ x ∈ Set.Ioi c from hx]; linarith [(hφb x).1])
          (mul_nonpos_of_nonneg_of_nonpos hkp.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr (not_lt.mp hx))))))
  have hPdiff : 0 ≤ k * ((∫ x, φ₀ x ∂gaussianReal 0 1) - ∫ x, φ x ∂gaussianReal 0 1) :=
    mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith [hQ0]

/-- Evaluation of `gaussianTradeOff μ (1 / 2)` for `0 ≤ μ`: `cdf (gaussianReal 0 1) (-μ)`. -/
theorem gaussianTradeOff_half {μ : ℝ} (hμ : 0 ≤ μ) :
    gaussianTradeOff μ (1 / 2) = cdf (gaussianReal 0 1) (-μ) := by
  simpa [Real.erfInv_zero] using gaussianTradeOff_eq_cdf hμ (α := 1 / 2) ⟨by norm_num, by norm_num⟩

/-- Monotonicity of `gaussianTradeOff` in `μ ≥ 0`: larger separation gives smaller trade-off. -/
theorem gaussianTradeOff_antitone_right {μ₁ μ₂ α : ℝ} (hμ₁ : 0 ≤ μ₁) (hle : μ₁ ≤ μ₂)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : gaussianTradeOff μ₂ α ≤ gaussianTradeOff μ₁ α := by
  rcases hα.1.eq_or_lt with rfl | hα0; · simp
  rcases hα.2.eq_or_lt with rfl | hα1; · simp
  rw [gaussianTradeOff_eq_cdf hμ₁ ⟨hα0, hα1⟩, gaussianTradeOff_eq_cdf (hμ₁.trans hle) ⟨hα0, hα1⟩]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by linarith)

/-- Pointwise dominance of `gaussianTradeOff` across all `α ∈ [0, 1]` reduces to `μ₁ ≤ μ₂`
(proved via evaluating at `α = 1 / 2`). -/
theorem gaussianTradeOff_le_iff_le {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, gaussianTradeOff μ₂ α ≤ gaussianTradeOff μ₁ α) ↔ μ₁ ≤ μ₂ := by
  refine ⟨fun h ↦ ?_, fun hle α hα ↦ gaussianTradeOff_antitone_right hμ₁ hle hα⟩
  have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [gaussianTradeOff_half hμ₁, gaussianTradeOff_half hμ₂] at hhalf
  linarith [(strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp hhalf]

private lemma gaussianTradeOff_zero_mean {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    gaussianTradeOff 0 α = 1 - α := by
  rcases hα.1.eq_or_lt with rfl | hα0; · simp
  rcases hα.2.eq_or_lt with rfl | hα1; · simp
  rw [gaussianTradeOff_eq_cdf le_rfl ⟨hα0, hα1⟩, sub_zero, cdf_gaussianReal_zero_one,
    show √2 * Real.erfInv (1 - 2 * α) / √2 = Real.erfInv (1 - 2 * α) by field_simp,
    Real.erf_erfInv ⟨by linarith, by linarith⟩]
  ring

private lemma map_inner_unit_multivariateGaussian
    (m u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun y ↦ ⟪u, y⟫) =
      gaussianReal ⟪u, m⟫ 1 := by
  let L : Matrix Unit (Fin d) ℝ := Matrix.of fun _ i ↦ u i
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin d), (L.toEuclideanLin y) () = ⟪u, y⟫ := fun y ↦ by
    rw [Matrix.ofLp_toLpLin (p := 2) (q := 2) L y, Matrix.toLin'_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial, L]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u.ofLp i) (y.ofLp i)
  have hL_cov : L * (1 : Matrix (Fin d) (Fin d) ℝ) * L.transpose = 1 := by
    rw [Matrix.mul_one]; ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, L]
    have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
    simpa [star_trivial] using h1
  let e : EuclideanSpace ℝ Unit ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Unit → ℝ)).symm.trans (MeasurableEquiv.funUnique Unit ℝ)
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫) =
      e ∘ (fun y ↦ L.toEuclideanLin y + 0) := by
    ext y
    change ⟪u, y⟫ = (L.toEuclideanLin y + 0).ofLp ()
    simp [hL_apply]
  have he_gauss : ∀ a : EuclideanSpace ℝ Unit,
      (multivariateGaussian a (1 : Matrix Unit Unit ℝ)).map e = gaussianReal (a ()) 1 := fun a ↦ by
    rw [multivariateGaussian_one_eq_map_pi a, Measure.map_map e.measurable (by fun_prop)]
    have hcomp2 : (e ∘ WithLp.toLp 2) = fun f : Unit → ℝ ↦ f () := by ext f; rfl
    rw [hcomp2]
    exact (MeasureTheory.measurePreserving_funUnique (gaussianReal (a ()) 1) Unit).map_eq
  rw [hcomp, ← Measure.map_map e.measurable (by fun_prop),
    map_affine_multivariateGaussian m Matrix.PosSemidef.one L 0, add_zero, hL_cov, he_gauss,
    hL_apply]

private lemma tradeOff_multivariateGaussian_one_eq
    (δ : EuclideanSpace ℝ (Fin d)) (hδ : δ ≠ 0) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    tradeOff (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
        (multivariateGaussian δ (1 : Matrix (Fin d) (Fin d) ℝ)) α =
      gaussianTradeOff ‖δ‖ α := by
  let μ : ℝ := ‖δ‖
  have hμ : 0 < μ := norm_pos_iff.mpr hδ
  let u : EuclideanSpace ℝ (Fin d) := μ⁻¹ • δ
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), inv_mul_cancel₀ hμ.ne']
  have hδ_eq : δ = μ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have huδ : ⟪u, δ⟫ = μ := by
    rw [hδ_eq, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  let Q := multivariateGaussian δ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hprojP : P.map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 1 := by
    simpa [P] using map_inner_unit_multivariateGaussian 0 u hu
  have hprojQ : Q.map (fun y ↦ ⟪u, y⟫) = gaussianReal μ 1 := by
    simpa [Q, huδ] using map_inner_unit_multivariateGaussian δ u hu
  have hupper : tradeOff P Q α ≤ gaussianTradeOff μ α := by
    rw [gaussianTradeOff_def, ← hprojP, ← hprojQ]
    exact tradeOff_map_le P Q (by fun_prop) hα.1
  rcases hα.1.eq_or_lt with rfl | hα0
  · refine le_antisymm hupper ?_
    rw [gaussianTradeOff_zero]
    exact (tradeOff_zero_of_ac (multivariateGaussian_absolutelyContinuous_multivariateGaussian
      δ 0 Matrix.PosDef.one Matrix.PosDef.one)).ge
  rcases hα.2.eq_or_lt with rfl | hα1; · simp [tradeOff_one]
  refine le_antisymm hupper ?_
  let c : ℝ := √2 * Real.erfInv (1 - 2 * α)
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if c < ⟪u, y⟫ then 1 else 0
  have hφ₀m : Measurable φ₀ :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  have hφ₀b : ∀ y, φ₀ y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by dsimp [φ₀]; split_ifs <;> norm_num
  have hφ₀_comp : φ₀ = (Set.indicator (Set.Ioi c) (fun _ ↦ (1 : ℝ))) ∘ (fun y ↦ ⟪u, y⟫) := by
    ext y; dsimp [φ₀]; by_cases hy : c < ⟪u, y⟫ <;> simp [hy]
  obtain ⟨h1D_P, h1D_Q⟩ := gaussianTradeOff_threshold_eval μ α ⟨hα0, hα1⟩
  have hint_ind : ∀ m,
      Integrable (Set.indicator (Set.Ioi c) (fun _ ↦ (1 : ℝ))) (gaussianReal m 1) :=
    fun m ↦ integrable_of_mem_Icc _ (measurable_const.indicator measurableSet_Ioi)
      fun t ↦ by by_cases ht : c < t <;> simp [ht]
  have hPφ₀ : ∫ y, φ₀ y ∂P = α := by
    rw [hφ₀_comp]; change ∫ y, (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) ⟪u, y⟫ ∂P = α
    rw [← integral_map (by fun_prop) (hprojP ▸ hint_ind 0).aestronglyMeasurable, hprojP]
    exact h1D_P
  have hQφ₀ : 1 - ∫ y, φ₀ y ∂Q = gaussianTradeOff μ α := by
    rw [hφ₀_comp]; change 1 - ∫ y, (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) ⟪u, y⟫ ∂Q = _
    rw [← integral_map (by fun_prop) (hprojQ ▸ hint_ind μ).aestronglyMeasurable, hprojQ,
      gaussianTradeOff_eq_cdf hμ.le ⟨hα0, hα1⟩]; exact h1D_Q
  rw [tradeOff_def]
  refine le_csInf (tradeOff_nonempty P Q hα.1) ?_
  rintro _ ⟨φ, hφm, hφb, hP_le, rfl⟩
  let k : ℝ := Real.exp (μ * c - μ ^ 2 / 2)
  have hnp := neymanPearson_withDensity_le (measurable_multivariateGaussianPDFReal 0 1)
    (multivariateGaussianPDFReal_nonneg 0 1) (integrable_multivariateGaussianPDFReal_one 0)
    (measurable_multivariateGaussianPDFReal δ 1) (multivariateGaussianPDFReal_nonneg δ 1)
    (integrable_multivariateGaussianPDFReal_one δ)
    (multivariateGaussian_one_eq_withDensity_real 0)
    (multivariateGaussian_one_eq_withDensity_real δ)
    hφ₀m hφ₀b hφm hφb (k := k) fun y ↦ by
      have hlin1 : ∀ z : EuclideanSpace ℝ (Fin d),
          (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin z = z := fun z ↦ by
        ext i; simp
      have hrat : multivariateGaussianPDFReal δ 1 y - k * multivariateGaussianPDFReal 0 1 y =
          k * multivariateGaussianPDFReal 0 1 y * (Real.exp (μ * (⟪u, y⟫ - c)) - 1) := by
        simp only [multivariateGaussianPDFReal_def, Matrix.det_one, Real.one_rpow, mul_one,
          inv_one, sub_zero]
        rw [hlin1, hlin1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have hnorm : ‖y - δ‖ ^ 2 = ‖y‖ ^ 2 - 2 * μ * ⟪u, y⟫ + μ ^ 2 := by
          rw [norm_sub_sq_real, hδ_eq, inner_smul_right, real_inner_comm y u, norm_smul,
            Real.norm_of_nonneg hμ.le, hu, mul_one]; ring
        have hexp : Real.exp (-‖y - δ‖ ^ 2 / 2) =
            k * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (μ * (⟪u, y⟫ - c)) := by
          dsimp [k]; rw [hnorm, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hrat]
      have hkp : 0 < k * multivariateGaussianPDFReal 0 1 y :=
        mul_pos (Real.exp_pos _) (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y)
      by_cases hy : c < ⟪u, y⟫
      · exact mul_nonneg (by simp [φ₀, hy]; linarith [(hφb y).2])
          (mul_nonneg hkp.le (sub_nonneg.mpr
            (Real.one_le_exp (mul_nonneg hμ.le (sub_pos.mpr hy).le))))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by simp [φ₀, hy]; linarith [(hφb y).1])
          (mul_nonpos_of_nonneg_of_nonpos hkp.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr (not_lt.mp hy))))))
  have hPdiff : 0 ≤ k * ((∫ y, φ₀ y ∂P) - ∫ y, φ y ∂P) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [hPφ₀])
  linarith [hQφ₀]

/-- **Exact equal-covariance multivariate Gaussian trade-off (`\label{thm:rdp}`)**: for
positive-definite covariance `S`, means `m₁, m₂`, and `α ∈ [0, 1]`,
`tradeOff (N(m₁, S)) (N(m₂, S)) α = gaussianTradeOff (√⟪m₂ - m₁, S⁻¹(m₂ - m₁)⟫) α`. -/
theorem tradeOff_multivariateGaussian_same_cov (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    tradeOff (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) α =
      gaussianTradeOff (Real.sqrt ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫) α := by
  by_cases hm : m₁ = m₂
  · subst hm; simp [tradeOff_self_eq _ hα, gaussianTradeOff_zero_mean hα]
  obtain ⟨C, hC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (C : Matrix (Fin d) (Fin d) ℝ).toEuclideanCLE C.det_ne_zero
  let eAff : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    L.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight m₁)
  have hmap : ∀ m : EuclideanSpace ℝ (Fin d),
      (multivariateGaussian (L.symm (m - m₁)) (1 : Matrix (Fin d) (Fin d) ℝ)).map eAff =
        multivariateGaussian m S := fun m ↦ by
    have hfun : (eAff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ (C : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x + m₁ := by
      ext x i; simp [eAff, L, Matrix.toEuclideanCLE_apply]
    have hLm : (C : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (L.symm (m - m₁)) + m₁ = m := by
      rw [← Matrix.toEuclideanCLE_apply (C : Matrix (Fin d) (Fin d) ℝ) C.det_ne_zero]
      change L (L.symm (m - m₁)) + m₁ = m; rw [L.apply_symm_apply, sub_add_cancel]
    rw [hfun, map_affine_multivariateGaussian (L.symm (m - m₁)) Matrix.PosSemidef.one
      (C : Matrix (Fin d) (Fin d) ℝ) m₁, Matrix.mul_one, hC, hLm]
  let δ := L.symm (m₂ - m₁)
  have hδ_ne : δ ≠ 0 := fun h0 ↦ hm <|
    (sub_eq_zero.mp (by simpa [δ] using congrArg L h0)).symm
  have hnorm : ‖δ‖ ^ 2 = ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hsymm : δ = (C : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (m₂ - m₁) :=
      Matrix.toEuclideanCLE_symm_apply (C : Matrix (Fin d) (Fin d) ℝ) C.det_ne_zero (m₂ - m₁)
    have hconj : ((C : Matrix (Fin d) (Fin d) ℝ)⁻¹).conjTranspose * 1 *
        (C : Matrix (Fin d) (Fin d) ℝ)⁻¹ = S⁻¹ := by
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hC]
    rw [hsymm, ← hconj,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin (C : Matrix (Fin d) (Fin d) ℝ)⁻¹ 1]
    simp
  rw [← hmap m₁, ← hmap m₂, sub_self, map_zero,
    tradeOff_map_measurableEquiv _ _ eAff hα.1,
    tradeOff_multivariateGaussian_one_eq δ hδ_ne hα, ← hnorm, Real.sqrt_sq (norm_nonneg δ)]

/-- **Exact Gaussian GDP characterization (`\label{thm:rdp}`)**: when `𝒮` has the same closed
symmetric convex hull as `{μ D - μ D' | adj D D'}` and bounded Mahalanobis supremum,
`μ_g`-GDP holds if and only if `Real.sqrt (rhoStar S 𝒮) ≤ μ_g`. -/
theorem isGDP_gaussianMechanism_iff (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮))
    {μ_g : ℝ} :
    IsGDP (fun D ↦ multivariateGaussian (μ D) S) adj μ_g ↔ Real.sqrt (rhoStar S 𝒮) ≤ μ_g := by
  let 𝒮_diff : Set (EuclideanSpace ℝ (Fin d)) := {s | ∃ D D', adj D D' ∧ s = μ D - μ D'}
  have hrho_eq : rhoStar S 𝒮 = rhoStar S 𝒮_diff :=
    rhoStar_closed_hull_eq hS.posSemidef hclosed.symm
  have hbdd_diff : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮_diff) :=
    bddAbove_mahalanobis_of_closure_convexHull_symm_eq hS.inv.posSemidef hclosed hbdd
  rw [isGDP_iff]
  constructor
  · rintro ⟨hμg0, htrade⟩
    rw [hrho_eq, rhoStar_def]
    rcases 𝒮_diff.eq_empty_or_nonempty with hemp | hne
    · simpa [hemp] using hμg0
    · refine Real.sqrt_le_iff.mpr ⟨hμg0, csSup_le (hne.image _) ?_⟩
      rintro _ ⟨s, ⟨D, D', hadj, rfl⟩, rfl⟩
      have hquad_nn := inner_toEuclideanLin_nonneg' hS.posSemidef.inv (μ D - μ D')
      have hiff : ∀ α ∈ Set.Icc (0 : ℝ) 1, gaussianTradeOff μ_g α ≤
          gaussianTradeOff (Real.sqrt ⟪μ D - μ D', S⁻¹.toEuclideanLin (μ D - μ D')⟫) α :=
        fun α hα ↦ by
          have hpair := htrade D D' hadj α hα
          rwa [tradeOff_multivariateGaussian_same_cov (μ D) (μ D') hS hα,
            inner_inv_neg_sub] at hpair
      have hle_sqrt := (gaussianTradeOff_le_iff_le (Real.sqrt_nonneg _) hμg0).mp hiff
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
      rwa [Real.sq_sqrt hquad_nn] at hsq
  · intro hle
    refine ⟨(Real.sqrt_nonneg _).trans hle, fun D D' hadj α hα ↦ ?_⟩
    rw [tradeOff_multivariateGaussian_same_cov (μ D) (μ D') hS hα, inner_inv_neg_sub]
    have hs_le : ⟪μ D - μ D', S⁻¹.toEuclideanLin (μ D - μ D')⟫ ≤ rhoStar S 𝒮 := by
      rw [hrho_eq]; exact inner_inv_le_rhoStar hbdd_diff ⟨D, D', hadj, rfl⟩
    exact gaussianTradeOff_antitone_right (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt hs_le).trans hle) hα

/-- Smallest valid GDP parameter (`\label{thm:rdp}`): `Real.sqrt (rhoStar S 𝒮)`. -/
theorem isLeast_isGDP_gaussianMechanism (μ : 𝒟 → EuclideanSpace ℝ (Fin d))
    (adj : 𝒟 → 𝒟 → Prop) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒮 : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ ({s | ∃ D D', adj D D' ∧ s = μ D - μ D'} ∪
        -{s | ∃ D D', adj D D' ∧ s = μ D - μ D'})) =
      closure (convexHull ℝ (𝒮 ∪ -𝒮)))
    (hbdd : BddAbove ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' 𝒮)) :
    IsLeast {μ_g : ℝ | IsGDP (fun D ↦ multivariateGaussian (μ D) S) adj μ_g}
      (Real.sqrt (rhoStar S 𝒮)) :=
  ⟨(isGDP_gaussianMechanism_iff μ adj hS hclosed hbdd).mpr le_rfl,
    fun _ hGDP ↦ (isGDP_gaussianMechanism_iff μ adj hS hclosed hbdd).mp hGDP⟩

end GaussianTradeOffAndGDP

/-! ### 4. Instantiations for the ideal diffusion denoiser mechanism -/

section IdealDenoiserInstantiations

variable {d : ℕ}

/-- Closed symmetric convex hull equality for `addRemoveSensitivitySet σ g K` and adjacent
posterior mean differences. -/
lemma closure_convexHull_symm_addRemoveSensitivitySet (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) :
    closure (convexHull ℝ
        ({s | ∃ D D', addRemoveAdjacent K D D' ∧ s = posteriorMean σ g D - posteriorMean σ g D'} ∪
          -{s | ∃ D D', addRemoveAdjacent K D D' ∧
            s = posteriorMean σ g D - posteriorMean σ g D'})) =
      closure (convexHull ℝ (addRemoveSensitivitySet σ g K ∪ -addRemoveSensitivitySet σ g K)) := by
  rw [addRemoveSensitivitySet_eq_image_adjacent]

/-- Closed symmetric convex hull equality for `replacementSensitivitySet σ g K` and replacement
adjacent posterior mean differences. -/
lemma closure_convexHull_symm_replacementSensitivitySet (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) :
    closure (convexHull ℝ
        ({s | ∃ D D', replacementAdjacent K D D' ∧
            s = posteriorMean σ g D - posteriorMean σ g D'} ∪
          -{s | ∃ D D', replacementAdjacent K D D' ∧
            s = posteriorMean σ g D - posteriorMean σ g D'})) =
      closure (convexHull ℝ
        (replacementSensitivitySet σ g K ∪ -replacementSensitivitySet σ g K)) := by
  rw [replacementSensitivitySet_eq_image_adjacent]

/-- Exact single-order RDP characterization for `idealDenoiserMechanism` under add/remove
adjacency, expressed via `rhoStar S (addRemoveSensitivitySet σ g K)`. -/
theorem isRenyiDP_idealDenoiserMechanism_addRemove_iff (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) α ε ↔
      (α / 2) * rhoStar S (addRemoveSensitivitySet σ g K) ≤ ε :=
  isRenyiDP_gaussianMechanism_iff (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹) hα hε

/-- Exact single-order RDP characterization for `idealDenoiserMechanism` under add/remove
adjacency in terms of two-record shifts `twoPointShift σ g x y`. -/
theorem isRenyiDP_idealDenoiserMechanism_addRemove_twoPoint_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) α ε ↔
      (α / 2) * rhoStar S {t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y} ≤ ε := by
  rw [isRenyiDP_idealDenoiserMechanism_addRemove_iff σ g hK hS hα hε,
    rhoStar_addRemoveSensitivitySet_eq_twoPointShift σ g K hS.posSemidef]

/-- Smallest valid RDP parameter for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem isLeast_isRenyiDP_idealDenoiserMechanism_addRemove (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) α ε}
      ((α / 2) * rhoStar S (addRemoveSensitivitySet σ g K)) :=
  isLeast_isRenyiDP_gaussianMechanism (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹) hα

/-- Multi-order RDP characterization for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem forall_isRenyiDP_idealDenoiserMechanism_addRemove_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒜 : Set ℝ} (h𝒜ne : 𝒜.Nonempty) (h𝒜pos : ∀ α ∈ 𝒜, 0 < α)
    {ε_α : ℝ → ℝ} (hε : ∀ α ∈ 𝒜, 0 ≤ ε_α α) :
    (∀ α ∈ 𝒜, IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) α (ε_α α)) ↔
      rhoStar S (addRemoveSensitivitySet σ g K) ≤ sInf ((fun α ↦ 2 * ε_α α / α) '' 𝒜) :=
  forall_isRenyiDP_gaussianMechanism_iff (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹) h𝒜ne h𝒜pos hε

/-- Exact zCDP characterization for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem isZCDP_idealDenoiserMechanism_addRemove_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsZCDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) ρ ↔
      rhoStar S (addRemoveSensitivitySet σ g K) / 2 ≤ ρ :=
  isZCDP_gaussianMechanism_iff (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹) hρ

/-- Smallest valid zCDP parameter for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem isLeast_isZCDP_idealDenoiserMechanism_addRemove (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsLeast {ρ : ℝ | 0 ≤ ρ ∧ IsZCDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) ρ}
      (rhoStar S (addRemoveSensitivitySet σ g K) / 2) :=
  isLeast_isZCDP_gaussianMechanism (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹)

/-- Exact GDP characterization for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem isGDP_idealDenoiserMechanism_addRemove_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ_g : ℝ) :
    IsGDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) μ_g ↔
      Real.sqrt (rhoStar S (addRemoveSensitivitySet σ g K)) ≤ μ_g :=
  isGDP_gaussianMechanism_iff (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹)

/-- Smallest valid GDP parameter for `idealDenoiserMechanism` under add/remove adjacency. -/
theorem isLeast_isGDP_idealDenoiserMechanism_addRemove (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsLeast {μ_g : ℝ | IsGDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) μ_g}
      (Real.sqrt (rhoStar S (addRemoveSensitivitySet σ g K))) :=
  isLeast_isGDP_gaussianMechanism (posteriorMean σ g) (addRemoveAdjacent K) hS
    (closure_convexHull_symm_addRemoveSensitivitySet σ g K)
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹)

/-- Exact single-order RDP characterization for `idealDenoiserMechanism` under replacement
adjacency. -/
theorem isRenyiDP_idealDenoiserMechanism_replacement_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (idealDenoiserMechanism σ g S) (replacementAdjacent K) α ε ↔
      (α / 2) * rhoStar S (replacementSensitivitySet σ g K) ≤ ε :=
  isRenyiDP_gaussianMechanism_iff (posteriorMean σ g) (replacementAdjacent K) hS
    (closure_convexHull_symm_replacementSensitivitySet σ g K)
    (bddAbove_mahalanobis_replacementSensitivitySet σ g hK S⁻¹) hα hε

/-- Multi-order RDP characterization for `idealDenoiserMechanism` under replacement adjacency. -/
theorem forall_isRenyiDP_idealDenoiserMechanism_replacement_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {𝒜 : Set ℝ} (h𝒜ne : 𝒜.Nonempty) (h𝒜pos : ∀ α ∈ 𝒜, 0 < α)
    {ε_α : ℝ → ℝ} (hε : ∀ α ∈ 𝒜, 0 ≤ ε_α α) :
    (∀ α ∈ 𝒜, IsRenyiDP (idealDenoiserMechanism σ g S) (replacementAdjacent K) α (ε_α α)) ↔
      rhoStar S (replacementSensitivitySet σ g K) ≤ sInf ((fun α ↦ 2 * ε_α α / α) '' 𝒜) :=
  forall_isRenyiDP_gaussianMechanism_iff (posteriorMean σ g) (replacementAdjacent K) hS
    (closure_convexHull_symm_replacementSensitivitySet σ g K)
    (bddAbove_mahalanobis_replacementSensitivitySet σ g hK S⁻¹) h𝒜ne h𝒜pos hε

/-- Exact zCDP characterization for `idealDenoiserMechanism` under replacement adjacency. -/
theorem isZCDP_idealDenoiserMechanism_replacement_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsZCDP (idealDenoiserMechanism σ g S) (replacementAdjacent K) ρ ↔
      rhoStar S (replacementSensitivitySet σ g K) / 2 ≤ ρ :=
  isZCDP_gaussianMechanism_iff (posteriorMean σ g) (replacementAdjacent K) hS
    (closure_convexHull_symm_replacementSensitivitySet σ g K)
    (bddAbove_mahalanobis_replacementSensitivitySet σ g hK S⁻¹) hρ

/-- Exact GDP characterization for `idealDenoiserMechanism` under replacement adjacency. -/
theorem isGDP_idealDenoiserMechanism_replacement_iff (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ_g : ℝ) :
    IsGDP (idealDenoiserMechanism σ g S) (replacementAdjacent K) μ_g ↔
      Real.sqrt (rhoStar S (replacementSensitivitySet σ g K)) ≤ μ_g :=
  isGDP_gaussianMechanism_iff (posteriorMean σ g) (replacementAdjacent K) hS
    (closure_convexHull_symm_replacementSensitivitySet σ g K)
    (bddAbove_mahalanobis_replacementSensitivitySet σ g hK S⁻¹)

/-- Boundedness of `{x - y | x, y ∈ K}` when `K` is bounded. -/
lemma isBounded_diffSet {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K) :
    Bornology.IsBounded {v : EuclideanSpace ℝ (Fin d) | ∃ x ∈ K, ∃ y ∈ K, v = x - y} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨Metric.diam K, by rintro _ ⟨x, hx, y, hy, rfl⟩; rw [Metric.mem_closedBall,
    dist_zero_right, ← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK hx hy⟩

/-- Supremum of `rhoStar S (addRemoveSensitivitySet σ g K)` across all queries `g` equals
`rhoStar S {x - y | x, y ∈ K}` (Corollary 1 / `\label{cor:allqueries}`). -/
theorem iSup_rhoStar_addRemoveSensitivitySet_eq {σ : ℝ} (hσ : σ ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (⨆ g : EuclideanSpace ℝ (Fin d), rhoStar S (addRemoveSensitivitySet σ g K)) =
      rhoStar S {v | ∃ x ∈ K, ∃ y ∈ K, v = x - y} := by
  simp_rw [rhoStar_def]
  rw [iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq hσ K hS]
  congr 1; ext val
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩⟩

private lemma bddAbove_range_rhoStar_addRemove (σ : ℝ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (Set.range fun g : EuclideanSpace ℝ (Fin d) ↦
      rhoStar S (addRemoveSensitivitySet σ g K)) := by
  let T := S⁻¹.toEuclideanLin.toContinuousLinearMap
  refine ⟨max (‖T‖ * Metric.diam K ^ 2) 0, ?_⟩
  rintro _ ⟨g, rfl⟩
  dsimp only
  rw [rhoStar_def]
  rcases (addRemoveSensitivitySet σ g K).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · refine (csSup_le (hne.image _) ?_).trans (le_max_left _ 0)
    rintro _ ⟨s, hs, rfl⟩
    have hnorm := norm_le_diam_of_mem_addRemoveSensitivitySet hK hs
    calc ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ |⟪s, T s⟫| := le_abs_self _
      _ ≤ ‖s‖ * ‖T s‖ := abs_real_inner_le_norm s (T s)
      _ ≤ ‖s‖ * (‖T‖ * ‖s‖) := mul_le_mul_of_nonneg_left (T.le_opNorm s) (norm_nonneg s)
      _ = ‖T‖ * ‖s‖ ^ 2 := by ring
      _ ≤ ‖T‖ * Metric.diam K ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg s) hnorm 2) (norm_nonneg T)

/-- **Uniform-over-query single-order RDP characterization (Corollary 1 / `\label{cor:allqueries}`,
Theorem 2 / `\label{thm:rdp}`)**: for `σ ≠ 0` and bounded `K`, a single covariance `S.PosDef`
makes `idealDenoiserMechanism σ g S` satisfy `(α, ε)`-RDP simultaneously for every query
`g ∈ ℝ^d` if and only if `(α / 2) * rhoStar S {x - y | x, y ∈ K} ≤ ε`. -/
theorem forall_query_isRenyiDP_idealDenoiserMechanism_addRemove_iff {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    (∀ g : EuclideanSpace ℝ (Fin d),
        IsRenyiDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) α ε) ↔
      (α / 2) * rhoStar S {v | ∃ x ∈ K, ∃ y ∈ K, v = x - y} ≤ ε := by
  simp_rw [isRenyiDP_idealDenoiserMechanism_addRemove_iff σ _ hK hS hα hε]
  rw [← iSup_rhoStar_addRemoveSensitivitySet_eq hσ K hS.posSemidef]
  have hbdd := bddAbove_range_rhoStar_addRemove σ hK S
  refine ⟨fun hAll ↦ ?_, fun hle g ↦ (mul_le_mul_of_nonneg_left (le_ciSup hbdd g)
    (by positivity)).trans hle⟩
  have hsup : (⨆ g, rhoStar S (addRemoveSensitivitySet σ g K)) ≤ 2 * ε / α :=
    ciSup_le fun g ↦ by rw [le_div_iff₀ hα]; linarith [hAll g]
  rw [le_div_iff₀ hα] at hsup; linarith

/-- **Uniform-over-query zCDP characterization**: a single covariance `S.PosDef` gives `ρ`-zCDP
for `idealDenoiserMechanism σ g S` uniformly over all `g` if and only if
`rhoStar S {x - y | x, y ∈ K} / 2 ≤ ρ`. -/
theorem forall_query_isZCDP_idealDenoiserMechanism_addRemove_iff {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ g : EuclideanSpace ℝ (Fin d),
        IsZCDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) ρ) ↔
      rhoStar S {v | ∃ x ∈ K, ∃ y ∈ K, v = x - y} / 2 ≤ ρ := by
  simp_rw [isZCDP_idealDenoiserMechanism_addRemove_iff σ _ hK hS hρ]
  rw [← iSup_rhoStar_addRemoveSensitivitySet_eq hσ K hS.posSemidef]
  have hbdd := bddAbove_range_rhoStar_addRemove σ hK S
  refine ⟨fun hAll ↦ ?_, fun hle g ↦ by linarith [le_ciSup hbdd g]⟩
  have hsup : (⨆ g, rhoStar S (addRemoveSensitivitySet σ g K)) ≤ 2 * ρ :=
    ciSup_le fun g ↦ by linarith [hAll g]
  linarith

/-- **Uniform-over-query GDP characterization**: a single covariance `S.PosDef` gives `μ_g`-GDP
for `idealDenoiserMechanism σ g S` uniformly over all `g` if and only if
`Real.sqrt (rhoStar S {x - y | x, y ∈ K}) ≤ μ_g`. -/
theorem forall_query_isGDP_idealDenoiserMechanism_addRemove_iff {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (μ_g : ℝ) :
    (∀ g : EuclideanSpace ℝ (Fin d),
        IsGDP (idealDenoiserMechanism σ g S) (addRemoveAdjacent K) μ_g) ↔
      Real.sqrt (rhoStar S {v | ∃ x ∈ K, ∃ y ∈ K, v = x - y}) ≤ μ_g := by
  simp_rw [isGDP_idealDenoiserMechanism_addRemove_iff σ _ hK hS]
  rw [← iSup_rhoStar_addRemoveSensitivitySet_eq hσ K hS.posSemidef]
  have hbdd := bddAbove_range_rhoStar_addRemove σ hK S
  refine ⟨fun hAll ↦ ?_, fun hle g ↦ (Real.sqrt_le_sqrt (le_ciSup hbdd g)).trans hle⟩
  by_cases hμg : 0 ≤ μ_g
  · refine Real.sqrt_le_iff.mpr ⟨hμg, ciSup_le fun g ↦ ?_⟩
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hAll g) 2
    rwa [Real.sq_sqrt (rhoStar_nonneg hS.posSemidef _)] at hsq
  · exact absurd ((Real.sqrt_nonneg _).trans (hAll 0)) hμg

/-- Replacement RDP bound from add/remove sensitivity via the `4 * ρ_ar` Mahalanobis bound. -/
theorem isRenyiDP_idealDenoiserMechanism_replacement_of_addRemove (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) :
    IsRenyiDP (idealDenoiserMechanism σ g S) (replacementAdjacent K) α
      (2 * α * rhoStar S (addRemoveSensitivitySet σ g K)) := by
  have hnn : 0 ≤ 2 * α * rhoStar S (addRemoveSensitivitySet σ g K) :=
    mul_nonneg (by positivity) (rhoStar_nonneg hS.posSemidef _)
  rw [isRenyiDP_idealDenoiserMechanism_replacement_iff σ g hK hS hα hnn]
  have hle := rhoStar_replacementSensitivitySet_le σ g K hS.posSemidef
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹)
  nlinarith

/-- Replacement zCDP bound from add/remove sensitivity (`2 * rhoStar_ar`). -/
theorem isZCDP_idealDenoiserMechanism_replacement_of_addRemove (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsZCDP (idealDenoiserMechanism σ g S) (replacementAdjacent K)
      (2 * rhoStar S (addRemoveSensitivitySet σ g K)) := by
  have hnn : 0 ≤ 2 * rhoStar S (addRemoveSensitivitySet σ g K) :=
    mul_nonneg (by norm_num) (rhoStar_nonneg hS.posSemidef _)
  rw [isZCDP_idealDenoiserMechanism_replacement_iff σ g hK hS hnn]
  have hle := rhoStar_replacementSensitivitySet_le σ g K hS.posSemidef
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹)
  linarith

/-- Replacement GDP bound from add/remove sensitivity (`2 * Real.sqrt (rhoStar_ar)`). -/
theorem isGDP_idealDenoiserMechanism_replacement_of_addRemove (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsGDP (idealDenoiserMechanism σ g S) (replacementAdjacent K)
      (2 * Real.sqrt (rhoStar S (addRemoveSensitivitySet σ g K))) := by
  rw [isGDP_idealDenoiserMechanism_replacement_iff σ g hK hS]
  have hle := rhoStar_replacementSensitivitySet_le σ g K hS.posSemidef
    (bddAbove_mahalanobis_addRemoveSensitivitySet σ g hK S⁻¹)
  calc Real.sqrt (rhoStar S (replacementSensitivitySet σ g K))
      ≤ Real.sqrt (4 * rhoStar S (addRemoveSensitivitySet σ g K)) := Real.sqrt_le_sqrt hle
    _ = 2 * Real.sqrt (rhoStar S (addRemoveSensitivitySet σ g K)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

end IdealDenoiserInstantiations

end Papers.arxiv_2610_28991
