module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27192.EquatorHarmonics
public import Papers.arxiv_2609_27192.NonSphericalBody

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Main Theorems: Spherical Modes, Planar Projections, and $q = 3$ Counterexamples

This module proves the four main results of Myroshnychenko, Ryabogin, and Saroglou
(*On convex bodies with rotationally symmetric planar projections*, `arXiv:2609.27192v1`), all
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 1.4 (`\label{FC1}`)**: `Papers.arxiv_2609_27192.theorem_FC1_inner` and
   `Papers.arxiv_2609_27192.theorem_FC1` — in dimension $n \ge 3$, every continuous real-valued
   function on $S^{n-1}$ whose great-circle Fourier coefficients of modes $\pm 2$ and $\pm 3$
   vanish identically is the sphere restriction of an affine function $u \mapsto c + \langle a, u
   \rangle$. The three-dimensional case uses harmonic projection invariance (Lemma 4.10) and
   equator-frequency nonvanishing (Lemma 4.12) to kill all spherical harmonic components
   $\ell \ge 2$; the higher-dimensional step passes from 3-dimensional subspaces via global
   linearity of a positively 1-homogeneous extension.
2. **Theorem 1.3 (`\label{cor-Main}`)**: `Papers.arxiv_2609_27192.theorem_corMain_affirmative`
   and `Papers.arxiv_2609_27192.theorem_corMain` — if every planar equator $S^{n-1} \cap P$ has
   $q(P)$-fold rotational symmetry up to a linear term for some $q(P) \ge 4$, then $f$ is affine
   on $S^{n-1}$; for $q = 3$, `cubicSphereFun hn` ($u_0 u_1 u_2$) is an explicit non-affine
   counterexample.
3. **Theorem 5.4 (Non-spherical examples for $q = 3$)**:
   `Papers.arxiv_2609_27192.cubicSupportBody_orthogonalProj_threeFold` and
   `Papers.arxiv_2609_27192.theorem_cubicBody_projections` — for all $n \ge 3$ and sufficiently
   small $\varepsilon > 0$ ($0 < \varepsilon < 1/20$), `cubicSupportBody hn` realizes $1 +
   \varepsilon u_0 u_1 u_2$ as the support function of a smooth, strictly convex, non-centrally
   symmetric, non-spherical convex body of constant width $2$ whose 2-dimensional orthogonal
   projections all admit $3$-fold rotational symmetry up to translation.
4. **Theorem 1.2 (`\label{cor-main}`) and Question 1.1 (`\label{vot1}`)**:
   `Papers.arxiv_2609_27192.theorem_cor_main_affirmative`,
   `Papers.arxiv_2609_27192.theorem_cor_main_exceptional_q3`,
   `Papers.arxiv_2609_27192.theorem_cor_main`, and
   `Papers.arxiv_2609_27192.exists_nonSpherical_hasCompleteProjectionSymmetry` — if every
   2-dimensional orthogonal projection $K \mid P$ of a convex body $K \subset \mathbb{R}^n$
   ($n \ge 3$) has $q(P)$-fold rotational symmetry up to translation for some $q(P) \ge 4$, then
   $K$ is a Euclidean closed ball (of strictly positive radius whenever $\mathrm{int}(K) \neq
   \emptyset$); by contrast, for $q = 3$ strictly convex non-symmetric constant-width
   non-spherical bodies exist and satisfy `HasCompleteProjectionSymmetry` on every 2-dimensional
   subspace, resolving the non-symmetric $j = 2$ case of Question 1.1 negatively.
5. **Non-vacuity witnesses**: `Papers.arxiv_2609_27192.nonvacuous_theorem_FC1_corMain` and
   `Papers.arxiv_2609_27192.nonvacuous_theorem_cor_main` exhibit non-degenerate, non-constant
   and non-origin-centered objects satisfying all hypotheses of Theorems 1.4, 1.3, and 1.2.

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`):
- Section 1: Question 1.1 (`\label{vot1}`, lines 136–138), Theorem 1.2 (`\label{cor-main}`,
  lines 142–153), Theorem 1.3 (`\label{cor-Main}`, lines 159–168), Theorem 1.4 (`\label{FC1}`,
  lines 173–176).
- Section 5: Proofs of Theorem 1.4 and Theorem 1.3 (lines 854–933).
- Section 5.2: Proof of Theorem 1.2 and Theorem 5.4 (Non-spherical examples for $q = 3$, lines
  1018–1059).
-/

public section

namespace Papers.arxiv_2609_27192

open scoped Matrix RealInnerProductSpace InnerProductSpace Pointwise Topology ComplexConjugate
open MeasureTheory Metric Set ConvexBody

/-! ### Part 1: Degree-0 and Degree-1 Harmonics and Theorem 1.4 (`\label{FC1}`) in Dimension 3 -/

section TheoremFC1DimThree

private lemma mvPolynomial_eq_C_of_isHomogeneous_zero {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst hd
    simp [MvPolynomial.coeff_C]
  · have hdeg : Finsupp.degree d ≠ 0 := by
      rw [ne_eq, Finsupp.degree_eq_zero_iff]
      exact hd
    simp [hp.coeff_eq_zero hdeg, MvPolynomial.coeff_C, Ne.symm hd]

private lemma mvPolynomial_eq_sum_C_mul_X_of_isHomogeneous_one {σ R : Type*} [Fintype σ]
    [CommRing R] {p : MvPolynomial σ R} (hp : p.IsHomogeneous 1) :
    p = ∑ i : σ, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hsum : (d.sum fun _ n ↦ n) = 1
  · obtain ⟨i₀, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hsum
    rw [Finset.sum_eq_single i₀]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro j _ hj
      have hne : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 := fun h ↦ hj <| by
        have h1 := congrArg (fun f : σ →₀ ℕ ↦ f j) h
        simp [hj] at h1
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro hi0
      exact absurd (Finset.mem_univ i₀) hi0
  · have hdeg : Finsupp.degree d ≠ 1 := by
      change (d.sum fun _ n ↦ n) ≠ 1
      exact hsum
    rw [hp.coeff_eq_zero hdeg]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : Finsupp.single j 1 ≠ d := by
      intro heq
      apply hsum
      rw [← heq]
      simp
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]

private lemma sphereEvalC_degZero_eq_const {Y : C(SphereS2, ℂ)}
    (hY : Y ∈ sphericalHarmonicCSubmodule 0) :
    ∃ c₀ : ℂ, ∀ u : SphereS2, Y u = c₀ := by
  obtain ⟨p, hp, rfl⟩ := (mem_sphericalHarmonicCSubmodule_iff).mp hY
  have hp_hom : p.IsHomogeneous 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  refine ⟨p.coeff 0, fun u ↦ ?_⟩
  rw [sphereEvalC_apply]
  conv_lhs => rw [mvPolynomial_eq_C_of_isHomogeneous_zero hp_hom]
  rw [MvPolynomial.eval_C]

private lemma sphereEvalC_degOne_eq_sum {Y : C(SphereS2, ℂ)}
    (hY : Y ∈ sphericalHarmonicCSubmodule 1) :
    ∃ c₁ : Fin 3 → ℂ, ∀ u : SphereS2,
      Y u = ∑ i : Fin 3, c₁ i * ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ) := by
  obtain ⟨p, hp, rfl⟩ := (mem_sphericalHarmonicCSubmodule_iff).mp hY
  have hp_hom : p.IsHomogeneous 1 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  refine ⟨fun i ↦ p.coeff (Finsupp.single i 1), fun u ↦ ?_⟩
  rw [sphereEvalC_apply, mvPolynomial_eq_sum_C_mul_X_of_isHomogeneous_one hp_hom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma theorem_FC1_dim3 {f : SphereS2 → ℝ} (hf : Continuous f)
    (hvanish : ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
      (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) :
    ∃ (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)),
      ∀ u : SphereS2, f u = c + ⟪a, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  let fC : C(SphereS2, ℂ) := ⟨fun u ↦ (f u : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hfC_van : fC ∈ vanishingMode23ContSubmodule := by
    rw [mem_vanishingMode23ContSubmodule_iff]
    intro g m hm
    let U := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g
    let e₁ : EuclideanSpace ℝ (Fin 3) := U (EuclideanSpace.single 0 1)
    let e₂ : EuclideanSpace ℝ (Fin 3) := U (EuclideanSpace.single 1 1)
    have h₁ : ‖e₁‖ = 1 := by
      change ‖U (EuclideanSpace.single 0 1)‖ = 1
      rw [U.norm_map]; simp
    have h₂ : ‖e₂‖ = 1 := by
      change ‖U (EuclideanSpace.single 1 1)‖ = 1
      rw [U.norm_map]; simp
    have h₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
      change ⟪U (EuclideanSpace.single 0 1), U (EuclideanSpace.single 1 1)⟫_ℝ = 0
      rw [U.inner_map_map, EuclideanSpace.inner_single_right]; simp
    have hpt (θ : ℝ) :
        Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ) =
          greatCirclePoint h₁ h₂ h₁₂ θ := by
      apply Subtype.ext
      rw [Matrix.SpecialOrthogonalGroup.coe_actSphere, coe_equatorPointS2, coe_greatCirclePoint,
        greatCircleVec_def, _root_.map_add, _root_.map_smul, _root_.map_smul, greatCircleVec_def]
    rw [rotatedEquatorFourierCLM_apply]
    have hfn :
        (fun θ ↦ fC (Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ))) =
          fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ) := funext fun θ ↦ by
      rw [hpt θ]; rfl
    rw [hfn]
    exact hvanish e₁ e₂ h₁ h₂ h₁₂ hm
  let F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    sphereS2ToLpCLM fC
  have hF_mem : F ∈ vanishingMode23LpClosure := by
    rw [vanishingMode23LpClosure_def]
    exact Submodule.le_topologicalClosure _ ⟨fC, hfC_van, rfl⟩
  have hproj_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : harmonicProj ℓ F = 0 := by
    obtain ⟨H, hH_harm, hH_van, hH_eq⟩ := harmonicProj_mem_vanishingMode23ContSubmodule ℓ hF_mem
    have hH0 : H = 0 :=
      eq_zero_of_mem_sphericalHarmonicCSubmodule_inter_vanishingMode23 hℓ hH_harm hH_van
    rw [← hH_eq, hH0, map_zero]
  obtain ⟨H₀, hH₀_harm, _, hH₀_eq⟩ := harmonicProj_mem_vanishingMode23ContSubmodule 0 hF_mem
  obtain ⟨H₁, hH₁_harm, _, hH₁_eq⟩ := harmonicProj_mem_vanishingMode23ContSubmodule 1 hF_mem
  let D : C(SphereS2, ℂ) := fC - (H₀ + H₁)
  have hD_proj (m : ℕ) : harmonicProj m (sphereS2ToLpCLM D) = 0 := by
    have hD_lp : sphereS2ToLpCLM D = F - (harmonicProj 0 F + harmonicProj 1 F) := by
      dsimp only [D, F]
      rw [map_sub, map_add, hH₀_eq, hH₁_eq]
    rw [hD_lp, map_sub, map_add]
    rcases m with _ | _ | m
    · rw [harmonicProj_eq_self (harmonicProj_mem 0 F),
        harmonicProj_eq_zero_of_mem_of_ne (by decide) (harmonicProj_mem 1 F)]
      simp
    · rw [harmonicProj_eq_zero_of_mem_of_ne (by decide) (harmonicProj_mem 0 F),
        harmonicProj_eq_self (harmonicProj_mem 1 F)]
      simp
    · have hm2 : 2 ≤ m + 2 := by omega
      rw [hproj_zero hm2,
        harmonicProj_eq_zero_of_mem_of_ne (by omega) (harmonicProj_mem 0 F),
        harmonicProj_eq_zero_of_mem_of_ne (by omega) (harmonicProj_mem 1 F)]
      simp
  have hD_orth : sphereS2ToLpCLM D ∈ (⨆ m : ℕ, sphericalHarmonicCLpSubmodule m)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem m x hx =>
      have hm := (harmonicProj_eq_zero_iff m (sphereS2ToLpCLM D)).mp (hD_proj m)
      exact (Submodule.mem_orthogonal _ _).mp hm x hx
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  rw [orthogonal_iSup_sphericalHarmonicCLpSubmodule_eq_bot, Submodule.mem_bot] at hD_orth
  have hD0 : D = 0 := injective_sphereS2ToLpCLM (hD_orth.trans (map_zero _).symm)
  have hfC_eq : fC = H₀ + H₁ := sub_eq_zero.mp hD0
  obtain ⟨c₀, hH₀_const⟩ := sphereEvalC_degZero_eq_const hH₀_harm
  obtain ⟨c₁, hH₁_sum⟩ := sphereEvalC_degOne_eq_sum hH₁_harm
  refine ⟨c₀.re, WithLp.toLp 2 (fun i ↦ (c₁ i).re), fun u ↦ ?_⟩
  have huC := congrArg (fun g : C(SphereS2, ℂ) ↦ (g u).re) hfC_eq
  have hre : (fC u).re = f u := rfl
  have hsum_re :
      (∑ i : Fin 3, c₁ i * ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)).re =
        ∑ i : Fin 3, (c₁ i).re * (u : EuclideanSpace ℝ (Fin 3)).ofLp i := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.mul_re]
  have hinner :
      ⟪WithLp.toLp 2 (fun i ↦ (c₁ i).re), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        ∑ i : Fin 3, (c₁ i).re * (u : EuclideanSpace ℝ (Fin 3)).ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, mul_comm]
  rw [hre, ContinuousMap.add_apply, Complex.add_re, hH₀_const u, hH₁_sum u, hsum_re, ← hinner]
    at huC
  exact huC

end TheoremFC1DimThree

/-! ### Part 2: Lifting Theorem 1.4 (`\label{FC1}`) to General Dimension $n \ge 3$ -/

section TheoremFC1General

private lemma exists_submodule_le_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    (S : Submodule ℝ E) (hS : Module.finrank ℝ S ≤ k) :
    ∃ W : Submodule ℝ E, S ≤ W ∧ Module.finrank ℝ W = k := by
  suffices h : ∀ d : ℕ, ∀ S : Submodule ℝ E, k - Module.finrank ℝ S = d →
      Module.finrank ℝ S ≤ k → ∃ W : Submodule ℝ E, S ≤ W ∧ Module.finrank ℝ W = k by
    exact h (k - Module.finrank ℝ S) S rfl hS
  intro d
  induction d with
  | zero =>
    intro S hd hS_le
    exact ⟨S, le_rfl, by omega⟩
  | succ d ih =>
    intro S hd hS_le
    have hlt : Module.finrank ℝ S < k := by omega
    have hne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt
      omega
    have hex : ∃ z : E, z ∉ S := by
      by_contra! hmem
      apply hne_top
      rw [eq_top_iff]
      exact fun z _ ↦ hmem z
    obtain ⟨z, hz⟩ := hex
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ S.zero_mem)
    let S' : Submodule ℝ E := S ⊔ (ℝ ∙ z)
    have hinf : S ⊓ (ℝ ∙ z) = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hwS, hwz⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwz
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hz (by simpa [hc] using S.smul_mem c⁻¹ hwS))
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ z)
    have hspan_dim : Module.finrank ℝ (ℝ ∙ z) = 1 := finrank_span_singleton hz0
    have hinf_dim : Module.finrank ℝ ↥(S ⊓ (ℝ ∙ z)) = 0 := by rw [hinf, finrank_bot]
    have hS'_dim : Module.finrank ℝ S' = Module.finrank ℝ S + 1 := by
      change Module.finrank ℝ ↥(S ⊔ (ℝ ∙ z)) = _
      omega
    obtain ⟨W, hSW, hWdim⟩ := ih S' (by omega) (by omega)
    exact ⟨W, le_trans le_sup_left hSW, hWdim⟩

private lemma finrank_span_pair_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E)) ≤ 2 := by
  classical
  have h1 := finrank_span_le_card (R := ℝ) ({x, y} : Set E)
  have h2 : ({x, y} : Set E).toFinset.card ≤ ({x, y} : Finset E).card := by
    refine Finset.card_le_card fun z hz ↦ ?_
    simpa using hz
  have h3 : ({x, y} : Finset E).card ≤ 2 :=
    (Finset.card_insert_le x {y}).trans (by simp)
  omega

private lemma theorem_FC1_on_threeSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f)
    (hvanish : ∀ (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0)
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = 3) :
    ∃ (cW : ℝ) (aW : E), ∀ u : Metric.sphere (0 : E) 1, (u : E) ∈ W →
      f u = cW + ⟪aW, (u : E)⟫_ℝ := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
  let b : OrthonormalBasis (Fin 3) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let ιW : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let fW : SphereS2 → ℝ := fun v ↦
    f ⟨ιW v, mem_sphere_zero_iff_norm.mpr (by rw [ιW.norm_map]; exact norm_eq_of_mem_sphere v)⟩
  have hfW : Continuous fW :=
    hf.comp ((ιW.continuous.comp continuous_subtype_val).subtype_mk _)
  have hW_vanish : ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
      (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
        circleFourierCoeff (fun θ ↦ (fW (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0 := by
    intro e₁ e₂ h₁ h₂ h₁₂ m hm
    have h₁' : ‖ιW e₁‖ = 1 := by rw [ιW.norm_map]; exact h₁
    have h₂' : ‖ιW e₂‖ = 1 := by rw [ιW.norm_map]; exact h₂
    have h₁₂' : ⟪ιW e₁, ιW e₂⟫_ℝ = 0 := by rw [ιW.inner_map_map]; exact h₁₂
    have hpt :
        (fun θ ↦ (fW (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) =
          fun θ ↦ (f (greatCirclePoint h₁' h₂' h₁₂' θ) : ℂ) := by
      funext θ
      dsimp only [fW]
      congr 2
      apply Subtype.ext
      simp only [coe_greatCirclePoint, greatCircleVec_def, map_add, map_smul]
    rw [hpt]
    exact hvanish (ιW e₁) (ιW e₂) h₁' h₂' h₁₂' hm
  obtain ⟨cW, aW₃, haW⟩ := theorem_FC1_dim3 hfW hW_vanish
  refine ⟨cW, ιW aW₃, fun u huW ↦ ?_⟩
  let v₀ : EuclideanSpace ℝ (Fin 3) := b.repr ⟨(u : E), huW⟩
  have hv₀_coe : ιW v₀ = (u : E) := by
    change ((b.repr.symm (b.repr ⟨(u : E), huW⟩) : W) : E) = (u : E)
    simp
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← ιW.norm_map, hv₀_coe]
    exact norm_eq_of_mem_sphere u
  let v : SphereS2 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  have hfu : f u = fW v := by
    dsimp only [fW]
    exact congrArg f (Subtype.ext hv₀_coe.symm)
  rw [hfu, haW v]
  congr 1
  calc ⟪aW₃, v₀⟫_ℝ = ⟪ιW aW₃, ιW v₀⟫_ℝ := (ιW.inner_map_map _ _).symm
    _ = ⟪ιW aW₃, (u : E)⟫_ℝ := by rw [hv₀_coe]

private lemma exists_unit_mem_of_finrank_eq_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 3) :
    ∃ u : Metric.sphere (0 : E) 1, (u : E) ∈ W := by
  have hpos_dim : 0 < Module.finrank ℝ W := by omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos_dim
  obtain ⟨⟨w, hwW⟩, hw_ne⟩ := exists_ne (0 : W)
  have hw0 : w ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩,
    W.smul_mem _ hwW⟩

/-- General inner-product form of **Theorem 1.4 (`\label{FC1}`)**: in any finite-dimensional real
inner product space `E` of dimension at least `3`, every continuous function $f \colon S(E) \to
\mathbb{R}$ whose great-circle Fourier coefficients of orders $\pm 2, \pm 3$ vanish identically
is the restriction of an affine function $u \mapsto c + \langle a, u \rangle$. -/
theorem theorem_FC1_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f)
    (hvanish : ∀ (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) :
    ∃ (c : ℝ) (a : E), ∀ u : Metric.sphere (0 : E) 1, f u = c + ⟪a, (u : E)⟫_ℝ := by
  classical
  obtain ⟨W₀, -, hW₀⟩ := exists_submodule_le_finrank_eq hE ⊥ (by simp)
  obtain ⟨u₀, hu₀W⟩ := exists_unit_mem_of_finrank_eq_three hW₀
  let c : ℝ := (f u₀ + f (-u₀)) / 2
  have hW_const (W : Submodule ℝ E) (hW : Module.finrank ℝ W = 3) :
      ∃ aW : E, ∀ u : Metric.sphere (0 : E) 1, (u : E) ∈ W → f u = c + ⟪aW, (u : E)⟫_ℝ := by
    obtain ⟨cW, aW, hW_aff⟩ := theorem_FC1_on_threeSubspace hf hvanish W hW
    obtain ⟨uW, huW⟩ := exists_unit_mem_of_finrank_eq_three hW
    obtain ⟨W', hSW', hW'⟩ := exists_submodule_le_finrank_eq hE
      (Submodule.span ℝ ({(u₀ : E), (uW : E)} : Set E))
      ((finrank_span_pair_le_two _ _).trans (by decide))
    obtain ⟨cW', aW', hW'_aff⟩ := theorem_FC1_on_threeSubspace hf hvanish W' hW'
    have hu₀W' : (u₀ : E) ∈ W' := hSW' (Submodule.subset_span (by simp))
    have huWW' : (uW : E) ∈ W' := hSW' (Submodule.subset_span (by simp))
    have hc_u₀ : cW' = c := by
      have hp := hW'_aff u₀ hu₀W'
      have hn := hW'_aff (-u₀) (W'.neg_mem hu₀W')
      have hneg : ((-u₀ : Metric.sphere (0 : E) 1) : E) = -(u₀ : E) := rfl
      rw [hneg, inner_neg_right] at hn
      dsimp only [c]
      linarith
    have hc_uW : cW' = cW := by
      have hp1 := hW'_aff uW huWW'
      have hn1 := hW'_aff (-uW) (W'.neg_mem huWW')
      have hp2 := hW_aff uW huW
      have hn2 := hW_aff (-uW) (W.neg_mem huW)
      have hneg : ((-uW : Metric.sphere (0 : E) 1) : E) = -(uW : E) := rfl
      rw [hneg, inner_neg_right] at hn1 hn2
      linarith
    have hc_eq : cW = c := hc_uW.symm.trans hc_u₀
    refine ⟨aW, fun u hu ↦ ?_⟩
    rw [← hc_eq]
    exact hW_aff u hu
  let Gfun : E → ℝ := fun x ↦
    if hx : x = 0 then 0
    else ‖x‖ * (f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩ -
      c)
  have hG_on_W {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 3) :
      ∃ aW : E, ∀ x ∈ W, Gfun x = ⟪aW, x⟫_ℝ := by
    obtain ⟨aW, hW_aff⟩ := hW_const W hW
    refine ⟨aW, fun x hxW ↦ ?_⟩
    by_cases hx : x = 0
    · simp [Gfun, hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_unit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      let u : Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr hx_unit⟩
      have huW : (u : E) ∈ W := W.smul_mem ‖x‖⁻¹ hxW
      have hGx : Gfun x = ‖x‖ * (f u - c) := by
        dsimp only [Gfun]
        split_ifs
        rfl
      rw [hGx, hW_aff u huW, add_sub_cancel_left, ← inner_smul_right]
      congr 1
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hG_add (x y : E) : Gfun (x + y) = Gfun x + Gfun y := by
    obtain ⟨W, hSW, hW⟩ := exists_submodule_le_finrank_eq hE
      (Submodule.span ℝ ({x, y} : Set E)) ((finrank_span_pair_le_two x y).trans (by decide))
    obtain ⟨aW, haW⟩ := hG_on_W hW
    have hxW : x ∈ W := hSW (Submodule.subset_span (by simp))
    have hyW : y ∈ W := hSW (Submodule.subset_span (by simp))
    rw [haW (x + y) (W.add_mem hxW hyW), haW x hxW, haW y hyW, inner_add_right]
  have hG_smul (t : ℝ) (x : E) : Gfun (t • x) = t * Gfun x := by
    obtain ⟨W, hSW, hW⟩ := exists_submodule_le_finrank_eq hE
      (Submodule.span ℝ ({x, 0} : Set E)) ((finrank_span_pair_le_two x 0).trans (by decide))
    obtain ⟨aW, haW⟩ := hG_on_W hW
    have hxW : x ∈ W := hSW (Submodule.subset_span (by simp))
    rw [haW (t • x) (W.smul_mem t hxW), haW x hxW, inner_smul_right]
  let G : E →ₗ[ℝ] ℝ :=
    { toFun := Gfun
      map_add' := hG_add
      map_smul' := hG_smul }
  let a : E := (InnerProductSpace.toDual ℝ E).symm G.toContinuousLinearMap
  refine ⟨c, a, fun u ↦ ?_⟩
  have hu0 : (u : E) ≠ 0 := by
    have hnorm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hGa : ⟪a, (u : E)⟫_ℝ = Gfun (u : E) := by
    change ⟪(InnerProductSpace.toDual ℝ E).symm G.toContinuousLinearMap, (u : E)⟫_ℝ = G (u : E)
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hGu : Gfun (u : E) = f u - c := by
    have hnorm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    dsimp only [Gfun]
    split_ifs with h
    · exact absurd h hu0
    · have hsp : (⟨‖(u : E)‖⁻¹ • (u : E), mem_sphere_zero_iff_norm.mpr (by
          have hpos : 0 < ‖(u : E)‖ := norm_pos_iff.mpr h
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne'])⟩ : Metric.sphere (0 : E) 1) = u := by
        apply Subtype.ext
        simp [hnorm]
      rw [hsp, hnorm, one_mul]
  linarith [hGa, hGu]

/-- **Theorem 1.4 (`\label{FC1}`)**: for $n \ge 3$, every continuous function
$f \colon S^{n-1} \to \mathbb{R}$ whose great-circle Fourier coefficients of orders $\pm 2$ and
$\pm 3$ vanish identically is the restriction to $S^{n-1}$ of an affine function
$u \mapsto c + \langle a, u \rangle$. -/
theorem theorem_FC1 {n : ℕ} (hn : 3 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (hvanish : ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin n))
      (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) :
    ∃ (c : ℝ) (a : EuclideanSpace ℝ (Fin n)),
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u = c + ⟪a, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  theorem_FC1_inner (by simpa using hn) hf hvanish

end TheoremFC1General

/-! ### Part 3: Theorem 1.3 (`\label{cor-Main}`), Theorem 5.4, and Theorem 1.2 -/

section MainApplications

private lemma not_mem_allowedCircleModes_of_four_le {q : ℕ} (hq : 4 ≤ q) {m : ℤ}
    (hm : m ∈ ({2, -2, 3, -3} : Set ℤ)) :
    m ∉ allowedCircleModes q := by
  rw [mem_allowedCircleModes_iff]
  have hndvd : ¬ ((q : ℤ) ∣ m) := by
    intro hdiv
    have hm0 : m ≠ 0 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
    have hle : q ≤ m.natAbs := Int.natAbs_le_of_dvd_ne_zero hdiv hm0
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  rcases hm with rfl | rfl | rfl | rfl
  · rintro (h | h | h | h) <;> [omega; omega; omega; exact hndvd h]
  · rintro (h | h | h | h) <;> [omega; omega; omega; exact hndvd h]
  · rintro (h | h | h | h) <;> [omega; omega; omega; exact hndvd h]
  · rintro (h | h | h | h) <;> [omega; omega; omega; exact hndvd h]

/-- General inner-product affirmative part of **Theorem 1.3 (`\label{cor-Main}`)**: if
`3 ≤ Module.finrank ℝ E` and every `2`-dimensional subspace `P ≤ E` admits a rotation $\varphi_q$
of angle $2\pi/q(P)$ ($q(P) \ge 4$) and $b \in P$ satisfying $f(\varphi_q x) + \langle b, x \rangle
= f(x)$ on $S(P)$, then $f$ is affine on $S(E)$. -/
theorem theorem_corMain_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f)
    (hrot : ∀ P : Submodule ℝ E, Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
          f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
            change ‖φ (u : P)‖ = 1
            rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
          f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
            change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩) :
    ∃ (c : ℝ) (a : E), ∀ u : Metric.sphere (0 : E) 1, f u = c + ⟪a, (u : E)⟫_ℝ := by
  refine theorem_FC1_inner hE hf fun e₁ e₂ h₁ h₂ h₁₂ m hm ↦ ?_
  let P : Submodule ℝ E := Submodule.span ℝ ({e₁, e₂} : Set E)
  obtain ⟨q, hq4, φ, hφ_rot, b, hb⟩ := hrot P (finrank_span_pair_of_orthonormal h₁ h₂ h₁₂)
  exact circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq hf
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    h₁ h₂ h₁₂ (by omega : 3 ≤ q) hφ_rot (fun u ↦ (hb u).symm)
    (not_mem_allowedCircleModes_of_four_le hq4 hm)

/-- Affirmative part of **Theorem 1.3 (`\label{cor-Main}`)**: for $n \ge 3$, if on every
`2`-dimensional subspace $P \subset \mathbb{R}^n$ there exist $q = q(P) \ge 4$, a rotation
$\varphi_q \in SO(P)$ by $2\pi/q$, and $b \in P$ with $f(\varphi_q x) + \langle b, x \rangle = f(x)$
on $S^{n-1} \cap P$, then $f(u) = c + \langle a, u \rangle$ for all $u \in S^{n-1}$. -/
theorem theorem_corMain_affirmative {n : ℕ} (hn : 3 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (hrot : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
          f ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
            change ‖φ (u : P)‖ = 1
            rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
          f ⟨((u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
            change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩) :
    ∃ (c : ℝ) (a : EuclideanSpace ℝ (Fin n)),
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u = c + ⟪a, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  theorem_corMain_inner (by simpa using hn) hf hrot

/-- **Theorem 1.3 (`\label{cor-Main}`)**: combines the affirmative characterization for
plane-dependent $q = q(P) \ge 4$ with the explicit $q = 3$ cubic witness `cubicSphereFun hn`
($u_0 u_1 u_2$) which satisfies the $3$-fold rotational symmetry identity on every plane yet is not
affine on $S^{n-1}$. -/
theorem theorem_corMain {n : ℕ} (hn : 3 ≤ n) :
    (∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ, Continuous f →
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
          IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
          ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
            f ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
              change ‖φ (u : P)‖ = 1
              rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
            f ⟨((u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
              change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩) →
      ∃ (c : ℝ) (a : EuclideanSpace ℝ (Fin n)),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f u = c + ⟪a, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ) ∧
    ((∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / 3) ∧
          ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
            cubicSphereFun hn ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)),
              mem_sphere_zero_iff_norm.mpr (by
                change ‖φ (u : P)‖ = 1
                rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
            cubicSphereFun hn ⟨((u : P) : EuclideanSpace ℝ (Fin n)),
              mem_sphere_zero_iff_norm.mpr (by
                change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩) ∧
      ¬ ∃ (c : ℝ) (a : EuclideanSpace ℝ (Fin n)),
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          cubicSphereFun hn u = c + ⟪a, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
  refine ⟨fun _ hf hrot ↦ theorem_corMain_affirmative hn hf hrot, ?_⟩
  obtain ⟨hrot3, hnot⟩ := cubicSphereFun_threeFold_not_affine hn
  refine ⟨fun P hP ↦ ?_, hnot⟩
  obtain ⟨φ, hφ, b, hb⟩ := hrot3 P hP
  exact ⟨φ, hφ, b, fun u ↦ (hb u).symm⟩

/-- Every `2`-dimensional orthogonal projection `orthogonalProj P (cubicSupportBody hn hε)` has
$3$-fold rotational symmetry up to translation in $P$. -/
theorem cubicSupportBody_orthogonalProj_threeFold {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / 3) ∧
        ∃ a : P, a +ᵥ (φ '' (orthogonalProj P (cubicSupportBody hn hε) : Set P)) =
          (orthogonalProj P (cubicSupportBody hn hε) : Set P) := by
  have hiff := exists_planeRotation_vadd_orthogonalProj_eq_iff (cubicSupportBody hn hε)
    (q := 3) le_rfl
  have hcast : (2 * Real.pi / (3 : ℕ) : ℝ) = 2 * Real.pi / 3 := by norm_num
  rw [hcast] at hiff
  rw [hiff]
  intro e₁ e₂ h₁ h₂ h₁₂ m hm
  have hm0 : m ≠ 0 := by
    intro h0
    apply hm
    rw [h0, mem_allowedCircleModes_iff]
    exact Or.inl rfl
  have hfun :
      (fun θ ↦ ((cubicSupportBody hn hε).innerSupportFun (greatCircleVec e₁ e₂ θ) : ℂ)) =
        fun θ ↦ ((1 : ℂ) + (ε : ℂ) * (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) := by
    funext θ
    rw [innerSupportFun_cubicSupportBody_sphere hn hε (norm_greatCircleVec h₁ h₂ h₁₂ θ)]
    simp only [cubicSphereFun_def, coe_greatCirclePoint]
    push_cast
    ring
  rw [hfun]
  have hconst_cont : Continuous (fun _ : ℝ ↦ (1 : ℂ)) := continuous_const
  have hcubic_cont : Continuous
      (fun θ : ℝ ↦ (ε : ℂ) * (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_cubicSphereFun hn).comp (continuous_greatCirclePoint h₁ h₂ h₁₂)))
  rw [circleFourierCoeff_add hconst_cont hcubic_cont]
  have hzero_const : circleFourierCoeff (fun _ : ℝ ↦ (1 : ℂ)) m = 0 := by
    have heq : (fun _ : ℝ ↦ (1 : ℂ)) =
        fun θ : ℝ ↦ Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) := by
      funext θ; simp
    rw [heq, circleFourierCoeff_exp 0 m]
    simp [hm0]
  have hzero_cubic :
      circleFourierCoeff
          (fun θ : ℝ ↦ (ε : ℂ) * (cubicSphereFun hn (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m =
        0 := by
    rw [circleFourierCoeff_const_mul,
      (cubicSphereFun_greatCircle_modes hn e₁ e₂ h₁ h₂ h₁₂).2.2 hm, mul_zero]
  rw [hzero_const, hzero_cubic, add_zero]

/-- **Theorem 5.4 (Non-spherical examples for $q = 3$)**: for every $n \ge 3$ and every
$0 < \varepsilon < 1/20 = \mathrm{cubicSupportThreshold}$, `cubicSupportBody hn` is a smooth,
strictly convex, non-centrally-symmetric, non-spherical body of constant width $2$ whose inner
support function on $S^{n-1}$ equals $1 + \varepsilon u_0 u_1 u_2$ and every `2`-dimensional
orthogonal projection of which has $3$-fold rotational symmetry up to translation. -/
theorem theorem_cubicBody_projections {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < cubicSupportThreshold) :
    let hε : |ε| < cubicSupportThreshold :=
      abs_lt.mpr ⟨by linarith [cubicSupportThreshold_pos], hε_lt⟩
    let K := cubicSupportBody hn hε
    K.IsSmooth ∧
    StrictConvex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
    K.HasConstantWidth 2 ∧
    ¬ Convex.IsCentrallySymmetric (K : Set (EuclideanSpace ℝ (Fin n))) ∧
    ¬ (∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r) ∧
    (∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      K.innerSupportFun u = 1 + ε * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ * u ⟨2, by omega⟩) ∧
    (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / 3) ∧
        ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) := by
  intro hε K
  exact ⟨isSmooth_cubicSupportBody hn hε,
    strictConvex_cubicSupportBody hn hε,
    hasConstantWidth_cubicSupportBody hn hε,
    not_isCentrallySymmetric_cubicSupportBody hn hε hε_pos.ne',
    not_exists_closedBall_cubicSupportBody hn hε hε_pos.ne',
    fun _ hu ↦ innerSupportFun_cubicSupportBody_sphere hn hε hu,
    cubicSupportBody_orthogonalProj_threeFold hn hε⟩

private lemma continuous_innerSupportFun_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : ConvexBody E) :
    Continuous fun u : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun (u : E) := by
  have hfun : (fun u : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun (u : E)) =
      fun u : Metric.sphere (0 : E) 1 ↦ K.supportFun (InnerProductSpace.toDual ℝ E (u : E)) :=
    funext fun u ↦ K.innerSupportFun_eq_supportFun_toDual (u : E)
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
      K.supportFun :=
    LipschitzWith.of_dist_le_mul fun ϕ ψ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact K.abs_supportFun_sub_le ϕ ψ
  rw [hfun]
  exact hlip.continuous.comp
    ((InnerProductSpace.toDual ℝ E).continuous.comp continuous_subtype_val)

private lemma eq_closedBall_of_innerSupportFun_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (K : ConvexBody E)
    {r : ℝ} {c : E}
    (hsph : ∀ u : Metric.sphere (0 : E) 1, K.innerSupportFun (u : E) = r + ⟪c, (u : E)⟫_ℝ) :
    0 ≤ r ∧ ((interior (K : Set E)).Nonempty → 0 < r) ∧
      (K : Set E) = Metric.closedBall c r := by
  obtain ⟨u₀_vec, hu₀_ne⟩ := exists_ne (0 : E)
  have hu₀_pos : 0 < ‖u₀_vec‖ := norm_pos_iff.mpr hu₀_ne
  let u₀ : Metric.sphere (0 : E) 1 := ⟨‖u₀_vec‖⁻¹ • u₀_vec, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne'])⟩
  have hr : 0 ≤ r := by
    obtain ⟨x, hx⟩ := K.nonempty
    have hp := (K.inner_le_innerSupportFun (u₀ : E) hx).trans_eq (hsph u₀)
    have hn := (K.inner_le_innerSupportFun ((-u₀ : Metric.sphere (0 : E) 1) : E) hx).trans_eq
      (hsph (-u₀))
    have hneg : ((-u₀ : Metric.sphere (0 : E) 1) : E) = -(u₀ : E) := rfl
    rw [hneg, inner_neg_right, inner_neg_right] at hn
    linarith
  have hK_eq : K = ConvexBody.closedBall c r hr := by
    rw [ConvexBody.eq_iff_supportFun_eq]
    funext f
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf_eq : f = InnerProductSpace.toDual ℝ E v :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
    have hnorm_v : ‖f‖ = ‖v‖ := by
      dsimp only [v]
      rw [LinearIsometryEquiv.norm_map]
    have hfc : f c = ⟪c, v⟫_ℝ := by
      rw [hf_eq, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hf_eq, ← K.innerSupportFun_eq_supportFun_toDual v, ← hf_eq,
      ConvexBody.supportFun_closedBall, hnorm_v, hfc]
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])⟩
      have hv_eq : v = ‖v‖ • (u : E) := by
        change v = ‖v‖ • (‖v‖⁻¹ • v)
        rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      calc K.innerSupportFun v
          = K.innerSupportFun (‖v‖ • (u : E)) := by conv_lhs => rw [hv_eq]
        _ = ‖v‖ * K.innerSupportFun (u : E) := K.innerSupportFun_smul_of_nonneg _ hv_pos.le
        _ = ‖v‖ * (r + ⟪c, (u : E)⟫_ℝ) := by rw [hsph u]
        _ = ‖v‖ * r + ⟪c, ‖v‖ • (u : E)⟫_ℝ := by rw [mul_add, ← inner_smul_right]
        _ = ⟪c, v⟫_ℝ + r * ‖v‖ := by rw [← hv_eq]; ring
  have hset : (K : Set E) = Metric.closedBall c r := by
    rw [hK_eq, ConvexBody.coe_closedBall]
  refine ⟨hr, fun hint ↦ ?_, hset⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [hset, Metric.closedBall_zero] at hint
    obtain ⟨x, hx⟩ := hint
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hxc : x = c := by simpa using interior_subset hx
    rw [hxc] at hball
    let y : E := c + (δ / 2) • (u₀ : E)
    have hy_ball : y ∈ Metric.ball c δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hδ).le, norm_eq_of_mem_sphere u₀, mul_one]
      exact half_lt_self hδ
    have hyc : y = c := by simpa using interior_subset (hball hy_ball)
    have hzero : (δ / 2) • (u₀ : E) = 0 := add_left_cancel (hyc.trans (add_zero c).symm)
    have hu0 : (u₀ : E) ≠ 0 := by
      have h1 := norm_eq_of_mem_sphere u₀
      intro h0; rw [h0, norm_zero] at h1; norm_num at h1
    rcases smul_eq_zero.mp hzero with hδ0 | hu_zero
    · linarith
    · exact absurd hu_zero hu0
  · exact hr_pos

/-- General inner-product affirmative part of **Theorem 1.2 (`\label{cor-main}`)**: if
`3 ≤ Module.finrank ℝ E` and every `2`-dimensional orthogonal projection `orthogonalProj P K` of
a convex body `K : ConvexBody E` has $q(P)$-fold rotational symmetry up to translation for some
$q(P) \ge 4$, then `K` is a closed Euclidean ball `Metric.closedBall c r` (with `0 < r` whenever
`interior (K : Set E)` is nonempty). -/
theorem theorem_cor_main_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) (K : ConvexBody E)
    (hproj : ∀ P : Submodule ℝ E, Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, b +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) :
    ∃ (c : E) (r : ℝ), 0 ≤ r ∧ ((interior (K : Set E)).Nonempty → 0 < r) ∧
      (K : Set E) = Metric.closedBall c r := by
  have hpos_dim : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos_dim
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ K.innerSupportFun (u : E)
  have hf : Continuous f := continuous_innerSupportFun_sphere K
  have hrot : ∀ P : Submodule ℝ E, Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
          f ⟨((φ u : P) : E), mem_sphere_zero_iff_norm.mpr (by
            change ‖φ (u : P)‖ = 1
            rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
          f ⟨((u : P) : E), mem_sphere_zero_iff_norm.mpr (by
            change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩ := by
    intro P hP
    obtain ⟨q, hq4, φ, hφ, b, hb⟩ := hproj P hP
    have hmodes := (planeRotation_vadd_orthogonalProj_eq_iff K hP (by omega : 3 ≤ q)).mp
      ⟨φ, hφ, b, hb⟩
    have hfn_eq :
        (∀ (e₁ e₂ : E), e₁ ∈ P → e₂ ∈ P → ∀ (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
          (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {m : ℤ}, m ∉ allowedCircleModes q →
            circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) :=
      fun e₁ e₂ he₁ he₂ h₁ h₂ h₁₂ m hm ↦ by
        simpa only [f, coe_greatCirclePoint] using hmodes e₁ e₂ he₁ he₂ h₁ h₂ h₁₂ hm
    obtain ⟨ψ, hψ, b', hb'⟩ :=
      (planeRotation_add_inner_eq_iff_circleFourierCoeff hf hP (by omega : 3 ≤ q)).mpr hfn_eq
    exact ⟨q, hq4, ψ, hψ, b', fun u ↦ (hb' u).symm⟩
  obtain ⟨r, c, hsph⟩ := theorem_corMain_inner hE hf hrot
  obtain ⟨hr, hpos, hball⟩ := eq_closedBall_of_innerSupportFun_sphere K hsph
  exact ⟨c, r, hr, hpos, hball⟩

/-- Affirmative part of **Theorem 1.2 (`\label{cor-main}`)**: for $n \ge 3$ and every convex body
$K \subset \mathbb{R}^n$, if every `2`-dimensional orthogonal projection $K \mid P$ has $q(P)$-fold
rotational symmetry up to translation for some $q(P) \ge 4$, then $K$ is a Euclidean closed ball
`Metric.closedBall c r` (with `0 < r` whenever `interior (K : Set _)` is nonempty). -/
theorem theorem_cor_main_affirmative {n : ℕ} (hn : 3 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hproj : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, b +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 ≤ r ∧ ((interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty → 0 < r) ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r :=
  theorem_cor_main_inner (by simpa using hn) K hproj

/-- Exceptional $q = 3$ witness for **Theorem 1.2 (`\label{cor-main}`)**: in every dimension
$n \ge 3$, `cubicSupportBody hn` at $\varepsilon = 1/40$ provides a smooth, strictly convex,
non-centrally-symmetric, non-spherical body of constant width $2$ whose `2`-dimensional orthogonal
projections all have $3$-fold rotational symmetry up to translation. -/
theorem theorem_cor_main_exceptional_q3 {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsSmooth ∧
      StrictConvex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      K.HasConstantWidth 2 ∧
      ¬ Convex.IsCentrallySymmetric (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ (∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
          (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r) ∧
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / 3) ∧
          ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) := by
  have hε_pos : (0 : ℝ) < 1 / 40 := by norm_num
  have hε_lt : (1 / 40 : ℝ) < cubicSupportThreshold := by
    rw [cubicSupportThreshold_def]
    norm_num
  obtain ⟨hsm, hsc, hcw, hncs, hnball, -, hproj3⟩ :=
    theorem_cubicBody_projections hn hε_pos hε_lt
  exact ⟨_, hsm, hsc, hcw, hncs, hnball, hproj3⟩

/-- **Theorem 1.2 (`\label{cor-main}`)**: combines the ball characterization for plane-dependent
$q = q(P) \ge 4$ with the $q = 3$ strictly convex non-symmetric constant-width non-spherical
example whose planar projections all have $3$-fold rotational symmetry up to translation. -/
theorem theorem_cor_main {n : ℕ} (hn : 3 ≤ n) :
    (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
          IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
          ∃ b : P, b +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) →
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        0 ≤ r ∧ ((interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty → 0 < r) ∧
        (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r) ∧
    (∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsSmooth ∧
      StrictConvex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      K.HasConstantWidth 2 ∧
      ¬ Convex.IsCentrallySymmetric (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ (∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
          (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r) ∧
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ φ : P ≃ₗᵢ[ℝ] P, IsPlaneRotationByAngle φ (2 * Real.pi / 3) ∧
          ∃ a : P, a +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P))) :=
  ⟨fun K hproj ↦ theorem_cor_main_affirmative hn K hproj, theorem_cor_main_exceptional_q3 hn⟩

private lemma isPlaneRotationByAngle_conj {P Q : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (e : P ≃ₗᵢ[ℝ] Q) {φ : P ≃ₗᵢ[ℝ] P} {θ : ℝ} (hφ : IsPlaneRotationByAngle φ θ) :
    IsPlaneRotationByAngle ((e.symm.trans φ).trans e) θ := by
  rw [isPlaneRotationByAngle_iff] at hφ ⊢
  obtain ⟨b, hb0, hb1⟩ := hφ
  refine ⟨b.map e, ?_, ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, OrthonormalBasis.map_apply,
      LinearIsometryEquiv.symm_apply_apply, hb0, map_add, map_smul]
  · simp only [LinearIsometryEquiv.trans_apply, OrthonormalBasis.map_apply,
      LinearIsometryEquiv.symm_apply_apply, hb1, map_add, map_smul]

private lemma linearIsometryEquiv_image_closedBall {P Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ₗᵢ[ℝ] Q) (r : ℝ) :
    e '' Metric.closedBall (0 : P) r = Metric.closedBall (0 : Q) r := by
  ext y
  simp only [mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [e.norm_map]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rwa [e.symm.norm_map]

private lemma isCompleteOrthogonalSubgroup_zpowers_conj {P Q : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (e : P ≃ₗᵢ[ℝ] Q) {φ : P ≃ₗᵢ[ℝ] P}
    (hcomp : IsCompleteOrthogonalSubgroup (Subgroup.zpowers ((e.symm.trans φ).trans e))) :
    IsCompleteOrthogonalSubgroup (Subgroup.zpowers φ) := by
  rw [isCompleteOrthogonalSubgroup_iff] at hcomp ⊢
  intro E_set hE hsymm hinv
  have hE_img : Convex.IsEllipsoid (e '' E_set) := by
    obtain ⟨a, ha⟩ := (Convex.isEllipsoid_iff).mp hE
    rw [Convex.isEllipsoid_iff, ha]
    refine ⟨(e.symm.toLinearEquiv.toAffineEquiv.trans a).trans e.toLinearEquiv.toAffineEquiv, ?_⟩
    rw [← linearIsometryEquiv_image_closedBall e 1]
    ext y
    simp only [mem_image, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      LinearIsometryEquiv.coe_toLinearEquiv, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
  have hsymm_img : ∀ y ∈ e '' E_set, -y ∈ e '' E_set := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨-x, hsymm x hx, e.map_neg x⟩
  let φQ : Q ≃ₗᵢ[ℝ] Q := (e.symm.trans φ).trans e
  have hinv_img : ∀ g ∈ Subgroup.zpowers φQ, g '' (e '' E_set) = e '' E_set := by
    intro g hg
    rw [Subgroup.zpowers_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rw [mem_singleton_iff] at hx
      subst hx
      have hφ_inv : φ '' E_set = E_set := hinv φ (Subgroup.mem_zpowers φ)
      ext y
      simp only [φQ, mem_image, LinearIsometryEquiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [e.symm_apply_apply]
        refine ⟨φ u, ?_, rfl⟩
        rw [← hφ_inv]
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rw [← hφ_inv] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        exact ⟨e v, ⟨v, hv, rfl⟩, by simp⟩
    | one => simp
    | mul x y _ _ hx hy =>
      have hmul : (x * y : Q ≃ₗᵢ[ℝ] Q) '' (e '' E_set) = x '' (y '' (e '' E_set)) := by
        change (⇑x ∘ ⇑y) '' (e '' E_set) = _
        rw [Set.image_comp]
      rw [hmul, hy, hx]
    | inv x _ hx =>
      have hsymm_img' : (x⁻¹ : Q ≃ₗᵢ[ℝ] Q) '' (x '' (e '' E_set)) = e '' E_set := by
        ext z
        simp [LinearIsometryEquiv.inv_def]
      calc (x⁻¹ : Q ≃ₗᵢ[ℝ] Q) '' (e '' E_set)
          = (x⁻¹ : Q ≃ₗᵢ[ℝ] Q) '' (x '' (e '' E_set)) := by rw [hx]
        _ = e '' E_set := hsymm_img'
  obtain ⟨r, hr_pos, hball⟩ := hcomp (e '' E_set) hE_img hsymm_img hinv_img
  refine ⟨r, hr_pos, ?_⟩
  have hback : e.symm '' (e '' E_set) = e.symm '' Metric.closedBall (0 : Q) r :=
    congrArg (fun S ↦ e.symm '' S) hball
  rw [linearIsometryEquiv_image_closedBall] at hback
  convert hback using 1
  ext x
  simp

private lemma exists_vadd_zpowers_eq_of_vadd_eq {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {φ : P ≃ₗᵢ[ℝ] P} {S : Set P}
    (hφ : ∃ a : P, a +ᵥ (φ '' S) = S) :
    ∀ g ∈ Subgroup.zpowers φ, ∃ a : P, a +ᵥ (g '' S) = S := by
  intro g hg
  rw [Subgroup.zpowers_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rw [mem_singleton_iff] at hx
    subst hx
    exact hφ
  | one =>
    exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ax, hax⟩ := hx
    obtain ⟨ay, hay⟩ := hy
    refine ⟨ax + x ay, ?_⟩
    have hcomm : x '' (ay +ᵥ (y '' S)) = x ay +ᵥ (x '' (y '' S)) := by
      ext z
      simp only [mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨w, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x (y s), ⟨y s, ⟨s, hs, rfl⟩, rfl⟩, (x.map_add ay (y s)).symm⟩
      · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
        exact ⟨ay + y s, ⟨y s, ⟨s, hs, rfl⟩, rfl⟩, x.map_add ay (y s)⟩
    have hcomp : (x * y : P ≃ₗᵢ[ℝ] P) '' S = x '' (y '' S) := by
      change (⇑x ∘ ⇑y) '' S = _
      rw [Set.image_comp]
    calc (ax + x ay) +ᵥ ((x * y : P ≃ₗᵢ[ℝ] P) '' S)
        = (ax +ᵥ x ay) +ᵥ (x '' (y '' S)) := by rw [hcomp, vadd_eq_add]
      _ = ax +ᵥ (x ay +ᵥ (x '' (y '' S))) := vadd_assoc ax (x ay) _
      _ = ax +ᵥ (x '' (ay +ᵥ (y '' S))) := by rw [← hcomm]
      _ = ax +ᵥ (x '' S) := by rw [hay]
      _ = S := hax
  | inv x _ hx =>
    obtain ⟨ax, hax⟩ := hx
    refine ⟨-((x⁻¹ : P ≃ₗᵢ[ℝ] P) ax), ?_⟩
    have hpre : (x⁻¹ : P ≃ₗᵢ[ℝ] P) '' (ax +ᵥ (x '' S)) = (x⁻¹ : P ≃ₗᵢ[ℝ] P) '' S :=
      congrArg (fun T ↦ (x⁻¹ : P ≃ₗᵢ[ℝ] P) '' T) hax
    have hx_left : (x⁻¹ : P ≃ₗᵢ[ℝ] P) '' (ax +ᵥ (x '' S)) =
        (x⁻¹ : P ≃ₗᵢ[ℝ] P) ax +ᵥ S := by
      ext z
      simp only [mem_image, Set.mem_vadd_set, vadd_eq_add, LinearIsometryEquiv.inv_def]
      constructor
      · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
        exact ⟨s, hs, by rw [x.symm.map_add, x.symm_apply_apply]⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨ax + x s, ⟨x s, ⟨s, hs, rfl⟩, rfl⟩, by rw [x.symm.map_add, x.symm_apply_apply]⟩
    rw [hx_left] at hpre
    rw [← hpre]
    simp [vadd_vadd]

/-- Negative $j = 2$ witness for **Question 1.1 (`\label{vot1}`)**: without central symmetry,
requiring every `2`-dimensional orthogonal projection $K \mid P$ to satisfy
`HasCompleteProjectionSymmetry` does not force $K$ to be a Euclidean ball; `cubicSupportBody`
at $\varepsilon = 1/40$ satisfies `HasCompleteProjectionSymmetry P (Subgroup.zpowers φ) K` on every
plane $P$ yet is not a Euclidean closed ball. -/
theorem exists_nonSpherical_hasCompleteProjectionSymmetry {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsSmooth ∧
      StrictConvex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      K.HasConstantWidth 2 ∧
      ¬ Convex.IsCentrallySymmetric (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ (∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
          (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r) ∧
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ G : Subgroup (P ≃ₗᵢ[ℝ] P), HasCompleteProjectionSymmetry P G K) := by
  obtain ⟨K, hsm, hsc, hcw, hncs, hnball, hproj3⟩ := theorem_cor_main_exceptional_q3 hn
  refine ⟨K, hsm, hsc, hcw, hncs, hnball, fun P hP ↦ ?_⟩
  obtain ⟨φ, hφ_rot, a, ha⟩ := hproj3 P hP
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ hP
  let b : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  let e : P ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := b.repr
  let φ₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := (e.symm.trans φ).trans e
  have hφ₂_rot : IsPlaneRotationByAngle φ₂ (2 * Real.pi / 3) :=
    isPlaneRotationByAngle_conj e hφ_rot
  have hcomp₂ : IsCompleteOrthogonalSubgroup (Subgroup.zpowers φ₂) :=
    isCompleteOrthogonalSubgroup_zpowers_finTwo (q := 3) le_rfl hφ₂_rot
  refine ⟨Subgroup.zpowers φ, ?_⟩
  rw [hasCompleteProjectionSymmetry_iff]
  exact ⟨isCompleteOrthogonalSubgroup_zpowers_conj e hcomp₂,
    exists_vadd_zpowers_eq_of_vadd_eq ⟨a, ha⟩⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for **Theorem 1.4**
(`theorem_FC1`) and the affirmative part of **Theorem 1.3** (`theorem_corMain_affirmative`):
the non-constant affine sphere function $u \mapsto 2 + \langle e_0, u \rangle$ is continuous,
non-constant, satisfies the $q$-fold rotational symmetry equation up to a linear term on every
`2`-dimensional subspace ($q = 4$), and has vanishing great-circle Fourier modes of orders
$\pm 2, \pm 3$. -/
theorem nonvacuous_theorem_FC1_corMain {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      Continuous f ∧
      (∃ u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u ≠ f v) ∧
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
          IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
          ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
            f ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
              change ‖φ (u : P)‖ = 1
              rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
            f ⟨((u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
              change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩) ∧
      (∀ (e₁ e₂ : EuclideanSpace ℝ (Fin n))
        (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
        {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
          circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ 2 + ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ
  have hf_cont : Continuous f :=
    continuous_const.add (continuous_const.inner continuous_subtype_val)
  have hnonconst : ∃ u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u ≠ f v := by
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
    refine ⟨u₀, -u₀, ?_⟩
    have hu : f u₀ = 3 := by
      simp only [f, u₀, real_inner_self_eq_norm_sq, he₀_norm]
      norm_num
    have hnu : f (-u₀) = 1 := by
      have hcoe : ((-u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) = -e₀ := rfl
      simp only [f, hcoe, inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
      norm_num
    linarith
  have hrot : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, ∀ u : Metric.sphere (0 : P) 1,
          f ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
            change ‖φ (u : P)‖ = 1
            rw [φ.norm_map]; exact norm_eq_of_mem_sphere u)⟩ + ⟪b, (u : P)⟫_ℝ =
          f ⟨((u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
            change ‖(u : P)‖ = 1; exact norm_eq_of_mem_sphere u)⟩ := by
    intro P hP
    obtain ⟨φ, hφ⟩ := exists_isPlaneRotationByAngle hP (2 * Real.pi / (4 : ℕ))
    let aP : P := P.orthogonalProjectionOnto e₀
    refine ⟨4, le_rfl, φ, hφ, aP - φ.symm aP, fun u ↦ ?_⟩
    have h1 : ⟪e₀, ((φ u : P) : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪aP, φ u⟫_ℝ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (φ u) e₀).symm
    have h2 : ⟪e₀, ((u : P) : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪aP, (u : P)⟫_ℝ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (u : P) e₀).symm
    have h3 : ⟪φ.symm aP, (u : P)⟫_ℝ = ⟪aP, φ u⟫_ℝ := by
      calc ⟪φ.symm aP, (u : P)⟫_ℝ = ⟪φ (φ.symm aP), φ (u : P)⟫_ℝ :=
            (φ.inner_map_map (φ.symm aP) (u : P)).symm
        _ = ⟪aP, φ (u : P)⟫_ℝ := by rw [φ.apply_symm_apply]
    simp only [f, h1, h2, inner_sub_left, h3]
    ring
  have hvanish : ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin n))
      (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
      {m : ℤ}, m ∈ ({2, -2, 3, -3} : Set ℤ) →
        circleFourierCoeff (fun θ ↦ (f (greatCirclePoint h₁ h₂ h₁₂ θ) : ℂ)) m = 0 := by
    intro e₁ e₂ h₁ h₂ h₁₂ m hm
    let P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({e₁, e₂} : Set _)
    obtain ⟨q, hq4, φ, hφ, b, hb⟩ := hrot P (finrank_span_pair_of_orthonormal h₁ h₂ h₁₂)
    exact circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq hf_cont
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      h₁ h₂ h₁₂ (by omega : 3 ≤ q) hφ (fun u ↦ (hb u).symm)
      (not_mem_allowedCircleModes_of_four_le hq4 hm)
  exact ⟨f, hf_cont, hnonconst, hrot, hvanish⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the affirmative part of
**Theorem 1.2** (`theorem_cor_main_affirmative`): the off-center positive-radius Euclidean closed
ball $\overline{B}(e_0, 2) \subset \mathbb{R}^n$ ($n \ge 3$) has nonempty interior, is not
origin-symmetric, and has $4$-fold rotationally symmetric `2`-dimensional orthogonal projections
up to translation on every plane. -/
theorem nonvacuous_theorem_cor_main {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      ¬ K.IsOriginSymmetric ∧
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
          IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
          ∃ b : P, b +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P)) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    ConvexBody.closedBall e₀ 2 (by norm_num : (0 : ℝ) ≤ 2)
  have hint : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
    refine ⟨e₀, mem_interior.mpr ⟨Metric.ball e₀ 2, ?_, isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    rw [ConvexBody.coe_closedBall]
    exact Metric.ball_subset_closedBall
  have hnosym : ¬ K.IsOriginSymmetric := by
    intro hsym
    have hmem : (3 : ℝ) • e₀ ∈ K := by
      rw [ConvexBody.mem_closedBall, dist_eq_norm,
        show (3 : ℝ) • e₀ - e₀ = (2 : ℝ) • e₀ by module, norm_smul,
        Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    have hneg : -((3 : ℝ) • e₀) ∈ K := ConvexBody.isOriginSymmetric_iff.mp hsym _ hmem
    rw [ConvexBody.mem_closedBall, dist_eq_norm,
      show -((3 : ℝ) • e₀) - e₀ = (-4 : ℝ) • e₀ by module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), he₀_norm, mul_one] at hneg
    norm_num at hneg
  have hproj : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
      ∃ q : ℕ, 4 ≤ q ∧ ∃ φ : P ≃ₗᵢ[ℝ] P,
        IsPlaneRotationByAngle φ (2 * Real.pi / q) ∧
        ∃ b : P, b +ᵥ (φ '' (orthogonalProj P K : Set P)) = (orthogonalProj P K : Set P) := by
    intro P hP
    refine ⟨4, le_rfl, ?_⟩
    rw [planeRotation_vadd_orthogonalProj_eq_iff K hP (q := 4) (by omega)]
    intro e₁ e₂ he₁ he₂ h₁ h₂ h₁₂ m hm
    obtain ⟨φ, hφ⟩ := exists_isPlaneRotationByAngle hP (2 * Real.pi / (4 : ℕ))
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun u ↦ K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))
    have hf_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        f u = 2 + ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      dsimp only [f, K]
      rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall,
        InnerProductSpace.toDual_apply_apply, real_inner_comm,
        LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u]
      ring
    let aP : P := P.orthogonalProjectionOnto e₀
    have ha : ∀ u : Metric.sphere (0 : P) 1,
        f ⟨((u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
          change ‖(u : P)‖ = 1; exact mem_sphere_zero_iff_norm.mp u.2)⟩ =
        f ⟨((φ u : P) : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
          change ‖φ (u : P)‖ = 1
          rw [φ.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ +
          ⟪aP - φ.symm aP, (u : P)⟫_ℝ := by
      intro u
      have h1 : ⟪e₀, ((φ u : P) : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪aP, φ u⟫_ℝ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (φ u) e₀).symm
      have h2 : ⟪e₀, ((u : P) : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪aP, (u : P)⟫_ℝ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (u : P) e₀).symm
      have h3 : ⟪φ.symm aP, (u : P)⟫_ℝ = ⟪aP, φ u⟫_ℝ := by
        calc ⟪φ.symm aP, (u : P)⟫_ℝ = ⟪φ (φ.symm aP), φ (u : P)⟫_ℝ :=
              (φ.inner_map_map (φ.symm aP) (u : P)).symm
          _ = ⟪aP, φ (u : P)⟫_ℝ := by rw [φ.apply_symm_apply]
      rw [hf_eq, hf_eq, h1, h2, inner_sub_left, h3]
      ring
    simpa only [f, coe_greatCirclePoint] using
      circleFourierCoeff_eq_zero_of_planeRotation_add_inner_eq
        (continuous_innerSupportFun_sphere K) he₁ he₂ h₁ h₂ h₁₂ (q := 4) (by omega) hφ ha hm
  exact ⟨K, hint, hnosym, hproj⟩

end MainApplications

end Papers.arxiv_2609_27192
