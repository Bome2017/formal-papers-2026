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

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicConvergence
public import Papers.arxiv_2611_24282.Classification

/-!
# Pointed Gromov--Hausdorff Convergence of Planar Quasihyperbolic Domains

This module formalizes the pointed similarity lemma and the characterization of pointed
Gromov--Hausdorff convergence for proper planar quasihyperbolic domains from
`arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- **Basepoint-preserving similarity replacement (`lem:pointed-similarity`)**: given a surjective
  quasihyperbolic isometry $f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ between proper
  planar domains and $a \in \Omega$, there exists a Euclidean similarity $S : \mathbb{C} \to
  \mathbb{C}$ with scale factor $c = \delta_{\Omega'}(f(a)) / \delta_\Omega(a) > 0$ satisfying
  $S(\Omega) = \Omega'$ and $S(a) = f(a)$.
- **Pointed orthogonal equivalence (`eq:pointed-orthogonal-equivalence`)**: if $(D, k_D; 0)$ and
  $(U, k_U; 0)$ are pointed quasihyperbolically isometric proper planar domains with
  $\delta_D(0) = \delta_U(0)$, then $Q(D) = U$ for some orthogonal transformation $Q \in O(2)$.
- **Planar pointed Gromov--Hausdorff characterization (`thm:planar-pgh`)**: for proper planar
  domains $\Omega, \Omega_j \subsetneq \mathbb{C}$ with $a \in \Omega$ and $a_j \in \Omega_j$,
  $(\Omega_j, k_{\Omega_j}; a_j) \xrightarrow{\mathrm{pGH}} (\Omega, k_\Omega; a)$ if and only if
  there exist $Q_j \in O(2)$ whose normalizing similarities
  $S_j(z) = a + (\delta_\Omega(a)/\delta_{\Omega_j}(a_j)) Q_j(z - a_j)$ satisfy
  $d_{S_j(\Omega_j)} \to \delta_\Omega$ uniformly on $\Omega \cap B(a, R)$ for all $R > 0$,
  which is in turn equivalent to pointwise convergence $d_{S_j(\Omega_j)}(z) \to \delta_\Omega(z)$
  on $\Omega$.

## Main declarations

- `Arxiv261124282.exists_similarity_map_basepoint`: basepoint-preserving Euclidean similarity
  from any surjective planar quasihyperbolic isometry (`lem:pointed-similarity`).
- `Arxiv261124282.exists_linearIsometryEquiv_image_eq_of_pointed_quasihyperbolic_isometry`:
  orthogonal equivalence of normalized pointed isometric domains
  (`eq:pointed-orthogonal-equivalence`).
- `Arxiv261124282.normalizingSimilarity`: normalizing similarity
  $S_j(z) = a + (\delta_\Omega(a) / \delta_{\Omega'}(a')) Q(z - a')$ (`thm:planar-pgh`).
- `Arxiv261124282.planar_tendstoPointedGH_iff_tendstoUniformlyOn`,
  `Arxiv261124282.planar_tendstoUniformlyOn_iff_tendsto_pointwise`,
  `Arxiv261124282.planar_tendstoPointedGH_iff_tendsto_pointwise`: three-way characterization of
  pointed Gromov--Hausdorff convergence for proper planar quasihyperbolic domains
  (`thm:planar-pgh`).

## Source correspondence

Read against `arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `\label{lem:pointed-similarity}`, `\label{eq:pointed-similarity}`:
  `Arxiv261124282.exists_similarity_map_basepoint`
- `\label{eq:pointed-orthogonal-equivalence}`:
  `Arxiv261124282.exists_linearIsometryEquiv_image_eq_of_pointed_quasihyperbolic_isometry`
- `\label{subsec:pgh-application}`, `\label{eq:planar-pgh-uniform}`:
  `Arxiv261124282.normalizingSimilarity`,
  `Arxiv261124282.planar_tendstoPointedGH_iff_tendstoUniformlyOn`,
  `Arxiv261124282.planar_tendstoUniformlyOn_iff_tendsto_pointwise`,
  `Arxiv261124282.planar_tendstoPointedGH_iff_tendsto_pointwise`

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Pointwise

/-! ### 1. Similarity and pointed Gromov--Hausdorff helpers -/

section Helpers

private lemma boundaryDist_similarity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E) {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E) (s : Set E) (x : E) :
    Metric.boundaryDist ((fun z ↦ b + c • Q z) '' s) (b + c • Q x) =
      c * Metric.boundaryDist s x := by
  have himg : (fun z ↦ b + c • Q z) '' s = (b + ·) '' (c • (Q '' s)) := by
    ext z
    simp [Set.mem_smul_set, eq_neg_add_iff_add_eq]
  rw [himg, Metric.boundaryDist_add_left, Metric.boundaryDist_smul₀ hc.ne',
    Metric.boundaryDist_linearIsometry, abs_of_pos hc]

private lemma similarity_image_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hso : IsOpen s) (hsc : IsConnected s) (hsne : sᶜ.Nonempty)
    (b : E) {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E) :
    IsOpen ((fun z ↦ b + c • Q z) '' s) ∧
      IsConnected ((fun z ↦ b + c • Q z) '' s) ∧
      ((fun z ↦ b + c • Q z) '' s)ᶜ.Nonempty := by
  let f : E → E := fun z ↦ b + c • Q z
  let g : E → E := fun w ↦ Q.symm (c⁻¹ • (w - b))
  have hgf : ∀ z : E, g (f z) = z := fun z ↦ by
    simp [f, g, smul_smul, hc.ne']
  have hfg : ∀ w : E, f (g w) = w := fun w ↦ by
    simp [f, g, smul_smul, hc.ne']
  have himg_pre : f '' s = g ⁻¹' s := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [hgf z] using hz
    · intro hw
      exact ⟨g w, hw, hfg w⟩
  have hso' : IsOpen (f '' s) := by
    rw [himg_pre]
    exact hso.preimage (by fun_prop)
  have hsc' : IsConnected (f '' s) := hsc.image f (by fun_prop)
  obtain ⟨x, hx⟩ := hsne
  have hsne' : (f '' s)ᶜ.Nonempty := by
    refine ⟨f x, fun hfx ↦ ?_⟩
    rw [himg_pre, mem_preimage, hgf x] at hfx
    exact hx hfx
  exact ⟨hso', hsc', hsne'⟩

private noncomputable def similarityQuasihyperbolicIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hso : IsOpen s) (hsc : IsConnected s) (hsne : sᶜ.Nonempty)
    (b : E) {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E) :
    @IsometryEquiv s ((fun z ↦ b + c • Q z) '' s)
      (Metric.quasihyperbolicMetricSpace hso hsc hsne).toPseudoEMetricSpace
      (Metric.quasihyperbolicMetricSpace
        (similarity_image_props hso hsc hsne b hc Q).1
        (similarity_image_props hso hsc hsne b hc Q).2.1
        (similarity_image_props hso hsc hsne b hc Q).2.2).toPseudoEMetricSpace :=
  let hprops := similarity_image_props hso hsc hsne b hc Q
  let insts := Metric.quasihyperbolicMetricSpace hso hsc hsne
  let insts' := Metric.quasihyperbolicMetricSpace hprops.1 hprops.2.1 hprops.2.2
  @IsometryEquiv.mk s ((fun z ↦ b + c • Q z) '' s)
    insts.toPseudoEMetricSpace insts'.toPseudoEMetricSpace
    { toFun := fun x ↦ ⟨b + c • Q x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨Q.symm (c⁻¹ • (y.1 - b)), by
        obtain ⟨z, hz, hzy⟩ := y.2
        have heq : Q.symm (c⁻¹ • (y.1 - b)) = z := by
          rw [← hzy]
          simp [smul_smul, hc.ne']
        exact heq ▸ hz⟩
      left_inv := fun x ↦ Subtype.ext (by simp [smul_smul, hc.ne'])
      right_inv := fun y ↦ Subtype.ext (by simp [smul_smul, hc.ne']) }
    (fun x y ↦ by
      change @EDist.edist ((fun z ↦ b + c • Q z) '' s) insts'.toEDist _ _ =
        @EDist.edist s insts.toEDist x y
      rw [@edist_dist _ insts'.toPseudoMetricSpace, @edist_dist _ insts.toPseudoMetricSpace,
        quasihyperbolicMetricSpace_dist, quasihyperbolicMetricSpace_dist,
        Metric.quasihyperbolicDist_similarity b hc Q s x.1 y.1])

private lemma tendstoPointedGH_congr_left.{u, v, w}
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
    {X' : ℕ → Type v} [∀ n, PseudoMetricSpace (X' n)]
    {p : ∀ n, X n} {Y : Type w} [PseudoMetricSpace Y] {q : Y}
    (e : ∀ n, X n ≃ᵢ X' n) (h : GromovHausdorff.TendstoPointedGH X p q) :
    GromovHausdorff.TendstoPointedGH X' (fun n ↦ e n (p n)) q := by
  rw [GromovHausdorff.tendstoPointedGH_iff] at h ⊢
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with n ⟨f, hf⟩
  rw [GromovHausdorff.isPointedGHApprox_iff] at hf
  refine ⟨f ∘ (e n).symm, GromovHausdorff.isPointedGHApprox_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · simp [hf.1]
  · intro x hx x' hx'
    have hx0 : (e n).symm x ∈ closedBall (p n) R := by
      rw [mem_closedBall, ← (e n).dist_eq, (e n).apply_symm_apply]
      exact mem_closedBall.mp hx
    have hx'0 : (e n).symm x' ∈ closedBall (p n) R := by
      rw [mem_closedBall, ← (e n).dist_eq, (e n).apply_symm_apply]
      exact mem_closedBall.mp hx'
    have hdist : dist x x' = dist ((e n).symm x) ((e n).symm x') :=
      ((e n).symm.dist_eq x x').symm
    simpa [Function.comp_apply, hdist] using hf.2.1 _ hx0 _ hx'0
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hf.2.2 y hy
    refine ⟨e n x, ?_, by simpa [Function.comp_apply] using hxy⟩
    rw [mem_closedBall, (e n).dist_eq]
    exact mem_closedBall.mp hx

end Helpers

/-! ### 2. Basepoint-preserving similarity (`lem:pointed-similarity`) -/

section PointedSimilarity

private lemma spiralDomain_conj_exp_image (σ θ α v : ℝ) :
    (fun z ↦ Complex.exp ((1 - Complex.I * (σ : ℂ)) * (v : ℂ)) * z) ''
        domainConj (spiralDomain σ θ α) =
      domainConj (spiralDomain σ θ α) := by
  let a : ℂ := Complex.exp ((1 + Complex.I * (σ : ℂ)) * (v : ℂ))
  have hstrip : ((fun w ↦ (1 + Complex.I * (σ : ℂ)) * (v : ℂ) + w) '' spiralStrip σ θ α) =
      spiralStrip σ θ α := by
    ext w
    simp only [mem_image, mem_spiralStrip]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hre : ((1 + Complex.I * (σ : ℂ)) * (v : ℂ) + u).re = v + u.re := by
        simp [Complex.add_re, Complex.mul_re]
      have him : ((1 + Complex.I * (σ : ℂ)) * (v : ℂ) + u).im = σ * v + u.im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [hre, him]
      have heq : σ * v + u.im - σ * (v + u.re) = u.im - σ * u.re := by ring
      rwa [heq]
    · intro hw
      refine ⟨w - (1 + Complex.I * (σ : ℂ)) * (v : ℂ), ?_, add_sub_cancel _ _⟩
      have hre : (w - (1 + Complex.I * (σ : ℂ)) * (v : ℂ)).re = w.re - v := by
        simp [Complex.sub_re, Complex.mul_re]
      have him : (w - (1 + Complex.I * (σ : ℂ)) * (v : ℂ)).im = w.im - σ * v := by
        simp [Complex.sub_im, Complex.mul_im]
      rw [hre, him]
      have heq : w.im - σ * v - σ * (w.re - v) = w.im - σ * w.re := by ring
      rwa [heq]
  have hdom : ((fun z ↦ a * z) '' spiralDomain σ θ α) = spiralDomain σ θ α := by
    calc (fun z ↦ a * z) '' (Complex.exp '' spiralStrip σ θ α)
        = (fun w ↦ a * Complex.exp w) '' spiralStrip σ θ α := by rw [image_image]
      _ = (fun w ↦ Complex.exp ((1 + Complex.I * (σ : ℂ)) * (v : ℂ) + w)) ''
            spiralStrip σ θ α := image_congr fun w _ ↦ by dsimp only [a]; rw [← Complex.exp_add]
      _ = Complex.exp '' ((fun w ↦ (1 + Complex.I * (σ : ℂ)) * (v : ℂ) + w) ''
            spiralStrip σ θ α) := (image_image _ _ _).symm
      _ = spiralDomain σ θ α := by rw [hstrip, spiralDomain_def]
  have hstar_a : star a = Complex.exp ((1 - Complex.I * (σ : ℂ)) * (v : ℂ)) := by
    dsimp only [a]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.ext_iff]
  ext ξ
  simp only [mem_image, mem_domainConj]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [star_mul, ← hstar_a, star_star, mul_comm, ← hdom]
    exact ⟨star w, hw, by simp⟩
  · intro hξ
    have hξ' : star ξ ∈ (fun z ↦ a * z) '' spiralDomain σ θ α := hdom.symm ▸ hξ
    obtain ⟨u, hu, hu_eq⟩ := hξ'
    refine ⟨star u, by simpa using hu, ?_⟩
    rw [← hstar_a]
    simpa only [star_mul, star_star, mul_comm] using congr_arg star hu_eq

private lemma exists_similarity_map_basepoint_spiral {g : ℂ → ℂ} {p A B : ℂ} (hA : A ≠ 0)
    {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (hg : ∀ z ∈ (p + ·) '' spiralDomain σ θ α, g z = B + A * spiralPower σ θ α (z - p))
    {a : ℂ} (ha : a ∈ (p + ·) '' spiralDomain σ θ α) :
    ∃ S : ℂ → ℂ, IsEuclideanSimilarity S ∧
      S '' ((p + ·) '' spiralDomain σ θ α) = g '' ((p + ·) '' spiralDomain σ θ α) ∧
      S a = g a := by
  let Ω : Set ℂ := (p + ·) '' spiralDomain σ θ α
  have ha' : a - p ∈ spiralDomain σ θ α := by
    obtain ⟨u, hu, rfl⟩ := ha
    simpa using hu
  let w : ℂ := spiralLog σ θ α (a - p)
  let t₀ : ℝ := -2 * (w.re + σ * w.im) / (1 + σ ^ 2)
  let c₀ : ℂ := A * Complex.exp ((1 - Complex.I * (σ : ℂ)) * (t₀ : ℂ))
  have hc₀ : c₀ ≠ 0 := mul_ne_zero hA (Complex.exp_ne_zero _)
  let S : ℂ → ℂ := fun z ↦ B + c₀ * star (z - p)
  refine ⟨S, ?_, ?_, ?_⟩
  · refine isEuclideanSimilarity_complex_iff.mpr ⟨c₀, B - c₀ * star p, hc₀, Or.inr fun z ↦ ?_⟩
    simp only [S, star_sub]
    ring
  · have hiso := isQuasihyperbolicIsometry_spiralPower hA B p hα hα2 (σ := σ) (θ := θ)
    have hg_img : g '' Ω = (fun w ↦ A * w + B) '' domainConj (spiralDomain σ θ α) := by
      rw [Set.EqOn.image_eq hg, hiso.1.image_eq]
    have hS_img : S '' Ω = (fun w ↦ A * w + B) '' domainConj (spiralDomain σ θ α) := by
      have himg1 : (fun z : ℂ ↦ star (z - p)) '' Ω = domainConj (spiralDomain σ θ α) := by
        ext ξ
        simp only [Ω, mem_image, mem_domainConj]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          simpa using hu
        · intro hξ
          exact ⟨p + star ξ, ⟨star ξ, hξ, rfl⟩, by simp⟩
      have hS_comp : S = (fun w ↦ A * w + B) ∘
          (fun w ↦ Complex.exp ((1 - Complex.I * (σ : ℂ)) * (t₀ : ℂ)) * w) ∘
          (fun z : ℂ ↦ star (z - p)) := by
        ext z
        simp only [S, c₀, Function.comp_apply]
        ring
      rw [hS_comp, image_comp, image_comp, himg1, spiralDomain_conj_exp_image]
    rw [hS_img, hg_img]
  · have hexp_w : Complex.exp w = a - p := exp_spiralLog ha'
    have hstar_a : Complex.exp (star w) = star (a - p) := by
      simpa only [Complex.star_def, ← Complex.exp_conj] using congr_arg star hexp_w
    have hparam_w : spiralParam σ * w = (1 - Complex.I * (σ : ℂ)) * (t₀ : ℂ) + star w := by
      have := spiralParam_mul_sub_star σ w
      linear_combination this
    have hpow : spiralPower σ θ α (a - p) =
        Complex.exp ((1 - Complex.I * (σ : ℂ)) * (t₀ : ℂ)) * star (a - p) := by
      rw [spiralPower_def, hparam_w, Complex.exp_add, hstar_a]
    rw [hg a ha, hpow]
    simp only [S, c₀]
    ring

private lemma exists_similarity_map_basepoint_holomorphic {Ω : Set ℂ}
    (hΩo : IsOpen Ω) {g : ℂ → ℂ}
    (hcase : IsPlanarSimilarityCase g Ω ∨ IsPlanarReciprocalCase g Ω ∨
      IsPlanarSpiralSectorCase g Ω)
    {a : ℂ} (ha : a ∈ Ω) :
    ∃ S : ℂ → ℂ, IsEuclideanSimilarity S ∧ S '' Ω = g '' Ω ∧ S a = g a := by
  rcases hcase with ⟨a₁, b₁, ha₁, hsim⟩ | ⟨p, hp, A, B, hA, hdom, hrec⟩ |
      ⟨p, _, A, B, σ, θ, α, hA, _, hα, hα2, rfl, hsp⟩
  · refine ⟨fun z ↦ a₁ * z + b₁,
      isEuclideanSimilarity_complex_iff.mpr ⟨a₁, b₁, ha₁, Or.inl fun _ ↦ rfl⟩,
      Set.EqOn.image_eq (fun z hz ↦ (hsim z hz).symm), (hsim a ha).symm⟩
  · rcases hdom with rfl | ⟨θ, α, hα, hα2, rfl⟩
    · have ha_ne : a - p ≠ 0 := sub_ne_zero.mpr (by simpa using ha)
      let c₀ : ℂ := A / ((‖a - p‖ ^ 2 : ℝ) : ℂ)
      have hc₀ : c₀ ≠ 0 := div_ne_zero hA (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2
        (norm_ne_zero_iff.mpr ha_ne)))
      let S : ℂ → ℂ := fun z ↦ B + c₀ * star (z - p)
      refine ⟨S, ?_, ?_, ?_⟩
      · refine isEuclideanSimilarity_complex_iff.mpr
          ⟨c₀, B - c₀ * star p, hc₀, Or.inr fun z ↦ ?_⟩
        simp only [S, star_sub]
        ring
      · have hiso := isQuasihyperbolicIsometry_inv_compl_singleton hA B p
        have hg_img : g '' ({p}ᶜ : Set ℂ) = ({B}ᶜ : Set ℂ) := by
          rw [Set.EqOn.image_eq hrec, hiso.1.image_eq]
        have hS_img : S '' ({p}ᶜ : Set ℂ) = ({B}ᶜ : Set ℂ) := by
          ext w
          simp only [S, mem_image, mem_compl_iff, mem_singleton_iff]
          constructor
          · rintro ⟨z, hz, rfl⟩ heq
            have hmul0 : c₀ * star (z - p) = 0 := by linear_combination heq
            exact (mul_eq_zero.mp hmul0).elim hc₀ (fun hst ↦ hz (sub_eq_zero.mp
              (star_eq_zero.mp hst)))
          · intro hwB
            refine ⟨p + star ((w - B) / c₀), ?_, ?_⟩
            · intro hzp
              have hst0 : star ((w - B) / c₀) = 0 := by linear_combination hzp
              exact hwB (sub_eq_zero.mp (div_eq_zero_iff.mp (star_eq_zero.mp hst0) |>.resolve_right
                hc₀))
            · simp [mul_div_cancel₀ _ hc₀]
        rw [hS_img, hg_img]
      · have hconj : (a - p) * star (a - p) = ((‖a - p‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hdiv : star (a - p) / ((‖a - p‖ ^ 2 : ℝ) : ℂ) = (a - p)⁻¹ := by
          rw [← hconj]
          field_simp [ha_ne, star_ne_zero.mpr ha_ne]
          exact div_self (star_ne_zero.mpr ha_ne)
        rw [hrec a ha]
        dsimp only [S, c₀]
        rw [div_mul_eq_mul_div, mul_div_assoc, hdiv, div_eq_mul_inv]
    · have hp_not : p ∉ (p + ·) '' spiralDomain 0 θ α := by
        have hnot := hp.2
        rwa [hΩo.interior_eq] at hnot
      refine exists_similarity_map_basepoint_spiral hA hα hα2 (σ := 0) (B := B)
        (fun z hz ↦ ?_) ha
      rw [hrec z hz]
      obtain ⟨u, hu, rfl⟩ := hz
      have hu' : (p + u) - p ∈ spiralDomain 0 θ α := by simpa using hu
      rw [spiralPower_def, spiralParam_zero, neg_one_mul, Complex.exp_neg, exp_spiralLog hu',
        add_sub_cancel_left, div_eq_mul_inv]
  · exact exists_similarity_map_basepoint_spiral hA hα hα2 hsp ha

/-- **Basepoint-preserving similarity (`lem:pointed-similarity`, `eq:pointed-similarity`)**:
for any surjective quasihyperbolic isometry $f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$
between open connected proper planar domains and any $a \in \Omega$, there exist a Euclidean
similarity $S : \mathbb{C} \to \mathbb{C}$ and $c > 0$ such that
$|S(z) - S(w)| = c|z - w|$ for all $z, w \in \mathbb{C}$, $S(\Omega) = \Omega'$, $S(a) = f(a)$,
and $c = \delta_{\Omega'}(f(a)) / \delta_\Omega(a)$. -/
theorem exists_similarity_map_basepoint {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f) {a : ℂ} (ha : a ∈ Ω) :
    ∃ (S : ℂ → ℂ) (c : ℝ), IsEuclideanSimilarity S ∧ 0 < c ∧
      (∀ z w : ℂ, dist (S z) (S w) = c * dist z w) ∧
      S '' Ω = Ω' ∧ S a = f a ∧
      c = Metric.boundaryDist Ω' (f a) / Metric.boundaryDist Ω a := by
  obtain ⟨g, hconj, -, htrich⟩ :=
    planar_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso
  have hcase : IsPlanarSimilarityCase g Ω ∨ IsPlanarReciprocalCase g Ω ∨
      IsPlanarSpiralSectorCase g Ω := by
    rcases hconj with _ | _ <;> rcases htrich with h | h | h
    all_goals first | exact Or.inl h.1 | exact Or.inr (Or.inl h.2.1) |
      exact Or.inr (Or.inr h.2.2)
  obtain ⟨S₀, hS₀, hS₀_img, hS₀_a⟩ := exists_similarity_map_basepoint_holomorphic hΩo hcase ha
  have hf_img : f '' Ω = Ω' := hiso.1.image_eq
  have ⟨S, hS_sim, hS_img, hS_a⟩ :
      ∃ S : ℂ → ℂ, IsEuclideanSimilarity S ∧ S '' Ω = Ω' ∧ S a = f a := by
    rcases hconj with rfl | rfl
    · exact ⟨S₀, hS₀, hS₀_img.trans hf_img, hS₀_a⟩
    · obtain ⟨c, Q, b, hc, hSeq⟩ := hS₀
      refine ⟨star ∘ S₀, ⟨c, Q.trans Complex.conjLIE, star b, hc, fun z ↦ ?_⟩, ?_, ?_⟩
      · simp only [Function.comp_apply, hSeq z, LinearIsometryEquiv.trans_apply,
          Complex.conjLIE_apply, Complex.star_def, map_add, Complex.real_smul, map_mul,
          Complex.conj_ofReal]
      · have hstar_img : star '' ((star ∘ f) '' Ω) = f '' Ω := by
          ext w
          simp only [mem_image, Function.comp_apply]
          exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hw⟩ ↦ ⟨z, hz, by simpa using hw⟩,
            fun ⟨z, hz, hw⟩ ↦ ⟨star (f z), ⟨z, hz, rfl⟩, by simpa using hw⟩⟩
        rw [image_comp, hS₀_img, hstar_img, hf_img]
      · simp only [Function.comp_apply, hS₀_a, star_star]
  obtain ⟨c, Q, b, hc, hSeq⟩ := hS_sim
  refine ⟨S, c, ⟨c, Q, b, hc, hSeq⟩, hc, fun z w ↦ ?_, hS_img, hS_a, ?_⟩
  · rw [hSeq z, hSeq w, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc, ← Q.map_sub, Q.norm_map, ← dist_eq_norm]
  · have hbd : Metric.boundaryDist Ω' (f a) = c * Metric.boundaryDist Ω a := by
      have hS_fun : S = fun z ↦ b + c • Q z := funext hSeq
      rw [← hS_img, ← hS_a, hS_fun]
      exact boundaryDist_similarity b hc Q Ω a
    have hδa : 0 < Metric.boundaryDist Ω a := Metric.boundaryDist_pos_of_isOpen hΩo hΩne ha
    exact eq_div_of_mul_eq hδa.ne' hbd.symm

end PointedSimilarity

/-! ### 3. Pointed orthogonal equivalence (`eq:pointed-orthogonal-equivalence`) -/

section OrthogonalEquivalence

/-- **Pointed orthogonal equivalence (`eq:pointed-orthogonal-equivalence`)**: if $D, U \subsetneq
\mathbb{C}$ are open connected proper planar domains containing $0$ with $\delta_D(0) =
\delta_U(0)$ and a pointed quasihyperbolic isometry $\Phi : (D, k_D; 0) \simeq (U, k_U; 0)$, then
there exists $Q \in O(2)$ (`Q : ℂ ≃ₗᵢ[ℝ] ℂ`) such that $Q(D) = U$. -/
theorem exists_linearIsometryEquiv_image_eq_of_pointed_quasihyperbolic_isometry
    {D U : Set ℂ} (hDo : IsOpen D) (hDc : IsConnected D) (hDne : Dᶜ.Nonempty)
    (hUo : IsOpen U) (hUc : IsConnected U) (hUne : Uᶜ.Nonempty)
    (h0D : (0 : ℂ) ∈ D) (h0U : (0 : ℂ) ∈ U)
    (hbd0 : Metric.boundaryDist D 0 = Metric.boundaryDist U 0)
    (Φ : @IsometryEquiv D U
      (Metric.quasihyperbolicMetricSpace hDo hDc hDne).toPseudoEMetricSpace
      (Metric.quasihyperbolicMetricSpace hUo hUc hUne).toPseudoEMetricSpace)
    (hΦ0 : Φ ⟨0, h0D⟩ = ⟨0, h0U⟩) :
    ∃ Q : ℂ ≃ₗᵢ[ℝ] ℂ, Q '' D = U := by
  classical
  let instD := Metric.quasihyperbolicMetricSpace hDo hDc hDne
  let instU := Metric.quasihyperbolicMetricSpace hUo hUc hUne
  let Φeq : D ≃ U := @IsometryEquiv.toEquiv D U instD.toPseudoEMetricSpace
    instU.toPseudoEMetricSpace Φ
  let f : ℂ → ℂ := fun z ↦ if hz : z ∈ D then (Φeq ⟨z, hz⟩).1 else 0
  have hiso : IsQuasihyperbolicIsometry D U f := by
    refine ⟨⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun w hw ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
    · simp only [f, dite_eq_left hz]
      exact (Φeq ⟨z, hz⟩).2
    · simp only [f, dite_eq_left hz₁, dite_eq_left hz₂] at h
      have hsub : Φeq ⟨z₁, hz₁⟩ = Φeq ⟨z₂, hz₂⟩ := Subtype.ext h
      exact congrArg Subtype.val (Φeq.injective hsub)
    · refine ⟨(Φeq.symm ⟨w, hw⟩).1, (Φeq.symm ⟨w, hw⟩).2, ?_⟩
      simp only [f, dite_eq_left (Φeq.symm ⟨w, hw⟩).2, Φeq.apply_symm_apply]
    · simp only [f, dite_eq_left hx, dite_eq_left hy]
      have hdist := @IsometryEquiv.dist_eq D U instD.toPseudoMetricSpace
        instU.toPseudoMetricSpace Φ ⟨x, hx⟩ ⟨y, hy⟩
      rw [quasihyperbolicMetricSpace_dist, quasihyperbolicMetricSpace_dist] at hdist
      exact hdist
  obtain ⟨S, c, hS, hc, _, hS_img, hS0, hc_eq⟩ :=
    exists_similarity_map_basepoint hDo hDc hDne hUo hUc hUne hiso h0D
  obtain ⟨c', Q, b, hc', hSeq⟩ := hS
  have hf0 : f 0 = 0 := by
    change (if hz : (0 : ℂ) ∈ D then (Φ ⟨0, hz⟩).1 else 0) = 0
    simp only [dite_eq_left h0D, hΦ0]
  have hb0 : b = 0 := by
    have h0 : b + c' • Q 0 = 0 := by rw [← hSeq 0, hS0, hf0]
    simpa using h0
  have hbd_eq : Metric.boundaryDist U 0 = c' * Metric.boundaryDist D 0 := by
    have hS_fun : S = fun z ↦ (0 : ℂ) + c' • Q z := funext fun z ↦ by rw [hSeq z, hb0]
    have hS0' : S 0 = 0 := by rw [hS0, hf0]
    calc Metric.boundaryDist U 0
        = Metric.boundaryDist (S '' D) (S 0) := by rw [hS_img, hS0']
      _ = Metric.boundaryDist ((fun z ↦ (0 : ℂ) + c' • Q z) '' D) (0 + c' • Q 0) := by
          rw [hS_fun]
      _ = c' * Metric.boundaryDist D 0 := boundaryDist_similarity 0 hc' Q D 0
  have hδ0 : 0 < Metric.boundaryDist D 0 := Metric.boundaryDist_pos_of_isOpen hDo hDne h0D
  have hc'1 : c' = 1 := by
    rw [← hbd0] at hbd_eq
    have hmul : c' * Metric.boundaryDist D 0 = 1 * Metric.boundaryDist D 0 := by
      linarith
    exact mul_right_cancel₀ hδ0.ne' hmul
  refine ⟨Q, ?_⟩
  rw [← hS_img]
  ext w
  simp only [mem_image, hSeq, hb0, hc'1, one_smul, zero_add]

end OrthogonalEquivalence

/-! ### 4. Planar pointed Gromov--Hausdorff characterization (`thm:planar-pgh`) -/

section PlanarPGH

/-- Normalizing similarity $S(z) = a + \frac{\delta_\Omega(a)}{\delta_{\Omega'}(a')} Q(z - a')$
mapping $(\Omega', a')$ to a normalized domain at basepoint $a$ with equal boundary distance at
$a$ (`eq:planar-pgh-similarities`). -/
noncomputable def normalizingSimilarity (Ω Ω' : Set ℂ) (a a' : ℂ) (Q : ℂ ≃ₗᵢ[ℝ] ℂ)
    (z : ℂ) : ℂ :=
  a + (Metric.boundaryDist Ω a / Metric.boundaryDist Ω' a') • Q (z - a')

/-- Definitional unfolding of `normalizingSimilarity`. -/
lemma normalizingSimilarity_def (Ω Ω' : Set ℂ) (a a' : ℂ) (Q : ℂ ≃ₗᵢ[ℝ] ℂ) :
    normalizingSimilarity Ω Ω' a a' Q =
      fun z ↦ a + (Metric.boundaryDist Ω a / Metric.boundaryDist Ω' a') • Q (z - a') :=
  rfl

/-- Application formula for `normalizingSimilarity`. -/
@[simp, grind =]
lemma normalizingSimilarity_apply (Ω Ω' : Set ℂ) (a a' : ℂ) (Q : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) :
    normalizingSimilarity Ω Ω' a a' Q z =
      a + (Metric.boundaryDist Ω a / Metric.boundaryDist Ω' a') • Q (z - a') :=
  rfl

private lemma normalizingSimilarity_eq_add_smul (Ω Ω' : Set ℂ) (a a' : ℂ) (Q : ℂ ≃ₗᵢ[ℝ] ℂ) :
    normalizingSimilarity Ω Ω' a a' Q =
      fun z ↦ (a - (Metric.boundaryDist Ω a / Metric.boundaryDist Ω' a') • Q a') +
        (Metric.boundaryDist Ω a / Metric.boundaryDist Ω' a') • Q z := by
  ext z
  simp only [normalizingSimilarity_apply, map_sub, smul_sub]
  abel

private lemma exists_linearIsometry_boundaryDist_approx_of_normalized_tendstoPointedGH
    {U_j : ℕ → Set ℂ} (hUjo : ∀ j, IsOpen (U_j j)) (hUjc : ∀ j, IsConnected (U_j j))
    (hUjne : ∀ j, (U_j j)ᶜ.Nonempty) (h0Uj : ∀ j, (0 : ℂ) ∈ U_j j)
    (hbd0Uj : ∀ j, Metric.boundaryDist (U_j j) 0 = 1)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (hUne : Uᶜ.Nonempty)
    (h0U : (0 : ℂ) ∈ U) (hbd0U : Metric.boundaryDist U 0 = 1)
    (hpgh : @GromovHausdorff.TendstoPointedGH (fun j ↦ U_j j)
      (fun j ↦ (Metric.quasihyperbolicMetricSpace (hUjo j) (hUjc j) (hUjne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨0, h0Uj j⟩)
      U (Metric.quasihyperbolicMetricSpace hUo hUc hUne).toPseudoMetricSpace ⟨0, h0U⟩) :
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ Q : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z ∈ U ∩ Metric.ball 0 R,
        |Metric.boundaryDist (Q '' U_j j) z - Metric.boundaryDist U z| < ε := by
  intro R hR ε hε
  by_contra hnot
  have hfreq : ∀ n : ℕ, ∃ j > n, ∀ Q : ℂ ≃ₗᵢ[ℝ] ℂ, ∃ z ∈ U ∩ Metric.ball 0 R,
      ε ≤ |Metric.boundaryDist (Q '' U_j j) z - Metric.boundaryDist U z| := by
    intro n
    by_contra hnone
    push Not at hnone
    apply hnot
    rw [eventually_atTop]
    exact ⟨n + 1, fun j hj ↦ hnone j (by omega)⟩
  let ψ_aux : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq prev).choose
  have hψ_spec : ∀ k : ℕ, ∀ Q : ℂ ≃ₗᵢ[ℝ] ℂ, ∃ z ∈ U ∩ Metric.ball 0 R,
      ε ≤ |Metric.boundaryDist (Q '' U_j (ψ_aux k)) z - Metric.boundaryDist U z| := by
    intro k
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ k => exact (hfreq (ψ_aux k)).choose_spec.2
  have hψ_mono : StrictMono ψ_aux := strictMono_nat_of_lt_succ fun k ↦
    (hfreq (ψ_aux k)).choose_spec.1
  obtain ⟨φ, φlim, _, _, _, _, hunif, hDo, hDc, hDne, h0D, hEqOn, hbdD0, Φ, hΦ0⟩ :=
    Metric.exists_subseq_limitDomain_of_tendstoPointedGH_quasihyperbolic
      hUjo hUjc hUjne hUo hUc hUne h0Uj h0U hbd0Uj hpgh hψ_mono
  obtain ⟨Q, hQ⟩ :=
    exists_linearIsometryEquiv_image_eq_of_pointed_quasihyperbolic_isometry
      hDo hDc hDne hUo hUc hUne h0D h0U (hbdD0.trans hbd0U.symm) Φ hΦ0
  let K : Set ℂ := Q.symm '' Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).image Q.symm.continuous
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.mp (hunif K hK_compact) ε hε).exists
  obtain ⟨z, ⟨hzU, hzball⟩, hcontra⟩ := hψ_spec (φ m) Q
  have hwK : Q.symm z ∈ K := ⟨z, ball_subset_closedBall hzball, rfl⟩
  have hwD : Q.symm z ∈ connectedComponentIn {x : ℂ | 0 < φlim x} 0 := by
    have hzQ : z ∈ Q '' connectedComponentIn {x : ℂ | 0 < φlim x} 0 := hQ.symm ▸ hzU
    obtain ⟨w, hw, hwz⟩ := hzQ
    simpa [← hwz] using hw
  have hdist_lim : dist (φlim (Q.symm z)) (Metric.boundaryDist (U_j (ψ_aux (φ m))) (Q.symm z)) <
      ε := hm (Q.symm z) hwK
  have hbd_U : Metric.boundaryDist U z = φlim (Q.symm z) := by
    calc Metric.boundaryDist U z
        = Metric.boundaryDist (Q '' connectedComponentIn {x : ℂ | 0 < φlim x} 0)
            (Q (Q.symm z)) := by rw [hQ, Q.apply_symm_apply]
      _ = Metric.boundaryDist (connectedComponentIn {x : ℂ | 0 < φlim x} 0) (Q.symm z) :=
          Metric.boundaryDist_linearIsometry Q _ _
      _ = φlim (Q.symm z) := (hEqOn hwD).symm
  have hbd_Uj : Metric.boundaryDist (Q '' U_j (ψ_aux (φ m))) z =
      Metric.boundaryDist (U_j (ψ_aux (φ m))) (Q.symm z) := by
    calc Metric.boundaryDist (Q '' U_j (ψ_aux (φ m))) z
        = Metric.boundaryDist (Q '' U_j (ψ_aux (φ m))) (Q (Q.symm z)) := by
          rw [Q.apply_symm_apply]
      _ = Metric.boundaryDist (U_j (ψ_aux (φ m))) (Q.symm z) :=
          Metric.boundaryDist_linearIsometry Q _ _
  rw [hbd_Uj, hbd_U, ← Real.dist_eq, dist_comm] at hcontra
  linarith

private lemma exists_seq_linearIsometry_boundaryDist_tendstoUniformlyOn_of_normalized
    {U_j : ℕ → Set ℂ} (hUjo : ∀ j, IsOpen (U_j j)) (hUjc : ∀ j, IsConnected (U_j j))
    (hUjne : ∀ j, (U_j j)ᶜ.Nonempty) (h0Uj : ∀ j, (0 : ℂ) ∈ U_j j)
    (hbd0Uj : ∀ j, Metric.boundaryDist (U_j j) 0 = 1)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (hUne : Uᶜ.Nonempty)
    (h0U : (0 : ℂ) ∈ U) (hbd0U : Metric.boundaryDist U 0 = 1)
    (hpgh : @GromovHausdorff.TendstoPointedGH (fun j ↦ U_j j)
      (fun j ↦ (Metric.quasihyperbolicMetricSpace (hUjo j) (hUjc j) (hUjne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨0, h0Uj j⟩)
      U (Metric.quasihyperbolicMetricSpace hUo hUc hUne).toPseudoMetricSpace ⟨0, h0U⟩) :
    ∃ Q : ℕ → (ℂ ≃ₗᵢ[ℝ] ℂ), ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun j z ↦ Metric.boundaryDist (Q j '' U_j j) z)
        (Metric.boundaryDist U) atTop (U ∩ Metric.ball 0 R) := by
  classical
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∃ Q : ℂ ≃ₗᵢ[ℝ] ℂ,
      ∀ z ∈ U ∩ Metric.ball 0 (k + 1 : ℝ),
        |Metric.boundaryDist (Q '' U_j j) z - Metric.boundaryDist U z| < 1 / (k + 1 : ℝ) :=
    fun k ↦ eventually_atTop.mp
      (exists_linearIsometry_boundaryDist_approx_of_normalized_tendstoPointedGH
        hUjo hUjc hUjne h0Uj hbd0Uj hUo hUc hUne h0U hbd0U hpgh
        (k + 1 : ℝ) (by positivity) (1 / (k + 1 : ℝ)) (by positivity))
  choose Nraw hNraw using hstep
  let N : ℕ → ℕ := Nat.rec (Nraw 0) fun k prev ↦ max (prev + 1) (Nraw (k + 1))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self (N k)).trans_le (le_max_left _ _)
  have hNraw_le : ∀ k : ℕ, Nraw k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hex_lt : ∀ j : ℕ, ∃ k : ℕ, j < N k := fun j ↦
    ⟨j + 1, (Nat.lt_succ_self j).trans_le (hN_mono.id_le (j + 1))⟩
  let idx : ℕ → ℕ := fun j ↦ @Nat.find (fun k ↦ j < N k) (Classical.decPred _) (hex_lt j) - 1
  have hidx_bounds : ∀ j ≥ N 0, N (idx j) ≤ j ∧ j < N (idx j + 1) := by
    intro j hj
    let m : ℕ := @Nat.find (fun k ↦ j < N k) (Classical.decPred _) (hex_lt j)
    have hm_spec : j < N m := @Nat.find_spec (fun k ↦ j < N k) (Classical.decPred _) (hex_lt j)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_spec
      omega
    have hm_eq : idx j + 1 = m := by
      dsimp only [idx]
      omega
    refine ⟨?_, by rwa [hm_eq]⟩
    have hm_prev : ¬ (j < N (idx j)) :=
      @Nat.find_min (fun k ↦ j < N k) (Classical.decPred _) (hex_lt j) (idx j) (by omega)
    omega
  have hpick : ∀ j : ℕ, ∃ Q : ℂ ≃ₗᵢ[ℝ] ℂ,
      N 0 ≤ j → ∀ z ∈ U ∩ Metric.ball 0 (idx j + 1 : ℝ),
        |Metric.boundaryDist (Q '' U_j j) z - Metric.boundaryDist U z| <
          1 / (idx j + 1 : ℝ) := by
    intro j
    rcases le_or_gt (N 0) j with hj | hj
    · obtain ⟨Q, hQ⟩ := hNraw (idx j) j ((hNraw_le (idx j)).trans (hidx_bounds j hj).1)
      exact ⟨Q, fun _ ↦ hQ⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, fun h ↦ absurd h hj.not_ge⟩
  choose Q hQ using hpick
  refine ⟨Q, fun R hR ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt R
  obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hε
  let k₀ : ℕ := max k₁ k₂
  rw [eventually_atTop]
  refine ⟨N k₀, fun j hj z hz ↦ ?_⟩
  have hj0 : N 0 ≤ j := (hN_mono.monotone (Nat.zero_le k₀)).trans hj
  have hlt_N : N k₀ < N (idx j + 1) := hj.trans_lt (hidx_bounds j hj0).2
  have hk₀_le : k₀ ≤ idx j := by
    have hlt : k₀ < idx j + 1 := hN_mono.lt_iff_lt.mp hlt_N
    omega
  have hk₁_le : k₁ ≤ idx j := (le_max_left k₁ k₂).trans hk₀_le
  have hk₂_le : k₂ ≤ idx j := (le_max_right k₁ k₂).trans hk₀_le
  have hR_le : R ≤ (idx j + 1 : ℝ) := by
    have hk₁R : R < (k₁ : ℝ) := hk₁
    have hcast : (k₁ : ℝ) ≤ idx j := Nat.cast_le.mpr hk₁_le
    linarith
  have hz_mem : z ∈ U ∩ Metric.ball 0 (idx j + 1 : ℝ) :=
    ⟨hz.1, Metric.ball_subset_ball hR_le hz.2⟩
  have hlt_eps : 1 / (idx j + 1 : ℝ) < ε := by
    have h1 : (k₂ : ℝ) + 1 ≤ (idx j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk₂_le
    have hle : 1 / ((idx j : ℝ) + 1) ≤ 1 / ((k₂ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    exact hle.trans_lt hk₂
  rw [Real.dist_eq, abs_sub_comm]
  exact (hQ j hj0 z hz_mem).trans hlt_eps

/-- **Characterization of planar pointed Gromov--Hausdorff convergence (`thm:planar-pgh`)**:
for open connected proper planar domains $\Omega, \Omega_j \subsetneq \mathbb{C}$ with
$a \in \Omega$ and $a_j \in \Omega_j$, the pointed quasihyperbolic spaces
$(\Omega_j, k_{\Omega_j}; a_j)$ converge in the pointed Gromov--Hausdorff sense to
$(\Omega, k_\Omega; a)$ if and only if there exist $Q_j \in O(2)$ such that the normalizing
similarities $S_j(z) = a + \frac{\delta_\Omega(a)}{\delta_{\Omega_j}(a_j)} Q_j(z - a_j)$
satisfy $d_{S_j(\Omega_j)} \to \delta_\Omega$ uniformly on $\Omega \cap B(a, R)$ for every
$R > 0$. -/
theorem planar_tendstoPointedGH_iff_tendstoUniformlyOn
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    {a : ℂ} (ha : a ∈ Ω)
    {Ω_j : ℕ → Set ℂ} (hΩjo : ∀ j, IsOpen (Ω_j j)) (hΩjc : ∀ j, IsConnected (Ω_j j))
    (hΩjne : ∀ j, (Ω_j j)ᶜ.Nonempty)
    {a_j : ℕ → ℂ} (ha_j : ∀ j, a_j j ∈ Ω_j j) :
    @GromovHausdorff.TendstoPointedGH (fun j ↦ Ω_j j)
      (fun j ↦ (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j) (hΩjne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨a_j j, ha_j j⟩)
      Ω (Metric.quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ ↔
      ∃ Q : ℕ → (ℂ ≃ₗᵢ[ℝ] ℂ), ∀ R : ℝ, 0 < R →
        TendstoUniformlyOn
          (fun j z ↦ Metric.boundaryDist
            (normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j) z)
          (Metric.boundaryDist Ω) atTop (Ω ∩ Metric.ball a R) := by
  constructor
  · intro hpgh
    let r : ℝ := Metric.boundaryDist Ω a
    have hr : 0 < r := Metric.boundaryDist_pos_of_isOpen hΩo hΩne ha
    let r_j : ℕ → ℝ := fun j ↦ Metric.boundaryDist (Ω_j j) (a_j j)
    have hr_j : ∀ j, 0 < r_j j := fun j ↦
      Metric.boundaryDist_pos_of_isOpen (hΩjo j) (hΩjne j) (ha_j j)
    let T_fun : ℂ → ℂ := fun z ↦ (-(r⁻¹ • a)) + r⁻¹ • (LinearIsometryEquiv.refl ℝ ℂ z)
    let T_j_fun : ℕ → ℂ → ℂ := fun j z ↦
      (-((r_j j)⁻¹ • a_j j)) + (r_j j)⁻¹ • (LinearIsometryEquiv.refl ℝ ℂ z)
    let U : Set ℂ := T_fun '' Ω
    let U_j : ℕ → Set ℂ := fun j ↦ T_j_fun j '' Ω_j j
    have hU_props := similarity_image_props hΩo hΩc hΩne (-(r⁻¹ • a)) (inv_pos.mpr hr)
      (LinearIsometryEquiv.refl ℝ ℂ)
    have hUj_props := fun j ↦ similarity_image_props (hΩjo j) (hΩjc j) (hΩjne j)
      (-((r_j j)⁻¹ • a_j j)) (inv_pos.mpr (hr_j j)) (LinearIsometryEquiv.refl ℝ ℂ)
    have h0U : (0 : ℂ) ∈ U := ⟨a, ha, by simp [T_fun]⟩
    have h0Uj : ∀ j, (0 : ℂ) ∈ U_j j := fun j ↦ ⟨a_j j, ha_j j, by simp [T_j_fun]⟩
    have hbd0U : Metric.boundaryDist U 0 = 1 := by
      have h0 : T_fun a = 0 := by simp [T_fun]
      rw [← h0]
      change Metric.boundaryDist
          ((fun z ↦ (-(r⁻¹ • a)) + r⁻¹ • LinearIsometryEquiv.refl ℝ ℂ z) '' Ω)
          (-(r⁻¹ • a) + r⁻¹ • LinearIsometryEquiv.refl ℝ ℂ a) = 1
      rw [boundaryDist_similarity (-(r⁻¹ • a)) (inv_pos.mpr hr) (LinearIsometryEquiv.refl ℝ ℂ) Ω a,
        inv_mul_cancel₀ hr.ne']
    have hbd0Uj : ∀ j, Metric.boundaryDist (U_j j) 0 = 1 := fun j ↦ by
      have h0 : T_j_fun j (a_j j) = 0 := by simp [T_j_fun]
      rw [← h0]
      change Metric.boundaryDist
          ((fun z ↦ (-((r_j j)⁻¹ • a_j j)) + (r_j j)⁻¹ • LinearIsometryEquiv.refl ℝ ℂ z) '' Ω_j j)
          (-((r_j j)⁻¹ • a_j j) + (r_j j)⁻¹ • LinearIsometryEquiv.refl ℝ ℂ (a_j j)) = 1
      rw [boundaryDist_similarity (-((r_j j)⁻¹ • a_j j)) (inv_pos.mpr (hr_j j))
        (LinearIsometryEquiv.refl ℝ ℂ) (Ω_j j) (a_j j), inv_mul_cancel₀ (hr_j j).ne']
    let e_U := similarityQuasihyperbolicIsometryEquiv hΩo hΩc hΩne (-(r⁻¹ • a))
      (inv_pos.mpr hr) (LinearIsometryEquiv.refl ℝ ℂ)
    let e_Uj := fun j ↦ similarityQuasihyperbolicIsometryEquiv (hΩjo j) (hΩjc j) (hΩjne j)
      (-((r_j j)⁻¹ • a_j j)) (inv_pos.mpr (hr_j j)) (LinearIsometryEquiv.refl ℝ ℂ)
    have he_U0 : e_U ⟨a, ha⟩ = ⟨0, h0U⟩ := by
      apply Subtype.ext
      change -(r⁻¹ • a) + r⁻¹ • (LinearIsometryEquiv.refl ℝ ℂ a) = 0
      simp
    have he_Uj0 : ∀ j, e_Uj j ⟨a_j j, ha_j j⟩ = ⟨0, h0Uj j⟩ := fun j ↦ by
      apply Subtype.ext
      change -((r_j j)⁻¹ • a_j j) + (r_j j)⁻¹ • (LinearIsometryEquiv.refl ℝ ℂ (a_j j)) = 0
      simp
    have hpgh_U : @GromovHausdorff.TendstoPointedGH (fun j ↦ U_j j)
        (fun j ↦ (Metric.quasihyperbolicMetricSpace (hUj_props j).1 (hUj_props j).2.1
          (hUj_props j).2.2).toPseudoMetricSpace)
        (fun j ↦ ⟨0, h0Uj j⟩)
        U (Metric.quasihyperbolicMetricSpace hU_props.1 hU_props.2.1
          hU_props.2.2).toPseudoMetricSpace
        ⟨0, h0U⟩ := by
      have h1 := @GromovHausdorff.TendstoPointedGH.congr_right (fun j ↦ Ω_j j)
        (fun j ↦ (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j)
          (hΩjne j)).toPseudoMetricSpace)
        (fun j ↦ ⟨a_j j, ha_j j⟩)
        Ω (Metric.quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩
        U (Metric.quasihyperbolicMetricSpace hU_props.1 hU_props.2.1
          hU_props.2.2).toPseudoMetricSpace e_U hpgh
      rw [he_U0] at h1
      have h2 := @tendstoPointedGH_congr_left (fun j ↦ Ω_j j)
        (fun j ↦ (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j)
          (hΩjne j)).toPseudoMetricSpace)
        (fun j ↦ U_j j)
        (fun j ↦ (Metric.quasihyperbolicMetricSpace (hUj_props j).1 (hUj_props j).2.1
          (hUj_props j).2.2).toPseudoMetricSpace)
        (fun j ↦ ⟨a_j j, ha_j j⟩)
        U (Metric.quasihyperbolicMetricSpace hU_props.1 hU_props.2.1
          hU_props.2.2).toPseudoMetricSpace ⟨0, h0U⟩ e_Uj h1
      simpa only [he_Uj0] using h2
    obtain ⟨Q, hQ_unif⟩ := exists_seq_linearIsometry_boundaryDist_tendstoUniformlyOn_of_normalized
      (fun j ↦ (hUj_props j).1) (fun j ↦ (hUj_props j).2.1) (fun j ↦ (hUj_props j).2.2)
      h0Uj hbd0Uj hU_props.1 hU_props.2.1 hU_props.2.2 h0U hbd0U hpgh_U
    refine ⟨Q, fun R hR ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev := (Metric.tendstoUniformlyOn_iff.mp (hQ_unif (r⁻¹ * R) (mul_pos (inv_pos.mpr hr) hR)))
      (ε / r) (div_pos hε hr)
    filter_upwards [hev] with j hj z hz
    let w : ℂ := T_fun z
    have hwU : w ∈ U := ⟨z, hz.1, rfl⟩
    have hwball : w ∈ Metric.ball 0 (r⁻¹ * R) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hw_eq : w = r⁻¹ • (z - a) := by
        simp only [w, T_fun, LinearIsometryEquiv.coe_refl, id_eq, smul_sub]
        abel
      rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2)
        (inv_pos.mpr hr)
    have hS_img : normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j =
        (fun u ↦ a + r • (LinearIsometryEquiv.refl ℝ ℂ u)) '' (Q j '' U_j j) := by
      rw [image_image, image_image]
      refine image_congr fun x _ ↦ ?_
      simp only [normalizingSimilarity_apply, T_j_fun, LinearIsometryEquiv.coe_refl, id_eq,
        map_add, map_neg, map_smul, smul_add, smul_neg, smul_smul, r, r_j]
      congr 1
      rw [(Q j).map_sub, smul_sub, div_eq_mul_inv]
      abel
    have hΩ_img : Ω = (fun u ↦ a + r • (LinearIsometryEquiv.refl ℝ ℂ u)) '' U := by
      rw [image_image]
      ext x
      simp only [mem_image, T_fun, LinearIsometryEquiv.coe_refl, id_eq]
      constructor
      · intro hx
        refine ⟨x, hx, ?_⟩
        simp_rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      · rintro ⟨y, hy, rfl⟩
        have hxy : a + (r • -(r⁻¹ • a) + r • r⁻¹ • y) = y := by
          simp_rw [smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          abel
        simpa only [smul_add, hxy] using hy
    have hz_eq : a + r • (LinearIsometryEquiv.refl ℝ ℂ w) = z := by
      change a + r • (-(r⁻¹ • a) + r⁻¹ • z) = z
      simp_rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have hbd1 : Metric.boundaryDist (normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j) z =
        r * Metric.boundaryDist (Q j '' U_j j) w := by
      rw [hS_img, ← hz_eq]
      exact boundaryDist_similarity a hr (LinearIsometryEquiv.refl ℝ ℂ) (Q j '' U_j j) w
    have hbd2 : Metric.boundaryDist Ω z = r * Metric.boundaryDist U w := by
      nth_rw 1 [hΩ_img]
      rw [← hz_eq]
      exact boundaryDist_similarity a hr (LinearIsometryEquiv.refl ℝ ℂ) U w
    rw [Real.dist_eq, hbd1, hbd2, ← mul_sub, abs_mul, abs_of_pos hr]
    calc r * |Metric.boundaryDist U w - Metric.boundaryDist (Q j '' U_j j) w|
        = r * dist (Metric.boundaryDist U w) (Metric.boundaryDist (Q j '' U_j j) w) := by
          rw [Real.dist_eq]
      _ < r * (ε / r) := mul_lt_mul_of_pos_left (hj w ⟨hwU, hwball⟩) hr
      _ = ε := mul_div_cancel₀ ε hr.ne'
  · rintro ⟨Q, hQ_unif⟩
    let r : ℝ := Metric.boundaryDist Ω a
    have hr : 0 < r := Metric.boundaryDist_pos_of_isOpen hΩo hΩne ha
    let r_j : ℕ → ℝ := fun j ↦ Metric.boundaryDist (Ω_j j) (a_j j)
    have hr_j : ∀ j, 0 < r_j j := fun j ↦
      Metric.boundaryDist_pos_of_isOpen (hΩjo j) (hΩjne j) (ha_j j)
    let c_j : ℕ → ℝ := fun j ↦ r / r_j j
    have hc_j : ∀ j, 0 < c_j j := fun j ↦ div_pos hr (hr_j j)
    let b_j : ℕ → ℂ := fun j ↦ a - c_j j • Q j (a_j j)
    let V_j : ℕ → Set ℂ := fun j ↦ (fun z ↦ b_j j + c_j j • Q j z) '' Ω_j j
    have hV_eq : ∀ j, V_j j = normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j :=
      fun j ↦ by
        simp only [V_j, normalizingSimilarity_eq_add_smul, b_j, c_j, r, r_j]
    have hV_props : ∀ j, IsOpen (V_j j) ∧ IsConnected (V_j j) ∧ (V_j j)ᶜ.Nonempty := fun j ↦
      similarity_image_props (hΩjo j) (hΩjc j) (hΩjne j) (b_j j) (hc_j j) (Q j)
    have haVj : ∀ j, a ∈ V_j j := fun j ↦ by
      rw [hV_eq j]
      exact ⟨a_j j, ha_j j, by simp [normalizingSimilarity_apply]⟩
    have hK_unif : ∀ R : ℝ, 0 < R →
        TendstoUniformlyOn (fun j ↦ Metric.boundaryDist (V_j j)) (Metric.boundaryDist Ω) atTop
          {x ∈ Ω | Metric.quasihyperbolicDist Ω a x ≤ R} := by
      intro R _
      let instΩ := Metric.quasihyperbolicMetricSpace hΩo hΩc hΩne
      have hproper : @ProperSpace Ω instΩ.toPseudoMetricSpace :=
        Metric.properSpace_quasihyperbolicMetricSpace hΩo hΩc hΩne
      have hball_comp : IsCompact (@Metric.closedBall Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ R) :=
        @isCompact_closedBall Ω instΩ.toPseudoMetricSpace hproper ⟨a, ha⟩ R
      have himg : Subtype.val '' (@Metric.closedBall Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ R) =
          {x ∈ Ω | Metric.quasihyperbolicDist Ω a x ≤ R} := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
            quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hw
          exact ⟨w.2, hw⟩
        · rintro ⟨hz, hle⟩
          refine ⟨⟨z, hz⟩, ?_, rfl⟩
          rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
            quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm]
          exact hle
      have hK_compact : IsCompact {x ∈ Ω | Metric.quasihyperbolicDist Ω a x ≤ R} := by
        rw [← himg]
        exact hball_comp.image continuous_subtype_val
      obtain ⟨R₀, hR₀⟩ := hK_compact.isBounded.subset_closedBall a
      let R' : ℝ := max 1 (R₀ + 1)
      have hK_sub : {x ∈ Ω | Metric.quasihyperbolicDist Ω a x ≤ R} ⊆ Ω ∩ Metric.ball a R' :=
        fun z hz ↦ ⟨hz.1, mem_ball.mpr ((mem_closedBall.mp (hR₀ hz)).trans_lt
          (lt_of_lt_of_le (lt_add_one R₀) (le_max_right _ _)))⟩
      have hunif := (hQ_unif R' (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mono hK_sub
      simpa only [← hV_eq] using hunif
    have hpgh_V : @GromovHausdorff.TendstoPointedGH (fun j ↦ V_j j)
        (fun j ↦ (Metric.quasihyperbolicMetricSpace (hV_props j).1 (hV_props j).2.1
          (hV_props j).2.2).toPseudoMetricSpace)
        (fun j ↦ ⟨a, haVj j⟩)
        Ω (Metric.quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ :=
      Metric.tendstoPointedGH_quasihyperbolic_of_boundaryDist_sub_tendstoUniformlyOn
        hΩo hΩc hΩne (fun j ↦ (hV_props j).1) (fun j ↦ (hV_props j).2.1)
        (fun j ↦ (hV_props j).2.2) ha (Eventually.of_forall fun _ ↦ rfl) hK_unif
    let e_raw := fun j ↦ similarityQuasihyperbolicIsometryEquiv (hΩjo j) (hΩjc j) (hΩjne j)
      (b_j j) (hc_j j) (Q j)
    let e_j : ∀ j, @IsometryEquiv (V_j j) (Ω_j j)
        (Metric.quasihyperbolicMetricSpace (hV_props j).1 (hV_props j).2.1
          (hV_props j).2.2).toPseudoEMetricSpace
        (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j)
          (hΩjne j)).toPseudoEMetricSpace :=
      fun j ↦ @IsometryEquiv.symm (Ω_j j) (V_j j)
        (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j) (hΩjne j)).toPseudoEMetricSpace
        (Metric.quasihyperbolicMetricSpace (hV_props j).1 (hV_props j).2.1
          (hV_props j).2.2).toPseudoEMetricSpace
        (e_raw j)
    have he_j0 : ∀ j, e_j j ⟨a, haVj j⟩ = ⟨a_j j, ha_j j⟩ := fun j ↦ by
      apply Subtype.ext
      change (Q j).symm ((c_j j)⁻¹ • (a - b_j j)) = a_j j
      dsimp only [b_j]
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (hc_j j).ne', one_smul,
        (Q j).symm_apply_apply]
    have hpgh_out := @tendstoPointedGH_congr_left (fun j ↦ V_j j)
      (fun j ↦ (Metric.quasihyperbolicMetricSpace (hV_props j).1 (hV_props j).2.1
        (hV_props j).2.2).toPseudoMetricSpace)
      (fun j ↦ Ω_j j)
      (fun j ↦ (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j) (hΩjne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨a, haVj j⟩)
      Ω (Metric.quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ e_j hpgh_V
    simpa only [he_j0] using hpgh_out

/-- Equivalence between locally uniform boundary-distance convergence on $\Omega \cap B(a, R)$
and pointwise convergence on $\Omega$ for normalizing similarities (`thm:planar-pgh`). -/
theorem planar_tendstoUniformlyOn_iff_tendsto_pointwise
    {Ω : Set ℂ} {a : ℂ} {Ω_j : ℕ → Set ℂ} {a_j : ℕ → ℂ} (Q : ℕ → (ℂ ≃ₗᵢ[ℝ] ℂ)) :
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn
        (fun j z ↦ Metric.boundaryDist (normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j) z)
        (Metric.boundaryDist Ω) atTop (Ω ∩ Metric.ball a R)) ↔
      (∀ z ∈ Ω,
        Tendsto
          (fun j ↦ Metric.boundaryDist (normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j) z)
          atTop (𝓝 (Metric.boundaryDist Ω z))) := by
  constructor
  · intro hunif z hz
    have hball : z ∈ Ω ∩ Metric.ball a (dist z a + 1) :=
      ⟨hz, mem_ball.mpr (lt_add_one (dist z a))⟩
    exact (hunif (dist z a + 1) (by positivity)).tendsto_at hball
  · intro hpt R _
    have htot : TotallyBounded (Ω ∩ Metric.ball a R) :=
      ((isCompact_closedBall a R).totallyBounded.subset ball_subset_closedBall).subset
        inter_subset_right
    exact Metric.tendstoUniformlyOn_of_lipschitz_of_tendsto htot
      (fun j ↦ Metric.lipschitzWith_one_boundaryDist _)
      (Metric.lipschitzWith_one_boundaryDist Ω)
      fun z hz ↦ hpt z hz.1

/-- Pointwise boundary-distance characterization of planar pointed Gromov--Hausdorff convergence
(`thm:planar-pgh`). -/
theorem planar_tendstoPointedGH_iff_tendsto_pointwise
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    {a : ℂ} (ha : a ∈ Ω)
    {Ω_j : ℕ → Set ℂ} (hΩjo : ∀ j, IsOpen (Ω_j j)) (hΩjc : ∀ j, IsConnected (Ω_j j))
    (hΩjne : ∀ j, (Ω_j j)ᶜ.Nonempty)
    {a_j : ℕ → ℂ} (ha_j : ∀ j, a_j j ∈ Ω_j j) :
    @GromovHausdorff.TendstoPointedGH (fun j ↦ Ω_j j)
      (fun j ↦ (Metric.quasihyperbolicMetricSpace (hΩjo j) (hΩjc j) (hΩjne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨a_j j, ha_j j⟩)
      Ω (Metric.quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ ↔
      ∃ Q : ℕ → (ℂ ≃ₗᵢ[ℝ] ℂ), ∀ z ∈ Ω,
        Tendsto
          (fun j ↦ Metric.boundaryDist (normalizingSimilarity Ω (Ω_j j) a (a_j j) (Q j) '' Ω_j j) z)
          atTop (𝓝 (Metric.boundaryDist Ω z)) :=
  (planar_tendstoPointedGH_iff_tendstoUniformlyOn hΩo hΩc hΩne ha hΩjo hΩjc hΩjne ha_j).trans
    (exists_congr fun Q ↦ planar_tendstoUniformlyOn_iff_tendsto_pointwise Q)

end PlanarPGH

end

end Arxiv261124282
