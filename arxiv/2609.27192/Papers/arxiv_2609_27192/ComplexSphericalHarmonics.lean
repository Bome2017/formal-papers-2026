module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Papers.arxiv_2609_27192.CircleModes
public import Papers.arxiv_2609_27192.StandardHarmonicPoly
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Complex Spherical Harmonics on $S^2$

This module develops the complex spherical harmonic subspaces $\mathcal{H}_\ell(S^2) \le
C(S^2, \mathbb{C})$ and $\mathcal{H}_\ell^{L^2}(S^2) \le L^2(S^2, \sigma_{S^2}; \mathbb{C})$,
their dimension $2\ell + 1$, the topological isomorphism
$\mathcal{H}_\ell(S^2) \simeq_L \mathcal{H}_\ell^{L^2}(S^2)$, pairwise $L^2$-orthogonality
across distinct degrees, and completeness of $\bigoplus_\ell \mathcal{H}_\ell(S^2)$ in
$L^2(S^2, \sigma_{S^2}; \mathbb{C})$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.sphereEvalC`,
  `Papers.arxiv_2609_27192.sphereEvalC_eq_polyRe_add_I_polyIm`
- `Papers.arxiv_2609_27192.sphericalHarmonicCSubmodule`,
  `Papers.arxiv_2609_27192.sphericalHarmonicCLpSubmodule`
- `Papers.arxiv_2609_27192.injective_sphereS2ToLpCLM`,
  `Papers.arxiv_2609_27192.finrank_sphericalHarmonicCSubmodule`,
  `Papers.arxiv_2609_27192.finrank_sphericalHarmonicCLpSubmodule`,
  `Papers.arxiv_2609_27192.sphericalHarmonicCEquivLp`
- `Papers.arxiv_2609_27192.inner_sphericalHarmonicCLp_eq_zero_of_ne`,
  `Papers.arxiv_2609_27192.orthogonal_iSup_sphericalHarmonicCLpSubmodule_eq_bot`

## Source correspondence

Supports Section 4.4 of `RotTransSC2_revised.tex`
(`arXiv:2609.27192v1`, lines 574–680).
-/

public section

open scoped InnerProductSpace ComplexConjugate MvPolynomial
open MeasureTheory Metric Set

namespace Papers.arxiv_2609_27192

private noncomputable def sphereCoordC (i : Fin 3) : C(SphereS2, ℂ) :=
  ⟨fun u ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ),
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)⟩

@[simp]
private theorem sphereCoordC_apply (i : Fin 3) (u : SphereS2) :
    sphereCoordC i u = ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ) := (rfl)

private noncomputable def sphereEvalCAlg : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] C(SphereS2, ℂ) :=
  MvPolynomial.aeval sphereCoordC

/-- Restriction of a complex trivariate polynomial to the unit sphere $S^2$, as a `ℂ`-linear map
into `C(SphereS2, ℂ)`. -/
noncomputable def sphereEvalC : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] C(SphereS2, ℂ) :=
  sphereEvalCAlg.toLinearMap

/-- Pointwise evaluation of `sphereEvalC p u`. -/
@[simp, grind =]
theorem sphereEvalC_apply (p : MvPolynomial (Fin 3) ℂ) (u : SphereS2) :
    sphereEvalC p u =
      MvPolynomial.eval (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)) p := by
  change sphereEvalCAlg p u = _
  rw [sphereEvalCAlg, ← ContinuousMap.evalAlgHom_apply ℂ ℂ u, MvPolynomial.comp_aeval_apply]
  simp only [ContinuousMap.evalAlgHom_apply, sphereCoordC_apply, MvPolynomial.aeval_eq_eval]

/-- Multiplicativity of `sphereEvalC`. -/
theorem sphereEvalC_mul (p q : MvPolynomial (Fin 3) ℂ) :
    sphereEvalC (p * q) = sphereEvalC p * sphereEvalC q := by
  ext u
  simp [sphereEvalC_apply]

/-- `sphereEvalC` maps `MvPolynomial.normSq (Fin 3) ℂ` to `1`. -/
@[simp]
theorem sphereEvalC_normSq : sphereEvalC (MvPolynomial.normSq (Fin 3) ℂ) = 1 := by
  ext u
  rw [sphereEvalC_apply, MvPolynomial.eval_normSq, ContinuousMap.one_apply]
  have hreal : ∑ i : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ 2 = 1 := by
    have hnorm : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have := EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ (Fin 3))
    rw [hnorm, one_pow] at this
    simpa [sq] using this.symm
  exact_mod_cast hreal

/-- Evaluation of a real polynomial lifted along `Complex.ofRealHom` via `sphereEvalC`. -/
theorem sphereEvalC_map_ofReal (q : MvPolynomial (Fin 3) ℝ) (u : SphereS2) :
    sphereEvalC (q.map Complex.ofRealHom) u = (MvPolynomial.sphereEval q u : ℂ) := by
  rw [sphereEvalC_apply, MvPolynomial.sphereEval_apply, MvPolynomial.eval_map]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Decomposition of `sphereEvalC p u` into its real and imaginary harmonic polynomial parts. -/
theorem sphereEvalC_eq_polyRe_add_I_polyIm (p : MvPolynomial (Fin 3) ℂ) (u : SphereS2) :
    sphereEvalC p u =
      (MvPolynomial.sphereEval (polyRe p) u : ℂ) +
        Complex.I * (MvPolynomial.sphereEval (polyIm p) u : ℂ) := by
  rw [sphereEvalC_apply, MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply]
  have hre := eval_polyRe p (fun i ↦ (u : EuclideanSpace ℝ (Fin 3)).ofLp i)
  have him := eval_polyIm p (fun i ↦ (u : EuclideanSpace ℝ (Fin 3)).ofLp i)
  change MvPolynomial.eval (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)) p =
    (MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 3)).ofLp i) (polyRe p) : ℂ) +
      Complex.I *
        (MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 3)).ofLp i) (polyIm p) : ℂ)
  rw [hre, him, mul_comm Complex.I, Complex.re_add_im]

/-- Space $\mathcal{H}_\ell(S^2) \le C(S^2, \mathbb{C})$ of complex spherical harmonics of
degree `ℓ`. -/
noncomputable def sphericalHarmonicCSubmodule (ℓ : ℕ) : Submodule ℂ C(SphereS2, ℂ) :=
  (MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ).map sphereEvalC

/-- Definitional unfolding of `sphericalHarmonicCSubmodule`. -/
theorem sphericalHarmonicCSubmodule_def (ℓ : ℕ) :
    sphericalHarmonicCSubmodule ℓ = (MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ).map sphereEvalC :=
  (rfl)

/-- Membership in `sphericalHarmonicCSubmodule ℓ` via complex harmonic polynomials of degree `ℓ`. -/
@[grind =]
theorem mem_sphericalHarmonicCSubmodule_iff {ℓ : ℕ} {f : C(SphereS2, ℂ)} :
    f ∈ sphericalHarmonicCSubmodule ℓ ↔
      ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ, sphereEvalC p = f :=
  Iff.rfl

/-- Every complex harmonic polynomial of degree `ℓ` restricts into
`sphericalHarmonicCSubmodule ℓ`. -/
theorem sphereEvalC_mem_sphericalHarmonicCSubmodule {ℓ : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ) :
    sphereEvalC p ∈ sphericalHarmonicCSubmodule ℓ :=
  Submodule.mem_map_of_mem hp

/-- Space $\mathcal{H}_\ell^{L^2}(S^2) \le L^2(S^2, \sigma_{S^2}; \mathbb{C})$ of complex
spherical harmonics of degree `ℓ`. -/
noncomputable def sphericalHarmonicCLpSubmodule (ℓ : ℕ) :
    Submodule ℂ (Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :=
  (sphericalHarmonicCSubmodule ℓ).map sphereS2ToLpCLM.toLinearMap

/-- Definitional unfolding of `sphericalHarmonicCLpSubmodule`. -/
theorem sphericalHarmonicCLpSubmodule_def (ℓ : ℕ) :
    sphericalHarmonicCLpSubmodule ℓ =
      (sphericalHarmonicCSubmodule ℓ).map sphereS2ToLpCLM.toLinearMap :=
  (rfl)

/-- Membership in `sphericalHarmonicCLpSubmodule ℓ` via `sphereS2ToLpCLM`. -/
@[grind =]
theorem mem_sphericalHarmonicCLpSubmodule_iff {ℓ : ℕ}
    {F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))} :
    F ∈ sphericalHarmonicCLpSubmodule ℓ ↔
      ∃ Y ∈ sphericalHarmonicCSubmodule ℓ, sphereS2ToLpCLM Y = F :=
  Iff.rfl

/-- Injectivity of `sphereS2ToLpCLM : C(SphereS2, ℂ) →L[ℂ] Lp ℂ 2 σ_{S^2}`. -/
theorem injective_sphereS2ToLpCLM : Function.Injective sphereS2ToLpCLM := by
  rw [sphereS2ToLpCLM_def]
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

/-- Embedding $L^2(S^2; \mathbb{R}) \toL[\mathbb{R}] L^2(S^2; \mathbb{C})$ induced by
`Complex.ofRealCLM`. -/
noncomputable def ofRealLp :
    Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) →L[ℝ]
      Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  Complex.ofRealCLM.compLpL 2
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `ofRealLp`. -/
theorem ofRealLp_def :
    ofRealLp =
      Complex.ofRealCLM.compLpL 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  (rfl)

private lemma coeFn_ofRealLp
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    (ofRealLp f : SphereS2 → ℂ) =ᵐ[
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))]
      fun u ↦ (f u : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

private lemma inner_ofRealLp
    (f g : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    ⟪ofRealLp f, ofRealLp g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have heq :
      ∫ a : SphereS2, ⟪ofRealLp f a, ofRealLp g a⟫_ℂ
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
        ∫ a : SphereS2, ((⟪f a, g a⟫_ℝ : ℝ) : ℂ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ofRealLp f, coeFn_ofRealLp g] with u hfu hgu
    rw [hfu, hgu]
    simp [RCLike.inner_apply, mul_comm]
  exact heq.trans integral_complex_ofReal

private lemma ofRealLp_toLp (f : C(SphereS2, ℝ)) :
    ofRealLp (ContinuousMap.toLp 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ f) =
      sphereS2ToLpCLM ⟨fun u ↦ (f u : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  rw [sphereS2ToLpCLM_apply]
  apply Lp.ext
  have h1 := coeFn_ofRealLp (ContinuousMap.toLp 2 μ ℝ f)
  have h2 : (fun u ↦ ((ContinuousMap.toLp 2 μ ℝ f : SphereS2 → ℝ) u : ℂ)) =ᵐ[μ]
      fun u ↦ (f u : ℂ) :=
    (ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) μ (𝕜 := ℝ) f).mono fun u hu ↦
      congrArg Complex.ofReal hu
  have h3 := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) μ (𝕜 := ℂ)
    ⟨fun u ↦ (f u : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  exact (h1.trans h2).trans h3.symm

private lemma map_ofReal_mem_harmonicSubmodule {d : ℕ} {q : MvPolynomial (Fin 3) ℝ}
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) :
    q.map Complex.ofRealHom ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ d := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hq ⊢
  refine ⟨hq.1.map Complex.ofRealHom, ?_⟩
  have hlap : MvPolynomial.laplacian (q.map Complex.ofRealHom) =
      (MvPolynomial.laplacian q).map Complex.ofRealHom := by
    rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
  rw [hlap, hq.2, map_zero]

private lemma ofRealLp_mem_sphericalHarmonicCLpSubmodule {ℓ : ℕ}
    {f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hf : f ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ) :
    ofRealLp f ∈ sphericalHarmonicCLpSubmodule ℓ := by
  rcases (MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff).mp hf with ⟨Y, hY, rfl⟩
  rcases (MvPolynomial.mem_sphericalHarmonicSubmodule_iff).mp hY with ⟨q, hq, rfl⟩
  refine ⟨sphereEvalC (q.map Complex.ofRealHom),
    sphereEvalC_mem_sphericalHarmonicCSubmodule (map_ofReal_mem_harmonicSubmodule hq), ?_⟩
  rw [ofRealLp_toLp]
  refine congrArg sphereS2ToLpCLM (ContinuousMap.ext fun u ↦ ?_)
  exact sphereEvalC_map_ofReal q u

private lemma sphereS2ToLpCLM_sphereEvalC_eq_ofRealLp {p : MvPolynomial (Fin 3) ℂ} :
    sphereS2ToLpCLM (sphereEvalC p) =
      ofRealLp (ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
          (MvPolynomial.sphereEval (polyRe p))) +
        Complex.I • ofRealLp (ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
          (MvPolynomial.sphereEval (polyIm p))) := by
  have hcont :
      sphereEvalC p =
        ⟨fun u ↦ (MvPolynomial.sphereEval (polyRe p) u : ℂ),
          Complex.continuous_ofReal.comp (MvPolynomial.sphereEval (polyRe p)).continuous⟩ +
          Complex.I • ⟨fun u ↦ (MvPolynomial.sphereEval (polyIm p) u : ℂ),
            Complex.continuous_ofReal.comp (MvPolynomial.sphereEval (polyIm p)).continuous⟩ := by
    refine ContinuousMap.ext fun u ↦ ?_
    change sphereEvalC p u =
      (MvPolynomial.sphereEval (polyRe p) u : ℂ) +
        Complex.I * (MvPolynomial.sphereEval (polyIm p) u : ℂ)
    exact sphereEvalC_eq_polyRe_add_I_polyIm p u
  rw [hcont, map_add, map_smul, ofRealLp_toLp, ofRealLp_toLp]

private noncomputable def realBasisLp (ℓ : ℕ) :
    OrthonormalBasis (Fin (2 * ℓ + 1)) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ) :=
  (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ)).reindex
    (finCongr (by
      rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
        MvPolynomial.finrank_harmonicSubmodule_fin_three]))

private lemma ofRealLp_realBasisLp_orthonormal (ℓ : ℕ) :
    Orthonormal ℂ (fun i : Fin (2 * ℓ + 1) ↦
      (⟨ofRealLp (realBasisLp ℓ i).1,
        ofRealLp_mem_sphericalHarmonicCLpSubmodule (realBasisLp ℓ i).2⟩ :
        sphericalHarmonicCLpSubmodule ℓ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪ofRealLp (realBasisLp ℓ i).1, ofRealLp (realBasisLp ℓ j).1⟫_ℂ = _
  rw [inner_ofRealLp]
  have hij : ⟪(realBasisLp ℓ i).1, (realBasisLp ℓ j).1⟫_ℝ =
      if i = j then 1 else 0 := by
    change ⟪realBasisLp ℓ i, realBasisLp ℓ j⟫_ℝ = _
    exact (orthonormal_iff_ite.mp (realBasisLp ℓ).orthonormal) i j
  rw [hij]
  split_ifs <;> simp

private lemma ofRealLp_sum_smul {n : ℕ} (c : Fin n → ℝ)
    (v : Fin n → Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    ofRealLp (∑ i, c i • v i) = ∑ i, (c i : ℂ) • ofRealLp (v i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofRealLp.map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ (c i) (ofRealLp (v i))).symm

private lemma realBasisLp_repr_eq_sum {ℓ : ℕ}
    {g : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hg : g ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ) :
    g = ∑ i : Fin (2 * ℓ + 1),
      ((realBasisLp ℓ).repr ⟨g, hg⟩).ofLp i • (realBasisLp ℓ i).1 := by
  have h := congrArg Subtype.val ((realBasisLp ℓ).sum_repr' ⟨g, hg⟩)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, OrthonormalBasis.repr_apply_apply] using h.symm

private lemma span_ofRealLp_realBasisLp (ℓ : ℕ) :
    Submodule.span ℂ (Set.range fun i : Fin (2 * ℓ + 1) ↦
      (⟨ofRealLp (realBasisLp ℓ i).1,
        ofRealLp_mem_sphericalHarmonicCLpSubmodule (realBasisLp ℓ i).2⟩ :
        sphericalHarmonicCLpSubmodule ℓ)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  rcases (mem_sphericalHarmonicCLpSubmodule_iff).mp hF with ⟨Y, hY, rfl⟩
  rcases (mem_sphericalHarmonicCSubmodule_iff).mp hY with ⟨p, hp, rfl⟩
  have hre_mem :
      ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
        (MvPolynomial.sphereEval (polyRe p)) ∈
          MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ :=
    ⟨MvPolynomial.sphereEval (polyRe p),
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (polyRe_mem_harmonicSubmodule hp),
      rfl⟩
  have him_mem :
      ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
        (MvPolynomial.sphereEval (polyIm p)) ∈
          MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ :=
    ⟨MvPolynomial.sphereEval (polyIm p),
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (polyIm_mem_harmonicSubmodule hp),
      rfl⟩
  let cre := (realBasisLp ℓ).repr ⟨_, hre_mem⟩
  let cim := (realBasisLp ℓ).repr ⟨_, him_mem⟩
  have hre_lp :
      ofRealLp (ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
          (MvPolynomial.sphereEval (polyRe p))) =
        ∑ i : Fin (2 * ℓ + 1), (cre.ofLp i : ℂ) • ofRealLp (realBasisLp ℓ i).1 := by
    have h := ofRealLp_sum_smul cre.ofLp (fun i ↦ (realBasisLp ℓ i).1)
    rwa [← realBasisLp_repr_eq_sum hre_mem] at h
  have him_lp :
      ofRealLp (ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
          (MvPolynomial.sphereEval (polyIm p))) =
        ∑ i : Fin (2 * ℓ + 1), (cim.ofLp i : ℂ) • ofRealLp (realBasisLp ℓ i).1 := by
    have h := ofRealLp_sum_smul cim.ofLp (fun i ↦ (realBasisLp ℓ i).1)
    rwa [← realBasisLp_repr_eq_sum him_mem] at h
  have hF_eq :
      (⟨sphereS2ToLpCLM (sphereEvalC p), hF⟩ : sphericalHarmonicCLpSubmodule ℓ) =
        ∑ i : Fin (2 * ℓ + 1), ((cre.ofLp i : ℂ) + Complex.I * (cim.ofLp i : ℂ)) •
          (⟨ofRealLp (realBasisLp ℓ i).1,
            ofRealLp_mem_sphericalHarmonicCLpSubmodule (realBasisLp ℓ i).2⟩ :
            sphericalHarmonicCLpSubmodule ℓ) := by
    apply Subtype.ext
    change sphereS2ToLpCLM (sphereEvalC p) =
      ((∑ i : Fin (2 * ℓ + 1), ((cre.ofLp i : ℂ) + Complex.I * (cim.ofLp i : ℂ)) •
        (⟨ofRealLp (realBasisLp ℓ i).1,
          ofRealLp_mem_sphericalHarmonicCLpSubmodule (realBasisLp ℓ i).2⟩ :
          sphericalHarmonicCLpSubmodule ℓ) : sphericalHarmonicCLpSubmodule ℓ) :
        Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
    rw [Submodule.coe_sum, sphereS2ToLpCLM_sphereEvalC_eq_ofRealLp, hre_lp, him_lp,
      Finset.smul_sum]
    have hadd :
        (∑ i : Fin (2 * ℓ + 1), (cre.ofLp i : ℂ) • ofRealLp (realBasisLp ℓ i).1) +
          ∑ i : Fin (2 * ℓ + 1), Complex.I • ((cim.ofLp i : ℂ) • ofRealLp (realBasisLp ℓ i).1) =
          ∑ i : Fin (2 * ℓ + 1),
            ((cre.ofLp i : ℂ) • ofRealLp (realBasisLp ℓ i).1 +
              Complex.I • ((cim.ofLp i : ℂ) • ofRealLp (realBasisLp ℓ i).1)) :=
      (Finset.sum_add_distrib).symm
    rw [hadd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Submodule.coe_add, Submodule.coe_smul, add_smul, smul_smul]
  rw [hF_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical `ℂ`-orthonormal basis of `sphericalHarmonicCLpSubmodule ℓ` of size `2 * ℓ + 1`,
lifted from a real orthonormal basis of `MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ`. -/
noncomputable def sphericalHarmonicCLpOrthonormalBasis (ℓ : ℕ) :
    OrthonormalBasis (Fin (2 * ℓ + 1)) ℂ (sphericalHarmonicCLpSubmodule ℓ) :=
  OrthonormalBasis.mk (ofRealLp_realBasisLp_orthonormal ℓ) (span_ofRealLp_realBasisLp ℓ).ge

/-- Finite-dimensionality of `sphericalHarmonicCLpSubmodule ℓ`. -/
instance instFiniteDimensionalSphericalHarmonicCLpSubmodule (ℓ : ℕ) :
    FiniteDimensional ℂ (sphericalHarmonicCLpSubmodule ℓ) :=
  Module.Finite.of_basis (sphericalHarmonicCLpOrthonormalBasis ℓ).toBasis

/-- Completeness of `sphericalHarmonicCLpSubmodule ℓ`. -/
instance instCompleteSpaceSphericalHarmonicCLpSubmodule (ℓ : ℕ) :
    CompleteSpace (sphericalHarmonicCLpSubmodule ℓ) :=
  FiniteDimensional.completeSpace ℂ _

/-- Dimension `2 * ℓ + 1` of `sphericalHarmonicCLpSubmodule ℓ` over `ℂ`. -/
theorem finrank_sphericalHarmonicCLpSubmodule (ℓ : ℕ) :
    Module.finrank ℂ (sphericalHarmonicCLpSubmodule ℓ) = 2 * ℓ + 1 := by
  rw [Module.finrank_eq_card_basis (sphericalHarmonicCLpOrthonormalBasis ℓ).toBasis,
    Fintype.card_fin]

private noncomputable def sphericalHarmonicLinearEquivLp (ℓ : ℕ) :
    sphericalHarmonicCSubmodule ℓ ≃ₗ[ℂ] sphericalHarmonicCLpSubmodule ℓ :=
  Submodule.equivMapOfInjective sphereS2ToLpCLM.toLinearMap injective_sphereS2ToLpCLM _

/-- Finite-dimensionality of `sphericalHarmonicCSubmodule ℓ`. -/
instance instFiniteDimensionalSphericalHarmonicCSubmodule (ℓ : ℕ) :
    FiniteDimensional ℂ (sphericalHarmonicCSubmodule ℓ) :=
  Module.Finite.equiv (sphericalHarmonicLinearEquivLp ℓ).symm

/-- Dimension `2 * ℓ + 1` of `sphericalHarmonicCSubmodule ℓ` over `ℂ`. -/
theorem finrank_sphericalHarmonicCSubmodule (ℓ : ℕ) :
    Module.finrank ℂ (sphericalHarmonicCSubmodule ℓ) = 2 * ℓ + 1 := by
  rw [(sphericalHarmonicLinearEquivLp ℓ).finrank_eq, finrank_sphericalHarmonicCLpSubmodule]

private lemma continuous_linearMap_from_orthonormalBasis {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ W)
    (f : W →ₗ[ℂ] C(SphereS2, ℂ)) : Continuous f := by
  have heq : (f : W → C(SphereS2, ℂ)) =
      fun v ↦ ∑ i : Fin n, ⟪b i, v⟫_ℂ • f (b i) := by
    ext1 v
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact f.map_smul ⟪b i, v⟫_ℂ (b i)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h1 : Continuous (fun v : W ↦ ⟪b i, v⟫_ℂ) := continuous_const.inner continuous_id
  exact h1.smul continuous_const

/-- Continuous linear equivalence between `sphericalHarmonicCSubmodule ℓ` (with the uniform
norm) and `sphericalHarmonicCLpSubmodule ℓ` (with the $L^2$ norm). -/
noncomputable def sphericalHarmonicCEquivLp (ℓ : ℕ) :
    sphericalHarmonicCSubmodule ℓ ≃L[ℂ] sphericalHarmonicCLpSubmodule ℓ :=
  { toLinearEquiv := sphericalHarmonicLinearEquivLp ℓ
    continuous_toFun := (sphereS2ToLpCLM.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := continuous_induced_rng.mpr
      (continuous_linearMap_from_orthonormalBasis (sphericalHarmonicCLpOrthonormalBasis ℓ)
        ((sphericalHarmonicCSubmodule ℓ).subtype.comp
          (sphericalHarmonicLinearEquivLp ℓ).symm.toLinearMap)) }

/-- Coercing `sphericalHarmonicCEquivLp ℓ Y` to `Lp ℂ 2 σ_{S^2}` yields `sphereS2ToLpCLM Y`. -/
@[simp, grind =]
theorem coe_sphericalHarmonicCEquivLp_apply (ℓ : ℕ) (Y : sphericalHarmonicCSubmodule ℓ) :
    (sphericalHarmonicCEquivLp ℓ Y :
        Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
      sphereS2ToLpCLM (Y : C(SphereS2, ℂ)) :=
  (rfl)

/-- Pairwise $L^2$-orthogonality of complex spherical harmonics of distinct degrees `a ≠ b`. -/
theorem inner_sphericalHarmonicCLp_eq_zero_of_ne {a b : ℕ} (hab : a ≠ b)
    {F G : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))}
    (hF : F ∈ sphericalHarmonicCLpSubmodule a) (hG : G ∈ sphericalHarmonicCLpSubmodule b) :
    ⟪F, G⟫_ℂ = 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  rcases (mem_sphericalHarmonicCLpSubmodule_iff).mp hF with ⟨Yf, hYf, rfl⟩
  rcases (mem_sphericalHarmonicCSubmodule_iff).mp hYf with ⟨p, hp, rfl⟩
  rcases (mem_sphericalHarmonicCLpSubmodule_iff).mp hG with ⟨Yg, hYg, rfl⟩
  rcases (mem_sphericalHarmonicCSubmodule_iff).mp hYg with ⟨q, hq, rfl⟩
  rw [sphereS2ToLpCLM_apply, sphereS2ToLpCLM_apply]
  rw [ContinuousMap.inner_toLp]
  have h1 := MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
    (polyRe_mem_harmonicSubmodule hq) (polyRe_mem_harmonicSubmodule hp) hab.symm
  have h2 := MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
    (polyIm_mem_harmonicSubmodule hq) (polyIm_mem_harmonicSubmodule hp) hab.symm
  have h3 := MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
    (polyIm_mem_harmonicSubmodule hq) (polyRe_mem_harmonicSubmodule hp) hab.symm
  have h4 := MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
    (polyRe_mem_harmonicSubmodule hq) (polyIm_mem_harmonicSubmodule hp) hab.symm
  have hintegrand :
      (fun u : SphereS2 ↦ sphereEvalC q u * starRingEnd ℂ (sphereEvalC p u)) =
        fun u : SphereS2 ↦
          ((MvPolynomial.sphereEval (polyRe q) u * MvPolynomial.sphereEval (polyRe p) u +
              MvPolynomial.sphereEval (polyIm q) u * MvPolynomial.sphereEval (polyIm p) u : ℝ) :
            ℂ) +
            Complex.I *
              ((MvPolynomial.sphereEval (polyIm q) u * MvPolynomial.sphereEval (polyRe p) u -
                MvPolynomial.sphereEval (polyRe q) u * MvPolynomial.sphereEval (polyIm p) u : ℝ) :
                ℂ) := by
    funext u
    rw [sphereEvalC_eq_polyRe_add_I_polyIm p u, sphereEvalC_eq_polyRe_add_I_polyIm q u]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hintegrand]
  have hint_re :
      Integrable (fun u : SphereS2 ↦
        ((MvPolynomial.sphereEval (polyRe q) u * MvPolynomial.sphereEval (polyRe p) u +
            MvPolynomial.sphereEval (polyIm q) u * MvPolynomial.sphereEval (polyIm p) u : ℝ) : ℂ))
        μ :=
    (Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _))
  have hint_im :
      Integrable (fun u : SphereS2 ↦
        Complex.I *
          ((MvPolynomial.sphereEval (polyIm q) u * MvPolynomial.sphereEval (polyRe p) u -
            MvPolynomial.sphereEval (polyRe q) u * MvPolynomial.sphereEval (polyIm p) u : ℝ) : ℂ))
        μ :=
    (Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _))
  rw [integral_add hint_re hint_im, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]
  have hint1 : Integrable (fun u : SphereS2 ↦
      MvPolynomial.sphereEval (polyRe q) u * MvPolynomial.sphereEval (polyRe p) u) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hint2 : Integrable (fun u : SphereS2 ↦
      MvPolynomial.sphereEval (polyIm q) u * MvPolynomial.sphereEval (polyIm p) u) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hint3 : Integrable (fun u : SphereS2 ↦
      MvPolynomial.sphereEval (polyIm q) u * MvPolynomial.sphereEval (polyRe p) u) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hint4 : Integrable (fun u : SphereS2 ↦
      MvPolynomial.sphereEval (polyRe q) u * MvPolynomial.sphereEval (polyIm p) u) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [integral_add hint1 hint2, integral_sub hint3 hint4, h1, h2, h3, h4]
  simp

/-- Real-part projection $L^2(S^2; \mathbb{C}) \toL[\mathbb{R}] L^2(S^2; \mathbb{R})$. -/
private noncomputable def reLp :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) →L[ℝ]
      Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  Complex.reCLM.compLpL 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

/-- Imaginary-part projection $L^2(S^2; \mathbb{C}) \toL[\mathbb{R}] L^2(S^2; \mathbb{R})$. -/
private noncomputable def imLp :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) →L[ℝ]
      Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  Complex.imCLM.compLpL 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

private lemma eq_ofRealLp_reLp_add_I_smul_imLp
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    F = ofRealLp (reLp F) + Complex.I • ofRealLp (imLp F) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  apply Lp.ext
  have hre : (reLp F : SphereS2 → ℝ) =ᵐ[μ] fun u ↦ (F u).re := Complex.reCLM.coeFn_compLp F
  have him : (imLp F : SphereS2 → ℝ) =ᵐ[μ] fun u ↦ (F u).im := Complex.imCLM.coeFn_compLp F
  have h1 := coeFn_ofRealLp (reLp F)
  have h2 := coeFn_ofRealLp (imLp F)
  have hsmul := Lp.coeFn_smul Complex.I (ofRealLp (imLp F))
  have hadd := Lp.coeFn_add (ofRealLp (reLp F)) (Complex.I • ofRealLp (imLp F))
  filter_upwards [hre, him, h1, h2, hsmul, hadd] with u hreu himu h1u h2u hsu hau
  simp only [hau, hsu, h1u, h2u, hreu, himu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma inner_ofRealLp_left
    (g : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
    (F : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) :
    ⟪ofRealLp g, F⟫_ℂ = (⟪g, reLp F⟫_ℝ : ℂ) + Complex.I * (⟪g, imLp F⟫_ℝ : ℂ) := by
  conv_lhs => rw [eq_ofRealLp_reLp_add_I_smul_imLp F]
  rw [inner_add_right, inner_smul_right, inner_ofRealLp, inner_ofRealLp]

/-- Completeness of the complex spherical harmonics in $L^2(S^2, \sigma_{S^2}; \mathbb{C})$:
the orthogonal complement of $\bigsqcup_\ell \mathcal{H}_\ell^{L^2}(S^2)$ is trivial. -/
theorem orthogonal_iSup_sphericalHarmonicCLpSubmodule_eq_bot :
    (⨆ ℓ : ℕ, sphericalHarmonicCLpSubmodule ℓ)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  have horth : ∀ (ℓ : ℕ)
      (g : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))),
      g ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ →
        ⟪g, reLp F⟫_ℝ = 0 ∧ ⟪g, imLp F⟫_ℝ = 0 := by
    intro ℓ g hg
    have h0 : ⟪ofRealLp g, F⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (((Submodule.mem_orthogonal' _ F).mp hF) _
        (Submodule.mem_iSup_of_mem ℓ (ofRealLp_mem_sphericalHarmonicCLpSubmodule hg)))
    rw [inner_ofRealLp_left] at h0
    have hre0 := congrArg Complex.re h0
    have him0 := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre0 him0
    exact ⟨hre0, him0⟩
  have hre_mem : reLp F ∈ (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    induction hg using Submodule.iSup_induction' with
    | mem ℓ x hx => exact (horth ℓ x hx).1
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  have him_mem : imLp F ∈ (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    induction hg using Submodule.iSup_induction' with
    | mem ℓ x hx => exact (horth ℓ x hx).2
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot, Submodule.mem_bot]
    at hre_mem him_mem
  conv_lhs => rw [eq_ofRealLp_reLp_add_I_smul_imLp F]
  rw [hre_mem, him_mem, map_zero, smul_zero, add_zero]

end Papers.arxiv_2609_27192
