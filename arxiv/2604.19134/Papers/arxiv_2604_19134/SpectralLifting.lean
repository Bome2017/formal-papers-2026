module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2604_19134.SzegedyWalk

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Discriminant Matrix, Spectral Lifting, and Arc $L^2$ Norm

Formalizes the Euclidean $L^2$ norm on arc space $\mathbb{C}^{\mathcal{A}}$ and the general
discriminant matrix $T_\sigma = d_\sigma S d_\sigma^*$, Theorem 5.1 (Higuchi et al. eigenlifting
and spectrum inclusion), and Lemma 5.2 (normalized signed adjacency entrywise formula) from
Section 5 of Sho Kubota and Kiyoto Yoshino, *Arc search in graphs via Szegedy walks*
(`arXiv:2604.19134v1`, `main_02.tex`).

## Main declarations

- **Euclidean $L^2$ norm on `G.Dart → ℂ`**: `arcL2Norm`, `arcL2Norm_def`, `arcL2Norm_apply`,
  `arcL2Norm_eq_toLp_norm`, `arcL2Norm_nonneg`, `arcL2Norm_sq`, `norm_apply_le_arcL2Norm`,
  `arcL2Norm_neg`, `arcL2Norm_add_le`, `arcL2Norm_szegedyWalk_pow_mulVec`,
  `arcL2Norm_sq_smul_add_smul_of_orthonormal`.
- **Discriminant matrix & Lemma 5.2**: `discriminantMatrix`
  ($T_\sigma = d_\sigma S d_\sigma^*$), `discriminantMatrix_def`,
  `discriminantMatrix_isHermitian`, `discriminantMatrix_apply`,
  `discriminantMatrix_one_eq_map_symNormAdjMatrix` (bridge to `SimpleGraph.symNormAdjMatrix`).
- **Theorem 5.1 (`main_02.tex:669–679`, Higuchi et al. 2014, Proposition 1)**:
  `szegedyEigenvectorPos` ($\varphi_{+\mu}$), `szegedyEigenvectorNeg` ($\varphi_{-\mu}$),
  `szegedyWalk_mulVec_signedBoundary_conjTranspose`,
  `szegedyWalk_mulVec_groverShift_signedBoundary_conjTranspose`,
  `szegedyWalk_mulVec_szegedyEigenvectorPos`, `szegedyWalk_mulVec_szegedyEigenvectorNeg`,
  `szegedyWalk_pow_mulVec_szegedyEigenvectorPos`, `szegedyWalk_pow_mulVec_szegedyEigenvectorNeg`,
  `sum_norm_sq_szegedyEigenvectorPos_eq_one`, `sum_norm_sq_szegedyEigenvectorNeg_eq_one`,
  `sum_star_szegedyEigenvectorPos_mul_neg_eq_zero`,
  `szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_one`,
  `szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_neg_one`,
  `mem_spectrum_szegedyWalk_of_discriminantMatrix`,
  `mem_spectrum_szegedyWalk_of_mem_spectrum_discriminantMatrix`,
  `spectrum_lifting_subset_spectrum_szegedyWalk`, `theorem_5_1_boundary_eigenvector_erratum`.

## Source correspondence

- Section 5 (`main_02.tex:665–713`): Theorem 5.1 (`main_02.tex:669–679`) and Lemma 5.2
  (`main_02.tex:683–692`).

## Formalization Notes

- **Theorem 5.1 (`main_02.tex:669–679`)**: States the normalized lifted eigenvector formula
  $\varphi_{\pm \lambda} = \frac{1}{\sqrt{2}|\sin\theta_\lambda|}
  (d_\sigma^* - e^{\pm i \theta_\lambda} S d_\sigma^*) \mathbf{f}$ for every
  $\lambda \in \mathrm{Spec}(T_\sigma)$ without restricting to $\lambda \in (-1, 1)$. At boundary
  eigenvalues $\lambda = \pm 1$, $\sin\theta_\lambda = 0$ so the formula divides by zero (yielding
  `0` in Lean), whereas $d_\sigma^* \mathbf{f}$ is already a unit eigenvector of $U_\sigma$ with
  eigenvalue $\pm 1$. Proved on $K_2$ in `theorem_5_1_boundary_eigenvector_erratum` alongside the
  sharp boundary repairs `szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_one` and
  `szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_neg_one`.
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix SimpleGraph

/-! ### 1. Euclidean $L^2$ Norm on Arc Space $\mathbb{C}^{\mathcal{A}}$ -/

section ArcL2Norm

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Euclidean $L^2$ norm `‖v‖ = √(∑ z : G.Dart, ‖v z‖^2)` of an arc state vector
`v : G.Dart → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def arcL2Norm (v : G.Dart → ℂ) : ℝ :=
  Real.sqrt (∑ z : G.Dart, ‖v z‖ ^ 2)

/-- Definitional expansion of `arcL2Norm`. -/
theorem arcL2Norm_def (v : G.Dart → ℂ) :
    arcL2Norm G v = Real.sqrt (∑ z : G.Dart, ‖v z‖ ^ 2) := by rfl

@[simp, grind =]
theorem arcL2Norm_apply (v : G.Dart → ℂ) :
    arcL2Norm G v = Real.sqrt (∑ z : G.Dart, ‖v z‖ ^ 2) := by rfl

/-- Identification of `arcL2Norm G v` with the canonical `PiLp 2` (`EuclideanSpace ℂ G.Dart`)
norm `‖WithLp.toLp 2 v‖`. -/
theorem arcL2Norm_eq_toLp_norm (v : G.Dart → ℂ) :
    arcL2Norm G v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ G.Dart)‖ := by
  rw [arcL2Norm_def, EuclideanSpace.norm_eq]

/-- The Euclidean $L^2$ norm `arcL2Norm G v` is non-negative. -/
theorem arcL2Norm_nonneg (v : G.Dart → ℂ) : 0 ≤ arcL2Norm G v :=
  Real.sqrt_nonneg _

/-- Squared Euclidean $L^2$ norm `‖v‖^2 = ∑ z : G.Dart, ‖v z‖^2`. -/
theorem arcL2Norm_sq (v : G.Dart → ℂ) :
    arcL2Norm G v ^ 2 = ∑ z : G.Dart, ‖v z‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every coordinate amplitude is bounded by the Euclidean $L^2$ norm: `‖v a‖ ≤ ‖v‖`. -/
theorem norm_apply_le_arcL2Norm (v : G.Dart → ℂ) (a : G.Dart) :
    ‖v a‖ ≤ arcL2Norm G v := by
  rw [← Real.sqrt_sq (norm_nonneg (v a)), arcL2Norm_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun z _ ↦ sq_nonneg ‖v z‖) (Finset.mem_univ a))

/-- Negation invariance of the Euclidean $L^2$ norm `arcL2Norm`. -/
theorem arcL2Norm_neg (v : G.Dart → ℂ) : arcL2Norm G (-v) = arcL2Norm G v := by simp

/-- Triangle inequality for the Euclidean $L^2$ norm on `G.Dart → ℂ`:
`‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
theorem arcL2Norm_add_le (u v : G.Dart → ℂ) :
    arcL2Norm G (u + v) ≤ arcL2Norm G u + arcL2Norm G v := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z : G.Dart ↦ ‖u z‖)
    (fun z : G.Dart ↦ ‖v z‖)
  rw [← arcL2Norm_def G u, ← arcL2Norm_def G v] at hcs
  have hsum_le : (∑ z : G.Dart, ‖(u + v) z‖ ^ 2) ≤ (arcL2Norm G u + arcL2Norm G v) ^ 2 := by
    have hpt : ∑ z : G.Dart, ‖(u + v) z‖ ^ 2 ≤
        ∑ z : G.Dart, (‖u z‖ ^ 2 + 2 * (‖u z‖ * ‖v z‖) + ‖v z‖ ^ 2) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [Pi.add_apply]
      have h2 : ‖u z + v z‖ ^ 2 ≤ (‖u z‖ + ‖v z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u z) (v z)) 2
      linarith
    have hsplit : (∑ z : G.Dart, (‖u z‖ ^ 2 + 2 * (‖u z‖ * ‖v z‖) + ‖v z‖ ^ 2)) =
        (∑ z : G.Dart, ‖u z‖ ^ 2) + 2 * (∑ z : G.Dart, ‖u z‖ * ‖v z‖) +
          (∑ z : G.Dart, ‖v z‖ ^ 2) := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq_expand : (arcL2Norm G u + arcL2Norm G v) ^ 2 =
        (∑ z : G.Dart, ‖u z‖ ^ 2) + 2 * (arcL2Norm G u * arcL2Norm G v) +
          (∑ z : G.Dart, ‖v z‖ ^ 2) := by
      calc (arcL2Norm G u + arcL2Norm G v) ^ 2
          = arcL2Norm G u ^ 2 + 2 * (arcL2Norm G u * arcL2Norm G v) + arcL2Norm G v ^ 2 := by ring
        _ = (∑ z : G.Dart, ‖u z‖ ^ 2) + 2 * (arcL2Norm G u * arcL2Norm G v) +
              (∑ z : G.Dart, ‖v z‖ ^ 2) := by rw [arcL2Norm_sq, arcL2Norm_sq]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (arcL2Norm_nonneg G u) (arcL2Norm_nonneg G v))]
  exact Real.sqrt_le_sqrt hsum_le

private lemma sum_norm_sq_eq_dotProduct_star (w : G.Dart → ℂ) :
    ((∑ z : G.Dart, ‖w z‖ ^ 2 : ℝ) : ℂ) = dotProduct (star w) w := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

/-- Unitary invariance of `arcL2Norm` under powers of the Szegedy walk `U_σ^τ` whenever
`σ(a)^2 = 1` for all `a`. -/
theorem arcL2Norm_szegedyWalk_pow_mulVec [DecidableEq V] {σ : G.Dart → ℝ}
    (hσ : ∀ a, σ a * σ a = 1) (τ : ℕ) (v : G.Dart → ℂ) :
    arcL2Norm G ((szegedyWalk G σ ^ τ) *ᵥ v) = arcL2Norm G v := by
  rw [arcL2Norm_def, arcL2Norm_def]
  refine congrArg Real.sqrt ?_
  have h : ((∑ z : G.Dart, ‖((szegedyWalk G σ ^ τ) *ᵥ v) z‖ ^ 2 : ℝ) : ℂ) =
      ((∑ z : G.Dart, ‖v z‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_norm_sq_eq_dotProduct_star, sum_norm_sq_eq_dotProduct_star,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      szegedyWalk_pow_conjTranspose_mul_self G hσ τ, Matrix.one_mulVec]
  exact_mod_cast h

/-- Pythagorean identity for a linear combination `c₁ • φ₁ + c₂ • φ₂` of orthonormal arc vectors
`φ₁, φ₂ : G.Dart → ℂ`: `‖c₁ • φ₁ + c₂ • φ₂‖^2 = ‖c₁‖^2 + ‖c₂‖^2`. -/
theorem arcL2Norm_sq_smul_add_smul_of_orthonormal {φ₁ φ₂ : G.Dart → ℂ}
    (h1 : ∑ z : G.Dart, ‖φ₁ z‖ ^ 2 = 1) (h2 : ∑ z : G.Dart, ‖φ₂ z‖ ^ 2 = 1)
    (horth : ∑ z : G.Dart, star (φ₁ z) * φ₂ z = 0) (c₁ c₂ : ℂ) :
    arcL2Norm G (c₁ • φ₁ + c₂ • φ₂) ^ 2 = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
  rw [arcL2Norm_sq]
  have hd1 : dotProduct (star φ₁) φ₁ = 1 := by
    rw [← sum_norm_sq_eq_dotProduct_star, h1, Complex.ofReal_one]
  have hd2 : dotProduct (star φ₂) φ₂ = 1 := by
    rw [← sum_norm_sq_eq_dotProduct_star, h2, Complex.ofReal_one]
  have hd12 : dotProduct (star φ₁) φ₂ = 0 := horth
  have hd21 : dotProduct (star φ₂) φ₁ = 0 := by
    have hstar : star (dotProduct (star φ₁) φ₂) = dotProduct (star φ₂) φ₁ := by
      simp [dotProduct, mul_comm]
    rw [← hstar, hd12, star_zero]
  have hc : ((∑ z : G.Dart, ‖(c₁ • φ₁ + c₂ • φ₂) z‖ ^ 2 : ℝ) : ℂ) =
      (((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : ℂ)) := by
    rw [sum_norm_sq_eq_dotProduct_star]
    simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hd1, hd2, hd12, hd21, mul_one, mul_zero, add_zero, zero_add,
      RCLike.star_def, Complex.ofReal_add, Complex.ofReal_pow]
    rw [mul_comm c₁, mul_comm c₂, Complex.conj_mul', Complex.conj_mul']
  exact_mod_cast hc

end ArcL2Norm

/-! ### 2. Discriminant Matrix, Theorem 5.1 (Higuchi et al.), and Lemma 5.2 -/

section DiscriminantHelpers

private lemma dotProduct_star_self_eq_one_of_sum_norm_sq {V : Type*} [Fintype V]
    {f : V → ℂ} (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) :
    dotProduct (star f) f = 1 := by
  have h1 : dotProduct (star f) f = ((∑ x : V, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [h1, hnorm, Complex.ofReal_one]

private lemma exp_I_arccos_add_neg {μ : ℝ} (hμ : μ ∈ Set.Icc (-1) 1) :
    Complex.exp (Complex.I * (Real.arccos μ : ℂ)) +
      Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) = 2 * (μ : ℂ) := by
  have hcos : Real.cos (Real.arccos μ) = μ := Real.cos_arccos hμ.1 hμ.2
  have h1 : Complex.I * (Real.arccos μ : ℂ) = (Real.arccos μ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (Real.arccos μ : ℂ) = -(Real.arccos μ : ℂ) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  calc (Complex.cos (Real.arccos μ : ℂ) + Complex.sin (Real.arccos μ : ℂ) * Complex.I) +
          (Complex.cos (Real.arccos μ : ℂ) + -Complex.sin (Real.arccos μ : ℂ) * Complex.I)
      = 2 * Complex.cos (Real.arccos μ : ℂ) := by ring
    _ = 2 * (μ : ℂ) := by rw [← Complex.ofReal_cos, hcos]

private lemma exp_I_arccos_mul_neg (μ : ℝ) :
    Complex.exp (Complex.I * (Real.arccos μ : ℂ)) *
      Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 : Complex.I * (Real.arccos μ : ℂ) + -Complex.I * (Real.arccos μ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma exp_arccos_quad {μ : ℝ} (hμ : μ ∈ Set.Icc (-1) 1) {ω : ℂ}
    (hω : ω = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
      ω = Complex.exp (-Complex.I * (Real.arccos μ : ℂ))) :
    1 - ω * (2 * (μ : ℂ)) = -(ω * ω) := by
  have hsum := exp_I_arccos_add_neg hμ
  have hprod := exp_I_arccos_mul_neg μ
  rcases hω with rfl | rfl <;> { rw [← hsum, ← hprod]; ring }

private lemma star_exp_I_arccos (μ : ℝ) :
    star (Complex.exp (Complex.I * (Real.arccos μ : ℂ))) =
      Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) := by
  have h1 : Complex.I * (Real.arccos μ : ℂ) = (Real.arccos μ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (Real.arccos μ : ℂ) = ((-Real.arccos μ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [RCLike.star_def, h1, h2, ← Complex.exp_conj]
  exact congrArg Complex.exp (by simp)

private lemma star_exp_neg_I_arccos (μ : ℝ) :
    star (Complex.exp (-Complex.I * (Real.arccos μ : ℂ))) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) := by
  rw [← star_exp_I_arccos, star_star]

private lemma sin_arccos_pos_of_mem_Ioo {μ : ℝ} (hμ_oo : μ ∈ Set.Ioo (-1) 1) :
    0 < Real.sin (Real.arccos μ) := by
  rw [Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith [hμ_oo.1, hμ_oo.2])

end DiscriminantHelpers

section DiscriminantAndEigenlifting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The discriminant matrix `T_σ = d_σ S d_σ^* ∈ ℂ^{V × V}` associated with an arc sign function
`σ : G.Dart → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def discriminantMatrix (σ : G.Dart → ℝ) : Matrix V V ℂ :=
  signedBoundary G σ * groverShift G * (signedBoundary G σ)ᴴ

/-- Definitional expansion of `discriminantMatrix`. -/
theorem discriminantMatrix_def (σ : G.Dart → ℝ) :
    discriminantMatrix G σ = signedBoundary G σ * groverShift G * (signedBoundary G σ)ᴴ := by rfl

/-- The discriminant matrix `discriminantMatrix G σ` is Hermitian for every real sign function
`σ : G.Dart → ℝ`. -/
theorem discriminantMatrix_isHermitian (σ : G.Dart → ℝ) :
    (discriminantMatrix G σ).IsHermitian := by
  rw [Matrix.IsHermitian, discriminantMatrix_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    groverShift_conjTranspose, Matrix.mul_assoc]

/-- Entrywise characterization of the discriminant matrix `T_σ` as the normalized adjacency matrix
of the edge-signed graph: `(T_σ)_{x, y} = σ(x, y) σ(y, x) / (√(deg x) √(deg y))` if `G.Adj x y`,
and `0` otherwise. -/
theorem discriminantMatrix_apply (σ : G.Dart → ℝ) (x y : V) :
    discriminantMatrix G σ x y =
      if h : G.Adj x y then
        ((σ ⟨(x, y), h⟩ * σ ⟨(y, x), h.symm⟩ : ℝ) : ℂ) /
          (((Real.sqrt (G.degree x) : ℝ) : ℂ) * ((Real.sqrt (G.degree y) : ℝ) : ℂ))
      else 0 := by
  rw [discriminantMatrix_def, Matrix.mul_apply]
  have hrow (a : G.Dart) :
      (signedBoundary G σ * groverShift G) x a = signedBoundary G σ x a.symm := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a.symm (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ a.symm) h)]; simp
  simp_rw [hrow]
  by_cases h : G.Adj x y
  · simp only [h, ↓reduceDIte]
    let a₀ : G.Dart := ⟨(x, y), h⟩
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by
      by_cases hx : x = a.fst
      · have hy : y ≠ a.snd := fun h2 ↦ ha (Dart.ext _ _ (Prod.ext hx.symm h2.symm))
        simp [hy]
      · simp [hx]) (fun h ↦ absurd (Finset.mem_univ a₀) h)]
    have hsymm : a₀.symm = ⟨(y, x), h.symm⟩ := rfl
    simp only [signedBoundary_apply, signedBoundary_conjTranspose_apply, a₀,
      ↓reduceIte, hsymm, Complex.ofReal_mul]; ring
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hx : x = a.fst
    · have hy : y ≠ a.snd := fun hy ↦ h (hx ▸ hy ▸ a.adj)
      simp [hy]
    · simp [hx]

/-- Compatibility bridge identifying the unsigned discriminant matrix
`discriminantMatrix G (fun _ ↦ 1)` with the complexification of `SimpleGraph.symNormAdjMatrix`
from `PaperLib`. -/
theorem discriminantMatrix_one_eq_map_symNormAdjMatrix :
    discriminantMatrix G (fun _ ↦ 1) = G.symNormAdjMatrix.map Complex.ofRealHom := by
  ext x y
  rw [discriminantMatrix_apply, Matrix.map_apply, G.symNormAdjMatrix_apply]
  by_cases h : G.Adj x y
  · simp [h, one_div]
  · simp [h]

/-- The positive-phase lifted Szegedy eigenvector
`\varphi_{+\mu} = (1 / (\sqrt{2} |\sin(\arccos \mu)|)) (d_σ^* - e^{i \arccos \mu} S d_σ^*) f`
associated with a discriminant eigenvector `f` of eigenvalue `μ`. -/
@[nolint defsWithUnderscore]
noncomputable def szegedyEigenvectorPos (σ : G.Dart → ℝ) (μ : ℝ) (f : V → ℂ) : G.Dart → ℂ :=
  ((1 : ℂ) / ((Real.sqrt 2 * |Real.sin (Real.arccos μ)| : ℝ) : ℂ)) •
    (((signedBoundary G σ)ᴴ -
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
        (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f)

/-- Definitional expansion of `szegedyEigenvectorPos`. -/
theorem szegedyEigenvectorPos_def (σ : G.Dart → ℝ) (μ : ℝ) (f : V → ℂ) :
    szegedyEigenvectorPos G σ μ f =
      ((1 : ℂ) / ((Real.sqrt 2 * |Real.sin (Real.arccos μ)| : ℝ) : ℂ)) •
        (((signedBoundary G σ)ᴴ -
          Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
            (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f) := by rfl

@[simp, grind =]
theorem szegedyEigenvectorPos_apply (σ : G.Dart → ℝ) (μ : ℝ) (f : V → ℂ) (a : G.Dart) :
    szegedyEigenvectorPos G σ μ f a =
      ((1 : ℂ) / ((Real.sqrt 2 * |Real.sin (Real.arccos μ)| : ℝ) : ℂ)) *
        ((((signedBoundary G σ)ᴴ -
          Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
            (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f) a) := by rfl

/-- The negative-phase lifted Szegedy eigenvector
`\varphi_{-\mu} = (1 / (\sqrt{2} |\sin(\arccos \mu)|)) (d_σ^* - e^{-i \arccos \mu} S d_σ^*) f`
associated with a discriminant eigenvector `f` of eigenvalue `μ`. -/
@[nolint defsWithUnderscore]
noncomputable def szegedyEigenvectorNeg (σ : G.Dart → ℝ) (μ : ℝ) (f : V → ℂ) : G.Dart → ℂ :=
  ((1 : ℂ) / ((Real.sqrt 2 * |Real.sin (Real.arccos μ)| : ℝ) : ℂ)) •
    (((signedBoundary G σ)ᴴ -
      Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) •
        (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f)

/-- Definitional expansion of `szegedyEigenvectorNeg`. -/
theorem szegedyEigenvectorNeg_def (σ : G.Dart → ℝ) (μ : ℝ) (f : V → ℂ) :
    szegedyEigenvectorNeg G σ μ f =
      ((1 : ℂ) / ((Real.sqrt 2 * |Real.sin (Real.arccos μ)| : ℝ) : ℂ)) •
        (((signedBoundary G σ)ᴴ -
          Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) •
            (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f) := by rfl

@[simp, grind =]
theorem szegedyEigenvectorNeg_apply (σ : G.Dart → ℝ) (μ : ℝ) (f : V → ℂ) (a : G.Dart) :
    szegedyEigenvectorNeg G σ μ f a =
      ((1 : ℂ) / ((Real.sqrt 2 * |Real.sin (Real.arccos μ)| : ℝ) : ℂ)) *
        ((((signedBoundary G σ)ᴴ -
          Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) •
            (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f) a) := by rfl

/-- Action of `U_σ` on `d_σ^* f`: `U_σ (d_σ^* f) = S d_σ^* f` whenever `σ(a)^2 = 1`. -/
theorem szegedyWalk_mulVec_signedBoundary_conjTranspose
    {σ : G.Dart → ℝ} {f : V → ℂ} (hσ : ∀ a, σ a * σ a = 1) :
    szegedyWalk G σ *ᵥ ((signedBoundary G σ)ᴴ *ᵥ f) =
      (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f := by
  have hd : (signedBoundary G σ)ᴴ * signedBoundary G σ * (signedBoundary G σ)ᴴ =
      (signedBoundary G σ)ᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (signedBoundary_mul_conjTranspose_mul_self G hσ)
  have hmat : szegedyWalk G σ * (signedBoundary G σ)ᴴ =
      groverShift G * (signedBoundary G σ)ᴴ := by
    calc szegedyWalk G σ * (signedBoundary G σ)ᴴ
        = groverShift G * ((2 : ℂ) • ((signedBoundary G σ)ᴴ * signedBoundary G σ *
            (signedBoundary G σ)ᴴ) - (signedBoundary G σ)ᴴ) := by
            simp only [szegedyWalk_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
              Matrix.mul_assoc]
      _ = groverShift G * (signedBoundary G σ)ᴴ := by rw [hd, two_smul, add_sub_cancel_right]
  rw [Matrix.mulVec_mulVec, hmat]

/-- Action of `U_σ` on `S d_σ^* f` for an eigenvector `T_σ f = μ f`:
`U_σ (S d_σ^* f) = 2 μ (S d_σ^* f) - d_σ^* f`. -/
theorem szegedyWalk_mulVec_groverShift_signedBoundary_conjTranspose
    {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ} (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f) :
    szegedyWalk G σ *ᵥ ((groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f) =
      (2 * (μ : ℂ)) • ((groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f) -
        (signedBoundary G σ)ᴴ *ᵥ f := by
  have hmat : szegedyWalk G σ * (groverShift G * (signedBoundary G σ)ᴴ) =
      (2 : ℂ) • ((groverShift G * (signedBoundary G σ)ᴴ) * discriminantMatrix G σ) -
        (signedBoundary G σ)ᴴ := by
    calc szegedyWalk G σ * (groverShift G * (signedBoundary G σ)ᴴ)
        = (2 : ℂ) • ((groverShift G * (signedBoundary G σ)ᴴ) *
            (signedBoundary G σ * groverShift G * (signedBoundary G σ)ᴴ)) -
            (groverShift G * groverShift G) * (signedBoundary G σ)ᴴ := by
            simp only [szegedyWalk_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (2 : ℂ) • ((groverShift G * (signedBoundary G σ)ᴴ) * discriminantMatrix G σ) -
            (signedBoundary G σ)ᴴ := by
            rw [groverShift_mul_self, Matrix.one_mul, discriminantMatrix_def]
  rw [Matrix.mulVec_mulVec, hmat, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_smul, smul_smul]

private lemma szegedyWalk_mulVec_sub_smul_eq {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hμ : μ ∈ Set.Icc (-1) 1) {ω : ℂ}
    (hω : ω = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
      ω = Complex.exp (-Complex.I * (Real.arccos μ : ℂ))) :
    szegedyWalk G σ *ᵥ
        (((signedBoundary G σ)ᴴ - ω • (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f) =
      ω • (((signedBoundary G σ)ᴴ - ω • (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f) := by
  let u := (signedBoundary G σ)ᴴ *ᵥ f
  let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  change szegedyWalk G σ *ᵥ (u - ω • v) = ω • (u - ω • v)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul,
    szegedyWalk_mulVec_signedBoundary_conjTranspose G hσ,
    szegedyWalk_mulVec_groverShift_signedBoundary_conjTranspose G hf]
  change v - ω • ((2 * (μ : ℂ)) • v - u) = ω • (u - ω • v)
  ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc v a - ω * (2 * (μ : ℂ) * v a - u a)
      = ω * u a + (1 - ω * (2 * (μ : ℂ))) * v a := by ring
    _ = ω * u a + -(ω * ω) * v a := by rw [exp_arccos_quad hμ hω]
    _ = ω * (u a - ω * v a) := by ring

/-- Positive-phase Szegedy eigenlifting: `U_σ \varphi_{+\mu} = e^{i \arccos \mu} \varphi_{+\mu}`. -/
theorem szegedyWalk_mulVec_szegedyEigenvectorPos {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hμ : μ ∈ Set.Icc (-1) 1) :
    szegedyWalk G σ *ᵥ szegedyEigenvectorPos G σ μ f =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvectorPos G σ μ f := by
  rw [szegedyEigenvectorPos_def, Matrix.mulVec_smul,
    szegedyWalk_mulVec_sub_smul_eq G hσ hf hμ (Or.inl rfl), smul_comm]

/-- Negative-phase Szegedy eigenlifting:
`U_σ \varphi_{-\mu} = e^{-i \arccos \mu} \varphi_{-\mu}`. -/
theorem szegedyWalk_mulVec_szegedyEigenvectorNeg {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hμ : μ ∈ Set.Icc (-1) 1) :
    szegedyWalk G σ *ᵥ szegedyEigenvectorNeg G σ μ f =
      Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvectorNeg G σ μ f := by
  rw [szegedyEigenvectorNeg_def, Matrix.mulVec_smul,
    szegedyWalk_mulVec_sub_smul_eq G hσ hf hμ (Or.inr rfl), smul_comm]

/-- Iterated power action of `U_σ^τ` on `\varphi_{+\mu}`:
`U_σ^τ \varphi_{+\mu} = e^{i τ \arccos \mu} \varphi_{+\mu}`. -/
theorem szegedyWalk_pow_mulVec_szegedyEigenvectorPos {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hμ : μ ∈ Set.Icc (-1) 1) (τ : ℕ) :
    (szegedyWalk G σ ^ τ) *ᵥ szegedyEigenvectorPos G σ μ f =
      Complex.exp (Complex.I * ((τ : ℝ) * Real.arccos μ : ℂ)) •
        szegedyEigenvectorPos G σ μ f := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      szegedyWalk_mulVec_szegedyEigenvectorPos G hσ hf hμ, smul_smul, ← Complex.exp_add]
    exact congrArg (· • szegedyEigenvectorPos G σ μ f) (congrArg Complex.exp (by push_cast; ring))

/-- Iterated power action of `U_σ^τ` on `\varphi_{-\mu}`:
`U_σ^τ \varphi_{-\mu} = e^{-i τ \arccos \mu} \varphi_{-\mu}`. -/
theorem szegedyWalk_pow_mulVec_szegedyEigenvectorNeg {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hμ : μ ∈ Set.Icc (-1) 1) (τ : ℕ) :
    (szegedyWalk G σ ^ τ) *ᵥ szegedyEigenvectorNeg G σ μ f =
      Complex.exp (-Complex.I * ((τ : ℝ) * Real.arccos μ : ℂ)) •
        szegedyEigenvectorNeg G σ μ f := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      szegedyWalk_mulVec_szegedyEigenvectorNeg G hσ hf hμ, smul_smul, ← Complex.exp_add]
    exact congrArg (· • szegedyEigenvectorNeg G σ μ f) (congrArg Complex.exp (by push_cast; ring))

private lemma dotProduct_star_sub_smul_groverShift_signedBoundary
    {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hdeg : ∀ x : V, 0 < G.degree x) (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) (ω₁ ω₂ : ℂ) :
    let u := (signedBoundary G σ)ᴴ *ᵥ f
    let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f
    dotProduct (star (u - ω₁ • v)) (u - ω₂ • v) =
      1 - (ω₂ + star ω₁) * (μ : ℂ) + star ω₁ * ω₂ := by
  intro u v
  have hff : dotProduct (star f) f = 1 := dotProduct_star_self_eq_one_of_sum_norm_sq hnorm
  have huu : dotProduct (star u) u = 1 := by
    calc dotProduct (star u) u
        = dotProduct (star f ᵥ* signedBoundary G σ) ((signedBoundary G σ)ᴴ *ᵥ f) := by
            simp [u, Matrix.star_mulVec]
      _ = dotProduct (star f) ((signedBoundary G σ * (signedBoundary G σ)ᴴ) *ᵥ f) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 1 := by rw [signedBoundary_mul_conjTranspose G hσ hdeg, Matrix.one_mulVec, hff]
  have hvv : dotProduct (star v) v = 1 := by
    have hv_eq : v = groverShift G *ᵥ u := by simp [u, v, Matrix.mulVec_mulVec]
    calc dotProduct (star v) v
        = dotProduct (star u ᵥ* groverShift G) (groverShift G *ᵥ u) := by
            simp [hv_eq, Matrix.star_mulVec]
      _ = dotProduct (star u) ((groverShift G * groverShift G) *ᵥ u) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 1 := by rw [groverShift_mul_self, Matrix.one_mulVec, huu]
  have huv : dotProduct (star u) v = (μ : ℂ) := by
    calc dotProduct (star u) v
        = dotProduct (star f ᵥ* signedBoundary G σ)
            ((groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f) := by simp [u, v, Matrix.star_mulVec]
      _ = dotProduct (star f) (discriminantMatrix G σ *ᵥ f) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, discriminantMatrix_def,
              Matrix.mul_assoc]
      _ = (μ : ℂ) := by rw [hf, dotProduct_smul, smul_eq_mul, hff, mul_one]
  have hvu : dotProduct (star v) u = (μ : ℂ) := by
    have hstar : star (dotProduct (star u) v) = dotProduct (star v) u := by
      simp [dotProduct, mul_comm]
    rw [← hstar, huv, RCLike.star_def, Complex.conj_ofReal]
  simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, huu, hvv, huv, hvu]; ring

private lemma sum_norm_sq_lifted_eq_one {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hdeg : ∀ x : V, 0 < G.degree x) (hμ_oo : μ ∈ Set.Ioo (-1) 1)
    (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) {ω : ℂ}
    (hsum : ω + star ω = 2 * (μ : ℂ)) (hprod : star ω * ω = 1) :
    let r : ℝ := Real.sqrt 2 * |Real.sin (Real.arccos μ)|
    let φ : G.Dart → ℂ := ((1 : ℂ) / (r : ℂ)) •
      (((signedBoundary G σ)ᴴ - ω • (groverShift G * (signedBoundary G σ)ᴴ)) *ᵥ f)
    ∑ a : G.Dart, ‖φ a‖ ^ 2 = 1 := by
  intro r φ
  let u := (signedBoundary G σ)ᴴ *ᵥ f
  let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f
  have hsin_pos : 0 < Real.sin (Real.arccos μ) := sin_arccos_pos_of_mem_Ioo hμ_oo
  have hr_pos : 0 < r := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr hsin_pos.ne')
  have hr_sq : r ^ 2 = 2 * (1 - μ ^ 2) := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs, Real.sin_arccos,
      Real.sq_sqrt (by nlinarith [hμ_oo.1, hμ_oo.2])]
  have hφ_eq : φ = ((1 : ℂ) / (r : ℂ)) • (u - ω • v) := by
    ext a; simp [φ, u, v, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hf hdeg hnorm ω ω
  dsimp only [u, v] at hdot
  have hω_val : 1 - (ω + star ω) * (μ : ℂ) + star ω * ω = ((r ^ 2 : ℝ) : ℂ) := by
    rw [hsum, hprod, hr_sq]; push_cast; ring
  rw [hω_val] at hdot
  have hdot_φ : dotProduct (star φ) φ = 1 := by
    rw [hφ_eq, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hstar_r : star ((1 : ℂ) / (r : ℂ)) = (1 : ℂ) / (r : ℂ) := by simp
    rw [hstar_r, Complex.ofReal_pow]; field_simp [hr_c]
  have hsum_c : ((∑ a : G.Dart, ‖φ a‖ ^ 2 : ℝ) : ℂ) = dotProduct (star φ) φ := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [hdot_φ] at hsum_c; exact_mod_cast hsum_c

/-- Unit-norm normalization of `\varphi_{+\mu}` for `μ ∈ (-1, 1)` when `f` is a unit eigenvector of
`discriminantMatrix G σ` with eigenvalue `μ` on a graph without isolated vertices:
`∑ a, ‖\varphi_{+\mu}(a)‖^2 = 1`. -/
theorem sum_norm_sq_szegedyEigenvectorPos_eq_one {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hdeg : ∀ x : V, 0 < G.degree x) (hμ_oo : μ ∈ Set.Ioo (-1) 1)
    (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) :
    ∑ a : G.Dart, ‖szegedyEigenvectorPos G σ μ f a‖ ^ 2 = 1 := by
  refine sum_norm_sq_lifted_eq_one G hσ hf hdeg hμ_oo hnorm ?_ ?_
  · rw [star_exp_I_arccos]; exact exp_I_arccos_add_neg ⟨hμ_oo.1.le, hμ_oo.2.le⟩
  · rw [star_exp_I_arccos, mul_comm]; exact exp_I_arccos_mul_neg μ

/-- Unit-norm normalization of `\varphi_{-\mu}` for `μ ∈ (-1, 1)` when `f` is a unit eigenvector of
`discriminantMatrix G σ` with eigenvalue `μ` on a graph without isolated vertices:
`∑ a, ‖\varphi_{-\mu}(a)‖^2 = 1`. -/
theorem sum_norm_sq_szegedyEigenvectorNeg_eq_one {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hdeg : ∀ x : V, 0 < G.degree x) (hμ_oo : μ ∈ Set.Ioo (-1) 1)
    (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) :
    ∑ a : G.Dart, ‖szegedyEigenvectorNeg G σ μ f a‖ ^ 2 = 1 := by
  refine sum_norm_sq_lifted_eq_one G hσ hf hdeg hμ_oo hnorm ?_ ?_
  · rw [star_exp_neg_I_arccos, add_comm]; exact exp_I_arccos_add_neg ⟨hμ_oo.1.le, hμ_oo.2.le⟩
  · rw [star_exp_neg_I_arccos]; exact exp_I_arccos_mul_neg μ

/-- Mutual orthogonality of `\varphi_{+\mu}` and `\varphi_{-\mu}` for `μ ∈ (-1, 1)`:
`∑ a, star (\varphi_{+\mu}(a)) * \varphi_{-\mu}(a) = 0`. -/
theorem sum_star_szegedyEigenvectorPos_mul_neg_eq_zero {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f)
    (hdeg : ∀ x : V, 0 < G.degree x) (hμ_oo : μ ∈ Set.Ioo (-1) 1)
    (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) :
    ∑ a : G.Dart,
      star (szegedyEigenvectorPos G σ μ f a) * szegedyEigenvectorNeg G σ μ f a = 0 := by
  let φ_pos := szegedyEigenvectorPos G σ μ f
  let φ_neg := szegedyEigenvectorNeg G σ μ f
  let u := (signedBoundary G σ)ᴴ *ᵥ f
  let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f
  let ω_pos := Complex.exp (Complex.I * (Real.arccos μ : ℂ))
  let ω_neg := Complex.exp (-Complex.I * (Real.arccos μ : ℂ))
  let r : ℝ := Real.sqrt 2 * |Real.sin (Real.arccos μ)|
  have hφ_pos : φ_pos = ((1 : ℂ) / (r : ℂ)) • (u - ω_pos • v) := by
    ext a
    simp [φ_pos, u, v, ω_pos, r, szegedyEigenvectorPos_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hφ_neg : φ_neg = ((1 : ℂ) / (r : ℂ)) • (u - ω_neg • v) := by
    ext a
    simp [φ_neg, u, v, ω_neg, r, szegedyEigenvectorNeg_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hf hdeg hnorm ω_pos ω_neg
  dsimp only [u, v] at hdot
  have hω_zero : 1 - (ω_neg + star ω_pos) * (μ : ℂ) + star ω_pos * ω_neg = 0 := by
    have hq := exp_arccos_quad ⟨hμ_oo.1.le, hμ_oo.2.le⟩ (Or.inr rfl : ω_neg = _ ∨ ω_neg = ω_neg)
    rw [star_exp_I_arccos μ]
    calc 1 - (ω_neg + ω_neg) * (μ : ℂ) + ω_neg * ω_neg
        = (1 - ω_neg * (2 * (μ : ℂ))) + ω_neg * ω_neg := by ring
      _ = 0 := by rw [hq, neg_add_cancel]
  rw [hω_zero] at hdot
  change dotProduct (star φ_pos) φ_neg = 0
  rw [hφ_pos, hφ_neg, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hdot, mul_zero, mul_zero]

private lemma mem_spectrum_of_mulVec_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} {φ : α → ℂ} (hφ : φ ≠ 0) {ω : ℂ} (hvec : A *ᵥ φ = ω • φ) :
    ω ∈ spectrum ℂ A := by
  by_contra hnot
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
  obtain ⟨u, hu⟩ := hnot
  have hzero : (ω • (1 : Matrix α α ℂ) - A) *ᵥ φ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvec, sub_self]
  have hinv : (↑u⁻¹ : Matrix α α ℂ) * (ω • (1 : Matrix α α ℂ) - A) = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hφ0 : φ = 0 := by
    calc φ = (1 : Matrix α α ℂ) *ᵥ φ := (Matrix.one_mulVec φ).symm
      _ = ((↑u⁻¹ : Matrix α α ℂ) * (ω • (1 : Matrix α α ℂ) - A)) *ᵥ φ := by rw [hinv]
      _ = (↑u⁻¹ : Matrix α α ℂ) *ᵥ ((ω • (1 : Matrix α α ℂ) - A) *ᵥ φ) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact hφ hφ0

private lemma ne_zero_of_sum_norm_sq_eq_one {α : Type*} [Fintype α] {φ : α → ℂ}
    (hnorm : ∑ a : α, ‖φ a‖ ^ 2 = 1) : φ ≠ 0 := by
  intro h0
  subst h0
  simp at hnorm

/-- On any finite graph `G` without isolated vertices and any sign function `σ` with `σ(a)^2 = 1`,
if `μ : ℝ` is a real eigenvalue of `discriminantMatrix G σ` (`T_σ f = μ f` with `f ≠ 0`), then
`μ ∈ [-1, 1]` and both `e^{i arccos μ}` and `e^{-i arccos μ}` belong to
`spectrum ℂ (szegedyWalk G σ)`. -/
theorem mem_spectrum_szegedyWalk_of_discriminantMatrix {σ : G.Dart → ℝ} {μ : ℝ} {f : V → ℂ}
    (hσ : ∀ a, σ a * σ a = 1) (hdeg : ∀ x : V, 0 < G.degree x)
    (hf : discriminantMatrix G σ *ᵥ f = (μ : ℂ) • f) (hf0 : f ≠ 0) :
    μ ∈ Set.Icc (-1) 1 ∧
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∈ spectrum ℂ (szegedyWalk G σ) ∧
      Complex.exp (-Complex.I * (Real.arccos μ : ℂ)) ∈ spectrum ℂ (szegedyWalk G σ) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf0
  let s : ℝ := ∑ x : V, ‖f x‖ ^ 2
  have hs_pos : 0 < s := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
    (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖f x‖) (Finset.mem_univ x₀))
  let g : V → ℂ := ((1 / Real.sqrt s : ℝ) : ℂ) • f
  have hnorm_g : ∑ x : V, ‖g x‖ ^ 2 = 1 := by
    have hpt (x : V) : ‖g x‖ ^ 2 = (1 / s) * ‖f x‖ ^ 2 := by
      dsimp only [g]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, div_pow, one_pow, Real.sq_sqrt hs_pos.le]
    simp_rw [hpt, ← Finset.mul_sum]
    exact one_div_mul_cancel hs_pos.ne'
  have hg : discriminantMatrix G σ *ᵥ g = (μ : ℂ) • g := by
    rw [Matrix.mulVec_smul, hf, smul_comm]
  let u := (signedBoundary G σ)ᴴ *ᵥ g
  let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ g
  have hdot_sub : dotProduct (star (u - (1 : ℂ) • v)) (u - (1 : ℂ) • v) =
      ((2 * (1 - μ) : ℝ) : ℂ) := by
    rw [dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hg hdeg hnorm_g 1 1, star_one]
    push_cast; ring
  have hdot_add : dotProduct (star (u - (-1 : ℂ) • v)) (u - (-1 : ℂ) • v) =
      ((2 * (1 + μ) : ℝ) : ℂ) := by
    rw [dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hg hdeg hnorm_g (-1) (-1),
      star_neg, star_one]
    push_cast; ring
  have hre_sub : 2 * (1 - μ) = ∑ a : G.Dart, ‖(u - (1 : ℂ) • v) a‖ ^ 2 := by
    have h := congrArg Complex.re hdot_sub
    rw [← sum_norm_sq_eq_dotProduct_star, Complex.ofReal_re, Complex.ofReal_re] at h
    exact h.symm
  have hre_add : 2 * (1 + μ) = ∑ a : G.Dart, ‖(u - (-1 : ℂ) • v) a‖ ^ 2 := by
    have h := congrArg Complex.re hdot_add
    rw [← sum_norm_sq_eq_dotProduct_star, Complex.ofReal_re, Complex.ofReal_re] at h
    exact h.symm
  have hle1 : μ ≤ 1 := by
    have hnn : 0 ≤ 2 * (1 - μ) := hre_sub ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hge1 : -1 ≤ μ := by
    have hnn : 0 ≤ 2 * (1 + μ) := hre_add ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hIcc : μ ∈ Set.Icc (-1) 1 := ⟨hge1, hle1⟩
  refine ⟨hIcc, ?_⟩
  by_cases h1 : μ = 1
  · subst h1
    have huv : u = v := by
      have hsum0 : ∑ a : G.Dart, ‖(u - (1 : ℂ) • v) a‖ ^ 2 = 0 := by linarith
      ext a
      have ha0 : ‖(u - (1 : ℂ) • v) a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)
      have ha : (u - (1 : ℂ) • v) a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
      simpa [sub_eq_zero] using ha
    have hu_norm : ∑ a : G.Dart, ‖u a‖ ^ 2 = 1 := by
      have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hg hdeg hnorm_g 0 0
      simp only [zero_smul, star_zero, add_zero, zero_mul, sub_zero] at hdot
      have hdot' : ((∑ a : G.Dart, ‖u a‖ ^ 2 : ℝ) : ℂ) = 1 :=
        (sum_norm_sq_eq_dotProduct_star G u).trans hdot
      exact_mod_cast hdot'
    have hu0 : u ≠ 0 := ne_zero_of_sum_norm_sq_eq_one hu_norm
    have hwalk : szegedyWalk G σ *ᵥ u = (1 : ℂ) • u := by
      dsimp only [u]
      rw [szegedyWalk_mulVec_signedBoundary_conjTranspose G hσ]
      change v = (1 : ℂ) • u
      rw [← huv, one_smul]
    have hexp1 : Complex.exp (Complex.I * (Real.arccos (1 : ℝ) : ℂ)) = 1 := by simp
    have hexp2 : Complex.exp (-Complex.I * (Real.arccos (1 : ℝ) : ℂ)) = 1 := by simp
    rw [hexp1, hexp2]
    exact ⟨mem_spectrum_of_mulVec_eq hu0 hwalk, mem_spectrum_of_mulVec_eq hu0 hwalk⟩
  · by_cases hm1 : μ = -1
    · subst hm1
      have huv : v = -u := by
        have hsum0 : ∑ a : G.Dart, ‖(u - (-1 : ℂ) • v) a‖ ^ 2 = 0 := by linarith
        ext a
        have ha0 : ‖(u - (-1 : ℂ) • v) a‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)
        have ha : (u - (-1 : ℂ) • v) a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, sub_neg_eq_add] at ha
        exact eq_neg_of_add_eq_zero_right ha
      have hu_norm : ∑ a : G.Dart, ‖u a‖ ^ 2 = 1 := by
        have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hg hdeg hnorm_g 0 0
        simp only [zero_smul, star_zero, add_zero, zero_mul, sub_zero] at hdot
        have hdot' : ((∑ a : G.Dart, ‖u a‖ ^ 2 : ℝ) : ℂ) = 1 :=
          (sum_norm_sq_eq_dotProduct_star G u).trans hdot
        exact_mod_cast hdot'
      have hu0 : u ≠ 0 := ne_zero_of_sum_norm_sq_eq_one hu_norm
      have hwalk : szegedyWalk G σ *ᵥ u = (-1 : ℂ) • u := by
        dsimp only [u]
        rw [szegedyWalk_mulVec_signedBoundary_conjTranspose G hσ]
        change v = (-1 : ℂ) • u
        rw [huv, neg_one_smul]
      have hexp1 : Complex.exp (Complex.I * (Real.arccos (-1 : ℝ) : ℂ)) = -1 := by
        rw [Real.arccos_neg_one, mul_comm, Complex.exp_pi_mul_I]
      have hexp2 : Complex.exp (-Complex.I * (Real.arccos (-1 : ℝ) : ℂ)) = -1 := by
        rw [Real.arccos_neg_one, show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I)
            by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [hexp1, hexp2]
      exact ⟨mem_spectrum_of_mulVec_eq hu0 hwalk, mem_spectrum_of_mulVec_eq hu0 hwalk⟩
    · have hIoo : μ ∈ Set.Ioo (-1) 1 :=
        ⟨lt_of_le_of_ne hge1 (Ne.symm hm1), lt_of_le_of_ne hle1 h1⟩
      have hpos0 : szegedyEigenvectorPos G σ μ g ≠ 0 :=
        ne_zero_of_sum_norm_sq_eq_one
          (sum_norm_sq_szegedyEigenvectorPos_eq_one G hσ hg hdeg hIoo hnorm_g)
      have hneg0 : szegedyEigenvectorNeg G σ μ g ≠ 0 :=
        ne_zero_of_sum_norm_sq_eq_one
          (sum_norm_sq_szegedyEigenvectorNeg_eq_one G hσ hg hdeg hIoo hnorm_g)
      exact ⟨mem_spectrum_of_mulVec_eq hpos0
          (szegedyWalk_mulVec_szegedyEigenvectorPos G hσ hg hIcc),
        mem_spectrum_of_mulVec_eq hneg0
          (szegedyWalk_mulVec_szegedyEigenvectorNeg G hσ hg hIcc)⟩

/-- On any finite simple graph `G` without isolated vertices and any sign function `σ` with
`σ(a)^2 = 1`, every element `ν ∈ spectrum ℂ (discriminantMatrix G σ)` is real, lies in `[-1, 1]`,
and lifts to `e^{± i arccos(ν.re)} ∈ spectrum ℂ (szegedyWalk G σ)`. -/
theorem mem_spectrum_szegedyWalk_of_mem_spectrum_discriminantMatrix
    {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1) (hdeg : ∀ x : V, 0 < G.degree x)
    {ν : ℂ} (hν : ν ∈ spectrum ℂ (discriminantMatrix G σ)) :
    (ν.re : ℂ) = ν ∧ ν.re ∈ Set.Icc (-1 : ℝ) 1 ∧
      Complex.exp (Complex.I * (Real.arccos ν.re : ℂ)) ∈ spectrum ℂ (szegedyWalk G σ) ∧
      Complex.exp (-Complex.I * (Real.arccos ν.re : ℂ)) ∈ spectrum ℂ (szegedyWalk G σ) := by
  have hT := discriminantMatrix_isHermitian G σ
  rw [hT.spectrum_eq_image_range] at hν
  rcases hν with ⟨μ, ⟨i, rfl⟩, rfl⟩
  have hre : (RCLike.ofReal (K := ℂ) (hT.eigenvalues i)).re = hT.eigenvalues i := by simp
  have hcoe : ((hT.eigenvalues i : ℝ) : ℂ) = RCLike.ofReal (K := ℂ) (hT.eigenvalues i) := rfl
  have hf_ne : (⇑(hT.eigenvectorBasis i) : V → ℂ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hT.eigenvectorBasis.orthonormal.ne_zero i)
  have hvec : discriminantMatrix G σ *ᵥ ⇑(hT.eigenvectorBasis i) =
      (hT.eigenvalues i : ℂ) • ⇑(hT.eigenvectorBasis i) := by
    have h := hT.mulVec_eigenvectorBasis i
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  obtain ⟨hIcc, hpos, hneg⟩ := mem_spectrum_szegedyWalk_of_discriminantMatrix G hσ hdeg hvec hf_ne
  refine ⟨by rw [hre, hcoe], ?_, ?_, ?_⟩
  · rwa [hre]
  · rwa [hre]
  · rwa [hre]

/-- On any finite simple graph `G` without isolated vertices with `σ(a)^2 = 1`,
`{ e^{± i arccos μ} | μ ∈ Spec(T_σ) } ⊆ Spec(U_σ)`. -/
theorem spectrum_lifting_subset_spectrum_szegedyWalk
    {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1) (hdeg : ∀ x : V, 0 < G.degree x) :
    { ω : ℂ | ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ (discriminantMatrix G σ) ∧
        (ω = Complex.exp (Complex.I * (Real.arccos μ : ℂ)) ∨
          ω = Complex.exp (-Complex.I * (Real.arccos μ : ℂ))) } ⊆
      spectrum ℂ (szegedyWalk G σ) := by
  intro ω ⟨μ, hμ, hω⟩
  obtain ⟨_, _, hpos, hneg⟩ :=
    mem_spectrum_szegedyWalk_of_mem_spectrum_discriminantMatrix G hσ hdeg hμ
  have hre : (μ : ℂ).re = μ := Complex.ofReal_re μ
  rw [hre] at hpos hneg
  rcases hω with rfl | rfl <;> assumption

/-- Sharp boundary repair for Theorem 5.1 at `λ = 1`: when `G` has no isolated vertices,
`σ(a)^2 = 1`, and `f` is a unit eigenvector of `T_σ` for eigenvalue `1`, the lifted vector
`d_σ^* f` is already a unit eigenvector of `U_σ` with eigenvalue `1`. -/
theorem szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_one
    {σ : G.Dart → ℝ} {f : V → ℂ} (hσ : ∀ a, σ a * σ a = 1)
    (hdeg : ∀ x : V, 0 < G.degree x) (hf : discriminantMatrix G σ *ᵥ f = (1 : ℂ) • f)
    (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) :
    (∑ a : G.Dart, ‖((signedBoundary G σ)ᴴ *ᵥ f) a‖ ^ 2 = 1) ∧
      szegedyWalk G σ *ᵥ ((signedBoundary G σ)ᴴ *ᵥ f) =
        (1 : ℂ) • ((signedBoundary G σ)ᴴ *ᵥ f) := by
  let u := (signedBoundary G σ)ᴴ *ᵥ f
  let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f
  have hf' : discriminantMatrix G σ *ᵥ f = ((1 : ℝ) : ℂ) • f := by simpa using hf
  have huv : u = v := by
    have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hf' hdeg hnorm 1 1
    have hre : ∑ a : G.Dart, ‖(u - (1 : ℂ) • v) a‖ ^ 2 = 0 := by
      have h := congrArg Complex.re hdot
      rw [← sum_norm_sq_eq_dotProduct_star, Complex.ofReal_re] at h
      have h0 : Complex.re (1 - (1 + star (1 : ℂ)) * ((1 : ℝ) : ℂ) + star (1 : ℂ) * 1) = 0 := by
        norm_num
      linarith
    ext a
    have ha0 : ‖(u - (1 : ℂ) • v) a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre a (Finset.mem_univ a)
    have ha : (u - (1 : ℂ) • v) a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    simpa [sub_eq_zero] using ha
  have hu_norm : ∑ a : G.Dart, ‖u a‖ ^ 2 = 1 := by
    have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hf' hdeg hnorm 0 0
    simp only [zero_smul, star_zero, add_zero, zero_mul, sub_zero] at hdot
    have hdot' : ((∑ a : G.Dart, ‖u a‖ ^ 2 : ℝ) : ℂ) = 1 :=
      (sum_norm_sq_eq_dotProduct_star G u).trans hdot
    exact_mod_cast hdot'
  refine ⟨hu_norm, ?_⟩
  rw [szegedyWalk_mulVec_signedBoundary_conjTranspose G hσ]
  change v = (1 : ℂ) • u
  rw [← huv, one_smul]

/-- Sharp boundary repair for Theorem 5.1 at `λ = -1`: when `G` has no isolated vertices,
`σ(a)^2 = 1`, and `f` is a unit eigenvector of `T_σ` for eigenvalue `-1`, the lifted vector
`d_σ^* f` is already a unit eigenvector of `U_σ` with eigenvalue `-1`. -/
theorem szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_neg_one
    {σ : G.Dart → ℝ} {f : V → ℂ} (hσ : ∀ a, σ a * σ a = 1)
    (hdeg : ∀ x : V, 0 < G.degree x) (hf : discriminantMatrix G σ *ᵥ f = (-1 : ℂ) • f)
    (hnorm : ∑ x : V, ‖f x‖ ^ 2 = 1) :
    (∑ a : G.Dart, ‖((signedBoundary G σ)ᴴ *ᵥ f) a‖ ^ 2 = 1) ∧
      szegedyWalk G σ *ᵥ ((signedBoundary G σ)ᴴ *ᵥ f) =
        (-1 : ℂ) • ((signedBoundary G σ)ᴴ *ᵥ f) := by
  let u := (signedBoundary G σ)ᴴ *ᵥ f
  let v := (groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f
  have hf' : discriminantMatrix G σ *ᵥ f = ((-1 : ℝ) : ℂ) • f := by simpa using hf
  have huv : v = -u := by
    have hdot :=
      dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hf' hdeg hnorm (-1) (-1)
    have hre : ∑ a : G.Dart, ‖(u - (-1 : ℂ) • v) a‖ ^ 2 = 0 := by
      have h := congrArg Complex.re hdot
      rw [← sum_norm_sq_eq_dotProduct_star, Complex.ofReal_re] at h
      have h0 :
          Complex.re (1 - (-1 + star (-1 : ℂ)) * ((-1 : ℝ) : ℂ) + star (-1 : ℂ) * -1) = 0 := by
        simp [star_neg]
      linarith
    ext a
    have ha0 : ‖(u - (-1 : ℂ) • v) a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre a (Finset.mem_univ a)
    have ha : (u - (-1 : ℂ) • v) a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, sub_neg_eq_add] at ha
    exact eq_neg_of_add_eq_zero_right ha
  have hu_norm : ∑ a : G.Dart, ‖u a‖ ^ 2 = 1 := by
    have hdot := dotProduct_star_sub_smul_groverShift_signedBoundary G hσ hf' hdeg hnorm 0 0
    simp only [zero_smul, star_zero, add_zero, zero_mul, sub_zero] at hdot
    have hdot' : ((∑ a : G.Dart, ‖u a‖ ^ 2 : ℝ) : ℂ) = 1 :=
      (sum_norm_sq_eq_dotProduct_star G u).trans hdot
    exact_mod_cast hdot'
  refine ⟨hu_norm, ?_⟩
  rw [szegedyWalk_mulVec_signedBoundary_conjTranspose G hσ]
  change v = (-1 : ℂ) • u
  rw [huv, neg_one_smul]

/-- Boundary witness for Theorem 5.1 (`main_02.tex:669–679`): the paper states the lifted
normalized eigenvector formula
`φ_{±λ} = (1 / (√2 |sin θ_λ|)) (d_σ^* - e^{±i θ_λ} S d_σ^*) f` for every `λ ∈ Spec(T_σ)`
without excluding boundary eigenvalues `λ = ±1`. On the complete graph `K₂` (`⊤ : SimpleGraph
(Fin 2)`) with single-arc sign `σ_{a₀}`, both `1` and `-1` belong to `Spec(T_σ)` with normalized
eigenvectors `f1` and `fn1`, where `sin(arccos(±1)) = 0` causes both `szegedyEigenvectorPos` and
`szegedyEigenvectorNeg` to vanish identically (`= 0`), whereas the genuine unit eigenvectors of
`U_σ` for `±1` are `(signedBoundary G σ)ᴴ *ᵥ f1` and `(signedBoundary G σ)ᴴ *ᵥ fn1`. -/
theorem theorem_5_1_boundary_eigenvector_erratum :
    let G : SimpleGraph (Fin 2) := ⊤
    let a₀ : G.Dart := ⟨(0, 1), by decide⟩
    let σ : G.Dart → ℝ := singleArcSign G a₀
    let f1 : Fin 2 → ℂ :=
      fun i ↦ if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)
    let fn1 : Fin 2 → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
    IsArcSign G σ ∧ (∀ x : Fin 2, 0 < G.degree x) ∧
      (∑ x : Fin 2, ‖f1 x‖ ^ 2 = 1) ∧
      discriminantMatrix G σ *ᵥ f1 = (1 : ℂ) • f1 ∧
      (1 : ℂ) ∈ spectrum ℂ (discriminantMatrix G σ) ∧
      szegedyEigenvectorPos G σ 1 f1 = 0 ∧
      szegedyEigenvectorNeg G σ 1 f1 = 0 ∧
      (∑ a : G.Dart, ‖((signedBoundary G σ)ᴴ *ᵥ f1) a‖ ^ 2 = 1) ∧
      szegedyWalk G σ *ᵥ ((signedBoundary G σ)ᴴ *ᵥ f1) =
        (1 : ℂ) • ((signedBoundary G σ)ᴴ *ᵥ f1) ∧
      (∑ x : Fin 2, ‖fn1 x‖ ^ 2 = 1) ∧
      discriminantMatrix G σ *ᵥ fn1 = (-1 : ℂ) • fn1 ∧
      (-1 : ℂ) ∈ spectrum ℂ (discriminantMatrix G σ) ∧
      szegedyEigenvectorPos G σ (-1) fn1 = 0 ∧
      szegedyEigenvectorNeg G σ (-1) fn1 = 0 ∧
      (∑ a : G.Dart, ‖((signedBoundary G σ)ᴴ *ᵥ fn1) a‖ ^ 2 = 1) ∧
      szegedyWalk G σ *ᵥ ((signedBoundary G σ)ᴴ *ᵥ fn1) =
        (-1 : ℂ) • ((signedBoundary G σ)ᴴ *ᵥ fn1) := by
  intro G a₀ σ f1 fn1
  have hσ : IsArcSign G σ := isArcSign_singleArcSign G a₀
  have hdeg_val : ∀ x : Fin 2, G.degree x = 1 := by
    intro x
    rw [← G.card_neighborFinset_eq_degree]
    rcases x with ⟨_ | _ | k, hk⟩
    · have h : G.neighborFinset ⟨0, hk⟩ = {1} := by
        ext y; rcases y with ⟨_ | _ | m, hm⟩ <;> simp [G]; omega
      rw [h, Finset.card_singleton]
    · have h : G.neighborFinset ⟨0 + 1, hk⟩ = {0} := by
        ext y; rcases y with ⟨_ | _ | m, hm⟩ <;> simp [G]; omega
      rw [h, Finset.card_singleton]
    · omega
  have hdeg : ∀ x : Fin 2, 0 < G.degree x := fun x ↦ by rw [hdeg_val x]; omega
  have hT01 : discriminantMatrix G σ 0 1 = -1 := by
    rw [discriminantMatrix_apply]
    have hadj : G.Adj 0 1 := by decide
    simp only [hadj, ↓reduceDIte, hdeg_val, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      mul_one, div_one]
    have h01 : (⟨(0, 1), hadj⟩ : G.Dart) = a₀ := rfl
    have h10 : (⟨(1, 0), hadj.symm⟩ : G.Dart) ≠ a₀ := by
      intro h; have := congrArg (fun d : G.Dart ↦ d.fst) h; simp [a₀] at this
    simp [σ, h01, singleArcSign_of_ne G h10]
  have hT10 : discriminantMatrix G σ 1 0 = -1 := by
    rw [discriminantMatrix_apply]
    have hadj : G.Adj 1 0 := by decide
    simp only [hadj, ↓reduceDIte, hdeg_val, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      mul_one, div_one]
    have h01 : (⟨(0, 1), hadj.symm⟩ : G.Dart) = a₀ := rfl
    have h10 : (⟨(1, 0), hadj⟩ : G.Dart) ≠ a₀ := by
      intro h; have := congrArg (fun d : G.Dart ↦ d.fst) h; simp [a₀] at this
    simp [σ, h01, singleArcSign_of_ne G h10]
  have hT00 : discriminantMatrix G σ 0 0 = 0 := by
    rw [discriminantMatrix_apply]; simp [G]
  have hT11 : discriminantMatrix G σ 1 1 = 0 := by
    rw [discriminantMatrix_apply]; simp [G]
  have hnorm1 : ∑ x : Fin 2, ‖f1 x‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hsq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt (by positivity)]
    simp only [f1, ↓reduceIte, h10, norm_neg, hsq]
    norm_num
  have hnorm_neg1 : ∑ x : Fin 2, ‖fn1 x‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    have hsq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt (by positivity)]
    simp only [fn1, hsq]
    norm_num
  have hvec1 : discriminantMatrix G σ *ᵥ f1 = (1 : ℂ) • f1 := by
    ext x
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases x with ⟨_ | _ | k, hk⟩
    · simp [hT00, hT01, f1]
    · simp [hT10, hT11, f1]
    · omega
  have hvec_neg1 : discriminantMatrix G σ *ᵥ fn1 = (-1 : ℂ) • fn1 := by
    ext x
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases x with ⟨_ | _ | k, hk⟩
    · simp [hT00, hT01, fn1]
    · simp [hT10, hT11, fn1]
    · omega
  have hf1_ne : f1 ≠ 0 := ne_zero_of_sum_norm_sq_eq_one hnorm1
  have hfn1_ne : fn1 ≠ 0 := ne_zero_of_sum_norm_sq_eq_one hnorm_neg1
  have hspec1 : (1 : ℂ) ∈ spectrum ℂ (discriminantMatrix G σ) :=
    mem_spectrum_of_mulVec_eq hf1_ne hvec1
  have hspec_neg1 : (-1 : ℂ) ∈ spectrum ℂ (discriminantMatrix G σ) :=
    mem_spectrum_of_mulVec_eq hfn1_ne hvec_neg1
  have hpos1 : szegedyEigenvectorPos G σ 1 f1 = 0 := by
    ext a
    simp [szegedyEigenvectorPos_apply, Real.arccos_one, Real.sin_zero]
  have hneg1 : szegedyEigenvectorNeg G σ 1 f1 = 0 := by
    ext a
    simp [szegedyEigenvectorNeg_apply, Real.arccos_one, Real.sin_zero]
  have hpos_neg1 : szegedyEigenvectorPos G σ (-1) fn1 = 0 := by
    ext a
    simp [szegedyEigenvectorPos_apply, Real.arccos_neg_one, Real.sin_pi]
  have hneg_neg1 : szegedyEigenvectorNeg G σ (-1) fn1 = 0 := by
    ext a
    simp [szegedyEigenvectorNeg_apply, Real.arccos_neg_one, Real.sin_pi]
  obtain ⟨hrep1_norm, hrep1_walk⟩ :=
    szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_one
      G (fun a ↦ hσ.mul_self_eq_one a) hdeg hvec1 hnorm1
  obtain ⟨hrepn1_norm, hrepn1_walk⟩ :=
    szegedyWalk_mulVec_signedBoundary_conjTranspose_of_eigenvalue_neg_one
      G (fun a ↦ hσ.mul_self_eq_one a) hdeg hvec_neg1 hnorm_neg1
  exact ⟨hσ, hdeg, hnorm1, hvec1, hspec1, hpos1, hneg1, hrep1_norm, hrep1_walk,
    hnorm_neg1, hvec_neg1, hspec_neg1, hpos_neg1, hneg_neg1, hrepn1_norm, hrepn1_walk⟩

end DiscriminantAndEigenlifting

end Papers.arxiv_2604_19134
