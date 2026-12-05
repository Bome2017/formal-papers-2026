module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Spectral Graph
   Uncertainty Principles via the Graph Fractional Fourier Transform", arXiv:2607.06574 (v1),
   https://arxiv.org/abs/2607.06574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Papers.arxiv_2607_06574.JointOperators

/-!
# Numerical Range Uncertainty Principles and Polygonal Approximations

Formalizes the complex operator $\mathbf{A}^\alpha_{f,g} = \mathbf{D}_f + \mathrm{i}
\mathbf{B}^\alpha_g$, its numerical range $\mathcal{C}(\mathbf{A}^\alpha_{f,g})$ (Definition 1),
the Toeplitz–Hausdorff convexity and compactness of $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$,
the rotated operator supporting half-space characterization (Theorem 4 and Remark 4), and the
inner/outer polygonal sandwich approximation $\Gamma_{\mathrm{in}}(\boldsymbol{\beta}) \subseteq
\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g) \subseteq \Gamma_{\mathrm{out}}(\boldsymbol{\beta})$
and supporting-line intersection vertices (Section IV-C, Algorithm 1) from
*Spectral Graph Uncertainty Principles via the Graph Fractional Fourier Transform*
(`arXiv:2607.06574v1`).

## Main declarations

- `complexLocOp`, `complexLocNumericalRange`,
  `admissibleRegion_eq_image_numericalRange`: Definition 1 and Cartesian identification of
  $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$ with the numerical range of
  $\mathbf{A}^\alpha_{f,g}$.
- `isCompact_admissibleRegion`, `convex_admissibleRegion`: compactness and Toeplitz–Hausdorff
  convexity of $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$.
- `rotatedMaxEig`, `rotatedMaxEigvec`, `supportingLine`, `supportingHalfSpace`,
  `admissibleRegion_subset_supportingHalfSpace`, `boundaryPoint`,
  `boundaryPoint_mem_admissibleRegion`, `boundaryPoint_mem_supportingLine`,
  `balanced_uncertainty_bound`: Theorem 4 and Remark 4.
- `outerPolyApprox`, `innerPolyApprox`, `innerPolyApprox_subset_admissibleRegion`,
  `admissibleRegion_subset_outerPolyApprox`, `supportingLineIntersection`,
  `supportingLineIntersection_mem`: Section IV-C and Algorithm 1 polygonal approximations.

## Source correspondence

- `one-column.tex:801-819` (Definition 1): `complexLocOp`, `complexLocNumericalRange`,
  `admissibleRegion_eq_image_numericalRange`, `isCompact_admissibleRegion`,
  `convex_admissibleRegion`.
- `one-column.tex:820-861` (Theorem 4, Remark 4): `rotatedMaxEig`,
  `rotatedMaxEigvec`, `supportingLine`, `supportingHalfSpace`,
  `admissibleRegion_subset_supportingHalfSpace`, `boundaryPoint`,
  `boundaryPoint_mem_admissibleRegion`, `boundaryPoint_mem_supportingLine`,
  `rotatedJointOp_zero`, `rotatedJointOp_pi_div_two`, `balanced_uncertainty_bound`.
- `one-column.tex:917-1044` (Algorithm 1): `outerPolyApprox`,
  `innerPolyApprox`, `innerPolyApprox_subset_admissibleRegion`,
  `admissibleRegion_subset_outerPolyApprox`, `supportingLineIntersection`,
  `supportingLineIntersection_mem`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2607_06574

/-! ### Numerical Range Identification, Compactness, and Convexity (Definition 1) -/

section NumericalRangeGeometry

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex joint operator
$\mathbf{A}^\alpha_{f,g} := \mathbf{D}_f + \mathrm{i} \mathbf{B}^\alpha_g$. -/
def complexLocOp (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) : Matrix n n ℂ :=
  vertexLocOp f + Complex.I • specLocOp F gHat

/-- Definitional expansion of `complexLocOp`. -/
theorem complexLocOp_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    complexLocOp f F gHat = vertexLocOp f + Complex.I • specLocOp F gHat := by rfl

/-- **Definition 1 (`one-column.tex:806-817`)**: The numerical range
$\mathcal{C}(\mathbf{A}^\alpha_{f,g}) := \{ \mathbf{x}^{\mathrm{H}} \mathbf{A}^\alpha_{f,g}
\mathbf{x} \mid \mathbf{x} \in \mathbb{C}^N,\ \|\mathbf{x}\|_2 = 1 \}$. -/
def complexLocNumericalRange (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) : Set ℂ :=
  (complexLocOp f F gHat).numericalRange

/-- Definitional expansion of `complexLocNumericalRange`. -/
theorem complexLocNumericalRange_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    complexLocNumericalRange f F gHat = (complexLocOp f F gHat).numericalRange := by rfl

private lemma isHermitian_inner_im_zero {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ n) : (⟪x, H.toEuclideanLin x⟫_ℂ).im = 0 := by
  have hconj : star ⟪x, H.toEuclideanLin x⟫_ℂ = ⟪x, H.toEuclideanLin x⟫_ℂ := by
    rw [star_def, inner_conj_symm, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  have him := congrArg Complex.im hconj
  simp only [star_def, Complex.conj_im] at him
  linarith

/-- Quadratic-form decomposition
$\mathbf{x}^{\mathrm{H}} \mathbf{A}^\alpha_{f,g} \mathbf{x} =
\zeta_f(\mathbf{x}) + \mathrm{i}\,\eta^\alpha_g(\mathbf{x})$ for `‖x‖ = 1` (`Eq. 39`). -/
theorem inner_complexLocOp_of_norm_eq_one (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    ⟪x, (complexLocOp f F gHat).toEuclideanLin x⟫_ℂ =
      (vertexLocMeasure f x : ℂ) + Complex.I * (specLocMeasure F gHat x : ℂ) := by
  have himD : (⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ).im = 0 :=
    isHermitian_inner_im_zero (vertexLocOp_isHermitian f) x
  have himB : (⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ).im = 0 :=
    isHermitian_inner_im_zero (specLocOp_isHermitian F gHat) x
  have hlin :
      ⟪x, (complexLocOp f F gHat).toEuclideanLin x⟫_ℂ =
        ⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ +
          Complex.I * ⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ := by
    rw [complexLocOp_def, map_add, LinearMap.add_apply, inner_add_right]
    congr 1
    have hI : (Complex.I • specLocOp F gHat).toEuclideanLin x =
        Complex.I • (specLocOp F gHat).toEuclideanLin x := by
      ext i
      simp [toLpLin_apply]
    rw [hI, inner_smul_right]
  rw [hlin, vertexLocMeasure_of_norm_eq_one f hx, specLocMeasure_of_norm_eq_one F gHat hx]
  apply Complex.ext
  · simp [himB]
  · simp [himD]

/-- Identification of $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$ with the real-imaginary
image of $\mathcal{C}(\mathbf{A}^\alpha_{f,g})$ (`one-column.tex:818`). -/
theorem admissibleRegion_eq_image_numericalRange (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    admissibleRegion f F gHat =
      Complex.equivRealProdCLM '' complexLocNumericalRange f F gHat := by
  ext p
  simp only [mem_admissibleRegion_iff, complexLocNumericalRange_def,
    Matrix.mem_numericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟪x, (complexLocOp f F gHat).toEuclideanLin x⟫_ℂ, ⟨x, hx, rfl⟩, ?_⟩
    rw [inner_complexLocOp_of_norm_eq_one f F gHat hx]
    ext <;> simp
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [inner_complexLocOp_of_norm_eq_one f F gHat hx]
    ext <;> simp

/-- **Compactness of $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$ (`one-column.tex:818`)**. -/
theorem isCompact_admissibleRegion (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    IsCompact (admissibleRegion f F gHat) := by
  rw [admissibleRegion_eq_image_numericalRange]
  exact (complexLocOp f F gHat).isCompact_numericalRange.image
    Complex.equivRealProdCLM.continuous

/-- **Toeplitz–Hausdorff convexity of $\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$
(`one-column.tex:818`)**. -/
theorem convex_admissibleRegion (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    Convex ℝ (admissibleRegion f F gHat) := by
  rw [admissibleRegion_eq_image_numericalRange]
  exact (Matrix.convex_numericalRange (complexLocOp f F gHat)).linear_image
    Complex.equivRealProdCLM.toLinearMap

end NumericalRangeGeometry

/-! ### Rotated Operator Supporting Half-Spaces and Theorem 4 -/

section TheoremFour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The largest eigenvalue $\rho_1(\beta)$ of the Hermitian rotated operator
$\mathbf{R}^\alpha_{f,g}(\beta)$ on a nonempty vertex set `n`. -/
def rotatedMaxEig [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) : ℝ :=
  (rotatedJointOp_isHermitian f F gHat β).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `rotatedMaxEig`. -/
theorem rotatedMaxEig_def [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    rotatedMaxEig f F gHat β =
      (rotatedJointOp_isHermitian f F gHat β).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

/-- Every eigenvalue of $\mathbf{R}^\alpha_{f,g}(\beta)$ is bounded above by $\rho_1(\beta)$. -/
theorem rotatedJointOp_eigenvalues_le_rotatedMaxEig [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) (i : n) :
    (rotatedJointOp_isHermitian f F gHat β).eigenvalues i ≤ rotatedMaxEig f F gHat β := by
  let hR := rotatedJointOp_isHermitian f F gHat β
  have hroots :
      Multiset.map (RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues) Finset.univ.val =
        Multiset.map (RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues₀) Finset.univ.val := by
    rw [← hR.roots_charpoly_eq_eigenvalues, ← hR.roots_charpoly_eq_eigenvalues₀]
  have hmap : ((RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues) i) ∈
      Multiset.map (RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues₀) Finset.univ.val := by
    rw [← hroots]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmap
  have heq : hR.eigenvalues₀ k = hR.eigenvalues i := Complex.ofReal_injective hk
  rw [← heq]
  exact hR.eigenvalues₀_antitone (Fin.zero_le k)

/-- Existence of a unit eigenvector $\bm{\phi}_1(\beta)$ attaining $\rho_1(\beta)$. -/
theorem exists_unit_eigenvector_rotatedMaxEig [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    ∃ φ : EuclideanSpace ℂ n, ‖φ‖ = 1 ∧
      (rotatedJointOp f F gHat β).toEuclideanLin φ = (rotatedMaxEig f F gHat β : ℂ) • φ := by
  let hR := rotatedJointOp_isHermitian f F gHat β
  have h0_mem :
      ((hR.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : ℂ) ∈
        Multiset.map (RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues) Finset.univ.val := by
    have hroots :
        Multiset.map (RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues) Finset.univ.val =
          Multiset.map (RCLike.ofReal (K := ℂ) ∘ hR.eigenvalues₀) Finset.univ.val := by
      rw [← hR.roots_charpoly_eq_eigenvalues, ← hR.roots_charpoly_eq_eigenvalues₀]
    rw [hroots]
    exact Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)), rfl⟩
  obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp h0_mem
  have heig_val : hR.eigenvalues i₀ = rotatedMaxEig f F gHat β :=
    Complex.ofReal_injective hi₀
  refine ⟨hR.eigenvectorBasis i₀, hR.eigenvectorBasis.norm_eq_one i₀, ?_⟩
  apply WithLp.ofLp_injective 2
  rw [← heig_val]
  simpa [toLpLin_apply] using hR.mulVec_eigenvectorBasis i₀

/-- Chosen unit eigenvector $\bm{\phi}_1(\beta)$ of $\mathbf{R}^\alpha_{f,g}(\beta)$
corresponding to the largest eigenvalue $\rho_1(\beta)$. -/
def rotatedMaxEigvec [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    EuclideanSpace ℂ n :=
  (exists_unit_eigenvector_rotatedMaxEig f F gHat β).choose

/-- Norm specification of `rotatedMaxEigvec`: `‖rotatedMaxEigvec f F gHat β‖ = 1`. -/
theorem norm_rotatedMaxEigvec [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    ‖rotatedMaxEigvec f F gHat β‖ = 1 :=
  (exists_unit_eigenvector_rotatedMaxEig f F gHat β).choose_spec.1

/-- Eigenvector equation for `rotatedMaxEigvec`. -/
theorem rotatedJointOp_toEuclideanLin_rotatedMaxEigvec [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    (rotatedJointOp f F gHat β).toEuclideanLin (rotatedMaxEigvec f F gHat β) =
      (rotatedMaxEig f F gHat β : ℂ) • rotatedMaxEigvec f F gHat β :=
  (exists_unit_eigenvector_rotatedMaxEig f F gHat β).choose_spec.2

private lemma norm_sum_smul_basis_sq' {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (s : Finset m) (c : m → ℂ) :
    ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hinner :
      ⟪∑ i ∈ s, c i • b i, ∑ i ∈ s, c i • b i⟫_ℂ = ((∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum]
    refine (Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ ?_).trans ?_
    · rw [inner_smul_left, inner_smul_right, horth i j]
      simp [hji.symm]
    · rw [inner_smul_left, inner_smul_right, horth i i]
      simp only [↓reduceIte, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  exact_mod_cast congrArg Complex.re hinner

/-- Rayleigh upper bound: for every unit signal `‖x‖ = 1`,
`cos β * ζ_f(x) + sin β * η^α_g(x) ≤ ρ_1(β)` (`Appendix D`, `Eq. 57`). -/
theorem directionalLocMeasure_le_rotatedMaxEig [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    Real.cos β * vertexLocMeasure f x + Real.sin β * specLocMeasure F gHat x ≤
      rotatedMaxEig f F gHat β := by
  rw [← directionalLocMeasure_eq, directionalLocMeasure_def, hx, one_pow, div_one]
  let hR := rotatedJointOp_isHermitian f F gHat β
  let b := hR.eigenvectorBasis
  have hsum_all : ∑ i : n, ⟪b i, x⟫_ℂ • b i = x := by
    simpa [b.repr_apply_apply] using b.sum_repr x
  have hnorm_parseval : ∑ i : n, ‖⟪b i, x⟫_ℂ‖ ^ 2 = 1 := by
    rw [← norm_sum_smul_basis_sq' b Finset.univ _, hsum_all, hx, one_pow]
  have hquad_spec :
      (⟪x, (rotatedJointOp f F gHat β).toEuclideanLin x⟫_ℂ).re =
        ∑ i : n, hR.eigenvalues i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    have hRx :
        (rotatedJointOp f F gHat β).toEuclideanLin x =
          ∑ i : n, ((hR.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
      calc
        (rotatedJointOp f F gHat β).toEuclideanLin x
            = (rotatedJointOp f F gHat β).toEuclideanLin (∑ i : n, ⟪b i, x⟫_ℂ • b i) := by
              rw [hsum_all]
        _ = ∑ i : n, ⟪b i, x⟫_ℂ • (rotatedJointOp f F gHat β).toEuclideanLin (b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        _ = ∑ i : n, ((hR.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have heig :
                (rotatedJointOp f F gHat β).toEuclideanLin (b i) =
                  (hR.eigenvalues i : ℂ) • b i := by
              apply WithLp.ofLp_injective 2
              simpa [toLpLin_apply, b] using hR.mulVec_eigenvectorBasis i
            rw [heig, smul_smul, mul_comm]
    rw [hRx, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
    have hmul : ((hR.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ) * ⟪x, b i⟫_ℂ =
        (hR.eigenvalues i : ℂ) * (⟪b i, x⟫_ℂ * starRingEnd ℂ ⟪b i, x⟫_ℂ) := by
      rw [← inner_conj_symm x (b i)]
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hquad_spec]
  calc
    ∑ i : n, hR.eigenvalues i * ‖⟪b i, x⟫_ℂ‖ ^ 2
        ≤ ∑ i : n, rotatedMaxEig f F gHat β * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (rotatedJointOp_eigenvalues_le_rotatedMaxEig f F gHat β i) (sq_nonneg _)
    _ = rotatedMaxEig f F gHat β * ∑ i : n, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = rotatedMaxEig f F gHat β := by rw [hnorm_parseval, mul_one]

/-- The supporting line $\ell(\beta) := \{ (\zeta, \eta) \in \mathbb{R}^2 \mid
\cos\beta\,\zeta + \sin\beta\,\eta = \rho_1(\beta) \}$ (`one-column.tex:820-823`). -/
def supportingLine [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | Real.cos β * p.1 + Real.sin β * p.2 = rotatedMaxEig f F gHat β}

/-- The supporting half-space in `[0, 1]^2` induced by $\mathbf{R}^\alpha_{f,g}(\beta)$
(`Theorem 4`, `Eq. 40`). -/
def supportingHalfSpace [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    Set (ℝ × ℝ) :=
  {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 |
    Real.cos β * p.1 + Real.sin β * p.2 ≤ rotatedMaxEig f F gHat β}

/-- **Theorem 4 (`\label{thm4}`, `one-column.tex:825-831`)**: For any $\beta \in \mathbb{R}$
(in particular $\beta \in [0, 2\pi)$), the admissible region satisfies
$\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g) \subseteq
\{ (\zeta, \eta) \in [0, 1]^2 \mid \cos\beta\,\zeta + \sin\beta\,\eta \le \rho_1(\beta) \}$. -/
theorem admissibleRegion_subset_supportingHalfSpace [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) (β : ℝ) :
    admissibleRegion f F gHat ⊆ supportingHalfSpace f F gHat β := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_admissibleRegion_iff.mp hp
  exact ⟨⟨vertexLocMeasure_mem_Icc hf0 hf1 x, specLocMeasure_mem_Icc hF hg0 hg1 x⟩,
    directionalLocMeasure_le_rotatedMaxEig f F gHat β hx⟩

/-- The boundary point $p(\beta) := (\zeta_f(\bm{\phi}_1(\beta)),
\eta^\alpha_g(\bm{\phi}_1(\beta)))$ attained by the dominant eigenvector $\bm{\phi}_1(\beta)$
(`one-column.tex:841-848`, `924-932`). -/
def boundaryPoint [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) : ℝ × ℝ :=
  (vertexLocMeasure f (rotatedMaxEigvec f F gHat β),
    specLocMeasure F gHat (rotatedMaxEigvec f F gHat β))

/-- Each boundary point $p(\beta)$ lies in the admissible region
$\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$. -/
theorem boundaryPoint_mem_admissibleRegion [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    boundaryPoint f F gHat β ∈ admissibleRegion f F gHat :=
  mem_admissibleRegion_iff.mpr
    ⟨rotatedMaxEigvec f F gHat β, norm_rotatedMaxEigvec f F gHat β, rfl⟩

/-- Each boundary point $p(\beta)$ lies on the supporting line $\ell(\beta)$, proving tightness
of Theorem 4 (`one-column.tex:835-848`). -/
theorem boundaryPoint_mem_supportingLine [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    boundaryPoint f F gHat β ∈ supportingLine f F gHat β := by
  change Real.cos β * vertexLocMeasure f (rotatedMaxEigvec f F gHat β) +
      Real.sin β * specLocMeasure F gHat (rotatedMaxEigvec f F gHat β) =
    rotatedMaxEig f F gHat β
  have hnorm := norm_rotatedMaxEigvec f F gHat β
  have heig := rotatedJointOp_toEuclideanLin_rotatedMaxEigvec f F gHat β
  have hxx : ⟪rotatedMaxEigvec f F gHat β, rotatedMaxEigvec f F gHat β⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  rw [← directionalLocMeasure_eq, directionalLocMeasure_def, hnorm, one_pow, div_one, heig,
    inner_smul_right, hxx, mul_one, Complex.ofReal_re]

/-- **Remark 4 (part 1)**: At $\beta = 0$, $\mathbf{R}^\alpha_{f,g}(0) = \mathbf{D}_f$. -/
@[simp]
theorem rotatedJointOp_zero (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    rotatedJointOp f F gHat 0 = vertexLocOp f := by
  simp [rotatedJointOp_def]

/-- **Remark 4 (part 2)**: At $\beta = \pi / 2$,
$\mathbf{R}^\alpha_{f,g}(\pi / 2) = \mathbf{B}^\alpha_g$. -/
@[simp]
theorem rotatedJointOp_pi_div_two (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    rotatedJointOp f F gHat (Real.pi / 2) = specLocOp F gHat := by
  simp [rotatedJointOp_def]

/-- **Remark 4 (part 3, balanced case $\beta = \pi / 4$)**: For every pair
$(\zeta, \eta) \in \Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$,
$\zeta + \eta \le \sqrt{2}\,\rho_1(\pi / 4)$ (`one-column.tex:853-857`). -/
theorem balanced_uncertainty_bound [Nonempty n]
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ admissibleRegion f F gHat) :
    p.1 + p.2 ≤ Real.sqrt 2 * rotatedMaxEig f F gHat (Real.pi / 4) := by
  have hsub := (admissibleRegion_subset_supportingHalfSpace hf0 hf1 hF hg0 hg1 (Real.pi / 4) hp).2
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg 2)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 2 * (Real.sqrt 2 / 2 * p.1 + Real.sqrt 2 / 2 * p.2) = p.1 + p.2 := by
    calc
      Real.sqrt 2 * (Real.sqrt 2 / 2 * p.1 + Real.sqrt 2 / 2 * p.2)
          = (Real.sqrt 2 ^ 2 / 2) * (p.1 + p.2) := by ring
      _ = p.1 + p.2 := by rw [hsq]; ring
  linarith

end TheoremFour

/-! ### Polygonal Inner and Outer Approximations (Section IV-C & Algorithm 1) -/

section PolygonalApproximation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Outer polygonal approximation $\Gamma_{\mathrm{out}}(\boldsymbol{\beta}) :=
\bigcap_{m} \{ (\zeta, \eta) \in [0, 1]^2 \mid \cos\beta_m\,\zeta + \sin\beta_m\,\eta \le
\rho_1(\beta_m) \}$ (`Eq. 50`, `one-column.tex:963-967`). -/
def outerPolyApprox [Nonempty n] {ι : Type*}
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ι → ℝ) : Set (ℝ × ℝ) :=
  ⋂ m : ι, supportingHalfSpace f F gHat (β m)

/-- Inner polygonal approximation $\Gamma_{\mathrm{in}}(\boldsymbol{\beta}) :=
\mathrm{conv}\{ p(\beta_m) \}_{m}$ (`Eq. 51`, `one-column.tex:972-977`). -/
def innerPolyApprox [Nonempty n] {ι : Type*}
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ι → ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range (fun m : ι ↦ boundaryPoint f F gHat (β m)))

/-- **Polygonal sandwich theorem (inner containment, `Eq. 52`)**:
$\Gamma_{\mathrm{in}}(\boldsymbol{\beta}) \subseteq \Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g)$. -/
theorem innerPolyApprox_subset_admissibleRegion [Nonempty n] {ι : Type*}
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ι → ℝ) :
    innerPolyApprox f F gHat β ⊆ admissibleRegion f F gHat := by
  refine convexHull_min ?_ (convex_admissibleRegion f F gHat)
  rintro _ ⟨m, rfl⟩
  exact boundaryPoint_mem_admissibleRegion f F gHat (β m)

/-- **Polygonal sandwich theorem (outer containment, `Eq. 52`)**:
$\Gamma(\mathbf{D}_f, \mathbf{B}^\alpha_g) \subseteq \Gamma_{\mathrm{out}}(\boldsymbol{\beta})$. -/
theorem admissibleRegion_subset_outerPolyApprox [Nonempty n] {ι : Type*}
    {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) (β : ι → ℝ) :
    admissibleRegion f F gHat ⊆ outerPolyApprox f F gHat β := by
  rw [outerPolyApprox, Set.subset_iInter_iff]
  intro m
  exact admissibleRegion_subset_supportingHalfSpace hf0 hf1 hF hg0 hg1 (β m)

/-- Intersection point $q(\beta_1, \beta_2)$ of the supporting lines $\ell(\beta_1)$ and
$\ell(\beta_2)$ in Algorithm 1 (`one-column.tex:1031`). -/
def supportingLineIntersection [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β₁ β₂ : ℝ) : ℝ × ℝ :=
  let ρ₁ := rotatedMaxEig f F gHat β₁
  let ρ₂ := rotatedMaxEig f F gHat β₂
  let d := Real.sin (β₂ - β₁)
  ((ρ₁ * Real.sin β₂ - ρ₂ * Real.sin β₁) / d,
    (ρ₂ * Real.cos β₁ - ρ₁ * Real.cos β₂) / d)

/-- When $\sin(\beta_2 - \beta_1) \ne 0$, `supportingLineIntersection` lies on both supporting
lines $\ell(\beta_1)$ and $\ell(\beta_2)$ (`Algorithm 1`, `one-column.tex:1031`). -/
theorem supportingLineIntersection_mem [Nonempty n]
    (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) {β₁ β₂ : ℝ}
    (hdet : Real.sin (β₂ - β₁) ≠ 0) :
    supportingLineIntersection f F gHat β₁ β₂ ∈ supportingLine f F gHat β₁ ∧
      supportingLineIntersection f F gHat β₁ β₂ ∈ supportingLine f F gHat β₂ := by
  have hsin_sub : Real.sin (β₂ - β₁) = Real.sin β₂ * Real.cos β₁ - Real.cos β₂ * Real.sin β₁ :=
    Real.sin_sub β₂ β₁
  constructor
  · change Real.cos β₁ * ((rotatedMaxEig f F gHat β₁ * Real.sin β₂ -
      rotatedMaxEig f F gHat β₂ * Real.sin β₁) / Real.sin (β₂ - β₁)) +
      Real.sin β₁ * ((rotatedMaxEig f F gHat β₂ * Real.cos β₁ -
      rotatedMaxEig f F gHat β₁ * Real.cos β₂) / Real.sin (β₂ - β₁)) =
      rotatedMaxEig f F gHat β₁
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet, hsin_sub]
    ring
  · change Real.cos β₂ * ((rotatedMaxEig f F gHat β₁ * Real.sin β₂ -
      rotatedMaxEig f F gHat β₂ * Real.sin β₁) / Real.sin (β₂ - β₁)) +
      Real.sin β₂ * ((rotatedMaxEig f F gHat β₂ * Real.cos β₁ -
      rotatedMaxEig f F gHat β₁ * Real.cos β₂) / Real.sin (β₂ - β₁)) =
      rotatedMaxEig f F gHat β₂
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet, hsin_sub]
    ring

end PolygonalApproximation

end Papers.arxiv_2607_06574
