module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Hay, Nir Sharon, "Anchor-Based Function
   Extrapolation with Proven Bounds and Projection Guarantees", arXiv:2603.09937 (v1),
   https://arxiv.org/abs/2603.09937v1. Original paper copyright (c) 2026 Guy Hay, Nir Sharon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.RayleighBound
public import Papers.arxiv_2603_09937.FeasibleSet
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Worst-Case, Spectral, and Inner-Domain Extrapolation Bounds and Asymptotic Consistency

Formalizes Section 3.3 and Section 3.6 of Guy Hay and Nir Sharon, *Anchor-Based Function
Extrapolation with Proven Bounds and Projection Guarantees* (`arXiv:2603.09937v1`):

1. **Domain orthogonality, classical extrapolation condition number $\kappa$, and worst-case
   bounds**: for an
   $\Omega$-orthogonal basis $\{\phi_k\}_{k=1}^d$ spanning $\mathcal{F}$, proves
   $\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa}\,\mathcal{E}_\Omega(f, g)$ with
   $\kappa = d M_\Xi / m_\Omega$, and $\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa / d}\,
   \mathcal{E}_\Omega(f, g)$ when $\{\phi_k\}_{k=1}^d$ is also $\Xi$-orthogonal.
2. **$\Xi$-Gram matrix $\tilde{G}$, spectral condition number $\kappa_{\mathrm{spec}} =
   \lambda_{\max}(\tilde{G})$, tightness, and dominance $\kappa_{\mathrm{spec}} \le \kappa$**:
   proves
   $\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa_{\mathrm{spec}}}\,\mathcal{E}_\Omega(f, g)$ with exact
   attainment along the top eigenvector of $\tilde{G}$, and proves
   $\kappa_{\mathrm{spec}}(\tilde{\phi}) \le \kappa(\phi)$ for the $\Omega$-normalized basis
   $\tilde{\phi}_k = \phi_k / \|\phi_k\|_\Omega$ via Schur's matrix norm bound.
3. **Inner-domain condition ratio $\kappa_r$**: for a
   basis orthonormal on $A = \Omega \cup \Xi$, proves the unconditional division-free inequality
   $(1 - d \hat{M}_\Xi) E_\Xi(f, g) \le d \hat{M}_\Xi E_\Omega(f, g)$ and the sharp root bound
   $\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa_r}\,\mathcal{E}_\Omega(f, g)$ under the strict
   inequality $\hat{M}_\Xi < 1 / d$.
4. **Asymptotic singleton collapse under exact certification**: when anchor tolerances $\delta_i =
   \sqrt{\kappa_{\mathrm{spec}}}\,\mathcal{E}_\Omega(f, a_i)$ are certified exactly across a dense
   anchor family (or all anchors in $\mathcal{F}$), nested sub-intersections $\mathcal{S}_n$ have
   $\Xi$-diameter at most $4\sqrt{\kappa_{\mathrm{spec}}} / n$, every $h \in \mathcal{S}$ satisfies
   $\mathcal{E}_\Xi(f, h) = 0$, and $\mathcal{S} = \{f\}$ whenever $\|\cdot\|_\Xi$ is definite on
   $\mathcal{F}$.

## Main declarations

* `Papers.arxiv_2603_09937.IsDomainOrthogonal`, `Papers.arxiv_2603_09937.IsDomainOrthonormal`,
  `Papers.arxiv_2603_09937.normalizeBasis`,
  `Papers.arxiv_2603_09937.isDomainOrthonormal_normalizeBasis`: domain orthogonality,
  orthonormality, and $\Omega$-basis normalization.
* `Papers.arxiv_2603_09937.maxDomainNormSq`, `Papers.arxiv_2603_09937.minDomainNormSq`,
  `Papers.arxiv_2603_09937.classicalKappa`,
  `Papers.arxiv_2603_09937.domainSqError_le_sum_div_mul_of_isDomainOrthogonal`,
  `Papers.arxiv_2603_09937.domainRootError_le_sqrt_classicalKappa_mul`,
  `Papers.arxiv_2603_09937.domainRootError_le_sqrt_classicalKappa_div_mul`: Definition 3.7 and
  Theorem 3.8.
* `Papers.arxiv_2603_09937.gramMatrix`, `Papers.arxiv_2603_09937.isHermitian_gramMatrix`,
  `Papers.arxiv_2603_09937.posSemidef_gramMatrix`, `Papers.arxiv_2603_09937.spectralKappa`,
  `Papers.arxiv_2603_09937.spectralKappa_eq_opNorm`,
  `Papers.arxiv_2603_09937.domainRootError_le_sqrt_spectralKappa_mul`,
  `Papers.arxiv_2603_09937.exists_mem_span_domainRootError_eq_sqrt_spectralKappa_mul`,
  `Papers.arxiv_2603_09937.spectralKappa_normalizeBasis_le_classicalKappa`: Definition 3.9,
  Theorem 3.10, and Theorem 3.11.
* `Papers.arxiv_2603_09937.innerKappa`,
  `Papers.arxiv_2603_09937.one_sub_mul_domainSqError_le_of_isDomainOrthonormal_union`,
  `Papers.arxiv_2603_09937.domainRootError_le_sqrt_innerKappa_mul`: Theorem 3.12 (repaired).
* `Papers.arxiv_2603_09937.spectralCertifiedRadius`,
  `Papers.arxiv_2603_09937.innerCertifiedRadius`,
  `Papers.arxiv_2603_09937.domainRootError_le_spectralCertifiedRadius`,
  `Papers.arxiv_2603_09937.domainRootError_le_innerCertifiedRadius`: Algorithm 1 subset-anchor
  certification.
* `Papers.arxiv_2603_09937.idealAnchorFeasibleSet`,
  `Papers.arxiv_2603_09937.idealFeasibleSet`,
  `Papers.arxiv_2603_09937.idealNestedFeasibleSet`,
  `Papers.arxiv_2603_09937.domainRootError_le_of_mem_idealNestedFeasibleSet`,
  `Papers.arxiv_2603_09937.domainRootError_eq_zero_of_mem_idealFeasibleSet`,
  `Papers.arxiv_2603_09937.idealFeasibleSet_eq_singleton`,
  `Papers.arxiv_2603_09937.idealAllAnchorsFeasibleSet_eq_singleton`: Theorem 3.23.

## Source correspondence

* `arXiv_main.tex`:
  - `\label{def:classical_kappa}`: `Papers.arxiv_2603_09937.maxDomainNormSq`,
    `Papers.arxiv_2603_09937.minDomainNormSq`, `Papers.arxiv_2603_09937.classicalKappa`.
  - `\label{theorem:all_kappa_calculation}`:
    `Papers.arxiv_2603_09937.domainSqError_le_sum_div_mul_of_isDomainOrthogonal`,
    `Papers.arxiv_2603_09937.domainRootError_le_sqrt_classicalKappa_mul`,
    `Papers.arxiv_2603_09937.domainRootError_le_sqrt_classicalKappa_div_mul`.
  - `\label{def:spectral_kappa}`: `Papers.arxiv_2603_09937.gramMatrix`,
    `Papers.arxiv_2603_09937.spectralKappa`, `Papers.arxiv_2603_09937.spectralKappa_eq_opNorm`.
  - `\label{theorem:all_kappa_calculation_improved}`:
    `Papers.arxiv_2603_09937.domainSqError_le_spectralKappa_mul`,
    `Papers.arxiv_2603_09937.domainRootError_le_sqrt_spectralKappa_mul`,
    `Papers.arxiv_2603_09937.exists_mem_span_domainRootError_eq_sqrt_spectralKappa_mul`.
  - `\label{theorem:kappa_improved_always_better}`:
    `Papers.arxiv_2603_09937.normalizeBasis`,
    `Papers.arxiv_2603_09937.isDomainOrthonormal_normalizeBasis`,
    `Papers.arxiv_2603_09937.spectralKappa_normalizeBasis_le_classicalKappa`.
  - `\label{theorem:inner_kappa_calculation}`,
    `\label{remark:bound_comparison_with_inner}`:
    `Papers.arxiv_2603_09937.innerKappa`,
    `Papers.arxiv_2603_09937.one_sub_mul_domainSqError_le_of_isDomainOrthonormal_union`,
    `Papers.arxiv_2603_09937.domainRootError_le_sqrt_innerKappa_mul`.
  - `\label{alg:creating_anchor_functions}`:
    `Papers.arxiv_2603_09937.spectralCertifiedRadius`,
    `Papers.arxiv_2603_09937.innerCertifiedRadius`,
    `Papers.arxiv_2603_09937.domainRootError_le_spectralCertifiedRadius`,
    `Papers.arxiv_2603_09937.domainRootError_le_innerCertifiedRadius`.
  - `\label{theorem:ideal_feasible_space}`:
    `Papers.arxiv_2603_09937.idealFeasibleSet`,
    `Papers.arxiv_2603_09937.idealNestedFeasibleSet`,
    `Papers.arxiv_2603_09937.domainRootError_le_of_mem_idealNestedFeasibleSet`,
    `Papers.arxiv_2603_09937.domainRootError_eq_zero_of_mem_idealFeasibleSet`,
    `Papers.arxiv_2603_09937.idealFeasibleSet_eq_singleton`,
    `Papers.arxiv_2603_09937.idealAllAnchorsFeasibleSet_eq_singleton`.

## Formalization Notes

* In `\label{theorem:inner_kappa_calculation}` (`arXiv:2603.09937v1`, lines 612--622), condition
  `\eqref{eqn:cond_new_kappa}` writes the weak inequality $\hat{M}_\Xi \le 1 / d$, whereas dividing
  by $1 - d \hat{M}_\Xi$ (as noted in the proof at line 662) requires the strict inequality
  $\hat{M}_\Xi < 1 / d$: at the boundary $\hat{M}_\Xi = 1 / d$, $E_\Omega(f, g)$ can vanish while
  $E_\Xi(f, g) > 0$. Both the unconditional rearranged inequality
  $(1 - d \hat{M}_\Xi) E_\Xi \le d \hat{M}_\Xi E_\Omega$ and the strict-regime root bound under
  $\hat{M}_\Xi < 1 / d$ are formalized here; a smooth counterexample at $\hat{M}_\Xi = 1 / d$ is
  given in `Papers/arxiv_2603_09937/Errata.lean` and documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09937

open MeasureTheory Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Domain Orthogonality, Orthonormality, and Basis Expansion in $L^2(D, \mu)$ -/

section DomainOrthogonality

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X)

/-- Pairwise orthogonality $\langle \phi_i, \phi_j \rangle_D = 0$ ($i \ne j$) of a function family
on `D` with respect to `μ`. -/
def IsDomainOrthogonal {ι : Type*} (φ : ι → X → ℝ) : Prop :=
  Pairwise fun i j ↦ domainInner μ D (φ i) (φ j) = 0

/-- Definitional expansion of `Papers.arxiv_2603_09937.IsDomainOrthogonal`. -/
theorem isDomainOrthogonal_def {ι : Type*} (φ : ι → X → ℝ) :
    IsDomainOrthogonal μ D φ ↔ Pairwise fun i j ↦ domainInner μ D (φ i) (φ j) = 0 := Iff.rfl

@[simp, grind =]
theorem isDomainOrthogonal_iff {ι : Type*} {φ : ι → X → ℝ} :
    IsDomainOrthogonal μ D φ ↔ ∀ ⦃i j⦄, i ≠ j → domainInner μ D (φ i) (φ j) = 0 := Iff.rfl

/-- Orthonormality ($\|\phi_i\|_D^2 = 1$ and $\langle \phi_i, \phi_j \rangle_D = 0$ for $i \ne j$)
of a function family on `D` with respect to `μ`. -/
def IsDomainOrthonormal {ι : Type*} (φ : ι → X → ℝ) : Prop :=
  (∀ i, domainInner μ D (φ i) (φ i) = 1) ∧ IsDomainOrthogonal μ D φ

/-- Definitional expansion of `Papers.arxiv_2603_09937.IsDomainOrthonormal`. -/
theorem isDomainOrthonormal_def {ι : Type*} (φ : ι → X → ℝ) :
    IsDomainOrthonormal μ D φ ↔
      (∀ i, domainInner μ D (φ i) (φ i) = 1) ∧ IsDomainOrthogonal μ D φ :=
  Iff.rfl

@[simp, grind =]
theorem isDomainOrthonormal_iff {ι : Type*} {φ : ι → X → ℝ} :
    IsDomainOrthonormal μ D φ ↔
      (∀ i, domainInner μ D (φ i) (φ i) = 1) ∧ IsDomainOrthogonal μ D φ :=
  Iff.rfl

/-- Every domain-orthonormal family is domain-orthogonal. -/
theorem IsDomainOrthonormal.isDomainOrthogonal {μ : Measure X} {D : Set X} {ι : Type*}
    {φ : ι → X → ℝ} (h : IsDomainOrthonormal μ D φ) : IsDomainOrthogonal μ D φ := h.2

/-- Every member of a domain-orthonormal family has `domainSqNorm μ D (φ i) = 1`. -/
theorem IsDomainOrthonormal.domainSqNorm_eq_one {μ : Measure X} {D : Set X} {ι : Type*}
    {φ : ι → X → ℝ} (h : IsDomainOrthonormal μ D φ) (i : ι) :
    domainSqNorm μ D (φ i) = 1 := by
  rw [domainSqNorm_eq_domainInner_self, h.1 i]

/-- Every member of a domain-orthonormal family has `domainNorm μ D (φ i) = 1`. -/
theorem IsDomainOrthonormal.domainNorm_eq_one {μ : Measure X} {D : Set X} {ι : Type*}
    {φ : ι → X → ℝ} (h : IsDomainOrthonormal μ D φ) (i : ι) :
    domainNorm μ D (φ i) = 1 := by
  rw [domainNorm_def, h.domainSqNorm_eq_one i, Real.sqrt_one]

/-- Normalization $\tilde{\phi}_k(x) = \phi_k(x) / \|\phi_k\|_D$ of a function family on `D`. -/
def normalizeBasis {ι : Type*} (φ : ι → X → ℝ) (k : ι) (x : X) : ℝ :=
  φ k x / domainNorm μ D (φ k)

/-- Definitional expansion of `Papers.arxiv_2603_09937.normalizeBasis`. -/
theorem normalizeBasis_def {ι : Type*} (φ : ι → X → ℝ) (k : ι) (x : X) :
    normalizeBasis μ D φ k x = φ k x / domainNorm μ D (φ k) := by rfl

@[simp, grind =]
theorem normalizeBasis_apply {ι : Type*} (φ : ι → X → ℝ) (k : ι) (x : X) :
    normalizeBasis μ D φ k x = φ k x / domainNorm μ D (φ k) := by rfl

/-- Scaling a basis by domain norms preserves `MemLp` on any domain `E`. -/
theorem memLp_normalizeBasis {E : Set X} {ι : Type*} {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict E)) (k : ι) :
    MemLp (normalizeBasis μ D φ k) 2 (μ.restrict E) := by
  have heq : normalizeBasis μ D φ k = (domainNorm μ D (φ k))⁻¹ • φ k := by
    ext x
    simp [div_eq_inv_mul]
  rw [heq]
  exact (hφ k).const_smul _

/-- If `φ` has nonzero norms on `D`, `normalizeBasis μ D φ` spans the exact same function space as
`φ`. -/
theorem span_range_normalizeBasis_eq {ι : Type*} {φ : ι → X → ℝ}
    (hpos : ∀ k, domainNorm μ D (φ k) ≠ 0) :
    Submodule.span ℝ (Set.range (normalizeBasis μ D φ)) = Submodule.span ℝ (Set.range φ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have heq : normalizeBasis μ D φ k = (domainNorm μ D (φ k))⁻¹ • φ k := by
      ext x
      simp [div_eq_inv_mul]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have heq : φ k = domainNorm μ D (φ k) • normalizeBasis μ D φ k := by
      ext x
      simp [mul_div_cancel₀ _ (hpos k)]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Normalizing a `D`-orthogonal family with nonzero `D`-norms produces a `D`-orthonormal family. -/
theorem isDomainOrthonormal_normalizeBasis {ι : Type*} {φ : ι → X → ℝ}
    (horth : IsDomainOrthogonal μ D φ) (hpos : ∀ k, domainNorm μ D (φ k) ≠ 0) :
    IsDomainOrthonormal μ D (normalizeBasis μ D φ) := by
  have dinner : ∀ i j, domainInner μ D (normalizeBasis μ D φ i) (normalizeBasis μ D φ j) =
      (domainNorm μ D (φ i) * domainNorm μ D (φ j))⁻¹ * domainInner μ D (φ i) (φ j) := by
    intro i j
    have hprod : (fun x ↦ normalizeBasis μ D φ i x * normalizeBasis μ D φ j x) =
        fun x ↦ (domainNorm μ D (φ i) * domainNorm μ D (φ j))⁻¹ * (φ i x * φ j x) := by
      ext x
      simp only [normalizeBasis_def]
      ring
    rw [domainInner_def, hprod, integral_const_mul, ← domainInner_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [dinner i i, ← domainSqNorm_eq_domainInner_self, ← sq_domainNorm, sq,
      inv_mul_cancel₀ (mul_ne_zero (hpos i) (hpos i))]
  · dsimp only
    rw [dinner i j, horth hij, mul_zero]

private lemma exists_finset_linear_combination {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {ι : Type*} [Fintype ι] {φ : ι → M} {u : M} (hu : u ∈ Submodule.span ℝ (Set.range φ)) :
    ∃ c : ι → ℝ, ∑ k, c k • φ k = u := by
  classical
  induction hu using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨fun k ↦ if k = i then 1 else 0, ?_⟩
      simp
  | zero =>
      exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨cx, rfl⟩ := ihx
      obtain ⟨cy, rfl⟩ := ihy
      refine ⟨cx + cy, ?_⟩
      simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul a x _ ihx =>
      obtain ⟨cx, rfl⟩ := ihx
      refine ⟨a • cx, ?_⟩
      simp [Pi.smul_apply, mul_smul, Finset.smul_sum]

private lemma memLp_finset_sum_smul {ι : Type*} (s : Finset ι) {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (c : ι → ℝ) :
    MemLp (∑ k ∈ s, c k • φ k) 2 (μ.restrict D) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hφ a).const_smul (c a)).add ih

/-- Every linear combination `∑ k, c k • φ k` of `L^2(D, μ)` basis functions belongs to
`L^2(D, μ)`. -/
theorem memLp_sum_smul {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (c : ι → ℝ) :
    MemLp (∑ k, c k • φ k) 2 (μ.restrict D) :=
  memLp_finset_sum_smul μ D Finset.univ hφ c

/-- Every function in `Submodule.span ℝ (Set.range φ)` belongs to `L^2(D, μ)` when each `φ k`
belongs to `L^2(D, μ)`. -/
theorem memLp_of_mem_span_range {ι : Type*} [Finite ι] {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) {u : X → ℝ}
    (hu : u ∈ Submodule.span ℝ (Set.range φ)) :
    MemLp u 2 (μ.restrict D) := by
  cases nonempty_fintype ι
  obtain ⟨c, rfl⟩ := exists_finset_linear_combination hu
  exact memLp_sum_smul μ D hφ c

private lemma toLp_finset_sum_smul_eq {ι : Type*} (s : Finset ι) {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (c : ι → ℝ) :
    (memLp_finset_sum_smul μ D s hφ c).toLp (∑ k ∈ s, c k • φ k) =
      ∑ k ∈ s, c k • (hφ k).toLp (φ k) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 : MemLp (c a • φ a) 2 (μ.restrict D) := (hφ a).const_smul (c a)
      have h2 : MemLp (∑ k ∈ s, c k • φ k) 2 (μ.restrict D) :=
        memLp_finset_sum_smul μ D s hφ c
      have hsum : (memLp_finset_sum_smul μ D (insert a s) hφ c).toLp
          (∑ k ∈ insert a s, c k • φ k) =
          h1.toLp (c a • φ a) + h2.toLp (∑ k ∈ s, c k • φ k) := by
        have hadd := MemLp.toLp_add h1 h2
        simpa only [Finset.sum_insert ha] using hadd
      rw [hsum, Finset.sum_insert ha, (hφ a).toLp_const_smul (c a), ih]

private lemma toLp_sum_smul_eq {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (c : ι → ℝ) :
    (memLp_sum_smul μ D hφ c).toLp (∑ k, c k • φ k) =
      ∑ k, c k • (hφ k).toLp (φ k) :=
  toLp_finset_sum_smul_eq μ D Finset.univ hφ c

/-- Bilinear Gram expansion of `domainSqNorm μ D (∑ k, c k • φ k)` for `L^2(D, μ)` basis
functions. -/
theorem domainSqNorm_sum_smul {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (c : ι → ℝ) :
    domainSqNorm μ D (∑ k, c k • φ k) =
      ∑ i, ∑ j, c i * c j * domainInner μ D (φ i) (φ j) := by
  rw [domainSqNorm_eq_lp_norm_sq μ D (memLp_sum_smul μ D hφ c), toLp_sum_smul_eq μ D hφ c,
    ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← domainInner_eq_lp_inner μ D (hφ i) (hφ j)]
  ring

/-- Pythagorean identity `domainSqNorm μ D (∑ k, c k • φ k) = ∑ k, c k ^ 2 * domainSqNorm μ D (φ k)`
for a `D`-orthogonal family in `L^2(D, μ)`. -/
theorem domainSqNorm_sum_smul_of_isDomainOrthogonal {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (horth : IsDomainOrthogonal μ D φ) (c : ι → ℝ) :
    domainSqNorm μ D (∑ k, c k • φ k) = ∑ k, c k ^ 2 * domainSqNorm μ D (φ k) := by
  classical
  rw [domainSqNorm_sum_smul μ D hφ c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [← domainSqNorm_eq_domainInner_self, sq]
  · intro j _ hji
    rw [horth (Ne.symm hji), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Parseval identity `domainSqNorm μ D (∑ k, c k • φ k) = ∑ k, c k ^ 2` for a `D`-orthonormal
family in `L^2(D, μ)`. -/
theorem domainSqNorm_sum_smul_of_isDomainOrthonormal {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict D)) (horth : IsDomainOrthonormal μ D φ) (c : ι → ℝ) :
    domainSqNorm μ D (∑ k, c k • φ k) = ∑ k, c k ^ 2 := by
  rw [domainSqNorm_sum_smul_of_isDomainOrthogonal μ D hφ horth.isDomainOrthogonal c]
  simp [horth.domainSqNorm_eq_one]

end DomainOrthogonality

/-! ### 2. Classical Condition Number $\kappa$ and Worst-Case Extrapolation Bounds -/

section ClassicalKappa

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω Ξ : Set X)

/-- Maximum extrapolation-domain squared basis norm
$M_\Xi = \max_{k=1,\dots,d} \|\phi_k\|_\Xi^2$. -/
def maxDomainNormSq {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ domainSqNorm μ Ξ (φ k)

/-- Definitional expansion of `Papers.arxiv_2603_09937.maxDomainNormSq`. -/
theorem maxDomainNormSq_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) :
    maxDomainNormSq μ Ξ φ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ domainSqNorm μ Ξ (φ k) := by rfl

/-- Minimum sample-domain squared basis norm $m_\Omega = \min_{k=1,\dots,d} \|\phi_k\|_\Omega^2$. -/
def minDomainNormSq {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ domainSqNorm μ Ω (φ k)

/-- Definitional expansion of `Papers.arxiv_2603_09937.minDomainNormSq`. -/
theorem minDomainNormSq_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) :
    minDomainNormSq μ Ω φ =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ domainSqNorm μ Ω (φ k) := by rfl

/-- Classical worst-case extrapolation condition number $\kappa = d M_\Xi / m_\Omega$. -/
def classicalKappa {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) : ℝ :=
  (d : ℝ) * maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ

/-- Definitional expansion of `Papers.arxiv_2603_09937.classicalKappa`. -/
theorem classicalKappa_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) :
    classicalKappa μ Ω Ξ φ = (d : ℝ) * maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ := by rfl

/-- Each `domainSqNorm μ Ξ (φ k)` is bounded above by `maxDomainNormSq μ Ξ φ`. -/
theorem domainSqNorm_le_maxDomainNormSq {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (k : Fin d) :
    domainSqNorm μ Ξ (φ k) ≤ maxDomainNormSq μ Ξ φ :=
  Finset.le_sup' (fun i ↦ domainSqNorm μ Ξ (φ i)) (Finset.mem_univ k)

/-- `maxDomainNormSq μ Ξ φ` is nonnegative. -/
theorem maxDomainNormSq_nonneg {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) :
    0 ≤ maxDomainNormSq μ Ξ φ :=
  (domainSqNorm_nonneg μ Ξ (φ 0)).trans (domainSqNorm_le_maxDomainNormSq μ Ξ φ 0)

/-- `minDomainNormSq μ Ω φ` bounds every `domainSqNorm μ Ω (φ k)` from below. -/
theorem minDomainNormSq_le_domainSqNorm {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (k : Fin d) :
    minDomainNormSq μ Ω φ ≤ domainSqNorm μ Ω (φ k) :=
  Finset.inf'_le (fun i ↦ domainSqNorm μ Ω (φ i)) (Finset.mem_univ k)

/-- If every basis function has nonzero $\Omega$-norm, then `0 < minDomainNormSq μ Ω φ`. -/
theorem minDomainNormSq_pos {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0) :
    0 < minDomainNormSq μ Ω φ := by
  obtain ⟨k₀, -, hk₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin d ↦ domainSqNorm μ Ω (φ k))
  rw [minDomainNormSq_def, hk₀, ← sq_domainNorm]
  exact sq_pos_of_ne_zero (hpos k₀)

/-- `classicalKappa μ Ω Ξ φ` is nonnegative. -/
theorem classicalKappa_nonneg {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) :
    0 ≤ classicalKappa μ Ω Ξ φ := by
  rw [classicalKappa_def]
  have hmin : 0 ≤ minDomainNormSq μ Ω φ := by
    rw [minDomainNormSq_def, Finset.le_inf'_iff]
    exact fun k _ ↦ domainSqNorm_nonneg μ Ω (φ k)
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (maxDomainNormSq_nonneg μ Ξ φ)) hmin

/-- Sharp sum-of-ratios squared extrapolation bound: if `φ` is $\Omega$-orthogonal with nonzero
$\Omega$-norms, then for all $f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$,
$E_\Xi(f, g) \le \left(\sum_k \|\phi_k\|_\Xi^2 / \|\phi_k\|_\Omega^2\right) E_\Omega(f, g)$. -/
theorem domainSqError_le_sum_div_mul_of_isDomainOrthogonal {d : ℕ} {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    domainSqError μ Ξ f g ≤
      (∑ k, domainSqNorm μ Ξ (φ k) / domainSqNorm μ Ω (φ k)) * domainSqError μ Ω f g := by
  obtain ⟨c, hc⟩ := exists_finset_linear_combination (Submodule.sub_mem _ hf hg)
  rw [domainSqError_eq_domainSqNorm_sub, domainSqError_eq_domainSqNorm_sub, ← hc,
    domainSqNorm_sum_smul_of_isDomainOrthogonal μ Ω hφΩ horth c]
  have hnormΞ : domainNorm μ Ξ (∑ k, c k • φ k) ≤
      ∑ k, (|c k| * domainNorm μ Ω (φ k)) * (domainNorm μ Ξ (φ k) / domainNorm μ Ω (φ k)) := by
    rw [domainNorm_eq_lp_norm μ Ξ (memLp_sum_smul μ Ξ hφΞ c), toLp_sum_smul_eq μ Ξ hφΞ c]
    calc ‖∑ k : Fin d, c k • (hφΞ k).toLp (φ k)‖
        ≤ ∑ k : Fin d, ‖c k • (hφΞ k).toLp (φ k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, |c k| * domainNorm μ Ξ (φ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, ← domainNorm_eq_lp_norm μ Ξ (hφΞ k)]
      _ = ∑ k : Fin d,
            (|c k| * domainNorm μ Ω (φ k)) * (domainNorm μ Ξ (φ k) / domainNorm μ Ω (φ k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [hpos k]
  have hsqΞ : domainSqNorm μ Ξ (∑ k, c k • φ k) ≤
      (∑ k, (|c k| * domainNorm μ Ω (φ k)) *
        (domainNorm μ Ξ (φ k) / domainNorm μ Ω (φ k))) ^ 2 := by
    rw [← sq_domainNorm]
    exact pow_le_pow_left₀ (domainNorm_nonneg μ Ξ _) hnormΞ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin d ↦ |c k| * domainNorm μ Ω (φ k))
    (fun k : Fin d ↦ domainNorm μ Ξ (φ k) / domainNorm μ Ω (φ k))
  have hcs1 : ∑ k : Fin d, (|c k| * domainNorm μ Ω (φ k)) ^ 2 =
      ∑ k : Fin d, c k ^ 2 * domainSqNorm μ Ω (φ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, sq_abs, sq_domainNorm]
  have hcs2 : ∑ k : Fin d, (domainNorm μ Ξ (φ k) / domainNorm μ Ω (φ k)) ^ 2 =
      ∑ k : Fin d, domainSqNorm μ Ξ (φ k) / domainSqNorm μ Ω (φ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, sq_domainNorm, sq_domainNorm]
  rw [hcs1, hcs2, mul_comm] at hcs
  exact hsqΞ.trans hcs

/-- If `φ` is $\Omega$-orthogonal with nonzero $\Omega$-norms, then for all
$f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$,
$\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa}\,\mathcal{E}_\Omega(f, g)$. -/
theorem domainRootError_le_sqrt_classicalKappa_mul {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    domainRootError μ Ξ f g ≤
      Real.sqrt (classicalKappa μ Ω Ξ φ) * domainRootError μ Ω f g := by
  have hm_pos : 0 < minDomainNormSq μ Ω φ := minDomainNormSq_pos μ Ω hpos
  have hsum_le : ∑ k : Fin d, domainSqNorm μ Ξ (φ k) / domainSqNorm μ Ω (φ k) ≤
      classicalKappa μ Ω Ξ φ := by
    calc ∑ k : Fin d, domainSqNorm μ Ξ (φ k) / domainSqNorm μ Ω (φ k)
        ≤ ∑ _k : Fin d, maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact div_le_div₀ (maxDomainNormSq_nonneg μ Ξ φ)
            (domainSqNorm_le_maxDomainNormSq μ Ξ φ k) hm_pos
            (minDomainNormSq_le_domainSqNorm μ Ω φ k)
      _ = classicalKappa μ Ω Ξ φ := by
          simp [classicalKappa_def, mul_div_assoc]
  have hsq : domainSqError μ Ξ f g ≤ classicalKappa μ Ω Ξ φ * domainSqError μ Ω f g :=
    (domainSqError_le_sum_div_mul_of_isDomainOrthogonal μ Ω Ξ hφΩ hφΞ horth hpos hf hg).trans
      (mul_le_mul_of_nonneg_right hsum_le (domainSqError_nonneg μ Ω f g))
  rw [← sqrt_domainSqError, ← sqrt_domainSqError,
    ← Real.sqrt_mul (classicalKappa_nonneg μ Ω Ξ φ)]
  exact Real.sqrt_le_sqrt hsq

/-- If `φ` is orthogonal on both $\Omega$ and $\Xi$ with nonzero $\Omega$-norms, then for all
$f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$,
$\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa / d}\,\mathcal{E}_\Omega(f, g)$. -/
theorem domainRootError_le_sqrt_classicalKappa_div_mul {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horthΩ : IsDomainOrthogonal μ Ω φ)
    (horthΞ : IsDomainOrthogonal μ Ξ φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    domainRootError μ Ξ f g ≤
      Real.sqrt (classicalKappa μ Ω Ξ φ / (d : ℝ)) * domainRootError μ Ω f g := by
  obtain ⟨c, hc⟩ := exists_finset_linear_combination (Submodule.sub_mem _ hf hg)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hm_pos : 0 < minDomainNormSq μ Ω φ := minDomainNormSq_pos μ Ω hpos
  have hratio : classicalKappa μ Ω Ξ φ / (d : ℝ) =
      maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ := by
    rw [classicalKappa_def]
    field_simp [hd_pos.ne']
  have hsq : domainSqError μ Ξ f g ≤
      (classicalKappa μ Ω Ξ φ / (d : ℝ)) * domainSqError μ Ω f g := by
    rw [hratio, domainSqError_eq_domainSqNorm_sub, domainSqError_eq_domainSqNorm_sub, ← hc,
      domainSqNorm_sum_smul_of_isDomainOrthogonal μ Ξ hφΞ horthΞ c,
      domainSqNorm_sum_smul_of_isDomainOrthogonal μ Ω hφΩ horthΩ c, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : 0 < domainSqNorm μ Ω (φ k) :=
      hm_pos.trans_le (minDomainNormSq_le_domainSqNorm μ Ω φ k)
    have hdiv : domainSqNorm μ Ξ (φ k) / domainSqNorm μ Ω (φ k) ≤
        maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ :=
      div_le_div₀ (maxDomainNormSq_nonneg μ Ξ φ)
        (domainSqNorm_le_maxDomainNormSq μ Ξ φ k) hm_pos
        (minDomainNormSq_le_domainSqNorm μ Ω φ k)
    have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (sq_nonneg (c k)) hk_pos.le)
    calc c k ^ 2 * domainSqNorm μ Ξ (φ k)
        = (domainSqNorm μ Ξ (φ k) / domainSqNorm μ Ω (φ k)) *
            (c k ^ 2 * domainSqNorm μ Ω (φ k)) := by
          field_simp [hk_pos.ne']
      _ ≤ (maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ) *
            (c k ^ 2 * domainSqNorm μ Ω (φ k)) := hmul
  rw [← sqrt_domainSqError, ← sqrt_domainSqError,
    ← Real.sqrt_mul (div_nonneg (classicalKappa_nonneg μ Ω Ξ φ) hd_pos.le)]
  exact Real.sqrt_le_sqrt hsq

end ClassicalKappa

/-! ### 3. $\Xi$-Gram Matrix, Spectral Condition Number $\kappa_{\mathrm{spec}}$, and Dominance -/

section SpectralKappa

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω Ξ : Set X)

/-- The $\Xi$-Gram matrix $\tilde{G}_{ij} = \langle \phi_i, \phi_j \rangle_\Xi$ of a basis `φ`. -/
def gramMatrix {d : ℕ} (φ : Fin d → X → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ domainInner μ Ξ (φ i) (φ j)

/-- Definitional expansion of `Papers.arxiv_2603_09937.gramMatrix`. -/
theorem gramMatrix_def {d : ℕ} (φ : Fin d → X → ℝ) :
    gramMatrix μ Ξ φ = Matrix.of fun i j ↦ domainInner μ Ξ (φ i) (φ j) := by rfl

@[simp, grind =]
theorem gramMatrix_apply {d : ℕ} (φ : Fin d → X → ℝ) (i j : Fin d) :
    gramMatrix μ Ξ φ i j = domainInner μ Ξ (φ i) (φ j) := by rfl

/-- The $\Xi$-Gram matrix `gramMatrix μ Ξ φ` is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_gramMatrix {d : ℕ} (φ : Fin d → X → ℝ) :
    (gramMatrix μ Ξ φ).IsHermitian := by
  ext i j
  simp [domainInner_comm]

/-- For any `c : EuclideanSpace ℝ (Fin d)` and `L^2(Ξ, μ)` basis `φ`,
`domainSqNorm μ Ξ (∑ k, c k • φ k) = ⟪c, (gramMatrix μ Ξ φ).toEuclideanLin c⟫_ℝ`. -/
theorem domainSqNorm_sum_smul_eq_inner_gramMatrix {d : ℕ} {φ : Fin d → X → ℝ}
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ)) (c : EuclideanSpace ℝ (Fin d)) :
    domainSqNorm μ Ξ (∑ k, c k • φ k) =
      ⟪c, (gramMatrix μ Ξ φ).toEuclideanLin c⟫_ℝ := by
  rw [domainSqNorm_sum_smul μ Ξ hφΞ (fun k ↦ c k), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : ((gramMatrix μ Ξ φ).toEuclideanLin c).ofLp i =
      ∑ j : Fin d, domainInner μ Ξ (φ i) (φ j) * c.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct]
  rw [hlin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `L^2(Ξ, μ)` basis functions `φ`, `gramMatrix μ Ξ φ` is positive semidefinite. -/
theorem posSemidef_gramMatrix {d : ℕ} {φ : Fin d → X → ℝ}
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ)) :
    (gramMatrix μ Ξ φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_gramMatrix μ Ξ φ, fun x ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ gramMatrix μ Ξ φ *ᵥ x =
      domainSqNorm μ Ξ (∑ k, c k • φ k) := by
    rw [domainSqNorm_sum_smul_eq_inner_gramMatrix μ Ξ hφΞ c,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hquad]
  exact domainSqNorm_nonneg μ Ξ _

/-- Spectral extrapolation condition number $\kappa_{\mathrm{spec}} = \lambda_{\max}(\tilde{G})$,
defined as the largest eigenvalue `(isHermitian_gramMatrix μ Ξ φ).eigenvalues₀ 0`. -/
def spectralKappa {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) : ℝ :=
  (isHermitian_gramMatrix μ Ξ φ).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `Papers.arxiv_2603_09937.spectralKappa`. -/
theorem spectralKappa_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) :
    spectralKappa μ Ξ φ =
      (isHermitian_gramMatrix μ Ξ φ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

/-- `spectralKappa μ Ξ φ` coincides with the Euclidean operator norm `‖gramMatrix μ Ξ φ‖`. -/
theorem spectralKappa_eq_opNorm {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ)) :
    spectralKappa μ Ξ φ = ‖gramMatrix μ Ξ φ‖ :=
  (posSemidef_gramMatrix μ Ξ hφΞ).l2_opNorm_eq_eigenvalues₀_zero.symm

/-- Nonnegativity of `spectralKappa μ Ξ φ` for `L^2(Ξ, μ)` basis functions. -/
theorem spectralKappa_nonneg {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ)) :
    0 ≤ spectralKappa μ Ξ φ := by
  rw [spectralKappa_eq_opNorm μ Ξ hφΞ]
  exact norm_nonneg _

/-- Squared spectral extrapolation bound: if `φ` is $\Omega$-orthonormal, then for all
$f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$,
$E_\Xi(f, g) \le \kappa_{\mathrm{spec}} E_\Omega(f, g)$. -/
theorem domainSqError_le_spectralKappa_mul {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthonormal μ Ω φ)
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    domainSqError μ Ξ f g ≤ spectralKappa μ Ξ φ * domainSqError μ Ω f g := by
  obtain ⟨c₀, hc₀⟩ := exists_finset_linear_combination (Submodule.sub_mem _ hf hg)
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c₀
  have hc : ∑ k, c k • φ k = f - g := hc₀
  have hΩ : domainSqError μ Ω f g = ‖c‖ ^ 2 := by
    rw [domainSqError_eq_domainSqNorm_sub, ← hc,
      domainSqNorm_sum_smul_of_isDomainOrthonormal μ Ω hφΩ horth (fun k ↦ c k),
      EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hΞ : domainSqError μ Ξ f g = ⟪c, (gramMatrix μ Ξ φ).toEuclideanLin c⟫_ℝ := by
    rw [domainSqError_eq_domainSqNorm_sub, ← hc,
      domainSqNorm_sum_smul_eq_inner_gramMatrix μ Ξ hφΞ c]
  rw [hΞ, hΩ, spectralKappa_def]
  exact (isHermitian_gramMatrix μ Ξ φ).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq c

/-- Root spectral extrapolation bound: if `φ` is $\Omega$-orthonormal, then for all
$f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$,
$\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa_{\mathrm{spec}}}\,\mathcal{E}_\Omega(f, g)$. -/
theorem domainRootError_le_sqrt_spectralKappa_mul {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthonormal μ Ω φ)
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    domainRootError μ Ξ f g ≤
      Real.sqrt (spectralKappa μ Ξ φ) * domainRootError μ Ω f g := by
  rw [← sqrt_domainSqError, ← sqrt_domainSqError,
    ← Real.sqrt_mul (spectralKappa_nonneg μ Ξ hφΞ)]
  exact Real.sqrt_le_sqrt (domainSqError_le_spectralKappa_mul μ Ω Ξ hφΩ hφΞ horth hf hg)

/-- Tightness of the spectral extrapolation bound: for any $\Omega$-orthonormal basis `φ`, any
target $f \in \mathrm{span}\{\phi_k\}_{k=1}^d$, and any prescribed in-domain root error $r \ge 0$,
there exists $g \in \mathrm{span}\{\phi_k\}_{k=1}^d$ with $\mathcal{E}_\Omega(f, g) = r$ and
exact equality $\mathcal{E}_\Xi(f, g) = \sqrt{\kappa_{\mathrm{spec}}}\,\mathcal{E}_\Omega(f, g)$. -/
theorem exists_mem_span_domainRootError_eq_sqrt_spectralKappa_mul {d : ℕ} [NeZero d]
    {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthonormal μ Ω φ)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ g ∈ Submodule.span ℝ (Set.range φ),
      domainRootError μ Ω f g = r ∧
      domainRootError μ Ξ f g =
        Real.sqrt (spectralKappa μ Ξ φ) * domainRootError μ Ω f g := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_gramMatrix μ Ξ φ)
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  let u : EuclideanSpace ℝ (Fin d) := b idx
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
  have heig : (gramMatrix μ Ξ φ).toEuclideanLin u = spectralKappa μ Ξ φ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx
  let c : EuclideanSpace ℝ (Fin d) := r • u
  let e : X → ℝ := ∑ k, c k • φ k
  have he_mem : e ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hsub : f - (f - e) = e := sub_sub_cancel f e
  have hΩ : domainRootError μ Ω f (f - e) = r := by
    have hsq : domainSqError μ Ω f (f - e) = r ^ 2 := by
      rw [domainSqError_eq_domainSqNorm_sub, hsub,
        domainSqNorm_sum_smul_of_isDomainOrthonormal μ Ω hφΩ horth (fun k ↦ c k)]
      calc ∑ k : Fin d, c k ^ 2 = ‖c‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
        _ = r ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hr, hu_norm, mul_one]
    rw [← sqrt_domainSqError, hsq, Real.sqrt_sq hr]
  refine ⟨f - e, Submodule.sub_mem _ hf he_mem, hΩ, ?_⟩
  have hsqΞ : domainSqError μ Ξ f (f - e) = spectralKappa μ Ξ φ * r ^ 2 := by
    rw [domainSqError_eq_domainSqNorm_sub, hsub,
      domainSqNorm_sum_smul_eq_inner_gramMatrix μ Ξ hφΞ c]
    dsimp [c]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, heig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    ring
  rw [← sqrt_domainSqError, hsqΞ, hΩ,
    Real.sqrt_mul (spectralKappa_nonneg μ Ξ hφΞ), Real.sqrt_sq hr]

/-- Dominance of the spectral condition number over the classical condition number: for any
$\Omega$-orthogonal basis `φ` with nonzero $\Omega$-norms, the $\Omega$-normalized basis
`normalizeBasis μ Ω φ` satisfies
$\kappa_{\mathrm{spec}}(\tilde{\phi}) \le \kappa(\phi) = d M_\Xi / m_\Omega$. -/
theorem spectralKappa_normalizeBasis_le_classicalKappa {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0) :
    spectralKappa μ Ξ (normalizeBasis μ Ω φ) ≤ classicalKappa μ Ω Ξ φ := by
  have hnormΞ : ∀ k, MemLp (normalizeBasis μ Ω φ k) 2 (μ.restrict Ξ) :=
    memLp_normalizeBasis μ Ω hφΞ
  rw [spectralKappa_eq_opNorm μ Ξ hnormΞ]
  refine (Matrix.l2_opNorm_le_maxRowL1_of_isHermitian
    (isHermitian_gramMatrix μ Ξ (normalizeBasis μ Ω φ))).trans ?_
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨classicalKappa_nonneg μ Ω Ξ φ, fun i ↦ ?_⟩
  have hm_pos : 0 < minDomainNormSq μ Ω φ := minDomainNormSq_pos μ Ω hpos
  have hentry : ∀ j : Fin d,
      ‖gramMatrix μ Ξ (normalizeBasis μ Ω φ) i j‖ ≤
        maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ := fun j ↦ by
    rw [gramMatrix_apply, Real.norm_eq_abs]
    have hprod : (fun x ↦ normalizeBasis μ Ω φ i x * normalizeBasis μ Ω φ j x) =
        fun x ↦ (domainNorm μ Ω (φ i) * domainNorm μ Ω (φ j))⁻¹ * (φ i x * φ j x) := by
      ext x
      simp only [normalizeBasis_def]
      ring
    have dinner : domainInner μ Ξ (normalizeBasis μ Ω φ i) (normalizeBasis μ Ω φ j) =
        domainInner μ Ξ (φ i) (φ j) / (domainNorm μ Ω (φ i) * domainNorm μ Ω (φ j)) := by
      rw [domainInner_def, hprod, integral_const_mul, ← domainInner_def, div_eq_inv_mul]
    have hden_pos : 0 < domainNorm μ Ω (φ i) * domainNorm μ Ω (φ j) :=
      mul_pos (lt_of_le_of_ne (domainNorm_nonneg μ Ω _) (Ne.symm (hpos i)))
        (lt_of_le_of_ne (domainNorm_nonneg μ Ω _) (Ne.symm (hpos j)))
    have hnum : |domainInner μ Ξ (φ i) (φ j)| ≤ maxDomainNormSq μ Ξ φ := by
      have hcs := abs_domainInner_le_mul_domainNorm μ Ξ (hφΞ i) (hφΞ j)
      have hi : domainNorm μ Ξ (φ i) ≤ Real.sqrt (maxDomainNormSq μ Ξ φ) := by
        rw [domainNorm_def]
        exact Real.sqrt_le_sqrt (domainSqNorm_le_maxDomainNormSq μ Ξ φ i)
      have hj : domainNorm μ Ξ (φ j) ≤ Real.sqrt (maxDomainNormSq μ Ξ φ) := by
        rw [domainNorm_def]
        exact Real.sqrt_le_sqrt (domainSqNorm_le_maxDomainNormSq μ Ξ φ j)
      calc |domainInner μ Ξ (φ i) (φ j)|
          ≤ domainNorm μ Ξ (φ i) * domainNorm μ Ξ (φ j) := hcs
        _ ≤ Real.sqrt (maxDomainNormSq μ Ξ φ) * Real.sqrt (maxDomainNormSq μ Ξ φ) :=
            mul_le_mul hi hj (domainNorm_nonneg _ _ _) (Real.sqrt_nonneg _)
        _ = maxDomainNormSq μ Ξ φ := Real.mul_self_sqrt (maxDomainNormSq_nonneg μ Ξ φ)
    have hden : minDomainNormSq μ Ω φ ≤ domainNorm μ Ω (φ i) * domainNorm μ Ω (φ j) := by
      have hi : Real.sqrt (minDomainNormSq μ Ω φ) ≤ domainNorm μ Ω (φ i) := by
        rw [domainNorm_def]
        exact Real.sqrt_le_sqrt (minDomainNormSq_le_domainSqNorm μ Ω φ i)
      have hj : Real.sqrt (minDomainNormSq μ Ω φ) ≤ domainNorm μ Ω (φ j) := by
        rw [domainNorm_def]
        exact Real.sqrt_le_sqrt (minDomainNormSq_le_domainSqNorm μ Ω φ j)
      calc minDomainNormSq μ Ω φ
          = Real.sqrt (minDomainNormSq μ Ω φ) * Real.sqrt (minDomainNormSq μ Ω φ) :=
            (Real.mul_self_sqrt hm_pos.le).symm
        _ ≤ domainNorm μ Ω (φ i) * domainNorm μ Ω (φ j) :=
            mul_le_mul hi hj (Real.sqrt_nonneg _) (domainNorm_nonneg _ _ _)
    rw [dinner, abs_div, abs_of_pos hden_pos]
    exact div_le_div₀ (maxDomainNormSq_nonneg μ Ξ φ) hnum hm_pos hden
  calc (gramMatrix μ Ξ (normalizeBasis μ Ω φ)).rowL1Norm i
      = ∑ j : Fin d, ‖gramMatrix μ Ξ (normalizeBasis μ Ω φ) i j‖ := by rfl
    _ ≤ ∑ _j : Fin d, maxDomainNormSq μ Ξ φ / minDomainNormSq μ Ω φ :=
        Finset.sum_le_sum fun j _ ↦ hentry j
    _ = classicalKappa μ Ω Ξ φ := by
        simp [classicalKappa_def, mul_div_assoc]

end SpectralKappa

/-! ### 4. Inner-Domain Extrapolation Condition Ratio $\kappa_r$ -/

section InnerKappa

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω Ξ : Set X)

/-- Inner-domain extrapolation condition ratio $\kappa_r = \frac{d \hat{M}_\Xi}{1 - d \hat{M}_\Xi}$
associated with dimension `d` and maximum $\Xi$-squared norm `M`. -/
def innerKappa (d : ℕ) (M : ℝ) : ℝ :=
  (d : ℝ) * M / (1 - (d : ℝ) * M)

/-- Definitional expansion of `Papers.arxiv_2603_09937.innerKappa`. -/
theorem innerKappa_def (d : ℕ) (M : ℝ) :
    innerKappa d M = (d : ℝ) * M / (1 - (d : ℝ) * M) := by rfl

/-- Unconditional division-free inner-domain squared inequality: if `φ` is orthonormal on
$A = \Omega \cup \Xi$, then
$(1 - d \hat{M}_\Xi) E_\Xi(f, g) \le d \hat{M}_\Xi E_\Omega(f, g)$ for all
$f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$. -/
theorem one_sub_mul_domainSqError_le_of_isDomainOrthonormal_union {d : ℕ} [NeZero d]
    {φ : Fin d → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict (Ω ∪ Ξ)))
    (horth : IsDomainOrthonormal μ (Ω ∪ Ξ) φ)
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    (1 - (d : ℝ) * maxDomainNormSq μ Ξ φ) * domainSqError μ Ξ f g ≤
      (d : ℝ) * maxDomainNormSq μ Ξ φ * domainSqError μ Ω f g := by
  have hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ) :=
    fun k ↦ (hφ k).mono_measure (Measure.restrict_mono subset_union_right le_rfl)
  have hposA : ∀ k, domainNorm μ (Ω ∪ Ξ) (φ k) ≠ 0 := by
    intro k
    rw [horth.domainNorm_eq_one k]
    exact one_ne_zero
  have hboundA := domainSqError_le_sum_div_mul_of_isDomainOrthogonal μ (Ω ∪ Ξ) Ξ hφ hφΞ
    horth.isDomainOrthogonal hposA hf hg
  have hsumA : ∑ k : Fin d, domainSqNorm μ Ξ (φ k) / domainSqNorm μ (Ω ∪ Ξ) (φ k) ≤
      (d : ℝ) * maxDomainNormSq μ Ξ φ := by
    calc ∑ k : Fin d, domainSqNorm μ Ξ (φ k) / domainSqNorm μ (Ω ∪ Ξ) (φ k)
        = ∑ k : Fin d, domainSqNorm μ Ξ (φ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [horth.domainSqNorm_eq_one k, div_one]
      _ ≤ ∑ _k : Fin d, maxDomainNormSq μ Ξ φ :=
          Finset.sum_le_sum fun k _ ↦ domainSqNorm_le_maxDomainNormSq μ Ξ φ k
      _ = (d : ℝ) * maxDomainNormSq μ Ξ φ := by simp
  have hfgA : MemLp (f - g) 2 (μ.restrict (Ω ∪ Ξ)) :=
    memLp_of_mem_span_range μ (Ω ∪ Ξ) hφ (Submodule.sub_mem _ hf hg)
  have hunion := domainSqError_union_le μ hfgA
  have hM_nn : 0 ≤ (d : ℝ) * maxDomainNormSq μ Ξ φ :=
    mul_nonneg (Nat.cast_nonneg d) (maxDomainNormSq_nonneg μ Ξ φ)
  have hstep : domainSqError μ Ξ f g ≤
      (d : ℝ) * maxDomainNormSq μ Ξ φ * (domainSqError μ Ω f g + domainSqError μ Ξ f g) :=
    calc domainSqError μ Ξ f g
        ≤ (d : ℝ) * maxDomainNormSq μ Ξ φ * domainSqError μ (Ω ∪ Ξ) f g :=
          hboundA.trans (mul_le_mul_of_nonneg_right hsumA (domainSqError_nonneg μ (Ω ∪ Ξ) f g))
      _ ≤ (d : ℝ) * maxDomainNormSq μ Ξ φ * (domainSqError μ Ω f g + domainSqError μ Ξ f g) :=
          mul_le_mul_of_nonneg_left hunion hM_nn
  linarith

/-- Sharp inner-domain root extrapolation bound: if `φ` is orthonormal on $A = \Omega \cup \Xi$ and
satisfies the strict bound $\hat{M}_\Xi < 1 / d$, then for all
$f, g \in \mathrm{span}\{\phi_k\}_{k=1}^d$,
$\mathcal{E}_\Xi(f, g) \le \sqrt{\kappa_r}\,\mathcal{E}_\Omega(f, g)$. -/
theorem domainRootError_le_sqrt_innerKappa_mul {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict (Ω ∪ Ξ)))
    (horth : IsDomainOrthonormal μ (Ω ∪ Ξ) φ)
    (hM : maxDomainNormSq μ Ξ φ < 1 / (d : ℝ))
    {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (hg : g ∈ Submodule.span ℝ (Set.range φ)) :
    domainRootError μ Ξ f g ≤
      Real.sqrt (innerKappa d (maxDomainNormSq μ Ξ φ)) * domainRootError μ Ω f g := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h1_pos : 0 < 1 - (d : ℝ) * maxDomainNormSq μ Ξ φ := by
    have hmul : (d : ℝ) * maxDomainNormSq μ Ξ φ < 1 := by
      have := mul_lt_mul_of_pos_left hM hd_pos
      simpa [mul_one_div_cancel hd_pos.ne'] using this
    linarith
  have hkappa_nn : 0 ≤ innerKappa d (maxDomainNormSq μ Ξ φ) := by
    rw [innerKappa_def]
    exact div_nonneg (mul_nonneg hd_pos.le (maxDomainNormSq_nonneg μ Ξ φ)) h1_pos.le
  have hlin := one_sub_mul_domainSqError_le_of_isDomainOrthonormal_union μ Ω Ξ hφ horth hf hg
  have hsq : domainSqError μ Ξ f g ≤
      innerKappa d (maxDomainNormSq μ Ξ φ) * domainSqError μ Ω f g := by
    rw [innerKappa_def, div_mul_eq_mul_div, le_div_iff₀ h1_pos, mul_comm (domainSqError μ Ξ f g)]
    exact hlin
  rw [← sqrt_domainSqError, ← sqrt_domainSqError, ← Real.sqrt_mul hkappa_nn]
  exact Real.sqrt_le_sqrt hsq

end InnerKappa

/-! ### 5. Subset-Basis Anchor Construction and Certified Radii -/

section ConstructingAnchors

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω Ξ : Set X)

/-- Spectral certified anchor radius
$\delta = \sqrt{\kappa_{\mathrm{spec}}(\tilde{\phi})}\,\tilde{\mathcal{E}}_\Omega$ produced from an
in-domain root-error upper bound `errEst`. -/
def spectralCertifiedRadius {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (errEst : ℝ) : ℝ :=
  Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * errEst

/-- Definitional expansion of `Papers.arxiv_2603_09937.spectralCertifiedRadius`. -/
theorem spectralCertifiedRadius_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (errEst : ℝ) :
    spectralCertifiedRadius μ Ω Ξ φ errEst =
      Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * errEst := by rfl

/-- Inner-domain certified anchor radius $\delta = \sqrt{\kappa_r}\,\tilde{\mathcal{E}}_\Omega$
produced from an in-domain root-error upper bound `errEst`. -/
def innerCertifiedRadius {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (errEst : ℝ) : ℝ :=
  Real.sqrt (innerKappa d (maxDomainNormSq μ Ξ φ)) * errEst

/-- Definitional expansion of `Papers.arxiv_2603_09937.innerCertifiedRadius`. -/
theorem innerCertifiedRadius_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (errEst : ℝ) :
    innerCertifiedRadius μ Ξ φ errEst =
      Real.sqrt (innerKappa d (maxDomainNormSq μ Ξ φ)) * errEst := by rfl

/-- Soundness of spectral subset-anchor certification: for any basis subset $S \subseteq
\{1, \dots, d\}$, coefficients `c`, subset-basis anchor $a = \sum_{j \in S} c_j \phi_j$, and
empirical in-domain error bound `domainRootError μ Ω f a ≤ errEst`, the anchor belongs to
$\mathrm{span}\{\phi_k\}_{k=1}^d$ and satisfies
$\mathcal{E}_\Xi(f, a) \le \sqrt{\kappa_{\mathrm{spec}}(\tilde{\phi})}\,\tilde{\mathcal{E}}_\Omega$.
-/
theorem domainRootError_le_spectralCertifiedRadius {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (S : Finset (Fin d)) (c : Fin d → ℝ) {errEst : ℝ}
    (hest : domainRootError μ Ω f (∑ j ∈ S, c j • φ j) ≤ errEst) :
    (∑ j ∈ S, c j • φ j) ∈ Submodule.span ℝ (Set.range φ) ∧
      domainRootError μ Ξ f (∑ j ∈ S, c j • φ j) ≤
        spectralCertifiedRadius μ Ω Ξ φ errEst := by
  have ha_mem : (∑ j ∈ S, c j • φ j) ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨ha_mem, ?_⟩
  have hspan := (span_range_normalizeBasis_eq μ Ω hpos).symm
  have hf' : f ∈ Submodule.span ℝ (Set.range (normalizeBasis μ Ω φ)) := hspan ▸ hf
  have ha' : (∑ j ∈ S, c j • φ j) ∈ Submodule.span ℝ (Set.range (normalizeBasis μ Ω φ)) :=
    hspan ▸ ha_mem
  have hspec := domainRootError_le_sqrt_spectralKappa_mul μ Ω Ξ
    (memLp_normalizeBasis μ Ω hφΩ) (memLp_normalizeBasis μ Ω hφΞ)
    (isDomainOrthonormal_normalizeBasis μ Ω horth hpos) hf' ha'
  rw [spectralCertifiedRadius_def]
  exact hspec.trans (mul_le_mul_of_nonneg_left hest (Real.sqrt_nonneg _))

/-- Soundness of inner-domain subset-anchor certification: when `φ` is orthonormal on
$A = \Omega \cup \Xi$ with $\hat{M}_\Xi < 1 / d$, any subset-basis anchor
$a = \sum_{j \in S} c_j \phi_j$ satisfying `domainRootError μ Ω f a ≤ errEst` belongs to
$\mathrm{span}\{\phi_k\}_{k=1}^d$ and satisfies
$\mathcal{E}_\Xi(f, a) \le \sqrt{\kappa_r}\,\tilde{\mathcal{E}}_\Omega$. -/
theorem domainRootError_le_innerCertifiedRadius {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφ : ∀ k, MemLp (φ k) 2 (μ.restrict (Ω ∪ Ξ)))
    (horth : IsDomainOrthonormal μ (Ω ∪ Ξ) φ)
    (hM : maxDomainNormSq μ Ξ φ < 1 / (d : ℝ))
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    (S : Finset (Fin d)) (c : Fin d → ℝ) {errEst : ℝ}
    (hest : domainRootError μ Ω f (∑ j ∈ S, c j • φ j) ≤ errEst) :
    (∑ j ∈ S, c j • φ j) ∈ Submodule.span ℝ (Set.range φ) ∧
      domainRootError μ Ξ f (∑ j ∈ S, c j • φ j) ≤
        innerCertifiedRadius μ Ξ φ errEst := by
  have ha_mem : (∑ j ∈ S, c j • φ j) ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨ha_mem, ?_⟩
  have hinner := domainRootError_le_sqrt_innerKappa_mul μ Ω Ξ hφ horth hM hf ha_mem
  rw [innerCertifiedRadius_def]
  exact hinner.trans (mul_le_mul_of_nonneg_left hest (Real.sqrt_nonneg _))

end ConstructingAnchors

/-! ### 6. Asymptotic Singleton Limit under Exact Certification -/

section IdealFeasibleSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω Ξ : Set X)

/-- Exact-certification single-anchor feasible set in
$\mathcal{F} = \mathrm{span}\{\phi_k\}_{k=1}^d$ for target `f` and anchor `a`, with spectral radius
$\delta(a) = \sqrt{\kappa_{\mathrm{spec}}(\tilde{\phi})}\,\mathcal{E}_\Omega(f, a)$. -/
def idealAnchorFeasibleSet {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (f a : X → ℝ) : Set (X → ℝ) :=
  {h ∈ Submodule.span ℝ (Set.range φ) |
    domainRootError μ Ξ h a ≤
      Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f a}

/-- Definitional expansion of `Papers.arxiv_2603_09937.idealAnchorFeasibleSet`. -/
theorem idealAnchorFeasibleSet_def {d : ℕ} [NeZero d] (φ : Fin d → X → ℝ) (f a : X → ℝ) :
    idealAnchorFeasibleSet μ Ω Ξ φ f a =
      {h ∈ Submodule.span ℝ (Set.range φ) |
        domainRootError μ Ξ h a ≤
          Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f a} := by rfl

/-- Membership criterion for `Papers.arxiv_2603_09937.idealAnchorFeasibleSet`. -/
@[simp, grind =]
theorem mem_idealAnchorFeasibleSet_iff {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    {f a h : X → ℝ} :
    h ∈ idealAnchorFeasibleSet μ Ω Ξ φ f a ↔
      h ∈ Submodule.span ℝ (Set.range φ) ∧
        domainRootError μ Ξ h a ≤
          Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f a :=
  Iff.rfl

/-- Exact-certification minimal feasible set $\mathcal{S} = \bigcap_i \mathcal{S}_i$ over an
indexed family of anchors `a : ι → X → ℝ`. -/
def idealFeasibleSet {d : ℕ} [NeZero d] {ι : Type*} (φ : Fin d → X → ℝ) (f : X → ℝ)
    (a : ι → X → ℝ) : Set (X → ℝ) :=
  {h ∈ Submodule.span ℝ (Set.range φ) |
    ∀ i, domainRootError μ Ξ h (a i) ≤
      Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i)}

/-- Definitional expansion of `Papers.arxiv_2603_09937.idealFeasibleSet`. -/
theorem idealFeasibleSet_def {d : ℕ} [NeZero d] {ι : Type*} (φ : Fin d → X → ℝ) (f : X → ℝ)
    (a : ι → X → ℝ) :
    idealFeasibleSet μ Ω Ξ φ f a =
      {h ∈ Submodule.span ℝ (Set.range φ) |
        ∀ i, domainRootError μ Ξ h (a i) ≤
          Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i)} := by
  rfl

/-- Membership criterion for `Papers.arxiv_2603_09937.idealFeasibleSet`. -/
@[simp, grind =]
theorem mem_idealFeasibleSet_iff {d : ℕ} [NeZero d] {ι : Type*} {φ : Fin d → X → ℝ}
    {f : X → ℝ} {a : ι → X → ℝ} {h : X → ℝ} :
    h ∈ idealFeasibleSet μ Ω Ξ φ f a ↔
      h ∈ Submodule.span ℝ (Set.range φ) ∧
        ∀ i, domainRootError μ Ξ h (a i) ≤
          Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i) :=
  Iff.rfl

/-- Level-$n$ nested feasible intersection
$\mathcal{S}_n = \bigcap_{\mathcal{E}_\Omega(f, a_i) < 1 / n} \mathcal{S}_i$. -/
def idealNestedFeasibleSet {d : ℕ} [NeZero d] {ι : Type*} (φ : Fin d → X → ℝ) (f : X → ℝ)
    (a : ι → X → ℝ) (n : ℕ) : Set (X → ℝ) :=
  {h ∈ Submodule.span ℝ (Set.range φ) |
    ∀ i, domainRootError μ Ω f (a i) < 1 / (n : ℝ) →
      domainRootError μ Ξ h (a i) ≤
        Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i)}

/-- Definitional expansion of `Papers.arxiv_2603_09937.idealNestedFeasibleSet`. -/
theorem idealNestedFeasibleSet_def {d : ℕ} [NeZero d] {ι : Type*} (φ : Fin d → X → ℝ)
    (f : X → ℝ) (a : ι → X → ℝ) (n : ℕ) :
    idealNestedFeasibleSet μ Ω Ξ φ f a n =
      {h ∈ Submodule.span ℝ (Set.range φ) |
        ∀ i, domainRootError μ Ω f (a i) < 1 / (n : ℝ) →
          domainRootError μ Ξ h (a i) ≤
            Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) *
              domainRootError μ Ω f (a i)} := by
  rfl

/-- Membership criterion for `Papers.arxiv_2603_09937.idealNestedFeasibleSet`. -/
@[simp, grind =]
theorem mem_idealNestedFeasibleSet_iff {d : ℕ} [NeZero d] {ι : Type*} {φ : Fin d → X → ℝ}
    {f : X → ℝ} {a : ι → X → ℝ} {n : ℕ} {h : X → ℝ} :
    h ∈ idealNestedFeasibleSet μ Ω Ξ φ f a n ↔
      h ∈ Submodule.span ℝ (Set.range φ) ∧
        ∀ i, domainRootError μ Ω f (a i) < 1 / (n : ℝ) →
          domainRootError μ Ξ h (a i) ≤
            Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i) :=
  Iff.rfl

/-- Target containment $f \in \mathcal{S}$ under exact spectral certification. -/
theorem target_mem_idealFeasibleSet {d : ℕ} [NeZero d] {ι : Type*} {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    {a : ι → X → ℝ} (ha : ∀ i, a i ∈ Submodule.span ℝ (Set.range φ)) :
    f ∈ idealFeasibleSet μ Ω Ξ φ f a := by
  refine (mem_idealFeasibleSet_iff μ Ω Ξ).mpr ⟨hf, fun i ↦ ?_⟩
  have hspan := (span_range_normalizeBasis_eq μ Ω hpos).symm
  have hf' : f ∈ Submodule.span ℝ (Set.range (normalizeBasis μ Ω φ)) := hspan ▸ hf
  have ha' : a i ∈ Submodule.span ℝ (Set.range (normalizeBasis μ Ω φ)) := hspan ▸ ha i
  exact domainRootError_le_sqrt_spectralKappa_mul μ Ω Ξ
    (memLp_normalizeBasis μ Ω hφΩ) (memLp_normalizeBasis μ Ω hφΞ)
    (isDomainOrthonormal_normalizeBasis μ Ω horth hpos) hf' ha'

/-- Shrinking $\Xi$-diameter of the nested sets $\mathcal{S}_n$: if there exists an anchor
$a_i$ with $\mathcal{E}_\Omega(f, a_i) < 1 / n$, then every $h \in \mathcal{S}_n$ satisfies
$\mathcal{E}_\Xi(f, h) \le 2\sqrt{\kappa_{\mathrm{spec}}} / n$ and every pair
$h_1, h_2 \in \mathcal{S}_n$ satisfies
$\mathcal{E}_\Xi(h_1, h_2) \le 4\sqrt{\kappa_{\mathrm{spec}}} / n$. -/
theorem domainRootError_le_of_mem_idealNestedFeasibleSet {d : ℕ} [NeZero d] {ι : Type*}
    {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    {a : ι → X → ℝ} (ha : ∀ i, a i ∈ Submodule.span ℝ (Set.range φ))
    {n : ℕ} (hdense : ∃ i, domainRootError μ Ω f (a i) < 1 / (n : ℝ)) :
    (∀ h ∈ idealNestedFeasibleSet μ Ω Ξ φ f a n,
        domainRootError μ Ξ f h ≤
          2 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ)) ∧
      (∀ h₁ ∈ idealNestedFeasibleSet μ Ω Ξ φ f a n,
        ∀ h₂ ∈ idealNestedFeasibleSet μ Ω Ξ φ f a n,
          domainRootError μ Ξ h₁ h₂ ≤
            4 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := hdense
  have hfS : f ∈ idealFeasibleSet μ Ω Ξ φ f a :=
    target_mem_idealFeasibleSet μ Ω Ξ hφΩ hφΞ horth hpos hf ha
  have hf_i₀ : domainRootError μ Ξ f (a i₀) ≤
      Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i₀) :=
    ((mem_idealFeasibleSet_iff μ Ω Ξ).mp hfS).2 i₀
  have hsingle : ∀ h ∈ idealNestedFeasibleSet μ Ω Ξ φ f a n,
      domainRootError μ Ξ f h ≤
        2 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ) := by
    intro h hh
    obtain ⟨hh_mem, hh_bound⟩ := (mem_idealNestedFeasibleSet_iff μ Ω Ξ).mp hh
    have hh_i₀ : domainRootError μ Ξ (a i₀) h ≤
        Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * domainRootError μ Ω f (a i₀) := by
      rw [domainRootError_comm]
      exact hh_bound i₀ hi₀
    have htri := domainRootError_triangle μ Ξ
      (memLp_of_mem_span_range μ Ξ hφΞ hf)
      (memLp_of_mem_span_range μ Ξ hφΞ (ha i₀))
      (memLp_of_mem_span_range μ Ξ hφΞ hh_mem)
    have hmul : Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) *
          domainRootError μ Ω f (a i₀) ≤
        Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hi₀.le (Real.sqrt_nonneg _)
    calc domainRootError μ Ξ f h
        ≤ domainRootError μ Ξ f (a i₀) + domainRootError μ Ξ (a i₀) h := htri
      _ ≤ 2 * (Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) * (1 / (n : ℝ))) := by
          linarith
      _ = 2 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ) := by ring
  refine ⟨hsingle, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  have htri := domainRootError_triangle μ Ξ
    (memLp_of_mem_span_range μ Ξ hφΞ ((mem_idealNestedFeasibleSet_iff μ Ω Ξ).mp hh₁).1)
    (memLp_of_mem_span_range μ Ξ hφΞ hf)
    (memLp_of_mem_span_range μ Ξ hφΞ ((mem_idealNestedFeasibleSet_iff μ Ω Ξ).mp hh₂).1)
  rw [domainRootError_comm μ Ξ h₁ f] at htri
  have h1 := hsingle h₁ hh₁
  have h2 := hsingle h₂ hh₂
  calc domainRootError μ Ξ h₁ h₂
      ≤ domainRootError μ Ξ f h₁ + domainRootError μ Ξ f h₂ := htri
    _ ≤ 2 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ) +
          2 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ) :=
        add_le_add h1 h2
    _ = 4 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ)) / (n : ℝ) := by ring

/-- If an anchor family `a` in $\mathcal{F}$ approaches `f` arbitrarily closely in
`domainRootError μ Ω`, then every $h \in \mathcal{S}$ has zero extrapolation root error
$\mathcal{E}_\Xi(f, h) = 0$. -/
theorem domainRootError_eq_zero_of_mem_idealFeasibleSet {d : ℕ} [NeZero d] {ι : Type*}
    {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    {a : ι → X → ℝ} (ha : ∀ i, a i ∈ Submodule.span ℝ (Set.range φ))
    (hdense : ∀ ε > 0, ∃ i, domainRootError μ Ω f (a i) < ε)
    {h : X → ℝ} (hh : h ∈ idealFeasibleSet μ Ω Ξ φ f a) :
    domainRootError μ Ξ f h = 0 := by
  refine le_antisymm ?_ (domainRootError_nonneg μ Ξ f h)
  by_contra hlt
  push Not at hlt
  set C := 2 * Real.sqrt (spectralKappa μ Ξ (normalizeBasis μ Ω φ))
  obtain ⟨n, hn⟩ := exists_nat_gt (C / domainRootError μ Ξ f h)
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  obtain ⟨hsingle, -⟩ := domainRootError_le_of_mem_idealNestedFeasibleSet μ Ω Ξ hφΩ hφΞ
    horth hpos hf ha (hdense (1 / ((n + 1 : ℕ) : ℝ)) (one_div_pos.mpr hn_pos))
  obtain ⟨hh_mem, hh_bound⟩ := (mem_idealFeasibleSet_iff μ Ω Ξ).mp hh
  have hh_nested : h ∈ idealNestedFeasibleSet μ Ω Ξ φ f a (n + 1) :=
    (mem_idealNestedFeasibleSet_iff μ Ω Ξ).mpr ⟨hh_mem, fun i _ ↦ hh_bound i⟩
  have hbound := hsingle h hh_nested
  have hC_lt : C / ((n + 1 : ℕ) : ℝ) < domainRootError μ Ξ f h := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : C < domainRootError μ Ξ f h * (n : ℝ) := by
      have := (div_lt_iff₀ hlt).mp hn
      linarith
    have h2 : domainRootError μ Ξ f h * (n : ℝ) <
        domainRootError μ Ξ f h * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact h1.trans h2
  linarith

/-- Singleton collapse $\mathcal{S} = \{f\}$ for any anchor family `a` in $\mathcal{F}$ approaching
`f` arbitrarily closely in $\mathcal{E}_\Omega$, whenever $\|\cdot\|_\Xi$ is definite on
$\mathcal{F}$. -/
theorem idealFeasibleSet_eq_singleton {d : ℕ} [NeZero d] {ι : Type*} {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    (hdef : ∀ u ∈ Submodule.span ℝ (Set.range φ), domainNorm μ Ξ u = 0 → u = 0)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ))
    {a : ι → X → ℝ} (ha : ∀ i, a i ∈ Submodule.span ℝ (Set.range φ))
    (hdense : ∀ ε > 0, ∃ i, domainRootError μ Ω f (a i) < ε) :
    idealFeasibleSet μ Ω Ξ φ f a = {f} := by
  ext h
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hh
    have hzero := domainRootError_eq_zero_of_mem_idealFeasibleSet μ Ω Ξ hφΩ hφΞ horth hpos
      hf ha hdense hh
    rw [domainRootError_def] at hzero
    have hsub : f - h = 0 :=
      hdef (f - h) (Submodule.sub_mem _ hf ((mem_idealFeasibleSet_iff μ Ω Ξ).mp hh).1) hzero
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    exact target_mem_idealFeasibleSet μ Ω Ξ hφΩ hφΞ horth hpos hf ha

/-- Singleton collapse $\mathcal{S} = \{f\}$ when exact spectral tolerances are certified across all
anchor functions $a \in \mathcal{F} = \mathrm{span}\{\phi_k\}_{k=1}^d$. -/
theorem idealAllAnchorsFeasibleSet_eq_singleton {d : ℕ} [NeZero d] {φ : Fin d → X → ℝ}
    (hφΩ : ∀ k, MemLp (φ k) 2 (μ.restrict Ω))
    (hφΞ : ∀ k, MemLp (φ k) 2 (μ.restrict Ξ))
    (horth : IsDomainOrthogonal μ Ω φ)
    (hpos : ∀ k, domainNorm μ Ω (φ k) ≠ 0)
    (hdef : ∀ u ∈ Submodule.span ℝ (Set.range φ), domainNorm μ Ξ u = 0 → u = 0)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range φ)) :
    idealFeasibleSet μ Ω Ξ φ f
        (fun a : Submodule.span ℝ (Set.range φ) ↦ (a : X → ℝ)) = {f} :=
  idealFeasibleSet_eq_singleton μ Ω Ξ hφΩ hφΞ horth hpos hdef hf (fun a ↦ a.2)
    fun ε hε ↦ ⟨⟨f, hf⟩, by simpa using hε⟩

end IdealFeasibleSpace

end Papers.arxiv_2603_09937
