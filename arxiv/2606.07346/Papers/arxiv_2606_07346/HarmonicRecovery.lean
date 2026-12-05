module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennon Stewart, "Geometric Factorization of
   Sufficient Harmonic Representations", arXiv:2606.07346, https://arxiv.org/abs/2606.07346v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07346.HarmonicDefs
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Int.Interval

/-!
# Harmonic Recovery on Compact Groups

This module proves Peter–Weyl harmonic recovery in `L²(G, haarProb G)` for compact topological
groups `G`, following Kennon Stewart, *Geometric Factorization of Sufficient Harmonic
Representations* (`arXiv:2606.07346`), using canonical `TauCeti` and `Mathlib` compact-group
carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_07346.irrepMatrixCoeffLpSet`: the set of `L²` matrix coefficients of all
  finite-dimensional irreducible unitary continuous representations of `G`.
* `Papers.arxiv_2606_07346.circleIrrepClass`, `Papers.arxiv_2606_07346.circleBand`:
  explicit frequency-indexed unitary dual classes and finite bands `[-N, N]` on the circle `S¹`.

## Main statements

* `Papers.arxiv_2606_07346.dense_span_irrepMatrixCoeffLp`,
  `Papers.arxiv_2606_07346.dense_span_irrepMatrix_entries`: the algebraic span of irreducible
  unitary matrix coefficients is dense in `L²(G)`.
* `Papers.arxiv_2606_07346.hasSum_peterWeylProjLp_blocks`,
  `Papers.arxiv_2606_07346.norm_peterWeylProjLp_sq`,
  `Papers.arxiv_2606_07346.norm_sub_peterWeylProjLp_sq`: unconditional block summation and
  exact finite-band Parseval identities.
* `Papers.arxiv_2606_07346.tendsto_peterWeylProjLp`,
  `Papers.arxiv_2606_07346.harmonic_recovery`,
  `Papers.arxiv_2606_07346.tendsto_norm_sub_peterWeylProjLp_of_monotone`: `L²` convergence of
  finite-band Peter–Weyl projections along any exhausting sequence of finite subsets of the
  unitary dual.
* `Papers.arxiv_2606_07346.circle_harmonic_recovery`: concrete instantiation on the circle
  `Multiplicative (AddCircle (1 : ℝ))`.
-/

public section

open MeasureTheory ContinuousMap
open scoped InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2606_07346

/-! ### Density of irreducible unitary matrix coefficients in `L²(G)` -/

section MatrixCoeffDensity

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The set of `L²` matrix coefficients of all finite-dimensional irreducible unitary continuous
representations of `G` (realized on standard Euclidean models). -/
def irrepMatrixCoeffLpSet : Set (Lp ℂ 2 (TauCeti.haarProb G)) :=
  {f | ∃ (m : TauCeti.IrrepModel ℂ G) (v w : EuclideanSpace ℂ (Fin m.dim)),
    f = ContRepresentation.matrixCoeffLp m.rep m.continuous_rep v w}

/-- Definitional expansion of `irrepMatrixCoeffLpSet`. -/
theorem irrepMatrixCoeffLpSet_def :
    irrepMatrixCoeffLpSet G =
      {f | ∃ (m : TauCeti.IrrepModel ℂ G) (v w : EuclideanSpace ℂ (Fin m.dim)),
        f = ContRepresentation.matrixCoeffLp m.rep m.continuous_rep v w} := by rfl

variable {G}

/-- Membership characterization for `irrepMatrixCoeffLpSet G`. -/
@[simp]
theorem mem_irrepMatrixCoeffLpSet {f : Lp ℂ 2 (TauCeti.haarProb G)} :
    f ∈ irrepMatrixCoeffLpSet G ↔
      ∃ (m : TauCeti.IrrepModel ℂ G) (v w : EuclideanSpace ℂ (Fin m.dim)),
        f = ContRepresentation.matrixCoeffLp m.rep m.continuous_rep v w := Iff.rfl

/-- Every `L²` matrix coefficient of an arbitrary finite-dimensional irreducible unitary
continuous representation of `G` belongs to `irrepMatrixCoeffLpSet G`. -/
theorem matrixCoeffLp_mem_irrepMatrixCoeffLpSet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : ContRepresentation ℂ G V}
    (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π)
    (hirr : π.toRepresentation.IsIrreducible) (v w : V) :
    ContRepresentation.matrixCoeffLp π hπ v w ∈ irrepMatrixCoeffLpSet G := by
  set e := (stdOrthonormalBasis ℂ V).repr
  obtain ⟨μ, e', hμ⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq _
    (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π)
    (ContinuousLinearEquiv.continuous_congr _ hπ) (hu.congr e)
    (ContinuousLinearEquiv.isIrreducible_congr _ hirr)
  refine mem_irrepMatrixCoeffLpSet.mpr ⟨μ.model, e' (e v), e' (e w), ?_⟩
  rw [ContRepresentation.matrixCoeffLp_def, ContRepresentation.matrixCoeffLp_def]
  congr 1
  ext g
  have hg : μ.model.rep g = ContinuousLinearEquiv.congr e'.toContinuousLinearEquiv
      (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π) g := by rw [hμ]
  rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, hg]
  simp

/-- Every `L²` matrix coefficient of an arbitrary finite-dimensional irreducible unitary
continuous representation lies in the complex linear span of `irrepMatrixCoeffLpSet G`. -/
theorem matrixCoeffLp_mem_span_irrepMatrixCoeffLpSet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : ContRepresentation ℂ G V}
    (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π)
    (hirr : π.toRepresentation.IsIrreducible) (v w : V) :
    ContRepresentation.matrixCoeffLp π hπ v w ∈ Submodule.span ℂ (irrepMatrixCoeffLpSet G) :=
  Submodule.subset_span (matrixCoeffLp_mem_irrepMatrixCoeffLpSet hπ hu hirr v w)

private theorem peterWeylFamily_conj_eq_smul_entry (μ : TauCeti.IrrepClass ℂ G)
    (a b : Fin μ.model.dim) :
    TauCeti.peterWeylFamily (fun ν : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel ν.model) ⟨μ, a, b⟩ =
      (Real.sqrt μ.model.dim : ℂ) •
        ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ
          ⟨fun g ↦ irrepMatrix μ g b a, continuous_irrepMatrix_entry μ b a⟩ := by
  rw [TauCeti.peterWeylFamily_apply, ContRepresentation.matrixCoeffLp_def]
  congr 2
  ext g
  exact matrixCoeff_conjIrrepModel_basis μ g a b

private theorem dense_span_peterWeylFamily_conj :
    Dense (Submodule.span ℂ
      (Set.range (TauCeti.peterWeylFamily
        (fun ν : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel ν.model))) :
      Set (Lp ℂ 2 (TauCeti.haarProb G))) := by
  intro p
  have hsum := TauCeti.hasSum_peterWeyl_expansion isIrrepSkeleton_conjIrrepModel p
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun S ↦ ?_)
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The algebraic span of the unitary matrix entries `g ↦ irrepMatrix μ g a b` is dense in
`L²(G, haarProb G)`. -/
theorem dense_span_irrepMatrix_entries :
    Dense (Submodule.span ℂ
      {f : Lp ℂ 2 (TauCeti.haarProb G) |
        ∃ (μ : TauCeti.IrrepClass ℂ G) (a b : Fin μ.model.dim),
          f = ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ
            ⟨fun g ↦ irrepMatrix μ g a b, continuous_irrepMatrix_entry μ a b⟩} :
      Set (Lp ℂ 2 (TauCeti.haarProb G))) := by
  refine dense_span_peterWeylFamily_conj.mono
    (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨μ, a, b⟩, rfl⟩
  rw [peterWeylFamily_conj_eq_smul_entry]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, b, a, rfl⟩)

/-- The algebraic span of the matrix coefficients of all irreducible unitary representations of
`G` is dense in `L²(G, haarProb G)`. -/
theorem dense_span_irrepMatrixCoeffLp :
    Dense (Submodule.span ℂ (irrepMatrixCoeffLpSet G) : Set (Lp ℂ 2 (TauCeti.haarProb G))) := by
  refine dense_span_irrepMatrix_entries.mono
    (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
  rintro _ ⟨μ, a, b, rfl⟩
  refine mem_irrepMatrixCoeffLpSet.mpr
    ⟨conjIrrepModel μ.model, (conjIrrepModel μ.model).basis b,
      (conjIrrepModel μ.model).basis a, ?_⟩
  rw [ContRepresentation.matrixCoeffLp_def]
  congr 1
  ext g
  exact (matrixCoeff_conjIrrepModel_basis μ g b a).symm

end MatrixCoeffDensity

/-! ### Finite-band Parseval identities and `L²` convergence -/

section PeterWeylRecovery

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The finite-band Peter–Weyl projection decomposes as the sum of its single-block projections. -/
theorem peterWeylProjLp_eq_sum_singleton (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    peterWeylProjLp S p = ∑ μ ∈ S, peterWeylProjLp {μ} p := by
  rw [peterWeylProjLp_eq_sum_peterWeylFamily]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [peterWeylProjLp_eq_sum_peterWeylFamily, Finset.sum_singleton]

/-- Every `p ∈ L²(G, haarProb G)` is the unconditional sum of its single-representation
Peter–Weyl projection blocks `peterWeylProjLp {μ} p`. -/
theorem hasSum_peterWeylProjLp_blocks (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    HasSum (fun μ : TauCeti.IrrepClass ℂ G ↦ peterWeylProjLp {μ} p) p := by
  classical
  let models : TauCeti.IrrepClass ℂ G → TauCeti.IrrepModel ℂ G :=
    fun ν ↦ conjIrrepModel ν.model
  have hsum := TauCeti.hasSum_peterWeyl_expansion isIrrepSkeleton_conjIrrepModel p
  let φ : Finset (TauCeti.IrrepClass ℂ G) →
      Finset (Σ μ : TauCeti.IrrepClass ℂ G, Fin (models μ).dim × Fin (models μ).dim) :=
    fun S ↦ S.sigma fun _ ↦ Finset.univ
  have hφ : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    refine ⟨T.image Sigma.fst, fun S hS x hx ↦ ?_⟩
    exact Finset.mem_sigma.mpr ⟨hS (Finset.mem_image_of_mem Sigma.fst hx), Finset.mem_univ _⟩
  refine (hsum.comp hφ).congr fun S ↦ ?_
  change ∑ x ∈ S.sigma (fun _ ↦ Finset.univ),
      TauCeti.peterWeylCoeff models p x • TauCeti.peterWeylFamily models x =
    ∑ μ ∈ S, peterWeylProjLp {μ} p
  rw [Finset.sum_sigma, ← peterWeylProjLp_eq_sum_peterWeylFamily, peterWeylProjLp_eq_sum_singleton]

/-- The finite-band projection `peterWeylProjLp S p` is orthogonal to the residual
`p - peterWeylProjLp S p` in `L²(G, haarProb G)`. -/
theorem inner_peterWeylProjLp_sub_eq_zero (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    ⟪peterWeylProjLp S p, p - peterWeylProjLp S p⟫_ℂ = 0 := by
  classical
  let models : TauCeti.IrrepClass ℂ G → TauCeti.IrrepModel ℂ G :=
    fun ν ↦ conjIrrepModel ν.model
  let T : Finset (Σ μ : TauCeti.IrrepClass ℂ G, Fin (models μ).dim × Fin (models μ).dim) :=
    S.sigma fun _ ↦ Finset.univ
  have hproj : peterWeylProjLp S p =
      ∑ x ∈ T, ⟪TauCeti.peterWeylFamily models x, p⟫_ℂ • TauCeti.peterWeylFamily models x := by
    rw [peterWeylProjLp_eq_sum_peterWeylFamily, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [TauCeti.peterWeylCoeff_eq_inner]
  have horth : Orthonormal ℂ (TauCeti.peterWeylFamily models) :=
    isIrrepSkeleton_conjIrrepModel.orthonormal_peterWeylFamily
  have hbasis_orth :
      ∀ x ∈ T, ⟪TauCeti.peterWeylFamily models x, p - peterWeylProjLp S p⟫_ℂ = 0 := by
    intro x hx
    rw [inner_sub_right, hproj, inner_sum]
    have hinner : ∑ y ∈ T,
        ⟪TauCeti.peterWeylFamily models x,
          ⟪TauCeti.peterWeylFamily models y, p⟫_ℂ • TauCeti.peterWeylFamily models y⟫_ℂ =
        ⟪TauCeti.peterWeylFamily models x, p⟫_ℂ := by
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    rw [hinner, sub_self]
  rw [congrArg (⟪·, p - peterWeylProjLp S p⟫_ℂ) hproj, sum_inner]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [inner_smul_left, hbasis_orth x hx, mul_zero]

/-- Exact finite-band Parseval identity expressing `‖peterWeylProjLp S p‖²` in terms of the
generalized Fourier coefficients `fourierCoeff p μ`. -/
theorem norm_peterWeylProjLp_sq (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    ‖peterWeylProjLp S p‖ ^ 2 =
      ∑ μ ∈ S, (μ.model.dim : ℝ) *
        ∑ a : Fin μ.model.dim, ∑ b : Fin μ.model.dim, ‖fourierCoeff p μ a b‖ ^ 2 := by
  classical
  let models : TauCeti.IrrepClass ℂ G → TauCeti.IrrepModel ℂ G :=
    fun ν ↦ conjIrrepModel ν.model
  let T : Finset (Σ μ : TauCeti.IrrepClass ℂ G, Fin (models μ).dim × Fin (models μ).dim) :=
    S.sigma fun _ ↦ Finset.univ
  have horth : Orthonormal ℂ (TauCeti.peterWeylFamily models) :=
    isIrrepSkeleton_conjIrrepModel.orthonormal_peterWeylFamily
  have hproj : peterWeylProjLp S p =
      ∑ x ∈ T, TauCeti.peterWeylCoeff models p x • TauCeti.peterWeylFamily models x := by
    rw [peterWeylProjLp_eq_sum_peterWeylFamily, Finset.sum_sigma]
  have hsqC : ⟪peterWeylProjLp S p, peterWeylProjLp S p⟫_ℂ =
      ∑ x ∈ T, ((‖TauCeti.peterWeylCoeff models p x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hproj, sum_inner]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [inner_smul_left, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    rw [RCLike.conj_mul]
    norm_cast
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hsqC
  have hsq : ‖peterWeylProjLp S p‖ ^ 2 =
      ∑ x ∈ T, ‖TauCeti.peterWeylCoeff models p x‖ ^ 2 := by
    simpa [← Complex.ofReal_pow, Complex.re_sum] using congrArg Complex.re hsqC
  rw [hsq, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← fourierCoeff_eq_peterWeylCoeff p μ a b, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Exact finite-band `L²` approximation error identity
`‖p - peterWeylProjLp S p‖² = ‖p‖² - ‖peterWeylProjLp S p‖²`. -/
theorem norm_sub_peterWeylProjLp_sq (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    ‖p - peterWeylProjLp S p‖ ^ 2 = ‖p‖ ^ 2 - ‖peterWeylProjLp S p‖ ^ 2 := by
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (peterWeylProjLp S p) (p - peterWeylProjLp S p) (inner_peterWeylProjLp_sub_eq_zero S p)
  rw [add_sub_cancel] at hpyth
  nlinarith

/-- The finite-band Peter–Weyl projection is a contraction on `L²(G, haarProb G)`. -/
theorem norm_peterWeylProjLp_le (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    ‖peterWeylProjLp S p‖ ≤ ‖p‖ := by
  have hsq : ‖peterWeylProjLp S p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have herr := norm_sub_peterWeylProjLp_sq S p
    nlinarith [sq_nonneg ‖p - peterWeylProjLp S p‖]
  nlinarith [norm_nonneg (peterWeylProjLp S p), norm_nonneg p]

/-- Finite-band Peter–Weyl projections converge in `L²(G, haarProb G)` to `p` along any sequence
of finite subsets exhausting the unitary dual. -/
theorem tendsto_peterWeylProjLp (p : Lp ℂ 2 (TauCeti.haarProb G))
    (Ghat : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (hexh : ∀ μ : TauCeti.IrrepClass ℂ G, ∀ᶠ N in Filter.atTop, μ ∈ Ghat N) :
    Filter.Tendsto (fun N ↦ peterWeylProjLp (Ghat N) p) Filter.atTop (nhds p) := by
  have hGhat : Filter.Tendsto Ghat Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro S
    filter_upwards [S.eventually_all.mpr fun μ _ ↦ hexh μ] with N hN
    exact fun μ hμ ↦ hN μ hμ
  refine ((hasSum_peterWeylProjLp_blocks p).comp hGhat).congr fun N ↦ ?_
  exact (peterWeylProjLp_eq_sum_singleton (Ghat N) p).symm

/-- The `L²` approximation error `‖p - peterWeylProjLp (Ghat N) p‖` converges to `0` along any
exhausting sequence of finite subsets of the unitary dual. -/
theorem tendsto_norm_sub_peterWeylProjLp (p : Lp ℂ 2 (TauCeti.haarProb G))
    (Ghat : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (hexh : ∀ μ : TauCeti.IrrepClass ℂ G, ∀ᶠ N in Filter.atTop, μ ∈ Ghat N) :
    Filter.Tendsto (fun N ↦ ‖p - peterWeylProjLp (Ghat N) p‖) Filter.atTop (nhds 0) := by
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_peterWeylProjLp p Ghat hexh)
  exact h.congr fun N ↦ norm_sub_rev _ _

/-- **Harmonic Recovery**: the algebraic span of irreducible unitary matrix coefficients is dense
in `L²(G, haarProb G)`, and for every `p ∈ L²(G, haarProb G)` and every exhausting sequence of
finite subsets `Ghat N` of the unitary dual, `‖p - peterWeylProjLp (Ghat N) p‖ → 0`. -/
theorem harmonic_recovery :
    Dense (Submodule.span ℂ (irrepMatrixCoeffLpSet G) : Set (Lp ℂ 2 (TauCeti.haarProb G))) ∧
    ∀ (p : Lp ℂ 2 (TauCeti.haarProb G))
      (Ghat : ℕ → Finset (TauCeti.IrrepClass ℂ G)),
      (∀ μ : TauCeti.IrrepClass ℂ G, ∀ᶠ N in Filter.atTop, μ ∈ Ghat N) →
      Filter.Tendsto (fun N ↦ ‖p - peterWeylProjLp (Ghat N) p‖) Filter.atTop (nhds 0) :=
  ⟨dense_span_irrepMatrixCoeffLp, fun p Ghat hexh ↦ tendsto_norm_sub_peterWeylProjLp p Ghat hexh⟩

/-- Monotone-union exhaustion corollary of Harmonic Recovery: if `Ghat` is monotone and its union
covers all of `TauCeti.IrrepClass ℂ G`, then `‖p - peterWeylProjLp (Ghat N) p‖ → 0`. -/
theorem tendsto_norm_sub_peterWeylProjLp_of_monotone (p : Lp ℂ 2 (TauCeti.haarProb G))
    (Ghat : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (hmono : Monotone Ghat)
    (hunion : ⋃ N, (Ghat N : Set (TauCeti.IrrepClass ℂ G)) = Set.univ) :
    Filter.Tendsto (fun N ↦ ‖p - peterWeylProjLp (Ghat N) p‖) Filter.atTop (nhds 0) := by
  refine tendsto_norm_sub_peterWeylProjLp p Ghat fun μ ↦ ?_
  have hmem : μ ∈ ⋃ N, (Ghat N : Set (TauCeti.IrrepClass ℂ G)) := by
    rw [hunion]
    exact Set.mem_univ μ
  obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp hmem
  exact Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ hmono hN hN₀⟩

end PeterWeylRecovery

/-! ### Concrete witness on the circle `S¹ = Multiplicative (AddCircle (1 : ℝ))` -/

section CircleWitness

local instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The irreducible representation class on the unit circle `S¹ = Multiplicative (AddCircle 1)`
corresponding to integer frequency `k : ℤ`. -/
noncomputable def circleIrrepClass (k : ℤ) :
    TauCeti.IrrepClass ℂ (Multiplicative (AddCircle (1 : ℝ))) :=
  ((TauCeti.isIrrepSkeleton_model ℂ (Multiplicative (AddCircle (1 : ℝ)))).exists_congr_eq
    (TauCeti.fourierIrrepModel (1 : ℝ) k).dim
    (TauCeti.fourierIrrepModel (1 : ℝ) k).rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).continuous_rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isUnitary
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isIrreducible).choose

/-- Unitary equivalence transporting `TauCeti.fourierIrrepModel 1 k` onto
`(circleIrrepClass k).model`. -/
theorem exists_congr_circleIrrepClass (k : ℤ) :
    ∃ e : EuclideanSpace ℂ (Fin (TauCeti.fourierIrrepModel (1 : ℝ) k).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (circleIrrepClass k).model.dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv
        (TauCeti.fourierIrrepModel (1 : ℝ) k).rep = (circleIrrepClass k).model.rep :=
  ((TauCeti.isIrrepSkeleton_model ℂ (Multiplicative (AddCircle (1 : ℝ)))).exists_congr_eq
    (TauCeti.fourierIrrepModel (1 : ℝ) k).dim
    (TauCeti.fourierIrrepModel (1 : ℝ) k).rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).continuous_rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isUnitary
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isIrreducible).choose_spec

private noncomputable def contRepresentationEquiv_of_congr_eq {G : Type*} [Group G]
    {m n : ℕ} {π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin m))}
    {ρ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))}
    (e : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (he : ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π = ρ) :
    ContRepresentation.Equiv π ρ :=
  ContRepresentation.Equiv.mk e.toContinuousLinearEquiv fun g ↦
    ContinuousLinearMap.ext fun v ↦ by
      have hg := congrArg (fun σ ↦ σ g (e v)) he
      simpa [ContinuousLinearEquiv.congr_apply] using hg

/-- Distinct integer frequencies yield distinct irreducible classes on the circle. -/
theorem circleIrrepClass_injective : Function.Injective circleIrrepClass := by
  intro j k hjk
  by_contra hne
  obtain ⟨ej, hej⟩ := exists_congr_circleIrrepClass j
  obtain ⟨ek, hek⟩ := exists_congr_circleIrrepClass k
  let φj := contRepresentationEquiv_of_congr_eq ej hej
  let φk := contRepresentationEquiv_of_congr_eq ek hek
  let φjk : ContRepresentation.Equiv (circleIrrepClass j).model.rep
      (circleIrrepClass k).model.rep := hjk ▸ ContRepresentation.Equiv.refl _
  exact ((TauCeti.isIrrepSkeleton_fourierIrrepModel (1 : ℝ)).pairwise_isEmpty_equiv hne).false
    ((φj.trans φjk).trans φk.symm)

/-- Every irreducible unitary representation class on the circle is `circleIrrepClass k` for some
integer frequency `k : ℤ`. -/
theorem circleIrrepClass_surjective : Function.Surjective circleIrrepClass := by
  intro μ
  obtain ⟨k, e₁, he₁⟩ := (TauCeti.isIrrepSkeleton_fourierIrrepModel (1 : ℝ)).exists_congr_eq
    μ.model.dim μ.model.rep μ.model.continuous_rep μ.model.isUnitary μ.model.isIrreducible
  obtain ⟨e₂, he₂⟩ := exists_congr_circleIrrepClass k
  refine ⟨k, ?_⟩
  by_contra hne
  have hne' : μ ≠ circleIrrepClass k := Ne.symm hne
  let φ₁ := contRepresentationEquiv_of_congr_eq e₁ he₁
  let φ₂ := contRepresentationEquiv_of_congr_eq e₂ he₂
  exact ((TauCeti.isIrrepSkeleton_model ℂ
    (Multiplicative (AddCircle (1 : ℝ)))).pairwise_isEmpty_equiv hne').false (φ₁.trans φ₂)

/-- The finite band of circle representations with integer frequency in `[-N, N]`. -/
noncomputable def circleBand (N : ℕ) :
    Finset (TauCeti.IrrepClass ℂ (Multiplicative (AddCircle (1 : ℝ)))) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).map ⟨circleIrrepClass, circleIrrepClass_injective⟩

/-- Definitional expansion of `circleBand`. -/
theorem circleBand_def (N : ℕ) :
    circleBand N =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).map ⟨circleIrrepClass, circleIrrepClass_injective⟩ := by rfl

/-- Membership characterization for `circleBand N`. -/
@[simp]
theorem mem_circleBand {N : ℕ}
    {μ : TauCeti.IrrepClass ℂ (Multiplicative (AddCircle (1 : ℝ)))} :
    μ ∈ circleBand N ↔ ∃ k : ℤ, -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) ∧ circleIrrepClass k = μ := by
  rw [circleBand_def, Finset.mem_map]
  simp only [Finset.mem_Icc, Function.Embedding.coeFn_mk, and_assoc]

/-- The circle frequency bands `circleBand N` are monotone in `N`. -/
theorem circleBand_monotone : Monotone circleBand := by
  intro m n hmn μ hμ
  rw [mem_circleBand] at hμ ⊢
  obtain ⟨k, hlo, hhi, rfl⟩ := hμ
  have hcast : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
  exact ⟨k, by linarith, by linarith, rfl⟩

/-- The `N`-th circle frequency band contains exactly `2 * N + 1` irreducible classes. -/
theorem circleBand_card (N : ℕ) : (circleBand N).card = 2 * N + 1 := by
  rw [circleBand_def, Finset.card_map, Int.card_Icc]
  omega

/-- The frequency bands `circleBand N` exhaust the unitary dual of the circle. -/
theorem circleBand_exhausts :
    ∀ μ : TauCeti.IrrepClass ℂ (Multiplicative (AddCircle (1 : ℝ))),
      ∀ᶠ N in Filter.atTop, μ ∈ circleBand N := by
  intro μ
  obtain ⟨k, rfl⟩ := circleIrrepClass_surjective μ
  refine Filter.eventually_atTop.mpr ⟨k.natAbs, fun N hN ↦ ?_⟩
  rw [mem_circleBand]
  exact ⟨k, by omega, by omega, rfl⟩

/-- Concrete Harmonic Recovery on the circle `S¹ = Multiplicative (AddCircle (1 : ℝ))`: the
irreducible matrix coefficients span a dense subspace of `L²(S¹)` and the symmetric frequency
truncations `peterWeylProjLp (circleBand N) p` converge to `p` in `L²(S¹)`. -/
theorem circle_harmonic_recovery :
    Dense (Submodule.span ℂ
      (irrepMatrixCoeffLpSet (Multiplicative (AddCircle (1 : ℝ)))) :
      Set (Lp ℂ 2 (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))))) ∧
    ∀ p : Lp ℂ 2 (TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ)))),
      Filter.Tendsto (fun N ↦ ‖p - peterWeylProjLp (circleBand N) p‖)
        Filter.atTop (nhds 0) :=
  ⟨(harmonic_recovery (G := Multiplicative (AddCircle (1 : ℝ)))).1,
    fun p ↦ (harmonic_recovery (G := Multiplicative (AddCircle (1 : ℝ)))).2 p circleBand
      circleBand_exhausts⟩

end CircleWitness

end Papers.arxiv_2606_07346
