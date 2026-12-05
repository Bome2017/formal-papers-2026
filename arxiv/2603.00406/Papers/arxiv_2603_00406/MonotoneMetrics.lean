module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00406.Comparison

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Monotone Quantum Metrics, Alberti–Uhlmann Factorization, and Uhlmann Convexity

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Definition 1.1, Subsection 2.2(iii), Remark on Fuchs–van de Graaf bounds,
and Subsection 4.5(iii) Bures squared convexity) under standard Lean axioms:

1. **Multipartite separability and monotone quantum metrics**: `IsMultipartiteSeparableVec`,
   `IsMultipartiteEntangledVec`, bipartite equivalence along `piFinTwoEquiv`, `IsDensityMetric`,
   `IsCPTPContractive`, and `IsMonotoneQuantumMetric`.
2. **Alberti–Uhlmann rectangular trace-norm identity, CPTP data processing, Fuchs–van de Graaf,
   and squared Bures convexity**: `traceNorm_conjTranspose_mul_eq_sqrt_fidelity`,
   `sqrt_fidelity_sum_ge`, `buresDist_sq_sum_le`, `buresDist_sq_pureState_ensemble_le`,
   `IsCPTP.exists_krausChannel`, `sqrt_fidelity_krausChannel_ge`, `fidelity_krausChannel_ge`,
   `fidelity_isCPTP_ge`, `fidelity_partialTraceRight_ge`, `fidelity_partialTraceLeft_ge`,
   `fuchs_van_de_graaf`, `isMonotoneQuantumMetric_traceDist`, and
   `isMonotoneQuantumMetric_buresDist`.

## Main declarations

- `Papers.arxiv-2603.00406.IsMultipartiteSeparableVec`, `IsMultipartiteEntangledVec`,
  `isMultipartiteSeparableVec_fin_two_iff`, `isMultipartiteEntangledVec_fin_two_iff`,
  `isEntangledVec_bellPlus`.
- `Papers.arxiv-2603.00406.IsDensityMetric`, `IsCPTPContractive`, `IsMonotoneQuantumMetric`,
  `traceDist_isCPTP_le`, `isMonotoneQuantumMetric_traceDist`.
- `Papers.arxiv-2603.00406.traceNorm_conjTranspose_mul_eq_sqrt_fidelity`, `fidelity_pureStateMat`,
  `buresDist_pureStateMat`, `sqrt_fidelity_sum_ge`, `buresDist_sq_sum_le`,
  `buresDist_sq_pureState_ensemble_le`, `buresDist_sq_pureStateMat_ensemble_le`.
- `Papers.arxiv-2603.00406.sqrt_fidelity_krausChannel_ge`, `fidelity_krausChannel_ge`,
  `IsCPTP.exists_krausChannel`, `fidelity_isCPTP_ge`, `fidelity_partialTraceRight_ge`,
  `fidelity_partialTraceLeft_ge`, `buresDist_isCPTP_le`, `fuchs_van_de_graaf`,
  `buresDist_eq_zero_iff`, `buresDist_triangle`, `isMonotoneQuantumMetric_buresDist`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), lines 228–230,
371–384, 490–495, and 1895–1900 (Theorem IV.18(iii)).
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Papers.arxiv_2603_00406

/-! ### 1. Multipartite Separability and Monotone Quantum Metric Predicates -/

section MultipartiteSeparability

/-- A `k`-partite state vector in `EuclideanSpace ℂ (∀ i : Fin k, ι i)` is separable if it factors
pointwise as a tensor product `∏ i, v i (idx i)` of subsystem vectors. -/
def IsMultipartiteSeparableVec {k : ℕ} {ι : Fin k → Type*}
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) : Prop :=
  ∃ v : ∀ i, EuclideanSpace ℂ (ι i), ∀ idx, ψ idx = ∏ i, v i (idx i)

theorem isMultipartiteSeparableVec_def {k : ℕ} {ι : Fin k → Type*}
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    IsMultipartiteSeparableVec ψ ↔
      ∃ v : ∀ i, EuclideanSpace ℂ (ι i), ∀ idx, ψ idx = ∏ i, v i (idx i) := Iff.rfl

/-- A `k`-partite state vector is entangled if it is not multipartite separable. -/
def IsMultipartiteEntangledVec {k : ℕ} {ι : Fin k → Type*}
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) : Prop :=
  ¬ IsMultipartiteSeparableVec ψ

theorem isMultipartiteEntangledVec_def {k : ℕ} {ι : Fin k → Type*}
    (ψ : EuclideanSpace ℂ (∀ i, ι i)) :
    IsMultipartiteEntangledVec ψ ↔ ¬ IsMultipartiteSeparableVec ψ := Iff.rfl

/-- For `k = 2`, multipartite separability agrees with `IsSeparableVec` along the canonical pair
equivalence `piFinTwoEquiv`. -/
theorem isMultipartiteSeparableVec_fin_two_iff {ι : Fin 2 → Type*}
    (ψ : EuclideanSpace ℂ (∀ i : Fin 2, ι i)) :
    IsMultipartiteSeparableVec ψ ↔
      IsSeparableVec (WithLp.toLp 2 (ψ.ofLp ∘ (piFinTwoEquiv ι).symm)) := by
  rw [isMultipartiteSeparableVec_def, isSeparableVec_def]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v 0, v 1, ?_⟩
    ext ⟨a, b⟩
    have hidx := hv ((piFinTwoEquiv ι).symm (a, b))
    rw [Fin.prod_univ_two] at hidx
    simpa [ketProd_apply] using hidx
  · rintro ⟨v₀, v₁, hv⟩
    refine ⟨Fin.cons v₀ (Fin.cons v₁ finZeroElim), fun idx ↦ ?_⟩
    have hidx : ψ.ofLp ((piFinTwoEquiv ι).symm (piFinTwoEquiv ι idx)) =
        (ketProd v₀ v₁).ofLp (idx 0, idx 1) :=
      congrArg (fun w : EuclideanSpace ℂ (ι 0 × ι 1) ↦ w.ofLp (piFinTwoEquiv ι idx)) hv
    rw [(piFinTwoEquiv ι).symm_apply_apply idx] at hidx
    rw [Fin.prod_univ_two]
    simpa [ketProd_apply] using hidx

/-- Inverse-direction equivalence between `IsMultipartiteSeparableVec` and `IsSeparableVec` on
`EuclideanSpace ℂ (ι 0 × ι 1)`. -/
theorem isMultipartiteSeparableVec_symm_fin_two_iff {ι : Fin 2 → Type*}
    (ψ : EuclideanSpace ℂ (ι 0 × ι 1)) :
    IsMultipartiteSeparableVec (k := 2) (ι := ι)
        (WithLp.toLp 2 (ψ.ofLp ∘ piFinTwoEquiv ι)) ↔
      IsSeparableVec ψ := by
  rw [isMultipartiteSeparableVec_fin_two_iff]
  have hcomp : (ψ.ofLp ∘ piFinTwoEquiv ι) ∘ (piFinTwoEquiv ι).symm = ψ.ofLp := by
    funext x; simp
  rw [hcomp, WithLp.toLp_ofLp]

/-- For `k = 2`, multipartite entanglement agrees with `IsEntangledVec` along `piFinTwoEquiv`. -/
theorem isMultipartiteEntangledVec_fin_two_iff {ι : Fin 2 → Type*}
    (ψ : EuclideanSpace ℂ (∀ i : Fin 2, ι i)) :
    IsMultipartiteEntangledVec ψ ↔
      IsEntangledVec (WithLp.toLp 2 (ψ.ofLp ∘ (piFinTwoEquiv ι).symm)) := by
  rw [isMultipartiteEntangledVec_def, isEntangledVec_def]
  exact not_congr (isMultipartiteSeparableVec_fin_two_iff ψ)

/-- The two-qubit Bell vector `bellPlus` is entangled (`IsEntangledVec`) and hence multipartite
entangled under `piFinTwoEquiv`. -/
theorem isEntangledVec_bellPlus : IsEntangledVec bellPlus := by
  rw [isEntangledVec_def, isSeparableVec_def]
  rintro ⟨ψA, ψB, hsep⟩
  have hnorm : ‖ψA‖ * ‖ψB‖ = 1 := by
    rw [← norm_ketProd, ← hsep, norm_bellPlus]
  have hA0 : ψA ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hB0 : ψB ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  let uA : EuclideanSpace ℂ (Fin 2) := ((‖ψA‖ : ℂ)⁻¹) • ψA
  let uB : EuclideanSpace ℂ (Fin 2) := ((‖ψB‖ : ℂ)⁻¹) • ψB
  have huA : ‖uA‖ = 1 := by
    simp [uA, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA0)]
  have huB : ‖uB‖ = 1 := by
    simp [uB, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB0)]
  have hket : ketProd uA uB = bellPlus := by
    have hc : ((‖ψA‖ : ℂ)⁻¹) * ((‖ψB‖ : ℂ)⁻¹) = 1 := by
      rw [← mul_inv, ← Complex.ofReal_mul, hnorm]; simp
    rw [ketProd_smul_left, ketProd_smul_right, smul_smul, hc, one_smul, ← hsep]
  refine ((isEntangledRay_def 1 1 bellPlusRay).mp isEntangledRay_bellPlusRay)
    ((isSeparableRay_def 1 1 bellPlusRay).mpr
      ⟨⟨uA, mem_sphere_zero_iff_norm.mpr huA⟩, ⟨uB, mem_sphere_zero_iff_norm.mpr huB⟩, ?_⟩)
  rw [bellPlusRay_def]
  congr 1; ext1; exact hket.symm

end MultipartiteSeparability

section MonotoneQuantumMetricPredicates

/-- Metric axioms (non-negativity, symmetry, identity of indiscernibles, and triangle inequality)
restricted to the space of density matrices `Matrix.IsDensityMatrix`. -/
def IsDensityMetric {ι : Type*} [Fintype ι] (D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) : Prop :=
  (∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → 0 ≤ D ρ σ) ∧
    (∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → D ρ σ = D σ ρ) ∧
    (∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → (D ρ σ = 0 ↔ ρ = σ)) ∧
    (∀ ρ σ τ, ρ.IsDensityMatrix → σ.IsDensityMatrix → τ.IsDensityMatrix →
      D ρ τ ≤ D ρ σ + D σ τ)

theorem isDensityMetric_def {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) :
    IsDensityMetric D ↔
      (∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → 0 ≤ D ρ σ) ∧
        (∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → D ρ σ = D σ ρ) ∧
        (∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → (D ρ σ = 0 ↔ ρ = σ)) ∧
        (∀ ρ σ τ, ρ.IsDensityMatrix → σ.IsDensityMatrix → τ.IsDensityMatrix →
          D ρ τ ≤ D ρ σ + D σ τ) := Iff.rfl

/-- Contractivity of a density-matrix distance `D` under completely positive trace-preserving
(`IsCPTP`) quantum channels. -/
def IsCPTPContractive {ι : Type*} [Fintype ι] (D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) : Prop :=
  ∀ (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ), IsCPTP Φ →
    ∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → D (Φ ρ) (Φ σ) ≤ D ρ σ

theorem isCPTPContractive_def {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) :
    IsCPTPContractive D ↔
      ∀ (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ), IsCPTP Φ →
        ∀ ρ σ, ρ.IsDensityMatrix → σ.IsDensityMatrix → D (Φ ρ) (Φ σ) ≤ D ρ σ := Iff.rfl

/-- A distance on density matrices is a **monotone quantum metric** if it is a metric on density
matrices and contracts under all completely positive trace-preserving (`IsCPTP`) maps. -/
def IsMonotoneQuantumMetric {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) : Prop :=
  IsDensityMetric D ∧ IsCPTPContractive D

theorem isMonotoneQuantumMetric_def {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) :
    IsMonotoneQuantumMetric D ↔ IsDensityMetric D ∧ IsCPTPContractive D := Iff.rfl

theorem IsMonotoneQuantumMetric.krausChannel_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] {D : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ} (hD : IsMonotoneQuantumMetric D)
    (Φ : KrausChannel ι ι α) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    D (Φ.apply ρ) (Φ.apply σ) ≤ D ρ σ := by
  simpa only [KrausChannel.toLinearMap_apply] using hD.2 Φ.toLinearMap Φ.isCPTP ρ σ hρ hσ

/-- Trace distance contracts under any cross-system `IsCPTP` quantum channel. -/
theorem traceDist_isCPTP_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    traceDist (Φ ρ) (Φ σ) ≤ traceDist ρ σ :=
  traceDist_apply_le_of_isPositiveTracePreserving hΦ.to_isPositiveTracePreserving
    hρ.isHermitian hσ.isHermitian

/-- Trace distance `traceDist` is a monotone quantum metric on density matrices. -/
theorem isMonotoneQuantumMetric_traceDist {ι : Type*} [Fintype ι] :
    IsMonotoneQuantumMetric (traceDist (ι := ι)) :=
  ⟨⟨fun ρ σ _ _ ↦ traceDist_nonneg ρ σ,
    fun ρ σ _ _ ↦ traceDist_comm ρ σ,
    fun _ _ _ _ ↦ traceDist_eq_zero_iff,
    fun ρ σ τ _ _ _ ↦ traceDist_triangle ρ σ τ⟩,
    fun _ hΦ _ _ hρ hσ ↦ traceDist_isCPTP_le hΦ hρ hσ⟩

end MonotoneQuantumMetricPredicates

/-! ### 2. Alberti–Uhlmann Factorization, Uhlmann Concavity, CPTP Monotonicity, and Fuchs–van de
Graaf -/

section AlbertiUhlmannAndConvexity

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (Matrix.fromBlocks P 0 0 (0 : Matrix κ κ ℂ)).PosSemidef := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · change (Matrix.fromBlocks P 0 0 (0 : Matrix κ κ ℂ))ᴴ = _
    rw [Matrix.fromBlocks_conjTranspose, hP.isHermitian.eq]
    simp
  · have hdot : star x ⬝ᵥ (Matrix.fromBlocks P 0 0 (0 : Matrix κ κ ℂ)) *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
    rw [hdot]
    exact hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma traceNorm_fromBlocks_topLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) :
    (Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ)).traceNorm = A.traceNorm := by
  classical
  obtain ⟨U, hU, hPA⟩ := Matrix.exists_unitary_mul_posSemidef A
  let Ublk : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks U 0 0 1
  have hUblk : Ublk ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := by
    have hUU' : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    rw [Matrix.mem_unitaryGroup_iff']
    simp [Ublk, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, hUU', Matrix.fromBlocks_one]
  have hmul : Ublk * Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ) =
      Matrix.fromBlocks (U * A) 0 0 (0 : Matrix κ κ ℂ) := by
    simp [Ublk, Matrix.fromBlocks_multiply]
  calc (Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ)).traceNorm
      = (Ublk * Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ)).traceNorm :=
        (Matrix.traceNorm_unitary_mul ⟨Ublk, hUblk⟩ _).symm
    _ = RCLike.re (Matrix.fromBlocks (U * A) 0 0 (0 : Matrix κ κ ℂ)).trace := by
        rw [hmul, (posSemidef_fromBlocks_zero hPA).traceNorm_eq_re_trace]
    _ = RCLike.re (U * A).trace := by
        simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]
    _ = A.traceNorm := by
        rw [← hPA.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨U, hU⟩]

private lemma traceNorm_fromBlocks_botRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ κ ℂ) :
    (Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 B).traceNorm = B.traceNorm := by
  have hsub : Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 B =
      (Matrix.fromBlocks B 0 0 (0 : Matrix ι ι ℂ)).submatrix
        (Equiv.sumComm ι κ) (Equiv.sumComm ι κ) := by
    ext x y; rcases x with i | k <;> rcases y with j | l <;> rfl
  rw [hsub, Matrix.traceNorm_submatrix_equiv, traceNorm_fromBlocks_topLeft]

private lemma posSemidef_eq_fromBlocks_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hP : P.PosSemidef)
    {A S : Matrix ι ι ℂ} (hA : A.PosSemidef) (hS : S.PosSemidef) (hSS : S * S = A)
    (hPP : P * P = Matrix.fromBlocks A 0 0 (0 : Matrix κ κ ℂ)) :
    P = Matrix.fromBlocks S 0 0 (0 : Matrix κ κ ℂ) := by
  classical
  have hzero_right (k : κ) (y : ι ⊕ κ) : P (Sum.inr k) y = 0 := by
    have hdiag := congrArg RCLike.re (congrFun (congrFun hPP (Sum.inr k)) (Sum.inr k))
    simp only [Matrix.mul_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_sum,
      map_zero] at hdiag
    have hterm (z : ι ⊕ κ) :
        RCLike.re (P (Sum.inr k) z * P z (Sum.inr k)) = ‖P (Sum.inr k) z‖ ^ 2 := by
      rw [← hP.isHermitian.apply z (Sum.inr k), RCLike.star_def, RCLike.mul_conj,
        RCLike.re_to_complex]; norm_cast
    simp_rw [hterm] at hdiag
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sq_nonneg ‖P (Sum.inr k) z‖).mp
      hdiag y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  have hzero_left (x : ι ⊕ κ) (k : κ) : P x (Sum.inr k) = 0 := by
    rw [← hP.isHermitian.apply x (Sum.inr k), hzero_right k x, star_zero]
  let P₁₁ : Matrix ι ι ℂ := P.submatrix Sum.inl Sum.inl
  have hP_blk : P = Matrix.fromBlocks P₁₁ 0 0 (0 : Matrix κ κ ℂ) := by
    ext x y
    rcases x with i | k <;> rcases y with j | l
    · rfl
    · simpa using hzero_left (Sum.inl i) l
    · simpa using hzero_right k (Sum.inl j)
    · simpa using hzero_right k (Sum.inr l)
  have hP₁₁_pos : P₁₁.PosSemidef := hP.submatrix Sum.inl
  have hP₁₁_sq : P₁₁ * P₁₁ = A := by
    rw [hP_blk, Matrix.fromBlocks_multiply] at hPP
    ext i j
    simpa using congrFun (congrFun hPP (Sum.inl i)) (Sum.inl j)
  have hP₁₁_eq : P₁₁ = S := by
    have h1 := ((CFC.sqrt_eq_iff A P₁₁ hA.nonneg hP₁₁_pos.nonneg).mpr hP₁₁_sq).symm
    have h2 := ((CFC.sqrt_eq_iff A S hA.nonneg hS.nonneg).mpr hSS).symm
    exact h1.trans h2.symm
  rw [hP_blk, hP₁₁_eq]

private lemma posSemidef_self_mul_conjTranspose {ι κ : Type*} [Finite ι] [Fintype κ]
    (X : Matrix ι κ ℂ) : (X * Xᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Xᴴ

private lemma exists_unitary_fromBlocks_cfc_sqrt {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ,
      Matrix.fromBlocks (0 : Matrix ι ι ℂ) X 0 (0 : Matrix κ κ ℂ) =
        Matrix.fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 (0 : Matrix κ κ ℂ) * U := by
  let Xb : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 X 0 0
  obtain ⟨U, hU, hPX⟩ := Matrix.exists_unitary_mul_posSemidef Xbᴴ
  have hU1 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hU2 : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hXb_eq : Xb = (U * Xbᴴ) * U := by
    have h1 : Uᴴ * (U * Xbᴴ) = Xbᴴ := by rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPX.isHermitian.eq] using (congrArg Matrix.conjTranspose h1).symm
  have hXX : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  have hPX_eq : U * Xbᴴ = Matrix.fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 (0 : Matrix κ κ ℂ) := by
    refine posSemidef_eq_fromBlocks_sq hPX hXX
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X * Xᴴ)))
      (CFC.sqrt_mul_sqrt_self (X * Xᴴ) hXX.nonneg) ?_
    have hbb : Xb * Xbᴴ = Matrix.fromBlocks (X * Xᴴ) 0 0 (0 : Matrix κ κ ℂ) := by
      simp [Xb, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hsq : Xb * Xbᴴ = (U * Xbᴴ) * (U * Xbᴴ) := by
      calc Xb * Xbᴴ = ((U * Xbᴴ) * U) * ((U * Xbᴴ) * U)ᴴ := by rw [← hXb_eq]
        _ = (U * Xbᴴ) * ((U * Uᴴ) * (U * Xbᴴ)) := by
            rw [Matrix.conjTranspose_mul, hPX.isHermitian.eq]
            simp only [Matrix.mul_assoc]
        _ = (U * Xbᴴ) * (U * Xbᴴ) := by rw [hU2, Matrix.one_mul]
    exact hsq.symm.trans hbb
  exact ⟨U, hU, hXb_eq.trans (by rw [hPX_eq])⟩

/-- **Alberti–Uhlmann rectangular trace-norm identity**: for any rectangular matrices
`X, Y : Matrix ι κ ℂ`, the trace norm `(Xᴴ * Y).traceNorm` equals `√F(X Xᴴ, Y Yᴴ)`. -/
theorem traceNorm_conjTranspose_mul_eq_sqrt_fidelity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (X Y : Matrix ι κ ℂ) :
    (Xᴴ * Y).traceNorm = Real.sqrt (fidelity (X * Xᴴ) (Y * Yᴴ)) := by
  classical
  let Xb : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 X 0 0
  let Yb : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 Y 0 0
  obtain ⟨UX, hUX, hXb⟩ := exists_unitary_fromBlocks_cfc_sqrt X
  obtain ⟨UY, hUY, hYb⟩ := exists_unitary_fromBlocks_cfc_sqrt Y
  have hprod : Xbᴴ * Yb =
      UXᴴ * Matrix.fromBlocks (CFC.sqrt (X * Xᴴ) * CFC.sqrt (Y * Yᴴ)) 0 0 0 * UY := by
    have hSX := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X * Xᴴ))).isHermitian
    have hXbH : Xbᴴ = UXᴴ * Matrix.fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 0 := by
      simpa only [Xb, Matrix.conjTranspose_mul, Matrix.fromBlocks_conjTranspose, hSX.eq,
        Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hXb
    rw [hXbH, show Yb = _ from hYb, Matrix.mul_assoc UXᴴ,
      ← Matrix.mul_assoc (Matrix.fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 0), Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hbot : Xbᴴ * Yb = Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 (Xᴴ * Y) := by
    simp [Xb, Yb, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hUs : ((star ⟨UX, hUX⟩ : Matrix.unitaryGroup (ι ⊕ κ) ℂ) :
      Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) = UXᴴ := rfl
  calc (Xᴴ * Y).traceNorm
      = (Xbᴴ * Yb).traceNorm := by rw [hbot, traceNorm_fromBlocks_botRight]
    _ = (Matrix.fromBlocks (CFC.sqrt (X * Xᴴ) * CFC.sqrt (Y * Yᴴ)) 0 0
          (0 : Matrix κ κ ℂ)).traceNorm := by
        rw [hprod, ← hUs, Matrix.traceNorm_mul_unitary _ ⟨UY, hUY⟩,
          Matrix.traceNorm_unitary_mul (star ⟨UX, hUX⟩)]
    _ = (CFC.sqrt (X * Xᴴ) * CFC.sqrt (Y * Yᴴ)).traceNorm := traceNorm_fromBlocks_topLeft _
    _ = Real.sqrt (fidelity (X * Xᴴ) (Y * Yᴴ)) :=
        (sqrt_fidelity_eq_traceNorm (posSemidef_self_mul_conjTranspose X)
          (posSemidef_self_mul_conjTranspose Y)).symm

/-- Exact fidelity formula for pure-state rank-one matrices `pureStateMat ψ` and `pureStateMat φ`
over any finite index type `ι`. -/
theorem fidelity_pureStateMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) :
    fidelity (pureStateMat ψ) (pureStateMat φ) = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
  let X : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ ↦ ψ i
  let Y : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ ↦ φ i
  have hXX : X * Xᴴ = pureStateMat ψ := by
    ext i j; simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, pureStateMat_apply]
  have hYY : Y * Yᴴ = pureStateMat φ := by
    ext i j; simp [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, pureStateMat_apply]
  have hXY : Xᴴ * Y = ⟪ψ, φ⟫_ℂ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b; fin_cases a; fin_cases b
    simp only [X, Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).traceNorm = 1 := by simp [Matrix.traceNorm_one]
  have hsqrt := traceNorm_conjTranspose_mul_eq_sqrt_fidelity X Y
  rw [hXX, hYY, hXY, Matrix.traceNorm_smul, h1, mul_one] at hsqrt
  rw [← Real.sq_sqrt (fidelity_nonneg _ _), ← hsqrt]

/-- Exact Bures distance formula for pure-state rank-one matrices `pureStateMat ψ` and
`pureStateMat φ`. -/
theorem buresDist_pureStateMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) :
    buresDist (pureStateMat ψ) (pureStateMat φ) = Real.sqrt (2 * (1 - ‖⟪ψ, φ⟫_ℂ‖)) := by
  rw [buresDist_def, fidelity_pureStateMat, Real.sqrt_sq (norm_nonneg _)]

private lemma posSemidef_real_smul {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (c • A).PosSemidef := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact hA.smul (Complex.zero_le_real.mpr hc)

private def blockRow {κ α ι : Type*} (M : α → Matrix κ ι ℂ) : Matrix κ (α × ι) ℂ :=
  Matrix.of fun r ac ↦ M ac.1 r ac.2

private lemma blockRow_mul_conjTranspose {κ α ι : Type*} [Fintype α] [Fintype ι]
    (M : α → Matrix κ ι ℂ) :
    blockRow M * (blockRow M)ᴴ = ∑ a : α, M a * (M a)ᴴ := by
  ext r s
  simp [blockRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

private lemma trace_conjTranspose_blockRow_mul {κ α ι : Type*} [Fintype κ] [Fintype α] [Fintype ι]
    (M N : α → Matrix κ ι ℂ) :
    ((blockRow M)ᴴ * blockRow N).trace = ∑ a : α, ((M a)ᴴ * N a).trace := by
  simp [blockRow, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- **Joint superadditivity and concavity of root-fidelity `√F`**: for nonnegative weights
`p : α → ℝ` and positive-semidefinite matrices `ρ, σ : α → Matrix ι ι ℂ`,
`∑ i, p i * √F(ρ i, σ i) ≤ √F(∑ i, p i • ρ i, ∑ i, p i • σ i)`. -/
theorem sqrt_fidelity_sum_ge {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    {ρ σ : α → Matrix ι ι ℂ} (hρ : ∀ i, (ρ i).PosSemidef) (hσ : ∀ i, (σ i).PosSemidef) :
    ∑ i, p i * Real.sqrt (fidelity (ρ i) (σ i)) ≤
      Real.sqrt (fidelity (∑ i, p i • ρ i) (∑ i, p i • σ i)) := by
  classical
  choose U hU hPU using fun i : α ↦
    Matrix.exists_unitary_mul_posSemidef (CFC.sqrt (ρ i) * CFC.sqrt (σ i))
  let M : α → Matrix ι ι ℂ := fun i ↦ Real.sqrt (p i) • CFC.sqrt (ρ i)
  let N : α → Matrix ι ι ℂ := fun i ↦ Real.sqrt (p i) • (CFC.sqrt (σ i) * U i)
  have hS (i : α) := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρ i))).isHermitian
  have hT (i : α) := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (σ i))).isHermitian
  have hMM : blockRow M * (blockRow M)ᴴ = ∑ i : α, p i • ρ i := by
    rw [blockRow_mul_conjTranspose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [M]
    rw [Matrix.conjTranspose_smul, star_trivial, (hS i).eq, smul_mul_smul_comm,
      Real.mul_self_sqrt (hp i), CFC.sqrt_mul_sqrt_self (ρ i) (hρ i).nonneg]
  have hNN : blockRow N * (blockRow N)ᴴ = ∑ i : α, p i • σ i := by
    rw [blockRow_mul_conjTranspose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hUi : U i * (U i)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem (hU i)
    dsimp [N]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, (hT i).eq,
      smul_mul_smul_comm, Real.mul_self_sqrt (hp i), Matrix.mul_assoc,
      ← Matrix.mul_assoc (U i) (U i)ᴴ, hUi, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self (σ i) (hσ i).nonneg]
  have htr : RCLike.re ((blockRow M)ᴴ * blockRow N).trace =
      ∑ i : α, p i * Real.sqrt (fidelity (ρ i) (σ i)) := by
    rw [trace_conjTranspose_blockRow_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [M, N]
    rw [Matrix.conjTranspose_smul, star_trivial, (hS i).eq, smul_mul_smul_comm,
      Real.mul_self_sqrt (hp i), Matrix.trace_smul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (CFC.sqrt (ρ i) * CFC.sqrt (σ i)),
      Complex.smul_re, smul_eq_mul, ← RCLike.re_to_complex, ← (hPU i).traceNorm_eq_re_trace,
      Matrix.traceNorm_unitary_mul ⟨U i, hU i⟩, sqrt_fidelity_eq_traceNorm (hρ i) (hσ i)]
  calc ∑ i : α, p i * Real.sqrt (fidelity (ρ i) (σ i))
      = RCLike.re ((blockRow M)ᴴ * blockRow N).trace := htr.symm
    _ ≤ ((blockRow M)ᴴ * blockRow N).traceNorm := Matrix.re_trace_le_traceNorm _
    _ = Real.sqrt (fidelity (∑ i : α, p i • ρ i) (∑ i : α, p i • σ i)) := by
        rw [traceNorm_conjTranspose_mul_eq_sqrt_fidelity, hMM, hNN]

private lemma isDensityMatrix_sum_smul {ι α : Type*} [Fintype ι] [Fintype α]
    {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ρ : α → Matrix ι ι ℂ} (hρ : ∀ i, (ρ i).IsDensityMatrix) :
    (∑ i, p i • ρ i).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_real_smul (hp0 i) (hρ i).posSemidef, ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, (hρ _).trace, Complex.real_smul, mul_one]
  rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]

/-- **Joint convexity of squared Bures distance on density matrices**: for convex weights
`p : α → ℝ` (`0 ≤ p i`, `∑ i, p i = 1`) and density matrices `ρ, σ : α → Matrix ι ι ℂ`,
`buresDist (∑ i, p i • ρ i) (∑ i, p i • σ i) ^ 2 ≤ ∑ i, p i * buresDist (ρ i) (σ i) ^ 2`. -/
theorem buresDist_sq_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ρ σ : α → Matrix ι ι ℂ}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) (hσ : ∀ i, (σ i).IsDensityMatrix) :
    buresDist (∑ i, p i • ρ i) (∑ i, p i • σ i) ^ 2 ≤
      ∑ i, p i * buresDist (ρ i) (σ i) ^ 2 := by
  have hρsum := isDensityMatrix_sum_smul hp0 hp1 hρ
  have hσsum := isDensityMatrix_sum_smul hp0 hp1 hσ
  have hf_sum : Real.sqrt (fidelity (∑ i, p i • ρ i) (∑ i, p i • σ i)) ≤ 1 :=
    Real.sqrt_le_one.mpr (fidelity_le_one hρsum hσsum)
  have hsq_lhs : buresDist (∑ i, p i • ρ i) (∑ i, p i • σ i) ^ 2 =
      2 * (1 - Real.sqrt (fidelity (∑ i, p i • ρ i) (∑ i, p i • σ i))) := by
    rw [buresDist_def, Real.sq_sqrt (by linarith)]
  have hsq_rhs (i : α) : buresDist (ρ i) (σ i) ^ 2 =
      2 * (1 - Real.sqrt (fidelity (ρ i) (σ i))) := by
    have hfi : Real.sqrt (fidelity (ρ i) (σ i)) ≤ 1 :=
      Real.sqrt_le_one.mpr (fidelity_le_one (hρ i) (hσ i))
    rw [buresDist_def, Real.sq_sqrt (by linarith)]
  have hrhs : ∑ i, p i * buresDist (ρ i) (σ i) ^ 2 =
      2 * (1 - ∑ i, p i * Real.sqrt (fidelity (ρ i) (σ i))) := by
    simp_rw [hsq_rhs]
    calc ∑ i, p i * (2 * (1 - Real.sqrt (fidelity (ρ i) (σ i))))
        = 2 * (∑ i, p i) - 2 * ∑ i, p i * Real.sqrt (fidelity (ρ i) (σ i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 2 * (1 - ∑ i, p i * Real.sqrt (fidelity (ρ i) (σ i))) := by rw [hp1]; ring
  rw [hsq_lhs, hrhs]
  linarith [sqrt_fidelity_sum_ge hp0 (fun i ↦ (hρ i).posSemidef) (fun i ↦ (hσ i).posSemidef)]

/-- **Convexity of squared Bures distance on pure-state ensembles**
(`\label{thm:fidelity-inequalities}`(iii)): for convex weights `p : α → ℝ` and pure projective rays
`ψ, φ : α → ComplexProjectiveSpace n`,
`d_B²(∑ i, p_i |ψ_i⟩⟨ψ_i|, ∑ i, p_i |φ_i⟩⟨φ_i|) ≤ ∑ i, p_i d_B²([ψ_i], [φ_i])`. -/
theorem buresDist_sq_pureState_ensemble_le {n : ℕ} {α : Type*} [Fintype α]
    {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ψ φ : α → TauCeti.ComplexProjectiveSpace n) :
    buresDist (∑ i, p i • pureDensityMatrix (ψ i)) (∑ i, p i • pureDensityMatrix (φ i)) ^ 2 ≤
      ∑ i, p i * buresDistPure (ψ i) (φ i) ^ 2 := by
  simpa only [buresDist_pureDensityMatrix] using
    buresDist_sq_sum_le hp0 hp1 (fun i ↦ isDensityMatrix_pureDensityMatrix (ψ i))
      (fun i ↦ isDensityMatrix_pureDensityMatrix (φ i))

/-- Vector-level convexity of squared Bures distance on ensembles of unit vectors. -/
theorem buresDist_sq_pureStateMat_ensemble_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ψ φ : α → EuclideanSpace ℂ ι} (hψ : ∀ i, ‖ψ i‖ = 1) (hφ : ∀ i, ‖φ i‖ = 1) :
    buresDist (∑ i, p i • pureStateMat (ψ i)) (∑ i, p i • pureStateMat (φ i)) ^ 2 ≤
      ∑ i, p i * buresDist (pureStateMat (ψ i)) (pureStateMat (φ i)) ^ 2 :=
  buresDist_sq_sum_le hp0 hp1 (fun i ↦ isDensityMatrix_pureStateMat (hψ i))
    (fun i ↦ isDensityMatrix_pureStateMat (hφ i))

end AlbertiUhlmannAndConvexity

section CPTPFidelityAndFuchsVanDeGraaf

/-- **Data-processing monotonicity of root-fidelity `√F` under Kraus channels**:
`√F(ρ, σ) ≤ √F(Φ(ρ), Φ(σ))` for any `Φ : KrausChannel ι κ α` and positive-semidefinite `ρ, σ`. -/
theorem sqrt_fidelity_krausChannel_ge {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] (Φ : KrausChannel ι κ α)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Real.sqrt (fidelity ρ σ) ≤ Real.sqrt (fidelity (Φ.apply ρ) (Φ.apply σ)) := by
  classical
  obtain ⟨U, hU, hPU⟩ := Matrix.exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt σ)
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  let M : α → Matrix κ ι ℂ := fun a ↦ Φ.kraus a * CFC.sqrt ρ
  let N : α → Matrix κ ι ℂ := fun a ↦ Φ.kraus a * CFC.sqrt σ * U
  have hMM : blockRow M * (blockRow M)ᴴ = Φ.apply ρ := by
    rw [blockRow_mul_conjTranspose, KrausChannel.apply_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [M]
    calc Φ.kraus a * CFC.sqrt ρ * (Φ.kraus a * CFC.sqrt ρ)ᴴ
        = Φ.kraus a * (CFC.sqrt ρ * CFC.sqrt ρ) * (Φ.kraus a)ᴴ := by
          rw [Matrix.conjTranspose_mul, hS.eq]; simp only [Matrix.mul_assoc]
      _ = Φ.kraus a * ρ * (Φ.kraus a)ᴴ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hNN : blockRow N * (blockRow N)ᴴ = Φ.apply σ := by
    rw [blockRow_mul_conjTranspose, KrausChannel.apply_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [N]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT.eq]
    calc Φ.kraus a * CFC.sqrt σ * U * (Uᴴ * (CFC.sqrt σ * (Φ.kraus a)ᴴ))
        = Φ.kraus a * (CFC.sqrt σ * ((U * Uᴴ) * CFC.sqrt σ)) * (Φ.kraus a)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Φ.kraus a * σ * (Φ.kraus a)ᴴ := by
          rw [hUU, Matrix.one_mul, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have htr : RCLike.re ((blockRow M)ᴴ * blockRow N).trace = Real.sqrt (fidelity ρ σ) := by
    have htr_c : ((blockRow M)ᴴ * blockRow N).trace =
        (U * (CFC.sqrt ρ * CFC.sqrt σ)).trace := by
      rw [trace_conjTranspose_blockRow_mul]
      have hterm (a : α) : (M a)ᴴ * N a =
          CFC.sqrt ρ * ((Φ.kraus a)ᴴ * Φ.kraus a) * (CFC.sqrt σ * U) := by
        dsimp [M, N]; rw [Matrix.conjTranspose_mul, hS.eq]; simp only [Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        Φ.sum_conjTranspose_mul_eq_one, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (CFC.sqrt ρ * CFC.sqrt σ), Matrix.mul_assoc]
    rw [htr_c, ← hPU.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨U, hU⟩,
      sqrt_fidelity_eq_traceNorm hρ hσ]
  calc Real.sqrt (fidelity ρ σ)
      = RCLike.re ((blockRow M)ᴴ * blockRow N).trace := htr.symm
    _ ≤ ((blockRow M)ᴴ * blockRow N).traceNorm := Matrix.re_trace_le_traceNorm _
    _ = Real.sqrt (fidelity (Φ.apply ρ) (Φ.apply σ)) := by
        rw [traceNorm_conjTranspose_mul_eq_sqrt_fidelity, hMM, hNN]

/-- **Data-processing monotonicity of fidelity under Kraus channels**:
`F(ρ, σ) ≤ F(Φ(ρ), Φ(σ))` for positive-semidefinite `ρ, σ`. -/
theorem fidelity_krausChannel_ge {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] (Φ : KrausChannel ι κ α)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity (Φ.apply ρ) (Φ.apply σ) := by
  rw [← Real.sq_sqrt (fidelity_nonneg ρ σ), ← Real.sq_sqrt (fidelity_nonneg (Φ.apply ρ) _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_fidelity_krausChannel_ge Φ hρ hσ) 2

/-- **Choi–Kraus representation theorem**: every finite-dimensional `IsCPTP` linear map admits a
Kraus operator representation `KrausChannel ι κ (Fin (Fintype.card ι) × κ)`. -/
theorem IsCPTP.exists_krausChannel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ) :
    ∃ K : KrausChannel ι κ (Fin (Fintype.card ι) × κ), Φ = K.toLinearMap := by
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let Ω : EuclideanSpace ℂ (Fin N × ι) :=
    WithLp.toLp 2 fun p ↦ if e p.1 = p.2 then (1 : ℂ) else 0
  have hsub (r₁ r₂ : Fin N) :
      (pureStateMat Ω).submatrix (r₁, ·) (r₂, ·) = Matrix.single (e r₁) (e r₂) (1 : ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply, pureStateMat_apply, Ω, Matrix.single]
    split_ifs <;> simp_all
  let C : Matrix (Fin N × κ) (Fin N × κ) ℂ := ancillaLift (Fin N) Φ (pureStateMat Ω)
  have hC : C.PosSemidef := (isCPTP_def Φ).mp hΦ |>.1 (Fin N) (pureStateMat Ω)
    (posSemidef_pureStateMat Ω)
  let S : Matrix (Fin N × κ) (Fin N × κ) ℂ := CFC.sqrt C
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hSS : S * Sᴴ = C := by rw [hS.eq, CFC.sqrt_mul_sqrt_self C hC.nonneg]
  let krausOp : Fin N × κ → Matrix κ ι ℂ := fun α ↦ Matrix.of fun k i ↦ S (e.symm i, k) α
  have hbasis (i j : ι) (k₁ k₂ : κ) :
      Φ (Matrix.single i j (1 : ℂ)) k₁ k₂ =
        (∑ α : Fin N × κ, krausOp α * Matrix.single i j (1 : ℂ) * (krausOp α)ᴴ) k₁ k₂ := by
    have hC_apply : C (e.symm i, k₁) (e.symm j, k₂) = Φ (Matrix.single i j (1 : ℂ)) k₁ k₂ := by
      simp [C, ancillaLift_def, hsub]
    rw [← hC_apply, ← hSS, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausOp, Matrix.of_apply,
      Matrix.single]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro y _ hy; simp [hy.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsingle (i j : ι) (c : ℂ) : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
    ext a b; simp [Matrix.single]
  have happly (ρ : Matrix ι ι ℂ) :
      Φ ρ = ∑ α : Fin N × κ, krausOp α * ρ * (krausOp α)ᴴ := by
    have hρ : ρ = ∑ i : ι, ∑ j : ι, ρ i j • Matrix.single i j (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsingle i j (ρ i j)
    have hk_exp (α : Fin N × κ) (k₁ k₂ : κ) :
        (krausOp α * ρ * (krausOp α)ᴴ) k₁ k₂ =
          ∑ i : ι, ∑ j : ι, ρ i j *
            (krausOp α * Matrix.single i j (1 : ℂ) * (krausOp α)ᴴ) k₁ k₂ := by
      conv_lhs => rw [hρ]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [hρ]
    simp only [map_sum, map_smul]
    ext k₁ k₂
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hbasis, Matrix.sum_apply, hk_exp]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have htp : ∑ α : Fin N × κ, (krausOp α)ᴴ * krausOp α = 1 := by
    ext i j
    have htr_single (M : Matrix ι ι ℂ) : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hri : ¬(j = s ∧ i = r) := fun h ↦ hr h.2.symm
        simp [hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← htr_single (∑ α, (krausOp α)ᴴ * krausOp α), ← htr_single 1, Matrix.one_mul,
      ← (isCPTP_def Φ).mp hΦ |>.2 (Matrix.single j i 1), happly, Matrix.trace_sum,
      Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.trace_mul_cycle (krausOp α) (Matrix.single j i 1) (krausOp α)ᴴ, Matrix.mul_assoc]
  refine ⟨⟨krausOp, htp⟩, ?_⟩
  ext ρ k₁ k₂
  rw [KrausChannel.toLinearMap_apply, KrausChannel.apply_def, happly]

/-- **Data-processing monotonicity of fidelity under arbitrary `IsCPTP` quantum channels**:
`F(ρ, σ) ≤ F(Φ(ρ), Φ(σ))` for positive-semidefinite `ρ, σ`. -/
theorem fidelity_isCPTP_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity (Φ ρ) (Φ σ) := by
  obtain ⟨K, rfl⟩ := hΦ.exists_krausChannel
  simpa only [KrausChannel.toLinearMap_apply] using fidelity_krausChannel_ge K hρ hσ

/-- Monotonicity of fidelity under right partial trace `Tr_B`. -/
theorem fidelity_partialTraceRight_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity ρ.partialTraceRight σ.partialTraceRight := by
  let K : KrausChannel (ι × κ) ι κ :=
    { kraus k := Matrix.of fun i p ↦ if i = p.1 ∧ k = p.2 then 1 else 0
      sum_conjTranspose_mul_eq_one := by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single k₁]
        · rw [Finset.sum_eq_single i₁]
          · split_ifs <;> simp_all
          · intro x _ hx; simp [hx]
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        · intro k _ hk; simp [hk]
        · intro hk; exact absurd (Finset.mem_univ k₁) hk }
  have hK (M : Matrix (ι × κ) (ι × κ) ℂ) : K.apply M = M.partialTraceRight := by
    rw [KrausChannel.apply_def]
    ext i j
    simp only [K, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.partialTraceRight_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro x _ hx; simp [hx.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro y _ hy; simp [hy.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro x _ hx; simp [hx.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hK ρ, ← hK σ]
  exact fidelity_krausChannel_ge K hρ hσ

/-- Monotonicity of fidelity under left partial trace `Tr_A`. -/
theorem fidelity_partialTraceLeft_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity ρ.partialTraceLeft σ.partialTraceLeft := by
  let K : KrausChannel (ι × κ) κ ι :=
    { kraus i := Matrix.of fun k p ↦ if i = p.1 ∧ k = p.2 then 1 else 0
      sum_conjTranspose_mul_eq_one := by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single k₁]
          · split_ifs <;> simp_all
          · intro y _ hy; simp [hy]
          · intro hk; exact absurd (Finset.mem_univ k₁) hk
        · intro i _ hi; simp [hi]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi }
  have hK (M : Matrix (ι × κ) (ι × κ) ℂ) : K.apply M = M.partialTraceLeft := by
    rw [KrausChannel.apply_def]
    ext k₁ k₂
    simp only [K, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k₂]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single k₁]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact absurd (Finset.mem_univ k₁) hk
        · intro x _ hx; simp [hx.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro y _ hy; simp [hy.symm]
      · intro hk; exact absurd (Finset.mem_univ k₂) hk
    · intro x _ hx; simp [hx.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [← hK ρ, ← hK σ]
  exact fidelity_krausChannel_ge K hρ hσ

/-- Contractivity of Bures distance `buresDist` under any cross-system `IsCPTP` quantum channel. -/
theorem buresDist_isCPTP_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    buresDist (Φ ρ) (Φ σ) ≤ buresDist ρ σ := by
  rw [buresDist_def, buresDist_def]
  exact Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt (fidelity_isCPTP_ge hΦ hρ hσ)])

private def matToVec {ι : Type*} (M : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p ↦ M p.1 p.2

private lemma inner_matToVec {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) :
    ⟪matToVec M, matToVec N⟫_ℂ = (Mᴴ * N).trace := by
  simp only [matToVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma partialTraceRight_pureStateMat_matToVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (pureStateMat (matToVec M)).partialTraceRight = M * Mᴴ := by
  ext i j
  simp [matToVec, Matrix.partialTraceRight_apply, pureStateMat_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

private lemma norm_sq_matToVec_eq_one {ι : Type*} [Fintype ι] {M ρ : Matrix ι ι ℂ}
    (hMM : M * Mᴴ = ρ) (hρ : ρ.IsDensityMatrix) : ‖matToVec M‖ ^ 2 = 1 := by
  have h1 := congrArg RCLike.re (inner_matToVec M M)
  rw [inner_self_eq_norm_sq_to_K, Matrix.trace_mul_comm, hMM, hρ.re_trace, ← map_pow,
    RCLike.ofReal_re] at h1
  exact h1

private lemma traceDist_le_sqrt_one_sub_fidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    traceDist ρ σ ≤ Real.sqrt (1 - fidelity ρ σ) := by
  obtain ⟨U, hU, hPU⟩ := Matrix.exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt σ)
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  let A : Matrix ι ι ℂ := CFC.sqrt ρ
  let B : Matrix ι ι ℂ := CFC.sqrt σ * U
  have hAA : A * Aᴴ = ρ := by
    dsimp [A]; rw [hS.eq, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
  have hBB : B * Bᴴ = σ := by
    dsimp [B]; rw [Matrix.conjTranspose_mul, hT.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
  have hnormA : ‖matToVec A‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      ((norm_sq_matToVec_eq_one hAA hρ).trans (by norm_num))
  have hnormB : ‖matToVec B‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      ((norm_sq_matToVec_eq_one hBB hσ).trans (by norm_num))
  have hf_le : fidelity ρ σ ≤ ‖⟪matToVec A, matToVec B⟫_ℂ‖ ^ 2 := by
    have hinner : ⟪matToVec A, matToVec B⟫_ℂ = (U * (CFC.sqrt ρ * CFC.sqrt σ)).trace := by
      rw [inner_matToVec]; dsimp [A, B]
      rw [hS.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt ρ * CFC.sqrt σ)]
    have hsqrt_le : Real.sqrt (fidelity ρ σ) ≤ ‖⟪matToVec A, matToVec B⟫_ℂ‖ := by
      calc Real.sqrt (fidelity ρ σ)
          = RCLike.re (U * (CFC.sqrt ρ * CFC.sqrt σ)).trace := by
            rw [← hPU.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨U, hU⟩,
              sqrt_fidelity_eq_traceNorm hρ.posSemidef hσ.posSemidef]
        _ = RCLike.re ⟪matToVec A, matToVec B⟫_ℂ := by rw [hinner]
        _ ≤ ‖⟪matToVec A, matToVec B⟫_ℂ‖ := RCLike.re_le_norm _
    rw [← Real.sq_sqrt (fidelity_nonneg ρ σ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  calc traceDist ρ σ
      = traceDist (pureStateMat (matToVec A)).partialTraceRight
          (pureStateMat (matToVec B)).partialTraceRight := by
        rw [partialTraceRight_pureStateMat_matToVec, partialTraceRight_pureStateMat_matToVec,
          hAA, hBB]
    _ ≤ traceDist (pureStateMat (matToVec A)) (pureStateMat (matToVec B)) :=
        traceDist_partialTraceRight_le _ _
    _ = Real.sqrt (1 - ‖⟪matToVec A, matToVec B⟫_ℂ‖ ^ 2) := traceDist_pureStateMat hnormA hnormB
    _ ≤ Real.sqrt (1 - fidelity ρ σ) := Real.sqrt_le_sqrt (by linarith)

private lemma posSemidef_re_diag_nonneg {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) : 0 ≤ RCLike.re (M i i) := by
  cases nonempty_fintype ι
  classical
  have hdot := hM.dotProduct_mulVec_nonneg (Pi.single i 1)
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ M *ᵥ Pi.single i 1 = M i i := by
    simp only [dotProduct, Matrix.mulVec_single, Pi.star_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [hx]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heq] at hdot
  exact (Complex.nonneg_iff.mp hdot).1

private lemma one_sub_sqrt_fidelity_le_traceDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - Real.sqrt (fidelity ρ σ) ≤ traceDist ρ σ := by
  let A : Matrix ι ι ℂ := CFC.sqrt ρ
  let B : Matrix ι ι ℂ := CFC.sqrt σ
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hAA : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hBB : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  let X : Matrix ι ι ℂ := A - B
  have hX : X.IsHermitian := hA.isHermitian.sub hB.isHermitian
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  let d : ι → ℝ := hX.eigenvalues
  have hUU1 : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2
  have hUU2 : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2
  have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hX.spectral_theorem
  let sgn : ι → ℂ := fun i ↦ if 0 ≤ d i then 1 else -1
  let W : Matrix ι ι ℂ := U * Matrix.diagonal sgn * Uᴴ
  have hsgn_conj : (Matrix.diagonal sgn)ᴴ = Matrix.diagonal sgn := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, sgn]
      split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hsgn_sq : Matrix.diagonal sgn * Matrix.diagonal sgn = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; dsimp [sgn]; split_ifs <;> norm_num
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hWH : Wᴴ = W := by simp [W, Matrix.conjTranspose_mul, hsgn_conj, Matrix.mul_assoc]
    rw [hWH]
    calc (U * Matrix.diagonal sgn * Uᴴ) * (U * Matrix.diagonal sgn * Uᴴ)
        = U * (Matrix.diagonal sgn * ((Uᴴ * U) * Matrix.diagonal sgn)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU2, Matrix.one_mul, hsgn_sq, Matrix.mul_one, hUU1]
  let A' : Matrix ι ι ℂ := Uᴴ * A * U
  let B' : Matrix ι ι ℂ := Uᴴ * B * U
  have hA' : A'.PosSemidef := by
    simpa only [A', Matrix.conjTranspose_conjTranspose] using hA.mul_mul_conjTranspose_same Uᴴ
  have hB' : B'.PosSemidef := by
    simpa only [B', Matrix.conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same Uᴴ
  have hD_sub : A' - B' = Matrix.diagonal (RCLike.ofReal ∘ d) := by
    calc Uᴴ * A * U - Uᴴ * B * U
        = Uᴴ * X * U := by simp only [X, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ d) := by rw [hUU2, Matrix.one_mul, Matrix.mul_one]
  have htrW : 2 * RCLike.re (W * (ρ - σ)).trace =
      2 * ∑ i : ι, |d i| * (RCLike.re (A' i i) + RCLike.re (B' i i)) := by
    have hρσ : Uᴴ * (ρ - σ) * U = A' * A' - B' * B' := by
      have h1 : Uᴴ * (A * A) * U = A' * A' := by
        dsimp [A']
        calc Uᴴ * (A * A) * U = Uᴴ * (A * ((U * Uᴴ) * A)) * U := by rw [hUU1, Matrix.one_mul]
          _ = (Uᴴ * A * U) * (Uᴴ * A * U) := by simp only [Matrix.mul_assoc]
      have h2 : Uᴴ * (B * B) * U = B' * B' := by
        dsimp [B']
        calc Uᴴ * (B * B) * U = Uᴴ * (B * ((U * Uᴴ) * B)) * U := by rw [hUU1, Matrix.one_mul]
          _ = (Uᴴ * B * U) * (Uᴴ * B * U) := by simp only [Matrix.mul_assoc]
      rw [← hAA, ← hBB, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    have hanticomm : (2 : ℂ) • (A' * A' - B' * B') =
        (A' - B') * (A' + B') + (A' + B') * (A' - B') := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]
      ext i j; simp; ring
    have hsgnD : Matrix.diagonal sgn * Matrix.diagonal (RCLike.ofReal ∘ d) =
        Matrix.diagonal (fun i ↦ Complex.ofReal |d i|) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; dsimp [sgn]
      split_ifs with hi
      · simp [abs_of_nonneg hi]
      · simp [abs_of_neg (lt_of_not_ge hi)]
    have hDsgn : Matrix.diagonal (RCLike.ofReal ∘ d) * Matrix.diagonal sgn =
        Matrix.diagonal (fun i ↦ Complex.ofReal |d i|) := by
      rw [Matrix.diagonal_mul_diagonal, ← hsgnD, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    have hc : (2 : ℂ) * (W * (ρ - σ)).trace =
        (2 : ℂ) * ∑ i : ι, Complex.ofReal |d i| * (A' i i + B' i i) := by
      have hw1 : (W * (ρ - σ)).trace = (Matrix.diagonal sgn * (A' * A' - B' * B')).trace := by
        have hw0 : W * (ρ - σ) = U * (Matrix.diagonal sgn * Uᴴ * (ρ - σ)) := by
          dsimp [W]; simp only [Matrix.mul_assoc]
        rw [hw0, Matrix.trace_mul_comm U]
        have hassoc : Matrix.diagonal sgn * Uᴴ * (ρ - σ) * U =
            Matrix.diagonal sgn * (Uᴴ * (ρ - σ) * U) := by simp only [Matrix.mul_assoc]
        rw [hassoc, hρσ]
      rw [hw1, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hanticomm, hD_sub,
        Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hsgnD,
        Matrix.trace_mul_comm (Matrix.diagonal sgn) ((A' + B') * _),
        Matrix.mul_assoc (A' + B'), hDsgn,
        Matrix.trace_mul_comm (A' + B') (Matrix.diagonal _),
        ← two_mul, Matrix.trace]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.diagonal_mul]
    have hre := congrArg RCLike.re hc
    simpa [Complex.mul_re, map_sum] using hre
  have hdiag_ge : ∑ i : ι, d i ^ 2 ≤
      ∑ i : ι, |d i| * (RCLike.re (A' i i) + RCLike.re (B' i i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ha0 := posSemidef_re_diag_nonneg hA' i
    have hb0 := posSemidef_re_diag_nonneg hB' i
    have hab : RCLike.re (A' i i) - RCLike.re (B' i i) = d i := by
      simpa using congrArg RCLike.re (congrFun (congrFun hD_sub i) i)
    rcases le_total 0 (d i) with hi | hi <;> [rw [abs_of_nonneg hi]; rw [abs_of_nonpos hi]] <;>
      nlinarith
  have hsum_sq : ∑ i : ι, d i ^ 2 = 2 - 2 * RCLike.re (A * B).trace := by
    have hX2 : (X * X).trace = ∑ i : ι, Complex.ofReal (d i ^ 2) := by
      have h1 : ((A' - B') * (A' - B')).trace = (X * X).trace := by
        have hm : (A' - B') * (A' - B') = Uᴴ * (X * X) * U := by
          have hs : A' - B' = Uᴴ * X * U := by simp [A', B', X, Matrix.mul_sub, Matrix.sub_mul]
          rw [hs]
          calc (Uᴴ * X * U) * (Uᴴ * X * U)
              = Uᴴ * (X * ((U * Uᴴ) * X)) * U := by simp only [Matrix.mul_assoc]
            _ = Uᴴ * (X * X) * U := by rw [hUU1, Matrix.one_mul]
        rw [hm, Matrix.trace_mul_comm (Uᴴ * (X * X)) U, ← Matrix.mul_assoc U Uᴴ,
          hUU1, Matrix.one_mul]
      rw [← h1, hD_sub, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    have hexp : (X * X).trace = ρ.trace + σ.trace - 2 * (A * B).trace := by
      dsimp [X]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, hBB,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
      ring
    have hre := congrArg RCLike.re (hX2.symm.trans hexp)
    simp only [map_sum, map_sub, map_add, hρ.re_trace, hσ.re_trace, RCLike.re_to_complex,
      Complex.ofReal_re] at hre
    have hre' : ∑ i : ι, d i ^ 2 = 1 + 1 - 2 * RCLike.re (A * B).trace := by
      simpa [Complex.mul_re, ← RCLike.re_to_complex] using hre
    linarith
  have htn_le : RCLike.re (W * (ρ - σ)).trace ≤ 2 * traceDist ρ σ := by
    rw [traceDist_def]
    linarith [Matrix.re_trace_unitary_mul_le_traceNorm (ρ - σ) hW]
  have hf_ge : RCLike.re (A * B).trace ≤ Real.sqrt (fidelity ρ σ) := by
    rw [sqrt_fidelity_eq_traceNorm hρ.posSemidef hσ.posSemidef]
    exact Matrix.re_trace_le_traceNorm (A * B)
  linarith

/-- **Fuchs–van de Graaf inequalities** (`main.tex`, lines 490–495): for any density matrices
`ρ, σ : Matrix ι ι ℂ`, `1 - √F(ρ, σ) ≤ D_tr(ρ, σ) ≤ √(1 - F(ρ, σ))`. -/
theorem fuchs_van_de_graaf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - Real.sqrt (fidelity ρ σ) ≤ traceDist ρ σ ∧
      traceDist ρ σ ≤ Real.sqrt (1 - fidelity ρ σ) :=
  ⟨one_sub_sqrt_fidelity_le_traceDist hρ hσ, traceDist_le_sqrt_one_sub_fidelity hρ hσ⟩

/-- Identity of indiscernibles for mixed-state Bures distance on density matrices:
`buresDist ρ σ = 0 ↔ ρ = σ`. -/
theorem buresDist_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    buresDist ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact buresDist_self hρ⟩
  have hf1 : Real.sqrt (fidelity ρ σ) ≤ 1 := Real.sqrt_le_one.mpr (fidelity_le_one hρ hσ)
  rw [buresDist_def, Real.sqrt_eq_zero (by linarith)] at h0
  have hsf : Real.sqrt (fidelity ρ σ) = 1 := by linarith
  have hf_eq1 : fidelity ρ σ = 1 := by
    rw [← Real.sq_sqrt (fidelity_nonneg ρ σ), hsf, one_pow]
  have htd_le := (fuchs_van_de_graaf hρ hσ).2
  rw [hf_eq1, sub_self, Real.sqrt_zero] at htd_le
  exact traceDist_eq_zero_iff.mp (le_antisymm htd_le (traceDist_nonneg ρ σ))

/-- Triangle inequality for mixed-state Bures distance on density matrices:
`buresDist ρ τ ≤ buresDist ρ σ + buresDist σ τ`. -/
theorem buresDist_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ τ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) :
    buresDist ρ τ ≤ buresDist ρ σ + buresDist σ τ := by
  obtain ⟨U, hU, hPU⟩ := Matrix.exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt σ)
  obtain ⟨V, hV, hPV⟩ := Matrix.exists_unitary_mul_posSemidef (CFC.sqrt σ * CFC.sqrt τ)
  have hSρ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hSσ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hSτ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hVV : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV
  let X : Matrix ι ι ℂ := CFC.sqrt ρ * Uᴴ
  let Y : Matrix ι ι ℂ := CFC.sqrt σ
  let Z : Matrix ι ι ℂ := CFC.sqrt τ * V
  have hXX : X * Xᴴ = ρ := by
    dsimp [X]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSρ.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
  have hYY : Y * Yᴴ = σ := by
    dsimp [Y]; rw [hSσ.eq, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
  have hZZ : Z * Zᴴ = τ := by
    dsimp [Z]; rw [Matrix.conjTranspose_mul, hSτ.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ, hVV, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg]
  have hnormX := norm_sq_matToVec_eq_one hXX hρ
  have hnormY := norm_sq_matToVec_eq_one hYY hσ
  have hnormZ := norm_sq_matToVec_eq_one hZZ hτ
  have hXY : RCLike.re ⟪matToVec X, matToVec Y⟫_ℂ = Real.sqrt (fidelity ρ σ) := by
    have htr : ⟪matToVec X, matToVec Y⟫_ℂ = (U * (CFC.sqrt ρ * CFC.sqrt σ)).trace := by
      rw [inner_matToVec]; dsimp [X, Y]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSρ.eq, Matrix.mul_assoc]
    rw [htr, ← hPU.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨U, hU⟩,
      sqrt_fidelity_eq_traceNorm hρ.posSemidef hσ.posSemidef]
  have hYZ : RCLike.re ⟪matToVec Y, matToVec Z⟫_ℂ = Real.sqrt (fidelity σ τ) := by
    have htr : ⟪matToVec Y, matToVec Z⟫_ℂ = (V * (CFC.sqrt σ * CFC.sqrt τ)).trace := by
      rw [inner_matToVec]; dsimp [Y, Z]
      rw [hSσ.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt σ * CFC.sqrt τ) V]
    rw [htr, ← hPV.traceNorm_eq_re_trace, Matrix.traceNorm_unitary_mul ⟨V, hV⟩,
      sqrt_fidelity_eq_traceNorm hσ.posSemidef hτ.posSemidef]
  have hXZ : RCLike.re ⟪matToVec X, matToVec Z⟫_ℂ ≤ Real.sqrt (fidelity ρ τ) := by
    rw [inner_matToVec]
    calc RCLike.re (Xᴴ * Z).trace
        ≤ (Xᴴ * Z).traceNorm := Matrix.re_trace_le_traceNorm _
      _ = Real.sqrt (fidelity ρ τ) := by
          rw [traceNorm_conjTranspose_mul_eq_sqrt_fidelity, hXX, hZZ]
  have hdXY : buresDist ρ σ = ‖matToVec X - matToVec Y‖ := by
    have hsq : ‖matToVec X - matToVec Y‖ ^ 2 = 2 * (1 - Real.sqrt (fidelity ρ σ)) := by
      rw [norm_sub_sq (𝕜 := ℂ), hnormX, hnormY, hXY]; ring
    rw [buresDist_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdYZ : buresDist σ τ = ‖matToVec Y - matToVec Z‖ := by
    have hsq : ‖matToVec Y - matToVec Z‖ ^ 2 = 2 * (1 - Real.sqrt (fidelity σ τ)) := by
      rw [norm_sub_sq (𝕜 := ℂ), hnormY, hnormZ, hYZ]; ring
    rw [buresDist_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdXZ : buresDist ρ τ ≤ ‖matToVec X - matToVec Z‖ := by
    have hsq : 2 * (1 - Real.sqrt (fidelity ρ τ)) ≤ ‖matToVec X - matToVec Z‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hnormX, hnormZ]; linarith
    rw [buresDist_def, ← Real.sqrt_sq (norm_nonneg (matToVec X - matToVec Z))]
    exact Real.sqrt_le_sqrt hsq
  calc buresDist ρ τ ≤ ‖matToVec X - matToVec Z‖ := hdXZ
    _ ≤ ‖matToVec X - matToVec Y‖ + ‖matToVec Y - matToVec Z‖ := by
        simpa only [dist_eq_norm] using dist_triangle (matToVec X) (matToVec Y) (matToVec Z)
    _ = buresDist ρ σ + buresDist σ τ := by rw [hdXY, hdYZ]

/-- Mixed-state Bures distance `buresDist` is a monotone quantum metric on density matrices. -/
theorem isMonotoneQuantumMetric_buresDist {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsMonotoneQuantumMetric (buresDist (ι := ι)) :=
  ⟨⟨fun ρ σ _ _ ↦ buresDist_nonneg ρ σ,
    fun _ _ hρ hσ ↦ buresDist_comm hρ.posSemidef hσ.posSemidef,
    fun _ _ hρ hσ ↦ buresDist_eq_zero_iff hρ hσ,
    fun _ _ _ hρ hσ hτ ↦ buresDist_triangle hρ hσ hτ⟩,
    fun _ hΦ _ _ hρ hσ ↦ buresDist_isCPTP_le hΦ hρ.posSemidef hσ.posSemidef⟩

end CPTPFidelityAndFuchsVanDeGraaf

end Papers.arxiv_2603_00406
