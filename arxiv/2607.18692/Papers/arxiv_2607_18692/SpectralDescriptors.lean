module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18692.WeightedChainHodge
public import TauCeti.Analysis.Matrix.Entropy

/-!
# Spectral Descriptors, Heat Traces, and Spectral Entropy

Formalization of the static spectral descriptors in Section 5 ("Spectral Descriptors and
Implementation") of Chen and Wilcox (*Geometry-Induced Hodge Stars on Rips and Dowker--Rips
Complexes*, `arXiv:2607.18692`), developing ascending weighted Hodge Laplacian spectra, zero
multiplicity, spectral gaps, first nonzero eigenvalues, heat traces and their large-time
Betti-number limits, Gibbs density operators, and spectral (von Neumann) entropy.

## Main declarations

- **Ascending spectrum, zero multiplicity, spectral gaps, and first nonzero eigenvalue**:
  `laplacianEigenvalues`, `laplacianEigenvalues_congr_inst`, `monotone_laplacianEigenvalues`,
  `laplacianEigenvalues_nonneg`, `chainLaplacianMatrix_isWeightedSelfAdjoint`,
  `chainLaplacianMatrix_weightedPosSemidef`, `mem_spectrum_symChainLaplacianMatrix_iff`,
  `mem_spectrum_chainLaplacianMatrix_iff`, `card_filter_laplacianEigenvalues_eq_zero`,
  `laplacianEigenvalues_eq_zero_of_lt_bettiNumber`,
  `laplacianEigenvalues_pos_of_bettiNumber_le`, `eigenvalueGap`, `firstNonzeroEigenvalue`,
  `firstNonzeroEigenvalue_pos`, `firstNonzeroEigenvalue_le_of_pos`.
- **Heat trace and asymptotic Betti recovery**:
  `heatTrace`, `heatTrace_eq_sum`, `heatTrace_zero`, `antitone_heatTrace`,
  `tendsto_heatTrace_atTop`.
- **Gibbs density operator and spectral entropy**:
  `gibbsDensityMatrix`, `gibbsProb`, `spectralEntropy`, `isHermitian_gibbsDensityMatrix`,
  `posSemidef_gibbsDensityMatrix`, `trace_gibbsDensityMatrix_eq_one`, `sum_gibbsProb_eq_one`,
  `spectralEntropy_eq_sum_negMulLog`, `spectralEntropy_eq_neg_sum_mul_log`,
  `spectralEntropy_nonneg`, `spectralEntropy_le_log_card`, `spectralEntropy_le_log_faceCount`.

## Source correspondence

- `paper_hodge_star.tex`, Section 5 (`\label{sec:descriptors}`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix InnerProductSpace MatrixOrder

namespace Papers.arxiv_2607_18692

open AbstractSimplicialComplex

/-! ### 1. Ascending spectrum, zero multiplicity, gaps, and first nonzero eigenvalue -/

section AscendingSpectrum

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

private theorem diagMetricMatrix_mul_chainLaplacianMatrix_eq
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] :
    diagMetricMatrix K w k * chainLaplacianMatrix K w k =
      diagSqrtMetricMatrix K w k * symChainLaplacianMatrix K w k *
        diagSqrtMetricMatrix K w k := by
  classical
  have hsq :
      diagSqrtMetricMatrix K w k * diagSqrtMetricMatrix K w k = diagMetricMatrix K w k := by
    rw [diagSqrtMetricMatrix_eq K, diagMetricMatrix_eq K, Matrix.diagonal_mul_diagonal]
    congr 1; ext σ; exact Real.mul_self_sqrt (hw k σ).le
  have hid : diagSqrtInvMetricMatrix K w k * diagSqrtMetricMatrix K w k = 1 := by
    rw [diagSqrtInvMetricMatrix_eq K, diagSqrtMetricMatrix_eq K, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with σ
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw k σ)).ne'
  rw [symChainLaplacianMatrix_eq_conj K hw k, Matrix.mul_assoc _ _ (diagSqrtMetricMatrix K w k),
    Matrix.mul_assoc (diagSqrtMetricMatrix K w k * chainLaplacianMatrix K w k), hid,
    Matrix.mul_one, ← Matrix.mul_assoc, hsq]

/-- `L_k^W` is self-adjoint with respect to the `W_k`-weighted inner product for positive `w`. -/
theorem chainLaplacianMatrix_isWeightedSelfAdjoint
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] (α β : K.RealizationCell k → ℝ) :
    cochainInner (diagMetricMatrix K w k) (chainLaplacianMatrix K w k *ᵥ α) β =
      cochainInner (diagMetricMatrix K w k) α (chainLaplacianMatrix K w k *ᵥ β) := by
  classical
  have hL := diagMetricMatrix_mul_chainLaplacianMatrix_eq K hw k
  have hS : (symChainLaplacianMatrix K w k)ᵀ = symChainLaplacianMatrix K w k :=
    isHermitian_symChainLaplacianMatrix K w k
  have hdiag : (diagSqrtMetricMatrix K w k)ᵀ = diagSqrtMetricMatrix K w k := by
    rw [diagSqrtMetricMatrix_eq K, Matrix.diagonal_transpose]
  have hsa (x y : K.RealizationCell k → ℝ) :
      x ⬝ᵥ ((diagMetricMatrix K w k * chainLaplacianMatrix K w k) *ᵥ y) =
        (diagSqrtMetricMatrix K w k *ᵥ x) ⬝ᵥ
          (symChainLaplacianMatrix K w k *ᵥ (diagSqrtMetricMatrix K w k *ᵥ y)) := by
    rw [hL, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdiag]
  rw [cochainInner_comm (posDef_diagMetricMatrix K w hw k).isHermitian, cochainInner_def,
    cochainInner_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsa β α, hsa α β,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

/-- `L_k^W` is positive semidefinite in the `W_k`-weighted inner product for positive `w`. -/
theorem chainLaplacianMatrix_weightedPosSemidef
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] (α : K.RealizationCell k → ℝ) :
    0 ≤ cochainInner (diagMetricMatrix K w k) α (chainLaplacianMatrix K w k *ᵥ α) := by
  classical
  have hpsd := (posSemidef_symChainLaplacianMatrix K hw k).dotProduct_mulVec_nonneg
    (diagSqrtMetricMatrix K w k *ᵥ α)
  have hdiag : (diagSqrtMetricMatrix K w k)ᵀ = diagSqrtMetricMatrix K w k := by
    rw [diagSqrtMetricMatrix_eq K, Matrix.diagonal_transpose]
  have hsq : cochainInner (diagMetricMatrix K w k) α (chainLaplacianMatrix K w k *ᵥ α) =
      (diagSqrtMetricMatrix K w k *ᵥ α) ⬝ᵥ
        (symChainLaplacianMatrix K w k *ᵥ (diagSqrtMetricMatrix K w k *ᵥ α)) := by
    rw [cochainInner_def, Matrix.mulVec_mulVec, diagMetricMatrix_mul_chainLaplacianMatrix_eq K hw k,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdiag]
  rw [hsq]
  simpa only [star_trivial] using hpsd

/-- Ascending enumeration `λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{N - 1}` of the eigenvalues of the symmetric
weighted `k`-th Hodge Laplacian `\widehat{\Delta}_k^W` on `K`. -/
def laplacianEigenvalues (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    Fin (Fintype.card (K.RealizationCell k)) → ℝ :=
  fun i ↦ (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀ i.rev

/-- Definitional equation for `laplacianEigenvalues`. -/
theorem laplacianEigenvalues_def (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    laplacianEigenvalues K w k =
      fun i ↦ (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀ i.rev :=
  rfl

/-- Evaluation formula for `laplacianEigenvalues`. -/
@[simp]
theorem laplacianEigenvalues_apply (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (i : Fin (Fintype.card (K.RealizationCell k))) :
    laplacianEigenvalues K w k i =
      (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀ i.rev :=
  rfl

private def cellRevEquiv (k : ℕ) [Fintype (K.RealizationCell k)] :
    Fin (Fintype.card (K.RealizationCell k)) ≃ K.RealizationCell k :=
  Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem laplacianEigenvalues_eq_eigenvalues (w : ∀ k : ℕ, K.RealizationCell k → ℝ)
    (k : ℕ) [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (i : Fin (Fintype.card (K.RealizationCell k))) :
    laplacianEigenvalues K w k i =
      (isHermitian_symChainLaplacianMatrix K w k).eigenvalues (cellRevEquiv K k i) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (K.RealizationCell k)))
  change _ = (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀ (e.symm (e i.rev))
  rw [e.symm_apply_apply]
  rfl

/-- `laplacianEigenvalues` is independent of the choice of `Fintype` and `DecidableEq`
instances on `K.RealizationCell k`. -/
theorem laplacianEigenvalues_congr_inst (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    (inst1 inst2 : Fintype (K.RealizationCell k))
    (dec1 dec2 : DecidableEq (K.RealizationCell k))
    {j : ℕ} (hj1 : j < @Fintype.card (K.RealizationCell k) inst1)
    (hj2 : j < @Fintype.card (K.RealizationCell k) inst2) :
    @laplacianEigenvalues ι _ K _ w k inst1 dec1 ⟨j, hj1⟩ =
      @laplacianEigenvalues ι _ K _ w k inst2 dec2 ⟨j, hj2⟩ := by
  cases Subsingleton.elim inst1 inst2
  have hdec : dec1 = dec2 := funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  cases hdec
  rfl

/-- The eigenvalue enumeration `laplacianEigenvalues K w k` is nondecreasing. -/
theorem monotone_laplacianEigenvalues (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    Monotone (laplacianEigenvalues K w k) := fun _ _ hij ↦
  (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every Laplacian eigenvalue is nonnegative when the simplicial weight family `w` is positive. -/
theorem laplacianEigenvalues_nonneg {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (i : Fin (Fintype.card (K.RealizationCell k))) :
    0 ≤ laplacianEigenvalues K w k i := by
  rw [laplacianEigenvalues_eq_eigenvalues K w k i]
  exact (posSemidef_symChainLaplacianMatrix K hw k).eigenvalues_nonneg _

/-- Membership in the real spectrum of `\widehat{\Delta}_k^W` is equivalent to appearing in the
ascending eigenvalue list `laplacianEigenvalues K w k`. -/
theorem mem_spectrum_symChainLaplacianMatrix_iff (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] {μ : ℝ} :
    μ ∈ spectrum ℝ (symChainLaplacianMatrix K w k) ↔
      ∃ i : Fin (Fintype.card (K.RealizationCell k)), laplacianEigenvalues K w k i = μ := by
  rw [(isHermitian_symChainLaplacianMatrix K w k).spectrum_real_eq_range_eigenvalues]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨(cellRevEquiv K k).symm c, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨cellRevEquiv K k i, ?_⟩⟩
  · rw [laplacianEigenvalues_eq_eigenvalues K, Equiv.apply_symm_apply, hc]
  · rw [← laplacianEigenvalues_eq_eigenvalues K, hi]

/-- Membership in the real spectrum of `L_k^W` is equivalent to appearing in the ascending
eigenvalue list `laplacianEigenvalues K w k` for any positive weight family `w`. -/
theorem mem_spectrum_chainLaplacianMatrix_iff {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] {μ : ℝ} :
    μ ∈ spectrum ℝ (chainLaplacianMatrix K w k) ↔
      ∃ i : Fin (Fintype.card (K.RealizationCell k)), laplacianEigenvalues K w k i = μ := by
  rw [spectrum_chainLaplacianMatrix_eq_sym K hw k]
  exact mem_spectrum_symChainLaplacianMatrix_iff K w k

/-- The multiplicity of `0` in `laplacianEigenvalues K w k` equals the `k`-th Betti number
`\beta_k(K; \mathbb{R})`, independently of the positive weight family `w`. -/
theorem card_filter_laplacianEigenvalues_eq_zero {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    (Finset.univ.filter fun i ↦ laplacianEigenvalues K w k i = 0).card = K.bettiNumber ℝ k := by
  let A := symChainLaplacianMatrix K w k
  have hA : A.IsHermitian := isHermitian_symChainLaplacianMatrix K w k
  have hrank_ker := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank ℝ (K.RealizationCell k → ℝ) = Fintype.card (K.RealizationCell k) :=
    Module.finrank_fintype_fun_eq_card ℝ
  have hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = K.bettiNumber ℝ k :=
    finrank_ker_symChainLaplacianMatrix_eq_bettiNumber K hw k
  have hrank : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      (Finset.univ.filter fun i ↦ laplacianEigenvalues K w k i ≠ 0).card := by
    change A.rank = _
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    refine Finset.card_bij (fun c _ ↦ (cellRevEquiv K k).symm c) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ (cellRevEquiv K k).symm.injective h)
      (fun i hi ↦ ⟨cellRevEquiv K k i, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rwa [laplacianEigenvalues_eq_eigenvalues K, Equiv.apply_symm_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by rwa [← laplacianEigenvalues_eq_eigenvalues K],
        (cellRevEquiv K k).symm_apply_apply i⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card (K.RealizationCell k)))))
    (fun i ↦ laplacianEigenvalues K w k i = 0)
  have hne : (Finset.univ.filter fun i ↦ ¬ laplacianEigenvalues K w k i = 0).card =
      (Finset.univ.filter fun i ↦ laplacianEigenvalues K w k i ≠ 0).card := by
    congr 1
  rw [Finset.card_univ, Fintype.card_fin, hne, ← hrank] at hsplit
  omega

/-- The `k`-th Betti number cannot exceed the number of `k`-cells of `K`. -/
theorem bettiNumber_le_card_realizationCell (k : ℕ) [Fintype (K.RealizationCell k)] :
    K.bettiNumber ℝ k ≤ Fintype.card (K.RealizationCell k) := by
  classical
  let w : ∀ m : ℕ, K.RealizationCell m → ℝ := fun _ _ ↦ 1
  have hw : K.IsPositiveSimplicialWeight w := fun _ _ ↦ zero_lt_one
  rw [← card_filter_laplacianEigenvalues_eq_zero K hw k]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem filter_laplacianEigenvalues_eq_zero_eq
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    Finset.univ.filter (fun i ↦ laplacianEigenvalues K w k i = 0) =
      Finset.univ.filter (fun i : Fin (Fintype.card (K.RealizationCell k)) ↦
        i.1 < K.bettiNumber ℝ k) := by
  set s := Finset.univ.filter (fun i ↦ laplacianEigenvalues K w k i = 0)
  have hcard_s : s.card = K.bettiNumber ℝ k := card_filter_laplacianEigenvalues_eq_zero K hw k
  have hsub : s ⊆ Finset.univ.filter (fun i : Fin (Fintype.card (K.RealizationCell k)) ↦
      i.1 < K.bettiNumber ℝ k) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hi ⊢
    have hIic : Finset.Iic i ⊆ s := fun j hj ↦ by
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      exact le_antisymm ((monotone_laplacianEigenvalues K w k hj).trans_eq hi)
        (laplacianEigenvalues_nonneg K hw k j)
    have hle := (Finset.card_le_card hIic).trans_eq hcard_s
    rw [Fin.card_Iic] at hle
    omega
  have hβN := bettiNumber_le_card_realizationCell K k
  have hcard_t : (Finset.univ.filter (fun i : Fin (Fintype.card (K.RealizationCell k)) ↦
      i.1 < K.bettiNumber ℝ k)).card = K.bettiNumber ℝ k := by
    symm
    trans (Finset.univ : Finset (Fin (K.bettiNumber ℝ k))).card
    · simp
    refine Finset.card_bij
      (fun (j : Fin (K.bettiNumber ℝ k)) _ ↦
        (⟨j.1, lt_of_lt_of_le j.2 hβN⟩ : Fin (Fintype.card (K.RealizationCell k))))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_s, hcard_t])

/-- An eigenvalue is zero if and only if its index in the ascending ordering is strictly below the
`k`-th Betti number `\beta_k(K; \mathbb{R})`. -/
theorem laplacianEigenvalues_eq_zero_iff {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (i : Fin (Fintype.card (K.RealizationCell k))) :
    laplacianEigenvalues K w k i = 0 ↔ i.1 < K.bettiNumber ℝ k := by
  have heq := congrArg (i ∈ ·) (filter_laplacianEigenvalues_eq_zero_eq K hw k)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] using heq

/-- The first `\beta_k(K; \mathbb{R})` eigenvalues of `\widehat{\Delta}_k^W` are zero. -/
theorem laplacianEigenvalues_eq_zero_of_lt_bettiNumber {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    {i : Fin (Fintype.card (K.RealizationCell k))} (hi : i.1 < K.bettiNumber ℝ k) :
    laplacianEigenvalues K w k i = 0 :=
  (laplacianEigenvalues_eq_zero_iff K hw k i).mpr hi

/-- Every eigenvalue at index `\beta_k(K; \mathbb{R})` or above is strictly positive. -/
theorem laplacianEigenvalues_pos_of_bettiNumber_le {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    {i : Fin (Fintype.card (K.RealizationCell k))} (hi : K.bettiNumber ℝ k ≤ i.1) :
    0 < laplacianEigenvalues K w k i := by
  have hne : laplacianEigenvalues K w k i ≠ 0 := by
    rw [ne_eq, laplacianEigenvalues_eq_zero_iff K hw k i]
    omega
  exact (laplacianEigenvalues_nonneg K hw k i).lt_of_ne' hne

/-- The `j`-th spectral gap `\lambda_{j+1}^{(k)} - \lambda_j^{(k)}` of the weighted Hodge
Laplacian `\widehat{\Delta}_k^W`, guarded to `0` when `j + 1` is at least the number of
`k`-cells. -/
def eigenvalueGap (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k j : ℕ) : ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Classical.decEq (K.RealizationCell k)
  if hj : j + 1 < Fintype.card (K.RealizationCell k) then
    laplacianEigenvalues K w k ⟨j + 1, hj⟩ -
      laplacianEigenvalues K w k ⟨j, Nat.lt_of_succ_lt hj⟩
  else 0

/-- Within bounds `j + 1 < \mathrm{card}(\mathcal{C}_k(K))`, `eigenvalueGap K w k j` equals
`\lambda_{j+1}^{(k)} - \lambda_j^{(k)}`. -/
theorem eigenvalueGap_eq_sub (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k j : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (hj : j + 1 < Fintype.card (K.RealizationCell k)) :
    eigenvalueGap K w k j =
      laplacianEigenvalues K w k ⟨j + 1, hj⟩ -
        laplacianEigenvalues K w k ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  dsimp [eigenvalueGap]
  have hcard : Fintype.card (K.RealizationCell k) =
      @Fintype.card (K.RealizationCell k) (Fintype.ofFinite (K.RealizationCell k)) :=
    congrArg (@Fintype.card (K.RealizationCell k)) (Subsingleton.elim _ _)
  have hj' : j + 1 < @Fintype.card (K.RealizationCell k) (Fintype.ofFinite (K.RealizationCell k)) :=
    hcard ▸ hj
  rw [dite_eq_left hj']
  congr 1
  · exact laplacianEigenvalues_congr_inst K w k _ _ _ _ hj' hj
  · exact laplacianEigenvalues_congr_inst K w k _ _ _ _ (Nat.lt_of_succ_lt hj')
      (Nat.lt_of_succ_lt hj)

/-- Out of bounds `K.faceCount k ≤ j + 1`, `eigenvalueGap K w k j` is `0`. -/
theorem eigenvalueGap_of_faceCount_le (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k j : ℕ)
    (hj : K.faceCount k ≤ j + 1) :
    eigenvalueGap K w k j = 0 := by
  dsimp [eigenvalueGap]
  let := Fintype.ofFinite (K.RealizationCell k)
  rw [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card] at hj
  exact dite_eq_right (Nat.not_lt.mpr hj)

/-- Every spectral gap `eigenvalueGap K w k j` is nonnegative. -/
theorem eigenvalueGap_nonneg (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k j : ℕ) :
    0 ≤ eigenvalueGap K w k j := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  by_cases hj : j + 1 < Fintype.card (K.RealizationCell k)
  · rw [eigenvalueGap_eq_sub K w k j hj, sub_nonneg]
    exact monotone_laplacianEigenvalues K w k (Nat.le_succ j)
  · rw [eigenvalueGap_of_faceCount_le K w k j]
    rwa [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card, ← not_lt]

/-- The first nonzero eigenvalue `\lambda_{\beta_k(K)}^{(k)}` (in `0`-based indexing) of the
weighted Hodge Laplacian `\widehat{\Delta}_k^W`, guarded to `0` when all `k`-chains are
harmonic (`\beta_k(K) = \mathrm{card}(\mathcal{C}_k(K))`). -/
def firstNonzeroEigenvalue (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) : ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Classical.decEq (K.RealizationCell k)
  if h : K.bettiNumber ℝ k < Fintype.card (K.RealizationCell k) then
    laplacianEigenvalues K w k ⟨K.bettiNumber ℝ k, h⟩
  else 0

/-- When `\beta_k(K) < \mathrm{card}(\mathcal{C}_k(K))`, `firstNonzeroEigenvalue K w k` is the
eigenvalue at index `\beta_k(K)`. -/
theorem firstNonzeroEigenvalue_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (h : K.bettiNumber ℝ k < Fintype.card (K.RealizationCell k)) :
    firstNonzeroEigenvalue K w k = laplacianEigenvalues K w k ⟨K.bettiNumber ℝ k, h⟩ := by
  dsimp [firstNonzeroEigenvalue]
  have hcard : Fintype.card (K.RealizationCell k) =
      @Fintype.card (K.RealizationCell k) (Fintype.ofFinite (K.RealizationCell k)) :=
    congrArg (@Fintype.card (K.RealizationCell k)) (Subsingleton.elim _ _)
  have h' : K.bettiNumber ℝ k <
      @Fintype.card (K.RealizationCell k) (Fintype.ofFinite (K.RealizationCell k)) := hcard ▸ h
  rw [dite_eq_left h']
  exact laplacianEigenvalues_congr_inst K w k _ _ _ _ h' h

/-- When `K.faceCount k ≤ K.bettiNumber ℝ k`, `firstNonzeroEigenvalue K w k` is `0`. -/
theorem firstNonzeroEigenvalue_of_faceCount_le (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    (h : K.faceCount k ≤ K.bettiNumber ℝ k) :
    firstNonzeroEigenvalue K w k = 0 := by
  dsimp [firstNonzeroEigenvalue]
  let := Fintype.ofFinite (K.RealizationCell k)
  rw [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card] at h
  exact dite_eq_right (Nat.not_lt.mpr h)

/-- The first nonzero eigenvalue is always nonnegative for positive weights. -/
theorem firstNonzeroEigenvalue_nonneg {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    0 ≤ firstNonzeroEigenvalue K w k := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  by_cases h : K.bettiNumber ℝ k < Fintype.card (K.RealizationCell k)
  · rw [firstNonzeroEigenvalue_eq K w k h]
    exact laplacianEigenvalues_nonneg K hw k _
  · rw [firstNonzeroEigenvalue_of_faceCount_le K w k]
    rwa [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card, ← not_lt]

/-- When there are non-harmonic `k`-chains (`\beta_k(K) < f_k(K)`), the first nonzero eigenvalue
is strictly positive. -/
theorem firstNonzeroEigenvalue_pos {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (h : K.bettiNumber ℝ k < K.faceCount k) :
    0 < firstNonzeroEigenvalue K w k := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  rw [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card] at h
  rw [firstNonzeroEigenvalue_eq K w k h]
  exact laplacianEigenvalues_pos_of_bettiNumber_le K hw k le_rfl

/-- Minimality of `firstNonzeroEigenvalue K w k` among all strictly positive eigenvalues of
`\widehat{\Delta}_k^W`. -/
theorem firstNonzeroEigenvalue_le_of_pos {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    {i : Fin (Fintype.card (K.RealizationCell k))}
    (hi : 0 < laplacianEigenvalues K w k i) :
    firstNonzeroEigenvalue K w k ≤ laplacianEigenvalues K w k i := by
  have hle : K.bettiNumber ℝ k ≤ i.1 := by
    by_contra hlt
    exact hi.ne' (laplacianEigenvalues_eq_zero_of_lt_bettiNumber K hw k (Nat.lt_of_not_le hlt))
  have hlt : K.bettiNumber ℝ k < Fintype.card (K.RealizationCell k) := lt_of_le_of_lt hle i.2
  rw [firstNonzeroEigenvalue_eq K w k hlt]
  exact monotone_laplacianEigenvalues K w k hle

end AscendingSpectrum

/-! ### 2. Heat trace and asymptotic Betti recovery -/

section HeatTrace

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Heat trace `\mathrm{Tr}(e^{-s \widehat{\Delta}_k^W})` of the symmetric weighted `k`-th Hodge
Laplacian at diffusion time `s : ℝ`. -/
def heatTrace (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Classical.decEq (K.RealizationCell k)
  (cfc (fun μ : ℝ ↦ Real.exp (-s * μ)) (symChainLaplacianMatrix K w k)).trace

/-- Matrix-functional-calculus trace expression for `heatTrace`. -/
theorem heatTrace_eq_trace_cfc (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    heatTrace K w k s =
      (cfc (fun μ : ℝ ↦ Real.exp (-s * μ)) (symChainLaplacianMatrix K w k)).trace := by
  dsimp [heatTrace]
  congr!

/-- Eigenvalue sum formula for the heat trace:
`\mathrm{Tr}(e^{-s \widehat{\Delta}_k^W}) = \sum_j e^{-s \lambda_j^{(k)}}`. -/
theorem heatTrace_eq_sum (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    heatTrace K w k s = ∑ j, Real.exp (-s * laplacianEigenvalues K w k j) := by
  rw [heatTrace_eq_trace_cfc K w k s, (isHermitian_symChainLaplacianMatrix K w k).trace_cfc]
  refine (Equiv.sum_comp (cellRevEquiv K k) _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laplacianEigenvalues_eq_eigenvalues K w k j, RCLike.ofReal_real_eq_id, id_eq]

/-- The heat trace is always nonnegative. -/
theorem heatTrace_nonneg (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) :
    0 ≤ heatTrace K w k s := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  rw [heatTrace_eq_sum K w k s]
  exact Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le

/-- Whenever `K` has at least one `k`-cell, the heat trace is strictly positive for all `s`. -/
theorem heatTrace_pos (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    (h : Nonempty (K.RealizationCell k)) :
    0 < heatTrace K w k s := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  rw [heatTrace_eq_sum K w k s]
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _)
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩

/-- At `s = 0`, the heat trace equals the number of `k`-cells `f_k(K)`. -/
theorem heatTrace_zero (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    heatTrace K w k 0 = K.faceCount k := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  rw [heatTrace_eq_sum K w k 0, ← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card]
  simp

/-- At `s = 0`, the heat trace equals `Fintype.card (K.RealizationCell k)`. -/
theorem heatTrace_zero_eq_card (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] :
    heatTrace K w k 0 = Fintype.card (K.RealizationCell k) := by
  classical
  rw [heatTrace_eq_sum K w k 0]
  simp

/-- For positive weights `w`, the heat trace `s \mapsto \mathrm{Tr}(e^{-s \widehat{\Delta}_k^W})`
is antitone (nonincreasing) in `s`. -/
theorem antitone_heatTrace {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    Antitone (heatTrace K w k) := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  intro s₁ s₂ hs
  rw [heatTrace_eq_sum K w k s₁, heatTrace_eq_sum K w k s₂]
  refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
  have heig := laplacianEigenvalues_nonneg K hw k j
  nlinarith

/-- Large-time asymptotic Betti recovery: for any positive weight family `w`,
`\lim_{s \to \infty} \mathrm{Tr}(e^{-s \widehat{\Delta}_k^W}) = \beta_k(K; \mathbb{R})`. -/
theorem tendsto_heatTrace_atTop {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    Tendsto (heatTrace K w k) atTop (𝓝 (K.bettiNumber ℝ k : ℝ)) := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  have hfn : heatTrace K w k =
      fun s ↦ ∑ j, Real.exp (-s * laplacianEigenvalues K w k j) :=
    funext fun s ↦ heatTrace_eq_sum K w k s
  rw [hfn]
  have hterm (j : Fin (Fintype.card (K.RealizationCell k))) :
      Tendsto (fun s ↦ Real.exp (-s * laplacianEigenvalues K w k j)) atTop
        (𝓝 (if j.1 < K.bettiNumber ℝ k then (1 : ℝ) else 0)) := by
    split_ifs with hj
    · rw [laplacianEigenvalues_eq_zero_of_lt_bettiNumber K hw k hj]
      simp only [mul_zero, Real.exp_zero]
      exact tendsto_const_nhds
    · have hpos : 0 < laplacianEigenvalues K w k j :=
        laplacianEigenvalues_pos_of_bettiNumber_le K hw k (Nat.le_of_not_lt hj)
      have hbot : Tendsto (fun s : ℝ ↦ -s * laplacianEigenvalues K w k j) atTop atBot :=
        tendsto_atTop_atBot.mpr fun b ↦ ⟨-b / laplacianEigenvalues K w k j, fun s hs ↦ by
          have := mul_le_mul_of_nonneg_right hs hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at this
          linarith⟩
      exact Real.tendsto_exp_atBot.comp hbot
  have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hlim : (∑ j : Fin (Fintype.card (K.RealizationCell k)),
      if j.1 < K.bettiNumber ℝ k then (1 : ℝ) else 0) = (K.bettiNumber ℝ k : ℝ) := by
    rw [Finset.sum_boole]
    have hcard := congrArg Finset.card (filter_laplacianEigenvalues_eq_zero_eq K hw k)
    rw [card_filter_laplacianEigenvalues_eq_zero K hw k] at hcard
    exact_mod_cast hcard.symm
  exact hlim ▸ hsum

end HeatTrace

/-! ### 3. Gibbs density operator and spectral entropy -/

section GibbsAndEntropy

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Gibbs density matrix `\rho_k^W(s) = e^{-s \widehat{\Delta}_k^W} / \mathrm{Tr}(e^{-s
\widehat{\Delta}_k^W})` associated to the symmetric weighted `k`-th Hodge Laplacian. -/
def gibbsDensityMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Classical.decEq (K.RealizationCell k)
  (heatTrace K w k s)⁻¹ • cfc (fun μ : ℝ ↦ Real.exp (-s * μ)) (symChainLaplacianMatrix K w k)

/-- Matrix-functional-calculus formula for `gibbsDensityMatrix`. -/
theorem gibbsDensityMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    gibbsDensityMatrix K w k s =
      (heatTrace K w k s)⁻¹ •
        cfc (fun μ : ℝ ↦ Real.exp (-s * μ)) (symChainLaplacianMatrix K w k) := by
  dsimp [gibbsDensityMatrix]
  congr!

private theorem gibbsDensityMatrix_eq_cfc (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    gibbsDensityMatrix K w k s =
      cfc (fun μ : ℝ ↦ Real.exp (-s * μ) / heatTrace K w k s)
        (symChainLaplacianMatrix K w k) := by
  rw [gibbsDensityMatrix_eq K w k s, ← cfc_const_mul (heatTrace K w k s)⁻¹
    (fun μ : ℝ ↦ Real.exp (-s * μ)) (symChainLaplacianMatrix K w k)
    ((symChainLaplacianMatrix K w k).finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun μ _ ↦ by rw [div_eq_inv_mul]

/-- Spectral Gibbs probability weights
`p_j = e^{-s \lambda_j^{(k)}} / \sum_\ell e^{-s \lambda_\ell^{(k)}}`. -/
def gibbsProb (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (j : Fin (Fintype.card (K.RealizationCell k))) : ℝ :=
  Real.exp (-s * laplacianEigenvalues K w k j) / heatTrace K w k s

/-- Definitional equation for `gibbsProb`. -/
theorem gibbsProb_def (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (j : Fin (Fintype.card (K.RealizationCell k))) :
    gibbsProb K w k s j = Real.exp (-s * laplacianEigenvalues K w k j) / heatTrace K w k s :=
  rfl

/-- Spectral entropy `S(\rho_k^W(s)) = -\mathrm{Tr}(\rho_k^W(s) \log \rho_k^W(s))` of the
weighted Hodge Laplacian at inverse temperature `s`. -/
def spectralEntropy (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Classical.decEq (K.RealizationCell k)
  (gibbsDensityMatrix K w k s).vonNeumannEntropy

/-- Relation between `spectralEntropy` and `Matrix.vonNeumannEntropy`. -/
theorem spectralEntropy_eq_vonNeumannEntropy (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    (s : ℝ) [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    spectralEntropy K w k s = (gibbsDensityMatrix K w k s).vonNeumannEntropy := by
  dsimp [spectralEntropy]
  congr!

/-- The Gibbs density matrix `\rho_k^W(s)` is positive semidefinite. -/
theorem posSemidef_gibbsDensityMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) :
    (gibbsDensityMatrix K w k s).PosSemidef := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  rw [gibbsDensityMatrix_eq_cfc K w k s]
  exact Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg fun μ _ ↦ div_nonneg (Real.exp_pos _).le (heatTrace_nonneg K w k s))

/-- The Gibbs density matrix `\rho_k^W(s)` is Hermitian (real symmetric). -/
theorem isHermitian_gibbsDensityMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) :
    (gibbsDensityMatrix K w k s).IsHermitian :=
  (posSemidef_gibbsDensityMatrix K w k s).isHermitian

/-- Whenever `K` has at least one `k`-cell, the Gibbs density matrix has unit trace. -/
theorem trace_gibbsDensityMatrix_eq_one (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] (h : Nonempty (K.RealizationCell k)) :
    (gibbsDensityMatrix K w k s).trace = 1 := by
  classical
  rw [gibbsDensityMatrix_eq K w k s, Matrix.trace_smul, smul_eq_mul,
    ← heatTrace_eq_trace_cfc K w k s]
  exact inv_mul_cancel₀ (heatTrace_pos K w k s h).ne'

/-- Every spectral Gibbs probability `gibbsProb K w k s j` is nonnegative. -/
theorem gibbsProb_nonneg (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (j : Fin (Fintype.card (K.RealizationCell k))) :
    0 ≤ gibbsProb K w k s j :=
  div_nonneg (Real.exp_pos _).le (heatTrace_nonneg K w k s)

/-- Every spectral Gibbs probability `gibbsProb K w k s j` is strictly positive. -/
theorem gibbsProb_pos (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (j : Fin (Fintype.card (K.RealizationCell k))) :
    0 < gibbsProb K w k s j := by
  have hne : Nonempty (K.RealizationCell k) := Fintype.card_pos_iff.mp (Fin.pos j)
  exact div_pos (Real.exp_pos _) (heatTrace_pos K w k s hne)

/-- Whenever `K` has at least one `k`-cell, the spectral Gibbs probabilities sum to `1`. -/
theorem sum_gibbsProb_eq_one (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (h : Nonempty (K.RealizationCell k)) :
    ∑ j, gibbsProb K w k s j = 1 := by
  simp_rw [gibbsProb_def]
  rw [← Finset.sum_div, ← heatTrace_eq_sum K w k s]
  exact div_self (heatTrace_pos K w k s h).ne'

/-- Eigenvalue Shannon-entropy formula for `spectralEntropy` via `Real.negMulLog`. -/
theorem spectralEntropy_eq_sum_negMulLog (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    spectralEntropy K w k s = ∑ j, Real.negMulLog (gibbsProb K w k s j) := by
  let A := symChainLaplacianMatrix K w k
  have hA : A.IsHermitian := isHermitian_symChainLaplacianMatrix K w k
  rw [spectralEntropy_eq_vonNeumannEntropy K w k s, Matrix.vonNeumannEntropy_def, RCLike.re_to_real,
    gibbsDensityMatrix_eq_cfc K w k s, ← cfc_comp' Real.negMulLog
      (fun μ : ℝ ↦ Real.exp (-s * μ) / heatTrace K w k s) A
      ((A.finite_real_spectrum.image _).continuousOn _)
      (A.finite_real_spectrum.continuousOn _)
      hA.isSelfAdjoint, hA.trace_cfc]
  refine (Equiv.sum_comp (cellRevEquiv K k) _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.ofReal_real_eq_id, id_eq, ← laplacianEigenvalues_eq_eigenvalues K w k j]
  rfl

/-- Explicit Shannon-entropy formula `S(\rho_k^W(s)) = -\sum_j p_j \log p_j`. -/
theorem spectralEntropy_eq_neg_sum_mul_log (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    spectralEntropy K w k s = - ∑ j, gibbsProb K w k s j * Real.log (gibbsProb K w k s j) := by
  rw [spectralEntropy_eq_sum_negMulLog K w k s, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.negMulLog_eq_neg]

/-- Spectral entropy is always nonnegative. -/
theorem spectralEntropy_nonneg (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ) :
    0 ≤ spectralEntropy K w k s := by
  let := Fintype.ofFinite (K.RealizationCell k)
  classical
  rw [spectralEntropy_eq_vonNeumannEntropy K w k s]
  refine (posSemidef_gibbsDensityMatrix K w k s).vonNeumannEntropy_nonneg ?_
  rcases isEmpty_or_nonempty (K.RealizationCell k) with hem | hne
  · simp [Matrix.trace]
  · rw [trace_gibbsDensityMatrix_eq_one K w k s hne, RCLike.one_re]

/-- Spectral entropy is bounded above by `\log \mathrm{card}(\mathcal{C}_k(K))`. -/
theorem spectralEntropy_le_log_card (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Fintype (K.RealizationCell k)] [Nonempty (K.RealizationCell k)] :
    spectralEntropy K w k s ≤ Real.log (Fintype.card (K.RealizationCell k)) := by
  classical
  rw [spectralEntropy_eq_vonNeumannEntropy K w k s]
  exact (posSemidef_gibbsDensityMatrix K w k s).vonNeumannEntropy_le_log_card
    (trace_gibbsDensityMatrix_eq_one K w k s ‹_›)

/-- Spectral entropy is bounded above by `\log f_k(K)`. -/
theorem spectralEntropy_le_log_faceCount (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    [Nonempty (K.RealizationCell k)] :
    spectralEntropy K w k s ≤ Real.log (K.faceCount k) := by
  let := Fintype.ofFinite (K.RealizationCell k)
  rw [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card]
  exact spectralEntropy_le_log_card K w k s

end GibbsAndEntropy

end Papers.arxiv_2607_18692
