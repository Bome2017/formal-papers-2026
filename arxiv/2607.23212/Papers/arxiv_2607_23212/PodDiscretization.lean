module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import Papers.arxiv_2607_23212.ProblemSettings

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# POD Basis Construction, Ritz Projection Bounds, and Backward Euler–Galerkin Scheme

This module formalizes Sections 2.2–2.3 and the POD Ritz projection estimate of
`arXiv:2607.23212`, including:

1. **Snapshot ensemble and Sirovich eigenvalue-rank correspondence**:
   `Papers.arxiv_2607_23212.podSnapshot`,
   `Papers.arxiv_2607_23212.snapshotSpanDim`, the exact characterization of positive vs. zero
   correlation
   eigenvalues against the snapshot span dimension, truncated POD bases
   `Papers.arxiv_2607_23212.podBasis`,
   POD subspaces `Papers.arxiv_2607_23212.podSpace`, tail energies
   `Papers.arxiv_2607_23212.podTailEnergy`, exact
   average squared projection residual
   `Papers.arxiv_2607_23212.pod_snapshot_avg_error_eq_tail_sum`, and
   Eckart–Young optimality `Papers.arxiv_2607_23212.pod_snapshot_optimality`.
2. **Ritz projection and POD basis error estimates**: `Papers.arxiv_2607_23212.ritzProj`,
   stability and
   Céa bounds, and the discrete solution and backward-difference Ritz projection error estimates
   `Papers.arxiv_2607_23212.pod_ritz_solution_error` and
   `Papers.arxiv_2607_23212.pod_ritz_derivative_error`.
3. **Backward Euler–Galerkin discretization, matrix form, and well-posedness**:
   `Papers.arxiv_2607_23212.IsPodGalerkinScheme`, initial norm stability, coordinate
   mass/stiffness/nonlinear
   matrix equivalence `Papers.arxiv_2607_23212.isPodGalerkinScheme_iff_matrix_form`, and
   unconditional
   existence/uniqueness of the initial projection and time-stepping operator via Zarantonello's
   theorem (`Papers.arxiv_2607_23212.existsUnique_podGalerkinInit_image`,
   `Papers.arxiv_2607_23212.existsUnique_podGalerkinStep`,
   `Papers.arxiv_2607_23212.exists_isPodGalerkinScheme`, and
   `Papers.arxiv_2607_23212.podGalerkinSol`).

## Main declarations

- `Papers.arxiv_2607_23212.podSnapshot`, `Papers.arxiv_2607_23212.podSnapshot_le`,
  `Papers.arxiv_2607_23212.podSnapshot_gt`,
  `Papers.arxiv_2607_23212.snapshotSpanDim`, `Papers.arxiv_2607_23212.snapshotSpanDim_le`,
  `Papers.arxiv_2607_23212.pos_eigenvalue_iff_lt_snapshotSpanDim`,
  `Papers.arxiv_2607_23212.eigenvalue_eq_zero_iff_snapshotSpanDim_le`,
  `Papers.arxiv_2607_23212.podBasis`,
  `Papers.arxiv_2607_23212.orthonormal_podBasis`, `Papers.arxiv_2607_23212.podSpace`,
  `Papers.arxiv_2607_23212.podTailEnergy`,
  `Papers.arxiv_2607_23212.podTailEnergy_nonneg`,
  `Papers.arxiv_2607_23212.pod_snapshot_avg_error_eq_tail_sum`,
  `Papers.arxiv_2607_23212.pod_snapshot_optimality`.
- `Papers.arxiv_2607_23212.ritzProj`, `Papers.arxiv_2607_23212.ritzProj_mem`,
  `Papers.arxiv_2607_23212.apply_ritzProj_eq`,
  `Papers.arxiv_2607_23212.norm_ritzProj_le`, `Papers.arxiv_2607_23212.norm_sub_ritzProj_le`,
  `Papers.arxiv_2607_23212.pod_ritz_solution_error`,
  `Papers.arxiv_2607_23212.pod_ritz_derivative_error`.
- `Papers.arxiv_2607_23212.IsPodGalerkinScheme`,
  `Papers.arxiv_2607_23212.isPodGalerkinScheme_def`,
  `Papers.arxiv_2607_23212.isPodGalerkinScheme_iff`,
  `Papers.arxiv_2607_23212.norm_init_le_of_isPodGalerkinScheme`,
  `Papers.arxiv_2607_23212.podMassMatrix`, `Papers.arxiv_2607_23212.podStiffnessMatrix`,
  `Papers.arxiv_2607_23212.podNonlinearVec`, `Papers.arxiv_2607_23212.podForcingVec`,
  `Papers.arxiv_2607_23212.isPodGalerkinScheme_iff_matrix_form`,
  `Papers.arxiv_2607_23212.isPodGalerkinScheme_podSpace_iff_matrix_form`,
  `Papers.arxiv_2607_23212.existsUnique_podGalerkinInit_image`,
  `Papers.arxiv_2607_23212.existsUnique_podGalerkinStep`,
  `Papers.arxiv_2607_23212.exists_isPodGalerkinScheme`,
  `Papers.arxiv_2607_23212.podGalerkinSol`.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`):
  - Section `\label{subsection:general PODconstruction}` (`\eqref{eqn:PODerror generalcase}`):
    snapshot ensemble, Sirovich eigenvalue-rank correspondence, POD basis/subspace, and optimality.
  - Section 2.3 (`\eqref{eqn:POD nonlinear}`, `\eqref{eqn:matrix_form}`): Backward Euler–Galerkin
    scheme, matrix coordinate equivalence, and existence/uniqueness of time steps.
  - `\label{lem:POD basis error}` (`\eqref{eqn:pod_ritz_solution_error}`,
    `\eqref{eqn:pod_ritz_derivative_error}`): Ritz projection stability and POD basis error bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23212

open PaperLib
open scoped InnerProductSpace BigOperators Matrix

/-! ### Snapshot Ensemble and Sirovich Eigenvalue-Rank Correspondence -/

section SnapshotEnsemble

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The $2m + 1$ snapshot ensemble combining solution values $u_0(t_j)$ ($0 \le j \le m$) and
discrete backward time differences $\overline{\partial} u_0(t_{j-m})$ ($m < j \le 2m$). -/
def podSnapshot (T : ℝ) (m : ℕ) (u₀ : ℝ → V) : Fin (2 * m + 1) → V :=
  fun j ↦
    if j.val ≤ m then u₀ (timeNode T m j.val)
    else discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) (j.val - m)

/-- Defining formula for `Papers.arxiv_2607_23212.podSnapshot`. -/
theorem podSnapshot_def (T : ℝ) (m : ℕ) (u₀ : ℝ → V) :
    podSnapshot T m u₀ =
      fun j ↦
        if j.val ≤ m then u₀ (timeNode T m j.val)
        else discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) (j.val - m) := by rfl

/-- Evaluation of `Papers.arxiv_2607_23212.podSnapshot` on solution indices $j \le m$. -/
@[simp, grind =]
theorem podSnapshot_le (T : ℝ) (m : ℕ) (u₀ : ℝ → V) {j : Fin (2 * m + 1)} (hj : j.val ≤ m) :
    podSnapshot T m u₀ j = u₀ (timeNode T m j.val) := by
  rw [podSnapshot_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot

/-- Evaluation of `Papers.arxiv_2607_23212.podSnapshot` on backward-difference indices $m < j$. -/
@[simp, grind =]
theorem podSnapshot_gt (T : ℝ) (m : ℕ) (u₀ : ℝ → V) {j : Fin (2 * m + 1)} (hj : m < j.val) :
    podSnapshot T m u₀ j =
      discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) (j.val - m) := by
  rw [podSnapshot_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hj)

/-- Dimension $n$ of the linear span of a finite snapshot family `y : Fin M → V`. -/
def snapshotSpanDim {M : ℕ} (y : Fin M → V) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range y))

/-- Defining formula for `Papers.arxiv_2607_23212.snapshotSpanDim`. -/
theorem snapshotSpanDim_def {M : ℕ} (y : Fin M → V) :
    snapshotSpanDim y = Module.finrank ℝ (Submodule.span ℝ (Set.range y)) := by rfl

/-- The snapshot span dimension is at most the total number of snapshots $M$. -/
theorem snapshotSpanDim_le {M : ℕ} (y : Fin M → V) : snapshotSpanDim y ≤ M := by
  rw [snapshotSpanDim_def]
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) ≤ Fintype.card (Fin M) :=
    (finrank_range_le_card y).trans_eq rfl
  simpa only [Fintype.card_fin] using hle

private lemma snapshotPodMode_mem_span {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (j : Fin M) :
    ReducedOrder.snapshotPodMode y σ a j ∈ Submodule.span ℝ (Set.range y) := by
  rw [ReducedOrder.snapshotPodMode_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨m, rfl⟩

private lemma card_pos_eigenvalues_eq_snapshotSpanDim {M : ℕ} (hM : 0 < M) (y : Fin M → V)
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ} (heig : ReducedOrder.IsCorrelationEigenSystem y σ a) :
    (Finset.univ.filter (fun j : Fin M ↦ 0 < σ j)).card = snapshotSpanDim y := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ 0 < σ j)
  let φ : S → V := fun j ↦ ReducedOrder.snapshotPodMode y σ a j.1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hφ_orth : Orthonormal ℝ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : 0 < σ i.1 := (Finset.mem_filter.mp i.2).2
    have hj : 0 < σ j.1 := (Finset.mem_filter.mp j.2).2
    rw [show ⟪φ i, φ j⟫_ℝ = ⟪ReducedOrder.snapshotPodMode y σ a i.1,
        ReducedOrder.snapshotPodMode y σ a j.1⟫_ℝ from rfl,
      ReducedOrder.inner_snapshotPodMode heig i.1 j.1]
    have hpos : 0 < (M : ℝ) * σ j.1 := mul_pos hM_pos hj
    by_cases hij : i = j
    · subst hij; simp [hpos]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]
  have hspan_sub : Submodule.span ℝ (Set.range φ) ≤ Submodule.span ℝ (Set.range y) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact snapshotPodMode_mem_span y σ a i.1
  have hfinite : FiniteDimensional ℝ (Submodule.span ℝ (Set.range y)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  have hle : S.card ≤ snapshotSpanDim y := by
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) :=
          (finrank_span_eq_card hφ_orth.linearIndependent).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range y)) :=
          Submodule.finrank_mono hspan_sub
      _ = snapshotSpanDim y := by rfl
  have hspan_sup : Submodule.span ℝ (Set.range y) ≤ Submodule.span ℝ (Set.range φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    rw [ReducedOrder.snapshot_eq_sum_snapshotPodMode heig hM m]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hσ_nonneg := ((ReducedOrder.isCorrelationEigenSystem_def _ _ _).mp heig).2.1
    rcases (hσ_nonneg j).eq_or_lt with hσ0 | hσpos
    · rw [ReducedOrder.snapshotPodMode_eq_zero_of_eigenvalue_eq_zero y σ a hσ0.symm, smul_zero]
      exact Submodule.zero_mem _
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hσpos⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩)
  have hge : snapshotSpanDim y ≤ S.card := by
    have hfinite_φ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
    calc snapshotSpanDim y = Module.finrank ℝ (Submodule.span ℝ (Set.range y)) := by rfl
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) := Submodule.finrank_mono hspan_sup
      _ = Fintype.card S := finrank_span_eq_card hφ_orth.linearIndependent
      _ = S.card := Fintype.card_coe S
  exact le_antisymm hle hge

/-- **Sirovich eigenvalue-rank correspondence**: for any correlation eigensystem of `y : Fin M → V`
($M > 0$), the $j$-th eigenvalue $\sigma_j$ is strictly positive if and only if
$j < \dim \mathrm{span}(y)$. -/
theorem pos_eigenvalue_iff_lt_snapshotSpanDim {M : ℕ} (hM : 0 < M) (y : Fin M → V)
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ} (heig : ReducedOrder.IsCorrelationEigenSystem y σ a)
    (j : Fin M) :
    0 < σ j ↔ j.val < snapshotSpanDim y := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter (fun k : Fin M ↦ 0 < σ k)
  let L : Finset (Fin M) := Finset.univ.filter (fun k : Fin M ↦ k.val < S.card)
  have hcard_S : S.card = snapshotSpanDim y :=
    card_pos_eigenvalues_eq_snapshotSpanDim hM y heig
  have hS_lower : ∀ ⦃i k : Fin M⦄, i ≤ k → k ∈ S → i ∈ S := fun i k hik hk ↦ by
    have hk_pos : 0 < σ k := (Finset.mem_filter.mp hk).2
    have hσ_anti := ((ReducedOrder.isCorrelationEigenSystem_def _ _ _).mp heig).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le hk_pos (hσ_anti hik)⟩
  have hsub : S ⊆ L := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    let pred : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ i ≤ k)
    have hpred_sub : pred ⊆ S := fun i hi ↦ hS_lower (Finset.mem_filter.mp hi).2 hk
    have hpred_card : pred.card = k.val + 1 := by
      let f : Fin (k.val + 1) → Fin M := fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt k.isLt⟩
      have hbij : pred.card = (Finset.univ : Finset (Fin (k.val + 1))).card := by
        refine (Finset.card_nbij f (fun t _ ↦ ?_) ?_ ?_).symm
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp t.isLt⟩
        · intro t₁ _ t₂ _ ht
          have hval : (f t₁).val = (f t₂).val := congrArg Fin.val ht
          exact Fin.ext hval
        · intro i hi
          have hik : i.val ≤ k.val := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val, Nat.lt_succ_of_le hik⟩, Finset.mem_univ _, by ext; rfl⟩
      simpa only [Finset.card_univ, Fintype.card_fin] using hbij
    have hle : k.val + 1 ≤ S.card := hpred_card ▸ Finset.card_le_card hpred_sub
    omega
  have hL_card : L.card = S.card := by
    have hS_le_M : S.card ≤ M := hcard_S ▸ snapshotSpanDim_le y
    let g : Fin S.card → Fin M := Fin.castLE hS_le_M
    have hbij : (Finset.univ : Finset (Fin S.card)).card = L.card := by
      refine Finset.card_nbij g (fun i _ ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ Fin.castLE_injective hS_le_M h) ?_
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro k hk
        exact ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by ext; rfl⟩
    rw [← hbij]
    simp
  have heq : S = L := Finset.eq_of_subset_of_card_le hsub hL_card.le
  have hj : j ∈ S ↔ j ∈ L := by rw [heq]
  simpa [S, L, hcard_S] using hj

/-- Exact characterization of vanishing correlation eigenvalues: $\sigma_j = 0$ if and only if
$\dim \mathrm{span}(y) \le j$. -/
theorem eigenvalue_eq_zero_iff_snapshotSpanDim_le {M : ℕ} (hM : 0 < M) (y : Fin M → V)
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ} (heig : ReducedOrder.IsCorrelationEigenSystem y σ a)
    (j : Fin M) :
    σ j = 0 ↔ snapshotSpanDim y ≤ j.val := by
  have hpos := pos_eigenvalue_iff_lt_snapshotSpanDim hM y heig j
  constructor
  · intro h0
    by_contra hlt
    have hjlt : j.val < snapshotSpanDim y := not_le.mp hlt
    have hσpos : 0 < σ j := hpos.mpr hjlt
    linarith
  · intro hle
    have hnot : ¬ (0 < σ j) := fun hσpos ↦ (not_le.mpr (hpos.mp hσpos)) hle
    have hσ_nonneg := ((ReducedOrder.isCorrelationEigenSystem_def _ _ _).mp heig).2.1
    exact le_antisymm (not_lt.mp hnot) (hσ_nonneg j)

/-- The $\ell$-dimensional truncated Sirovich POD basis for $\ell \le \dim \mathrm{span}(y)$. -/
def podBasis {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) : Fin ℓ → V :=
  ReducedOrder.snapshotPodBasis y σ a ℓ (hℓ.trans (snapshotSpanDim_le y))

/-- Defining formula for `Papers.arxiv_2607_23212.podBasis`. -/
theorem podBasis_def {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) :
    podBasis y σ a ℓ hℓ =
      ReducedOrder.snapshotPodBasis y σ a ℓ (hℓ.trans (snapshotSpanDim_le y)) := by rfl

/-- Evaluation of `Papers.arxiv_2607_23212.podBasis` at index $i : \mathrm{Fin}\,\ell$. -/
@[simp, grind =]
theorem podBasis_apply {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) (i : Fin ℓ) :
    podBasis y σ a ℓ hℓ i =
      ReducedOrder.snapshotPodMode y σ a (Fin.castLE (hℓ.trans (snapshotSpanDim_le y)) i) := by
  rw [podBasis_def, ReducedOrder.snapshotPodBasis_apply]

/-- Orthonormality of the truncated POD basis `Papers.arxiv_2607_23212.podBasis` whenever
$\ell \le \dim \mathrm{span}(y)$ and $M > 0$. -/
theorem orthonormal_podBasis {M : ℕ} (hM : 0 < M) (y : Fin M → V) {σ : Fin M → ℝ}
    {a : Fin M → Fin M → ℝ} (heig : ReducedOrder.IsCorrelationEigenSystem y σ a) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) :
    Orthonormal ℝ (podBasis y σ a ℓ hℓ) := by
  rw [podBasis_def]
  refine ReducedOrder.orthonormal_snapshotPodBasis heig hM (hℓ.trans (snapshotSpanDim_le y))
    fun i ↦ ?_
  rw [pos_eigenvalue_iff_lt_snapshotSpanDim hM y heig]
  exact lt_of_lt_of_le i.isLt hℓ

/-- The $\ell$-dimensional POD subspace $V^\ell = \mathrm{span}\{\psi_1, \dots, \psi_\ell\}$. -/
def podSpace {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) : Submodule ℝ V :=
  ReducedOrder.podSubspace (podBasis y σ a ℓ hℓ)

/-- Defining formula for `Papers.arxiv_2607_23212.podSpace`. -/
theorem podSpace_def {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) :
    podSpace y σ a ℓ hℓ = ReducedOrder.podSubspace (podBasis y σ a ℓ hℓ) := by rfl

/-- Finite-dimensionality of `Papers.arxiv_2607_23212.podSpace`. -/
instance instFiniteDimensionalPodSpace {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim y) :
    FiniteDimensional ℝ (podSpace y σ a ℓ hℓ) := by
  rw [podSpace_def, ReducedOrder.podSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Completeness of `Papers.arxiv_2607_23212.podSpace` as a finite-dimensional real normed
space. -/
instance instCompleteSpacePodSpace {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim y) :
    CompleteSpace (podSpace y σ a ℓ hℓ) :=
  FiniteDimensional.completeSpace ℝ _

/-- Every member of the POD basis belongs to `Papers.arxiv_2607_23212.podSpace`. -/
theorem podBasis_mem_podSpace {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim y) (i : Fin ℓ) :
    podBasis y σ a ℓ hℓ i ∈ podSpace y σ a ℓ hℓ := by
  rw [podSpace_def, ReducedOrder.podSubspace_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Every POD projection onto `Papers.arxiv_2607_23212.podBasis` lies in
`Papers.arxiv_2607_23212.podSpace`. -/
@[simp]
theorem podProject_podBasis_mem_podSpace {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ)
    (a : Fin M → Fin M → ℝ) (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim y) (v : V) :
    ReducedOrder.podProject (podBasis y σ a ℓ hℓ) v ∈ podSpace y σ a ℓ hℓ := by
  rw [podSpace_def]
  exact ReducedOrder.podProject_mem_podSubspace _ v

/-- The truncated eigenvalue tail energy $\sum_{j=\ell}^{n-1} \sigma_j$ over indices
$\ell \le j < \dim \mathrm{span}(y)$. -/
def podTailEnergy {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ℓ ≤ j.val ∧ j.val < snapshotSpanDim y), σ j

/-- Defining formula for `Papers.arxiv_2607_23212.podTailEnergy`. -/
theorem podTailEnergy_def {M : ℕ} (y : Fin M → V) (σ : Fin M → ℝ) (ℓ : ℕ) :
    podTailEnergy y σ ℓ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ℓ ≤ j.val ∧ j.val < snapshotSpanDim y), σ j := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2607_23212.podTailEnergy` when all eigenvalues are
nonnegative. -/
theorem podTailEnergy_nonneg {M : ℕ} (y : Fin M → V) {σ : Fin M → ℝ}
    (hσ : ∀ j : Fin M, 0 ≤ σ j) (ℓ : ℕ) :
    0 ≤ podTailEnergy y σ ℓ := by
  rw [podTailEnergy_def]
  exact Finset.sum_nonneg fun j _ ↦ hσ j

/-- Exact identity equating the empirical average squared POD projection residual to the
positive-eigenvalue tail sum $\sum_{j = \ell}^{n - 1} \sigma_j$. -/
theorem pod_snapshot_avg_error_eq_tail_sum {M : ℕ} (hM : 0 < M) (y : Fin M → V)
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ} (heig : ReducedOrder.IsCorrelationEigenSystem y σ a)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim y) :
    (M : ℝ)⁻¹ * ∑ j : Fin M, ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2 =
      podTailEnergy y σ ℓ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [podBasis_def, ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq heig
      (hℓ.trans (snapshotSpanDim_le y)),
    ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul, podTailEnergy_def]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  · have hge : ℓ ≤ j.val := (Finset.mem_filter.mp hj).2
    have hnot_lt : ¬ (j.val < snapshotSpanDim y) := fun hlt ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge, hlt⟩)
    exact (eigenvalue_eq_zero_iff_snapshotSpanDim_le hM y heig j).mpr (not_lt.mp hnot_lt)

/-- **POD optimality**: for any orthonormal $\ell$-frame $\psi : \mathrm{Fin}\,\ell \to V$, the
truncated Sirovich POD basis minimizes the empirical average squared snapshot projection error. -/
theorem pod_snapshot_optimality {M : ℕ} (hM : 0 < M) (y : Fin M → V)
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ} (heig : ReducedOrder.IsCorrelationEigenSystem y σ a)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim y) {ψ : Fin ℓ → V} (hψ : Orthonormal ℝ ψ) :
    podTailEnergy y σ ℓ ≤
      (M : ℝ)⁻¹ * ∑ j : Fin M, ‖y j - ReducedOrder.podProject ψ (y j)‖ ^ 2 := by
  rw [← pod_snapshot_avg_error_eq_tail_sum hM y heig ℓ hℓ, podBasis_def]
  exact mul_le_mul_of_nonneg_left
    (ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq_le heig
      (hℓ.trans (snapshotSpanDim_le y)) hψ)
    (inv_nonneg.mpr (Nat.cast_nonneg M))

end SnapshotEnsemble

/-! ### Ritz Projection and POD Basis Error Estimates -/

section RitzProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Ritz (Galerkin) projection operator $P_W : V \to W \subseteq V$ associated with a coercive
continuous bilinear form $B$ onto a complete subspace $W \subseteq V$. -/
def ritzProj {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] : V →L[ℝ] V :=
  hB.galerkinProjector W

/-- Defining formula for `Papers.arxiv_2607_23212.ritzProj`. -/
theorem ritzProj_def {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] :
    ritzProj hB W = hB.galerkinProjector W := by rfl

/-- Every Ritz projection `ritzProj hB W u` lies in the subspace $W$. -/
@[simp]
theorem ritzProj_mem {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (u : V) :
    ritzProj hB W u ∈ W :=
  hB.galerkinProjector_mem W u

/-- Variational identity characterizing the Ritz projection:
$B(P_W u, w) = B(u, w)$ for all $w \in W$. -/
@[simp, grind =]
theorem apply_ritzProj_eq {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (u : V) {w : V} (hw : w ∈ W) :
    B (ritzProj hB W u) w = B u w :=
  hB.apply_galerkinProjector_eq W u hw

/-- Stability estimate $\|P_W v\|_V \le \frac{\beta_0}{\kappa_0} \|v\|_V$ for the Ritz projection
under $|B(x, y)| \le \beta_0 \|x\| \|y\|$ and $\kappa_0 \|v\|^2 \le B(v, v)$. -/
theorem norm_ritzProj_le {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] {β₀ κ₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀)
    (hbdd : ∀ x y : V, |B x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ B v v) (v : V) :
    ‖ritzProj hB W v‖ ≤ (β₀ / κ₀) * ‖v‖ := by
  set p := ritzProj hB W v
  rcases eq_or_lt_of_le (norm_nonneg p) with hp | hp
  · rw [← hp]
    exact mul_nonneg (div_nonneg hβ₀ hκ₀.le) (norm_nonneg v)
  · have h1 : κ₀ * ‖p‖ * ‖p‖ ≤ β₀ * ‖v‖ * ‖p‖ := by
      calc κ₀ * ‖p‖ * ‖p‖ = κ₀ * ‖p‖ ^ 2 := by ring
        _ ≤ B p p := hcoer p
        _ = B v p := apply_ritzProj_eq hB W v (ritzProj_mem hB W v)
        _ ≤ |B v p| := le_abs_self _
        _ ≤ β₀ * ‖v‖ * ‖p‖ := hbdd v p
    have h2 : κ₀ * ‖p‖ ≤ β₀ * ‖v‖ := le_of_mul_le_mul_right h1 hp
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ₀]
    linarith

/-- Céa quasi-optimality bound $\|u - P_W u\|_V \le \frac{\beta_0}{\kappa_0} \|u - w\|_V$ for any
$w \in W$. -/
theorem norm_sub_ritzProj_le {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] {β₀ κ₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀)
    (hbdd : ∀ x y : V, |B x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ B v v) (u : V) {w : V} (hw : w ∈ W) :
    ‖u - ritzProj hB W u‖ ≤ (β₀ / κ₀) * ‖u - w‖ :=
  hB.norm_sub_galerkinProjector_le_of_bound W hκ₀ hcoer hβ₀ hbdd u hw

private lemma pod_ritz_snapshot_sum_le {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {β₀ κ₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀)
    (hbdd : ∀ x y : V, |B x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ B v v)
    (T : ℝ) {m : ℕ} (hm : 0 < m) (u₀ : ℝ → V) {σ : Fin (2 * m + 1) → ℝ}
    {a : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) :
    (m : ℝ)⁻¹ * ∑ j : Fin (2 * m + 1),
        ‖podSnapshot T m u₀ j -
          ritzProj hB (podSpace (podSnapshot T m u₀) σ a ℓ hℓ) (podSnapshot T m u₀ j)‖ ^ 2 ≤
      3 * (β₀ / κ₀) ^ 2 * podTailEnergy (podSnapshot T m u₀) σ ℓ := by
  let y := podSnapshot T m u₀
  let W := podSpace y σ a ℓ hℓ
  let P := ritzProj hB W
  have hM : 0 < 2 * m + 1 := Nat.succ_pos (2 * m)
  have hCea : ∀ j : Fin (2 * m + 1),
      ‖y j - P (y j)‖ ^ 2 ≤
        (β₀ / κ₀) ^ 2 * ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2 := by
    intro j
    have h1 := norm_sub_ritzProj_le hB W hβ₀ hκ₀ hbdd hcoer (y j)
      (podProject_podBasis_mem_podSpace y σ a ℓ hℓ (y j))
    have hrhs_nn : 0 ≤ (β₀ / κ₀) * ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ :=
      mul_nonneg (div_nonneg hβ₀ hκ₀.le) (norm_nonneg _)
    calc ‖y j - P (y j)‖ ^ 2
        ≤ ((β₀ / κ₀) * ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (β₀ / κ₀) ^ 2 * ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2 := by
          ring
  have hsum_le : ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2 ≤
      (β₀ / κ₀) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * podTailEnergy y σ ℓ := by
    have h1 : ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2 ≤
        ∑ j : Fin (2 * m + 1), (β₀ / κ₀) ^ 2 *
          ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hCea j
    rw [← Finset.mul_sum] at h1
    have havg := pod_snapshot_avg_error_eq_tail_sum hM y heig ℓ hℓ
    have hM_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hsum_eq : ∑ j : Fin (2 * m + 1),
        ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2 =
        ((2 * m + 1 : ℕ) : ℝ) * podTailEnergy y σ ℓ := by
      calc ∑ j : Fin (2 * m + 1),
            ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2
          = ((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (2 * m + 1),
                ‖y j - ReducedOrder.podProject (podBasis y σ a ℓ hℓ) (y j)‖ ^ 2) := by
              rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
        _ = ((2 * m + 1 : ℕ) : ℝ) * podTailEnergy y σ ℓ := by rw [havg]
    rw [hsum_eq] at h1
    linarith [h1]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hratio : (m : ℝ)⁻¹ * ((2 * m + 1 : ℕ) : ℝ) ≤ 3 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hm_pos]
    push_cast
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hσ_nonneg := ((ReducedOrder.isCorrelationEigenSystem_def _ _ _).mp heig).2.1
  have htail_nn : 0 ≤ podTailEnergy y σ ℓ := podTailEnergy_nonneg y hσ_nonneg ℓ
  have hconst_nn : 0 ≤ (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := mul_nonneg (sq_nonneg _) htail_nn
  calc (m : ℝ)⁻¹ * ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ((β₀ / κ₀) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * podTailEnergy y σ ℓ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    _ = ((m : ℝ)⁻¹ * ((2 * m + 1 : ℕ) : ℝ)) * ((β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ) := by ring
    _ ≤ 3 * ((β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ) :=
        mul_le_mul_of_nonneg_right hratio hconst_nn
    _ = 3 * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := by ring

/-- **Ritz projection solution error on the snapshot time grid**:
$\frac{1}{m} \sum_{k=0}^m \|u_0(t_k) - P^\ell u_0(t_k)\|_V^2 \le
3 \left(\frac{\beta_0}{\kappa_0}\right)^2 \sum_{j=\ell}^{n-1} \sigma_j$. -/
theorem pod_ritz_solution_error {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {β₀ κ₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀)
    (hbdd : ∀ x y : V, |B x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ B v v)
    (T : ℝ) {m : ℕ} (hm : 0 < m) (u₀ : ℝ → V) {σ : Fin (2 * m + 1) → ℝ}
    {a : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) :
    (m : ℝ)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ‖u₀ (timeNode T m k) -
          ritzProj hB (podSpace (podSnapshot T m u₀) σ a ℓ hℓ) (u₀ (timeNode T m k))‖ ^ 2 ≤
      3 * (β₀ / κ₀) ^ 2 * podTailEnergy (podSnapshot T m u₀) σ ℓ := by
  let y := podSnapshot T m u₀
  let P := ritzProj hB (podSpace y σ a ℓ hℓ)
  let S₀ : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ j.val ≤ m)
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), ‖u₀ (timeNode T m k) - P (u₀ (timeNode T m k))‖ ^ 2 =
      ∑ j ∈ S₀, ‖y j - P (y j)‖ ^ 2 := by
    symm
    refine Finset.sum_nbij (fun j ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
      (fun j hj ↦ ?_)
    · have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_le⟩, rfl⟩
    · have hj_eq : y j = u₀ (timeNode T m j.val) :=
        podSnapshot_le T m u₀ (Finset.mem_filter.mp hj).2
      rw [hj_eq]
  have hsub_le : ∑ j ∈ S₀, ‖y j - P (y j)‖ ^ 2 ≤ ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₀) fun _ _ _ ↦ sq_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  calc (m : ℝ)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ‖u₀ (timeNode T m k) - P (u₀ (timeNode T m k))‖ ^ 2
      = (m : ℝ)⁻¹ * ∑ j ∈ S₀, ‖y j - P (y j)‖ ^ 2 := by rw [hsum_eq]
    _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsub_le hm_nonneg
    _ ≤ 3 * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ :=
        pod_ritz_snapshot_sum_le hB hβ₀ hκ₀ hbdd hcoer T hm u₀ heig ℓ hℓ

/-- **Ritz projection discrete time-derivative error**:
$\frac{1}{m} \sum_{k=1}^m \|\overline{\partial} u_0(t_k) -
P^\ell \overline{\partial} u_0(t_k)\|_V^2 \le
3 \left(\frac{\beta_0}{\kappa_0}\right)^2 \sum_{j=\ell}^{n-1} \sigma_j$. -/
theorem pod_ritz_derivative_error {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {β₀ κ₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀)
    (hbdd : ∀ x y : V, |B x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ B v v)
    (T : ℝ) {m : ℕ} (hm : 0 < m) (u₀ : ℝ → V) {σ : Fin (2 * m + 1) → ℝ}
    {a : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) :
    (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m,
        ‖discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) k -
          ritzProj hB (podSpace (podSnapshot T m u₀) σ a ℓ hℓ)
            (discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) k)‖ ^ 2 ≤
      3 * (β₀ / κ₀) ^ 2 * podTailEnergy (podSnapshot T m u₀) σ ℓ := by
  let y := podSnapshot T m u₀
  let P := ritzProj hB (podSpace y σ a ℓ hℓ)
  let d : ℕ → V := fun k ↦
    discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) k
  let S₁ : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ m < j.val)
  have hsum_eq : ∑ k ∈ Finset.Icc 1 m, ‖d k - P (d k)‖ ^ 2 =
      ∑ j ∈ S₁, ‖y j - P (y j)‖ ^ 2 := by
    symm
    refine Finset.sum_nbij (fun j ↦ j.val - m) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · have hj_gt : m < j.val := (Finset.mem_filter.mp hj).2
      have hj_le : j.val ≤ 2 * m := Nat.lt_succ_iff.mp j.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hj₁_gt : m < j₁.val := (Finset.mem_filter.mp hj₁).2
      have hj₂_gt : m < j₂.val := (Finset.mem_filter.mp hj₂).2
      have hsub : j₁.val - m = j₂.val - m := h
      exact Fin.ext (by omega)
    · obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      refine ⟨⟨m + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change m < m + k
        omega
      · change (m + k) - m = k
        omega
    · have hj_eq : y j = d (j.val - m) :=
        podSnapshot_gt T m u₀ (Finset.mem_filter.mp hj).2
      rw [hj_eq]
  have hsub_le : ∑ j ∈ S₁, ‖y j - P (y j)‖ ^ 2 ≤ ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁) fun _ _ _ ↦ sq_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  calc (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖d k - P (d k)‖ ^ 2
      = (m : ℝ)⁻¹ * ∑ j ∈ S₁, ‖y j - P (y j)‖ ^ 2 := by rw [hsum_eq]
    _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin (2 * m + 1), ‖y j - P (y j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsub_le hm_nonneg
    _ ≤ 3 * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ :=
        pod_ritz_snapshot_sum_le hB hβ₀ hκ₀ hbdd hcoer T hm u₀ heig ℓ hℓ

end RitzProjection

/-! ### Backward Euler–Galerkin Discretization, Matrix Form, and Zarantonello Existence -/

section GalerkinScheme

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Backward Euler–Galerkin discrete solution predicate on a subspace $W \subseteq V$:
1. $U_k \in W$ for all $0 \le k \le m$;
2. $\langle \iota U_0, \iota \psi \rangle_H = \langle \iota \varphi, \iota \psi \rangle_H$
   for all $\psi \in W$;
3. $\langle \iota (\overline{\partial} U_k), \iota \psi \rangle_H + a(U_k, \psi) +
   \langle F(U_k), \iota \psi \rangle_H = \langle f(t_k), \iota \psi \rangle_H$ for all
   $1 \le k \le m$ and $\psi \in W$. -/
def IsPodGalerkinScheme (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (m : ℕ) (W : Submodule ℝ V) (U : ℕ → V) : Prop :=
  (∀ k ≤ m, U k ∈ W) ∧
    (∀ ψ ∈ W, ⟪ι (U 0), ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) ∧
    (∀ k ∈ Finset.Icc 1 m, ∀ ψ ∈ W,
      ⟪ι (discreteBackwardDiff (timeStep T m) U k), ι ψ⟫_ℝ + a (U k) ψ + ⟪F (U k), ι ψ⟫_ℝ =
        ⟪f (timeNode T m k), ι ψ⟫_ℝ)

/-- Definitional equality for `Papers.arxiv_2607_23212.IsPodGalerkinScheme`. -/
theorem isPodGalerkinScheme_def (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (m : ℕ) (W : Submodule ℝ V) (U : ℕ → V) :
    IsPodGalerkinScheme ι a F f φ T m W U =
      ((∀ k ≤ m, U k ∈ W) ∧
        (∀ ψ ∈ W, ⟪ι (U 0), ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) ∧
        (∀ k ∈ Finset.Icc 1 m, ∀ ψ ∈ W,
          ⟪ι (discreteBackwardDiff (timeStep T m) U k), ι ψ⟫_ℝ + a (U k) ψ + ⟪F (U k), ι ψ⟫_ℝ =
            ⟪f (timeNode T m k), ι ψ⟫_ℝ)) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsPodGalerkinScheme`. -/
@[simp, grind =]
theorem isPodGalerkinScheme_iff (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (m : ℕ) (W : Submodule ℝ V) (U : ℕ → V) :
    IsPodGalerkinScheme ι a F f φ T m W U ↔
      (∀ k ≤ m, U k ∈ W) ∧
        (∀ ψ ∈ W, ⟪ι (U 0), ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) ∧
        (∀ k ∈ Finset.Icc 1 m, ∀ ψ ∈ W,
          ⟪ι (discreteBackwardDiff (timeStep T m) U k), ι ψ⟫_ℝ + a (U k) ψ + ⟪F (U k), ι ψ⟫_ℝ =
            ⟪f (timeNode T m k), ι ψ⟫_ℝ) := by
  exact Iff.rfl

/-- Subspace membership of `U k` for a Backward Euler–Galerkin scheme solution. -/
theorem IsPodGalerkinScheme.mem {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {m : ℕ} {W : Submodule ℝ V} {U : ℕ → V}
    (h : IsPodGalerkinScheme ι a F f φ T m W U) {k : ℕ} (hk : k ≤ m) : U k ∈ W :=
  h.1 k hk

/-- Initial $H$-orthogonal projection identity for a Backward Euler–Galerkin scheme solution. -/
theorem IsPodGalerkinScheme.init_eq {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {m : ℕ} {W : Submodule ℝ V} {U : ℕ → V}
    (h : IsPodGalerkinScheme ι a F f φ T m W U) {ψ : V} (hψ : ψ ∈ W) :
    ⟪ι (U 0), ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ :=
  h.2.1 ψ hψ

/-- Time-step variational identity for a Backward Euler–Galerkin scheme solution. -/
theorem IsPodGalerkinScheme.step_eq {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {m : ℕ} {W : Submodule ℝ V} {U : ℕ → V}
    (h : IsPodGalerkinScheme ι a F f φ T m W U) {k : ℕ} (hk : k ∈ Finset.Icc 1 m) {ψ : V}
    (hψ : ψ ∈ W) :
    ⟪ι (discreteBackwardDiff (timeStep T m) U k), ι ψ⟫_ℝ + a (U k) ψ + ⟪F (U k), ι ψ⟫_ℝ =
      ⟪f (timeNode T m k), ι ψ⟫_ℝ :=
  h.2.2 k hk ψ hψ

/-- Initial $H$-norm contraction bound $\|\iota U_0\|_H \le \|\iota \varphi\|_H$ for any Backward
Euler–Galerkin solution. -/
theorem norm_init_le_of_isPodGalerkinScheme {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {m : ℕ} {W : Submodule ℝ V} {U : ℕ → V}
    (h : IsPodGalerkinScheme ι a F f φ T m W U) :
    ‖ι (U 0)‖ ≤ ‖ι φ‖ := by
  have hinit := h.init_eq (h.mem (Nat.zero_le m))
  have hsq : ‖ι (U 0)‖ ^ 2 ≤ ‖ι φ‖ * ‖ι (U 0)‖ := by
    calc ‖ι (U 0)‖ ^ 2 = ⟪ι (U 0), ι (U 0)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪ι φ, ι (U 0)⟫_ℝ := hinit
      _ ≤ |⟪ι φ, ι (U 0)⟫_ℝ| := le_abs_self _
      _ ≤ ‖ι φ‖ * ‖ι (U 0)‖ := abs_real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (ι (U 0))) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

/-! #### Matrix Form in a POD Basis -/

/-- The $\ell \times \ell$ POD mass matrix $M_{ij} = \langle \iota \psi_j, \iota \psi_i \rangle_H$.
-/
def podMassMatrix {ℓ : ℕ} (ι : V →L[ℝ] H) (ψ : Fin ℓ → V) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦ ⟪ι (ψ j), ι (ψ i)⟫_ℝ

/-- Defining formula for `Papers.arxiv_2607_23212.podMassMatrix`. -/
theorem podMassMatrix_def {ℓ : ℕ} (ι : V →L[ℝ] H) (ψ : Fin ℓ → V) :
    podMassMatrix ι ψ = Matrix.of fun i j ↦ ⟪ι (ψ j), ι (ψ i)⟫_ℝ := by rfl

/-- Entry formula for `Papers.arxiv_2607_23212.podMassMatrix`. -/
@[simp, grind =]
theorem podMassMatrix_apply {ℓ : ℕ} (ι : V →L[ℝ] H) (ψ : Fin ℓ → V) (i j : Fin ℓ) :
    podMassMatrix ι ψ i j = ⟪ι (ψ j), ι (ψ i)⟫_ℝ := by rfl

/-- The $\ell \times \ell$ POD stiffness matrix $A_{ij} = a(\psi_j, \psi_i)$. -/
def podStiffnessMatrix {ℓ : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ψ : Fin ℓ → V) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦ a (ψ j) (ψ i)

/-- Defining formula for `Papers.arxiv_2607_23212.podStiffnessMatrix`. -/
theorem podStiffnessMatrix_def {ℓ : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ψ : Fin ℓ → V) :
    podStiffnessMatrix a ψ = Matrix.of fun i j ↦ a (ψ j) (ψ i) := by rfl

/-- Entry formula for `Papers.arxiv_2607_23212.podStiffnessMatrix`. -/
@[simp, grind =]
theorem podStiffnessMatrix_apply {ℓ : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ψ : Fin ℓ → V) (i j : Fin ℓ) :
    podStiffnessMatrix a ψ i j = a (ψ j) (ψ i) := by rfl

/-- The reduced nonlinear vector $\mathbf{F}_i(c) = \langle F(\sum_j c_j \psi_j), \iota \psi_i
\rangle_H$. -/
def podNonlinearVec {ℓ : ℕ} (ι : V →L[ℝ] H) (F : V → H) (ψ : Fin ℓ → V) (c : Fin ℓ → ℝ) :
    Fin ℓ → ℝ :=
  fun i ↦ ⟪F (∑ j : Fin ℓ, c j • ψ j), ι (ψ i)⟫_ℝ

/-- Defining formula for `Papers.arxiv_2607_23212.podNonlinearVec`. -/
theorem podNonlinearVec_def {ℓ : ℕ} (ι : V →L[ℝ] H) (F : V → H) (ψ : Fin ℓ → V) (c : Fin ℓ → ℝ) :
    podNonlinearVec ι F ψ c = fun i ↦ ⟪F (∑ j : Fin ℓ, c j • ψ j), ι (ψ i)⟫_ℝ := by rfl

/-- Component formula for `Papers.arxiv_2607_23212.podNonlinearVec`. -/
@[simp, grind =]
theorem podNonlinearVec_apply {ℓ : ℕ} (ι : V →L[ℝ] H) (F : V → H) (ψ : Fin ℓ → V)
    (c : Fin ℓ → ℝ) (i : Fin ℓ) :
    podNonlinearVec ι F ψ c i = ⟪F (∑ j : Fin ℓ, c j • ψ j), ι (ψ i)⟫_ℝ := by rfl

/-- The reduced forcing vector $\mathbf{g}_i = \langle g, \iota \psi_i \rangle_H$. -/
def podForcingVec {ℓ : ℕ} (ι : V →L[ℝ] H) (ψ : Fin ℓ → V) (g : H) : Fin ℓ → ℝ :=
  fun i ↦ ⟪g, ι (ψ i)⟫_ℝ

/-- Defining formula for `Papers.arxiv_2607_23212.podForcingVec`. -/
theorem podForcingVec_def {ℓ : ℕ} (ι : V →L[ℝ] H) (ψ : Fin ℓ → V) (g : H) :
    podForcingVec ι ψ g = fun i ↦ ⟪g, ι (ψ i)⟫_ℝ := by rfl

/-- Component formula for `Papers.arxiv_2607_23212.podForcingVec`. -/
@[simp, grind =]
theorem podForcingVec_apply {ℓ : ℕ} (ι : V →L[ℝ] H) (ψ : Fin ℓ → V) (g : H) (i : Fin ℓ) :
    podForcingVec ι ψ g i = ⟪g, ι (ψ i)⟫_ℝ := by rfl

omit [InnerProductSpace ℝ H] in
private lemma podStiffness_mulVec_eq {ℓ : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ψ : Fin ℓ → V)
    (d : Fin ℓ → ℝ) (i : Fin ℓ) :
    a (∑ j : Fin ℓ, d j • ψ j) (ψ i) = (podStiffnessMatrix a ψ *ᵥ d) i := by
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, podStiffnessMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Matrix-form equivalence** for the Backward Euler–Galerkin scheme on
`ReducedOrder.podSubspace ψ`: a coordinate trajectory $U_k = \sum_{j=0}^{\ell-1} c_k(j)\psi_j$
satisfies `Papers.arxiv_2607_23212.IsPodGalerkinScheme` if and only if $M \mathbf{c}_0 =
\mathbf{f}_{\varphi}$
and $(\Delta t)^{-1} M (\mathbf{c}_k - \mathbf{c}_{k-1}) + A \mathbf{c}_k +
\mathbf{F}(\mathbf{c}_k) = \mathbf{f}(t_k)$ for all $1 \le k \le m$. -/
theorem isPodGalerkinScheme_iff_matrix_form {ℓ : ℕ} (ι : V →L[ℝ] H)
    (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H) (φ : V) (T : ℝ) (m : ℕ)
    (ψ : Fin ℓ → V) (c : ℕ → Fin ℓ → ℝ) :
    IsPodGalerkinScheme ι a F f φ T m (Submodule.span ℝ (Set.range ψ))
        (fun k ↦ ∑ j : Fin ℓ, c k j • ψ j) ↔
      podMassMatrix ι ψ *ᵥ c 0 = podForcingVec ι ψ (ι φ) ∧
      ∀ k ∈ Finset.Icc 1 m,
        (timeStep T m)⁻¹ • (podMassMatrix ι ψ *ᵥ (c k - c (k - 1))) +
            podStiffnessMatrix a ψ *ᵥ c k + podNonlinearVec ι F ψ (c k) =
          podForcingVec ι ψ (f (timeNode T m k)) := by
  have hmem : ∀ k : ℕ, ∑ j : Fin ℓ, c k j • ψ j ∈ Submodule.span ℝ (Set.range ψ) := fun k ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmass : ∀ (d : Fin ℓ → ℝ) (i : Fin ℓ),
      ⟪ι (∑ j : Fin ℓ, d j • ψ j), ι (ψ i)⟫_ℝ = (podMassMatrix ι ψ *ᵥ d) i := fun d i ↦ by
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct,
      podMassMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdiff : ∀ k : ℕ,
      discreteBackwardDiff (timeStep T m) (fun r ↦ ∑ j : Fin ℓ, c r j • ψ j) k =
        (timeStep T m)⁻¹ • ∑ j : Fin ℓ, (c k - c (k - 1)) j • ψ j := fun k ↦ by
    rw [discreteBackwardDiff_def, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul (c k j) (c (k - 1) j) (ψ j)).symm
  rw [isPodGalerkinScheme_iff]
  constructor
  · rintro ⟨_, hinit, hstep⟩
    refine ⟨?_, ?_⟩
    · ext i
      rw [← hmass (c 0) i, podForcingVec_apply]
      exact hinit (ψ i) (Submodule.subset_span ⟨i, rfl⟩)
    · intro k hk
      ext i
      have hvar := hstep k hk (ψ i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hdiff k, map_smul, real_inner_smul_left, hmass (c k - c (k - 1)) i,
        podStiffness_mulVec_eq a ψ (c k) i] at hvar
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, podNonlinearVec_apply,
        podForcingVec_apply] using hvar
  · rintro ⟨hinit, hstep⟩
    refine ⟨fun k _ ↦ hmem k, ?_, ?_⟩
    · intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨d, rfl⟩ := hv
      have hterm : ∀ i : Fin ℓ, ⟪ι (∑ j : Fin ℓ, c 0 j • ψ j), ι (ψ i)⟫_ℝ =
          ⟪ι φ, ι (ψ i)⟫_ℝ := fun i ↦ by
        have hi := congr_fun hinit i
        rw [← hmass (c 0) i, podForcingVec_apply] at hi
        exact hi
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ ↦ by
        congr 1
        simpa only [map_sum, map_smul] using hterm i
    · intro k hk v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨d, rfl⟩ := hv
      have hk_eq := hstep k hk
      have hterm : ∀ i : Fin ℓ,
          ⟪ι (discreteBackwardDiff (timeStep T m) (fun r ↦ ∑ j : Fin ℓ, c r j • ψ j) k),
            ι (ψ i)⟫_ℝ + a (∑ j : Fin ℓ, c k j • ψ j) (ψ i) +
            ⟪F (∑ j : Fin ℓ, c k j • ψ j), ι (ψ i)⟫_ℝ =
          ⟪f (timeNode T m k), ι (ψ i)⟫_ℝ := fun i ↦ by
        have hi := congr_fun hk_eq i
        rw [hdiff k, map_smul, real_inner_smul_left, hmass (c k - c (k - 1)) i,
          podStiffness_mulVec_eq a ψ (c k) i]
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, podNonlinearVec_apply,
          podForcingVec_apply] using hi
      have hlhs :
          ⟪ι (discreteBackwardDiff (timeStep T m) (fun r ↦ ∑ j : Fin ℓ, c r j • ψ j) k),
              ι (∑ i : Fin ℓ, d i • ψ i)⟫_ℝ +
            a (∑ j : Fin ℓ, c k j • ψ j) (∑ i : Fin ℓ, d i • ψ i) +
            ⟪F (∑ j : Fin ℓ, c k j • ψ j), ι (∑ i : Fin ℓ, d i • ψ i)⟫_ℝ =
          ∑ i : Fin ℓ, d i *
            (⟪ι (discreteBackwardDiff (timeStep T m) (fun r ↦ ∑ j : Fin ℓ, c r j • ψ j) k),
                ι (ψ i)⟫_ℝ +
              a (∑ j : Fin ℓ, c k j • ψ j) (ψ i) +
              ⟪F (∑ j : Fin ℓ, c k j • ψ j), ι (ψ i)⟫_ℝ) := by
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul,
          ← Finset.sum_add_distrib, mul_add]
      have hrhs :
          ⟪f (timeNode T m k), ι (∑ i : Fin ℓ, d i • ψ i)⟫_ℝ =
            ∑ i : Fin ℓ, d i * ⟪f (timeNode T m k), ι (ψ i)⟫_ℝ := by
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
      rw [hlhs, hrhs]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]

/-! #### Zarantonello Existence and Step Uniqueness -/

/-- Existence of an initial Galerkin projection $U_0 \in W$ satisfying
$\langle \iota U_0, \iota \psi \rangle_H = \langle \iota \varphi, \iota \psi \rangle_H$ for
all $\psi \in W$, with unique image $\iota U_0 \in H$ (and unique $U_0 \in W$ whenever $\iota$ is
injective). -/
theorem existsUnique_podGalerkinInit_image [CompleteSpace H]
    (ι : V →L[ℝ] H) (φ : V) (W : Submodule ℝ V)
    (hclosed : IsClosed ((Submodule.map ι.toLinearMap W : Submodule ℝ H) : Set H)) :
    ∃ U₀ ∈ W, (∀ ψ ∈ W, ⟪ι U₀, ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) ∧
      ∀ U' ∈ W, (∀ ψ ∈ W, ⟪ι U', ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) → ι U' = ι U₀ := by
  let K : ClosedSubmodule ℝ H :=
    ⟨Submodule.map ι.toLinearMap W, hclosed⟩
  let P : H := K.toSubmodule.starProjection (ι φ)
  have hP_mem : P ∈ Submodule.map ι.toLinearMap W := K.toSubmodule.starProjection_apply_mem (ι φ)
  obtain ⟨U₀, hU₀W, hU₀_eq⟩ := Submodule.mem_map.mp hP_mem
  have hP_eq : P = ι U₀ := hU₀_eq.symm
  have hU₀_orth : ∀ ψ ∈ W, ⟪ι U₀, ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ := by
    intro ψ hψ
    have hproj : ⟪ι φ - P, ι ψ⟫_ℝ = 0 :=
      K.toSubmodule.starProjection_inner_eq_zero (ι φ) (ι ψ) (Submodule.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    rw [hP_eq, inner_sub_left] at hproj
    linarith
  refine ⟨U₀, hU₀W, hU₀_orth, fun U' hU'W hU' ↦ ?_⟩
  have hU'_mem : ι U' ∈ K.toSubmodule := Submodule.mem_map.mpr ⟨U', hU'W, rfl⟩
  have hU'_orth : ∀ w ∈ K.toSubmodule, ⟪ι φ - ι U', w⟫_ℝ = 0 := by
    rintro _ ⟨ψ, hψW, rfl⟩
    have heq : ⟪ι U', ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ := hU' ψ hψW
    change ⟪ι φ - ι U', ι ψ⟫_ℝ = 0
    rw [inner_sub_left, heq, sub_self]
  have hU'_eq : P = ι U' := K.toSubmodule.eq_starProjection_of_mem_of_inner_eq_zero hU'_mem hU'_orth
  rw [← hU'_eq, hP_eq]

/-- Existence of a unique initial Galerkin projection $U_0 \in W$ when $W$ is finite-dimensional
(so $\iota(W)$ is finite-dimensional and closed in $H$). -/
theorem exists_podGalerkinInit_of_finiteDimensional [CompleteSpace H]
    (ι : V →L[ℝ] H) (φ : V) (W : Submodule ℝ V) [Module.Finite ℝ W] :
    ∃ U₀ ∈ W, (∀ ψ ∈ W, ⟪ι U₀, ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) ∧
      ∀ U' ∈ W, (∀ ψ ∈ W, ⟪ι U', ι ψ⟫_ℝ = ⟪ι φ, ι ψ⟫_ℝ) → ι U' = ι U₀ := by
  have : Module.Finite ℝ (Submodule.map ι.toLinearMap W) := Module.Finite.map W ι.toLinearMap
  exact existsUnique_podGalerkinInit_image ι φ W
    (Submodule.isClosed_of_finiteDimensional (Submodule.map ι.toLinearMap W))

end GalerkinScheme

section PodSpaceMatrixAndExistence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Matrix-form equivalence** on a POD subspace `Papers.arxiv_2607_23212.podSpace` (specializing
`Papers.arxiv_2607_23212.isPodGalerkinScheme_iff_matrix_form` via
`ReducedOrder.podSubspace_def`). -/
theorem isPodGalerkinScheme_podSpace_iff_matrix_form {M : ℕ}
    (y : Fin M → V) (σ : Fin M → ℝ) (a_eig : Fin M → Fin M → ℝ) (ℓ : ℕ)
    (hℓ : ℓ ≤ snapshotSpanDim y) (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H)
    (f : ℝ → H) (φ : V) (T : ℝ) (m : ℕ) (c : ℕ → Fin ℓ → ℝ) :
    IsPodGalerkinScheme ι a F f φ T m (podSpace y σ a_eig ℓ hℓ)
        (fun k ↦ ∑ j : Fin ℓ, c k j • podBasis y σ a_eig ℓ hℓ j) ↔
      podMassMatrix ι (podBasis y σ a_eig ℓ hℓ) *ᵥ c 0 =
          podForcingVec ι (podBasis y σ a_eig ℓ hℓ) (ι φ) ∧
      ∀ k ∈ Finset.Icc 1 m,
        (timeStep T m)⁻¹ •
            (podMassMatrix ι (podBasis y σ a_eig ℓ hℓ) *ᵥ (c k - c (k - 1))) +
            podStiffnessMatrix a (podBasis y σ a_eig ℓ hℓ) *ᵥ c k +
            podNonlinearVec ι F (podBasis y σ a_eig ℓ hℓ) (c k) =
          podForcingVec ι (podBasis y σ a_eig ℓ hℓ) (f (timeNode T m k)) := by
  rw [podSpace_def, ReducedOrder.podSubspace_def]
  exact isPodGalerkinScheme_iff_matrix_form ι a F f φ T m (podBasis y σ a_eig ℓ hℓ) c

/-- **Unique solvability of each Backward Euler–Galerkin time step** via Zarantonello's theorem:
under coercivity $\kappa_0 \|v\|^2 \le a(v, v)$, continuity $|a(x, y)| \le \beta_0 \|x\| \|y\|$,
cross-space Lipschitz bound $\|F(u) - F(v)\| \le L_0 \|u - v\|$, and the step-size condition
$\frac{L_0^2}{2 \kappa_0} \Delta t < 1$, for every $U_{\mathrm{prev}} \in V$ and $g \in H$ there
exists a unique $U_{\mathrm{next}} \in W$ solving the nonlinear Backward Euler–Galerkin step. -/
theorem existsUnique_podGalerkinStep (ι : V →L[ℝ] H)
    (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H)
    {T β₀ κ₀ L₀ : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m)
    (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀) (hL₀ : 0 ≤ L₀)
    (hstep : timeStep T m * (L₀ ^ 2 / (2 * κ₀)) < 1)
    (hbdd : ∀ x y : V, |a x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ a v v)
    (hLipF : ∀ u v : V, ‖F u - F v‖ ≤ L₀ * ‖u - v‖)
    (W : Submodule ℝ V) [CompleteSpace W] (U_prev : V) (g : H) :
    ∃! U_next : V, U_next ∈ W ∧ ∀ ψ ∈ W,
      ⟪ι ((timeStep T m)⁻¹ • (U_next - U_prev)), ι ψ⟫_ℝ + a U_next ψ + ⟪F U_next, ι ψ⟫_ℝ =
        ⟪g, ι ψ⟫_ℝ := by
  have hdt : 0 < timeStep T m := timeStep_pos hT hm
  let ιW : W →L[ℝ] H := ι.comp W.subtypeL
  let A : W → W := fun u ↦
    (InnerProductSpace.toDual ℝ W).symm (LinearMap.mkContinuous
      { toFun := fun ψ ↦
          ⟪ιW u, ιW ψ⟫_ℝ + timeStep T m * a u.1 ψ.1 + timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ
        map_add' := fun ψ₁ ψ₂ ↦ by
          simp only [Submodule.coe_add, map_add, inner_add_right]
          ring
        map_smul' := fun r ψ ↦ by
          simp only [SetLike.val_smul, map_smul, real_inner_smul_right, RingHom.id_apply,
            smul_eq_mul]
          ring }
      (‖ιW u‖ * ‖ιW‖ + timeStep T m * β₀ * ‖u‖ + timeStep T m * ‖F u.1‖ * ‖ιW‖)
      (fun ψ ↦ by
        have h1 : |⟪ιW u, ιW ψ⟫_ℝ| ≤ ‖ιW u‖ * ‖ιW‖ * ‖ψ‖ := by
          calc |⟪ιW u, ιW ψ⟫_ℝ| ≤ ‖ιW u‖ * ‖ιW ψ‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖ιW u‖ * (‖ιW‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (ιW.le_opNorm ψ) (norm_nonneg _)
            _ = ‖ιW u‖ * ‖ιW‖ * ‖ψ‖ := by ring
        have h2 : |timeStep T m * a u.1 ψ.1| ≤ timeStep T m * β₀ * ‖u‖ * ‖ψ‖ := by
          rw [abs_mul, abs_of_pos hdt]
          have hbu : |a u.1 ψ.1| ≤ β₀ * ‖u‖ * ‖ψ‖ := hbdd u.1 ψ.1
          calc timeStep T m * |a u.1 ψ.1|
              ≤ timeStep T m * (β₀ * ‖u‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left hbu hdt.le
            _ = timeStep T m * β₀ * ‖u‖ * ‖ψ‖ := by ring
        have h3 : |timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ| ≤ timeStep T m * ‖F u.1‖ * ‖ιW‖ * ‖ψ‖ := by
          rw [abs_mul, abs_of_pos hdt]
          calc timeStep T m * |⟪F u.1, ιW ψ⟫_ℝ|
              ≤ timeStep T m * (‖F u.1‖ * ‖ιW ψ‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hdt.le
            _ ≤ timeStep T m * (‖F u.1‖ * (‖ιW‖ * ‖ψ‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (ιW.le_opNorm ψ) (norm_nonneg _)) hdt.le
            _ = timeStep T m * ‖F u.1‖ * ‖ιW‖ * ‖ψ‖ := by ring
        have habs :
            |⟪ιW u, ιW ψ⟫_ℝ + timeStep T m * a u.1 ψ.1 + timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ| ≤
              (|⟪ιW u, ιW ψ⟫_ℝ| + |timeStep T m * a u.1 ψ.1|) + |timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        calc ‖⟪ιW u, ιW ψ⟫_ℝ + timeStep T m * a u.1 ψ.1 + timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ‖
            = |⟪ιW u, ιW ψ⟫_ℝ + timeStep T m * a u.1 ψ.1 + timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ| :=
              Real.norm_eq_abs _
          _ ≤ (|⟪ιW u, ιW ψ⟫_ℝ| + |timeStep T m * a u.1 ψ.1|) + |timeStep T m * ⟪F u.1, ιW ψ⟫_ℝ| :=
              habs
          _ ≤ (‖ιW u‖ * ‖ιW‖ * ‖ψ‖ + timeStep T m * β₀ * ‖u‖ * ‖ψ‖) +
                timeStep T m * ‖F u.1‖ * ‖ιW‖ * ‖ψ‖ := add_le_add (add_le_add h1 h2) h3
          _ = (‖ιW u‖ * ‖ιW‖ + timeStep T m * β₀ * ‖u‖ + timeStep T m * ‖F u.1‖ * ‖ιW‖) * ‖ψ‖ := by
              ring))
  let rhs_clm : StrongDual ℝ W := LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟪ι U_prev, ιW ψ⟫_ℝ + timeStep T m * ⟪g, ιW ψ⟫_ℝ
      map_add' := fun ψ₁ ψ₂ ↦ by simp only [map_add, inner_add_right]; ring
      map_smul' := fun r ψ ↦ by
        simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    ((‖ι U_prev‖ + timeStep T m * ‖g‖) * ‖ιW‖)
    (fun ψ ↦ by
      have h1 : |⟪ι U_prev, ιW ψ⟫_ℝ| ≤ ‖ι U_prev‖ * ‖ιW‖ * ‖ψ‖ := by
        calc |⟪ι U_prev, ιW ψ⟫_ℝ| ≤ ‖ι U_prev‖ * ‖ιW ψ‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖ι U_prev‖ * (‖ιW‖ * ‖ψ‖) :=
              mul_le_mul_of_nonneg_left (ιW.le_opNorm ψ) (norm_nonneg _)
          _ = ‖ι U_prev‖ * ‖ιW‖ * ‖ψ‖ := by ring
      have h2 : |timeStep T m * ⟪g, ιW ψ⟫_ℝ| ≤ timeStep T m * ‖g‖ * ‖ιW‖ * ‖ψ‖ := by
        rw [abs_mul, abs_of_pos hdt]
        calc timeStep T m * |⟪g, ιW ψ⟫_ℝ|
            ≤ timeStep T m * (‖g‖ * ‖ιW ψ‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hdt.le
          _ ≤ timeStep T m * (‖g‖ * (‖ιW‖ * ‖ψ‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (ιW.le_opNorm ψ) (norm_nonneg _)) hdt.le
          _ = timeStep T m * ‖g‖ * ‖ιW‖ * ‖ψ‖ := by ring
      calc ‖⟪ι U_prev, ιW ψ⟫_ℝ + timeStep T m * ⟪g, ιW ψ⟫_ℝ‖
          = |⟪ι U_prev, ιW ψ⟫_ℝ + timeStep T m * ⟪g, ιW ψ⟫_ℝ| := Real.norm_eq_abs _
        _ ≤ |⟪ι U_prev, ιW ψ⟫_ℝ| + |timeStep T m * ⟪g, ιW ψ⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖ι U_prev‖ * ‖ιW‖ * ‖ψ‖ + timeStep T m * ‖g‖ * ‖ιW‖ * ‖ψ‖ := add_le_add h1 h2
        _ = (‖ι U_prev‖ + timeStep T m * ‖g‖) * ‖ιW‖ * ‖ψ‖ := by ring)
  let rhs : W := (InnerProductSpace.toDual ℝ W).symm rhs_clm
  have hA_inner : ∀ u v ψ : W,
      ⟪A u - A v, ψ⟫_ℝ =
        ⟪ιW (u - v), ιW ψ⟫_ℝ + timeStep T m * a (u.1 - v.1) ψ.1 +
          timeStep T m * ⟪F u.1 - F v.1, ιW ψ⟫_ℝ := fun u v ψ ↦ by
    rw [inner_sub_left]
    simp only [A, InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sub, sub_apply, inner_sub_left]
    ring
  let lam : ℝ := timeStep T m * (κ₀ - timeStep T m * (L₀ ^ 2 / 2))
  have hlam_pos : 0 < lam := by
    have hgap : 0 < κ₀ - timeStep T m * (L₀ ^ 2 / 2) := by
      have h1 : timeStep T m * (L₀ ^ 2 / (2 * κ₀)) * κ₀ < 1 * κ₀ :=
        mul_lt_mul_of_pos_right hstep hκ₀
      have h2 : timeStep T m * (L₀ ^ 2 / (2 * κ₀)) * κ₀ = timeStep T m * (L₀ ^ 2 / 2) := by
        field_simp [hκ₀.ne']
      linarith
    exact mul_pos hdt hgap
  have hA_mono : IsStronglyMonotoneOperator lam A := by
    intro u v
    rw [hA_inner u v (u - v)]
    have hcoer_uv : κ₀ * ‖u - v‖ ^ 2 ≤ a (u.1 - v.1) (u.1 - v.1) := hcoer (u.1 - v.1)
    have hF_uv : ‖F u.1 - F v.1‖ ≤ L₀ * ‖u - v‖ := hLipF u.1 v.1
    have hcross : |⟪F u.1 - F v.1, ιW (u - v)⟫_ℝ| ≤ L₀ * ‖u - v‖ * ‖ιW (u - v)‖ := by
      calc |⟪F u.1 - F v.1, ιW (u - v)⟫_ℝ| ≤ ‖F u.1 - F v.1‖ * ‖ιW (u - v)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (L₀ * ‖u - v‖) * ‖ιW (u - v)‖ :=
            mul_le_mul_of_nonneg_right hF_uv (norm_nonneg _)
        _ = L₀ * ‖u - v‖ * ‖ιW (u - v)‖ := by ring
    have hyoung : timeStep T m * (L₀ * ‖u - v‖ * ‖ιW (u - v)‖) ≤
        ‖ιW (u - v)‖ ^ 2 + (timeStep T m) ^ 2 * (L₀ ^ 2 / 2) * ‖u - v‖ ^ 2 := by
      have hsq : 0 ≤ (‖ιW (u - v)‖ - (timeStep T m * L₀ / 2) * ‖u - v‖) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (1 - 1 / 4) * ‖ιW (u - v)‖ ^ 2 := by positivity
      have hexp :
          (‖ιW (u - v)‖ - (timeStep T m * L₀ / 2) * ‖u - v‖) ^ 2 =
            ‖ιW (u - v)‖ ^ 2 - timeStep T m * (L₀ * ‖u - v‖ * ‖ιW (u - v)‖) +
              (timeStep T m) ^ 2 * (L₀ ^ 2 / 4) * ‖u - v‖ ^ 2 := by ring
      have hq : 0 ≤ (timeStep T m) ^ 2 * (L₀ ^ 2 / 4) * ‖u - v‖ ^ 2 := by positivity
      linarith
    have hnorm_sq : ⟪ιW (u - v), ιW (u - v)⟫_ℝ = ‖ιW (u - v)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hneg_inner : -(timeStep T m * (L₀ * ‖u - v‖ * ‖ιW (u - v)‖)) ≤
        timeStep T m * ⟪F u.1 - F v.1, ιW (u - v)⟫_ℝ := by
      have h1 : -(L₀ * ‖u - v‖ * ‖ιW (u - v)‖) ≤ ⟪F u.1 - F v.1, ιW (u - v)⟫_ℝ := by
        linarith [(neg_le_abs _).trans hcross]
      calc -(timeStep T m * (L₀ * ‖u - v‖ * ‖ιW (u - v)‖))
          = timeStep T m * (-(L₀ * ‖u - v‖ * ‖ιW (u - v)‖)) := by ring
        _ ≤ timeStep T m * ⟪F u.1 - F v.1, ιW (u - v)⟫_ℝ :=
            mul_le_mul_of_nonneg_left h1 hdt.le
    have ha_mul : timeStep T m * (κ₀ * ‖u - v‖ ^ 2) ≤ timeStep T m * a (u.1 - v.1) (u.1 - v.1) :=
      mul_le_mul_of_nonneg_left hcoer_uv hdt.le
    have hlhs_eq : (u.1 - v.1 : V) = ((u - v : W) : V) := by rfl
    rw [hnorm_sq, ← hlhs_eq]
    calc lam * ‖u - v‖ ^ 2
        = timeStep T m * (κ₀ * ‖u - v‖ ^ 2) - (timeStep T m) ^ 2 * (L₀ ^ 2 / 2) * ‖u - v‖ ^ 2 := by
          dsimp only [lam]; ring
      _ ≤ timeStep T m * a (u.1 - v.1) (u.1 - v.1) +
            (‖ιW (u - v)‖ ^ 2 - timeStep T m * (L₀ * ‖u - v‖ * ‖ιW (u - v)‖)) := by
          linarith
      _ ≤ ‖ιW (u - v)‖ ^ 2 + timeStep T m * a (u.1 - v.1) (u.1 - v.1) +
            timeStep T m * ⟪F u.1 - F v.1, ιW (u - v)⟫_ℝ := by
          linarith
  let L_A : ℝ := ‖ιW‖ ^ 2 + timeStep T m * β₀ + timeStep T m * L₀ * ‖ιW‖
  have hL_A_nn : 0 ≤ L_A :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hdt.le hβ₀))
      (mul_nonneg (mul_nonneg hdt.le hL₀) (norm_nonneg ιW))
  have hA_lip : ∀ u v : W, ‖A u - A v‖ ≤ L_A * ‖u - v‖ := by
    intro u v
    have hdual : ‖A u - A v‖ = ‖(InnerProductSpace.toDual ℝ W) (A u - A v)‖ :=
      ((InnerProductSpace.toDual ℝ W).norm_map _).symm
    rw [hdual]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_A_nn (norm_nonneg _)) fun ψ ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, hA_inner u v ψ, Real.norm_eq_abs]
    have h1 : |⟪ιW (u - v), ιW ψ⟫_ℝ| ≤ ‖ιW‖ ^ 2 * ‖u - v‖ * ‖ψ‖ := by
      calc |⟪ιW (u - v), ιW ψ⟫_ℝ| ≤ ‖ιW (u - v)‖ * ‖ιW ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖ιW‖ * ‖u - v‖) * (‖ιW‖ * ‖ψ‖) :=
            mul_le_mul (ιW.le_opNorm _) (ιW.le_opNorm _) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖ιW‖ ^ 2 * ‖u - v‖ * ‖ψ‖ := by ring
    have h2 : |timeStep T m * a (u.1 - v.1) ψ.1| ≤ timeStep T m * β₀ * ‖u - v‖ * ‖ψ‖ := by
      rw [abs_mul, abs_of_pos hdt]
      have hbuv : |a (u.1 - v.1) ψ.1| ≤ β₀ * ‖u - v‖ * ‖ψ‖ := hbdd (u.1 - v.1) ψ.1
      calc timeStep T m * |a (u.1 - v.1) ψ.1|
          ≤ timeStep T m * (β₀ * ‖u - v‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left hbuv hdt.le
        _ = timeStep T m * β₀ * ‖u - v‖ * ‖ψ‖ := by ring
    have h3 : |timeStep T m * ⟪F u.1 - F v.1, ιW ψ⟫_ℝ| ≤
        timeStep T m * L₀ * ‖ιW‖ * ‖u - v‖ * ‖ψ‖ := by
      rw [abs_mul, abs_of_pos hdt]
      calc timeStep T m * |⟪F u.1 - F v.1, ιW ψ⟫_ℝ|
          ≤ timeStep T m * (‖F u.1 - F v.1‖ * ‖ιW ψ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hdt.le
        _ ≤ timeStep T m * ((L₀ * ‖u - v‖) * (‖ιW‖ * ‖ψ‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hLipF u.1 v.1) (ιW.le_opNorm ψ) (norm_nonneg _)
                (mul_nonneg hL₀ (norm_nonneg _)))
              hdt.le
        _ = timeStep T m * L₀ * ‖ιW‖ * ‖u - v‖ * ‖ψ‖ := by ring
    have habs :
        |⟪ιW (u - v), ιW ψ⟫_ℝ + timeStep T m * a (u.1 - v.1) ψ.1 +
            timeStep T m * ⟪F u.1 - F v.1, ιW ψ⟫_ℝ| ≤
          (|⟪ιW (u - v), ιW ψ⟫_ℝ| + |timeStep T m * a (u.1 - v.1) ψ.1|) +
            |timeStep T m * ⟪F u.1 - F v.1, ιW ψ⟫_ℝ| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    calc |⟪ιW (u - v), ιW ψ⟫_ℝ + timeStep T m * a (u.1 - v.1) ψ.1 +
            timeStep T m * ⟪F u.1 - F v.1, ιW ψ⟫_ℝ|
        ≤ (|⟪ιW (u - v), ιW ψ⟫_ℝ| + |timeStep T m * a (u.1 - v.1) ψ.1|) +
            |timeStep T m * ⟪F u.1 - F v.1, ιW ψ⟫_ℝ| := habs
      _ ≤ (‖ιW‖ ^ 2 * ‖u - v‖ * ‖ψ‖ + timeStep T m * β₀ * ‖u - v‖ * ‖ψ‖) +
            timeStep T m * L₀ * ‖ιW‖ * ‖u - v‖ * ‖ψ‖ := add_le_add (add_le_add h1 h2) h3
      _ = L_A * ‖u - v‖ * ‖ψ‖ := by dsimp only [L_A]; ring
  have hbij : Function.Bijective A := hA_mono.bijective_of_norm_sub_le hlam_pos hA_lip
  obtain ⟨u, hu_eq, hu_uniq⟩ := hbij.existsUnique rhs
  have heq_iff : ∀ w : W,
      A w = rhs ↔ ∀ ψ ∈ W,
        ⟪ι ((timeStep T m)⁻¹ • (w.1 - U_prev)), ι ψ⟫_ℝ + a w.1 ψ + ⟪F w.1, ι ψ⟫_ℝ = ⟪g, ι ψ⟫_ℝ := by
    intro w
    constructor
    · intro hAw ψ hψ
      have hinner : ⟪A w, ⟨ψ, hψ⟩⟫_ℝ = ⟪rhs, ⟨ψ, hψ⟩⟫_ℝ := by rw [hAw]
      simp only [A, rhs, rhs_clm, InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ιW, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply] at hinner
      have hmul : timeStep T m * (⟪ι ((timeStep T m)⁻¹ • (w.1 - U_prev)), ι ψ⟫_ℝ + a w.1 ψ +
          ⟪F w.1, ι ψ⟫_ℝ) = timeStep T m * ⟪g, ι ψ⟫_ℝ := by
        rw [map_smul, map_sub, real_inner_smul_left, inner_sub_left]
        have hcancel : timeStep T m * ((timeStep T m)⁻¹ * (⟪ι w.1, ι ψ⟫_ℝ - ⟪ι U_prev, ι ψ⟫_ℝ)) =
            ⟪ι w.1, ι ψ⟫_ℝ - ⟪ι U_prev, ι ψ⟫_ℝ := by
          rw [← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
        linarith
      exact mul_left_cancel₀ hdt.ne' hmul
    · intro hw
      refine ext_inner_right ℝ fun ψ ↦ ?_
      simp only [A, rhs, rhs_clm, InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ιW, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply]
      have hψ := hw ψ.1 ψ.2
      rw [map_smul, map_sub, real_inner_smul_left, inner_sub_left] at hψ
      have hmul := congrArg (timeStep T m * ·) hψ
      have hcancel : timeStep T m * ((timeStep T m)⁻¹ * (⟪ι w.1, ι ψ.1⟫_ℝ - ⟪ι U_prev, ι ψ.1⟫_ℝ)) =
          ⟪ι w.1, ι ψ.1⟫_ℝ - ⟪ι U_prev, ι ψ.1⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
      linarith
  refine ⟨u.1, ⟨u.2, (heq_iff u).mp hu_eq⟩, ?_⟩
  rintro v ⟨hvW, hv⟩
  exact congrArg Subtype.val (hu_uniq ⟨v, hvW⟩ ((heq_iff ⟨v, hvW⟩).mpr hv))

/-- **Existence of a Backward Euler–Galerkin solution** on a complete subspace $W \subseteq V$
(including finite-dimensional POD subspaces). -/
theorem exists_isPodGalerkinScheme [CompleteSpace H]
    (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H) (φ : V)
    {T β₀ κ₀ L₀ : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m)
    (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀) (hL₀ : 0 ≤ L₀)
    (hstep : timeStep T m * (L₀ ^ 2 / (2 * κ₀)) < 1)
    (hbdd : ∀ x y : V, |a x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ a v v)
    (hLipF : ∀ u v : V, ‖F u - F v‖ ≤ L₀ * ‖u - v‖)
    (W : Submodule ℝ V) [CompleteSpace W]
    (hclosed : IsClosed ((Submodule.map ι.toLinearMap W : Submodule ℝ H) : Set H)) :
    ∃ U : ℕ → V, IsPodGalerkinScheme ι a F f φ T m W U := by
  obtain ⟨U₀, hU₀W, hU₀_orth, -⟩ := existsUnique_podGalerkinInit_image ι φ W hclosed
  let stepFn : ℕ → V → V := fun k prev ↦
    (existsUnique_podGalerkinStep ι a F hT hm hβ₀ hκ₀ hL₀ hstep hbdd hcoer hLipF W prev
      (f (timeNode T m k))).choose
  let U : ℕ → V := Nat.rec U₀ (fun k prev ↦ stepFn (k + 1) prev)
  have hU_mem : ∀ k : ℕ, U k ∈ W := fun k ↦ by
    induction k with
    | zero => exact hU₀W
    | succ k _ =>
      exact (existsUnique_podGalerkinStep ι a F hT hm hβ₀ hκ₀ hL₀ hstep hbdd hcoer hLipF W
        (U k) (f (timeNode T m (k + 1)))).choose_spec.1.1
  have hU_step : ∀ k : ℕ, 1 ≤ k → ∀ ψ ∈ W,
      ⟪ι (discreteBackwardDiff (timeStep T m) U k), ι ψ⟫_ℝ + a (U k) ψ + ⟪F (U k), ι ψ⟫_ℝ =
        ⟪f (timeNode T m k), ι ψ⟫_ℝ := by
    intro k hk ψ hψ
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨k', rfl⟩
    have hspec := (existsUnique_podGalerkinStep ι a F hT hm hβ₀ hκ₀ hL₀ hstep hbdd hcoer hLipF W
      (U k') (f (timeNode T m (k' + 1)))).choose_spec.1.2 ψ hψ
    change ⟪ι (discreteBackwardDiff (timeStep T m) U (k' + 1)), ι ψ⟫_ℝ + a (U (k' + 1)) ψ +
        ⟪F (U (k' + 1)), ι ψ⟫_ℝ = ⟪f (timeNode T m (k' + 1)), ι ψ⟫_ℝ
    rw [discreteBackwardDiff_def, Nat.add_sub_cancel]
    exact hspec
  refine ⟨U, (isPodGalerkinScheme_iff ι a F f φ T m W U).mpr
    ⟨fun k _ ↦ hU_mem k, hU₀_orth, fun k hk ↦ hU_step k (Finset.mem_Icc.mp hk).1⟩⟩

/-- Canonical Backward Euler–Galerkin solution sequence constructed by recursive step selection
on a complete subspace $W \subseteq V$ whose image $\iota(W)$ is closed in $H$. -/
def podGalerkinSol [CompleteSpace H]
    (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H) (φ : V)
    {T β₀ κ₀ L₀ : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m)
    (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀) (hL₀ : 0 ≤ L₀)
    (hstep : timeStep T m * (L₀ ^ 2 / (2 * κ₀)) < 1)
    (hbdd : ∀ x y : V, |a x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ a v v)
    (hLipF : ∀ u v : V, ‖F u - F v‖ ≤ L₀ * ‖u - v‖)
    (W : Submodule ℝ V) [CompleteSpace W]
    (hclosed : IsClosed ((Submodule.map ι.toLinearMap W : Submodule ℝ H) : Set H)) : ℕ → V :=
  (exists_isPodGalerkinScheme ι a F f φ hT hm hβ₀ hκ₀ hL₀ hstep hbdd hcoer hLipF W hclosed).choose

/-- Defining specification for `Papers.arxiv_2607_23212.podGalerkinSol`. -/
theorem podGalerkinSol_spec [CompleteSpace H]
    (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H) (φ : V)
    {T β₀ κ₀ L₀ : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m)
    (hβ₀ : 0 ≤ β₀) (hκ₀ : 0 < κ₀) (hL₀ : 0 ≤ L₀)
    (hstep : timeStep T m * (L₀ ^ 2 / (2 * κ₀)) < 1)
    (hbdd : ∀ x y : V, |a x y| ≤ β₀ * ‖x‖ * ‖y‖)
    (hcoer : ∀ v : V, κ₀ * ‖v‖ ^ 2 ≤ a v v)
    (hLipF : ∀ u v : V, ‖F u - F v‖ ≤ L₀ * ‖u - v‖)
    (W : Submodule ℝ V) [CompleteSpace W]
    (hclosed : IsClosed ((Submodule.map ι.toLinearMap W : Submodule ℝ H) : Set H)) :
    IsPodGalerkinScheme ι a F f φ T m W
      (podGalerkinSol ι a F f φ hT hm hβ₀ hκ₀ hL₀ hstep hbdd hcoer hLipF W hclosed) :=
  (exists_isPodGalerkinScheme
    ι a F f φ hT hm hβ₀ hκ₀ hL₀ hstep hbdd hcoer hLipF W hclosed).choose_spec

/-- Every finite-dimensional subspace $W \subseteq V$ has closed image $\iota(W)$ in $H$. -/
theorem isClosed_map_of_finiteDimensional (ι : V →L[ℝ] H) (W : Submodule ℝ V)
    [Module.Finite ℝ W] :
    IsClosed ((Submodule.map ι.toLinearMap W : Submodule ℝ H) : Set H) := by
  have : Module.Finite ℝ (Submodule.map ι.toLinearMap W) := Module.Finite.map W ι.toLinearMap
  exact Submodule.isClosed_of_finiteDimensional (Submodule.map ι.toLinearMap W)

end PodSpaceMatrixAndExistence

end Papers.arxiv_2607_23212

end
