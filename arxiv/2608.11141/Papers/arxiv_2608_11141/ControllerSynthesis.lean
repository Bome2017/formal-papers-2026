module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Pantazis, Michelle Chong,
   "Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
   Distribution Networks", arXiv:2608.11141, https://arxiv.org/abs/2608.11141. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11141.CoordinatedControl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint Synthesis of Coordinated Droop Control and Voltage Certificates

This module formalizes the joint synthesis of sparse coordinated virtual droop controllers and
all-time heterogeneous voltage, state-box, and inverter-reserve certificates from Pantazis and
Chong, *Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
Distribution Networks* (`arXiv:2608.11141`), under standard Lean axioms.

By introducing the scaled coordination variable $U := G R_z$ with $R_z := \mathrm{diag}(r_z)$ under
strictly positive virtual state radii $r_{z,i} > 0$, bilinear products between the coordination
matrix $G$ and the invariant box radii $r_z$ become linear in $(U, r_z)$ while preserving any
prescribed communication sparsity mask $\mathcal{M} \subseteq \mathcal{N} \times \mathcal{N}$.

## Main declarations

* `Papers.arxiv_2608_11141.IsPosRadii`,
  `Papers.arxiv_2608_11141.scaledCoordMatrix`,
  `Papers.arxiv_2608_11141.recoveredCoordMatrix`,
  `Papers.arxiv_2608_11141.recoveredCoordMatrix_scaledCoordMatrix`,
  `Papers.arxiv_2608_11141.scaledCoordMatrix_recoveredCoordMatrix`:
  strictly positive state-box radii and the mutually inverse scaled change of variables
  $U = G R_z$ and $G = U R_z^{-1}$.
* `Papers.arxiv_2608_11141.scaled_sparse_zero_iff`,
  `Papers.arxiv_2608_11141.sparse_of_scaledCoordMatrix`,
  `Papers.arxiv_2608_11141.recoveredCoordMatrix_sparse`,
  `Papers.arxiv_2608_11141.normalizedVirtualState`,
  `Papers.arxiv_2608_11141.exists_normalized_virtualState`:
  inheritance of communication mask sparsity from $U$ to $G$ and normalized virtual-state
  factorization $z = R_z \xi$, $G z = U \xi$ with $|\xi_j| \le 1$ on $\mathcal{Z}(r_z)$.
* `Papers.arxiv_2608_11141.scaledVoltageSensitivity`,
  `Papers.arxiv_2608_11141.IsDiagShaped`,
  `Papers.arxiv_2608_11141.scaledVoltageSensitivity_ne_zero_of_isDiagShaped`,
  `Papers.arxiv_2608_11141.ne_zero_of_isDiagShaped`,
  `Papers.arxiv_2608_11141.recoveredCoordMatrix_ne_zero_of_isDiagShaped`:
  scaled voltage sensitivity $W = H U$, diagonal feedback-shaping bounds
  $-\bar\alpha_i r_{z,i} \le W_{ii} \le -\underline\alpha_i r_{z,i}$, and non-degeneracy of
  synthesized controllers.
* `Papers.arxiv_2608_11141.abs_residual_le_of_vertex_envelope`,
  `Papers.arxiv_2608_11141.abs_voltage_le_neighborhood_envelope`:
  all-time neighborhood voltage envelope $|y_i(t)| \le \sum_j A_{ij} + \mu_i$ from linear bounds
  $-A_{ij} \le W_{ij} \le A_{ij}$ and four-vertex residual bounds.
* `Papers.arxiv_2608_11141.lem_neighborhood_forward_invariance`,
  `Papers.arxiv_2608_11141.prop_neighborhood_inverter_limits_of_vertices`,
  `Papers.arxiv_2608_11141.prop_neighborhood_inverter_limits`,
  `Papers.arxiv_2608_11141.reserve_constraints_mem_Icc_iff_vertices`:
  forward invariance of $\mathcal{Z}(r_z)$ without spectral-radius hypotheses via the linear
  inward-pointing condition $r_{z,i} \ge d_i b_i$, and physical inverter reactive-power limit
  guarantees $|q_{g,i}(t)| \le Q_i^{\max}$.
* `Papers.arxiv_2608_11141.IsJointSynthesisLPFeasible`,
  `Papers.arxiv_2608_11141.convex_isJointSynthesisLPFeasible`,
  `Papers.arxiv_2608_11141.jointSynthesisLPObjective`,
  `Papers.arxiv_2608_11141.joint_synthesis_certificates`,
  `Papers.arxiv_2608_11141.exists_isJointSynthesisLPFeasible_diagonal_mask`,
  `Papers.arxiv_2608_11141.exists_isJointSynthesisLPFeasible_univ_inv`,
  `Papers.arxiv_2608_11141.exists_jointSynthesisLP_nonvacuous_finTwo`:
  feasible polyhedron and separable regularized $\ell_1$ objective of the joint controller and
  certificate synthesis linear program $(\widetilde{\mathrm{P}})$, closed-loop safety theorem,
  constructive sparse and inverse-sensitivity feasibility theorems, and a concrete heterogeneous
  two-bus non-vacuity witness.

## Source correspondence

Corresponds to `arXiv:2608.11141` (`autosam.tex`):
* Section 5 (`\label{assum:r_z_pos}`, diagonal shaping
  condition): `IsPosRadii`, `scaledCoordMatrix`, `recoveredCoordMatrix`,
  `recoveredCoordMatrix_scaledCoordMatrix`, `scaledCoordMatrix_recoveredCoordMatrix`,
  `scaled_sparse_zero_iff`, `sparse_of_scaledCoordMatrix`, `recoveredCoordMatrix_sparse`,
  `normalizedVirtualState`, `exists_normalized_virtualState`, `scaledVoltageSensitivity`,
  `IsDiagShaped`, `recoveredCoordMatrix_ne_zero_of_isDiagShaped`.
* Section 5: `abs_residual_le_of_vertex_envelope`,
  `abs_voltage_le_neighborhood_envelope`.
* Section 5.1:
  `lem_neighborhood_forward_invariance`, `reserve_constraints_mem_Icc_iff_vertices`,
  `prop_neighborhood_inverter_limits_of_vertices`, `prop_neighborhood_inverter_limits`.
* Section 5.2:
  `IsJointSynthesisLPFeasible`, `convex_isJointSynthesisLPFeasible`,
  `jointSynthesisLPObjective`, `joint_synthesis_certificates`,
  `exists_isJointSynthesisLPFeasible_diagonal_mask`,
  `exists_isJointSynthesisLPFeasible_univ_inv`,
  `exists_jointSynthesisLP_nonvacuous_finTwo`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_11141

/-! ### 1. Scaled synthesis change of variables, sparsity inheritance, and diagonal shaping -/

section ScaledRepresentation

/-- Strictly positive virtual state-box radii $r_{z,i} > 0$ for every bus $i \in \mathcal{N}$,
ensuring nonsingularity of $R_z = \mathrm{diag}(r_z)$. -/
def IsPosRadii {N : ℕ} (r_z : Fin N → ℝ) : Prop := ∀ i : Fin N, 0 < r_z i

/-- Definitional unfolding of `IsPosRadii`. -/
theorem isPosRadii_def {N : ℕ} (r_z : Fin N → ℝ) : IsPosRadii r_z = ∀ i : Fin N, 0 < r_z i := rfl

/-- Characterization of `IsPosRadii`. -/
@[simp, grind =] theorem isPosRadii_iff {N : ℕ} {r_z : Fin N → ℝ} :
    IsPosRadii r_z ↔ ∀ i : Fin N, 0 < r_z i := Iff.rfl

/-- Strict positivity $r_{z,i} > 0$ at bus $i$ under `IsPosRadii`. -/
theorem IsPosRadii.pos {N : ℕ} {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) (i : Fin N) :
    0 < r_z i := hr i

/-- Nonnegativity $r_{z,i} \ge 0$ at bus $i$ under `IsPosRadii`. -/
theorem IsPosRadii.nonneg {N : ℕ} {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) (i : Fin N) :
    0 ≤ r_z i := (hr i).le

/-- Nonvanishing $r_{z,i} \ne 0$ at bus $i$ under `IsPosRadii`. -/
theorem IsPosRadii.ne_zero {N : ℕ} {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) (i : Fin N) :
    r_z i ≠ 0 := (hr i).ne'

/-- Nonsingularity (`IsUnit`) of the diagonal radius matrix $R_z = \mathrm{diag}(r_z)$ under
`IsPosRadii`. -/
theorem IsPosRadii.isUnit_diagonal {N : ℕ} {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) :
    IsUnit (Matrix.diagonal r_z) := isUnit_diagonal_timeConstant hr.ne_zero

/-- Explicit diagonal formula $(R_z)^{-1} = \mathrm{diag}(r_{z,1}^{-1}, \dots, r_{z,N}^{-1})$
when $r_z$ satisfies `IsPosRadii`. -/
theorem IsPosRadii.inv_diagonal_eq {N : ℕ} {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) :
    (Matrix.diagonal r_z)⁻¹ = Matrix.diagonal (fun j ↦ (r_z j)⁻¹) := by
  let u : (Fin N → ℝ)ˣ :=
    ⟨r_z, fun j ↦ (r_z j)⁻¹, funext fun j ↦ mul_inv_cancel₀ (hr.ne_zero j),
      funext fun j ↦ inv_mul_cancel₀ (hr.ne_zero j)⟩
  rw [Matrix.inv_diagonal, Ring.inverse_unit u]; rfl

/-- Strict positivity of $r_z$ whenever $r_z$ dominates a strictly positive lower bound
$\underline r > 0$. -/
theorem isPosRadii_of_pos_of_le {N : ℕ} {rLo r_z : Fin N → ℝ}
    (hrLo : ∀ i : Fin N, 0 < rLo i) (hle : ∀ i : Fin N, rLo i ≤ r_z i) : IsPosRadii r_z :=
  fun i ↦ (hrLo i).trans_le (hle i)

/-- Auxiliary scaled coordination design matrix $U := G R_z = G\,\mathrm{diag}(r_z)$. -/
noncomputable def scaledCoordMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (r_z : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := G * Matrix.diagonal r_z

/-- Definitional unfolding of `scaledCoordMatrix`. -/
theorem scaledCoordMatrix_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (r_z : Fin N → ℝ) :
    scaledCoordMatrix G r_z = G * Matrix.diagonal r_z := rfl

/-- Entrywise evaluation $(G R_z)_{ij} = G_{ij} r_{z,j}$ of `scaledCoordMatrix`. -/
@[simp, grind =] theorem scaledCoordMatrix_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (r_z : Fin N → ℝ) (i j : Fin N) : scaledCoordMatrix G r_z i j = G i j * r_z j := by
  rw [scaledCoordMatrix_def, Matrix.mul_diagonal]

/-- Recovered coordination matrix $G := U R_z^{-1} = U\,(\mathrm{diag}(r_z))^{-1}$ obtained from
the scaled synthesis matrix $U$ and state-box radii $r_z$. -/
noncomputable def recoveredCoordMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ)
    (r_z : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := U * (Matrix.diagonal r_z)⁻¹

/-- Definitional unfolding of `recoveredCoordMatrix`. -/
theorem recoveredCoordMatrix_def {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (r_z : Fin N → ℝ) :
    recoveredCoordMatrix U r_z = U * (Matrix.diagonal r_z)⁻¹ := rfl

/-- Representation of `recoveredCoordMatrix` via right multiplication by
$\mathrm{diag}(r_{z,1}^{-1}, \dots, r_{z,N}^{-1})$ under `IsPosRadii`. -/
theorem recoveredCoordMatrix_eq_mul_diagonal {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ)
    {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) :
    recoveredCoordMatrix U r_z = U * Matrix.diagonal (fun j ↦ (r_z j)⁻¹) := by
  rw [recoveredCoordMatrix_def, hr.inv_diagonal_eq]

/-- Entrywise evaluation $(U R_z^{-1})_{ij} = U_{ij} r_{z,j}^{-1}$ of `recoveredCoordMatrix`
when all radii satisfy $0 < r_{z,k}$. -/
@[simp, grind =] theorem recoveredCoordMatrix_apply_of_pos {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) {r_z : Fin N → ℝ} (hr : ∀ k : Fin N, 0 < r_z k)
    (i j : Fin N) : recoveredCoordMatrix U r_z i j = U i j * (r_z j)⁻¹ := by
  rw [recoveredCoordMatrix_eq_mul_diagonal U (isPosRadii_iff.mpr hr), Matrix.mul_diagonal]

/-- Entrywise evaluation $(U R_z^{-1})_{ij} = U_{ij} r_{z,j}^{-1}$ of `recoveredCoordMatrix`
under `IsPosRadii`. -/
@[grind =] theorem recoveredCoordMatrix_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ)
    {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) (i j : Fin N) :
    recoveredCoordMatrix U r_z i j = U i j * (r_z j)⁻¹ := by simp [hr.pos]

/-- Left-inverse recovery identity $(G R_z) R_z^{-1} = G$ under `IsPosRadii`. -/
theorem recoveredCoordMatrix_scaledCoordMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) :
    recoveredCoordMatrix (scaledCoordMatrix G r_z) r_z = G := by
  ext i j
  rw [recoveredCoordMatrix_apply _ hr, scaledCoordMatrix_apply,
    mul_inv_cancel_right₀ (hr.ne_zero j)]

/-- Right-inverse scaling identity $(U R_z^{-1}) R_z = U$ under `IsPosRadii`. -/
theorem scaledCoordMatrix_recoveredCoordMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ)
    {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) :
    scaledCoordMatrix (recoveredCoordMatrix U r_z) r_z = U := by
  ext i j
  rw [scaledCoordMatrix_apply, recoveredCoordMatrix_apply _ hr,
    inv_mul_cancel_right₀ (hr.ne_zero j)]

/-- Bijective correspondence $G = U R_z^{-1} \leftrightarrow G R_z = U$ under `IsPosRadii`. -/
theorem eq_recoveredCoordMatrix_iff {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) : G = recoveredCoordMatrix U r_z ↔ scaledCoordMatrix G r_z = U :=
  ⟨fun h ↦ h ▸ scaledCoordMatrix_recoveredCoordMatrix U hr,
    fun h ↦ h ▸ (recoveredCoordMatrix_scaledCoordMatrix G hr).symm⟩

/-- Entrywise zero-pattern equivalence $(G R_z)_{ij} = 0 \leftrightarrow G_{ij} = 0$ under
`IsPosRadii`. -/
theorem scaledCoordMatrix_eq_zero_iff {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) (i j : Fin N) : scaledCoordMatrix G r_z i j = 0 ↔ G i j = 0 := by
  rw [scaledCoordMatrix_apply, mul_eq_zero, or_iff_left (hr.ne_zero j)]

/-- Exact communication-mask sparsity equivalence between $U = G R_z$ and $G$ for any mask
$\mathcal{M} \subseteq \mathcal{N} \times \mathcal{N}$ under `IsPosRadii`. -/
theorem scaled_sparse_zero_iff {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z) (M : Set (Fin N × Fin N)) :
    (∀ i j : Fin N, (i, j) ∉ M → U i j = 0) ↔ ∀ i j : Fin N, (i, j) ∉ M → G i j = 0 := by
  subst hU
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ scaledCoordMatrix_eq_zero_iff G hr i j

/-- Inheritance of communication-mask sparsity from $U = G R_z$ to $G$: if $U_{ij} = 0$ for all
$(i, j) \notin \mathcal{M}$, then $G_{ij} = 0$ for all $(i, j) \notin \mathcal{M}$. -/
theorem sparse_of_scaledCoordMatrix {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z) {M : Set (Fin N × Fin N)}
    (hSparse : ∀ i j : Fin N, (i, j) ∉ M → U i j = 0) :
    ∀ i j : Fin N, (i, j) ∉ M → G i j = 0 :=
  (scaled_sparse_zero_iff hr hU M).mp hSparse

/-- Sparsity preservation under controller recovery $G = U R_z^{-1}$: if $U_{ij} = 0$ outside the
communication mask $\mathcal{M}$ and $r_z$ is strictly positive, then $(U R_z^{-1})_{ij} = 0$
outside $\mathcal{M}$. -/
theorem recoveredCoordMatrix_sparse {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) {M : Set (Fin N × Fin N)}
    (hSparse : ∀ i j : Fin N, (i, j) ∉ M → U i j = 0) :
    ∀ i j : Fin N, (i, j) ∉ M → recoveredCoordMatrix U r_z i j = 0 :=
  sparse_of_scaledCoordMatrix hr (scaledCoordMatrix_recoveredCoordMatrix U hr).symm hSparse

/-- Normalized virtual droop state vector $\xi_j := z_j / r_{z,j}$ rescaling $\mathcal{Z}(r_z)$
into the unit hypercube $[-1, 1]^N$. -/
noncomputable def normalizedVirtualState {N : ℕ} (z r_z : Fin N → ℝ) (j : Fin N) : ℝ :=
  z j / r_z j

/-- Definitional unfolding of `normalizedVirtualState`. -/
theorem normalizedVirtualState_def {N : ℕ} (z r_z : Fin N → ℝ) :
    normalizedVirtualState z r_z = fun j ↦ z j / r_z j := rfl

/-- Componentwise evaluation of `normalizedVirtualState`. -/
@[simp, grind =] theorem normalizedVirtualState_apply {N : ℕ} (z r_z : Fin N → ℝ) (j : Fin N) :
    normalizedVirtualState z r_z j = z j / r_z j := rfl

/-- Reconstruction identity $z = R_z \xi$ for $\xi = \mathrm{normalizedVirtualState}\ z\ r_z$
under `IsPosRadii`. -/
theorem diagonal_mulVec_normalizedVirtualState {N : ℕ} (z : Fin N → ℝ) {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) : Matrix.diagonal r_z *ᵥ normalizedVirtualState z r_z = z := by
  ext j; rw [Matrix.mulVec_diagonal, normalizedVirtualState_apply, mul_div_cancel₀ _ (hr.ne_zero j)]

/-- Rescaled feedback action $G z = U \xi$ for $U = G R_z$ and
$\xi = \mathrm{normalizedVirtualState}\ z\ r_z$ under `IsPosRadii`. -/
theorem mulVec_eq_scaledCoordMatrix_mulVec_normalizedVirtualState {N : ℕ}
    {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ} (hr : IsPosRadii r_z)
    (hU : U = scaledCoordMatrix G r_z) (z : Fin N → ℝ) :
    G *ᵥ z = U *ᵥ normalizedVirtualState z r_z := by
  rw [hU, scaledCoordMatrix_def, ← Matrix.mulVec_mulVec,
    diagonal_mulVec_normalizedVirtualState z hr]

/-- Unit-cube bound $|\xi_j| \le 1$ on `normalizedVirtualState z r_z` whenever $z \in
\mathcal{Z}(r_z)$ and $r_z$ satisfies `IsPosRadii`. -/
theorem abs_normalizedVirtualState_le_one {N : ℕ} {z r_z : Fin N → ℝ} (hr : IsPosRadii r_z)
    (hz : z ∈ stateBox r_z) (j : Fin N) : |normalizedVirtualState z r_z j| ≤ 1 := by
  rw [normalizedVirtualState_apply, abs_div, abs_of_pos (hr j), div_le_one (hr j)]
  exact (mem_stateBox_iff.mp hz) j

/-- Normalized virtual-state representation on $\mathcal{Z}(r_z)$: under `IsPosRadii r_z` and
$U = G R_z$, every $z \in \mathcal{Z}(r_z)$ admits $\xi \in \mathbb{R}^N$ satisfying
$z = R_z \xi$, $G z = U \xi$, and $|\xi_j| \le 1$ for all $j \in \mathcal{N}$. -/
theorem exists_normalized_virtualState {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℝ}
    {z r_z : Fin N → ℝ} (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z)
    (hz : z ∈ stateBox r_z) :
    ∃ ξ : Fin N → ℝ,
      z = Matrix.diagonal r_z *ᵥ ξ ∧ G *ᵥ z = U *ᵥ ξ ∧ ∀ j : Fin N, |ξ j| ≤ 1 :=
  ⟨normalizedVirtualState z r_z, (diagonal_mulVec_normalizedVirtualState z hr).symm,
    mulVec_eq_scaledCoordMatrix_mulVec_normalizedVirtualState hr hU z,
    abs_normalizedVirtualState_le_one hr hz⟩

/-- Combined sparsity-inheritance and normalized-state representation theorem for $U = G R_z$
under strictly positive state-box radii. -/
theorem lem_scaled_sparse_representation {N : ℕ} {G U : Matrix (Fin N) (Fin N) ℝ}
    {r_z : Fin N → ℝ} (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z)
    (M : Set (Fin N × Fin N)) :
    ((∀ i j : Fin N, (i, j) ∉ M → U i j = 0) → ∀ i j : Fin N, (i, j) ∉ M → G i j = 0) ∧
      ∀ z ∈ stateBox r_z, ∃ ξ : Fin N → ℝ,
        z = Matrix.diagonal r_z *ᵥ ξ ∧ G *ᵥ z = U *ᵥ ξ ∧ ∀ j : Fin N, |ξ j| ≤ 1 :=
  ⟨sparse_of_scaledCoordMatrix hr hU, fun _ hz ↦ exists_normalized_virtualState hr hU hz⟩

/-- Scaled voltage sensitivity matrix $W := H U$ describing bus voltage sensitivity with respect
to the normalized virtual droop state $\xi$. -/
noncomputable def scaledVoltageSensitivity {N : ℕ} (H U : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := H * U

/-- Definitional unfolding of `scaledVoltageSensitivity`. -/
theorem scaledVoltageSensitivity_def {N : ℕ} (H U : Matrix (Fin N) (Fin N) ℝ) :
    scaledVoltageSensitivity H U = H * U := rfl

/-- Entrywise evaluation of `scaledVoltageSensitivity`. -/
@[simp, grind =] theorem scaledVoltageSensitivity_apply {N : ℕ} (H U : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : scaledVoltageSensitivity H U i j = (H * U) i j := rfl

/-- Factorization $W = (H G) R_z$ when $U = G R_z$. -/
theorem scaledVoltageSensitivity_eq_mul_diagonal {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ} (hU : U = scaledCoordMatrix G r_z) :
    scaledVoltageSensitivity H U = (H * G) * Matrix.diagonal r_z := by
  rw [scaledVoltageSensitivity_def, hU, scaledCoordMatrix_def, Matrix.mul_assoc]

/-- Entrywise relation $W_{ij} = (H G)_{ij} r_{z,j}$ when $U = G R_z$. -/
theorem scaledVoltageSensitivity_apply_of_scaledCoordMatrix {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ}
    (hU : U = scaledCoordMatrix G r_z) (i j : Fin N) :
    scaledVoltageSensitivity H U i j = (H * G) i j * r_z j := by
  rw [scaledVoltageSensitivity_eq_mul_diagonal H hU, Matrix.mul_diagonal]

/-- Exact linearizing identity $|(H G)_{ij}| r_{z,j} = |W_{ij}|$ eliminating bilinear terms
between $|(H G)_{ij}|$ and $r_{z,j}$ under `IsPosRadii r_z` and $U = G R_z$. -/
theorem abs_mul_coord_mul_radii_eq_abs_scaledVoltageSensitivity {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) {G U : Matrix (Fin N) (Fin N) ℝ} {r_z : Fin N → ℝ}
    (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z) (i j : Fin N) :
    |(H * G) i j| * r_z j = |scaledVoltageSensitivity H U i j| := by
  rw [scaledVoltageSensitivity_apply_of_scaledCoordMatrix H hU, abs_mul, abs_of_pos (hr j)]

/-- Diagonal voltage-feedback shaping condition
$-\bar\alpha_i r_{z,i} \le W_{ii} \le -\underline\alpha_i r_{z,i}$ for all $i \in \mathcal{N}$,
enforcing active negative local feedback participation proportional to $r_{z,i}$. -/
def IsDiagShaped {N : ℕ} (αLo αHi r_z : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i : Fin N, -αHi i * r_z i ≤ W i i ∧ W i i ≤ -αLo i * r_z i

/-- Definitional unfolding of `IsDiagShaped`. -/
theorem isDiagShaped_def {N : ℕ} (αLo αHi r_z : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    IsDiagShaped αLo αHi r_z W =
      ∀ i : Fin N, -αHi i * r_z i ≤ W i i ∧ W i i ≤ -αLo i * r_z i := rfl

/-- Characterization of `IsDiagShaped`. -/
@[simp, grind =] theorem isDiagShaped_iff {N : ℕ} {αLo αHi r_z : Fin N → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagShaped αLo αHi r_z W ↔
      ∀ i : Fin N, -αHi i * r_z i ≤ W i i ∧ W i i ≤ -αLo i * r_z i := Iff.rfl

/-- Strict negativity $W_{ii} < 0$ of every diagonal entry under `IsDiagShaped`, `IsPosRadii r_z`,
and $\underline\alpha_i > 0$. -/
theorem IsDiagShaped.diag_neg {N : ℕ} {αLo αHi r_z : Fin N → ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hDiag : IsDiagShaped αLo αHi r_z W) (hr : IsPosRadii r_z)
    (hαLo : ∀ i : Fin N, 0 < αLo i) (i : Fin N) : W i i < 0 := by
  linarith [(hDiag i).2, mul_pos (hαLo i) (hr i)]

/-- Parameter ordering $\underline\alpha_i \le \bar\alpha_i$ implied by `IsDiagShaped` under
`IsPosRadii r_z`. -/
theorem IsDiagShaped.le_alpha {N : ℕ} {αLo αHi r_z : Fin N → ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hDiag : IsDiagShaped αLo αHi r_z W) (hr : IsPosRadii r_z) (i : Fin N) :
    αLo i ≤ αHi i :=
  le_of_mul_le_mul_right (by linarith [(hDiag i).1, (hDiag i).2]) (hr i)

/-- Non-degeneracy $W \ne 0$ of `scaledVoltageSensitivity H U` on any nonempty network when
`IsDiagShaped` holds with positive radii and positive lower shaping gains $\underline\alpha_i > 0$.
-/
theorem scaledVoltageSensitivity_ne_zero_of_isDiagShaped {N : ℕ} [NeZero N]
    {αLo αHi r_z : Fin N → ℝ} {H U : Matrix (Fin N) (Fin N) ℝ}
    (hr : IsPosRadii r_z) (hαLo : ∀ i : Fin N, 0 < αLo i)
    (hDiag : IsDiagShaped αLo αHi r_z (scaledVoltageSensitivity H U)) :
    scaledVoltageSensitivity H U ≠ 0 := fun hZero ↦ by
  have hneg := hDiag.diag_neg hr hαLo 0
  rw [hZero, Matrix.zero_apply] at hneg; exact lt_irrefl 0 hneg

/-- Non-degeneracy $U \ne 0$ of the scaled design matrix on any nonempty network when
`IsDiagShaped` holds with positive radii and $\underline\alpha_i > 0$. -/
theorem ne_zero_of_isDiagShaped {N : ℕ} [NeZero N]
    {αLo αHi r_z : Fin N → ℝ} {H U : Matrix (Fin N) (Fin N) ℝ}
    (hr : IsPosRadii r_z) (hαLo : ∀ i : Fin N, 0 < αLo i)
    (hDiag : IsDiagShaped αLo αHi r_z (scaledVoltageSensitivity H U)) : U ≠ 0 := fun hU0 ↦
  scaledVoltageSensitivity_ne_zero_of_isDiagShaped hr hαLo hDiag
    (by rw [scaledVoltageSensitivity_def, hU0, Matrix.mul_zero])

/-- Non-degeneracy $U R_z^{-1} \ne 0$ of the recovered coordination matrix on any nonempty network
when `IsDiagShaped` holds with positive radii and $\underline\alpha_i > 0$. -/
theorem recoveredCoordMatrix_ne_zero_of_isDiagShaped {N : ℕ} [NeZero N]
    {αLo αHi r_z : Fin N → ℝ} {H U : Matrix (Fin N) (Fin N) ℝ}
    (hr : IsPosRadii r_z) (hαLo : ∀ i : Fin N, 0 < αLo i)
    (hDiag : IsDiagShaped αLo αHi r_z (scaledVoltageSensitivity H U)) :
    recoveredCoordMatrix U r_z ≠ 0 := fun hG0 ↦ by
  apply ne_zero_of_isDiagShaped hr hαLo hDiag
  have hU := scaledCoordMatrix_recoveredCoordMatrix U hr
  rw [hG0, scaledCoordMatrix_def, Matrix.zero_mul] at hU; exact hU.symm

end ScaledRepresentation

/-! ### 2. Neighborhood voltage envelope on invariant state boxes -/

section VoltageEnvelope

private lemma sum_mul_pull_const {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (c : ℝ)
    (v : Fin N → ℝ) : ∑ k : Fin N, M i k * (c * v k) = c * ∑ k : Fin N, M i k * v k := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise residual disturbance bound $|r_i(t)| \le \mu_i$ deduced from the four-vertex
rectangle envelope over $\{-\bar\phi_i, \bar\phi_i\} \times \{\underline y_0, \overline y_0\}$
for the affine feedforward law $\tilde q(t) = q_\phi + y_0(t) q_y$. -/
theorem abs_residual_le_of_vertex_envelope {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (qPhi qY : Fin N → ℝ) {φ : ℝ → Fin N → ℝ} {φBar : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {μ : Fin N → ℝ} {t : ℝ} {i : Fin N}
    (hφ : φ t i ∈ Set.Icc (-φBar i) (φBar i)) (hy₀ : y₀ t ∈ Set.Icc y₀Lo y₀Hi)
    (hRes : ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
      |φ' + y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k)| ≤ μ i) :
    |coordinatedResidual H (affineFeedforward qPhi qY y₀) (exogenousAggregate φ y₀) t i| ≤
      μ i := by
  have hr_eq :
      coordinatedResidual H (affineFeedforward qPhi qY y₀) (exogenousAggregate φ y₀) t i =
        φ t i + (∑ k : Fin N, H i k * qPhi k) + y₀ t * (1 + ∑ k : Fin N, H i k * qY k) := by
    rw [coordinatedResidual_apply, exogenousAggregate_apply]
    simp only [Matrix.mulVec, dotProduct, affineFeedforward_apply, mul_add, Finset.sum_add_distrib]
    rw [sum_mul_pull_const]; ring
  rw [hr_eq]
  refine abs_biaffine_le_of_vertices hφ hy₀ fun φ' hφ' y₀' hy₀' ↦ ?_
  have hrewrite :
      φ' + (∑ k : Fin N, H i k * qPhi k) + y₀' * (1 + ∑ k : Fin N, H i k * qY k) =
        φ' + y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k) := by
    simp only [mul_add, Finset.sum_add_distrib]; rw [sum_mul_pull_const]; ring
  rw [hrewrite]; exact hRes φ' hφ' y₀' hy₀'

/-- Neighborhood voltage envelope $|y_i(t)| \le \sum_{j=1}^N A_{ij} + \mu_i$ along any virtual
state trajectory remaining in $\mathcal{Z}(r_z)$ under bounded feeder-head voltage, strictly
positive state-box radii, scaled sensitivity bounds $-A_{ij} \le W_{ij} \le A_{ij}$ for $W = H U$
with $U = G R_z$, and four-vertex residual bounds over
$\{-\bar\phi_i, \bar\phi_i\} \times \{\underline y_0, \overline y_0\}$. -/
theorem abs_voltage_le_neighborhood_envelope {N : ℕ}
    {H G U W A : Matrix (Fin N) (Fin N) ℝ} {r_z φBar qPhi qY μ : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {z φ y : ℝ → Fin N → ℝ}
    (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi) (hr : IsPosRadii r_z)
    (hU : U = scaledCoordMatrix G r_z) (hW : W = scaledVoltageSensitivity H U)
    (hEnv : ∀ i j : Fin N, -A i j ≤ W i j ∧ W i j ≤ A i j)
    (hRes : ∀ i : Fin N, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
      |φ' + y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k)| ≤ μ i)
    (hz : ∀ t ≥ 0, z t ∈ stateBox r_z)
    (hφ : ∀ t ≥ 0, ∀ i : Fin N, φ t i ∈ Set.Icc (-φBar i) (φBar i))
    (hy : ∀ t ≥ 0,
      y t = voltageOutput H (virtualCommand G z (affineFeedforward qPhi qY y₀) t) (φ t) (y₀ t))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤ ∑ j : Fin N, A i j + μ i := by
  obtain ⟨ξ, _, hGz, hξ⟩ := exists_normalized_virtualState hr hU (hz t ht)
  have hy_eq :
      y t i = (W *ᵥ ξ) i +
        coordinatedResidual H (affineFeedforward qPhi qY y₀) (exogenousAggregate φ y₀) t i := by
    rw [congrFun (hy t ht) i, voltageOutput_apply, virtualCommand_eq, Matrix.mulVec_add, hGz,
      Matrix.mulVec_mulVec, ← scaledVoltageSensitivity_def, ← hW, Pi.add_apply,
      coordinatedResidual_apply, exogenousAggregate_apply]
    ring
  have hW_sum : |(W *ᵥ ξ) i| ≤ ∑ j : Fin N, A i j := by
    have h1 : |(W *ᵥ ξ) i| ≤ ∑ j : Fin N, |W i j * ξ j| := by
      simpa only [Matrix.mulVec, dotProduct] using
        Finset.abs_sum_le_sum_abs (fun j ↦ W i j * ξ j) Finset.univ
    refine h1.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    linarith [abs_le.mpr (hEnv i j), mul_le_mul_of_nonneg_left (hξ j) (abs_nonneg (W i j))]
  have hr_le := abs_residual_le_of_vertex_envelope H qPhi qY (hφ t ht i) (hHead.mem_Icc ht) (hRes i)
  rw [hy_eq]
  linarith [abs_add_le ((W *ᵥ ξ) i)
    (coordinatedResidual H (affineFeedforward qPhi qY y₀) (exogenousAggregate φ y₀) t i)]

end VoltageEnvelope

/-! ### 3. Forward invariance of $\mathcal{Z}(r_z)$ and physical inverter reactive-power limits -/

section StabilityAndSafety

/-- Forward invariance of the virtual droop state box $\mathcal{Z}(r_z)$ under the linear
synthesis inequalities $\sum_j A_{ij} + \mu_i \le b_i$, $|z_i(0)| \le r_{z,i}$,
$d_i b_i \le r_{z,i}$, and $0 < \underline r_i \le r_{z,i}$ (without any spectral-radius
assumption). -/
theorem lem_neighborhood_forward_invariance {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    {H G U W A : Matrix (Fin N) (Fin N) ℝ} {r_z rLo b φBar qPhi qY μ : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {z φ y : ℝ → Fin N → ℝ}
    (hτ : ∀ i : Fin N, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar)
    (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hU : U = scaledCoordMatrix G r_z) (hW : W = scaledVoltageSensitivity H U)
    (hEnv : ∀ i j : Fin N, -A i j ≤ W i j ∧ W i j ≤ A i j)
    (hRes : ∀ i : Fin N, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
      |φ' + y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k)| ≤ μ i)
    (hφ : ∀ t ≥ 0, ∀ i : Fin N, φ t i ∈ Set.Icc (-φBar i) (φBar i))
    (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0,
      y t = voltageOutput H (virtualCommand G z (affineFeedforward qPhi qY y₀) t) (φ t) (y₀ t))
    (hb : ∀ i : Fin N, ∑ j : Fin N, A i j + μ i ≤ b i)
    (hz₀ : ∀ i : Fin N, |z 0 i| ≤ r_z i) (hdb : ∀ i : Fin N, d i * b i ≤ r_z i)
    (hrLo : ∀ i : Fin N, 0 < rLo i) (hrLo_le : ∀ i : Fin N, rLo i ≤ r_z i) :
    ∀ t ≥ 0, z t ∈ stateBox r_z := by
  have hrPos : IsPosRadii r_z := isPosRadii_of_pos_of_le hrLo hrLo_le
  let r : ℝ → Fin N → ℝ :=
    coordinatedResidual H (affineFeedforward qPhi qY y₀) (exogenousAggregate φ y₀)
  have hr_bound : ∀ s ≥ 0, ∀ i : Fin N, |r s i| ≤ μ i := fun s hs i ↦
    abs_residual_le_of_vertex_envelope H qPhi qY (hφ s hs i) (hHead.mem_Icc hs) (hRes i)
  have hy_eq : ∀ s ≥ 0, y s = (H * G) *ᵥ z s + r s := fun s hs ↦ by
    rw [hy s hs, voltageOutput_virtualCommand_eq]
  have hInward : ∀ i : Fin N, d i * (∑ j : Fin N, |(H * G) i j| * r_z j + μ i) ≤ r_z i := by
    intro i
    have hsum : ∑ j : Fin N, |(H * G) i j| * r_z j ≤ ∑ j : Fin N, A i j :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul_coord_mul_radii_eq_abs_scaledVoltageSensitivity H hrPos hU i j, ← hW]
        exact abs_le.mpr (hEnv i j)
    exact (mul_le_mul_of_nonneg_left (by linarith [hb i]) (hK.d_nonneg i)).trans (hdb i)
  exact fun _ ht ↦ mem_stateBox_of_droop_invariance hτ hK hTraj hr_bound hy_eq hz₀ hInward ht

/-- All-time voltage certificate $|y_i(t)| \le b_i$ obtained by combining forward invariance of
$\mathcal{Z}(r_z)$ with the neighborhood voltage envelope. -/
theorem abs_voltage_le_of_neighborhood_forward_invariance {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    {H G U W A : Matrix (Fin N) (Fin N) ℝ} {r_z rLo b φBar qPhi qY μ : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {z φ y : ℝ → Fin N → ℝ}
    (hτ : ∀ i : Fin N, 0 < τ i) (hK : IsSectorBoundedDroop K d KBar)
    (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hU : U = scaledCoordMatrix G r_z) (hW : W = scaledVoltageSensitivity H U)
    (hEnv : ∀ i j : Fin N, -A i j ≤ W i j ∧ W i j ≤ A i j)
    (hRes : ∀ i : Fin N, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
      |φ' + y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k)| ≤ μ i)
    (hφ : ∀ t ≥ 0, ∀ i : Fin N, φ t i ∈ Set.Icc (-φBar i) (φBar i))
    (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0,
      y t = voltageOutput H (virtualCommand G z (affineFeedforward qPhi qY y₀) t) (φ t) (y₀ t))
    (hb : ∀ i : Fin N, ∑ j : Fin N, A i j + μ i ≤ b i)
    (hz₀ : ∀ i : Fin N, |z 0 i| ≤ r_z i) (hdb : ∀ i : Fin N, d i * b i ≤ r_z i)
    (hrLo : ∀ i : Fin N, 0 < rLo i) (hrLo_le : ∀ i : Fin N, rLo i ≤ r_z i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : |y t i| ≤ b i := by
  have hrPos : IsPosRadii r_z := isPosRadii_of_pos_of_le hrLo hrLo_le
  have hz := lem_neighborhood_forward_invariance hτ hK hHead hU hW hEnv hRes hφ
    hTraj hy hb hz₀ hdb hrLo hrLo_le
  exact (abs_voltage_le_neighborhood_envelope hHead hrPos hU hW hEnv hRes hz hφ hy
    ht i).trans (hb i)

/-- Equivalence between full-interval feeder-head inverter-reserve inequalities over
$y'_0 \in [\underline y_0, \overline y_0]$ and two-vertex reserve inequalities over
$y'_0 \in \{\underline y_0, \overline y_0\}$ whenever $\underline y_0 \le \overline y_0$. -/
theorem reserve_constraints_mem_Icc_iff_vertices {N : ℕ} {y₀Lo y₀Hi : ℝ} (hLoHi : y₀Lo ≤ y₀Hi)
    (V : Matrix (Fin N) (Fin N) ℝ) (QMax qPhi qY : Fin N → ℝ) (i : Fin N) :
    (∀ y₀' ∈ Set.Icc y₀Lo y₀Hi,
      qPhi i + y₀' * qY i + ∑ j : Fin N, V i j ≤ QMax i ∧
        -(qPhi i + y₀' * qY i) + ∑ j : Fin N, V i j ≤ QMax i) ↔
      ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
        qPhi i + y₀' * qY i + ∑ j : Fin N, V i j ≤ QMax i ∧
          -(qPhi i + y₀' * qY i) + ∑ j : Fin N, V i j ≤ QMax i := by
  have hPair : ∀ y₀' : ℝ,
      (qPhi i + y₀' * qY i + ∑ j : Fin N, V i j ≤ QMax i ∧
          -(qPhi i + y₀' * qY i) + ∑ j : Fin N, V i j ≤ QMax i) ↔
        |qPhi i + y₀' * qY i| ≤ QMax i - ∑ j : Fin N, V i j := fun _ ↦ by
    rw [abs_le]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simp_rw [hPair]; rw [forall_mem_Icc_abs_affine_le_iff hLoHi]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- Physical inverter reactive-power limit guarantee $|q_{g,i}(t)| \le Q_i^{\max}$ from the
two-vertex feeder-head reserve inequalities over $y'_0 \in \{\underline y_0, \overline y_0\}$
and the linear entrywise bound $-V_{ij} \le U_{ij} \le V_{ij}$ along any trajectory in
$\mathcal{Z}(r_z)$. -/
theorem prop_neighborhood_inverter_limits_of_vertices {N : ℕ}
    {G U V : Matrix (Fin N) (Fin N) ℝ} {r_z QMax qPhi qY : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {z q_g : ℝ → Fin N → ℝ}
    (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z)
    (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hU_bound : ∀ i j : Fin N, -V i j ≤ U i j ∧ U i j ≤ V i j)
    (hResPos : ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
      qPhi i + y₀' * qY i + ∑ j : Fin N, V i j ≤ QMax i)
    (hResNeg : ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
      -(qPhi i + y₀' * qY i) + ∑ j : Fin N, V i j ≤ QMax i)
    (hz : ∀ t ≥ 0, z t ∈ stateBox r_z)
    (hqg : q_g = virtualCommand G z (affineFeedforward qPhi qY y₀))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : |q_g t i| ≤ QMax i := by
  obtain ⟨ξ, _, hGz, hξ⟩ := exists_normalized_virtualState hr hU (hz t ht)
  have hGz_le : |(G *ᵥ z t) i| ≤ ∑ j : Fin N, V i j := by
    rw [hGz]
    have h1 : |(U *ᵥ ξ) i| ≤ ∑ j : Fin N, |U i j * ξ j| := by
      simpa only [Matrix.mulVec, dotProduct] using
        Finset.abs_sum_le_sum_abs (fun j ↦ U i j * ξ j) Finset.univ
    refine h1.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    linarith [abs_le.mpr (hU_bound i j), mul_le_mul_of_nonneg_left (hξ j) (abs_nonneg (U i j))]
  have hEndLo : |qPhi i + y₀Lo * qY i| ≤ QMax i - ∑ j : Fin N, V i j :=
    abs_le.mpr ⟨by linarith [hResNeg y₀Lo (by simp) i], by linarith [hResPos y₀Lo (by simp) i]⟩
  have hEndHi : |qPhi i + y₀Hi * qY i| ≤ QMax i - ∑ j : Fin N, V i j :=
    abs_le.mpr ⟨by linarith [hResNeg y₀Hi (by simp) i], by linarith [hResPos y₀Hi (by simp) i]⟩
  have hff_le := abs_affine_le_of_endpoints (hHead.mem_Icc ht) hEndLo hEndHi
  rw [hqg, virtualCommand_apply, affineFeedforward_apply]
  linarith [abs_add_le ((G *ᵥ z t) i) (qPhi i + y₀ t * qY i)]

/-- Physical inverter reactive-power limit guarantee $|q_{g,i}(t)| \le Q_i^{\max}$ under linear
reserve inequalities holding across the feeder-head interval
$y'_0 \in [\underline y_0, \overline y_0]$ along any trajectory in $\mathcal{Z}(r_z)$. -/
theorem prop_neighborhood_inverter_limits {N : ℕ}
    {G U V : Matrix (Fin N) (Fin N) ℝ} {r_z QMax qPhi qY : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {z q_g : ℝ → Fin N → ℝ}
    (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G r_z)
    (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hU_bound : ∀ i j : Fin N, -V i j ≤ U i j ∧ U i j ≤ V i j)
    (hResPos : ∀ y₀' ∈ Set.Icc y₀Lo y₀Hi, ∀ i : Fin N,
      qPhi i + y₀' * qY i + ∑ j : Fin N, V i j ≤ QMax i)
    (hResNeg : ∀ y₀' ∈ Set.Icc y₀Lo y₀Hi, ∀ i : Fin N,
      -(qPhi i + y₀' * qY i) + ∑ j : Fin N, V i j ≤ QMax i)
    (hz : ∀ t ≥ 0, z t ∈ stateBox r_z)
    (hqg : q_g = virtualCommand G z (affineFeedforward qPhi qY y₀))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : |q_g t i| ≤ QMax i := by
  have hMem : ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), y₀' ∈ Set.Icc y₀Lo y₀Hi := fun y₀' hy₀' ↦ by
    rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
    · exact ⟨le_rfl, hHead.le⟩
    · rw [Set.mem_singleton_iff.mp hs]; exact ⟨hHead.le, le_rfl⟩
  exact prop_neighborhood_inverter_limits_of_vertices hr hU hHead hU_bound
    (fun y₀' hy₀' ↦ hResPos y₀' (hMem y₀' hy₀'))
    (fun y₀' hy₀' ↦ hResNeg y₀' (hMem y₀' hy₀')) hz hqg ht i

end StabilityAndSafety

/-! ### 4. Joint controller and certificate synthesis linear program and safety guarantees -/

section ControllerSynthesisLP

/-- Feasibility predicate for the joint sparse controller and heterogeneous voltage-certificate
synthesis linear program over decision variables $(U, A, V, \mu, r_z, b, q_\phi, q_y)$, combining
communication-mask sparsity, scaled voltage-sensitivity and control-reserve envelopes, two-vertex
residual and inverter-limit inequalities, voltage certificate domination, linear forward-invariance
constraints, diagonal feedback shaping, and nonnegativity constraints. -/
def IsJointSynthesisLPFeasible {N : ℕ} (M : Set (Fin N × Fin N))
    (H : Matrix (Fin N) (Fin N) ℝ) (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ)
    (rLo QMax αLo αHi : Fin N → ℝ) (U A V : Matrix (Fin N) (Fin N) ℝ)
    (μ r_z b qPhi qY : Fin N → ℝ) : Prop :=
  (∀ i j : Fin N, (i, j) ∉ M → U i j = 0) ∧
  (∀ i j : Fin N, 0 ≤ A i j ∧ -A i j ≤ (H * U) i j ∧ (H * U) i j ≤ A i j) ∧
  (∀ i j : Fin N, 0 ≤ V i j ∧ -V i j ≤ U i j ∧ U i j ≤ V i j) ∧
  (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
    -μ i + φBar i ≤ y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ∧
      y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i) ∧
  (∀ i : Fin N, (∑ j : Fin N, A i j) + μ i ≤ b i) ∧
  (∀ i : Fin N, |z₀ i| ≤ r_z i ∧ d i * b i ≤ r_z i ∧ rLo i ≤ r_z i) ∧
  (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
    -QMax i + (∑ j : Fin N, V i j) ≤ qPhi i + y₀' * qY i ∧
      qPhi i + y₀' * qY i ≤ QMax i - (∑ j : Fin N, V i j)) ∧
  (∀ i : Fin N, -αHi i * r_z i ≤ (H * U) i i ∧ (H * U) i i ≤ -αLo i * r_z i) ∧
  (∀ i : Fin N, 0 ≤ μ i ∧ 0 ≤ b i ∧ 0 ≤ r_z i)

/-- Definitional unfolding of `IsJointSynthesisLPFeasible`. -/
theorem isJointSynthesisLPFeasible_def {N : ℕ} (M : Set (Fin N × Fin N))
    (H : Matrix (Fin N) (Fin N) ℝ) (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ)
    (rLo QMax αLo αHi : Fin N → ℝ) (U A V : Matrix (Fin N) (Fin N) ℝ)
    (μ r_z b qPhi qY : Fin N → ℝ) :
    IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY =
      ((∀ i j : Fin N, (i, j) ∉ M → U i j = 0) ∧
      (∀ i j : Fin N, 0 ≤ A i j ∧ -A i j ≤ (H * U) i j ∧ (H * U) i j ≤ A i j) ∧
      (∀ i j : Fin N, 0 ≤ V i j ∧ -V i j ≤ U i j ∧ U i j ≤ V i j) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
        -μ i + φBar i ≤ y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ∧
          y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i) ∧
      (∀ i : Fin N, (∑ j : Fin N, A i j) + μ i ≤ b i) ∧
      (∀ i : Fin N, |z₀ i| ≤ r_z i ∧ d i * b i ≤ r_z i ∧ rLo i ≤ r_z i) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
        -QMax i + (∑ j : Fin N, V i j) ≤ qPhi i + y₀' * qY i ∧
          qPhi i + y₀' * qY i ≤ QMax i - (∑ j : Fin N, V i j)) ∧
      (∀ i : Fin N, -αHi i * r_z i ≤ (H * U) i i ∧ (H * U) i i ≤ -αLo i * r_z i) ∧
      (∀ i : Fin N, 0 ≤ μ i ∧ 0 ≤ b i ∧ 0 ≤ r_z i)) := rfl

/-- Logical characterization of `IsJointSynthesisLPFeasible`. -/
@[simp, grind =] theorem isJointSynthesisLPFeasible_iff {N : ℕ} {M : Set (Fin N × Fin N)}
    {H : Matrix (Fin N) (Fin N) ℝ} {d z₀ φBar : Fin N → ℝ} {y₀Lo y₀Hi : ℝ}
    {rLo QMax αLo αHi : Fin N → ℝ} {U A V : Matrix (Fin N) (Fin N) ℝ}
    {μ r_z b qPhi qY : Fin N → ℝ} :
    IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY ↔
      (∀ i j : Fin N, (i, j) ∉ M → U i j = 0) ∧
      (∀ i j : Fin N, 0 ≤ A i j ∧ -A i j ≤ (H * U) i j ∧ (H * U) i j ≤ A i j) ∧
      (∀ i j : Fin N, 0 ≤ V i j ∧ -V i j ≤ U i j ∧ U i j ≤ V i j) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
        -μ i + φBar i ≤ y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ∧
          y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i) ∧
      (∀ i : Fin N, (∑ j : Fin N, A i j) + μ i ≤ b i) ∧
      (∀ i : Fin N, |z₀ i| ≤ r_z i ∧ d i * b i ≤ r_z i ∧ rLo i ≤ r_z i) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
        -QMax i + (∑ j : Fin N, V i j) ≤ qPhi i + y₀' * qY i ∧
          qPhi i + y₀' * qY i ≤ QMax i - (∑ j : Fin N, V i j)) ∧
      (∀ i : Fin N, -αHi i * r_z i ≤ (H * U) i i ∧ (H * U) i i ≤ -αLo i * r_z i) ∧
      (∀ i : Fin N, 0 ≤ μ i ∧ 0 ≤ b i ∧ 0 ≤ r_z i) := Iff.rfl

section JointLPProjections

variable {N : ℕ} {M : Set (Fin N × Fin N)} {H : Matrix (Fin N) (Fin N) ℝ}
  {d z₀ φBar : Fin N → ℝ} {y₀Lo y₀Hi : ℝ} {rLo QMax αLo αHi : Fin N → ℝ}
  {U A V : Matrix (Fin N) (Fin N) ℝ} {μ r_z b qPhi qY : Fin N → ℝ}

/-- Communication-mask sparsity $U_{ij} = 0$ for $(i, j) \notin \mathcal{M}$. -/
theorem IsJointSynthesisLPFeasible.sparse_U
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    {i j : Fin N} (hij : (i, j) ∉ M) : U i j = 0 := h.1 i j hij

/-- Entrywise nonnegativity $A_{ij} \ge 0$ of the voltage-sensitivity envelope. -/
theorem IsJointSynthesisLPFeasible.A_nonneg
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i j : Fin N) : 0 ≤ A i j := (h.2.1 i j).1

/-- Scaled voltage-sensitivity envelope $-A_{ij} \le (H U)_{ij} \le A_{ij}$. -/
theorem IsJointSynthesisLPFeasible.W_bounds
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i j : Fin N) : -A i j ≤ (H * U) i j ∧ (H * U) i j ≤ A i j := (h.2.1 i j).2

/-- Entrywise magnitude bound $|(H U)_{ij}| \le A_{ij}$. -/
theorem IsJointSynthesisLPFeasible.abs_W_le
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i j : Fin N) : |(H * U) i j| ≤ A i j := abs_le.mpr (h.W_bounds i j)

/-- Entrywise nonnegativity $V_{ij} \ge 0$ of the reserve envelope. -/
theorem IsJointSynthesisLPFeasible.V_nonneg
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i j : Fin N) : 0 ≤ V i j := (h.2.2.1 i j).1

/-- Scaled coordination-matrix envelope $-V_{ij} \le U_{ij} \le V_{ij}$. -/
theorem IsJointSynthesisLPFeasible.U_bounds
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i j : Fin N) : -V i j ≤ U i j ∧ U i j ≤ V i j := (h.2.2.1 i j).2

/-- Entrywise magnitude bound $|U_{ij}| \le V_{ij}$. -/
theorem IsJointSynthesisLPFeasible.abs_U_le
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i j : Fin N) : |U i j| ≤ V i j := abs_le.mpr (h.U_bounds i j)

/-- Two-vertex feeder-head residual inequalities from `IsJointSynthesisLPFeasible`. -/
theorem IsJointSynthesisLPFeasible.residual_vertex_bounds
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (i : Fin N) :
    -μ i + φBar i ≤ y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ∧
      y₀' + (H *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i := h.2.2.2.1 y₀' hy₀' i

/-- Bridge from the two-vertex LP residual inequalities $-\mu_i + \bar\phi_i \le c_i(y'_0) \le
\mu_i - \bar\phi_i$ to the four-vertex residual magnitude bound over
$\{-\bar\phi_i, \bar\phi_i\} \times \{\underline y_0, \overline y_0\}$ whenever $\bar\phi_i \ge 0$.
-/
theorem IsJointSynthesisLPFeasible.residual_vertex_abs_le
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (hφBar : ∀ i : Fin N, 0 ≤ φBar i) (i : Fin N) {φ' : ℝ} (hφ' : φ' ∈ ({-φBar i, φBar i} : Set ℝ))
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    |φ' + y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k)| ≤ μ i := by
  have hmv : y₀' + (H *ᵥ (qPhi + y₀' • qY)) i =
      y₀' + ∑ k : Fin N, H i k * (qPhi k + y₀' * qY k) := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbd := h.residual_vertex_bounds hy₀' i; rw [hmv] at hbd
  simpa only [← add_assoc] using (forall_pair_neg_self_abs_add_le_iff (hφBar i)).mpr hbd φ' hφ'

/-- Voltage certificate upper bound $\sum_j A_{ij} + \mu_i \le b_i$. -/
theorem IsJointSynthesisLPFeasible.envelope_le_b
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : (∑ j : Fin N, A i j) + μ i ≤ b i := h.2.2.2.2.1 i

/-- Initial state-box bound $|z_{0,i}| \le r_{z,i}$. -/
theorem IsJointSynthesisLPFeasible.init_le_rz
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : |z₀ i| ≤ r_z i := (h.2.2.2.2.2.1 i).1

/-- Linear inward-pointing droop bound $d_i b_i \le r_{z,i}$. -/
theorem IsJointSynthesisLPFeasible.droop_b_le_rz
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : d i * b i ≤ r_z i := (h.2.2.2.2.2.1 i).2.1

/-- Radius lower bound $\underline r_i \le r_{z,i}$. -/
theorem IsJointSynthesisLPFeasible.rLo_le_rz
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : rLo i ≤ r_z i := (h.2.2.2.2.2.1 i).2.2

/-- Strict positivity `IsPosRadii r_z` for any feasible LP solution when $\underline r_i > 0$. -/
theorem IsJointSynthesisLPFeasible.isPosRadii
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (hrLo : ∀ i : Fin N, 0 < rLo i) : IsPosRadii r_z :=
  isPosRadii_of_pos_of_le hrLo h.rLo_le_rz

/-- Two-vertex inverter reserve inequalities from `IsJointSynthesisLPFeasible`. -/
theorem IsJointSynthesisLPFeasible.reserve_vertex_bounds
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (i : Fin N) :
    -QMax i + (∑ j : Fin N, V i j) ≤ qPhi i + y₀' * qY i ∧
      qPhi i + y₀' * qY i ≤ QMax i - (∑ j : Fin N, V i j) := h.2.2.2.2.2.2.1 y₀' hy₀' i

/-- Upper inverter reserve inequality $q_{\phi,i} + y'_0 q_{y,i} + \sum_j V_{ij} \le Q_i^{\max}$. -/
theorem IsJointSynthesisLPFeasible.reserve_vertex_pos_le
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (i : Fin N) :
    qPhi i + y₀' * qY i + ∑ j : Fin N, V i j ≤ QMax i := by
  linarith [(h.reserve_vertex_bounds hy₀' i).2]

/-- Lower inverter reserve inequality
$-(q_{\phi,i} + y'_0 q_{y,i}) + \sum_j V_{ij} \le Q_i^{\max}$. -/
theorem IsJointSynthesisLPFeasible.reserve_vertex_neg_le
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (i : Fin N) :
    -(qPhi i + y₀' * qY i) + ∑ j : Fin N, V i j ≤ QMax i := by
  linarith [(h.reserve_vertex_bounds hy₀' i).1]

/-- Diagonal feedback-shaping predicate `IsDiagShaped` extracted from
`IsJointSynthesisLPFeasible`. -/
theorem IsJointSynthesisLPFeasible.isDiagShaped
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
      U A V μ r_z b qPhi qY) :
    IsDiagShaped αLo αHi r_z (scaledVoltageSensitivity H U) := h.2.2.2.2.2.2.2.1

/-- Nonnegativity $\mu_i \ge 0$ of residual bounds. -/
theorem IsJointSynthesisLPFeasible.mu_nonneg
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : 0 ≤ μ i := (h.2.2.2.2.2.2.2.2 i).1

/-- Nonnegativity $b_i \ge 0$ of voltage certificates. -/
theorem IsJointSynthesisLPFeasible.b_nonneg
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : 0 ≤ b i := (h.2.2.2.2.2.2.2.2 i).2.1

/-- Nonnegativity $r_{z,i} \ge 0$ of virtual state-box radii. -/
theorem IsJointSynthesisLPFeasible.rz_nonneg
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (i : Fin N) : 0 ≤ r_z i := (h.2.2.2.2.2.2.2.2 i).2.2
end JointLPProjections

/-- Convexity of the feasible polyhedron of `IsJointSynthesisLPFeasible` in the joint decision
tuple $(U, A, V, \mu, r_z, b, q_\phi, q_y)$. -/
theorem convex_isJointSynthesisLPFeasible {N : ℕ} (M : Set (Fin N × Fin N))
    (H : Matrix (Fin N) (Fin N) ℝ) (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ)
    (rLo QMax αLo αHi : Fin N → ℝ) :
    Convex ℝ
      { x : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ×
          (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
        IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
          x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
          x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 } := by
  rw [convex_iff_forall_pos]
  rintro ⟨U₁, A₁, V₁, μ₁, rz₁, b₁, qPhi₁, qY₁⟩ hx
    ⟨U₂, A₂, V₂, μ₂, rz₂, b₂, qPhi₂, qY₂⟩ hy c₁ c₂ hc₁ hc₂ hcsum
  rw [Set.mem_ofPred_eq, isJointSynthesisLPFeasible_iff] at hx hy ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk] at hx hy ⊢
  obtain ⟨h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x⟩ := hx
  obtain ⟨h1y, h2y, h3y, h4y, h5y, h6y, h7y, h8y, h9y⟩ := hy
  have hconst : ∀ s : ℝ, c₁ * s + c₂ * s = s := fun s ↦ by
    calc c₁ * s + c₂ * s = (c₁ + c₂) * s := by ring
      _ = s := by rw [hcsum, one_mul]
  refine ⟨fun i j hij ↦ by simp [h1x i j hij, h1y i j hij], fun i j ↦ ?_, fun i j ↦ ?_,
    fun y₀' hy₀' i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun y₀' hy₀' i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hAx, hWxLo, hWxHi⟩ := h2x i j; obtain ⟨hAy, hWyLo, hWyHi⟩ := h2y i j
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hc₁.le hAx) (mul_nonneg hc₂.le hAy), by nlinarith, by nlinarith⟩
  · obtain ⟨hVx, hUxLo, hUxHi⟩ := h3x i j; obtain ⟨hVy, hUyLo, hUyHi⟩ := h3y i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hc₁.le hVx) (mul_nonneg hc₂.le hVy), by nlinarith, by nlinarith⟩
  · obtain ⟨hRxLo, hRxHi⟩ := h4x y₀' hy₀' i; obtain ⟨hRyLo, hRyHi⟩ := h4y y₀' hy₀' i
    have hvec : (c₁ • qPhi₁ + c₂ • qPhi₂) + y₀' • (c₁ • qY₁ + c₂ • qY₂) =
        c₁ • (qPhi₁ + y₀' • qY₁) + c₂ • (qPhi₂ + y₀' • qY₂) := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hconst y₀', hconst (φBar i)], by nlinarith [hconst y₀', hconst (φBar i)]⟩
  · have hsum : ∑ j : Fin N, (c₁ • A₁ + c₂ • A₂) i j =
        c₁ * (∑ j : Fin N, A₁ i j) + c₂ * (∑ j : Fin N, A₂ i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (h5x i) hc₁.le, mul_le_mul_of_nonneg_left (h5y i) hc₂.le]
  · obtain ⟨hzx, hdbx, hrLox⟩ := h6x i; obtain ⟨hzy, hdby, hrLoy⟩ := h6y i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hzx hc₁.le,
        mul_le_mul_of_nonneg_left hzy hc₂.le, hconst |z₀ i|],
      by nlinarith,
      by linarith [mul_le_mul_of_nonneg_left hrLox hc₁.le,
        mul_le_mul_of_nonneg_left hrLoy hc₂.le, hconst (rLo i)]⟩
  · obtain ⟨hQxLo, hQxHi⟩ := h7x y₀' hy₀' i; obtain ⟨hQyLo, hQyHi⟩ := h7y y₀' hy₀' i
    have hsum : ∑ j : Fin N, (c₁ • V₁ + c₂ • V₂) i j =
        c₁ * (∑ j : Fin N, V₁ i j) + c₂ * (∑ j : Fin N, V₂ i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hconst (QMax i)], by nlinarith [hconst (QMax i)]⟩
  · obtain ⟨hDxLo, hDxHi⟩ := h8x i; obtain ⟨hDyLo, hDyHi⟩ := h8y i
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨hμx, hbx, hrzx⟩ := h9x i; obtain ⟨hμy, hby, hrzy⟩ := h9y i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hc₁.le hμx) (mul_nonneg hc₂.le hμy),
      add_nonneg (mul_nonneg hc₁.le hbx) (mul_nonneg hc₂.le hby),
      add_nonneg (mul_nonneg hc₁.le hrzx) (mul_nonneg hc₂.le hrzy)⟩

/-- Separable regularized $\ell_1$ objective
$\|b\|_1 + \varepsilon_r \|r_z\|_1 + \varepsilon_A \|A\|_{1,1} + \varepsilon_V \|V\|_{1,1}$ of the
joint controller and certificate synthesis linear program. -/
noncomputable def jointSynthesisLPObjective {N : ℕ} (ε_r ε_A ε_V : ℝ)
    (A V : Matrix (Fin N) (Fin N) ℝ) (r_z b : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, |b i|) + ε_r * (∑ i : Fin N, |r_z i|) +
    ε_A * (∑ i : Fin N, ∑ j : Fin N, |A i j|) + ε_V * (∑ i : Fin N, ∑ j : Fin N, |V i j|)

/-- Definitional unfolding of `jointSynthesisLPObjective`. -/
theorem jointSynthesisLPObjective_def {N : ℕ} (ε_r ε_A ε_V : ℝ)
    (A V : Matrix (Fin N) (Fin N) ℝ) (r_z b : Fin N → ℝ) :
    jointSynthesisLPObjective ε_r ε_A ε_V A V r_z b =
      (∑ i : Fin N, |b i|) + ε_r * (∑ i : Fin N, |r_z i|) +
        ε_A * (∑ i : Fin N, ∑ j : Fin N, |A i j|) +
        ε_V * (∑ i : Fin N, ∑ j : Fin N, |V i j|) := rfl

/-- Evaluation of `jointSynthesisLPObjective`. -/
@[simp, grind =] theorem jointSynthesisLPObjective_apply {N : ℕ} (ε_r ε_A ε_V : ℝ)
    (A V : Matrix (Fin N) (Fin N) ℝ) (r_z b : Fin N → ℝ) :
    jointSynthesisLPObjective ε_r ε_A ε_V A V r_z b =
      (∑ i : Fin N, |b i|) + ε_r * (∑ i : Fin N, |r_z i|) +
        ε_A * (∑ i : Fin N, ∑ j : Fin N, |A i j|) +
        ε_V * (∑ i : Fin N, ∑ j : Fin N, |V i j|) := rfl

/-- Nonnegativity of `jointSynthesisLPObjective` for nonnegative regularization weights
$\varepsilon_r, \varepsilon_A, \varepsilon_V \ge 0$. -/
theorem jointSynthesisLPObjective_nonneg {N : ℕ} {ε_r ε_A ε_V : ℝ}
    (hε_r : 0 ≤ ε_r) (hε_A : 0 ≤ ε_A) (hε_V : 0 ≤ ε_V)
    (A V : Matrix (Fin N) (Fin N) ℝ) (r_z b : Fin N → ℝ) :
    0 ≤ jointSynthesisLPObjective ε_r ε_A ε_V A V r_z b := by
  rw [jointSynthesisLPObjective_apply]
  refine add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg hε_r (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) ?_) ?_
  · exact mul_nonneg hε_A (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · exact mul_nonneg hε_V (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Exact linear representation of `jointSynthesisLPObjective` without absolute values whenever
$A$, $V$, $r_z$, and $b$ are entrywise nonnegative. -/
theorem jointSynthesisLPObjective_eq_linear_of_nonneg {N : ℕ} (ε_r ε_A ε_V : ℝ)
    {A V : Matrix (Fin N) (Fin N) ℝ} {r_z b : Fin N → ℝ}
    (hA : ∀ i j : Fin N, 0 ≤ A i j) (hV : ∀ i j : Fin N, 0 ≤ V i j)
    (hrz : ∀ i : Fin N, 0 ≤ r_z i) (hb : ∀ i : Fin N, 0 ≤ b i) :
    jointSynthesisLPObjective ε_r ε_A ε_V A V r_z b =
      (∑ i : Fin N, b i) + ε_r * (∑ i : Fin N, r_z i) +
        ε_A * (∑ i : Fin N, ∑ j : Fin N, A i j) + ε_V * (∑ i : Fin N, ∑ j : Fin N, V i j) := by
  rw [jointSynthesisLPObjective_apply,
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hb i),
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hrz i),
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA i j),
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hV i j)]

/-- Linear objective reduction on any feasible point of `IsJointSynthesisLPFeasible`. -/
theorem IsJointSynthesisLPFeasible.objective_eq_linear {N : ℕ} {M : Set (Fin N × Fin N)}
    {H : Matrix (Fin N) (Fin N) ℝ} {d z₀ φBar : Fin N → ℝ} {y₀Lo y₀Hi : ℝ}
    {rLo QMax αLo αHi : Fin N → ℝ} {U A V : Matrix (Fin N) (Fin N) ℝ}
    {μ r_z b qPhi qY : Fin N → ℝ}
    (h : IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
      U A V μ r_z b qPhi qY) (ε_r ε_A ε_V : ℝ) :
    jointSynthesisLPObjective ε_r ε_A ε_V A V r_z b =
      (∑ i : Fin N, b i) + ε_r * (∑ i : Fin N, r_z i) +
        ε_A * (∑ i : Fin N, ∑ j : Fin N, A i j) + ε_V * (∑ i : Fin N, ∑ j : Fin N, V i j) :=
  jointSynthesisLPObjective_eq_linear_of_nonneg ε_r ε_A ε_V h.A_nonneg h.V_nonneg
    h.rz_nonneg h.b_nonneg

/-- Closed-loop sparsity, virtual-state invariance, inverter reactive-power reserve, and bus
voltage certificates for any feasible solution of `IsJointSynthesisLPFeasible` with an arbitrary
sensitivity matrix $H$ and disturbance signal $\phi(t)$ bounded componentwise by $\bar\phi \ge 0$.
-/
theorem joint_synthesis_certificates_of_bounds {N : ℕ} {τ : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ} {M : Set (Fin N × Fin N)}
    {H U A V G : Matrix (Fin N) (Fin N) ℝ}
    {φBar rLo QMax αLo αHi μ r_z b qPhi qY : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {φ y z q_g : ℝ → Fin N → ℝ}
    (hτ : ∀ i : Fin N, 0 < τ i) (hrLo : ∀ i : Fin N, 0 < rLo i)
    (hK : IsSectorBoundedDroop K d KBar) (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hφBar : ∀ i : Fin N, 0 ≤ φBar i)
    (hφ : ∀ t ≥ 0, ∀ i : Fin N, φ t i ∈ Set.Icc (-φBar i) (φBar i))
    (hFeas : IsJointSynthesisLPFeasible M H d (z 0) φBar y₀Lo y₀Hi rLo QMax αLo αHi
      U A V μ r_z b qPhi qY)
    (hG : G = recoveredCoordMatrix U r_z)
    (hqg : q_g = virtualCommand G z (affineFeedforward qPhi qY y₀))
    (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0, y t = voltageOutput H (q_g t) (φ t) (y₀ t)) :
    (∀ i j : Fin N, (i, j) ∉ M → G i j = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |z t i| ≤ r_z i) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |q_g t i| ≤ QMax i) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |y t i| ≤ b i) := by
  have hrPos : IsPosRadii r_z := hFeas.isPosRadii hrLo
  have hU : U = scaledCoordMatrix G r_z := by
    rw [hG, scaledCoordMatrix_recoveredCoordMatrix U hrPos]
  have hy_vc : ∀ t ≥ 0,
      y t = voltageOutput H (virtualCommand G z (affineFeedforward qPhi qY y₀) t) (φ t) (y₀ t) :=
    fun t ht ↦ by rw [← hqg]; exact hy t ht
  have hz_box : ∀ t ≥ 0, z t ∈ stateBox r_z :=
    lem_neighborhood_forward_invariance hτ hK hHead hU rfl
      hFeas.W_bounds (hFeas.residual_vertex_abs_le hφBar) hφ hTraj hy_vc hFeas.envelope_le_b
      hFeas.init_le_rz hFeas.droop_b_le_rz hrLo hFeas.rLo_le_rz
  refine ⟨sparse_of_scaledCoordMatrix hrPos hU fun i j hij ↦ hFeas.sparse_U hij,
    fun t ht i ↦ (mem_stateBox_iff.mp (hz_box t ht)) i, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · exact prop_neighborhood_inverter_limits_of_vertices hrPos hU hHead
      hFeas.U_bounds (fun _ hy₀' j ↦ hFeas.reserve_vertex_pos_le hy₀' j)
      (fun _ hy₀' j ↦ hFeas.reserve_vertex_neg_le hy₀' j) hz_box hqg ht i
  · exact (abs_voltage_le_neighborhood_envelope hHead hrPos hU rfl hFeas.W_bounds
      (hFeas.residual_vertex_abs_le hφBar) hz_box hφ hy_vc ht i).trans (hFeas.envelope_le_b i)

/-- Closed-loop safety, communication-sparsity inheritance, virtual-state invariance, inverter
reactive-power reserve, and bus voltage certificates for any feasible solution of the joint
synthesis linear program on a radial distribution feeder: defining
$G^\ast := U^\ast (R_z^\ast)^{-1}$ and $q_g(t) = G^\ast z(t) + q_\phi^\ast + y_0(t) q_y^\ast$, the
closed-loop droop system satisfies $G^\ast_{ij} = 0$ for all $(i, j) \notin \mathcal{M}$ and
$|z_i(t)| \le r^\ast_{z,i}$, $|q_{g,i}(t)| \le Q_i^{\max}$, and $|y_i(t)| \le b^\ast_i$ for all
$t \ge 0$ and $i \in \mathcal{N}$. -/
theorem joint_synthesis_certificates {N : ℕ} {τ R X R' X' rLo : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {M : Set (Fin N × Fin N)}
    {QMax αLo αHi : Fin N → ℝ} {U A V G : Matrix (Fin N) (Fin N) ℝ}
    {μ r_z b qPhi qY : Fin N → ℝ} {y z q_g : ℝ → Fin N → ℝ}
    (hτ : ∀ i : Fin N, 0 < τ i)
    (hR : ∀ k : Fin N, 0 ≤ R k) (hX : ∀ k : Fin N, 0 ≤ X k)
    (hR' : ∀ k : Fin N, 0 ≤ R' k) (hX' : ∀ k : Fin N, 0 ≤ X' k)
    (hrLo : ∀ i : Fin N, 0 < rLo i) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar) (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hFeas : IsJointSynthesisLPFeasible M (sensitivityMatrix X X') d (z 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (hG : G = recoveredCoordMatrix U r_z)
    (hqg : q_g = virtualCommand G z (affineFeedforward qPhi qY y₀))
    (hTraj : IsDroopTrajectory τ K y z)
    (hy : ∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix X X') (q_g t)
      (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t)) :
    (∀ i j : Fin N, (i, j) ∉ M → G i j = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |z t i| ≤ r_z i) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |q_g t i| ≤ QMax i) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |y t i| ≤ b i) :=
  joint_synthesis_certificates_of_bounds hτ hrLo hK hHead
    (exogenousPhiBound_nonneg hR hX hR' hX' hExo.ρBar_nonneg hExo.qcBar_nonneg)
    (fun _ ht i ↦ abs_le.mp (abs_exogenousPhi_le hR hX hR' hX' hExo ht i))
    hFeas hG hqg hTraj hy

/-- Direct squared-voltage deviation corollary $|\bar v^2 - v_i^2(t)| \le b^\ast_i$ of
`joint_synthesis_certificates` along a family of lossless Baran–Wu radial DistFlow solutions. -/
theorem joint_synthesis_certificates_distFlow {N : ℕ} {τ R X R' X' rLo : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ}
    {vHatSq : ℝ → Fin (N + 1) → ℝ} {P Q : ℝ → Fin (N + 1) → ℝ} {vSq : ℝ → Fin N → ℝ}
    {vBar y₀Lo y₀Hi : ℝ} {M : Set (Fin N × Fin N)}
    {QMax αLo αHi : Fin N → ℝ} {U A V G : Matrix (Fin N) (Fin N) ℝ}
    {μ r_z b qPhi qY : Fin N → ℝ} {z q_g : ℝ → Fin N → ℝ}
    (hτ : ∀ i : Fin N, 0 < τ i)
    (hR : ∀ k : Fin N, 0 ≤ R k) (hX : ∀ k : Fin N, 0 ≤ X k)
    (hR' : ∀ k : Fin N, 0 ≤ R' k) (hX' : ∀ k : Fin N, 0 ≤ X' k)
    (hrLo : ∀ i : Fin N, 0 < rLo i) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hHead : IsFeederHeadBounded (fun t ↦ vBar ^ 2 - vHatSq t 0) y₀Lo y₀Hi)
    (hFlow : ∀ t ≥ 0,
      IsRadialDistFlow R X R' X' (ρ t) (netPower (q_g t) (q_c t)) (P t) (Q t) (vHatSq t) (vSq t))
    (hFeas : IsJointSynthesisLPFeasible M (sensitivityMatrix X X') d (z 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY)
    (hG : G = recoveredCoordMatrix U r_z)
    (hqg : q_g = virtualCommand G z (affineFeedforward qPhi qY fun t ↦ vBar ^ 2 - vHatSq t 0))
    (hTraj : IsDroopTrajectory τ K (fun t i ↦ vBar ^ 2 - vSq t i) z) :
    (∀ i j : Fin N, (i, j) ∉ M → G i j = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |z t i| ≤ r_z i) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |q_g t i| ≤ QMax i) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |vBar ^ 2 - vSq t i| ≤ b i) :=
  joint_synthesis_certificates hτ hR hX hR' hX' hrLo hK hExo hHead hFeas hG hqg hTraj
    fun t ht ↦ (hFlow t ht).voltageDiff_eq_voltageOutput vBar

end ControllerSynthesisLP

/-! ### 5. Constructive LP feasibility and heterogeneous two-bus non-vacuity witness -/

section ConstructiveFeasibility

/-- Strict negativity $H_{ii} < 0$ of every diagonal entry of `sensitivityMatrix X X'` when
feeder reactances are strictly positive ($X_k > 0$) and lateral reactances are nonnegative
($X'_k \ge 0$). -/
theorem sensitivityMatrix_diag_neg {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k : Fin N, 0 < X k) (hX' : ∀ k : Fin N, 0 ≤ X' k) (i : Fin N) :
    sensitivityMatrix X X' i i < 0 := by
  rw [sensitivityMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, min_self]
  linarith [Finset.sum_pos (fun k _ ↦ hX k) ⟨i, Finset.mem_Iic.mpr le_rfl⟩, hX' i]

/-- Constructive feasibility of `IsJointSynthesisLPFeasible` for any communication mask
$\mathcal{M}$ containing the diagonal ($(i, i) \in \mathcal{M}$ for all $i \in \mathcal{N}$):
whenever $H_{ii} < 0$, $0 < \underline\alpha_i \le \bar\alpha_i$, the scaled local-gain loop
sum satisfies $d_i \sum_j (|H_{ij}| / |H_{jj}|) \underline\alpha_j < 1$, and $Q_i^{\max}$ covers
the local feedback reserve $(\underline\alpha_i / |H_{ii}|) R_0$ at the constructive uniform box
radius $R_0$, the joint synthesis LP is constructively feasible. -/
theorem exists_isJointSynthesisLPFeasible_of_diag_mem_mask {N : ℕ}
    {M : Set (Fin N × Fin N)} (hMask : ∀ i : Fin N, (i, i) ∈ M)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH_diag : ∀ i : Fin N, H i i < 0)
    {d z₀ φBar : Fin N → ℝ} (hφBar : ∀ i : Fin N, 0 ≤ φBar i)
    (y₀Lo y₀Hi : ℝ) {rLo QMax αLo αHi : Fin N → ℝ}
    (hαLo : ∀ i : Fin N, 0 < αLo i) (hαLe : ∀ i : Fin N, αLo i ≤ αHi i)
    (hSmallGain : ∀ i : Fin N, d i * (∑ j : Fin N, (|H i j| / |H j j|) * αLo j) < 1)
    (hQMax :
      let μ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
      let θ := fun i ↦ d i * (∑ j : Fin N, (|H i j| / |H j j|) * αLo j)
      let R₀ := ∑ k : Fin N, max (max |z₀ k| (rLo k)) (d k * μ k / (1 - θ k))
      ∀ i : Fin N, (αLo i / |H i i|) * R₀ ≤ QMax i) :
    ∃ (U A V : Matrix (Fin N) (Fin N) ℝ) (μ r_z b qPhi qY : Fin N → ℝ),
      IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
        U A V μ r_z b qPhi qY := by
  let μ : Fin N → ℝ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
  let θ : Fin N → ℝ := fun i ↦ d i * (∑ j : Fin N, (|H i j| / |H j j|) * αLo j)
  let rReq : Fin N → ℝ := fun k ↦ max (max |z₀ k| (rLo k)) (d k * μ k / (1 - θ k))
  have hrReq_nn : ∀ k : Fin N, 0 ≤ rReq k := fun k ↦
    (abs_nonneg (z₀ k)).trans ((le_max_left _ _).trans (le_max_left _ _))
  let R₀ : ℝ := ∑ k : Fin N, rReq k
  have hR₀_nn : 0 ≤ R₀ := Finset.sum_nonneg fun k _ ↦ hrReq_nn k
  have hrReq_le : ∀ i : Fin N, rReq i ≤ R₀ := fun i ↦
    Finset.single_le_sum (fun k _ ↦ hrReq_nn k) (Finset.mem_univ i)
  let γ : Fin N → ℝ := fun j ↦ αLo j / |H j j|
  have hH_abs_pos : ∀ j : Fin N, 0 < |H j j| := fun j ↦ abs_pos.mpr (hH_diag j).ne
  have hγ_pos : ∀ j : Fin N, 0 < γ j := fun j ↦ div_pos (hαLo j) (hH_abs_pos j)
  let r_z : Fin N → ℝ := fun _ ↦ R₀
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun j ↦ γ j * R₀)
  let A : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ |(H * U) i j|
  let b : Fin N → ℝ := fun i ↦ (∑ j : Fin N, A i j) + μ i
  have hU_nn : ∀ i j : Fin N, 0 ≤ U i j := fun i j ↦ by
    dsimp only [U]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]; exact mul_nonneg (hγ_pos i).le hR₀_nn
    · rw [Matrix.diagonal_apply_ne _ hij]
  have hHU_apply : ∀ i j : Fin N, (H * U) i j = H i j * (γ j * R₀) := fun i j ↦ by
    dsimp only [U]; rw [Matrix.mul_diagonal]
  refine ⟨U, A, U, μ, r_z, b, 0, 0, isJointSynthesisLPFeasible_iff.mpr
    ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ fun h ↦ hij (h ▸ hMask i),
      fun _ _ ↦ ⟨abs_nonneg _, neg_abs_le _, le_abs_self _⟩,
      fun i j ↦ ⟨hU_nn i j, by linarith [hU_nn i j], le_rfl⟩, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro y₀' hy₀' i
    have hmv0 : (H *ᵥ ((0 : Fin N → ℝ) + y₀' • (0 : Fin N → ℝ))) i = 0 := by simp
    rw [hmv0, add_zero]
    have hy0_abs : |y₀'| ≤ feederHeadUniformBound y₀Lo y₀Hi := by
      rw [feederHeadUniformBound_apply]
      rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
      · exact le_max_left _ _
      · rw [Set.mem_singleton_iff.mp hs]; exact le_max_right _ _
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy0_abs
    dsimp only [μ]; exact ⟨by linarith, by linarith⟩
  · intro i
    have hi_le := hrReq_le i
    refine ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hi_le, ?_,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hi_le⟩
    have hAsum : ∑ j : Fin N, A i j = (∑ j : Fin N, (|H i j| / |H j j|) * αLo j) * R₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [A, γ]
      rw [hHU_apply i j, abs_mul, abs_mul, abs_of_pos (hγ_pos j), abs_of_nonneg hR₀_nn]; ring
    have hdiv : d i * μ i / (1 - θ i) ≤ R₀ := (le_max_right _ _).trans hi_le
    have hmul := (div_le_iff₀ (sub_pos.mpr (hSmallGain i))).mp hdiv
    dsimp only [b, r_z, θ] at hmul ⊢
    rw [hAsum]; nlinarith
  · intro _ _ i
    have hVsum : ∑ j : Fin N, U i j = (αLo i / |H i i|) * R₀ :=
      (Finset.sum_eq_single i (fun j _ hji ↦ Matrix.diagonal_apply_ne _ hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (Matrix.diagonal_apply_eq _ i)
    rw [hVsum]; simp only [Pi.zero_apply, mul_zero, add_zero]
    exact ⟨by linarith [hQMax i], by linarith [hQMax i]⟩
  · intro i
    have hdiag : (H * U) i i = -αLo i * R₀ := by
      rw [hHU_apply i i]; dsimp only [γ]; rw [abs_of_neg (hH_diag i)]
      field_simp [(hH_diag i).ne]
    rw [hdiag]; dsimp only [r_z]; exact ⟨by nlinarith [hαLe i, hR₀_nn], le_rfl⟩
  · intro i
    have hμ_nn : 0 ≤ μ i := add_nonneg (hφBar i) (feederHeadUniformBound_nonneg y₀Lo y₀Hi)
    exact ⟨hμ_nn, add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hμ_nn, hR₀_nn⟩

/-- Purely local diagonal-mask feasibility corollary for `sensitivityMatrix X X'` when
$X_k > 0$ and $X'_k \ge 0$: even under zero inter-bus communication
$\mathcal{M} = \{(i, j) \mid i = j\}$, the joint synthesis LP is constructively feasible for
sufficiently small positive shaping gains $\underline\alpha_j > 0$ and adequate inverter reserve
$Q^{\max}$. -/
theorem exists_isJointSynthesisLPFeasible_diagonal_mask {N : ℕ}
    {X X' : Fin N → ℝ} (hX : ∀ k : Fin N, 0 < X k) (hX' : ∀ k : Fin N, 0 ≤ X' k)
    {d z₀ φBar : Fin N → ℝ} (hφBar : ∀ i : Fin N, 0 ≤ φBar i)
    (y₀Lo y₀Hi : ℝ) {rLo QMax αLo αHi : Fin N → ℝ}
    (hαLo : ∀ i : Fin N, 0 < αLo i) (hαLe : ∀ i : Fin N, αLo i ≤ αHi i)
    (hSmallGain : ∀ i : Fin N, d i * (∑ j : Fin N,
      (|sensitivityMatrix X X' i j| / |sensitivityMatrix X X' j j|) * αLo j) < 1)
    (hQMax :
      let μ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
      let θ := fun i ↦ d i * (∑ j : Fin N,
        (|sensitivityMatrix X X' i j| / |sensitivityMatrix X X' j j|) * αLo j)
      let R₀ := ∑ k : Fin N, max (max |z₀ k| (rLo k)) (d k * μ k / (1 - θ k))
      ∀ i : Fin N, (αLo i / |sensitivityMatrix X X' i i|) * R₀ ≤ QMax i) :
    ∃ (U A V : Matrix (Fin N) (Fin N) ℝ) (μ r_z b qPhi qY : Fin N → ℝ),
      IsJointSynthesisLPFeasible { p : Fin N × Fin N | p.1 = p.2 }
        (sensitivityMatrix X X') d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U A V μ r_z b qPhi qY :=
  exists_isJointSynthesisLPFeasible_of_diag_mem_mask (fun _ ↦ rfl)
    (sensitivityMatrix_diag_neg hX hX') hφBar y₀Lo y₀Hi hαLo hαLe hSmallGain hQMax

/-- Inverse-sensitivity full-communication feasibility of `IsJointSynthesisLPFeasible` on
$\mathcal{M} = \mathrm{Set.univ}$ whenever $H$ is invertible, $0 < \underline\alpha_i \le
\bar\alpha_i$, $d_i \underline\alpha_i < 1$ at each bus $i$, and $Q_i^{\max}$ covers
$\sum_j |(H^{-1})_{ij}| \underline\alpha_j r_{z,j}$. -/
theorem exists_isJointSynthesisLPFeasible_univ_inv {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : IsUnit H)
    {d z₀ φBar : Fin N → ℝ} (hφBar : ∀ i : Fin N, 0 ≤ φBar i)
    (y₀Lo y₀Hi : ℝ) {rLo QMax αLo αHi : Fin N → ℝ} (hrLo : ∀ i : Fin N, 0 < rLo i)
    (hαLo : ∀ i : Fin N, 0 < αLo i) (hαLe : ∀ i : Fin N, αLo i ≤ αHi i)
    (hαd : ∀ i : Fin N, d i * αLo i < 1)
    (hQMax :
      let μ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
      let r_z := fun i ↦ max (max |z₀ i| (rLo i)) (d i * μ i / (1 - d i * αLo i))
      ∀ i : Fin N, ∑ j : Fin N, |H⁻¹ i j| * (αLo j * r_z j) ≤ QMax i) :
    ∃ (U A V : Matrix (Fin N) (Fin N) ℝ) (μ r_z b qPhi qY : Fin N → ℝ),
      IsJointSynthesisLPFeasible Set.univ H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
        U A V μ r_z b qPhi qY := by
  let μ : Fin N → ℝ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
  let r_z : Fin N → ℝ := fun i ↦ max (max |z₀ i| (rLo i)) (d i * μ i / (1 - d i * αLo i))
  have hrz_pos : ∀ i : Fin N, 0 < r_z i := fun i ↦
    (hrLo i).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  let U : Matrix (Fin N) (Fin N) ℝ := -H⁻¹ * Matrix.diagonal (fun j ↦ αLo j * r_z j)
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun j ↦ αLo j * r_z j)
  let V : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ |U i j|
  let b : Fin N → ℝ := fun i ↦ αLo i * r_z i + μ i
  have hHU : H * U = -Matrix.diagonal (fun j ↦ αLo j * r_z j) := by
    dsimp only [U]
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH), Matrix.one_mul]
  have hA_nn : ∀ i j : Fin N, 0 ≤ A i j := fun i j ↦ by
    dsimp only [A]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]; exact mul_nonneg (hαLo i).le (hrz_pos i).le
    · rw [Matrix.diagonal_apply_ne _ hij]
  have hAsum : ∀ i : Fin N, ∑ j : Fin N, A i j = αLo i * r_z i := fun i ↦
    (Finset.sum_eq_single i (fun j _ hji ↦ Matrix.diagonal_apply_ne _ hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (Matrix.diagonal_apply_eq _ i)
  refine ⟨U, A, V, μ, r_z, b, 0, 0, isJointSynthesisLPFeasible_iff.mpr
    ⟨fun _ _ hij ↦ absurd (Set.mem_univ _) hij,
      fun i j ↦ by
        rw [hHU, Matrix.neg_apply]; dsimp only [A] at hA_nn ⊢
        exact ⟨hA_nn i j, le_rfl, by linarith [hA_nn i j]⟩,
      fun _ _ ↦ ⟨abs_nonneg _, neg_abs_le _, le_abs_self _⟩, ?_,
      fun i ↦ by rw [hAsum i], ?_, ?_, ?_, ?_⟩⟩
  · intro y₀' hy₀' i
    have hmv0 : (H *ᵥ ((0 : Fin N → ℝ) + y₀' • (0 : Fin N → ℝ))) i = 0 := by simp
    rw [hmv0, add_zero]
    have hy0_abs : |y₀'| ≤ feederHeadUniformBound y₀Lo y₀Hi := by
      rw [feederHeadUniformBound_apply]
      rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
      · exact le_max_left _ _
      · rw [Set.mem_singleton_iff.mp hs]; exact le_max_right _ _
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy0_abs
    dsimp only [μ]; exact ⟨by linarith, by linarith⟩
  · intro i
    have hmul := (div_le_iff₀ (sub_pos.mpr (hαd i))).mp (le_max_right _ _ : _ ≤ r_z i)
    refine ⟨(le_max_left _ _).trans (le_max_left _ _), ?_,
      (le_max_right _ _).trans (le_max_left _ _)⟩
    dsimp only [b]; nlinarith
  · intro _ _ i
    have hVsum : ∑ j : Fin N, V i j ≤ QMax i := by
      have hV_eq : ∀ j : Fin N, V i j = |H⁻¹ i j| * (αLo j * r_z j) := fun j ↦ by
        dsimp only [V, U]
        rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_diagonal, abs_neg, abs_mul,
          abs_of_pos (mul_pos (hαLo j) (hrz_pos j))]
      simp_rw [hV_eq]; exact hQMax i
    simp only [Pi.zero_apply, mul_zero, add_zero]; exact ⟨by linarith, by linarith⟩
  · intro i
    rw [hHU, Matrix.neg_apply, Matrix.diagonal_apply_eq]
    exact ⟨by nlinarith [hαLe i, (hrz_pos i).le], by linarith⟩
  · intro i
    have hμ_nn : 0 ≤ μ i := add_nonneg (hφBar i) (feederHeadUniformBound_nonneg y₀Lo y₀Hi)
    exact ⟨hμ_nn, add_nonneg (mul_nonneg (hαLo i).le (hrz_pos i).le) hμ_nn, (hrz_pos i).le⟩

/-- Concrete heterogeneous two-bus radial distribution feeder non-vacuity witness jointly
inhabiting `IsSectorBoundedDroop` (dead-zone piecewise-affine droop), `IsExogenousBounded`,
`IsFeederHeadBounded`, `IsPosRadii`, `IsDiagShaped`, `IsJointSynthesisLPFeasible` under the
strictly sparse communication mask $\mathcal{M} = \{(i, j) \mid i = j\}$, `IsDroopTrajectory`
with heterogeneous time constants $\tau = (1, 2)$ and nonzero time-varying state and disturbance
trajectories, and all four closed-loop conclusions of `joint_synthesis_certificates`. -/
theorem exists_jointSynthesisLP_nonvacuous_finTwo :
    ∃ (τ R X R' X' rLo : Fin 2 → ℝ) (K : Fin 2 → ℝ → ℝ) (d KBar : Fin 2 → ℝ)
      (ρ q_c : ℝ → Fin 2 → ℝ) (ρBar qcBar : Fin 2 → ℝ) (y₀ : ℝ → ℝ) (y₀Lo y₀Hi : ℝ)
      (M : Set (Fin 2 × Fin 2)) (QMax αLo αHi : Fin 2 → ℝ)
      (U A V G : Matrix (Fin 2) (Fin 2) ℝ) (μ r_z b qPhi qY : Fin 2 → ℝ)
      (y z q_g : ℝ → Fin 2 → ℝ),
      (∀ i, 0 < τ i) ∧ τ 0 ≠ τ 1 ∧ (∀ k, 0 < R k) ∧ (∀ k, 0 < X k) ∧
      (∀ k, 0 ≤ R' k) ∧ (∀ k, 0 ≤ X' k) ∧ (∀ i, 0 < rLo i) ∧
      IsSectorBoundedDroop K d KBar ∧ IsExogenousBounded ρ q_c ρBar qcBar ∧
      IsFeederHeadBounded y₀ y₀Lo y₀Hi ∧ ((0, 1) ∉ M ∧ ∀ i : Fin 2, (i, i) ∈ M) ∧
      IsJointSynthesisLPFeasible M (sensitivityMatrix X X') d (z 0)
        (exogenousPhiBound R X R' X' ρBar qcBar) y₀Lo y₀Hi rLo QMax αLo αHi
        U A V μ r_z b qPhi qY ∧
      G = recoveredCoordMatrix U r_z ∧ G ≠ 0 ∧ z 0 ≠ 0 ∧ y₀ 0 ≠ 0 ∧
      q_g = virtualCommand G z (affineFeedforward qPhi qY y₀) ∧
      IsDroopTrajectory τ K y z ∧
      (∀ t ≥ 0, y t = voltageOutput (sensitivityMatrix X X') (q_g t)
        (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t)) ∧
      (∀ i j : Fin 2, (i, j) ∉ M → G i j = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin 2, |z t i| ≤ r_z i) ∧
      (∀ t ≥ 0, ∀ i : Fin 2, |q_g t i| ≤ QMax i) ∧
      (∀ t ≥ 0, ∀ i : Fin 2, |y t i| ≤ b i) := by
  let τ : Fin 2 → ℝ := ![1, 2]
  let R : Fin 2 → ℝ := fun _ ↦ 1 / 10
  let X : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let zVec : Fin 2 → ℝ := fun _ ↦ 0
  let rLo : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let K : Fin 2 → ℝ → ℝ := fun _ ↦ piecewiseAffineDroop (-2) (-1) 1 2 (1 / 2)
  let d : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ρ : ℝ → Fin 2 → ℝ := fun t _ ↦ (1 / 20) * Real.exp (-t)
  let ρBar : Fin 2 → ℝ := fun _ ↦ 1 / 20
  let y₀ : ℝ → ℝ := fun t ↦ (1 / 20) * Real.exp (-t)
  let M : Set (Fin 2 × Fin 2) := { p | p.1 = p.2 }
  let QMax : Fin 2 → ℝ := fun _ ↦ 1
  let αLo : Fin 2 → ℝ := fun _ ↦ 1 / 10
  let αHi : Fin 2 → ℝ := fun _ ↦ 1 / 5
  let r_z : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 1 / 10)
  let H : Matrix (Fin 2) (Fin 2) ℝ := sensitivityMatrix X zVec
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ |(H * U) i j|
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 5
  let G : Matrix (Fin 2) (Fin 2) ℝ := recoveredCoordMatrix U r_z
  let z₀ : Fin 2 → ℝ := ![1 / 5, -1 / 4]
  let z : ℝ → Fin 2 → ℝ := fun t i ↦ z₀ i * Real.exp (-t / τ i)
  let q_g : ℝ → Fin 2 → ℝ := virtualCommand G z (affineFeedforward 0 0 y₀)
  let y : ℝ → Fin 2 → ℝ := fun t ↦
    voltageOutput H (q_g t) (exogenousPhi R X zVec zVec (ρ t) (ρ t)) (y₀ t)
  have hτ : ∀ i : Fin 2, 0 < τ i := fun i ↦ by fin_cases i <;> norm_num [τ]
  have hR_pos : ∀ k : Fin 2, 0 < R k := fun _ ↦ by norm_num [R]
  have hX_pos : ∀ k : Fin 2, 0 < X k := fun _ ↦ by norm_num [X]
  have hR : ∀ k : Fin 2, 0 ≤ R k := fun k ↦ (hR_pos k).le
  have hX : ∀ k : Fin 2, 0 ≤ X k := fun k ↦ (hX_pos k).le
  have hzVec : ∀ k : Fin 2, 0 ≤ zVec k := fun _ ↦ le_rfl
  have hrLo : ∀ i : Fin 2, 0 < rLo i := fun _ ↦ by norm_num [rLo]
  have hK : IsSectorBoundedDroop K d d :=
    (isSectorBoundedDroop_piecewiseAffineDroop_iff (yMin := fun _ ↦ -2) (yM := fun _ ↦ -1)
      (yN := fun _ ↦ 1) (yMax := fun _ ↦ 2) (KBar := d) (d := d) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mpr fun _ ↦ by norm_num [d]
  have hexp_le_one : ∀ {t : ℝ}, 0 ≤ t → Real.exp (-t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (by linarith)
  have hExo : IsExogenousBounded ρ ρ ρBar ρBar := isExogenousBounded_iff.mpr
    ⟨fun _ ↦ by norm_num [ρBar], fun _ ↦ by norm_num [ρBar], fun t ht _ ↦ by
      have hexp1 := hexp_le_one ht; dsimp only [ρ, ρBar]
      rw [abs_of_nonneg (by positivity)]; exact ⟨by linarith, by linarith⟩⟩
  have hHead : IsFeederHeadBounded y₀ (-1 / 20) (1 / 20) := isFeederHeadBounded_iff.mpr
    ⟨by norm_num, fun t ht ↦ by
      have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have hexp1 := hexp_le_one ht; dsimp only [y₀]; exact ⟨by linarith, by linarith⟩⟩
  have hz0_eq : z 0 = z₀ := by ext i; simp [z]
  have hH_val : H 0 0 = -1 / 2 ∧ H 0 1 = -1 / 2 ∧ H 1 0 = -1 / 2 ∧ H 1 1 = -1 := by
    have hI0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
    have hI1 : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [H] <;> rw [sensitivityMatrix_apply]
    · simp [hI0, X, zVec]; norm_num
    · simp [hI0, show (0 : Fin 2) ≠ 1 by decide, X]; norm_num
    · simp [hI0, show (1 : Fin 2) ≠ 0 by decide, X]; norm_num
    · simp [hI1, X, zVec]; norm_num
  obtain ⟨hH00, hH01, hH10, hH11⟩ := hH_val
  have hHU_apply : ∀ i j : Fin 2, (H * U) i j = H i j * (1 / 10) := fun i j ↦ by
    dsimp only [U]; rw [Matrix.mul_diagonal]
  have hφBar_le : ∀ i : Fin 2, exogenousPhiBound R X zVec zVec ρBar ρBar i ≤ 7 / 50 := fun i ↦ by
    rw [exogenousPhiBound_apply]
    have hsub : ∀ k : Fin 2,
        R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, ρBar j) ≤
          R k * (∑ j : Fin 2, ρBar j) + X k * (∑ j : Fin 2, ρBar j) := fun k ↦
      add_le_add
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := ρBar)
          (Finset.subset_univ _) fun _ _ _ ↦ by norm_num [ρBar]) (hR k))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (f := ρBar)
          (Finset.subset_univ _) fun _ _ _ ↦ by norm_num [ρBar]) (hX k))
    have hIic : ∑ k ∈ Finset.Iic i,
        (R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, ρBar j)) ≤ 7 / 100 := by
      refine (Finset.sum_le_sum fun k _ ↦ hsub k).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k ↦ R k * (∑ j : Fin 2, ρBar j) + X k * (∑ j : Fin 2, ρBar j))
          (Finset.subset_univ _) fun k _ _ ↦
            add_nonneg (mul_nonneg (hR k) (Finset.sum_nonneg fun _ _ ↦ by norm_num [ρBar]))
              (mul_nonneg (hX k) (Finset.sum_nonneg fun _ _ ↦ by norm_num [ρBar]))).trans ?_)
      norm_num [Fin.sum_univ_two, R, X, ρBar]
    have hlat : 2 * zVec i * ρBar i + 2 * zVec i * ρBar i = 0 := by norm_num [zVec]
    linarith
  have hFeas : IsJointSynthesisLPFeasible M H d (z 0)
      (exogenousPhiBound R X zVec zVec ρBar ρBar) (-1 / 20) (1 / 20)
      rLo QMax αLo αHi U A U μ r_z r_z 0 0 := by
    rw [isJointSynthesisLPFeasible_iff]
    refine ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij,
      fun _ _ ↦ ⟨abs_nonneg _, neg_abs_le _, le_abs_self _⟩,
      fun i j ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ by norm_num [μ, r_z]⟩
    · by_cases hij : i = j
      · subst hij; simp only [U, Matrix.diagonal_apply_eq]; norm_num
      · simp [U, hij]
    · intro y₀' hy₀' i
      have hmv0 : (H *ᵥ ((0 : Fin 2 → ℝ) + y₀' • (0 : Fin 2 → ℝ))) i = 0 := by simp
      rw [hmv0, add_zero]
      have hy0_bd : -1 / 20 ≤ y₀' ∧ y₀' ≤ 1 / 20 := by
        rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
        · norm_num
        · rw [Set.mem_singleton_iff.mp hs]; norm_num
      have hφi := hφBar_le i; dsimp only [μ]; exact ⟨by linarith, by linarith⟩
    · intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · dsimp only [A, μ, r_z]
        rw [Fin.sum_univ_two, hHU_apply 0 0, hHU_apply 0 1, hH00, hH01]; norm_num
      · dsimp only [A, μ, r_z]
        rw [Fin.sum_univ_two, hHU_apply 1 0, hHU_apply 1 1, hH10, hH11]; norm_num
    · intro i; rw [hz0_eq]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num [z₀, r_z, d, rLo]
    · intro _ _ i
      have hVsum : ∑ j : Fin 2, U i j = 1 / 10 := by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [U, Fin.sum_univ_two]
      rw [hVsum]; norm_num [QMax]
    · intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [hHU_apply 0 0, hH00]; norm_num [αLo, αHi, r_z]
      · rw [hHU_apply 1 1, hH11]; norm_num [αLo, αHi, r_z]
  have hrPos : IsPosRadii r_z := hFeas.isPosRadii hrLo
  have hG_ne : G ≠ 0 :=
    recoveredCoordMatrix_ne_zero_of_isDiagShaped hrPos (fun _ ↦ by norm_num [αLo])
      hFeas.isDiagShaped
  have hz0_ne : z 0 ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 0; rw [hz0_eq] at hval; norm_num [z₀] at hval
  have hy0_ne : y₀ 0 ≠ 0 := by norm_num [y₀]
  have hz_box_direct : ∀ t ≥ 0, z t ∈ stateBox r_z := fun t ht ↦ by
    rw [mem_stateBox_iff]; intro i
    have hexp_le : Real.exp (-t / τ i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (hτ i).le)
    dsimp only [z]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul : |z₀ i| * Real.exp (-t / τ i) ≤ |z₀ i| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le (abs_nonneg (z₀ i))
    have hz0_le : |z₀ i| ≤ r_z i := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num [z₀, r_z]
    exact hmul.trans hz0_le
  have hφBar_nn : ∀ i : Fin 2, 0 ≤ exogenousPhiBound R X zVec zVec ρBar ρBar i :=
    exogenousPhiBound_nonneg hR hX hzVec hzVec hExo.ρBar_nonneg hExo.qcBar_nonneg
  have hφ_mem : ∀ t ≥ 0, ∀ i : Fin 2,
      exogenousPhi R X zVec zVec (ρ t) (ρ t) i ∈
        Set.Icc (-exogenousPhiBound R X zVec zVec ρBar ρBar i)
          (exogenousPhiBound R X zVec zVec ρBar ρBar i) :=
    fun t ht i ↦ abs_le.mp (abs_exogenousPhi_le hR hX hzVec hzVec hExo ht i)
  have hU_eq : U = scaledCoordMatrix G r_z := (scaledCoordMatrix_recoveredCoordMatrix U hrPos).symm
  have hy_half : ∀ t ≥ 0, ∀ i : Fin 2, |y t i| ≤ 1 / 2 := fun t ht i ↦
    (abs_voltage_le_neighborhood_envelope hHead hrPos hU_eq rfl hFeas.W_bounds
      (hFeas.residual_vertex_abs_le hφBar_nn) hz_box_direct hφ_mem (fun _ _ ↦ rfl) ht i).trans
      (hFeas.envelope_le_b i)
  have hTraj : IsDroopTrajectory τ K y z := by
    rw [isDroopTrajectory_iff]; intro t ht i
    have hy_bd := abs_le.mp (hy_half t ht i)
    have hK0 : K i (y t i) = 0 := by
      dsimp only [K]; rw [piecewiseAffineDroop_apply]
      simp [show ¬(y t i ≤ -2) by linarith [hy_bd.1], show ¬(y t i ≤ -1) by linarith [hy_bd.1],
        show y t i ≤ 1 by linarith [hy_bd.2]]
    rw [hK0, mul_zero, add_zero]
    have hlin : HasDerivAt (fun s ↦ -s / τ i) (-1 / τ i) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg).div_const (τ i)
    exact ((hlin.exp).const_mul (z₀ i)).congr_deriv (by dsimp only [z]; ring)
  have hCert := joint_synthesis_certificates hτ hR hX hzVec hzVec hrLo hK hExo hHead hFeas rfl rfl
    hTraj fun _ _ ↦ rfl
  exact ⟨τ, R, X, zVec, zVec, rLo, K, d, d, ρ, ρ, ρBar, ρBar, y₀, -1 / 20, 1 / 20, M, QMax,
    αLo, αHi, U, A, U, G, μ, r_z, r_z, 0, 0, y, z, q_g,
    hτ, by norm_num [τ], hR_pos, hX_pos, hzVec, hzVec, hrLo, hK, hExo, hHead,
    ⟨by decide, fun _ ↦ rfl⟩, hFeas, rfl, hG_ne, hz0_ne, hy0_ne, rfl, hTraj,
    fun _ _ ↦ rfl, hCert.1, hCert.2.1, hCert.2.2.1, hCert.2.2.2⟩

end ConstructiveFeasibility

end Papers.arxiv_2608_11141
