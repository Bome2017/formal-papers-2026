module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Marieke Heidema, Henk J. van
   Waarde, "Robust stabilization of discrete-time linear systems requires nonlinear dynamic
   feedback", arXiv:2608.19010, https://arxiv.org/abs/2608.19010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19010.DynamicFeedback

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Polytopic Set Covering and Vertex Linear Matrix Inequalities

This module formalizes the polytopic uncertainty parametrization, the vertex linear matrix
inequality (LMI) characterization of $\alpha$-quadratic stabilizability, and the adaptive
bisection covering algorithm (Algorithm 1) for polytopic sets of discrete-time linear systems
$x(t + 1) = A(\theta) x(t) + B(\theta) u(t)$.

Specifically, on canonical real matrix-pair spaces
`Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ`, we establish:

* **Affine polytopic uncertainty sets and hyper-rectangles**: `polytopeMatrixA`,
  `polytopeMatrixB`, `polytopicPair`, `paramHyperRect`, `hyperRectVertices`, and
  `polytopicSystemSet`, together with continuity, compactness (`isCompact_paramHyperRect`,
  `isCompact_polytopicSystemSet`), vertex inclusion (`hyperRectVertices_subset_paramHyperRect`),
  and coordinatewise affine-convex extension from vertices to the full hyper-rectangle
  (`forall_mem_paramHyperRect_of_convex_of_forall_mem_vertices`).
* **Vertex LMI characterization of $\alpha$-quadratic stabilizability**: the $3 \times 3$ block
  matrix `vertexLmiBlockMatrix`, its Hermitian symmetry for symmetric $Q > 0$, exact Schur
  complement equivalence with $\alpha^2 Q - (A Q + B L)^\top Q^{-1} (A Q + B L) \ge Q^2$
  (`vertexLmiBlockMatrix_posSemidef_iff`), Loewner congruence to
  $\alpha^2 P - (A + B K)^\top P (A + B K) \ge I$ under $P = Q^{-1}$ and $K = L Q^{-1}$, affine
  convexity of the vertex LMI in $\theta$, and the complete equivalence between
  $\alpha$-quadratic stabilizability of a polytopic set and vertex LMI feasibility
  (`isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi`).
* **Polytopic set covering algorithm (Algorithm 1)**: hyper-rectangle bisection along a longest
  coordinate edge (`longestEdgeIndex`, `bisectHyperRectLeft`, `bisectHyperRectRight`), the
  exact state and step relation (`PolytopeCoverState`, `PolytopeCoverStep`), preservation of the
  cover and Loewner-certificate invariants (`PolytopeCoverInvariant.step`), soundness upon
  termination (`PolytopeCoverInvariant.loewner_cover_of_active_eq_nil`), and finite termination
  whenever $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(\alpha)$
  (`exists_polytopeCover_terminates`).

## Main declarations

* `polytopeMatrixA`, `polytopeMatrixB`, `polytopicPair`, `paramHyperRect`, `hyperRectVertices`,
  `polytopicSystemSet`, `isCompact_paramHyperRect`, `isCompact_polytopicSystemSet`,
  `hyperRectVertices_subset_paramHyperRect`,
  `forall_mem_paramHyperRect_of_convex_of_forall_mem_vertices`.
* `vertexLmiBlockMatrix`, `vertexLmiBlockMatrix_def`, `vertexLmiBlockMatrix_isHermitian`,
  `vertexLmiBlockMatrix_posSemidef_iff`, `loewner_lyapunov_of_vertex_lmi_polytopicSystemSet`,
  `isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi`.
* `longestEdgeIndex`, `bisectHyperRectLeft`, `bisectHyperRectRight`, `PolytopeCoverState`,
  `PolytopeCoverInvariant`, `PolytopeCoverStep`, `PolytopeCoverInvariant.init`,
  `PolytopeCoverInvariant.step`, `PolytopeCoverInvariant.loewner_cover_of_active_eq_nil`,
  `exists_polytopeCover_terminates`.

## Source correspondence

Corresponds to Section VII (`design.tex`) of
Amir Shakouri, Marieke Heidema, and Henk J. van Waarde, *Robust Stabilization of Discrete-Time
Linear Systems Requires Nonlinear Dynamic Feedback* (`arXiv:2608.19010`):
* Affine polytopic parametrization and hyper-rectangle vertices (`lines 21–31`):
  `polytopeMatrixA`, `polytopeMatrixB`,
  `paramHyperRect`, `hyperRectVertices`, `polytopicSystemSet`.
* Vertex LMI characterization (`lines 45–70`): `vertexLmiBlockMatrix`,
  `loewner_lyapunov_of_vertex_lmi_polytopicSystemSet`,
  `isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi`.
* Polytopic set covering algorithm and finite termination (`lines 79–110`):
  `PolytopeCoverState`, `PolytopeCoverStep`, `PolytopeCoverInvariant.step`,
  `PolytopeCoverInvariant.loewner_cover_of_active_eq_nil`, `exists_polytopeCover_terminates`.

## Formalization Notes

In `design.tex:47`, `\label{prop:lmi_rectangle_our}` writes $\alpha \in [0, 1)$, whereas its proof
(`design.tex:59`) invokes `\label{lem:QS_compact}` (`quadratic_stabilization.tex:90`), which
requires $\alpha \in (0, 1]$ (for $\alpha = 0$ and $n > 0$, $\Sigma_{\mathrm{stab}}(0) = \emptyset$
and $\alpha^2 P - (A + B K)^\top P (A + B K) \ge I$ is infeasible). Here
`isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi` and
`exists_polytopeCover_terminates` are stated on the matching interval $\alpha \in (0, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2608_19010

open scoped Matrix MatrixOrder

/-! ### 1. Affine Polytopic Parametrization and Hyper-Rectangles -/

section PolytopicParametrization

/-- Affine state matrix $\mathcal{A}(\theta) = A_0 + \sum_{i=1}^\ell \theta_i A_i$. -/
def polytopeMatrixA {n ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (θ : Fin ℓ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A₀ + ∑ i : Fin ℓ, θ i • A_dir i

theorem polytopeMatrixA_def {n ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (θ : Fin ℓ → ℝ) :
    polytopeMatrixA A₀ A_dir θ = A₀ + ∑ i : Fin ℓ, θ i • A_dir i := rfl

@[simp, grind =]
theorem polytopeMatrixA_apply {n ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (θ : Fin ℓ → ℝ) :
    polytopeMatrixA A₀ A_dir θ = A₀ + ∑ i : Fin ℓ, θ i • A_dir i := rfl

/-- Affine input matrix $\mathcal{B}(\theta) = B_0 + \sum_{i=1}^\ell \theta_i B_i$. -/
def polytopeMatrixB {n m ℓ : ℕ} (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ : Fin ℓ → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  B₀ + ∑ i : Fin ℓ, θ i • B_dir i

theorem polytopeMatrixB_def {n m ℓ : ℕ} (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ : Fin ℓ → ℝ) :
    polytopeMatrixB B₀ B_dir θ = B₀ + ∑ i : Fin ℓ, θ i • B_dir i := rfl

@[simp, grind =]
theorem polytopeMatrixB_apply {n m ℓ : ℕ} (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ : Fin ℓ → ℝ) :
    polytopeMatrixB B₀ B_dir θ = B₀ + ∑ i : Fin ℓ, θ i • B_dir i := rfl

/-- Affine system pair $(\mathcal{A}(\theta), \mathcal{B}(\theta))$. -/
def polytopicPair {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    (θ : Fin ℓ → ℝ) : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  (polytopeMatrixA A₀ A_dir θ, polytopeMatrixB B₀ B_dir θ)

theorem polytopicPair_def {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ : Fin ℓ → ℝ) :
    polytopicPair A₀ B₀ A_dir B_dir θ =
      (polytopeMatrixA A₀ A_dir θ, polytopeMatrixB B₀ B_dir θ) := rfl

@[simp, grind =]
theorem polytopicPair_apply {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ : Fin ℓ → ℝ) :
    polytopicPair A₀ B₀ A_dir B_dir θ =
      (polytopeMatrixA A₀ A_dir θ, polytopeMatrixB B₀ B_dir θ) := rfl

theorem polytopicPair_affine_comb {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (θ₁ θ₂ : Fin ℓ → ℝ) :
    polytopicPair A₀ B₀ A_dir B_dir (β • θ₁ + (1 - β) • θ₂) =
      (β • (polytopicPair A₀ B₀ A_dir B_dir θ₁).1 +
        (1 - β) • (polytopicPair A₀ B₀ A_dir B_dir θ₂).1,
       β • (polytopicPair A₀ B₀ A_dir B_dir θ₁).2 +
        (1 - β) • (polytopicPair A₀ B₀ A_dir B_dir θ₂).2) := by
  simp only [polytopicPair_apply, polytopeMatrixA_apply, polytopeMatrixB_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, Prod.mk.injEq]
  exact ⟨by module, by module⟩

/-- Parameter hyper-rectangle $\Theta(\theta_{\min}, \theta_{\max}) =
\{\theta \in \mathbb{R}^\ell \mid \theta_{\min} \preceq \theta \preceq \theta_{\max}\}$. -/
def paramHyperRect {ℓ : ℕ} (θ_min θ_max : Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  {θ | ∀ i : Fin ℓ, θ_min i ≤ θ i ∧ θ i ≤ θ_max i}

theorem paramHyperRect_def {ℓ : ℕ} (θ_min θ_max : Fin ℓ → ℝ) :
    paramHyperRect θ_min θ_max = {θ | ∀ i : Fin ℓ, θ_min i ≤ θ i ∧ θ i ≤ θ_max i} := rfl

@[simp, grind =]
theorem mem_paramHyperRect_iff {ℓ : ℕ} {θ_min θ_max θ : Fin ℓ → ℝ} :
    θ ∈ paramHyperRect θ_min θ_max ↔ ∀ i : Fin ℓ, θ_min i ≤ θ i ∧ θ i ≤ θ_max i := Iff.rfl

/-- Vertex set $\mathcal{V}(\theta_{\min}, \theta_{\max}) \subset \mathbb{R}^\ell$ of the
hyper-rectangle $\Theta(\theta_{\min}, \theta_{\max})$. -/
def hyperRectVertices {ℓ : ℕ} (θ_min θ_max : Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  {θ | ∀ i : Fin ℓ, θ i = θ_min i ∨ θ i = θ_max i}

theorem hyperRectVertices_def {ℓ : ℕ} (θ_min θ_max : Fin ℓ → ℝ) :
    hyperRectVertices θ_min θ_max = {θ | ∀ i : Fin ℓ, θ i = θ_min i ∨ θ i = θ_max i} := rfl

@[simp, grind =]
theorem mem_hyperRectVertices_iff {ℓ : ℕ} {θ_min θ_max θ : Fin ℓ → ℝ} :
    θ ∈ hyperRectVertices θ_min θ_max ↔ ∀ i : Fin ℓ, θ i = θ_min i ∨ θ i = θ_max i := Iff.rfl

/-- Polytopic uncertainty set $\Sigma_{\mathrm{pk}} =
\{(\mathcal{A}(\theta), \mathcal{B}(\theta)) \mid \theta_{\min} \preceq \theta \preceq
\theta_{\max}\}$. -/
def polytopicSystemSet {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ_min θ_max : Fin ℓ → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  polytopicPair A₀ B₀ A_dir B_dir '' paramHyperRect θ_min θ_max

theorem polytopicSystemSet_def {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ_min θ_max : Fin ℓ → ℝ) :
    polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max =
      polytopicPair A₀ B₀ A_dir B_dir '' paramHyperRect θ_min θ_max := rfl

@[simp, grind =]
theorem mem_polytopicSystemSet_iff {n m ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
    {B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ} {θ_min θ_max : Fin ℓ → ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    ab ∈ polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max ↔
      ∃ θ ∈ paramHyperRect θ_min θ_max, polytopicPair A₀ B₀ A_dir B_dir θ = ab := Iff.rfl

/-- Every vertex of $\Theta(\theta_{\min}, \theta_{\max})$ lies in $\Theta(\theta_{\min},
\theta_{\max})$ whenever $\theta_{\min} \preceq \theta_{\max}$. -/
theorem hyperRectVertices_subset_paramHyperRect {ℓ : ℕ} {θ_min θ_max : Fin ℓ → ℝ}
    (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i) :
    hyperRectVertices θ_min θ_max ⊆ paramHyperRect θ_min θ_max := by
  intro θ hmem i
  rcases hmem i with h1 | h2
  · exact ⟨h1.ge, h1.le.trans (hθ i)⟩
  · exact ⟨(hθ i).trans h2.ge, h2.le⟩

/-- The parameter hyper-rectangle $\Theta(\theta_{\min}, \theta_{\max})$ is nonempty whenever
$\theta_{\min} \preceq \theta_{\max}$. -/
theorem paramHyperRect_nonempty {ℓ : ℕ} {θ_min θ_max : Fin ℓ → ℝ}
    (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i) :
    (paramHyperRect θ_min θ_max).Nonempty :=
  ⟨θ_min, fun i ↦ ⟨le_rfl, hθ i⟩⟩

/-- The parameter hyper-rectangle $\Theta(\theta_{\min}, \theta_{\max})$ is compact. -/
theorem isCompact_paramHyperRect {ℓ : ℕ} (θ_min θ_max : Fin ℓ → ℝ) :
    IsCompact (paramHyperRect θ_min θ_max) := by
  have heq : paramHyperRect θ_min θ_max =
      Set.univ.pi fun i : Fin ℓ ↦ Set.Icc (θ_min i) (θ_max i) := by
    ext θ
    simp only [mem_paramHyperRect_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The affine parametrization $\theta \mapsto (\mathcal{A}(\theta), \mathcal{B}(\theta))$ is
continuous. -/
theorem continuous_polytopicPair {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) :
    Continuous (polytopicPair A₀ B₀ A_dir B_dir) := by
  unfold polytopicPair polytopeMatrixA polytopeMatrixB
  fun_prop

/-- Every polytopic system set $\Sigma_{\mathrm{pk}}$ is compact. -/
theorem isCompact_polytopicSystemSet {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) (θ_min θ_max : Fin ℓ → ℝ) :
    IsCompact (polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max) :=
  (isCompact_paramHyperRect θ_min θ_max).image
    (continuous_polytopicPair A₀ B₀ A_dir B_dir)

/-- Any predicate on $\mathbb{R}^\ell$ closed under two-point convex combinations extends from the
hyper-rectangle vertices $\mathcal{V}(\theta_{\min}, \theta_{\max})$ to the entire hyper-rectangle
$\Theta(\theta_{\min}, \theta_{\max})$ via coordinatewise interpolation. -/
theorem forall_mem_paramHyperRect_of_convex_of_forall_mem_vertices {ℓ : ℕ}
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i)
    {P : (Fin ℓ → ℝ) → Prop}
    (hconv : ∀ (β : ℝ) (θ₁ θ₂ : Fin ℓ → ℝ), 0 ≤ β → β ≤ 1 →
      P θ₁ → P θ₂ → P (β • θ₁ + (1 - β) • θ₂))
    (hvert : ∀ θ ∈ hyperRectVertices θ_min θ_max, P θ) :
    ∀ θ ∈ paramHyperRect θ_min θ_max, P θ := by
  have hind : ∀ (k : ℕ) (hk : k ≤ ℓ) (θ : Fin ℓ → ℝ),
      (∀ i : Fin ℓ, i.1 < k → θ_min i ≤ θ i ∧ θ i ≤ θ_max i) →
      (∀ i : Fin ℓ, k ≤ i.1 → θ i = θ_min i ∨ θ i = θ_max i) → P θ := by
    intro k
    induction k with
    | zero =>
      intro _ θ _ htail
      exact hvert θ fun i ↦ htail i (Nat.zero_le _)
    | succ k ih =>
      intro hk θ hhead htail
      let idx : Fin ℓ := ⟨k, hk⟩
      have hidx_bounds := hhead idx (Nat.lt_succ_self k)
      rcases eq_or_lt_of_le (hθ idx) with heq_edge | hlt_edge
      · refine ih (Nat.le_of_succ_le hk) θ
          (fun i hi ↦ hhead i (Nat.lt_succ_of_lt hi))
          (fun i hi ↦ ?_)
        rcases eq_or_lt_of_le hi with rfl | hgt
        · exact Or.inl (le_antisymm (hidx_bounds.2.trans heq_edge.ge) hidx_bounds.1)
        · exact htail i hgt
      · let denom : ℝ := θ_max idx - θ_min idx
        have hdenom_pos : 0 < denom := sub_pos.mpr hlt_edge
        let β : ℝ := (θ_max idx - θ idx) / denom
        have hβ_nonneg : 0 ≤ β := div_nonneg (sub_nonneg.mpr hidx_bounds.2) hdenom_pos.le
        have hβ_le_one : β ≤ 1 := by
          rw [div_le_one hdenom_pos]
          linarith [hidx_bounds.1]
        let θ₁ : Fin ℓ → ℝ := Function.update θ idx (θ_min idx)
        let θ₂ : Fin ℓ → ℝ := Function.update θ idx (θ_max idx)
        have hP₁ : P θ₁ := by
          refine ih (Nat.le_of_succ_le hk) θ₁
            (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · have hne : i ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
            simpa [θ₁, hne] using hhead i (Nat.lt_succ_of_lt hi)
          · rcases eq_or_lt_of_le hi with rfl | hgt
            · exact Or.inl (by simp [θ₁, idx])
            · have hne : i ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl _ hgt
              simpa [θ₁, hne] using htail i hgt
        have hP₂ : P θ₂ := by
          refine ih (Nat.le_of_succ_le hk) θ₂
            (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · have hne : i ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
            simpa [θ₂, hne] using hhead i (Nat.lt_succ_of_lt hi)
          · rcases eq_or_lt_of_le hi with rfl | hgt
            · exact Or.inr (by simp [θ₂, idx])
            · have hne : i ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl _ hgt
              simpa [θ₂, hne] using htail i hgt
        have hcomb : β • θ₁ + (1 - β) • θ₂ = θ := by
          ext i
          by_cases hi : i = idx
          · subst hi
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ₁, θ₂, Function.update_self,
              β, denom]
            field_simp [hdenom_pos.ne']
            ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ₁, θ₂,
              Function.update_of_ne hi]
            ring
        rw [← hcomb]
        exact hconv β θ₁ θ₂ hβ_nonneg hβ_le_one hP₁ hP₂
  intro θ hmem
  exact hind ℓ le_rfl θ (fun i _ ↦ hmem i) (fun i hi ↦ absurd i.2 (not_lt.mpr hi))

end PolytopicParametrization

/-! ### 2. Vertex Linear Matrix Inequality Characterization -/

section VertexLMI

/-- The $3 \times 3$ block symmetric matrix
$$\begin{bmatrix}
\alpha^2 Q & (A Q + B L)^\top & Q \\
A Q + B L & Q & 0 \\
Q & 0 & I
\end{bmatrix}$$
appearing in the vertex LMI characterization of $\alpha$-quadratic stabilizability. -/
def vertexLmiBlockMatrix {n m : ℕ} (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks ((α ^ 2) • Q) (A * Q + B * L)ᵀ (A * Q + B * L) Q)
    (Matrix.fromRows Q 0)
    (Matrix.fromCols Q 0)
    1

theorem vertexLmiBlockMatrix_def {n m : ℕ} (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) :
    vertexLmiBlockMatrix α A B Q L =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((α ^ 2) • Q) (A * Q + B * L)ᵀ (A * Q + B * L) Q)
        (Matrix.fromRows Q 0)
        (Matrix.fromCols Q 0)
        1 := rfl

/-- When $Q$ is symmetric ($Q^\top = Q$), `vertexLmiBlockMatrix α A B Q L` is Hermitian. -/
theorem vertexLmiBlockMatrix_isHermitian {n m : ℕ} (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (L : Matrix (Fin m) (Fin n) ℝ) :
    (vertexLmiBlockMatrix α A B Q L).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, vertexLmiBlockMatrix]
  have h1 : (Matrix.fromCols Q (0 : Matrix (Fin n) (Fin n) ℝ))ᵀ = Matrix.fromRows Q 0 := by
    ext (i | i) j <;> simp [hQ.apply]
  have h2 : (Matrix.fromRows Q (0 : Matrix (Fin n) (Fin n) ℝ))ᵀ = Matrix.fromCols Q 0 := by
    ext i (j | j) <;> simp [hQ.apply]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_one, hQ.eq, h1, h2]

/-- `vertexLmiBlockMatrix α A B Q L` is affine in the system pair $(A, B)$: convex combinations
of $(A_1, B_1)$ and $(A_2, B_2)$ map to convex combinations of the LMI matrices. -/
theorem vertexLmiBlockMatrix_convex_comb {n m : ℕ} (α β : ℝ)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (B₁ B₂ : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) :
    vertexLmiBlockMatrix α (β • A₁ + (1 - β) • A₂) (β • B₁ + (1 - β) • B₂) Q L =
      β • vertexLmiBlockMatrix α A₁ B₁ Q L +
        (1 - β) • vertexLmiBlockMatrix α A₂ B₂ Q L := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [vertexLmiBlockMatrix, Matrix.fromBlocks, Matrix.fromRows, Matrix.fromCols,
      Matrix.add_mul, Matrix.smul_mul] <;> ring

private lemma sumElim_dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (x u : α → ℝ) (y v : β → ℝ) :
    Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma vertexLmiBlockMatrix_quadForm {n m : ℕ} (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (L : Matrix (Fin m) (Fin n) ℝ)
    (x y z : Fin n → ℝ) :
    let W := A * Q + B * L
    let w : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ := Sum.elim (Sum.elim x y) z
    let y' := y + Q⁻¹ *ᵥ (W *ᵥ x)
    let z' := z + Q *ᵥ x
    star w ⬝ᵥ (vertexLmiBlockMatrix α A B Q L *ᵥ w) =
      y' ⬝ᵥ (Q *ᵥ y') + z' ⬝ᵥ z' +
        x ⬝ᵥ (((α ^ 2) • Q - Wᵀ * Q⁻¹ * W - Q * Q) *ᵥ x) := by
  intro W w y' z'
  have hQ_symm : Qᵀ = Q := hQ.isHermitian.eq
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ_symm]
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  have h_lhs :
      star w ⬝ᵥ (vertexLmiBlockMatrix α A B Q L *ᵥ w) =
        x ⬝ᵥ (((α ^ 2) • Q) *ᵥ x) + 2 * (x ⬝ᵥ (Wᵀ *ᵥ y)) + 2 * (x ⬝ᵥ (Q *ᵥ z)) +
          y ⬝ᵥ (Q *ᵥ y) + z ⬝ᵥ z := by
    simp only [star_trivial, w, vertexLmiBlockMatrix, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, sumElim_dotProduct_sumElim,
      dotProduct_add, dotProduct_zero]
    have hxy : y ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ (Wᵀ *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec y W x, ← Matrix.mulVec_transpose W y, dotProduct_comm]
    have hxz : z ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec z Q x, ← Matrix.mulVec_transpose Q z, hQ_symm, dotProduct_comm]
    dsimp only [W] at hxy
    linarith
  have hy'_expand :
      y' ⬝ᵥ (Q *ᵥ y') =
        y ⬝ᵥ (Q *ᵥ y) + 2 * (x ⬝ᵥ (Wᵀ *ᵥ y)) + x ⬝ᵥ ((Wᵀ * Q⁻¹ * W) *ᵥ x) := by
    dsimp only [y']
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : y ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (W *ᵥ x))) = x ⬝ᵥ (Wᵀ *ᵥ y) := by
      rw [Matrix.mulVec_mulVec (W *ᵥ x) Q Q⁻¹, hQ_mul_inv, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec y W x, ← Matrix.mulVec_transpose W y, dotProduct_comm]
    have h2 : (Q⁻¹ *ᵥ (W *ᵥ x)) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ (Wᵀ *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose Q, hQ_symm, dotProduct_comm, h1]
    have h3 : (Q⁻¹ *ᵥ (W *ᵥ x)) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (W *ᵥ x))) =
        x ⬝ᵥ ((Wᵀ * Q⁻¹ * W) *ᵥ x) := by
      calc (Q⁻¹ *ᵥ (W *ᵥ x)) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (W *ᵥ x)))
          = (Q⁻¹ *ᵥ (W *ᵥ x)) ⬝ᵥ (W *ᵥ x) := by
              rw [Matrix.mulVec_mulVec (W *ᵥ x) Q Q⁻¹, hQ_mul_inv, Matrix.one_mulVec]
        _ = ((Q⁻¹ *ᵥ (W *ᵥ x)) ᵥ* W) ⬝ᵥ x := Matrix.dotProduct_mulVec _ W x
        _ = (Wᵀ *ᵥ (Q⁻¹ *ᵥ (W *ᵥ x))) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose W _]
        _ = x ⬝ᵥ (Wᵀ *ᵥ (Q⁻¹ *ᵥ (W *ᵥ x))) := dotProduct_comm _ _
        _ = x ⬝ᵥ ((Wᵀ * Q⁻¹ * W) *ᵥ x) := by
              rw [Matrix.mulVec_mulVec x Q⁻¹ W, Matrix.mulVec_mulVec x Wᵀ (Q⁻¹ * W),
                Matrix.mul_assoc]
    linarith
  have hz'_expand :
      z' ⬝ᵥ z' = z ⬝ᵥ z + 2 * (x ⬝ᵥ (Q *ᵥ z)) + x ⬝ᵥ ((Q * Q) *ᵥ x) := by
    dsimp only [z']
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : z ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec z Q x, ← Matrix.mulVec_transpose Q z, hQ_symm, dotProduct_comm]
    have h2 : (Q *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Q *ᵥ z) := by
      rw [dotProduct_comm, h1]
    have h3 : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ ((Q * Q) *ᵥ x) := by
      calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
          = ((Q *ᵥ x) ᵥ* Q) ⬝ᵥ x := Matrix.dotProduct_mulVec (Q *ᵥ x) Q x
        _ = (Qᵀ *ᵥ (Q *ᵥ x)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose Q (Q *ᵥ x)]
        _ = x ⬝ᵥ (Q *ᵥ (Q *ᵥ x)) := by rw [hQ_symm, dotProduct_comm]
        _ = x ⬝ᵥ ((Q * Q) *ᵥ x) := by rw [Matrix.mulVec_mulVec x Q Q]
    linarith
  have hx_expand :
      x ⬝ᵥ (((α ^ 2) • Q - Wᵀ * Q⁻¹ * W - Q * Q) *ᵥ x) =
        x ⬝ᵥ (((α ^ 2) • Q) *ᵥ x) - x ⬝ᵥ ((Wᵀ * Q⁻¹ * W) *ᵥ x) - x ⬝ᵥ ((Q * Q) *ᵥ x) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-- **Schur-complement equivalence for the vertex LMI**: for $Q > 0$, the $3 \times 3$ block LMI
`vertexLmiBlockMatrix α A B Q L ≥ 0` holds if and only if
$\alpha^2 Q - (A Q + B L)^\top Q^{-1} (A Q + B L) \ge Q^2$ in the Loewner order. -/
theorem vertexLmiBlockMatrix_posSemidef_iff {n m : ℕ} (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (L : Matrix (Fin m) (Fin n) ℝ) :
    (vertexLmiBlockMatrix α A B Q L).PosSemidef ↔
      Q * Q ≤ (α ^ 2) • Q - (A * Q + B * L)ᵀ * Q⁻¹ * (A * Q + B * L) := by
  let W := A * Q + B * L
  have hQ_herm : Q.IsHermitian := hQ.isHermitian
  have hQinv_herm : Q⁻¹.IsHermitian := (Matrix.posDef_inv_iff.mpr hQ).isHermitian
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQinv_herm.eq
  have hRhs_herm : ((α ^ 2) • Q - Wᵀ * Q⁻¹ * W - Q * Q).IsHermitian := by
    refine ((IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (sq_nonneg α)) hQ_herm).sub ?_).sub ?_
    · change (Wᵀ * Q⁻¹ * W)ᴴ = Wᵀ * Q⁻¹ * W
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hQinv_symm, Matrix.mul_assoc]
    · change (Q * Q)ᴴ = Q * Q
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hQ_herm.eq]
  rw [Matrix.le_iff]
  refine ⟨fun hpsd ↦ ?_, fun hle ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hRhs_herm fun x ↦ ?_
    let y : Fin n → ℝ := -(Q⁻¹ *ᵥ (W *ᵥ x))
    let z : Fin n → ℝ := -(Q *ᵥ x)
    let w : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ := Sum.elim (Sum.elim x y) z
    have hquad := vertexLmiBlockMatrix_quadForm α A B hQ L x y z
    have hy' : y + Q⁻¹ *ᵥ (W *ᵥ x) = 0 := neg_add_cancel _
    have hz' : z + Q *ᵥ x = 0 := neg_add_cancel _
    have hnonneg : 0 ≤ star w ⬝ᵥ (vertexLmiBlockMatrix α A B Q L *ᵥ w) :=
      hpsd.dotProduct_mulVec_nonneg w
    rw [hquad, hy', hz', Matrix.mulVec_zero, dotProduct_zero, zero_add, zero_add] at hnonneg
    simpa [star_trivial, W] using hnonneg
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (vertexLmiBlockMatrix_isHermitian α A B hQ_herm L) fun w ↦ ?_
    let x : Fin n → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
    let y : Fin n → ℝ := fun i ↦ w (Sum.inl (Sum.inr i))
    let z : Fin n → ℝ := fun i ↦ w (Sum.inr i)
    have hw : w = Sum.elim (Sum.elim x y) z := by ext ((i | i) | i) <;> rfl
    rw [hw]
    have hquad := vertexLmiBlockMatrix_quadForm α A B hQ L x y z
    have h1 : 0 ≤ (y + Q⁻¹ *ᵥ (W *ᵥ x)) ⬝ᵥ (Q *ᵥ (y + Q⁻¹ *ᵥ (W *ᵥ x))) := by
      simpa [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (y + Q⁻¹ *ᵥ (W *ᵥ x))
    have h2 : 0 ≤ (z + Q *ᵥ x) ⬝ᵥ (z + Q *ᵥ x) := dotProduct_self_star_nonneg _
    have h3 : 0 ≤ x ⬝ᵥ (((α ^ 2) • Q - Wᵀ * Q⁻¹ * W - Q * Q) *ᵥ x) := by
      simpa [star_trivial, W] using hle.dotProduct_mulVec_nonneg x
    rw [hquad]
    linarith

private lemma loewner_lyapunov_iff_vertexLmi {n m : ℕ} {α : ℝ} (_hα : α ∈ Set.Ioc 0 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (L : Matrix (Fin m) (Fin n) ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        (α ^ 2) • Q⁻¹ - (A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹)) ↔
      (vertexLmiBlockMatrix α A B Q L).PosSemidef := by
  rw [vertexLmiBlockMatrix_posSemidef_iff α A B hQ L]
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQinv_pos : Q⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hQ
  have hQ_symm : Qᵀ = Q := hQ.isHermitian.eq
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := hQinv_pos.isHermitian.eq
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  have hW_eq : (A + B * (L * Q⁻¹)) * Q = A * Q + B * L := by
    calc (A + B * (L * Q⁻¹)) * Q = A * Q + B * (L * (Q⁻¹ * Q)) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = A * Q + B * L := by rw [hQinv_mul, Matrix.mul_one]
  let LHS₁ := (α ^ 2) • Q⁻¹ - (A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹)) - 1
  let LHS₂ := (α ^ 2) • Q - (A * Q + B * L)ᵀ * Q⁻¹ * (A * Q + B * L) - Q * Q
  have h_conj₁ : Qᵀ * LHS₁ * Q = LHS₂ := by
    dsimp only [LHS₁, LHS₂]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, hQ_symm]
    have ht1 : Q * ((α ^ 2) • Q⁻¹) * Q = (α ^ 2) • Q := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hQ_mul_inv, Matrix.one_mul]
    have ht2 : Q * ((A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹))) * Q =
        (A * Q + B * L)ᵀ * Q⁻¹ * (A * Q + B * L) := by
      have htr : ((A + B * (L * Q⁻¹)) * Q)ᵀ = Q * (A + B * (L * Q⁻¹))ᵀ := by
        rw [Matrix.transpose_mul, hQ_symm]
      calc Q * ((A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹))) * Q
          = (Q * (A + B * (L * Q⁻¹))ᵀ) * Q⁻¹ * ((A + B * (L * Q⁻¹)) * Q) := by
              simp only [Matrix.mul_assoc]
        _ = ((A + B * (L * Q⁻¹)) * Q)ᵀ * Q⁻¹ * ((A + B * (L * Q⁻¹)) * Q) := by rw [← htr]
        _ = (A * Q + B * L)ᵀ * Q⁻¹ * (A * Q + B * L) := by rw [hW_eq]
    have ht3 : Q * 1 * Q = Q * Q := by rw [Matrix.mul_one]
    rw [ht1, ht2, ht3]
  have h_conj₂ : (Q⁻¹)ᵀ * LHS₂ * Q⁻¹ = LHS₁ := by
    rw [← h_conj₁, hQinv_symm, hQ_symm]
    calc Q⁻¹ * (Q * LHS₁ * Q) * Q⁻¹ = (Q⁻¹ * Q) * LHS₁ * (Q * Q⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = LHS₁ := by rw [hQinv_mul, hQ_mul_inv, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.le_iff, Matrix.le_iff]
  change LHS₁.PosSemidef ↔ LHS₂.PosSemidef
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [← h_conj₁]
    exact h1.conjTranspose_mul_mul_same Q
  · rw [← h_conj₂]
    exact h2.conjTranspose_mul_mul_same Q⁻¹

private lemma one_le_inv_of_posDef_of_vertexLmi {n m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {L : Matrix (Fin m) (Fin n) ℝ}
    (hlmi : (vertexLmiBlockMatrix α A B Q L).PosSemidef) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q⁻¹ := by
  have hlyap := (loewner_lyapunov_iff_vertexLmi hα A B hQ L).mpr hlmi
  have hQinv_pos : Q⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hQ
  let K := L * Q⁻¹
  have h1_le_sq : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (α ^ 2) • Q⁻¹ := by
    refine hlyap.trans ?_
    rw [Matrix.le_iff, sub_sub_cancel]
    have hconj :
        (A + B * K)ᵀ * Q⁻¹ * (A + B * K) = (A + B * K)ᴴ * Q⁻¹ * (A + B * K) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hconj]
    exact hQinv_pos.posSemidef.conjTranspose_mul_mul_same (A + B * K)
  have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
  have hsq_le : (α ^ 2) • Q⁻¹ ≤ Q⁻¹ := by
    rw [Matrix.le_iff]
    have heq : Q⁻¹ - (α ^ 2) • Q⁻¹ = (1 - α ^ 2) • Q⁻¹ := by
      rw [sub_smul, one_smul]
    rw [heq]
    exact hQinv_pos.posSemidef.smul (sub_nonneg.mpr hα_sq_le)
  exact h1_le_sq.trans hsq_le

/-- **Explicit certificate reconstruction from a feasible vertex LMI** (second statement of
Proposition `\label{prop:lmi_rectangle_our}`): for $\alpha \in (0, 1]$ and $\theta_{\min} \preceq
\theta_{\max}$, any $Q > 0$ and $L \in \mathbb{R}^{m \times n}$ satisfying the vertex LMI
`vertexLmiBlockMatrix α (A(θ)) (B(θ)) Q L ≥ 0` at every vertex
$\theta \in \mathcal{V}(\theta_{\min}, \theta_{\max})$ yield $P = Q^{-1} \ge I$ and
$K = L Q^{-1}$ certifying $\alpha^2 P - (A + B K)^\top P (A + B K) \ge I$ for every
$(A, B) \in \Sigma_{\mathrm{pk}}$. -/
theorem loewner_lyapunov_of_vertex_lmi_polytopicSystemSet {n m ℓ : ℕ}
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i)
    {Q : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (hQ_pos : Q.PosDef)
    (hvert : ∀ θ ∈ hyperRectVertices θ_min θ_max,
      (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
        (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q⁻¹ ∧
      ∀ ab ∈ polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max,
        (1 : Matrix (Fin n) (Fin n) ℝ) ≤
          (α ^ 2) • Q⁻¹ -
            (ab.1 + ab.2 * (L * Q⁻¹))ᵀ * Q⁻¹ * (ab.1 + ab.2 * (L * Q⁻¹)) := by
  have hall : ∀ θ ∈ paramHyperRect θ_min θ_max,
      (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
        (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef := by
    refine forall_mem_paramHyperRect_of_convex_of_forall_mem_vertices hθ
      (fun β θ₁ θ₂ hβ₀ hβ₁ h1 h2 ↦ ?_) hvert
    have hcomb := polytopicPair_affine_comb A₀ B₀ A_dir B_dir β θ₁ θ₂
    have hA : polytopeMatrixA A₀ A_dir (β • θ₁ + (1 - β) • θ₂) =
        β • polytopeMatrixA A₀ A_dir θ₁ + (1 - β) • polytopeMatrixA A₀ A_dir θ₂ :=
      congrArg Prod.fst hcomb
    have hB : polytopeMatrixB B₀ B_dir (β • θ₁ + (1 - β) • θ₂) =
        β • polytopeMatrixB B₀ B_dir θ₁ + (1 - β) • polytopeMatrixB B₀ B_dir θ₂ :=
      congrArg Prod.snd hcomb
    rw [hA, hB, vertexLmiBlockMatrix_convex_comb]
    exact (h1.smul hβ₀).add (h2.smul (sub_nonneg.mpr hβ₁))
  obtain ⟨θ₀, hθ₀⟩ := paramHyperRect_nonempty hθ
  refine ⟨one_le_inv_of_posDef_of_vertexLmi hα hQ_pos (hall θ₀ hθ₀), ?_⟩
  rintro _ ⟨θ, hθ_mem, rfl⟩
  exact (loewner_lyapunov_iff_vertexLmi hα (polytopeMatrixA A₀ A_dir θ)
    (polytopeMatrixB B₀ B_dir θ) hQ_pos L).mpr (hall θ hθ_mem)

/-- **Vertex LMI characterization of $\alpha$-quadratic stabilizability**: for $\alpha \in (0, 1]$
and a polytopic uncertainty set $\Sigma_{\mathrm{pk}} = \{(\mathcal{A}(\theta),
\mathcal{B}(\theta)) \mid \theta_{\min} \preceq \theta \preceq \theta_{\max}\}$ with
$\theta_{\min} \preceq \theta_{\max}$, $\Sigma_{\mathrm{pk}}$ is $\alpha$-quadratically
stabilizable if and only if there exist $Q > 0$ and $L \in \mathbb{R}^{m \times n}$ satisfying
the vertex LMI `vertexLmiBlockMatrix α (A(θ)) (B(θ)) Q L ≥ 0` at every vertex
$\theta \in \mathcal{V}(\theta_{\min}, \theta_{\max})$. See also
`loewner_lyapunov_of_vertex_lmi_polytopicSystemSet` for the explicit reconstruction
$P = Q^{-1} \ge I$ and $K = L Q^{-1}$. -/
theorem isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi {n m ℓ : ℕ}
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i) :
    IsAlphaQuadraticallyStabilizable α
        (polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max) ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
        Q.PosDef ∧
          ∀ θ ∈ hyperRectVertices θ_min θ_max,
            (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
              (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef := by
  have hcomp := isCompact_polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max
  rw [isAlphaQuadraticallyStabilizable_iff_exists_ge_one hα hcomp]
  refine ⟨fun ⟨P, K, hP_ge, hLyap⟩ ↦ ?_, fun ⟨Q, L, hQ_pos, hvert⟩ ↦ ?_⟩
  · have hP_pos : P.PosDef := by
      have hP_eq : P = 1 + (P - 1) := (add_sub_cancel 1 P).symm
      rw [hP_eq]
      exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hP_ge)
    let Q := P⁻¹
    let L := K * Q
    have hQ_pos : Q.PosDef := Matrix.posDef_inv_iff.mpr hP_pos
    have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pos.isUnit
    have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_pos.isUnit
    have hQ_inv : Q⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hP_unit
    have hLQinv : L * Q⁻¹ = K := by
      dsimp only [L]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ_unit, Matrix.mul_one]
    refine ⟨Q, L, hQ_pos, fun θ hθ_vert ↦ ?_⟩
    have hθ_mem := hyperRectVertices_subset_paramHyperRect hθ hθ_vert
    rw [← loewner_lyapunov_iff_vertexLmi hα (polytopeMatrixA A₀ A_dir θ)
      (polytopeMatrixB B₀ B_dir θ) hQ_pos L, hLQinv, hQ_inv]
    exact hLyap (polytopicPair A₀ B₀ A_dir B_dir θ) ⟨θ, hθ_mem, rfl⟩
  · exact ⟨Q⁻¹, L * Q⁻¹,
      loewner_lyapunov_of_vertex_lmi_polytopicSystemSet hα A₀ B₀ A_dir B_dir hθ hQ_pos hvert⟩

end VertexLMI

/-! ### 3. Polytopic Set Covering Algorithm (Algorithm 1) -/

section PolytopicCoverAlgorithm

open scoped Matrix.Norms.L2Operator

/-- Coordinate index maximizing the hyper-rectangle edge width
$\theta_{\max,\kappa} - \theta_{\min,\kappa}$ (for $\ell > 0$). -/
noncomputable def longestEdgeIndex {ℓ : ℕ} (hℓ : 0 < ℓ) (θ_min θ_max : Fin ℓ → ℝ) : Fin ℓ :=
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  (Finset.exists_max_image Finset.univ (fun κ : Fin ℓ ↦ θ_max κ - θ_min κ)
    Finset.univ_nonempty).choose

theorem le_longestEdgeIndex_width {ℓ : ℕ} (hℓ : 0 < ℓ) (θ_min θ_max : Fin ℓ → ℝ)
    (κ : Fin ℓ) :
    θ_max κ - θ_min κ ≤
      θ_max (longestEdgeIndex hℓ θ_min θ_max) - θ_min (longestEdgeIndex hℓ θ_min θ_max) := by
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  exact (Finset.exists_max_image Finset.univ (fun j : Fin ℓ ↦ θ_max j - θ_min j)
    Finset.univ_nonempty).choose_spec.2 κ (Finset.mem_univ κ)

/-- Left child hyper-rectangle obtained by bisecting $[\theta_{\min}, \theta_{\max}]$ at the
midpoint along `longestEdgeIndex`. -/
noncomputable def bisectHyperRectLeft {ℓ : ℕ} (hℓ : 0 < ℓ) (θ_min θ_max : Fin ℓ → ℝ) :
    (Fin ℓ → ℝ) × (Fin ℓ → ℝ) :=
  let k := longestEdgeIndex hℓ θ_min θ_max
  (θ_min, Function.update θ_max k ((θ_min k + θ_max k) / 2))

/-- Right child hyper-rectangle obtained by bisecting $[\theta_{\min}, \theta_{\max}]$ at the
midpoint along `longestEdgeIndex`. -/
noncomputable def bisectHyperRectRight {ℓ : ℕ} (hℓ : 0 < ℓ) (θ_min θ_max : Fin ℓ → ℝ) :
    (Fin ℓ → ℝ) × (Fin ℓ → ℝ) :=
  let k := longestEdgeIndex hℓ θ_min θ_max
  (Function.update θ_min k ((θ_min k + θ_max k) / 2), θ_max)

private lemma bisectHyperRect_valid {ℓ : ℕ} (hℓ : 0 < ℓ) {θ_min θ_max : Fin ℓ → ℝ}
    (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i) :
    (∀ i : Fin ℓ, (bisectHyperRectLeft hℓ θ_min θ_max).1 i ≤
      (bisectHyperRectLeft hℓ θ_min θ_max).2 i) ∧
    (∀ i : Fin ℓ, (bisectHyperRectRight hℓ θ_min θ_max).1 i ≤
      (bisectHyperRectRight hℓ θ_min θ_max).2 i) := by
  let k := longestEdgeIndex hℓ θ_min θ_max
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [bisectHyperRectLeft, k]
    by_cases hi : i = longestEdgeIndex hℓ θ_min θ_max
    · rw [hi]; simp only [Function.update_self]; linarith [hθ (longestEdgeIndex hℓ θ_min θ_max)]
    · simp only [Function.update_of_ne hi]; exact hθ i
  · dsimp only [bisectHyperRectRight, k]
    by_cases hi : i = longestEdgeIndex hℓ θ_min θ_max
    · rw [hi]; simp only [Function.update_self]; linarith [hθ (longestEdgeIndex hℓ θ_min θ_max)]
    · simp only [Function.update_of_ne hi]; exact hθ i

private lemma paramHyperRect_bisect_union {ℓ : ℕ} (hℓ : 0 < ℓ) {θ_min θ_max : Fin ℓ → ℝ} :
    paramHyperRect (bisectHyperRectLeft hℓ θ_min θ_max).1
        (bisectHyperRectLeft hℓ θ_min θ_max).2 ∪
      paramHyperRect (bisectHyperRectRight hℓ θ_min θ_max).1
        (bisectHyperRectRight hℓ θ_min θ_max).2 =
      paramHyperRect θ_min θ_max := by
  ext θ
  simp only [Set.mem_union, mem_paramHyperRect_iff, bisectHyperRectLeft, bisectHyperRectRight]
  set k := longestEdgeIndex hℓ θ_min θ_max
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro (hl | hr) i
    · by_cases hi : i = k
      · rw [hi]
        have h1 := hl k
        simp only [Function.update_self] at h1
        exact ⟨h1.1, by linarith⟩
      · have h1 := hl i
        simp only [Function.update_of_ne hi] at h1
        exact h1
    · by_cases hi : i = k
      · rw [hi]
        have h2 := hr k
        simp only [Function.update_self] at h2
        exact ⟨by linarith, h2.2⟩
      · have h2 := hr i
        simp only [Function.update_of_ne hi] at h2
        exact h2
  · by_cases hmid : θ k ≤ (θ_min k + θ_max k) / 2
    · left
      intro i
      by_cases hi : i = k
      · rw [hi]; simp only [Function.update_self]; exact ⟨(hall k).1, hmid⟩
      · simp only [Function.update_of_ne hi]; exact hall i
    · right
      intro i
      by_cases hi : i = k
      · rw [hi]; simp only [Function.update_self]; exact ⟨le_of_not_ge hmid, (hall k).2⟩
      · simp only [Function.update_of_ne hi]; exact hall i

/-- State of Algorithm 1 (`Polytopic set covering`): active sub-hyper-rectangles remaining to be
processed and solved sub-hyper-rectangles paired with Loewner-normalized certificates
$(P_i, K_i)$. -/
structure PolytopeCoverState (n m ℓ : ℕ) where
  /-- Queue of active parameter hyper-rectangles $[a, b]$. -/
  active : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))
  /-- Completed parameter hyper-rectangles equipped with $(P_i, K_i)$. -/
  solved : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) ×
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)

/-- Initial state of Algorithm 1 starting from the single hyper-rectangle
$[\theta_{\min}, \theta_{\max}]$. -/
def PolytopeCoverState.init {n m ℓ : ℕ} (θ_min θ_max : Fin ℓ → ℝ) : PolytopeCoverState n m ℓ where
  active := [(θ_min, θ_max)]
  solved := []

/-- Correctness invariant maintained across every step of Algorithm 1:
1. every active and solved hyper-rectangle is valid ($a \preceq b$);
2. the union of all active and solved hyper-rectangles equals
   $\Theta(\theta_{\min}, \theta_{\max})$;
3. every solved hyper-rectangle $(a, b, P_i, K_i)$ satisfies $P_i \ge I$ and
   $\alpha^2 P_i - (\mathcal{A}(\theta) + \mathcal{B}(\theta) K_i)^\top P_i
   (\mathcal{A}(\theta) + \mathcal{B}(\theta) K_i) \ge I$ for all $\theta \in \Theta(a, b)$. -/
structure PolytopeCoverInvariant {n m ℓ : ℕ} (α : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    (θ_min θ_max : Fin ℓ → ℝ) (st : PolytopeCoverState n m ℓ) : Prop where
  /-- Every active box is valid. -/
  active_valid : ∀ box ∈ st.active, ∀ i : Fin ℓ, box.1 i ≤ box.2 i
  /-- Every solved box is valid. -/
  solved_valid : ∀ entry ∈ st.solved, ∀ i : Fin ℓ, entry.1 i ≤ entry.2.1 i
  /-- Exact partition/cover of the initial parameter hyper-rectangle. -/
  union_eq :
    (⋃ box ∈ st.active, paramHyperRect box.1 box.2) ∪
      (⋃ entry ∈ st.solved, paramHyperRect entry.1 entry.2.1) =
    paramHyperRect θ_min θ_max
  /-- Loewner-normalized Stein–Lyapunov certificates on all solved boxes. -/
  solved_cert : ∀ entry ∈ st.solved,
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ entry.2.2.1 ∧
      ∀ θ ∈ paramHyperRect entry.1 entry.2.1,
        (1 : Matrix (Fin n) (Fin n) ℝ) ≤
          (α ^ 2) • entry.2.2.1 -
            (polytopeMatrixA A₀ A_dir θ + polytopeMatrixB B₀ B_dir θ * entry.2.2.2)ᵀ *
              entry.2.2.1 *
              (polytopeMatrixA A₀ A_dir θ + polytopeMatrixB B₀ B_dir θ * entry.2.2.2)

/-- Single-box transition relation of Algorithm 1: pop an active box $(a, b)$ and either certify it
via a feasible vertex LMI solution $(Q, L)$ (setting $P = Q^{-1}$ and $K = L Q^{-1}$) or, when the
vertex LMI on $(a, b)$ is infeasible (`Else` branch) and $\ell > 0$, bisect it along a longest
coordinate edge. -/
inductive PolytopeCoverStep {n m ℓ : ℕ} (α : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ) :
    PolytopeCoverState n m ℓ → PolytopeCoverState n m ℓ → Prop
  | accept (a b : Fin ℓ → ℝ) (rest : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)))
      (solved : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ))
      (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ)
      (hQ : Q.PosDef)
      (hlmi : ∀ θ ∈ hyperRectVertices a b,
        (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
          (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef) :
      PolytopeCoverStep α A₀ B₀ A_dir B_dir
        ⟨(a, b) :: rest, solved⟩ ⟨rest, (a, b, Q⁻¹, L * Q⁻¹) :: solved⟩
  | bisect (hℓ : 0 < ℓ) (a b : Fin ℓ → ℝ) (rest : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)))
      (solved : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ))
      (hnfeas : ¬ ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
        Q.PosDef ∧ ∀ θ ∈ hyperRectVertices a b,
          (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
            (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef) :
      PolytopeCoverStep α A₀ B₀ A_dir B_dir
        ⟨(a, b) :: rest, solved⟩
        ⟨bisectHyperRectLeft hℓ a b :: bisectHyperRectRight hℓ a b :: rest, solved⟩

/-- The initial state `PolytopeCoverState.init θ_min θ_max` satisfies `PolytopeCoverInvariant`. -/
theorem PolytopeCoverInvariant.init {n m ℓ : ℕ} (α : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i) :
    PolytopeCoverInvariant α A₀ B₀ A_dir B_dir θ_min θ_max
      (PolytopeCoverState.init θ_min θ_max) where
  active_valid := by
    rintro box hmem i
    simp only [PolytopeCoverState.init, List.mem_singleton] at hmem
    subst hmem
    exact hθ i
  solved_valid := by simp [PolytopeCoverState.init]
  union_eq := by simp [PolytopeCoverState.init]
  solved_cert := by simp [PolytopeCoverState.init]

/-- Every transition step of Algorithm 1 preserves `PolytopeCoverInvariant`. -/
theorem PolytopeCoverInvariant.step {n m ℓ : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} {B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ}
    {θ_min θ_max : Fin ℓ → ℝ} {st₁ st₂ : PolytopeCoverState n m ℓ}
    (hinv : PolytopeCoverInvariant α A₀ B₀ A_dir B_dir θ_min θ_max st₁)
    (hstep : PolytopeCoverStep α A₀ B₀ A_dir B_dir st₁ st₂) :
    PolytopeCoverInvariant α A₀ B₀ A_dir B_dir θ_min θ_max st₂ := by
  cases hstep with
  | accept a b rest solved Q L hQ hlmi =>
    have hab : ∀ i : Fin ℓ, a i ≤ b i := hinv.active_valid (a, b) List.mem_cons_self
    have hall : ∀ θ ∈ paramHyperRect a b,
        (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
          (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef := by
      refine forall_mem_paramHyperRect_of_convex_of_forall_mem_vertices hab
        (fun β θ₁ θ₂ hβ₀ hβ₁ h1 h2 ↦ ?_) hlmi
      have hcomb := polytopicPair_affine_comb A₀ B₀ A_dir B_dir β θ₁ θ₂
      have hA : polytopeMatrixA A₀ A_dir (β • θ₁ + (1 - β) • θ₂) =
          β • polytopeMatrixA A₀ A_dir θ₁ + (1 - β) • polytopeMatrixA A₀ A_dir θ₂ :=
        congrArg Prod.fst hcomb
      have hB : polytopeMatrixB B₀ B_dir (β • θ₁ + (1 - β) • θ₂) =
          β • polytopeMatrixB B₀ B_dir θ₁ + (1 - β) • polytopeMatrixB B₀ B_dir θ₂ :=
        congrArg Prod.snd hcomb
      rw [hA, hB, vertexLmiBlockMatrix_convex_comb]
      exact (h1.smul hβ₀).add (h2.smul (sub_nonneg.mpr hβ₁))
    obtain ⟨θ₀, hθ₀⟩ := paramHyperRect_nonempty hab
    refine
      { active_valid := fun box hmem ↦ hinv.active_valid box (List.mem_cons_of_mem _ hmem)
        solved_valid := by
          rintro entry hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hab
          · exact hinv.solved_valid entry hmem'
        union_eq := by
          rw [← hinv.union_eq]
          simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
          ac_rfl
        solved_cert := by
          rintro entry hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ⟨one_le_inv_of_posDef_of_vertexLmi hα hQ (hall θ₀ hθ₀),
              fun θ hθ_mem ↦ (loewner_lyapunov_iff_vertexLmi hα _ _ hQ L).mpr (hall θ hθ_mem)⟩
          · exact hinv.solved_cert entry hmem' }
  | bisect hℓ a b rest solved _ =>
    have hab : ∀ i : Fin ℓ, a i ≤ b i := hinv.active_valid (a, b) List.mem_cons_self
    have hchild := bisectHyperRect_valid hℓ hab
    refine
      { active_valid := by
          rintro box hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hchild.1
          · rcases List.mem_cons.mp hmem' with rfl | hmem''
            · exact hchild.2
            · exact hinv.active_valid box (List.mem_cons_of_mem _ hmem'')
        solved_valid := hinv.solved_valid
        union_eq := by
          rw [← hinv.union_eq]
          simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, ← Set.union_assoc]
          rw [paramHyperRect_bisect_union hℓ]
        solved_cert := hinv.solved_cert }

/-- **Soundness upon termination**: when Algorithm 1 reaches a state with no remaining active
boxes (`st.active = []`) and `θ_min ≤ θ_max`, the solved boxes yield a finite Loewner-normalized
quadratic-stabilizability cover of `polytopicSystemSet`. -/
theorem PolytopeCoverInvariant.loewner_cover_of_active_eq_nil {n m ℓ : ℕ} {α : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} {B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ}
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i)
    {st : PolytopeCoverState n m ℓ}
    (hinv : PolytopeCoverInvariant α A₀ B₀ A_dir B_dir θ_min θ_max st)
    (hnil : st.active = []) :
    ∃ q : ℕ, 0 < q ∧
      ∃ (P : Fin q → Matrix (Fin n) (Fin n) ℝ) (K : Fin q → Matrix (Fin m) (Fin n) ℝ),
        (∀ i : Fin q, (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P i) ∧
          ∀ ab ∈ polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max, ∃ i : Fin q,
            (1 : Matrix (Fin n) (Fin n) ℝ) ≤
              (α ^ 2) • P i - (ab.1 + ab.2 * K i)ᵀ * P i * (ab.1 + ab.2 * K i) := by
  have hunion : (⋃ entry ∈ st.solved, paramHyperRect entry.1 entry.2.1) =
      paramHyperRect θ_min θ_max := by
    have h := hinv.union_eq
    rw [hnil] at h
    simpa using h
  have hne_solved : st.solved ≠ [] := by
    intro hemp
    rw [hemp] at hunion
    obtain ⟨θ₀, hθ₀⟩ := paramHyperRect_nonempty hθ
    rw [← hunion] at hθ₀
    simp at hθ₀
  have hlen_pos : 0 < st.solved.length := List.length_pos_iff.mpr hne_solved
  refine ⟨st.solved.length, hlen_pos, fun i ↦ (st.solved[i]).2.2.1,
    fun i ↦ (st.solved[i]).2.2.2, fun i ↦ (hinv.solved_cert st.solved[i] (List.getElem_mem _)).1,
    ?_⟩
  rintro _ ⟨θ, hθ_mem, rfl⟩
  rw [← hunion] at hθ_mem
  obtain ⟨entry, hentry_mem, hθ_in⟩ := Set.mem_iUnion₂.mp hθ_mem
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hentry_mem
  exact ⟨⟨idx, hidx_lt⟩, (hinv.solved_cert st.solved[idx] (List.getElem_mem _)).2 θ hθ_in⟩

private lemma maxEdgeWidth_bisect_half {ℓ : ℕ} (hℓ : 0 < ℓ) {a b : Fin ℓ → ℝ}
    (hab : ∀ i : Fin ℓ, a i ≤ b i) :
    let k := longestEdgeIndex hℓ a b
    let lbox := bisectHyperRectLeft hℓ a b
    let rbox := bisectHyperRectRight hℓ a b
    (∀ i : Fin ℓ, lbox.2 i - lbox.1 i ≤ b k - a k) ∧
      (∀ i : Fin ℓ, rbox.2 i - rbox.1 i ≤ b k - a k) ∧
      lbox.2 k - lbox.1 k = (b k - a k) / 2 ∧
      rbox.2 k - rbox.1 k = (b k - a k) / 2 := by
  intro k lbox rbox
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only [lbox, bisectHyperRectLeft, k]
    by_cases hi : i = longestEdgeIndex hℓ a b
    · rw [hi]; simp only [Function.update_self]; linarith [hab (longestEdgeIndex hℓ a b)]
    · simp only [Function.update_of_ne hi]; exact le_longestEdgeIndex_width hℓ a b i
  · dsimp only [rbox, bisectHyperRectRight, k]
    by_cases hi : i = longestEdgeIndex hℓ a b
    · rw [hi]; simp only [Function.update_self]; linarith [hab (longestEdgeIndex hℓ a b)]
    · simp only [Function.update_of_ne hi]; exact le_longestEdgeIndex_width hℓ a b i
  · dsimp only [lbox, bisectHyperRectLeft, k]
    simp only [Function.update_self]; ring
  · dsimp only [rbox, bisectHyperRectRight, k]
    simp only [Function.update_self]; ring

private lemma polytopicPair_sub_norm_le {n m ℓ : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    (θ₁ θ₂ : Fin ℓ → ℝ) :
    ‖Matrix.fromCols (polytopeMatrixA A₀ A_dir θ₁ - polytopeMatrixA A₀ A_dir θ₂)
      (polytopeMatrixB B₀ B_dir θ₁ - polytopeMatrixB B₀ B_dir θ₂)‖ ≤
      ∑ i : Fin ℓ, |θ₁ i - θ₂ i| * ‖Matrix.fromCols (A_dir i) (B_dir i)‖ := by
  have hdiff :
      Matrix.fromCols (polytopeMatrixA A₀ A_dir θ₁ - polytopeMatrixA A₀ A_dir θ₂)
        (polytopeMatrixB B₀ B_dir θ₁ - polytopeMatrixB B₀ B_dir θ₂) =
        ∑ i : Fin ℓ, (θ₁ i - θ₂ i) • Matrix.fromCols (A_dir i) (B_dir i) := by
    ext r (c | c) <;>
      simp [polytopeMatrixA, polytopeMatrixB, Matrix.sum_apply, Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

private lemma exists_vertexLmi_of_small_width {n m ℓ : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    {θ_min θ_max a b : Fin ℓ → ℝ} {r : ℝ} (hr_pos : 0 < r)
    (hr_lt_of_mem : ∀ ab ∈ polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max,
      r < quadStabRadius α ab.1 ab.2)
    (hab : ∀ i : Fin ℓ, a i ≤ b i)
    (hsub_rect : paramHyperRect a b ⊆ paramHyperRect θ_min θ_max)
    (hwidth : ∀ i : Fin ℓ,
      (b i - a i) * (∑ j : Fin ℓ, ‖Matrix.fromCols (A_dir j) (B_dir j)‖) ≤ r) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
      Q.PosDef ∧ ∀ θ ∈ hyperRectVertices a b,
        (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
          (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef := by
  obtain ⟨L_sum, hL_def⟩ :
      ∃ L_sum : ℝ, L_sum = ∑ j : Fin ℓ, ‖Matrix.fromCols (A_dir j) (B_dir j)‖ := ⟨_, rfl⟩
  have hL_nonneg : 0 ≤ L_sum := by
    rw [hL_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let θc : Fin ℓ → ℝ := fun i ↦ (a i + b i) / 2
  have hθc_in : θc ∈ paramHyperRect a b := fun i ↦ by
    dsimp only [θc]; constructor <;> linarith [hab i]
  have hball_sub : polytopicSystemSet A₀ B₀ A_dir B_dir a b ⊆
      matrixPairBall r (polytopeMatrixA A₀ A_dir θc) (polytopeMatrixB B₀ B_dir θc) := by
    rintro _ ⟨θ, hθ_in, rfl⟩
    rw [mem_matrixPairBall_iff]
    refine (polytopicPair_sub_norm_le A₀ B₀ A_dir B_dir θc θ).trans ?_
    have hsum_le :
        ∑ i : Fin ℓ, |θc i - θ i| * ‖Matrix.fromCols (A_dir i) (B_dir i)‖ ≤
          ∑ i : Fin ℓ, (b i - a i) * ‖Matrix.fromCols (A_dir i) (B_dir i)‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |θc i - θ i| ≤ b i - a i := by
        rw [abs_le]; dsimp only [θc]; constructor <;> linarith [(hθ_in i).1, (hθ_in i).2, hab i]
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    refine hsum_le.trans ?_
    by_cases hL0 : L_sum = 0
    · have hzero_sum : ∑ j : Fin ℓ, ‖Matrix.fromCols (A_dir j) (B_dir j)‖ = 0 :=
        hL_def.symm.trans hL0
      have hzero : ∀ i : Fin ℓ, ‖Matrix.fromCols (A_dir i) (B_dir i)‖ = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp
          hzero_sum i (Finset.mem_univ i)
      simp only [hzero, mul_zero, Finset.sum_const_zero, hr_pos.le]
    · have hL_pos : 0 < L_sum := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
      have hw_i : ∀ i : Fin ℓ, b i - a i ≤ r / L_sum := fun i ↦ by
        rw [le_div_iff₀ hL_pos, hL_def]
        exact hwidth i
      calc ∑ i : Fin ℓ, (b i - a i) * ‖Matrix.fromCols (A_dir i) (B_dir i)‖
          ≤ ∑ i : Fin ℓ, (r / L_sum) * ‖Matrix.fromCols (A_dir i) (B_dir i)‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_i i) (norm_nonneg _)
        _ = (r / L_sum) * L_sum := by rw [← Finset.mul_sum, ← hL_def]
        _ = r := div_mul_cancel₀ r hL0
  have hQS_ball : IsAlphaQuadraticallyStabilizable α
      (matrixPairBall r (polytopeMatrixA A₀ A_dir θc) (polytopeMatrixB B₀ B_dir θc)) :=
    isAlphaQuadraticallyStabilizable_matrixPairBall_of_lt_quadStabRadius hr_pos.le
      (hr_lt_of_mem (polytopeMatrixA A₀ A_dir θc, polytopeMatrixB B₀ B_dir θc)
        ⟨θc, hsub_rect hθc_in, rfl⟩)
  have hQS_box : IsAlphaQuadraticallyStabilizable α
      (polytopicSystemSet A₀ B₀ A_dir B_dir a b) := by
    obtain ⟨P, K, hP, hLyap⟩ := isAlphaQuadraticallyStabilizable_iff.mp hQS_ball
    exact isAlphaQuadraticallyStabilizable_iff.mpr
      ⟨P, K, hP, fun ab hab_in ↦ hLyap ab (hball_sub hab_in)⟩
  exact (isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi hα A₀ B₀ A_dir
    B_dir hab).mp hQS_box

private lemma exists_polytopeCover_single_box {n m ℓ : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i)
    {r : ℝ} (hr_pos : 0 < r)
    (hr_lt_of_mem : ∀ ab ∈ polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max,
      r < quadStabRadius α ab.1 ab.2)
    (K₀ : ℕ)
    (hK₀ : ((1 / 2 : ℝ) ^ K₀) *
      ((1 + ∑ i : Fin ℓ, (θ_max i - θ_min i)) *
        (∑ j : Fin ℓ, ‖Matrix.fromCols (A_dir j) (B_dir j)‖)) ≤ r) :
    let L_sum : ℝ := ∑ j : Fin ℓ, ‖Matrix.fromCols (A_dir j) (B_dir j)‖
    let badLevels : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Fin ℓ → Finset ℕ := fun a b i ↦
      (Finset.range (K₀ + 1)).filter fun d ↦ r < (b i - a i) * L_sum * (1 / 2 : ℝ) ^ d
    let boxFuel : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → ℕ := fun a b ↦
      ∑ i : Fin ℓ, (badLevels a b i).card
    ∀ (M : ℕ) (a b : Fin ℓ → ℝ),
      boxFuel a b ≤ M →
      (∀ i : Fin ℓ, a i ≤ b i) →
      paramHyperRect a b ⊆ paramHyperRect θ_min θ_max →
      ∀ (rest : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)))
        (solved : List ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) ×
          Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)),
        ∃ solved',
          Relation.ReflTransGen (PolytopeCoverStep α A₀ B₀ A_dir B_dir)
            ⟨(a, b) :: rest, solved⟩ ⟨rest, solved'⟩ := by
  intro L_sum badLevels boxFuel M
  have hL_nonneg : 0 ≤ L_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let W_max : ℝ := 1 + ∑ i : Fin ℓ, (θ_max i - θ_min i)
  have hwidth_le_W : ∀ (a b : Fin ℓ → ℝ), (∀ i : Fin ℓ, a i ≤ b i) →
      paramHyperRect a b ⊆ paramHyperRect θ_min θ_max → ∀ i : Fin ℓ, b i - a i ≤ W_max := by
    intro a b hab hsub_rect i
    have h1 : θ_min i ≤ a i := (hsub_rect (fun j ↦ ⟨le_rfl, hab j⟩) i).1
    have h2 : b i ≤ θ_max i := (hsub_rect (fun j ↦ ⟨hab j, le_rfl⟩) i).2
    have hle_sum : θ_max i - θ_min i ≤ ∑ j : Fin ℓ, (θ_max j - θ_min j) :=
      Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hθ j)) (Finset.mem_univ i)
    dsimp only [W_max]; linarith
  induction M with
  | zero =>
    intro a b hfuel hab hsub_rect rest solved
    have hzero : ∀ i : Fin ℓ, (badLevels a b i).card = 0 := fun i ↦
      Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hfuel) i (Finset.mem_univ i)
    have hwidth : ∀ i : Fin ℓ, (b i - a i) * L_sum ≤ r := fun i ↦ by
      have hnot : 0 ∉ badLevels a b i := by
        rw [Finset.card_eq_zero.mp (hzero i)]; exact Finset.notMem_empty 0
      simpa [badLevels] using hnot
    obtain ⟨Q, L, hQ, hlmi⟩ := exists_vertexLmi_of_small_width hα A₀ B₀ A_dir B_dir hr_pos
      hr_lt_of_mem hab hsub_rect hwidth
    exact ⟨(a, b, Q⁻¹, L * Q⁻¹) :: solved,
      Relation.ReflTransGen.single (PolytopeCoverStep.accept a b rest solved Q L hQ hlmi)⟩
  | succ M ih =>
    intro a b hfuel hab hsub_rect rest solved
    by_cases hfeas :
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
          Q.PosDef ∧ ∀ θ ∈ hyperRectVertices a b,
            (vertexLmiBlockMatrix α (polytopeMatrixA A₀ A_dir θ)
              (polytopeMatrixB B₀ B_dir θ) Q L).PosSemidef
    · obtain ⟨Q, L, hQ, hlmi⟩ := hfeas
      exact ⟨(a, b, Q⁻¹, L * Q⁻¹) :: solved,
        Relation.ReflTransGen.single (PolytopeCoverStep.accept a b rest solved Q L hQ hlmi)⟩
    · have hpos : 0 < boxFuel a b := by
        rcases Nat.eq_zero_or_pos (boxFuel a b) with h0 | hpos
        · exfalso
          have hwidth : ∀ i : Fin ℓ, (b i - a i) * L_sum ≤ r := fun i ↦ by
            have hnot : 0 ∉ badLevels a b i := by
              rw [Finset.card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i))]
              exact Finset.notMem_empty 0
            simpa [badLevels] using hnot
          obtain ⟨Q, L, hQ, hlmi⟩ := exists_vertexLmi_of_small_width hα A₀ B₀ A_dir B_dir hr_pos
            hr_lt_of_mem hab hsub_rect hwidth
          exact hfeas ⟨Q, L, hQ, hlmi⟩
        · exact hpos
      have hℓ : 0 < ℓ := by
        by_contra hℓ0; have hℓ_eq : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ0
        subst hℓ_eq; simp [boxFuel] at hpos
      let k := longestEdgeIndex hℓ a b
      let lbox := bisectHyperRectLeft hℓ a b
      let rbox := bisectHyperRectRight hℓ a b
      have hvalid := bisectHyperRect_valid hℓ hab
      have hunion := paramHyperRect_bisect_union hℓ (θ_min := a) (θ_max := b)
      have hl_sub : paramHyperRect lbox.1 lbox.2 ⊆ paramHyperRect θ_min θ_max :=
        (hunion ▸ Set.subset_union_left).trans hsub_rect
      have hr_sub : paramHyperRect rbox.1 rbox.2 ⊆ paramHyperRect θ_min θ_max :=
        (hunion ▸ Set.subset_union_right).trans hsub_rect
      have hhalf := maxEdgeWidth_bisect_half hℓ hab
      have hk_0_mem : 0 ∈ badLevels a b k := by
        obtain ⟨i₀, _, hi₀_pos⟩ := Finset.sum_pos_iff.mp hpos
        obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hi₀_pos
        simp only [badLevels, Finset.mem_filter, Finset.mem_range] at hd₀
        have hpow_le : (1 / 2 : ℝ) ^ d₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hnonneg_i : 0 ≤ (b i₀ - a i₀) * L_sum :=
          mul_nonneg (sub_nonneg.mpr (hab i₀)) hL_nonneg
        have h0_i : r < (b i₀ - a i₀) * L_sum := by nlinarith [hd₀.2]
        have h0_k : r < (b k - a k) * L_sum :=
          lt_of_lt_of_le h0_i
            (mul_le_mul_of_nonneg_right (le_longestEdgeIndex_width hℓ a b i₀) hL_nonneg)
        simpa [badLevels] using h0_k
      have hcard_drop : ∀ (c d : Fin ℓ → ℝ),
          (∀ i : Fin ℓ, c i ≤ d i) →
          paramHyperRect c d ⊆ paramHyperRect θ_min θ_max →
          (∀ i : Fin ℓ, i ≠ k → d i - c i = b i - a i) →
          d k - c k = (b k - a k) / 2 →
          boxFuel c d ≤ M := by
        intro c d hcd hcd_sub hother hk_half
        have hk_lt : (badLevels c d k).card < (badLevels a b k).card := by
          have hinj : ∀ x ∈ badLevels c d k, x + 1 ∈ badLevels a b k := by
            intro x hx
            simp only [badLevels, Finset.mem_filter, Finset.mem_range] at hx ⊢
            have hx_lt_K : x < K₀ := by
              by_contra hge
              have hx_eq : x = K₀ := Nat.le_antisymm (Nat.lt_succ_iff.mp hx.1) (Nat.not_lt.mp hge)
              rw [hx_eq] at hx
              have hw_k : b k - a k ≤ W_max := hwidth_le_W a b hab hsub_rect k
              have hhalf_le : (d k - c k) * L_sum * (1 / 2 : ℝ) ^ K₀ ≤
                  (1 / 2 : ℝ) ^ K₀ * (W_max * L_sum) := by
                rw [hk_half]
                have h1 : ((b k - a k) / 2) * L_sum ≤ W_max * L_sum :=
                  mul_le_mul_of_nonneg_right (by linarith [hab k]) hL_nonneg
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K₀]
              linarith [hx.2, hK₀]
            refine ⟨Nat.succ_lt_succ hx_lt_K, ?_⟩
            have hpow_eq : (d k - c k) * L_sum * (1 / 2 : ℝ) ^ x =
                (b k - a k) * L_sum * (1 / 2 : ℝ) ^ (x + 1) := by
              rw [hk_half, pow_succ]; ring
            linarith [hx.2]
          have hcard_img : (badLevels c d k).card ≤ (badLevels a b k \ {0}).card := by
            have hsub_img : (badLevels c d k).image (· + 1) ⊆ badLevels a b k \ {0} := by
              intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_sdiff.mpr ⟨hinj x hx, by simp⟩
            simpa [Finset.card_image_of_injective _ Nat.succ_injective] using
              Finset.card_le_card hsub_img
          have hcard_sdiff := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hk_0_mem)
          simp only [Finset.card_singleton] at hcard_sdiff
          have hpos_k : 0 < (badLevels a b k).card := Finset.card_pos.mpr ⟨0, hk_0_mem⟩
          omega
        have hother_eq : ∀ i ∈ Finset.univ.erase k,
            (badLevels c d i).card = (badLevels a b i).card := by
          intro i hi; have hne : i ≠ k := (Finset.mem_erase.mp hi).1
          dsimp only [badLevels]; congr 2; ext x; simp [hother i hne]
        have hsum_eq1 := Finset.add_sum_erase Finset.univ (fun i ↦ (badLevels c d i).card)
          (Finset.mem_univ k)
        have hsum_eq2 := Finset.add_sum_erase Finset.univ (fun i ↦ (badLevels a b i).card)
          (Finset.mem_univ k)
        have hrest_eq : ∑ i ∈ Finset.univ.erase k, (badLevels c d i).card =
            ∑ i ∈ Finset.univ.erase k, (badLevels a b i).card := Finset.sum_congr rfl hother_eq
        dsimp only [boxFuel] at hfuel ⊢; omega
      have hl_fuel : boxFuel lbox.1 lbox.2 ≤ M :=
        hcard_drop lbox.1 lbox.2 hvalid.1 hl_sub
          (fun i hne ↦ by
            dsimp only [lbox, bisectHyperRectLeft]
            rw [Function.update_of_ne hne _ _])
          hhalf.2.2.1
      have hr_fuel : boxFuel rbox.1 rbox.2 ≤ M :=
        hcard_drop rbox.1 rbox.2 hvalid.2 hr_sub
          (fun i hne ↦ by
            dsimp only [rbox, bisectHyperRectRight]
            rw [Function.update_of_ne hne _ _])
          hhalf.2.2.2
      obtain ⟨solved₁, hsteps₁⟩ := ih lbox.1 lbox.2 hl_fuel hvalid.1 hl_sub (rbox :: rest) solved
      obtain ⟨solved₂, hsteps₂⟩ := ih rbox.1 rbox.2 hr_fuel hvalid.2 hr_sub rest solved₁
      exact ⟨solved₂, (Relation.ReflTransGen.single
        (PolytopeCoverStep.bisect hℓ a b rest solved hfeas)).trans (hsteps₁.trans hsteps₂)⟩

/-- **Finite termination of Algorithm 1**: whenever $\alpha \in (0, 1]$, $\theta_{\min} \preceq
\theta_{\max}$, and $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(\alpha)$, there exists
a finite multi-step execution `Relation.ReflTransGen PolytopeCoverStep` starting from
`PolytopeCoverState.init θ_min θ_max` that terminates with `active = []` and a complete finite
Loewner-normalized cover of $\Sigma_{\mathrm{pk}}$. -/
theorem exists_polytopeCover_terminates {n m ℓ : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (A_dir : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (B_dir : Fin ℓ → Matrix (Fin n) (Fin m) ℝ)
    {θ_min θ_max : Fin ℓ → ℝ} (hθ : ∀ i : Fin ℓ, θ_min i ≤ θ_max i)
    (hsub : polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max ⊆ alphaStabilizableSet n m α) :
    ∃ st : PolytopeCoverState n m ℓ,
      Relation.ReflTransGen (PolytopeCoverStep α A₀ B₀ A_dir B_dir)
        (PolytopeCoverState.init θ_min θ_max) st ∧ st.active = [] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨Q, L, hQ, hlmi⟩ :=
      (isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi hα A₀ B₀ A_dir B_dir
        hθ).mp ⟨1, 0, Matrix.PosDef.one, fun ab _ ↦ by
          rw [show ((α ^ 2) • (1 : Matrix (Fin 0) (Fin 0) ℝ) -
              (ab.1 + ab.2 * (0 : Matrix (Fin m) (Fin 0) ℝ))ᵀ * 1 *
                (ab.1 + ab.2 * (0 : Matrix (Fin m) (Fin 0) ℝ))) = 1 from Subsingleton.elim _ _]
          exact Matrix.PosDef.one⟩
    exact ⟨⟨[], [(θ_min, θ_max, Q⁻¹, L * Q⁻¹)]⟩,
      Relation.ReflTransGen.single
        (PolytopeCoverStep.accept θ_min θ_max [] [] Q L hQ hlmi), rfl⟩
  · have hcomp := isCompact_polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max
    have hne_sys : (polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max).Nonempty :=
      (paramHyperRect_nonempty hθ).image _
    obtain ⟨ab₀, hab₀, hmin⟩ :=
      ((lowerSemicontinuous_quadStabRadius hn hα.1).lowerSemicontinuousOn _).exists_isMinOn
        hne_sys hcomp
    have hr₀_pos : 0 < quadStabRadius α ab₀.1 ab₀.2 :=
      (quadStabRadius_pos_iff hn hα.1 ab₀.1 ab₀.2).mpr (hsub hab₀)
    let r : ℝ := quadStabRadius α ab₀.1 ab₀.2 / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hr_lt_of_mem : ∀ ab ∈ polytopicSystemSet A₀ B₀ A_dir B_dir θ_min θ_max,
        r < quadStabRadius α ab.1 ab.2 := fun ab hab ↦ by
      have hle := isMinOn_iff.mp hmin ab hab; dsimp [r]; linarith
    let L_sum : ℝ := ∑ i : Fin ℓ, ‖Matrix.fromCols (A_dir i) (B_dir i)‖
    let W_max : ℝ := 1 + ∑ i : Fin ℓ, (θ_max i - θ_min i)
    have hL_nonneg : 0 ≤ L_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hW_pos : 0 < W_max := by
      have hs : 0 ≤ ∑ i : Fin ℓ, (θ_max i - θ_min i) :=
        Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hθ i)
      dsimp only [W_max]; linarith
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ((1 / 2 : ℝ) ^ K₀) * (W_max * L_sum) ≤ r := by
      by_cases hWL : W_max * L_sum = 0
      · exact ⟨0, by simp [hWL, hr_pos.le]⟩
      · have hWL_pos : 0 < W_max * L_sum :=
          lt_of_le_of_ne (mul_nonneg hW_pos.le hL_nonneg) (Ne.symm hWL)
        obtain ⟨K₀, hK₀⟩ :=
          exists_pow_lt_of_lt_one (div_pos hr_pos hWL_pos) (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨K₀, ((lt_div_iff₀ hWL_pos).mp hK₀).le⟩
    have hsingle := exists_polytopeCover_single_box hα A₀ B₀ A_dir B_dir hθ hr_pos hr_lt_of_mem
      K₀ hK₀
    obtain ⟨solved_final, hsteps⟩ := hsingle _ θ_min θ_max le_rfl hθ Set.Subset.rfl [] []
    exact ⟨⟨[], solved_final⟩, hsteps, rfl⟩

end PolytopicCoverAlgorithm

end Papers.arxiv_2608_19010
