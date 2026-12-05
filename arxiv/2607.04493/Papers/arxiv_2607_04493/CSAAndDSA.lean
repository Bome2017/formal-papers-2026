module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2607_04493.ConjugacyKoopman
public import Papers.arxiv_2607_04493.EmpiricalProjection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Frobenius

/-!
# DSA vs. CSA Objectives, Non-Metric Witnesses, Ridge Regression, and Algorithm 1

This module formalizes Sections 3, 4, and 6, together with Appendices G (ridge regression) and I
(Algorithm 1) of Godara, Tay, and Mattar, *"Beyond DSA: Conjugacy-based Comparison of Dynamical
Systems"* (`arXiv:2607.04493v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 3 (`\label{sec:diagnosis}`, `\label{eq:dsa_distance}`, `\label{eq:dsa}`)**:
  `Papers.«arxiv-2607.04493».dsaObjective`, `Papers.«arxiv-2607.04493».dsaDistance`,
  `Papers.«arxiv-2607.04493».orthogonalGroup_eq_stiefelMatrixSet`,
  `Papers.«arxiv-2607.04493».isLeast_dsaDistance`, pseudometric properties (`dsaDistance_nonneg`,
  `dsaDistance_self`, `dsaDistance_comm`, `dsaDistance_triangle`, `dsaDistance_eq_zero_iff`),
  norm-gap lower bound `abs_norm_sub_norm_le_dsaDistance`, and concrete non-orthogonal conjugacy
  failure mode `exists_conjugate_dsaDistance_pos_finTwo`.
* **Sections 4 & 6 and Appendices G & I (`\label{sec:CSA}`, `\label{eq:CSA_inner}`,
  `\label{eq:CSA_outer}`, `\label{sec:discussion}`, `\label{alg:CSA}`)**:
  `Papers.«arxiv-2607.04493».csaInnerLoss`, `Papers.«arxiv-2607.04493».csaIntertwiningRatio`,
  `Papers.«arxiv-2607.04493».csaDistance`, exact conjugacy recovery
  (`csaDistance_eq_zero_of_exact_conjugacy`), non-metric witnesses
  (`exists_csaDistance_not_symm_finTwo`, `exists_csaDistance_not_triangle_finTwo`), ridge
  regression (`ridgeEstimator`, `ridgeLoss`, global optimality, uniqueness, $\lambda \to 0^+$
  convergence), and Algorithm 1 (`csaRegressionOp`, `csaAlgTransferMatrix`, `csaCoarseSelect`,
  `csaRefineStep`, `csaRefineList`, `csaSquaredObjective`).
-/

public section

open Filter Function
open scoped Matrix Topology

namespace Papers.arxiv_2607_04493

/-! ### 1. Section 3: DSA Objective, Attainment, Pseudometric Structure, and Failure Mode -/

section DSA

open scoped Matrix.Norms.Frobenius InnerProductSpace in
private lemma frobenius_norm_sq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_orthogonal_left {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Q * A‖ = ‖A‖ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  have hsq : ‖Q * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul]
    have hmul : Aᵀ * Qᵀ * (Q * A) = Aᵀ * (Qᵀ * Q) * A := by simp only [Matrix.mul_assoc]
    rw [hmul, hQtQ, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_orthogonal_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖A * Q‖ = ‖A‖ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hsq : ‖A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
      Matrix.trace_mul_comm (Qᵀ * Aᵀ) (A * Q)]
    have hmul : A * Q * (Qᵀ * Aᵀ) = A * (Q * Qᵀ) * Aᵀ := by simp only [Matrix.mul_assoc]
    rw [hmul, hQQt, Matrix.mul_one, Matrix.trace_mul_comm A Aᵀ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma transpose_mem_orthogonalGroup {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_conj_orthogonal {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖Q * A * Qᵀ‖ = ‖A‖ := by
  rw [frobenius_norm_mul_orthogonal_right (Q * A) (transpose_mem_orthogonalGroup hQ),
    frobenius_norm_mul_orthogonal_left hQ A]

/-- For an orthogonal matrix $Q \in O(m)$, its nonsingular inverse equals its transpose $Q^\top$. -/
theorem orthogonalGroup_inv_eq_transpose {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Q⁻¹ = Qᵀ := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
  have hdet : IsUnit Q.det := by
    have h1 : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Qᵀ.det, h1⟩
  calc
    Q⁻¹ = Q⁻¹ * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
    _ = (Q⁻¹ * Q) * Qᵀ := by rw [Matrix.mul_assoc]
    _ = Qᵀ := by rw [Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]

private lemma conj_inv_eq_conj_transpose_of_mem_orthogonalGroup {m : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    Q * F * Q⁻¹ = Q * F * Qᵀ := by
  rw [orthogonalGroup_inv_eq_transpose hQ]

open scoped Matrix.Norms.Frobenius in
/-- Pointwise DSA alignment objective $\|G - Q F Q^\top\|_F$ (`\label{eq:dsa_distance}`,
`\label{eq:dsa}`). -/
noncomputable def dsaObjective {m : ℕ} (F G Q : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖G - Q * F * Qᵀ‖

open scoped Matrix.Norms.Frobenius in
theorem dsaObjective_def {m : ℕ} (F G Q : Matrix (Fin m) (Fin m) ℝ) :
    dsaObjective F G Q = ‖G - Q * F * Qᵀ‖ := by
  rfl

open scoped Matrix.Norms.Frobenius in
@[simp, grind =]
theorem dsaObjective_apply {m : ℕ} (F G Q : Matrix (Fin m) (Fin m) ℝ) :
    dsaObjective F G Q = ‖G - Q * F * Qᵀ‖ := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- For $Q \in O(m)$, $\|G - Q F Q^\top\|_F = \|Q F - G Q\|_F$. -/
theorem norm_sub_conj_eq_norm_mul_sub {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ‖G - Q * F * Qᵀ‖ = ‖Q * F - G * Q‖ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  calc
    ‖G - Q * F * Qᵀ‖ = ‖(G - Q * F * Qᵀ) * Q‖ :=
      (frobenius_norm_mul_orthogonal_right _ hQ).symm
    _ = ‖G * Q - Q * F‖ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (Q * F) Qᵀ Q, hQtQ, Matrix.mul_one]
    _ = ‖Q * F - G * Q‖ := norm_sub_rev _ _

open scoped Matrix.Norms.Frobenius in
theorem dsaObjective_eq_norm_mul_sub {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    dsaObjective F G Q = ‖Q * F - G * Q‖ :=
  norm_sub_conj_eq_norm_mul_sub F G hQ

/-- Dynamical Similarity Analysis (DSA) distance
$d_{\mathrm{DSA}}(F, G) = \inf_{Q \in O(m)} \|G - Q F Q^\top\|_F$
(`\label{eq:dsa_distance}`, `\label{eq:dsa}`). -/
noncomputable def dsaDistance {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sInf ((dsaObjective F G) '' (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)))

theorem dsaDistance_def {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    dsaDistance F G =
      sInf ((dsaObjective F G) ''
        (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ))) := by
  rfl

/-- The orthogonal group $O(m)$ coincides with the square Stiefel manifold $\mathrm{St}(m, m)$. -/
theorem orthogonalGroup_eq_stiefelMatrixSet (m : ℕ) :
    (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.stiefelMatrixSet (Fin m) (Fin m) := by
  ext Q
  rw [SetLike.mem_coe, Matrix.mem_orthogonalGroup_iff', Matrix.mem_stiefelMatrixSet_iff,
    Matrix.isOrthonormalCols_iff]

/-- The orthogonal group $O(m)$ is compact. -/
theorem isCompact_orthogonalGroup (m : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
  rw [orthogonalGroup_eq_stiefelMatrixSet]
  exact Matrix.isCompact_stiefelMatrixSet (Fin m) (Fin m)

private lemma one_mem_orthogonalGroup (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  OneMemClass.one_mem _

theorem orthogonalGroup_nonempty (m : ℕ) :
    (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)).Nonempty :=
  ⟨1, one_mem_orthogonalGroup m⟩

theorem continuous_dsaObjective {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (dsaObjective F G) := by
  open scoped Matrix.Norms.Frobenius in
  change Continuous fun Q : Matrix (Fin m) (Fin m) ℝ ↦ ‖G - Q * F * Qᵀ‖
  exact continuous_norm.comp (continuous_const.sub
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose))

/-- Because $O(m)$ is compact and nonempty and `dsaObjective F G` is continuous, `dsaDistance F G`
is the least value of `dsaObjective F G` on $O(m)$. -/
theorem isLeast_dsaDistance {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    IsLeast
      ((dsaObjective F G) '' (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)))
      (dsaDistance F G) := by
  have hcomp : IsCompact ((dsaObjective F G) ''
      (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ))) :=
    (isCompact_orthogonalGroup m).image (continuous_dsaObjective F G)
  have hne : ((dsaObjective F G) ''
      (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ))).Nonempty :=
    (orthogonalGroup_nonempty m).image (dsaObjective F G)
  obtain ⟨d, hd⟩ := hcomp.exists_isLeast hne
  rwa [dsaDistance_def, hd.csInf_eq]

/-- Attainment of `dsaDistance`: the infimum over $O(m)$ in `\label{eq:dsa_distance}` is a genuine
minimum. -/
theorem exists_mem_orthogonalGroup_dsaObjective_eq {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ, dsaObjective F G Q = dsaDistance F G := by
  simpa only [Set.mem_image, SetLike.mem_coe] using (isLeast_dsaDistance F G).1

theorem dsaDistance_le_dsaObjective {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    dsaDistance F G ≤ dsaObjective F G Q :=
  (isLeast_dsaDistance F G).2 ⟨Q, hQ, rfl⟩

theorem dsaDistance_nonneg {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ dsaDistance F G := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨Q, _, hQeq⟩ := exists_mem_orthogonalGroup_dsaObjective_eq F G
  rw [← hQeq, dsaObjective_def]
  exact norm_nonneg _

@[simp]
theorem dsaDistance_self {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) :
    dsaDistance F F = 0 := by
  open scoped Matrix.Norms.Frobenius in
  refine le_antisymm ?_ (dsaDistance_nonneg F F)
  have hle := dsaDistance_le_dsaObjective F F (one_mem_orthogonalGroup m)
  simpa only [dsaObjective_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self,
    norm_zero] using hle

/-- Symmetry of `dsaDistance` via $Q \mapsto Q^\top$. -/
theorem dsaDistance_comm {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    dsaDistance F G = dsaDistance G F := by
  have hle : ∀ A B : Matrix (Fin m) (Fin m) ℝ, dsaDistance B A ≤ dsaDistance A B := by
    intro A B
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨Q, hQ, hQeq⟩ := exists_mem_orthogonalGroup_dsaObjective_eq A B
    have hQt := transpose_mem_orthogonalGroup hQ
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
    have hobj : dsaObjective B A Qᵀ = dsaObjective A B Q := by
      rw [dsaObjective_def, dsaObjective_def, Matrix.transpose_transpose,
        ← frobenius_norm_conj_orthogonal hQ (A - Qᵀ * B * Q)]
      have hexp : Q * (A - Qᵀ * B * Q) * Qᵀ = Q * A * Qᵀ - B := by
        have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
        rw [Matrix.mul_sub, Matrix.sub_mul]
        have hB : Q * (Qᵀ * B * Q) * Qᵀ = (Q * Qᵀ) * B * (Q * Qᵀ) := by
          simp only [Matrix.mul_assoc]
        rw [hB, hQQt, Matrix.one_mul, Matrix.mul_one]
      rw [hexp, norm_sub_rev]
    calc
      dsaDistance B A ≤ dsaObjective B A Qᵀ := dsaDistance_le_dsaObjective B A hQt
      _ = dsaObjective A B Q := hobj
      _ = dsaDistance A B := hQeq
  exact le_antisymm (hle G F) (hle F G)

/-- Triangle inequality for `dsaDistance`. -/
theorem dsaDistance_triangle {m : ℕ} (F G H : Matrix (Fin m) (Fin m) ℝ) :
    dsaDistance F H ≤ dsaDistance F G + dsaDistance G H := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨Q₁, hQ₁, h₁⟩ := exists_mem_orthogonalGroup_dsaObjective_eq F G
  obtain ⟨Q₂, hQ₂, h₂⟩ := exists_mem_orthogonalGroup_dsaObjective_eq G H
  have hQ : Q₂ * Q₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ := Submonoid.mul_mem _ hQ₂ hQ₁
  have hsplit :
      H - (Q₂ * Q₁) * F * (Q₂ * Q₁)ᵀ =
        (H - Q₂ * G * Q₂ᵀ) + Q₂ * (G - Q₁ * F * Q₁ᵀ) * Q₂ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    have hmul : Q₂ * Q₁ * F * (Q₁ᵀ * Q₂ᵀ) = Q₂ * (Q₁ * F * Q₁ᵀ) * Q₂ᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmul]
    abel
  calc
    dsaDistance F H ≤ dsaObjective F H (Q₂ * Q₁) := dsaDistance_le_dsaObjective F H hQ
    _ = ‖(H - Q₂ * G * Q₂ᵀ) + Q₂ * (G - Q₁ * F * Q₁ᵀ) * Q₂ᵀ‖ := by
      rw [dsaObjective_def, hsplit]
    _ ≤ ‖H - Q₂ * G * Q₂ᵀ‖ + ‖Q₂ * (G - Q₁ * F * Q₁ᵀ) * Q₂ᵀ‖ := norm_add_le _ _
    _ = dsaObjective G H Q₂ + dsaObjective F G Q₁ := by
      rw [frobenius_norm_conj_orthogonal hQ₂, dsaObjective_def, dsaObjective_def]
    _ = dsaDistance F G + dsaDistance G H := by rw [h₁, h₂, add_comm]

/-- `dsaDistance F G = 0` iff $F$ and $G$ are orthogonally similar. -/
theorem dsaDistance_eq_zero_iff {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    dsaDistance F G = 0 ↔ ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ, G = Q * F * Qᵀ := by
  open scoped Matrix.Norms.Frobenius in
  constructor
  · intro h0
    obtain ⟨Q, hQ, hQeq⟩ := exists_mem_orthogonalGroup_dsaObjective_eq F G
    refine ⟨Q, hQ, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    rw [← dsaObjective_def, hQeq, h0]
  · rintro ⟨Q, hQ, rfl⟩
    refine le_antisymm ?_ (dsaDistance_nonneg F (Q * F * Qᵀ))
    have hle := dsaDistance_le_dsaObjective F (Q * F * Qᵀ) hQ
    simpa only [dsaObjective_def, sub_self, norm_zero] using hle

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm difference lower bound: because $\|Q F Q^\top\|_F = \|F\|_F$ for all
$Q \in O(m)$, `|‖G‖_F - ‖F‖_F| ≤ dsaDistance F G`. -/
theorem abs_norm_sub_norm_le_dsaDistance {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℝ) :
    |‖G‖ - ‖F‖| ≤ dsaDistance F G := by
  obtain ⟨Q, hQ, hQeq⟩ := exists_mem_orthogonalGroup_dsaObjective_eq F G
  calc
    |‖G‖ - ‖F‖| = |‖G‖ - ‖Q * F * Qᵀ‖| := by rw [frobenius_norm_conj_orthogonal hQ F]
    _ ≤ ‖G - Q * F * Qᵀ‖ := abs_norm_sub_norm_le G (Q * F * Qᵀ)
    _ = dsaDistance F G := hQeq

/-- **Section 3.1 failure mode of DSA on genuinely conjugate systems**:
for $F = \begin{psmallmatrix} 1 & 1 \\ 0 & 2 \end{psmallmatrix}$, non-orthogonal scaling
$P = \mathrm{diag}(2, 1) \in \mathrm{GL}_2(\mathbb{R})$, and
$G = P F P^{-1} = \begin{psmallmatrix} 1 & 2 \\ 0 & 2 \end{psmallmatrix}$, the linear systems
$x \mapsto F x$ and $y \mapsto G y$ are genuinely conjugate via $x \mapsto P x$ and satisfy
$G = P F P^{-1}$ exactly, yet `0 < dsaDistance F G`. -/
theorem exists_conjugate_dsaDistance_pos_finTwo :
    let F : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 2]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![0, 2]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
    IsConjugate (fun x : Fin 2 → ℝ ↦ F *ᵥ x) (fun y : Fin 2 → ℝ ↦ G *ᵥ y) ∧
      IsUnit P ∧
      P * F = G * P ∧
      G = P * F * P⁻¹ ∧
      0 < dsaDistance F G := by
  open scoped Matrix.Norms.Frobenius in
  dsimp only
  set F : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 2]]
  set G : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![0, 2]]
  set P : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
  set Pinv : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 0], ![0, 1]]
  have hPPinv : P * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P, Pinv]
  have hPinvP : Pinv * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P, Pinv]
  have hPF : P * F = G * P := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P, F, G]
  have hPunit : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  have hconj : IsConjugate (fun x : Fin 2 → ℝ ↦ F *ᵥ x) (fun y : Fin 2 → ℝ ↦ G *ᵥ y) := by
    rw [isConjugate_iff]
    refine ⟨{
      toFun := fun x ↦ P *ᵥ x
      invFun := fun y ↦ Pinv *ᵥ y
      left_inv := fun x ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec] }, fun x ↦ ?_⟩
    change P *ᵥ (F *ᵥ x) = G *ᵥ (P *ᵥ x)
    rw [Matrix.mulVec_mulVec, hPF, Matrix.mulVec_mulVec]
  have hsim : G = P * F * P⁻¹ := (matrix_similarity_iff F G P hPunit).mp hPF
  have hFsq : ‖F‖ ^ 2 = 6 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace, Fin.sum_univ_two,
      Matrix.diag_apply, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    simp [F]
    norm_num
  have hGsq : ‖G‖ ^ 2 = 9 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace, Fin.sum_univ_two,
      Matrix.diag_apply, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    simp [G]
    norm_num
  have hne : ‖G‖ ≠ ‖F‖ := fun h ↦ by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    linarith
  have hpos : 0 < dsaDistance F G :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) (abs_norm_sub_norm_le_dsaDistance F G)
  exact ⟨hconj, hPunit, hPF, hsim, hpos⟩

end DSA

/-! ### 2. Section 4 & Appendix I: CSA Inner/Outer Objectives, Ridge Regression, and Algorithm 1 -/

section CSA

/-- Unnormalized CSA inner least-squares loss
$\sum_{\ell=1}^M \|\Psi(h(x_\ell)) - P\Phi(x_\ell)\|_2^2$ (`\label{eq:CSA_inner}`). -/
noncomputable def csaInnerLoss {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ ℓ : Fin M, ‖(WithLp.toLp 2 (Ψ (h (x ℓ)) - P.mulVec (Φ (x ℓ))) :
    EuclideanSpace ℝ (Fin n))‖ ^ 2

theorem csaInnerLoss_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    csaInnerLoss Φ Ψ h x P =
      ∑ ℓ : Fin M, ‖(WithLp.toLp 2 (Ψ (h (x ℓ)) - P.mulVec (Φ (x ℓ))) :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rfl

theorem csaInnerLoss_eq_sum_sq {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    csaInnerLoss Φ Ψ h x P =
      ∑ ℓ : Fin M, ∑ j : Fin n, (Ψ (h (x ℓ)) j - P.mulVec (Φ (x ℓ)) j) ^ 2 := by
  rw [csaInnerLoss_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs _ ▸ sq_abs _

/-- Exact relation between `\label{eq:CSA_inner}` and `empiricalMeanSqLoss` from
`EmpiricalProjection.lean`. -/
theorem csaInnerLoss_eq_mul_empiricalMeanSqLoss {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    csaInnerLoss Φ Ψ h x P = (M : ℝ) * empiricalMeanSqLoss Φ Ψ h x P := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [csaInnerLoss_eq_sum_sq]
  · have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    rw [csaInnerLoss_eq_sum_sq, empiricalMeanSqLoss_def, ← mul_assoc,
      mul_one_div_cancel hM_ne, one_mul]

/-- Exact recovery of a linear transfer $P_0$ by `empiricalTransferMatrix` whenever
$\Psi(h(x_\ell)) = P_0 \Phi(x_\ell)$ on the sample grid and $G_{\Phi,M}$ is invertible. -/
theorem empiricalTransferMatrix_eq_of_mulVec {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hGram : IsUnit (empiricalGramMatrix Φ x).det)
    {P₀ : Matrix (Fin n) (Fin m) ℝ}
    (hP₀ : ∀ ℓ : Fin M, Ψ (h (x ℓ)) = P₀.mulVec (Φ (x ℓ))) :
    empiricalTransferMatrix Φ Ψ h x = P₀ := by
  have hloss₀ : empiricalMeanSqLoss Φ Ψ h x P₀ = 0 := by
    simp [empiricalMeanSqLoss_def, hP₀]
  have hnonneg : 0 ≤ empiricalMeanSqLoss Φ Ψ h x (empiricalTransferMatrix Φ Ψ h x) := by
    rw [empiricalMeanSqLoss_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle := empiricalMeanSqLoss_ge Φ Ψ h x hGram P₀
  have heq : empiricalMeanSqLoss Φ Ψ h x P₀ =
      empiricalMeanSqLoss Φ Ψ h x (empiricalTransferMatrix Φ Ψ h x) := by linarith
  exact ((empiricalMeanSqLoss_eq_iff Φ Ψ h x hGram P₀).mp heq).symm

/-- Invertibility of `empiricalGramMatrix Φ x` forces the dictionary evaluations `Set.range Φ`
to span $\mathbb{R}^m$. -/
theorem span_range_eq_top_of_isUnit_det_empiricalGramMatrix {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X)
    (hGram : IsUnit (empiricalGramMatrix Φ x).det) :
    Submodule.span ℝ (Set.range Φ) = ⊤ := by
  rw [← linearIndependent_obs_iff_span_range_eq_top]
  rw [linearIndependent_iff']
  intro s c hc i hi
  let d : Fin m → ℝ := fun k ↦ if k ∈ s then c k else 0
  have hrec : reconstructObs Φ d = 0 := by
    ext z
    have hz := congrFun hc z
    have hsum : ∑ k : Fin m, d k * Φ z k = ∑ k ∈ s, c k * Φ z k := by
      simp only [d, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    simpa only [reconstructObs_apply, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hsum] using hz
  have hquad : dotProduct d ((empiricalGramMatrix Φ x).mulVec d) = 0 := by
    rw [← empiricalInner_reconstructObs, hrec, empiricalInner_zero_left]
  have hd0 : d = 0 := (empiricalGramMatrix_quad_eq_zero_iff Φ x hGram d).mp hquad
  have hdi := congrFun hd0 i
  simpa only [d, hi, ↓reduceIte, Pi.zero_apply] using hdi

open scoped Matrix.Norms.Frobenius in
/-- Normalized intertwining residual $\|P F - G P\|_F / \|P\|_F$ (`\label{eq:CSA_outer}`). -/
noncomputable def csaIntertwiningRatio {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖P * F - G * P‖ / ‖P‖

open scoped Matrix.Norms.Frobenius in
theorem csaIntertwiningRatio_def {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    csaIntertwiningRatio F G P = ‖P * F - G * P‖ / ‖P‖ := by
  rfl

theorem csaIntertwiningRatio_nonneg {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ csaIntertwiningRatio F G P := by
  open scoped Matrix.Norms.Frobenius in
  rw [csaIntertwiningRatio_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Scale invariance of the normalized CSA residual: for $c \ne 0$, rescaling $P \mapsto c P$
leaves `csaIntertwiningRatio F G P` unchanged. -/
theorem csaIntertwiningRatio_smul {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) {c : ℝ} (hc : c ≠ 0) :
    csaIntertwiningRatio F G (c • P) = csaIntertwiningRatio F G P := by
  open scoped Matrix.Norms.Frobenius in
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hsub : (c • P) * F - G * (c • P) = c • (P * F - G * P) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [csaIntertwiningRatio_def, csaIntertwiningRatio_def, hsub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ habs]

/-- For a nonzero transfer matrix $P \ne 0$, the CSA intertwining ratio vanishes iff $P F = G P$. -/
theorem csaIntertwiningRatio_eq_zero_iff {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin m) ℝ} (hP : P ≠ 0) :
    csaIntertwiningRatio F G P = 0 ↔ P * F = G * P := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hP
  rw [csaIntertwiningRatio_def, div_eq_zero_iff, or_iff_left hnorm, norm_eq_zero, sub_eq_zero]

/-- Conjugacy-based Similarity Analysis (CSA) outer objective
$d_{\mathrm{CSA}}(F, G) = \inf_{\theta \in \Theta} \|P_\theta F - G P_\theta\|_F / \|P_\theta\|_F$
(`\label{eq:CSA_outer}`). -/
noncomputable def csaDistance {Θ : Type*} {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ⨅ θ : Θ, csaIntertwiningRatio F G (P θ)

theorem csaDistance_def {Θ : Type*} {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) :
    csaDistance F G P = ⨅ θ : Θ, csaIntertwiningRatio F G (P θ) := by
  rfl

/-- Agreement between the `⨅` and `sInf (Set.range ...)` formulations of `csaDistance`. -/
theorem csaDistance_eq_sInf_range {Θ : Type*} {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) :
    csaDistance F G P = sInf (Set.range fun θ ↦ csaIntertwiningRatio F G (P θ)) := by
  rfl

theorem csaDistance_nonneg {Θ : Type*} {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ csaDistance F G P :=
  Real.iInf_nonneg fun θ ↦ csaIntertwiningRatio_nonneg F G (P θ)

theorem csaDistance_le {Θ : Type*} {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ) :
    csaDistance F G P ≤ csaIntertwiningRatio F G (P θ) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun θ' ↦ csaIntertwiningRatio_nonneg F G (P θ')⟩ θ

theorem le_csaDistance {Θ : Type*} [Nonempty Θ] {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) {c : ℝ}
    (hc : ∀ θ : Θ, c ≤ csaIntertwiningRatio F G (P θ)) :
    c ≤ csaDistance F G P :=
  le_ciInf hc

/-- **Exact conjugacy recovery by CSA** (`\label{sec:CSA}`): if $\theta_0 \in \Theta$ conjugates
$f$ and $g$, the dictionaries $\Phi, \Psi$ carry exact Koopman matrices $F, G$ and exact pullback
matrix $P_0 \ne 0$, and the empirical Gram matrix $G_{\Phi,M}$ is invertible on the sample $x$,
then `empiricalTransferMatrix` recovers $P_{\theta_0} = P_0 \ne 0$, $P_0 F = G P_0$,
`csaIntertwiningRatio F G P₀ = 0`, and `csaDistance F G P = 0`. -/
theorem csaDistance_eq_zero_of_exact_conjugacy {Θ X Y : Type*} {m n M : ℕ}
    {f : X → X} {g : Y → Y} (h : Θ → X → Y) (θ₀ : Θ)
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (x : Fin M → X)
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin m) ℝ)
    (hconj : Function.Semiconj (h θ₀) f g)
    (hF : ∀ z, Φ (f z) = F *ᵥ Φ z)
    (hG : ∀ y, Ψ (g y) = G *ᵥ Ψ y)
    (hP₀ : ∀ z, Ψ (h θ₀ z) = P₀ *ᵥ Φ z)
    (hGram : IsUnit (empiricalGramMatrix Φ x).det)
    (hP₀_ne : P₀ ≠ 0) :
    let P : Θ → Matrix (Fin n) (Fin m) ℝ := fun θ ↦ empiricalTransferMatrix Φ Ψ (h θ) x
    P θ₀ = P₀ ∧
      P θ₀ ≠ 0 ∧
      P₀ * F = G * P₀ ∧
      csaIntertwiningRatio F G (P θ₀) = 0 ∧
      csaDistance F G P = 0 := by
  dsimp only
  have hPeq : empiricalTransferMatrix Φ Ψ (h θ₀) x = P₀ :=
    empiricalTransferMatrix_eq_of_mulVec Φ Ψ (h θ₀) x hGram fun ℓ ↦ hP₀ (x ℓ)
  have hspan : Submodule.span ℝ (Set.range Φ) = ⊤ :=
    span_range_eq_top_of_isUnit_det_empiricalGramMatrix Φ x hGram
  have hinter : P₀ * F = G * P₀ :=
    matrix_intertwining_eq Φ Ψ F G P₀ hconj hF hG hP₀ hspan
  have hratio : csaIntertwiningRatio F G (empiricalTransferMatrix Φ Ψ (h θ₀) x) = 0 := by
    rw [hPeq]
    exact (csaIntertwiningRatio_eq_zero_iff F G hP₀_ne).mpr hinter
  have hdist : csaDistance F G (fun θ ↦ empiricalTransferMatrix Φ Ψ (h θ) x) = 0 := by
    refine le_antisymm ?_ (csaDistance_nonneg F G _)
    exact (csaDistance_le F G (fun θ ↦ empiricalTransferMatrix Φ Ψ (h θ) x) θ₀).trans_eq hratio
  exact ⟨hPeq, hPeq.symm ▸ hP₀_ne, hinter, hratio, hdist⟩

/-- **CSA is not symmetric** (Section 6, `\label{sec:discussion}`): for a directional family of
invertible transfer matrices not closed under inversion, `csaDistance F G P = 0` while
`0 < csaDistance G F P`, so `csaDistance F G P ≠ csaDistance G F P`. -/
theorem exists_csaDistance_not_symm_finTwo :
    ∃ (F G : Matrix (Fin 2) (Fin 2) ℝ) (P : Unit → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ θ, IsUnit (P θ) ∧ P θ ≠ 0) ∧
      csaDistance F G P = 0 ∧
      0 < csaDistance G F P ∧
      csaDistance F G P ≠ csaDistance G F P := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 2]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 2]]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![0, 1]]
  let P : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ P₀
  have hunit : IsUnit P₀ := ⟨⟨P₀, Pinv,
    by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P₀, Pinv],
    by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P₀, Pinv]⟩, rfl⟩
  have hPne : P₀ ≠ 0 := fun h ↦ by simpa [P₀] using congrFun (congrFun h 0) 0
  have hPF : P₀ * F = G * P₀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P₀, F, G]; norm_num
  have hPG_ne : P₀ * G ≠ F * P₀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at h01
    simp [P₀, F, G] at h01
  have hFG0 : csaDistance F G P = 0 := by
    rw [csaDistance_def, ciInf_unique]
    exact (csaIntertwiningRatio_eq_zero_iff F G hPne).mpr hPF
  have hGF_pos : 0 < csaDistance G F P := by
    rw [csaDistance_def, ciInf_unique]
    have hne0 : csaIntertwiningRatio G F P₀ ≠ 0 :=
      mt (csaIntertwiningRatio_eq_zero_iff G F hPne).mp hPG_ne
    exact lt_of_le_of_ne (csaIntertwiningRatio_nonneg G F P₀) hne0.symm
  exact ⟨F, G, P, fun _ ↦ ⟨hunit, hPne⟩, hFG0, hGF_pos, by linarith⟩

/-- **CSA violates the triangle inequality** (Section 6, `\label{sec:discussion}`): for a family
of invertible transfer matrices $\{I_2, P_0\}$ not closed under composition,
`csaDistance F G P = 0` and `csaDistance G H P = 0`, yet `0 < csaDistance F H P`. -/
theorem exists_csaDistance_not_triangle_finTwo :
    ∃ (F G H : Matrix (Fin 2) (Fin 2) ℝ) (P : Bool → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ θ, IsUnit (P θ) ∧ P θ ≠ 0) ∧
      csaDistance F G P = 0 ∧
      csaDistance G H P = 0 ∧
      csaDistance F G P + csaDistance G H P < csaDistance F H P := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 2]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 2]]
  let H : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![0, 2]]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![0, 1]]
  let P : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦ if b then P₀ else 1
  have hP₀_unit : IsUnit P₀ := ⟨⟨P₀, Pinv,
    by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P₀, Pinv],
    by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P₀, Pinv]⟩, rfl⟩
  have hP_unit : ∀ b : Bool, IsUnit (P b) ∧ P b ≠ 0 := by
    intro b
    cases b
    · refine ⟨isUnit_one, fun h ↦ ?_⟩
      simpa [P] using congrFun (congrFun h 0) 0
    · refine ⟨hP₀_unit, fun h ↦ ?_⟩
      simpa [P, P₀] using congrFun (congrFun h 0) 0
  have hFG : P true * F = G * P true := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P, P₀, F, G]; norm_num
  have hGH : P true * G = H * P true := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P, P₀, G, H]
  have hFG0 : csaDistance F G P = 0 := le_antisymm
    ((csaDistance_le F G P true).trans_eq
      ((csaIntertwiningRatio_eq_zero_iff F G (hP_unit true).2).mpr hFG))
    (csaDistance_nonneg F G P)
  have hGH0 : csaDistance G H P = 0 := le_antisymm
    ((csaDistance_le G H P true).trans_eq
      ((csaIntertwiningRatio_eq_zero_iff G H (hP_unit true).2).mpr hGH))
    (csaDistance_nonneg G H P)
  have hFH_false : csaIntertwiningRatio F H (P false) ≠ 0 :=
    mt (csaIntertwiningRatio_eq_zero_iff F H (hP_unit false).2).mp fun h ↦ by
      have h01 := congrFun (congrFun h 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at h01
      simp [P, F, H] at h01
  have hFH_true : csaIntertwiningRatio F H (P true) ≠ 0 :=
    mt (csaIntertwiningRatio_eq_zero_iff F H (hP_unit true).2).mp fun h ↦ by
      have h01 := congrFun (congrFun h 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at h01
      simp [P, P₀, F, H] at h01
  have hpos_f : 0 < csaIntertwiningRatio F H (P false) :=
    lt_of_le_of_ne (csaIntertwiningRatio_nonneg F H (P false)) hFH_false.symm
  have hpos_t : 0 < csaIntertwiningRatio F H (P true) :=
    lt_of_le_of_ne (csaIntertwiningRatio_nonneg F H (P true)) hFH_true.symm
  have hFH_pos : 0 < csaDistance F H P := by
    refine lt_of_lt_of_le (lt_min hpos_f hpos_t) (le_csaDistance F H P fun b ↦ ?_)
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact ⟨F, G, H, P, hP_unit, hFG0, hGH0, by linarith⟩

/-- For any design matrix $A \in \mathbb{R}^{M \times m}$ and $\lambda > 0$, the ridge-regularized
Gram matrix $A^\top A + \lambda I_m$ is symmetric positive definite (`\label{eq:koopman_fit}`,
`\label{eq:P_regression}`, `\label{alg:CSA}`). -/
theorem posDef_transpose_mul_self_add_smul_one {M m : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  have hHerm : (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hA_nonneg : 0 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hx_pos : 0 < dotProduct x x := by
    refine lt_of_lt_of_le (mul_self_pos.mpr hi) ?_
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
  nlinarith

theorem isUnit_det_transpose_mul_self_add_smul_one {M m : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
  isUnit_iff_ne_zero.mpr (posDef_transpose_mul_self_add_smul_one A hlam).det_pos.ne'

theorem isUnit_transpose_mul_self_add_smul_one {M m : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_transpose_mul_self_add_smul_one A hlam)

/-- Closed-form ridge-regularized least-squares estimator
$(A^\top A + \lambda I_m)^{-1} A^\top B$ (`\label{eq:koopman_fit}`, `\label{eq:P_regression}`). -/
noncomputable def ridgeEstimator {M m n : ℕ} (lam : ℝ)
    (A : Matrix (Fin M) (Fin m) ℝ) (B : Matrix (Fin M) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (Aᵀ * A + lam • 1)⁻¹ * (Aᵀ * B)

theorem ridgeEstimator_def {M m n : ℕ} (lam : ℝ)
    (A : Matrix (Fin M) (Fin m) ℝ) (B : Matrix (Fin M) (Fin n) ℝ) :
    ridgeEstimator lam A B = (Aᵀ * A + lam • 1)⁻¹ * (Aᵀ * B) := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Ridge-regularized Frobenius least-squares objective
$\|A W - B\|_F^2 + \lambda \|W\|_F^2$ (`\label{eq:koopman_fit}`). -/
noncomputable def ridgeLoss {M m n : ℕ} (lam : ℝ)
    (A : Matrix (Fin M) (Fin m) ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A * W - B‖ ^ 2 + lam * ‖W‖ ^ 2

open scoped Matrix.Norms.Frobenius in
theorem ridgeLoss_def {M m n : ℕ} (lam : ℝ)
    (A : Matrix (Fin M) (Fin m) ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    ridgeLoss lam A B W = ‖A * W - B‖ ^ 2 + lam * ‖W‖ ^ 2 := by
  rfl

/-- Normal equations satisfied by `ridgeEstimator lam A B` for $\lambda > 0$. -/
theorem mul_ridgeEstimator_eq {M m n : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) * ridgeEstimator lam A B = Aᵀ * B := by
  rw [ridgeEstimator_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_transpose_mul_self_add_smul_one A hlam), Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
/-- Exact quadratic decomposition of `ridgeLoss` around `ridgeEstimator lam A B`. -/
theorem ridgeLoss_eq_add_sq {M m n : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    ridgeLoss lam A B W =
      ridgeLoss lam A B (ridgeEstimator lam A B) +
        ‖A * (W - ridgeEstimator lam A B)‖ ^ 2 +
        lam * ‖W - ridgeEstimator lam A B‖ ^ 2 := by
  set W₀ := ridgeEstimator lam A B
  set D := W - W₀
  set R := A * W₀ - B
  have hW : W = W₀ + D := by simp [D]
  have hAW : A * W - B = R + A * D := by rw [hW, Matrix.mul_add]; simp only [R]; abel
  have hnormeq : Aᵀ * R + lam • W₀ = 0 := by
    have hmul := mul_ridgeEstimator_eq A B hlam
    calc
      Aᵀ * (A * W₀ - B) + lam • W₀ =
          (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) * W₀ - Aᵀ * B := by
        rw [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc]
        abel
      _ = 0 := sub_eq_zero.mpr hmul
  have hcross : (Rᵀ * (A * D)).trace + lam * (W₀ᵀ * D).trace = 0 := by
    have h1 : (Rᵀ * (A * D)).trace = ((Aᵀ * R)ᵀ * D).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← Matrix.transpose_smul,
      ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.transpose_add, hnormeq,
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hcross' : ((A * D)ᵀ * R).trace + lam * (Dᵀ * W₀).trace = 0 := by
    have htr1 : ((A * D)ᵀ * R).trace = (Rᵀ * (A * D)).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have htr2 : (Dᵀ * W₀).trace = (W₀ᵀ * D).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr1, htr2, hcross]
  simp only [ridgeLoss_def, frobenius_norm_sq_eq_trace_transpose_mul_self]
  rw [hAW]
  conv_lhs => rw [hW]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  linarith

/-- For $\lambda > 0$, `ridgeEstimator lam A B` globally minimizes `ridgeLoss lam A B`. -/
theorem ridgeLoss_ridgeEstimator_le {M m n : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    ridgeLoss lam A B (ridgeEstimator lam A B) ≤ ridgeLoss lam A B W := by
  open scoped Matrix.Norms.Frobenius in
  rw [ridgeLoss_eq_add_sq A B hlam W]
  have h1 : 0 ≤ ‖A * (W - ridgeEstimator lam A B)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * ‖W - ridgeEstimator lam A B‖ ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- For $\lambda > 0$, `ridgeEstimator lam A B` is the **unique** global minimizer of
`ridgeLoss lam A B`. -/
theorem ridgeLoss_eq_ridgeEstimator_iff {M m n : ℕ} (A : Matrix (Fin M) (Fin m) ℝ)
    (B : Matrix (Fin M) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    ridgeLoss lam A B W = ridgeLoss lam A B (ridgeEstimator lam A B) ↔
      W = ridgeEstimator lam A B := by
  open scoped Matrix.Norms.Frobenius in
  constructor
  · intro heq
    rw [ridgeLoss_eq_add_sq A B hlam W] at heq
    have hA_sq : 0 ≤ ‖A * (W - ridgeEstimator lam A B)‖ ^ 2 := sq_nonneg _
    have hW_sq : 0 ≤ ‖W - ridgeEstimator lam A B‖ ^ 2 := sq_nonneg _
    have hzero : ‖W - ridgeEstimator lam A B‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl
    rfl

/-- As $\lambda \to 0^+$, `ridgeEstimator lam A B` converges to the unregularized OLS estimator
$(A^\top A)^{-1} A^\top B$ whenever $A^\top A$ is invertible. -/
theorem tendsto_ridgeEstimator_nhdsWithin_zero {M m n : ℕ}
    (A : Matrix (Fin M) (Fin m) ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (hdet : IsUnit (Aᵀ * A).det) :
    Tendsto (fun lam : ℝ ↦ ridgeEstimator lam A B) (𝓝[>] 0)
      (𝓝 ((Aᵀ * A)⁻¹ * (Aᵀ * B))) := by
  have hcont_gram : Continuous (fun lam : ℝ ↦ Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hinv_at : ContinuousAt Inv.inv (Aᵀ * A) := by
    refine continuousAt_matrix_inv (Aᵀ * A) ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  have hgram0 : Aᵀ * A + (0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) = Aᵀ * A := by simp
  have htend_inv :
      Tendsto (fun lam : ℝ ↦ (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) (𝓝 0)
        (𝓝 (Aᵀ * A)⁻¹) := by
    have h0 : Tendsto (fun lam : ℝ ↦ Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) (𝓝 0)
        (𝓝 (Aᵀ * A)) := by
      simpa [hgram0] using hcont_gram.tendsto 0
    exact hinv_at.tendsto.comp h0
  have htend_mul :
      Tendsto (fun lam : ℝ ↦ ridgeEstimator lam A B) (𝓝 0) (𝓝 ((Aᵀ * A)⁻¹ * (Aᵀ * B))) :=
    (continuous_id.matrix_mul continuous_const).tendsto _ |>.comp htend_inv
  exact tendsto_nhdsWithin_of_tendsto_nhds htend_mul

/-- Precomputed CSA regression operator $R = (\Phi_1^\top \Phi_1 + \lambda I_m)^{-1}\Phi_1^\top$
in Algorithm 1 (`\label{alg:CSA}`, line 3). -/
noncomputable def csaRegressionOp {M m : ℕ} (lam : ℝ) (Φ₁ : Matrix (Fin M) (Fin m) ℝ) :
    Matrix (Fin m) (Fin M) ℝ :=
  (Φ₁ᵀ * Φ₁ + lam • 1)⁻¹ * Φ₁ᵀ

theorem csaRegressionOp_def {M m : ℕ} (lam : ℝ) (Φ₁ : Matrix (Fin M) (Fin m) ℝ) :
    csaRegressionOp lam Φ₁ = (Φ₁ᵀ * Φ₁ + lam • 1)⁻¹ * Φ₁ᵀ := by
  rfl

/-- Algorithm 1 transfer matrix $P_\theta = (R \Phi_2)^\top \in \mathbb{R}^{n \times m}$
(`\label{alg:CSA}`, line 6; `\label{eq:P_regression}`). -/
noncomputable def csaAlgTransferMatrix {M m n : ℕ} (lam : ℝ)
    (Φ₁ : Matrix (Fin M) (Fin m) ℝ) (Φ₂ : Matrix (Fin M) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (csaRegressionOp lam Φ₁ * Φ₂)ᵀ

theorem csaAlgTransferMatrix_def {M m n : ℕ} (lam : ℝ)
    (Φ₁ : Matrix (Fin M) (Fin m) ℝ) (Φ₂ : Matrix (Fin M) (Fin n) ℝ) :
    csaAlgTransferMatrix lam Φ₁ Φ₂ = (csaRegressionOp lam Φ₁ * Φ₂)ᵀ := by
  rfl

/-- The Algorithm 1 transfer matrix $(R \Phi_2)^\top$ equals `(ridgeEstimator lam Φ₁ Φ₂)ᵀ`. -/
theorem csaAlgTransferMatrix_eq_ridgeEstimator_transpose {M m n : ℕ} (lam : ℝ)
    (Φ₁ : Matrix (Fin M) (Fin m) ℝ) (Φ₂ : Matrix (Fin M) (Fin n) ℝ) :
    csaAlgTransferMatrix lam Φ₁ Φ₂ = (ridgeEstimator lam Φ₁ Φ₂)ᵀ := by
  rw [csaAlgTransferMatrix_def, csaRegressionOp_def, ridgeEstimator_def, Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- Squared intertwining objective $\|P F - G P\|_F^2 / \|P\|_F^2$ evaluated inside
`\Function{Objective}{\theta}` of Algorithm 1 (`\label{alg:CSA}`, line 7). -/
noncomputable def csaSquaredObjective {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖P * F - G * P‖ ^ 2 / ‖P‖ ^ 2

open scoped Matrix.Norms.Frobenius in
theorem csaSquaredObjective_def {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    csaSquaredObjective F G P = ‖P * F - G * P‖ ^ 2 / ‖P‖ ^ 2 := by
  rfl

/-- Taking the square root in Algorithm 1 line 11 recovers `csaIntertwiningRatio`:
$\sqrt{\|P F - G P\|_F^2 / \|P\|_F^2} = \|P F - G P\|_F / \|P\|_F$. -/
@[simp]
theorem sqrt_csaSquaredObjective {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    Real.sqrt (csaSquaredObjective F G P) = csaIntertwiningRatio F G P := by
  open scoped Matrix.Norms.Frobenius in
  rw [csaSquaredObjective_def, csaIntertwiningRatio_def, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Coarse grid minimizer $\theta_{\mathrm{coarse}} = \arg\min_{j} \mathrm{obj}(\theta_j)$ in
Algorithm 1 (`\label{alg:CSA}`, lines 9–10). -/
noncomputable def csaCoarseSelect {Θ : Type*} {L : ℕ}
    (obj : Θ → ℝ) (grid : Fin (L + 1) → Θ) : Θ :=
  grid (Finset.exists_min_image Finset.univ (fun j ↦ obj (grid j)) Finset.univ_nonempty).choose

theorem csaCoarseSelect_le {Θ : Type*} {L : ℕ}
    (obj : Θ → ℝ) (grid : Fin (L + 1) → Θ) (j : Fin (L + 1)) :
    obj (csaCoarseSelect obj grid) ≤ obj (grid j) :=
  (Finset.exists_min_image Finset.univ (fun k ↦ obj (grid k)) Finset.univ_nonempty).choose_spec.2
    j (Finset.mem_univ j)

/-- Single local window refinement update in Algorithm 1 (`\label{alg:CSA}`, line 11): updates
the incumbent iff the candidate strictly improves the objective. -/
noncomputable def csaRefineStep {Θ : Type*} (obj : Θ → ℝ) (θ_cur θ_cand : Θ) : Θ := by
  classical
  exact if obj θ_cand < obj θ_cur then θ_cand else θ_cur

theorem csaRefineStep_le_left {Θ : Type*} (obj : Θ → ℝ) (θ_cur θ_cand : Θ) :
    obj (csaRefineStep obj θ_cur θ_cand) ≤ obj θ_cur := by
  classical
  rw [csaRefineStep]
  split_ifs with h
  · exact h.le
  · exact le_rfl

theorem csaRefineStep_le_right {Θ : Type*} (obj : Θ → ℝ) (θ_cur θ_cand : Θ) :
    obj (csaRefineStep obj θ_cur θ_cand) ≤ obj θ_cand := by
  classical
  rw [csaRefineStep]
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp h

/-- Multi-window refinement fold over local refinement candidates in Algorithm 1. -/
noncomputable def csaRefineList {Θ : Type*} (obj : Θ → ℝ) (θ_coarse : Θ) (cands : List Θ) : Θ :=
  cands.foldl (csaRefineStep obj) θ_coarse

theorem csaRefineList_def {Θ : Type*} (obj : Θ → ℝ) (θ_coarse : Θ) (cands : List Θ) :
    csaRefineList obj θ_coarse cands = cands.foldl (csaRefineStep obj) θ_coarse := by
  rfl

/-- Monotonic decrease under local refinement (`\label{alg:CSA}`):
$\mathrm{obj}(\theta_{\mathrm{refined}}) \le \mathrm{obj}(\theta_{\mathrm{coarse}})$. -/
theorem csaRefineList_le_init {Θ : Type*} (obj : Θ → ℝ) (θ_coarse : Θ) (cands : List Θ) :
    obj (csaRefineList obj θ_coarse cands) ≤ obj θ_coarse := by
  induction cands generalizing θ_coarse with
  | nil => exact le_rfl
  | cons c cs ih =>
    exact (ih (csaRefineStep obj θ_coarse c)).trans (csaRefineStep_le_left obj θ_coarse c)

/-- Algorithm 1 output bound: the square-root refined objective upper-bounds `csaDistance` and is
at most the square-root coarse-grid minimum. -/
theorem csaDistance_le_sqrt_refined_le_coarse {Θ : Type*} {m n L : ℕ}
    (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (P : Θ → Matrix (Fin n) (Fin m) ℝ) (grid : Fin (L + 1) → Θ) (cands : List Θ) :
    let obj : Θ → ℝ := fun θ ↦ csaSquaredObjective F G (P θ)
    let θ_coarse := csaCoarseSelect obj grid
    let θ_refined := csaRefineList obj θ_coarse cands
    csaDistance F G P ≤ Real.sqrt (obj θ_refined) ∧
      Real.sqrt (obj θ_refined) ≤ Real.sqrt (obj θ_coarse) := by
  dsimp only
  set obj : Θ → ℝ := fun θ ↦ csaSquaredObjective F G (P θ)
  set θ_coarse := csaCoarseSelect obj grid
  set θ_refined := csaRefineList obj θ_coarse cands
  refine ⟨?_, Real.sqrt_le_sqrt (csaRefineList_le_init obj θ_coarse cands)⟩
  simpa only [obj, sqrt_csaSquaredObjective] using csaDistance_le F G P θ_refined

end CSA

end Papers.arxiv_2607_04493
