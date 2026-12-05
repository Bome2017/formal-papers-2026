module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.Analysis.Matrix.Normed

/-!
# Relation-Matrix Sup-Norm and Extended Bottleneck Matching

This module formalizes the elementwise supremum distance on finite relation matrices and the
extended $L^\infty$ bottleneck matching predicate used for stability of Morse and Conley-enriched
persistence diagrams:

1. Elementwise supremum distance `Papers.arxiv_2603_00677.relMatrixSupDist` on finite relation
   matrices $W, W' \in \mathrm{Matrix}\,V\,V\,\mathbb{R}$, identified with $\|W - W'\|$ under
   `Matrix.Norms.Elementwise` and with the finite supremum over $V \times V$ on nonempty vertex
   sets, together with a concrete `Fin 2` perturbation witness
   `Papers.arxiv_2603_00677.relMatrixSupDist_fin_two_eq_quarter`.
2. Extended persistence diagram points `Papers.arxiv_2603_00677.ExtendedDiagramPoint` covering
   finite pairs $(b, d)$ together with upward-infinite rays $(+\infty, d)$ and downward-infinite
   rays $(b, -\infty)$, and the extended $L^\infty$ bottleneck matching predicate
   `Papers.arxiv_2603_00677.IsExtendedBottleneckMatched` with its metric-like laws, embedding
   compatibility via `Papers.arxiv_2603_00677.ExtendedDiagramPoint.ofPair`, self-indexed
   stability, and label-preserving fibered stability bounds.

## Main declarations

- `Papers.arxiv_2603_00677.relMatrixSupDist`,
  `Papers.arxiv_2603_00677.relMatrixSupDist_eq_norm`,
  `Papers.arxiv_2603_00677.matrix_sub_norm_le_iff`,
  `Papers.arxiv_2603_00677.matrix_sub_norm_eq_sup'`,
  `Papers.arxiv_2603_00677.relMatrixSupDist_le_iff`,
  `Papers.arxiv_2603_00677.relMatrixSupDist_eq_sup'`,
  `Papers.arxiv_2603_00677.relMatrixSupDist_fin_two_eq_quarter`: elementwise supremum distance
  between finite relation matrices, entrywise characterizations, and `Fin 2` witness.
- `Papers.arxiv_2603_00677.ExtendedDiagramPoint`,
  `Papers.arxiv_2603_00677.ExtendedDiagramPoint.ofPair`,
  `Papers.arxiv_2603_00677.ExtendedDiagramPoint.IsPairMatched`,
  `Papers.arxiv_2603_00677.ExtendedDiagramPoint.IsDiagMatched`: extended persistence diagram
  points and pointwise extended $L^\infty$ matching predicates.
- `Papers.arxiv_2603_00677.IsExtendedBottleneckMatched`,
  `Papers.arxiv_2603_00677.isExtendedBottleneckMatched_iff`,
  `Papers.arxiv_2603_00677.IsExtendedBottleneckMatched.refl`,
  `Papers.arxiv_2603_00677.IsExtendedBottleneckMatched.symm`,
  `Papers.arxiv_2603_00677.IsExtendedBottleneckMatched.trans`,
  `Papers.arxiv_2603_00677.isExtendedBottleneckMatched_ofPair_iff`,
  `Papers.arxiv_2603_00677.isExtendedBottleneckMatched_of_self_or_diag`,
  `Papers.arxiv_2603_00677.isExtendedBottleneckMatched_fiber_of_diag_or_self`, and
`Papers.arxiv_2603_00677.exists_pequiv_isExtendedBottleneckMatched_and_label_eq_of_diag_or_self`
  (extended $L^\infty$ bottleneck matching, metric laws, and label-preserving fibered bounds).

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- `\label{sec:stability}` (preliminaries and metrics, lines 2006--2037):
  `Papers.arxiv_2603_00677.relMatrixSupDist`,
  `Papers.arxiv_2603_00677.relMatrixSupDist_eq_norm`,
  `Papers.arxiv_2603_00677.matrix_sub_norm_le_iff`,
  `Papers.arxiv_2603_00677.abs_sub_apply_le_of_matrix_sub_norm_le`,
  `Papers.arxiv_2603_00677.nonneg_of_matrix_sub_norm_le`,
  `Papers.arxiv_2603_00677.matrix_sub_norm_eq_sup'`,
  `Papers.arxiv_2603_00677.ExtendedDiagramPoint`,
  `Papers.arxiv_2603_00677.IsExtendedBottleneckMatched`.
- `\label{sec:stability-morse}`, `\label{cor:conley_stability}`
  (extended bottleneck matching and label-fibered bounds, lines 2174--2298):
  `Papers.arxiv_2603_00677.isExtendedBottleneckMatched_of_self_or_diag`,
  `Papers.arxiv_2603_00677.isExtendedBottleneckMatched_fiber_of_diag_or_self`, and
`Papers.arxiv_2603_00677.exists_pequiv_isExtendedBottleneckMatched_and_label_eq_of_diag_or_self`
  (extended matching and label-preserving fibered witnesses).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00677

open AlgebraicTopology

/-! ### 1. Sup-norm between finite relation matrices -/

section RelationMatrixSupNorm

open scoped Matrix.Norms.Elementwise

variable {V : Type*} [Fintype V]

/-- Elementwise supremum distance $\|W - W'\|_\infty = \sup_{i, j \in V} |W_{i,j} - W'_{i,j}|$
between finite relation matrices $W, W' \in \mathrm{Matrix}\,V\,V\,\mathbb{R}$ (`0` when $V$ is
empty). -/
noncomputable def relMatrixSupDist (W W' : Matrix V V ℝ) : ℝ :=
  ‖W - W'‖

/-- Definitional unfolding of `relMatrixSupDist` as the elementwise matrix norm `‖W - W'‖`. -/
lemma relMatrixSupDist_def (W W' : Matrix V V ℝ) : relMatrixSupDist W W' = ‖W - W'‖ := by rfl

/-- Identification of `relMatrixSupDist W W'` with `‖W - W'‖` under `Matrix.Norms.Elementwise`. -/
@[simp, grind =]
theorem relMatrixSupDist_eq_norm (W W' : Matrix V V ℝ) :
    relMatrixSupDist W W' = ‖W - W'‖ := by rfl

/-- Any upper bound $\varepsilon$ on $\|W - W'\|$ under `Matrix.Norms.Elementwise` is
nonnegative. -/
theorem nonneg_of_matrix_sub_norm_le {W W' : Matrix V V ℝ} {ε : ℝ} (h : ‖W - W'‖ ≤ ε) :
    0 ≤ ε :=
  (norm_nonneg (W - W')).trans h

/-- Entrywise perturbation bound $|W_{i,j} - W'_{i,j}| \le \varepsilon$ from $\|W - W'\| \le
\varepsilon$ under `Matrix.Norms.Elementwise`. -/
theorem abs_sub_apply_le_of_matrix_sub_norm_le {W W' : Matrix V V ℝ} {ε : ℝ}
    (h : ‖W - W'‖ ≤ ε) (i j : V) :
    |W i j - W' i j| ≤ ε := by
  simpa [Matrix.sub_apply, Real.norm_eq_abs] using
    (Matrix.norm_apply_le_norm (W - W') (i := i) (j := j)).trans h

/-- Exact entrywise characterization of $\|W - W'\| \le \varepsilon$ under
`Matrix.Norms.Elementwise` across all finite vertex types $V$ (including empty $V$). -/
@[local grind =]
theorem matrix_sub_norm_le_iff (W W' : Matrix V V ℝ) (ε : ℝ) :
    ‖W - W'‖ ≤ ε ↔ 0 ≤ ε ∧ ∀ i j : V, |W i j - W' i j| ≤ ε :=
  ⟨fun h ↦ ⟨nonneg_of_matrix_sub_norm_le h, abs_sub_apply_le_of_matrix_sub_norm_le h⟩,
    fun ⟨hε, h⟩ ↦ (Matrix.norm_le_iff hε).mpr fun i j ↦ by
      simpa [Matrix.sub_apply, Real.norm_eq_abs] using h i j⟩

/-- On a nonempty finite vertex set $V$, the elementwise matrix norm $\|W - W'\|$ equals the
finite supremum $\sup_{(i, j) \in V \times V} |W_{i,j} - W'_{i,j}|$. -/
theorem matrix_sub_norm_eq_sup' [Nonempty V] (W W' : Matrix V V ℝ) :
    ‖W - W'‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun p : V × V ↦ |W p.1 p.2 - W' p.1 p.2|) := by
  let S := Finset.univ.sup' Finset.univ_nonempty (fun p : V × V ↦ |W p.1 p.2 - W' p.1 p.2|)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS0 : 0 ≤ S :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun p : V × V ↦ |W p.1 p.2 - W' p.1 p.2|) (Finset.mem_univ (v₀, v₀)))
  refine le_antisymm ?_ ?_
  · exact (matrix_sub_norm_le_iff W W' S).mpr ⟨hS0, fun i j ↦
      Finset.le_sup' (fun p : V × V ↦ |W p.1 p.2 - W' p.1 p.2|) (Finset.mem_univ (i, j))⟩
  · exact (Finset.sup'_le_iff _ _).mpr fun p _ ↦
      abs_sub_apply_le_of_matrix_sub_norm_le le_rfl p.1 p.2

/-- Exact entrywise characterization of `relMatrixSupDist W W' ≤ ε`. -/
@[grind =]
theorem relMatrixSupDist_le_iff (W W' : Matrix V V ℝ) (ε : ℝ) :
    relMatrixSupDist W W' ≤ ε ↔ 0 ≤ ε ∧ ∀ i j : V, |W i j - W' i j| ≤ ε :=
  matrix_sub_norm_le_iff W W' ε

/-- Nonnegativity of `relMatrixSupDist`. -/
lemma relMatrixSupDist_nonneg (W W' : Matrix V V ℝ) : 0 ≤ relMatrixSupDist W W' :=
  norm_nonneg (W - W')

/-- Reflexivity of `relMatrixSupDist`. -/
lemma relMatrixSupDist_self (W : Matrix V V ℝ) : relMatrixSupDist W W = 0 := by
  simp

/-- Symmetry of `relMatrixSupDist`. -/
lemma relMatrixSupDist_comm (W W' : Matrix V V ℝ) :
    relMatrixSupDist W W' = relMatrixSupDist W' W := by
  simp [norm_sub_rev]

/-- Triangle inequality for `relMatrixSupDist`. -/
lemma relMatrixSupDist_triangle (W₁ W₂ W₃ : Matrix V V ℝ) :
    relMatrixSupDist W₁ W₃ ≤ relMatrixSupDist W₁ W₂ + relMatrixSupDist W₂ W₃ := by
  simpa using norm_sub_le_norm_sub_add_norm_sub W₁ W₂ W₃

/-- Entrywise bound $|W_{i,j} - W'_{i,j}| \le \mathrm{relMatrixSupDist}(W, W')$. -/
lemma abs_sub_apply_le_relMatrixSupDist (W W' : Matrix V V ℝ) (i j : V) :
    |W i j - W' i j| ≤ relMatrixSupDist W W' :=
  abs_sub_apply_le_of_matrix_sub_norm_le le_rfl i j

/-- On a nonempty finite vertex set $V$, `relMatrixSupDist W W'` equals the finite supremum of
$|W_{i,j} - W'_{i,j}|$ over $V \times V$. -/
theorem relMatrixSupDist_eq_sup' [Nonempty V] (W W' : Matrix V V ℝ) :
    relMatrixSupDist W W' =
      Finset.univ.sup' Finset.univ_nonempty (fun p : V × V ↦ |W p.1 p.2 - W' p.1 p.2|) :=
  matrix_sub_norm_eq_sup' W W'

end RelationMatrixSupNorm

/-- Concrete relation-matrix perturbation witness on `Fin 2` verifying `relMatrixSupDist` is
non-degenerate and positive on distinct matrices. -/
theorem relMatrixSupDist_fin_two_eq_quarter :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let W' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 3 / 4
    relMatrixSupDist W W' = 1 / 4 ∧ relMatrixSupDist W W' ≠ 0 := by
  intro W W'
  have heq : relMatrixSupDist W W' = 1 / 4 := by
    apply le_antisymm
    · rw [relMatrixSupDist_le_iff]
      refine ⟨by norm_num, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num [W, W']
    · have h01 := abs_sub_apply_le_relMatrixSupDist W W' 0 1
      norm_num [W, W'] at h01
      exact h01
  exact ⟨heq, by linarith⟩

/-! ### 2. Extended persistence diagram points and extended $L^\infty$ bottleneck matching -/

section ExtendedBottleneck

private def partialRefl {ι : Type*} (P : ι → Prop) [DecidablePred P] : ι ≃. ι where
  toFun i := if P i then some i else none
  invFun j := if P j then some j else none
  inv i j := by
    split_ifs with hpj hpi hpi' <;> simp only [Option.some.injEq, iff_false, false_iff]
    · exact eq_comm
    · rintro rfl; exact hpi hpj
    · rintro rfl; exact hpj hpi'

/-- Extended persistence diagram point in
$\mathbb{R}^2 \cup \{(+\infty, d) \mid d \in \mathbb{R}\} \cup
\{(b, -\infty) \mid b \in \mathbb{R}\}$, covering finite birth-death pairs $(b, d)$,
upward-infinite rays $(+\infty, d)$, and downward-infinite rays $(b, -\infty)$. -/
inductive ExtendedDiagramPoint : Type
  /-- Finite birth-death pair $(b, d) \in \mathbb{R} \times \mathbb{R}$. -/
  | finite (b d : ℝ) : ExtendedDiagramPoint
  /-- Upward-infinite persistence point $(+\infty, d)$ with finite lower endpoint $d \in
  \mathbb{R}$. -/
  | birthInf (d : ℝ) : ExtendedDiagramPoint
  /-- Downward-infinite persistence point $(b, -\infty)$ with finite upper endpoint $b \in
  \mathbb{R}$. -/
  | deathNegInf (b : ℝ) : ExtendedDiagramPoint

namespace ExtendedDiagramPoint

/-- Canonical embedding of a finite planar point $p = (b, d) \in \mathbb{R} \times \mathbb{R}$ as
`ExtendedDiagramPoint.finite p.1 p.2`. -/
def ofPair (p : ℝ × ℝ) : ExtendedDiagramPoint :=
  .finite p.1 p.2

/-- Definitional unfolding of `ExtendedDiagramPoint.ofPair`. -/
lemma ofPair_def (p : ℝ × ℝ) : ofPair p = .finite p.1 p.2 := by rfl

/-- Pointwise extended $L^\infty$ $\delta$-matching predicate between two `ExtendedDiagramPoint`s:
`finite` points match via planar $L^\infty$ `dist`, `birthInf` points match via $|d_1 - d_2| \le
\delta$, and `deathNegInf` points match via $|b_1 - b_2| \le \delta$. -/
def IsPairMatched (p q : ExtendedDiagramPoint) (δ : ℝ) : Prop :=
  match p, q with
  | .finite b₁ d₁, .finite b₂ d₂ => dist (b₁, d₁) (b₂, d₂) ≤ δ
  | .birthInf d₁, .birthInf d₂ => |d₁ - d₂| ≤ δ
  | .deathNegInf b₁, .deathNegInf b₂ => |b₁ - b₂| ≤ δ
  | _, _ => False

/-- Definitional unfolding of `ExtendedDiagramPoint.IsPairMatched`. -/
lemma isPairMatched_def (p q : ExtendedDiagramPoint) (δ : ℝ) :
    p.IsPairMatched q δ =
      match p, q with
      | .finite b₁ d₁, .finite b₂ d₂ => dist (b₁, d₁) (b₂, d₂) ≤ δ
      | .birthInf d₁, .birthInf d₂ => |d₁ - d₂| ≤ δ
      | .deathNegInf b₁, .deathNegInf b₂ => |b₁ - b₂| ≤ δ
      | _, _ => False := by rfl

@[simp, grind =]
lemma isPairMatched_finite_finite (b₁ d₁ b₂ d₂ δ : ℝ) :
    (finite b₁ d₁).IsPairMatched (finite b₂ d₂) δ ↔ dist (b₁, d₁) (b₂, d₂) ≤ δ := Iff.rfl

@[simp, grind =]
lemma isPairMatched_birthInf_birthInf (d₁ d₂ δ : ℝ) :
    (birthInf d₁).IsPairMatched (birthInf d₂) δ ↔ |d₁ - d₂| ≤ δ := Iff.rfl

@[simp, grind =]
lemma isPairMatched_deathNegInf_deathNegInf (b₁ b₂ δ : ℝ) :
    (deathNegInf b₁).IsPairMatched (deathNegInf b₂) δ ↔ |b₁ - b₂| ≤ δ := Iff.rfl

@[simp, grind =]
lemma isPairMatched_finite_birthInf (b₁ d₁ d₂ δ : ℝ) :
    (finite b₁ d₁).IsPairMatched (birthInf d₂) δ ↔ False := Iff.rfl

@[simp, grind =]
lemma isPairMatched_finite_deathNegInf (b₁ d₁ b₂ δ : ℝ) :
    (finite b₁ d₁).IsPairMatched (deathNegInf b₂) δ ↔ False := Iff.rfl

@[simp, grind =]
lemma isPairMatched_birthInf_finite (d₁ b₂ d₂ δ : ℝ) :
    (birthInf d₁).IsPairMatched (finite b₂ d₂) δ ↔ False := Iff.rfl

@[simp, grind =]
lemma isPairMatched_birthInf_deathNegInf (d₁ b₂ δ : ℝ) :
    (birthInf d₁).IsPairMatched (deathNegInf b₂) δ ↔ False := Iff.rfl

@[simp, grind =]
lemma isPairMatched_deathNegInf_finite (b₁ b₂ d₂ δ : ℝ) :
    (deathNegInf b₁).IsPairMatched (finite b₂ d₂) δ ↔ False := Iff.rfl

@[simp, grind =]
lemma isPairMatched_deathNegInf_birthInf (b₁ d₂ δ : ℝ) :
    (deathNegInf b₁).IsPairMatched (birthInf d₂) δ ↔ False := Iff.rfl

/-- Diagonal $L^\infty$ $\delta$-matching predicate on `ExtendedDiagramPoint`: a finite point
$(b, d)$ matches the diagonal within $\delta$ when
$\mathrm{dist}((b, d), \pi_\Delta(b, d)) \le \delta$, whereas infinite points never match the
finite diagonal at finite cost. -/
def IsDiagMatched (p : ExtendedDiagramPoint) (δ : ℝ) : Prop :=
  match p with
  | .finite b d => dist (b, d) (diagonalProj (b, d)) ≤ δ
  | .birthInf _ => False
  | .deathNegInf _ => False

/-- Definitional unfolding of `ExtendedDiagramPoint.IsDiagMatched`. -/
lemma isDiagMatched_def (p : ExtendedDiagramPoint) (δ : ℝ) :
    p.IsDiagMatched δ =
      match p with
      | .finite b d => dist (b, d) (diagonalProj (b, d)) ≤ δ
      | .birthInf _ => False
      | .deathNegInf _ => False := by rfl

@[simp, grind =]
lemma isDiagMatched_finite (b d δ : ℝ) :
    (finite b d).IsDiagMatched δ ↔ dist (b, d) (diagonalProj (b, d)) ≤ δ := Iff.rfl

@[simp, grind =]
lemma isDiagMatched_birthInf (d δ : ℝ) : (birthInf d).IsDiagMatched δ ↔ False := Iff.rfl

@[simp, grind =]
lemma isDiagMatched_deathNegInf (b δ : ℝ) : (deathNegInf b).IsDiagMatched δ ↔ False := Iff.rfl

lemma IsPairMatched.refl (p : ExtendedDiagramPoint) : p.IsPairMatched p 0 := by
  cases p <;> simp

lemma IsPairMatched.symm {p q : ExtendedDiagramPoint} {δ : ℝ} (h : p.IsPairMatched q δ) :
    q.IsPairMatched p δ :=
  match p, q, h with
  | .finite b₁ d₁, .finite b₂ d₂, h => by change dist (b₂, d₂) (b₁, d₁) ≤ δ; rwa [dist_comm]
  | .birthInf d₁, .birthInf d₂, h => by change |d₂ - d₁| ≤ δ; rwa [abs_sub_comm]
  | .deathNegInf b₁, .deathNegInf b₂, h => by change |b₂ - b₁| ≤ δ; rwa [abs_sub_comm]

lemma IsPairMatched.trans {p q r : ExtendedDiagramPoint} {δ₁ δ₂ : ℝ}
    (hpq : p.IsPairMatched q δ₁) (hqr : q.IsPairMatched r δ₂) :
    p.IsPairMatched r (δ₁ + δ₂) :=
  match p, q, r, hpq, hqr with
  | .finite _ _, .finite _ _, .finite _ _, hpq, hqr =>
    (dist_triangle _ _ _).trans (add_le_add hpq hqr)
  | .birthInf _, .birthInf _, .birthInf _, hpq, hqr =>
    (abs_sub_le _ _ _).trans (add_le_add hpq hqr)
  | .deathNegInf _, .deathNegInf _, .deathNegInf _, hpq, hqr =>
    (abs_sub_le _ _ _).trans (add_le_add hpq hqr)

lemma IsPairMatched.mono {p q : ExtendedDiagramPoint} {δ₁ δ₂ : ℝ}
    (h : p.IsPairMatched q δ₁) (hδ : δ₁ ≤ δ₂) : p.IsPairMatched q δ₂ :=
  match p, q, h with
  | .finite _ _, .finite _ _, h => le_trans h hδ
  | .birthInf _, .birthInf _, h => le_trans h hδ
  | .deathNegInf _, .deathNegInf _, h => le_trans h hδ

lemma IsDiagMatched.mono {p : ExtendedDiagramPoint} {δ₁ δ₂ : ℝ}
    (h : p.IsDiagMatched δ₁) (hδ : δ₁ ≤ δ₂) : p.IsDiagMatched δ₂ :=
  match p, h with
  | .finite _ _, h => le_trans h hδ

lemma IsPairMatched.isDiagMatched_add {p q : ExtendedDiagramPoint} {δ₁ δ₂ : ℝ}
    (hpq : p.IsPairMatched q δ₁) (hq : q.IsDiagMatched δ₂) :
    p.IsDiagMatched (δ₁ + δ₂) :=
  match p, q, hpq, hq with
  | .finite b₁ d₁, .finite b₂ d₂, hpq, hq => by
    simp only [isPairMatched_finite_finite, isDiagMatched_finite] at hpq hq ⊢
    linarith [dist_diagonalProj_le_of_mem_diagonal (b₁, d₁)
      (diagonalProj_mem_diagonal (b₂, d₂)),
      dist_triangle (b₁, d₁) (b₂, d₂) (diagonalProj (b₂, d₂)), hpq, hq]

end ExtendedDiagramPoint

variable {ι ι₁ ι₂ ι₃ : Type*}

/-- Extended diagonal-padded $L^\infty$ bottleneck $\delta$-matching between extended persistence
diagrams $D_1 : \iota_1 \to \mathrm{ExtendedDiagramPoint}$ and
$D_2 : \iota_2 \to \mathrm{ExtendedDiagramPoint}$ via a partial equivalence
$m : \iota_1 \simeq. \iota_2$. -/
def IsExtendedBottleneckMatched
    (D₁ : ι₁ → ExtendedDiagramPoint) (D₂ : ι₂ → ExtendedDiagramPoint) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∃ m : ι₁ ≃. ι₂,
    (∀ i j, m i = some j → (D₁ i).IsPairMatched (D₂ j) δ) ∧
    (∀ i, m i = none → (D₁ i).IsDiagMatched δ) ∧
    (∀ j, m.symm j = none → (D₂ j).IsDiagMatched δ)

/-- Unfolding characterization of `IsExtendedBottleneckMatched`. -/
@[grind =]
lemma isExtendedBottleneckMatched_iff
    (D₁ : ι₁ → ExtendedDiagramPoint) (D₂ : ι₂ → ExtendedDiagramPoint) (δ : ℝ) :
    IsExtendedBottleneckMatched D₁ D₂ δ ↔
      0 ≤ δ ∧ ∃ m : ι₁ ≃. ι₂,
        (∀ i j, m i = some j → (D₁ i).IsPairMatched (D₂ j) δ) ∧
        (∀ i, m i = none → (D₁ i).IsDiagMatched δ) ∧
        (∀ j, m.symm j = none → (D₂ j).IsDiagMatched δ) := Iff.rfl

/-- Nonnegativity of any extended bottleneck matching threshold. -/
lemma IsExtendedBottleneckMatched.nonneg
    {D₁ : ι₁ → ExtendedDiagramPoint} {D₂ : ι₂ → ExtendedDiagramPoint} {δ : ℝ}
    (h : IsExtendedBottleneckMatched D₁ D₂ δ) : 0 ≤ δ := h.1

/-- Reflexivity of `IsExtendedBottleneckMatched` at threshold $0$. -/
theorem IsExtendedBottleneckMatched.refl (D : ι → ExtendedDiagramPoint) :
    IsExtendedBottleneckMatched D D 0 :=
  ⟨le_rfl, PEquiv.refl ι,
    by rintro i _ ⟨rfl⟩; exact ExtendedDiagramPoint.IsPairMatched.refl (D i),
    by simp, by simp⟩

/-- Symmetry of `IsExtendedBottleneckMatched` across arbitrary index types $\iota_1$ and
$\iota_2$. -/
theorem IsExtendedBottleneckMatched.symm
    {D₁ : ι₁ → ExtendedDiagramPoint} {D₂ : ι₂ → ExtendedDiagramPoint} {δ : ℝ}
    (h : IsExtendedBottleneckMatched D₁ D₂ δ) : IsExtendedBottleneckMatched D₂ D₁ δ := by
  rcases h with ⟨hδ, m, hpair, hleft, hright⟩
  exact ⟨hδ, m.symm,
    fun j i hji ↦ (hpair i j ((PEquiv.eq_some_iff m).mp hji)).symm,
    hright, by simpa using hleft⟩

/-- Triangle inequality for `IsExtendedBottleneckMatched` across arbitrary index types
$\iota_1, \iota_2, \iota_3$. -/
theorem IsExtendedBottleneckMatched.trans
    {D₁ : ι₁ → ExtendedDiagramPoint} {D₂ : ι₂ → ExtendedDiagramPoint}
    {D₃ : ι₃ → ExtendedDiagramPoint} {δ₁ δ₂ : ℝ}
    (h₁₂ : IsExtendedBottleneckMatched D₁ D₂ δ₁) (h₂₃ : IsExtendedBottleneckMatched D₂ D₃ δ₂) :
    IsExtendedBottleneckMatched D₁ D₃ (δ₁ + δ₂) := by
  rcases h₁₂ with ⟨hδ₁, m₁₂, hpair₁₂, hleft₁₂, hright₁₂⟩
  rcases h₂₃ with ⟨hδ₂, m₂₃, hpair₂₃, hleft₂₃, hright₂₃⟩
  refine ⟨add_nonneg hδ₁ hδ₂, m₁₂.trans m₂₃, ?_, ?_, ?_⟩
  · intro i k hik
    rcases (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mp hik with ⟨j, hij, hjk⟩
    exact (hpair₁₂ i j hij).trans (hpair₂₃ j k hjk)
  · intro i hi
    rcases hopt : m₁₂ i with _ | j
    · exact (hleft₁₂ i hopt).mono (le_add_of_nonneg_right hδ₂)
    · have hjnone : m₂₃ j = none := by
        rcases h₂₃opt : m₂₃ j with _ | k
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, hopt, h₂₃opt⟩) (by simp [hi])
      exact (hpair₁₂ i j hopt).isDiagMatched_add (hleft₂₃ j hjnone)
  · intro k hk
    rw [PEquiv.symm_trans_rev] at hk
    rcases hopt : m₂₃.symm k with _ | j
    · exact (hright₂₃ k hopt).mono (le_add_of_nonneg_left hδ₁)
    · have hjnone : m₁₂.symm j = none := by
        rcases h₁₂opt : m₁₂.symm j with _ | i
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₂₃.symm m₁₂.symm k i).mpr ⟨j, hopt, h₁₂opt⟩)
            (by simp [hk])
      have hkj : (D₃ k).IsPairMatched (D₂ j) δ₂ :=
        (hpair₂₃ j k ((PEquiv.eq_some_iff m₂₃).mp hopt)).symm
      exact add_comm δ₂ δ₁ ▸ hkj.isDiagMatched_add (hright₁₂ j hjnone)

/-- Threshold monotonicity of `IsExtendedBottleneckMatched`. -/
lemma IsExtendedBottleneckMatched.mono
    {D₁ : ι₁ → ExtendedDiagramPoint} {D₂ : ι₂ → ExtendedDiagramPoint} {δ₁ δ₂ : ℝ}
    (h : IsExtendedBottleneckMatched D₁ D₂ δ₁) (hδ : δ₁ ≤ δ₂) :
    IsExtendedBottleneckMatched D₁ D₂ δ₂ :=
  let ⟨hδ₁, m, hpair, hleft, hright⟩ := h
  ⟨hδ₁.trans hδ, m, fun i j hij ↦ (hpair i j hij).mono hδ,
    fun i hi ↦ (hleft i hi).mono hδ, fun j hj ↦ (hright j hj).mono hδ⟩

/-- Embedding finite planar diagrams via `ExtendedDiagramPoint.ofPair` identifies
`IsExtendedBottleneckMatched` with `IsDiagBottleneckMatched`. -/
@[simp, grind =]
theorem isExtendedBottleneckMatched_ofPair_iff
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    IsExtendedBottleneckMatched (ExtendedDiagramPoint.ofPair ∘ D₁)
      (ExtendedDiagramPoint.ofPair ∘ D₂) δ ↔ IsDiagBottleneckMatched D₁ D₂ δ := by
  simp [isExtendedBottleneckMatched_iff, isDiagBottleneckMatched_iff,
    ExtendedDiagramPoint.ofPair_def]

/-- Label-preserving extended partial matching bound: if every index $i \in \iota$ satisfies
either the diagonal bound for both $D_1(i)$ and $D_2(i)$ or the pairwise extended bound with
equal labels $L_1(i) = L_2(i)$, then there exists a partial equivalence $m : \iota \simeq. \iota$
satisfying the extended $\varepsilon$-matching conditions that preserves labels on every matched
pair. -/
theorem exists_pequiv_isExtendedBottleneckMatched_and_label_eq_of_diag_or_self {α : Type*}
    {D₁ D₂ : ι → ExtendedDiagramPoint} {L₁ L₂ : ι → α} {ε : ℝ}
    (h : ∀ i : ι,
      ((D₁ i).IsDiagMatched ε ∧ (D₂ i).IsDiagMatched ε) ∨
        ((D₁ i).IsPairMatched (D₂ i) ε ∧ L₁ i = L₂ i)) :
    ∃ m : ι ≃. ι,
      (∀ i j : ι, m i = some j → (D₁ i).IsPairMatched (D₂ j) ε) ∧
      (∀ i : ι, m i = none → (D₁ i).IsDiagMatched ε) ∧
      (∀ j : ι, m.symm j = none → (D₂ j).IsDiagMatched ε) ∧
      (∀ i j : ι, m i = some j → L₁ i = L₂ j) := by
  classical
  let P : ι → Prop := fun i ↦ (D₁ i).IsPairMatched (D₂ i) ε ∧ L₁ i = L₂ i
  let m : ι ≃. ι := partialRefl P
  refine ⟨m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · change (if P i then some i else none) = some j at hij
    split_ifs at hij with hpi
    simp only [Option.some.injEq] at hij
    exact hij ▸ hpi.1
  · have hnpi : ¬ P i := fun hpi ↦ by simp [m, partialRefl, hpi] at hi
    exact ((h i).resolve_right hnpi).1
  · have hnpj : ¬ P j := fun hpj ↦ by simp [m, partialRefl, PEquiv.symm, hpj] at hj
    exact ((h j).resolve_right hnpj).2
  · change (if P i then some i else none) = some j at hij
    split_ifs at hij with hpi
    simp only [Option.some.injEq] at hij
    exact hij ▸ hpi.2

/-- Self-indexed extended bottleneck bound: if for every $i \in \iota$ either $D_1(i)$ and
$D_2(i)$ are pairwise $\varepsilon$-matched or both are $\varepsilon$-matched to the finite
diagonal, then `IsExtendedBottleneckMatched D₁ D₂ ε` holds. -/
theorem isExtendedBottleneckMatched_of_self_or_diag
    {D₁ D₂ : ι → ExtendedDiagramPoint} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : ι, (D₁ i).IsPairMatched (D₂ i) ε ∨
      ((D₁ i).IsDiagMatched ε ∧ (D₂ i).IsDiagMatched ε)) :
    IsExtendedBottleneckMatched D₁ D₂ ε := by
  obtain ⟨m, hpair, hleft, hright, -⟩ :=
    exists_pequiv_isExtendedBottleneckMatched_and_label_eq_of_diag_or_self
      (L₁ := fun _ : ι ↦ ()) (L₂ := fun _ : ι ↦ ())
      fun i ↦ (h i).symm.imp id fun hp ↦ ⟨hp, rfl⟩
  exact ⟨hε, m, hpair, hleft, hright⟩

/-- Fibered label-preserving extended bottleneck stability bound: if every index $i \in \iota$
satisfies either the diagonal bound for both $D_1(i)$ and $D_2(i)$ or the pairwise extended bound
$\varepsilon$-matching with $L_1(i) = L_2(i)$, then for every label value $a \in \alpha$ the
restricted fiber diagrams on `{i : ι // L₁ i = a}` and `{i : ι // L₂ i = a}` satisfy
`IsExtendedBottleneckMatched` at threshold $\varepsilon$. -/
theorem isExtendedBottleneckMatched_fiber_of_diag_or_self {α : Type*}
    {D₁ D₂ : ι → ExtendedDiagramPoint} {L₁ L₂ : ι → α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : ι,
      ((D₁ i).IsDiagMatched ε ∧ (D₂ i).IsDiagMatched ε) ∨
        ((D₁ i).IsPairMatched (D₂ i) ε ∧ L₁ i = L₂ i))
    (a : α) :
    IsExtendedBottleneckMatched (fun x : {i : ι // L₁ i = a} ↦ D₁ x.1)
      (fun y : {i : ι // L₂ i = a} ↦ D₂ y.1) ε := by
  classical
  let P : ι → Prop := fun i ↦ (D₁ i).IsPairMatched (D₂ i) ε ∧ L₁ i = L₂ i
  let m : {i : ι // L₁ i = a} ≃. {i : ι // L₂ i = a} :=
    { toFun := fun x ↦ if hp : P x.1 then some ⟨x.1, hp.2.symm.trans x.2⟩ else none
      invFun := fun y ↦ if hp : P y.1 then some ⟨y.1, hp.2.trans y.2⟩ else none
      inv := fun x y ↦ by
        split_ifs with hpy hpx hpx' <;>
          simp only [Option.some.injEq, Subtype.ext_iff, iff_false, false_iff]
        · exact eq_comm
        · intro heq; exact hpx (heq ▸ hpy)
        · intro heq; exact hpy (heq ▸ hpx') }
  refine ⟨hε, m, fun x y hxy ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · change (if hp : P x.1 then some ⟨x.1, hp.2.symm.trans x.2⟩ else none) = some y at hxy
    split_ifs at hxy with hpx
    simp only [Option.some.injEq, Subtype.ext_iff] at hxy
    dsimp only
    rw [← hxy]
    exact hpx.1
  · have hnpx : ¬ P x.1 := fun hpx ↦ by simp [m, hpx] at hx
    exact ((h x.1).resolve_right hnpx).1
  · have hnpy : ¬ P y.1 := fun hpy ↦ by simp [m, PEquiv.symm, hpy] at hy
    exact ((h y.1).resolve_right hnpy).2

end ExtendedBottleneck

end Papers.arxiv_2603_00677
