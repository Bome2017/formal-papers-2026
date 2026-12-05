module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Haoran Zhu, "Quantum entropy
   and the Bannai--Ito multiplicity conjecture", arXiv:2609.12573,
   https://arxiv.org/abs/2609.12573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12573.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hadamard Power Expansions and Coordinate-Invariant Projection Matrices

This module formalizes Corollary 3.2 (`\label{cor:F-norm}`), the construction and spectral rank
properties of the projection matrices $\mathsf{P}_t$ (`\label{eqn:rank}`,
`\label{eq:alpha-recursion}`), and coordinate permutation invariance (`\label{lem:Ptinv}`) from
Section 3.1 of Gary Greaves and Haoran Zhu, *"Quantum entropy and the Bannai--Ito multiplicity
conjecture"*, `arXiv:2609.12573`.

Given a symmetric $d$-class association scheme $(A_i)_{i \in I}$ on a finite set $\mathfrak{X}$ and
a $Q$-polynomial primitive idempotent basis $(E_j)_{j = 0}^d$ (`E 0 = |X|⁻¹ • J_X`), we establish:
1. Hadamard-power Krein expansion coefficients `hadamardPowCoeff E t k` (`c_k^{(t)}`), their
   recursion (`\label{eq:c-recursion}`), nonnegativity, upper vanishing for $k > t$, strict
   diagonal positivity $c_t^{(t)} > 0$, and compression identity
   `E_t D_tᵀ E_1^{\otimes t} D_t E_t = c_t^{(t)} E_t` (`\label{cor:F-norm}`).
2. The rectangular factors `projFactorG E r` (`G_r := E_1^{\otimes r} D_r`) and `projFactorF E t`
   (`F_t := E_1^{\otimes t} D_t E_t`), normalization constants `projNorm E t`
   (`\alpha_t := c_t^{(t)}`) with recursion `\label{eq:alpha-recursion}`, and real symmetric
   projection matrices `projMatrix E t`
   (`\mathsf{P}_t \in \mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})`) of trace and rank equal to $m_t$
   (`\label{eqn:rank}`).
3. Coordinate permutation invariance `IsCoordinateInvariant`
   (`\label{eq:coordinate-permutation-invariance}`) and coordinate invariance of `\mathsf{P}_t` for
   all $0 \le t \le d$ (`\label{lem:Ptinv}`).

## Main declarations

* `Papers.arxiv_2609_12573.hadamardPowCoeff`,
  `Papers.arxiv_2609_12573.hadamardPowCoeff_succ`,
  `Papers.arxiv_2609_12573.hadamardPow_properties`:
  Corollary 3.2 (`\label{cor:F-norm}`) and recursion `\label{eq:c-recursion}`.
* `Papers.arxiv_2609_12573.projNorm`, `Papers.arxiv_2609_12573.projFactorG`,
  `Papers.arxiv_2609_12573.projFactorF`, `Papers.arxiv_2609_12573.projMatrix`,
  `Papers.arxiv_2609_12573.rank_projMatrix_eq_multiplicity`:
  construction and rank/trace properties of $\mathsf{P}_t$ (`\label{eqn:rank}`,
  `\label{eq:alpha-recursion}`).
* `Papers.arxiv_2609_12573.coordAct`, `Papers.arxiv_2609_12573.IsCoordinateInvariant`,
  `Papers.arxiv_2609_12573.isCoordinateInvariant_projMatrix`:
  coordinate permutation invariance of $\mathsf{P}_t$ (`\label{lem:Ptinv}`).

## Source correspondence

`arxiv.tex` (`arXiv:2609.12573`):
* `\label{cor:F-norm}` and `\label{eq:c-recursion}` (Corollary 3.2, lines 332–372):
  `hadamardPowCoeff_succ`, `hadamardPow_properties`, `eq_hadamardPowCoeff_of_sum_eq`.
* `\label{eqn:rank}` and `\label{eq:alpha-recursion}` (lines 374–405):
  `projMatrix_isSymm`, `projMatrix_mul_self`, `trace_projMatrix_eq_multiplicity`,
  `rank_projMatrix_eq_multiplicity`, `projNorm_succ`.
* `\label{eq:coordinate-permutation-invariance}` and `\label{lem:Ptinv}` (Lemma 3.3, lines 408–433):
  `IsCoordinateInvariant`, `isCoordinateInvariant_projMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_12573

open scoped Matrix BigOperators
open AssociationScheme

section Projections

/-- Coefficient $c_k^{(t)} \in \mathbb{R}$ in the expansion
$E_1^{\circ t} = \sum_{k=0}^d c_k^{(t)} E_k$ for $d \ge 1$ (with $c_k^{(0)} = 1$,
$c_k^{(1)} = \delta_{k, 1}$, and the Krein recursion `\label{eq:c-recursion}` for $t \ge 1$).
For $d = 0$, defaults to $1$ at $t = 0$ and $0$ otherwise. -/
def hadamardPowCoeff {X : Type*} [Fintype X] {d : ℕ} (E : Fin (d + 1) → Matrix X X ℂ) :
    ℕ → Fin (d + 1) → ℝ
  | 0, _ => 1
  | 1, k => if k.val = 1 then 1 else 0
  | t + 2, k =>
      if hd : 0 < d then
        (Fintype.card X : ℝ)⁻¹ *
          ∑ j : Fin (d + 1),
            hadamardPowCoeff E (t + 1) j * realKreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k
      else 0

@[simp] lemma hadamardPowCoeff_zero {X : Type*} [Fintype X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (k : Fin (d + 1)) :
    hadamardPowCoeff E 0 k = 1 := by rfl

@[simp] lemma hadamardPowCoeff_one {X : Type*} [Fintype X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (k : Fin (d + 1)) :
    hadamardPowCoeff E 1 k = if k.val = 1 then 1 else 0 := by rfl

/-- Recursion `\label{eq:c-recursion}`: for $t \ge 1$ and $d > 0$,
$c_k^{(t + 1)} = |\mathfrak{X}|^{-1} \sum_{j = 0}^d c_j^{(t)} q_{1j}^k$. -/
theorem hadamardPowCoeff_succ {X : Type*} [Fintype X] {d : ℕ} (E : Fin (d + 1) → Matrix X X ℂ)
    (hd : 0 < d) {t : ℕ} (ht : 1 ≤ t) (k : Fin (d + 1)) :
    hadamardPowCoeff E (t + 1) k =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ j : Fin (d + 1),
          hadamardPowCoeff E t j * realKreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  change (if hd' : 0 < d then
      (Fintype.card X : ℝ)⁻¹ *
        ∑ j : Fin (d + 1),
          hadamardPowCoeff E (m + 1) j * realKreinParam E ⟨1, Nat.succ_lt_succ hd'⟩ j k
    else 0) = _
  simp [hd]

/-- Normalization constant $\alpha_t := c_t^{(t)}$ for $1 \le t \le d$ (and $\alpha_0 := 1$,
$0$ for $t > d$). -/
def projNorm {X : Type*} [Fintype X] {d : ℕ} (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) : ℝ :=
  if htd : t ≤ d then
    if t = 0 then 1 else hadamardPowCoeff E t ⟨t, Nat.lt_succ_of_le htd⟩
  else 0

@[simp] lemma projNorm_zero {X : Type*} [Fintype X] {d : ℕ} (E : Fin (d + 1) → Matrix X X ℂ) :
    projNorm E 0 = 1 := by
  simp [projNorm]

lemma projNorm_of_pos {X : Type*} [Fintype X] {d : ℕ} (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ}
    (ht1 : 1 ≤ t) (htd : t ≤ d) :
    projNorm E t = hadamardPowCoeff E t ⟨t, Nat.lt_succ_of_le htd⟩ := by
  have ht0 : t ≠ 0 := by omega
  simp [projNorm, htd, ht0]

@[simp] lemma projNorm_one {X : Type*} [Fintype X] {d : ℕ} (E : Fin (d + 1) → Matrix X X ℂ)
    (hd : 1 ≤ d) : projNorm E 1 = 1 := by
  rw [projNorm_of_pos E le_rfl hd, hadamardPowCoeff_one]
  simp

/-- Auxiliary rectangular matrix $G_r := E_1^{\otimes r} D_r \in
\mathrm{Mat}_{\mathfrak{X}^r, \mathfrak{X}}(\mathbb{R})$ used in Section 3.2 (when $0 < d$). -/
def projFactorG {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (r : ℕ) :
    Matrix (Fin r → X) X ℝ :=
  if hd : 0 < d then
    (realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩).kroneckerPower (Fin r) * diagEmbed X r
  else 0

lemma projFactorG_of_pos {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (hd : 0 < d) (r : ℕ) :
    projFactorG E r =
      (realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩).kroneckerPower (Fin r) * diagEmbed X r := by
  simp [projFactorG, hd]

/-- Entrywise formula for $G_r$: $[G_r]_{\mathbf{x}, u} = \prod_{s < r} [E_1]_{\mathbf{x}_s, u}$. -/
lemma projFactorG_apply {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (hd : 0 < d) (r : ℕ) (x : Fin r → X) (u : X) :
    projFactorG E r x u = ∏ s : Fin r, realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩ (x s) u := by
  rw [projFactorG_of_pos E hd r, Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin r ↦ u)]
  · simp [Matrix.kroneckerPower_apply]
  · intro z _ hz
    have hnot : ¬ (∀ s : Fin r, z s = u) := fun h ↦ hz (funext h)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Rectangular factor $F_t := E_1^{\otimes t} D_t E_t \in
\mathrm{Mat}_{\mathfrak{X}^t, \mathfrak{X}}(\mathbb{R})$ for $1 \le t \le d$ (and $0$ otherwise). -/
def projFactorF {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) :
    Matrix (Fin t → X) X ℝ :=
  if h : 1 ≤ t ∧ t ≤ d then
    projFactorG E t * realIdempotent E ⟨t, Nat.lt_succ_of_le h.2⟩
  else 0

lemma projFactorF_of_mem {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) :
    projFactorF E t = projFactorG E t * realIdempotent E ⟨t, Nat.lt_succ_of_le htd⟩ := by
  simp [projFactorF, ht1, htd]

/-- Entrywise formula `[F_t]_{x, z} = ∑ u, (∏ s, [E_1]_{x_s, u}) [E_t]_{u, z}` used in the proof of
Lemma 3.3 (`\label{lem:Ptinv}`). -/
lemma projFactorF_apply {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) (x : Fin t → X) (z : X) :
    projFactorF E t x z =
      ∑ u : X, (∏ s : Fin t, realIdempotent E ⟨1, by omega⟩ (x s) u) *
        realIdempotent E ⟨t, Nat.lt_succ_of_le htd⟩ u z := by
  have hd : 0 < d := by omega
  rw [projFactorF_of_mem E ht1 htd, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [projFactorG_apply E hd t x u]

/-- Projection matrix $\mathsf{P}_t \in \mathrm{Mat}_{\mathfrak{X}^t}(\mathbb{R})$:
$\mathsf{P}_0 := 1 \in \mathrm{Mat}_{\mathfrak{X}^0}(\mathbb{R})$ (`Fin 0 → X` is a singleton), and
$\mathsf{P}_t := \alpha_t^{-1} F_t F_t^{\mathsf{T}}$ for $1 \le t \le d$ ($0$ for $t > d$). -/
def projMatrix {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) :
    Matrix (Fin t → X) (Fin t → X) ℝ :=
  if t ≤ d then
    if t = 0 then 1 else (projNorm E t)⁻¹ • (projFactorF E t * (projFactorF E t)ᵀ)
  else 0

@[simp] lemma projMatrix_zero {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) :
    projMatrix E 0 = 1 := by
  simp [projMatrix]

lemma projMatrix_of_pos {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) :
    projMatrix E t = (projNorm E t)⁻¹ • (projFactorF E t * (projFactorF E t)ᵀ) := by
  have ht0 : t ≠ 0 := by omega
  simp [projMatrix, htd, ht0]

/-- Symmetry of $\mathsf{P}_t$: $\mathsf{P}_t^{\mathsf{T}} = \mathsf{P}_t$ for all $t$. -/
theorem projMatrix_isSymm {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) :
    (projMatrix E t).IsSymm := by
  unfold projMatrix
  split_ifs with htd ht0
  · exact Matrix.isSymm_one
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  · exact Matrix.isSymm_zero

/-- Hermiticity of $\mathsf{P}_t$ over `ℝ`. -/
theorem projMatrix_isHermitian {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) (t : ℕ) :
    (projMatrix E t).IsHermitian := by
  have hS := projMatrix_isSymm E t
  ext x y
  simpa using congr_fun₂ hS x y

/-- Action of $\mathrm{Sym}(t)$ (`Equiv.Perm (Fin t)`) on $\mathfrak{X}^t$ defined by
$(\sigma \mathbf{x})_s = \mathbf{x}_{\sigma^{-1}(s)}$. -/
def coordAct {X : Type*} {t : ℕ} (σ : Equiv.Perm (Fin t)) (x : Fin t → X) : Fin t → X :=
  fun s ↦ x (σ.symm s)

/-- Definitional unfolding of `coordAct`. -/
lemma coordAct_def {X : Type*} {t : ℕ} (σ : Equiv.Perm (Fin t)) (x : Fin t → X) :
    coordAct σ x = fun s ↦ x (σ.symm s) := by rfl

@[simp, grind =] lemma coordAct_apply {X : Type*} {t : ℕ} (σ : Equiv.Perm (Fin t))
    (x : Fin t → X) (s : Fin t) :
    coordAct σ x s = x (σ.symm s) := by rfl

/-- Coordinate permutation invariance (`\label{eq:coordinate-permutation-invariance}`):
$K_{\sigma \mathbf{x}, \sigma \mathbf{y}} = K_{\mathbf{x}, \mathbf{y}}$ for all
$\sigma \in \mathrm{Sym}(t)$ and $\mathbf{x}, \mathbf{y} \in \mathfrak{X}^t$. -/
def IsCoordinateInvariant {X : Type*} {t : ℕ} (K : Matrix (Fin t → X) (Fin t → X) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin t)) (x y : Fin t → X),
    K (coordAct σ x) (coordAct σ y) = K x y

/-- Definitional unfolding of `IsCoordinateInvariant`. -/
lemma isCoordinateInvariant_def {X : Type*} {t : ℕ} (K : Matrix (Fin t → X) (Fin t → X) ℝ) :
    IsCoordinateInvariant K =
      ∀ (σ : Equiv.Perm (Fin t)) (x y : Fin t → X),
        K (coordAct σ x) (coordAct σ y) = K x y := by rfl

@[simp, grind =] lemma isCoordinateInvariant_iff {X : Type*} {t : ℕ}
    {K : Matrix (Fin t → X) (Fin t → X) ℝ} :
    IsCoordinateInvariant K ↔
      ∀ (σ : Equiv.Perm (Fin t)) (x y : Fin t → X),
        K (coordAct σ x) (coordAct σ y) = K x y := by rfl

/-- Coordinate permutation invariance of the left factor $F_t$: $[F_t]_{\sigma \mathbf{x}, z} =
[F_t]_{\mathbf{x}, z}$. -/
lemma projFactorF_coordAct {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d)
    (σ : Equiv.Perm (Fin t)) (x : Fin t → X) (z : X) :
    projFactorF E t (coordAct σ x) z = projFactorF E t x z := by
  rw [projFactorF_apply E ht1 htd, projFactorF_apply E ht1 htd]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  simpa [coordAct] using
    Equiv.prod_comp σ.symm fun s : Fin t ↦ realIdempotent E ⟨1, by omega⟩ (x s) u

/-- **Lemma 3.3 (`\label{lem:Ptinv}`)**: for each $t \in \{0, \dots, d\}$, the projection matrix
$\mathsf{P}_t$ is coordinate invariant. -/
theorem isCoordinateInvariant_projMatrix {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (E : Fin (d + 1) → Matrix X X ℂ) {t : ℕ} (htd : t ≤ d) :
    IsCoordinateInvariant (projMatrix E t) := by
  intro σ x y
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hx : coordAct σ x = x := Subsingleton.elim _ _
    have hy : coordAct σ y = y := Subsingleton.elim _ _
    rw [hx, hy]
  · rw [projMatrix_of_pos E ht1 htd]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      projFactorF_coordAct E ht1 htd]

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- Expansion identity $E_1^{\circ t} = \sum_{k = 0}^d c_k^{(t)} E_k$ for all $t \ge 1$ (with
$1 \le t \le d$, forcing $d > 0$). -/
theorem hadamardPow_realIdempotent_one_eq_sum {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (hd : 0 < d) {t : ℕ} (ht : 1 ≤ t) :
    hadamardPow (realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩) t =
      ∑ k : Fin (d + 1), hadamardPowCoeff E t k • realIdempotent E k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction m with
  | zero =>
    let one : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
    rw [Nat.zero_add, hadamardPow_one]
    rw [Finset.sum_eq_single one]
    · simp [one]
    · intro k _ hk
      have hne : k.val ≠ 1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    let one : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
    calc hadamardPow (realIdempotent E one) (m + 1 + 1)
        = realIdempotent E one ⊙ hadamardPow (realIdempotent E one) (m + 1) :=
          hadamardPow_succ _ _
      _ = realIdempotent E one ⊙
            ∑ j : Fin (d + 1), hadamardPowCoeff E (m + 1) j • realIdempotent E j := by
          rw [ih]
      _ = ∑ j : Fin (d + 1),
            hadamardPowCoeff E (m + 1) j • (realIdempotent E one ⊙ realIdempotent E j) := by
          ext x y
          simp [Matrix.hadamard_apply, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]
      _ = ∑ j : Fin (d + 1), hadamardPowCoeff E (m + 1) j •
            ((Fintype.card X : ℝ)⁻¹ •
              ∑ k : Fin (d + 1), realKreinParam E one j k • realIdempotent E k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [realIdempotent_hadamard_eq hsym hE one j]
      _ = ∑ k : Fin (d + 1),
            hadamardPowCoeff E (m + 1 + 1) k • realIdempotent E k := by
          simp_rw [smul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hadamardPowCoeff_succ E hd (by omega) k, Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]
          congr 1
          ring

/-- Uniqueness of the expansion coefficients in $E_1^{\circ t} = \sum_{k=0}^d c_k E_k$. -/
theorem eq_hadamardPowCoeff_of_sum_eq {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (hd : 0 < d) {t : ℕ} (ht : 1 ≤ t) {c : Fin (d + 1) → ℝ}
    (hc : hadamardPow (realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩) t =
      ∑ k : Fin (d + 1), c k • realIdempotent E k) (k : Fin (d + 1)) :
    c k = hadamardPowCoeff E t k := by
  have heq := hc.symm.trans (hadamardPow_realIdempotent_one_eq_sum hsym hE hd ht)
  have hdiff : ∑ l : Fin (d + 1), (c l - hadamardPowCoeff E t l) • realIdempotent E l = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact heq
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_realIdempotent hsym hE) _ hdiff k)

/-- Nonnegativity $c_k^{(t)} \ge 0$ for all $t \ge 1$ and $k$. -/
theorem hadamardPowCoeff_nonneg {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (hd : 0 < d) {t : ℕ} (ht : 1 ≤ t) (k : Fin (d + 1)) :
    0 ≤ hadamardPowCoeff E t k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction m generalizing k with
  | zero =>
    simp only [Nat.zero_add, hadamardPowCoeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [hadamardPowCoeff_succ E hd (by omega) k]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (ih j) (realKreinParam_nonneg hE _ j k)

/-- Upper vanishing $c_k^{(t)} = 0$ for $k > t$ ($1 \le t \le d$) in a $Q$-polynomial ordering. -/
theorem hadamardPowCoeff_eq_zero_of_lt {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) {k : Fin (d + 1)} (hkt : t < k.val) :
    hadamardPowCoeff E t k = 0 := by
  have hd : 0 < d := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  clear ht1
  induction m generalizing k with
  | zero =>
    rw [Nat.zero_add, hadamardPowCoeff_one, ite_eq_right_iff]
    omega
  | succ m ih =>
    rw [hadamardPowCoeff_succ E hd (by omega) k]
    suffices h0 : ∑ j : Fin (d + 1),
        hadamardPowCoeff E (m + 1) j * realKreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : m + 1 < j.val
    · rw [ih (by omega) hj, zero_mul]
    · have hq0 : kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j k = 0 :=
        hQ.kreinParam_eq_zero_of_add_lt (by simp; omega)
      simp [realKreinParam_def, hq0]

/-- Diagonal recursion $c_{t}^{(t)} = |\mathfrak{X}|^{-1} c_{t-1}^{(t-1)} q_{1, t-1}^t$ for
$2 \le t \le d$. -/
theorem hadamardPowCoeff_diag_succ {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) :
    hadamardPowCoeff E (r + 1) ⟨r + 1, by omega⟩ =
      (Fintype.card X : ℝ)⁻¹ * hadamardPowCoeff E r ⟨r, by omega⟩ *
        realKreinParam E ⟨1, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
  have hd : 0 < d := by omega
  rw [hadamardPowCoeff_succ E hd hr1 ⟨r + 1, by omega⟩, mul_assoc]
  congr 1
  refine Finset.sum_eq_single (⟨r, by omega⟩ : Fin (d + 1)) (fun j _ hj ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)
  by_cases hjr : r < j.val
  · rw [hadamardPowCoeff_eq_zero_of_lt hQ hr1 (by omega) hjr, zero_mul]
  · have hlt : j.val < r := by
      have hne : j.val ≠ r := fun heq ↦ hj (Fin.ext heq)
      omega
    have hdist : 1 < Nat.dist j.val (r + 1) := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hq0 : kreinParam E ⟨1, Nat.succ_lt_succ hd⟩ j ⟨r + 1, by omega⟩ = 0 :=
      hQ.kreinParam_one_eq_zero_of_one_lt_dist hd hdist
    simp [realKreinParam_def, hq0]

/-- Strict positivity $c_t^{(t)} > 0$ for $1 \le t \le d$ in a $Q$-polynomial ordering. -/
theorem hadamardPowCoeff_diag_pos {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) :
    0 < hadamardPowCoeff E t ⟨t, by omega⟩ := by
  have hd : 0 < d := by omega
  have hcard_pos : (0 : ℝ) < Fintype.card X :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  clear ht1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hadamardPowCoeff_diag_succ hQ (by omega) htd]
    have hq_pos : 0 < realKreinParam E ⟨1, Nat.succ_lt_succ hd⟩ ⟨m + 1, by omega⟩
        ⟨m + 1 + 1, by omega⟩ := by
      rw [realKreinParam_def]
      exact hQ.re_kreinParam_one_succ_pos hd (m + 1) htd
    exact mul_pos (mul_pos (inv_pos.mpr hcard_pos) (ih (by omega))) hq_pos

/-- Compression identity $E_k D_t^{\mathsf{T}} E_1^{\otimes t} D_t E_k = c_k^{(t)} E_k$ for all
$k \in \{0, \dots, d\}$ and $t \ge 1$. -/
theorem realIdempotent_mul_hadamardPow_mul {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (hd : 0 < d) {t : ℕ} (ht1 : 1 ≤ t) (k : Fin (d + 1)) :
    realIdempotent E k *
        ((diagEmbed X t)ᵀ *
          (realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩).kroneckerPower (Fin t) *
          diagEmbed X t) *
        realIdempotent E k =
      hadamardPowCoeff E t k • realIdempotent E k := by
  rw [transpose_diagEmbed_mul_kroneckerPow_mul,
    hadamardPow_realIdempotent_one_eq_sum hsym hE hd ht1, Matrix.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single k]
  · simp [realIdempotent_mul_self hsym hE k]
  · intro l _ hlk
    simp [realIdempotent_mul_eq hsym hE, Ne.symm hlk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary 3.2 (`\label{cor:F-norm}`)**: for $1 \le t \le d$ and any coefficients
$c_k^{(t)}$ satisfying $E_1^{\circ t} = \sum_{k=0}^d c_k^{(t)} E_k$, one has $c_k^{(t)} \ge 0$
for all $k$, $c_k^{(t)} = 0$ for $k > t$, $c_t^{(t)} > 0$, and
$E_t D_t^{\mathsf{T}} E_1^{\otimes t} D_t E_t = c_t^{(t)} E_t$. -/
theorem hadamardPow_properties {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) {c : Fin (d + 1) → ℝ}
    (hc : hadamardPow (realIdempotent E ⟨1, by omega⟩) t =
      ∑ k : Fin (d + 1), c k • realIdempotent E k) :
    (∀ k : Fin (d + 1), 0 ≤ c k) ∧
    (∀ k : Fin (d + 1), t < k.val → c k = 0) ∧
    0 < c ⟨t, by omega⟩ ∧
    realIdempotent E ⟨t, by omega⟩ *
        ((diagEmbed X t)ᵀ * (realIdempotent E ⟨1, by omega⟩).kroneckerPower (Fin t) *
          diagEmbed X t) *
        realIdempotent E ⟨t, by omega⟩ =
      c ⟨t, by omega⟩ • realIdempotent E ⟨t, by omega⟩ := by
  have hd : 0 < d := by omega
  have hceq : ∀ k, c k = hadamardPowCoeff E t k :=
    eq_hadamardPowCoeff_of_sum_eq hsym hE hd ht1 hc
  refine ⟨fun k ↦ hceq k ▸ hadamardPowCoeff_nonneg hE hd ht1 k,
    fun k hkt ↦ (hceq k).trans (hadamardPowCoeff_eq_zero_of_lt hQ ht1 htd hkt),
    hceq ⟨t, by omega⟩ ▸ hadamardPowCoeff_diag_pos hQ ht1 htd, ?_⟩
  rw [hceq ⟨t, by omega⟩]
  exact realIdempotent_mul_hadamardPow_mul hsym hE hd ht1 ⟨t, by omega⟩

/-- Strict positivity $\alpha_t > 0$ for all $0 \le t \le d$ in a $Q$-polynomial ordering. -/
theorem projNorm_pos {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    0 < projNorm E t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simp
  · rw [projNorm_of_pos E ht1 htd]
    exact hadamardPowCoeff_diag_pos hQ ht1 htd

/-- Recursion `\label{eq:alpha-recursion}`: for $2 \le t \le d$,
$\alpha_t = (q_{1, t-1}^t / |\mathfrak{X}|)\,\alpha_{t-1}$. -/
theorem projNorm_succ {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) :
    projNorm E (r + 1) =
      (realKreinParam E ⟨1, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ / Fintype.card X) *
        projNorm E r := by
  rw [projNorm_of_pos E (by omega) hrd, projNorm_of_pos E hr1 (by omega),
    hadamardPowCoeff_diag_succ hQ hr1 hrd]
  ring

/-- Key Gram identity $(G_r E_k)^{\mathsf{T}} (G_r E_k) = c_k^{(r)} E_k$ for $r \ge 1$. -/
theorem transpose_projFactorG_mul_realIdempotent {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (hd : 0 < d) {r : ℕ} (hr1 : 1 ≤ r) (k : Fin (d + 1)) :
    (projFactorG E r * realIdempotent E k)ᵀ * (projFactorG E r * realIdempotent E k) =
      hadamardPowCoeff E r k • realIdempotent E k := by
  let E₁ := realIdempotent E ⟨1, Nat.succ_lt_succ hd⟩
  have hKsym : (E₁.kroneckerPower (Fin r)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_kroneckerPower, (isSymm_realIdempotent hsym hE _).eq]
  have hKidem :
      E₁.kroneckerPower (Fin r) * E₁.kroneckerPower (Fin r) = E₁.kroneckerPower (Fin r) := by
    rw [← Matrix.kroneckerPower_mul, realIdempotent_mul_self hsym hE _]
  rw [projFactorG_of_pos E hd r, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_realIdempotent hsym hE k).eq, hKsym.eq]
  calc realIdempotent E k * ((diagEmbed X r)ᵀ * E₁.kroneckerPower (Fin r)) *
        (E₁.kroneckerPower (Fin r) * diagEmbed X r * realIdempotent E k)
      = realIdempotent E k *
          ((diagEmbed X r)ᵀ * (E₁.kroneckerPower (Fin r) * E₁.kroneckerPower (Fin r)) *
            diagEmbed X r) *
          realIdempotent E k := by simp only [Matrix.mul_assoc]
    _ = hadamardPowCoeff E r k • realIdempotent E k := by
        rw [hKidem]
        exact realIdempotent_mul_hadamardPow_mul hsym hE hd hr1 k

/-- Vanishing $G_r E_k = 0$ whenever $1 \le r \le d$ and $k > r$ (used in the proof of
Theorem 3.4, line 520). -/
theorem projFactorG_mul_realIdempotent_eq_zero_of_lt {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {k : Fin (d + 1)} (hkr : r < k.val) :
    projFactorG E r * realIdempotent E k = 0 := by
  have hd : 0 < d := by omega
  have hgram := transpose_projFactorG_mul_realIdempotent hsym hE hd hr1 k
  rw [hadamardPowCoeff_eq_zero_of_lt hQ hr1 hrd hkr, zero_smul] at hgram
  let M := projFactorG E r * realIdempotent E k
  ext x y
  have hdiag : (Mᵀ * M) y y = 0 := by
    change ((projFactorG E r * realIdempotent E k)ᵀ *
      (projFactorG E r * realIdempotent E k)) y y = 0
    rw [hgram]; simp
  rw [Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply] at hdiag
  have hnonneg : ∀ z ∈ (Finset.univ : Finset (Fin r → X)), 0 ≤ M z y * M z y :=
    fun z _ ↦ mul_self_nonneg (M z y)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiag x (Finset.mem_univ x)
  exact mul_self_eq_zero.mp hzero

/-- Gram identity $F_t^{\mathsf{T}} F_t = \alpha_t E_t$ for $1 \le t \le d$. -/
theorem transpose_projFactorF_mul_self {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) :
    (projFactorF E t)ᵀ * projFactorF E t =
      projNorm E t • realIdempotent E ⟨t, Nat.lt_succ_of_le htd⟩ := by
  have hd : 0 < d := by omega
  rw [projFactorF_of_mem E ht1 htd, projNorm_of_pos E ht1 htd]
  exact transpose_projFactorG_mul_realIdempotent hsym hE hd ht1 ⟨t, Nat.lt_succ_of_le htd⟩

/-- At $t = 1$ ($d \ge 1$), $F_1 = E_1$ and $\mathsf{P}_1 = E_1$ under
`Equiv.funUnique (Fin 1) X` (line 386). -/
theorem projFactorF_and_projMatrix_one {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) (hd : 1 ≤ d) :
    (projFactorF E 1).submatrix (Equiv.funUnique (Fin 1) X).symm id =
      realIdempotent E ⟨1, Nat.lt_succ_of_le hd⟩ ∧
    (projMatrix E 1).submatrix (Equiv.funUnique (Fin 1) X).symm (Equiv.funUnique (Fin 1) X).symm =
      realIdempotent E ⟨1, Nat.lt_succ_of_le hd⟩ := by
  have hF : (projFactorF E 1).submatrix (Equiv.funUnique (Fin 1) X).symm id =
      realIdempotent E ⟨1, Nat.lt_succ_of_le hd⟩ := by
    ext x z
    simp only [Matrix.submatrix_apply, id_eq, projFactorF_apply E le_rfl hd, Fintype.prod_unique]
    simpa [Matrix.mul_apply] using
      congr_fun₂ (realIdempotent_mul_self hsym hE ⟨1, Nat.lt_succ_of_le hd⟩) x z
  refine ⟨hF, ?_⟩
  have hmul_sub :
      (projFactorF E 1 * (projFactorF E 1)ᵀ).submatrix
          (Equiv.funUnique (Fin 1) X).symm (Equiv.funUnique (Fin 1) X).symm =
        (projFactorF E 1).submatrix (Equiv.funUnique (Fin 1) X).symm id *
          ((projFactorF E 1).submatrix (Equiv.funUnique (Fin 1) X).symm id)ᵀ := by
    ext x y; simp [Matrix.mul_apply]
  rw [projMatrix_of_pos E le_rfl hd, projNorm_one E hd, inv_one, one_smul, hmul_sub, hF,
    (isSymm_realIdempotent hsym hE _).eq, realIdempotent_mul_self hsym hE]

/-- Idempotence $\mathsf{P}_t^2 = \mathsf{P}_t$ for all $0 \le t \le d$ in a $Q$-polynomial
ordering. -/
theorem projMatrix_mul_self {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    projMatrix E t * projMatrix E t = projMatrix E t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simp
  · have hα_ne : projNorm E t ≠ 0 := (projNorm_pos hQ htd).ne'
    have hFE : projFactorF E t * realIdempotent E ⟨t, Nat.lt_succ_of_le htd⟩ = projFactorF E t := by
      rw [projFactorF_of_mem E ht1 htd, Matrix.mul_assoc, realIdempotent_mul_self hsym hE]
    rw [projMatrix_of_pos E ht1 htd]
    calc ((projNorm E t)⁻¹ • (projFactorF E t * (projFactorF E t)ᵀ)) *
          ((projNorm E t)⁻¹ • (projFactorF E t * (projFactorF E t)ᵀ))
        = ((projNorm E t)⁻¹ * (projNorm E t)⁻¹) •
            (projFactorF E t * ((projFactorF E t)ᵀ * projFactorF E t) * (projFactorF E t)ᵀ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = ((projNorm E t)⁻¹ * (projNorm E t)⁻¹ * projNorm E t) •
            ((projFactorF E t * realIdempotent E ⟨t, Nat.lt_succ_of_le htd⟩) *
              (projFactorF E t)ᵀ) := by
          rw [transpose_projFactorF_mul_self hsym hE ht1 htd, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul]
      _ = (projNorm E t)⁻¹ • (projFactorF E t * (projFactorF E t)ᵀ) := by
          rw [hFE, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]

/-- Positive semidefiniteness of $\mathsf{P}_t$ for $0 \le t \le d$. -/
theorem projMatrix_posSemidef {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    (projMatrix E t).PosSemidef :=
  (projMatrix_isHermitian E t).posSemidef_of_isIdempotentElem (projMatrix_mul_self hsym hQ htd)

/-- Trace identity $\mathrm{Tr}(\mathsf{P}_t) = m_t$ (`\label{eqn:rank}`) for $0 \le t \le d$. -/
theorem trace_projMatrix_eq_multiplicity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    (projMatrix E t).trace =
      (AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hm0 : AssociationScheme.multiplicity (E 0) = 1 := hE.multiplicity_j₀
    simp [hm0]
  · have hα_ne : projNorm E t ≠ 0 := (projNorm_pos hQ htd).ne'
    rw [projMatrix_of_pos E ht1 htd, Matrix.trace_smul, Matrix.trace_mul_comm,
      transpose_projFactorF_mul_self hsym hE ht1 htd, Matrix.trace_smul,
      trace_realIdempotent hE, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hα_ne, one_mul]

/-- Rank identity $\mathrm{rank}(\mathsf{P}_t) = m_t$ (`\label{eqn:rank}`) for $0 \le t \le d$. -/
theorem rank_projMatrix_eq_multiplicity {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {d : ℕ} {E : Fin (d + 1) → Matrix X X ℂ}
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E} (hQ : hE.IsQPolynomial)
    {t : ℕ} (htd : t ≤ d) :
    (projMatrix E t).rank = AssociationScheme.multiplicity (E ⟨t, Nat.lt_succ_of_le htd⟩) := by
  have hrank := (projMatrix_isHermitian E t).rank_eq_re_trace_of_isIdempotentElem
    (projMatrix_mul_self hsym hQ htd)
  simp only [RCLike.re_to_real, trace_projMatrix_eq_multiplicity hsym hQ htd] at hrank
  exact_mod_cast hrank

end Projections

end Papers.arxiv_2609_12573
