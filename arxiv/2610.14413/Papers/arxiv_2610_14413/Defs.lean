module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihua Yu, Yanzhi Wang, Tianchi Chen,
   "Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure
   Modes", arXiv:2610.14413, https://arxiv.org/abs/2610.14413. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Continuation-Relative Coarse-Graining (`arXiv:2610.14413`)

This module defines the shared mathematical objects from Yu, Wang, and Chen,
*Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure Modes*
(`arXiv:2610.14413`), on canonical Mathlib carriers:

* `tvDist`: total variation discrepancy $D(q, p) = \frac{1}{2}\|q - p\|_1$ on $\mathbb{R}^E$.
* `discreteTransition`: two-parameter teacher interval transition $\Psi_{j, m}$.
* `routeMass`, `occupancy`, `droppedMass`: discrete routing mass $A_I$, step-averaged occupancy
  $Q_I$, and dropped capacity mass $D_I$.
* `OrderedSignature`: adjacent-pair routing summary $S_I^{(1)} = (n, A_I, B_I, \ell_I, r_I, D_I)$,
  its concatenation operation, and its normalized transition frequency matrix $C_I$.
* `sqLoss`, `minLoss`, `regret`, `fixedActionTerm`, `reallocationTerm`: frozen-model continuation
  loss, offline minimum loss, router regret, and the two terms of the continuation-gap
  decomposition.
-/

namespace Papers.arxiv_2610_14413

public section

/-- Total variation discrepancy $D(q, p) = \frac{1}{2} \sum_{e=1}^E |q_e - p_e|$ on $\mathbb{R}^E$
(`main.tex:588`). -/
@[expose] public noncomputable def tvDist {E : ℕ} (q p : Fin E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : Fin E, |q e - p e|

/-- Total variation discrepancy is nonnegative. -/
public theorem tvDist_nonneg {E : ℕ} (q p : Fin E → ℝ) : 0 ≤ tvDist q p := by
  unfold tvDist
  positivity

/-- Total variation discrepancy of a vector with itself is zero. -/
@[simp] public theorem tvDist_self {E : ℕ} (q : Fin E → ℝ) : tvDist q q = 0 := by
  simp [tvDist]

/-- Total variation discrepancy is symmetric. -/
public theorem tvDist_comm {E : ℕ} (q p : Fin E → ℝ) : tvDist q p = tvDist p q := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ abs_sub_comm (q e) (p e)

/-- Triangle inequality for total variation discrepancy. -/
public theorem tvDist_triangle {E : ℕ} (q r p : Fin E → ℝ) :
    tvDist q p ≤ tvDist q r + tvDist r p := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with e _
  exact abs_sub_le (q e) (r e) (p e)

/-- Total variation discrepancy vanishes if and only if the two vectors are equal. -/
public theorem tvDist_eq_zero_iff {E : ℕ} {q p : Fin E → ℝ} : tvDist q p = 0 ↔ q = p := by
  constructor
  · intro h
    unfold tvDist at h
    have hsum : ∑ e : Fin E, |q e - p e| = 0 := by linarith
    have hall : ∀ e ∈ (Finset.univ : Finset (Fin E)), |q e - p e| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ abs_nonneg _).mp hsum
    ext e
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall e (Finset.mem_univ e)))
  · rintro rfl
    exact tvDist_self q

/-- Total variation discrepancy is invariant under permuting expert coordinates. -/
public theorem tvDist_comp_equiv {E : ℕ} (σ : Equiv.Perm (Fin E)) (q p : Fin E → ℝ) :
    tvDist (q ∘ σ) (p ∘ σ) = tvDist q p := by
  unfold tvDist
  congr 1
  exact Equiv.sum_comp σ fun e ↦ |q e - p e|

/-- Convexity / weighted triangle inequality for `tvDist`. -/
public theorem tvDist_weighted_add_le {E : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (q₁ q₂ p₁ p₂ : Fin E → ℝ) :
    tvDist (fun e ↦ w₁ * q₁ e + w₂ * q₂ e) (fun e ↦ w₁ * p₁ e + w₂ * p₂ e) ≤
      w₁ * tvDist q₁ p₁ + w₂ * tvDist q₂ p₂ := by
  unfold tvDist
  have h1 :
      ∑ e : Fin E, |(w₁ * q₁ e + w₂ * q₂ e) - (w₁ * p₁ e + w₂ * p₂ e)| ≤
        w₁ * ∑ e : Fin E, |q₁ e - p₁ e| + w₂ * ∑ e : Fin E, |q₂ e - p₂ e| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hrew : (w₁ * q₁ e + w₂ * q₂ e) - (w₁ * p₁ e + w₂ * p₂ e) =
        w₁ * (q₁ e - p₁ e) + w₂ * (q₂ e - p₂ e) := by ring
    rw [hrew]
    calc
      |w₁ * (q₁ e - p₁ e) + w₂ * (q₂ e - p₂ e)|
          ≤ |w₁ * (q₁ e - p₁ e)| + |w₂ * (q₂ e - p₂ e)| := abs_add_le _ _
      _ = w₁ * |q₁ e - p₁ e| + w₂ * |q₂ e - p₂ e| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
  linarith

/-- Two-parameter discrete teacher transition map
$\Psi_{j, m}(z; c) = F_{j+m-1} \circ \cdots \circ F_j(z; c)$ (`main.tex:446-449`, `eq:teacher-map`).
For `m = 0`, returns `z`. -/
@[expose] public def discreteTransition {Z C : Type*} (F : ℕ → Z → C → Z) :
    ℕ → ℕ → Z → C → Z
  | _, 0, z, _ => z
  | j, m + 1, z, c => F (j + m) (discreteTransition F j m z c) c

@[simp] public theorem discreteTransition_zero {Z C : Type*} (F : ℕ → Z → C → Z)
    (j : ℕ) (z : Z) (c : C) :
    discreteTransition F j 0 z c = z := rfl

@[simp] public theorem discreteTransition_succ {Z C : Type*} (F : ℕ → Z → C → Z)
    (j m : ℕ) (z : Z) (c : C) :
    discreteTransition F j (m + 1) z c = F (j + m) (discreteTransition F j m z c) c := rfl

/-- Total routing mass $A_I = \sum_{i=0}^{n-1} p_i$ over a list of route vectors
(`main.tex:460`, `eq:occupancy-discrete`). -/
@[expose] public def routeMass {E : ℕ} (ps : List (Fin E → ℝ)) : Fin E → ℝ :=
  fun e ↦ (ps.map fun p ↦ p e).sum

@[simp] public theorem routeMass_nil {E : ℕ} :
    routeMass ([] : List (Fin E → ℝ)) = 0 := by
  ext e
  simp [routeMass]

@[simp] public theorem routeMass_cons {E : ℕ} (p : Fin E → ℝ) (ps : List (Fin E → ℝ)) :
    routeMass (p :: ps) = p + routeMass ps := by
  ext e
  simp [routeMass]

public theorem routeMass_append {E : ℕ} (ps qs : List (Fin E → ℝ)) :
    routeMass (ps ++ qs) = routeMass ps + routeMass qs := by
  ext e
  simp [routeMass]

/-- Step-averaged occupancy $Q_I = A_I / n$ over a list of route vectors
(`main.tex:461`, `eq:occupancy-discrete`). -/
@[expose] public noncomputable def occupancy {E : ℕ} (ps : List (Fin E → ℝ)) : Fin E → ℝ :=
  fun e ↦ routeMass ps e / (ps.length : ℝ)

/-- Total dropped capacity mass $D_I = \sum_{i=0}^{n-1} (1 - \mathbf{1}^\top p_i)$
(`main.tex:488`). -/
@[expose] public def droppedMass {E : ℕ} (ps : List (Fin E → ℝ)) : ℝ :=
  (ps.map fun p ↦ 1 - ∑ e : Fin E, p e).sum

@[simp] public theorem droppedMass_nil {E : ℕ} :
    droppedMass ([] : List (Fin E → ℝ)) = 0 := rfl

@[simp] public theorem droppedMass_cons {E : ℕ} (p : Fin E → ℝ) (ps : List (Fin E → ℝ)) :
    droppedMass (p :: ps) = (1 - ∑ e : Fin E, p e) + droppedMass ps := rfl

public theorem droppedMass_append {E : ℕ} (ps qs : List (Fin E → ℝ)) :
    droppedMass (ps ++ qs) = droppedMass ps + droppedMass qs := by
  simp [droppedMass]

/-- Outer product $u v^\top$ of two vectors in $\mathbb{R}^E$. -/
@[expose] public def outerProd {E : ℕ} (u v : Fin E → ℝ) : Matrix (Fin E) (Fin E) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Sum of adjacent-pair outer products $B_I = \sum_{i=0}^{n-2} p_i p_{i+1}^\top$
(`main.tex:483`, `eq:ordered-signature`). -/
@[expose] public def pairMassList {E : ℕ} : List (Fin E → ℝ) → Matrix (Fin E) (Fin E) ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => outerProd p q + pairMassList (q :: rest)

/-- Order-sensitive adjacent-pair routing summary $S_I^{(1)} = (n, A_I, B_I, \ell_I, r_I, D_I)$
(`main.tex:480-488`, `eq:ordered-signature`). -/
@[ext] public structure OrderedSignature (E : ℕ) where
  /-- Number of steps $n_I$ in the interval. -/
  len : ℕ
  /-- Total routing mass $A_I$. -/
  mass : Fin E → ℝ
  /-- Adjacent-pair outer-product sum $B_I$. -/
  pairMass : Matrix (Fin E) (Fin E) ℝ
  /-- First route vector $\ell_I = p_0$. -/
  first : Fin E → ℝ
  /-- Last route vector $r_I = p_{n-1}$. -/
  last : Fin E → ℝ
  /-- Total dropped capacity mass $D_I$. -/
  dropped : ℝ

namespace OrderedSignature

/-- Construct the ordered adjacent-pair signature $S_I^{(1)}$ of a nonempty route list
(`main.tex:480-488`, `eq:ordered-signature`). -/
@[expose] public def ofNonemptyList {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    OrderedSignature E where
  len := ps.length
  mass := routeMass ps
  pairMass := pairMassList ps
  first := ps.head h
  last := ps.getLast h
  dropped := droppedMass ps

/-- Concatenation law for adjacent-pair signatures (`main.tex:489-494`, `eq:ordered-compose`). -/
@[expose, simps] public def compose {E : ℕ} (s₁ s₂ : OrderedSignature E) : OrderedSignature E where
  len := s₁.len + s₂.len
  mass := s₁.mass + s₂.mass
  pairMass := s₁.pairMass + s₂.pairMass + outerProd s₁.last s₂.first
  first := s₁.first
  last := s₂.last
  dropped := s₁.dropped + s₂.dropped

/-- Normalized adjacent-pair transition frequency matrix $C_I = B_I / (n_I - 1)$ for $n_I > 1$ and
$C_I = 0$ for $n_I \le 1$ (`main.tex:495-498`, `eq:transition-cocycle`). -/
@[expose] public noncomputable def normTransition {E : ℕ} (s : OrderedSignature E) :
    Matrix (Fin E) (Fin E) ℝ :=
  if 1 < s.len then ((s.len - 1 : ℕ) : ℝ)⁻¹ • s.pairMass else 0

end OrderedSignature

/-- Squared Euclidean task loss $\ell(o, y) = \frac{1}{2}\|o - y\|_2^2$
(`main.tex:170, 702`, `fmt:continuation-loss`, `eq:continuation-risk`). -/
@[expose] public noncomputable def sqLoss {d : ℕ} (o y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖o - y‖ ^ 2

public theorem sqLoss_nonneg {d : ℕ} (o y : EuclideanSpace ℝ (Fin d)) : 0 ≤ sqLoss o y := by
  unfold sqLoss
  positivity

/-- Offline minimum loss $m = \min_{a \in \mathcal{A}} \ell(a)$ over a finite nonempty action menu
(`main.tex:171, 703`, `fmt:continuation-loss`, `eq:continuation-risk`). -/
@[expose] public def minLoss {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ℓ

public theorem minLoss_le {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → ℝ) (a : A) :
    minLoss ℓ ≤ ℓ a :=
  Finset.inf'_le ℓ (Finset.mem_univ a)

public theorem le_minLoss {A : Type*} [Fintype A] [Nonempty A] {ℓ : A → ℝ} {c : ℝ}
    (h : ∀ a : A, c ≤ ℓ a) : c ≤ minLoss ℓ :=
  (Finset.le_inf'_iff Finset.univ_nonempty ℓ).mpr fun a _ ↦ h a

/-- Router regret $\mathfrak{r} = \ell(a) - m \ge 0$
(`main.tex:172, 704`, `fmt:continuation-loss`, `eq:continuation-risk`). -/
@[expose] public def regret {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → ℝ) (a : A) : ℝ :=
  ℓ a - minLoss ℓ

public theorem regret_nonneg {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → ℝ) (a : A) :
    0 ≤ regret ℓ a :=
  sub_nonneg.mpr (minLoss_le ℓ a)

/-- Fixed-action replacement term $\ell_M(a_F) - \ell_F(a_F)$
(`main.tex:178, 713`, `fmt:continuation-decomposition`, `eq:replacement-reallocation`). -/
@[expose] public def fixedActionTerm {A : Type*} (ℓF ℓM : A → ℝ) (aF : A) : ℝ :=
  ℓM aF - ℓF aF

/-- Reallocation term $\ell_M(a_M) - \ell_M(a_F)$
(`main.tex:179, 714`, `fmt:continuation-decomposition`, `eq:replacement-reallocation`). -/
@[expose] public def reallocationTerm {A : Type*} (ℓM : A → ℝ) (aF aM : A) : ℝ :=
  ℓM aM - ℓM aF

end

end Papers.arxiv_2610_14413
