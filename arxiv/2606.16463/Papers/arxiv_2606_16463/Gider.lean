module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2606_16463.Glerp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Recursive GIDER Interpolation on $\mathrm{Gr}(r, m)$

This module formalizes Section 4 (`\label{sec:gider}`) of Shingyu Leung, *"Geodesic
Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"*
(`arXiv:2606.16463v1`):

1. **Neville weights and recursive `GIDER` (`nevilleWeight`, `giderIter`, `gider`)**:
   Definition 4.1 (`\label{def:gider}`) replacing each affine step in Neville's algorithm by
   `glerp`, together with low-order specializations (`gider_zero`, `gider_one`, `gider_two`).
2. **Euclidean specialization (`affineInterp`, `nevilleIter`, `neville`)**:
   reduction on normed vector spaces to the classical Neville algorithm, quadratic Lagrange formula
   (`neville_two_uniform`), and polynomial interpolation equivalence (`neville_eq_lagrange_eval`).
3. **Extrapolation bound (`lambdaBound`)**:
   the parameter bound $\Lambda_n = \max_{1 \le k \le n} \max_{0 \le j \le n-k}
   \sup_{t \in [t_0, t_n]} |\lambda_j^k(t)|$, its endpoint characterization, and $\Lambda_n \le n$
   for uniform grids (`lambdaBound_uniform_le`).
4. **Quantitative admissibility (Proposition 4.3, `\label{prop:quantitative_admissibility}`)**:
   `admissibilityCoeff`, `quantitative_admissibility`, `quantitative_admissibility_margin`, and
   the smooth-curve velocity bound `quantitative_admissibility_of_smooth_curve` ($A = n V$).
5. **Interpolation property (Proposition 4.4, `\label{prop:interpolation_property}`)**:
   `giderIter_interpolation`, `gider_interpolation`, and the admissibility corollary
   `gider_interpolation_of_quantitative_admissibility`.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 4 (`\label{sec:gider}`): Definition 4.1 (`\label{def:gider}`), Section 4.1
    ($\mathrm{GIDER}_2$ and Euclidean Lagrange reduction), Remark 4.2 ($\Lambda_n \le n$),
    Proposition 4.3 (`\label{prop:quantitative_admissibility}`), smooth-curve corollary, and
    Section 4.2 / Proposition 4.4 (`\label{prop:interpolation_property}`).
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Neville Weights, Sequence Extension, and Recursive GIDER (Definition 4.1) -/

/-- Neville interpolation/extrapolation weight
$\lambda_j^k(t) = \frac{t - t_j}{t_{j+k} - t_j}$. -/
def nevilleWeight (tNodes : ℕ → ℝ) (k j : ℕ) (t : ℝ) : ℝ :=
  (t - tNodes j) / (tNodes (j + k) - tNodes j)

/-- Unapplied definitional equation for `nevilleWeight`. -/
theorem nevilleWeight_def :
    nevilleWeight = fun (tNodes : ℕ → ℝ) (k j : ℕ) (t : ℝ) ↦
      (t - tNodes j) / (tNodes (j + k) - tNodes j) := by rfl

/-- Evaluation of `nevilleWeight` at the left node $t = t_j$: $\lambda_j^k(t_j) = 0$. -/
@[simp]
theorem nevilleWeight_left (tNodes : ℕ → ℝ) (k j : ℕ) :
    nevilleWeight tNodes k j (tNodes j) = 0 := by simp [nevilleWeight]

/-- Evaluation of `nevilleWeight` at the right node $t = t_{j+k}$ when $t_{j+k} \ne t_j$:
$\lambda_j^k(t_{j+k}) = 1$. -/
theorem nevilleWeight_right {tNodes : ℕ → ℝ} {k j : ℕ} (hne : tNodes (j + k) ≠ tNodes j) :
    nevilleWeight tNodes k j (tNodes (j + k)) = 1 := by
  simp only [nevilleWeight]; exact div_self (sub_ne_zero.2 hne)

/-- On a uniform grid $t_j = t_0 + j h$ with $h \ne 0$ and $k \ne 0$,
$\lambda_j^k(t_0 + h \sigma) = (\sigma - j) / k$. -/
theorem nevilleWeight_uniform {t₀ h : ℝ} (hh : h ≠ 0) {k j : ℕ} (hk : k ≠ 0) (σ : ℝ) :
    nevilleWeight (fun i ↦ t₀ + (i : ℝ) * h) k j (t₀ + h * σ) = (σ - (j : ℝ)) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [nevilleWeight, Nat.cast_add]
  rw [show t₀ + h * σ - (t₀ + (j : ℝ) * h) = (σ - (j : ℝ)) * h by ring,
    show t₀ + ((j : ℝ) + (k : ℝ)) * h - (t₀ + (j : ℝ) * h) = (k : ℝ) * h by ring]
  field_simp [hh, hk_ne]

/-- Canonical extension of `Fin (n + 1) → α` to `ℕ → α`, returning `f 0` for `j > n`. -/
def extendSeq {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (j : ℕ) : α :=
  if hj : j < n + 1 then f ⟨j, hj⟩ else f 0

/-- Unapplied definitional equation for `extendSeq`. -/
theorem extendSeq_def {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    extendSeq f = fun j ↦ if hj : j < n + 1 then f ⟨j, hj⟩ else f 0 := by rfl

/-- Evaluation of `extendSeq` at a bounded index `j < n + 1`. -/
theorem extendSeq_of_lt {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) {j : ℕ} (hj : j < n + 1) :
    extendSeq f j = f ⟨j, hj⟩ := by simp [extendSeq, hj]

/-- Evaluation of `extendSeq` at a `Fin (n + 1)` index. -/
@[simp]
theorem extendSeq_coe {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    extendSeq f i = f i := by simp [extendSeq, i.isLt]

/-- Evaluation of `extendSeq` at `0`. -/
@[simp]
theorem extendSeq_zero {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    extendSeq f 0 = f 0 := by simp [extendSeq]

/-- Recursive intermediate `GIDER` tableau $\mathcal{I}_j^k(t)$ on `Grassmannian r m`:
$\mathcal{I}_j^0(t) = \mathcal{Y}_j$ and
$\mathcal{I}_j^k(t) = \mathrm{GLERP}(\mathcal{I}_j^{k-1}(t), \mathcal{I}_{j+1}^{k-1}(t);
\lambda_j^k(t))$. -/
def giderIter {r m : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) :
    ℕ → ℕ → ℝ → Grassmannian r m
  | 0, j, _ => Y j
  | k + 1, j, t =>
      glerp (giderIter Y tNodes k j t) (giderIter Y tNodes k (j + 1) t)
        (nevilleWeight tNodes (k + 1) j t)

/-- Base level $k = 0$ of `giderIter`: $\mathcal{I}_j^0(t) = \mathcal{Y}_j$. -/
@[simp]
theorem giderIter_zero {r m : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) (j : ℕ)
    (t : ℝ) : giderIter Y tNodes 0 j t = Y j := by rfl

/-- Recursive step of `giderIter`:
$\mathcal{I}_j^{k+1}(t) = \mathrm{GLERP}(\mathcal{I}_j^k(t), \mathcal{I}_{j+1}^k(t);
\lambda_j^{k+1}(t))$. -/
@[simp]
theorem giderIter_succ {r m : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ) (k j : ℕ)
    (t : ℝ) :
    giderIter Y tNodes (k + 1) j t =
      glerp (giderIter Y tNodes k j t) (giderIter Y tNodes k (j + 1) t)
        (nevilleWeight tNodes (k + 1) j t) := by rfl

/-- Recursive $n$-th order Grassmann geodesic interpolant
$\mathrm{GIDER}_n(\mathcal{Y}_0, \dots, \mathcal{Y}_n; t) = \mathcal{I}_0^n(t)$. -/
def gider {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ)
    (t : ℝ) : Grassmannian r m :=
  giderIter (extendSeq Y) (extendSeq tNodes) n 0 t

/-- Definitional equation for `gider`. -/
theorem gider_def {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    gider Y tNodes t = giderIter (extendSeq Y) (extendSeq tNodes) n 0 t := by rfl

/-- Order-$0$ `GIDER` is constant: $\mathrm{GIDER}_0(\mathcal{Y}_0; t) = \mathcal{Y}_0$. -/
@[simp]
theorem gider_zero {r m : ℕ} (Y : Fin 1 → Grassmannian r m) (tNodes : Fin 1 → ℝ) (t : ℝ) :
    gider Y tNodes t = Y 0 := by simp [gider]

/-- Order-$1$ `GIDER` coincides with `GLERP`:
$\mathrm{GIDER}_1(\mathcal{Y}_0, \mathcal{Y}_1; t) =
\mathrm{GLERP}(\mathcal{Y}_0, \mathcal{Y}_1; (t - t_0)/(t_1 - t_0))$. -/
@[simp]
theorem gider_one {r m : ℕ} (Y : Fin 2 → Grassmannian r m) (tNodes : Fin 2 → ℝ) (t : ℝ) :
    gider Y tNodes t = glerp (Y 0) (Y 1) ((t - tNodes 0) / (tNodes 1 - tNodes 0)) := by
  simp [gider, nevilleWeight, extendSeq_of_lt tNodes (by omega : 1 < 2),
    extendSeq_of_lt Y (by omega : 1 < 2)]

/-! ### 2. The Case of $\mathrm{GIDER}_2$ and Euclidean Neville Specialization (Section 4.1) -/

private lemma nevilleWeight_three_uniform (tNodes : Fin 3 → ℝ) {h : ℝ} (hh : h ≠ 0)
    (ht₁ : tNodes 1 = tNodes 0 + h) (ht₂ : tNodes 2 = tNodes 0 + 2 * h) (τ : ℝ) :
    nevilleWeight (extendSeq tNodes) 1 0 (tNodes 0 + 2 * h * τ) = 2 * τ ∧
    nevilleWeight (extendSeq tNodes) 1 1 (tNodes 0 + 2 * h * τ) = 2 * τ - 1 ∧
    nevilleWeight (extendSeq tNodes) 2 0 (tNodes 0 + 2 * h * τ) = τ := by
  have h0 : extendSeq tNodes 0 = tNodes 0 := extendSeq_zero tNodes
  have h1 : extendSeq tNodes 1 = tNodes 0 + h := by
    rw [extendSeq_of_lt tNodes (by omega)]; exact ht₁
  have h2 : extendSeq tNodes 2 = tNodes 0 + 2 * h := by
    rw [extendSeq_of_lt tNodes (by omega)]; exact ht₂
  refine ⟨?_, ?_, ?_⟩ <;> simp only [nevilleWeight, h0, h1, h2]
  · rw [show tNodes 0 + 2 * h * τ - tNodes 0 = (2 * τ) * h by ring,
      show tNodes 0 + h - tNodes 0 = h by ring]; field_simp [hh]
  · rw [show tNodes 0 + 2 * h * τ - (tNodes 0 + h) = (2 * τ - 1) * h by ring,
      show tNodes 0 + 2 * h - (tNodes 0 + h) = h by ring]; field_simp [hh]
  · rw [show tNodes 0 + 2 * h * τ - tNodes 0 = τ * (2 * h) by ring,
      show tNodes 0 + 2 * h - tNodes 0 = 2 * h by ring]; field_simp [hh]

/-- Explicit nested-`GLERP` formula for $\mathrm{GIDER}_2$ on three uniform nodes
$t_1 = t_0 + h$, $t_2 = t_0 + 2 h$ ($h \ne 0$) at $t = t_0 + 2 h \tau$:
$\mathrm{GIDER}_2(\mathcal{Y}_0, \mathcal{Y}_1, \mathcal{Y}_2; t_0 + 2 h \tau) =
\mathrm{GLERP}(\mathrm{GLERP}(\mathcal{Y}_0, \mathcal{Y}_1; 2\tau),
\mathrm{GLERP}(\mathcal{Y}_1, \mathcal{Y}_2; 2\tau - 1); \tau)$. -/
theorem gider_two {r m : ℕ} (Y : Fin 3 → Grassmannian r m) (tNodes : Fin 3 → ℝ) {h : ℝ}
    (hh : h ≠ 0) (ht₁ : tNodes 1 = tNodes 0 + h) (ht₂ : tNodes 2 = tNodes 0 + 2 * h)
    (τ : ℝ) :
    gider Y tNodes (tNodes 0 + 2 * h * τ) =
      glerp (glerp (Y 0) (Y 1) (2 * τ)) (glerp (Y 1) (Y 2) (2 * τ - 1)) τ := by
  obtain ⟨hw10, hw11, hw20⟩ := nevilleWeight_three_uniform tNodes hh ht₁ ht₂ τ
  simp only [gider, giderIter_succ, giderIter_zero, hw10, hw11, hw20,
    extendSeq_of_lt Y (by omega : 0 < 3), extendSeq_of_lt Y (by omega : 1 < 3),
    extendSeq_of_lt Y (by omega : 2 < 3)]
  rfl

/-- Affine linear interpolation $(1 - \tau) x + \tau y$ in a real normed vector space. -/
def affineInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (τ : ℝ) : E :=
  (1 - τ) • x + τ • y

/-- Definitional equation for `affineInterp`. -/
theorem affineInterp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E)
    (τ : ℝ) : affineInterp x y τ = (1 - τ) • x + τ • y := by rfl

/-- Left endpoint of `affineInterp`. -/
@[simp]
theorem affineInterp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    affineInterp x y 0 = x := by simp [affineInterp]

/-- Right endpoint of `affineInterp`. -/
@[simp]
theorem affineInterp_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    affineInterp x y 1 = y := by simp [affineInterp]

/-- Self-interpolation identity for `affineInterp`. -/
@[simp]
theorem affineInterp_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
    (τ : ℝ) : affineInterp x x τ = x := by
  rw [affineInterp, ← add_smul, sub_add_cancel, one_smul]

/-- Euclidean Neville tableau obtained by replacing `glerp` in `giderIter` with `affineInterp`. -/
def nevilleIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : ℕ → E)
    (tNodes : ℕ → ℝ) : ℕ → ℕ → ℝ → E
  | 0, j, _ => y j
  | k + 1, j, t =>
      affineInterp (nevilleIter y tNodes k j t) (nevilleIter y tNodes k (j + 1) t)
        (nevilleWeight tNodes (k + 1) j t)

/-- Base level $k = 0$ of `nevilleIter`. -/
@[simp]
theorem nevilleIter_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : ℕ → E)
    (tNodes : ℕ → ℝ) (j : ℕ) (t : ℝ) : nevilleIter y tNodes 0 j t = y j := by rfl

/-- Recursive step of `nevilleIter`. -/
@[simp]
theorem nevilleIter_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : ℕ → E)
    (tNodes : ℕ → ℝ) (k j : ℕ) (t : ℝ) :
    nevilleIter y tNodes (k + 1) j t =
      affineInterp (nevilleIter y tNodes k j t) (nevilleIter y tNodes k (j + 1) t)
        (nevilleWeight tNodes (k + 1) j t) := by rfl

/-- Classical $n$-th order Neville polynomial interpolant on a finite sample in a real normed
space. -/
def neville {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (y : Fin (n + 1) → E) (tNodes : Fin (n + 1) → ℝ) (t : ℝ) : E :=
  nevilleIter (extendSeq y) (extendSeq tNodes) n 0 t

/-- Definitional equation for `neville`. -/
theorem neville_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (y : Fin (n + 1) → E) (tNodes : Fin (n + 1) → ℝ) (t : ℝ) :
    neville y tNodes t = nevilleIter (extendSeq y) (extendSeq tNodes) n 0 t := by rfl

/-- Order-$0$ Euclidean Neville interpolant is constant. -/
@[simp]
theorem neville_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Fin 1 → E) (tNodes : Fin 1 → ℝ) (t : ℝ) : neville y tNodes t = y 0 := by simp [neville]

/-- Order-$1$ Euclidean Neville interpolant is `affineInterp`. -/
@[simp]
theorem neville_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Fin 2 → E) (tNodes : Fin 2 → ℝ) (t : ℝ) :
    neville y tNodes t = affineInterp (y 0) (y 1) ((t - tNodes 0) / (tNodes 1 - tNodes 0)) := by
  simp [neville, nevilleWeight, extendSeq_of_lt tNodes (by omega : 1 < 2),
    extendSeq_of_lt y (by omega : 1 < 2)]

/-- Euclidean specialization of $\mathrm{GIDER}_2$ on uniform nodes $t_1 = t_0 + h$,
$t_2 = t_0 + 2h$ ($h \ne 0$) at $t = t_0 + 2 h \tau$:
$(1 - \tau)(1 - 2\tau) y_0 + 4\tau(1 - \tau) y_1 + \tau(2\tau - 1) y_2$. -/
theorem neville_two_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Fin 3 → E) (tNodes : Fin 3 → ℝ) {h : ℝ} (hh : h ≠ 0)
    (ht₁ : tNodes 1 = tNodes 0 + h) (ht₂ : tNodes 2 = tNodes 0 + 2 * h) (τ : ℝ) :
    neville y tNodes (tNodes 0 + 2 * h * τ) =
      ((1 - τ) * (1 - 2 * τ)) • y 0 + (4 * τ * (1 - τ)) • y 1 + (τ * (2 * τ - 1)) • y 2 := by
  obtain ⟨hw10, hw11, hw20⟩ := nevilleWeight_three_uniform tNodes hh ht₁ ht₂ τ
  simp only [neville, nevilleIter_succ, nevilleIter_zero, hw10, hw11, hw20, affineInterp,
    extendSeq_of_lt y (by omega : 0 < 3), extendSeq_of_lt y (by omega : 1 < 3),
    extendSeq_of_lt y (by omega : 2 < 3)]
  change (1 - τ) • ((1 - 2 * τ) • y 0 + (2 * τ) • y 1) +
      τ • ((1 - (2 * τ - 1)) • y 1 + (2 * τ - 1) • y 2) =
    ((1 - τ) * (1 - 2 * τ)) • y 0 + (4 * τ * (1 - τ)) • y 1 + (τ * (2 * τ - 1)) • y 2
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  calc ((1 - τ) * (1 - 2 * τ)) • y 0 + ((1 - τ) * (2 * τ)) • y 1 +
        ((τ * (1 - (2 * τ - 1))) • y 1 + (τ * (2 * τ - 1)) • y 2)
      = ((1 - τ) * (1 - 2 * τ)) • y 0 +
          ((1 - τ) * (2 * τ) + τ * (1 - (2 * τ - 1))) • y 1 + (τ * (2 * τ - 1)) • y 2 := by
          rw [add_smul]; abel
    _ = ((1 - τ) * (1 - 2 * τ)) • y 0 + (4 * τ * (1 - τ)) • y 1 + (τ * (2 * τ - 1)) • y 2 := by
          rw [show (1 - τ) * (2 * τ) + τ * (1 - (2 * τ - 1)) = 4 * τ * (1 - τ) by ring]

private lemma sum_erase_eq_sum_ite {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) (c : ℕ → ℝ) (y : ℕ → E) :
    ∑ i ∈ S.erase x, c i • y i = ∑ i ∈ S, (if i = x then (0 : ℝ) else c i) • y i := by
  rw [← Finset.add_sum_erase _ _ hx]
  simp only [↓reduceIte, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.1 hi).1]

private lemma eval_lagrange_interpolate_indicator {S : Finset ℕ} (v : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    (Lagrange.interpolate S v (fun m ↦ if m = i then (1 : ℝ) else 0)).eval t =
      if i ∈ S then (Lagrange.basis S v i).eval t else 0 := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  by_cases hi : i ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, ← Finset.add_sum_erase _ _ hi]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ↓reduceIte, one_mul, add_eq_left]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_erase.1 hm).1]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmi : m ≠ i := fun h ↦ hi (h ▸ hm)
      simp [hmi]

/-- Equivalence between `nevilleIter` on a real normed space and the Lagrange-basis expansion
over `[j, j + k]` whenever the nodes are injective. -/
theorem nevilleIter_eq_sum_lagrangeBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (y : Fin (n + 1) → E) {tNodes : Fin (n + 1) → ℝ} (hInj : Function.Injective tNodes)
    (k j : ℕ) (hjk : j + k ≤ n) (t : ℝ) :
    nevilleIter (extendSeq y) (extendSeq tNodes) k j t =
      ∑ i ∈ Finset.Icc j (j + k),
        (Lagrange.basis (Finset.Icc j (j + k)) (extendSeq tNodes) i).eval t •
          extendSeq y i := by
  have hInjOn : Set.InjOn (extendSeq tNodes) (Finset.Icc 0 n : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc, zero_le, true_and] at ha hb
    rw [extendSeq_of_lt tNodes (Nat.lt_succ_of_le ha),
      extendSeq_of_lt tNodes (Nat.lt_succ_of_le hb)] at hab
    exact congrArg Fin.val (hInj hab)
  induction k generalizing j with
  | zero => simp [Finset.Icc_self]
  | succ k ih =>
      set S : Finset ℕ := Finset.Icc j (j + (k + 1))
      have hj_mem : j ∈ S := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
      have hjk_mem : j + (k + 1) ∈ S := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
      have hne_idx : j + (k + 1) ≠ j := by omega
      have hInjS : Set.InjOn (extendSeq tNodes) S := hInjOn.mono fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc, S] at hx ⊢; omega
      have hSerase_r : S.erase (j + (k + 1)) = Finset.Icc j (j + k) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc, S]; omega
      have hSerase_l : S.erase j = Finset.Icc (j + 1) (j + 1 + k) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc, S]; omega
      have hbd_r :
          (Lagrange.basisDivisor (extendSeq tNodes (j + (k + 1))) (extendSeq tNodes j)).eval t =
            nevilleWeight (extendSeq tNodes) (k + 1) j t := by
        simp [Lagrange.basisDivisor, nevilleWeight, inv_mul_eq_div]
      have hbd_l :
          (Lagrange.basisDivisor (extendSeq tNodes j) (extendSeq tNodes (j + (k + 1)))).eval t =
            1 - nevilleWeight (extendSeq tNodes) (k + 1) j t := by
        have hadd := congrArg (Polynomial.eval t)
          (Lagrange.basisDivisor_add_symm (hInjS.ne hjk_mem hj_mem hne_idx))
        rw [Polynomial.eval_add, Polynomial.eval_one, add_comm, hbd_r] at hadd; linarith
      rw [nevilleIter_succ, affineInterp, ih j (by omega), ih (j + 1) (by omega),
        ← hSerase_r, ← hSerase_l, sum_erase_eq_sum_ite S (j + (k + 1)) hjk_mem,
        sum_erase_eq_sum_ite S j hj_mem, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      have heval := congrArg (Polynomial.eval t) (Lagrange.interpolate_eq_add_interpolate_erase
        (r := fun m ↦ if m = i then (1 : ℝ) else 0) hInjS hjk_mem hj_mem hne_idx)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_lagrange_interpolate_indicator,
        hi, ↓reduceIte, hbd_r, hbd_l, Finset.mem_erase, and_true, ite_not] at heval
      rw [heval]; ring

/-- Equivalence between `neville` on a real normed space and the Lagrange-basis expansion on
`Fin (n + 1)`. -/
theorem neville_eq_sum_lagrangeBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (y : Fin (n + 1) → E) {tNodes : Fin (n + 1) → ℝ} (hInj : Function.Injective tNodes)
    (t : ℝ) :
    neville y tNodes t =
      ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ tNodes i).eval t • y i := by
  rw [neville, nevilleIter_eq_sum_lagrangeBasis y hInj n 0 (zero_add n).le t, zero_add]
  refine Finset.sum_bij (fun a ha ↦ ⟨a, Nat.lt_succ_of_le (Finset.mem_Icc.1 ha).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext_iff.1 h)
    (fun i _ ↦ ⟨i.1, Finset.mem_Icc.2 ⟨Nat.zero_le _, Nat.le_of_lt_succ i.isLt⟩, rfl⟩)
    fun a ha ↦ ?_
  have ha_lt : a < n + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.1 ha).2
  rw [extendSeq_of_lt y ha_lt]; congr 2; rw [Lagrange.basis, Lagrange.basis]
  refine Finset.prod_bij (fun b hb ↦ ⟨b, Nat.lt_succ_of_le (Finset.mem_Icc.1
      (Finset.mem_erase.1 hb).2).2⟩)
    (fun b hb ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hb).1 (congrArg Fin.val h),
      Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Fin.ext_iff.1 h)
    (fun j hj ↦ ⟨j.1, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h),
      Finset.mem_Icc.2 ⟨Nat.zero_le _, Nat.le_of_lt_succ j.isLt⟩⟩, rfl⟩) fun b hb ↦ ?_
  have hb_lt : b < n + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.1 (Finset.mem_erase.1 hb).2).2
  rw [extendSeq_of_lt tNodes ha_lt, extendSeq_of_lt tNodes hb_lt]

/-- Scalar equivalence between `nevilleIter` and `Lagrange.interpolate` on `[j, j + k]`. -/
theorem nevilleIter_eq_lagrange_eval {n : ℕ} (y : Fin (n + 1) → ℝ) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes) (k j : ℕ) (hjk : j + k ≤ n) (t : ℝ) :
    nevilleIter (extendSeq y) (extendSeq tNodes) k j t =
      (Lagrange.interpolate (Finset.Icc j (j + k)) (extendSeq tNodes) (extendSeq y)).eval t := by
  rw [nevilleIter_eq_sum_lagrangeBasis y hInj k j hjk t, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul,
    mul_comm]

/-- Scalar equivalence between `neville` and `Lagrange.interpolate` on `Fin (n + 1)`. -/
theorem neville_eq_lagrange_eval {n : ℕ} (y : Fin (n + 1) → ℝ) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes) (t : ℝ) :
    neville y tNodes t = (Lagrange.interpolate Finset.univ tNodes y).eval t := by
  rw [neville_eq_sum_lagrangeBasis y hInj t, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul,
    mul_comm]

/-! ### 3. Extrapolation Bound $\Lambda_n$ (Remark, Section 4.1) -/

/-- Extrapolation parameter bound
$\Lambda_n = \max_{1 \le k \le n} \max_{0 \le j \le n-k}
\sup_{t \in [t_0, t_n]} |\lambda_j^k(t)|$ on `tNodes : Fin (n + 1) → ℝ`. -/
def lambdaBound (n : ℕ) (tNodes : Fin (n + 1) → ℝ) : ℝ :=
  NNReal.toReal ((Finset.Icc 1 n).sup fun k ↦
    (Finset.Icc 0 (n - k)).sup fun j ↦
      (⟨sSup ((fun t ↦ |nevilleWeight (extendSeq tNodes) k j t|) ''
          Set.Icc (tNodes 0) (tNodes (Fin.last n))),
        Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)⟩ : NNReal))

/-- Nonnegativity of `lambdaBound`. -/
theorem lambdaBound_nonneg (n : ℕ) (tNodes : Fin (n + 1) → ℝ) :
    0 ≤ lambdaBound n tNodes := by exact NNReal.coe_nonneg _

private lemma abs_nevilleWeight_le_max_endpoints (tNodes : ℕ → ℝ) (k j : ℕ) {a b t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    |nevilleWeight tNodes k j t| ≤
      max |nevilleWeight tNodes k j a| |nevilleWeight tNodes k j b| := by
  set c : ℝ := tNodes j
  set d : ℝ := tNodes (j + k) - tNodes j
  have hnum : |t - c| ≤ max |a - c| |b - c| :=
    abs_le.2 ⟨by linarith [ht.1, neg_le_abs (a - c), le_max_left |a - c| |b - c|],
      by linarith [ht.2, le_abs_self (b - c), le_max_right |a - c| |b - c|]⟩
  simp only [nevilleWeight, abs_div]
  rcases le_total |a - c| |b - c| with h | h
  · rw [max_eq_right h] at hnum
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg d)).trans (le_max_right _ _)
  · rw [max_eq_left h] at hnum
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg d)).trans (le_max_left _ _)

private lemma bddAbove_abs_nevilleWeight (tNodes : ℕ → ℝ) (k j : ℕ) (a b : ℝ) :
    BddAbove ((fun s ↦ |nevilleWeight tNodes k j s|) '' Set.Icc a b) :=
  ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact abs_nevilleWeight_le_max_endpoints _ k j hs⟩

/-- When $t_0 \le t_n$, `lambdaBound` equals the maximum of the endpoint values
$\max_{1 \le k \le n} \max_{0 \le j \le n-k} \max(|\lambda_j^k(t_0)|, |\lambda_j^k(t_n)|)$. -/
theorem lambdaBound_eq_max_endpoints (n : ℕ) {tNodes : Fin (n + 1) → ℝ}
    (ht : tNodes 0 ≤ tNodes (Fin.last n)) :
    lambdaBound n tNodes =
      NNReal.toReal ((Finset.Icc 1 n).sup fun k ↦
        (Finset.Icc 0 (n - k)).sup fun j ↦
          (⟨max |nevilleWeight (extendSeq tNodes) k j (tNodes 0)|
              |nevilleWeight (extendSeq tNodes) k j (tNodes (Fin.last n))|,
            le_max_of_le_left (abs_nonneg _)⟩ : NNReal)) := by
  dsimp only [lambdaBound]; congr 1
  refine Finset.sup_congr rfl fun k _ ↦ Finset.sup_congr rfl fun j _ ↦ ?_
  ext
  have hbdd := bddAbove_abs_nevilleWeight (extendSeq tNodes) k j (tNodes 0) (tNodes (Fin.last n))
  refine le_antisymm (csSup_le ⟨_, ⟨tNodes 0, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_)
    (max_le (le_csSup hbdd ⟨tNodes 0, ⟨le_rfl, ht⟩, rfl⟩)
      (le_csSup hbdd ⟨tNodes (Fin.last n), ⟨ht, le_rfl⟩, rfl⟩))
  rintro _ ⟨s, hs, rfl⟩; exact abs_nevilleWeight_le_max_endpoints (extendSeq tNodes) k j hs

/-- Uniform bound on intermediate weights over $[t_0, t_n]$:
$|\lambda_j^k(t)| \le \Lambda_n$ for all $1 \le k$, $j + k \le n$, and $t \in [t_0, t_n]$. -/
theorem abs_nevilleWeight_le_lambdaBound {n : ℕ} (tNodes : Fin (n + 1) → ℝ)
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j + k ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n))) :
    |nevilleWeight (extendSeq tNodes) k j t| ≤ lambdaBound n tNodes := by
  have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hk, by omega⟩
  have hj_mem : j ∈ Finset.Icc 0 (n - k) := Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
  have hbdd := bddAbove_abs_nevilleWeight (extendSeq tNodes) k j (tNodes 0) (tNodes (Fin.last n))
  have hsup1 := le_csSup hbdd ⟨t, ht, rfl⟩
  let f : ℕ → ℕ → NNReal := fun k j ↦
    ⟨sSup ((fun s ↦ |nevilleWeight (extendSeq tNodes) k j s|) ''
        Set.Icc (tNodes 0) (tNodes (Fin.last n))),
      Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact abs_nonneg _)⟩
  dsimp only [lambdaBound]
  exact hsup1.trans (NNReal.coe_le_coe.2 ((Finset.le_sup hj_mem).trans
    (Finset.le_sup (f := fun k' ↦ (Finset.Icc 0 (n - k')).sup (f k')) hk_mem)))

/-- For equally spaced nodes $t_i = t_0 + i h$ ($0 < h$), the extrapolation constant satisfies
$\Lambda_n \le n$. -/
theorem lambdaBound_uniform_le (n : ℕ) {t₀ h : ℝ} (hh : 0 < h)
    {tNodes : Fin (n + 1) → ℝ} (ht_unif : ∀ i : Fin (n + 1), tNodes i = t₀ + (i : ℝ) * h) :
    lambdaBound n tNodes ≤ n := by
  have ht0 : tNodes 0 = t₀ := by simp [ht_unif 0]
  have htn : tNodes (Fin.last n) = t₀ + (n : ℝ) * h := by simp [ht_unif (Fin.last n)]
  have ht0n : tNodes 0 ≤ tNodes (Fin.last n) := by
    rw [ht0, htn]; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  rw [lambdaBound_eq_max_endpoints n ht0n]
  have hnode_le : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 0 (n - k),
      ∀ s ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n)),
        |nevilleWeight (extendSeq tNodes) k j s| ≤ (n : ℝ) := by
    intro k hk j hj s hs
    simp only [Finset.mem_Icc] at hk hj
    have hj_lt : j < n + 1 := by omega
    have hjk_lt : j + k < n + 1 := by omega
    let σ : ℝ := (s - t₀) / h
    have hs_eq : s = t₀ + h * σ := by dsimp only [σ]; field_simp [hh.ne']; ring
    have hσ_lo : 0 ≤ σ := div_nonneg (sub_nonneg.2 (ht0 ▸ hs.1)) hh.le
    have hσ_hi : σ ≤ (n : ℝ) := (div_le_iff₀ hh).2 (by linarith [htn ▸ hs.2])
    have hw_eq : nevilleWeight (extendSeq tNodes) k j s = (σ - (j : ℝ)) / (k : ℝ) := by
      rw [nevilleWeight, extendSeq_of_lt tNodes hj_lt, extendSeq_of_lt tNodes hjk_lt,
        ht_unif ⟨j, hj_lt⟩, ht_unif ⟨j + k, hjk_lt⟩, hs_eq]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [Nat.cast_add]
      rw [show t₀ + h * σ - (t₀ + (j : ℝ) * h) = (σ - (j : ℝ)) * h by ring,
        show t₀ + ((j : ℝ) + (k : ℝ)) * h - (t₀ + (j : ℝ) * h) = (k : ℝ) * h by ring]
      field_simp [hh.ne', hk_ne]
    rw [hw_eq, abs_div, abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
    have hj_le_n : (j : ℝ) ≤ n := Nat.cast_le.2 (by omega)
    have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    exact (div_le_self (abs_nonneg _) hk_ge_one).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  have hle :
      ((Finset.Icc 1 n).sup fun k ↦
        (Finset.Icc 0 (n - k)).sup fun j ↦
          (⟨max |nevilleWeight (extendSeq tNodes) k j (tNodes 0)|
              |nevilleWeight (extendSeq tNodes) k j (tNodes (Fin.last n))|,
            le_max_of_le_left (abs_nonneg _)⟩ : NNReal)) ≤
        ⟨(n : ℝ), Nat.cast_nonneg n⟩ :=
    Finset.sup_le fun k hk ↦ Finset.sup_le fun j hj ↦
      max_le (hnode_le k hk j hj (tNodes 0) ⟨le_rfl, ht0n⟩)
        (hnode_le k hk j hj (tNodes (Fin.last n)) ⟨ht0n, le_rfl⟩)
  exact NNReal.coe_le_coe.2 hle

/-! ### 4. Quantitative Admissibility (Proposition 4.3 and Smooth-Curve Corollary) -/

/-- Recursive distance-growth coefficient $C_0 = A$, $C_{k+1} = (1 + 2\Lambda) C_k$ for
quantitative admissibility bounds. -/
def admissibilityCoeff (A Λ : ℝ) : ℕ → ℝ
  | 0 => A
  | k + 1 => (1 + 2 * Λ) * admissibilityCoeff A Λ k

/-- Base coefficient $C_0 = A$. -/
@[simp]
theorem admissibilityCoeff_zero (A Λ : ℝ) : admissibilityCoeff A Λ 0 = A := by rfl

/-- Recursive coefficient $C_{k+1} = (1 + 2\Lambda) C_k$. -/
@[simp]
theorem admissibilityCoeff_succ (A Λ : ℝ) (k : ℕ) :
    admissibilityCoeff A Λ (k + 1) = (1 + 2 * Λ) * admissibilityCoeff A Λ k := by rfl

/-- Nonnegativity of `admissibilityCoeff` when $0 \le A$ and $0 \le \Lambda$. -/
theorem admissibilityCoeff_nonneg {A Λ : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (k : ℕ) :
    0 ≤ admissibilityCoeff A Λ k := by
  induction k with
  | zero => exact hA
  | succ _ ih => exact mul_nonneg (by linarith) ih

/-- Monotonicity of `admissibilityCoeff` in $k$ when $0 \le A$ and $0 \le \Lambda$. -/
theorem admissibilityCoeff_mono {A Λ : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) {j k : ℕ} (hjk : j ≤ k) :
    admissibilityCoeff A Λ j ≤ admissibilityCoeff A Λ k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
      exact ih.trans (le_mul_of_one_le_left (admissibilityCoeff_nonneg hA hΛ m) (by linarith))

private lemma admissibilityCoeff_mul_le {A Λ h : ℝ} (hΛ : 0 ≤ Λ) (hh : 0 ≤ h)
    (hAh : 0 ≤ A * h) {j k : ℕ} (hjk : j ≤ k) :
    admissibilityCoeff A Λ j * h ≤ admissibilityCoeff A Λ k * h := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  · exact mul_le_mul_of_nonneg_right
      (admissibilityCoeff_mono (nonneg_of_mul_nonneg_left hAh hh_pos) hΛ hjk) hh

private lemma dist_pair_le_two_mul {α : Type*} [PseudoMetricSpace α] {q x y : α} {C : ℝ}
    (hx : dist q x ≤ C) (hy : dist q y ≤ C) : dist x y ≤ 2 * C := by
  calc dist x y ≤ dist q x + dist q y := dist_triangle_left x y q
    _ ≤ C + C := add_le_add hx hy
    _ = 2 * C := by ring

/-- **Quantitative admissibility condition**: if $d_{\mathrm{Gr}}(q, \mathcal{Y}_j) \le A h$ for
$0 \le j \le n$ and $2 C_{n-1} h < \pi / 2$, then for every $t \in [t_0, t_n]$:
(a) every level-$k$ intermediate subspace satisfies
$d_{\mathrm{Gr}}(q, \mathcal{I}_j^k(t)) \le C_k h$;
(b) every pair $(\mathcal{I}_j^{k-1}(t), \mathcal{I}_{j+1}^{k-1}(t))$ used at level $k$
($1 \le k \le n$) has $\theta_{\max} \le d_{\mathrm{Gr}} \le 2 C_{k-1} h \le 2 C_{n-1} h < \pi / 2$,
so all principal angles are strictly acute. -/
theorem quantitative_admissibility {r m n : ℕ} (q : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ) {A h : ℝ} (hh : 0 ≤ h)
    (hA : ∀ j : Fin (n + 1), dist q (Y j) ≤ A * h)
    (hcut : 2 * admissibilityCoeff A (lambdaBound n tNodes) (n - 1) * h < Real.pi / 2) :
    let Λ := lambdaBound n tNodes
    ∀ t ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n)),
      (∀ k ≤ n, ∀ j, j + k ≤ n →
        dist q (giderIter (extendSeq Y) (extendSeq tNodes) k j t) ≤
          admissibilityCoeff A Λ k * h) ∧
      (∀ k, 1 ≤ k → k ≤ n → ∀ j, j + k ≤ n →
        let x := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) j t
        let y := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) (j + 1) t
        x.toEuclidean.maxPrincipalAngle y.toEuclidean ≤ dist x y ∧
        dist x y ≤ 2 * admissibilityCoeff A Λ (k - 1) * h ∧
        2 * admissibilityCoeff A Λ (k - 1) * h ≤ 2 * admissibilityCoeff A Λ (n - 1) * h ∧
        ∀ a : Fin r, principalAnglesVec x y a < Real.pi / 2) := by
  intro Λ t ht
  have hΛ : 0 ≤ Λ := lambdaBound_nonneg n tNodes
  have hAh : 0 ≤ A * h := dist_nonneg.trans (hA 0)
  have hlevel : ∀ k ≤ n, ∀ j, j + k ≤ n →
      dist q (giderIter (extendSeq Y) (extendSeq tNodes) k j t) ≤
        admissibilityCoeff A Λ k * h := by
    intro k hk
    induction k with
    | zero =>
        intro j hj
        have hj_lt : j < n + 1 := Nat.lt_succ_of_le (by omega)
        rw [giderIter_zero, extendSeq_of_lt Y hj_lt, admissibilityCoeff_zero]; exact hA ⟨j, hj_lt⟩
    | succ k ih =>
        intro j hj
        have hkx := ih (by omega) j (by omega)
        have hky := ih (by omega) (j + 1) (by omega)
        set x := giderIter (extendSeq Y) (extendSeq tNodes) k j t
        set y := giderIter (extendSeq Y) (extendSeq tNodes) k (j + 1) t
        have hxy : dist x y ≤ 2 * admissibilityCoeff A Λ k * h := by
          simpa [mul_assoc] using dist_pair_le_two_mul hkx hky
        have hk_mono : 2 * admissibilityCoeff A Λ k * h ≤
            2 * admissibilityCoeff A Λ (n - 1) * h := by
          linarith [admissibilityCoeff_mul_le (Λ := Λ) hΛ hh hAh (by omega : k ≤ n - 1)]
        have hacute := forall_principalAnglesVec_lt_pi_div_two_of_dist_lt
          ((hxy.trans hk_mono).trans_lt hcut)
        have hglerp := dist_glerp_left_le hacute (nevilleWeight (extendSeq tNodes) (k + 1) j t)
        have hw := abs_nevilleWeight_le_lambdaBound tNodes (Nat.succ_pos k) hj ht
        calc dist q (giderIter (extendSeq Y) (extendSeq tNodes) (k + 1) j t)
            ≤ dist q x + dist x (glerp x y (nevilleWeight (extendSeq tNodes) (k + 1) j t)) :=
                dist_triangle q x _
          _ ≤ dist q x + |nevilleWeight (extendSeq tNodes) (k + 1) j t| * dist x y :=
                add_le_add le_rfl hglerp
          _ ≤ dist q x + Λ * dist x y :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hw dist_nonneg)
          _ ≤ admissibilityCoeff A Λ k * h + Λ * (2 * admissibilityCoeff A Λ k * h) :=
                add_le_add hkx (mul_le_mul_of_nonneg_left hxy hΛ)
          _ = admissibilityCoeff A Λ (k + 1) * h := by rw [admissibilityCoeff_succ]; ring
  refine ⟨hlevel, fun k hk1 hkn j hj ↦ ?_⟩
  set x := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) j t
  set y := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) (j + 1) t
  have hxy : dist x y ≤ 2 * admissibilityCoeff A Λ (k - 1) * h := by
    simpa [mul_assoc] using dist_pair_le_two_mul (hlevel (k - 1) (by omega) j (by omega))
      (hlevel (k - 1) (by omega) (j + 1) (by omega))
  have hk_mono : 2 * admissibilityCoeff A Λ (k - 1) * h ≤
      2 * admissibilityCoeff A Λ (n - 1) * h := by
    linarith [admissibilityCoeff_mul_le (Λ := Λ) hΛ hh hAh (by omega : k - 1 ≤ n - 1)]
  exact ⟨maxPrincipalAngle_le_dist x y, hxy, hk_mono,
    forall_principalAnglesVec_lt_pi_div_two_of_dist_lt ((hxy.trans hk_mono).trans_lt hcut)⟩

/-- **Quantitative admissibility margin**: if $2 C_{n-1} h \le \eta < \pi / 2$, then all
principal angles appearing in `GIDER_n` are bounded by $\eta$, hence stay at least
$\pi / 2 - \eta$ away from the cut-locus threshold $\pi / 2$. -/
theorem quantitative_admissibility_margin {r m n : ℕ} (q : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) (tNodes : Fin (n + 1) → ℝ) {A h η : ℝ} (hh : 0 ≤ h)
    (hA : ∀ j : Fin (n + 1), dist q (Y j) ≤ A * h)
    (hη_le : 2 * admissibilityCoeff A (lambdaBound n tNodes) (n - 1) * h ≤ η)
    (hη_lt : η < Real.pi / 2) :
    ∀ t ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n)),
      ∀ k, 1 ≤ k → k ≤ n → ∀ j, j + k ≤ n →
        let x := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) j t
        let y := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) (j + 1) t
        x.toEuclidean.maxPrincipalAngle y.toEuclidean ≤ η ∧
        ∀ a : Fin r, Real.pi / 2 - η ≤ Real.pi / 2 - principalAnglesVec x y a := by
  intro t ht k hk1 hkn j hj
  have hqa := (quantitative_admissibility q Y tNodes hh hA (hη_le.trans_lt hη_lt) t ht).2
    k hk1 hkn j hj
  set x := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) j t
  set y := giderIter (extendSeq Y) (extendSeq tNodes) (k - 1) (j + 1) t
  refine ⟨(hqa.1.trans (hqa.2.1.trans hqa.2.2.1)).trans hη_le, fun a ↦ ?_⟩
  linarith [((principalAnglesVec_le_dist x y a).trans (hqa.2.1.trans hqa.2.2.1)).trans hη_le]

/-- Smooth-curve velocity estimate for quantitative admissibility:
if $\gamma$ is $C^1$ on $[t_0, t_0 + n h]$ ($0 < h$, $n \ge 1$) with
$\|\dot{\gamma}(t)\| \le V$ on $[t_0, t_0 + n h]$, and $t_i = t_0 + i h$, then
$d_{\mathrm{Gr}}(\gamma(t_0), \gamma(t_i)) \le (n V) h$ for all $0 \le i \le n$. -/
theorem quantitative_admissibility_of_smooth_curve {r m n : ℕ}
    (γ : ℝ → Grassmannian r m) (t₀ h V : ℝ) (hn : 1 ≤ n) (hh : 0 < h)
    (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 1 γ (Set.Icc t₀ (t₀ + (n : ℝ) * h)))
    (hV : ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ‖TauCeti.Manifold.curveVelocityWithin (GrassmannModel r m) γ
        (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ V)
    (tNodes : Fin (n + 1) → ℝ) (ht : ∀ i : Fin (n + 1), tNodes i = t₀ + (i : ℝ) * h) :
    ∀ i : Fin (n + 1), dist (γ t₀) (γ (tNodes i)) ≤ ((n : ℝ) * V) * h := by
  have : IsContinuousRiemannianBundle (GrassmannModelSpace r m)
      (fun x : Grassmannian r m ↦ TangentSpace (GrassmannModel r m) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := GrassmannModel r m) (n := ∞)
  let s : Set ℝ := Set.Icc t₀ (t₀ + (n : ℝ) * h)
  have hs_lt : t₀ < t₀ + (n : ℝ) * h := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [mul_pos hn_pos hh]
  have hs_uniq : UniqueMDiffOn 𝓘(ℝ) s := (uniqueDiffOn_Icc hs_lt).uniqueMDiffOn
  have hvel_cont := hγ.continuousOn_norm_curveVelocityWithin hs_uniq
  intro i; rw [ht i]; set b : ℝ := t₀ + (i : ℝ) * h
  have hin : (i.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hle_b : t₀ ≤ b := by nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i.1]
  have hsub : Set.Icc t₀ b ⊆ s := Set.Icc_subset_Icc_right (by nlinarith)
  have hlen := hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hsub
  have hdist := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (GrassmannModel r m)
    (hγ.mono hsub) rfl rfl hle_b (by rw [hlen]; exact ENNReal.ofReal_ne_top)
  rw [hlen, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hle_b fun _ _ ↦
    norm_nonneg _)] at hdist
  have hint_le : ∫ t in t₀..b, ‖TauCeti.Manifold.curveVelocityWithin (GrassmannModel r m) γ s t‖ ≤
      ∫ _ in t₀..b, V :=
    intervalIntegral.integral_mono_on hle_b
      ((hvel_cont.mono hsub).intervalIntegrable_of_Icc hle_b) intervalIntegrable_const
      fun t htb ↦ hV t (hsub htb)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hV_nn : 0 ≤ V := (norm_nonneg _).trans (hV t₀ ⟨le_rfl, hs_lt.le⟩)
  calc dist (γ t₀) (γ b) ≤ (b - t₀) * V := hdist.trans hint_le
    _ ≤ ((n : ℝ) * h) * V := mul_le_mul_of_nonneg_right (by dsimp only [b]; nlinarith) hV_nn
    _ = ((n : ℝ) * V) * h := by ring

/-! ### 5. Interpolation Property (Proposition 4.4) -/

/-- Local interpolation property for `giderIter`: if the nodes are injective and all `GLERP`
pairs encountered at node $t_\ell$ ($j \le \ell \le j + k$) have strictly acute principal angles,
then $\mathcal{I}_j^k(t_\ell) = \mathcal{Y}_\ell$. -/
theorem giderIter_interpolation {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    {tNodes : Fin (n + 1) → ℝ} (hInj : Function.Injective tNodes)
    (k j : ℕ) (hjk : j + k ≤ n) (l : Fin (n + 1)) (hjl : j ≤ l.1) (hljk : l.1 ≤ j + k)
    (hacute : ∀ k' j', 1 ≤ k' → k' ≤ k → j ≤ j' → j' + k' ≤ j + k →
      ∀ a : Fin r, principalAnglesVec
        (giderIter (extendSeq Y) (extendSeq tNodes) (k' - 1) j' (tNodes l))
        (giderIter (extendSeq Y) (extendSeq tNodes) (k' - 1) (j' + 1) (tNodes l)) a <
          Real.pi / 2) :
    giderIter (extendSeq Y) (extendSeq tNodes) k j (tNodes l) = Y l := by
  induction k generalizing j with
  | zero =>
      have hlj : l.1 = j := by omega
      rw [giderIter_zero, ← hlj, extendSeq_coe]
  | succ k ih =>
      rw [giderIter_succ]
      rcases eq_or_lt_of_le hjl with hleft | hgt_left
      · have htl : tNodes l = extendSeq tNodes j := by rw [← extendSeq_coe tNodes l, ← hleft]
        rw [htl, nevilleWeight_left, glerp_zero, ← htl]
        exact ih j (by omega) hjl (by omega) fun k' j' hk1 _ hj' _ ↦
          hacute k' j' hk1 (by omega) hj' (by omega)
      · rcases eq_or_lt_of_le hljk with hright | hlt_right
        · have hne : extendSeq tNodes (j + (k + 1)) ≠ extendSeq tNodes j := by
            rw [extendSeq_of_lt tNodes (by omega : j + (k + 1) < n + 1),
              extendSeq_of_lt tNodes (by omega : j < n + 1)]
            intro h; have heq : j + (k + 1) = j := congrArg Fin.val (hInj h); omega
          have htl : tNodes l = extendSeq tNodes (j + (k + 1)) := by
            rw [← extendSeq_coe tNodes l, hright]
          rw [htl, nevilleWeight_right hne, ← htl,
            glerp_one (by simpa using hacute (k + 1) j (Nat.succ_pos k) le_rfl le_rfl le_rfl)]
          exact ih (j + 1) (by omega) (by omega) (by omega) fun k' j' hk1 _ _ _ ↦
            hacute k' j' hk1 (by omega) (by omega) (by omega)
        · have hl_ih : giderIter (extendSeq Y) (extendSeq tNodes) k j (tNodes l) = Y l :=
            ih j (by omega) hjl (by omega) fun k' j' hk1 _ hj' _ ↦
              hacute k' j' hk1 (by omega) hj' (by omega)
          have hr_ih : giderIter (extendSeq Y) (extendSeq tNodes) k (j + 1) (tNodes l) = Y l :=
            ih (j + 1) (by omega) (by omega) (by omega) fun k' j' hk1 _ _ _ ↦
              hacute k' j' hk1 (by omega) (by omega) (by omega)
          rw [hl_ih, hr_ih, glerp_self]

/-- **Interpolation property of `GIDER_n`**: whenever all intermediate `GLERP` pairs at node
$t_\ell$ have strictly acute principal angles,
$\mathrm{GIDER}_n(\mathcal{Y}_0, \dots, \mathcal{Y}_n; t_\ell) = \mathcal{Y}_\ell$. -/
theorem gider_interpolation {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    {tNodes : Fin (n + 1) → ℝ} (hInj : Function.Injective tNodes) (l : Fin (n + 1))
    (hacute : ∀ k' j', 1 ≤ k' → k' ≤ n → j' + k' ≤ n →
      ∀ a : Fin r, principalAnglesVec
        (giderIter (extendSeq Y) (extendSeq tNodes) (k' - 1) j' (tNodes l))
        (giderIter (extendSeq Y) (extendSeq tNodes) (k' - 1) (j' + 1) (tNodes l)) a <
          Real.pi / 2) :
    gider Y tNodes (tNodes l) = Y l :=
  giderIter_interpolation Y hInj n 0 (zero_add n).le l (Nat.zero_le _)
    (by simpa [zero_add] using Nat.le_of_lt_succ l.isLt)
    fun k' j' hk1 hkn _ hjk' ↦ hacute k' j' hk1 hkn (by simpa [zero_add] using hjk')

/-- **Admissible interpolation corollary**: under the quantitative admissibility condition
$2 C_{n-1} h < \pi / 2$ with all nodes inside $[t_0, t_n]$ and distinct,
$\mathrm{GIDER}_n(\mathcal{Y}_0, \dots, \mathcal{Y}_n; t_\ell) = \mathcal{Y}_\ell$ holds without
separate acuteness hypotheses. -/
theorem gider_interpolation_of_quantitative_admissibility {r m n : ℕ} (q : Grassmannian r m)
    (Y : Fin (n + 1) → Grassmannian r m) {tNodes : Fin (n + 1) → ℝ}
    (hInj : Function.Injective tNodes)
    (ht_mem : ∀ l : Fin (n + 1), tNodes l ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n)))
    {A h : ℝ} (hh : 0 ≤ h) (hA : ∀ j : Fin (n + 1), dist q (Y j) ≤ A * h)
    (hcut : 2 * admissibilityCoeff A (lambdaBound n tNodes) (n - 1) * h < Real.pi / 2)
    (l : Fin (n + 1)) :
    gider Y tNodes (tNodes l) = Y l :=
  gider_interpolation Y hInj l fun k' j' hk1 hkn hjk' ↦
    (quantitative_admissibility q Y tNodes hh hA hcut (tNodes l) (ht_mem l)).2
      k' hk1 hkn j' hjk' |>.2.2.2

end Papers.arxiv_2606_16463
