module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang and Juan Peypouquet,
   "Accelerated Backward Forward Method for Convex Optimization", arXiv:2604.26420 (2026),
   https://arxiv.org/abs/2604.26420v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Accelerated Backward Forward Method: Formulation, Fixed Points, and Optimality

Formalization of the accelerated backward-forward (`ABF`) algorithm, its coupled state recursion,
subdifferential and minimizer helpers for the convex composite objective `F(x) = f(x) + g(x)`,
asymptotic fixed-point characterization, and constancy of `∇f` on the solution set, from
Zepeng Wang and Juan Peypouquet, *Accelerated Backward Forward Method for Convex Optimization*
(`arXiv:2604.26420`).

## Main declarations

* `Papers.arxiv_2604_26420.abfGamma`, `Papers.arxiv_2604_26420.abfGamma_pos`,
  `Papers.arxiv_2604_26420.abfGamma_ne_zero`, `Papers.arxiv_2604_26420.le_abfGamma_succ`:
  proximal step-size sequence `γ_k` for `ABF`.
* `Papers.arxiv_2604_26420.IsAbfSeq`, `Papers.arxiv_2604_26420.abfState`,
  `Papers.arxiv_2604_26420.abfX`, `Papers.arxiv_2604_26420.abfY`,
  `Papers.arxiv_2604_26420.abfZ`, `Papers.arxiv_2604_26420.isAbfSeq_abf`,
  `Papers.arxiv_2604_26420.IsAbfSeq.subgradient_mem`: relational and recursive characterizations
  of `ABF` trajectories and subdifferential inclusions.
* `Papers.arxiv_2604_26420.ne_top_of_isMinOn_erealCompositeObj`,
  `Papers.arxiv_2604_26420.erealCompositeObj_eq_coe_of_isMinOn`,
  `Papers.arxiv_2604_26420.isMinOn_erealCompositeObj_iff_forall_compositeObj_le`,
  `Papers.arxiv_2604_26420.compositeObj_le_compositeObj_of_isMinOn`,
  `Papers.arxiv_2604_26420.neg_grad_mem_subdifferential_iff_isMinOn`: composite optimality
  helpers.
* `Papers.arxiv_2604_26420.asymptoticFixedPoint_iff`,
  `Papers.arxiv_2604_26420.isMinOn_of_asymptoticFixedPoint`,
  `Papers.arxiv_2604_26420.asymptoticFixedPoint_of_isMinOn`,
  `Papers.arxiv_2604_26420.asymptoticFixedPoint_iff_isMinOn`: asymptotic fixed-point
  equivalence.
* `Papers.arxiv_2604_26420.grad_eq_of_isMinOn`: constancy of `∇f` across all global minimizers
  of `f + g`.

## Source correspondence

Read against `main.tex` (lines 81–167):

* `\label{Problem: cvx_composite}` (lines 83–87):
  `Papers.arxiv_2604_26420.ne_top_of_isMinOn_erealCompositeObj`,
  `Papers.arxiv_2604_26420.erealCompositeObj_eq_coe_of_isMinOn`,
  `Papers.arxiv_2604_26420.isMinOn_erealCompositeObj_iff_forall_compositeObj_le`,
  `Papers.arxiv_2604_26420.compositeObj_le_compositeObj_of_isMinOn`,
  `Papers.arxiv_2604_26420.neg_grad_mem_subdifferential_iff_isMinOn`.
* `\label{Algo: APM}` (lines 110–119): `Papers.arxiv_2604_26420.abfGamma`,
  `Papers.arxiv_2604_26420.IsAbfSeq`, `Papers.arxiv_2604_26420.abfState`,
  `Papers.arxiv_2604_26420.abfX`, `Papers.arxiv_2604_26420.abfY`,
  `Papers.arxiv_2604_26420.abfZ`, `Papers.arxiv_2604_26420.isAbfSeq_abf`,
  `Papers.arxiv_2604_26420.IsAbfSeq.eq_abfX`, `Papers.arxiv_2604_26420.IsAbfSeq.eq_abfY`,
  `Papers.arxiv_2604_26420.IsAbfSeq.eq_abfZ`,
  `Papers.arxiv_2604_26420.IsAbfSeq.subgradient_mem`.
* `\label{Sec: fixed_point}` (lines 132–155):
  `Papers.arxiv_2604_26420.asymptoticFixedPoint_iff`,
  `Papers.arxiv_2604_26420.isMinOn_of_asymptoticFixedPoint`,
  `Papers.arxiv_2604_26420.asymptoticFixedPoint_of_isMinOn`,
  `Papers.arxiv_2604_26420.asymptoticFixedPoint_iff_isMinOn`.
* `\label{Remark:nablaf_constant}` (lines 157–166): `Papers.arxiv_2604_26420.grad_eq_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_26420

/-! ### Step-size sequence `γ_k` for the accelerated backward-forward method -/

section Gamma

/-- Proximal step-size sequence `γ_k` for `ABF`: `γ_0 = (γ₀ : ℝ)` and
`γ_{k + 1} = (1 + lam k) * s`. -/
def abfGamma (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => (γ₀ : ℝ)
  | k + 1 => (1 + lam k) * s

/-- Initial proximal step size `abfGamma s γ₀ lam 0 = (γ₀ : ℝ)`. -/
@[simp, grind =] theorem abfGamma_zero (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) :
    abfGamma s γ₀ lam 0 = (γ₀ : ℝ) := rfl

/-- Successor proximal step size `abfGamma s γ₀ lam (k + 1) = (1 + lam k) * s`. -/
@[simp, grind =] theorem abfGamma_succ (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) (k : ℕ) :
    abfGamma s γ₀ lam (k + 1) = (1 + lam k) * s := rfl

/-- Recursive characterization of `Optimization.abfGamma`. -/
theorem abfGamma_def (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) (k : ℕ) :
    abfGamma s γ₀ lam k = Nat.casesOn k (γ₀ : ℝ) (fun m ↦ (1 + lam m) * s) := by
  cases k <;> rfl

/-- When `0 < s`, `0 < γ₀`, and `∀ j, 0 ≤ lam j`, every proximal step size `abfGamma s γ₀ lam k`
is strictly positive. -/
theorem abfGamma_pos {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ}
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    0 < abfGamma s γ₀ lam k := by
  cases k with
  | zero => simpa [abfGamma_zero] using NNReal.coe_pos.2 hγ₀
  | succ m =>
    rw [abfGamma_succ]
    exact mul_pos (by linarith [hlam m]) hs

/-- When `0 < s`, `0 < γ₀`, and `∀ j, 0 ≤ lam j`, every proximal step size `abfGamma s γ₀ lam k`
is nonzero. -/
theorem abfGamma_ne_zero {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ}
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    abfGamma s γ₀ lam k ≠ 0 :=
  (abfGamma_pos hγ₀ hs hlam k).ne'

/-- When `0 ≤ s` and `0 ≤ lam k`, the successor proximal step size satisfies
`s ≤ abfGamma s γ₀ lam (k + 1)`. -/
theorem le_abfGamma_succ {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {k : ℕ}
    (hs : 0 ≤ s) (hlam : 0 ≤ lam k) :
    s ≤ abfGamma s γ₀ lam (k + 1) := by
  rw [abfGamma_succ]
  exact le_mul_of_one_le_left hs (by linarith)

end Gamma

/-! ### Accelerated backward-forward trajectories and coupled state recursion -/

section AbfSeq

section Relation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Relational predicate characterizing an accelerated backward-forward (`ABF`) trajectory
`(x, y, z)` with gradient field `gradF`, nonsmooth regularizer `g`, gradient step size `s`,
initial proximal step size `γ₀`, and momentum sequence `lam`. -/
def IsAbfSeq (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (x y z : ℕ → H) : Prop :=
  x 0 = proximalMap g γ₀ (z 0) ∧
    ∀ k : ℕ,
      y (k + 1) = x k - s • gradF (x k) ∧
      z (k + 1) = y (k + 1) + lam k • (y (k + 1) - y k) +
        (lam k * s / abfGamma s γ₀ lam k) • (z k - x k) ∧
      x (k + 1) = proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1))) (z (k + 1))

/-- Defining formula for `Optimization.IsAbfSeq`. -/
theorem isAbfSeq_def (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (x y z : ℕ → H) :
    IsAbfSeq gradF g s γ₀ lam x y z =
      (x 0 = proximalMap g γ₀ (z 0) ∧
        ∀ k : ℕ,
          y (k + 1) = x k - s • gradF (x k) ∧
          z (k + 1) = y (k + 1) + lam k • (y (k + 1) - y k) +
            (lam k * s / abfGamma s γ₀ lam k) • (z k - x k) ∧
          x (k + 1) = proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1))) (z (k + 1))) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsAbfSeq`. -/
@[simp, grind =] theorem isAbfSeq_iff {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} :
    IsAbfSeq gradF g s γ₀ lam x y z ↔
      x 0 = proximalMap g γ₀ (z 0) ∧
        ∀ k : ℕ,
          y (k + 1) = x k - s • gradF (x k) ∧
          z (k + 1) = y (k + 1) + lam k • (y (k + 1) - y k) +
            (lam k * s / abfGamma s γ₀ lam k) • (z k - x k) ∧
          x (k + 1) = proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1))) (z (k + 1)) :=
  Iff.rfl

namespace IsAbfSeq

/-- Initial proximal relation `x 0 = proximalMap g γ₀ (z 0)` along an `ABF` trajectory. -/
theorem x_zero {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (h : IsAbfSeq gradF g s γ₀ lam x y z) :
    x 0 = proximalMap g γ₀ (z 0) :=
  h.1

/-- Forward gradient-step update `y (k + 1) = x k - s • gradF (x k)`. -/
theorem y_succ {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    y (k + 1) = x k - s • gradF (x k) :=
  (h.2 k).1

/-- Extrapolation update for `z (k + 1)` along an `ABF` trajectory. -/
theorem z_succ {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    z (k + 1) = y (k + 1) + lam k • (y (k + 1) - y k) +
      (lam k * s / abfGamma s γ₀ lam k) • (z k - x k) :=
  (h.2 k).2.1

/-- Backward proximal update for `x (k + 1)` along an `ABF` trajectory. -/
theorem x_succ {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    x (k + 1) = proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1))) (z (k + 1)) :=
  (h.2 k).2.2

/-- Subdifferential inclusion `(abfGamma s γ₀ lam k)⁻¹ • (z k - x k) ∈ ∂g(x k)` for every
`k : ℕ` (including `k = 0`) when `H` is complete, `g` is proper, lower semicontinuous, and convex,
`0 < γ₀`, `0 < s`, and `∀ j, 0 ≤ lam j`. -/
theorem subgradient_mem [CompleteSpace H] {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    (abfGamma s γ₀ lam k)⁻¹ • (z k - x k) ∈ subdifferential (innerₗ H) g (x k) := by
  cases k with
  | zero =>
    rw [abfGamma_zero, h.x_zero]
    exact smul_sub_proximalMap_mem_subdifferential hg hconv hlsc hγ₀ (z 0)
  | succ m =>
    have hpos : 0 < abfGamma s γ₀ lam (m + 1) := abfGamma_pos hγ₀ hs hlam (m + 1)
    have hτ : 0 < Real.toNNReal (abfGamma s γ₀ lam (m + 1)) := Real.toNNReal_pos.2 hpos
    have hsub := smul_sub_proximalMap_mem_subdifferential hg hconv hlsc hτ (z (m + 1))
    rw [← h.x_succ m, Real.coe_toNNReal _ hpos.le] at hsub
    exact hsub

/-- Every primal iterate `x k` of an `ABF` trajectory avoids `⊤` under completeness, properness,
lower semicontinuity, convexity, `0 < γ₀`, `0 < s`, and `∀ j, 0 ≤ lam j`. -/
theorem g_apply_ne_top [CompleteSpace H] {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    g (x k) ≠ ⊤ :=
  ne_top_of_mem_subdifferential (innerₗ H) (h.subgradient_mem hg hlsc hconv hγ₀ hs hlam k)

/-- Every primal iterate `x k` of an `ABF` trajectory avoids `⊥` when `g` is proper. -/
theorem g_apply_ne_bot {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hg : IsProper g) (k : ℕ) :
    g (x k) ≠ ⊥ := by
  cases k with
  | zero => rw [h.x_zero]; exact hg.ne_bot _
  | succ m => rw [h.x_succ m]; exact hg.ne_bot _

/-- Real coercion identity `((g (x k)).toReal : EReal) = g (x k)` along an `ABF` trajectory
under completeness, properness, lower semicontinuity, convexity, `0 < γ₀`, `0 < s`, and
`∀ j, 0 ≤ lam j`. -/
theorem g_apply_toReal_eq [CompleteSpace H] {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    ((g (x k)).toReal : EReal) = g (x k) :=
  EReal.coe_toReal (h.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k) (h.g_apply_ne_bot hg k)

end IsAbfSeq

end Relation

section Recursion

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Canonical coupled state recursion `(x_k, y_k, z_k)` for `ABF` starting from
`(proximalMap g γ₀ z₀, y₀, z₀)`. -/
def abfState (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) : ℕ → H × H × H
  | 0 => (proximalMap g γ₀ z₀, y₀, z₀)
  | k + 1 =>
    let st := abfState gradF g s γ₀ lam y₀ z₀ k
    let xk := st.1
    let yk := st.2.1
    let zk := st.2.2
    let yNext := xk - s • gradF xk
    let zNext := yNext + lam k • (yNext - yk) + (lam k * s / abfGamma s γ₀ lam k) • (zk - xk)
    let xNext := proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1))) zNext
    (xNext, yNext, zNext)

/-- Initial `ABF` state `(proximalMap g γ₀ z₀, y₀, z₀)`. -/
@[simp, grind =] theorem abfState_zero (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) :
    abfState gradF g s γ₀ lam y₀ z₀ 0 = (proximalMap g γ₀ z₀, y₀, z₀) := rfl

/-- Successor step for `Optimization.abfState`. -/
@[simp, grind =] theorem abfState_succ (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) (k : ℕ) :
    abfState gradF g s γ₀ lam y₀ z₀ (k + 1) =
      let st := abfState gradF g s γ₀ lam y₀ z₀ k
      let yNext := st.1 - s • gradF st.1
      let zNext := yNext + lam k • (yNext - st.2.1) +
        (lam k * s / abfGamma s γ₀ lam k) • (st.2.2 - st.1)
      (proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1))) zNext, yNext, zNext) := rfl

/-- Recursive characterization of `Optimization.abfState`. -/
theorem abfState_def (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) :
    abfState gradF g s γ₀ lam y₀ z₀ k =
      Nat.casesOn k (proximalMap g γ₀ z₀, y₀, z₀) fun m ↦
        let st := abfState gradF g s γ₀ lam y₀ z₀ m
        let yNext := st.1 - s • gradF st.1
        let zNext := yNext + lam m • (yNext - st.2.1) +
          (lam m * s / abfGamma s γ₀ lam m) • (st.2.2 - st.1)
        (proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (m + 1))) zNext, yNext, zNext) := by
  cases k <;> rfl

/-- Primal iterate sequence `x_k` of the canonical `ABF` trajectory from `(y₀, z₀)`. -/
def abfX (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) : H :=
  (abfState gradF g s γ₀ lam y₀ z₀ k).1

/-- Defining formula for `Optimization.abfX`. -/
theorem abfX_def (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) :
    abfX gradF g s γ₀ lam y₀ z₀ k = (abfState gradF g s γ₀ lam y₀ z₀ k).1 := rfl

/-- Forward gradient-step sequence `y_k` of the canonical `ABF` trajectory from `(y₀, z₀)`. -/
def abfY (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) : H :=
  (abfState gradF g s γ₀ lam y₀ z₀ k).2.1

/-- Defining formula for `Optimization.abfY`. -/
theorem abfY_def (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) :
    abfY gradF g s γ₀ lam y₀ z₀ k = (abfState gradF g s γ₀ lam y₀ z₀ k).2.1 := rfl

/-- Extrapolated sequence `z_k` of the canonical `ABF` trajectory from `(y₀, z₀)`. -/
def abfZ (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) : H :=
  (abfState gradF g s γ₀ lam y₀ z₀ k).2.2

/-- Defining formula for `Optimization.abfZ`. -/
theorem abfZ_def (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) (k : ℕ) :
    abfZ gradF g s γ₀ lam y₀ z₀ k = (abfState gradF g s γ₀ lam y₀ z₀ k).2.2 := rfl

/-- Initial primal `ABF` iterate `abfX gradF g s γ₀ lam y₀ z₀ 0 = proximalMap g γ₀ z₀`. -/
@[simp, grind =] theorem abfX_zero (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) :
    abfX gradF g s γ₀ lam y₀ z₀ 0 = proximalMap g γ₀ z₀ := rfl

/-- Initial forward `ABF` iterate `abfY gradF g s γ₀ lam y₀ z₀ 0 = y₀`. -/
@[simp, grind =] theorem abfY_zero (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) :
    abfY gradF g s γ₀ lam y₀ z₀ 0 = y₀ := rfl

/-- Initial extrapolated `ABF` iterate `abfZ gradF g s γ₀ lam y₀ z₀ 0 = z₀`. -/
@[simp, grind =] theorem abfZ_zero (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) :
    abfZ gradF g s γ₀ lam y₀ z₀ 0 = z₀ := rfl

/-- Forward `ABF` successor `abfY ... (k + 1) = abfX ... k - s • gradF (abfX ... k)`. -/
@[simp, grind =] theorem abfY_succ (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) (k : ℕ) :
    abfY gradF g s γ₀ lam y₀ z₀ (k + 1) =
      abfX gradF g s γ₀ lam y₀ z₀ k - s • gradF (abfX gradF g s γ₀ lam y₀ z₀ k) := rfl

/-- Extrapolated `ABF` successor `abfZ ... (k + 1)`. -/
@[simp, grind =] theorem abfZ_succ (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) (k : ℕ) :
    abfZ gradF g s γ₀ lam y₀ z₀ (k + 1) =
      abfY gradF g s γ₀ lam y₀ z₀ (k + 1) +
        lam k • (abfY gradF g s γ₀ lam y₀ z₀ (k + 1) - abfY gradF g s γ₀ lam y₀ z₀ k) +
        (lam k * s / abfGamma s γ₀ lam k) •
          (abfZ gradF g s γ₀ lam y₀ z₀ k - abfX gradF g s γ₀ lam y₀ z₀ k) := rfl

/-- Primal `ABF` successor `abfX ... (k + 1)`. -/
@[simp, grind =] theorem abfX_succ (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0)
    (lam : ℕ → ℝ) (y₀ z₀ : H) (k : ℕ) :
    abfX gradF g s γ₀ lam y₀ z₀ (k + 1) =
      proximalMap g (Real.toNNReal (abfGamma s γ₀ lam (k + 1)))
        (abfZ gradF g s γ₀ lam y₀ z₀ (k + 1)) := rfl

end Recursion

section Equivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The canonical state recursion `(abfX, abfY, abfZ)` satisfies `IsAbfSeq`. -/
theorem isAbfSeq_abf (gradF : H → H) (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (y₀ z₀ : H) :
    IsAbfSeq gradF g s γ₀ lam
      (abfX gradF g s γ₀ lam y₀ z₀)
      (abfY gradF g s γ₀ lam y₀ z₀)
      (abfZ gradF g s γ₀ lam y₀ z₀) :=
  ⟨rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

private lemma isAbfSeq_eq_abf_triple {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    x k = abfX gradF g s γ₀ lam (y 0) (z 0) k ∧
      y k = abfY gradF g s γ₀ lam (y 0) (z 0) k ∧
      z k = abfZ gradF g s γ₀ lam (y 0) (z 0) k := by
  induction k with
  | zero => exact ⟨h.x_zero, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨ihx, ihy, ihz⟩ := ih
    have hy : y (m + 1) = abfY gradF g s γ₀ lam (y 0) (z 0) (m + 1) := by
      rw [h.y_succ m, abfY_succ, ihx]
    have hz : z (m + 1) = abfZ gradF g s γ₀ lam (y 0) (z 0) (m + 1) := by
      rw [h.z_succ m, abfZ_succ, hy, ihy, ihz, ihx]
    have hx : x (m + 1) = abfX gradF g s γ₀ lam (y 0) (z 0) (m + 1) := by
      rw [h.x_succ m, abfX_succ, hz]
    exact ⟨hx, hy, hz⟩

/-- Any `IsAbfSeq` trajectory agrees in its `x`-component with `abfX` at `(y 0, z 0)`. -/
theorem IsAbfSeq.eq_abfX {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ}
    {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    x k = abfX gradF g s γ₀ lam (y 0) (z 0) k :=
  (isAbfSeq_eq_abf_triple h k).1

/-- Any `IsAbfSeq` trajectory agrees in its `y`-component with `abfY` at `(y 0, z 0)`. -/
theorem IsAbfSeq.eq_abfY {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ}
    {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    y k = abfY gradF g s γ₀ lam (y 0) (z 0) k :=
  (isAbfSeq_eq_abf_triple h k).2.1

/-- Any `IsAbfSeq` trajectory agrees in its `z`-component with `abfZ` at `(y 0, z 0)`. -/
theorem IsAbfSeq.eq_abfZ {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ}
    {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    z k = abfZ gradF g s γ₀ lam (y 0) (z 0) k :=
  (isAbfSeq_eq_abf_triple h k).2.2

end Equivalence

end AbfSeq

/-! ### Composite objective optimality and minimizer helpers -/

section OptimalityHelpers

section Bare

variable {H : Type*}

/-- Any global minimizer `xStar` of `erealCompositeObj f g` with proper `g` lies in the effective
domain `{x | g x ≠ ⊤}`. -/
theorem ne_top_of_isMinOn_erealCompositeObj {f : H → ℝ} {g : H → EReal} {xStar : H}
    (hg : IsProper g) (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    g xStar ≠ ⊤ := by
  intro htop
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  have hle : erealCompositeObj f g xStar ≤ erealCompositeObj f g x₀ := hmin (mem_univ x₀)
  rw [erealCompositeObj_eq_top_iff.2 htop, top_le_iff, erealCompositeObj_eq_top_iff] at hle
  exact hx₀ hle

/-- At any global minimizer `xStar` of `erealCompositeObj f g` with proper `g`,
`erealCompositeObj f g xStar = ((compositeObj f g xStar : ℝ) : EReal)`. -/
theorem erealCompositeObj_eq_coe_of_isMinOn {f : H → ℝ} {g : H → EReal} {xStar : H}
    (hg : IsProper g) (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    erealCompositeObj f g xStar = ((compositeObj f g xStar : ℝ) : EReal) :=
  erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xStar)
    (ne_top_of_isMinOn_erealCompositeObj hg hmin)

/-- Equivalence between global minimality of `erealCompositeObj f g` at `xStar` and real
minimality of `compositeObj f g` over `{x | g x ≠ ⊤}`, for proper `g` with `g xStar ≠ ⊤`. -/
theorem isMinOn_erealCompositeObj_iff_forall_compositeObj_le {f : H → ℝ} {g : H → EReal}
    {xStar : H} (hg : IsProper g) (hxStar : g xStar ≠ ⊤) :
    IsMinOn (erealCompositeObj f g) univ xStar ↔
      ∀ x : H, g x ≠ ⊤ → compositeObj f g xStar ≤ compositeObj f g x := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin x hx
    have hle := hmin x
    rw [erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xStar) hxStar,
      erealCompositeObj_eq_coe_compositeObj (hg.ne_bot x) hx, EReal.coe_le_coe_iff] at hle
    exact hle
  · intro hle x
    rcases eq_or_ne (g x) ⊤ with hx | hx
    · rw [erealCompositeObj_eq_top_iff.2 hx]
      exact le_top
    · rw [erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xStar) hxStar,
        erealCompositeObj_eq_coe_compositeObj (hg.ne_bot x) hx, EReal.coe_le_coe_iff]
      exact hle x hx

/-- At any global minimizer `xStar` of `erealCompositeObj f g` with proper `g` and any `x` with
`g x ≠ ⊤`, `compositeObj f g xStar ≤ compositeObj f g x`. -/
theorem compositeObj_le_compositeObj_of_isMinOn {f : H → ℝ} {g : H → EReal} {xStar x : H}
    (hg : IsProper g) (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (hx : g x ≠ ⊤) :
    compositeObj f g xStar ≤ compositeObj f g x :=
  (isMinOn_erealCompositeObj_iff_forall_compositeObj_le hg
    (ne_top_of_isMinOn_erealCompositeObj hg hmin)).1 hmin x hx

end Bare

section Fermat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order Fermat optimality equivalence: for proper convex `g` and convex differentiable `f`
with Fréchet gradient `gradF`, `-gradF xStar ∈ ∂g(xStar)` iff `IsMinOn (erealCompositeObj f g) univ
xStar`. -/
theorem neg_grad_mem_subdifferential_iff_isMinOn {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    (hg : IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (xStar : H) :
    -gradF xStar ∈ subdifferential (innerₗ H) g xStar ↔
      IsMinOn (erealCompositeObj f g) univ xStar := by
  rw [isMinOn_univ_iff]
  exact neg_mem_subdifferential_iff_forall_erealCompositeObj_le hg hconv hf_conv hf_deriv xStar

end Fermat

end OptimalityHelpers

/-! ### Asymptotic fixed points of the accelerated backward-forward method -/

section AsymptoticFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equivalent algebraic and subdifferential form of the asymptotic fixed-point system for `ABF`
with `0 < s`. -/
theorem asymptoticFixedPoint_iff {gradF : H → H} {g : H → EReal} {s : ℝ}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s)
    {xStar yStar zStar : H} :
    (yStar = xStar - s • gradF xStar ∧
      zStar = yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar) ∧
      xStar = proximalMap g (Real.toNNReal (2 * s)) zStar) ↔
    ((2 : ℝ) • xStar - (2 : ℝ) • yStar = (2 * s) • gradF xStar ∧
      (2 : ℝ) • yStar - xStar - zStar = 0 ∧
      ((2 * s)⁻¹ • (zStar - xStar)) ∈ subdifferential (innerₗ H) g xStar) := by
  have h2s_pos : 0 < 2 * s := by linarith
  have hτ : 0 < Real.toNNReal (2 * s) := Real.toNNReal_pos.2 h2s_pos
  have hcoe : ((Real.toNNReal (2 * s) : ℝ≥0) : ℝ) = 2 * s := Real.coe_toNNReal _ h2s_pos.le
  have hprox :
      xStar = proximalMap g (Real.toNNReal (2 * s)) zStar ↔
        ((2 * s)⁻¹ • (zStar - xStar)) ∈ subdifferential (innerₗ H) g xStar := by
    rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hg hconv hlsc hτ,
      mem_moreauYosidaResolvent_iff_mem_subdifferential hg hconv hτ, hcoe]
  have heq1 :
      yStar = xStar - s • gradF xStar ↔
        (2 : ℝ) • xStar - (2 : ℝ) • yStar = (2 * s) • gradF xStar := by
    constructor
    · intro hy
      rw [hy]
      module
    · intro h2
      have hmul : (2⁻¹ : ℝ) • ((2 : ℝ) • xStar - (2 : ℝ) • yStar) =
          (2⁻¹ : ℝ) • ((2 * s) • gradF xStar) := congrArg ((2⁻¹ : ℝ) • ·) h2
      have hxy : xStar - yStar = s • gradF xStar := by
        simpa [smul_sub, smul_smul] using hmul
      exact eq_sub_of_add_eq' (by rw [← hxy]; abel)
  have heq2 :
      zStar = yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar) ↔
        (2 : ℝ) • yStar - xStar - zStar = 0 := by
    constructor
    · intro hz
      have hmul : (2 : ℝ) • zStar =
          (2 : ℝ) • (yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar)) :=
        congrArg ((2 : ℝ) • ·) hz
      have h2z : (2 : ℝ) • zStar = (2 : ℝ) • yStar + (zStar - xStar) := by
        simpa [sub_self, add_zero, smul_add, smul_smul] using hmul
      calc
        (2 : ℝ) • yStar - xStar - zStar
            = ((2 : ℝ) • yStar + (zStar - xStar)) - (2 : ℝ) • zStar := by module
        _ = 0 := by rw [← h2z, sub_self]
    · intro h0
      have h2z : zStar = (2 : ℝ) • yStar - xStar :=
        sub_eq_zero.1 <| by
          calc
            zStar - ((2 : ℝ) • yStar - xStar) = -((2 : ℝ) • yStar - xStar - zStar) := by module
            _ = 0 := by rw [h0, neg_zero]
      calc
        zStar = yStar + (1 / 2 : ℝ) • (((2 : ℝ) • yStar - xStar) - xStar) := by
          rw [h2z]; module
        _ = yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar) := by
          rw [← h2z, sub_self, add_zero]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨heq1.1 h1, heq2.1 h2, hprox.1 h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨heq1.2 h1, heq2.2 h2, hprox.2 h3⟩⟩

/-- Every asymptotic fixed point `(xStar, yStar, zStar)` of `ABF` with `0 < s` satisfies
`-gradF xStar ∈ ∂g(xStar)`, global minimality of `erealCompositeObj f g` at `xStar`,
`yStar = xStar - s • gradF xStar`, and `zStar = xStar - (2 * s) • gradF xStar`. -/
theorem isMinOn_of_asymptoticFixedPoint {f : H → ℝ} {gradF : H → H} {g : H → EReal} {s : ℝ}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hs : 0 < s) {xStar yStar zStar : H}
    (hfp : yStar = xStar - s • gradF xStar ∧
      zStar = yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar) ∧
      xStar = proximalMap g (Real.toNNReal (2 * s)) zStar) :
    -gradF xStar ∈ subdifferential (innerₗ H) g xStar ∧
      IsMinOn (erealCompositeObj f g) univ xStar ∧
      yStar = xStar - s • gradF xStar ∧
      zStar = xStar - (2 * s) • gradF xStar := by
  obtain ⟨h1, h2, h3⟩ := (asymptoticFixedPoint_iff hg hlsc hconv hs).1 hfp
  have h2s_ne : (2 * s) ≠ 0 := (by linarith : 0 < 2 * s).ne'
  have hxz : xStar - zStar = (2 * s) • gradF xStar := by
    calc
      xStar - zStar = ((2 : ℝ) • xStar - (2 : ℝ) • yStar) + ((2 : ℝ) • yStar - xStar - zStar) := by
        module
      _ = (2 * s) • gradF xStar := by rw [h1, h2, add_zero]
  have hz_eq : zStar = xStar - (2 * s) • gradF xStar := by
    rw [← hxz]; abel
  have hsub : -gradF xStar ∈ subdifferential (innerₗ H) g xStar := by
    have hzx : zStar - xStar = -((2 * s) • gradF xStar) := by rw [hz_eq]; abel
    rwa [hzx, smul_neg, inv_smul_smul₀ h2s_ne] at h3
  have hmin : IsMinOn (erealCompositeObj f g) univ xStar :=
    (neg_grad_mem_subdifferential_iff_isMinOn hg hconv hf_conv hf_deriv xStar).1 hsub
  exact ⟨hsub, hmin, hfp.1, hz_eq⟩

/-- Conversely, if `xStar` globally minimizes `erealCompositeObj f g`, `yStar = xStar - s • gradF
xStar`, and `zStar = xStar - (2 * s) • gradF xStar` with `0 < s`, then `(xStar, yStar, zStar)` is an
asymptotic fixed point of `ABF`. -/
theorem asymptoticFixedPoint_of_isMinOn {f : H → ℝ} {gradF : H → H} {g : H → EReal} {s : ℝ}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hs : 0 < s) {xStar yStar zStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar)
    (hy : yStar = xStar - s • gradF xStar) (hz : zStar = xStar - (2 * s) • gradF xStar) :
    yStar = xStar - s • gradF xStar ∧
      zStar = yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar) ∧
      xStar = proximalMap g (Real.toNNReal (2 * s)) zStar := by
  have h2s_ne : (2 * s) ≠ 0 := (by linarith : 0 < 2 * s).ne'
  have hsub : -gradF xStar ∈ subdifferential (innerₗ H) g xStar :=
    (neg_grad_mem_subdifferential_iff_isMinOn hg hconv hf_conv hf_deriv xStar).2 hmin
  refine (asymptoticFixedPoint_iff hg hlsc hconv hs).2 ⟨?_, ?_, ?_⟩
  · rw [hy]; module
  · rw [hy, hz]; module
  · have hzx : zStar - xStar = -((2 * s) • gradF xStar) := by rw [hz]; abel
    rwa [hzx, smul_neg, inv_smul_smul₀ h2s_ne]

/-- Full equivalence between asymptotic fixed points `(xStar, yStar, zStar)` of `ABF` (`0 < s`)
and global minimizers `xStar` of `erealCompositeObj f g` paired with
`yStar = xStar - s • gradF xStar` and `zStar = xStar - (2 * s) • gradF xStar`. -/
theorem asymptoticFixedPoint_iff_isMinOn {f : H → ℝ} {gradF : H → H} {g : H → EReal} {s : ℝ}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hs : 0 < s) (xStar yStar zStar : H) :
    (yStar = xStar - s • gradF xStar ∧
      zStar = yStar + (yStar - yStar) + (1 / 2 : ℝ) • (zStar - xStar) ∧
      xStar = proximalMap g (Real.toNNReal (2 * s)) zStar) ↔
    (IsMinOn (erealCompositeObj f g) univ xStar ∧
      yStar = xStar - s • gradF xStar ∧
      zStar = xStar - (2 * s) • gradF xStar) :=
  ⟨fun hfp ↦
    let h := isMinOn_of_asymptoticFixedPoint hg hlsc hconv hf_conv hf_deriv hs hfp
    ⟨h.2.1, h.2.2.1, h.2.2.2⟩,
   fun ⟨hmin, hy, hz⟩ ↦
    asymptoticFixedPoint_of_isMinOn hg hlsc hconv hf_conv hf_deriv hs hmin hy hz⟩

end AsymptoticFixedPoint

/-! ### Constancy of the smooth gradient on the minimizer set -/

section ConstantGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `f` is convex on `Set.univ` with `L`-Lipschitz gradient `gradF`, and `g` is proper with
convex real epigraph, then `gradF` takes the same value at any two global minimizers `x₁, x₂` of
`erealCompositeObj f g`. -/
theorem grad_eq_of_isMinOn {L : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {x₁ x₂ : H}
    (hmin₁ : IsMinOn (erealCompositeObj f g) univ x₁)
    (hmin₂ : IsMinOn (erealCompositeObj f g) univ x₂) :
    gradF x₁ = gradF x₂ := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hsmooth.lipschitz x₁ x₂
    rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
    exact hlip
  · have hx₁_top : g x₁ ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin₁
    have hx₂_top : g x₂ ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin₂
    have hsub₂ : -gradF x₂ ∈ subdifferential (innerₗ H) g x₂ :=
      (neg_grad_mem_subdifferential_iff_isMinOn hg hconv hf_conv hsmooth.hasFDerivAt x₂).2 hmin₂
    have hg_ineq := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub₂ hx₁_top
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hg_ineq
    have hf_ineq := div_two_mul_norm_grad_sub_sq_le_bregman hLpos hf_conv hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq x₂ x₁
    have hF_ineq := compositeObj_le_compositeObj_of_isMinOn hg hmin₁ hx₂_top
    simp only [compositeObj_def] at hF_ineq
    have hsq_nonpos : 1 / (2 * L) * ‖gradF x₁ - gradF x₂‖ ^ 2 ≤ 0 := by linarith
    have hc_pos : 0 < 1 / (2 * L) := by positivity
    have hnorm_sq : ‖gradF x₁ - gradF x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_nonpos hc_pos
    have hnorm : ‖gradF x₁ - gradF x₂‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (gradF x₁ - gradF x₂)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

end ConstantGrad

end Papers.arxiv_2604_26420

end
