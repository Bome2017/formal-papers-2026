/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Subgradient Gliding Method for Nonsmooth Convex Optimization", arXiv:2602.14139,
   https://arxiv.org/abs/2602.14139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.SubgradientImage

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.Convex.Topology

/-!
# Core Definitions and Foundational Lemmas for the Subgradient Gliding Method

Core definitions, step-size schedules, ergodic weights, elementary harmonic/square-root sum
inequalities, interior subdifferential existence (Rockafellar Theorem 23.4 via `TauCeti`), and the
strong-convexity constrained subdifferential bridge for the formalization of
Zhu–Zhang–Xia (*Subgradient Gliding Method for Nonsmooth Convex Optimization*,
`arXiv:2602.14139`).

## Main declarations

- **Subgradient gliding step and trajectories**: `subgradGlidingStep`, `IsSubgradGlidingTraj`,
  `IsInfSubgradGlidingTraj`, `IsSubgradGlidingTraj.mem_of_le`,
  `IsSubgradGlidingTraj.mem_interior_of_le`, `IsSubgradGlidingTraj.step_eq`,
  `glidingErgodicAvg`, `glidingErgodicAvg_mem`, `glidingErgodicAvg_mem_interior`,
  `convexOn_glidingErgodicAvg_le`.
- **Step-size schedules and design conditions**: `constSubgradStep`, `timeVaryingSubgradStep`,
  `normSubgradStep`, `adaptiveSubgradG`, `adaptiveSubgradG_eq_sup'`, `adaptiveSubgradStep`,
  `psgStronglyConvexStep`, `ergodicWeightK`, `ConditionC1`, `ConditionC2`, `ConditionC2Plus`,
  `ConditionC3`.
- **Elementary sum inequalities**: `sum_Icc_inv_sqrt_le_two_sqrt`,
  `two_mul_sqrt_succ_sub_one_le_sum_Icc_inv_sqrt`, `sum_Icc_inv_le_one_add_log`,
  `sum_Icc_two_mul_div_eq_one`.
- **Convex and strongly convex subdifferential results**: `nonempty_subdiffOn_of_mem_interior`,
  `nonempty_subdifferential_of_mem_interior_ereal`, `strongConvexOn_subdiffOn_ineq`.

## Source correspondence

Formalizes the algorithmic setup, step-size families Eqs. (1), (2), (4), (6), (7), (9),
weight family Eq. (22), conditions (C1), (C2), (C2+), (C3), and Theorem 1.1
of `Subgradient_Gliding.tex` (`arXiv:2602.14139`).
-/

public section

noncomputable section

open BigOperators Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_14139

private lemma finset_Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-! ### 1. Subgradient gliding step, trajectories, and ergodic average -/

section GlidingStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single subgradient gliding update: from iterate `x`, step along subgradient `g` with
subgradient step size `α`, project onto `X` via `Optimization.metricProj`, and take the convex
combination `(1 - β) • x + β • z` with gliding step size `β`. -/
def subgradGlidingStep (X : Set H) (α β : ℝ) (g x : H) : H :=
  (1 - β) • x + β • Optimization.metricProj X (x - α • g)

/-- Definitional unfolding of `subgradGlidingStep`. -/
theorem subgradGlidingStep_def (X : Set H) (α β : ℝ) (g x : H) :
    subgradGlidingStep X α β g x =
      (1 - β) • x + β • Optimization.metricProj X (x - α • g) := by rfl

/-- When `β = 1`, `subgradGlidingStep` reduces to the classical projected subgradient step
`Optimization.projSubgradStep`. -/
@[simp, grind =]
theorem subgradGlidingStep_one (X : Set H) (α : ℝ) (g x : H) :
    subgradGlidingStep X α 1 g x = Optimization.projSubgradStep X α g x := by
  simp [subgradGlidingStep_def, Optimization.projSubgradStep_def]

/-- When `β = 0`, `subgradGlidingStep` stays at `x`. -/
@[simp, grind =]
theorem subgradGlidingStep_zero (X : Set H) (α : ℝ) (g x : H) :
    subgradGlidingStep X α 0 g x = x := by
  simp [subgradGlidingStep_def]

/-- On a closed convex set `X`, if `x ∈ X` and `β ∈ [0, 1]`, then
`subgradGlidingStep X α β g x ∈ X`. -/
theorem subgradGlidingStep_mem {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {g x : H} (hx : x ∈ X) :
    subgradGlidingStep X α β g x ∈ X := by
  rw [subgradGlidingStep_def]
  exact hconv hx (Optimization.metricProj_mem ⟨x, hx⟩ hclosed hconv _)
    (sub_nonneg.mpr hβ1) hβ0 (sub_add_cancel 1 β)

/-- On a closed convex set `X`, if `x ∈ interior X` and `β ∈ (0, 1)` (in fact `0 ≤ β < 1`), then
`subgradGlidingStep X α β g x ∈ interior X`. -/
theorem subgradGlidingStep_mem_interior {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {g x : H} (hx : x ∈ interior X) :
    subgradGlidingStep X α β g x ∈ interior X := by
  rw [subgradGlidingStep_def]
  exact hconv.combo_interior_self_mem_interior hx
    (Optimization.metricProj_mem ⟨x, interior_subset hx⟩ hclosed hconv _)
    (sub_pos.mpr hβ1) hβ0 (sub_add_cancel 1 β)

/-- 1-based finite-horizon trajectory `(x, y, z, g)` of the subgradient gliding method over `X`
for `f` on `1 ≤ s ≤ t`:
`g s ∈ Optimization.subdiffOn X f (x s)`, `y (s + 1) = x s - α s • g s`,
`z (s + 1) = Optimization.metricProj X (y (s + 1))`, and
`x (s + 1) = (1 - β s) • x s + β s • z (s + 1)`. -/
def IsSubgradGlidingTraj (X : Set H) (f : H → ℝ) (t : ℕ) (α β : ℕ → ℝ)
    (x y z g : ℕ → H) : Prop :=
  x 1 ∈ X ∧
    (∀ s ∈ Finset.Icc 1 t, g s ∈ Optimization.subdiffOn X f (x s)) ∧
    (∀ s ∈ Finset.Icc 1 t, y (s + 1) = x s - α s • g s) ∧
    (∀ s ∈ Finset.Icc 1 t, z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
    (∀ s ∈ Finset.Icc 1 t, x (s + 1) = (1 - β s) • x s + β s • z (s + 1))

/-- Definitional unfolding of `IsSubgradGlidingTraj`. -/
theorem isSubgradGlidingTraj_def (X : Set H) (f : H → ℝ) (t : ℕ) (α β : ℕ → ℝ)
    (x y z g : ℕ → H) :
    IsSubgradGlidingTraj X f t α β x y z g =
      (x 1 ∈ X ∧
        (∀ s ∈ Finset.Icc 1 t, g s ∈ Optimization.subdiffOn X f (x s)) ∧
        (∀ s ∈ Finset.Icc 1 t, y (s + 1) = x s - α s • g s) ∧
        (∀ s ∈ Finset.Icc 1 t, z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
        (∀ s ∈ Finset.Icc 1 t, x (s + 1) = (1 - β s) • x s + β s • z (s + 1))) := by rfl

@[simp, grind =]
theorem isSubgradGlidingTraj_iff {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} :
    IsSubgradGlidingTraj X f t α β x y z g ↔
      x 1 ∈ X ∧
        (∀ s ∈ Finset.Icc 1 t, g s ∈ Optimization.subdiffOn X f (x s)) ∧
        (∀ s ∈ Finset.Icc 1 t, y (s + 1) = x s - α s • g s) ∧
        (∀ s ∈ Finset.Icc 1 t, z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
        (∀ s ∈ Finset.Icc 1 t, x (s + 1) = (1 - β s) • x s + β s • z (s + 1)) := by
  exact Iff.rfl

/-- Along any `IsSubgradGlidingTraj`, `x (s + 1) = subgradGlidingStep X (α s) (β s) (g s) (x s)`
for `1 ≤ s ≤ t`. -/
theorem IsSubgradGlidingTraj.step_eq {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 t) :
    x (s + 1) = subgradGlidingStep X (α s) (β s) (g s) (x s) := by
  rw [subgradGlidingStep_def, htraj.2.2.2.2 s hs, htraj.2.2.2.1 s hs, htraj.2.2.1 s hs]

/-- On a closed convex set `X`, if `β s ∈ [0, 1]` for `1 ≤ s ≤ t`, then every iterate `x s`
(`1 ≤ s ≤ t + 1`) of `IsSubgradGlidingTraj` lies in `X`. -/
theorem IsSubgradGlidingTraj.mem_of_le {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hβ : ∀ s ∈ Finset.Icc 1 t, β s ∈ Set.Icc 0 1)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (t + 1)) : x s ∈ X := by
  obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
  clear hs
  induction s, hs1 using Nat.le_induction with
  | base => exact htraj.1
  | succ m hm ih =>
    have hm_icc : m ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hm, by omega⟩
    rw [htraj.step_eq hm_icc]
    exact subgradGlidingStep_mem hclosed hconv (hβ m hm_icc).1 (hβ m hm_icc).2 (ih (by omega))

/-- On a closed convex set `X`, if `x 1 ∈ interior X` and `β s ∈ [0, 1)` for `1 ≤ s ≤ t`, then
every iterate `x s` (`1 ≤ s ≤ t + 1`) of `IsSubgradGlidingTraj` remains in `interior X`. -/
theorem IsSubgradGlidingTraj.mem_interior_of_le {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsSubgradGlidingTraj X f t α β x y z g) (hx1 : x 1 ∈ interior X)
    (hβ0 : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β s) (hβ1 : ∀ s ∈ Finset.Icc 1 t, β s < 1)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (t + 1)) : x s ∈ interior X := by
  obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
  clear hs
  induction s, hs1 using Nat.le_induction with
  | base => exact hx1
  | succ m hm ih =>
    have hm_icc : m ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hm, by omega⟩
    rw [htraj.step_eq hm_icc]
    exact subgradGlidingStep_mem_interior hclosed hconv (hβ0 m hm_icc) (hβ1 m hm_icc)
      (ih (by omega))

/-- On a closed convex set `X`, every projection point `z (s + 1)` (`1 ≤ s ≤ t`) lies in `X`. -/
theorem IsSubgradGlidingTraj.proj_mem {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsSubgradGlidingTraj X f t α β x y z g) {s : ℕ} (hs : s ∈ Finset.Icc 1 t) :
    z (s + 1) ∈ X := by
  rw [htraj.2.2.2.1 s hs]
  exact Optimization.metricProj_mem ⟨x 1, htraj.1⟩ hclosed hconv _

/-- 1-based infinite-horizon subgradient gliding trajectory `(x, y, z, g)` on `X` for `f`. -/
def IsInfSubgradGlidingTraj (X : Set H) (f : H → ℝ) (α β : ℕ → ℝ) (x y z g : ℕ → H) : Prop :=
  x 1 ∈ X ∧
    (∀ s, 1 ≤ s → g s ∈ Optimization.subdiffOn X f (x s)) ∧
    (∀ s, 1 ≤ s → y (s + 1) = x s - α s • g s) ∧
    (∀ s, 1 ≤ s → z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
    (∀ s, 1 ≤ s → x (s + 1) = (1 - β s) • x s + β s • z (s + 1))

/-- Definitional unfolding of `IsInfSubgradGlidingTraj`. -/
theorem isInfSubgradGlidingTraj_def (X : Set H) (f : H → ℝ) (α β : ℕ → ℝ) (x y z g : ℕ → H) :
    IsInfSubgradGlidingTraj X f α β x y z g =
      (x 1 ∈ X ∧
        (∀ s, 1 ≤ s → g s ∈ Optimization.subdiffOn X f (x s)) ∧
        (∀ s, 1 ≤ s → y (s + 1) = x s - α s • g s) ∧
        (∀ s, 1 ≤ s → z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
        (∀ s, 1 ≤ s → x (s + 1) = (1 - β s) • x s + β s • z (s + 1))) := by rfl

@[simp, grind =]
theorem isInfSubgradGlidingTraj_iff {X : Set H} {f : H → ℝ} {α β : ℕ → ℝ} {x y z g : ℕ → H} :
    IsInfSubgradGlidingTraj X f α β x y z g ↔
      x 1 ∈ X ∧
        (∀ s, 1 ≤ s → g s ∈ Optimization.subdiffOn X f (x s)) ∧
        (∀ s, 1 ≤ s → y (s + 1) = x s - α s • g s) ∧
        (∀ s, 1 ≤ s → z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
        (∀ s, 1 ≤ s → x (s + 1) = (1 - β s) • x s + β s • z (s + 1)) := by
  exact Iff.rfl

/-- Truncating an infinite trajectory `IsInfSubgradGlidingTraj` to any horizon `t : ℕ` yields an
`IsSubgradGlidingTraj` of horizon `t`. -/
theorem IsInfSubgradGlidingTraj.to_fin {X : Set H} {f : H → ℝ} {α β : ℕ → ℝ} {x y z g : ℕ → H}
    (htraj : IsInfSubgradGlidingTraj X f α β x y z g) (t : ℕ) :
    IsSubgradGlidingTraj X f t α β x y z g :=
  ⟨htraj.1, fun s hs ↦ htraj.2.1 s (Finset.mem_Icc.mp hs).1,
    fun s hs ↦ htraj.2.2.1 s (Finset.mem_Icc.mp hs).1,
    fun s hs ↦ htraj.2.2.2.1 s (Finset.mem_Icc.mp hs).1,
    fun s hs ↦ htraj.2.2.2.2 s (Finset.mem_Icc.mp hs).1⟩

/-- Every iterate `x s` (`1 ≤ s`) of an infinite trajectory starting in `interior X` with
`0 ≤ β s < 1` remains in `interior X`. -/
theorem IsInfSubgradGlidingTraj.mem_interior {X : Set H} {f : H → ℝ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsInfSubgradGlidingTraj X f α β x y z g) (hx1 : x 1 ∈ interior X)
    (hβ0 : ∀ s, 1 ≤ s → 0 ≤ β s) (hβ1 : ∀ s, 1 ≤ s → β s < 1)
    {s : ℕ} (hs : 1 ≤ s) : x s ∈ interior X :=
  (htraj.to_fin s).mem_interior_of_le hclosed hconv hx1 (fun k hk ↦ hβ0 k (Finset.mem_Icc.mp hk).1)
    (fun k hk ↦ hβ1 k (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mpr ⟨hs, by omega⟩)

end GlidingStep

section ErgodicAverage

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Weighted ergodic average `(∑_{s=1}^t w s)⁻¹ • ∑_{s=1}^t w s • x s` over 1-based indices
`1 ≤ s ≤ t`, matching `Optimization.ergodicSubgradAvg (t - 1) w x` when `1 ≤ t`. -/
def glidingErgodicAvg (t : ℕ) (w : ℕ → ℝ) (x : ℕ → H) : H :=
  (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ • ∑ s ∈ Finset.Icc 1 t, w s • x s

/-- Definitional unfolding of `glidingErgodicAvg`. -/
theorem glidingErgodicAvg_def (t : ℕ) (w : ℕ → ℝ) (x : ℕ → H) :
    glidingErgodicAvg t w x =
      (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ • ∑ s ∈ Finset.Icc 1 t, w s • x s := by rfl

/-- For `1 ≤ t`, `glidingErgodicAvg t w x` coincides with `Optimization.ergodicSubgradAvg (t - 1) w
x`. -/
theorem glidingErgodicAvg_eq_ergodicSubgradAvg {t : ℕ} (ht : 1 ≤ t) (w : ℕ → ℝ) (x : ℕ → H) :
    glidingErgodicAvg t w x = Optimization.ergodicSubgradAvg (t - 1) w x := by
  rw [glidingErgodicAvg_def, Optimization.ergodicSubgradAvg_def, Nat.sub_add_cancel ht]

/-- When `w s = 1` for all `s`, `glidingErgodicAvg t w x` equals the uniform average
`(t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s`. -/
theorem glidingErgodicAvg_const_one (t : ℕ) (x : ℕ → H) :
    glidingErgodicAvg t (fun _ ↦ 1) x = (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s := by
  simp [glidingErgodicAvg_def, Nat.card_Icc]

/-- When `w s = c` (`c ≠ 0`) for all `s`, `glidingErgodicAvg t w x` equals the uniform average
`(t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s`. -/
theorem glidingErgodicAvg_const {c : ℝ} (hc : c ≠ 0) (t : ℕ) (x : ℕ → H) :
    glidingErgodicAvg t (fun _ ↦ c) x = (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s := by
  rw [glidingErgodicAvg_def]
  have hcard : (Finset.Icc 1 t).card = t := by simp [Nat.card_Icc]
  have hsum : ∑ _s ∈ Finset.Icc 1 t, c = (t : ℝ) * c := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum, ← Finset.smul_sum, smul_smul, mul_inv_rev]
  congr 1
  rw [mul_assoc, mul_comm (t : ℝ)⁻¹ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- If `X` is convex, `w s ≥ 0` on `1..t`, `0 < ∑_{s=1}^t w s`, and `x s ∈ X` on `1..t`, then
`glidingErgodicAvg t w x ∈ X`. -/
theorem glidingErgodicAvg_mem {X : Set H} (hconv : Convex ℝ X) {t : ℕ} {w : ℕ → ℝ} {x : ℕ → H}
    (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (hsum : 0 < ∑ s ∈ Finset.Icc 1 t, w s)
    (hx : ∀ s ∈ Finset.Icc 1 t, x s ∈ X) : glidingErgodicAvg t w x ∈ X := by
  have ht : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    simp at hsum
  rw [glidingErgodicAvg_eq_ergodicSubgradAvg ht]
  refine Optimization.ergodicSubgradAvg_mem hconv
    (fun s hs ↦ hw s (by simpa [Nat.sub_add_cancel ht] using hs))
    (by simpa [Nat.sub_add_cancel ht] using hsum)
    (fun s hs ↦ hx s (by simpa [Nat.sub_add_cancel ht] using hs))

/-- In a topological vector space, if `X` is convex, `w s ≥ 0` on `1..t`, `0 < ∑_{s=1}^t w s`,
and `x s ∈ interior X` on `1..t`, then `glidingErgodicAvg t w x ∈ interior X`. -/
theorem glidingErgodicAvg_mem_interior [TopologicalSpace H] [IsTopologicalAddGroup H]
    [ContinuousConstSMul ℝ H] {X : Set H} (hconv : Convex ℝ X) {t : ℕ} {w : ℕ → ℝ} {x : ℕ → H}
    (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (hsum : 0 < ∑ s ∈ Finset.Icc 1 t, w s)
    (hx : ∀ s ∈ Finset.Icc 1 t, x s ∈ interior X) :
    glidingErgodicAvg t w x ∈ interior X :=
  glidingErgodicAvg_mem hconv.interior hw hsum hx

/-- Jensen's inequality for `glidingErgodicAvg` on any convex domain `D`: if `ConvexOn ℝ D f`,
`w s ≥ 0` on `1..t`, `0 < ∑_{s=1}^t w s`, and `x s ∈ D` on `1..t`, then
`f (glidingErgodicAvg t w x) ≤ (∑ s ∈ Icc 1 t, w s)⁻¹ * ∑ s ∈ Icc 1 t, w s * f (x s)`. -/
theorem convexOn_glidingErgodicAvg_le {D : Set H} {f : H → ℝ} (hf : ConvexOn ℝ D f)
    {t : ℕ} {w : ℕ → ℝ} {x : ℕ → H} (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s)
    (hsum : 0 < ∑ s ∈ Finset.Icc 1 t, w s) (hx : ∀ s ∈ Finset.Icc 1 t, x s ∈ D) :
    f (glidingErgodicAvg t w x) ≤
      (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ * ∑ s ∈ Finset.Icc 1 t, w s * f (x s) := by
  set W : ℝ := ∑ s ∈ Finset.Icc 1 t, w s
  have hW_pos : 0 < W := hsum
  have hW_ne : W ≠ 0 := hW_pos.ne'
  rw [glidingErgodicAvg_def, Finset.smul_sum]
  simp_rw [smul_smul]
  have hsum1 : ∑ s ∈ Finset.Icc 1 t, W⁻¹ * w s = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW_ne]
  have hj := hf.map_sum_le (t := Finset.Icc 1 t)
    (fun s hs ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw s hs)) hsum1 hx
  have h1 : f (∑ s ∈ Finset.Icc 1 t, (W⁻¹ * w s) • x s) ≤
      ∑ s ∈ Finset.Icc 1 t, (W⁻¹ * w s) * f (x s) := by
    simpa only [smul_eq_mul] using hj
  have h2 : ∑ s ∈ Finset.Icc 1 t, (W⁻¹ * w s) * f (x s) =
      W⁻¹ * ∑ s ∈ Finset.Icc 1 t, w s * f (x s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  exact h1.trans_eq h2

end ErgodicAverage

/-! ### 2. Step-size schedules, ergodic weights, and conditions (C1), (C2), (C2+), (C3) -/

section StepSizes

/-- Constant classical subgradient step size `α_s = R / (L * √t)` (`1 ≤ s ≤ t`). -/
def constSubgradStep (R L : ℝ) (t : ℕ) (_s : ℕ) : ℝ := R / (L * Real.sqrt t)

theorem constSubgradStep_def (R L : ℝ) (t s : ℕ) :
    constSubgradStep R L t s = R / (L * Real.sqrt t) := by rfl

/-- Time-varying subgradient step size `α_s = R / (L * √s)`. -/
def timeVaryingSubgradStep (R L : ℝ) (s : ℕ) : ℝ := R / (L * Real.sqrt s)

theorem timeVaryingSubgradStep_def (R L : ℝ) (s : ℕ) :
    timeVaryingSubgradStep R L s = R / (L * Real.sqrt s) := by rfl

/-- Subgradient-normalized time-varying step size `α_s = R / (‖g_s‖ * √s)`. -/
def normSubgradStep {H : Type*} [Norm H] (R : ℝ) (g : ℕ → H) (s : ℕ) : ℝ :=
  R / (‖g s‖ * Real.sqrt s)

theorem normSubgradStep_def {H : Type*} [Norm H] (R : ℝ) (g : ℕ → H) (s : ℕ) :
    normSubgradStep R g s = R / (‖g s‖ * Real.sqrt s) := by rfl

/-- Running adaptive scale `G_s = max_{j ∈ 1..s} ‖g_j‖ * j^((1 - a) / 2)` (`G_0 = 0`,
`G_1 = ‖g_1‖`, `G_{s+1} = max G_s (‖g_{s+1}‖ * (s+1)^((1-a)/2))`). -/
def adaptiveSubgradG {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) : ℕ → ℝ
  | 0 => 0
  | 1 => ‖g 1‖
  | s + 2 => max (adaptiveSubgradG a g (s + 1)) (‖g (s + 2)‖ * ((s + 2 : ℝ) ^ ((1 - a) / 2)))

@[simp, grind =]
theorem adaptiveSubgradG_zero {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) :
    adaptiveSubgradG a g 0 = 0 := by rfl

@[simp, grind =]
theorem adaptiveSubgradG_one {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) :
    adaptiveSubgradG a g 1 = ‖g 1‖ := by rfl

@[simp, grind =]
theorem adaptiveSubgradG_add_two {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) (s : ℕ) :
    adaptiveSubgradG a g (s + 2) =
      max (adaptiveSubgradG a g (s + 1)) (‖g (s + 2)‖ * ((s + 2 : ℝ) ^ ((1 - a) / 2))) := by rfl

/-- One-step recurrence for `adaptiveSubgradG` when `1 ≤ s`. -/
theorem adaptiveSubgradG_succ {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) {s : ℕ} (hs : 1 ≤ s) :
    adaptiveSubgradG a g (s + 1) =
      max (adaptiveSubgradG a g s) (‖g (s + 1)‖ * ((s + 1 : ℝ) ^ ((1 - a) / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [adaptiveSubgradG_add_two]
  congr 3
  push_cast
  ring

/-- Closed-form maximum representation `G_s = sup'_{j ∈ Icc 1 s} (‖g_j‖ * j^((1 - a) / 2))`
for `1 ≤ s`. -/
theorem adaptiveSubgradG_eq_sup' {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) {s : ℕ} (hs : 1 ≤ s) :
    adaptiveSubgradG a g s =
      (Finset.Icc 1 s).sup' (Finset.nonempty_Icc.mpr hs)
        (fun j ↦ ‖g j‖ * ((j : ℝ) ^ ((1 - a) / 2))) := by
  induction s, hs using Nat.le_induction with
  | base => simp [Finset.Icc_self]
  | succ m hm ih =>
    rw [adaptiveSubgradG_succ a g hm, ih]
    simp only [finset_Icc_one_succ, Finset.sup'_insert (Finset.nonempty_Icc.mpr hm), max_comm]
    push_cast
    rfl

/-- Nonnegativity of `adaptiveSubgradG a g s`. -/
theorem adaptiveSubgradG_nonneg {H : Type*} [SeminormedAddGroup H] (a : ℝ) (g : ℕ → H) (s : ℕ) :
    0 ≤ adaptiveSubgradG a g s := by
  cases s with
  | zero => simp
  | succ m =>
    rw [adaptiveSubgradG_eq_sup' a g (Nat.succ_pos m)]
    refine Finset.le_sup'_of_le _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩) ?_
    exact mul_nonneg (norm_nonneg (g 1)) (Real.rpow_nonneg (by norm_num) _)

/-- Monotonicity of `adaptiveSubgradG a g` on `1 ≤ s`. -/
theorem adaptiveSubgradG_mono {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : adaptiveSubgradG a g i ≤ adaptiveSubgradG a g j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [adaptiveSubgradG_succ a g (hi.trans hm)]
    exact ih.trans (le_max_left _ _)

/-- Termwise lower bound `‖g j‖ * j^((1 - a) / 2) ≤ adaptiveSubgradG a g s` for `1 ≤ j ≤ s`. -/
theorem le_adaptiveSubgradG {H : Type*} [Norm H] (a : ℝ) (g : ℕ → H) {j s : ℕ}
    (hj : 1 ≤ j) (hjs : j ≤ s) :
    ‖g j‖ * ((j : ℝ) ^ ((1 - a) / 2)) ≤ adaptiveSubgradG a g s := by
  rw [adaptiveSubgradG_eq_sup' a g (hj.trans hjs)]
  exact Finset.le_sup' (fun k ↦ ‖g k‖ * ((k : ℝ) ^ ((1 - a) / 2)))
    (Finset.mem_Icc.mpr ⟨hj, hjs⟩)

/-- Upper bound `adaptiveSubgradG a g s ≤ M * s^((1 - a) / 2)` when `a ≤ 1` and
`∀ j ∈ Icc 1 s, ‖g j‖ ≤ M`. -/
theorem adaptiveSubgradG_le_of_le {H : Type*} [SeminormedAddGroup H] {a : ℝ} (ha : a ≤ 1)
    (g : ℕ → H) {s : ℕ} (hs : 1 ≤ s) {M : ℝ} (hM : ∀ j ∈ Finset.Icc 1 s, ‖g j‖ ≤ M) :
    adaptiveSubgradG a g s ≤ M * ((s : ℝ) ^ ((1 - a) / 2)) := by
  rw [adaptiveSubgradG_eq_sup' a g hs]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have h1a : 0 ≤ (1 - a) / 2 := by linarith
  have hrpow : (j : ℝ) ^ ((1 - a) / 2) ≤ (s : ℝ) ^ ((1 - a) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hj_mem.2) h1a
  exact mul_le_mul (hM j hj) hrpow (by positivity) (le_trans (norm_nonneg (g j)) (hM j hj))

/-- Adaptive subgradient step-size family `α_s = R / (G_s * s^(a / 2))` for `a ∈ [0, 1]`. -/
def adaptiveSubgradStep {H : Type*} [Norm H] (R a : ℝ) (g : ℕ → H) (s : ℕ) : ℝ :=
  R / (adaptiveSubgradG a g s * (s : ℝ) ^ (a / 2))

theorem adaptiveSubgradStep_def {H : Type*} [Norm H] (R a : ℝ) (g : ℕ → H) (s : ℕ) :
    adaptiveSubgradStep R a g s = R / (adaptiveSubgradG a g s * (s : ℝ) ^ (a / 2)) := by rfl

/-- When `0 < adaptiveSubgradG a g s` and `0 ≤ R`,
`adaptiveSubgradStep R a g s * ‖g s‖ ≤ R / √s` for `1 ≤ s`. -/
theorem adaptiveSubgradStep_mul_norm_le {H : Type*} [Norm H] {R a : ℝ} (hR : 0 ≤ R)
    (g : ℕ → H) {s : ℕ} (hs : 1 ≤ s) (hG : 0 < adaptiveSubgradG a g s) :
    adaptiveSubgradStep R a g s * ‖g s‖ ≤ R / Real.sqrt s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hGs : ‖g s‖ * (s : ℝ) ^ ((1 - a) / 2) ≤ adaptiveSubgradG a g s :=
    le_adaptiveSubgradG a g hs le_rfl
  have hpow : (s : ℝ) ^ ((1 - a) / 2) * (s : ℝ) ^ (a / 2) = Real.sqrt s := by
    rw [← Real.rpow_add hs_pos, Real.sqrt_eq_rpow]
    congr 1; ring
  have hden : ‖g s‖ * Real.sqrt s ≤ adaptiveSubgradG a g s * (s : ℝ) ^ (a / 2) := by
    calc ‖g s‖ * Real.sqrt s
        = (‖g s‖ * (s : ℝ) ^ ((1 - a) / 2)) * (s : ℝ) ^ (a / 2) := by rw [← hpow]; ring
      _ ≤ adaptiveSubgradG a g s * (s : ℝ) ^ (a / 2) :=
          mul_le_mul_of_nonneg_right hGs (by positivity)
  rw [adaptiveSubgradStep_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc R * ‖g s‖ * Real.sqrt s = R * (‖g s‖ * Real.sqrt s) := by ring
    _ ≤ R * (adaptiveSubgradG a g s * (s : ℝ) ^ (a / 2)) := mul_le_mul_of_nonneg_left hden hR

/-- Classical strongly convex PSG step size `2 / (μ * (s + 1))`. -/
def psgStronglyConvexStep (μ : ℝ) (s : ℕ) : ℝ := 2 / (μ * ((s : ℝ) + 1))

theorem psgStronglyConvexStep_def (μ : ℝ) (s : ℕ) :
    psgStronglyConvexStep μ s = 2 / (μ * ((s : ℝ) + 1)) := by rfl

/-- Ergodic weight `w_s^{(k)}`: `1 / α_s ^ k` when `-1 ≤ k ≤ 0`, and `s ^ (k / 2)` when `k > 0`. -/
def ergodicWeightK (α : ℕ → ℝ) (k : ℝ) (s : ℕ) : ℝ :=
  if k ≤ 0 then 1 / (α s) ^ k else (s : ℝ) ^ (k / 2)

theorem ergodicWeightK_def (α : ℕ → ℝ) (k : ℝ) (s : ℕ) :
    ergodicWeightK α k s = if k ≤ 0 then 1 / (α s) ^ k else (s : ℝ) ^ (k / 2) := by rfl

@[simp, grind =]
theorem ergodicWeightK_of_le_zero (α : ℕ → ℝ) {k : ℝ} (hk : k ≤ 0) (s : ℕ) :
    ergodicWeightK α k s = 1 / (α s) ^ k := by
  rw [ergodicWeightK_def, ite_eq_left_iff]
  exact fun h ↦ absurd hk h

@[simp, grind =]
theorem ergodicWeightK_of_pos (α : ℕ → ℝ) {k : ℝ} (hk : 0 < k) (s : ℕ) :
    ergodicWeightK α k s = (s : ℝ) ^ (k / 2) := by
  rw [ergodicWeightK_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.mpr hk)

/-- Condition (C1): `s ↦ w s / (α s * β s)` is monotonically nondecreasing on `1 ≤ s ≤ t`. -/
def ConditionC1 (t : ℕ) (w α β : ℕ → ℝ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ t → w i / (α i * β i) ≤ w j / (α j * β j)

theorem conditionC1_def (t : ℕ) (w α β : ℕ → ℝ) :
    ConditionC1 t w α β =
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → w i / (α i * β i) ≤ w j / (α j * β j)) := by rfl

@[simp, grind =]
theorem conditionC1_iff {t : ℕ} {w α β : ℕ → ℝ} :
    ConditionC1 t w α β ↔
      ∀ i j, 1 ≤ i → i ≤ j → j ≤ t → w i / (α i * β i) ≤ w j / (α j * β j) := by
  exact Iff.rfl

/-- Condition (C2): `0 < β s < 1` for all `1 ≤ s ≤ t`. -/
def ConditionC2 (t : ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ s ∈ Finset.Icc 1 t, β s ∈ Set.Ioo 0 1

theorem conditionC2_def (t : ℕ) (β : ℕ → ℝ) :
    ConditionC2 t β = (∀ s ∈ Finset.Icc 1 t, β s ∈ Set.Ioo 0 1) := by rfl

@[simp, grind =]
theorem conditionC2_iff {t : ℕ} {β : ℕ → ℝ} :
    ConditionC2 t β ↔ ∀ s ∈ Finset.Icc 1 t, β s ∈ Set.Ioo 0 1 := by exact Iff.rfl

/-- Condition (C2+): `0 < c ≤ β s < 1` for all `1 ≤ s ≤ t` and a uniform lower bound `c > 0`. -/
def ConditionC2Plus (t : ℕ) (c : ℝ) (β : ℕ → ℝ) : Prop :=
  0 < c ∧ ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s < 1

theorem conditionC2Plus_def (t : ℕ) (c : ℝ) (β : ℕ → ℝ) :
    ConditionC2Plus t c β = (0 < c ∧ ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s < 1) := by rfl

@[simp, grind =]
theorem conditionC2Plus_iff {t : ℕ} {c : ℝ} {β : ℕ → ℝ} :
    ConditionC2Plus t c β ↔ 0 < c ∧ ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s < 1 := by
  exact Iff.rfl

/-- Condition (C2+) implies Condition (C2). -/
theorem ConditionC2Plus.conditionC2 {t : ℕ} {c : ℝ} {β : ℕ → ℝ}
    (h : ConditionC2Plus t c β) : ConditionC2 t β := fun s hs ↦
  ⟨h.1.trans_le (h.2 s hs).1, (h.2 s hs).2⟩

/-- Condition (C3): `α s * β s = 2 / (μ * (s + 1))` for all `1 ≤ s ≤ t`. -/
def ConditionC3 (t : ℕ) (μ : ℝ) (α β : ℕ → ℝ) : Prop :=
  ∀ s ∈ Finset.Icc 1 t, α s * β s = 2 / (μ * ((s : ℝ) + 1))

theorem conditionC3_def (t : ℕ) (μ : ℝ) (α β : ℕ → ℝ) :
    ConditionC3 t μ α β =
      (∀ s ∈ Finset.Icc 1 t, α s * β s = 2 / (μ * ((s : ℝ) + 1))) := by rfl

@[simp, grind =]
theorem conditionC3_iff {t : ℕ} {μ : ℝ} {α β : ℕ → ℝ} :
    ConditionC3 t μ α β ↔
      ∀ s ∈ Finset.Icc 1 t, α s * β s = 2 / (μ * ((s : ℝ) + 1)) := by exact Iff.rfl

end StepSizes

/-! ### 3. Elementary harmonic and inverse-square-root sum bounds -/

section SumBounds

/-- Sharp upper bound `∑_{s=1}^t 1 / √s ≤ 2 * √t` for all `t : ℕ`. -/
theorem sum_Icc_inv_sqrt_le_two_sqrt (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / Real.sqrt s ≤ 2 * Real.sqrt t := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp)]
    have hm1_pos : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (1 : ℝ) / Real.sqrt (m + 1 : ℕ) ≤
        2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) := by
      have hsum_pos : 0 < Real.sqrt (m + 1 : ℕ) + Real.sqrt m := by positivity
      have hsq : Real.sqrt (m + 1 : ℕ) ^ 2 - Real.sqrt m ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
      have hid : 2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) =
          2 / (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) := by
        rw [eq_div_iff hsum_pos.ne']
        nlinarith [hsq]
      rw [hid, div_le_div_iff₀ hm1_pos hsum_pos]
      have hle : Real.sqrt m ≤ Real.sqrt (m + 1 : ℕ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      nlinarith
    push_cast at ih hstep ⊢
    linarith

/-- Sharp lower bound `2 * (√(t + 1) - 1) ≤ ∑_{s=1}^t 1 / √s` for all `t : ℕ`. -/
theorem two_mul_sqrt_succ_sub_one_le_sum_Icc_inv_sqrt (t : ℕ) :
    2 * (Real.sqrt ((t : ℝ) + 1) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / Real.sqrt s := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp)]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1_pos : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hm2_pos : 0 < Real.sqrt (m + 2 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : 2 * (Real.sqrt (m + 2 : ℕ) - Real.sqrt (m + 1 : ℕ)) ≤
        (1 : ℝ) / Real.sqrt (m + 1 : ℕ) := by
      have hsum_pos : 0 < Real.sqrt (m + 2 : ℕ) + Real.sqrt (m + 1 : ℕ) := by positivity
      have hsq : Real.sqrt (m + 2 : ℕ) ^ 2 - Real.sqrt (m + 1 : ℕ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
      have hid : 2 * (Real.sqrt (m + 2 : ℕ) - Real.sqrt (m + 1 : ℕ)) =
          2 / (Real.sqrt (m + 2 : ℕ) + Real.sqrt (m + 1 : ℕ)) := by
        rw [eq_div_iff hsum_pos.ne']
        nlinarith [hsq]
      rw [hid, div_le_div_iff₀ hsum_pos hm1_pos]
      have hle : Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt (m + 2 : ℕ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (m + 1))
      nlinarith
    push_cast at ih hstep ⊢
    have hcast : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [hcast]
    linarith

/-- Harmonic-logarithmic upper bound `∑_{s=1}^t 1 / s ≤ 1 + Real.log t` for `1 ≤ t`. -/
theorem sum_Icc_inv_le_one_add_log {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / (s : ℝ) ≤ 1 + Real.log t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  have hshift : ∑ s ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (s : ℝ) =
      ∑ s ∈ Finset.Icc 1 m, (1 : ℝ) / ((s : ℝ) + 1) := by
    refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; have hs2 := (Finset.mem_Icc.mp hs).1
      have : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [this]
  rw [hshift]
  have hlog := Optimization.sum_inv_succ_le_log m
  push_cast at hlog ⊢
  linarith

/-- Exact weight sum `∑_{s=1}^t 2 * s / (t * (t + 1)) = 1` for `1 ≤ t`. -/
theorem sum_Icc_two_mul_div_eq_one {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, (2 * (s : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) = 1 := by
  have hn : 2 * ∑ s ∈ Finset.Icc 1 t, s = t * (t + 1) := by
    have hgen : ∀ n : ℕ, 2 * ∑ s ∈ Finset.Icc 1 n, s = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [finset_Icc_one_succ, Finset.sum_insert (by simp), mul_add, ih]
        ring
    exact hgen t
  have h2 : 2 * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) = (t : ℝ) * ((t : ℝ) + 1) := by
    simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hn
  have hsum : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum]
  field_simp [ht_pos.ne', (show (t : ℝ) + 1 ≠ 0 by linarith)]

end SumBounds

/-! ### 4. Interior subdifferential existence and strong-convexity inequality -/

section SubdiffResults

/-- On a finite-dimensional real inner product space, any convex function `f : E → ℝ` on a convex
set `X` has a nonempty constrained Hilbert subdifferential `Optimization.subdiffOn X f x` at every
interior point `x ∈ interior X` (Rockafellar Theorem 23.4). -/
theorem nonempty_subdiffOn_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ X f) {x : E} (hx : x ∈ interior X) :
    (Optimization.subdiffOn X f x).Nonempty := by
  classical
  have hx_mem : x ∈ X := interior_subset hx
  have hepi := TauCeti.convexOn_iff_convex_epigraph_ite.mp hf
  have hdom : x ∈ interior {z | (@ite EReal (z ∈ X) (Classical.propDecidable _)
      (f z : EReal) ⊤) ≠ ⊤} := by
    convert hx using 2
    ext z
    by_cases hz : z ∈ X <;> simp [hz]
  obtain ⟨g, hg⟩ := TauCeti.nonempty_subdifferential_of_mem_interior hepi
    (fun z ↦ by by_cases hz : z ∈ X <;> simp [hz]) hdom
  refine ⟨g, (Optimization.mem_subdiffOn_iff hx_mem).mpr fun y hy ↦ ?_⟩
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx_mem] at hg
  simpa only [innerₗ_apply_apply, real_inner_comm] using hg y hy

/-- Extended-real version of interior subdifferential existence: a proper convex `f : E → EReal` on
a finite-dimensional real inner product space has nonempty subdifferential at every point in the
interior of its effective domain `{z | f z ≠ ⊤}` (Rockafellar Theorem 23.4). -/
theorem nonempty_subdifferential_of_mem_interior_ereal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    {x : E} (hx : x ∈ interior {z | f z ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ E) f x).Nonempty :=
  TauCeti.nonempty_subdifferential_of_mem_interior hf hbot hx

/-- First-order strong convexity inequality for constrained subgradients: if `f` is `μ`-strongly
convex on `X` (`StrongConvexOn X μ f`) and `g ∈ Optimization.subdiffOn X f x` with `x ∈ X`, then
`f x + ⟪g, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y` for every `y ∈ X`. -/
theorem strongConvexOn_subdiffOn_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {μ : ℝ} {f : E → ℝ} (hf : StrongConvexOn X μ f) {x y g : E}
    (hx : x ∈ X) (hy : y ∈ X) (hg : g ∈ Optimization.subdiffOn X f x) :
    f x + ⟪g, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ⟪g, y - x⟫_ℝ ≤ f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) := by
    intro t ht
    set z : E := (1 - t) • x + t • y
    have hz_mem : z ∈ X := hf.1 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hsub := (Optimization.mem_subdiffOn_iff hx).mp hg z hz_mem
    have hzx : z - x = t • (y - x) := by dsimp [z]; module
    rw [hzx, real_inner_smul_right] at hsub
    have hsc := hf.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x y] at hsc
    have hle : t * ⟪g, y - x⟫_ℝ ≤ t * (f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left hle ht.1
  have hlim : Tendsto (fun t : ℝ ↦ f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (f y - f x - (1 - 0) * (μ / 2 * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith

end SubdiffResults

end Papers.arxiv_2602_14139
