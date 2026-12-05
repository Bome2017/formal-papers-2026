/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Ruei Lin, "Metric Rigidity in Anchored
   Sobolev Spaces on Intervals", arXiv:2607.27646v1, https://arxiv.org/abs/2607.27646. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.27646/README.md.
-/

public import PaperLib.Analysis.Normed.PositiveSphere.LpComplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Anchored Sobolev Spaces on Bounded Open Intervals

This module defines the complex anchored Sobolev space $W^{k,p}(\Omega)$ on a bounded open
interval $\Omega = (a, b) \subseteq \mathbb{R}$ with base point $x_0 \in \Omega$ (`1 ≤ p ≤ ∞`,
`k : ℕ`), constructs canonical continuous representatives and base-point evaluations of weak
derivatives of order `< k`, proves existence and uniqueness via Taylor polynomials and iterated
interval integrals, equips $W^{k,p}(\Omega)$ with its cone partial order $\ge_{k,p}$, and defines
the atom-augmented measure $\mu$ on $\mathrm{Fin}\,k \oplus \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2607.27646».intervalOpen`: the open interval `(a, b)` as
  `TopologicalSpace.Opens ℝ`.
* `Papers.«arxiv-2607.27646».realWeakDerivLp`, `Papers.«arxiv-2607.27646».realContRep`,
  `Papers.«arxiv-2607.27646».realDerivAt`: canonical weak derivatives, continuous representatives
  on `[a, b]`, and base-point evaluations `u^{(j)}(x₀)` (`j < k`).
* `Papers.«arxiv-2607.27646».iteratedIntegral`, `Papers.«arxiv-2607.27646».taylorPoly`:
  iterated interval integrals and Taylor polynomials realizing prescribed jet data in $W^{k,p}$.
* `Papers.«arxiv-2607.27646».augmentedMeasure`: the atom-augmented measure
  $\mu = \sum_{j < k} \delta_{\mathrm{inl}\,j} + m|_{(a,b)}$ on $\mathrm{Fin}\,k \oplus \mathbb{R}$.
* `Papers.«arxiv-2607.27646».AnchoredSobolev`: the complex anchored Sobolev space $W^{k,p}(a, b)$
  with base point $x_0 \in (a, b)$, equipped with `AddCommGroup`, `Module ℂ`, `PartialOrder`, and
  `IsOrderedAddMonoid`, together with `AnchoredSobolev.derivAt` and `AnchoredSobolev.topDeriv`.

## Source correspondence

* `METRIC_RIGIDITY_IN_ANCHORED_SOBOLEV_SPACES_ON_INTERVALS.tex`
  (`arXiv:2607.27646v1`, Section 2): Sobolev space setup, positive cone order $\ge_{k,p}$,
  equation `(2.2)`, and measure space $(X, \mathfrak{A}, \mu)$ in `\label{prop:2.1}`.
-/

public section

namespace Papers.arxiv_2607_27646

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped ComplexOrder ENNReal Interval

section IntervalWeakDerivatives

/-- The bounded open interval `(a, b)` as an element of `TopologicalSpace.Opens ℝ`. -/
def intervalOpen (a b : ℝ) : Opens ℝ :=
  ⟨Set.Ioo a b, isOpen_Ioo⟩

theorem coe_intervalOpen (a b : ℝ) : (intervalOpen a b : Set ℝ) = Set.Ioo a b := by
  unfold intervalOpen
  rfl

private theorem hasWeakLineDerivOn_one_of_wkp_succ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ℝ} (k : ℕ) (u : Wkp volume (intervalOpen a b) p (k + 1)) :
    ∃ d : Wkp volume (intervalOpen a b) p k,
      HasWeakLineDerivOn volume (intervalOpen a b) (Wkp.value (k + 1) u) (Wkp.value k d) 1 :=
  Wkp.exists_hasWeakLineDerivOn_value k u 1

/-- Canonical `j`-th weak derivative of a 1D real Sobolev function
`u : Wkp volume (intervalOpen a b) p k` for `j ≤ k`, as an element of
`Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))`. -/
noncomputable def realWeakDerivLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} :
    ∀ {k : ℕ} (j : ℕ), j ≤ k → Wkp volume (intervalOpen a b) p k →
      Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))
  | _, 0, _, u => Wkp.value _ u
  | k + 1, j + 1, hj, u =>
      let d := Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u)
      realWeakDerivLp j (Nat.le_of_succ_le_succ hj) d

theorem realWeakDerivLp_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (u : Wkp volume (intervalOpen a b) p k) :
    realWeakDerivLp 0 (Nat.zero_le k) u = Wkp.value k u := by
  cases k <;> rfl

theorem realWeakDerivLp_hasWeakLineDerivOn {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} :
    ∀ {k : ℕ} (j : ℕ) (hj : j + 1 ≤ k) (u : Wkp volume (intervalOpen a b) p k),
      HasWeakLineDerivOn volume (intervalOpen a b)
        (realWeakDerivLp j (Nat.le_of_succ_le hj) u)
        (realWeakDerivLp (j + 1) hj u) 1
  | k + 1, 0, hj, u => by
      have h := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k u)
      simpa only [realWeakDerivLp_zero, realWeakDerivLp] using h
  | k + 1, j + 1, hj, u =>
      realWeakDerivLp_hasWeakLineDerivOn j (Nat.le_of_succ_le_succ hj)
        (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u))

theorem realWeakDerivLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} :
    ∀ {k : ℕ} (j : ℕ) (hj : j ≤ k) (u v : Wkp volume (intervalOpen a b) p k),
      realWeakDerivLp j hj (u + v) = realWeakDerivLp j hj u + realWeakDerivLp j hj v
  | _, 0, _, u, v => by simp only [realWeakDerivLp_zero, Wkp.value_add]
  | k + 1, j + 1, hj, u, v => by
      have h1 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k (u + v))
      have h2 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k u)
      have h3 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k v)
      have hsum : HasWeakLineDerivOn volume (intervalOpen a b)
          (Wkp.value (k + 1) (u + v))
          (Wkp.value k (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) +
            Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k v))) 1 := by
        rw [Wkp.value_add, Wkp.value_add]
        exact ((h2.add h3).congr_ae (Lp.coeFn_add _ _).symm).congr_ae_deriv
          (Lp.coeFn_add _ _).symm
      have heq_val :
          Wkp.value k (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k (u + v))) =
            Wkp.value k (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) +
              Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k v)) := by
        ext1
        exact h1.ae_eq hsum
      have heq : Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k (u + v)) =
          Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) +
            Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k v) :=
        Wkp.ext k heq_val
      change realWeakDerivLp j (Nat.le_of_succ_le_succ hj)
        (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k (u + v))) = _
      rw [heq, realWeakDerivLp_add]
      rfl

theorem realWeakDerivLp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} :
    ∀ {k : ℕ} (j : ℕ) (hj : j ≤ k) (c : ℝ) (u : Wkp volume (intervalOpen a b) p k),
      realWeakDerivLp j hj (c • u) = c • realWeakDerivLp j hj u
  | _, 0, _, c, u => by simp only [realWeakDerivLp_zero, Wkp.value_smul]
  | k + 1, j + 1, hj, c, u => by
      have h1 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k (c • u))
      have h2 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k u)
      have hsm : HasWeakLineDerivOn volume (intervalOpen a b)
          (Wkp.value (k + 1) (c • u))
          (Wkp.value k (c • Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u))) 1 := by
        rw [Wkp.value_smul, Wkp.value_smul]
        exact ((h2.const_smul c).congr_ae (Lp.coeFn_smul c _).symm).congr_ae_deriv
          (Lp.coeFn_smul c _).symm
      have heq_val :
          Wkp.value k (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k (c • u))) =
            Wkp.value k (c • Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u)) := by
        ext1
        exact h1.ae_eq hsm
      have heq : Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k (c • u)) =
          c • Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) :=
        Wkp.ext k heq_val
      change realWeakDerivLp j (Nat.le_of_succ_le_succ hj)
        (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k (c • u))) = _
      rw [heq, realWeakDerivLp_smul]
      rfl

theorem realWeakDerivLp_zero_arg {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (j : ℕ) (hj : j ≤ k) :
    realWeakDerivLp j hj (0 : Wkp volume (intervalOpen a b) p k) = 0 := by
  have h := realWeakDerivLp_smul j hj (0 : ℝ) (0 : Wkp volume (intervalOpen a b) p k)
  simpa only [zero_smul] using h

theorem realWeakDerivLp_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (j : ℕ) (hj : j ≤ k) (u v : Wkp volume (intervalOpen a b) p k) :
    realWeakDerivLp j hj (u - v) = realWeakDerivLp j hj u - realWeakDerivLp j hj v := by
  rw [sub_eq_add_neg, realWeakDerivLp_add, ← neg_one_smul ℝ v, realWeakDerivLp_smul, neg_one_smul,
    ← sub_eq_add_neg]

private lemma integrableOn_lp_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (f : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    IntegrableOn (f : ℝ → ℝ) (Set.Ioo a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (intervalOpen a b : Set ℝ)) :=
    ⟨by simp [coe_intervalOpen, Real.volume_Ioo]⟩
  exact (Lp.memLp f).integrable Fact.out

/-- Existence of a representative continuous on `Icc a b` for `realWeakDerivLp j hj u` when
`j < k`. -/
theorem exists_continuousOn_realWeakDerivLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (j : ℕ) (hj : j < k) (u : Wkp volume (intervalOpen a b) p k) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc a b) ∧
      (realWeakDerivLp j hj.le u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] v :=
  (realWeakDerivLp_hasWeakLineDerivOn j hj u).exists_continuousOn_ae_eq
    (integrableOn_lp_Ioo (realWeakDerivLp (j + 1) hj u))

/-- Canonical continuous representative on `Icc a b` of `realWeakDerivLp j hj u` for `j < k`. -/
noncomputable def realContRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (j : ℕ) (hj : j < k) (u : Wkp volume (intervalOpen a b) p k) : ℝ → ℝ :=
  Classical.choose (exists_continuousOn_realWeakDerivLp j hj u)

theorem continuousOn_realContRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (j : ℕ) (hj : j < k) (u : Wkp volume (intervalOpen a b) p k) :
    ContinuousOn (realContRep j hj u) (Set.Icc a b) :=
  (Classical.choose_spec (exists_continuousOn_realWeakDerivLp j hj u)).1

theorem realContRep_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} {k : ℕ}
    (j : ℕ) (hj : j < k) (u : Wkp volume (intervalOpen a b) p k) :
    (realWeakDerivLp j hj.le u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] realContRep j hj u :=
  (Classical.choose_spec (exists_continuousOn_realWeakDerivLp j hj u)).2

/-- Any two functions continuous on `Icc a b` that agree with `realWeakDerivLp j hj u` almost
everywhere on `Ioo a b` agree everywhere on `Icc a b` when `a < b`. -/
theorem eqOn_Icc_realContRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) {k : ℕ}
    (j : ℕ) (hj : j < k) (u : Wkp volume (intervalOpen a b) p k)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc a b))
    (hae : (realWeakDerivLp j hj.le u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] v) :
    Set.EqOn v (realContRep j hj u) (Set.Icc a b) :=
  (Measure.eqOn_open_of_ae_eq (hae.symm.trans (realContRep_ae_eq j hj u))
    isOpen_Ioo (hv.mono Ioo_subset_Icc_self)
    ((continuousOn_realContRep j hj u).mono Ioo_subset_Icc_self)).of_subset_closure
    hv (continuousOn_realContRep j hj u) Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

/-- Point evaluation `u^{(j)}(x₀)` (`j < k`) of the continuous representative on `Icc a b`. -/
noncomputable def realDerivAt {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (x₀ : ℝ) {k : ℕ}
    (j : ℕ) (hj : j < k) (u : Wkp volume (intervalOpen a b) p k) : ℝ :=
  realContRep j hj u x₀

theorem realDerivAt_eq_of_continuousOn {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k : ℕ} (j : ℕ) (hj : j < k)
    (u : Wkp volume (intervalOpen a b) p k) {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc a b))
    (hae : (realWeakDerivLp j hj.le u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] v) :
    realDerivAt x₀ j hj u = v x₀ :=
  (eqOn_Icc_realContRep hab j hj u hv hae hx₀).symm

theorem realDerivAt_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k : ℕ} (j : ℕ) (hj : j < k)
    (u v : Wkp volume (intervalOpen a b) p k) :
    realDerivAt x₀ j hj (u + v) = realDerivAt x₀ j hj u + realDerivAt x₀ j hj v := by
  refine realDerivAt_eq_of_continuousOn hab hx₀ j hj (u + v)
    ((continuousOn_realContRep j hj u).add (continuousOn_realContRep j hj v)) ?_
  have hlin : (realWeakDerivLp j hj.le (u + v) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      (realWeakDerivLp j hj.le u : ℝ → ℝ) + (realWeakDerivLp j hj.le v : ℝ → ℝ) := by
    rw [realWeakDerivLp_add]
    exact Lp.coeFn_add _ _
  exact hlin.trans ((realContRep_ae_eq j hj u).add (realContRep_ae_eq j hj v))

theorem realDerivAt_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k : ℕ} (j : ℕ) (hj : j < k)
    (c : ℝ) (u : Wkp volume (intervalOpen a b) p k) :
    realDerivAt x₀ j hj (c • u) = c * realDerivAt x₀ j hj u := by
  refine realDerivAt_eq_of_continuousOn hab hx₀ j hj (c • u)
    (continuousOn_const.mul (continuousOn_realContRep j hj u)) ?_
  have hlin : (realWeakDerivLp j hj.le (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      c • (realWeakDerivLp j hj.le u : ℝ → ℝ) := by
    rw [realWeakDerivLp_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [hlin, realContRep_ae_eq j hj u] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  rfl

theorem realDerivAt_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k : ℕ} (j : ℕ) (hj : j < k) :
    realDerivAt x₀ j hj (0 : Wkp volume (intervalOpen a b) p k) = 0 := by
  have h := realDerivAt_smul hab hx₀ j hj 0 (0 : Wkp volume (intervalOpen a b) p k)
  simpa using h

theorem realDerivAt_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {k : ℕ} (j : ℕ) (hj : j < k)
    (u v : Wkp volume (intervalOpen a b) p k) :
    realDerivAt x₀ j hj (u - v) = realDerivAt x₀ j hj u - realDerivAt x₀ j hj v := by
  rw [sub_eq_add_neg, realDerivAt_add hab hx₀, ← neg_one_smul ℝ v, realDerivAt_smul hab hx₀,
    neg_one_mul, ← sub_eq_add_neg]

/-- Uniqueness of an element of `Wkp volume (intervalOpen a b) p k` determined by its point
evaluations `u^{(j)}(x₀)` (`j < k`) and its `k`-th weak derivative. -/
theorem eq_of_realDerivAt_eq_of_realWeakDerivLp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (hab : a < b) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    ∀ {k : ℕ} {u v : Wkp volume (intervalOpen a b) p k},
      (∀ (j : ℕ) (hj : j < k), realDerivAt x₀ j hj u = realDerivAt x₀ j hj v) →
      realWeakDerivLp k le_rfl u = realWeakDerivLp k le_rfl v → u = v
  | 0, u, v, _, htop => by
      apply Wkp.ext 0
      simpa only [realWeakDerivLp_zero] using htop
  | k + 1, u, v, hpts, htop => by
      have hd_eq : Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) =
          Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k v) := by
        refine eq_of_realDerivAt_eq_of_realWeakDerivLp_eq hab hx₀ (fun j hj ↦ ?_) ?_
        · exact hpts (j + 1) (Nat.succ_lt_succ hj)
        · exact htop
      have hval_sub : Wkp.value (k + 1) (u - v) = Wkp.value (k + 1) u - Wkp.value (k + 1) v := by
        rw [sub_eq_add_neg, Wkp.value_add, ← neg_one_smul ℝ v, Wkp.value_smul, neg_one_smul,
          ← sub_eq_add_neg]
      have hdiff0 : HasWeakLineDerivOn volume (intervalOpen a b)
          (Wkp.value (k + 1) (u - v)) (0 : ℝ → ℝ) 1 := by
        have hu := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k u)
        have hv := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k v)
        have hsub := hu.sub hv
        rw [hd_eq, sub_self] at hsub
        rw [hval_sub]
        exact hsub.congr_ae (Lp.coeFn_sub _ _).symm
      obtain ⟨c, hc⟩ := hdiff0.exists_ae_eq_const
      have hrep_const : Set.EqOn (fun _ : ℝ ↦ c)
          (realContRep 0 (Nat.zero_lt_succ k) (u - v)) (Set.Icc a b) := by
        refine eqOn_Icc_realContRep hab 0 (Nat.zero_lt_succ k) (u - v) continuousOn_const ?_
        rw [realWeakDerivLp_zero]
        exact hc
      have hc0 : c = 0 := by
        have h1 : c = realDerivAt x₀ 0 (Nat.zero_lt_succ k) (u - v) := hrep_const hx₀
        rw [h1, realDerivAt_sub hab hx₀, sub_eq_zero]
        exact hpts 0 (Nat.zero_lt_succ k)
      have hval0_zero : Wkp.value (k + 1) (0 : Wkp volume (intervalOpen a b) p (k + 1)) = 0 := by
        have h := Wkp.value_smul (k + 1) (0 : ℝ) (0 : Wkp volume (intervalOpen a b) p (k + 1))
        simpa only [zero_smul] using h
      have hval0 : Wkp.value (k + 1) (u - v) =
          Wkp.value (k + 1) (0 : Wkp volume (intervalOpen a b) p (k + 1)) := by
        rw [hval0_zero]
        ext1
        filter_upwards [hc, Lp.coeFn_zero ℝ p (volume.restrict (Set.Ioo a b))] with x hx h0
        rw [hx, hc0]
        exact h0.symm
      rw [← sub_eq_zero]
      exact Wkp.ext (k + 1) hval0

/-- `m`-fold iterated interval integral from base point `x₀`: `iteratedIntegral x₀ 0 g = g` and
`iteratedIntegral x₀ (m + 1) g x = ∫ t in x₀..x, iteratedIntegral x₀ m g t`. -/
@[expose] noncomputable def iteratedIntegral (x₀ : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | m + 1, g => fun x ↦ ∫ t in x₀..x, iteratedIntegral x₀ m g t

@[simp]
theorem iteratedIntegral_zero (x₀ : ℝ) (g : ℝ → ℝ) : iteratedIntegral x₀ 0 g = g :=
  rfl

@[simp]
theorem iteratedIntegral_succ (x₀ : ℝ) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedIntegral x₀ (m + 1) g x = ∫ t in x₀..x, iteratedIntegral x₀ m g t :=
  rfl

theorem iteratedIntegral_succ_self (x₀ : ℝ) (m : ℕ) (g : ℝ → ℝ) :
    iteratedIntegral x₀ (m + 1) g x₀ = 0 := by
  simp

private lemma continuousOn_memLp_Ioo {p : ℝ≥0∞} {a b : ℝ}
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f p (volume.restrict (intervalOpen a b : Set ℝ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict (intervalOpen a b : Set ℝ)) :=
    ⟨by simp [coe_intervalOpen, Real.volume_Ioo]⟩
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

theorem continuousOn_iteratedIntegral {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo a b) volume) :
    ∀ m : ℕ, ContinuousOn (iteratedIntegral x₀ (m + 1) g) (Set.Icc a b)
  | 0 =>
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg hx₀
  | m + 1 =>
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (((continuousOn_iteratedIntegral hx₀ hg m).integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self) hx₀

theorem hasWeakLineDerivOn_iteratedIntegral {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo a b) volume) (m : ℕ) :
    HasWeakLineDerivOn volume (intervalOpen a b)
      (iteratedIntegral x₀ (m + 1) g) (iteratedIntegral x₀ m g) 1 := by
  refine TauCeti.hasWeakLineDerivOn_intervalIntegral ?_ hx₀
  cases m with
  | zero => exact hg.locallyIntegrableOn
  | succ m =>
      exact ((continuousOn_iteratedIntegral (Ioo_subset_Icc_self hx₀) hg m).mono
        Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo

/-- Existence of a `W^{k,p}(a, b)` element with vanishing derivatives `< k` at `x₀` and `k`-th weak
derivative equal to `g`. -/
theorem exists_wkp_iteratedIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b) :
    ∀ (k : ℕ) (g : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))),
      ∃ u : Wkp volume (intervalOpen a b) p k,
        (∀ (j : ℕ) (hj : j < k), realDerivAt x₀ j hj u = 0) ∧
        realWeakDerivLp k le_rfl u = g ∧
        (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] iteratedIntegral x₀ k g
  | 0, g => ⟨g, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
      by simp only [realWeakDerivLp_zero, Wkp.value_zero],
      by simp only [Wkp.value_zero, iteratedIntegral_zero]; exact EventuallyEq.rfl⟩
  | k + 1, g => by
      obtain ⟨d, hd_pts, hd_top, hd_ae⟩ := exists_wkp_iteratedIntegral hab hx₀ k g
      have hg_int : IntegrableOn (g : ℝ → ℝ) (Set.Ioo a b) volume := integrableOn_lp_Ioo g
      have hcont : ContinuousOn (iteratedIntegral x₀ (k + 1) g) (Set.Icc a b) :=
        continuousOn_iteratedIntegral (Ioo_subset_Icc_self hx₀) hg_int k
      have hmem : MemLp (iteratedIntegral x₀ (k + 1) g) p
          (volume.restrict (intervalOpen a b : Set ℝ)) :=
        continuousOn_memLp_Ioo hcont
      have hline1 : HasWeakLineDerivOn volume (intervalOpen a b)
          (iteratedIntegral x₀ (k + 1) g) (Wkp.value k d) 1 :=
        (hasWeakLineDerivOn_iteratedIntegral hx₀ hg_int k).congr_ae_deriv hd_ae.symm
      obtain ⟨u, hu_ae⟩ := Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn k hmem
        (fun v : ℝ ↦ v • d) fun v ↦ by
          have hv := hline1.smul_direction v
          have hveq : (v • (Wkp.value k d : ℝ → ℝ)) =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)]
              (Wkp.value k (v • d) : ℝ → ℝ) := by
            rw [Wkp.value_smul]
            exact (Lp.coeFn_smul v _).symm
          simpa only [smul_eq_mul, mul_one] using hv.congr_ae_deriv hveq
      have hu_d : Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) = d := by
        have hu1 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k u)
        have hline_u : HasWeakLineDerivOn volume (intervalOpen a b)
            (Wkp.value (k + 1) u) (Wkp.value k d) 1 := hline1.congr_ae hu_ae.symm
        apply Wkp.ext k
        ext1
        exact hu1.ae_eq hline_u
      refine ⟨u, fun j hj ↦ ?_, ?_, hu_ae⟩
      · cases j with
        | zero =>
            rw [realDerivAt_eq_of_continuousOn hab (Ioo_subset_Icc_self hx₀) 0 hj u hcont
              (by rw [realWeakDerivLp_zero]; exact hu_ae)]
            exact iteratedIntegral_succ_self x₀ k g
        | succ j =>
            change realDerivAt x₀ j (Nat.lt_of_succ_lt_succ hj)
              (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u)) = 0
            rw [hu_d]
            exact hd_pts j (Nat.lt_of_succ_lt_succ hj)
      · change realWeakDerivLp k le_rfl
          (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u)) = g
        rw [hu_d]
        exact hd_top

/-- Taylor polynomial `∑ j < k, c j * (x - x₀)^j / j!` on `ℝ`. -/
noncomputable def taylorPoly (x₀ : ℝ) {k : ℕ} (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin k, c j * (x - x₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)

private lemma hasDerivAt_taylorTerm (x₀ a : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * (t - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ))
      (a * (x - x₀) ^ m / (m.factorial : ℝ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (x - x₀) ^ m * 1) x := h1.pow (m + 1)
  have h3 : HasDerivAt (fun t : ℝ ↦ a * (t - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ))
      (a * (((m + 1 : ℕ) : ℝ) * (x - x₀) ^ m * 1) / ((m + 1).factorial : ℝ)) x :=
    (h2.const_mul a).div_const _
  convert h3 using 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp

private lemma hasDerivAt_taylorPoly (x₀ : ℝ) {k : ℕ} (c : Fin (k + 1) → ℝ) (x : ℝ) :
    HasDerivAt (taylorPoly x₀ c) (taylorPoly x₀ (fun j : Fin k ↦ c j.succ) x) x := by
  unfold taylorPoly
  simp_rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    Fin.val_succ]
  have hc0 : HasDerivAt (fun _ : ℝ ↦ c 0) 0 x := hasDerivAt_const x (c 0)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin k, c i.succ * (t - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ))
      (∑ i : Fin k, c i.succ * (x - x₀) ^ i.1 / (i.1.factorial : ℝ)) x :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_taylorTerm x₀ (c i.succ) i.1 x
  simpa only [zero_add] using hc0.fun_add hsum

private lemma taylorPoly_self (x₀ : ℝ) {k : ℕ} (c : Fin (k + 1) → ℝ) :
    taylorPoly x₀ c x₀ = c 0 := by
  unfold taylorPoly
  rw [Fin.sum_univ_succ]
  simp

@[simp]
theorem taylorPoly_apply {k : ℕ} (x₀ : ℝ) (c : Fin k → ℝ) (x : ℝ) :
    taylorPoly x₀ c x =
      ∑ j : Fin k, c j * ((x - x₀) ^ j.1 / (Nat.factorial j.1 : ℝ)) := by
  unfold taylorPoly
  simp [mul_div_assoc]

private lemma continuousOn_taylorPoly (x₀ : ℝ) :
    ∀ {k : ℕ} (c : Fin k → ℝ) (s : Set ℝ), ContinuousOn (taylorPoly x₀ c) s
  | 0, _, s => by
      convert continuousOn_const (c := (0 : ℝ)) (s := s) using 1
      ext x; simp [taylorPoly]
  | k + 1, c, s => by
      have heq : taylorPoly x₀ c = fun x ↦
          c 0 + ∑ i : Fin k, c i.succ * (x - x₀) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ) := by
        ext x
        unfold taylorPoly
        rw [Fin.sum_univ_succ]
        simp
      rw [heq]
      refine continuousOn_const.add ?_
      have hrec := continuousOn_taylorPoly x₀ (fun i : Fin k ↦ c i.succ / ((i.1 + 1 : ℕ) : ℝ)) s
      convert hrec.mul (continuousOn_id.sub (continuousOn_const (c := x₀))) using 1
      ext x
      rw [Pi.mul_apply, Pi.sub_apply, id_eq]
      unfold taylorPoly
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

/-- Existence of a `W^{k,p}(a, b)` element realizing the Taylor polynomial `taylorPoly x₀ c`, with
point evaluations `c j` at `x₀` (`j < k`) and vanishing `k`-th weak derivative. -/
theorem exists_wkp_taylorPoly {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b) :
    ∀ (k : ℕ) (c : Fin k → ℝ),
      ∃ u : Wkp volume (intervalOpen a b) p k,
        (∀ (j : ℕ) (hj : j < k), realDerivAt x₀ j hj u = c ⟨j, hj⟩) ∧
        realWeakDerivLp k le_rfl u = 0 ∧
        (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] taylorPoly x₀ c
  | 0, _ => by
      refine ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, realWeakDerivLp_zero_arg 0 le_rfl, ?_⟩
      have h0_val : Wkp.value 0 (0 : Wkp volume (intervalOpen a b) p 0) = 0 := Wkp.value_zero _
      rw [h0_val]
      filter_upwards [Lp.coeFn_zero ℝ p (volume.restrict (Set.Ioo a b))] with x h0
      simp only [taylorPoly, Finset.univ_eq_empty, Finset.sum_empty]
      exact h0
  | k + 1, c => by
      obtain ⟨d, hd_pts, hd_top, hd_ae⟩ :=
        exists_wkp_taylorPoly (p := p) hab hx₀ k (fun j : Fin k ↦ c j.succ)
      have hcont : ContinuousOn (taylorPoly x₀ c) (Set.Icc a b) :=
        continuousOn_taylorPoly x₀ c (Set.Icc a b)
      have hmem : MemLp (taylorPoly x₀ c) p (volume.restrict (intervalOpen a b : Set ℝ)) :=
        continuousOn_memLp_Ioo hcont
      have hline : HasWeakLineDerivOn volume (intervalOpen a b)
          (taylorPoly x₀ c) (Wkp.value k d) 1 := by
        have h1 : HasWeakLineDerivOn volume (intervalOpen a b)
            (taylorPoly x₀ c) (taylorPoly x₀ (fun j : Fin k ↦ c j.succ)) 1 := by
          refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
            ((hcont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
            ?_ (fun x _ ↦ ?_)
          · exact ((continuousOn_taylorPoly x₀ (fun j : Fin k ↦ c j.succ) (Set.Icc a b)).mono
              Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
          · simpa using (hasDerivAt_taylorPoly x₀ c x).hasFDerivAt.hasLineDerivAt 1
        exact h1.congr_ae_deriv hd_ae.symm
      obtain ⟨u, hu_ae⟩ := Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn k hmem
        (fun v : ℝ ↦ v • d) fun v ↦ by
          have hv := hline.smul_direction v
          have hveq : (v • (Wkp.value k d : ℝ → ℝ)) =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)]
              (Wkp.value k (v • d) : ℝ → ℝ) := by
            rw [Wkp.value_smul]
            exact (Lp.coeFn_smul v _).symm
          simpa only [smul_eq_mul, mul_one] using hv.congr_ae_deriv hveq
      have hu_d : Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u) = d := by
        have hu1 := Classical.choose_spec (hasWeakLineDerivOn_one_of_wkp_succ k u)
        have hline_u : HasWeakLineDerivOn volume (intervalOpen a b)
            (Wkp.value (k + 1) u) (Wkp.value k d) 1 := hline.congr_ae hu_ae.symm
        apply Wkp.ext k
        ext1
        exact hu1.ae_eq hline_u
      refine ⟨u, fun j hj ↦ ?_, ?_, hu_ae⟩
      · cases j with
        | zero =>
            rw [realDerivAt_eq_of_continuousOn hab hx₀ 0 hj u hcont
              (by rw [realWeakDerivLp_zero]; exact hu_ae)]
            exact taylorPoly_self x₀ c
        | succ j =>
            change realDerivAt x₀ j (Nat.lt_of_succ_lt_succ hj)
              (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u)) = c ⟨j + 1, hj⟩
            rw [hu_d]
            exact hd_pts j (Nat.lt_of_succ_lt_succ hj)
      · change realWeakDerivLp k le_rfl
          (Classical.choose (hasWeakLineDerivOn_one_of_wkp_succ k u)) = 0
        rw [hu_d]
        exact hd_top

end IntervalWeakDerivatives

section AnchoredSobolevSpace

/-- The atom-augmented measure
`μ = ∑_{j < k} δ_{inl j} + volume|_{(a, b)}` on `Fin k ⊕ ℝ`. -/
@[expose] noncomputable def augmentedMeasure (k : ℕ) (a b : ℝ) : Measure (Fin k ⊕ ℝ) :=
  (Measure.count : Measure (Fin k)).map Sum.inl +
    (volume.restrict (intervalOpen a b : Set ℝ)).map Sum.inr

theorem augmentedMeasure_def (k : ℕ) (a b : ℝ) :
    augmentedMeasure k a b =
      (Measure.count : Measure (Fin k)).map Sum.inl +
        (volume.restrict (intervalOpen a b : Set ℝ)).map Sum.inr :=
  rfl

theorem augmentedMeasure_isFiniteMeasure (k : ℕ) (a b : ℝ) :
    IsFiniteMeasure (augmentedMeasure k a b) := by
  rw [augmentedMeasure_def]
  have h1 : IsFiniteMeasure ((Measure.count : Measure (Fin k)).map (Sum.inl (β := ℝ))) :=
    Measure.isFiniteMeasure_map _ Sum.inl
  have h2 : IsFiniteMeasure (volume.restrict (intervalOpen a b : Set ℝ)) :=
    ⟨by simp [coe_intervalOpen, Real.volume_Ioo]⟩
  have h3 :
      IsFiniteMeasure ((volume.restrict (intervalOpen a b : Set ℝ)).map (Sum.inr (α := Fin k))) :=
    Measure.isFiniteMeasure_map _ Sum.inr
  infer_instance

/-- Complex anchored Sobolev space `W^{k,p}(a, b)` with base point `x₀ ∈ (a, b)`.
Its elements have real and imaginary parts in `TauCeti.Wkp volume (intervalOpen a b) p k`. -/
@[ext]
structure AnchoredSobolev (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b x₀ : ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b) where
  /-- Real part in `W^{k,p}(a, b; ℝ)`. -/
  re : Wkp volume (intervalOpen a b) p k
  /-- Imaginary part in `W^{k,p}(a, b; ℝ)`. -/
  im : Wkp volume (intervalOpen a b) p k

namespace AnchoredSobolev

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b x₀ : ℝ}
  {hab : a < b} {hx₀ : x₀ ∈ Set.Ioo a b}

noncomputable instance : Zero (AnchoredSobolev k p hab hx₀) := ⟨⟨0, 0⟩⟩
noncomputable instance : Add (AnchoredSobolev k p hab hx₀) :=
  ⟨fun f g ↦ ⟨f.re + g.re, f.im + g.im⟩⟩
noncomputable instance : Neg (AnchoredSobolev k p hab hx₀) := ⟨fun f ↦ ⟨-f.re, -f.im⟩⟩
noncomputable instance : Sub (AnchoredSobolev k p hab hx₀) :=
  ⟨fun f g ↦ ⟨f.re - g.re, f.im - g.im⟩⟩
noncomputable instance : SMul ℕ (AnchoredSobolev k p hab hx₀) := ⟨fun n f ↦ ⟨n • f.re, n • f.im⟩⟩
noncomputable instance : SMul ℤ (AnchoredSobolev k p hab hx₀) := ⟨fun n f ↦ ⟨n • f.re, n • f.im⟩⟩
noncomputable instance : SMul ℝ (AnchoredSobolev k p hab hx₀) := ⟨fun r f ↦ ⟨r • f.re, r • f.im⟩⟩
noncomputable instance : SMul ℂ (AnchoredSobolev k p hab hx₀) :=
  ⟨fun c f ↦ ⟨c.re • f.re - c.im • f.im, c.re • f.im + c.im • f.re⟩⟩

@[simp] theorem zero_re : (0 : AnchoredSobolev k p hab hx₀).re = 0 := rfl
@[simp] theorem zero_im : (0 : AnchoredSobolev k p hab hx₀).im = 0 := rfl
@[simp] theorem add_re (f g : AnchoredSobolev k p hab hx₀) : (f + g).re = f.re + g.re := rfl
@[simp] theorem add_im (f g : AnchoredSobolev k p hab hx₀) : (f + g).im = f.im + g.im := rfl
@[simp] theorem neg_re (f : AnchoredSobolev k p hab hx₀) : (-f).re = -f.re := rfl
@[simp] theorem neg_im (f : AnchoredSobolev k p hab hx₀) : (-f).im = -f.im := rfl
@[simp] theorem sub_re (f g : AnchoredSobolev k p hab hx₀) : (f - g).re = f.re - g.re := rfl
@[simp] theorem sub_im (f g : AnchoredSobolev k p hab hx₀) : (f - g).im = f.im - g.im := rfl
@[simp] theorem rsmul_re (r : ℝ) (f : AnchoredSobolev k p hab hx₀) : (r • f).re = r • f.re := rfl
@[simp] theorem rsmul_im (r : ℝ) (f : AnchoredSobolev k p hab hx₀) : (r • f).im = r • f.im := rfl
@[simp] theorem smul_re (c : ℂ) (f : AnchoredSobolev k p hab hx₀) :
    (c • f).re = c.re • f.re - c.im • f.im := rfl
@[simp] theorem smul_im (c : ℂ) (f : AnchoredSobolev k p hab hx₀) :
    (c • f).im = c.re • f.im + c.im • f.re := rfl

noncomputable instance : AddCommGroup (AnchoredSobolev k p hab hx₀) where
  add_assoc f g h := by ext1 <;> simp [add_assoc]
  zero_add f := by ext1 <;> simp
  add_zero f := by ext1 <;> simp
  nsmul n f := n • f
  nsmul_zero f := by ext1 <;> exact zero_nsmul _
  nsmul_succ n f := by ext1 <;> exact succ_nsmul _ _
  zsmul n f := n • f
  zsmul_zero' f := by ext1 <;> exact zero_zsmul _
  zsmul_succ' n f := by ext1 <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n f := by ext1 <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel f := by ext1 <;> simp
  add_comm f g := by ext1 <;> simp [add_comm]
  sub_eq_add_neg f g := by ext1 <;> simp [sub_eq_add_neg]

noncomputable instance : Module ℂ (AnchoredSobolev k p hab hx₀) where
  one_smul f := by ext1 <;> simp
  mul_smul c d f := by
    ext1
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im]
      module
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im]
      module
  smul_zero c := by ext1 <;> simp
  smul_add c f g := by ext1 <;> simp <;> module
  add_smul c d f := by ext1 <;> simp <;> module
  zero_smul f := by ext1 <;> simp

noncomputable instance : Module ℝ (AnchoredSobolev k p hab hx₀) where
  one_smul f := by ext1 <;> simp
  mul_smul r s f := by ext1 <;> simp [mul_smul]
  smul_zero r := by ext1 <;> simp
  smul_add r f g := by ext1 <;> simp [smul_add]
  add_smul r s f := by ext1 <;> simp [add_smul]
  zero_smul f := by ext1 <;> simp

instance : IsScalarTower ℝ ℂ (AnchoredSobolev k p hab hx₀) where
  smul_assoc r c f := by
    ext1
    · rw [rsmul_re, smul_re]
      simp [smul_sub, mul_smul]
    · rw [rsmul_im, smul_im]
      simp [smul_add, mul_smul]

/-- Point evaluation `f^{(j)}(x₀) ∈ ℂ` (`j : Fin k`) of the `j`-th continuous derivative of
`f : AnchoredSobolev k p hab hx₀` at the base point `x₀`. -/
@[expose] noncomputable def derivAt (f : AnchoredSobolev k p hab hx₀) (j : Fin k) : ℂ :=
  ⟨realDerivAt x₀ j.1 j.2 f.re, realDerivAt x₀ j.1 j.2 f.im⟩

@[simp]
theorem derivAt_re (f : AnchoredSobolev k p hab hx₀) (j : Fin k) :
    (f.derivAt j).re = realDerivAt x₀ j.1 j.2 f.re :=
  rfl

@[simp]
theorem derivAt_im (f : AnchoredSobolev k p hab hx₀) (j : Fin k) :
    (f.derivAt j).im = realDerivAt x₀ j.1 j.2 f.im :=
  rfl

theorem derivAt_add (f g : AnchoredSobolev k p hab hx₀) (j : Fin k) :
    (f + g).derivAt j = f.derivAt j + g.derivAt j := by
  apply Complex.ext <;> simp [realDerivAt_add hab (Ioo_subset_Icc_self hx₀)]

theorem derivAt_smul (c : ℂ) (f : AnchoredSobolev k p hab hx₀) (j : Fin k) :
    (c • f).derivAt j = c * f.derivAt j := by
  apply Complex.ext
  · simp [realDerivAt_sub hab (Ioo_subset_Icc_self hx₀),
      realDerivAt_smul hab (Ioo_subset_Icc_self hx₀)]
  · simp [realDerivAt_add hab (Ioo_subset_Icc_self hx₀),
      realDerivAt_smul hab (Ioo_subset_Icc_self hx₀)]

/-- Highest-order weak derivative `f^{(k)} ∈ Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))`.
-/
@[expose] noncomputable def topDeriv (f : AnchoredSobolev k p hab hx₀) :
    Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ)) :=
  Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.re) +
    Complex.I • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)

theorem topDeriv_def (f : AnchoredSobolev k p hab hx₀) :
    f.topDeriv =
      Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.re) +
        Complex.I • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im) :=
  rfl

@[simp]
theorem topDeriv_zero : (0 : AnchoredSobolev k p hab hx₀).topDeriv = 0 := by
  rw [topDeriv_def]
  change Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl (0 : Wkp volume (intervalOpen a b) p k)) +
    Complex.I • Lp.ofRealLI ℂ p _
      (realWeakDerivLp k le_rfl (0 : Wkp volume (intervalOpen a b) p k)) = 0
  rw [realWeakDerivLp_zero_arg, (Lp.ofRealLI ℂ p _).map_zero, smul_zero, add_zero]

theorem topDeriv_add (f g : AnchoredSobolev k p hab hx₀) :
    (f + g).topDeriv = f.topDeriv + g.topDeriv := by
  simp only [topDeriv_def, add_re, add_im, realWeakDerivLp_add, map_add, smul_add]
  abel

theorem topDeriv_smul (c : ℂ) (f : AnchoredSobolev k p hab hx₀) :
    (c • f).topDeriv = c • f.topDeriv := by
  simp only [topDeriv_def, smul_re, smul_im, realWeakDerivLp_sub, realWeakDerivLp_add,
    realWeakDerivLp_smul, map_sub, map_add]
  have hreal : ∀ (r : ℝ) (u : Lp ℝ p (volume.restrict (intervalOpen a b : Set ℝ))),
      Lp.ofRealLI ℂ p _ (r • u) = (r : ℂ) • Lp.ofRealLI ℂ p _ u := fun r u ↦ by
    ext1
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) (r • u),
      Lp.coeFn_smul (r : ℂ) (Lp.ofRealLI ℂ p _ u),
      Lp.coeFn_ofRealLI (𝕜 := ℂ) u, Lp.coeFn_smul r u] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    apply Complex.ext <;> simp
  rw [hreal, hreal, hreal, hreal]
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  conv_rhs => rw [hc, add_smul, smul_add, smul_add]
  have h1 : ((c.im : ℂ) * Complex.I) • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.re) =
      Complex.I • ((c.im : ℂ) • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.re)) := by
    rw [smul_smul, mul_comm, ← smul_smul]
  have h2 : (c.re : ℂ) • (Complex.I • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)) =
      Complex.I • ((c.re : ℂ) • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)) := by
    rw [smul_smul, mul_comm, ← smul_smul]
  have h3 : ((c.im : ℂ) * Complex.I) •
        (Complex.I • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)) =
      -((c.im : ℂ) • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl f.im)) := by
    rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]
  rw [h1, h2, h3]
  simp only [smul_add]
  abel

theorem eq_of_derivAt_eq_of_topDeriv_eq {f g : AnchoredSobolev k p hab hx₀}
    (hpts : ∀ j : Fin k, f.derivAt j = g.derivAt j) (htop : f.topDeriv = g.topDeriv) :
    f = g := by
  have hre_top : realWeakDerivLp k le_rfl f.re = realWeakDerivLp k le_rfl g.re := by
    have h := congrArg (Lp.reCLM ℂ p _) htop
    dsimp [topDeriv] at h
    rw [map_add, Lp.reCLM_ofRealLI, ← RCLike.I_to_complex, Lp.reCLM_I_smul_ofRealLI, add_zero,
      map_add, Lp.reCLM_ofRealLI, Lp.reCLM_I_smul_ofRealLI, add_zero] at h
    exact h
  have him_top : realWeakDerivLp k le_rfl f.im = realWeakDerivLp k le_rfl g.im := by
    have h := congrArg (Lp.imCLM ℂ p _) htop
    dsimp [topDeriv] at h
    rw [map_add, Lp.imCLM_ofRealLI, ← RCLike.I_to_complex, Lp.imCLM_I_smul_ofRealLI Complex.I_im,
      zero_add, map_add, Lp.imCLM_ofRealLI, Lp.imCLM_I_smul_ofRealLI Complex.I_im, zero_add] at h
    exact h
  exact AnchoredSobolev.ext
    (eq_of_realDerivAt_eq_of_realWeakDerivLp_eq hab (Ioo_subset_Icc_self hx₀)
      (fun j hj ↦ congrArg Complex.re (hpts ⟨j, hj⟩)) hre_top)
    (eq_of_realDerivAt_eq_of_realWeakDerivLp_eq hab (Ioo_subset_Icc_self hx₀)
      (fun j hj ↦ congrArg Complex.im (hpts ⟨j, hj⟩)) him_top)

/-- Cone partial order `f ≤ g` (`g ≥_{k,p} f`) on `AnchoredSobolev k p hab hx₀`:
`f^{(j)}(x₀) ≤ g^{(j)}(x₀)` in `ℂ` for all `j : Fin k`, and `f^{(k)} ≤ g^{(k)}` a.e. on `(a, b)`. -/
noncomputable instance : PartialOrder (AnchoredSobolev k p hab hx₀) where
  le f g := (∀ j : Fin k, f.derivAt j ≤ g.derivAt j) ∧ f.topDeriv ≤ g.topDeriv
  le_refl _ := ⟨fun _ ↦ le_rfl, le_rfl⟩
  le_trans _ _ _ hfg hgh :=
    ⟨fun j ↦ (hfg.1 j).trans (hgh.1 j), hfg.2.trans hgh.2⟩
  le_antisymm f g hfg hgf :=
    eq_of_derivAt_eq_of_topDeriv_eq (fun j ↦ le_antisymm (hfg.1 j) (hgf.1 j))
      (le_antisymm hfg.2 hgf.2)

theorem le_iff {f g : AnchoredSobolev k p hab hx₀} :
    f ≤ g ↔ (∀ j : Fin k, f.derivAt j ≤ g.derivAt j) ∧ f.topDeriv ≤ g.topDeriv :=
  Iff.rfl

theorem nonneg_iff {f : AnchoredSobolev k p hab hx₀} :
    0 ≤ f ↔ (∀ j : Fin k, 0 ≤ f.derivAt j) ∧ 0 ≤ f.topDeriv := by
  have h0 : ∀ j : Fin k, (0 : AnchoredSobolev k p hab hx₀).derivAt j = 0 := fun j ↦ by
    apply Complex.ext <;> simp [realDerivAt_zero hab (Ioo_subset_Icc_self hx₀)]
  have ht0 : (0 : AnchoredSobolev k p hab hx₀).topDeriv = 0 := by
    dsimp [topDeriv]
    rw [realWeakDerivLp_zero_arg, (Lp.ofRealLI ℂ p _).map_zero, smul_zero, add_zero]
  simp [le_iff, h0, ht0]

instance : IsOrderedAddMonoid (AnchoredSobolev k p hab hx₀) where
  add_le_add_left f g hfg c := by
    rw [le_iff] at hfg ⊢
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [derivAt_add, derivAt_add]
      exact add_le_add_left (hfg.1 j) _
    · rw [topDeriv_add, topDeriv_add]
      exact add_le_add_left hfg.2 _

end AnchoredSobolev

end AnchoredSobolevSpace

end Papers.arxiv_2607_27646
