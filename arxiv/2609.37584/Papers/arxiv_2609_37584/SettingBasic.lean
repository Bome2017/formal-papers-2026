module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_37584.ReducedEnergy

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cascades, Transition Cost, Constrained Energetic Solutions, and Erratum 1

Formalization of the discrete-increment assumptions (`\eqref{eq:Idiscrete}`), reachable cascade
sets `\Bcal_k(t, p)`, `\Acal_k(t, p)`, `\Acal(t, p)`, transition cost `\Tc(t, p_-, p_+)`,
left-continuous piecewise constant paths and jump sets `J(p)`, constrained energetic solutions
(Definition 2.4, `\label{def:ces}`), Remark 2.5(b) (`\label{rem:ces}`), and the Erratum 1
counterexample on `\eqref{eq:EI}` from Section 2 of Heiner Olbermann and Hidde Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

* `ElastoPlasticity.HasPositiveMinDissipation`, `ElastoPlasticity.SatisfiesIdiscrete`:
  uniform positive lower bound on nonzero increments and compactness of `S.I`
  (`\eqref{eq:Idiscrete}`).
* `ElastoPlasticity.BcalSeq`, `ElastoPlasticity.AcalSeq`, `ElastoPlasticity.Acal`,
  `ElastoPlasticity.exists_BcalSeq_eq_empty`, `ElastoPlasticity.mem_Acal_iff_of_BcalSeq_eq_empty`:
  reachable metastable cascade sets and finite-step stabilization.
* `ElastoPlasticity.rightLimit`, `ElastoPlasticity.jumpSet`, `ElastoPlasticity.jumpFinset`,
  `ElastoPlasticity.IsLeftContPiecewiseConst`: left-continuous piecewise constant paths.
* `ElastoPlasticity.IsCascadeStep`, `ElastoPlasticity.Tc`,
  `ElastoPlasticity.Tc_lt_top_iff_exists_mem_BcalSeq`: effective transition cost.
* `ElastoPlasticity.ConstrainedEnergeticSolution`,
  `ElastoPlasticity.ConstrainedEnergeticSolutionOriginal`,
  `ElastoPlasticity.constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal`:
  constrained energetic solutions (`\label{def:ces}`) and Remark 2.5(b) (`\label{rem:ces}`).
* `ElastoPlasticity.erratum1System`, `ElastoPlasticity.erratum1Path`,
  `ElastoPlasticity.erratum1_counterexample`: Erratum 1 disproof for `\eqref{eq:EI}` on `B₁(0)`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` Section 2 (`\label{sec:setting}`, lines 621--763):
* `\eqref{eq:Idiscrete}`: `HasPositiveMinDissipation`, `SatisfiesIdiscrete`.
* `\Bcal_k(t, p)`, `\Acal_k(t, p)`, `\Acal(t, p)`: `BcalSeq`, `AcalSeq`, `Acal`.
* `p(t^+)`, `J(p)`, `\Tc(t, p_-, p_+)`: `rightLimit`, `jumpSet`, `IsCascadeStep`, `Tc`.
* `\label{def:ces}` (`\eqref{eq:S}`, `\eqref{eq:EI}`): `ConstrainedEnergeticSolution` (repaired
  `(EI)` over `J(p) ∩ [0, t)`) and `ConstrainedEnergeticSolutionOriginal` (original `(EI)` over
  `J(p) ∩ [0, t]`).
* `\label{rem:ces}`(b) (`\eqref{eq:oldei}`):
  `constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal`.

## Formalization notes

* **Erratum 1 (`arXiv:2609.37584v1`, `\label{def:ces}`, `\eqref{eq:EI}`)**: In the preprint's
  definition of a constrained energetic solution, the dissipation sum in `\eqref{eq:EI}` runs over
  `s ∈ J(p) ∩ [0, t]`. Evaluated at a jump time `t = s ∈ J(p)`, where `p(s)` is still the
  pre-jump state by left-continuity, including `s` adds `\Tc(s, p(s), p(s^+))` to the pre-jump
  energy `Jcal(s, p(s))`. Whenever `0 < \Tc(s, p(s), p(s^+))`, any 1-jump solution satisfying
  `\eqref{eq:S}` and Remark 2.5(b) violates `\eqref{eq:EI}` at `t = s`. Restricting the sum to
  `J(p) ∩ [0, t)` restores the equivalence with `\eqref{eq:oldei}` in Remark 2.5(b), as verified on
  `erratum1System` and `erratum1Path` in `erratum1_counterexample`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_37584.ElastoPlasticity

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval NNReal

/-! ### 1. Discrete Coercivity, Cascades, and Stabilization (`\eqref{eq:Idiscrete}`) -/

section Cascades

/-- Uniform strictly positive dissipation lower bound on nonzero admissible increments
`S.I \ {0}`. -/
def HasPositiveMinDissipation {n : ℕ} (S : ElastoPlasticSystem n) (γ₀ : ℝ) : Prop :=
  0 < γ₀ ∧ ∀ q ∈ S.I, q ≠ 0 → γ₀ ≤ Dcal S q

/-- Definitional unfolding of `HasPositiveMinDissipation`. -/
theorem hasPositiveMinDissipation_def {n : ℕ} (S : ElastoPlasticSystem n) (γ₀ : ℝ) :
    HasPositiveMinDissipation S γ₀ = (0 < γ₀ ∧ ∀ q ∈ S.I, q ≠ 0 → γ₀ ≤ Dcal S q) := by rfl

/-- Discreteness and compactness hypothesis on admissible plastic increments: uniform positive
dissipation lower bound on `S.I \ {0}` and compactness of `S.I` in `PlasticitySpace S.Ω`. -/
def SatisfiesIdiscrete {n : ℕ} (S : ElastoPlasticSystem n) (γ₀ : ℝ) : Prop :=
  HasPositiveMinDissipation S γ₀ ∧ IsCompact S.I

/-- Definitional unfolding of `SatisfiesIdiscrete`. -/
theorem satisfiesIdiscrete_def {n : ℕ} (S : ElastoPlasticSystem n) (γ₀ : ℝ) :
    SatisfiesIdiscrete S γ₀ = (HasPositiveMinDissipation S γ₀ ∧ IsCompact S.I) := by rfl

/-- States `Bcal_k(t, p)` reachable from `p` in exactly `k` nonzero minimizing increments. -/
def BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    ℕ → Set (PlasticitySpace S.Ω)
  | 0 => {p}
  | k + 1 => ⋃ ptilde ∈ BcalSeq S t p k, stepMinimizers S t ptilde \ {ptilde}

/-- Base step `Bcal_0(t, p) = {p}`. -/
@[simp]
theorem BcalSeq_zero {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    BcalSeq S t p 0 = {p} := by rfl

/-- Inductive step for `BcalSeq`. -/
theorem BcalSeq_succ {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω)
    (k : ℕ) :
    BcalSeq S t p (k + 1) =
      ⋃ ptilde ∈ BcalSeq S t p k, stepMinimizers S t ptilde \ {ptilde} := by rfl

/-- States `Acal_k(t, p)` representing stable states reachable in at most `k - 1` steps together
with states reachable in `k` steps. -/
def AcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    ℕ → Set (PlasticitySpace S.Ω)
  | 0 => {p}
  | k + 1 => BcalSeq S t p (k + 1) ∪
      ⋃ ptilde ∈ AcalSeq S t p k, stepMinimizers S t ptilde ∩ {ptilde}

/-- Base step `Acal_0(t, p) = {p}`. -/
@[simp]
theorem AcalSeq_zero {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    AcalSeq S t p 0 = {p} := by rfl

/-- Inductive step for `AcalSeq`. -/
theorem AcalSeq_succ {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω)
    (k : ℕ) :
    AcalSeq S t p (k + 1) =
      BcalSeq S t p (k + 1) ∪
        ⋃ ptilde ∈ AcalSeq S t p k, stepMinimizers S t ptilde ∩ {ptilde} := by rfl

/-- At `k = 1`, `AcalSeq S t p 1 = stepMinimizers S t p`. -/
theorem AcalSeq_one_eq_stepMinimizers {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) : AcalSeq S t p 1 = stepMinimizers S t p := by
  ext p'
  simp only [AcalSeq_succ, AcalSeq_zero, BcalSeq_succ, BcalSeq_zero, Set.mem_union,
    Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_inter_iff, exists_prop,
    exists_eq_left]
  tauto

/-- Limiting reachable stable set `Acal(t, p) = lim_{k → ∞} Acal_k(t, p)`. -/
def Acal {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    Set (PlasticitySpace S.Ω) :=
  {p' | ∃ k₀ : ℕ, ∀ k ≥ k₀, p' ∈ AcalSeq S t p k}

/-- Definitional characterization of membership in `Acal S t p`. -/
theorem mem_Acal_iff {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p p' : PlasticitySpace S.Ω) :
    p' ∈ Acal S t p ↔ ∃ k₀ : ℕ, ∀ k ≥ k₀, p' ∈ AcalSeq S t p k := by rfl

/-- Energy drop along `BcalSeq`: every `p' ∈ BcalSeq S t p k` satisfies
`Jcal(t, p') + k * γ₀ ≤ Jcal(t, p)` under `HasPositiveMinDissipation S γ₀`. -/
theorem Jcal_add_mul_le_of_mem_BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hγ₀ : HasPositiveMinDissipation S γ₀) (t : ℝ) (p : PlasticitySpace S.Ω) :
    ∀ {k : ℕ} {p' : PlasticitySpace S.Ω}, p' ∈ BcalSeq S t p k →
      Jcal S t p' + (k : ℝ) * γ₀ ≤ Jcal S t p
  | 0, _, hp' => by
    rw [BcalSeq_zero, Set.mem_singleton_iff] at hp'
    subst hp'; simp
  | k + 1, p', hp' => by
    rw [BcalSeq_succ, Set.mem_iUnion] at hp'
    rcases hp' with ⟨ptilde, hpt⟩
    rw [Set.mem_iUnion] at hpt
    rcases hpt with ⟨hmem_k, hp'_min, hp'_ne⟩
    obtain ⟨hinc_mem, hdrop⟩ := stepMinimizers_energy_drop S t hp'_min
    have hq_ne : p' - ptilde ≠ 0 := sub_ne_zero.mpr hp'_ne
    have hdiss : γ₀ ≤ Dcal S (p' - ptilde) := hγ₀.2 _ hinc_mem hq_ne
    have hih := Jcal_add_mul_le_of_mem_BcalSeq S hγ₀ t p hmem_k
    push_cast
    linarith

/-- Finite-step extinction of `BcalSeq` under `HasPositiveMinDissipation S γ₀` and `S.f t = 0`. -/
theorem exists_BcalSeq_eq_empty {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hγ₀ : HasPositiveMinDissipation S γ₀) {t : ℝ} (hf : S.f t = 0)
    (p : PlasticitySpace S.Ω) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, BcalSeq S t p k = ∅ := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Jcal S t p / γ₀)
  refine ⟨max k₀ 1, le_max_right _ _, fun k hk ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro p' hp'
  have hle := Jcal_add_mul_le_of_mem_BcalSeq S hγ₀ t p hp'
  have hnn := Jcal_nonneg_of_f_eq_zero S hf p'
  have hk_gt : Jcal S t p / γ₀ < (k : ℝ) :=
    hk₀.trans_le (Nat.cast_le.mpr ((le_max_left k₀ 1).trans hk))
  have hmul : Jcal S t p < (k : ℝ) * γ₀ := (div_lt_iff₀ hγ₀.1).mp hk_gt
  linarith

private lemma exists_mem_BcalSeq_of_mem_AcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) :
    ∀ {k : ℕ} {p' : PlasticitySpace S.Ω}, p' ∈ AcalSeq S t p k →
      ∃ j : ℕ, j ≤ k ∧ p' ∈ BcalSeq S t p j
  | 0, _, hp' => ⟨0, le_rfl, by simpa only [AcalSeq_zero, BcalSeq_zero] using hp'⟩
  | k + 1, p', hp' => by
    rw [AcalSeq_succ, Set.mem_union] at hp'
    rcases hp' with hB | hA
    · exact ⟨k + 1, le_rfl, hB⟩
    · rw [Set.mem_iUnion] at hA
      rcases hA with ⟨ptilde, hpt⟩
      rw [Set.mem_iUnion] at hpt
      rcases hpt with ⟨hpA, _, hpeq⟩
      rw [Set.mem_singleton_iff] at hpeq
      subst hpeq
      obtain ⟨j, hj, hBj⟩ := exists_mem_BcalSeq_of_mem_AcalSeq S t p hpA
      exact ⟨j, hj.trans (Nat.le_succ k), hBj⟩

private lemma mem_Acal_of_stable_and_mem_BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) {k : ℕ} {p' : PlasticitySpace S.Ω}
    (hB : p' ∈ BcalSeq S t p k) (hstab : p' ∈ stepMinimizers S t p') :
    p' ∈ Acal S t p := by
  have hmem_k : p' ∈ AcalSeq S t p k := by
    cases k with
    | zero => simpa [BcalSeq_zero, AcalSeq_zero] using hB
    | succ m => exact Set.mem_union_left _ hB
  have hall : ∀ m : ℕ, p' ∈ AcalSeq S t p (k + m) := by
    intro m
    induction m with
    | zero => simpa using hmem_k
    | succ m ih =>
      rw [← add_assoc, AcalSeq_succ]
      refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨p', Set.mem_iUnion.mpr ⟨ih, ?_⟩⟩)
      exact ⟨hstab, rfl⟩
  refine ⟨k, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hall m

/-- Once `BcalSeq S t p k = ∅` for all `k ≥ k₀`, `Acal` equals
`{p' | p' ∈ stepMinimizers S t p' ∧ ∃ k, p' ∈ BcalSeq S t p k}`. -/
theorem mem_Acal_iff_of_BcalSeq_eq_empty {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) {k₀ : ℕ}
    (hempty : ∀ k ≥ k₀, BcalSeq S t p k = ∅) (p' : PlasticitySpace S.Ω) :
    p' ∈ Acal S t p ↔ p' ∈ stepMinimizers S t p' ∧ ∃ k : ℕ, p' ∈ BcalSeq S t p k := by
  constructor
  · rintro ⟨m₀, hm₀⟩
    have hm1 : p' ∈ AcalSeq S t p (max m₀ k₀) := hm₀ _ (le_max_left _ _)
    have hm2 : p' ∈ AcalSeq S t p (max m₀ k₀ + 1) := hm₀ _ ((le_max_left _ _).trans (Nat.le_succ _))
    rw [AcalSeq_succ, hempty _ ((le_max_right _ _).trans (Nat.le_succ _)), Set.empty_union,
      Set.mem_iUnion] at hm2
    rcases hm2 with ⟨ptilde, hpt⟩
    rw [Set.mem_iUnion] at hpt
    rcases hpt with ⟨_, hpmin, hpeq⟩
    rw [Set.mem_singleton_iff] at hpeq
    subst hpeq
    obtain ⟨j, _, hBj⟩ := exists_mem_BcalSeq_of_mem_AcalSeq S t p hm1
    exact ⟨hpmin, j, hBj⟩
  · rintro ⟨hstab, _, hB⟩
    exact mem_Acal_of_stable_and_mem_BcalSeq S t p hB hstab

/-- Stabilization of `AcalSeq S t p` once `BcalSeq S t p k = ∅` for `k ≥ k₀` (`1 ≤ k₀`). -/
theorem AcalSeq_eq_Acal_of_ge {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p : PlasticitySpace S.Ω) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hempty : ∀ k ≥ k₀, BcalSeq S t p k = ∅) {k : ℕ} (hk : k₀ ≤ k) :
    AcalSeq S t p k = Acal S t p := by
  have hk_step : ∀ m : ℕ, AcalSeq S t p (k₀ + m) = AcalSeq S t p k₀ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, AcalSeq_succ, hempty _ (by omega), Set.empty_union, ih]
      ext p'
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨q, _, _, rfl⟩
        exact ‹p' ∈ AcalSeq S t p k₀›
      · intro hA
        refine ⟨p', hA, ?_, rfl⟩
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk₀)
        have hA' := hA
        rw [AcalSeq_succ, hempty (m' + 1) le_rfl] at hA'
        rcases hA' with hfalse | hU
        · exact False.elim hfalse
        · rw [Set.mem_iUnion] at hU
          rcases hU with ⟨q, hq⟩
          rw [Set.mem_iUnion] at hq
          rcases hq with ⟨_, hqmin, hqeq⟩
          rw [Set.mem_singleton_iff] at hqeq
          subst hqeq
          exact hqmin
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hk_step m]
  ext p'
  rw [mem_Acal_iff]
  constructor
  · intro hp'
    refine ⟨k₀, fun j hj ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    rwa [hk_step r]
  · rintro ⟨m₀, hm₀⟩
    have hm := hm₀ (k₀ + m₀) (Nat.le_add_left m₀ k₀)
    rwa [hk_step m₀] at hm

end Cascades

/-! ### 2. Left-Continuous Piecewise Constant Paths, Transition Cost, and Solutions -/

section Solutions

/-- Right limit `p(t⁺) := lim_{s ↓ t} p(s)`. -/
def rightLimit {E : Type*} [TopologicalSpace E] [Nonempty E] (p : ℝ → E) (t : ℝ) : E :=
  Filter.limUnder (𝓝[>] t) p

/-- Identification of `rightLimit p t` from an explicit `Tendsto` limit. -/
theorem rightLimit_eq_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E] [Nonempty E]
    {p : ℝ → E} {t : ℝ} {q : E} (hq : Filter.Tendsto p (𝓝[>] t) (𝓝 q)) :
    rightLimit p t = q := by
  change Filter.limUnder (𝓝[>] t) p = q
  exact hq.limUnder_eq

/-- Discrete jump set `J(p) := { t ∈ [0, T) | p(t) ≠ p(t⁺) }`. -/
def jumpSet {E : Type*} [TopologicalSpace E] [Nonempty E] (T : ℝ) (p : ℝ → E) : Set ℝ :=
  {t ∈ Ico 0 T | p t ≠ rightLimit p t}

/-- Membership characterization for `jumpSet`. -/
@[simp, grind =]
theorem mem_jumpSet_iff {E : Type*} [TopologicalSpace E] [Nonempty E]
    (T : ℝ) (p : ℝ → E) (t : ℝ) :
    t ∈ jumpSet T p ↔ t ∈ Ico 0 T ∧ p t ≠ rightLimit p t := by rfl

/-- Finite-set representation of `jumpSet T p` (empty if infinite). -/
def jumpFinset {E : Type*} [TopologicalSpace E] [Nonempty E] (T : ℝ) (p : ℝ → E) : Finset ℝ := by
  classical
  exact if h : (jumpSet T p).Finite then h.toFinset else ∅

/-- Equivalence of `jumpFinset T p` with `jumpSet T p` whenever `jumpSet T p` is finite. -/
theorem coe_jumpFinset_of_finite {E : Type*} [TopologicalSpace E] [Nonempty E]
    {T : ℝ} {p : ℝ → E} (hfin : (jumpSet T p).Finite) :
    (jumpFinset T p : Set ℝ) = jumpSet T p := by
  classical
  rw [jumpFinset, dite_eq_left hfin, Set.Finite.coe_toFinset]

/-- Left-continuous piecewise constant paths `p : [0, T] → E` with finitely many jumps. -/
def IsLeftContPiecewiseConst {E : Type*} [TopologicalSpace E] [Nonempty E]
    (T : ℝ) (p : ℝ → E) : Prop :=
  (∀ t ∈ Ioc 0 T, ContinuousWithinAt p (Icc 0 t) t) ∧
    (∀ t ∈ Ico 0 T, ∃ q : E, Filter.Tendsto p (𝓝[>] t) (𝓝 q)) ∧
    (jumpSet T p).Finite ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → Disjoint (Ioo a b) (jumpSet T p) →
      ∀ t ∈ Ioc a b, p t = rightLimit p a)

/-- If `Ico 0 t` contains no jumps of a left-continuous piecewise constant path `p`, then
`p t = p 0`. -/
theorem IsLeftContPiecewiseConst.eq_zero_of_disjoint {E : Type*} [TopologicalSpace E] [Nonempty E]
    {T : ℝ} {p : ℝ → E} (hp : IsLeftContPiecewiseConst T p)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hdisj : Disjoint (Ico 0 t) (jumpSet T p)) :
    p t = p 0 := by
  have h0_not : (0 : ℝ) ∉ jumpSet T p :=
    fun hmem ↦ (Set.disjoint_left.mp hdisj) (left_mem_Ico.mpr ht.1) hmem
  have h0_eq : p 0 = rightLimit p 0 := by
    by_contra hne
    exact h0_not ⟨left_mem_Ico.mpr (ht.1.trans_le ht.2), hne⟩
  rw [h0_eq]
  exact hp.2.2.2 0 t le_rfl ht.1 ht.2 (hdisj.mono_left Ioo_subset_Ico_self) t ⟨ht.1, le_rfl⟩

/-- An admissible minimizing cascade of length `m ≥ 1` connecting `pMinus` to `pPlus` at time
`t`. -/
def IsCascadeStep {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (pMinus pPlus : PlasticitySpace S.Ω) (m : ℕ) (seq : ℕ → PlasticitySpace S.Ω) : Prop :=
  1 ≤ m ∧ seq 0 = pMinus ∧ seq m = pPlus ∧
    ∀ i < m, seq (i + 1) ∈ stepMinimizers S t (seq i) ∧ seq (i + 1) ≠ seq i

/-- Effective transition cost `\Tc(t, p_-, p_+)` in `EReal`: `0` if `p_- = p_+`, otherwise the
infimum of `∑_{i=0}^{m-1} \Dcal_{\Ical}(p_{i+1} - p_i)` over minimizing cascades `p_0 = p_-`
to `p_m = p_+` with `p_{i+1} ≠ p_i`. -/
def Tc {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (pMinus pPlus : PlasticitySpace S.Ω) : EReal := by
  classical
  exact if pMinus = pPlus then 0
  else sInf {c : EReal | ∃ m seq, IsCascadeStep S t pMinus pPlus m seq ∧
    c = ∑ i ∈ Finset.range m, DcalI S (seq (i + 1) - seq i)}

/-- Definitional unfolding of `Tc` when `pMinus ≠ pPlus`. -/
theorem Tc_of_ne {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {pMinus pPlus : PlasticitySpace S.Ω} (hne : pMinus ≠ pPlus) :
    Tc S t pMinus pPlus =
      sInf {c : EReal | ∃ m seq, IsCascadeStep S t pMinus pPlus m seq ∧
        c = ∑ i ∈ Finset.range m, DcalI S (seq (i + 1) - seq i)} := by
  classical
  rw [Tc, ite_eq_right hne]

/-- `\Tc(t, p, p) = 0`. -/
@[simp]
theorem Tc_self {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) (p : PlasticitySpace S.Ω) :
    Tc S t p p = 0 := by
  classical
  rw [Tc, ite_eq_left rfl]

/-- Nonnegativity of `Tc`. -/
theorem Tc_nonneg {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (pMinus pPlus : PlasticitySpace S.Ω) : 0 ≤ Tc S t pMinus pPlus := by
  classical
  rw [Tc]
  split_ifs
  · exact le_rfl
  · refine le_sInf ?_
    rintro c ⟨m, seq, _, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ DcalI_nonneg S _

/-- Any admissible minimizing cascade bounds `Tc S t pMinus pPlus` from above. -/
theorem Tc_le_of_isCascadeStep {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {pMinus pPlus : PlasticitySpace S.Ω} {m : ℕ} {seq : ℕ → PlasticitySpace S.Ω}
    (hseq : IsCascadeStep S t pMinus pPlus m seq) :
    Tc S t pMinus pPlus ≤ ∑ i ∈ Finset.range m, DcalI S (seq (i + 1) - seq i) := by
  classical
  rw [Tc]
  split_ifs
  · exact Finset.sum_nonneg fun i _ ↦ DcalI_nonneg S _
  · exact sInf_le ⟨m, seq, hseq, rfl⟩

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma exists_cascadeStep_of_mem_BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (p₀ : PlasticitySpace S.Ω) :
    ∀ {k : ℕ} {pPlus : PlasticitySpace S.Ω},
      1 ≤ k → pPlus ∈ BcalSeq S t p₀ k →
        ∃ seq : ℕ → PlasticitySpace S.Ω, IsCascadeStep S t p₀ pPlus k seq := by
  intro k
  induction k with
  | zero => intro _ hk _; exact absurd hk (by omega)
  | succ k ih =>
    cases k with
    | zero =>
      intro pPlus _ hp
      rw [BcalSeq_succ, BcalSeq_zero, Set.mem_iUnion] at hp
      rcases hp with ⟨ptilde, hpt⟩
      rw [Set.mem_iUnion] at hpt
      rcases hpt with ⟨hpt_eq, hp_min, hp_ne⟩
      rw [Set.mem_singleton_iff] at hpt_eq
      rw [hpt_eq] at hp_min hp_ne
      refine ⟨fun i ↦ if i = 0 then p₀ else pPlus, le_rfl, rfl,
        ite_eq_right (Nat.succ_ne_zero 0), ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero 0)]
      exact ⟨hp_min, hp_ne⟩
    | succ m =>
      intro pPlus _ hp
      rw [BcalSeq_succ, Set.mem_iUnion] at hp
      rcases hp with ⟨ptilde, hpt⟩
      rw [Set.mem_iUnion] at hpt
      rcases hpt with ⟨hpt_mem, hp_min, hp_ne⟩
      obtain ⟨seq₀, _, h0, hlast, hsteps⟩ :=
        ih (Nat.succ_le_succ (Nat.zero_le m)) hpt_mem
      refine ⟨fun i ↦ if i ≤ m + 1 then seq₀ i else pPlus, by omega, ?_, ?_, ?_⟩
      · dsimp only; rw [ite_eq_left (Nat.zero_le _), h0]
      · dsimp only; rw [ite_eq_right (by omega)]
      · intro i hi
        by_cases hil : i < m + 1
        · have hi1 : i ≤ m + 1 := hil.le
          have hi2 : i + 1 ≤ m + 1 := hil
          dsimp only
          rw [ite_eq_left hi1, ite_eq_left hi2]
          exact hsteps i hil
        · have hieq : i = m + 1 := by omega
          subst hieq
          have hnot : ¬ (m + 1 + 1 ≤ m + 1) := by omega
          dsimp only
          rw [ite_eq_left le_rfl, ite_eq_right hnot, hlast]
          exact ⟨hp_min, hp_ne⟩

private lemma mem_BcalSeq_of_isCascadeStep {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {pMinus pPlus : PlasticitySpace S.Ω} {m : ℕ} {seq : ℕ → PlasticitySpace S.Ω}
    (hseq : IsCascadeStep S t pMinus pPlus m seq) :
    pPlus ∈ BcalSeq S t pMinus m := by
  have hstep : ∀ i ≤ m, seq i ∈ BcalSeq S t pMinus i := by
    intro i hi
    induction i with
    | zero => rw [BcalSeq_zero, hseq.2.1]; rfl
    | succ i ih =>
      rw [BcalSeq_succ, Set.mem_iUnion]
      obtain ⟨hmin, hne⟩ := hseq.2.2.2 i hi
      exact ⟨seq i, Set.mem_iUnion.mpr ⟨ih (Nat.le_of_succ_le hi), hmin, hne⟩⟩
  rw [← hseq.2.2.1]
  exact hstep m le_rfl

/-- Characterization of finite transition cost: `Tc S t pMinus pPlus < ⊤` iff
`pPlus ∈ BcalSeq S t pMinus k` for some `k : ℕ`. -/
theorem Tc_lt_top_iff_exists_mem_BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    (pMinus pPlus : PlasticitySpace S.Ω) :
    Tc S t pMinus pPlus < ⊤ ↔ ∃ k : ℕ, pPlus ∈ BcalSeq S t pMinus k := by
  classical
  by_cases hEq : pMinus = pPlus
  · subst hEq
    exact ⟨fun _ ↦ ⟨0, by rw [BcalSeq_zero]; rfl⟩,
      fun _ ↦ by rw [Tc_self]; exact EReal.coe_lt_top 0⟩
  · constructor
    · intro hlt
      rw [Tc_of_ne S t hEq] at hlt
      obtain ⟨c, ⟨m, seq, hseq, _⟩, _⟩ := sInf_lt_iff.mp hlt
      exact ⟨m, mem_BcalSeq_of_isCascadeStep S t hseq⟩
    · rintro ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        cases k with
        | zero =>
          rw [BcalSeq_zero, Set.mem_singleton_iff] at hk
          exact False.elim (hEq hk.symm)
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      obtain ⟨seq, hseq⟩ := exists_cascadeStep_of_mem_BcalSeq S t pMinus hk1 hk
      have hsum_eq : ∑ i ∈ Finset.range k, DcalI S (seq (i + 1) - seq i) =
          ((∑ i ∈ Finset.range k, Dcal S (seq (i + 1) - seq i) : ℝ) : EReal) := by
        have hterm : ∀ i ∈ Finset.range k,
            DcalI S (seq (i + 1) - seq i) = ((Dcal S (seq (i + 1) - seq i) : ℝ) : EReal) :=
          fun i hi ↦ DcalI_of_mem S (stepMinimizers_energy_drop S t
            (hseq.2.2.2 i (Finset.mem_range.mp hi)).1).1
        rw [Finset.sum_congr rfl hterm, ereal_coe_finset_sum]
      exact (Tc_le_of_isCascadeStep S t hseq).trans_lt (hsum_eq ▸ EReal.coe_lt_top _)

/-- Telescoping energy bound along a cascade: if `pPlus ∈ BcalSeq S t pMinus k`, then
`\Tc(t, p_-, p_+) ≤ Jcal(t, p_-) - Jcal(t, p_+)`. -/
theorem Tc_le_Jcal_sub_of_mem_BcalSeq {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {pMinus pPlus : PlasticitySpace S.Ω} {k : ℕ} (hk : pPlus ∈ BcalSeq S t pMinus k) :
    Tc S t pMinus pPlus ≤ ((Jcal S t pMinus - Jcal S t pPlus : ℝ) : EReal) := by
  by_cases hEq : pMinus = pPlus
  · subst hEq; simp
  · have hk1 : 1 ≤ k := by
      cases k with
      | zero => rw [BcalSeq_zero, Set.mem_singleton_iff] at hk; exact absurd hk.symm hEq
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨seq, hseq⟩ := exists_cascadeStep_of_mem_BcalSeq S t pMinus hk1 hk
    have hsum_le : ∑ i ∈ Finset.range k, DcalI S (seq (i + 1) - seq i) ≤
        ((Jcal S t pMinus - Jcal S t pPlus : ℝ) : EReal) := by
      have hterm : ∀ i ∈ Finset.range k,
          DcalI S (seq (i + 1) - seq i) = ((Dcal S (seq (i + 1) - seq i) : ℝ) : EReal) :=
        fun i hi ↦ DcalI_of_mem S (stepMinimizers_energy_drop S t
          (hseq.2.2.2 i (Finset.mem_range.mp hi)).1).1
      rw [Finset.sum_congr rfl hterm, ereal_coe_finset_sum, EReal.coe_le_coe_iff]
      have hdrop : ∀ i ∈ Finset.range k,
          Dcal S (seq (i + 1) - seq i) ≤ Jcal S t (seq i) - Jcal S t (seq (i + 1)) := by
        intro i hi
        linarith [(stepMinimizers_energy_drop S t (hseq.2.2.2 i (Finset.mem_range.mp hi)).1).2]
      have htele : ∑ i ∈ Finset.range k, (Jcal S t (seq i) - Jcal S t (seq (i + 1))) =
          Jcal S t pMinus - Jcal S t pPlus := by
        rw [Finset.sum_range_sub' (fun i ↦ Jcal S t (seq i)) k, hseq.2.1, hseq.2.2.1]
      exact (Finset.sum_le_sum hdrop).trans_eq htele
    exact (Tc_le_of_isCascadeStep S t hseq).trans hsum_le

/-- Constrained energetic solution: a left-continuous piecewise constant path `p : [0, T] → P`
satisfying incremental stability at every `t ∈ [0, T]` and the energy inequality with the jump
sum indexed over `J(p) ∩ [0, t)`. -/
structure ConstrainedEnergeticSolution {n : ℕ} (S : ElastoPlasticSystem n)
    (p : ℝ → PlasticitySpace S.Ω) : Prop where
  /-- Left-continuity and piecewise constancy with finite jump set. -/
  piecewiseConst : IsLeftContPiecewiseConst S.T p
  /-- Incremental stability at every `t ∈ [0, T]`. -/
  stable : ∀ t ∈ Icc 0 S.T, p t ∈ stepMinimizers S t (p t)
  /-- Energy inequality with jump sum over `J(p) ∩ [0, t)`. -/
  energyInequality : ∀ t ∈ Icc 0 S.T,
    (Jcal S t (p t) : EReal) +
        ∑ s ∈ (jumpFinset S.T p).filter (· < t), Tc S s (p s) (rightLimit p s) ≤
      ((Jcal S 0 (p 0) + ∫ s in (0 : ℝ)..t, energyTimeDeriv S s (p s) : ℝ) : EReal)

/-- Closed-interval variant of `ConstrainedEnergeticSolution` in which the jump sum runs over
`J(p) ∩ [0, t]` (`· ≤ t` rather than `· < t`). -/
structure ConstrainedEnergeticSolutionOriginal {n : ℕ} (S : ElastoPlasticSystem n)
    (p : ℝ → PlasticitySpace S.Ω) : Prop where
  /-- Left-continuity and piecewise constancy with finite jump set. -/
  piecewiseConst : IsLeftContPiecewiseConst S.T p
  /-- Incremental stability at every `t ∈ [0, T]`. -/
  stable : ∀ t ∈ Icc 0 S.T, p t ∈ stepMinimizers S t (p t)
  /-- Closed-interval energy inequality with jump sum over `J(p) ∩ [0, t]`. -/
  energyInequality : ∀ t ∈ Icc 0 S.T,
    (Jcal S t (p t) : EReal) +
        ∑ s ∈ (jumpFinset S.T p).filter (· ≤ t), Tc S s (p s) (rightLimit p s) ≤
      ((Jcal S 0 (p 0) + ∫ s in (0 : ℝ)..t, energyTimeDeriv S s (p s) : ℝ) : EReal)

private lemma real_step_min_of_eq {n : ℕ} (S : ElastoPlasticSystem n) {t : ℝ}
    {pt pr q : PlasticitySpace S.Ω} (hp : pt = pr)
    (hmin : pt ∈ stepMinimizers S t pt) (hq : q - pr ∈ S.I) :
    Jcal S t pr ≤ Jcal S t q + Dcal S (q - pr) := by
  subst hp
  have h := (mem_stepMinimizers_iff S t pt pt).mp hmin q
  rw [sub_self, DcalI_zero, add_zero, DcalI_of_mem S hq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact h

private lemma ereal_step_ineq_of_not_mem {a : ℝ} {d : EReal} (hd : d = ⊤) (b : EReal) :
    b ≤ (a : EReal) + d := by
  subst hd; rw [EReal.coe_add_top]; exact le_top

private lemma ereal_step_ineq_of_mem {a b c : ℝ} {d : EReal} (hd : d = (c : EReal))
    (hle : b ≤ a + c) : (b : EReal) ≤ (a : EReal) + d := by
  subst hd; rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hle

private lemma rightLimit_mem_stepMinimizers {n : ℕ} (S : ElastoPlasticSystem n)
    {p : ℝ → PlasticitySpace S.Ω} (hpw : IsLeftContPiecewiseConst S.T p)
    (hstab : ∀ t ∈ Icc 0 S.T, p t ∈ stepMinimizers S t (p t))
    {s : ℝ} (hs : s ∈ jumpSet S.T p) :
    rightLimit p s ∈ stepMinimizers S s (rightLimit p s) := by
  have hs_le : s < S.T := hs.1.2
  have hfin := hpw.2.2.1
  let above : Finset ℝ := hfin.toFinset.filter (s < ·)
  let b : ℝ := if h : above.Nonempty then above.min' h else S.T
  have hsb : s < b := by
    dsimp only [b]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem above h)).2
    · exact hs_le
  have hbT : b ≤ S.T := by
    dsimp only [b]; split_ifs with h
    · have hm := hfin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem above h)).1
      exact hm.1.2.le
    · exact le_rfl
  have hdisj : Disjoint (Ioo s b) (jumpSet S.T p) := by
    rw [Set.disjoint_left]
    intro r hr hrJ
    have hrmem : r ∈ above := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hrJ, hr.1⟩
    have hle : b ≤ r := by
      have hne : above.Nonempty := ⟨r, hrmem⟩
      dsimp only [b]; rw [dite_eq_left hne]; exact Finset.min'_le above r hrmem
    linarith [hr.2]
  have hp_const : ∀ t ∈ Ioc s b, p t = rightLimit p s := fun t ht ↦
    hpw.2.2.2 s b hs.1.1 hsb hbT hdisj t ht
  let pr := rightLimit p s
  rw [mem_stepMinimizers_iff]
  intro q
  have hlhs : (Jcal S s pr : EReal) + DcalI S (pr - pr) = (Jcal S s pr : EReal) := by
    have h0 : DcalI S (pr - pr) = 0 := (congrArg (DcalI S) (sub_self pr)).trans (DcalI_zero S)
    rw [h0, add_zero]
  rw [hlhs]
  by_cases hq_mem : q - pr ∈ S.I
  · refine ereal_step_ineq_of_mem (DcalI_of_mem S hq_mem) ?_
    have hmem : ∀ t ∈ Ioc s b, t ∈ Icc 0 S.T := fun t ht ↦ ⟨hs.1.1.trans ht.1.le, ht.2.trans hbT⟩
    have hreal : ∀ t ∈ Ioc s b, Jcal S t pr ≤ Jcal S t q + Dcal S (q - pr) :=
      fun t ht ↦ real_step_min_of_eq S (hp_const t ht) (hstab t (hmem t ht)) hq_mem
    have h_ev : ∀ᶠ t in 𝓝[>] s, t ∈ Ioc s b := Ioc_mem_nhdsGT hsb
    have hnhds_le : 𝓝[>] s ≤ 𝓝[Icc 0 S.T] s :=
      nhdsWithin_le_iff.mpr (h_ev.mono fun t ht ↦ hmem t ht)
    have hL : Filter.Tendsto (fun t ↦ Jcal S t pr) (𝓝[>] s) (𝓝 (Jcal S s pr)) :=
      ((continuousOn_Jcal S pr).continuousWithinAt ⟨hs.1.1, hs_le.le⟩).mono_left hnhds_le
    have hR : Filter.Tendsto (fun t ↦ Jcal S t q + Dcal S (q - pr)) (𝓝[>] s)
        (𝓝 (Jcal S s q + Dcal S (q - pr))) :=
      (((continuousOn_Jcal S q).continuousWithinAt ⟨hs.1.1, hs_le.le⟩).mono_left hnhds_le).add
        tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hL hR (h_ev.mono fun t ht ↦ hreal t ht)
  · exact ereal_step_ineq_of_not_mem (DcalI_of_not_mem S hq_mem) _

private lemma intervalIntegral_energyTimeDeriv_const_of_disjoint {n : ℕ}
    (S : ElastoPlasticSystem n) {p : ℝ → PlasticitySpace S.Ω}
    {q : PlasticitySpace S.Ω} {a b : ℝ} (hab : a ≤ b)
    (hconst : ∀ r ∈ Ioo a b, p r = q) :
    ∫ r in a..b, energyTimeDeriv S r (p r) = ∫ r in a..b, energyTimeDeriv S r q := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
    congrArg (energyTimeDeriv S r) (hconst r hr)

private lemma intervalIntegrable_energyTimeDeriv_const_of_disjoint {n : ℕ}
    (S : ElastoPlasticSystem n) {p : ℝ → PlasticitySpace S.Ω}
    {q : PlasticitySpace S.Ω} {a b : ℝ} (ha : a ∈ Icc 0 S.T) (hb : b ∈ Icc 0 S.T) (hab : a ≤ b)
    (hconst : ∀ r ∈ Ioo a b, p r = q) :
    IntervalIntegrable (fun r ↦ energyTimeDeriv S r (p r)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegrable_energyTimeDeriv S q ha hb)).congr_fun
    (fun r hr ↦ congrArg (energyTimeDeriv S r) (hconst r hr).symm) measurableSet_Ioo

private lemma real_filter_lt_eq_erase_max {G : Finset ℝ} {t s₀ : ℝ}
    (hs₀_mem : s₀ ∈ G.filter (· < t)) (hmax : ∀ r ∈ G.filter (· < t), r ≤ s₀) :
    G.filter (· < s₀) = (G.filter (· < t)).erase s₀ := by
  have hs₀_lt : s₀ < t := (Finset.mem_filter.mp hs₀_mem).2
  ext r
  simp only [Finset.mem_filter, Finset.mem_erase]
  refine ⟨fun ⟨hrG, hrs⟩ ↦ ⟨hrs.ne, hrG, hrs.trans hs₀_lt⟩, fun ⟨hrne, hrG, hrt⟩ ↦ ⟨hrG, ?_⟩⟩
  exact lt_of_le_of_ne (hmax r (Finset.mem_filter.mpr ⟨hrG, hrt⟩)) hrne

private lemma finset_sum_ereal_erase_add {G : Finset ℝ} {t s₀ : ℝ} (f : ℝ → EReal)
    (hs₀ : s₀ ∈ G.filter (· < t)) (hfilt : G.filter (· < s₀) = (G.filter (· < t)).erase s₀) :
    ∑ s ∈ G.filter (· < t), f s = ∑ s ∈ G.filter (· < s₀), f s + f s₀ := by
  rw [hfilt, ← Finset.add_sum_erase _ f hs₀, add_comm]

private lemma ei_step_induction {n : ℕ} (S : ElastoPlasticSystem n)
    {p : ℝ → PlasticitySpace S.Ω} (hpw : IsLeftContPiecewiseConst S.T p)
    (hB : ∀ s ∈ jumpSet S.T p, ∃ k : ℕ, rightLimit p s ∈ BcalSeq S s (p s) k) :
    ∀ m : ℕ, ∀ t ∈ Icc 0 S.T, ((jumpFinset S.T p).filter (· < t)).card = m →
      IntervalIntegrable (fun r ↦ energyTimeDeriv S r (p r)) volume 0 t ∧
      (Jcal S t (p t) : EReal) +
          ∑ s ∈ (jumpFinset S.T p).filter (· < t), Tc S s (p s) (rightLimit p s) ≤
        ((Jcal S 0 (p 0) + ∫ s in (0 : ℝ)..t, energyTimeDeriv S s (p s) : ℝ) : EReal) := by
  let G := jumpFinset S.T p
  intro m
  induction m with
  | zero =>
    intro t ht hcard
    have hempty : G.filter (· < t) = ∅ := Finset.card_eq_zero.mp hcard
    have hsum0 : ∑ s ∈ G.filter (· < t), Tc S s (p s) (rightLimit p s) = 0 :=
      (congrArg (fun H : Finset ℝ ↦ ∑ s ∈ H, Tc S s (p s) (rightLimit p s)) hempty).trans
        Finset.sum_empty
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · refine ⟨IntervalIntegrable.refl, ?_⟩
      change (Jcal S 0 (p 0) : EReal) + ∑ s ∈ G.filter (· < 0), _ ≤ _
      rw [hsum0, add_zero, intervalIntegral.integral_same, add_zero]
    · have hdisj : Disjoint (Ico 0 t) (jumpSet S.T p) := by
        rw [Set.disjoint_left]
        intro r hr hrJ
        have hmem_fin : r ∈ G.filter (· < t) := by
          rw [Finset.mem_filter, ← Finset.mem_coe, coe_jumpFinset_of_finite hpw.2.2.1]
          exact ⟨hrJ, hr.2⟩
        rw [hempty] at hmem_fin
        exact Finset.notMem_empty r hmem_fin
      have hp_eq : ∀ r ∈ Ioc 0 t, p r = p 0 := fun r hr ↦
        hpw.eq_zero_of_disjoint ⟨hr.1, hr.2.trans ht.2⟩
          (hdisj.mono_left (Ico_subset_Ico_right hr.2))
      have hint : IntervalIntegrable (fun r ↦ energyTimeDeriv S r (p r)) volume 0 t :=
        intervalIntegrable_energyTimeDeriv_const_of_disjoint S ⟨le_rfl, S.hT.le⟩ ht ht_pos.le
          fun r hr ↦ hp_eq r (Ioo_subset_Ioc_self hr)
      have hint_eq : ∫ s in (0 : ℝ)..t, energyTimeDeriv S s (p s) =
          ∫ s in (0 : ℝ)..t, energyTimeDeriv S s (p 0) :=
        intervalIntegral_energyTimeDeriv_const_of_disjoint S ht_pos.le
          fun r hr ↦ hp_eq r (Ioo_subset_Ioc_self hr)
      have hftc := Jcal_sub_eq_integral S (p 0) ⟨le_rfl, S.hT.le⟩ ht
      have hJt : Jcal S t (p t) = Jcal S t (p 0) := congrArg (Jcal S t) (hp_eq t ⟨ht_pos, le_rfl⟩)
      refine ⟨hint, ?_⟩
      change (Jcal S t (p t) : EReal) + ∑ s ∈ G.filter (· < t), _ ≤ _
      rw [hsum0, add_zero, hJt, hint_eq, EReal.coe_le_coe_iff]
      linarith
  | succ m ih =>
    intro t ht hcard
    let F := G.filter (· < t)
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [show F.card = m + 1 from hcard]; omega)
    let s₀ := F.max' hF_ne
    have hs₀_F : s₀ ∈ F := Finset.max'_mem F hF_ne
    have hs₀_lt : s₀ < t := (Finset.mem_filter.mp hs₀_F).2
    have hs₀_J : s₀ ∈ jumpSet S.T p := by
      have hm := (Finset.mem_filter.mp hs₀_F).1
      rwa [← Finset.mem_coe, coe_jumpFinset_of_finite hpw.2.2.1] at hm
    have hs₀_Icc : s₀ ∈ Icc 0 S.T := ⟨hs₀_J.1.1, hs₀_J.1.2.le⟩
    have hdisj : Disjoint (Ioo s₀ t) (jumpSet S.T p) := by
      rw [Set.disjoint_left]
      intro r hr hrJ
      have hrF : r ∈ F := by
        refine Finset.mem_filter.mpr ⟨?_, hr.2⟩
        rw [← Finset.mem_coe, coe_jumpFinset_of_finite hpw.2.2.1]
        exact hrJ
      exact not_lt_of_ge (Finset.le_max' F r hrF) hr.1
    have hp_const : ∀ r ∈ Ioc s₀ t, p r = rightLimit p s₀ :=
      hpw.2.2.2 s₀ t hs₀_J.1.1 hs₀_lt ht.2 hdisj
    have hfilter_eq : G.filter (· < s₀) = F.erase s₀ :=
      real_filter_lt_eq_erase_max hs₀_F (fun r hr ↦ Finset.le_max' F r hr)
    have hcard_prev : (G.filter (· < s₀)).card = m := by
      rw [hfilter_eq, Finset.card_erase_of_mem hs₀_F, hcard, Nat.add_sub_cancel]
    obtain ⟨hi1, hprev⟩ := ih s₀ hs₀_Icc hcard_prev
    have hi2 : IntervalIntegrable (fun r ↦ energyTimeDeriv S r (p r)) volume s₀ t :=
      intervalIntegrable_energyTimeDeriv_const_of_disjoint S hs₀_Icc ht hs₀_lt.le
        fun r hr ↦ hp_const r (Ioo_subset_Ioc_self hr)
    obtain ⟨k, hk⟩ := hB s₀ hs₀_J
    have hTc := Tc_le_Jcal_sub_of_mem_BcalSeq S s₀ hk
    have hftc := Jcal_sub_eq_integral S (rightLimit p s₀) hs₀_Icc ht
    have hint_tail : ∫ r in s₀..t, energyTimeDeriv S r (p r) =
        ∫ r in s₀..t, energyTimeDeriv S r (rightLimit p s₀) :=
      intervalIntegral_energyTimeDeriv_const_of_disjoint S hs₀_lt.le
        fun r hr ↦ hp_const r (Ioo_subset_Ioc_self hr)
    have hint_adj : (∫ r in (0 : ℝ)..s₀, energyTimeDeriv S r (p r)) +
        (∫ r in s₀..t, energyTimeDeriv S r (p r)) =
        ∫ r in (0 : ℝ)..t, energyTimeDeriv S r (p r) :=
      intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsum_split : ∑ s ∈ F, Tc S s (p s) (rightLimit p s) =
        ∑ s ∈ G.filter (· < s₀), Tc S s (p s) (rightLimit p s) +
          Tc S s₀ (p s₀) (rightLimit p s₀) :=
      finset_sum_ereal_erase_add (fun s ↦ Tc S s (p s) (rightLimit p s)) hs₀_F hfilter_eq
    refine ⟨hi1.trans hi2, ?_⟩
    have hJt : Jcal S t (p t) = Jcal S t (rightLimit p s₀) :=
      congrArg (Jcal S t) (hp_const t ⟨hs₀_lt, le_rfl⟩)
    change (Jcal S t (p t) : EReal) + ∑ s ∈ F, Tc S s (p s) (rightLimit p s) ≤ _
    rw [hJt, hsum_split]
    have hstep1 : (Jcal S t (rightLimit p s₀) : EReal) + Tc S s₀ (p s₀) (rightLimit p s₀) ≤
        ((Jcal S s₀ (p s₀) + ∫ r in s₀..t, energyTimeDeriv S r (p r) : ℝ) : EReal) := by
      calc (Jcal S t (rightLimit p s₀) : EReal) + Tc S s₀ (p s₀) (rightLimit p s₀)
          ≤ (Jcal S t (rightLimit p s₀) : EReal) +
              ((Jcal S s₀ (p s₀) - Jcal S s₀ (rightLimit p s₀) : ℝ) : EReal) :=
            add_le_add_right hTc _
        _ = ((Jcal S s₀ (p s₀) + ∫ r in s₀..t, energyTimeDeriv S r (p r) : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            exact congrArg (fun x : ℝ ↦ (x : EReal)) (by linarith [hftc, hint_tail])
    let sumPrev := ∑ s ∈ G.filter (· < s₀), Tc S s (p s) (rightLimit p s)
    let intTail : ℝ := ∫ r in s₀..t, energyTimeDeriv S r (p r)
    calc (Jcal S t (rightLimit p s₀) : EReal) + (sumPrev + Tc S s₀ (p s₀) (rightLimit p s₀))
        = ((Jcal S t (rightLimit p s₀) : EReal) + Tc S s₀ (p s₀) (rightLimit p s₀)) + sumPrev := by
            ac_rfl
      _ ≤ ((Jcal S s₀ (p s₀) + intTail : ℝ) : EReal) + sumPrev := add_le_add_left hstep1 sumPrev
      _ = ((intTail : EReal) + ((Jcal S s₀ (p s₀) : EReal) + sumPrev)) := by
            rw [EReal.coe_add, add_comm (Jcal S s₀ (p s₀) : EReal), add_assoc]
      _ ≤ (intTail : EReal) +
            ((Jcal S 0 (p 0) + ∫ r in (0 : ℝ)..s₀, energyTimeDeriv S r (p r) : ℝ) : EReal) :=
            add_le_add_right hprev (intTail : EReal)
      _ = ((Jcal S 0 (p 0) + ∫ r in (0 : ℝ)..t, energyTimeDeriv S r (p r) : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            exact congrArg (fun x : ℝ ↦ (x : EReal)) (by dsimp only [intTail]; linarith [hint_adj])

/-- Jump-cascade equivalence for constrained energetic solutions: under positive minimum
dissipation `HasPositiveMinDissipation S γ₀` and vanishing body forces `∀ t ∈ [0, T], S.f t = 0`,
a left-continuous piecewise constant path `p` satisfying incremental stability is a constrained
energetic solution iff `rightLimit p s ∈ Acal S s (p s)` for every jump time `s ∈ jumpSet S.T p`.
-/
theorem constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal {n : ℕ}
    (S : ElastoPlasticSystem n) {γ₀ : ℝ} (hγ₀ : HasPositiveMinDissipation S γ₀)
    (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0) {p : ℝ → PlasticitySpace S.Ω}
    (hpw : IsLeftContPiecewiseConst S.T p)
    (hstab : ∀ t ∈ Icc 0 S.T, p t ∈ stepMinimizers S t (p t)) :
    ConstrainedEnergeticSolution S p ↔
      ∀ s ∈ jumpSet S.T p, rightLimit p s ∈ Acal S s (p s) := by
  constructor
  · intro hces s hs
    obtain ⟨_, _, hempty⟩ := exists_BcalSeq_eq_empty S hγ₀ (hf s ⟨hs.1.1, hs.1.2.le⟩) (p s)
    rw [mem_Acal_iff_of_BcalSeq_eq_empty S s (p s) hempty]
    refine ⟨rightLimit_mem_stepMinimizers S hpw hstab hs, ?_⟩
    rw [← Tc_lt_top_iff_exists_mem_BcalSeq]
    have hei := hces.energyInequality S.T ⟨S.hT.le, le_rfl⟩
    let F := (jumpFinset S.T p).filter (· < S.T)
    have hsF : s ∈ F := by
      refine Finset.mem_filter.mpr ⟨?_, hs.1.2⟩
      rw [← Finset.mem_coe, coe_jumpFinset_of_finite hpw.2.2.1]
      exact hs
    have hrest_nn : 0 ≤ ∑ r ∈ F.erase s, Tc S r (p r) (rightLimit p r) :=
      Finset.sum_nonneg fun r _ ↦ Tc_nonneg S r _ _
    have hle_sum : Tc S s (p s) (rightLimit p s) ≤
        ∑ r ∈ F, Tc S r (p r) (rightLimit p r) := by
      rw [← Finset.add_sum_erase F _ hsF]
      exact le_add_of_nonneg_right hrest_nn
    have hJ_le : ((Jcal S S.T (p S.T) : ℝ) : EReal) + Tc S s (p s) (rightLimit p s) ≤
        ((Jcal S 0 (p 0) + ∫ r in (0 : ℝ)..S.T, energyTimeDeriv S r (p r) : ℝ) : EReal) :=
      (add_le_add_right hle_sum _).trans hei
    by_contra htop
    have htop_eq : Tc S s (p s) (rightLimit p s) = ⊤ := top_unique (not_lt.mp htop)
    rw [htop_eq, EReal.coe_add_top] at hJ_le
    exact not_le_of_gt (EReal.coe_lt_top _) hJ_le
  · intro hA
    refine ⟨hpw, hstab, fun t ht ↦ ?_⟩
    have hB : ∀ s ∈ jumpSet S.T p, ∃ k : ℕ, rightLimit p s ∈ BcalSeq S s (p s) k := by
      intro s hs
      obtain ⟨_, _, hempty⟩ := exists_BcalSeq_eq_empty S hγ₀ (hf s ⟨hs.1.1, hs.1.2.le⟩) (p s)
      exact ((mem_Acal_iff_of_BcalSeq_eq_empty S s (p s) hempty _).mp (hA s hs)).2
    exact (ei_step_induction S hpw hB _ t ht rfl).2

end Solutions

/-! ### 3. Erratum 1 Counterexample (`arXiv:2609.37584v1`, `\label{def:ces}`, `\eqref{eq:EI}`) -/

section Erratum1

private abbrev erratum1Omega : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
private instance :
    IsFiniteMeasure (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
private lemma erratum1_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
  (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain
private lemma erratum1_isConnected :
    IsConnected (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball 0 1).isPreconnected⟩

private def erratum1ShearMatrix : SymDevMatrix 2 :=
  ⟨⟨MatrixSpace.ofFun (fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (if p.1 = 0 then (1 : ℝ) else -1) else 0),
    fun i j ↦ by
      simp only [MatrixSpace.ofFun_apply]
      by_cases hij : i = j; · subst hij; rfl
      · simp [hij, Ne.symm hij]⟩,
    by change ∑ i : Fin 2, MatrixSpace.ofFun _ (i, i) = 0; rw [Fin.sum_univ_two]; simp⟩

private lemma norm_sq_erratum1ShearMatrix : ‖erratum1ShearMatrix‖ ^ 2 = 2 := by
  change ‖(erratum1ShearMatrix : SymMatrix 2)‖ ^ 2 = 2
  rw [SymMatrix.norm_sq_eq, Fin.sum_univ_two]; simp [erratum1ShearMatrix]; norm_num
private lemma norm_erratum1ShearMatrix : ‖erratum1ShearMatrix‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_erratum1ShearMatrix]
private def erratum1Increment : PlasticitySpace erratum1Omega :=
  Lp.const 2 (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))) erratum1ShearMatrix
private lemma volume_real_erratum1Omega :
    volume.real (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  change volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]; simp [Real.pi_nonneg]
private lemma erratum1Increment_ne_zero : erratum1Increment ≠ 0 := by
  intro h0
  have hnorm : ‖erratum1Increment‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, zero_mul]
  rw [← Lp.integral_norm_sq_eq_norm_sq] at hnorm
  have hae : ∀ᵐ x ∂volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ‖erratum1Increment x‖ ^ 2 = 2 := by
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))) erratum1ShearMatrix]
      with x hx
    have hc : erratum1Increment x = erratum1ShearMatrix := hx
    rw [hc, norm_sq_erratum1ShearMatrix]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ, ← measureReal_def, volume_real_erratum1Omega] at hnorm
  nlinarith [Real.pi_pos]
private def erratum1CoordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) •
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
private def erratum1BaseCoord (i : Fin 2) : TauCeti.W1p volume erratum1Omega 2 :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := erratum1Omega) (p := 2) isBounded_ball (erratum1CoordCLM i)).choose
private def erratum1BaseDisp : TauCeti.PDE.SobolevH1Vec erratum1Omega :=
  WithLp.toLp 2 erratum1BaseCoord
private lemma erratum1BaseDisp_apply (i : Fin 2) :
    erratum1BaseDisp i = erratum1BaseCoord i := rfl

private lemma symmStrainLp_erratum1BaseDisp :
    symmStrainLp erratum1Omega erratum1BaseDisp =
      ((1 / 2 : ℝ) • toSymMatrixLp erratum1Omega erratum1Increment) := by
  let μ := volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hgrad : ∀ i : Fin 2,
      ∀ᵐ x ∂μ, TauCeti.W1p.gradient (erratum1BaseDisp i) x =
        (if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) • EuclideanSpace.single i (1 : ℝ) := by
    intro i
    filter_upwards [(TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (Omega := erratum1Omega) (p := 2) isBounded_ball
      (erratum1CoordCLM i)).choose_spec.2] with x hx
    rw [erratum1BaseDisp_apply, erratum1BaseCoord, hx]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply]
    fin_cases i <;> simp [erratum1CoordCLM, inner_smul_left]
  have hpart : ∀ i j : Fin 2,
      ∀ᵐ x ∂μ, TauCeti.PDE.w1pPartialDerivL j (erratum1BaseDisp i) x =
        if i = j then (if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) else 0 := fun i j ↦ by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (erratum1BaseDisp i), hgrad i]
      with x hx1 hx2
    rw [hx1, hx2, inner_smul_left, conj_trivial, EuclideanSpace.inner_single_right]
    fin_cases i <;> fin_cases j <;> simp
  have hstrain : ∀ i j : Fin 2,
      ∀ᵐ x ∂μ, TauCeti.PDE.sobolevSymmStrainL erratum1BaseDisp i j x =
        if i = j then (if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) else 0 := fun i j ↦ by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
        (TauCeti.PDE.w1pPartialDerivL j (erratum1BaseDisp i) +
          TauCeti.PDE.w1pPartialDerivL i (erratum1BaseDisp j)),
      Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL j (erratum1BaseDisp i))
        (TauCeti.PDE.w1pPartialDerivL i (erratum1BaseDisp j)),
      hpart i j, hpart j i] with x hs ha hp1 hp2
    rw [TauCeti.PDE.sobolevSymmStrainL_apply, hs, Pi.smul_apply, ha, Pi.add_apply, hp1, hp2,
      smul_eq_mul]
    by_cases hij : i = j; · subst hij; simp; ring
    · simp [hij, Ne.symm hij]
  refine Lp.ext ?_
  filter_upwards [symmStrainLp_apply_ae erratum1Omega erratum1BaseDisp,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hstrain i j,
    Lp.coeFn_smul (1 / 2 : ℝ) (toSymMatrixLp erratum1Omega erratum1Increment),
    toSymMatrixLp_apply_ae erratum1Omega erratum1Increment,
    Lp.coeFn_const 2 μ erratum1ShearMatrix] with x hsym hst hsm hto hconst
  have hinc : erratum1Increment x = erratum1ShearMatrix := hconst
  refine Subtype.ext (MatrixSpace.ext fun p ↦ ?_)
  have hlhs : ((symmStrainLp erratum1Omega erratum1BaseDisp x : MatrixSpace 2) p) =
      if p.1 = p.2 then (if p.1 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) else 0 :=
    (hsym p.1 p.2).trans (hst p.1 p.2)
  have h1 : ((1 / 2 : ℝ) • toSymMatrixLp erratum1Omega erratum1Increment) x =
      (1 / 2 : ℝ) • (erratum1ShearMatrix : SymMatrix 2) := by
    rw [hsm, Pi.smul_apply, hto, hinc]
  have hrhs : ((((1 / 2 : ℝ) • toSymMatrixLp erratum1Omega erratum1Increment) x :
      MatrixSpace 2) p) =
      (1 / 2 : ℝ) * ((erratum1ShearMatrix : SymMatrix 2) : MatrixSpace 2) p := by rw [h1]; rfl
  rw [hlhs, hrhs]; simp only [erratum1ShearMatrix, MatrixSpace.ofFun_apply]
  by_cases hp : p.1 = p.2
  · rw [ite_eq_left hp, ite_eq_left hp]
    by_cases hp0 : p.1 = 0; · simp [hp0]
    · simp [hp0]; ring
  · simp [hp]

private lemma w1p_strain_integral_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (w₀ : TauCeti.PDE.SobolevH10Vec Ω) (i j : Fin 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL w₀) i j x = 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let u := TauCeti.PDE.sobolevH10VecInclL w₀
  have hcomp_zero : ∀ a b : Fin 2, ∫ x, TauCeti.PDE.w1pPartialDerivL b (u a) x ∂μ = 0 :=
    fun a b ↦ by
      rw [integral_congr_ae (TauCeti.PDE.w1pPartialDerivL_apply_ae b (u a)),
        TauCeti.PDE.sobolevH10VecInclL_apply w₀ a]
      exact TauCeti.W1p0.setIntegral_inner_gradient_eq_zero hΩ (w₀ a)
        (EuclideanSpace.single b (1 : ℝ))
  let f₁ := TauCeti.PDE.w1pPartialDerivL j (u i)
  let f₂ := TauCeti.PDE.w1pPartialDerivL i (u j)
  rw [congrArg (fun g : Lp ℝ 2 μ ↦ ∫ x, g x ∂μ) (TauCeti.PDE.sobolevSymmStrainL_apply u i j)]
  have hae : ∀ᵐ x ∂μ, ((1 / 2 : ℝ) • (f₁ + f₂)) x = (1 / 2 : ℝ) * (f₁ x + f₂ x) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (f₁ + f₂), Lp.coeFn_add f₁ f₂] with x hs ha
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, smul_eq_mul]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add ((Lp.memLp f₁).integrable one_le_two) ((Lp.memLp f₂).integrable one_le_two),
    hcomp_zero i j, hcomp_zero j i]; ring

private lemma inner_const_strain_dirichlet_eq_zero (M : SymMatrix 2)
    {w : TauCeti.PDE.SobolevH1Vec erratum1Omega}
    (hw : w ∈ TauCeti.PDE.mixedDirichletSubmodule zero_lt_two erratum1_isBoundedLipschitzDomain
      (frontier (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪Lp.const 2 (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))) M,
      symmStrainLp erratum1Omega w⟫_ℝ = 0 := by
  let μ := volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hw' := (Submodule.ext_iff.mp (TauCeti.PDE.mixedDirichletSubmodule_pureDirichlet_eq
    zero_lt_two erratum1_isBoundedLipschitzDomain) w).mp hw
  rcases hw' with ⟨w₀, hw₀⟩
  let u := TauCeti.PDE.sobolevH10VecInclL w₀
  have hu_eq : symmStrainLp erratum1Omega u = symmStrainLp erratum1Omega w :=
    congrArg (symmStrainLp erratum1Omega) hw₀
  refine (congrArg (fun z ↦ ⟪Lp.const 2 μ M, z⟫_ℝ) hu_eq.symm).trans ?_
  rw [L2.inner_def]
  have hae : ∀ᵐ x ∂μ,
      ⟪(Lp.const 2 μ M) x, symmStrainLp erratum1Omega u x⟫_ℝ =
        ((M : MatrixSpace 2) (0, 0) * TauCeti.PDE.sobolevSymmStrainL u 0 0 x +
          (M : MatrixSpace 2) (0, 1) * TauCeti.PDE.sobolevSymmStrainL u 0 1 x) +
        ((M : MatrixSpace 2) (1, 0) * TauCeti.PDE.sobolevSymmStrainL u 1 0 x +
          (M : MatrixSpace 2) (1, 1) * TauCeti.PDE.sobolevSymmStrainL u 1 1 x) := by
    filter_upwards [Lp.coeFn_const 2 μ M, symmStrainLp_apply_ae erratum1Omega u] with x hc hs
    have hc' : (Lp.const 2 μ M) x = M := hc
    let a : Fin 2 → Fin 2 → ℝ := fun i j ↦ (M : MatrixSpace 2) (i, j) *
      ((symmStrainLp erratum1Omega u x : SymMatrix 2) : MatrixSpace 2) (i, j)
    let b : Fin 2 → Fin 2 → ℝ := fun i j ↦ (M : MatrixSpace 2) (i, j) *
      TauCeti.PDE.sobolevSymmStrainL u i j x
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, a i j = ∑ i : Fin 2, ∑ j : Fin 2, b i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [a, b]; rw [hs i j]
    have hb : ∑ i : Fin 2, ∑ j : Fin 2, b i j = (b 0 0 + b 0 1) + (b 1 0 + b 1 1) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    exact (congrArg (⟪·, symmStrainLp erratum1Omega u x⟫_ℝ) hc').trans
      ((SymMatrix.inner_eq M (symmStrainLp erratum1Omega u x)).trans (hsum.trans hb))
  let g : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i j x ↦ (M : MatrixSpace 2) (i, j) * TauCeti.PDE.sobolevSymmStrainL u i j x
  have hint : ∀ i j : Fin 2, Integrable (g i j) μ :=
    fun i j ↦ ((Lp.memLp (TauCeti.PDE.sobolevSymmStrainL u i j)).integrable one_le_two).const_mul _
  have hterm : ∀ i j : Fin 2, ∫ x, g i j x ∂μ = 0 := fun i j ↦ by
    dsimp only [g]; rw [integral_const_mul, w1p_strain_integral_eq_zero isBounded_ball w₀ i j,
      mul_zero]
  refine (integral_congr_ae hae).trans ?_
  calc ∫ x, ((g 0 0 x + g 0 1 x) + (g 1 0 x + g 1 1 x)) ∂μ
      = (∫ x, (g 0 0 x + g 0 1 x) ∂μ) + ∫ x, (g 1 0 x + g 1 1 x) ∂μ :=
        integral_add ((hint 0 0).add (hint 0 1)) ((hint 1 0).add (hint 1 1))
    _ = ((∫ x, g 0 0 x ∂μ) + ∫ x, g 0 1 x ∂μ) + ((∫ x, g 1 0 x ∂μ) + ∫ x, g 1 1 x ∂μ) :=
        congrArg₂ (· + ·) (integral_add (hint 0 0) (hint 0 1)) (integral_add (hint 1 0) (hint 1 1))
    _ = 0 := by rw [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]; ring

/-- Concrete rate-independent elasto-plastic system on `Ω = B₁(0) ⊂ ℝ²` with pure Dirichlet
boundary `Γ = ∂Ω`, isotropic elasticity `ℂ = 2 Id`, unit-ball yield set `K`, zero body force,
linear shear boundary displacement `g(t) = ((2 + √2) * t) • erratum1BaseDisp`, and two-state
admissible increment set `I = {0, q₀}`. -/
def erratum1System : ElastoPlasticSystem 2 where
  hn := zero_lt_two
  Ω := erratum1Omega
  hΩ := erratum1_isBoundedLipschitzDomain
  hconn := erratum1_isConnected
  Γ := frontier (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))
  hΓ_rel := ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  hΓ_pos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    erratum1_isBoundedLipschitzDomain ⟨0, mem_ball_self one_pos⟩
  T := 1
  hT := one_pos
  C := isotropicElasticityTensor 2
  K := unitBallYieldSet 2
  f := fun _ ↦ 0
  f' := fun _ ↦ 0
  hf := hasW11DerivOn_const 1 0
  g := fun t ↦ ((2 + √2) * t) • erratum1BaseDisp
  g' := fun _ ↦ (2 + √2) • erratum1BaseDisp
  hg := HasW11DerivOn.mk intervalIntegrable_const fun t _ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, mul_comm, mul_zero, zero_smul,
      zero_add]
  I := {0, erratum1Increment}
  hI_zero := Set.mem_insert 0 _

private instance : IsFiniteMeasure
    (volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  erratum1System.isFiniteMeasure

private def erratum1IncSys : PlasticitySpace erratum1System.Ω := erratum1Increment

/-- Left-continuous 1-jump path `p(t) = 0` for `t ≤ 1/2` and `p(t) = q₀` for `t > 1/2`. -/
def erratum1Path (t : ℝ) : PlasticitySpace erratum1System.Ω := if t ≤ 1 / 2 then 0 else
  erratum1IncSys
private lemma erratum1System_I_eq : erratum1System.I = {0, erratum1IncSys} := rfl
private lemma erratum1IncSys_ne_zero : erratum1IncSys ≠ 0 := erratum1Increment_ne_zero

private lemma Dcal_erratum1IncSys : Dcal erratum1System erratum1IncSys = √2 * Real.pi := by
  have hK : erratum1System.K = unitBallYieldSet 2 := rfl
  rw [Dcal_eq_integral_norm_of_unitBall erratum1System hK]
  change ∫ x in (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖erratum1Increment x‖ = _
  have hae : ∀ᵐ x ∂volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ‖erratum1Increment x‖ = √2 := by
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))) erratum1ShearMatrix]
      with x hx
    have hc : erratum1Increment x = erratum1ShearMatrix := hx
    rw [hc, norm_erratum1ShearMatrix]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, volume_real_erratum1Omega, mul_comm]

private lemma toSymMatrixLp_erratum1Increment :
    toSymMatrixLp erratum1Omega erratum1Increment =
      Lp.const 2 (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))))
        (erratum1ShearMatrix : SymMatrix 2) := by
  refine Lp.ext ?_
  filter_upwards [toSymMatrixLp_apply_ae erratum1Omega erratum1Increment,
    Lp.coeFn_const 2 (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))))
      erratum1ShearMatrix,
    Lp.coeFn_const 2 (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (erratum1ShearMatrix : SymMatrix 2)] with x h1 h2 h3
  have hc : erratum1Increment x = erratum1ShearMatrix := h2; rw [h1, hc, h3]; rfl

private lemma erratum1_strain_diff_eq (t c : ℝ) :
    symmStrainLp erratum1System.Ω (erratum1System.g t) -
      toSymMatrixLp erratum1System.Ω (c • erratum1IncSys) =
      Lp.const 2 (volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (((1 + √2 / 2) * t - c) • (erratum1ShearMatrix : SymMatrix 2)) := by
  change symmStrainLp erratum1Omega (((2 + √2) * t) • erratum1BaseDisp) -
      toSymMatrixLp erratum1Omega (c • erratum1Increment) =
    Lp.const 2 (volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (((1 + √2 / 2) * t - c) • (erratum1ShearMatrix : SymMatrix 2))
  let μ := volume.restrict (erratum1Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let α : ℝ := (1 + √2 / 2) * t - c
  have h1 : symmStrainLp erratum1Omega (((2 + √2) * t) • erratum1BaseDisp) =
      (((2 + √2) * t * (1 / 2)) • toSymMatrixLp erratum1Omega erratum1Increment) :=
    (symmStrainLp_smul erratum1Omega ((2 + √2) * t) erratum1BaseDisp).trans
      ((congrArg (((2 + √2) * t) • ·) symmStrainLp_erratum1BaseDisp).trans (smul_smul _ _ _))
  have hα : (2 + √2) * t * (1 / 2) - c = α := by dsimp only [α]; ring
  have h3 : symmStrainLp erratum1Omega (((2 + √2) * t) • erratum1BaseDisp) -
      toSymMatrixLp erratum1Omega (c • erratum1Increment) =
      α • Lp.const 2 μ (erratum1ShearMatrix : SymMatrix 2) :=
    (congrArg₂ (· - ·) h1 (toSymMatrixLp_smul erratum1Omega c erratum1Increment)).trans
      ((sub_smul _ _ _).symm.trans (congrArg₂ (· • ·) hα toSymMatrixLp_erratum1Increment))
  refine h3.trans (Lp.ext ?_)
  filter_upwards [Lp.coeFn_smul α (Lp.const 2 μ (erratum1ShearMatrix : SymMatrix 2)),
    Lp.coeFn_const 2 μ (erratum1ShearMatrix : SymMatrix 2),
    Lp.coeFn_const 2 μ (α • (erratum1ShearMatrix : SymMatrix 2))] with x hs hc1 hc2
  have hc1' : (Lp.const 2 μ (erratum1ShearMatrix : SymMatrix 2)) x =
      (erratum1ShearMatrix : SymMatrix 2) := hc1
  have hc2' : (Lp.const 2 μ (α • (erratum1ShearMatrix : SymMatrix 2))) x =
      α • (erratum1ShearMatrix : SymMatrix 2) := hc2
  rw [hs, Pi.smul_apply, hc1', hc2']

private lemma erratum1_C_apply (A : SymMatrix 2) : erratum1System.C A = (2 : ℝ) • A := by
  have hC_eq : erratum1System.C = isotropicElasticityTensor 2 := rfl
  rw [hC_eq, isotropicElasticityTensor_apply]

private lemma erratum1_compLpL_const (α : ℝ) :
    erratum1System.C.compLpL
      (volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (Lp.const 2 (volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (α • (erratum1ShearMatrix : SymMatrix 2))) =
      Lp.const 2 (volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2))))
        ((2 * α) • (erratum1ShearMatrix : SymMatrix 2)) := by
  let μ2 := volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2)))
  refine Lp.ext ?_
  filter_upwards [erratum1System.C.compLpL_apply_ae μ2
      (Lp.const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2))),
    Lp.coeFn_const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2)),
    Lp.coeFn_const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2))] with x hCa hc1 hc2
  have hc1' : (Lp.const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2))) x =
      α • (erratum1ShearMatrix : SymMatrix 2) := hc1
  have hc2' : (Lp.const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2))) x =
      (2 * α) • (erratum1ShearMatrix : SymMatrix 2) := hc2
  rw [hCa, hc1', hc2', ElasticityTensor.coe_toLinearMap, erratum1_C_apply, smul_smul]

private lemma reducedMinimizer_erratum1System (t c : ℝ) :
    reducedMinimizer erratum1System t (c • erratum1IncSys) = erratum1System.g t := by
  symm
  refine eq_reducedMinimizer_of_eulerLagrange erratum1System t (c • erratum1IncSys)
    (by rw [sub_self]; exact Submodule.zero_mem _) fun w hw ↦ ?_
  let μ2 := volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let α : ℝ := (1 + √2 / 2) * t - c
  have hLHS : erratum1System.C.compLpL μ2 (symmStrainLp erratum1System.Ω (erratum1System.g t) -
      toSymMatrixLp erratum1System.Ω (c • erratum1IncSys)) =
      Lp.const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2)) :=
    (congrArg (erratum1System.C.compLpL μ2) (erratum1_strain_diff_eq t c)).trans
      (erratum1_compLpL_const α)
  have hf_eq : erratum1System.f t = 0 := rfl
  have hf0 : ⟪erratum1System.f t, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ = 0 :=
    (congrArg (fun z ↦ ⟪z, TauCeti.PDE.sobolevH1VecValueL w⟫_ℝ) hf_eq).trans
      (inner_zero_left (𝕜 := ℝ) _)
  exact ((congrArg (fun z ↦ ⟪z, symmStrainLp erratum1System.Ω w⟫_ℝ) hLHS).trans
    (inner_const_strain_dirichlet_eq_zero _ hw)).trans hf0.symm

private lemma Jcal_erratum1System (t c : ℝ) :
    Jcal erratum1System t (c • erratum1IncSys) =
      2 * Real.pi * ((1 + √2 / 2) * t - c) ^ 2 := by
  let μ2 := volume.restrict (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let α : ℝ := (1 + √2 / 2) * t - c
  have hJ : Jcal erratum1System t (c • erratum1IncSys) =
      elasticEnergyValue erratum1System t (erratum1System.g t) (c • erratum1IncSys) :=
    (Jcal_def erratum1System t _).trans (congrArg
      (fun u ↦ elasticEnergyValue erratum1System t u (c • erratum1IncSys))
      (reducedMinimizer_erratum1System t c))
  rw [hJ, elasticEnergyValue_def]
  have hf_eq : erratum1System.f t = 0 := rfl
  have hf0 : ⟪erratum1System.f t,
      TauCeti.PDE.sobolevH1VecValueL (erratum1System.g t)⟫_ℝ = 0 :=
    (congrArg (fun z ↦ ⟪z, TauCeti.PDE.sobolevH1VecValueL (erratum1System.g t)⟫_ℝ) hf_eq).trans
      (inner_zero_left (𝕜 := ℝ) _)
  rw [hf0, sub_zero]
  have hdiff := erratum1_strain_diff_eq t c
  have hLHS : erratum1System.C.compLpL μ2 (symmStrainLp erratum1System.Ω (erratum1System.g t) -
      toSymMatrixLp erratum1System.Ω (c • erratum1IncSys)) =
      Lp.const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2)) :=
    (congrArg (erratum1System.C.compLpL μ2) hdiff).trans (erratum1_compLpL_const α)
  have hinner : ⟪erratum1System.C.compLpL μ2 (symmStrainLp erratum1System.Ω (erratum1System.g t) -
        toSymMatrixLp erratum1System.Ω (c • erratum1IncSys)),
      symmStrainLp erratum1System.Ω (erratum1System.g t) -
        toSymMatrixLp erratum1System.Ω (c • erratum1IncSys)⟫_ℝ =
      ⟪Lp.const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2)),
        Lp.const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2))⟫_ℝ :=
    congrArg₂ (fun a b ↦ ⟪a, b⟫_ℝ) hLHS hdiff
  rw [hinner, L2.inner_def]
  have hae : ∀ᵐ x ∂μ2,
      ⟪(Lp.const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2))) x,
        (Lp.const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2))) x⟫_ℝ = 4 * α ^ 2 := by
    filter_upwards [Lp.coeFn_const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2)),
      Lp.coeFn_const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2))] with x hc1 hc2
    have hc1' : (Lp.const 2 μ2 ((2 * α) • (erratum1ShearMatrix : SymMatrix 2))) x =
        (2 * α) • (erratum1ShearMatrix : SymMatrix 2) := hc1
    have hc2' : (Lp.const 2 μ2 (α • (erratum1ShearMatrix : SymMatrix 2))) x =
        α • (erratum1ShearMatrix : SymMatrix 2) := hc2
    rw [hc1', hc2', inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      show ‖(erratum1ShearMatrix : SymMatrix 2)‖ ^ 2 = 2 from norm_sq_erratum1ShearMatrix]
    ring
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ, ← measureReal_def]
  have hvol : volume.real (erratum1System.Ω : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi :=
    volume_real_erratum1Omega
  rw [hvol]; dsimp only [α]; ring

private lemma Jcal_erratum1_zero (t : ℝ) :
    Jcal erratum1System t 0 = 2 * Real.pi * ((1 + √2 / 2) * t) ^ 2 :=
  (congrArg (Jcal erratum1System t) (zero_smul ℝ erratum1IncSys)).symm.trans
    (by simpa using Jcal_erratum1System t 0)

private lemma Jcal_erratum1_one (t : ℝ) :
    Jcal erratum1System t erratum1IncSys = 2 * Real.pi * ((1 + √2 / 2) * t - 1) ^ 2 :=
  (congrArg (Jcal erratum1System t) (one_smul ℝ erratum1IncSys)).symm.trans
    (by simpa using Jcal_erratum1System t 1)

private lemma erratum1Path_of_le {t : ℝ} (ht : t ≤ 1 / 2) : erratum1Path t = 0 := ite_eq_left ht
private lemma erratum1Path_of_not_le {t : ℝ} (ht : ¬ t ≤ 1 / 2) :
    erratum1Path t = erratum1IncSys := ite_eq_right ht

private lemma rightLimit_erratum1Path (t : ℝ) :
    rightLimit erratum1Path t = if t < 1 / 2 then 0 else erratum1IncSys := by
  by_cases ht : t < 1 / 2
  · rw [ite_eq_left ht]; refine rightLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs; exact (erratum1Path_of_le hs.2.le).symm
  · rw [ite_eq_right ht]; refine rightLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    exact (erratum1Path_of_not_le (not_le.mpr ((not_lt.mp ht).trans_lt hs))).symm

private lemma jumpSet_erratum1Path : jumpSet erratum1System.T erratum1Path = {1 / 2} := by
  have hT_eq : erratum1System.T = 1 := rfl
  ext t; rw [mem_jumpSet_iff, hT_eq, rightLimit_erratum1Path, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hne⟩
    by_cases hlt : t < 1 / 2
    · exact absurd ((erratum1Path_of_le hlt.le).trans (ite_eq_left hlt).symm) hne
    · by_cases hle : t ≤ 1 / 2; · linarith [not_lt.mp hlt]
      · exact absurd ((erratum1Path_of_not_le hle).trans (ite_eq_right hlt).symm) hne
  · rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, fun h ↦ erratum1IncSys_ne_zero ?_⟩
    exact ((ite_eq_right (lt_irrefl (1 / 2 : ℝ))).symm.trans h.symm).trans
      (erratum1Path_of_le le_rfl)

private lemma isLeftContPiecewiseConst_erratum1Path :
    IsLeftContPiecewiseConst erratum1System.T erratum1Path := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, ?_, fun a b _ _ _ hdisj s hs ↦ ?_⟩
  · by_cases hle : t ≤ 1 / 2
    · exact continuousWithinAt_const.congr
        (fun s hs ↦ erratum1Path_of_le (hs.2.trans hle)) (erratum1Path_of_le hle)
    · rw [ContinuousWithinAt]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (not_le.mp hle) (lt_add_one t))] with s hs
      exact (erratum1Path_of_not_le hle).trans (erratum1Path_of_not_le (not_le.mpr hs.1)).symm
  · by_cases ht : t < 1 / 2
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs; exact (erratum1Path_of_le hs.2.le).symm
    · refine ⟨erratum1IncSys, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      exact (erratum1Path_of_not_le (not_le.mpr ((not_lt.mp ht).trans_lt hs))).symm
  · rw [jumpSet_erratum1Path]; exact Set.finite_singleton _
  · rw [jumpSet_erratum1Path, Set.disjoint_singleton_right, mem_Ioo] at hdisj
    by_cases ha_lt : a < 1 / 2
    · exact (erratum1Path_of_le
        (hs.2.trans (le_of_not_gt fun hgt ↦ hdisj ⟨ha_lt, hgt⟩))).trans
        ((rightLimit_erratum1Path a).trans (ite_eq_left ha_lt)).symm
    · exact (erratum1Path_of_not_le (not_le.mpr ((not_lt.mp ha_lt).trans_lt hs.1))).trans
        ((rightLimit_erratum1Path a).trans (ite_eq_right ha_lt)).symm

private lemma mem_stepMinimizers_of_forall_mem {n : ℕ} (S : ElastoPlasticSystem n)
    (t : ℝ) {p p' : PlasticitySpace S.Ω} (hp' : p' - p ∈ S.I)
    (hle : ∀ q : PlasticitySpace S.Ω, q - p ∈ S.I →
      Jcal S t p' + Dcal S (p' - p) ≤ Jcal S t q + Dcal S (q - p)) :
    p' ∈ stepMinimizers S t p := by
  rw [mem_stepMinimizers_iff]; intro q
  have hlhs : (Jcal S t p' : EReal) + DcalI S (p' - p) =
      ((Jcal S t p' + Dcal S (p' - p) : ℝ) : EReal) := by rw [DcalI_of_mem S hp', EReal.coe_add]
  rw [hlhs]
  by_cases hq : q - p ∈ S.I
  · exact ereal_step_ineq_of_mem (DcalI_of_mem S hq) (hle q hq)
  · exact ereal_step_ineq_of_not_mem (DcalI_of_not_mem S hq) _

private lemma mem_BcalSeq_one {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ)
    {p p' : PlasticitySpace S.Ω} (hmin : p' ∈ stepMinimizers S t p) (hne : p' ≠ p) :
    p' ∈ BcalSeq S t p 1 := by
  rw [BcalSeq_succ, BcalSeq_zero, Set.mem_iUnion]
  exact ⟨p, Set.mem_iUnion.mpr ⟨rfl, hmin, hne⟩⟩

private lemma erratum1System_mem_I_iff (z : PlasticitySpace erratum1System.Ω) :
    z ∈ erratum1System.I ↔ z = 0 ∨ z = erratum1IncSys := Iff.rfl

private lemma erratum1_ineq_le {t : ℝ} (ht : t ≤ 1 / 2) :
    2 * Real.pi * ((1 + √2 / 2) * t) ^ 2 ≤
      2 * Real.pi * ((1 + √2 / 2) * t - 1) ^ 2 + √2 * Real.pi := by
  have hpos : 0 ≤ 2 * Real.pi * (2 + √2) * (1 / 2 - t) :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (sub_nonneg.mpr ht)
  have h0 : 2 * Real.pi * ((1 + √2 / 2) * t - 1) ^ 2 + √2 * Real.pi -
      2 * Real.pi * ((1 + √2 / 2) * t) ^ 2 = 2 * Real.pi * (2 + √2) * (1 / 2 - t) := by ring
  linarith

private lemma erratum1_ineq_gt {t : ℝ} (ht : t ≤ 1) :
    2 * Real.pi * ((1 + √2 / 2) * t - 1) ^ 2 ≤
      2 * Real.pi * ((1 + √2 / 2) * t - 2) ^ 2 + √2 * Real.pi := by
  have hrt2_lt : √2 < (2 : ℝ) := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have h1 : (2 + √2) * t ≤ 2 + √2 := mul_le_of_le_one_right (by positivity) ht
  have hid : 2 * Real.pi * ((1 + √2 / 2) * t - 2) ^ 2 + √2 * Real.pi -
      2 * Real.pi * ((1 + √2 / 2) * t - 1) ^ 2 =
      2 * Real.pi * (3 + √2 / 2 - (2 + √2) * t) := by ring
  have hnn : 0 ≤ 2 * Real.pi * (3 + √2 / 2 - (2 + √2) * t) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Counterexample separating the half-open `[0, t)` and closed `[0, t]` jump-sum energy
inequalities: `erratum1System` satisfies `SatisfiesIdiscrete` with `γ₀ = √2 π > 0` and vanishing
body forces, and `erratum1Path` has jump set `{1 / 2}`, satisfies incremental stability, the
jump-cascade condition `p(s⁺) ∈ Acal(s, p(s))`, and `ConstrainedEnergeticSolution`, yet violates
`ConstrainedEnergeticSolutionOriginal` at the jump time `t = 1 / 2`. -/
theorem erratum1_counterexample :
    SatisfiesIdiscrete erratum1System (√2 * Real.pi) ∧
      (∀ t ∈ Icc 0 erratum1System.T, erratum1System.f t = 0) ∧
      jumpSet erratum1System.T erratum1Path = {1 / 2} ∧
      (∀ s ∈ jumpSet erratum1System.T erratum1Path,
        rightLimit erratum1Path s ∈ Acal erratum1System s (erratum1Path s)) ∧
      ConstrainedEnergeticSolution erratum1System erratum1Path ∧
      ¬ ConstrainedEnergeticSolutionOriginal erratum1System erratum1Path := by
  have hT_eq : erratum1System.T = 1 := rfl
  have hγ_pos : 0 < √2 * Real.pi := mul_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos
  have hdisc : SatisfiesIdiscrete erratum1System (√2 * Real.pi) := by
    rw [satisfiesIdiscrete_def, hasPositiveMinDissipation_def]
    refine ⟨⟨hγ_pos, fun q hq hne ↦ ?_⟩, ?_⟩
    · rcases (erratum1System_mem_I_iff q).mp hq with hq0 | hq1
      · exact absurd hq0 hne
      · rw [congrArg (Dcal erratum1System) hq1, Dcal_erratum1IncSys]
    · rw [erratum1System_I_eq]; exact ((Set.finite_singleton erratum1IncSys).insert 0).isCompact
  have hf0 : ∀ t ∈ Icc 0 erratum1System.T, erratum1System.f t = 0 := fun _ _ ↦ rfl
  have hJ0 : Jcal erratum1System (1 / 2) 0 =
      Jcal erratum1System (1 / 2) erratum1IncSys + Dcal erratum1System erratum1IncSys := by
    rw [Jcal_erratum1_zero, Jcal_erratum1_one, Dcal_erratum1IncSys]
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [hsq2, Real.pi_pos]
  have hstab : ∀ t ∈ Icc 0 erratum1System.T,
      erratum1Path t ∈ stepMinimizers erratum1System t (erratum1Path t) := by
    intro t ht
    refine mem_stepMinimizers_of_forall_mem erratum1System t
      ((erratum1System_mem_I_iff _).mpr (Or.inl (sub_self _))) fun q hmem ↦ ?_
    rw [(congrArg (Dcal erratum1System) (sub_self _)).trans (Dcal_zero erratum1System), add_zero]
    have hmem2 := (erratum1System_mem_I_iff _).mp hmem
    by_cases hle : t ≤ 1 / 2
    · have hp_eq := erratum1Path_of_le hle
      have hsub_eq : q - erratum1Path t = q := (congrArg (q - ·) hp_eq).trans (sub_zero q)
      rw [congrArg (Jcal erratum1System t) hp_eq]
      rcases hmem2 with h0 | h1
      · rw [congrArg (Jcal erratum1System t) (hsub_eq.symm.trans h0),
          (congrArg (Dcal erratum1System) h0).trans (Dcal_zero erratum1System), add_zero]
      · rw [congrArg (Jcal erratum1System t) (hsub_eq.symm.trans h1), Jcal_erratum1_zero,
          Jcal_erratum1_one, (congrArg (Dcal erratum1System) h1).trans Dcal_erratum1IncSys]
        exact erratum1_ineq_le hle
    · have hp_eq := erratum1Path_of_not_le hle
      have hsub_eq : q - erratum1Path t = q - erratum1IncSys := congrArg (q - ·) hp_eq
      rw [congrArg (Jcal erratum1System t) hp_eq]
      rcases hmem2 with h0 | h1
      · rw [congrArg (Jcal erratum1System t) (sub_eq_zero.mp (hsub_eq.symm.trans h0)),
          (congrArg (Dcal erratum1System) h0).trans (Dcal_zero erratum1System), add_zero]
      · have hq2 : q = (2 : ℝ) • erratum1IncSys :=
          (eq_add_of_sub_eq (hsub_eq.symm.trans h1)).trans (two_smul ℝ erratum1IncSys).symm
        rw [(congrArg (Jcal erratum1System t) hq2).trans (Jcal_erratum1System t 2),
          Jcal_erratum1_one, (congrArg (Dcal erratum1System) h1).trans Dcal_erratum1IncSys]
        exact erratum1_ineq_gt (by have ht2 := ht.2; rwa [hT_eq] at ht2)
  have h1_min_half : erratum1IncSys ∈ stepMinimizers erratum1System (1 / 2) 0 := by
    let z0 : PlasticitySpace erratum1System.Ω := 0
    have hsub_inc : erratum1IncSys - z0 = erratum1IncSys := sub_zero erratum1IncSys
    refine mem_stepMinimizers_of_forall_mem erratum1System (1 / 2)
      ((erratum1System_mem_I_iff _).mpr (Or.inr hsub_inc)) fun q hmem ↦ ?_
    have hsub_q : q - z0 = q := sub_zero q
    have hd1 : Dcal erratum1System (erratum1IncSys - z0) = Dcal erratum1System erratum1IncSys :=
      congrArg (Dcal erratum1System) hsub_inc
    rcases (erratum1System_mem_I_iff _).mp hmem with h0 | h1
    · have hlhs : Jcal erratum1System (1 / 2) erratum1IncSys +
          Dcal erratum1System (erratum1IncSys - z0) = Jcal erratum1System (1 / 2) z0 :=
        (congrArg (Jcal erratum1System (1 / 2) erratum1IncSys + ·) hd1).trans hJ0.symm
      have hrhs : Jcal erratum1System (1 / 2) q + Dcal erratum1System (q - z0) =
          Jcal erratum1System (1 / 2) z0 :=
        (congrArg₂ (· + ·) (congrArg (Jcal erratum1System (1 / 2)) (hsub_q.symm.trans h0))
          ((congrArg (Dcal erratum1System) h0).trans (Dcal_zero erratum1System))).trans (add_zero _)
      exact le_of_eq (hlhs.trans hrhs.symm)
    · exact le_of_eq (congrArg₂ (· + ·)
        (congrArg (Jcal erratum1System (1 / 2)) (hsub_q.symm.trans h1))
        ((congrArg (Dcal erratum1System) h1).trans hd1.symm)).symm
  have hAcal : ∀ s ∈ jumpSet erratum1System.T erratum1Path,
      rightLimit erratum1Path s ∈ Acal erratum1System s (erratum1Path s) := by
    intro s hs
    have hs_eq : s = 1 / 2 := by rwa [jumpSet_erratum1Path, Set.mem_singleton_iff] at hs
    subst hs_eq
    have hr : rightLimit erratum1Path (1 / 2) = erratum1IncSys :=
      (rightLimit_erratum1Path (1 / 2)).trans (ite_eq_right (lt_irrefl _))
    have hp_half : erratum1Path (1 / 2) = 0 := erratum1Path_of_le le_rfl
    have hB1 : erratum1IncSys ∈ BcalSeq erratum1System (1 / 2) 0 1 :=
      mem_BcalSeq_one erratum1System (1 / 2) h1_min_half erratum1IncSys_ne_zero
    have hstab_1 : erratum1IncSys ∈ stepMinimizers erratum1System (1 / 2) erratum1IncSys :=
      (congrArg₂ (fun a b ↦ a ∈ stepMinimizers erratum1System (1 / 2) b) hr hr).mp
        (rightLimit_mem_stepMinimizers erratum1System
          isLeftContPiecewiseConst_erratum1Path hstab hs)
    exact (congrArg₂ (fun a b ↦ a ∈ Acal erratum1System (1 / 2) b) hr.symm hp_half.symm).mp
      (mem_Acal_of_stable_and_mem_BcalSeq erratum1System (1 / 2) 0 hB1 hstab_1)
  refine ⟨hdisc, hf0, jumpSet_erratum1Path, hAcal,
    (constrainedEnergeticSolution_ei_iff_forall_jump_mem_Acal erratum1System hdisc.1 hf0
      isLeftContPiecewiseConst_erratum1Path hstab).mpr hAcal, fun horig ↦ ?_⟩
  have hei_half := horig.energyInequality (1 / 2) ⟨by norm_num, by rw [hT_eq]; norm_num⟩
  have hfin_eq : jumpFinset erratum1System.T erratum1Path = {1 / 2} := by
    rw [← Finset.coe_inj, coe_jumpFinset_of_finite isLeftContPiecewiseConst_erratum1Path.2.2.1,
      jumpSet_erratum1Path, Finset.coe_singleton]
  have hfilt : (jumpFinset erratum1System.T erratum1Path).filter (· ≤ (1 / 2 : ℝ)) = {1 / 2} := by
    rw [hfin_eq, Finset.filter_singleton, ite_eq_left le_rfl]
  have hp0 : erratum1Path 0 = 0 := erratum1Path_of_le (by norm_num)
  have hp_half : erratum1Path (1 / 2) = 0 := erratum1Path_of_le le_rfl
  have hr : rightLimit erratum1Path (1 / 2) = erratum1IncSys :=
    (rightLimit_erratum1Path (1 / 2)).trans (ite_eq_right (lt_irrefl _))
  have hTc_ge : ((√2 * Real.pi : ℝ) : EReal) ≤
      Tc erratum1System (1 / 2) (erratum1Path (1 / 2)) (rightLimit erratum1Path (1 / 2)) := by
    rw [congrArg₂ (Tc erratum1System (1 / 2)) hp_half hr,
      Tc_of_ne erratum1System (1 / 2) erratum1IncSys_ne_zero.symm]
    refine le_sInf ?_
    rintro c ⟨m, seq, hseq, rfl⟩
    have hstep0 := hseq.2.2.2 0 hseq.1
    have hinc_mem := (stepMinimizers_energy_drop erratum1System (1 / 2) hstep0.1).1
    have hd0 : ((√2 * Real.pi : ℝ) : EReal) ≤ DcalI erratum1System (seq 1 - seq 0) := by
      rw [DcalI_of_mem erratum1System hinc_mem, EReal.coe_le_coe_iff]
      exact hdisc.1.2 _ hinc_mem (sub_ne_zero.mpr hstep0.2)
    exact hd0.trans (Finset.single_le_sum
      (f := fun i ↦ DcalI erratum1System (seq (i + 1) - seq i))
      (fun i _ ↦ DcalI_nonneg erratum1System _) (Finset.mem_range.mpr hseq.1))
  have hint_eq : ∫ s in (0 : ℝ)..(1 / 2), energyTimeDeriv erratum1System s (erratum1Path s) =
      Jcal erratum1System (1 / 2) 0 - Jcal erratum1System 0 0 :=
    (intervalIntegral_energyTimeDeriv_const_of_disjoint erratum1System (by norm_num)
      (fun s hs ↦ erratum1Path_of_le hs.2.le)).trans (Jcal_sub_eq_integral erratum1System 0
        ⟨le_rfl, by rw [hT_eq]; norm_num⟩ ⟨by norm_num, by rw [hT_eq]; norm_num⟩).symm
  let fTc : ℝ → EReal := fun s ↦ Tc erratum1System s (erratum1Path s) (rightLimit erratum1Path s)
  have hlhs_eq : ((Jcal erratum1System (1 / 2) 0 : ℝ) : EReal) + fTc (1 / 2) =
      ((Jcal erratum1System (1 / 2) (erratum1Path (1 / 2)) : ℝ) : EReal) +
        ∑ s ∈ (jumpFinset erratum1System.T erratum1Path).filter (· ≤ (1 / 2 : ℝ)), fTc s :=
    congrArg₂ (· + ·)
      (congrArg (fun x : ℝ ↦ (x : EReal)) (congrArg (Jcal erratum1System (1 / 2)) hp_half.symm))
      ((congrArg (fun F : Finset ℝ ↦ ∑ s ∈ F, fTc s) hfilt).trans
        (Finset.sum_singleton fTc (1 / 2))).symm
  have hrhs_eq : ((Jcal erratum1System 0 (erratum1Path 0) +
        ∫ s in (0 : ℝ)..(1 / 2), energyTimeDeriv erratum1System s (erratum1Path s) : ℝ) : EReal) =
      ((Jcal erratum1System 0 0 +
        (Jcal erratum1System (1 / 2) 0 - Jcal erratum1System 0 0) : ℝ) : EReal) :=
    congrArg (fun x : ℝ ↦ (x : EReal))
      (congrArg₂ (· + ·) (congrArg (Jcal erratum1System 0) hp0) hint_eq)
  have hbad : ((Jcal erratum1System (1 / 2) 0 + √2 * Real.pi : ℝ) : EReal) ≤
      ((Jcal erratum1System 0 0 +
        (Jcal erratum1System (1 / 2) 0 - Jcal erratum1System 0 0) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact (add_le_add_right hTc_ge _).trans (hlhs_eq.le.trans (hei_half.trans hrhs_eq.le))
  rw [EReal.coe_le_coe_iff] at hbad; linarith [hγ_pos]

end Erratum1

end Papers.arxiv_2609_37584.ElastoPlasticity
