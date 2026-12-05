module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Phase-Boundary Cones, Self-Similar Ansatzes, and Stefan Jump Systems

Formalizes the phase-boundary cones (`stefanCone`, `nonnegStefanCone`, `decreasingCone`,
`robinCone`), the piecewise self-similar temperature profiles for Dirichlet, Neumann, and Robin
boundary conditions, their continuity, asymptotic behavior, one-sided derivatives, and the
algebraic Stefan jump equations (`\eqref{4}`, `\eqref{sysi}`–`\eqref{sysn}`, Section 3.2).

## Main declarations

- `Papers.arxiv_2608_10732.stefanCone`, `Papers.arxiv_2608_10732.nonnegStefanCone`,
  `Papers.arxiv_2608_10732.decreasingCone`, `Papers.arxiv_2608_10732.robinCone`: convex
  phase-boundary cones in `Fin n → ℝ`.
- `Papers.arxiv_2608_10732.upperF`, `Papers.arxiv_2608_10732.lowerF`,
  `Papers.arxiv_2608_10732.phaseIndex`, `Papers.arxiv_2608_10732.dirichletPhaseFormula`,
  `Papers.arxiv_2608_10732.selfSimilarTemp`,
  `Papers.arxiv_2608_10732.selfSimilarNeumannTemp`,
  `Papers.arxiv_2608_10732.selfSimilarRobinNegTemp`: self-similar temperature profiles.
- `Papers.arxiv_2608_10732.dirichletJumpEqs`, `Papers.arxiv_2608_10732.neumannJumpEqs`,
  `Papers.arxiv_2608_10732.robinNegJumpEqs`: algebraic Stefan jump systems and reductions.
- `Papers.arxiv_2608_10732.IsSelfSimilarDirichletSol`,
  `Papers.arxiv_2608_10732.IsSelfSimilarNeumannSol`,
  `Papers.arxiv_2608_10732.IsSelfSimilarRobinSol`,
  `Papers.arxiv_2608_10732.IsSelfSimilarRobinNegSol`: self-similar PDE/ODE+Stefan+BC solution
  predicates and equivalence with the algebraic jump systems.

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1, Eqs. `\eqref{1}`–`\eqref{4}`: cones, `selfSimilarTemp`,
  `dirichletJumpEqs`, `IsSelfSimilarDirichletSol`.
- Section 2, Eqs. `\eqref{t0}`, `\eqref{tki}`, `\eqref{tkn}`, `\eqref{sysi}`, `\eqref{sysn}`:
  `nonnegStefanCone`, `selfSimilarNeumannTemp`, `neumannJumpEqs`, `IsSelfSimilarNeumannSol`.
- Section 3, Eqs. `\eqref{Robs}`, `\eqref{Robn}`, `\eqref{stri}`, `\eqref{strn}`:
  `robinCone`, `selfSimilarRobinNegTemp`, `robinNegJumpEqs`, `IsSelfSimilarRobinSol`,
  `IsSelfSimilarRobinNegSol`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Phase-boundary cones -/

/-- Open convex cone `Ω_n = {ξ ∈ ℝ^n | ξ_1 > ⋯ > ξ_n > 0}` (0-indexed via `Fin n`). -/
def stefanCone (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ | StrictAnti ξ ∧ ∀ i, 0 < ξ i}

/-- Nonnegative convex cone `\bar Ω_n = {ξ ∈ ℝ^n | ξ_1 > ⋯ > ξ_n ≥ 0}`. -/
def nonnegStefanCone (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ | StrictAnti ξ ∧ ∀ i, 0 ≤ ξ i}

/-- Open convex cone `{ξ ∈ ℝ^n | ξ_1 > ⋯ > ξ_n}` of strictly decreasing vectors. -/
def decreasingCone (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ | StrictAnti ξ}

/-- Shifted open convex cone `Ω = {ξ ∈ ℝ^n | ξ_1 > ⋯ > ξ_n > ξ_n^*}` for Section 3.2. -/
def robinCone (n : ℕ) (ξStar : ℝ) : Set (Fin n → ℝ) :=
  {ξ | StrictAnti ξ ∧ ∀ i, ξStar < ξ i}

theorem mem_stefanCone_iff {n : ℕ} {ξ : Fin n → ℝ} :
    ξ ∈ stefanCone n ↔ StrictAnti ξ ∧ ∀ i, 0 < ξ i := Iff.rfl

theorem mem_nonnegStefanCone_iff {n : ℕ} {ξ : Fin n → ℝ} :
    ξ ∈ nonnegStefanCone n ↔ StrictAnti ξ ∧ ∀ i, 0 ≤ ξ i := Iff.rfl

theorem mem_decreasingCone_iff {n : ℕ} {ξ : Fin n → ℝ} :
    ξ ∈ decreasingCone n ↔ StrictAnti ξ := Iff.rfl

theorem mem_robinCone_iff {n : ℕ} {ξStar : ℝ} {ξ : Fin n → ℝ} :
    ξ ∈ robinCone n ξStar ↔ StrictAnti ξ ∧ ∀ i, ξStar < ξ i := Iff.rfl

theorem stefanCone_subset_nonnegStefanCone (n : ℕ) :
    stefanCone n ⊆ nonnegStefanCone n :=
  fun _ h ↦ ⟨h.1, fun i ↦ (h.2 i).le⟩

theorem nonnegStefanCone_subset_decreasingCone (n : ℕ) :
    nonnegStefanCone n ⊆ decreasingCone n :=
  fun _ h ↦ h.1

theorem robinCone_subset_stefanCone {n : ℕ} {ξStar : ℝ} (hξ : 0 ≤ ξStar) :
    robinCone n ξStar ⊆ stefanCone n :=
  fun _ h ↦ ⟨h.1, fun i ↦ hξ.trans_lt (h.2 i)⟩

/-- `robinCone n ξStar` is open in `Fin n → ℝ`. -/
theorem isOpen_robinCone (n : ℕ) (ξStar : ℝ) : IsOpen (robinCone n ξStar) := by
  have hset : robinCone n ξStar =
      (⋂ p : {p : Fin n × Fin n // p.1 < p.2},
        {ξ : Fin n → ℝ | ξ p.1.2 < ξ p.1.1}) ∩
      (⋂ i : Fin n, {ξ : Fin n → ℝ | ξStar < ξ i}) := by
    ext ξ
    simp only [mem_robinCone_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ _ hab ↦ h1 hab, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ _ hab ↦ h1 _ _ hab, h2⟩⟩
  rw [hset]
  refine IsOpen.inter (isOpen_iInter_of_finite fun p ↦ ?_) (isOpen_iInter_of_finite fun i ↦ ?_)
  · exact isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1)
  · exact isOpen_lt continuous_const (continuous_apply i)

/-- `stefanCone n` is open in `Fin n → ℝ`. -/
theorem isOpen_stefanCone (n : ℕ) : IsOpen (stefanCone n) := by
  simpa [stefanCone, robinCone] using isOpen_robinCone n 0

/-- `decreasingCone n` is open in `Fin n → ℝ`. -/
theorem isOpen_decreasingCone (n : ℕ) : IsOpen (decreasingCone n) := by
  have hset : decreasingCone n =
      ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {ξ : Fin n → ℝ | ξ p.1.2 < ξ p.1.1} := by
    ext ξ; simp [decreasingCone, StrictAnti]
  rw [hset]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1)

/-- `robinCone n ξStar` is convex. -/
theorem convex_robinCone (n : ℕ) (ξStar : ℝ) : Convex ℝ (robinCone n ξStar) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using ⟨hy1, hy2⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using ⟨hx1, hx2⟩
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_lt_add (mul_lt_mul_of_pos_left (hx1 hij) ha_pos)
      (mul_lt_mul_of_pos_left (hy1 hij) hb_pos)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ξStar = a * ξStar + b * ξStar := by rw [← add_mul, hab, one_mul]
      _ < a * x i + b * y i :=
        add_lt_add (mul_lt_mul_of_pos_left (hx2 i) ha_pos)
          (mul_lt_mul_of_pos_left (hy2 i) hb_pos)

/-- `stefanCone n` is convex. -/
theorem convex_stefanCone (n : ℕ) : Convex ℝ (stefanCone n) := by
  simpa [stefanCone, robinCone] using convex_robinCone n 0

/-- `nonnegStefanCone n` is convex. -/
theorem convex_nonnegStefanCone (n : ℕ) : Convex ℝ (nonnegStefanCone n) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using ⟨hy1, hy2⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using ⟨hx1, hx2⟩
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_lt_add (mul_lt_mul_of_pos_left (hx1 hij) ha_pos)
      (mul_lt_mul_of_pos_left (hy1 hij) hb_pos)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx2 i)) (mul_nonneg hb (hy2 i))

/-- `decreasingCone n` is convex. -/
theorem convex_decreasingCone (n : ℕ) : Convex ℝ (decreasingCone n) := by
  rintro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using hx
  intro i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left (hx hij) ha_pos)
    (mul_lt_mul_of_pos_left (hy hij) hb_pos)

/-- `robinCone n ξStar` is nonempty for all `n` and `ξStar`. -/
theorem robinCone_nonempty (n : ℕ) (ξStar : ℝ) : (robinCone n ξStar).Nonempty := by
  refine ⟨fun i : Fin n ↦ ξStar + (n - i.val : ℝ), fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [add_lt_add_iff_left, sub_lt_sub_iff_left, Nat.cast_lt]
    exact hij
  · have : (0 : ℝ) < n - i.val := by rw [sub_pos, Nat.cast_lt]; exact i.isLt
    linarith

/-- `stefanCone n` is nonempty for all `n`. -/
theorem stefanCone_nonempty (n : ℕ) : (stefanCone n).Nonempty := by
  simpa [stefanCone, robinCone] using robinCone_nonempty n 0

/-! ### Self-similar ansatzes -/

/-- Upper `F` endpoint of phase `i : Fin n`: `1` at `i = 0` (`ξ_0 = +∞`) and
`stefanF (ξ ⟨i - 1, _⟩ / p.a i)` for `1 ≤ i`. -/
def upperF (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : (i : ℕ) = 0 then 1 else stefanF (ξ ⟨i.val - 1, by omega⟩ / p.a i.val)

/-- Lower `F` endpoint of phase `i : Fin n`: `stefanF (ξ i / p.a i)`. -/
def lowerF (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (i : Fin n) : ℝ :=
  stefanF (ξ i / p.a i.val)

@[simp]
theorem upperF_zero (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (h0 : 0 < n) :
    upperF p ξ ⟨0, h0⟩ = 1 := by simp [upperF]

@[simp]
theorem upperF_succ (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) {m : ℕ} (hm : m + 1 < n) :
    upperF p ξ ⟨m + 1, hm⟩ = stefanF (ξ ⟨m, Nat.lt_of_succ_lt hm⟩ / p.a (m + 1)) := by
  simp [upperF]

@[simp]
theorem lowerF_eq (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (i : Fin n) :
    lowerF p ξ i = stefanF (ξ i / p.a i.val) := rfl

/-- On `decreasingCone n`, `0 < upperF p ξ i - lowerF p ξ i` for every phase `i : Fin n`. -/
theorem upperF_sub_lowerF_pos (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ decreasingCone n) (i : Fin n) :
    0 < upperF p ξ i - lowerF p ξ i := by
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
    rw [upperF_zero, lowerF_eq, sub_pos]
    exact stefanF_lt_one _
  | succ m =>
    rw [upperF_succ, lowerF_eq, sub_pos]
    refine strictMono_stefanF (div_lt_div_of_pos_right ?_ (p.a_pos (m + 1)))
    exact hξ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))

/-- Phase index `i ∈ {0, ..., n}` of `x : ℝ` relative to `ξ : Fin n → ℝ`: the number of
transitions `j` with `x < ξ j`. -/
def phaseIndex (n : ℕ) (ξ : Fin n → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x < ξ j).card

/-- Definitional unfolding of `phaseIndex`. -/
theorem phaseIndex_def (n : ℕ) (ξ : Fin n → ℝ) (x : ℝ) :
    phaseIndex n ξ x = (Finset.univ.filter fun j : Fin n ↦ x < ξ j).card := rfl

theorem phaseIndex_le (n : ℕ) (ξ : Fin n → ℝ) (x : ℝ) : phaseIndex n ξ x ≤ n := by
  simpa [phaseIndex] using Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ x < ξ j)

theorem phaseIndex_antitone {n : ℕ} (ξ : Fin n → ℝ) : Antitone (phaseIndex n ξ) := by
  intro x y hxy
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt hxy hj

theorem phaseIndex_eq_zero_of_le {n : ℕ} {ξ : Fin n → ℝ} (hξ : StrictAnti ξ) {x : ℝ}
    (hx : ∀ h0 : 0 < n, ξ ⟨0, h0⟩ ≤ x) : phaseIndex n ξ x = 0 := by
  rw [phaseIndex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hj0 : ξ j ≤ ξ ⟨0, h0⟩ := hξ.antitone (Nat.zero_le j.val)
  linarith [hx h0]

theorem phaseIndex_eq_of_mem {n : ℕ} {ξ : Fin n → ℝ} (hξ : StrictAnti ξ) {i : ℕ}
    (hi : i + 1 < n) {x : ℝ} (hlo : ξ ⟨i + 1, hi⟩ ≤ x)
    (hhi : x < ξ ⟨i, Nat.lt_of_succ_lt hi⟩) : phaseIndex n ξ x = i + 1 := by
  have hsub : (Finset.univ.filter fun j : Fin n ↦ x < ξ j) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i + 1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxj
      by_contra hge
      have hj_le : ξ j ≤ ξ ⟨i + 1, hi⟩ := hξ.antitone (Fin.mk_le_mk.mpr (not_lt.mp hge))
      linarith
    · intro hj
      have hj_ge : ξ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ ξ j :=
        hξ.antitone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj))
      linarith
  rw [phaseIndex, hsub]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < i + 1).card =
      (Finset.range (i + 1)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · simpa using (Finset.mem_filter.mp hj).2
    · have hm' : m < i + 1 := Finset.mem_range.mp hm
      exact ⟨⟨m, hm'.trans hi⟩, by simpa using hm', rfl⟩
  rw [hbij, Finset.card_range]

theorem phaseIndex_eq_n_of_lt {n : ℕ} {ξ : Fin n → ℝ} {x : ℝ}
    (hx : ∀ j : Fin n, x < ξ j) : phaseIndex n ξ x = n := by
  rw [phaseIndex, Finset.filter_true_of_mem (fun j _ ↦ hx j), Finset.card_univ, Fintype.card_fin]

/-- Formula on phase `i` (`0 ≤ i ≤ n`) of the self-similar Dirichlet ansatz `\eqref{3}`. -/
def dirichletPhaseFormula (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (uD : ℝ) (i : ℕ)
    (x : ℝ) : ℝ :=
  if hi : i < n then
    let i' : Fin n := ⟨i, hi⟩
    p.u i + (p.u (i + 1) - p.u i) / (lowerF p ξ i' - upperF p ξ i') *
      (stefanF (x / p.a i) - upperF p ξ i')
  else
    match n with
    | 0 => p.u 0 + (uD - p.u 0) * (1 - stefanF (x / p.a 0))
    | m + 1 =>
      p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
        (stefanF (x / p.a (m + 1)) - stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))

/-- Unfolding of `dirichletPhaseFormula` on phase `i < n`. -/
theorem dirichletPhaseFormula_lt (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (uD : ℝ)
    {i : ℕ} (hi : i < n) (x : ℝ) :
    dirichletPhaseFormula p n ξ uD i x =
      p.u i + (p.u (i + 1) - p.u i) / (lowerF p ξ ⟨i, hi⟩ - upperF p ξ ⟨i, hi⟩) *
        (stefanF (x / p.a i) - upperF p ξ ⟨i, hi⟩) :=
  dite_eq_left hi

/-- Unfolding of `dirichletPhaseFormula` for `n = 0`. -/
theorem dirichletPhaseFormula_zero (p : StefanParams) (ξ : Fin 0 → ℝ) (uD : ℝ) (i : ℕ)
    (x : ℝ) :
    dirichletPhaseFormula p 0 ξ uD i x =
      p.u 0 + (uD - p.u 0) * (1 - stefanF (x / p.a 0)) :=
  dite_eq_right (Nat.not_lt_zero i)

/-- Unfolding of `dirichletPhaseFormula` on the innermost phase `n = m + 1` (`¬ i < m + 1`). -/
theorem dirichletPhaseFormula_succ (p : StefanParams) {m : ℕ} (ξ : Fin (m + 1) → ℝ)
    (uD : ℝ) {i : ℕ} (hi : ¬i < m + 1) (x : ℝ) :
    dirichletPhaseFormula p (m + 1) ξ uD i x =
      p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
        (stefanF (x / p.a (m + 1)) - stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) :=
  dite_eq_right hi

/-- Self-similar Dirichlet profile `u(ξ)` defined by `EPanov1.tex` `\eqref{3}` (including `n = 0`
and all `n ≥ 1`). -/
def selfSimilarTemp (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (uD : ℝ) (x : ℝ) : ℝ :=
  dirichletPhaseFormula p n ξ uD (phaseIndex n ξ x) x

/-- Definitional unfolding of `selfSimilarTemp`. -/
theorem selfSimilarTemp_def (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (uD x : ℝ) :
    selfSimilarTemp p n ξ uD x = dirichletPhaseFormula p n ξ uD (phaseIndex n ξ x) x := rfl

/-- Self-similar Neumann profile `u(ξ)` defined by `EPanov1.tex` `\eqref{t0}`, `\eqref{tki}`,
`\eqref{tkn}` for Neumann boundary data `bN < 0`. -/
def selfSimilarNeumannTemp (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (bN : ℝ) (x : ℝ) : ℝ :=
  let uD := match n with
    | 0 => p.u 0 - p.a 0 * bN * Real.sqrt Real.pi / p.k 0
    | m + 1 => p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))
  selfSimilarTemp p n ξ uD x

/-- Self-similar negative-Robin profile `u(ξ)` defined by `EPanov1.tex` `\eqref{stri}`,
`\eqref{strn}` with `β > 0` and target temperature `uR > p.u n`. -/
def selfSimilarRobinNegTemp (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (β uR : ℝ)
    (x : ℝ) : ℝ :=
  let Fn := p.k n / (p.a n * β * Real.sqrt Real.pi)
  let uD := match n with
    | 0 => p.u 0 + (uR - p.u 0) / (1 - Fn)
    | m + 1 => p.u (m + 1) + (uR - p.u (m + 1)) /
        (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) - Fn) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))
  selfSimilarTemp p n ξ uD x

/-- Unfolding of `selfSimilarTemp` on phase `0` (`ξ_1 ≤ x` or `n = 0`). -/
theorem selfSimilarTemp_phase0 (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ} (hξ : StrictAnti ξ)
    (uD x : ℝ) (hx : ∀ h0 : 0 < n, ξ ⟨0, h0⟩ ≤ x) :
    selfSimilarTemp p n ξ uD x = dirichletPhaseFormula p n ξ uD 0 x := by
  rw [selfSimilarTemp, phaseIndex_eq_zero_of_le hξ hx]

/-- Evaluation of `selfSimilarTemp` on interior phase `i` (`i < n`). -/
theorem selfSimilarTemp_eq_phase (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ} (hξ : StrictAnti ξ)
    (uD : ℝ) {i : ℕ} (hi : i < n) {x : ℝ}
    (hlo : ξ ⟨i, hi⟩ ≤ x) (hhi : ∀ h0 : 0 < i, x < ξ ⟨i - 1, by omega⟩) :
    selfSimilarTemp p n ξ uD x = dirichletPhaseFormula p n ξ uD i x := by
  cases i with
  | zero => exact selfSimilarTemp_phase0 p hξ uD x fun _ ↦ hlo
  | succ m => rw [selfSimilarTemp, phaseIndex_eq_of_mem hξ hi hlo (hhi (Nat.succ_pos m))]

/-- Evaluation of `selfSimilarTemp` on the innermost phase `n` (`x < ξ_{n-1}` when `n ≥ 1`). -/
theorem selfSimilarTemp_phaseN (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ} (hξ : StrictAnti ξ)
    (uD x : ℝ) (hx : ∀ h0 : 0 < n, x < ξ ⟨n - 1, Nat.sub_lt h0 Nat.one_pos⟩) :
    selfSimilarTemp p n ξ uD x = dirichletPhaseFormula p n ξ uD n x := by
  rw [selfSimilarTemp, phaseIndex_eq_n_of_lt fun j ↦ ?_]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hle : ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ ξ j :=
    hξ.antitone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt))
  exact (hx hn).trans_le hle

/-- Evaluation of `selfSimilarTemp` at `x = 0` when `ξ ∈ stefanCone n`. -/
@[simp]
theorem selfSimilarTemp_zero (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ stefanCone n) (uD : ℝ) :
    selfSimilarTemp p n ξ uD 0 = uD := by
  rw [selfSimilarTemp_phaseN p hξ.1 uD 0 fun h0 ↦ hξ.2 _]
  rw [dirichletPhaseFormula, dite_eq_right (lt_irrefl n)]
  cases n with
  | zero => simp
  | succ m =>
    have hpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
    simp only [zero_div, stefanF_zero, zero_sub]
    field_simp [hpos.ne']
    ring

/-- Evaluation of `selfSimilarTemp` at each transition point `ξ j` (`j : Fin n`). -/
@[simp]
theorem selfSimilarTemp_at_transition (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ decreasingCone n) (uD : ℝ) (j : Fin n) :
    selfSimilarTemp p n ξ uD (ξ j) = p.u (j.val + 1) := by
  rw [selfSimilarTemp_eq_phase p hξ uD j.isLt le_rfl fun h0 ↦
    hξ (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 Nat.one_pos))]
  rw [dirichletPhaseFormula, dite_eq_left j.isLt]
  have hdiff : lowerF p ξ j - upperF p ξ j ≠ 0 := by
    linarith [upperF_sub_lowerF_pos p hξ j]
  change p.u j.val + (p.u (j.val + 1) - p.u j.val) / (lowerF p ξ j - upperF p ξ j) *
      (lowerF p ξ j - upperF p ξ j) = p.u (j.val + 1)
  rw [div_mul_cancel₀ _ hdiff]
  ring

/-- `selfSimilarTemp` tends to `p.u 0` as `x → +∞`. -/
theorem tendsto_selfSimilarTemp_atTop (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ decreasingCone n) (uD : ℝ) :
    Tendsto (selfSimilarTemp p n ξ uD) atTop (𝓝 (p.u 0)) := by
  cases n with
  | zero =>
    have heq : selfSimilarTemp p 0 ξ uD = fun x ↦
        p.u 0 + (uD - p.u 0) * (1 - stefanF (x / p.a 0)) := by
      ext x
      rw [selfSimilarTemp, phaseIndex_eq_n_of_lt (fun j ↦ j.elim0), dirichletPhaseFormula_zero]
    rw [heq]
    have hlim : Tendsto (fun x : ℝ ↦ stefanF (x / p.a 0)) atTop (𝓝 1) :=
      tendsto_stefanF_atTop.comp (tendsto_id.atTop_div_const (p.a_pos 0))
    have hlim2 : Tendsto (fun x : ℝ ↦ p.u 0 + (uD - p.u 0) * (1 - stefanF (x / p.a 0)))
        atTop (𝓝 (p.u 0 + (uD - p.u 0) * (1 - 1))) :=
      (tendsto_const_nhds (x := p.u 0)).add
        ((tendsto_const_nhds (x := uD - p.u 0)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim))
    simpa using hlim2
  | succ m =>
    have hev : ∀ᶠ x in atTop,
        selfSimilarTemp p (m + 1) ξ uD x = dirichletPhaseFormula p (m + 1) ξ uD 0 x := by
      filter_upwards [eventually_ge_atTop (ξ ⟨0, Nat.succ_pos m⟩)] with x hx
      exact selfSimilarTemp_phase0 p hξ uD x fun _ ↦ hx
    rw [tendsto_congr' hev]
    have hlim : Tendsto (fun x : ℝ ↦ stefanF (x / p.a 0)) atTop (𝓝 1) :=
      tendsto_stefanF_atTop.comp (tendsto_id.atTop_div_const (p.a_pos 0))
    have hform : dirichletPhaseFormula p (m + 1) ξ uD 0 = fun x ↦
        p.u 0 + (p.u 1 - p.u 0) / (lowerF p ξ ⟨0, Nat.succ_pos m⟩ - 1) *
          (stefanF (x / p.a 0) - 1) := by
      ext x
      rw [dirichletPhaseFormula_lt p ξ uD (Nat.succ_pos m), upperF_zero p ξ (Nat.succ_pos m)]
    rw [hform]
    have hlim2 : Tendsto (fun x ↦
        p.u 0 + (p.u 1 - p.u 0) / (lowerF p ξ ⟨0, Nat.succ_pos m⟩ - 1) *
          (stefanF (x / p.a 0) - 1))
        atTop (𝓝 (p.u 0 + (p.u 1 - p.u 0) / (lowerF p ξ ⟨0, Nat.succ_pos m⟩ - 1) * (1 - 1))) :=
      (tendsto_const_nhds (x := p.u 0)).add
        ((tendsto_const_nhds (x := (p.u 1 - p.u 0) / (lowerF p ξ ⟨0, Nat.succ_pos m⟩ - 1))).mul
          (hlim.sub (tendsto_const_nhds (x := (1 : ℝ)))))
    simpa using hlim2

/-- `selfSimilarTemp` is continuous on `ℝ` whenever `ξ ∈ decreasingCone n`. -/
theorem continuous_selfSimilarTemp (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ decreasingCone n) (uD : ℝ) :
    Continuous (selfSimilarTemp p n ξ uD) := by
  have hphase_cont : ∀ i : ℕ, Continuous (dirichletPhaseFormula p n ξ uD i) := by
    intro i
    by_cases hi : i < n
    · have : dirichletPhaseFormula p n ξ uD i = fun x ↦
          p.u i + (p.u (i + 1) - p.u i) / (lowerF p ξ ⟨i, hi⟩ - upperF p ξ ⟨i, hi⟩) *
            (stefanF (x / p.a i) - upperF p ξ ⟨i, hi⟩) :=
        funext (dirichletPhaseFormula_lt p ξ uD hi)
      rw [this]; fun_prop
    · cases n with
      | zero =>
        have : dirichletPhaseFormula p 0 ξ uD i = fun x ↦
            p.u 0 + (uD - p.u 0) * (1 - stefanF (x / p.a 0)) :=
          funext (dirichletPhaseFormula_zero p ξ uD i)
        rw [this]; fun_prop
      | succ m =>
        have : dirichletPhaseFormula p (m + 1) ξ uD i = fun x ↦
            p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
              (stefanF (x / p.a (m + 1)) - stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) :=
          funext (dirichletPhaseFormula_succ p ξ uD hi)
        rw [this]; fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx_mem : ∃ j : Fin n, ξ j = x
  · obtain ⟨j, rfl⟩ := hx_mem
    have hval : selfSimilarTemp p n ξ uD (ξ j) = p.u (j.val + 1) :=
      selfSimilarTemp_at_transition p hξ uD j
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hcontR : Tendsto (dirichletPhaseFormula p n ξ uD j.val) (𝓝 (ξ j))
        (𝓝 (dirichletPhaseFormula p n ξ uD j.val (ξ j))) :=
      (hphase_cont j.val).continuousAt
    have hvalR : dirichletPhaseFormula p n ξ uD j.val (ξ j) = p.u (j.val + 1) := by
      rw [← selfSimilarTemp_eq_phase p hξ uD j.isLt le_rfl fun h0 ↦
        hξ (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 Nat.one_pos)), hval]
    have hcontL : Tendsto (dirichletPhaseFormula p n ξ uD (j.val + 1)) (𝓝 (ξ j))
        (𝓝 (dirichletPhaseFormula p n ξ uD (j.val + 1) (ξ j))) :=
      (hphase_cont (j.val + 1)).continuousAt
    have hvalL : dirichletPhaseFormula p n ξ uD (j.val + 1) (ξ j) = p.u (j.val + 1) := by
      by_cases hj1 : j.val + 1 < n
      · rw [dirichletPhaseFormula_lt p ξ uD hj1, upperF_succ, lowerF_eq, sub_self, mul_zero,
          add_zero]
      · have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
        rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, rfl⟩
        have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.le_of_succ_le_succ (Nat.le_of_not_lt hj1)) j.isLt)
        subst hjm
        rw [dirichletPhaseFormula_succ p ξ uD hj1, sub_self, mul_zero, sub_zero]
    rw [hvalR] at hcontR
    rw [hvalL] at hcontL
    have evR := (Metric.tendsto_nhds.mp hcontR) ε hε
    have evL := (Metric.tendsto_nhds.mp hcontL) ε hε
    have evHi : ∀ᶠ y in 𝓝 (ξ j), ∀ h0 : 0 < j.val, y < ξ ⟨j.val - 1, by omega⟩ := by
      by_cases h0 : 0 < j.val
      · let prev : Fin n := ⟨j.val - 1, by omega⟩
        have hlt : prev < j := Fin.mk_lt_mk.mpr (Nat.sub_lt h0 Nat.one_pos)
        filter_upwards [eventually_lt_nhds (hξ hlt)] with y hy _
        exact hy
      · exact Eventually.of_forall fun _ h ↦ (h0 h).elim
    have evLo : ∀ᶠ y in 𝓝 (ξ j), ∀ hj1 : j.val + 1 < n, ξ ⟨j.val + 1, hj1⟩ ≤ y := by
      by_cases hj1 : j.val + 1 < n
      · let nxt : Fin n := ⟨j.val + 1, hj1⟩
        have hlt : j < nxt := Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val)
        filter_upwards [eventually_gt_nhds (hξ hlt)] with y hy _
        exact hy.le
      · exact Eventually.of_forall fun _ h ↦ (hj1 h).elim
    filter_upwards [evR, evL, evHi, evLo] with y hyR hyL hyHi hyLo
    by_cases hy : ξ j ≤ y
    · rw [selfSimilarTemp_eq_phase p hξ uD j.isLt hy hyHi]; exact hyR
    · push Not at hy
      by_cases hj1 : j.val + 1 < n
      · rw [selfSimilarTemp_eq_phase p hξ uD hj1 (hyLo hj1) fun _ ↦ hy]; exact hyL
      · have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
        rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, rfl⟩
        have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.le_of_succ_le_succ (Nat.le_of_not_lt hj1)) j.isLt)
        subst hjm
        rw [selfSimilarTemp_phaseN p hξ uD y fun _ ↦ hy]; exact hyL
  · push Not at hx_mem
    have hev : ∀ᶠ y in 𝓝 x, selfSimilarTemp p n ξ uD y =
        dirichletPhaseFormula p n ξ uD (phaseIndex n ξ x) y := by
      let U : Set ℝ := ⋂ j : Fin n, if x < ξ j then Set.Iio (ξ j) else Set.Ioi (ξ j)
      have hopen : IsOpen U :=
        isOpen_iInter_of_finite fun j ↦ by
          by_cases hxj : x < ξ j
          · simp [hxj, isOpen_Iio]
          · simp [hxj, isOpen_Ioi]
      have hx_in : x ∈ U := by
        simp only [U, Set.mem_iInter]
        intro j
        by_cases hxj : x < ξ j
        · simp [hxj]
        · simp only [hxj, ↓reduceIte, Set.mem_Ioi]
          exact lt_of_le_of_ne (not_lt.mp hxj) (hx_mem j)
      filter_upwards [hopen.mem_nhds hx_in] with y hy
      simp only [U, Set.mem_iInter] at hy
      have hidx : phaseIndex n ξ y = phaseIndex n ξ x := by
        simp only [phaseIndex]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hyj := hy j
        by_cases hxj : x < ξ j
        · simp only [hxj, ↓reduceIte, Set.mem_Iio] at hyj
          exact iff_of_true hyj hxj
        · simp only [hxj, ↓reduceIte, Set.mem_Ioi] at hyj
          exact iff_of_false (not_lt_of_gt hyj) hxj
      rw [selfSimilarTemp, hidx]
    exact (hphase_cont (phaseIndex n ξ x)).continuousAt.congr_of_eventuallyEq hev

/-- `selfSimilarNeumannTemp` coincides with `selfSimilarTemp` at `uD = Φ^{ND}_n(-bN)`. -/
theorem selfSimilarNeumannTemp_eq (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (bN x : ℝ) :
    selfSimilarNeumannTemp p n ξ bN x =
      selfSimilarTemp p n ξ
        (match n with
          | 0 => p.u 0 - p.a 0 * bN * Real.sqrt Real.pi / p.k 0
          | m + 1 => p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
        x := rfl

/-- `selfSimilarRobinNegTemp` coincides with `selfSimilarTemp` at the boundary value `u(0)`. -/
theorem selfSimilarRobinNegTemp_eq (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (β uR x : ℝ) :
    selfSimilarRobinNegTemp p n ξ β uR x =
      selfSimilarTemp p n ξ
        (let Fn := p.k n / (p.a n * β * Real.sqrt Real.pi)
         match n with
          | 0 => p.u 0 + (uR - p.u 0) / (1 - Fn)
          | m + 1 => p.u (m + 1) + (uR - p.u (m + 1)) /
              (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) - Fn) *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))
        x := rfl

/-! ### Algebraic Stefan jump equations `\eqref{4}`, `\eqref{sysi}`–`\eqref{sysn}`, and §3.2 -/

/-- The `j`-th Stefan jump equation (`EPanov1.tex` `\eqref{4}`, `i = j + 1 ∈ {1, ..., n}`) for
Dirichlet data `uD`: vanishes iff `(St)` holds at `ξ j`. -/
def dirichletJumpEqs (p : StefanParams) (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ) (j : Fin n) : ℝ :=
  let uNext := if j.val + 1 = n then uD else p.u (j.val + 2)
  let fNext := if h : j.val + 1 < n then stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) else 0
  p.d (j.val + 1) * ξ j / 2 +
    p.k (j.val + 1) * (uNext - p.u (j.val + 1)) * deriv stefanF (ξ j / p.a (j.val + 1)) /
      (p.a (j.val + 1) * (fNext - stefanF (ξ j / p.a (j.val + 1)))) -
    p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
      (p.a j.val * (lowerF p ξ j - upperF p ξ j))

/-- The `j`-th Stefan jump equation (`EPanov1.tex` `\eqref{sysi}`–`\eqref{sysn}`) for Neumann
data `bN < 0`. -/
def neumannJumpEqs (p : StefanParams) (n : ℕ) (bN : ℝ) (ξ : Fin n → ℝ) (j : Fin n) : ℝ :=
  if h : j.val + 1 < n then
    p.d (j.val + 1) * ξ j / 2 +
      p.k (j.val + 1) * (p.u (j.val + 2) - p.u (j.val + 1)) *
        deriv stefanF (ξ j / p.a (j.val + 1)) /
        (p.a (j.val + 1) * (stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) -
          stefanF (ξ j / p.a (j.val + 1)))) -
      p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
        (p.a j.val * (lowerF p ξ j - upperF p ξ j))
  else
    p.d n * ξ j / 2 + bN * Real.sqrt Real.pi * deriv stefanF (ξ j / p.a n) -
      p.k (n - 1) * (p.u n - p.u (n - 1)) * deriv stefanF (ξ j / p.a (n - 1)) /
        (p.a (n - 1) * (lowerF p ξ j - upperF p ξ j))

/-- The `j`-th Stefan jump equation (`EPanov1.tex` §3.2) for negative-Robin parameters `β > 0`
and `uR > p.u n`. -/
def robinNegJumpEqs (p : StefanParams) (n : ℕ) (β uR : ℝ) (ξ : Fin n → ℝ) (j : Fin n) : ℝ :=
  if h : j.val + 1 < n then
    p.d (j.val + 1) * ξ j / 2 +
      p.k (j.val + 1) * (p.u (j.val + 2) - p.u (j.val + 1)) *
        deriv stefanF (ξ j / p.a (j.val + 1)) /
        (p.a (j.val + 1) * (stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) -
          stefanF (ξ j / p.a (j.val + 1)))) -
      p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
        (p.a j.val * (lowerF p ξ j - upperF p ξ j))
  else
    let Fn := p.k n / (p.a n * β * Real.sqrt Real.pi)
    p.d n * ξ j / 2 +
      p.k n * (uR - p.u n) * deriv stefanF (ξ j / p.a n) /
        (p.a n * (Fn - stefanF (ξ j / p.a n))) -
      p.k (n - 1) * (p.u n - p.u (n - 1)) * deriv stefanF (ξ j / p.a (n - 1)) /
        (p.a (n - 1) * (lowerF p ξ j - upperF p ξ j))

/-- Definitional unfolding of `dirichletJumpEqs`. -/
theorem dirichletJumpEqs_def (p : StefanParams) (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ) (j : Fin n) :
    dirichletJumpEqs p n uD ξ j =
      let uNext := if j.val + 1 = n then uD else p.u (j.val + 2)
      let fNext := if h : j.val + 1 < n then stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) else 0
      p.d (j.val + 1) * ξ j / 2 +
        p.k (j.val + 1) * (uNext - p.u (j.val + 1)) * deriv stefanF (ξ j / p.a (j.val + 1)) /
          (p.a (j.val + 1) * (fNext - stefanF (ξ j / p.a (j.val + 1)))) -
        p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
          (p.a j.val * (lowerF p ξ j - upperF p ξ j)) := rfl

/-- Definitional unfolding of `neumannJumpEqs`. -/
theorem neumannJumpEqs_def (p : StefanParams) (n : ℕ) (bN : ℝ) (ξ : Fin n → ℝ) (j : Fin n) :
    neumannJumpEqs p n bN ξ j =
      if h : j.val + 1 < n then
        p.d (j.val + 1) * ξ j / 2 +
          p.k (j.val + 1) * (p.u (j.val + 2) - p.u (j.val + 1)) *
            deriv stefanF (ξ j / p.a (j.val + 1)) /
            (p.a (j.val + 1) * (stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) -
              stefanF (ξ j / p.a (j.val + 1)))) -
          p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
            (p.a j.val * (lowerF p ξ j - upperF p ξ j))
      else
        p.d n * ξ j / 2 + bN * Real.sqrt Real.pi * deriv stefanF (ξ j / p.a n) -
          p.k (n - 1) * (p.u n - p.u (n - 1)) * deriv stefanF (ξ j / p.a (n - 1)) /
            (p.a (n - 1) * (lowerF p ξ j - upperF p ξ j)) := rfl

/-- Definitional unfolding of `robinNegJumpEqs`. -/
theorem robinNegJumpEqs_def (p : StefanParams) (n : ℕ) (β uR : ℝ) (ξ : Fin n → ℝ) (j : Fin n) :
    robinNegJumpEqs p n β uR ξ j =
      if h : j.val + 1 < n then
        p.d (j.val + 1) * ξ j / 2 +
          p.k (j.val + 1) * (p.u (j.val + 2) - p.u (j.val + 1)) *
            deriv stefanF (ξ j / p.a (j.val + 1)) /
            (p.a (j.val + 1) * (stefanF (ξ ⟨j.val + 1, h⟩ / p.a (j.val + 1)) -
              stefanF (ξ j / p.a (j.val + 1)))) -
          p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (ξ j / p.a j.val) /
            (p.a j.val * (lowerF p ξ j - upperF p ξ j))
      else
        let Fn := p.k n / (p.a n * β * Real.sqrt Real.pi)
        p.d n * ξ j / 2 +
          p.k n * (uR - p.u n) * deriv stefanF (ξ j / p.a n) /
            (p.a n * (Fn - stefanF (ξ j / p.a n))) -
          p.k (n - 1) * (p.u n - p.u (n - 1)) * deriv stefanF (ξ j / p.a (n - 1)) /
            (p.a (n - 1) * (lowerF p ξ j - upperF p ξ j)) := rfl

/-- Identification of `neumannJumpEqs p n bN ξ` with `dirichletJumpEqs` at the induced
Dirichlet data `uD = u_n - a_n b_N √π / k_n * F(ξ_n / a_n)`. -/
theorem neumannJumpEqs_eq_dirichletJumpEqs (p : StefanParams) {n : ℕ} (hn : 1 ≤ n)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) (bN : ℝ) (j : Fin n) :
    neumannJumpEqs p n bN ξ j =
      dirichletJumpEqs p n
        (p.u n - p.a n * bN * Real.sqrt Real.pi / p.k n *
          stefanF (ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / p.a n))
        ξ j := by
  dsimp only [neumannJumpEqs, dirichletJumpEqs]
  by_cases h : j.val + 1 < n
  · rw [dite_eq_left h, dite_eq_left h, ite_eq_right h.ne]
  · have heq : j.val + 1 = n := Nat.le_antisymm j.isLt (Nat.not_lt.mp h)
    have hjval : j.val = n - 1 := by omega
    have hjeq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hjval
    have hFpos : 0 < stefanF (ξ j / p.a n) := stefanF_pos (div_pos (hξ.2 j) (p.a_pos n))
    have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
    have hkpos : p.k n ≠ 0 := (p.k_pos n).ne'
    rw [dite_eq_right h, dite_eq_right h, ite_eq_left heq, heq, hjval, ← hjeq]
    have hterm : p.k n * (p.u n - p.a n * bN * Real.sqrt Real.pi / p.k n *
          stefanF (ξ j / p.a n) - p.u n) * deriv stefanF (ξ j / p.a n) /
          (p.a n * (0 - stefanF (ξ j / p.a n))) =
        bN * Real.sqrt Real.pi * deriv stefanF (ξ j / p.a n) := by
      field_simp [hFpos.ne', hapos, hkpos]
      ring
    rw [hterm]

/-- Identification of `robinNegJumpEqs p n β uR ξ` with `dirichletJumpEqs` at the induced
Dirichlet data `uD = u_n + (u_R - u_n) / (F(ξ_n / a_n) - F_n) * F(ξ_n / a_n)`. -/
theorem robinNegJumpEqs_eq_dirichletJumpEqs (p : StefanParams) {n : ℕ} (hn : 1 ≤ n)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) {β uR : ℝ}
    (hden : stefanF (ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / p.a n) -
      p.k n / (p.a n * β * Real.sqrt Real.pi) ≠ 0) (j : Fin n) :
    robinNegJumpEqs p n β uR ξ j =
      dirichletJumpEqs p n
        (p.u n + (uR - p.u n) /
          (stefanF (ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / p.a n) -
            p.k n / (p.a n * β * Real.sqrt Real.pi)) *
          stefanF (ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / p.a n))
        ξ j := by
  dsimp only [robinNegJumpEqs, dirichletJumpEqs]
  by_cases h : j.val + 1 < n
  · rw [dite_eq_left h, dite_eq_left h, ite_eq_right h.ne]
  · have heq : j.val + 1 = n := Nat.le_antisymm j.isLt (Nat.not_lt.mp h)
    have hjval : j.val = n - 1 := by omega
    have hjeq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hjval
    have hFpos : 0 < stefanF (ξ j / p.a n) := stefanF_pos (div_pos (hξ.2 j) (p.a_pos n))
    have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
    rw [dite_eq_right h, dite_eq_right h, ite_eq_left heq, heq, hjval, ← hjeq]
    have hden' : stefanF (ξ j / p.a n) - p.k n / (p.a n * β * Real.sqrt Real.pi) ≠ 0 := by
      simpa [← hjeq] using hden
    generalize p.k n / (p.a n * β * Real.sqrt Real.pi) = Fn at hden' ⊢
    rw [show Fn - stefanF (ξ j / p.a n) = -(stefanF (ξ j / p.a n) - Fn) by ring]
    have hterm : p.k n * (p.u n + (uR - p.u n) /
          (stefanF (ξ j / p.a n) - Fn) *
          stefanF (ξ j / p.a n) - p.u n) * deriv stefanF (ξ j / p.a n) /
          (p.a n * (0 - stefanF (ξ j / p.a n))) =
        p.k n * (uR - p.u n) * deriv stefanF (ξ j / p.a n) /
          (p.a n * -(stefanF (ξ j / p.a n) - Fn)) := by
      field_simp [hFpos.ne', hapos, hden']
      ring
    rw [hterm]

/-! ### Self-similar PDE/ODE + Stefan + boundary-value characterization -/

/-- A function `U : ℝ → ℝ` is a self-similar solution of type `n` with free boundaries
`ξ ∈ stefanCone n` to the multi-phase Stefan–Dirichlet problem `\eqref{1}`, `\eqref{St}`,
`\eqref{2}` with boundary temperature `uD > p.u 0` iff `U` has the ansatz `\eqref{3}` and
`ξ` satisfies the algebraic Stefan jump system `\eqref{4}`. -/
def IsSelfSimilarDirichletSol (p : StefanParams) (uD : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (ξ : Fin n → ℝ),
    p.u n < uD ∧ uD ≤ p.u (n + 1) ∧ ξ ∈ stefanCone n ∧
    (∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0) ∧
    U = selfSimilarTemp p n ξ uD

/-- Self-similar solution predicate for the multi-phase Stefan–Neumann problem `\eqref{1}`,
`\eqref{St}`, `\eqref{Neu}` with Neumann data `bN < 0`: `U` has type `n` and free boundaries
`ξ ∈ stefanCone n` satisfying `u(0) ≤ p.u (n + 1)` (`\eqref{conn}`) and
`\eqref{sysi}`–`\eqref{sysn}`. -/
def IsSelfSimilarNeumannSol (p : StefanParams) (bN : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (ξ : Fin n → ℝ),
    ξ ∈ stefanCone n ∧
    selfSimilarNeumannTemp p n ξ bN 0 ≤ p.u (n + 1) ∧
    (∀ j : Fin n, neumannJumpEqs p n bN ξ j = 0) ∧
    U = selfSimilarNeumannTemp p n ξ bN

/-- Self-similar solution predicate for the multi-phase Stefan–Robin problem `\eqref{1}`,
`\eqref{St}`, `\eqref{Rob}` with positive connection coefficient `β > 0` and Robin data `bR > 0`:
`U` is a self-similar Dirichlet solution for some `uD > p.u 0` satisfying
`-K(U)'(0) + β(uD - u_0) = bR`. -/
def IsSelfSimilarRobinSol (p : StefanParams) (β bR : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (ξ : Fin n → ℝ) (uD : ℝ),
    p.u n < uD ∧ uD ≤ p.u (n + 1) ∧ ξ ∈ stefanCone n ∧
    (∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0) ∧
    (match n with
      | 0 => p.k 0 * (uD - p.u 0) / (p.a 0 * Real.sqrt Real.pi)
      | m + 1 => p.k (m + 1) * (uD - p.u (m + 1)) /
          (p.a (m + 1) * Real.sqrt Real.pi *
            stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) +
      β * (uD - p.u 0) = bR ∧
    U = selfSimilarTemp p n ξ uD

/-- Self-similar solution predicate for the negative-connection Stefan–Robin problem `\eqref{1}`,
`\eqref{St}`, `\eqref{Robn}` of fixed type `n` with `β > 0` and `uR > p.u n`. -/
def IsSelfSimilarRobinNegSol (p : StefanParams) (n : ℕ) (β uR : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ ξ : Fin n → ℝ,
    ξ ∈ stefanCone n ∧
    (∀ hn : 1 ≤ n,
      p.k n / (p.a n * β * Real.sqrt Real.pi) <
        stefanF (ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / p.a n)) ∧
    (n = 0 → p.k 0 / (p.a 0 * β * Real.sqrt Real.pi) < 1) ∧
    selfSimilarRobinNegTemp p n ξ β uR 0 ≤ p.u (n + 1) ∧
    (∀ j : Fin n, robinNegJumpEqs p n β uR ξ j = 0) ∧
    U = selfSimilarRobinNegTemp p n ξ β uR

end Papers.arxiv_2608_10732

end
