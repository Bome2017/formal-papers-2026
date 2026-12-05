module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Ehsan
   Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano, "Strongly Polynomial Time
   Complexity of Policy Iteration for $L_\infty$ Robust MDPs", arXiv:2601.23229,
   https://arxiv.org/abs/2601.23229. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.NumberTheory.DiophantineApproximation.DyadicCombinations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L_\infty$ Uncertainty Sets and the Homotopy Policy-Improvement Algorithm

This module formalizes $(s, a)$-rectangular $L_\infty$ uncertainty sets, $L_\infty$ Robust
Markov Chains (RMCs), and the two-pointer Homotopy Algorithm (Algorithm 2, `algo:homotopy`)
of `arXiv:2601.23229` (Section 3, adapting Behzadian–Petrik–Ho 2021).

## Main definitions

* `Papers.arxiv_2601_23229.lInfUncertaintySet`: the $L_\infty$ ball of radius `δ` around
  a nominal distribution `pHat` inside `Δ(succ)`.
* `Papers.arxiv_2601_23229.LInfRMC`: a finite-state $L_\infty$ Robust Markov Chain.
* `Papers.arxiv_2601_23229.EnvPolicy`: a stationary environment policy selecting a
  distribution from each state's uncertainty set.
* `Papers.arxiv_2601_23229.homotopy`: the two-pointer Homotopy Algorithm computing an
  optimal distribution maximizing `p ⬝ᵥ v` over `lInfUncertaintySet succ pHat δ`.
* `Papers.arxiv_2601_23229.homotopyOpCount`: arithmetic operation count of `homotopy`.

## Main results

* `Papers.arxiv_2601_23229.homotopy_mem`: feasibility (`homotopy ... ∈ lInfUncertaintySet`).
* `Papers.arxiv_2601_23229.homotopy_maximizes`: exact optimality over the $L_\infty$ ball.
* `Papers.arxiv_2601_23229.homotopy_structure`: the 4-set partition (`R`, `D`, `Z`, `I`)
  with `|I| ≤ 1` from Section 3.
* `Papers.arxiv_2601_23229.homotopy_sub_mem_boundedIntComb`: every discrepancy
  `p₁ t - p₂ t` between two homotopic distributions lies in `boundedIntComb X_s (2 * |S|)`.
* `Papers.arxiv_2601_23229.homotopy_opCount_le`: the two-pointer loop terminates in at most
  `|S|` iterations (`O(|S| log |S|)` total arithmetic operations including sorting).
-/

public section

namespace Papers.arxiv_2601_23229

open scoped BigOperators Matrix
open PaperLib.NumberTheory.DiophantineApproximation

/-- The $L_\infty$ uncertainty set around nominal distribution `pHat` with radius `δ` and
active successor set `succ` (Assumption 2, `prelims.tex`). -/
@[expose] def lInfUncertaintySet {S : Type*} [Fintype S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) :
    Set (S → ℝ) :=
  {p | (∀ t, 0 ≤ p t) ∧ (∑ t : S, p t = 1) ∧ (∀ t, t ∉ succ → p t = 0) ∧
    (∀ t, |p t - pHat t| ≤ δ)}

/-- Lower box bound `max(pHat t - δ, 0)` for coordinate `t`. -/
def lInfLower {S : Type*} (pHat : S → ℝ) (δ : ℝ) (t : S) : ℝ := max (pHat t - δ) 0

/-- Upper box bound `min(pHat t + δ, 1)` for coordinate `t`. -/
def lInfUpper {S : Type*} (pHat : S → ℝ) (δ : ℝ) (t : S) : ℝ := min (pHat t + δ) 1

/-- Membership in `lInfUncertaintySet` is equivalent to summing to `1`, vanishing off `succ`,
and lying in the coordinate-wise box `[lInfLower, lInfUpper]`. -/
theorem mem_lInfUncertaintySet_iff {S : Type*} [Fintype S] {succ : Finset S}
    {pHat : S → ℝ} {δ : ℝ} {p : S → ℝ} :
    p ∈ lInfUncertaintySet succ pHat δ ↔
      (∑ t : S, p t = 1) ∧ (∀ t, t ∉ succ → p t = 0) ∧
      (∀ t, lInfLower pHat δ t ≤ p t ∧ p t ≤ lInfUpper pHat δ t) := by
  constructor
  · rintro ⟨hnn, hsum, hsupp, hbox⟩
    refine ⟨hsum, hsupp, fun t ↦ ⟨?_, ?_⟩⟩
    · simp only [lInfLower, max_le_iff]
      exact ⟨by linarith [(abs_le.mp (hbox t)).1], hnn t⟩
    · simp only [lInfUpper, le_min_iff]
      refine ⟨by linarith [(abs_le.mp (hbox t)).2], ?_⟩
      have hle : p t ≤ ∑ s : S, p s :=
        Finset.single_le_sum (fun s _ ↦ hnn s) (Finset.mem_univ t)
      linarith
  · rintro ⟨hsum, hsupp, hbounds⟩
    refine ⟨fun t ↦ le_trans (le_max_right _ _) (hbounds t).1, hsum, hsupp, fun t ↦ ?_⟩
    rw [abs_le]
    have h1 := (hbounds t).1
    have h2 := (hbounds t).2
    simp only [lInfLower, max_le_iff] at h1
    simp only [lInfUpper, le_min_iff] at h2
    exact ⟨by linarith, by linarith⟩

/-- A finite-state $L_\infty$ Robust Markov Chain `M = (S, c, Succ, P)` (`prelims.tex`,
Assumption 2). -/
structure LInfRMC (S : Type*) [Fintype S] [DecidableEq S] where
  /-- Cost vector `c : S → ℝ`. -/
  cost : S → ℝ
  /-- Active successor set `Succ(s)` for each state `s`. -/
  succ : S → Finset S
  /-- Nominal transition probabilities `P̂_s ∈ Δ(Succ(s))`. -/
  nominal : S → S → ℝ
  /-- Uncertainty radius `δ_s ≥ 0` for each state `s`. -/
  radius : S → ℝ
  /-- Nonnegativity of nominal transition probabilities. -/
  nominal_nonneg : ∀ s t, 0 ≤ nominal s t
  /-- Nominal transitions sum to `1` at every state. -/
  nominal_sum : ∀ s, ∑ t : S, nominal s t = 1
  /-- Nominal transitions are supported on `succ s`. -/
  nominal_supp : ∀ s t, t ∉ succ s → nominal s t = 0
  /-- Nonnegativity of uncertainty radii. -/
  radius_nonneg : ∀ s, 0 ≤ radius s

/-- The nominal distribution of an $L_\infty$ RMC lies in its uncertainty set. -/
theorem LInfRMC.nominal_mem {S : Type*} [Fintype S] [DecidableEq S]
    (M : LInfRMC S) (s : S) :
    M.nominal s ∈ lInfUncertaintySet (M.succ s) (M.nominal s) (M.radius s) :=
  ⟨M.nominal_nonneg s, M.nominal_sum s, M.nominal_supp s,
    fun t ↦ by simpa using M.radius_nonneg s⟩

/-- Nonemptiness of the active successor set `succ s` in any $L_\infty$ RMC. -/
theorem LInfRMC.succ_nonempty {S : Type*} [Fintype S] [DecidableEq S]
    (M : LInfRMC S) (s : S) : (M.succ s).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∑ t : S, M.nominal s t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ M.nominal_supp s t (by simp [hemp])
  linarith [M.nominal_sum s]

/-- A stationary environment policy for an $L_\infty$ RMC `M`: maps each state `s` to a
distribution in `lInfUncertaintySet (M.succ s) (M.nominal s) (M.radius s)`. -/
structure EnvPolicy {S : Type*} [Fintype S] [DecidableEq S] (M : LInfRMC S) where
  /-- Transition distribution chosen at each state. -/
  toFun : S → S → ℝ
  /-- Feasibility at every state. -/
  mem : ∀ s, toFun s ∈ lInfUncertaintySet (M.succ s) (M.nominal s) (M.radius s)

/-- Induced transition matrix `P^ρ` of an environment policy `ρ`. -/
@[expose] def EnvPolicy.toMatrix {S : Type*} [Fintype S] [DecidableEq S] {M : LInfRMC S}
    (ρ : EnvPolicy M) : Matrix S S ℝ :=
  Matrix.of ρ.toFun

/-- Entrywise evaluation of `EnvPolicy.toMatrix`. -/
theorem EnvPolicy.toMatrix_apply {S : Type*} [Fintype S] [DecidableEq S] {M : LInfRMC S}
    (ρ : EnvPolicy M) (s t : S) : ρ.toMatrix s t = ρ.toFun s t := rfl

/-- Matrix-vector product with `EnvPolicy.toMatrix` equals the row dot product. -/
theorem EnvPolicy.toMatrix_mulVec {S : Type*} [Fintype S] [DecidableEq S] {M : LInfRMC S}
    (ρ : EnvPolicy M) (v : S → ℝ) (s : S) : (ρ.toMatrix *ᵥ v) s = ρ.toFun s ⬝ᵥ v := rfl

/-- Every environment policy induces a row-stochastic transition matrix. -/
theorem EnvPolicy.toMatrix_mem_rowStochastic {S : Type*} [Fintype S] [DecidableEq S]
    {M : LInfRMC S} (ρ : EnvPolicy M) :
    ρ.toMatrix ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun s t ↦ (ρ.mem s).1 t, fun s ↦ (ρ.mem s).2.1⟩

/-- Coordinate-wise feasible mass transfer stays inside `lInfUncertaintySet`. -/
theorem mass_transfer_mem_lInfUncertaintySet {S : Type*} [Fintype S] [DecidableEq S]
    {succ : Finset S} {pHat : S → ℝ} {δ : ℝ} {p q : S → ℝ}
    (hp : p ∈ lInfUncertaintySet succ pHat δ)
    (hq : q ∈ lInfUncertaintySet succ pHat δ)
    {s' s'' : S} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ q s' - p s') (hε2 : ε ≤ p s'' - q s'') :
    (fun t ↦ p t + (if t = s' then ε else 0) - (if t = s'' then ε else 0)) ∈
      lInfUncertaintySet succ pHat δ := by
  rw [mem_lInfUncertaintySet_iff] at hp hq ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    linarith [hp.1]
  · intro t ht
    have hpt : p t = 0 := hp.2.1 t ht
    have hqt : q t = 0 := hq.2.1 t ht
    by_cases h1 : t = s' <;> by_cases h2 : t = s''
    · subst h1; subst h2; simp [hpt]
    · subst h1; simp only [↓reduceIte, h2, sub_zero]; linarith
    · subst h2; simp only [h1, ↓reduceIte, add_zero]; linarith
    · simp [h1, h2, hpt]
  · intro t
    have hp_b := hp.2.2 t
    have hq_b := hq.2.2 t
    by_cases h1 : t = s' <;> by_cases h2 : t = s''
    · subst h1; subst h2; simpa using hp_b
    · subst h1; simp only [↓reduceIte, h2, sub_zero]
      exact ⟨by linarith, by linarith⟩
    · subst h2; simp only [h1, ↓reduceIte, add_zero]
      exact ⟨by linarith, by linarith⟩
    · simpa [h1, h2] using hp_b

/-! ### Two-Pointer Homotopy Algorithm (Algorithm 2, `algo:homotopy`) -/

section HomotopyOrder

variable {S : Type*} [LinearOrder S]

/-- Deterministic descending comparator for `v : S → ℝ` breaking ties by `S`'s linear order. -/
def valGe (v : S → ℝ) (a b : S) : Prop :=
  v b < v a ∨ (v a = v b ∧ a ≤ b)

private lemma valGe_total (v : S → ℝ) : Std.Total (valGe v) :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy (v a) (v b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inl (Or.inl h)⟩

private lemma valGe_trans (v : S → ℝ) : IsTrans S (valGe v) :=
  ⟨fun a b c hab hbc ↦ by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩⟩

private lemma valGe_antisymm (v : S → ℝ) : Std.Antisymm (valGe v) :=
  ⟨fun a b hab hba ↦ by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
    · exact (lt_asymm h1 h2).elim
    · exact (ne_of_gt h1 h2.symm).elim
    · exact (ne_of_gt h2 h1.symm).elim
    · exact le_antisymm h1' h2'⟩

end HomotopyOrder

section HomotopyAlgorithm

variable {S : Type*} [Fintype S] [DecidableEq S] [LinearOrder S]

/-- Deterministic sorted list of `succ` in descending order of `v`. -/
noncomputable def sortedSucc (succ : Finset S) (v : S → ℝ) : List S := by
  classical
  have := valGe_total v
  have := valGe_trans v
  have := valGe_antisymm v
  exact succ.sort (valGe v)

/-- Two-pointer loop of the Homotopy Algorithm (Algorithm 2, `algo:homotopy`).
At each step with `hi < lo`, shifts `min(u_hi - p_hi, p_lo - ℓ_lo)` probability mass from
`s_{lo}` to `s_{hi}`, advancing `hi` if the receiver hits its upper bound and decrementing `lo`
otherwise. -/
noncomputable def homotopyLoop (ord : ℕ → S) (pHat : S → ℝ) (δ : ℝ) :
    ℕ → ℕ → (S → ℝ) → ℕ × (S → ℝ)
  | hi, lo, p =>
    if h : hi < lo then
      let sHi := ord hi
      let sLo := ord lo
      let dHi := lInfUpper pHat δ sHi - p sHi
      let dLo := p sLo - lInfLower pHat δ sLo
      let Δ := min dHi dLo
      let p' : S → ℝ := fun t ↦
        if t = sHi then p t + Δ
        else if t = sLo then p t - Δ
        else p t
      if dHi < dLo then
        homotopyLoop ord pHat δ (hi + 1) lo p'
      else
        homotopyLoop ord pHat δ hi (lo - 1) p'
    else
      (hi, p)
termination_by hi lo _ => lo - hi

/-- The Homotopy Algorithm (Algorithm 2, `algo:homotopy`): given `succ`, nominal distribution
`pHat`, radius `δ`, and value vector `v`, returns a distribution in
`lInfUncertaintySet succ pHat δ` maximizing `p ⬝ᵥ v`. -/
noncomputable def homotopy (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) (v : S → ℝ) : S → ℝ :=
  let L := sortedSucc succ v
  if h : L.length = 0 then pHat
  else
    (homotopyLoop (fun i ↦ L.getD i (L.head (List.length_pos_iff.mp (Nat.pos_of_ne_zero h))))
      pHat δ 0 (L.length - 1) pHat).2

/-- Pivot index returned by the Homotopy Algorithm. -/
noncomputable def homotopyPivot (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) (v : S → ℝ) : ℕ :=
  let L := sortedSucc succ v
  if h : L.length = 0 then 0
  else
    (homotopyLoop (fun i ↦ L.getD i (L.head (List.length_pos_iff.mp (Nat.pos_of_ne_zero h))))
      pHat δ 0 (L.length - 1) pHat).1

/-- Number of two-pointer iterations executed by `homotopyLoop` (bounded by `lo - hi`). -/
def homotopyLoopSteps : ℕ → ℕ → ℕ
  | hi, lo => lo - hi

/-- Explicit arithmetic operation count of the Homotopy Algorithm: sorting `|succ|` states takes
at most `|succ| * (⌈log₂ |succ|⌉ + 1)` comparisons and the two-pointer loop executes at most
`|succ|` steps with `O(1)` arithmetic operations per step. -/
@[expose] def homotopyOpCount (n : ℕ) : ℕ :=
  n * (Nat.clog 2 (n + 1) + 1) + 6 * n

/-- Quadratic bound `homotopyOpCount n + 1 ≤ 9 * n ^ 2` for `n ≥ 1`. -/
theorem homotopyOpCount_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    homotopyOpCount n + 1 ≤ 9 * n ^ 2 := by
  have hclog : Nat.clog 2 (n + 1) ≤ n := by
    refine Nat.clog_le_of_le_pow ?_
    have hpow : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
      induction k with | zero => norm_num | succ k ih => rw [pow_succ]; omega
    exact hpow n
  dsimp [homotopyOpCount]
  have h1 : n * (Nat.clog 2 (n + 1) + 1) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
  nlinarith

omit [LinearOrder S] in
/-- Helper invariant of `homotopyLoop`: preserves feasibility, box saturation outside `[hi, lo]`,
and terminates at a pivot `k` where all indices `< k` hit `lInfUpper` and all indices `> k`
hit `lInfLower`. -/
private theorem homotopyLoop_spec {succ : Finset S} {pHat : S → ℝ} {δ : ℝ}
    {L : List S} (hL_nd : L.Nodup) (hL_mem : ∀ t, t ∈ L ↔ t ∈ succ)
    (hL_pos : 0 < L.length) :
    let ord : ℕ → S := fun i ↦ L.getD i (L.head (List.length_pos_iff.mp hL_pos))
    ∀ (hi lo : ℕ) (p : S → ℝ),
      lo < L.length →
      hi ≤ lo →
      p ∈ lInfUncertaintySet succ pHat δ →
      (∀ i < hi, p (ord i) = lInfUpper pHat δ (ord i)) →
      (∀ i, lo < i → i < L.length → p (ord i) = lInfLower pHat δ (ord i)) →
      let res := homotopyLoop ord pHat δ hi lo p
      res.2 ∈ lInfUncertaintySet succ pHat δ ∧
      res.1 < L.length ∧
      (∀ i < res.1, res.2 (ord i) = lInfUpper pHat δ (ord i)) ∧
      (∀ i, res.1 < i → i < L.length → res.2 (ord i) = lInfLower pHat δ (ord i)) := by
  classical
  intro ord hi lo p hlo hle hp hhi_sat hlo_sat
  -- Strong induction on `lo - hi`
  generalize hdiff : lo - hi = d
  induction d using Nat.strong_induction_on generalizing hi lo p with
  | ind d ih =>
    unfold homotopyLoop
    split_ifs with hlt
    · -- Case hi < lo
      have hhi_lt : hi < L.length := lt_trans hlt hlo
      have hne_ord : ord hi ≠ ord lo := by
        intro heq
        have h1 : ord hi = L[hi]'hhi_lt := by
          simp [ord, List.getD_eq_getElem?_getD, hhi_lt]
        have h2 : ord lo = L[lo]'hlo := by
          simp [ord, List.getD_eq_getElem?_getD, hlo]
        rw [h1, h2] at heq
        have := (List.Nodup.getElem_inj_iff hL_nd).mp heq
        omega
      set sHi := ord hi
      set sLo := ord lo
      set dHi := lInfUpper pHat δ sHi - p sHi
      set dLo := p sLo - lInfLower pHat δ sLo
      set Δ := min dHi dLo
      set p' : S → ℝ := fun t ↦ if t = sHi then p t + Δ else if t = sLo then p t - Δ else p t
      have hp_box := (mem_lInfUncertaintySet_iff.mp hp).2.2
      have hdHi_nn : 0 ≤ dHi := sub_nonneg.mpr (hp_box sHi).2
      have hdLo_nn : 0 ≤ dLo := sub_nonneg.mpr (hp_box sLo).1
      have hΔ_nn : 0 ≤ Δ := le_min hdHi_nn hdLo_nn
      -- Show p' ∈ lInfUncertaintySet succ pHat δ
      have hp'_mem : p' ∈ lInfUncertaintySet succ pHat δ := by
        rw [mem_lInfUncertaintySet_iff]
        have hsum_p := (mem_lInfUncertaintySet_iff.mp hp).1
        have hsupp_p := (mem_lInfUncertaintySet_iff.mp hp).2.1
        refine ⟨?_, ?_, ?_⟩
        · have hrewrite : p' = fun t ↦ p t + (if t = sHi then Δ else 0) -
              (if t = sLo then Δ else 0) := by
            ext t
            by_cases h1 : t = sHi <;> by_cases h2 : t = sLo
            · exact (hne_ord (h1.symm.trans h2)).elim
            · subst h1; simp [p', hne_ord]
            · subst h2; simp [p', hne_ord.symm]
            · simp [p', h1, h2]
          rw [hrewrite]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          linarith
        · intro t ht
          have ht_hi : t ≠ sHi := by
            intro heq; subst heq
            have hmem : L[hi]'hhi_lt ∈ L := List.getElem_mem hhi_lt
            have hord : sHi = L[hi]'hhi_lt := by
              simp [sHi, ord, List.getD_eq_getElem?_getD, hhi_lt]
            exact ht ((hL_mem _).mp (hord ▸ hmem))
          have ht_lo : t ≠ sLo := by
            intro heq; subst heq
            have hmem : L[lo]'hlo ∈ L := List.getElem_mem hlo
            have hord : sLo = L[lo]'hlo := by
              simp [sLo, ord, List.getD_eq_getElem?_getD, hlo]
            exact ht ((hL_mem _).mp (hord ▸ hmem))
          simp [p', ht_hi, ht_lo, hsupp_p t ht]
        · intro t
          by_cases h1 : t = sHi
          · subst h1
            simp only [p', ↓reduceIte]
            have hΔ1 : Δ ≤ dHi := min_le_left _ _
            exact ⟨le_trans (hp_box sHi).1 (by linarith), by dsimp [dHi] at hΔ1; linarith⟩
          · by_cases h2 : t = sLo
            · subst h2
              simp only [p', h1, ↓reduceIte]
              have hΔ2 : Δ ≤ dLo := min_le_right _ _
              exact ⟨by dsimp [dLo] at hΔ2; linarith, le_trans (by linarith) (hp_box sLo).2⟩
            · simp only [p', h1, h2, ↓reduceIte]
              exact hp_box t
      -- Check the two branches
      dsimp only
      split_ifs with hbranch
      · -- dHi < dLo: hi + 1, lo
        have hΔ_eq : Δ = dHi := min_eq_left (le_of_lt hbranch)
        have hord_inj : ∀ i j, i < L.length → j < L.length → ord i = ord j → i = j := by
          intro i j hi' hj' heq
          have h1 : ord i = L[i]'hi' := by simp [ord, List.getD_eq_getElem?_getD, hi']
          have h2 : ord j = L[j]'hj' := by simp [ord, List.getD_eq_getElem?_getD, hj']
          rw [h1, h2] at heq
          exact (List.Nodup.getElem_inj_iff hL_nd).mp heq
        refine ih (lo - (hi + 1)) (by omega) (hi + 1) lo p' hlo (by omega) hp'_mem ?_ ?_ rfl
        · intro i hi_lt
          by_cases hieq : i = hi
          · subst hieq; simp only [p', sHi, ↓reduceIte, hΔ_eq, dHi]; ring
          · have hilt : i < hi := by omega
            have hne1 : ord i ≠ sHi := fun heq ↦ hieq (hord_inj i hi (by omega) hhi_lt heq)
            have hne2 : ord i ≠ sLo := fun heq ↦ by
              have := hord_inj i lo (by omega) hlo heq; omega
            simp only [p', hne1, hne2, ↓reduceIte]
            exact hhi_sat i hilt
        · intro i hi_gt hi_lt
          have hne1 : ord i ≠ sHi := fun heq ↦ by
            have := hord_inj i hi hi_lt hhi_lt heq; omega
          have hne2 : ord i ≠ sLo := fun heq ↦ by
            have := hord_inj i lo hi_lt hlo heq; omega
          simp only [p', hne1, hne2, ↓reduceIte]
          exact hlo_sat i hi_gt hi_lt
      · -- dLo ≤ dHi: hi, lo - 1
        have hΔ_eq : Δ = dLo := min_eq_right (not_lt.mp hbranch)
        have hord_inj : ∀ i j, i < L.length → j < L.length → ord i = ord j → i = j := by
          intro i j hi' hj' heq
          have h1 : ord i = L[i]'hi' := by simp [ord, List.getD_eq_getElem?_getD, hi']
          have h2 : ord j = L[j]'hj' := by simp [ord, List.getD_eq_getElem?_getD, hj']
          rw [h1, h2] at heq
          exact (List.Nodup.getElem_inj_iff hL_nd).mp heq
        refine ih ((lo - 1) - hi) (by omega) hi (lo - 1) p' (by omega) (by omega) hp'_mem ?_ ?_ rfl
        · intro i hi_lt
          have hne1 : ord i ≠ sHi := fun heq ↦ by
            have := hord_inj i hi (by omega) hhi_lt heq; omega
          have hne2 : ord i ≠ sLo := fun heq ↦ by
            have := hord_inj i lo (by omega) hlo heq; omega
          simp only [p', hne1, hne2, ↓reduceIte]
          exact hhi_sat i hi_lt
        · intro i hi_gt hi_lt
          by_cases hieq : i = lo
          · subst hieq; simp only [p', sLo, hne_ord.symm, ↓reduceIte, hΔ_eq, dLo]; ring
          · have higt : lo < i := by omega
            have hne1 : ord i ≠ sHi := fun heq ↦ by
              have := hord_inj i hi hi_lt hhi_lt heq; omega
            have hne2 : ord i ≠ sLo := fun heq ↦ hieq (hord_inj i lo hi_lt hlo heq)
            simp only [p', hne1, hne2, ↓reduceIte]
            exact hlo_sat i higt hi_lt
    · -- Termination: hi = lo
      have heq : hi = lo := by omega
      subst heq
      exact ⟨hp, hlo, hhi_sat, hlo_sat⟩

/-- The Homotopy Algorithm produces a feasible distribution in `lInfUncertaintySet`. -/
theorem homotopy_mem {succ : Finset S} {pHat : S → ℝ} {δ : ℝ} (v : S → ℝ)
    (hδ : 0 ≤ δ) (hpHat_nn : ∀ t, 0 ≤ pHat t) (hpHat_sum : ∑ t : S, pHat t = 1)
    (hpHat_supp : ∀ t, t ∉ succ → pHat t = 0) :
    homotopy succ pHat δ v ∈ lInfUncertaintySet succ pHat δ := by
  classical
  have := valGe_total v; have := valGe_trans v; have := valGe_antisymm v
  unfold homotopy
  dsimp only
  set L := sortedSucc succ v
  have hL_nd : L.Nodup := succ.sort_nodup (valGe v)
  have hL_mem : ∀ t, t ∈ L ↔ t ∈ succ := fun t ↦ succ.mem_sort (valGe v)
  split_ifs with h0
  · exact ⟨hpHat_nn, hpHat_sum, hpHat_supp, fun t ↦ by simpa using hδ⟩
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    have hspec := homotopyLoop_spec (pHat := pHat) (δ := δ) hL_nd hL_mem hpos
      0 (L.length - 1) pHat (by omega) (by omega)
      ⟨hpHat_nn, hpHat_sum, hpHat_supp, fun t ↦ by simpa using hδ⟩
      (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) (fun _ hgt hlt ↦ by omega)
    exact hspec.1

/-- Exact optimality of the Homotopy Algorithm (Algorithm 2, Behzadian–Petrik–Ho 2021):
`homotopy succ pHat δ v` maximizes `p ⬝ᵥ v` over `lInfUncertaintySet succ pHat δ`. -/
theorem homotopy_maximizes {succ : Finset S} {pHat : S → ℝ} {δ : ℝ} (v : S → ℝ)
    (hδ : 0 ≤ δ) (hpHat_nn : ∀ t, 0 ≤ pHat t) (hpHat_sum : ∑ t : S, pHat t = 1)
    (hpHat_supp : ∀ t, t ∉ succ → pHat t = 0)
    {q : S → ℝ} (hq : q ∈ lInfUncertaintySet succ pHat δ) :
    q ⬝ᵥ v ≤ homotopy succ pHat δ v ⬝ᵥ v := by
  classical
  have := valGe_total v; have := valGe_trans v; have := valGe_antisymm v
  set L := sortedSucc succ v
  have hL_nd : L.Nodup := succ.sort_nodup (valGe v)
  have hL_mem : ∀ t, t ∈ L ↔ t ∈ succ := fun t ↦ succ.mem_sort (valGe v)
  have hL_sorted : L.Pairwise (valGe v) := succ.pairwise_sort (valGe v)
  unfold homotopy
  dsimp only
  split_ifs with h0
  · -- Empty succ contradicts ∑ pHat = 1
    exfalso
    have hemp : succ = ∅ := by
      ext t; simp only [Finset.notMem_empty, iff_false]
      intro ht
      have hmem := (hL_mem t).mpr ht
      have hlen : L = [] := List.length_eq_zero_iff.mp h0
      rw [hlen] at hmem
      exact List.not_mem_nil hmem
    have hsum0 : ∑ t : S, pHat t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hpHat_supp t (by simp [hemp])
    linarith
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    let ord : ℕ → S := fun i ↦ L.getD i (L.head (List.length_pos_iff.mp hpos))
    have hspec := homotopyLoop_spec (pHat := pHat) (δ := δ) hL_nd hL_mem hpos
      0 (L.length - 1) pHat (by omega) (by omega)
      ⟨hpHat_nn, hpHat_sum, hpHat_supp, fun t ↦ by simpa using hδ⟩
      (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) (fun _ hgt hlt ↦ by omega)
    set res := homotopyLoop ord pHat δ 0 (L.length - 1) pHat
    set p := res.2
    set k := res.1
    have hp_mem := hspec.1
    have hk_lt : k < L.length := hspec.2.1
    have hhi_sat := hspec.2.2.1
    have hlo_sat := hspec.2.2.2
    -- Order property on ord: i ≤ j → v (ord j) ≤ v (ord i)
    have hv_anti : ∀ i j, i < L.length → j < L.length → i ≤ j → v (ord j) ≤ v (ord i) := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · have h1 : ord i = L[i]'hi := by simp [ord, List.getD_eq_getElem?_getD, hi]
        have h2 : ord j = L[j]'hj := by simp [ord, List.getD_eq_getElem?_getD, hj]
        rw [h1, h2]
        have hrel := List.pairwise_iff_getElem.mp hL_sorted i j hi hj hlt
        rcases hrel with hgt | ⟨heq, _⟩
        · exact le_of_lt hgt
        · exact le_of_eq heq.symm
    -- Rewrite (p - q) ⬝ᵥ v = ∑_{i < L.length} (p (ord i) - q (ord i)) * (v (ord i) - v (ord k))
    have hsum_pq : ∑ t : S, (p t - q t) = 0 := by
      rw [Finset.sum_sub_distrib, hp_mem.2.1, hq.2.1, sub_self]
    have hdot_shift :
        p ⬝ᵥ v - q ⬝ᵥ v = ∑ t : S, (p t - q t) * (v t - v (ord k)) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pq, zero_mul, sub_zero]
    -- Restrict sum to succ (both p and q vanish outside succ)
    have hsum_succ :
        ∑ t : S, (p t - q t) * (v t - v (ord k)) =
          ∑ t ∈ succ, (p t - q t) * (v t - v (ord k)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ succ) fun t _ ht ↦ ?_
      have hp0 : p t = 0 := hp_mem.2.2.1 t ht
      rw [hp0, hq.2.2.1 t ht, sub_self, zero_mul]
    -- Reindex sum over succ via Fin L.length → ord
    have hsum_fin :
        ∑ t ∈ succ, (p t - q t) * (v t - v (ord k)) =
          ∑ i : Fin L.length, (p (ord i) - q (ord i)) * (v (ord i) - v (ord k)) := by
      have hcard_eq : succ.card = L.length := by
        have hto : L.toFinset = succ := by ext t; simp [hL_mem]
        rw [← hto, List.toFinset_card_of_nodup hL_nd]
      let f : Fin L.length → S := fun i ↦ ord i
      have hf_mem : ∀ i : Fin L.length, f i ∈ succ := fun i ↦ by
        have h1 : ord i = L[i.1]'i.isLt := by simp [ord, List.getD_eq_getElem?_getD, i.isLt]
        dsimp only [f]
        exact (hL_mem _).mp (h1.symm ▸ List.getElem_mem i.isLt)
      have hf_inj : ∀ i j : Fin L.length, f i = f j → i = j := fun i j heq ↦ by
        have h1 : ord i = L[i.1]'i.isLt := by simp [ord, List.getD_eq_getElem?_getD, i.isLt]
        have h2 : ord j = L[j.1]'j.isLt := by simp [ord, List.getD_eq_getElem?_getD, j.isLt]
        dsimp only [f] at heq
        rw [h1, h2] at heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
      have hf_surj : ∀ t ∈ succ, ∃ i : Fin L.length, f i = t := fun t ht ↦ by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hL_mem t).mpr ht)
        refine ⟨⟨i, hi⟩, ?_⟩
        simpa [f, ord, List.getD_eq_getElem?_getD, hi] using hget
      symm
      exact Finset.sum_nbij f (fun i _ ↦ hf_mem i) (fun i _ j _ h ↦ hf_inj i j h)
        (fun t ht ↦ by obtain ⟨i, hi⟩ := hf_surj t ht; exact ⟨i, Finset.mem_univ i, hi⟩)
        (fun _ _ ↦ rfl)
    -- Every term in the sum is ≥ 0!
    have hnonneg :
        0 ≤ ∑ i : Fin L.length, (p (ord i) - q (ord i)) * (v (ord i) - v (ord k)) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hq_box := (mem_lInfUncertaintySet_iff.mp hq).2.2 (ord i)
      rcases lt_trichotomy i.1 k with hlt | heq | hgt
      · -- i < k: p (ord i) = u_i ≥ q (ord i), v (ord i) ≥ v (ord k)
        have hp_eq := hhi_sat i.1 hlt
        have hv_ge := hv_anti i.1 k i.isLt hk_lt (le_of_lt hlt)
        exact mul_nonneg (by linarith [hq_box.2]) (sub_nonneg.mpr hv_ge)
      · -- i = k: v (ord i) - v (ord k) = 0
        rw [heq, sub_self, mul_zero]
      · -- i > k: p (ord i) = ℓ_i ≤ q (ord i), v (ord i) ≤ v (ord k)
        have hp_eq := hlo_sat i.1 hgt i.isLt
        have hv_le := hv_anti k i.1 hk_lt i.isLt (le_of_lt hgt)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hq_box.1]) (sub_nonpos.mpr hv_le)
    linarith

/-- Structural 4-set partition of a homotopic distribution (Section 3, `algorithm.tex`):
for `p = homotopy succ pHat δ v`, there is at most one incomplete state `sPivot` such that
every other state `t ≠ sPivot` satisfies either `p t = pHat t + δ`, `p t = 1`, `p t = pHat t - δ`,
or `p t = 0`. -/
theorem homotopy_structure {succ : Finset S} {pHat : S → ℝ} {δ : ℝ} (v : S → ℝ)
    (hδ : 0 ≤ δ) (hpHat_nn : ∀ t, 0 ≤ pHat t) (hpHat_sum : ∑ t : S, pHat t = 1)
    (hpHat_supp : ∀ t, t ∉ succ → pHat t = 0) :
    ∃ sPivot : S, ∀ t : S, t ≠ sPivot →
      let p := homotopy succ pHat δ v
      p t = pHat t + δ ∨ p t = 1 ∨ p t = pHat t - δ ∨ p t = 0 := by
  classical
  have := valGe_total v; have := valGe_trans v; have := valGe_antisymm v
  set L := sortedSucc succ v
  have hL_nd : L.Nodup := succ.sort_nodup (valGe v)
  have hL_mem : ∀ t, t ∈ L ↔ t ∈ succ := fun t ↦ succ.mem_sort (valGe v)
  by_cases h0 : L.length = 0
  · exfalso
    have hemp : succ = ∅ := by
      ext t; simp only [Finset.notMem_empty, iff_false]
      intro ht
      have hmem := (hL_mem t).mpr ht
      have hlen : L = [] := List.length_eq_zero_iff.mp h0
      rw [hlen] at hmem
      exact List.not_mem_nil hmem
    have hsum0 : ∑ t : S, pHat t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hpHat_supp t (by simp [hemp])
    linarith
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    let ord : ℕ → S := fun i ↦ L.getD i (L.head (List.length_pos_iff.mp hpos))
    have hspec := homotopyLoop_spec (pHat := pHat) (δ := δ) hL_nd hL_mem hpos
      0 (L.length - 1) pHat (by omega) (by omega)
      ⟨hpHat_nn, hpHat_sum, hpHat_supp, fun t ↦ by simpa using hδ⟩
      (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) (fun _ hgt hlt ↦ by omega)
    set res := homotopyLoop ord pHat δ 0 (L.length - 1) pHat
    have hp_eq : homotopy succ pHat δ v = res.2 := by
      unfold homotopy; dsimp only; rw [dite_eq_right h0]
    refine ⟨ord res.1, fun t ht ↦ ?_⟩
    rw [hp_eq]
    by_cases htsucc : t ∈ succ
    · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hL_mem t).mpr htsucc)
      have hord : ord i = t := by simpa [ord, List.getD_eq_getElem?_getD, hi] using hget
      have hine : i ≠ res.1 := fun heq ↦ ht (hord ▸ heq ▸ rfl)
      rcases lt_or_gt_of_ne hine with hlt | hgt
      · have h : res.2 (ord i) = lInfUpper pHat δ (ord i) := hspec.2.2.1 i hlt
        rw [hord] at h
        unfold lInfUpper at h
        rcases min_cases (pHat t + δ) (1 : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl (h.trans hm)
        · exact Or.inr (Or.inl (h.trans hm))
      · have h : res.2 (ord i) = lInfLower pHat δ (ord i) := hspec.2.2.2 i hgt hi
        rw [hord] at h
        unfold lInfLower at h
        rcases max_cases (pHat t - δ) (0 : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inr (Or.inr (Or.inl (h.trans hm)))
        · exact Or.inr (Or.inr (Or.inr (h.trans hm)))
    · exact Or.inr (Or.inr (Or.inr (hspec.1.2.2.1 t htsucc)))

/-- Every entry of a homotopic distribution lies in `boundedIntComb X_s (|S|)` where
`X_s = {pHat t | t ∈ S} ∪ {δ, 1}` (`appendix.tex`, Step 1 of Proof of Theorem 1). -/
theorem homotopy_entry_mem_boundedIntComb {succ : Finset S} {pHat : S → ℝ} {δ : ℝ} (v : S → ℝ)
    (hδ : 0 ≤ δ) (hpHat_nn : ∀ t, 0 ≤ pHat t) (hpHat_sum : ∑ t : S, pHat t = 1)
    (hpHat_supp : ∀ t, t ∉ succ → pHat t = 0) (t : S) :
    let Xs : Finset ℝ := (Finset.univ.image pHat) ∪ {δ, 1}
    homotopy succ pHat δ v t ∈ boundedIntComb Xs (Fintype.card S : ℝ) := by
  classical
  intro Xs
  set p := homotopy succ pHat δ v
  obtain ⟨sPivot, hpart⟩ := homotopy_structure v hδ hpHat_nn hpHat_sum hpHat_supp
  have hp_mem := homotopy_mem v hδ hpHat_nn hpHat_sum hpHat_supp
  have hδ_mem : δ ∈ Xs := Finset.mem_union_right _ (by simp)
  have h1_mem : (1 : ℝ) ∈ Xs := Finset.mem_union_right _ (by simp)
  have hpHat_mem : ∀ u : S, pHat u ∈ Xs := fun u ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  -- Helper: any single-term expression with coefficient 0, ±1 is in A(Xs, |S|)
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
    have hne : Nonempty S := ⟨t⟩
    exact_mod_cast Fintype.card_pos (α := S)
  by_cases ht : t = sPivot
  · -- Pivot case: p sPivot = 1 - ∑_{u ≠ sPivot} p u
    rw [ht]
    by_cases hcap : ∃ u : S, u ≠ sPivot ∧ p u = 1
    · rcases hcap with ⟨u, hus, hpu1⟩
      have hps0 : p sPivot = 0 := by
        have hsum := hp_mem.2.1
        have hnn := hp_mem.1
        have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ u)
        have hrest0 : ∑ w ∈ Finset.univ.erase u, p w = 0 := by linarith
        have hs_in : sPivot ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hus.symm, Finset.mem_univ _⟩
        have hle := Finset.single_le_sum (fun w _ ↦ hnn w) hs_in
        linarith [hnn sPivot]
      rw [hps0]
      exact zero_mem_boundedIntComb Xs (by positivity)
    · push Not at hcap
      have hcoeff_each : ∀ u : S, u ≠ sPivot →
          ∃ (e : ℤ) (b : ℤ), (e = 0 ∨ e = 1) ∧ (b = -1 ∨ b = 0 ∨ b = 1) ∧
            (e = 0 → b = 0) ∧
            (u ≠ sPivot → p u = (e : ℝ) * pHat u + (b : ℝ) * δ) := by
        intro u hu
        rcases hpart u hu with h | h | h | h
        · change p u = pHat u + δ at h
          exact ⟨1, 1, Or.inr rfl, Or.inr (Or.inr rfl), fun h0 ↦ by omega,
            fun _ ↦ by rw [h]; norm_num⟩
        · exact (hcap u hu h).elim
        · change p u = pHat u - δ at h
          exact ⟨1, -1, Or.inr rfl, Or.inl rfl, fun h0 ↦ by omega,
            fun _ ↦ by rw [h]; norm_num; ring⟩
        · change p u = 0 at h
          exact ⟨0, 0, Or.inl rfl, Or.inr (Or.inl rfl), fun _ ↦ rfl,
            fun _ ↦ by rw [h]; norm_num⟩
      choose e_u b_u he_u hb_u heb_u hp_u using fun u : S ↦
        if h : u = sPivot then
          ⟨0, 0, Or.inl rfl, Or.inr (Or.inl rfl), fun _ ↦ rfl, fun hne ↦ (hne h).elim⟩
        else hcoeff_each u h
      have hps_eq :
          p sPivot =
            (∑ u : S, ((if u = sPivot then (1 : ℤ) else 1 - e_u u : ℤ) : ℝ) * pHat u) +
              ((-(∑ u ∈ Finset.univ.erase sPivot, b_u u) : ℤ) : ℝ) * δ := by
        have hsum_p := hp_mem.2.1
        rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ sPivot)] at hsum_p
        have hsum_sub :
            ∑ u ∈ Finset.univ.erase sPivot, p u =
              ∑ u ∈ Finset.univ.erase sPivot, ((e_u u : ℝ) * pHat u + (b_u u : ℝ) * δ) := by
          refine Finset.sum_congr rfl fun u hu ↦ hp_u u (Finset.mem_erase.mp hu).1
        rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_sub
        have hsum_pHat :
            (1 : ℝ) = pHat sPivot + ∑ u ∈ Finset.univ.erase sPivot, pHat u := by
          rw [Finset.add_sum_erase Finset.univ pHat (Finset.mem_univ sPivot), hpHat_sum]
        have hsum_split :
            ∑ u : S, ((if u = sPivot then (1 : ℤ) else 1 - e_u u : ℤ) : ℝ) * pHat u =
              pHat sPivot +
                ∑ u ∈ Finset.univ.erase sPivot, ((1 : ℝ) - (e_u u : ℝ)) * pHat u := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sPivot)]
          simp only [↓reduceIte, Int.cast_one, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hne : u ≠ sPivot := (Finset.mem_erase.mp hu).1
          simp [hne]
        rw [hsum_split]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Int.cast_neg, Int.cast_sum, neg_mul]
        linarith
      let coeffP (x : ℝ) : ℤ :=
        ∑ u ∈ Finset.univ.filter (fun u : S ↦ pHat u = x),
          (if u = sPivot then (1 : ℤ) else 1 - e_u u)
      let coeffδ : ℤ := -(∑ u ∈ Finset.univ.erase sPivot, b_u u)
      let f : ℝ → ℤ := fun x ↦ coeffP x + (if x = δ then coeffδ else 0)
      have hterm_le : ∀ u : S,
          |(if u = sPivot then (1 : ℤ) else 1 - e_u u)| +
            |(if u = sPivot then (0 : ℤ) else b_u u)| ≤ 1 := by
        intro u
        by_cases hu : u = sPivot
        · simp [hu]
        · simp only [hu, ↓reduceIte]
          rcases he_u u with he0 | he1
          · rw [he0, heb_u u he0]; norm_num
          · rw [he1]; rcases hb_u u with hb | hb | hb <;> rw [hb] <;> norm_num
      have hf_bound : ∀ x ∈ Xs, |(f x : ℝ)| ≤ (Fintype.card S : ℝ) := by
        intro x _
        dsimp [f]
        have h1 : |coeffP x| ≤ ∑ u : S, |(if u = sPivot then (1 : ℤ) else 1 - e_u u)| := by
          dsimp [coeffP]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ abs_nonneg _)
        have h2 : |(if x = δ then coeffδ else 0)| ≤
            ∑ u : S, |(if u = sPivot then (0 : ℤ) else b_u u)| := by
          split_ifs
          · dsimp [coeffδ]
            rw [abs_neg]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            have hsub : ∑ u ∈ Finset.univ.erase sPivot, |b_u u| =
                ∑ u ∈ Finset.univ.erase sPivot, |(if u = sPivot then (0 : ℤ) else b_u u)| := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp [(Finset.mem_erase.mp hu).1]
            rw [hsub]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ ↦ abs_nonneg _)
          · rw [abs_zero]
            exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have htot : |coeffP x + (if x = δ then coeffδ else 0)| ≤ (Fintype.card S : ℤ) := by
          calc
            |coeffP x + (if x = δ then coeffδ else 0)|
                ≤ |coeffP x| + |(if x = δ then coeffδ else 0)| := abs_add_le _ _
            _ ≤ (∑ u : S, |(if u = sPivot then (1 : ℤ) else 1 - e_u u)|) +
                (∑ u : S, |(if u = sPivot then (0 : ℤ) else b_u u)|) := add_le_add h1 h2
            _ = ∑ u : S, (|(if u = sPivot then (1 : ℤ) else 1 - e_u u)| +
                  |(if u = sPivot then (0 : ℤ) else b_u u)|) := (Finset.sum_add_distrib).symm
            _ ≤ ∑ _u : S, (1 : ℤ) := Finset.sum_le_sum fun u _ ↦ hterm_le u
            _ = (Fintype.card S : ℤ) := by simp
        exact_mod_cast htot
      rw [mem_boundedIntComb_iff]
      refine ⟨f, hf_bound, ?_⟩
      rw [hps_eq]
      have hsum_f :
          ∑ x ∈ Xs, (f x : ℝ) * x =
            (∑ x ∈ Xs, (coeffP x : ℝ) * x) + (coeffδ : ℝ) * δ := by
        have hrew :
            ∑ x ∈ Xs, (f x : ℝ) * x =
              ∑ x ∈ Xs, ((coeffP x : ℝ) * x + ((if x = δ then coeffδ else 0 : ℤ) : ℝ) * x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [f, add_mul]
        rw [hrew, Finset.sum_add_distrib]
        congr 1
        have hδ_sum :
            ∑ x ∈ Xs, ((if x = δ then coeffδ else 0 : ℤ) : ℝ) * x =
              ∑ x ∈ Xs, (if x = δ then (coeffδ : ℝ) * x else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
        rw [hδ_sum, Finset.sum_ite_eq' Xs δ (fun x ↦ (coeffδ : ℝ) * x), ite_eq_left hδ_mem]
      rw [hsum_f]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Xs)
        (g := pHat) (f := fun u : S ↦
          ((if u = sPivot then (1 : ℤ) else 1 - e_u u : ℤ) : ℝ) * pHat u)
        (fun u _ ↦ hpHat_mem u)
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [coeffP]
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(Finset.mem_filter.mp hu).2]
  · -- Non-pivot case: p t is one of pHat t + δ, 1, pHat t - δ, 0
    rw [mem_boundedIntComb_iff]
    rcases hpart t ht with h | h | h | h
    · -- p t = pHat t + δ
      change p t = pHat t + δ at h
      by_cases hpd : pHat t = δ
      · refine ⟨fun x ↦ if x = δ then 2 else 0, fun x _ ↦ ?_, ?_⟩
        · dsimp only
          split_ifs
          · have hcard2 : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by
              have h2 : 2 ≤ Fintype.card S :=
                Fintype.one_lt_card_iff.mpr ⟨t, sPivot, ht⟩
              exact_mod_cast h2
            simpa using hcard2
          · simp
        · rw [h, hpd]; simp [hδ_mem]; ring
      · refine ⟨fun x ↦ if x = pHat t then 1 else if x = δ then 1 else 0, fun x _ ↦ ?_, ?_⟩
        · dsimp only; split_ifs <;> simp [hcard_ge_one]
        · have hsum :
              ∑ x ∈ Xs, ((if x = pHat t then (1 : ℤ) else if x = δ then 1 else 0 : ℤ) : ℝ) * x =
                ∑ x ∈ Xs, ((if x = pHat t then (1 : ℝ) else 0) * x +
                  (if x = δ then (1 : ℝ) else 0) * x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases h1 : x = pHat t
            · subst h1; simp [hpd]
            · by_cases h2 : x = δ
              · subst h2; simp [h1]
              · simp [h1, h2]
          rw [h, hsum, Finset.sum_add_distrib]
          simp [hpHat_mem t, hδ_mem]
    · -- p t = 1
      change p t = 1 at h
      refine ⟨fun x ↦ if x = 1 then 1 else 0, fun x _ ↦ ?_, ?_⟩
      · dsimp only; split_ifs <;> simp [hcard_ge_one]
      · rw [h]; simp [h1_mem]
    · -- p t = pHat t - δ
      change p t = pHat t - δ at h
      by_cases hpd : pHat t = δ
      · rw [h, hpd, sub_self, ← mem_boundedIntComb_iff]
        exact zero_mem_boundedIntComb Xs (by positivity)
      · refine ⟨fun x ↦ if x = pHat t then 1 else if x = δ then -1 else 0, fun x _ ↦ ?_, ?_⟩
        · dsimp only; split_ifs <;> simp [hcard_ge_one]
        · have hsum :
              ∑ x ∈ Xs, ((if x = pHat t then (1 : ℤ) else if x = δ then -1 else 0 : ℤ) : ℝ) * x =
                ∑ x ∈ Xs, ((if x = pHat t then (1 : ℝ) else 0) * x -
                  (if x = δ then (1 : ℝ) else 0) * x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases h1 : x = pHat t
            · subst h1; simp [hpd]
            · by_cases h2 : x = δ
              · subst h2; simp [h1]
              · simp [h1, h2]
          rw [h, hsum, Finset.sum_sub_distrib]
          simp [hpHat_mem t, hδ_mem]
    · -- p t = 0
      change p t = 0 at h
      rw [h, ← mem_boundedIntComb_iff]
      exact zero_mem_boundedIntComb Xs (by positivity)

/-- Every discrepancy `p₁ t - p₂ t` between two homotopic distributions for the same state lies
in `boundedIntComb X_s (2 * |S|)` (`appendix.tex`, Step 1 of Proof of Theorem 1). -/
theorem homotopy_sub_mem_boundedIntComb {succ : Finset S} {pHat : S → ℝ} {δ : ℝ}
    (v₁ v₂ : S → ℝ) (hδ : 0 ≤ δ) (hpHat_nn : ∀ t, 0 ≤ pHat t) (hpHat_sum : ∑ t : S, pHat t = 1)
    (hpHat_supp : ∀ t, t ∉ succ → pHat t = 0) (t : S) :
    let Xs : Finset ℝ := (Finset.univ.image pHat) ∪ {δ, 1}
    homotopy succ pHat δ v₁ t - homotopy succ pHat δ v₂ t ∈
      boundedIntComb Xs (2 * (Fintype.card S : ℝ)) :=
  sub_mem_boundedIntComb
    (homotopy_entry_mem_boundedIntComb v₁ hδ hpHat_nn hpHat_sum hpHat_supp t)
    (homotopy_entry_mem_boundedIntComb v₂ hδ hpHat_nn hpHat_sum hpHat_supp t)

end HomotopyAlgorithm

end Papers.arxiv_2601_23229
