module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.BrownianSeparable
public import PaperLib.Probability.Permuton.Empirical
public import PaperLib.Probability.Permuton.OrderFunction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2605_02298.Defs
public import Papers.arxiv_2605_02298.FractalGrid
public import Papers.arxiv_2605_02298.RelaxedApprox

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.Real

/-!
# Superlinear Approximation Along a Subsequence (Section 4 and Theorem 1.2)

This module formalizes Section 4 (`\label{sec:superlin_approx}`) and Theorem 1.2
(`\label{thm:only_bijections_are_well_approximable}`) — together with its Section 1.2 relaxed
generalization to $D_n'(\mu)$ — from Balázs Maga, *On the approximation of permutons*
(`arXiv:2605.02298v1`), proved under standard Lean axioms:

1. **Base squares above irrational coordinates and eventual nesting**:
   - `baseSquareAt` and `existsUnique_baseSquare_of_notMem_rat` formalize the unique base square
     $Q_n(x) = I_n(x) \times J_n(x)$ of $\pi \in \mathrm{Sym}(n)$ whose horizontal projection
     contains $x \in [0, 1] \setminus \mathbb{Q}$.
   - `IsEventuallyNested` formalizes eventual inclusion $Q_{k + 1}(x) \subseteq Q_k(x)$.
2. **Claim 4.1 (`claim_stab_of_summable_ratio` and `claim_stab`)**:
   - Proves via vertical-strip discrepancy bounds, overhanging/straddling grid-interval counting,
     and the Borel–Cantelli lemma that for any sequence $\nu_k \in \mathrm{Perm}(\pi_k)$ with
     $d_\square(\mu, \nu_k) \le \alpha_k / n_k$, summable $\alpha_k$, and summable mesh ratios
     $n_k / n_{k + 1}$ (in particular $2^k < n_{k + 1} / n_k$), $Q_k(x)$ is eventually nested for
     almost every $x \in [0, 1]$.
3. **Theorem 1.2 and Section 1.2 relaxed generalization**:
   - `only_bijections_are_relaxed_well_approximable` and
     `only_bijections_are_relaxed_well_approximable_isLittleO` prove that if $D_n'(\mu) = o(1 / n)$
     along a strictly increasing subsequence, then $\mu = \mu_f$ for an almost-everywhere defined
     measure-preserving bijection $f : \mathbb{R} \to \mathbb{R}$ mapping $[0, 1]$ into $[0, 1]$.
   - `only_bijections_are_well_approximable` and `only_bijections_are_well_approximable_isLittleO`
     deduce Theorem 1.2 for $D_n(\mu) = o(1 / n)$ immediately from $D_n'(\mu) \le D_n(\mu)$.

## Main declarations

* `Papers.«arxiv-2605.02298».baseSquareAt`,
  `Papers.«arxiv-2605.02298».clampedGridIndex_eq_of_mem_gridInterval`,
  `Papers.«arxiv-2605.02298».baseSquareAt_eq_of_mem_gridInterval`,
  `Papers.«arxiv-2605.02298».existsUnique_baseSquare_of_notMem_rat`.
* `Papers.«arxiv-2605.02298».IsEventuallyNested`,
  `Papers.«arxiv-2605.02298».claim_stab_of_summable_ratio`,
  `Papers.«arxiv-2605.02298».claim_stab`.
* `Papers.«arxiv-2605.02298».only_bijections_are_relaxed_well_approximable`,
  `Papers.«arxiv-2605.02298».only_bijections_are_relaxed_well_approximable_isLittleO`,
  `Papers.«arxiv-2605.02298».only_bijections_are_well_approximable`,
  `Papers.«arxiv-2605.02298».only_bijections_are_well_approximable_isLittleO`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Asymptotics BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Base Squares `Q_n(x)` Above Irrational Points and Eventual Nesting -/

/-- Base square `Q_n(x) = [i / n, (i + 1) / n] × [π(i) / n, (π(i) + 1) / n]` of
`π : Equiv.Perm (Fin n)` whose horizontal grid interval contains `x ∈ [0, 1]` (`n > 0`). -/
def baseSquareAt (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Fin n)) (x : ℝ) : Set (ℝ × ℝ) :=
  ProbabilityTheory.empiricalCell n (clampedGridIndex n hn x) (π (clampedGridIndex n hn x))

/-- Definitional unfolding of `baseSquareAt`. -/
theorem baseSquareAt_def (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Fin n)) (x : ℝ) :
    baseSquareAt n hn π x =
      ProbabilityTheory.empiricalCell n (clampedGridIndex n hn x)
        (π (clampedGridIndex n hn x)) := by rfl

private lemma mem_Ioo_of_mem_gridInterval_notMem_rat {n : ℕ} {i : Fin n} {x : ℝ}
    (hx_mem : x ∈ gridInterval n i) (hx_nrat : x ∉ Set.range (Rat.cast : ℚ → ℝ)) :
    x ∈ Set.Ioo ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)) := by
  rw [mem_gridInterval_iff] at hx_mem
  refine ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ hx_nrat ?_, lt_of_le_of_ne hx_mem.2 fun h ↦ hx_nrat ?_⟩
  · exact ⟨(i.1 : ℚ) / (n : ℚ), by push_cast; exact h⟩
  · exact ⟨((i.1 : ℚ) + 1) / (n : ℚ), by push_cast; exact h.symm⟩

private lemma gridInterval_eq_of_notMem_rat {n : ℕ} (hn : 0 < n) {i j : Fin n} {x : ℝ}
    (hxi : x ∈ gridInterval n i) (hxj : x ∈ gridInterval n j)
    (hx_nrat : x ∉ Set.range (Rat.cast : ℚ → ℝ)) : i = j := by
  let _ : NeZero n := ⟨hn.ne'⟩
  by_contra hij
  exact Set.disjoint_left.mp (disjoint_Ioo_grid hij)
    (mem_Ioo_of_mem_gridInterval_notMem_rat hxi hx_nrat)
    (mem_Ioo_of_mem_gridInterval_notMem_rat hxj hx_nrat)

/-- For irrational `x` belonging to `gridInterval n i`, `clampedGridIndex n hn x = i`. -/
theorem clampedGridIndex_eq_of_mem_gridInterval {n : ℕ} (hn : 0 < n) {i : Fin n} {x : ℝ}
    (hx_mem : x ∈ gridInterval n i) (hx_nrat : x ∉ Set.range (Rat.cast : ℚ → ℝ)) :
    clampedGridIndex n hn x = i :=
  gridInterval_eq_of_notMem_rat hn
    (mem_gridInterval_clampedGridIndex hn (gridInterval_subset_Icc_zero_one n i hx_mem))
    hx_mem hx_nrat

/-- For irrational `x ∈ gridInterval n i`, `baseSquareAt n hn π x` equals
`empiricalCell n i (π i)`. -/
theorem baseSquareAt_eq_of_mem_gridInterval {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {i : Fin n} {x : ℝ} (hx_mem : x ∈ gridInterval n i)
    (hx_nrat : x ∉ Set.range (Rat.cast : ℚ → ℝ)) :
    baseSquareAt n hn π x = ProbabilityTheory.empiricalCell n i (π i) := by
  rw [baseSquareAt_def, clampedGridIndex_eq_of_mem_gridInterval hn hx_mem hx_nrat]

/-- For every irrational `x ∈ [0, 1] \ ℚ`, `baseSquareAt n hn π x` is the unique base square of
`π` whose horizontal projection contains `x`. -/
theorem existsUnique_baseSquare_of_notMem_rat {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃! Q : Set (ℝ × ℝ),
      (∃ i : Fin n, Q = ProbabilityTheory.empiricalCell n i (π i)) ∧
        ∃ y : ℝ, (x, y) ∈ Q := by
  refine ⟨baseSquareAt n hn π x, ⟨⟨clampedGridIndex n hn x, rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := gridInterval_nonempty n (π (clampedGridIndex n hn x))
    refine ⟨y, ?_⟩
    rw [baseSquareAt_def, ProbabilityTheory.empiricalCell_def]
    exact ⟨mem_gridInterval_clampedGridIndex hn hx.1, hy⟩
  · rintro Q ⟨⟨i, rfl⟩, y, hxy⟩
    rw [ProbabilityTheory.empiricalCell_def] at hxy
    exact (baseSquareAt_eq_of_mem_gridInterval hn π hxy.1 hx.2).symm

/-- A sequence of planar sets `Q : ℕ → Set (ℝ × ℝ)` is **eventually nested** when
`Q (k + 1) ⊆ Q k` for all sufficiently large `k`. -/
def IsEventuallyNested (Q : ℕ → Set (ℝ × ℝ)) : Prop :=
  ∀ᶠ k in atTop, Q (k + 1) ⊆ Q k

/-- Definitional unfolding of `IsEventuallyNested`. -/
theorem isEventuallyNested_def (Q : ℕ → Set (ℝ × ℝ)) :
    IsEventuallyNested Q ↔ ∀ᶠ k in atTop, Q (k + 1) ⊆ Q k := Iff.rfl

@[simp, grind =]
theorem isEventuallyNested_iff {Q : ℕ → Set (ℝ × ℝ)} :
    IsEventuallyNested Q ↔ ∀ᶠ k in atTop, Q (k + 1) ⊆ Q k := Iff.rfl

/-! ### 2. Claim 4.1 (`claim_stab`): Almost-Everywhere Eventual Nesting -/

private lemma unitUniformMeasure_gridInterval {n : ℕ} [NeZero n] (j : Fin n) :
    ProbabilityTheory.unitUniformMeasure (gridInterval n j) = ENNReal.ofReal (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [ProbabilityTheory.unitUniformMeasure_def,
    Measure.restrict_apply (by rw [gridInterval_def]; exact measurableSet_Icc),
    Set.inter_eq_left.mpr (gridInterval_subset_Icc_zero_one n j),
    gridInterval_def, Real.volume_Icc]
  congr 1
  field_simp [hn_pos.ne']
  ring

private lemma badStep_measure_le (μ : ProbabilityTheory.Permuton)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hle : n₁ ≤ n₂)
    (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂))
    {ν₁ ν₂ : ProbabilityTheory.Permuton}
    (hν₁ : ν₁ ∈ PermFamily π₁)
    (hν₂ : ν₂ ∈ PermFamily π₂)
    {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂)
    (herr₁ : rectDist μ.toMeasure ν₁.toMeasure ≤ α₁ / (n₁ : ℝ))
    (herr₂ : rectDist μ.toMeasure ν₂.toMeasure ≤ α₂ / (n₂ : ℝ)) :
    ProbabilityTheory.unitUniformMeasure
        {x : ℝ | ¬ (baseSquareAt n₂ hn₂ π₂ x ⊆ baseSquareAt n₁ hn₁ π₁ x)} ≤
      ENNReal.ofReal (4 * ((n₁ : ℝ) / (n₂ : ℝ)) + 2 * α₁ + 2 * α₂) := by
  classical
  let _ : NeZero n₁ := ⟨Nat.ne_zero_of_lt hn₁⟩
  let _ : NeZero n₂ := ⟨Nat.ne_zero_of_lt hn₂⟩
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  let bad : Set ℝ := {x : ℝ | ¬ (baseSquareAt n₂ hn₂ π₂ x ⊆ baseSquareAt n₁ hn₁ π₁ x)}
  let goodDom : Set ℝ := Set.Icc (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ)
  have hcompl_null : ProbabilityTheory.unitUniformMeasure goodDomᶜ = 0 := by
    have hsub : goodDomᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦ by
      by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
      · exact Or.inr (by_contra fun hnr ↦ hx ⟨hx01, hnr⟩)
      · exact Or.inl hx01
    refine measure_mono_null hsub (measure_union_null_iff.mpr ⟨?_, ?_⟩)
    · exact ae_iff.mp ProbabilityTheory.ae_mem_Icc_unitUniformMeasure
    · exact Set.Countable.measure_zero (Set.countable_range _) _
  have hcov_all : bad ⊆ goodDomᶜ ∪ ⋃ i : Fin n₁, (bad ∩ (gridInterval n₁ i \
      Set.range (Rat.cast : ℚ → ℝ))) := fun x hx ↦ by
    by_cases hxg : x ∈ goodDom
    · exact Or.inr (Set.mem_iUnion.mpr ⟨clampedGridIndex n₁ hn₁ x, hx,
        mem_gridInterval_clampedGridIndex hn₁ hxg.1, hxg.2⟩)
    · exact Or.inl hxg
  have hcell_bd : ∀ i : Fin n₁,
      ProbabilityTheory.unitUniformMeasure
          (bad ∩ (gridInterval n₁ i \ Set.range (Rat.cast : ℚ → ℝ))) ≤
        ENNReal.ofReal (4 / (n₂ : ℝ) + 2 * (α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ))) := fun i ↦ by
    let I₁ := gridInterval n₁ i
    let c₀ : ℝ := ((π₁ i : ℕ) : ℝ) / (n₁ : ℝ)
    let c₁ : ℝ := (((π₁ i : ℕ) : ℝ) + 1) / (n₁ : ℝ)
    let R₁ : Set (ℝ × ℝ) := I₁ ×ˢ Set.Icc 0 c₀
    let R₂ : Set (ℝ × ℝ) := I₁ ×ˢ Set.Icc c₁ 1
    have hc₀_01 : c₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn₁_pos).mpr (by exact_mod_cast (π₁ i).isLt.le)⟩
    have hc₁_01 : c₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn₁_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (π₁ i).isLt)⟩
    have ha_01 : ((i : ℝ) / (n₁ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn₁_pos).mpr (by exact_mod_cast i.isLt.le)⟩
    have hb_01 : (((i : ℝ) + 1) / (n₁ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn₁_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩
    have hab : (i : ℝ) / (n₁ : ℝ) ≤ ((i : ℝ) + 1) / (n₁ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn₁_pos.le
    obtain ⟨hz₁, hz₂⟩ := permFamily_real_below_above_eq_zero hν₁ i
    have hμR₁ : μ.toMeasure.real R₁ ≤ α₁ / (n₁ : ℝ) := by
      have h := abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν₁.toMeasure
        ha_01 hb_01 ⟨le_rfl, zero_le_one⟩ hc₀_01 hab hc₀_01.1
      change |μ.toMeasure.real R₁ - ν₁.toMeasure.real R₁| ≤ _ at h
      rw [hz₁, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h.trans herr₁
    have hμR₂ : μ.toMeasure.real R₂ ≤ α₁ / (n₁ : ℝ) := by
      have h := abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν₁.toMeasure
        ha_01 hb_01 hc₁_01 ⟨zero_le_one, le_rfl⟩ hab hc₁_01.2
      change |μ.toMeasure.real R₂ - ν₁.toMeasure.real R₂| ≤ _ at h
      rw [hz₂, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h.trans herr₁
    have hν₂R₁ : ν₂.toMeasure.real R₁ ≤ α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ) := by
      have h := abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν₂.toMeasure
        ha_01 hb_01 ⟨le_rfl, zero_le_one⟩ hc₀_01 hab hc₀_01.1
      change |μ.toMeasure.real R₁ - ν₂.toMeasure.real R₁| ≤ _ at h
      have h' := (abs_sub_le_iff.mp h).2
      linarith [h'.trans herr₂]
    have hν₂R₂ : ν₂.toMeasure.real R₂ ≤ α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ) := by
      have h := abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν₂.toMeasure
        ha_01 hb_01 hc₁_01 ⟨zero_le_one, le_rfl⟩ hab hc₁_01.2
      change |μ.toMeasure.real R₂ - ν₂.toMeasure.real R₂| ≤ _ at h
      have h' := (abs_sub_le_iff.mp h).2
      linarith [h'.trans herr₂]
    let FoL := Finset.univ.filter fun j : Fin n₂ ↦
      ((i : ℝ) / (n₁ : ℝ)) ∈ Set.Ioo ((j : ℝ) / (n₂ : ℝ)) (((j : ℝ) + 1) / (n₂ : ℝ))
    let FoR := Finset.univ.filter fun j : Fin n₂ ↦
      (((i : ℝ) + 1) / (n₁ : ℝ)) ∈ Set.Ioo ((j : ℝ) / (n₂ : ℝ)) (((j : ℝ) + 1) / (n₂ : ℝ))
    let FsL := Finset.univ.filter fun j : Fin n₂ ↦
      c₀ ∈ Set.Ioo (((π₂ j : ℕ) : ℝ) / (n₂ : ℝ)) ((((π₂ j : ℕ) : ℝ) + 1) / (n₂ : ℝ))
    let FsR := Finset.univ.filter fun j : Fin n₂ ↦
      c₁ ∈ Set.Ioo (((π₂ j : ℕ) : ℝ) / (n₂ : ℝ)) ((((π₂ j : ℕ) : ℝ) + 1) / (n₂ : ℝ))
    let FR₁ := Finset.univ.filter fun j : Fin n₂ ↦
      ProbabilityTheory.empiricalCell n₂ j (π₂ j) ⊆ R₁
    let FR₂ := Finset.univ.filter fun j : Fin n₂ ↦
      ProbabilityTheory.empiricalCell n₂ j (π₂ j) ⊆ R₂
    let Fbad := ((FoL ∪ FoR) ∪ (FsL ∪ FsR)) ∪ (FR₁ ∪ FR₂)
    have hsub_bad : bad ∩ (I₁ \ Set.range (Rat.cast : ℚ → ℝ)) ⊆
        ⋃ j ∈ Fbad, gridInterval n₂ j := by
      rintro x ⟨hx_bad, hx_I₁, hx_nrat⟩
      let j := clampedGridIndex n₂ hn₂ x
      have hxj : x ∈ gridInterval n₂ j :=
        mem_gridInterval_clampedGridIndex hn₂ (gridInterval_subset_Icc_zero_one n₁ i hx_I₁)
      refine Set.mem_biUnion ?_ hxj
      by_contra hj_not
      simp only [Finset.mem_coe, Fbad, FoL, FoR, FsL, FsR, FR₁, FR₂, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj_not
      have hx_oo : x ∈ Set.Ioo ((j : ℝ) / (n₂ : ℝ)) (((j : ℝ) + 1) / (n₂ : ℝ)) :=
        mem_Ioo_of_mem_gridInterval_notMem_rat hxj hx_nrat
      have hI_sub : gridInterval n₂ j ⊆ I₁ := by
        rcases Icc_subset_or_disjoint_Ioo_of_notMem hj_not.1.1.1 hj_not.1.1.2 with hsub | hdisj
        · exact hsub
        · exact absurd hx_I₁ (Set.disjoint_left.mp hdisj hx_oo)
      have hQ₁_eq : baseSquareAt n₁ hn₁ π₁ x = ProbabilityTheory.empiricalCell n₁ i (π₁ i) :=
        baseSquareAt_eq_of_mem_gridInterval hn₁ π₁ hx_I₁ hx_nrat
      have hQ₂_eq : baseSquareAt n₂ hn₂ π₂ x = ProbabilityTheory.empiricalCell n₂ j (π₂ j) := rfl
      have hnot_Q : ¬ (ProbabilityTheory.empiricalCell n₂ j (π₂ j) ⊆
          ProbabilityTheory.empiricalCell n₁ i (π₁ i)) := by
        intro hsub
        apply hx_bad
        rw [hQ₁_eq, hQ₂_eq]
        exact hsub
      have hnot_J : ¬ (gridInterval n₂ (π₂ j) ⊆ Set.Icc c₀ c₁) := fun hJ ↦
        hnot_Q (by
          rw [ProbabilityTheory.empiricalCell_def, ProbabilityTheory.empiricalCell_def]
          exact Set.prod_mono hI_sub hJ)
      let u := ((π₂ j : ℕ) : ℝ) / (n₂ : ℝ)
      let v := (((π₂ j : ℕ) : ℝ) + 1) / (n₂ : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hv1 : v ≤ 1 := (div_le_one hn₂_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (π₂ j).isLt)
      have hnot_cu_vd : ¬ (c₀ ≤ u ∧ v ≤ c₁) := fun ⟨h1, h2⟩ ↦
        hnot_J (Set.Icc_subset_Icc h1 h2)
      rcases not_and_or.mp hnot_cu_vd with hnc | hnd
      · have hu_lt : u < c₀ := lt_of_not_ge hnc
        have hv_le : v ≤ c₀ := by
          by_contra hvc
          exact hj_not.1.2.1 ⟨hu_lt, lt_of_not_ge hvc⟩
        exact hj_not.2.1 (by
          rw [ProbabilityTheory.empiricalCell_def]
          exact Set.prod_mono hI_sub (Set.Icc_subset_Icc hu0 hv_le))
      · have hc₁_lt : c₁ < v := lt_of_not_ge hnd
        have hc₁_le : c₁ ≤ u := by
          by_contra hcu
          exact hj_not.1.2.2 ⟨lt_of_not_ge hcu, hc₁_lt⟩
        exact hj_not.2.2 (by
          rw [ProbabilityTheory.empiricalCell_def]
          exact Set.prod_mono hI_sub (Set.Icc_subset_Icc hc₁_le hv1))
    have hc4 : ((FoL ∪ FoR) ∪ (FsL ∪ FsR)).card ≤ 4 := by
      have h1 : FoL.card ≤ 1 := card_filter_mem_Ioo_grid_le_one _ Function.injective_id _
      have h2 : FoR.card ≤ 1 := card_filter_mem_Ioo_grid_le_one _ Function.injective_id _
      have h3 : FsL.card ≤ 1 := card_filter_mem_Ioo_grid_le_one π₂ π₂.injective _
      have h4 : FsR.card ≤ 1 := card_filter_mem_Ioo_grid_le_one π₂ π₂.injective _
      calc ((FoL ∪ FoR) ∪ (FsL ∪ FsR)).card
          ≤ (FoL ∪ FoR).card + (FsL ∪ FsR).card := Finset.card_union_le _ _
        _ ≤ (FoL.card + FoR.card) + (FsL.card + FsR.card) :=
            add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ 4 := by omega
    have hFR₁_bd : (FR₁.card : ℝ) * (n₂ : ℝ)⁻¹ ≤ α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ) :=
      (card_empiricalCell_subset_le_measureReal hν₂
        (measurableSet_Icc.prod measurableSet_Icc) FR₁
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)).trans hν₂R₁
    have hFR₂_bd : (FR₂.card : ℝ) * (n₂ : ℝ)⁻¹ ≤ α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ) :=
      (card_empiricalCell_subset_le_measureReal hν₂
        (measurableSet_Icc.prod measurableSet_Icc) FR₂
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)).trans hν₂R₂
    have hcard_nat : Fbad.card ≤ 4 + FR₁.card + FR₂.card := by
      calc Fbad.card
          ≤ ((FoL ∪ FoR) ∪ (FsL ∪ FsR)).card + (FR₁ ∪ FR₂).card := Finset.card_union_le _ _
        _ ≤ 4 + (FR₁.card + FR₂.card) := add_le_add hc4 (Finset.card_union_le _ _)
        _ = 4 + FR₁.card + FR₂.card := by omega
    have hcard_real : (Fbad.card : ℝ) * (n₂ : ℝ)⁻¹ ≤
        4 / (n₂ : ℝ) + 2 * (α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ)) := by
      have hcast : (Fbad.card : ℝ) ≤ 4 + (FR₁.card : ℝ) + (FR₂.card : ℝ) := by
        exact_mod_cast hcard_nat
      have hmul := mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr hn₂_pos.le)
      have hdiv : (4 : ℝ) * (n₂ : ℝ)⁻¹ = 4 / (n₂ : ℝ) := (div_eq_mul_inv 4 _).symm
      linarith
    calc ProbabilityTheory.unitUniformMeasure (bad ∩ (I₁ \ Set.range (Rat.cast : ℚ → ℝ)))
        ≤ ProbabilityTheory.unitUniformMeasure (⋃ j ∈ Fbad, gridInterval n₂ j) :=
          measure_mono hsub_bad
      _ ≤ ∑ j ∈ Fbad, ProbabilityTheory.unitUniformMeasure (gridInterval n₂ j) :=
          measure_biUnion_finset_le Fbad _
      _ = ∑ _j ∈ Fbad, ENNReal.ofReal (n₂ : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun j _ ↦ unitUniformMeasure_gridInterval j
      _ = ENNReal.ofReal ((Fbad.card : ℝ) * (n₂ : ℝ)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (4 / (n₂ : ℝ) + 2 * (α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ))) :=
          ENNReal.ofReal_le_ofReal hcard_real
  have hsum_all :
      ProbabilityTheory.unitUniformMeasure bad ≤
        ∑ _i : Fin n₁,
          ENNReal.ofReal (4 / (n₂ : ℝ) + 2 * (α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ))) := by
    calc ProbabilityTheory.unitUniformMeasure bad
        ≤ ProbabilityTheory.unitUniformMeasure goodDomᶜ +
            ProbabilityTheory.unitUniformMeasure
              (⋃ i : Fin n₁, (bad ∩ (gridInterval n₁ i \ Set.range (Rat.cast : ℚ → ℝ)))) :=
          (measure_mono hcov_all).trans (measure_union_le _ _)
      _ = ProbabilityTheory.unitUniformMeasure
            (⋃ i : Fin n₁, (bad ∩ (gridInterval n₁ i \ Set.range (Rat.cast : ℚ → ℝ)))) := by
          rw [hcompl_null, zero_add]
      _ ≤ ∑ i : Fin n₁, ProbabilityTheory.unitUniformMeasure
            (bad ∩ (gridInterval n₁ i \ Set.range (Rat.cast : ℚ → ℝ))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin n₁,
            ENNReal.ofReal (4 / (n₂ : ℝ) + 2 * (α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hcell_bd i
  refine hsum_all.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn₁_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrat_le : (n₁ : ℝ) / (n₂ : ℝ) ≤ 1 :=
    (div_le_one hn₂_pos).mpr (by exact_mod_cast hle)
  have hid : (n₁ : ℝ) * (4 / (n₂ : ℝ) + 2 * (α₁ / (n₁ : ℝ) + α₂ / (n₂ : ℝ))) =
      4 * ((n₁ : ℝ) / (n₂ : ℝ)) + 2 * α₁ + 2 * ((n₁ : ℝ) / (n₂ : ℝ)) * α₂ := by
    field_simp [hn₁_pos.ne', hn₂_pos.ne']
    ring
  rw [hid]
  nlinarith

/-- **Claim 4.1 (summable-ratio form)**: if `ns` is nondecreasing with `1 ≤ ns k`,
`Summable (fun k ↦ (ns k : ℝ) / (ns (k + 1) : ℝ))`, `Summable α` (`0 ≤ α k`), and
`rectDist μ.toMeasure (ν k).toMeasure ≤ α k / ns k` for `ν k ∈ PermFamily (π k)`, then
`baseSquareAt (ns k) _ (π k) x` is eventually nested for almost every `x ∈ [0, 1]`. -/
theorem claim_stab_of_summable_ratio (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k) (hmono : ∀ k, ns k ≤ ns (k + 1))
    (hratio : Summable fun k ↦ (ns k : ℝ) / (ns (k + 1) : ℝ))
    {α : ℕ → ℝ} (hα_nonneg : ∀ k, 0 ≤ α k) (hα_sum : Summable α)
    (π : ∀ k, Equiv.Perm (Fin (ns k)))
    (ν : ℕ → ProbabilityTheory.Permuton)
    (hν : ∀ k, ν k ∈ PermFamily (π k))
    (herr : ∀ k, rectDist μ.toMeasure (ν k).toMeasure ≤ α k / (ns k : ℝ)) :
    ∀ᵐ x ∂ProbabilityTheory.unitUniformMeasure,
      IsEventuallyNested (fun k ↦ baseSquareAt (ns k) (hns k) (π k) x) := by
  let g : ℕ → ℝ := fun k ↦ 4 * ((ns k : ℝ) / (ns (k + 1) : ℝ)) + 2 * α k + 2 * α (k + 1)
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by
    have := hα_nonneg k; have := hα_nonneg (k + 1)
    dsimp [g]; positivity
  have hg_sum : Summable g :=
    ((hratio.mul_left 4).add (hα_sum.mul_left 2)).add
      (((summable_nat_add_iff 1).mpr hα_sum).mul_left 2)
  let bad : ℕ → Set ℝ := fun k ↦
    {x : ℝ | ¬ (baseSquareAt (ns (k + 1)) (hns (k + 1)) (π (k + 1)) x ⊆
      baseSquareAt (ns k) (hns k) (π k) x)}
  have hstep : ∀ k, ProbabilityTheory.unitUniformMeasure (bad k) ≤ ENNReal.ofReal (g k) :=
    fun k ↦ badStep_measure_le μ (hns k) (hns (k + 1)) (hmono k) (π k) (π (k + 1))
      (hν k) (hν (k + 1)) (hα_nonneg (k + 1)) (herr k) (herr (k + 1))
  have htsum_ne_top : (∑' k, ProbabilityTheory.unitUniformMeasure (bad k)) ≠ ⊤ := by
    refine ((tsum_le_tsum hstep).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with x hx
  rw [isEventuallyNested_iff]
  exact hx.mono fun k hk ↦ not_not.mp hk

/-- **Claim 4.1 (`\label{claim:stab}`)**: under superexponential mesh growth
`2 ^ k < ns (k + 1) / ns k` and summable error weights `α`, the base squares
`baseSquareAt (ns k) _ (π k) x` are eventually nested for almost every `x ∈ [0, 1]`. -/
theorem claim_stab (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (hgrowth : ∀ k, (2 : ℝ) ^ k < (ns (k + 1) : ℝ) / (ns k : ℝ))
    {α : ℕ → ℝ} (hα_nonneg : ∀ k, 0 ≤ α k) (hα_sum : Summable α)
    (π : ∀ k, Equiv.Perm (Fin (ns k)))
    (ν : ℕ → ProbabilityTheory.Permuton)
    (hν : ∀ k, ν k ∈ PermFamily (π k))
    (herr : ∀ k, rectDist μ.toMeasure (ν k).toMeasure ≤ α k / (ns k : ℝ)) :
    ∀ᵐ x ∂ProbabilityTheory.unitUniformMeasure,
      IsEventuallyNested (fun k ↦ baseSquareAt (ns k) (hns k) (π k) x) := by
  have hmono : ∀ k, ns k ≤ ns (k + 1) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (hns k)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hlt := hpow.trans_lt (hgrowth k)
    have hcast : (ns k : ℝ) < (ns (k + 1) : ℝ) := (one_lt_div hk_pos).mp hlt
    exact (Nat.cast_lt.mp hcast).le
  have hratio : Summable fun k ↦ (ns k : ℝ) / (ns (k + 1) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) summable_geometric_two
    have hk_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (hns k)
    have hk1_pos : (0 : ℝ) < (ns (k + 1) : ℝ) := Nat.cast_pos.mpr (hns (k + 1))
    have hg := (lt_div_iff₀ hk_pos).mp (hgrowth k)
    rw [one_div_pow, div_le_div_iff₀ hk1_pos (by positivity)]
    linarith
  exact claim_stab_of_summable_ratio μ hns hmono hratio hα_nonneg hα_sum π ν hν herr

/-! ### 3. Limit Bijection Construction, Portmanteau Theorem, and Theorem 1.2 -/

private lemma measurable_clampedGridIndex_on_Icc (n : ℕ) (hn : 0 < n) :
    Measurable (fun x : ℝ ↦
      if x ∈ Set.Icc (0 : ℝ) 1 then clampedGridIndex n hn x else ⟨0, hn⟩) := by
  let g : ℝ → Fin n := fun x ↦
    if x ∈ Set.Icc (0 : ℝ) 1 then clampedGridIndex n hn x else ⟨0, hn⟩
  change Measurable g
  intro s _
  have hpre : g ⁻¹' s = ⋃ q ∈ s, g ⁻¹' {q} := by ext x; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun q _ ↦ ?_
  let ratSet : Set ℝ := Set.range (Rat.cast : ℚ → ℝ)
  let D₁ : Set ℝ := Set.Icc (0 : ℝ) 1 \ ratSet
  let D₂ : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ ratSet
  let D₃ : Set ℝ := (Set.Icc (0 : ℝ) 1)ᶜ
  have hsplit : g ⁻¹' {q} =
      (g ⁻¹' {q} ∩ D₁) ∪ (g ⁻¹' {q} ∩ D₂) ∪ (g ⁻¹' {q} ∩ D₃) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, D₁, D₂, D₃, Set.mem_sdiff, Set.mem_compl_iff]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · by_cases hr : x ∈ ratSet <;> tauto
    · tauto
  rw [hsplit]
  refine ((MeasurableSet.union ?_ ?_).union ?_)
  · have hD₁_eq : g ⁻¹' {q} ∩ D₁ = gridInterval n q \ ratSet := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, D₁, Set.mem_sdiff]
      refine ⟨fun ⟨hgx, hx01, hnr⟩ ↦ ?_, fun ⟨hxq, hnr⟩ ↦ ?_⟩
      · have hg_eq : g x = clampedGridIndex n hn x :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx01 hnot
        rw [hg_eq] at hgx
        rw [← hgx]
        exact ⟨mem_gridInterval_clampedGridIndex hn hx01, hnr⟩
      · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := gridInterval_subset_Icc_zero_one n q hxq
        have hg_eq : g x = clampedGridIndex n hn x :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx01 hnot
        exact ⟨hg_eq.trans (clampedGridIndex_eq_of_mem_gridInterval hn hxq hnr), hx01, hnr⟩
    rw [hD₁_eq, gridInterval_def]
    exact measurableSet_Icc.diff (Set.countable_range _).measurableSet
  · exact ((Set.countable_range (Rat.cast : ℚ → ℝ)).mono
      (Set.inter_subset_right.trans Set.inter_subset_right)).measurableSet
  · have hD₃_eq : g ⁻¹' {q} ∩ D₃ = if (⟨0, hn⟩ : Fin n) = q then D₃ else ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, D₃,
        Set.mem_compl_iff]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [hx]
      · have hg_eq : g x = ⟨0, hn⟩ := ite_eq_right_iff.mpr fun h ↦ absurd h hx
        rw [hg_eq]
        split_ifs with h0q <;> simp [hx, h0q]
    rw [hD₃_eq]
    split_ifs
    · exact measurableSet_Icc.compl
    · exact MeasurableSet.empty

private def stepYLeft (ns : ℕ → ℕ) (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) (r : ℕ) (x : ℝ) : ℝ :=
  ((π r (clampedGridIndex (ns r) (hns r) x) : ℕ) : ℝ) / (ns r : ℝ)

private lemma measurable_stepYLeft_on_Icc (ns : ℕ → ℕ) (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) (r : ℕ) :
    Measurable (fun x : ℝ ↦
      if x ∈ Set.Icc (0 : ℝ) 1 then stepYLeft ns hns π r x else 0) := by
  let g : ℝ → Fin (ns r) := fun x ↦
    if x ∈ Set.Icc (0 : ℝ) 1 then clampedGridIndex (ns r) (hns r) x else ⟨0, hns r⟩
  have hm_val : Measurable (fun x : ℝ ↦ ((π r (g x) : ℕ) : ℝ) / (ns r : ℝ)) :=
    ((measurable_of_countable (fun i : Fin (ns r) ↦ ((π r i : ℕ) : ℝ))).comp
      (measurable_clampedGridIndex_on_Icc (ns r) (hns r))).div_const (ns r : ℝ)
  have heq : (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then stepYLeft ns hns π r x else 0) =
      fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((π r (g x) : ℕ) : ℝ) / (ns r : ℝ) else 0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hg : g x = clampedGridIndex (ns r) (hns r) x :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
      simp [hx, stepYLeft, hg]
    · simp [hx]
  rw [heq]
  exact Measurable.ite measurableSet_Icc hm_val measurable_const

private lemma stepYLeft_mem_Icc (ns : ℕ → ℕ) (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) (r : ℕ) (x : ℝ) :
    stepYLeft ns hns π r x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (ns r : ℝ) := Nat.cast_pos.mpr (hns r)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
  exact_mod_cast (π r (clampedGridIndex (ns r) (hns r) x)).isLt.le

private def nestedLimitFun (ns : ℕ → ℕ) (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then
    ⨆ m : ℕ, ⨅ j : ℕ, stepYLeft ns hns π (m + j) x
  else 0

private lemma measurable_nestedLimitFun (ns : ℕ → ℕ) (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) :
    Measurable (nestedLimitFun ns hns π) := by
  have heq : nestedLimitFun ns hns π = fun x : ℝ ↦
      if x ∈ Set.Icc (0 : ℝ) 1 then
        ⨆ m : ℕ, ⨅ j : ℕ,
          (if x ∈ Set.Icc (0 : ℝ) 1 then stepYLeft ns hns π (m + j) x else 0)
      else 0 := by
    ext x
    dsimp [nestedLimitFun]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq]
  exact Measurable.ite measurableSet_Icc
    (Measurable.iSup fun m ↦ Measurable.iInf fun j ↦
      measurable_stepYLeft_on_Icc ns hns π (m + j))
    measurable_const

private lemma nestedLimitFun_mem_Icc (ns : ℕ → ℕ) (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) (x : ℝ) :
    nestedLimitFun ns hns π x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [nestedLimitFun]
  split_ifs with hx
  · have hbdd_lo : ∀ m : ℕ, BddBelow (Set.range fun j : ℕ ↦ stepYLeft ns hns π (m + j) x) :=
      fun m ↦ ⟨0, by rintro _ ⟨j, rfl⟩; exact (stepYLeft_mem_Icc ns hns π (m + j) x).1⟩
    have hinf_01 : ∀ m : ℕ, (⨅ j : ℕ, stepYLeft ns hns π (m + j) x) ∈ Set.Icc (0 : ℝ) 1 :=
      fun m ↦ ⟨le_ciInf fun j ↦ (stepYLeft_mem_Icc ns hns π (m + j) x).1,
        (ciInf_le (hbdd_lo m) 0).trans (stepYLeft_mem_Icc ns hns π (m + 0) x).2⟩
    have hbdd_hi : BddAbove (Set.range fun m : ℕ ↦ ⨅ j : ℕ, stepYLeft ns hns π (m + j) x) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact (hinf_01 m).2⟩
    exact ⟨(hinf_01 0).1.trans (le_ciSup hbdd_hi 0), ciSup_le fun m ↦ (hinf_01 m).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma mem_baseSquareAt_nestedLimitFun {ns : ℕ → ℕ} (hns : ∀ r, 1 ≤ ns r)
    (π : ∀ r, Equiv.Perm (Fin (ns r))) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {M : ℕ}
    (hnest : ∀ t ≥ M, baseSquareAt (ns (t + 1)) (hns (t + 1)) (π (t + 1)) x ⊆
      baseSquareAt (ns t) (hns t) (π t) x) :
    ∀ t ≥ M,
      nestedLimitFun ns hns π x ∈
          gridInterval (ns t) (π t (clampedGridIndex (ns t) (hns t) x)) ∧
        (x, nestedLimitFun ns hns π x) ∈ baseSquareAt (ns t) (hns t) (π t) x := by
  let yL : ℕ → ℝ := fun r ↦ stepYLeft ns hns π r x
  let yR : ℕ → ℝ := fun r ↦ (((π r (clampedGridIndex (ns r) (hns r) x) : ℕ) : ℝ) + 1) / (ns r : ℝ)
  have hy_le : ∀ r, yL r ≤ yR r := fun r ↦
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hstep_J : ∀ t ≥ M, yL t ≤ yL (t + 1) ∧ yR (t + 1) ≤ yR t := fun t ht ↦ by
    have hsub := hnest t ht
    rw [baseSquareAt_def, baseSquareAt_def, ProbabilityTheory.empiricalCell_def,
      ProbabilityTheory.empiricalCell_def] at hsub
    obtain ⟨u, hu⟩ := gridInterval_nonempty (ns (t + 1))
      (clampedGridIndex (ns (t + 1)) (hns (t + 1)) x)
    rw [gridInterval_def] at hu
    have hL := (@hsub (u, yL (t + 1)) ⟨hu, ⟨le_rfl, hy_le (t + 1)⟩⟩).2.1
    have hR := (@hsub (u, yR (t + 1)) ⟨hu, ⟨hy_le (t + 1), le_rfl⟩⟩).2.2
    exact ⟨hL, hR⟩
  have hadd_J : ∀ m ≥ M, ∀ j : ℕ, yL m ≤ yL (m + j) ∧ yR (m + j) ≤ yR m := by
    intro m hm j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h1, h2⟩ := hstep_J (m + j) (by omega)
      exact ⟨ih.1.trans h1, h2.trans ih.2⟩
  let g : ℕ → ℝ := fun m ↦ ⨅ j : ℕ, yL (m + j)
  have hbdd_lo : ∀ m : ℕ, BddBelow (Set.range fun j : ℕ ↦ yL (m + j)) :=
    fun m ↦ ⟨0, by rintro _ ⟨j, rfl⟩; exact (stepYLeft_mem_Icc ns hns π (m + j) x).1⟩
  have hg_mono : Monotone g := fun m₁ m₂ hm ↦ by
    refine le_ciInf fun j ↦ ?_
    have heq : m₁ + ((m₂ - m₁) + j) = m₂ + j := by omega
    rw [← heq]
    exact ciInf_le (hbdd_lo m₁) ((m₂ - m₁) + j)
  have hg_eq : ∀ m ≥ M, g m = yL m := fun m hm ↦
    le_antisymm (by simpa using ciInf_le (hbdd_lo m) 0)
      (le_ciInf fun j ↦ (hadd_J m hm j).1)
  have hbdd_hi : BddAbove (Set.range g) :=
    ⟨1, by
      rintro _ ⟨m, rfl⟩
      exact (ciInf_le (hbdd_lo m) 0).trans (stepYLeft_mem_Icc ns hns π (m + 0) x).2⟩
  have hf_eq : nestedLimitFun ns hns π x = ⨆ m : ℕ, g m :=
    ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
  intro t ht
  have hf_lo : yL t ≤ nestedLimitFun ns hns π x := by
    rw [hf_eq, ← hg_eq t ht]
    exact le_ciSup hbdd_hi t
  have hf_hi : nestedLimitFun ns hns π x ≤ yR t := by
    rw [hf_eq]
    refine ciSup_le fun m ↦ ?_
    rcases le_total m t with hmt | htm
    · exact (hg_mono hmt).trans ((hg_eq t ht).trans_le (hy_le t))
    · rw [hg_eq m (ht.trans htm)]
      have heq : t + (m - t) = m := by omega
      have hR := (hadd_J t ht (m - t)).2
      rw [heq] at hR
      exact (hy_le m).trans hR
  have hJ : nestedLimitFun ns hns π x ∈
      gridInterval (ns t) (π t (clampedGridIndex (ns t) (hns t) x)) := ⟨hf_lo, hf_hi⟩
  refine ⟨hJ, ?_⟩
  rw [baseSquareAt_def, ProbabilityTheory.empiricalCell_def]
  exact ⟨mem_gridInterval_clampedGridIndex (hns t) hx, hJ⟩

private lemma graphMeasure_eq_of_forall_isClosed_le_sub {f : ℝ → ℝ} (hf : Measurable f)
    {μ : ProbabilityTheory.Permuton}
    (hclosed : ∀ F : Set (ℝ × ℝ), IsClosed F →
      ProbabilityTheory.graphMeasure f F ≤ μ.toMeasure F) :
    μ.toMeasure = ProbabilityTheory.graphMeasure f := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.graphMeasure f) :=
    ProbabilityTheory.isProbabilityMeasure_graphMeasure hf
  have hopen : ∀ G : Set (ℝ × ℝ), IsOpen G →
      μ.toMeasure G ≤ ProbabilityTheory.graphMeasure f G := fun G hG ↦ by
    have h1 := hclosed Gᶜ hG.isClosed_compl
    rw [measure_compl hG.measurableSet (measure_ne_top _ _),
      measure_compl hG.measurableSet (measure_ne_top _ _),
      measure_univ, measure_univ] at h1
    exact (ENNReal.sub_le_sub_iff_left (measure_mono (Set.subset_univ G) |>.trans_eq measure_univ)
      ENNReal.one_ne_top).mp h1
  have hclosed_eq : ∀ F : Set (ℝ × ℝ), IsClosed F →
      μ.toMeasure F = ProbabilityTheory.graphMeasure f F := fun F hF ↦ by
    refine le_antisymm ?_ (hclosed F hF)
    obtain ⟨rs, hrs_lim, hrs_prop⟩ :=
      exists_null_frontiers_thickening (ProbabilityTheory.graphMeasure f) F
    have hthick : ∀ n, μ.toMeasure F ≤
        ProbabilityTheory.graphMeasure f (Metric.cthickening (rs n) F) := fun n ↦
      (measure_mono (Metric.self_subset_thickening (hrs_prop n).1 F)).trans
        ((hopen _ Metric.isOpen_thickening).trans
          (measure_mono (Metric.thickening_subset_cthickening (rs n) F)))
    have hlim : Tendsto
        (fun n ↦ ProbabilityTheory.graphMeasure f (Metric.cthickening (rs n) F))
        atTop (𝓝 (ProbabilityTheory.graphMeasure f F)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, by simp, measure_ne_top _ _⟩ hF).comp hrs_lim
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hthick)
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF ↦ hclosed_eq F hF)
    (hclosed_eq Set.univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := ℝ × ℝ), borel_eq_generateFrom_isClosed]

private lemma limit_bijection_of_rapid_subseq (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ} (hns : ∀ r, 1 ≤ ns r)
    (hgrowth : ∀ r, (2 : ℝ) ^ r < (ns (r + 1) : ℝ) / (ns r : ℝ))
    {α : ℕ → ℝ} (hα_nonneg : ∀ r, 0 ≤ α r) (hα_sum : Summable α)
    (π : ∀ r, Equiv.Perm (Fin (ns r)))
    (ν : ℕ → ProbabilityTheory.Permuton)
    (hν : ∀ r, ν r ∈ PermFamily (π r))
    (herr : ∀ r, rectDist μ.toMeasure (ν r).toMeasure ≤ α r / (ns r : ℝ)) :
    ∃ (f : ℝ → ℝ) (hf : ProbabilityTheory.IsAEMeasurePreservingBijection f),
      Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
        μ = ProbabilityTheory.Permuton.ofMeasurePreserving f hf.measurePreserving := by
  have hns_strict : StrictMono ns := strictMono_nat_of_lt_succ fun r ↦ by
    have hr_pos : (0 : ℝ) < (ns r : ℝ) := Nat.cast_pos.mpr (hns r)
    have hlt := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans_lt (hgrowth r)
    exact Nat.cast_lt.mp ((one_lt_div hr_pos).mp hlt)
  have hmesh_tend : Tendsto (fun r : ℕ ↦ 1 / (ns r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hns_strict.tendsto_atTop)
  let f := nestedLimitFun ns hns π
  have hf_meas : Measurable f := measurable_nestedLimitFun ns hns π
  let Q : ℕ → ℝ → Set (ℝ × ℝ) := fun r x ↦ baseSquareAt (ns r) (hns r) (π r) x
  have hmeas_sub : ∀ r : ℕ,
      MeasurableSet (Set.Icc (0 : ℝ) 1 ∩ {x : ℝ | Q (r + 1) x ⊆ Q r x}) := fun r ↦ by
    let p : Fin (ns (r + 1)) × Fin (ns r) → Prop := fun ij ↦
      let _ : NeZero (ns (r + 1)) := ⟨Nat.ne_zero_of_lt (hns (r + 1))⟩
      let _ : NeZero (ns r) := ⟨Nat.ne_zero_of_lt (hns r)⟩
      ProbabilityTheory.empiricalCell (ns (r + 1)) ij.1 (π (r + 1) ij.1) ⊆
        ProbabilityTheory.empiricalCell (ns r) ij.2 (π r ij.2)
    let g₁ : ℝ → Fin (ns (r + 1)) := fun x ↦
      if x ∈ Set.Icc (0 : ℝ) 1 then clampedGridIndex (ns (r + 1)) (hns (r + 1)) x
      else ⟨0, hns (r + 1)⟩
    let g₂ : ℝ → Fin (ns r) := fun x ↦
      if x ∈ Set.Icc (0 : ℝ) 1 then clampedGridIndex (ns r) (hns r) x else ⟨0, hns r⟩
    have hm_pair : Measurable (fun x : ℝ ↦ (g₁ x, g₂ x)) :=
      (measurable_clampedGridIndex_on_Icc _ _).prodMk (measurable_clampedGridIndex_on_Icc _ _)
    have heq : Set.Icc (0 : ℝ) 1 ∩ {x : ℝ | Q (r + 1) x ⊆ Q r x} =
        Set.Icc (0 : ℝ) 1 ∩ ((fun x : ℝ ↦ (g₁ x, g₂ x)) ⁻¹' {ij | p ij}) := by
      ext x
      simp only [Set.mem_inter_iff, mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun ⟨hx, hq⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hp⟩ ↦ ⟨hx, ?_⟩⟩
      · have hg₁ : g₁ x = clampedGridIndex (ns (r + 1)) (hns (r + 1)) x :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
        have hg₂ : g₂ x = clampedGridIndex (ns r) (hns r) x :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
        dsimp [p]
        rw [hg₁, hg₂, ← baseSquareAt_def, ← baseSquareAt_def]
        exact hq
      · have hg₁ : g₁ x = clampedGridIndex (ns (r + 1)) (hns (r + 1)) x :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
        have hg₂ : g₂ x = clampedGridIndex (ns r) (hns r) x :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
        dsimp [p] at hp
        rw [hg₁, hg₂, ← baseSquareAt_def, ← baseSquareAt_def] at hp
        exact hp
    rw [heq]
    exact measurableSet_Icc.inter ((Set.to_countable {ij | p ij}).measurableSet.preimage hm_pair)
  let E_nest : Set ℝ := ⋃ M : ℕ, ⋂ t ≥ M, {x : ℝ | Q (t + 1) x ⊆ Q t x}
  have hae_nest_raw := claim_stab μ hns hgrowth hα_nonneg hα_sum π ν hν herr
  have hae_E_nest : ∀ᵐ x ∂ProbabilityTheory.unitUniformMeasure, x ∈ E_nest := by
    filter_upwards [hae_nest_raw] with x hx
    rw [isEventuallyNested_iff, eventually_atTop] at hx
    rcases hx with ⟨M, hM⟩
    exact Set.mem_iUnion.mpr ⟨M, Set.mem_iInter₂.mpr fun t ht ↦ hM t ht⟩
  let E_good : Set ℝ :=
    (Set.Ioo (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ)) ∩ E_nest
  have hrat_meas : MeasurableSet (Set.range (Rat.cast : ℚ → ℝ)) :=
    (Set.countable_range _).measurableSet
  have hE_good_meas : MeasurableSet E_good := by
    have hE_eq : E_good = (Set.Ioo (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ)) ∩
        ⋃ M : ℕ, ⋂ t ≥ M, (Set.Icc (0 : ℝ) 1 ∩ {x : ℝ | Q (t + 1) x ⊆ Q t x}) := by
      ext x
      simp only [E_good, E_nest, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ioo, Set.mem_Icc,
        Set.mem_iUnion, Set.mem_iInter, mem_ofPred_eq]
      refine ⟨fun ⟨⟨⟨h0, h1⟩, hnr⟩, M, hM⟩ ↦
          ⟨⟨⟨h0, h1⟩, hnr⟩, M, fun t ht ↦ ⟨⟨h0.le, h1.le⟩, hM t ht⟩⟩,
        fun ⟨h1, M, hM⟩ ↦ ⟨h1, M, fun t ht ↦ (hM t ht).2⟩⟩
    rw [hE_eq]
    exact (measurableSet_Ioo.diff hrat_meas).inter
      (MeasurableSet.iUnion fun _ ↦
        MeasurableSet.biInter (Set.to_countable _) fun t _ ↦ hmeas_sub t)
  have hae_E_good : ∀ᵐ x ∂ProbabilityTheory.unitUniformMeasure, x ∈ E_good := by
    have hae_nrat : ∀ᵐ x ∂ProbabilityTheory.unitUniformMeasure,
        x ∉ Set.range (Rat.cast : ℚ → ℝ) :=
      ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx)
        (Set.Countable.measure_zero (Set.countable_range _) _))
    filter_upwards [ProbabilityTheory.ae_mem_Ioo_unitUniformMeasure, hae_nrat, hae_E_nest]
      with x hx1 hx2 hx3
    exact ⟨⟨hx1, hx2⟩, hx3⟩
  have hopen_lb : ∀ G : Set (ℝ × ℝ), IsOpen G →
      ProbabilityTheory.graphMeasure f G ≤ liminf (fun r ↦ (ν r).toMeasure G) atTop := by
    intro G hG
    have hm_gf : Measurable (fun x : ℝ ↦ (x, f x)) := by fun_prop
    rw [ProbabilityTheory.graphMeasure_def, Measure.map_apply hm_gf hG.measurableSet]
    let H : Set ℝ := (fun x : ℝ ↦ (x, f x)) ⁻¹' G
    let H_good : Set ℝ := H ∩ E_good
    have hae_H : (H : Set ℝ) =ᵐ[ProbabilityTheory.unitUniformMeasure] H_good := by
      filter_upwards [hae_E_good] with x hx
      exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    change ProbabilityTheory.unitUniformMeasure H ≤ _
    rw [measure_congr hae_H]
    let B : ℕ → Set ℝ := fun K ↦
      {x ∈ H_good | Metric.ball (x, f x) (2 / (ns K : ℝ)) ⊆ G ∧
        ∀ t ≥ K, Q (t + 1) x ⊆ Q t x}
    have hB_mono : Monotone B := fun K₁ K₂ hK x ⟨hxH, hball, hnest⟩ ↦
      ⟨hxH, fun q hq ↦ hball (Metric.mem_ball'.mpr <| (Metric.mem_ball'.mp hq).trans_le <|
        div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (hns K₁))
          (by exact_mod_cast hns_strict.monotone hK)),
        fun t ht ↦ hnest t (hK.trans ht)⟩
    have hB_union : (⋃ K : ℕ, B K) = H_good := by
      refine Subset.antisymm (Set.iUnion_subset fun _ _ hx ↦ hx.1) fun x hx ↦ ?_
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hx.1)
      have h2_tend : Tendsto (fun r : ℕ ↦ 2 / (ns r : ℝ)) atTop (𝓝 0) := by
        have hm := hmesh_tend.const_mul 2
        rw [mul_zero] at hm
        exact hm.congr fun r ↦ by ring
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (h2_tend.eventually (gt_mem_nhds hδ_pos))
      obtain ⟨M, hM⟩ := Set.mem_iUnion.mp hx.2.2
      let K := max K₁ M
      refine Set.mem_iUnion.mpr ⟨K, hx, fun q hq ↦ hball (Metric.mem_ball.mpr <|
        (Metric.mem_ball.mp hq).trans (hK₁ K (le_max_left _ _))),
        fun t ht ↦ Set.mem_iInter₂.mp hM t ((le_max_right _ _).trans ht)⟩
    have htend_B : Tendsto (fun K : ℕ ↦ ProbabilityTheory.unitUniformMeasure (B K)) atTop
        (𝓝 (ProbabilityTheory.unitUniformMeasure H_good)) := by
      rw [← hB_union]
      exact tendsto_measure_iUnion_atTop hB_mono
    have hstep_le : ∀ K : ℕ, ProbabilityTheory.unitUniformMeasure (B K) ≤
        (ν K).toMeasure G := fun K ↦ by
      classical
      let _ : NeZero (ns K) := ⟨Nat.ne_zero_of_lt (hns K)⟩
      have hK_pos : (0 : ℝ) < (ns K : ℝ) := Nat.cast_pos.mpr (hns K)
      let goodIdx : Finset (Fin (ns K)) :=
        Finset.univ.filter fun i ↦ ProbabilityTheory.empiricalCell (ns K) i (π K i) ⊆ G
      have hsub_union : B K ⊆ ⋃ i ∈ goodIdx, gridInterval (ns K) i := by
        intro x ⟨hxH, hball, hnest⟩
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxH.2.1.1.1.le, hxH.2.1.1.2.le⟩
        have hxf_Q : (x, f x) ∈ baseSquareAt (ns K) (hns K) (π K) x :=
          (mem_baseSquareAt_nestedLimitFun hns π hx01 hnest K le_rfl).2
        let i := clampedGridIndex (ns K) (hns K) x
        have hi_good : i ∈ goodIdx := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun q hq ↦ hball (Metric.mem_ball.mpr ?_)⟩
          rw [baseSquareAt_def, ProbabilityTheory.empiricalCell_def] at hxf_Q
          rw [ProbabilityTheory.empiricalCell_def] at hq
          have hsub_x : ((i : ℝ) + 1) / (ns K : ℝ) - (i : ℝ) / (ns K : ℝ) =
              1 / (ns K : ℝ) := by field_simp [hK_pos.ne']; ring
          have hsub_y : (((π K i : ℕ) : ℝ) + 1) / (ns K : ℝ) -
              ((π K i : ℕ) : ℝ) / (ns K : ℝ) = 1 / (ns K : ℝ) := by
            field_simp [hK_pos.ne']; ring
          have hdx : |q.1 - x| ≤ 1 / (ns K : ℝ) :=
            abs_le.mpr ⟨by linarith [hq.1.1, hxf_Q.1.2], by linarith [hq.1.2, hxf_Q.1.1]⟩
          have hdy : |q.2 - f x| ≤ 1 / (ns K : ℝ) :=
            abs_le.mpr ⟨by linarith [hq.2.1, hxf_Q.2.2], by linarith [hq.2.2, hxf_Q.2.1]⟩
          have hlt2 : 1 / (ns K : ℝ) < 2 / (ns K : ℝ) :=
            div_lt_div_of_pos_right (by norm_num) hK_pos
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hdx.trans_lt hlt2, hdy.trans_lt hlt2⟩
        exact Set.mem_biUnion hi_good (mem_gridInterval_clampedGridIndex (hns K) hx01)
      calc ProbabilityTheory.unitUniformMeasure (B K)
          ≤ ProbabilityTheory.unitUniformMeasure (⋃ i ∈ goodIdx, gridInterval (ns K) i) :=
            measure_mono hsub_union
        _ ≤ ∑ i ∈ goodIdx, ProbabilityTheory.unitUniformMeasure (gridInterval (ns K) i) :=
            measure_biUnion_finset_le goodIdx _
        _ = ∑ _i ∈ goodIdx, ENNReal.ofReal (ns K : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ unitUniformMeasure_gridInterval i
        _ = (goodIdx.card : ℝ≥0∞) * ENNReal.ofReal (ns K : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (ν K).toMeasure G :=
            card_empiricalCell_subset_le_measure (hν K) hG.measurableSet goodIdx
              fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_B.eventually (lt_mem_nhds hy))
    refine le_liminf_of_le (by isBoundedDefault) ?_
    exact eventually_atTop.mpr ⟨K, fun r hr ↦ (hK r hr).le.trans (hstep_le r)⟩
  have hrect_zero : Tendsto (fun r ↦ rectDist (ν r).toMeasure μ.toMeasure) atTop (𝓝 0) := by
    have hα_zero : Tendsto α atTop (𝓝 0) := hα_sum.tendsto_atTop_zero
    have hprod : Tendsto (fun r ↦ α r * (1 / (ns r : ℝ))) atTop (𝓝 0) := by
      simpa using hα_zero.mul hmesh_tend
    refine squeeze_zero (fun _ ↦ rectDist_nonneg _ _) (fun r ↦ ?_) hprod
    rw [rectDist_comm]
    exact (herr r).trans_eq (by ring)
  have hν_tend : Tendsto ν atTop (𝓝 μ) :=
    tendsto_permuton_iff_rectDist_tendsto_zero.mpr hrect_zero
  have hprob_lim : Tendsto (fun r ↦ (ν r).toProbMeasure) atTop (𝓝 μ.toProbMeasure) :=
    (ProbabilityTheory.Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ).comp hν_tend
  have hμ_eq : μ.toMeasure = ProbabilityTheory.graphMeasure f := by
    refine graphMeasure_eq_of_forall_isClosed_le_sub hf_meas fun F hF ↦ ?_
    obtain ⟨rs, hrs_lim, hrs_prop⟩ := exists_null_frontiers_thickening μ.toMeasure F
    have hstep_thick : ∀ m, ProbabilityTheory.graphMeasure f F ≤
        μ.toMeasure (Metric.cthickening (rs m) F) := fun m ↦ by
      let U := Metric.thickening (rs m) F
      let K := Metric.cthickening (rs m) F
      have h1 : ProbabilityTheory.graphMeasure f F ≤ ProbabilityTheory.graphMeasure f U :=
        measure_mono (Metric.self_subset_thickening (hrs_prop m).1 F)
      have h2 : ProbabilityTheory.graphMeasure f U ≤ liminf (fun r ↦ (ν r).toMeasure U) atTop :=
        hopen_lb U Metric.isOpen_thickening
      have h3 : liminf (fun r ↦ (ν r).toMeasure U) atTop ≤
          limsup (fun r ↦ (ν r).toMeasure U) atTop :=
        liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
      have h4 : limsup (fun r ↦ (ν r).toMeasure U) atTop ≤
          limsup (fun r ↦ (ν r).toMeasure K) atTop :=
        limsup_le_limsup (Filter.Eventually.of_forall fun _ ↦
          measure_mono (Metric.thickening_subset_cthickening (rs m) F))
      have h5 : limsup (fun r ↦ (ν r).toMeasure K) atTop ≤ μ.toMeasure K := by
        simpa only [ProbabilityTheory.Permuton.toMeasure_toProbMeasure] using
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprob_lim
            Metric.isClosed_cthickening
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hlim : Tendsto (fun m ↦ μ.toMeasure (Metric.cthickening (rs m) F))
        atTop (𝓝 (μ.toMeasure F)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, by simp, measure_ne_top _ _⟩ hF).comp hrs_lim
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hstep_thick)
  have hmp : MeasurePreserving f ProbabilityTheory.unitUniformMeasure
      ProbabilityTheory.unitUniformMeasure :=
    ⟨hf_meas, (ProbabilityTheory.isPermuton_graphMeasure_iff hf_meas).mp
      (hμ_eq ▸ μ.isPermuton)⟩
  have hbij : ProbabilityTheory.IsAEMeasurePreservingBijection f := by
    rw [ProbabilityTheory.isAEMeasurePreservingBijection_def]
    let N : Set ℝ := E_goodᶜ ∪ (f ⁻¹' Set.range (Rat.cast : ℚ → ℝ))
    have hN_meas : MeasurableSet N :=
      hE_good_meas.compl.union (hrat_meas.preimage hf_meas)
    have hrat_null : ProbabilityTheory.unitUniformMeasure (Set.range (Rat.cast : ℚ → ℝ)) = 0 :=
      Set.Countable.measure_zero (Set.countable_range _) _
    have hN_null : ProbabilityTheory.unitUniformMeasure N = 0 := by
      rw [measure_union_null_iff]
      refine ⟨ae_iff.mp hae_E_good, ?_⟩
      rw [← hmp.measure_preimage hrat_meas.nullMeasurableSet] at hrat_null
      exact hrat_null
    refine ⟨hf_meas, hmp, N, hN_meas, hN_null, fun x hx y hy heq ↦ ?_⟩
    by_contra hxy
    have hx_good : x ∈ E_good := by_contra fun hne ↦ hx.2 (Or.inl hne)
    have hy_good : y ∈ E_good := by_contra fun hne ↦ hy.2 (Or.inl hne)
    have hfy_nrat : f y ∉ Set.range (Rat.cast : ℚ → ℝ) := fun hr ↦ hy.2 (Or.inr hr)
    obtain ⟨Mx, hMx⟩ := Set.mem_iUnion.mp hx_good.2
    obtain ⟨My, hMy⟩ := Set.mem_iUnion.mp hy_good.2
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (hmesh_tend.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hxy))))
    let K := max K₀ (max Mx My)
    have hK_pos : (0 : ℝ) < (ns K : ℝ) := Nat.cast_pos.mpr (hns K)
    have hx_nest : ∀ t ≥ Mx, Q (t + 1) x ⊆ Q t x := fun t ht ↦ Set.mem_iInter₂.mp hMx t ht
    have hy_nest : ∀ t ≥ My, Q (t + 1) y ⊆ Q t y := fun t ht ↦ Set.mem_iInter₂.mp hMy t ht
    have hx_idx_ne : clampedGridIndex (ns K) (hns K) x ≠ clampedGridIndex (ns K) (hns K) y := by
      intro hidx
      have hmx := mem_gridInterval_clampedGridIndex (hns K) hx.1
      have hmy := mem_gridInterval_clampedGridIndex (hns K) hy.1
      rw [hidx] at hmx
      rw [mem_gridInterval_iff] at hmx hmy
      have hdiff : ((clampedGridIndex (ns K) (hns K) y : ℝ) + 1) / (ns K : ℝ) -
          (clampedGridIndex (ns K) (hns K) y : ℝ) / (ns K : ℝ) = 1 / (ns K : ℝ) := by
        field_simp [hK_pos.ne']; ring
      have habs : |x - y| ≤ 1 / (ns K : ℝ) :=
        abs_le.mpr ⟨by linarith [hmx.1, hmy.2], by linarith [hmx.2, hmy.1]⟩
      exact (habs.trans_lt (hK₀ K (le_max_left _ _))).not_ge le_rfl
    have hy_idx_ne : π K (clampedGridIndex (ns K) (hns K) x) ≠
        π K (clampedGridIndex (ns K) (hns K) y) := fun h ↦ hx_idx_ne ((π K).injective h)
    have hfx_J : f x ∈ gridInterval (ns K) (π K (clampedGridIndex (ns K) (hns K) x)) :=
      (mem_baseSquareAt_nestedLimitFun hns π hx.1 hx_nest K
        ((le_max_left Mx My).trans (le_max_right K₀ _))).1
    have hfy_J : f y ∈ gridInterval (ns K) (π K (clampedGridIndex (ns K) (hns K) y)) :=
      (mem_baseSquareAt_nestedLimitFun hns π hy.1 hy_nest K
        ((le_max_right Mx My).trans (le_max_right K₀ _))).1
    rw [heq] at hfx_J
    exact hy_idx_ne (gridInterval_eq_of_notMem_rat (hns K) hfx_J hfy_J hfy_nrat)
  refine ⟨f, hbij, fun x _ ↦ nestedLimitFun_mem_Icc ns hns π x,
    ProbabilityTheory.Permuton.ext
      (hμ_eq.trans (ProbabilityTheory.Permuton.toMeasure_ofMeasurePreserving f
        hbij.measurePreserving).symm)⟩

/-- **Section 1.2 relaxed superlinear approximation theorem**: if `D'_{ns k}(μ) = o(1 / ns k)`
along a strictly increasing sequence `ns` (`1 ≤ ns 0`), then `μ` is the graph permuton of an
almost-everywhere defined measure-preserving bijection `f : ℝ → ℝ` mapping `[0, 1]` into `[0, 1]`.
-/
theorem only_bijections_are_relaxed_well_approximable (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0)
    (ho : Tendsto (fun k ↦ (ns k : ℝ) * relaxedPermApproxError (ns k) μ) atTop (𝓝 0)) :
    ∃ (f : ℝ → ℝ) (hf : ProbabilityTheory.IsAEMeasurePreservingBijection f),
      Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
        μ = ProbabilityTheory.Permuton.ofMeasurePreserving f hf.measurePreserving := by
  have hns : ∀ k, 1 ≤ ns k := fun k ↦ hns0.trans (hns_mono.monotone (Nat.zero_le k))
  let d : ℕ → ℝ := fun k ↦ (ns k : ℝ) * relaxedPermApproxError (ns k) μ
  have hd_tend : Tendsto d atTop (𝓝 0) := ho
  have hns_real_top : Tendsto (fun k ↦ (ns k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hns_mono.tendsto_atTop
  have hex_init : ∃ k : ℕ, d k < (1 / 2 : ℝ) ^ 0 :=
    ((hd_tend.eventually (gt_mem_nhds (by positivity))).exists)
  have hex_step : ∀ (r m : ℕ), ∃ k : ℕ, m < k ∧
      (2 : ℝ) ^ r * (ns m : ℝ) < (ns k : ℝ) ∧ d k < (1 / 2 : ℝ) ^ (r + 1) := fun r m ↦ by
    have ev1 : ∀ᶠ k in atTop, m < k := eventually_gt_atTop m
    have ev2 : ∀ᶠ k in atTop, (2 : ℝ) ^ r * (ns m : ℝ) < (ns k : ℝ) :=
      hns_real_top.eventually (eventually_gt_atTop _)
    have ev3 : ∀ᶠ k in atTop, d k < (1 / 2 : ℝ) ^ (r + 1) :=
      hd_tend.eventually (gt_mem_nhds (by positivity))
    exact (ev1.and (ev2.and ev3)).exists
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hex_init)
    (fun r prev ↦ Classical.choose (hex_step r prev))
  have hφ_d : ∀ r : ℕ, d (φ r) < (1 / 2 : ℝ) ^ r := by
    intro r
    rcases r with _ | r
    · exact Classical.choose_spec hex_init
    · exact (Classical.choose_spec (hex_step r (φ r))).2.2
  have hφ_growth : ∀ r : ℕ, (2 : ℝ) ^ r < (ns (φ (r + 1)) : ℝ) / (ns (φ r) : ℝ) := fun r ↦ by
    have hpos : (0 : ℝ) < (ns (φ r) : ℝ) := Nat.cast_pos.mpr (hns (φ r))
    exact (lt_div_iff₀ hpos).mpr (Classical.choose_spec (hex_step r (φ r))).2.1
  let ns' : ℕ → ℕ := fun r ↦ ns (φ r)
  have hns' : ∀ r, 1 ≤ ns' r := fun r ↦ hns (φ r)
  have hex_pair : ∀ r : ℕ, ∃ (π_r : Equiv.Perm (Fin (ns' r)))
      (ν_r : ProbabilityTheory.Permuton),
        ν_r ∈ PermFamily π_r ∧
        rectDist μ.toMeasure ν_r.toMeasure ≤ ((1 / 2 : ℝ) ^ r) / (ns' r : ℝ) := fun r ↦ by
    let _ : NeZero (ns' r) := ⟨Nat.ne_zero_of_lt (hns' r)⟩
    have hpos : (0 : ℝ) < (ns' r : ℝ) := Nat.cast_pos.mpr (hns' r)
    have herr_lt : relaxedPermApproxError (ns' r) μ < ((1 / 2 : ℝ) ^ r) / (ns' r : ℝ) :=
      (lt_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hφ_d r)
    have hmem_min := Finset.min'_mem
      (Finset.univ.image fun π : Equiv.Perm (Fin (ns' r)) ↦
        sInf ((fun ν : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ν.toMeasure) ''
          PermFamily π))
      (Finset.univ_nonempty.image _)
    obtain ⟨π_r, -, hπ_eq⟩ := Finset.mem_image.mp hmem_min
    have hsinf_lt : sInf ((fun ν : ProbabilityTheory.Permuton ↦
        rectDist μ.toMeasure ν.toMeasure) '' PermFamily π_r) <
        ((1 / 2 : ℝ) ^ r) / (ns' r : ℝ) := by
      rwa [hπ_eq]
    have hne_set : (((fun ν : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ν.toMeasure) ''
        PermFamily π_r)).Nonempty :=
      ⟨_, ProbabilityTheory.empiricalPermuton π_r, empiricalPermuton_mem_permFamily π_r, rfl⟩
    obtain ⟨_, ⟨ν_r, hν_r, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne_set hsinf_lt
    exact ⟨π_r, ν_r, hν_r, hlt.le⟩
  let π_sub : ∀ r, Equiv.Perm (Fin (ns' r)) := fun r ↦ Classical.choose (hex_pair r)
  let ν_sub : ℕ → ProbabilityTheory.Permuton := fun r ↦
    Classical.choose (Classical.choose_spec (hex_pair r))
  have hν_sub : ∀ r, ν_sub r ∈ PermFamily (π_sub r) :=
    fun r ↦ (Classical.choose_spec (Classical.choose_spec (hex_pair r))).1
  have herr_sub : ∀ r, rectDist μ.toMeasure (ν_sub r).toMeasure ≤
      ((1 / 2 : ℝ) ^ r) / (ns' r : ℝ) :=
    fun r ↦ (Classical.choose_spec (Classical.choose_spec (hex_pair r))).2
  exact limit_bijection_of_rapid_subseq μ hns' hφ_growth (fun _ ↦ by positivity)
    summable_geometric_two π_sub ν_sub hν_sub herr_sub

/-- **`Asymptotics.IsLittleO` form of `only_bijections_are_relaxed_well_approximable`** on `ℕ+`. -/
theorem only_bijections_are_relaxed_well_approximable_isLittleO (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ+} (hns : StrictMono ns)
    (ho : (fun k ↦ relaxedPermApproxError (ns k : ℕ) μ) =o[atTop]
      (fun k ↦ 1 / ((ns k : ℕ) : ℝ))) :
    ∃ (f : ℝ → ℝ) (hf : ProbabilityTheory.IsAEMeasurePreservingBijection f),
      Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
        μ = ProbabilityTheory.Permuton.ofMeasurePreserving f hf.measurePreserving := by
  have hns_nat : StrictMono (fun k ↦ (ns k : ℕ)) := fun _ _ h ↦ hns h
  have htend : Tendsto (fun k ↦ ((ns k : ℕ) : ℝ) * relaxedPermApproxError (ns k : ℕ) μ)
      atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero.congr fun k ↦ by
      have hne : ((ns k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ns k).pos.ne'
      field_simp [hne]
  exact only_bijections_are_relaxed_well_approximable μ hns_nat (ns 0).pos htend

/-- **Theorem 1.2 (`\label{thm:only_bijections_are_well_approximable}`)**: if
`D_{ns k}(μ) = o(1 / ns k)` along a strictly increasing sequence `ns` (`1 ≤ ns 0`), then there
exists an almost-everywhere defined measure-preserving bijection `f : ℝ → ℝ` mapping `[0, 1]` into
`[0, 1]` such that `μ = Permuton.ofMeasurePreserving f _`. -/
theorem only_bijections_are_well_approximable (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 1 ≤ ns 0)
    (ho : Tendsto (fun k ↦
      (ns k : ℝ) * @permApproxError (ns k)
        ⟨Nat.ne_zero_of_lt (hns0.trans (hns_mono.monotone (Nat.zero_le k)))⟩ μ)
      atTop (𝓝 0)) :
    ∃ (f : ℝ → ℝ) (hf : ProbabilityTheory.IsAEMeasurePreservingBijection f),
      Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
        μ = ProbabilityTheory.Permuton.ofMeasurePreserving f hf.measurePreserving := by
  refine only_bijections_are_relaxed_well_approximable μ hns_mono hns0 ?_
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) ho
  · let _ : NeZero (ns k) := ⟨Nat.ne_zero_of_lt (hns0.trans (hns_mono.monotone (Nat.zero_le k)))⟩
    exact mul_nonneg (Nat.cast_nonneg _) (relaxedPermApproxError_nonneg (ns k) μ)
  · let _ : NeZero (ns k) := ⟨Nat.ne_zero_of_lt (hns0.trans (hns_mono.monotone (Nat.zero_le k)))⟩
    exact mul_le_mul_of_nonneg_left (relaxedPermApproxError_le_permApproxError (ns k) μ)
      (Nat.cast_nonneg _)

/-- **`Asymptotics.IsLittleO` form of Theorem 1.2 (`only_bijections_are_well_approximable`)** on
`ℕ+`: if `D_{ns k}(μ) = o(1 / ns k)` along `StrictMono ns`, then `μ` is carried by the graph of an
almost-everywhere defined measure-preserving bijection `f : [0, 1] → [0, 1]`. -/
theorem only_bijections_are_well_approximable_isLittleO (μ : ProbabilityTheory.Permuton)
    {ns : ℕ → ℕ+} (hns : StrictMono ns)
    (ho : (fun k ↦ permApproxError (ns k : ℕ) μ) =o[atTop]
      (fun k ↦ 1 / ((ns k : ℕ) : ℝ))) :
    ∃ (f : ℝ → ℝ) (hf : ProbabilityTheory.IsAEMeasurePreservingBijection f),
      Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
        μ = ProbabilityTheory.Permuton.ofMeasurePreserving f hf.measurePreserving := by
  have hns_nat : StrictMono (fun k ↦ (ns k : ℕ)) := fun _ _ h ↦ hns h
  have htend : Tendsto (fun k ↦
      ((ns k : ℕ) : ℝ) * @permApproxError (ns k : ℕ) ⟨(ns k).pos.ne'⟩ μ)
      atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero.congr fun k ↦ by
      have hne : ((ns k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ns k).pos.ne'
      field_simp [hne]
  exact only_bijections_are_well_approximable μ hns_nat (ns 0).pos htend

end Papers.arxiv_2605_02298
