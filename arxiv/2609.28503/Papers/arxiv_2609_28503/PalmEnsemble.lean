module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_28503.PeriodicEnsemble

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Anchored Chamber, Cyclic Gaps, and Particle-Palm Ensemble

This module formalizes the anchored simplex $\mathcal{D}_N$, cyclic gaps $D_i$, truncated
chambers $\mathcal{D}_{N,u}$, the particle-Palm Gibbs measure, and cyclic re-rooting symmetry
from Sections 2.1 and 3.1 of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for periodic
one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main Declarations

- `extendGrounded_of_val_eq_zero`, `extendGrounded_of_val_ne_zero`: grounded extension API.
- `anchoredChamber`, `cyclicGap`, `equalConfig`, `truncatedChamber`: chambers $\mathcal{D}_N$,
  $\mathcal{D}_{N,u}$, convexity, compactness, and positive volume.
- `palmEnergy`, `palmPartitionFn`, `palmLaw`, `truncatedPalmPartitionFn`, `truncatedPalmLaw`:
  anchored Palm energy, Gibbs laws, and integration rules.
- `cyclicRotate`, `measurePreserving_cyclicRotate_palmLaw`, `integral_cyclicGap_palmLaw`,
  `integral_cyclicGap_truncatedPalmLaw`: cyclic rotation symmetry and unit mean gaps.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_28503

/-! ### 1. Grounded Extension Case-Split Helpers -/

theorem extendGrounded_of_val_eq_zero {N : ℕ} (v : Fin (N - 1) → ℝ) {i : Fin N}
    (hi : i.1 = 0) : extendGrounded v i = 0 := by
  have hi_lt := i.2
  rw [congrArg (extendGrounded v) (Fin.ext hi : i = ⟨0, by omega⟩), extendGrounded_zero (by omega)]

theorem extendGrounded_of_val_ne_zero {N : ℕ} (v : Fin (N - 1) → ℝ) {i : Fin N}
    (hi : i.1 ≠ 0) : extendGrounded v i = v ⟨i.1 - 1, by have := i.2; omega⟩ := by
  have hi_lt := i.2
  rw [congrArg (extendGrounded v) (Fin.ext (by dsimp; omega) : i = ⟨(i.1 - 1) + 1, by omega⟩),
    extendGrounded_succ]

/-! ### 2. Anchored Chamber, Cyclic Gaps, and Truncated Chamber -/

/-- Anchored open simplex
$\mathcal{D}_N = \{y \in \mathbb{R}^{N-1} : 0 < Y_1 < \dots < Y_{N-1} < N\}$. -/
def anchoredChamber (N : ℕ) : Set (Fin (N - 1) → ℝ) :=
  {y | StrictMono (extendGrounded (N := N) y) ∧ ∀ i : Fin N, extendGrounded (N := N) y i < (N : ℝ)}

theorem anchoredChamber_def (N : ℕ) :
    anchoredChamber N = {y | StrictMono (extendGrounded (N := N) y) ∧
      ∀ i : Fin N, extendGrounded (N := N) y i < (N : ℝ)} := by rfl

/-- Cyclic gap $D_i = Y_{i+1} - Y_i$ with $Y_0 = 0$ and $Y_N = N$. -/
def cyclicGap (N : ℕ) (y : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then extendGrounded y ⟨i.1 + 1, h⟩ - extendGrounded y i
  else (N : ℝ) - extendGrounded y i

theorem cyclicGap_def (N : ℕ) (y : Fin (N - 1) → ℝ) (i : Fin N) :
    cyclicGap N y i =
      if h : i.1 + 1 < N then extendGrounded y ⟨i.1 + 1, h⟩ - extendGrounded y i
      else (N : ℝ) - extendGrounded y i := by rfl

private lemma continuous_extendGrounded (N : ℕ) (i : Fin N) :
    Continuous (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i) := by
  by_cases hi : i.1 = 0
  · have heq : (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i) = fun _ ↦ 0 :=
      funext fun y ↦ extendGrounded_of_val_eq_zero y hi
    rw [heq]; exact continuous_const
  · have heq : (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i) = fun y ↦ y ⟨i.1 - 1, by omega⟩ :=
      funext fun y ↦ extendGrounded_of_val_ne_zero y hi
    rw [heq]; exact continuous_apply _

theorem continuous_cyclicGap (N : ℕ) (i : Fin N) :
    Continuous (fun y : Fin (N - 1) → ℝ ↦ cyclicGap N y i) := by
  have heq : (fun y : Fin (N - 1) → ℝ ↦ cyclicGap N y i) =
      fun y ↦ if h : i.1 + 1 < N then extendGrounded y ⟨i.1 + 1, h⟩ - extendGrounded y i
        else (N : ℝ) - extendGrounded y i := funext fun y ↦ cyclicGap_def N y i
  rw [heq]
  by_cases hi : i.1 + 1 < N
  · simp only [hi, ↓reduceDIte]
    exact (continuous_extendGrounded N _).sub (continuous_extendGrounded N _)
  · simp only [hi, ↓reduceDIte]
    exact continuous_const.sub (continuous_extendGrounded N _)

theorem cyclicGap_affine {N : ℕ} (y₁ y₂ : Fin (N - 1) → ℝ) {a b : ℝ} (hab : a + b = 1)
    (i : Fin N) :
    cyclicGap N (a • y₁ + b • y₂) i = a * cyclicGap N y₁ i + b * cyclicGap N y₂ i := by
  have hext : ∀ j : Fin N,
      extendGrounded (a • y₁ + b • y₂) j = a * extendGrounded y₁ j + b * extendGrounded y₂ j := by
    intro j
    by_cases hj : j.1 = 0
    · simp only [extendGrounded_of_val_eq_zero _ hj]; ring
    · simp only [extendGrounded_of_val_ne_zero _ hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [cyclicGap_def, cyclicGap_def, cyclicGap_def]
  by_cases hi : i.1 + 1 < N
  · simp only [hi, ↓reduceDIte, hext]; ring
  · simp only [hi, ↓reduceDIte, hext]
    calc (N : ℝ) - (a * extendGrounded y₁ i + b * extendGrounded y₂ i)
        = (a + b) * (N : ℝ) - (a * extendGrounded y₁ i + b * extendGrounded y₂ i) := by
            rw [hab, one_mul]
      _ = a * ((N : ℝ) - extendGrounded y₁ i) + b * ((N : ℝ) - extendGrounded y₂ i) := by ring

private lemma sum_Ico_cyclicGap {N : ℕ} (y : Fin (N - 1) → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ a ≤ m.1 ∧ m.1 < b), cyclicGap N y m) =
      (if h : b < N then extendGrounded y ⟨b, h⟩ else (N : ℝ)) -
        (if h : a < N then extendGrounded y ⟨a, h⟩ else (N : ℝ)) := by
  let F : ℕ → ℝ := fun k ↦ if hk : k < N then extendGrounded y ⟨k, hk⟩ else (N : ℝ)
  have hgap : ∀ m : Fin N, cyclicGap N y m = F (m.1 + 1) - F m.1 := fun m ↦ by
    rw [cyclicGap_def]
    by_cases hm : m.1 + 1 < N <;> simp [F, hm, m.2]
  have hsum : (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ a ≤ m.1 ∧ m.1 < b), cyclicGap N y m) =
      ∑ k ∈ Finset.Ico a b, (F (k + 1) - F k) := by
    refine Finset.sum_bij (fun m _ ↦ m.1) (fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hm ⊢; exact hm)
      (fun m₁ _ m₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, lt_of_lt_of_le hk.2 hb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, hk.2⟩, rfl⟩)
      (fun m _ ↦ hgap m)
  rw [hsum, Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub F b, Finset.sum_range_sub F a]
  dsimp [F]; ring

theorem sum_cyclicGap_eq {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) :
    ∑ i : Fin N, cyclicGap N y i = (N : ℝ) := by
  have h := sum_Ico_cyclicGap y (a := 0) (b := N) (Nat.zero_le N) le_rfl
  simp only [Nat.zero_le, true_and] at h
  have hfilt : Finset.univ.filter (fun m : Fin N ↦ m.1 < N) = Finset.univ := by
    ext m; simp
  have hN0 : 0 < N := by omega
  rw [hfilt] at h
  simp only [lt_irrefl, hN0, ↓reduceDIte, extendGrounded_zero hN, sub_zero] at h
  exact h

theorem extendGrounded_sub_eq_sum_cyclicGap {N : ℕ} (y : Fin (N - 1) → ℝ)
    {i j : Fin N} (hij : i ≤ j) :
    extendGrounded y j - extendGrounded y i =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ i ≤ m ∧ m < j), cyclicGap N y m := by
  have h := sum_Ico_cyclicGap y (a := i.1) (b := j.1) hij j.2.le
  simp only [i.2, j.2, ↓reduceDIte] at h
  have hfilt : Finset.univ.filter (fun m : Fin N ↦ i ≤ m ∧ m < j) =
      Finset.univ.filter (fun m : Fin N ↦ i.1 ≤ m.1 ∧ m.1 < j.1) := by ext m; rfl
  rw [hfilt, h]

theorem sub_extendGrounded_eq_sum_cyclicGap {N : ℕ} (y : Fin (N - 1) → ℝ) (i : Fin N) :
    (N : ℝ) - extendGrounded y i =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ i ≤ m), cyclicGap N y m := by
  have h := sum_Ico_cyclicGap y (a := i.1) (b := N) i.2.le le_rfl
  simp only [lt_irrefl, ↓reduceDIte, i.2] at h
  have hfilt : Finset.univ.filter (fun m : Fin N ↦ i ≤ m) =
      Finset.univ.filter (fun m : Fin N ↦ i.1 ≤ m.1 ∧ m.1 < N) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m.2, and_true]; rfl
  rw [hfilt, h]

theorem mem_anchoredChamber_iff_cyclicGap_pos {N : ℕ} (_hN : 1 ≤ N) {y : Fin (N - 1) → ℝ} :
    y ∈ anchoredChamber N ↔ ∀ i : Fin N, 0 < cyclicGap N y i := by
  rw [anchoredChamber_def, mem_ofPred_eq]
  constructor
  · rintro ⟨hmono, hlt⟩ i
    rw [cyclicGap_def]
    by_cases hi : i.1 + 1 < N
    · simp only [hi, ↓reduceDIte, sub_pos]; exact hmono (Fin.lt_def.mpr (Nat.lt_succ_self i.1))
    · simp only [hi, ↓reduceDIte, sub_pos]; exact hlt i
  · intro hpos
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [← sub_pos, extendGrounded_sub_eq_sum_cyclicGap y hij.le]
      exact Finset.sum_pos (fun m _ ↦ hpos m) ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, hij⟩⟩
    · rw [← sub_pos, sub_extendGrounded_eq_sum_cyclicGap y i]
      exact Finset.sum_pos (fun m _ ↦ hpos m) ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl⟩⟩

theorem isOpen_anchoredChamber {N : ℕ} (hN : 1 ≤ N) : IsOpen (anchoredChamber N) := by
  have heq : anchoredChamber N = ⋂ i : Fin N, (fun y ↦ cyclicGap N y i) ⁻¹' Ioi 0 := by
    ext y; simp [mem_anchoredChamber_iff_cyclicGap_pos hN]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_cyclicGap N i)

theorem convex_anchoredChamber {N : ℕ} (hN : 1 ≤ N) : Convex ℝ (anchoredChamber N) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_anchoredChamber_iff_cyclicGap_pos hN] at hy₁ hy₂ ⊢
  intro i
  rw [cyclicGap_affine y₁ y₂ hab]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy₂ i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hy₁ i)) (mul_nonneg hb (hy₂ i).le)

theorem measurableSet_anchoredChamber {N : ℕ} (hN : 1 ≤ N) : MeasurableSet (anchoredChamber N) :=
  (isOpen_anchoredChamber hN).measurableSet

/-- Equal-spacing configuration $y_k = k + 1$ in $\mathcal{D}_N$. -/
def equalConfig (N : ℕ) : Fin (N - 1) → ℝ :=
  fun k ↦ (k.1 + 1 : ℝ)

theorem equalConfig_def (N : ℕ) :
    equalConfig N = fun (k : Fin (N - 1)) ↦ (k.1 + 1 : ℝ) := by rfl

@[simp]
theorem equalConfig_apply (N : ℕ) (k : Fin (N - 1)) : equalConfig N k = (k.1 + 1 : ℝ) := by rfl

@[simp]
theorem cyclicGap_equalConfig {N : ℕ} (_hN : 1 ≤ N) (i : Fin N) :
    cyclicGap N (equalConfig N) i = 1 := by
  have hext : ∀ j : Fin N, extendGrounded (equalConfig N) j = (j.1 : ℝ) := by
    intro j
    by_cases hj : j.1 = 0
    · rw [extendGrounded_of_val_eq_zero _ hj, hj, Nat.cast_zero]
    · rw [extendGrounded_of_val_ne_zero _ hj, equalConfig_apply]
      have : (j.1 - 1 : ℕ) + 1 = j.1 := by omega
      exact_mod_cast this
  rw [cyclicGap_def]
  by_cases hi : i.1 + 1 < N
  · simp only [hi, ↓reduceDIte, hext]; push_cast; ring
  · have hiN : i.1 + 1 = N := by omega
    simp only [hi, ↓reduceDIte, hext]
    have : ((i.1 : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hiN
    linarith

theorem equalConfig_mem_anchoredChamber {N : ℕ} (hN : 1 ≤ N) :
    equalConfig N ∈ anchoredChamber N :=
  (mem_anchoredChamber_iff_cyclicGap_pos hN).mpr fun i ↦ by simp [cyclicGap_equalConfig hN]

theorem closure_anchoredChamber {N : ℕ} (hN : 1 ≤ N) :
    closure (anchoredChamber N) = {y | ∀ i : Fin N, 0 ≤ cyclicGap N y i} := by
  let S : Set (Fin (N - 1) → ℝ) := {y | ∀ i : Fin N, 0 ≤ cyclicGap N y i}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ i : Fin N, (fun y ↦ cyclicGap N y i) ⁻¹' Ici 0 := by ext y; simp [S]
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_cyclicGap N i)
  refine Subset.antisymm (closure_minimal (fun y hy ↦ by
    rw [mem_anchoredChamber_iff_cyclicGap_pos hN] at hy; exact fun i ↦ (hy i).le) hS_closed) ?_
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (N : ℝ) + 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  let y' : Fin (N - 1) → ℝ := (1 - δ) • y + δ • equalConfig N
  refine ⟨y', (mem_anchoredChamber_iff_cyclicGap_pos hN).mpr fun i ↦ ?_, ?_⟩
  · rw [cyclicGap_affine y (equalConfig N) (sub_add_cancel 1 δ), cyclicGap_equalConfig hN]
    nlinarith [hy i, hδ1]
  · rw [dist_pi_lt_iff hε]
    intro k
    have hbd_y : |y k| ≤ (N : ℝ) := by
      have h1 := extendGrounded_sub_eq_sum_cyclicGap y
        (i := (⟨0, by omega⟩ : Fin N)) (j := ⟨k.1 + 1, by omega⟩) (Fin.le_def.mpr (Nat.zero_le _))
      rw [extendGrounded_zero hN, extendGrounded_succ y k.1 (by omega), sub_zero] at h1
      have h2 := sub_extendGrounded_eq_sum_cyclicGap y ⟨k.1 + 1, by omega⟩
      rw [extendGrounded_succ y k.1 (by omega)] at h2
      have hnn1 : 0 ≤ y k := h1.symm ▸ Finset.sum_nonneg fun m _ ↦ hy m
      have hnn2 : 0 ≤ (N : ℝ) - y k := h2.symm ▸ Finset.sum_nonneg fun m _ ↦ hy m
      rw [abs_le]; constructor <;> linarith
    have hbd_eq : |equalConfig N k| ≤ (N : ℝ) := by
      rw [equalConfig_apply, abs_of_pos (by positivity)]
      exact_mod_cast (by omega : k.1 + 1 ≤ N)
    rw [Real.dist_eq, show y k - y' k = δ * (y k - equalConfig N k) by
      simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring, abs_mul, abs_of_pos hδ0]
    have hdist_le : |y k - equalConfig N k| ≤ 2 * (N : ℝ) :=
      (abs_sub _ _).trans (by linarith)
    calc δ * |y k - equalConfig N k| ≤ (ε / (2 * (N : ℝ) + 2)) * (2 * (N : ℝ)) :=
          mul_le_mul (min_le_right _ _) hdist_le (abs_nonneg _) (by positivity)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

theorem extendGrounded_mem_Icc_of_mem_closure {N : ℕ} (hN : 1 ≤ N)
    {y : Fin (N - 1) → ℝ} (hy : y ∈ closure (anchoredChamber N)) (i : Fin N) :
    extendGrounded y i ∈ Icc (0 : ℝ) (N : ℝ) := by
  rw [closure_anchoredChamber hN] at hy
  have h1 := extendGrounded_sub_eq_sum_cyclicGap y
    (i := (⟨0, by omega⟩ : Fin N)) (j := i) (Fin.le_def.mpr (Nat.zero_le _))
  rw [extendGrounded_zero hN, sub_zero] at h1
  have h2 := sub_extendGrounded_eq_sum_cyclicGap y i
  exact ⟨h1.symm ▸ Finset.sum_nonneg fun m _ ↦ hy m,
    by linarith [h2.symm ▸ Finset.sum_nonneg fun m _ ↦ hy m]⟩

theorem isCompact_closure_anchoredChamber {N : ℕ} (hN : 1 ≤ N) :
    IsCompact (closure (anchoredChamber N)) := by
  refine (isCompact_univ_pi (s := fun _ : Fin (N - 1) ↦ Icc (0 : ℝ) (N : ℝ))
    fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure fun y hy k _ ↦ ?_
  have hmem := extendGrounded_mem_Icc_of_mem_closure hN hy ⟨k.1 + 1, by omega⟩
  rwa [extendGrounded_succ y k.1 (by omega)] at hmem

/-- Truncated chamber $\mathcal{D}_{N,u} = \{y : \forall i, D_i(y) \ge u\}$. -/
def truncatedChamber (N : ℕ) (u : ℝ) : Set (Fin (N - 1) → ℝ) :=
  {y | ∀ i : Fin N, u ≤ cyclicGap N y i}

theorem truncatedChamber_def (N : ℕ) (u : ℝ) :
    truncatedChamber N u = {y | ∀ i : Fin N, u ≤ cyclicGap N y i} := by rfl

@[simp]
theorem mem_truncatedChamber {N : ℕ} {u : ℝ} {y : Fin (N - 1) → ℝ} :
    y ∈ truncatedChamber N u ↔ ∀ i : Fin N, u ≤ cyclicGap N y i := by rfl

theorem isClosed_truncatedChamber (N : ℕ) (u : ℝ) : IsClosed (truncatedChamber N u) := by
  have heq : truncatedChamber N u = ⋂ i : Fin N, (fun y ↦ cyclicGap N y i) ⁻¹' Ici u := by
    ext y; simp [mem_truncatedChamber]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_cyclicGap N i)

theorem convex_truncatedChamber (N : ℕ) (u : ℝ) : Convex ℝ (truncatedChamber N u) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_truncatedChamber] at hy₁ hy₂ ⊢
  intro i
  rw [cyclicGap_affine y₁ y₂ hab]
  calc u = (a + b) * u := by rw [hab, one_mul]
    _ = a * u + b * u := by ring
    _ ≤ a * cyclicGap N y₁ i + b * cyclicGap N y₂ i :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha) (mul_le_mul_of_nonneg_left (hy₂ i) hb)

theorem measurableSet_truncatedChamber (N : ℕ) (u : ℝ) : MeasurableSet (truncatedChamber N u) :=
  (isClosed_truncatedChamber N u).measurableSet

theorem truncatedChamber_subset_anchoredChamber {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) :
    truncatedChamber N u ⊆ anchoredChamber N := fun _ hy ↦
  (mem_anchoredChamber_iff_cyclicGap_pos hN).mpr fun i ↦ lt_of_lt_of_le hu (hy i)

theorem truncatedChamber_subset_closure {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    truncatedChamber N u ⊆ closure (anchoredChamber N) := fun _ hy ↦ by
  rw [closure_anchoredChamber hN]; exact fun i ↦ le_trans hu (hy i)

theorem isCompact_truncatedChamber {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    IsCompact (truncatedChamber N u) :=
  (isCompact_closure_anchoredChamber hN).of_isClosed_subset
    (isClosed_truncatedChamber N u) (truncatedChamber_subset_closure hN hu)

theorem equalConfig_mem_interior_truncatedChamber {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u < 1) :
    equalConfig N ∈ interior (truncatedChamber N u) := by
  let U : Set (Fin (N - 1) → ℝ) := ⋂ i : Fin N, (fun y ↦ cyclicGap N y i) ⁻¹' Ioi u
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (continuous_cyclicGap N i)
  have hU_sub : U ⊆ truncatedChamber N u := fun y hy i ↦ (mem_iInter.mp hy i).out.le
  exact interior_maximal hU_sub hU_open (mem_iInter.mpr fun i ↦ by
    simp [cyclicGap_equalConfig hN, hu])

theorem volume_truncatedChamber_pos {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u < 1) :
    0 < volume (truncatedChamber N u) :=
  (IsOpen.measure_pos volume isOpen_interior ⟨equalConfig N,
    equalConfig_mem_interior_truncatedChamber hN hu⟩).trans_le (measure_mono interior_subset)

/-! ### 3. Anchored Palm Hamiltonian and Palm Probability Measures -/

/-- Anchored Palm Hamiltonian $H_N(Y) = \sum_{0 \le i < j < N} g_N(Y_j - Y_i)$. -/
def palmEnergy (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i < j then periodicKernel a N (extendGrounded y j - extendGrounded y i) else 0

theorem palmEnergy_def (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) :
    palmEnergy a N y = ∑ i : Fin N, ∑ j : Fin N,
      if i < j then periodicKernel a N (extendGrounded y j - extendGrounded y i) else 0 := by rfl

theorem palmEnergy_eq_labeledEnergy (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) :
    palmEnergy a N y = labeledEnergy a N (extendGrounded y) := by
  simp only [palmEnergy_def, labeledEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, ← neg_sub (extendGrounded y j), periodicKernel_neg]
  · simp [hij]

theorem continuous_palmEnergy {a : ℝ} (ha0 : 0 < a) (N : ℕ) :
    Continuous (palmEnergy a N) := by
  have heq : palmEnergy a N = fun y ↦ labeledEnergy a N (extendGrounded y) :=
    funext (palmEnergy_eq_labeledEnergy a N)
  rw [heq]
  exact (continuous_labeledEnergy ha0 N).comp (continuous_pi fun i ↦ continuous_extendGrounded N i)

@[fun_prop]
theorem measurable_palmEnergy {a : ℝ} (ha0 : 0 < a) (N : ℕ) : Measurable (palmEnergy a N) :=
  (continuous_palmEnergy ha0 N).measurable

/-- Palm partition function $\int_{\mathcal{D}_N} e^{-\beta H_N(y)}\,dy$. -/
def palmPartitionFn (a β : ℝ) (N : ℕ) : ℝ :=
  ∫ y in anchoredChamber N, Real.exp (-β * palmEnergy a N y)

theorem palmPartitionFn_def (a β : ℝ) (N : ℕ) :
    palmPartitionFn a β N = ∫ y in anchoredChamber N, Real.exp (-β * palmEnergy a N y) := by rfl

private lemma integrableOn_closure_anchoredChamber_exp {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun y : Fin (N - 1) → ℝ ↦ Real.exp (-β * palmEnergy a N y))
      (closure (anchoredChamber N)) :=
  ((Real.continuous_exp.comp (continuous_const.mul (continuous_palmEnergy ha0 N))).continuousOn
    ).integrableOn_compact (isCompact_closure_anchoredChamber hN)

theorem palmPartitionFn_pos {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    0 < palmPartitionFn a β N :=
  setIntegral_exp_pos (continuous_palmEnergy ha0 N) β (isCompact_closure_anchoredChamber hN)
    subset_closure (measurableSet_anchoredChamber hN)
    ⟨equalConfig N, subset_closure (equalConfig_mem_anchoredChamber hN)⟩
    ((isOpen_anchoredChamber hN).measure_pos volume
      ⟨equalConfig N, equalConfig_mem_anchoredChamber hN⟩)
    ((measure_mono subset_closure).trans_lt
      (isCompact_closure_anchoredChamber hN).measure_lt_top).ne

/-- Particle-Palm probability measure on $\mathcal{D}_N \subset \mathbb{R}^{N-1}$. -/
def palmLaw (a β : ℝ) (N : ℕ) : Measure (Fin (N - 1) → ℝ) :=
  (volume.restrict (anchoredChamber N)).withDensity
    (fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / palmPartitionFn a β N))

theorem palmLaw_def (a β : ℝ) (N : ℕ) :
    palmLaw a β N = (volume.restrict (anchoredChamber N)).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / palmPartitionFn a β N)) := by rfl

theorem isProbabilityMeasure_palmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (palmLaw a β N) :=
  (gibbsLaw_prob_and_integral (measurable_palmEnergy ha0 N) β (palmPartitionFn a β N)
    (palmPartitionFn_def a β N) (palmPartitionFn_pos ha0 β hN)
    ((integrableOn_closure_anchoredChamber_exp ha0 β hN).mono_set subset_closure)).1

theorem integral_palmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (f : (Fin (N - 1) → ℝ) → ℝ) :
    ∫ y, f y ∂(palmLaw a β N) =
      (palmPartitionFn a β N)⁻¹ *
        ∫ y in anchoredChamber N, Real.exp (-β * palmEnergy a N y) * f y :=
  (gibbsLaw_prob_and_integral (measurable_palmEnergy ha0 N) β (palmPartitionFn a β N)
    (palmPartitionFn_def a β N) (palmPartitionFn_pos ha0 β hN)
    ((integrableOn_closure_anchoredChamber_exp ha0 β hN).mono_set subset_closure)).2 f

/-- Truncated Palm partition function $\int_{\mathcal{D}_{N,u}} e^{-\beta H_N(y)}\,dy$. -/
def truncatedPalmPartitionFn (a β : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∫ y in truncatedChamber N u, Real.exp (-β * palmEnergy a N y)

theorem truncatedPalmPartitionFn_def (a β : ℝ) (N : ℕ) (u : ℝ) :
    truncatedPalmPartitionFn a β N u =
      ∫ y in truncatedChamber N u, Real.exp (-β * palmEnergy a N y) := by rfl

theorem truncatedPalmPartitionFn_pos {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : 0 < truncatedPalmPartitionFn a β N u :=
  setIntegral_exp_pos (continuous_palmEnergy ha0 N) β (isCompact_truncatedChamber hN hu0)
    Subset.rfl (measurableSet_truncatedChamber N u)
    ⟨equalConfig N, interior_subset (equalConfig_mem_interior_truncatedChamber hN hu1)⟩
    (volume_truncatedChamber_pos hN hu1)
    (isCompact_truncatedChamber hN hu0).measure_lt_top.ne

/-- Truncated particle-Palm probability measure on $\mathcal{D}_{N,u} \subset \mathbb{R}^{N-1}$. -/
def truncatedPalmLaw (a β : ℝ) (N : ℕ) (u : ℝ) : Measure (Fin (N - 1) → ℝ) :=
  (volume.restrict (truncatedChamber N u)).withDensity
    (fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / truncatedPalmPartitionFn a β N u))

theorem truncatedPalmLaw_def (a β : ℝ) (N : ℕ) (u : ℝ) :
    truncatedPalmLaw a β N u = (volume.restrict (truncatedChamber N u)).withDensity
      (fun y ↦ ENNReal.ofReal
        (Real.exp (-β * palmEnergy a N y) / truncatedPalmPartitionFn a β N u)) := by rfl

theorem isProbabilityMeasure_truncatedPalmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    IsProbabilityMeasure (truncatedPalmLaw a β N u) :=
  (gibbsLaw_prob_and_integral (measurable_palmEnergy ha0 N) β (truncatedPalmPartitionFn a β N u)
    (truncatedPalmPartitionFn_def a β N u) (truncatedPalmPartitionFn_pos ha0 β hN hu0 hu1)
    ((integrableOn_closure_anchoredChamber_exp ha0 β hN).mono_set
      (truncatedChamber_subset_closure hN hu0))).1

theorem integral_truncatedPalmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (f : (Fin (N - 1) → ℝ) → ℝ) :
    ∫ y, f y ∂(truncatedPalmLaw a β N u) =
      (truncatedPalmPartitionFn a β N u)⁻¹ *
        ∫ y in truncatedChamber N u, Real.exp (-β * palmEnergy a N y) * f y :=
  (gibbsLaw_prob_and_integral (measurable_palmEnergy ha0 N) β (truncatedPalmPartitionFn a β N u)
    (truncatedPalmPartitionFn_def a β N u) (truncatedPalmPartitionFn_pos ha0 β hN hu0 hu1)
    ((integrableOn_closure_anchoredChamber_exp ha0 β hN).mono_set
      (truncatedChamber_subset_closure hN hu0))).2 f

/-! ### 4. Cyclic Re-rooting Symmetry and Mean Cyclic Gaps -/

/-- Cyclic gap rotation on anchored coordinates `Fin (N - 1) → ℝ`. -/
def cyclicRotate (N : ℕ) (y : Fin (N - 1) → ℝ) : Fin (N - 1) → ℝ :=
  fun k ↦ if hk : k.1 + 2 < N then y ⟨k.1 + 1, by omega⟩ - y ⟨0, by omega⟩
    else (N : ℝ) - y ⟨0, by omega⟩

theorem cyclicRotate_def (N : ℕ) (y : Fin (N - 1) → ℝ) :
    cyclicRotate N y = fun k ↦
      if hk : k.1 + 2 < N then y ⟨k.1 + 1, by omega⟩ - y ⟨0, by omega⟩
      else (N : ℝ) - y ⟨0, by omega⟩ := by rfl

theorem continuous_cyclicRotate (N : ℕ) : Continuous (cyclicRotate N) := by
  have heq : cyclicRotate N = fun y k ↦
      if hk : k.1 + 2 < N then y ⟨k.1 + 1, by omega⟩ - y ⟨0, by omega⟩
      else (N : ℝ) - y ⟨0, by omega⟩ := funext (cyclicRotate_def N)
  rw [heq]
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k.1 + 2 < N
  · simp only [hk, ↓reduceDIte]
    exact (continuous_apply _).sub (continuous_apply _)
  · simp only [hk, ↓reduceDIte]
    exact continuous_const.sub (continuous_apply _)

private lemma extendGrounded_cyclicRotate {N : ℕ} (hN : 2 ≤ N) (y : Fin (N - 1) → ℝ)
    (i : Fin N) :
    extendGrounded (cyclicRotate N y) i =
      if hi : i.1 + 1 < N then
        extendGrounded y ⟨i.1 + 1, hi⟩ - extendGrounded y ⟨1, by omega⟩
      else (N : ℝ) - extendGrounded y ⟨1, by omega⟩ := by
  by_cases hi0 : i.1 = 0
  · have hlt : i.1 + 1 < N := by omega
    have h1 : (⟨i.1 + 1, hlt⟩ : Fin N) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [hlt, ↓reduceDIte, extendGrounded_of_val_eq_zero _ hi0, h1, sub_self]
  · rw [extendGrounded_of_val_ne_zero _ hi0, cyclicRotate_def]
    have hy1 : extendGrounded y ⟨1, by omega⟩ = y ⟨0, by omega⟩ :=
      extendGrounded_of_val_ne_zero y (by simp)
    by_cases hiN : i.1 + 1 < N
    · have h2 : i.1 - 1 + 2 < N := by omega
      have hy_next : extendGrounded y ⟨i.1 + 1, hiN⟩ = y ⟨i.1 - 1 + 1, by omega⟩ := by
        rw [extendGrounded_of_val_ne_zero y (by simp)]
        exact congrArg y (Fin.ext (by dsimp; omega))
      simp only [h2, ↓reduceDIte, hiN, hy1, hy_next]
    · have h2 : ¬ (i.1 - 1 + 2 < N) := by omega
      simp only [h2, ↓reduceDIte, hiN, hy1]

theorem cyclicGap_cyclicRotate {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (i : Fin N) :
    cyclicGap N (cyclicRotate N y) i =
      cyclicGap N y ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩ := by
  rcases lt_or_ge N 2 with hN1 | hN2
  · have hNeq : N = 1 := by omega
    subst hNeq
    have hi0 : i = ⟨0, hN⟩ := Fin.ext (by have := i.2; omega)
    rw [hi0]
    have hm0 : (⟨((⟨0, hN⟩ : Fin 1).1 + 1) % 1, Nat.mod_lt _ hN⟩ : Fin 1) = ⟨0, hN⟩ :=
      Fin.ext (by simp)
    rw [hm0, cyclicGap_def, cyclicGap_def]
    simp only [Nat.zero_add, lt_self_iff_false, ↓reduceDIte]
    rw [extendGrounded_of_val_eq_zero _ rfl, extendGrounded_of_val_eq_zero _ rfl]
  · by_cases hi1 : i.1 + 1 < N
    · have hfin : (⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨i.1 + 1, hi1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi1)
      rw [hfin, cyclicGap_def, cyclicGap_def]
      simp only [hi1, ↓reduceDIte, extendGrounded_cyclicRotate hN2]
      by_cases hi2 : i.1 + 2 < N <;> · simp only [hi2, ↓reduceDIte]; ring
    · have hfin : (⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨0, hN⟩ :=
        Fin.ext (by dsimp; rw [show i.1 + 1 = N by omega, Nat.mod_self])
      rw [hfin, cyclicGap_def, cyclicGap_def]
      have hlt0 : (⟨0, hN⟩ : Fin N).1 + 1 < N := by dsimp; omega
      simp only [hi1, hlt0, ↓reduceDIte, extendGrounded_cyclicRotate hN2, extendGrounded_zero hN]
      ring

private def finShiftEquiv {N : ℕ} (hN : 1 ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv i := Fin.ext (by
    dsimp; have hi_lt := i.2
    by_cases hi : i.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + N - 1 = i.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    · have hiN : i.1 + 1 = N := by omega
      rw [hiN, Nat.mod_self, Nat.zero_add]
      rcases eq_or_ne N 1 with rfl | hN1
      · simp
      · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)]; omega)
  right_inv j := Fin.ext (by
    dsimp; have hj_lt := j.2
    by_cases hj : j.1 = 0
    · rw [hj, Nat.zero_add]
      rcases eq_or_ne N 1 with rfl | hN1
      · simp
      · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega),
          show N - 1 + 1 = N by omega, Nat.mod_self]
    · rw [show j.1 + N - 1 = (j.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j.1 - 1 < N by omega),
        show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj_lt])

private lemma forall_cyclicGap_cyclicRotate_iff {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ)
    (P : ℝ → Prop) :
    (∀ i : Fin N, P (cyclicGap N (cyclicRotate N y) i)) ↔ ∀ i : Fin N, P (cyclicGap N y i) := by
  simp only [cyclicGap_cyclicRotate hN]
  exact ⟨fun h j ↦ by
    have hj := h ((finShiftEquiv hN).symm j)
    have hfin : (⟨(((finShiftEquiv hN).symm j).1 + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = j :=
      (finShiftEquiv hN).apply_symm_apply j
    rwa [hfin] at hj, fun h i ↦ h _⟩

theorem cyclicRotate_mem_anchoredChamber_iff {N : ℕ} (hN : 1 ≤ N) {y : Fin (N - 1) → ℝ} :
    cyclicRotate N y ∈ anchoredChamber N ↔ y ∈ anchoredChamber N := by
  simp only [mem_anchoredChamber_iff_cyclicGap_pos hN]
  exact forall_cyclicGap_cyclicRotate_iff hN y (0 < ·)

theorem cyclicRotate_mem_truncatedChamber_iff {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    {y : Fin (N - 1) → ℝ} :
    cyclicRotate N y ∈ truncatedChamber N u ↔ y ∈ truncatedChamber N u := by
  simp only [mem_truncatedChamber]
  exact forall_cyclicGap_cyclicRotate_iff hN y (u ≤ ·)

theorem palmEnergy_cyclicRotate (a : ℝ) {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) :
    palmEnergy a N (cyclicRotate N y) = palmEnergy a N y := by
  rcases lt_or_ge N 2 with hN1 | hN2
  · have hNeq : N = 1 := by omega
    subst hNeq
    have hsub : cyclicRotate 1 y = y := funext fun k ↦ False.elim (by have := k.2; omega)
    rw [hsub]
  · rw [palmEnergy_eq_labeledEnergy, palmEnergy_eq_labeledEnergy]
    let σ := finShiftEquiv hN
    let c : ℝ := extendGrounded y ⟨1, hN2⟩
    let m : Fin N → ℤ := fun i ↦ if i.1 + 1 = N then 1 else 0
    have hext : extendGrounded (cyclicRotate N y) =
        fun i ↦ (extendGrounded y (σ i) - c) + (m i : ℝ) * (N : ℝ) := by
      ext i
      rw [extendGrounded_cyclicRotate hN2]
      by_cases hi : i.1 + 1 < N
      · have hσ : σ i = ⟨i.1 + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
        simp [hi, m, show i.1 + 1 ≠ N by omega, hσ, c]
      · have hi_eq : i.1 + 1 = N := by omega
        have hσ : σ i = ⟨0, hN⟩ := Fin.ext (by dsimp [σ, finShiftEquiv]; rw [hi_eq, Nat.mod_self])
        simp [m, hi_eq, hσ, extendGrounded_zero hN, c]; ring
    rw [hext, labeledEnergy_add_intCast, show (fun i ↦ extendGrounded y (σ i) - c) =
        fun i ↦ (extendGrounded y ∘ σ) i + (-c) by ext i; simp [sub_eq_add_neg],
      labeledEnergy_add_const, labeledEnergy_perm]

private lemma measurePreserving_shear_prod (m : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) ↦ (-p.1, fun j ↦ p.2 j - p.1))
      (volume.prod volume) (volume.prod volume) := by
  let f₁ : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (p.1, fun j ↦ p.2 j - p.1)
  let f₂ : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (-p.1, p.2)
  have hf₁m : Measurable f₁ := (continuous_fst.prodMk (continuous_pi fun j ↦
    ((continuous_apply j : Continuous fun z : Fin m → ℝ ↦ z j).comp continuous_snd).sub
      continuous_fst)).measurable
  have hf₁ : MeasurePreserving f₁ (volume.prod volume) (volume.prod volume) := by
    refine ⟨hf₁m, ?_⟩
    ext s hs
    rw [Measure.map_apply hf₁m hs, Measure.prod_apply (hf₁m hs), Measure.prod_apply hs]
    refine lintegral_congr_ae (ae_of_all _ fun r ↦ ?_)
    have hpre : Prod.mk r ⁻¹' (f₁ ⁻¹' s) =
        (fun z : Fin m → ℝ ↦ z + fun _ ↦ -r) ⁻¹' (Prod.mk r ⁻¹' s) := by
      ext z
      exact iff_of_eq (congrArg (· ∈ s) (Prod.ext rfl (funext fun j ↦ sub_eq_add_neg _ _)))
    dsimp only; rw [hpre]
    exact (measurePreserving_add_right volume (fun _ : Fin m ↦ -r)).measure_preimage
      ((measurable_prodMk_left hs).nullMeasurableSet)
  have hf₂ : MeasurePreserving f₂ (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  exact hf₂.comp hf₁

theorem measurePreserving_cyclicRotate_volume (N : ℕ) :
    MeasurePreserving (cyclicRotate N) volume volume := by
  rcases N with _ | _ | m
  · exact (MeasurePreserving.id volume).congr (continuous_cyclicRotate 0).measurable
      (ae_of_all _ fun y ↦ funext fun k ↦ False.elim (by have := k.2; omega))
  · exact (MeasurePreserving.id volume).congr (continuous_cyclicRotate 1).measurable
      (ae_of_all _ fun y ↦ funext fun k ↦ False.elim (by have := k.2; omega))
  · let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    let c : Fin (m + 1) → ℝ := fun k ↦ if k.1 + 2 < m + 2 then 0 else ((m + 2 : ℕ) : ℝ)
    have he₀ : MeasurePreserving e₀ volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he₁ : MeasurePreserving e₁ (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    have hshift : MeasurePreserving (· + c) volume volume := measurePreserving_add_right volume c
    have hcomp := ((hshift.comp he₁).comp (measurePreserving_shear_prod m)).comp he₀
    refine hcomp.congr (continuous_cyclicRotate (m + 2)).measurable (ae_of_all _ fun y ↦ ?_)
    ext k
    simp only [Function.comp_apply, Pi.add_apply, cyclicRotate_def, e₀, e₁,
      MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply]
    by_cases hk : k.1 + 2 < m + 2
    · have hk_lt : k.1 < m := by omega
      have hsucc : (Fin.last m).succAbove ⟨k.1, hk_lt⟩ = k := by
        ext; simp [Fin.succAbove, Fin.lt_def, hk_lt]
      rw [← hsucc, Fin.insertNth_apply_succAbove, hsucc]
      have h0s : (0 : Fin (m + 1)).succAbove ⟨k.1, hk_lt⟩ = ⟨k.1 + 1, by omega⟩ := by
        ext; simp [Fin.succAbove]
      simp only [c, hk, ↓reduceIte, ↓reduceDIte, h0s, add_zero, Fin.zero_eta]
    · have hk_lt := k.2
      have hklast : k = Fin.last m := Fin.ext (by simp; omega)
      rw [hklast, Fin.insertNth_apply_same]
      simp [c]; ring

private lemma measurable_palmDensity {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ) (Z : ℝ) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦
      ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / Z)) :=
  ((Real.continuous_exp.comp (continuous_const.mul
    (continuous_palmEnergy ha0 N))).div_const _).measurable.ennreal_ofReal

private lemma measurePreserving_cyclicRotate_withDensity {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {S : Set (Fin (N - 1) → ℝ)} (hS : MeasurableSet S)
    (hpre : cyclicRotate N ⁻¹' S = S) (Z : ℝ) :
    MeasurePreserving (cyclicRotate N)
      ((volume.restrict S).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / Z)))
      ((volume.restrict S).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / Z))) := by
  have hm := (continuous_cyclicRotate N).measurable
  refine ⟨hm, ?_⟩
  have hvol_res : (volume.restrict S).map (cyclicRotate N) = volume.restrict S := by
    have hmp := (measurePreserving_cyclicRotate_volume N).restrict_preimage hS
    rw [hpre] at hmp; exact hmp.map_eq
  let dens : (Fin (N - 1) → ℝ) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / Z)
  have hcomp : dens ∘ cyclicRotate N = dens := by
    ext y; dsimp [dens]; rw [palmEnergy_cyclicRotate a hN]
  calc ((volume.restrict S).withDensity dens).map (cyclicRotate N)
      = ((volume.restrict S).withDensity (dens ∘ cyclicRotate N)).map (cyclicRotate N) := by
          rw [hcomp]
    _ = ((volume.restrict S).map (cyclicRotate N)).withDensity dens :=
          Measure.map_withDensity_comp hm (measurable_palmDensity ha0 β N Z)
    _ = (volume.restrict S).withDensity dens := by rw [hvol_res]

theorem measurePreserving_cyclicRotate_palmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (cyclicRotate N) (palmLaw a β N) (palmLaw a β N) := by
  rw [palmLaw_def]
  exact measurePreserving_cyclicRotate_withDensity ha0 β hN (measurableSet_anchoredChamber hN)
    (Set.ext fun _ ↦ cyclicRotate_mem_anchoredChamber_iff hN) _

theorem measurePreserving_cyclicRotate_truncatedPalmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    MeasurePreserving (cyclicRotate N) (truncatedPalmLaw a β N u) (truncatedPalmLaw a β N u) := by
  rw [truncatedPalmLaw_def]
  exact measurePreserving_cyclicRotate_withDensity ha0 β hN (measurableSet_truncatedChamber N u)
    (Set.ext fun _ ↦ cyclicRotate_mem_truncatedChamber_iff hN) _

private lemma integral_cyclicGap_eq_one_of_measurePreserving {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure (Fin (N - 1) → ℝ)} [IsProbabilityMeasure μ]
    (hrot : MeasurePreserving (cyclicRotate N) μ μ)
    (hsupp : ∀ᵐ y ∂μ, y ∈ closure (anchoredChamber N)) (i : Fin N) :
    ∫ y, cyclicGap N y i ∂μ = 1 := by
  have hint : ∀ j : Fin N, Integrable (fun y ↦ cyclicGap N y j) μ := fun j ↦ by
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closure_anchoredChamber hN).exists_isMaxOn
      ⟨equalConfig N, subset_closure (equalConfig_mem_anchoredChamber hN)⟩
      (continuous_cyclicGap N j).abs.continuousOn
    refine Integrable.of_bound (continuous_cyclicGap N j).aestronglyMeasurable
      |cyclicGap N y₀ j| ?_
    filter_upwards [hsupp] with y hy
    simpa [Real.norm_eq_abs] using hy₀ hy
  have hstep : ∀ j : Fin N,
      ∫ y, cyclicGap N y j ∂μ = ∫ y, cyclicGap N y ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩ ∂μ := by
    intro j
    calc ∫ y, cyclicGap N y j ∂μ
        = ∫ y, cyclicGap N y j ∂(μ.map (cyclicRotate N)) := by rw [hrot.map_eq]
      _ = ∫ y, cyclicGap N (cyclicRotate N y) j ∂μ :=
          integral_map (continuous_cyclicRotate N).measurable.aemeasurable
            (continuous_cyclicGap N j).aestronglyMeasurable
      _ = ∫ y, cyclicGap N y ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩ ∂μ := by
          simp_rw [cyclicGap_cyclicRotate hN]
  have hconst : ∀ d : ℕ,
      ∫ y, cyclicGap N y ⟨d % N, Nat.mod_lt _ hN⟩ ∂μ = ∫ y, cyclicGap N y ⟨0, hN⟩ ∂μ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hfin : (⟨(d + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
          ⟨(d % N + 1) % N, Nat.mod_lt _ hN⟩ := Fin.ext (by simp [Nat.add_mod])
      calc ∫ y, cyclicGap N y ⟨(d + 1) % N, Nat.mod_lt _ hN⟩ ∂μ
          = ∫ y, cyclicGap N y ⟨(d % N + 1) % N, Nat.mod_lt _ hN⟩ ∂μ := by rw [hfin]
        _ = ∫ y, cyclicGap N y ⟨d % N, Nat.mod_lt _ hN⟩ ∂μ :=
            (hstep ⟨d % N, Nat.mod_lt _ hN⟩).symm
        _ = ∫ y, cyclicGap N y ⟨0, hN⟩ ∂μ := ih
  have hall : ∀ j : Fin N, ∫ y, cyclicGap N y j ∂μ = ∫ y, cyclicGap N y ⟨0, hN⟩ ∂μ := fun j ↦ by
    have hj : (⟨j.1 % N, Nat.mod_lt _ hN⟩ : Fin N) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    simpa [hj] using hconst j.1
  have hsum : (N : ℝ) * ∫ y, cyclicGap N y ⟨0, hN⟩ ∂μ = (N : ℝ) := by
    calc (N : ℝ) * ∫ y, cyclicGap N y ⟨0, hN⟩ ∂μ
        = ∑ _j : Fin N, ∫ y, cyclicGap N y ⟨0, hN⟩ ∂μ := by simp
      _ = ∑ j : Fin N, ∫ y, cyclicGap N y j ∂μ := Finset.sum_congr rfl fun j _ ↦ (hall j).symm
      _ = ∫ y, (∑ j : Fin N, cyclicGap N y j) ∂μ := (integral_finsetSum _ fun j _ ↦ hint j).symm
      _ = ∫ _y, (N : ℝ) ∂μ := integral_congr_ae (ae_of_all _ fun y ↦ sum_cyclicGap_eq hN y)
      _ = (N : ℝ) := by simp
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hall i]
  exact mul_left_cancel₀ hNpos (by linarith)

theorem integral_cyclicGap_palmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) : ∫ y, cyclicGap N y i ∂(palmLaw a β N) = 1 := by
  have := isProbabilityMeasure_palmLaw ha0 β hN
  exact integral_cyclicGap_eq_one_of_measurePreserving hN
    (measurePreserving_cyclicRotate_palmLaw ha0 β hN) (by
      rw [palmLaw_def, ae_withDensity_iff (measurable_palmDensity ha0 β N _)]
      filter_upwards [ae_restrict_mem (measurableSet_anchoredChamber hN)] with y hy _
      exact subset_closure hy) i

theorem integral_cyclicGap_truncatedPalmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (i : Fin N) :
    ∫ y, cyclicGap N y i ∂(truncatedPalmLaw a β N u) = 1 := by
  have := isProbabilityMeasure_truncatedPalmLaw ha0 β hN hu0 hu1
  exact integral_cyclicGap_eq_one_of_measurePreserving hN
    (measurePreserving_cyclicRotate_truncatedPalmLaw ha0 β hN u) (by
      rw [truncatedPalmLaw_def, ae_withDensity_iff (measurable_palmDensity ha0 β N _)]
      filter_upwards [ae_restrict_mem (measurableSet_truncatedChamber N u)] with y hy _
      exact truncatedChamber_subset_closure hN hu0 hy) i

end Papers.arxiv_2609_28503
