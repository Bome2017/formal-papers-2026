module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_08385.CyclicRotation
public import Papers.arxiv_2610_08385.Dictionary

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Linear Programming Quantities `Γ_r`, `Γ_r^∪`, and Sharp Bounds (Lemma 5)

Formalization of `\Gamma_r` (`\label{eq:gamma-r}`), `\Gamma_r^{\cup}` (`\label{eq:gamma-r-union}`),
positivity/rationality (`\label{rmk:gamma-r-positive-rational}`), and Lemma 5
(`\label{lemma:sharp-bound}`) with its union analog from Sections 1 and 2 of Andrei Smolensky,
*Cayley graph diameters for fixed cycle types are eventually quasipolynomial* (`arXiv:2610.08385`).

All results are proved under standard Lean axioms.

## Main declarations

- `IsSingleLPFeasible`, `IsUnionLPFeasible`, `union_lp_strong_duality`, `gammaUnion`,
  `zero_lt_gammaUnion`, `gammaUnion_isGreatest_real`, `exists_rat_optimal_unionLP`,
  `gammaClass`, `zero_lt_gammaClass`, `gammaClass_isGreatest_real`, `exists_rat_optimal_singleLP`,
  `union_sharp_bound_le`, `cycleClass_sharp_bound_le`, `union_sharp_bound_attained`,
  `cycleClass_sharp_bound_attained` (all inside `Papers.«arxiv-2610.08385»`).

## Source correspondence

- `conjugacy_diameter_porc.tex`: `\label{eq:gamma-r}`,
  `\label{rmk:gamma-r-positive-rational}`, `\label{lemma:sharp-bound}`, `\label{eq:gamma-r-union}`,
  and Section `\label{sec:conjugacy-classes-unions}`.
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. LP Feasibility, Strong Duality, and Optimal Values `Γ_r^∪` and `Γ_r` -/

section LPFeasibility

/-- Feasibility for the single-class LP defining `\Gamma_r`. -/
def IsSingleLPFeasible (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) {r : ℕ}
    (hr : 2 ≤ r) {K : Type*} [Semiring K] [PartialOrder K]
    (x : Fin (dictionary (cycleLengths lam) r hr
      (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
        (mem_cycleLengths_iff.mp hℓ))).length → K) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    ∀ ℓ : cycleLengths lam,
      ∑ i, ((dictionary (cycleLengths lam) r hr
        (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
          (mem_cycleLengths_iff.mp hℓ)))[i].word.resourceVec ℓ : K) *
        x i = (lam.count ℓ.1 : K)

/-- Unfolding lemma for `IsSingleLPFeasible`. -/
theorem isSingleLPFeasible_def (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) {r : ℕ}
    (hr : 2 ≤ r) {K : Type*} [Semiring K] [PartialOrder K]
    (x : Fin (dictionary (cycleLengths lam) r hr
      (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
        (mem_cycleLengths_iff.mp hℓ))).length → K) :
    IsSingleLPFeasible lam hlam hr x =
      ((∀ i, 0 ≤ x i) ∧
        ∀ ℓ : cycleLengths lam,
          ∑ i, ((dictionary (cycleLengths lam) r hr
            (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
              (mem_cycleLengths_iff.mp hℓ)))[i].word.resourceVec ℓ : K) *
            x i = (lam.count ℓ.1 : K)) :=
  by rfl

/-- Characterization of `IsSingleLPFeasible`. -/
@[simp, grind =]
theorem isSingleLPFeasible_iff {lam : Multiset ℕ} {hlam : IsNontrivialCycleType lam} {r : ℕ}
    {hr : 2 ≤ r} {K : Type*} [Semiring K] [PartialOrder K]
    {x : Fin (dictionary (cycleLengths lam) r hr
      (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
        (mem_cycleLengths_iff.mp hℓ))).length → K} :
    IsSingleLPFeasible lam hlam hr x ↔
      (∀ i, 0 ≤ x i) ∧
        ∀ ℓ : cycleLengths lam,
          ∑ i, ((dictionary (cycleLengths lam) r hr
            (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
              (mem_cycleLengths_iff.mp hℓ)))[i].word.resourceVec ℓ : K) *
            x i = (lam.count ℓ.1 : K) :=
  by rfl

/-- Feasibility for the union LP defining `\Gamma_r^{\cup}`. -/
def IsUnionLPFeasible (Λ : Finset (Multiset ℕ)) (J : Finset ℕ) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ)
    {r : ℕ} (hr : 2 ≤ r) {K : Type*} [Semiring K] [PartialOrder K]
    (x : Fin (dictionary J r hr hJ).length → K) (y : Λ → K) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j : Λ, y j = 1 ∧
    ∀ ℓ : J, ∑ i, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : K) * x i =
      ∑ j : Λ, y j * (j.1.count ℓ.1 : K)

/-- Unfolding lemma for `IsUnionLPFeasible`. -/
theorem isUnionLPFeasible_def (Λ : Finset (Multiset ℕ)) (J : Finset ℕ) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ)
    {r : ℕ} (hr : 2 ≤ r) {K : Type*} [Semiring K] [PartialOrder K]
    (x : Fin (dictionary J r hr hJ).length → K) (y : Λ → K) :
    IsUnionLPFeasible Λ J hJ hr x y =
      ((∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j : Λ, y j = 1 ∧
        ∀ ℓ : J, ∑ i, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : K) * x i =
          ∑ j : Λ, y j * (j.1.count ℓ.1 : K)) :=
  by rfl

/-- Characterization of `IsUnionLPFeasible`. -/
@[simp, grind =]
theorem isUnionLPFeasible_iff {Λ : Finset (Multiset ℕ)} {J : Finset ℕ}
    {hJ : ∀ ℓ ∈ J, 2 ≤ ℓ} {r : ℕ} {hr : 2 ≤ r} {K : Type*} [Semiring K] [PartialOrder K]
    {x : Fin (dictionary J r hr hJ).length → K} {y : Λ → K} :
    IsUnionLPFeasible Λ J hJ hr x y ↔
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j : Λ, y j = 1 ∧
        ∀ ℓ : J, ∑ i, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : K) * x i =
          ∑ j : Λ, y j * (j.1.count ℓ.1 : K) :=
  by rfl

private lemma isUnionLPFeasible_singleton_iff (lam : Multiset ℕ)
    (hlam : IsNontrivialCycleType lam) {r : ℕ} (hr : 2 ≤ r) {K : Type*} [Semiring K]
    [PartialOrder K] [ZeroLEOneClass K]
    (x : Fin (dictionary (cycleLengths lam) r hr
      (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
        (mem_cycleLengths_iff.mp hℓ))).length → K)
    (y : ({lam} : Finset (Multiset ℕ)) → K) :
    IsUnionLPFeasible {lam} (cycleLengths lam)
        (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
          (mem_cycleLengths_iff.mp hℓ)) hr x y ↔
      IsSingleLPFeasible lam hlam hr x ∧ y ⟨lam, Finset.mem_singleton_self lam⟩ = 1 := by
  let j₀ : ({lam} : Finset (Multiset ℕ)) := ⟨lam, Finset.mem_singleton_self lam⟩
  have huniq : ∀ j : ({lam} : Finset (Multiset ℕ)), j = j₀ := fun j ↦
    Subtype.ext (Finset.mem_singleton.mp j.2)
  have hsum : ∀ f : ({lam} : Finset (Multiset ℕ)) → K, ∑ j, f j = f j₀ := fun f ↦
    Finset.sum_eq_single j₀ (fun j _ hj ↦ (hj (huniq j)).elim)
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)
  rw [isUnionLPFeasible_iff, isSingleLPFeasible_iff]
  constructor
  · rintro ⟨hx, -, hysum, hres⟩
    have hy1 : y j₀ = 1 := (hsum y).symm.trans hysum
    refine ⟨⟨hx, fun ℓ ↦ ?_⟩, hy1⟩
    have hℓ := hres ℓ
    rwa [hsum (fun j ↦ y j * (j.1.count ℓ.1 : K)), hy1, one_mul] at hℓ
  · rintro ⟨⟨hx, hres⟩, hy1⟩
    refine ⟨hx, fun j ↦ ?_, (hsum y).trans hy1, fun ℓ ↦ ?_⟩
    · rw [huniq j, hy1]; exact zero_le_one
    · rw [hsum (fun j ↦ y j * (j.1.count ℓ.1 : K)), hy1, one_mul]
      exact hres ℓ

end LPFeasibility

section StrongDualitySection

open scoped Matrix

private noncomputable def unionLPMatrix (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) (K : Type*) [Ring K] :
    Matrix (Option J) (Fin (dictionary J r hr hJ).length ⊕ Λ) K :=
  Matrix.of fun row col ↦ match row, col with
    | none, .inl _ => 0
    | none, .inr _ => 1
    | some ℓ, .inl i => ((dictionary J r hr hJ)[i].word.resourceVec ℓ : K)
    | some ℓ, .inr j => -((j.1.count ℓ.1 : ℕ) : K)

private def unionLPRhs (J : Finset ℕ) (K : Type*) [Zero K] [One K] : Option J → K
  | none => 1
  | some _ => 0

private noncomputable def unionLPCost (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) (K : Type*) [Ring K] :
    Fin (dictionary J r hr hJ).length ⊕ Λ → K :=
  Sum.elim (fun i ↦ -((dictionary J r hr hJ)[i].targetCount : K)) (fun _ ↦ 0)

private lemma isPrimalFeasible_unionLP_iff {Λ : Finset (Multiset ℕ)} {J : Finset ℕ}
    {hJ : ∀ ℓ ∈ J, 2 ≤ ℓ} {r : ℕ} {hr : 2 ≤ r} {K : Type*} [CommRing K] [PartialOrder K]
    (z : Fin (dictionary J r hr hJ).length ⊕ Λ → K) :
    LinearProgramming.IsPrimalFeasible (unionLPMatrix Λ J hJ hr K) (unionLPRhs J K) z ↔
      IsUnionLPFeasible Λ J hJ hr (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)) := by
  rw [LinearProgramming.isPrimalFeasible_iff, isUnionLPFeasible_iff]
  have h0 : (unionLPMatrix Λ J hJ hr K *ᵥ z) none = ∑ j : Λ, z (.inr j) := by
    simp [unionLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hℓ : ∀ ℓ : J, (unionLPMatrix Λ J hJ hr K *ᵥ z) (some ℓ) =
      (∑ i, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : K) * z (.inl i)) -
        ∑ j : Λ, z (.inr j) * (j.1.count ℓ.1 : K) := fun ℓ ↦ by
    simp [unionLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg,
      mul_comm]
  refine ⟨fun ⟨hAz, hz0⟩ ↦ ⟨fun i ↦ hz0 (.inl i), fun j ↦ hz0 (.inr j), ?_, fun ℓ ↦ ?_⟩,
      fun ⟨hx, hy, hysum, hres⟩ ↦ ⟨funext fun row ↦ ?_, Sum.rec hx hy⟩⟩
  · simpa [h0, unionLPRhs] using congrFun hAz none
  · exact sub_eq_zero.mp (by simpa [hℓ, unionLPRhs] using congrFun hAz (some ℓ))
  · cases row with
    | none => simpa [h0, unionLPRhs] using hysum
    | some ℓ => simpa [hℓ, unionLPRhs, sub_eq_zero] using hres ℓ

private lemma unionLPCost_dotProduct {Λ : Finset (Multiset ℕ)} {J : Finset ℕ}
    {hJ : ∀ ℓ ∈ J, 2 ≤ ℓ} {r : ℕ} {hr : 2 ≤ r} {K : Type*} [CommRing K]
    (z : Fin (dictionary J r hr hJ).length ⊕ Λ → K) :
    unionLPCost Λ J hJ hr K ⬝ᵥ z =
      -∑ i, ((dictionary J r hr hJ)[i].targetCount : K) * z (.inl i) := by
  simp [unionLPCost, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]

private lemma unionLP_baseline_witness (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ (x₀ : Fin (dictionary J r hr hJ).length → ℚ) (y₀ : Λ → ℚ),
      IsUnionLPFeasible Λ J hJ hr x₀ y₀ ∧
      0 < ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x₀ i := by
  classical
  let lam₀ : Multiset ℕ := hΛne.choose
  have hlam₀_mem : lam₀ ∈ Λ := hΛne.choose_spec
  have hlam₀_nt : IsNontrivialCycleType lam₀ := hΛ lam₀ hlam₀_mem
  have hlam₀_ge2 : ∀ ℓ ∈ lam₀, 2 ≤ ℓ := ((isNontrivialCycleType_iff lam₀).mp hlam₀_nt).2
  let j₀ : Λ := ⟨lam₀, hlam₀_mem⟩
  let y₀ : Λ → ℚ := Pi.single j₀ 1
  let x₀ : Fin (dictionary J r hr hJ).length → ℚ := fun i ↦
    ∑ ℓ : J, if i = baselineEntryIndex J r hr hJ ℓ then
      (lam₀.count ℓ.1 : ℚ) / ((r + 1 : ℕ) : ℚ) else 0
  have hr1_ne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum_eval : ∀ f : Fin (dictionary J r hr hJ).length → ℚ, ∑ i, f i * x₀ i =
      ∑ ℓ : J, f (baselineEntryIndex J r hr hJ ℓ) *
        ((lam₀.count ℓ.1 : ℚ) / ((r + 1 : ℕ) : ℚ)) := fun f ↦ by
    simp_rw [x₀, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_eq_single (baselineEntryIndex J r hr hJ ℓ)
      (fun _ _ hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim) |>.trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  refine ⟨x₀, y₀, (isUnionLPFeasible_iff).mpr ⟨fun i ↦ Finset.sum_nonneg fun ℓ _ ↦
      by split_ifs <;> positivity, fun j ↦ by by_cases hj : j = j₀ <;> simp [y₀, hj],
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [y₀, Pi.single_eq_of_ne hj])
        (fun h ↦ (h (Finset.mem_univ j₀)).elim) |>.trans (by simp [y₀]), fun ℓ' ↦ ?_⟩, ?_⟩
  · rw [hsum_eval, Finset.sum_eq_single ℓ' (fun ℓ _ hne ↦ by
        rw [baselineEntryIndex_resourceVec, Pi.single_eq_of_ne hne.symm]; simp)
      (fun h ↦ (h (Finset.mem_univ ℓ')).elim)]
    rw [baselineEntryIndex_resourceVec, Pi.single_eq_same, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [y₀, Pi.single_eq_of_ne hj])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
    simp only [y₀, Pi.single_eq_same, one_mul]; push_cast; field_simp [hr1_ne]; rfl
  · have hnat : ∑ ℓ : J, (ℓ.1 - 1) * lam₀.count ℓ.1 = cycleTypeDefect lam₀ := by
      rw [cycleTypeDefect_eq_sum (fun ℓ hℓ ↦ Nat.le_of_lt (hlam₀_ge2 ℓ hℓ)),
        Finset.sum_coe_sort J (fun ℓ ↦ (ℓ - 1) * lam₀.count ℓ)]
      exact (Finset.sum_subset (fun ℓ hℓ ↦ hΛJ lam₀ hlam₀_mem ℓ (mem_cycleLengths_iff.mp hℓ))
        fun ℓ _ hnot ↦ by
          rw [Multiset.count_eq_zero.mpr (mt mem_cycleLengths_iff.mpr hnot), mul_zero]).symm
    have h1 : ∀ ℓ : J, ((dictionary J r hr hJ)[baselineEntryIndex J r hr hJ ℓ].targetCount : ℚ) *
        ((lam₀.count ℓ.1 : ℚ) / ((r + 1 : ℕ) : ℚ)) =
        (((ℓ.1 - 1) * lam₀.count ℓ.1 : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) := fun ℓ ↦ by
      rw [baselineEntryIndex_targetCount]; push_cast; ring
    rw [hsum_eval]
    simp_rw [h1, ← Finset.sum_div, ← Nat.cast_sum, hnat]
    have hpos : 0 < cycleTypeDefect lam₀ := cycleTypeDefect_pos_of_nontrivial hlam₀_nt
    positivity

private lemma unionLP_obj_le (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ)
    {r : ℕ} (hr : 2 ≤ r) {x : Fin (dictionary J r hr hJ).length → ℚ} {y : Λ → ℚ}
    (hfeas : IsUnionLPFeasible Λ J hJ hr x y) :
    ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x i ≤
      ((Finset.univ.sup (fun i : Fin (dictionary J r hr hJ).length ↦
        (dictionary J r hr hJ)[i].targetCount) : ℕ) : ℚ) * ((Λ.sup cycleCount : ℕ) : ℚ) := by
  rcases (isUnionLPFeasible_iff).mp hfeas with ⟨hx0, hy0, hysum, hres⟩
  have hsum_x : ∑ i, x i ≤ ((Λ.sup cycleCount : ℕ) : ℚ) := by
    have h1 : ∑ i, x i ≤
        ∑ i, ∑ ℓ : J, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℚ) * x i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos : (1 : ℚ) ≤ ∑ ℓ : J, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℚ) := by
        exact_mod_cast dictEntry_sum_resourceVec_pos (dictionary J r hr hJ)[i]
      simpa [Finset.sum_mul] using mul_le_mul_of_nonneg_right hpos (hx0 i)
    have h2 : (∑ i, ∑ ℓ : J, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℚ) * x i) =
        ∑ j : Λ, y j * ((cycleCount j.1 : ℕ) : ℚ) := by
      rw [Finset.sum_comm]; simp_rw [hres]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      have hnat : ∑ ℓ : J, j.1.count ℓ.1 = cycleCount j.1 := by
        rw [cycleCount_eq_sum, Finset.sum_coe_sort J (fun ℓ ↦ j.1.count ℓ)]
        exact (Finset.sum_subset (fun ℓ hℓ ↦ hΛJ j.1 j.2 ℓ (mem_cycleLengths_iff.mp hℓ))
          fun ℓ _ hnot ↦ Multiset.count_eq_zero.mpr (mt mem_cycleLengths_iff.mpr hnot)).symm
      exact_mod_cast hnat
    have h3 : ∑ j : Λ, y j * ((cycleCount j.1 : ℕ) : ℚ) ≤ ((Λ.sup cycleCount : ℕ) : ℚ) :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.le_sup (f := cycleCount) j.2)) (hy0 j)).trans_eq
        (by rw [← Finset.sum_mul, hysum, one_mul])
    exact h1.trans (h2.trans_le h3)
  set Smax : ℕ := Finset.univ.sup fun i : Fin (dictionary J r hr hJ).length ↦
    (dictionary J r hr hJ)[i].targetCount
  calc ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x i
    _ ≤ ∑ i, (Smax : ℚ) * x i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup (f := fun k :
          Fin (dictionary J r hr hJ).length ↦ (dictionary J r hr hJ)[k].targetCount)
          (Finset.mem_univ i))) (hx0 i)
    _ = (Smax : ℚ) * ∑ i, x i := (Finset.mul_sum _ _ _).symm
    _ ≤ (Smax : ℚ) * ((Λ.sup cycleCount : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left hsum_x (Nat.cast_nonneg _)

/-- Rational strong LP duality for the union linear program, transferring the rational dual
certificate to bound all real feasible points. -/
theorem union_lp_strong_duality (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ (x₀ : Fin (dictionary J r hr hJ).length → ℚ) (y₀ : Λ → ℚ),
      IsUnionLPFeasible Λ J hJ hr x₀ y₀ ∧
      0 < ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x₀ i ∧
      ∀ (x : Fin (dictionary J r hr hJ).length → ℝ) (y : Λ → ℝ),
        IsUnionLPFeasible Λ J hJ hr x y →
        ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℝ) * x i ≤
          ((∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x₀ i : ℚ) : ℝ) := by
  obtain ⟨x_b, y_b, hxy_b, hpos_b⟩ := unionLP_baseline_witness Λ J hΛne hΛ hΛJ hJ hr
  let Mq := unionLPMatrix Λ J hJ hr ℚ
  let bq := unionLPRhs J ℚ
  let cq := unionLPCost Λ J hJ hr ℚ
  have hbdd_q : BddBelow ((cq ⬝ᵥ ·) '' {z | LinearProgramming.IsPrimalFeasible Mq bq z}) := by
    refine ⟨-((Finset.univ.sup (fun i : Fin (dictionary J r hr hJ).length ↦
      (dictionary J r hr hJ)[i].targetCount) : ℕ) : ℚ) * ((Λ.sup cycleCount : ℕ) : ℚ), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hle := unionLP_obj_le Λ J hΛJ hJ hr ((isPrimalFeasible_unionLP_iff z).mp hz)
    change _ ≤ cq ⬝ᵥ z; dsimp only [cq]; rw [unionLPCost_dotProduct]; linarith
  obtain ⟨z_opt, u_opt, hz_opt, hu_opt, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
      ⟨Sum.elim x_b y_b, (isPrimalFeasible_unionLP_iff _).mpr hxy_b⟩ hbdd_q
  have hopt_le_b : cq ⬝ᵥ z_opt ≤ cq ⬝ᵥ Sum.elim x_b y_b :=
    hz_opt.le_dotProduct ((isPrimalFeasible_unionLP_iff _).mpr hxy_b)
  rw [unionLPCost_dotProduct, unionLPCost_dotProduct] at hopt_le_b
  have hpos_opt : 0 < ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * z_opt (.inl i) := by
    have : (∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * (Sum.elim x_b y_b) (.inl i)) =
        ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x_b i := rfl
    linarith
  refine ⟨fun i ↦ z_opt (.inl i), fun j ↦ z_opt (.inr j),
    (isPrimalFeasible_unionLP_iff z_opt).mp hz_opt.isPrimalFeasible, hpos_opt, fun x y hxy ↦ ?_⟩
  let u_r : Option J → ℝ := fun row ↦ ((u_opt row : ℚ) : ℝ)
  have hu_r : LinearProgramming.IsDualFeasible
      (unionLPMatrix Λ J hJ hr ℝ) (unionLPCost Λ J hJ hr ℝ) u_r := by
    rw [LinearProgramming.isDualFeasible_iff]
    intro col
    have hcast_lhs :
        ((unionLPMatrix Λ J hJ hr ℝ)ᵀ *ᵥ u_r) col = (((Mqᵀ *ᵥ u_opt) col : ℚ) : ℝ) := by
      simp only [Mq, unionLPMatrix, u_r, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_option]
      cases col <;> simp [Rat.cast_sum, Rat.cast_mul, Rat.cast_neg]
    have hcast_rhs : unionLPCost Λ J hJ hr ℝ col = ((cq col : ℚ) : ℝ) := by
      cases col <;> simp [cq, unionLPCost]
    rw [hcast_lhs, hcast_rhs]
    exact Rat.cast_le.mpr (hu_opt.isDualFeasible.le col)
  have hweak := LinearProgramming.weak_duality
    ((isPrimalFeasible_unionLP_iff (Sum.elim x y)).mpr hxy) hu_r
  have hbr_ur : unionLPRhs J ℝ ⬝ᵥ u_r = ((bq ⬝ᵥ u_opt : ℚ) : ℝ) := by
    simp [bq, u_r, unionLPRhs, dotProduct, Fintype.sum_option]
  change unionLPRhs J ℝ ⬝ᵥ u_r ≤ unionLPCost Λ J hJ hr ℝ ⬝ᵥ Sum.elim x y at hweak
  rw [hbr_ur, ← hgap, unionLPCost_dotProduct, unionLPCost_dotProduct, Rat.cast_neg] at hweak
  exact neg_le_neg_iff.mp hweak

/-- Optimal rational LP value `\Gamma_r^{\cup}` for a finite family `Λ` of nontrivial cycle
types (`\label{eq:gamma-r-union}`). -/
noncomputable def gammaUnion (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ)
    {r : ℕ} (hr : 2 ≤ r) : ℚ :=
  ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) *
    (union_lp_strong_duality Λ J hΛne hΛ hΛJ hJ hr).choose i

/-- `\Gamma_r^{\cup}` is strictly positive. -/
theorem zero_lt_gammaUnion (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) :
    0 < gammaUnion Λ J hΛne hΛ hΛJ hJ hr :=
  (union_lp_strong_duality Λ J hΛne hΛ hΛJ hJ hr).choose_spec.choose_spec.2.1

/-- Real maximization characterization of `gammaUnion`. -/
theorem gammaUnion_isGreatest_real (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) :
    IsGreatest
      { v : ℝ | ∃ (x : Fin (dictionary J r hr hJ).length → ℝ) (y : Λ → ℝ),
        IsUnionLPFeasible Λ J hJ hr x y ∧
          v = ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℝ) * x i }
      (gammaUnion Λ J hΛne hΛ hΛJ hJ hr : ℝ) := by
  let h := union_lp_strong_duality Λ J hΛne hΛ hΛJ hJ hr
  let x₀ := h.choose; let y₀ := h.choose_spec.choose; have hspec := h.choose_spec.choose_spec
  refine ⟨⟨fun i ↦ (x₀ i : ℝ), fun j ↦ (y₀ j : ℝ), ?_, ?_⟩, fun _ ⟨x, y, hxy, hv⟩ ↦
      hv ▸ hspec.2.2 x y hxy⟩
  · rcases (isUnionLPFeasible_iff).mp hspec.1 with ⟨hx, hy, hysum, hres⟩
    exact (isUnionLPFeasible_iff).mpr ⟨fun i ↦ Rat.cast_nonneg.mpr (hx i),
      fun j ↦ Rat.cast_nonneg.mpr (hy j), by exact_mod_cast hysum, fun ℓ ↦ by exact_mod_cast hres ℓ⟩
  · dsimp only
    rw [show gammaUnion Λ J hΛne hΛ hΛJ hJ hr =
      ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x₀ i from rfl]
    push_cast; rfl

/-- Rational attainment for the union LP. -/
theorem exists_rat_optimal_unionLP (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ (x : Fin (dictionary J r hr hJ).length → ℚ) (y : Λ → ℚ),
      IsUnionLPFeasible Λ J hJ hr x y ∧
      ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℚ) * x i =
        gammaUnion Λ J hΛne hΛ hΛJ hJ hr :=
  let h := union_lp_strong_duality Λ J hΛne hΛ hΛJ hJ hr
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, rfl⟩

/-- Optimal rational LP value `\Gamma_r` for a single nontrivial cycle type `lam`
(`\label{eq:gamma-r}`). -/
noncomputable def gammaClass (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) : ℚ :=
  gammaUnion {lam} (cycleLengths lam) (Finset.singleton_nonempty lam)
    (fun l hl ↦ (Finset.mem_singleton.mp hl) ▸ hlam)
    (fun l hl ℓ hℓ ↦ by rw [Finset.mem_singleton.mp hl] at hℓ; exact mem_cycleLengths_iff.mpr hℓ)
    (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ (mem_cycleLengths_iff.mp hℓ)) hr

/-- `\Gamma_r` is strictly positive. -/
theorem zero_lt_gammaClass (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) : 0 < gammaClass lam hlam hr :=
  zero_lt_gammaUnion {lam} (cycleLengths lam) (Finset.singleton_nonempty lam)
    (fun l hl ↦ (Finset.mem_singleton.mp hl) ▸ hlam)
    (fun l hl ℓ hℓ ↦ by rw [Finset.mem_singleton.mp hl] at hℓ; exact mem_cycleLengths_iff.mpr hℓ)
    (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ (mem_cycleLengths_iff.mp hℓ)) hr

/-- Real maximization characterization of `gammaClass`. -/
theorem gammaClass_isGreatest_real (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) :
    IsGreatest
      { v : ℝ | ∃ x : Fin (dictionary (cycleLengths lam) r hr
          (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
            (mem_cycleLengths_iff.mp hℓ))).length → ℝ,
        IsSingleLPFeasible lam hlam hr x ∧
          v = ∑ i, ((dictionary (cycleLengths lam) r hr
            (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
              (mem_cycleLengths_iff.mp hℓ)))[i].targetCount : ℝ) * x i }
      (gammaClass lam hlam hr : ℝ) := by
  have hG := gammaUnion_isGreatest_real {lam} (cycleLengths lam) (Finset.singleton_nonempty lam)
    (fun l hl ↦ (Finset.mem_singleton.mp hl) ▸ hlam)
    (fun l hl ℓ hℓ ↦ by rw [Finset.mem_singleton.mp hl] at hℓ; exact mem_cycleLengths_iff.mpr hℓ)
    (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ (mem_cycleLengths_iff.mp hℓ)) hr
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, hxy, hv⟩ := hG.1
    exact ⟨x, ((isUnionLPFeasible_singleton_iff lam hlam hr x y).mp hxy).1, hv⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hG.2 ⟨x, fun _ ↦ 1, (isUnionLPFeasible_singleton_iff lam hlam hr x _).mpr ⟨hx, rfl⟩,
      rfl⟩

/-- Rational attainment for the single-class LP. -/
theorem exists_rat_optimal_singleLP (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ x : Fin (dictionary (cycleLengths lam) r hr
        (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
          (mem_cycleLengths_iff.mp hℓ))).length → ℚ,
      IsSingleLPFeasible lam hlam hr x ∧
      ∑ i, ((dictionary (cycleLengths lam) r hr
        (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ
          (mem_cycleLengths_iff.mp hℓ)))[i].targetCount : ℚ) * x i =
        gammaClass lam hlam hr := by
  obtain ⟨x, y, hxy, hobj⟩ := exists_rat_optimal_unionLP {lam} (cycleLengths lam)
    (Finset.singleton_nonempty lam)
    (fun l hl ↦ (Finset.mem_singleton.mp hl) ▸ hlam)
    (fun l hl ℓ hℓ ↦ by rw [Finset.mem_singleton.mp hl] at hℓ; exact mem_cycleLengths_iff.mpr hℓ)
    (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ (mem_cycleLengths_iff.mp hℓ)) hr
  exact ⟨x, ((isUnionLPFeasible_singleton_iff lam hlam hr x y).mp hxy).1, hobj⟩

end StrongDualitySection

/-! ### 2. Lower Bound in Lemma 5 (`s ≤ q * Γ_r` and `s ≤ t * Γ_r^∪`) -/

section LowerBound

private lemma sum_countP_mul_eq {Λ : Finset (Multiset ℕ)} {n : ℕ}
    (gs : List (Equiv.Perm (Fin n))) (hgs : ∀ g ∈ gs, g ∈ unionCycleClass Λ n)
    (f : Multiset ℕ → ℕ) :
    ∑ j : Λ, gs.countP (fun g ↦ decide (g.cycleType = j.1)) * f j.1 =
      (gs.map fun g ↦ f g.cycleType).sum := by
  classical
  induction gs with
  | nil => simp
  | cons g gs' ih =>
    have hg_ct : g.cycleType ∈ Λ :=
      let ⟨lam, hlam, heq⟩ := mem_unionCycleClass_iff.mp (hgs g List.mem_cons_self)
      heq ▸ hlam
    let j₀ : Λ := ⟨g.cycleType, hg_ct⟩
    have ih' := ih fun x hx ↦ hgs x (List.mem_cons_of_mem _ hx)
    have hsplit : (∑ j : Λ, (g :: gs').countP (fun a ↦ decide (a.cycleType = j.1)) * f j.1) =
        (∑ j : Λ, gs'.countP (fun a ↦ decide (a.cycleType = j.1)) * f j.1) +
          ∑ j : Λ, if j = j₀ then f g.cycleType else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [List.countP_cons]
      by_cases hj : j = j₀
      · subst hj; simp [j₀, add_mul]
      · have hne : g.cycleType ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
        simp [hne, hj]
    have h1 : (∑ j : Λ, if j = j₀ then f g.cycleType else 0) = f g.cycleType :=
      Finset.sum_eq_single j₀ (fun _ _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj h).elim)
        (fun h ↦ (h (Finset.mem_univ j₀)).elim) |>.trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    rw [hsplit, ih', h1, List.map_cons, List.sum_cons, add_comm]

/-- Union version of Lemma 5 part 1: every factorization of a permutation of cycle type `r ^ s`
into a nonempty list `gs` of generators from `unionCycleClass Λ n` satisfies
`s ≤ gs.length * gammaUnion ...`. -/
theorem union_sharp_bound_le (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ)
    {r : ℕ} (hr : 2 ≤ r) {n s : ℕ} (gs : List (Equiv.Perm (Fin n))) (hgs_ne : gs ≠ [])
    (hgs_mem : ∀ g ∈ gs, g ∈ unionCycleClass Λ n)
    (hprod : gs.prod.cycleType = Multiset.replicate s r) :
    (s : ℚ) ≤ (gs.length : ℚ) * gammaUnion Λ J hΛne hΛ hΛJ hJ hr := by
  have hgs_ct : ∀ g ∈ gs, ∀ ℓ ∈ g.cycleType, ℓ ∈ J := fun g hg ℓ hℓ ↦
    let ⟨lam, hlam, heq⟩ := mem_unionCycleClass_iff.mp (hgs_mem g hg)
    hΛJ lam hlam ℓ (heq ▸ hℓ)
  let w := ConstituentWord.ofGeneratorList J gs hgs_ct
  have hw_tgt : w.HasTargetType r s := by
    rw [ConstituentWord.hasTargetType_iff, ConstituentWord.ofGeneratorList_val, hprod]
  obtain ⟨z, hz_res, hz_count⟩ := finite_domination_multiplicities hr hJ w hw_tgt
  let q : Λ → ℕ := fun j ↦ gs.countP (fun g ↦ decide (g.cycleType = j.1))
  have hq_sum : ∑ j : Λ, q j = gs.length := by
    simpa [q] using sum_countP_mul_eq gs hgs_mem (fun _ ↦ 1)
  have hq_res : ∀ ℓ : ℕ, ∑ j : Λ, q j * j.1.count ℓ = (gs.map fun g ↦ g.cycleType.count ℓ).sum :=
    fun ℓ ↦ sum_countP_mul_eq gs hgs_mem (fun lam ↦ lam.count ℓ)
  have ht_pos : (0 : ℝ) < (gs.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hgs_ne)
  have ht_ne : (gs.length : ℝ) ≠ 0 := ht_pos.ne'
  let x : Fin (dictionary J r hr hJ).length → ℝ := fun i ↦ (z i : ℝ) / (gs.length : ℝ)
  let y : Λ → ℝ := fun j ↦ (q j : ℝ) / (gs.length : ℝ)
  have hfeas : IsUnionLPFeasible Λ J hJ hr x y := by
    rw [isUnionLPFeasible_iff]
    refine ⟨fun i ↦ by positivity, fun j ↦ by positivity, ?_, fun ℓ ↦ ?_⟩
    · simp only [y, ← Finset.sum_div]; rw [← Nat.cast_sum, hq_sum, div_self ht_ne]
    · have hres_nat : (∑ i, z i * (dictionary J r hr hJ)[i].word.resourceVec ℓ) =
          ∑ j : Λ, q j * j.1.count ℓ.1 := by
        have h1 := congrFun hz_res ℓ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, ConstituentWord.ofGeneratorList_resourceVec, ← hq_res ℓ.1]
      have hres_real : (∑ i, (z i : ℝ) * ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℝ)) =
          ∑ j : Λ, (q j : ℝ) * (j.1.count ℓ.1 : ℝ) := by exact_mod_cast hres_nat
      calc ∑ i, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℝ) * x i
        _ = (∑ i, (z i : ℝ) * ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℝ)) /
              (gs.length : ℝ) := by
            simp only [x, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ j : Λ, (q j : ℝ) * (j.1.count ℓ.1 : ℝ)) / (gs.length : ℝ) := by rw [hres_real]
        _ = ∑ j : Λ, y j * (j.1.count ℓ.1 : ℝ) := by
            simp only [y, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hle_max := (gammaUnion_isGreatest_real Λ J hΛne hΛ hΛJ hJ hr).2 ⟨x, y, hfeas, rfl⟩
  have hbound_real : (s : ℝ) ≤ (gs.length : ℝ) * (gammaUnion Λ J hΛne hΛ hΛJ hJ hr : ℝ) := by
    have hs_real : (s : ℝ) ≤ ∑ i, (z i : ℝ) * ((dictionary J r hr hJ)[i].targetCount : ℝ) := by
      exact_mod_cast hz_count
    have hmul_obj : (∑ i, (z i : ℝ) * ((dictionary J r hr hJ)[i].targetCount : ℝ)) =
        (gs.length : ℝ) * ∑ i, ((dictionary J r hr hJ)[i].targetCount : ℝ) * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x]; field_simp [ht_ne]
    exact (hs_real.trans_eq hmul_obj).trans (mul_le_mul_of_nonneg_left hle_max ht_pos.le)
  exact Rat.cast_le.mp (by exact_mod_cast hbound_real)

/-- Lemma 5 part 1 (`\label{lemma:sharp-bound}`): every factorization of a permutation of cycle
type `r ^ s` into a nonempty list `gs` of generators from `cycleClass lam n` satisfies
`s ≤ gs.length * gammaClass lam hlam hr`. -/
theorem cycleClass_sharp_bound_le (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) {n s : ℕ} (gs : List (Equiv.Perm (Fin n))) (hgs_ne : gs ≠ [])
    (hgs_mem : ∀ g ∈ gs, g ∈ cycleClass lam n)
    (hprod : gs.prod.cycleType = Multiset.replicate s r) :
    (s : ℚ) ≤ (gs.length : ℚ) * gammaClass lam hlam hr :=
  union_sharp_bound_le {lam} (cycleLengths lam) (Finset.singleton_nonempty lam)
    (fun l hl ↦ (Finset.mem_singleton.mp hl) ▸ hlam)
    (fun l hl ℓ hℓ ↦ by rw [Finset.mem_singleton.mp hl] at hℓ; exact mem_cycleLengths_iff.mpr hℓ)
    (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ (mem_cycleLengths_iff.mp hℓ))
    hr gs hgs_ne (fun g hg ↦ mem_unionCycleClass_iff.mpr
      ⟨lam, Finset.mem_singleton_self lam, mem_cycleClass_iff.mp (hgs_mem g hg)⟩) hprod

end LowerBound

/-! ### 3. Finite Attainment in Lemma 5 (`t_r / K_r = 1 / Γ_r`) -/

section FiniteAttainment

private lemma exists_nat_eq_mul_of_nonneg_of_den_dvd {Q : ℕ} {q : ℚ}
    (hq : 0 ≤ q) (hdvd : q.den ∣ Q) : ∃ m : ℕ, (m : ℚ) = (Q : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  refine ⟨q.num.toNat * k, ?_⟩
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have htoNat : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  calc ((q.num.toNat * k : ℕ) : ℚ)
    _ = (q.num : ℚ) * (k : ℚ) := by push_cast; rw [htoNat]
    _ = ((q.den * k : ℕ) : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
        push_cast; field_simp [hden_ne]
    _ = (Q : ℚ) * q := by rw [← hk, Rat.num_div_den]

private def listWordDeg {J : Finset ℕ} {r : ℕ} : List (DictEntry J r) → ℕ
  | [] => 0
  | e :: es => e.deg + listWordDeg es

private def listWord {J : Finset ℕ} {r : ℕ} :
    ∀ es : List (DictEntry J r), ConstituentWord J (Fin (listWordDeg es))
  | [] => ConstituentWord.empty J (Fin 0)
  | e :: es => (e.word.sum (listWord es)).relabel finSumFinEquiv

private lemma listWord_resourceVec {J : Finset ℕ} {r : ℕ} :
    ∀ (es : List (DictEntry J r)) (ℓ : J),
      (listWord es).resourceVec ℓ = (es.map fun e ↦ e.word.resourceVec ℓ).sum
  | [], _ => by
    change (ConstituentWord.empty J (Fin 0)).resourceVec _ = 0
    rw [ConstituentWord.empty_resourceVec, Pi.zero_apply]
  | e :: es, ℓ => by
    change ((e.word.sum (listWord es)).relabel finSumFinEquiv).resourceVec ℓ = _
    rw [ConstituentWord.relabel_resourceVec, ConstituentWord.sum_resourceVec, Pi.add_apply,
      listWord_resourceVec es ℓ, List.map_cons, List.sum_cons]

private lemma listWord_hasTargetType {J : Finset ℕ} {r : ℕ} :
    ∀ es : List (DictEntry J r), (listWord es).HasTargetType r (es.map DictEntry.targetCount).sum
  | [] => by
    change (ConstituentWord.empty J (Fin 0)).HasTargetType r 0
    exact ConstituentWord.empty_hasTargetType r
  | e :: es => by
    change ((e.word.sum (listWord es)).relabel finSumFinEquiv).HasTargetType r _
    rw [ConstituentWord.relabel_hasTargetType_iff, List.map_cons, List.sum_cons]
    exact ConstituentWord.sum_hasTargetType e.hasTargetType (listWord_hasTargetType es)

private lemma sum_map_toList_attach {α : Type*} (s : Finset α) (f : s → ℕ) :
    (s.attach.toList.map f).sum = ∑ j : s, f j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma sum_flatMap_replicate_map {α β : Type*} (L : List α)
    (count : α → ℕ) (g : α → β) (val : β → ℕ) :
    ((L.flatMap fun a ↦ List.replicate (count a) (g a)).map val).sum =
      (L.map fun a ↦ count a * val (g a)).sum := by
  induction L with
  | nil => simp
  | cons a ls ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_finRange_flatMap_replicate {α : Type*} {k : ℕ} (z : Fin k → ℕ)
    (g : Fin k → α) (val : α → ℕ) :
    (((List.finRange k).flatMap fun i ↦ List.replicate (z i) (g i)).map val).sum =
      ∑ i : Fin k, z i * val (g i) := by
  rw [sum_flatMap_replicate_map, ← List.ofFn_eq_map, List.sum_ofFn]

/-- Union version of Lemma 5 part 2: `1 / gammaUnion ...` is attained by a finite factorization
of a permutation of cycle type `r ^ K_r` into `t_r` generators from `unionCycleClass Λ N_r`. -/
theorem union_sharp_bound_attained (Λ : Finset (Multiset ℕ)) (J : Finset ℕ)
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hΛJ : ∀ lam ∈ Λ, ∀ ℓ ∈ lam, ℓ ∈ J) (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ (K_r t_r N_r : ℕ), 0 < K_r ∧ 0 < t_r ∧ 0 < N_r ∧
      ∃ gs : List (Equiv.Perm (Fin N_r)),
        gs.length = t_r ∧
        (∀ g ∈ gs, g ∈ unionCycleClass Λ N_r) ∧
        gs.prod.cycleType = Multiset.replicate K_r r ∧
        (t_r : ℚ) / (K_r : ℚ) = 1 / gammaUnion Λ J hΛne hΛ hΛJ hJ hr := by
  obtain ⟨x, y, hxy, hobj⟩ := exists_rat_optimal_unionLP Λ J hΛne hΛ hΛJ hJ hr
  rcases (isUnionLPFeasible_iff).mp hxy with ⟨hx0, hy0, hysum, hres⟩
  let ι := Fin (dictionary J r hr hJ).length
  let Q : ℕ := (∏ i : ι, (x i).den) * (∏ j : Λ, (y j).den)
  have hQ_pos : 0 < Q := Nat.mul_pos
    (Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (x i).den_nz)
    (Finset.prod_pos fun j _ ↦ Nat.pos_of_ne_zero (y j).den_nz)
  choose z hz_eq using fun i : ι ↦ exists_nat_eq_mul_of_nonneg_of_den_dvd (Q := Q) (hx0 i)
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  choose q hq_eq using fun j : Λ ↦ exists_nat_eq_mul_of_nonneg_of_den_dvd (Q := Q) (hy0 j)
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hq_sum : ∑ j : Λ, q j = Q := by
    refine Nat.cast_injective (R := ℚ) ?_
    rw [Nat.cast_sum]; simp_rw [hq_eq]; rw [← Finset.mul_sum, hysum, mul_one]
  have hz_res_nat : ∀ ℓ : J, ∑ i : ι, z i * (dictionary J r hr hJ)[i].word.resourceVec ℓ =
      ∑ j : Λ, q j * j.1.count ℓ.1 := fun ℓ ↦ by
    refine Nat.cast_injective (R := ℚ) ?_
    push_cast
    calc ∑ i : ι, (z i : ℚ) * ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℚ)
      _ = (Q : ℚ) * ∑ i : ι, ((dictionary J r hr hJ)[i].word.resourceVec ℓ : ℚ) * x i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hz_eq]; ring
      _ = (Q : ℚ) * ∑ j : Λ, y j * (j.1.count ℓ.1 : ℚ) := by rw [hres ℓ]
      _ = ∑ j : Λ, (q j : ℚ) * (j.1.count ℓ.1 : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hq_eq]; ring
  let S : ℕ := ∑ i : ι, z i * (dictionary J r hr hJ)[i].targetCount
  have hS_eq : (S : ℚ) = (Q : ℚ) * gammaUnion Λ J hΛne hΛ hΛJ hJ hr := by
    dsimp only [S]; push_cast; simp_rw [hz_eq, mul_assoc, mul_comm (x _)]
    rw [← Finset.mul_sum, hobj]
  have hgamma_pos : 0 < gammaUnion Λ J hΛne hΛ hΛJ hJ hr :=
    zero_lt_gammaUnion Λ J hΛne hΛ hΛJ hJ hr
  have hS_pos : 0 < S :=
    Nat.cast_pos.mp (show (0 : ℚ) < (S : ℚ) by rw [hS_eq]; positivity)
  let entries : List (DictEntry J r) := (List.finRange (dictionary J r hr hJ).length).flatMap
    fun i ↦ List.replicate (z i) (dictionary J r hr hJ)[i]
  let w := listWord entries
  have hw_tgt : w.HasTargetType r S := by
    have hsum_S : (entries.map DictEntry.targetCount).sum = S :=
      sum_finRange_flatMap_replicate z (fun i ↦ (dictionary J r hr hJ)[i]) DictEntry.targetCount
    simpa [hsum_S] using listWord_hasTargetType entries
  have hw_ne : w.factors ≠ [] := fun hnil ↦ by
    have hct := (w.hasTargetType_iff r S).mp hw_tgt
    rw [show w.val = 1 by simp [ConstituentWord.val_def, hnil], Equiv.Perm.cycleType_one] at hct
    have hcard := congrArg Multiset.card hct
    simp only [Multiset.card_zero, Multiset.card_replicate] at hcard; omega
  let types : List (Multiset ℕ) := Λ.attach.toList.flatMap fun j ↦ List.replicate (q j) j.1
  have htypes_len : types.length = Q := by
    simp only [types, List.length_flatMap, List.length_replicate]
    rw [show (Λ.attach.toList.map fun j : Λ ↦ q j) = Λ.attach.toList.map q from rfl,
      sum_map_toList_attach, hq_sum]
  have htypes_mem : ∀ lam ∈ types, lam ∈ Λ := fun lam hlam ↦ by
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hlam
    exact (List.eq_of_mem_replicate hj) ▸ j.2
  have hw_res : ∀ ℓ : J, w.resourceVec ℓ = (types.map fun lam ↦ lam.count ℓ.1).sum := fun ℓ ↦ by
    have h1 : w.resourceVec ℓ = ∑ i : ι, z i * (dictionary J r hr hJ)[i].word.resourceVec ℓ := by
      dsimp only [w, entries]
      rw [listWord_resourceVec, sum_finRange_flatMap_replicate]
    have h2 : (types.map fun lam ↦ lam.count ℓ.1).sum = ∑ j : Λ, q j * j.1.count ℓ.1 := by
      rw [← sum_map_toList_attach Λ (fun j ↦ q j * j.1.count ℓ.1)]
      exact sum_flatMap_replicate_map Λ.attach.toList q Subtype.val (·.count ℓ.1)
    rw [h1, h2, hz_res_nat ℓ]
  obtain ⟨hN_pos, _, gs, hgs_len, hgs_mem, hgs_prod⟩ := cyclic_rotation_factorization w hw_ne hw_tgt
    types (fun lam hlam ↦ hΛJ lam (htypes_mem lam hlam)) hw_res
  let K : ℕ := w.factors.length
  have hK_pos : 0 < K := List.length_pos_of_ne_nil hw_ne
  refine ⟨K * S, K * Q, K * listWordDeg entries, Nat.mul_pos hK_pos hS_pos,
    Nat.mul_pos hK_pos hQ_pos, hN_pos, gs, hgs_len.trans (by rw [htypes_len]),
    fun g hg ↦ mem_unionCycleClass_iff.mpr ⟨g.cycleType, htypes_mem _ (hgs_mem g hg), rfl⟩,
    hgs_prod, ?_⟩
  push_cast; rw [hS_eq]
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hQ_ne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
  have hgam_ne : gammaUnion Λ J hΛne hΛ hΛJ hJ hr ≠ 0 := hgamma_pos.ne'
  field_simp [hK_ne, hQ_ne, hgam_ne]

/-- Lemma 5 part 2 (`\label{lemma:sharp-bound}`): `1 / gammaClass lam hlam hr` is attained by a
finite factorization of a permutation of cycle type `r ^ K_r` into `t_r` generators from
`cycleClass lam N_r`. -/
theorem cycleClass_sharp_bound_attained (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ (K_r t_r N_r : ℕ), 0 < K_r ∧ 0 < t_r ∧ 0 < N_r ∧
      ∃ gs : List (Equiv.Perm (Fin N_r)),
        gs.length = t_r ∧
        (∀ g ∈ gs, g ∈ cycleClass lam N_r) ∧
        gs.prod.cycleType = Multiset.replicate K_r r ∧
        (t_r : ℚ) / (K_r : ℚ) = 1 / gammaClass lam hlam hr := by
  obtain ⟨K_r, t_r, N_r, hK, ht, hN, gs, hlen, hmem, hprod, hratio⟩ :=
    union_sharp_bound_attained {lam} (cycleLengths lam) (Finset.singleton_nonempty lam)
      (fun l hl ↦ (Finset.mem_singleton.mp hl) ▸ hlam)
      (fun l hl ℓ hℓ ↦ by rw [Finset.mem_singleton.mp hl] at hℓ; exact mem_cycleLengths_iff.mpr hℓ)
      (fun ℓ hℓ ↦ ((isNontrivialCycleType_iff lam).mp hlam).2 ℓ (mem_cycleLengths_iff.mp hℓ)) hr
  refine ⟨K_r, t_r, N_r, hK, ht, hN, gs, hlen, fun g hg ↦ ?_, hprod, hratio⟩
  obtain ⟨l, hl, hct⟩ := mem_unionCycleClass_iff.mp (hmem g hg)
  rw [Finset.mem_singleton.mp hl] at hct
  exact mem_cycleClass_iff.mpr hct

end FiniteAttainment

end Papers.arxiv_2610_08385
