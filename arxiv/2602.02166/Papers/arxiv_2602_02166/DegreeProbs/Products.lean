module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.DegreeProbs.FactOne

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Finite Independence Identities and Product Approximations

This module develops finite independence expansions and exponential product approximations
(equations `(T)`, `(H)`, and uniform subset products) from Section 3.1 of Bloznelis
(`arXiv:2602.02166`).

## Main declarations

* **Finite independence identities**: `probReal_activeCommCount_eq_zero`,
  `probReal_pair_activeCommCount_eq_zero`, `probReal_activeCommCount_eq`,
  `probReal_minDegActiveCommCount_eq`, `probReal_pair_minDegActiveCommCount_eq`.
* **Product approximations**: `tendsto_prod_one_sub_div_mul_exp`,
  `tendsto_probReal_activeCommCount_eq_zero_mul_exp`, `tendsto_prod_two_zero_mul_exp`,
  `tendsto_prod_two_zero_formula_mul_exp`, `tendsto_uniform_prod_one_sub_div`,
  `isBigO_uniform_one_sub_prod_one_sub_div`, `tendsto_uniform_prod_two_zero`,
  `isBigO_uniform_one_sub_prod_two_zero`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.1 (equations `\ref{T}`, `\ref{H}`, `\ref{2026-01-10+1}`, and `\ref{2026-01-10+2}`):
  `tendsto_prod_one_sub_div_mul_exp`, `tendsto_probReal_activeCommCount_eq_zero_mul_exp`,
  `tendsto_prod_two_zero_formula_mul_exp`, `tendsto_prod_two_zero_mul_exp`,
  `isBigO_uniform_one_sub_prod_one_sub_div`, `isBigO_uniform_one_sub_prod_two_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 3. Finite Independence Identities for Community Counters -/

section FiniteIndepIdentities

private lemma probReal_iInter_simpleGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (s : Fin m → Set (SimpleGraph (Fin n))) :
    P.real (⋂ i : Fin m, G i ⁻¹' s i) = ∏ i : Fin m, P.real (G i ⁻¹' s i) := by
  have hmeas : ∀ i, MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap
      (G i)] (G i ⁻¹' s i) := fun i ↦ ⟨s i, (Set.toFinite (s i)).measurableSet, rfl⟩
  have h := hIndep.meas_iInter hmeas
  rw [measureReal_def, h, ENNReal.toReal_prod]
  rfl

private lemma nullMeasurableSet_iInter_preimage {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (s : Fin m → Set (SimpleGraph (Fin n))) :
    NullMeasurableSet (⋂ i : Fin m, G i ⁻¹' s i) P :=
  NullMeasurableSet.iInter fun i ↦
    (hG i).nullMeasurableSet_preimage (Set.toFinite (s i)).measurableSet

/-- Exact product formula for `P{d'(u) = 0}`. -/
theorem probReal_activeCommCount_eq_zero {n m : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hIndep : iIndepFun G P)
    (hSymm : ∀ (i : Fin m) (π : Equiv.Perm (Fin n)),
      IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P) (u : Fin n) :
    P.real {ω | activeCommCount (fun i ↦ G i ω) u = 0} =
      ∏ i : Fin m, (1 - (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ)) := by
  rw [show {ω | activeCommCount (fun i ↦ G i ω) u = 0} =
      ⋂ i : Fin m, G i ⁻¹' {H : SimpleGraph (Fin n) | vertDeg H u = 0} by
    ext ω; simp only [Set.mem_ofPred_eq, activeCommCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, Set.mem_iInter,
      Set.mem_preimage]; exact forall_congr' fun _ ↦ not_lt.trans Nat.le_zero,
    probReal_iInter_simpleGraph hIndep]
  exact Finset.prod_congr rfl fun i _ ↦ probReal_vertDeg_eq_zero hn (hSymm i) u

/-- Exact product formula for `P{d'(u) = 0, d'(v) = 0}` with `u ≠ v`. -/
theorem probReal_pair_activeCommCount_eq_zero {n m : ℕ} (hn : 2 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ (i : Fin m) (π : Equiv.Perm (Fin n)),
      IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P) {u v : Fin n} (huv : u ≠ v) :
    P.real {ω | activeCommCount (fun i ↦ G i ω) u = 0 ∧
        activeCommCount (fun i ↦ G i ω) v = 0} =
      ∏ i : Fin m, (1 - 2 * (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ) +
        (∫ ω, (Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℝ) ∂P) /
          ((n : ℝ) * ((n : ℝ) - 1))) := by
  rw [show {ω | activeCommCount (fun i ↦ G i ω) u = 0 ∧
        activeCommCount (fun i ↦ G i ω) v = 0} =
      ⋂ i : Fin m, G i ⁻¹' {H : SimpleGraph (Fin n) | vertDeg H u = 0 ∧ vertDeg H v = 0} by
    ext ω; simp only [Set.mem_ofPred_eq, activeCommCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, Set.mem_iInter,
      Set.mem_preimage, not_lt, Nat.le_zero, forall_and],
    probReal_iInter_simpleGraph hIndep]
  exact Finset.prod_congr rfl fun i _ ↦ probReal_two_vertDeg_eq_zero hn (hSymm i) huv

private lemma probReal_biUnion_powersetCard_eq {n m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hIndep : iIndepFun G P) (hG : ∀ i, AEMeasurable (G i) P)
    (A B0 : Set (SimpleGraph (Fin n))) (hdisjAB : Disjoint A B0) (Etarget : Set Ω)
    (hE : Etarget = ⋃ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ⋂ i : Fin m, G i ⁻¹' (if i ∈ B then A else B0)) :
    P.real Etarget =
      ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (∏ i ∈ B, P.real (G i ⁻¹' A)) * (∏ j ∈ Finset.univ \ B, P.real (G j ⁻¹' B0)) := by
  classical
  let s : Finset (Fin m) → Fin m → Set (SimpleGraph (Fin n)) := fun B i ↦ if i ∈ B then A else B0
  have hdisj : Set.Pairwise ↑((Finset.univ : Finset (Fin m)).powersetCard k)
      (fun B₁ B₂ ↦ AEDisjoint P (⋂ i, G i ⁻¹' s B₁ i) (⋂ i, G i ⁻¹' s B₂ i)) := fun B₁ _ B₂ _ hne ↦
    Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Finset.ext fun i ↦ by
      have hi1 := Set.mem_iInter.mp h1 i; have hi2 := Set.mem_iInter.mp h2 i
      by_cases m1 : i ∈ B₁ <;> by_cases m2 : i ∈ B₂ <;>
        simp only [s, m1, m2, ↓reduceIte, Set.mem_preimage] at hi1 hi2
      · exact iff_of_true m1 m2
      · exact (Set.disjoint_left.mp hdisjAB hi1 hi2).elim
      · exact (Set.disjoint_left.mp hdisjAB hi2 hi1).elim
      · exact iff_of_false m1 m2))
  rw [hE, measureReal_biUnion_finset₀ hdisj (fun B _ ↦ nullMeasurableSet_iInter_preimage hG (s B))]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [probReal_iInter_simpleGraph hIndep,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ B),
    show Finset.univ.filter (fun i : Fin m ↦ i ∈ B) = B by ext; simp,
    show Finset.univ.filter (fun i : Fin m ↦ i ∉ B) = Finset.univ \ B by ext; simp]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [s, hi])
    (Finset.prod_congr rfl fun j hj ↦ by simp [s, (Finset.mem_sdiff.mp hj).2])

/-- Exact expansion of `P{d'(u) = k}` over `k`-subsets of communities. -/
theorem probReal_activeCommCount_eq {n m : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hIndep : iIndepFun G P)
    (hSymm : ∀ (i : Fin m) (π : Equiv.Perm (Fin n)),
      IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P) (u : Fin n) (k : ℕ) :
    P.real {ω | activeCommCount (fun i ↦ G i ω) u = k} =
      ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (∏ i ∈ B, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ)) *
          (∏ j ∈ Finset.univ \ B, (1 - (∫ ω, (nonIsolatedCount (G j ω) : ℝ) ∂P) / (n : ℝ))) := by
  have hG : ∀ i, AEMeasurable (G i) P := fun i ↦ (hSymm i (Equiv.refl _)).aemeasurable_snd
  let A : Set (SimpleGraph (Fin n)) := {H | 0 < vertDeg H u}
  let B0 : Set (SimpleGraph (Fin n)) := {H | vertDeg H u = 0}
  have hE : {ω | activeCommCount (fun i ↦ G i ω) u = k} =
      ⋃ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ⋂ i : Fin m, G i ⁻¹' (if i ∈ B then A else B0) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h ↦ ⟨Finset.univ.filter fun i ↦ 0 < vertDeg (G i ω) u,
        by simpa [activeCommCount_def] using h, fun i ↦ ?_⟩,
      fun ⟨B, hBc, hB⟩ ↦ by rw [activeCommCount_def, show (Finset.univ.filter fun i : Fin m ↦
        0 < vertDeg (G i ω) u) = B by ext i; have hi := hB i; by_cases hm : i ∈ B <;>
          simp [A, B0, hm] at hi <;> simp [hm, hi], hBc]⟩
    by_cases hi : 0 < vertDeg (G i ω) u
    · simp [A, hi]
    · simp [B0, Nat.eq_zero_of_not_pos hi]
  rw [probReal_biUnion_powersetCard_eq hIndep hG A B0 (Set.disjoint_left.mpr fun H h1 h2 ↦ by
    simp only [A, B0, Set.mem_ofPred_eq] at h1 h2; omega) _ hE]
  exact Finset.sum_congr rfl fun B _ ↦ congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦
      probReal_vertDeg_pos_eq_integral_nonIsolatedCount hn (hSymm i) u)
    (Finset.prod_congr rfl fun j _ ↦ probReal_vertDeg_eq_zero hn (hSymm j) u)

/-- When `1 ≤ a`, `{d'_*(u) = 0 ∧ d'(u) = 0} = {d'(u) = 0}`. -/
theorem setOf_minDegActiveCommCount_eq_zero {n m a : ℕ} (ha : 1 ≤ a) {Ω : Type*}
    (G : Fin m → Ω → SimpleGraph (Fin n)) (u : Fin n) :
    {ω : Ω | minDegActiveCommCount (fun i ↦ G i ω) a u = 0 ∧
        activeCommCount (fun i ↦ G i ω) u = 0} =
      {ω : Ω | activeCommCount (fun i ↦ G i ω) u = 0} := by
  ext ω; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun h0 ↦ Nat.eq_zero_of_le_zero (h0 ▸ minDegActiveCommCount_le_activeCommCount _ ha u)

/-- Exact expansion of `P{d'_*(u) = d'(u) = k}` over `k`-subsets of communities. -/
theorem probReal_minDegActiveCommCount_eq {n m a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ (i : Fin m) (π : Equiv.Perm (Fin n)),
      IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    (u : Fin n) (k : ℕ) :
    P.real {ω | minDegActiveCommCount (fun i ↦ G i ω) a u = k ∧
        activeCommCount (fun i ↦ G i ω) u = k} =
      ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (∏ i ∈ B, (∫ ω, (degCount (G i ω) a : ℝ) ∂P) / (n : ℝ)) *
          (∏ j ∈ Finset.univ \ B, (1 - (∫ ω, (nonIsolatedCount (G j ω) : ℝ) ∂P) / (n : ℝ))) := by
  have hG : ∀ i, AEMeasurable (G i) P := fun i ↦ (hSymm i (Equiv.refl _)).aemeasurable_snd
  let A : Set (SimpleGraph (Fin n)) := {H | vertDeg H u = a}
  let B0 : Set (SimpleGraph (Fin n)) := {H | vertDeg H u = 0}
  have hE : {ω | minDegActiveCommCount (fun i ↦ G i ω) a u = k ∧
        activeCommCount (fun i ↦ G i ω) u = k} =
      ⋃ B ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ⋂ i : Fin m, G i ⁻¹' (if i ∈ B then A else B0) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨hmin, hact⟩
      let B := Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i ω) u
      have hBa : (Finset.univ.filter fun i : Fin m ↦ vertDeg (G i ω) u = a) = B :=
        Finset.eq_of_subset_of_card_le (fun i hi ↦ by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (by rw [← activeCommCount_def, ← minDegActiveCommCount_def]; omega)
      refine ⟨B, by simpa [B, activeCommCount_def] using hact, fun i ↦ ?_⟩
      by_cases hi : i ∈ B
      · have hi' : i ∈ Finset.univ.filter fun i : Fin m ↦ vertDeg (G i ω) u = a := hBa ▸ hi
        simp [A, hi, (Finset.mem_filter.mp hi').2]
      · have hi0 : vertDeg (G i ω) u = 0 := by
          dsimp only [B] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        simp [B0, hi, hi0]
    · rintro ⟨B, hBc, hB⟩
      have h1 : (Finset.univ.filter fun i : Fin m ↦ vertDeg (G i ω) u = a) = B := by
        ext i; have hi := hB i; by_cases hm : i ∈ B
        · simp [A, hm] at hi; simp [hm, hi]
        · simp [B0, hm] at hi; simp [hm]; omega
      have h2 : (Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i ω) u) = B := by
        ext i; have hi := hB i; by_cases hm : i ∈ B
        · simp [A, hm] at hi; simp [hm]; omega
        · simp [B0, hm] at hi; simp [hm, hi]
      rw [minDegActiveCommCount_def, activeCommCount_def, h1, h2, hBc]; exact ⟨rfl, rfl⟩
  rw [probReal_biUnion_powersetCard_eq hIndep hG A B0 (Set.disjoint_left.mpr fun H h1 h2 ↦ by
    simp only [A, B0, Set.mem_ofPred_eq] at h1 h2; omega) _ hE]
  exact Finset.sum_congr rfl fun B _ ↦ congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ probReal_vertDeg_eq_integral_degCount hn (hSymm i) u a)
    (Finset.prod_congr rfl fun j _ ↦ probReal_vertDeg_eq_zero hn (hSymm j) u)

/-- Exact disjoint-triple decomposition of `P{d'_*(u) = d'(u) = k, d'_*(v) = d'(v) = k}` for
`u ≠ v`. -/
theorem probReal_pair_minDegActiveCommCount_eq {n m a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ (i : Fin m) (π : Equiv.Perm (Fin n)),
      IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {u v : Fin n} (huv : u ≠ v) (k : ℕ) :
    let p11 : Fin m → ℝ := fun i ↦
      (∫ ω, (Nat.descFactorial (degCount (G i ω) a) 2 : ℝ) ∂P) / ((n : ℝ) * ((n : ℝ) - 1))
    let p12 : Fin m → ℝ := fun i ↦
      (∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P) /
        ((n : ℝ) * ((n : ℝ) - 1))
    let q : Fin m → ℝ := fun i ↦
      1 - 2 * (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ) +
        (∫ ω, (Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℝ) ∂P) /
          ((n : ℝ) * ((n : ℝ) - 1))
    P.real {ω | minDegActiveCommCount (fun i ↦ G i ω) a u = k ∧
        activeCommCount (fun i ↦ G i ω) u = k ∧
        minDegActiveCommCount (fun i ↦ G i ω) a v = k ∧
        activeCommCount (fun i ↦ G i ω) v = k} =
      ∑ s ∈ Finset.range (k + 1),
        ∑ B₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ B₂ ∈ (Finset.univ \ B₁).powersetCard (k - s),
            ∑ B₃ ∈ (Finset.univ \ (B₁ ∪ B₂)).powersetCard (k - s),
              (∏ i ∈ B₁, p11 i) * (∏ j ∈ B₂, p12 j) * (∏ h ∈ B₃, p12 h) *
                (∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q l) := by
  classical
  intro p11 p12 q
  have hG : ∀ i, AEMeasurable (G i) P := fun i ↦ (hSymm i (Equiv.refl _)).aemeasurable_snd
  let Tset : Fin m → Finset (Fin m) → Finset (Fin m) → Finset (Fin m) →
      Set (SimpleGraph (Fin n)) := fun i B₁ B₂ B₃ ↦
    if i ∈ B₁ then {H | vertDeg H u = a ∧ vertDeg H v = a}
    else if i ∈ B₂ then {H | vertDeg H u = a ∧ vertDeg H v = 0}
    else if i ∈ B₃ then {H | vertDeg H u = 0 ∧ vertDeg H v = a}
    else {H | vertDeg H u = 0 ∧ vertDeg H v = 0}
  let E : Finset (Fin m) × Finset (Fin m) × Finset (Fin m) → Set Ω := fun t ↦
    ⋂ i : Fin m, G i ⁻¹' Tset i t.1 t.2.1 t.2.2
  let Triples : Finset (Finset (Fin m) × Finset (Fin m) × Finset (Fin m)) :=
    (Finset.range (k + 1)).biUnion fun s ↦
      ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun B₁ ↦
        ((Finset.univ \ B₁).powersetCard (k - s)).biUnion fun B₂ ↦
          ((Finset.univ \ (B₁ ∪ B₂)).powersetCard (k - s)).image fun B₃ ↦ (B₁, B₂, B₃)
  have hmem_Triples : ∀ t, t ∈ Triples ↔
      Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧
      t.1.card ≤ k ∧ t.2.1.card = k - t.1.card ∧ t.2.2.card = k - t.1.card := by
    rintro ⟨B₁, B₂, B₃⟩
    simp only [Triples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      Finset.subset_sdiff, Finset.disjoint_union_right]
    refine ⟨?_, fun ⟨h12, h13, h23, h1c, h2c, h3c⟩ ↦ ⟨B₁.card, Nat.lt_succ_of_le h1c, B₁, rfl,
      B₂, ⟨h12.symm, h2c⟩, B₃, ⟨⟨h13.symm, h23.symm⟩, h3c⟩, rfl, rfl, rfl⟩⟩
    rintro ⟨s, hs, B₁', rfl, B₂', ⟨h12, h2c⟩, B₃', ⟨⟨h13, h23⟩, h3c⟩, rfl, rfl, rfl⟩
    exact ⟨h12.symm, h13.symm, h23.symm, Nat.lt_succ_iff.mp hs, h2c, h3c⟩
  have hTset_iff : ∀ {B₁ B₂ B₃ : Finset (Fin m)}, Disjoint B₁ B₂ → Disjoint B₁ B₃ →
      Disjoint B₂ B₃ → ∀ (H : SimpleGraph (Fin n)) (i : Fin m), H ∈ Tset i B₁ B₂ B₃ →
        ((0 < vertDeg H u ↔ i ∈ B₁ ∪ B₂) ∧ (vertDeg H u = a ↔ i ∈ B₁ ∪ B₂) ∧
         (0 < vertDeg H v ↔ i ∈ B₁ ∪ B₃) ∧ (vertDeg H v = a ↔ i ∈ B₁ ∪ B₃)) := by
    intro B₁ B₂ B₃ h12 h13 h23 H i hH
    by_cases h1 : i ∈ B₁
    · simp only [Tset, ite_eq_left h1, Set.mem_ofPred_eq] at hH
      simp [h1, Finset.disjoint_left.mp h12 h1, Finset.disjoint_left.mp h13 h1, hH.1, hH.2]; omega
    · by_cases h2 : i ∈ B₂
      · simp only [Tset, ite_eq_right h1, ite_eq_left h2, Set.mem_ofPred_eq] at hH
        simp [h1, h2, Finset.disjoint_left.mp h23 h2, hH.1, hH.2]; omega
      · by_cases h3 : i ∈ B₃
        · simp only [Tset, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
            Set.mem_ofPred_eq] at hH; simp [h1, h2, h3, hH.1, hH.2]; omega
        · simp only [Tset, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
            Set.mem_ofPred_eq] at hH; simp [h1, h2, h3, hH.1, hH.2]; omega
  have huni : {ω | minDegActiveCommCount (fun i ↦ G i ω) a u = k ∧
        activeCommCount (fun i ↦ G i ω) u = k ∧
        minDegActiveCommCount (fun i ↦ G i ω) a v = k ∧
        activeCommCount (fun i ↦ G i ω) v = k} = ⋃ t ∈ Triples, E t := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨hmu, hau, hmv, hav⟩
      let Bu := Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i ω) u
      let Bv := Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i ω) v
      have hBua : (Finset.univ.filter fun i : Fin m ↦ vertDeg (G i ω) u = a) = Bu :=
        Finset.eq_of_subset_of_card_le (fun i hi ↦ by
            simp only [Bu, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (by rw [← activeCommCount_def, ← minDegActiveCommCount_def]; omega)
      have hBva : (Finset.univ.filter fun i : Fin m ↦ vertDeg (G i ω) v = a) = Bv :=
        Finset.eq_of_subset_of_card_le (fun i hi ↦ by
            simp only [Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (by rw [← activeCommCount_def, ← minDegActiveCommCount_def]; omega)
      let B₁ := Bu ∩ Bv; let B₂ := Bu \ Bv; let B₃ := Bv \ Bu
      have hBu : Bu.card = k := by simpa [Bu, ← activeCommCount_def] using hau
      have hBv : Bv.card = k := by simpa [Bv, ← activeCommCount_def] using hav
      have hc2 := Finset.card_sdiff_add_card_inter Bu Bv
      have hc3 := Finset.card_sdiff_add_card_inter Bv Bu; rw [Finset.inter_comm] at hc3
      refine ⟨(B₁, B₂, B₃), (hmem_Triples _).mpr ⟨
        Finset.disjoint_left.mpr
          (fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
        Finset.disjoint_left.mpr
          (fun _ h1 h3 ↦ (Finset.mem_sdiff.mp h3).2 (Finset.mem_inter.mp h1).1),
        Finset.disjoint_left.mpr
          (fun _ h2 h3 ↦ (Finset.mem_sdiff.mp h3).2 (Finset.mem_sdiff.mp h2).1),
        (Finset.card_le_card Finset.inter_subset_left).trans hBu.le,
        by dsimp only [B₁, B₂]; omega, by dsimp only [B₁, B₃]; omega⟩, fun i ↦ ?_⟩
      have hmu' : i ∈ Bu → vertDeg (G i ω) u = a := fun h ↦ by
        have h' : i ∈ Finset.univ.filter fun j : Fin m ↦ vertDeg (G j ω) u = a := hBua ▸ h
        exact (Finset.mem_filter.mp h').2
      have hmv' : i ∈ Bv → vertDeg (G i ω) v = a := fun h ↦ by
        have h' : i ∈ Finset.univ.filter fun j : Fin m ↦ vertDeg (G j ω) v = a := hBva ▸ h
        exact (Finset.mem_filter.mp h').2
      have hnu' : i ∉ Bu → vertDeg (G i ω) u = 0 := fun h ↦ by
        dsimp only [Bu] at h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega
      have hnv' : i ∉ Bv → vertDeg (G i ω) v = 0 := fun h ↦ by
        dsimp only [Bv] at h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega
      by_cases hu : i ∈ Bu <;> by_cases hv : i ∈ Bv <;>
        simp [Tset, B₁, B₂, B₃, hu, hv, hmu', hmv', hnu', hnv']
    · rintro ⟨⟨B₁, B₂, B₃⟩, ht, hω⟩
      obtain ⟨h12, h13, h23, h1c, h2c, h3c⟩ := (hmem_Triples _).mp ht
      have hiff := fun i ↦ hTset_iff h12 h13 h23 (G i ω) i (hω i)
      rw [minDegActiveCommCount_def, activeCommCount_def, minDegActiveCommCount_def,
        activeCommCount_def]
      simp_rw [Finset.filter_congr (fun i _ ↦ (hiff i).2.1),
        Finset.filter_congr (fun i _ ↦ (hiff i).1),
        Finset.filter_congr (fun i _ ↦ (hiff i).2.2.2),
        Finset.filter_congr (fun i _ ↦ (hiff i).2.2.1)]
      rw [show Finset.univ.filter (fun i ↦ i ∈ B₁ ∪ B₂) = B₁ ∪ B₂ by ext; simp,
        show Finset.univ.filter (fun i ↦ i ∈ B₁ ∪ B₃) = B₁ ∪ B₃ by ext; simp,
        Finset.card_union_of_disjoint h12, Finset.card_union_of_disjoint h13, h2c, h3c]
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hdisj : Set.Pairwise ↑Triples (fun t₁ t₂ ↦ AEDisjoint P (E t₁) (E t₂)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_)
    obtain ⟨h12, h13, h23, _, _, _⟩ := (hmem_Triples t₁).mp ht₁
    obtain ⟨h12', h13', h23', _, _, _⟩ := (hmem_Triples t₂).mp ht₂
    have hmem : ∀ (t : Finset (Fin m) × Finset (Fin m) × Finset (Fin m)),
        Disjoint t.1 t.2.1 → Disjoint t.1 t.2.2 → Disjoint t.2.1 t.2.2 → ω ∈ E t → ∀ i,
          (i ∈ t.1 ↔ 0 < vertDeg (G i ω) u ∧ 0 < vertDeg (G i ω) v) ∧
          (i ∈ t.2.1 ↔ 0 < vertDeg (G i ω) u ∧ ¬ 0 < vertDeg (G i ω) v) ∧
          (i ∈ t.2.2 ↔ ¬ 0 < vertDeg (G i ω) u ∧ 0 < vertDeg (G i ω) v) := by
      intro t d12 d13 d23 hω i
      have hi := hTset_iff d12 d13 d23 (G i ω) i (Set.mem_iInter.mp hω i)
      have hdu := hi.1; have hdv := hi.2.2.1; simp only [Finset.mem_union] at hdu hdv
      refine ⟨⟨fun h ↦ ⟨hdu.mpr (.inl h), hdv.mpr (.inl h)⟩, fun ⟨hu, hv⟩ ↦ ?_⟩,
        ⟨fun h ↦ ⟨hdu.mpr (.inr h), fun hv ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ ?_⟩,
        ⟨fun h ↦ ⟨fun hu ↦ ?_, hdv.mpr (.inr h)⟩, fun ⟨hu, hv⟩ ↦ ?_⟩⟩
      · rcases hdu.mp hu with h | h; · exact h
        · rcases hdv.mp hv with h' | h'; · exact h'
          · exact (Finset.disjoint_left.mp d23 h h').elim
      · rcases hdv.mp hv with h' | h'
        · exact Finset.disjoint_left.mp d12 h' h
        · exact Finset.disjoint_left.mp d23 h h'
      · exact (hdu.mp hu).resolve_left fun h ↦ hv (hdv.mpr (.inl h))
      · rcases hdu.mp hu with h' | h'
        · exact Finset.disjoint_left.mp d13 h' h
        · exact Finset.disjoint_left.mp d23 h' h
      · exact (hdv.mp hv).resolve_left fun h ↦ hu (hdu.mpr (.inl h))
    refine Prod.ext (Finset.ext fun i ↦ (hmem t₁ h12 h13 h23 h1 i).1.trans
        (hmem t₂ h12' h13' h23' h2 i).1.symm)
      (Prod.ext (Finset.ext fun i ↦ (hmem t₁ h12 h13 h23 h1 i).2.1.trans
          (hmem t₂ h12' h13' h23' h2 i).2.1.symm)
        (Finset.ext fun i ↦ (hmem t₁ h12 h13 h23 h1 i).2.2.trans
          (hmem t₂ h12' h13' h23' h2 i).2.2.symm))
  rw [huni, measureReal_biUnion_finset₀ hdisj
    (fun t _ ↦ nullMeasurableSet_iInter_preimage hG (fun i ↦ Tset i t.1 t.2.1 t.2.2)),
    show ∑ t ∈ Triples, P.real (E t) = ∑ s ∈ Finset.range (k + 1),
      ∑ B₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        ∑ B₂ ∈ (Finset.univ \ B₁).powersetCard (k - s),
          ∑ B₃ ∈ (Finset.univ \ (B₁ ∪ B₂)).powersetCard (k - s), P.real (E (B₁, B₂, B₃)) by
      rw [Finset.sum_biUnion (fun s₁ _ s₂ _ hsne ↦ Finset.disjoint_left.mpr fun t hm₁ hm₂ ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hm₁ hm₂
        rcases hm₁ with ⟨B₁, ⟨_, hc1⟩, _, _, _, _, rfl⟩
        rcases hm₂ with ⟨B₁', ⟨_, hc2⟩, _, _, _, _, ht2⟩
        have hB1 : B₁' = B₁ := (Prod.ext_iff.mp ht2).1; exact hsne (hc1.symm.trans (hB1 ▸ hc2)))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_biUnion (fun B₁ _ B₁' _ hne ↦ Finset.disjoint_left.mpr fun t hm₁ hm₂ ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_image] at hm₁ hm₂
        rcases hm₁ with ⟨_, _, _, _, rfl⟩; rcases hm₂ with ⟨_, _, _, _, ht2⟩
        exact hne (Prod.ext_iff.mp ht2).1.symm)]
      refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
      rw [Finset.sum_biUnion (fun B₂ _ B₂' _ hne ↦ Finset.disjoint_left.mpr fun t hm₁ hm₂ ↦ by
        simp only [Finset.mem_image] at hm₁ hm₂
        rcases hm₁ with ⟨_, _, rfl⟩; rcases hm₂ with ⟨_, _, ht2⟩
        exact hne (Prod.ext_iff.mp (Prod.ext_iff.mp ht2).2).1.symm)]
      exact Finset.sum_congr rfl fun B₂ _ ↦ Finset.sum_image fun x _ y _ h ↦ by simpa using h]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun B₁ hB₁ ↦
    Finset.sum_congr rfl fun B₂ hB₂ ↦ Finset.sum_congr rfl fun B₃ hB₃ ↦ ?_
  have h12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₂).1 hx2)).2 hx1
  have h13 : Disjoint B₁ B₃ := Finset.disjoint_left.mpr fun x hx1 hx3 ↦
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₃).1 hx3)).2 (Finset.mem_union_left B₂ hx1)
  have h23 : Disjoint B₂ B₃ := Finset.disjoint_left.mpr fun x hx2 hx3 ↦
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₃).1 hx3)).2
      (Finset.mem_union_right B₁ hx2)
  let f : Fin m → ℝ := fun i ↦ P.real (G i ⁻¹' Tset i B₁ B₂ B₃)
  have hprod : ∏ i : Fin m, f i = (∏ i ∈ B₁, f i) * (∏ j ∈ B₂, f j) * (∏ h ∈ B₃, f h) *
      (∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), f l) := by
    conv_lhs => rw [show Finset.univ = (B₁ ∪ B₂ ∪ B₃) ∪ (Finset.univ \ (B₁ ∪ B₂ ∪ B₃)) by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto]
    rw [Finset.prod_union Finset.disjoint_sdiff,
      Finset.prod_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.prod_union h12]
  rw [show P.real (E (B₁, B₂, B₃)) = ∏ i : Fin m, f i from probReal_iInter_simpleGraph hIndep _,
    hprod]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi ↦ by
      simp only [f, Tset, ite_eq_left hi]; exact probReal_two_vertDeg_eq hn (hSymm i) huv a)
    (Finset.prod_congr rfl fun j hj ↦ by
      simp only [f, Tset, ite_eq_right (Finset.disjoint_left.mp h12.symm hj), ite_eq_left hj]
      exact probReal_vertDeg_eq_and_zero hn (hSymm j) huv ha))
    (Finset.prod_congr rfl fun h hh ↦ by
      simp only [f, Tset, ite_eq_right (Finset.disjoint_left.mp h13.symm hh),
        ite_eq_right (Finset.disjoint_left.mp h23.symm hh), ite_eq_left hh]
      rw [show G h ⁻¹' {H : SimpleGraph (Fin n) | vertDeg H u = 0 ∧ vertDeg H v = a} =
          {ω | vertDeg (G h ω) v = a ∧ vertDeg (G h ω) u = 0} by ext ω; simp [and_comm]]
      exact probReal_vertDeg_eq_and_zero hn (hSymm h) huv.symm ha))
    (Finset.prod_congr rfl fun l hl ↦ by
      have hl' := (Finset.mem_sdiff.mp hl).2
      simp only [f, Tset,
        ite_eq_right (fun h ↦ hl' (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
        ite_eq_right (fun h ↦ hl' (Finset.mem_union_left _ (Finset.mem_union_right _ h))),
        ite_eq_right (fun h ↦ hl' (Finset.mem_union_right _ h))]
      exact probReal_two_vertDeg_eq_zero hn (hSymm l) huv)

end FiniteIndepIdentities

/-! ### 4. Product Approximations (`T`, `H`, and Uniform Subset Products) -/

section ProductApproximations

private lemma log_one_sub_bounds {t : ℝ} (ht1 : t ≤ 1 / 2) :
    -2 * t ^ 2 ≤ Real.log (1 - t) + t ∧ Real.log (1 - t) + t ≤ 0 := by
  have h1t : 0 < 1 - t := by linarith
  have hupper : Real.log (1 - t) ≤ -t := by
    calc Real.log (1 - t) ≤ Real.log (Real.exp (-t)) :=
          Real.log_le_log h1t (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t))
      _ = -t := Real.log_exp (-t)
  have hfrac : t / (1 - t) ≤ t + 2 * t ^ 2 := by
    rw [div_le_iff₀ h1t]; have := mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 - 2 * t); linarith
  have hinv_le : (1 - t)⁻¹ ≤ Real.exp (t + 2 * t ^ 2) := by
    rw [show (1 - t)⁻¹ = t / (1 - t) + 1 by field_simp [h1t.ne']; ring]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hfrac)
  have hlower : -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
    rw [← Real.log_inv]; exact (Real.log_le_log (inv_pos.mpr h1t) hinv_le).trans_eq (Real.log_exp _)
  exact ⟨by linarith, by linarith⟩

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have h1u : 0 < 1 - |x| := by linarith
  have hexp_abs : Real.exp |x| ≤ 1 + 2 * |x| := by
    have hinv : Real.exp |x| ≤ (1 - |x|)⁻¹ := by
      rw [← inv_inv (Real.exp |x|), ← Real.exp_neg]
      exact inv_anti₀ h1u (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-|x|))
    have hfrac : (1 - |x|)⁻¹ ≤ 1 + 2 * |x| := by
      rw [inv_eq_one_div, div_le_iff₀ h1u]
      have := mul_nonneg (abs_nonneg x) (by linarith : 0 ≤ 1 - 2 * |x|); linarith
    exact hinv.trans hfrac
  have h1 := Real.add_one_le_exp x; have h2 := neg_abs_le x; have h3 := abs_nonneg x
  have h4 := (Real.exp_le_exp.mpr (le_abs_self x)).trans hexp_abs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma prod_one_sub_mul_exp_set {m : ℕ} (S : Finset (Fin m)) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2) :
    Real.exp (-2 * ∑ j ∈ S, w j ^ 2) ≤ (∏ j ∈ S, (1 - w j)) * Real.exp (∑ j ∈ S, w j) ∧
      (∏ j ∈ S, (1 - w j)) * Real.exp (∑ j ∈ S, w j) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add, mul_add,
      Real.exp_add]
    have ha1 : 0 < 1 - w a := by linarith [(hw a).2]
    have hlog := log_one_sub_bounds (hw a).2
    have heq : Real.exp (Real.log (1 - w a) + w a) = (1 - w a) * Real.exp (w a) := by
      rw [Real.exp_add, Real.exp_log ha1]
    have hP_nn : 0 ≤ (∏ j ∈ S, (1 - w j)) * Real.exp (∑ j ∈ S, w j) :=
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ by linarith [(hw j).2]) (Real.exp_pos _).le
    rw [show (1 - w a) * (∏ j ∈ S, (1 - w j)) * (Real.exp (w a) * Real.exp (∑ j ∈ S, w j)) =
        ((1 - w a) * Real.exp (w a)) * ((∏ j ∈ S, (1 - w j)) * Real.exp (∑ j ∈ S, w j)) by ring]
    exact ⟨mul_le_mul (heq ▸ Real.exp_le_exp.mpr hlog.1) ih.1 (Real.exp_pos _).le
        (mul_nonneg ha1.le (Real.exp_pos _).le),
      (mul_le_mul_of_nonneg_right (heq ▸ Real.exp_le_one_iff.mpr hlog.2) hP_nn).trans
        (by simpa using ih.2)⟩

private lemma prod_one_sub_mul_exp_bounds {m : ℕ} {w : Fin m → ℝ} {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ δ) (B : Finset (Fin m)) :
    Real.exp (-2 * ∑ i : Fin m, w i ^ 2) ≤
        (∏ j ∈ Finset.univ \ B, (1 - w j)) * Real.exp (∑ i : Fin m, w i) ∧
      (∏ j ∈ Finset.univ \ B, (1 - w j)) * Real.exp (∑ i : Fin m, w i) ≤
        Real.exp ((B.card : ℝ) * δ) := by
  let S : Finset (Fin m) := Finset.univ \ B
  have hS := prod_one_sub_mul_exp_set S fun i ↦ ⟨(hw i).1, (hw i).2.trans hδ⟩
  have hB_nn : 0 ≤ ∑ j ∈ B, w j := Finset.sum_nonneg fun j _ ↦ (hw j).1
  have hB_le : ∑ j ∈ B, w j ≤ (B.card : ℝ) * δ :=
    (Finset.sum_le_sum fun j _ ↦ (hw j).2).trans (by simp [nsmul_eq_mul])
  have hS_sq : ∑ j ∈ S, w j ^ 2 ≤ ∑ i : Fin m, w i ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (w i)
  have hprod_nn : 0 ≤ (∏ j ∈ S, (1 - w j)) * Real.exp (∑ j ∈ S, w j) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ by linarith [(hw j).2]) (Real.exp_pos _).le
  rw [show ∑ i : Fin m, w i = ∑ j ∈ S, w j + ∑ j ∈ B, w j by
      rw [← show S ∪ B = Finset.univ by ext i; simp [S],
        Finset.sum_union disjoint_sdiff_self_left], Real.exp_add, ← mul_assoc]
  refine ⟨?_, (mul_le_mul_of_nonneg_right hS.2 (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact Real.exp_le_exp.mpr hB_le)⟩
  have hlow1 := (Real.exp_le_exp.mpr (by linarith : -2 * ∑ i : Fin m, w i ^ 2 ≤
      -2 * ∑ j ∈ S, w j ^ 2)).trans hS.1
  have hexp1 : 1 ≤ Real.exp (∑ j ∈ B, w j) := Real.one_le_exp hB_nn
  nlinarith

private lemma tendsto_uniform_prod_general {m : ℕ → ℕ}
    (w : ∀ N, Fin (m N) → ℝ) (L err δ sqBound errBound : ℕ → ℝ) (b : ℕ)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) (hδ_nn : ∀ N, 0 ≤ δ N)
    (hsq_lim : Tendsto sqBound atTop (𝓝 0)) (hsq_nn : ∀ N, 0 ≤ sqBound N)
    (herr_lim : Tendsto errBound atTop (𝓝 0)) (herr_nn : ∀ N, 0 ≤ errBound N)
    (hEv : ∀ᶠ N in atTop,
      (∀ i, 0 ≤ w N i ∧ w N i ≤ δ N) ∧ ∑ i : Fin (m N), w N i ^ 2 ≤ sqBound N ∧
      ∑ i : Fin (m N), w N i = L N - err N ∧ 0 ≤ err N ∧ err N ≤ errBound N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ B : Finset (Fin (m N)), B.card ≤ b →
      |(∏ j ∈ Finset.univ \ B, (1 - w N j)) * Real.exp (L N) - 1| < ε := by
  let η : ℕ → ℝ := fun N ↦ 2 * sqBound N + (b : ℝ) * δ N + errBound N
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    simpa [η] using ((hsq_lim.const_mul 2).add (hδ_lim.const_mul (b : ℝ))).add herr_lim
  intro ε hε
  filter_upwards [hEv, hδ_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hη_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (by simpa using hη_lim.const_mul 2 : Tendsto (fun N ↦ 2 * η N) atTop (𝓝 0)).eventually
      (gt_mem_nhds hε)] with N ⟨hw, hsq, hsum, herr0, herr_le⟩ hδ_half hη_half h2η B hBb
  have hbound := prod_one_sub_mul_exp_bounds hδ_half hw B
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ \ B, (1 - w N j) :=
    Finset.prod_nonneg fun j _ ↦ by linarith [(hw j).2, hδ_half]
  have hη_nn : 0 ≤ η N := by
    have := hsq_nn N; have := hδ_nn N; have := herr_nn N; dsimp only [η]; positivity
  have hB_le : (B.card : ℝ) * δ N ≤ (b : ℝ) * δ N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hBb) (hδ_nn N)
  have hlow : Real.exp (-η N) ≤ (∏ j ∈ Finset.univ \ B, (1 - w N j)) * Real.exp (L N) :=
    (Real.exp_le_exp.mpr (by
      have := mul_nonneg (Nat.cast_nonneg b) (hδ_nn N); have := herr_nn N
      dsimp only [η]; linarith)).trans
      (hbound.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hprod_nn))
  have hup : (∏ j ∈ Finset.univ \ B, (1 - w N j)) * Real.exp (L N) ≤ Real.exp (η N) := by
    rw [show (∏ j ∈ Finset.univ \ B, (1 - w N j)) * Real.exp (L N) =
        ((∏ j ∈ Finset.univ \ B, (1 - w N j)) * Real.exp (∑ i : Fin (m N), w N i)) *
          Real.exp (err N) by rw [mul_assoc, ← Real.exp_add, hsum, sub_add_cancel]]
    refine (mul_le_mul hbound.2 (Real.exp_le_exp.mpr herr_le) (Real.exp_pos _).le
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; have := mul_nonneg zero_le_two (hsq_nn N)
    exact Real.exp_le_exp.mpr (by dsimp only [η]; linarith)
  have hneg := abs_exp_sub_one_le (x := -η N) (by simpa [abs_of_nonneg hη_nn] using hη_half)
  have hpos := abs_exp_sub_one_le (x := η N) (by rwa [abs_of_nonneg hη_nn])
  rw [abs_neg, abs_of_nonneg hη_nn] at hneg; rw [abs_of_nonneg hη_nn] at hpos
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hneg).1], by linarith [(abs_le.mp hpos).2]⟩).trans_lt
    h2η

private lemma one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - w i) ∧ ∏ i ∈ s, (1 - w i) ≤ 1 ∧ 1 - ∏ i ∈ s, (1 - w i) ≤ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨mul_nonneg (sub_nonneg.mpr (hw1 a)) ih.1,
      (mul_le_of_le_one_left ih.1 (sub_le_self 1 (hw0 a))).trans ih.2.1,
      by rw [show 1 - (1 - w a) * ∏ i ∈ s, (1 - w i) =
          w a * ∏ i ∈ s, (1 - w i) + (1 - ∏ i ∈ s, (1 - w i)) by ring]
         nlinarith [hw0 a, ih.2.1, ih.2.2]⟩

private lemma sum_w_nonIsolated_eq {n m : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    ∑ i : Fin m, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ) =
      ((m : ℝ) / (n : ℝ)) * kappaVal n m P G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kappaVal_def]
  · rw [← Finset.sum_div, sum_integral_nonIsolatedCount_eq hm]
    field_simp [(by positivity : (n : ℝ) ≠ 0)]

private lemma descFactorial_two_integral_le_mul {n m : ℕ} (hn : 2 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P) (i : Fin m) :
    ∫ ω, (Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℝ) ∂P ≤
      ((n : ℝ) - 1) * ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P :=
  (integral_mono (integrable_of_aemeasurable_simpleGraph (hG i)
        fun H ↦ (Nat.descFactorial (nonIsolatedCount H) 2 : ℝ))
      ((integrable_of_aemeasurable_simpleGraph (hG i)
        fun H ↦ (nonIsolatedCount H : ℝ)).const_mul ((n : ℝ) - 1)) fun ω ↦ by
    have hle : nonIsolatedCount (G i ω) ≤ n := by
      simpa [Fintype.card_fin] using nonIsolatedCount_le_card (G i ω)
    have hcast : ((Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℕ) : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (nonIsolatedCount (G i ω) : ℝ) := by
      exact_mod_cast (by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one]
        exact Nat.mul_le_mul_right _ (by omega) :
        Nat.descFactorial (nonIsolatedCount (G i ω)) 2 ≤ (n - 1) * nonIsolatedCount (G i ω))
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast).trans_eq (integral_const_mul _ _)

private lemma two_zero_weight_bounds {n m : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) (i : Fin m) :
    let x := ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P
    let z := ∫ ω, (Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℝ) ∂P
    let w := 2 * (x / (n : ℝ)) - z / ((n : ℝ) * ((n : ℝ) - 1))
    x / (n : ℝ) ≤ w ∧ w ≤ 2 * (x / (n : ℝ)) ∧ 0 ≤ w := by
  intro x z w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hz_nn : 0 ≤ z / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (integral_descFactorial_nonIsolatedCount_nonneg _ _ _) (mul_pos hn_pos hn1_pos).le
  have hz_le : z / ((n : ℝ) * ((n : ℝ) - 1)) ≤ x / (n : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) hn_pos]
    nlinarith [descFactorial_two_integral_le_mul hn hG i]
  have hx_nn : 0 ≤ x / (n : ℝ) := div_nonneg (integral_nonIsolatedCount_nonneg _ _ _) hn_pos.le
  dsimp only [w]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform approximation of `∏_{j ∉ B} (1 - x_j / n)` by `exp(-(m/n) * κ)` over `|B| ≤ b`
when `m = o(n^2)` and `E[X_{i_*}^2] = O(1)`. -/
theorem tendsto_uniform_prod_one_sub_div {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (b : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ B : Finset (Fin (m N)), B.card ≤ b →
      |(∏ j ∈ Finset.univ \ B,
          (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ))) *
          Real.exp (((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) - 1| < ε := by
  obtain ⟨δ, hδ_lim, hδ_nn, hδ_ev⟩ := tendsto_max_mean_div_eq_zero hn hmn hSymm hX2
  obtain ⟨C, hC⟩ := hX2; let C' := max C 1
  have hC'_pos : 0 < C' := lt_max_of_lt_right zero_lt_one
  let sqB : ℕ → ℝ := fun N ↦ (m N : ℝ) / (n N : ℝ) ^ 2 * C'
  refine tendsto_uniform_prod_general
    (fun N i ↦ (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ))
    (fun N ↦ ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) (fun _ ↦ 0) δ sqB
    (fun _ ↦ 0) b hδ_lim hδ_nn
    (by simpa [sqB] using hmn.tendsto_div_nhds_zero.mul (tendsto_const_nhds (x := C')))
    (fun N ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hC'_pos.le)
    tendsto_const_nhds (fun _ ↦ le_rfl) ?_
  filter_upwards [hδ_ev, hC, hn.eventually_ge_atTop 1] with N hN_δ hN_X2 hNn
  have hG : ∀ j, AEMeasurable (G N j) (P N) := fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  refine ⟨fun i ↦ ⟨div_nonneg (integral_nonIsolatedCount_nonneg _ _ _) hn_pos.le, (hN_δ i).1⟩,
    ?_, by rw [sub_zero]; exact sum_w_nonIsolated_eq hNn (P N) (G N), le_rfl, le_rfl⟩
  have hnum := (sum_sq_integral_nonIsolatedCount_le hG).trans
    (mul_le_mul_of_nonneg_left (hN_X2.trans (le_max_left C 1)) (Nat.cast_nonneg _))
  simp only [div_pow, ← Finset.sum_div]
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq (by dsimp only [sqB]; ring)

/-- When `m = o(n^2)` and `E[X_{i_*}^2] = O(1)`, the normalized product
`(∏ i, (1 - E[X_i] / n)) * exp((m / n) * κ)` tends to `1`. -/
theorem tendsto_prod_one_sub_div_mul_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    Tendsto (fun N ↦ (∏ i : Fin (m N),
        (1 - (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ))) *
      Real.exp (((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_uniform_prod_one_sub_div hn hmn hSymm hX2 0 ε hε)
  exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN ∅ (by simp)⟩

/-- Under independence across communities, `m = o(n^2)`, and `E[X_{i_*}^2] = O(1)`,
`P{d'(u) = 0} * exp((m / n) * κ)` tends to `1`. -/
theorem tendsto_probReal_activeCommCount_eq_zero_mul_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) :
    Tendsto (fun N ↦ (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 0} *
      Real.exp (((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))) atTop (𝓝 1) := by
  refine (tendsto_prod_one_sub_div_mul_exp hn hmn hSymm hX2).congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with N hNn
  rw [probReal_activeCommCount_eq_zero hNn (hIndep N) (hSymm N) (u N)]

/-- Uniform approximation of `∏_{j ∉ B} (1 - 2 x_j / n + z_j / (n(n-1)))` by
`exp(-2 (m/n) * κ)` over `|B| ≤ b` when `m = o(n^2)` and `E[X_{i_*}^2] = O(1)`. -/
theorem tendsto_uniform_prod_two_zero {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (b : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ B : Finset (Fin (m N)), B.card ≤ b →
      |(∏ j ∈ Finset.univ \ B,
          (1 - 2 * (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ) +
            (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N j ω)) 2 : ℝ) ∂P N) /
              ((n N : ℝ) * ((n N : ℝ) - 1)))) *
          Real.exp (2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) - 1| < ε := by
  obtain ⟨δ, hδ_lim, hδ_nn, hδ_ev⟩ := tendsto_max_mean_div_eq_zero hn hmn hSymm hX2
  obtain ⟨C, hC⟩ := hX2; let C' := max C 1
  have hC'_pos : 0 < C' := lt_max_of_lt_right zero_lt_one
  let x : ∀ N, Fin (m N) → ℝ := fun N i ↦ ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N
  let z : ∀ N, Fin (m N) → ℝ := fun N i ↦
    ∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N
  let w : ∀ N, Fin (m N) → ℝ := fun N i ↦
    2 * (x N i / (n N : ℝ)) - z N i / ((n N : ℝ) * ((n N : ℝ) - 1))
  let sqB : ℕ → ℝ := fun N ↦ 4 * ((m N : ℝ) / (n N : ℝ) ^ 2 * C')
  let zTerm : ℕ → ℝ := fun N ↦ (m N : ℝ) * C' / ((n N : ℝ) * ((n N : ℝ) - 1))
  have hEv : ∀ᶠ N in atTop,
      (∀ i, 0 ≤ w N i ∧ w N i ≤ 2 * δ N) ∧ ∑ i : Fin (m N), w N i ^ 2 ≤ sqB N ∧
      ∑ i : Fin (m N), w N i =
        2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N) -
          ∑ i : Fin (m N), z N i / ((n N : ℝ) * ((n N : ℝ) - 1)) ∧
      0 ≤ ∑ i : Fin (m N), z N i / ((n N : ℝ) * ((n N : ℝ) - 1)) ∧
      ∑ i : Fin (m N), z N i / ((n N : ℝ) * ((n N : ℝ) - 1)) ≤ zTerm N := by
    filter_upwards [hδ_ev, hC, hn.eventually_ge_atTop 2] with N hN_δ hN_X2 hNn
    have hG : ∀ j, AEMeasurable (G N j) (P N) := fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
    have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
      linarith
    have hnum1 := (sum_sq_integral_nonIsolatedCount_le hG).trans
      (mul_le_mul_of_nonneg_left (hN_X2.trans (le_max_left C 1)) (Nat.cast_nonneg _))
    have hw_bounds := fun i ↦ two_zero_weight_bounds hNn hG i
    refine ⟨fun i ↦ ⟨(hw_bounds i).2.2,
        (hw_bounds i).2.1.trans (mul_le_mul_of_nonneg_left (hN_δ i).1 zero_le_two)⟩, ?_, ?_,
      Finset.sum_nonneg fun i _ ↦ div_nonneg (integral_descFactorial_nonIsolatedCount_nonneg
        _ _ _) (mul_pos hn_pos hn1_pos).le, ?_⟩
    · calc ∑ i : Fin (m N), w N i ^ 2
          ≤ ∑ i : Fin (m N), 4 * (x N i / (n N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h0 := (hw_bounds i).2.2; have hle := (hw_bounds i).2.1
            nlinarith [sq_nonneg (2 * (x N i / (n N : ℝ)) - w N i)]
        _ = 4 * ((∑ i : Fin (m N), x N i ^ 2) / (n N : ℝ) ^ 2) := by
            simp_rw [div_pow, ← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ sqB N := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum1 (sq_nonneg _))
            (by norm_num)).trans_eq (by dsimp only [sqB]; ring)
    · have hx := sum_w_nonIsolated_eq (by omega : 1 ≤ n N) (P N) (G N)
      simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hx]; ring
    · rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right ((sum_integral_descFactorial_nonIsolatedCount_le hG).trans
        (mul_le_mul_of_nonneg_left (hN_X2.trans (le_max_left C 1)) (Nat.cast_nonneg _)))
        (mul_pos hn_pos hn1_pos).le
  have hmain := tendsto_uniform_prod_general w
    (fun N ↦ 2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))
    (fun N ↦ ∑ i : Fin (m N), z N i / ((n N : ℝ) * ((n N : ℝ) - 1)))
    (fun N ↦ 2 * δ N) sqB zTerm b (by simpa using hδ_lim.const_mul 2)
    (fun N ↦ mul_nonneg zero_le_two (hδ_nn N))
    (by
      simpa [sqB] using
        (hmn.tendsto_div_nhds_zero.mul (tendsto_const_nhds (x := C'))).const_mul 4)
    (fun N ↦ mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      hC'_pos.le))
    (tendsto_mul_div_sub_one_zero hn hmn C') (fun N ↦ by
      rcases Nat.eq_zero_or_pos (n N) with h0 | hpos
      · simp [zTerm, h0]
      · have : (1 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hpos
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC'_pos.le)
          (mul_nonneg (Nat.cast_nonneg _) (by linarith))) hEv
  intro ε hε; filter_upwards [hmain ε hε] with N hN B hBb
  simpa only [show ∀ j, 1 - 2 * (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ) +
      (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N j ω)) 2 : ℝ) ∂P N) /
        ((n N : ℝ) * ((n N : ℝ) - 1)) = 1 - w N j from fun j ↦ by dsimp only [w, x, z]; ring]
    using hN B hBb

/-- When `m = o(n^2)` and `E[X_{i_*}^2] = O(1)`,
`(∏ i, (1 - 2 E[X_i] / n + E[(X_i)_2] / (n(n-1)))) * exp(2 (m / n) * κ)` tends to `1`. -/
theorem tendsto_prod_two_zero_formula_mul_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    Tendsto (fun N ↦ (∏ i : Fin (m N),
        (1 - 2 * (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ) +
          (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
            ((n N : ℝ) * ((n N : ℝ) - 1)))) *
      Real.exp (2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_uniform_prod_two_zero hn hmn hSymm hX2 0 ε hε)
  exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN ∅ (by simp)⟩

/-- Under independence across communities, `m = o(n^2)`, `E[X_{i_*}^2] = O(1)`, and eventual
`u N ≠ v N`, `P{d'(u) = 0 ∧ d'(v) = 0} * exp(2 (m / n) * κ)` tends to `1`. -/
theorem tendsto_prod_two_zero_mul_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    {u v : ∀ N, Fin (n N)} (huv : ∀ᶠ N in atTop, u N ≠ v N) :
    Tendsto (fun N ↦ (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 0 ∧
        activeCommCount (fun i ↦ G N i ω) (v N) = 0} *
      Real.exp (2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))) atTop (𝓝 1) := by
  refine (tendsto_prod_two_zero_formula_mul_exp hn hmn hSymm hX2).congr' ?_
  filter_upwards [hn.eventually_ge_atTop 2, huv] with N hNn hNe
  rw [probReal_pair_activeCommCount_eq_zero hNn (hIndep N) (hSymm N) hNe]

private lemma isBigO_uniform_one_sub_prod_general {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (b : ℕ) (cMul : ℝ) (hcMul : 0 ≤ cMul) (w : ∀ N, Fin (m N) → ℝ)
    (hwEv : ∀ᶠ N in atTop, ∀ i : Fin (m N),
      0 ≤ w N i ∧ w N i ≤ 1 ∧ w N i ≤ cMul * ((∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) /
        (n N : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ B : Finset (Fin (m N)), B.card ≤ b →
      0 ≤ 1 - ∏ i ∈ B, (1 - w N i) ∧
      1 - ∏ i ∈ B, (1 - w N i) ≤ C * Real.sqrt (Real.log (n N) / (n N : ℝ)) := by
  obtain ⟨C₀, hC₀, hmax⟩ := isBigO_max_sq_mean_and_descFactorial hn hmn hSymm hX2
  refine ⟨cMul * (b : ℝ) * Real.sqrt C₀,
    mul_nonneg (mul_nonneg hcMul (Nat.cast_nonneg _)) (Real.sqrt_nonneg _), ?_⟩
  filter_upwards [hmax, hwEv, hn.eventually_ge_atTop 2] with N hN hNw hNn B hBb
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hsub := one_sub_prod_one_sub_le_sum B (fun i ↦ (hNw i).1) (fun i ↦ (hNw i).2.1)
  refine ⟨sub_nonneg.mpr hsub.2.1, hsub.2.2.trans ?_⟩
  have hwi : ∀ i, w N i ≤ cMul * (Real.sqrt C₀ * Real.sqrt (Real.log (n N) / (n N : ℝ))) :=
    fun i ↦ (hNw i).2.2.trans (mul_le_mul_of_nonneg_left (by
      rw [← Real.sqrt_mul hC₀]
      exact Real.le_sqrt_of_sq_le (by
        rw [div_pow]; exact (div_le_div_of_nonneg_right (hN i).1 (sq_nonneg _)).trans_eq
          (by field_simp [hn_pos.ne']))) hcMul)
  calc ∑ i ∈ B, w N i
      ≤ ∑ _ ∈ B, (cMul * (Real.sqrt C₀ * Real.sqrt (Real.log (n N) / (n N : ℝ)))) :=
        Finset.sum_le_sum fun i _ ↦ hwi i
    _ = (B.card : ℝ) * (cMul * (Real.sqrt C₀ * Real.sqrt (Real.log (n N) / (n N : ℝ)))) := by
        simp [nsmul_eq_mul]
    _ ≤ (b : ℝ) * (cMul * (Real.sqrt C₀ * Real.sqrt (Real.log (n N) / (n N : ℝ)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBb)
          (mul_nonneg hcMul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = (cMul * (b : ℝ) * Real.sqrt C₀) * Real.sqrt (Real.log (n N) / (n N : ℝ)) := by ring

/-- Under `m = O(n * log n)` and `E[X_{i_*}^2] = O(1)`,
`1 - ∏_{i ∈ B} (1 - E[X_i] / n) = O(√(log n / n))` uniformly over subsets `B` with `B.card ≤ b`. -/
theorem isBigO_uniform_one_sub_prod_one_sub_div {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ B : Finset (Fin (m N)), B.card ≤ b →
      0 ≤ 1 - ∏ i ∈ B, (1 - (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)) ∧
      1 - ∏ i ∈ B, (1 - (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)) ≤
        C * Real.sqrt (Real.log (n N) / (n N : ℝ)) := by
  refine isBigO_uniform_one_sub_prod_general hn hmn hSymm hX2 b 1 zero_le_one
    (fun N i ↦ (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)) ?_
  filter_upwards [hn.eventually_ge_atTop 1] with N hNn i
  have hG : AEMeasurable (G N i) (P N) := (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  exact ⟨div_nonneg (integral_nonIsolatedCount_nonneg _ _ _) hn_pos.le,
    div_le_one_of_le₀ (integral_nonIsolatedCount_le hG) hn_pos.le, by rw [one_mul]⟩

/-- Under `m = O(n * log n)` and `E[X_{i_*}^2] = O(1)`,
`1 - ∏_{i ∈ B} (1 - 2 E[X_i] / n + E[(X_i)_2] / (n(n-1))) = O(√(log n / n))` uniformly in
`B.card ≤ b`. -/
theorem isBigO_uniform_one_sub_prod_two_zero {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ B : Finset (Fin (m N)), B.card ≤ b →
      0 ≤ 1 - ∏ i ∈ B, (1 - 2 * (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ) +
        (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
          ((n N : ℝ) * ((n N : ℝ) - 1))) ∧
      1 - ∏ i ∈ B, (1 - 2 * (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ) +
        (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
          ((n N : ℝ) * ((n N : ℝ) - 1))) ≤
        C * Real.sqrt (Real.log (n N) / (n N : ℝ)) := by
  obtain ⟨δ, hδ_lim, _, hδ_ev⟩ := tendsto_max_mean_div_eq_zero hn
    (isLittleO_sq_of_isBigO_mul_log hn hmn) hSymm hX2
  let w : ∀ N, Fin (m N) → ℝ := fun N i ↦
    2 * ((∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)) -
      (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
        ((n N : ℝ) * ((n N : ℝ) - 1))
  obtain ⟨C, hC, hEv⟩ := isBigO_uniform_one_sub_prod_general hn hmn hSymm hX2 b 2 zero_le_two w (by
    have h2δ : Tendsto (fun N ↦ 2 * δ N) atTop (𝓝 0) := by simpa using hδ_lim.const_mul 2
    filter_upwards [hδ_ev, h2δ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hn.eventually_ge_atTop 2] with N hN_δ hδ_half hNn i
    have hb := two_zero_weight_bounds hNn (fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd) i
    exact ⟨hb.2.2, hb.2.1.trans ((mul_le_mul_of_nonneg_left (hN_δ i).1 zero_le_two).trans hδ_half),
      hb.2.1⟩)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with N hN B hBb
  simpa only [show ∀ i, 1 - 2 * (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ) +
      (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
        ((n N : ℝ) * ((n N : ℝ) - 1)) = 1 - w N i from fun i ↦ by dsimp only [w]; ring]
    using hN B hBb

end ProductApproximations

end Papers.arxiv_2602_02166

end
