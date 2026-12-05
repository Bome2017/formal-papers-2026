module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.PermIntersecting
public import Mathlib.Combinatorics.Derangements.Finite

import PaperLib.Combinatorics.Derangements.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2605_26051.Defs

/-!
# Small-`t` Regime of `thm:not_too_close` (`t ≤ n ^ 0.99`)

Formalizes the small-`t` regime ($t \le n^{0.99}$) of Theorem `thm:not_too_close` from
`permutations_paper_57.tex` (`arXiv:2605.26051v1`) directly under
standard Lean axioms using Kupavskii's spread approximation
(`Finset.kupavskii_spread_approximation`) and nontrivial core bound
(`Finset.kupavskii_nontrivial_cores`), together with a direct derangement-avoidance stability bound
on `akPermFamily n t 0`.

## Main declarations

- `Papers.arxiv_2605_26051.card_inter_akPermFamily_zero_le_of_not_subset`: if a `t`-intersecting
  permutation family `ℱ` on `Fin n` is not contained in `akPermFamily n t 0` (`t ≤ n`), then
  `|(ℱ ∩ akPermFamily n t 0)| ≤ (n - t)! - numDerangements (n - t)`.
- `Papers.arxiv_2605_26051.card_inter_translateFamily_zero_le_of_not_subset`: translated
  variant of `card_inter_akPermFamily_zero_le_of_not_subset`.
- `Papers.arxiv_2605_26051.small_t_not_too_close`: explicit `o(1)` function tending to `0`
  such that for all sufficiently large `n`, all `t` with `(t : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ)`, and
  every `t`-intersecting `ℱ : Finset (Equiv.Perm (Fin n))`, both (a) `ℱ.card ≤ maxAkCard n t`
  and (b) if `ℱ` is not contained in any `translateFamily σ τ (akPermFamily n t k)` for
  `k ≤ (n - t) / 2`, then `ℱ.card ≤ (1 - exp (-1) + o n) * maxAkCard n t`.

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):
- Lines 500–503 and 2303–2305: small-`t` regime (`t < n^{0.99}`, extended cleanly to
  `t ≤ n^{0.99}`) of `\label{thm:not_too_close}`, proved directly via
  `Finset.kupavskii_spread_approximation`, `Finset.kupavskii_nontrivial_cores`, and
  `Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26051

open Equiv.Perm Finset Filter
open scoped Topology

section DerangementStability

private lemma card_filter_lt_eq (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  have hImg :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image Fin.val = Finset.range m := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi,
      fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
  have hinj : Set.InjOn Fin.val
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  rw [← Finset.card_image_of_injOn hinj, hImg, Finset.card_range]

private lemma card_avoid_perm_compl_ge {α : Type*} [Fintype α] [DecidableEq α]
    (π₀ : Equiv.Perm α) (D : Finset α)
    [DecidablePred fun π : Equiv.Perm α ↦ (∀ i ∈ D, π i = i) ∧ ∀ i, i ∉ D → π i ≠ π₀ i] :
    numDerangements (Fintype.card α - D.card) ≤
      (Finset.univ.filter fun π : Equiv.Perm α ↦
        (∀ i ∈ D, π i = i) ∧ ∀ i, i ∉ D → π i ≠ π₀ i).card := by
  classical
  let C := {i : α // i ∉ D}
  let A : Finset C := Finset.univ.filter fun x : C ↦ π₀ x.1 ∈ D
  let B : Finset C := Finset.univ.filter fun x : C ↦ π₀⁻¹ x.1 ∈ D
  have hAB : Fintype.card A = Fintype.card B := by
    have hSub : Fintype.card {x : C // x ∉ A} = Fintype.card {x : C // x ∉ B} := by
      have hSubA : {x : C // x ∉ A} ≃ {y : α // y ∉ D ∧ π₀ y ∉ D} :=
        ⟨fun x ↦ ⟨x.1.1, x.1.2, by
            have hx := x.2
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx⟩,
         fun y ↦ ⟨⟨y.1, y.2.1⟩, by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            exact y.2.2⟩,
         fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have hSubB : {x : C // x ∉ B} ≃ {z : α // z ∉ D ∧ π₀⁻¹ z ∉ D} :=
        ⟨fun x ↦ ⟨x.1.1, x.1.2, by
            have hx := x.2
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx⟩,
         fun z ↦ ⟨⟨z.1, z.2.1⟩, by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            exact z.2.2⟩,
         fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have hPerm : {y : α // y ∉ D ∧ π₀ y ∉ D} ≃ {z : α // z ∉ D ∧ π₀⁻¹ z ∉ D} :=
        ⟨fun y ↦ ⟨π₀ y.1, y.2.2, by simpa using y.2.1⟩,
         fun z ↦ ⟨π₀⁻¹ z.1, z.2.2, by simpa using z.2.1⟩,
         fun y ↦ Subtype.ext (π₀.symm_apply_apply y.1),
         fun z ↦ Subtype.ext (π₀.apply_symm_apply z.1)⟩
      exact (Fintype.card_congr hSubA).trans
        ((Fintype.card_congr hPerm).trans (Fintype.card_congr hSubB).symm)
    have hCA : (Finset.univ \ A).card + A.card = Fintype.card C := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ]
    have hCB : (Finset.univ \ B).card + B.card = Fintype.card C := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B), Finset.card_univ]
    have hAc : (Finset.univ \ A).card = Fintype.card {x : C // x ∉ A} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩,
        fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hBc : (Finset.univ \ B).card = Fintype.card {x : C // x ∉ B} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩,
        fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.card_coe, Fintype.card_coe]
    omega
  let eAB : A ≃ B := (Fintype.equivFin A).trans ((Fin.castOrderIso hAB).toEquiv.trans
    (Fintype.equivFin B).symm)
  let ρ : Equiv.Perm C :=
    ⟨fun x ↦ if hx : x ∈ A then (eAB ⟨x, hx⟩).1 else
        ⟨π₀ x.1, by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx⟩,
     fun y ↦ if hy : y ∈ B then (eAB.symm ⟨y, hy⟩).1 else
        ⟨π₀⁻¹ y.1, by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact hy⟩,
     fun x ↦ by
       by_cases hx : x ∈ A
       · have hy : (eAB ⟨x, hx⟩).1 ∈ B := (eAB ⟨x, hx⟩).2
         simp only [hx, ↓reduceDIte, hy, Subtype.coe_eta, Equiv.symm_apply_apply]
       · have hnotB : (⟨π₀ x.1, by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact hx⟩ : C) ∉ B := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using x.2
         simp only [hx, ↓reduceDIte, hnotB]
         exact Subtype.ext (π₀.symm_apply_apply x.1),
     fun y ↦ by
       by_cases hy : y ∈ B
       · have hx : (eAB.symm ⟨y, hy⟩).1 ∈ A := (eAB.symm ⟨y, hy⟩).2
         simp only [hy, ↓reduceDIte, hx, Subtype.coe_eta, Equiv.apply_symm_apply]
       · have hnotA : (⟨π₀⁻¹ y.1, by
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exact hy⟩ : C) ∉ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using y.2
         simp only [hy, ↓reduceDIte, hnotA]
         exact Subtype.ext (π₀.apply_symm_apply y.1)⟩
  have hρ_eq : ∀ x : C, π₀ x.1 ∉ D → (ρ x).1 = π₀ x.1 := fun x hx ↦ by
    have hnotA : x ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
    simp only [ρ, Equiv.coe_fn_mk, hnotA, ↓reduceDIte]
  let f : derangements C →
      {π : Equiv.Perm α // (∀ i ∈ D, π i = i) ∧ ∀ i, i ∉ D → π i ≠ π₀ i} :=
    fun ⟨τ, hτ⟩ ↦
      ⟨⟨fun i ↦ if hi : i ∈ D then i else ((ρ * τ) ⟨i, hi⟩).1,
        fun j ↦ if hj : j ∈ D then j else ((ρ * τ).symm ⟨j, hj⟩).1,
        fun i ↦ by
          by_cases hi : i ∈ D
          · simp only [hi, ↓reduceDIte]
          · have hmem : ((ρ * τ) ⟨i, hi⟩).1 ∉ D := ((ρ * τ) ⟨i, hi⟩).2
            simp only [hi, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply],
        fun j ↦ by
          by_cases hj : j ∈ D
          · simp only [hj, ↓reduceDIte]
          · have hmem : ((ρ * τ).symm ⟨j, hj⟩).1 ∉ D := ((ρ * τ).symm ⟨j, hj⟩).2
            simp only [hj, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩,
       ⟨fun i hi ↦ by simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte],
        fun i hi heq ↦ by
          simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte] at heq
          by_cases hπD : π₀ i ∈ D
          · exact ((ρ * τ) ⟨i, hi⟩).2 (heq.symm ▸ hπD)
          · have hρeq : (ρ ⟨i, hi⟩).1 = π₀ i := hρ_eq ⟨i, hi⟩ hπD
            have hτfix : τ ⟨i, hi⟩ = ⟨i, hi⟩ := by
              apply ρ.injective
              apply Subtype.ext
              exact heq.trans hρeq.symm
            exact hτ ⟨i, hi⟩ hτfix⟩⟩
  have hf_inj : Function.Injective f := by
    intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ hEq
    refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    have hFun := Equiv.Perm.ext_iff.mp (congrArg Subtype.val hEq) x.1
    simp only [f, Equiv.coe_fn_mk, x.2, ↓reduceDIte] at hFun
    exact ρ.injective (Subtype.ext hFun)
  have hCardC : Fintype.card C = Fintype.card α - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  calc numDerangements (Fintype.card α - D.card)
      = Fintype.card (derangements C) := by rw [card_derangements_eq_numDerangements, hCardC]
    _ ≤ Fintype.card {π : Equiv.Perm α //
          (∀ i ∈ D, π i = i) ∧ ∀ i, i ∉ D → π i ≠ π₀ i} :=
        Fintype.card_le_of_injective f hf_inj
    _ = (Finset.univ.filter fun π : Equiv.Perm α ↦
          (∀ i ∈ D, π i = i) ∧ ∀ i, i ∉ D → π i ≠ π₀ i).card := by
        rw [← Fintype.card_subtype]

/-- **Derangement stability at `k = 0`**: if `t ≤ n`, `ℱ` is `t`-intersecting on `Fin n`, and
`ℱ ⊈ akPermFamily n t 0`, then `#(ℱ ∩ akPermFamily n t 0) ≤ (n - t)! - numDerangements (n - t)`.
-/
theorem card_inter_akPermFamily_zero_le_of_not_subset {n t : ℕ} (ht : t ≤ n)
    {ℱ : Finset (Equiv.Perm (Fin n))} (hℱ : IsPermTIntersecting t ℱ)
    (hnot : ¬ ℱ ⊆ akPermFamily n t 0) :
    (ℱ ∩ akPermFamily n t 0).card ≤ (n - t).factorial - numDerangements (n - t) := by
  classical
  obtain ⟨π₀, hπ₀ℱ, hπ₀not⟩ := Finset.not_subset.mp hnot
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t
  have hDcard : D.card = t := card_filter_lt_eq n t ht
  let 𝒢 : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      (∀ i ∈ D, π i = i) ∧ ∀ i, i ∉ D → π i ≠ π₀ i
  have h𝒢_sub : 𝒢 ⊆ akPermFamily n t 0 := fun π hπ ↦ by
    obtain ⟨hfix, _⟩ := (Finset.mem_filter.mp hπ).2
    refine mem_akPermFamily_iff.mpr ?_
    simp only [mul_zero, add_zero]
    refine hDcard.ge.trans (Finset.card_le_card fun i hi ↦ ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2, hfix i hi⟩
  have h𝒢_disj : Disjoint (ℱ ∩ akPermFamily n t 0) 𝒢 := by
    rw [Finset.disjoint_left]
    intro π hπ₁ hπ₂
    have hπℱ : π ∈ ℱ := (Finset.mem_inter.mp hπ₁).1
    obtain ⟨hfix, havoid⟩ := (Finset.mem_filter.mp hπ₂).2
    have hInter_ge : t ≤ (Finset.univ.filter fun i : Fin n ↦ π i = π₀ i).card :=
      isPermTIntersecting_iff.mp hℱ π hπℱ π₀ hπ₀ℱ
    have hInter_sub : (Finset.univ.filter fun i : Fin n ↦ π i = π₀ i) ⊆
        Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t ∧ π₀ i = i := by
      intro i hi
      have hπeq : π i = π₀ i := (Finset.mem_filter.mp hi).2
      by_cases hiD : i ∈ D
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (Finset.mem_filter.mp hiD).2, (hfix i hiD ▸ hπeq).symm⟩
      · exact absurd hπeq (havoid i hiD)
    have hπ₀mem : π₀ ∈ akPermFamily n t 0 := mem_akPermFamily_iff.mpr <| by
      simp only [mul_zero, add_zero]
      exact hInter_ge.trans (Finset.card_le_card hInter_sub)
    exact hπ₀not hπ₀mem
  have hSum : (ℱ ∩ akPermFamily n t 0).card + 𝒢.card ≤ (akPermFamily n t 0).card := by
    rw [← Finset.card_union_of_disjoint h𝒢_disj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right h𝒢_sub)
  have h𝒢_ge : numDerangements (n - t) ≤ 𝒢.card := by
    have h := card_avoid_perm_compl_ge π₀ D
    rwa [Fintype.card_fin, hDcard] at h
  rw [card_akPermFamily_zero ht] at hSum
  omega

/-- Two-sided translated form of `card_inter_akPermFamily_zero_le_of_not_subset`. -/
theorem card_inter_translateFamily_zero_le_of_not_subset {n t : ℕ} (ht : t ≤ n)
    {σ τ : Equiv.Perm (Fin n)} {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ : IsPermTIntersecting t ℱ)
    (hnot : ¬ ℱ ⊆ translateFamily σ τ (akPermFamily n t 0)) :
    (ℱ ∩ translateFamily σ τ (akPermFamily n t 0)).card ≤
      (n - t).factorial - numDerangements (n - t) := by
  let ℱ' : Finset (Equiv.Perm (Fin n)) := translateFamily σ⁻¹ τ⁻¹ ℱ
  have hℱ' : IsPermTIntersecting t ℱ' := (isPermTIntersecting_translateFamily_iff σ⁻¹ τ⁻¹ ℱ).mpr hℱ
  have hnot' : ¬ ℱ' ⊆ akPermFamily n t 0 := by
    intro hsub
    apply hnot
    intro π hπ
    have hmem : σ⁻¹ * π * τ⁻¹ ∈ ℱ' := by
      rw [mem_translateFamily_iff]
      simpa [mul_assoc] using hπ
    exact mem_translateFamily_iff.mpr (hsub hmem)
  have hCardEq : (ℱ ∩ translateFamily σ τ (akPermFamily n t 0)).card =
      (ℱ' ∩ akPermFamily n t 0).card := by
    refine Finset.card_nbij' (fun π ↦ σ⁻¹ * π * τ⁻¹) (fun π ↦ σ * π * τ) ?_ ?_ ?_ ?_
    · intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hπ)
      rw [mem_translateFamily_iff] at h2
      refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, h2⟩)
      rw [mem_translateFamily_iff]
      simpa [mul_assoc] using h1
    · intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hπ)
      rw [mem_translateFamily_iff] at h1
      refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩)
      · simpa [mul_assoc] using h1
      · rw [mem_translateFamily_iff]
        simpa [mul_assoc] using h2
    · intro π _; simp [mul_assoc]
    · intro π _; simp [mul_assoc]
  rw [hCardEq]
  exact card_inter_akPermFamily_zero_le_of_not_subset ht hℱ' hnot'

end DerangementStability

section SmallTRegime

private lemma log_le_rpow_div_small {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  rw [le_div_iff₀ hc, mul_comm, ← Real.log_rpow hx]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)]

private lemma logb_two_mul_le_rpow_small {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ (16384 / c) * (n : ℝ) ^ c := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp4 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_three]
    have h := Real.log_lt_log (Real.exp_pos 1) hexp4
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h
    linarith
  have hlog2n : Real.log (2 * n : ℝ) ≤ (2 / c) * (n : ℝ) ^ c := by
    calc Real.log (2 * n : ℝ)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * ((n : ℝ) ^ c / c) :=
          mul_le_mul_of_nonneg_left (log_le_rpow_div_small hn_pos hc) (by norm_num)
      _ = (2 / c) * (n : ℝ) ^ c := by ring
  have hlog2n_nonneg : 0 ≤ Real.log (2 * n : ℝ) := Real.log_nonneg (by linarith)
  have hlogb : Real.logb 2 (2 * n : ℝ) ≤ (4 / c) * (n : ℝ) ^ c := by
    rw [Real.logb]
    calc Real.log (2 * n : ℝ) / Real.log 2
        ≤ Real.log (2 * n : ℝ) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left hlog2n_nonneg (by norm_num) hlog2.le
      _ = 2 * Real.log (2 * n : ℝ) := by ring
      _ ≤ 2 * ((2 / c) * (n : ℝ) ^ c) := mul_le_mul_of_nonneg_left hlog2n (by norm_num)
      _ = (4 / c) * (n : ℝ) ^ c := by ring
  calc (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ)
      ≤ (2 : ℝ) ^ 12 * ((4 / c) * (n : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_left hlogb (by positivity)
    _ = (16384 / c) * (n : ℝ) ^ c := by norm_num; ring

private lemma starAt_perfectMatchingGraphs_of_card {n t : ℕ} {T : Finset (Fin n × Fin n)}
    (hT_pp : T.IsPartialPerm n) (hT_card : #T = t) {ℱ : Finset (Equiv.Perm (Fin n))} :
    ∃ σ τ : Equiv.Perm (Fin n),
      (ℱ \ translateFamily σ τ (akPermFamily n t 0)).card =
        ((ℱ.image (BooleanFunction.permGraph n)) \
          ((BooleanFunction.perfectMatchingGraphs n).starAt T)).card := by
  have hT_card' : #T = t + 2 * 0 := by simpa using hT_card
  obtain ⟨σ, τ, hrel⟩ := exists_translateFamily_of_isPartialPerm hT_pp hT_card'
  refine ⟨σ, τ, ?_⟩
  have hEq : (ℱ.image (BooleanFunction.permGraph n)) \
      ((BooleanFunction.perfectMatchingGraphs n).starAt T) =
      (ℱ \ translateFamily σ τ (akPermFamily n t 0)).image (BooleanFunction.permGraph n) := by
    ext A
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_starAt,
      BooleanFunction.mem_perfectMatchingGraphs_iff]
    constructor
    · rintro ⟨⟨π, hπℱ, rfl⟩, hnot⟩
      refine ⟨π, ⟨hπℱ, fun hmem ↦ hnot ⟨⟨π, rfl⟩, ?_⟩⟩, rfl⟩
      have hle : t ≤ (BooleanFunction.permGraph n π ∩ T).card := by
        simpa using (hrel π).2 hmem
      have hsub : BooleanFunction.permGraph n π ∩ T = T :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hT_card.symm ▸ hle)
      exact hsub ▸ Finset.inter_subset_left
    · rintro ⟨π, ⟨hπℱ, hπnot⟩, rfl⟩
      refine ⟨⟨π, hπℱ, rfl⟩, fun ⟨_, hTsub⟩ ↦ hπnot ((hrel π).1 ?_)⟩
      have hEqInt : BooleanFunction.permGraph n π ∩ T = T :=
        Finset.inter_eq_right.mpr hTsub
      rw [hEqInt, hT_card, add_zero]
  rw [hEq, Finset.card_image_of_injective _ (BooleanFunction.permGraph_injective n)]

private lemma small_t_spread_core_step :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) →
      ∀ ℱ : Finset (Equiv.Perm (Fin n)), IsPermTIntersecting t ℱ →
        (#ℱ : ℝ) ≤ ((n : ℝ) ^ (-(2 / 1000 : ℝ)) + 1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) ∨
        ∃ σ τ : Equiv.Perm (Fin n),
          ((ℱ \ translateFamily σ τ (akPermFamily n t 0)).card : ℝ) ≤
            (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
  have hpow004 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 1000)).comp tendsto_natCast_atTop_atTop
  have hpow002 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 1000)).comp tendsto_natCast_atTop_atTop
  have hpow001 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop
  have hpow01 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hpow004.eventually_gt_atTop (163840 : ℝ),
    hpow004.eventually_ge_atTop (2 * Real.exp 1),
    hpow002.eventually_ge_atTop 4,
    hpow001.eventually_ge_atTop (144 * Real.exp 1),
    hpow01.eventually_ge_atTop 2] with n hn2 h004_big h004_2e h002_4 h001_144e h01_2
  intro t ht1 ht_ub ℱ hℱint
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have ht_le_half : (t : ℝ) ≤ (n : ℝ) / 2 := by
    have hsplit : (n : ℝ) = (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h99 : (t : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by
      simpa [show (0.99 : ℝ) = 99 / 100 by norm_num] using ht_ub
    calc (t : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := h99
      _ = (n : ℝ) ^ (99 / 100 : ℝ) * (2 : ℝ) / 2 := by ring
      _ ≤ (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) / 2 := by gcongr
      _ = (n : ℝ) / 2 := by rw [← hsplit]
  have ht_lt_n : t < n := by
    have : (t : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hhalf_le_u : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub ht_lt_n.le]; linarith
  let q : ℕ := Nat.floor ((n : ℝ) ^ (994 / 1000 : ℝ))
  let r : ℝ := (n : ℝ) ^ (996 / 1000 : ℝ)
  let R : ℝ := (n : ℝ) / Real.exp 1
  let ε₁ : ℝ := (n : ℝ) ^ (-(2 / 1000 : ℝ))
  have hq_le : (q : ℝ) ≤ (n : ℝ) ^ (994 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hq_succ_ge : (n : ℝ) ^ (994 / 1000 : ℝ) ≤ (q : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hq_succ_ge_nat : (n : ℝ) ^ (994 / 1000 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    push_cast; exact hq_succ_ge
  have hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) < r := by
    have hlog := logb_two_mul_le_rpow_small hn2 (by norm_num : (0 : ℝ) < 1 / 10)
    have hpow_le : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (992 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hmul_lt : (163840 : ℝ) * (n : ℝ) ^ (992 / 1000 : ℝ) < r := by
      have hsplit : r = (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (992 / 1000 : ℝ) := by
        dsimp [r]; rw [← Real.rpow_add hn_pos]; norm_num
      rw [hsplit]
      exact mul_lt_mul_of_pos_right h004_big (by positivity)
    calc (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ)
        ≤ (16384 / (1 / 10 : ℝ)) * (n : ℝ) ^ (1 / 10 : ℝ) := hlog
      _ = (163840 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by norm_num
      _ ≤ (163840 : ℝ) * (n : ℝ) ^ (992 / 1000 : ℝ) := by gcongr
      _ < r := hmul_lt
  have hr_q : 2 * (q : ℝ) ≤ r := by
    have hpow002_2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 1000 : ℝ) := by linarith
    have hsplit : r = (n : ℝ) ^ (2 / 1000 : ℝ) * (n : ℝ) ^ (994 / 1000 : ℝ) := by
      dsimp [r]; rw [← Real.rpow_add hn_pos]; norm_num
    calc 2 * (q : ℝ) ≤ 2 * (n : ℝ) ^ (994 / 1000 : ℝ) := by gcongr
      _ ≤ (n : ℝ) ^ (2 / 1000 : ℝ) * (n : ℝ) ^ (994 / 1000 : ℝ) := by gcongr
      _ = r := hsplit.symm
  have hr_R : r < R := by
    have he_lt : Real.exp 1 < (n : ℝ) ^ (4 / 1000 : ℝ) := by linarith [Real.exp_pos 1]
    have hmul : r * Real.exp 1 < r * (n : ℝ) ^ (4 / 1000 : ℝ) :=
      mul_lt_mul_of_pos_left he_lt (by positivity)
    have hsplit : r * (n : ℝ) ^ (4 / 1000 : ℝ) = (n : ℝ) := by
      dsimp [r]; rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsplit] at hmul
    exact (lt_div_iff₀ (Real.exp_pos 1)).mpr hmul
  let 𝒜 : Finset (Finset (Fin n × Fin n)) := BooleanFunction.perfectMatchingGraphs n
  let ℱG : Finset (Finset (Fin n × Fin n)) := ℱ.image (BooleanFunction.permGraph n)
  have hℱ_card : ℱG.card = ℱ.card :=
    Finset.card_image_of_injective _ (BooleanFunction.permGraph_injective n)
  have h𝒜_le : ∀ A ∈ 𝒜, #A ≤ n := fun A hA ↦ by
    obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp hA
    exact (BooleanFunction.card_permGraph n σ).le
  have h𝒜_sp : 𝒜.IsRSpread R :=
    (Finset.isRSpread_iff_isSpreadFamily (by positivity : 0 < R)).mpr <| by
      have hsp := BooleanFunction.isSpreadFamily_perfectMatchingGraphs (by omega : 1 ≤ n)
      simpa [R, inv_div] using hsp
  have hℱ_sub : ℱG ⊆ 𝒜 := fun A hA ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hA
    exact BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩
  have hℱG_int : (ℱG : Set (Finset (Fin n × Fin n))).IsTIntersecting t :=
    Equiv.Perm.isPermTIntersecting_iff_isTIntersecting_permGraph.mp hℱint
  obtain ⟨𝒮, ℱ', h𝒮_int, h𝒮_le, hℱ'_sub, hcov, hℱ'_card⟩ :=
    Finset.kupavskii_spread_approximation (by omega : 1 ≤ n) h𝒜_le h𝒜_sp hℱ_sub hℱG_int
      hr_log hr_q hr_R
  have hℱ'_le : (#ℱ' : ℝ) ≤ (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
    have hratio : r / R = Real.exp 1 * (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
      dsimp [r, R]
      rw [div_div_eq_mul_div, mul_comm, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      have hadd : (n : ℝ) ^ (996 / 1000 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      rw [mul_assoc, hadd, Real.rpow_neg hn_pos.le]
    have hbase_le_pow : r / R ≤ (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by
      rw [hratio]
      have he_le : Real.exp 1 ≤ (n : ℝ) ^ (2 / 1000 : ℝ) := by linarith [Real.exp_one_lt_three]
      calc Real.exp 1 * (n : ℝ) ^ (-(4 / 1000 : ℝ))
          ≤ (n : ℝ) ^ (2 / 1000 : ℝ) * (n : ℝ) ^ (-(4 / 1000 : ℝ)) := by gcongr
        _ = (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hpow_le_rpow : (r / R) ^ (q + 1) ≤ (n : ℝ) ^ (-(2 / 1000 : ℝ) * ((q + 1 : ℕ) : ℝ)) := by
      calc (r / R) ^ (q + 1)
          ≤ ((n : ℝ) ^ (-(2 / 1000 : ℝ))) ^ (q + 1) :=
            pow_le_pow_left₀ (by positivity) hbase_le_pow (q + 1)
        _ = ((n : ℝ) ^ (-(2 / 1000 : ℝ))) ^ ((q + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (n : ℝ) ^ (-(2 / 1000 : ℝ) * ((q + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul hn_pos.le _ _).symm
    have hexp_cmp : -(2 / 1000 : ℝ) * ((q + 1 : ℕ) : ℝ) ≤ -((t : ℝ) + 1) := by
      have h2_prod : (n : ℝ) ^ (992 / 1000 : ℝ) ≤ (2 / 1000 : ℝ) * (n : ℝ) ^ (994 / 1000 : ℝ) := by
        have h1 : (500 : ℝ) ≤ (n : ℝ) ^ (2 / 1000 : ℝ) := by
          have hpow1 : (144 * Real.exp 1 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := h001_144e
          have h288 : (288 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
            have h2e : (2 : ℝ) < Real.exp 1 := by
              have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
              linarith
            linarith
          have hsq : (n : ℝ) ^ (2 / 1000 : ℝ) = ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          nlinarith
        have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n : ℝ) ^ (992 / 1000 : ℝ))
        have hsplit : (n : ℝ) ^ (2 / 1000 : ℝ) * (n : ℝ) ^ (992 / 1000 : ℝ) =
            (n : ℝ) ^ (994 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hsplit] at hm
        linarith
      have h99_992 : (n : ℝ) ^ (99 / 100 : ℝ) + 1 ≤ (n : ℝ) ^ (992 / 1000 : ℝ) := by
        have h1 : (n : ℝ) ^ (99 / 100 : ℝ) * 2 ≤ (n : ℝ) ^ (992 / 1000 : ℝ) := by
          have hsplit : (n : ℝ) ^ (992 / 1000 : ℝ) =
              (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (2 / 1000 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
        linarith
      have h99 : (t : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by
        simpa [show (0.99 : ℝ) = 99 / 100 by norm_num] using ht_ub
      have h1 : (t : ℝ) + 1 ≤ (2 / 1000 : ℝ) * ((q + 1 : ℕ) : ℝ) := calc
        (t : ℝ) + 1 ≤ (n : ℝ) ^ (99 / 100 : ℝ) + 1 := by linarith
        _ ≤ (n : ℝ) ^ (992 / 1000 : ℝ) := h99_992
        _ ≤ (2 / 1000 : ℝ) * (n : ℝ) ^ (994 / 1000 : ℝ) := h2_prod
        _ ≤ (2 / 1000 : ℝ) * ((q + 1 : ℕ) : ℝ) := by gcongr
      linarith
    have hrpow_le : (r / R) ^ (q + 1) ≤ (n : ℝ) ^ (-((t : ℝ) + 1)) :=
      hpow_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hn1 hexp_cmp)
    have hfac_ratio : (n.factorial : ℝ) ≤ (n : ℝ) ^ (t : ℝ) * (((n - t).factorial : ℕ) : ℝ) := by
      have hnat : n.factorial ≤ n ^ t * (n - t).factorial := by
        rw [← Nat.factorial_mul_descFactorial ht_lt_n.le, mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n t)
      have hreal : (n.factorial : ℝ) ≤ (n : ℝ) ^ t * (((n - t).factorial : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Real.rpow_natCast]
    have h𝒜_card : (#𝒜 : ℝ) = (n.factorial : ℝ) := by
      dsimp [𝒜]; rw [BooleanFunction.card_perfectMatchingGraphs]
    have hrpow_prod : (n : ℝ) ^ (-((t : ℝ) + 1)) * (n : ℝ) ^ (t : ℝ) = 1 / (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
      rw [Real.rpow_neg_one, ← one_div]
    calc (#ℱ' : ℝ)
        ≤ (r / R) ^ (q + 1) * (#𝒜 : ℝ) := hℱ'_card
      _ ≤ (n : ℝ) ^ (-((t : ℝ) + 1)) * ((n : ℝ) ^ (t : ℝ) * (((n - t).factorial : ℕ) : ℝ)) := by
          rw [h𝒜_card]
          exact mul_le_mul hrpow_le hfac_ratio (by positivity) (by positivity)
      _ = ((n : ℝ) ^ (-((t : ℝ) + 1)) * (n : ℝ) ^ (t : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
          ring
      _ = (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by rw [hrpow_prod]
  by_cases h𝒮_triv : (𝒮 : Set (Finset (Fin n × Fin n))).IsTriviallyTIntersecting t
  · by_cases h𝒮_ne : 𝒮.Nonempty
    · obtain ⟨T₀, hT₀_card, hT₀_sub⟩ := h𝒮_triv
      have hstar_sub : 𝒜.starUnion 𝒮 ⊆ 𝒜.starAt T₀ := by
        intro A hA
        obtain ⟨hA𝒜, S, hS𝒮, hSA⟩ := Finset.mem_starUnion.mp hA
        exact Finset.mem_starAt.mpr ⟨hA𝒜, (hT₀_sub hS𝒮).trans hSA⟩
      by_cases hT₀_pp : T₀.IsPartialPerm n
      · obtain ⟨σ, τ, hcard_sdiff⟩ :=
          starAt_perfectMatchingGraphs_of_card hT₀_pp hT₀_card (ℱ := ℱ)
        right
        refine ⟨σ, τ, ?_⟩
        have hFG_sub : ℱG \ 𝒜.starAt T₀ ⊆ ℱ' := by
          intro A hA
          obtain ⟨hAFG, hAnot⟩ := Finset.mem_sdiff.mp hA
          by_contra hAnot'
          have hAstar : A ∈ 𝒜.starUnion 𝒮 := hcov (Finset.mem_sdiff.mpr ⟨hAFG, hAnot'⟩)
          exact hAnot (hstar_sub hAstar)
        have hle_real : ((ℱ \ translateFamily σ τ (akPermFamily n t 0)).card : ℝ) ≤ (#ℱ' : ℝ) := by
          rw [hcard_sdiff]
          exact_mod_cast Finset.card_le_card hFG_sub
        exact hle_real.trans hℱ'_le
      · have hemp_star : 𝒜.starAt T₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
          obtain ⟨hA𝒜, hT₀A⟩ := Finset.mem_starAt.mp hA
          obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp hA𝒜
          exact hT₀_pp (Finset.isPartialPerm_iff.mpr ⟨σ, hT₀A⟩)
        have hemp_union : 𝒜.starUnion 𝒮 = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
            have : A ∈ 𝒜.starAt T₀ := hstar_sub hA
            rw [hemp_star] at this
            exact Finset.notMem_empty A this
        have hℱ_eq_ℱ' : ℱG = ℱ' := Finset.Subset.antisymm (fun A hA ↦ by
          by_contra hnot
          have hmem : A ∈ 𝒜.starUnion 𝒮 := hcov (Finset.mem_sdiff.mpr ⟨hA, hnot⟩)
          rw [hemp_union] at hmem
          exact Finset.notMem_empty A hmem) hℱ'_sub
        left
        have hℱ_le : (#ℱ : ℝ) ≤ (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
          rw [← hℱ_card, hℱ_eq_ℱ']
          exact hℱ'_le
        have hε₁_nonneg : 0 ≤ ε₁ := by positivity
        have hfac_nonneg : (0 : ℝ) ≤ (((n - t).factorial : ℕ) : ℝ) := by positivity
        have hcoef : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 1000 : ℝ)) + 1 / (n : ℝ) := by
          dsimp [ε₁] at hε₁_nonneg; linarith
        exact hℱ_le.trans (mul_le_mul_of_nonneg_right hcoef hfac_nonneg)
    · rw [Finset.not_nonempty_iff_eq_empty] at h𝒮_ne
      subst h𝒮_ne
      have hℱ_eq_ℱ' : ℱG = ℱ' := Finset.Subset.antisymm (fun A hA ↦ by
        by_contra hnot
        have hmem : A ∈ 𝒜.starUnion ∅ := hcov (Finset.mem_sdiff.mpr ⟨hA, hnot⟩)
        rw [Finset.starUnion_empty] at hmem
        exact Finset.notMem_empty A hmem) hℱ'_sub
      left
      have hℱ_le : (#ℱ : ℝ) ≤ (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
        rw [← hℱ_card, hℱ_eq_ℱ']
        exact hℱ'_le
      have hε₁_nonneg : 0 ≤ ε₁ := by positivity
      have hfac_nonneg : (0 : ℝ) ≤ (((n - t).factorial : ℕ) : ℝ) := by positivity
      have hcoef : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 1000 : ℝ)) + 1 / (n : ℝ) := by
        dsimp [ε₁] at hε₁_nonneg; linarith
      exact hℱ_le.trans (mul_le_mul_of_nonneg_right hcoef hfac_nonneg)
  · left
    have h𝒮_nontriv : 𝒮.IsNontriviallyTIntersecting t :=
      Finset.isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mpr ⟨h𝒮_int, h𝒮_triv⟩
    have h𝒜_wsp : 𝒜.IsWeaklySpread (((n - t : ℕ) : ℝ) / Real.exp 1) t :=
      isWeaklySpread_perfectMatchingGraphs ht_lt_n
    have hε₁_nonneg : 0 ≤ ε₁ := by positivity
    have hε₁_le : ε₁ ≤ 1 := by
      dsimp [ε₁]
      rw [Real.rpow_neg hn_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
    have hεR : 24 * (q : ℝ) ≤ ε₁ * (((n - t : ℕ) : ℝ) / Real.exp 1) := by
      have h24 : 24 * (n : ℝ) ^ (994 / 1000 : ℝ) ≤
          ε₁ * (((n : ℝ) / 2) / Real.exp 1) := by
        have h144 : 144 * Real.exp 1 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := h001_144e
        have hpow_ge : 48 * Real.exp 1 ≤ (n : ℝ) ^ (4 / 1000 : ℝ) := by
          have h4_ge_1 : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (4 / 1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          linarith [Real.exp_pos 1]
        have hmul := mul_le_mul_of_nonneg_right hpow_ge
          (by positivity : 0 ≤ (n : ℝ) ^ (994 / 1000 : ℝ))
        have hsplit : (n : ℝ) ^ (4 / 1000 : ℝ) * (n : ℝ) ^ (994 / 1000 : ℝ) =
            (n : ℝ) ^ (998 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hsplit] at hmul
        have hsplit2 : ε₁ * (((n : ℝ) / 2) / Real.exp 1) =
            (n : ℝ) ^ (998 / 1000 : ℝ) / (2 * Real.exp 1) := by
          dsimp [ε₁]
          rw [Real.rpow_neg hn_pos.le]
          have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          have hpow_eq : (n : ℝ) ^ (2 / 1000 : ℝ) * (n : ℝ) ^ (998 / 1000 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h002_ne : (n : ℝ) ^ (2 / 1000 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          calc ((n : ℝ) ^ (2 / 1000 : ℝ))⁻¹ * (((n : ℝ) / 2) / Real.exp 1)
              = ((n : ℝ) ^ (2 / 1000 : ℝ))⁻¹ * ((n : ℝ) / (2 * Real.exp 1)) := by ring
            _ = ((n : ℝ) ^ (2 / 1000 : ℝ))⁻¹ *
                  (((n : ℝ) ^ (2 / 1000 : ℝ) * (n : ℝ) ^ (998 / 1000 : ℝ)) / (2 * Real.exp 1)) := by
                  rw [hpow_eq]
            _ = (n : ℝ) ^ (998 / 1000 : ℝ) / (2 * Real.exp 1) := by
                  field_simp [he_ne, h002_ne]
        rw [hsplit2]
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)]
        linarith
      calc 24 * (q : ℝ) ≤ 24 * (n : ℝ) ^ (994 / 1000 : ℝ) := by gcongr
        _ ≤ ε₁ * (((n : ℝ) / 2) / Real.exp 1) := h24
        _ ≤ ε₁ * (((n - t : ℕ) : ℝ) / Real.exp 1) := by
            gcongr
    have hcore := Finset.kupavskii_nontrivial_cores h𝒜_wsp h𝒮_nontriv h𝒮_le hε₁_nonneg hε₁_le hεR
    rw [maxDegreeAt_perfectMatchingGraphs ht_lt_n.le] at hcore
    have hFG_sub : ℱG ⊆ 𝒜.starUnion 𝒮 ∪ ℱ' := fun A hA ↦ by
      by_cases hA' : A ∈ ℱ'
      · exact Finset.mem_union_right _ hA'
      · exact Finset.mem_union_left _ (hcov (Finset.mem_sdiff.mpr ⟨hA, hA'⟩))
    have hFG_card : (#ℱG : ℝ) ≤ (#(𝒜.starUnion 𝒮) : ℝ) + (#ℱ' : ℝ) := by
      exact_mod_cast (Finset.card_le_card hFG_sub).trans (Finset.card_union_le _ _)
    rw [hℱ_card] at hFG_card
    calc (#ℱ : ℝ) ≤ (#(𝒜.starUnion 𝒮) : ℝ) + (#ℱ' : ℝ) := hFG_card
      _ ≤ ε₁ * (((n - t).factorial : ℕ) : ℝ) + (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) :=
          add_le_add hcore hℱ'_le
      _ = ((n : ℝ) ^ (-(2 / 1000 : ℝ)) + 1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
          dsimp [ε₁]; ring

/-- **Small-`t` regime (`t ≤ n ^ 0.99`) of `thm:not_too_close`**:
there exists `o : ℕ → ℝ` tending to `0` as `n → ∞` such that for all sufficiently large `n`,
for all `t : ℕ` with `(t : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ)` and every `t`-intersecting permutation
family `ℱ : Finset (Equiv.Perm (Fin n))`:
- (a) `ℱ.card ≤ maxAkCard n t`, and
- (b) if `ℱ` is not contained in any `translateFamily σ τ (akPermFamily n t k)` with
  `k ≤ (n - t) / 2`, then `(ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * (maxAkCard n t : ℝ)`. -/
theorem small_t_not_too_close :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) →
        ∀ ℱ : Finset (Equiv.Perm (Fin n)), IsPermTIntersecting t ℱ →
          ℱ.card ≤ maxAkCard n t ∧
          ((¬ ∃ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), k ≤ (n - t) / 2 ∧
              ℱ ⊆ translateFamily σ τ (akPermFamily n t k)) →
            (ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * (maxAkCard n t : ℝ)) := by
  let o : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 / 1000 : ℝ)) + 3 / (n : ℝ)
  refine ⟨o, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 1000 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 1000)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [o] using h1.add h2
  have hpow002 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 1000)).comp tendsto_natCast_atTop_atTop
  have hpow01 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100,
    hpow002.eventually_ge_atTop 4,
    hpow01.eventually_ge_atTop 2,
    small_t_spread_core_step] with n hn100 h002_4 h01_2 hcore
  intro t ht_ub ℱ hℱint
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have ht_le_half : (t : ℝ) ≤ (n : ℝ) / 2 := by
    have hsplit : (n : ℝ) = (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h99 : (t : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by
      simpa [show (0.99 : ℝ) = 99 / 100 by norm_num] using ht_ub
    calc (t : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := h99
      _ = (n : ℝ) ^ (99 / 100 : ℝ) * (2 : ℝ) / 2 := by ring
      _ ≤ (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) / 2 := by gcongr
      _ = (n : ℝ) / 2 := by rw [← hsplit]
  have ht_le_n : t ≤ n := by
    have : (t : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  rcases eq_or_ne t 0 with rfl | ht0
  · refine ⟨(permTIntersectingConjecture_zero n).card_le hℱint, fun hnot ↦ ?_⟩
    exfalso
    apply hnot
    refine ⟨0, 1, 1, Nat.zero_le _, ?_⟩
    intro π _
    rw [mem_translateFamily_iff, mem_akPermFamily_iff]
    simp
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hmax_ge : (((n - t).factorial : ℕ) : ℝ) ≤ (maxAkCard n t : ℝ) := by
    exact_mod_cast factorial_sub_le_maxAkCard ht_le_n
  have hfac_pos : (0 : ℝ) < (((n - t).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ho_nonneg : 0 ≤ o n := by dsimp [o]; positivity
  have hε₁_le_quarter : (n : ℝ) ^ (-(2 / 1000 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h002_4
  have h3div_le : 3 / (n : ℝ) ≤ 3 / 100 := by
    have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn100R
  have hexp_bound : (1 - Real.exp (-1) + o n) ≥ 1 / 2 := by
    have hexp_le : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      exact one_div_lt_one_div_of_lt (by norm_num) h2e
    linarith
  have h_part_b :
      (¬ ∃ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), k ≤ (n - t) / 2 ∧
        ℱ ⊆ translateFamily σ τ (akPermFamily n t k)) →
      (ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * (maxAkCard n t : ℝ) := by
    intro hnot
    rcases hcore t ht1 ht_ub ℱ hℱint with hsmall | ⟨σ, τ, hsdiff⟩
    · have h1 : (#ℱ : ℝ) ≤ (1 / 2 : ℝ) * (((n - t).factorial : ℕ) : ℝ) := by
        have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        have h1div : 1 / (n : ℝ) ≤ 1 / 100 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn100R
        have hcoef : (n : ℝ) ^ (-(2 / 1000 : ℝ)) + 1 / (n : ℝ) ≤ 1 / 2 := by linarith
        exact hsmall.trans (mul_le_mul_of_nonneg_right hcoef hfac_pos.le)
      have h2 : (1 / 2 : ℝ) * (((n - t).factorial : ℕ) : ℝ) ≤
          (1 - Real.exp (-1) + o n) * (maxAkCard n t : ℝ) :=
        mul_le_mul hexp_bound hmax_ge hfac_pos.le (by linarith)
      exact h1.trans h2
    · have hnot0 : ¬ ℱ ⊆ translateFamily σ τ (akPermFamily n t 0) := fun hsub ↦
        hnot ⟨0, σ, τ, Nat.zero_le _, hsub⟩
      have hinter := card_inter_translateFamily_zero_le_of_not_subset ht_le_n hℱint hnot0
      have hder_bound : ((n - t).factorial : ℝ) - (numDerangements (n - t) : ℝ) <
          (1 - Real.exp (-1)) * (((n - t).factorial : ℕ) : ℝ) +
            1 / (((n - t + 1 : ℕ) : ℝ)) := by
        have hdiff := Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ (n - t)
        have hlow := (abs_lt.mp hdiff).2
        have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
        rw [div_eq_mul_inv, ← he_inv] at hlow
        linarith
      have hn_le_fac : (n : ℝ) ≤ (((n - t).factorial : ℕ) : ℝ) * (((n - t + 1 : ℕ) : ℝ)) := by
        have hm5 : 5 ≤ n - t := by
          have hsub : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
            rw [Nat.cast_sub ht_le_n]; linarith
          have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          have : (5 : ℝ) ≤ ((n - t : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        have hn_le_m : n ≤ 2 * (n - t) := by
          have hsub : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
            rw [Nat.cast_sub ht_le_n]; linarith
          exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * ((n - t : ℕ) : ℝ))
        have h2le : 2 * (n - t) ≤ (n - t).factorial * (n - t + 1) := by
          have hfac2 : 2 ≤ (n - t).factorial := by
            have := Nat.factorial_le (by omega : 2 ≤ n - t)
            simpa using this
          nlinarith
        exact_mod_cast hn_le_m.trans h2le
      have h1div_le : 1 / (((n - t + 1 : ℕ) : ℝ)) ≤
          (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hn_pos]
        linarith
      have hcard_split : ℱ.card = (ℱ ∩ translateFamily σ τ (akPermFamily n t 0)).card +
          (ℱ \ translateFamily σ τ (akPermFamily n t 0)).card :=
        (Finset.card_inter_add_card_sdiff ℱ _).symm
      have hinter_real : ((ℱ ∩ translateFamily σ τ (akPermFamily n t 0)).card : ℝ) ≤
          (((n - t).factorial : ℕ) : ℝ) - (numDerangements (n - t) : ℝ) := by
        have hle_der : numDerangements (n - t) ≤ (n - t).factorial := by
          have h1 := Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ (n - t)
          have h1_lt : ((n - t).factorial : ℝ) / Real.exp 1 - (numDerangements (n - t) : ℝ) <
              1 / (((n - t + 1 : ℕ) : ℝ)) := (abs_lt.mp h1).2
          have h1_gt : -(1 / (((n - t + 1 : ℕ) : ℝ))) <
              ((n - t).factorial : ℝ) / Real.exp 1 - (numDerangements (n - t) : ℝ) :=
            (abs_lt.mp h1).1
          have hexp1 : 1 ≤ Real.exp 1 := by
            linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
          have hdiv : ((n - t).factorial : ℝ) / Real.exp 1 ≤ ((n - t).factorial : ℝ) :=
            div_le_self (by positivity) hexp1
          have hsub1_le : 1 / (((n - t + 1 : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (by omega : 1 ≤ n - t + 1)
          have hlt : (numDerangements (n - t) : ℝ) < ((n - t).factorial : ℝ) + 1 := by linarith
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
        have : ((ℱ ∩ translateFamily σ τ (akPermFamily n t 0)).card : ℝ) ≤
            (((n - t).factorial - numDerangements (n - t) : ℕ) : ℝ) := by
          exact_mod_cast hinter
        rwa [Nat.cast_sub hle_der] at this
      have hsum_real : (ℱ.card : ℝ) ≤
          (1 - Real.exp (-1) + 2 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by
        have hcast : (ℱ.card : ℝ) = ((ℱ ∩ translateFamily σ τ (akPermFamily n t 0)).card : ℝ) +
            ((ℱ \ translateFamily σ τ (akPermFamily n t 0)).card : ℝ) := by
          exact_mod_cast hcard_split
        have hsum2 : (ℱ.card : ℝ) ≤
            (1 - Real.exp (-1)) * (((n - t).factorial : ℕ) : ℝ) +
              (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) +
              (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := by linarith
        linarith [show (1 - Real.exp (-1)) * (((n - t).factorial : ℕ) : ℝ) +
              (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) +
              (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) =
            (1 - Real.exp (-1) + 2 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) by ring]
      have ho_cmp : 1 - Real.exp (-1) + 2 / (n : ℝ) ≤ 1 - Real.exp (-1) + o n := by
        dsimp [o]
        have h23 : (2 : ℝ) / (n : ℝ) ≤ 3 / (n : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hn_pos.le
        have hnonneg : 0 ≤ (n : ℝ) ^ (-(2 / 1000 : ℝ)) := by positivity
        linarith
      have hnonneg : 0 ≤ 1 - Real.exp (-1) + o n := by linarith [hexp_bound]
      calc (ℱ.card : ℝ)
          ≤ (1 - Real.exp (-1) + 2 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) := hsum_real
        _ ≤ (1 - Real.exp (-1) + o n) * (((n - t).factorial : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right ho_cmp hfac_pos.le
        _ ≤ (1 - Real.exp (-1) + o n) * (maxAkCard n t : ℝ) :=
            mul_le_mul_of_nonneg_left hmax_ge hnonneg
  refine ⟨?_, h_part_b⟩
  by_cases hex : ∃ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), k ≤ (n - t) / 2 ∧
      ℱ ⊆ translateFamily σ τ (akPermFamily n t k)
  · obtain ⟨k, σ, τ, hk, hsub⟩ := hex
    calc ℱ.card ≤ (translateFamily σ τ (akPermFamily n t k)).card := Finset.card_le_card hsub
      _ = (akPermFamily n t k).card := card_translateFamily σ τ _
      _ ≤ maxAkCard n t := card_akPermFamily_le_maxAkCard hk
  · have hb := h_part_b hex
    have hcoeff_lt : 1 - Real.exp (-1) + o n ≤ 1 := by
      have hexp_ge : (1 : ℝ) / 3 < Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos 1) Real.exp_one_lt_three
      have ho_le : o n ≤ 1 / 4 + 3 / 100 := by
        dsimp [o]
        linarith [hε₁_le_quarter, h3div_le]
      linarith
    have hmax_nonneg : (0 : ℝ) ≤ (maxAkCard n t : ℝ) := Nat.cast_nonneg _
    have hreal : (ℱ.card : ℝ) ≤ (maxAkCard n t : ℝ) :=
      hb.trans (by nlinarith)
    exact_mod_cast hreal

end SmallTRegime

end Papers.arxiv_2605_26051

end
