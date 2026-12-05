module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Chenavier, Thomas Cluzeau, Adya
   Musson-Leymarie, "Schreyer resolution of modules over formal power series", arXiv:2607.06635,
   https://arxiv.org/abs/2607.06635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06635.MonomialOrders

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# The Diamond Lemma for Modules over Formal Power Series

Normal-form reduction, standard representations, and the diamond lemma equivalence for standard
bases of submodules of free finite-rank modules over `MvPowerSeries σ k`, following Section 3 of
`arXiv:2607.06635`.

## Main declarations

- `Papers.arxiv_2607_06635.exists_normalForm_coeffs`: normal-form existence via transfinite
  leading-monomial cancellation (`WellFounded.fix`).
- `Papers.arxiv_2607_06635.IsStandardRep`, `Papers.arxiv_2607_06635.HasStandardRep`:
  standard representations without leading-monomial cancellation.
- `Papers.arxiv_2607_06635.diamond_lemma_tfae`,
  `Papers.arxiv_2607_06635.isStandardBasis_iff_unique_remainder`,
  `Papers.arxiv_2607_06635.isStandardBasis_iff_forall_hasStandardRep`,
  `Papers.arxiv_2607_06635.unique_remainder_iff_forall_hasStandardRep`:
  equivalence between standard bases, unique normal remainders, and standard representations.

## Source correspondence

Corresponds to `source.tex`, Section 3 (`\label{sec:diamond_lemma}`,
lines 345–545):

- Proposition `\label{prop:nf}` (lines 371–380): `exists_normalForm_coeffs`.
- Definition of standard representation (lines 486–495): `IsStandardRep`, `HasStandardRep`.
- Theorem `\label{thm:diamond_lemma}` (lines 497–512): `diamond_lemma_tfae` and pairwise
  equivalences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06635

open MvPowerSeries Finsupp Submodule

section NormalFormHelpers

private noncomputable def seriesOfCoeff {σ k : Type*} (g : (σ →₀ ℕ) → k) :
    MvPowerSeries σ k :=
  g

private lemma coeff_seriesOfCoeff {σ k : Type*} [Semiring k] (g : (σ →₀ ℕ) → k)
    (μ : σ →₀ ℕ) : MvPowerSeries.coeff μ (seriesOfCoeff g) = g μ :=
  MvPowerSeries.coeff_apply g μ

private lemma exists_min_of_finset_nf {α : Type*} {r : α → α → Prop}
    [IsStrictTotalOrder α r] :
    ∀ F : Finset α, F.Nonempty → ∃ m ∈ F, ∀ x ∈ F, ¬ r x m := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    rintro ⟨x, hx⟩
    exact absurd hx (Finset.notMem_empty x)
  | insert a s _ ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · exact irrefl_of r _
      · exact absurd hxs (Finset.notMem_empty x)
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases ham : r a m
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact irrefl_of r _
        · intro hxa; exact hmin x hxs (trans_of r hxa ham)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact ham
        · exact hmin x hxs

private lemma exists_index_of_mem_monoidOrbit {σ ι κ k : Type*} [Semiring k] [Finite σ]
    [Finite ι] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    {s : κ → ι → MvPowerSeries σ k} {p : (σ →₀ ℕ) × ι}
    (hp : p ∈ monoidOrbit (leadingMonomialSet lt (Set.range s))) :
    ∃ j : κ, ∃ hsj : s j ≠ 0,
      p.2 = (modLM lt hsj).2 ∧ (modLM lt hsj).1 ≤ p.1 := by
  rw [mem_monoidOrbit_iff] at hp
  obtain ⟨m, hm, δ, rfl⟩ := hp
  rw [mem_leadingMonomialSet_iff] at hm
  obtain ⟨g, ⟨j, rfl⟩, hgj, hlm⟩ := hm
  refine ⟨j, hgj, ?_, ?_⟩
  · simp [hlm]
  · rw [← hlm]
    exact le_add_self

private noncomputable def pickOrbitIdx {σ ι κ k : Type*} [Semiring k] [Finite σ]
    [Finite ι] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) : Option κ := by
  classical
  exact if hp : p ∈ monoidOrbit (leadingMonomialSet lt (Set.range s)) then
    some (Classical.choose (exists_index_of_mem_monoidOrbit lt hp))
  else
    none

private lemma pickOrbitIdx_eq_none_iff {σ ι κ k : Type*} [Semiring k] [Finite σ]
    [Finite ι] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) :
    pickOrbitIdx lt s p = none ↔
      p ∉ monoidOrbit (leadingMonomialSet lt (Set.range s)) := by
  classical
  rw [pickOrbitIdx]
  split_ifs with hp
  · simp [hp]
  · simp [hp]

private lemma pickOrbitIdx_eq_some {σ ι κ k : Type*} [Semiring k] [Finite σ]
    [Finite ι] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    {s : κ → ι → MvPowerSeries σ k} {p : (σ →₀ ℕ) × ι} {j : κ}
    (h : pickOrbitIdx lt s p = some j) :
    ∃ hsj : s j ≠ 0, p.2 = (modLM lt hsj).2 ∧ (modLM lt hsj).1 ≤ p.1 := by
  classical
  rw [pickOrbitIdx] at h
  split_ifs at h with hp
  injection h with hj
  subst hj
  exact Classical.choose_spec (exists_index_of_mem_monoidOrbit lt hp)

private noncomputable def nfTruncDep {σ ι κ k : Type*} [Semiring k] [Finite σ] [Finite ι]
    {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι)
    (prev : ∀ q, lt q p → κ → k) (j : κ) : MvPowerSeries σ k :=
  seriesOfCoeff fun α ↦ by
    classical
    exact if hsj : s j ≠ 0 then
      if hq : lt (α + (modLM lt hsj).1, (modLM lt hsj).2) p then
        prev (α + (modLM lt hsj).1, (modLM lt hsj).2) hq j
      else 0
    else 0

private noncomputable def nfTruncTotal {σ ι κ k : Type*} [Semiring k] [Finite σ]
    [Finite ι] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (w : ((σ →₀ ℕ) × ι) → κ → k)
    (p : (σ →₀ ℕ) × ι) (j : κ) : MvPowerSeries σ k :=
  nfTruncDep lt s p (fun q _ ↦ w q) j

private noncomputable def nfStep {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
    [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k)
    (p : (σ →₀ ℕ) × ι) (prev : ∀ q, lt q p → κ → k) : κ → k :=
  let rem : ι → MvPowerSeries σ k := f - ∑ j : κ, nfTruncDep lt s p prev j • s j
  match hpick : pickOrbitIdx lt s p with
  | Option.none => fun _ ↦ 0
  | Option.some j₀ =>
    have hsj₀ : s j₀ ≠ 0 := (pickOrbitIdx_eq_some lt hpick).1
    fun j ↦ @ite _ (j = j₀) (Classical.dec _) (modCoeff rem p / modLC lt hsj₀) 0

private noncomputable def nfWeight {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
    [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k) :
    ((σ →₀ ℕ) × ι) → κ → k :=
  (IsCompatibleModuleOrder.wellFounded lt₀ lt).fix (nfStep lt s f)

private lemma nfWeight_eq {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι] [Fintype κ]
    {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k)
    (p : (σ →₀ ℕ) × ι) :
    nfWeight lt s f p =
      match hpick : pickOrbitIdx lt s p with
      | Option.none => fun _ ↦ 0
      | Option.some j₀ =>
        have hsj₀ : s j₀ ≠ 0 := (pickOrbitIdx_eq_some lt hpick).1
        let rem := f - ∑ j : κ, nfTruncTotal lt s (nfWeight lt s f) p j • s j
        fun j ↦ @ite _ (j = j₀) (Classical.dec _) (modCoeff rem p / modLC lt hsj₀) 0 := by
  rw [nfWeight, WellFounded.fix_eq]
  rfl

private noncomputable def nfCoeffSeries {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
    [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k) (j : κ) :
    MvPowerSeries σ k :=
  seriesOfCoeff fun α ↦ by
    classical
    exact if hsj : s j ≠ 0 then
      nfWeight lt s f (α + (modLM lt hsj).1, (modLM lt hsj).2) j
    else 0

private lemma nfCoeffSeries_eq_zero_of_eq_zero {σ ι κ k : Type*} [Field k] [Finite σ]
    [Finite ι] [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    [IsGlobalMonomialOrder lt₀] (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop)
    [IsCompatibleModuleOrder lt₀ lt] {s : κ → ι → MvPowerSeries σ k}
    {f : ι → MvPowerSeries σ k} {j : κ} (hj : s j = 0) :
    nfCoeffSeries lt s f j = 0 := by
  classical
  ext α
  rw [nfCoeffSeries, coeff_seriesOfCoeff, MvPowerSeries.coeff_zero]
  exact dite_eq_right (fun h ↦ absurd hj h)

private lemma nfWeight_ne_zero_imp {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
    [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    {s : κ → ι → MvPowerSeries σ k} {f : ι → MvPowerSeries σ k}
    {p : (σ →₀ ℕ) × ι} {j : κ} (hw : nfWeight lt s f p j ≠ 0) :
    pickOrbitIdx lt s p = some j := by
  classical
  rw [nfWeight_eq] at hw
  split at hw
  · exact absurd rfl hw
  · rename_i j₀ heq
    dsimp only at hw
    split_ifs at hw with hj
    · subst hj; exact heq
    · exact absurd rfl hw

private lemma modCoeff_nfCoeffSeries_eq_trunc_of_weight_zero {σ ι κ k : Type*} [Field k]
    [Finite σ] [Finite ι] [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    [IsGlobalMonomialOrder lt₀] (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop)
    [IsCompatibleModuleOrder lt₀ lt] (s : κ → ι → MvPowerSeries σ k)
    (f : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) (j : κ)
    (hw0 : nfWeight lt s f p j = 0) :
    modCoeff (nfCoeffSeries lt s f j • s j) p =
      modCoeff (nfTruncTotal lt s (nfWeight lt s f) p j • s j) p := by
  classical
  by_cases hsj : s j = 0
  · simp [hsj]
  rw [modCoeff_smul, modCoeff_smul]
  refine Finset.sum_congr rfl fun ⟨α, β⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  set q := (α + (modLM lt hsj).1, (modLM lt hsj).2)
  rcases trichotomous_of lt q p with hlt | heq | hgt
  · congr 1
    rw [nfCoeffSeries, nfTruncTotal, nfTruncDep, coeff_seriesOfCoeff, coeff_seriesOfCoeff]
    rw [dite_eq_left hsj, dite_eq_left hsj, dite_eq_left hlt]
  · have hc₁ : MvPowerSeries.coeff α (nfCoeffSeries lt s f j) = 0 := by
      rw [nfCoeffSeries, coeff_seriesOfCoeff, dite_eq_left hsj]
      change nfWeight lt s f q j = 0
      rw [heq, hw0]
    have hc₂ : MvPowerSeries.coeff α (nfTruncTotal lt s (nfWeight lt s f) p j) = 0 := by
      rw [nfTruncTotal, nfTruncDep, coeff_seriesOfCoeff, dite_eq_left hsj]
      have hnlt : ¬ lt q p := by rw [heq]; exact irrefl_of lt p
      exact dite_eq_right hnlt
    simp [hc₁, hc₂]
  · have hm0 : modCoeff (s j) (β, p.2) = 0 := by
      by_contra hnz
      have hmem : (β, p.2) ∈ modSupport (s j) := (mem_modSupport_iff).2 hnz
      have hle₁ : modLE lt (modLM lt hsj) (β, p.2) := modLM_modLE_of_mem lt hsj hmem
      have hle₂ : modLE lt q (α + β, p.2) := by
        simpa [q, add_comm] using add_modLE_add_right lt hle₁ α
      have hle₃ : modLE lt q p := by simpa [hab] using hle₂
      exact (not_lt_iff_modLE).2 hle₃ hgt
    rw [hm0, mul_zero, mul_zero]

private lemma modCoeff_nfCoeffSeries_sub_trunc_of_div {σ ι κ k : Type*} [Field k] [Finite σ]
    [Finite ι] [Fintype κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    [IsGlobalMonomialOrder lt₀] (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop)
    [IsCompatibleModuleOrder lt₀ lt] (s : κ → ι → MvPowerSeries σ k)
    (f : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) (j : κ) (hsj : s j ≠ 0)
    (hcoord : p.2 = (modLM lt hsj).2) (hle : (modLM lt hsj).1 ≤ p.1) :
    modCoeff (nfCoeffSeries lt s f j • s j) p =
      modCoeff (nfTruncTotal lt s (nfWeight lt s f) p j • s j) p +
        nfWeight lt s f p j * modLC lt hsj := by
  classical
  rw [modCoeff_smul, modCoeff_smul]
  have hterm : ∀ ab ∈ Finset.antidiagonal p.1,
      let q := (ab.1 + (modLM lt hsj).1, (modLM lt hsj).2)
      MvPowerSeries.coeff ab.1 (nfCoeffSeries lt s f j) * modCoeff (s j) (ab.2, p.2) =
        MvPowerSeries.coeff ab.1 (nfTruncTotal lt s (nfWeight lt s f) p j) *
            modCoeff (s j) (ab.2, p.2) +
          if q = p then nfWeight lt s f p j * modLC lt hsj else 0 := by
    intro ⟨α, β⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    dsimp only
    set q := (α + (modLM lt hsj).1, (modLM lt hsj).2)
    rcases trichotomous_of lt q p with hlt | heq | hgt
    · have hne : q ≠ p := fun h ↦ irrefl_of lt p (h ▸ hlt)
      rw [ite_eq_right hne, add_zero]
      congr 1
      rw [nfCoeffSeries, nfTruncTotal, nfTruncDep, coeff_seriesOfCoeff, coeff_seriesOfCoeff]
      rw [dite_eq_left hsj, dite_eq_left hsj, dite_eq_left hlt]
    · have hc₁ : MvPowerSeries.coeff α (nfCoeffSeries lt s f j) = nfWeight lt s f p j := by
        rw [nfCoeffSeries, coeff_seriesOfCoeff, dite_eq_left hsj]
        change nfWeight lt s f q j = nfWeight lt s f p j
        rw [heq]
      have hc₂ : MvPowerSeries.coeff α (nfTruncTotal lt s (nfWeight lt s f) p j) = 0 := by
        rw [nfTruncTotal, nfTruncDep, coeff_seriesOfCoeff, dite_eq_left hsj]
        have hnlt : ¬ lt q p := by rw [heq]; exact irrefl_of lt p
        exact dite_eq_right hnlt
      have hfst : α + (modLM lt hsj).1 = p.1 := congrArg Prod.fst heq
      have hβ : β = (modLM lt hsj).1 := add_left_cancel (hab.trans hfst.symm)
      have hm : modCoeff (s j) (β, p.2) = modLC lt hsj := by
        rw [hβ, hcoord, modLC_def]
      rw [ite_eq_left heq, hc₁, hc₂, zero_mul, zero_add, hm]
    · have hne : q ≠ p := fun h ↦ irrefl_of lt p (h ▸ hgt)
      have hm0 : modCoeff (s j) (β, p.2) = 0 := by
        by_contra hnz
        have hmem : (β, p.2) ∈ modSupport (s j) := (mem_modSupport_iff).2 hnz
        have hle₁ : modLE lt (modLM lt hsj) (β, p.2) := modLM_modLE_of_mem lt hsj hmem
        have hle₂ : modLE lt q (α + β, p.2) := by
          simpa [q, add_comm] using add_modLE_add_right lt hle₁ α
        have hle₃ : modLE lt q p := by simpa [hab] using hle₂
        exact (not_lt_iff_modLE).2 hle₃ hgt
      rw [ite_eq_right hne, hm0, mul_zero, mul_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : σ →₀ ℕ, α₀ + (modLM lt hsj).1 = p.1 :=
    ⟨p.1 - (modLM lt hsj).1, tsub_add_cancel_of_le hle⟩
  have hmem₀ : (α₀, (modLM lt hsj).1) ∈ Finset.antidiagonal p.1 :=
    Finset.mem_antidiagonal.2 hα₀
  have heq₀ : ((α₀, (modLM lt hsj).1).1 + (modLM lt hsj).1, (modLM lt hsj).2) = p :=
    Prod.ext hα₀ hcoord.symm
  refine (Finset.sum_eq_single (α₀, (modLM lt hsj).1) ?_ ?_).trans (ite_eq_left heq₀)
  · rintro ⟨α, β⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rw [ite_eq_right_iff]
    intro heq
    have hfst : α + (modLM lt hsj).1 = p.1 := congrArg Prod.fst heq
    have hα : α = α₀ := add_right_cancel (hfst.trans hα₀.symm)
    have hβ : β = (modLM lt hsj).1 := add_left_cancel (hab.trans hfst.symm)
    exact absurd (Prod.ext hα hβ) hne
  · intro hnot
    exact absurd hmem₀ hnot

end NormalFormHelpers

section NormalFormTheorem

variable {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι] [Fintype κ]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- **Normal form existence** (`source.tex` lines 371–380): for any finite tuple `s` and any
`f : ι → MvPowerSeries σ k`, there exist coefficients `c : κ → MvPowerSeries σ k` such that
`supp(f - ∑ j, c j • s j)` is disjoint from `⟨lm(S)⟩` and `lm(f) ≼ lm(c j • s j)` whenever
`c j ≠ 0` (in particular, `c j = 0` when `f = 0`). -/
theorem exists_normalForm_coeffs
    (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k) :
    ∃ c : κ → MvPowerSeries σ k,
      Disjoint (modSupport (f - ∑ j : κ, c j • s j))
        (monoidOrbit (leadingMonomialSet lt (Set.range s))) ∧
      ∀ j : κ, c j ≠ 0 →
        ∃ hf : f ≠ 0, ∃ hcs : c j • s j ≠ 0, modLE lt (modLM lt hf) (modLM lt hcs) := by
  classical
  let c : κ → MvPowerSeries σ k := nfCoeffSeries lt s f
  have hdisj :
      Disjoint (modSupport (f - ∑ j : κ, c j • s j))
        (monoidOrbit (leadingMonomialSet lt (Set.range s))) := by
    rw [Set.disjoint_left]
    intro p hsupp horb
    rw [mem_modSupport_iff, modCoeff_sub, modCoeff_sum] at hsupp
    have hpick : ∃ j₀, pickOrbitIdx lt s p = some j₀ := by
      rw [pickOrbitIdx]
      exact ⟨_, dite_eq_left horb⟩
    obtain ⟨j₀, hj₀⟩ := hpick
    obtain ⟨hsj₀, hcoord₀, hle₀⟩ := pickOrbitIdx_eq_some lt hj₀
    have hsum :
        ∑ j : κ, modCoeff (c j • s j) p =
          (∑ j : κ, modCoeff (nfTruncTotal lt s (nfWeight lt s f) p j • s j) p) +
            modCoeff (f - ∑ j : κ, nfTruncTotal lt s (nfWeight lt s f) p j • s j) p := by
      have hterm (j : κ) :
          modCoeff (c j • s j) p =
            modCoeff (nfTruncTotal lt s (nfWeight lt s f) p j • s j) p +
              if j = j₀ then
                modCoeff (f - ∑ j' : κ, nfTruncTotal lt s (nfWeight lt s f) p j' • s j') p
              else 0 := by
        by_cases hj : j = j₀
        · subst hj
          rw [ite_eq_left rfl]
          rw [modCoeff_nfCoeffSeries_sub_trunc_of_div lt s f p j hsj₀ hcoord₀ hle₀]
          congr 1
          have hw :
              nfWeight lt s f p j =
                modCoeff (f - ∑ j' : κ, nfTruncTotal lt s (nfWeight lt s f) p j' • s j') p /
                  modLC lt hsj₀ := by
            conv_lhs => rw [nfWeight_eq]
            split
            · rename_i heq; rw [hj₀] at heq; simp at heq
            · rename_i j₁ heq
              rw [hj₀] at heq
              have heq' : j₁ = j := Option.some.inj heq.symm
              subst heq'
              simp
          rw [hw, div_mul_cancel₀ _ (modLC_ne_zero lt hsj₀)]
        · rw [ite_eq_right hj, add_zero]
          refine modCoeff_nfCoeffSeries_eq_trunc_of_weight_zero lt s f p j ?_
          by_contra hnz
          have heq := nfWeight_ne_zero_imp lt hnz
          rw [hj₀] at heq
          exact hj (Option.some.inj heq).symm
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_add_distrib]
      simp
    rw [hsum, modCoeff_sub, modCoeff_sum] at hsupp
    apply hsupp
    ring
  refine ⟨c, hdisj, fun j hcj ↦ ?_⟩
  by_cases hsj : s j = 0
  · exact absurd (nfCoeffSeries_eq_zero_of_eq_zero lt hsj) hcj
  let active : Finset κ := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hact_ne : active.Nonempty := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩⟩
  have hs_act : ∀ i ∈ active, s i ≠ 0 := by
    intro i hi hsi
    rw [Finset.mem_filter] at hi
    exact hi.2 (nfCoeffSeries_eq_zero_of_eq_zero lt hsi)
  let lmMap : κ → (σ →₀ ℕ) × ι := fun i ↦
    if hci : c i ≠ 0 then
      if hsi : s i ≠ 0 then
        (scalarLM lt₀ hci + (modLM lt hsi).1, (modLM lt hsi).2)
      else (0, (modLM lt hsj).2)
    else (0, (modLM lt hsj).2)
  have hlmMap_eq (i : κ) (hci : c i ≠ 0) (hsi : s i ≠ 0) :
      lmMap i = modLM lt (smul_ne_zero_of_ne_zero hci hsi) := by
    simp [lmMap, hci, hsi, modLM_smul]
  have hlmMap_inj : ∀ i₁ ∈ active, ∀ i₂ ∈ active, lmMap i₁ = lmMap i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter] at hi₁ hi₂
    have hsi₁ : s i₁ ≠ 0 := hs_act i₁ (Finset.mem_filter.2 hi₁)
    have hsi₂ : s i₂ ≠ 0 := hs_act i₂ (Finset.mem_filter.2 hi₂)
    have hcoeff1 : MvPowerSeries.coeff (scalarLM lt₀ hi₁.2) (c i₁) ≠ 0 := by
      rw [← scalarLC_def]; exact scalarLC_ne_zero hi₁.2
    have hcoeff2 : MvPowerSeries.coeff (scalarLM lt₀ hi₂.2) (c i₂) ≠ 0 := by
      rw [← scalarLC_def]; exact scalarLC_ne_zero hi₂.2
    have hw1 : nfWeight lt s f (lmMap i₁) i₁ ≠ 0 := by
      have h1 : lmMap i₁ = (scalarLM lt₀ hi₁.2 + (modLM lt hsi₁).1, (modLM lt hsi₁).2) := by
        simp [lmMap, hi₁.2, hsi₁]
      rw [h1]
      intro h0
      apply hcoeff1
      change MvPowerSeries.coeff (scalarLM lt₀ hi₁.2) (nfCoeffSeries lt s f i₁) = 0
      rw [nfCoeffSeries, coeff_seriesOfCoeff, dite_eq_left hsi₁]
      exact h0
    have hw2 : nfWeight lt s f (lmMap i₂) i₂ ≠ 0 := by
      have h2 : lmMap i₂ = (scalarLM lt₀ hi₂.2 + (modLM lt hsi₂).1, (modLM lt hsi₂).2) := by
        simp [lmMap, hi₂.2, hsi₂]
      rw [h2]
      intro h0
      apply hcoeff2
      change MvPowerSeries.coeff (scalarLM lt₀ hi₂.2) (nfCoeffSeries lt s f i₂) = 0
      rw [nfCoeffSeries, coeff_seriesOfCoeff, dite_eq_left hsi₂]
      exact h0
    have hp1 := nfWeight_ne_zero_imp lt hw1
    have hp2 := nfWeight_ne_zero_imp lt hw2
    rw [heq, hp2] at hp1
    exact Option.some.inj (hp1.symm)
  let M : Finset ((σ →₀ ℕ) × ι) := active.image lmMap
  have hM_ne : M.Nonempty := hact_ne.image lmMap
  obtain ⟨mstar, hmstar_mem, hmstar_min⟩ := exists_min_of_finset_nf (r := lt) M hM_ne
  rw [Finset.mem_image] at hmstar_mem
  obtain ⟨jstar, hjstar_mem, rfl⟩ := hmstar_mem
  have hcjstar : c jstar ≠ 0 := (Finset.mem_filter.1 hjstar_mem).2
  have hsjstar : s jstar ≠ 0 := hs_act jstar hjstar_mem
  have hcsjstar : c jstar • s jstar ≠ 0 := smul_ne_zero_of_ne_zero hcjstar hsjstar
  have hmstar_lm : lmMap jstar = modLM lt hcsjstar := hlmMap_eq jstar hcjstar hsjstar
  have hmstar_orb : lmMap jstar ∈ monoidOrbit (leadingMonomialSet lt (Set.range s)) := by
    rw [hmstar_lm, modLM_smul lt hcjstar hsjstar, mem_monoidOrbit_iff]
    exact ⟨modLM lt hsjstar, (mem_leadingMonomialSet_iff lt).2
      ⟨s jstar, ⟨jstar, rfl⟩, hsjstar, rfl⟩, scalarLM lt₀ hcjstar, rfl⟩
  have hmstar_not_supp : lmMap jstar ∉ modSupport (f - ∑ i : κ, c i • s i) :=
    Set.disjoint_right.1 hdisj hmstar_orb
  have hmstar_sub0 : modCoeff (f - ∑ i : κ, c i • s i) (lmMap jstar) = 0 := by
    by_contra h
    exact hmstar_not_supp ((mem_modSupport_iff).2 h)
  have hsum_mstar :
      ∑ i : κ, modCoeff (c i • s i) (lmMap jstar) = modLC lt hcsjstar := by
    rw [modLC_def, ← hmstar_lm]
    refine Finset.sum_eq_single jstar ?_ ?_
    · intro i _ hne
      by_cases hci : c i = 0
      · simp [hci]
      have hi_act : i ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ i, hci⟩
      have hsi : s i ≠ 0 := hs_act i hi_act
      have hcsi : c i • s i ≠ 0 := smul_ne_zero_of_ne_zero hci hsi
      have hne_lm : lmMap jstar ≠ lmMap i :=
        fun h ↦ hne (hlmMap_inj jstar hjstar_mem i hi_act h).symm
      have hnlt : ¬ lt (lmMap i) (lmMap jstar) :=
        hmstar_min (lmMap i) (Finset.mem_image_of_mem lmMap hi_act)
      have hlt : lt (lmMap jstar) (lmMap i) :=
        ((modLE_iff lt).1 ((not_lt_iff_modLE).1 hnlt)).resolve_left hne_lm
      rw [hlmMap_eq i hci hsi] at hlt
      exact modCoeff_eq_zero_of_lt_modLM lt hcsi hlt
    · intro hnot
      exact absurd (Finset.mem_univ jstar) hnot
  have hf_coeff : modCoeff f (lmMap jstar) = modLC lt hcsjstar := by
    rw [modCoeff_sub, modCoeff_sum, hsum_mstar, sub_eq_zero] at hmstar_sub0
    exact hmstar_sub0
  have hf_ne : f ≠ 0 := by
    refine modSupport_nonempty_iff.1 ⟨lmMap jstar, ?_⟩
    rw [mem_modSupport_iff, hf_coeff]
    exact modLC_ne_zero lt hcsjstar
  have hcsj : c j • s j ≠ 0 := smul_ne_zero_of_ne_zero hcj hsj
  refine ⟨hf_ne, hcsj, ?_⟩
  have hle₁ : modLE lt (modLM lt hf_ne) (lmMap jstar) := by
    refine modLM_modLE_of_mem lt hf_ne ?_
    rw [mem_modSupport_iff, hf_coeff]
    exact modLC_ne_zero lt hcsjstar
  have hle₂ : modLE lt (lmMap jstar) (lmMap j) :=
    (not_lt_iff_modLE).1 (hmstar_min (lmMap j)
      (Finset.mem_image_of_mem lmMap (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩)))
  rw [hlmMap_eq j hcj hsj] at hle₂
  exact modLE_trans hle₁ hle₂

end NormalFormTheorem

section StandardRep

variable {σ ι κ k : Type*} [Semiring k] [Finite σ] [Finite ι] [Fintype κ]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- A tuple `c : κ → MvPowerSeries σ k` is a **standard representation** of a nonzero element
`f : ι → MvPowerSeries σ k` with respect to `s` and `lt` (`source.tex` lines 486–495) if
`f = ∑ j, c j • s j` and `lm_lt(f) ≼_lt lm_lt(c j • s j)` whenever `c j ≠ 0`. -/
def IsStandardRep (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k) (hf : f ≠ 0)
    (c : κ → MvPowerSeries σ k) : Prop :=
  f = ∑ j : κ, c j • s j ∧
    ∀ j : κ, c j ≠ 0 → ∃ hcs : c j • s j ≠ 0, modLE lt (modLM lt hf) (modLM lt hcs)

/-- Unfolding characterization of `IsStandardRep`. -/
lemma isStandardRep_iff (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k)
    (hf : f ≠ 0) (c : κ → MvPowerSeries σ k) :
    IsStandardRep lt s f hf c ↔
      f = ∑ j : κ, c j • s j ∧
        ∀ j : κ, c j ≠ 0 → ∃ hcs : c j • s j ≠ 0, modLE lt (modLM lt hf) (modLM lt hcs) :=
  Iff.rfl

/-- A nonzero `f : ι → MvPowerSeries σ k` admits a standard representation wrt `s` and `lt`
(`source.tex` lines 486–495). -/
def HasStandardRep (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k) (hf : f ≠ 0) :
    Prop :=
  ∃ c : κ → MvPowerSeries σ k, IsStandardRep lt s f hf c

/-- Unfolding characterization of `HasStandardRep`. -/
lemma hasStandardRep_iff (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k)
    (hf : f ≠ 0) :
    HasStandardRep lt s f hf ↔ ∃ c : κ → MvPowerSeries σ k, IsStandardRep lt s f hf c :=
  Iff.rfl

/-- In any standard representation `c` of `f ≠ 0`, some nonzero term `c j • s j` attains the
leading monomial `modLM lt hf`. -/
lemma IsStandardRep.exists_eq_modLM {s : κ → ι → MvPowerSeries σ k}
    {f : ι → MvPowerSeries σ k} {hf : f ≠ 0} {c : κ → MvPowerSeries σ k}
    (hc : IsStandardRep lt s f hf c) :
    ∃ j : κ, ∃ hcs : c j • s j ≠ 0, modLM lt hcs = modLM lt hf := by
  have hmem : modLM lt hf ∈ modSupport (∑ j : κ, c j • s j) := by
    rw [← hc.1]
    exact modLM_mem_modSupport lt hf
  rw [mem_modSupport_iff, modCoeff_sum] at hmem
  have hex : ∃ j : κ, modCoeff (c j • s j) (modLM lt hf) ≠ 0 := by
    by_contra h
    apply hmem
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have hcj : c j ≠ 0 := by
    intro h0
    simp [h0] at hj
  have hcs : c j • s j ≠ 0 := modSupport_nonempty_iff.1 ⟨_, (mem_modSupport_iff).2 hj⟩
  obtain ⟨hcs', hle₁⟩ := hc.2 j hcj
  have hle₂ : modLE lt (modLM lt hcs) (modLM lt hf) :=
    modLM_modLE_of_mem lt hcs ((mem_modSupport_iff).2 hj)
  exact ⟨j, hcs, modLE_antisymm hle₂ hle₁⟩

/-- Equivalence between `IsStandardRep` and the explicit minimum formulation
`lm(f) = min { lm(c j • s j) | c j ≠ 0 }` (`source.tex` lines 491–492). -/
lemma isStandardRep_iff_min (s : κ → ι → MvPowerSeries σ k) (f : ι → MvPowerSeries σ k)
    (hf : f ≠ 0) (c : κ → MvPowerSeries σ k) :
    IsStandardRep lt s f hf c ↔
      f = ∑ j : κ, c j • s j ∧
        (∀ j : κ, c j ≠ 0 → c j • s j ≠ 0) ∧
        (∃ j : κ, ∃ hcs : c j • s j ≠ 0, modLM lt hcs = modLM lt hf) ∧
        (∀ j : κ, ∀ hcs : c j • s j ≠ 0, modLE lt (modLM lt hf) (modLM lt hcs)) := by
  constructor
  · intro hc
    refine ⟨hc.1, fun j hcj ↦ (hc.2 j hcj).1, hc.exists_eq_modLM lt, fun j hcs ↦ ?_⟩
    have hcj : c j ≠ 0 := fun h0 ↦ hcs (by simp [h0])
    exact (hc.2 j hcj).2
  · rintro ⟨heq, _, _, hmin⟩
    refine ⟨heq, fun j hcj ↦ ?_⟩
    have hcs := ‹∀ j : κ, c j ≠ 0 → c j • s j ≠ 0› j hcj
    exact ⟨hcs, hmin j hcs⟩

end StandardRep

section DiamondLemma

variable {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- If `S` is a standard basis of `L`, then any element `r ∈ L` whose support is disjoint from
`⟨lm(S)⟩` must be zero. -/
lemma eq_zero_of_mem_of_disjoint_modSupport
    {L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)}
    {S : Set (ι → MvPowerSeries σ k)} (hSB : IsStandardBasis lt L S)
    {r : ι → MvPowerSeries σ k} (hrL : r ∈ L)
    (hdisj : Disjoint (modSupport r) (monoidOrbit (leadingMonomialSet lt S))) :
    r = 0 := by
  by_contra hr0
  have hmem_orb : modLM lt hr0 ∈ monoidOrbit (leadingMonomialSet lt S) :=
    ((isStandardBasis_iff_subset_and_forall lt).1 hSB).2 r hrL hr0
  exact Set.disjoint_left.1 hdisj (modLM_mem_modSupport lt hr0) hmem_orb

/-- **The diamond lemma for modules over formal power series** (`source.tex` lines 497–512):
for a submodule `L ≤ ι → MvPowerSeries σ k` and `s : κ → ι → MvPowerSeries σ k` with
`∀ j, s j ∈ L`, the following are equivalent:
1. `Set.range s` is a standard basis of `L` with respect to `lt`;
2. `Set.range s` generates `L` and every `f` has a unique remainder `r` modulo `L` whose support
   is disjoint from `⟨lm(Set.range s)⟩`;
3. every nonzero `f ∈ L` has a standard representation with respect to `s` and `lt`. -/
theorem diamond_lemma_tfae [Fintype κ]
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k))
    (s : κ → ι → MvPowerSeries σ k) (hsL : ∀ j : κ, s j ∈ L) :
    List.TFAE
      [ IsStandardBasis lt L (Set.range s),
        Submodule.span (MvPowerSeries σ k) (Set.range s) = L ∧
          ∀ f : ι → MvPowerSeries σ k,
            ∃! r : ι → MvPowerSeries σ k,
              f - r ∈ L ∧
                Disjoint (modSupport r) (monoidOrbit (leadingMonomialSet lt (Set.range s))),
        ∀ f ∈ L, ∀ hf : f ≠ 0, HasStandardRep lt s f hf ] := by
  tfae_have 1 → 2 := by
    intro hSB
    have hspan_le : Submodule.span (MvPowerSeries σ k) (Set.range s) ≤ L :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hsL)
    have hspan : Submodule.span (MvPowerSeries σ k) (Set.range s) = L := by
      refine le_antisymm hspan_le fun f hfL ↦ ?_
      obtain ⟨c, hdisj, _⟩ := exists_normalForm_coeffs lt s f
      have hsumL : ∑ j : κ, c j • s j ∈ L :=
        L.sum_mem fun j _ ↦ L.smul_mem (c j) (hsL j)
      have hrL : f - ∑ j : κ, c j • s j ∈ L := L.sub_mem hfL hsumL
      have hr0 : f - ∑ j : κ, c j • s j = 0 :=
        eq_zero_of_mem_of_disjoint_modSupport lt hSB hrL hdisj
      have hfeq : f = ∑ j : κ, c j • s j := sub_eq_zero.1 hr0
      rw [hfeq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
    refine ⟨hspan, fun f ↦ ?_⟩
    obtain ⟨c, hdisj, _⟩ := exists_normalForm_coeffs lt s f
    refine ⟨f - ∑ j : κ, c j • s j, ⟨?_, hdisj⟩, fun r' ⟨hfr', hdisj'⟩ ↦ ?_⟩
    · have hsumL : ∑ j : κ, c j • s j ∈ L :=
        L.sum_mem fun j _ ↦ L.smul_mem (c j) (hsL j)
      simpa using hsumL
    · have hsubL : (f - ∑ j : κ, c j • s j) - r' ∈ L := by
        have hdiff : (f - ∑ j : κ, c j • s j) - r' = (f - r') - ∑ j : κ, c j • s j := by abel
        rw [hdiff]
        exact L.sub_mem hfr' (L.sum_mem fun j _ ↦ L.smul_mem (c j) (hsL j))
      have hdisj_sub :
          Disjoint (modSupport ((f - ∑ j : κ, c j • s j) - r'))
            (monoidOrbit (leadingMonomialSet lt (Set.range s))) :=
        (Set.disjoint_union_left.2 ⟨hdisj, hdisj'⟩).mono_left (modSupport_sub_subset _ _)
      have h0 : (f - ∑ j : κ, c j • s j) - r' = 0 :=
        eq_zero_of_mem_of_disjoint_modSupport lt hSB hsubL hdisj_sub
      exact (sub_eq_zero.1 h0).symm
  tfae_have 2 → 3 := by
    rintro ⟨_, huniq⟩ f hfL hf0
    obtain ⟨c, hdisj, hle⟩ := exists_normalForm_coeffs lt s f
    have hsumL : ∑ j : κ, c j • s j ∈ L :=
      L.sum_mem fun j _ ↦ L.smul_mem (c j) (hsL j)
    have hfr : f - (f - ∑ j : κ, c j • s j) ∈ L := by
      simpa using hsumL
    have h0_mem : f - (0 : ι → MvPowerSeries σ k) ∈ L := by
      simpa using hfL
    have h0_disj :
        Disjoint (modSupport (0 : ι → MvPowerSeries σ k))
          (monoidOrbit (leadingMonomialSet lt (Set.range s))) := by
      simp
    obtain ⟨r₀, _, hr₀_uniq⟩ := huniq f
    have hr1 : f - ∑ j : κ, c j • s j = r₀ := hr₀_uniq _ ⟨hfr, hdisj⟩
    have hr2 : (0 : ι → MvPowerSeries σ k) = r₀ := hr₀_uniq _ ⟨h0_mem, h0_disj⟩
    have hr0 : f - ∑ j : κ, c j • s j = 0 := hr1.trans hr2.symm
    refine ⟨c, sub_eq_zero.1 hr0, fun j hcj ↦ ?_⟩
    obtain ⟨_, hcs, hmod⟩ := hle j hcj
    exact ⟨hcs, hmod⟩
  tfae_have 3 → 1 := by
    intro hall
    refine (isStandardBasis_iff_subset_and_forall lt).2 ⟨Set.range_subset_iff.2 hsL, ?_⟩
    intro f hfL hf0
    obtain ⟨c, hc⟩ := hall f hfL hf0
    obtain ⟨j, hcs, hlm⟩ := hc.exists_eq_modLM lt
    have hcj : c j ≠ 0 := fun h0 ↦ hcs (by simp [h0])
    have hsj : s j ≠ 0 := fun h0 ↦ hcs (by simp [h0])
    have hlm_smul : modLM lt hf0 = (scalarLM lt₀ hcj + (modLM lt hsj).1, (modLM lt hsj).2) := by
      rw [← hlm, modLM_congr lt rfl hcs (smul_ne_zero_of_ne_zero hcj hsj),
        modLM_smul lt hcj hsj]
    rw [hlm_smul, mem_monoidOrbit_iff]
    exact ⟨modLM lt hsj, (mem_leadingMonomialSet_iff lt).2 ⟨s j, ⟨j, rfl⟩, hsj, rfl⟩,
      scalarLM lt₀ hcj, rfl⟩
  tfae_finish

/-- Equivalence between (1) and (2) of the diamond lemma (`source.tex` lines 501–508). -/
theorem isStandardBasis_iff_unique_remainder [Finite κ]
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k))
    (s : κ → ι → MvPowerSeries σ k) (hsL : ∀ j : κ, s j ∈ L) :
    IsStandardBasis lt L (Set.range s) ↔
      Submodule.span (MvPowerSeries σ k) (Set.range s) = L ∧
        ∀ f : ι → MvPowerSeries σ k,
          ∃! r : ι → MvPowerSeries σ k,
            f - r ∈ L ∧
              Disjoint (modSupport r) (monoidOrbit (leadingMonomialSet lt (Set.range s))) :=
  (@diamond_lemma_tfae σ ι κ k _ _ _ lt₀ _ lt _ (Fintype.ofFinite κ) L s hsL).out 1 2

/-- Equivalence between (1) and (3) of the diamond lemma (`source.tex` lines 501–511). -/
theorem isStandardBasis_iff_forall_hasStandardRep [Fintype κ]
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k))
    (s : κ → ι → MvPowerSeries σ k) (hsL : ∀ j : κ, s j ∈ L) :
    IsStandardBasis lt L (Set.range s) ↔
      ∀ f ∈ L, ∀ hf : f ≠ 0, HasStandardRep lt s f hf :=
  (diamond_lemma_tfae lt L s hsL).out 1 3

/-- Equivalence between (2) and (3) of the diamond lemma (`source.tex` lines 504–511). -/
theorem unique_remainder_iff_forall_hasStandardRep [Fintype κ]
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k))
    (s : κ → ι → MvPowerSeries σ k) (hsL : ∀ j : κ, s j ∈ L) :
    (Submodule.span (MvPowerSeries σ k) (Set.range s) = L ∧
        ∀ f : ι → MvPowerSeries σ k,
          ∃! r : ι → MvPowerSeries σ k,
            f - r ∈ L ∧
              Disjoint (modSupport r) (monoidOrbit (leadingMonomialSet lt (Set.range s)))) ↔
      (∀ f ∈ L, ∀ hf : f ≠ 0, HasStandardRep lt s f hf) :=
  (diamond_lemma_tfae lt L s hsL).out 2 3

/-- Any nonzero element in the span of a standard basis `Set.range s` admits a standard
representation. -/
lemma hasStandardRep_of_isStandardBasis [Fintype κ]
    {L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)}
    {s : κ → ι → MvPowerSeries σ k} (hSB : IsStandardBasis lt L (Set.range s))
    {f : ι → MvPowerSeries σ k} (hfL : f ∈ L) (hf : f ≠ 0) :
    HasStandardRep lt s f hf :=
  (isStandardBasis_iff_forall_hasStandardRep lt L s
    (fun j ↦ ((isStandardBasis_iff lt _ _).1 hSB).1 ⟨j, rfl⟩)).1 hSB f hfL hf

end DiamondLemma

end Papers.arxiv_2607_06635
