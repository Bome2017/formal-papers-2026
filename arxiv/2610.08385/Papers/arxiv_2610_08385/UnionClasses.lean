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

public import Papers.arxiv_2610_08385.SharpBound
public import Papers.arxiv_2610_08385.LongCyclePeeling

import Mathlib.Data.Finset.NoncommProd
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Unions of Conjugacy Classes (Corollary 1)

Formalization of Section 2 (`\label{sec:conjugacy-classes-unions}`, `\label{cor:classes-unions}`)
from Andrei Smolensky, *Cayley graph diameters for fixed cycle types are eventually
quasipolynomial* (`arXiv:2610.08385`), extending the uniform affine PORC theorem to finite
fixed unions of conjugacy classes of nontrivial cycle types.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».unionCycleLengths`, `Papers.«arxiv-2610.08385».unionSupportSize`,
  `Papers.«arxiv-2610.08385».unionDefect`, `Papers.«arxiv-2610.08385».commonSlopeUnion`.
- `Papers.«arxiv-2610.08385».shortCycleParityUnion`,
  `Papers.«arxiv-2610.08385».union_uniform_lower_certificate`,
  `Papers.«arxiv-2610.08385».union_uniform_upper_recurrence`.
- `Papers.«arxiv-2610.08385».union_diameters_eventuallyAffinePorcWithSlope`,
  `Papers.«arxiv-2610.08385».union_diameters_eventuallyAffinePorc`,
  `Papers.«arxiv-2610.08385».indexed_union_diameters_eventuallyAffinePorc`,
  `Papers.«arxiv-2610.08385».eventuallyIsQuasiPolynomial_union_cayleyDiam`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Section 2 (`\label{sec:conjugacy-classes-unions}`, lines 441–470).
  - Common union slope (`\label{eq:common-slope-union}`, lines 460–464).
  - Corollary 1 (`\label{cor:classes-unions}`, lines 444–447).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. Union Parameters and Common Slope `α_*` -/

section UnionParameters

/-- The finite set `J` of all constituent cycle lengths occurring in a finite family `Λ` of
cycle types. -/
def unionCycleLengths (Λ : Finset (Multiset ℕ)) : Finset ℕ := Λ.biUnion cycleLengths

/-- Unfolding lemma for `unionCycleLengths`. -/
theorem unionCycleLengths_def (Λ : Finset (Multiset ℕ)) :
    unionCycleLengths Λ = Λ.biUnion cycleLengths := by rfl

/-- Membership characterization for `unionCycleLengths`. -/
@[simp, grind =]
theorem mem_unionCycleLengths_iff {Λ : Finset (Multiset ℕ)} {ℓ : ℕ} :
    ℓ ∈ unionCycleLengths Λ ↔ ∃ lam ∈ Λ, ℓ ∈ lam := by simp [unionCycleLengths_def]

/-- Every part of a member `lam ∈ Λ` lies in `unionCycleLengths Λ`. -/
theorem mem_unionCycleLengths_of_mem {Λ : Finset (Multiset ℕ)} {lam : Multiset ℕ}
    (hlam : lam ∈ Λ) {ℓ : ℕ} (hℓ : ℓ ∈ lam) : ℓ ∈ unionCycleLengths Λ :=
  mem_unionCycleLengths_iff.mpr ⟨lam, hlam, hℓ⟩

/-- Every cycle length in `unionCycleLengths Λ` is at least `2` when every `lam ∈ Λ` is a
nontrivial cycle type. -/
theorem unionCycleLengths_ge_two {Λ : Finset (Multiset ℕ)}
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    ∀ ℓ ∈ unionCycleLengths Λ, 2 ≤ ℓ := fun _ hℓ ↦ by
  obtain ⟨lam, hlam, hℓ_mem⟩ := mem_unionCycleLengths_iff.mp hℓ
  exact ((isNontrivialCycleType_iff lam).mp (hΛ lam hlam)).2 _ hℓ_mem

/-- The maximum support size `b_* = max_{λ ∈ Λ} b(λ)` of a finite family `Λ`. -/
def unionSupportSize (Λ : Finset (Multiset ℕ)) : ℕ := Λ.sup supportSize

/-- Unfolding lemma for `unionSupportSize`. -/
theorem unionSupportSize_def (Λ : Finset (Multiset ℕ)) :
    unionSupportSize Λ = Λ.sup supportSize := by rfl

/-- The support size of each `lam ∈ Λ` is bounded above by `unionSupportSize Λ`. -/
theorem supportSize_le_unionSupportSize {Λ : Finset (Multiset ℕ)} {lam : Multiset ℕ}
    (hlam : lam ∈ Λ) : supportSize lam ≤ unionSupportSize Λ := by
  rw [unionSupportSize_def]; exact Finset.le_sup (f := supportSize) hlam

/-- For a nonempty family `Λ` of nontrivial cycle types, `unionSupportSize Λ ≥ 2`. -/
theorem unionSupportSize_ge_two {Λ : Finset (Multiset ℕ)} (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) : 2 ≤ unionSupportSize Λ := by
  obtain ⟨lam, hlam⟩ := hΛne
  exact (supportSize_ge_two_of_nontrivial (hΛ lam hlam)).trans
    (supportSize_le_unionSupportSize hlam)

/-- The maximum transposition defect `d_* = max_{λ ∈ Λ} d(λ)` of a finite family `Λ`. -/
def unionDefect (Λ : Finset (Multiset ℕ)) : ℕ := Λ.sup cycleTypeDefect

/-- Unfolding lemma for `unionDefect`. -/
theorem unionDefect_def (Λ : Finset (Multiset ℕ)) :
    unionDefect Λ = Λ.sup cycleTypeDefect := by rfl

/-- The transposition defect of each `lam ∈ Λ` is bounded above by `unionDefect Λ`. -/
theorem cycleTypeDefect_le_unionDefect {Λ : Finset (Multiset ℕ)} {lam : Multiset ℕ}
    (hlam : lam ∈ Λ) : cycleTypeDefect lam ≤ unionDefect Λ := by
  rw [unionDefect_def]; exact Finset.le_sup (f := cycleTypeDefect) hlam

/-- For a nonempty family `Λ` of nontrivial cycle types, `unionDefect Λ` is positive. -/
theorem unionDefect_pos {Λ : Finset (Multiset ℕ)} (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) : 0 < unionDefect Λ := by
  obtain ⟨lam, hlam⟩ := hΛne
  exact lt_of_lt_of_le (cycleTypeDefect_pos_of_nontrivial (hΛ lam hlam))
    (cycleTypeDefect_le_unionDefect hlam)

/-- A nonempty finite family `Λ` contains a cycle type attaining `unionDefect Λ`. -/
theorem exists_mem_cycleTypeDefect_eq_unionDefect {Λ : Finset (Multiset ℕ)}
    (hΛne : Λ.Nonempty) : ∃ lam ∈ Λ, cycleTypeDefect lam = unionDefect Λ := by
  obtain ⟨lam, hlam, heq⟩ := Finset.exists_mem_eq_sup Λ hΛne cycleTypeDefect
  exact ⟨lam, hlam, by rw [unionDefect_def, heq]⟩

/-- The common rational slope
`α_* = max (1 / d_*, max_{2 ≤ r < b_*} 1 / (r * Γ_r^∪))` (`\label{eq:common-slope-union}`). -/
noncomputable def commonSlopeUnion (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) : ℚ :=
  Finset.max'
    (insert (1 / (unionDefect Λ : ℚ))
      ((Finset.Ico 2 (unionSupportSize Λ)).attach.image fun r ↦
        1 / ((r.1 : ℚ) * gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
          (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
          (unionCycleLengths_ge_two hΛ) (Finset.mem_Ico.mp r.2).1)))
    (Finset.insert_nonempty _ _)

/-- Unfolding lemma for `commonSlopeUnion`. -/
theorem commonSlopeUnion_def (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    commonSlopeUnion Λ hΛne hΛ =
      Finset.max'
        (insert (1 / (unionDefect Λ : ℚ))
          ((Finset.Ico 2 (unionSupportSize Λ)).attach.image fun r ↦
            1 / ((r.1 : ℚ) * gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
              (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
              (unionCycleLengths_ge_two hΛ) (Finset.mem_Ico.mp r.2).1)))
        (Finset.insert_nonempty _ _) := by rfl

/-- `1 / unionDefect Λ ≤ commonSlopeUnion Λ hΛne hΛ`. -/
theorem inv_unionDefect_le_commonSlopeUnion (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    1 / (unionDefect Λ : ℚ) ≤ commonSlopeUnion Λ hΛne hΛ := by
  rw [commonSlopeUnion_def]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- `1 / (r * gammaUnion ...)` is at most `commonSlopeUnion Λ hΛne hΛ` for `2 ≤ r < b_*`. -/
theorem inv_mul_gammaUnion_le_commonSlopeUnion (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) {r : ℕ} (hr : 2 ≤ r)
    (hr_lt : r < unionSupportSize Λ) :
    1 / ((r : ℚ) * gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
      (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
      (unionCycleLengths_ge_two hΛ) hr) ≤ commonSlopeUnion Λ hΛne hΛ := by
  rw [commonSlopeUnion_def]
  refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
  exact ⟨⟨r, Finset.mem_Ico.mpr ⟨hr, hr_lt⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Upper-bound characterization of `commonSlopeUnion`. -/
theorem commonSlopeUnion_le_iff (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) (x : ℚ) :
    commonSlopeUnion Λ hΛne hΛ ≤ x ↔
      1 / (unionDefect Λ : ℚ) ≤ x ∧
        ∀ (r : ℕ) (hr : 2 ≤ r), r < unionSupportSize Λ →
          1 / ((r : ℚ) * gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
            (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
            (unionCycleLengths_ge_two hΛ) hr) ≤ x := by
  rw [commonSlopeUnion_def, Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h _ (Finset.mem_insert_self _ _), fun r hr hr_lt ↦ h _ (Finset.mem_insert_of_mem ?_)⟩
    exact Finset.mem_image.mpr ⟨⟨r, Finset.mem_Ico.mpr ⟨hr, hr_lt⟩⟩, Finset.mem_attach _ _, rfl⟩
  · rintro ⟨hd, hr⟩ y hy
    rcases Finset.mem_insert.mp hy with rfl | hy_img
    · exact hd
    · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hy_img
      exact hr r'.1 (Finset.mem_Ico.mp r'.2).1 (Finset.mem_Ico.mp r'.2).2

/-- The common union slope `commonSlopeUnion Λ hΛne hΛ` is strictly positive. -/
theorem zero_lt_commonSlopeUnion (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    0 < commonSlopeUnion Λ hΛne hΛ := by
  have hd : 0 < unionDefect Λ := unionDefect_pos hΛne hΛ
  exact lt_of_lt_of_le (by positivity) (inv_unionDefect_le_commonSlopeUnion Λ hΛne hΛ)

private lemma eq_inv_unionDefect_or_exists_inv_mul_gammaUnion (Λ : Finset (Multiset ℕ))
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    commonSlopeUnion Λ hΛne hΛ = 1 / (unionDefect Λ : ℚ) ∨
      ∃ (r : ℕ) (hr : 2 ≤ r), r < unionSupportSize Λ ∧
        commonSlopeUnion Λ hΛne hΛ =
          1 / ((r : ℚ) * gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
            (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
            (unionCycleLengths_ge_two hΛ) hr) := by
  let S : Finset ℚ := insert (1 / (unionDefect Λ : ℚ))
    ((Finset.Ico 2 (unionSupportSize Λ)).attach.image fun r ↦
      1 / ((r.1 : ℚ) * gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
        (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
        (unionCycleLengths_ge_two hΛ) (Finset.mem_Ico.mp r.2).1))
  have hmem : S.max' (Finset.insert_nonempty _ _) ∈ S := Finset.max'_mem S _
  rw [show commonSlopeUnion Λ hΛne hΛ = S.max' (Finset.insert_nonempty _ _) by
    rw [commonSlopeUnion_def]]
  rcases Finset.mem_insert.mp hmem with heq | himg
  · exact Or.inl heq
  · obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp himg
    have hr_ico := Finset.mem_Ico.mp r.2
    exact Or.inr ⟨r.1, hr_ico.1, hr_ico.2, hr_eq.symm⟩

end UnionParameters

/-! ### 2. Union Uniform Lower Certificate -/

section LowerCertificate

/-- Short-cycle target multiplicity parity multiplier `p_r`: equals `2` when every `lam ∈ Λ` has
even defect and `r` is even, and `1` otherwise. -/
def shortCycleParityUnion (Λ : Finset (Multiset ℕ)) (r : ℕ) : ℕ :=
  if (∀ lam ∈ Λ, Even (cycleTypeDefect lam)) ∧ Even r then 2 else 1

/-- Unfolding lemma for `shortCycleParityUnion`. -/
theorem shortCycleParityUnion_def (Λ : Finset (Multiset ℕ)) (r : ℕ) :
    shortCycleParityUnion Λ r =
      if (∀ lam ∈ Λ, Even (cycleTypeDefect lam)) ∧ Even r then 2 else 1 := by rfl

/-- `shortCycleParityUnion Λ r` is always positive. -/
theorem shortCycleParityUnion_pos (Λ : Finset (Multiset ℕ)) (r : ℕ) :
    0 < shortCycleParityUnion Λ r := by
  rw [shortCycleParityUnion_def]; split_ifs <;> omega

private lemma even_sub_one_mul_shortCycleParityUnion {Λ : Finset (Multiset ℕ)}
    (hall : ∀ lam ∈ Λ, Even (cycleTypeDefect lam)) (r : ℕ) :
    Even ((r - 1) * shortCycleParityUnion Λ r) := by
  rw [shortCycleParityUnion_def]
  split_ifs with h
  · exact Even.mul_left ⟨1, rfl⟩ (r - 1)
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp fun hr ↦ h ⟨hall, hr⟩
    simp

private lemma union_closure_eq_alternating_or_top {Λ : Finset (Multiset ℕ)} (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) {n : ℕ} (hn : unionSupportSize Λ + 1 ≤ n) :
    (∀ lam ∈ Λ, Even (cycleTypeDefect lam)) ∧
        Subgroup.closure (unionCycleClass Λ n) = alternatingGroup (Fin n) ∨
      Subgroup.closure (unionCycleClass Λ n) = ⊤ := by
  obtain ⟨lam₀, hlam₀⟩ := hΛne
  have hn₀ : supportSize lam₀ + 1 ≤ n :=
    Nat.le_trans (Nat.add_le_add_right (supportSize_le_unionSupportSize hlam₀) 1) hn
  by_cases hall : ∀ lam ∈ Λ, Even (cycleTypeDefect lam)
  · exact Or.inl ⟨hall, closure_unionCycleClass_eq_alternating hΛ hall ⟨lam₀, hlam₀, hn₀⟩⟩
  · push Not at hall
    obtain ⟨lam', hlam', hnot_even⟩ := hall
    exact Or.inr (closure_unionCycleClass_eq_top hΛ ⟨lam₀, hlam₀, hn₀⟩
      ⟨lam', hlam', hnot_even,
        (supportSize_le_unionSupportSize hlam').trans (by omega)⟩)

/-- Uniform affine lower bound `D_n ≥ α_* * n - γ_*` for `n ≥ b_* + 1` on unions of conjugacy
classes. -/
theorem union_uniform_lower_certificate (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    ∃ γ : ℚ, ∀ n : ℕ, unionSupportSize Λ + 1 ≤ n →
      commonSlopeUnion Λ hΛne hΛ * (n : ℚ) - γ ≤ (cayleyDiam (unionCycleClass Λ n) : ℚ) := by
  have hb2 : 2 ≤ unionSupportSize Λ := unionSupportSize_ge_two hΛne hΛ
  have hd_pos : 0 < unionDefect Λ := unionDefect_pos hΛne hΛ
  rcases eq_inv_unionDefect_or_exists_inv_mul_gammaUnion Λ hΛne hΛ with
      hslope | ⟨r, hr, _, hslope⟩
  · refine ⟨2 / (unionDefect Λ : ℚ), fun n hn ↦ ?_⟩
    obtain ⟨g, _, hg_tau⟩ := exists_even_perm_large_transpositionLength (by omega : 3 ≤ n)
    have hg_mem : g ∈ Subgroup.closure (unionCycleClass Λ n) := by
      rcases union_closure_eq_alternating_or_top hΛne hΛ hn with ⟨_, hcl⟩ | hcl
      · rwa [hcl]
      · rw [hcl]; exact Subgroup.mem_top g
    have hw_le := wordLength_le_cayleyDiam (unionCycleClass Λ n) ⟨g, hg_mem⟩
    obtain ⟨l, hl_mem, hl_prod, hl_len⟩ := (wordLength_le_iff_exists_list
      (fun _ hs ↦ inv_mem_unionCycleClass hs) ⟨g, hg_mem⟩ _).mp le_rfl
    have hl_tau : ∀ s ∈ l, permTranspositionLength s ≤ unionDefect Λ := fun s hs ↦ by
      obtain ⟨lam, hlam, hs_ct⟩ := mem_unionCycleClass_iff.mp (hl_mem s hs)
      rw [permTranspositionLength_def, hs_ct, ← cycleTypeDefect_def]
      exact cycleTypeDefect_le_unionDefect hlam
    have hsum_le : (l.map permTranspositionLength).sum ≤ l.length * unionDefect Λ := by
      clear hl_prod hl_len hl_mem hg_tau hg_mem hw_le
      induction l with
      | nil => simp
      | cons s ls ih =>
        have h1 := hl_tau s List.mem_cons_self
        have h2 := ih fun t ht ↦ hl_tau t (List.mem_cons_of_mem _ ht)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    have hnat : n - 2 ≤ cayleyDiam (unionCycleClass Λ n) * unionDefect Λ :=
      (hg_tau.trans_eq (congrArg permTranspositionLength hl_prod.symm)).trans
        ((permTranspositionLength_list_prod_le l).trans
          (hsum_le.trans (Nat.mul_le_mul_right _ (hl_len.trans hw_le))))
    have hq_bound : (n : ℚ) - 2 ≤
        (cayleyDiam (unionCycleClass Λ n) : ℚ) * (unionDefect Λ : ℚ) := by
      have hcast : ((n - 2 : ℕ) : ℚ) ≤
          ((cayleyDiam (unionCycleClass Λ n) * unionDefect Λ : ℕ) : ℚ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_mul] at hcast; simpa using hcast
    have hd_q : (0 : ℚ) < (unionDefect Λ : ℚ) := Nat.cast_pos.mpr hd_pos
    rw [hslope]
    calc 1 / (unionDefect Λ : ℚ) * (n : ℚ) - 2 / (unionDefect Λ : ℚ)
      _ = ((n : ℚ) - 2) / (unionDefect Λ : ℚ) := by ring
      _ ≤ ((cayleyDiam (unionCycleClass Λ n) : ℚ) * (unionDefect Λ : ℚ)) /
            (unionDefect Λ : ℚ) := div_le_div_of_nonneg_right hq_bound hd_q.le
      _ = (cayleyDiam (unionCycleClass Λ n) : ℚ) := by field_simp [hd_q.ne']
  · let Γ := gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
      (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
      (unionCycleLengths_ge_two hΛ) hr
    have hΓ_pos : 0 < Γ := zero_lt_gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
      (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
      (unionCycleLengths_ge_two hΛ) hr
    let p_r := shortCycleParityUnion Λ r
    have hp_pos : 0 < p_r := shortCycleParityUnion_pos Λ r
    have hrp_pos : 0 < r * p_r := Nat.mul_pos (by omega) hp_pos
    have hr_q : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
    refine ⟨(p_r : ℚ) / Γ, fun n hn ↦ ?_⟩
    let s : ℕ := p_r * (n / (r * p_r))
    have hrs_le : r * s ≤ n := by
      dsimp only [s]; rw [← mul_assoc]; exact Nat.mul_div_le n (r * p_r)
    have hns_bound : (n : ℚ) - (r : ℚ) * (p_r : ℚ) ≤ (r : ℚ) * (s : ℚ) := by
      have hrem := Nat.mod_lt n hrp_pos
      have hdiv := Nat.div_add_mod n (r * p_r)
      have hnat : n ≤ r * s + r * p_r := by
        have hrs_eq : r * s = (r * p_r) * (n / (r * p_r)) := by dsimp only [s]; ring
        omega
      have hcast : (n : ℚ) ≤ (r : ℚ) * (s : ℚ) + (r : ℚ) * (p_r : ℚ) := by exact_mod_cast hnat
      linarith
    rw [hslope]
    by_cases hs0 : s = 0
    · have hnonpos : (n : ℚ) - (r : ℚ) * (p_r : ℚ) ≤ 0 := by simpa [hs0] using hns_bound
      calc 1 / ((r : ℚ) * Γ) * (n : ℚ) - (p_r : ℚ) / Γ
        _ = ((n : ℚ) - (r : ℚ) * (p_r : ℚ)) / ((r : ℚ) * Γ) := by
              field_simp [hr_q.ne', hΓ_pos.ne']
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnonpos (by positivity)
        _ ≤ (cayleyDiam (unionCycleClass Λ n) : ℚ) := Nat.cast_nonneg _
    · have hH : Subgroup.closure (unionCycleClass Λ n) = ⊤ ∨
          (Subgroup.closure (unionCycleClass Λ n) = alternatingGroup (Fin n) ∧
            Even ((r - 1) * s)) := by
        rcases union_closure_eq_alternating_or_top hΛne hΛ hn with ⟨hall, hcl⟩ | hcl
        · exact Or.inr ⟨hcl, by
            dsimp only [s]; rw [← mul_assoc]
            exact Even.mul_right (even_sub_one_mul_shortCycleParityUnion hall r) _⟩
        · exact Or.inl hcl
      obtain ⟨π, hπ_mem, hπ_ct⟩ := exists_perm_replicate_mem_subgroup hr hrs_le hH
      have hw_le := wordLength_le_cayleyDiam (unionCycleClass Λ n) ⟨π, hπ_mem⟩
      obtain ⟨gs, hgs_mem, hgs_prod, hgs_len⟩ := (wordLength_le_iff_exists_list
        (fun _ hs ↦ inv_mem_unionCycleClass hs) ⟨π, hπ_mem⟩ _).mp le_rfl
      have hgs_ne : gs ≠ [] := fun hnil ↦ by
        rw [hnil, List.prod_nil] at hgs_prod
        have hct := congrArg (fun x : Equiv.Perm (Fin n) ↦ x.cycleType) hgs_prod
        rw [Equiv.Perm.cycleType_one, hπ_ct] at hct
        have hcard := congrArg Multiset.card hct
        simp only [Multiset.card_zero, Multiset.card_replicate] at hcard; omega
      have hsharp := union_sharp_bound_le Λ (unionCycleLengths Λ) hΛne hΛ
        (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
        (unionCycleLengths_ge_two hΛ) hr gs hgs_ne hgs_mem (by rw [hgs_prod, hπ_ct])
      have hs_le : (s : ℚ) ≤ (cayleyDiam (unionCycleClass Λ n) : ℚ) * Γ :=
        hsharp.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hgs_len.trans hw_le)) hΓ_pos.le)
      calc 1 / ((r : ℚ) * Γ) * (n : ℚ) - (p_r : ℚ) / Γ
        _ = ((n : ℚ) - (r : ℚ) * (p_r : ℚ)) / ((r : ℚ) * Γ) := by
              field_simp [hr_q.ne', hΓ_pos.ne']
        _ ≤ ((r : ℚ) * ((cayleyDiam (unionCycleClass Λ n) : ℚ) * Γ)) / ((r : ℚ) * Γ) :=
              div_le_div_of_nonneg_right
                (hns_bound.trans (mul_le_mul_of_nonneg_left hs_le hr_q.le)) (by positivity)
        _ = (cayleyDiam (unionCycleClass Λ n) : ℚ) := by field_simp [hr_q.ne', hΓ_pos.ne']

end LowerCertificate

/-! ### 3. Union Uniform Upper Recurrence -/

section UpperRecurrence

private lemma count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (m : Multiset α) (f : α → β) (b : β) :
    (m.map f).count b = (m.filter fun a ↦ f a = b).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : f a = b
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma exists_nat_eq_mul_rat_of_nonneg_of_den_dvd {Q : ℕ} {q : ℚ}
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

private lemma factor_cycle_subset_of_mul {Λ : Finset (Multiset ℕ)} {n r K t N_att : ℕ}
    (hNn : N_att ≤ n) {gs₀ : List (Equiv.Perm (Fin N_att))}
    (hgs₀_len : gs₀.length = t) (hgs₀_mem : ∀ g ∈ gs₀, g ∈ unionCycleClass Λ N_att)
    (hgs₀_prod : gs₀.prod.cycleType = Multiset.replicate K r) {g_perm : Equiv.Perm (Fin n)} :
    ∀ (m : ℕ) (B : Finset (Equiv.Perm (Fin n))),
      (∀ c ∈ B, c ∈ g_perm.cycleFactorsFinset ∧ #c.support = r) →
      #B = K * m → ∀ (hcommB : (B : Set (Equiv.Perm (Fin n))).Pairwise Commute),
      ∃ l : List (Equiv.Perm (Fin n)), l.length = m * t ∧
        (∀ s ∈ l, s ∈ unionCycleClass Λ n) ∧ l.prod = B.noncommProd id hcommB := by
  intro m
  induction m with
  | zero =>
    intro B _ hcard hcommB
    rw [Nat.mul_zero, Finset.card_eq_zero] at hcard; subst hcard
    exact ⟨[], by simp, by simp, by rw [List.prod_nil, Finset.noncommProd_empty]⟩
  | succ m ih =>
    intro B hB hcard hcommB
    obtain ⟨B₁, hB₁_sub, hB₁_card⟩ := Finset.exists_subset_card_eq (n := K)
      (by rw [hcard, Nat.mul_succ]; omega)
    let B₂ : Finset (Equiv.Perm (Fin n)) := B \ B₁
    have hB₂_card : #B₂ = K * m := by
      have hadd := Finset.card_sdiff_add_card_eq_card hB₁_sub
      change #B₂ + #B₁ = #B at hadd; rw [hB₁_card, hcard, Nat.mul_succ] at hadd; omega
    have hB₁_disj : (B₁ : Set (Equiv.Perm (Fin n))).Pairwise Disjoint :=
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := g_perm)).mono
        fun c hc ↦ (hB c (hB₁_sub hc)).1
    have hcommB₁ : (B₁ : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hB₁_disj.mono' fun _ _ h ↦ h.commute
    have hcommB₂ : (B₂ : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hcommB.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hB₁_ct : (B₁.noncommProd id hcommB₁).cycleType = Multiset.replicate K r := by
      rw [Equiv.Perm.Disjoint.cycleType_noncommProd (k := id) hB₁_disj]
      have hterm : ∀ c ∈ B₁, (id c).cycleType = ({r} : Multiset ℕ) := fun c hc ↦ by
        obtain ⟨hc_mem, hc_card⟩ := hB c (hB₁_sub hc)
        exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1.cycleType.trans
          (by rw [hc_card])
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hB₁_card, Multiset.nsmul_singleton]
    obtain ⟨l₁, hl₁_len, hl₁_mem, hl₁_prod⟩ :=
      exists_factorization_of_cycleType_replicate hNn hgs₀_prod hB₁_ct
    obtain ⟨l₂, hl₂_len, hl₂_mem, hl₂_prod⟩ :=
      ih B₂ (fun c hc ↦ hB c (Finset.sdiff_subset hc)) hB₂_card hcommB₂
    refine ⟨l₁ ++ l₂, by rw [List.length_append, hl₁_len, hgs₀_len, hl₂_len, Nat.succ_mul,
      add_comm], fun s hs ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hs with hs₁ | hs₂
      · obtain ⟨s₀, hs₀, hs_ct⟩ := hl₁_mem s hs₁
        obtain ⟨lam, hlam, hs₀_ct⟩ := mem_unionCycleClass_iff.mp (hgs₀_mem s₀ hs₀)
        exact mem_unionCycleClass_iff.mpr ⟨lam, hlam, hs_ct.trans hs₀_ct⟩
      · exact hl₂_mem s hs₂
    · have hcomm_u : ((B₁ ∪ B₂ : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).Pairwise
          Commute := by simpa only [B₂, Finset.union_sdiff_of_subset hB₁_sub] using hcommB
      have heq : B.noncommProd id hcommB = (B₁ ∪ B₂).noncommProd id hcomm_u :=
        Finset.noncommProd_congr (Finset.union_sdiff_of_subset hB₁_sub).symm (fun _ _ ↦ rfl) _
      rw [List.prod_append, hl₁_prod, hl₂_prod, heq,
        Finset.noncommProd_union_of_disjoint disjoint_sdiff_self_right id hcomm_u]

/-- Uniform upper recurrence: there exist `P, q, N > 0` with `(q : ℚ) / P = commonSlopeUnion`
such that `cayleyDiam (unionCycleClass Λ n) ≤ cayleyDiam (unionCycleClass Λ (n - P)) + q` for
all `n ≥ max N P`. -/
theorem union_uniform_upper_recurrence (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    ∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ (q : ℚ) / (P : ℚ) = commonSlopeUnion Λ hΛne hΛ ∧
      ∀ n : ℕ, N ≤ n → P ≤ n →
        cayleyDiam (unionCycleClass Λ n) ≤ cayleyDiam (unionCycleClass Λ (n - P)) + q := by
  classical
  let b₀ : ℕ := unionSupportSize Λ
  let d₀ : ℕ := unionDefect Λ
  let α₀ : ℚ := commonSlopeUnion Λ hΛne hΛ
  have hb2 : 2 ≤ b₀ := unionSupportSize_ge_two hΛne hΛ
  have hd_pos : 0 < d₀ := unionDefect_pos hΛne hΛ
  have hα_pos : 0 < α₀ := zero_lt_commonSlopeUnion Λ hΛne hΛ
  have h_att : ∀ r : Finset.Ico 2 b₀,
      ∃ (K_r t_r N_r : ℕ), 0 < K_r ∧ 0 < t_r ∧ 0 < N_r ∧
        ∃ gs : List (Equiv.Perm (Fin N_r)), gs.length = t_r ∧
          (∀ g ∈ gs, g ∈ unionCycleClass Λ N_r) ∧
          gs.prod.cycleType = Multiset.replicate K_r r.1 ∧
          (t_r : ℚ) / (K_r : ℚ) = 1 / gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
            (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
            (unionCycleLengths_ge_two hΛ) (Finset.mem_Ico.mp r.2).1 := fun r ↦
    union_sharp_bound_attained Λ (unionCycleLengths Λ) hΛne hΛ
      (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
      (unionCycleLengths_ge_two hΛ) (Finset.mem_Ico.mp r.2).1
  choose K t N_att hK_pos ht_pos hN_pos gs hgs_len hgs_mem hgs_prod hratio using h_att
  obtain ⟨lam₀, hlam₀_mem, hlam₀_def⟩ := exists_mem_cycleTypeDefect_eq_unionDefect hΛne
  have hlam₀_nt : IsNontrivialCycleType lam₀ := hΛ lam₀ hlam₀_mem
  have hlam₀_supp : supportSize lam₀ ≤ b₀ := supportSize_le_unionSupportSize hlam₀_mem
  let prodRK : ℕ := ∏ r : Finset.Ico 2 b₀, r.1 * K r
  have hprodRK_pos : 0 < prodRK := Finset.prod_pos fun r _ ↦
    Nat.mul_pos (by have := (Finset.mem_Ico.mp r.2).1; omega) (hK_pos r)
  let P : ℕ := d₀ * α₀.den * prodRK
  have hP_pos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos hd_pos (Nat.pos_of_ne_zero α₀.den_nz)) hprodRK_pos
  let T : ℕ := P / d₀
  let q : ℕ := ((α₀ * (P : ℚ)).num).toNat
  have hT_mul : T * d₀ = P := Nat.div_mul_cancel ⟨α₀.den * prodRK, by dsimp only [P]; ring⟩
  have hq_eq : (q : ℚ) = α₀ * (P : ℚ) := by
    obtain ⟨m, hm⟩ := exists_nat_eq_mul_rat_of_nonneg_of_den_dvd (Q := P) hα_pos.le
      ⟨d₀ * prodRK, by dsimp only [P]; ring⟩
    rw [mul_comm] at hm
    have hq_nat : q = m := by dsimp only [q]; rw [← hm, Rat.num_natCast, Int.toNat_natCast]
    rw [hq_nat, hm]
  have hq_pos : 0 < q := Nat.cast_pos.mp (show (0 : ℚ) < (q : ℚ) by rw [hq_eq]; positivity)
  have hslope : (q : ℚ) / (P : ℚ) = α₀ := by
    rw [hq_eq]; field_simp [Nat.cast_ne_zero.mpr hP_pos.ne']
  have hT_le_q : T ≤ q := by
    have hT_q : (T : ℚ) = (P : ℚ) / (d₀ : ℚ) := eq_div_of_mul_eq
      (Nat.cast_ne_zero.mpr hd_pos.ne') (by exact_mod_cast hT_mul)
    exact_mod_cast show (T : ℚ) ≤ (q : ℚ) by
      rw [hT_q, hq_eq, div_eq_mul_inv, mul_comm (P : ℚ)]
      exact mul_le_mul_of_nonneg_right
        (by simpa [one_div] using inv_unionDefect_le_commonSlopeUnion Λ hΛne hΛ)
        (Nat.cast_nonneg P)
  let N_bad : ℕ := (P - 1) + (∑ r ∈ Finset.Ico 2 b₀, (P - r)) + (d₀ + b₀ - 1) * (T - 1)
  let N_max : ℕ := (Finset.Ico 2 b₀).attach.sup N_att
  let N : ℕ := max (b₀ + 1 + P) (max (N_bad + 1) N_max)
  refine ⟨P, q, N, hP_pos, hq_pos, hslope, fun n hnN hPn ↦ ?_⟩
  have hnbP : b₀ + 1 + P ≤ n := le_trans (le_max_left _ _) hnN
  have hn_bad : N_bad + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hn_att : N_max ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
  have hsub : ∀ lam ∈ Λ, supportSize lam + 1 ≤ n - P := fun lam hlam ↦ by
    have : supportSize lam ≤ b₀ := supportSize_le_unionSupportSize hlam; omega
  rw [cayleyDiam_le_iff]
  intro g
  let g_perm : Equiv.Perm (Fin n) := g.1
  have hg_mem : g_perm ∈ Subgroup.closure (unionCycleClass Λ n) := g.2
  by_cases hCase1 : T ≤ totalPeelCount b₀ d₀ g_perm
  · obtain ⟨l, hl_len, hl_mem, hl_fp⟩ := consecutive_long_cycle_peeling hlam₀_nt hlam₀_supp
      g_perm T (by rwa [hlam₀_def])
    have hl_umem : ∀ f ∈ l, f ∈ unionCycleClass Λ n := fun f hf ↦
      mem_unionCycleClass_iff.mpr ⟨lam₀, hlam₀_mem, mem_cycleClass_iff.mp (hl_mem f hf)⟩
    have hl_prod_mem : l.prod ∈ Subgroup.closure (unionCycleClass Λ n) :=
      Subgroup.list_prod_mem _ fun f hf ↦ Subgroup.subset_closure (hl_umem f hf)
    have hrest_mem : g_perm * l.prod⁻¹ ∈ Subgroup.closure (unionCycleClass Λ n) :=
      Subgroup.mul_mem _ hg_mem (Subgroup.inv_mem _ hl_prod_mem)
    have hfix : P ≤ Fintype.card (Function.fixedPoints (g_perm * l.prod⁻¹)) := by
      rw [hlam₀_def, hT_mul] at hl_fp; omega
    have h1 := wordLength_le_cayleyDiam_sub_of_fixedPoints hΛ hPn hsub hΛne hrest_mem hfix
    have h2 : wordLength (unionCycleClass Λ n) ⟨l.prod, hl_prod_mem⟩ ≤ q :=
      ((wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_unionCycleClass hs)
        ⟨l.prod, hl_prod_mem⟩ l.length).mpr ⟨l, hl_umem, rfl, le_rfl⟩).trans (by omega)
    have hg_eq : g = ⟨g_perm * l.prod⁻¹, hrest_mem⟩ * ⟨l.prod, hl_prod_mem⟩ :=
      Subtype.ext (by simp [g_perm])
    exact (congrArg (wordLength (unionCycleClass Λ n)) hg_eq).trans_le
      ((wordLength_mul_le (fun _ hs ↦ inv_mem_unionCycleClass hs) _ _).trans
        (Nat.add_le_add h1 h2))
  · by_cases hCase2 : P ≤ Fintype.card (Function.fixedPoints g_perm)
    · exact (wordLength_le_cayleyDiam_sub_of_fixedPoints hΛ hPn hsub hΛne hg_mem hCase2).trans
        (Nat.le_add_right _ _)
    · by_cases hCase3 : ∃ r : Finset.Ico 2 b₀, P / r.1 ≤ g_perm.cycleType.count r.1
      · obtain ⟨r, hr_count⟩ := hCase3
        have hr_ico := Finset.mem_Ico.mp r.2
        have hr2 : 2 ≤ r.1 := hr_ico.1
        have hr_pos : 0 < r.1 := by omega
        let M_r : ℕ := P / (r.1 * K r)
        have hdvd_rK : r.1 * K r ∣ P := dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun x : Finset.Ico 2 b₀ ↦ x.1 * K x) (Finset.mem_univ r)) _
        have hP_eq : P = (r.1 * K r) * M_r := (Nat.mul_div_cancel' hdvd_rK).symm
        have hPr_eq : P / r.1 = K r * M_r := by
          conv_lhs => rw [hP_eq, mul_assoc, mul_comm r.1 (K r * M_r)]
          exact Nat.mul_div_left _ hr_pos
        let S_r : Finset (Equiv.Perm (Fin n)) :=
          g_perm.cycleFactorsFinset.filter fun c ↦ #c.support = r.1
        have hSr_card : #S_r = g_perm.cycleType.count r.1 := by
          rw [Equiv.Perm.cycleType_def, count_map_eq_card_filter]; rfl
        obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq
          (show K r * M_r ≤ #S_r by rw [hSr_card, ← hPr_eq]; exact hr_count)
        have hA_factors : A ⊆ g_perm.cycleFactorsFinset := hA_sub.trans (Finset.filter_subset _ _)
        let Rset : Finset (Equiv.Perm (Fin n)) := g_perm.cycleFactorsFinset \ A
        have hcomm_all : (g_perm.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).Pairwise
            Commute :=
          (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := g_perm)).mono'
            fun _ _ h ↦ h.commute
        have hcomm_A : (A : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
          hcomm_all.mono (Finset.coe_subset.mpr hA_factors)
        have hcomm_R : (Rset : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
          hcomm_all.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
        let π : Equiv.Perm (Fin n) := A.noncommProd id hcomm_A
        let rest : Equiv.Perm (Fin n) := Rset.noncommProd id hcomm_R
        have hN_le : N_att r ≤ n :=
          (Finset.le_sup (f := N_att) (Finset.mem_attach _ r)).trans hn_att
        obtain ⟨l, hl_len, hl_mem, hl_prod⟩ := factor_cycle_subset_of_mul hN_le (hgs_len r)
          (hgs_mem r) (hgs_prod r) M_r A (fun c hc ↦
            ⟨hA_factors hc, (Finset.mem_filter.mp (hA_sub hc)).2⟩) hA_card hcomm_A
        have hπ_mem : π ∈ Subgroup.closure (unionCycleClass Λ n) := by
          dsimp only [π]; rw [← hl_prod]
          exact Subgroup.list_prod_mem _ fun s hs ↦ Subgroup.subset_closure (hl_mem s hs)
        have hmul_eq : rest * π = g_perm := by
          have hcomm_u : ((Rset ∪ A : Finset (Equiv.Perm (Fin n))) :
              Set (Equiv.Perm (Fin n))).Pairwise Commute := by
            simpa only [Rset, Finset.sdiff_union_of_subset hA_factors] using hcomm_all
          have heq : (Rset ∪ A).noncommProd id hcomm_u =
              g_perm.cycleFactorsFinset.noncommProd id hcomm_all :=
            Finset.noncommProd_congr (Finset.sdiff_union_of_subset hA_factors) (fun _ _ ↦ rfl) _
          rw [← Finset.noncommProd_union_of_disjoint disjoint_sdiff_self_left id hcomm_u, heq,
            Equiv.Perm.cycleFactorsFinset_noncommProd]
        have hrest_mem : rest ∈ Subgroup.closure (unionCycleClass Λ n) := by
          rw [show rest = g_perm * π⁻¹ from eq_mul_inv_of_mul_eq hmul_eq]
          exact Subgroup.mul_mem _ hg_mem (Subgroup.inv_mem _ hπ_mem)
        have hfix_rest : P ≤ Fintype.card (Function.fixedPoints rest) := by
          let U : Finset (Fin n) := A.biUnion Equiv.Perm.support
          have hU_sub : U ⊆ Finset.univ.filter fun x : Fin n ↦ rest x = x := fun x hx ↦ by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ x, ?_⟩
            obtain ⟨c, hcA, hxc⟩ := Finset.mem_biUnion.mp hx
            refine Finset.noncommProd_induction Rset id hcomm_R
              (fun σ : Equiv.Perm (Fin n) ↦ σ x = x)
              (fun _ _ ha hb ↦ by simp [Perm.mul_apply, ha, hb]) rfl fun c' hc' ↦ ?_
            have hne : c ≠ c' := fun heq ↦ (Finset.mem_sdiff.mp hc').2 (heq ▸ hcA)
            have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := g_perm)
              (hA_factors hcA) (Finset.sdiff_subset hc') hne
            exact Equiv.Perm.notMem_support.mp
              (Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) hxc)
          have hU_card : #U = P := by
            have hdisj_supp : (A : Set (Equiv.Perm (Fin n))).Pairwise
                fun c₁ c₂ ↦ _root_.Disjoint c₁.support c₂.support := fun c₁ hc₁ c₂ hc₂ hne ↦
              Equiv.Perm.disjoint_iff_disjoint_support.mp
                (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := g_perm)
                  (hA_factors hc₁) (hA_factors hc₂) hne)
            rw [Finset.card_biUnion hdisj_supp,
              Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp (hA_sub hc)).2,
              Finset.sum_const, smul_eq_mul, hA_card, hP_eq]
            ring
          have hfp_card : #(Finset.univ.filter fun x : Fin n ↦ rest x = x) =
              Fintype.card (Function.fixedPoints rest) := by
            rw [Fintype.card_of_subtype]; intro x; simp [Function.IsFixedPt]
          rw [← hfp_card, ← hU_card]; exact Finset.card_le_card hU_sub
        have h1 : wordLength (unionCycleClass Λ n) ⟨rest, hrest_mem⟩ ≤
            cayleyDiam (unionCycleClass Λ (n - P)) :=
          wordLength_le_cayleyDiam_sub_of_fixedPoints hΛ hPn hsub hΛne hrest_mem hfix_rest
        have h2 : wordLength (unionCycleClass Λ n) ⟨π, hπ_mem⟩ ≤ q := by
          have hMt_le : M_r * t r ≤ q := by
            have hK_ne : (K r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hK_pos r).ne'
            have hr_ne : (r.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
            have hM_q : (M_r : ℚ) = (P : ℚ) / ((r.1 : ℚ) * (K r : ℚ)) :=
              eq_div_of_mul_eq (mul_ne_zero hr_ne hK_ne)
                (by rw [mul_comm]; exact_mod_cast hP_eq.symm)
            let Γ := gammaUnion Λ (unionCycleLengths Λ) hΛne hΛ
              (fun _ hlam _ hℓ ↦ mem_unionCycleLengths_of_mem hlam hℓ)
              (unionCycleLengths_ge_two hΛ) hr2
            have hle_α := inv_mul_gammaUnion_le_commonSlopeUnion Λ hΛne hΛ hr2 hr_ico.2
            have hcalc : (M_r : ℚ) * (t r : ℚ) = (P : ℚ) * (1 / ((r.1 : ℚ) * Γ)) := by
              rw [hM_q, show ((P : ℚ) / ((r.1 : ℚ) * (K r : ℚ))) * (t r : ℚ) =
                (P : ℚ) / (r.1 : ℚ) * ((t r : ℚ) / (K r : ℚ)) by ring, hratio r]; ring
            exact_mod_cast show ((M_r * t r : ℕ) : ℚ) ≤ (q : ℚ) by
              push_cast; rw [hcalc, hq_eq, mul_comm α₀ (P : ℚ)]
              exact mul_le_mul_of_nonneg_left hle_α (Nat.cast_nonneg P)
          exact ((wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_unionCycleClass hs)
            ⟨π, hπ_mem⟩ l.length).mpr ⟨l, hl_mem, hl_prod, le_rfl⟩).trans
            (by rw [hl_len]; exact hMt_le)
        have hg_eq : g = ⟨rest, hrest_mem⟩ * ⟨π, hπ_mem⟩ := Subtype.ext hmul_eq.symm
        exact (congrArg (wordLength (unionCycleClass Λ n)) hg_eq).trans_le
          ((wordLength_mul_le (fun _ hs ↦ inv_mem_unionCycleClass hs) _ _).trans
            (Nat.add_le_add h1 h2))
      · exfalso
        push Not at hCase1 hCase2 hCase3
        have hshort : ∑ r ∈ Finset.Ico 2 b₀, r * g_perm.cycleType.count r ≤
            ∑ r ∈ Finset.Ico 2 b₀, (P - r) := Finset.sum_le_sum fun r hr ↦ by
          let r' : Finset.Ico 2 b₀ := ⟨r, hr⟩
          have hdvd_rK : r * K r' ∣ P := dvd_mul_of_dvd_right
            (Finset.dvd_prod_of_mem (fun x : Finset.Ico 2 b₀ ↦ x.1 * K x) (Finset.mem_univ r')) _
          have hmul : r * (P / r) = P :=
            Nat.mul_div_cancel' (dvd_trans (dvd_mul_right r (K r')) hdvd_rK)
          have hstep := Nat.mul_le_mul_left r (Nat.le_sub_one_of_lt (hCase3 r'))
          rw [Nat.mul_sub_one, hmul] at hstep; omega
        have hlong := (sum_long_cycle_lengths_le hb2 hd_pos g_perm).trans
          (Nat.mul_le_mul_left (d₀ + b₀ - 1) (Nat.le_sub_one_of_lt hCase1))
        have hcard := card_eq_fixedPoints_add_short_add_long hb2 g_perm
        have hfp := Nat.le_sub_one_of_lt hCase2; dsimp only [N_bad] at hn_bad; omega

end UpperRecurrence

/-! ### 4. Corollary 1 (`\label{cor:classes-unions}`) and Non-Vacuity -/

section CorollaryOne

/-- Finite unions of conjugacy classes of nontrivial cycle types have eventually affine PORC
Cayley diameter sequences with slope `commonSlopeUnion Λ hΛne hΛ`. -/
theorem union_diameters_eventuallyAffinePorcWithSlope (Λ : Finset (Multiset ℕ))
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    EventuallyAffinePorcWithSlope (fun n ↦ cayleyDiam (unionCycleClass Λ n))
      (commonSlopeUnion Λ hΛne hΛ) := by
  obtain ⟨P, q, N₀, hP, hq, hslope, hupper⟩ := union_uniform_upper_recurrence Λ hΛne hΛ
  obtain ⟨γ, hlower⟩ := union_uniform_lower_certificate Λ hΛne hΛ
  exact eventuallyAffinePorcWithSlope_of_recurrence_and_lower_bound hP hq hslope hupper hlower

/-- Corollary 1 (`\label{cor:classes-unions}`): diameters of Cayley graphs relative to a finite
nonempty union of conjugacy classes of nontrivial cycle types are eventually affine PORC. -/
theorem union_diameters_eventuallyAffinePorc (Λ : Finset (Multiset ℕ)) (hΛne : Λ.Nonempty)
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    EventuallyAffinePorc (fun n ↦ cayleyDiam (unionCycleClass Λ n)) :=
  (union_diameters_eventuallyAffinePorcWithSlope Λ hΛne hΛ).to_eventuallyAffinePorc

/-- Indexed form of Corollary 1 (`\label{cor:classes-unions}`): for `v > 0` nontrivial cycle
types `lam : Fin v → Multiset ℕ`, the Cayley diameters of `⋃ i : Fin v, cycleClass (lam i) n`
are eventually affine PORC. -/
theorem indexed_union_diameters_eventuallyAffinePorc (v : ℕ) (hv : 0 < v)
    (lam : Fin v → Multiset ℕ) (hlam : ∀ i, IsNontrivialCycleType (lam i)) :
    EventuallyAffinePorc (fun n ↦ cayleyDiam (⋃ i : Fin v, cycleClass (lam i) n)) := by
  let Λ : Finset (Multiset ℕ) := Finset.univ.image lam
  have hΛne : Λ.Nonempty := ⟨lam ⟨0, hv⟩, Finset.mem_image_of_mem lam (Finset.mem_univ _)⟩
  have hΛ : ∀ μ ∈ Λ, IsNontrivialCycleType μ := fun μ hμ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hμ; exact hlam i
  have hfun : (fun n ↦ cayleyDiam (unionCycleClass Λ n)) =
      (fun n ↦ cayleyDiam (⋃ i : Fin v, cycleClass (lam i) n)) := by
    funext n; congr 1; ext g
    simp only [mem_unionCycleClass_iff, Set.mem_iUnion, mem_cycleClass_iff, Λ, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨lam i, ⟨i, rfl⟩, hi⟩⟩
  rw [← hfun]; exact union_diameters_eventuallyAffinePorc Λ hΛne hΛ

/-- The Cayley diameters of a finite nonempty union of conjugacy classes of nontrivial cycle types
form an eventually quasi-polynomial sequence over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_union_cayleyDiam (Λ : Finset (Multiset ℕ))
    (hΛne : Λ.Nonempty) (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam) :
    EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (unionCycleClass Λ n) : ℚ)) :=
  (union_diameters_eventuallyAffinePorc Λ hΛne hΛ).eventuallyIsQuasiPolynomial

-- Intended-domain non-vacuity checks (mixed-parity `S_n` union `{{2}, {3}}` and
-- multi-cycle even-defect `A_n` union `{{3}, {4, 2}}`).

example : EventuallyAffinePorc
    (fun n ↦ cayleyDiam (unionCycleClass ({{2}, {3}} : Finset (Multiset ℕ)) n)) :=
  union_diameters_eventuallyAffinePorc _ (Finset.insert_nonempty _ _) fun lam hlam ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl <;> exact (isNontrivialCycleType_iff _).mpr ⟨by simp,
      fun ℓ hℓ ↦ by simp only [Multiset.mem_singleton] at hℓ; omega⟩

example : EventuallyAffinePorc
    (fun n ↦ cayleyDiam (unionCycleClass ({{3}, {4, 2}} : Finset (Multiset ℕ)) n)) :=
  union_diameters_eventuallyAffinePorc _ (Finset.insert_nonempty _ _) fun lam hlam ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl
    · exact (isNontrivialCycleType_iff _).mpr ⟨by simp, fun ℓ hℓ ↦ by
        simp only [Multiset.mem_singleton] at hℓ; omega⟩
    · exact (isNontrivialCycleType_iff _).mpr ⟨by simp, fun ℓ hℓ ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl <;> omega⟩

end CorollaryOne

end Papers.arxiv_2610_08385
