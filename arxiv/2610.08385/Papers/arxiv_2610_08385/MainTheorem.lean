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
# Main Theorem: Eventual Affine PORC Behavior and Common Slope (Theorem 1)

Formalization of the common slope `α_λ` (`\label{eq:common-slope}`), the uniform affine lower
certificate (`\label{lemma:uniform-lower-certificate}`), the uniform upper recurrence
(`\label{lemma:uniform-upper-recurrence}`), and the main theorem
(`\label{thm:diameters-affine-porc}`) from Section 1 of Andrei Smolensky, *Cayley graph
diameters for fixed cycle types are eventually quasipolynomial* (`arXiv:2610.08385`),
together with intended-domain non-vacuity checks for `{2}`, `{3}`, and `{3, 2}`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».commonSlope`, `Papers.«arxiv-2610.08385».commonSlope_def`,
  `Papers.«arxiv-2610.08385».inv_cycleTypeDefect_le_commonSlope`,
  `Papers.«arxiv-2610.08385».inv_mul_gammaClass_le_commonSlope`,
  `Papers.«arxiv-2610.08385».commonSlope_le_iff`,
  `Papers.«arxiv-2610.08385».zero_lt_commonSlope`.
- `Papers.«arxiv-2610.08385».shortCycleParity`,
  `Papers.«arxiv-2610.08385».uniform_lower_certificate`.
- `Papers.«arxiv-2610.08385».uniform_upper_recurrence`.
- `Papers.«arxiv-2610.08385».diameters_eventuallyAffinePorcWithSlope`,
  `Papers.«arxiv-2610.08385».diameters_eventuallyAffinePorc`,
  `Papers.«arxiv-2610.08385».eventuallyIsQuasiPolynomial_cayleyDiam`.
- Non-vacuity checks for `{2}`, `{3}`, and `{3, 2}`.

## Source correspondence

- `conjugacy_diameter_porc.tex` (lines 78–81, 318–439):
  - `\label{eq:common-slope}` (L318–323).
  - `\label{lemma:uniform-lower-certificate}` (L325–350).
  - `\label{lemma:uniform-upper-recurrence}` (L377–422).
  - `\label{thm:diameters-affine-porc}` (L78–81, L424–439).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. Common Slope `α_λ` (`\label{eq:common-slope}`) -/

section CommonSlope

/-- The common linear slope `\alpha_\lambda = \max(1 / d, \max_{2 \le r < b} 1 / (r \Gamma_r))`
for a nontrivial cycle type `lam` (`\label{eq:common-slope}`). -/
noncomputable def commonSlope (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) : ℚ :=
  (insert (1 / (cycleTypeDefect lam : ℚ))
    ((Finset.Ico 2 (supportSize lam)).attach.image
      fun r ↦ 1 / ((r.1 : ℚ) * gammaClass lam hlam (Finset.mem_Ico.mp r.2).1))).max'
    (Finset.insert_nonempty _ _)

/-- Unfolding lemma for `commonSlope`. -/
theorem commonSlope_def (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) :
    commonSlope lam hlam =
      (insert (1 / (cycleTypeDefect lam : ℚ))
        ((Finset.Ico 2 (supportSize lam)).attach.image
          fun r ↦ 1 / ((r.1 : ℚ) * gammaClass lam hlam (Finset.mem_Ico.mp r.2).1))).max'
        (Finset.insert_nonempty _ _) :=
  by rfl

/-- `1 / d ≤ α_λ`. -/
theorem inv_cycleTypeDefect_le_commonSlope (lam : Multiset ℕ)
    (hlam : IsNontrivialCycleType lam) :
    1 / (cycleTypeDefect lam : ℚ) ≤ commonSlope lam hlam := by
  rw [commonSlope_def]
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- `1 / (r * Γ_r) ≤ α_λ` for every `2 ≤ r < supportSize lam`. -/
theorem inv_mul_gammaClass_le_commonSlope (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam)
    {r : ℕ} (hr : 2 ≤ r) (hrb : r < supportSize lam) :
    1 / ((r : ℚ) * gammaClass lam hlam hr) ≤ commonSlope lam hlam := by
  rw [commonSlope_def]
  refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
  refine ⟨⟨r, Finset.mem_Ico.mpr ⟨hr, hrb⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Upper-bound characterization of `commonSlope lam hlam`. -/
theorem commonSlope_le_iff (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) (q : ℚ) :
    commonSlope lam hlam ≤ q ↔
      1 / (cycleTypeDefect lam : ℚ) ≤ q ∧
        ∀ (r : ℕ) (hr : 2 ≤ r), r < supportSize lam →
          1 / ((r : ℚ) * gammaClass lam hlam hr) ≤ q := by
  rw [commonSlope_def, Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h _ (Finset.mem_insert_self _ _), fun r hr hrb ↦ ?_⟩
    exact h _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨r, Finset.mem_Ico.mpr ⟨hr, hrb⟩⟩, Finset.mem_attach _ _, rfl⟩))
  · rintro ⟨hd, hshort⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact hd
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact hshort r.1 (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2

/-- The common slope `commonSlope lam hlam` is strictly positive. -/
theorem zero_lt_commonSlope (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) :
    0 < commonSlope lam hlam := by
  have hd : 0 < cycleTypeDefect lam := cycleTypeDefect_pos_of_nontrivial hlam
  have hpos : (0 : ℚ) < 1 / (cycleTypeDefect lam : ℚ) := by positivity
  exact lt_of_lt_of_le hpos (inv_cycleTypeDefect_le_commonSlope lam hlam)

end CommonSlope

/-! ### 2. Uniform Lower Certificate (`\label{lemma:uniform-lower-certificate}`) -/

section LowerCertificate

/-- Parity factor `p_r`: `2` when both `d` and `r` are even, and `1` otherwise. -/
def shortCycleParity (lam : Multiset ℕ) (r : ℕ) : ℕ :=
  if Even (cycleTypeDefect lam) ∧ Even r then 2 else 1

/-- Unfolding lemma for `shortCycleParity`. -/
theorem shortCycleParity_def (lam : Multiset ℕ) (r : ℕ) :
    shortCycleParity lam r = if Even (cycleTypeDefect lam) ∧ Even r then 2 else 1 :=
  by rfl

/-- `shortCycleParity lam r` is strictly positive. -/
@[simp]
theorem shortCycleParity_pos (lam : Multiset ℕ) (r : ℕ) : 0 < shortCycleParity lam r := by
  rw [shortCycleParity_def]
  split_ifs <;> omega

private lemma shortCycleParity_mul_even {lam : Multiset ℕ} (heven : Even (cycleTypeDefect lam))
    {r : ℕ} (hr : 2 ≤ r) : Even ((r - 1) * shortCycleParity lam r) := by
  rw [shortCycleParity_def]
  by_cases hr_even : Even r
  · simp only [heven, hr_even, and_self, ↓reduceIte]
    exact ⟨r - 1, by ring⟩
  · simp only [heven, hr_even, and_false, ↓reduceIte, mul_one]
    rcases Nat.not_even_iff_odd.mp hr_even with ⟨k, rfl⟩
    exact ⟨k, by omega⟩

private lemma list_prod_mem_closure {G : Type*} [Group G] {S : Set G} :
    ∀ l : List G, (∀ s ∈ l, s ∈ S) → l.prod ∈ Subgroup.closure S
  | [], _ => Subgroup.one_mem _
  | s :: ls, h => Subgroup.mul_mem _
      (Subgroup.subset_closure (h s List.mem_cons_self))
      (list_prod_mem_closure ls fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- Uniform linear lower bound (`\label{lemma:uniform-lower-certificate}`): there exists `γ : ℚ`
such that `α_λ * n - γ ≤ D_n` for all `n ≥ b + 1`. -/
theorem uniform_lower_certificate (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) :
    ∃ γ : ℚ, ∀ n : ℕ, supportSize lam + 1 ≤ n →
      commonSlope lam hlam * (n : ℚ) - γ ≤ (cayleyDiam (cycleClass lam n) : ℚ) := by
  let b := supportSize lam
  let d := cycleTypeDefect lam
  let γ : ℚ := (insert (2 / (d : ℚ))
    ((Finset.Ico 2 b).attach.image
      fun r ↦ (shortCycleParity lam r.1 : ℚ) /
        gammaClass lam hlam (Finset.mem_Ico.mp r.2).1)).max'
    (Finset.insert_nonempty _ _)
  have hb2 : 2 ≤ b := supportSize_ge_two_of_nontrivial hlam
  have hd_pos : 0 < d := cycleTypeDefect_pos_of_nontrivial hlam
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  refine ⟨γ, fun n hn ↦ ?_⟩
  have hlong_bound : (1 / (d : ℚ)) * (n : ℚ) - γ ≤ (cayleyDiam (cycleClass lam n) : ℚ) := by
    have hn3 : 3 ≤ n := by omega
    obtain ⟨gₙ, hgₙ_alt, hgₙ_len⟩ := exists_even_perm_large_transpositionLength hn3
    have hgₙ_mem : gₙ ∈ Subgroup.closure (cycleClass lam n) := by
      by_cases heven : Even d
      · rw [closure_cycleClass_eq_alternating hlam hn heven]
        exact hgₙ_alt
      · rw [closure_cycleClass_eq_top hlam hn (Nat.not_even_iff_odd.mp heven)]
        exact Subgroup.mem_top _
    obtain ⟨l, hl_mem, hl_prod, hl_len⟩ :=
      (wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_cycleClass hs) ⟨gₙ, hgₙ_mem⟩ _).mp
        (wordLength_le_cayleyDiam (cycleClass lam n) ⟨gₙ, hgₙ_mem⟩)
    have hl_sum : (l.map permTranspositionLength).sum = l.length * d := by
      have hmap : l.map permTranspositionLength = List.replicate l.length d := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        have hi : i < l.length := by simpa using hi₁
        simp only [List.getElem_map, List.getElem_replicate]
        have hmem := mem_cycleClass_iff.mp (hl_mem (l[i]'hi) (List.getElem_mem hi))
        rw [permTranspositionLength_def, hmem, ← cycleTypeDefect_def]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have htau_le : n - 2 ≤ cayleyDiam (cycleClass lam n) * d := by
      have h1 := permTranspositionLength_list_prod_le l
      rw [hl_prod, hl_sum] at h1
      exact hgₙ_len.trans (h1.trans (Nat.mul_le_mul_right d hl_len))
    have hq_le : (n : ℚ) - 2 ≤ (cayleyDiam (cycleClass lam n) : ℚ) * (d : ℚ) := by
      have hcast : ((n - 2 : ℕ) : ℚ) ≤ ((cayleyDiam (cycleClass lam n) * d : ℕ) : ℚ) :=
        Nat.cast_le.mpr htau_le
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_mul] at hcast
      exact_mod_cast hcast
    have hinv_le : (1 / (d : ℚ)) * (n : ℚ) - 2 / (d : ℚ) ≤
        (cayleyDiam (cycleClass lam n) : ℚ) := by
      rw [sub_le_iff_le_add]
      have hdiv : ((n : ℚ) - 2) / (d : ℚ) ≤ (cayleyDiam (cycleClass lam n) : ℚ) :=
        (div_le_iff₀ hd_q).mpr hq_le
      linarith [show (1 / (d : ℚ)) * (n : ℚ) - 2 / (d : ℚ) = ((n : ℚ) - 2) / (d : ℚ) by ring]
    have hγ_ge : 2 / (d : ℚ) ≤ γ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    linarith
  have hshort_bound : ∀ (r : ℕ) (hr : 2 ≤ r) (hrb : r < b),
      (1 / ((r : ℚ) * gammaClass lam hlam hr)) * (n : ℚ) - γ ≤
        (cayleyDiam (cycleClass lam n) : ℚ) := by
    intro r hr hrb
    let p : ℕ := shortCycleParity lam r
    have hp_pos : 0 < p := shortCycleParity_pos lam r
    let s : ℕ := p * (n / (r * p))
    have hrp_pos : 0 < r * p := Nat.mul_pos (by omega) hp_pos
    have hrs_le : r * s ≤ n := by
      calc r * s = (r * p) * (n / (r * p)) := by dsimp only [s]; ring
        _ ≤ n := Nat.mul_div_le n (r * p)
    have hn_lt : n < r * s + r * p := by
      have hlt := Nat.lt_mul_div_succ n hrp_pos
      calc n < (r * p) * (n / (r * p) + 1) := hlt
        _ = r * s + r * p := by dsimp only [s]; ring
    have hgam_pos : 0 < gammaClass lam hlam hr := zero_lt_gammaClass lam hlam hr
    have hs_diam : (s : ℚ) / gammaClass lam hlam hr ≤ (cayleyDiam (cycleClass lam n) : ℚ) := by
      by_cases hs0 : s = 0
      · rw [hs0, Nat.cast_zero, zero_div]
        exact Nat.cast_nonneg _
      · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hsubgp : Subgroup.closure (cycleClass lam n) = ⊤ ∨
            (Subgroup.closure (cycleClass lam n) = alternatingGroup (Fin n) ∧
              Even ((r - 1) * s)) := by
          by_cases heven : Even d
          · refine Or.inr ⟨closure_cycleClass_eq_alternating hlam hn heven, ?_⟩
            dsimp only [s]
            rw [← mul_assoc]
            exact (shortCycleParity_mul_even heven hr).mul_right (n / (r * p))
          · exact Or.inl (closure_cycleClass_eq_top hlam hn (Nat.not_even_iff_odd.mp heven))
        obtain ⟨π, hπ_mem, hπ_ct⟩ := exists_perm_replicate_mem_subgroup hr hrs_le hsubgp
        obtain ⟨gs, hgs_mem, hgs_prod, hgs_len⟩ :=
          (wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_cycleClass hs) ⟨π, hπ_mem⟩ _).mp
            (wordLength_le_cayleyDiam (cycleClass lam n) ⟨π, hπ_mem⟩)
        have hgs_ne : gs ≠ [] := fun hnil ↦ by
          rw [hnil, List.prod_nil] at hgs_prod
          have h1 : π = 1 := hgs_prod.symm
          rw [h1, Equiv.Perm.cycleType_one] at hπ_ct
          have hcard := congrArg Multiset.card hπ_ct
          simp only [Multiset.card_zero, Multiset.card_replicate] at hcard
          omega
        have hgs_prod' : gs.prod = π := hgs_prod
        have hsharp := cycleClass_sharp_bound_le lam hlam hr gs hgs_ne hgs_mem
          ((congrArg Equiv.Perm.cycleType hgs_prod').trans hπ_ct)
        have hdiv : (s : ℚ) / gammaClass lam hlam hr ≤ (gs.length : ℚ) :=
          (div_le_iff₀ hgam_pos).mpr hsharp
        exact hdiv.trans (Nat.cast_le.mpr hgs_len)
    have hq_lt : (n : ℚ) < (r : ℚ) * (s : ℚ) + (r : ℚ) * (p : ℚ) := by
      exact_mod_cast hn_lt
    have hr_pos : (0 : ℚ) < (r : ℚ) := by positivity
    have hden_pos : (0 : ℚ) < (r : ℚ) * gammaClass lam hlam hr := mul_pos hr_pos hgam_pos
    have hlin : (1 / ((r : ℚ) * gammaClass lam hlam hr)) * (n : ℚ) -
        (p : ℚ) / gammaClass lam hlam hr ≤ (s : ℚ) / gammaClass lam hlam hr := by
      rw [← sub_nonneg]
      have hdiff : (s : ℚ) / gammaClass lam hlam hr -
          ((1 / ((r : ℚ) * gammaClass lam hlam hr)) * (n : ℚ) -
            (p : ℚ) / gammaClass lam hlam hr) =
          ((r : ℚ) * (s : ℚ) + (r : ℚ) * (p : ℚ) - (n : ℚ)) /
            ((r : ℚ) * gammaClass lam hlam hr) := by
        field_simp [hr_pos.ne', hgam_pos.ne']
        ring
      rw [hdiff]
      exact div_nonneg (by linarith) hden_pos.le
    have hγ_ge : (p : ℚ) / gammaClass lam hlam hr ≤ γ := by
      refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
      exact ⟨⟨r, Finset.mem_Ico.mpr ⟨hr, hrb⟩⟩, Finset.mem_attach _ _, rfl⟩
    linarith
  have hm_mem : commonSlope lam hlam ∈ insert (1 / (d : ℚ))
      ((Finset.Ico 2 b).attach.image
        fun r ↦ 1 / ((r.1 : ℚ) * gammaClass lam hlam (Finset.mem_Ico.mp r.2).1)) := by
    rw [commonSlope_def lam hlam]
    exact Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm_mem with hm_eq | hm_img
  · rwa [hm_eq]
  · obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hm_img
    rw [← hr_eq]
    exact hshort_bound r.1 (Finset.mem_Ico.mp r.2).1 (Finset.mem_Ico.mp r.2).2

end LowerCertificate

/-! ### 3. Uniform Upper Recurrence (`\label{lemma:uniform-upper-recurrence}`) -/

section UpperRecurrence

private lemma count_cycleType_eq_card_filter {n : ℕ} (g : Equiv.Perm (Fin n)) (r : ℕ) :
    g.cycleType.count r = #(g.cycleFactorsFinset.filter fun c ↦ #c.support = r) := by
  rw [Equiv.Perm.cycleType_def]
  have hgen : ∀ s : Multiset (Equiv.Perm (Fin n)),
      (s.map fun c ↦ #c.support).count r =
        (s.filter fun c ↦ #c.support = r).card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases ha : #a.support = r
      · simp [ha, ih, Multiset.count_cons_self]
      · simp [ha, ih, Multiset.count_cons_of_ne (Ne.symm ha)]
  change (g.cycleFactorsFinset.val.map fun c ↦ #c.support).count r =
    (g.cycleFactorsFinset.filter fun c ↦ #c.support = r).card
  rw [hgen g.cycleFactorsFinset.val, Finset.card_def, Finset.filter_val]

private lemma multiset_sum_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ a ∈ s, f a).sum = ∑ a ∈ s, (f a).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.sum_add, ih]

private lemma exists_list_cycleClass_of_subset_cycleFactors {lam : Multiset ℕ} {n N_r r K t : ℕ}
    (hNn : N_r ≤ n) {gs₀ : List (Equiv.Perm (Fin N_r))}
    (hgs₀_len : gs₀.length = t) (hgs₀_mem : ∀ f ∈ gs₀, f ∈ cycleClass lam N_r)
    (hgs₀_prod : gs₀.prod.cycleType = Multiset.replicate K r) :
    ∀ (m : ℕ) (S : Finset (Equiv.Perm (Fin n))),
      (S : Set (Equiv.Perm (Fin n))).Pairwise Disjoint →
      ∀ (hS_comm : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute),
      (∀ c ∈ S, c.IsCycle ∧ #c.support = r) →
      #S = m * K →
      ∃ gs : List (Equiv.Perm (Fin n)),
        gs.length = m * t ∧
        (∀ f ∈ gs, f ∈ cycleClass lam n) ∧
        gs.prod = S.noncommProd id hS_comm := by
  intro m
  induction m with
  | zero =>
    intro S _ hS_comm _ hS_card
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS_card)
    subst hS_empty
    exact ⟨[], by simp, by simp, (Finset.noncommProd_empty _ _).symm⟩
  | succ m ih =>
    intro S hS_disj hS_comm hS_cyc hS_card
    have hK_le : K ≤ #S := by rw [hS_card, Nat.succ_mul]; omega
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hK_le
    let S' : Finset (Equiv.Perm (Fin n)) := S \ S₁
    have hS_union : S₁ ∪ S' = S := Finset.union_sdiff_of_subset hS₁_sub
    have hS_disj_sets : Disjoint S₁ S' := Finset.disjoint_sdiff
    have hS'_card : #S' = m * K := by
      have hu := Finset.card_union_of_disjoint hS_disj_sets
      rw [hS_union, hS_card, hS₁_card, Nat.succ_mul] at hu
      omega
    have hS₁_disj : (S₁ : Set (Equiv.Perm (Fin n))).Pairwise Disjoint :=
      hS_disj.mono hS₁_sub
    have hS₁_comm : (S₁ : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hS₁_disj.mono' fun _ _ ↦ Perm.Disjoint.commute
    let π₁ : Equiv.Perm (Fin n) := S₁.noncommProd id hS₁_comm
    have hπ₁_ct : π₁.cycleType = Multiset.replicate K r := by
      dsimp only [π₁]
      rw [Equiv.Perm.Disjoint.cycleType_noncommProd (k := id) hS₁_disj hS₁_comm]
      have hterm : ∀ c ∈ S₁, c.cycleType = ({r} : Multiset ℕ) := fun c hc ↦ by
        obtain ⟨hcyc, hlen⟩ := hS_cyc c (hS₁_sub hc)
        rw [hcyc.cycleType, hlen]
      simp only [id_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS₁_card]
      simpa using Multiset.nsmul_replicate K 1 (a := r)
    obtain ⟨gs₁, hgs₁_len, hgs₁_mem, hgs₁_prod⟩ :=
      exists_factorization_of_cycleType_replicate hNn hgs₀_prod hπ₁_ct
    have hS'_comm : (S' : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
      hS_comm.mono Finset.sdiff_subset
    obtain ⟨gs', hgs'_len, hgs'_mem, hgs'_prod⟩ := ih S' (hS_disj.mono Finset.sdiff_subset)
      hS'_comm (fun c hc ↦ hS_cyc c (Finset.sdiff_subset hc)) hS'_card
    refine ⟨gs₁ ++ gs', ?_, ?_, ?_⟩
    · rw [List.length_append, hgs₁_len, hgs₀_len, hgs'_len, Nat.succ_mul, add_comm]
    · intro f hf
      rcases List.mem_append.mp hf with hf₁ | hf'
      · obtain ⟨f₀, hf₀_mem, hf_ct⟩ := hgs₁_mem f hf₁
        exact mem_cycleClass_iff.mpr (hf_ct.trans (mem_cycleClass_iff.mp (hgs₀_mem f₀ hf₀_mem)))
      · exact hgs'_mem f hf'
    · rw [List.prod_append, hgs₁_prod, hgs'_prod]
      have hcomm_u : ((S₁ ∪ S' : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).Pairwise
          Commute := hS_union.symm ▸ hS_comm
      rw [← Finset.noncommProd_union_of_disjoint hS_disj_sets id hcomm_u]
      exact Finset.noncommProd_congr hS_union (fun _ _ ↦ rfl) _

/-- Uniform upper recurrence (`\label{lemma:uniform-upper-recurrence}`): there exist positive
integers `P, q, N` with `q / P = α_λ` such that `D_n ≤ D_{n - P} + q` whenever `N ≤ n` and
`P ≤ n`. -/
theorem uniform_upper_recurrence (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) :
    ∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ (q : ℚ) / (P : ℚ) = commonSlope lam hlam ∧
      ∀ n : ℕ, N ≤ n → P ≤ n →
        cayleyDiam (cycleClass lam n) ≤ cayleyDiam (cycleClass lam (n - P)) + q := by
  let b := supportSize lam
  let d := cycleTypeDefect lam
  let α := commonSlope lam hlam
  have hb2 : 2 ≤ b := supportSize_ge_two_of_nontrivial hlam
  have hd_pos : 0 < d := cycleTypeDefect_pos_of_nontrivial hlam
  have hα_pos : 0 < α := zero_lt_commonSlope lam hlam
  choose K_r t_r N_r hspec using fun r : Finset.Ico 2 b ↦
    cycleClass_sharp_bound_attained lam hlam (Finset.mem_Ico.mp r.2).1
  choose gs_r hgs_len hgs_mem hgs_prod hratio using fun r : Finset.Ico 2 b ↦
    (hspec r).2.2.2
  have hK_pos : ∀ r : Finset.Ico 2 b, 0 < K_r r := fun r ↦ (hspec r).1
  let P : ℕ := d * α.den * ∏ r : Finset.Ico 2 b, r.1 * K_r r
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hd_pos (Nat.pos_of_ne_zero α.den_nz))
    (Finset.prod_pos fun r _ ↦ Nat.mul_pos (by have := (Finset.mem_Ico.mp r.2).1; omega)
      (hK_pos r))
  have hd_dvd : d ∣ P := dvd_mul_of_dvd_left (dvd_mul_right d α.den) _
  have hden_dvd : α.den ∣ P := dvd_mul_of_dvd_left (dvd_mul_left α.den d) _
  have hrK_dvd : ∀ r : Finset.Ico 2 b, r.1 * K_r r ∣ P := fun r ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _
  let T : ℕ := P / d
  have hT_mul : T * d = P := Nat.div_mul_cancel hd_dvd
  have hT_pos : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hT_mul; omega
  let q : ℕ := α.num.toNat * (P / α.den)
  have hq_eq : (q : ℚ) = α * (P : ℚ) := by
    have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα_pos
    have htoNat : (α.num.toNat : ℚ) = (α.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hden_ne : (α.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.den_nz
    have hden_mul : α.den * (P / α.den) = P := Nat.mul_div_cancel' hden_dvd
    calc (q : ℚ) = (α.num.toNat : ℚ) * ((P / α.den : ℕ) : ℚ) := by
            dsimp only [q]; push_cast; rfl
      _ = (α.num : ℚ) * ((P / α.den : ℕ) : ℚ) := by rw [htoNat]
      _ = ((α.num : ℚ) / (α.den : ℚ)) * ((α.den * (P / α.den) : ℕ) : ℚ) := by
            push_cast; field_simp [hden_ne]
      _ = α * (P : ℚ) := by rw [hden_mul, Rat.num_div_den]
  have hq_pos : 0 < q := Nat.cast_pos.mp (by rw [hq_eq]; positivity)
  have hslope : (q : ℚ) / (P : ℚ) = α := by
    rw [hq_eq, mul_div_cancel_right₀ α (Nat.cast_ne_zero.mpr hP_pos.ne')]
  have hT_le_q : T ≤ q := by
    refine Nat.cast_le.mp (show (T : ℚ) ≤ (q : ℚ) from ?_)
    have hT_q : (T : ℚ) = (1 / (d : ℚ)) * (P : ℚ) := by
      have hTd : (T : ℚ) * (d : ℚ) = (P : ℚ) := by exact_mod_cast hT_mul
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd_ne]; linarith
    rw [hT_q, hq_eq]
    exact mul_le_mul_of_nonneg_right (inv_cycleTypeDefect_le_commonSlope lam hlam)
      (Nat.cast_nonneg P)
  have hm_t_le_q : ∀ r : Finset.Ico 2 b, (P / (r.1 * K_r r)) * t_r r ≤ q := fun r ↦ by
    refine Nat.cast_le.mp (show (((P / (r.1 * K_r r)) * t_r r : ℕ) : ℚ) ≤ (q : ℚ) from ?_)
    have hr_pos_nat : 0 < r.1 := by have := (Finset.mem_Ico.mp r.2).1; omega
    have hr_q : (r.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos_nat.ne'
    have hK_q : (K_r r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hK_pos r).ne'
    have hmul_P : (P / (r.1 * K_r r)) * (r.1 * K_r r) = P :=
      Nat.div_mul_cancel (hrK_dvd r)
    have hmul_q : ((P / (r.1 * K_r r) : ℕ) : ℚ) * ((r.1 : ℚ) * (K_r r : ℚ)) = (P : ℚ) := by
      exact_mod_cast hmul_P
    have hgam_pos : 0 < gammaClass lam hlam (Finset.mem_Ico.mp r.2).1 :=
      zero_lt_gammaClass lam hlam _
    have hcalc : (((P / (r.1 * K_r r)) * t_r r : ℕ) : ℚ) =
        (1 / ((r.1 : ℚ) * gammaClass lam hlam (Finset.mem_Ico.mp r.2).1)) * (P : ℚ) := by
      push_cast
      rw [← hmul_q]
      have hrat := hratio r
      have htk : (t_r r : ℚ) = (K_r r : ℚ) / gammaClass lam hlam (Finset.mem_Ico.mp r.2).1 := by
        rw [div_eq_iff hK_q] at hrat
        rw [hrat]; ring
      rw [htk]
      field_simp [hr_q, hgam_pos.ne']
    rw [hcalc, hq_eq]
    exact mul_le_mul_of_nonneg_right
      (inv_mul_gammaClass_le_commonSlope lam hlam (Finset.mem_Ico.mp r.2).1
        (Finset.mem_Ico.mp r.2).2) (Nat.cast_nonneg P)
  let N_bad : ℕ := (P - 1) + (∑ r ∈ Finset.Ico 2 b, (P - r)) + (d + b - 1) * (T - 1)
  let N_max : ℕ := (Finset.Ico 2 b).attach.sup N_r
  let N : ℕ := max (max (b + 1 + P) (N_bad + 1)) N_max
  refine ⟨P, q, N, hP_pos, hq_pos, hslope, fun n hnN hnP ↦ ?_⟩
  rw [cayleyDiam_le_iff]
  rintro ⟨g, hg⟩
  have hsub_b : supportSize lam + 1 ≤ n - P := by
    have : b + 1 + P ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hnN)
    omega
  have hred : ∃ l : List (Equiv.Perm (Fin n)),
      (∀ f ∈ l, f ∈ cycleClass lam n) ∧ l.length ≤ q ∧
        P ≤ Fintype.card (Function.fixedPoints (g * l.prod⁻¹)) := by
    by_cases h1 : T ≤ totalPeelCount b d g
    · obtain ⟨l, hl_len, hl_mem, hl_fp⟩ :=
        consecutive_long_cycle_peeling hlam le_rfl g T h1
      exact ⟨l, hl_mem, hl_len ▸ hT_le_q, by rw [hT_mul] at hl_fp; omega⟩
    · by_cases h2 : P ≤ Fintype.card (Function.fixedPoints g)
      · exact ⟨[], by simp, Nat.zero_le q, by simpa using h2⟩
      · by_cases h3 : ∃ r ∈ Finset.Ico 2 b, P / r ≤ g.cycleType.count r
        · obtain ⟨r_val, hr_mem, hcount⟩ := h3
          let r : Finset.Ico 2 b := ⟨r_val, hr_mem⟩
          let C_r : Finset (Equiv.Perm (Fin n)) :=
            g.cycleFactorsFinset.filter fun c ↦ #c.support = r.1
          have hC_card : g.cycleType.count r.1 = #C_r := count_cycleType_eq_card_filter g r.1
          let m : ℕ := P / (r.1 * K_r r)
          have hr_dvd : r.1 ∣ P := dvd_trans (dvd_mul_right r.1 (K_r r)) (hrK_dvd r)
          have hmK_eq : m * K_r r = P / r.1 := by
            have hm_mul : m * (r.1 * K_r r) = P := Nat.div_mul_cancel (hrK_dvd r)
            have hr_pos : 0 < r.1 :=
              Nat.lt_of_lt_of_le (by decide) (Finset.mem_Ico.mp hr_mem).1
            have hr_div : r.1 * (P / r.1) = P := Nat.mul_div_cancel' hr_dvd
            apply Nat.mul_left_cancel hr_pos
            calc r.1 * (m * K_r r) = m * (r.1 * K_r r) := by ring
              _ = P := hm_mul
              _ = r.1 * (P / r.1) := hr_div.symm
          have hmK_le : m * K_r r ≤ #C_r := by
            dsimp only [r] at hmK_eq hC_card
            rw [hmK_eq, ← hC_card]
            exact hcount
          obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hmK_le
          have hS_fac : S ⊆ g.cycleFactorsFinset := hS_sub.trans (Finset.filter_subset _ _)
          have hS_disj : (S : Set (Equiv.Perm (Fin n))).Pairwise Disjoint :=
            (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint g).mono hS_fac
          have hS_comm : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
            hS_disj.mono' fun _ _ ↦ Perm.Disjoint.commute
          have hS_cyc : ∀ c ∈ S, c.IsCycle ∧ #c.support = r.1 := fun c hc ↦
            ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hS_fac hc)).1,
              (Finset.mem_filter.mp (hS_sub hc)).2⟩
          have hNr_le : N_r r ≤ n :=
            (Finset.le_sup (f := N_r) (Finset.mem_attach (Finset.Ico 2 b) r)).trans
              ((le_max_right _ _).trans hnN)
          obtain ⟨gs, hgs_len, hgs_mem', hgs_prod⟩ :=
            exists_list_cycleClass_of_subset_cycleFactors hNr_le (hgs_len r) (hgs_mem r)
              (hgs_prod r) m S hS_disj hS_comm hS_cyc hS_card
          refine ⟨gs, hgs_mem', hgs_len ▸ hm_t_le_q r, ?_⟩
          let R : Finset (Equiv.Perm (Fin n)) := g.cycleFactorsFinset \ S
          have hRS_union : R ∪ S = g.cycleFactorsFinset := Finset.sdiff_union_of_subset hS_fac
          have hRS_disj : Disjoint R S := Finset.disjoint_sdiff.symm
          have hR_disj : (R : Set (Equiv.Perm (Fin n))).Pairwise Disjoint :=
            (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint g).mono Finset.sdiff_subset
          have hR_comm : (R : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
            hR_disj.mono' fun _ _ ↦ Perm.Disjoint.commute
          have hg_comm : (g.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).Pairwise Commute :=
            Equiv.Perm.cycleFactorsFinset_mem_commute g
          have hRS_comm : ((R ∪ S : Finset (Equiv.Perm (Fin n))) :
              Set (Equiv.Perm (Fin n))).Pairwise Commute := hRS_union.symm ▸ hg_comm
          have hprod_eq : R.noncommProd id hR_comm * S.noncommProd id hS_comm = g := by
            rw [← Finset.noncommProd_union_of_disjoint hRS_disj id hRS_comm]
            have hcongr := Finset.noncommProd_congr hRS_union (fun _ _ ↦ rfl) hRS_comm
            exact hcongr.trans (Equiv.Perm.cycleFactorsFinset_noncommProd g)
          have hrem : g * gs.prod⁻¹ = R.noncommProd id hR_comm := by
            rw [hgs_prod, ← hprod_eq, mul_inv_cancel_right]
          have hR_ct_sum : (g * gs.prod⁻¹).cycleType.sum = ∑ c ∈ R, c.cycleType.sum := by
            rw [hrem, Equiv.Perm.Disjoint.cycleType_noncommProd (k := id) hR_disj hR_comm,
              multiset_sum_finset_sum]
            simp only [id_eq]
          have hg_ct_sum : g.cycleType.sum = ∑ c ∈ g.cycleFactorsFinset, c.cycleType.sum := by
            conv_lhs => rw [← Equiv.Perm.cycleFactorsFinset_noncommProd g]
            rw [Equiv.Perm.Disjoint.cycleType_noncommProd (k := id)
              (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint g)
              (Equiv.Perm.cycleFactorsFinset_mem_commute g), multiset_sum_finset_sum]
            simp only [id_eq]
          have hsplit_sum : ∑ c ∈ g.cycleFactorsFinset, c.cycleType.sum =
              (∑ c ∈ R, c.cycleType.sum) + (∑ c ∈ S, c.cycleType.sum) := by
            rw [← hRS_union, Finset.sum_union hRS_disj]
          have hS_sum : ∑ c ∈ S, c.cycleType.sum = P := by
            have hterm : ∀ c ∈ S, c.cycleType.sum = r.1 := fun c hc ↦ by
              obtain ⟨hcyc, hlen⟩ := hS_cyc c hc
              rw [hcyc.cycleType, Multiset.sum_singleton, hlen]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hS_card, hmK_eq,
              Nat.div_mul_cancel hr_dvd]
          have hg_le_n : g.cycleType.sum ≤ n := by
            simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le g
          rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin]
          omega
        · exfalso
          push Not at h1 h2 h3
          have hshort : ∑ r ∈ Finset.Ico 2 b, r * g.cycleType.count r ≤
              ∑ r ∈ Finset.Ico 2 b, (P - r) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_dvd : r ∣ P := by
              let r' : Finset.Ico 2 b := ⟨r, hr⟩
              exact dvd_trans (dvd_mul_right r (K_r r')) (hrK_dvd r')
            have hr_pos : 0 < r := by have := (Finset.mem_Ico.mp hr).1; omega
            have hcnt : g.cycleType.count r ≤ P / r - 1 := by
              have := h3 r hr
              omega
            have hr_div_pos : 1 ≤ P / r := Nat.div_pos (Nat.le_of_dvd hP_pos hr_dvd) hr_pos
            calc r * g.cycleType.count r ≤ r * (P / r - 1) := Nat.mul_le_mul_left r hcnt
              _ = r * (P / r) - r := by rw [Nat.mul_sub_left_distrib, mul_one]
              _ = P - r := by rw [Nat.mul_div_cancel' hr_dvd]
          have hlong : (g.cycleType.filter (b ≤ ·)).sum ≤ (d + b - 1) * (T - 1) :=
            (sum_long_cycle_lengths_le hb2 hd_pos g).trans
              (Nat.mul_le_mul_left _ (by omega))
          have hcard := card_eq_fixedPoints_add_short_add_long hb2 g
          have hNbad : N_bad + 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hnN)
          dsimp only [N_bad] at hNbad
          omega
  obtain ⟨l, hl_mem, hl_len, hl_fix⟩ := hred
  let u : Subgroup.closure (cycleClass lam n) := ⟨l.prod, list_prod_mem_closure l hl_mem⟩
  have hu_le : wordLength (cycleClass lam n) u ≤ q :=
    (wordLength_le_iff_exists_list (fun _ hs ↦ inv_mem_cycleClass hs) u q).mpr
      ⟨l, hl_mem, rfl, hl_len⟩
  have hrem_le : wordLength (cycleClass lam n) (⟨g, hg⟩ * u⁻¹) ≤
      cayleyDiam (cycleClass lam (n - P)) :=
    wordLength_cycleClass_le_cayleyDiam_sub_of_fixedPoints hlam hnP hsub_b
      (⟨g, hg⟩ * u⁻¹).2 hl_fix
  have hmul_id : (⟨g, hg⟩ : Subgroup.closure (cycleClass lam n)) = (⟨g, hg⟩ * u⁻¹) * u := by
    group
  calc wordLength (cycleClass lam n) ⟨g, hg⟩
    _ = wordLength (cycleClass lam n) ((⟨g, hg⟩ * u⁻¹) * u) := by rw [← hmul_id]
    _ ≤ wordLength (cycleClass lam n) (⟨g, hg⟩ * u⁻¹) + wordLength (cycleClass lam n) u :=
        wordLength_mul_le (fun _ hs ↦ inv_mem_cycleClass hs) _ _
    _ ≤ cayleyDiam (cycleClass lam (n - P)) + q := Nat.add_le_add hrem_le hu_le

end UpperRecurrence

/-! ### 4. Main Theorem (`\label{thm:diameters-affine-porc}`) and Non-Vacuity Checks -/

section MainTheorem

/-- Theorem 1 (`\label{thm:diameters-affine-porc}`): for every nontrivial cycle type `lam`, the
sequence of Cayley graph diameters `n ↦ cayleyDiam (cycleClass lam n)` is eventually affine PORC
with common slope `commonSlope lam hlam`. -/
theorem diameters_eventuallyAffinePorcWithSlope (lam : Multiset ℕ)
    (hlam : IsNontrivialCycleType lam) :
    EventuallyAffinePorcWithSlope (fun n ↦ cayleyDiam (cycleClass lam n))
      (commonSlope lam hlam) := by
  obtain ⟨P, q, N, hP, hq, hslope, hupper⟩ := uniform_upper_recurrence lam hlam
  obtain ⟨γ, hlower⟩ := uniform_lower_certificate lam hlam
  exact eventuallyAffinePorcWithSlope_of_recurrence_and_lower_bound hP hq hslope hupper hlower

/-- Theorem 1 (`\label{thm:diameters-affine-porc}`): for every nontrivial cycle type `lam`, the
sequence `n ↦ cayleyDiam (cycleClass lam n)` is eventually affine PORC. -/
theorem diameters_eventuallyAffinePorc (lam : Multiset ℕ) (hlam : IsNontrivialCycleType lam) :
    EventuallyAffinePorc (fun n ↦ cayleyDiam (cycleClass lam n)) :=
  (diameters_eventuallyAffinePorcWithSlope lam hlam).to_eventuallyAffinePorc

/-- Quasi-polynomial corollary: for every nontrivial cycle type `lam`,
`n ↦ (cayleyDiam (cycleClass lam n) : ℚ)` is eventually quasi-polynomial over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_cayleyDiam (lam : Multiset ℕ)
    (hlam : IsNontrivialCycleType lam) :
    EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (cycleClass lam n) : ℚ)) :=
  (diameters_eventuallyAffinePorc lam hlam).eventuallyIsQuasiPolynomial

/-- Intended-domain witness: `{2}` is a nontrivial cycle type. -/
theorem isNontrivialCycleType_singleton_two : IsNontrivialCycleType ({2} : Multiset ℕ) := by
  rw [isNontrivialCycleType_iff]
  exact ⟨by simp, fun ℓ hℓ ↦ by rw [Multiset.mem_singleton.mp hℓ]⟩

/-- For transpositions `{2}`, the common slope equals `1`. -/
theorem commonSlope_singleton_two :
    commonSlope ({2} : Multiset ℕ) isNontrivialCycleType_singleton_two = 1 := by
  rw [commonSlope_def]
  have hb : supportSize ({2} : Multiset ℕ) = 2 := by
    rw [supportSize_def, Multiset.sum_singleton]
  have hd : cycleTypeDefect ({2} : Multiset ℕ) = 1 := by
    rw [cycleTypeDefect_def, Multiset.sum_singleton, Multiset.card_singleton]
  have himg : ((Finset.Ico 2 (supportSize ({2} : Multiset ℕ))).attach.image
      fun r ↦ 1 / ((r.1 : ℚ) * gammaClass ({2} : Multiset ℕ)
        isNontrivialCycleType_singleton_two (Finset.mem_Ico.mp r.2).1)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨r, _, _⟩ := Finset.mem_image.mp hx
    have hmem := Finset.mem_Ico.mp r.2
    omega
  rw [himg, hd]
  norm_num

/-- Non-vacuity check: Cayley diameters for `{2}` are eventually affine PORC with slope `1`. -/
theorem diameters_singleton_two_eventuallyAffinePorcWithSlope :
    EventuallyAffinePorcWithSlope (fun n ↦ cayleyDiam (cycleClass ({2} : Multiset ℕ) n)) 1 :=
  commonSlope_singleton_two ▸
    diameters_eventuallyAffinePorcWithSlope ({2} : Multiset ℕ) isNontrivialCycleType_singleton_two

/-- Intended-domain witness: `{3}` is a nontrivial cycle type. -/
theorem isNontrivialCycleType_singleton_three : IsNontrivialCycleType ({3} : Multiset ℕ) := by
  rw [isNontrivialCycleType_iff]
  exact ⟨by simp, fun ℓ hℓ ↦ by rw [Multiset.mem_singleton.mp hℓ]; omega⟩

/-- Intended-domain witness: `{3, 2}` is a nontrivial cycle type. -/
theorem isNontrivialCycleType_pair_three_two :
    IsNontrivialCycleType ({3, 2} : Multiset ℕ) := by
  rw [isNontrivialCycleType_iff]
  refine ⟨by simp, fun ℓ hℓ ↦ ?_⟩
  rcases Multiset.mem_cons.mp hℓ with rfl | hℓ'
  · omega
  · rw [Multiset.mem_singleton.mp hℓ']

/-- Non-vacuity check: Cayley diameters for `3`-cycles `{3}` are eventually affine PORC. -/
theorem diameters_singleton_three_eventuallyAffinePorc :
    EventuallyAffinePorc (fun n ↦ cayleyDiam (cycleClass ({3} : Multiset ℕ) n)) :=
  diameters_eventuallyAffinePorc ({3} : Multiset ℕ) isNontrivialCycleType_singleton_three

/-- Non-vacuity check: Cayley diameters for `{3, 2}` are eventually affine PORC. -/
theorem diameters_pair_three_two_eventuallyAffinePorc :
    EventuallyAffinePorc (fun n ↦ cayleyDiam (cycleClass ({3, 2} : Multiset ℕ) n)) :=
  diameters_eventuallyAffinePorc ({3, 2} : Multiset ℕ) isNontrivialCycleType_pair_three_two

end MainTheorem

end Papers.arxiv_2610_08385
