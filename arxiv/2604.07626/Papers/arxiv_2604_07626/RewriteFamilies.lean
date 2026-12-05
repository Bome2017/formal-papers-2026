module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions",
   arXiv:2604.07626, https://arxiv.org/abs/2604.07626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07626.RewriteLogic

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

/-!
# Three Token-Sensitive Rewrite Families

This module formalizes Section 4 of David B. Hulak, Arthur F. Ramos, and Ruy J. G. B. de Queiroz,
*Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions* (`arXiv:2604.07626`).

## Main results

* `Papers.arxiv_2604_07626.same_token_subtraction_interchangeable_exact_zero`:
  Theorem "Same-token cancellation" (Section 4.1, `main.tex:426-441`).
* `Papers.arxiv_2604_07626.distinct_token_subtraction_one_way_only_to_exact_zero`:
  Theorem "Distinct-token cancellation" (Section 4.1, `main.tex:443-460`).
* `Papers.arxiv_2604_07626.shared_offset_subtraction_interchangeable_signal`:
  Theorem "Shared-background subtraction" (Section 4.2, `main.tex:468-486`).
* `Papers.arxiv_2604_07626.distinct_background_subtraction_one_way_only_to_signal`:
  Theorem "Distinct-background subtraction" (Section 4.2, `main.tex:488-507`).
* `Papers.arxiv_2604_07626.same_token_division_interchangeable_exact_one_positive`:
  Theorem "Same-token self-division" (Section 4.3, `main.tex:513-528`).
* `Papers.arxiv_2604_07626.distinct_token_division_one_way_only_to_exact_one_positive`:
  Theorem "Distinct-token self-division" (Section 4.3, `main.tex:530-545`).
* Sharpness results demonstrating the necessity of the distinct-token, nondegeneracy, and
  positivity side conditions (`shared_offset_subtraction_not_interchangeable_of_same_token`,
  `distinct_token_subtraction_interchangeable_of_degenerate`,
  `same_token_division_not_interchangeable_of_zero_mem`).
-/

public section

namespace Papers.arxiv_2604_07626

universe u v

section RewriteFamilies

variable {Token : Type u} {Dim : Type v}

private lemma mem_fst (I : NonemptyInterval ℚ) : I.fst ∈ I :=
  NonemptyInterval.mem_def.mpr ⟨le_rfl, I.fst_le_snd⟩

private lemma mem_snd (I : NonemptyInterval ℚ) : I.snd ∈ I :=
  NonemptyInterval.mem_def.mpr ⟨I.fst_le_snd, le_rfl⟩

/-- Theorem "Same-token cancellation" (Section 4.1, `main.tex:426-441`):
subtracting two occurrences of the same measured token yields an expression interchangeable with
`Expr.exact 0 d`. Holds for any closed rational interval `I` (not requiring nondegeneracy). -/
theorem same_token_subtraction_interchangeable_exact_zero
    (t : Token) (I : NonemptyInterval ℚ) (d : Dim) :
    Interchangeable (.sub (.meas t I d) (.meas t I d)) (.exact 0 d) := by
  rw [interchangeable_exact_iff_singleton]
  ext v
  simp only [mem_enclosure_iff, tokenConsistent_sub_iff, tokenConsistent_meas_iff,
    eval_sub, eval_meas, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, _, rfl⟩
    exact sub_self (σ t)
  · rintro rfl
    exact ⟨fun _ ↦ I.fst, ⟨mem_fst I, mem_fst I⟩, sub_self I.fst⟩

/-- Theorem "Distinct-token cancellation" (Section 4.1, `main.tex:443-460`):
subtracting two occurrences with distinct tokens `t₁ ≠ t₂` on a nondegenerate interval `I`
(`I.fst < I.snd`) is strictly one-way-only to `Expr.exact 0 d`. -/
theorem distinct_token_subtraction_one_way_only_to_exact_zero
    {t₁ t₂ : Token} (ht : t₁ ≠ t₂) (I : NonemptyInterval ℚ) (hI : I.fst < I.snd) (d : Dim) :
    OneWayOnly (.sub (.meas t₁ I d) (.meas t₂ I d)) (.exact 0 d) := by
  classical
  rw [oneWayOnly_iff]
  refine ⟨?_, ?_⟩
  · rw [rewrites_to_exact_iff_mem, mem_enclosure_iff]
    refine ⟨fun _ ↦ I.fst, ?_, ?_⟩
    · rw [tokenConsistent_sub_iff, tokenConsistent_meas_iff, tokenConsistent_meas_iff]
      exact ⟨mem_fst I, mem_fst I⟩
    · simp only [eval_sub, eval_meas, sub_self]
  · intro hrev
    let σ : TokenEnv Token := Function.update (fun _ ↦ I.fst) t₁ I.snd
    have hσ : TokenConsistent σ (.sub (.meas t₁ I d) (.meas t₂ I d)) := by
      rw [tokenConsistent_sub_iff, tokenConsistent_meas_iff, tokenConsistent_meas_iff]
      refine ⟨?_, ?_⟩
      · simp only [σ, Function.update_self]
        exact mem_snd I
      · simp only [σ, Function.update_of_ne ht.symm]
        exact mem_fst I
    have hmem : eval σ (.sub (.meas t₁ I d) (.meas t₂ I d)) ∈ enclosure (.exact 0 d) :=
      (rewritesTo_iff _ _).mp hrev (mem_enclosure_of_eval hσ)
    rw [enclosure_exact, Set.mem_singleton_iff] at hmem
    simp only [eval_sub, eval_meas, σ, Function.update_self, Function.update_of_ne ht.symm] at hmem
    linarith

/-- Theorem "Shared-background subtraction" (Section 4.2, `main.tex:468-486`):
when the same background token `t_b ≠ tₛ` is added and subtracted, the resulting expression is
interchangeable with the signal measurement `Expr.meas tₛ Iₛ d`. -/
theorem shared_offset_subtraction_interchangeable_signal
    {tₛ t_b : Token} (ht : tₛ ≠ t_b) (Iₛ I_b : NonemptyInterval ℚ) (d : Dim) :
    Interchangeable
      (.sub (.add (.meas tₛ Iₛ d) (.meas t_b I_b d)) (.meas t_b I_b d))
      (.meas tₛ Iₛ d) := by
  classical
  rw [interchangeable_iff, enclosure_meas]
  ext v
  simp only [mem_enclosure_iff, tokenConsistent_sub_iff, tokenConsistent_add_iff,
    tokenConsistent_meas_iff, eval_sub, eval_add, eval_meas, SetLike.mem_coe]
  constructor
  · rintro ⟨σ, ⟨⟨hσs, _⟩, _⟩, rfl⟩
    rw [add_sub_cancel_right]
    exact hσs
  · intro hv
    let σ : TokenEnv Token := Function.update (fun _ ↦ I_b.fst) tₛ v
    refine ⟨σ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [σ, Function.update_self]
      exact hv
    · simp only [σ, Function.update_of_ne ht.symm]
      exact mem_fst I_b
    · simp only [σ, Function.update_of_ne ht.symm]
      exact mem_fst I_b
    · simp only [σ, Function.update_self, Function.update_of_ne ht.symm, add_sub_cancel_right]

/-- Theorem "Distinct-background subtraction" (Section 4.2, `main.tex:488-507`):
when two distinct background tokens `t_b₁ ≠ t_b₂` (both distinct from `tₛ`) carry a nondegenerate
background interval `I_b` (`I_b.fst < I_b.snd`), subtracting the second from the signal plus the
first is strictly one-way-only to the signal `Expr.meas tₛ Iₛ d`. -/
theorem distinct_background_subtraction_one_way_only_to_signal
    {tₛ t_b₁ t_b₂ : Token} (hs1 : tₛ ≠ t_b₁) (hs2 : tₛ ≠ t_b₂) (h12 : t_b₁ ≠ t_b₂)
    (Iₛ I_b : NonemptyInterval ℚ) (hIb : I_b.fst < I_b.snd) (d : Dim) :
    OneWayOnly
      (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d))
      (.meas tₛ Iₛ d) := by
  classical
  rw [oneWayOnly_iff]
  refine ⟨?_, ?_⟩
  · rw [rewritesTo_iff, enclosure_meas]
    intro v hv
    rw [SetLike.mem_coe] at hv
    let σ : TokenEnv Token := Function.update (fun _ ↦ I_b.fst) tₛ v
    have hσ : TokenConsistent σ
        (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d)) := by
      rw [tokenConsistent_sub_iff, tokenConsistent_add_iff, tokenConsistent_meas_iff,
        tokenConsistent_meas_iff, tokenConsistent_meas_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [σ, Function.update_self]
        exact hv
      · simp only [σ, Function.update_of_ne hs1.symm]
        exact mem_fst I_b
      · simp only [σ, Function.update_of_ne hs2.symm]
        exact mem_fst I_b
    rw [mem_enclosure_iff]
    refine ⟨σ, hσ, ?_⟩
    simp only [eval_sub, eval_add, eval_meas, σ, Function.update_self,
      Function.update_of_ne hs1.symm, Function.update_of_ne hs2.symm, add_sub_cancel_right]
  · intro hrev
    let σ₀ : TokenEnv Token := Function.update (fun _ ↦ I_b.fst) t_b₁ I_b.snd
    let σ : TokenEnv Token := Function.update σ₀ tₛ Iₛ.snd
    have hσs : σ tₛ = Iₛ.snd := Function.update_self tₛ Iₛ.snd σ₀
    have hσ1 : σ t_b₁ = I_b.snd := by
      simp only [σ, σ₀, Function.update_of_ne hs1.symm, Function.update_self]
    have hσ2 : σ t_b₂ = I_b.fst := by
      simp only [σ, σ₀, Function.update_of_ne hs2.symm, Function.update_of_ne h12.symm]
    have hσ : TokenConsistent σ
        (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d)) := by
      rw [tokenConsistent_sub_iff, tokenConsistent_add_iff, tokenConsistent_meas_iff,
        tokenConsistent_meas_iff, tokenConsistent_meas_iff, hσs, hσ1, hσ2]
      exact ⟨⟨mem_snd Iₛ, mem_snd I_b⟩, mem_fst I_b⟩
    have hmem : eval σ (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d)) ∈
        enclosure (.meas tₛ Iₛ d) :=
      (rewritesTo_iff _ _).mp hrev (mem_enclosure_of_eval hσ)
    rw [enclosure_meas, SetLike.mem_coe, NonemptyInterval.mem_def] at hmem
    simp only [eval_sub, eval_add, eval_meas, hσs, hσ1, hσ2] at hmem
    linarith [hmem.2]

/-- Theorem "Same-token self-division" (Section 4.3, `main.tex:513-528`):
dividing two occurrences of the same measured token over a strictly positive interval
(`0 < I.fst`) yields an expression interchangeable with `Expr.exact 1 d`. -/
theorem same_token_division_interchangeable_exact_one_positive
    (t : Token) (I : NonemptyInterval ℚ) (hpos : 0 < I.fst) (d : Dim) :
    Interchangeable (.div (.meas t I d) (.meas t I d)) (.exact 1 d) := by
  rw [interchangeable_exact_iff_singleton]
  ext v
  simp only [mem_enclosure_iff, tokenConsistent_div_iff, tokenConsistent_meas_iff,
    eval_div, eval_meas, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, ⟨hσ, _⟩, rfl⟩
    have hne : σ t ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos (NonemptyInterval.mem_def.mp hσ).1)
    exact div_self hne
  · rintro rfl
    exact ⟨fun _ ↦ I.fst, ⟨mem_fst I, mem_fst I⟩, div_self (ne_of_gt hpos)⟩

/-- Theorem "Distinct-token self-division" (Section 4.3, `main.tex:530-545`):
dividing two occurrences with distinct tokens `t₁ ≠ t₂` over a strictly positive nondegenerate
interval `I` (`0 < I.fst < I.snd`) is strictly one-way-only to `Expr.exact 1 d`. -/
theorem distinct_token_division_one_way_only_to_exact_one_positive
    {t₁ t₂ : Token} (ht : t₁ ≠ t₂) (I : NonemptyInterval ℚ)
    (hpos : 0 < I.fst) (hI : I.fst < I.snd) (d : Dim) :
    OneWayOnly (.div (.meas t₁ I d) (.meas t₂ I d)) (.exact 1 d) := by
  classical
  rw [oneWayOnly_iff]
  refine ⟨?_, ?_⟩
  · rw [rewrites_to_exact_iff_mem, mem_enclosure_iff]
    refine ⟨fun _ ↦ I.fst, ?_, ?_⟩
    · rw [tokenConsistent_div_iff, tokenConsistent_meas_iff, tokenConsistent_meas_iff]
      exact ⟨mem_fst I, mem_fst I⟩
    · simp only [eval_div, eval_meas, div_self (ne_of_gt hpos)]
  · intro hrev
    let σ : TokenEnv Token := Function.update (fun _ ↦ I.fst) t₁ I.snd
    have hσ : TokenConsistent σ (.div (.meas t₁ I d) (.meas t₂ I d)) := by
      rw [tokenConsistent_div_iff, tokenConsistent_meas_iff, tokenConsistent_meas_iff]
      refine ⟨?_, ?_⟩
      · simp only [σ, Function.update_self]
        exact mem_snd I
      · simp only [σ, Function.update_of_ne ht.symm]
        exact mem_fst I
    have hmem : eval σ (.div (.meas t₁ I d) (.meas t₂ I d)) ∈ enclosure (.exact 1 d) :=
      (rewritesTo_iff _ _).mp hrev (mem_enclosure_of_eval hσ)
    rw [enclosure_exact, Set.mem_singleton_iff] at hmem
    simp only [eval_div, eval_meas, σ, Function.update_self, Function.update_of_ne ht.symm] at hmem
    have heq : I.snd = I.fst := (div_eq_one_iff_eq (ne_of_gt hpos)).mp hmem
    linarith

end RewriteFamilies

section Sharpness

variable {Token : Type u} {Dim : Type v}

/-- Sharpness of the side condition `tₛ ≠ t_b` in `shared_offset_subtraction_interchangeable_signal`
(Section 4.2, proof remark `main.tex:482-484`): if the same token `t` carries both `Iₛ` and `I_b`
with `¬ (Iₛ : Set ℚ) ⊆ (I_b : Set ℚ)`, then token consistency restricts `σ t` to `Iₛ ∩ I_b`, so
interchangeability with `Expr.meas t Iₛ d` fails. -/
theorem shared_offset_subtraction_not_interchangeable_of_same_token
    (t : Token) (Iₛ I_b : NonemptyInterval ℚ) (h : ¬ (Iₛ : Set ℚ) ⊆ (I_b : Set ℚ)) (d : Dim) :
    ¬ Interchangeable
      (.sub (.add (.meas t Iₛ d) (.meas t I_b d)) (.meas t I_b d))
      (.meas t Iₛ d) := by
  intro hinter
  rw [Set.not_subset] at h
  rcases h with ⟨v, hvIs, hvNotIb⟩
  have hvMem : v ∈ enclosure (.meas t Iₛ d) := by
    rw [enclosure_meas]
    exact hvIs
  rw [← (interchangeable_iff _ _).mp hinter, mem_enclosure_iff] at hvMem
  rcases hvMem with ⟨σ, hσ, hval⟩
  rw [tokenConsistent_sub_iff, tokenConsistent_add_iff, tokenConsistent_meas_iff,
    tokenConsistent_meas_iff] at hσ
  simp only [eval_sub, eval_add, eval_meas, add_sub_cancel_right] at hval
  rw [← hval] at hvNotIb
  exact hvNotIb hσ.2

/-- Sharpness of the nondegeneracy hypothesis `I.fst < I.snd` in
`distinct_token_subtraction_one_way_only_to_exact_zero`: on a degenerate point interval
`I.fst = I.snd`, even distinct tokens cancel to an interchangeability with `Expr.exact 0 d`. -/
theorem distinct_token_subtraction_interchangeable_of_degenerate
    (t₁ t₂ : Token) (I : NonemptyInterval ℚ) (hI : I.fst = I.snd) (d : Dim) :
    Interchangeable (.sub (.meas t₁ I d) (.meas t₂ I d)) (.exact 0 d) := by
  rw [interchangeable_exact_iff_singleton]
  ext v
  simp only [mem_enclosure_iff, tokenConsistent_sub_iff, tokenConsistent_meas_iff,
    eval_sub, eval_meas, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
    have h1' : σ t₁ = I.fst := le_antisymm (hI ▸ (NonemptyInterval.mem_def.mp h1).2)
      (NonemptyInterval.mem_def.mp h1).1
    have h2' : σ t₂ = I.fst := le_antisymm (hI ▸ (NonemptyInterval.mem_def.mp h2).2)
      (NonemptyInterval.mem_def.mp h2).1
    rw [h1', h2', sub_self]
  · rintro rfl
    exact ⟨fun _ ↦ I.fst, ⟨mem_fst I, mem_fst I⟩, sub_self I.fst⟩

/-- Sharpness of positivity in `same_token_division_interchangeable_exact_one_positive`
(Section 1.2, `main.tex:229-232`): when `0 ∈ I`, total rational division `0 / 0 = 0` witnesses
`0 ∈ enclosure`, so `Meas(t, I, d) / Meas(t, I, d)` is not interchangeable with `Expr.exact 1 d`. -/
theorem same_token_division_not_interchangeable_of_zero_mem
    (t : Token) (I : NonemptyInterval ℚ) (h0 : (0 : ℚ) ∈ I) (d : Dim) :
    ¬ Interchangeable (.div (.meas t I d) (.meas t I d)) (.exact 1 d) := by
  intro hinter
  rw [interchangeable_exact_iff_singleton] at hinter
  have hmem : (0 : ℚ) ∈ enclosure (.div (.meas t I d) (.meas t I d)) := by
    rw [mem_enclosure_iff]
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · rw [tokenConsistent_div_iff, tokenConsistent_meas_iff]
      exact ⟨h0, h0⟩
    · simp only [eval_div, eval_meas, div_zero]
  rw [hinter, Set.mem_singleton_iff] at hmem
  exact zero_ne_one hmem

end Sharpness

end Papers.arxiv_2604_07626
