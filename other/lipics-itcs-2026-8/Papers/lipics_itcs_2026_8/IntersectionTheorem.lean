module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev and Nikita Gaevoy,
   "Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds",
   lipics-itcs-2026-8, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.8. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_8.Blackboard
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Blackboard Intersection Theorem (Section 3)

This module formalizes Section 3 of the source paper:

* **Lemma 22** (`lemma22_copySimulation`): given a catalytic `RevP`-derivation of size `S` and
  width `w` with `k` catalytic clauses, for any clause `A` we can derive `(k + 1) • {A}` from
  `k • {A}` plus copies of clauses of `φ` in size `poly(S, |A|)` and width `w + width(A)`.
* **Lemma 23** (`lemma23_copySimulation_terminals`): the same construction when the catalytic
  derivation has terminals, ensuring all residual clauses besides `(k + 1) • {A}` are weakenings
  of clauses of `φ`.
* **Theorem 21** (`theorem21_intersection`, `theorem21_intersection_terminals`, and the converse
  embeddings `theorem21_revP_to_inter`, `theorem21_revPT_to_inter`): for any reversible rule set
  `R` admitting efficient weakening, `RevP` is polynomially equivalent to `P ⋏ CatP` (with
  `poly(S)` size and `2 * w` width), and `RevP^T` is polynomially equivalent to `P ⋏ CatP^T`.

## Main results

* `Papers.lipics_itcs_2026_8.lemma22_copySimulation`: Lemma 22.
* `Papers.lipics_itcs_2026_8.lemma23_copySimulation_terminals`: Lemma 23.
* `Papers.lipics_itcs_2026_8.theorem21_intersection`: Main intersection theorem without
  terminals (Theorem 21, part 1).
* `Papers.lipics_itcs_2026_8.theorem21_intersection_terminals`: Main intersection theorem with
  terminals (Theorem 21, part 2).
-/

public section

namespace Papers.lipics_itcs_2026_8

section Helpers

variable {V T : Type*}

/-- Explicit polynomial bounding the `RevP` refutation size in Theorem 21 (without terminals) in
terms of the weakening polynomial `p`. -/
noncomputable def intersectionPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 +
    3 * Polynomial.X ^ 3 * p.comp (2 * Polynomial.X) + Polynomial.X

/-- Explicit polynomial bounding the `RevP^T` refutation size in Theorem 21 (with terminals) in
terms of the weakening polynomial `p`. -/
noncomputable def intersectionTermPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  2 * intersectionPoly p + 3 * Polynomial.X * p.comp (Polynomial.X + 1) + 4 * Polynomial.X + 1

/-- Weaken `M.card` copies of a single clause `A` in parallel to obtain `M.map (· + A) + rem`. -/
private theorem weakenCopiesLeft {ts : TermSystem V T} {R : RuleSet T}
    (hW : AdmitsEfficientWeakening ts R) (A : TClause T) (M : Multiset (TClause T)) :
    ∃ (rem : Multiset (TClause T))
      (d : Derivation R (M.card • {A}) (M.map (· + A) + rem)),
      d.stepSize ts ≤ M.card * hW.poly.eval (clauseSize ts A + multisetSize ts M) ∧
      d.width ts ≤ multisetWidth ts M + clauseWidth ts A := by
  classical
  induction M using Multiset.induction with
  | empty =>
    refine ⟨0, (Derivation.refl 0).cast (by simp) (by simp), ?_, ?_⟩
    · simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le]
    · simp only [Derivation.width_cast, Derivation.width_refl, multisetWidth_zero, Nat.zero_le]
  | cons C M ih =>
    obtain ⟨rem', d', hstep', hwid'⟩ := ih
    obtain ⟨H_C, d_C, hAC, hsize_C, hwid_C⟩ := hW.weaken A C
    have hCA : C + A ∈ H_C := add_comm A C ▸ hAC
    let R_C := H_C.erase (C + A)
    have hHC_eq : {C + A} + R_C = H_C := by
      rw [Multiset.singleton_add, Multiset.cons_erase hCA]
    let d_C' : Derivation R {A} ({C + A} + R_C) := d_C.cast rfl hHC_eq.symm
    let d_comb : Derivation R ((C ::ₘ M).card • {A})
        ((C ::ₘ M).map (· + A) + (R_C + rem')) :=
      (d_C'.parallel d').cast
        (by rw [Multiset.card_cons, succ_nsmul, add_comm])
        (by
          rw [Multiset.map_cons, ← Multiset.singleton_add]
          ac_rfl)
    refine ⟨R_C + rem', d_comb, ?_, ?_⟩
    · have h1 : d_C'.stepSize ts ≤ hW.poly.eval (clauseSize ts A + multisetSize ts (C ::ₘ M)) := by
        have hstepC : d_C.stepSize ts ≤ d_C.size ts := d_C.stepSize_le_size ts
        have hleC : clauseSize ts C ≤ multisetSize ts (C ::ₘ M) :=
          clauseSize_le_multisetSize ts (Multiset.mem_cons_self C M)
        calc d_C'.stepSize ts = d_C.stepSize ts := by simp only [d_C', Derivation.stepSize_cast]
          _ ≤ d_C.size ts := hstepC
          _ ≤ hW.poly.eval (clauseSize ts A + clauseSize ts C) := hsize_C
          _ ≤ hW.poly.eval (clauseSize ts A + multisetSize ts (C ::ₘ M)) :=
            hW.poly.eval_mono (Nat.add_le_add_left hleC _)
      have h2 : d'.stepSize ts ≤
          M.card * hW.poly.eval (clauseSize ts A + multisetSize ts (C ::ₘ M)) := by
        have hleM : multisetSize ts M ≤ multisetSize ts (C ::ₘ M) :=
          multisetSize_le_of_le ts (Multiset.le_cons_self M C)
        exact hstep'.trans (Nat.mul_le_mul_left _ (hW.poly.eval_mono (Nat.add_le_add_left hleM _)))
      have hcomb : d_comb.stepSize ts = d_C'.stepSize ts + d'.stepSize ts := by
        simp only [d_comb, Derivation.stepSize_cast, Derivation.stepSize_parallel]
      rw [hcomb, Multiset.card_cons, Nat.add_mul, one_mul]
      omega
    · have hw1 : d_C'.width ts ≤ multisetWidth ts (C ::ₘ M) + clauseWidth ts A := by
        have hleC : clauseWidth ts C ≤ multisetWidth ts (C ::ₘ M) :=
          clauseWidth_le_multisetWidth ts (Multiset.mem_cons_self C M)
        have hEq : d_C'.width ts = d_C.width ts := by simp only [d_C', Derivation.width_cast]
        rw [hEq]
        rw [clauseWidth_add] at hwid_C
        omega
      have hw2 : d'.width ts ≤ multisetWidth ts (C ::ₘ M) + clauseWidth ts A := by
        have hleM : multisetWidth ts M ≤ multisetWidth ts (C ::ₘ M) :=
          multisetWidth_le_of_le ts (Multiset.le_cons_self M C)
        omega
      have hcomb : d_comb.width ts = max (d_C'.width ts) (d'.width ts) := by
        simp only [d_comb, Derivation.width_cast, Derivation.width_parallel]
      rw [hcomb]
      exact max_le hw1 hw2

/-- Weaken every clause `C` in a multiset `Φ` by `A`, obtaining `Φ.map (· + A) + rem`, where
every residual clause in `rem` is a weakening of some clause in `Φ`. -/
private theorem weakenMultisetRight {ts : TermSystem V T} {R : RuleSet T}
    (hW : AdmitsEfficientWeakening ts R) (A : TClause T) (Φ : Multiset (TClause T)) :
    ∃ (rem : Multiset (TClause T))
      (d : Derivation R Φ (Φ.map (· + A) + rem)),
      d.stepSize ts ≤ Φ.card * hW.poly.eval (multisetSize ts Φ + clauseSize ts A) ∧
      d.width ts ≤ multisetWidth ts Φ + clauseWidth ts A ∧
      ∀ B ∈ rem, ∃ C ∈ Φ, IsWeakening R C B := by
  classical
  induction Φ using Multiset.induction with
  | empty =>
    refine ⟨0, (Derivation.refl 0).cast rfl (by simp), ?_, ?_, by simp⟩
    · simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le]
    · simp only [Derivation.width_cast, Derivation.width_refl, multisetWidth_zero, Nat.zero_le]
  | cons C Φ ih =>
    obtain ⟨rem', d', hstep', hwid', hweak'⟩ := ih
    obtain ⟨H_C, d_C, hCA, hsize_C, hwid_C⟩ := hW.weaken C A
    let R_C := H_C.erase (C + A)
    have hHC_eq : {C + A} + R_C = H_C := by
      rw [Multiset.singleton_add, Multiset.cons_erase hCA]
    let d_C' : Derivation R {C} ({C + A} + R_C) := d_C.cast rfl hHC_eq.symm
    let d_comb : Derivation R (C ::ₘ Φ) ((C ::ₘ Φ).map (· + A) + (R_C + rem')) :=
      (d_C'.parallel d').cast
        (by rw [Multiset.singleton_add])
        (by
          rw [Multiset.map_cons, ← Multiset.singleton_add]
          ac_rfl)
    refine ⟨R_C + rem', d_comb, ?_, ?_, ?_⟩
    · have h1 : d_C'.stepSize ts ≤
          hW.poly.eval (multisetSize ts (C ::ₘ Φ) + clauseSize ts A) := by
        have hstepC : d_C.stepSize ts ≤ d_C.size ts := d_C.stepSize_le_size ts
        have hleC : clauseSize ts C ≤ multisetSize ts (C ::ₘ Φ) :=
          clauseSize_le_multisetSize ts (Multiset.mem_cons_self C Φ)
        calc d_C'.stepSize ts = d_C.stepSize ts := by simp only [d_C', Derivation.stepSize_cast]
          _ ≤ d_C.size ts := hstepC
          _ ≤ hW.poly.eval (clauseSize ts C + clauseSize ts A) := hsize_C
          _ ≤ hW.poly.eval (multisetSize ts (C ::ₘ Φ) + clauseSize ts A) :=
            hW.poly.eval_mono (Nat.add_le_add_right hleC _)
      have h2 : d'.stepSize ts ≤
          Φ.card * hW.poly.eval (multisetSize ts (C ::ₘ Φ) + clauseSize ts A) := by
        have hleΦ : multisetSize ts Φ ≤ multisetSize ts (C ::ₘ Φ) :=
          multisetSize_le_of_le ts (Multiset.le_cons_self Φ C)
        exact hstep'.trans (Nat.mul_le_mul_left _
          (hW.poly.eval_mono (Nat.add_le_add_right hleΦ _)))
      have hcomb : d_comb.stepSize ts = d_C'.stepSize ts + d'.stepSize ts := by
        simp only [d_comb, Derivation.stepSize_cast, Derivation.stepSize_parallel]
      rw [hcomb, Multiset.card_cons, Nat.add_mul, one_mul]
      omega
    · have hw1 : d_C'.width ts ≤ multisetWidth ts (C ::ₘ Φ) + clauseWidth ts A := by
        have hleC : clauseWidth ts C ≤ multisetWidth ts (C ::ₘ Φ) :=
          clauseWidth_le_multisetWidth ts (Multiset.mem_cons_self C Φ)
        have hEq : d_C'.width ts = d_C.width ts := by simp only [d_C', Derivation.width_cast]
        rw [hEq]
        rw [clauseWidth_add] at hwid_C
        omega
      have hw2 : d'.width ts ≤ multisetWidth ts (C ::ₘ Φ) + clauseWidth ts A := by
        have hleΦ : multisetWidth ts Φ ≤ multisetWidth ts (C ::ₘ Φ) :=
          multisetWidth_le_of_le ts (Multiset.le_cons_self Φ C)
        omega
      have hcomb : d_comb.width ts = max (d_C'.width ts) (d'.width ts) := by
        simp only [d_comb, Derivation.width_cast, Derivation.width_parallel]
      rw [hcomb]
      exact max_le hw1 hw2
    · intro B hB
      rcases Multiset.mem_add.mp hB with hB | hB
      · exact ⟨C, Multiset.mem_cons_self C Φ,
          isWeakening_iff.mpr ⟨H_C, ⟨d_C⟩, Multiset.mem_of_mem_erase hB⟩⟩
      · obtain ⟨C', hC', hCB⟩ := hweak' B hB
        exact ⟨C', Multiset.mem_cons_of_mem hC', hCB⟩

end Helpers

/-! ### Lemmas 22 and 23: Catalytic Copy Simulation -/

section CopySimulation

variable {V T : Type*}

/-- Core construction shared by Lemmas 22 and 23. -/
private theorem copySimulationCore {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {D Φ G : Multiset (TClause T)}
    (d : Derivation R (D + Φ) (D + {0} + G)) (A : TClause T) :
    ∃ (G' : Multiset (TClause T))
      (d' : Derivation R (D.card • {A} + Φ) ((D.card + 1) • {A} + G')),
      d'.stepSize ts ≤ 3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        d.size ts * (1 + clauseSize ts A) ∧
      d'.size ts ≤ 3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        2 * d.size ts * (1 + clauseSize ts A) ∧
      d'.width ts ≤ d.width ts + clauseWidth ts A ∧
      ∀ B ∈ G', (∃ g ∈ G, B = g + A) ∨ (∃ C ∈ Φ, IsWeakening R C B) := by
  obtain ⟨Qrem, d₁, hd₁_step, hd₁_wid⟩ := weakenCopiesLeft hW A D
  obtain ⟨Hrem, d₂, hd₂_step, hd₂_wid, hd₂_weak⟩ := weakenMultisetRight hW A Φ
  let d₃ : Derivation R ((D + Φ).map (· + A)) ((D + {0} + G).map (· + A)) :=
    d.weakenClause hW.stable A
  let d₄ : Derivation R (D.map (· + A) + Qrem) (D.card • {A}) :=
    d₁.reverse (fun _ _ => hrev.symm)
  let p12 : Derivation R (D.card • {A} + Φ) ((D + Φ).map (· + A) + (Qrem + Hrem)) :=
    (d₁.parallel d₂).cast rfl (by rw [Multiset.map_add]; ac_rfl)
  let p3 : Derivation R ((D + Φ).map (· + A) + (Qrem + Hrem))
      ((D.map (· + A) + Qrem) + ({A} + G.map (· + A) + Hrem)) :=
    (d₃.addFrame (Qrem + Hrem)).cast rfl (by
      simp only [Multiset.map_add, Multiset.map_singleton, zero_add]
      ac_rfl)
  let p4 : Derivation R ((D.map (· + A) + Qrem) + ({A} + G.map (· + A) + Hrem))
      ((D.card + 1) • {A} + (G.map (· + A) + Hrem)) :=
    (d₄.addFrame ({A} + G.map (· + A) + Hrem)).cast rfl (by
      rw [succ_nsmul]
      ac_rfl)
  let d_all := (p12.append p3).append p4
  have hS_init : multisetSize ts D + multisetSize ts Φ ≤ d.size ts := by
    have := d.multisetSize_init_le_size ts
    rwa [multisetSize_add] at this
  have hD_card : D.card ≤ d.size ts := (card_le_multisetSize ts D).trans (by omega)
  have hΦ_card : Φ.card ≤ d.size ts := (card_le_multisetSize ts Φ).trans (by omega)
  have h1 : d₁.stepSize ts ≤ d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) :=
    hd₁_step.trans (Nat.mul_le_mul hD_card
      (hW.poly.eval_mono (Nat.add_le_add_left (by omega) _)))
  have h2 : d₂.stepSize ts ≤ d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) := by
    have heq : multisetSize ts Φ + clauseSize ts A ≤ clauseSize ts A + d.size ts := by omega
    exact hd₂_step.trans (Nat.mul_le_mul hΦ_card (hW.poly.eval_mono heq))
  have h3 : d₃.stepSize ts ≤ d.size ts * (1 + clauseSize ts A) :=
    (d.stepSize_weakenClause_le ts hW.stable A).trans
      (Nat.mul_le_mul_right _ (d.stepSize_le_size ts))
  have h4 : d₄.stepSize ts = d₁.stepSize ts := d₁.stepSize_reverse ts (fun _ _ => hrev.symm)
  have hall : d_all.stepSize ts =
      d₁.stepSize ts + d₂.stepSize ts + d₃.stepSize ts + d₄.stepSize ts := by
    simp only [d_all, p12, p3, p4, Derivation.stepSize_append, Derivation.stepSize_cast,
      Derivation.stepSize_parallel, Derivation.stepSize_addFrame]
  refine ⟨G.map (· + A) + Hrem, d_all, ?_, ?_, ?_, ?_⟩
  · have h3mul : 3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) =
        d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) := by ring
    omega
  · have hinit : multisetSize ts (D.card • {A} + Φ) ≤ d.size ts * (1 + clauseSize ts A) := by
      rw [multisetSize_add, multisetSize_nsmul, multisetSize_singleton]
      have : D.card * clauseSize ts A ≤ d.size ts * clauseSize ts A :=
        Nat.mul_le_mul_right _ hD_card
      nlinarith
    have h3mul : 3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) =
        d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) := by ring
    have h2mul : 2 * d.size ts * (1 + clauseSize ts A) =
        d.size ts * (1 + clauseSize ts A) + d.size ts * (1 + clauseSize ts A) := by ring
    rw [d_all.size_eq ts]
    omega
  · have hDw : multisetWidth ts D ≤ d.width ts := by
      have := d.multisetWidth_init_le_width ts
      rw [multisetWidth_add] at this
      exact (le_max_left _ _).trans this
    have hΦw : multisetWidth ts Φ ≤ d.width ts := by
      have := d.multisetWidth_init_le_width ts
      rw [multisetWidth_add] at this
      exact (le_max_right _ _).trans this
    have hGw : multisetWidth ts G ≤ d.width ts := by
      have := d.multisetWidth_final_le_width ts
      rw [multisetWidth_add] at this
      exact (le_max_right _ _).trans this
    have hw1 : d₁.width ts ≤ d.width ts + clauseWidth ts A := by omega
    have hw2 : d₂.width ts ≤ d.width ts + clauseWidth ts A := by omega
    have hw3 : d₃.width ts ≤ d.width ts + clauseWidth ts A :=
      d.width_weakenClause_le ts hW.stable A
    have hw4 : d₄.width ts ≤ d.width ts + clauseWidth ts A := by
      simpa [d₄] using hw1
    have hQrem_w : multisetWidth ts Qrem ≤ d.width ts + clauseWidth ts A := by
      have := d₁.multisetWidth_final_le_width ts
      rw [multisetWidth_add] at this
      exact ((le_max_right _ _).trans this).trans hw1
    have hHrem_w : multisetWidth ts Hrem ≤ d.width ts + clauseWidth ts A := by
      have := d₂.multisetWidth_final_le_width ts
      rw [multisetWidth_add] at this
      exact ((le_max_right _ _).trans this).trans hw2
    have hGmap_w : multisetWidth ts (G.map (· + A)) ≤ d.width ts + clauseWidth ts A :=
      (multisetWidth_map_add_le ts G A).trans (Nat.add_le_add_right hGw _)
    have hp12_w : p12.width ts ≤ d.width ts + clauseWidth ts A := by
      simp only [p12, Derivation.width_cast, Derivation.width_parallel]
      exact max_le hw1 hw2
    have hp3_w : p3.width ts ≤ d.width ts + clauseWidth ts A := by
      simp only [p3, Derivation.width_cast, Derivation.width_addFrame, multisetWidth_add]
      exact max_le hw3 (max_le hQrem_w hHrem_w)
    have hp4_w : p4.width ts ≤ d.width ts + clauseWidth ts A := by
      simp only [p4, Derivation.width_cast, Derivation.width_addFrame, multisetWidth_add,
        multisetWidth_singleton]
      exact max_le hw4 (max_le (max_le (Nat.le_add_left _ _) hGmap_w) hHrem_w)
    simp only [d_all, Derivation.width_append]
    exact max_le (max_le hp12_w hp3_w) hp4_w
  · intro B hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hB
      exact .inl ⟨g, hg, rfl⟩
    · exact .inr (hd₂_weak B hB)

/-- **Lemma 22** (Catalytic copy simulation without terminals):
Given a `RevP` derivation from `D + Φ` to `D + {⊥} + G` of size `S` and width `w` (where `D` has
`k` clauses), for any clause `A` there is a `RevP` derivation from `k • {A} + Φ` to a state
containing `(k + 1) • {A}`, of size at most `3 * S * p(|A| + S) + 2 * S * (1 + |A|)` and width at
most `w + width(A)`. -/
theorem lemma22_copySimulation {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {D Φ G : Multiset (TClause T)}
    (d : Derivation R (D + Φ) (D + {0} + G)) (A : TClause T) :
    ∃ (G' : Multiset (TClause T))
      (d' : Derivation R (D.card • {A} + Φ) ((D.card + 1) • {A} + G')),
      d'.size ts ≤ 3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        2 * d.size ts * (1 + clauseSize ts A) ∧
      d'.width ts ≤ d.width ts + clauseWidth ts A := by
  obtain ⟨G', d', -, hsz, hwd, -⟩ := copySimulationCore hrev hW d A
  exact ⟨G', d', hsz, hwd⟩

/-- **Lemma 23** (Catalytic copy simulation with terminals):
Under the hypotheses of Lemma 22, if every clause in `Φ` belongs to `φ` and every clause in `G` is
a weakening of a clause of `φ`, then every residual clause in `G'` is also a weakening of a clause
of `φ`. -/
theorem lemma23_copySimulation_terminals {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {φ : Formula T} {D Φ G : Multiset (TClause T)}
    (hΦ : ∀ C ∈ Φ, C ∈ φ) (hG : ∀ C ∈ G, IsWeakeningOfFormula R φ C)
    (d : Derivation R (D + Φ) (D + {0} + G)) (A : TClause T) :
    ∃ (G' : Multiset (TClause T))
      (d' : Derivation R (D.card • {A} + Φ) ((D.card + 1) • {A} + G')),
      (∀ B ∈ G', IsWeakeningOfFormula R φ B) ∧
      d'.size ts ≤ 3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        2 * d.size ts * (1 + clauseSize ts A) ∧
      d'.width ts ≤ d.width ts + clauseWidth ts A := by
  obtain ⟨G', d', -, hsz, hwd, hres⟩ := copySimulationCore hrev hW d A
  refine ⟨G', d', ?_, hsz, hwd⟩
  intro B hB
  rcases hres B hB with ⟨g, hg, rfl⟩ | ⟨C, hC, hCB⟩
  · exact hW.isWeakeningOfFormula_add (hG g hg) A
  · exact isWeakeningOfFormula_iff.mpr ⟨C, hΦ C hC, hCB⟩

end CopySimulation

/-! ### Theorem 21: Main Intersection Theorem -/

section MainTheorem

variable {V T : Type*}

/-- Iterate `copySimulationCore` `m` times to turn `k • {A} + m • Φ` into
`(k + m) • {A} + garbage`, where `k = D.card`. -/
private theorem iterateCopySimulation {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {D Φ G : Multiset (TClause T)}
    (d : Derivation R (D + Φ) (D + {0} + G)) (A : TClause T) (m : ℕ) :
    ∃ (rem : Multiset (TClause T))
      (d' : Derivation R (D.card • {A} + m • Φ) ((D.card + m) • {A} + rem)),
      d'.stepSize ts ≤ m * (3 * d.size ts * hW.poly.eval (clauseSize ts A + d.size ts) +
        d.size ts * (1 + clauseSize ts A)) ∧
      d'.width ts ≤ d.width ts + clauseWidth ts A := by
  induction m with
  | zero =>
    refine ⟨0, (Derivation.refl (D.card • {A})).cast (by simp) (by simp), by simp, ?_⟩
    simp only [Derivation.width_cast, Derivation.width_refl]
    exact (multisetWidth_nsmul_le ts D.card {A}).trans (by simp)
  | succ m ih =>
    obtain ⟨rem_p, d_prev, hprev_step, hprev_w⟩ := ih
    obtain ⟨rem_s, d_step, hstep_s, -, hstep_w, -⟩ := copySimulationCore hrev hW d A
    let d₁ : Derivation R (D.card • {A} + (m + 1) • Φ)
        ((D.card • {A} + Φ) + (m • {A} + rem_p)) :=
      (d_prev.addFrame Φ).cast
        (by rw [succ_nsmul]; ac_rfl)
        (by
          have hsplit : (D.card + m) • ({A} : Multiset (TClause T)) = D.card • {A} + m • {A} :=
            add_nsmul {A} D.card m
          rw [hsplit]
          ac_rfl)
    let d₂ : Derivation R ((D.card • {A} + Φ) + (m • {A} + rem_p))
        ((D.card + (m + 1)) • {A} + (rem_s + rem_p)) :=
      (d_step.addFrame (m • {A} + rem_p)).cast rfl
        (by
          have hsplit : (D.card + (m + 1)) • ({A} : Multiset (TClause T)) =
              (D.card + 1) • {A} + m • {A} := by
            rw [show D.card + (m + 1) = (D.card + 1) + m by omega, add_nsmul]
          rw [hsplit]
          ac_rfl)
    refine ⟨rem_s + rem_p, d₁.append d₂, ?_, ?_⟩
    · simp only [d₁, d₂, Derivation.stepSize_append, Derivation.stepSize_cast,
        Derivation.stepSize_addFrame]
      rw [Nat.succ_mul]
      omega
    · have hΦw : multisetWidth ts Φ ≤ d.width ts := by
        have := d.multisetWidth_init_le_width ts
        rw [multisetWidth_add] at this
        exact (le_max_right _ _).trans this
      have hprev_rem_w : multisetWidth ts rem_p ≤ d.width ts + clauseWidth ts A := by
        have := d_prev.multisetWidth_final_le_width ts
        rw [multisetWidth_add] at this
        exact ((le_max_right _ _).trans this).trans hprev_w
      have hmA_w : multisetWidth ts (m • {A}) ≤ d.width ts + clauseWidth ts A :=
        (multisetWidth_nsmul_le ts m {A}).trans (by simp)
      simp only [d₁, d₂, Derivation.width_append, Derivation.width_cast, Derivation.width_addFrame,
        multisetWidth_add]
      exact max_le (max_le hprev_w (hΦw.trans (Nat.le_add_right _ _)))
        (max_le hstep_w (max_le hmA_w hprev_rem_w))

/-- Step-by-step simulation of an `(R + Copy)`-derivation in `R` at multiplicity `k = D.card`,
using a catalytic derivation `d_cat` to simulate each `Copy` step. -/
private theorem simulateCopyDeriv {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {D Φ G : Multiset (TClause T)}
    (d_cat : Derivation R (D + Φ) (D + {0} + G))
    {N₀ N_t : Multiset (TClause T)}
    (d_P : Derivation (withCopy R) N₀ N_t) :
    ∃ (c : ℕ) (rem : Multiset (TClause T))
      (d_sim : Derivation R (D.card • N₀ + (c * D.card) • Φ) (D.card • N_t + rem)),
      c ≤ d_P.length ∧
      d_sim.stepSize ts ≤
        D.card * d_P.stepSize ts +
        d_P.length * (D.card *
          (3 * d_cat.size ts * hW.poly.eval (d_P.size ts + d_cat.size ts) +
            d_cat.size ts * (1 + d_P.size ts))) ∧
      d_sim.width ts ≤ max (d_P.width ts) (d_cat.width ts + d_P.width ts) := by
  induction d_P with
  | refl L =>
    refine ⟨0, 0, (Derivation.refl (D.card • L)).cast (by simp) (by simp),
      by simp only [Derivation.length_refl, le_refl],
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le], ?_⟩
    simp only [Derivation.width_cast, Derivation.width_refl]
    exact (multisetWidth_nsmul_le ts D.card L).trans (le_max_left _ _)
  | @step L H F G' K hr hL rest ih =>
    obtain ⟨c_r, rem_r, d_r, hc_r, hstep_r, hwid_r⟩ := ih
    let d_cur : Derivation (withCopy R) L H := Derivation.step F G' K hr hL rest
    have hrest_size_le : rest.size ts ≤ d_cur.size ts := by
      rw [rest.size_eq ts, d_cur.size_eq ts]
      simp only [d_cur, Derivation.stepSize_step]
      rw [hL, multisetSize_add, multisetSize_add]
      omega
    have hrest_wid_le : rest.width ts ≤ d_cur.width ts := by
      simp only [d_cur, Derivation.width_step]
      exact le_max_right _ _
    have hL_wid_le : multisetWidth ts L ≤ d_cur.width ts := by
      simp only [d_cur, Derivation.width_step]
      exact le_max_left _ _
    have hΦ_wid : multisetWidth ts Φ ≤ d_cat.width ts := by
      have := d_cat.multisetWidth_init_le_width ts
      rw [multisetWidth_add] at this
      exact (le_max_right _ _).trans this
    rcases (mem_withCopy_iff).mp hr with hrR | ⟨A, hFG⟩
    · -- Regular rule `(F, G') ∈ R`: apply `D.card` times in parallel
      let d_one : Derivation R (D.card • F) (D.card • G') :=
        ((Derivation.single F G' 0 hrR).cast (by simp) (by simp)).nsmul D.card
      let d_step : Derivation R (D.card • L + (c_r * D.card) • Φ)
          (D.card • (G' + K) + (c_r * D.card) • Φ) :=
        (d_one.addFrame (D.card • K + (c_r * D.card) • Φ)).cast
          (by rw [hL, smul_add, add_assoc])
          (by rw [smul_add, add_assoc])
      let d_comb := d_step.append d_r
      refine ⟨c_r, rem_r, d_comb,
        hc_r.trans (by simp only [Derivation.length_step]; omega), ?_, ?_⟩
      · have hone_step : d_one.stepSize ts =
            D.card * (1 + multisetSize ts F + multisetSize ts G') := by
          simp only [d_one, Derivation.stepSize_nsmul, Derivation.stepSize_cast,
            Derivation.stepSize_single]
        have hstep_comb : d_comb.stepSize ts = d_one.stepSize ts + d_r.stepSize ts := by
          simp only [d_comb, d_step, Derivation.stepSize_append, Derivation.stepSize_cast,
            Derivation.stepSize_addFrame]
        have hpoly_mono : hW.poly.eval (rest.size ts + d_cat.size ts) ≤
            hW.poly.eval (d_cur.size ts + d_cat.size ts) :=
          hW.poly.eval_mono (Nat.add_le_add_right hrest_size_le _)
        have hterm_mono :
            3 * d_cat.size ts * hW.poly.eval (rest.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + rest.size ts) ≤
            3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + d_cur.size ts) := by
          have hm1 : 3 * d_cat.size ts * hW.poly.eval (rest.size ts + d_cat.size ts) ≤
              3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) :=
            Nat.mul_le_mul_left _ hpoly_mono
          have hm2 : d_cat.size ts * (1 + rest.size ts) ≤
              d_cat.size ts * (1 + d_cur.size ts) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hrest_size_le 1)
          omega
        have hlen_mono :
            rest.length * (D.card *
              (3 * d_cat.size ts * hW.poly.eval (rest.size ts + d_cat.size ts) +
                d_cat.size ts * (1 + rest.size ts))) ≤
            (1 + rest.length) * (D.card *
              (3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
                d_cat.size ts * (1 + d_cur.size ts))) :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.mul_le_mul_left _ hterm_mono)
        change d_comb.stepSize ts ≤ D.card * d_cur.stepSize ts +
          d_cur.length * (D.card *
            (3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + d_cur.size ts)))
        rw [hstep_comb, hone_step]
        have hcur_step : d_cur.stepSize ts =
            1 + multisetSize ts F + multisetSize ts G' + rest.stepSize ts :=
          Derivation.stepSize_step ..
        have hcur_len : d_cur.length = 1 + rest.length := Derivation.length_step ..
        have hmul_step : D.card * (1 + multisetSize ts F + multisetSize ts G' + rest.stepSize ts) =
            D.card * (1 + multisetSize ts F + multisetSize ts G') + D.card * rest.stepSize ts :=
          mul_add ..
        rw [hcur_step, hcur_len, hmul_step]
        omega
      · have hFK_w : multisetWidth ts (F + K) ≤ d_cur.width ts := hL ▸ hL_wid_le
        have hF_w : multisetWidth ts F ≤ d_cur.width ts := by
          rw [multisetWidth_add] at hFK_w
          exact (le_max_left _ _).trans hFK_w
        have hG'_w : multisetWidth ts G' ≤ d_cur.width ts := by
          have := rest.multisetWidth_init_le_width ts
          rw [multisetWidth_add] at this
          exact ((le_max_left _ _).trans this).trans hrest_wid_le
        have hK_w : multisetWidth ts K ≤ d_cur.width ts := by
          rw [multisetWidth_add] at hFK_w
          exact (le_max_right _ _).trans hFK_w
        have hone_w : d_one.width ts ≤ d_cur.width ts := by
          refine (Derivation.width_nsmul_le ts D.card _).trans ?_
          rw [Derivation.width_cast, Derivation.width_single_eq, add_zero, add_zero]
          exact max_le hF_w hG'_w
        have hstep_w : d_step.width ts ≤
            max (d_cur.width ts) (d_cat.width ts + d_cur.width ts) := by
          simp only [d_step, Derivation.width_cast, Derivation.width_addFrame, multisetWidth_add]
          refine max_le (hone_w.trans (le_max_left _ _)) (max_le ?_ ?_)
          · exact (multisetWidth_nsmul_le ts D.card K).trans (hK_w.trans (le_max_left _ _))
          · exact (multisetWidth_nsmul_le ts _ Φ).trans
              (hΦ_wid.trans ((Nat.le_add_right _ _).trans (le_max_right _ _)))
        have hr_w : d_r.width ts ≤ max (d_cur.width ts) (d_cat.width ts + d_cur.width ts) := by
          refine hwid_r.trans (max_le (hrest_wid_le.trans (le_max_left _ _)) ?_)
          exact (Nat.add_le_add_left hrest_wid_le _).trans (le_max_right _ _)
        change d_comb.width ts ≤ max (d_cur.width ts) (d_cat.width ts + d_cur.width ts)
        simp only [d_comb, Derivation.width_append]
        exact max_le hstep_w hr_w
    · -- Copy rule `(F, G') = ({A}, {A, A})`: iterate `copySimulationCore` `D.card` times
      have hF_eq : F = {A} := by simpa [copyRule_fst] using congrArg Prod.fst hFG
      have hG'_eq : G' = {A, A} := by simpa [copyRule_snd] using congrArg Prod.snd hFG
      obtain ⟨rem_it, d_it, hit_step, hit_wid⟩ := iterateCopySimulation hrev hW d_cat A D.card
      have htwo : (D.card + D.card) • ({A} : Multiset (TClause T)) = D.card • G' := by
        rw [hG'_eq, show ({A, A} : Multiset (TClause T)) = {A} + {A} from rfl, smul_add, add_nsmul]
      let d_step : Derivation R (D.card • L + ((c_r + 1) * D.card) • Φ)
          ((D.card • (G' + K) + (c_r * D.card) • Φ) + rem_it) :=
        (d_it.addFrame (D.card • K + (c_r * D.card) • Φ)).cast
          (by
            rw [hL, hF_eq, smul_add, show (c_r + 1) * D.card = D.card + c_r * D.card by ring,
              add_nsmul]
            simp only [add_assoc, add_comm, add_left_comm])
          (by
            rw [htwo, smul_add]
            simp only [add_assoc, add_comm])
      let d_tail : Derivation R ((D.card • (G' + K) + (c_r * D.card) • Φ) + rem_it)
          (D.card • H + (rem_it + rem_r)) :=
        (d_r.addFrame rem_it).cast rfl (by ac_rfl)
      let d_comb := d_step.append d_tail
      refine ⟨c_r + 1, rem_it + rem_r, d_comb, by simp only [Derivation.length_step]; omega, ?_, ?_⟩
      · have hA_size : clauseSize ts A ≤ d_cur.size ts := by
          have hmem : A ∈ L := by
            rw [hL, hF_eq]; exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self A))
          exact (clauseSize_le_multisetSize ts hmem).trans (d_cur.multisetSize_init_le_size ts)
        have hit_bound : d_it.stepSize ts ≤
            D.card * (3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + d_cur.size ts)) := by
          refine hit_step.trans (Nat.mul_le_mul_left _ ?_)
          have hm1 : 3 * d_cat.size ts * hW.poly.eval (clauseSize ts A + d_cat.size ts) ≤
              3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) :=
            Nat.mul_le_mul_left _ (hW.poly.eval_mono (Nat.add_le_add_right hA_size _))
          have hm2 : d_cat.size ts * (1 + clauseSize ts A) ≤
              d_cat.size ts * (1 + d_cur.size ts) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hA_size 1)
          omega
        have hterm_mono :
            3 * d_cat.size ts * hW.poly.eval (rest.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + rest.size ts) ≤
            3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + d_cur.size ts) := by
          have hm1 : 3 * d_cat.size ts * hW.poly.eval (rest.size ts + d_cat.size ts) ≤
              3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) :=
            Nat.mul_le_mul_left _ (hW.poly.eval_mono (Nat.add_le_add_right hrest_size_le _))
          have hm2 : d_cat.size ts * (1 + rest.size ts) ≤
              d_cat.size ts * (1 + d_cur.size ts) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hrest_size_le 1)
          omega
        have hstep_comb : d_comb.stepSize ts = d_it.stepSize ts + d_r.stepSize ts := by
          simp only [d_comb, d_step, d_tail, Derivation.stepSize_append, Derivation.stepSize_cast,
            Derivation.stepSize_addFrame]
        have hrest_step_le :
            rest.length * (D.card *
              (3 * d_cat.size ts * hW.poly.eval (rest.size ts + d_cat.size ts) +
                d_cat.size ts * (1 + rest.size ts))) ≤
            rest.length * (D.card *
              (3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
                d_cat.size ts * (1 + d_cur.size ts))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hterm_mono)
        change d_comb.stepSize ts ≤ D.card * d_cur.stepSize ts +
          d_cur.length * (D.card *
            (3 * d_cat.size ts * hW.poly.eval (d_cur.size ts + d_cat.size ts) +
              d_cat.size ts * (1 + d_cur.size ts)))
        rw [hstep_comb]
        have hcur_step : d_cur.stepSize ts =
            1 + multisetSize ts F + multisetSize ts G' + rest.stepSize ts :=
          Derivation.stepSize_step ..
        have hcur_len : d_cur.length = 1 + rest.length := Derivation.length_step ..
        have hmul_step : D.card * (1 + multisetSize ts F + multisetSize ts G' + rest.stepSize ts) =
            D.card * (1 + multisetSize ts F + multisetSize ts G') + D.card * rest.stepSize ts :=
          mul_add ..
        rw [hcur_step, hcur_len, hmul_step, Nat.add_mul, one_mul]
        omega
      · have hA_w : clauseWidth ts A ≤ d_cur.width ts := by
          have hmem : A ∈ L := by
            rw [hL, hF_eq]; exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self A))
          exact (clauseWidth_le_multisetWidth ts hmem).trans hL_wid_le
        have hFK_w : multisetWidth ts (F + K) ≤ d_cur.width ts := hL ▸ hL_wid_le
        have hK_w : multisetWidth ts K ≤ d_cur.width ts := by
          rw [multisetWidth_add] at hFK_w
          exact (le_max_right _ _).trans hFK_w
        have hit_w : d_it.width ts ≤ d_cat.width ts + d_cur.width ts :=
          hit_wid.trans (Nat.add_le_add_left hA_w _)
        have hiter_rem_w : multisetWidth ts rem_it ≤ d_cat.width ts + d_cur.width ts := by
          have := d_it.multisetWidth_final_le_width ts
          rw [multisetWidth_add] at this
          exact ((le_max_right _ _).trans this).trans hit_w
        have hstep_w : d_step.width ts ≤
            max (d_cur.width ts) (d_cat.width ts + d_cur.width ts) := by
          simp only [d_step, Derivation.width_cast, Derivation.width_addFrame, multisetWidth_add]
          refine max_le (hit_w.trans (le_max_right _ _)) (max_le ?_ ?_)
          · exact (multisetWidth_nsmul_le ts D.card K).trans (hK_w.trans (le_max_left _ _))
          · exact (multisetWidth_nsmul_le ts _ Φ).trans
              (hΦ_wid.trans ((Nat.le_add_right _ _).trans (le_max_right _ _)))
        have htail_w : d_tail.width ts ≤
            max (d_cur.width ts) (d_cat.width ts + d_cur.width ts) := by
          simp only [d_tail, Derivation.width_cast, Derivation.width_addFrame]
          refine max_le (hwid_r.trans (max_le (hrest_wid_le.trans (le_max_left _ _))
            ((Nat.add_le_add_left hrest_wid_le _).trans (le_max_right _ _))))
            (hiter_rem_w.trans (le_max_right _ _))
        change d_comb.width ts ≤ max (d_cur.width ts) (d_cat.width ts + d_cur.width ts)
        simp only [d_comb, Derivation.width_append]
        exact max_le hstep_w htail_w

/-- **Theorem 21 (easy direction, without terminals)**: every `RevP` refutation is both a `P`
(`R + Copy`) refutation and a `CatP` refutation of the exact same size and width. -/
theorem theorem21_revP_to_inter {ts : TermSystem V T} {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) :
    ∃ (π_P : Refutation (withCopy R) φ) (π_cat : CatRefutation R φ),
      π_P.size ts = π.size ts ∧ π_P.width ts = π.width ts ∧
      π_cat.size ts = π.size ts ∧ π_cat.width ts = π.width ts :=
  ⟨{ init := π.init
     final := π.final
     init_mem := π.init_mem
     bot_mem := π.bot_mem
     deriv := π.deriv.mono (subset_withCopy R) },
   π.toCatRefutation,
   by rw [Refutation.size_eq, Refutation.size_eq]; exact Derivation.size_mono ts _ _,
   by rw [Refutation.width_eq, Refutation.width_eq]; exact Derivation.width_mono ts _ _,
   π.size_toCatRefutation ts, π.width_toCatRefutation ts⟩

/-- **Theorem 21 (easy direction, with terminals)**: every `RevP^T` refutation is both a `P`
refutation and a `CatP^T` refutation of the exact same size and width. -/
theorem theorem21_revPT_to_inter {ts : TermSystem V T} {R : RuleSet T} {φ : Formula T}
    (π : TermRefutation R φ) :
    ∃ (π_P : Refutation (withCopy R) φ) (π_cat : CatTermRefutation R φ),
      π_P.size ts = π.size ts ∧ π_P.width ts = π.width ts ∧
      π_cat.size ts = π.size ts ∧ π_cat.width ts = π.width ts :=
  ⟨{ init := π.init
     final := {0} + π.terminals
     init_mem := π.init_mem
     bot_mem := Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self 0))
     deriv := π.deriv.mono (subset_withCopy R) },
   π.toCatTermRefutation,
   by rw [Refutation.size_eq, TermRefutation.size_eq]; exact Derivation.size_mono ts _ _,
   by rw [Refutation.width_eq, TermRefutation.width_eq]; exact Derivation.width_mono ts _ _,
   π.size_toCatTermRefutation ts, π.width_toCatTermRefutation ts⟩

/-- **Theorem 21 (main direction, without terminals)**:
Suppose `R` is reversible and admits efficient weakening with polynomial `p`. If a formula `φ` has
both a `P` (`R + Copy`) refutation and a `CatP` refutation of size at most `S` and width at most
`w`, then `φ` has a `RevP` refutation of size at most `(intersectionPoly p).eval S` and width at
most `2 * w`. -/
theorem theorem21_intersection {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {φ : Formula T} {S w : ℕ}
    (π_P : Refutation (withCopy R) φ) (π_cat : CatRefutation R φ)
    (hSP : π_P.size ts ≤ S) (hScat : π_cat.size ts ≤ S)
    (hwP : π_P.width ts ≤ w) (hwcat : π_cat.width ts ≤ w) :
    ∃ π_rev : Refutation R φ,
      π_rev.size ts ≤ (intersectionPoly hW.poly).eval S ∧
      π_rev.width ts ≤ 2 * w := by
  rw [Refutation.size_eq] at hSP
  rw [CatRefutation.size_eq] at hScat
  rw [Refutation.width_eq] at hwP
  rw [CatRefutation.width_eq] at hwcat
  by_cases hk : π_cat.catalyst.card = 0
  · have hD0 : π_cat.catalyst = 0 := Multiset.card_eq_zero.mp hk
    refine ⟨{ init := π_cat.init
              final := {0} + π_cat.extra
              init_mem := π_cat.init_mem
              bot_mem := Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self 0))
              deriv := π_cat.deriv.cast (by rw [hD0, zero_add]) (by rw [hD0, zero_add]) },
      ?_, ?_⟩
    · simp only [Refutation.size_eq, Derivation.size_cast, intersectionPoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    · simp only [Refutation.width_eq, Derivation.width_cast]
      omega
  · obtain ⟨c, rem, d_sim, hc_le, hstep_le, hwid_le⟩ :=
      simulateCopyDeriv hrev hW π_cat.deriv π_P.deriv
    have hbot : (0 : TClause T) ∈ π_cat.catalyst.card • π_P.final + rem := by
      have hmem : (0 : TClause T) ∈ π_cat.catalyst.card • π_P.final := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [hm, succ_nsmul]
        exact Multiset.mem_add.mpr (.inr π_P.bot_mem)
      exact Multiset.mem_add.mpr (.inl hmem)
    refine ⟨{ init := π_cat.catalyst.card • π_P.init + (c * π_cat.catalyst.card) • π_cat.init
              final := π_cat.catalyst.card • π_P.final + rem
              init_mem := fun C hC => by
                rcases Multiset.mem_add.mp hC with h1 | h2
                · exact π_P.init_mem C (Multiset.mem_of_mem_nsmul h1)
                · exact π_cat.init_mem C (Multiset.mem_of_mem_nsmul h2)
              bot_mem := hbot
              deriv := d_sim }, ?_, ?_⟩
    · have hD_le : π_cat.catalyst.card ≤ S := by
        have h1 := card_le_multisetSize ts π_cat.catalyst
        have h2 := π_cat.deriv.multisetSize_init_le_size ts
        rw [multisetSize_add] at h2
        omega
      have hΦ_le : multisetSize ts π_cat.init ≤ S := by
        have h2 := π_cat.deriv.multisetSize_init_le_size ts
        rw [multisetSize_add] at h2
        omega
      have hN₀_le : multisetSize ts π_P.init ≤ S :=
        (π_P.deriv.multisetSize_init_le_size ts).trans hSP
      have hlen_le : π_P.deriv.length ≤ S := (π_P.deriv.length_le_size ts).trans hSP
      have hc_S : c ≤ S := hc_le.trans hlen_le
      have hstepP_le : π_P.deriv.stepSize ts ≤ S := (π_P.deriv.stepSize_le_size ts).trans hSP
      have hinit_bound :
          multisetSize ts
            (π_cat.catalyst.card • π_P.init + (c * π_cat.catalyst.card) • π_cat.init) ≤
          S ^ 2 + S ^ 3 := by
        rw [multisetSize_add, multisetSize_nsmul, multisetSize_nsmul]
        have h1 : π_cat.catalyst.card * multisetSize ts π_P.init ≤ S * S :=
          Nat.mul_le_mul hD_le hN₀_le
        have h2 : c * π_cat.catalyst.card * multisetSize ts π_cat.init ≤ S * S * S :=
          Nat.mul_le_mul (Nat.mul_le_mul hc_S hD_le) hΦ_le
        have : S * S = S ^ 2 := (pow_two S).symm
        have : S * S * S = S ^ 3 := by ring
        omega
      have hpoly_bound : hW.poly.eval (π_P.deriv.size ts + π_cat.deriv.size ts) ≤
          hW.poly.eval (2 * S) :=
        hW.poly.eval_mono (by omega)
      have hstep_bound : d_sim.stepSize ts ≤
          S ^ 2 + S ^ 3 + S ^ 4 + 3 * S ^ 3 * hW.poly.eval (2 * S) := by
        have h1 : π_cat.catalyst.card * π_P.deriv.stepSize ts ≤ S ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul hD_le hstepP_le
        have h2 :
            π_P.deriv.length * (π_cat.catalyst.card *
              (3 * π_cat.deriv.size ts * hW.poly.eval (π_P.deriv.size ts + π_cat.deriv.size ts) +
                π_cat.deriv.size ts * (1 + π_P.deriv.size ts))) ≤
            S * (S * (3 * S * hW.poly.eval (2 * S) + S * (1 + S))) := by
          refine Nat.mul_le_mul hlen_le (Nat.mul_le_mul hD_le ?_)
          have ha : 3 * π_cat.deriv.size ts *
                hW.poly.eval (π_P.deriv.size ts + π_cat.deriv.size ts) ≤
              3 * S * hW.poly.eval (2 * S) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 hScat) hpoly_bound
          have hb : π_cat.deriv.size ts * (1 + π_P.deriv.size ts) ≤ S * (1 + S) :=
            Nat.mul_le_mul hScat (Nat.add_le_add_left hSP 1)
          omega
        have hexpand : S * (S * (3 * S * hW.poly.eval (2 * S) + S * (1 + S))) =
            S ^ 3 + S ^ 4 + 3 * S ^ 3 * hW.poly.eval (2 * S) := by ring
        omega
      rw [Refutation.size_eq, d_sim.size_eq]
      simp only [intersectionPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_comp]
      omega
    · rw [Refutation.width_eq]
      exact hwid_le.trans (max_le (by omega) (by omega))

/-- **Theorem 21 (main direction, with terminals)**:
Suppose `R` is reversible and admits efficient weakening with polynomial `p`. If a formula `φ` has
a `P` (`R + Copy`) refutation and a `CatP^T` refutation of size at most `S` and width at most `w`,
then `φ` has a `RevP^T` refutation of size at most `(intersectionTermPoly p).eval S` and width at
most `2 * w`. -/
theorem theorem21_intersection_terminals {ts : TermSystem V T} {R : RuleSet T}
    (hrev : IsReversible ts R) (hW : AdmitsEfficientWeakening ts R)
    {φ : Formula T} {S w : ℕ}
    (π_P : Refutation (withCopy R) φ) (π_cat : CatTermRefutation R φ)
    (hSP : π_P.size ts ≤ S) (hScat : π_cat.size ts ≤ S)
    (hwP : π_P.width ts ≤ w) (hwcat : π_cat.width ts ≤ w) :
    ∃ π_rev : TermRefutation R φ,
      π_rev.size ts ≤ (intersectionTermPoly hW.poly).eval S ∧
      π_rev.width ts ≤ 2 * w := by
  rw [Refutation.size_eq] at hSP
  rw [CatTermRefutation.size_eq] at hScat
  rw [Refutation.width_eq] at hwP
  rw [CatTermRefutation.width_eq] at hwcat
  by_cases hk : π_cat.catalyst.card = 0
  · have hD0 : π_cat.catalyst = 0 := Multiset.card_eq_zero.mp hk
    refine ⟨{ init := π_cat.init
              terminals := π_cat.terminals
              init_mem := π_cat.init_mem
              terminals_weak := π_cat.terminals_weak
              deriv := π_cat.deriv.cast (by rw [hD0, zero_add]) (by rw [hD0, zero_add]) },
      ?_, ?_⟩
    · simp only [TermRefutation.size_eq, Derivation.size_cast, intersectionTermPoly,
        intersectionPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
    · simp only [TermRefutation.width_eq, Derivation.width_cast]
      omega
  · classical
    obtain ⟨c, rem, d_sim, hc_le, hstep_le, hwid_le⟩ :=
      simulateCopyDeriv hrev hW π_cat.deriv π_P.deriv
    let H₀ := π_cat.catalyst.card • π_P.init + (c * π_cat.catalyst.card) • π_cat.init
    let restFinal := π_P.final.erase 0
    have hfinal_eq : {0} + restFinal = π_P.final := by
      rw [Multiset.singleton_add, Multiset.cons_erase π_P.bot_mem]
    let H_rem := π_cat.catalyst.card • restFinal + rem
    have hsim_end : π_cat.catalyst.card • π_P.final + rem =
        π_cat.catalyst.card • {0} + H_rem := by
      rw [← hfinal_eq, smul_add, add_assoc]
    let d₁ : Derivation R H₀ (π_cat.catalyst.card • {0} + H_rem) :=
      d_sim.cast rfl hsim_end
    obtain ⟨G', d₂, -, hd₂_size, hd₂_wid, hd₂_res⟩ :=
      copySimulationCore hrev hW π_cat.deriv (0 : TClause T)
    let phase1 : Derivation R (H₀ + π_cat.init)
        ((π_cat.catalyst.card • {0} + π_cat.init) + H_rem) :=
      (d₁.addFrame π_cat.init).cast rfl (by ac_rfl)
    let phase2 : Derivation R ((π_cat.catalyst.card • {0} + π_cat.init) + H_rem)
        ((π_cat.catalyst.card • {0} + H_rem) + ({0} + G')) :=
      (d₂.addFrame H_rem).cast rfl (by rw [succ_nsmul]; ac_rfl)
    let phase3 : Derivation R ((π_cat.catalyst.card • {0} + H_rem) + ({0} + G'))
        ({0} + (H₀ + G')) :=
      ((d₁.reverse (fun _ _ => hrev.symm)).addFrame ({0} + G')).cast rfl (by ac_rfl)
    let d_all := (phase1.append phase2).append phase3
    have hH₀_mem : ∀ C ∈ H₀, C ∈ φ := fun C hC => by
      rcases Multiset.mem_add.mp hC with h1 | h2
      · exact π_P.init_mem C (Multiset.mem_of_mem_nsmul h1)
      · exact π_cat.init_mem C (Multiset.mem_of_mem_nsmul h2)
    have hG'_weak : ∀ B ∈ G', IsWeakeningOfFormula R φ B := fun B hB => by
      rcases hd₂_res B hB with ⟨g, hg, rfl⟩ | ⟨C, hC, hCB⟩
      · simpa using π_cat.terminals_weak g hg
      · exact isWeakeningOfFormula_iff.mpr ⟨C, π_cat.init_mem C hC, hCB⟩
    refine ⟨{ init := H₀ + π_cat.init
              terminals := H₀ + G'
              init_mem := fun C hC => by
                rcases Multiset.mem_add.mp hC with h1 | h2
                · exact hH₀_mem C h1
                · exact π_cat.init_mem C h2
              terminals_weak := fun C hC => by
                rcases Multiset.mem_add.mp hC with h1 | h2
                · exact isWeakeningOfFormula_iff.mpr ⟨C, hH₀_mem C h1, IsWeakening.refl R C⟩
                · exact hG'_weak C h2
              deriv := d_all }, ?_, ?_⟩
    · have hD_le : π_cat.catalyst.card ≤ S := by
        have h1 := card_le_multisetSize ts π_cat.catalyst
        have h2 := π_cat.deriv.multisetSize_init_le_size ts
        rw [multisetSize_add] at h2
        omega
      have hΦ_le : multisetSize ts π_cat.init ≤ S := by
        have h2 := π_cat.deriv.multisetSize_init_le_size ts
        rw [multisetSize_add] at h2
        omega
      have hN₀_le : multisetSize ts π_P.init ≤ S :=
        (π_P.deriv.multisetSize_init_le_size ts).trans hSP
      have hlen_le : π_P.deriv.length ≤ S := (π_P.deriv.length_le_size ts).trans hSP
      have hc_S : c ≤ S := hc_le.trans hlen_le
      have hstepP_le : π_P.deriv.stepSize ts ≤ S := (π_P.deriv.stepSize_le_size ts).trans hSP
      have hH₀_size : multisetSize ts H₀ ≤ S ^ 2 + S ^ 3 := by
        simp only [H₀, multisetSize_add, multisetSize_nsmul]
        have h1 : π_cat.catalyst.card * multisetSize ts π_P.init ≤ S * S :=
          Nat.mul_le_mul hD_le hN₀_le
        have h2 : c * π_cat.catalyst.card * multisetSize ts π_cat.init ≤ S * S * S :=
          Nat.mul_le_mul (Nat.mul_le_mul hc_S hD_le) hΦ_le
        have : S * S = S ^ 2 := (pow_two S).symm
        have : S * S * S = S ^ 3 := by ring
        omega
      have hpoly_bound : hW.poly.eval (π_P.deriv.size ts + π_cat.deriv.size ts) ≤
          hW.poly.eval (2 * S) :=
        hW.poly.eval_mono (by omega)
      have hd₁_size : d₁.size ts ≤ (intersectionPoly hW.poly).eval S := by
        have h1 : π_cat.catalyst.card * π_P.deriv.stepSize ts ≤ S ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul hD_le hstepP_le
        have h2 :
            π_P.deriv.length * (π_cat.catalyst.card *
              (3 * π_cat.deriv.size ts * hW.poly.eval (π_P.deriv.size ts + π_cat.deriv.size ts) +
                π_cat.deriv.size ts * (1 + π_P.deriv.size ts))) ≤
            S * (S * (3 * S * hW.poly.eval (2 * S) + S * (1 + S))) := by
          refine Nat.mul_le_mul hlen_le (Nat.mul_le_mul hD_le ?_)
          have ha : 3 * π_cat.deriv.size ts *
                hW.poly.eval (π_P.deriv.size ts + π_cat.deriv.size ts) ≤
              3 * S * hW.poly.eval (2 * S) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 hScat) hpoly_bound
          have hb : π_cat.deriv.size ts * (1 + π_P.deriv.size ts) ≤ S * (1 + S) :=
            Nat.mul_le_mul hScat (Nat.add_le_add_left hSP 1)
          omega
        have hexpand : S * (S * (3 * S * hW.poly.eval (2 * S) + S * (1 + S))) =
            S ^ 3 + S ^ 4 + 3 * S ^ 3 * hW.poly.eval (2 * S) := by ring
        have hEq1 : d₁.size ts = multisetSize ts H₀ + d_sim.stepSize ts := by
          rw [show d₁ = d_sim.cast rfl hsim_end from rfl, Derivation.size_cast, d_sim.size_eq]
        rw [hEq1]
        simp only [intersectionPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_comp]
        omega
      have hd₂_bound : d₂.size ts ≤ 3 * S * hW.poly.eval (S + 1) + 4 * S := by
        have hpoly2 : hW.poly.eval (1 + π_cat.deriv.size ts) ≤ hW.poly.eval (S + 1) :=
          hW.poly.eval_mono (by omega)
        have hmul : 3 * π_cat.deriv.size ts * hW.poly.eval (1 + π_cat.deriv.size ts) ≤
            3 * S * hW.poly.eval (S + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hScat) hpoly2
        have hsz0 : clauseSize ts (0 : TClause T) = 1 := clauseSize_zero ts
        rw [hsz0] at hd₂_size
        omega
      have hall_size : d_all.size ts ≤ 2 * d₁.size ts + d₂.size ts := by
        have hstep_all : d_all.stepSize ts = d₁.stepSize ts + d₂.stepSize ts + d₁.stepSize ts := by
          simp only [d_all, phase1, phase2, phase3, Derivation.stepSize_append,
            Derivation.stepSize_cast, Derivation.stepSize_addFrame, Derivation.stepSize_reverse]
        have hinit_all : multisetSize ts (H₀ + π_cat.init) =
            multisetSize ts H₀ + multisetSize ts π_cat.init := multisetSize_add ts _ _
        have hΦ_le_d₂ : multisetSize ts π_cat.init ≤
            multisetSize ts (π_cat.catalyst.card • {0} + π_cat.init) := by
          rw [multisetSize_add]
          exact Nat.le_add_left _ _
        rw [d_all.size_eq, d₁.size_eq, d₂.size_eq]
        omega
      rw [TermRefutation.size_eq]
      simp only [intersectionTermPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      omega
    · have hd₁_w : d₁.width ts ≤ 2 * w := by
        simp only [d₁, Derivation.width_cast]
        omega
      have hd₂_w : d₂.width ts ≤ 2 * w := by
        have h0 : clauseWidth ts (0 : TClause T) = 0 := clauseWidth_zero ts
        rw [h0] at hd₂_wid
        omega
      have hΦ_w : multisetWidth ts π_cat.init ≤ 2 * w := by
        have := π_cat.deriv.multisetWidth_init_le_width ts
        rw [multisetWidth_add] at this
        have := (le_max_right _ _).trans this
        omega
      have hHrem_w : multisetWidth ts H_rem ≤ 2 * w := by
        have := d₁.multisetWidth_final_le_width ts
        rw [multisetWidth_add] at this
        exact ((le_max_right _ _).trans this).trans hd₁_w
      have hG'_w : multisetWidth ts G' ≤ 2 * w := by
        have := d₂.multisetWidth_final_le_width ts
        rw [multisetWidth_add] at this
        exact ((le_max_right _ _).trans this).trans hd₂_w
      rw [TermRefutation.width_eq]
      simp only [d_all, phase1, phase2, phase3, Derivation.width_append, Derivation.width_cast,
        Derivation.width_addFrame, Derivation.width_reverse, multisetWidth_add,
        multisetWidth_singleton, clauseWidth_zero]
      omega

end MainTheorem

end Papers.lipics_itcs_2026_8
