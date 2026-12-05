module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28420.IntroAndErrata

import Mathlib.Tactic.FinCases

/-!
# Example `\ref{EjemploAvacio}` (`L262–264`, `L344`) & Strict Containment Counterexample

Formalizes Example `\ref{EjemploAvacio}` (`Strong_arXiv.tex`, lines 262–264 and line 344):

- For `E12 = {(1,1), (1,2), (3,1), (4,1)}`, `intCone E12 = {x | x 0 ≤ 4 * x 1 ∧ x 1 ≤ 2 * x 0}`,
  `gaps (bigSemigroup E12) = {![2, 1]}`, `extraGensSet (bigSemigroup E12) = {![3, 2]} ≠ ∅`,
  and `AddSubmonoid.closure E12 = bigSemigroup E12 \ {![3, 2]} ∈ ST E12` is strictly contained
  in `bigSemigroup E12` — refuting the claim at lines 262–264 that `A = ∅` and no strong
  `C`-semigroup is strictly contained in `R(E12)` (`erratum_exampleAvacio_counterexample`),
  while `ST E12` is finite as stated at line 344 (`example12_finite_strong_semigroups`).

## Source correspondence

- `Strong_arXiv.tex`, Section 4 (`\label{EjemploAvacio}`, lines 262–264) and Section 5 (line 344).

## Formalization Notes

- Verified Lean counterexample (`erratum_exampleAvacio_counterexample`) documenting Erratum #5.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

private def e12Pairs : List (ℕ × ℕ) := [(1, 1), (1, 2), (3, 1), (4, 1)]

/-- Multiplicity set `E12 = {(1, 1), (1, 2), (3, 1), (4, 1)}` of Example `\ref{EjemploAvacio}`
(`Strong_arXiv.tex`, lines 262–264 and line 344). -/
def E12 : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ e12Pairs}

theorem mem_E12_iff (x : Fin 2 → ℕ) :
    x ∈ E12 ↔ (x 0, x 1) ∈ [(1, 1), (1, 2), (3, 1), (4, 1)] := by
  rw [E12, e12Pairs]; rfl

/-- Finiteness of `E12`. -/
theorem finite_E12 : E12.Finite := by
  have hsub : E12 ⊆ (fun p : ℕ × ℕ ↦ ![p.1, p.2]) '' (e12Pairs.toFinset : Set (ℕ × ℕ)) :=
    fun x hx ↦ ⟨(x 0, x 1), List.mem_toFinset.mpr hx, by ext i; fin_cases i <;> rfl⟩
  exact ((e12Pairs.toFinset).finite_toSet.image _).subset hsub

/-- Integer-cone membership characterization for `E12`. -/
theorem mem_intCone_E12_iff (x : Fin 2 → ℕ) :
    x ∈ intCone E12 ↔ x 1 ≤ 2 * x 0 ∧ x 0 ≤ 4 * x 1 := by
  simpa only [one_mul] using mem_intCone_twoRay_iff (r₀ := ![4, 1]) (r₁ := ![1, 2])
    (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 4) (D := 7)
    ((mem_E12_iff _).mpr (by decide)) ((mem_E12_iff _).mpr (by decide)) (by decide)
    (fun e he ↦ by
      rw [mem_E12_iff] at he
      have : ∀ p ∈ [(1, 1), (1, 2), (3, 1), (4, 1)], p.2 ≤ 2 * p.1 ∧ p.1 ≤ 4 * p.2 := by decide
      simpa only [one_mul] using this (e 0, e 1) he)
    (fun y h0 h1 ↦ by
      simp only [one_mul] at h0 h1
      ext i; fin_cases i <;> simp <;> omega) x

private def isR12Bool (p : ℕ × ℕ) : Bool :=
  (p == (0, 0)) || (decide (p.2 ≤ 2 * p.1 ∧ p.1 ≤ 4 * p.2) && !(p == (2, 1)))

/-- Explicit membership characterization for `bigSemigroup E12`. -/
theorem mem_bigSemigroup_E12_iff (x : Fin 2 → ℕ) :
    x ∈ bigSemigroup E12 ↔
      x = 0 ∨ (x 1 ≤ 2 * x 0 ∧ x 0 ≤ 4 * x 1 ∧ x ≠ ![2, 1]) := by
  constructor
  · intro hx
    rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e, he, c, hc, rfl⟩
    · exact Or.inl rfl
    · rw [mem_intCone_E12_iff] at hc; rw [mem_E12_iff] at he; right
      have he_cone : e 1 ≤ 2 * e 0 ∧ e 0 ≤ 4 * e 1 := by
        have : ∀ p ∈ [(1, 1), (1, 2), (3, 1), (4, 1)], p.2 ≤ 2 * p.1 ∧ p.1 ≤ 4 * p.2 := by decide
        exact this (e 0, e 1) he
      refine ⟨by simp; omega, by simp; omega, fun hbad ↦ ?_⟩
      have h0 : e 0 + c 0 = 2 := by simpa using congrFun hbad 0
      have h1 : e 1 + c 1 = 1 := by simpa using congrFun hbad 1
      have hdisj : ∀ p ∈ [(1, 1), (1, 2), (3, 1), (4, 1)], ∀ c0 ≤ 2, ∀ c1 ≤ 1,
          c1 ≤ 2 * c0 → c0 ≤ 4 * c1 → p.1 + c0 = 2 → p.2 + c1 = 1 → False := by decide
      exact hdisj (e 0, e 1) he (c 0) (by omega) (c 1) (by omega) hc.1 hc.2 h0 h1
  · rintro (rfl | ⟨h1, h2, hne⟩)
    · exact (bigSemigroup E12).zero_mem
    · by_cases hx0 : x = 0
      · subst hx0; exact (bigSemigroup E12).zero_mem
      · have hstep : ∃ e ∈ e12Pairs, e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
            x 1 - e.2 ≤ 2 * (x 0 - e.1) ∧ x 0 - e.1 ≤ 4 * (x 1 - e.2) := by
          by_cases hbig : 6 ≤ x 0 + x 1
          · by_cases h11 : 1 ≤ x 0 ∧ 1 ≤ x 1 ∧
                x 1 - 1 ≤ 2 * (x 0 - 1) ∧ x 0 - 1 ≤ 4 * (x 1 - 1)
            · exact ⟨(1, 1), by decide, h11.1, h11.2.1, h11.2.2.1, h11.2.2.2⟩
            · by_cases h12 : 1 ≤ x 0 ∧ 2 ≤ x 1 ∧
                  x 1 - 2 ≤ 2 * (x 0 - 1) ∧ x 0 - 1 ≤ 4 * (x 1 - 2)
              · exact ⟨(1, 2), by decide, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2⟩
              · exact ⟨(4, 1), by decide, by omega, by omega, by omega, by omega⟩
          · have hbox : ∀ a ≤ 5, ∀ b ≤ 5,
                (!(!(a == 0 && b == 0) && b ≤ 2 * a && a ≤ 4 * b && (a, b) ≠ (2, 1)) ||
                  e12Pairs.any (fun e ↦ decide (e.1 ≤ a ∧ e.2 ≤ b ∧
                    b - e.2 ≤ 2 * (a - e.1) ∧ a - e.1 ≤ 4 * (b - e.2)))) = true := by
              decide
            have hb := hbox (x 0) (by omega) (x 1) (by omega)
            have hx_nz : (x 0 == 0 && x 1 == 0) = false := by
              by_cases hxa : x 0 = 0
              · have hxb : x 1 ≠ 0 := fun h ↦ hx0 (by ext i; fin_cases i <;> simp [hxa, h])
                simp [hxa, hxb]
              · simp [hxa]
            have hp21 : (x 0, x 1) ≠ (2, 1) := fun h ↦
              hne (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have hchk : e12Pairs.any (fun e ↦ decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
                x 1 - e.2 ≤ 2 * (x 0 - e.1) ∧ x 0 - e.1 ≤ 4 * (x 1 - e.2))) = true := by
              simpa [hx_nz, h1, h2, hp21] using hb
            exact List.any_eq_true.mp hchk |>.imp fun e he ↦ ⟨he.1, of_decide_eq_true he.2⟩
        obtain ⟨e, heE, _, _, hc1, hc2⟩ := hstep
        refine mem_bigSemigroup_iff.mpr (Or.inr ⟨![e.1, e.2],
          (mem_E12_iff _).mpr (by simpa [e12Pairs] using heE),
          ![x 0 - e.1, x 1 - e.2], (mem_intCone_E12_iff _).mpr ⟨hc1, hc2⟩, ?_⟩)
        ext i; fin_cases i <;> simp <;> omega

private lemma isR12Bool_eq_true_iff (x : Fin 2 → ℕ) :
    isR12Bool (x 0, x 1) = true ↔ x ∈ bigSemigroup E12 := by
  rw [mem_bigSemigroup_E12_iff]
  simp only [isR12Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, decide_eq_true_eq, Prod.ext_iff]
  constructor
  · rintro (h0 | ⟨⟨h1, h2⟩, hne⟩)
    · left; ext i; fin_cases i <;> [exact h0.1; exact h0.2]
    · right; refine ⟨h1, h2, fun h ↦ hne (Prod.ext (congrFun h 0) (congrFun h 1))⟩
  · rintro (rfl | ⟨h1, h2, hne⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · right; exact ⟨⟨h1, h2⟩, fun h ↦ hne (by
        ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])⟩

/-- `E12` is `C(E12)`-incomparable. -/
theorem isIncomparable_E12 : IsIncomparable E12 := by
  refine isIncomparable_iff.mpr ⟨finite_E12, fun e he h0 ↦ ?_, fun e₁ he₁ e₂ he₂ hle ↦ ?_⟩
  · have : ∀ p ∈ e12Pairs, p ≠ (0, 0) := by decide
    exact this (e 0, e 1) he (Prod.ext (congrFun h0 0) (congrFun h0 1))
  · obtain ⟨c, hc, hsum⟩ := leMonoid_iff.mp hle
    rw [mem_intCone_E12_iff] at hc
    have hc1 : e₁ 0 + c 0 = e₂ 0 := by simpa using congrFun hsum 0
    have hc2 : e₁ 1 + c 1 = e₂ 1 := by simpa using congrFun hsum 1
    have hchk : ∀ p₁ ∈ e12Pairs, ∀ p₂ ∈ e12Pairs, p₁.1 ≤ p₂.1 → p₁.2 ≤ p₂.2 →
        p₂.2 - p₁.2 ≤ 2 * (p₂.1 - p₁.1) → p₂.1 - p₁.1 ≤ 4 * (p₂.2 - p₁.2) →
        p₁ = p₂ := by decide
    have hpeq := hchk (e₁ 0, e₁ 1) he₁ (e₂ 0, e₂ 1) he₂ (by omega) (by omega) (by omega) (by omega)
    ext i; fin_cases i <;> [exact congrArg Prod.fst hpeq; exact congrArg Prod.snd hpeq]

private lemma closure_E12_eq :
    (AddSubmonoid.closure E12 : Set (Fin 2 → ℕ)) =
      (bigSemigroup E12 : Set (Fin 2 → ℕ)) \ {![3, 2]} := by
  have hnot_cl : (![3, 2] : Fin 2 → ℕ) ∉ AddSubmonoid.closure E12 := by
    let S := AddSubmonoid.closure E12
    have hall : ∀ y ∈ S, y 0 + y 1 = 0 ∨ y ∈ E12 ∨
        ∃ e₁ ∈ E12, ∃ e₂ ∈ E12, leMonoid S (e₁ + e₂) y := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem z hz => exact Or.inr (Or.inl hz)
      | zero => exact Or.inl rfl
      | add a b ha hb iha ihb =>
        by_cases ha0 : a = 0; · subst ha0; simpa using ihb
        by_cases hb0 : b = 0; · subst hb0; simpa using iha
        rcases iha with ha_sum | haE | ⟨e₁, he₁, e₂, he₂, hle⟩
        · exfalso; exact ha0 (by ext i; fin_cases i <;> simp <;> omega)
        · rcases ihb with hb_sum | hbE | ⟨e₁, he₁, e₂, he₂, hle⟩
          · exfalso; exact hb0 (by ext i; fin_cases i <;> simp <;> omega)
          · exact Or.inr (Or.inr ⟨a, haE, b, hbE, leMonoid_refl _ _⟩)
          · obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp hle
            exact Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, leMonoid_iff.mpr
              ⟨a + c, S.add_mem (AddSubmonoid.subset_closure haE) hcS, by rw [← hc]; abel⟩⟩)
        · obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp hle
          exact Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, leMonoid_iff.mpr
            ⟨c + b, S.add_mem hcS hb, by rw [← add_assoc, hc]⟩⟩)
    intro hmem
    rcases hall ![3, 2] hmem with hsum | hE | ⟨e₁, he₁, e₂, he₂, hle⟩
    · simp at hsum
    · rw [mem_E12_iff] at hE; revert hE; decide
    · obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp hle
      have h0 : e₁ 0 + e₂ 0 ≤ 3 := by have := congrFun hc 0; simp at this; omega
      have h1 : e₁ 1 + e₂ 1 ≤ 2 := by have := congrFun hc 1; simp at this; omega
      have hne32 : ∀ p₁ ∈ e12Pairs, ∀ p₂ ∈ e12Pairs,
          p₁.1 + p₂.1 ≤ 3 → p₁.2 + p₂.2 ≤ 2 →
          (3 - (p₁.1 + p₂.1), 2 - (p₁.2 + p₂.2)) = (1, 0) := by decide
      have hcval := hne32 (e₁ 0, e₁ 1) he₁ (e₂ 0, e₂ 1) he₂ h0 h1
      have hc0 : c 0 = 1 := by
        have := congrFun hc 0; have := congrArg Prod.fst hcval; simp at *; omega
      have hc1 : c 1 = 0 := by
        have := congrFun hc 1; have := congrArg Prod.snd hcval; simp at *; omega
      have hcone := closure_le_intCone E12 hcS
      rw [mem_intCone_E12_iff, hc0, hc1] at hcone
      omega
  ext x; constructor
  · intro hx
    refine ⟨closure_le_bigSemigroup E12 hx, ?_⟩
    rintro rfl; exact hnot_cl hx
  · rintro ⟨hxR, hne32⟩
    have haux : ∀ n : ℕ, ∀ z : Fin 2 → ℕ, z 0 + z 1 = n →
        z ∈ bigSemigroup E12 → z ≠ ![3, 2] → z ∈ AddSubmonoid.closure E12 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hzn hzR hzne
        by_cases hz0 : z = 0
        · subst hz0; exact (AddSubmonoid.closure E12).zero_mem
        · have hz_cone := bigSemigroup_le_intCone E12 hzR
          rw [mem_intCone_E12_iff] at hz_cone
          have hstep : ∃ e ∈ e12Pairs, e.1 ≤ z 0 ∧ e.2 ≤ z 1 ∧
              isR12Bool (z 0 - e.1, z 1 - e.2) = true ∧
              (z 0 - e.1, z 1 - e.2) ≠ (3, 2) := by
            by_cases hbig : 10 ≤ n
            · have hz_ineq : z 1 ≤ 2 * z 0 ∧ z 0 ≤ 4 * z 1 := by
                rcases (mem_bigSemigroup_E12_iff z).mp hzR with rfl | ⟨h1, h2, _⟩
                · exact (hz0 rfl).elim
                · exact ⟨h1, h2⟩
              have hsum : z 0 + z 1 = n := hzn
              have hz_pos : 1 ≤ z 0 ∧ 1 ≤ z 1 := ⟨by omega, by omega⟩
              by_cases h12 : 2 ≤ z 1 ∧ z 1 - 2 ≤ 2 * (z 0 - 1) ∧ z 0 - 1 ≤ 4 * (z 1 - 2)
              · refine ⟨(1, 2), by decide, hz_pos.1, h12.1, ?_, ?_⟩
                · simp only [isR12Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                    beq_eq_false_iff_ne, decide_eq_true_eq]
                  exact Or.inr ⟨⟨h12.2.1, h12.2.2⟩, fun h ↦ by
                    have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                    simp only at hp1 hp2; omega⟩
                · intro h
                  have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                  simp only at hp1 hp2; omega
              · have h12_neg : z 1 ≤ 1 ∨ 4 * (z 1 - 2) < z 0 - 1 ∨ 2 * (z 0 - 1) < z 1 - 2 := by
                  by_contra h; push Not at h
                  exact h12 ⟨by omega, by omega, by omega⟩
                rcases h12_neg with hz1_1 | h_right | h_left
                · have hz1_eq : z 1 = 1 := by omega
                  refine ⟨(4, 1), by decide, by omega, hz_pos.2, ?_, ?_⟩
                  · simp only [isR12Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                      beq_eq_false_iff_ne, decide_eq_true_eq]
                    exact Or.inr ⟨⟨by omega, by omega⟩, fun h ↦ by
                      have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                      simp only at hp1 hp2; omega⟩
                  · intro h
                    have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                    simp only at hp1 hp2; omega
                · by_cases hz73 : z 0 = 7 ∧ z 1 = 3
                  · refine ⟨(1, 1), by decide, hz_pos.1, hz_pos.2, ?_, ?_⟩
                    · simp only [isR12Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                        beq_eq_false_iff_ne, decide_eq_true_eq]
                      exact Or.inr ⟨⟨by omega, by omega⟩, fun h ↦ by
                        have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                        simp only at hp1 hp2; omega⟩
                    · intro h
                      have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                      simp only at hp1 hp2; omega
                  · by_cases hz1_2 : z 1 ≥ 2
                    · have hz0_ge4 : 4 ≤ z 0 := by omega
                      have hz0_ge7 : 7 ≤ z 0 := by omega
                      refine ⟨(4, 1), by decide, hz0_ge4, hz_pos.2, ?_, ?_⟩
                      · simp only [isR12Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                          beq_eq_false_iff_ne, decide_eq_true_eq]
                        exact Or.inr ⟨⟨by omega, by omega⟩, fun h ↦ by
                          have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                          simp only at hp1 hp2; omega⟩
                      · intro h
                        have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h
                        simp only at hp1 hp2
                        omega
                    · exfalso; omega
                · exfalso
                  have : z 1 ≤ 2 * z 0 := hz_ineq.1
                  omega
            · have hbox : ∀ a ≤ 9, ∀ b ≤ 9,
                  (!(isR12Bool (a, b) && !(a == 0 && b == 0) && !((a, b) == (3, 2))) ||
                    e12Pairs.any (fun e ↦ decide (e.1 ≤ a ∧ e.2 ≤ b ∧
                      (a - e.1, b - e.2) ≠ (3, 2)) && isR12Bool (a - e.1, b - e.2))) = true := by
                decide
              have hb := hbox (z 0) (by omega) (z 1) (by omega)
              have hR : isR12Bool (z 0, z 1) = true := (isR12Bool_eq_true_iff z).mpr hzR
              have h0z : (z 0 == 0 && z 1 == 0) = false := by
                by_cases hza : z 0 = 0
                · have hzb : z 1 ≠ 0 := fun h ↦ hz0 (by ext i; fin_cases i <;> simp [hza, h])
                  simp [hza, hzb]
                · simp [hza]
              have h32 : ((z 0, z 1) == (3, 2)) = false := beq_false_of_ne fun h ↦ hzne
                (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
              have hchk : e12Pairs.any (fun e ↦ decide (e.1 ≤ z 0 ∧ e.2 ≤ z 1 ∧
                  (z 0 - e.1, z 1 - e.2) ≠ (3, 2)) && isR12Bool (z 0 - e.1, z 1 - e.2)) = true := by
                simpa [hR, h0z, h32] using hb
              obtain ⟨e, heE, hcond⟩ := List.any_eq_true.mp hchk
              rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨e, heE, hcond.1.1, hcond.1.2.1, hcond.2, hcond.1.2.2⟩
          obtain ⟨e, heE, he1, he2, hrem, hrem32⟩ := hstep
          have he_pos : 1 ≤ e.1 + e.2 := by
            have : ∀ p ∈ e12Pairs, 1 ≤ p.1 + p.2 := by decide
            exact this e heE
          let w : Fin 2 → ℕ := ![z 0 - e.1, z 1 - e.2]
          have hw_sum : w 0 + w 1 < n := by dsimp [w]; omega
          have hwR : w ∈ bigSemigroup E12 := (isR12Bool_eq_true_iff w).mp hrem
          have hw32 : w ≠ ![3, 2] := fun h ↦ hrem32 (Prod.ext (congrFun h 0) (congrFun h 1))
          have hw_cl := ih (w 0 + w 1) hw_sum w rfl hwR hw32
          have hzw : z = ![e.1, e.2] + w := by ext i; fin_cases i <;> simp [w] <;> omega
          rw [hzw]
          exact (AddSubmonoid.closure E12).add_mem
            (AddSubmonoid.subset_closure ((mem_E12_iff _).mpr (by simpa [e12Pairs] using heE)))
            hw_cl
    exact haux (x 0 + x 1) x rfl hxR hne32

/-- Example `\ref{EjemploAvacio}` (`Strong_arXiv.tex`, lines 262–264) counterexample:
for `E12 = {(1,1), (1,2), (3,1), (4,1)}`, `extraGensSet (bigSemigroup E12) = {![3, 2]} ≠ ∅`,
and `AddSubmonoid.closure E12` is a strong `C`-semigroup with multiplicity set `E12` strictly
contained in `bigSemigroup E12` (`AddSubmonoid.closure E12 < bigSemigroup E12`). -/
theorem erratum_exampleAvacio_counterexample :
    IsIncomparable E12 ∧
      gaps (bigSemigroup E12) = {![2, 1]} ∧
      extraGensSet (bigSemigroup E12) = {![3, 2]} ∧
      AddSubmonoid.closure E12 ∈ ST E12 ∧
      AddSubmonoid.closure E12 < bigSemigroup E12 := by
  have hgapsR : gaps (bigSemigroup E12) = {![2, 1]} := by
    rw [gaps_def, intCone_bigSemigroup]
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, mem_intCone_E12_iff, mem_bigSemigroup_E12_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      by_contra hne
      exact hnot (Or.inr ⟨h1, h2, hne⟩)
    · rintro rfl
      refine ⟨by decide, fun h ↦ ?_⟩
      rcases h with h0 | ⟨_, _, hne⟩
      · have := congrFun h0 0; simp at this
      · exact hne rfl
  have hcl_CS : IsCSemigroup (AddSubmonoid.closure E12) := by
    have hfg : (AddSubmonoid.closure E12).FG :=
      AddSubmonoid.isAddFG_iff.mpr ⟨finite_E12.toFinset, by simp⟩
    have hgaps : gaps (AddSubmonoid.closure E12) = {![2, 1], ![3, 2]} := by
      rw [gaps_def, intCone_closure]
      ext x
      rw [Set.mem_sdiff, SetLike.mem_coe, closure_E12_eq, Set.mem_sdiff, SetLike.mem_coe,
        Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxC, hxcl⟩
        by_cases hxR : x ∈ bigSemigroup E12
        · right; by_contra h; exact hxcl ⟨hxR, h⟩
        · left; have := hgapsR ▸ (mem_gaps_iff.mpr ⟨intCone_bigSemigroup ▸ hxC, hxR⟩)
          simpa using this
      · rintro (rfl | rfl)
        · exact ⟨(mem_intCone_E12_iff _).mpr (by decide), fun ⟨hxR, _⟩ ↦ by
            have := (hgapsR ▸ (Set.mem_singleton ![2, 1] : ![2, 1] ∈ ({![2, 1]} : Set (Fin 2 → ℕ))))
            exact (mem_gaps_iff.mp this).2 hxR⟩
        · exact ⟨(mem_intCone_E12_iff _).mpr (by decide), fun ⟨_, h⟩ ↦ h rfl⟩
    exact isCSemigroup_iff.mpr ⟨hfg, hgaps ▸ Set.toFinite {![2, 1], ![3, 2]}⟩
  have hcl_mult : multSet (AddSubmonoid.closure E12) = E12 := by
    ext e; rw [mem_multSet_iff, intCone_closure]; constructor
    · rintro ⟨hecl, he0, hmin⟩
      have hsub := msgSet_subset_of_closure_eq rfl (multSet_subset_msgSet _
        (mem_multSet_iff.mpr ⟨hecl, he0, fun y hy hy0 hle ↦
          hmin y hy hy0 (intCone_closure E12 ▸ hle)⟩))
      exact hsub
    · intro heE
      have he_mem : e ∈ AddSubmonoid.closure E12 := AddSubmonoid.subset_closure heE
      have he0 : e ≠ 0 := (isIncomparable_iff.mp isIncomparable_E12).2.1 e heE
      refine ⟨he_mem, he0, fun y hycl hy0 hye ↦ ?_⟩
      obtain ⟨e', he'E, he'y⟩ := exists_mult_le_of_mem (closure_le_bigSemigroup E12 hycl) hy0
      rw [multSet_bigSemigroup isIncomparable_E12] at he'E
      rw [intCone_bigSemigroup] at he'y
      have := (isIncomparable_iff.mp isIncomparable_E12).2.2 e' he'E e heE (leMonoid_trans he'y hye)
      subst this; exact leMonoid_antisymm hye he'y
  have hcl_msg : msgSet (AddSubmonoid.closure E12) = E12 :=
    Set.Subset.antisymm (msgSet_subset_of_closure_eq rfl) (by
      have hm := multSet_subset_msgSet (AddSubmonoid.closure E12)
      rwa [hcl_mult] at hm)
  have hcl_strong : IsStrong (AddSubmonoid.closure E12) :=
    isStrong_of_msgSet_eq_multSet (isCSemigroup_iff.mp hcl_CS).1 (hcl_msg.trans hcl_mult.symm)
  have hcl_ST : AddSubmonoid.closure E12 ∈ ST E12 :=
    mem_ST_iff.mpr ⟨hcl_CS, hcl_strong, hcl_mult⟩
  have hcl_lt : AddSubmonoid.closure E12 < bigSemigroup E12 := by
    refine lt_of_le_of_ne (closure_le_bigSemigroup E12) fun heq ↦ ?_
    have h32R : ![3, 2] ∈ (bigSemigroup E12 : Set (Fin 2 → ℕ)) :=
      (mem_bigSemigroup_E12_iff _).mpr (Or.inr ⟨by decide, by decide, fun h ↦ by
        have := congrFun h 0; simp at this⟩)
    have h32cl : ![3, 2] ∈ (AddSubmonoid.closure E12 : Set (Fin 2 → ℕ)) := heq.symm ▸ h32R
    rw [closure_E12_eq] at h32cl
    exact h32cl.2 rfl
  have hextraR : extraGensSet (bigSemigroup E12) = {![3, 2]} := by
    have hmsgR : msgSet (bigSemigroup E12) = E12 ∪ {![3, 2]} := by
      have h32R : ![3, 2] ∈ bigSemigroup E12 := (mem_bigSemigroup_E12_iff _).mpr
        (Or.inr ⟨by decide, by decide, fun h ↦ by have := congrFun h 0; simp at this⟩)
      have h32_msg : ![3, 2] ∈ msgSet (bigSemigroup E12) := by
        refine mem_msgSet_of_mem_fin2 ![3, 2] h32R
          (fun h ↦ by have := congrFun h 0; simp at this) ?_
        intro a ha b hb habR hab0 habrem
        have ha' : a ≤ 3 := by simpa using ha
        have hb' : b ≤ 2 := by simpa using hb
        by_contra hne
        have ha_cl : ![a, b] ∈ AddSubmonoid.closure E12 := by
          rw [← SetLike.mem_coe, closure_E12_eq]
          refine ⟨habR, fun heq ↦ hne ?_⟩
          have h0 : a = 3 := by simpa using congrFun heq 0
          have h1 : b = 2 := by simpa using congrFun heq 1
          ext i; fin_cases i <;> [exact h0; exact h1]
        have hb_cl : ![3 - a, 2 - b] ∈ AddSubmonoid.closure E12 := by
          rw [← SetLike.mem_coe, closure_E12_eq]
          refine ⟨habrem, fun heq ↦ hab0 ?_⟩
          have h0 : 3 - a = 3 := by simpa using congrFun heq 0
          have h1 : 2 - b = 2 := by simpa using congrFun heq 1
          ext i; fin_cases i <;> simp <;> omega
        have hsum_cl : ![3, 2] ∈ AddSubmonoid.closure E12 := by
          have : ![3, 2] = ![a, b] + ![3 - a, 2 - b] := by
            ext i; fin_cases i <;> simp <;> omega
          rw [this]; exact (AddSubmonoid.closure E12).add_mem ha_cl hb_cl
        rw [← SetLike.mem_coe, closure_E12_eq] at hsum_cl
        exact hsum_cl.2 rfl
      have hgen_cl : AddSubmonoid.closure (E12 ∪ {![3, 2]}) = bigSemigroup E12 := by
        refine le_antisymm (AddSubmonoid.closure_le.mpr (Set.union_subset
          (AddSubmonoid.subset_closure.trans (SetLike.coe_subset_coe.mpr
            (closure_le_bigSemigroup E12)))
          (Set.singleton_subset_iff.mpr h32R))) fun x hxR ↦ ?_
        by_cases hx32 : x = ![3, 2]
        · subst hx32; exact AddSubmonoid.subset_closure (Or.inr rfl)
        · refine AddSubmonoid.closure_mono Set.subset_union_left ?_
          rw [← SetLike.mem_coe, closure_E12_eq]
          exact ⟨hxR, hx32⟩
      refine Set.Subset.antisymm (msgSet_subset_of_closure_eq hgen_cl) ?_
      rintro x (hxE | rfl)
      · exact (multSet_bigSemigroup isIncomparable_E12 ▸
          multSet_subset_msgSet (bigSemigroup E12)) hxE
      · exact h32_msg
    rw [extraGensSet_def, hmsgR, multSet_bigSemigroup isIncomparable_E12]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hnot⟩ ↦ hx.elim (fun h ↦ (hnot h).elim) id, fun h ↦ ⟨Or.inr h, fun hE ↦ by
      subst h; rw [mem_E12_iff] at hE; revert hE; decide⟩⟩
  exact ⟨isIncomparable_E12, hgapsR, hextraR, hcl_ST, hcl_lt⟩

/-- Line 344 (`Strong_arXiv.tex`): `<E12>` is a `C`-semigroup, hence `ST E12` is finite by
`tfae_finite_semigroups_of_multSet`. -/
theorem example12_finite_strong_semigroups :
    {S : AddSubmonoid (Fin 2 → ℕ) | S.FG ∧ IsStrong S ∧ multSet S = E12}.Finite ∧
      (ST E12).Finite := by
  have hcl_CS : IsCSemigroup (AddSubmonoid.closure E12) :=
    (mem_ST_iff.mp erratum_exampleAvacio_counterexample.2.2.2.1).1
  have hfin := ((tfae_finite_semigroups_of_multSet isIncomparable_E12).out 1 3).mp hcl_CS
  exact ⟨hfin, hfin.subset fun S hS ↦ ⟨(isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).1,
    (mem_ST_iff.mp hS).2.1, (mem_ST_iff.mp hS).2.2⟩⟩

end Papers.arxiv_2606_28420
