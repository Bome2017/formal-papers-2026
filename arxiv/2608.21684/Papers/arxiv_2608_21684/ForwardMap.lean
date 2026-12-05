module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jensen Bridges and Michael Waite, "A Bijective Proof of an Unbalanced Wilf-Equivalence",
arXiv:2608.21684v2 (submitted 2026-10-06, updated 2026-10-08),
https://arxiv.org/abs/2608.21684v2. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_21684.SwapMaps

/-!
# Section 3: The Forwards Map

Formalizes in `namespace Papers.arxiv_2608_21684` Section 3 of Jensen Bridges and Michael Waite's
paper *A Bijective Proof of an Unbalanced Wilf-Equivalence* (`arXiv:2608.21684v2`, `main_3_.tex`).

## Main declarations

- **Counterexample witness**: `lemma3_2_part4_counterexample` shows that `ω = 653241`
  (`ofWord [5, 4, 2, 1, 3, 0]`) avoids `3412`, `45321`, and `54312` and satisfies
  `Rightmost32LeftOfLeftmost23`, yet `phi ω h` contains `54312`.
- **Minimal witness and grid region inequalities**: `phiWitnessFirst`, `phiWitnessLast`, and the
  four column-region lemmas `phi_region1_lt`, `phi_region2_lt`, `phi_region3_lt`,
  `phi_region4_lt`.
- **Repaired Lemma 3.2**: `lemma3_2_avoids_perm3412`, `lemma3_2_rightmost32`, `psi_phi_eq`,
  `lemma3_2_leftmost23_gt`, `lemma3_2_separated`, `lemma3_2_avoids_perm45321`,
  `lemma3_2_noTerminal54312`, and `lemma3_2`.
- **Theorem 3.3**: `backwardPsi_forwardPhi_of_invariant`, `forwardPhi_invariant`, `theorem3_3`,
  `backwardPsi_forwardPhi`, and `forwardPhi_injOn`.

## Source correspondence

- `main_3_.tex`, Section 3 (`The forwards map`):
  - Lemma 3.2 (repaired): `lemma3_2_avoids_perm3412`, `lemma3_2_rightmost32`, `psi_phi_eq`,
    `lemma3_2_leftmost23_gt`, `lemma3_2_separated`, `lemma3_2_avoids_perm45321`,
    `lemma3_2_noTerminal54312`, `lemma3_2`.
  - Theorem 3.3: `theorem3_3`, `backwardPsi_forwardPhi`, `forwardPhi_injOn`.
-/

public section

namespace Papers.arxiv_2608_21684

open Equiv (Perm)
open Equiv.Perm

/-! ### 1. Counterexample to literal Lemma 3.2(4) -/

section Counterexample

/-- On `Fin 6`, the permutation `653241` (`ofWord [5, 4, 2, 1, 3, 0]`) avoids `3412`, `45321`, and
`54312` and has every `32`-pair of a `4321` pattern lexicographically left of every `23`-pair of
a `4231` pattern, yet its `phi`-image `654231` contains `54312`. -/
theorem lemma3_2_part4_counterexample :
    let ω : Perm (Fin 6) := ofWord [5, 4, 2, 1, 3, 0] (by decide)
    ω.AvoidsPattern PatternPerm.perm3412 ∧
      ω.AvoidsPattern perm45321 ∧
      ω.AvoidsPattern perm54312 ∧
      Rightmost32LeftOfLeftmost23 ω ∧
      ∃ h : ω.ContainsPattern perm4231,
        (phi ω h).ContainsPattern perm54312 := by
  dsimp only
  let ω : Perm (Fin 6) := ofWord [5, 4, 2, 1, 3, 0] (by decide)
  have hinc : ∀ i j : Fin 6, i < j → ω i < ω j → j = 4 := fun i j hij hval ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact absurd hval (by decide) | rfl
  have h3412 : ω.AvoidsPattern PatternPerm.perm3412 := by
    rw [avoidsPattern_perm3412_iff]
    intro i j k l hij hjk hkl ⟨hklv, _, hijv⟩
    have hj4 := hinc i j hij hijv; have hl4 := hinc k l hkl hklv
    subst hj4; subst hl4; exact absurd (hjk.trans hkl) (lt_irrefl 4)
  have h45321 : ω.AvoidsPattern perm45321 := by
    rw [avoidsPattern_perm45321_iff]
    intro i j k l m hij hjk hkl hlm ⟨_, _, _, hijv⟩
    have hj4 := hinc i j hij hijv; subst hj4
    simp only [Fin.lt_def] at hjk hkl hlm; have hm := m.isLt; omega
  have h54312 : ω.AvoidsPattern perm54312 := by
    rw [avoidsPattern_perm54312_iff]
    intro i j k l m hij hjk hkl hlm ⟨hlmv, hmkv, _, _⟩
    have hm4 := hinc l m hlm hlmv; subst hm4
    have hk2 : k = 2 := Fin.ext (by simp only [Fin.lt_def] at hij hjk hkl hlm; omega)
    rw [hk2] at hmkv; exact absurd hmkv (by decide)
  have h4231_mid_ge : ∀ c d : Fin 6, Is4231Mid ω c d → d = 4 ∧ (2 : Fin 6) ≤ c := by
    intro c d hcd; rw [is4231Mid_def] at hcd
    rcases hcd with ⟨q₁, _, h1c, hcd', _, _, hcdv, _⟩
    have hd4 := hinc c d hcd' hcdv; subst hd4
    refine ⟨rfl, ?_⟩
    by_contra hlt; push Not at hlt
    have hc : c = 0 ∨ c = 1 := by simp only [Fin.lt_def] at hlt; simp only [Fin.ext_iff]; omega
    rcases hc with rfl | rfl
    · exact absurd h1c (Fin.not_lt_zero _)
    · exact absurd hcdv (by decide)
  have hsep : Rightmost32LeftOfLeftmost23 ω := by
    rw [rightmost32LeftOfLeftmost23_def]
    intro a b c d hab hcd; rw [is4321Mid_def] at hab
    rcases hab with ⟨_, p₄, _, hab', hb4, _, hbav, _⟩
    obtain ⟨rfl, hc2⟩ := h4231_mid_ge c d hcd; rw [pairLexLt_iff]
    have ha_le : a ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hcases : a = 3 ∨ a = 4 ∨ a = 5 := by
        simp only [Fin.lt_def] at hgt; have ha6 := a.isLt; simp only [Fin.ext_iff]; omega
      rcases hcases with rfl | rfl | rfl
      · have hb4_eq : b = 4 := Fin.ext (by
          simp only [Fin.lt_def] at hab' hb4; have hp4 := p₄.isLt; omega)
        subst hb4_eq; exact absurd hbav (by decide)
      · simp only [Fin.lt_def] at hab' hb4; have hp4 := p₄.isLt; omega
      · simp only [Fin.lt_def] at hab' hb4; have hp4 := p₄.isLt; omega
    rcases lt_or_eq_of_le ha_le with ha2 | rfl
    · exact Or.inl (lt_of_lt_of_le ha2 hc2)
    · rcases lt_or_eq_of_le hc2 with h2c | rfl
      · exact Or.inl h2c
      · have hb3 : b = 3 := by
          have hb_cases : b = 3 ∨ b = 4 := by
            simp only [Fin.lt_def] at hab' hb4; have hp4 := p₄.isLt; simp only [Fin.ext_iff]; omega
          rcases hb_cases with rfl | rfl
          · rfl
          · exact absurd hbav (by decide)
        rw [hb3]; exact Or.inr ⟨rfl, by decide⟩
  have h4231 : ω.ContainsPattern perm4231 :=
    (containsPattern_perm4231_iff ω).mpr
      ⟨0, 2, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨h3412, h45321, h54312, hsep, h4231, ?_⟩
  have hmid24 : Is4231Mid ω 2 4 :=
    (is4231Mid_def ω 2 4).mpr
      ⟨0, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hleft : leftmost23 ω h4231 = (2, 4) := by
    refine leftmost23_eq_of_isMinimal ω h4231 hmid24 fun c d hcd ↦ ?_
    obtain ⟨rfl, hc2⟩ := h4231_mid_ge c d hcd; rw [pairLexLe_iff]
    rcases lt_or_eq_of_le hc2 with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, le_rfl⟩
  have hl1 : (leftmost23 ω h4231).1 = 2 := congrArg Prod.fst hleft
  have hl2 : (leftmost23 ω h4231).2 = 4 := congrArg Prod.snd hleft
  have hphi0 : phi ω h4231 0 = ω 0 :=
    phi_apply_of_ne ω h4231 (by rw [hl1]; decide) (by rw [hl2]; decide)
  have hphi1 : phi ω h4231 1 = ω 1 :=
    phi_apply_of_ne ω h4231 (by rw [hl1]; decide) (by rw [hl2]; decide)
  have hphi2 : phi ω h4231 2 = ω 4 := by
    have hL := phi_apply_left ω h4231; rw [hl1, hl2] at hL; exact hL
  have hphi3 : phi ω h4231 3 = ω 3 :=
    phi_apply_of_ne ω h4231 (by rw [hl1]; decide) (by rw [hl2]; decide)
  have hphi4 : phi ω h4231 4 = ω 2 := by
    have hR := phi_apply_right ω h4231; rw [hl1, hl2] at hR; exact hR
  rw [containsPattern_perm54312_iff]
  refine ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hphi3, hphi4]; decide
  · rw [hphi4, hphi2]; decide
  · rw [hphi2, hphi1]; decide
  · rw [hphi1, hphi0]; decide

end Counterexample

/-! ### 2. Minimal `4231` witness and region inequalities -/

section MinimalWitnessAndRegions

private def phiWitnessFirstSet {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n ↦
    a < (leftmost23 ω h4231).1 ∧ ω (leftmost23 ω h4231).2 < ω a ∧
      ∃ d : Fin n, (leftmost23 ω h4231).2 < d ∧ ω d < ω (leftmost23 ω h4231).1

private lemma phiWitnessFirstSet_nonempty {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    (phiWitnessFirstSet ω h4231).Nonempty := by
  obtain ⟨a, d, ha2, _, hd3, hd2, _, ha3⟩ :=
    (is4231Mid_def ω (leftmost23 ω h4231).1 (leftmost23 ω h4231).2).mp
      (leftmost23_is4231Mid ω h4231)
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha2, ha3, d, hd3, hd2⟩⟩

/-- Given `ω` containing `4231`, `phiWitnessFirst ω h4231` is the leftmost index `i₁ < i₂` with
`ω i₃ < ω i₁` and `∃ d, i₃ < d ∧ ω d < ω i₂`, where `(i₂, i₃) = leftmost23 ω h4231`. -/
def phiWitnessFirst {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) : Fin n :=
  (phiWitnessFirstSet ω h4231).min' (phiWitnessFirstSet_nonempty ω h4231)

private def phiWitnessLastSet {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) : Finset (Fin n) :=
  Finset.univ.filter fun d : Fin n ↦
    (leftmost23 ω h4231).2 < d ∧ ω d < ω (leftmost23 ω h4231).1

private lemma phiWitnessLastSet_nonempty {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    (phiWitnessLastSet ω h4231).Nonempty := by
  obtain ⟨_, d, _, _, hd3, hd2, _, _⟩ :=
    (is4231Mid_def ω (leftmost23 ω h4231).1 (leftmost23 ω h4231).2).mp
      (leftmost23_is4231Mid ω h4231)
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd3, hd2⟩⟩

/-- Given `ω` containing `4231`, `phiWitnessLast ω h4231` is the leftmost index `i₄ > i₃` with
`ω i₄ < ω i₂`, where `(i₂, i₃) = leftmost23 ω h4231`. -/
def phiWitnessLast {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) : Fin n :=
  (phiWitnessLastSet ω h4231).min' (phiWitnessLastSet_nonempty ω h4231)

private lemma phiWitnessFirst_mem {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    phiWitnessFirst ω h4231 < (leftmost23 ω h4231).1 ∧
      ω (leftmost23 ω h4231).2 < ω (phiWitnessFirst ω h4231) ∧
      ∃ d : Fin n, (leftmost23 ω h4231).2 < d ∧ ω d < ω (leftmost23 ω h4231).1 := by
  have hmem := Finset.min'_mem (phiWitnessFirstSet ω h4231) (phiWitnessFirstSet_nonempty ω h4231)
  dsimp only [phiWitnessFirstSet] at hmem; rw [Finset.mem_filter] at hmem; exact hmem.2

/-- `phiWitnessFirst ω h4231` lies strictly left of `(leftmost23 ω h4231).1`. -/
theorem phiWitnessFirst_lt {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    phiWitnessFirst ω h4231 < (leftmost23 ω h4231).1 :=
  (phiWitnessFirst_mem ω h4231).1

/-- `ω (leftmost23 ω h4231).2 < ω (phiWitnessFirst ω h4231)`. -/
theorem val_lt_phiWitnessFirst {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    ω (leftmost23 ω h4231).2 < ω (phiWitnessFirst ω h4231) :=
  (phiWitnessFirst_mem ω h4231).2.1

/-- `phiWitnessFirst ω h4231` is the leftmost index `< i₂` with value exceeding `ω i₃`. -/
theorem phiWitnessFirst_le {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {a : Fin n}
    (ha1 : a < (leftmost23 ω h4231).1) (ha2 : ω (leftmost23 ω h4231).2 < ω a) :
    phiWitnessFirst ω h4231 ≤ a :=
  Finset.min'_le (phiWitnessFirstSet ω h4231) a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1, ha2, (phiWitnessFirst_mem ω h4231).2.2⟩)

private lemma phiWitnessLast_mem {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    (leftmost23 ω h4231).2 < phiWitnessLast ω h4231 ∧
      ω (phiWitnessLast ω h4231) < ω (leftmost23 ω h4231).1 := by
  have hmem := Finset.min'_mem (phiWitnessLastSet ω h4231) (phiWitnessLastSet_nonempty ω h4231)
  dsimp only [phiWitnessLastSet] at hmem; rw [Finset.mem_filter] at hmem; exact hmem.2

/-- `(leftmost23 ω h4231).2` lies strictly left of `phiWitnessLast ω h4231`. -/
theorem lt_phiWitnessLast {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    (leftmost23 ω h4231).2 < phiWitnessLast ω h4231 :=
  (phiWitnessLast_mem ω h4231).1

/-- `ω (phiWitnessLast ω h4231) < ω (leftmost23 ω h4231).1`. -/
theorem phiWitnessLast_val_lt {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    ω (phiWitnessLast ω h4231) < ω (leftmost23 ω h4231).1 :=
  (phiWitnessLast_mem ω h4231).2

/-- `phiWitnessLast ω h4231` is the leftmost index `> i₃` with value below `ω i₂`. -/
theorem phiWitnessLast_le {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {d : Fin n}
    (hd1 : (leftmost23 ω h4231).2 < d) (hd2 : ω d < ω (leftmost23 ω h4231).1) :
    phiWitnessLast ω h4231 ≤ d :=
  Finset.min'_le (phiWitnessLastSet ω h4231) d
    (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd1, hd2⟩)

/-- Every entry strictly left of `phiWitnessFirst` has value strictly smaller than `ω i₃`. -/
theorem phi_region1_lt {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {k : Fin n}
    (hk : k < phiWitnessFirst ω h4231) :
    ω k < ω (leftmost23 ω h4231).2 := by
  by_contra hge; push Not at hge
  have hk2 := hk.trans (phiWitnessFirst_lt ω h4231)
  have hne := (hk2.trans (leftmost23_lt ω h4231)).ne
  have hgt := lt_of_le_of_ne hge (fun heq ↦ hne (ω.injective heq.symm))
  exact hk.not_ge (phiWitnessFirst_le ω h4231 hk2 hgt)

/-- Assuming `3412`-avoidance, every entry strictly between `phiWitnessFirst` and `i₂` has value
below `ω i₁`, and if its value exceeds `ω i₄` then it also exceeds `ω i₃`. -/
theorem phi_region2_lt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h4231 : ω.ContainsPattern perm4231) {k : Fin n}
    (hk1 : phiWitnessFirst ω h4231 < k) (hk2 : k < (leftmost23 ω h4231).1) :
    ω k < ω (phiWitnessFirst ω h4231) ∧
      (ω (phiWitnessLast ω h4231) < ω k → ω (leftmost23 ω h4231).2 < ω k) := by
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  refine ⟨?_, ?_⟩
  · by_contra hge; push Not at hge
    have hgt := lt_of_le_of_ne hge (fun heq ↦ hk1.ne (ω.injective heq))
    rw [avoidsPattern_perm3412_iff] at h3412
    exact h3412 i₁ k i₂ i₃ hk1 hk2 (leftmost23_lt ω h4231)
      ⟨leftmost23_val_lt ω h4231, val_lt_phiWitnessFirst ω h4231, hgt⟩
  · intro hk4; by_contra hge; push Not at hge
    have hne := (hk2.trans (leftmost23_lt ω h4231)).ne
    have hlt3 := lt_of_le_of_ne hge (fun heq ↦ hne (ω.injective heq))
    have hmid : Is4231Mid ω k i₃ := (is4231Mid_def ω k i₃).mpr
      ⟨i₁, i₄, hk1, hk2.trans (leftmost23_lt ω h4231), lt_phiWitnessLast ω h4231, hk4, hlt3,
        val_lt_phiWitnessFirst ω h4231⟩
    have hle := leftmost23_le ω h4231 hmid; rw [pairLexLe_iff] at hle
    rcases hle with h | ⟨h, _⟩
    · exact hk2.asymm h
    · exact hk2.ne h.symm

/-- Every entry strictly between `i₂` and `i₃` has value either below `ω i₂` or above `ω i₁`. -/
theorem phi_region3_lt {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {k : Fin n}
    (hk1 : (leftmost23 ω h4231).1 < k) (hk2 : k < (leftmost23 ω h4231).2) :
    ω k < ω (leftmost23 ω h4231).1 ∨ ω (phiWitnessFirst ω h4231) < ω k := by
  by_contra hnot; push Not at hnot
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₄ := phiWitnessLast ω h4231
  have h2k := lt_of_le_of_ne hnot.1 (fun heq ↦ hk1.ne (ω.injective heq))
  have hk1v := lt_of_le_of_ne hnot.2
    (fun heq ↦ ((phiWitnessFirst_lt ω h4231).trans hk1).ne (ω.injective heq).symm)
  have hmid : Is4231Mid ω i₂ k := (is4231Mid_def ω i₂ k).mpr
    ⟨i₁, i₄, phiWitnessFirst_lt ω h4231, hk1, hk2.trans (lt_phiWitnessLast ω h4231),
      phiWitnessLast_val_lt ω h4231, h2k, hk1v⟩
  have hle := leftmost23_le ω h4231 hmid; rw [pairLexLe_iff] at hle
  rcases hle with h | ⟨_, h⟩
  · exact lt_irrefl i₂ h
  · exact hk2.not_ge h

/-- Assuming `3412`-avoidance and `Rightmost32LeftOfLeftmost23`, every entry strictly right of `i₃`
other than `phiWitnessLast` has value strictly above `ω i₂`. -/
theorem phi_region4_lt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) {k : Fin n}
    (hk1 : (leftmost23 ω h4231).2 < k) (hk2 : k ≠ phiWitnessLast ω h4231) :
    ω (leftmost23 ω h4231).1 < ω k := by
  by_contra hge; push Not at hge
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  have hki2 := lt_of_le_of_ne hge
    (fun heq ↦ ((leftmost23_lt ω h4231).trans hk1).ne (ω.injective heq).symm)
  rcases lt_or_gt_of_ne hk2 with hlt4 | hgt4
  · exact hlt4.not_ge (phiWitnessLast_le ω h4231 hk1 hki2)
  · rcases lt_or_gt_of_ne (fun heq ↦ hgt4.ne (ω.injective heq).symm) with hk4 | h4k
    · have hmid : Is4321Mid ω i₃ i₄ := (is4321Mid_def ω i₃ i₄).mpr
        ⟨i₁, k, (phiWitnessFirst_lt ω h4231).trans (leftmost23_lt ω h4231),
          lt_phiWitnessLast ω h4231, hgt4, hk4,
          (phiWitnessLast_val_lt ω h4231).trans (leftmost23_val_lt ω h4231),
          val_lt_phiWitnessFirst ω h4231⟩
      have hlt := hsep i₃ i₄ i₂ i₃ hmid (leftmost23_is4231Mid ω h4231)
      rw [pairLexLt_iff] at hlt
      rcases hlt with h | ⟨h, _⟩
      · exact (leftmost23_lt ω h4231).asymm h
      · exact (leftmost23_lt ω h4231).ne h.symm
    · rw [avoidsPattern_perm3412_iff] at h3412
      exact h3412 i₂ i₃ i₄ k (leftmost23_lt ω h4231) (lt_phiWitnessLast ω h4231) hgt4
        ⟨h4k, hki2, leftmost23_val_lt ω h4231⟩

private lemma phiWitness_spec {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) :
    phiWitnessFirst ω h4231 < (leftmost23 ω h4231).1 ∧
      (leftmost23 ω h4231).1 < (leftmost23 ω h4231).2 ∧
      (leftmost23 ω h4231).2 < phiWitnessLast ω h4231 ∧
      ω (leftmost23 ω h4231).2 < ω (phiWitnessFirst ω h4231) ∧
      ω (leftmost23 ω h4231).1 < ω (leftmost23 ω h4231).2 ∧
      ω (phiWitnessLast ω h4231) < ω (leftmost23 ω h4231).1 ∧
      phi ω h4231 (leftmost23 ω h4231).1 = ω (leftmost23 ω h4231).2 ∧
      phi ω h4231 (leftmost23 ω h4231).2 = ω (leftmost23 ω h4231).1 :=
  ⟨phiWitnessFirst_lt ω h4231, leftmost23_lt ω h4231, lt_phiWitnessLast ω h4231,
    val_lt_phiWitnessFirst ω h4231, leftmost23_val_lt ω h4231, phiWitnessLast_val_lt ω h4231,
    phi_apply_left ω h4231, phi_apply_right ω h4231⟩

private lemma phi_ne {n : ℕ} {ω : Perm (Fin n)}
    {h4231 : ω.ContainsPattern perm4231} {k : Fin n}
    (hk : k ≠ (leftmost23 ω h4231).1 ∧ k ≠ (leftmost23 ω h4231).2) :
    phi ω h4231 k = ω k :=
  phi_apply_of_ne ω h4231 hk.1 hk.2

private lemma val_le_witnessFirst_of_lt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx : x < (leftmost23 ω h4231).1) :
    ω x ≤ ω (phiWitnessFirst ω h4231) := by
  rcases lt_trichotomy x (phiWitnessFirst ω h4231) with hlt | rfl | hgt
  · exact ((phi_region1_lt ω h4231 hlt).trans (val_lt_phiWitnessFirst ω h4231)).le
  · exact le_rfl
  · exact (phi_region2_lt ω h3412 h4231 hgt hx).1.le

private lemma region3_val_gt_witnessFirst {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx1 : (leftmost23 ω h4231).1 < x) (hx2 : x < (leftmost23 ω h4231).2)
    (hval : ω (leftmost23 ω h4231).1 < ω x) :
    ω (phiWitnessFirst ω h4231) < ω x :=
  (phi_region3_lt ω h4231 hx1 hx2).resolve_left hval.asymm

private lemma region3_val_lt_leftmost23 {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx1 : (leftmost23 ω h4231).1 < x) (hx2 : x < (leftmost23 ω h4231).2)
    (hval : ω x < ω (leftmost23 ω h4231).2) :
    ω x < ω (leftmost23 ω h4231).1 :=
  (phi_region3_lt ω h4231 hx1 hx2).resolve_right
    (hval.trans (val_lt_phiWitnessFirst ω h4231)).asymm

private lemma eq_witnessLast_of_gt_of_val_lt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx : (leftmost23 ω h4231).2 < x) (hval : ω x < ω (leftmost23 ω h4231).1) :
    x = phiWitnessLast ω h4231 := by
  by_contra hne; exact hval.asymm (phi_region4_lt ω h3412 hsep h4231 hx hne)

private lemma witnessLast_lt_of_gt_of_lt_mid {n : ℕ} (ω : Perm (Fin n))
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) {k : Fin n}
    (hk1 : (leftmost23 ω h4231).2 < k) (hkv : ω (leftmost23 ω h4231).1 < ω k)
    (hk3 : ω k < ω (leftmost23 ω h4231).2) :
    phiWitnessLast ω h4231 < k := by
  rcases lt_trichotomy k (phiWitnessLast ω h4231) with hlt | rfl | hgt
  · have h4k := (phiWitnessLast_val_lt ω h4231).trans hkv
    have hmid : Is4321Mid ω (leftmost23 ω h4231).2 k :=
      (is4321Mid_def ω (leftmost23 ω h4231).2 k).mpr
        ⟨phiWitnessFirst ω h4231, phiWitnessLast ω h4231,
          (phiWitnessFirst_lt ω h4231).trans (leftmost23_lt ω h4231),
          hk1, hlt, h4k, hk3, val_lt_phiWitnessFirst ω h4231⟩
    have hlt2 := hsep _ _ _ _ hmid (leftmost23_is4231Mid ω h4231)
    rw [pairLexLt_iff] at hlt2
    rcases hlt2 with h | ⟨h, _⟩
    · exact absurd h (leftmost23_lt ω h4231).asymm
    · exact absurd h.symm (leftmost23_lt ω h4231).ne
  · exact absurd (phiWitnessLast_val_lt ω h4231) hkv.not_gt
  · exact hgt

private lemma not_val_lt_leftmost23_pair {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) {x y : Fin n}
    (hx : (leftmost23 ω h4231).2 < x) (hxy : x < y)
    (hvx : ω x < ω (leftmost23 ω h4231).1)
    (hvy : ω y < ω (leftmost23 ω h4231).1) : False :=
  hxy.ne ((eq_witnessLast_of_gt_of_val_lt ω h3412 hsep h4231 hx hvx).trans
    (eq_witnessLast_of_gt_of_val_lt ω h3412 hsep h4231 (hx.trans hxy) hvy).symm)

private lemma not_val_inc_lt_leftmost23 {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h4231 : ω.ContainsPattern perm4231) {x y : Fin n}
    (hxy : x < y) (hy2 : y < (leftmost23 ω h4231).1)
    (hvx : ω (leftmost23 ω h4231).2 < ω x) (hvxy : ω x < ω y) : False := by
  rw [avoidsPattern_perm3412_iff] at h3412
  exact h3412 x y (leftmost23 ω h4231).1 (leftmost23 ω h4231).2
    hxy hy2 (leftmost23_lt ω h4231) ⟨leftmost23_val_lt ω h4231, hvx, hvxy⟩

private lemma witnessFirst_lt_of_val_gt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx : ω (phiWitnessFirst ω h4231) < ω x) :
    (leftmost23 ω h4231).1 < x := by
  by_contra hle; push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hx.not_ge (val_le_witnessFirst_of_lt ω h3412 h4231 hlt)
  · exact (val_lt_phiWitnessFirst ω h4231).asymm (hx.trans (leftmost23_val_lt ω h4231))

private lemma not_lt_witnessFirst_of_val_gt {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx : ω (leftmost23 ω h4231).2 < ω x) :
    phiWitnessFirst ω h4231 ≤ x := by
  by_contra hlt; push Not at hlt; exact hx.asymm (phi_region1_lt ω h4231 hlt)

private lemma val_le_witnessLast_of_val_lt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h4231 : ω.ContainsPattern perm4231) {x : Fin n}
    (hx1 : phiWitnessFirst ω h4231 < x) (hx2 : x < (leftmost23 ω h4231).1)
    (hvx : ω x < ω (leftmost23 ω h4231).2) :
    ω x ≤ ω (phiWitnessLast ω h4231) := by
  by_contra hlt; push Not at hlt
  exact hvx.asymm ((phi_region2_lt ω h3412 h4231 hx1 hx2).2 hlt)

private lemma not_pairLexLe_of_fst_lt {n : ℕ} {a b c d : Fin n} (h : c < a) :
    ¬ PairLexLe (a, b) (c, d) := by
  rw [pairLexLe_iff]; rintro (hlt | ⟨heq, _⟩)
  · exact h.asymm hlt
  · exact h.ne heq.symm

private inductive QuadHit {n : ℕ} (i₂ i₃ a b c d : Fin n) : Prop
  | none (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | rA (ha : a = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | rB (hb : b = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | rC (hc : c = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | rD (hd : d = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
  | lD (hd : d = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
  | lC (hc : c = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lCdR (hc : c = i₂) (hd : d = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
  | lB (hb : b = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lBcR (hb : b = i₂) (hc : c = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lBdR (hb : b = i₂) (hd : d = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
  | lA (ha : a = i₂) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lAbR (ha : a = i₂) (hb : b = i₃) (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lAcR (ha : a = i₂) (hc : c = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lAdR (ha : a = i₂) (hd : d = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)

private lemma quadHit_of_lt {n : ℕ} {i₂ i₃ a b c d : Fin n}
    (h23 : i₂ < i₃) (hab : a < b) (hbc : b < c) (hcd : c < d) : QuadHit i₂ i₃ a b c d := by
  by_cases ha2 : a = i₂
  · have hb2 := ha2 ▸ hab.ne'; have hc2 := ha2 ▸ (hab.trans hbc).ne'
    have hd2 := ha2 ▸ (hab.trans (hbc.trans hcd)).ne'
    by_cases hb3 : b = i₃
    · exact .lAbR ha2 hb3 ⟨hc2, hb3 ▸ hbc.ne'⟩ ⟨hd2, hb3 ▸ (hbc.trans hcd).ne'⟩
    · by_cases hc3 : c = i₃
      · exact .lAcR ha2 hc3 ⟨hb2, hb3⟩ ⟨hd2, hc3 ▸ hcd.ne'⟩
      · by_cases hd3 : d = i₃
        · exact .lAdR ha2 hd3 ⟨hb2, hb3⟩ ⟨hc2, hc3⟩
        · exact .lA ha2 ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩
  · by_cases hb2 : b = i₂
    · have ha3 := ((hb2 ▸ hab).trans h23).ne
      have hc2 := hb2 ▸ hbc.ne'; have hd2 := hb2 ▸ (hbc.trans hcd).ne'
      by_cases hc3 : c = i₃
      · exact .lBcR hb2 hc3 ⟨ha2, ha3⟩ ⟨hd2, hc3 ▸ hcd.ne'⟩
      · by_cases hd3 : d = i₃
        · exact .lBdR hb2 hd3 ⟨ha2, ha3⟩ ⟨hc2, hc3⟩
        · exact .lB hb2 ⟨ha2, ha3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩
    · by_cases hc2 : c = i₂
      · have ha3 := ((hab.trans hbc).trans (hc2 ▸ h23)).ne
        have hb3 := (hbc.trans (hc2 ▸ h23)).ne; have hd2 := hc2 ▸ hcd.ne'
        by_cases hd3 : d = i₃
        · exact .lCdR hc2 hd3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩
        · exact .lC hc2 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hd2, hd3⟩
      · by_cases hd2 : d = i₂
        · exact .lD hd2 ⟨ha2, ((hab.trans (hbc.trans hcd)).trans (hd2 ▸ h23)).ne⟩
            ⟨hb2, ((hbc.trans hcd).trans (hd2 ▸ h23)).ne⟩ ⟨hc2, (hcd.trans (hd2 ▸ h23)).ne⟩
        · by_cases ha3 : a = i₃
          · exact .rA ha3 ⟨hb2, ha3 ▸ hab.ne'⟩ ⟨hc2, ha3 ▸ (hab.trans hbc).ne'⟩
              ⟨hd2, ha3 ▸ (hab.trans (hbc.trans hcd)).ne'⟩
          · by_cases hb3 : b = i₃
            · exact .rB hb3 ⟨ha2, ha3⟩ ⟨hc2, hb3 ▸ hbc.ne'⟩ ⟨hd2, hb3 ▸ (hbc.trans hcd).ne'⟩
            · by_cases hc3 : c = i₃
              · exact .rC hc3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hd2, hc3 ▸ hcd.ne'⟩
              · by_cases hd3 : d = i₃
                · exact .rD hd3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩
                · exact .none ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩

private inductive FiveHit {n : ℕ} (i₂ i₃ a b c d e : Fin n) : Prop
  | none (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | rA (ha : a = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | rB (hb : b = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | rC (hc : c = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | rD (hd : d = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | rE (he : e = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lE (he : e = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lD (hd : d = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lDeR (hd : d = i₂) (he : e = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃)
      (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
  | lC (hc : c = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lCdR (hc : c = i₂) (hd : d = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃)
      (hb : b ≠ i₂ ∧ b ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lCeR (hc : c = i₂) (he : e = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃)
      (hb : b ≠ i₂ ∧ b ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lB (hb : b = i₂) (ha : a ≠ i₂ ∧ a ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lBcR (hb : b = i₂) (hc : c = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lBdR (hb : b = i₂) (hd : d = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lBeR (hb : b = i₂) (he : e = i₃) (ha : a ≠ i₂ ∧ a ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)
  | lA (ha : a = i₂) (hb : b ≠ i₂ ∧ b ≠ i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lAbR (ha : a = i₂) (hb : b = i₃) (hc : c ≠ i₂ ∧ c ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lAcR (ha : a = i₂) (hc : c = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hd : d ≠ i₂ ∧ d ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lAdR (ha : a = i₂) (hd : d = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (he : e ≠ i₂ ∧ e ≠ i₃)
  | lAeR (ha : a = i₂) (he : e = i₃) (hb : b ≠ i₂ ∧ b ≠ i₃)
      (hc : c ≠ i₂ ∧ c ≠ i₃) (hd : d ≠ i₂ ∧ d ≠ i₃)

private lemma fiveHit_of_lt {n : ℕ} {i₂ i₃ a b c d e : Fin n}
    (h23 : i₂ < i₃) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    FiveHit i₂ i₃ a b c d e := by
  have hac := hab.trans hbc; have had := hac.trans hcd; have hae := had.trans hde
  have hbd := hbc.trans hcd; have hbe := hbd.trans hde; have hce := hcd.trans hde
  by_cases ha2 : a = i₂
  · have hb2 := ha2 ▸ hab.ne'; have hc2 := ha2 ▸ hac.ne'
    have hd2 := ha2 ▸ had.ne'; have he2 := ha2 ▸ hae.ne'
    by_cases hb3 : b = i₃
    · exact .lAbR ha2 hb3 ⟨hc2, hb3 ▸ hbc.ne'⟩ ⟨hd2, hb3 ▸ hbd.ne'⟩ ⟨he2, hb3 ▸ hbe.ne'⟩
    · by_cases hc3 : c = i₃
      · exact .lAcR ha2 hc3 ⟨hb2, hb3⟩ ⟨hd2, hc3 ▸ hcd.ne'⟩ ⟨he2, hc3 ▸ hce.ne'⟩
      · by_cases hd3 : d = i₃
        · exact .lAdR ha2 hd3 ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨he2, hd3 ▸ hde.ne'⟩
        · by_cases he3 : e = i₃
          · exact .lAeR ha2 he3 ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩
          · exact .lA ha2 ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩ ⟨he2, he3⟩
  · by_cases hb2 : b = i₂
    · have ha3 := ((hb2 ▸ hab).trans h23).ne; have hc2 := hb2 ▸ hbc.ne'
      have hd2 := hb2 ▸ hbd.ne'; have he2 := hb2 ▸ hbe.ne'
      by_cases hc3 : c = i₃
      · exact .lBcR hb2 hc3 ⟨ha2, ha3⟩ ⟨hd2, hc3 ▸ hcd.ne'⟩ ⟨he2, hc3 ▸ hce.ne'⟩
      · by_cases hd3 : d = i₃
        · exact .lBdR hb2 hd3 ⟨ha2, ha3⟩ ⟨hc2, hc3⟩ ⟨he2, hd3 ▸ hde.ne'⟩
        · by_cases he3 : e = i₃
          · exact .lBeR hb2 he3 ⟨ha2, ha3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩
          · exact .lB hb2 ⟨ha2, ha3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩ ⟨he2, he3⟩
    · by_cases hc2 : c = i₂
      · have ha3 := (hac.trans (hc2 ▸ h23)).ne; have hb3 := (hbc.trans (hc2 ▸ h23)).ne
        have hd2 := hc2 ▸ hcd.ne'; have he2 := hc2 ▸ hce.ne'
        by_cases hd3 : d = i₃
        · exact .lCdR hc2 hd3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨he2, hd3 ▸ hde.ne'⟩
        · by_cases he3 : e = i₃
          · exact .lCeR hc2 he3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hd2, hd3⟩
          · exact .lC hc2 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hd2, hd3⟩ ⟨he2, he3⟩
      · by_cases hd2 : d = i₂
        · have ha3 := (had.trans (hd2 ▸ h23)).ne; have hb3 := (hbd.trans (hd2 ▸ h23)).ne
          have hc3 := (hcd.trans (hd2 ▸ h23)).ne; have he2 := hd2 ▸ hde.ne'
          by_cases he3 : e = i₃
          · exact .lDeR hd2 he3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩
          · exact .lD hd2 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨he2, he3⟩
        · by_cases he2 : e = i₂
          · exact .lE he2 ⟨ha2, (hae.trans (he2 ▸ h23)).ne⟩ ⟨hb2, (hbe.trans (he2 ▸ h23)).ne⟩
              ⟨hc2, (hce.trans (he2 ▸ h23)).ne⟩ ⟨hd2, (hde.trans (he2 ▸ h23)).ne⟩
          · by_cases ha3 : a = i₃
            · exact .rA ha3 ⟨hb2, ha3 ▸ hab.ne'⟩ ⟨hc2, ha3 ▸ hac.ne'⟩
                ⟨hd2, ha3 ▸ had.ne'⟩ ⟨he2, ha3 ▸ hae.ne'⟩
            · by_cases hb3 : b = i₃
              · exact .rB hb3 ⟨ha2, ha3⟩ ⟨hc2, hb3 ▸ hbc.ne'⟩
                  ⟨hd2, hb3 ▸ hbd.ne'⟩ ⟨he2, hb3 ▸ hbe.ne'⟩
              · by_cases hc3 : c = i₃
                · exact .rC hc3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩
                    ⟨hd2, hc3 ▸ hcd.ne'⟩ ⟨he2, hc3 ▸ hce.ne'⟩
                · by_cases hd3 : d = i₃
                  · exact .rD hd3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨he2, hd3 ▸ hde.ne'⟩
                  · by_cases he3 : e = i₃
                    · exact .rE he3 ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩
                    · exact .none ⟨ha2, ha3⟩ ⟨hb2, hb3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩ ⟨he2, he3⟩

end MinimalWitnessAndRegions

/-! ### 3. Repaired Lemma 3.2 -/

section RepairedLemma32

/-- Assuming `3412`-avoidance, `45321`-avoidance, and `Rightmost32LeftOfLeftmost23`, the
single-step image `phi ω h4231` avoids `3412`. -/
theorem lemma3_2_avoids_perm3412 {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) :
    (phi ω h4231).AvoidsPattern PatternPerm.perm3412 := by
  rw [avoidsPattern_perm3412_iff]
  intro a b c d hab hbc hcd ⟨hcdv, hdav, habv⟩
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  obtain ⟨h12, h23, h34, h31v, h23v, h42v, hphiL, hphiR⟩ := phiWitness_spec ω h4231
  have h3412' := h3412; rw [avoidsPattern_perm3412_iff] at h3412'
  rw [avoidsPattern_perm45321_iff] at h45321
  cases quadHit_of_lt h23 hab hbc hcd with
  | none ha hb hc hd =>
    simp only [phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hcdv hdav habv
    exact h3412' a b c d hab hbc hcd ⟨hcdv, hdav, habv⟩
  | rA ha hb hc hd =>
    subst ha; simp only [hphiR, phi_ne hb, phi_ne hc, phi_ne hd] at hcdv hdav habv
    exact h3412' i₂ b c d (h23.trans hab) hbc hcd ⟨hcdv, hdav, habv⟩
  | rB hb ha hc hd =>
    subst hb; simp only [hphiR, phi_ne ha, phi_ne hc, phi_ne hd] at hcdv hdav habv
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hbc hcd
      ((hcdv.trans hdav).trans habv) (hdav.trans habv)
  | rC hc ha hb hd =>
    subst hc; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hd] at hcdv hdav habv
    rcases lt_or_gt_of_ne hb.1 with hb2 | hb2
    · exact h3412' a b i₂ d hab hb2 (h23.trans hcd) ⟨hcdv, hdav, habv⟩
    · have h1b := region3_val_gt_witnessFirst ω h4231 hb2 hbc ((hcdv.trans hdav).trans habv)
      rcases lt_or_gt_of_ne (fun heq ↦ hcd.ne (ω.injective heq).symm) with hd3v | h3dv
      · have h4d := witnessLast_lt_of_gt_of_lt_mid ω hsep h4231 hcd hcdv hd3v
        exact h3412' a b i₄ d hab (hbc.trans h34) h4d ⟨h42v.trans hcdv, hdav, habv⟩
      · rcases lt_trichotomy a i₁ with ha1 | rfl | ha1
        · exact absurd (h3dv.trans hdav) (phi_region1_lt ω h4231 ha1).not_gt
        · exact h3412' i₁ b i₃ d (h12.trans hb2) hbc hcd ⟨h3dv, hdav, h1b⟩
        · rcases lt_or_gt_of_ne ha.1 with ha2 | ha2
          · exact h3412' i₁ b i₃ d (h12.trans hb2) hbc hcd
              ⟨h3dv, hdav.trans (phi_region2_lt ω h3412 h4231 ha1 ha2).1, h1b⟩
          · exact h3412' a b i₃ d hab hbc hcd ⟨h3dv, hdav, habv⟩
  | rD hd ha hb hc =>
    subst hd; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc] at hcdv hdav habv
    rcases lt_or_gt_of_ne hc.1 with hc2 | hc2
    · exact h3412' a b c i₂ hab hbc hc2 ⟨hcdv, hdav, habv⟩
    · rcases lt_or_gt_of_ne hb.1 with hb2 | hb2
      · rcases lt_or_gt_of_ne (fun heq ↦ (hcd.trans h34).ne (ω.injective heq)) with hc4 | h4c
        · exact h3412' a b c i₄ hab hbc (hcd.trans h34) ⟨hc4, h42v.trans hdav, habv⟩
        · exact h45321 a b i₂ c i₄ hab hb2 hc2 (hcd.trans h34) ⟨h4c, hcdv, hdav, habv⟩
      · have h1b := region3_val_gt_witnessFirst ω h4231 hb2 (hbc.trans hcd) (hdav.trans habv)
        exact h3412' i₁ b c i₃ (h12.trans hb2) hbc hcd ⟨hcdv.trans h23v, h31v, h1b⟩
  | lD hd ha hb hc =>
    subst hd; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hc] at hcdv hdav habv
    exact not_val_inc_lt_leftmost23 ω h3412 h4231 hab (hbc.trans hcd) hdav habv
  | lC hc ha hb hd =>
    subst hc; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hd] at hcdv hdav habv
    exact not_val_inc_lt_leftmost23 ω h3412 h4231 hab hbc (hcdv.trans hdav) habv
  | lCdR hc hd _ _ =>
    subst hc; subst hd; simp only [hphiL, hphiR] at hcdv
    exact h23v.asymm hcdv
  | lB hb ha hc hd =>
    subst hb; simp only [hphiL, phi_ne ha, phi_ne hc, phi_ne hd] at hcdv hdav habv
    rcases lt_or_gt_of_ne hc.2 with hc3 | hc3
    · have hc2v := region3_val_lt_leftmost23 ω h4231 hbc hc3 ((hcdv.trans hdav).trans habv)
      rcases lt_trichotomy a i₁ with ha1 | rfl | ha1
      · exact h3412' a i₁ c d ha1 (h12.trans hbc) hcd
          ⟨hcdv, hdav, (phi_region1_lt ω h4231 ha1).trans h31v⟩
      · exact habv.asymm h31v
      · have ha4 := val_le_witnessLast_of_val_lt ω h3412 h4231 ha1 hab habv
        have hmid : Is4231Mid ω a i₂ := (is4231Mid_def ω a i₂).mpr
          ⟨i₁, c, ha1, hab, hbc, hcdv.trans hdav, ha4.trans_lt h42v, h23v.trans h31v⟩
        exact absurd (leftmost23_le ω h4231 hmid) (not_pairLexLe_of_fst_lt hab)
    · exact h3412' a i₃ c d (hab.trans h23) hc3 hcd ⟨hcdv, hdav, habv⟩
  | lBcR hb hc ha hd =>
    subst hb; subst hc; simp only [hphiL, hphiR, phi_ne ha, phi_ne hd] at hcdv hdav habv
    rcases lt_trichotomy a i₁ with ha1 | rfl | ha1
    · exact h3412' a i₁ i₂ d ha1 h12 (h23.trans hcd) ⟨hcdv, hdav, habv.trans h31v⟩
    · exact habv.asymm h31v
    · have ha4 := val_le_witnessLast_of_val_lt ω h3412 h4231 ha1 hab habv
      exact hdav.asymm (ha4.trans_lt (h42v.trans hcdv))
  | lBdR hb hd ha hc =>
    subst hb; subst hd; simp only [hphiL, hphiR, phi_ne ha, phi_ne hc] at hcdv hdav habv
    rcases lt_trichotomy a i₁ with ha1 | rfl | ha1
    · rcases lt_or_gt_of_ne (fun heq ↦ (hcd.trans h34).ne (ω.injective heq)) with hc4 | h4c
      · exact h3412' a i₁ c i₄ ha1 (h12.trans hbc) (hcd.trans h34)
          ⟨hc4, h42v.trans hdav, (phi_region1_lt ω h4231 ha1).trans h31v⟩
      · exact h45321 a i₁ i₂ c i₄ ha1 h12 hbc (hcd.trans h34)
          ⟨h4c, hcdv, hdav, (phi_region1_lt ω h4231 ha1).trans h31v⟩
    · exact habv.asymm h31v
    · have ha4 := val_le_witnessLast_of_val_lt ω h3412 h4231 ha1 hab habv
      have hmid : Is4231Mid ω a i₂ := (is4231Mid_def ω a i₂).mpr
        ⟨i₁, c, ha1, hab, hbc, hcdv.trans hdav, ha4.trans_lt h42v, h23v.trans h31v⟩
      exact absurd (leftmost23_le ω h4231 hmid) (not_pairLexLe_of_fst_lt hab)
  | lA ha hb hc hd =>
    subst ha; simp only [hphiL, phi_ne hb, phi_ne hc, phi_ne hd] at hcdv hdav habv
    rcases lt_or_gt_of_ne hb.2 with hb3 | hb3
    · have h1b := region3_val_gt_witnessFirst ω h4231 hab hb3 (h23v.trans habv)
      rcases lt_or_gt_of_ne hc.2 with hc3 | hc3
      · have hc2v := region3_val_lt_leftmost23 ω h4231 (hab.trans hbc) hc3 (hcdv.trans hdav)
        exact h3412' i₁ b c i₃ (h12.trans hab) hbc hc3 ⟨hc2v.trans h23v, h31v, h1b⟩
      · exact h3412' i₁ b c d (h12.trans hab) hbc hcd ⟨hcdv, hdav.trans h31v, h1b⟩
    · exact h3412' i₃ b c d hb3 hbc hcd ⟨hcdv, hdav, habv⟩
  | lAbR ha hb _ _ =>
    subst ha; subst hb; simp only [hphiL, hphiR] at habv
    exact h23v.asymm habv
  | lAcR ha hc hb hd =>
    subst ha; subst hc; simp only [hphiL, hphiR, phi_ne hb, phi_ne hd] at hcdv hdav habv
    have h1b := region3_val_gt_witnessFirst ω h4231 hab hbc (h23v.trans habv)
    have h4d := witnessLast_lt_of_gt_of_lt_mid ω hsep h4231 hcd hcdv hdav
    exact h3412' i₁ b i₄ d (h12.trans hab) (hbc.trans h34) h4d
      ⟨h42v.trans hcdv, hdav.trans h31v, h1b⟩
  | lAdR ha hd hb hc =>
    subst ha; subst hd; simp only [hphiL, hphiR, phi_ne hb, phi_ne hc] at hcdv hdav habv
    have h1b := region3_val_gt_witnessFirst ω h4231 hab (hbc.trans hcd) (h23v.trans habv)
    exact h3412' i₁ b c i₃ (h12.trans hab) hbc hcd ⟨hcdv.trans h23v, h31v, h1b⟩

/-- Assuming `3412`-avoidance and `Rightmost32LeftOfLeftmost23`, `phi ω h4231` contains `4321` and
its lexicographically rightmost `32`-pair equals `leftmost23 ω h4231`. -/
theorem lemma3_2_rightmost32 {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) :
    ∃ h4321 : (phi ω h4231).ContainsPattern perm4321,
      rightmost32 (phi ω h4231) h4321 = leftmost23 ω h4231 := by
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  obtain ⟨h12, h23, h34, h31v, h23v, h42v, hphiL, hphiR⟩ := phiWitness_spec ω h4231
  have hmid : Is4321Mid (phi ω h4231) i₂ i₃ := by
    rw [is4321Mid_def]; refine ⟨i₁, i₄, h12, h23, h34, ?_, ?_, ?_⟩
    · rw [phi_apply_of_ne ω h4231 (h23.trans h34).ne' h34.ne', hphiR]; exact h42v
    · rw [hphiL, hphiR]; exact h23v
    · rw [phi_apply_of_ne ω h4231 h12.ne (h12.trans h23).ne, hphiL]; exact h31v
  have h4321 : (phi ω h4231).ContainsPattern perm4321 :=
    (containsPattern_perm4321_iff_exists_is4321Mid (phi ω h4231)).mpr ⟨i₂, i₃, hmid⟩
  refine ⟨h4321, rightmost32_eq_of_isMaximal (phi ω h4231) h4321 hmid fun b c hbc ↦ ?_⟩
  by_contra hnot
  have hlt : PairLexLt (i₂, i₃) (b, c) := by
    by_contra hle; exact hnot ((not_pairLexLt_iff_pairLexLe (i₂, i₃) (b, c)).mp hle)
  rw [pairLexLt_iff] at hlt; rw [is4321Mid_def] at hbc
  rcases hbc with ⟨a, d, hab, hbc', hcd, hdc, hcb, hba⟩
  cases quadHit_of_lt h23 hab hbc' hcd with
  | none ha hb hc hd =>
    simp only [phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hdc hcb hba
    have hωmid : Is4321Mid ω b c := (is4321Mid_def ω b c).mpr ⟨a, d, hab, hbc', hcd, hdc, hcb, hba⟩
    exact absurd (hsep b c i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231))
      ((not_pairLexLt_iff_pairLexLe (b, c) (i₂, i₃)).mpr (pairLexLe_of_lt hlt))
  | rA ha hb hc hd =>
    subst ha
    rcases hlt with h2b | ⟨rfl, _⟩
    · simp only [hphiR, phi_ne hb, phi_ne hc, phi_ne hd] at hdc hcb hba
      have hωmid : Is4321Mid ω b c := (is4321Mid_def ω b c).mpr
        ⟨i₁, d, h12.trans (h23.trans hab), hbc', hcd, hdc, hcb, hba.trans (h23v.trans h31v)⟩
      exact pairLexLt_asymm (hsep b c i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231)) (Or.inl h2b)
    · exact absurd rfl hb.1
  | rB hb ha hc hd =>
    subst hb; simp only [hphiR, phi_ne ha, phi_ne hc, phi_ne hd] at hdc hcb hba
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hbc' hcd hcb (hdc.trans hcb)
  | rC hc ha hb hd =>
    subst hc
    rcases hlt with h2b | ⟨rfl, _⟩
    · simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hd] at hdc hcb hba
      have hd4 := eq_witnessLast_of_gt_of_val_lt ω h3412 hsep h4231 hcd hdc
      subst hd4
      have h1b := region3_val_gt_witnessFirst ω h4231 h2b hbc' hcb
      have hωmid : Is4321Mid ω b i₃ := (is4321Mid_def ω b i₃).mpr
        ⟨a, i₄, hab, hbc', h34, h42v.trans h23v, h31v.trans h1b, hba⟩
      exact pairLexLt_asymm (hsep b i₃ i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231)) (Or.inl h2b)
    · exact absurd rfl hb.1
  | rD hd ha hb hc =>
    subst hd
    rcases hlt with h2b | ⟨rfl, _⟩
    · simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc] at hdc hcb hba
      have hωmid : Is4321Mid ω b c := (is4321Mid_def ω b c).mpr
        ⟨a, i₄, hab, hbc', hcd.trans h34, h42v.trans hdc, hcb, hba⟩
      exact pairLexLt_asymm (hsep b c i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231)) (Or.inl h2b)
    · exact absurd rfl hb.1
  | lD hd _ _ _ =>
    subst hd
    rcases hlt with h2b | ⟨heq, _⟩
    · exact (hbc'.trans hcd).asymm h2b
    · exact (hbc'.trans hcd).ne heq.symm
  | lC hc _ _ _ =>
    subst hc
    rcases hlt with h2b | ⟨heq, _⟩
    · exact hbc'.asymm h2b
    · exact hbc'.ne heq.symm
  | lCdR hc hd _ _ =>
    subst hc; subst hd
    rcases hlt with h2b | ⟨heq, _⟩
    · exact hbc'.asymm h2b
    · exact hbc'.ne heq.symm
  | lB hb ha hc hd =>
    subst hb
    rcases hlt with h2b | ⟨_, h3c⟩
    · exact lt_irrefl i₂ h2b
    · simp only [hphiL, phi_ne ha, phi_ne hc, phi_ne hd] at hdc hcb hba
      have hωmid : Is4321Mid ω i₃ c := (is4321Mid_def ω i₃ c).mpr
        ⟨a, d, hab.trans h23, h3c, hcd, hdc, hcb, hba⟩
      exact pairLexLt_asymm (hsep i₃ c i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231)) (Or.inl h23)
  | lBcR hb hc _ _ =>
    subst hb; subst hc
    rcases hlt with h2b | ⟨_, h3c⟩
    · exact lt_irrefl i₂ h2b
    · exact lt_irrefl i₃ h3c
  | lBdR hb hd ha hc =>
    subst hb; subst hd; simp only [hphiL, hphiR, phi_ne ha, phi_ne hc] at hdc hcb hba
    exact (region3_val_gt_witnessFirst ω h4231 hbc' hcd hdc).asymm (hcb.trans h31v)
  | lA ha hb hc hd =>
    subst ha; simp only [hphiL, phi_ne hb, phi_ne hc, phi_ne hd] at hdc hcb hba
    have hωmid : Is4321Mid ω b c := (is4321Mid_def ω b c).mpr
      ⟨i₁, d, h12.trans hab, hbc', hcd, hdc, hcb, hba.trans h31v⟩
    exact pairLexLt_asymm (hsep b c i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231)) (Or.inl hab)
  | lAbR ha hb hc hd =>
    subst ha; subst hb; simp only [hphiL, hphiR, phi_ne hc, phi_ne hd] at hdc hcb hba
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hbc' hcd hcb (hdc.trans hcb)
  | lAcR ha hc hb hd =>
    subst ha; subst hc; simp only [hphiL, hphiR, phi_ne hb, phi_ne hd] at hdc hcb hba
    exact (region3_val_gt_witnessFirst ω h4231 hab hbc' hcb).asymm (hba.trans h31v)
  | lAdR ha hd hb hc =>
    subst ha; subst hd; simp only [hphiL, hphiR, phi_ne hb, phi_ne hc] at hdc hcb hba
    exact (region3_val_gt_witnessFirst ω h4231 hab (hbc'.trans hcd) (hdc.trans hcb)).asymm
      (hba.trans h31v)

/-- Corollary of `lemma3_2_rightmost32`: applying `psi` to `phi ω h4231` recovers `ω`. -/
theorem psi_phi_eq {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231)
    (h4321 : (phi ω h4231).ContainsPattern perm4321) :
    psi (phi ω h4231) h4321 = ω := by
  obtain ⟨_, hrm⟩ := lemma3_2_rightmost32 ω h3412 hsep h4231
  rw [psi_def, hrm, phi_def, mul_assoc]
  ext x; simp

/-- Assuming `3412`-avoidance and `Rightmost32LeftOfLeftmost23`, any `4231` pattern in
`phi ω h4231` has its `23`-pair strictly lexicographically right of `leftmost23 ω h4231`. -/
theorem lemma3_2_leftmost23_gt {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231)
    (h4231' : (phi ω h4231).ContainsPattern perm4231) :
    PairLexLt (leftmost23 ω h4231) (leftmost23 (phi ω h4231) h4231') := by
  by_contra hnot
  have hle : PairLexLe (leftmost23 (phi ω h4231) h4231') (leftmost23 ω h4231) :=
    (not_pairLexLt_iff_pairLexLe _ _).mp hnot
  rcases hmid_eq : leftmost23 (phi ω h4231) h4231' with ⟨b, c⟩
  have hmid' := leftmost23_is4231Mid (phi ω h4231) h4231'
  rw [hmid_eq] at hmid' hle
  obtain ⟨a, d, hab, hbc, hcd, hdb, hbc_v, hca⟩ := (is4231Mid_def (phi ω h4231) b c).mp hmid'
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  obtain ⟨h12, h23, h34, h31v, h23v, h42v, hphiL, hphiR⟩ := phiWitness_spec ω h4231
  cases quadHit_of_lt h23 hab hbc hcd with
  | none ha hb hc hd =>
    simp only [phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hdb hbc_v hca
    have hωmid : Is4231Mid ω b c := (is4231Mid_def ω b c).mpr ⟨a, d, hab, hbc, hcd, hdb, hbc_v, hca⟩
    exact hb.1 (congrArg Prod.fst (pairLexLe_antisymm hle (leftmost23_le ω h4231 hωmid)))
  | rA ha _ _ _ => subst ha; exact absurd hle (not_pairLexLe_of_fst_lt (h23.trans hab))
  | rB hb _ _ _ => subst hb; exact absurd hle (not_pairLexLe_of_fst_lt h23)
  | rC hc ha hb hd =>
    subst hc
    rcases hle with hb_lt | ⟨hb_eq, _⟩
    · simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hd] at hdb hbc_v hca
      have hωmid : Is4231Mid ω b i₂ := (is4231Mid_def ω b i₂).mpr
        ⟨a, d, hab, hb_lt, h23.trans hcd, hdb, hbc_v, hca⟩
      exact absurd (leftmost23_le ω h4231 hωmid) (not_pairLexLe_of_fst_lt hb_lt)
    · exact absurd hb_eq hb.1
  | rD hd ha hb hc =>
    subst hd
    rcases hle with hb_lt | ⟨hb_eq, _⟩
    · simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc] at hdb hbc_v hca
      rcases lt_or_gt_of_ne hc.1 with hc2 | hc2
      · have hωmid : Is4231Mid ω b c := (is4231Mid_def ω b c).mpr
          ⟨a, i₂, hab, hbc, hc2, hdb, hbc_v, hca⟩
        exact absurd (leftmost23_le ω h4231 hωmid) (not_pairLexLe_of_fst_lt hb_lt)
      · have h1c := region3_val_gt_witnessFirst ω h4231 hc2 hcd (hdb.trans hbc_v)
        exact (witnessFirst_lt_of_val_gt ω h3412 h4231 (h1c.trans hca)).asymm (hab.trans hb_lt)
    · exact absurd hb_eq hb.1
  | lD hd ha hb hc =>
    subst hd; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hc] at hdb hbc_v hca
    have ha1 := not_lt_witnessFirst_of_val_gt ω h4231 (hdb.trans (hbc_v.trans hca))
    have hωmid : Is4231Mid ω b c := (is4231Mid_def ω b c).mpr
      ⟨i₁, i₃, ha1.trans_lt hab, hbc, hcd.trans h23, hdb, hbc_v,
        hca.trans_le (val_le_witnessFirst_of_lt ω h3412 h4231 (hab.trans (hbc.trans hcd)))⟩
    exact absurd (leftmost23_le ω h4231 hωmid) (not_pairLexLe_of_fst_lt (hbc.trans hcd))
  | lC hc ha hb hd =>
    subst hc; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hd] at hdb hbc_v hca
    have ha1 := not_lt_witnessFirst_of_val_gt ω h4231 hca
    have hb4 := val_le_witnessLast_of_val_lt ω h3412 h4231 (ha1.trans_lt hab) hbc hbc_v
    have hb4' := lt_of_le_of_ne hb4
      (fun heq ↦ (hbc.trans (h23.trans h34)).ne (ω.injective heq))
    rcases lt_or_gt_of_ne hd.2 with hd3 | hd3
    · have hωmid : Is4231Mid ω b i₂ := (is4231Mid_def ω b i₂).mpr
        ⟨i₁, d, ha1.trans_lt hab, hbc, hcd, hdb, hb4'.trans h42v, h23v.trans h31v⟩
      exact absurd (leftmost23_le ω h4231 hωmid) (not_pairLexLe_of_fst_lt hbc)
    · have hd4 := eq_witnessLast_of_gt_of_val_lt ω h3412 hsep h4231 hd3
        (hdb.trans (hb4'.trans h42v))
      subst hd4; exact hdb.asymm hb4'
  | lCdR hc hd ha hb =>
    subst hc; subst hd; simp only [hphiL, hphiR, phi_ne ha, phi_ne hb] at hdb hbc_v hca
    have ha1 := not_lt_witnessFirst_of_val_gt ω h4231 hca
    have hb4 := val_le_witnessLast_of_val_lt ω h3412 h4231 (ha1.trans_lt hab) hbc hbc_v
    exact hdb.asymm (hb4.trans_lt h42v)
  | lB hb ha hc hd =>
    subst hb; rw [pairLexLe_iff] at hle
    rcases hle with h | ⟨_, h⟩
    · exact lt_irrefl i₂ h
    · simp only [hphiL, phi_ne ha, phi_ne hc, phi_ne hd] at hdb hbc_v hca
      have h1c := region3_val_gt_witnessFirst ω h4231 hbc (lt_of_le_of_ne h hc.2)
        (h23v.trans hbc_v)
      exact (witnessFirst_lt_of_val_gt ω h3412 h4231 (h1c.trans hca)).asymm hab
  | lBcR hb hc _ _ =>
    subst hb; subst hc; simp only [hphiL, hphiR] at hbc_v
    exact h23v.asymm hbc_v
  | lBdR hb hd ha hc =>
    subst hb; subst hd; simp only [hphiL, hphiR, phi_ne ha, phi_ne hc] at hdb hbc_v hca
    have h1c := region3_val_gt_witnessFirst ω h4231 hbc hcd (h23v.trans hbc_v)
    exact (witnessFirst_lt_of_val_gt ω h3412 h4231 (h1c.trans hca)).asymm hab
  | lA ha _ _ _ => subst ha; exact absurd hle (not_pairLexLe_of_fst_lt hab)
  | lAbR ha hb _ _ => subst ha; subst hb; exact absurd hle (not_pairLexLe_of_fst_lt hab)
  | lAcR ha hc _ _ => subst ha; subst hc; exact absurd hle (not_pairLexLe_of_fst_lt hab)
  | lAdR ha hd _ _ => subst ha; subst hd; exact absurd hle (not_pairLexLe_of_fst_lt hab)

/-- Assuming `3412`-avoidance and `Rightmost32LeftOfLeftmost23`, `phi ω h4231` also satisfies
`Rightmost32LeftOfLeftmost23`. -/
theorem lemma3_2_separated {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) :
    Rightmost32LeftOfLeftmost23 (phi ω h4231) := by
  rw [rightmost32LeftOfLeftmost23_def]
  intro a b c d hab hcd
  have h4231' : (phi ω h4231).ContainsPattern perm4231 :=
    (containsPattern_perm4231_iff_exists_is4231Mid (phi ω h4231)).mpr ⟨c, d, hcd⟩
  obtain ⟨h4321', hrm⟩ := lemma3_2_rightmost32 ω h3412 hsep h4231
  have hle1 : PairLexLe (a, b) (rightmost32 (phi ω h4231) h4321') :=
    le_rightmost32 (phi ω h4231) h4321' hab
  rw [hrm] at hle1
  have hlt := lemma3_2_leftmost23_gt ω h3412 hsep h4231 h4231'
  have hle2 := leftmost23_le (phi ω h4231) h4231' hcd
  exact pairLexLt_of_le_of_lt hle1 (pairLexLt_of_lt_of_le hlt hle2)

/-- Assuming `3412`-avoidance, `45321`-avoidance, and `Rightmost32LeftOfLeftmost23`, `phi ω h4231`
avoids `45321`. -/
theorem lemma3_2_avoids_perm45321 {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) :
    (phi ω h4231).AvoidsPattern perm45321 := by
  rw [avoidsPattern_perm45321_iff]
  intro a b c d e hab hbc hcd hde ⟨hed, hdc, hca, hab_v⟩
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  obtain ⟨h12, h23, h34, h31v, h23v, h42v, hphiL, hphiR⟩ := phiWitness_spec ω h4231
  rw [avoidsPattern_perm45321_iff] at h45321
  cases fiveHit_of_lt h23 hab hbc hcd hde with
  | none ha hb hc hd he =>
    simp only [phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact h45321 a b c d e hab hbc hcd hde ⟨hed, hdc, hca, hab_v⟩
  | rA ha hb hc hd he =>
    subst ha; simp only [hphiR, phi_ne hb, phi_ne hc, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact h45321 i₂ b c d e (h23.trans hab) hbc hcd hde ⟨hed, hdc, hca, hab_v⟩
  | rB hb ha hc hd he =>
    subst hb; simp only [hphiR, phi_ne ha, phi_ne hc, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hbc (hcd.trans hde)
      (hca.trans hab_v) ((hed.trans (hdc.trans hca)).trans hab_v)
  | rC hc ha hb hd he =>
    subst hc; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hcd hde hdc (hed.trans hdc)
  | rD hd ha hb hc he =>
    subst hd; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne he] at hed hdc hca hab_v
    rcases lt_or_gt_of_ne hc.1 with hc2 | hc2
    · exact h45321 a b c i₂ e hab hbc hc2 (h23.trans hde) ⟨hed, hdc, hca, hab_v⟩
    · have h1c := region3_val_gt_witnessFirst ω h4231 hc2 hcd hdc
      have he4 := eq_witnessLast_of_gt_of_val_lt ω h3412 hsep h4231 hde hed
      subst he4
      exact h45321 a b c i₃ i₄ hab hbc hcd h34 ⟨h42v.trans h23v, h31v.trans h1c, hca, hab_v⟩
  | rE he ha hb hc hd =>
    subst he; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hed hdc hca hab_v
    rcases lt_or_gt_of_ne hd.1 with hd2 | hd2
    · exact h45321 a b c d i₂ hab hbc hcd hd2 ⟨hed, hdc, hca, hab_v⟩
    · have h1d := region3_val_gt_witnessFirst ω h4231 hd2 hde hed
      exact h45321 a b c d i₃ hab hbc hcd hde ⟨h31v.trans h1d, hdc, hca, hab_v⟩
  | lE he ha hb hc hd =>
    subst he; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hed hdc hca hab_v
    exact h45321 a b c d i₂ hab hbc hcd hde ⟨h23v.trans hed, hdc, hca, hab_v⟩
  | lD hd ha hb hc he =>
    subst hd; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne he] at hed hdc hca hab_v
    exact not_val_inc_lt_leftmost23 ω h3412 h4231 hab (hbc.trans hcd) (hdc.trans hca) hab_v
  | lDeR hd he ha hb hc =>
    subst hd; subst he
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hb, phi_ne hc] at hed hdc hca hab_v
    exact not_val_inc_lt_leftmost23 ω h3412 h4231 hab (hbc.trans hcd) (hdc.trans hca) hab_v
  | lC hc ha hb hd he =>
    subst hc; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact not_val_inc_lt_leftmost23 ω h3412 h4231 hab hbc hca hab_v
  | lCdR hc hd ha hb he =>
    subst hc; subst hd
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hb, phi_ne he] at hed hdc hca hab_v
    exact not_val_inc_lt_leftmost23 ω h3412 h4231 hab hbc hca hab_v
  | lCeR hc he ha hb hd =>
    subst hc; subst he
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hb, phi_ne hd] at hed hdc hca hab_v
    exact (region3_val_gt_witnessFirst ω h4231 hcd hde hed).asymm
      (hdc.trans (hca.trans_le (val_le_witnessFirst_of_lt ω h3412 h4231 (hab.trans hbc))))
  | lB hb ha hc hd he =>
    subst hb; simp only [hphiL, phi_ne ha, phi_ne hc, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    rcases lt_or_gt_of_ne hc.2 with hc3 | hc3
    · have ha1 := val_le_witnessFirst_of_lt ω h3412 h4231 hab
      have hωmid : Is4321Mid ω c d := (is4321Mid_def ω c d).mpr
        ⟨i₁, e, h12.trans hbc, hcd, hde, hed, hdc, hca.trans_le ha1⟩
      exact pairLexLt_asymm (hsep c d i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231)) (Or.inl hbc)
    · exact h45321 a i₃ c d e (hab.trans h23) hc3 hcd hde ⟨hed, hdc, hca, hab_v⟩
  | lBcR hb hc ha hd he =>
    subst hb; subst hc
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hcd hde hdc (hed.trans hdc)
  | lBdR hb hd ha hc he =>
    subst hb; subst hd
    simp only [hphiL, phi_ne ha, phi_ne hc, phi_ne he, hphiR] at hed hdc hca hab_v
    exact (region3_val_gt_witnessFirst ω h4231 hbc hcd hdc).asymm
      (hca.trans_le (val_le_witnessFirst_of_lt ω h3412 h4231 hab))
  | lBeR hb he ha hc hd =>
    subst hb; subst he
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hc, phi_ne hd] at hed hdc hca hab_v
    exact (region3_val_gt_witnessFirst ω h4231 hbc (hcd.trans hde) (hed.trans hdc)).asymm
      (hca.trans_le (val_le_witnessFirst_of_lt ω h3412 h4231 hab))
  | lA ha hb hc hd he =>
    subst ha; simp only [hphiL, phi_ne hb, phi_ne hc, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    rcases lt_or_gt_of_ne hb.2 with hb3 | hb3
    · have h1b := region3_val_gt_witnessFirst ω h4231 hab hb3 (h23v.trans hab_v)
      exact h45321 i₁ b c d e (h12.trans hab) hbc hcd hde ⟨hed, hdc, hca.trans h31v, h1b⟩
    · exact h45321 i₃ b c d e hb3 hbc hcd hde ⟨hed, hdc, hca, hab_v⟩
  | lAbR ha hb _ _ _ =>
    subst ha; subst hb; simp only [hphiL, hphiR] at hab_v
    exact h23v.asymm hab_v
  | lAcR ha hc hb hd he =>
    subst ha; subst hc
    simp only [hphiL, hphiR, phi_ne hb, phi_ne hd, phi_ne he] at hed hdc hca hab_v
    exact not_val_lt_leftmost23_pair ω h3412 hsep h4231 hcd hde hdc (hed.trans hdc)
  | lAdR ha hd hb hc he =>
    subst ha; subst hd
    simp only [hphiL, hphiR, phi_ne hb, phi_ne hc, phi_ne he] at hed hdc hca hab_v
    exact (region3_val_gt_witnessFirst ω h4231 (hab.trans hbc) hcd hdc).asymm (hca.trans h31v)
  | lAeR ha he hb hc hd =>
    subst ha; subst he
    simp only [hphiL, hphiR, phi_ne hb, phi_ne hc, phi_ne hd] at hed hdc hca hab_v
    exact (region3_val_gt_witnessFirst ω h4231 (hab.trans hbc) (hcd.trans hde)
      (hed.trans hdc)).asymm (hca.trans h31v)

private lemma phi_noTerminal_lift {n : ℕ} (ω : Perm (Fin n))
    (h4231 : ω.ContainsPattern perm4231)
    {e e' d d' : Fin n} (hee' : e ≤ e') (hd_eq : phi ω h4231 d = ω d')
    (hf_exists : ∃ f : Fin n, e' < f ∧ ω f < ω d') :
    ∃ f : Fin n, e < f ∧ phi ω h4231 f < phi ω h4231 d := by
  obtain ⟨f, hfe', hfd⟩ := hf_exists
  have hfe := hee'.trans_lt hfe'
  rw [hd_eq]
  by_cases hf2 : f = (leftmost23 ω h4231).1
  · refine ⟨(leftmost23 ω h4231).2, hfe.trans (hf2 ▸ leftmost23_lt ω h4231), ?_⟩
    rw [phi_apply_right]; exact hf2 ▸ hfd
  · by_cases hf3 : f = (leftmost23 ω h4231).2
    · refine ⟨phiWitnessLast ω h4231, hfe.trans (hf3 ▸ lt_phiWitnessLast ω h4231), ?_⟩
      rw [phi_apply_of_ne ω h4231 ((leftmost23_lt ω h4231).trans (lt_phiWitnessLast ω h4231)).ne'
        (lt_phiWitnessLast ω h4231).ne']
      exact (phiWitnessLast_val_lt ω h4231).trans ((leftmost23_val_lt ω h4231).trans (hf3 ▸ hfd))
    · exact ⟨f, hfe, by rw [phi_apply_of_ne ω h4231 hf2 hf3]; exact hfd⟩

private lemma lemma3_2_noTerminal54312_rE {n : ℕ} (ω : Perm (Fin n))
    (h54312 : NoTerminal54312 ω) (h4231 : ω.ContainsPattern perm4231)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < (leftmost23 ω h4231).2)
    (hc : c ≠ (leftmost23 ω h4231).1 ∧ c ≠ (leftmost23 ω h4231).2)
    (hd : d ≠ (leftmost23 ω h4231).1 ∧ d ≠ (leftmost23 ω h4231).2)
    (hde_v : ω d < ω (leftmost23 ω h4231).1) (hec : ω (leftmost23 ω h4231).1 < ω c)
    (hcb : ω c < ω b) (hba : ω b < ω a) :
    ∃ f : Fin n, (leftmost23 ω h4231).2 < f ∧ phi ω h4231 f < phi ω h4231 d := by
  set i₃ := (leftmost23 ω h4231).2
  set i₄ := phiWitnessLast ω h4231
  obtain ⟨_, h23, h34, h31v, h23v, h42v, _, _⟩ := phiWitness_spec ω h4231
  have hphi4 : phi ω h4231 i₄ = ω i₄ :=
    phi_apply_of_ne ω h4231 (h23.trans h34).ne' h34.ne'
  rw [noTerminal54312_def] at h54312
  rcases lt_or_gt_of_ne hc.1 with hc2 | hc2
  · rcases lt_or_gt_of_ne (fun heq ↦ hc.2 (ω.injective heq)) with hc3v | h3cv
    · rcases lt_or_gt_of_ne (fun heq ↦ (hde.trans h34).ne (ω.injective heq)) with hd4 | h4d
      · exact phi_noTerminal_lift ω h4231 h34.le (phi_ne hd)
          (h54312 a b c d i₄ hab hbc hcd (hde.trans h34) hd4 (h42v.trans hec) hcb hba)
      · exact ⟨i₄, h34, by rw [hphi4, phi_ne hd]; exact h4d⟩
    · exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
        (h54312 a b c d i₃ hab hbc hcd hde (hde_v.trans h23v) h3cv hcb hba)
  · have h1c := region3_val_gt_witnessFirst ω h4231 hc2 (hcd.trans hde) hec
    exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
      (h54312 a b c d i₃ hab hbc hcd hde (hde_v.trans h23v) (h31v.trans h1c) hcb hba)

private lemma lemma3_2_noTerminal54312_lC {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h54312 : NoTerminal54312 ω) (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231)
    {a b d e : Fin n} (hab : a < b) (hbc : b < (leftmost23 ω h4231).1)
    (hcd : (leftmost23 ω h4231).1 < d) (hde : d < e)
    (hd : d ≠ (leftmost23 ω h4231).1 ∧ d ≠ (leftmost23 ω h4231).2)
    (he : e ≠ (leftmost23 ω h4231).1 ∧ e ≠ (leftmost23 ω h4231).2)
    (hde_v : ω d < ω e) (hec : ω e < ω (leftmost23 ω h4231).2)
    (hcb : ω (leftmost23 ω h4231).2 < ω b) (hba : ω b < ω a) :
    ∃ f : Fin n, e < f ∧ phi ω h4231 f < phi ω h4231 d := by
  set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2
  set i₄ := phiWitnessLast ω h4231
  obtain ⟨_, h23, h34, _, h23v, h42v, _, _⟩ := phiWitness_spec ω h4231
  rw [noTerminal54312_def] at h54312
  rcases lt_or_gt_of_ne hd.2 with hd3 | hd3
  · rcases lt_or_gt_of_ne he.2 with he3 | he3
    · have he2v := region3_val_lt_leftmost23 ω h4231 (hcd.trans hde) he3 hec
      exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
        (h54312 a b i₂ d e hab hbc hcd hde hde_v he2v (h23v.trans hcb) hba)
    · rcases eq_or_ne e i₄ with rfl | he4
      · exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
          (h54312 a b i₂ d i₄ hab hbc hcd hde hde_v h42v (h23v.trans hcb) hba)
      · have h2ev := phi_region4_lt ω h3412 hsep h4231 he3 he4
        have h4e := witnessLast_lt_of_gt_of_lt_mid ω hsep h4231 he3 h2ev hec
        obtain ⟨f, hfe, hf4⟩ := h54312 a b i₃ i₄ e hab (hbc.trans h23) h34 h4e
          (h42v.trans h2ev) hec hcb hba
        have hωmid : Is4321Mid ω i₂ i₄ := (is4321Mid_def ω i₂ i₄).mpr
          ⟨a, f, hab.trans hbc, h23.trans h34, h4e.trans hfe, hf4, h42v,
            h23v.trans (hcb.trans hba)⟩
        exact absurd (pairLexLt_asymm (hsep i₂ i₄ i₂ i₃ hωmid (leftmost23_is4231Mid ω h4231))
          (Or.inr ⟨rfl, h34⟩)) False.elim
  · exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
      (h54312 a b i₃ d e hab (hbc.trans h23) hd3 hde hde_v hec hcb hba)

/-- Assuming `3412`-avoidance, `NoTerminal54312`, and `Rightmost32LeftOfLeftmost23`, `phi ω h4231`
satisfies `NoTerminal54312`. -/
theorem lemma3_2_noTerminal54312 {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) :
    NoTerminal54312 (phi ω h4231) := by
  rw [noTerminal54312_def]
  intro a b c d e hab hbc hcd hde hde_v hec hcb hba
  set i₁ := phiWitnessFirst ω h4231; set i₂ := (leftmost23 ω h4231).1
  set i₃ := (leftmost23 ω h4231).2; set i₄ := phiWitnessLast ω h4231
  obtain ⟨h12, h23, h34, h31v, h23v, h42v, hphiL, hphiR⟩ := phiWitness_spec ω h4231
  have hphi4 : phi ω h4231 i₄ = ω i₄ :=
    phi_apply_of_ne ω h4231 (h23.trans h34).ne' h34.ne'
  rw [noTerminal54312_def] at h54312
  cases fiveHit_of_lt h23 hab hbc hcd hde with
  | none ha hb hc hd he =>
    simp only [phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
      (h54312 a b c d e hab hbc hcd hde hde_v hec hcb hba)
  | rA ha hb hc hd he =>
    subst ha; simp only [hphiR, phi_ne hb, phi_ne hc, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
      (h54312 i₂ b c d e (h23.trans hab) hbc hcd hde hde_v hec hcb hba)
  | rB hb ha hc hd he =>
    subst hb; simp only [hphiR, phi_ne ha, phi_ne hc, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact absurd (not_val_lt_leftmost23_pair ω h3412 hsep h4231 hbc hcd
      hcb ((hde_v.trans hec).trans hcb)) False.elim
  | rC hc ha hb hd he =>
    subst hc; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact absurd (not_val_lt_leftmost23_pair ω h3412 hsep h4231 hcd hde
      (hde_v.trans hec) hec) False.elim
  | rD hd ha hb hc he =>
    subst hd; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne he] at hde_v hec hcb hba
    rcases lt_or_gt_of_ne hc.1 with hc2 | hc2
    · exact phi_noTerminal_lift ω h4231 le_rfl hphiR
        (h54312 a b c i₂ e hab hbc hc2 (h23.trans hde) hde_v hec hcb hba)
    · rcases lt_trichotomy e i₄ with he4 | rfl | h4e
      · exact ⟨i₄, he4, by rw [hphi4, hphiR]; exact h42v⟩
      · exact absurd h42v hde_v.not_gt
      · obtain ⟨f, hfe, hf4⟩ := h54312 a b c i₄ e hab hbc (hcd.trans h34) h4e
          (h42v.trans hde_v) hec hcb hba
        exact phi_noTerminal_lift ω h4231 le_rfl hphiR ⟨f, hfe, hf4.trans h42v⟩
  | rE he ha hb hc hd =>
    subst he; simp only [hphiR, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hde_v hec hcb hba
    exact lemma3_2_noTerminal54312_rE ω ((noTerminal54312_def ω).mpr h54312) h4231
      hab hbc hcd hde hc hd hde_v hec hcb hba
  | lE he ha hb hc hd =>
    subst he; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne hd] at hde_v hec hcb hba
    exact phi_noTerminal_lift ω h4231 h23.le (phi_ne hd)
      (h54312 a b c d i₃ hab hbc hcd (hde.trans h23) hde_v hec hcb hba)
  | lD hd ha hb hc he =>
    subst hd; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hc, phi_ne he] at hde_v hec hcb hba
    rcases lt_or_gt_of_ne he.2 with he3 | he3
    · have h1e := region3_val_gt_witnessFirst ω h4231 hde he3 (h23v.trans hde_v)
      exact absurd (witnessFirst_lt_of_val_gt ω h3412 h4231
        (h1e.trans (hec.trans (hcb.trans hba)))) (hab.trans (hbc.trans hcd)).asymm
    · exact phi_noTerminal_lift ω h4231 le_rfl hphiL
        (h54312 a b c i₃ e hab hbc (hcd.trans h23) he3 hde_v hec hcb hba)
  | lDeR hd he _ _ _ =>
    subst hd; subst he; simp only [hphiL, hphiR] at hde_v
    exact absurd h23v hde_v.asymm
  | lC hc ha hb hd he =>
    subst hc; simp only [hphiL, phi_ne ha, phi_ne hb, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact lemma3_2_noTerminal54312_lC ω h3412 ((noTerminal54312_def ω).mpr h54312) hsep h4231
      hab hbc hcd hde hd he hde_v hec hcb hba
  | lCdR hc hd ha hb he =>
    subst hc; subst hd
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hb, phi_ne he] at hde_v hec hcb hba
    rcases lt_trichotomy e i₄ with he4 | rfl | h4e
    · exact ⟨i₄, he4, by rw [hphi4, hphiR]; exact h42v⟩
    · exact absurd h42v hde_v.not_gt
    · obtain ⟨f, hfe, hf4⟩ := h54312 a b i₃ i₄ e hab (hbc.trans h23) h34 h4e
        (h42v.trans hde_v) hec hcb hba
      exact phi_noTerminal_lift ω h4231 le_rfl hphiR ⟨f, hfe, hf4.trans h42v⟩
  | lCeR hc he ha hb hd =>
    subst hc; subst he
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hb, phi_ne hd] at hde_v hec hcb hba
    rcases lt_or_gt_of_ne (fun heq ↦ (hde.trans h34).ne (ω.injective heq)) with hd4 | h4d
    · exact phi_noTerminal_lift ω h4231 h34.le (phi_ne hd)
        (h54312 a b i₂ d i₄ hab hbc hcd (hde.trans h34) hd4 h42v (h23v.trans hcb) hba)
    · exact ⟨i₄, h34, by rw [hphi4, phi_ne hd]; exact h4d⟩
  | lB hb ha hc hd he =>
    subst hb; simp only [hphiL, phi_ne ha, phi_ne hc, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    rcases lt_or_gt_of_ne hc.2 with hc3 | hc3
    · have hc2v := region3_val_lt_leftmost23 ω h4231 hbc hc3 hcb
      exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
        (h54312 a i₂ c d e hab hbc hcd hde hde_v hec hc2v (h23v.trans hba))
    · exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
        (h54312 a i₃ c d e (hab.trans h23) hc3 hcd hde hde_v hec hcb hba)
  | lBcR hb hc ha hd he =>
    subst hb; subst hc
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact absurd (not_val_lt_leftmost23_pair ω h3412 hsep h4231 hcd hde
      (hde_v.trans hec) hec) False.elim
  | lBdR hb hd ha hc he =>
    subst hb; subst hd
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hc, phi_ne he] at hde_v hec hcb hba
    exact absurd (region3_val_gt_witnessFirst ω h4231 hbc hcd (hde_v.trans hec))
      (hcb.trans (hba.trans_le (val_le_witnessFirst_of_lt ω h3412 h4231 hab))).not_gt
  | lBeR hb he ha hc hd =>
    subst hb; subst he
    simp only [hphiL, hphiR, phi_ne ha, phi_ne hc, phi_ne hd] at hde_v hec hcb hba
    exact absurd (region3_val_gt_witnessFirst ω h4231 hbc (hcd.trans hde) hec)
      (hcb.trans (hba.trans_le (val_le_witnessFirst_of_lt ω h3412 h4231 hab))).not_gt
  | lA ha hb hc hd he =>
    subst ha; simp only [hphiL, phi_ne hb, phi_ne hc, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    rcases lt_or_gt_of_ne hb.2 with hb3 | hb3
    · have hb2v := region3_val_lt_leftmost23 ω h4231 hab hb3 hba
      exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
        (h54312 i₂ b c d e hab hbc hcd hde hde_v hec hcb hb2v)
    · exact phi_noTerminal_lift ω h4231 le_rfl (phi_ne hd)
        (h54312 i₃ b c d e hb3 hbc hcd hde hde_v hec hcb hba)
  | lAbR ha hb hc hd he =>
    subst ha; subst hb
    simp only [hphiL, hphiR, phi_ne hc, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact absurd (not_val_lt_leftmost23_pair ω h3412 hsep h4231 hbc (hcd.trans hde)
      hcb (hec.trans hcb)) False.elim
  | lAcR ha hc hb hd he =>
    subst ha; subst hc
    simp only [hphiL, hphiR, phi_ne hb, phi_ne hd, phi_ne he] at hde_v hec hcb hba
    exact absurd (not_val_lt_leftmost23_pair ω h3412 hsep h4231 hcd hde
      (hde_v.trans hec) hec) False.elim
  | lAdR ha hd hb hc he =>
    subst ha; subst hd
    simp only [hphiL, hphiR, phi_ne hb, phi_ne hc, phi_ne he] at hde_v hec hcb hba
    exact absurd ((region3_val_gt_witnessFirst ω h4231 hab (hbc.trans hcd)
      ((hde_v.trans hec).trans hcb)).asymm (hba.trans h31v)) False.elim
  | lAeR ha he hb hc hd =>
    subst ha; subst he
    simp only [hphiL, hphiR, phi_ne hb, phi_ne hc, phi_ne hd] at hde_v hec hcb hba
    exact absurd ((region3_val_gt_witnessFirst ω h4231 hab (hbc.trans (hcd.trans hde))
      (hec.trans hcb)).asymm (hba.trans h31v)) False.elim

/-- Bundled repaired single-step invariants for `phi ω h4231`. -/
theorem lemma3_2 {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4231 : ω.ContainsPattern perm4231) :
    (phi ω h4231).AvoidsPattern PatternPerm.perm3412 ∧
      (∃ h4321 : (phi ω h4231).ContainsPattern perm4321,
        rightmost32 (phi ω h4231) h4321 = leftmost23 ω h4231) ∧
      (∀ h4231' : (phi ω h4231).ContainsPattern perm4231,
        PairLexLt (leftmost23 ω h4231) (leftmost23 (phi ω h4231) h4231')) ∧
      Rightmost32LeftOfLeftmost23 (phi ω h4231) ∧
      (phi ω h4231).AvoidsPattern perm45321 ∧
      NoTerminal54312 (phi ω h4231) :=
  ⟨lemma3_2_avoids_perm3412 ω h3412 h45321 hsep h4231,
    lemma3_2_rightmost32 ω h3412 hsep h4231,
    lemma3_2_leftmost23_gt ω h3412 hsep h4231,
    lemma3_2_separated ω h3412 hsep h4231,
    lemma3_2_avoids_perm45321 ω h3412 h45321 hsep h4231,
    lemma3_2_noTerminal54312 ω h3412 h54312 hsep h4231⟩

end RepairedLemma32

/-! ### 4. Iterated forwards map `Φ` and injectivity (Theorem 3.3) -/

section Theorem33

/-- Under the four single-step invariants (`3412`-avoidance, `45321`-avoidance, `NoTerminal54312`,
and `Rightmost32LeftOfLeftmost23`), applying `backwardPsi` to `forwardPhi ω` recovers
`backwardPsi ω`. -/
theorem backwardPsi_forwardPhi_of_invariant {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω) :
    backwardPsi (forwardPhi ω) = backwardPsi ω := by
  induction hk : lexAboveCard ω using Nat.strong_induction_on generalizing ω with
  | _ k ih =>
    by_cases h4231 : ω.ContainsPattern perm4231
    · have hstep := lemma3_2 ω h3412 h45321 h54312 hsep h4231
      obtain ⟨h4321, _⟩ := hstep.2.1
      have hih := ih (lexAboveCard (phi ω h4231)) (hk ▸ lexAboveCard_phi_lt ω h4231)
        (phi ω h4231) hstep.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2 hstep.2.2.2.1 rfl
      rw [forwardPhi_of_contains ω h4231, hih, backwardPsi_of_contains (phi ω h4231) h4321,
        psi_phi_eq ω h3412 hsep h4231 h4321]
    · rw [forwardPhi_of_avoids ω h4231]

/-- Under the four single-step invariants, `forwardPhi ω` preserves `3412`-avoidance,
`45321`-avoidance, and `NoTerminal54312`, and eliminates `4231`. -/
theorem forwardPhi_invariant {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω) :
    (forwardPhi ω).AvoidsPattern PatternPerm.perm3412 ∧
      (forwardPhi ω).AvoidsPattern perm45321 ∧
      NoTerminal54312 (forwardPhi ω) ∧
      (forwardPhi ω).AvoidsPattern perm4231 := by
  induction hk : lexAboveCard ω using Nat.strong_induction_on generalizing ω with
  | _ k ih =>
    by_cases h4231 : ω.ContainsPattern perm4231
    · have hstep := lemma3_2 ω h3412 h45321 h54312 hsep h4231
      rw [forwardPhi_of_contains ω h4231]
      exact ih (lexAboveCard (phi ω h4231)) (hk ▸ lexAboveCard_phi_lt ω h4231)
        (phi ω h4231) hstep.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2 hstep.2.2.2.1 rfl
    · rw [forwardPhi_of_avoids ω h4231]
      exact ⟨h3412, h45321, h54312, h4231⟩

/-- If `ω` avoids `{3412, 4321}`, then `forwardPhi ω` avoids `{3412, 4231, 45321, 54312}`. -/
theorem theorem3_3 {n : ℕ} (ω : Perm (Fin n))
    (h : AvoidsPatternSet ω sourcePatternSet) :
    AvoidsPatternSet (forwardPhi ω) targetPatternSet := by
  rw [avoidsPatternSet_sourcePatternSet_iff] at h
  obtain ⟨h3412, h4321⟩ := h
  have hinv := forwardPhi_invariant ω h3412
    (avoidsPattern_perm45321_of_avoids_perm4321 h4321)
    (NoTerminal54312.of_avoidsPattern_perm4321 h4321)
    (rightmost32LeftOfLeftmost23_of_avoids_perm4321 h4321)
  rw [avoidsPatternSet_targetPatternSet_iff]
  exact ⟨hinv.1, hinv.2.2.2, hinv.2.1,
    avoidsPattern_perm54312_of_noTerminal54312_of_avoids_perm4231 hinv.2.2.1 hinv.2.2.2⟩

/-- `backwardPsi` is a left inverse to `forwardPhi` on permutations avoiding `{3412, 4321}`. -/
theorem backwardPsi_forwardPhi {n : ℕ} (ω : Perm (Fin n))
    (h : AvoidsPatternSet ω sourcePatternSet) :
    backwardPsi (forwardPhi ω) = ω := by
  rw [avoidsPatternSet_sourcePatternSet_iff] at h
  obtain ⟨h3412, h4321⟩ := h
  rw [backwardPsi_forwardPhi_of_invariant ω h3412
    (avoidsPattern_perm45321_of_avoids_perm4321 h4321)
    (NoTerminal54312.of_avoidsPattern_perm4321 h4321)
    (rightmost32LeftOfLeftmost23_of_avoids_perm4321 h4321)]
  exact backwardPsi_of_avoids ω h4321

/-- `forwardPhi` is injective on `Av_n({3412, 4321})`. -/
theorem forwardPhi_injOn {n : ℕ} :
    Set.InjOn (forwardPhi (n := n))
      {ω : Perm (Fin n) | AvoidsPatternSet ω sourcePatternSet} := by
  intro ω₁ h₁ ω₂ h₂ heq
  have hret₁ := backwardPsi_forwardPhi ω₁ h₁
  have hret₂ := backwardPsi_forwardPhi ω₂ h₂
  rw [← hret₁, ← hret₂, heq]

end Theorem33

end Papers.arxiv_2608_21684
