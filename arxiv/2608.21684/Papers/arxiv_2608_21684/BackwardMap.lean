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
# Section 4: The Backwards Map `ψ` and Iterated Injection `Ψ`

Formalizes in `namespace Papers.arxiv_2608_21684` Section 4 of Jensen Bridges and Michael Waite,
*A Bijective Proof of an Unbalanced Wilf-Equivalence* (`arXiv:2608.21684v2`, `main_3_.tex`).

## Main declarations

1. **Counterexamples to literal statements in Section 4**:
   - `lemma4_2_part4_counterexample`: on `654321` (`Fin.revPerm : Perm (Fin 6)`), applying `psi`
     produces `654231`, which contains a non-terminal `54312` pattern; thus the sharp invariant
     preserved by `psi` is `NoTerminal54312`.
   - `lemma4_2_proof_order_counterexample`: on `653241`, choosing the `p₂`-first rightmost
     `32`-pair `(1, 4)` and swapping yields a `4321` pattern at `32`-pair `(2, 3)`
     lexicographically right of `(1, 4)`; using `rightmost32` (`p₃` rightmost first, then `p₂`)
     repairs the proof.
2. **Maximal witness `(i₁, i₃, i₂, i₄)` and the four empty-region inequalities**:
   `rightmost4321First`, `rightmost4321Fourth`, their specification lemmas
   (`rightmost4321First_lt`, `rightmost4321First_val_gt`, `le_rightmost4321First`,
   `lt_rightmost4321Fourth`, `rightmost4321Fourth_val_lt`, `le_rightmost4321Fourth`), and
   `psi_region1_ineq`, `psi_region2_ineq`, `psi_region3_ineq`, `psi_region4_ineq`.
3. **Repaired Lemma 4.2 and swap-inversion identity**:
   `lemma4_2_avoids_perm3412`, `lemma4_2_leftmost23`, `phi_psi_eq`, `lemma4_2_rightmost32_lt`,
   `lemma4_2_separated`, `lemma4_2_avoids_perm45321`, `lemma4_2_noTerminal54312`, and `lemma4_2`.
4. **Theorem 4.3 (`Ψ` maps `Av_n(3412, 4231, 45321, 54312)` injectively into `Av_n(3412, 4321)`)**:
   `forwardPhi_backwardPsi_of_invariant`, `backwardPsi_invariant`, `theorem4_3`,
   `forwardPhi_backwardPsi`, and `backwardPsi_injOn`.

## Source correspondence

- `main_3_.tex`, Section 4 (`The backwards map`):
  - Lemma 4.2 (repaired): `lemma4_2_avoids_perm3412`, `lemma4_2_leftmost23`, `phi_psi_eq`,
    `lemma4_2_rightmost32_lt`, `lemma4_2_separated`, `lemma4_2_avoids_perm45321`,
    `lemma4_2_noTerminal54312`, `lemma4_2`.
  - Theorem 4.3: `forwardPhi_backwardPsi_of_invariant`, `backwardPsi_invariant`, `theorem4_3`,
    `forwardPhi_backwardPsi`, `backwardPsi_injOn`.
-/

public section

namespace Papers.arxiv_2608_21684

open Equiv (Perm)
open Equiv.Perm

private def pos4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private def pos5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e

private lemma strictMono_pos4_iff {n : ℕ} {a b c d : Fin n} :
    StrictMono (pos4 a b c d) ↔ a < b ∧ b < c ∧ c < d := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma strictMono_pos5_iff {n : ℕ} {a b c d e : Fin n} :
    StrictMono (pos5 a b c d e) ↔ a < b ∧ b < c ∧ c < d ∧ d < e := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-! ### 1. Counterexamples to literal Lemma 4.2(4) and proof order -/

section Counterexamples

/-- Counterexample showing single-step `54312`-avoidance can fail under `psi`: `Fin.revPerm` on
`Fin 6` (`654321`) avoids `{3412, 4231, 45321, 54312}` and satisfies
`Rightmost32LeftOfLeftmost23`, yet applying `psi` produces `654231`, which contains `54312` at
positions `(0, 1, 2, 3, 4)`. -/
theorem lemma4_2_part4_counterexample :
    let ω : Perm (Fin 6) := Fin.revPerm
    AvoidsPatternSet ω targetPatternSet ∧
      Rightmost32LeftOfLeftmost23 ω ∧
      ∃ h : ω.ContainsPattern perm4321,
        (psi ω h).ContainsPattern perm54312 := by
  dsimp only
  let ω : Perm (Fin 6) := Fin.revPerm
  have hanti : ∀ i j : Fin 6, i < j → ω j < ω i := fun i j hij ↦ by
    simpa [ω, Fin.revPerm_apply] using Fin.rev_lt_rev.mpr hij
  have h3412 : ω.AvoidsPattern PatternPerm.perm3412 := (avoidsPattern_perm3412_iff ω).mpr
    fun i j _ _ hij _ _ ⟨_, _, hij'⟩ ↦ (hanti i j hij).asymm hij'
  have h4231 : ω.AvoidsPattern perm4231 := (avoidsPattern_perm4231_iff ω).mpr
    fun _ j k _ _ hjk _ ⟨_, hjk', _⟩ ↦ (hanti j k hjk).asymm hjk'
  have h45321 : ω.AvoidsPattern perm45321 := (avoidsPattern_perm45321_iff ω).mpr
    fun i j _ _ _ hij _ _ _ ⟨_, _, _, hij'⟩ ↦ (hanti i j hij).asymm hij'
  have h54312 : ω.AvoidsPattern perm54312 := (avoidsPattern_perm54312_iff ω).mpr
    fun _ _ _ l m _ _ _ hlm ⟨hlm', _⟩ ↦ (hanti l m hlm).asymm hlm'
  have h4321 : ω.ContainsPattern perm4321 := (containsPattern_perm4321_iff ω).mpr
    ⟨2, 3, 4, 5, by decide, by decide, by decide,
      hanti 4 5 (by decide), hanti 3 4 (by decide), hanti 2 3 (by decide)⟩
  have hmid34 : Is4321Mid ω 3 4 := (is4321Mid_def ω 3 4).mpr
    ⟨2, 5, by decide, by decide, by decide,
      hanti 4 5 (by decide), hanti 3 4 (by decide), hanti 2 3 (by decide)⟩
  have hmax : ∀ a b : Fin 6, Is4321Mid ω a b → PairLexLe (a, b) (3, 4) := by
    intro a b hab
    obtain ⟨i₁, i₄, h1a, hab', hb4, _⟩ := (is4321Mid_def ω a b).mp hab
    have h1av : i₁.val < a.val := h1a
    have habv : a.val < b.val := hab'
    have hb4v : b.val < i₄.val := hb4
    have hi4lt : i₄.val < 6 := i₄.isLt
    rw [pairLexLe_iff]; dsimp only
    by_cases ha : a < 3
    · exact Or.inl ha
    · have ha3 : a.val ≥ 3 := Fin.le_def.mp (not_lt.mp ha)
      exact Or.inr ⟨Fin.ext (by omega), Fin.le_def.mpr (by omega)⟩
  have hrm : rightmost32 ω h4321 = (3, 4) := rightmost32_eq_of_isMaximal ω h4321 hmid34 hmax
  have hrm1 : (rightmost32 ω h4321).1 = 3 := congrArg Prod.fst hrm
  have hrm2 : (rightmost32 ω h4321).2 = 4 := congrArg Prod.snd hrm
  have hev : ∀ k : Fin 6, k < 3 → psi ω h4321 k = ω k := fun k hk ↦
    psi_apply_of_ne ω h4321 (by rw [hrm1]; exact hk.ne) (by rw [hrm2]; omega)
  have h3 : psi ω h4321 3 = ω 4 := by simpa only [hrm1, hrm2] using psi_apply_left ω h4321
  have h4 : psi ω h4321 4 = ω 3 := by simpa only [hrm1, hrm2] using psi_apply_right ω h4321
  refine ⟨(avoidsPatternSet_targetPatternSet_iff ω).mpr ⟨h3412, h4231, h45321, h54312⟩,
    rightmost32LeftOfLeftmost23_of_avoids_perm4231 h4231, h4321,
    (containsPattern_perm54312_iff (psi ω h4321)).mpr
      ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide,
        by rw [h3, h4]; exact hanti 3 4 (by decide),
        by rw [h4, hev 2 (by decide)]; exact hanti 2 3 (by decide),
        by rw [hev 2 (by decide), hev 1 (by decide)]; exact hanti 1 2 (by decide),
        by rw [hev 1 (by decide), hev 0 (by decide)]; exact hanti 0 1 (by decide)⟩⟩

/-- Counterexample showing that prioritizing the `2`-entry before the `3`-entry when selecting a
rightmost `32`-pair of `4321` fails monotonicity of `rightmost32` under swapping: on `653241`
(`ofWord [5, 4, 2, 1, 3, 0]`), `ω` avoids `3412`, `45321`, and `54312` and satisfies
`Rightmost32LeftOfLeftmost23`, `(1, 4)` is maximal with the second coordinate prioritized first,
yet swapping `(1, 4)` leaves a `4321` pattern at `32`-pair `(2, 3)` lexicographically right of
`(1, 4)`. -/
theorem lemma4_2_proof_order_counterexample :
    let ω : Perm (Fin 6) := ofWord [5, 4, 2, 1, 3, 0] (by decide)
    let ω' : Perm (Fin 6) := ω * Equiv.swap 1 4
    ω.AvoidsPattern PatternPerm.perm3412 ∧
      ω.AvoidsPattern perm45321 ∧
      ω.AvoidsPattern perm54312 ∧
      Rightmost32LeftOfLeftmost23 ω ∧
      (Is4321Mid ω 1 4 ∧ ∀ a b : Fin 6, Is4321Mid ω a b → b ≤ 4 ∧ (b = 4 → a ≤ 1)) ∧
      Is4321Mid ω' 2 3 ∧
      PairLexLt (n := 6) (1, 4) (2, 3) := by
  dsimp only
  let ω : Perm (Fin 6) := ofWord [5, 4, 2, 1, 3, 0] (by decide)
  let ω' : Perm (Fin 6) := ω * Equiv.swap 1 4
  have hasc : ∀ x y : Fin 6, x < y → ω x < ω y → y = 4 ∧ (x = 2 ∨ x = 3) := by
    intro x y hxy hval
    fin_cases x <;> fin_cases y <;>
      first | exact absurd hxy (by decide) | exact absurd hval (by decide) | exact ⟨rfl, by decide⟩
  have h3412 : ω.AvoidsPattern PatternPerm.perm3412 := (avoidsPattern_perm3412_iff ω).mpr
    fun i j _ _ hij _ _ ⟨_, _, hijv⟩ ↦ by obtain ⟨rfl, _⟩ := hasc i j hij hijv; omega
  have h45321 : ω.AvoidsPattern perm45321 := (avoidsPattern_perm45321_iff ω).mpr
    fun i j _ _ _ hij _ _ _ ⟨_, _, _, hijv⟩ ↦ by obtain ⟨rfl, _⟩ := hasc i j hij hijv; omega
  have h54312 : ω.AvoidsPattern perm54312 := (avoidsPattern_perm54312_iff ω).mpr
    fun _ _ k l m _ _ hkl hlm ⟨hlmv, hmkv, _⟩ ↦ by
      obtain ⟨rfl, rfl | rfl⟩ := hasc l m hlm hlmv
      · omega
      · have hk2 : k = 2 := by omega
        subst hk2; exact absurd hmkv (by decide)
  have hmid32 : ∀ a b : Fin 6, Is4321Mid ω a b →
      (a ≤ 2 ∧ (a = 2 → b = 3)) ∧ b ≤ 4 ∧ (b = 4 → a ≤ 1) := by
    intro a b hab
    obtain ⟨i₁, i₄, h1a, hab', hb4, _, hba, _⟩ := (is4321Mid_def ω a b).mp hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab' (by decide) | exact absurd hba (by decide)
      | (have hi1 : i₁.val < 0 := h1a; exact absurd hi1 (by omega))
      | (have hi4 : 5 < i₄.val := hb4; exact absurd hi4 (by omega))
      | exact ⟨⟨by decide, fun h ↦ by revert h; decide⟩, by decide, fun h ↦ by revert h; decide⟩
  have hsep : Rightmost32LeftOfLeftmost23 ω := by
    rw [rightmost32LeftOfLeftmost23_def]
    intro a b c d hab hcd
    rw [pairLexLt_iff]
    obtain ⟨⟨ha2, ha23⟩, _⟩ := hmid32 a b hab
    obtain ⟨_, _, _, hcd', _, _, hcdv, _⟩ := (is4231Mid_def ω c d).mp hcd
    obtain ⟨rfl, rfl | rfl⟩ := hasc c d hcd' hcdv
    · by_cases hac : a < 2
      · exact Or.inl hac
      · have haeq : a = 2 := le_antisymm ha2 (not_lt.mp hac)
        exact Or.inr ⟨haeq, by dsimp only; rw [ha23 haeq]; decide⟩
    · exact Or.inl (lt_of_le_of_lt ha2 (by decide))
  exact ⟨h3412, h45321, h54312, hsep,
    ⟨(is4321Mid_def ω 1 4).mpr
        ⟨0, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      fun a b hab ↦ (hmid32 a b hab).2⟩,
    (is4321Mid_def ω' 2 3).mpr
      ⟨0, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    (pairLexLt_iff ((1 : Fin 6), 4) (2, 3)).mpr (Or.inl (by decide))⟩

end Counterexamples

/-! ### 2. Maximal witness `(i₁, i₃, i₂, i₄)` and the four region inequalities -/

section MaximalWitnessAndRegions

private def first4321Set {n : ℕ} (ω : Perm (Fin n)) (i₃ i₂ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n ↦
    a < i₃ ∧ ω i₃ < ω a ∧ ∃ d : Fin n, i₂ < d ∧ ω d < ω i₂

private def fourth4321Set {n : ℕ} (ω : Perm (Fin n)) (i₂ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun d : Fin n ↦ i₂ < d ∧ ω d < ω i₂

private lemma first4321Set_nonempty {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    (first4321Set ω (rightmost32 ω h).1 (rightmost32 ω h).2).Nonempty := by
  obtain ⟨a, d, ha, _, hd, hda, _, h3a⟩ :=
    (is4321Mid_def ω (rightmost32 ω h).1 (rightmost32 ω h).2).mp (rightmost32_is4321Mid ω h)
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, h3a, d, hd, hda⟩⟩

private lemma fourth4321Set_nonempty {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    (fourth4321Set ω (rightmost32 ω h).2).Nonempty := by
  obtain ⟨_, d, _, _, hd, hda, _⟩ :=
    (is4321Mid_def ω (rightmost32 ω h).1 (rightmost32 ω h).2).mp (rightmost32_is4321Mid ω h)
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd, hda⟩⟩

/-- Given `ω` containing `4321`, the maximal first index `i₁ < (rightmost32 ω h).1` completing
`rightmost32 ω h` to a `4321` pattern in `ω`. -/
def rightmost4321First {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) : Fin n :=
  (first4321Set ω (rightmost32 ω h).1 (rightmost32 ω h).2).max' (first4321Set_nonempty ω h)

/-- Given `ω` containing `4321`, the maximal fourth index `i₄ > (rightmost32 ω h).2` completing
`rightmost32 ω h` to a `4321` pattern in `ω`. -/
def rightmost4321Fourth {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) : Fin n :=
  (fourth4321Set ω (rightmost32 ω h).2).max' (fourth4321Set_nonempty ω h)

/-- `rightmost4321First ω h` lies strictly left of `(rightmost32 ω h).1`. -/
theorem rightmost4321First_lt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    rightmost4321First ω h < (rightmost32 ω h).1 :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (first4321Set_nonempty ω h))).2.1

/-- The value `ω (rightmost4321First ω h)` exceeds `ω (rightmost32 ω h).1`. -/
theorem rightmost4321First_val_gt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    ω (rightmost32 ω h).1 < ω (rightmost4321First ω h) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (first4321Set_nonempty ω h))).2.2.1

/-- `rightmost4321First ω h` is maximal among indices `< (rightmost32 ω h).1` with value
exceeding `ω (rightmost32 ω h).1`. -/
theorem le_rightmost4321First {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) {k : Fin n}
    (hk : k < (rightmost32 ω h).1) (hval : ω (rightmost32 ω h).1 < ω k) :
    k ≤ rightmost4321First ω h := by
  obtain ⟨_, d, _, _, hd, hda, _⟩ :=
    (is4321Mid_def ω (rightmost32 ω h).1 (rightmost32 ω h).2).mp (rightmost32_is4321Mid ω h)
  exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hval, d, hd, hda⟩)

/-- `rightmost4321Fourth ω h` lies strictly right of `(rightmost32 ω h).2`. -/
theorem lt_rightmost4321Fourth {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    (rightmost32 ω h).2 < rightmost4321Fourth ω h :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (fourth4321Set_nonempty ω h))).2.1

/-- The value `ω (rightmost4321Fourth ω h)` is smaller than `ω (rightmost32 ω h).2`. -/
theorem rightmost4321Fourth_val_lt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    ω (rightmost4321Fourth ω h) < ω (rightmost32 ω h).2 :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (fourth4321Set_nonempty ω h))).2.2

/-- `rightmost4321Fourth ω h` is maximal among indices `> (rightmost32 ω h).2` with value below
`ω (rightmost32 ω h).2`. -/
theorem le_rightmost4321Fourth {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) {d : Fin n}
    (hd : (rightmost32 ω h).2 < d) (hval : ω d < ω (rightmost32 ω h).2) :
    d ≤ rightmost4321Fourth ω h :=
  Finset.le_max' _ d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd, hval⟩)

/-- **Region 1 inequality** (box B1 is empty): any entry `k < i₁` satisfies `ω k < ω i₃` or
`ω i₁ < ω k`. -/
theorem psi_region1_ineq {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h45321 : ω.AvoidsPattern perm45321)
    {k : Fin n} (hk : k < rightmost4321First ω h4321) :
    ω k < ω (rightmost32 ω h4321).1 ∨ ω (rightmost4321First ω h4321) < ω k := by
  by_contra hnot
  push Not at hnot
  have hlt3 : ω (rightmost32 ω h4321).1 < ω k := lt_of_le_of_ne hnot.1
    fun heq ↦ (hk.trans (rightmost4321First_lt ω h4321)).ne.symm (ω.injective heq)
  have hlt1 : ω k < ω (rightmost4321First ω h4321) :=
    lt_of_le_of_ne hnot.2 fun heq ↦ hk.ne (ω.injective heq)
  exact (avoidsPattern_perm45321_iff ω).mp h45321 k (rightmost4321First ω h4321)
    (rightmost32 ω h4321).1 (rightmost32 ω h4321).2 (rightmost4321Fourth ω h4321)
    hk (rightmost4321First_lt ω h4321) (rightmost32_lt ω h4321) (lt_rightmost4321Fourth ω h4321)
    ⟨rightmost4321Fourth_val_lt ω h4321, rightmost32_val_lt ω h4321, hlt3, hlt1⟩

/-- **Region 2 inequality** (boxes A2, B2, C2, D2 are empty): any entry `i₁ < k < i₃` satisfies
`ω k < ω i₄`. -/
theorem psi_region2_ineq {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h45321 : ω.AvoidsPattern perm45321)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    {k : Fin n} (hk1 : rightmost4321First ω h4321 < k)
    (hk3 : k < (rightmost32 ω h4321).1) :
    ω k < ω (rightmost4321Fourth ω h4321) := by
  let i₁ := rightmost4321First ω h4321
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let i₄ := rightmost4321Fourth ω h4321
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  have h24 : i₂ < i₄ := lt_rightmost4321Fourth ω h4321
  have hv42 : ω i₄ < ω i₂ := rightmost4321Fourth_val_lt ω h4321
  have hv23 : ω i₂ < ω i₃ := rightmost32_val_lt ω h4321
  have hv31 : ω i₃ < ω i₁ := rightmost4321First_val_gt ω h4321
  by_contra hnot
  have h4k : ω i₄ < ω k := lt_of_le_of_ne (not_lt.mp hnot)
    fun heq ↦ ((hk3.trans h32).trans h24).ne (ω.injective heq.symm)
  rcases lt_or_gt_of_ne (fun heq ↦ hk3.ne (ω.injective heq)) with hk3v | h3kv
  · rcases lt_or_gt_of_ne (fun heq ↦ (hk3.trans h32).ne (ω.injective heq)) with hk2v | h2kv
    · have hmid : Is4231Mid ω k i₂ := (is4231Mid_def ω k i₂).mpr
        ⟨i₁, i₄, hk1, hk3.trans h32, h24, h4k, hk2v, hv23.trans hv31⟩
      exact pairLexLt_asymm ((rightmost32LeftOfLeftmost23_def ω).mp hsep i₃ i₂ k i₂
        (rightmost32_is4321Mid ω h4321) hmid) ((pairLexLt_iff _ _).mpr (Or.inl hk3))
    · have hmid : Is4231Mid ω k i₃ := (is4231Mid_def ω k i₃).mpr
        ⟨i₁, i₂, hk1, hk3, h32, h2kv, hk3v, hv31⟩
      exact pairLexLt_asymm ((rightmost32LeftOfLeftmost23_def ω).mp hsep i₃ i₂ k i₃
        (rightmost32_is4321Mid ω h4321) hmid) ((pairLexLt_iff _ _).mpr (Or.inl hk3))
  · rcases lt_or_gt_of_ne (fun heq ↦ hk1.ne.symm (ω.injective heq)) with _ | h1kv
    · exact hk1.not_ge (le_rightmost4321First ω h4321 hk3 h3kv)
    · exact (avoidsPattern_perm45321_iff ω).mp h45321 i₁ k i₃ i₂ i₄
        hk1 hk3 h32 h24 ⟨hv42, hv23, hv31, h1kv⟩

/-- **Region 3 inequality** (boxes B3 and C3 are empty): any entry `i₃ < k < i₂` satisfies
`ω k < ω i₂` or `ω i₁ < ω k`. -/
theorem psi_region3_ineq {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    {k : Fin n} (hk3 : (rightmost32 ω h4321).1 < k)
    (hk2 : k < (rightmost32 ω h4321).2) :
    ω k < ω (rightmost32 ω h4321).2 ∨ ω (rightmost4321First ω h4321) < ω k := by
  by_contra hnot
  push Not at hnot
  have h2k : ω (rightmost32 ω h4321).2 < ω k :=
    lt_of_le_of_ne hnot.1 (fun heq ↦ hk2.ne.symm (ω.injective heq))
  have hk1 : ω k < ω (rightmost4321First ω h4321) := lt_of_le_of_ne hnot.2
    fun heq ↦ ((rightmost4321First_lt ω h4321).trans hk3).ne.symm (ω.injective heq)
  have hmid : Is4321Mid ω k (rightmost32 ω h4321).2 :=
    (is4321Mid_def ω k (rightmost32 ω h4321).2).mpr
      ⟨rightmost4321First ω h4321, rightmost4321Fourth ω h4321,
        (rightmost4321First_lt ω h4321).trans hk3, hk2, lt_rightmost4321Fourth ω h4321,
        rightmost4321Fourth_val_lt ω h4321, h2k, hk1⟩
  exact (not_pairLexLt_iff_pairLexLe (rightmost32 ω h4321) (k, (rightmost32 ω h4321).2)).mpr
    (le_rightmost32 ω h4321 hmid) ((pairLexLt_iff _ _).mpr (Or.inl hk3))

/-- **Region 4 inequality** (boxes C4, D4, E4, D5, E5 are empty): any entry `k > i₂` with
`k ≠ i₄` satisfies `ω i₂ < ω k`, and if `k < i₄` then `ω i₃ < ω k`. -/
theorem psi_region4_ineq {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h54312 : NoTerminal54312 ω)
    {k : Fin n} (hk2 : (rightmost32 ω h4321).2 < k)
    (hk4 : k ≠ rightmost4321Fourth ω h4321) :
    ω (rightmost32 ω h4321).2 < ω k ∧
      (k < rightmost4321Fourth ω h4321 → ω (rightmost32 ω h4321).1 < ω k) := by
  let i₁ := rightmost4321First ω h4321
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let i₄ := rightmost4321Fourth ω h4321
  have h13 : i₁ < i₃ := rightmost4321First_lt ω h4321
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  have hv42 : ω i₄ < ω i₂ := rightmost4321Fourth_val_lt ω h4321
  have hv23 : ω i₂ < ω i₃ := rightmost32_val_lt ω h4321
  have hv31 : ω i₃ < ω i₁ := rightmost4321First_val_gt ω h4321
  have h2kv : ω i₂ < ω k := by
    by_contra hnot
    have hk2v : ω k < ω i₂ :=
      lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ hk2.ne.symm (ω.injective heq))
    have hki4 : k < i₄ := lt_of_le_of_ne (le_rightmost4321Fourth ω h4321 hk2 hk2v) hk4
    rcases lt_or_gt_of_ne (fun heq ↦ hk4 (ω.injective heq)) with hk4v | h4kv
    · obtain ⟨f, h4f, hfk⟩ := (noTerminal54312_def ω).mp h54312 i₁ i₃ i₂ k i₄
        h13 h32 hk2 hki4 hk4v hv42 hv23 hv31
      exact h4f.not_ge (le_rightmost4321Fourth ω h4321 ((lt_rightmost4321Fourth ω h4321).trans h4f)
        ((hfk.trans hk4v).trans hv42))
    · have hmid : Is4321Mid ω i₃ k := (is4321Mid_def ω i₃ k).mpr
        ⟨i₁, i₄, h13, h32.trans hk2, hki4, h4kv, hk2v.trans hv23, hv31⟩
      exact (not_pairLexLt_iff_pairLexLe (rightmost32 ω h4321) (i₃, k)).mpr
        (le_rightmost32 ω h4321 hmid) ((pairLexLt_iff _ _).mpr (Or.inr ⟨rfl, hk2⟩))
  refine ⟨h2kv, fun hki4 ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun heq ↦ (h32.trans hk2).ne.symm (ω.injective heq)) with hk3v | h3kv
  · have hmid : Is4321Mid ω i₃ k := (is4321Mid_def ω i₃ k).mpr
      ⟨i₁, i₄, h13, h32.trans hk2, hki4, hv42.trans h2kv, hk3v, hv31⟩
    exact False.elim ((not_pairLexLt_iff_pairLexLe (rightmost32 ω h4321) (i₃, k)).mpr
      (le_rightmost32 ω h4321 hmid) ((pairLexLt_iff _ _).mpr (Or.inr ⟨rfl, hk2⟩)))
  · exact h3kv

end MaximalWitnessAndRegions

/-! ### 3. Repaired Lemma 4.2 -/

section RepairedLemma4_2

private lemma omega_in_rowC {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    {x : Fin n} (hx3 : x ≠ (rightmost32 ω h4321).1) (hx2 : x ≠ (rightmost32 ω h4321).2)
    (hlo : ω (rightmost32 ω h4321).2 < ω x) (hhi : ω x < ω (rightmost32 ω h4321).1) :
    x < rightmost4321First ω h4321 ∨ rightmost4321Fourth ω h4321 < x := by
  rcases lt_trichotomy x (rightmost4321First ω h4321) with h1 | rfl | h1
  · exact Or.inl h1
  · exact absurd (hhi.trans (rightmost4321First_val_gt ω h4321)) (lt_irrefl _)
  · rcases lt_trichotomy x (rightmost32 ω h4321).1 with h3 | rfl | h3
    · exact absurd ((psi_region2_ineq h4321 h45321 hsep h1 h3).trans
        (rightmost4321Fourth_val_lt ω h4321)) (lt_asymm hlo)
    · exact absurd rfl hx3
    · rcases lt_trichotomy x (rightmost32 ω h4321).2 with h2 | rfl | h2
      · rcases psi_region3_ineq h4321 h3 h2 with hlt | hgt
        · exact absurd hlt (lt_asymm hlo)
        · exact absurd (hhi.trans ((rightmost4321First_val_gt ω h4321).trans hgt)) (lt_irrefl _)
      · exact absurd rfl hx2
      · rcases lt_trichotomy x (rightmost4321Fourth ω h4321) with h4 | rfl | h4
        · exact absurd ((psi_region4_ineq h4321 h54312 h2 h4.ne).2 h4) (lt_asymm hhi)
        · exact absurd (hlo.trans (rightmost4321Fourth_val_lt ω h4321)) (lt_irrefl _)
        · exact Or.inr h4

private lemma not_C1_and_D3E3 {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    {x y : Fin n} (hx1 : x < rightmost4321First ω h4321)
    (hxlo : ω (rightmost32 ω h4321).2 < ω x) (hxhi : ω x < ω (rightmost32 ω h4321).1)
    (hy3 : (rightmost32 ω h4321).1 < y) (hy2 : y < (rightmost32 ω h4321).2)
    (hyv : ω y < ω (rightmost32 ω h4321).2) : False :=
  (avoidsPattern_perm3412_iff ω).mp h3412 x (rightmost4321First ω h4321) y
    (rightmost32 ω h4321).2 hx1 ((rightmost4321First_lt ω h4321).trans hy3) hy2
    ⟨hyv, hxlo, hxhi.trans (rightmost4321First_val_gt ω h4321)⟩

private lemma not_C5_and_A3 {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    {x y : Fin n} (hx2 : (rightmost32 ω h4321).2 < x)
    (hxlo : ω (rightmost32 ω h4321).2 < ω x) (hxhi : ω x < ω (rightmost32 ω h4321).1)
    (hy3 : (rightmost32 ω h4321).1 < y) (hy2 : y < (rightmost32 ω h4321).2)
    (hyv : ω (rightmost4321First ω h4321) < ω y) : False :=
  (avoidsPattern_perm3412_iff ω).mp h3412 (rightmost32 ω h4321).1 y
    (rightmost32 ω h4321).2 x hy3 hy2 hx2
    ⟨hxlo, hxhi, (rightmost4321First_val_gt ω h4321).trans hyv⟩

private lemma psi_no_col3_of_rowC {n m : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    {pos : Fin m → Fin n} (hmono : StrictMono pos)
    (hinc : ∀ r s t : Fin m, r < s → psi ω h4321 (pos r) < psi ω h4321 (pos s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (psi ω h4321 (pos r) < psi ω h4321 (pos t) ∧
          psi ω h4321 (pos t) < psi ω h4321 (pos s)))
    {r₀ tC : Fin m}
    (hr₀ : pos r₀ = (rightmost32 ω h4321).1 ∨ pos r₀ = (rightmost32 ω h4321).2)
    (hC1 : pos tC ≠ (rightmost32 ω h4321).1) (hC2 : pos tC ≠ (rightmost32 ω h4321).2)
    (hClo : ω (rightmost32 ω h4321).2 < ω (pos tC))
    (hChi : ω (pos tC) < ω (rightmost32 ω h4321).1) :
    ∀ u : Fin m, ¬ ((rightmost32 ω h4321).1 < pos u ∧ pos u < (rightmost32 ω h4321).2) := by
  let i₁ := rightmost4321First ω h4321
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let ω' := psi ω h4321
  intro u ⟨hu3, hu2⟩
  have hwC : ω' (pos tC) = ω (pos tC) := psi_apply_of_ne ω h4321 hC1 hC2
  have hwu : ω' (pos u) = ω (pos u) := psi_apply_of_ne ω h4321 hu3.ne.symm hu2.ne
  rcases omega_in_rowC h4321 h45321 h54312 hsep hC1 hC2 hClo hChi with hC1x | hC5x
  · have hA3 : ω i₁ < ω (pos u) := (psi_region3_ineq h4321 hu3 hu2).resolve_left
      fun h ↦ not_C1_and_D3E3 h4321 h3412 hC1x hClo hChi hu3 hu2 h
    have hCu : tC < u := hmono.lt_iff_lt.mp (hC1x.trans ((rightmost4321First_lt ω h4321).trans hu3))
    have hltCu : ω' (pos tC) < ω' (pos u) := by
      rw [hwC, hwu]; exact hChi.trans ((rightmost4321First_val_gt ω h4321).trans hA3)
    rcases hr₀ with hr3 | hr2
    · exact (hinc tC u r₀ hCu hltCu).1
        ⟨hmono.lt_iff_lt.mp (by rw [hr3]; exact hC1x.trans (rightmost4321First_lt ω h4321)),
         hmono.lt_iff_lt.mp (by rw [hr3]; exact hu3)⟩
    · have hwr : ω' (pos r₀) = ω i₃ := by rw [hr2]; exact psi_apply_right ω h4321
      exact (hinc tC u r₀ hCu hltCu).2
        ⟨by rw [hwC, hwr]; exact hChi,
         by rw [hwr, hwu]; exact (rightmost4321First_val_gt ω h4321).trans hA3⟩
  · have hD3 : ω (pos u) < ω i₂ := (psi_region3_ineq h4321 hu3 hu2).resolve_right
      fun h ↦ not_C5_and_A3 h4321 h3412 ((lt_rightmost4321Fourth ω h4321).trans hC5x)
        hClo hChi hu3 hu2 h
    have huC : u < tC :=
      hmono.lt_iff_lt.mp (hu2.trans ((lt_rightmost4321Fourth ω h4321).trans hC5x))
    have hltuC : ω' (pos u) < ω' (pos tC) := by rw [hwu, hwC]; exact hD3.trans hClo
    rcases hr₀ with hr3 | hr2
    · have hwr : ω' (pos r₀) = ω i₂ := by rw [hr3]; exact psi_apply_left ω h4321
      exact (hinc u tC r₀ huC hltuC).2
        ⟨by rw [hwu, hwr]; exact hD3, by rw [hwr, hwC]; exact hClo⟩
    · exact (hinc u tC r₀ huC hltuC).1
        ⟨hmono.lt_iff_lt.mp (by rw [hr2]; exact hu2),
         hmono.lt_iff_lt.mp (by rw [hr2]; exact (lt_rightmost4321Fourth ω h4321).trans hC5x)⟩

private lemma psi_transfer_noRowC {n m : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321) {pos : Fin m → Fin n} (hmono : StrictMono pos)
    (hnotboth : ¬ ((rightmost32 ω h4321).1 ∈ Set.range pos ∧
        (rightmost32 ω h4321).2 ∈ Set.range pos))
    (hC : ∀ t : Fin m, ¬ (ω (rightmost32 ω h4321).2 < ω (pos t) ∧
        ω (pos t) < ω (rightmost32 ω h4321).1)) :
    ∀ a b : Fin m, ω (pos a) < ω (pos b) ↔ psi ω h4321 (pos a) < psi ω h4321 (pos b) := by
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  have hv23 : ω i₂ < ω i₃ := rightmost32_val_lt ω h4321
  have hcmp : ∀ t : Fin m, pos t ≠ i₃ → pos t ≠ i₂ →
      (ω (pos t) < ω i₃ ↔ ω (pos t) < ω i₂) ∧ (ω i₃ < ω (pos t) ↔ ω i₂ < ω (pos t)) :=
    fun t ht3 ht2 ↦
      ⟨⟨fun h ↦ lt_of_le_of_ne (not_lt.mp fun hgt ↦ hC t ⟨hgt, h⟩) (fun e ↦ ht2 (ω.injective e)),
        fun h ↦ h.trans hv23⟩,
       ⟨fun h ↦ hv23.trans h,
        fun h ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ hC t ⟨h, hlt⟩)
          fun e ↦ ht3 (ω.injective e.symm)⟩⟩
  intro a b
  by_cases hab : a = b
  · subst hab; simp
  · have hpab : pos a ≠ pos b := hmono.injective.ne hab
    by_cases ha3 : pos a = i₃
    · have hb3 : pos b ≠ i₃ := fun heq ↦ hpab (ha3.trans heq.symm)
      have hb2 : pos b ≠ i₂ := fun heq ↦ hnotboth ⟨⟨a, ha3⟩, ⟨b, heq⟩⟩
      rw [ha3, psi_apply_left ω h4321, psi_apply_of_ne ω h4321 hb3 hb2]
      exact (hcmp b hb3 hb2).2
    · by_cases ha2 : pos a = i₂
      · have hb2 : pos b ≠ i₂ := fun heq ↦ hpab (ha2.trans heq.symm)
        have hb3 : pos b ≠ i₃ := fun heq ↦ hnotboth ⟨⟨b, heq⟩, ⟨a, ha2⟩⟩
        rw [ha2, psi_apply_right ω h4321, psi_apply_of_ne ω h4321 hb3 hb2]
        exact (hcmp b hb3 hb2).2.symm
      · by_cases hb3 : pos b = i₃
        · rw [hb3, psi_apply_left ω h4321, psi_apply_of_ne ω h4321 ha3 ha2]
          exact (hcmp a ha3 ha2).1
        · by_cases hb2 : pos b = i₂
          · rw [hb2, psi_apply_right ω h4321, psi_apply_of_ne ω h4321 ha3 ha2]
            exact (hcmp a ha3 ha2).1.symm
          · rw [psi_apply_of_ne ω h4321 ha3 ha2, psi_apply_of_ne ω h4321 hb3 hb2]

private lemma psi_pattern_transfer {n m : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321)
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    {pos : Fin m → Fin n} (hmono : StrictMono pos)
    (hinc : ∀ r s t : Fin m, r < s → psi ω h4321 (pos r) < psi ω h4321 (pos s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (psi ω h4321 (pos r) < psi ω h4321 (pos t) ∧
          psi ω h4321 (pos t) < psi ω h4321 (pos s)))
    (hnotboth : ¬ ((rightmost32 ω h4321).1 ∈ Set.range pos ∧
        (rightmost32 ω h4321).2 ∈ Set.range pos)) :
    ∃ pos₀ : Fin m → Fin n,
      StrictMono pos₀ ∧
      (∀ a b : Fin m, ω (pos₀ a) < ω (pos₀ b) ↔ psi ω h4321 (pos a) < psi ω h4321 (pos b)) ∧
      ((pos₀ = pos ∧
          ((rightmost32 ω h4321).1 ∈ Set.range pos ∨ (rightmost32 ω h4321).2 ∈ Set.range pos →
            ∀ t : Fin m, ¬ (ω (rightmost32 ω h4321).2 < ω (pos t) ∧
              ω (pos t) < ω (rightmost32 ω h4321).1))) ∨
        (∃ r₀ : Fin m, pos r₀ = (rightmost32 ω h4321).1 ∧
          pos₀ = (fun t ↦ if t = r₀ then (rightmost32 ω h4321).2 else pos t) ∧
          ∀ u : Fin m, ¬ ((rightmost32 ω h4321).1 < pos u ∧ pos u < (rightmost32 ω h4321).2)) ∨
        (∃ r₀ : Fin m, pos r₀ = (rightmost32 ω h4321).2 ∧
          pos₀ = (fun t ↦ if t = r₀ then (rightmost32 ω h4321).1 else pos t) ∧
          ∀ u : Fin m, ¬ ((rightmost32 ω h4321).1 < pos u ∧
            pos u < (rightmost32 ω h4321).2))) := by
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let ω' := psi ω h4321
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  by_cases hC : ∃ tC : Fin m, ω i₂ < ω (pos tC) ∧ ω (pos tC) < ω i₃
  · rcases hC with ⟨tC, hClo, hChi⟩
    have hC3 : pos tC ≠ i₃ := fun heq ↦ (heq ▸ hChi).false
    have hC2 : pos tC ≠ i₂ := fun heq ↦ (heq ▸ hClo).false
    by_cases hr3 : i₃ ∈ Set.range pos
    · rcases hr3 with ⟨r₀, hr₀⟩
      have hi2_out : i₂ ∉ Set.range pos := fun hr2 ↦ hnotboth ⟨⟨r₀, hr₀⟩, hr2⟩
      have hnoCol3 := psi_no_col3_of_rowC h4321 h3412 h45321 h54312 hsep hmono hinc
        (Or.inl hr₀) hC3 hC2 hClo hChi
      let pos₀ : Fin m → Fin n := fun t ↦ if t = r₀ then i₂ else pos t
      refine ⟨pos₀, fun a b hab ↦ ?_, fun a b ↦ ?_, Or.inr (Or.inl ⟨r₀, hr₀, rfl, hnoCol3⟩)⟩
      · have hpa : pos a < pos b := hmono hab
        by_cases ha : a = r₀
        · subst ha; dsimp only [pos₀]; rw [ite_eq_left rfl, ite_eq_right hab.ne.symm]
          have hra : pos a = (rightmost32 ω h4321).1 := hr₀
          exact (lt_or_gt_of_ne fun e ↦ hi2_out ⟨b, e⟩).resolve_left
            fun h ↦ hnoCol3 b ⟨hra ▸ hpa, h⟩
        · by_cases hb : b = r₀
          · subst hb; dsimp only [pos₀]; rw [ite_eq_right ha, ite_eq_left rfl]
            exact (hr₀ ▸ hpa).trans h32
          · dsimp only [pos₀]; rw [ite_eq_right ha, ite_eq_right hb]; exact hpa
      · have hev : ∀ t, ω (pos₀ t) = ω' (pos t) := fun t ↦ by
          by_cases ht : t = r₀
          · subst ht; dsimp only [pos₀]; rw [ite_eq_left rfl, hr₀]
            exact (psi_apply_left ω h4321).symm
          · dsimp only [pos₀]; rw [ite_eq_right ht]
            exact (psi_apply_of_ne ω h4321 (fun e ↦ ht (hmono.injective (e.trans hr₀.symm)))
              (fun e ↦ hi2_out ⟨t, e⟩)).symm
        rw [hev a, hev b]
    · by_cases hr2 : i₂ ∈ Set.range pos
      · rcases hr2 with ⟨r₀, hr₀⟩
        have hnoCol3 := psi_no_col3_of_rowC h4321 h3412 h45321 h54312 hsep hmono hinc
          (Or.inr hr₀) hC3 hC2 hClo hChi
        let pos₀ : Fin m → Fin n := fun t ↦ if t = r₀ then i₃ else pos t
        refine ⟨pos₀, fun a b hab ↦ ?_, fun a b ↦ ?_, Or.inr (Or.inr ⟨r₀, hr₀, rfl, hnoCol3⟩)⟩
        · have hpa : pos a < pos b := hmono hab
          by_cases ha : a = r₀
          · subst ha; dsimp only [pos₀]; rw [ite_eq_left rfl, ite_eq_right hab.ne.symm]
            exact h32.trans (hr₀ ▸ hpa)
          · by_cases hb : b = r₀
            · subst hb; dsimp only [pos₀]; rw [ite_eq_right ha, ite_eq_left rfl]
              have hrb : pos b = (rightmost32 ω h4321).2 := hr₀
              exact (lt_or_gt_of_ne fun e ↦ hr3 ⟨a, e⟩).resolve_right
                fun h ↦ hnoCol3 a ⟨h, hrb ▸ hpa⟩
            · dsimp only [pos₀]; rw [ite_eq_right ha, ite_eq_right hb]; exact hpa
        · have hev : ∀ t, ω (pos₀ t) = ω' (pos t) := fun t ↦ by
            by_cases ht : t = r₀
            · subst ht; dsimp only [pos₀]; rw [ite_eq_left rfl, hr₀]
              exact (psi_apply_right ω h4321).symm
            · dsimp only [pos₀]; rw [ite_eq_right ht]
              exact (psi_apply_of_ne ω h4321 (fun e ↦ hr3 ⟨t, e⟩)
                (fun e ↦ ht (hmono.injective (e.trans hr₀.symm)))).symm
          rw [hev a, hev b]
      · refine ⟨pos, hmono, fun a b ↦ ?_,
            Or.inl ⟨rfl, fun hm ↦ hm.elim (absurd · hr3) (absurd · hr2)⟩⟩
        have hev : ∀ t, ω (pos t) = ω' (pos t) := fun t ↦
          (psi_apply_of_ne ω h4321 (fun e ↦ hr3 ⟨t, e⟩) (fun e ↦ hr2 ⟨t, e⟩)).symm
        rw [hev a, hev b]
  · have hC' : ∀ t : Fin m, ¬ (ω i₂ < ω (pos t) ∧ ω (pos t) < ω i₃) := fun t ht ↦ hC ⟨t, ht⟩
    exact ⟨pos, hmono, psi_transfer_noRowC h4321 hmono hnotboth hC', Or.inl ⟨rfl, fun _ ↦ hC'⟩⟩

private lemma incPairs_perm3412 {n : ℕ} (ω' : Perm (Fin n)) {i j k l : Fin n}
    (hklv : ω' k < ω' l) (hliv : ω' l < ω' i) (hijv : ω' i < ω' j)
    {r s : Fin 4} (hrs : r < s) (hval : ω' (pos4 i j k l r) < ω' (pos4 i j k l s)) :
    (r = 0 ∧ s = 1) ∨ (r = 2 ∧ s = 3) := by
  fin_cases r <;> fin_cases s <;>
    first
    | exact absurd hrs (by decide) | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    | (dsimp only [pos4] at hval; rw [Fin.lt_def] at hklv hliv hijv hval; omega)

private lemma consecInc_perm3412 {n : ℕ} (ω' : Perm (Fin n)) {i j k l : Fin n}
    (hklv : ω' k < ω' l) (hliv : ω' l < ω' i) (hijv : ω' i < ω' j) :
    ∀ r s t : Fin 4, r < s → ω' (pos4 i j k l r) < ω' (pos4 i j k l s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (ω' (pos4 i j k l r) < ω' (pos4 i j k l t) ∧
          ω' (pos4 i j k l t) < ω' (pos4 i j k l s)) := by
  intro r s t hrs hval
  rcases incPairs_perm3412 ω' hklv hliv hijv hrs hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases t <;> constructor <;>
    first | exact fun h ↦ absurd h (by decide)
          | (intro h; dsimp only [pos4] at h; rw [Fin.lt_def] at hklv hliv hijv h; omega)

private lemma incPairs_perm4231 {n : ℕ} (ω' : Perm (Fin n)) {i₁ i₂ i₃ i₄ : Fin n}
    (h42 : ω' i₄ < ω' i₂) (h23 : ω' i₂ < ω' i₃) (h31 : ω' i₃ < ω' i₁)
    {r s : Fin 4} (hrs : r < s) (hval : ω' (pos4 i₁ i₂ i₃ i₄ r) < ω' (pos4 i₁ i₂ i₃ i₄ s)) :
    r = 1 ∧ s = 2 := by
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) | exact ⟨rfl, rfl⟩
          | (dsimp only [pos4] at hval; rw [Fin.lt_def] at h42 h23 h31 hval; omega)

private lemma consecInc_perm4231 {n : ℕ} (ω' : Perm (Fin n)) {i₁ i₂ i₃ i₄ : Fin n}
    (h42 : ω' i₄ < ω' i₂) (h23 : ω' i₂ < ω' i₃) (h31 : ω' i₃ < ω' i₁) :
    ∀ r s t : Fin 4, r < s → ω' (pos4 i₁ i₂ i₃ i₄ r) < ω' (pos4 i₁ i₂ i₃ i₄ s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (ω' (pos4 i₁ i₂ i₃ i₄ r) < ω' (pos4 i₁ i₂ i₃ i₄ t) ∧
          ω' (pos4 i₁ i₂ i₃ i₄ t) < ω' (pos4 i₁ i₂ i₃ i₄ s)) := by
  intro r s t hrs hval
  obtain ⟨rfl, rfl⟩ := incPairs_perm4231 ω' h42 h23 h31 hrs hval
  fin_cases t <;> constructor <;>
    first | exact fun h ↦ absurd h (by decide)
          | (intro h; dsimp only [pos4] at h; rw [Fin.lt_def] at h42 h23 h31 h; omega)

private lemma incPairs_perm4321 {n : ℕ} (ω' : Perm (Fin n)) {i₁ i₃ i₂ i₄ : Fin n}
    (h42 : ω' i₄ < ω' i₂) (h23 : ω' i₂ < ω' i₃) (h31 : ω' i₃ < ω' i₁)
    {r s : Fin 4} (hrs : r < s) (hval : ω' (pos4 i₁ i₃ i₂ i₄ r) < ω' (pos4 i₁ i₃ i₂ i₄ s)) :
    False := by
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide)
          | (dsimp only [pos4] at hval; rw [Fin.lt_def] at h42 h23 h31 hval; omega)

private lemma consecInc_perm4321 {n : ℕ} (ω' : Perm (Fin n)) {i₁ i₃ i₂ i₄ : Fin n}
    (h42 : ω' i₄ < ω' i₂) (h23 : ω' i₂ < ω' i₃) (h31 : ω' i₃ < ω' i₁) :
    ∀ r s t : Fin 4, r < s → ω' (pos4 i₁ i₃ i₂ i₄ r) < ω' (pos4 i₁ i₃ i₂ i₄ s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (ω' (pos4 i₁ i₃ i₂ i₄ r) < ω' (pos4 i₁ i₃ i₂ i₄ t) ∧
          ω' (pos4 i₁ i₃ i₂ i₄ t) < ω' (pos4 i₁ i₃ i₂ i₄ s)) :=
  fun _ _ _ hrs hval ↦ absurd (incPairs_perm4321 ω' h42 h23 h31 hrs hval) False.elim

private lemma incPairs_perm45321 {n : ℕ} (ω' : Perm (Fin n)) {a b c d e : Fin n}
    (hed : ω' e < ω' d) (hdc : ω' d < ω' c) (hca : ω' c < ω' a) (hab : ω' a < ω' b)
    {r s : Fin 5} (hrs : r < s) (hval : ω' (pos5 a b c d e r) < ω' (pos5 a b c d e s)) :
    r = 0 ∧ s = 1 := by
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) | exact ⟨rfl, rfl⟩
          | (dsimp only [pos5] at hval; rw [Fin.lt_def] at hed hdc hca hab hval; omega)

private lemma consecInc_perm45321 {n : ℕ} (ω' : Perm (Fin n)) {a b c d e : Fin n}
    (hed : ω' e < ω' d) (hdc : ω' d < ω' c) (hca : ω' c < ω' a) (hab : ω' a < ω' b) :
    ∀ r s t : Fin 5, r < s → ω' (pos5 a b c d e r) < ω' (pos5 a b c d e s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (ω' (pos5 a b c d e r) < ω' (pos5 a b c d e t) ∧
          ω' (pos5 a b c d e t) < ω' (pos5 a b c d e s)) := by
  intro r s t hrs hval
  obtain ⟨rfl, rfl⟩ := incPairs_perm45321 ω' hed hdc hca hab hrs hval
  fin_cases t <;> constructor <;>
    first | exact fun h ↦ absurd h (by decide)
          | (intro h; dsimp only [pos5] at h; rw [Fin.lt_def] at hed hdc hca hab h; omega)

private lemma incPairs_perm54312 {n : ℕ} (ω' : Perm (Fin n)) {a b c d e : Fin n}
    (hde : ω' d < ω' e) (hec : ω' e < ω' c) (hcb : ω' c < ω' b) (hba : ω' b < ω' a)
    {r s : Fin 5} (hrs : r < s) (hval : ω' (pos5 a b c d e r) < ω' (pos5 a b c d e s)) :
    r = 3 ∧ s = 4 := by
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) | exact ⟨rfl, rfl⟩
          | (dsimp only [pos5] at hval; rw [Fin.lt_def] at hde hec hcb hba hval; omega)

private lemma consecInc_perm54312 {n : ℕ} (ω' : Perm (Fin n)) {a b c d e : Fin n}
    (hde : ω' d < ω' e) (hec : ω' e < ω' c) (hcb : ω' c < ω' b) (hba : ω' b < ω' a) :
    ∀ r s t : Fin 5, r < s → ω' (pos5 a b c d e r) < ω' (pos5 a b c d e s) →
      ¬ (r < t ∧ t < s) ∧
      ¬ (ω' (pos5 a b c d e r) < ω' (pos5 a b c d e t) ∧
          ω' (pos5 a b c d e t) < ω' (pos5 a b c d e s)) := by
  intro r s t hrs hval
  obtain ⟨rfl, rfl⟩ := incPairs_perm54312 ω' hde hec hcb hba hrs hval
  fin_cases t <;> constructor <;>
    first | exact fun h ↦ absurd h (by decide)
          | (intro h; dsimp only [pos5] at h; rw [Fin.lt_def] at hde hec hcb hba h; omega)

/-- Assuming `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, the single-step image `psi ω h4321` avoids `3412`. -/
theorem lemma4_2_avoids_perm3412 {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    (psi ω h4321).AvoidsPattern PatternPerm.perm3412 := by
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let i₄ := rightmost4321Fourth ω h4321
  let ω' := psi ω h4321
  have hw_left : ω' i₃ = ω i₂ := psi_apply_left ω h4321
  have hw_right : ω' i₂ = ω i₃ := psi_apply_right ω h4321
  have hw_ne : ∀ {x : Fin n}, x ≠ i₃ → x ≠ i₂ → ω' x = ω x :=
    fun hx3 hx2 ↦ psi_apply_of_ne ω h4321 hx3 hx2
  have hreg4 : ∀ {x : Fin n}, i₂ < x → x ≠ i₄ → ω i₂ < ω x :=
    fun hx2 hx4 ↦ (psi_region4_ineq h4321 h54312 hx2 hx4).1
  rw [avoidsPattern_perm3412_iff]
  intro i j k l hij hjk hkl ⟨hklv, hliv, hijv⟩
  let pos := pos4 i j k l
  have hmono : StrictMono pos := strictMono_pos4_iff.mpr ⟨hij, hjk, hkl⟩
  by_cases hboth : i₃ ∈ Set.range pos ∧ i₂ ∈ Set.range pos
  · rcases hboth with ⟨⟨r3, hr3⟩, ⟨r2, hr2⟩⟩
    have hr32 : r3 < r2 := hmono.lt_iff_lt.mp (by rw [hr3, hr2]; exact rightmost32_lt ω h4321)
    have hvr32 : ω' (pos r3) < ω' (pos r2) := by
      rw [hr3, hr2, hw_left, hw_right]; exact rightmost32_val_lt ω h4321
    rcases incPairs_perm3412 ω' hklv hliv hijv hr32 hvr32 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [pos, pos4] at hr3 hr2
      have hwk : ω k < ω i₂ := by
        rw [← hw_ne (hr3 ▸ hij.trans hjk).ne.symm (hr2 ▸ hjk).ne.symm, ← hw_left, ← hr3]
        exact hklv.trans hliv
      have hwl : ω l < ω i₂ := by
        rw [← hw_ne (hr3 ▸ (hij.trans hjk).trans hkl).ne.symm (hr2 ▸ hjk.trans hkl).ne.symm,
          ← hw_left, ← hr3]
        exact hliv
      by_cases hk4 : k = i₄
      · exact (hreg4 ((hr2 ▸ hjk).trans hkl) (hk4 ▸ hkl.ne.symm)).asymm hwl
      · exact (hreg4 (hr2 ▸ hjk) hk4).asymm hwk
    · dsimp only [pos, pos4] at hr3 hr2
      have hi3 : i ≠ i₃ := (hr3 ▸ hij.trans hjk).ne
      have hi2 : i ≠ i₂ := (hr2 ▸ (hij.trans hjk).trans hkl).ne
      have h3i : ω i₃ < ω i := by rw [← hw_right, ← hr2, ← hw_ne hi3 hi2]; exact hliv
      have hijw : ω i < ω j := by
        rw [← hw_ne hi3 hi2, ← hw_ne (hr3 ▸ hjk).ne (hr2 ▸ hjk.trans hkl).ne]; exact hijv
      exact (avoidsPattern_perm45321_iff ω).mp h45321 i j i₃ i₂ i₄
        hij (hr3 ▸ hjk) (rightmost32_lt ω h4321) (lt_rightmost4321Fourth ω h4321)
        ⟨rightmost4321Fourth_val_lt ω h4321, rightmost32_val_lt ω h4321, h3i, hijw⟩
  · obtain ⟨pos₀, hmono₀, hval₀, _⟩ := psi_pattern_transfer h4321 h3412 h45321 h54312 hsep
      hmono (consecInc_perm3412 ω' hklv hliv hijv) hboth
    exact (avoidsPattern_perm3412_iff ω).mp h3412 (pos₀ 0) (pos₀ 1) (pos₀ 2) (pos₀ 3)
      (hmono₀ (by decide)) (hmono₀ (by decide)) (hmono₀ (by decide))
      ⟨(hval₀ 2 3).mpr hklv, (hval₀ 3 0).mpr hliv, (hval₀ 0 1).mpr hijv⟩

/-- Assuming `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, `psi ω h4321` contains a `4231` pattern whose lexicographically
leftmost `23`-pair equals `rightmost32 ω h4321`. -/
theorem lemma4_2_leftmost23 {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    ∃ h4231 : (psi ω h4321).ContainsPattern perm4231,
      leftmost23 (psi ω h4321) h4231 = rightmost32 ω h4321 := by
  let i₁ := rightmost4321First ω h4321
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let i₄ := rightmost4321Fourth ω h4321
  let ω' := psi ω h4321
  have h13 : i₁ < i₃ := rightmost4321First_lt ω h4321
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  have h24 : i₂ < i₄ := lt_rightmost4321Fourth ω h4321
  have hw1 : ω' i₁ = ω i₁ := psi_apply_of_ne ω h4321 h13.ne (h13.trans h32).ne
  have hw4 : ω' i₄ = ω i₄ := psi_apply_of_ne ω h4321 (h32.trans h24).ne.symm h24.ne.symm
  have hmid : Is4231Mid ω' i₃ i₂ := (is4231Mid_def ω' i₃ i₂).mpr ⟨i₁, i₄, h13, h32, h24,
    by rw [hw4, psi_apply_left ω h4321]; exact rightmost4321Fourth_val_lt ω h4321,
    by rw [psi_apply_left ω h4321, psi_apply_right ω h4321]; exact rightmost32_val_lt ω h4321,
    by rw [psi_apply_right ω h4321, hw1]; exact rightmost4321First_val_gt ω h4321⟩
  have h4231 : ω'.ContainsPattern perm4231 :=
    (containsPattern_perm4231_iff_exists_is4231Mid ω').mpr ⟨i₃, i₂, hmid⟩
  refine ⟨h4231, leftmost23_eq_of_isMinimal ω' h4231 hmid fun c d hcd ↦ ?_⟩
  by_contra hnot
  have hlt_cd : PairLexLt (c, d) (i₃, i₂) := by
    by_contra hnot2; exact hnot ((not_pairLexLt_iff_pairLexLe (c, d) (i₃, i₂)).mp hnot2)
  obtain ⟨q₁, q₄, h1c, hcd', hd4, h4cv, hcdv, hd1v⟩ := (is4231Mid_def ω' c d).mp hcd
  let pos := pos4 q₁ c d q₄
  have hmono : StrictMono pos := strictMono_pos4_iff.mpr ⟨h1c, hcd', hd4⟩
  have hnotboth : ¬ (i₃ ∈ Set.range pos ∧ i₂ ∈ Set.range pos) := by
    rintro ⟨⟨r3, hr3⟩, ⟨r2, hr2⟩⟩
    have hr32 : r3 < r2 := hmono.lt_iff_lt.mp (by rw [hr3, hr2]; exact h32)
    have hvr32 : ω' (pos r3) < ω' (pos r2) := by
      rw [hr3, hr2, psi_apply_left ω h4321, psi_apply_right ω h4321]
      exact rightmost32_val_lt ω h4321
    obtain ⟨rfl, rfl⟩ := incPairs_perm4231 ω' h4cv hcdv hd1v hr32 hvr32
    dsimp only [pos, pos4] at hr3 hr2; rw [hr3, hr2] at hlt_cd
    exact pairLexLt_irrefl (i₃, i₂) hlt_cd
  obtain ⟨pos₀, hmono₀, hval₀, hkind⟩ := psi_pattern_transfer h4321 h3412 h45321 h54312 hsep
    hmono (consecInc_perm4231 ω' h4cv hcdv hd1v) hnotboth
  have hmid₀ : Is4231Mid ω (pos₀ 1) (pos₀ 2) := (is4231Mid_def ω (pos₀ 1) (pos₀ 2)).mpr
    ⟨pos₀ 0, pos₀ 3, hmono₀ (by decide), hmono₀ (by decide), hmono₀ (by decide),
      (hval₀ 3 1).mpr h4cv, (hval₀ 1 2).mpr hcdv, (hval₀ 2 0).mpr hd1v⟩
  have hsep₀ : PairLexLt (i₃, i₂) (pos₀ 1, pos₀ 2) :=
    (rightmost32LeftOfLeftmost23_def ω).mp hsep i₃ i₂ (pos₀ 1) (pos₀ 2)
      (rightmost32_is4321Mid ω h4321) hmid₀
  refine pairLexLt_asymm (?_ : PairLexLt (pos₀ 1, pos₀ 2) (i₃, i₂)) hsep₀
  rcases hkind with ⟨heq, _⟩ | ⟨r₀, hr₀, heq, hnoCol3⟩ | ⟨r₀, hr₀, heq, _⟩
  · rw [heq]; exact hlt_cd
  · rw [heq]
    rcases (pairLexLt_iff _ _).mp hlt_cd with hc3 | ⟨rfl, hd2⟩
    · have hne1 : (1 : Fin 4) ≠ r₀ := fun h ↦ hc3.ne (by rw [← h] at hr₀; exact hr₀)
      dsimp only; rw [ite_eq_right hne1]; exact (pairLexLt_iff _ _).mpr (Or.inl hc3)
    · exact absurd ⟨hcd', hd2⟩ (hnoCol3 2)
  · rw [heq]
    refine pairLexLt_of_le_of_lt (?_ : PairLexLe _ (c, d)) hlt_cd
    dsimp only [pos, pos4]
    by_cases h1 : (1 : Fin 4) = r₀
    · have hc2 : c = i₂ := by simpa only [pos, pos4, ← h1] using hr₀
      rw [ite_eq_left h1, ite_eq_right (h1 ▸ (by decide : (2 : Fin 4) ≠ 1))]
      exact pairLexLe_of_lt ((pairLexLt_iff _ _).mpr (Or.inl (hc2 ▸ h32)))
    · by_cases h2 : (2 : Fin 4) = r₀
      · have hd2 : d = i₂ := by simpa only [pos, pos4, ← h2] using hr₀
        rw [ite_eq_right h1, ite_eq_left h2]
        exact pairLexLe_of_lt ((pairLexLt_iff _ _).mpr (Or.inr ⟨rfl, hd2 ▸ h32⟩))
      · rw [ite_eq_right h1, ite_eq_right h2]; exact pairLexLe_refl (c, d)

/-- Applying `phi` at `leftmost23 (psi ω h4321) h4231 = rightmost32 ω h4321` recovers `ω`. -/
theorem phi_psi_eq {n : ℕ} (ω : Perm (Fin n))
    (h4321 : ω.ContainsPattern perm4321)
    (h4231 : (psi ω h4321).ContainsPattern perm4231)
    (heq : leftmost23 (psi ω h4321) h4231 = rightmost32 ω h4321) :
    phi (psi ω h4321) h4231 = ω := by
  rw [phi_def, heq, psi_def, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Assuming `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, every `4321` pattern in `psi ω h4321` has its `rightmost32`
strictly lexicographically left of `rightmost32 ω h4321`. -/
theorem lemma4_2_rightmost32_lt {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    ∀ h4321' : (psi ω h4321).ContainsPattern perm4321,
      PairLexLt (rightmost32 (psi ω h4321) h4321') (rightmost32 ω h4321) := by
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let ω' := psi ω h4321
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  intro h4321'
  by_contra hnot
  have hle_ab : PairLexLe (i₃, i₂) (rightmost32 ω' h4321') :=
    (not_pairLexLt_iff_pairLexLe (rightmost32 ω' h4321') (i₃, i₂)).mp hnot
  obtain ⟨q₁, q₄, h1a, hab, hb4, h4bv, hba, ha1⟩ :=
    (is4321Mid_def ω' (rightmost32 ω' h4321').1 (rightmost32 ω' h4321').2).mp
      (rightmost32_is4321Mid ω' h4321')
  let a := (rightmost32 ω' h4321').1
  let b := (rightmost32 ω' h4321').2
  let pos := pos4 q₁ a b q₄
  have hmono : StrictMono pos := strictMono_pos4_iff.mpr ⟨h1a, hab, hb4⟩
  have hnotboth : ¬ (i₃ ∈ Set.range pos ∧ i₂ ∈ Set.range pos) := by
    rintro ⟨⟨r3, hr3⟩, ⟨r2, hr2⟩⟩
    have hr32 : r3 < r2 := hmono.lt_iff_lt.mp (by rw [hr3, hr2]; exact h32)
    have hvr32 : ω' (pos r3) < ω' (pos r2) := by
      rw [hr3, hr2, psi_apply_left ω h4321, psi_apply_right ω h4321]
      exact rightmost32_val_lt ω h4321
    exact incPairs_perm4321 ω' h4bv hba ha1 hr32 hvr32
  obtain ⟨pos₀, hmono₀, hval₀, hkind⟩ := psi_pattern_transfer h4321 h3412 h45321 h54312 hsep
    hmono (consecInc_perm4321 ω' h4bv hba ha1) hnotboth
  have hle₀ : PairLexLe (pos₀ 1, pos₀ 2) (i₃, i₂) := le_rightmost32 ω h4321
    ((is4321Mid_def ω (pos₀ 1) (pos₀ 2)).mpr
      ⟨pos₀ 0, pos₀ 3, hmono₀ (by decide), hmono₀ (by decide), hmono₀ (by decide),
        (hval₀ 3 2).mpr h4bv, (hval₀ 2 1).mpr hba, (hval₀ 1 0).mpr ha1⟩)
  rcases hkind with ⟨heq, _⟩ | ⟨r₀, hr₀, heq, _⟩ | ⟨r₀, hr₀, heq, _⟩
  · rw [heq] at hle₀
    have heqab : (a, b) = (i₃, i₂) := pairLexLe_antisymm hle₀ hle_ab
    exact hnotboth ⟨⟨1, congrArg Prod.fst heqab⟩, ⟨2, congrArg Prod.snd heqab⟩⟩
  · rw [heq] at hle₀; dsimp only [pos, pos4] at hle₀
    refine (not_pairLexLt_iff_pairLexLe _ _).mpr hle₀ (pairLexLt_of_le_of_lt hle_ab ?_)
    by_cases h1 : (1 : Fin 4) = r₀
    · have ha3 : a = i₃ := by simpa only [pos, pos4, ← h1] using hr₀
      rw [ite_eq_left h1, ite_eq_right (h1 ▸ (by decide : (2 : Fin 4) ≠ 1))]
      exact (pairLexLt_iff _ _).mpr (Or.inl (ha3 ▸ h32 : a < i₂))
    · by_cases h2 : (2 : Fin 4) = r₀
      · have hb3 : b = i₃ := by simpa only [pos, pos4, ← h2] using hr₀
        rw [ite_eq_right h1, ite_eq_left h2]
        exact (pairLexLt_iff _ _).mpr (Or.inr ⟨rfl, (hb3 ▸ h32 : b < i₂)⟩)
      · rw [ite_eq_right h1, ite_eq_right h2] at hle₀
        exact absurd (congrArg Prod.fst (pairLexLe_antisymm hle₀ hle_ab))
          (hr₀ ▸ hmono.injective.ne h1)
  · rw [heq] at hle₀; dsimp only [pos, pos4] at hle₀
    refine (not_pairLexLt_iff_pairLexLe _ _).mpr hle₀ ?_
    by_cases h1 : (1 : Fin 4) = r₀
    · have ha2 : a = i₂ := by simpa only [pos, pos4, ← h1] using hr₀
      rw [ite_eq_left h1, ite_eq_right (h1 ▸ (by decide : (2 : Fin 4) ≠ 1))]
      exact (pairLexLt_iff _ _).mpr (Or.inr ⟨rfl, ha2 ▸ hab⟩)
    · by_cases h2 : (2 : Fin 4) = r₀
      · have hb2 : b = i₂ := by simpa only [pos, pos4, ← h2] using hr₀
        rw [ite_eq_right h1, ite_eq_left h2]
        rcases hle_ab with h3a | ⟨h3a, _⟩
        · exact (pairLexLt_iff _ _).mpr (Or.inl h3a)
        · exact absurd ⟨⟨1, h3a.symm⟩, ⟨2, hb2⟩⟩ hnotboth
      · rw [ite_eq_right h1, ite_eq_right h2] at hle₀
        exact absurd (congrArg Prod.snd (pairLexLe_antisymm hle₀ hle_ab))
          (hr₀ ▸ hmono.injective.ne h2)

/-- Assuming `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, `psi ω h4321` preserves `Rightmost32LeftOfLeftmost23`. -/
theorem lemma4_2_separated {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    Rightmost32LeftOfLeftmost23 (psi ω h4321) := by
  rw [rightmost32LeftOfLeftmost23_def]
  intro a b c d hab hcd
  have h4321' : (psi ω h4321).ContainsPattern perm4321 :=
    (containsPattern_perm4321_iff_exists_is4321Mid _).mpr ⟨a, b, hab⟩
  obtain ⟨h4231', hleft⟩ := lemma4_2_leftmost23 h3412 h45321 h54312 hsep h4321
  exact pairLexLt_of_le_of_lt (le_rightmost32 (psi ω h4321) h4321' hab)
    (pairLexLt_of_lt_of_le (lemma4_2_rightmost32_lt h3412 h45321 h54312 hsep h4321 h4321')
      (by rw [← hleft]; exact leftmost23_le (psi ω h4321) h4231' hcd))

/-- Assuming `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, `psi ω h4321` avoids `45321`. -/
theorem lemma4_2_avoids_perm45321 {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    (psi ω h4321).AvoidsPattern perm45321 := by
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let i₄ := rightmost4321Fourth ω h4321
  let ω' := psi ω h4321
  have hw_left : ω' i₃ = ω i₂ := psi_apply_left ω h4321
  have hw_right : ω' i₂ = ω i₃ := psi_apply_right ω h4321
  have hw_ne : ∀ {x : Fin n}, x ≠ i₃ → x ≠ i₂ → ω' x = ω x :=
    fun hx3 hx2 ↦ psi_apply_of_ne ω h4321 hx3 hx2
  have hreg4 : ∀ {x : Fin n}, i₂ < x → x ≠ i₄ → ω i₂ < ω x :=
    fun hx2 hx4 ↦ (psi_region4_ineq h4321 h54312 hx2 hx4).1
  rw [avoidsPattern_perm45321_iff]
  intro a b c d e hab hbc hcd hde ⟨hed, hdc, hca, habv⟩
  let pos := pos5 a b c d e
  have hmono : StrictMono pos := strictMono_pos5_iff.mpr ⟨hab, hbc, hcd, hde⟩
  by_cases hboth : i₃ ∈ Set.range pos ∧ i₂ ∈ Set.range pos
  · rcases hboth with ⟨⟨r3, hr3⟩, ⟨r2, hr2⟩⟩
    have hr32 : r3 < r2 := hmono.lt_iff_lt.mp (by rw [hr3, hr2]; exact rightmost32_lt ω h4321)
    have hvr32 : ω' (pos r3) < ω' (pos r2) := by
      rw [hr3, hr2, hw_left, hw_right]; exact rightmost32_val_lt ω h4321
    obtain ⟨rfl, rfl⟩ := incPairs_perm45321 ω' hed hdc hca habv hr32 hvr32
    dsimp only [pos, pos5] at hr3 hr2
    have hwc : ω c < ω i₂ := by
      rw [← hw_ne (hr3 ▸ hab.trans hbc).ne.symm (hr2 ▸ hbc).ne.symm, ← hw_left, ← hr3]; exact hca
    have hwd : ω d < ω i₂ := by
      rw [← hw_ne (hr3 ▸ (hab.trans hbc).trans hcd).ne.symm (hr2 ▸ hbc.trans hcd).ne.symm,
        ← hw_left, ← hr3]
      exact hdc.trans hca
    by_cases hc4 : c = i₄
    · exact (hreg4 ((hr2 ▸ hbc).trans hcd) (hc4 ▸ hcd.ne.symm)).asymm hwd
    · exact (hreg4 (hr2 ▸ hbc) hc4).asymm hwc
  · obtain ⟨pos₀, hmono₀, hval₀, _⟩ := psi_pattern_transfer h4321 h3412 h45321 h54312 hsep
      hmono (consecInc_perm45321 ω' hed hdc hca habv) hboth
    exact (avoidsPattern_perm45321_iff ω).mp h45321
      (pos₀ 0) (pos₀ 1) (pos₀ 2) (pos₀ 3) (pos₀ 4)
      (hmono₀ (by decide)) (hmono₀ (by decide)) (hmono₀ (by decide)) (hmono₀ (by decide))
      ⟨(hval₀ 4 3).mpr hed, (hval₀ 3 2).mpr hdc, (hval₀ 2 0).mpr hca, (hval₀ 0 1).mpr habv⟩

private lemma noTerminal54312_at_i3 {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321) (h54312 : NoTerminal54312 ω)
    {a b c d e : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hdev : psi ω h4321 d < psi ω h4321 e) (hecv : psi ω h4321 e < psi ω h4321 c)
    (hcbv : psi ω h4321 c < psi ω h4321 b) (hba : psi ω h4321 b < psi ω h4321 a)
    (hd3 : d = (rightmost32 ω h4321).1)
    (hnotboth : ¬ ((rightmost32 ω h4321).1 ∈ Set.range (pos5 a b c d e) ∧
        (rightmost32 ω h4321).2 ∈ Set.range (pos5 a b c d e)))
    (hnoC : ∀ t : Fin 5, ¬ (ω (rightmost32 ω h4321).2 < ω (pos5 a b c d e t) ∧
        ω (pos5 a b c d e t) < ω (rightmost32 ω h4321).1)) :
    ∃ q₅ : Fin n, e < q₅ ∧ psi ω h4321 q₅ < psi ω h4321 d := by
  have he3 : e ≠ (rightmost32 ω h4321).1 := (hd3 ▸ hde).ne.symm
  have hwe : psi ω h4321 e = ω e :=
    psi_apply_of_ne ω h4321 he3 fun heq2 ↦ hnotboth ⟨⟨3, hd3⟩, ⟨4, heq2⟩⟩
  have h2e : ω (rightmost32 ω h4321).2 < ω e := by
    rw [← hwe, ← psi_apply_left ω h4321, ← hd3]; exact hdev
  have h3e : ω (rightmost32 ω h4321).1 < ω e := lt_of_le_of_ne
    (not_lt.mp fun hlt ↦ hnoC 4 ⟨h2e, hlt⟩) fun heq3 ↦ he3 (ω.injective heq3.symm)
  rcases lt_trichotomy e (rightmost4321Fourth ω h4321) with he4 | rfl | he4
  · refine ⟨rightmost4321Fourth ω h4321, he4, ?_⟩
    rw [psi_apply_of_ne ω h4321
        ((rightmost32_lt ω h4321).trans (lt_rightmost4321Fourth ω h4321)).ne.symm
        (lt_rightmost4321Fourth ω h4321).ne.symm,
      hd3, psi_apply_left ω h4321]
    exact rightmost4321Fourth_val_lt ω h4321
  · exact absurd ((rightmost4321Fourth_val_lt ω h4321).trans h2e) (lt_irrefl _)
  · have he2' : (rightmost32 ω h4321).2 < e := (lt_rightmost4321Fourth ω h4321).trans he4
    have hwa : psi ω h4321 a = ω a := psi_apply_of_ne ω h4321
      (hd3 ▸ (hab.trans hbc).trans hcd).ne (fun h ↦ hnotboth ⟨⟨3, hd3⟩, ⟨0, h⟩⟩)
    have hwb : psi ω h4321 b = ω b := psi_apply_of_ne ω h4321
      (hd3 ▸ hbc.trans hcd).ne (fun h ↦ hnotboth ⟨⟨3, hd3⟩, ⟨1, h⟩⟩)
    have hwc : psi ω h4321 c = ω c := psi_apply_of_ne ω h4321
      (hd3 ▸ hcd).ne (fun h ↦ hnotboth ⟨⟨3, hd3⟩, ⟨2, h⟩⟩)
    obtain ⟨f', hef', hf2'⟩ := (noTerminal54312_def ω).mp h54312 a b c (rightmost32 ω h4321).2 e
      hab hbc (hcd.trans (hd3 ▸ rightmost32_lt ω h4321)) he2'
      ((rightmost32_val_lt ω h4321).trans h3e)
      (by rw [← hwe, ← hwc]; exact hecv) (by rw [← hwc, ← hwb]; exact hcbv)
      (by rw [← hwb, ← hwa]; exact hba)
    refine ⟨f', hef', ?_⟩
    rw [psi_apply_of_ne ω h4321
        ((rightmost32_lt ω h4321).trans (he2'.trans hef')).ne.symm (he2'.trans hef').ne.symm,
      hd3, psi_apply_left ω h4321]
    exact hf2'

private lemma noTerminal54312_e_at_i2 {n : ℕ} {ω : Perm (Fin n)}
    (h4321 : ω.ContainsPattern perm4321) (h54312 : NoTerminal54312 ω)
    {a b c d e : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hecv : psi ω h4321 e < psi ω h4321 c) (hcbv : psi ω h4321 c < psi ω h4321 b)
    (hba : psi ω h4321 b < psi ω h4321 a)
    (he2 : e = (rightmost32 ω h4321).2)
    (hnotboth : ¬ ((rightmost32 ω h4321).1 ∈ Set.range (pos5 a b c d e) ∧
        (rightmost32 ω h4321).2 ∈ Set.range (pos5 a b c d e))) :
    ∃ q₅ : Fin n, e < q₅ ∧ psi ω h4321 q₅ < psi ω h4321 d := by
  have hd3 : d ≠ (rightmost32 ω h4321).1 := fun heq3 ↦ hnotboth ⟨⟨3, heq3⟩, ⟨4, he2⟩⟩
  have hd2 : d ≠ (rightmost32 ω h4321).2 := he2 ▸ hde.ne
  have hdw : psi ω h4321 d = ω d := psi_apply_of_ne ω h4321 hd3 hd2
  rcases lt_or_gt_of_ne (fun heq2 ↦ hd2 (ω.injective heq2)) with hd2v | h2dv
  · have hwa : psi ω h4321 a = ω a := psi_apply_of_ne ω h4321
      (fun h ↦ hnotboth ⟨⟨0, h⟩, ⟨4, he2⟩⟩) (he2 ▸ ((hab.trans hbc).trans hcd).trans hde).ne
    have hwb : psi ω h4321 b = ω b := psi_apply_of_ne ω h4321
      (fun h ↦ hnotboth ⟨⟨1, h⟩, ⟨4, he2⟩⟩) (he2 ▸ (hbc.trans hcd).trans hde).ne
    have hwc : psi ω h4321 c = ω c := psi_apply_of_ne ω h4321
      (fun h ↦ hnotboth ⟨⟨2, h⟩, ⟨4, he2⟩⟩) (he2 ▸ hcd.trans hde).ne
    obtain ⟨f', hf2', hfd'⟩ := (noTerminal54312_def ω).mp h54312 a b c d (rightmost32 ω h4321).2
      hab hbc hcd (he2 ▸ hde) hd2v
      ((rightmost32_val_lt ω h4321).trans
        (by rw [← psi_apply_right ω h4321, ← he2, ← hwc]; exact hecv))
      (by rw [← hwc, ← hwb]; exact hcbv) (by rw [← hwb, ← hwa]; exact hba)
    refine ⟨f', he2 ▸ hf2', ?_⟩
    rw [psi_apply_of_ne ω h4321 ((rightmost32_lt ω h4321).trans hf2').ne.symm hf2'.ne.symm, hdw]
    exact hfd'
  · refine ⟨rightmost4321Fourth ω h4321, he2 ▸ lt_rightmost4321Fourth ω h4321, ?_⟩
    rw [psi_apply_of_ne ω h4321
        ((rightmost32_lt ω h4321).trans (lt_rightmost4321Fourth ω h4321)).ne.symm
        (lt_rightmost4321Fourth ω h4321).ne.symm, hdw]
    exact (rightmost4321Fourth_val_lt ω h4321).trans h2dv

/-- Assuming `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, `psi ω h4321` preserves `NoTerminal54312`. -/
theorem lemma4_2_noTerminal54312 {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    NoTerminal54312 (psi ω h4321) := by
  let i₃ := (rightmost32 ω h4321).1
  let i₂ := (rightmost32 ω h4321).2
  let i₄ := rightmost4321Fourth ω h4321
  let ω' := psi ω h4321
  have h32 : i₃ < i₂ := rightmost32_lt ω h4321
  have h24 : i₂ < i₄ := lt_rightmost4321Fourth ω h4321
  have hw_left : ω' i₃ = ω i₂ := psi_apply_left ω h4321
  have hw_right : ω' i₂ = ω i₃ := psi_apply_right ω h4321
  have hw_ne : ∀ {x : Fin n}, x ≠ i₃ → x ≠ i₂ → ω' x = ω x :=
    fun hx3 hx2 ↦ psi_apply_of_ne ω h4321 hx3 hx2
  have hw_lift : ∀ f q₄ q₃ : Fin n, q₄ < f → ω f < ω q₃ →
      q₃ ≠ i₃ → q₃ ≠ i₂ → ∃ q₅ : Fin n, q₄ < q₅ ∧ ω' q₅ < ω' q₃ := by
    intro f q₄ q₃ h4f hfq hq33 hq32
    have hq3w : ω' q₃ = ω q₃ := hw_ne hq33 hq32
    by_cases hf3 : f = i₃
    · exact ⟨i₂, h4f.trans (hf3 ▸ h32), by rw [hw_right, hq3w]; exact hf3 ▸ hfq⟩
    · by_cases hf2 : f = i₂
      · refine ⟨i₄, h4f.trans (hf2 ▸ h24), ?_⟩
        rw [hw_ne (h32.trans h24).ne.symm h24.ne.symm, hq3w]
        have hv42 : ω i₄ < ω i₂ := rightmost4321Fourth_val_lt ω h4321
        exact hv42.trans (hf2 ▸ hfq)
      · exact ⟨f, h4f, by rw [hw_ne hf3 hf2, hq3w]; exact hfq⟩
  rw [noTerminal54312_def]
  intro a b c d e hab hbc hcd hde hdev hecv hcbv hba
  let pos := pos5 a b c d e
  have hmono : StrictMono pos := strictMono_pos5_iff.mpr ⟨hab, hbc, hcd, hde⟩
  by_cases hboth : i₃ ∈ Set.range pos ∧ i₂ ∈ Set.range pos
  · rcases hboth with ⟨⟨r3, hr3⟩, ⟨r2, hr2⟩⟩
    have hr32 : r3 < r2 := hmono.lt_iff_lt.mp (by rw [hr3, hr2]; exact h32)
    have hvr32 : ω' (pos r3) < ω' (pos r2) := by
      rw [hr3, hr2, hw_left, hw_right]; exact rightmost32_val_lt ω h4321
    obtain ⟨rfl, rfl⟩ := incPairs_perm54312 ω' hdev hecv hcbv hba hr32 hvr32
    dsimp only [pos, pos5] at hr3 hr2
    refine ⟨i₄, hr2 ▸ h24, ?_⟩
    rw [hw_ne (h32.trans h24).ne.symm h24.ne.symm, hr3, hw_left]
    exact rightmost4321Fourth_val_lt ω h4321
  · obtain ⟨pos₀, hmono₀, hval₀, hkind⟩ := psi_pattern_transfer h4321 h3412 h45321 h54312 hsep
      hmono (consecInc_perm54312 ω' hdev hecv hcbv hba) hboth
    obtain ⟨f, h4f, hfq⟩ := (noTerminal54312_def ω).mp h54312
      (pos₀ 0) (pos₀ 1) (pos₀ 2) (pos₀ 3) (pos₀ 4)
      (hmono₀ (by decide)) (hmono₀ (by decide)) (hmono₀ (by decide)) (hmono₀ (by decide))
      ((hval₀ 3 4).mpr hdev) ((hval₀ 4 2).mpr hecv) ((hval₀ 2 1).mpr hcbv) ((hval₀ 1 0).mpr hba)
    have h_gt_i2 : ∀ (hq3 : i₂ < e) (hval_f : ω f < ω' d),
        e < f → ∃ q₅ : Fin n, e < q₅ ∧ ω' q₅ < ω' d := fun hq3 hval_f h4f' ↦
      ⟨f, h4f',
        by rw [hw_ne (h32.trans (hq3.trans h4f')).ne.symm (hq3.trans h4f').ne.symm]; exact hval_f⟩
    rcases hkind with ⟨heq, hnoC⟩ | ⟨r₀, hr₀, heq, _⟩ | ⟨r₀, hr₀, heq, _⟩
    · rw [heq] at h4f hfq; dsimp only [pos, pos5] at h4f hfq
      by_cases hd3 : d = i₃
      · exact noTerminal54312_at_i3 h4321 h54312 hab hbc hcd hde hdev hecv hcbv hba hd3 hboth
          (hnoC (Or.inl ⟨3, hd3⟩))
      · by_cases hd2 : d = i₂
        · exact h_gt_i2 (hd2 ▸ hde)
            (by rw [hd2, hw_right]; exact hfq.trans (hd2 ▸ rightmost32_val_lt ω h4321)) h4f
        · exact hw_lift f e d h4f hfq hd3 hd2
    · rw [heq] at h4f hfq; dsimp only [pos, pos5] at h4f hfq
      by_cases h3 : r₀ = 3
      · subst h3; dsimp only [pos, pos5] at hr₀; rw [ite_eq_left rfl] at hfq
        have he_gt : i₂ < e := by
          have hlt := hmono₀ (by decide : (3 : Fin 5) < 4)
          rw [heq] at hlt; dsimp only [pos, pos5] at hlt
          rw [ite_eq_left rfl, ite_eq_right (by decide : (4 : Fin 5) ≠ 3)] at hlt; exact hlt
        exact h_gt_i2 he_gt (by rw [hr₀, hw_left]; exact hfq) h4f
      · by_cases h4 : r₀ = 4
        · subst h4; dsimp only [pos, pos5] at hr₀
          have he3 : e = i₃ := hr₀
          rw [ite_eq_left rfl] at h4f; rw [ite_eq_right (by decide : (3 : Fin 5) ≠ 4)] at hfq
          exact hw_lift f e d (h4f.trans' (he3 ▸ h32)) hfq
            (he3 ▸ hde.ne) (fun heq2 ↦ hboth ⟨⟨4, hr₀⟩, ⟨3, heq2⟩⟩)
        · rw [ite_eq_right (Ne.symm h4)] at h4f; rw [ite_eq_right (Ne.symm h3)] at hfq
          exact hw_lift f e d h4f hfq (fun heq3 ↦ h3 (hmono.injective (hr₀.trans heq3.symm)))
            (fun heq2 ↦ hboth ⟨⟨r₀, hr₀⟩, ⟨3, heq2⟩⟩)
    · rw [heq] at h4f hfq; dsimp only [pos, pos5] at h4f hfq
      by_cases h3 : r₀ = 3
      · subst h3; dsimp only [pos, pos5] at hr₀; rw [ite_eq_left rfl] at hfq
        have hd2 : d = i₂ := hr₀
        exact h_gt_i2 (hd2 ▸ hde) (by rw [hd2, hw_right]; exact hfq) h4f
      · by_cases h4 : r₀ = 4
        · subst h4; dsimp only [pos, pos5] at hr₀
          exact noTerminal54312_e_at_i2 h4321 h54312 hab hbc hcd hde hecv hcbv hba hr₀ hboth
        · rw [ite_eq_right (Ne.symm h4)] at h4f; rw [ite_eq_right (Ne.symm h3)] at hfq
          exact hw_lift f e d h4f hfq (fun heq3 ↦ hboth ⟨⟨3, heq3⟩, ⟨r₀, hr₀⟩⟩)
            (fun heq2 ↦ h3 (hmono.injective (hr₀.trans heq2.symm)))

/-- Bundled single-step invariants for `psi ω h4321`: if `ω` avoids `3412` and `45321`, satisfies
`NoTerminal54312` and `Rightmost32LeftOfLeftmost23`, and contains `4321`, then `psi ω h4321` avoids
`3412` and `45321`, sends `rightmost32 ω h4321` to `leftmost23 (psi ω h4321) h4231`, decreases
every `rightmost32` strictly in `PairLexLt`, and preserves `Rightmost32LeftOfLeftmost23` and
`NoTerminal54312`. -/
theorem lemma4_2 {n : ℕ} {ω : Perm (Fin n)}
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω)
    (h4321 : ω.ContainsPattern perm4321) :
    (psi ω h4321).AvoidsPattern PatternPerm.perm3412 ∧
      (∃ h4231 : (psi ω h4321).ContainsPattern perm4231,
        leftmost23 (psi ω h4321) h4231 = rightmost32 ω h4321) ∧
      (∀ h4321' : (psi ω h4321).ContainsPattern perm4321,
        PairLexLt (rightmost32 (psi ω h4321) h4321') (rightmost32 ω h4321)) ∧
      Rightmost32LeftOfLeftmost23 (psi ω h4321) ∧
      (psi ω h4321).AvoidsPattern perm45321 ∧
      NoTerminal54312 (psi ω h4321) :=
  ⟨lemma4_2_avoids_perm3412 h3412 h45321 h54312 hsep h4321,
   lemma4_2_leftmost23 h3412 h45321 h54312 hsep h4321,
   lemma4_2_rightmost32_lt h3412 h45321 h54312 hsep h4321,
   lemma4_2_separated h3412 h45321 h54312 hsep h4321,
   lemma4_2_avoids_perm45321 h3412 h45321 h54312 hsep h4321,
   lemma4_2_noTerminal54312 h3412 h45321 h54312 hsep h4321⟩

end RepairedLemma4_2

/-! ### 4. Theorem 4.3: injectivity and image of `backwardPsi` -/

section Theorem4_3

/-- Under `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, `forwardPhi` inverts `backwardPsi` back to `forwardPhi ω`. -/
theorem forwardPhi_backwardPsi_of_invariant {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω) :
    forwardPhi (backwardPsi ω) = forwardPhi ω := by
  induction hk : lexBelowCard ω using Nat.strong_induction_on generalizing ω with
  | _ k ih =>
    by_cases h4321 : ω.ContainsPattern perm4321
    · rw [backwardPsi_of_contains ω h4321]
      obtain ⟨h3412', ⟨h4231', hleft⟩, _, hsep', h45321', h54312'⟩ :=
        lemma4_2 h3412 h45321 h54312 hsep h4321
      rw [ih (lexBelowCard (psi ω h4321)) (hk ▸ lexBelowCard_psi_lt ω h4321) (psi ω h4321)
        h3412' h45321' h54312' hsep' rfl]
      rw [forwardPhi_of_contains (psi ω h4321) h4231', phi_psi_eq ω h4321 h4231' hleft]
    · rw [backwardPsi_of_avoids ω h4321]

/-- Under `3412`-avoidance, `45321`-avoidance, `NoTerminal54312`, and
`Rightmost32LeftOfLeftmost23`, `backwardPsi` preserves `3412`-avoidance and terminates in a
`4321`-avoider. -/
theorem backwardPsi_invariant {n : ℕ} (ω : Perm (Fin n))
    (h3412 : ω.AvoidsPattern PatternPerm.perm3412)
    (h45321 : ω.AvoidsPattern perm45321)
    (h54312 : NoTerminal54312 ω)
    (hsep : Rightmost32LeftOfLeftmost23 ω) :
    (backwardPsi ω).AvoidsPattern PatternPerm.perm3412 ∧
      (backwardPsi ω).AvoidsPattern perm4321 := by
  induction hk : lexBelowCard ω using Nat.strong_induction_on generalizing ω with
  | _ k ih =>
    by_cases h4321 : ω.ContainsPattern perm4321
    · rw [backwardPsi_of_contains ω h4321]
      obtain ⟨h3412', _, _, hsep', h45321', h54312'⟩ :=
        lemma4_2 h3412 h45321 h54312 hsep h4321
      exact ih (lexBelowCard (psi ω h4321)) (hk ▸ lexBelowCard_psi_lt ω h4321) (psi ω h4321)
        h3412' h45321' h54312' hsep' rfl
    · rw [backwardPsi_of_avoids ω h4321]
      exact ⟨h3412, h4321⟩

/-- `backwardPsi` maps `Av_n(3412, 4231, 45321, 54312)` into `Av_n(3412, 4321)`. -/
theorem theorem4_3 {n : ℕ} (ω : Perm (Fin n))
    (h : AvoidsPatternSet ω targetPatternSet) :
    AvoidsPatternSet (backwardPsi ω) sourcePatternSet := by
  obtain ⟨h3412, h4231, h45321, h54312⟩ :=
    (avoidsPatternSet_targetPatternSet_iff ω).mp h
  exact (avoidsPatternSet_sourcePatternSet_iff (backwardPsi ω)).mpr
    (backwardPsi_invariant ω h3412 h45321
      (NoTerminal54312.of_avoidsPattern_perm54312 h54312)
      (rightmost32LeftOfLeftmost23_of_avoids_perm4231 h4231))

/-- `forwardPhi` is a left inverse to `backwardPsi` on `Av_n(3412, 4231, 45321, 54312)`. -/
theorem forwardPhi_backwardPsi {n : ℕ} (ω : Perm (Fin n))
    (h : AvoidsPatternSet ω targetPatternSet) :
    forwardPhi (backwardPsi ω) = ω := by
  obtain ⟨h3412, h4231, h45321, h54312⟩ :=
    (avoidsPatternSet_targetPatternSet_iff ω).mp h
  rw [forwardPhi_backwardPsi_of_invariant ω h3412 h45321
    (NoTerminal54312.of_avoidsPattern_perm54312 h54312)
    (rightmost32LeftOfLeftmost23_of_avoids_perm4231 h4231)]
  exact forwardPhi_of_avoids ω h4231

/-- `backwardPsi` is injective on `Av_n(3412, 4231, 45321, 54312)`. -/
theorem backwardPsi_injOn {n : ℕ} :
    Set.InjOn (backwardPsi (n := n))
      {ω : Perm (Fin n) | AvoidsPatternSet ω targetPatternSet} := by
  intro ω₁ h₁ ω₂ h₂ heq
  rw [← forwardPhi_backwardPsi ω₁ h₁, ← forwardPhi_backwardPsi ω₂ h₂, heq]

end Theorem4_3

end Papers.arxiv_2608_21684
