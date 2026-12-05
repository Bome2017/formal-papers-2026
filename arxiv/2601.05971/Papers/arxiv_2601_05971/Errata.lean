module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley, "Repetition in Permutation
   Wordle", arXiv:2601.05971, https://arxiv.org/abs/2601.05971, DOI:
   https://doi.org/10.47443/dml.2026.112. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05971.CyclicShift
public import Papers.arxiv_2601_05971.DisplacementTwo
public import Papers.arxiv_2601_05971.CycleMultiplicity

import Mathlib.Tactic

/-!
# Source Discrepancy Counterexamples for *Repetition in Permutation Wordle*

This module formalizes concrete Lean 4 counterexamples documenting literal statement discrepancies
in *Repetition in Permutation Wordle* (`arXiv:2601.05971`):

* **Greedy displacement-`2` wraparound & `L = Kᶜ` overwrite (`Alg2sLiteral`)**:
  `alg2sLitKStep`, `alg2sLitSetK`, `alg2sLitJ2`, `alg2sLitOmega` formalize the literal algorithm
  checking only `(i - 1) ∉ K`. `errata2sN7Strategy` (`S[7] = ![4, 6, 0, 1, 5, 2, 3]`) gives
  `alg2sLitSetK = {0, 6}` and non-offending `alg2sLitOmega`, whereas the repaired `alg2sOmega`
  is offending. `errata2sN4Strategy` (`S[4] = finRotate 4 ^ 2`) gives a non-derangement
  `alg2sLitOmega` fixing `0` and hence non-offending. On `n = 4` (`exSub2sStrategy`), using
  `L = Kᶜ` in Step (3) collides with Step (2) (`exSub2s_lit_L_wrong_collision` and
  `exSub2s_alg2sSetK_L_wrong_collision`).
* **Omitted `D ⊄ {1, n - 1}` hypothesis (`PropNo2sLiteral`)**:
  `errataNo2sStrategy` (`S[4] = evenAdjSwap₁ 4`) and `csRight 4` avoid displacement `2`, yet
  `algNo2sOmega` fails to offend `errataNo2sStrategy` and `csRight 4` has no offending
  permutations at all.
* **Literal `CS` uniqueness scope (`ThmAllDupeLiteral`)**:
  `errataAllDupe_csLeft_counterexample` shows that for `3 ≤ n`, `csLeft n ≠ csRight n` yet
  `csLeft n` never offends any secret permutation.
* **Step-3-only left-shift adaptation (`LeftStep3Only`)**:
  `algNo2sLeftStep3Only` uses `leftDisp` with unmirrored `K = {ι + k | 1 ≤ k < μ}` and leftward
  twice-shift on `Kᶜ`; on `errataLeftStep3Strategy` (`S[5] = ![1, 0, 3, 4, 2]`), it fixes `1`
  and is non-offending.
-/

@[expose] public section

namespace Papers.arxiv_2601_05971

open Equiv Equiv.Perm Finset
open Fin.NatCast

section Helpers

private theorem guessSeq_eq_of_component_lt {n : ℕ} (S₁ S₂ : Strategy n)
    (hagree : ∀ k (hk : k < n), S₁.component k hk.le = S₂.component k hk.le)
    {ω : Equiv.Perm (Fin n)} {x : Fin n} (hx : ω x = x) (t : ℕ) :
    guessSeq S₁ ω t = guessSeq S₂ ω t := by
  induction t with
  | zero => rw [guessSeq_zero, guessSeq_zero]
  | succ t ih =>
    rw [guessSeq_succ, guessSeq_succ, ih]
    let γ := guessSeq S₂ ω t
    have hγx : γ x = ω x := by
      have h0 : guessSeq S₂ ω 0 x = ω x := by rw [guessSeq_zero, Perm.one_apply, hx]
      exact guessSeq_apply_of_eq S₂ ω (Nat.zero_le t) h0
    have hx_notMem : x ∉ incorrectPositions γ ω := by
      rw [mem_incorrectPositions, not_not]; exact hγx
    have hcard_lt : (incorrectPositions γ ω).card < n := by
      have hsub : incorrectPositions γ ω ⊆ Finset.univ.erase x :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ _, hx_notMem⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hle
      have hpos : 0 < n := x.pos
      omega
    have hstep : stepPerm S₁ ω γ = stepPerm S₂ ω γ := by
      rw [stepPerm_def, stepPerm_def, hagree _ hcard_lt]
    rw [stepGuess_def, stepGuess_def, hstep]

private theorem not_isOffending_of_isRightInductive_of_fixed {n : ℕ} (S : Strategy n)
    (hS : IsRightInductive S) {ω : Equiv.Perm (Fin n)} {x : Fin n} (hx : ω x = x) :
    ¬ IsOffending S ω := by
  have hagree : ∀ k (hk : k < n), S.component k hk.le = (csRight n).component k hk.le := by
    intro k hk
    rw [isRightInductive_def] at hS
    rw [hS k hk, csRight_component]
  intro hoff
  rw [isOffending_def] at hoff
  obtain ⟨s, t, hst, i, hne, heq⟩ := hoff
  rw [guessSeq_eq_of_component_lt S (csRight n) hagree hx s] at hne heq
  rw [guessSeq_eq_of_component_lt S (csRight n) hagree hx t] at heq
  exact csRight_not_isOffending n ω ((isOffending_def (csRight n) ω).mpr ⟨s, t, hst, i, hne, heq⟩)

private theorem not_isOffending_of_isLeftInductive_of_fixed {n : ℕ} (S : Strategy n)
    (hS : IsLeftInductive S) {ω : Equiv.Perm (Fin n)} {x : Fin n} (hx : ω x = x) :
    ¬ IsOffending S ω := by
  have hagree : ∀ k (hk : k < n), S.component k hk.le = (csLeft n).component k hk.le := by
    intro k hk
    rw [isLeftInductive_def] at hS
    rw [hS k hk, csLeft_component]
  intro hoff
  rw [isOffending_def] at hoff
  obtain ⟨s, t, hst, i, hne, heq⟩ := hoff
  rw [guessSeq_eq_of_component_lt S (csLeft n) hagree hx s] at hne heq
  rw [guessSeq_eq_of_component_lt S (csLeft n) hagree hx t] at heq
  exact csLeft_not_isOffending n ω ((isOffending_def (csLeft n) ω).mpr ⟨s, t, hst, i, hne, heq⟩)

private theorem stepPerm_rightInd_of_eq {n : ℕ} {S : Strategy n} (hS : IsRightInductive S)
    {ω γ : Equiv.Perm (Fin n)} {L : Finset (Fin n)}
    (hL : incorrectPositions γ ω = L) (hLlt : L.card < n) :
    stepPerm S ω γ = subsetPermLift L (finRotate L.card) := by
  have hcomp : ∀ (s t : Finset (Fin n)) (hst : s = t) (hs : s.card ≤ n) (ht : t.card ≤ n),
      subsetPermLift s (S.component s.card hs) = subsetPermLift t (S.component t.card ht) := by
    rintro s t rfl _ _; rfl
  rw [stepPerm_def, hcomp _ L hL (card_incorrectPositions_le _ _) hLlt.le]
  rw [isRightInductive_def] at hS
  rw [hS L.card hLlt]

private theorem subsetPermLift_finRotate_sq_congr {n : ℕ} {s t : Finset (Fin n)} (h : s = t) :
    subsetPermLift s (finRotate s.card ^ 2) = subsetPermLift t (finRotate t.card ^ 2) := by
  subst h; rfl

end Helpers

section Alg2sLiteral

/-- Literal greedy step checking only `(i - 1) ∉ K` without checking `(i + 1) ∉ K`. -/
def alg2sLitKStep {n : ℕ} (π : Equiv.Perm (Fin n)) (K : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  have : NeZero n := ⟨Nat.ne_zero_of_lt i.pos⟩
  if K.card < n - 3 ∧ disp π i = 2 ∧ (i - 1) ∉ K then insert i K else K

/-- Definitional formula for `alg2sLitKStep`. -/
theorem alg2sLitKStep_def {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (K : Finset (Fin n))
    (i : Fin n) :
    alg2sLitKStep π K i =
      if K.card < n - 3 ∧ disp π i = 2 ∧ (i - 1) ∉ K then insert i K else K := rfl

/-- Literal greedy anchor set `K` including the special case when only indices `0` and `n - 1`
have displacement `2`. -/
def alg2sLitSetK {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    if disp π 0 = 2 ∧ disp π ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = 2 ∧
        ∀ j : Fin n, 0 < j.val → j.val + 1 < n → disp π j ≠ 2 then
      {⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩}
    else
      (List.finRange n).foldl (alg2sLitKStep π) ∅
  else ∅

/-- Definitional formula for `alg2sLitSetK` when `NeZero n`. -/
theorem alg2sLitSetK_eq {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    alg2sLitSetK π =
      if disp π 0 = 2 ∧ disp π ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 2 ∧
          ∀ j : Fin n, 0 < j.val → j.val + 1 < n → disp π j ≠ 2 then
        {⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩}
      else
        (List.finRange n).foldl (alg2sLitKStep π) ∅ := by
  rw [alg2sLitSetK, dite_eq_left (NeZero.pos n)]

/-- Target locked set `J₂ = K + 1` built from `alg2sLitSetK`. -/
def alg2sLitJ2 {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (alg2sLitSetK π).image fun i ↦
    have : NeZero n := ⟨Nat.ne_zero_of_lt i.pos⟩
    i + 1

/-- Definitional formula for `alg2sLitJ2`. -/
theorem alg2sLitJ2_def {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    alg2sLitJ2 π = (alg2sLitSetK π).image (· + 1) := rfl

@[simp]
theorem mem_alg2sLitJ2 {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)} {x : Fin n} :
    x ∈ alg2sLitJ2 π ↔ ∃ i ∈ alg2sLitSetK π, i + 1 = x :=
  Finset.mem_image

/-- Literal offending-permutation constructor using `alg2sLitJ2` with complement `L = J₂ᶜ`. -/
def alg2sLitOmega {n : ℕ} (sn : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  sn⁻¹ * (subsetPermLift (alg2sLitJ2 sn⁻¹)ᶜ (finRotate (alg2sLitJ2 sn⁻¹)ᶜ.card ^ 2))⁻¹

/-- Definitional formula for `alg2sLitOmega`. -/
theorem alg2sLitOmega_def {n : ℕ} (sn : Equiv.Perm (Fin n)) :
    alg2sLitOmega sn =
      sn⁻¹ * (subsetPermLift (alg2sLitJ2 sn⁻¹)ᶜ (finRotate (alg2sLitJ2 sn⁻¹)ᶜ.card ^ 2))⁻¹ := rfl

/-- Length-`7` right-inductive strategy with top component `![4, 6, 0, 1, 5, 2, 3]`
(1-based `[5, 7, 1, 2, 6, 3, 4]`), whose inverse has displacement vector `[2, 2, 3, 3, 3, 6, 2]`.
-/
def errata2sN7Strategy : Strategy 7 where
  component k _ :=
    if h : k = 7 then
      Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv
        ⟨![4, 6, 0, 1, 5, 2, 3], ![2, 3, 5, 6, 0, 4, 1],
          fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    else finRotate k
  component_mem_derangements k hk _ := by
    by_cases h : k = 7
    · subst h
      intro x hx
      fin_cases x <;> simp_all
    · rw [dite_eq_right h]
      exact finRotate_mem_derangements hk

/-- `errata2sN7Strategy` is right-inductive. -/
theorem errata2sN7_isRightInductive : IsRightInductive errata2sN7Strategy := by
  rw [isRightInductive_def]
  intro k hk
  exact dite_eq_right (by omega)

/-- The inverse of `errata2sN7Strategy.component 7` has displacement `2` at index `0`. -/
theorem errata2sN7_has_disp_two : disp (errata2sN7Strategy.component 7 le_rfl)⁻¹ 0 = 2 := by
  rw [disp_def]
  have h0 : (errata2sN7Strategy.component 7 le_rfl)⁻¹ 0 = 2 := rfl
  rw [h0]
  decide

private theorem errata2sN7_inv_eq :
    ∀ i : Fin 7, (errata2sN7Strategy.component 7 le_rfl)⁻¹ i = ![2, 3, 5, 6, 0, 4, 1] i := by
  intro i; fin_cases i <;> rfl

private theorem errata2sN7_disp_eq :
    disp (errata2sN7Strategy.component 7 le_rfl)⁻¹ = ![2, 2, 3, 3, 3, 6, 2] := by
  ext i
  rw [disp_def]
  fin_cases i <;> rw [errata2sN7_inv_eq] <;> decide

/-- On `errata2sN7Strategy`, the literal greedy anchor set equals `{0, 6}` (cyclically adjacent).
-/
theorem errata2sN7_litSetK_eq :
    alg2sLitSetK (errata2sN7Strategy.component 7 le_rfl)⁻¹ = {0, 6} := by
  have hdisp : disp (errata2sN7Strategy.component 7 le_rfl)⁻¹ = ![2, 2, 3, 3, 3, 6, 2] :=
    errata2sN7_disp_eq
  rw [alg2sLitSetK_eq, ite_eq_right]
  · have hrange : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil, alg2sLitKStep_def, hdisp]
    decide
  · rintro ⟨_, _, hmid⟩
    have h1 : disp (errata2sN7Strategy.component 7 le_rfl)⁻¹ 1 ≠ 2 :=
      hmid 1 (by decide) (by decide)
    rw [hdisp] at h1
    exact absurd h1 (by decide)

private theorem errata2sN7_rho_eq :
    let L : Finset (Fin 7) := {2, 3, 4, 5, 6}
    let ρ := subsetPermLift L (finRotate L.card)
    (∀ i : Fin 7, ρ i = ![0, 1, 3, 4, 5, 6, 2] i) ∧
      (∀ i : Fin 7, ρ⁻¹ i = ![0, 1, 6, 2, 3, 4, 5] i) := by
  intro L ρ
  have hρ0 : ρ 0 = 0 := subsetPermLift_apply_notMem L (finRotate L.card) (by decide)
  have hρ1 : ρ 1 = 1 := subsetPermLift_apply_notMem L (finRotate L.card) (by decide)
  have hρ2 : ρ 2 = 3 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ3 : ρ 3 = 4 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ4 : ρ 4 = 5 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ5 : ρ 5 = 6 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ6 : ρ 6 = 2 := by
    rw [subsetPermLift_finRotate_apply_mem (by decide),
      nextInFinset_eq_min' ⟨6, by decide⟩ (by decide)]
    exact le_antisymm (Finset.min'_le _ 2 (by decide)) (Finset.le_min' _ _ _ (by decide))
  have hfwd : ∀ i : Fin 7, ρ i = ![0, 1, 3, 4, 5, 6, 2] i := fun i ↦ by
    fin_cases i <;> first
      | exact hρ0 | exact hρ1 | exact hρ2 | exact hρ3 | exact hρ4 | exact hρ5 | exact hρ6
  refine ⟨hfwd, fun i ↦ ?_⟩
  rw [Perm.inv_eq_iff_eq]; fin_cases i <;> rw [hfwd] <;> decide

private theorem errata2sN7_litOmega_eq :
    ∀ i : Fin 7,
      alg2sLitOmega (errata2sN7Strategy.component 7 le_rfl) i = ![2, 3, 4, 1, 5, 6, 0] i := by
  let L : Finset (Fin 7) := {2, 3, 4, 5, 6}
  let ρ := subsetPermLift L (finRotate L.card)
  have hL_eq : (alg2sLitJ2 (errata2sN7Strategy.component 7 le_rfl)⁻¹)ᶜ = L := by
    rw [alg2sLitJ2_def, errata2sN7_litSetK_eq]; decide
  have hρi := (errata2sN7_rho_eq).2
  intro i
  rw [alg2sLitOmega_def, subsetPermLift_finRotate_sq_congr hL_eq, sq, subsetPermLift_mul,
    mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
  change (errata2sN7Strategy.component 7 le_rfl)⁻¹ (ρ⁻¹ (ρ⁻¹ i)) = ![2, 3, 4, 1, 5, 6, 0] i
  fin_cases i <;> rw [hρi, hρi, errata2sN7_inv_eq] <;> decide

/-- Because `alg2sLitSetK` picks the cyclically adjacent pair `{0, 6}` on `errata2sN7Strategy`,
`alg2sLitOmega` reaches the secret permutation at guess `4` (`guessSeq ... 3`) without repeating
any incorrect entry. -/
theorem errata2sN7_litOmega_not_isOffending :
    ¬ IsOffending errata2sN7Strategy (alg2sLitOmega (errata2sN7Strategy.component 7 le_rfl)) := by
  let sn := errata2sN7Strategy.component 7 le_rfl
  let ω := alg2sLitOmega sn
  let L : Finset (Fin 7) := {2, 3, 4, 5, 6}
  let ρ := subsetPermLift L (finRotate L.card)
  have hω := errata2sN7_litOmega_eq
  have hL_eq : (alg2sLitJ2 sn⁻¹)ᶜ = L := by
    rw [alg2sLitJ2_def, errata2sN7_litSetK_eq]; decide
  have hρi := (errata2sN7_rho_eq).2
  have hLlt : L.card < 7 := by decide
  have hωder : ω ∈ derangements (Fin 7) := fun i hi ↦ by
    rw [hω] at hi; fin_cases i <;> revert hi <;> decide
  have hg1 : guessSeq errata2sN7Strategy ω 1 = sn⁻¹ :=
    guessSeq_one_of_mem_derangements errata2sN7Strategy hωder
  have hinc1 : incorrectPositions (guessSeq errata2sN7Strategy ω 1) ω = L := by
    ext i; rw [mem_incorrectPositions, hg1]; fin_cases i <;> rw [errata2sN7_inv_eq, hω] <;> decide
  have hstep1 : stepPerm errata2sN7Strategy ω (guessSeq errata2sN7Strategy ω 1) = ρ :=
    stepPerm_rightInd_of_eq errata2sN7_isRightInductive hinc1 hLlt
  have hg2 : guessSeq errata2sN7Strategy ω 2 = sn⁻¹ * ρ⁻¹ := by
    rw [guessSeq_succ, stepGuess_def, hstep1, hg1]
  have hg2_val : ∀ i : Fin 7, guessSeq errata2sN7Strategy ω 2 i = ![2, 3, 1, 5, 6, 0, 4] i := by
    intro i; rw [hg2, Perm.mul_apply]; fin_cases i <;> rw [hρi, errata2sN7_inv_eq] <;> decide
  have hinc2 : incorrectPositions (guessSeq errata2sN7Strategy ω 2) ω = L := by
    ext i; rw [mem_incorrectPositions]; fin_cases i <;> rw [hg2_val, hω] <;> decide
  have hstep2 : stepPerm errata2sN7Strategy ω (guessSeq errata2sN7Strategy ω 2) = ρ :=
    stepPerm_rightInd_of_eq errata2sN7_isRightInductive hinc2 hLlt
  have hg3 : guessSeq errata2sN7Strategy ω 3 = ω := by
    rw [guessSeq_succ, stepGuess_def, hstep2, hg2]
    change sn⁻¹ * ρ⁻¹ * ρ⁻¹ = alg2sLitOmega sn
    rw [alg2sLitOmega_def, subsetPermLift_finRotate_sq_congr hL_eq, sq, subsetPermLift_mul,
      mul_inv_rev, mul_assoc]
  rw [isOffending_def]
  rintro ⟨s, t, hst, i, hne, heq⟩
  have htlt : t < 3 := by
    by_contra hge
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
    have hgt : guessSeq errata2sN7Strategy ω t = ω := by
      rw [hk]; exact guessSeq_eq_of_eq errata2sN7Strategy ω hg3 k
    rw [hgt] at heq; exact hne heq
  rcases (by omega : (s = 0 ∧ t = 1) ∨ (s = 0 ∧ t = 2) ∨ (s = 1 ∧ t = 2)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [guessSeq_zero, hg1] at heq
    fin_cases i <;> rw [Perm.one_apply, errata2sN7_inv_eq] at heq <;> exact absurd heq (by decide)
  · rw [guessSeq_zero] at heq
    fin_cases i <;> rw [Perm.one_apply, hg2_val] at heq <;> exact absurd heq (by decide)
  · rw [hg1] at hne heq
    fin_cases i <;> first
      | exact hne (by rw [errata2sN7_inv_eq, hω]; decide)
      | exact absurd heq (by rw [errata2sN7_inv_eq, hg2_val]; decide)

/-- The repaired constructor `alg2sOmega` succeeds on `errata2sN7Strategy`. -/
theorem errata2sN7_repaired_isOffending :
    IsOffending errata2sN7Strategy (alg2sOmega (errata2sN7Strategy.component 7 le_rfl)) := by
  refine alg2sOmega_isOffending (by omega) errata2sN7Strategy errata2sN7_isRightInductive ?_ ?_
  · exact ⟨0, errata2sN7_has_disp_two⟩
  · omega

/-- Length-`4` right-inductive strategy with top component `finRotate 4 ^ 2`. -/
def errata2sN4Strategy : Strategy 4 where
  component k _ :=
    if h : k = 4 then
      Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv (finRotate 4 ^ 2)
    else finRotate k
  component_mem_derangements k hk _ := by
    by_cases h : k = 4
    · subst h
      intro x hx
      fin_cases x <;> simp_all [sq]
    · rw [dite_eq_right h]
      exact finRotate_mem_derangements hk

/-- `errata2sN4Strategy` is right-inductive. -/
theorem errata2sN4_isRightInductive : IsRightInductive errata2sN4Strategy := by
  rw [isRightInductive_def]
  intro k hk
  exact dite_eq_right (by omega)

/-- The inverse of `errata2sN4Strategy.component 4` has displacement `2` at index `0`. -/
theorem errata2sN4_has_disp_two : disp (errata2sN4Strategy.component 4 le_rfl)⁻¹ 0 = 2 := by
  rw [disp_def]
  have h0 : (errata2sN4Strategy.component 4 le_rfl)⁻¹ 0 = 2 := by decide
  rw [h0]
  decide

/-- On `errata2sN4Strategy`, `alg2sLitOmega` fixes `0` and therefore fails to be a derangement. -/
theorem errata2sN4_litOmega_fixes_zero :
    alg2sLitOmega (errata2sN4Strategy.component 4 le_rfl) 0 = 0 := by
  let sn := errata2sN4Strategy.component 4 le_rfl
  let π := sn⁻¹
  have hπ : ∀ i : Fin 4, π i = ![2, 3, 0, 1] i := fun i ↦ by fin_cases i <;> decide
  have hdisp : disp π = ![2, 2, 2, 2] := by
    ext i; rw [disp_def]; fin_cases i <;> rw [hπ] <;> decide
  have hK : alg2sLitSetK π = {0} := by
    rw [alg2sLitSetK_eq, ite_eq_right]
    · have hrange : List.finRange 4 = [0, 1, 2, 3] := by decide
      rw [hrange]
      simp only [List.foldl_cons, List.foldl_nil, alg2sLitKStep_def, hdisp]
      decide
    · rintro ⟨_, _, hmid⟩
      have h1 : disp π 1 ≠ 2 := hmid 1 (by decide) (by decide)
      rw [hdisp] at h1
      exact absurd h1 (by decide)
  let L : Finset (Fin 4) := {0, 2, 3}
  let ρ := subsetPermLift L (finRotate L.card)
  have hL_eq : (alg2sLitJ2 π)ᶜ = L := by rw [alg2sLitJ2_def, hK]; decide
  have hρ2 : ρ 2 = 3 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ3 : ρ 3 = 0 := by
    rw [subsetPermLift_finRotate_apply_mem (by decide),
      nextInFinset_eq_min' ⟨3, by decide⟩ (by decide)]
    exact le_antisymm (Finset.min'_le _ 0 (by decide)) (Finset.le_min' _ _ _ (by decide))
  have hρi0 : ρ⁻¹ 0 = 3 := (Perm.inv_eq_iff_eq).mpr hρ3.symm
  have hρi3 : ρ⁻¹ 3 = 2 := (Perm.inv_eq_iff_eq).mpr hρ2.symm
  rw [alg2sLitOmega_def, subsetPermLift_finRotate_sq_congr hL_eq, sq, subsetPermLift_mul,
    mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
  change π (ρ⁻¹ (ρ⁻¹ 0)) = 0
  rw [hρi0, hρi3, hπ 2]
  rfl

/-- Because `alg2sLitOmega` fixes `0` on `errata2sN4Strategy`, the right-inductive strategy
reduces to `csRight 4` and is not offended. -/
theorem errata2sN4_litOmega_not_isOffending :
    ¬ IsOffending errata2sN4Strategy (alg2sLitOmega (errata2sN4Strategy.component 4 le_rfl)) :=
  not_isOffending_of_isRightInductive_of_fixed errata2sN4Strategy errata2sN4_isRightInductive
    errata2sN4_litOmega_fixes_zero

/-- On `exSub2sStrategy` (`n = 4`), `alg2sLitSetK` triggers its special case `{3}`, so
`0 ∈ alg2sLitJ2 π`; using `L_wrong = (alg2sLitSetK π)ᶜ = {0, 1, 2}` in Step (3) shifts `1`
rightward twice onto the locked index `0 ∈ alg2sLitJ2 π` with `π 1 ≠ π 0`, overwriting Step (2)
while omitting `3` from both `alg2sLitJ2 π` and `L_wrong`. -/
theorem exSub2s_lit_L_wrong_collision :
    let π := (exSub2sStrategy.component 4 le_rfl)⁻¹
    let L_wrong := (alg2sLitSetK π)ᶜ
    (0 : Fin 4) ∈ alg2sLitJ2 π ∧
      (1 : Fin 4) ∈ L_wrong ∧
      subsetPermLift L_wrong (finRotate L_wrong.card ^ 2) 1 = 0 ∧
      π 1 ≠ π 0 ∧
      (3 : Fin 4) ∉ alg2sLitJ2 π ∧
      (3 : Fin 4) ∉ L_wrong := by
  let π := (exSub2sStrategy.component 4 le_rfl)⁻¹
  have hπ : ∀ i : Fin 4, π i = ![2, 0, 3, 1] i := fun i ↦ by fin_cases i <;> rfl
  have hdisp : disp π = ![2, 3, 1, 2] := by
    ext i; rw [disp_def]; fin_cases i <;> rw [hπ] <;> decide
  have hK : alg2sLitSetK π = {3} := by
    have hcond : disp π 0 = 2 ∧ disp π ⟨4 - 1, Nat.sub_lt (NeZero.pos 4) Nat.zero_lt_one⟩ = 2 ∧
        ∀ j : Fin 4, 0 < j.val → j.val + 1 < 4 → disp π j ≠ 2 := by
      refine ⟨by rw [hdisp]; decide, by rw [hdisp]; decide, fun j hj0 hj1 ↦ ?_⟩
      rw [hdisp]
      fin_cases j <;> first
        | exact absurd hj0 (by decide) | exact absurd hj1 (by decide) | decide
    rw [alg2sLitSetK_eq, ite_eq_left hcond]; rfl
  have hJ : alg2sLitJ2 π = {0} := by rw [alg2sLitJ2_def, hK]; decide
  let L : Finset (Fin 4) := {0, 1, 2}
  have hL : (alg2sLitSetK π)ᶜ = L := by rw [hK]; decide
  let ρ := subsetPermLift L (finRotate L.card)
  have hρ1 : ρ 1 = 2 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ2 : ρ 2 = 0 := by
    rw [subsetPermLift_finRotate_apply_mem (by decide),
      nextInFinset_eq_min' ⟨2, by decide⟩ (by decide)]
    exact le_antisymm (Finset.min'_le _ 0 (by decide)) (Finset.le_min' _ _ _ (by decide))
  have hsq : subsetPermLift (alg2sLitSetK π)ᶜ (finRotate (alg2sLitSetK π)ᶜ.card ^ 2) 1 = 0 := by
    rw [subsetPermLift_finRotate_sq_congr hL, sq, subsetPermLift_mul, Perm.mul_apply]
    change ρ (ρ 1) = 0; rw [hρ1, hρ2]
  refine ⟨by rw [hJ]; decide, by rw [hL]; decide, hsq, ?_, by rw [hJ]; decide, by rw [hL]; decide⟩
  rw [hπ 1, hπ 0]; decide

/-- Without the special case (using `alg2sSetK π = {0}` on `exSub2sStrategy`), `1 ∈ alg2sJ2 π`
and shifting `L_wrong = (alg2sSetK π)ᶜ = {1, 2, 3}` rightward twice sends `2` back to `1` with
`π 2 ≠ π 1`, colliding with Step (2) while omitting `0`. -/
theorem exSub2s_alg2sSetK_L_wrong_collision :
    let π := (exSub2sStrategy.component 4 le_rfl)⁻¹
    let L_wrong := (alg2sSetK π)ᶜ
    (1 : Fin 4) ∈ alg2sJ2 π ∧
      (2 : Fin 4) ∈ L_wrong ∧
      subsetPermLift L_wrong (finRotate L_wrong.card ^ 2) 2 = 1 ∧
      π 2 ≠ π 1 ∧
      (0 : Fin 4) ∉ alg2sJ2 π ∧
      (0 : Fin 4) ∉ L_wrong := by
  let π := (exSub2sStrategy.component 4 le_rfl)⁻¹
  have hπ : ∀ i : Fin 4, π i = ![2, 0, 3, 1] i := fun i ↦ by fin_cases i <;> rfl
  have hdisp : disp π = ![2, 3, 1, 2] := by
    ext i; rw [disp_def]; fin_cases i <;> rw [hπ] <;> decide
  have hK : alg2sSetK π = {0} := by
    rw [alg2sSetK_def]
    have hrange : List.finRange 4 = [0, 1, 2, 3] := by decide
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil, alg2sKStep_def, hdisp]
    decide
  have hJ : alg2sJ2 π = {1} := by rw [alg2sJ2_def, hK]; decide
  let L : Finset (Fin 4) := {1, 2, 3}
  have hL : (alg2sSetK π)ᶜ = L := by rw [hK]; decide
  let ρ := subsetPermLift L (finRotate L.card)
  have hρ2 : ρ 2 = 3 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ3 : ρ 3 = 1 := by
    rw [subsetPermLift_finRotate_apply_mem (by decide),
      nextInFinset_eq_min' ⟨3, by decide⟩ (by decide)]
    exact le_antisymm (Finset.min'_le _ 1 (by decide)) (Finset.le_min' _ _ _ (by decide))
  have hsq : subsetPermLift (alg2sSetK π)ᶜ (finRotate (alg2sSetK π)ᶜ.card ^ 2) 2 = 1 := by
    rw [subsetPermLift_finRotate_sq_congr hL, sq, subsetPermLift_mul, Perm.mul_apply]
    change ρ (ρ 2) = 1; rw [hρ2, hρ3]
  refine ⟨by rw [hJ]; decide, by rw [hL]; decide, hsq, ?_, by rw [hJ]; decide, by rw [hL]; decide⟩
  rw [hπ 2, hπ 1]; decide

end Alg2sLiteral

section PropNo2sLiteral

/-- Length-`4` right-inductive strategy with top component `evenAdjSwap₁ 4 = ![1, 0, 3, 2]`
(1-based `[2, 1, 4, 3]`), whose displacement vector `[1, 3, 1, 3]` avoids `2`. -/
def errataNo2sStrategy : Strategy 4 where
  component k _ :=
    if h : k = 4 then
      Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv (evenAdjSwap₁ 4)
    else finRotate k
  component_mem_derangements k hk _ := by
    by_cases h : k = 4
    · subst h
      exact evenAdjSwap₁_mem_derangements (by decide) ⟨2, rfl⟩
    · rw [dite_eq_right h]
      exact finRotate_mem_derangements hk

/-- `errataNo2sStrategy` is right-inductive. -/
theorem errataNo2s_isRightInductive : IsRightInductive errataNo2sStrategy := by
  rw [isRightInductive_def]
  intro k hk
  exact dite_eq_right (by omega)

/-- The top inverse of `errataNo2sStrategy` has no displacement entry equal to `2`. -/
theorem errataNo2s_avoids_two :
    ∀ i : Fin 4, (disp (errataNo2sStrategy.component 4 le_rfl)⁻¹ i).val ≠ 2 := by
  have hcomp : errataNo2sStrategy.component 4 le_rfl = evenAdjSwap₁ 4 := rfl
  have hinv : (evenAdjSwap₁ 4)⁻¹ = evenAdjSwap₁ 4 := evenAdjSwap₁_inv 4
  intro i
  rw [hcomp, hinv, disp_evenAdjSwap₁_val (by decide) ⟨2, rfl⟩ i]
  split_ifs <;> decide

private theorem errataNo2s_algNo2sOmega_eq :
    algNo2sOmega (errataNo2sStrategy.component 4 le_rfl) =
      (errataNo2sStrategy.component 4 le_rfl)⁻¹ := by
  let sn := errataNo2sStrategy.component 4 le_rfl
  let π := sn⁻¹
  have hcomp : sn = evenAdjSwap₁ 4 := rfl
  have hπ : π = evenAdjSwap₁ 4 := by
    change sn⁻¹ = evenAdjSwap₁ 4
    rw [hcomp, evenAdjSwap₁_inv]
  have hdisp : ∀ i : Fin 4, (disp π i).val = ![1, 3, 1, 3] i := by
    intro i
    rw [hπ, disp_evenAdjSwap₁_val (by decide) ⟨2, rfl⟩ i]
    fin_cases i <;> decide
  let s := Finset.univ.filter fun i : Fin 4 ↦ (disp π i).val ≠ 1
  let vals := s.image fun i ↦ (disp π i).val
  have hvals : vals = {3} := by
    ext x
    simp only [vals, s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi1, rfl⟩
      fin_cases i <;> rw [hdisp] at hi1 ⊢ <;> revert hi1 <;> decide
    · rintro rfl
      exact ⟨1, by rw [hdisp]; decide, by rw [hdisp]; decide⟩
  have hvals_ne : vals.Nonempty := by rw [hvals]; exact Finset.singleton_nonempty 3
  have hmu : algNo2sMu π = 3 := by
    rw [algNo2sMu_def, dite_eq_left hvals_ne]
    refine le_antisymm (Finset.min'_le _ 3 (by change 3 ∈ vals; rw [hvals]; decide))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    change y ∈ vals at hy; rw [hvals] at hy
    simp only [Finset.mem_singleton] at hy; omega
  let idxs := Finset.univ.filter fun i : Fin 4 ↦ (disp π i).val = algNo2sMu π
  have hidxs : idxs = {1, 3} := by
    ext i
    simp only [idxs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hmu]
    fin_cases i <;> rw [hdisp] <;> decide
  have hidxs_ne : idxs.Nonempty := by rw [hidxs]; exact ⟨1, by decide⟩
  have hiota : algNo2sIota π = 1 := by
    rw [algNo2sIota_def, dite_eq_left hidxs_ne]
    refine le_antisymm (Finset.min'_le _ 1 (by change 1 ∈ idxs; rw [hidxs]; decide))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    change y ∈ idxs at hy; rw [hidxs] at hy
    fin_cases y <;> revert hy <;> decide
  have hK : algNo2sSetK π = {2, 3} := by rw [algNo2sSetK_eq, hmu, hiota]; decide
  have hLcard : (algNo2sSetK π)ᶜ.card = 2 := by rw [hK]; decide
  have hpow : ∀ k, k = 2 → finRotate k ^ 2 = 1 := by
    rintro k rfl; exact Equiv.Perm.ext fun x ↦ by fin_cases x <;> decide
  rw [algNo2sOmega_def, hpow _ hLcard, subsetPermLift_one, inv_one, mul_one]

/-- When the `D ⊄ {1, n - 1}` assumption is omitted, `algNo2sOmega` returns `S[4]⁻¹` on
`errataNo2sStrategy`, ending the game at guess `2` with no repeated incorrect entries. -/
theorem errataNo2s_algNo2sOmega_not_isOffending :
    ¬ IsOffending errataNo2sStrategy (algNo2sOmega (errataNo2sStrategy.component 4 le_rfl)) := by
  let sn := errataNo2sStrategy.component 4 le_rfl
  let ω := algNo2sOmega sn
  have hωeq : ω = sn⁻¹ := errataNo2s_algNo2sOmega_eq
  have hder : ω ∈ derangements (Fin 4) := by
    rw [hωeq]
    have hsnder := errataNo2sStrategy.component_mem_derangements 4 (by decide) le_rfl
    exact fun x hx ↦ hsnder x (Perm.inv_eq_iff_eq.mp hx).symm
  have hg1 : guessSeq errataNo2sStrategy ω 1 = ω := by
    rw [guessSeq_one_of_mem_derangements errataNo2sStrategy hder, hωeq]
  rw [isOffending_def]
  rintro ⟨s, t, hst, i, hne, heq⟩
  have hs0 : s = 0 := by
    by_contra hsne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hsne)
    exact hne (congrArg (fun τ ↦ τ i) (guessSeq_eq_of_eq errataNo2sStrategy ω hg1 k))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
  rw [guessSeq_eq_of_eq errataNo2sStrategy ω hg1 k] at heq
  exact hne heq

/-- Furthermore, `csRight 4` avoids displacement `2` (all entries equal `3`) and has no
offending permutations at all. -/
theorem errataNo2s_csRight4_counterexample :
    IsRightInductive (csRight 4) ∧
      (∀ i : Fin 4, (disp ((csRight 4).component 4 le_rfl)⁻¹ i).val ≠ 2) ∧
      ∀ ω : Equiv.Perm (Fin 4), ¬ IsOffending (csRight 4) ω := by
  refine ⟨csRight_isRightInductive 4, ?_, csRight_not_isOffending 4⟩
  intro i
  rw [csRight_component, disp_finRotate_inv_val (by decide)]
  decide

end PropNo2sLiteral

section ThmAllDupeLiteral

/-- For `3 ≤ n`, the leftward cyclic-shift strategy `csLeft n` is not `csRight n` (differing on
component `3`), yet never repeats an incorrect entry for any secret permutation `ω`. -/
theorem errataAllDupe_csLeft_counterexample {n : ℕ} (hn : 3 ≤ n) :
    csLeft n ≠ csRight n ∧ ∀ ω : Equiv.Perm (Fin n), ¬ IsOffending (csLeft n) ω := by
  refine ⟨fun heq ↦ ?_, csLeft_not_isOffending n⟩
  have hcomp : (csLeft n).component 3 hn = (csRight n).component 3 hn := by rw [heq]
  rw [csLeft_component, csRight_component] at hcomp
  have h0 := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) hcomp
  exact absurd h0 (by decide)

end ThmAllDupeLiteral

section LeftStep3Only

/-- Minimum non-`1` entry in the left displacement vector `leftDisp π`. -/
def algNo2sLeftMu {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  let vals := (Finset.univ.filter fun i : Fin n ↦ (leftDisp π i).val ≠ 1).image
    fun i ↦ (leftDisp π i).val
  if h : vals.Nonempty then vals.min' h else 0

/-- Definitional formula for `algNo2sLeftMu`. -/
theorem algNo2sLeftMu_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    algNo2sLeftMu π =
      let vals := (Finset.univ.filter fun i : Fin n ↦ (leftDisp π i).val ≠ 1).image
        fun i ↦ (leftDisp π i).val
      if h : vals.Nonempty then vals.min' h else 0 := rfl

/-- Least index `i : Fin n` attaining `(leftDisp π i).val = algNo2sLeftMu π`. -/
def algNo2sLeftIota {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) : Fin n :=
  let idxs := Finset.univ.filter fun i : Fin n ↦ (leftDisp π i).val = algNo2sLeftMu π
  if h : idxs.Nonempty then idxs.min' h else 0

/-- Definitional formula for `algNo2sLeftIota`. -/
theorem algNo2sLeftIota_def {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    algNo2sLeftIota π =
      let idxs := Finset.univ.filter fun i : Fin n ↦ (leftDisp π i).val = algNo2sLeftMu π
      if h : idxs.Nonempty then idxs.min' h else 0 := rfl

/-- Unmirrored locked set `K = {ι + k | 1 ≤ k < μ}` for the Step-3-only left-shift adaptation. -/
def algNo2sLeftUnmirroredSetK {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    ((Finset.range (algNo2sLeftMu π)).filter fun k : ℕ ↦ 1 ≤ k).image fun k : ℕ ↦
      algNo2sLeftIota π + (k : Fin n)
  else ∅

/-- Characterization of `algNo2sLeftUnmirroredSetK` whenever `NeZero n`. -/
theorem algNo2sLeftUnmirroredSetK_eq {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    algNo2sLeftUnmirroredSetK π =
      ((Finset.range (algNo2sLeftMu π)).filter fun k : ℕ ↦ 1 ≤ k).image fun k : ℕ ↦
        algNo2sLeftIota π + (k : Fin n) := by
  rw [algNo2sLeftUnmirroredSetK, dite_eq_left (NeZero.pos n)]

/-- Step-3-only left-shift adaptation of the `2`-avoiding algorithm: uses `leftDisp` for `μ`/`ι`
and unmirrored `K = {ι + k | 1 ≤ k < μ}`, then shifts `Kᶜ` leftward twice. -/
def algNo2sLeftStep3Only {n : ℕ} (sn : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  sn⁻¹ * (subsetPermLift (algNo2sLeftUnmirroredSetK sn⁻¹)ᶜ
    ((finRotate (algNo2sLeftUnmirroredSetK sn⁻¹)ᶜ.card)⁻¹ ^ 2))⁻¹

/-- Definitional formula for `algNo2sLeftStep3Only`. -/
theorem algNo2sLeftStep3Only_def {n : ℕ} (sn : Equiv.Perm (Fin n)) :
    algNo2sLeftStep3Only sn =
      sn⁻¹ * (subsetPermLift (algNo2sLeftUnmirroredSetK sn⁻¹)ᶜ
        ((finRotate (algNo2sLeftUnmirroredSetK sn⁻¹)ᶜ.card)⁻¹ ^ 2))⁻¹ := rfl

/-- Length-`5` left-inductive strategy with top component `![1, 0, 3, 4, 2]` (1-based
`[2, 1, 4, 5, 3]`). -/
def errataLeftStep3Strategy : Strategy 5 where
  component k _ :=
    if h : k = 5 then
      Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv
        ⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3],
          fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    else (finRotate k)⁻¹
  component_mem_derangements k hk _ := by
    by_cases h : k = 5
    · subst h
      intro x hx
      fin_cases x <;> simp_all
    · rw [dite_eq_right h]
      exact finRotate_inv_mem_derangements hk

/-- `errataLeftStep3Strategy` is left-inductive. -/
theorem errataLeftStep3_isLeftInductive : IsLeftInductive errataLeftStep3Strategy := by
  rw [isLeftInductive_def]
  intro k hk
  exact dite_eq_right (by omega)

private theorem errataLeftStep3_inv_eq :
    ∀ i : Fin 5, (errataLeftStep3Strategy.component 5 le_rfl)⁻¹ i = ![1, 0, 4, 2, 3] i := by
  intro i; fin_cases i <;> rfl

private theorem errataLeftStep3_leftDisp_eq :
    leftDisp (errataLeftStep3Strategy.component 5 le_rfl)⁻¹ = ![4, 1, 3, 1, 1] := by
  ext i
  rw [leftDisp_def]
  fin_cases i <;> rw [errataLeftStep3_inv_eq] <;> decide

/-- The left displacement vector of `errataLeftStep3Strategy.component 5` avoids `2`. -/
theorem errataLeftStep3_avoids_two :
    ∀ i : Fin 5, (leftDisp (errataLeftStep3Strategy.component 5 le_rfl)⁻¹ i).val ≠ 2 := by
  intro i
  rw [errataLeftStep3_leftDisp_eq]
  fin_cases i <;> decide

/-- The left displacement vector of `errataLeftStep3Strategy.component 5` has an entry in
`{3, ..., n - 2}` (namely `3` at index `2`). -/
theorem errataLeftStep3_has_mid_disp :
    ∃ i : Fin 5,
      3 ≤ (leftDisp (errataLeftStep3Strategy.component 5 le_rfl)⁻¹ i).val ∧
      (leftDisp (errataLeftStep3Strategy.component 5 le_rfl)⁻¹ i).val ≤ 3 := by
  refine ⟨2, ?_⟩
  rw [errataLeftStep3_leftDisp_eq]
  decide

/-- On `errataLeftStep3Strategy`, `algNo2sLeftStep3Only` fixes `1` and therefore fails to be a
derangement. -/
theorem errataLeftStep3_fixes_one :
    algNo2sLeftStep3Only (errataLeftStep3Strategy.component 5 le_rfl) 1 = 1 := by
  let sn := errataLeftStep3Strategy.component 5 le_rfl
  let π := sn⁻¹
  have hdisp : leftDisp π = ![4, 1, 3, 1, 1] := errataLeftStep3_leftDisp_eq
  let s := Finset.univ.filter fun i : Fin 5 ↦ (leftDisp π i).val ≠ 1
  let vals := s.image fun i ↦ (leftDisp π i).val
  have hvals : vals = {3, 4} := by
    ext x
    simp only [vals, s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi1, rfl⟩
      fin_cases i <;> rw [hdisp] at hi1 ⊢ <;> revert hi1 <;> decide
    · rintro (rfl | rfl)
      · exact ⟨2, by rw [hdisp]; decide, by rw [hdisp]; decide⟩
      · exact ⟨0, by rw [hdisp]; decide, by rw [hdisp]; decide⟩
  have hvals_ne : vals.Nonempty := by rw [hvals]; exact ⟨3, by decide⟩
  have hmu : algNo2sLeftMu π = 3 := by
    rw [algNo2sLeftMu_def, dite_eq_left hvals_ne]
    refine le_antisymm (Finset.min'_le _ 3 (by change 3 ∈ vals; rw [hvals]; decide))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    change y ∈ vals at hy; rw [hvals] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
  let idxs := Finset.univ.filter fun i : Fin 5 ↦ (leftDisp π i).val = algNo2sLeftMu π
  have hidxs : idxs = {2} := by
    ext i
    simp only [idxs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmu]
    fin_cases i <;> rw [hdisp] <;> decide
  have hidxs_ne : idxs.Nonempty := by rw [hidxs]; exact Finset.singleton_nonempty 2
  have hiota : algNo2sLeftIota π = 2 := by
    rw [algNo2sLeftIota_def, dite_eq_left hidxs_ne]
    refine le_antisymm (Finset.min'_le _ 2 (by change 2 ∈ idxs; rw [hidxs]; decide))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    change y ∈ idxs at hy; rw [hidxs] at hy
    simp only [Finset.mem_singleton] at hy; rw [hy]
  let L : Finset (Fin 5) := {0, 1, 2}
  have hL : (algNo2sLeftUnmirroredSetK π)ᶜ = L := by
    rw [algNo2sLeftUnmirroredSetK_eq, hmu, hiota]; decide
  let ρ := subsetPermLift L (finRotate L.card)
  have hρ1 : ρ 1 = 2 := (subsetPermLift_finRotate_apply_mem (by decide)).trans
    (nextInFinset_eq_of_lt _ (by decide) (by decide) (by decide))
  have hρ2 : ρ 2 = 0 := by
    rw [subsetPermLift_finRotate_apply_mem (by decide),
      nextInFinset_eq_min' ⟨2, by decide⟩ (by decide)]
    exact le_antisymm (Finset.min'_le _ 0 (by decide)) (Finset.le_min' _ _ _ (by decide))
  have hcongr : subsetPermLift (algNo2sLeftUnmirroredSetK π)ᶜ
      ((finRotate (algNo2sLeftUnmirroredSetK π)ᶜ.card)⁻¹ ^ 2) =
      subsetPermLift L ((finRotate L.card)⁻¹ ^ 2) :=
    congrArg (fun s : Finset (Fin 5) ↦ subsetPermLift s ((finRotate s.card)⁻¹ ^ 2)) hL
  have hinv : (subsetPermLift L ((finRotate L.card)⁻¹ ^ 2))⁻¹ = ρ * ρ := by
    rw [subsetPermLift_inv, ← inv_pow, inv_inv, sq, subsetPermLift_mul]
  rw [algNo2sLeftStep3Only_def, hcongr, hinv, Perm.mul_apply, Perm.mul_apply, hρ1, hρ2]
  exact errataLeftStep3_inv_eq 0

/-- Because `algNo2sLeftStep3Only` fixes `1` on `errataLeftStep3Strategy`, the left-inductive
strategy reduces to `csLeft 5` and is not offended. -/
theorem errataLeftStep3_not_isOffending :
    ¬ IsOffending errataLeftStep3Strategy
        (algNo2sLeftStep3Only (errataLeftStep3Strategy.component 5 le_rfl)) :=
  not_isOffending_of_isLeftInductive_of_fixed errataLeftStep3Strategy
    errataLeftStep3_isLeftInductive errataLeftStep3_fixes_one

end LeftStep3Only

end Papers.arxiv_2601_05971
