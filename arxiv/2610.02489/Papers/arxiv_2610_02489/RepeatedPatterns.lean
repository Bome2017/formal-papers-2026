module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02489.DyckMotzkin
public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Avoiding `111` and Permutations of `{1, 1, 2, 2}` via 2-Regular Matchings

Formalizes the 2-regular word and perfect-matching infrastructure and Theorem
`\ref{thm: repeatedAvoidance}` from Section 6 (`\label{sec:1122}`) of Archer and Laudone
(`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».twoRegularWords`,
  `Papers.«arxiv-2610.02489».avoidingTwoRegularWords`,
  `Papers.«arxiv-2610.02489».multiPermAvoidingCount`: 2-regular words (multipermutations of
  `[k] ∪ [k]`) and the pattern-avoiding count $M_k(\Lambda)$.
- `Papers.«arxiv-2610.02489».twoRegularMatching`,
  `Papers.«arxiv-2610.02489».twoRegularWordsEquivMatchingPerm`,
  `Papers.«arxiv-2610.02489».twoRegular_avoids_1212_2121_iff_isNoncrossing`,
  `Papers.«arxiv-2610.02489».twoRegular_avoids_1221_2112_iff_nonnesting`: correspondence
  between 2-regular words and `TauCeti.PerfectMatching (Fin (2 * k))` together with a value
  permutation in `Equiv.Perm (Fin k)`, identifying `{1212, 2121}`-avoidance with
  `Equiv.Perm.IsNoncrossingMatching` and `{1221, 2112}`-avoidance with nonnesting chords.
- `Papers.«arxiv-2610.02489».avoidingCount_111_repeated_eq_sum`: Theorem
  `\ref{thm: repeatedAvoidance}`, expressing $p_n(111, \Lambda)$ for any $\Lambda$ consisting of
  permutations of $\{1, 1, 2, 2\}$ in terms of $M_k(\Lambda)$ and $a_{n, k}$.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 6 (`\label{sec:1122}`), lines 364–395 (`\ref{thm: repeatedAvoidance}`).
-/

public section

namespace Papers.arxiv_2610_02489

open scoped Nat
open Combinatorics

private theorem orderIsoOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α}
    {m n : ℕ} (hs : s.card = m) (ht : t.card = n) (hst : s = t) (hmn : m = n) (i : Fin m) :
    (s.orderIsoOfFin hs i).1 = (t.orderIsoOfFin ht (i.cast hmn)).1 := by
  subst hst; subst hmn; rfl

/-! ### 2-regular words and multipermutations avoiding a pattern set -/

section TwoRegularWords

/-- The finset of 2-regular words on `Fin k`, i.e., words of length `2 * k` in which every letter
of `Fin k` appears exactly twice. -/
def twoRegularWords (k : ℕ) : Finset (Fin (2 * k) → Fin k) :=
  Finset.univ.filter fun w ↦
    ∀ v : Fin k, (Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v).card = 2

/-- Definitional expansion of `twoRegularWords`. -/
theorem twoRegularWords_def (k : ℕ) :
    twoRegularWords k = Finset.univ.filter fun w ↦
      ∀ v : Fin k, (Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v).card = 2 := by rfl

/-- Membership characterization for `twoRegularWords`. -/
@[simp, grind =]
theorem mem_twoRegularWords {k : ℕ} {w : Fin (2 * k) → Fin k} :
    w ∈ twoRegularWords k ↔
      ∀ v : Fin k, (Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v).card = 2 := by
  simp [twoRegularWords_def]

/-- The finset of 2-regular words on `Fin k` avoiding every pattern in `Λ`. -/
noncomputable def avoidingTwoRegularWords (k : ℕ) (Λ : Set (List ℕ)) :
    Finset (Fin (2 * k) → Fin k) := by
  classical
  exact (twoRegularWords k).filter fun w ↦ ∀ σ ∈ Λ, AvoidsList w σ

/-- Definitional expansion of `avoidingTwoRegularWords`. -/
theorem avoidingTwoRegularWords_def (k : ℕ) (Λ : Set (List ℕ)) :
    avoidingTwoRegularWords k Λ = by
      classical
      exact (twoRegularWords k).filter fun w ↦ ∀ σ ∈ Λ, AvoidsList w σ := by rfl

/-- Membership characterization for `avoidingTwoRegularWords`. -/
@[simp, grind =]
theorem mem_avoidingTwoRegularWords {k : ℕ} {Λ : Set (List ℕ)} {w : Fin (2 * k) → Fin k} :
    w ∈ avoidingTwoRegularWords k Λ ↔
      (∀ v : Fin k, (Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v).card = 2) ∧
        ∀ σ ∈ Λ, AvoidsList w σ := by
  classical
  rw [avoidingTwoRegularWords_def]; simp

/-- The number $M_k(\Lambda)$ of 2-regular words on `Fin k` avoiding every pattern in `Λ`. -/
noncomputable def multiPermAvoidingCount (k : ℕ) (Λ : Set (List ℕ)) : ℕ :=
  (avoidingTwoRegularWords k Λ).card

/-- Definitional expansion of `multiPermAvoidingCount`. -/
theorem multiPermAvoidingCount_def (k : ℕ) (Λ : Set (List ℕ)) :
    multiPermAvoidingCount k Λ = (avoidingTwoRegularWords k Λ).card := by rfl

/-- For `k = 0`, the unique empty word avoids every nonempty pattern, so $M_0(\Lambda) = 1$. -/
@[simp]
theorem multiPermAvoidingCount_zero (Λ : Set (List ℕ)) (hne : ∀ σ ∈ Λ, σ ≠ []) :
    multiPermAvoidingCount 0 Λ = 1 := by
  have huni : avoidingTwoRegularWords 0 Λ = {Fin.elim0} := by
    ext w; simp only [mem_avoidingTwoRegularWords, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ absurd i.isLt (by simp), ?_⟩
    rintro rfl; refine ⟨fun v ↦ Fin.elim0 v, fun σ hσ ↦ ?_⟩
    rw [avoidsList_iff]; rintro ⟨e, _, _⟩
    exact absurd (e ⟨0, List.length_pos_of_ne_nil (hne σ hσ)⟩).isLt (by simp)
  rw [multiPermAvoidingCount_def, huni, Finset.card_singleton]

end TwoRegularWords

/-! ### Induced perfect matchings, chord diagrams, and pattern characterizations -/

section MatchingCorrespondence

private theorem twoRegular_fiber_erase_card {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) (i : Fin (2 * k)) :
    ((Finset.univ.filter fun j : Fin (2 * k) ↦ w j = w i).erase i).card = 1 := by
  have hi : i ∈ Finset.univ.filter fun j : Fin (2 * k) ↦ w j = w i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  rw [Finset.card_erase_of_mem hi, mem_twoRegularWords.mp hw (w i)]

private def twoRegularPartner {k : ℕ} (w : Fin (2 * k) → Fin k) (hw : w ∈ twoRegularWords k)
    (i : Fin (2 * k)) : Fin (2 * k) :=
  ((Finset.univ.filter fun j : Fin (2 * k) ↦ w j = w i).erase i).min'
    (Finset.card_pos.mp (by rw [twoRegular_fiber_erase_card hw i]; decide))

private theorem twoRegularPartner_eq_iff {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) {i j : Fin (2 * k)} :
    twoRegularPartner w hw i = j ↔ j ≠ i ∧ w j = w i := by
  let S := (Finset.univ.filter fun j' : Fin (2 * k) ↦ w j' = w i).erase i
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (twoRegular_fiber_erase_card hw i)
  have hmem : ∀ x, x ∈ S ↔ x = a := fun x ↦ by dsimp only [S]; rw [ha, Finset.mem_singleton]
  have hmin : twoRegularPartner w hw i = a := (hmem _).mp (Finset.min'_mem S _)
  rw [hmin, eq_comm, ← hmem j]; simp [S]

private theorem twoRegularPartner_involutive {k : ℕ} (w : Fin (2 * k) → Fin k)
    (hw : w ∈ twoRegularWords k) : Function.Involutive (twoRegularPartner w hw) := fun i ↦
  have h := (twoRegularPartner_eq_iff hw (i := i)).mp rfl
  (twoRegularPartner_eq_iff hw).mpr ⟨h.1.symm, h.2.symm⟩

/-- The perfect matching on `Fin (2 * k)` induced by a 2-regular word `w`, sending each index `i`
to the unique other index `j ≠ i` with `w j = w i`. -/
def twoRegularMatching {k : ℕ} (w : Fin (2 * k) → Fin k) (hw : w ∈ twoRegularWords k) :
    TauCeti.PerfectMatching (Fin (2 * k)) :=
  TauCeti.PerfectMatching.ofInvolutive (twoRegularPartner_involutive w hw)
    fun i ↦ ((twoRegularPartner_eq_iff hw (i := i)).mp rfl).1

/-- Definitional expansion of `twoRegularMatching` at an index `i`. -/
theorem twoRegularMatching_val_def {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) (i : Fin (2 * k)) :
    (twoRegularMatching w hw).val i =
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ w j = w i).erase i).min'
        (Finset.card_pos.mp (by rw [twoRegular_fiber_erase_card hw i]; decide)) := by
  rw [twoRegularMatching, TauCeti.PerfectMatching.ofInvolutive_apply]; rfl

/-- Characterization of the partner of `i` in `twoRegularMatching w hw`. -/
@[simp]
theorem twoRegularMatching_val_eq_iff {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) {i j : Fin (2 * k)} :
    (twoRegularMatching w hw).val i = j ↔ j ≠ i ∧ w j = w i := by
  rw [twoRegularMatching, TauCeti.PerfectMatching.ofInvolutive_apply]
  exact twoRegularPartner_eq_iff hw

/-- A 2-regular word takes the same value at every index and its partner in
`twoRegularMatching w hw`. -/
theorem apply_twoRegularMatching {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) (i : Fin (2 * k)) : w ((twoRegularMatching w hw).val i) = w i :=
  ((twoRegularMatching_val_eq_iff hw).mp rfl).2

/-- Every index differs from its partner under `twoRegularMatching w hw`. -/
theorem twoRegularMatching_apply_ne {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) (i : Fin (2 * k)) : (twoRegularMatching w hw).val i ≠ i :=
  (twoRegularMatching w hw).apply_ne i

/-- The finset of left endpoints `i < D.val i` of the chords of a perfect matching `D`. -/
def leftEndpoints {n : ℕ} (D : TauCeti.PerfectMatching (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i < D.val i

/-- Definitional expansion of `leftEndpoints`. -/
theorem leftEndpoints_def {n : ℕ} (D : TauCeti.PerfectMatching (Fin n)) :
    leftEndpoints D = Finset.univ.filter fun i : Fin n ↦ i < D.val i := by rfl

/-- Membership characterization for `leftEndpoints`. -/
@[simp, grind =]
theorem mem_leftEndpoints {n : ℕ} {D : TauCeti.PerfectMatching (Fin n)} {i : Fin n} :
    i ∈ leftEndpoints D ↔ i < D.val i := by simp [leftEndpoints_def]

/-- A perfect matching on `Fin (2 * k)` has exactly `k` left endpoints. -/
theorem card_leftEndpoints {k : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * k))) :
    (leftEndpoints D).card = k := by
  let R := Finset.univ.filter fun i : Fin (2 * k) ↦ D.val i < i
  have hdisj : Disjoint (leftEndpoints D) R := Finset.disjoint_left.mpr fun _ hi hR ↦
    lt_asymm (mem_leftEndpoints.mp hi) (Finset.mem_filter.mp hR).2
  have hunion : leftEndpoints D ∪ R = Finset.univ := by
    ext i; simp only [Finset.mem_union, mem_leftEndpoints, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, R]
    exact lt_or_gt_of_ne (D.apply_ne i).symm
  have hcard_eq : (leftEndpoints D).card = R.card := Finset.card_bij (fun i _ ↦ D.val i)
    (fun _ hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [D.apply_apply] using mem_leftEndpoints.mp hi⟩)
    (fun _ _ _ _ h ↦ D.val.injective h)
    (fun j hj ↦ ⟨D.val j, mem_leftEndpoints.mpr
      (by simpa [D.apply_apply] using (Finset.mem_filter.mp hj).2), D.apply_apply j⟩)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, ← hcard_eq] at hsum; omega

private def matchingLeftEndpoint {k : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * k)))
    (i : Fin (2 * k)) : leftEndpoints D :=
  ⟨min i (D.val i), mem_leftEndpoints.mpr (by
    rcases lt_or_gt_of_ne (D.apply_ne i).symm with h | h
    · simpa [min_eq_left h.le] using h
    · simpa [min_eq_right h.le, D.apply_apply] using h)⟩

private theorem matchingLeftEndpoint_apply_val {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (i : Fin (2 * k)) :
    matchingLeftEndpoint D (D.val i) = matchingLeftEndpoint D i := by
  ext1; simp [matchingLeftEndpoint, D.apply_apply, min_comm]

private theorem matchingLeftEndpoint_of_mem {k : ℕ}
    {D : TauCeti.PerfectMatching (Fin (2 * k))} {a : Fin (2 * k)} (ha : a ∈ leftEndpoints D) :
    matchingLeftEndpoint D a = ⟨a, ha⟩ := by
  ext1; exact min_eq_left (mem_leftEndpoints.mp ha).le

private theorem matchingLeftEndpoint_eq_iff {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (j : Fin (2 * k)) (a : leftEndpoints D) :
    matchingLeftEndpoint D j = a ↔ j = a.1 ∨ j = D.val a.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ matchingLeftEndpoint_of_mem a.2)
    fun h ↦ by rw [h, matchingLeftEndpoint_apply_val, matchingLeftEndpoint_of_mem a.2]⟩
  have hv : min j (D.val j) = a.1 := congrArg Subtype.val h
  rcases lt_or_gt_of_ne (D.apply_ne j).symm with hlt | hlt
  · exact Or.inl (by simpa [min_eq_left hlt.le] using hv)
  · exact Or.inr (D.apply_eq_of_apply_eq (by simpa [min_eq_right hlt.le] using hv)).symm

private noncomputable def twoRegularToPerm {k : ℕ} (w : { w // w ∈ twoRegularWords k }) :
    Equiv.Perm (Fin k) :=
  let D := twoRegularMatching w.1 w.2
  let iso := (leftEndpoints D).orderIsoOfFin (card_leftEndpoints D)
  let f : Fin k → Fin k := fun r ↦ w.1 (iso r).1
  have hinj : Function.Injective f := fun r s hrs ↦ by
    by_contra hne
    have hne' : (iso r).1 ≠ (iso s).1 := fun h ↦ hne (iso.injective (Subtype.ext h))
    have hds : D.val (iso r).1 = (iso s).1 :=
      (twoRegularMatching_val_eq_iff w.2).mpr ⟨hne'.symm, hrs.symm⟩
    exact lt_asymm (hds ▸ mem_leftEndpoints.mp (iso r).2)
      (by simpa [D.apply_eq_of_apply_eq hds] using mem_leftEndpoints.mp (iso s).2)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private def wordOfMatchingPerm {k : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * k)))
    (π : Equiv.Perm (Fin k)) (i : Fin (2 * k)) : Fin k :=
  π (((leftEndpoints D).orderIsoOfFin (card_leftEndpoints D)).symm (matchingLeftEndpoint D i))

private theorem wordOfMatchingPerm_mem {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (π : Equiv.Perm (Fin k)) :
    wordOfMatchingPerm D π ∈ twoRegularWords k := by
  rw [mem_twoRegularWords]; intro v
  let iso := (leftEndpoints D).orderIsoOfFin (card_leftEndpoints D); let a := iso (π.symm v)
  have hfilt : (Finset.univ.filter fun j : Fin (2 * k) ↦
      wordOfMatchingPerm D π j = v) = {a.1, D.val a.1} := by
    ext j; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_right (Finset.mem_univ j), ← matchingLeftEndpoint_eq_iff D j a]
    exact ⟨fun h ↦ iso.symm.injective (π.injective (by simpa [a, iso, wordOfMatchingPerm] using h)),
      fun h ↦ by simp [wordOfMatchingPerm, h, a, iso]⟩
  rw [hfilt, Finset.card_pair (D.apply_ne a.1).symm]

private theorem twoRegularMatching_wordOfMatchingPerm {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (π : Equiv.Perm (Fin k)) :
    twoRegularMatching (wordOfMatchingPerm D π) (wordOfMatchingPerm_mem D π) = D := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [twoRegularMatching_val_eq_iff (wordOfMatchingPerm_mem D π)]
  exact ⟨D.apply_ne i, by simp only [wordOfMatchingPerm, matchingLeftEndpoint_apply_val]⟩

/-- Bijection between 2-regular words on `Fin k` and pairs `(D, π)` of a perfect matching
`D : TauCeti.PerfectMatching (Fin (2 * k))` and a permutation `π : Equiv.Perm (Fin k)` labeling
the `k` left endpoints of `D` in increasing order. -/
noncomputable def twoRegularWordsEquivMatchingPerm (k : ℕ) :
    { w // w ∈ twoRegularWords k } ≃
      TauCeti.PerfectMatching (Fin (2 * k)) × Equiv.Perm (Fin k) where
  toFun w := (twoRegularMatching w.1 w.2, twoRegularToPerm w)
  invFun p := ⟨wordOfMatchingPerm p.1 p.2, wordOfMatchingPerm_mem p.1 p.2⟩
  left_inv w := by
    ext1; funext i; dsimp only [wordOfMatchingPerm, twoRegularToPerm]
    let D := twoRegularMatching w.1 w.2
    let iso := (leftEndpoints D).orderIsoOfFin (card_leftEndpoints D)
    let a := matchingLeftEndpoint D i
    change w.1 (iso (iso.symm a)).1 = w.1 i
    rw [congrArg Subtype.val (iso.apply_symm_apply a)]
    rcases (matchingLeftEndpoint_eq_iff D i a).mp rfl with h | h
    · rw [h]
    · rw [h, apply_twoRegularMatching w.2]
  right_inv p := by
    obtain ⟨D, π⟩ := p; dsimp only; have hD := twoRegularMatching_wordOfMatchingPerm D π
    refine Prod.ext hD ?_; ext r; dsimp only [twoRegularToPerm]; rw [Equiv.ofBijective_apply]
    let iso := (leftEndpoints D).orderIsoOfFin (card_leftEndpoints D)
    have hiso := orderIsoOfFin_congr (card_leftEndpoints _) (card_leftEndpoints D)
      (congrArg leftEndpoints hD) rfl r
    change (wordOfMatchingPerm D π (((leftEndpoints _).orderIsoOfFin _) r).1 : ℕ) = (π r : ℕ)
    rw [hiso]; change (π (iso.symm (matchingLeftEndpoint D (iso r).1)) : ℕ) = (π r : ℕ)
    rw [matchingLeftEndpoint_of_mem (iso r).2, iso.symm_apply_apply]

/-- First projection of `twoRegularWordsEquivMatchingPerm` is `twoRegularMatching`. -/
@[simp]
theorem twoRegularWordsEquivMatchingPerm_apply_fst {k : ℕ} (w : { w // w ∈ twoRegularWords k }) :
    (twoRegularWordsEquivMatchingPerm k w).1 = twoRegularMatching w.1 w.2 := by rfl

/-- Second projection of `twoRegularWordsEquivMatchingPerm` evaluates `w` at the `r`-th left
endpoint of `twoRegularMatching w.1 w.2`. -/
@[simp]
theorem twoRegularWordsEquivMatchingPerm_apply_snd {k : ℕ}
    (w : { w // w ∈ twoRegularWords k }) (r : Fin k) :
    (twoRegularWordsEquivMatchingPerm k w).2 r =
      w.1 (((leftEndpoints (twoRegularMatching w.1 w.2)).orderIsoOfFin
        (card_leftEndpoints _)) r).1 := by rfl

/-- The word recovered from `(D, π)` takes the same value at `i` and `D.val i`. -/
theorem apply_twoRegularWordsEquivMatchingPerm_symm_matching {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (π : Equiv.Perm (Fin k)) (i : Fin (2 * k)) :
    ((twoRegularWordsEquivMatchingPerm k).symm (D, π)).1 (D.val i) =
      ((twoRegularWordsEquivMatchingPerm k).symm (D, π)).1 i := by
  change wordOfMatchingPerm D π (D.val i) = wordOfMatchingPerm D π i
  simp only [wordOfMatchingPerm, matchingLeftEndpoint_apply_val]

/-- The matching induced by `(twoRegularWordsEquivMatchingPerm k).symm (D, π)` is `D`. -/
@[simp]
theorem twoRegularMatching_symm {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (π : Equiv.Perm (Fin k)) :
    twoRegularMatching ((twoRegularWordsEquivMatchingPerm k).symm (D, π)).1
      ((twoRegularWordsEquivMatchingPerm k).symm (D, π)).2 = D :=
  twoRegularMatching_wordOfMatchingPerm D π

/-- The word recovered from `(D, π)` evaluates to `π r` at the `r`-th left endpoint of `D`. -/
@[simp]
theorem twoRegularWordsEquivMatchingPerm_symm_left {k : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * k))) (π : Equiv.Perm (Fin k)) (r : Fin k) :
    ((twoRegularWordsEquivMatchingPerm k).symm (D, π)).1
        ((leftEndpoints D).orderEmbOfFin (card_leftEndpoints D) r) = π r := by
  let iso := (leftEndpoints D).orderIsoOfFin (card_leftEndpoints D)
  change π (iso.symm (matchingLeftEndpoint D (iso r).1)) = π r
  rw [matchingLeftEndpoint_of_mem (iso r).2, iso.symm_apply_apply]

/-- There are `(2 * k - 1)‼ * k!` 2-regular words on `Fin k`. -/
theorem card_twoRegularWords (k : ℕ) : (twoRegularWords k).card = (2 * k - 1)‼ * k.factorial := by
  rw [← Fintype.card_coe, Fintype.card_congr (twoRegularWordsEquivMatchingPerm k),
    Fintype.card_prod, TauCeti.card_perfectMatching (Fin (2 * k)) (Fintype.card_fin (2 * k)),
    Fintype.card_perm, Fintype.card_fin]

private theorem strictMono_four {α : Type*} [Preorder α] {a b c d : α}
    (hab : a < b) (hbc : b < c) (hcd : c < d) : StrictMono ![a, b, c, d] :=
  Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> assumption

private theorem not_avoidsList_ofFn {n m : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} {f : Fin m → ℕ} (hf : ∀ i, f i = 1 ∨ f i = 2)
    {e : Fin m → Fin n} (he : StrictMono e) {x y : α} (hxy : x < y)
    (hw : ∀ i, w (e i) = if f i = 1 then x else y) : ¬ AvoidsList w (List.ofFn f) := by
  rw [avoidsList_iff, not_not]
  have hget (i : Fin (List.ofFn f).length) :
      (List.ofFn f)[i] = f (i.cast List.length_ofFn) := by
    rw [Fin.getElem_fin, List.getElem_ofFn]; rfl
  refine ⟨fun i ↦ e (i.cast List.length_ofFn), fun _ _ hij ↦ he hij, fun r s ↦ ?_⟩
  rcases hf (r.cast List.length_ofFn) with hr | hr <;>
    rcases hf (s.cast List.length_ofFn) with hs | hs <;>
    simp only [Function.comp_apply, hget, hw, hr, hs] <;> simp [hxy, hxy.not_gt]

private theorem not_avoids_pair_of_four {k : ℕ} {w : Fin (2 * k) → Fin k}
    {p₁ p₂ : List ℕ} {f : Fin 4 → ℕ} (hf : ∀ i, f i = 1 ∨ f i = 2)
    (h1 : p₁ = List.ofFn f) (h2 : p₂ = List.ofFn (fun i ↦ 3 - f i))
    {e : Fin 4 → Fin (2 * k)} (he : StrictMono e) {x y : Fin k} (hxy : x ≠ y)
    (heval : ∀ i : Fin 4, w (e i) = if f i = 1 then x else y)
    (h : ∀ σ ∈ ({p₁, p₂} : Set (List ℕ)), AvoidsList w σ) : False := by
  subst h1; subst h2
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact not_avoidsList_ofFn hf he hlt heval (h _ (Set.mem_insert _ _))
  · exact hxy rfl
  · exact not_avoidsList_ofFn (f := fun i ↦ 3 - f i)
      (fun i ↦ by rcases hf i with h' | h' <;> simp [h']) he hgt
      (fun i ↦ by rcases hf i with h' | h' <;> simp [h', heval i])
      (h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private theorem contains_pairs_of_not_avoidsList {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) {pat : List ℕ} (hnot : ¬ AvoidsList w pat)
    (hlen : pat.length = 4) {r₁ r₂ s₁ s₂ : Fin 4}
    (hr : pat[r₁.1]? = pat[r₂.1]?) (hs : pat[s₁.1]? = pat[s₂.1]?)
    (hr12 : r₁ < r₂) (hs12 : s₁ < s₂) :
    ∃ e : Fin 4 → Fin (2 * k), (e 0 < e 1 ∧ e 1 < e 2 ∧ e 2 < e 3) ∧
      (twoRegularMatching w hw).val (e r₁) = e r₂ ∧
      (twoRegularMatching w hw).val (e s₁) = e s₂ := by
  rw [avoidsList_iff_lt_and_eq, not_not] at hnot
  obtain ⟨e, he, _, heq⟩ := hnot
  let e' : Fin 4 → Fin (2 * k) := fun i ↦ e (i.cast hlen.symm)
  have he' : StrictMono e' := fun _ _ hij ↦ he hij
  have get_eq {a b : Fin 4} (hab : pat[a.1]? = pat[b.1]?) :
      pat[a.cast hlen.symm] = pat[b.cast hlen.symm] := by
    have ha : a.1 < pat.length := by omega
    have hb : b.1 < pat.length := by omega
    exact Option.some.inj ((List.getElem?_eq_getElem ha).symm.trans
      (hab.trans (List.getElem?_eq_getElem hb)))
  exact ⟨e', ⟨he' (by decide), he' (by decide), he' (by decide)⟩,
    (twoRegularMatching_val_eq_iff hw).mpr
      ⟨(he' hr12).ne', ((heq (r₁.cast hlen.symm) (r₂.cast hlen.symm)).mpr (get_eq hr)).symm⟩,
    (twoRegularMatching_val_eq_iff hw).mpr
      ⟨(he' hs12).ne', ((heq (s₁.cast hlen.symm) (s₂.cast hlen.symm)).mpr (get_eq hs)).symm⟩⟩

private theorem ne_of_lt_lt_partner {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) {a b : Fin (2 * k)}
    (hab : a < b) (hbc : b < (twoRegularMatching w hw).val a) : w a ≠ w b := fun heq ↦
  hbc.ne ((twoRegularMatching_val_eq_iff hw).mpr ⟨hab.ne', heq.symm⟩).symm

/-- A 2-regular word avoids `{1212, 2121}` iff its induced perfect matching is a noncrossing
matching in the sense of `TauCeti.Combinatorics.ChordDiagram`. -/
theorem twoRegular_avoids_1212_2121_iff_isNoncrossing {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) :
    (∀ σ ∈ ({pat1212, pat2121} : Set (List ℕ)), AvoidsList w σ) ↔
      (twoRegularMatching w hw).val.IsNoncrossingMatching := by
  constructor
  · rw [Equiv.Perm.isNoncrossingMatching_iff]; intro h a b hab hba hlt
    exact not_avoids_pair_of_four (f := ![1, 2, 1, 2]) (fun i ↦ by fin_cases i <;> decide)
      rfl rfl (strictMono_four hab hba hlt) (ne_of_lt_lt_partner hw hab hba)
      (fun i ↦ by fin_cases i <;> simp [apply_twoRegularMatching hw]) h
  · rw [Equiv.Perm.isNoncrossingMatching_iff]; intro hnc σ hσ
    rcases hσ with rfl | rfl <;> {
      by_contra hnot
      obtain ⟨e, ⟨h01, h12, h23⟩, h02, h13⟩ := contains_pairs_of_not_avoidsList hw hnot rfl
        (r₁ := 0) (r₂ := 2) (s₁ := 1) (s₂ := 3) rfl rfl (by decide) (by decide)
      exact hnc h01 (h02.symm ▸ h12) (h02.symm ▸ h13.symm ▸ h23) }

/-- A 2-regular word avoids `{1221, 2112}` iff its induced perfect matching is nonnesting
(has no `a < b < σ b < σ a`). -/
theorem twoRegular_avoids_1221_2112_iff_nonnesting {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) :
    (∀ σ ∈ ({pat1221, pat2112} : Set (List ℕ)), AvoidsList w σ) ↔
      ∀ ⦃a b : Fin (2 * k)⦄, a < b → b < (twoRegularMatching w hw).val b →
        ¬ (twoRegularMatching w hw).val b < (twoRegularMatching w hw).val a := by
  constructor
  · intro h a b hab hbb hba
    exact not_avoids_pair_of_four (f := ![1, 2, 2, 1]) (fun i ↦ by fin_cases i <;> decide)
      rfl rfl (strictMono_four hab hbb hba) (ne_of_lt_lt_partner hw hab (hbb.trans hba))
      (fun i ↦ by fin_cases i <;> simp [apply_twoRegularMatching hw]) h
  · intro hnn σ hσ
    rcases hσ with rfl | rfl <;> {
      by_contra hnot
      obtain ⟨e, ⟨h01, h12, h23⟩, h03, h12'⟩ := contains_pairs_of_not_avoidsList hw hnot rfl
        (r₁ := 0) (r₂ := 3) (s₁ := 1) (s₂ := 2) rfl rfl (by decide) (by decide)
      exact hnn h01 (h12'.symm ▸ h12) (h03.symm ▸ h12'.symm ▸ h23) }

end MatchingCorrespondence

/-! ### General avoidance theorem for `{111}` and permutations of `{1, 1, 2, 2}` -/

section RepeatedAvoidanceTheorem

private abbrev doubleSet {n : ℕ} (c : Fin n →₀ ℕ) := Finset.univ.filter fun j : Fin n ↦ c j = 2
private abbrev singleSet {n : ℕ} (c : Fin n →₀ ℕ) := Finset.univ.filter fun j : Fin n ↦ c j = 1
private abbrev doubleIso {n : ℕ} (c : Fin n →₀ ℕ) := (doubleSet c).orderIsoOfFin rfl
private abbrev doublePre {n : ℕ} (c : Fin n →₀ ℕ) (x : Fin n → Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ x i ∈ doubleSet c

private theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (g : Fin n → α) (a : α) :
    (List.ofFn g).count a = (Finset.univ.filter fun j : Fin n ↦ g j = a).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]; simp only [beq_iff_eq]; omega

private theorem eq_of_monotone_of_occupationCount_eq {n : ℕ} {x y : Fin n → Fin n}
    (hx : Monotone x) (hy : Monotone y) (hocc : occupationCount x = occupationCount y) : x = y :=
  List.ofFn_injective <| List.Perm.eq_of_pairwise' hx.sortedLE_ofFn.pairwise
    hy.sortedLE_ofFn.pairwise (List.perm_iff_count.mpr fun j ↦ by
      simp only [count_ofFn_eq_card_filter, ← occupationCount_apply, hocc])

private theorem occ_le_one_of_not_mem_doubleSet {n : ℕ} {c : Fin n →₀ ℕ}
    (hle : ∀ j : Fin n, c j ≤ 2) {j : Fin n} (hj : j ∉ doubleSet c) : c j ≤ 1 := by
  have := hle j; have h2 : c j ≠ 2 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  omega

private theorem card_singletons_of_occupationCount_le_two {n : ℕ} {c : Fin n →₀ ℕ}
    (hdeg : c.degree = n) (hle : ∀ j : Fin n, c j ≤ 2) :
    (singleSet c).card = n - 2 * (doubleSet c).card := by
  have hsum : n = ∑ j : Fin n, c j := by simpa [Finsupp.degree_eq_sum] using hdeg.symm
  have hsplit : ∑ j : Fin n, c j = (singleSet c).card + 2 * (doubleSet c).card := by
    have hpt (j : Fin n) :
        c j = (if c j = 1 then 1 else 0) + 2 * (if c j = 2 then 1 else 0) := by
      have := hle j; rcases (by omega : c j = 0 ∨ c j = 1 ∨ c j = 2) with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.card_filter]
  omega

private theorem exists_ne_getElem_eq_of_perm_1122 {σ : List ℕ}
    (hσ : σ.Perm [1, 1, 2, 2]) (r : Fin σ.length) :
    ∃ s : Fin σ.length, s ≠ r ∧ σ[s.1] = σ[r.1] := by
  have hcnt : σ.count σ[r.1] = 2 := by
    rw [hσ.count_eq]
    rcases by simpa using hσ.mem_iff.mp (List.getElem_mem r.2) with h | h <;> simp [h]
  have hcard : (Finset.univ.filter fun s : Fin σ.length ↦ σ[s.1] = σ[r.1]).card = 2 := by
    rw [← count_ofFn_eq_card_filter (fun s : Fin σ.length ↦ σ[s.1]), List.ofFn_getElem, hcnt]
  have hr : r ∈ Finset.univ.filter fun s : Fin σ.length ↦ σ[s.1] = σ[r.1] :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr, hcard]; decide)
  rw [Finset.mem_erase, Finset.mem_filter] at hs; exact ⟨s, hs.1, hs.2.2⟩

private theorem avoidsList_fiber_iff_of_perm_1122 {n k : ℕ} {x : Fin n → Fin n}
    {R I : Finset (Fin n)} {hI : I.card = 2 * k} {hR : R.card = k}
    (hx_occ : ∀ j ∉ R, occupationCount x j ≤ 1) (hx_mem : ∀ i : Fin n, i ∈ I ↔ x i ∈ R)
    {w : Fin (2 * k) → Fin k}
    (hxw : ∀ t : Fin (2 * k), x ((I.orderIsoOfFin hI t).1) = (R.orderIsoOfFin hR (w t)).1)
    {σ : List ℕ} (hσ : σ.Perm [1, 1, 2, 2]) : AvoidsList x σ ↔ AvoidsList w σ := by
  let f : Fin (2 * k) → Fin n := fun t ↦ (I.orderIsoOfFin hI t).1
  let g : Fin k → Fin n := fun v ↦ (R.orderIsoOfFin hR v).1
  have hg : StrictMono g := fun _ _ h ↦ (R.orderIsoOfFin hR).strictMono h
  refine ⟨fun hx ↦ ?_, fun hw ↦ ?_⟩
  · have hfg : x ∘ f = g ∘ w := funext hxw
    rw [← avoidsList_comp_strictMono_left hg σ, ← hfg]
    exact avoidsList_comp_strictMono (fun _ _ h ↦ (I.orderIsoOfFin hI).strictMono h) hx
  · rw [avoidsList_iff]; rintro ⟨e, he, hiso⟩
    have he_mem (r : Fin σ.length) : e r ∈ I := by
      rw [hx_mem]; by_contra hnot
      obtain ⟨s, hne, hseq⟩ := exists_ne_getElem_eq_of_perm_1122 hσ r
      have hx_eq : x (e s) = x (e r) := le_antisymm
        (not_lt.mp ((hiso r s).not.mpr (by simp [hseq])))
        (not_lt.mp ((hiso s r).not.mpr (by simp [hseq])))
      have hsub : ({e r, e s} : Finset (Fin n)) ⊆
          Finset.univ.filter fun i : Fin n ↦ x i = x (e r) :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq⟩)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h ↦ hne (he.injective h.symm)), ← occupationCount_apply] at hcard
      have hle := hx_occ (x (e r)) hnot; omega
    let e' : Fin σ.length → Fin (2 * k) := fun r ↦ (I.orderIsoOfFin hI).symm ⟨e r, he_mem r⟩
    have hpt (r) : g (w (e' r)) = x (e r) := by
      change (R.orderIsoOfFin hR (w (e' r))).1 = x (e r)
      rw [← hxw, congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨e r, he_mem r⟩)]
    exact (avoidsList_iff.mp ((avoidsList_comp_strictMono_left hg σ).mpr hw))
      ⟨e', fun _ _ hrs ↦ (I.orderIsoOfFin hI).symm.strictMono (Subtype.mk_lt_mk.mpr (he hrs)),
        fun r s ↦ by simpa [hpt] using hiso r s⟩

private theorem card_compl_of_card_eq {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m) :
    (Iᶜ).card = n - m := by
  have hc := Finset.card_add_card_compl I; rw [Fintype.card_fin, hI] at hc; omega

private theorem card_double_preimage_eq {n : ℕ} {c : Fin n →₀ ℕ} {x : Fin n → Fin n}
    (hx : occupationCount x = c) : (doublePre c x).card = 2 * (doubleSet c).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := doublePre c x) (t := doubleSet c)
    fun _ hi ↦ (Finset.mem_filter.mp hi).2]
  have hconst : ∀ j ∈ doubleSet c, ((doublePre c x).filter fun i ↦ x i = j).card = 2 := by
    intro j hj
    have heq : (doublePre c x).filter (fun i ↦ x i = j) = Finset.univ.filter fun i ↦ x i = j := by
      ext i; simp only [doublePre, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hj, h⟩⟩
    rw [heq, ← occupationCount_apply, hx]; exact (Finset.mem_filter.mp hj).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem fiber_not_mem_double_mem_singleton {n : ℕ} {c : Fin n →₀ ℕ}
    (hle : ∀ j : Fin n, c j ≤ 2) {x : Fin n → Fin n} (hx : occupationCount x = c) {i : Fin n}
    (hi : i ∉ doublePre c x) : x i ∈ singleSet c := by
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  have hpos : 1 ≤ c (x i) := by
    rw [← hx, occupationCount_apply]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hne2 : c (x i) ≠ 2 := fun h2 ↦ hi (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
  have hle2 := hle (x i); omega

private noncomputable def fiberToWord {n : ℕ} (Λ : Set (List ℕ))
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2]) {c : Fin n →₀ ℕ} (hle : ∀ j : Fin n, c j ≤ 2)
    (I : Finset (Fin n)) (hI : I.card = 2 * (doubleSet c).card) (x : Fin n → Fin n)
    (hx_occ : occupationCount x = c) (hx_av : ∀ σ ∈ Λ, AvoidsList x σ)
    (hx_I : doublePre c x = I) :
    { w // w ∈ avoidingTwoRegularWords (doubleSet c).card Λ } :=
  let iIso := I.orderIsoOfFin hI
  have hmem : ∀ i ∈ I, x i ∈ doubleSet c := fun i hi ↦
    (Finset.mem_filter.mp (show i ∈ doublePre c x from hx_I.symm ▸ hi)).2
  let w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card := fun t ↦
    (doubleIso c).symm ⟨x (iIso t).1, hmem (iIso t).1 (iIso t).2⟩
  have hxw (t) : x (iIso t).1 = (doubleIso c (w t)).1 :=
    (congrArg Subtype.val ((doubleIso c).apply_symm_apply
      ⟨x (iIso t).1, hmem (iIso t).1 (iIso t).2⟩)).symm
  have hw_reg (v : Fin (doubleSet c).card) :
      (Finset.univ.filter fun t : Fin (2 * (doubleSet c).card) ↦ w t = v).card = 2 := by
    have hfib : (Finset.univ.filter fun t : Fin (2 * (doubleSet c).card) ↦ w t = v).card =
        (Finset.univ.filter fun i : Fin n ↦ x i = (doubleIso c v).1).card := by
      refine Finset.card_bij (fun t _ ↦ (iIso t).1)
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hxw, (Finset.mem_filter.mp ht).2]⟩)
        (fun _ _ _ _ h ↦ iIso.injective (Subtype.ext h)) (fun i hi ↦ ?_)
      have hxi : x i = (doubleIso c v).1 := (Finset.mem_filter.mp hi).2
      have hiI : i ∈ I := hx_I ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi ▸ (doubleIso c v).2⟩
      refine ⟨iIso.symm ⟨i, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (doubleIso c).injective
        (Subtype.ext (by
          rw [← hxw, congrArg Subtype.val (iIso.apply_symm_apply ⟨i, hiI⟩), hxi]))⟩,
        congrArg Subtype.val (iIso.apply_symm_apply ⟨i, hiI⟩)⟩
    rw [hfib, ← occupationCount_apply, hx_occ]; exact (Finset.mem_filter.mp (doubleIso c v).2).2
  have hw_av : ∀ σ ∈ Λ, AvoidsList w σ := fun σ hσ ↦
    (avoidsList_fiber_iff_of_perm_1122
      (fun j hj ↦ hx_occ.symm ▸ occ_le_one_of_not_mem_doubleSet hle hj)
      (fun i ↦ by rw [← hx_I, Finset.mem_filter, and_iff_right (Finset.mem_univ _)])
      hxw (hΛ σ hσ)).mp (hx_av σ hσ)
  ⟨w, mem_avoidingTwoRegularWords.mpr ⟨hw_reg, hw_av⟩⟩

private noncomputable def fiberToPerm {n : ℕ} {c : Fin n →₀ ℕ} (hdeg : c.degree = n)
    (hle : ∀ j : Fin n, c j ≤ 2) (I : Finset (Fin n)) (hI : I.card = 2 * (doubleSet c).card)
    (x : Fin n → Fin n) (hx_occ : occupationCount x = c) (hx_I : doublePre c x = I) :
    ↥(Iᶜ) ≃ ↥(singleSet c) := by
  let f : ↥(Iᶜ) → ↥(singleSet c) := fun u ↦ ⟨x u.1,
    fiber_not_mem_double_mem_singleton hle hx_occ (by rw [hx_I]; exact Finset.mem_compl.mp u.2)⟩
  have hinj : Function.Injective f := fun u₁ u₂ hu ↦ by
    by_contra hne
    have hcard : (Finset.univ.filter fun i : Fin n ↦ x i = x u₁.1).card = 1 := by
      rw [← occupationCount_apply, hx_occ]
      exact (Finset.mem_filter.mp (fiber_not_mem_double_mem_singleton hle hx_occ
        (by rw [hx_I]; exact Finset.mem_compl.mp u₁.2))).2
    have hsub : ({u₁.1, u₂.1} : Finset (Fin n)) ⊆
        Finset.univ.filter fun i : Fin n ↦ x i = x u₁.1 :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Subtype.val hu).symm⟩)⟩
    have hle2 := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h ↦ hne (Subtype.ext h)), hcard] at hle2; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    simp only [Fintype.card_coe, card_compl_of_card_eq I hI,
      card_singletons_of_occupationCount_le_two hdeg hle]⟩)

private def fiberInvFun {n : ℕ} {c : Fin n →₀ ℕ} (I : Finset (Fin n))
    (hI : I.card = 2 * (doubleSet c).card)
    (w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card) (π : ↥(Iᶜ) ≃ ↥(singleSet c))
    (i : Fin n) : Fin n :=
  if hi : i ∈ I then (doubleIso c (w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩))).1
  else (π ⟨i, Finset.mem_compl.mpr hi⟩).1

private theorem fiberInvFun_of_mem {n : ℕ} {c : Fin n →₀ ℕ} (I : Finset (Fin n))
    (hI : I.card = 2 * (doubleSet c).card)
    (w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card) (π : ↥(Iᶜ) ≃ ↥(singleSet c))
    {i : Fin n} (hi : i ∈ I) :
    fiberInvFun I hI w π i = (doubleIso c (w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩))).1 := by
  dsimp only [fiberInvFun]; split_ifs; rfl

private theorem fiberInvFun_of_not_mem {n : ℕ} {c : Fin n →₀ ℕ} (I : Finset (Fin n))
    (hI : I.card = 2 * (doubleSet c).card)
    (w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card) (π : ↥(Iᶜ) ≃ ↥(singleSet c))
    {i : Fin n} (hi : i ∉ I) :
    fiberInvFun I hI w π i = (π ⟨i, Finset.mem_compl.mpr hi⟩).1 := by
  dsimp only [fiberInvFun]; split_ifs; rfl

private theorem fiberInvFun_orderIso {n : ℕ} {c : Fin n →₀ ℕ} (I : Finset (Fin n))
    (hI : I.card = 2 * (doubleSet c).card)
    (w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card) (π : ↥(Iᶜ) ≃ ↥(singleSet c))
    (t : Fin (2 * (doubleSet c).card)) :
    fiberInvFun I hI w π ((I.orderIsoOfFin hI) t).1 = (doubleIso c (w t)).1 := by
  rw [fiberInvFun_of_mem I hI w π ((I.orderIsoOfFin hI) t).2]
  change (doubleIso c (w ((I.orderIsoOfFin hI).symm (I.orderIsoOfFin hI t)))).1 = _
  rw [(I.orderIsoOfFin hI).symm_apply_apply]

private theorem fiberInvFun_mem_R_iff {n : ℕ} {c : Fin n →₀ ℕ} (I : Finset (Fin n))
    (hI : I.card = 2 * (doubleSet c).card)
    (w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card) (π : ↥(Iᶜ) ≃ ↥(singleSet c))
    (i : Fin n) : fiberInvFun I hI w π i ∈ doubleSet c ↔ i ∈ I := by
  by_cases hi : i ∈ I
  · rw [fiberInvFun_of_mem I hI w π hi]; exact ⟨fun _ ↦ hi, fun _ ↦ (doubleIso c _).2⟩
  · rw [fiberInvFun_of_not_mem I hI w π hi]
    exact ⟨fun hR ↦ absurd ((Finset.mem_filter.mp hR).2.symm.trans
      (Finset.mem_filter.mp (π ⟨i, Finset.mem_compl.mpr hi⟩).2).2) (by decide),
      fun h ↦ absurd h hi⟩

private theorem occupationCount_fiberInvFun {n : ℕ} {c : Fin n →₀ ℕ}
    (hle : ∀ j : Fin n, c j ≤ 2) (I : Finset (Fin n)) (hI : I.card = 2 * (doubleSet c).card)
    {w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card}
    (hw : w ∈ twoRegularWords (doubleSet c).card) (π : ↥(Iᶜ) ≃ ↥(singleSet c)) :
    occupationCount (fiberInvFun I hI w π) = c := by
  let iIso := I.orderIsoOfFin hI
  ext j; rw [occupationCount_apply]
  rcases (by have := hle j; omega : c j = 0 ∨ c j = 1 ∨ c j = 2) with hj | hj | hj
  · rw [hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ heq
    by_cases hi : i ∈ I
    · have h2 := (Finset.mem_filter.mp ((fiberInvFun_mem_R_iff I hI w π i).mpr hi)).2
      rw [heq] at h2; omega
    · rw [fiberInvFun_of_not_mem I hI w π hi] at heq
      have h1 := (Finset.mem_filter.mp (π ⟨i, Finset.mem_compl.mpr hi⟩).2).2
      rw [heq] at h1; omega
  · have hjS : j ∈ singleSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let u₀ := π.symm ⟨j, hjS⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ fiberInvFun I hI w π i = j) = {u₀.1} := by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ _)]
      refine ⟨fun heq ↦ ?_, fun h ↦ by
        rw [h, fiberInvFun_of_not_mem I hI w π (Finset.mem_compl.mp u₀.2)]
        exact congrArg Subtype.val (π.apply_symm_apply ⟨j, hjS⟩)⟩
      have hi : i ∉ I := fun hiI ↦ by
        have h2 := (Finset.mem_filter.mp ((fiberInvFun_mem_R_iff I hI w π i).mpr hiI)).2
        rw [heq] at h2; omega
      rw [fiberInvFun_of_not_mem I hI w π hi] at heq
      have hu := congrArg π.symm (Subtype.ext heq : π ⟨i, Finset.mem_compl.mpr hi⟩ = ⟨j, hjS⟩)
      rw [π.symm_apply_apply] at hu; exact congrArg Subtype.val hu
    rw [hfilt, Finset.card_singleton, hj]
  · have hjR : j ∈ doubleSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let v₀ := (doubleIso c).symm ⟨j, hjR⟩
    have hj' : (doubleIso c v₀).1 = j :=
      congrArg Subtype.val ((doubleIso c).apply_symm_apply ⟨j, hjR⟩)
    have hfib : (Finset.univ.filter fun i : Fin n ↦ fiberInvFun I hI w π i = j).card =
        (Finset.univ.filter fun t : Fin (2 * (doubleSet c).card) ↦ w t = v₀).card := by
      refine Finset.card_bij
        (fun i hi ↦ iIso.symm ⟨i, (fiberInvFun_mem_R_iff I hI w π i).mp
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.symm ▸ hj⟩)⟩)
        (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val (iIso.symm.injective h))
        (fun t ht ↦ ⟨(iIso t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [fiberInvFun_orderIso, (Finset.mem_filter.mp ht).2, hj']⟩, iIso.symm_apply_apply t⟩)
      have heq := (Finset.mem_filter.mp hi).2
      have hiI := (fiberInvFun_mem_R_iff I hI w π i).mp
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hj⟩)
      rw [fiberInvFun_of_mem I hI w π hiI] at heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (doubleIso c).injective (Subtype.ext (heq.trans hj'.symm))⟩
    rw [hfib, mem_twoRegularWords.mp hw v₀, hj]

private theorem avoidsList_fiberInvFun {n : ℕ} (Λ : Set (List ℕ))
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2]) {c : Fin n →₀ ℕ} (hle : ∀ j : Fin n, c j ≤ 2)
    (I : Finset (Fin n)) (hI : I.card = 2 * (doubleSet c).card)
    {w : Fin (2 * (doubleSet c).card) → Fin (doubleSet c).card}
    (hw : w ∈ avoidingTwoRegularWords (doubleSet c).card Λ) (π : ↥(Iᶜ) ≃ ↥(singleSet c)) :
    ∀ σ ∈ Λ, AvoidsList (fiberInvFun I hI w π) σ := fun σ hσ ↦ by
  have hocc := occupationCount_fiberInvFun hle I hI
    (mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp hw).1) π
  exact (avoidsList_fiber_iff_of_perm_1122
    (fun j hj ↦ hocc.symm ▸ occ_le_one_of_not_mem_doubleSet hle hj)
    (fun i ↦ (fiberInvFun_mem_R_iff I hI w π i).symm) (fiberInvFun_orderIso I hI w π)
    (hΛ σ hσ)).mpr ((mem_avoidingTwoRegularWords.mp hw).2 σ hσ)

private noncomputable def avoidingFixedIFiberEquiv {n : ℕ} (Λ : Set (List ℕ))
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2]) {c : Fin n →₀ ℕ} (hdeg : c.degree = n)
    (hle : ∀ j : Fin n, c j ≤ 2) (I : Finset (Fin n)) (hI : I.card = 2 * (doubleSet c).card) :
    { x : Fin n → Fin n // occupationCount x = c ∧ (∀ σ ∈ Λ, AvoidsList x σ) ∧
        doublePre c x = I } ≃
      { w // w ∈ avoidingTwoRegularWords (doubleSet c).card Λ } × (↥(Iᶜ) ≃ ↥(singleSet c)) where
  toFun x := (fiberToWord Λ hΛ hle I hI x.1 x.2.1 x.2.2.1 x.2.2.2,
    fiberToPerm hdeg hle I hI x.1 x.2.1 x.2.2.2)
  invFun p := ⟨fiberInvFun I hI p.1.1 p.2,
    occupationCount_fiberInvFun hle I hI
      (mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp p.1.2).1) p.2,
    avoidsList_fiberInvFun Λ hΛ hle I hI p.1.2 p.2,
    by ext i; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
       exact fiberInvFun_mem_R_iff I hI p.1.1 p.2 i⟩
  left_inv x := by
    ext1; funext i; dsimp only [fiberToWord, fiberToPerm]
    by_cases hi : i ∈ I
    · rw [fiberInvFun_of_mem I hI _ _ hi, congrArg Subtype.val ((doubleIso c).apply_symm_apply _)]
      dsimp only; rw [congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)]
    · rw [fiberInvFun_of_not_mem I hI _ _ hi, Equiv.ofBijective_apply]
  right_inv p := by
    obtain ⟨w, π⟩ := p; refine Prod.ext ?_ ?_
    · ext1; funext t; dsimp only [fiberToWord]
      exact (doubleIso c).injective (Subtype.ext (by
        rw [congrArg Subtype.val ((doubleIso c).apply_symm_apply _)]
        exact fiberInvFun_orderIso I hI w.1 π t))
    · ext u; dsimp only [fiberToPerm]; rw [Equiv.ofBijective_apply]
      dsimp only; rw [fiberInvFun_of_not_mem I hI w.1 π (Finset.mem_compl.mp u.2)]

private theorem card_avoiding_fiber_eq {n : ℕ} (Λ : Set (List ℕ))
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2]) {c : Fin n →₀ ℕ} (hdeg : c.degree = n)
    (hle : ∀ j : Fin n, c j ≤ 2)
    [DecidablePred fun x : Fin n → Fin n ↦ occupationCount x = c ∧ ∀ σ ∈ Λ, AvoidsList x σ] :
    (Finset.univ.filter fun x : Fin n → Fin n ↦
        occupationCount x = c ∧ ∀ σ ∈ Λ, AvoidsList x σ).card =
      multiPermAvoidingCount (doubleSet c).card Λ * (n - 2 * (doubleSet c).card).factorial *
        n.choose (2 * (doubleSet c).card) := by
  let S := Finset.univ.filter fun x : Fin n → Fin n ↦
    occupationCount x = c ∧ ∀ σ ∈ Λ, AvoidsList x σ
  have hmaps : ∀ x ∈ S,
      doublePre c x ∈ Finset.powersetCard (2 * (doubleSet c).card) Finset.univ := fun x hx ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_double_preimage_eq (Finset.mem_filter.mp hx).2.1⟩
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ I ∈ Finset.powersetCard (2 * (doubleSet c).card) (Finset.univ : Finset (Fin n)),
      (S.filter fun x ↦ doublePre c x = I).card =
        multiPermAvoidingCount (doubleSet c).card Λ * (n - 2 * (doubleSet c).card).factorial := by
    intro I hI_mem
    have hI : I.card = 2 * (doubleSet c).card := (Finset.mem_powersetCard.mp hI_mem).2
    let e0 : ↥(S.filter fun x ↦ doublePre c x = I) ≃
        { x : Fin n → Fin n // occupationCount x = c ∧ (∀ σ ∈ Λ, AvoidsList x σ) ∧
          doublePre c x = I } := Equiv.subtypeEquivRight fun x ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    have e1 : ↥(Iᶜ) ≃ Fin (n - 2 * (doubleSet c).card) := Fintype.equivFinOfCardEq
      (by simp only [Fintype.card_coe, card_compl_of_card_eq I hI])
    have e2 : ↥(singleSet c) ≃ Fin (n - 2 * (doubleSet c).card) := Fintype.equivFinOfCardEq
      (by simp only [Fintype.card_coe, card_singletons_of_occupationCount_le_two hdeg hle])
    rw [← Fintype.card_coe,
      Fintype.card_congr (e0.trans (avoidingFixedIFiberEquiv Λ hΛ hdeg hle I hI)),
      Fintype.card_prod, Fintype.card_coe, ← multiPermAvoidingCount_def,
      Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Theorem `\ref{thm: repeatedAvoidance}`: for any set `Λ` of permutations of `[1, 1, 2, 2]`,
$p_n(111, \Lambda) = \sum_{k=0}^{\lfloor n/2 \rfloor} M_k(\Lambda) (n - 2k)! \binom{n}{2k}
a_{n, k}$. -/
theorem avoidingCount_111_repeated_eq_sum (n : ℕ) (Λ : Set (List ℕ))
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2]) :
    avoidingCount n (insert pat111 Λ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        multiPermAvoidingCount k Λ * (n - 2 * k).factorial * n.choose (2 * k) *
          dyckDoubleCount n k := by
  classical
  let A := avoidingParkingFunctions n (insert pat111 Λ)
  let W₂ := (weaklyIncreasingParkingFunctions n).filter (HasLimitedPreferences 2)
  have hmaps : ∀ x ∈ A, x ∘ Tuple.sort x ∈ W₂ := fun x hx ↦ by
    rw [mem_avoidingParkingFunctions] at hx
    have h111 := (hasLimitedPreferences_iff_avoidsList_replicate 2 x).mpr
      (hx.2 pat111 (Set.mem_insert _ _))
    rw [Finset.mem_filter, mem_weaklyIncreasingParkingFunctions]
    refine ⟨⟨(isParkingFunction_comp_equiv x (Tuple.sort x)).mpr hx.1, Tuple.monotone_sort x⟩, ?_⟩
    rw [hasLimitedPreferences_def] at h111 ⊢; rwa [occupationCount_comp_equiv]
  have hA_card : avoidingCount n (insert pat111 Λ) =
      ∑ w ∈ W₂, (Finset.univ.filter fun x : Fin n → Fin n ↦
        occupationCount x = occupationCount w ∧ ∀ σ ∈ Λ, AvoidsList x σ).card := by
    rw [avoidingCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun w hw ↦ congrArg Finset.card (Finset.ext fun x ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_filter, mem_avoidingParkingFunctions,
      and_iff_right (Finset.mem_univ _)]
    rw [Finset.mem_filter, mem_weaklyIncreasingParkingFunctions] at hw
    refine ⟨fun ⟨⟨_, hx_av⟩, hxs⟩ ↦ ⟨hxs ▸ (occupationCount_comp_equiv x (Tuple.sort x)).symm,
        fun σ hσ ↦ hx_av σ (Set.mem_insert_of_mem _ hσ)⟩, fun ⟨hocc, hx_av⟩ ↦ ?_⟩
    have hx_lim : HasLimitedPreferences 2 x := by
      rw [hasLimitedPreferences_def, hocc]; exact (hasLimitedPreferences_def 2 w).mp hw.2
    refine ⟨⟨(isParkingFunction_iff_isParkingCount x).mpr
        (hocc ▸ (isParkingFunction_iff_isParkingCount w).mp hw.1.1), fun σ hσ ↦ ?_⟩,
      eq_of_monotone_of_occupationCount_eq (Tuple.monotone_sort x) hw.1.2
        (by rw [occupationCount_comp_equiv, hocc])⟩
    rcases hσ with rfl | hσ
    · exact (hasLimitedPreferences_iff_avoidsList_replicate 2 x).mp hx_lim
    · exact hx_av σ hσ
  let repCount : (Fin n → Fin n) → ℕ := fun w ↦ (doubleSet (occupationCount w)).card
  have hW_maps : ∀ w ∈ W₂, repCount w ∈ Finset.range (n / 2 + 1) := fun w _ ↦ by
    have hsum := sum_occupationCount w
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := occupationCount w)
      (Finset.subset_univ (doubleSet (occupationCount w))) fun _ _ _ ↦ Nat.zero_le _
    have hconst : ∑ j ∈ doubleSet (occupationCount w), occupationCount w j = 2 * repCount w := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    exact Finset.mem_range.mpr (by omega)
  rw [hA_card, ← Finset.sum_fiberwise_of_maps_to hW_maps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ w ∈ W₂.filter (fun w ↦ repCount w = k),
      (Finset.univ.filter fun x : Fin n → Fin n ↦
        occupationCount x = occupationCount w ∧ ∀ σ ∈ Λ, AvoidsList x σ).card =
      multiPermAvoidingCount k Λ * (n - 2 * k).factorial * n.choose (2 * k) := fun w hw ↦ by
    rw [Finset.mem_filter, Finset.mem_filter] at hw
    rw [card_avoiding_fiber_eq Λ hΛ (degree_occupationCount w)
      ((hasLimitedPreferences_def 2 w).mp hw.1.2)]
    change multiPermAvoidingCount (repCount w) Λ * (n - 2 * repCount w).factorial *
      n.choose (2 * repCount w) = _; rw [hw.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1; rw [dyckDoubleCount_def]
  refine Finset.card_bij
    (fun w hw ↦ weaklyIncreasingParkingEquivDyckWord n
      ⟨w, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1⟩)
    (fun w hw ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hw; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hasLimitedPreferences_iff_forall_mem_uRuns_le 2 n _).mp hw.1.2,
        by rw [count_uRuns_weaklyIncreasingParkingEquivDyckWord n _ (by omega)]; exact hw.2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((weaklyIncreasingParkingEquivDyckWord n).injective h))
    (fun p hp ↦ by
      rw [Finset.mem_filter] at hp; let w := (weaklyIncreasingParkingEquivDyckWord n).symm p
      have hw_eq : (weaklyIncreasingParkingEquivDyckWord n w).1 = p.1 :=
        congrArg Subtype.val ((weaklyIncreasingParkingEquivDyckWord n).apply_symm_apply p)
      refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨w.2,
        (hasLimitedPreferences_iff_forall_mem_uRuns_le 2 n w).mpr (hw_eq ▸ hp.2.1)⟩, ?_⟩,
        (weaklyIncreasingParkingEquivDyckWord n).apply_symm_apply p⟩
      dsimp only [repCount, doubleSet]
      rw [← count_uRuns_weaklyIncreasingParkingEquivDyckWord n w (by omega), hw_eq, hp.2.2])

end RepeatedAvoidanceTheorem

end Papers.arxiv_2610_02489
