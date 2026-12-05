module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2607_20750.Defs

/-!
# Rotational Pattern Avoidance for Length-Four Patterns and Wilf-Equivalence Classes

Formalization of Section 6 of Eğecioğlu–Gaiser–Yin
(`arXiv:2607.20750v1`) under standard Lean axioms on `Equiv.Perm (Fin n)` and `PatternPerm`:
- All 24 length-4 patterns (`pat1234`..`pat4321`), `patternsOfSizeFour` (card `24`), exhaustive
  classification `eq_of_size_eq_four`, and dihedral symmetries for self-rotational chains.
- Order-type characterization `containsPattern_iff_of_size_four` and verified prefix-pruning
  `List ℕ` counters proved equal to `posRotCommonFinset` and `posRotChainFinset` cardinalities.
- Complete enumeration of `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4, 5, 6, 7`), disproof and
  repair of the printed `535` entry (`|S_6^{(3)}(2413)| = |S_6^{(3)}(3142)| = 353`), `8`
  Wilf-equivalence classes on `S_4`, and Open Question 6.1 (`OpenQuestionLengthFourCommonWilf`).
- Complete enumeration of `|S_n^{(4)}(q : q^{(2)} : q^{(3)} : q^{(4)})|` (`n = 4, 5, 6, 7`) and
  `6` Wilf-equivalence classes for rotational 4-chains on `S_4`.

## Main declarations

- `pat1234`..`pat4321`, `patternsOfSizeFour`, `card_patternsOfSizeFour`, `eq_of_size_eq_four`,
  `card_posRotSelfChainFinset_complement`, `card_posRotSelfChainFinset_reverse_last`.
- `containsPattern_iff_of_size_four`, `card_posRotCommonFinset_six_three_pat2413`,
  `card_posRotCommonFinset_six_three_pat2413_ne_535`, `posRotCommon_two_wilfEquiv_iff_of_size_four`,
  `posRotCommon_three_wilfEquiv_iff_of_size_four`, `card_quotient_posRotCommonWilfSetoid_two`,
  `card_quotient_posRotCommonWilfSetoid_three`, `OpenQuestionLengthFourCommonWilf`.
- `posRotSelfChain_wilfEquiv_iff_of_size_four`, `card_quotient_posRotSelfChainWilfSetoid`.

## Source correspondence

Section 6 of
`Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`, lines 699–753):
Table 1, 8 Wilf classes, Question 6.1 (`OpenQuestionLengthFourCommonWilf`),
Table 2, and 6 rotational 4-chain Wilf classes (toward Question 6.2).

## Formalization Notes

- In `arXiv:2607.20750v1`, Section 6, Table 1 (`\label{Table1}`, line 715), `|S_6^{(3)}(q)|` at
  `q = 2413, 3142` is printed as `535`. By monotonicity, `|S_6^{(3)}(2413)| ≤ |S_6^{(2)}(2413)| =
  424 < 535`, and the exact value is `353` (`card_posRotCommonFinset_six_three_pat2413`,
  `card_posRotCommonFinset_six_three_pat3142`, `card_posRotCommonFinset_six_three_pat2413_ne_535`).
-/

@[expose] public section

namespace Papers.arxiv_2607_20750

/-! ### 1. All 24 length-4 patterns, classification, and self-chain symmetries -/

section LengthFourPatterns

/-- The permutation pattern `1234` of length `4`. -/
def pat1234 : PatternPerm := PatternPerm.ofList [1, 2, 3, 4] (by decide) (by decide) (by decide)
/-- The permutation pattern `1243` of length `4`. -/
def pat1243 : PatternPerm := PatternPerm.ofList [1, 2, 4, 3] (by decide) (by decide) (by decide)
/-- The permutation pattern `1324` of length `4`. -/
def pat1324 : PatternPerm := PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)
/-- The permutation pattern `1342` of length `4`. -/
def pat1342 : PatternPerm := PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)
/-- The permutation pattern `1423` of length `4`. -/
def pat1423 : PatternPerm := PatternPerm.ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)
/-- The permutation pattern `1432` of length `4`. -/
def pat1432 : PatternPerm := PatternPerm.ofList [1, 4, 3, 2] (by decide) (by decide) (by decide)
/-- The permutation pattern `2134` of length `4`. -/
def pat2134 : PatternPerm := PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)
/-- The permutation pattern `2143` of length `4`. -/
def pat2143 : PatternPerm := PatternPerm.ofList [2, 1, 4, 3] (by decide) (by decide) (by decide)
/-- The permutation pattern `2314` of length `4`. -/
def pat2314 : PatternPerm := PatternPerm.ofList [2, 3, 1, 4] (by decide) (by decide) (by decide)
/-- The permutation pattern `2341` of length `4`. -/
def pat2341 : PatternPerm := PatternPerm.ofList [2, 3, 4, 1] (by decide) (by decide) (by decide)
/-- The permutation pattern `2413` of length `4`. -/
def pat2413 : PatternPerm := PatternPerm.ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)
/-- The permutation pattern `2431` of length `4`. -/
def pat2431 : PatternPerm := PatternPerm.ofList [2, 4, 3, 1] (by decide) (by decide) (by decide)
/-- The permutation pattern `3124` of length `4`. -/
def pat3124 : PatternPerm := PatternPerm.ofList [3, 1, 2, 4] (by decide) (by decide) (by decide)
/-- The permutation pattern `3142` of length `4`. -/
def pat3142 : PatternPerm := PatternPerm.ofList [3, 1, 4, 2] (by decide) (by decide) (by decide)
/-- The permutation pattern `3214` of length `4`. -/
def pat3214 : PatternPerm := PatternPerm.ofList [3, 2, 1, 4] (by decide) (by decide) (by decide)
/-- The permutation pattern `3241` of length `4`. -/
def pat3241 : PatternPerm := PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide)
/-- The permutation pattern `3412` of length `4`. -/
def pat3412 : PatternPerm := PatternPerm.ofList [3, 4, 1, 2] (by decide) (by decide) (by decide)
/-- The permutation pattern `3421` of length `4`. -/
def pat3421 : PatternPerm := PatternPerm.ofList [3, 4, 2, 1] (by decide) (by decide) (by decide)
/-- The permutation pattern `4123` of length `4`. -/
def pat4123 : PatternPerm := PatternPerm.ofList [4, 1, 2, 3] (by decide) (by decide) (by decide)
/-- The permutation pattern `4132` of length `4`. -/
def pat4132 : PatternPerm := PatternPerm.ofList [4, 1, 3, 2] (by decide) (by decide) (by decide)
/-- The permutation pattern `4213` of length `4`. -/
def pat4213 : PatternPerm := PatternPerm.ofList [4, 2, 1, 3] (by decide) (by decide) (by decide)
/-- The permutation pattern `4231` of length `4`. -/
def pat4231 : PatternPerm := PatternPerm.ofList [4, 2, 3, 1] (by decide) (by decide) (by decide)
/-- The permutation pattern `4312` of length `4`. -/
def pat4312 : PatternPerm := PatternPerm.ofList [4, 3, 1, 2] (by decide) (by decide) (by decide)
/-- The permutation pattern `4321` of length `4`. -/
def pat4321 : PatternPerm := PatternPerm.ofList [4, 3, 2, 1] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_pat1234 : pat1234.size = 4 := rfl
@[simp, grind =] theorem size_pat1243 : pat1243.size = 4 := rfl
@[simp, grind =] theorem size_pat1324 : pat1324.size = 4 := rfl
@[simp, grind =] theorem size_pat1342 : pat1342.size = 4 := rfl
@[simp, grind =] theorem size_pat1423 : pat1423.size = 4 := rfl
@[simp, grind =] theorem size_pat1432 : pat1432.size = 4 := rfl
@[simp, grind =] theorem size_pat2134 : pat2134.size = 4 := rfl
@[simp, grind =] theorem size_pat2143 : pat2143.size = 4 := rfl
@[simp, grind =] theorem size_pat2314 : pat2314.size = 4 := rfl
@[simp, grind =] theorem size_pat2341 : pat2341.size = 4 := rfl
@[simp, grind =] theorem size_pat2413 : pat2413.size = 4 := rfl
@[simp, grind =] theorem size_pat2431 : pat2431.size = 4 := rfl
@[simp, grind =] theorem size_pat3124 : pat3124.size = 4 := rfl
@[simp, grind =] theorem size_pat3142 : pat3142.size = 4 := rfl
@[simp, grind =] theorem size_pat3214 : pat3214.size = 4 := rfl
@[simp, grind =] theorem size_pat3241 : pat3241.size = 4 := rfl
@[simp, grind =] theorem size_pat3412 : pat3412.size = 4 := rfl
@[simp, grind =] theorem size_pat3421 : pat3421.size = 4 := rfl
@[simp, grind =] theorem size_pat4123 : pat4123.size = 4 := rfl
@[simp, grind =] theorem size_pat4132 : pat4132.size = 4 := rfl
@[simp, grind =] theorem size_pat4213 : pat4213.size = 4 := rfl
@[simp, grind =] theorem size_pat4231 : pat4231.size = 4 := rfl
@[simp, grind =] theorem size_pat4312 : pat4312.size = 4 := rfl
@[simp, grind =] theorem size_pat4321 : pat4321.size = 4 := rfl

theorem pat3412_eq_perm3412 : pat3412 = PatternPerm.perm3412 := by decide
theorem pat3421_eq_perm3421 : pat3421 = PatternPerm.perm3421 := by decide

/-- Explicit finset of all 24 permutation patterns of length `4`. -/
def patternsOfSizeFour : Finset PatternPerm :=
  { pat1234, pat1243, pat1324, pat1342, pat1423, pat1432, pat2134, pat2143,
    pat2314, pat2341, pat2413, pat2431, pat3124, pat3142, pat3214, pat3241,
    pat3412, pat3421, pat4123, pat4132, pat4213, pat4231, pat4312, pat4321 }

theorem patternsOfSizeFour_def :
    patternsOfSizeFour =
      { pat1234, pat1243, pat1324, pat1342, pat1423, pat1432, pat2134, pat2143,
        pat2314, pat2341, pat2413, pat2431, pat3124, pat3142, pat3214, pat3241,
        pat3412, pat3421, pat4123, pat4132, pat4213, pat4231, pat4312, pat4321 } := rfl

/-- The finset `patternsOfSizeFour` has cardinality `24`. -/
@[simp, grind =] theorem card_patternsOfSizeFour : patternsOfSizeFour.card = 24 := by decide

/-- `patternsOfSizeFour` coincides with `PatternPerm.permsOfSize 4`. -/
theorem patternsOfSizeFour_eq_permsOfSize : patternsOfSizeFour = PatternPerm.permsOfSize 4 := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [PatternPerm.card_permsOfSize, card_patternsOfSizeFour]; decide)
  rw [patternsOfSizeFour_def] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact PatternPerm.mem_permsOfSize.mpr rfl

@[simp, grind =] theorem mem_patternsOfSizeFour {q : PatternPerm} :
    q ∈ patternsOfSizeFour ↔ q.size = 4 := by
  rw [patternsOfSizeFour_eq_permsOfSize, PatternPerm.mem_permsOfSize]

/-- Exhaustive classification of all 24 permutation patterns of length `4`. -/
theorem eq_of_size_eq_four {q : PatternPerm} (hq : q.size = 4) :
    q = pat1234 ∨ q = pat1243 ∨ q = pat1324 ∨ q = pat1342 ∨ q = pat1423 ∨ q = pat1432 ∨
    q = pat2134 ∨ q = pat2143 ∨ q = pat2314 ∨ q = pat2341 ∨ q = pat2413 ∨ q = pat2431 ∨
    q = pat3124 ∨ q = pat3142 ∨ q = pat3214 ∨ q = pat3241 ∨ q = pat3412 ∨ q = pat3421 ∨
    q = pat4123 ∨ q = pat4132 ∨ q = pat4213 ∨ q = pat4231 ∨ q = pat4312 ∨ q = pat4321 := by
  have hmem : q ∈ patternsOfSizeFour := mem_patternsOfSizeFour.mpr hq
  rw [patternsOfSizeFour_def] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- When `q` has length `4`, `posRotSelfChainFinset n q` coincides with
`posRotChainFinset n 4 ![q, patternPosRot q 2, patternPosRot q 3, patternPosRot q 4]`. -/
theorem posRotSelfChainFinset_of_size_four (n : ℕ) {q : PatternPerm} (hq : q.size = 4) :
    posRotSelfChainFinset n q =
      posRotChainFinset n 4 ![q, patternPosRot q 2, patternPosRot q 3, patternPosRot q 4] := by
  ext p; rw [mem_posRotSelfChainFinset, mem_posRotChainFinset]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · fin_cases i
    exacts [by simpa using h ⟨0, by omega⟩, by simpa using h ⟨1, by omega⟩,
      by simpa using h ⟨2, by omega⟩, by simpa using h ⟨3, by omega⟩]
  · have hi : i.val < 4 := hq ▸ i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h0 | h0 | h0 | h0
    exacts [by simpa [h0] using h 0, by simpa [h0] using h 1,
      by simpa [h0] using h 2, by simpa [h0] using h 3]
private lemma patternPosRot_reverse_last_eq (q : PatternPerm) (i : Fin q.size) :
    patternPosRot (patternPosRot q q.size).reverse (i.val + 1) =
      (patternPosRot q (i.rev.val + 1)).reverse := by
  have hlhs : patternPosRot (patternPosRot q q.size).reverse (i.val + 1) =
      PatternPerm.ofPerm q.size_pos
        (posRot (permReverse (posRot q.perm q.size)) (i.val + 1)) := by
    rw [patternPosRot_def q q.size, ← ofPerm_permReverse, patternPosRot_def]; rfl
  have hrot : posRot (permReverse (posRot q.perm q.size)) (i.val + 1) =
      permReverse (posRot q.perm (i.rev.val + 1)) := by
    rw [← permReverse_negRot, negRot_posRot_eq q.perm (by omega) (by omega), Fin.val_rev]
  rw [hlhs, hrot, ofPerm_permReverse, ← patternPosRot_def]

/-- Complement symmetry for self-rotational chains of any pattern `q`. -/
@[simp, grind =] theorem card_posRotSelfChainFinset_complement (n : ℕ) (q : PatternPerm) :
    (posRotSelfChainFinset n q.complement).card = (posRotSelfChainFinset n q).card := by
  rw [posRotSelfChainFinset_def, posRotSelfChainFinset_def]
  change (posRotChainFinset n q.size (fun i ↦ patternPosRot q.complement (i.val + 1))).card = _
  rw [show (fun i : Fin q.size ↦ patternPosRot q.complement (i.val + 1)) =
      fun i ↦ (patternPosRot q (i.val + 1)).complement from
    funext fun i ↦ (patternComplement_patternPosRot q (i.val + 1)).symm]
  exact card_posRotChainFinset_complement n q.size (fun i ↦ patternPosRot q (i.val + 1))

/-- Reverse-of-last-rotation symmetry for self-rotational chains of any pattern `q`. -/
@[simp, grind =] theorem card_posRotSelfChainFinset_reverse_last (n : ℕ) (q : PatternPerm) :
    (posRotSelfChainFinset n (patternPosRot q q.size).reverse).card =
      (posRotSelfChainFinset n q).card := by
  rw [posRotSelfChainFinset_def, posRotSelfChainFinset_def]
  change (posRotChainFinset n q.size
    (fun i ↦ patternPosRot (patternPosRot q q.size).reverse (i.val + 1))).card = _
  rw [show (fun i : Fin q.size ↦ patternPosRot (patternPosRot q q.size).reverse (i.val + 1)) =
      fun i ↦ (patternPosRot q (i.rev.val + 1)).reverse from
    funext fun i ↦ patternPosRot_reverse_last_eq q i]
  exact card_posRotChainFinset_reverse n q.size (fun i ↦ patternPosRot q (i.val + 1))

/-- Reverse-complement-of-last-rotation symmetry for self-rotational chains of any pattern `q`. -/
@[simp, grind =] theorem card_posRotSelfChainFinset_revComplement_last (n : ℕ) (q : PatternPerm) :
    (posRotSelfChainFinset n (patternPosRot q q.size).revComplement).card =
      (posRotSelfChainFinset n q).card := by
  rw [PatternPerm.revComplement_def, card_posRotSelfChainFinset_complement,
    card_posRotSelfChainFinset_reverse_last]

end LengthFourPatterns

/-! ### 2. Order-type characterization and verified backtracking counter -/

section VerifiedBacktracker

/-- Order-type characterization of pattern containment for any pattern `q` of length `4`:
`p : Equiv.Perm (Fin n)` contains `q` if and only if there exist positions `a < b < c < d` in
`Fin n` whose values `v = ![p a, p b, p c, p d]` satisfy the three strict comparisons determined
by `q.perm.symm`. -/
theorem containsPattern_iff_of_size_four {n : ℕ} (p : Equiv.Perm (Fin n)) {q : PatternPerm}
    (hq : q.size = 4) :
    p.ContainsPattern q ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        let v : Fin 4 → Fin n := ![p a, p b, p c, p d]
        v ((q.perm.symm ((0 : Fin 4).cast hq.symm)).cast hq) <
          v ((q.perm.symm ((1 : Fin 4).cast hq.symm)).cast hq) ∧
        v ((q.perm.symm ((1 : Fin 4).cast hq.symm)).cast hq) <
          v ((q.perm.symm ((2 : Fin 4).cast hq.symm)).cast hq) ∧
        v ((q.perm.symm ((2 : Fin 4).cast hq.symm)).cast hq) <
          v ((q.perm.symm ((3 : Fin 4).cast hq.symm)).cast hq) := by
  cases q with | mk sz hpos σ =>
    dsimp only at hq; subst hq; rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, hiso⟩
      have hv : ∀ t : Fin 4, (![p (e 0), p (e 1), p (e 2), p (e 3)] : Fin 4 → Fin n) t = p (e t) :=
        fun t ↦ by fin_cases t <;> rfl
      have hcmp := (isOrderIsomorphic_def _ _).mp hiso
      refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide : (0 : Fin 4) < 1),
        e.strictMono (by decide : (1 : Fin 4) < 2), e.strictMono (by decide : (2 : Fin 4) < 3), ?_⟩
      dsimp only; rw [hv, hv, hv, hv]
      exact ⟨(hcmp (σ.symm 0) (σ.symm 1)).mpr (by simp),
        (hcmp (σ.symm 1) (σ.symm 2)).mpr (by simp), (hcmp (σ.symm 2) (σ.symm 3)).mpr (by simp)⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, h01, h12, h23⟩
      let e : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono ![a, b, c, d]
        (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption)
      have hve : ∀ t : Fin 4, p (e t) = (![p a, p b, p c, p d] : Fin 4 → Fin n) t :=
        fun t ↦ by fin_cases t <;> rfl
      have hg_mono : StrictMono (fun r : Fin 4 ↦ p (e (σ.symm r))) :=
        Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> (dsimp only; rwa [hve, hve])
      exact ⟨e, (isOrderIsomorphic_def _ _).mpr fun i j ↦ by
        simpa only [Equiv.symm_apply_apply] using hg_mono.lt_iff_lt (a := σ i) (b := σ j)⟩
private def pos4 {α : Type*} (x₀ x₁ x₂ x₃ : α) (t : Fin 4) : α :=
  match t.val with | 0 => x₀ | 1 => x₁ | 2 => x₂ | _ => x₃
private def QuadSpec (q : PatternPerm) (f : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ {n : ℕ} (p : Equiv.Perm (Fin n)), p.ContainsPattern q ↔
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ f (p a).val (p b).val (p c).val (p d).val = true
private lemma quadSpec_of_indices {q : PatternPerm} (hq : q.size = 4) (i₀ i₁ i₂ i₃ : Fin 4)
    (h0 : (q.perm (i₀.cast hq.symm)).val = 0) (h1 : (q.perm (i₁.cast hq.symm)).val = 1)
    (h2 : (q.perm (i₂.cast hq.symm)).val = 2) (h3 : (q.perm (i₃.cast hq.symm)).val = 3) :
    QuadSpec q (fun x₀ x₁ x₂ x₃ ↦ let v := pos4 x₀ x₁ x₂ x₃
      Nat.blt (v i₀) (v i₁) && Nat.blt (v i₁) (v i₂) && Nat.blt (v i₂) (v i₃)) := by
  intro n p; rw [containsPattern_iff_of_size_four p hq]
  cases q with | mk sz hpos σ =>
    dsimp only at hq h0 h1 h2 h3; subst hq
    have hs0 : σ.symm 0 = i₀ := (Equiv.symm_apply_eq σ).mpr (Fin.ext h0.symm)
    have hs1 : σ.symm 1 = i₁ := (Equiv.symm_apply_eq σ).mpr (Fin.ext h1.symm)
    have hs2 : σ.symm 2 = i₂ := (Equiv.symm_apply_eq σ).mpr (Fin.ext h2.symm)
    have hs3 : σ.symm 3 = i₃ := (Equiv.symm_apply_eq σ).mpr (Fin.ext h3.symm)
    refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦ exists_congr fun d ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hv : ∀ t : Fin 4, ((![p a, p b, p c, p d] : Fin 4 → Fin n) t).val =
        pos4 (p a).val (p b).val (p c).val (p d).val t := fun t ↦ by fin_cases t <;> rfl
    change (![p a, p b, p c, p d] (σ.symm 0)) < (![p a, p b, p c, p d] (σ.symm 1)) ∧
      (![p a, p b, p c, p d] (σ.symm 1)) < (![p a, p b, p c, p d] (σ.symm 2)) ∧
      (![p a, p b, p c, p d] (σ.symm 2)) < (![p a, p b, p c, p d] (σ.symm 3)) ↔ _
    rw [hs0, hs1, hs2, hs3]; simp only [Fin.lt_def, hv, Bool.and_eq_true, Nat.blt_eq, and_assoc]

private def has1 (f : ℕ → ℕ → ℕ → ℕ → Bool) (y₁ y₂ y₃ : ℕ) : List ℕ → Bool
  | [] => false | y₀ :: zs => f y₀ y₁ y₂ y₃ || has1 f y₁ y₂ y₃ zs
private def has2 (f : ℕ → ℕ → ℕ → ℕ → Bool) (y₂ y₃ : ℕ) : List ℕ → Bool
  | [] => false | y₁ :: zs => has1 f y₁ y₂ y₃ zs || has2 f y₂ y₃ zs
private def has3 (f : ℕ → ℕ → ℕ → ℕ → Bool) (y₃ : ℕ) : List ℕ → Bool
  | [] => false | y₂ :: zs => has2 f y₂ y₃ zs || has3 f y₃ zs
private def has4 (f : ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => false | y₃ :: zs => has3 f y₃ zs || has4 f zs

private lemma has1_sublist {f : ℕ → ℕ → ℕ → ℕ → Bool} {y₁ y₂ y₃ : ℕ} {l₁ l₂ : List ℕ}
    (h : l₁.Sublist l₂) : has1 f y₁ y₂ y₃ l₁ = true → has1 f y₁ y₂ y₃ l₂ = true := by
  induction h with
  | slnil => intro h; cases h | cons _ _ ih => simp only [has1, Bool.or_eq_true]; exact Or.inr ∘ ih
  | cons_cons _ _ ih => simp only [has1, Bool.or_eq_true]; exact Or.imp id ih
private lemma has2_sublist {f : ℕ → ℕ → ℕ → ℕ → Bool} {y₂ y₃ : ℕ} {l₁ l₂ : List ℕ}
    (h : l₁.Sublist l₂) : has2 f y₂ y₃ l₁ = true → has2 f y₂ y₃ l₂ = true := by
  induction h with
  | slnil => intro h; cases h | cons _ _ ih => simp only [has2, Bool.or_eq_true]; exact Or.inr ∘ ih
  | cons_cons _ hs ih => simp only [has2, Bool.or_eq_true]; exact Or.imp (has1_sublist hs) ih
private lemma has3_sublist {f : ℕ → ℕ → ℕ → ℕ → Bool} {y₃ : ℕ} {l₁ l₂ : List ℕ}
    (h : l₁.Sublist l₂) : has3 f y₃ l₁ = true → has3 f y₃ l₂ = true := by
  induction h with
  | slnil => intro h; cases h | cons _ _ ih => simp only [has3, Bool.or_eq_true]; exact Or.inr ∘ ih
  | cons_cons _ hs ih => simp only [has3, Bool.or_eq_true]; exact Or.imp (has2_sublist hs) ih
private lemma has4_sublist {f : ℕ → ℕ → ℕ → ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₁.Sublist l₂) : has4 f l₁ = true → has4 f l₂ = true := by
  induction h with
  | slnil => intro h; cases h | cons _ _ ih => simp only [has4, Bool.or_eq_true]; exact Or.inr ∘ ih
  | cons_cons _ hs ih => simp only [has4, Bool.or_eq_true]; exact Or.imp (has3_sublist hs) ih

private def atL (l : List ℕ) (i : ℕ) : ℕ := (l[i]?).getD 0
private lemma atL_append_left {r : List ℕ} {z i : ℕ} (hi : i < r.length) :
    atL (r ++ [z]) i = atL r i := by simp [atL, List.getElem?_append_left hi]
private lemma atL_append_last (r : List ℕ) (z : ℕ) : atL (r ++ [z]) r.length = z := by simp [atL]

private lemma step_atL_iff {Q : List ℕ → ℕ → ℕ → Prop} (zs : List ℕ) (z : ℕ)
    (hcong : ∀ {l₁ l₂ : List ℕ} {m v : ℕ},
      (∀ i < m, atL l₁ i = atL l₂ i) → (Q l₁ m v ↔ Q l₂ m v)) :
    (Q zs.reverse zs.reverse.length z ∨
      ∃ d, d < zs.reverse.length ∧ Q zs.reverse d (atL zs.reverse d)) ↔
      ∃ d, d < (z :: zs).reverse.length ∧ Q (z :: zs).reverse d (atL (z :: zs).reverse d) := by
  simp only [List.reverse_cons]; refine ⟨?_, ?_⟩
  · rintro (hz | ⟨d, hd, hqd⟩)
    · refine ⟨zs.reverse.length, by simp, ?_⟩
      rw [atL_append_last]; exact (hcong fun i hi ↦ (atL_append_left hi).symm).mp hz
    · refine ⟨d, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [atL_append_left hd]; exact (hcong fun i hi ↦ (atL_append_left (hi.trans hd)).symm).mp hqd
  · rintro ⟨d, hd, hqd⟩
    have hdlt : d < zs.reverse.length + 1 := by
      simpa only [List.length_append, List.length_singleton] using hd
    by_cases hlt : d < zs.reverse.length
    · rw [atL_append_left hlt] at hqd
      exact Or.inr ⟨d, hlt, (hcong fun i hi ↦ atL_append_left (hi.trans hlt)).mp hqd⟩
    · have heq : d = zs.reverse.length := by omega
      subst heq; rw [atL_append_last] at hqd
      exact Or.inl ((hcong fun i hi ↦ atL_append_left hi).mp hqd)

private lemma has1_iff_exists_nat (f : ℕ → ℕ → ℕ → ℕ → Bool) (y₁ y₂ y₃ : ℕ) :
    ∀ zs : List ℕ, has1 f y₁ y₂ y₃ zs = true ↔
      ∃ a, a < zs.reverse.length ∧ f (atL zs.reverse a) y₁ y₂ y₃ = true
  | [] => by simp [has1]
  | z :: zs => by
      rw [has1, Bool.or_eq_true, has1_iff_exists_nat f y₁ y₂ y₃ zs]
      exact step_atL_iff (Q := fun _ _ v ↦ f v y₁ y₂ y₃ = true) zs z fun _ ↦ Iff.rfl
private lemma has2_iff_exists_nat (f : ℕ → ℕ → ℕ → ℕ → Bool) (y₂ y₃ : ℕ) :
    ∀ zs : List ℕ, has2 f y₂ y₃ zs = true ↔
      ∃ b, b < zs.reverse.length ∧ ∃ a, a < b ∧
        f (atL zs.reverse a) (atL zs.reverse b) y₂ y₃ = true
  | [] => by simp [has2]
  | z :: zs => by
      rw [has2, Bool.or_eq_true, has1_iff_exists_nat, has2_iff_exists_nat f y₂ y₃ zs]
      exact step_atL_iff (Q := fun l b v ↦ ∃ a, a < b ∧ f (atL l a) v y₂ y₃ = true) zs z
        fun h ↦ exists_congr fun a ↦ and_congr_right fun ha ↦ by rw [h a ha]
private lemma has3_iff_exists_nat (f : ℕ → ℕ → ℕ → ℕ → Bool) (y₃ : ℕ) :
    ∀ zs : List ℕ, has3 f y₃ zs = true ↔
      ∃ c, c < zs.reverse.length ∧ ∃ b, b < c ∧ ∃ a, a < b ∧
        f (atL zs.reverse a) (atL zs.reverse b) (atL zs.reverse c) y₃ = true
  | [] => by simp [has3]
  | z :: zs => by
      rw [has3, Bool.or_eq_true, has2_iff_exists_nat, has3_iff_exists_nat f y₃ zs]
      exact step_atL_iff
        (Q := fun l c v ↦ ∃ b, b < c ∧ ∃ a, a < b ∧ f (atL l a) (atL l b) v y₃ = true) zs z
        fun h ↦ exists_congr fun b ↦ and_congr_right fun hb ↦ exists_congr fun a ↦
          and_congr_right fun ha ↦ by rw [h a (ha.trans hb), h b hb]
private lemma has4_iff_exists_nat (f : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ zs : List ℕ, has4 f zs = true ↔
      ∃ d, d < zs.reverse.length ∧ ∃ c, c < d ∧ ∃ b, b < c ∧ ∃ a, a < b ∧
        f (atL zs.reverse a) (atL zs.reverse b) (atL zs.reverse c) (atL zs.reverse d) = true
  | [] => by simp [has4]
  | z :: zs => by
      rw [has4, Bool.or_eq_true, has3_iff_exists_nat, has4_iff_exists_nat f zs]
      exact step_atL_iff (Q := fun l d v ↦ ∃ c, c < d ∧ ∃ b, b < c ∧ ∃ a, a < b ∧
        f (atL l a) (atL l b) (atL l c) v = true) zs z
        fun h ↦ exists_congr fun c ↦ and_congr_right fun hc ↦ exists_congr fun b ↦
          and_congr_right fun hb ↦ exists_congr fun a ↦ and_congr_right fun ha ↦ by
            rw [h a (ha.trans (hb.trans hc)), h b (hb.trans hc), h c hc]
private lemma has4_reverse_iff (f : ℕ → ℕ → ℕ → ℕ → Bool) (l : List ℕ) :
    has4 f l.reverse = true ↔
      ∃ d, d < l.length ∧ ∃ c, c < d ∧ ∃ b, b < c ∧ ∃ a, a < b ∧
        f (atL l a) (atL l b) (atL l c) (atL l d) = true := by
  simpa only [List.reverse_reverse] using has4_iff_exists_nat f l.reverse

private def rotLeft1 : List ℕ → List ℕ | [] => [] | x :: xs => xs ++ [x]
private def fwdList {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun i ↦ (p i).val
private def toRevList {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ := (fwdList p).reverse
private lemma length_fwdList {n : ℕ} (p : Equiv.Perm (Fin n)) : (fwdList p).length = n := by
  simp [fwdList]
private lemma atL_fwdList {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    atL (fwdList p) i = (p ⟨i, hi⟩).val := by simp [atL, fwdList, hi]

private lemma rotLeft1_fwdList {n : ℕ} (p : Equiv.Perm (Fin n)) :
    rotLeft1 (fwdList p) = fwdList (posRot p 2) := by
  rcases n with _ | _ | m
  · rfl
  · have h1 : List.finRange 1 = [0] := rfl; simp [fwdList, h1, rotLeft1, Fin.val_eq_zero]
  · have hhead : fwdList p = (p ⟨0, by omega⟩).val ::
        (List.finRange (m + 1)).map (fun j : Fin (m + 1) ↦ (p j.succ).val) := by
      simp [fwdList, List.finRange_succ]
    have hrot_eq : rotLeft1 (fwdList p) =
        (List.finRange (m + 1)).map (fun j : Fin (m + 1) ↦ (p j.succ).val) ++
          [(p ⟨0, by omega⟩).val] := by rw [hhead]; rfl
    have hlen_rot : (rotLeft1 (fwdList p)).length = m + 2 := by rw [hrot_eq]; simp
    refine List.ext_getElem (hlen_rot.trans (length_fwdList _).symm) fun i hi1 hi2 ↦ ?_
    have hi : i < m + 2 := (length_fwdList (posRot p 2)) ▸ hi2
    simp only [hrot_eq]; conv_rhs => simp only [fwdList, List.getElem_map, List.getElem_finRange]
    rcases eq_or_lt_of_le (show i ≤ m + 1 by omega) with rfl | hlt
    · rw [List.getElem_append_right (by simp), posRot_apply_of_ge p (by omega) (by dsimp; omega)]
      simp
    · rw [List.getElem_append_left (by simp [hlt]), posRot_apply_of_lt p (by dsimp; omega)]
      simp
private lemma rotLeft1_iterate_fwdList {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∀ s : ℕ, (rotLeft1^[s]) (fwdList p) = fwdList (posRot p (s + 1))
  | 0 => by simp
  | s + 1 => by
      rw [Function.iterate_succ_apply', rotLeft1_iterate_fwdList p s, rotLeft1_fwdList,
        posRot_add_shift p (by omega) (by omega)]; congr 2

private lemma has4_rotLeft1_iterate_eq_false_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (s : ℕ)
    {q : PatternPerm} {f : ℕ → ℕ → ℕ → ℕ → Bool} (hf : QuadSpec q f) :
    has4 f (((rotLeft1^[s]) (toRevList p).reverse).reverse) = false ↔
      (posRot p (s + 1)).AvoidsPattern q := by
  rw [toRevList, List.reverse_reverse, rotLeft1_iterate_fwdList, Bool.eq_false_iff, ne_eq,
    has4_reverse_iff, Equiv.Perm.avoidsPattern_iff, hf (posRot p (s + 1))]
  set p' := posRot p (s + 1); refine not_congr ⟨?_, ?_⟩
  · rintro ⟨d, hd, c, hcd, b, hbc, a, hab, hfv⟩
    have hdn : d < n := by simpa [length_fwdList] using hd
    have hcn : c < n := hcd.trans hdn; have hbn : b < n := hbc.trans hcn
    have han : a < n := hab.trans hbn
    refine ⟨⟨a, han⟩, ⟨b, hbn⟩, ⟨c, hcn⟩, ⟨d, hdn⟩, hab, hbc, hcd, ?_⟩
    rwa [atL_fwdList p' a han, atL_fwdList p' b hbn,
      atL_fwdList p' c hcn, atL_fwdList p' d hdn] at hfv
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hfv⟩
    refine ⟨d.val, by simp [length_fwdList], c.val, hcd, b.val, hbc, a.val, hab, ?_⟩
    rwa [atL_fwdList p' a.val a.isLt, atL_fwdList p' b.val b.isLt,
      atL_fwdList p' c.val c.isLt, atL_fwdList p' d.val d.isLt]
private lemma has4_toRevList_eq_false_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    {q : PatternPerm} {f : ℕ → ℕ → ℕ → ℕ → Bool} (hf : QuadSpec q f) :
    has4 f (toRevList p) = false ↔ (posRot p 1).AvoidsPattern q := by
  simpa only [Function.iterate_zero_apply, List.reverse_reverse] using
    has4_rotLeft1_iterate_eq_false_iff p 0 hf
private lemma toRevList_injective {n : ℕ} :
    Function.Injective (toRevList : Equiv.Perm (Fin n) → List ℕ) := fun p₁ p₂ h ↦ by
  have hfwd : fwdList p₁ = fwdList p₂ :=
    (List.reverse_reverse _).symm.trans ((congrArg List.reverse h).trans (List.reverse_reverse _))
  ext i; simpa [fwdList, i.isLt] using congrArg (fun l : List ℕ ↦ l[i.val]?) hfwd
private lemma toRevList_perm_range {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (toRevList p).Perm (List.range n) := by
  have hnd₁ : (toRevList p).Nodup :=
    List.nodup_reverse.mpr ((List.nodup_finRange n).map (Fin.val_injective.comp p.injective))
  refine (List.perm_ext_iff_of_nodup hnd₁ List.nodup_range).mpr fun x ↦ ?_
  simp only [toRevList, fwdList, List.mem_reverse, List.mem_map, List.mem_finRange, true_and,
    List.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (p i).isLt, fun hx ↦ ⟨p.symm ⟨x, hx⟩, by simp⟩⟩

private def revAppend : List ℕ → List ℕ → List ℕ
  | [], ys => ys | x :: xs, ys => revAppend xs (x :: ys)
private lemma revAppend_eq (xs ys : List ℕ) : revAppend xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with | nil => rfl | cons _ _ ih => simp [revAppend, ih]
private def foldEachList (branch : ℕ → List ℕ → List (List ℕ)) :
    List ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | skipped, x :: xs =>
      foldEachList branch (x :: skipped) xs ++ branch x (revAppend skipped xs)
private def genRevPerms : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, revPref => [revPref]
  | k + 1, rem, revPref => foldEachList (fun x ys ↦ genRevPerms k ys (x :: revPref)) [] rem

private lemma foldEachList_mem_exists {branch : ℕ → List ℕ → List (List ℕ)}
    {skipped cur : List ℕ} {l : List ℕ} (hl : l ∈ foldEachList branch skipped cur) :
    ∃ x ys, x ∈ cur ∧ (x :: ys).Perm (skipped.reverse ++ cur) ∧ l ∈ branch x ys := by
  induction cur generalizing skipped with
  | nil => cases hl
  | cons a as ih =>
      rcases List.mem_append.mp hl with hl₁ | hl₂
      · obtain ⟨x, ys, hx, hperm, hmem⟩ := ih hl₁
        exact ⟨x, ys, List.mem_cons_of_mem a hx, hperm.trans (by simp), hmem⟩
      · exact ⟨a, revAppend skipped as, List.mem_cons_self,
          by rw [revAppend_eq]; exact List.perm_middle.symm, hl₂⟩
private lemma exists_mem_foldEachList {branch : ℕ → List ℕ → List (List ℕ)}
    (skipped cur : List ℕ) {x : ℕ} (hx : x ∈ cur) :
    ∃ ys, (x :: ys).Perm (skipped.reverse ++ cur) ∧
      ∀ l ∈ branch x ys, l ∈ foldEachList branch skipped cur := by
  induction cur generalizing skipped with
  | nil => cases hx
  | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨revAppend skipped as, by rw [revAppend_eq]; exact List.perm_middle.symm,
          fun _ hl ↦ List.mem_append_right _ hl⟩
      · obtain ⟨ys, hperm, hsub⟩ := ih (a :: skipped) hmem
        exact ⟨ys, hperm.trans (by simp), fun l hl ↦ List.mem_append_left _ (hsub l hl)⟩
private lemma length_foldEachList {branch : ℕ → List ℕ → List (List ℕ)} {M : ℕ}
    (skipped cur : List ℕ)
    (hlen : ∀ x ys, (x :: ys).Perm (skipped.reverse ++ cur) → (branch x ys).length = M) :
    (foldEachList branch skipped cur).length = cur.length * M := by
  induction cur generalizing skipped with
  | nil => simp [foldEachList]
  | cons a as ih =>
      have hrec := ih (a :: skipped) fun x ys hp ↦ hlen x ys (hp.trans (by simp))
      have hcur := hlen a (revAppend skipped as) (by rw [revAppend_eq]; exact List.perm_middle.symm)
      rw [foldEachList, List.length_append, hrec, hcur]; simp [Nat.succ_mul]
private lemma mem_genRevPerms_decomp :
    ∀ (k : ℕ) (rem revPref l : List ℕ), rem.length = k → l ∈ genRevPerms k rem revPref →
      ∃ pref, pref.length = k ∧ l = pref ++ revPref
  | 0, _, _, _, _, hl => ⟨[], rfl, List.mem_singleton.mp hl⟩
  | k + 1, rem, revPref, l, hrem, hl => by
      obtain ⟨x, ys, _, hperm, hmem⟩ := foldEachList_mem_exists hl
      have hys : ys.length = k := by have hp := hperm.length_eq; simp [hrem] at hp; omega
      obtain ⟨pref, hplen, rfl⟩ := mem_genRevPerms_decomp k ys (x :: revPref) l hys hmem
      exact ⟨pref ++ [x], by simp [hplen], by simp⟩
private lemma append_mem_genRevPerms :
    ∀ (k : ℕ) (rem revPref pref : List ℕ), rem.length = k → pref.Perm rem →
      pref ++ revPref ∈ genRevPerms k rem revPref
  | 0, _, _, pref, hrem, hperm => by
      rw [List.eq_nil_of_length_eq_zero (hperm.length_eq.trans hrem)]; simp [genRevPerms]
  | k + 1, rem, revPref, pref, hrem, hperm => by
      have hne_rev : pref.reverse ≠ [] := fun h ↦ by
        have hlen := hperm.length_eq
        rw [List.reverse_eq_nil_iff.mp h, hrem] at hlen; exact Nat.succ_ne_zero k hlen.symm
      obtain ⟨x, revInit, hrev⟩ := List.exists_cons_of_ne_nil hne_rev
      have hpref : pref = revInit.reverse ++ [x] := by simpa using congrArg List.reverse hrev
      rw [hpref] at hperm ⊢; set init := revInit.reverse
      obtain ⟨ys, hys_perm, hsub⟩ :=
        exists_mem_foldEachList (branch := fun x ys ↦ genRevPerms k ys (x :: revPref))
          [] rem (hperm.subset (by simp : x ∈ init ++ [x]))
      simp only [List.reverse_nil, List.nil_append] at hys_perm
      have hinit_perm : init.Perm ys :=
        (((List.perm_append_singleton x init).symm.trans hperm).trans hys_perm.symm).cons_inv
      have hys_len : ys.length = k := by
        have hp := hys_perm.length_eq; simp only [List.length_cons, hrem] at hp; omega
      rw [genRevPerms]
      simpa using hsub _ (append_mem_genRevPerms k ys (x :: revPref) init hys_len hinit_perm)
private lemma length_genRevPerms :
    ∀ (k : ℕ) (rem rP : List ℕ), rem.length = k → (genRevPerms k rem rP).length = k.factorial
  | 0, _, _, _ => rfl
  | k + 1, rem, rP, hrem => by
      rw [genRevPerms, length_foldEachList (M := k.factorial) [] rem, hrem, Nat.factorial_succ]
      intro x ys hp; exact length_genRevPerms k ys (x :: rP)
        (by have := hp.length_eq; simp [hrem] at this; omega)
private lemma nodup_of_toFinset_card_eq_length {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, L.toFinset.card = L.length → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hcard => by
      rw [List.toFinset_cons, List.length_cons] at hcard
      have hle_xs := List.toFinset_card_le xs
      have hx : x ∉ xs.toFinset := fun hx ↦ by rw [Finset.insert_eq_of_mem hx] at hcard; omega
      rw [Finset.card_insert_of_notMem hx] at hcard
      exact List.nodup_cons.mpr ⟨by simpa using hx, nodup_of_toFinset_card_eq_length (by omega)⟩
private lemma genRevPerms_range_nodup_and_toFinset (n : ℕ) :
    (genRevPerms n (List.range n) []).Nodup ∧ (genRevPerms n (List.range n) []).toFinset =
      Finset.univ.map ⟨toRevList (n := n), toRevList_injective⟩ := by
  set L := genRevPerms n (List.range n) []
  set S : Finset (List ℕ) := Finset.univ.map ⟨toRevList (n := n), toRevList_injective⟩
  have hsub : S ⊆ L.toFinset := fun l hl ↦ by
    rcases Finset.mem_map.mp hl with ⟨p, _, rfl⟩; rw [List.mem_toFinset]
    simpa using append_mem_genRevPerms n (List.range n) [] (toRevList p)
      List.length_range (toRevList_perm_range p)
  have hS : S.card = n.factorial := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hL : L.length = n.factorial := length_genRevPerms n (List.range n) [] List.length_range
  have h₁ : n.factorial ≤ L.toFinset.card := hS ▸ Finset.card_le_card hsub
  have h₂ : L.toFinset.card ≤ n.factorial := hL ▸ List.toFinset_card_le L
  exact ⟨nodup_of_toFinset_card_eq_length (by omega),
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
private lemma sum_map_boole_eq_card_perm_filter {n : ℕ} (b : List ℕ → Bool) :
    ((genRevPerms n (List.range n) []).map (fun l ↦ if b l then 1 else 0)).sum =
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) ↦ b (toRevList p) = true)).card := by
  obtain ⟨hnd, hset⟩ := genRevPerms_range_nodup_and_toFinset n
  have hboole : ∀ {M : List (List ℕ)}, M.Nodup →
      (M.map (fun l ↦ if b l then 1 else 0)).sum = (M.toFinset.filter (b · = true)).card := by
    intro M; induction M with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hndM; obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hndM
        rw [List.map_cons, List.sum_cons, ih hnd', List.toFinset_cons, Finset.filter_insert]
        have hx' : x ∉ xs.toFinset := by simpa using hx
        cases b x <;> simp [hx', Nat.add_comm]
  rw [hboole hnd, hset, Finset.filter_map, Finset.card_map]; rfl
private def sumEachNat (branch : ℕ → List ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | skipped, x :: xs =>
      Nat.add (sumEachNat branch (x :: skipped) xs) (branch x (revAppend skipped xs))
private lemma sumEachNat_eq_sum_map (val : List ℕ → ℕ)
    (branchList : ℕ → List ℕ → List (List ℕ)) (branchNat : ℕ → List ℕ → ℕ) (skipped cur : List ℕ)
    (h : ∀ x ys, (x :: ys).Perm (skipped.reverse ++ cur) →
      branchNat x ys = ((branchList x ys).map val).sum) :
    sumEachNat branchNat skipped cur = ((foldEachList branchList skipped cur).map val).sum := by
  induction cur generalizing skipped with
  | nil => rfl
  | cons x xs ih =>
      rw [sumEachNat, foldEachList, List.map_append, List.sum_append]
      have h1 := ih (x :: skipped) (fun y ys hp ↦ h y ys (hp.trans (by simp)))
      have h2 := h x (revAppend skipped xs) (by rw [revAppend_eq]; exact List.perm_middle.symm)
      change sumEachNat branchNat (x :: skipped) xs + branchNat x (revAppend skipped xs) = _
      rw [h1, h2]
private lemma sum_boole_zero {α : Type*} (b : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, b x = false) → (L.map (fun x ↦ if b x then 1 else 0)).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.map_cons, List.sum_cons, h x List.mem_cons_self,
        sum_boole_zero b xs (fun y hy ↦ h y (List.mem_cons_of_mem x hy))]; rfl
private def countChain4Inner (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool) (a₀ a₁ a₂ : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, rev2, rev3, rev4 =>
      if has3 f₂ a₀ rev2 then 0
      else if has3 f₃ a₀ rev3 || has3 f₃ a₁ (a₀ :: rev3) then 0
      else if has3 f₄ a₀ rev4 || has3 f₄ a₁ (a₀ :: rev4) || has3 f₄ a₂ (a₁ :: a₀ :: rev4) then 0
      else 1
  | k + 1, rem, rev1, rev2, rev3, rev4 =>
      sumEachNat (fun x ys ↦
        if has3 f₁ x rev1 || has3 f₂ x rev2 || has3 f₃ x rev3 || has3 f₄ x rev4 then 0
        else countChain4Inner f₁ f₂ f₃ f₄ a₀ a₁ a₂ k ys
          (x :: rev1) (x :: rev2) (x :: rev3) (x :: rev4)) [] rem
termination_by structural k => k
private def countChain4Fast (n : ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ :=
  sumEachNat (fun a₀ ys₀ ↦ sumEachNat (fun a₁ ys₁ ↦ sumEachNat (fun a₂ ys₂ ↦
    countChain4Inner f₁ f₂ f₃ f₄ a₀ a₁ a₂ (n - 3) ys₂
      [a₂, a₁, a₀] [a₂, a₁] [a₂] []) [] ys₁) [] ys₀) [] (List.range n)
private def bChain4 (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  !(has4 f₁ l) && !(has4 f₂ ((rotLeft1 l.reverse).reverse)) &&
    !(has4 f₃ (((rotLeft1^[2]) l.reverse).reverse)) &&
    !(has4 f₄ (((rotLeft1^[3]) l.reverse).reverse))
private lemma countChain4Inner_eq (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool) (a₀ a₁ a₂ : ℕ) :
    ∀ (k : ℕ) (rem rev4 : List ℕ), rem.length = k →
      has4 f₁ (rev4 ++ [a₂, a₁, a₀]) = false → has4 f₂ (rev4 ++ [a₂, a₁]) = false →
      has4 f₃ (rev4 ++ [a₂]) = false → has4 f₄ rev4 = false →
      countChain4Inner f₁ f₂ f₃ f₄ a₀ a₁ a₂ k rem
        (rev4 ++ [a₂, a₁, a₀]) (rev4 ++ [a₂, a₁]) (rev4 ++ [a₂]) rev4 =
        ((genRevPerms k rem (rev4 ++ [a₂, a₁, a₀])).map
          (fun l ↦ if bChain4 f₁ f₂ f₃ f₄ l then 1 else 0)).sum
  | 0, _, rev4, _, hno1, hno2, hno3, hno4 => by
      dsimp only [countChain4Inner, genRevPerms, List.map, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      set l := rev4 ++ [a₂, a₁, a₀]
      have hl : l.reverse = a₀ :: a₁ :: a₂ :: rev4.reverse := by simp [l]
      have hr1 : (rotLeft1 l.reverse).reverse = a₀ :: (rev4 ++ [a₂, a₁]) := by simp [hl, rotLeft1]
      have hr2 : ((rotLeft1^[2]) l.reverse).reverse = a₁ :: a₀ :: (rev4 ++ [a₂]) := by
        simp [hl, rotLeft1]
      have hr3 : ((rotLeft1^[3]) l.reverse).reverse = a₂ :: a₁ :: a₀ :: rev4 := by
        simp [hl, rotLeft1]
      have hh2 : has4 f₂ (a₀ :: (rev4 ++ [a₂, a₁])) = has3 f₂ a₀ (rev4 ++ [a₂, a₁]) := by
        simp [has4, hno2]
      have hh3 : has4 f₃ (a₁ :: a₀ :: (rev4 ++ [a₂])) =
          (has3 f₃ a₀ (rev4 ++ [a₂]) || has3 f₃ a₁ (a₀ :: (rev4 ++ [a₂]))) := by
        simp [has4, hno3, Bool.or_comm]
      have hh4 : has4 f₄ (a₂ :: a₁ :: a₀ :: rev4) =
          (has3 f₄ a₀ rev4 || has3 f₄ a₁ (a₀ :: rev4) || has3 f₄ a₂ (a₁ :: a₀ :: rev4)) := by
        simp only [has4, hno4, Bool.or_false]; ac_rfl
      rw [bChain4, hno1, hr1, hr2, hr3, hh2, hh3, hh4]
      cases has3 f₂ a₀ (rev4 ++ [a₂, a₁]) <;>
        cases (has3 f₃ a₀ (rev4 ++ [a₂]) || has3 f₃ a₁ (a₀ :: (rev4 ++ [a₂]))) <;>
        cases (has3 f₄ a₀ rev4 || has3 f₄ a₁ (a₀ :: rev4) || has3 f₄ a₂ (a₁ :: a₀ :: rev4)) <;> rfl
  | k + 1, rem, rev4, hrem, hno1, hno2, hno3, hno4 => by
      rw [countChain4Inner, genRevPerms]
      refine sumEachNat_eq_sum_map (fun l ↦ if bChain4 f₁ f₂ f₃ f₄ l then 1 else 0)
        (fun x ys ↦ genRevPerms k ys (x :: (rev4 ++ [a₂, a₁, a₀]))) _ [] rem fun x ys hp ↦ ?_
      have hys : ys.length = k := by have := hp.length_eq; simp [hrem] at this; omega
      set cond := has3 f₁ x (rev4 ++ [a₂, a₁, a₀]) || has3 f₂ x (rev4 ++ [a₂, a₁]) ||
        has3 f₃ x (rev4 ++ [a₂]) || has3 f₄ x rev4
      by_cases hcond : cond = true
      · rw [ite_eq_left hcond]; refine (sum_boole_zero _ _ fun l hl ↦ ?_).symm
        obtain ⟨pf, _, rfl⟩ := mem_genRevPerms_decomp k ys _ l hys hl
        set full := pf ++ x :: (rev4 ++ [a₂, a₁, a₀])
        have hf : full.reverse = a₀ :: a₁ :: a₂ :: (pf ++ x :: rev4).reverse := by simp [full]
        have hr1 : (rotLeft1 full.reverse).reverse = a₀ :: (pf ++ x :: (rev4 ++ [a₂, a₁])) := by
          simp [hf, rotLeft1]
        have hr2 : ((rotLeft1^[2]) full.reverse).reverse =
            a₁ :: a₀ :: (pf ++ x :: (rev4 ++ [a₂])) := by simp [hf, rotLeft1]
        have hr3 : ((rotLeft1^[3]) full.reverse).reverse =
            a₂ :: a₁ :: a₀ :: (pf ++ x :: rev4) := by simp [hf, rotLeft1]
        simp only [cond, Bool.or_eq_true] at hcond; rcases hcond with ((h1 | h2) | h3) | h4
        · rw [bChain4, has4_sublist (List.sublist_append_right pf _) (by simp [has4, h1])]; rfl
        · rw [bChain4, hr1, has4_sublist
            (List.Sublist.cons a₀ (List.sublist_append_right pf _)) (by simp [has4, h2])]; simp
        · rw [bChain4, hr2, has4_sublist (List.Sublist.cons a₁
            (List.Sublist.cons a₀ (List.sublist_append_right pf _))) (by simp [has4, h3])]; simp
        · rw [bChain4, hr3, has4_sublist (List.Sublist.cons a₂ (List.Sublist.cons a₁
            (List.Sublist.cons a₀ (List.sublist_append_right pf _)))) (by simp [has4, h4])]; simp
      · rw [ite_eq_right hcond]
        simp only [cond, Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond
        rcases hcond with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact countChain4Inner_eq f₁ f₂ f₃ f₄ a₀ a₁ a₂ k ys (x :: rev4) hys
          (by simpa [has4, h1] using hno1) (by simpa [has4, h2] using hno2)
          (by simpa [has4, h3] using hno3) (by simpa [has4, h4] using hno4)
private lemma countChain4Fast_eq_filter_card {n : ℕ} (hn : 3 ≤ n)
    (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool) :
    countChain4Fast n f₁ f₂ f₃ f₄ =
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦
        bChain4 f₁ f₂ f₃ f₄ (toRevList p) = true).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hgen : genRevPerms (m + 3) (List.range (m + 3)) [] =
      foldEachList (fun a₀ ys₀ ↦ foldEachList (fun a₁ ys₁ ↦ foldEachList (fun a₂ ys₂ ↦
        genRevPerms m ys₂ [a₂, a₁, a₀]) [] ys₁) [] ys₀) [] (List.range (m + 3)) := rfl
  rw [← sum_map_boole_eq_card_perm_filter, countChain4Fast, show m + 3 - 3 = m by omega, hgen]
  refine sumEachNat_eq_sum_map _ _ _ [] (List.range (m + 3)) fun a₀ ys₀ hp₀ ↦ ?_
  have hys₀ : ys₀.length = m + 2 := by have := hp₀.length_eq; simp at this; omega
  refine sumEachNat_eq_sum_map _ _ _ [] ys₀ fun a₁ ys₁ hp₁ ↦ ?_
  have hys₁ : ys₁.length = m + 1 := by have := hp₁.length_eq; simp [hys₀] at this; omega
  refine sumEachNat_eq_sum_map _ _ _ [] ys₁ fun a₂ ys₂ hp₂ ↦ ?_
  have hys₂ : ys₂.length = m := by have := hp₂.length_eq; simp [hys₁] at this; omega
  exact countChain4Inner_eq f₁ f₂ f₃ f₄ a₀ a₁ a₂ m ys₂ [] hys₂ rfl rfl rfl rfl

private def sumEachPair (branch : ℕ → List ℕ → ℕ × ℕ) : List ℕ → List ℕ → ℕ × ℕ
  | _, [] => (0, 0)
  | skipped, x :: xs =>
      match sumEachPair branch (x :: skipped) xs, branch x (revAppend skipped xs) with
      | (a₁, b₁), (a₂, b₂) => (Nat.add a₁ a₂, Nat.add b₁ b₂)
private lemma sumEachPair_eq_sum_map (val₁ val₂ : List ℕ → ℕ)
    (branchList : ℕ → List ℕ → List (List ℕ)) (branchPair : ℕ → List ℕ → ℕ × ℕ)
    (skipped cur : List ℕ)
    (h : ∀ x ys, (x :: ys).Perm (skipped.reverse ++ cur) →
      branchPair x ys = (((branchList x ys).map val₁).sum, ((branchList x ys).map val₂).sum)) :
    sumEachPair branchPair skipped cur =
      (((foldEachList branchList skipped cur).map val₁).sum,
       ((foldEachList branchList skipped cur).map val₂).sum) := by
  induction cur generalizing skipped with
  | nil => rfl
  | cons x xs ih =>
      have h1 := ih (x :: skipped) (fun y ys hp ↦ h y ys (hp.trans (by simp)))
      have h2 := h x (revAppend skipped xs) (by rw [revAppend_eq]; exact List.perm_middle.symm)
      rw [sumEachPair, h1, h2, foldEachList, List.map_append, List.sum_append,
        List.map_append, List.sum_append]; rfl
private def countCommon23Inner (f : ℕ → ℕ → ℕ → ℕ → Bool) (a₀ a₁ : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℕ × ℕ
  | 0, _, _, rev2, rev3 =>
      if has3 f a₀ rev2 then (0, 0) else if has3 f a₁ (a₀ :: rev3) then (1, 0) else (1, 1)
  | k + 1, rem, rev1, rev2, rev3 =>
      sumEachPair (fun x ys ↦
        if has3 f x rev1 then (0, 0)
        else countCommon23Inner f a₀ a₁ k ys (x :: rev1) (x :: rev2) (x :: rev3)) [] rem
termination_by structural k => k
private def countCommon23Fast (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ × ℕ :=
  sumEachPair (fun a₀ ys₀ ↦ sumEachPair (fun a₁ ys₁ ↦
    countCommon23Inner f a₀ a₁ (n - 2) ys₁ [a₁, a₀] [a₁] []) [] ys₀) [] (List.range n)
private def bCommon2 (f : ℕ → ℕ → ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  !(has4 f l) && !(has4 f ((rotLeft1 l.reverse).reverse))
private def bCommon3 (f : ℕ → ℕ → ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  !(has4 f l) && !(has4 f ((rotLeft1 l.reverse).reverse)) &&
    !(has4 f (((rotLeft1^[2]) l.reverse).reverse))
private lemma countCommon23Inner_eq (f : ℕ → ℕ → ℕ → ℕ → Bool) (a₀ a₁ : ℕ) :
    ∀ (k : ℕ) (rem rev3 : List ℕ), rem.length = k → has4 f (rev3 ++ [a₁, a₀]) = false →
      countCommon23Inner f a₀ a₁ k rem (rev3 ++ [a₁, a₀]) (rev3 ++ [a₁]) rev3 =
        (((genRevPerms k rem (rev3 ++ [a₁, a₀])).map (fun l ↦ if bCommon2 f l then 1 else 0)).sum,
         ((genRevPerms k rem (rev3 ++ [a₁, a₀])).map (fun l ↦ if bCommon3 f l then 1 else 0)).sum)
  | 0, _, rev3, _, hno1 => by
      dsimp only [countCommon23Inner, genRevPerms, List.map, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      set l := rev3 ++ [a₁, a₀]
      have hl : l.reverse = a₀ :: a₁ :: rev3.reverse := by simp [l]
      have hr1 : (rotLeft1 l.reverse).reverse = a₀ :: (rev3 ++ [a₁]) := by simp [hl, rotLeft1]
      have hr2 : ((rotLeft1^[2]) l.reverse).reverse = a₁ :: a₀ :: rev3 := by simp [hl, rotLeft1]
      have hs21 : (rev3 ++ [a₁]).Sublist l := by simp [l]
      have hs32 : rev3.Sublist (rev3 ++ [a₁]) := List.sublist_append_left rev3 [a₁]
      have hno2 : has4 f (rev3 ++ [a₁]) = false :=
        Bool.eq_false_iff.mpr fun h ↦ absurd (has4_sublist hs21 h) (by simp [hno1])
      have hno3 : has4 f rev3 = false :=
        Bool.eq_false_iff.mpr fun h ↦ absurd (has4_sublist hs32 h) (by simp [hno2])
      rw [bCommon2, bCommon3, hno1, hr1, hr2,
        show has4 f (a₀ :: (rev3 ++ [a₁])) = has3 f a₀ (rev3 ++ [a₁]) by simp [has4, hno2]]
      by_cases hc2 : has3 f a₀ (rev3 ++ [a₁]) = true
      · simp [hc2]
      · simp only [Bool.not_eq_true] at hc2
        have hc3 : has3 f a₀ rev3 = false :=
          Bool.eq_false_iff.mpr fun h ↦ absurd (has3_sublist hs32 h) (by simp [hc2])
        rw [show has4 f (a₁ :: a₀ :: rev3) = has3 f a₁ (a₀ :: rev3) by simp [has4, hc3, hno3]]
        cases has3 f a₁ (a₀ :: rev3) <;> simp [hc2]
  | k + 1, rem, rev3, hrem, hno1 => by
      rw [countCommon23Inner, genRevPerms]
      refine sumEachPair_eq_sum_map (fun l ↦ if bCommon2 f l then 1 else 0)
        (fun l ↦ if bCommon3 f l then 1 else 0)
        (fun x ys ↦ genRevPerms k ys (x :: (rev3 ++ [a₁, a₀]))) _ [] rem fun x ys hp ↦ ?_
      have hys : ys.length = k := by have := hp.length_eq; simp [hrem] at this; omega
      by_cases hx : has3 f x (rev3 ++ [a₁, a₀]) = true
      · rw [ite_eq_left hx]
        have hx4 : has4 f (x :: (rev3 ++ [a₁, a₀])) = true := by simp [has4, hx]
        have hz : ∀ l ∈ genRevPerms k ys (x :: (rev3 ++ [a₁, a₀])), has4 f l = true := fun l hl ↦ by
          obtain ⟨pf, _, rfl⟩ := mem_genRevPerms_decomp k ys _ l hys hl
          exact has4_sublist (List.sublist_append_right pf _) hx4
        rw [sum_boole_zero _ _ (fun l hl ↦ by rw [bCommon2, hz l hl]; rfl),
          sum_boole_zero _ _ (fun l hl ↦ by rw [bCommon3, hz l hl]; rfl)]
      · rw [ite_eq_right hx]; simp only [Bool.not_eq_true] at hx
        exact countCommon23Inner_eq f a₀ a₁ k ys (x :: rev3) hys (by simpa [has4, hx] using hno1)
private theorem countCommon23Fast_eq_cards {n : ℕ} (hn : 2 ≤ n) {q : PatternPerm}
    {f : ℕ → ℕ → ℕ → ℕ → Bool} (hf : QuadSpec q f) :
    countCommon23Fast n f = ((posRotCommonFinset n 2 q).card, (posRotCommonFinset n 3 q).card) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set G := genRevPerms (m + 2) (List.range (m + 2)) []
  have hmain : countCommon23Fast (m + 2) f = (((G.map (fun l ↦ if bCommon2 f l then 1 else 0)).sum,
      (G.map (fun l ↦ if bCommon3 f l then 1 else 0)).sum)) := by
    rw [countCommon23Fast, show m + 2 - 2 = m by omega]; dsimp only [G, genRevPerms]
    refine sumEachPair_eq_sum_map _ _ _ _ [] (List.range (m + 2)) fun a₀ ys₀ hp₀ ↦ ?_
    have hys₀ : ys₀.length = m + 1 := by have := hp₀.length_eq; simp at this; omega
    refine sumEachPair_eq_sum_map _ _ _ _ [] ys₀ fun a₁ ys₁ hp₁ ↦ ?_
    have hys₁ : ys₁.length = m := by have := hp₁.length_eq; simp [hys₀] at this; omega
    exact countCommon23Inner_eq f a₀ a₁ m ys₁ [] hys₁ rfl
  rw [hmain, sum_map_boole_eq_card_perm_filter, sum_map_boole_eq_card_perm_filter]; congr 1
  · congr 1; ext p; rw [Finset.mem_filter, mem_posRotCommonFinset]
    simp only [Finset.mem_univ, true_and, bCommon2, Bool.and_eq_true, Bool.not_eq_true']
    rw [has4_toRevList_eq_false_iff p hf, show (has4 f ((rotLeft1 (toRevList p).reverse).reverse) =
      false) ↔ (posRot p 2).AvoidsPattern q from has4_rotLeft1_iterate_eq_false_iff p 1 hf,
      Fin.forall_fin_two]; rfl
  · congr 1; ext p; rw [Finset.mem_filter, mem_posRotCommonFinset]
    simp only [Finset.mem_univ, true_and, bCommon3, Bool.and_eq_true, Bool.not_eq_true']
    rw [has4_toRevList_eq_false_iff p hf, show (has4 f ((rotLeft1 (toRevList p).reverse).reverse) =
      false) ↔ (posRot p 2).AvoidsPattern q from has4_rotLeft1_iterate_eq_false_iff p 1 hf,
      has4_rotLeft1_iterate_eq_false_iff p 2 hf]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩
private theorem countChain4Fast_eq_card {n : ℕ} (hn : 3 ≤ n)
    {q₁ q₂ q₃ q₄ : PatternPerm} {f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool}
    (hf₁ : QuadSpec q₁ f₁) (hf₂ : QuadSpec q₂ f₂)
    (hf₃ : QuadSpec q₃ f₃) (hf₄ : QuadSpec q₄ f₄) :
    countChain4Fast n f₁ f₂ f₃ f₄ = (posRotChainFinset n 4 ![q₁, q₂, q₃, q₄]).card := by
  rw [countChain4Fast_eq_filter_card hn]; congr 1; ext p
  rw [Finset.mem_filter, mem_posRotChainFinset]
  simp only [Finset.mem_univ, true_and, bChain4, Bool.and_eq_true, Bool.not_eq_true']
  rw [has4_toRevList_eq_false_iff p hf₁,
    show (has4 f₂ ((rotLeft1 (toRevList p).reverse).reverse) = false) ↔
      (posRot p 2).AvoidsPattern q₂ from has4_rotLeft1_iterate_eq_false_iff p 1 hf₂,
    has4_rotLeft1_iterate_eq_false_iff p 2 hf₃, has4_rotLeft1_iterate_eq_false_iff p 3 hf₄]
  refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ i ↦ ?_, fun h ↦ ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩⟩
  fin_cases i
  exacts [h1, h2, h3, h4]

private abbrev m1234 (a b c d : ℕ) : Bool := a.blt b && b.blt c && c.blt d
private abbrev m1243 (a b c d : ℕ) : Bool := a.blt b && b.blt d && d.blt c
private abbrev m1324 (a b c d : ℕ) : Bool := a.blt c && c.blt b && b.blt d
private abbrev m1342 (a b c d : ℕ) : Bool := a.blt d && d.blt b && b.blt c
private abbrev m1423 (a b c d : ℕ) : Bool := a.blt c && c.blt d && d.blt b
private abbrev m1432 (a b c d : ℕ) : Bool := a.blt d && d.blt c && c.blt b
private abbrev m2143 (a b c d : ℕ) : Bool := b.blt a && a.blt d && d.blt c
private abbrev m2314 (a b c d : ℕ) : Bool := c.blt a && a.blt b && b.blt d
private abbrev m2341 (a b c d : ℕ) : Bool := d.blt a && a.blt b && b.blt c
private abbrev m2413 (a b c d : ℕ) : Bool := c.blt a && a.blt d && d.blt b
private abbrev m2431 (a b c d : ℕ) : Bool := d.blt a && a.blt c && c.blt b
private abbrev m3124 (a b c d : ℕ) : Bool := b.blt c && c.blt a && a.blt d
private abbrev m3142 (a b c d : ℕ) : Bool := b.blt d && d.blt a && a.blt c
private abbrev m3214 (a b c d : ℕ) : Bool := c.blt b && b.blt a && a.blt d
private abbrev m3241 (a b c d : ℕ) : Bool := d.blt b && b.blt a && a.blt c
private abbrev m3412 (a b c d : ℕ) : Bool := c.blt d && d.blt a && a.blt b
private abbrev m4123 (a b c d : ℕ) : Bool := b.blt c && c.blt d && d.blt a
private abbrev m4132 (a b c d : ℕ) : Bool := b.blt d && d.blt c && c.blt a
private abbrev m4231 (a b c d : ℕ) : Bool := d.blt b && b.blt c && c.blt a
private abbrev m4312 (a b c d : ℕ) : Bool := c.blt d && d.blt b && b.blt a
private abbrev m4321 (a b c d : ℕ) : Bool := d.blt c && c.blt b && b.blt a
private lemma qs1234 : QuadSpec pat1234 m1234 := quadSpec_of_indices rfl 0 1 2 3 rfl rfl rfl rfl
private lemma qs1243 : QuadSpec pat1243 m1243 := quadSpec_of_indices rfl 0 1 3 2 rfl rfl rfl rfl
private lemma qs1324 : QuadSpec pat1324 m1324 := quadSpec_of_indices rfl 0 2 1 3 rfl rfl rfl rfl
private lemma qs1342 : QuadSpec pat1342 m1342 := quadSpec_of_indices rfl 0 3 1 2 rfl rfl rfl rfl
private lemma qs1423 : QuadSpec pat1423 m1423 := quadSpec_of_indices rfl 0 2 3 1 rfl rfl rfl rfl
private lemma qs1432 : QuadSpec pat1432 m1432 := quadSpec_of_indices rfl 0 3 2 1 rfl rfl rfl rfl
private lemma qs2143 : QuadSpec pat2143 m2143 := quadSpec_of_indices rfl 1 0 3 2 rfl rfl rfl rfl
private lemma qs2314 : QuadSpec pat2314 m2314 := quadSpec_of_indices rfl 2 0 1 3 rfl rfl rfl rfl
private lemma qs2341 : QuadSpec pat2341 m2341 := quadSpec_of_indices rfl 3 0 1 2 rfl rfl rfl rfl
private lemma qs2413 : QuadSpec pat2413 m2413 := quadSpec_of_indices rfl 2 0 3 1 rfl rfl rfl rfl
private lemma qs2431 : QuadSpec pat2431 m2431 := quadSpec_of_indices rfl 3 0 2 1 rfl rfl rfl rfl
private lemma qs3124 : QuadSpec pat3124 m3124 := quadSpec_of_indices rfl 1 2 0 3 rfl rfl rfl rfl
private lemma qs3142 : QuadSpec pat3142 m3142 := quadSpec_of_indices rfl 1 3 0 2 rfl rfl rfl rfl
private lemma qs3214 : QuadSpec pat3214 m3214 := quadSpec_of_indices rfl 2 1 0 3 rfl rfl rfl rfl
private lemma qs3241 : QuadSpec pat3241 m3241 := quadSpec_of_indices rfl 3 1 0 2 rfl rfl rfl rfl
private lemma qs3412 : QuadSpec pat3412 m3412 := quadSpec_of_indices rfl 2 3 0 1 rfl rfl rfl rfl
private lemma qs4123 : QuadSpec pat4123 m4123 := quadSpec_of_indices rfl 1 2 3 0 rfl rfl rfl rfl
private lemma qs4132 : QuadSpec pat4132 m4132 := quadSpec_of_indices rfl 1 3 2 0 rfl rfl rfl rfl
private lemma qs4231 : QuadSpec pat4231 m4231 := quadSpec_of_indices rfl 3 1 2 0 rfl rfl rfl rfl
private lemma qs4312 : QuadSpec pat4312 m4312 := quadSpec_of_indices rfl 2 3 1 0 rfl rfl rfl rfl
private lemma qs4321 : QuadSpec pat4321 m4321 := quadSpec_of_indices rfl 3 2 1 0 rfl rfl rfl rfl

private abbrev ch4456 (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ × ℕ × ℕ :=
  (countChain4Fast 4 f₁ f₂ f₃ f₄, countChain4Fast 5 f₁ f₂ f₃ f₄, countChain4Fast 6 f₁ f₂ f₃ f₄)
private abbrev c23456 (f : ℕ → ℕ → ℕ → ℕ → Bool) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  (countCommon23Fast 4 f, countCommon23Fast 5 f, countCommon23Fast 6 f)

private theorem raw_c23_1234_456 : c23456 m1234 = ((22, 21), (91, 80), (408, 323)) := rfl
private theorem raw_c23_1234_7 : countCommon23Fast 7 m1234 = (1936, 1366) := rfl
private theorem raw_c23_1243_456 : c23456 m1243 = ((22, 21), (91, 79), (410, 314)) := rfl
private theorem raw_c23_1243_7 : countCommon23Fast 7 m1243 = (1977, 1315) := rfl
private theorem raw_c23_1324_456 : c23456 m1324 = ((22, 21), (91, 80), (408, 329)) := rfl
private theorem raw_c23_1324_7 : countCommon23Fast 7 m1324 = (1938, 1449) := rfl
private theorem raw_c23_1342_456 : c23456 m1342 = ((22, 21), (91, 79), (413, 320)) := rfl
private theorem raw_c23_1342_7 : countCommon23Fast 7 m1342 = (2028, 1402) := rfl
private theorem raw_c23_1423_456 : c23456 m1423 = ((22, 21), (91, 80), (409, 327)) := rfl
private theorem raw_c23_1423_7 : countCommon23Fast 7 m1423 = (1958, 1425) := rfl
private theorem raw_c23_1432_456 : c23456 m1432 = ((22, 21), (92, 81), (425, 340)) := rfl
private theorem raw_c23_1432_7 : countCommon23Fast 7 m1432 = (2129, 1549) := rfl
private theorem raw_c23_2143_456 : c23456 m2143 = ((22, 21), (92, 81), (426, 342)) := rfl
private theorem raw_c23_2143_7 : countCommon23Fast 7 m2143 = (2142, 1575) := rfl
private theorem raw_c23_2413_456 : c23456 m2413 = ((22, 21), (92, 82), (424, 353)) := rfl
private theorem raw_c23_2413_7 : countCommon23Fast 7 m2413 = (2108, 1649) := rfl
private theorem raw_ch4_1234_456 : ch4456 m1234 m2341 m3412 m4123 = (23, 94, 369) := rfl
private theorem raw_ch4_1234_7 : countChain4Fast 7 m1234 m2341 m3412 m4123 = 1327 := rfl
private theorem raw_ch4_1432_456 : ch4456 m1432 m4321 m3214 m2143 = (23, 95, 386) := rfl
private theorem raw_ch4_1432_7 : countChain4Fast 7 m1432 m4321 m3214 m2143 = 1446 := rfl
private theorem raw_ch4_1243_456 : ch4456 m1243 m2431 m4312 m3124 = (23, 94, 363) := rfl
private theorem raw_ch4_1243_7 : countChain4Fast 7 m1243 m2431 m4312 m3124 = 1239 := rfl
private theorem raw_ch4_2431_456 : ch4456 m2431 m4312 m3124 m1243 = (23, 94, 361) := rfl
private theorem raw_ch4_2431_7 : countChain4Fast 7 m2431 m4312 m3124 m1243 = 1209 := rfl
private theorem raw_ch4_1324_456 : ch4456 m1324 m3241 m2413 m4132 = (23, 94, 370) := rfl
private theorem raw_ch4_1324_7 : countChain4Fast 7 m1324 m3241 m2413 m4132 = 1352 := rfl
private theorem raw_ch4_1423_456 : ch4456 m1423 m4231 m2314 m3142 = (23, 94, 370) := rfl
private theorem raw_ch4_1423_7 : countChain4Fast 7 m1423 m4231 m2314 m3142 = 1357 := rfl

end VerifiedBacktracker

/-! ### 3. Common-pattern rotational counts, erratum repair, 8 Wilf classes, and open question -/

section CommonLengthFourWilf

/-- The dihedral (complement/reverse) orbit `{q, q^c, q^r, q^{rc}}` of a pattern `q`. -/
def commonSymmetryOrbit (q : PatternPerm) : Finset PatternPerm :=
  {q, q.complement, q.reverse, q.revComplement}

theorem commonSymmetryOrbit_def (q : PatternPerm) :
    commonSymmetryOrbit q = {q, q.complement, q.reverse, q.revComplement} := rfl

@[simp, grind =] theorem mem_commonSymmetryOrbit {q₁ q₂ : PatternPerm} :
    q₂ ∈ commonSymmetryOrbit q₁ ↔
      q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement := by
  simp [commonSymmetryOrbit]

private lemma card_posRotCommonFinset_eq_of_mem_orbit (n k : ℕ) {r q : PatternPerm}
    (hq : q ∈ commonSymmetryOrbit r) :
    (posRotCommonFinset n k q).card = (posRotCommonFinset n k r).card := by
  rcases mem_commonSymmetryOrbit.mp hq with rfl | rfl | rfl | rfl
  exacts [rfl, card_posRotCommonFinset_complement n k r,
    card_posRotCommonFinset_reverse n k r, card_posRotCommonFinset_revComplement n k r]
private lemma commonSymmetryOrbit_eq_iff {q₁ q₂ : PatternPerm} :
    commonSymmetryOrbit q₁ = commonSymmetryOrbit q₂ ↔ q₂ ∈ commonSymmetryOrbit q₁ := by
  refine ⟨fun h ↦ h ▸ mem_commonSymmetryOrbit.mpr (Or.inl rfl), fun h ↦ ?_⟩
  have hrc_c : ∀ p : PatternPerm, p.complement.revComplement = p.reverse := fun p ↦ by
    rw [PatternPerm.revComplement_def, ← PatternPerm.reverse_complement,
      PatternPerm.complement_complement]
  have hrc_r : ∀ p : PatternPerm, p.reverse.revComplement = p.complement := fun p ↦ by
    rw [PatternPerm.revComplement_def, PatternPerm.reverse_reverse]
  have h_c : ∀ p : PatternPerm, commonSymmetryOrbit p.complement = commonSymmetryOrbit p :=
    fun p ↦ by
      ext x; simp only [mem_commonSymmetryOrbit, PatternPerm.complement_complement,
        ← PatternPerm.reverse_complement, ← PatternPerm.revComplement_def, hrc_c]; tauto
  have h_r : ∀ p : PatternPerm, commonSymmetryOrbit p.reverse = commonSymmetryOrbit p :=
    fun p ↦ by
      ext x; simp only [mem_commonSymmetryOrbit, PatternPerm.reverse_reverse,
        ← PatternPerm.revComplement_def, hrc_r]; tauto
  rcases mem_commonSymmetryOrbit.mp h with rfl | rfl | rfl | rfl
  · rfl
  · exact (h_c q₁).symm
  · exact (h_r q₁).symm
  · rw [PatternPerm.revComplement_def, h_c, h_r]
/-- Cardinality tuple `(|S_4^{(k)}(q)|, |S_5^{(k)}(q)|, |S_6^{(k)}(q)|, |S_7^{(k)}(q)|)`. -/
abbrev posRotCommonCards4567 (k : ℕ) (q : PatternPerm) : ℕ × ℕ × ℕ × ℕ :=
  ((posRotCommonFinset 4 k q).card, (posRotCommonFinset 5 k q).card,
   (posRotCommonFinset 6 k q).card, (posRotCommonFinset 7 k q).card)
private lemma common_orbit_cards_helper {r q : PatternPerm} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (hf : QuadSpec r f) (hq : q ∈ commonSymmetryOrbit r) {a4 b4 a5 b5 a6 b6 a7 b7 : ℕ}
    (h456 : c23456 f = ((a4, b4), (a5, b5), (a6, b6)))
    (h7 : countCommon23Fast 7 f = (a7, b7)) :
    posRotCommonCards4567 2 q = (a4, a5, a6, a7) ∧
      posRotCommonCards4567 3 q = (b4, b5, b6, b7) := by
  simp only [c23456, Prod.mk.injEq] at h456; rcases h456 with ⟨h4, h5, h6⟩
  have e4 := (countCommon23Fast_eq_cards (by decide : 2 ≤ 4) hf).symm.trans h4
  have e5 := (countCommon23Fast_eq_cards (by decide : 2 ≤ 5) hf).symm.trans h5
  have e6 := (countCommon23Fast_eq_cards (by decide : 2 ≤ 6) hf).symm.trans h6
  have e7 := (countCommon23Fast_eq_cards (by decide : 2 ≤ 7) hf).symm.trans h7
  simp only [Prod.mk.injEq] at e4 e5 e6 e7
  simp only [posRotCommonCards4567, card_posRotCommonFinset_eq_of_mem_orbit _ _ hq,
    e4.1, e5.1, e6.1, e7.1, e4.2, e5.2, e6.2, e7.2, and_self]

/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `q ∈ {1234, 4321}`. -/
theorem card_posRotCommonFinset_orbit_pat1234 {q : PatternPerm} (hq : q = pat1234 ∨ q = pat4321) :
    posRotCommonCards4567 2 q = (22, 91, 408, 1936) ∧
      posRotCommonCards4567 3 q = (21, 80, 323, 1366) :=
  common_orbit_cards_helper qs1234 (by rcases hq with rfl | rfl <;> decide)
    raw_c23_1234_456 raw_c23_1234_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `{1243, 2134, 3421, 4312}`. -/
theorem card_posRotCommonFinset_orbit_pat1243 {q : PatternPerm}
    (hq : q = pat1243 ∨ q = pat2134 ∨ q = pat3421 ∨ q = pat4312) :
    posRotCommonCards4567 2 q = (22, 91, 410, 1977) ∧
      posRotCommonCards4567 3 q = (21, 79, 314, 1315) :=
  common_orbit_cards_helper qs1243 (by rcases hq with rfl | rfl | rfl | rfl <;> decide)
    raw_c23_1243_456 raw_c23_1243_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `q ∈ {1324, 4231}`. -/
theorem card_posRotCommonFinset_orbit_pat1324 {q : PatternPerm} (hq : q = pat1324 ∨ q = pat4231) :
    posRotCommonCards4567 2 q = (22, 91, 408, 1938) ∧
      posRotCommonCards4567 3 q = (21, 80, 329, 1449) :=
  common_orbit_cards_helper qs1324 (by rcases hq with rfl | rfl <;> decide)
    raw_c23_1324_456 raw_c23_1324_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `{1342, 2431, 3124, 4213}`. -/
theorem card_posRotCommonFinset_orbit_pat1342 {q : PatternPerm}
    (hq : q = pat1342 ∨ q = pat2431 ∨ q = pat3124 ∨ q = pat4213) :
    posRotCommonCards4567 2 q = (22, 91, 413, 2028) ∧
      posRotCommonCards4567 3 q = (21, 79, 320, 1402) :=
  common_orbit_cards_helper qs1342 (by rcases hq with rfl | rfl | rfl | rfl <;> decide)
    raw_c23_1342_456 raw_c23_1342_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `{1423, 2314, 3241, 4132}`. -/
theorem card_posRotCommonFinset_orbit_pat1423 {q : PatternPerm}
    (hq : q = pat1423 ∨ q = pat2314 ∨ q = pat3241 ∨ q = pat4132) :
    posRotCommonCards4567 2 q = (22, 91, 409, 1958) ∧
      posRotCommonCards4567 3 q = (21, 80, 327, 1425) :=
  common_orbit_cards_helper qs1423 (by rcases hq with rfl | rfl | rfl | rfl <;> decide)
    raw_c23_1423_456 raw_c23_1423_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `{1432, 2341, 3214, 4123}`. -/
theorem card_posRotCommonFinset_orbit_pat1432 {q : PatternPerm}
    (hq : q = pat1432 ∨ q = pat2341 ∨ q = pat3214 ∨ q = pat4123) :
    posRotCommonCards4567 2 q = (22, 92, 425, 2129) ∧
      posRotCommonCards4567 3 q = (21, 81, 340, 1549) :=
  common_orbit_cards_helper qs1432 (by rcases hq with rfl | rfl | rfl | rfl <;> decide)
    raw_c23_1432_456 raw_c23_1432_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `q ∈ {2143, 3412}`. -/
theorem card_posRotCommonFinset_orbit_pat2143 {q : PatternPerm} (hq : q = pat2143 ∨ q = pat3412) :
    posRotCommonCards4567 2 q = (22, 92, 426, 2142) ∧
      posRotCommonCards4567 3 q = (21, 81, 342, 1575) :=
  common_orbit_cards_helper qs2143 (by rcases hq with rfl | rfl <;> decide)
    raw_c23_2143_456 raw_c23_2143_7
/-- Counts `|S_n^{(2)}(q)|` and `|S_n^{(3)}(q)|` (`n = 4..7`) for `q ∈ {2413, 3142}`. -/
theorem card_posRotCommonFinset_orbit_pat2413 {q : PatternPerm} (hq : q = pat2413 ∨ q = pat3142) :
    posRotCommonCards4567 2 q = (22, 92, 424, 2108) ∧
      posRotCommonCards4567 3 q = (21, 82, 353, 1649) :=
  common_orbit_cards_helper qs2413 (by rcases hq with rfl | rfl <;> decide)
    raw_c23_2413_456 raw_c23_2413_7

/-- Exact cardinality `|S_6^{(2)}(2413)| = 424`. -/
theorem card_posRotCommonFinset_six_two_pat2413 : (posRotCommonFinset 6 2 pat2413).card = 424 := by
  have h := (card_posRotCommonFinset_orbit_pat2413 (Or.inl rfl)).1
  simp only [posRotCommonCards4567, Prod.mk.injEq] at h; exact h.2.2.1
/-- Exact cardinality `|S_6^{(3)}(2413)| = 353` (repairing the printed `535`). -/
theorem card_posRotCommonFinset_six_three_pat2413 :
    (posRotCommonFinset 6 3 pat2413).card = 353 := by
  have h := (card_posRotCommonFinset_orbit_pat2413 (Or.inl rfl)).2
  simp only [posRotCommonCards4567, Prod.mk.injEq] at h; exact h.2.2.1
/-- Exact cardinality `|S_6^{(3)}(3142)| = 353` (repairing the printed `535`). -/
theorem card_posRotCommonFinset_six_three_pat3142 :
    (posRotCommonFinset 6 3 pat3142).card = 353 := by
  have h := (card_posRotCommonFinset_orbit_pat2413 (Or.inr rfl)).2
  simp only [posRotCommonCards4567, Prod.mk.injEq] at h; exact h.2.2.1
/-- Monotonicity upper bound `|S_6^{(3)}(2413)| ≤ |S_6^{(2)}(2413)| = 424 < 535`. -/
theorem card_posRotCommonFinset_six_three_pat2413_lt_535 :
    (posRotCommonFinset 6 3 pat2413).card < 535 := by
  have hle : (posRotCommonFinset 6 3 pat2413).card ≤ (posRotCommonFinset 6 2 pat2413).card :=
    Finset.card_le_card (posRotCommonFinset_subset_of_le (by decide) pat2413)
  rw [card_posRotCommonFinset_six_two_pat2413] at hle; omega
/-- Disproof of the printed value `535` for `|S_6^{(3)}(2413)|`. -/
theorem card_posRotCommonFinset_six_three_pat2413_ne_535 :
    (posRotCommonFinset 6 3 pat2413).card ≠ 535 :=
  card_posRotCommonFinset_six_three_pat2413_lt_535.ne

private def commonRep : Fin 8 → PatternPerm :=
  ![pat1234, pat1243, pat1324, pat1342, pat1423, pat1432, pat2143, pat2413]
private def commonVal7Two : Fin 8 → ℕ := ![1936, 1977, 1938, 2028, 1958, 2129, 2142, 2108]
private def commonVal6Three : Fin 8 → ℕ := ![323, 314, 329, 320, 327, 340, 342, 353]
private lemma commonVal7Two_injective : Function.Injective commonVal7Two := by decide
private lemma commonVal6Three_injective : Function.Injective commonVal6Three := by decide
private lemma commonRep_size (i : Fin 8) : (commonRep i).size = 4 := by fin_cases i <;> rfl
private lemma extrCommon {a b c d e f g k a' b' c' d' e' f' g' k' : ℕ}
    (h : (a, b, c, d) = (a', b', c', d') ∧ (e, f, g, k) = (e', f', g', k')) : d = d' ∧ g = g' := by
  simp only [Prod.mk.injEq] at h; exact ⟨h.1.2.2.2, h.2.2.2.1⟩
private lemma commonRep_cards (i : Fin 8) :
    (posRotCommonFinset 7 2 (commonRep i)).card = commonVal7Two i ∧
      (posRotCommonFinset 6 3 (commonRep i)).card = commonVal6Three i := by
  fin_cases i
  exacts [extrCommon (card_posRotCommonFinset_orbit_pat1234 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat1243 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat1324 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat1342 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat1423 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat1432 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat2143 (Or.inl rfl)),
    extrCommon (card_posRotCommonFinset_orbit_pat2413 (Or.inl rfl))]
private lemma mkCommonOrb {q : PatternPerm} (i : Fin 8)
    (h : q ∈ commonSymmetryOrbit (commonRep i)) :
    ∃ j : Fin 8, commonSymmetryOrbit q = commonSymmetryOrbit (commonRep j) :=
  ⟨i, (commonSymmetryOrbit_eq_iff.mpr h).symm⟩
private lemma exists_commonRep_orbit {q : PatternPerm} (hq : q.size = 4) :
    ∃ i : Fin 8, commonSymmetryOrbit q = commonSymmetryOrbit (commonRep i) := by
  rcases eq_of_size_eq_four hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [mkCommonOrb 0 (by decide), mkCommonOrb 1 (by decide), mkCommonOrb 2 (by decide),
    mkCommonOrb 3 (by decide), mkCommonOrb 4 (by decide), mkCommonOrb 5 (by decide),
    mkCommonOrb 1 (by decide), mkCommonOrb 6 (by decide), mkCommonOrb 4 (by decide),
    mkCommonOrb 5 (by decide), mkCommonOrb 7 (by decide), mkCommonOrb 3 (by decide),
    mkCommonOrb 3 (by decide), mkCommonOrb 7 (by decide), mkCommonOrb 5 (by decide),
    mkCommonOrb 4 (by decide), mkCommonOrb 6 (by decide), mkCommonOrb 1 (by decide),
    mkCommonOrb 5 (by decide), mkCommonOrb 4 (by decide), mkCommonOrb 3 (by decide),
    mkCommonOrb 2 (by decide), mkCommonOrb 1 (by decide), mkCommonOrb 0 (by decide)]

/-- Wilf-equivalence for `S_n^{(2)}(q)` (`q ∈ S_4`) is determined by complements and reverses. -/
theorem posRotCommon_two_wilfEquiv_iff_of_size_four {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 4) (hq₂ : q₂.size = 4) :
    (∀ n, 2 ≤ n → (posRotCommonFinset n 2 q₁).card = (posRotCommonFinset n 2 q₂).card) ↔
      (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement) := by
  rw [← mem_commonSymmetryOrbit, ← commonSymmetryOrbit_eq_iff]
  refine ⟨fun h ↦ ?_, fun h n _ ↦
    (card_posRotCommonFinset_eq_of_mem_orbit n 2 (commonSymmetryOrbit_eq_iff.mp h)).symm⟩
  obtain ⟨i₁, horb₁⟩ := exists_commonRep_orbit hq₁
  obtain ⟨i₂, horb₂⟩ := exists_commonRep_orbit hq₂
  have hc₁ := (card_posRotCommonFinset_eq_of_mem_orbit 7 2
    (commonSymmetryOrbit_eq_iff.mp horb₁.symm)).trans (commonRep_cards i₁).1
  have hc₂ := (card_posRotCommonFinset_eq_of_mem_orbit 7 2
    (commonSymmetryOrbit_eq_iff.mp horb₂.symm)).trans (commonRep_cards i₂).1
  exact horb₁.trans (commonVal7Two_injective (hc₁.symm.trans ((h 7 (by decide)).trans hc₂)) ▸
    horb₂.symm)
/-- Wilf-equivalence for `S_n^{(3)}(q)` (`q ∈ S_4`) is determined by complements and reverses. -/
theorem posRotCommon_three_wilfEquiv_iff_of_size_four {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 4) (hq₂ : q₂.size = 4) :
    (∀ n, 3 ≤ n → (posRotCommonFinset n 3 q₁).card = (posRotCommonFinset n 3 q₂).card) ↔
      (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement) := by
  rw [← mem_commonSymmetryOrbit, ← commonSymmetryOrbit_eq_iff]
  refine ⟨fun h ↦ ?_, fun h n _ ↦
    (card_posRotCommonFinset_eq_of_mem_orbit n 3 (commonSymmetryOrbit_eq_iff.mp h)).symm⟩
  obtain ⟨i₁, horb₁⟩ := exists_commonRep_orbit hq₁
  obtain ⟨i₂, horb₂⟩ := exists_commonRep_orbit hq₂
  have hc₁ := (card_posRotCommonFinset_eq_of_mem_orbit 6 3
    (commonSymmetryOrbit_eq_iff.mp horb₁.symm)).trans (commonRep_cards i₁).2
  have hc₂ := (card_posRotCommonFinset_eq_of_mem_orbit 6 3
    (commonSymmetryOrbit_eq_iff.mp horb₂.symm)).trans (commonRep_cards i₂).2
  exact horb₁.trans (commonVal6Three_injective (hc₁.symm.trans ((h 6 (by decide)).trans hc₂)) ▸
    horb₂.symm)

/-- Explicit finset of the `8` dihedral Wilf-equivalence classes on `patternsOfSizeFour`. -/
def commonWilfClasses : Finset (Finset PatternPerm) :=
  patternsOfSizeFour.image commonSymmetryOrbit
theorem commonWilfClasses_def :
    commonWilfClasses = patternsOfSizeFour.image commonSymmetryOrbit := rfl
/-- There are `8` dihedral symmetry orbits on `patternsOfSizeFour`. -/
@[simp, grind =] theorem card_commonWilfClasses : commonWilfClasses.card = 8 := by
  have heq : commonWilfClasses =
      (Finset.univ : Finset (Fin 8)).image (fun i ↦ commonSymmetryOrbit (commonRep i)) := by
    ext C; simp only [commonWilfClasses, Finset.mem_image, mem_patternsOfSizeFour, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨q, hq, hC⟩ ↦ ?_, fun ⟨i, hC⟩ ↦ ⟨commonRep i, commonRep_size i, hC⟩⟩
    obtain ⟨i, hi⟩ := exists_commonRep_orbit hq; exact ⟨i, hi.symm.trans hC⟩
  have hinj : Function.Injective (fun i : Fin 8 ↦ commonSymmetryOrbit (commonRep i)) :=
    fun i j hij ↦ commonVal7Two_injective <| (commonRep_cards i).1.symm.trans <|
      (card_posRotCommonFinset_eq_of_mem_orbit 7 2 (commonSymmetryOrbit_eq_iff.mp hij.symm)).trans
        (commonRep_cards j).1
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Wilf-equivalence setoid on `{q : PatternPerm // q.size = 4}` for `S_n^{(k)}(q)`. -/
def posRotCommonWilfSetoid (k : ℕ) : Setoid {q : PatternPerm // q.size = 4} where
  r q₁ q₂ := ∀ n, k ≤ n →
    (posRotCommonFinset n k q₁.1).card = (posRotCommonFinset n k q₂.1).card
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h n hn ↦ (h n hn).symm,
    fun h₁ h₂ n hn ↦ (h₁ n hn).trans (h₂ n hn)⟩
private def commonOrbSubMap (q : {q : PatternPerm // q.size = 4}) :
    {C : Finset PatternPerm // C ∈ commonWilfClasses} :=
  ⟨commonSymmetryOrbit q.1, Finset.mem_image.mpr ⟨q.1, mem_patternsOfSizeFour.mpr q.2, rfl⟩⟩
private lemma commonOrbSubMap_surjective : Function.Surjective commonOrbSubMap := fun ⟨_, hC⟩ ↦
  let ⟨q, hq, h⟩ := Finset.mem_image.mp hC; ⟨⟨q, mem_patternsOfSizeFour.mp hq⟩, Subtype.ext h⟩
private noncomputable def commonOrbKerEquiv :
    Quotient (Setoid.ker commonOrbSubMap) ≃ {C : Finset PatternPerm // C ∈ commonWilfClasses} :=
  Equiv.ofBijective (Quotient.lift commonOrbSubMap fun _ _ h ↦ h)
    ⟨Quotient.ind₂ fun _ _ h ↦ Quotient.sound h,
      fun y ↦ let ⟨q, hq⟩ := commonOrbSubMap_surjective y; ⟨⟦q⟧, hq⟩⟩
private lemma natCard_quotient_commonOrbKer :
    Nat.card (Quotient (Setoid.ker commonOrbSubMap)) = 8 := by
  rw [Nat.card_congr commonOrbKerEquiv, Nat.card_eq_finsetCard, card_commonWilfClasses]
private def commonWilfQuotProj (k : ℕ) :
    Quotient (Setoid.ker commonOrbSubMap) → Quotient (posRotCommonWilfSetoid k) :=
  Quotient.lift (fun q ↦ Quotient.mk (posRotCommonWilfSetoid k) q) fun _ _ h ↦
    Quotient.sound fun n _ ↦ (card_posRotCommonFinset_eq_of_mem_orbit n k
      (commonSymmetryOrbit_eq_iff.mp (congrArg Subtype.val h))).symm
private lemma commonWilfQuotProj_surjective (k : ℕ) :
    Function.Surjective (commonWilfQuotProj k) := Quotient.ind fun q ↦ ⟨⟦q⟧, rfl⟩
/-- For every `k : ℕ`, `S_n^{(k)}(q)` (`q ∈ S_4`) forms at most `8` Wilf-equivalence classes. -/
theorem card_quotient_posRotCommonWilfSetoid_le_eight (k : ℕ) :
    Nat.card (Quotient (posRotCommonWilfSetoid k)) ≤ 8 := by
  have : Finite (Quotient (Setoid.ker commonOrbSubMap)) :=
    Finite.of_equiv _ commonOrbKerEquiv.symm
  exact natCard_quotient_commonOrbKer ▸
    Nat.card_le_card_of_surjective (commonWilfQuotProj k) (commonWilfQuotProj_surjective k)
private lemma card_quotient_posRotCommonWilfSetoid_eq_eight_iff (k : ℕ) :
    Nat.card (Quotient (posRotCommonWilfSetoid k)) = 8 ↔
      ∀ q₁ q₂ : PatternPerm, q₁.size = 4 → q₂.size = 4 →
        ((∀ n, k ≤ n → (posRotCommonFinset n k q₁).card = (posRotCommonFinset n k q₂).card) ↔
          (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement)) := by
  have : Finite (Quotient (Setoid.ker commonOrbSubMap)) :=
    Finite.of_equiv _ commonOrbKerEquiv.symm
  have hbij_iff : Function.Bijective (commonWilfQuotProj k) ↔
      Nat.card (Quotient (posRotCommonWilfSetoid k)) = 8 := by
    rw [Nat.bijective_iff_surjective_and_card, natCard_quotient_commonOrbKer]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨commonWilfQuotProj_surjective k, h.symm⟩⟩
  rw [← hbij_iff]; refine ⟨fun ⟨hinj, _⟩ q₁ q₂ hq₁ hq₂ ↦ ?_, fun hall ↦ ?_⟩
  · rw [← mem_commonSymmetryOrbit, ← commonSymmetryOrbit_eq_iff]
    refine ⟨fun h ↦ ?_, fun h n _ ↦
      (card_posRotCommonFinset_eq_of_mem_orbit n k (commonSymmetryOrbit_eq_iff.mp h)).symm⟩
    have heq : commonWilfQuotProj k ⟦⟨q₁, hq₁⟩⟧ = commonWilfQuotProj k ⟦⟨q₂, hq₂⟩⟧ :=
      Quotient.sound h
    exact congrArg Subtype.val (Quotient.exact (hinj heq))
  · refine ⟨Quotient.ind₂ fun q₁ q₂ h ↦ Quotient.sound (Subtype.ext ?_),
      commonWilfQuotProj_surjective k⟩
    exact commonSymmetryOrbit_eq_iff.mpr
      (mem_commonSymmetryOrbit.mpr ((hall q₁.1 q₂.1 q₁.2 q₂.2).mp (Quotient.exact h)))
/-- For `k = 2`, `S_n^{(2)}(q)` forms `8` Wilf-equivalence classes on `{q // q.size = 4}`. -/
theorem card_quotient_posRotCommonWilfSetoid_two :
    Nat.card (Quotient (posRotCommonWilfSetoid 2)) = 8 :=
  (card_quotient_posRotCommonWilfSetoid_eq_eight_iff 2).mpr fun _ _ hq₁ hq₂ ↦
    posRotCommon_two_wilfEquiv_iff_of_size_four hq₁ hq₂
/-- For `k = 3`, `S_n^{(3)}(q)` forms `8` Wilf-equivalence classes on `{q // q.size = 4}`. -/
theorem card_quotient_posRotCommonWilfSetoid_three :
    Nat.card (Quotient (posRotCommonWilfSetoid 3)) = 8 :=
  (card_quotient_posRotCommonWilfSetoid_eq_eight_iff 3).mpr fun _ _ hq₁ hq₂ ↦
    posRotCommon_three_wilfEquiv_iff_of_size_four hq₁ hq₂

/-- Open conjecture asking whether, for every `k ≥ 4`, Wilf-equivalence of `S_n^{(k)}(q)` on
length-`4` patterns is determined solely by complements and reverses. -/
def OpenQuestionLengthFourCommonWilf : Prop :=
  ∀ k, 4 ≤ k → ∀ q₁ q₂ : PatternPerm, q₁.size = 4 → q₂.size = 4 →
    ((∀ n, k ≤ n → (posRotCommonFinset n k q₁).card = (posRotCommonFinset n k q₂).card) ↔
      (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement))
theorem openQuestionLengthFourCommonWilf_def :
    OpenQuestionLengthFourCommonWilf ↔
      ∀ k, 4 ≤ k → ∀ q₁ q₂ : PatternPerm, q₁.size = 4 → q₂.size = 4 →
        ((∀ n, k ≤ n → (posRotCommonFinset n k q₁).card = (posRotCommonFinset n k q₂).card) ↔
          (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = q₁.reverse ∨ q₂ = q₁.revComplement)) := Iff.rfl
/-- `OpenQuestionLengthFourCommonWilf` holds iff every `k ≥ 4` yields `8` Wilf classes on `S_4`. -/
theorem openQuestionLengthFourCommonWilf_iff_card_quotient :
    OpenQuestionLengthFourCommonWilf ↔
      ∀ k, 4 ≤ k → Nat.card (Quotient (posRotCommonWilfSetoid k)) = 8 :=
  forall_congr' fun k ↦ imp_congr_right fun _ ↦
    (card_quotient_posRotCommonWilfSetoid_eq_eight_iff k).symm

end CommonLengthFourWilf

/-! ### 4. Rotational 4-chain counts and 6 Wilf-equivalence classes -/

section SelfChainLengthFourWilf

/-- The rotational 4-chain symmetry orbit `{q, q^c, (q^{(4)})^r, (q^{(4)})^{rc}}`. -/
def selfChainSymmetryOrbit (q : PatternPerm) : Finset PatternPerm :=
  {q, q.complement, (patternPosRot q 4).reverse, (patternPosRot q 4).revComplement}
theorem selfChainSymmetryOrbit_def (q : PatternPerm) :
    selfChainSymmetryOrbit q =
      {q, q.complement, (patternPosRot q 4).reverse, (patternPosRot q 4).revComplement} := rfl
@[simp, grind =] theorem mem_selfChainSymmetryOrbit {q₁ q₂ : PatternPerm} :
    q₂ ∈ selfChainSymmetryOrbit q₁ ↔
      q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = (patternPosRot q₁ 4).reverse ∨
        q₂ = (patternPosRot q₁ 4).revComplement := by simp [selfChainSymmetryOrbit]
/-- Rotational 4-chain cardinality tuple `(|S_n^{(4)}(q : ... : q^{(4)})|)` (`n = 4..7`). -/
abbrev posRotSelfChainCards4567 (q : PatternPerm) : ℕ × ℕ × ℕ × ℕ :=
  ((posRotSelfChainFinset 4 q).card, (posRotSelfChainFinset 5 q).card,
   (posRotSelfChainFinset 6 q).card, (posRotSelfChainFinset 7 q).card)

private lemma card_posRotSelfChainFinset_eq_of_mem_orbit (n : ℕ) {r q : PatternPerm}
    (hr : r.size = 4) (hq : q ∈ selfChainSymmetryOrbit r) :
    (posRotSelfChainFinset n q).card = (posRotSelfChainFinset n r).card := by
  rcases mem_selfChainSymmetryOrbit.mp hq with rfl | rfl | rfl | rfl
  exacts [rfl, card_posRotSelfChainFinset_complement n r,
    hr ▸ card_posRotSelfChainFinset_reverse_last n r,
    hr ▸ card_posRotSelfChainFinset_revComplement_last n r]
private lemma rot4_rev_involution {p : PatternPerm} (hp : p.size = 4) :
    (patternPosRot (patternPosRot p 4).reverse 4).reverse = p := by
  cases p with | mk sz hpos σ =>
    dsimp only at hp; subst hp
    have hi := patternPosRot_reverse_last_eq ⟨4, hpos, σ⟩ (3 : Fin 4)
    change patternPosRot (patternPosRot ⟨4, hpos, σ⟩ 4).reverse 4 =
      (patternPosRot ⟨4, hpos, σ⟩ 1).reverse at hi
    rw [patternPosRot_one] at hi; rw [hi, PatternPerm.reverse_reverse]
private lemma selfChainSymmetryOrbit_eq_iff_of_size_four {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 4) :
    selfChainSymmetryOrbit q₁ = selfChainSymmetryOrbit q₂ ↔ q₂ ∈ selfChainSymmetryOrbit q₁ := by
  refine ⟨fun h ↦ h ▸ mem_selfChainSymmetryOrbit.mpr (Or.inl rfl), fun h ↦ ?_⟩
  have hc_comm : ∀ p : PatternPerm,
      (patternPosRot p.complement 4).reverse = (patternPosRot p 4).revComplement := fun p ↦ by
    rw [← patternComplement_patternPosRot, ← PatternPerm.reverse_complement,
      ← PatternPerm.revComplement_def]
  have hrc_comm : ∀ p : PatternPerm,
      (patternPosRot p.complement 4).revComplement = (patternPosRot p 4).reverse := fun p ↦ by
    rw [PatternPerm.revComplement_def, hc_comm, PatternPerm.revComplement_def,
      PatternPerm.complement_complement]
  have h_c : ∀ p : PatternPerm, selfChainSymmetryOrbit p.complement = selfChainSymmetryOrbit p :=
    fun p ↦ by
      ext x; simp only [mem_selfChainSymmetryOrbit, PatternPerm.complement_complement,
        hc_comm, hrc_comm]; tauto
  have h_b : ∀ p : PatternPerm, p.size = 4 →
      selfChainSymmetryOrbit (patternPosRot p 4).reverse = selfChainSymmetryOrbit p :=
    fun p hp ↦ by
      have hinv := rot4_rev_involution hp
      have hrc : (patternPosRot (patternPosRot p 4).reverse 4).revComplement = p.complement := by
        rw [PatternPerm.revComplement_def, hinv]
      ext x; simp only [mem_selfChainSymmetryOrbit, ← PatternPerm.revComplement_def, hinv, hrc]
      tauto
  rcases mem_selfChainSymmetryOrbit.mp h with rfl | rfl | rfl | rfl
  · rfl
  · exact (h_c q₁).symm
  · exact (h_b q₁ hq₁).symm
  · rw [PatternPerm.revComplement_def, h_c, h_b q₁ hq₁]
private abbrev scRel (r x : PatternPerm) : Prop :=
  x = r.complement ∨ x = (patternPosRot r 4).reverse ∨ x = (patternPosRot r 4).revComplement
private lemma scMem4 {r a b c q : PatternPerm} (ha : scRel r a) (hb : scRel r b) (hc : scRel r c)
    (hq : q = r ∨ q = a ∨ q = b ∨ q = c) : q ∈ selfChainSymmetryOrbit r := by
  rcases hq with rfl | rfl | rfl | rfl
  exacts [mem_selfChainSymmetryOrbit.mpr (Or.inl rfl), mem_selfChainSymmetryOrbit.mpr (Or.inr ha),
    mem_selfChainSymmetryOrbit.mpr (Or.inr hb), mem_selfChainSymmetryOrbit.mpr (Or.inr hc)]
private lemma scMem0 {q} (h : q = pat1234 ∨ q = pat2341 ∨ q = pat4321 ∨ q = pat3214) :
    q ∈ selfChainSymmetryOrbit pat1234 :=
  scMem4 (Or.inr (Or.inr (by decide))) (Or.inl (by decide)) (Or.inr (Or.inl (by decide))) h
private lemma scMem1 {q} (h : q = pat1432 ∨ q = pat2143 ∨ q = pat3412 ∨ q = pat4123) :
    q ∈ selfChainSymmetryOrbit pat1432 :=
  scMem4 (Or.inr (Or.inr (by decide))) (Or.inr (Or.inl (by decide))) (Or.inl (by decide)) h
private lemma scMem2 {q} (h : q = pat1243 ∨ q = pat4312 ∨ q = pat1342 ∨ q = pat4213) :
    q ∈ selfChainSymmetryOrbit pat1243 :=
  scMem4 (Or.inl (by decide)) (Or.inr (Or.inr (by decide))) (Or.inr (Or.inl (by decide))) h
private lemma scMem3 {q} (h : q = pat2431 ∨ q = pat3124 ∨ q = pat3421 ∨ q = pat2134) :
    q ∈ selfChainSymmetryOrbit pat2431 :=
  scMem4 (Or.inl (by decide)) (Or.inr (Or.inl (by decide))) (Or.inr (Or.inr (by decide))) h
private lemma scMem4' {q} (h : q = pat1324 ∨ q = pat3241 ∨ q = pat4231 ∨ q = pat2314) :
    q ∈ selfChainSymmetryOrbit pat1324 :=
  scMem4 (Or.inr (Or.inr (by decide))) (Or.inl (by decide)) (Or.inr (Or.inl (by decide))) h
private lemma scMem5 {q} (h : q = pat1423 ∨ q = pat3142 ∨ q = pat2413 ∨ q = pat4132) :
    q ∈ selfChainSymmetryOrbit pat1423 :=
  scMem4 (Or.inr (Or.inr (by decide))) (Or.inr (Or.inl (by decide))) (Or.inl (by decide)) h
private lemma selfChain_orbit_cards_helper {r r₂ r₃ r₄ q : PatternPerm}
    {f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → Bool}
    (hr : r.size = 4) (hrot2 : patternPosRot r 2 = r₂)
    (hrot3 : patternPosRot r 3 = r₃) (hrot4 : patternPosRot r 4 = r₄)
    (hf₁ : QuadSpec r f₁) (hf₂ : QuadSpec r₂ f₂) (hf₃ : QuadSpec r₃ f₃) (hf₄ : QuadSpec r₄ f₄)
    (hq : q ∈ selfChainSymmetryOrbit r) {c4 c5 c6 c7 : ℕ}
    (h456 : ch4456 f₁ f₂ f₃ f₄ = (c4, c5, c6)) (h7 : countChain4Fast 7 f₁ f₂ f₃ f₄ = c7) :
    posRotSelfChainCards4567 q = (c4, c5, c6, c7) := by
  have hrep : ∀ n, 3 ≤ n → (posRotSelfChainFinset n r).card = countChain4Fast n f₁ f₂ f₃ f₄ :=
    fun n hn ↦ by
      rw [posRotSelfChainFinset_of_size_four n hr, hrot2, hrot3, hrot4,
        countChain4Fast_eq_card hn hf₁ hf₂ hf₃ hf₄]
  simp only [ch4456, Prod.mk.injEq] at h456; rcases h456 with ⟨e4, e5, e6⟩
  simp only [posRotSelfChainCards4567, card_posRotSelfChainFinset_eq_of_mem_orbit _ hr hq,
    hrep 4 (by decide), hrep 5 (by decide), hrep 6 (by decide), hrep 7 (by decide), e4, e5, e6, h7]

/-- Counts `|S_n^{(4)}(q : ... : q^{(4)})|` (`n = 4..7`) for `q ∈ {1234, 2341, 4321, 3214}`. -/
theorem card_posRotSelfChainFinset_orbit_pat1234 {q : PatternPerm}
    (hq : q = pat1234 ∨ q = pat2341 ∨ q = pat4321 ∨ q = pat3214) :
    posRotSelfChainCards4567 q = (23, 94, 369, 1327) :=
  selfChain_orbit_cards_helper rfl (by decide) (by decide) (by decide) qs1234 qs2341 qs3412 qs4123
    (scMem0 hq) raw_ch4_1234_456 raw_ch4_1234_7
/-- Counts `|S_n^{(4)}(q : ... : q^{(4)})|` (`n = 4..7`) for `q ∈ {1432, 2143, 3412, 4123}`. -/
theorem card_posRotSelfChainFinset_orbit_pat1432 {q : PatternPerm}
    (hq : q = pat1432 ∨ q = pat2143 ∨ q = pat3412 ∨ q = pat4123) :
    posRotSelfChainCards4567 q = (23, 95, 386, 1446) :=
  selfChain_orbit_cards_helper rfl (by decide) (by decide) (by decide) qs1432 qs4321 qs3214 qs2143
    (scMem1 hq) raw_ch4_1432_456 raw_ch4_1432_7
/-- Counts `|S_n^{(4)}(q : ... : q^{(4)})|` (`n = 4..7`) for `q ∈ {1243, 4312, 1342, 4213}`. -/
theorem card_posRotSelfChainFinset_orbit_pat1243 {q : PatternPerm}
    (hq : q = pat1243 ∨ q = pat4312 ∨ q = pat1342 ∨ q = pat4213) :
    posRotSelfChainCards4567 q = (23, 94, 363, 1239) :=
  selfChain_orbit_cards_helper rfl (by decide) (by decide) (by decide) qs1243 qs2431 qs4312 qs3124
    (scMem2 hq) raw_ch4_1243_456 raw_ch4_1243_7
/-- Counts `|S_n^{(4)}(q : ... : q^{(4)})|` (`n = 4..7`) for `q ∈ {2431, 3124, 3421, 2134}`. -/
theorem card_posRotSelfChainFinset_orbit_pat2431 {q : PatternPerm}
    (hq : q = pat2431 ∨ q = pat3124 ∨ q = pat3421 ∨ q = pat2134) :
    posRotSelfChainCards4567 q = (23, 94, 361, 1209) :=
  selfChain_orbit_cards_helper rfl (by decide) (by decide) (by decide) qs2431 qs4312 qs3124 qs1243
    (scMem3 hq) raw_ch4_2431_456 raw_ch4_2431_7
/-- Counts `|S_n^{(4)}(q : ... : q^{(4)})|` (`n = 4..7`) for `q ∈ {1324, 3241, 4231, 2314}`. -/
theorem card_posRotSelfChainFinset_orbit_pat1324 {q : PatternPerm}
    (hq : q = pat1324 ∨ q = pat3241 ∨ q = pat4231 ∨ q = pat2314) :
    posRotSelfChainCards4567 q = (23, 94, 370, 1352) :=
  selfChain_orbit_cards_helper rfl (by decide) (by decide) (by decide) qs1324 qs3241 qs2413 qs4132
    (scMem4' hq) raw_ch4_1324_456 raw_ch4_1324_7
/-- Counts `|S_n^{(4)}(q : ... : q^{(4)})|` (`n = 4..7`) for `q ∈ {1423, 3142, 2413, 4132}`. -/
theorem card_posRotSelfChainFinset_orbit_pat1423 {q : PatternPerm}
    (hq : q = pat1423 ∨ q = pat3142 ∨ q = pat2413 ∨ q = pat4132) :
    posRotSelfChainCards4567 q = (23, 94, 370, 1357) :=
  selfChain_orbit_cards_helper rfl (by decide) (by decide) (by decide) qs1423 qs4231 qs2314 qs3142
    (scMem5 hq) raw_ch4_1423_456 raw_ch4_1423_7

private def selfChainRep : Fin 6 → PatternPerm :=
  ![pat1234, pat1432, pat1243, pat2431, pat1324, pat1423]
private def selfChainVal7 : Fin 6 → ℕ := ![1327, 1446, 1239, 1209, 1352, 1357]
private lemma selfChainVal7_injective : Function.Injective selfChainVal7 := by decide
private lemma selfChainRep_size (i : Fin 6) : (selfChainRep i).size = 4 := by fin_cases i <;> rfl
private lemma extrChain4 {a b c d a' b' c' d' : ℕ} (h : (a, b, c, d) = (a', b', c', d')) :
    d = d' := by simp only [Prod.mk.injEq] at h; exact h.2.2.2
private lemma selfChainRep_card7 (i : Fin 6) :
    (posRotSelfChainFinset 7 (selfChainRep i)).card = selfChainVal7 i := by
  fin_cases i
  exacts [extrChain4 (card_posRotSelfChainFinset_orbit_pat1234 (Or.inl rfl)),
    extrChain4 (card_posRotSelfChainFinset_orbit_pat1432 (Or.inl rfl)),
    extrChain4 (card_posRotSelfChainFinset_orbit_pat1243 (Or.inl rfl)),
    extrChain4 (card_posRotSelfChainFinset_orbit_pat2431 (Or.inl rfl)),
    extrChain4 (card_posRotSelfChainFinset_orbit_pat1324 (Or.inl rfl)),
    extrChain4 (card_posRotSelfChainFinset_orbit_pat1423 (Or.inl rfl))]
private lemma mkSc {q : PatternPerm} (i : Fin 6)
    (h : q ∈ selfChainSymmetryOrbit (selfChainRep i)) :
    ∃ j : Fin 6, selfChainSymmetryOrbit q = selfChainSymmetryOrbit (selfChainRep j) :=
  ⟨i, ((selfChainSymmetryOrbit_eq_iff_of_size_four (selfChainRep_size i)).mpr h).symm⟩
private lemma exists_selfChainRep_orbit {q : PatternPerm} (hq : q.size = 4) :
    ∃ i : Fin 6, selfChainSymmetryOrbit q = selfChainSymmetryOrbit (selfChainRep i) := by
  rcases eq_of_size_eq_four hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [mkSc 0 (scMem0 (Or.inl rfl)), mkSc 2 (scMem2 (Or.inl rfl)),
    mkSc 4 (scMem4' (Or.inl rfl)), mkSc 2 (scMem2 (Or.inr (Or.inr (Or.inl rfl)))),
    mkSc 5 (scMem5 (Or.inl rfl)), mkSc 1 (scMem1 (Or.inl rfl)),
    mkSc 3 (scMem3 (Or.inr (Or.inr (Or.inr rfl)))), mkSc 1 (scMem1 (Or.inr (Or.inl rfl))),
    mkSc 4 (scMem4' (Or.inr (Or.inr (Or.inr rfl)))), mkSc 0 (scMem0 (Or.inr (Or.inl rfl))),
    mkSc 5 (scMem5 (Or.inr (Or.inr (Or.inl rfl)))), mkSc 3 (scMem3 (Or.inl rfl)),
    mkSc 3 (scMem3 (Or.inr (Or.inl rfl))), mkSc 5 (scMem5 (Or.inr (Or.inl rfl))),
    mkSc 0 (scMem0 (Or.inr (Or.inr (Or.inr rfl)))), mkSc 4 (scMem4' (Or.inr (Or.inl rfl))),
    mkSc 1 (scMem1 (Or.inr (Or.inr (Or.inl rfl)))), mkSc 3 (scMem3 (Or.inr (Or.inr (Or.inl rfl)))),
    mkSc 1 (scMem1 (Or.inr (Or.inr (Or.inr rfl)))), mkSc 5 (scMem5 (Or.inr (Or.inr (Or.inr rfl)))),
    mkSc 2 (scMem2 (Or.inr (Or.inr (Or.inr rfl)))), mkSc 4 (scMem4' (Or.inr (Or.inr (Or.inl rfl)))),
    mkSc 2 (scMem2 (Or.inr (Or.inl rfl))), mkSc 0 (scMem0 (Or.inr (Or.inr (Or.inl rfl))))]

/-- Wilf-equivalence for rotational 4-chains on `S_4` is determined by complements and reverses. -/
theorem posRotSelfChain_wilfEquiv_iff_of_size_four {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 4) (hq₂ : q₂.size = 4) :
    (∀ n, 4 ≤ n → (posRotSelfChainFinset n q₁).card = (posRotSelfChainFinset n q₂).card) ↔
      (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = (patternPosRot q₁ 4).reverse ∨
        q₂ = (patternPosRot q₁ 4).revComplement) := by
  rw [← mem_selfChainSymmetryOrbit, ← selfChainSymmetryOrbit_eq_iff_of_size_four hq₁]
  refine ⟨fun h ↦ ?_, fun h n _ ↦ (card_posRotSelfChainFinset_eq_of_mem_orbit n hq₁
    ((selfChainSymmetryOrbit_eq_iff_of_size_four hq₁).mp h)).symm⟩
  obtain ⟨i₁, horb₁⟩ := exists_selfChainRep_orbit hq₁
  obtain ⟨i₂, horb₂⟩ := exists_selfChainRep_orbit hq₂
  have hc₁ := (card_posRotSelfChainFinset_eq_of_mem_orbit 7 (selfChainRep_size i₁)
    ((selfChainSymmetryOrbit_eq_iff_of_size_four (selfChainRep_size i₁)).mp horb₁.symm)).trans
    (selfChainRep_card7 i₁)
  have hc₂ := (card_posRotSelfChainFinset_eq_of_mem_orbit 7 (selfChainRep_size i₂)
    ((selfChainSymmetryOrbit_eq_iff_of_size_four (selfChainRep_size i₂)).mp horb₂.symm)).trans
    (selfChainRep_card7 i₂)
  exact horb₁.trans (selfChainVal7_injective (hc₁.symm.trans ((h 7 (by decide)).trans hc₂)) ▸
    horb₂.symm)

/-- Explicit finset of the `6` rotational 4-chain Wilf-equivalence classes on `S_4`. -/
def selfChainWilfClasses : Finset (Finset PatternPerm) :=
  patternsOfSizeFour.image selfChainSymmetryOrbit
theorem selfChainWilfClasses_def :
    selfChainWilfClasses = patternsOfSizeFour.image selfChainSymmetryOrbit := rfl
/-- There are `6` rotational 4-chain symmetry orbits on `patternsOfSizeFour`. -/
@[simp, grind =] theorem card_selfChainWilfClasses : selfChainWilfClasses.card = 6 := by
  have heq : selfChainWilfClasses =
      (Finset.univ : Finset (Fin 6)).image (fun i ↦ selfChainSymmetryOrbit (selfChainRep i)) := by
    ext C; simp only [selfChainWilfClasses, Finset.mem_image, mem_patternsOfSizeFour,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨q, hq, hC⟩ ↦ ?_, fun ⟨i, hC⟩ ↦ ⟨selfChainRep i, selfChainRep_size i, hC⟩⟩
    obtain ⟨i, hi⟩ := exists_selfChainRep_orbit hq; exact ⟨i, hi.symm.trans hC⟩
  have hinj : Function.Injective (fun i : Fin 6 ↦ selfChainSymmetryOrbit (selfChainRep i)) :=
    fun i j hij ↦ selfChainVal7_injective <| (selfChainRep_card7 i).symm.trans <|
      (card_posRotSelfChainFinset_eq_of_mem_orbit 7 (selfChainRep_size j)
        ((selfChainSymmetryOrbit_eq_iff_of_size_four (selfChainRep_size j)).mp hij.symm)).trans
        (selfChainRep_card7 j)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
/-- Wilf-equivalence setoid on `{q : PatternPerm // q.size = 4}` for rotational 4-chains. -/
def posRotSelfChainWilfSetoid : Setoid {q : PatternPerm // q.size = 4} where
  r q₁ q₂ := ∀ n, 4 ≤ n →
    (posRotSelfChainFinset n q₁.1).card = (posRotSelfChainFinset n q₂.1).card
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h n hn ↦ (h n hn).symm,
    fun h₁ h₂ n hn ↦ (h₁ n hn).trans (h₂ n hn)⟩
private def selfChainOrbSubMap (q : {q : PatternPerm // q.size = 4}) :
    {C : Finset PatternPerm // C ∈ selfChainWilfClasses} :=
  ⟨selfChainSymmetryOrbit q.1, Finset.mem_image.mpr ⟨q.1, mem_patternsOfSizeFour.mpr q.2, rfl⟩⟩
private lemma selfChainOrbSubMap_surjective : Function.Surjective selfChainOrbSubMap :=
  fun ⟨_, hC⟩ ↦ let ⟨q, hq, h⟩ := Finset.mem_image.mp hC
    ⟨⟨q, mem_patternsOfSizeFour.mp hq⟩, Subtype.ext h⟩
/-- Rotational 4-chains form `6` Wilf-equivalence classes on `{q : PatternPerm // q.size = 4}`. -/
theorem card_quotient_posRotSelfChainWilfSetoid :
    Nat.card (Quotient posRotSelfChainWilfSetoid) = 6 := by
  let f : Quotient posRotSelfChainWilfSetoid →
      {C : Finset PatternPerm // C ∈ selfChainWilfClasses} :=
    Quotient.lift selfChainOrbSubMap fun q₁ q₂ h ↦ Subtype.ext <|
      (selfChainSymmetryOrbit_eq_iff_of_size_four q₁.2).mpr <|
        mem_selfChainSymmetryOrbit.mpr ((posRotSelfChain_wilfEquiv_iff_of_size_four q₁.2 q₂.2).mp h)
  have hf_inj : Function.Injective f := Quotient.ind₂ fun q₁ q₂ h ↦ Quotient.sound <|
    (posRotSelfChain_wilfEquiv_iff_of_size_four q₁.2 q₂.2).mpr <| mem_selfChainSymmetryOrbit.mp <|
      (selfChainSymmetryOrbit_eq_iff_of_size_four q₁.2).mp (congrArg Subtype.val h)
  have hf_surj : Function.Surjective f := fun y ↦
    let ⟨q, hq⟩ := selfChainOrbSubMap_surjective y; ⟨⟦q⟧, hq⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_finsetCard,
    card_selfChainWilfClasses]

end SelfChainLengthFourWilf
end Papers.arxiv_2607_20750
end
