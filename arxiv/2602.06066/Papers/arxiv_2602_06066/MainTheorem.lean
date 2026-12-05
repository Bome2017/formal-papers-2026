module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhav Dhiman, Rohan Pandey,
   "Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz
   Maps", arXiv:2602.06066 (v2), https://arxiv.org/abs/2602.06066. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06066.BuchiCobham
public import Papers.arxiv_2602_06066.CollatzTrajectories
public import Papers.arxiv_2602_06066.LogicalExtraction

/-!
# Main Non-Definability Theorem for Generalized Collatz Reachability in Büchi Arithmetic

This module formalizes Section 7 (Theorem 2 and its corollaries) of Madhav Dhiman and
Rohan Pandey, *"Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized
Collatz Maps"* (`arXiv:2602.06066v2`).

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and without depending on the Collatz
conjecture.

## Main results

* `Papers.«arxiv-2602.06066».extractionSet_eq_powersOfTwo`: the extracted predicate defines the
  exact set `powersOfTwo = {2 ^ k | k ∈ ℕ}` whenever `3 ≤ q`, `1 ≤ d`, and `q + d = 2 ^ s`
  (Claims (a) and (b) of Theorem 2).
* `Papers.«arxiv-2602.06066».not_isPRecognizable_reachabilitySet_of_mulIndep` and
  `Papers.«arxiv-2602.06066».not_isPRecognizable_reachabilitySet`: non-recognizability of
  `reachabilitySet q d` by finite automata in any base `b ≥ 2` multiplicatively independent of `2`,
  and in particular in odd base `q ≥ 3`.
* `Papers.«arxiv-2602.06066».not_definable_buchi_reachabilitySet_of_mulIndep`,
  `Papers.«arxiv-2602.06066».not_definable_buchi_reachabilitySet`, and
  `Papers.«arxiv-2602.06066».not_definable_buchi_reachabilityRel`: non-definability of generalized
  Collatz reachability in `FirstOrder.Language.buchi`.
* `Papers.«arxiv-2602.06066».not_definable_buchiBase_reachabilitySet` and
  `Papers.«arxiv-2602.06066».not_definable_buchiBase_reachabilityRel`: non-definability of
  generalized Collatz reachability in the minimal Büchi structure `⟨ℕ, +, V_q⟩` (Theorem 2).
* `Papers.«arxiv-2602.06066».not_definable_buchi_collatzStep_reachability` and
  `Papers.«arxiv-2602.06066».not_definable_buchiBase_collatzStep_reachability`: specialization to
  the classical Collatz map `Nat.collatzStep` (`T_{3,1}`).
* `Papers.«arxiv-2602.06066».exists_collatzFamily_pair_of_two_le` and
  `Papers.«arxiv-2602.06066».collatzFamily_three_one`: infinite-family non-vacuity for every
  exponent `s ≥ 2` and explicit membership of `(3, 1)`.

## References

* J. R. Büchi, *Weak second-order arithmetic and finite automata*, Z. Math. Logik Grundlag. Math.
  6 (1960), 66–92.
* V. Bruyère, G. Hansel, C. Michaux, R. Villemaire, *Logic and p-recognizable sets of integers*,
  Bull. Belg. Math. Soc. Simon Stevin 1 (1994), 191–238.
* A. Cobham, *On the base-dependence of sets of numbers recognizable by finite automata*,
  Math. Systems Theory 3 (1969), 186–192.
* M. Dhiman, R. Pandey, *Non-Definability of Reachability in Büchi Arithmetic for a Family of
  Generalized Collatz Maps*, `arXiv:2602.06066v2`.
-/

public section

namespace Papers.arxiv_2602_06066

open PaperLib FirstOrder FirstOrder.Language FirstOrder.Buchi

/-! ### Extracted Set Characterization (Theorem 2, Claims (a) and (b)) -/

/-- Under `3 ≤ q`, `1 ≤ d`, and `q + d = 2 ^ s`, the extracted set `extractionSet q d` equals
`powersOfTwo` (Claims (a) and (b) of Theorem 2). -/
theorem extractionSet_eq_powersOfTwo {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) : extractionSet q d = powersOfTwo := by
  ext x
  simp only [mem_extractionSet_iff, extractionPred_iff]
  constructor
  · rintro ⟨hD1, hAll⟩
    by_contra hxnot
    have hx1 : Reachable q d x 1 := ((reachableFloor_iff _ _ _).mp hD1).1
    have hxpos : 0 < x := ((reachable_iff q d x 1).mp hx1).1
    obtain ⟨m, hm_odd, hm_gt, hDm⟩ :=
      exists_odd_gt_one_reachableFloor_of_not_pow_two hq hd hpow hxpos hxnot hx1
    have hm_even : Even m := hAll m hDm (by omega)
    exact (Nat.not_even_iff_odd.mpr hm_odd) hm_even
  · intro hx
    refine ⟨reachableFloor_one_of_mem_powersOfTwo hx, fun u hDu hu1 ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_powersOfTwo_iff.mp hx
    have hxu : Reachable q d (2 ^ k) u := ((reachableFloor_iff _ _ _).mp hDu).1
    exact even_of_reachable_pow_two_ne_one hq hd hpow hxu hu1

/-! ### Main Non-Definability and Non-Recognizability Theorems (Theorem 2) -/

/-- For any base `b ≥ 2` multiplicatively independent of `2` and any parameter set `A : Set ℕ`,
`reachabilitySet q d` is not first-order definable in `buchiStructureNat b` when `3 ≤ q`, `1 ≤ d`,
and `q + d = 2 ^ s`. -/
theorem not_definable_buchi_reachabilitySet_of_mulIndep (A : Set ℕ) {q d b : ℕ} (hq : 3 ≤ q)
    (hd : 1 ≤ d) (hpow : ∃ s : ℕ, q + d = 2 ^ s) (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) :
    ¬ @Set.Definable ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat b)
      (Fin 2) (reachabilitySet q d) := by
  intro hdef
  obtain ⟨s, hs⟩ := hpow
  have hR : @Set.Definable ℕ A Language.buchi (buchiStructureNat b) (Fin 2)
      {v : Fin 2 → ℕ | Reachable q d (v 0) (v 1)} := by
    have hset : ({v : Fin 2 → ℕ | Reachable q d (v 0) (v 1)} : Set (Fin 2 → ℕ)) =
        reachabilitySet q d := by
      ext v
      exact mem_reachabilitySet_iff.symm
    rwa [hset]
  have hS : @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat b) (extractionSet q d) := by
    have hext : extractionSet q d = {x : ℕ | extractionPred (Reachable q d) x} := by
      ext x
      exact mem_extractionSet_iff
    rw [hext]
    exact definable_extraction_of_definable hR
  rw [extractionSet_eq_powersOfTwo hq hd hs] at hS
  exact not_definable_buchi_powersOfTwo_of_mulIndep A hb hind hS

/-- For any base `b ≥ 2` multiplicatively independent of `2`, `reachabilitySet q d` is not
`b`-recognizable when `3 ≤ q`, `1 ≤ d`, and `q + d = 2 ^ s`. -/
theorem not_isPRecognizable_reachabilitySet_of_mulIndep {q d b : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : ∃ s : ℕ, q + d = 2 ^ s) (hb : 2 ≤ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) :
    ¬ Nat.IsPRecognizable b (reachabilitySet q d) := by
  intro hrec
  exact not_definable_buchi_reachabilitySet_of_mulIndep ∅ hq hd hpow hb hind
    ((definable_buchi_iff_isPRecognizable ∅ hb (reachabilitySet q d)).mpr hrec)

/-- For odd `q ≥ 3` and `d ≥ 1` with `q + d = 2 ^ s` (which forces `d` odd), and any parameter
set `A : Set ℕ`, `reachabilitySet q d` is not definable in `buchiStructureNat q`. -/
theorem not_definable_buchi_reachabilitySet (A : Set ℕ) {q d : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (hd : 1 ≤ d) (hpow : ∃ s : ℕ, q + d = 2 ^ s) :
    ¬ @Set.Definable ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat q)
      (Fin 2) (reachabilitySet q d) :=
  not_definable_buchi_reachabilitySet_of_mulIndep A hq hd hpow (by omega)
    (mulIndep_two_of_odd hq hq_odd)

/-- For odd `q ≥ 3` and `d ≥ 1` with `q + d = 2 ^ s`, `reachabilitySet q d` is not
`q`-recognizable by any finite automaton. -/
theorem not_isPRecognizable_reachabilitySet {q d : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q) (hd : 1 ≤ d)
    (hpow : ∃ s : ℕ, q + d = 2 ^ s) :
    ¬ Nat.IsPRecognizable q (reachabilitySet q d) := by
  intro hrec
  exact not_definable_buchi_reachabilitySet ∅ hq hq_odd hd hpow
    ((definable_buchi_iff_isPRecognizable ∅ (by omega) (reachabilitySet q d)).mpr hrec)

private lemma setOf_reachabilityRel_eq (q d : ℕ) :
    ({v : Fin 2 → ℕ | (v 0, v 1) ∈ reachabilityRel q d} : Set (Fin 2 → ℕ)) =
      reachabilitySet q d := by
  ext v
  exact mem_reachabilityRel_iff.trans mem_reachabilitySet_iff.symm

/-- For odd `q ≥ 3` and `d ≥ 1` with `q + d = 2 ^ s`, and any parameter set `A : Set ℕ`,
the binary reachability relation `reachabilityRel q d` is not definable in
`buchiStructureNat q`. -/
theorem not_definable_buchi_reachabilityRel (A : Set ℕ) {q d : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q)
    (hd : 1 ≤ d) (hpow : ∃ s : ℕ, q + d = 2 ^ s) :
    ¬ @Set.Definable₂ ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat q)
      (reachabilityRel q d) := by
  intro hdef
  change @Set.Definable ℕ A Language.buchi (buchiStructureNat q) (Fin 2)
    {v : Fin 2 → ℕ | (v 0, v 1) ∈ reachabilityRel q d} at hdef
  rw [setOf_reachabilityRel_eq] at hdef
  exact not_definable_buchi_reachabilitySet A hq hq_odd hd hpow hdef

/-- For odd `q ≥ 3` and `d ≥ 1` with `q + d = 2 ^ s`, and any parameter set `A : Set ℕ`,
`reachabilitySet q d` is not definable in the minimal Büchi structure `buchiBaseStructureNat q`
(`BA_q`). -/
theorem not_definable_buchiBase_reachabilitySet (A : Set ℕ) {q d : ℕ} (hq : 3 ≤ q)
    (hq_odd : Odd q) (hd : 1 ≤ d) (hpow : ∃ s : ℕ, q + d = 2 ^ s) :
    ¬ @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (Fin 2)
      (reachabilitySet q d) := by
  intro hdef
  let _ := buchiBaseStructureNat q
  let _ := buchiStructureNat q
  have _ := isExpansionOn_buchiBaseToBuchi q
  exact not_definable_buchi_reachabilitySet A hq hq_odd hd hpow
    (Set.Definable.map_expansion (L := buchiBaseLanguage) (L' := Language.buchi) hdef
      buchiBaseToBuchi)

/-- **Main Theorem** (Theorem 2): for odd `q ≥ 3` and `d ≥ 1` with `q + d = 2 ^ s` (which forces
`d` odd), and any parameter set `A : Set ℕ`, the generalized Collatz reachability relation
`reachabilityRel q d` is not first-order definable in the minimal base-`q` Büchi arithmetic
`⟨ℕ, +, V_q⟩`. -/
theorem not_definable_buchiBase_reachabilityRel (A : Set ℕ) {q d : ℕ} (hq : 3 ≤ q)
    (hq_odd : Odd q) (hd : 1 ≤ d) (hpow : ∃ s : ℕ, q + d = 2 ^ s) :
    ¬ @Set.Definable₂ ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (reachabilityRel q d) := by
  intro hdef
  change @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (Fin 2)
    {v : Fin 2 → ℕ | (v 0, v 1) ∈ reachabilityRel q d} at hdef
  rw [setOf_reachabilityRel_eq] at hdef
  exact not_definable_buchiBase_reachabilitySet A hq hq_odd hd hpow hdef

/-! ### Classical Collatz Instantiation (`T_{3,1}`) and Infinite Family Non-Vacuity -/

/-- Infinite-family non-vacuity: for every exponent `s ≥ 2`, there exist odd integers `q ≥ 3`
and `d ≥ 1` with `q + d = 2 ^ s`. -/
theorem exists_collatzFamily_pair_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    ∃ q d : ℕ, 3 ≤ q ∧ Odd q ∧ 1 ≤ d ∧ Odd d ∧ q + d = 2 ^ s := by
  have hpow4 : 4 ≤ 2 ^ s := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hs1 : s = (s - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hpow_succ : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [hs1, pow_succ']
  have hpos : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  refine ⟨2 ^ s - 1, 1, by omega, ⟨2 ^ (s - 1) - 1, by omega⟩, le_rfl, by decide, by omega⟩

/-- Concrete membership witness: `(q, d) = (3, 1)` satisfies the generalized Collatz family
hypotheses at `s = 2`. -/
theorem collatzFamily_three_one :
    3 ≤ (3 : ℕ) ∧ Odd (3 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ Odd (1 : ℕ) ∧ (3 : ℕ) + 1 = 2 ^ 2 := by
  decide

private lemma collatzStep_reachabilityRel_eq :
    ({p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ∃ k : ℕ, Nat.collatzStep^[k] p.1 = p.2} :
      Set (ℕ × ℕ)) = reachabilityRel 3 1 := by
  ext p
  simp only [Set.mem_ofPred_eq, mem_reachabilityRel_iff, reachable_iff, collatzGen_three_one]

/-- The reachability relation of the classical Collatz map `Nat.collatzStep` (`T_{3,1}`) is not
first-order definable in `buchiStructureNat 3` over any parameter set `A : Set ℕ`. -/
theorem not_definable_buchi_collatzStep_reachability (A : Set ℕ) :
    ¬ @Set.Definable₂ ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat 3)
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ∃ k : ℕ, Nat.collatzStep^[k] p.1 = p.2} := by
  rw [collatzStep_reachabilityRel_eq]
  have h := collatzFamily_three_one
  exact not_definable_buchi_reachabilityRel A h.1 h.2.1 h.2.2.1 ⟨2, h.2.2.2.2⟩

/-- The reachability relation of the classical Collatz map `Nat.collatzStep` (`T_{3,1}`) is not
first-order definable in the minimal Büchi structure `buchiBaseStructureNat 3` (`BA_3`) over any
parameter set `A : Set ℕ`. -/
theorem not_definable_buchiBase_collatzStep_reachability (A : Set ℕ) :
    ¬ @Set.Definable₂ ℕ A buchiBaseLanguage (buchiBaseStructureNat 3)
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ∃ k : ℕ, Nat.collatzStep^[k] p.1 = p.2} := by
  rw [collatzStep_reachabilityRel_eq]
  have h := collatzFamily_three_one
  exact not_definable_buchiBase_reachabilityRel A h.1 h.2.1 h.2.2.1 ⟨2, h.2.2.2.2⟩

end Papers.arxiv_2602_06066
