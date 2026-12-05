module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.WordVarieties
public import Papers.arxiv_2609_14349.ConstantRemoval
public import Papers.arxiv_2609_14349.Completeness

/-!
# Main Theorems: Finite Identity Bases for Flat Semirings of Linear Words

This module combines the expanded-signature completeness theorem (`Completeness.lean`), constant
elimination (`ConstantRemoval.lean`), and the subdirect variety classification
(`WordVarieties.lean`) to establish the main results of Aifa Wang and Lili Wang (`arXiv:2609.14349`)
in the binary semiring signature `(+, *)` (`FirstOrder.Language.addIdempSemiring`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isBasisFor_binBasisFin`, `isBasisFor_binBasisInf`, `isFinitelyBased_intervalFin`,
  `isFinitelyBased_intervalInf`: Proposition 6.1 (`\label{prop:constant}`), finite identity bases
  for `A_m` (`m ≥ 1`) and `A_∞` in `(+, *)`.
- `isBasisFor_flatWordSemiring_of_bddAbove`, `isBasisFor_flatWordSemiring_of_not_bddAbove`,
  `isFinitelyBased_flatWordSemiring_of_forall_isLinearWord`, `flatWordSemiring_linear_summary`:
  Theorem 1.1 (`\label{thm:main}`) and Equation (1.2) (`\label{eq:classification}`), showing that
  `S(W)` is finitely based in `(+, *)` for every nonempty set `W` of nonempty linear words, with
  explicit finite identity bases in both the bounded and unbounded word-length regimes.
- `flatWordSemiring_four_distinct_counterexample`: Corollary 6.3 (`\label{cor:counterexample}`),
  showing that `S(abcd)` for pairwise distinct `a, b, c, d` is an 11-element noncommutative
  finitely based flat semiring.
- `strictMono_varietyClosed_intervalSemiringFin_and_finitelyBased`,
  `strictMono_varietyClosed_ulift_intervalSemiringFin_and_finitelyBased`: Corollary 6.4, showing
  that `(Var(A_m))_{m ≥ 1}` forms a strictly increasing chain of finitely based varieties whose
  join `Var(A_∞)` is also finitely based.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`, Sections 1 and 6):
- `\label{prop:constant}` (Proposition 6.1): `isBasisFor_binBasisFin`, `isBasisFor_binBasisInf`,
  `isFinitelyBased_intervalFin`, `isFinitelyBased_intervalInf`.
- `\label{thm:main}` (Theorem 1.1) and `\label{eq:classification}` (Equation 1.2):
  `isBasisFor_flatWordSemiring_of_bddAbove`, `isBasisFor_flatWordSemiring_of_not_bddAbove`,
  `isFinitelyBased_flatWordSemiring_of_forall_isLinearWord`, `flatWordSemiring_linear_summary`.
- `\label{cor:counterexample}` (Corollary 6.3): `flatWordSemiring_four_distinct_counterexample`.
- Corollary 6.4 (lines 386–388): `strictMono_varietyClosed_intervalSemiringFin_and_finitelyBased`,
  `strictMono_varietyClosed_ulift_intervalSemiringFin_and_finitelyBased`.
-/

public section

namespace Papers.arxiv_2609_14349

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Finite Identity Bases for `A_m` and `A_∞` in `(+, *)` (Proposition 6.1) -/

section BinaryBases

/-- `binBasisFin m` is an equational basis for `IntervalSemiringFin m` (`1 ≤ m`) in the binary
signature `(+, *)` (`addIdempSemiring`). -/
theorem isBasisFor_binBasisFin {m : ℕ} (hm : 1 ≤ m) :
    IsBasisFor (binBasisFin m : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring (IntervalSemiringFin m)) :=
  isBasisFor_binBasisFin_of_isBasisFor hm (isBasisFor_basisFin_intervalFin hm)

/-- `binBasisInf` is an equational basis for `IntervalSemiringInf` in the binary signature
`(+, *)` (`addIdempSemiring`). -/
theorem isBasisFor_binBasisInf :
    IsBasisFor (binBasisInf : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring IntervalSemiringInf) :=
  isBasisFor_binBasisInf_of_isBasisFor isBasisFor_basisInf_intervalInf

/-- `IntervalSemiringFin m` (`A_m`) is finitely based in `(+, *)` for every `m ≥ 1`
(`\label{prop:constant}`). -/
theorem isFinitelyBased_intervalFin {m : ℕ} (hm : 1 ≤ m) :
    IsFinitelyBased addIdempSemiring (IntervalSemiringFin m) :=
  ⟨binBasisFin m, isBasisFor_binBasisFin hm⟩

/-- `IntervalSemiringInf` (`A_∞`) is finitely based in `(+, *)` (`\label{prop:constant}`). -/
theorem isFinitelyBased_intervalInf :
    IsFinitelyBased addIdempSemiring IntervalSemiringInf :=
  ⟨binBasisInf, isBasisFor_binBasisInf⟩

end BinaryBases

/-! ### 2. Finite Basability and Classification for `S(W)` (Theorem 1.1 & Equation 1.2) -/

section MainTheorem

/-- In the bounded linear-word regime, `binBasisFin (sSup (FreeSemigroup.length '' W))` is an
explicit finite identity basis for `FlatWordSemiring W` (`S(W)`) in `(+, *)`. -/
theorem isBasisFor_flatWordSemiring_of_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w)
    (hbdd : BddAbove (FreeSemigroup.length '' W)) :
    IsBasisFor (binBasisFin (sSup (FreeSemigroup.length '' W)) : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring (FlatWordSemiring W)) := by
  rw [finEqTheory_flatWordSemiring_of_bddAbove hW hlin hbdd]
  exact isBasisFor_binBasisFin (one_le_sSup_length_of_bddAbove hW hbdd)

/-- In the unbounded linear-word regime, `binBasisInf` is an explicit finite identity basis for
`FlatWordSemiring W` (`S(W)`) in `(+, *)`. -/
theorem isBasisFor_flatWordSemiring_of_not_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hlin : ∀ w ∈ W, IsLinearWord w) (hunbdd : ¬ BddAbove (FreeSemigroup.length '' W)) :
    IsBasisFor (binBasisInf : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring (FlatWordSemiring W)) := by
  rw [finEqTheory_flatWordSemiring_of_not_bddAbove hlin hunbdd]
  exact isBasisFor_binBasisInf

/-- **Theorem 1.1 (`\label{thm:main}`)**: For every nonempty set `W` of nonempty linear words,
the flat word semiring `S(W)` (`FlatWordSemiring W`) is finitely based in the binary signature
`(+, *)` (`addIdempSemiring`). -/
theorem isFinitelyBased_flatWordSemiring_of_forall_isLinearWord {α : Type u}
    {W : Set (FreeSemigroup α)} (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w) :
    IsFinitelyBased addIdempSemiring (FlatWordSemiring W) := by
  by_cases hbdd : BddAbove (FreeSemigroup.length '' W)
  · exact ⟨binBasisFin (sSup (FreeSemigroup.length '' W)),
      isBasisFor_flatWordSemiring_of_bddAbove hW hlin hbdd⟩
  · exact ⟨binBasisInf, isBasisFor_flatWordSemiring_of_not_bddAbove hlin hbdd⟩

/-- Combined statement of Theorem 1.1 (`\label{thm:main}`), Equation (1.2)
(`\label{eq:classification}`), and explicit finite bases for `S(W)` when every word in `W` is
linear. -/
theorem flatWordSemiring_linear_summary {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w) :
    IsFinitelyBased addIdempSemiring (FlatWordSemiring W) ∧
    (BddAbove (FreeSemigroup.length '' W) →
      AddIdempSemiring.variety (FlatWordSemiring W) = AddIdempSemiring.variety
        (ULift.{u} (IntervalSemiringFin (sSup (FreeSemigroup.length '' W)))) ∧
      IsBasisFor
        (binBasisFin (sSup (FreeSemigroup.length '' W)) : Set addIdempSemiring.FinEquation)
        (finEqTheory addIdempSemiring (FlatWordSemiring W))) ∧
    (¬ BddAbove (FreeSemigroup.length '' W) →
      AddIdempSemiring.variety (FlatWordSemiring W) =
        AddIdempSemiring.variety (ULift.{u} IntervalSemiringInf) ∧
      IsBasisFor (binBasisInf : Set addIdempSemiring.FinEquation)
        (finEqTheory addIdempSemiring (FlatWordSemiring W))) :=
  ⟨isFinitelyBased_flatWordSemiring_of_forall_isLinearWord hW hlin,
   fun hbdd ↦ ⟨variety_flatWordSemiring_of_bddAbove hW hlin hbdd,
     isBasisFor_flatWordSemiring_of_bddAbove hW hlin hbdd⟩,
   fun hunbdd ↦ ⟨variety_flatWordSemiring_of_not_bddAbove hlin hunbdd,
     isBasisFor_flatWordSemiring_of_not_bddAbove hlin hunbdd⟩⟩

end MainTheorem

/-! ### 3. Counterexample `S(abcd)` and Strictly Increasing Chain (Corollaries 6.3–6.4) -/

section Corollaries

private lemma not_infix_rev_pair {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s t : List α) :
    s ++ [b, a] ++ t ≠ [a, b, c, d] := by
  intro heq
  rcases s with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, s'⟩⟩⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact hab heq.1.symm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    exact hac heq.2.2.1
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    exact hbc heq.2.2.1
  · have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

/-- **Corollary 6.3 (`\label{cor:counterexample}`)**: For any pairwise distinct letters
`a, b, c, d`, the flat word semiring `S(abcd)` has length-4 generator `abcd`, cardinality `11`,
is flat and noncommutative (`ab ≠ ba`), and is finitely based in `(+, *)`. -/
theorem flatWordSemiring_four_distinct_counterexample {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let w : FreeSemigroup α :=
      FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of c * FreeSemigroup.of d
    let W : Set (FreeSemigroup α) := {w}
    w.length = 4 ∧
    ¬ (∀ u ∈ W, u.length ≤ 3) ∧
    Nat.card (FlatWordSemiring W) = 11 ∧
    IsFlatSemiring (FlatWordSemiring W) ∧
    (∃ x y : FlatWordSemiring W, x * y ≠ y * x) ∧
    IsFinitelyBased addIdempSemiring (FlatWordSemiring W) := by
  intro w W
  have hlen : w.length = 4 := by
    rw [← FreeSemigroup.length_toList]
    simp [w]
  have hlin : IsLinearWord w := by
    rw [isLinearWord_iff]
    simp [w, List.nodup_cons, hab, hac, had, hbc, hbd, hcd]
  have hcard : Nat.card (FlatWordSemiring W) = 11 := by
    rw [Nat.card_congr (linearWordEquivInterval hlin).toEquiv, hlen,
      Nat.card_eq_fintype_card, card_intervalSemiringFin]
    decide
  let wa : FreeSemigroup α := FreeSemigroup.of a
  let wb : FreeSemigroup α := FreeSemigroup.of b
  have hw_decomp : w = (wa * wb) * (FreeSemigroup.of c * FreeSemigroup.of d) := by
    simp [w, wa, wb, mul_assoc]
  have hab_sub : (wa * wb).IsSubword w := by
    rw [hw_decomp]
    exact FreeSemigroup.IsSubword.left_of_mul _ _
  have ha_mem : wa ∈ wordSubwords W :=
    mem_wordSubwords_iff.mpr ⟨w, Set.mem_singleton w,
      (FreeSemigroup.IsSubword.left_of_mul wa wb).trans hab_sub⟩
  have hb_mem : wb ∈ wordSubwords W :=
    mem_wordSubwords_iff.mpr ⟨w, Set.mem_singleton w,
      (FreeSemigroup.IsSubword.right_of_mul wa wb).trans hab_sub⟩
  have hab_mem : wa * wb ∈ wordSubwords W :=
    mem_wordSubwords_iff.mpr ⟨w, Set.mem_singleton w, hab_sub⟩
  have hba_not : wb * wa ∉ wordSubwords W := by
    intro hmem
    obtain ⟨w', hw', hsub⟩ := mem_wordSubwords_iff.mp hmem
    rw [Set.mem_singleton_iff] at hw'
    subst hw'
    obtain ⟨s, t, hst⟩ := (FreeSemigroup.isSubword_iff (wb * wa) w).mp hsub
    simp only [wa, wb, w, FreeSemigroup.toList_mul, FreeSemigroup.toList_of] at hst
    exact not_infix_rev_pair hab hac hbc s t hst
  have hnoncomm : ∃ x y : FlatWordSemiring W, x * y ≠ y * x := by
    refine ⟨FlatWordSemiring.word wa ha_mem, FlatWordSemiring.word wb hb_mem, ?_⟩
    rw [FlatWordSemiring.mul_word_word_of_mem ha_mem hb_mem hab_mem,
      FlatWordSemiring.mul_word_word_of_notMem hb_mem ha_mem hba_not]
    exact FlatWordSemiring.word_ne_zero (wa * wb) hab_mem
  exact ⟨hlen, fun h ↦ by have := h w (Set.mem_singleton w); omega, hcard,
    FlatWordSemiring.isFlatSemiring (Set.singleton_nonempty w), hnoncomm,
    isFinitelyBased_flatWordSemiring_of_forall_isLinearWord (Set.singleton_nonempty w)
      fun u hu ↦ (Set.mem_singleton_iff.mp hu) ▸ hlin⟩

/-- **Corollary 6.4**: The varieties `Var(A_m)` (`m ≥ 1`) form a strictly increasing chain of
finitely based varieties, and their join `Var(A_∞)` is also finitely based. -/
theorem strictMono_varietyClosed_intervalSemiringFin_and_finitelyBased :
    StrictMono (fun m : {m : ℕ // 1 ≤ m} ↦ varietyClosed (IntervalSemiringFin m.1)) ∧
    (∀ m : ℕ, 1 ≤ m → IsFinitelyBased addIdempSemiring (IntervalSemiringFin m)) ∧
    varietyClosed IntervalSemiringInf =
      ⨆ m : {m : ℕ // 1 ≤ m}, varietyClosed (IntervalSemiringFin m.1) ∧
    IsFinitelyBased addIdempSemiring IntervalSemiringInf :=
  ⟨variety_intervalSemiringFin_strictMono,
   fun _ hm ↦ isFinitelyBased_intervalFin hm,
   varietyClosed_intervalSemiringInf_eq_iSup,
   isFinitelyBased_intervalInf⟩

/-- Universe-lifted version of Corollary 6.4 for `ULift.{u} A_m` and `ULift.{u} A_∞`. -/
theorem strictMono_varietyClosed_ulift_intervalSemiringFin_and_finitelyBased :
    StrictMono (fun m : {m : ℕ // 1 ≤ m} ↦
      varietyClosed (ULift.{u} (IntervalSemiringFin m.1))) ∧
    (∀ m : ℕ, 1 ≤ m → IsFinitelyBased addIdempSemiring (ULift.{u} (IntervalSemiringFin m))) ∧
    varietyClosed (ULift.{u} IntervalSemiringInf) =
      ⨆ m : {m : ℕ // 1 ≤ m}, varietyClosed (ULift.{u} (IntervalSemiringFin m.1)) ∧
    IsFinitelyBased addIdempSemiring (ULift.{u} IntervalSemiringInf) := by
  refine ⟨variety_ulift_intervalSemiringFin_strictMono, fun m hm ↦ ?_,
    varietyClosed_ulift_intervalSemiringInf_eq_iSup, ?_⟩
  · rw [isFinitelyBased_def, FirstOrder.Language.finEqTheory_ulift]
    exact isFinitelyBased_intervalFin hm
  · rw [isFinitelyBased_def, FirstOrder.Language.finEqTheory_ulift]
    exact isFinitelyBased_intervalInf

end Corollaries

/-! ### 4. Non-Vacuity Witness -/

section NonVacuityWitness

private theorem mainTheorems_nonvacuity_witness :
    let w : FreeSemigroup (Fin 4) :=
      FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2 * FreeSemigroup.of 3
    Nat.card (FlatWordSemiring ({w} : Set (FreeSemigroup (Fin 4)))) = 11 ∧
    IsFinitelyBased addIdempSemiring (FlatWordSemiring ({w} : Set (FreeSemigroup (Fin 4)))) ∧
    IsFinitelyBased addIdempSemiring (FlatWordSemiring {u : FreeSemigroup ℕ | IsLinearWord u}) := by
  intro w
  have h4 := flatWordSemiring_four_distinct_counterexample
    (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let W_inf : Set (FreeSemigroup ℕ) := {u : FreeSemigroup ℕ | IsLinearWord u}
  have hW_inf : W_inf.Nonempty :=
    ⟨FreeSemigroup.of 0, by change IsLinearWord (FreeSemigroup.of 0); rw [isLinearWord_iff]; simp⟩
  exact ⟨h4.2.2.1, h4.2.2.2.2.2,
    isFinitelyBased_flatWordSemiring_of_forall_isLinearWord hW_inf fun _ hu ↦ hu⟩

end NonVacuityWitness

end Papers.arxiv_2609_14349
