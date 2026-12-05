module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame, Glenn Sun, "Extending CDCL to
   disjunctions of parity equations", arXiv:2605.15002, https://arxiv.org/abs/2605.15002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15002.Trail

import Mathlib.Tactic.Abel

/-!
# Clause Learning, Algorithm 3 (1-UIP–Like), and Basic `CDCL(⊕)`

This module formalizes Section 3 (Algorithm 1, `extended.tex:353-383`; Section 3.2,
`extended.tex:515-593`), the open 1-UIP Conjecture (`extended.tex:845-847`), Example `ex:assert`
(`extended.tex:574-592`), and the Extended Example in Appendix B (`extended.tex:919-978`) of Beame
and Sun (`arXiv:2605.15002`):

* Backwards affine-resolution loop and Algorithm 3 (`alg:assert`, `extended.tex:520-546`),
  together with Proposition `prop:assert-correct` (`extended.tex:549-558`) proving termination,
  soundness, asserting-clause correctness, and canonical uniqueness up to semantic equivalence.
* Algorithm 1 (`alg:cdcl-parity`, `extended.tex:353-383`): the `CDCL(⊕)` operational state machine
  with optional restarts and arbitrary asserting clause learning schemes, plus soundness of both
  `"unsatisfiable"` and `"satisfiable"` outcomes (`extended.tex:349`).
* Asserting index, 1-UIP clause predicate, and the open Conjecture (`extended.tex:845-847`).
* Verification of Example `ex:assert` (`extended.tex:574-592`) and Appendix B
  (`extended.tex:923-978`).

## Main definitions

* `Papers.arxiv_2605_15002.algAssert` (Algorithm 3)
* `Papers.arxiv_2605_15002.CDCLState`, `Papers.arxiv_2605_15002.CDCLOutcome`,
  `Papers.arxiv_2605_15002.CDCLStep` (Algorithm 1)
* `Papers.arxiv_2605_15002.assertingIndex`, `Papers.arxiv_2605_15002.IsOneUIPClause`,
  `Papers.arxiv_2605_15002.oneUIPConjecture`

## Main results

* `Papers.arxiv_2605_15002.prop_assert_correct`: Algorithm 3 computes an asserting clause
  (Proposition `prop:assert-correct`, `extended.tex:549`).
* `Papers.arxiv_2605_15002.cdcl_sound_unsat`, `Papers.arxiv_2605_15002.cdcl_sound_sat`:
  soundness of Algorithm 1 (`extended.tex:349`).
* `Papers.arxiv_2605_15002.ex_assert_extended`: verification of Example `ex:assert` and the
  5-variable Extended Example (`extended.tex:574-592`, `923-978`).
-/

public section

namespace Papers.arxiv_2605_15002

section BackwardsSweep

variable {V : Type*} [Fintype V]

/-! ### Backwards Affine Resolution & Algorithm 3 (`alg:assert`, `extended.tex:520-558`) -/

/-- One backwards resolution step on trail `ct` at index `i` (where `ct.trail[i]` is a propagated
unit with reason `R_i` and `C` uses `f_i` w.r.t. `trailSubspace ct.trail i`): isolates `f_i` in
both `C` and `R_i` and applies addition, producing `C_new` with `neg(C_new) ≤ trailSubspace T i`,
preserving conflict-like status and deriving `C_new` by 1 addition (+ 2 changes of basis) from `C`
and `R_i`. -/
theorem trail_backwards_resolve_step {Δ : XNF V} (ct : ConflictTrail Δ) {i : ℕ}
    (hi : i < ct.trail.length) {R : LinearClause V} (hreason : (ct.trail[i]).reason = some R)
    {C : LinearClause V}
    (hCle : C.linneg ≤ trailSubspace ct.trail (i + 1))
    (hCnle : ¬ C.linneg ≤ trailSubspace ct.trail i) :
    ∃ (C_iso R_iso C_new : LinearClause V),
      ChangeOfBasisStep C C_iso ∧ ChangeOfBasisStep R R_iso ∧ AdditionStep C_iso R_iso C_new ∧
      C_new.linneg =
        (C.linneg ⊔ R.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓
          trailSubspace ct.trail i ∧
      C_new.linneg ≤ trailSubspace ct.trail i ∧
      SubspaceAddStep C.linneg R.linneg C_new.linneg := by
  let U := trailSubspace ct.trail i
  let fi := (ct.trail[i]).eq
  have hUcons : AffineEq.eqFalse ∉ U := by
    dsimp only [U]
    rw [← trailSubspace_take_eq]
    exact (ct.valid.take i).consistent
  have hspec := ct.valid.getElem_spec hi
  rw [hreason] at hspec
  have hRup : UnitPropEq U R fi := hspec.2
  have hCle' : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {fi} := by
    rwa [← trailSubspace_succ ct.trail hi]
  have hRle : R.linneg ≤ U ⊔ Submodule.span (ZMod 2) {fi + AffineEq.eqFalse} := hRup.le_sup
  have hRnle : ¬ R.linneg ≤ U := hRup.not_le
  obtain ⟨C', f, hCiso, _⟩ := exists_isolation hCle' hCnle
  obtain ⟨R', g, hRiso, _⟩ := exists_isolation hRle hRnle
  have haff := prop_aff_res hUcons hCle' hCnle hRle hRnle hCiso hRiso
  have hCiso' := (LinearClause.isolates_iff ..).mp hCiso
  have hRiso' := (LinearClause.isolates_iff ..).mp hRiso
  have hC_iso_span : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ f :: C'.eqs}) = C.linneg := by
    rw [hCiso'.1, LinearClause.linneg_eq_span C', ← Submodule.span_union, sup_comm]
    congr 1; ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨f, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
  have hR_iso_span : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ g :: R'.eqs}) = R.linneg := by
    rw [hRiso'.1, LinearClause.linneg_eq_span R', ← Submodule.span_union, sup_comm]
    congr 1; ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨g, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
  have hnew_span : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (f + g) :: (C'.eqs ++ R'.eqs)}) =
      C'.linneg ⊔ R'.linneg ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} := by
    rw [LinearClause.linneg_eq_span C', LinearClause.linneg_eq_span R',
      ← Submodule.span_union, ← Submodule.span_union]
    congr 1; ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.mem_append,
      Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | ha | ha, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | rfl)
      · exact ⟨a, Or.inr (Or.inl ha), rfl⟩
      · exact ⟨a, Or.inr (Or.inr ha), rfl⟩
      · exact ⟨f + g, Or.inl rfl, rfl⟩
  have hnew_le : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (f + g) :: (C'.eqs ++ R'.eqs)}) ≤ U := by
    rw [hnew_span, haff]
    exact inf_le_right
  let C_iso := LinearClause.ofList (f :: C'.eqs) (hC_iso_span ▸ C.linneg_consistent)
  let R_iso := LinearClause.ofList (g :: R'.eqs) (hR_iso_span ▸ R.linneg_consistent)
  let C_new := LinearClause.ofList ((f + g) :: (C'.eqs ++ R'.eqs)) (fun hb ↦ hUcons (hnew_le hb))
  refine ⟨C_iso, R_iso, C_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [changeOfBasisStep_iff, LinearClause.equiv_iff_linneg_eq, LinearClause.ofList_linneg]
    exact hC_iso_span.symm
  · rw [changeOfBasisStep_iff, LinearClause.equiv_iff_linneg_eq, LinearClause.ofList_linneg]
    exact hR_iso_span.symm
  · rw [additionStep_iff]
    exact ⟨f, g, C'.eqs, R'.eqs, by simp [C_iso], by simp [R_iso], by simp [C_new]⟩
  · rw [LinearClause.ofList_linneg, hnew_span, haff]
  · simpa only [C_new, LinearClause.ofList_linneg] using hnew_le
  · rw [subspaceAddStep_iff]
    refine ⟨C'.linneg, R'.linneg, f + AffineEq.eqFalse, g + AffineEq.eqFalse,
      hCiso'.1, hRiso'.1, ?_, C_new.linneg_consistent⟩
    have hfg : (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse =
        f + g + AffineEq.eqFalse := by
      calc (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse
          = f + g + (AffineEq.eqFalse + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
        _ = f + g + AffineEq.eqFalse := by simp
    rw [hfg, LinearClause.ofList_linneg, hnew_span]

/-- General backwards resolution sweep on a conflict trail from index `i` down to `stop`, assuming
every entry in `[stop, i)` is a propagated unit (not a decision), optionally stopping early when a
predicate `stopPred C` holds. Produces a clause `C_out` together with:
1. `C_out.linneg ≤ trailSubspace ct.trail stop` or `stopPred C_out`,
2. an `AddCoBProof` from `ct.tailReasonClauses stop` using `≤ i - stop` additions,
3. a `ConflictLikeN` witness w.r.t. `ct.tailReasonClauses stop` using `≤ i - stop` steps. -/
theorem trail_backwards_sweep {Δ : XNF V} (ct : ConflictTrail Δ) (stop : ℕ)
    (hprop_tail : ∀ j (hj : j < ct.trail.length), stop ≤ j → (ct.trail[j]).reason.isSome)
    (stopPred : LinearClause V → Prop) :
    ∀ (i : ℕ), i ≤ ct.trail.length → ∀ (C : LinearClause V),
      C.linneg ≤ trailSubspace ct.trail i →
      (∃ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
        AddCoBProof (ct.tailReasonClauses stop) M₀ ls₀ ∧ C ∈ ls₀) →
      ConflictLike (ct.tailReasonClauses stop) C.linneg →
      ∃ (C_out : LinearClause V) (k_add : ℕ) (ls : List (LinearClause V)),
        C_out ∈ ls ∧
        (stopPred C_out ∨ C_out.linneg ≤ trailSubspace ct.trail stop) ∧
        C_out.linneg ≤ trailSubspace ct.trail i ∧
        ConflictLike (ct.tailReasonClauses stop) C_out.linneg ∧
        ∀ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
          AddCoBProof (ct.tailReasonClauses stop) M₀ ls₀ → C ∈ ls₀ →
          ∃ (ls' : List (LinearClause V)),
            AddCoBProof (ct.tailReasonClauses stop) (M₀ + k_add) ls' ∧
            C_out ∈ ls' ∧ k_add ≤ i - stop := by
  classical
  intro i
  induction i with
  | zero =>
    intro _ C hCle hpf0 hcl
    refine ⟨C, 0, [C], List.mem_cons_self .., Or.inr (le_trans hCle (by simp)), hCle, hcl,
      fun M₀ ls₀ hpf hCmem ↦ ⟨ls₀, by simpa using hpf, hCmem, Nat.zero_le _⟩⟩
  | succ i ih =>
    intro hi C hCle hpf0 hcl
    by_cases hstop_pred : stopPred C
    · exact ⟨C, 0, [C], List.mem_cons_self .., Or.inl hstop_pred, hCle, hcl,
        fun M₀ ls₀ hpf hCmem ↦ ⟨ls₀, by simpa using hpf, hCmem, Nat.zero_le _⟩⟩
    · by_cases hle_stop : i + 1 ≤ stop
      · refine ⟨C, 0, [C], List.mem_cons_self ..,
          Or.inr (le_trans hCle (trailSubspace_mono ct.trail hle_stop)), hCle, hcl,
          fun M₀ ls₀ hpf hCmem ↦ ⟨ls₀, by simpa using hpf, hCmem, Nat.zero_le _⟩⟩
      · have hstop_le_i : stop ≤ i := by omega
        have hi_lt : i < ct.trail.length := by omega
        by_cases hC_in_i : C.linneg ≤ trailSubspace ct.trail i
        · rcases ih (le_of_lt hi_lt) C hC_in_i hpf0 hcl with
            ⟨C_out, k_add, ls, hmem, hterm, hle_i, hcl_out, hbuild⟩
          exact ⟨C_out, k_add, ls, hmem, hterm,
            le_trans hle_i (trailSubspace_mono ct.trail (Nat.le_succ i)), hcl_out,
            fun M₀ ls₀ hpf hCm ↦ by
              rcases hbuild M₀ ls₀ hpf hCm with ⟨ls', hpf', hCm', hk⟩
              exact ⟨ls', hpf', hCm', by omega⟩⟩
        · have hsome := hprop_tail i hi_lt hstop_le_i
          obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hsome
          have hRmem : R ∈ ct.tailReasonClauses stop := by
            rw [ConflictTrail.mem_tailReasonClauses_iff]
            right
            refine ⟨ct.trail[i], ?_, hR⟩
            rw [List.mem_iff_getElem]
            refine ⟨i - stop, by simp; omega, ?_⟩
            simp [Nat.add_sub_of_le hstop_le_i]
          obtain ⟨C_iso, R_iso, C_new, hCcb, hRcb, hadd, _, hnew_le, hsubadd⟩ :=
            trail_backwards_resolve_step ct hi_lt hR hCle hC_in_i
          have hcl_new : ConflictLike (ct.tailReasonClauses stop) C_new.linneg := by
            rcases (conflictLike_iff_exists_conflictLikeN _ _).mp hcl with ⟨k₀, hk₀⟩
            rcases (subspaceAddStep_iff ..).mp hsubadd with ⟨A, B, f, g, hV₁, hV₂, hW, hWcons⟩
            rcases conflictLikeN_of_subspaceAdd hk₀ hRmem hV₁ hV₂ hW hWcons with ⟨k', _, hk'⟩
            exact (conflictLike_iff_exists_conflictLikeN _ _).mpr ⟨k', hk'⟩
          have hpf_new : ∃ (M₁ : ℕ) (ls₁ : List (LinearClause V)),
              AddCoBProof (ct.tailReasonClauses stop) M₁ ls₁ ∧ C_new ∈ ls₁ := by
            rcases hpf0 with ⟨M₀, ls₀, hpf, hCm⟩
            have h1 := AddCoBProof.hyp hpf hRmem
            have h2 := AddCoBProof.cob h1 (List.mem_cons_of_mem _ hCm) hCcb
            have h3 := AddCoBProof.cob h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hRcb
            have h4 := AddCoBProof.add h3 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              (List.mem_cons_self ..) hadd
            exact ⟨M₀ + 1, C_new :: R_iso :: C_iso :: R :: ls₀, h4, List.mem_cons_self ..⟩
          rcases ih (le_of_lt hi_lt) C_new hnew_le hpf_new hcl_new with
            ⟨C_out, k_add, ls, hmem, hterm, hle_i, hcl_out, hbuild⟩
          refine ⟨C_out, k_add + 1, ls, hmem, hterm,
            le_trans hle_i (trailSubspace_mono ct.trail (Nat.le_succ i)), hcl_out,
            fun M₀ ls₀ hpf hCm ↦ ?_⟩
          have h1 := AddCoBProof.hyp hpf hRmem
          have h2 := AddCoBProof.cob h1 (List.mem_cons_of_mem _ hCm) hCcb
          have h3 := AddCoBProof.cob h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hRcb
          have h4 := AddCoBProof.add h3 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            (List.mem_cons_self ..) hadd
          rcases hbuild (M₀ + 1) (C_new :: R_iso :: C_iso :: R :: ls₀) h4
            (List.mem_cons_self ..) with ⟨ls', hpf', hCm', hk⟩
          have hadd_eq : M₀ + 1 + k_add = M₀ + (k_add + 1) := by omega
          exact ⟨ls', hadd_eq ▸ hpf', hCm', by omega⟩

/-- **Algorithm 3 (`alg:assert`, `extended.tex:520-558`)**: Concrete noncomputable choice of the
1-UIP–like asserting clause produced by running the backwards loop of Algorithm 3 on a conflict
trail `ct` containing at least one decision (`0 < maxLevel ct.trail`). -/
theorem prop_assert_correct_exists {Δ : XNF V} (ct : ConflictTrail Δ)
    (hdec : 0 < maxLevel ct.trail) :
    let d := maxLevel ct.trail - 1
    let stop := (levelPrefix ct.trail d).length + 1
    ∃ (C : LinearClause V) (k_add : ℕ) (ls : List (LinearClause V)),
      IsAssertingClause ct C ∧
      AddCoBProof (ct.tailReasonClauses stop) k_add ls ∧
      C ∈ ls ∧
      k_add ≤ ct.trail.length - stop ∧
      ConflictLike (ct.tailReasonClauses stop) C.linneg := by
  intro d stop
  have hmax : maxLevel ct.trail = d + 1 := by omega
  rcases last_decision_spec hmax with ⟨hk_lt, ⟨hk_lt', hk_none⟩, htail_some⟩
  have hprop_tail : ∀ j (hj : j < ct.trail.length), stop ≤ j → (ct.trail[j]).reason.isSome :=
    fun j hj hge ↦ htail_some j hj (by omega)
  have hbot_mem : ct.botReason ∈ ct.tailReasonClauses stop :=
    (ConflictTrail.mem_tailReasonClauses_iff ..).mpr (Or.inl rfl)
  have hbot_pf : ∃ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
      AddCoBProof (ct.tailReasonClauses stop) M₀ ls₀ ∧ ct.botReason ∈ ls₀ :=
    ⟨0, [ct.botReason], .hyp .nil hbot_mem, List.mem_cons_self ..⟩
  have hbot_cl : ConflictLike (ct.tailReasonClauses stop) ct.botReason.linneg :=
    (conflictLike_iff_exists_conflictLikeN _ _).mpr ⟨0, conflictLikeN_zero_of_mem hbot_mem⟩
  let stopPred : LinearClause V → Prop := fun C ↦ ∃ k < maxLevel ct.trail,
    UnitPropagates (levelSubspace ct.trail k) C
  rcases trail_backwards_sweep ct stop hprop_tail stopPred ct.trail.length le_rfl ct.botReason
      (trailTotalSubspace_eq ct.trail ▸ ct.bot_prop.le) hbot_pf hbot_cl with
    ⟨C_out, k_add, _, _, hterm, hle_total, hcl_tail, hbuild⟩
  rcases hbuild 0 [ct.botReason] (.hyp .nil hbot_mem) (List.mem_cons_self ..) with
    ⟨ls', hpf', hCm', hk_le⟩
  have hprop_d : ∃ k < maxLevel ct.trail, UnitPropagates (levelSubspace ct.trail k) C_out := by
    rcases hterm with hsp | hle_stop
    · exact hsp
    · refine ⟨d, by omega, ?_⟩
      let k := (levelPrefix ct.trail d).length
      have hsub_d : levelSubspace ct.trail d = trailSubspace ct.trail k := by
        rw [levelSubspace_eq, levelPrefix_eq_take, trailSubspace_take_eq]
      rw [hsub_d, unitPropagates_iff]
      by_cases hbot_d : C_out.linneg ≤ trailSubspace ct.trail k
      · exact Or.inl (UnitPropBot.of_le hbot_d)
      · right
        have hspec := ct.valid.getElem_spec hk_lt'
        rw [hk_none] at hspec
        refine ⟨(ct.trail[k]).eq + AffineEq.eqFalse, hbot_d, ?_, hspec.2, by simpa using hspec.1⟩
        have hsucc := trailSubspace_succ ct.trail hk_lt'
        have hle' : C_out.linneg ≤ trailSubspace ct.trail (k + 1) := hle_stop
        have heq_neg : (ct.trail[k]).eq + AffineEq.eqFalse + AffineEq.eqFalse = (ct.trail[k]).eq :=
          by simp
        rw [heq_neg, ← hsucc]
        exact hle'
  rcases hprop_d with ⟨k₀, hk₀_lt, hk₀_prop⟩
  rcases exists_isAssertingLevel_of_propagates ct hk₀_prop with ⟨k_ass, hk_le0, hk_ass⟩
  have hcl_all : ConflictLike ct.reasonClauses C_out.linneg :=
    hcl_tail.mono_clauses (ct.tailReasonClauses_subset stop)
  refine ⟨C_out, k_add, ls',
    (isAssertingClause_iff ..).mpr
      ⟨(isConflictClause_iff ..).mpr ⟨(trailTotalSubspace_eq ct.trail).symm ▸ hle_total, hcl_all⟩,
        k_ass, lt_of_le_of_lt hk_le0 hk₀_lt, hk_ass⟩,
    by simpa using hpf', hCm', hk_le, hcl_tail⟩

/-- **Algorithm 3 (`alg:assert`, `extended.tex:520-546`)**: Returns the asserting clause computed by
the 1-UIP–like backwards resolution loop on a conflict trail with at least one decision. -/
noncomputable def algAssert {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail) :
    LinearClause V :=
  (prop_assert_correct_exists ct hdec).choose

/-- **Proposition `prop:assert-correct` (`extended.tex:549-558`)**: Algorithm 3 computes an
asserting clause for `ct`. -/
theorem prop_assert_correct {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail) :
    IsAssertingClause ct (algAssert ct hdec) :=
  (prop_assert_correct_exists ct hdec).choose_spec.choose_spec.choose_spec.1

/-- Moreover, if the previous decision level is not conflict-like (as guaranteed when unit
propagation ran to completion before the last decision, `extended.tex:557`), then any asserting
clause propagates a genuine equation (not `1`) at its asserting level. -/
theorem asserting_propagates_eq_of_not_conflictLike {Δ : XNF V} (ct : ConflictTrail Δ)
    {C : LinearClause V} {k : ℕ} (hcc : IsConflictClause ct C)
    (hk_lt : k < maxLevel ct.trail) (hk_ass : IsAssertingLevel ct C k)
    (hprev : ¬ ConflictLike ct.reasonClauses (levelSubspace ct.trail (maxLevel ct.trail - 1))) :
    ∃ f, UnitPropEq (levelSubspace ct.trail k) C f := by
  rcases (unitPropagates_iff ..).mp ((isAssertingLevel_iff ..).mp hk_ass).1 with hbot | heq
  · exfalso
    apply hprev
    have hle : C.linneg ≤ levelSubspace ct.trail (maxLevel ct.trail - 1) :=
      le_trans hbot.le (levelSubspace_mono ct.trail (by omega))
    have hcons : AffineEq.eqFalse ∉ levelSubspace ct.trail (maxLevel ct.trail - 1) := by
      rw [levelSubspace_eq]
      exact (ct.valid.levelPrefix _).consistent
    exact ((isConflictClause_iff ..).mp hcc).2.mono_subspace hle hcons
  · exact heq

end BackwardsSweep

/-! ### Algorithm 1 (`alg:cdcl-parity`, `extended.tex:353-383`): Basic `CDCL(⊕)` -/

/-- Runtime state of Algorithm 1 (`alg:cdcl-parity`). -/
structure CDCLState (V : Type*) [Fintype V] where
  /-- Current clause database (input clauses plus learned asserting clauses). -/
  clauses : XNF V
  /-- Current trail of decisions and unit propagations. -/
  trail : List (TrailEntry V)
  /-- Number of learned asserting clauses added so far. -/
  numLearned : ℕ
  /-- Number of equation unit propagations made so far. -/
  numEqProps : ℕ
  /-- Number of contradiction propagations made so far. -/
  numBotProps : ℕ

/-- Outcome / configuration of Algorithm 1 (`alg:cdcl-parity`). -/
inductive CDCLOutcome (V : Type*) [Fintype V]
  | running (st : CDCLState V)
  | unsat (numLearned numEqProps numBotProps : ℕ)
  | sat (x : V → ZMod 2)

/-- An asserting clause learning scheme specifies which asserting clauses may be learned on a
conflict trail with at least one decision. -/
abbrev LearningScheme (V : Type*) [Fintype V] : Type _ :=
  ∀ {Δ : XNF V} (ct : ConflictTrail Δ), 0 < maxLevel ct.trail → LinearClause V → Prop

variable {V : Type*} [Fintype V]

/-- The unconstrained scheme permitting *any* asserting clause (`extended.tex:636`). -/
def AnyAssertingScheme : LearningScheme V :=
  fun ct _ C ↦ IsAssertingClause ct C

/-- Characterization of `AnyAssertingScheme`. -/
theorem anyAssertingScheme_iff {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail)
    (C : LinearClause V) :
    AnyAssertingScheme ct hdec C ↔ IsAssertingClause ct C := Iff.rfl

/-- The 1-UIP–like scheme using Algorithm 3 (`alg:assert`). -/
def AlgAssertScheme : LearningScheme V :=
  fun ct hdec C ↦ C = algAssert ct hdec

/-- Characterization of `AlgAssertScheme`. -/
theorem algAssertScheme_iff {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail)
    (C : LinearClause V) :
    AlgAssertScheme ct hdec C ↔ C = algAssert ct hdec := Iff.rfl

/-- Any asserting clause learning scheme whose learned clause is derived using only reason clauses
from levels strictly above its asserting level (reverted levels), which includes Algorithm 3. -/
def RevertedAssertingScheme : LearningScheme V :=
  fun ct _ C ↦
    IsAssertingClause ct C ∧
    ∃ (k : ℕ), IsAssertingLevel ct C k ∧ k < maxLevel ct.trail ∧
      let stop := (levelPrefix ct.trail k).length
      ∃ (M : ℕ) (ls : List (LinearClause V)),
        AddCoBProof (ct.tailReasonClauses stop) M ls ∧ C ∈ ls ∧
        M ≤ ((ct.trail.drop stop).filter (fun e ↦ e.reason.isSome)).length

/-- Characterization of `RevertedAssertingScheme`. -/
theorem revertedAssertingScheme_iff {Δ : XNF V} (ct : ConflictTrail Δ)
    (hdec : 0 < maxLevel ct.trail) (C : LinearClause V) :
    RevertedAssertingScheme ct hdec C ↔
      IsAssertingClause ct C ∧
      ∃ (k : ℕ), IsAssertingLevel ct C k ∧ k < maxLevel ct.trail ∧
        let stop := (levelPrefix ct.trail k).length
        ∃ (M : ℕ) (ls : List (LinearClause V)),
          AddCoBProof (ct.tailReasonClauses stop) M ls ∧ C ∈ ls ∧
          M ≤ ((ct.trail.drop stop).filter (fun e ↦ e.reason.isSome)).length := Iff.rfl

/-- Algorithm 3 (`alg:assert`) is a reverted-level asserting clause learning scheme. -/
theorem algAssertScheme_le_reverted {Δ : XNF V} (ct : ConflictTrail Δ)
    (hdec : 0 < maxLevel ct.trail) {C : LinearClause V} (h : AlgAssertScheme ct hdec C) :
    RevertedAssertingScheme ct hdec C := by
  subst h
  obtain ⟨hAss, hPf, hMem, hk_le, _⟩ :=
    (prop_assert_correct_exists ct hdec).choose_spec.choose_spec.choose_spec
  rcases ((isAssertingClause_iff ..).mp hAss).2 with ⟨k_ass, hk_lt, hk_ass⟩
  refine ⟨hAss, k_ass, hk_ass, hk_lt, ?_⟩
  let d := maxLevel ct.trail - 1
  let stop_last := (levelPrefix ct.trail d).length + 1
  let stop_ass := (levelPrefix ct.trail k_ass).length
  have hstop_le : stop_ass ≤ stop_last := by
    have h1 := levelPrefix_mono_length ct.trail (show k_ass ≤ d by omega)
    omega
  have hsub : ct.tailReasonClauses stop_last ⊆ ct.tailReasonClauses stop_ass := by
    intro D hD
    rw [ConflictTrail.mem_tailReasonClauses_iff] at hD ⊢
    rcases hD with rfl | ⟨e, he, hr⟩
    · exact Or.inl rfl
    · right
      refine ⟨e, ?_, hr⟩
      rw [List.mem_iff_getElem] at he ⊢
      rcases he with ⟨j, hj, rfl⟩
      refine ⟨(stop_last - stop_ass) + j, by simp at hj ⊢; omega, ?_⟩
      simp only [List.getElem_drop]
      congr 1; omega
  have hmax : maxLevel ct.trail = d + 1 := by omega
  rcases last_decision_spec hmax with ⟨_, _, htail_some⟩
  have hcount : ct.trail.length - stop_last ≤
      ((ct.trail.drop stop_ass).filter (fun e ↦ e.reason.isSome)).length := by
    have hdrop : ct.trail.drop stop_last =
        (ct.trail.drop stop_ass).drop (stop_last - stop_ass) := by
      rw [List.drop_drop, Nat.add_sub_of_le hstop_le]
    have hall_some : ∀ e ∈ ct.trail.drop stop_last, e.reason.isSome = true := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop]
      exact htail_some (stop_last + j) (by simp at hj; omega) (by omega)
    have hfilt_last : ((ct.trail.drop stop_last).filter (fun e ↦ e.reason.isSome)).length =
        (ct.trail.drop stop_last).length := by
      rw [List.filter_eq_self.mpr hall_some]
    have hle_drop : ((ct.trail.drop stop_last).filter (fun e ↦ e.reason.isSome)).length ≤
        ((ct.trail.drop stop_ass).filter (fun e ↦ e.reason.isSome)).length := by
      rw [hdrop]
      exact List.Sublist.length_le ((List.drop_sublist _ _).filter _)
    simpa [hfilt_last] using hle_drop
  exact ⟨_, _, hPf.mono hsub, hMem, le_trans hk_le hcount⟩

/-- A single operational transition of Algorithm 1 (`alg:cdcl-parity`, `extended.tex:353-383`)
parameterized by an asserting clause learning scheme `scheme`. -/
inductive CDCLStep (scheme : LearningScheme V) : CDCLOutcome V → CDCLOutcome V → Prop
  | propagate {st : CDCLState V} {R : LinearClause V} {f : AffineEq V}
      (hR : R ∈ st.clauses) (hup : UnitPropEq (trailTotalSubspace st.trail) R f) :
      CDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := st.trail ++ [⟨f, some R⟩]
          numLearned := st.numLearned
          numEqProps := st.numEqProps + 1
          numBotProps := st.numBotProps })
  | learnBackjump {st : CDCLState V} (ct : ConflictTrail st.clauses)
      (htrail : ct.trail = st.trail) (hdec : 0 < maxLevel ct.trail)
      {C : LinearClause V} {k : ℕ}
      (hscheme : scheme ct hdec C) (hlevel : IsAssertingLevel ct C k)
      (hk_lt : k < maxLevel ct.trail) :
      CDCLStep scheme (.running st) (.running
        { clauses := insert C st.clauses
          trail := levelPrefix st.trail k
          numLearned := st.numLearned + 1
          numEqProps := st.numEqProps
          numBotProps := st.numBotProps + 1 })
  | decide {st : CDCLState V} {f : AffineEq V}
      (hfix : ∀ R ∈ st.clauses, ¬ UnitPropagates (trailTotalSubspace st.trail) R)
      (hlen : st.trail.length < Fintype.card V)
      (hf : f ∉ trailTotalSubspace st.trail)
      (hf1 : f + AffineEq.eqFalse ∉ trailTotalSubspace st.trail) :
      CDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := st.trail ++ [⟨f, none⟩]
          numLearned := st.numLearned
          numEqProps := st.numEqProps
          numBotProps := st.numBotProps })
  | restart {st : CDCLState V}
      (hfix : ∀ R ∈ st.clauses, ¬ UnitPropagates (trailTotalSubspace st.trail) R)
      (hlen : st.trail.length < Fintype.card V) :
      CDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := []
          numLearned := st.numLearned
          numEqProps := st.numEqProps
          numBotProps := st.numBotProps })
  | returnUnsat {st : CDCLState V} (ct : ConflictTrail st.clauses)
      (htrail : ct.trail = st.trail) (hnodec : maxLevel ct.trail = 0) :
      CDCLStep scheme (.running st)
        (.unsat st.numLearned st.numEqProps (st.numBotProps + 1))
  | returnSat {st : CDCLState V} {x : V → ZMod 2}
      (hfix : ∀ R ∈ st.clauses, ¬ UnitPropagates (trailTotalSubspace st.trail) R)
      (hlen : st.trail.length = Fintype.card V)
      (hsol : ∀ g ∈ trailTotalSubspace st.trail, g.eval x) :
      CDCLStep scheme (.running st) (.sat x)

/-- Initial running state of `CDCL(⊕)` on input formula `Δ`. -/
@[expose] def CDCLState.init (Δ : XNF V) : CDCLState V where
  clauses := Δ
  trail := []
  numLearned := 0
  numEqProps := 0
  numBotProps := 0

/-- Initial clause database of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_clauses (Δ : XNF V) : (CDCLState.init Δ).clauses = Δ := rfl

/-- Initial trail of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_trail (Δ : XNF V) : (CDCLState.init Δ).trail = [] := rfl

/-- Initial learned-clause counter of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_numLearned (Δ : XNF V) : (CDCLState.init Δ).numLearned = 0 := rfl

/-- Initial equation-propagation counter of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_numEqProps (Δ : XNF V) : (CDCLState.init Δ).numEqProps = 0 := rfl

/-- Initial contradiction-propagation counter of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_numBotProps (Δ : XNF V) : (CDCLState.init Δ).numBotProps = 0 := rfl

/-- Multi-step execution of Algorithm 1 (`alg:cdcl-parity`). -/
@[expose] def CDCLRun (scheme : LearningScheme V) (o₁ o₂ : CDCLOutcome V) : Prop :=
  Relation.ReflTransGen (CDCLStep scheme) o₁ o₂

/-- Semantic invariant preserved throughout any execution of Algorithm 1 when `scheme` learns only
conflict clauses. -/
private def CDCLInv (Δ : XNF V) : CDCLOutcome V → Prop
  | .running st =>
    Δ ⊆ st.clauses ∧
    ValidTrail st.clauses st.trail ∧
    (∀ x, XNF.Satisfies x Δ → XNF.Satisfies x st.clauses)
  | .unsat _ _ _ => ¬ XNF.Satisfiable Δ
  | .sat x => XNF.Satisfies x Δ

/-- **Soundness of Algorithm 1 (`extended.tex:349`)**: Under any asserting clause learning scheme,
if `CDCL(⊕)` returns `"unsatisfiable"`, then `Δ` is unsatisfiable; if it returns `"satisfiable"`
with solution `x`, then `x` satisfies `Δ`. -/
theorem cdcl_sound {scheme : LearningScheme V}
    (hscheme : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail)
      (C : LinearClause V), scheme ct hdec C → IsConflictClause ct C)
    {Δ : XNF V} {o : CDCLOutcome V}
    (hrun : CDCLRun scheme (.running (CDCLState.init Δ)) o) :
    match o with
    | .running _ => True
    | .unsat _ _ _ => ¬ XNF.Satisfiable Δ
    | .sat x => XNF.Satisfies x Δ := by
  have hinv : CDCLInv Δ o := by
    have hinit : CDCLInv Δ (.running (CDCLState.init Δ)) :=
      ⟨subset_rfl, .nil, fun _ h ↦ h⟩
    induction hrun with
    | refl => exact hinit
    | tail _ hstep ih =>
      cases hstep with
      | propagate hR hup =>
        rcases ih with ⟨hsub, hval, hsat⟩
        exact ⟨hsub, .propagate hval hR hup, hsat⟩
      | @learnBackjump st ct htrail hdec C k hsch _ _ =>
        rcases ih with ⟨hsub, hval, hsat⟩
        have hcc : IsConflictClause ct C := hscheme ct hdec C hsch
        refine ⟨subset_trans hsub (Set.subset_insert _ _),
          (hval.levelPrefix k).mono_clauses (Set.subset_insert _ _), ?_⟩
        intro x hxΔ
        have hxst : XNF.Satisfies x st.clauses := hsat x hxΔ
        rw [XNF.satisfies_iff]
        intro D hD
        rcases Set.mem_insert_iff.mp hD with rfl | hD'
        · by_contra hnotD
          have hxlin : ∀ g ∈ D.linneg, g.eval x :=
            (LinearClause.not_eval_iff_forall_linneg x D).mp hnotD
          have hxR : XNF.Satisfies x ct.reasonClauses :=
            (XNF.satisfies_iff x _).mpr fun E hE ↦
              (XNF.satisfies_iff x _).mp hxst E (ct.reasonClauses_subset hE)
          exact ((isConflictClause_iff ..).mp hcc).2.sound hxR hxlin
        · exact (XNF.satisfies_iff x _).mp hxst D hD'
      | decide _ _ hf hf1 =>
        rcases ih with ⟨hsub, hval, hsat⟩
        exact ⟨hsub, .decision hval hf hf1, hsat⟩
      | restart _ _ =>
        rcases ih with ⟨hsub, _, hsat⟩
        exact ⟨hsub, .nil, hsat⟩
      | returnUnsat ct htrail hnodec =>
        rcases ih with ⟨_, _, hsat⟩
        dsimp only [CDCLInv]
        rw [XNF.satisfiable_iff]
        rintro ⟨x, hxΔ⟩
        have hxst := hsat x hxΔ
        have htr : ∀ g ∈ trailTotalSubspace ct.trail, g.eval x := by
          apply ct.valid.sound hxst
          intro e he hnone
          exfalso
          have hpos : 0 < maxLevel ct.trail := by
            have hmem : e ∈ ct.trail.filter (fun u ↦ u.reason.isNone) :=
              List.mem_filter.mpr ⟨he, by simp [hnone]⟩
            have hne : ct.trail.filter (fun u ↦ u.reason.isNone) ≠ [] :=
              List.ne_nil_of_mem hmem
            have hlt : 0 < (ct.trail.filter (fun u ↦ u.reason.isNone)).length :=
              List.length_pos_iff.mpr hne
            have hmax_eq : maxLevel ct.trail =
                (ct.trail.filter (fun u ↦ u.reason.isNone)).length := by
              clear hmem hne hlt
              induction ct.trail using List.reverseRecOn with
              | nil => simp
              | append_singleton T₀ a ihT =>
                rw [maxLevel_append_singleton, ihT, List.filter_append, List.length_append]
                by_cases ha : a.reason.isNone = true <;> simp [ha]
            omega
          omega
        exact (prop_semantic_bot ct.valid.consistent ct.botReason).mp ct.bot_prop x htr
          ((XNF.satisfies_iff x _).mp hxst ct.botReason ct.botReason_mem)
      | @returnSat st x hfix hlen hsol =>
        rcases ih with ⟨hsub, hval, _⟩
        dsimp only [CDCLInv]
        rw [XNF.satisfies_iff]
        intro C hC
        by_contra hnotC
        have hxlin := (LinearClause.not_eval_iff_forall_linneg x C).mp hnotC
        have hdim : Module.finrank (ZMod 2) (trailTotalSubspace st.trail) = Fintype.card V :=
          hval.finrank_eq_length.trans hlen
        have hle : C.linneg ≤ trailTotalSubspace st.trail := by
          intro g hg
          rcases mem_or_add_eqFalse_mem_of_finrank_eq_card hval.consistent hdim g with h | h
          · exact h
          · exfalso
            have hgx := hxlin g hg
            have hng := (AffineEq.eval_add_eqFalse x g).mp (hsol _ h)
            exact hng hgx
        exact hfix C (hsub hC) ((unitPropagates_iff ..).mpr (Or.inl (UnitPropBot.of_le hle)))
  cases o with
  | running _ => trivial
  | unsat _ _ _ => exact hinv
  | sat _ => exact hinv

/-- Soundness of returning `"unsatisfiable"` in Algorithm 1. -/
theorem cdcl_sound_unsat {scheme : LearningScheme V}
    (hscheme : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail)
      (C : LinearClause V), scheme ct hdec C → IsConflictClause ct C)
    {Δ : XNF V} {nL nE nB : ℕ}
    (hrun : CDCLRun scheme (.running (CDCLState.init Δ)) (.unsat nL nE nB)) :
    ¬ XNF.Satisfiable Δ :=
  cdcl_sound hscheme hrun

/-- Soundness of returning `"satisfiable"` in Algorithm 1. -/
theorem cdcl_sound_sat {scheme : LearningScheme V}
    (hscheme : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail)
      (C : LinearClause V), scheme ct hdec C → IsConflictClause ct C)
    {Δ : XNF V} {x : V → ZMod 2}
    (hrun : CDCLRun scheme (.running (CDCLState.init Δ)) (.sat x)) :
    XNF.Satisfies x Δ :=
  cdcl_sound hscheme hrun

/-! ### Open Conjecture from Section 8 (Conclusion, `extended.tex:845-847`) -/

/-- The **asserting index** of a clause `C` with respect to trail `T` (`extended.tex:845-846`):
the largest `i ≤ T.length` such that `neg(C) ≤ span(U_i)` and `neg(C) ≰ span(U_{i-1})` (or `0`
if `neg(C) = ⊥`). -/
noncomputable def assertingIndex (T : List (TrailEntry V)) (C : LinearClause V) : ℕ := by
  classical
  exact if h : ∃ i, C.linneg ≤ trailSubspace T i then Nat.find h else T.length

/-- Characterization of `assertingIndex`: when `C.linneg ≤ trailTotalSubspace T` and
`C.linneg ≠ ⊥`, `i = assertingIndex T C` satisfies `1 ≤ i ≤ T.length`,
`C.linneg ≤ trailSubspace T i`, and `¬ C.linneg ≤ trailSubspace T (i - 1)`. -/
theorem assertingIndex_spec {T : List (TrailEntry V)} {C : LinearClause V}
    (hle : C.linneg ≤ trailTotalSubspace T) (hne : C.linneg ≠ ⊥) :
    let i := assertingIndex T C
    1 ≤ i ∧ i ≤ T.length ∧
    C.linneg ≤ trailSubspace T i ∧ ¬ C.linneg ≤ trailSubspace T (i - 1) := by
  classical
  have hle' : C.linneg ≤ trailSubspace T T.length := by rwa [← trailTotalSubspace_eq]
  have hex : ∃ i, C.linneg ≤ trailSubspace T i := ⟨T.length, hle'⟩
  have hdef : assertingIndex T C = Nat.find hex := by
    unfold assertingIndex
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  have hspec : C.linneg ≤ trailSubspace T (Nat.find hex) := Nat.find_spec hex
  have hle_len : Nat.find hex ≤ T.length := Nat.find_min' hex hle'
  have hpos : 1 ≤ Nat.find hex := by
    by_contra h0
    have hz : Nat.find hex = 0 := by omega
    rw [hz, trailSubspace_zero] at hspec
    exact hne (le_bot_iff.mp hspec)
  have hnprev : ¬ C.linneg ≤ trailSubspace T (Nat.find hex - 1) :=
    Nat.find_min hex (by omega)
  exact ⟨hpos, hle_len, hspec, hnprev⟩

/-- A **1-UIP clause** is an asserting clause whose asserting index is as large as possible among
all asserting clauses (`extended.tex:846`). -/
def IsOneUIPClause {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) : Prop :=
  IsAssertingClause ct C ∧
  ∀ D : LinearClause V, IsAssertingClause ct D →
    assertingIndex ct.trail D ≤ assertingIndex ct.trail C

/-- **Open Conjecture (`extended.tex:845-847`)**: Algorithm 3 (`alg:assert`) always outputs a
1-UIP clause (defined as a `Prop`, not an axiom). -/
def oneUIPConjecture : Prop :=
  ∀ (n : ℕ) (Δ : XNF (Fin n)) (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail),
    IsOneUIPClause ct (algAssert ct hdec)

/-! ### Example `ex:assert` & Extended Example (`extended.tex:574-592`, `923-978`) -/

private theorem not_eval_res_ne {n : ℕ} {x : Fin n → ZMod 2} {f : AffineEq (Fin n)}
    (h : AffineEq.residual x f ≠ 0) : ¬ f.eval x := by
  rwa [AffineEq.eval_iff_residual_eq_zero]

/-- Verification of Example `ex:assert` (`extended.tex:574-592`) and the 5-variable Extended
Example in Appendix B (`extended.tex:923-978`): on variables `(a, b, c, d, e)` (`Fin 5`), clauses
`C₁ = [a ⊕ b ⊕ e = 1] ∨ [b ⊕ c ⊕ d ⊕ e = 0]`, `C₂ = [b ⊕ d = 1] ∨ [d ⊕ e = 1]`,
`C₃ = [b ⊕ e = 0] ∨ [c ⊕ d = 0]`, decisions `f₁ = [b ⊕ c = 0]`, `f₂ = [a ⊕ b ⊕ d = 1]`,
unit propagations derive `f₃ = [d ⊕ e = 0]`, `f₄ = [c ⊕ e = 1]`, and contradiction `1` from `C₃`,
and conflict analysis yields the asserting clause `C = [d ⊕ e = 1] ∨ [b ⊕ c = 1]`. -/
theorem ex_assert_extended :
    let va : AffineEq (Fin 5) := AffineEq.single 0 0
    let vb : AffineEq (Fin 5) := AffineEq.single 1 0
    let vc : AffineEq (Fin 5) := AffineEq.single 2 0
    let vd : AffineEq (Fin 5) := AffineEq.single 3 0
    let ve : AffineEq (Fin 5) := AffineEq.single 4 0
    let C₁ : LinearClause (Fin 5) :=
      ⟨[va + vb + ve + AffineEq.eqFalse, vb + vc + vd + ve],
        ⟨fun i ↦ if i = 2 then 1 else 0, by
          intro f hf; apply not_eval_res_ne
          rcases List.mem_cons.mp hf with rfl | h
          · simp [va, vb, ve]
          · rcases List.mem_singleton.mp h with rfl; simp [vb, vc, vd, ve]⟩⟩
    let C₂ : LinearClause (Fin 5) :=
      ⟨[vb + vd + AffineEq.eqFalse, vd + ve + AffineEq.eqFalse],
        ⟨0, by
          intro f hf; apply not_eval_res_ne
          rcases List.mem_cons.mp hf with rfl | h
          · simp [vb, vd]
          · rcases List.mem_singleton.mp h with rfl; simp [vd, ve]⟩⟩
    let C₃ : LinearClause (Fin 5) :=
      ⟨[vb + ve, vc + vd],
        ⟨fun i ↦ if i = 1 ∨ i = 2 then 1 else 0, by
          intro f hf; apply not_eval_res_ne
          rcases List.mem_cons.mp hf with rfl | h
          · simp [vb, ve]
          · rcases List.mem_singleton.mp h with rfl; simp [vc, vd]⟩⟩
    let f₁ : AffineEq (Fin 5) := vb + vc
    let f₂ : AffineEq (Fin 5) := va + vb + vd + AffineEq.eqFalse
    let f₃ : AffineEq (Fin 5) := vd + ve
    let f₄ : AffineEq (Fin 5) := vc + ve + AffineEq.eqFalse
    let C_learned : LinearClause (Fin 5) :=
      ⟨[vd + ve + AffineEq.eqFalse, vb + vc + AffineEq.eqFalse],
        ⟨0, by
          intro f hf; apply not_eval_res_ne
          rcases List.mem_cons.mp hf with rfl | h
          · simp [vd, ve]
          · rcases List.mem_singleton.mp h with rfl; simp [vb, vc]⟩⟩
    let Δ : XNF (Fin 5) := {C₁, C₂, C₃}
    let T : List (TrailEntry (Fin 5)) :=
      [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩, ⟨f₄, some C₂⟩]
    ∃ (hval : ValidTrail Δ T) (hbot : UnitPropBot (trailTotalSubspace T) C₃),
      IsAssertingClause ⟨T, hval, C₃, Or.inr (Or.inr rfl), hbot⟩ C_learned ∧
      UnitPropEq (levelSubspace T 1) C_learned (f₃ + AffineEq.eqFalse) := by
  intro va vb vc vd ve C₁ C₂ C₃ f₁ f₂ f₃ f₄ C_learned Δ T
  have hU0 : trailTotalSubspace ([] : List (TrailEntry (Fin 5))) = ⊥ := trailTotalSubspace_nil
  have hf1_n0 : f₁ ∉ trailTotalSubspace ([] : List (TrailEntry (Fin 5))) := by
    rw [hU0, Submodule.mem_bot]
    intro h
    have := congrArg (fun e ↦ AffineEq.residual (fun i ↦ if i = 1 then 1 else 0) e) h
    simp [f₁, vb, vc] at this
  have hf1_n1 : f₁ + AffineEq.eqFalse ∉ trailTotalSubspace ([] : List (TrailEntry (Fin 5))) := by
    rw [hU0, Submodule.mem_bot]
    intro h
    have := congrArg (fun e ↦ AffineEq.residual 0 e) h
    simp [f₁, vb, vc] at this
  have hV1 : ValidTrail Δ [⟨f₁, none⟩] := ValidTrail.decision .nil hf1_n0 hf1_n1
  have hcons1 : AffineEq.eqFalse ∉ trailTotalSubspace [⟨f₁, none⟩] := hV1.consistent
  have hT1_eval : ∀ x : Fin 5 → ZMod 2,
      (∀ g ∈ trailTotalSubspace [⟨f₁, none⟩], g.eval x) ↔ f₁.eval x := by
    intro x
    have hsp : trailTotalSubspace [⟨f₁, none⟩] = Submodule.span (ZMod 2) {f₁} := by
      have := trailTotalSubspace_append_singleton ([] : List (TrailEntry (Fin 5))) ⟨f₁, none⟩
      simpa [hU0] using this
    rw [hsp, eval_span_iff]
    simp
  have hf2_n0 : f₂ ∉ trailTotalSubspace [⟨f₁, none⟩] := by
    rw [← entails_iff_mem_of_consistent hcons1]
    intro h
    have h0 := h 0 ((hT1_eval 0).mpr
      (by rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc]))
    rw [AffineEq.eval_iff_residual_eq_zero] at h0
    simp [f₂, va, vb, vd] at h0
  have hf2_n1 : f₂ + AffineEq.eqFalse ∉ trailTotalSubspace [⟨f₁, none⟩] := by
    rw [← entails_iff_mem_of_consistent hcons1]
    intro h
    have h0 := h (fun i ↦ if i = 0 then 1 else 0) ((hT1_eval _).mpr
      (by rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc]))
    rw [AffineEq.eval_iff_residual_eq_zero] at h0
    simp [f₂, va, vb, vd] at h0
  have hV2 : ValidTrail Δ [⟨f₁, none⟩, ⟨f₂, none⟩] :=
    ValidTrail.decision hV1 hf2_n0 hf2_n1
  have hcons2 : AffineEq.eqFalse ∉ trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩] := hV2.consistent
  have hT2_eval : ∀ x : Fin 5 → ZMod 2,
      (∀ g ∈ trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩], g.eval x) ↔ f₁.eval x ∧ f₂.eval x := by
    intro x
    have hsp : trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩] =
        Submodule.span (ZMod 2) {f₁} ⊔ Submodule.span (ZMod 2) {f₂} := by
      have h1 : trailTotalSubspace [⟨f₁, none⟩] = Submodule.span (ZMod 2) {f₁} := by
        have := trailTotalSubspace_append_singleton ([] : List (TrailEntry (Fin 5))) ⟨f₁, none⟩
        simpa [hU0] using this
      rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩] : List (TrailEntry (Fin 5))) =
        [⟨f₁, none⟩] ++ [⟨f₂, none⟩] from rfl, trailTotalSubspace_append_singleton, h1]
    rw [hsp, ← Submodule.span_union, eval_span_iff]
    simp [and_comm]
  have hup3 : UnitPropEq (trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩]) C₁ f₃ := by
    rw [prop_semantic_eq hcons2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hC1
      rcases (hT2_eval x).mp hx with ⟨h1, h2⟩
      rw [AffineEq.eval_iff_residual_eq_zero] at h1 h2 ⊢
      simp only [f₁, f₂, f₃, map_add, AffineEq.residual_single, AffineEq.residual_eqFalse,
        add_zero, va, vb, vc, vd, ve] at h1 h2 ⊢
      rcases (LinearClause.eval_iff x C₁).mp hC1 with ⟨e, he, hex⟩
      rw [AffineEq.eval_iff_residual_eq_zero] at hex
      rcases List.mem_cons.mp he with rfl | hrest
      · simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, add_zero,
          va, vb, ve] at hex
        rcases AffineEq.zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
          (simp only [hx0, hx1, hx3, hx4] at h2 hex ⊢; revert h2 hex; decide)
      · rcases List.mem_singleton.mp hrest with rfl
        simp only [map_add, AffineEq.residual_single, add_zero, vb, vc, vd, ve] at hex
        rcases AffineEq.zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
          (simp only [hx1, hx2, hx3, hx4] at h1 hex ⊢; revert h1 hex; decide)
    · refine ⟨fun i ↦ if i = 0 then 1 else 0, (hT2_eval _).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc]
      · rw [AffineEq.eval_iff_residual_eq_zero]
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, f₂, va, vb, vd,
          add_zero]; decide
      · rw [LinearClause.eval_iff]
        refine ⟨va + vb + ve + AffineEq.eqFalse, List.mem_cons_self .., ?_⟩
        rw [AffineEq.eval_iff_residual_eq_zero]
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, va, vb, ve,
          add_zero]; decide
    · rw [← entails_iff_mem_of_consistent hcons2]
      intro h
      let x : Fin 5 → ZMod 2 := fun i ↦ if i = 0 ∨ i = 4 then 1 else 0
      have hx := h x ((hT2_eval x).mpr ⟨
        by rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₁, vb, vc],
        by
          rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₂, va, vb,
            vd, add_zero]; decide⟩)
      rw [AffineEq.eval_iff_residual_eq_zero] at hx
      simp [x, f₃, vd, ve] at hx
    · rw [← entails_iff_mem_of_consistent hcons2]
      intro h
      let x : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
      have hx := h x ((hT2_eval x).mpr ⟨
        by rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₁, vb, vc],
        by
          rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₂, va, vb,
            vd, add_zero]; decide⟩)
      rw [AffineEq.eval_iff_residual_eq_zero] at hx
      simp [x, f₃, vd, ve] at hx
  have hV3 : ValidTrail Δ [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] :=
    ValidTrail.propagate hV2 (Or.inl rfl) hup3
  have hcons3 : AffineEq.eqFalse ∉ trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] :=
    hV3.consistent
  have hT3_eval : ∀ x : Fin 5 → ZMod 2,
      (∀ g ∈ trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩], g.eval x) ↔
      f₁.eval x ∧ f₂.eval x ∧ f₃.eval x := by
    intro x
    rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] : List (TrailEntry (Fin 5))) =
      [⟨f₁, none⟩, ⟨f₂, none⟩] ++ [⟨f₃, some C₁⟩] from rfl, trailTotalSubspace_append_singleton]
    constructor
    · intro h
      have h12 := (hT2_eval x).mp (fun g hg ↦ h g (Submodule.mem_sup_left hg))
      exact ⟨h12.1, h12.2,
        h f₃ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))⟩
    · rintro ⟨h1, h2, h3⟩ g hg
      rcases mem_sup_span_singleton_iff.mp hg with hg12 | hgf3
      · exact (hT2_eval x).mpr ⟨h1, h2⟩ g hg12
      · simpa using AffineEq.eval_add_of_eval ((hT2_eval x).mpr ⟨h1, h2⟩ _ hgf3) h3
  have hup4 : UnitPropEq (trailTotalSubspace [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩]) C₂ f₄ := by
    rw [prop_semantic_eq hcons3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hC2
      rcases (hT3_eval x).mp hx with ⟨h1, _, h3⟩
      rw [AffineEq.eval_iff_residual_eq_zero] at h1 h3 ⊢
      simp only [f₁, f₃, f₄, map_add, AffineEq.residual_single, AffineEq.residual_eqFalse,
        add_zero, vb, vc, vd, ve] at h1 h3 ⊢
      rcases (LinearClause.eval_iff x C₂).mp hC2 with ⟨e, he, hex⟩
      rw [AffineEq.eval_iff_residual_eq_zero] at hex
      rcases List.mem_cons.mp he with rfl | hrest
      · simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, add_zero,
          vb, vd] at hex
        rcases AffineEq.zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
          (simp only [hx1, hx2, hx3, hx4] at h1 h3 hex ⊢; revert h1 h3 hex; decide)
      · rcases List.mem_singleton.mp hrest with rfl
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, add_zero,
          vd, ve] at hex
        exfalso
        rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
          (simp only [hx3, hx4] at h3 hex; revert h3 hex; decide)
    · let x : Fin 5 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
      refine ⟨x, (hT3_eval x).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [AffineEq.eval_iff_residual_eq_zero]
        simp only [map_add, AffineEq.residual_single, x, f₁, vb, vc, add_zero]; decide
      · rw [AffineEq.eval_iff_residual_eq_zero]
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₂, va, vb, vd,
          add_zero]; decide
      · rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₃, vd, ve]
      · rw [LinearClause.eval_iff]
        refine ⟨vb + vd + AffineEq.eqFalse, List.mem_cons_self .., ?_⟩
        rw [AffineEq.eval_iff_residual_eq_zero]
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, vb, vd,
          add_zero]; decide
    · rw [← entails_iff_mem_of_consistent hcons3]
      intro h
      let x : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
      have hx := h x ((hT3_eval x).mpr ⟨
        by rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₁, vb, vc],
        by
          rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₂, va, vb,
            vd, add_zero]; decide,
        by rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₃, vd, ve]⟩)
      rw [AffineEq.eval_iff_residual_eq_zero] at hx
      simp [x, f₄, vc, ve] at hx
    · rw [← entails_iff_mem_of_consistent hcons3]
      intro h
      let x : Fin 5 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
      have hx := h x ((hT3_eval x).mpr ⟨
        by
          rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, x, f₁, vb, vc, add_zero]; decide,
        by
          rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₂, va, vb,
            vd, add_zero]; decide,
        by rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₃, vd, ve]⟩)
      rw [AffineEq.eval_iff_residual_eq_zero] at hx
      simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₄, vc, ve,
        add_zero] at hx
      exact absurd hx (by decide)
  have hV4 : ValidTrail Δ T := ValidTrail.propagate hV3 (Or.inr (Or.inl rfl)) hup4
  have hcons4 : AffineEq.eqFalse ∉ trailTotalSubspace T := hV4.consistent
  have hT4_eval : ∀ x : Fin 5 → ZMod 2,
      (∀ g ∈ trailTotalSubspace T, g.eval x) ↔ f₁.eval x ∧ f₂.eval x ∧ f₃.eval x ∧ f₄.eval x := by
    intro x
    have hsp := trailTotalSubspace_append_singleton
      [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ⟨f₄, some C₂⟩
    rw [show T = [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ++ [⟨f₄, some C₂⟩] from rfl, hsp]
    constructor
    · intro h
      have h123 := (hT3_eval x).mp (fun g hg ↦ h g (Submodule.mem_sup_left hg))
      exact ⟨h123.1, h123.2.1, h123.2.2,
        h f₄ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))⟩
    · rintro ⟨h1, h2, h3, h4⟩ g hg
      rcases mem_sup_span_singleton_iff.mp hg with hg123 | hgf4
      · exact (hT3_eval x).mpr ⟨h1, h2, h3⟩ g hg123
      · simpa using AffineEq.eval_add_of_eval ((hT3_eval x).mpr ⟨h1, h2, h3⟩ _ hgf4) h4
  have hbot : UnitPropBot (trailTotalSubspace T) C₃ := by
    rw [prop_semantic_bot hcons4]
    intro x hx hC3
    rcases (hT4_eval x).mp hx with ⟨h1, _, h3, h4⟩
    rw [AffineEq.eval_iff_residual_eq_zero] at h1 h3 h4
    simp only [f₁, f₃, f₄, map_add, AffineEq.residual_single, AffineEq.residual_eqFalse,
      add_zero, vb, vc, vd, ve] at h1 h3 h4
    rcases (LinearClause.eval_iff x C₃).mp hC3 with ⟨e, he, hex⟩
    rw [AffineEq.eval_iff_residual_eq_zero] at hex
    rcases List.mem_cons.mp he with rfl | hrest
    · simp only [map_add, AffineEq.residual_single, add_zero, vb, ve] at hex
      rcases AffineEq.zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
        rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
        rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
        (simp only [hx1, hx2, hx4] at h1 h4 hex; revert h1 h4 hex; decide)
    · rcases List.mem_singleton.mp hrest with rfl
      simp only [map_add, AffineEq.residual_single, add_zero, vc, vd] at hex
      rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
        rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
        rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
        (simp only [hx2, hx3, hx4] at h3 h4 hex; revert h3 h4 hex; decide)
  let ct : ConflictTrail Δ := ⟨T, hV4, C₃, Or.inr (Or.inr rfl), hbot⟩
  have hmax1 : maxLevel ([⟨f₁, none⟩] : List (TrailEntry (Fin 5))) = 1 := by
    rw [show ([⟨f₁, none⟩] : List (TrailEntry (Fin 5))) = [] ++ [⟨f₁, none⟩] from rfl,
      maxLevel_append_singleton, maxLevel_nil]; simp
  have hmax2' : maxLevel ([⟨f₁, none⟩, ⟨f₂, none⟩] : List (TrailEntry (Fin 5))) = 2 := by
    rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩] : List (TrailEntry (Fin 5))) =
      [⟨f₁, none⟩] ++ [⟨f₂, none⟩] from rfl, maxLevel_append_singleton, hmax1]; simp
  have hmax3 :
      maxLevel ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] : List (TrailEntry (Fin 5))) = 2 := by
    rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] : List (TrailEntry (Fin 5))) =
      [⟨f₁, none⟩, ⟨f₂, none⟩] ++ [⟨f₃, some C₁⟩] from rfl, maxLevel_append_singleton, hmax2']
    simp
  have hmax2 : maxLevel T = 2 := by
    rw [show T = [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ++ [⟨f₄, some C₂⟩] from rfl,
      maxLevel_append_singleton, hmax3]; simp
  have hlp1 : levelPrefix T 1 = [⟨f₁, none⟩] := by
    rw [show T = [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ++ [⟨f₄, some C₂⟩] from rfl,
      levelPrefix_append_singleton, show maxLevel ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ++
        [⟨f₄, some C₂⟩]) = 2 from hmax2]
    simp only [Nat.not_ofNat_le_one, ↓reduceIte]
    rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] : List (TrailEntry (Fin 5))) =
      [⟨f₁, none⟩, ⟨f₂, none⟩] ++ [⟨f₃, some C₁⟩] from rfl, levelPrefix_append_singleton,
      show maxLevel ([⟨f₁, none⟩, ⟨f₂, none⟩] ++ [⟨f₃, some C₁⟩]) = 2 from hmax3]
    simp only [Nat.not_ofNat_le_one, ↓reduceIte]
    rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩] : List (TrailEntry (Fin 5))) =
      [⟨f₁, none⟩] ++ [⟨f₂, none⟩] from rfl, levelPrefix_append_singleton,
      show maxLevel ([⟨f₁, none⟩] ++ [⟨f₂, none⟩]) = 2 from hmax2']
    simp only [Nat.not_ofNat_le_one, ↓reduceIte]
    exact levelPrefix_of_ge_maxLevel (le_of_eq hmax1)
  have hls1 : levelSubspace T 1 = trailTotalSubspace [⟨f₁, none⟩] := by
    rw [levelSubspace_eq, hlp1]
  have hup_ass : UnitPropEq (levelSubspace T 1) C_learned (f₃ + AffineEq.eqFalse) := by
    rw [hls1, prop_semantic_eq hcons1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hCl
      have h1 := (hT1_eval x).mp hx
      rcases (LinearClause.eval_iff x C_learned).mp hCl with ⟨e, he, hex⟩
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hex
      · rcases List.mem_singleton.mp hrest with rfl
        exact ((AffineEq.eval_add_eqFalse x f₁).mp hex h1).elim
    · refine ⟨fun i ↦ if i = 3 then 1 else 0, (hT1_eval _).mpr ?_, ?_⟩
      · rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc]
      · rw [LinearClause.eval_iff]
        refine ⟨f₃ + AffineEq.eqFalse, List.mem_cons_self .., ?_⟩
        rw [AffineEq.eval_iff_residual_eq_zero]
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, f₃, vd, ve,
          add_zero]
        decide
    · rw [← entails_iff_mem_of_consistent hcons1]
      intro h
      have h0 := h 0 ((hT1_eval 0).mpr
      (by rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc]))
      rw [AffineEq.eval_iff_residual_eq_zero] at h0
      simp [f₃, vd, ve] at h0
    · rw [← entails_iff_mem_of_consistent hcons1]
      intro h
      have h0 := h (fun i ↦ if i = 3 then 1 else 0) ((hT1_eval _).mpr
        (by rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc]))
      rw [AffineEq.eval_iff_residual_eq_zero] at h0
      simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, f₃, vd, ve,
        add_zero] at h0
      exact absurd h0 (by decide)
  have hCl_le : C_learned.linneg ≤ trailTotalSubspace T := by
    rw [LinearClause.linneg_le_iff]
    intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · have : f₃ + AffineEq.eqFalse + AffineEq.eqFalse = f₃ := by simp
      rw [this]
      exact mem_trailTotalSubspace_of_mem (e := ⟨f₃, some C₁⟩) (by simp [T])
    · rcases List.mem_singleton.mp hrest with rfl
      have : f₁ + AffineEq.eqFalse + AffineEq.eqFalse = f₁ := by simp
      rw [this]
      exact mem_trailTotalSubspace_of_mem (e := ⟨f₁, none⟩) (by simp [T])
  have hCl_cl : ConflictLike ct.reasonClauses C_learned.linneg := by
    rw [conflictLike_iff]
    refine ⟨C_learned.linneg_consistent, ?_⟩
    have hCl_eval : ∀ x : Fin 5 → ZMod 2,
        (∀ g ∈ C_learned.linneg, g.eval x) ↔ f₁.eval x ∧ f₃.eval x := by
      intro x
      rw [← LinearClause.not_eval_iff_forall_linneg, LinearClause.eval_iff]
      simp [C_learned, f₁, f₃]
      tauto
    have hup_C2 : UnitPropEq C_learned.linneg C₂ f₄ := by
      rw [prop_semantic_eq C_learned.linneg_consistent]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx hC2
        rcases (hCl_eval x).mp hx with ⟨h1, h3⟩
        rw [AffineEq.eval_iff_residual_eq_zero] at h1 h3 ⊢
        simp only [f₁, f₃, f₄, map_add, AffineEq.residual_single, AffineEq.residual_eqFalse,
          add_zero, vb, vc, vd, ve] at h1 h3 ⊢
        rcases (LinearClause.eval_iff x C₂).mp hC2 with ⟨e, he, hex⟩
        rw [AffineEq.eval_iff_residual_eq_zero] at hex
        rcases List.mem_cons.mp he with rfl | hrest
        · simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, add_zero,
            vb, vd] at hex
          rcases AffineEq.zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
            rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
            rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
            rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
            (simp only [hx1, hx2, hx3, hx4] at h1 h3 hex ⊢; revert h1 h3 hex; decide)
        · rcases List.mem_singleton.mp hrest with rfl
          simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, add_zero,
            vd, ve] at hex
          exfalso
          rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
            rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
            (simp only [hx3, hx4] at h3 hex; revert h3 hex; decide)
      · let x : Fin 5 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
        refine ⟨x, (hCl_eval x).mpr ⟨?_, ?_⟩, ?_⟩
        · rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, x, f₁, vb, vc, add_zero]; decide
        · rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₃, vd, ve]
        · rw [LinearClause.eval_iff]
          refine ⟨vb + vd + AffineEq.eqFalse, List.mem_cons_self .., ?_⟩
          rw [AffineEq.eval_iff_residual_eq_zero]
          simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, vb, vd,
            add_zero]; decide
      · rw [← entails_iff_mem_of_consistent C_learned.linneg_consistent]
        intro h
        have h0 := h 0 ((hCl_eval 0).mpr ⟨
          by rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₁, vb, vc],
          by rw [AffineEq.eval_iff_residual_eq_zero]; simp [f₃, vd, ve]⟩)
        rw [AffineEq.eval_iff_residual_eq_zero] at h0
        simp [f₄, vc, ve] at h0
      · rw [← entails_iff_mem_of_consistent C_learned.linneg_consistent]
        intro h
        let x : Fin 5 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
        have hx := h x ((hCl_eval x).mpr ⟨
          by
            rw [AffineEq.eval_iff_residual_eq_zero]
            simp only [map_add, AffineEq.residual_single, x, f₁, vb, vc, add_zero]; decide,
          by rw [AffineEq.eval_iff_residual_eq_zero]; simp [x, f₃, vd, ve]⟩)
        rw [AffineEq.eval_iff_residual_eq_zero] at hx
        simp only [map_add, AffineEq.residual_single, AffineEq.residual_eqFalse, x, f₄, vc, ve,
          add_zero] at hx
        exact absurd hx (by decide)
    have hC2_mem : C₂ ∈ ct.reasonClauses :=
      (ConflictTrail.mem_reasonClauses_iff ..).mpr (Or.inr ⟨⟨f₄, some C₂⟩, by simp [ct, T], rfl⟩)
    have hC3_mem : C₃ ∈ ct.reasonClauses :=
      (ConflictTrail.mem_reasonClauses_iff ..).mpr (Or.inl rfl)
    have hbot_C3 : UnitPropBot (C_learned.linneg ⊔ Submodule.span (ZMod 2) {f₄}) C₃ := by
      have hcons' :=
        (consistent_sup_singleton_iff C_learned.linneg_consistent f₄).mpr hup_C2.add_eqFalse_notMem
      rw [prop_semantic_bot hcons']
      intro x hx hC3
      have h13 := (hCl_eval x).mp (fun g hg ↦ hx g (Submodule.mem_sup_left hg))
      have h4 : f₄.eval x :=
        hx f₄ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      rcases h13 with ⟨h1, h3⟩
      rw [AffineEq.eval_iff_residual_eq_zero] at h1 h3 h4
      simp only [f₁, f₃, f₄, map_add, AffineEq.residual_single, AffineEq.residual_eqFalse,
        add_zero, vb, vc, vd, ve] at h1 h3 h4
      rcases (LinearClause.eval_iff x C₃).mp hC3 with ⟨e, he, hex⟩
      rw [AffineEq.eval_iff_residual_eq_zero] at hex
      rcases List.mem_cons.mp he with rfl | hrest
      · simp only [map_add, AffineEq.residual_single, add_zero, vb, ve] at hex
        rcases AffineEq.zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
          (simp only [hx1, hx2, hx4] at h1 h4 hex; revert h1 h4 hex; decide)
      · rcases List.mem_singleton.mp hrest with rfl
        simp only [map_add, AffineEq.residual_single, add_zero, vc, vd] at hex
        rcases AffineEq.zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 3) with hx3 | hx3 <;>
          rcases AffineEq.zmod2_eq_zero_or_one (x 4) with hx4 | hx4 <;>
          (simp only [hx2, hx3, hx4] at h3 h4 hex; revert h3 h4 hex; decide)
    exact (UPStep.eq hC2_mem hup_C2).toUPReach.trans (UPStep.bot hC3_mem hbot_C3).toUPReach
  have hnot0 : ¬ UnitPropagates (levelSubspace T 0) C_learned := by
    have hlp0 : levelPrefix T 0 = [] := by
      rw [show T = [⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ++ [⟨f₄, some C₂⟩] from rfl,
        levelPrefix_append_singleton, show maxLevel ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] ++
          [⟨f₄, some C₂⟩]) = 2 from hmax2]
      simp only [show ¬ (2 ≤ 0) by decide, ↓reduceIte]
      rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩, ⟨f₃, some C₁⟩] : List (TrailEntry (Fin 5))) =
        [⟨f₁, none⟩, ⟨f₂, none⟩] ++ [⟨f₃, some C₁⟩] from rfl, levelPrefix_append_singleton,
        show maxLevel ([⟨f₁, none⟩, ⟨f₂, none⟩] ++ [⟨f₃, some C₁⟩]) = 2 from hmax3]
      simp only [show ¬ (2 ≤ 0) by decide, ↓reduceIte]
      rw [show ([⟨f₁, none⟩, ⟨f₂, none⟩] : List (TrailEntry (Fin 5))) =
        [⟨f₁, none⟩] ++ [⟨f₂, none⟩] from rfl, levelPrefix_append_singleton,
        show maxLevel ([⟨f₁, none⟩] ++ [⟨f₂, none⟩]) = 2 from hmax2']
      simp only [show ¬ (2 ≤ 0) by decide, ↓reduceIte]
      rw [show ([⟨f₁, none⟩] : List (TrailEntry (Fin 5))) = [] ++ [⟨f₁, none⟩] from rfl,
        levelPrefix_append_singleton, show maxLevel ([] ++ [⟨f₁, none⟩]) = 1 from hmax1]
      simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, levelPrefix_nil]
    have hls0 : levelSubspace T 0 = ⊥ := by rw [levelSubspace_eq, hlp0, hU0]
    rw [hls0, unitPropagates_iff]
    rintro (hbot0 | ⟨g, hg⟩)
    · have hf3_in : f₃ ∈ C_learned.linneg := by
        simpa using LinearClause.add_eqFalse_mem_linneg (C := C_learned) (List.mem_cons_self ..)
      have hmem : f₃ ∈ (⊥ : Submodule (ZMod 2) (AffineEq (Fin 5))) := hbot0.le hf3_in
      rw [Submodule.mem_bot] at hmem
      have := congrArg (fun e ↦ AffineEq.residual (fun i ↦ if i = 3 then 1 else 0) e) hmem
      simp [f₃, vd, ve] at this
    · have hf3_in : f₃ ∈ C_learned.linneg := by
        simpa using LinearClause.add_eqFalse_mem_linneg (C := C_learned) (List.mem_cons_self ..)
      have hf1_in : f₁ ∈ C_learned.linneg := by
        simpa using LinearClause.add_eqFalse_mem_linneg (C := C_learned)
          (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have hf3_mem : f₃ ∈ Submodule.span (ZMod 2) {g + AffineEq.eqFalse} := by
        simpa using hg.le_sup hf3_in
      have hf1_mem : f₁ ∈ Submodule.span (ZMod 2) {g + AffineEq.eqFalse} := by
        simpa using hg.le_sup hf1_in
      rw [Submodule.mem_span_singleton] at hf3_mem hf1_mem
      rcases hf3_mem with ⟨c3, hc3⟩
      rcases hf1_mem with ⟨c1, hc1⟩
      rcases AffineEq.zmod2_eq_zero_or_one c3 with rfl | rfl
      · simp only [zero_smul] at hc3
        have := congrArg (fun e ↦ AffineEq.residual (fun i ↦ if i = 3 then 1 else 0) e) hc3
        simp [f₃, vd, ve] at this
      · rcases AffineEq.zmod2_eq_zero_or_one c1 with rfl | rfl
        · simp only [zero_smul] at hc1
          have := congrArg (fun e ↦ AffineEq.residual (fun i ↦ if i = 1 then 1 else 0) e) hc1
          simp [f₁, vb, vc] at this
        · simp only [one_smul] at hc3 hc1
          have heq : f₁ = f₃ := hc1.symm.trans hc3
          have := congrArg (fun e ↦ AffineEq.residual (fun i ↦ if i = 1 then 1 else 0) e) heq
          simp [f₁, f₃, vb, vc, vd, ve] at this
  refine ⟨hV4, hbot,
    (isAssertingClause_iff ..).mpr
      ⟨(isConflictClause_iff ..).mpr ⟨hCl_le, hCl_cl⟩, 1, by dsimp only; omega,
        (isAssertingLevel_iff ..).mpr
          ⟨(unitPropagates_iff ..).mpr (Or.inr ⟨_, hup_ass⟩), fun j hj ↦ ?_⟩⟩,
    hup_ass⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact hnot0

end Papers.arxiv_2605_15002
