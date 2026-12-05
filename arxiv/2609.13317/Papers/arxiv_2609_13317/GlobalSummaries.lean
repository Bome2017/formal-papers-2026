module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.CatalogueCompleteness
public import Papers.arxiv_2609_13317.Independence
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Global Closed-Set Counts, Hodkinson's Boundary Classification, and Basis Remarks

This module formalizes the remaining claims of Sections 11 and 12 of `arXiv:2609.13317v1`:
- **Hodkinson's finite-set antichain boundary theorem** (Remark 11.2): for any finite universe
  `α` and any satisfiability predicate `Sat : Finset α → Prop` (closed downward under subsets), if
  `C` is an inclusion-antichain of satisfiable subsets and every inclusion-minimal subset `D` not
  contained in any member of `C` is unsatisfiable, then `C` is precisely the family of maximal
  satisfiable subsets and those minimal un-covered subsets are precisely the minimal unsatisfiable
  subsets.
- **Boundary-vs-entailment separation** (Remark 11.2): `P3 + P13` is contained uniquely among
  `M1`--`M6` in `M1`, and `P7 ∈ M1`, yet `P3 + P13` does not entail `P7`
  (`¬ Entails {.p3, .p13} .p7`).
- **Global Horn-closed subset counts** (Section 11): there are exactly `358` distinct subsets
  of `{P1, ..., P15}` closed under the explosive Horn consequence operator (`357` consistent
  Horn-closed subsets and `1` explosive all-properties closure `Set.univ`), proved via a short-
  circuited binary tree counter `countPow2Masks` and `finsetMask` / `maskToFinset` between
  `Finset RelProperty` and `[0, 32768)`.
- **Derived degeneracy & basis remarks** (Section 12): derived structural laws
  (`hornInconsistent_p1_p6`) and explicit basis derivability (`hornProvable_p11_mem`).

## Main declarations

- `hodkinson_mcs_mis_classification`, `p3_p13_subset_mcs1_only`,
  `p3_p13_subset_mcs1_not_entails_p7`.
- `ExplosiveHornClosure`, `finsetMask`, `maskToFinset`, `fastConsistentClosedMask`,
  `countPow2Masks`, `countPow2Masks_spec`, `card_consistent_hornClosed_eq`,
  `card_hornClosed_eq`, `consistent_hornClosed_card_357`, `hornClosed_card_358`.
- `hornInconsistent_p1_p6`, `hornProvable_p11_mem`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`
  (, Remark 11.2, Section 11, ):
  `hodkinson_mcs_mis_classification`, `p3_p13_subset_mcs1_only`,
  `p3_p13_subset_mcs1_not_entails_p7`, `ExplosiveHornClosure`, `finsetMask`, `maskToFinset`,
  `fastConsistentClosedMask`, `countPow2Masks`, `countPow2Masks_spec`,
  `card_consistent_hornClosed_eq`, `card_hornClosed_eq`, `consistent_hornClosed_card_357`,
  `hornClosed_card_358`, `hornInconsistent_p1_p6`, `hornProvable_p11_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel RelProperty

universe u

/-! ### Remark 11.2: Hodkinson's general finite-set MCS/MIS boundary theorem -/

section HodkinsonClassification

/-- **Hodkinson's finite-set antichain boundary theorem** (Remark 11.2):
Let `U : Finset α` be a finite universe, let `Sat : Finset α → Prop` be downward-closed under
subset inclusion, let `C : Set (Finset α)` be an inclusion-antichain of `Sat`-satisfiable subsets
of `U`, and let `D : Set (Finset α)` consist of the inclusion-minimal subsets of `U` not
contained in any member of `C`. If every member of `D` is unsatisfiable (`¬ Sat B`), then:
1. `C` is precisely the family of inclusion-maximal `Sat`-satisfiable subsets of `U`;
2. `D` is precisely the family of inclusion-minimal `Sat`-unsatisfiable subsets of `U`. -/
theorem hodkinson_mcs_mis_classification {α : Type u} (U : Finset α)
    (Sat : Finset α → Prop)
    (hdown : ∀ ⦃A B : Finset α⦄, A ⊆ B → Sat B → Sat A)
    (C D : Set (Finset α))
    (hCin : ∀ M ∈ C, M ⊆ U)
    (hCsat : ∀ M ∈ C, Sat M)
    (hCanti : ∀ ⦃M₁ M₂ : Finset α⦄, M₁ ∈ C → M₂ ∈ C → M₁ ⊆ M₂ → M₁ = M₂)
    (hDdef : ∀ B : Finset α, B ∈ D ↔
      (B ⊆ U ∧ (∀ M ∈ C, ¬ (B ⊆ M)) ∧
        ∀ Γ : Finset α, Γ ⊆ U → (∀ M ∈ C, ¬ (Γ ⊆ M)) → Γ ⊆ B → Γ = B))
    (hDunsat : ∀ B ∈ D, ¬ Sat B) :
    (∀ M : Finset α, M ⊆ U →
      (M ∈ C ↔ (Sat M ∧ ∀ Γ : Finset α, Γ ⊆ U → Sat Γ → M ⊆ Γ → Γ = M))) ∧
    (∀ B : Finset α, B ⊆ U →
      (B ∈ D ↔ (¬ Sat B ∧ ∀ Γ : Finset α, Γ ⊆ U → ¬ Sat Γ → Γ ⊆ B → Γ = B))) := by
  classical
  have hnot_covered_of_unsat : ∀ Γ : Finset α, ¬ Sat Γ → ∀ M ∈ C, ¬ (Γ ⊆ M) :=
    fun Γ hΓ M hM hsub ↦ hΓ (hdown hsub (hCsat M hM))
  have hsat_covered : ∀ S : Finset α, S ⊆ U → Sat S → ∃ M ∈ C, S ⊆ M := by
    intro S hSU hSat
    by_contra hnone
    push Not at hnone
    have hexMin : ∃ B ⊆ S, (∀ M ∈ C, ¬ (B ⊆ M)) ∧
        ∀ Γ ⊆ B, (∀ M ∈ C, ¬ (Γ ⊆ M)) → Γ = B := by
      let cand : Finset (Finset α) := S.powerset.filter fun T ↦ ∀ M ∈ C, ¬ (T ⊆ M)
      have hnon : cand.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        Finset.Subset.rfl, hnone⟩⟩
      obtain ⟨B, hBmin⟩ := Finset.exists_minimalFor id cand hnon
      have hBmem : B ∈ cand := hBmin.prop
      rw [Finset.mem_filter, Finset.mem_powerset] at hBmem
      refine ⟨B, hBmem.1, hBmem.2, fun Γ hΓB hΓcov ↦ ?_⟩
      have hΓmem : Γ ∈ cand := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hΓB.trans hBmem.1), hΓcov⟩
      exact Finset.Subset.antisymm hΓB (hBmin.2 hΓmem hΓB)
    obtain ⟨B, hBS, hBcov, hBmin⟩ := hexMin
    have hBD : B ∈ D := (hDdef B).mpr
      ⟨hBS.trans hSU, hBcov, fun Γ _ hΓcov hΓB ↦ hBmin Γ hΓB hΓcov⟩
    exact hDunsat B hBD (hdown hBS hSat)
  refine ⟨fun M hMU ↦ ⟨fun hM ↦ ⟨hCsat M hM, fun Γ hΓU hΓ hMΓ ↦ ?_⟩, fun ⟨hMsat, hMmax⟩ ↦ ?_⟩,
    fun B hBU ↦ ⟨fun hB ↦ ⟨hDunsat B hB, fun Γ hΓU hΓ hΓB ↦ ?_⟩, fun ⟨hBunsat, hBmin⟩ ↦ ?_⟩⟩
  · obtain ⟨M', hM', hΓM'⟩ := hsat_covered Γ hΓU hΓ
    have heq : M = M' := hCanti hM hM' (hMΓ.trans hΓM')
    exact Finset.Subset.antisymm (heq ▸ hΓM') hMΓ
  · obtain ⟨M', hM', hMM'⟩ := hsat_covered M hMU hMsat
    exact (hMmax M' (hCin M' hM') (hCsat M' hM') hMM').symm ▸ hM'
  · exact ((hDdef B).mp hB).2.2 Γ hΓU (hnot_covered_of_unsat Γ hΓ) hΓB
  · refine (hDdef B).mpr ⟨hBU, hnot_covered_of_unsat B hBunsat, fun Γ hΓU hΓcov hΓB ↦ ?_⟩
    by_cases hΓsat : Sat Γ
    · obtain ⟨M, hM, hΓM⟩ := hsat_covered Γ hΓU hΓsat
      exact False.elim (hΓcov M hM hΓM)
    · exact hBmin Γ hΓU hΓsat hΓB

/-- Separation example from Remark 11.2: among `M1`--`M6`, only `mcs1` contains `{.p3, .p13}`,
and `.p7 ∈ mcs1`, yet `{.p3, .p13}` does not entail `.p7` (`not_entails_p3_p13_p7`). -/
theorem p3_p13_subset_mcs1_only :
    ({.p3, .p13} ⊆ mcs1) ∧ (∀ M ∈ mcsList, {.p3, .p13} ⊆ M → M = mcs1) ∧ (.p7 ∈ mcs1) := by
  refine ⟨?_, fun M hM hsub ↦ ?_, by simp⟩
  · rintro p (rfl | rfl) <;> simp
  · simp only [mcsList_def, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · have hp13 : RelProperty.p13 ∈ mcs2 := hsub (Set.mem_insert_of_mem _ rfl)
      simp at hp13
    · have hp13 : RelProperty.p13 ∈ mcs3 := hsub (Set.mem_insert_of_mem _ rfl)
      simp at hp13
    · have hp13 : RelProperty.p13 ∈ mcs4 := hsub (Set.mem_insert_of_mem _ rfl)
      simp at hp13
    · have hp13 : RelProperty.p13 ∈ mcs5 := hsub (Set.mem_insert_of_mem _ rfl)
      simp at hp13
    · have hp3 : RelProperty.p3 ∈ mcs6 := hsub (Set.mem_insert _ _)
      simp at hp3

/-- Remark 11.2 boundary-vs-entailment witness: `P3 + P13` is contained in `M1` alone, and
`P7 ∈ M1`, yet `P3 + P13` does not semantically entail `P7`. -/
theorem p3_p13_subset_mcs1_not_entails_p7 :
    ({.p3, .p13} ⊆ mcs1) ∧ (∀ M ∈ mcsList, {.p3, .p13} ⊆ M → M = mcs1) ∧
      (.p7 ∈ mcs1) ∧ ¬ Entails.{u} {.p3, .p13} .p7 :=
  ⟨p3_p13_subset_mcs1_only.1, p3_p13_subset_mcs1_only.2.1, p3_p13_subset_mcs1_only.2.2,
    not_entails_p3_p13_p7.{u}⟩

end HodkinsonClassification

/-! ### Section 11: Exact count of Horn-closed property subsets (358 total, 357 consistent) -/

section ClosedSubsetCounts

/-- Explosive Horn closure operator on property subsets `S : Set RelProperty`: returns `Set.univ`
when `HornInconsistent S` and `HornClosure S` otherwise. -/
noncomputable def ExplosiveHornClosure (S : Set RelProperty) : Set RelProperty :=
  @ite (Set RelProperty) (HornInconsistent S) (Classical.propDecidable _) Set.univ (HornClosure S)

/-- Definitional expansion of `ExplosiveHornClosure`. -/
lemma explosiveHornClosure_def (S : Set RelProperty) :
    ExplosiveHornClosure S =
      @ite (Set RelProperty) (HornInconsistent S) (Classical.propDecidable _) Set.univ
        (HornClosure S) := rfl

private lemma foldl_or_finset_spec (L : List RelProperty) (S : Finset RelProperty)
    (init : Nat) (hinit : init < 2 ^ 15) :
    (L.foldl (fun acc p ↦ if p ∈ S then acc ||| (1 <<< p.bitIdx) else acc) init) < 2 ^ 15 ∧
      ∀ k, (L.foldl (fun acc p ↦ if p ∈ S then acc ||| (1 <<< p.bitIdx) else acc) init).testBit
          k =
        (init.testBit k || decide (∃ p ∈ L, p ∈ S ∧ p.bitIdx = k)) := by
  induction L generalizing init with
  | nil => exact ⟨hinit, fun k ↦ by simp⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    split_ifs with hpS
    · have hlt_bit : (1 <<< p.bitIdx) < 2 ^ 15 := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) p.bitIdx_lt
      have hstep_lt : (init ||| (1 <<< p.bitIdx)) < 2 ^ 15 := Nat.or_lt_two_pow hinit hlt_bit
      obtain ⟨hlt, hbit⟩ := ih (init ||| (1 <<< p.bitIdx)) hstep_lt
      refine ⟨hlt, fun k ↦ ?_⟩
      rw [hbit k, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hpk : p.bitIdx = k
      · subst hpk; simp [hpS]
      · have hle_or : ¬ (p.bitIdx ≤ k) ∨ p.bitIdx < k := by omega
        rcases hle_or with hnotle | hlt
        · simp [hnotle, hpk]
        · have hsubpos : 0 < k - p.bitIdx := Nat.sub_pos_of_lt hlt
          have h1lt : 1 < 2 ^ (k - p.bitIdx) := Nat.one_lt_two_pow (Nat.ne_of_gt hsubpos)
          simp [Nat.testBit_lt_two_pow h1lt, hpk]
    · obtain ⟨hlt, hbit⟩ := ih init hinit
      refine ⟨hlt, fun k ↦ ?_⟩
      rw [hbit k]
      simp [hpS]

/-- Encode a `Finset RelProperty` as its 15-bit mask `< 32768`. -/
def finsetMask (S : Finset RelProperty) : Nat :=
  allRelProperties.foldl (fun acc p ↦ if p ∈ S then acc ||| (1 <<< p.bitIdx) else acc) 0

private lemma finsetMask_lt (S : Finset RelProperty) : finsetMask S < 32768 :=
  (foldl_or_finset_spec allRelProperties S 0 (by decide)).1

private lemma testBit_finsetMask_iff (S : Finset RelProperty) (p : RelProperty) :
    (finsetMask S).testBit p.bitIdx = true ↔ p ∈ S := by
  have h := (foldl_or_finset_spec allRelProperties S 0 (by decide)).2 p.bitIdx
  rw [finsetMask, h]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq,
    RelProperty.bitIdx_injective.eq_iff]
  exact ⟨fun ⟨q, _, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨p, mem_allRelProperties p, hp, rfl⟩⟩

private lemma finsetMask_eq_theoryMask (S : Finset RelProperty) :
    finsetMask S = theoryMask (S : Set RelProperty) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · obtain ⟨p, rfl⟩ := exists_relProperty_bitIdx hk
    apply Bool.eq_iff_iff.mpr
    rw [testBit_finsetMask_iff, testBit_theoryMask_iff]
    rfl
  · have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (finsetMask_lt S) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (theoryMask_lt (S : Set RelProperty)) hpow)]

/-- Decode a natural number mask `m` to the corresponding `Finset RelProperty`. -/
def maskToFinset (m : Nat) : Finset RelProperty :=
  (allRelProperties.filter fun p ↦ m.testBit p.bitIdx).toFinset

private lemma mem_maskToFinset_iff {m : Nat} {p : RelProperty} :
    p ∈ maskToFinset m ↔ m.testBit p.bitIdx = true := by
  simp [maskToFinset, mem_allRelProperties p]

private lemma maskToFinset_finsetMask (S : Finset RelProperty) :
    maskToFinset (finsetMask S) = S := by
  ext p
  rw [mem_maskToFinset_iff, testBit_finsetMask_iff]

private lemma finsetMask_maskToFinset {m : Nat} (hm : m < 32768) :
    finsetMask (maskToFinset m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · obtain ⟨p, rfl⟩ := exists_relProperty_bitIdx hk
    apply Bool.eq_iff_iff.mpr
    rw [testBit_finsetMask_iff, mem_maskToFinset_iff]
  · have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (finsetMask_lt (maskToFinset m)) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)]

/-- Pass-1 short-circuited Boolean test detecting consistent Horn-closed 15-bit masks. -/
def fastConsistentClosedMask (m : Nat) : Bool :=
  let s1 := fastStepMask m
  if (s1 &&& 32767) != m then false
  else
    let c := fastClosureMask m
    (!c.testBit 16) && ((c &&& 32767) == m)

private lemma fastStepMask_le_fastClosureMask_bit {m k : Nat}
    (h : (fastStepMask m).testBit k = true) :
    (fastClosureMask m).testBit k = true := by
  rw [fastClosureMask_eq, fastStepMask_eq, hornClosureMask_def, hornClosureLoop_succ] at *
  dsimp only
  split_ifs with heq
  · rwa [beq_iff_eq.mp heq] at h
  · exact hornClosureLoop_mono 16 (hornStepMask m) k h

private lemma testBit_32767_iff (k : Nat) : (32767 : Nat).testBit k = true ↔ k < 15 := by
  by_cases hk : k < 15
  · refine iff_of_true ?_ hk
    obtain ⟨p, rfl⟩ := exists_relProperty_bitIdx hk
    cases p <;> decide
  · refine iff_of_false ?_ hk
    have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)
    have hfalse := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 32767 < 2 ^ 15) hpow)
    simp [hfalse]

private lemma fastConsistentClosedMask_iff {m : Nat} (hm : m < 32768) :
    fastConsistentClosedMask m = true ↔
      (fastClosureMask m).testBit 16 = false ∧ (fastClosureMask m &&& 32767) = m := by
  unfold fastConsistentClosedMask
  dsimp only
  refine ⟨fun h ↦ ?_, fun ⟨hnotbot, heq⟩ ↦ ?_⟩
  · by_cases hne : ((fastStepMask m &&& 32767) != m) = true
    · simp only [hne, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at h
      exact h
  · have hs1 : (fastStepMask m &&& 32767) = m := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 15
      · have h32767 : (32767 : Nat).testBit k = true := (testBit_32767_iff k).mpr hk
        apply Bool.eq_iff_iff.mpr
        rw [Nat.testBit_and, h32767, Bool.and_true]
        refine ⟨fun hbit ↦ ?_, fun hmbit ↦ ?_⟩
        · have hcl : (fastClosureMask m).testBit k = true :=
            fastStepMask_le_fastClosureMask_bit hbit
          have hand : (fastClosureMask m &&& 32767).testBit k = true := by
            rw [Nat.testBit_and, hcl, h32767, Bool.and_true]
          rwa [heq] at hand
        · rw [fastStepMask_eq, hornStepMask_def]
          exact foldl_fireRule_mono hornRules m k hmbit
      · have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)
        have h32767 : (32767 : Nat).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 32767 < 2 ^ 15) hpow)
        have hm0 : m.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)
        simp [Nat.testBit_and, h32767, hm0]
    have hnotne : ((fastStepMask m &&& 32767) != m) = false := by
      simp [bne, hs1]
    simp only [hnotne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq]
    exact ⟨hnotbot, heq⟩

private lemma consistent_closed_finset_iff (S : Finset RelProperty) :
    (ExplosiveHornClosure (S : Set RelProperty) = (S : Set RelProperty) ∧
        ¬ HornInconsistent (S : Set RelProperty)) ↔
      fastConsistentClosedMask (finsetMask S) = true := by
  classical
  rw [fastConsistentClosedMask_iff (finsetMask_lt S), finsetMask_eq_theoryMask,
    fastClosureMask_eq]
  refine ⟨fun ⟨heq, hnotbot⟩ ↦ ⟨?_, ?_⟩, fun ⟨hnotbot, heq⟩ ↦ ?_⟩
  · exact Bool.eq_false_iff.mpr fun h ↦ hnotbot ((hornInconsistent_iff_testBit _).mpr h)
  · have hcl : HornClosure (S : Set RelProperty) = (S : Set RelProperty) := by
      rw [explosiveHornClosure_def] at heq
      simpa only [hnotbot, ↓reduceIte] using heq
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 15
    · obtain ⟨p, rfl⟩ := exists_relProperty_bitIdx hk
      have h32767 : (32767 : Nat).testBit p.bitIdx = true := (testBit_32767_iff p.bitIdx).mpr hk
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_and, h32767, Bool.and_true, ← mem_hornClosure_iff_testBit,
        testBit_theoryMask_iff]
      exact Set.ext_iff.mp hcl p
    · have hpow : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)
      have h32767 : (32767 : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 32767 < 2 ^ 15) hpow)
      have hm0 : (theoryMask (S : Set RelProperty)).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (theoryMask_lt _) hpow)
      simp [Nat.testBit_and, h32767, hm0]
  · have hbot : ¬ HornInconsistent (S : Set RelProperty) := by
      rw [hornInconsistent_iff_testBit]
      exact Bool.eq_false_iff.mp hnotbot
    refine ⟨?_, hbot⟩
    rw [explosiveHornClosure_def]
    simp only [hbot, ↓reduceIte]
    ext p
    have hp15 : p.bitIdx < 15 := p.bitIdx_lt
    have h32767 : (32767 : Nat).testBit p.bitIdx = true := (testBit_32767_iff p.bitIdx).mpr hp15
    have htb := congrArg (fun x ↦ x.testBit p.bitIdx) heq
    rw [Nat.testBit_and, h32767, Bool.and_true] at htb
    have hiff : (hornClosureMask (theoryMask (S : Set RelProperty))).testBit p.bitIdx = true ↔
        (theoryMask (S : Set RelProperty)).testBit p.bitIdx = true := by
      rw [htb]
    rw [← mem_hornClosure_iff_testBit, testBit_theoryMask_iff] at hiff
    exact hiff

/-- Binary tree counter summing the number of `m ∈ [base, base + 2^d)` where `f m = true`. -/
def countPow2Masks : Nat → Nat → (Nat → Bool) → Nat
  | 0, base, f => if f base then 1 else 0
  | d + 1, base, f => countPow2Masks d base f + countPow2Masks d (base + (1 <<< d)) f

/-- Exact equivalence between `countPow2Masks d base f` and the filtered `Finset.Ico` card. -/
theorem countPow2Masks_spec (d base : Nat) (f : Nat → Bool) :
    countPow2Masks d base f =
      ((Finset.Ico base (base + (1 <<< d))).filter fun m ↦ f m = true).card := by
  induction d generalizing base with
  | zero =>
    have hpow : (1 <<< 0 : Nat) = 1 := rfl
    rw [countPow2Masks, hpow, Nat.Ico_succ_singleton]
    by_cases hf : f base = true
    · simp only [Finset.filter_singleton, hf, ↓reduceIte, Finset.card_singleton]
    · have hf0 : f base = false := Bool.eq_false_iff.mpr hf
      simp [hf0, Finset.filter_singleton]
  | succ d ih =>
    rw [countPow2Masks, ih base, ih (base + (1 <<< d))]
    have h1 : base ≤ base + (1 <<< d) := Nat.le_add_right base (1 <<< d)
    have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, pow_succ, mul_two]
    have h2 : base + (1 <<< d) ≤ base + (1 <<< (d + 1)) := by omega
    have hadd : base + (1 <<< d) + (1 <<< d) = base + (1 <<< (d + 1)) := by omega
    rw [hadd]
    have hdisj :
        Disjoint
          ((Finset.Ico base (base + (1 <<< d))).filter fun m ↦ f m = true)
          ((Finset.Ico (base + (1 <<< d)) (base + (1 <<< (d + 1)))).filter fun m ↦
            f m = true) :=
      Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive base _ _)
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
      Finset.Ico_union_Ico_eq_Ico h1 h2]

private theorem consistentClosedCount_q0 :
    countPow2Masks 13 0 fastConsistentClosedMask = 53 := by
  decide

private theorem consistentClosedCount_q1 :
    countPow2Masks 13 8192 fastConsistentClosedMask = 77 := by
  decide

private theorem consistentClosedCount_q2 :
    countPow2Masks 13 16384 fastConsistentClosedMask = 75 := by
  decide

private theorem consistentClosedCount_q3 :
    countPow2Masks 13 24576 fastConsistentClosedMask = 152 := by
  decide

private theorem consistentClosedCount_all :
    countPow2Masks 15 0 fastConsistentClosedMask = 357 := by
  have h14_0 : countPow2Masks 14 0 fastConsistentClosedMask = 130 := by
    rw [countPow2Masks, show 0 + 1 <<< 13 = 8192 by decide,
      consistentClosedCount_q0, consistentClosedCount_q1]
  have h14_1 : countPow2Masks 14 16384 fastConsistentClosedMask = 227 := by
    rw [countPow2Masks, show 16384 + 1 <<< 13 = 24576 by decide,
      consistentClosedCount_q2, consistentClosedCount_q3]
  rw [countPow2Masks, show 0 + 1 <<< 14 = 16384 by decide, h14_0, h14_1]

/-- There are exactly `357` consistent Horn-closed subsets of `RelProperty` (Section 11). -/
theorem card_consistent_hornClosed_eq :
    Nat.card
      {S : Set RelProperty | ExplosiveHornClosure S = S ∧ IsConsistent.{u} S} = 357 := by
  classical
  let fFin : Finset (Finset RelProperty) :=
    Finset.univ.filter fun S ↦
      ExplosiveHornClosure (S : Set RelProperty) = (S : Set RelProperty) ∧
        ¬ HornInconsistent (S : Set RelProperty)
  have hsetEq :
      {S : Set RelProperty | ExplosiveHornClosure S = S ∧ IsConsistent.{u} S} =
        ((Finset.image (fun S : Finset RelProperty ↦ (S : Set RelProperty)) fFin :
          Finset (Set RelProperty)) : Set (Set RelProperty)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, isConsistent_iff_not_hornInconsistent.{u},
      fFin]
    refine ⟨fun ⟨hcl, hnotbot⟩ ↦ ?_, fun ⟨T, ⟨hcl, hnotbot⟩, hTS⟩ ↦ hTS ▸ ⟨hcl, hnotbot⟩⟩
    refine ⟨S.toFinset, ⟨?_, ?_⟩, Set.coe_toFinset S⟩
    · simpa [Set.coe_toFinset] using hcl
    · simpa [Set.coe_toFinset] using hnotbot
  rw [hsetEq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Finset.coe_injective]
  have hbij :
      fFin.card =
        ((Finset.Ico 0 32768).filter fun m ↦ fastConsistentClosedMask m = true).card := by
    refine Finset.card_bij (fun S _ ↦ finsetMask S) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_)
      (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, fFin] at hS
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.zero_le _, finsetMask_lt S⟩, (consistent_closed_finset_iff S).mp hS⟩
    · have := congrArg maskToFinset h
      rwa [maskToFinset_finsetMask, maskToFinset_finsetMask] at this
    · rw [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨maskToFinset m, ?_, finsetMask_maskToFinset hm.1.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fFin]
      have hfm : fastConsistentClosedMask (finsetMask (maskToFinset m)) = true := by
        rw [finsetMask_maskToFinset hm.1.2]
        exact hm.2
      exact (consistent_closed_finset_iff (maskToFinset m)).mpr hfm
  rw [hbij, show (32768 : Nat) = 0 + 1 <<< 15 by decide, ← countPow2Masks_spec]
  exact consistentClosedCount_all

private lemma explosiveHornClosure_eq_self_iff (S : Set RelProperty) :
    ExplosiveHornClosure S = S ↔
      (ExplosiveHornClosure S = S ∧ ¬ HornInconsistent S) ∨ S = Set.univ := by
  classical
  have huniv_bot : HornInconsistent (Set.univ : Set RelProperty) :=
    HornProvable.bot_p1_p2 (.ax (Set.mem_univ RelProperty.p1))
      (.ax (Set.mem_univ RelProperty.p2))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbot : HornInconsistent S
    · right
      rw [explosiveHornClosure_def] at h
      exact (by simpa only [hbot, ↓reduceIte] using h : Set.univ = S).symm
    · left
      exact ⟨h, hbot⟩
  · rcases h with ⟨hcl, _⟩ | rfl
    · exact hcl
    · rw [explosiveHornClosure_def]
      simp only [huniv_bot, ↓reduceIte]

/-- There are exactly `358` subsets of `{P1, ..., P15}` closed under the explosive Horn consequence
operator: the `357` consistent closed subsets together with the inconsistent all-properties closure
`Set.univ` (Section 11). -/
theorem card_hornClosed_eq :
    Nat.card {S : Set RelProperty | ExplosiveHornClosure S = S} = 358 := by
  classical
  have huniv_bot : HornInconsistent (Set.univ : Set RelProperty) :=
    HornProvable.bot_p1_p2 (.ax (Set.mem_univ RelProperty.p1))
      (.ax (Set.mem_univ RelProperty.p2))
  let consSet : Set (Set RelProperty) :=
    {S : Set RelProperty | ExplosiveHornClosure S = S ∧ IsConsistent.{0} S}
  have hcons_iff : ∀ S, S ∈ consSet ↔ (ExplosiveHornClosure S = S ∧ ¬ HornInconsistent S) := by
    intro S
    simp only [consSet, Set.mem_ofPred_eq]
    exact and_congr Iff.rfl (isConsistent_iff_not_hornInconsistent.{0} S)
  have hsplit :
      {S : Set RelProperty | ExplosiveHornClosure S = S} = insert Set.univ consSet := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hcons_iff]
    rw [explosiveHornClosure_eq_self_iff]
    tauto
  have hnotmem : (Set.univ : Set RelProperty) ∉ consSet := by
    intro hmem
    exact ((hcons_iff Set.univ).mp hmem).2 huniv_bot
  rw [hsplit, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnotmem (Set.toFinite consSet),
    ← Nat.card_coe_set_eq, card_consistent_hornClosed_eq.{0}]

/-- Convenience alias (`357` consistent closed subsets, Section 11). -/
theorem consistent_hornClosed_card_357 :
    Nat.card
      {S : Set RelProperty | ExplosiveHornClosure S = S ∧ IsConsistent.{u} S} = 357 :=
  card_consistent_hornClosed_eq.{u}

/-- Convenience alias (`358` Horn-closed subsets, Section 11). -/
theorem hornClosed_card_358 :
    Nat.card {S : Set RelProperty | ExplosiveHornClosure S = S} = 358 :=
  card_hornClosed_eq

end ClosedSubsetCounts

/-! ### Section 12: Structural remarks on the Horn basis (`tab:basis`) -/

section StructuralRemarks

/-- Derived incompatibility from the Section 12 Horn basis (`tab:basis`):
`HornInconsistent {.p1, .p6}` follows from `solo_p6_p2` and `bot_p1_p2`. -/
theorem hornInconsistent_p1_p6 : HornInconsistent {.p1, .p6} :=
  HornProvable.bot_p1_p2 (.ax (Set.mem_insert RelProperty.p1 _))
    (HornProvable.solo_p6_p2 (.ax (Set.mem_insert_of_mem RelProperty.p1 rfl)))

/-- Section 12 basis derivation of `P11` from `{.p1, .p9}` via `comp_p1_p9_p11`. -/
theorem hornProvable_p11_mem : RelProperty.p11 ∈ HornClosure {.p1, .p9} :=
  HornProvable.comp_p1_p9_p11 (.ax (Set.mem_insert RelProperty.p1 _))
    (.ax (Set.mem_insert_of_mem RelProperty.p1 rfl))

end StructuralRemarks

end Papers.arxiv_2609_13317
