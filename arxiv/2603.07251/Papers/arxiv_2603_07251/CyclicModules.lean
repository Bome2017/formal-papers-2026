module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul, "$\{\pm
   1\}$-weighted zero-sum constants", arXiv:2603.07251 (v1), https://arxiv.org/abs/2603.07251.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07251.UpperBounds

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Sections 5 and 6: Cyclic Modules $\mathbb{Z}/n\mathbb{Z}$, Exact Values, and Literature Bounds

This module formalizes in Lean under standard Lean axioms Sections 5 and 6 (and the Remark on
exact values for $n \in \{4, 6, 8\}$) of Krishnendu Paul and Shameek Paul, *$\{\pm 1\}$-weighted
zero-sum constants* (`arXiv:2603.07251v1`), proving the cited `[ACFKP]`, `[SKS1]`, and `[KS]`
evaluations directly under standard Lean axioms.

## Main declarations

- **Direct `[ACFKP]` lower bound**:
  `lt_two_pow_weightedDavenport_pmOne_zmod`, `two_le_weightedDavenport_pmOne_zmod`.
- **Section 5 main results for $M = R = \mathbb{Z}/n\mathbb{Z}$, $A = \{\pm 1\}$**:
  `doublyWeightedConsecZeroSum_pmOne_one_zmod_eq`,
  `weightedDavenport_add_one_le_doublyWeightedDavenport_pmOne_zmod`,
  `doublyWeightedDavenport_pmOne_one_zmod_le_two_mul`,
  `weightedZeroSumConstE_one_zmod_eq`,
  `doublyWeightedZeroSumConstE_pmOne_one_zmod_eq_of_odd`,
  `doublyWeightedZeroSumConstE_pmOne_one_zmod_bounds_of_even`,
  `doublyWeightedZeroSumConstE_pmOne_one_zmod_eq_of_even`.
- **Remark exact values ($n = 4, 6, 8$)**:
  `not_hasDoublyWeightedZeroSumSubseq_zmod_six`,
  `not_hasDoublyWeightedZeroSumSubseq_zmod_four`,
  `not_hasDoublyWeightedZeroSumSubseq_zmod_eight`,
  `doublyWeightedDavenport_pmOne_one_zmod_six`, `weightedDavenport_pmOne_zmod_six`,
  `doublyWeightedDavenport_pmOne_one_zmod_six_eq_add_two`,
  `zmod_four_pmOne_davenport_eq`, `zmod_eight_pmOne_davenport_eq`.
- **Section 6 evaluations (`[SKS1]`, `[KS]`) and joint non-vacuity**:
  `weightedConsecZeroSum_pmOne_zmod_two_pow`,
  `doublyWeightedConsecZeroSum_pmOne_one_zmod_two_pow`,
  `weightedZeroSumConstE_one_le_two_mul_card_sub_one`,
  `doublyWeightedZeroSumConstE_le_two_mul_card_sub_one_of_ringChar_dvd`,
  `doublyWeightedDavenport_one_one_zmod`,
  `doublyWeightedZeroSumConstE_one_one_zmod`,
  `doublyWeightedConsecZeroSum_one_one_zmod`,
  `nonvacuity_even_zmod_six`, `nonvacuity_odd_zmod_five`, `nonvacuity_two_pow_four`.

## Source correspondence

Corresponds to Section 5 (lines 208–218) and Section 6 (lines 221–228) of
`Plus_minus_1.tex` (`arXiv:2603.07251v1`).

## Formalization Notes

None in Sections 5 and 6 (all statements in Sections 5 and 6 assume $n \ge 2$, where
$\mathrm{char}(\mathbb{Z}/n\mathbb{Z}) = n > 0$ and $\mathbb{Z}/n\mathbb{Z}$ is nontrivial; see
`LowerBounds.lean` and `UpperBounds.lean` for errata in Sections 1–3).
-/

public section

open scoped BigOperators List

namespace Papers.arxiv_2603_07251

section Helpers

private lemma exists_emb_of_sublist_ofFn {α : Type*} :
    ∀ {k : ℕ} {g : Fin k → α} {T : List α}, T <+ List.ofFn g →
      ∃ e : Fin T.length ↪ Fin k, ∀ r : Fin T.length, T[r] = g (e r)
  | 0, _, _, h => by
    obtain rfl := List.sublist_nil.mp (by simpa using h)
    exact ⟨⟨Fin.elim0, fun r ↦ r.elim0⟩, fun r ↦ r.elim0⟩
  | k + 1, g, _, h => by
    rw [List.ofFn_succ] at h
    cases h with
    | cons _ hsub =>
      rcases exists_emb_of_sublist_ofFn hsub with ⟨e₀, he₀⟩
      exact ⟨e₀.trans ⟨Fin.succ, Fin.succ_injective k⟩, fun r ↦ he₀ r⟩
    | cons_cons _ hsub =>
      rename_i T'
      rcases exists_emb_of_sublist_ofFn hsub with ⟨e₀, he₀⟩
      let f : Fin (T'.length + 1) → Fin (k + 1) := Fin.cases 0 (fun r ↦ (e₀ r).succ)
      have hf : Function.Injective f := by
        intro r₁ r₂ hfeq
        rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨j, rfl⟩
        · rfl
        · exact absurd hfeq.symm (Fin.succ_ne_zero _)
        · exact absurd hfeq (Fin.succ_ne_zero _)
        · exact congrArg Fin.succ (e₀.injective (Fin.succ_injective _ hfeq))
      refine ⟨⟨f, hf⟩, fun r ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
      · rfl
      · exact he₀ j

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  exact ⟨(S.drop L'.length).take T'.length, List.infix_iff_prefix_suffix.mpr
    ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩,
    by rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left,
      List.take_left]⟩

private lemma sum_range_two_pow_int (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 ^ j : ℤ) = (2 ^ m : ℤ) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private def pmOneCoeff {R : Type*} [Ring R] : Fin 3 → R
  | 0 => 0
  | 1 => 1
  | 2 => -1

private lemma not_hasDoublyWeightedZeroSumSubseq_pmOne_one_of_forall {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {L : List M}
    (h : ∀ c : Fin L.length → Fin 3, (∃ i, c i ≠ 0) →
      (∑ i : Fin L.length, pmOneCoeff (R := R) (c i) • L[i] = 0) →
      (∑ i : Fin L.length, pmOneCoeff (R := R) (c i)) ≠ 0) :
    ¬ HasDoublyWeightedZeroSumSubseq ({1, -1} : Set R) ({1} : Set R) L := by
  classical
  rw [hasDoublyWeightedZeroSumSubseq_iff]
  rintro ⟨T, hne, hsub, hT⟩
  have hsub' : T <+ List.ofFn (fun i : Fin L.length ↦ L[i]) := by
    simpa [List.ofFn_getElem] using hsub
  rcases exists_emb_of_sublist_ofFn hsub' with ⟨e, he⟩
  rcases isDoublyWeightedZeroSum_singleton_one_right.mp hT with ⟨a, ha, hsum, hscal⟩
  let c : Fin L.length → Fin 3 := fun i ↦
    if hi : ∃ r : Fin T.length, e r = i then
      if a hi.choose = 1 then 1 else 2
    else 0
  have hce : ∀ r : Fin T.length, c (e r) ≠ 0 ∧ pmOneCoeff (R := R) (c (e r)) = a r := by
    intro r
    dsimp only [c]
    split_ifs with h1 h2
    · rw [e.injective h1.choose_spec] at h2
      simp [pmOneCoeff, h2]
    · rw [e.injective h1.choose_spec] at h2
      have ham1 : a r = -1 := (ha r).resolve_left h2
      rw [ham1]; simp [pmOneCoeff]
    · exact absurd ⟨r, rfl⟩ h1
  have hc_not : ∀ i : Fin L.length, i ∉ Finset.univ.map e → c i = 0 := by
    intro i hi
    have hnex : ¬ ∃ r : Fin T.length, e r = i := by
      rintro ⟨r, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    simp [c, hnex]
  have hTpos : 0 < T.length := List.length_pos_iff.mpr hne
  have hne_c : ∃ i : Fin L.length, c i ≠ 0 := ⟨e ⟨0, hTpos⟩, (hce ⟨0, hTpos⟩).1⟩
  have hsum_c : ∑ i : Fin L.length, pmOneCoeff (R := R) (c i) • L[i] = 0 := by
    have hsub_sum : ∑ i : Fin L.length, pmOneCoeff (R := R) (c i) • L[i] =
        ∑ i ∈ Finset.univ.map e, pmOneCoeff (R := R) (c i) • L[i] := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [hc_not i hi]; simp [pmOneCoeff]
    rw [hsub_sum, Finset.sum_map]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hsum
    rw [(hce r).2, he r]
  have hscal_c : ∑ i : Fin L.length, pmOneCoeff (R := R) (c i) = 0 := by
    have hsub_scal : ∑ i : Fin L.length, pmOneCoeff (R := R) (c i) =
        ∑ i ∈ Finset.univ.map e, pmOneCoeff (R := R) (c i) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [hc_not i hi]; rfl
    rw [hsub_scal, Finset.sum_map]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hscal
    exact (hce r).2
  exact h c hne_c hsum_c hscal_c

private lemma doublyWeightedDavenport_pmOne_one_le_of_card_lt_choose {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] {m k : ℕ} (hm : 0 < m)
    (hlt : Nat.card M < Nat.choose m k) :
    doublyWeightedDavenport R M ({1, -1} : Set R) ({1} : Set R) ≤ m := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  refine doublyWeightedDavenport_le_of_forall hm fun S hS ↦ ?_
  let K := {U : Finset (Fin S.length) // U.card = k}
  have hKcard : Fintype.card K = Nat.choose m k := by
    simp [K, Fintype.card_finset_len, hS]
  have hlt' : Fintype.card M < Fintype.card K := by
    rwa [← Nat.card_eq_fintype_card, hKcard]
  obtain ⟨U, V, hUV, hsum⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun U : K ↦ ∑ i ∈ U.1, S[i]) hlt'
  have hne : U.1 ≠ V.1 := fun h ↦ hUV (Subtype.ext h)
  exact hasDoublyWeightedZeroSumSubseq_pmOne_one_of_finset_eq hne (U.2.trans V.2.symm) hsum

end Helpers

section ACFKP

/-- Exponential lower bound (Adhikari–Chen–Friedlander–Konyagin–Pappalardi): for every integer
$n \ge 2$, the $\{\pm 1\}$-weighted Davenport constant of $\mathbb{Z}/n\mathbb{Z}$ satisfies
$2^{D_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z})} > n$. -/
theorem lt_two_pow_weightedDavenport_pmOne_zmod {n : ℕ} (hn : 2 ≤ n) :
    n < 2 ^ Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  set k := Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
  by_contra! hle
  let g : Fin k → ZMod n := fun i ↦ ((2 ^ i.1 : ℕ) : ZMod n)
  let S : List (ZMod n) := List.ofFn g
  have hSlen : k ≤ S.length := by simp [S]
  have hhas : S.HasWeightedZeroSumSubseq ({1, -1} : Set (ZMod n)) :=
    Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le ⟨1, by simp⟩ hSlen
  rcases List.hasWeightedZeroSumSubseq_iff.mp hhas with ⟨T, hTne, hTsub, hTzs⟩
  rcases exists_emb_of_sublist_ofFn hTsub with ⟨e, he⟩
  rcases List.isWeightedZeroSum_iff.mp hTzs with ⟨a, ha, hsum⟩
  let U : Finset (Fin k) := Finset.univ.map e
  have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
  have hUne : U.Nonempty :=
    ⟨e ⟨0, hTpos⟩, Finset.mem_map.mpr ⟨⟨0, hTpos⟩, Finset.mem_univ _, rfl⟩⟩
  let ε : Fin k → ℤ := fun i ↦
    if hi : ∃ r : Fin T.length, e r = i then
      if a hi.choose = 1 then 1 else -1
    else 1
  have hε_sign : ∀ i : Fin k, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    dsimp [ε]
    split_ifs <;> simp
  have hε_abs : ∀ i : Fin k, |ε i * (2 ^ i.1 : ℤ)| = (2 ^ i.1 : ℤ) := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _)]
    rcases hε_sign i with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hε_cast : ∀ r : Fin T.length, ((ε (e r) : ℤ) : ZMod n) = a r := by
    intro r
    dsimp only [ε]
    split_ifs with h1 h2
    · rw [e.injective h1.choose_spec] at h2; simp [h2]
    · rw [e.injective h1.choose_spec] at h2
      have ham1 : a r = -1 := (ha r).resolve_left h2
      rw [ham1]; simp
    · exact absurd ⟨r, rfl⟩ h1
  let total : ℤ := ∑ i ∈ U, ε i * (2 ^ i.1 : ℤ)
  have hcast0 : (total : ZMod n) = 0 := by
    have h1 : (total : ZMod n) = ∑ i ∈ U, ((ε i : ℤ) : ZMod n) * ((2 ^ i.1 : ℕ) : ZMod n) := by
      simp [total]
    rw [h1, Finset.sum_map]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hsum
    have hger : T[r] = ((2 ^ (e r).1 : ℕ) : ZMod n) := he r
    rw [hε_cast r, hger, smul_eq_mul]
  let m : Fin k := U.max' hUne
  have hmU : m ∈ U := U.max'_mem hUne
  have hsplit : total = ε m * (2 ^ m.1 : ℤ) + ∑ i ∈ U.erase m, ε i * (2 ^ i.1 : ℤ) := by
    dsimp [total]
    rw [← Finset.add_sum_erase U (fun i ↦ ε i * (2 ^ i.1 : ℤ)) hmU]
  have herase_lt : ∑ i ∈ U.erase m, (2 ^ i.1 : ℤ) ≤ (2 ^ m.1 : ℤ) - 1 := by
    let f : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hsub_rng : (U.erase m).map f ⊆ Finset.range m.1 := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_erase] at hi
      have hle_m : i ≤ m := U.le_max' i hi.2
      have hlt_m : i < m := lt_of_le_of_ne hle_m hi.1
      exact Finset.mem_range.mpr hlt_m
    calc ∑ i ∈ U.erase m, (2 ^ i.1 : ℤ)
      _ = ∑ x ∈ (U.erase m).map f, (2 ^ x : ℤ) := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ x ∈ Finset.range m.1, (2 ^ x : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rng
            fun _ _ _ ↦ pow_nonneg (by decide : (0 : ℤ) ≤ 2) _
      _ = (2 ^ m.1 : ℤ) - 1 := sum_range_two_pow_int m.1
  have htail_abs : |∑ i ∈ U.erase m, ε i * (2 ^ i.1 : ℤ)| ≤ (2 ^ m.1 : ℤ) - 1 := by
    calc |∑ i ∈ U.erase m, ε i * (2 ^ i.1 : ℤ)|
      _ ≤ ∑ i ∈ U.erase m, |ε i * (2 ^ i.1 : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ U.erase m, (2 ^ i.1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ hε_abs i
      _ ≤ (2 ^ m.1 : ℤ) - 1 := herase_lt
  have htotal_ne : total ≠ 0 := by
    intro h0
    have heq : ε m * (2 ^ m.1 : ℤ) = -(∑ i ∈ U.erase m, ε i * (2 ^ i.1 : ℤ)) := by omega
    have habs : |ε m * (2 ^ m.1 : ℤ)| = |∑ i ∈ U.erase m, ε i * (2 ^ i.1 : ℤ)| := by
      rw [heq, abs_neg]
    rw [hε_abs m] at habs
    omega
  have htotal_abs : |total| ≤ (2 ^ k : ℤ) - 1 := by
    let f : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hsub_rng : U.map f ⊆ Finset.range k := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr i.2
    calc |total|
      _ ≤ ∑ i ∈ U, |ε i * (2 ^ i.1 : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ U, (2 ^ i.1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ hε_abs i
      _ = ∑ x ∈ U.map f, (2 ^ x : ℤ) := (Finset.sum_map U f fun x : ℕ ↦ (2 ^ x : ℤ)).symm
      _ ≤ ∑ x ∈ Finset.range k, (2 ^ x : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rng
            fun _ _ _ ↦ pow_nonneg (by decide : (0 : ℤ) ≤ 2) _
      _ = (2 ^ k : ℤ) - 1 := sum_range_two_pow_int k
  have hdvd : (n : ℤ) ∣ total := (ZMod.intCast_zmod_eq_zero_iff_dvd total n).mp hcast0
  have hdvd_nat : n ∣ total.natAbs := Int.natCast_dvd.mp hdvd
  have hpos_nat : 0 < total.natAbs := Int.natAbs_pos.mpr htotal_ne
  have hlt_nat : total.natAbs < n := by
    have hlt_z : (total.natAbs : ℤ) < (n : ℤ) := by
      have : (total.natAbs : ℤ) = |total| := Int.natCast_natAbs total
      have hle_z : (2 ^ k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
      omega
    exact_mod_cast hlt_z
  exact Nat.not_dvd_of_pos_of_lt hpos_nat hlt_nat hdvd_nat

/-- For every $n \ge 2$, $D_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z}) \ge 2$. -/
theorem two_le_weightedDavenport_pmOne_zmod {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) := by
  have hlt := lt_two_pow_weightedDavenport_pmOne_zmod hn
  by_contra! h
  have hk1 : Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) ≤ 1 := by omega
  have hpow : 2 ^ Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by omega) hk1
  omega

end ACFKP

section Section5

/-- Consecutive evaluation over $\mathbb{Z}/n\mathbb{Z}$: for every integer $n \ge 2$,
$C_{\{\pm 1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) = 2 C_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z})$. -/
theorem doublyWeightedConsecZeroSum_pmOne_one_zmod_eq {n : ℕ} (hn : 2 ≤ n) :
    doublyWeightedConsecZeroSum (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) ({1} : Set (ZMod n)) =
      2 * Module.weightedConsecZeroSum (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact doublyWeightedConsecZeroSum_pmOne_one_eq (ZMod n) (ZMod n)

/-- Davenport lower bound over $\mathbb{Z}/n\mathbb{Z}$: for every integer $n \ge 2$,
$D_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z}) + 1 \le D_{\{\pm 1\},\{1\}}(\mathbb{Z}/n\mathbb{Z})$. -/
theorem weightedDavenport_add_one_le_doublyWeightedDavenport_pmOne_zmod {n : ℕ} (hn : 2 ≤ n) :
    Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) + 1 ≤
      doublyWeightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
        ({1} : Set (ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact weightedDavenport_add_one_le ⟨1, by simp⟩ ⟨1, by simp⟩
    (by simp [zero_ne_one, eq_comm]) (by simp)
    (Or.inr fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact isUnit_one)
    (by rw [ZMod.ringChar_zmod_n]; omega)

/-- Davenport upper bound over $\mathbb{Z}/n\mathbb{Z}$: for every integer $n \ge 2$,
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) \le 2 D_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z})$. -/
theorem doublyWeightedDavenport_pmOne_one_zmod_le_two_mul {n : ℕ} (hn : 2 ≤ n) :
    doublyWeightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) ({1} : Set (ZMod n)) ≤
      2 * Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  exact doublyWeightedDavenport_pmOne_one_le_two_mul (two_le_weightedDavenport_pmOne_zmod hn)
    (by rw [Nat.card_zmod]; exact (lt_two_pow_weightedDavenport_pmOne_zmod hn).le)

/-- For every $n \ge 1$, the unweighted constant $E(\mathbb{Z}/n\mathbb{Z}) = E_{\{1\}}(n)$ equals
$2n - 1$ (via Gao's constant and Erdős–Ginzburg–Ziv). -/
theorem weightedZeroSumConstE_one_zmod_eq {n : ℕ} [NeZero n] :
    weightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) = 2 * n - 1 := by
  rw [weightedZeroSumConstE_one_eq_int_one, weightedZeroSumConstE_int_one_eq_gaoConstant,
    Group.gaoConstant_eq_two_mul_card_sub_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Odd-modulus evaluation: when $n \ge 2$ is odd and $A = \{\pm 1\}$,
$E_{A,\{1\}}(\mathbb{Z}/n\mathbb{Z}) = E_{\{1\}}(\mathbb{Z}/n\mathbb{Z}) = 2n - 1$. -/
theorem doublyWeightedZeroSumConstE_pmOne_one_zmod_eq_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) ({1} : Set (ZMod n)) =
        weightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ∧
      weightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) = 2 * n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hE : weightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) = 2 * n - 1 :=
    weightedZeroSumConstE_one_zmod_eq
  have hup_pos :
      0 < doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
          ({1} : Set (ZMod n)) ∧
        doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
          ({1} : Set (ZMod n)) ≤ 2 * n - 1 := by
    refine doublyWeightedZeroSumConstE_pos_and_le_of_forall (by omega) fun S hS ↦ ?_
    have hcardS : 2 * n - 1 ≤ Multiset.card (S : Multiset (ZMod n)) := by simp [hS]
    rcases ZMod.erdos_ginzburg_ziv_multiset (S : Multiset (ZMod n)) hcardS with
      ⟨t, hts, htcard, htsum⟩
    obtain ⟨L, hLcoe⟩ := Quot.exists_rep t
    have hLlen : L.length = n := by simpa [← hLcoe] using htcard
    have hLsub : L.Subperm S := by
      have hle : (L : Multiset (ZMod n)) ≤ (S : Multiset (ZMod n)) := by simpa [← hLcoe] using hts
      exact Multiset.coe_le.mp hle
    have hLsum : L.sum = 0 := by simpa [← hLcoe] using htsum
    have hLzs : IsDoublyWeightedZeroSum ({1, -1} : Set (ZMod n)) ({1} : Set (ZMod n)) L := by
      rw [isDoublyWeightedZeroSum_singleton_one_right]
      refine ⟨fun _ ↦ 1, fun _ ↦ Set.mem_insert _ _, ?_, ?_⟩
      · simpa [Fin.sum_univ_getElem] using hLsum
      · simp [hLlen]
    have hLne : L ≠ [] := List.length_pos_iff.mp (by omega)
    simpa [Nat.card_zmod, hLlen] using
      hasDoublyWeightedZeroSumSubseqOfLength_of_subperm hLne hLsub hLzs
  have hlow : weightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ≤
      doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
        ({1} : Set (ZMod n)) := by
    refine weightedZeroSumConstE_le_of_forall hup_pos.1 fun S hS ↦ ?_
    have hhas := hasDoublyWeightedZeroSumSubseqOfLength_of_doublyWeightedZeroSumConstE_le
      hup_pos.1 hS.ge
    rcases hasDoublyWeightedZeroSumSubseqOfLength_iff.mp hhas with ⟨T, hTne, hTlen, hTsub, hTzs⟩
    have hchar_odd : Odd (ringChar (ZMod n)) := by rw [ZMod.ringChar_zmod_n]; exact hodd
    have hTring : T.length = ringChar (ZMod n) := by
      rw [hTlen, Nat.card_zmod, ZMod.ringChar_zmod_n]
    have hTsum : T.sum = 0 :=
      sum_eq_zero_of_isDoublyWeightedZeroSum_pmOne_one_length_eq_ringChar hchar_odd hTring hTzs
    exact hasWeightedZeroSumSubseqOfLength_singleton_one.mpr ⟨T, hTne, hTlen, hTsub, hTsum⟩
  exact ⟨by omega, hE⟩

/-- Even-modulus comparison bounds: when $n \ge 2$ is even and $A = \{\pm 1\}$,
$E_A(\mathbb{Z}/n\mathbb{Z}) \le E_{A,\{1\}}(\mathbb{Z}/n\mathbb{Z}) \le
n - 2 + D_{A,\{1\}}(\mathbb{Z}/n\mathbb{Z})$. -/
theorem doublyWeightedZeroSumConstE_pmOne_one_zmod_bounds_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    weightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) ≤
        doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
          ({1} : Set (ZMod n)) ∧
      doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
          ({1} : Set (ZMod n)) ≤
        n - 2 + doublyWeightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
          ({1} : Set (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have hchar : Even (ringChar (ZMod n)) := by rwa [ZMod.ringChar_zmod_n]
  have hm : Even (Nat.card (ZMod n)) := by rwa [Nat.card_zmod]
  have h := weightedZeroSumConstE_le_doublyWeightedZeroSumConstE_pmOne_one_of_even
    (R := ZMod n) (M := ZMod n) hchar hm
  rw [Nat.card_zmod] at h
  exact ⟨h.2.1, h.2.2⟩

/-- Even-modulus equality criterion: when $n \ge 2$ is even and
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) = D_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z}) + 1$,
we have $E_{\{\pm 1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) = E_{\{\pm 1\}}(\mathbb{Z}/n\mathbb{Z})$. -/
theorem doublyWeightedZeroSumConstE_pmOne_one_zmod_eq_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n)
    (hD : doublyWeightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
        ({1} : Set (ZMod n)) =
      Module.weightedDavenport (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) + 1) :
    doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n))
        ({1} : Set (ZMod n)) =
      weightedZeroSumConstE (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have hchar : Even (ringChar (ZMod n)) := by rwa [ZMod.ringChar_zmod_n]
  have hm : Even (Nat.card (ZMod n)) := by rwa [Nat.card_zmod]
  exact doublyWeightedZeroSumConstE_pmOne_one_eq_weightedZeroSumConstE_of_even hchar hm hD

end Section5

section RemarkExactValues

/-- The length-$4$ sequence $(0, 1, 2, 4)$ in $\mathbb{Z}/6\mathbb{Z}$ has no
$(\{\pm 1\}, \{1\})$-weighted zero-sum subsequence. -/
theorem not_hasDoublyWeightedZeroSumSubseq_zmod_six :
    ¬ HasDoublyWeightedZeroSumSubseq ({1, -1} : Set (ZMod 6)) ({1} : Set (ZMod 6))
      ([0, 1, 2, 4] : List (ZMod 6)) :=
  not_hasDoublyWeightedZeroSumSubseq_pmOne_one_of_forall (by decide)

/-- The length-$3$ sequence $(0, 1, 2)$ in $\mathbb{Z}/4\mathbb{Z}$ has no
$(\{\pm 1\}, \{1\})$-weighted zero-sum subsequence. -/
theorem not_hasDoublyWeightedZeroSumSubseq_zmod_four :
    ¬ HasDoublyWeightedZeroSumSubseq ({1, -1} : Set (ZMod 4)) ({1} : Set (ZMod 4))
      ([0, 1, 2] : List (ZMod 4)) :=
  not_hasDoublyWeightedZeroSumSubseq_pmOne_one_of_forall (by decide)

/-- The length-$4$ sequence $(0, 1, 2, 4)$ in $\mathbb{Z}/8\mathbb{Z}$ has no
$(\{\pm 1\}, \{1\})$-weighted zero-sum subsequence. -/
theorem not_hasDoublyWeightedZeroSumSubseq_zmod_eight :
    ¬ HasDoublyWeightedZeroSumSubseq ({1, -1} : Set (ZMod 8)) ({1} : Set (ZMod 8))
      ([0, 1, 2, 4] : List (ZMod 8)) :=
  not_hasDoublyWeightedZeroSumSubseq_pmOne_one_of_forall (by decide)

/-- Exact evaluation over $\mathbb{Z}/6\mathbb{Z}$:
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/6\mathbb{Z}) = 5$. -/
theorem doublyWeightedDavenport_pmOne_one_zmod_six :
    doublyWeightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
        ({1} : Set (ZMod 6)) = 5 := by
  have hpos : 0 < doublyWeightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
      ({1} : Set (ZMod 6)) := doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hgt : 4 < doublyWeightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
      ({1} : Set (ZMod 6)) :=
    (lt_doublyWeightedDavenport_iff_of_pos hpos).mpr
      ⟨([0, 1, 2, 4] : List (ZMod 6)), rfl, not_hasDoublyWeightedZeroSumSubseq_zmod_six⟩
  have hle : doublyWeightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
      ({1} : Set (ZMod 6)) ≤ 5 :=
    doublyWeightedDavenport_pmOne_one_le_of_card_lt_choose (k := 2) (by omega)
      (by rw [Nat.card_zmod]; decide)
  omega

/-- Exact evaluation over $\mathbb{Z}/6\mathbb{Z}$:
$D_{\{\pm 1\}}(\mathbb{Z}/6\mathbb{Z}) = 3$. -/
theorem weightedDavenport_pmOne_zmod_six :
    Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) = 3 := by
  have hlt := lt_two_pow_weightedDavenport_pmOne_zmod (n := 6) (by omega)
  have hlow : 3 ≤ Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) := by
    by_contra! h
    have hk2 : Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) ≤ 2 := by omega
    have hpow : 2 ^ Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by omega) hk2
    omega
  have hup : Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) ≤ 3 := by
    rw [Module.weightedDavenport_le_iff ⟨1, by simp⟩]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rcases List.length_eq_three.mp hS with ⟨x, y, z, rfl⟩
    have hnorm : ∀ t : ZMod 6, ∃ s ∈ ({1, -1} : Set (ZMod 6)),
        s * t = 0 ∨ s * t = 1 ∨ s * t = 2 ∨ s * t = 3 := by
      intro t
      have hdec : ∀ u : ZMod 6, (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) ∨
          (-u = 0 ∨ -u = 1 ∨ -u = 2 ∨ -u = 3) := by decide
      rcases hdec t with hpos | hneg
      · exact ⟨1, by simp, by simpa using hpos⟩
      · exact ⟨-1, by simp, by simpa using hneg⟩
    rcases hnorm x with ⟨sx, hsx, hx⟩
    rcases hnorm y with ⟨sy, hsy, hy⟩
    rcases hnorm z with ⟨sz, hsz, hz⟩
    have hneg_mem : ∀ a ∈ ({1, -1} : Set (ZMod 6)), -a ∈ ({1, -1} : Set (ZMod 6)) := by
      rintro a (rfl | rfl) <;> simp
    rcases hx with hx0 | hx123
    · exact List.HasWeightedZeroSumSubseq.mono (by simp : [x] <+ [x, y, z])
        (List.hasWeightedZeroSumSubseq_singleton.mpr ⟨sx, hsx, by simpa using hx0⟩)
    rcases hy with hy0 | hy123
    · exact List.HasWeightedZeroSumSubseq.mono (by simp : [y] <+ [x, y, z])
        (List.hasWeightedZeroSumSubseq_singleton.mpr ⟨sy, hsy, by simpa using hy0⟩)
    rcases hz with hz0 | hz123
    · exact List.HasWeightedZeroSumSubseq.mono (by simp : [z] <+ [x, y, z])
        (List.hasWeightedZeroSumSubseq_singleton.mpr ⟨sz, hsz, by simpa using hz0⟩)
    by_cases hxy : sx * x = sy * y
    · refine List.HasWeightedZeroSumSubseq.mono (by simp : [x, y] <+ [x, y, z]) ?_
      refine List.HasWeightedZeroSumSubseq.of_isWeightedZeroSum (by simp) ?_
      rw [List.isWeightedZeroSum_pair]
      exact ⟨sx, hsx, -sy, hneg_mem sy hsy, by simp [hxy]⟩
    by_cases hxz : sx * x = sz * z
    · refine List.HasWeightedZeroSumSubseq.mono (by simp : [x, z] <+ [x, y, z]) ?_
      refine List.HasWeightedZeroSumSubseq.of_isWeightedZeroSum (by simp) ?_
      rw [List.isWeightedZeroSum_pair]
      exact ⟨sx, hsx, -sz, hneg_mem sz hsz, by simp [hxz]⟩
    by_cases hyz : sy * y = sz * z
    · refine List.HasWeightedZeroSumSubseq.mono (by simp : [y, z] <+ [x, y, z]) ?_
      refine List.HasWeightedZeroSumSubseq.of_isWeightedZeroSum (by simp) ?_
      rw [List.isWeightedZeroSum_pair]
      exact ⟨sy, hsy, -sz, hneg_mem sz hsz, by simp [hyz]⟩
    refine List.HasWeightedZeroSumSubseq.of_isWeightedZeroSum (by simp) ?_
    rw [List.isWeightedZeroSum_triple]
    have hsum_123 : ∀ a b c : ZMod 6,
        (a = 1 ∨ a = 2 ∨ a = 3) → (b = 1 ∨ b = 2 ∨ b = 3) → (c = 1 ∨ c = 2 ∨ c = 3) →
        a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 := by decide
    refine ⟨sx, hsx, sy, hsy, sz, hsz, ?_⟩
    simpa [smul_eq_mul] using hsum_123 (sx * x) (sy * y) (sz * z) hx123 hy123 hz123 hxy hxz hyz
  omega

/-- Exact gap over $\mathbb{Z}/6\mathbb{Z}$:
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/6\mathbb{Z}) =
D_{\{\pm 1\}}(\mathbb{Z}/6\mathbb{Z}) + 2$. -/
theorem doublyWeightedDavenport_pmOne_one_zmod_six_eq_add_two :
    doublyWeightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) ({1} : Set (ZMod 6)) =
      Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) + 2 := by
  rw [doublyWeightedDavenport_pmOne_one_zmod_six, weightedDavenport_pmOne_zmod_six]

/-- Exact evaluations over $\mathbb{Z}/4\mathbb{Z}$: $D_{\{\pm 1\}}(\mathbb{Z}/4\mathbb{Z}) = 3$,
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/4\mathbb{Z}) = 4$, and
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/4\mathbb{Z}) = D_{\{\pm 1\}}(\mathbb{Z}/4\mathbb{Z}) + 1$. -/
theorem zmod_four_pmOne_davenport_eq :
    Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) = 3 ∧
      doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
          ({1} : Set (ZMod 4)) = 4 ∧
      doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) ({1} : Set (ZMod 4)) =
        Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) + 1 := by
  have hlt := lt_two_pow_weightedDavenport_pmOne_zmod (n := 4) (by omega)
  have hA3 : 3 ≤ Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) := by
    by_contra! h
    have hk2 : Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) ≤ 2 := by omega
    have hpow : 2 ^ Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by omega) hk2
    omega
  have hpos : 0 < doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
      ({1} : Set (ZMod 4)) := doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hB4_low : 4 ≤ doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
      ({1} : Set (ZMod 4)) :=
    (lt_doublyWeightedDavenport_iff_of_pos hpos).mpr
      ⟨([0, 1, 2] : List (ZMod 4)), rfl, not_hasDoublyWeightedZeroSumSubseq_zmod_four⟩
  have hB4_up : doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
      ({1} : Set (ZMod 4)) ≤ 4 :=
    doublyWeightedDavenport_pmOne_one_le_two_mul (k := 2) (le_refl 2)
      (by rw [Nat.card_zmod]; decide)
  have hrel := weightedDavenport_add_one_le_doublyWeightedDavenport_pmOne_zmod (n := 4) (by omega)
  have hAeq : Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) = 3 := by omega
  have hBeq : doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
      ({1} : Set (ZMod 4)) = 4 := by omega
  exact ⟨hAeq, hBeq, by omega⟩

/-- Exact evaluations over $\mathbb{Z}/8\mathbb{Z}$: $D_{\{\pm 1\}}(\mathbb{Z}/8\mathbb{Z}) = 4$,
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/8\mathbb{Z}) = 5$, and
$D_{\{\pm 1\},\{1\}}(\mathbb{Z}/8\mathbb{Z}) = D_{\{\pm 1\}}(\mathbb{Z}/8\mathbb{Z}) + 1$. -/
theorem zmod_eight_pmOne_davenport_eq :
    Module.weightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) = 4 ∧
      doublyWeightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8))
          ({1} : Set (ZMod 8)) = 5 ∧
      doublyWeightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) ({1} : Set (ZMod 8)) =
        Module.weightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) + 1 := by
  have hlt := lt_two_pow_weightedDavenport_pmOne_zmod (n := 8) (by omega)
  have hA4 : 4 ≤ Module.weightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) := by
    by_contra! h
    have hk3 : Module.weightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) ≤ 3 := by omega
    have hpow : 2 ^ Module.weightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) ≤ 2 ^ 3 :=
      Nat.pow_le_pow_right (by omega) hk3
    omega
  have hpos : 0 < doublyWeightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8))
      ({1} : Set (ZMod 8)) := doublyWeightedDavenport_pmOne_one_pos_and_le_card_add_one.1
  have hB5_low : 5 ≤ doublyWeightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8))
      ({1} : Set (ZMod 8)) :=
    (lt_doublyWeightedDavenport_iff_of_pos hpos).mpr
      ⟨([0, 1, 2, 4] : List (ZMod 8)), rfl, not_hasDoublyWeightedZeroSumSubseq_zmod_eight⟩
  have hB5_up : doublyWeightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8))
      ({1} : Set (ZMod 8)) ≤ 5 :=
    doublyWeightedDavenport_pmOne_one_le_of_card_lt_choose (k := 2) (by omega)
      (by rw [Nat.card_zmod]; decide)
  have hrel := weightedDavenport_add_one_le_doublyWeightedDavenport_pmOne_zmod (n := 8) (by omega)
  have hAeq : Module.weightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) = 4 := by omega
  have hBeq : doublyWeightedDavenport (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8))
      ({1} : Set (ZMod 8)) = 5 := by omega
  exact ⟨hAeq, hBeq, by omega⟩

end RemarkExactValues

section Section6

private def sksSeq : ℕ → List ℤ
  | 0 => []
  | k + 1 => (sksSeq k).map (2 * ·) ++ [1] ++ (sksSeq k).map (2 * ·)

private lemma sksSeq_length (k : ℕ) : (sksSeq k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sksSeq, List.length_append, List.length_map, List.length_singleton, ih, pow_succ]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private lemma not_hasWeightedConsecZeroSum_sksSeq (k : ℕ) :
    ¬ ((sksSeq k).map (Int.cast : ℤ → ZMod (2 ^ k))).HasWeightedConsecZeroSum
      ({1, -1} : Set (ZMod (2 ^ k))) := by
  induction k with
  | zero =>
    simp [sksSeq]
  | succ k ih =>
    let L := sksSeq k
    let S₁ : List (ZMod (2 ^ (k + 1))) := (L.map (2 * ·)).map (Int.cast : ℤ → ZMod (2 ^ (k + 1)))
    have hsplit_eq : (sksSeq (k + 1)).map (Int.cast : ℤ → ZMod (2 ^ (k + 1))) =
        S₁ ++ [(1 : ZMod (2 ^ (k + 1)))] ++ S₁ := by
      simp [sksSeq, L, S₁, List.map_append]
    rw [hsplit_eq]
    intro hhas
    have hhalf : ¬ S₁.HasWeightedConsecZeroSum ({1, -1} : Set (ZMod (2 ^ (k + 1)))) := by
      intro hS₁
      rcases hS₁ with ⟨T, hTne, hTinf, hTzs⟩
      have hS₁_map : S₁ = L.map (fun z : ℤ ↦ ((2 * z : ℤ) : ZMod (2 ^ (k + 1)))) := by
        simp [S₁, List.map_map, Function.comp_def]
      rw [hS₁_map] at hTinf
      rcases exists_infix_of_infix_map (fun z : ℤ ↦ ((2 * z : ℤ) : ZMod (2 ^ (k + 1)))) hTinf with
        ⟨T₀, hT₀inf, hT₀map⟩
      have hT₀ne : T₀ ≠ [] := fun h0 ↦ hTne (by rw [← hT₀map, h0, List.map_nil])
      rw [← hT₀map] at hTzs
      rcases List.isWeightedZeroSum_iff.mp hTzs with ⟨a, ha, hsum⟩
      let w : Fin T₀.length → ℤ := fun i ↦
        if a (i.cast (List.length_map _).symm) = 1 then 1 else -1
      have hw_sign : ∀ i, w i = 1 ∨ w i = -1 := fun i ↦ by dsimp [w]; split_ifs <;> simp
      have hw_cast : ∀ i : Fin T₀.length,
          ((w i : ℤ) : ZMod (2 ^ (k + 1))) = a (i.cast (List.length_map _).symm) := fun i ↦ by
        dsimp [w]
        split_ifs with h1
        · simp [h1]
        · have ham1 : a (i.cast (List.length_map _).symm) = -1 := (ha _).resolve_left h1
          rw [ham1]; simp
      have hsum_z : ((∑ i : Fin T₀.length, w i * (2 * T₀[i]) : ℤ) : ZMod (2 ^ (k + 1))) = 0 := by
        have h1 : ((∑ i : Fin T₀.length, w i * (2 * T₀[i]) : ℤ) : ZMod (2 ^ (k + 1))) =
            ∑ i : Fin T₀.length, ((w i : ℤ) : ZMod (2 ^ (k + 1))) *
              ((2 * T₀[i] : ℤ) : ZMod (2 ^ (k + 1))) := by simp
        rw [h1]
        have h2 : ∑ i : Fin T₀.length, ((w i : ℤ) : ZMod (2 ^ (k + 1))) *
            ((2 * T₀[i] : ℤ) : ZMod (2 ^ (k + 1))) =
            ∑ r : Fin (T₀.map (fun z : ℤ ↦ ((2 * z : ℤ) : ZMod (2 ^ (k + 1))))).length,
              a r • (T₀.map (fun z : ℤ ↦ ((2 * z : ℤ) : ZMod (2 ^ (k + 1)))))[r] := by
          refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i ↦ ?_
          rw [hw_cast i]
          simp [smul_eq_mul]
        exact h2.trans hsum
      have hdvd1 : (2 ^ (k + 1) : ℤ) ∣ ∑ i : Fin T₀.length, w i * (2 * T₀[i]) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (k + 1))).mp hsum_z
      have hfac : ∑ i : Fin T₀.length, w i * (2 * T₀[i]) =
          2 * ∑ i : Fin T₀.length, w i * T₀[i] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hdvd2 : (2 : ℤ) * (2 ^ k : ℤ) ∣ (2 : ℤ) * ∑ i : Fin T₀.length, w i * T₀[i] := by
        rw [← hfac]
        simpa [pow_succ, mul_comm] using hdvd1
      have hdvd_k : (2 ^ k : ℤ) ∣ ∑ i : Fin T₀.length, w i * T₀[i] :=
        (Int.mul_dvd_mul_iff_left (by decide)).mp hdvd2
      have hsum_k : ((∑ i : Fin T₀.length, w i * T₀[i] : ℤ) : ZMod (2 ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mpr hdvd_k
      let T' := T₀.map (Int.cast : ℤ → ZMod (2 ^ k))
      have hT'zs : T'.IsWeightedZeroSum ({1, -1} : Set (ZMod (2 ^ k))) := by
        rw [List.isWeightedZeroSum_iff]
        refine ⟨fun r ↦ ((w (r.cast (List.length_map _)) : ℤ) : ZMod (2 ^ k)), fun r ↦ ?_, ?_⟩
        · rcases hw_sign (r.cast (List.length_map _)) with h1 | hm1
          · simp [h1]
          · simp [hm1]
        · refine (Fintype.sum_equiv (finCongr (List.length_map _)) _
            (fun i : Fin T₀.length ↦ ((w i : ℤ) : ZMod (2 ^ k)) * ((T₀[i] : ℤ) : ZMod (2 ^ k)))
            fun i ↦ by simp [T', smul_eq_mul]).trans ?_
          simpa using hsum_k
      exact ih ⟨T', fun h0 ↦ hT₀ne (by simpa [T'] using h0), hT₀inf.map _, hT'zs⟩
    rcases hhas.infix_split with h1 | h2 | ⟨U, V, hU, hV, hW⟩
    · exact hhalf h1
    · exact hhalf h2
    · let φ : ZMod (2 ^ (k + 1)) →+* ZMod 2 :=
        ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)
      have hS₁_zero : ∀ x ∈ S₁, φ x = 0 := by
        intro x hx
        simp only [S₁, List.mem_map] at hx
        rcases hx with ⟨y, ⟨z, _, rfl⟩, rfl⟩
        rw [map_intCast]
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [Int.cast_mul, h2, zero_mul]
      have hU_zero : (U.map φ).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact hS₁_zero x (hU.sublist.subset hx)
      have hV_zero : (V.map φ).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact hS₁_zero x (hV.sublist.subset hx)
      rcases List.isWeightedZeroSum_iff.mp hW with ⟨a, ha, hsum⟩
      let W := U ++ [(1 : ZMod (2 ^ (k + 1)))] ++ V
      have hφ_sum : ∑ i : Fin W.length, φ (a i) * φ W[i] = 0 := by
        calc ∑ i : Fin W.length, φ (a i) * φ W[i]
          _ = φ (∑ i : Fin W.length, a i * W[i]) := by simp [map_sum, map_mul]
          _ = φ 0 := by simpa [W, smul_eq_mul] using congrArg φ hsum
          _ = 0 := map_zero φ
      have hφ_a : ∀ i : Fin W.length, φ (a i) = 1 := fun i ↦ by
        rcases ha i with h1 | hm1
        · rw [h1, map_one]
        · rw [hm1, map_neg, map_one]; decide
      have hW_sum : (W.map φ).sum = 0 := by
        have h1 : (W.map φ).sum = ∑ i : Fin W.length, φ W[i] := by
          rw [← Fin.sum_univ_getElem (W.map φ)]
          exact Fintype.sum_equiv (finCongr (List.length_map φ)) _ _ fun r ↦ by simp
        rw [h1]
        simpa [hφ_a] using hφ_sum
      have h1_eq_0 : (1 : ZMod 2) = 0 := by
        have hW_split : (W.map φ).sum = (U.map φ).sum + φ 1 + (V.map φ).sum := by
          simp [W, List.map_append, add_assoc]
        rw [hW_split, hU_zero, hV_zero, map_one, zero_add, add_zero] at hW_sum
        exact hW_sum
      exact one_ne_zero h1_eq_0

/-- For every integer $k \ge 1$ (with $A = \{\pm 1\}$),
$C_{\{\pm 1\}}(\mathbb{Z}/2^k\mathbb{Z}) = 2^k$. -/
theorem weightedConsecZeroSum_pmOne_zmod_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) ({1, -1} : Set (ZMod (2 ^ k))) =
      2 ^ k := by
  have hpow2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega) hk
  have : NeZero (2 ^ k) := ⟨by omega⟩
  apply le_antisymm
  · exact (Module.weightedConsecZeroSum_le_card _ _ ⟨1, by simp⟩).trans_eq (Nat.card_zmod _)
  · suffices 2 ^ k - 1 < Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k))
        ({1, -1} : Set (ZMod (2 ^ k))) by
      omega
    rw [Module.lt_weightedConsecZeroSum_iff ⟨1, by simp⟩]
    exact ⟨(sksSeq k).map (Int.cast : ℤ → ZMod (2 ^ k)),
      by rw [List.length_map, sksSeq_length], not_hasWeightedConsecZeroSum_sksSeq k⟩

/-- For every integer $k \ge 1$,
$C_{\{\pm 1\},\{1\}}(\mathbb{Z}/2^k\mathbb{Z}) = 2 \cdot 2^k$. -/
theorem doublyWeightedConsecZeroSum_pmOne_one_zmod_two_pow {k : ℕ} (hk : 1 ≤ k) :
    doublyWeightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) ({1, -1} : Set (ZMod (2 ^ k)))
        ({1} : Set (ZMod (2 ^ k))) = 2 * 2 ^ k := by
  have hn : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  rw [doublyWeightedConsecZeroSum_pmOne_one_zmod_eq hn,
    weightedConsecZeroSum_pmOne_zmod_two_pow hk]

private lemma multiset_card_sum_eq_mul {α : Type*} (q : ℕ) :
    ∀ U : Multiset (Multiset α), (∀ B ∈ U, B.card = q) → U.sum.card = U.card * q := by
  intro U
  induction U using Multiset.induction_on with
  | empty => intro _; simp
  | cons B U ih =>
    intro hU
    have hB : B.card = q := hU B (Multiset.mem_cons_self B U)
    have hU' : ∀ B' ∈ U, B'.card = q := fun B' hB' ↦ hU B' (Multiset.mem_cons_of_mem hB')
    rw [Multiset.sum_cons, Multiset.card_add, hB, ih hU', Multiset.card_cons, Nat.succ_mul,
      add_comm]

private lemma multiset_prod_sum {G : Type*} [CommMonoid G] :
    ∀ U : Multiset (Multiset G), U.sum.prod = (U.map Multiset.prod).prod := by
  intro U
  induction U using Multiset.induction_on with
  | empty => simp
  | cons B U ih => rw [Multiset.sum_cons, Multiset.prod_add, ih, Multiset.map_cons,
      Multiset.prod_cons]

private lemma exists_le_of_le_map_multiset {α β : Type*} (f : α → β) :
    ∀ {T' : Multiset β} {U : Multiset α}, T' ≤ U.map f → ∃ B ≤ U, B.map f = T' := by
  classical
  intro T'
  induction T' using Multiset.induction_on with
  | empty => intro U _; exact ⟨0, Multiset.zero_le U, rfl⟩
  | cons y T'' ih =>
    intro U hU
    have hy : y ∈ U.map f := Multiset.mem_of_le hU (Multiset.mem_cons_self y T'')
    rcases Multiset.mem_map.mp hy with ⟨x, hxU, hfx⟩
    have hUeq : x ::ₘ U.erase x = U := Multiset.cons_erase hxU
    have hle' : y ::ₘ T'' ≤ f x ::ₘ (U.erase x).map f := by
      rw [← Multiset.map_cons, hUeq]; exact hU
    rw [hfx, Multiset.cons_le_cons_iff] at hle'
    rcases ih hle' with ⟨B, hBU, hBmap⟩
    exact ⟨x ::ₘ B, hUeq ▸ Multiset.cons_le_cons x hBU, by rw [Multiset.map_cons, hfx, hBmap]⟩

private lemma exists_multiset_blocks_ker {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (q : ℕ) (hq : Nat.card (G ⧸ H) = q)
    (hgao : Group.gaoConstant (G ⧸ H) ≤ 2 * q - 1) :
    ∀ (r : ℕ) (U : Multiset G), r * q + (q - 1) ≤ U.card →
      ∃ L : List (Multiset G), L.length = r ∧ L.sum ≤ U ∧
        ∀ B ∈ L, B.card = q ∧ B.prod ∈ H
  | 0, _, _ => ⟨[], rfl, Multiset.zero_le _, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | r + 1, U, hU => by
    classical
    have hq_pos : 0 < q := hq ▸ Nat.card_pos
    rw [Nat.succ_mul] at hU
    have h2q : Group.gaoConstant (G ⧸ H) ≤ (U.map (QuotientGroup.mk' H)).card := by
      rw [Multiset.card_map]
      have : r * q + q + (q - 1) = r * q + (2 * q - 1) := by omega
      omega
    rcases Multiset.hasProdOneSubseq_iff_exists_prod_eq_one.mp
        (Group.hasProdOneSubseq_of_gaoConstant_le h2q) with ⟨T', hT'le, hT'card, hT'1⟩
    rcases exists_le_of_le_map_multiset (QuotientGroup.mk' H) hT'le with ⟨B, hBU, hBmap⟩
    have hBcard : B.card = q := by
      have h1 : (B.map (QuotientGroup.mk' H)).card = B.card := Multiset.card_map _ B
      rw [← h1, hBmap, hT'card, hq]
    have hBmem : B.prod ∈ H := by
      rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker, map_multiset_prod, hBmap, hT'1]
    have hUsub : r * q + (q - 1) ≤ (U - B).card := by
      have hcard : (U - B).card + B.card = U.card := by
        rw [← Multiset.card_add, tsub_add_cancel_of_le hBU]
      omega
    rcases exists_multiset_blocks_ker H q hq hgao r (U - B) hUsub with
      ⟨L', hL'len, hL'sum, hL'prop⟩
    refine ⟨B :: L', by simp [hL'len], ?_, fun B' hB' ↦ ?_⟩
    · rw [List.sum_cons]
      exact (add_le_add_right hL'sum B).trans_eq (add_tsub_cancel_of_le hBU)
    · rcases List.mem_cons.mp hB' with rfl | hmem
      · exact ⟨hBcard, hBmem⟩
      · exact hL'prop B' hmem

private lemma gaoConstant_le_two_mul_card_sub_one_aux (n : ℕ) :
    ∀ (G : Type*) [CommGroup G] [Finite G], Nat.card G = n →
      Group.gaoConstant G ≤ 2 * n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn
    have hn_pos : 0 < n := hn ▸ Nat.card_pos
    rcases le_or_gt n 1 with hn1 | hn2
    · have hn_eq1 : n = 1 := by omega
      have hle := Group.gaoConstant_le_card_mul_pred_add_one (G := G)
      rw [hn, hn_eq1] at hle
      rw [hn_eq1]
      omega
    · classical
      let _ : Fintype G := Fintype.ofFinite G
      let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have _ : Fact p.Prime := ⟨hp⟩
      have hp_dvd : p ∣ Fintype.card G := by
        rw [← Nat.card_eq_fintype_card, hn]
        exact Nat.minFac_dvd n
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hp_dvd
      let H : Subgroup G := Subgroup.zpowers g
      have hHcard : Nat.card H = p := by rw [Nat.card_zpowers, hg]
      have hHcyc : IsCyclic H :=
        ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, fun ⟨y, k, hk⟩ ↦
          ⟨k, Subtype.ext (by simpa [Subgroup.coe_zpow] using hk)⟩⟩⟩
      let q : ℕ := Nat.card (G ⧸ H)
      have hmul : q * p = n := by
        have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup H
        rw [hn, hHcard] at hc
        exact hc.symm
      have hq_pos : 0 < q := Nat.card_pos
      have hp2 : 2 ≤ p := hp.two_le
      have hq_lt : q < n := by
        calc q = q * 1 := (mul_one q).symm
          _ < q * p := Nat.mul_lt_mul_of_pos_left hp2 hq_pos
          _ = n := hmul
      have hgao_Q : Group.gaoConstant (G ⧸ H) ≤ 2 * q - 1 := ih q hq_lt (G ⧸ H) rfl
      have hgao_H : Group.gaoConstant H = 2 * p - 1 := by
        rw [Group.gaoConstant_eq_two_mul_card_sub_one, hHcard]
      rw [Group.gaoConstant_le_iff]
      refine ⟨by omega, fun S hS ↦ ?_⟩
      rw [hn]
      have hSlen : (2 * p - 1) * q + (q - 1) ≤ S.card := by
        have hqn : q ≤ n := hq_lt.le
        have h2pq : 2 * p * q = 2 * n := by
          calc 2 * p * q = 2 * (q * p) := by ring
            _ = 2 * n := by rw [hmul]
        have harith : (2 * p - 1) * q + (q - 1) = 2 * n - 1 := by
          rw [Nat.sub_mul, one_mul, h2pq]
          omega
        omega
      rcases exists_multiset_blocks_ker H q rfl hgao_Q (2 * p - 1) S hSlen with
        ⟨L, hLlen, hLsum, hLprop⟩
      let prodH : Multiset G → H := fun B ↦ if h : B.prod ∈ H then ⟨B.prod, h⟩ else 1
      have hprodH : ∀ B ∈ L, (prodH B : G) = B.prod := fun B hB ↦ by
        simp [prodH, (hLprop B hB).2]
      let Hseq : Multiset H := (L : Multiset (Multiset G)).map prodH
      have hHseq : Group.gaoConstant H ≤ Hseq.card := by
        rw [hgao_H]
        simp [Hseq, hLlen]
      rcases Multiset.hasProdOneSubseq_iff_exists_prod_eq_one.mp
          (Group.hasProdOneSubseq_of_gaoConstant_le hHseq) with ⟨T_H, hT_Hle, hT_Hcard, hT_H1⟩
      rcases exists_le_of_le_map_multiset prodH hT_Hle with ⟨L_sub, hL_sub_le, hL_sub_map⟩
      have hL_sub_mem : ∀ B ∈ L_sub, B ∈ L := fun B hB ↦
        Multiset.mem_coe.mp (Multiset.mem_of_le hL_sub_le hB)
      let T : Multiset G := L_sub.sum
      have hTS : T ≤ S := by
        rcases Multiset.le_iff_exists_add.mp hL_sub_le with ⟨L_rem, hL_eq⟩
        have hsum_le : L_sub.sum ≤ (L : Multiset (Multiset G)).sum := by
          rw [hL_eq, Multiset.sum_add]
          exact le_self_add
        have hcoe_sum : (L : Multiset (Multiset G)).sum = L.sum := Multiset.sum_coe L
        exact hsum_le.trans (hcoe_sum.le.trans hLsum)
      have hTcard : T.card = n := by
        rw [hHcard] at hT_Hcard
        have hc : L_sub.card = p := by
          simpa using (congrArg Multiset.card hL_sub_map).trans hT_Hcard
        rw [show T = L_sub.sum from rfl,
          multiset_card_sum_eq_mul q L_sub (fun B hB ↦ (hLprop B (hL_sub_mem B hB)).1), hc,
          mul_comm, hmul]
      have hTprod : T.prod = 1 := by
        have hmap1 : L_sub.map Multiset.prod = (L_sub.map prodH).map H.subtype := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun B hB ↦ (hprodH B (hL_sub_mem B hB)).symm
        rw [show T = L_sub.sum from rfl, multiset_prod_sum, hmap1, ← map_multiset_prod,
          hL_sub_map, hT_H1, map_one]
      exact Multiset.hasProdOneSubseq_iff_exists_prod_eq_one.mpr ⟨T, hTS, hTcard, hTprod⟩

/-- General finite-abelian Erdős–Ginzburg–Ziv / Gao upper bound: for every finite additive
abelian group $M$, $E_{\{1\}}(M) \le 2|M| - 1$. -/
theorem weightedZeroSumConstE_one_le_two_mul_card_sub_one (M : Type*) [AddCommGroup M]
    [Finite M] :
    weightedZeroSumConstE ℤ M ({1} : Set ℤ) ≤ 2 * Nat.card M - 1 := by
  rw [weightedZeroSumConstE_int_one_eq_gaoConstant]
  simpa [Nat.card_congr Multiplicative.toAdd] using
    gaoConstant_le_two_mul_card_sub_one_aux (Nat.card (Multiplicative M)) (Multiplicative M) rfl

/-- Over any ring $R$ and finite $R$-module $M$, if $A, B \subseteq R$ are nonempty and
$\mathrm{ringChar}(R) \mid |M|$, then $0 < E_{A,B}(M)$ and
$D_{A,B}(M) \le E_{A,B}(M) \le 2|M| - 1$. -/
theorem doublyWeightedZeroSumConstE_le_two_mul_card_sub_one_of_ringChar_dvd {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] {A B : Set R} (hA : A.Nonempty) (hB : B.Nonempty)
    (hdvd : ringChar R ∣ Nat.card M) :
    0 < doublyWeightedZeroSumConstE R M A B ∧
      doublyWeightedDavenport R M A B ≤ doublyWeightedZeroSumConstE R M A B ∧
      doublyWeightedZeroSumConstE R M A B ≤ 2 * Nat.card M - 1 := by
  rcases hA with ⟨a₀, ha₀⟩
  rcases hB with ⟨b₀, hb₀⟩
  have hm_pos : 0 < Nat.card M := Nat.card_pos
  have hE1 : weightedZeroSumConstE ℤ M ({1} : Set ℤ) ≤ 2 * Nat.card M - 1 :=
    weightedZeroSumConstE_one_le_two_mul_card_sub_one M
  have hup_pos : 0 < doublyWeightedZeroSumConstE R M A B ∧
      doublyWeightedZeroSumConstE R M A B ≤ 2 * Nat.card M - 1 := by
    refine doublyWeightedZeroSumConstE_pos_and_le_of_forall (by omega) fun S hS ↦ ?_
    have hhas := hasWeightedZeroSumSubseqOfLength_of_weightedZeroSumConstE_le
      (Set.singleton_nonempty (1 : ℤ)) (hE1.trans_eq hS.symm)
    rcases hasWeightedZeroSumSubseqOfLength_singleton_one.mp hhas with
      ⟨T, hTne, hTlen, hTsub, hTsum⟩
    have hTzs : IsDoublyWeightedZeroSum A B T := by
      rw [isDoublyWeightedZeroSum_iff]
      refine ⟨fun _ ↦ a₀, fun _ ↦ b₀, fun _ ↦ ha₀, fun _ ↦ hb₀, ?_, ?_⟩
      · have hsum' : ∑ i : Fin T.length, T[i] = 0 := by simpa [Fin.sum_univ_getElem] using hTsum
        rw [← Finset.smul_sum, hsum', smul_zero]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hTlen]
        have hm0 : (Nat.card M : R) = 0 := (CharP.cast_eq_zero_iff R (ringChar R) _).mpr hdvd
        rw [← mul_assoc, hm0, zero_mul, zero_mul]
    exact hasDoublyWeightedZeroSumSubseqOfLength_iff.mpr ⟨T, hTne, hTlen, hTsub, hTzs⟩
  exact ⟨hup_pos.1, (doublyWeightedDavenport_le_doublyWeightedZeroSumConstE_of_pos hup_pos.1).2,
    hup_pos.2⟩

private lemma doublyWeightedZeroSumConstE_one_one_zmod_pos_and_le {n : ℕ} [NeZero n] :
    0 < doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ({1} : Set (ZMod n)) ∧
      doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ({1} : Set (ZMod n)) ≤
        2 * n - 1 := by
  have hn_pos : 0 < n := NeZero.pos n
  refine doublyWeightedZeroSumConstE_pos_and_le_of_forall (by omega) fun S hS ↦ ?_
  have hcardS : 2 * n - 1 ≤ Multiset.card (S : Multiset (ZMod n)) := by simp [hS]
  rcases ZMod.erdos_ginzburg_ziv_multiset (S : Multiset (ZMod n)) hcardS with
    ⟨t, hts, htcard, htsum⟩
  obtain ⟨L, hLcoe⟩ := Quot.exists_rep t
  have hLlen : L.length = n := by simpa [← hLcoe] using htcard
  have hLsub : L.Subperm S := by
    have hle : (L : Multiset (ZMod n)) ≤ (S : Multiset (ZMod n)) := by simpa [← hLcoe] using hts
    exact Multiset.coe_le.mp hle
  have hLsum : L.sum = 0 := by simpa [← hLcoe] using htsum
  have hLzs : IsDoublyWeightedZeroSum ({1} : Set (ZMod n)) ({1} : Set (ZMod n)) L := by
    rw [isDoublyWeightedZeroSum_singleton_one_both]
    exact ⟨hLsum, by simp [hLlen]⟩
  have hLne : L ≠ [] := List.length_pos_iff.mp (by omega)
  simpa [Nat.card_zmod, hLlen] using
    hasDoublyWeightedZeroSumSubseqOfLength_of_subperm hLne hLsub hLzs

private lemma not_hasDoublyWeightedZeroSumSubseq_one_one_replicate {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasDoublyWeightedZeroSumSubseq ({1} : Set (ZMod n)) ({1} : Set (ZMod n))
      (List.replicate (n - 1) (0 : ZMod n) ++ List.replicate (n - 1) (1 : ZMod n)) := by
  rw [hasDoublyWeightedZeroSumSubseq_iff]
  rintro ⟨T, hTne, hTsub, hTzs⟩
  rcases isDoublyWeightedZeroSum_singleton_one_both.mp hTzs with ⟨hTsum, hTlen_cast⟩
  have hdvd : n ∣ T.length := (ZMod.natCast_eq_zero_iff T.length n).mp hTlen_cast
  have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
  have hTle : T.length ≤ 2 * n - 2 := by
    have := hTsub.length_le
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hTlen : T.length = n := by
    rcases hdvd with ⟨q, hq⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [mul_zero] at hq; omega
    · rcases eq_or_ne q 1 with rfl | hq1
      · rw [hq, mul_one]
      · have hq2 : 2 ≤ q := by omega
        have : 2 * n ≤ n * q := by rw [mul_comm 2 n]; exact Nat.mul_le_mul_left n hq2
        rw [hq] at hTle
        omega
  rcases List.sublist_append_iff.mp hTsub with ⟨T₁, T₂, rfl, hT₁, hT₂⟩
  have hT₁le : T₁.length ≤ n - 1 := by simpa using hT₁.length_le
  have hT₂le : T₂.length ≤ n - 1 := by simpa using hT₂.length_le
  rw [List.length_append] at hTlen
  have hT₁rep : T₁ = List.replicate T₁.length (0 : ZMod n) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hT₁.subset hx)⟩
  have hT₂rep : T₂ = List.replicate T₂.length (1 : ZMod n) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hT₂.subset hx)⟩
  have hsum_eq : (T₁ ++ T₂).sum = (T₂.length : ZMod n) := by
    rw [List.sum_append]
    conv_lhs => rw [hT₁rep, hT₂rep]
    simp
  rw [hsum_eq] at hTsum
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    ((ZMod.natCast_eq_zero_iff T₂.length n).mp hTsum)

/-- Evaluation of $D_{\{1\},\{1\}}(\mathbb{Z}/n\mathbb{Z})$ for every $n \ge 1$:
$D_{\{1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) = 2n - 1$. -/
theorem doublyWeightedDavenport_one_one_zmod {n : ℕ} [NeZero n] :
    doublyWeightedDavenport (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ({1} : Set (ZMod n)) =
      2 * n - 1 := by
  have hE := doublyWeightedZeroSumConstE_one_one_zmod_pos_and_le (n := n)
  have hDE := doublyWeightedDavenport_le_doublyWeightedZeroSumConstE_of_pos hE.1
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact absurd (Nat.lt_one_iff.mp hn0) (NeZero.ne n)
  · omega
  · have hlt : 2 * n - 2 < doublyWeightedDavenport (ZMod n) (ZMod n) ({1} : Set (ZMod n))
        ({1} : Set (ZMod n)) := by
      rw [lt_doublyWeightedDavenport_iff_of_pos hDE.1]
      exact ⟨List.replicate (n - 1) 0 ++ List.replicate (n - 1) 1,
        by simp; omega, not_hasDoublyWeightedZeroSumSubseq_one_one_replicate hn2⟩
    omega

/-- Evaluation of $E_{\{1\},\{1\}}(\mathbb{Z}/n\mathbb{Z})$ for every $n \ge 1$:
$E_{\{1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) = 2n - 1$. -/
theorem doublyWeightedZeroSumConstE_one_one_zmod {n : ℕ} [NeZero n] :
    doublyWeightedZeroSumConstE (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ({1} : Set (ZMod n)) =
      2 * n - 1 := by
  have hE := doublyWeightedZeroSumConstE_one_one_zmod_pos_and_le (n := n)
  have hDE := doublyWeightedDavenport_le_doublyWeightedZeroSumConstE_of_pos hE.1
  have hD := doublyWeightedDavenport_one_one_zmod (n := n)
  omega

private lemma sum_fin_mod_eq_pred_block {n : ℕ} (hn : 0 < n) (a : ℕ) :
    ∑ j : Fin n, (if (a + j.1) % n = n - 1 then (1 : ZMod n) else 0) = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  let j₀ : Fin n := ⟨(n - 1 + (n - a % n)) % n, Nat.mod_lt _ hn⟩
  have hj₀ : (a + j₀.1) % n = n - 1 := by
    have ha_mod : a % n < n := Nat.mod_lt a hn
    have hmod : (a + j₀.1) % n = (a % n + (n - 1 + (n - a % n))) % n := by
      simp [j₀, Nat.add_mod]
    rw [hmod]
    have heq : a % n + (n - 1 + (n - a % n)) = n + (n - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have huniq : ∀ j : Fin n, (a + j.1) % n = n - 1 → j = j₀ := by
    intro j hj
    have hmod_eq : ((a + j.1 : ℕ) : ZMod n) = ((a + j₀.1 : ℕ) : ZMod n) := by
      rw [← ZMod.natCast_mod (a + j.1) n, ← ZMod.natCast_mod (a + j₀.1) n, hj, hj₀]
    push_cast at hmod_eq
    have hjcast : ((j.1 : ℕ) : ZMod n) = ((j₀.1 : ℕ) : ZMod n) := add_left_cancel hmod_eq
    have hjval := congrArg ZMod.val hjcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j₀.2] at hjval
    exact Fin.ext hjval
  rw [Finset.sum_eq_single j₀
    (fun j _ hjne ↦ by
      split_ifs with hmod
      · exact absurd (huniq j hmod) hjne
      · rfl)
    (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)]
  simp [hj₀]

private lemma sum_fin_mul_mod_eq_pred {n : ℕ} (hn : 0 < n) (k a : ℕ) :
    ∑ r : Fin (k * n), (if (a + r.1) % n = n - 1 then (1 : ZMod n) else 0) = (k : ZMod n) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hlen : (k + 1) * n = k * n + n := Nat.succ_mul k n
    refine (Fintype.sum_equiv (finCongr hlen) _
      (fun r : Fin (k * n + n) ↦ if (a + r.1) % n = n - 1 then (1 : ZMod n) else 0)
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]
    have hl : ∑ i : Fin (k * n),
        (if (a + (Fin.castAdd n i).1) % n = n - 1 then (1 : ZMod n) else 0) = (k : ZMod n) :=
      ih a
    have hr : ∑ j : Fin n,
        (if (a + (Fin.natAdd (k * n) j).1) % n = n - 1 then (1 : ZMod n) else 0) = 1 := by
      simpa [Fin.val_natAdd, add_assoc] using sum_fin_mod_eq_pred_block hn (a + k * n)
    rw [hl, hr, Nat.cast_add, Nat.cast_one]

/-- Evaluation of $C_{\{1\},\{1\}}(\mathbb{Z}/n\mathbb{Z})$ for every $n \ge 1$:
$C_{\{1\},\{1\}}(\mathbb{Z}/n\mathbb{Z}) = n^2$. -/
theorem doublyWeightedConsecZeroSum_one_one_zmod {n : ℕ} [NeZero n] :
    doublyWeightedConsecZeroSum (ZMod n) (ZMod n) ({1} : Set (ZMod n)) ({1} : Set (ZMod n)) =
      n ^ 2 := by
  have hn_pos : 0 < n := NeZero.pos n
  have hchar : 0 < ringChar (ZMod n) := by rw [ZMod.ringChar_zmod_n]; exact hn_pos
  have hpos : 0 < doublyWeightedConsecZeroSum (ZMod n) (ZMod n) ({1} : Set (ZMod n))
      ({1} : Set (ZMod n)) :=
    doublyWeightedConsecZeroSum_pos_of_ringChar_pos (ZMod n) (ZMod n) ⟨1, rfl⟩ ⟨1, rfl⟩ hchar
  have hup : doublyWeightedConsecZeroSum (ZMod n) (ZMod n) ({1} : Set (ZMod n))
      ({1} : Set (ZMod n)) ≤ n ^ 2 := by
    have hdvd : ringChar (ZMod n) ∣ Nat.card (ZMod n) := by
      rw [ZMod.ringChar_zmod_n, Nat.card_zmod]
    simpa [Nat.card_zmod] using
      doublyWeightedConsecZeroSum_le_card_sq_of_ringChar_dvd (ZMod n) (ZMod n)
        ⟨1, rfl⟩ ⟨1, rfl⟩ hchar hdvd
  have hlow : n ^ 2 - 1 < doublyWeightedConsecZeroSum (ZMod n) (ZMod n) ({1} : Set (ZMod n))
      ({1} : Set (ZMod n)) := by
    rw [lt_doublyWeightedConsecZeroSum_iff_of_pos hpos]
    let g : Fin (n ^ 2 - 1) → ZMod n := fun i ↦ if i.1 % n = n - 1 then 1 else 0
    refine ⟨List.ofFn g, by simp, ?_⟩
    rw [hasDoublyWeightedConsecZeroSum_iff]
    rintro ⟨T, hTne, ⟨L, R, hLR⟩, hTzs⟩
    rcases isDoublyWeightedZeroSum_singleton_one_both.mp hTzs with ⟨hTsum, hTlen_cast⟩
    have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
    have hTle : L.length + T.length ≤ n ^ 2 - 1 := by
      have := congrArg List.length hLR
      simp only [List.length_append, List.length_ofFn] at this
      omega
    have hdvd : n ∣ T.length := (ZMod.natCast_eq_zero_iff T.length n).mp hTlen_cast
    rcases hdvd with ⟨k, hk⟩
    have hk_eq : T.length = k * n := by rw [hk, mul_comm]
    have hk_pos : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [zero_mul] at hk_eq; omega
      · omega
    have hk_lt : k < n := by
      by_contra! hge
      have : n * n ≤ k * n := Nat.mul_le_mul_right n hge
      have hsq : n ^ 2 = n * n := sq n
      omega
    have hT_get : ∀ r : Fin T.length,
        T[r] = g ⟨L.length + r.1, by omega⟩ := by
      intro r
      have h1 : (L ++ T ++ R)[L.length + r.1]'(by
          simp only [List.length_append]; omega) = T[r] := by
        refine (List.getElem_of_eq (List.append_assoc L T R) _).trans ?_
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact List.getElem_append_left r.2
      have h2 : (L ++ T ++ R)[L.length + r.1]'(by
          simp only [List.length_append]; omega) =
          (List.ofFn g)[L.length + r.1]'(by simp; omega) :=
        List.getElem_of_eq hLR _
      rw [← h1, h2, List.getElem_ofFn]
    have hsum_calc : T.sum = (k : ZMod n) := by
      have hsum1 : T.sum = ∑ r : Fin T.length, T[r] := by simp [Fin.sum_univ_getElem]
      rw [hsum1]
      have hsum2 : ∑ r : Fin T.length, T[r] =
          ∑ r : Fin (k * n), g ⟨L.length + r.1, by omega⟩ := by
        refine (Fintype.sum_equiv (finCongr hk_eq) _
          (fun r : Fin (k * n) ↦ g ⟨L.length + r.1, by omega⟩) fun r ↦ ?_)
        exact hT_get r
      rw [hsum2]
      exact sum_fin_mul_mod_eq_pred hn_pos k L.length
    rw [hsum_calc] at hTsum
    exact Nat.not_dvd_of_pos_of_lt hk_pos hk_lt ((ZMod.natCast_eq_zero_iff k n).mp hTsum)
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn_pos
  omega

/-- Joint non-vacuity benchmark on $\mathbb{Z}/6\mathbb{Z}$ (even composite modulus $n = 6$):
verifies $C_{A,\{1\}}(6) = 2 C_A(6)$, $D_A(6) = 3$, $D_{A,\{1\}}(6) = 5$, and
$E_A(6) \le E_{A,\{1\}}(6) \le 6 - 2 + 5$ for $A = \{\pm 1\}$. -/
theorem nonvacuity_even_zmod_six :
    Nontrivial (ZMod 6) ∧ 2 ≤ (6 : ℕ) ∧ Even (6 : ℕ) ∧
      doublyWeightedConsecZeroSum (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
          ({1} : Set (ZMod 6)) =
        2 * Module.weightedConsecZeroSum (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) ∧
      Module.weightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) = 3 ∧
      doublyWeightedDavenport (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
          ({1} : Set (ZMod 6)) = 5 ∧
      weightedZeroSumConstE (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6)) ≤
        doublyWeightedZeroSumConstE (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
          ({1} : Set (ZMod 6)) ∧
      doublyWeightedZeroSumConstE (ZMod 6) (ZMod 6) ({1, -1} : Set (ZMod 6))
          ({1} : Set (ZMod 6)) ≤ 6 - 2 + 5 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have heven6 : Even (6 : ℕ) := ⟨3, rfl⟩
  have hC := doublyWeightedConsecZeroSum_pmOne_one_zmod_eq (n := 6) (by omega)
  have hDA := weightedDavenport_pmOne_zmod_six
  have hDB := doublyWeightedDavenport_pmOne_one_zmod_six
  have hE := doublyWeightedZeroSumConstE_pmOne_one_zmod_bounds_of_even (n := 6) (by omega) heven6
  refine ⟨inferInstance, by omega, heven6, hC, hDA, hDB, hE.1, ?_⟩
  rw [hDB] at hE
  exact hE.2

/-- Joint non-vacuity benchmark on $\mathbb{Z}/5\mathbb{Z}$ (odd modulus $n = 5$): verifies
$E_{A,\{1\}}(5) = 9$ and $D_{A,\{1\}}(5) \le 2 D_A(5)$ for $A = \{\pm 1\}$. -/
theorem nonvacuity_odd_zmod_five :
    Odd (5 : ℕ) ∧ 2 ≤ (5 : ℕ) ∧
      doublyWeightedZeroSumConstE (ZMod 5) (ZMod 5) ({1, -1} : Set (ZMod 5))
          ({1} : Set (ZMod 5)) = 9 ∧
      doublyWeightedDavenport (ZMod 5) (ZMod 5) ({1, -1} : Set (ZMod 5)) ({1} : Set (ZMod 5)) ≤
        2 * Module.weightedDavenport (ZMod 5) (ZMod 5) ({1, -1} : Set (ZMod 5)) := by
  have hodd5 : Odd (5 : ℕ) := ⟨2, rfl⟩
  have hE := doublyWeightedZeroSumConstE_pmOne_one_zmod_eq_of_odd (n := 5) (by omega) hodd5
  have hD := doublyWeightedDavenport_pmOne_one_zmod_le_two_mul (n := 5) (by omega)
  exact ⟨hodd5, by omega, hE.1.trans (by simpa using hE.2), hD⟩

/-- Joint non-vacuity benchmark on $k = 2$, $n = 4$ (prime-power modulus $2^2$): verifies all
exact evaluations $C_A(4) = 4$, $C_{A,\{1\}}(4) = 8$, $D_A(4) = 3$, and $D_{A,\{1\}}(4) = 4$. -/
theorem nonvacuity_two_pow_four :
    Module.weightedConsecZeroSum (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) = 4 ∧
      doublyWeightedConsecZeroSum (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
          ({1} : Set (ZMod 4)) = 8 ∧
      Module.weightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) = 3 ∧
      doublyWeightedDavenport (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
          ({1} : Set (ZMod 4)) = 4 := by
  have hC1 : Module.weightedConsecZeroSum (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4)) = 4 := by
    simpa using weightedConsecZeroSum_pmOne_zmod_two_pow (k := 2) (by omega)
  have hC2 : doublyWeightedConsecZeroSum (ZMod 4) (ZMod 4) ({1, -1} : Set (ZMod 4))
      ({1} : Set (ZMod 4)) = 8 := by
    simpa using doublyWeightedConsecZeroSum_pmOne_one_zmod_two_pow (k := 2) (by omega)
  have hD := zmod_four_pmOne_davenport_eq
  exact ⟨hC1, hC2, hD.1, hD.2.1⟩

end Section6

end Papers.arxiv_2603_07251
