module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.Algorithms
public import Papers.arxiv_2608_20234.PrimeTransfer
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# General Prime Section Table, Kernel Closure, and Transfer Automaton

Formalization of `prop:table` (L1065–1118), `lem:closure` (L1124–1154), and the
`(p + |I| + 3)`-state transfer automaton (`sec:transfer`, L943–972) from Section 4 of
`arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling
Construction* by Claude Gravel), using standard Lean axioms.

## Main declarations

- `IsPureDigitCol`, `findPureDigitCol`, `findPureDigitCol_eq_some_iff`: pure digit columns.
- `propTableRHS`, `prop_table`, `prop_table_i`–`prop_table_vi`: 6-case table (`prop:table`).
- `lem_closure`: section closure of `Δ`, `c • Δ_𝒞`, `Δ_H`, `D^j`, and `0` (`lem:closure`).
- `PrimeTransferState`, `card_primeTransferState`, `evalPrimeState`, `primeAutomatonOutput`,
  `evalPrimeState_zero_zero`, `primeTransferDelta`, `primeSectionOp_evalPrimeState`,
  `primeTransferDelta_zero_zero`: transfer automaton state space and closure (`thm:transfer`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_20234

/-! ### Pure digit columns and elementary column arithmetic -/

section PureColumns

/-- A digit column `a : I → Fin p` is pure nonzero along `j` when `colVec a = k • ε^j` for some
`1 ≤ k ≤ p - 1`. -/
def IsPureDigitCol {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) (j : I) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ colVec a = k • unitVec j

/-- Definitional unfolding of `IsPureDigitCol`. -/
lemma isPureDigitCol_def {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) (j : I) :
    IsPureDigitCol a j ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ colVec a = k • unitVec j := by rfl

/-- The coordinate `j` of a pure nonzero digit column is unique. -/
lemma isPureDigitCol_unique {p : ℕ} {I : Type*} [Fintype I] {a : I → Fin p} {j₁ j₂ : I}
    (h₁ : IsPureDigitCol a j₁) (h₂ : IsPureDigitCol a j₂) : j₁ = j₂ := by
  classical
  rcases h₁ with ⟨k₁, hk₁, _, hcol₁⟩
  rcases h₂ with ⟨k₂, _, _, hcol₂⟩
  have heq := congrArg (fun f : I →₀ ℕ ↦ f j₁) (hcol₁.symm.trans hcol₂)
  simp only [Finsupp.smul_apply, smul_eq_mul, unitVec_apply, ↓reduceIte, mul_one] at heq
  by_contra hne; simp [Ne.symm hne] at heq; omega

/-- Computable finder returning `some j` iff `(Finset.univ.filter (fun i ↦ a i ≠ 0)) = {j}`,
and `none` otherwise. -/
def findPureDigitCol {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) : Option I :=
  let s := Finset.univ.filter (fun i ↦ (a i : ℕ) ≠ 0)
  if hs : s.card = 1 then
    some (s.choose (fun _ ↦ True) (by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs
      refine ⟨j, ⟨hj ▸ Finset.mem_singleton_self j, trivial⟩, fun y hy ↦ ?_⟩
      have hm := hy.1; rw [hj, Finset.mem_singleton] at hm; exact hm))
  else none

/-- Characterization `findPureDigitCol a = some j ↔ IsPureDigitCol a j`. -/
lemma findPureDigitCol_eq_some_iff {p : ℕ} {I : Type*} [Fintype I]
    (a : I → Fin p) (j : I) : findPureDigitCol a = some j ↔ IsPureDigitCol a j := by
  classical
  constructor
  · intro h
    dsimp only [findPureDigitCol] at h
    split_ifs at h with hs
    · have hmem : j ∈ Finset.univ.filter (fun i ↦ (a i : ℕ) ≠ 0) := by
        rw [← Option.some.inj h]; exact Finset.choose_mem _ _ _
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hs
      have hjj₀ : j = j₀ := by
        have hm := hmem; rw [hj₀, Finset.mem_singleton] at hm; exact hm
      subst hjj₀
      have hne0 : (a j : ℕ) ≠ 0 := (Finset.mem_filter.mp hmem).2
      refine ⟨(a j : ℕ), Nat.pos_of_ne_zero hne0, Nat.le_pred_of_lt (a j).isLt, ?_⟩
      ext i; simp only [colVec_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply]
      split_ifs with hij
      · subst hij; rw [mul_one]
      · have hni : i ∉ Finset.univ.filter (fun k ↦ (a k : ℕ) ≠ 0) := by
          rw [hj₀, Finset.mem_singleton]; exact Ne.symm hij
        have hai : (a i : ℕ) = 0 := by
          by_contra hc; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
        rw [hai, mul_zero]
  · rintro ⟨k, hk1, hk2, hcol⟩
    have hs_eq : Finset.univ.filter (fun i ↦ (a i : ℕ) ≠ 0) = {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hci := congrArg (fun f : I →₀ ℕ ↦ f i) hcol
      simp only [colVec_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply] at hci
      constructor
      · intro hai; by_contra hij
        simp only [Ne.symm hij, ↓reduceIte, mul_zero] at hci; exact hai hci
      · rintro rfl; simp only [↓reduceIte, mul_one] at hci; omega
    have hcard : (Finset.univ.filter (fun i ↦ (a i : ℕ) ≠ 0)).card = 1 := by
      rw [hs_eq, Finset.card_singleton]
    dsimp only [findPureDigitCol]
    split_ifs
    congr 1
    exact Finset.mem_singleton.mp (hs_eq.subset (Finset.choose_mem _ _ _))

private lemma isPureDigitCol_ne_zero {p : ℕ} [NeZero p] {I : Type*} [Fintype I]
    {a : I → Fin p} {j : I} (ha : IsPureDigitCol a j) : a ≠ 0 := by
  classical
  rintro rfl; rcases ha with ⟨k, hk1, _, hcol⟩
  have hj := congrArg (fun f : I →₀ ℕ ↦ f j) hcol
  simp only [colVec_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul,
    unitVec_apply, ↓reduceIte, mul_one] at hj
  omega

private lemma isPureDigitCol_monWeight_le {p : ℕ} {I : Type*} [Fintype I]
    {a : I → Fin p} {j : I} (ha : IsPureDigitCol a j) : monWeight (colVec a) ≤ p - 1 := by
  rcases ha with ⟨k, _, hk2, hcol⟩; rwa [hcol, monWeight_nsmul, monWeight_unitVec, mul_one]

private lemma monWeight_colVec_eq_zero_iff {p : ℕ} [NeZero p] {I : Type*} [Fintype I]
    {a : I → Fin p} : monWeight (colVec a) = 0 ↔ a = 0 := by
  rw [monWeight_eq_zero_iff]
  exact ⟨fun h ↦ colVec_injective (h.trans colVec_zero.symm), fun h ↦ h ▸ colVec_zero⟩

private lemma monWeight_colVec_pos_iff {p : ℕ} [NeZero p] {I : Type*} [Fintype I]
    {a : I → Fin p} : 0 < monWeight (colVec a) ↔ a ≠ 0 :=
  Nat.pos_iff_ne_zero.trans monWeight_colVec_eq_zero_iff.not

private lemma p_nsmul_add_colVec_le_imp {p : ℕ} {I : Type*} [Fintype I] {v z : I →₀ ℕ}
    {a b : I → Fin p} (hle : p • v + colVec a ≤ p • z + colVec b) : v ≤ z := by
  intro i; have hi := hle i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply] at hi
  have ha := (a i).isLt; have hb := (b i).isLt; nlinarith

private lemma p_nsmul_add_colVec_eq_iff {p : ℕ} {I : Type*} [Fintype I] {v z : I →₀ ℕ}
    {a b : I → Fin p} : p • v + colVec a = p • z + colVec b ↔ v = z ∧ a = b := by
  refine ⟨fun heq ↦ ?_, fun ⟨hv, ha⟩ ↦ by subst hv ha; rfl⟩
  have hvz : v = z := le_antisymm (p_nsmul_add_colVec_le_imp heq.le)
    (p_nsmul_add_colVec_le_imp heq.symm.le)
  subst hvz; exact ⟨rfl, colVec_injective (add_left_cancel heq)⟩

private lemma eq_of_le_of_monWeight_eq {I : Type*} {x y : I →₀ ℕ} (hle : x ≤ y)
    (hwt : monWeight x = monWeight y) : x = y := by
  by_contra hne; exact (monWeight_lt_of_lt (lt_of_le_of_ne hle hne)).ne hwt

private lemma wordCounts_take_le {I : Type*} (u : List I) (m : ℕ) :
    wordCounts (u.take m) ≤ wordCounts u := by
  have h : wordCounts u = wordCounts (u.take m) + wordCounts (u.drop m) := by
    rw [← wordCounts_append, List.take_append_drop]
  rw [h]; exact le_self_add

private lemma wordCounts_replicate {I : Type*} (n : ℕ) (a : I) :
    wordCounts (List.replicate n a) = n • unitVec a := by
  induction n with | zero => simp | succ n ih =>
    rw [List.replicate_succ, wordCounts_cons, ih, succ_nsmul, add_comm]

private lemma mem_ContSet_iff_notMem_Hm' {I : Type*} (m : ℕ) (x : I →₀ ℕ) :
    x ∈ ContSet I m ↔ x ∉ Hm I m :=
  (mem_ContSet I m x).trans (mem_Hm I m x).not.symm

private lemma mem_Hm_of_notMem_ContSet {I : Type*} {p : ℕ} {x : I →₀ ℕ} (h : x ∉ ContSet I p) :
    x ∈ Hm I p :=
  not_not.mp fun hnm ↦ h ((mem_ContSet_iff_notMem_Hm' p x).mpr hnm)

private lemma multinomialCoeff_eq_nat_multinomial {I : Type*} [Fintype I] (x : I →₀ ℕ) :
    multinomialCoeff x = Nat.multinomial Finset.univ x := by
  rw [multinomialCoeff_def, Finsupp.multinomial_eq, Nat.multinomial, Nat.multinomial]
  have hs : x.support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.sum_subset hs (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Finset.prod_subset hs (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]

end PureColumns

/-! ### Closed-form section table (`prop:table`, L1065–1118) -/

section PropTable

/-- Explicit 6-case closed form for `primeSectionOp a b (primeKernel p)` (`prop:table`). -/
noncomputable def propTableRHS {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (a b : I → Fin p) : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p := by
  classical
  exact if a = 0 ∧ b = 0 then primeKernel p
    else match (if b = 0 then findPureDigitCol a else none) with
    | some j => carryKernel p j
    | none =>
      if b = a ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1 then certH p
      else if a ≤ b ∧ a ≠ b ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1 ∧
          monWeight (colVec b) = p then
        (multinomialCoeff (colVec b - colVec a) : ZMod p) • certC p
      else if b = a ∧ p ≤ monWeight (colVec a) then certUniv
      else 0

private lemma propTableRHS_i {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (ha : a = 0) (hb : b = 0) : propTableRHS a b = primeKernel p := by
  classical rw [propTableRHS, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hb⟩ h)]

private lemma propTableRHS_ii {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    {j : I} (ha : IsPureDigitCol a j) (hb : b = 0) : propTableRHS a b = carryKernel p j := by
  classical
  have hne0 := isPureDigitCol_ne_zero ha
  rw [propTableRHS, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne0),
    ite_eq_left_iff.mpr (fun h ↦ absurd hb h), (findPureDigitCol_eq_some_iff a j).mpr ha]

private lemma propTableRHS_iii {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (hba : b = a) (ha : a ≠ 0) (hwt : monWeight (colVec a) ≤ p - 1) :
    propTableRHS a b = certH p := by
  classical
  have hb0 : b ≠ 0 := hba ▸ ha
  rw [propTableRHS, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ha),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hba, ha, hwt⟩ h)]

private lemma propTableRHS_iv {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (hab : a ≤ b) (hne : a ≠ b) (ha : a ≠ 0) (hwa : monWeight (colVec a) ≤ p - 1)
    (hwb : monWeight (colVec b) = p) :
    propTableRHS a b = (multinomialCoeff (colVec b - colVec a) : ZMod p) • certC p := by
  classical
  have hp : p.Prime := Fact.out
  have hb0 : b ≠ 0 :=
    fun h ↦ hp.ne_zero (by rw [h, colVec_zero, monWeight_zero] at hwb; exact hwb.symm)
  rw [propTableRHS, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ha),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
  dsimp only
  split_ifs with h1 h2
  · exact absurd h1.1 hne.symm
  · rfl
  all_goals exact absurd ⟨hab, hne, ha, hwa, hwb⟩ h2

private lemma propTableRHS_v {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (hba : b = a) (hwt : p ≤ monWeight (colVec a)) : propTableRHS a b = certUniv := by
  classical
  have hp : p.Prime := Fact.out
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, colVec_zero, monWeight_zero] at hwt; exact absurd hwt hp.pos.not_ge
  have hb0 : b ≠ 0 := hba ▸ ha0
  rw [propTableRHS, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ha0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
  dsimp only
  split_ifs with h1 h2 h3
  · have := hp.pos; have := h1.2.2; omega
  · exact absurd hba.symm h2.2.1
  · rfl
  · exact absurd ⟨hba, hwt⟩ h3

private lemma propTableRHS_vi {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (h1 : ¬(a = 0 ∧ b = 0)) (h2 : ∀ j : I, ¬(IsPureDigitCol a j ∧ b = 0))
    (h3 : ¬(b = a ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1))
    (h4 : ¬(a ≤ b ∧ a ≠ b ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1 ∧ monWeight (colVec b) = p))
    (h5 : ¬(b = a ∧ p ≤ monWeight (colVec a))) : propTableRHS a b = 0 := by
  classical
  rw [propTableRHS, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  have hm : (if b = 0 then findPureDigitCol a else none) = none := by
    split_ifs with hb0
    · by_contra hne
      cases hfc : findPureDigitCol a with
      | none => exact hne hfc
      | some j => exact h2 j ⟨(findPureDigitCol_eq_some_iff a j).mp hfc, hb0⟩
    · rfl
  rw [hm]; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3),
    ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_right_of_eq_false _ _ (eq_false h5)]

private def PathTo (p : ℕ) {I : Type*} (ζ w₀ : I →₀ ℕ) : Type _ :=
  {u : List I // wordCounts u = ζ - w₀ ∧
    ∀ m < u.length, w₀ + wordCounts (u.take m) ∉ Hm I p \ {ζ}}

private lemma pathCount_eq_card_pathTo {p : ℕ} {I : Type*} {w₀ ζ : I →₀ ℕ} (hle : w₀ ≤ ζ)
    (hζ : ζ ∈ Hm I p) : primePathCount p w₀ ζ = Nat.card (PathTo p ζ w₀) := by
  classical
  rw [primePathCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd hζ h),
    dpAvoidingCount_eq_card _ hle]; rfl

private lemma pathTo_empty_eq_zero {p : ℕ} {I : Type*} {w₀ ζ : I →₀ ℕ}
    (hζ : ζ ∈ Hm I p) (himp : IsEmpty (PathTo p ζ w₀)) : primeKernel p w₀ ζ = 0 := by
  by_cases hle : w₀ ≤ ζ
  · rw [primeKernel_def, pathCount_eq_card_pathTo hle hζ, Nat.card_of_isEmpty, Nat.cast_zero]
  · exact primeKernel_of_not_le p hle

private lemma crossing_eq_p_nsmul_of_mem_ContSet {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {y z : I →₀ ℕ} {b : I → Fin p} (hy_le : y ≤ p • z + colVec b) (hyC : y ∈ ContSet I p)
    (hy_wt : monWeight y = p * monWeight z) : y = p • z := by
  have hp : p.Prime := Fact.out
  obtain ⟨w, hw_le, hy_eq⟩ := (lem_upper (p := p) (z := z) (b := b)).1 hy_le
    ((lem_crossing hyC (hy_wt ▸ dvd_mul_right p _)).1)
  have hwt_w : monWeight w = monWeight z := by
    have h1 : p * monWeight w = p * monWeight z := by rw [← monWeight_nsmul, ← hy_eq, hy_wt]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  rw [hy_eq, eq_of_le_of_monWeight_eq hw_le hwt_w]

private lemma pathTo_crossing_pz {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {v z : I →₀ ℕ} {a b : I → Fin p} (hv_lt : monWeight v < monWeight z)
    (ha_le : monWeight (colVec a) ≤ p - 1) (hb_pos : 0 < monWeight (colVec b))
    (hle : p • v + colVec a ≤
      p • z + colVec b) (u : PathTo p (p • z + colVec b) (p • v + colVec a)) :
    let s := p * monWeight z - monWeight (p • v + colVec a)
    s < u.1.length ∧ (p • v + colVec a) + wordCounts (u.1.take s) = p • z ∧
      z ∈ ContSet I p := by
  intro s
  have hw₀_wt : monWeight (p • v + colVec a) = p * monWeight v + monWeight (colVec a) := by
    rw [monWeight_add, monWeight_nsmul]
  have hζ_wt : monWeight (p • z + colVec b) = p * monWeight z + monWeight (colVec b) := by
    rw [monWeight_add, monWeight_nsmul]
  have hu_len : u.1.length = p * monWeight z + monWeight (colVec b) -
      monWeight (p • v + colVec a) := by
    rw [← monWeight_wordCounts, u.2.1]
    have hwt := congrArg monWeight (add_tsub_cancel_of_le hle)
    rw [monWeight_add, hζ_wt] at hwt; omega
  have hs_lt : s < u.1.length := by
    have hp := (Fact.out : p.Prime).pos
    have : p * (monWeight v + 1) ≤ p * monWeight z := Nat.mul_le_mul_left p hv_lt
    rw [Nat.mul_add, mul_one] at this; omega
  have hyC := avoiding_mem_ContSet_of_notMem_diff hle u.2.1 u.2.2 s hs_lt
  have hy_le : (p • v + colVec a) + wordCounts (u.1.take s) ≤ p • z + colVec b := by
    have h1 := add_le_add (le_refl (p • v + colVec a)) (wordCounts_take_le u.1 s)
    rwa [u.2.1, add_tsub_cancel_of_le hle] at h1
  have hy_wt : monWeight ((p • v + colVec a) + wordCounts (u.1.take s)) = p * monWeight z := by
    have hp := (Fact.out : p.Prime).pos
    have : p * (monWeight v + 1) ≤ p * monWeight z := Nat.mul_le_mul_left p hv_lt
    rw [Nat.mul_add, mul_one] at this
    rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hs_lt.le]; omega
  have hypz := crossing_eq_p_nsmul_of_mem_ContSet hy_le hyC hy_wt
  exact ⟨hs_lt, hypz, (p_nsmul_mem_ContSet_iff z).mp (hypz ▸ hyC)⟩

private lemma list_take_eq_replicate {I : Type*} {u : List I} {s : ℕ} (hs : s ≤ u.length)
    {j : I} (hj : ∀ t < s, u[t]? = some j) : u.take s = List.replicate s j := by
  refine List.ext_getElem (by simp [hs]) fun t ht₁ _ ↦ ?_
  have hts : t < s := by simpa [hs] using ht₁
  have hu : u[t]? = some j := hj t hts
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hts hs)] at hu
  rw [List.getElem_take, Option.some.inj hu, List.getElem_replicate]

private lemma pure_col_step_le {p : ℕ} {I : Type*} [Fintype I] {v z : I →₀ ℕ}
    {a : I → Fin p} {j : I} {k : ℕ} (hk1 : 1 ≤ k) (hcol : colVec a = k • unitVec j)
    (hle : p • v + colVec a ≤ p • z) : p • (v + unitVec j) ≤ p • z := by
  classical
  intro i; have hi := hle i; rw [hcol] at hi
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply] at hi ⊢
  by_cases hij : j = i
  · subst hij; simp only [↓reduceIte, mul_one] at hi ⊢
    have hvz : v j < z j := by_contra fun h ↦ by
      have := Nat.mul_le_mul_left p (not_lt.mp h); omega
    exact Nat.mul_le_mul_left p hvz
  · simp only [hij, ↓reduceIte, mul_zero, add_zero] at hi ⊢; exact hi

private lemma b_zero_head_decomp {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {v z : I →₀ ℕ} {a : I → Fin p} {j : I} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1)
    (hcol : colVec a = k • unitVec j) (hle : p • v + colVec a ≤ p • z)
    (u : PathTo p (p • z) (p • v + colVec a)) :
    p - k ≤ u.1.length ∧ u.1.take (p - k) = List.replicate (p - k) j ∧
      (p • v + colVec a) + wordCounts (u.1.take (p - k)) = p • (v + unitVec j) := by
  have ha_ne : a ≠ 0 := isPureDigitCol_ne_zero ⟨k, hk1, hk2, hcol⟩
  have ha_wt : monWeight (colVec a) = k := by
    rw [hcol, monWeight_nsmul, monWeight_unitVec, mul_one]
  have hv_lt_z : monWeight v < monWeight z := by
    have hwt := monWeight_le_of_le hle
    rw [monWeight_add, monWeight_nsmul, ha_wt, monWeight_nsmul] at hwt
    exact Nat.lt_of_mul_lt_mul_left (by omega : p * monWeight v < p * monWeight z)
  have hu_len : u.1.length = p * monWeight z - (p * monWeight v + k) := by
    rw [← monWeight_wordCounts, u.2.1]
    have hwt := congrArg monWeight (add_tsub_cancel_of_le hle)
    rw [monWeight_add, monWeight_add, monWeight_nsmul, ha_wt, monWeight_nsmul] at hwt; omega
  have hs_le : p - k ≤ u.1.length := by
    have hp := (Fact.out : p.Prime).pos
    have : p * (monWeight v + 1) ≤ p * monWeight z := Nat.mul_le_mul_left p hv_lt_z
    rw [Nat.mul_add, mul_one] at this; omega
  have havC := avoiding_mem_ContSet_of_notMem_diff hle u.2.1 u.2.2
  have hy_wt : monWeight ((p • v + colVec a) + wordCounts (u.1.take (p - k))) =
      p * monWeight v + p := by
    rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hs_le,
      monWeight_add, monWeight_nsmul, ha_wt]; omega
  have hy_dvd : ∀ i, p ∣ ((p • v + colVec a) + wordCounts (u.1.take (p - k))) i := by
    rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
    · intro i
      have htk : u.1.take (p - k) = u.1 := List.take_of_length_le hs_eq.symm.le
      rw [htk, u.2.1, add_tsub_cancel_of_le hle, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right p (z i)
    · exact (lem_crossing (havC (p - k) hs_lt)
        (hy_wt ▸ (by rw [← Nat.mul_add_one]; exact dvd_mul_right p (monWeight v + 1)))).1
  obtain ⟨j', k', hk1', hk2', hcol', _, hstep, hy_eq, _⟩ :=
    lem_head ha_ne havC hs_le hy_wt hy_dvd
  have hj_eq : j' = j := isPureDigitCol_unique ⟨k', hk1', hk2', hcol'⟩ ⟨k, hk1, hk2, hcol⟩
  subst hj_eq
  have hk_eq : k' = k := by
    have h1 := congrArg monWeight hcol'
    rw [ha_wt, monWeight_nsmul, monWeight_unitVec, mul_one] at h1; exact h1.symm
  subst hk_eq
  exact ⟨hs_le, list_take_eq_replicate hs_le hstep, hy_eq⟩

private lemma b_zero_pure_equiv {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {v z : I →₀ ℕ} {a : I → Fin p} {j : I} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1)
    (hcol : colVec a = k • unitVec j) (hvC : v ∈ ContSet I p)
    (hle : p • v + colVec a ≤ p • z) :
    Nonempty (PathTo p (p • z) (p • v + colVec a) ≃ PathTo p (p • z) (p • (v + unitVec j))) := by
  classical
  have hp : p.Prime := Fact.out
  let w₀ := p • v + colVec a; let w₁ := p • (v + unitVec j)
  have hle₁ : w₁ ≤ p • z := pure_col_step_le hk1 hcol hle
  have hw₀_add : w₀ + (p - k) • unitVec j = w₁ := by
    simp only [w₀, w₁, hcol, add_assoc, ← add_smul, Nat.add_sub_cancel' (by omega : k ≤ p),
      smul_add]
  refine ⟨{
    toFun := fun ⟨u, hu, hav⟩ ↦ by
      obtain ⟨hs_le, _, hy_eq⟩ := b_zero_head_decomp hk1 hk2 hcol hle ⟨u, hu, hav⟩
      refine ⟨u.drop (p - k), ?_, fun m hm ↦ ?_⟩
      · apply add_left_cancel (a := w₁); rw [add_tsub_cancel_of_le hle₁]
        dsimp only [w₁]; rw [← hy_eq, add_assoc, ← wordCounts_append, List.take_append_drop, hu,
          add_tsub_cancel_of_le hle]
      · have hlen_t : (u.take (p - k)).length = p - k := List.length_take_of_le hs_le
        have hlen_app : (u.take (p - k)).length + (u.drop (p - k)).length = u.length := by
          rw [← List.length_append, List.take_append_drop]
        have hm_u : (p - k) + m < u.length := by omega
        have htake_m : u.take ((p - k) + m) = u.take (p - k) ++ (u.drop (p - k)).take m := by
          conv_lhs => rw [← List.take_append_drop (p - k) u]
          rw [List.take_append, List.take_of_length_le (by omega), hlen_t, Nat.add_sub_cancel_left]
        have hbad := hav ((p - k) + m) hm_u
        rwa [htake_m, wordCounts_append, ← add_assoc, hy_eq] at hbad
    invFun := fun ⟨w, hw, hav⟩ ↦ by
      refine ⟨List.replicate (p - k) j ++ w, ?_, fun m hm ↦ ?_⟩
      · rw [wordCounts_append, wordCounts_replicate, hw]
        apply add_left_cancel (a := w₀)
        rw [add_tsub_cancel_of_le hle, ← add_assoc, hw₀_add, add_tsub_cancel_of_le hle₁]
      · rw [List.length_append, List.length_replicate] at hm
        rcases lt_or_ge m (p - k) with hm_lt | hm_ge
        · have htake_m : (List.replicate (p - k) j ++ w).take m = List.replicate m j := by
            rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact hm_lt.le),
              List.take_replicate, min_eq_left hm_lt.le]
          rw [htake_m, wordCounts_replicate, show w₀ + m • unitVec j =
            p • v + (k + m) • unitVec j by simp only [w₀, hcol, add_assoc, ← add_smul]]
          let d : I → Fin p := fun i ↦ if i = j then ⟨k + m, by omega⟩ else ⟨0, hp.pos⟩
          have hd_eq : colVec d = (k + m) • unitVec j := by
            ext i; simp only [colVec_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply]
            by_cases hij : i = j
            · subst hij; simp [d]
            · simp [d, hij, Ne.symm hij]
          have hd_wt : monWeight (colVec d) ≤ p - 1 := by
            rw [hd_eq, monWeight_nsmul, monWeight_unitVec, mul_one]; omega
          rw [← hd_eq]
          exact fun hmem ↦ (mem_ContSet_iff_notMem_Hm' p _).mp
            ((lem_digit v d).1.mpr ⟨hd_wt, hvC⟩) hmem.1
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm_ge
          have htake_m : (List.replicate (p - k) j ++ w).take ((p - k) + m') =
              List.replicate (p - k) j ++ w.take m' := by
            rw [List.take_append, List.length_replicate, Nat.add_sub_cancel_left,
              List.take_of_length_le (by rw [List.length_replicate]; exact Nat.le_add_right _ _)]
          rw [htake_m, wordCounts_append, wordCounts_replicate, ← add_assoc, hw₀_add]
          exact hav m' (by omega)
    left_inv := fun ⟨u, hu, hav⟩ ↦ Subtype.ext <| by
      have ⟨_, htake, _⟩ := b_zero_head_decomp hk1 hk2 hcol hle ⟨u, hu, hav⟩
      change List.replicate (p - k) j ++ u.drop (p - k) = u
      rw [← htake, List.take_append_drop]
    right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| by
      change (List.replicate (p - k) j ++ w).drop (p - k) = w
      exact List.drop_left' List.length_replicate
  }⟩

private lemma b_zero_pure_val {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a : I → Fin p} {j : I} (ha : IsPureDigitCol a j) (v z : I →₀ ℕ) :
    primeKernel p (p • v + colVec a) (p • z + colVec (0 : I → Fin p)) = carryKernel p j v z := by
  classical
  rcases ha with ⟨k, hk1, hk2, hcol⟩
  have ha_ne : a ≠ 0 := isPureDigitCol_ne_zero ⟨k, hk1, hk2, hcol⟩
  rw [colVec_zero, add_zero, carryKernel_def]
  let w₀ := p • v + colVec a
  have hw₀_ne : w₀ ≠ p • z := fun h ↦ by
    have heq : p • v + colVec a = p • z + colVec (0 : I → Fin p) := by
      simpa only [colVec_zero (p := p) (I := I), add_zero] using h
    exact ha_ne (p_nsmul_add_colVec_eq_iff.mp heq).2
  by_cases hz : z ∈ Hm I p
  · have hpz : p • z ∈ Hm I p := (p_nsmul_mem_Hm_iff z).mpr hz
    by_cases hvC : v ∈ ContSet I p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvC h)]
      by_cases hle : w₀ ≤ p • z
      · have hle₁ : p • (v + unitVec j) ≤ p • z := pure_col_step_le hk1 hcol hle
        obtain ⟨e⟩ := b_zero_pure_equiv hk1 hk2 hcol hvC hle
        rw [primeKernel_def, primeKernel_def, pathCount_eq_card_pathTo hle hpz, Nat.card_congr e,
          ← pathCount_eq_card_pathTo hle₁ hpz, (lem_contraction (v + unitVec j) z).2]
      · have hp : p.Prime := Fact.out
        have hk_lt : k < p := by have := hp.pos; omega
        have hle₁ : ¬ v + unitVec j ≤ z := fun h ↦ hle (by
          intro i; have hi := h i; dsimp only [w₀]; rw [hcol]
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply] at hi ⊢
          by_cases hij : j = i
          · subst hij; simp only [↓reduceIte, mul_one] at hi ⊢; nlinarith
          · simp only [hij, ↓reduceIte, mul_zero, add_zero] at hi ⊢; nlinarith)
        rw [primeKernel_of_not_le p hle, primeKernel_of_not_le p hle₁]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvC)]
      exact primeKernel_of_mem_ne hw₀_ne ((lem_digit v a).2.mpr (Or.inr
        (mem_Hm_of_notMem_ContSet hvC)))
  · rw [primeKernel_of_not_mem (by rwa [p_nsmul_mem_Hm_iff])]
    split_ifs
    · exact (primeKernel_of_not_mem hz).symm
    · rfl

private lemma b_zero_mixed_val {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a : I → Fin p} (ha : a ≠ 0) (hmix : ∀ j : I, ¬ IsPureDigitCol a j) (v z : I →₀ ℕ) :
    primeKernel p (p • v + colVec a) (p • z + colVec (0 : I → Fin p)) = 0 := by
  classical
  rw [colVec_zero, add_zero]; let w₀ := p • v + colVec a
  have hw₀_ne : w₀ ≠ p • z := fun h ↦ by
    have heq : p • v + colVec a = p • z + colVec (0 : I → Fin p) := by
      simpa only [colVec_zero (p := p) (I := I), add_zero] using h
    exact ha (p_nsmul_add_colVec_eq_iff.mp heq).2
  by_cases hz : z ∈ Hm I p
  · have hpz : p • z ∈ Hm I p := (p_nsmul_mem_Hm_iff z).mpr hz
    by_cases hle : w₀ ≤ p • z
    · by_cases hw₀C : w₀ ∈ ContSet I p
      · have ha_wt : monWeight (colVec a) ≤ p - 1 := ((lem_digit v a).1.mp hw₀C).1
        have ha_pos : 0 < monWeight (colVec a) := monWeight_colVec_pos_iff.mpr ha
        have hv_lt_z : monWeight v < monWeight z := by
          have hwt := monWeight_le_of_le hle
          rw [monWeight_add, monWeight_nsmul, monWeight_nsmul] at hwt
          exact Nat.lt_of_mul_lt_mul_left (by omega : p * monWeight v < p * monWeight z)
        refine pathTo_empty_eq_zero hpz ⟨fun ⟨u, hu, hav⟩ ↦ ?_⟩
        have hu_len : u.length = p * monWeight z - (p * monWeight v + monWeight (colVec a)) := by
          have hwt := congrArg monWeight (add_tsub_cancel_of_le hle)
          dsimp only [w₀] at hwt
          rw [← hu, monWeight_add, monWeight_add, monWeight_nsmul, monWeight_nsmul,
            monWeight_wordCounts] at hwt
          omega
        set s := p - monWeight (colVec a)
        have hs_le : s ≤ u.length := by
          have hp := (Fact.out : p.Prime).pos
          have : p * (monWeight v + 1) ≤ p * monWeight z := Nat.mul_le_mul_left p hv_lt_z
          rw [Nat.mul_add, mul_one] at this; omega
        have havC := avoiding_mem_ContSet_of_notMem_diff hle hu hav
        have hy_wt : monWeight (w₀ + wordCounts (u.take s)) = p * monWeight v + p := by
          rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hs_le,
            monWeight_add, monWeight_nsmul]; omega
        have hy_dvd : ∀ i, p ∣ (w₀ + wordCounts (u.take s)) i := by
          rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
          · intro i
            rw [List.take_of_length_le hs_eq.symm.le, hu, add_tsub_cancel_of_le hle,
              Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_right p (z i)
          · exact (lem_crossing (havC s hs_lt)
              (hy_wt ▸ (by rw [← Nat.mul_add_one]; exact dvd_mul_right p (monWeight v + 1)))).1
        obtain ⟨j, k, hk1, hk2, hcol, _⟩ := lem_head ha havC hs_le hy_wt hy_dvd
        exact hmix j ⟨k, hk1, hk2, hcol⟩
      · exact primeKernel_of_mem_ne hw₀_ne (mem_Hm_of_notMem_ContSet hw₀C)
    · exact primeKernel_of_not_le p hle
  · exact primeKernel_of_not_mem (by rwa [p_nsmul_mem_Hm_iff])

private lemma low_b_val {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a b : I → Fin p} (hb_pos : 0 < monWeight (colVec b)) (hb_le : monWeight (colVec b) ≤ p - 1)
    (v z : I →₀ ℕ) :
    primeKernel p (p • v + colVec a) (p • z + colVec b) =
      if b = a ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1 then certH p v z else 0 := by
  classical
  let w₀ := p • v + colVec a; let ζ := p • z + colVec b
  have hb_ne : b ≠ 0 := monWeight_colVec_pos_iff.mp hb_pos
  have hcond_eq : (b = a ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1) ↔ b = a :=
    ⟨And.left, fun h ↦ ⟨h, h ▸ hb_ne, h ▸ hb_le⟩⟩
  by_cases hz : z ∈ Hm I p
  · have hζ : ζ ∈ Hm I p := (lem_digit z b).2.mpr (Or.inr hz)
    by_cases hw₀ζ : w₀ = ζ
    · obtain ⟨rfl, rfl⟩ := p_nsmul_add_colVec_eq_iff.mp hw₀ζ
      rw [primeKernel_self hζ, ite_eq_left_iff.mpr (fun h ↦ absurd (hcond_eq.mpr rfl) h),
        certH_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hz⟩ h)]
    · have hkill : primeKernel p w₀ ζ = 0 := by
        by_cases hle : w₀ ≤ ζ
        · by_cases hw₀H : w₀ ∈ Hm I p
          · exact primeKernel_of_mem_ne hw₀ζ hw₀H
          · have hw₀C : w₀ ∈ ContSet I p := (mem_ContSet_iff_notMem_Hm' p w₀).mpr hw₀H
            have hvC : v ∈ ContSet I p := ((lem_digit v a).1.mp hw₀C).2
            have ha_le : monWeight (colVec a) ≤ p - 1 := ((lem_digit v a).1.mp hw₀C).1
            have hv_ne : v ≠ z := fun heq ↦ (mem_ContSet_iff_notMem_Hm' p v).mp hvC (heq ▸ hz)
            have hv_wt := monWeight_lt_of_lt (lt_of_le_of_ne (p_nsmul_add_colVec_le_imp hle) hv_ne)
            refine pathTo_empty_eq_zero hζ ⟨fun u ↦ ?_⟩
            exact (mem_ContSet_iff_notMem_Hm' p z).mp
              (pathTo_crossing_pz hv_wt ha_le hb_pos hle u).2.2 hz
        · exact primeKernel_of_not_le p hle
      rw [hkill]; split_ifs with h
      · have hba : b = a := h.1
        have hv_ne : v ≠ z := fun hv_eq ↦ hw₀ζ (by subst hv_eq hba; rfl)
        rw [certH_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hv_ne)]
      · rfl
  · have hζ : ζ ∉ Hm I p := fun h ↦ by
      rcases (lem_digit z b).2.mp h with hge | hzm <;> [omega; exact hz hzm]
    rw [primeKernel_of_not_mem hζ]
    split_ifs <;> [rw [certH_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 hz)]; rfl]

private lemma high_b_val {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a b : I → Fin p} (hb_gt : p < monWeight (colVec b)) (v z : I →₀ ℕ) :
    primeKernel p (p • v + colVec a) (p • z + colVec b) =
      if b = a ∧ p ≤ monWeight (colVec a) then certUniv v z else 0 := by
  classical
  have hp : p.Prime := Fact.out
  let w₀ := p • v + colVec a; let ζ := p • z + colVec b
  have hζ : ζ ∈ Hm I p := (lem_digit z b).2.mpr (Or.inl hb_gt.le)
  by_cases hw₀ζ : w₀ = ζ
  · obtain ⟨rfl, rfl⟩ := p_nsmul_add_colVec_eq_iff.mp hw₀ζ
    rw [primeKernel_self hζ, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hb_gt.le⟩ h),
      certUniv_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · have hkill : primeKernel p w₀ ζ = 0 := by
      by_cases hle : w₀ ≤ ζ
      · by_cases hw₀H : w₀ ∈ Hm I p
        · exact primeKernel_of_mem_ne hw₀ζ hw₀H
        · have hw₀C : w₀ ∈ ContSet I p := (mem_ContSet_iff_notMem_Hm' p w₀).mpr hw₀H
          have ha_le : monWeight (colVec a) ≤ p - 1 := ((lem_digit v a).1.mp hw₀C).1
          have hv_wt : monWeight v ≤ monWeight z :=
            monWeight_le_of_le (p_nsmul_add_colVec_le_imp hle)
          refine pathTo_empty_eq_zero hζ ⟨fun ⟨u, hu, hav⟩ ↦ ?_⟩
          have hw₀_wt : monWeight w₀ = p * monWeight v + monWeight (colVec a) := by
            rw [monWeight_add, monWeight_nsmul]
          have hζ_wt : monWeight ζ = p * monWeight z + monWeight (colVec b) := by
            rw [monWeight_add, monWeight_nsmul]
          have hu_len : u.length = p * monWeight z + monWeight (colVec b) - monWeight w₀ := by
            have hwt := congrArg monWeight (add_tsub_cancel_of_le hle)
            rw [monWeight_add, ← hu, monWeight_wordCounts, hζ_wt] at hwt; omega
          set s := p * (monWeight z + 1) - monWeight w₀
          have hmul : p * monWeight v ≤ p * monWeight z := Nat.mul_le_mul_left p hv_wt
          have hs_lt : s < u.length := by
            dsimp only [s]; rw [Nat.mul_add, mul_one]; have := ha_le; omega
          have hyC := avoiding_mem_ContSet_of_notMem_diff hle hu hav s hs_lt
          have hy_le : w₀ + wordCounts (u.take s) ≤ ζ := by
            have h1 := add_le_add (le_refl w₀) (wordCounts_take_le u s)
            rwa [hu, add_tsub_cancel_of_le hle] at h1
          have hy_wt : monWeight (w₀ + wordCounts (u.take s)) = p * (monWeight z + 1) := by
            rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hs_lt.le]
            dsimp only [s]; rw [Nat.mul_add, mul_one]; have := ha_le; omega
          obtain ⟨w, hw_le, hy_eq⟩ := (lem_upper (p := p) (z := z) (b := b)).1 hy_le
            ((lem_crossing hyC (hy_wt ▸ dvd_mul_right p _)).1)
          have hwt_w : monWeight w = monWeight z + 1 := by
            have h1 : p * monWeight w = p * (monWeight z + 1) := by
              rw [← monWeight_nsmul, ← hy_eq, hy_wt]
            exact Nat.eq_of_mul_eq_mul_left hp.pos h1
          have := monWeight_le_of_le hw_le; omega
      · exact primeKernel_of_not_le p hle
    rw [hkill]; split_ifs with h
    · have hv_ne : v ≠ z := fun hv_eq ↦ hw₀ζ (by dsimp only [w₀, ζ]; rw [hv_eq, h.1])
      rw [certUniv_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hv_ne)]
    · rfl

private lemma full_b_diag_val {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a b : I → Fin p} (hb_eq : monWeight (colVec b) = p) (hab : a ≤ b) (z : I →₀ ℕ)
    (hzC : z ∈ ContSet I p) :
    primePathCount p (p • z + colVec a) (p • z + colVec b) =
      multinomialCoeff (colVec b - colVec a) := by
  classical
  let w₀ := p • z + colVec a; let ζ := p • z + colVec b
  have hζ : ζ ∈ Hm I p := (lem_digit z b).2.mpr (Or.inl hb_eq.ge)
  have hle : w₀ ≤ ζ := add_le_add_right ((colVec_le_iff a b).mpr hab) (p • z)
  have hsub : ζ - w₀ = colVec b - colVec a := by
    ext i; simp only [w₀, ζ, Finsupp.tsub_apply, Finsupp.add_apply]; omega
  rw [primePathCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd hζ h),
    dpAvoidingCount_eq_multinomialCoeff_of_avoiding hle ?_, hsub]
  intro u hwu hu_lt
  have hwt_u : p * monWeight z ≤ monWeight u ∧ monWeight u < p * monWeight z + p := by
    have h1 := monWeight_le_of_le hwu; have h2 := monWeight_lt_of_lt hu_lt
    rw [monWeight_add, monWeight_nsmul] at h1 h2; rw [hb_eq] at h2; omega
  have hr_lt : ∀ i : I, (u - p • z) i < p := fun i ↦ by
    have h1 := hwu i; have h2 := hu_lt.le i
    simp only [w₀, ζ, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply,
      colVec_apply] at h1 h2 ⊢
    have := (b i).isLt; omega
  let d : I → Fin p := fun i ↦ ⟨(u - p • z) i, hr_lt i⟩
  have hu_eq : u = p • z + colVec d := by
    ext i; have h1 := hwu i
    simp only [w₀, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply,
      Finsupp.tsub_apply, d] at h1 ⊢; omega
  have hd_le : monWeight (colVec d) ≤ p - 1 := by
    have hwt := congrArg monWeight hu_eq; rw [monWeight_add, monWeight_nsmul] at hwt; omega
  exact (mem_ContSet_iff_notMem_Hm' p u).mp (hu_eq ▸ (lem_digit z d).1.mpr ⟨hd_le, hzC⟩)

private lemma full_b_strict_equiv {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {v z : I →₀ ℕ} {a b : I → Fin p} (ha_le : monWeight (colVec a) ≤ p - 1)
    (hb_eq : monWeight (colVec b) = p) (hv_lt : v < z) (hzC : z ∈ ContSet I p)
    (hle_pz : p • v + colVec a ≤ p • z) :
    Nonempty (PathTo p (p • z + colVec b) (p • v + colVec a) ≃
      PathTo p (p • z) (p • v + colVec a) × {w : List I // wordCounts w = colVec b}) := by
  classical
  have hp : p.Prime := Fact.out
  let w₀ := p • v + colVec a; let ζ := p • z + colVec b
  have hle : w₀ ≤ ζ := le_trans hle_pz le_self_add
  have hv_wt : monWeight v < monWeight z := monWeight_lt_of_lt hv_lt
  set s := p * monWeight z - monWeight w₀
  have hb_pos : 0 < monWeight (colVec b) := hb_eq.symm ▸ hp.pos
  have hs_eq_pz : ∀ u₁ : PathTo p (p • z) w₀, u₁.1.length = s := fun u₁ ↦ by
    have h1 : monWeight w₀ + u₁.1.length = p * monWeight z := by
      have hwt := congrArg monWeight (add_tsub_cancel_of_le hle_pz)
      change monWeight (w₀ + (p • z - w₀)) = monWeight (p • z) at hwt
      rwa [monWeight_add, monWeight_nsmul, ← u₁.2.1, monWeight_wordCounts] at hwt
    dsimp only [s]; omega
  refine ⟨{
    toFun := fun ⟨u, hu, hav⟩ ↦ by
      have ⟨hs_lt, hypz, _⟩ := pathTo_crossing_pz hv_wt ha_le hb_pos hle ⟨u, hu, hav⟩
      have havC := avoiding_mem_ContSet_of_notMem_diff hle hu hav
      refine ⟨⟨u.take s, ?_, fun m hm ↦ ?_⟩, ⟨u.drop s, ?_⟩⟩
      · apply add_left_cancel (a := w₀); rw [add_tsub_cancel_of_le hle_pz, hypz]
      · rw [List.length_take_of_le hs_lt.le] at hm
        rw [List.take_take, min_eq_left hm.le]
        exact fun hmem ↦ (mem_ContSet_iff_notMem_Hm' p _).mp (havC m (hm.trans hs_lt)) hmem.1
      · apply add_left_cancel (a := p • z)
        dsimp only at hypz
        calc p • z + wordCounts (u.drop s)
            = (p • v + colVec a) + (wordCounts (u.take s) + wordCounts (u.drop s)) := by
              rw [← hypz, add_assoc]
          _ = (p • v + colVec a) + wordCounts u := by
              rw [← wordCounts_append, List.take_append_drop]
          _ = p • z + colVec b := by
              rw [hu, add_tsub_cancel_of_le hle]
    invFun := fun ⟨⟨u₁, hu₁, hav₁⟩, ⟨u₂, hu₂⟩⟩ ↦ by
      have hu₁_len : u₁.length = s := hs_eq_pz ⟨u₁, hu₁, hav₁⟩
      have hu₂_len : u₂.length = p := by rw [← monWeight_wordCounts, hu₂, hb_eq]
      refine ⟨u₁ ++ u₂, ?_, fun m hm ↦ ?_⟩
      · rw [wordCounts_append, hu₁, hu₂]
        apply add_left_cancel (a := w₀)
        rw [add_tsub_cancel_of_le hle, ← add_assoc, add_tsub_cancel_of_le hle_pz]
      · rw [List.length_append, hu₁_len, hu₂_len] at hm
        rcases lt_trichotomy m s with hm_lt | rfl | hm_gt
        · rw [List.take_append_of_le_length (hu₁_len ▸ hm_lt.le)]
          have hne_pz : w₀ + wordCounts (u₁.take m) ≠ p • z := fun h ↦ by
            have hwt := congrArg monWeight h
            rw [monWeight_add, monWeight_wordCounts,
              List.length_take_of_le (hu₁_len ▸ hm_lt.le), monWeight_nsmul] at hwt; omega
          exact fun hmem ↦ hav₁ m (hu₁_len ▸ hm_lt) ⟨hmem.1, hne_pz⟩
        · rw [← hu₁_len, List.take_left, hu₁, add_tsub_cancel_of_le hle_pz]
          exact fun hmem ↦ (mem_ContSet_iff_notMem_Hm' p (p • z)).mp
            ((p_nsmul_mem_ContSet_iff z).mpr hzC) hmem.1
        · obtain ⟨m', hm'_eq⟩ := Nat.exists_eq_add_of_le hm_gt.le
          have hm'_lt : m' < p := by omega
          have htake : (u₁ ++ u₂).take m = u₁ ++ u₂.take m' := by
            rw [hm'_eq, ← hu₁_len, List.take_append,
              List.take_of_length_le (Nat.le_add_right u₁.length m'), Nat.add_sub_cancel_left]
          rw [htake, wordCounts_append, ← add_assoc, hu₁, add_tsub_cancel_of_le hle_pz]
          have hle_b : wordCounts (u₂.take m') ≤ colVec b := by
            rw [← hu₂]; exact wordCounts_take_le u₂ m'
          let d : I → Fin p := fun i ↦
            ⟨(wordCounts (u₂.take m')) i, lt_of_le_of_lt (hle_b i) (colVec_apply_lt b i)⟩
          have hd_eq : colVec d = wordCounts (u₂.take m') := by ext i; rw [colVec_apply]
          have hd_wt : monWeight (colVec d) ≤ p - 1 := by
            rw [hd_eq, monWeight_wordCounts, List.length_take_of_le (by omega)]; omega
          rw [← hd_eq]
          exact fun hmem ↦ (mem_ContSet_iff_notMem_Hm' p _).mp
            ((lem_digit z d).1.mpr ⟨hd_wt, hzC⟩) hmem.1
    left_inv := fun ⟨u, _⟩ ↦ by dsimp only; exact Subtype.ext (List.take_append_drop s u)
    right_inv := fun ⟨⟨u₁, hu₁, hav₁⟩, ⟨u₂, _⟩⟩ ↦ by
      have hu₁_len : u₁.length = s := hs_eq_pz ⟨u₁, hu₁, hav₁⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [← hu₁_len]
  }⟩

private lemma full_b_strict_zero {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a b : I → Fin p} (ha_le : monWeight (colVec a) ≤ p - 1) (hb_eq : monWeight (colVec b) = p)
    {v z : I →₀ ℕ} (hv_lt : v < z) :
    primeKernel p (p • v + colVec a) (p • z + colVec b) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let w₀ := p • v + colVec a; let ζ := p • z + colVec b
  have hζ : ζ ∈ Hm I p := (lem_digit z b).2.mpr (Or.inl hb_eq.ge)
  have hw₀ζ : w₀ ≠ ζ := fun h ↦ hv_lt.ne (p_nsmul_add_colVec_eq_iff.mp h).1
  by_cases hle : w₀ ≤ ζ
  · by_cases hw₀H : w₀ ∈ Hm I p
    · exact primeKernel_of_mem_ne hw₀ζ hw₀H
    · have hv_wt : monWeight v < monWeight z := monWeight_lt_of_lt hv_lt
      have hb_pos : 0 < monWeight (colVec b) := hb_eq.symm ▸ hp.pos
      by_cases hle_pz : w₀ ≤ p • z
      · by_cases hzC : z ∈ ContSet I p
        · obtain ⟨e⟩ := full_b_strict_equiv ha_le hb_eq hv_lt hzC hle_pz
          rw [primeKernel_def, pathCount_eq_card_pathTo hle hζ, Nat.card_congr e, Nat.card_prod,
            card_wordCounts_eq_multinomialCoeff]
          have hdvd := ((lem_rotation (p := p) (I := I)).2 (colVec b) (colVec_apply_lt b) hb_eq).2.2
          exact (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_of_dvd_right hdvd _)
        · refine pathTo_empty_eq_zero hζ ⟨fun u ↦
            hzC (pathTo_crossing_pz hv_wt ha_le hb_pos hle u).2.2⟩
      · refine pathTo_empty_eq_zero hζ ⟨fun u ↦
          hle_pz ((pathTo_crossing_pz hv_wt ha_le hb_pos hle u).2.1 ▸ le_self_add)⟩
  · exact primeKernel_of_not_le p hle

private lemma full_b_val {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {a b : I → Fin p} (hb_eq : monWeight (colVec b) = p) (v z : I →₀ ℕ) :
    primeKernel p (p • v + colVec a) (p • z + colVec b) = propTableRHS a b v z := by
  classical
  have hp : p.Prime := Fact.out
  let w₀ := p • v + colVec a; let ζ := p • z + colVec b
  have hζ : ζ ∈ Hm I p := (lem_digit z b).2.mpr (Or.inl hb_eq.ge)
  have hb_ne : b ≠ 0 := monWeight_colVec_pos_iff.mp (hb_eq.symm ▸ hp.pos)
  by_cases ha_ge : p ≤ monWeight (colVec a)
  · by_cases hba : b = a
    · rw [propTableRHS_v hba ha_ge]
      by_cases hvz : v = z
      · subst hvz hba; rw [primeKernel_self hζ, certUniv_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hw₀ζ : w₀ ≠ ζ := fun h ↦ hvz (p_nsmul_add_colVec_eq_iff.mp h).1
        rw [primeKernel_of_mem_ne hw₀ζ ((lem_digit v a).2.mpr (Or.inl ha_ge)), certUniv_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvz)]
    · rw [propTableRHS_vi (fun h ↦ hb_ne h.2) (fun _ h ↦ hb_ne h.2) (fun h ↦ hba h.1)
        (fun h ↦ by have := hp.pos; have := h.2.2.2.1; omega) (fun h ↦ hba h.1)]
      exact primeKernel_of_mem_ne (fun h ↦ hba (p_nsmul_add_colVec_eq_iff.mp h).2.symm)
        ((lem_digit v a).2.mpr (Or.inl ha_ge))
  · have ha_le : monWeight (colVec a) ≤ p - 1 := by omega
    have hne_ab : a ≠ b := fun h ↦ by rw [h, hb_eq] at ha_le; omega
    by_cases hcond : a ≤ b ∧ a ≠ 0
    · rw [propTableRHS_iv hcond.1 hne_ab hcond.2 ha_le hb_eq]
      by_cases hvz : v = z
      · subst hvz
        by_cases hvC : v ∈ ContSet I p
        · rw [primeKernel_def, full_b_diag_val hb_eq hcond.1 v hvC]; simp [certC_def, hvC]
        · have hvH : v ∈ Hm I p := mem_Hm_of_notMem_ContSet hvC
          have hw₀ζ : w₀ ≠ ζ := fun h ↦ hne_ab (p_nsmul_add_colVec_eq_iff.mp h).2
          rw [primeKernel_of_mem_ne hw₀ζ ((lem_digit v a).2.mpr (Or.inr hvH))]
          simp [certC_def, hvC]
      · simp only [Pi.smul_apply, smul_eq_mul, certC_def, hvz, false_and, ↓reduceIte, mul_zero]
        by_cases hvz_le : v ≤ z
        · exact full_b_strict_zero ha_le hb_eq (lt_of_le_of_ne hvz_le hvz)
        · exact primeKernel_of_not_le p (fun h ↦ hvz_le (p_nsmul_add_colVec_le_imp h))
    · rw [propTableRHS_vi (fun h ↦ hb_ne h.2) (fun _ h ↦ hb_ne h.2) (fun h ↦ hne_ab h.1.symm)
        (fun h ↦ hcond ⟨h.1, h.2.2.1⟩) (fun h ↦ hne_ab h.1.symm)]
      by_cases hvz_le : v ≤ z
      · rcases eq_or_lt_of_le hvz_le with rfl | hv_lt
        · by_cases hab : a ≤ b
          · have ha0 : a = 0 := by by_contra hne; exact hcond ⟨hab, hne⟩
            subst ha0
            by_cases hvC : v ∈ ContSet I p
            · rw [primeKernel_def, full_b_diag_val hb_eq hab v hvC, colVec_zero, tsub_zero]
              have hdvd :=
                ((lem_rotation (p := p) (I := I)).2 (colVec b) (colVec_apply_lt b) hb_eq).2.2
              exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
            · have hvH : v ∈ Hm I p := mem_Hm_of_notMem_ContSet hvC
              exact primeKernel_of_mem_ne (fun h ↦ hne_ab (p_nsmul_add_colVec_eq_iff.mp h).2)
                ((lem_digit v 0).2.mpr (Or.inr hvH))
          · exact primeKernel_of_not_le p fun h ↦ hab ((colVec_le_iff a b).mp fun i ↦ by
              have := h i; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
              omega)
        · exact full_b_strict_zero ha_le hb_eq hv_lt
      · exact primeKernel_of_not_le p fun h ↦ hvz_le (p_nsmul_add_colVec_le_imp h)

/-- Case `(i)` of `prop:table`: `a = 0 → b = 0 → 𝒮_{a,b} κ = κ`. -/
theorem prop_table_i {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (ha : a = 0) (hb : b = 0) : primeSectionOp a b (primeKernel p) = primeKernel p := by
  funext v z
  rw [primeSectionOp_def, ha, hb, colVec_zero, add_zero, add_zero,
    primeKernel_def, primeKernel_def, (lem_contraction v z).2]

/-- Case `(ii)` of `prop:table`: `IsPureDigitCol a j → b = 0 → 𝒮_{a,b} κ = D^j`. -/
theorem prop_table_ii {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    {j : I} (ha : IsPureDigitCol a j) (hb : b = 0) :
    primeSectionOp a b (primeKernel p) = carryKernel p j := by
  funext v z; rw [primeSectionOp_def, hb]; exact b_zero_pure_val ha v z

/-- Case `(iii)` of `prop:table`: `b = a → a ≠ 0 → |a| ≤ p - 1 → 𝒮_{a,b} κ = Δ_H`. -/
theorem prop_table_iii {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (hba : b = a) (ha : a ≠ 0) (hwt : monWeight (colVec a) ≤ p - 1) :
    primeSectionOp a b (primeKernel p) = certH p := by
  funext v z; rw [primeSectionOp_def]
  have hb_pos : 0 < monWeight (colVec b) := hba ▸ monWeight_colVec_pos_iff.mpr ha
  rw [low_b_val hb_pos (hba ▸ hwt) v z, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hba, ha, hwt⟩ h)]

/-- Case `(iv)` of `prop:table`: `a ≤ b → a ≠ b → a ≠ 0 → |a| ≤ p - 1 → |b| = p →
𝒮_{a,b} κ = c(b - a) • Δ_𝒞`. -/
theorem prop_table_iv {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (hab : a ≤ b) (hne : a ≠ b) (ha : a ≠ 0) (hwa : monWeight (colVec a) ≤ p - 1)
    (hwb : monWeight (colVec b) = p) :
    primeSectionOp a b (primeKernel p) =
      (multinomialCoeff (colVec b - colVec a) : ZMod p) • certC p := by
  funext v z; rw [primeSectionOp_def, full_b_val hwb v z, propTableRHS_iv hab hne ha hwa hwb]

/-- Case `(v)` of `prop:table`: `b = a → p ≤ |a| → 𝒮_{a,b} κ = Δ`. -/
theorem prop_table_v {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (hba : b = a) (hwt : p ≤ monWeight (colVec a)) :
    primeSectionOp a b (primeKernel p) = certUniv := by
  funext v z; rw [primeSectionOp_def]
  rcases eq_or_lt_of_le (hba ▸ hwt : p ≤ monWeight (colVec b)) with hb_eq | hb_gt
  · rw [full_b_val hb_eq.symm v z, propTableRHS_v hba hwt]
  · rw [high_b_val hb_gt v z, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hba, hwt⟩ h)]

/-- Case `(vi)` of `prop:table`: in all remaining `(a, b)`, `𝒮_{a,b} κ = 0`. -/
theorem prop_table_vi {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {a b : I → Fin p}
    (h1 : ¬(a = 0 ∧ b = 0)) (h2 : ∀ j : I, ¬(IsPureDigitCol a j ∧ b = 0))
    (h3 : ¬(b = a ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1))
    (h4 : ¬(a ≤ b ∧ a ≠ b ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1 ∧ monWeight (colVec b) = p))
    (h5 : ¬(b = a ∧ p ≤ monWeight (colVec a))) :
    primeSectionOp a b (primeKernel p) = 0 := by
  funext v z; rw [primeSectionOp_def]
  by_cases hb0 : b = 0
  · subst hb0; exact b_zero_mixed_val (fun ha ↦ h1 ⟨ha, rfl⟩) (fun j hj ↦ h2 j ⟨hj, rfl⟩) v z
  · have hb_pos : 0 < monWeight (colVec b) := monWeight_colVec_pos_iff.mpr hb0
    rcases lt_trichotomy (monWeight (colVec b)) p with hb_lt | hb_eq | hb_gt
    · rw [low_b_val hb_pos (by omega) v z, ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]; rfl
    · rw [full_b_val hb_eq v z, propTableRHS_vi h1 h2 h3 h4 h5]
    · rw [high_b_val hb_gt v z, ite_eq_right_iff.mpr (fun h ↦ absurd h h5)]; rfl

/-- Closed-form section table of the first-passage kernel (`prop:table`, L1065–1118), together
with non-vanishing of the scalar `c(b - a) mod p` in case `(iv)`. -/
theorem prop_table {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] (a b : I → Fin p) :
    primeSectionOp a b (primeKernel p) = propTableRHS a b ∧
      (a ≤ b → a ≠ b → a ≠ 0 → monWeight (colVec a) ≤ p - 1 → monWeight (colVec b) = p →
        (multinomialCoeff (colVec b - colVec a) : ZMod p) ≠ 0) := by
  classical
  refine ⟨?_, fun hab _ ha hwa hwb ↦ ?_⟩
  · by_cases h1 : a = 0 ∧ b = 0
    · rw [prop_table_i h1.1 h1.2, propTableRHS_i h1.1 h1.2]
    · by_cases h2 : ∃ j : I, IsPureDigitCol a j ∧ b = 0
      · rcases h2 with ⟨j, hj, hb⟩; rw [prop_table_ii hj hb, propTableRHS_ii hj hb]
      · let h2' : ∀ j : I, ¬(IsPureDigitCol a j ∧ b = 0) := fun j hj ↦ h2 ⟨j, hj⟩
        by_cases h3 : b = a ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1
        · rw [prop_table_iii h3.1 h3.2.1 h3.2.2, propTableRHS_iii h3.1 h3.2.1 h3.2.2]
        · by_cases h4 : a ≤ b ∧ a ≠ b ∧ a ≠ 0 ∧ monWeight (colVec a) ≤ p - 1 ∧
              monWeight (colVec b) = p
          · rw [prop_table_iv h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2,
              propTableRHS_iv h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2]
          · by_cases h5 : b = a ∧ p ≤ monWeight (colVec a)
            · rw [prop_table_v h5.1 h5.2, propTableRHS_v h5.1 h5.2]
            · rw [prop_table_vi h1 h2' h3 h4 h5, propTableRHS_vi h1 h2' h3 h4 h5]
  · have hle : colVec a ≤ colVec b := (colVec_le_iff a b).mpr hab
    have hwt : monWeight (colVec b - colVec a) + monWeight (colVec a) = p := by
      have h1 := congrArg monWeight (tsub_add_cancel_of_le hle); rwa [monWeight_add, hwb] at h1
    have ha_pos : 0 < monWeight (colVec a) := monWeight_colVec_pos_iff.mpr ha
    have hndvd := (lem_rotation (p := p) (I := I)).1 (colVec b - colVec a) (by omega)
    exact (ZMod.natCast_eq_zero_iff _ p).not.mpr hndvd

end PropTable

/-! ### Closure lemma (`lem:closure`, L1124–1154) -/

section ClosureLemma

private lemma lem_closure_certUniv {p : ℕ} {I : Type*} [Fintype I]
    (a b : I → Fin p) : primeSectionOp a b (certUniv (p := p)) = if a = b then certUniv else 0 := by
  classical
  funext v z; rw [primeSectionOp_def]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), certUniv_def, certUniv_def]
    simp only [p_nsmul_add_colVec_eq_iff, and_true]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), certUniv_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (p_nsmul_add_colVec_eq_iff.mp h).2 hab

private lemma lem_closure_certC {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (a b : I → Fin p) (c : ZMod p) :
    primeSectionOp a b (c • certC p) =
      if a = b ∧ monWeight (colVec a) ≤ p - 1 then c • certC p else 0 := by
  classical
  funext v z; rw [primeSectionOp_smul, Pi.smul_apply, Pi.smul_apply, primeSectionOp_def]
  by_cases hcond : a = b ∧ monWeight (colVec a) ≤ p - 1
  · rcases hcond with ⟨rfl, ha_le⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, ha_le⟩ h), Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    congr 1; rw [certC_def, certC_def]
    simp only [p_nsmul_add_colVec_eq_iff, (lem_digit v a).1, ha_le, and_true, true_and]
  · have hzero : ¬ (p • v + colVec a = p • z + colVec b ∧ p • v + colVec a ∈ ContSet I p) :=
      fun h ↦ hcond ⟨(p_nsmul_add_colVec_eq_iff.mp h.1).2, ((lem_digit v a).1.mp h.2).1⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Pi.zero_apply, Pi.zero_apply, certC_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hzero), smul_zero]

private lemma lem_closure_certH {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (a b : I → Fin p) :
    primeSectionOp a b (certH p) =
      if a = b then (if monWeight (colVec a) ≤ p - 1 then certH p else certUniv) else 0 := by
  classical
  have hp := (Fact.out : p.Prime).pos
  funext v z; rw [primeSectionOp_def]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    by_cases ha_le : monWeight (colVec a) ≤ p - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_le h), certH_def, certH_def]
      simp only [p_nsmul_add_colVec_eq_iff, (lem_digit z a).2, and_true,
        show ¬ p ≤ monWeight (colVec a) by omega, false_or]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_le), certH_def, certUniv_def]
      simp only [p_nsmul_add_colVec_eq_iff, (lem_digit z a).2, and_true,
        show p ≤ monWeight (colVec a) by omega, true_or]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), certH_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (p_nsmul_add_colVec_eq_iff.mp h.1).2 hab

private lemma lem_closure_carry {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (a b : I → Fin p) (j : I) :
    primeSectionOp a b (carryKernel p j) = (by
      classical
      exact (
        if (b = 0 ∧ (a = 0 ∨ IsPureDigitCol a j)) then carryKernel p j
        else if (monWeight (colVec b) = p ∧ monWeight (colVec a) ≤ p - 1 ∧
            colVec a + unitVec j ≤ colVec b) then
          (multinomialCoeff (colVec b - colVec a - unitVec j) : ZMod p) • certC p
        else 0)) := by
  classical
  have hp : p.Prime := Fact.out
  funext v z; rw [primeSectionOp_def, carryKernel_def, (lem_digit v a).1]
  by_cases ha_le : monWeight (colVec a) ≤ p - 1
  · by_cases hvC : v ∈ ContSet I p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ha_le, hvC⟩)]
      by_cases haj : (a j : ℕ) = p - 1
      · have ha_col : colVec a = (p - 1) • unitVec j := by
          have hle_j : (p - 1) • unitVec j ≤ colVec a := fun i ↦ by
            simp only [Finsupp.smul_apply, smul_eq_mul, unitVec_apply, colVec_apply]
            split_ifs with hij <;> [subst hij; simp only [mul_zero]] <;> omega
          have hwt_a : monWeight (colVec a) = p - 1 := by
            have := monWeight_le_of_le hle_j
            rw [monWeight_nsmul, monWeight_unitVec, mul_one] at this; omega
          exact (eq_of_le_of_monWeight_eq hle_j (by
            rw [monWeight_nsmul, monWeight_unitVec, mul_one, hwt_a])).symm
        have hpure : IsPureDigitCol a j := ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, le_rfl, ha_col⟩
        have hnot_le : ¬ colVec a + unitVec j ≤ colVec b := fun h ↦ by
          have hj := h j; rw [ha_col] at hj
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply, ↓reduceIte,
            mul_one, colVec_apply] at hj; have := (b j).isLt; omega
        have hstep : p • v + colVec a + unitVec j =
            p • (v + unitVec j) + colVec (0 : I → Fin p) := by
          rw [ha_col, add_assoc, ← succ_nsmul, Nat.sub_add_cancel hp.pos, smul_add, colVec_zero,
            add_zero]
        rw [hstep]
        by_cases hb0 : b = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hb0, Or.inr hpure⟩ h)]
          have hprop := congrFun (congrFun (prop_table_i (p := p) (I := I) rfl hb0)
            (v + unitVec j)) z
          rw [primeSectionOp_def] at hprop
          rw [hprop, carryKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd hvC h)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hb0 h.1),
            ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hnot_le h.2.2)]
          have hprop := congrFun (congrFun (prop_table_vi (p := p) (I := I) (a := 0) (b := b)
            (fun h ↦ hb0 h.2) (fun _ h ↦ hb0 h.2) (fun h ↦ h.2.1 rfl)
            (fun h ↦ h.2.2.1 rfl) (fun h ↦ by
              have := h.2; rw [colVec_zero, monWeight_zero] at this
              exact absurd this hp.pos.not_ge)) (v + unitVec j)) z
          rw [primeSectionOp_def] at hprop; exact hprop
      · have haj_lt : (a j : ℕ) + 1 < p := by have := (a j).isLt; omega
        let a' : I → Fin p := fun i ↦ if i = j then ⟨(a j : ℕ) + 1, haj_lt⟩ else a i
        have ha'_col : colVec a' = colVec a + unitVec j := by
          ext i; simp only [colVec_apply, Finsupp.add_apply, unitVec_apply]
          by_cases hij : i = j
          · subst hij; simp [a']
          · simp [a', hij, Ne.symm hij]
        have ha'_ne : a' ≠ 0 := fun h ↦ by
          have h1 := congrArg (fun f : I → Fin p ↦ (f j : ℕ)) h
          simp only [a', ↓reduceIte, Pi.zero_apply, Fin.val_zero] at h1; omega
        rw [show p • v + colVec a + unitVec j = p • v + colVec a' by rw [add_assoc, ha'_col]]
        have hpure_iff : IsPureDigitCol a' j ↔ a = 0 ∨ IsPureDigitCol a j := by
          constructor
          · rintro ⟨k', hk1', hk2', hcol'⟩; rw [ha'_col] at hcol'
            rcases eq_or_lt_of_le hk1' with rfl | hk2_lt
            · left; apply colVec_injective; rw [colVec_zero]
              apply add_right_cancel (b := unitVec j)
              rw [one_smul] at hcol'; rw [zero_add, hcol']
            · right; refine ⟨k' - 1, by omega, by omega, ?_⟩
              apply add_right_cancel (b := unitVec j)
              rw [← succ_nsmul, Nat.sub_add_cancel hk1', ← hcol']
          · rintro (rfl | ⟨k, hk1, hk2, hcol⟩)
            · exact ⟨1, le_rfl, Nat.sub_pos_of_lt hp.one_lt, by
                rw [ha'_col, colVec_zero, zero_add, one_smul]⟩
            · have hk_lt : k < p - 1 := by
                by_contra hge
                have hj_a := congrArg (fun f : I →₀ ℕ ↦ f j) hcol
                simp only [colVec_apply, Finsupp.smul_apply, smul_eq_mul, unitVec_apply,
                  ↓reduceIte, mul_one, show k = p - 1 by omega] at hj_a
                exact haj hj_a
              exact ⟨k + 1, by omega, by omega, by rw [ha'_col, hcol, succ_nsmul]⟩
        by_cases hcase1 : b = 0 ∧ (a = 0 ∨ IsPureDigitCol a j)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcase1 h)]
          have hprop := congrFun (congrFun (prop_table_ii (p := p) (I := I)
            (hpure_iff.mpr hcase1.2) hcase1.1) v) z
          rw [primeSectionOp_def] at hprop
          rw [hprop, carryKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd hvC h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcase1)]
          have hnpure' : ∀ j' : I, ¬ (IsPureDigitCol a' j' ∧ b = 0) := by
            rintro j' ⟨hp', hb0⟩
            have hj' : j' = j := by
              rcases hp' with ⟨k', _, _, hcol'⟩
              have hj_val := congrArg (fun f : I →₀ ℕ ↦ f j) hcol'; rw [ha'_col] at hj_val
              simp only [Finsupp.add_apply, colVec_apply, Finsupp.smul_apply, smul_eq_mul,
                unitVec_apply, ↓reduceIte] at hj_val
              by_contra hne; simp [hne] at hj_val
            subst hj'; exact hcase1 ⟨hb0, hpure_iff.mp hp'⟩
          by_cases hcase2 : monWeight (colVec b) = p ∧ monWeight (colVec a) ≤ p - 1 ∧
              colVec a + unitVec j ≤ colVec b
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcase2 h)]
            have ha'b : a' ≤ b := (colVec_le_iff a' b).mp (ha'_col ▸ hcase2.2.2)
            have hsub : colVec b - colVec a' = colVec b - colVec a - unitVec j := by
              ext i; simp only [Finsupp.tsub_apply, ha'_col, Finsupp.add_apply]; omega
            rcases eq_or_ne a' b with rfl | hne_a'b
            · have hprop := congrFun (congrFun (prop_table_v (p := p) (I := I) rfl
                hcase2.1.symm.le) v) z
              rw [primeSectionOp_def] at hprop
              rw [hprop, ← hsub, tsub_self, multinomialCoeff_zero, Nat.cast_one, one_smul,
                certUniv_def, certC_def]
              simp [hvC]
            · have ha'_le_p1 : monWeight (colVec a') ≤ p - 1 := by
                have hlt := monWeight_lt_of_lt (lt_of_le_of_ne ((colVec_le_iff a' b).mpr ha'b)
                  (fun h ↦ hne_a'b (colVec_injective h)))
                rw [hcase2.1] at hlt; omega
              have hprop := congrFun (congrFun (prop_table_iv (p := p) (I := I) ha'b hne_a'b ha'_ne
                ha'_le_p1 hcase2.1) v) z
              rw [primeSectionOp_def] at hprop; rw [hprop, hsub]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcase2)]
            by_cases hcase3 : b = a' ∧ monWeight (colVec a') ≤ p - 1
            · have hprop := congrFun (congrFun (prop_table_iii (p := p) (I := I) hcase3.1 ha'_ne
                hcase3.2) v) z
              rw [primeSectionOp_def] at hprop; rw [hprop, certH_def]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ h.2)
                ((mem_ContSet_iff_notMem_Hm' p v).mp hvC)
            · have hprop := congrFun (congrFun (prop_table_vi (p := p) (I := I) (a := a') (b := b)
                (fun h ↦ ha'_ne h.1) hnpure' (fun h ↦ hcase3 ⟨h.1, h.2.2⟩)
                (fun h ↦ hcase2 ⟨h.2.2.2.2, ha_le, ha'_col ▸ (colVec_le_iff a' b).mpr h.1⟩)
                (fun h ↦ hcase2 ⟨(by
                  rw [h.1]
                  exact le_antisymm
                    (by rw [ha'_col, monWeight_add, monWeight_unitVec]; omega) h.2),
                  ha_le, h.1 ▸ ha'_col ▸ le_rfl⟩)) v) z
              rw [primeSectionOp_def] at hprop; exact hprop
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hvC h.2)]
      split_ifs
      · rw [carryKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hvC)]
      · simp [certC_def, hvC]
      · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ha_le h.1)]
    have hnot1 : ¬ (b = 0 ∧ (a = 0 ∨ IsPureDigitCol a j)) := by
      rintro ⟨_, rfl | hpure⟩
      · rw [colVec_zero, monWeight_zero] at ha_le; exact absurd (Nat.zero_le _) ha_le
      · exact ha_le (isPureDigitCol_monWeight_le hpure)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1),
      ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ha_le h.2.1)]
    rfl

/-- Closure lemma (`lem:closure`, L1124–1154): every section `𝒮_{a,b}` of `Δ`, `c • Δ_𝒞`,
`Δ_H`, `D^j`, and `0` stays in the transfer system, and the scalar in the carry-to-`Δ_𝒞` rule is
nonzero modulo `p`. -/
theorem lem_closure {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] (a b : I → Fin p)
    (j : I) (c : ZMod p) :
    (primeSectionOp a b (certUniv (p := p)) = if a = b then certUniv else 0) ∧
    (primeSectionOp a b (c • certC p) =
      if a = b ∧ monWeight (colVec a) ≤ p - 1 then c • certC p else 0) ∧
    (primeSectionOp a b (certH p) =
      if a = b then (if monWeight (colVec a) ≤ p - 1 then certH p else certUniv) else 0) ∧
    (primeSectionOp a b (carryKernel p j) = (by
      classical
      exact (
        if (b = 0 ∧ (a = 0 ∨ IsPureDigitCol a j)) then carryKernel p j
        else if (monWeight (colVec b) = p ∧ monWeight (colVec a) ≤ p - 1 ∧
            colVec a + unitVec j ≤ colVec b) then
          (multinomialCoeff (colVec b - colVec a - unitVec j) : ZMod p) • certC p
        else 0))) ∧
    (monWeight (colVec b) = p → monWeight (colVec a) ≤ p - 1 →
      colVec a + unitVec j ≤ colVec b →
      (multinomialCoeff (colVec b - colVec a - unitVec j) : ZMod p) ≠ 0) ∧
    (primeSectionOp a b (0 : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) = 0) := by
  refine ⟨lem_closure_certUniv a b, lem_closure_certC a b c, lem_closure_certH a b,
    lem_closure_carry a b j, ?_, primeSectionOp_zero a b⟩
  intro hb_eq ha_le hle
  have hsub : colVec b - colVec a - unitVec j = colVec b - (colVec a + unitVec j) := by
    ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
  have hwt : monWeight (colVec b - (colVec a + unitVec j)) +
      monWeight (colVec a + unitVec j) = p := by
    have h1 := congrArg monWeight (tsub_add_cancel_of_le hle); rwa [monWeight_add, hb_eq] at h1
  rw [monWeight_add, monWeight_unitVec] at hwt
  have hndvd := (lem_rotation (p := p) (I := I)).1 (colVec b - colVec a - unitVec j)
    (by rw [hsub]; omega)
  exact (ZMod.natCast_eq_zero_iff _ p).not.mpr hndvd

end ClosureLemma

/-! ### Finite state space and transfer automaton (`sec:transfer`, L945–971) -/

section TransferAutomaton

/-- Finite state space `𝒬` of the `(p + |I| + 3)`-state transfer automaton (`thm:transfer`). -/
inductive PrimeTransferState (p : ℕ) (I : Type*)
  | kappa
  | zero
  | carry (i : I)
  | deltaH
  | delta
  | deltaC (c : (ZMod p)ˣ)
  deriving DecidableEq

/-- Canonical sum equivalence for `PrimeTransferState p I`. -/
def primeTransferStateEquiv (p : ℕ) (I : Type*) :
    PrimeTransferState p I ≃ Unit ⊕ Unit ⊕ I ⊕ Unit ⊕ Unit ⊕ (ZMod p)ˣ where
  toFun
    | .kappa => Sum.inl ()
    | .zero => Sum.inr (Sum.inl ())
    | .carry i => Sum.inr (Sum.inr (Sum.inl i))
    | .deltaH => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .delta => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .deltaC c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))
  invFun
    | Sum.inl () => .kappa
    | Sum.inr (Sum.inl ()) => .zero
    | Sum.inr (Sum.inr (Sum.inl i)) => .carry i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .deltaH
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .delta
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) => .deltaC c
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟨⟩ | i | ⟨⟨⟩ | ⟨⟨⟩ | c⟩⟩⟩ <;> rfl

/-- `Fintype` instance on `PrimeTransferState p I`. -/
instance instFintypePrimeTransferState {p : ℕ} [NeZero p] {I : Type*} [Fintype I] :
    Fintype (PrimeTransferState p I) :=
  Fintype.ofEquiv _ (primeTransferStateEquiv p I).symm

private lemma zmod_unit_val_pos {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    0 < (u : ZMod p).val := by
  have hp : p.Prime := Fact.out
  refine ZMod.val_pos.mpr fun hz ↦ ?_
  have h1 : ((u * u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
  rw [Units.val_mul, hz, zero_mul] at h1
  have : Fact (1 < p) := ⟨hp.one_lt⟩; exact zero_ne_one h1

private def zmodUnitsEquivFin (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ ≃ Fin (p - 1) where
  toFun u := ⟨(u : ZMod p).val - 1, by
    have hpos := zmod_unit_val_pos u; have hlt := ZMod.val_lt (u : ZMod p); omega⟩
  invFun k := ZMod.unitOfCoprime (k.1 + 1) (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by
      have := (Fact.out : p.Prime).pos; have := k.isLt; omega))).symm)
  left_inv u := Units.ext <| by
    simp only [ZMod.coe_unitOfCoprime, Nat.sub_add_cancel (zmod_unit_val_pos u),
      ZMod.natCast_zmod_val]
  right_inv k := Fin.ext <| by
    have hp : p.Prime := Fact.out
    simp only [ZMod.coe_unitOfCoprime]
    rw [ZMod.val_natCast_of_lt (by have := hp.pos; have := k.isLt; omega), Nat.add_sub_cancel]

/-- Exact state count `|PrimeTransferState p I| = p + |I| + 3` (`thm:transfer`). -/
theorem card_primeTransferState {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] :
    Fintype.card (PrimeTransferState p I) = p + Fintype.card I + 3 := by
  have hp : p.Prime := Fact.out
  have hu : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_congr (zmodUnitsEquivFin p), Fintype.card_fin]
  rw [Fintype.card_congr (primeTransferStateEquiv p I)]
  simp only [Fintype.card_sum, Fintype.card_unit, hu]
  have := hp.pos; omega

/-- Kernel semantics `evalPrimeState q : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p` of each automaton state. -/
noncomputable def evalPrimeState {p : ℕ} {I : Type*} (q : PrimeTransferState p I) :
    (I →₀ ℕ) → (I →₀ ℕ) → ZMod p :=
  match q with
  | .kappa => primeKernel p | .zero => 0 | .carry i => carryKernel p i
  | .deltaH => certH p | .delta => certUniv | .deltaC c => c.1 • certC p

/-- Evaluation at `.kappa`. -/
@[simp] lemma evalPrimeState_kappa {p : ℕ} {I : Type*} :
    evalPrimeState (.kappa : PrimeTransferState p I) = primeKernel p := by rfl
/-- Evaluation at `.zero`. -/
@[simp] lemma evalPrimeState_zero {p : ℕ} {I : Type*} :
    evalPrimeState (.zero : PrimeTransferState p I) = 0 := by rfl
/-- Evaluation at `.carry i`. -/
@[simp] lemma evalPrimeState_carry {p : ℕ} {I : Type*} (i : I) :
    evalPrimeState (.carry i : PrimeTransferState p I) = carryKernel p i := by rfl
/-- Evaluation at `.deltaH`. -/
@[simp] lemma evalPrimeState_deltaH {p : ℕ} {I : Type*} :
    evalPrimeState (.deltaH : PrimeTransferState p I) = certH p := by rfl
/-- Evaluation at `.delta`. -/
@[simp] lemma evalPrimeState_delta {p : ℕ} {I : Type*} :
    evalPrimeState (.delta : PrimeTransferState p I) = certUniv := by rfl
/-- Evaluation at `.deltaC c`. -/
@[simp] lemma evalPrimeState_deltaC {p : ℕ} {I : Type*} (c : (ZMod p)ˣ) :
    evalPrimeState (.deltaC c : PrimeTransferState p I) = c.1 • certC p := by rfl

/-- Output map `τ(q) = K_q(0, 0) ∈ ZMod p` of the transfer automaton. -/
def primeAutomatonOutput {p : ℕ} {I : Type*} (q : PrimeTransferState p I) : ZMod p :=
  match q with | .deltaC c => c.1 | .delta => 1 | _ => 0

/-- Evaluation of any automaton state at `(0, 0)` equals `primeAutomatonOutput q`. -/
lemma evalPrimeState_zero_zero {p : ℕ} [Fact p.Prime] {I : Type*} (q : PrimeTransferState p I) :
    evalPrimeState q 0 0 = primeAutomatonOutput q := by
  classical
  have h0H : (0 : I →₀ ℕ) ∉ Hm I p := by
    rw [mem_Hm, multinomialCoeff_zero]; exact (Fact.out : p.Prime).not_dvd_one
  have h0C : (0 : I →₀ ℕ) ∈ ContSet I p := (mem_ContSet_iff_notMem_Hm' p 0).mpr h0H
  cases q with
  | kappa => simp [primeKernel_zero_left, primeAutomatonOutput]
  | zero => simp [primeAutomatonOutput]
  | carry i =>
    simp only [evalPrimeState_carry, carryKernel_def, h0C, ↓reduceIte, primeAutomatonOutput]
    exact primeKernel_of_not_le p fun h ↦ by
      have hi := h i
      simp only [Finsupp.add_apply, unitVec_apply, ↓reduceIte, Finsupp.coe_zero,
        Pi.zero_apply] at hi; omega
  | deltaH => simp [certH_def, h0H, primeAutomatonOutput]
  | delta => simp [certUniv_def, primeAutomatonOutput]
  | deltaC c => simp [certC_def, h0C, primeAutomatonOutput]

private def natMultinomialFin {I : Type*} [Fintype I] (e : I → ℕ) : ℕ :=
  Nat.multinomial Finset.univ e

private lemma natMultinomialFin_sub_eq {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p) :
    natMultinomialFin (fun i ↦ (b i : ℕ) - (a i : ℕ)) = multinomialCoeff (colVec b - colVec a) := by
  rw [multinomialCoeff_eq_nat_multinomial]; dsimp only [natMultinomialFin]
  congr 1; ext i; simp [colVec_apply]

private lemma natMultinomialFin_sub_unit_eq {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → Fin p) (j : I) :
    natMultinomialFin (fun i ↦ (b i : ℕ) - (a i : ℕ) - (if i = j then 1 else 0)) =
      multinomialCoeff (colVec b - colVec a - unitVec j) := by
  rw [multinomialCoeff_eq_nat_multinomial]; dsimp only [natMultinomialFin]
  congr 1; ext i; simp [colVec_apply, unitVec_apply, eq_comm]

private def compUnitOfCastNeZero {p : ℕ} [Fact p.Prime] (n : ℕ)
    (hndvd : ¬ p ∣ n) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime n (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm)

/-- Computable transition function `δ(q, (a, b))` of the `(p + |I| + 3)`-state transfer
automaton (`thm:transfer`). -/
def primeTransferDelta {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (q : PrimeTransferState p I) (a b : I → Fin p) : PrimeTransferState p I :=
  let ha0 : Bool := decide (∀ i : I, (a i : ℕ) = 0)
  let hb0 : Bool := decide (∀ i : I, (b i : ℕ) = 0)
  let habEq : Bool := decide (∀ i : I, a i = b i)
  let wa : ℕ := ∑ i : I, (a i : ℕ)
  let wb : ℕ := ∑ i : I, (b i : ℕ)
  match q with
  | .kappa =>
    if ha0 && hb0 then .kappa
    else match (if hb0 then findPureDigitCol a else none) with
    | some j => .carry j
    | none =>
      if habEq && !ha0 && decide (wa ≤ p - 1) then .deltaH
      else if h4 : a ≤ b ∧ a ≠ b ∧ a ≠ 0 ∧ wa ≤ p - 1 ∧ wb = p then
        let m := natMultinomialFin (fun i ↦ (b i : ℕ) - (a i : ℕ))
        .deltaC (compUnitOfCastNeZero m (by
          have hwt : wa = monWeight (colVec a) := (monWeight_colVec a).symm
          have hwb : wb = monWeight (colVec b) := (monWeight_colVec b).symm
          have hndvd := (lem_rotation (p := p) (I := I)).1 (colVec b - colVec a) (by
            have hle : colVec a ≤ colVec b := (colVec_le_iff a b).mpr h4.1
            have h1 := congrArg monWeight (tsub_add_cancel_of_le hle); rw [monWeight_add] at h1
            have ha_pos : 0 < monWeight (colVec a) := monWeight_colVec_pos_iff.mpr h4.2.2.1
            omega)
          dsimp only [m]; rwa [natMultinomialFin_sub_eq]))
      else if habEq && decide (p ≤ wa) then .delta
      else .zero
  | .zero => .zero
  | .delta => if habEq then .delta else .zero
  | .deltaC c => if habEq && decide (wa ≤ p - 1) then .deltaC c else .zero
  | .deltaH => if habEq then (if decide (wa ≤ p - 1) then .deltaH else .delta) else .zero
  | .carry j =>
    if hb0 && (ha0 || decide (findPureDigitCol a = some j)) then .carry j
    else if hc : wb = p ∧ wa ≤ p - 1 ∧
        ∀ i : I, (a i : ℕ) + (if i = j then 1 else 0) ≤ (b i : ℕ) then
      let m := natMultinomialFin (fun i ↦ (b i : ℕ) - (a i : ℕ) - (if i = j then 1 else 0))
      .deltaC (compUnitOfCastNeZero m (by
        have hndvd := (lem_closure a b j 1).2.2.2.2.1 (by simpa [monWeight_colVec] using hc.1)
          (by simpa [monWeight_colVec] using hc.2.1) (fun i ↦ by
            simpa [colVec_apply, unitVec_apply, eq_comm] using hc.2.2 i)
        dsimp only [m]; rw [natMultinomialFin_sub_unit_eq]
        exact (ZMod.natCast_eq_zero_iff _ p).not.mp hndvd))
    else .zero

/-- Section-operator closure identity:
`𝒮_{a,b} (evalPrimeState q) = evalPrimeState (δ(q, (a, b)))`. -/
theorem primeSectionOp_evalPrimeState {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (q : PrimeTransferState p I) (a b : I → Fin p) :
    primeSectionOp a b (evalPrimeState q) = evalPrimeState (primeTransferDelta q a b) := by
  classical
  have ha0_iff : (∀ i : I, (a i : ℕ) = 0) ↔ a = 0 :=
    ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ by simp [h]⟩
  have hb0_iff : (∀ i : I, (b i : ℕ) = 0) ↔ b = 0 :=
    ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ by simp [h]⟩
  have habEq_iff : (∀ i : I, a i = b i) ↔ a = b := ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩
  cases q with
  | zero => simp [primeTransferDelta, primeSectionOp_zero]
  | delta =>
    rw [evalPrimeState_delta, lem_closure_certUniv a b]
    dsimp only [primeTransferDelta]; simp only [decide_eq_true_eq, habEq_iff]
    by_cases hab : a = b <;> simp [hab]
  | deltaC c =>
    rw [evalPrimeState_deltaC, lem_closure_certC a b c.1]
    dsimp only [primeTransferDelta]
    simp only [Bool.and_eq_true, decide_eq_true_eq, habEq_iff, monWeight_colVec]
    by_cases hab : a = b
    · rcases hab with rfl; by_cases hwa : ∑ i : I, (a i : ℕ) ≤ p - 1 <;> simp [hwa]
    · simp [hab]
  | deltaH =>
    rw [evalPrimeState_deltaH, lem_closure_certH a b]
    dsimp only [primeTransferDelta]
    simp only [decide_eq_true_eq, habEq_iff, monWeight_colVec]
    by_cases hab : a = b
    · rcases hab with rfl; by_cases hwa : ∑ i : I, (a i : ℕ) ≤ p - 1 <;> simp [hwa]
    · simp [hab]
  | carry j =>
    have hc_iff : (∑ i : I, (b i : ℕ) = p ∧ ∑ i : I, (a i : ℕ) ≤ p - 1 ∧
        ∀ i : I, (a i : ℕ) + (if i = j then 1 else 0) ≤ (b i : ℕ)) ↔
        (monWeight (colVec b) = p ∧ monWeight (colVec a) ≤ p - 1 ∧
          colVec a + unitVec j ≤ colVec b) := by
      simp only [monWeight_colVec]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      exact ⟨fun h i ↦ by simpa [colVec_apply, unitVec_apply, eq_comm] using h i,
        fun h i ↦ by simpa [colVec_apply, unitVec_apply, eq_comm] using h i⟩
    rw [evalPrimeState_carry, lem_closure_carry a b j]
    dsimp only [primeTransferDelta]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ha0_iff, hb0_iff,
      findPureDigitCol_eq_some_iff]
    by_cases h1 : b = 0 ∧ (a = 0 ∨ IsPureDigitCol a j)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
        evalPrimeState_carry]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : ∑ i : I, (b i : ℕ) = p ∧ ∑ i : I, (a i : ℕ) ≤ p - 1 ∧
          ∀ i : I, (a i : ℕ) + (if i = j then 1 else 0) ≤ (b i : ℕ)
      · have h2' := hc_iff.mp h2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2'), dite_eq_left_of_eq_true (eq_true h2),
          evalPrimeState_deltaC]
        congr 1; simp [compUnitOfCastNeZero, natMultinomialFin_sub_unit_eq]
      · have h2' : ¬ (monWeight (colVec b) = p ∧ monWeight (colVec a) ≤ p - 1 ∧
            colVec a + unitVec j ≤ colVec b) := fun h ↦ h2 (hc_iff.mpr h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2'), dite_eq_right_of_eq_false (eq_false h2),
          evalPrimeState_zero]
  | kappa =>
    rw [evalPrimeState_kappa, (prop_table a b).1, propTableRHS]
    dsimp only [primeTransferDelta]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      ha0_iff, hb0_iff, habEq_iff, monWeight_colVec]
    by_cases h1 : a = 0 ∧ b = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
        evalPrimeState_kappa]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]
      cases hm : if b = 0 then findPureDigitCol a else none with
      | some j => rfl
      | none =>
        dsimp only
        have h3_iff : ((a = b ∧ ¬a = 0) ∧ ∑ i : I, (a i : ℕ) ≤ p - 1) ↔
            (b = a ∧ a ≠ 0 ∧ ∑ i : I, (a i : ℕ) ≤ p - 1) :=
          ⟨fun h ↦ ⟨h.1.1.symm, h.1.2, h.2⟩, fun h ↦ ⟨⟨h.1.symm, h.2.1⟩, h.2.2⟩⟩
        have h5_iff : (a = b ∧ p ≤ ∑ i : I, (a i : ℕ)) ↔ (b = a ∧ p ≤ ∑ i : I, (a i : ℕ)) :=
          ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩
        simp only [h3_iff, h5_iff]
        by_cases h3 : b = a ∧ a ≠ 0 ∧ ∑ i : I, (a i : ℕ) ≤ p - 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h3),
            evalPrimeState_deltaH]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3),
            ite_eq_right_of_eq_false _ _ (eq_false h3)]
          by_cases h4 : a ≤ b ∧ a ≠ b ∧ a ≠ 0 ∧ ∑ i : I, (a i : ℕ) ≤ p - 1 ∧
              ∑ i : I, (b i : ℕ) = p
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h4), dite_eq_left_of_eq_true (eq_true h4),
              evalPrimeState_deltaC]
            congr 1; simp [compUnitOfCastNeZero, natMultinomialFin_sub_eq]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h4),
              dite_eq_right_of_eq_false (eq_false h4)]
            by_cases h5 : b = a ∧ p ≤ ∑ i : I, (a i : ℕ)
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h5), ite_eq_left_of_eq_true _ _ (eq_true h5),
                evalPrimeState_delta]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h5),
                ite_eq_right_of_eq_false _ _ (eq_false h5), evalPrimeState_zero]

/-- Zero-padding stability: every state of the transfer automaton is fixed by the zero column
`(0, 0)`. -/
theorem primeTransferDelta_zero_zero {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (q : PrimeTransferState p I) : primeTransferDelta q 0 0 = q := by
  have h0 : (0 : ℕ) ≤ p - 1 := Nat.zero_le _
  cases q with
  | kappa => simp [primeTransferDelta]
  | zero => rfl
  | carry j => simp [primeTransferDelta]
  | deltaH => simp [primeTransferDelta, h0]
  | delta => simp [primeTransferDelta]
  | deltaC c => simp [primeTransferDelta, h0]

end TransferAutomaton

end Papers.arxiv_2608_20234
