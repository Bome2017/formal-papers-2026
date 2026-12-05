module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.HeightFour

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sections 4 and 5: Height Five Critical Coatoms, Pair Dichotomy, and Three-Trace Normal Form

This module formalizes Section 4 and Section 5 of Chenxiao Tian's preprint (`arXiv:2608.25147`):
- for a `5`-minimal counterexample `ℱ`, every critical element `x ∈ K` has maximal avoiding set
  `C_x = U \ {x}` (Theorem 4.1);
- every distinct critical pair `x, y ∈ K` satisfies the dichotomy `T_{xy} = U \ {x, y}` or
  `2 * d_{xy} ≥ t + 1` (equivalently `d_{xy} ≥ ⌈(t + 1)/2⌉`), with `d_{xy} ≥ n` in the
  nonfull case (Theorem 4.2);
- for a nonfull critical pair `x, y ∈ K` with `T = T_{xy}` and `P = U \ T`, every `p ∈ P` has
  `C_p = U \ {p}` (Lemma 5.1), every member `F ∈ ℱ` has `P`-trace `∅`, `P \ {p}`, or `P`
  (Theorem 5.2), and the resulting three-layer decomposition `ℱ = (𝒢 ⋆ ∅) ⊔ ⨆_p (ℋ_p ⋆ (P \ {p}))
  ⊔ (𝒲 ⋆ P)` satisfies exact union-closure equivalences and counting identities (Proposition 5.3).

## Main declarations

- `le_familyHeight_of_step_ssubset`, `not_chain6_of_familyHeight_le_five`: step-inclusion chain
  bounds and six-chain exclusion for height-five families.
- `pairAvoidCount`, `pairMixedCount`, `IsMinimalCounterexample.one_le_pairMixedCount`: pair
  parameters `d_{xy}` and `r_{xy} ≥ 1`.
- `IsMinimalCounterexample.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet`: critical coatoms
  `C_x = U \ {x}` for `x ∈ K`.
- `IsMinimalCounterexample.doubleAvoidTop_eq_sdiff_or_two_mul_le`,
  `IsMinimalCounterexample.card_groundSet_le_pairAvoidCount_of_ne`: critical-pair dichotomy.
- `nonfullMissingSet`, `three_le_card_nonfullMissingSet`,
  `IsMinimalCounterexample.exists_chain_three_in_doubleAvoidFiber`: nonfull pair setup `P = U \ T`
  and length-three chain in `𝒢_{xy}`.
- `IsMinimalCounterexample.maxAvoiding_eq_sdiff_singleton_of_mem_nonfullMissingSet`: coatoms
  `C_p = U \ {p}` for all `p ∈ P`.
- `IsMinimalCounterexample.inter_nonfullMissingSet_mem_three_traces`: three-trace normal form.
- `traceShift`, `familyJoin`, `traceLayerZero`, `traceLayerAvoid`, `traceLayerFull`,
  `traceLayerReconstruct`, `traceLayerZero_eq_doubleAvoidFiber`,
  `traceLayerZero_card_eq_pairAvoidCount`,
  `IsMinimalCounterexample.deficit_eq_zero_iff_mem_criticalSet`,
  `IsMinimalCounterexample.eq_traceLayerReconstruct`, `traceLayerReconstruct_isUnionClosed_iff`,
  `IsMinimalCounterexample.doubleAvoidTop_mem_traceLayers`,
  `IsMinimalCounterexample.two_mul_half_eq_sum_traceLayers`,
  `IsMinimalCounterexample.card_traceLayerAvoid_eq`,
  `IsMinimalCounterexample.card_traceLayerFull_eq`,
  `IsMinimalCounterexample.card_traceLayerFull_lower`: disjoint layer decomposition, union-closure
  characterization, and exact layer counting identities.

## Source correspondence

- Section 4, Equation: `pairAvoidCount`, `pairMixedCount`,
  `IsMinimalCounterexample.one_le_pairMixedCount`.
- Section 4, Theorem 4.1:
  `IsMinimalCounterexample.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet`.
- Section 4, Theorem 4.2:
  `IsMinimalCounterexample.doubleAvoidTop_eq_sdiff_or_two_mul_le`,
  `IsMinimalCounterexample.card_groundSet_le_pairAvoidCount_of_ne`.
- Section 5, Equations: `nonfullMissingSet`,
  `three_le_card_nonfullMissingSet`,
  `IsMinimalCounterexample.exists_chain_three_in_doubleAvoidFiber`.
- Section 5, Lemma 5.1:
  `IsMinimalCounterexample.maxAvoiding_eq_sdiff_singleton_of_mem_nonfullMissingSet`.
- Section 5, Theorem 5.2:
  `IsMinimalCounterexample.inter_nonfullMissingSet_mem_three_traces`.
- Section 5, Equation and Proposition 5.3:
  `traceShift`, `familyJoin`, `traceLayerZero`, `traceLayerAvoid`, `traceLayerFull`,
  `traceLayerReconstruct`, `traceLayerZero_eq_doubleAvoidFiber`,
  `traceLayerZero_card_eq_pairAvoidCount`,
  `IsMinimalCounterexample.deficit_eq_zero_iff_mem_criticalSet`,
  `IsMinimalCounterexample.eq_traceLayerReconstruct`, `traceLayerReconstruct_isUnionClosed_iff`,
  `IsMinimalCounterexample.doubleAvoidTop_mem_traceLayers`,
  `IsMinimalCounterexample.two_mul_half_eq_sum_traceLayers`,
  `IsMinimalCounterexample.card_traceLayerAvoid_eq`,
  `IsMinimalCounterexample.card_traceLayerFull_eq`,
  `IsMinimalCounterexample.card_traceLayerFull_lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 0. Step-chain height helper and six-chain exclusion -/

/-- If `c : Fin k → Finset α` lists members of `ℱ` with consecutive strict inclusions
`c i ⊂ c (i + 1)`, then `k ≤ familyHeight ℱ`. -/
lemma le_familyHeight_of_step_ssubset {ℱ : Finset (Finset α)} {k : ℕ}
    (c : Fin k → Finset α) (hmem : ∀ i : Fin k, c i ∈ ℱ)
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → c ⟨i, by omega⟩ ⊂ c ⟨i + 1, hi⟩) :
    k ≤ familyHeight ℱ := by
  refine le_familyHeight_iff_exists_strictMono.mpr ⟨c, ?_, hmem⟩
  intro i j hij
  have hdiff : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d + 1 < k) →
      c ⟨i, by omega⟩ ⊂ c ⟨i + d + 1, hi⟩ := by
    intro d
    induction d with
    | zero => intro i hi; exact hstep i hi
    | succ d ih =>
      intro i hi
      have hi' : i + d + 1 < k := by omega
      exact (ih i hi').trans (hstep (i + d + 1) (by simpa [Nat.add_assoc] using hi))
  obtain ⟨d, hd⟩ : ∃ d : ℕ, i.val + d + 1 = j.val := ⟨j.val - i.val - 1, by omega⟩
  have hsub := hdiff d i.val (by omega)
  have hi_eq : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
  have hj_eq : (⟨i.val + d + 1, by omega⟩ : Fin k) = j := Fin.ext hd
  rwa [hi_eq, hj_eq] at hsub

/-- Six strictly nested members of `ℱ` contradict `familyHeight ℱ ≤ 5`. -/
lemma not_chain6_of_familyHeight_le_five {ℱ : Finset (Finset α)}
    (hh : familyHeight ℱ ≤ 5) {A₀ A₁ A₂ A₃ A₄ A₅ : Finset α}
    (h0 : A₀ ∈ ℱ) (h1 : A₁ ∈ ℱ) (h2 : A₂ ∈ ℱ) (h3 : A₃ ∈ ℱ) (h4 : A₄ ∈ ℱ) (h5 : A₅ ∈ ℱ)
    (h01 : A₀ ⊂ A₁) (h12 : A₁ ⊂ A₂) (h23 : A₂ ⊂ A₃) (h34 : A₃ ⊂ A₄) (h45 : A₄ ⊂ A₅) :
    False := by
  let c : Fin 6 → Finset α := fun i ↦
    match i.val with
    | 0 => A₀
    | 1 => A₁
    | 2 => A₂
    | 3 => A₃
    | 4 => A₄
    | _ => A₅
  have hmem : ∀ i : Fin 6, c i ∈ ℱ := fun i ↦ by fin_cases i <;> assumption
  have hstep : ∀ i : ℕ, (hi : i + 1 < 6) → c ⟨i, by omega⟩ ⊂ c ⟨i + 1, hi⟩ := by
    rintro (_ | _ | _ | _ | _ | i) hi
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · omega
  have hle : 6 ≤ familyHeight ℱ := le_familyHeight_of_step_ssubset c hmem hstep
  omega

/-! ### 1. Section 4: Critical coatoms and critical-pair dichotomy -/

section CriticalCoatoms

variable [DecidableEq α]

/-- The double-avoidance count `d_{xy} = |𝒢_{xy}|` for a pair `(x, y)`. -/
@[expose] def pairAvoidCount (ℱ : Finset (Finset α)) (x y : α) : ℕ :=
  #(doubleAvoidFiber ℱ x y)

lemma pairAvoidCount_def (ℱ : Finset (Finset α)) (x y : α) :
    pairAvoidCount ℱ x y = #(doubleAvoidFiber ℱ x y) := by
  rfl

lemma pairAvoidCount_eq_cellCount_false_false (ℱ : Finset (Finset α)) (x y : α) :
    pairAvoidCount ℱ x y = cellCount ℱ x y false false :=
  card_doubleAvoidFiber_eq_cellCount ℱ x y

lemma pairAvoidCount_eq_cellCount_true_true (ℱ : Finset (Finset α)) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) :
    pairAvoidCount ℱ x y = cellCount ℱ x y true true := by
  rw [pairAvoidCount_eq_cellCount_false_false, cellCount_false_false_eq_true_true ℱ hx hy]

/-- The mixed cell count `r_{xy} = N_{10}^{xy}` for a pair `(x, y)`. -/
@[expose] def pairMixedCount (ℱ : Finset (Finset α)) (x y : α) : ℕ :=
  cellCount ℱ x y true false

lemma pairMixedCount_def (ℱ : Finset (Finset α)) (x y : α) :
    pairMixedCount ℱ x y = cellCount ℱ x y true false := by
  rfl

lemma pairMixedCount_eq_cellCount_false_true (ℱ : Finset (Finset α)) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) :
    pairMixedCount ℱ x y = cellCount ℱ x y false true :=
  cellCount_true_false_eq_false_true ℱ hx hy

lemma pairMixedCount_add_pairAvoidCount (ℱ : Finset (Finset α)) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) :
    pairMixedCount ℱ x y + pairAvoidCount ℱ x y = ℱ.memberFreq x := by
  rw [pairMixedCount_def, pairAvoidCount_eq_cellCount_true_true ℱ hx hy]
  exact cellCount_true_false_add_true_true ℱ x y

/-- Separation forces `r_{xy} ≥ 1` for distinct critical elements `x, y ∈ K`. -/
lemma IsMinimalCounterexample.one_le_pairMixedCount {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    1 ≤ pairMixedCount ℱ x y := by
  by_contra hlt
  have h10 : cellCount ℱ x y true false = 0 := by
    rw [← pairMixedCount_def]; omega
  have h01 : cellCount ℱ x y false true = 0 := by
    rw [← cellCount_true_false_eq_false_true ℱ hx hy]; exact h10
  have h10_empty : ℱ.filter (fun A ↦ decide (x ∈ A) = true ∧ decide (y ∈ A) = false) = ∅ :=
    card_eq_zero.mp h10
  have h01_empty : ℱ.filter (fun A ↦ decide (x ∈ A) = false ∧ decide (y ∈ A) = true) = ∅ :=
    card_eq_zero.mp h01
  apply hmin.isSeparating x (criticalSet_subset_groundSet ℱ hx)
    y (criticalSet_subset_groundSet ℱ hy) hxy
  ext A
  simp only [Finset.mem_memSlice]
  refine ⟨fun ⟨hA, hxA⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, hyA⟩ ↦ ⟨hA, ?_⟩⟩
  · by_contra hyA
    have hmem : A ∈ ℱ.filter (fun B ↦ decide (x ∈ B) = true ∧ decide (y ∈ B) = false) := by
      simp [hA, hxA, hyA]
    rw [h10_empty] at hmem
    exact notMem_empty A hmem
  · by_contra hxA
    have hmem : A ∈ ℱ.filter (fun B ↦ decide (x ∈ B) = false ∧ decide (y ∈ B) = true) := by
      simp [hA, hxA, hyA]
    rw [h01_empty] at hmem
    exact notMem_empty A hmem

/-- **Six-chain exclusion**: in a `5`-minimal counterexample, any chain `A ⊂ B ⊂ T_{xy}` in
`𝒢_{xy}` together with `p ∉ T_{xy}` forces `C_p ∪ X = U` for every `X ∈ ℱ_p`. -/
private lemma maxAvoiding_union_eq_groundSet_of_chain3 {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y p : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hpU : p ∈ groundSet ℱ) (hpT : p ∉ doubleAvoidTop ℱ x y)
    {A B : Finset α} (hA : A ∈ doubleAvoidFiber ℱ x y) (hB : B ∈ doubleAvoidFiber ℱ x y)
    (hAB : A ⊂ B) (hBT : B ⊂ doubleAvoidTop ℱ x y)
    {X : Finset α} (hX : X ∈ ℱ.memSlice p) :
    maxAvoiding ℱ p ∪ X = groundSet ℱ := by
  let T := doubleAvoidTop ℱ x y
  let Cp := maxAvoiding ℱ p
  have hTmem : T ∈ ℱ := doubleAvoidFiber_subset ℱ x y (hmin.doubleAvoidTop_mem hx hy hxy)
  have hCpmem : Cp ∈ ℱ := hmin.maxAvoiding_mem p
  have hUmem : groundSet ℱ ∈ ℱ := hmin.isUnionClosed.biUnion_self_mem hmin.nonempty
  have hTCp : T ⊂ Cp := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_maxAvoiding hTmem hpT, fun heq ↦ ?_⟩
    by_cases hpx : p = x
    · have hpy : p ≠ y := hpx ▸ hxy
      have hyCp : y ∈ Cp := hmin.mem_maxAvoiding_of_mem_criticalSet hy hpU hpy
      rw [← heq] at hyCp
      exact notMem_doubleAvoidTop_right ℱ x y hyCp
    · have hxCp : x ∈ Cp := hmin.mem_maxAvoiding_of_mem_criticalSet hx hpU hpx
      rw [← heq] at hxCp
      exact notMem_doubleAvoidTop_left ℱ x y hxCp
  rcases Finset.mem_memSlice.mp hX with ⟨hXmem, hpX⟩
  have hCp_ssub_union : Cp ⊂ Cp ∪ X :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦
      notMem_maxAvoiding ℱ p (by
        have hp_in : p ∈ Cp ∪ X := mem_union_right Cp hpX
        rwa [← show Cp = Cp ∪ X from heq] at hp_in)⟩
  by_contra hne
  have hunion_ssub : Cp ∪ X ⊂ groundSet ℱ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset (maxAvoiding_subset_groundSet ℱ p) (subset_groundSet_of_mem hXmem), hne⟩
  exact not_chain6_of_familyHeight_le_five hmin.familyHeight_le
    (doubleAvoidFiber_subset ℱ x y hA) (doubleAvoidFiber_subset ℱ x y hB) hTmem hCpmem
    (hmin.isUnionClosed.union_mem hCpmem hXmem) hUmem hAB hBT hTCp hCp_ssub_union hunion_ssub

/-- If `C_p ∪ X = U` for every `X ∈ ℱ_p` in a separating family, then `C_p = U \ {p}`. -/
private lemma maxAvoiding_eq_sdiff_singleton_of_union_eq {ℱ : Finset (Finset α)}
    (hsep : IsSeparating ℱ) {p : α} (hpU : p ∈ groundSet ℱ)
    (hcover : ∀ X ∈ ℱ.memSlice p, maxAvoiding ℱ p ∪ X = groundSet ℱ) :
    maxAvoiding ℱ p = groundSet ℱ \ {p} := by
  ext q
  simp only [mem_sdiff, mem_singleton]
  refine ⟨fun hq ↦ ⟨maxAvoiding_subset_groundSet ℱ p hq, fun hqp ↦
    notMem_maxAvoiding ℱ p (hqp ▸ hq)⟩, fun ⟨hqU, hqp⟩ ↦ ?_⟩
  by_contra hqCp
  apply hsep p hpU q hqU (Ne.symm hqp)
  ext X
  simp only [Finset.mem_memSlice]
  refine ⟨fun ⟨hX, hpX⟩ ↦ ⟨hX, ?_⟩, fun ⟨hX, hqX⟩ ↦ ⟨hX, ?_⟩⟩
  · have hunion : maxAvoiding ℱ p ∪ X = groundSet ℱ :=
      hcover X (Finset.mem_memSlice.mpr ⟨hX, hpX⟩)
    have hq_in : q ∈ maxAvoiding ℱ p ∪ X := hunion ▸ hqU
    exact (mem_union.mp hq_in).resolve_left hqCp
  · by_contra hpX
    exact hqCp (subset_maxAvoiding hX hpX hqX)

/-- In a `5`-minimal counterexample, if `H(𝒢_{xy}) ≤ 2` for distinct `x, y ∈ K`, then
`T_{xy} = U \ {x, y}` and `C_x = U \ {x}`. -/
private lemma doubleAvoidTop_eq_sdiff_of_height_le_two {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hh2 : familyHeight (doubleAvoidFiber ℱ x y) ≤ 2) :
    doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} := by
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  have hyU : y ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hy
  have hn3 : 3 ≤ #(groundSet ℱ) :=
    hmin.three_le_card_criticalSet.trans (card_le_card (criticalSet_subset_groundSet ℱ))
  have huc : (doubleAvoidFiber ℱ x y).IsUnionClosed :=
    isUnionClosed_doubleAvoidFiber hmin.isUnionClosed x y
  have hcard_ub := card_le_card_groundSet_add_one_of_familyHeight_le_two huc hh2
  rw [← doubleAvoidTop_eq_groundSet] at hcard_ub
  have hsdiff_sub : doubleAvoidTop ℱ x y ⊆ groundSet ℱ \ {x, y} :=
    doubleAvoidTop_subset_sdiff ℱ x y
  have hsdiff_card : #(groundSet ℱ \ {x, y}) = #(groundSet ℱ) - 2 := by
    have heq : groundSet ℱ \ {x, y} = ((groundSet ℱ).erase x).erase y := by
      ext a; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyU⟩), card_erase_of_mem hxU]; omega
  have hT_le : #(doubleAvoidTop ℱ x y) ≤ #(groundSet ℱ) - 2 :=
    hsdiff_card ▸ card_le_card hsdiff_sub
  have hN11_lb := hmin.card_groundSet_sub_one_le_cellCount_true_true hx hy hxy
  have hG_eq : #(doubleAvoidFiber ℱ x y) = cellCount ℱ x y true true := by
    rw [card_doubleAvoidFiber_eq_cellCount, cellCount_false_false_eq_true_true ℱ hx hy]
  exact eq_of_subset_of_card_le hsdiff_sub (by omega)

/-- When `H(𝒢_{xy}) > 2` for distinct `x, y ∈ K`, there exists a three-element chain
`A ⊂ B ⊂ T_{xy}` in `𝒢_{xy}`. -/
private lemma exists_chain3_in_doubleAvoidFiber_of_two_lt_height {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hh3 : 2 < familyHeight (doubleAvoidFiber ℱ x y)) :
    ∃ A B : Finset α, A ∈ doubleAvoidFiber ℱ x y ∧ B ∈ doubleAvoidFiber ℱ x y ∧
      A ⊂ B ∧ B ⊂ doubleAvoidTop ℱ x y := by
  obtain ⟨c, hc, hcmem⟩ :=
    le_familyHeight_iff_exists_strictMono.mp (by omega : 3 ≤ familyHeight (doubleAvoidFiber ℱ x y))
  let T := doubleAvoidTop ℱ x y
  have hTmem : T ∈ doubleAvoidFiber ℱ x y := hmin.doubleAvoidTop_mem hx hy hxy
  have hc2_sub : c 2 ⊆ T := subset_doubleAvoidTop (hcmem 2)
  have hc2_eq : c 2 = T := by
    by_contra hne
    have h2T : c 2 ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hc2_sub, hne⟩
    let d : Fin 4 → Finset α := fun i ↦
      match i.val with
      | 0 => c 0
      | 1 => c 1
      | 2 => c 2
      | _ => T
    have hdmem : ∀ i : Fin 4, d i ∈ doubleAvoidFiber ℱ x y := fun i ↦ by
      fin_cases i
      · exact hcmem 0
      · exact hcmem 1
      · exact hcmem 2
      · exact hTmem
    have hdstep : ∀ i : ℕ, (hi : i + 1 < 4) → d ⟨i, by omega⟩ ⊂ d ⟨i + 1, hi⟩ := by
      rintro (_ | _ | _ | i) hi
      · exact hc (by decide : (0 : Fin 3) < 1)
      · exact hc (by decide : (1 : Fin 3) < 2)
      · exact h2T
      · omega
    have h4 : 4 ≤ familyHeight (doubleAvoidFiber ℱ x y) :=
      le_familyHeight_of_step_ssubset d hdmem hdstep
    have hadd := hmin.doubleAvoidFiber_familyHeight_add_two_le hx hy hxy
    have h5 := hmin.familyHeight_le
    omega
  have h1T : c 1 ⊂ T := by
    rw [← hc2_eq]
    exact hc (by decide : (1 : Fin 3) < 2)
  exact ⟨c 0, c 1, hcmem 0, hcmem 1, hc (by decide : (0 : Fin 3) < 1), h1T⟩

/-- **Critical coatoms**: in a `5`-minimal counterexample, every critical coordinate `x ∈ K`
satisfies `C_x = U \ {x}`. -/
theorem IsMinimalCounterexample.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x : α}
    (hx : x ∈ criticalSet ℱ) :
    maxAvoiding ℱ x = groundSet ℱ \ {x} := by
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  have hK3 := hmin.three_le_card_criticalSet
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < #(criticalSet ℱ)) x
  have hxy : x ≠ y := hyx.symm
  by_cases hh2 : familyHeight (doubleAvoidFiber ℱ x y) ≤ 2
  · have hTeq := doubleAvoidTop_eq_sdiff_of_height_le_two hmin hx hy hxy hh2
    ext a
    simp only [mem_sdiff, mem_singleton]
    refine ⟨fun ha ↦ ⟨maxAvoiding_subset_groundSet ℱ x ha, fun hax ↦
      notMem_maxAvoiding ℱ x (hax ▸ ha)⟩, fun ⟨haU, hax⟩ ↦ ?_⟩
    by_cases hay : a = y
    · rw [hay]
      exact hmin.mem_maxAvoiding_of_mem_criticalSet hy hxU hxy
    · have haT : a ∈ doubleAvoidTop ℱ x y := by
        rw [hTeq, mem_sdiff]
        exact ⟨haU, by simp [hax, hay]⟩
      rcases mem_doubleAvoidTop_iff.mp haT with ⟨A, hA, hxA, _, haA⟩
      exact subset_maxAvoiding hA hxA haA
  · obtain ⟨A, B, hA, hB, hAB, hBT⟩ :=
      exists_chain3_in_doubleAvoidFiber_of_two_lt_height hmin hx hy hxy (by omega)
    exact maxAvoiding_eq_sdiff_singleton_of_union_eq hmin.isSeparating hxU
      (fun X hX ↦ maxAvoiding_union_eq_groundSet_of_chain3 hmin hx hy hxy hxU
        (notMem_doubleAvoidTop_left ℱ x y) hA hB hAB hBT hX)

/-- **Critical-pair dichotomy**: for distinct critical coordinates `x, y ∈ K` in a `5`-minimal
counterexample, either `T_{xy} = U \ {x, y}` or `2 * d_{xy} ≥ |ℱ| / 2 + 1` and `d_{xy} ≥ |U|`. -/
theorem IsMinimalCounterexample.doubleAvoidTop_eq_sdiff_or_two_mul_le
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} ∨
      (#ℱ / 2 + 1 ≤ 2 * pairAvoidCount ℱ x y ∧ #(groundSet ℱ) ≤ pairAvoidCount ℱ x y) := by
  by_cases hfull : doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y}
  · exact Or.inl hfull
  · right
    have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
    have hyU : y ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hy
    have hh_gt2 : 2 < familyHeight (doubleAvoidFiber ℱ x y) := by
      by_contra hle
      exact hfull (doubleAvoidTop_eq_sdiff_of_height_le_two hmin hx hy hxy (by omega))
    obtain ⟨A, B, hA, hB, hAB, hBT⟩ :=
      exists_chain3_in_doubleAvoidFiber_of_two_lt_height hmin hx hy hxy hh_gt2
    have hTmem : doubleAvoidTop ℱ x y ∈ ℱ :=
      doubleAvoidFiber_subset ℱ x y (hmin.doubleAvoidTop_mem hx hy hxy)
    have hUmem : groundSet ℱ ∈ ℱ := hmin.isUnionClosed.biUnion_self_mem hmin.nonempty
    have hTsub : doubleAvoidTop ℱ x y ⊂ groundSet ℱ \ {x, y} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨doubleAvoidTop_subset_sdiff ℱ x y, hfull⟩
    obtain ⟨q, hq_sdiff, hqT⟩ := exists_of_ssubset hTsub
    rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hq_sdiff
    rcases hq_sdiff with ⟨hqU, hqx, hqy⟩
    have hx_only_q : ∀ X ∈ ℱ.filter (fun X ↦ decide (x ∈ X) = true ∧ decide (y ∈ X) = false),
        q ∈ X := by
      intro X hX
      rw [mem_filter, decide_eq_true_eq, decide_eq_false_iff_not] at hX
      have hCy : maxAvoiding ℱ y = groundSet ℱ \ {y} :=
        hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet hy
      have hTX_sub_Cy : doubleAvoidTop ℱ x y ∪ X ⊆ maxAvoiding ℱ y := by
        rw [hCy]
        intro a ha
        rcases mem_union.mp ha with haT | haX
        · have ha' := doubleAvoidTop_subset_sdiff ℱ x y haT
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha' ⊢
          exact ⟨ha'.1, ha'.2.2⟩
        · exact mem_sdiff.mpr ⟨subset_groundSet_of_mem hX.1 haX,
            fun hay ↦ hX.2.2 (mem_singleton.mp hay ▸ haX)⟩
      have hTX_eq_Cy : doubleAvoidTop ℱ x y ∪ X = maxAvoiding ℱ y := by
        by_contra hne
        have hTX_ssub_Cy : doubleAvoidTop ℱ x y ∪ X ⊂ maxAvoiding ℱ y :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hTX_sub_Cy, hne⟩
        have hT_ssub_TX : doubleAvoidTop ℱ x y ⊂ doubleAvoidTop ℱ x y ∪ X :=
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦
            notMem_doubleAvoidTop_left ℱ x y (heq.symm ▸ mem_union_right _ hX.2.1)⟩
        have hCy_ssub_U : maxAvoiding ℱ y ⊂ groundSet ℱ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨maxAvoiding_subset_groundSet ℱ y, maxAvoiding_ne_groundSet hyU⟩
        exact not_chain6_of_familyHeight_le_five hmin.familyHeight_le
          (doubleAvoidFiber_subset ℱ x y hA) (doubleAvoidFiber_subset ℱ x y hB) hTmem
          (hmin.isUnionClosed.union_mem hTmem hX.1) (hmin.maxAvoiding_mem y) hUmem
          hAB hBT hT_ssub_TX hTX_ssub_Cy hCy_ssub_U
      have hq_in : q ∈ doubleAvoidTop ℱ x y ∪ X := by
        rw [hTX_eq_Cy, hCy, mem_sdiff]
        exact ⟨hqU, by simp [hqy]⟩
      exact (mem_union.mp hq_in).resolve_left hqT
    have hy_only_q : ∀ Y ∈ ℱ.filter (fun Y ↦ decide (x ∈ Y) = false ∧ decide (y ∈ Y) = true),
        q ∈ Y := by
      intro Y hY
      rw [mem_filter, decide_eq_false_iff_not, decide_eq_true_eq] at hY
      have hCx : maxAvoiding ℱ x = groundSet ℱ \ {x} :=
        hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet hx
      have hTY_sub_Cx : doubleAvoidTop ℱ x y ∪ Y ⊆ maxAvoiding ℱ x := by
        rw [hCx]
        intro a ha
        rcases mem_union.mp ha with haT | haY
        · have ha' := doubleAvoidTop_subset_sdiff ℱ x y haT
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha' ⊢
          exact ⟨ha'.1, ha'.2.1⟩
        · exact mem_sdiff.mpr ⟨subset_groundSet_of_mem hY.1 haY,
            fun hax ↦ hY.2.1 (mem_singleton.mp hax ▸ haY)⟩
      have hTY_eq_Cx : doubleAvoidTop ℱ x y ∪ Y = maxAvoiding ℱ x := by
        by_contra hne
        have hTY_ssub_Cx : doubleAvoidTop ℱ x y ∪ Y ⊂ maxAvoiding ℱ x :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hTY_sub_Cx, hne⟩
        have hT_ssub_TY : doubleAvoidTop ℱ x y ⊂ doubleAvoidTop ℱ x y ∪ Y :=
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦
            notMem_doubleAvoidTop_right ℱ x y (heq.symm ▸ mem_union_right _ hY.2.2)⟩
        have hCx_ssub_U : maxAvoiding ℱ x ⊂ groundSet ℱ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨maxAvoiding_subset_groundSet ℱ x, maxAvoiding_ne_groundSet hxU⟩
        exact not_chain6_of_familyHeight_le_five hmin.familyHeight_le
          (doubleAvoidFiber_subset ℱ x y hA) (doubleAvoidFiber_subset ℱ x y hB) hTmem
          (hmin.isUnionClosed.union_mem hTmem hY.1) (hmin.maxAvoiding_mem x) hUmem
          hAB hBT hT_ssub_TY hTY_ssub_Cx hCx_ssub_U
      have hq_in : q ∈ doubleAvoidTop ℱ x y ∪ Y := by
        rw [hTY_eq_Cx, hCx, mem_sdiff]
        exact ⟨hqU, by simp [hqx]⟩
      exact (mem_union.mp hq_in).resolve_left hqT
    let 𝒮₁ := ℱ.filter (fun X ↦ decide (x ∈ X) = true ∧ decide (y ∈ X) = false)
    let 𝒮₂ := ℱ.filter (fun Y ↦ decide (x ∈ Y) = false ∧ decide (y ∈ Y) = true)
    have hdisj12 : Disjoint 𝒮₁ 𝒮₂ := by
      rw [disjoint_left]; intro Z hZ1 hZ2
      simp only [𝒮₁, 𝒮₂, mem_filter] at hZ1 hZ2
      rw [hZ1.2.1] at hZ2
      cases hZ2.2.1
    have hU_not1 : groundSet ℱ ∉ 𝒮₁ := by
      simp [𝒮₁, hyU]
    have hU_not2 : groundSet ℱ ∉ 𝒮₂ := by
      simp [𝒮₂, hxU]
    have hsub_q : insert (groundSet ℱ) (𝒮₁ ∪ 𝒮₂) ⊆ ℱ.memSlice q := by
      intro Z hZ
      rw [Finset.mem_memSlice]
      simp only [mem_insert, mem_union] at hZ
      rcases hZ with rfl | hZ1 | hZ2
      · exact ⟨hmin.isUnionClosed.biUnion_self_mem hmin.nonempty, hqU⟩
      · exact ⟨(mem_filter.mp hZ1).1, hx_only_q Z hZ1⟩
      · exact ⟨(mem_filter.mp hZ2).1, hy_only_q Z hZ2⟩
    have hcard_q : 1 + pairMixedCount ℱ x y + pairMixedCount ℱ x y ≤ ℱ.memberFreq q := by
      have hle := card_le_card hsub_q
      rw [card_insert_of_notMem (by simp [hU_not1, hU_not2]),
        card_union_of_disjoint hdisj12, ← memberFreq_eq_card_memSlice] at hle
      have h1 : #𝒮₁ = pairMixedCount ℱ x y := rfl
      have h2 : #𝒮₂ = pairMixedCount ℱ x y := by
        rw [pairMixedCount_eq_cellCount_false_true ℱ hx hy, cellCount_def]
      omega
    have hfq : ℱ.memberFreq q ≤ #ℱ / 2 := hmin.memberFreq_le_half_card q
    have hsum := pairMixedCount_add_pairAvoidCount ℱ hx hy
    have hfx : ℱ.memberFreq x = #ℱ / 2 :=
      (mem_criticalSet_iff_of_card_eq_two_mul hmin.card_eq_two_mul_half
        (by have := hmin.two_le_half_card; omega)).mp hx
    have hlb := hmin.two_mul_card_groundSet_sub_one_le
    omega

/-- When a distinct critical pair `x, y ∈ K` in a `5`-minimal counterexample is nonfull,
`d_{xy} ≥ |U|`. -/
lemma IsMinimalCounterexample.card_groundSet_le_pairAvoidCount_of_ne
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    #(groundSet ℱ) ≤ pairAvoidCount ℱ x y :=
  ((hmin.doubleAvoidTop_eq_sdiff_or_two_mul_le hx hy hxy).resolve_left hnonfull).2

end CriticalCoatoms

/-! ### 2. Section 5: Three-trace normal form for a nonfull critical pair -/

section TraceNormalForm

variable [DecidableEq α]

/-- The missing-coordinate set `P = U \ T_{xy}` for a pair `(x, y)`. -/
@[expose] def nonfullMissingSet (ℱ : Finset (Finset α)) (x y : α) : Finset α :=
  groundSet ℱ \ doubleAvoidTop ℱ x y

lemma nonfullMissingSet_def (ℱ : Finset (Finset α)) (x y : α) :
    nonfullMissingSet ℱ x y = groundSet ℱ \ doubleAvoidTop ℱ x y := by
  rfl

lemma mem_nonfullMissingSet_iff {ℱ : Finset (Finset α)} {x y p : α} :
    p ∈ nonfullMissingSet ℱ x y ↔ p ∈ groundSet ℱ ∧ p ∉ doubleAvoidTop ℱ x y := by
  simp [nonfullMissingSet]

lemma disjoint_doubleAvoidTop_nonfullMissingSet (ℱ : Finset (Finset α)) (x y : α) :
    Disjoint (doubleAvoidTop ℱ x y) (nonfullMissingSet ℱ x y) := by
  rw [nonfullMissingSet_def]
  exact disjoint_sdiff

lemma doubleAvoidTop_union_nonfullMissingSet (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidTop ℱ x y ∪ nonfullMissingSet ℱ x y = groundSet ℱ := by
  rw [nonfullMissingSet_def]
  exact union_sdiff_of_subset (groundSet_mono (doubleAvoidFiber_subset ℱ x y))

/-- For a nonfull critical pair `x, y ∈ K`, `P = U \ T_{xy}` has at least `3` elements. -/
lemma three_le_card_nonfullMissingSet {ℱ : Finset (Finset α)} {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    3 ≤ #(nonfullMissingSet ℱ x y) := by
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  have hyU : y ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hy
  have hTsub : doubleAvoidTop ℱ x y ⊂ groundSet ℱ \ {x, y} :=
    Finset.ssubset_iff_subset_ne.mpr ⟨doubleAvoidTop_subset_sdiff ℱ x y, hnonfull⟩
  obtain ⟨q, hq_sdiff, hqT⟩ := exists_of_ssubset hTsub
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hq_sdiff
  rcases hq_sdiff with ⟨hqU, hqx, hqy⟩
  have hsub3 : ({x, y, q} : Finset α) ⊆ nonfullMissingSet ℱ x y := fun a ha ↦ by
    simp only [mem_insert, mem_singleton] at ha
    rw [mem_nonfullMissingSet_iff]
    rcases ha with ha | ha | ha
    · rw [ha]; exact ⟨hxU, notMem_doubleAvoidTop_left ℱ x y⟩
    · rw [ha]; exact ⟨hyU, notMem_doubleAvoidTop_right ℱ x y⟩
    · rw [ha]; exact ⟨hqU, hqT⟩
  have hcard3 : #({x, y, q} : Finset α) = 3 := by
    rw [card_insert_of_notMem (by simp [hxy, Ne.symm hqx]),
      card_insert_of_notMem (by simp [Ne.symm hqy]), card_singleton]
  exact hcard3 ▸ card_le_card hsub3

/-- For a nonfull critical pair `x, y ∈ K`, `𝒢_{xy}` contains a chain `A ⊂ B ⊂ T_{xy}`. -/
lemma IsMinimalCounterexample.exists_chain_three_in_doubleAvoidFiber
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    ∃ A B : Finset α, A ∈ doubleAvoidFiber ℱ x y ∧ B ∈ doubleAvoidFiber ℱ x y ∧
      A ⊂ B ∧ B ⊂ doubleAvoidTop ℱ x y := by
  have hh_gt2 : 2 < familyHeight (doubleAvoidFiber ℱ x y) := by
    by_contra hle
    exact hnonfull (doubleAvoidTop_eq_sdiff_of_height_le_two hmin hx hy hxy (by omega))
  exact exists_chain3_in_doubleAvoidFiber_of_two_lt_height hmin hx hy hxy hh_gt2

/-- **Coatoms on the missing-coordinate set**: for a nonfull critical pair `x, y ∈ K`,
every `p ∈ P = U \ T_{xy}` satisfies `C_p = U \ {p}`. -/
theorem IsMinimalCounterexample.maxAvoiding_eq_sdiff_singleton_of_mem_nonfullMissingSet
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hp : p ∈ nonfullMissingSet ℱ x y) :
    maxAvoiding ℱ p = groundSet ℱ \ {p} := by
  obtain ⟨A, B, hA, hB, hAB, hBT⟩ :=
    hmin.exists_chain_three_in_doubleAvoidFiber hx hy hxy hnonfull
  rcases mem_nonfullMissingSet_iff.mp hp with ⟨hpU, hpT⟩
  exact maxAvoiding_eq_sdiff_singleton_of_union_eq hmin.isSeparating hpU
    (fun X hX ↦ maxAvoiding_union_eq_groundSet_of_chain3 hmin hx hy hxy hpU hpT
      hA hB hAB hBT hX)

/-- **Three-trace normal form**: for a nonfull critical pair `x, y ∈ K` with `P = U \ T_{xy}`,
every member `F ∈ ℱ` has trace `F ∩ P ∈ {∅} ∪ {P \ {p} | p ∈ P} ∪ {P}`. -/
theorem IsMinimalCounterexample.inter_nonfullMissingSet_mem_three_traces
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {F : Finset α} (hF : F ∈ ℱ) :
    F ∩ nonfullMissingSet ℱ x y = ∅ ∨
      F ∩ nonfullMissingSet ℱ x y = nonfullMissingSet ℱ x y ∨
      ∃ p ∈ nonfullMissingSet ℱ x y,
        F ∩ nonfullMissingSet ℱ x y = (nonfullMissingSet ℱ x y).erase p := by
  let T := doubleAvoidTop ℱ x y
  let P := nonfullMissingSet ℱ x y
  let R := F ∩ P
  by_cases hR0 : R = ∅
  · exact Or.inl hR0
  by_cases hRP : R = P
  · exact Or.inr (Or.inl hRP)
  right; right
  have hRsub : R ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, hRP⟩
  obtain ⟨p, hpP, hpR⟩ := exists_of_ssubset hRsub
  refine ⟨p, hpP, ?_⟩
  obtain ⟨A, B, hA, hB, hAB, hBT⟩ :=
    hmin.exists_chain_three_in_doubleAvoidFiber hx hy hxy hnonfull
  have hCp : maxAvoiding ℱ p = groundSet ℱ \ {p} :=
    hmin.maxAvoiding_eq_sdiff_singleton_of_mem_nonfullMissingSet hx hy hxy hnonfull hpP
  have hTmem : T ∈ ℱ := doubleAvoidFiber_subset ℱ x y (hmin.doubleAvoidTop_mem hx hy hxy)
  have hCpmem : maxAvoiding ℱ p ∈ ℱ := hmin.maxAvoiding_mem p
  have hUmem : groundSet ℱ ∈ ℱ := hmin.isUnionClosed.biUnion_self_mem hmin.nonempty
  have hT_ssub_TF : T ⊂ T ∪ F := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ ?_⟩
    obtain ⟨z, hzR⟩ := nonempty_iff_ne_empty.mpr hR0
    rcases mem_inter.mp hzR with ⟨hzF, hzP⟩
    have hzT : z ∈ T := heq.symm ▸ mem_union_right T hzF
    exact (mem_nonfullMissingSet_iff.mp hzP).2 hzT
  have hTF_sub_Cp : T ∪ F ⊆ maxAvoiding ℱ p := by
    rw [hCp]
    intro a ha
    refine mem_sdiff.mpr ⟨?_, fun hap ↦ ?_⟩
    · rcases mem_union.mp ha with haT | haF
      · exact groundSet_mono (doubleAvoidFiber_subset ℱ x y) haT
      · exact subset_groundSet_of_mem hF haF
    · rw [mem_singleton] at hap
      subst hap
      rcases mem_union.mp ha with hpT | hpF
      · exact (mem_nonfullMissingSet_iff.mp hpP).2 hpT
      · exact hpR (mem_inter.mpr ⟨hpF, hpP⟩)
  have hTF_eq_Cp : T ∪ F = maxAvoiding ℱ p := by
    by_contra hne
    have hTF_ssub_Cp : T ∪ F ⊂ maxAvoiding ℱ p :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTF_sub_Cp, hne⟩
    have hCp_ssub_U : maxAvoiding ℱ p ⊂ groundSet ℱ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨maxAvoiding_subset_groundSet ℱ p,
          maxAvoiding_ne_groundSet (mem_nonfullMissingSet_iff.mp hpP).1⟩
    exact not_chain6_of_familyHeight_le_five hmin.familyHeight_le
      (doubleAvoidFiber_subset ℱ x y hA) (doubleAvoidFiber_subset ℱ x y hB) hTmem
      (hmin.isUnionClosed.union_mem hTmem hF) hCpmem hUmem
      hAB hBT hT_ssub_TF hTF_ssub_Cp hCp_ssub_U
  ext a
  simp only [mem_inter, mem_erase]
  constructor
  · rintro ⟨haF, haP⟩
    refine ⟨fun hap ↦ hpR (mem_inter.mpr ⟨hap ▸ haF, hpP⟩), haP⟩
  · rintro ⟨hap, haP⟩
    have haCp : a ∈ maxAvoiding ℱ p := by
      rw [hCp, mem_sdiff]; exact ⟨(mem_nonfullMissingSet_iff.mp haP).1, by simp [hap]⟩
    rw [← hTF_eq_Cp, mem_union] at haCp
    exact ⟨haCp.resolve_left (mem_nonfullMissingSet_iff.mp haP).2, haP⟩

/-- The trace shift `𝒳 ⋆ R = {S ∪ R | S ∈ 𝒳}`. -/
@[expose] def traceShift (𝒳 : Finset (Finset α)) (R : Finset α) : Finset (Finset α) :=
  𝒳.image (fun S ↦ S ∪ R)

lemma traceShift_def (𝒳 : Finset (Finset α)) (R : Finset α) :
    traceShift 𝒳 R = 𝒳.image (fun S ↦ S ∪ R) := by
  rfl

@[simp]
lemma mem_traceShift_iff {𝒳 : Finset (Finset α)} {R F : Finset α} :
    F ∈ traceShift 𝒳 R ↔ ∃ S ∈ 𝒳, S ∪ R = F := by
  simp [traceShift]

/-- Pairwise union `𝒳 ∨ 𝒴 = {X ∪ Y | X ∈ 𝒳, Y ∈ 𝒴}` of two finite set families. -/
@[expose] def familyJoin (𝒳 𝒴 : Finset (Finset α)) : Finset (Finset α) :=
  (𝒳 ×ˢ 𝒴).image (fun p ↦ p.1 ∪ p.2)

lemma familyJoin_def (𝒳 𝒴 : Finset (Finset α)) :
    familyJoin 𝒳 𝒴 = (𝒳 ×ˢ 𝒴).image (fun p ↦ p.1 ∪ p.2) := by
  rfl

@[simp]
lemma mem_familyJoin_iff {𝒳 𝒴 : Finset (Finset α)} {Z : Finset α} :
    Z ∈ familyJoin 𝒳 𝒴 ↔ ∃ X ∈ 𝒳, ∃ Y ∈ 𝒴, X ∪ Y = Z := by
  simp [familyJoin, and_assoc]

/-- The zero-trace layer `𝒢 = {S ⊆ T | S ∈ ℱ}`. -/
@[expose] def traceLayerZero (ℱ : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  T.powerset.filter (fun S ↦ S ∈ ℱ)

@[simp]
lemma mem_traceLayerZero_iff {ℱ : Finset (Finset α)} {T S : Finset α} :
    S ∈ traceLayerZero ℱ T ↔ S ⊆ T ∧ S ∈ ℱ := by
  simp [traceLayerZero]

/-- The single-omission layer `ℋ_p = {S ⊆ T | S ∪ (P \ {p}) ∈ ℱ}`. -/
@[expose] def traceLayerAvoid (ℱ : Finset (Finset α)) (T P : Finset α) (p : α) :
    Finset (Finset α) :=
  T.powerset.filter (fun S ↦ S ∪ P.erase p ∈ ℱ)

@[simp]
lemma mem_traceLayerAvoid_iff {ℱ : Finset (Finset α)} {T P : Finset α} {p : α} {S : Finset α} :
    S ∈ traceLayerAvoid ℱ T P p ↔ S ⊆ T ∧ S ∪ P.erase p ∈ ℱ := by
  simp [traceLayerAvoid]

/-- The full-trace layer `𝒲 = {S ⊆ T | S ∪ P ∈ ℱ}`. -/
@[expose] def traceLayerFull (ℱ : Finset (Finset α)) (T P : Finset α) : Finset (Finset α) :=
  T.powerset.filter (fun S ↦ S ∪ P ∈ ℱ)

@[simp]
lemma mem_traceLayerFull_iff {ℱ : Finset (Finset α)} {T P S : Finset α} :
    S ∈ traceLayerFull ℱ T P ↔ S ⊆ T ∧ S ∪ P ∈ ℱ := by
  simp [traceLayerFull]

/-- Reconstructed family `(𝒢 ⋆ ∅) ∪ ⋃_{p ∈ P} (ℋ_p ⋆ (P \ {p})) ∪ (𝒲 ⋆ P)`. -/
@[expose] def traceLayerReconstruct (ℱ : Finset (Finset α)) (T P : Finset α) :
    Finset (Finset α) :=
  traceShift (traceLayerZero ℱ T) ∅ ∪
    (P.biUnion (fun p ↦ traceShift (traceLayerAvoid ℱ T P p) (P.erase p))) ∪
    traceShift (traceLayerFull ℱ T P) P

lemma traceLayerZero_eq_doubleAvoidFiber (ℱ : Finset (Finset α)) (x y : α) :
    traceLayerZero ℱ (doubleAvoidTop ℱ x y) = doubleAvoidFiber ℱ x y := by
  ext S
  simp only [mem_traceLayerZero_iff, mem_doubleAvoidFiber_iff]
  refine ⟨fun ⟨hST, hS⟩ ↦ ⟨hS,
      fun hx ↦ notMem_doubleAvoidTop_left ℱ x y (hST hx),
      fun hy ↦ notMem_doubleAvoidTop_right ℱ x y (hST hy)⟩,
    fun ⟨hS, hx, hy⟩ ↦ ⟨subset_doubleAvoidTop (mem_doubleAvoidFiber_iff.mpr ⟨hS, hx, hy⟩), hS⟩⟩

/-- The zero-trace layer cardinality `g = |𝒢|` equals `d_{xy}`. -/
lemma traceLayerZero_card_eq_pairAvoidCount (ℱ : Finset (Finset α)) (x y : α) :
    #(traceLayerZero ℱ (doubleAvoidTop ℱ x y)) = pairAvoidCount ℱ x y := by
  rw [traceLayerZero_eq_doubleAvoidFiber, pairAvoidCount_def]

/-- In any `h`-minimal counterexample, `δ_p = 0` holds if and only if `p` is critical. -/
lemma IsMinimalCounterexample.deficit_eq_zero_iff_mem_criticalSet {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) (p : α) :
    deficit ℱ p = 0 ↔ p ∈ criticalSet ℱ := by
  rw [deficit_eq_zero_iff (hmin.memberFreq_le_half_card p),
    mem_criticalSet_iff_of_card_eq_two_mul hmin.card_eq_two_mul_half
      (by have := hmin.two_le_half_card; omega)]

/-- **Three-layer decomposition**: for a nonfull critical pair `x, y ∈ K`, `ℱ` decomposes into
the `∅`, `P \ {p}`, and `P` trace layers. -/
theorem IsMinimalCounterexample.eq_traceLayerReconstruct {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    ℱ = traceLayerReconstruct ℱ (doubleAvoidTop ℱ x y) (nonfullMissingSet ℱ x y) := by
  let T := doubleAvoidTop ℱ x y
  let P := nonfullMissingSet ℱ x y
  have hunionTP : T ∪ P = groundSet ℱ := doubleAvoidTop_union_nonfullMissingSet ℱ x y
  ext F
  simp only [traceLayerReconstruct, mem_union, mem_biUnion, mem_traceShift_iff,
    mem_traceLayerZero_iff, mem_traceLayerAvoid_iff, mem_traceLayerFull_iff]
  constructor
  · intro hF
    have hFU : F ⊆ T ∪ P := hunionTP ▸ subset_groundSet_of_mem hF
    have hsplit : (F ∩ T) ∪ (F ∩ P) = F := by
      ext a; simp only [mem_union, mem_inter]; constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro ha; rcases mem_union.mp (hFU ha) with haT | haP
        · exact Or.inl ⟨ha, haT⟩
        · exact Or.inr ⟨ha, haP⟩
    rcases hmin.inter_nonfullMissingSet_mem_three_traces hx hy hxy hnonfull hF with
      h0 | hfull | ⟨p, hpP, hp⟩
    · have hFeq : F ∩ T = F := by
        rw [← union_empty (F ∩ T), ← show F ∩ P = ∅ from h0, hsplit]
      left; left
      refine ⟨F ∩ T, ⟨inter_subset_right, ?_⟩, ?_⟩
      · rw [hFeq]; exact hF
      · rw [union_empty, hFeq]
    · have hFeq : (F ∩ T) ∪ P = F := by
        rw [← show F ∩ P = P from hfull, hsplit]
      right
      refine ⟨F ∩ T, ⟨inter_subset_right, ?_⟩, hFeq⟩
      rw [hFeq]; exact hF
    · have hFeq : (F ∩ T) ∪ P.erase p = F := by
        rw [← show F ∩ P = P.erase p from hp, hsplit]
      left; right
      refine ⟨p, hpP, F ∩ T, ⟨inter_subset_right, ?_⟩, hFeq⟩
      rw [hFeq]; exact hF
  · rintro ((⟨S, ⟨_, hS⟩, rfl⟩ | ⟨p, _, S, ⟨_, hS⟩, rfl⟩) | ⟨S, ⟨_, hS⟩, rfl⟩)
    · simpa using hS
    · exact hS
    · exact hS

private lemma trace_union_inter_right {T P S R : Finset α}
    (hdisj : Disjoint T P) (hST : S ⊆ T) (hRP : R ⊆ P) :
    (S ∪ R) ∩ P = R := by
  ext a
  simp only [mem_inter, mem_union]
  exact ⟨fun ⟨ha, haP⟩ ↦ ha.resolve_left (fun haS ↦ disjoint_left.mp hdisj (hST haS) haP),
    fun haR ↦ ⟨Or.inr haR, hRP haR⟩⟩

private lemma card_traceShift_eq_of_subset {T P : Finset α} (hdisj : Disjoint T P)
    {𝒳 : Finset (Finset α)} {R : Finset α}
    (h𝒳T : ∀ S ∈ 𝒳, S ⊆ T) (hRP : R ⊆ P) :
    #(traceShift 𝒳 R) = #𝒳 := by
  rw [traceShift_def, card_image_of_injOn]
  intro S₁ hS₁ S₂ hS₂ heq
  dsimp only at heq
  ext a
  constructor
  · intro ha
    have ha' : a ∈ S₂ ∪ R := heq ▸ mem_union_left R ha
    exact (mem_union.mp ha').resolve_right
      (fun haR ↦ disjoint_left.mp hdisj (h𝒳T S₁ hS₁ ha) (hRP haR))
  · intro ha
    have ha' : a ∈ S₁ ∪ R := heq.symm ▸ mem_union_left R ha
    exact (mem_union.mp ha').resolve_right
      (fun haR ↦ disjoint_left.mp hdisj (h𝒳T S₂ hS₂ ha) (hRP haR))

private lemma mem_traceLayerReconstruct_iff_of_subset {ℱ : Finset (Finset α)}
    {T P S R : Finset α} (hST : S ⊆ T)
    (hR : R = ∅ ∨ (∃ p ∈ P, R = P.erase p) ∨ R = P) :
    S ∪ R ∈ traceLayerReconstruct ℱ T P ↔ S ∪ R ∈ ℱ := by
  simp only [traceLayerReconstruct, mem_union, mem_biUnion, mem_traceShift_iff,
    mem_traceLayerZero_iff, mem_traceLayerAvoid_iff, mem_traceLayerFull_iff]
  constructor
  · rintro ((⟨S', ⟨_, hS'⟩, heq⟩ | ⟨p, _, S', ⟨_, hS'⟩, heq⟩) | ⟨S', ⟨_, hS'⟩, heq⟩)
    · rw [← heq]; simpa using hS'
    · rw [← heq]; exact hS'
    · rw [← heq]; exact hS'
  · intro hSR
    rcases hR with rfl | ⟨p, hpP, rfl⟩ | rfl
    · left; left; exact ⟨S, ⟨hST, by simpa using hSR⟩, rfl⟩
    · left; right; exact ⟨p, hpP, S, ⟨hST, hSR⟩, rfl⟩
    · right; exact ⟨S, ⟨hST, hSR⟩, rfl⟩

private lemma erase_union_eq_of_ne {P : Finset α} {p q : α} (hpq : p ≠ q) :
    P.erase p ∪ P.erase q = P := by
  ext a; simp only [mem_union, mem_erase]
  constructor
  · rintro (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ha
  · intro ha; by_cases hap : a = p
    · exact Or.inr ⟨hap ▸ hpq, ha⟩
    · exact Or.inl ⟨hap, ha⟩

private lemma traceLayerReconstruct_isUnionClosed_mp {ℱ : Finset (Finset α)} {T P : Finset α}
    (huc : (traceLayerReconstruct ℱ T P).IsUnionClosed) :
    familyJoin (traceLayerZero ℱ T) (traceLayerZero ℱ T) ⊆ traceLayerZero ℱ T ∧
      (∀ p ∈ P, familyJoin (traceLayerZero ℱ T) (traceLayerAvoid ℱ T P p) ⊆
        traceLayerAvoid ℱ T P p) ∧
      (∀ p ∈ P, familyJoin (traceLayerAvoid ℱ T P p) (traceLayerAvoid ℱ T P p) ⊆
        traceLayerAvoid ℱ T P p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        familyJoin (traceLayerAvoid ℱ T P p) (traceLayerAvoid ℱ T P q) ⊆
          traceLayerFull ℱ T P) ∧
      familyJoin (traceLayerZero ℱ T) (traceLayerFull ℱ T P) ⊆ traceLayerFull ℱ T P ∧
      (∀ p ∈ P, familyJoin (traceLayerAvoid ℱ T P p) (traceLayerFull ℱ T P) ⊆
        traceLayerFull ℱ T P) ∧
      familyJoin (traceLayerFull ℱ T P) (traceLayerFull ℱ T P) ⊆ traceLayerFull ℱ T P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerZero_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerZero_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ ∅) ∪ (Y ∪ ∅) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inl rfl)).mpr (by simpa using hXF))
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inl rfl)).mpr (by simpa using hYF))
    rw [union_empty, union_empty] at hmem
    exact mem_traceLayerZero_iff.mpr ⟨union_subset hXT hYT,
      by simpa using (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT)
        (Or.inl rfl)).mp (by simpa using hmem)⟩
  · intro p hpP Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerZero_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerAvoid_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ ∅) ∪ (Y ∪ P.erase p) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inl rfl)).mpr (by simpa using hXF))
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hYF)
    have heq : (X ∪ ∅) ∪ (Y ∪ P.erase p) = (X ∪ Y) ∪ P.erase p := by
      ext a; simp only [mem_union, notMem_empty, or_false]; tauto
    rw [heq] at hmem
    exact mem_traceLayerAvoid_iff.mpr ⟨union_subset hXT hYT,
      (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT)
        (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mp hmem⟩
  · intro p hpP Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerAvoid_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerAvoid_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ P.erase p) ∪ (Y ∪ P.erase p) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hXF)
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hYF)
    have heq : (X ∪ P.erase p) ∪ (Y ∪ P.erase p) = (X ∪ Y) ∪ P.erase p := by
      ext a; simp only [mem_union]; tauto
    rw [heq] at hmem
    exact mem_traceLayerAvoid_iff.mpr ⟨union_subset hXT hYT,
      (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT)
        (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mp hmem⟩
  · intro p hpP q hqP hpq Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerAvoid_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerAvoid_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ P.erase p) ∪ (Y ∪ P.erase q) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hXF)
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inr (Or.inl ⟨q, hqP, rfl⟩))).mpr hYF)
    have heq : (X ∪ P.erase p) ∪ (Y ∪ P.erase q) = (X ∪ Y) ∪ P := by
      have h1 : (X ∪ P.erase p) ∪ (Y ∪ P.erase q) = (X ∪ Y) ∪ (P.erase p ∪ P.erase q) := by
        ext a; simp only [mem_union]; tauto
      rw [h1, erase_union_eq_of_ne hpq]
    rw [heq] at hmem
    exact mem_traceLayerFull_iff.mpr ⟨union_subset hXT hYT,
      (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT) (Or.inr (Or.inr rfl))).mp
        hmem⟩
  · intro Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerZero_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerFull_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ ∅) ∪ (Y ∪ P) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inl rfl)).mpr (by simpa using hXF))
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inr (Or.inr rfl))).mpr hYF)
    have heq : (X ∪ ∅) ∪ (Y ∪ P) = (X ∪ Y) ∪ P := by
      ext a; simp only [mem_union, notMem_empty, or_false]; tauto
    rw [heq] at hmem
    exact mem_traceLayerFull_iff.mpr ⟨union_subset hXT hYT,
      (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT) (Or.inr (Or.inr rfl))).mp
        hmem⟩
  · intro p hpP Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerAvoid_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerFull_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ P.erase p) ∪ (Y ∪ P) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hXF)
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inr (Or.inr rfl))).mpr hYF)
    have heq : (X ∪ P.erase p) ∪ (Y ∪ P) = (X ∪ Y) ∪ P := by
      have herase_sub : P.erase p ∪ P = P := union_eq_right.mpr (erase_subset _ _)
      calc
        (X ∪ P.erase p) ∪ (Y ∪ P) = (X ∪ Y) ∪ (P.erase p ∪ P) := by
          ext a; simp only [mem_union]; tauto
        _ = (X ∪ Y) ∪ P := by rw [herase_sub]
    rw [heq] at hmem
    exact mem_traceLayerFull_iff.mpr ⟨union_subset hXT hYT,
      (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT) (Or.inr (Or.inr rfl))).mp
        hmem⟩
  · intro Z hZ
    rcases mem_familyJoin_iff.mp hZ with ⟨X, hX, Y, hY, rfl⟩
    rcases mem_traceLayerFull_iff.mp hX with ⟨hXT, hXF⟩
    rcases mem_traceLayerFull_iff.mp hY with ⟨hYT, hYF⟩
    have hmem : (X ∪ P) ∪ (Y ∪ P) ∈ traceLayerReconstruct ℱ T P :=
      huc.union_mem
        ((mem_traceLayerReconstruct_iff_of_subset hXT (Or.inr (Or.inr rfl))).mpr hXF)
        ((mem_traceLayerReconstruct_iff_of_subset hYT (Or.inr (Or.inr rfl))).mpr hYF)
    have heq : (X ∪ P) ∪ (Y ∪ P) = (X ∪ Y) ∪ P := by
      ext a; simp only [mem_union]; tauto
    rw [heq] at hmem
    exact mem_traceLayerFull_iff.mpr ⟨union_subset hXT hYT,
      (mem_traceLayerReconstruct_iff_of_subset (union_subset hXT hYT) (Or.inr (Or.inr rfl))).mp
        hmem⟩

private lemma traceLayerReconstruct_isUnionClosed_mpr {ℱ : Finset (Finset α)} {T P : Finset α}
    (hjoins :
      familyJoin (traceLayerZero ℱ T) (traceLayerZero ℱ T) ⊆ traceLayerZero ℱ T ∧
      (∀ p ∈ P, familyJoin (traceLayerZero ℱ T) (traceLayerAvoid ℱ T P p) ⊆
        traceLayerAvoid ℱ T P p) ∧
      (∀ p ∈ P, familyJoin (traceLayerAvoid ℱ T P p) (traceLayerAvoid ℱ T P p) ⊆
        traceLayerAvoid ℱ T P p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        familyJoin (traceLayerAvoid ℱ T P p) (traceLayerAvoid ℱ T P q) ⊆
          traceLayerFull ℱ T P) ∧
      familyJoin (traceLayerZero ℱ T) (traceLayerFull ℱ T P) ⊆ traceLayerFull ℱ T P ∧
      (∀ p ∈ P, familyJoin (traceLayerAvoid ℱ T P p) (traceLayerFull ℱ T P) ⊆
        traceLayerFull ℱ T P) ∧
      familyJoin (traceLayerFull ℱ T P) (traceLayerFull ℱ T P) ⊆ traceLayerFull ℱ T P) :
    (traceLayerReconstruct ℱ T P).IsUnionClosed := by
  rcases hjoins with ⟨hGG, hGH, hHH_same, hHH_diff, hGW, hHW, hWW⟩
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  have h_decomp : ∀ Z ∈ traceLayerReconstruct ℱ T P,
      ∃ S ⊆ T, ∃ R ⊆ P, Z = S ∪ R ∧
        ((R = ∅ ∧ S ∈ traceLayerZero ℱ T) ∨
          (∃ p ∈ P, R = P.erase p ∧ S ∈ traceLayerAvoid ℱ T P p) ∨
          (R = P ∧ S ∈ traceLayerFull ℱ T P)) := by
    intro Z hZ
    simp only [traceLayerReconstruct, mem_union, mem_biUnion, mem_traceShift_iff] at hZ
    rcases hZ with (⟨S, hS, rfl⟩ | ⟨p, hpP, S, hS, rfl⟩) | ⟨S, hS, rfl⟩
    · exact ⟨S, (mem_traceLayerZero_iff.mp hS).1, ∅, empty_subset _, rfl, Or.inl ⟨rfl, hS⟩⟩
    · exact ⟨S, (mem_traceLayerAvoid_iff.mp hS).1, P.erase p, erase_subset _ _, rfl,
        Or.inr (Or.inl ⟨p, hpP, rfl, hS⟩)⟩
    · exact ⟨S, (mem_traceLayerFull_iff.mp hS).1, P, Subset.rfl, rfl,
        Or.inr (Or.inr ⟨rfl, hS⟩)⟩
  obtain ⟨S₁, hS₁T, R₁, _hR₁P, rfl, hcase1⟩ := h_decomp A hA
  obtain ⟨S₂, hS₂T, R₂, _hR₂P, rfl, hcase2⟩ := h_decomp B hB
  have hunion_eq : (S₁ ∪ R₁) ∪ (S₂ ∪ R₂) = (S₁ ∪ S₂) ∪ (R₁ ∪ R₂) := by
    ext a; simp only [mem_union]; tauto
  rw [hunion_eq]
  have hST : S₁ ∪ S₂ ⊆ T := union_subset hS₁T hS₂T
  rcases hcase1 with ⟨rfl, h1⟩ | ⟨p, hpP, rfl, h1⟩ | ⟨hR₁eq, h1⟩ <;>
    rcases hcase2 with ⟨rfl, h2⟩ | ⟨q, hqP, rfl, h2⟩ | ⟨hR₂eq, h2⟩
  · rw [union_empty]
    have hmem := mem_traceLayerZero_iff.mp (hGG (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
    simpa using
      (mem_traceLayerReconstruct_iff_of_subset hST (Or.inl rfl)).mpr (by simpa using hmem.2)
  · rw [empty_union]
    have hmem := mem_traceLayerAvoid_iff.mp
      (hGH q hqP (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST
      (Or.inr (Or.inl ⟨q, hqP, rfl⟩))).mpr hmem.2
  · rw [hR₂eq, empty_union]
    have hmem := mem_traceLayerFull_iff.mp (hGW (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST (Or.inr (Or.inr rfl))).mpr hmem.2
  · rw [union_empty]
    have hmem := mem_traceLayerAvoid_iff.mp
      (hGH p hpP (mem_familyJoin_iff.mpr ⟨S₂, h2, S₁, h1, union_comm S₂ S₁⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST
      (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hmem.2
  · by_cases hpq : p = q
    · subst hpq
      rw [union_self]
      have hmem := mem_traceLayerAvoid_iff.mp
        (hHH_same p hpP (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
      exact (mem_traceLayerReconstruct_iff_of_subset hST
        (Or.inr (Or.inl ⟨p, hpP, rfl⟩))).mpr hmem.2
    · rw [erase_union_eq_of_ne hpq]
      have hmem := mem_traceLayerFull_iff.mp
        (hHH_diff p hpP q hqP hpq (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
      exact (mem_traceLayerReconstruct_iff_of_subset hST (Or.inr (Or.inr rfl))).mpr hmem.2
  · have herase_sub : P.erase p ∪ P = P := union_eq_right.mpr (erase_subset _ _)
    rw [hR₂eq, herase_sub]
    have hmem := mem_traceLayerFull_iff.mp
      (hHW p hpP (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST (Or.inr (Or.inr rfl))).mpr hmem.2
  · rw [hR₁eq, union_empty]
    have hmem := mem_traceLayerFull_iff.mp
      (hGW (mem_familyJoin_iff.mpr ⟨S₂, h2, S₁, h1, union_comm S₂ S₁⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST (Or.inr (Or.inr rfl))).mpr hmem.2
  · have herase_sub : P ∪ P.erase q = P := union_eq_left.mpr (erase_subset _ _)
    rw [hR₁eq, herase_sub]
    have hmem := mem_traceLayerFull_iff.mp
      (hHW q hqP (mem_familyJoin_iff.mpr ⟨S₂, h2, S₁, h1, union_comm S₂ S₁⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST (Or.inr (Or.inr rfl))).mpr hmem.2
  · rw [hR₁eq, hR₂eq, union_self]
    have hmem := mem_traceLayerFull_iff.mp (hWW (mem_familyJoin_iff.mpr ⟨S₁, h1, S₂, h2, rfl⟩))
    exact (mem_traceLayerReconstruct_iff_of_subset hST (Or.inr (Or.inr rfl))).mpr hmem.2

/-- **Tracewise union-closure characterization**: the reconstructed three-layer family over
`T, P` is union-closed if and only if the seven layer-join inclusions hold. -/
theorem traceLayerReconstruct_isUnionClosed_iff {ℱ : Finset (Finset α)} {T P : Finset α} :
    (traceLayerReconstruct ℱ T P).IsUnionClosed ↔
      familyJoin (traceLayerZero ℱ T) (traceLayerZero ℱ T) ⊆ traceLayerZero ℱ T ∧
      (∀ p ∈ P, familyJoin (traceLayerZero ℱ T) (traceLayerAvoid ℱ T P p) ⊆
        traceLayerAvoid ℱ T P p) ∧
      (∀ p ∈ P, familyJoin (traceLayerAvoid ℱ T P p) (traceLayerAvoid ℱ T P p) ⊆
        traceLayerAvoid ℱ T P p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        familyJoin (traceLayerAvoid ℱ T P p) (traceLayerAvoid ℱ T P q) ⊆
          traceLayerFull ℱ T P) ∧
      familyJoin (traceLayerZero ℱ T) (traceLayerFull ℱ T P) ⊆ traceLayerFull ℱ T P ∧
      (∀ p ∈ P, familyJoin (traceLayerAvoid ℱ T P p) (traceLayerFull ℱ T P) ⊆
        traceLayerFull ℱ T P) ∧
      familyJoin (traceLayerFull ℱ T P) (traceLayerFull ℱ T P) ⊆ traceLayerFull ℱ T P :=
  ⟨traceLayerReconstruct_isUnionClosed_mp, traceLayerReconstruct_isUnionClosed_mpr⟩

/-- **Membership of `T_{xy}` in every layer**: `T ∈ 𝒢 ∩ (⋂_{p ∈ P} ℋ_p) ∩ 𝒲`,
and in particular `|𝒲| ≥ 1`. -/
theorem IsMinimalCounterexample.doubleAvoidTop_mem_traceLayers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    T ∈ traceLayerZero ℱ T ∧
      (∀ p ∈ P, T ∈ traceLayerAvoid ℱ T P p) ∧
      T ∈ traceLayerFull ℱ T P ∧
      1 ≤ #(traceLayerFull ℱ T P) := by
  intro T P
  have hTmem : T ∈ ℱ := doubleAvoidFiber_subset ℱ x y (hmin.doubleAvoidTop_mem hx hy hxy)
  have hT0 : T ∈ traceLayerZero ℱ T := mem_traceLayerZero_iff.mpr ⟨Subset.rfl, hTmem⟩
  have hTP : ∀ p ∈ P, T ∈ traceLayerAvoid ℱ T P p := by
    intro p hpP
    rw [mem_traceLayerAvoid_iff]
    refine ⟨Subset.rfl, ?_⟩
    have hCp := hmin.maxAvoiding_eq_sdiff_singleton_of_mem_nonfullMissingSet hx hy hxy hnonfull hpP
    have hCpmem : maxAvoiding ℱ p ∈ ℱ := hmin.maxAvoiding_mem p
    have heq : T ∪ P.erase p = maxAvoiding ℱ p := by
      rw [hCp, ← doubleAvoidTop_union_nonfullMissingSet ℱ x y]
      ext a
      simp only [mem_union, mem_erase, mem_sdiff, mem_singleton]
      constructor
      · rintro (haT | ⟨hap, haP⟩)
        · exact ⟨Or.inl haT, fun hap ↦ (mem_nonfullMissingSet_iff.mp hpP).2 (hap ▸ haT)⟩
        · exact ⟨Or.inr haP, hap⟩
      · rintro ⟨haT | haP, hap⟩
        · exact Or.inl haT
        · exact Or.inr ⟨hap, haP⟩
    rw [heq]
    exact hCpmem
  have hTW : T ∈ traceLayerFull ℱ T P := by
    rw [mem_traceLayerFull_iff]
    refine ⟨Subset.rfl, ?_⟩
    rw [doubleAvoidTop_union_nonfullMissingSet]
    exact hmin.isUnionClosed.biUnion_self_mem hmin.nonempty
  exact ⟨hT0, hTP, hTW, card_pos.mpr ⟨T, hTW⟩⟩

/-- Disjointness of the three trace layers when `Disjoint T P` and `3 ≤ #P`. -/
private lemma card_traceLayerReconstruct_eq (ℱ : Finset (Finset α)) {T P : Finset α}
    (hdisj : Disjoint T P) (hP3 : 3 ≤ #P) :
    #(traceLayerReconstruct ℱ T P) =
      #(traceLayerZero ℱ T) + (∑ p ∈ P, #(traceLayerAvoid ℱ T P p)) + #(traceLayerFull ℱ T P) := by
  have h0_card : #(traceShift (traceLayerZero ℱ T) ∅) = #(traceLayerZero ℱ T) :=
    card_traceShift_eq_of_subset hdisj (fun _ hS ↦ (mem_traceLayerZero_iff.mp hS).1)
      (empty_subset _)
  have hW_card : #(traceShift (traceLayerFull ℱ T P) P) = #(traceLayerFull ℱ T P) :=
    card_traceShift_eq_of_subset hdisj (fun _ hS ↦ (mem_traceLayerFull_iff.mp hS).1) Subset.rfl
  have hp_card : ∀ p ∈ P,
      #(traceShift (traceLayerAvoid ℱ T P p) (P.erase p)) = #(traceLayerAvoid ℱ T P p) :=
    fun p _ ↦ card_traceShift_eq_of_subset hdisj
      (fun _ hS ↦ (mem_traceLayerAvoid_iff.mp hS).1) (erase_subset _ _)
  have hp_disj : (P : Set α).PairwiseDisjoint
      (fun p ↦ traceShift (traceLayerAvoid ℱ T P p) (P.erase p)) := by
    intro p _hpP q hqP hpq
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro Z hZp hZq
    rcases mem_traceShift_iff.mp hZp with ⟨S₁, hS₁, rfl⟩
    rcases mem_traceShift_iff.mp hZq with ⟨S₂, hS₂, heq⟩
    have ht1 := trace_union_inter_right hdisj
      (mem_traceLayerAvoid_iff.mp hS₁).1 (erase_subset p P)
    have ht2 := trace_union_inter_right hdisj
      (mem_traceLayerAvoid_iff.mp hS₂).1 (erase_subset q P)
    rw [heq, ht1] at ht2
    have hq_mem : q ∈ P.erase p := mem_erase.mpr ⟨hpq.symm, hqP⟩
    rw [ht2] at hq_mem
    exact notMem_erase q P hq_mem
  have hbi_card : #(P.biUnion (fun p ↦ traceShift (traceLayerAvoid ℱ T P p) (P.erase p))) =
      ∑ p ∈ P, #(traceLayerAvoid ℱ T P p) := by
    rw [card_biUnion hp_disj]
    exact sum_congr rfl hp_card
  have hdisj_0_mid : Disjoint (traceShift (traceLayerZero ℱ T) ∅)
      (P.biUnion (fun p ↦ traceShift (traceLayerAvoid ℱ T P p) (P.erase p))) := by
    rw [disjoint_left]
    intro Z hZ0 hZm
    rcases mem_traceShift_iff.mp hZ0 with ⟨S₁, hS₁, rfl⟩
    rcases mem_biUnion.mp hZm with ⟨p, hpP, hZp⟩
    rcases mem_traceShift_iff.mp hZp with ⟨S₂, hS₂, heq⟩
    have ht1 := trace_union_inter_right hdisj (mem_traceLayerZero_iff.mp hS₁).1 (empty_subset P)
    have ht2 := trace_union_inter_right hdisj
      (mem_traceLayerAvoid_iff.mp hS₂).1 (erase_subset p P)
    rw [heq, ht1] at ht2
    have hcard_erase : #(P.erase p) = #P - 1 := card_erase_of_mem hpP
    have hcard0 : #(P.erase p) = 0 := by rw [← ht2]; simp
    omega
  have hdisj_0mid_W : Disjoint
      (traceShift (traceLayerZero ℱ T) ∅ ∪
        P.biUnion (fun p ↦ traceShift (traceLayerAvoid ℱ T P p) (P.erase p)))
      (traceShift (traceLayerFull ℱ T P) P) := by
    rw [disjoint_left]
    intro Z hZ0m hZW
    rcases mem_traceShift_iff.mp hZW with ⟨S₂, hS₂, rfl⟩
    have htW := trace_union_inter_right hdisj (mem_traceLayerFull_iff.mp hS₂).1 Subset.rfl
    rcases mem_union.mp hZ0m with hZ0 | hZm
    · rcases mem_traceShift_iff.mp hZ0 with ⟨S₁, hS₁, heq⟩
      have ht0 := trace_union_inter_right hdisj (mem_traceLayerZero_iff.mp hS₁).1 (empty_subset P)
      rw [heq, htW] at ht0
      have hP0 : #P = 0 := by rw [ht0]; simp
      omega
    · rcases mem_biUnion.mp hZm with ⟨p, hpP, hZp⟩
      rcases mem_traceShift_iff.mp hZp with ⟨S₁, hS₁, heq⟩
      have ht1 := trace_union_inter_right hdisj
        (mem_traceLayerAvoid_iff.mp hS₁).1 (erase_subset p P)
      rw [heq, htW] at ht1
      have hp_mem : p ∈ P.erase p := ht1 ▸ hpP
      exact notMem_erase p P hp_mem
  rw [traceLayerReconstruct, card_union_of_disjoint hdisj_0mid_W,
    card_union_of_disjoint hdisj_0_mid, h0_card, hbi_card, hW_card]

/-- **Layer counting identities**:
`2t = g + ∑_{p ∈ P} h_p + w`, `h_p = t - g + δ_p`,
`w + (k - 2)t + ∑_{p ∈ P} δ_p = (k - 1)g`, and
`(k - 1)g ≥ (k - 2)t + 1 + ∑_{p ∈ P} δ_p ≥ (k - 2)t + 1`. -/
theorem IsMinimalCounterexample.two_mul_half_eq_sum_traceLayers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    let t := #ℱ / 2
    let g := #(traceLayerZero ℱ T)
    let w := #(traceLayerFull ℱ T P)
    2 * t = g + (∑ p ∈ P, #(traceLayerAvoid ℱ T P p)) + w ∧
      (∀ p ∈ P, #(traceLayerAvoid ℱ T P p) = t - g + deficit ℱ p) ∧
      w + (#P - 2) * t + (∑ p ∈ P, deficit ℱ p) = (#P - 1) * g ∧
      (#P - 2) * t + 1 + (∑ p ∈ P, deficit ℱ p) ≤ (#P - 1) * g ∧
      (#P - 2) * t + 1 ≤ (#P - 1) * g := by
  intro T P t g w
  have hP3 : 3 ≤ #P := three_le_card_nonfullMissingSet hx hy hxy hnonfull
  have hdisj : Disjoint T P := disjoint_doubleAvoidTop_nonfullMissingSet ℱ x y
  have hreconstruct := hmin.eq_traceLayerReconstruct hx hy hxy hnonfull
  have htot : 2 * t = g + (∑ p ∈ P, #(traceLayerAvoid ℱ T P p)) + w := by
    have hcard := hmin.card_eq_two_mul_half
    have hrc := card_traceLayerReconstruct_eq ℱ hdisj hP3
    rw [← hreconstruct] at hrc
    omega
  have hg_le_t : g ≤ t := by
    have hgx : g = pairAvoidCount ℱ x y := traceLayerZero_card_eq_pairAvoidCount ℱ x y
    have hfx : ℱ.memberFreq x = t :=
      (mem_criticalSet_iff_of_card_eq_two_mul hmin.card_eq_two_mul_half
        (by have := hmin.two_le_half_card; omega)).mp hx
    have hsum_xy := pairMixedCount_add_pairAvoidCount ℱ hx hy
    omega
  have hhp : ∀ p ∈ P, #(traceLayerAvoid ℱ T P p) = t - g + deficit ℱ p := by
    intro p hpP
    have hp_not_T : p ∉ T := fun hpT ↦ disjoint_left.mp hdisj hpT hpP
    have havoid_eq : avoidSlice ℱ p =
        traceShift (traceLayerZero ℱ T) ∅ ∪
          traceShift (traceLayerAvoid ℱ T P p) (P.erase p) := by
      nth_rw 1 [hreconstruct]
      ext F
      simp only [mem_avoidSlice_iff, traceLayerReconstruct, mem_union, mem_biUnion,
        mem_traceShift_iff]
      constructor
      · rintro ⟨((⟨S, hS, rfl⟩ | ⟨q, _hqP, S, hS, rfl⟩) | ⟨S, hS, rfl⟩), hpF⟩
        · exact Or.inl ⟨S, hS, rfl⟩
        · have hpq : p = q := by
            by_contra hpq
            exact hpF (mem_union_right _ (mem_erase.mpr ⟨hpq, hpP⟩))
          subst hpq
          exact Or.inr ⟨S, hS, rfl⟩
        · exact absurd (mem_union_right _ hpP) hpF
      · rintro (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩)
        · have hST := (mem_traceLayerZero_iff.mp hS).1
          exact ⟨Or.inl (Or.inl ⟨S, hS, rfl⟩), fun hpS ↦
            (mem_union.mp hpS).elim (fun h ↦ hp_not_T (hST h)) (notMem_empty p)⟩
        · have hST := (mem_traceLayerAvoid_iff.mp hS).1
          exact ⟨Or.inl (Or.inr ⟨p, hpP, S, hS, rfl⟩), fun hpS ↦
            (mem_union.mp hpS).elim (fun h ↦ hp_not_T (hST h)) (notMem_erase p P)⟩
    have hdisj_0p : Disjoint (traceShift (traceLayerZero ℱ T) ∅)
        (traceShift (traceLayerAvoid ℱ T P p) (P.erase p)) := by
      rw [disjoint_left]; intro Z hZ0 hZp
      rcases mem_traceShift_iff.mp hZ0 with ⟨S₁, hS₁, rfl⟩
      rcases mem_traceShift_iff.mp hZp with ⟨S₂, hS₂, heq⟩
      have ht1 := trace_union_inter_right hdisj
        (mem_traceLayerZero_iff.mp hS₁).1 (empty_subset P)
      have ht2 := trace_union_inter_right hdisj
        (mem_traceLayerAvoid_iff.mp hS₂).1 (erase_subset p P)
      rw [heq, ht1] at ht2
      have hcard_erase : #(P.erase p) = #P - 1 := card_erase_of_mem hpP
      have hcard0 : #(P.erase p) = 0 := by rw [← ht2]; simp
      omega
    have h0_card : #(traceShift (traceLayerZero ℱ T) ∅) = g :=
      card_traceShift_eq_of_subset hdisj
        (fun _ hS ↦ (mem_traceLayerZero_iff.mp hS).1) (empty_subset _)
    have hp_card : #(traceShift (traceLayerAvoid ℱ T P p) (P.erase p)) =
        #(traceLayerAvoid ℱ T P p) :=
      card_traceShift_eq_of_subset hdisj
        (fun _ hS ↦ (mem_traceLayerAvoid_iff.mp hS).1) (erase_subset _ _)
    have havoid_card : #(avoidSlice ℱ p) = g + #(traceLayerAvoid ℱ T P p) := by
      rw [havoid_eq, card_union_of_disjoint hdisj_0p, h0_card, hp_card]
    have hsum_fp := memberFreq_add_card_avoidSlice ℱ p
    have hcard := hmin.card_eq_two_mul_half
    have hdef := deficit_eq_of_card_eq_two_mul hcard p
    have hfp_le := hmin.memberFreq_le_half_card p
    omega
  have hw_exact : w + (#P - 2) * t + (∑ p ∈ P, deficit ℱ p) = (#P - 1) * g := by
    have hsum_hp : ∑ p ∈ P, #(traceLayerAvoid ℱ T P p) =
        ∑ p ∈ P, (t - g + deficit ℱ p) := sum_congr rfl hhp
    have hsum_split : ∑ p ∈ P, (t - g + deficit ℱ p) =
        #P * (t - g) + ∑ p ∈ P, deficit ℱ p := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
    have hmul_sub : #P * (t - g) + #P * g = #P * t := by
      rw [← mul_add, Nat.sub_add_cancel hg_le_t]
    have hk1 : (#P - 1) * g + g = #P * g := by
      obtain ⟨k₁, hk₁⟩ : ∃ k₁, #P = k₁ + 1 := ⟨#P - 1, by omega⟩
      rw [hk₁, Nat.add_sub_cancel]
      ring
    have hk2 : (#P - 2) * t + 2 * t = #P * t := by
      obtain ⟨k₂, hk₂⟩ : ∃ k₂, #P = k₂ + 2 := ⟨#P - 2, by omega⟩
      rw [hk₂, Nat.add_sub_cancel]
      ring
    rw [hsum_hp, hsum_split] at htot
    omega
  have hw_pos : 1 ≤ w := (hmin.doubleAvoidTop_mem_traceLayers hx hy hxy hnonfull).2.2.2
  exact ⟨htot, hhp, hw_exact, by omega, by omega⟩

/-- **Single-omission layer cardinality**: `h_p = t - g + δ_p` for every `p ∈ P`. -/
theorem IsMinimalCounterexample.card_traceLayerAvoid_eq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hp : p ∈ nonfullMissingSet ℱ x y) :
    #(traceLayerAvoid ℱ (doubleAvoidTop ℱ x y) (nonfullMissingSet ℱ x y) p) =
      #ℱ / 2 - #(traceLayerZero ℱ (doubleAvoidTop ℱ x y)) + deficit ℱ p :=
  (hmin.two_mul_half_eq_sum_traceLayers hx hy hxy hnonfull).2.1 p hp

/-- **Full-trace layer cardinality**: `w = (k - 1) * g - (k - 2) * t - ∑_{p ∈ P} δ_p`. -/
theorem IsMinimalCounterexample.card_traceLayerFull_eq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    #(traceLayerFull ℱ T P) =
      (#P - 1) * #(traceLayerZero ℱ T) - (#P - 2) * (#ℱ / 2) - ∑ p ∈ P, deficit ℱ p := by
  have hw := (hmin.two_mul_half_eq_sum_traceLayers hx hy hxy hnonfull).2.2.1
  dsimp only at hw ⊢
  omega

/-- **Zero-layer lower bound**:
`(k - 1) * g ≥ (k - 2) * t + 1 + ∑_{p ∈ P} δ_p ≥ (k - 2) * t + 1`. -/
theorem IsMinimalCounterexample.card_traceLayerFull_lower {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y}) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    (#P - 2) * (#ℱ / 2) + 1 + ∑ p ∈ P, deficit ℱ p ≤ (#P - 1) * #(traceLayerZero ℱ T) ∧
      (#P - 2) * (#ℱ / 2) + 1 ≤ (#P - 1) * #(traceLayerZero ℱ T) :=
  (hmin.two_mul_half_eq_sum_traceLayers hx hy hxy hnonfull).2.2.2

end TraceNormalForm

end Papers.arxiv_2608_25147
