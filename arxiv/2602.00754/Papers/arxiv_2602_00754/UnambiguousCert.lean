module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Manaswi
   Paraashar, and Nitin Saurabh, "Hardness Condensation for Decision Tree Measures by Restrictions",
   arXiv:2602.00754v1, https://arxiv.org/abs/2602.00754v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00754.Measures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unambiguous Certificate Complexity (`defi:uc`, `fact:uc-d-relation`, `lem:fbs-ucmin`)

This module formalizes unambiguous certificate complexity (`UC_0`, `UC_1`, `UC`, `UC_min`) from
Section 2 (`sec:prelims`) of arXiv:2602.00754v1 ("Hardness Condensation for Decision Tree Measures
by Restrictions"), together with its relationships to degree, decision tree complexity, certificate
complexity, and fractional block sensitivity, as well as restriction monotonicity.

## Main definitions

* `Papers.arxiv_2602_00754.IsUnambiguousCertCover`: unambiguous collection of `b`-certificates.
* `Papers.arxiv_2602_00754.unambiguousCertComplexityFor`: one-sided `UC_b(f)`.
* `Papers.arxiv_2602_00754.unambiguousCertComplexity`: two-sided `UC(f) = max(UC_0(f), UC_1(f))`.
* `Papers.arxiv_2602_00754.unambiguousCertComplexityMin`: `UC_min(f) = min(UC_0(f), UC_1(f))`.

## Main results

* `Papers.arxiv_2602_00754.uc_degree_decisionTree_relations`:
  `deg(f) ≤ UC_min(f) ≤ UC_1(f) ≤ UC(f) ≤ D(f)` and `bs(f) ≤ C(f) ≤ UC(f)`
  (`fact:uc-d-relation`).
* `Papers.arxiv_2602_00754.fractionalBlockSensitivity_le_two_mul_ucMin_sub_one`:
  `fbs(f) ≤ 2 UC_min(f) - 1` for nonconstant `f` (`lem:fbs-ucmin`).
* `Papers.arxiv_2602_00754.unambiguousCertComplexity_comp_fill_le` and
  `Papers.arxiv_2602_00754.unambiguousCertComplexityMin_comp_fill_le`: restriction monotonicity.
-/

public section

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

variable {n : ℕ}

/-- A collection `U` of partial assignments forms an unambiguous collection of `b`-certificates
for `f` (`defi:uc`). -/
def IsUnambiguousCertCover (f : BooleanFunction n) (b : Bool)
    (U : Finset (PartialAssignment n)) : Prop :=
  (∀ p ∈ U, Forces f p b) ∧
    (∀ x : BitString n, f x = b → ∃ p ∈ U, Agrees p x) ∧
    (∀ p ∈ U, ∀ q ∈ U, (∃ x : BitString n, Agrees p x ∧ Agrees q x) → p = q)

/-- Every Boolean function admits a trivial unambiguous `b`-certificate cover of max size `≤ n`
consisting of all full `b`-inputs. -/
theorem exists_isUnambiguousCertCover (f : BooleanFunction n) (b : Bool) :
    ∃ U : Finset (PartialAssignment n), IsUnambiguousCertCover f b U ∧ U.sup size ≤ n := by
  classical
  let U : Finset (PartialAssignment n) :=
    (univ.filter (fun x : BitString n ↦ f x = b)).image ofBitString
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    intro y hy
    rw [agrees_ofBitString_iff.mp hy]
    exact (mem_filter.mp hx).2
  · intro x hx
    exact ⟨ofBitString x, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, rfl⟩,
      agrees_ofBitString_iff.mpr rfl⟩
  · intro p hp q hq ⟨x, hpx, hqx⟩
    obtain ⟨xp, -, rfl⟩ := mem_image.mp hp
    obtain ⟨xq, -, rfl⟩ := mem_image.mp hq
    rw [agrees_ofBitString_iff] at hpx hqx
    rw [← hpx, ← hqx]
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨x, -, rfl⟩ := mem_image.mp hp
    exact (size_ofBitString x).le

/-- One-sided unambiguous certificate complexity `UC_b(f)` (`defi:uc`). -/
noncomputable def unambiguousCertComplexityFor (f : BooleanFunction n) (b : Bool) : ℕ :=
  sInf { d : ℕ | ∃ U : Finset (PartialAssignment n),
    IsUnambiguousCertCover f b U ∧ U.sup size ≤ d }

/-- Unambiguous certificate complexity `UC(f) = max(UC₀(f), UC₁(f))` (`defi:uc`). -/
noncomputable def unambiguousCertComplexity (f : BooleanFunction n) : ℕ :=
  max (unambiguousCertComplexityFor f false) (unambiguousCertComplexityFor f true)

/-- One-sided minimum unambiguous certificate complexity `UC_min(f) = min(UC₀(f), UC₁(f))`
(`defi:uc`). -/
noncomputable def unambiguousCertComplexityMin (f : BooleanFunction n) : ℕ :=
  min (unambiguousCertComplexityFor f false) (unambiguousCertComplexityFor f true)

/-- Upper-bound rule for `UC_b(f)`. -/
theorem unambiguousCertComplexityFor_le {f : BooleanFunction n} {b : Bool}
    {U : Finset (PartialAssignment n)} (hU : IsUnambiguousCertCover f b U) :
    unambiguousCertComplexityFor f b ≤ U.sup size :=
  Nat.sInf_le ⟨U, hU, le_rfl⟩

/-- `UC_b(f)` is attained by some unambiguous `b`-certificate cover. -/
theorem exists_isUnambiguousCertCover_eq (f : BooleanFunction n) (b : Bool) :
    ∃ U : Finset (PartialAssignment n),
      IsUnambiguousCertCover f b U ∧ U.sup size ≤ unambiguousCertComplexityFor f b := by
  obtain ⟨U₀, hU₀, hle₀⟩ := exists_isUnambiguousCertCover f b
  exact Nat.sInf_mem (s := { d : ℕ | ∃ U : Finset (PartialAssignment n),
    IsUnambiguousCertCover f b U ∧ U.sup size ≤ d }) ⟨n, U₀, hU₀, hle₀⟩

/-- `UC_b(f) ≤ n`. -/
theorem unambiguousCertComplexityFor_le_card (f : BooleanFunction n) (b : Bool) :
    unambiguousCertComplexityFor f b ≤ n := by
  obtain ⟨U, hU, hle⟩ := exists_isUnambiguousCertCover f b
  exact (unambiguousCertComplexityFor_le hU).trans hle

/-- `UC(f) ≤ n`. -/
theorem unambiguousCertComplexity_le_card (f : BooleanFunction n) :
    unambiguousCertComplexity f ≤ n :=
  max_le (unambiguousCertComplexityFor_le_card f false)
    (unambiguousCertComplexityFor_le_card f true)

/-- `UC_min(f) ≤ n`. -/
theorem unambiguousCertComplexityMin_le_card (f : BooleanFunction n) :
    unambiguousCertComplexityMin f ≤ n :=
  (min_le_left _ _).trans (unambiguousCertComplexityFor_le_card f false)

/-- `UC_b(!f) = UC_{!b}(f)`. -/
theorem unambiguousCertComplexityFor_not (f : BooleanFunction n) (b : Bool) :
    unambiguousCertComplexityFor (fun x ↦ !f x) b = unambiguousCertComplexityFor f (!b) := by
  have hiff (U : Finset (PartialAssignment n)) :
      IsUnambiguousCertCover (fun x ↦ !f x) b U ↔ IsUnambiguousCertCover f (!b) U := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, h3⟩
    · intro p hp x hx
      have := h1 p hp x hx
      simpa [Bool.not_eq_eq_eq_not] using this
    · intro x hx
      exact h2 x (by simpa [Bool.not_eq_eq_eq_not] using hx)
    · intro p hp x hx
      have := h1 p hp x hx
      simpa [Bool.not_eq_eq_eq_not] using this
    · intro x hx
      exact h2 x (by simpa [Bool.not_eq_eq_eq_not] using hx)
  exact congrArg sInf (Set.ext fun d ↦ exists_congr fun U ↦ and_congr_left' (hiff U))

/-- The indicator of agreement with a partial assignment `p` has degree at most `size p`. -/
private theorem agrees_indicator_mem_lowDegree (p : PartialAssignment n) :
    (fun x : BitString n ↦ if Agrees p x then (1 : ℝ) else 0) ∈
      lowDegree ℝ (Fin n) (size p) := by
  have hfun :
      (fun x : BitString n ↦ if Agrees p x then (1 : ℝ) else 0) =
        ∏ i ∈ QueryComplexity.support p,
          fun x : BitString n ↦ if p i = some true then bitVal ℝ (x i)
            else 1 - bitVal ℝ (x i) := by
    funext x
    rw [Finset.prod_apply]
    by_cases hA : Agrees p x
    · simp only [hA, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i hi ↦ ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (QueryComplexity.mem_support.mp hi)
      have hxi : x i = b := hA i b hb
      cases b <;> simp [hb, hxi]
    · simp only [hA, ↓reduceIte]
      symm
      simp only [Agrees, not_forall] at hA
      obtain ⟨i, b, hb, hne⟩ := hA
      refine Finset.prod_eq_zero (QueryComplexity.mem_support.mpr (by rw [hb]; rfl)) ?_
      cases b <;> cases hxi : x i <;> simp [hb, hxi] at hne ⊢
  rw [hfun]
  have hprod := prod_mem_lowDegree (R := ℝ) (ι := Fin n) (QueryComplexity.support p) (a := 1)
    (f := fun i x ↦ if p i = some true then bitVal ℝ (x i) else 1 - bitVal ℝ (x i))
    fun i _ ↦ by
      split_ifs
      · exact bitVal_mem_lowDegree i
      · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
  simpa only [mul_one, size] using hprod

/-- `deg(f) ≤ UC_b(f)` for each `b ∈ {false, true}`. -/
theorem degree_le_unambiguousCertComplexityFor (f : BooleanFunction n) (b : Bool) :
    degree f ≤ unambiguousCertComplexityFor f b := by
  obtain ⟨U, hU, hUle⟩ := exists_isUnambiguousCertCover_eq f b
  have hind :
      (fun x : BitString n ↦ if f x = b then (1 : ℝ) else 0) =
        ∑ p ∈ U, fun x : BitString n ↦ if Agrees p x then (1 : ℝ) else 0 := by
    funext x
    rw [Finset.sum_apply]
    by_cases hfx : f x = b
    · simp only [hfx, ↓reduceIte]
      obtain ⟨p₀, hp₀, hAp₀⟩ := hU.2.1 x hfx
      rw [Finset.sum_eq_single p₀]
      · simp [hAp₀]
      · intro q hq hne
        have hnot : ¬ Agrees q x := fun hAq ↦ hne (hU.2.2 q hq p₀ hp₀ ⟨x, hAq, hAp₀⟩)
        simp only [hnot, ↓reduceIte]
      · intro hnot
        exact absurd hp₀ hnot
    · simp only [hfx, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p hp ↦ by
        have hnot : ¬ Agrees p x := fun hAp ↦ hfx (hU.1 p hp x hAp)
        simp only [hnot, ↓reduceIte]
  have hmem :
      (fun x : BitString n ↦ if f x = b then (1 : ℝ) else 0) ∈
        lowDegree ℝ (Fin n) (U.sup size) := by
    rw [hind]
    exact sum_mem_lowDegree U fun p hp ↦
      lowDegree_mono (Finset.le_sup hp) (agrees_indicator_mem_lowDegree p)
  have hdeg : degree f ≤ U.sup size := by
    rw [degree_le_iff_mem_lowDegree]
    cases b with
    | true =>
      convert hmem using 1
      funext x
      cases hfx : f x <;> simp
    | false =>
      have h1 := one_sub_mem_lowDegree hmem
      convert h1 using 1
      funext x
      cases hfx : f x <;> simp [hfx]
  exact hdeg.trans hUle

/-- `deg(f) ≤ UC_min(f)`. -/
theorem degree_le_unambiguousCertComplexityMin (f : BooleanFunction n) :
    degree f ≤ unambiguousCertComplexityMin f :=
  le_min (degree_le_unambiguousCertComplexityFor f false)
    (degree_le_unambiguousCertComplexityFor f true)

/-- `UC_b(f) ≤ D(f)` for each `b`. -/
theorem unambiguousCertComplexityFor_le_complexity (f : BooleanFunction n) (b : Bool) :
    unambiguousCertComplexityFor f b ≤ DecisionTree.complexity f := by
  classical
  obtain ⟨t, ht, htd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  let U : Finset (PartialAssignment n) :=
    (univ.filter fun x : BitString n ↦ f x = b).image fun x ↦
      QueryComplexity.restrict x (t.queries x)
  have hU : IsUnambiguousCertCover f b U := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      intro y hy
      rw [agrees_restrict_iff] at hy
      rw [← ht y, t.eval_eq_of_forall_mem_queries hy, ht x]
      exact (mem_filter.mp hx).2
    · intro x hx
      exact ⟨QueryComplexity.restrict x (t.queries x),
        mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, rfl⟩,
        agrees_restrict_iff.mpr fun _ _ ↦ rfl⟩
    · intro p hp q hq ⟨z, hpz, hqz⟩
      obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      obtain ⟨y, -, rfl⟩ := mem_image.mp hq
      rw [agrees_restrict_iff] at hpz hqz
      have hqx := t.queries_eq_of_forall_mem_queries hpz
      have hqy := t.queries_eq_of_forall_mem_queries hqz
      funext i
      rw [QueryComplexity.restrict, QueryComplexity.restrict, ← hqx, ← hqy]
      by_cases hi : i ∈ t.queries z
      · simp only [hi, ↓reduceIte]
        exact congrArg some ((hpz i (hqx ▸ hi)).symm.trans (hqz i (hqy ▸ hi)))
      · simp [hi]
  have hsup : U.sup size ≤ t.depth := by
    refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨x, -, rfl⟩ := mem_image.mp hp
    rw [size, support_restrict]
    exact t.card_queries_le_depth x
  exact (unambiguousCertComplexityFor_le hU).trans (hsup.trans htd.le)

/-- `UC(f) ≤ D(f)`. -/
theorem unambiguousCertComplexity_le_complexity (f : BooleanFunction n) :
    unambiguousCertComplexity f ≤ DecisionTree.complexity f :=
  max_le (unambiguousCertComplexityFor_le_complexity f false)
    (unambiguousCertComplexityFor_le_complexity f true)

/-- `C_b(f) ≤ UC_b(f)`. -/
theorem certificateComplexityFor_le_unambiguousCertComplexityFor (f : BooleanFunction n)
    (b : Bool) :
    certificateComplexityFor f b ≤ unambiguousCertComplexityFor f b := by
  obtain ⟨U, hU, hUle⟩ := exists_isUnambiguousCertCover_eq f b
  refine (Finset.sup_le fun x hx ↦ ?_).trans hUle
  have hfx : f x = b := (mem_filter.mp hx).2
  obtain ⟨p, hpU, hAp⟩ := hU.2.1 x hfx
  have hcert : IsCertificate f x (QueryComplexity.support p) :=
    (forces_iff_isCertificate_support hAp).mp (hfx.symm ▸ hU.1 p hpU)
  exact (certificateComplexityAt_le hcert).trans (Finset.le_sup (f := size) hpU)

/-- `C(f) ≤ UC(f)`. -/
theorem certificateComplexity_le_unambiguousCertComplexity (f : BooleanFunction n) :
    certificateComplexity f ≤ unambiguousCertComplexity f := by
  refine Finset.sup_le fun x _ ↦ ?_
  cases hfx : f x with
  | false =>
    exact (certificateComplexityAt_le_certificateComplexityFor hfx).trans
      ((certificateComplexityFor_le_unambiguousCertComplexityFor f false).trans (le_max_left _ _))
  | true =>
    exact (certificateComplexityAt_le_certificateComplexityFor hfx).trans
      ((certificateComplexityFor_le_unambiguousCertComplexityFor f true).trans (le_max_right _ _))

/-- **Fact `fact:uc-d-relation`**:
`deg(f) ≤ UC_min(f) ≤ UC₁(f) ≤ UC(f) ≤ D(f)` and `bs(f) ≤ C(f) ≤ UC(f)`. -/
theorem uc_degree_decisionTree_relations (f : BooleanFunction n) :
    (degree f ≤ unambiguousCertComplexityMin f ∧
      unambiguousCertComplexityMin f ≤ unambiguousCertComplexityFor f true ∧
      unambiguousCertComplexityFor f true ≤ unambiguousCertComplexity f ∧
      unambiguousCertComplexity f ≤ DecisionTree.complexity f) ∧
    (blockSensitivity f ≤ certificateComplexity f ∧
      certificateComplexity f ≤ unambiguousCertComplexity f) :=
  ⟨⟨degree_le_unambiguousCertComplexityMin f,
    min_le_right _ _,
    le_max_right _ _,
    unambiguousCertComplexity_le_complexity f⟩,
   ⟨blockSensitivity_le_certificateComplexity f,
    certificateComplexity_le_unambiguousCertComplexity f⟩⟩

/-- Key double-counting bound from Ben-David–Hatami–Tal (ITCS 2017): at any `0`-input `x`,
`fbs(f, x) ≤ 2 UC₁(f) - 1` whenever `UC₁(f) ≥ 1`. -/
private theorem fractionalBlockSensitivityAt_le_two_mul_ucFor_sub_one
    (f : BooleanFunction n) (x : BitString n) (hx : f x = false)
    (hpos : 1 ≤ unambiguousCertComplexityFor f true) :
    fractionalBlockSensitivityAt f x ≤ 2 * (unambiguousCertComplexityFor f true : ℝ) - 1 := by
  classical
  obtain ⟨U, hU, hUle⟩ := exists_isUnambiguousCertCover_eq f true
  set k := unambiguousCertComplexityFor f true
  refine fractionalBlockSensitivityAt_le fun w hw ↦ ?_
  have hex_uniq (B : Block n) (hB : B ∈ sensitiveBlocks f x) :
      ∃ p ∈ U, Agrees p (flipBlock B x) := by
    have h1 : f (flipBlock B x) = true := by
      have hne : f (flipBlock B x) ≠ f x := mem_sensitiveBlocks.mp hB
      rw [hx] at hne
      exact Bool.eq_true_of_not_eq_false hne
    exact hU.2.1 (flipBlock B x) h1
  let z : PartialAssignment n → ℝ := fun p ↦
    ∑ B ∈ (sensitiveBlocks f x).filter (fun B ↦ Agrees p (flipBlock B x)), w B
  have hz_nonneg (p : PartialAssignment n) : 0 ≤ z p :=
    sum_nonneg fun B hB ↦ hw.nonneg (mem_filter.mp hB).1
  have hsum_z : ∑ p ∈ U, z p = ∑ B ∈ sensitiveBlocks f x, w B := by
    simp only [z, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B hB ↦ ?_
    obtain ⟨p₀, hp₀, hAp₀⟩ := hex_uniq B hB
    rw [Finset.sum_eq_single p₀]
    · simp [hAp₀]
    · intro q hq hne
      have hnot : ¬ Agrees q (flipBlock B x) := fun hAq ↦
        hne (hU.2.2 q hq p₀ hp₀ ⟨flipBlock B x, hAq, hAp₀⟩)
      simp only [hnot, ↓reduceIte]
    · intro hnot
      exact absurd hp₀ hnot
  let A (p : PartialAssignment n) : Finset (Fin n) :=
    (QueryComplexity.support p).filter fun i ↦ p i = some (!x i)
  let Z (p : PartialAssignment n) : Finset (Fin n) :=
    (QueryComplexity.support p).filter fun i ↦ p i = some (x i)
  have hAZ_card (p : PartialAssignment n) : #(A p) + #(Z p) = size p := by
    rw [size, ← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [A, Z, mem_union, mem_filter, QueryComplexity.mem_support, Option.isSome_iff_exists]
      constructor
      · rintro (⟨⟨b, hb⟩, _⟩ | ⟨⟨b, hb⟩, _⟩) <;> exact ⟨b, hb⟩
      · rintro ⟨b, hb⟩
        cases hb' : b <;> cases hx' : x i <;> simp_all
    · rw [disjoint_left]
      intro i hiA hiZ
      have h1 := (mem_filter.mp hiA).2
      have h2 := (mem_filter.mp hiZ).2
      rw [h1] at h2
      have := Option.some.inj h2
      cases hx' : x i <;> simp_all
  have hA_nonempty (p : PartialAssignment n) (hp : p ∈ U) : (A p).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hAx : Agrees p x := fun i b hb ↦ by
      by_contra hne
      have hiS : i ∈ QueryComplexity.support p :=
        QueryComplexity.mem_support.mpr (by simp [hb])
      have hbn : b = !x i := by
        cases h1 : b <;> cases h2 : x i
        · exact absurd (h2.trans h1.symm) hne
        · rfl
        · rfl
        · exact absurd (h2.trans h1.symm) hne
      have hiA : i ∈ A p := mem_filter.mpr ⟨hiS, hbn ▸ hb⟩
      rw [h] at hiA
      exact notMem_empty i hiA
    have := hU.1 p hp x hAx
    rw [hx] at this
    exact Bool.false_ne_true this
  have hA_subset_B {p : PartialAssignment n} {B : Block n} (hAp : Agrees p (flipBlock B x))
      {i : Fin n} (hi : i ∈ A p) : i ∈ B := by
    have hpi : p i = some (!x i) := (mem_filter.mp hi).2
    have hflip : flipBlock B x i = !x i := hAp i (!x i) hpi
    by_contra hiB
    rw [flipBlock_apply_of_notMem hiB] at hflip
    cases hxi : x i <;> rw [hxi] at hflip <;> exact Bool.noConfusion hflip
  have hcoord_A (i : Fin n) : ∑ p ∈ U.filter (fun p ↦ i ∈ A p), z p ≤ 1 := by
    calc
      ∑ p ∈ U.filter (fun p ↦ i ∈ A p), z p
        = ∑ B ∈ sensitiveBlocks f x,
            ∑ p ∈ U.filter (fun p ↦ i ∈ A p), if Agrees p (flipBlock B x) then w B else 0 := by
          simp only [z]
          trans (∑ p ∈ U.filter (fun p ↦ i ∈ A p),
            ∑ B ∈ sensitiveBlocks f x, if Agrees p (flipBlock B x) then w B else 0)
          · exact sum_congr rfl fun p _ ↦ sum_filter _ _
          · exact sum_comm
      _ ≤ ∑ B ∈ (sensitiveBlocks f x).filter (fun B ↦ i ∈ B), w B := by
          rw [sum_filter]
          refine sum_le_sum fun B hB ↦ ?_
          by_cases hiB : i ∈ B
          · simp only [hiB, ↓reduceIte]
            obtain ⟨p₀, hp₀, hAp₀⟩ := hex_uniq B hB
            have hle :
                ∑ p ∈ U.filter (fun p ↦ i ∈ A p),
                  (if Agrees p (flipBlock B x) then w B else 0) ≤
                ∑ p ∈ U, (if Agrees p (flipBlock B x) then w B else 0) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by
                split_ifs
                · exact hw.nonneg hB
                · exact le_rfl
            refine hle.trans ?_
            rw [Finset.sum_eq_single p₀]
            · simp [hAp₀]
            · intro q hq hne
              have hnot : ¬ Agrees q (flipBlock B x) := fun hAq ↦
                hne (hU.2.2 q hq p₀ hp₀ ⟨flipBlock B x, hAq, hAp₀⟩)
              simp only [hnot, ↓reduceIte]
            · intro hnot
              exact absurd hp₀ hnot
          · simp only [hiB, ↓reduceIte]
            refine le_of_eq (sum_eq_zero fun p hp ↦ ?_)
            have hnot : ¬ Agrees p (flipBlock B x) := fun hAp ↦
              hiB (hA_subset_B hAp (mem_filter.mp hp).2)
            simp only [hnot, ↓reduceIte]
      _ ≤ 1 := hw.coord_le i
  have hz_le_one (p : PartialAssignment n) (hp : p ∈ U) : z p ≤ 1 := by
    obtain ⟨i, hi⟩ := hA_nonempty p hp
    calc
      z p ≤ ∑ q ∈ U.filter (fun q ↦ i ∈ A q), z q :=
        single_le_sum (fun q _ ↦ hz_nonneg q) (mem_filter.mpr ⟨hp, hi⟩)
      _ ≤ 1 := hcoord_A i
  have hconflict (p : PartialAssignment n) (hp : p ∈ U) (q : PartialAssignment n) (hq : q ∈ U)
      (hne : p ≠ q) :
      (A p ∩ Z q).Nonempty ∨ (Z p ∩ A q).Nonempty := by
    have hincons : ¬ ∃ y : BitString n, Agrees p y ∧ Agrees q y :=
      fun h ↦ hne (hU.2.2 p hp q hq h)
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hno
    apply hincons
    refine ⟨fun i ↦ (p i).getD ((q i).getD false), ?_, ?_⟩
    · intro i b hb
      simp [hb]
    · intro i b hb
      cases hpi : p i with
      | none => simp [hpi, hb]
      | some c =>
        simp only [hpi, Option.getD_some]
        by_contra hcb
        have hiSp : i ∈ QueryComplexity.support p :=
          QueryComplexity.mem_support.mpr (by simp [hpi])
        have hiSq : i ∈ QueryComplexity.support q :=
          QueryComplexity.mem_support.mpr (by simp [hb])
        cases hc : c <;> cases hb' : b <;> cases hxi : x i
        · exact absurd (hc.trans hb'.symm) hcb
        · exact absurd (hc.trans hb'.symm) hcb
        · have : i ∈ Z p ∩ A q := mem_inter.mpr
            ⟨mem_filter.mpr ⟨hiSp, by rw [hpi, hc, hxi]⟩,
             mem_filter.mpr ⟨hiSq, by rw [hb, hb', hxi]; rfl⟩⟩
          rw [h2] at this; exact notMem_empty i this
        · have : i ∈ A p ∩ Z q := mem_inter.mpr
            ⟨mem_filter.mpr ⟨hiSp, by rw [hpi, hc, hxi]; rfl⟩,
             mem_filter.mpr ⟨hiSq, by rw [hb, hb', hxi]⟩⟩
          rw [h1] at this; exact notMem_empty i this
        · have : i ∈ A p ∩ Z q := mem_inter.mpr
            ⟨mem_filter.mpr ⟨hiSp, by rw [hpi, hc, hxi]; rfl⟩,
             mem_filter.mpr ⟨hiSq, by rw [hb, hb', hxi]⟩⟩
          rw [h1] at this; exact notMem_empty i this
        · have : i ∈ Z p ∩ A q := mem_inter.mpr
            ⟨mem_filter.mpr ⟨hiSp, by rw [hpi, hc, hxi]⟩,
             mem_filter.mpr ⟨hiSq, by rw [hb, hb', hxi]; rfl⟩⟩
          rw [h2] at this; exact notMem_empty i this
        · exact absurd (hc.trans hb'.symm) hcb
        · exact absurd (hc.trans hb'.symm) hcb
  set S := ∑ p ∈ U, z p
  have hS_nonneg : 0 ≤ S := sum_nonneg fun p _ ↦ hz_nonneg p
  have hsq_le : S ^ 2 ≤ (2 * (k : ℝ) - 1) * S := by
    have hdiag : ∑ p ∈ U, z p ^ 2 ≤ S :=
      sum_le_sum fun p hp ↦ by nlinarith [hz_nonneg p, hz_le_one p hp]
    have hoff_one :
        ∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(A p ∩ Z q) : ℝ) ≤ ((k : ℝ) - 1) * S := by
      have hinner :
          ∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(A p ∩ Z q) : ℝ) =
            ∑ q ∈ U, z q * ∑ i ∈ Z q, ∑ p ∈ U.filter (fun p ↦ i ∈ A p), z p := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        calc
          ∑ p ∈ U, z p * z q * (#(A p ∩ Z q) : ℝ)
            = ∑ p ∈ U, ∑ i ∈ Z q, if i ∈ A p then z q * z p else 0 := by
              refine sum_congr rfl fun p _ ↦ ?_
              have hcard : (#(A p ∩ Z q) : ℝ) = ∑ i ∈ Z q, if i ∈ A p then (1 : ℝ) else 0 := by
                rw [sum_boole, filter_mem_eq_inter, inter_comm]
              rw [hcard, mul_sum]
              refine sum_congr rfl fun i _ ↦ by split_ifs <;> ring
          _ = ∑ i ∈ Z q, ∑ p ∈ U, if i ∈ A p then z q * z p else 0 := sum_comm
          _ = z q * ∑ i ∈ Z q, ∑ p ∈ U.filter (fun p ↦ i ∈ A p), z p := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [mul_sum, sum_filter]
      rw [hinner, mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have hZq_le : (#(Z q) : ℝ) ≤ (k : ℝ) - 1 := by
        have hA1 : 1 ≤ #(A q) := card_pos.mpr (hA_nonempty q hq)
        have hsz : size q ≤ k := (Finset.le_sup (f := size) hq).trans hUle
        have hAZ := hAZ_card q
        have : #(Z q) + 1 ≤ k := by omega
        have hcast : (#(Z q) : ℝ) + 1 ≤ k := by exact_mod_cast this
        linarith
      calc
        z q * ∑ i ∈ Z q, ∑ p ∈ U.filter (fun p ↦ i ∈ A p), z p
          ≤ z q * ∑ _i ∈ Z q, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hcoord_A i) (hz_nonneg q)
        _ = z q * (#(Z q) : ℝ) := by simp
        _ ≤ z q * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_left hZq_le (hz_nonneg q)
        _ = ((k : ℝ) - 1) * z q := by ring
    have hoff :
        ∑ p ∈ U, ∑ q ∈ U.erase p, z p * z q ≤ 2 * ((k : ℝ) - 1) * S := by
      calc
        ∑ p ∈ U, ∑ q ∈ U.erase p, z p * z q
          ≤ ∑ p ∈ U, ∑ q ∈ U, z p * z q * ((#(A p ∩ Z q) : ℝ) + (#(Z p ∩ A q) : ℝ)) := by
            refine sum_le_sum fun p hp ↦ ?_
            calc
              ∑ q ∈ U.erase p, z p * z q
                ≤ ∑ q ∈ U.erase p,
                    z p * z q * ((#(A p ∩ Z q) : ℝ) + (#(Z p ∩ A q) : ℝ)) := by
                  refine sum_le_sum fun q hq ↦ ?_
                  have hqU : q ∈ U := mem_of_mem_erase hq
                  have hne : p ≠ q := (ne_of_mem_erase hq).symm
                  have hge1 : (1 : ℝ) ≤ (#(A p ∩ Z q) : ℝ) + (#(Z p ∩ A q) : ℝ) := by
                    rcases hconflict p hp q hqU hne with h1 | h2
                    · have : (1 : ℝ) ≤ #(A p ∩ Z q) := by exact_mod_cast card_pos.mpr h1
                      linarith [Nat.cast_nonneg (α := ℝ) #(Z p ∩ A q)]
                    · have : (1 : ℝ) ≤ #(Z p ∩ A q) := by exact_mod_cast card_pos.mpr h2
                      linarith [Nat.cast_nonneg (α := ℝ) #(A p ∩ Z q)]
                  nlinarith [mul_nonneg (hz_nonneg p) (hz_nonneg q)]
              _ ≤ ∑ q ∈ U, z p * z q * ((#(A p ∩ Z q) : ℝ) + (#(Z p ∩ A q) : ℝ)) :=
                  sum_le_sum_of_subset_of_nonneg (erase_subset p U) fun q _ _ ↦
                    mul_nonneg (mul_nonneg (hz_nonneg p) (hz_nonneg q)) (by positivity)
        _ = (∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(A p ∩ Z q) : ℝ)) +
              (∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(Z p ∩ A q) : ℝ)) := by
            simp only [mul_add, sum_add_distrib]
        _ = 2 * (∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(A p ∩ Z q) : ℝ)) := by
            have hsym :
                ∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(Z p ∩ A q) : ℝ) =
                  ∑ p ∈ U, ∑ q ∈ U, z p * z q * (#(A p ∩ Z q) : ℝ) := by
              rw [sum_comm]
              refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by
                rw [inter_comm]; ring
            rw [hsym, two_mul]
        _ ≤ 2 * (((k : ℝ) - 1) * S) := by gcongr
        _ = 2 * ((k : ℝ) - 1) * S := by ring
    have hsplit : S ^ 2 = (∑ p ∈ U, z p ^ 2) + ∑ p ∈ U, ∑ q ∈ U.erase p, z p * z q := by
      rw [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← add_sum_erase U (fun q ↦ z p * z q) hp, sq]
    linarith
  rw [← hsum_z]
  rcases hS_nonneg.eq_or_lt with h0 | hposS
  · rw [← h0]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    linarith
  · nlinarith

/-- **Lemma `lem:fbs-ucmin`** (Ben-David–Hatami–Tal 2017): for every nonconstant Boolean
function `f`, `fbs(f) ≤ 2 UC_min(f) - 1`. -/
theorem fractionalBlockSensitivity_le_two_mul_ucMin_sub_one (f : BooleanFunction n)
    (hf : ¬ Function.IsConst f) :
    fractionalBlockSensitivity f ≤ 2 * (unambiguousCertComplexityMin f : ℝ) - 1 := by
  have hdeg_pos : 1 ≤ degree f := by
    by_contra h
    have h0 : degree f = 0 := by omega
    have hbs0 : blockSensitivity f = 0 := Nat.eq_zero_of_le_zero <| by
      simpa [h0] using blockSensitivity_le_two_mul_degree_sq f
    have hD0 : DecisionTree.complexity f = 0 := Nat.eq_zero_of_le_zero <| by
      simpa [hbs0] using DecisionTree.complexity_le_blockSensitivity_pow_three f
    exact hf (DecisionTree.complexity_eq_zero_iff.mp hD0)
  have huc_pos : 1 ≤ unambiguousCertComplexityMin f :=
    hdeg_pos.trans (degree_le_unambiguousCertComplexityMin f)
  have hfor_true (g : BooleanFunction n) (hg : 1 ≤ unambiguousCertComplexityFor g true) :
      fractionalBlockSensitivity g ≤ 2 * (unambiguousCertComplexityFor g true : ℝ) - 1 := by
    refine fractionalBlockSensitivity_le fun x ↦ ?_
    cases hgx : g x with
    | false => exact fractionalBlockSensitivityAt_le_two_mul_ucFor_sub_one g x hgx hg
    | true =>
      have hc : (certificateComplexityAt g x : ℝ) ≤ unambiguousCertComplexityFor g true := by
        exact_mod_cast (certificateComplexityAt_le_certificateComplexityFor hgx).trans
          (certificateComplexityFor_le_unambiguousCertComplexityFor g true)
      have h1 : (1 : ℝ) ≤ unambiguousCertComplexityFor g true := by exact_mod_cast hg
      exact (fractionalBlockSensitivityAt_le_certificateComplexityAt g x).trans (by linarith)
  have hfbs_not : fractionalBlockSensitivity (fun x ↦ !f x) = fractionalBlockSensitivity f :=
    fractionalBlockSensitivity_not f
  rcases min_choice (unambiguousCertComplexityFor f false)
      (unambiguousCertComplexityFor f true) with hmin | hmin
  · rw [unambiguousCertComplexityMin, hmin]
    have hnot : unambiguousCertComplexityFor (fun x ↦ !f x) true =
        unambiguousCertComplexityFor f false := by
      simpa using unambiguousCertComplexityFor_not f true
    rw [← hfbs_not, ← hnot]
    exact hfor_true (fun x ↦ !f x) (by rw [hnot]; exact huc_pos.trans (min_le_left _ _))
  · rw [unambiguousCertComplexityMin, hmin]
    exact hfor_true f (huc_pos.trans (min_le_right _ _))

/-- Unconditional version of `lem:fbs-ucmin` holding even for constant functions:
`fbs(f) ≤ 2 UC_min(f)`. -/
theorem fractionalBlockSensitivity_le_two_mul_ucMin (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ 2 * (unambiguousCertComplexityMin f : ℝ) := by
  by_cases hf : Function.IsConst f
  · have hD0 : DecisionTree.complexity f = 0 := DecisionTree.complexity_eq_zero_iff.mpr hf
    have hC0 : certificateComplexity f = 0 :=
      Nat.le_zero.mp (hD0 ▸ DecisionTree.certificateComplexity_le_complexity f)
    have hfbs0 : fractionalBlockSensitivity f ≤ 0 := by
      simpa [hC0] using fractionalBlockSensitivity_le_certificateComplexity f
    exact hfbs0.trans (by positivity)
  · linarith [fractionalBlockSensitivity_le_two_mul_ucMin_sub_one f hf]

/-- Counterexample showing that `lem:fbs-ucmin` (`fbs(f) ≤ 2 UC_min(f) - 1`) fails on constant
Boolean functions: for `f = fun _ : BitString 1 ↦ false`, `fbs(f) = 0` and `UC_min(f) = 0`, so
`0 ≤ -1` does not hold. -/
theorem fractionalBlockSensitivity_le_two_mul_ucMin_sub_one_counterexample :
    ∃ (n : ℕ) (f : BooleanFunction n),
      ¬ (fractionalBlockSensitivity f ≤ 2 * (unambiguousCertComplexityMin f : ℝ) - 1) := by
  let f : BooleanFunction 1 := fun _ ↦ false
  have hD0 : DecisionTree.complexity f = 0 :=
    DecisionTree.complexity_eq_zero_iff.mpr (fun _ _ ↦ rfl)
  have huc0 : unambiguousCertComplexityMin f = 0 :=
    Nat.le_zero.mp ((uc_degree_decisionTree_relations f).1.2.1.trans
      ((uc_degree_decisionTree_relations f).1.2.2.1.trans
        ((uc_degree_decisionTree_relations f).1.2.2.2.trans hD0.le)))
  have hfbs0 : 0 ≤ fractionalBlockSensitivity f := fractionalBlockSensitivity_nonneg f
  refine ⟨1, f, ?_⟩
  rw [huc0, Nat.cast_zero]
  linarith

/-- Restricting does not increase one-sided unambiguous certificate complexity `UC_b`. -/
theorem unambiguousCertComplexityFor_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) (b : Bool) :
    unambiguousCertComplexityFor (f ∘ ρ.fill) b ≤ unambiguousCertComplexityFor f b := by
  classical
  obtain ⟨U, hU, hUle⟩ := exists_isUnambiguousCertCover_eq f b
  let Ucons := U.filter fun p ↦ ∃ x : BitString n, Agrees p (ρ.fill x)
  let U' := Ucons.image fun p ↦ PartialAssignment.unassign p ρ.support
  have hcons_agree {p : PartialAssignment n} (hp : p ∈ Ucons) {y : BitString n}
      (hy : Agrees (PartialAssignment.unassign p ρ.support) y) : Agrees p (ρ.fill y) := by
    obtain ⟨_, x₀, hx₀⟩ := mem_filter.mp hp
    intro i c hpic
    by_cases hi : i ∈ ρ.support
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (PartialAssignment.mem_support.mp hi)
      have hcd : d = c := by
        have := hx₀ i c hpic
        rwa [PartialAssignment.fill_of_eq_some hd] at this
      rw [PartialAssignment.fill_of_eq_some hd, hcd]
    · have hnone : ρ i = none := by
        cases h : ρ i with
        | none => rfl
        | some d => exact absurd (PartialAssignment.mem_support.mpr (by simp [h])) hi
      rw [PartialAssignment.fill_of_eq_none hnone]
      exact hy i c (by simp [PartialAssignment.unassign_of_notMem hi, hpic])
  have hU' : IsUnambiguousCertCover (f ∘ ρ.fill) b U' := by
    refine ⟨?_, ?_, ?_⟩
    · intro p' hp' y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hp'
      exact hU.1 p (mem_filter.mp hp).1 (ρ.fill y) (hcons_agree hp hy)
    · intro x hx
      obtain ⟨p, hpU, hAp⟩ := hU.2.1 (ρ.fill x) hx
      have hpcons : p ∈ Ucons := mem_filter.mpr ⟨hpU, x, hAp⟩
      refine ⟨PartialAssignment.unassign p ρ.support, mem_image.mpr ⟨p, hpcons, rfl⟩, ?_⟩
      intro i c hpic
      by_cases hi : i ∈ ρ.support
      · simp [PartialAssignment.unassign_of_mem hi] at hpic
      · rw [PartialAssignment.unassign_of_notMem hi] at hpic
        have hnone : ρ i = none := by
          cases h : ρ i with
          | none => rfl
          | some d => exact absurd (PartialAssignment.mem_support.mpr (by simp [h])) hi
        have := hAp i c hpic
        rwa [PartialAssignment.fill_of_eq_none hnone] at this
    · intro p' hp' q' hq' ⟨y, hp'y, hq'y⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hp'
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hq'
      have hpq : p = q :=
        hU.2.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
          ⟨ρ.fill y, hcons_agree hp hp'y, hcons_agree hq hq'y⟩
      rw [hpq]
  have hsup : U'.sup size ≤ U.sup size := by
    refine Finset.sup_le fun p' hp' ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hp'
    have hsub : QueryComplexity.support (PartialAssignment.unassign p ρ.support) ⊆
        QueryComplexity.support p := fun i hi ↦ by
      rw [QueryComplexity.mem_support] at hi ⊢
      by_cases hiS : i ∈ ρ.support
      · simp [PartialAssignment.unassign_of_mem hiS] at hi
      · rwa [PartialAssignment.unassign_of_notMem hiS] at hi
    exact (card_le_card hsub).trans (Finset.le_sup (f := size) (mem_filter.mp hp).1)
  exact (unambiguousCertComplexityFor_le hU').trans (hsup.trans hUle)

/-- Restricting does not increase `UC(f)`. -/
theorem unambiguousCertComplexity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    unambiguousCertComplexity (f ∘ ρ.fill) ≤ unambiguousCertComplexity f :=
  max_le ((unambiguousCertComplexityFor_comp_fill_le f ρ false).trans (le_max_left _ _))
    ((unambiguousCertComplexityFor_comp_fill_le f ρ true).trans (le_max_right _ _))

/-- Restricting does not increase `UC_min(f)`. -/
theorem unambiguousCertComplexityMin_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    unambiguousCertComplexityMin (f ∘ ρ.fill) ≤ unambiguousCertComplexityMin f :=
  min_le_min (unambiguousCertComplexityFor_comp_fill_le f ρ false)
    (unambiguousCertComplexityFor_comp_fill_le f ρ true)

end Papers.arxiv_2602_00754
