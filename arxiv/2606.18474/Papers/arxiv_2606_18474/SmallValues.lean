module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "Tuples as sets",
   arXiv:2606.18474, https://arxiv.org/abs/2606.18474v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18474.FiveTuple
import Mathlib.Tactic.FinCases

/-!
# Tuples as Sets: Exact Values of $\mu(k)$ for $1 \le k \le 5$

This module formalizes Section 4 of Adrian Ducourtial, *Tuples as sets* (`arXiv:2606.18474v1`),
determining under standard Lean axioms the exact values $\mu(1) = 1$, $\mu(2) = 2$, and
$\mu(3) = \mu(4) = \mu(5) = 3$ over every infinite domain $D_0$.

## Main declarations

- `Papers.arxiv_2606_18474.minDepth_one`: $\mu(1) = 1$.
- `Papers.arxiv_2606_18474.not_isGoodPair_two_one`: $(2, 1)$ is not a good pair when $D_0$ is
  infinite.
- `Papers.arxiv_2606_18474.minDepth_two`: $\mu(2) = 2$ over any infinite domain $D_0$.
- `Papers.arxiv_2606_18474.not_isGoodPair_three_two`: $(3, 2)$ is not a good pair when $D_0$ is
  infinite.
- `Papers.arxiv_2606_18474.minDepth_three`, `Papers.arxiv_2606_18474.minDepth_four`,
  `Papers.arxiv_2606_18474.minDepth_five`: $\mu(3) = \mu(4) = \mu(5) = 3$ over any infinite
  domain $D_0$.
- `Papers.arxiv_2606_18474.minDepth_small_values`: combined statement of the exact values of
  $\mu(k)$ for $1 \le k \le 5$.

## Source correspondence

- Section 4, Theorem 4.1(i): `minDepth_one`.
- Section 4, Theorem 4.1(ii): `not_isGoodPair_two_one`, `minDepth_two`.
- Section 4, Theorem 4.1(iii): `not_isGoodPair_three_two`, `minDepth_three`, `minDepth_four`,
  `minDepth_five`, `minDepth_small_values` (using `isGoodPair_five_three` from `FiveTuple.lean`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18474

universe u

section SmallAritiesOneTwo

/-- The minimum depth $\mu(1)$ equals $1$ over any domain $D_0$. -/
theorem minDepth_one (D₀ : Type u) : minDepth D₀ 1 le_rfl = 1 :=
  le_antisymm (minDepth_le le_rfl le_rfl (isGoodPair_one_one D₀)) (one_le_minDepth D₀ le_rfl)

/-- Over an infinite domain $D_0$, no function in $\mathcal{F}^{(2)}_1$ is injective, so
$(2, 1)$ is not a good pair. -/
theorem not_isGoodPair_two_one (D₀ : Type u) [Infinite D₀] : ¬ IsGoodPair D₀ 2 1 := by
  classical
  rintro ⟨_, _, f, ⟨G, hG, hG_sub, rfl⟩, hf_inj⟩
  let emb := Infinite.natEmbedding D₀
  let a : D₀ := emb 0
  let b : D₀ := emb 1
  have hab : a ≠ b := fun h ↦ absurd (emb.injective h) (by decide)
  have hG_cases : ∀ g ∈ G, g = projFn D₀ 2 0 ∨ g = projFn D₀ 2 1 := by
    intro g hg
    rcases hG_sub g hg with ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  let x₀₀ : Fin 2 → D₀ := fun _ ↦ a
  let x₀₁ : Fin 2 → D₀ := fun i ↦ if i = 0 then a else b
  let x₁₀ : Fin 2 → D₀ := fun i ↦ if i = 0 then b else a
  by_cases h0 : projFn D₀ 2 0 ∈ G
  · by_cases h1 : projFn D₀ 2 1 ∈ G
    · have hcoll : collectFn G hG x₀₁ = collectFn G hG x₁₀ := by
        ext z
        rw [mem_unLevel_collectFn, mem_unLevel_collectFn]
        constructor
        · rintro ⟨g, hg, rfl⟩
          rcases hG_cases g hg with rfl | rfl
          · exact ⟨projFn D₀ 2 1, h1, by simp [x₀₁, x₁₀]⟩
          · exact ⟨projFn D₀ 2 0, h0, by simp [x₀₁, x₁₀]⟩
        · rintro ⟨g, hg, rfl⟩
          rcases hG_cases g hg with rfl | rfl
          · exact ⟨projFn D₀ 2 1, h1, by simp [x₀₁, x₁₀]⟩
          · exact ⟨projFn D₀ 2 0, h0, by simp [x₀₁, x₁₀]⟩
      have h0eq : x₀₁ 0 = x₁₀ 0 := congrFun (hf_inj hcoll) 0
      simp only [x₀₁, x₁₀, ↓reduceIte] at h0eq
      exact hab h0eq
    · have hcoll : collectFn G hG x₀₀ = collectFn G hG x₀₁ := by
        ext z
        rw [mem_unLevel_collectFn, mem_unLevel_collectFn]
        constructor
        · rintro ⟨g, hg, rfl⟩
          rcases hG_cases g hg with rfl | rfl
          · exact ⟨projFn D₀ 2 0, h0, by simp [x₀₀, x₀₁]⟩
          · exact absurd hg h1
        · rintro ⟨g, hg, rfl⟩
          rcases hG_cases g hg with rfl | rfl
          · exact ⟨projFn D₀ 2 0, h0, by simp [x₀₀, x₀₁]⟩
          · exact absurd hg h1
      have h1eq : x₀₀ 1 = x₀₁ 1 := congrFun (hf_inj hcoll) 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [x₀₀, x₀₁, h10, ↓reduceIte] at h1eq
      exact hab h1eq
  · by_cases h1 : projFn D₀ 2 1 ∈ G
    · have hcoll : collectFn G hG x₀₀ = collectFn G hG x₁₀ := by
        ext z
        rw [mem_unLevel_collectFn, mem_unLevel_collectFn]
        constructor
        · rintro ⟨g, hg, rfl⟩
          rcases hG_cases g hg with rfl | rfl
          · exact absurd hg h0
          · exact ⟨projFn D₀ 2 1, h1, by simp [x₀₀, x₁₀]⟩
        · rintro ⟨g, hg, rfl⟩
          rcases hG_cases g hg with rfl | rfl
          · exact absurd hg h0
          · exact ⟨projFn D₀ 2 1, h1, by simp [x₀₀, x₁₀]⟩
      have h0eq : x₀₀ 0 = x₁₀ 0 := congrFun (hf_inj hcoll) 0
      simp only [x₀₀, x₁₀, ↓reduceIte] at h0eq
      exact hab h0eq
    · obtain ⟨g, hg⟩ := hG
      rcases hG_cases g hg with rfl | rfl
      · exact h0 hg
      · exact h1 hg

/-- The minimum depth $\mu(2)$ equals $2$ over any infinite domain $D_0$. -/
theorem minDepth_two (D₀ : Type u) [Infinite D₀] : minDepth D₀ 2 (by decide) = 2 := by
  have hle : minDepth D₀ 2 (by decide) ≤ 2 :=
    minDepth_le (by decide) (by decide)
      ⟨by decide, by decide, kuratowskiFn D₀, kuratowskiFn_mem_fnClass D₀,
        kuratowskiFn_injective D₀⟩
  have hge : 2 ≤ minDepth D₀ 2 (by decide) := by
    by_contra hlt
    push Not at hlt
    have h1 : minDepth D₀ 2 (by decide) = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) (one_le_minDepth D₀ _)
    have hgood : IsGoodPair D₀ 2 1 := h1 ▸ isGoodPair_minDepth D₀ (by decide)
    exact not_isGoodPair_two_one D₀ hgood
  exact le_antisymm hle hge

end SmallAritiesOneTwo

section ExhaustiveThreeTwo

private def decodeTriple (t : Fin 27) : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨(t.val / 3) % 3, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨(t.val / 9) % 3, Nat.mod_lt _ (by decide)⟩

private lemma decodeTriple_injective : Function.Injective decodeTriple := by
  intro t₁ t₂ h
  have h0 : t₁.val % 3 = t₂.val % 3 := congrArg Fin.val (congrFun h 0)
  have h1 : (t₁.val / 3) % 3 = (t₂.val / 3) % 3 := congrArg Fin.val (congrFun h 1)
  have h2 : (t₁.val / 9) % 3 = (t₂.val / 9) % 3 := congrArg Fin.val (congrFun h 2)
  have ht1 : t₁.val < 27 := t₁.2
  have ht2 : t₂.val < 27 := t₂.2
  exact Fin.ext (by omega)

private lemma shift_bit_fin3 (c : Bool) (a j : Fin 3) :
    (if c then 1 <<< a.val else 0).testBit j.val = (c && decide (a = j)) := by
  revert c a j
  decide

private lemma shift_lt_eight (c : Bool) (a : Fin 3) :
    (if c then 1 <<< a.val else 0) < 2 ^ 3 := by
  revert c a
  decide

private lemma exists_bit_fin7 (s : Fin 7) :
    ∃ i : Fin 3, (s.val + 1).testBit i.val = true := by
  revert s
  decide

private def rawSubMask (s : Fin 7) (t : Fin 27) : Nat :=
  (if (s.val + 1).testBit 0 then 1 <<< (decodeTriple t 0).val else 0) |||
    (if (s.val + 1).testBit 1 then 1 <<< (decodeTriple t 1).val else 0) |||
    (if (s.val + 1).testBit 2 then 1 <<< (decodeTriple t 2).val else 0)

private lemma rawSubMask_testBit (s : Fin 7) (t : Fin 27) (j : Fin 3) :
    (rawSubMask s t).testBit j.val = true ↔
      ∃ i : Fin 3, (s.val + 1).testBit i.val = true ∧ decodeTriple t i = j := by
  simp only [rawSubMask, Nat.testBit_or, shift_bit_fin3, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private lemma rawSubMask_bounds (s : Fin 7) (t : Fin 27) :
    1 ≤ rawSubMask s t ∧ rawSubMask s t ≤ 7 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_bit_fin7 s
    have hbit : (rawSubMask s t).testBit (decodeTriple t i).val = true :=
      (rawSubMask_testBit s t (decodeTriple t i)).mpr ⟨i, hi, rfl⟩
    by_contra hlt
    have hzero : rawSubMask s t = 0 := by omega
    rw [hzero, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit
  · have hlt : rawSubMask s t < 2 ^ 3 :=
      Nat.or_lt_two_pow
        (Nat.or_lt_two_pow (shift_lt_eight _ _) (shift_lt_eight _ _))
        (shift_lt_eight _ _)
    omega

private def evalSubMask (s : Fin 7) (t : Fin 27) : Fin 7 :=
  ⟨rawSubMask s t - 1, by
    have hb := rawSubMask_bounds s t
    omega⟩

private def evalFamilyMask (mask : Fin 127) (t : Fin 27) : Nat :=
  let b (k : Fin 7) : Nat :=
    if (mask.val + 1).testBit k.val then 1 <<< (evalSubMask k t).val else 0
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6

private def findCollisionAux (mask : Fin 127) :
    List (Fin 27) → List (Nat × Fin 27) → Fin 27 × Fin 27
  | [], _ => (0, 0)
  | t :: ts, seen =>
    let v := evalFamilyMask mask t
    match seen.find? (fun p ↦ Nat.beq p.1 v) with
    | some (_, t₀) => (t₀, t)
    | none => findCollisionAux mask ts ((v, t) :: seen)

private def findCollisionPair (mask : Fin 127) : Fin 27 × Fin 27 :=
  findCollisionAux mask (List.finRange 27) []

private lemma findCollisionPair_spec :
    ∀ mask : Fin 127,
      (findCollisionPair mask).1 ≠ (findCollisionPair mask).2 ∧
        evalFamilyMask mask (findCollisionPair mask).1 =
          evalFamilyMask mask (findCollisionPair mask).2 := by
  decide

private lemma evalFamilyMask_not_injective (mask : Fin 127) :
    ∃ t₁ t₂ : Fin 27, t₁ ≠ t₂ ∧ evalFamilyMask mask t₁ = evalFamilyMask mask t₂ :=
  ⟨(findCollisionPair mask).1, (findCollisionPair mask).2, findCollisionPair_spec mask⟩

private def subMaskToFinset (s : Fin 7) : Finset (Fin 3) :=
  Finset.univ.filter fun i : Fin 3 ↦ (s.val + 1).testBit i.val

private lemma subMaskToFinset_nonempty (s : Fin 7) : (subMaskToFinset s).Nonempty := by
  revert s
  decide

private def rawFinsetSubMask (S : Finset (Fin 3)) : Nat :=
  (if decide ((0 : Fin 3) ∈ S) then 1 <<< (0 : Fin 3).val else 0) |||
    (if decide ((1 : Fin 3) ∈ S) then 1 <<< (1 : Fin 3).val else 0) |||
    (if decide ((2 : Fin 3) ∈ S) then 1 <<< (2 : Fin 3).val else 0)

private lemma rawFinsetSubMask_testBit (S : Finset (Fin 3)) (i : Fin 3) :
    (rawFinsetSubMask S).testBit i.val = true ↔ i ∈ S := by
  simp only [rawFinsetSubMask, Nat.testBit_or, shift_bit_fin3, Bool.or_eq_true, Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  fin_cases i <;> simp

private lemma rawFinsetSubMask_bounds (S : Finset (Fin 3)) (hS : S.Nonempty) :
    1 ≤ rawFinsetSubMask S ∧ rawFinsetSubMask S ≤ 7 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hS
    have hbit : (rawFinsetSubMask S).testBit i.val = true :=
      (rawFinsetSubMask_testBit S i).mpr hi
    by_contra hlt
    have hzero : rawFinsetSubMask S = 0 := by omega
    rw [hzero, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit
  · have hlt : rawFinsetSubMask S < 2 ^ 3 :=
      Nat.or_lt_two_pow
        (Nat.or_lt_two_pow (shift_lt_eight _ _) (shift_lt_eight _ _))
        (shift_lt_eight _ _)
    omega

private def finsetToSubMask (S : Finset (Fin 3)) (hS : S.Nonempty) : Fin 7 :=
  ⟨rawFinsetSubMask S - 1, by
    have hb := rawFinsetSubMask_bounds S hS
    omega⟩

private lemma subMaskToFinset_finsetToSubMask (S : Finset (Fin 3)) (hS : S.Nonempty) :
    subMaskToFinset (finsetToSubMask S hS) = S := by
  have hm : (finsetToSubMask S hS).val + 1 = rawFinsetSubMask S := by
    have hb := rawFinsetSubMask_bounds S hS
    simp only [finsetToSubMask]
    omega
  ext i
  simp only [subMaskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, hm,
    rawFinsetSubMask_testBit]

private lemma subMaskToFinset_evalSubMask (s : Fin 7) (t : Fin 27) :
    subMaskToFinset (evalSubMask s t) = (subMaskToFinset s).image (decodeTriple t) := by
  have hval : (evalSubMask s t).val + 1 = rawSubMask s t := by
    have hb := rawSubMask_bounds s t
    simp only [evalSubMask]
    omega
  ext j
  simp only [subMaskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    hval, rawSubMask_testBit]

private lemma shift_bit_fin7 (c : Bool) (u r : Fin 7) :
    (if c then 1 <<< u.val else 0).testBit r.val = (c && decide (u = r)) := by
  revert c u r
  decide

private lemma shift_lt_128 (c : Bool) (u : Fin 7) :
    (if c then 1 <<< u.val else 0) < 2 ^ 7 := by
  revert c u
  decide

private def rawFamilyMask (F : Finset (Fin 7)) : Nat :=
  let b (k : Fin 7) : Nat := if decide (k ∈ F) then 1 <<< k.val else 0
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6

private lemma rawFamilyMask_testBit (F : Finset (Fin 7)) (s : Fin 7) :
    (rawFamilyMask F).testBit s.val = true ↔ s ∈ F := by
  simp only [rawFamilyMask, Nat.testBit_or, shift_bit_fin7, Bool.or_eq_true, Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  fin_cases s <;> simp

private lemma rawFamilyMask_bounds (F : Finset (Fin 7)) (hF : F.Nonempty) :
    1 ≤ rawFamilyMask F ∧ rawFamilyMask F ≤ 127 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hF
    have hbit : (rawFamilyMask F).testBit s.val = true :=
      (rawFamilyMask_testBit F s).mpr hs
    by_contra hlt
    have hzero : rawFamilyMask F = 0 := by omega
    rw [hzero, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit
  · have hlt : rawFamilyMask F < 2 ^ 7 :=
      Nat.or_lt_two_pow
        (Nat.or_lt_two_pow
          (Nat.or_lt_two_pow
            (Nat.or_lt_two_pow
              (Nat.or_lt_two_pow
                (Nat.or_lt_two_pow (shift_lt_128 _ _) (shift_lt_128 _ _))
                (shift_lt_128 _ _))
              (shift_lt_128 _ _))
            (shift_lt_128 _ _))
          (shift_lt_128 _ _))
        (shift_lt_128 _ _)
    omega

private def familyToMask (F : Finset (Fin 7)) (hF : F.Nonempty) : Fin 127 :=
  ⟨rawFamilyMask F - 1, by
    have hb := rawFamilyMask_bounds F hF
    omega⟩

private lemma mem_familyToMask_iff (F : Finset (Fin 7)) (hF : F.Nonempty) (s : Fin 7) :
    ((familyToMask F hF).val + 1).testBit s.val = true ↔ s ∈ F := by
  have hm : (familyToMask F hF).val + 1 = rawFamilyMask F := by
    have hb := rawFamilyMask_bounds F hF
    simp only [familyToMask]
    omega
  rw [hm]
  exact rawFamilyMask_testBit F s

private lemma evalFamilyMask_testBit (mask : Fin 127) (t : Fin 27) (r : Fin 7) :
    (evalFamilyMask mask t).testBit r.val = true ↔
      ∃ k : Fin 7, (mask.val + 1).testBit k.val = true ∧ evalSubMask k t = r := by
  simp only [evalFamilyMask, Nat.testBit_or, shift_bit_fin7, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ((((((h | h) | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hk)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hk)))
    · exact Or.inl (Or.inl (Or.inr hk))
    · exact Or.inl (Or.inr hk)
    · exact Or.inr hk

/-- Over an infinite domain $D_0$, no function in $\mathcal{F}^{(3)}_2$ is injective, so
$(3, 2)$ is not a good pair. -/
theorem not_isGoodPair_three_two (D₀ : Type u) [Infinite D₀] : ¬ IsGoodPair D₀ 3 2 := by
  classical
  rintro ⟨_, _, f, ⟨G, hG, hG_sub, rfl⟩, hf_inj⟩
  let emb := Infinite.natEmbedding D₀
  let ι : Fin 3 → D₀ := fun i ↦ emb i.val
  have hι : Function.Injective ι := fun i j hij ↦ Fin.ext (emb.injective hij)
  have hG_rep : ∀ g ∈ G, ∃ s : Fin 7, ∀ x : Fin 3 → D₀,
      unLevel (g x) = (subMaskToFinset s).image x := by
    intro g hg
    rcases hG_sub g hg with ⟨H, hH, hH_sub, rfl⟩
    let S : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ projFn D₀ 3 i ∈ H
    have hS : S.Nonempty := by
      obtain ⟨h0, hh0⟩ := hH
      rcases hH_sub h0 hh0 with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hh0⟩⟩
    refine ⟨finsetToSubMask S hS, fun x ↦ ?_⟩
    rw [subMaskToFinset_finsetToSubMask]
    ext z
    rw [mem_unLevel_collectFn]
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rcases hH_sub h hh with ⟨i, rfl⟩
      exact ⟨i, hh, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨projFn D₀ 3 i, hi, rfl⟩
  let F : Finset (Fin 7) := G.attach.image fun g ↦ Classical.choose (hG_rep g.1 g.2)
  have hF : F.Nonempty := by
    obtain ⟨g0, hg0⟩ := hG
    exact ⟨Classical.choose (hG_rep g0 hg0),
      Finset.mem_image.mpr ⟨⟨g0, hg0⟩, Finset.mem_attach _ _, rfl⟩⟩
  let mask := familyToMask F hF
  obtain ⟨t₁, t₂, ht_ne, hmask_eq⟩ := evalFamilyMask_not_injective mask
  let embed1 : Fin 7 → IteratedNonemptyFinset D₀ 1 := fun r ↦
    mkLevel ((subMaskToFinset r).image ι) ((subMaskToFinset_nonempty r).image ι)
  have heval_eq : ∀ t : Fin 27,
      unLevel (collectFn G hG (ι ∘ decodeTriple t)) =
        (Finset.univ.filter fun r : Fin 7 ↦ (evalFamilyMask mask t).testBit r.val).image
          embed1 := by
    intro t
    ext u
    rw [mem_unLevel_collectFn]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      evalFamilyMask_testBit]
    constructor
    · rintro ⟨g, hg, rfl⟩
      let s := Classical.choose (hG_rep g hg)
      have hs_spec : ∀ x, unLevel (g x) = (subMaskToFinset s).image x :=
        Classical.choose_spec (hG_rep g hg)
      have hsF : s ∈ F := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨evalSubMask s t, ⟨s, (mem_familyToMask_iff F hF s).mpr hsF, rfl⟩, ?_⟩
      ext z
      simp only [embed1, unLevel_mkLevel, subMaskToFinset_evalSubMask, Finset.image_image,
        hs_spec, Function.comp_def]
    · rintro ⟨r, ⟨s, hs_mask, rfl⟩, rfl⟩
      have hsF : s ∈ F := (mem_familyToMask_iff F hF s).mp hs_mask
      rcases Finset.mem_image.mp hsF with ⟨⟨g, hg⟩, _, hs_eq⟩
      have hs_spec : ∀ x, unLevel (g x) = (subMaskToFinset s).image x := by
        simpa [hs_eq] using Classical.choose_spec (hG_rep g hg)
      refine ⟨g, hg, ?_⟩
      ext z
      simp only [embed1, unLevel_mkLevel, subMaskToFinset_evalSubMask, Finset.image_image,
        hs_spec, Function.comp_def]
  have hf_eq : collectFn G hG (ι ∘ decodeTriple t₁) = collectFn G hG (ι ∘ decodeTriple t₂) := by
    ext u
    rw [heval_eq t₁, heval_eq t₂, hmask_eq]
  have hcomp_eq : ι ∘ decodeTriple t₁ = ι ∘ decodeTriple t₂ := hf_inj hf_eq
  exact ht_ne (decodeTriple_injective (hι.comp_left hcomp_eq))

end ExhaustiveThreeTwo

section ExactValuesThreeToFive

/-- The minimum depth $\mu(3)$ equals $3$ over any infinite domain $D_0$. -/
theorem minDepth_three (D₀ : Type u) [Infinite D₀] : minDepth D₀ 3 (by decide) = 3 := by
  have h5 : minDepth D₀ 5 (by decide) ≤ 3 :=
    minDepth_le (by decide) (by decide) (isGoodPair_five_three D₀)
  have hle : minDepth D₀ 3 (by decide) ≤ 3 :=
    le_trans (minDepth_mono D₀ (by decide) (by decide : 3 ≤ 5)) h5
  have hge : 3 ≤ minDepth D₀ 3 (by decide) := by
    by_contra hlt
    push Not at hlt
    have hm_le2 : minDepth D₀ 3 (by decide) ≤ 2 := Nat.lt_succ_iff.mp hlt
    have hgood : IsGoodPair D₀ 3 2 :=
      (isGoodPair_iff_minDepth_le (by decide) (by decide)).mpr hm_le2
    exact not_isGoodPair_three_two D₀ hgood
  exact le_antisymm hle hge

/-- The minimum depth $\mu(4)$ equals $3$ over any infinite domain $D_0$. -/
theorem minDepth_four (D₀ : Type u) [Infinite D₀] : minDepth D₀ 4 (by decide) = 3 := by
  have h5 : minDepth D₀ 5 (by decide) ≤ 3 :=
    minDepth_le (by decide) (by decide) (isGoodPair_five_three D₀)
  have hle : minDepth D₀ 4 (by decide) ≤ 3 :=
    le_trans (minDepth_mono D₀ (by decide) (by decide : 4 ≤ 5)) h5
  have hge : 3 ≤ minDepth D₀ 4 (by decide) := by
    rw [← minDepth_three D₀]
    exact minDepth_mono D₀ (by decide) (by decide : 3 ≤ 4)
  exact le_antisymm hle hge

/-- The minimum depth $\mu(5)$ equals $3$ over any infinite domain $D_0$. -/
theorem minDepth_five (D₀ : Type u) [Infinite D₀] : minDepth D₀ 5 (by decide) = 3 := by
  have hle : minDepth D₀ 5 (by decide) ≤ 3 :=
    minDepth_le (by decide) (by decide) (isGoodPair_five_three D₀)
  have hge : 3 ≤ minDepth D₀ 5 (by decide) := by
    rw [← minDepth_three D₀]
    exact minDepth_mono D₀ (by decide) (by decide : 3 ≤ 5)
  exact le_antisymm hle hge

/-- Exact values of the minimum depth $\mu(k)$ for $1 \le k \le 5$ over any infinite domain
$D_0$: $\mu(1) = 1$, $\mu(2) = 2$, and $\mu(3) = \mu(4) = \mu(5) = 3$. -/
theorem minDepth_small_values (D₀ : Type u) [Infinite D₀] :
    minDepth D₀ 1 le_rfl = 1 ∧
      minDepth D₀ 2 (by decide) = 2 ∧
      minDepth D₀ 3 (by decide) = 3 ∧
      minDepth D₀ 4 (by decide) = 3 ∧
      minDepth D₀ 5 (by decide) = 3 :=
  ⟨minDepth_one D₀, minDepth_two D₀, minDepth_three D₀, minDepth_four D₀, minDepth_five D₀⟩

end ExactValuesThreeToFive

end Papers.arxiv_2606_18474
