module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29385.Defs
public import Papers.arxiv_2606_29385.LayeredBound
public import Papers.arxiv_2606_29385.FixedLength
public import Papers.arxiv_2606_29385.SmallValues

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 2.6 (Part 2): Lower Bound $N(5, 2) > 30$ and Exact Value $N(5, 2) = 31$

This module completes the proof of the first finite failure of equality in Proposition 1.2
(`chain_covers.tex:148, 443-448, 455, 466`):

- `chainCoverNumber_5_2_gt`: $N(5, 2) > 30$, proved by showing that any 30-permutation cover of
  strict 2-chains in $B_5$ must cover gap types $(2, 1, 2)$, $(1, 2, 2)$, and $(2, 2, 1)$
  bijectively, which induces cyclic orientations on all 10 triangles of $K_5$ for both the prefix
  and suffix triples with no monochromatic edge (from types $(1, 1, 3)$ and $(3, 1, 1)$) that
  jointly cover all 20 ordered pairs $(x_1, x_5)$ (from type $(1, 3, 1)$), a contradiction.
- `chainCoverNumber_5_2`: $N(5, 2) = 31$.
- `exists_layeredMax_lt_chainCoverNumber`: there exist $1 \le r \le n + 1$ such that
  $M(n, r) < N(n, r)$, showing that the error term in Conjecture 1.3 is necessary in general.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2606_29385

/-! ### 1. Cyclic triangle orientations of $K_5$ and finite verification -/

private def tri5 : Fin 10 → Fin 5 × Fin 5 × Fin 5
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 3)
  | 2 => (0, 1, 4)
  | 3 => (0, 2, 3)
  | 4 => (0, 2, 4)
  | 5 => (0, 3, 4)
  | 6 => (1, 2, 3)
  | 7 => (1, 2, 4)
  | 8 => (1, 3, 4)
  | 9 => (2, 3, 4)

private def triSet5 (t : Fin 10) : Finset (Fin 5) :=
  let (a, b, c) := tri5 t
  {a, b, c}

private def triIdx5 (x y z : Fin 5) : Fin 10 :=
  let (a, b) := if x.1 ≤ y.1 then (x, y) else (y, x)
  let (b', c) := if b.1 ≤ z.1 then (b, z) else (z, b)
  let (a', b'') := if a.1 ≤ b'.1 then (a, b') else (b', a)
  match a'.1, b''.1, c.1 with
  | 0, 1, 2 => 0
  | 0, 1, 3 => 1
  | 0, 1, 4 => 2
  | 0, 2, 3 => 3
  | 0, 2, 4 => 4
  | 0, 3, 4 => 5
  | 1, 2, 3 => 6
  | 1, 2, 4 => 7
  | 1, 3, 4 => 8
  | _, _, _ => 9

private def triNext (ori : Bool) (t : Fin 10) (x3 : Fin 5) : Fin 5 :=
  let (a, b, c) := tri5 t
  if !ori then
    if x3 == c then a else if x3 == a then b else c
  else
    if x3 == c then b else if x3 == a then c else a

private def triSecond (ori : Bool) (t : Fin 10) (x3 : Fin 5) : Fin 5 :=
  let (a, b, c) := tri5 t
  if !ori then
    if x3 == c then b else if x3 == a then c else a
  else
    if x3 == c then a else if x3 == a then b else c

private def backTriIdx (t : Fin 10) (x3 : Fin 5) : Fin 10 :=
  let (a, b, c) := tri5 t
  let rem := (List.finRange 5).filter fun y ↦ y != a && y != b && y != c
  triIdx5 x3 (rem.getD 0 0) (rem.getD 1 0)

private def notAllEq3 (x y z : Bool) : Bool :=
  !(x == y && y == z)

private def isGoodOriFast (m : ℕ) : Bool :=
  let b0 := m.testBit 0; let b1 := m.testBit 1; let b2 := m.testBit 2
  let b3 := m.testBit 3; let b4 := m.testBit 4; let b5 := m.testBit 5
  let b6 := m.testBit 6; let b7 := m.testBit 7; let b8 := m.testBit 8
  let b9 := m.testBit 9
  notAllEq3 b0 b1 b2 &&
  notAllEq3 (!b0) b3 b4 &&
  notAllEq3 (!b1) (!b3) b5 &&
  notAllEq3 b2 b4 b5 &&
  notAllEq3 b0 b6 b7 &&
  notAllEq3 b1 (!b6) b8 &&
  notAllEq3 b2 (!b7) (!b8) &&
  notAllEq3 b3 b6 b9 &&
  notAllEq3 b4 b7 (!b9) &&
  notAllEq3 b5 b8 b9

private def coversAll20Nat (m1 m2 : ℕ) : Bool :=
  (List.finRange 5).all fun u ↦
    (List.finRange 5).all fun v ↦
      if u == v then true
      else
        (List.finRange 10).any fun t ↦
          let (a, b, c) := tri5 t
          [a, b, c].any fun x3 ↦
            let j := backTriIdx t x3
            triNext (m1.testBit t.1) t x3 == u && triNext (m2.testBit j.1) j x3 == v

private def permMapsTo41 (p : List (Fin 5)) (mask : ℕ) : Bool :=
  let img (x : Fin 5) : Fin 5 := p.getD x.1 0
  (List.finRange 10).all fun t ↦
    let (a, b, c) := tri5 t
    let j := triIdx5 (img a) (img b) (img c)
    [a, b, c].all fun x3 ↦
      img (triNext (mask.testBit t.1) t x3) == triNext ((41 : ℕ).testBit j.1) j (img x3)

private def majBeats (mask : ℕ) (u v : Fin 5) : Bool :=
  let cnt := (List.finRange 10).foldl (fun acc t ↦
    let (a, b, c) := tri5 t
    if (u == a || u == b || u == c) && (v == a || v == b || v == c) then
      let x3 := if a != u && a != v then a else if b != u && b != v then b else c
      if triNext (mask.testBit t.1) t x3 == u then acc + 1 else acc
    else acc) 0
  decide (2 ≤ cnt)

private def candPermsOfOri (mask : ℕ) : List (List (Fin 5)) :=
  let nonZero : List (Fin 5) := [1, 2, 3, 4]
  let outs := nonZero.filter (majBeats mask 0)
  let ins := nonZero.filter fun v ↦ !majBeats mask 0 v
  let o0 := outs.getD 0 1
  let o1 := outs.getD 1 2
  let i0 := ins.getD 0 3
  let i1 := ins.getD 1 4
  let (v1, v2) := if majBeats mask o0 o1 then (o0, o1) else (o1, o0)
  let (v3, _v4) := if majBeats mask i0 i1 then (i0, i1) else (i1, i0)
  (List.finRange 5).map fun k ↦
    (List.finRange 5).map fun v ↦
      let base : Fin 5 :=
        if v == 0 then 0 else if v == v1 then 1 else if v == v2 then 2
        else if v == v3 then 3 else 4
      base + k

private lemma goodOri_in_orbit_41 :
    (List.finRange 32).all (fun lo ↦
      (List.finRange 32).all (fun hi ↦
        let m := lo.1 + 32 * hi.1
        if isGoodOriFast m then
          (candPermsOfOri m).any (fun p ↦ p.length == 5 && p.Nodup && permMapsTo41 p m)
        else true)) = true := by
  decide

private lemma no_goodOri_coversAll20_with_41 :
    (List.finRange 32).all (fun lo ↦
      (List.finRange 32).all (fun hi ↦
        let m2 := lo.1 + 32 * hi.1
        if isGoodOriFast m2 then !coversAll20Nat 41 m2 else true)) = true := by
  decide

private lemma triSet5_card (t : Fin 10) : #(triSet5 t) = 3 := by
  revert t; decide

private lemma triSet5_inj : Function.Injective triSet5 := by
  decide

private lemma exists_tri5_of_card_three (S : Finset (Fin 5)) (hS : #S = 3) :
    ∃ t : Fin 10, triSet5 t = S := by
  revert S; decide

private lemma triSet5_triIdx5 (x y z : Fin 5) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    triSet5 (triIdx5 x y z) = {x, y, z} := by
  revert x y z; decide

private lemma triSet5_backTriIdx (t : Fin 10) (x3 : Fin 5) (hx3 : x3 ∈ triSet5 t) :
    triSet5 (backTriIdx t x3) = insert x3 (univ \ triSet5 t) := by
  revert t x3; decide

private lemma tri5_ne (t : Fin 10) :
    (tri5 t).1 ≠ (tri5 t).2.1 ∧ (tri5 t).2.1 ≠ (tri5 t).2.2 ∧ (tri5 t).1 ≠ (tri5 t).2.2 := by
  revert t; decide

/-! ### 2. Symmetries and gap-type bijections for 30-element covers of $B_5$ -/

private noncomputable def permOfList5 (l : List (Fin 5)) : Equiv.Perm (Fin 5) :=
  if h : (l.length = 5 ∧ l.Nodup) then
    Equiv.ofBijective (fun i : Fin 5 ↦ l.get ⟨i.1, h.1.symm ▸ i.isLt⟩)
      (Finite.injective_iff_bijective.mp fun i j hij ↦ by
        have hget := (List.Nodup.get_inj_iff h.2).mp hij
        exact Fin.ext (by simpa using congrArg Fin.val hget))
  else 1

private lemma permOfList5_apply (l : List (Fin 5)) (hl : l.length = 5 ∧ l.Nodup) (x : Fin 5) :
    permOfList5 l x = l.getD x.1 0 := by
  simp only [permOfList5, hl, and_self, ↓reduceDIte, Equiv.ofBijective_apply, List.get_eq_getElem]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.1.symm ▸ x.isLt)]
  rfl

private lemma isPermChainCover_image_mul_left {n r : ℕ} (σ : Equiv.Perm (Fin n))
    {ℱ : Finset (Equiv.Perm (Fin n))} (hℱ : IsPermChainCover n r ℱ) :
    IsPermChainCover n r (ℱ.image (σ * ·)) := by
  rw [isPermChainCover_iff] at hℱ ⊢
  intro D hD
  let D' : Finset (Finset (Fin n)) := D.image fun A ↦ A.map σ.symm.toEmbedding
  have hD' : D' ∈ strictChains n r := by
    rcases mem_strictChains_iff.mp hD with ⟨hDchain, hDcard⟩
    rw [mem_strictChains_iff]
    refine ⟨?_, ?_⟩
    · rw [isBooleanChain_iff_forall]
      intro X hX Y hY hne
      rcases mem_image.mp hX with ⟨A, hA, rfl⟩
      rcases mem_image.mp hY with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h ↦ hne (by rw [h])
      rcases isBooleanChain_iff_forall.mp hDchain A hA B hB hAB with hsub | hsub
      · exact Or.inl (map_subset_map.mpr hsub)
      · exact Or.inr (map_subset_map.mpr hsub)
    · rw [card_image_of_injective _ (fun A B h ↦ by
        ext x
        have hx := Finset.ext_iff.mp h (σ.symm x)
        simpa using hx), hDcard]
  rcases hℱ D' hD' with ⟨π, hπ, hcov⟩
  refine ⟨σ * π, mem_image_of_mem _ hπ, ?_⟩
  rw [chainCovers_iff] at hcov ⊢
  intro A hA
  have hA' : A.map σ.symm.toEmbedding ∈ maximalChainOfPerm π := hcov (mem_image_of_mem _ hA)
  rcases mem_maximalChainOfPerm_iff.mp hA' with ⟨k, hk, hkeq⟩
  rw [mem_maximalChainOfPerm_iff]
  refine ⟨k, hk, ?_⟩
  rw [initialSegmentOfPerm_mul, hkeq]
  ext x
  simp

private def reversePerm5 (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  π * ⟨fun i ↦ Fin.rev i, fun i ↦ Fin.rev i, Fin.rev_rev, Fin.rev_rev⟩

private lemma reversePerm5_apply (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    reversePerm5 π i = π (Fin.rev i) := rfl

private lemma isPermChainCover_reverse5 {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) :
    IsPermChainCover 5 2 (ℱ.image reversePerm5) := by
  rw [isPermChainCover_iff] at hℱ ⊢
  intro D hD
  let D' : Finset (Finset (Fin 5)) := D.image compl
  have hD' : D' ∈ strictChains 5 2 := by
    rcases mem_strictChains_iff.mp hD with ⟨hDchain, hDcard⟩
    rw [mem_strictChains_iff]
    refine ⟨?_, ?_⟩
    · rw [isBooleanChain_iff_forall]
      intro X hX Y hY hne
      rcases mem_image.mp hX with ⟨A, hA, rfl⟩
      rcases mem_image.mp hY with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h ↦ hne (by rw [h])
      rcases isBooleanChain_iff_forall.mp hDchain A hA B hB hAB with hsub | hsub
      · exact Or.inr (compl_subset_compl.mpr hsub)
      · exact Or.inl (compl_subset_compl.mpr hsub)
    · rw [card_image_of_injective _ compl_injective, hDcard]
  rcases hℱ D' hD' with ⟨π, hπ, hcov⟩
  refine ⟨reversePerm5 π, mem_image_of_mem _ hπ, ?_⟩
  rw [chainCovers_iff] at hcov ⊢
  intro A hA
  have hAc : Aᶜ ∈ maximalChainOfPerm π := hcov (mem_image_of_mem _ hA)
  rcases mem_maximalChainOfPerm_iff.mp hAc with ⟨k, hk, hkeq⟩
  rw [mem_maximalChainOfPerm_iff]
  refine ⟨5 - k, by omega, ?_⟩
  ext x
  rw [mem_initialSegmentOfPerm_iff]
  have h1 : x ∈ A ↔ x ∉ Aᶜ := by simp
  rw [h1, ← hkeq, mem_initialSegmentOfPerm_iff, not_lt]
  have hsymm : (reversePerm5 π).symm x = Fin.rev (π.symm x) := by
    rw [Equiv.symm_apply_eq, reversePerm5_apply, Fin.rev_rev, Equiv.apply_symm_apply]
  rw [hsymm, Fin.val_rev]
  have hlt := (π.symm x).isLt
  omega

private lemma gap212_adm : IsAdmissibleGapVector 5 2 ![2, 1, 2] := by
  rw [isAdmissibleGapVector_iff]
  refine ⟨by decide, fun i hi0 hi2 ↦ ?_⟩
  fin_cases i <;> simp at hi0 hi2 ⊢

private lemma gap122_adm : IsAdmissibleGapVector 5 2 ![1, 2, 2] := by
  rw [isAdmissibleGapVector_iff]
  refine ⟨by decide, fun i hi0 hi2 ↦ ?_⟩
  fin_cases i <;> simp at hi0 hi2 ⊢

private lemma card_chains_gap212 : #(chainsOfGapVector 5 ![2, 1, 2]) = 30 := by
  rw [gap212_adm.card_chainsOfGapVector_eq_multinomial]
  decide

private lemma card_chains_gap122 : #(chainsOfGapVector 5 ![1, 2, 2]) = 30 := by
  rw [gap122_adm.card_chainsOfGapVector_eq_multinomial]
  decide

private lemma initialSegmentOfPerm_one (π : Equiv.Perm (Fin 5)) :
    initialSegmentOfPerm π 1 = {π 0} := by
  ext x
  rw [mem_initialSegmentOfPerm_iff, mem_singleton]
  constructor
  · intro h
    have h0 : π.symm x = 0 := Fin.ext (by omega)
    exact (Equiv.symm_apply_eq π).mp h0
  · rintro rfl; simp

private lemma initialSegmentOfPerm_two (π : Equiv.Perm (Fin 5)) :
    initialSegmentOfPerm π 2 = {π 0, π 1} := by
  ext x
  rw [mem_initialSegmentOfPerm_iff, mem_insert, mem_singleton]
  constructor
  · intro h
    have hcases : (π.symm x).1 = 0 ∨ (π.symm x).1 = 1 := by omega
    rcases hcases with h0 | h1
    · exact Or.inl ((Equiv.symm_apply_eq π).mp (Fin.ext h0))
    · exact Or.inr ((Equiv.symm_apply_eq π).mp (Fin.ext h1))
  · rintro (rfl | rfl) <;> simp

private lemma initialSegmentOfPerm_three (π : Equiv.Perm (Fin 5)) :
    initialSegmentOfPerm π 3 = {π 0, π 1, π 2} := by
  ext x
  rw [mem_initialSegmentOfPerm_iff, mem_insert, mem_insert, mem_singleton]
  constructor
  · intro h
    have hcases : (π.symm x).1 = 0 ∨ (π.symm x).1 = 1 ∨ (π.symm x).1 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inl ((Equiv.symm_apply_eq π).mp (Fin.ext h0))
    · exact Or.inr (Or.inl ((Equiv.symm_apply_eq π).mp (Fin.ext h1)))
    · exact Or.inr (Or.inr ((Equiv.symm_apply_eq π).mp (Fin.ext h2)))
  · rintro (rfl | rfl | rfl) <;> simp

private lemma initialSegmentOfPerm_four (π : Equiv.Perm (Fin 5)) :
    initialSegmentOfPerm π 4 = univ.erase (π 4) := by
  ext x
  rw [mem_initialSegmentOfPerm_iff, mem_erase]
  constructor
  · intro h
    refine ⟨fun h4 ↦ ?_, mem_univ _⟩
    subst h4
    simp at h
  · rintro ⟨hne, _⟩
    have hlt := (π.symm x).isLt
    have hne4 : π.symm x ≠ 4 := fun h ↦ hne ((Equiv.symm_apply_eq π).mp h)
    have : (π.symm x).1 ≠ 4 := fun h ↦ hne4 (Fin.ext h)
    omega

private lemma gapRank_212_0 : gapRank (![2, 1, 2] : Fin 3 → ℕ) 0 = 2 := by
  rw [gapRank_def]; decide

private lemma gapRank_212_1 : gapRank (![2, 1, 2] : Fin 3 → ℕ) 1 = 3 := by
  rw [gapRank_def]; decide

private lemma gapRank_122_0 : gapRank (![1, 2, 2] : Fin 3 → ℕ) 0 = 1 := by
  rw [gapRank_def]; decide

private lemma gapRank_122_1 : gapRank (![1, 2, 2] : Fin 3 → ℕ) 1 = 3 := by
  rw [gapRank_def]; decide

private lemma chainOfPermGapVector_212 (π : Equiv.Perm (Fin 5)) :
    chainOfPermGapVector ![2, 1, 2] π = {{π 0, π 1}, {π 0, π 1, π 2}} := by
  rw [chainOfPermGapVector_def]
  ext A
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left
      change initialSegmentOfPerm π (gapRank (![2, 1, 2] : Fin 3 → ℕ) 0) = _
      rw [gapRank_212_0, initialSegmentOfPerm_two]
    · right
      change initialSegmentOfPerm π (gapRank (![2, 1, 2] : Fin 3 → ℕ) 1) = _
      rw [gapRank_212_1, initialSegmentOfPerm_three]
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [gapRank_212_0, initialSegmentOfPerm_two]⟩
    · exact ⟨1, by rw [gapRank_212_1, initialSegmentOfPerm_three]⟩

private lemma chainOfPermGapVector_122 (π : Equiv.Perm (Fin 5)) :
    chainOfPermGapVector ![1, 2, 2] π = {{π 0}, {π 0, π 1, π 2}} := by
  rw [chainOfPermGapVector_def]
  ext A
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left
      change initialSegmentOfPerm π (gapRank (![1, 2, 2] : Fin 3 → ℕ) 0) = _
      rw [gapRank_122_0, initialSegmentOfPerm_one]
    · right
      change initialSegmentOfPerm π (gapRank (![1, 2, 2] : Fin 3 → ℕ) 1) = _
      rw [gapRank_122_1, initialSegmentOfPerm_three]
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [gapRank_122_0, initialSegmentOfPerm_one]⟩
    · exact ⟨1, by rw [gapRank_122_1, initialSegmentOfPerm_three]⟩

private lemma perm_bijective_on_gap {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) (hcard : #ℱ = 30) {a : Fin 3 → ℕ}
    (ha : IsAdmissibleGapVector 5 2 a) (hcardA : #(chainsOfGapVector 5 a) = 30) :
    Set.InjOn (chainOfPermGapVector a) (ℱ : Set (Equiv.Perm (Fin 5))) ∧
      ℱ.image (chainOfPermGapVector a) = chainsOfGapVector 5 a := by
  have himg : ℱ.image (chainOfPermGapVector a) = chainsOfGapVector 5 a := by
    apply Finset.eq_of_subset_of_card_le
    · intro D hD
      rcases mem_image.mp hD with ⟨π, _, rfl⟩
      exact ha.chainOfPermGapVector_mem_chainsOfGapVector π
    · have hsurj : chainsOfGapVector 5 a ⊆ ℱ.image (chainOfPermGapVector a) := by
        intro D hD
        rcases (isPermChainCover_iff.mp hℱ) D (chainsOfGapVector_subset_strictChains 5 a hD) with
          ⟨π, hπ, hcov⟩
        rw [ha.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector hD π] at hcov
        exact mem_image.mpr ⟨π, hπ, hcov⟩
      exact card_le_card hsurj
  have hinj : Set.InjOn (chainOfPermGapVector a) (ℱ : Set (Equiv.Perm (Fin 5))) := by
    have hce : #(ℱ.image (chainOfPermGapVector a)) = #ℱ := by rw [himg, hcardA, hcard]
    exact Finset.injOn_of_card_image_eq hce
  exact ⟨hinj, himg⟩

private lemma exists_unique_in_cover30 {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) (hcard : #ℱ = 30) (t : Fin 10) (x3 : Fin 5)
    (hx3 : x3 ∈ triSet5 t) :
    ∃! π ∈ ℱ, ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t ∧ π 2 = x3 := by
  have h3 := triSet5_card t
  have h2 : #((triSet5 t).erase x3) = 2 := by rw [card_erase_of_mem hx3, h3]
  let D : Finset (Finset (Fin 5)) := {(triSet5 t).erase x3, triSet5 t}
  have hD : D ∈ chainsOfGapVector 5 ![2, 1, 2] := by
    rw [mem_chainsOfGapVector_iff]
    have hne : (triSet5 t).erase x3 ≠ triSet5 t := fun h ↦ by
      have hc := congrArg Finset.card h; omega
    refine ⟨?_, card_pair hne, ?_⟩
    · rw [isBooleanChain_iff_forall]
      intro X hX Y hY hXY
      simp only [D, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact False.elim (hXY rfl)
      · exact Or.inl (erase_subset _ _)
      · exact Or.inr (erase_subset _ _)
      · exact False.elim (hXY rfl)
    · ext k
      simp only [D, image_insert, image_singleton, h2, h3, mem_insert, mem_singleton, mem_image,
        mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, gapRank_212_0⟩
        · exact ⟨1, gapRank_212_1⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact Or.inl gapRank_212_0
        · exact Or.inr gapRank_212_1
  have hbij := perm_bijective_on_gap hℱ hcard gap212_adm card_chains_gap212
  have hDimg : D ∈ ℱ.image (chainOfPermGapVector ![2, 1, 2]) := hbij.2.symm ▸ hD
  rcases mem_image.mp hDimg with ⟨π, hπ, hπD⟩
  have hiff : ∀ σ : Equiv.Perm (Fin 5),
      chainOfPermGapVector ![2, 1, 2] σ = D ↔
        ({σ 0, σ 1, σ 2} : Finset (Fin 5)) = triSet5 t ∧ σ 2 = x3 := by
    intro σ
    rw [chainOfPermGapVector_212]
    have hcard2σ : #({σ 0, σ 1} : Finset (Fin 5)) = 2 :=
      card_pair (σ.injective.ne (by decide))
    have hcard3σ : #({σ 0, σ 1, σ 2} : Finset (Fin 5)) = 3 := by
      rw [card_insert_of_notMem, card_pair (σ.injective.ne (by decide))]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
    constructor
    · intro heq
      have h3mem : ({σ 0, σ 1, σ 2} : Finset (Fin 5)) ∈ D := by rw [← heq]; simp
      have h2mem : ({σ 0, σ 1} : Finset (Fin 5)) ∈ D := by rw [← heq]; simp
      simp only [D, mem_insert, mem_singleton] at h3mem h2mem
      have h3eq : ({σ 0, σ 1, σ 2} : Finset (Fin 5)) = triSet5 t := by
        rcases h3mem with h' | h'
        · have := congrArg Finset.card h'; omega
        · exact h'
      have h2eq : ({σ 0, σ 1} : Finset (Fin 5)) = (triSet5 t).erase x3 := by
        rcases h2mem with h' | h'
        · exact h'
        · have := congrArg Finset.card h'; omega
      refine ⟨h3eq, ?_⟩
      have h2mem3 : σ 2 ∈ triSet5 t := by rw [← h3eq]; simp
      have h2not : σ 2 ∉ (triSet5 t).erase x3 := by
        rw [← h2eq]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
      by_contra hne2
      exact h2not (mem_erase.mpr ⟨hne2, h2mem3⟩)
    · rintro ⟨h3eq, h2eq⟩
      have hpair : ({σ 0, σ 1} : Finset (Fin 5)) = (triSet5 t).erase x3 := by
        rw [← h3eq, ← h2eq]
        ext y
        simp only [mem_insert, mem_singleton, mem_erase]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨σ.injective.ne (by decide), Or.inl rfl⟩
          · exact ⟨σ.injective.ne (by decide), Or.inr (Or.inl rfl)⟩
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hne rfl)
      rw [hpair, h3eq]
  refine ⟨π, ⟨hπ, (hiff π).mp hπD⟩, ?_⟩
  rintro σ ⟨hσ, hσeq⟩
  exact hbij.1 hσ hπ (((hiff σ).mpr hσeq).trans hπD.symm)

private lemma triSecond_of_triNext {t : Fin 10} (ori : Bool) (π : Equiv.Perm (Fin 5))
    (hT : ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t)
    (h0eq : π 0 = triNext ori t (π 2)) :
    π 1 = triSecond ori t (π 2) := by
  have habc_ne := tri5_ne t
  rcases htri : tri5 t with ⟨a, b, c⟩
  simp only [htri] at habc_ne
  have h1mem : π 1 ∈ triSet5 t := by rw [← hT]; simp
  have h2mem : π 2 ∈ triSet5 t := by rw [← hT]; simp
  have h10 : π 1 ≠ π 0 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  simp only [triSet5, htri, mem_insert, mem_singleton] at h1mem h2mem
  rcases h2mem with h2 | h2 | h2 <;>
  · rw [h2] at h0eq h12 ⊢
    cases ori <;>
    · simp only [triNext, triSecond, htri, Bool.not_false, Bool.not_true, ↓reduceIte,
        beq_self_eq_true, beq_iff_eq, habc_ne.1.symm, habc_ne.2.1, habc_ne.2.2] at h0eq ⊢
      rcases h1mem with h1 | h1 | h1 <;>
        first | exact h1 | exact False.elim (h10 (h1.trans h0eq.symm)) | exact False.elim (h12 h1)

private lemma front_derangement_of_cover30 {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) (hcard : #ℱ = 30) (t : Fin 10) :
    ∃ ori : Bool, ∀ π ∈ ℱ, ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t →
      π 0 = triNext ori t (π 2) ∧ π 1 = triSecond ori t (π 2) := by
  have hbij122 := perm_bijective_on_gap hℱ hcard gap122_adm card_chains_gap122
  have habc_ne := tri5_ne t
  rcases htri : tri5 t with ⟨a, b, c⟩
  simp only [htri] at habc_ne
  have ha : a ∈ triSet5 t := by simp [triSet5, htri]
  have hb : b ∈ triSet5 t := by simp [triSet5, htri]
  have hc : c ∈ triSet5 t := by simp [triSet5, htri]
  rcases (exists_unique_in_cover30 hℱ hcard t a ha).exists with ⟨πa, hπa, hTa, h2a⟩
  rcases (exists_unique_in_cover30 hℱ hcard t b hb).exists with ⟨πb, hπb, hTb, h2b⟩
  rcases (exists_unique_in_cover30 hℱ hcard t c hc).exists with ⟨πc, hπc, hTc, h2c⟩
  have h0_mem : ∀ π : Equiv.Perm (Fin 5), ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t →
      π 0 = a ∨ π 0 = b ∨ π 0 = c := by
    intro π hT
    have hm : π 0 ∈ triSet5 t := by rw [← hT]; simp
    simpa [triSet5, htri] using hm
  have h0_ne_2 : ∀ π : Equiv.Perm (Fin 5), π 0 ≠ π 2 := fun π ↦ π.injective.ne (by decide)
  have h0_dist : ∀ π₁ ∈ ℱ, ∀ π₂ ∈ ℱ,
      ({π₁ 0, π₁ 1, π₁ 2} : Finset (Fin 5)) = triSet5 t →
      ({π₂ 0, π₂ 1, π₂ 2} : Finset (Fin 5)) = triSet5 t →
      π₁ 2 ≠ π₂ 2 → π₁ 0 ≠ π₂ 0 := by
    intro π₁ h1 π₂ h2 hT1 hT2 hne2 h0eq
    have hch : chainOfPermGapVector ![1, 2, 2] π₁ = chainOfPermGapVector ![1, 2, 2] π₂ := by
      rw [chainOfPermGapVector_122, chainOfPermGapVector_122, hT1, hT2, h0eq]
    have hpeq := hbij122.1 h1 h2 hch
    exact hne2 (congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 2) hpeq)
  have h0c_cases : πc 0 = a ∨ πc 0 = b := by
    rcases h0_mem πc hTc with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (h0_ne_2 πc (h.trans h2c.symm))
  have h0a_ne_c : πa 0 ≠ πc 0 := h0_dist πa hπa πc hπc hTa hTc (by rw [h2a, h2c]; exact habc_ne.2.2)
  have h0b_ne_c : πb 0 ≠ πc 0 := h0_dist πb hπb πc hπc hTb hTc (by rw [h2b, h2c]; exact habc_ne.2.1)
  have h0a_ne_b : πa 0 ≠ πb 0 := h0_dist πa hπa πb hπb hTa hTb (by rw [h2a, h2b]; exact habc_ne.1)
  have huniq : ∀ x (hx : x ∈ triSet5 t) {π₁ π₂ : Equiv.Perm (Fin 5)},
      (π₁ ∈ ℱ ∧ ({π₁ 0, π₁ 1, π₁ 2} : Finset (Fin 5)) = triSet5 t ∧ π₁ 2 = x) →
      (π₂ ∈ ℱ ∧ ({π₂ 0, π₂ 1, π₂ 2} : Finset (Fin 5)) = triSet5 t ∧ π₂ 2 = x) →
      π₁ = π₂ :=
    fun x hx _ _ h1 h2 ↦ (exists_unique_in_cover30 hℱ hcard t x hx).unique h1 h2
  rcases h0c_cases with hca | hcb
  · refine ⟨false, fun π hπ hT ↦ ?_⟩
    have h2mem : π 2 ∈ triSet5 t := by rw [← hT]; simp
    have h0eq : π 0 = triNext false t (π 2) := by
      simp only [triSet5, htri, mem_insert, mem_singleton] at h2mem
      rcases h2mem with h2 | h2 | h2
      · have heq : π = πa := huniq a ha ⟨hπ, hT, h2⟩ ⟨hπa, hTa, h2a⟩
        subst heq
        have h0a : π 0 = b := by
          rcases h0_mem π hTa with h | h | h
          · exact False.elim (h0_ne_2 π (h.trans h2a.symm))
          · exact h
          · rcases h0_mem πb hTb with hb' | hb' | hb'
            · exact False.elim (h0b_ne_c (hb'.trans hca.symm))
            · exact False.elim (h0_ne_2 πb (hb'.trans h2b.symm))
            · exact False.elim (h0a_ne_b (h.trans hb'.symm))
        simp [triNext, htri, h2a, h0a, habc_ne.2.2]
      · have heq : π = πb := huniq b hb ⟨hπ, hT, h2⟩ ⟨hπb, hTb, h2b⟩
        subst heq
        have h0b : π 0 = c := by
          rcases h0_mem π hTb with h | h | h
          · exact False.elim (h0b_ne_c (h.trans hca.symm))
          · exact False.elim (h0_ne_2 π (h.trans h2b.symm))
          · exact h
        simp [triNext, htri, h2b, h0b, habc_ne.1.symm, habc_ne.2.1]
      · have heq : π = πc := huniq c hc ⟨hπ, hT, h2⟩ ⟨hπc, hTc, h2c⟩
        subst heq
        simp [triNext, htri, h2c, hca]
    exact ⟨h0eq, triSecond_of_triNext false π hT h0eq⟩
  · refine ⟨true, fun π hπ hT ↦ ?_⟩
    have h2mem : π 2 ∈ triSet5 t := by rw [← hT]; simp
    have h0eq : π 0 = triNext true t (π 2) := by
      simp only [triSet5, htri, mem_insert, mem_singleton] at h2mem
      rcases h2mem with h2 | h2 | h2
      · have heq : π = πa := huniq a ha ⟨hπ, hT, h2⟩ ⟨hπa, hTa, h2a⟩
        subst heq
        have h0a : π 0 = c := by
          rcases h0_mem π hTa with h | h | h
          · exact False.elim (h0_ne_2 π (h.trans h2a.symm))
          · exact False.elim (h0a_ne_c (h.trans hcb.symm))
          · exact h
        simp [triNext, htri, h2a, h0a, habc_ne.2.2]
      · have heq : π = πb := huniq b hb ⟨hπ, hT, h2⟩ ⟨hπb, hTb, h2b⟩
        subst heq
        have h0b : π 0 = a := by
          rcases h0_mem π hTb with h | h | h
          · exact h
          · exact False.elim (h0_ne_2 π (h.trans h2b.symm))
          · rcases h0_mem πa hTa with ha' | ha' | ha'
            · exact False.elim (h0_ne_2 πa (ha'.trans h2a.symm))
            · exact False.elim (h0a_ne_c (ha'.trans hcb.symm))
            · exact False.elim (h0a_ne_b (ha'.trans h.symm))
        simp [triNext, htri, h2b, h0b, habc_ne.1.symm, habc_ne.2.1]
      · have heq : π = πc := huniq c hc ⟨hπ, hT, h2⟩ ⟨hπc, hTc, h2c⟩
        subst heq
        simp [triNext, htri, h2c, hcb]
    exact ⟨h0eq, triSecond_of_triNext true π hT h0eq⟩

/-! ### 3. Encoding orientations as 10-bit masks and proving $N(5, 2) > 30$ -/

private def encodeOriNat (f : Fin 10 → Bool) : ℕ :=
  (List.finRange 10).foldl (fun acc t ↦ if f t then acc ||| (1 <<< t.1) else acc) 0

private lemma encodeOriNat_lt (f : Fin 10 → Bool) : encodeOriNat f < 1024 := by
  have haux : ∀ (xs : List (Fin 10)) (acc : ℕ), acc < 1024 →
      (xs.foldl (fun a t ↦ if f t then a ||| (1 <<< t.1) else a) acc) < 1024 := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons y ys ih =>
      intro acc h
      simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs
      · have h1 : (1 <<< y.1) < 2 ^ 10 := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) y.isLt
        exact Nat.or_lt_two_pow h h1
      · exact h
  exact haux (List.finRange 10) 0 (by decide)

private lemma testBit_encodeOriNat (f : Fin 10 → Bool) (t : Fin 10) :
    (encodeOriNat f).testBit t.1 = f t := by
  have hfold : ∀ (xs : List (Fin 10)) (acc : ℕ),
      (xs.foldl (fun a s ↦ if f s then a ||| (1 <<< s.1) else a) acc).testBit t.1 =
        (acc.testBit t.1 || (t ∈ xs && f t)) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hty : t = y
      · subst hty
        cases hft : f t <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      · have hne : y.1 ≠ t.1 := fun h ↦ hty (Fin.ext h.symm)
        have hbit : (1 <<< y.1).testBit t.1 = false := by
          rw [Nat.testBit_shiftLeft]
          by_cases hle : y.1 ≤ t.1
          · have hsub : t.1 - y.1 ≠ 0 := by omega
            have h1 : Nat.testBit 1 (t.1 - y.1) = false := by
              cases h : t.1 - y.1 with
              | zero => exact False.elim (hsub h)
              | succ m => rw [Nat.testBit_succ]; simp
            simp [hle, h1]
          · simp [hle]
        cases hfy : f y <;> simp [Nat.testBit_or, hbit, hty]
  rw [encodeOriNat, hfold, Nat.zero_testBit, Bool.false_or]
  simp [List.mem_finRange]

private lemma card_triple_perm (π : Equiv.Perm (Fin 5)) :
    #({π 0, π 1, π 2} : Finset (Fin 5)) = 3 := by
  rw [card_insert_of_notMem, card_pair (π.injective.ne (by decide))]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨π.injective.ne (by decide), π.injective.ne (by decide)⟩

private lemma exists_edge_of_cover30 {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) (f : Fin 10 → Bool)
    (hf : ∀ (t : Fin 10), ∀ π ∈ ℱ, ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t →
      π 0 = triNext (f t) t (π 2) ∧ π 1 = triSecond (f t) t (π 2))
    {u v : Fin 5} (huv : u ≠ v) :
    ∃ t : Fin 10, ∃ x3 ∈ triSet5 t,
      triNext (f t) t x3 = u ∧ triSecond (f t) t x3 = v := by
  let D : Finset (Finset (Fin 5)) := {{u}, {u, v}}
  have hD : D ∈ strictChains 5 2 := by
    rw [mem_strictChains_iff]
    have hne : ({u} : Finset (Fin 5)) ≠ {u, v} := fun h ↦ by
      have hv : v ∈ ({u} : Finset (Fin 5)) := by rw [h]; simp
      exact huv (mem_singleton.mp hv).symm
    refine ⟨?_, card_pair hne⟩
    rw [isBooleanChain_iff_forall]
    intro X hX Y hY hXY
    simp only [D, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact False.elim (hXY rfl)
    · exact Or.inl (fun z hz ↦ by rw [mem_singleton.mp hz]; exact mem_insert_self u {v})
    · exact Or.inr (fun z hz ↦ by rw [mem_singleton.mp hz]; exact mem_insert_self u {v})
    · exact False.elim (hXY rfl)
  rcases (isPermChainCover_iff.mp hℱ) D hD with ⟨π, hπ, hcov⟩
  rw [chainCovers_iff] at hcov
  have h1 : ({u} : Finset (Fin 5)) ∈ maximalChainOfPerm π := hcov (by simp [D])
  have h2 : ({u, v} : Finset (Fin 5)) ∈ maximalChainOfPerm π := hcov (by simp [D])
  rcases mem_maximalChainOfPerm_iff.mp h1 with ⟨k1, hk1, heq1⟩
  rcases mem_maximalChainOfPerm_iff.mp h2 with ⟨k2, hk2, heq2⟩
  have hk1_eq : k1 = 1 := by
    have hc := congrArg Finset.card heq1
    rw [card_initialSegmentOfPerm π hk1, card_singleton] at hc
    exact hc
  have hk2_eq : k2 = 2 := by
    have hc := congrArg Finset.card heq2
    rw [card_initialSegmentOfPerm π hk2, card_pair huv] at hc
    exact hc
  subst hk1_eq hk2_eq
  rw [initialSegmentOfPerm_one] at heq1
  rw [initialSegmentOfPerm_two] at heq2
  have hπ0 : π 0 = u := singleton_injective heq1
  have hπ1 : π 1 = v := by
    have hv : v ∈ ({π 0, π 1} : Finset (Fin 5)) := by rw [heq2]; simp
    simp only [mem_insert, mem_singleton, hπ0] at hv
    exact (hv.resolve_left (Ne.symm huv)).symm
  rcases exists_tri5_of_card_three {π 0, π 1, π 2} (card_triple_perm π) with ⟨t, ht⟩
  have hft := hf t π hπ ht.symm
  refine ⟨t, π 2, by rw [ht]; simp, ?_, ?_⟩
  · rw [← hft.1, hπ0]
  · rw [← hft.2, hπ1]

private lemma notAllEq3_of_both {f : Fin 10 → Bool}
    (hcov : ∀ {u v : Fin 5}, u ≠ v → ∃ t : Fin 10, ∃ x3 ∈ triSet5 t,
      triNext (f t) t x3 = u ∧ triSecond (f t) t x3 = v)
    {u v : Fin 5} (huv : u ≠ v) (t1 t2 t3 : Fin 10) (b1 b2 b3 : Bool)
    (h1 : ∀ (t : Fin 10) (x3 : Fin 5) (ori : Bool), x3 ∈ triSet5 t →
      triNext ori t x3 = u → triSecond ori t x3 = v →
        (t = t1 ∧ ori = b1) ∨ (t = t2 ∧ ori = b2) ∨ (t = t3 ∧ ori = b3))
    (h2 : ∀ (t : Fin 10) (x3 : Fin 5) (ori : Bool), x3 ∈ triSet5 t →
      triNext ori t x3 = v → triSecond ori t x3 = u →
        (t = t1 ∧ ori = !b1) ∨ (t = t2 ∧ ori = !b2) ∨ (t = t3 ∧ ori = !b3)) :
    notAllEq3 (xor (f t1) b1) (xor (f t2) b2) (xor (f t3) b3) = true := by
  rcases hcov huv with ⟨ta, xa, hxa, ha1, ha2⟩
  rcases hcov huv.symm with ⟨tb, xb, hxb, hb1, hb2⟩
  have hca := h1 ta xa (f ta) hxa ha1 ha2
  have hcb := h2 tb xb (f tb) hxb hb1 hb2
  have hA : xor (f t1) b1 = false ∨ xor (f t2) b2 = false ∨ xor (f t3) b3 = false := by
    rcases hca with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
  have hB : xor (f t1) b1 = true ∨ xor (f t2) b2 = true ∨ xor (f t3) b3 = true := by
    rcases hcb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
  cases hft1 : xor (f t1) b1 <;> cases hft2 : xor (f t2) b2 <;> cases hft3 : xor (f t3) b3 <;>
    simp_all [notAllEq3]

private lemma isGoodOriFast_of_cover30 {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) (f : Fin 10 → Bool)
    (hf : ∀ (t : Fin 10), ∀ π ∈ ℱ, ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t →
      π 0 = triNext (f t) t (π 2) ∧ π 1 = triSecond (f t) t (π 2)) :
    isGoodOriFast (encodeOriNat f) = true := by
  have hcov : ∀ {u v : Fin 5}, u ≠ v → ∃ t : Fin 10, ∃ x3 ∈ triSet5 t,
      triNext (f t) t x3 = u ∧ triSecond (f t) t x3 = v :=
    fun huv ↦ exists_edge_of_cover30 hℱ f hf huv
  have he01 : notAllEq3 (f 0) (f 1) (f 2) = true := by
    simpa using notAllEq3_of_both hcov (u := 0) (v := 1) (by decide) 0 1 2 false false false
      (by decide) (by decide)
  have he02 : notAllEq3 (!(f 0)) (f 3) (f 4) = true := by
    simpa using notAllEq3_of_both hcov (u := 0) (v := 2) (by decide) 0 3 4 true false false
      (by decide) (by decide)
  have he03 : notAllEq3 (!(f 1)) (!(f 3)) (f 5) = true := by
    simpa using notAllEq3_of_both hcov (u := 0) (v := 3) (by decide) 1 3 5 true true false
      (by decide) (by decide)
  have he04 : notAllEq3 (f 2) (f 4) (f 5) = true := by
    have h := notAllEq3_of_both hcov (u := 0) (v := 4) (by decide) 2 4 5 true true true
      (by decide) (by decide)
    cases h2 : f 2 <;> cases h4 : f 4 <;> cases h5 : f 5 <;> simp_all [notAllEq3]
  have he12 : notAllEq3 (f 0) (f 6) (f 7) = true := by
    simpa using notAllEq3_of_both hcov (u := 1) (v := 2) (by decide) 0 6 7 false false false
      (by decide) (by decide)
  have he13 : notAllEq3 (f 1) (!(f 6)) (f 8) = true := by
    simpa using notAllEq3_of_both hcov (u := 1) (v := 3) (by decide) 1 6 8 false true false
      (by decide) (by decide)
  have he14 : notAllEq3 (f 2) (!(f 7)) (!(f 8)) = true := by
    simpa using notAllEq3_of_both hcov (u := 1) (v := 4) (by decide) 2 7 8 false true true
      (by decide) (by decide)
  have he23 : notAllEq3 (f 3) (f 6) (f 9) = true := by
    simpa using notAllEq3_of_both hcov (u := 2) (v := 3) (by decide) 3 6 9 false false false
      (by decide) (by decide)
  have he24 : notAllEq3 (f 4) (f 7) (!(f 9)) = true := by
    simpa using notAllEq3_of_both hcov (u := 2) (v := 4) (by decide) 4 7 9 false false true
      (by decide) (by decide)
  have he34 : notAllEq3 (f 5) (f 8) (f 9) = true := by
    simpa using notAllEq3_of_both hcov (u := 3) (v := 4) (by decide) 5 8 9 false false false
      (by decide) (by decide)
  have hb : ∀ t : Fin 10, (encodeOriNat f).testBit t.1 = f t := testBit_encodeOriNat f
  have h0 : (encodeOriNat f).testBit 0 = f 0 := hb 0
  have h1 : (encodeOriNat f).testBit 1 = f 1 := hb 1
  have h2 : (encodeOriNat f).testBit 2 = f 2 := hb 2
  have h3 : (encodeOriNat f).testBit 3 = f 3 := hb 3
  have h4 : (encodeOriNat f).testBit 4 = f 4 := hb 4
  have h5 : (encodeOriNat f).testBit 5 = f 5 := hb 5
  have h6 : (encodeOriNat f).testBit 6 = f 6 := hb 6
  have h7 : (encodeOriNat f).testBit 7 = f 7 := hb 7
  have h8 : (encodeOriNat f).testBit 8 = f 8 := hb 8
  have h9 : (encodeOriNat f).testBit 9 = f 9 := hb 9
  simp only [isGoodOriFast, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    he01, he02, he03, he04, he12, he13, he14, he23, he24, he34, Bool.and_self]

private lemma coversAll20Nat_of_cover30 {ℱ : Finset (Equiv.Perm (Fin 5))}
    (hℱ : IsPermChainCover 5 2 ℱ) (m1 m2 : ℕ)
    (hf1 : ∀ (t : Fin 10), ∀ π ∈ ℱ, ({π 0, π 1, π 2} : Finset (Fin 5)) = triSet5 t →
      π 0 = triNext (m1.testBit t.1) t (π 2))
    (hf2 : ∀ (t : Fin 10), ∀ π ∈ ℱ, ({π 2, π 3, π 4} : Finset (Fin 5)) = triSet5 t →
      π 4 = triNext (m2.testBit t.1) t (π 2)) :
    coversAll20Nat m1 m2 = true := by
  rw [coversAll20Nat, List.all_eq_true]
  intro u _
  rw [List.all_eq_true]
  intro v _
  by_cases huv : u = v
  · simp [huv]
  · simp only [beq_iff_eq, huv, ↓reduceIte, List.any_eq_true, Bool.and_eq_true]
    let D : Finset (Finset (Fin 5)) := {{u}, univ.erase v}
    have hD : D ∈ strictChains 5 2 := by
      rw [mem_strictChains_iff]
      have hne : ({u} : Finset (Fin 5)) ≠ univ.erase v := fun h ↦ by
        have hc := congrArg Finset.card h
        rw [card_singleton, card_erase_of_mem (mem_univ v), Finset.card_univ,
          Fintype.card_fin] at hc
        omega
      refine ⟨?_, card_pair hne⟩
      rw [isBooleanChain_iff_forall]
      intro X hX Y hY hXY
      simp only [D, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact False.elim (hXY rfl)
      · exact Or.inl (fun z hz ↦ by simp only [mem_singleton] at hz; subst hz; simp [huv])
      · exact Or.inr (fun z hz ↦ by simp only [mem_singleton] at hz; subst hz; simp [huv])
      · exact False.elim (hXY rfl)
    rcases (isPermChainCover_iff.mp hℱ) D hD with ⟨π, hπ, hcov⟩
    rw [chainCovers_iff] at hcov
    have h1 : ({u} : Finset (Fin 5)) ∈ maximalChainOfPerm π := hcov (by simp [D])
    have h4 : (univ.erase v : Finset (Fin 5)) ∈ maximalChainOfPerm π := hcov (by simp [D])
    rcases mem_maximalChainOfPerm_iff.mp h1 with ⟨k1, hk1, heq1⟩
    rcases mem_maximalChainOfPerm_iff.mp h4 with ⟨k4, hk4, heq4⟩
    have hk1_eq : k1 = 1 := by
      have hc := congrArg Finset.card heq1
      rw [card_initialSegmentOfPerm π hk1, card_singleton] at hc
      exact hc
    have hk4_eq : k4 = 4 := by
      have hc := congrArg Finset.card heq4
      rw [card_initialSegmentOfPerm π hk4, card_erase_of_mem (mem_univ v), Finset.card_univ,
        Fintype.card_fin] at hc
      exact hc
    subst hk1_eq hk4_eq
    rw [initialSegmentOfPerm_one] at heq1
    rw [initialSegmentOfPerm_four] at heq4
    have hπ0 : π 0 = u := singleton_injective heq1
    have hπ4 : π 4 = v := by
      by_contra hne
      have hv : π 4 ∈ (univ.erase v : Finset (Fin 5)) := mem_erase.mpr ⟨hne, mem_univ _⟩
      rw [← heq4] at hv
      exact (mem_erase.mp hv).1 rfl
    rcases exists_tri5_of_card_three {π 0, π 1, π 2} (card_triple_perm π) with ⟨t, ht⟩
    have h2mem_t : π 2 ∈ triSet5 t := by rw [ht]; simp
    have hback : ({π 2, π 3, π 4} : Finset (Fin 5)) = triSet5 (backTriIdx t (π 2)) := by
      rw [triSet5_backTriIdx t (π 2) h2mem_t, ht]
      ext x
      simp only [mem_insert, mem_singleton, mem_sdiff, mem_univ, true_and, not_or]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨π.injective.ne (by decide), π.injective.ne (by decide),
            π.injective.ne (by decide)⟩
        · exact Or.inr ⟨π.injective.ne (by decide), π.injective.ne (by decide),
            π.injective.ne (by decide)⟩
      · rintro (rfl | ⟨h0, h1, h2⟩)
        · exact Or.inl rfl
        · have hx : (π.symm x).1 = 0 ∨ (π.symm x).1 = 1 ∨ (π.symm x).1 = 2 ∨
              (π.symm x).1 = 3 ∨ (π.symm x).1 = 4 := by omega
          rcases hx with h | h | h | h | h
          · exact False.elim (h0 ((Equiv.symm_apply_eq π).mp (Fin.ext h)))
          · exact False.elim (h1 ((Equiv.symm_apply_eq π).mp (Fin.ext h)))
          · exact False.elim (h2 ((Equiv.symm_apply_eq π).mp (Fin.ext h)))
          · exact Or.inr (Or.inl ((Equiv.symm_apply_eq π).mp (Fin.ext h)))
          · exact Or.inr (Or.inr ((Equiv.symm_apply_eq π).mp (Fin.ext h)))
    have hft1 := hf1 t π hπ ht.symm
    have hft2 := hf2 (backTriIdx t (π 2)) π hπ hback
    refine ⟨t, List.mem_finRange t, ?_⟩
    rcases htri : tri5 t with ⟨a, b, c⟩
    have h2list : π 2 ∈ [a, b, c] := by simpa [triSet5, htri] using h2mem_t
    refine ⟨π 2, h2list, ?_, ?_⟩
    · rw [← hft1, hπ0]
    · rw [← hft2, hπ4]

/-- Lower bound (`chain_covers.tex:447, 455`): $N(5, 2) > 30$. -/
theorem chainCoverNumber_5_2_gt : 30 < chainCoverNumber 5 2 := by
  have hge30 : 30 ≤ chainCoverNumber 5 2 := by
    have h := layeredMax_le_chainCoverNumber 5 2
    rw [layeredMax_5_2] at h
    exact h
  by_contra hle
  have heq30 : chainCoverNumber 5 2 = 30 := by omega
  rcases exists_isPermChainCover_card_eq_chainCoverNumber 5 2 with ⟨ℱ, hℱ, hcard⟩
  rw [heq30] at hcard
  choose f1 hf1 using fun t ↦ front_derangement_of_cover30 hℱ hcard t
  have hgood1 : isGoodOriFast (encodeOriNat f1) = true := isGoodOriFast_of_cover30 hℱ f1 hf1
  have hm1_lt : encodeOriNat f1 < 1024 := encodeOriNat_lt f1
  let lo1 : Fin 32 := ⟨encodeOriNat f1 % 32, Nat.mod_lt _ (by decide)⟩
  let hi1 : Fin 32 := ⟨encodeOriNat f1 / 32, by omega⟩
  have hm1_eq : lo1.1 + 32 * hi1.1 = encodeOriNat f1 := by
    change encodeOriNat f1 % 32 + 32 * (encodeOriNat f1 / 32) = encodeOriNat f1
    omega
  have horb := List.all_eq_true.mp
    (List.all_eq_true.mp goodOri_in_orbit_41 lo1 (List.mem_finRange _))
    hi1 (List.mem_finRange _)
  simp only [hm1_eq, hgood1, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at horb
  rcases horb with ⟨p, _, ⟨hpval, hp41⟩⟩
  let σ : Equiv.Perm (Fin 5) := permOfList5 p
  let ℱ' : Finset (Equiv.Perm (Fin 5)) := ℱ.image (σ * ·)
  have hℱ' : IsPermChainCover 5 2 ℱ' := isPermChainCover_image_mul_left σ hℱ
  have hcard' : #ℱ' = 30 := by
    rw [card_image_of_injective _ (mul_right_injective σ), hcard]
  have hf1' : ∀ (j : Fin 10), ∀ π' ∈ ℱ', ({π' 0, π' 1, π' 2} : Finset (Fin 5)) = triSet5 j →
      π' 0 = triNext ((41 : ℕ).testBit j.1) j (π' 2) := by
    intro j π' hπ' hTj
    rcases mem_image.mp hπ' with ⟨π, hπ, rfl⟩
    rcases exists_tri5_of_card_three {π 0, π 1, π 2} (card_triple_perm π) with ⟨t, ht⟩
    have hft := hf1 t π hπ ht.symm
    have hne_t := tri5_ne t
    rcases htri : tri5 t with ⟨a, b, c⟩
    simp only [htri] at hne_t
    have hj_idx : triIdx5 (σ a) (σ b) (σ c) = j := by
      apply triSet5_inj
      rw [triSet5_triIdx5 (σ a) (σ b) (σ c) (σ.injective.ne hne_t.1) (σ.injective.ne hne_t.2.1)
        (σ.injective.ne hne_t.2.2), ← hTj]
      have hset : ({π 0, π 1, π 2} : Finset (Fin 5)) = {a, b, c} := by
        simpa [triSet5, htri] using ht.symm
      have himg := congrArg (fun S : Finset (Fin 5) ↦ S.image σ) hset
      simpa [image_insert, image_singleton, Equiv.Perm.mul_apply] using himg.symm
    have hstep := List.all_eq_true.mp hp41 t (List.mem_finRange t)
    have h2mem : π 2 ∈ [a, b, c] := by
      have hm : π 2 ∈ triSet5 t := by rw [ht]; simp
      simpa [triSet5, htri] using hm
    simp only [htri, List.all_eq_true] at hstep
    have hspec := hstep (π 2) h2mem
    rw [beq_iff_eq] at hspec
    have hσeq : ∀ x : Fin 5, p.getD x.1 0 = σ x := fun x ↦ (permOfList5_apply p hpval x).symm
    simp only [hσeq, hj_idx, testBit_encodeOriNat] at hspec
    simpa [Equiv.Perm.mul_apply, hft.1] using hspec
  let ℱrev : Finset (Equiv.Perm (Fin 5)) := ℱ'.image reversePerm5
  have hℱrev : IsPermChainCover 5 2 ℱrev := isPermChainCover_reverse5 hℱ'
  have hrev_inj : Function.Injective reversePerm5 := fun π₁ π₂ h ↦ by
    apply Equiv.ext
    intro i
    have hi := congrArg (fun q : Equiv.Perm (Fin 5) ↦ q (Fin.rev i)) h
    simpa [reversePerm5_apply, Fin.rev_rev] using hi
  have hcard_rev : #ℱrev = 30 := by rw [card_image_of_injective _ hrev_inj, hcard']
  choose f2 hf2_rev using fun t ↦ front_derangement_of_cover30 hℱrev hcard_rev t
  have hgood2 : isGoodOriFast (encodeOriNat f2) = true := isGoodOriFast_of_cover30 hℱrev f2 hf2_rev
  have hf2 : ∀ (t : Fin 10), ∀ π' ∈ ℱ', ({π' 2, π' 3, π' 4} : Finset (Fin 5)) = triSet5 t →
      π' 4 = triNext ((encodeOriNat f2).testBit t.1) t (π' 2) := by
    intro t π' hπ' hT
    rw [testBit_encodeOriNat]
    have hrev_mem : reversePerm5 π' ∈ ℱrev := mem_image_of_mem _ hπ'
    have hTrev : ({reversePerm5 π' 0, reversePerm5 π' 1, reversePerm5 π' 2} : Finset (Fin 5)) =
        triSet5 t := by
      rw [← hT]
      ext x
      simp only [reversePerm5_apply, mem_insert, mem_singleton]
      have h0 : Fin.rev (0 : Fin 5) = 4 := by decide
      have h1 : Fin.rev (1 : Fin 5) = 3 := by decide
      have h2 : Fin.rev (2 : Fin 5) = 2 := by decide
      rw [h0, h1, h2]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have hres := (hf2_rev t (reversePerm5 π') hrev_mem hTrev).1
    have h0 : Fin.rev (0 : Fin 5) = 4 := by decide
    have h2 : Fin.rev (2 : Fin 5) = 2 := by decide
    simpa [reversePerm5_apply, h0, h2] using hres
  have hcov20 : coversAll20Nat 41 (encodeOriNat f2) = true :=
    coversAll20Nat_of_cover30 hℱ' 41 (encodeOriNat f2) hf1' hf2
  have hm2_lt : encodeOriNat f2 < 1024 := encodeOriNat_lt f2
  let lo2 : Fin 32 := ⟨encodeOriNat f2 % 32, Nat.mod_lt _ (by decide)⟩
  let hi2 : Fin 32 := ⟨encodeOriNat f2 / 32, by omega⟩
  have hm2_eq : lo2.1 + 32 * hi2.1 = encodeOriNat f2 := by
    change encodeOriNat f2 % 32 + 32 * (encodeOriNat f2 / 32) = encodeOriNat f2
    omega
  have hcontra := List.all_eq_true.mp
    (List.all_eq_true.mp no_goodOri_coversAll20_with_41 lo2 (List.mem_finRange _))
    hi2 (List.mem_finRange _)
  simp only [hm2_eq, hgood2, ↓reduceIte, hcov20] at hcontra
  exact Bool.false_ne_true hcontra

/-- Exact small value (`chain_covers.tex:445-447, 455`): $N(5, 2) = 31$. -/
theorem chainCoverNumber_5_2 : chainCoverNumber 5 2 = 31 := by
  have hle := chainCoverNumber_5_2_le
  have hgt := chainCoverNumber_5_2_gt
  omega

/-- Strict failure of exact equality in Proposition 1.2 (`chain_covers.tex:148, 443-448, 466`):
there exist $1 \le r \le n + 1$ with $M(n, r) < N(n, r)$, witnessed by $(n, r) = (5, 2)$ where
$M(5, 2) = 30 < 31 = N(5, 2)$. -/
theorem exists_layeredMax_lt_chainCoverNumber :
    ∃ n r : ℕ, 1 ≤ r ∧ r ≤ n + 1 ∧ layeredMax n r < chainCoverNumber n r :=
  ⟨5, 2, by omega, by omega, by rw [layeredMax_5_2, chainCoverNumber_5_2]; omega⟩

end Papers.arxiv_2606_29385

end
